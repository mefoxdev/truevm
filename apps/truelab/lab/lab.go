// Package lab is the part of TrueLab that knows nothing about windows: it owns
// the pixels and the memory a script works with and runs the script frame by
// frame.
package lab

import (
	"embed"
	"errors"
	"fmt"
	"image"
	"image/color"
	"math/rand/v2"
	"strings"
	"sync"
	"time"

	"truevm"
)

const (
	Width  = 48
	Height = 32

	// How a script asks for the whole screen, row by row.
	screen = "uint24[1536]"

	// Fuel for one frame. A runaway script costs about ten milliseconds.
	frameFuel = 5_000_000
	// Fuel does not measure work done by the host, so the log has its own limit.
	printsPerFrame = 20
)

//go:embed scripts
var scripts embed.FS

// Script returns the source of a built-in example.
func Script(name string) string {
	b, err := scripts.ReadFile("scripts/" + name + ".tl")
	if err != nil {
		panic(err)
	}
	return string(b)
}

// Stats describes one frame.
type Stats struct {
	Frame     uint32
	Fuel      uint64
	HostCalls int
	Time      time.Duration
}

// Lab is one running script. Tick and Close belong to one goroutine;
// SetMouse may be called from any.
type Lab struct {
	vm    *truevm.Instance
	Wants []truevm.Signature // what the script asked for and got
	// Screen is set if the script also gets the whole screen as an array.
	Screen bool

	seen, next [Width * Height]uint32 // last frame and the one being drawn
	memory     [64]int64
	stats      Stats
	prints     int
	print      func(int64)
	random     *rand.Rand
	lent       bool // tick takes the screen as an array

	mouse sync.Mutex
	x, y  int64
	down  bool
}

var errTooManyPrints = errors.New("слишком много print за один кадр")

// host is everything a script can do. The VM checks argument types, so the
// indexes below are always in range.
func (l *Lab) host() truevm.Host {
	host := truevm.Host{
		"uint24:get int[0..47]:x int[0..31]:y": func(a []int64) (int64, error) {
			return int64(l.seen[a[1]*Width+a[0]]), nil
		},
		"nil:put int[0..47]:x int[0..31]:y uint24:color": func(a []int64) (int64, error) {
			l.next[a[1]*Width+a[0]] = uint32(a[2])
			return 0, nil
		},
		"int32:load uint6:slot": func(a []int64) (int64, error) {
			return l.memory[a[0]], nil
		},
		"nil:store uint6:slot int32:value": func(a []int64) (int64, error) {
			l.memory[a[0]] = a[1]
			return 0, nil
		},
		"uint16:random": func([]int64) (int64, error) {
			return int64(l.random.IntN(1 << 16)), nil
		},
		"nil:print int64:x": func(a []int64) (int64, error) {
			if l.prints++; l.prints > printsPerFrame {
				return 0, errTooManyPrints
			}
			l.print(a[0])
			return 0, nil
		},
		"int[0..47]:mouse-x": l.withMouse(func() int64 { return l.x }),
		"int[0..31]:mouse-y": l.withMouse(func() int64 { return l.y }),
		"bool:mouse-down": l.withMouse(func() int64 {
			if l.down {
				return 1
			}
			return 0
		}),
	}
	for sig, fn := range host {
		host[sig] = func(a []int64) (int64, error) {
			l.stats.HostCalls++
			return fn(a)
		}
	}
	return host
}

func (l *Lab) withMouse(get func() int64) truevm.HostFunc {
	return func([]int64) (int64, error) {
		l.mouse.Lock()
		defer l.mouse.Unlock()
		return get(), nil
	}
}

// Open compiles a script, links it and runs its init function, if any.
func Open(src string, seed uint64, print func(int64)) (*Lab, error) {
	module, err := truevm.Compile(src)
	if err != nil {
		return nil, err
	}
	defer module.Close()

	exports := map[string]truevm.Signature{}
	for _, f := range module.Exports() {
		exports[f.Name] = f
	}
	tick := strings.Join(exports["tick"].Params, " ")
	if tick != "uint32" && tick != "uint32 "+screen {
		return nil, errors.New("нужна функция (fn:tick uint32:t ..) или (fn:tick uint32:t " + screen + ":s ..), её вызывает каждый кадр")
	}

	l := &Lab{Wants: module.Imports(), print: print, random: rand.New(rand.NewPCG(seed, 0)), lent: tick != "uint32"}
	l.vm, err = module.New(l.host(), truevm.Limits{Fuel: frameFuel})
	if err != nil {
		return nil, err
	}
	l.Screen = l.lent
	if f, ok := exports["init"]; ok {
		var args []truevm.Arg
		if len(f.Params) == 1 && f.Params[0] == screen {
			l.Screen = true
			args = append(args, truevm.Array(l.next[:]))
		}
		if _, err := l.vm.CallWith("init", args...); err != nil {
			l.Close()
			return nil, fmt.Errorf("init: %w", err)
		}
		l.seen = l.next
	}
	return l, nil
}

// Tick runs one frame. After an error the picture is that of the last good
// frame.
func (l *Lab) Tick() (Stats, error) {
	l.stats.HostCalls, l.prints = 0, 0
	l.next = l.seen // cells that are not drawn stay as they were
	args := []truevm.Arg{truevm.Int(int64(l.stats.Frame))}
	if l.lent {
		args = append(args, truevm.Array(l.next[:]))
	}
	start := time.Now()
	_, err := l.vm.CallWith("tick", args...)
	l.stats.Time = time.Since(start)
	l.stats.Fuel = l.vm.FuelUsed()
	if err != nil {
		return l.stats, err
	}
	l.seen = l.next
	l.stats.Frame++
	return l.stats, nil
}

// SetMouse tells the script where the pointer is, in cells.
func (l *Lab) SetMouse(x, y int, down bool) {
	l.mouse.Lock()
	defer l.mouse.Unlock()
	l.x = int64(max(0, min(x, Width-1)))
	l.y = int64(max(0, min(y, Height-1)))
	l.down = down
}

// Image is a copy of the last frame.
func (l *Lab) Image() image.Image {
	img := image.NewRGBA(image.Rect(0, 0, Width, Height))
	for i, c := range l.seen {
		img.SetRGBA(i%Width, i/Width, color.RGBA{uint8(c >> 16), uint8(c >> 8), uint8(c), 255})
	}
	return img
}

// Close releases the script.
func (l *Lab) Close() { l.vm.Close() }
