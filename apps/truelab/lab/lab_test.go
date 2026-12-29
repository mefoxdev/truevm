package lab

import (
	"errors"
	"strings"
	"testing"

	"truevm"
)

func open(t testing.TB, name string, print func(int64)) *Lab {
	t.Helper()
	l, err := Open(Script(name), 1, print)
	if err != nil {
		t.Fatal(name, err)
	}
	t.Cleanup(l.Close)
	return l
}

func ticks(t *testing.T, l *Lab, n int) {
	t.Helper()
	for i := 0; i < n; i++ {
		if _, err := l.Tick(); err != nil {
			t.Fatalf("frame %d: %v", i, err)
		}
	}
}

func TestPlasmaMatchesItsFormula(t *testing.T) {
	l := open(t, "plasma", nil)
	ticks(t, l, 301) // the last frame has t = 300
	wave := func(v int) uint32 {
		if v %= 512; v >= 256 {
			v = 511 - v
		}
		return uint32(v)
	}
	for y := 0; y < Height; y++ {
		for x := 0; x < Width; x++ {
			want := wave(x*11+300*4)<<16 | wave(y*13+300*3)<<8 | wave((x+y)*7+300*5)
			if got := l.seen[y*Width+x]; got != want {
				t.Fatalf("(%d,%d): %06x, want %06x", x, y, got, want)
			}
		}
	}
}

func TestLifeFollowsTheRules(t *testing.T) {
	l := open(t, "life", nil)
	alive := func(c *[Width * Height]uint32, x, y int) bool {
		return c[(y+Height)%Height*Width+(x+Width)%Width] != 0
	}
	for frame := 0; frame < 50; frame++ {
		before := l.seen
		ticks(t, l, 1)
		for y := 0; y < Height; y++ {
			for x := 0; x < Width; x++ {
				n := 0
				for d := 0; d < 9; d++ {
					if d != 4 && alive(&before, x+d%3-1, y+d/3-1) {
						n++
					}
				}
				want := n == 3 || n == 2 && alive(&before, x, y)
				if alive(&l.seen, x, y) != want {
					t.Fatalf("frame %d, cell (%d,%d): want %v", frame, x, y, want)
				}
			}
		}
	}
}

func TestBall(t *testing.T) {
	var scores []int64
	l := open(t, "ball", func(v int64) { scores = append(scores, v) })
	for i := 0; i < 2000; i++ { // a perfect player
		l.SetMouse(int(l.memory[0]), 0, false)
		ticks(t, l, 1)
	}
	if len(scores) != 0 || l.memory[4] < 30 {
		t.Fatalf("missed: %v, score %d", scores, l.memory[4])
	}
	for i := 0; i < 200; i++ { // and one who avoids the ball
		l.SetMouse(int(l.memory[0]+24)%Width, 0, false)
		ticks(t, l, 1)
	}
	if len(scores) == 0 {
		t.Fatal("no miss was reported")
	}
}

func TestBadScriptsAreContained(t *testing.T) {
	_, err := Open(Script("broken"), 1, nil)
	if !errors.Is(err, truevm.CompileError) || !strings.HasPrefix(err.Error(), "6:24:") {
		t.Fatal(err)
	}
	if _, err := Open(strings.Replace(Script("broken"), "777215 t", "777215 (+ t 1)", 1), 1, nil); err != nil {
		t.Fatal("the fix suggested in the script does not work:", err)
	}
	if _, err := Open(Script("greedy"), 1, nil); !errors.Is(err, truevm.LinkError) {
		t.Fatal(err)
	}
	if _, err := Open("(+ 1 2)", 1, nil); err == nil || !strings.Contains(err.Error(), "tick") {
		t.Fatal(err)
	}
	l := open(t, "runaway", nil)
	stats, err := l.Tick()
	if !errors.Is(err, truevm.OutOfFuel) || stats.Fuel != frameFuel {
		t.Fatal(stats, err)
	}
	t.Log("a runaway frame took", stats.Time)

	chatty, err := Open("(extern nil:print int64:x) (fn:tick uint32:t (while true (print 1)))", 1, func(int64) {})
	if err != nil {
		t.Fatal(err)
	}
	defer chatty.Close()
	if _, err := chatty.Tick(); !errors.Is(err, errTooManyPrints) {
		t.Fatal(err)
	}
}

func TestTheWholeScreen(t *testing.T) {
	src := `(fn:init uint24[1536]:s (set (at s 0) 5))
		(fn:tick uint32:t uint24[1536]:s
			(set (at s 1535) (at s 0))
			(set (at s 0) (+ (% t 9) 6))
			(if (= t 2) (while true 1)))`
	l, err := Open(src, 1, nil)
	if err != nil {
		t.Fatal(err)
	}
	defer l.Close()
	if !l.Screen || l.seen[0] != 5 {
		t.Fatal(l.Screen, l.seen[0])
	}
	for _, want := range [][2]uint32{{6, 5}, {7, 6}, {7, 6}} { // the last frame fails and leaves no trace
		stats, err := l.Tick()
		if got := [2]uint32{l.seen[0], l.seen[1535]}; got != want || (err != nil) != (stats.Frame == 2 && errors.Is(err, truevm.OutOfFuel)) {
			t.Fatal(got, want, stats, err)
		}
	}
	for _, src := range []string{"(fn:tick uint32:t uint24[10]:s 1)", "(fn:tick uint24[1536]:s 1)", "(fn:tick 1)"} {
		if _, err := Open(src, 1, nil); err == nil || !strings.Contains(err.Error(), "uint24[1536]") {
			t.Fatal(src, err)
		}
	}
}

func BenchmarkFrame(b *testing.B) {
	for _, name := range []string{"plasma", "life", "ball"} {
		b.Run(name, func(b *testing.B) {
			l := open(b, name, func(int64) {})
			var s Stats
			for i := 0; i < b.N; i++ {
				s, _ = l.Tick()
			}
			b.ReportMetric(float64(s.Fuel), "fuel/op")
			b.ReportMetric(float64(s.HostCalls), "hostcalls/op")
		})
	}
}
