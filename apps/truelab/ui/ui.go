// Package ui is the window of TrueLab.
package ui

import (
	"errors"
	"fmt"
	"math/rand/v2"
	"strings"
	"sync"
	"time"

	"fyne.io/fyne/v2"
	"fyne.io/fyne/v2/container"
	"fyne.io/fyne/v2/layout"
	"fyne.io/fyne/v2/theme"
	"fyne.io/fyne/v2/widget"

	"truelab/lab"
	"truevm"
)

const frameTime = time.Second / 30

var examples = []struct{ title, file string }{
	{"Плазма", "plasma"},
	{"Жизнь", "life"},
	{"Мяч и ракетка", "ball"},
	{"Ошибка в скрипте", "broken"},
	{"Бесконечный цикл", "runaway"},
	{"Чужие права", "greedy"},
}

// UI is the content of the window and the script running in it.
type UI struct {
	Content fyne.CanvasObject

	choice *widget.Select
	editor *widget.Entry
	screen *screen
	wants  *widget.Label
	status *widget.Label
	log    *widget.Label
	scroll *container.Scroll

	logMu sync.Mutex
	lines []string

	mu   sync.Mutex // guards lab and gen
	lab  *lab.Lab
	gen  int // grows on every start and stop; older loops see it and end
	seed func() uint64
}

// New builds the window's content. With a source the editor starts with it,
// otherwise with the first example.
func New(src string) *UI {
	u := &UI{seed: rand.Uint64}
	u.editor = widget.NewMultiLineEntry()
	u.editor.TextStyle = fyne.TextStyle{Monospace: true}
	u.editor.Wrapping = fyne.TextWrapOff
	u.screen = newScreen(func(x, y int, down bool) {
		u.mu.Lock()
		defer u.mu.Unlock()
		if u.lab != nil {
			u.lab.SetMouse(x, y, down)
		}
	})
	u.wants = widget.NewLabel("")
	u.wants.Wrapping = fyne.TextWrapWord
	u.status = widget.NewLabel("Остановлено")
	u.log = widget.NewLabelWithStyle("", fyne.TextAlignLeading, fyne.TextStyle{Monospace: true})
	u.log.Wrapping = fyne.TextWrapWord
	u.scroll = container.NewVScroll(u.log)
	u.scroll.SetMinSize(fyne.NewSize(0, 90))

	var titles []string
	for _, e := range examples {
		titles = append(titles, e.title)
	}
	u.choice = widget.NewSelect(titles, func(title string) {
		for _, e := range examples {
			if e.title == title {
				u.Stop()
				u.editor.SetText(lab.Script(e.file))
			}
		}
	})
	u.choice.PlaceHolder = "Примеры"
	if src != "" {
		u.editor.SetText(src)
	} else {
		u.choice.SetSelectedIndex(0)
	}

	// A Select is only as wide as its placeholder, too narrow for the titles.
	choice := container.NewGridWrap(fyne.NewSize(220, u.choice.MinSize().Height), u.choice)
	run := widget.NewButtonWithIcon("Запустить", theme.MediaPlayIcon(), func() {
		src := u.editor.Text
		go u.Run(src)
	})
	run.Importance = widget.HighImportance
	stop := widget.NewButtonWithIcon("Стоп", theme.MediaStopIcon(), u.Stop)
	left := container.NewBorder(container.NewHBox(choice, layout.NewSpacer(), run, stop), nil, nil, nil, u.editor)
	right := container.NewBorder(nil, container.NewVBox(u.status, u.wants, u.scroll), nil, nil, u.screen)
	split := container.NewHSplit(left, right)
	split.Offset = 0.5
	u.Content = split
	return u
}

// Run compiles a script and starts drawing. It returns when the script
// is stopped, so call it from its own goroutine.
func (u *UI) Run(src string) {
	gen := u.start(src)
	tick := time.NewTicker(frameTime)
	defer tick.Stop()
	for u.frame(gen) {
		<-tick.C
	}
}

func (u *UI) start(src string) int {
	u.Stop()
	u.setLog()
	u.status.SetText("Компиляция..")
	l, err := lab.Open(src, u.seed(), func(v int64) { u.addLog(fmt.Sprint(v)) })
	if err != nil {
		u.fail(err)
		return -1
	}
	u.mu.Lock()
	defer u.mu.Unlock()
	if u.lab != nil { // another start finished first
		l.Close()
		return -1
	}
	u.lab = l
	u.gen++
	var names []string
	if l.Screen {
		names = append(names, "весь экран")
	}
	for _, w := range l.Wants {
		names = append(names, w.Name)
	}
	if len(names) == 0 {
		names = []string{"ничего"}
	}
	u.wants.SetText("Скрипту выдано: " + strings.Join(names, ", "))
	return u.gen
}

// frame runs and shows one frame. It returns false when the loop should end.
func (u *UI) frame(gen int) bool {
	u.mu.Lock()
	if u.lab == nil || u.gen != gen {
		u.mu.Unlock()
		return false
	}
	stats, err := u.lab.Tick()
	u.screen.show(u.lab.Image())
	u.mu.Unlock()

	if err != nil {
		u.Stop()
		u.fail(err)
		return false
	}
	if stats.Frame%10 == 1 {
		u.status.SetText(fmt.Sprintf("Кадр %d · топливо %d · вызовов Go %d · %.2f мс",
			stats.Frame, stats.Fuel, stats.HostCalls, float64(stats.Time.Microseconds())/1000))
	}
	return true
}

// Stop ends the running script, if any.
func (u *UI) Stop() {
	u.mu.Lock()
	defer u.mu.Unlock()
	u.gen++
	if u.lab != nil {
		u.lab.Close()
		u.lab = nil
		u.status.SetText("Остановлено")
	}
}

// fail explains an error and points the editor at it.
func (u *UI) fail(err error) {
	what := "Скрипт остановлен"
	switch {
	case errors.Is(err, truevm.CompileError):
		what = "Не компилируется"
		var line, col int
		if n, _ := fmt.Sscanf(err.Error(), "%d:%d:", &line, &col); n == 2 {
			u.editor.CursorRow, u.editor.CursorColumn = line-1, col-1
			u.editor.Refresh()
		}
	case errors.Is(err, truevm.LinkError):
		what = "Нет разрешения"
	case errors.Is(err, truevm.OutOfFuel):
		what = "Кончилось топливо"
	}
	u.status.SetText(what)
	u.wants.SetText("")
	u.addLog(err.Error())
}

func (u *UI) setLog(lines ...string) {
	u.logMu.Lock()
	defer u.logMu.Unlock()
	u.lines = lines
	u.showLog()
}

func (u *UI) addLog(line string) {
	const keep = 200
	u.logMu.Lock()
	defer u.logMu.Unlock()
	u.lines = append(u.lines[max(0, len(u.lines)-keep):], line)
	u.showLog()
}

func (u *UI) showLog() {
	u.log.SetText(strings.Join(u.lines, "\n"))
	u.scroll.ScrollToBottom()
}
