package ui

import (
	"image/png"
	"os"
	"path/filepath"
	"strings"
	"testing"
	"time"

	"fyne.io/fyne/v2"
	"fyne.io/fyne/v2/driver/desktop"
	"fyne.io/fyne/v2/test"
	"fyne.io/fyne/v2/theme"
)

// open shows the UI in Fyne's off-screen window.
func open(t *testing.T, title string) (*UI, fyne.Window) {
	t.Helper()
	app := test.NewTempApp(t)
	if os.Getenv("TRUELAB_SHOTS") != "" {
		// Changing the theme races inside Fyne's test driver, so only for pictures.
		app.Settings().SetTheme(theme.DefaultTheme())
	}
	u := New("")
	u.seed = func() uint64 { return 1 }
	w := test.NewTempWindow(t, u.Content)
	w.Resize(fyne.NewSize(1100, 640))
	u.choice.SetSelected(title)
	return u, w
}

// shoot saves a picture of the window when TRUELAB_SHOTS names a directory.
func shoot(t *testing.T, w fyne.Window, name string) {
	dir := os.Getenv("TRUELAB_SHOTS")
	if dir == "" {
		return
	}
	f, err := os.Create(filepath.Join(dir, name+".png"))
	if err != nil {
		t.Fatal(err)
	}
	defer f.Close()
	if err := png.Encode(f, w.Canvas().Capture()); err != nil {
		t.Fatal(err)
	}
}

func TestExamplesRun(t *testing.T) {
	for _, e := range examples[:3] {
		u, w := open(t, e.title)
		gen := u.start(u.editor.Text)
		for i := 0; i < 61; i++ {
			if !u.frame(gen) {
				t.Fatalf("%s: %s", e.title, u.log.Text)
			}
		}
		draws := map[string]string{"life": "весь экран"}[e.file]
		if draws == "" {
			draws = "put"
		}
		if !strings.Contains(u.status.Text, "Кадр 61") || !strings.Contains(u.wants.Text, draws) {
			t.Fatal(u.status.Text, u.wants.Text)
		}
		shoot(t, w, e.file)
		u.Stop()
		if u.frame(gen) {
			t.Fatal("a stopped script still draws")
		}
	}
}

func TestFailuresAreExplained(t *testing.T) {
	for _, c := range []struct{ title, status, log string }{
		{"Ошибка в скрипте", "Не компилируется", "divisor is not 0"},
		{"Бесконечный цикл", "Кончилось топливо", "out of fuel"},
		{"Чужие права", "Нет разрешения", "did not grant delete-file"},
	} {
		u, w := open(t, c.title)
		u.Run(u.editor.Text)
		if u.status.Text != c.status || !strings.Contains(u.log.Text, c.log) {
			t.Fatalf("%s: %q, %q", c.title, u.status.Text, u.log.Text)
		}
		if c.title == "Ошибка в скрипте" {
			if u.editor.CursorRow != 5 || u.editor.CursorColumn != 23 {
				t.Fatal("cursor at", u.editor.CursorRow, u.editor.CursorColumn)
			}
			shoot(t, w, "broken")
		}
	}
}

func TestMouseReachesTheScript(t *testing.T) {
	u, _ := open(t, "Плазма")
	u.editor.SetText(`(extern int[0..47]:mouse-x) (extern int[0..31]:mouse-y) (extern bool:mouse-down)
		(extern nil:print int64:x)
		(fn:tick uint32:t (print (mouse-x)) (print (mouse-y)) (if (mouse-down) (print 1)))`)
	gen := u.start(u.editor.Text)
	at := func(fx, fy float32) *desktop.MouseEvent {
		s := u.screen.Size()
		return &desktop.MouseEvent{PointEvent: fyne.PointEvent{Position: fyne.NewPos(s.Width*fx, s.Height*fy)}}
	}
	u.screen.MouseMoved(at(0.5, 0.5))
	u.frame(gen)
	if u.log.Text != "24\n16" {
		t.Fatalf("%q", u.log.Text)
	}
	u.setLog()
	u.screen.MouseDown(at(1, 1))
	u.frame(gen)
	if u.log.Text != "47\n31\n1" {
		t.Fatalf("%q", u.log.Text)
	}
}

func TestStartAndStopWhileRunning(t *testing.T) {
	u, _ := open(t, "Плазма")
	done := make(chan bool)
	for i := 0; i < 5; i++ {
		go func() { u.Run(u.editor.Text); done <- true }()
		time.Sleep(40 * time.Millisecond)
	}
	u.Stop()
	for i := 0; i < 5; i++ {
		select {
		case <-done:
		case <-time.After(5 * time.Second):
			t.Fatal("a loop did not end")
		}
	}
}
