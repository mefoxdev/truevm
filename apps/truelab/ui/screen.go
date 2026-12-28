package ui

import (
	"image"

	"fyne.io/fyne/v2"
	"fyne.io/fyne/v2/canvas"
	"fyne.io/fyne/v2/driver/desktop"
	"fyne.io/fyne/v2/widget"

	"truelab/lab"
)

// screen shows a frame in large square cells and reports the pointer in cells.
type screen struct {
	widget.BaseWidget
	img   *canvas.Image
	mouse func(x, y int, down bool)
	down  bool
}

var _ desktop.Hoverable = (*screen)(nil)
var _ desktop.Mouseable = (*screen)(nil)

func newScreen(mouse func(x, y int, down bool)) *screen {
	s := &screen{mouse: mouse}
	s.img = canvas.NewImageFromImage(image.NewRGBA(image.Rect(0, 0, lab.Width, lab.Height)))
	s.img.ScaleMode = canvas.ImageScalePixels
	s.img.FillMode = canvas.ImageFillContain
	s.ExtendBaseWidget(s)
	return s
}

func (s *screen) show(img image.Image) {
	s.img.Image = img
	s.img.Refresh()
}

func (s *screen) CreateRenderer() fyne.WidgetRenderer { return widget.NewSimpleRenderer(s.img) }

func (s *screen) MinSize() fyne.Size { return fyne.NewSize(lab.Width*10, lab.Height*10) }

// cell converts a position on the widget. The picture is centred and keeps its
// proportions, so there may be margins around it.
func (s *screen) cell(p fyne.Position) (x, y int) {
	size := s.Size()
	side := min(size.Width/lab.Width, size.Height/lab.Height)
	left := (size.Width - side*lab.Width) / 2
	top := (size.Height - side*lab.Height) / 2
	return int((p.X - left) / side), int((p.Y - top) / side)
}

func (s *screen) moved(e *desktop.MouseEvent) {
	x, y := s.cell(e.Position)
	s.mouse(x, y, s.down)
}

func (s *screen) MouseIn(e *desktop.MouseEvent)    { s.moved(e) }
func (s *screen) MouseMoved(e *desktop.MouseEvent) { s.moved(e) }
func (s *screen) MouseOut()                        {}
func (s *screen) MouseDown(e *desktop.MouseEvent)  { s.down = true; s.moved(e) }
func (s *screen) MouseUp(e *desktop.MouseEvent)    { s.down = false; s.moved(e) }
