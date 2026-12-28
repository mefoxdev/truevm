// TrueLab is a small Fyne application with TrueVM inside: edit a TrueLiSP
// script on the left, watch it draw on the right.
//
//	truelab [script.tl]
package main

import (
	"log"
	"os"

	"fyne.io/fyne/v2"
	"fyne.io/fyne/v2/app"

	"truelab/ui"
)

func main() {
	var src string
	if len(os.Args) > 1 {
		b, err := os.ReadFile(os.Args[1])
		if err != nil {
			log.Fatal(err)
		}
		src = string(b)
	}
	a := app.NewWithID("lisp.true.lab")
	w := a.NewWindow("TrueLab")
	u := ui.New(src)
	w.SetContent(u.Content)
	w.Resize(fyne.NewSize(1100, 640))
	w.SetOnClosed(u.Stop)
	w.ShowAndRun()
}
