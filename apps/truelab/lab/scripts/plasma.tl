; Плазма: цвет каждой клетки зависит от места и времени.
(extern nil:put int[0..47]:x int[0..31]:y uint24:color)

; Каждый канал от 0 до 255, поэтому сумма точно помещается в uint24.
(fn:rgb uint8:r uint8:g uint8:b
  (+ (* r 65536) (* g 256) b))

; Треугольная волна: 0 .. 255 .. 0
(fn:wave uint40:v
  (let (p (% v 512))
    (if (< p 256) p (- 511 p))))

(fn:tick uint32:t
  (for y 0 32
    (for x 0 48
      (put x y
        (rgb (wave (+ (* x 11) (* t 4)))
             (wave (+ (* y 13) (* t 3)))
             (wave (+ (* (+ x y) 7) (* t 5))))))))
