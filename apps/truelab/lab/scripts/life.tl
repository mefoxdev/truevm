; Игра «Жизнь». get читает прошлый кадр, put пишет в следующий.
(extern uint24:get int[0..47]:x int[0..31]:y)
(extern nil:put int[0..47]:x int[0..31]:y uint24:color)
(extern uint16:random)

(fn:init
  (for y 0 32
    (for x 0 48
      (put x y (if (= (% (random) 4) 0) 8454016 0)))))

; Поле замкнуто: за правым краем снова левый. Остаток от деления
; доказывает, что координаты всегда внутри поля.
(fn:alive int[-1..48]:x int[-1..32]:y
  (if (= (get (% (+ x 48) 48) (% (+ y 32) 32)) 0) 0 1))

(fn:neighbours int[0..47]:x int[0..31]:y
  (+ (alive (- x 1) (- y 1)) (alive x (- y 1)) (alive (+ x 1) (- y 1))
     (alive (- x 1) y)                         (alive (+ x 1) y)
     (alive (- x 1) (+ y 1)) (alive x (+ y 1)) (alive (+ x 1) (+ y 1))))

(fn:tick uint32:t
  (for y 0 32
    (for x 0 48
      (let (n (neighbours x y))
        (if (or (= n 3) (and (= n 2) (= (alive x y) 1)))
          (put x y 8454016)
          (put x y 0))))))
