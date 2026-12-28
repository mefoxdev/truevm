; Игра «Жизнь». Прошлый кадр копируется в массив, поэтому соседей
; скрипт считает сам и не спрашивает о каждой клетке приложение.
(extern uint24:get int[0..47]:x int[0..31]:y)
(extern nil:put int[0..47]:x int[0..31]:y uint24:color)
(extern uint16:random)

(fn:init
  (for y 0 32
    (for x 0 48
      (put x y (if (= (% (random) 4) 0) 8454016 0)))))

; Поле замкнуто: за правым краем снова левый. Остаток от деления
; доказывает, что индекс всегда внутри массива.
(fn:alive uint1[1536]:old int[-1..48]:x int[-1..32]:y
  (at old (+ (* (% (+ y 32) 32) 48) (% (+ x 48) 48))))

(fn:neighbours uint1[1536]:old int[0..47]:x int[0..31]:y
  (+ (alive old (- x 1) (- y 1)) (alive old x (- y 1)) (alive old (+ x 1) (- y 1))
     (alive old (- x 1) y)                             (alive old (+ x 1) y)
     (alive old (- x 1) (+ y 1)) (alive old x (+ y 1)) (alive old (+ x 1) (+ y 1))))

(fn:tick uint32:t
  (let (uint1[1536]:old 0)
    (for y 0 32
      (for x 0 48
        (if (!= (get x y) 0)
          (set (at old (+ (* y 48) x)) 1))))
    (for y 0 32
      (for x 0 48
        (let (n (neighbours old x y))
          (if (or (= n 3) (and (= n 2) (= (alive old x y) 1)))
            (put x y 8454016)
            (put x y 0)))))))
