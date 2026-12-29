; Игра «Жизнь». Экран приходит массивом: на входе в нём прошлый кадр,
; а то, что скрипт в него запишет, приложение покажет.
(extern uint16:random)

(fn:init uint24[1536]:screen
  (for i 0 (len screen)
    (set (at screen i) (if (= (% (random) 4) 0) 8454016 0))))

; Поле замкнуто: за правым краем снова левый. Остаток от деления
; доказывает, что индекс всегда внутри массива.
(fn:alive uint1[1536]:old int[-1..48]:x int[-1..32]:y
  (at old (+ (* (% (+ y 32) 32) 48) (% (+ x 48) 48))))

(fn:neighbours uint1[1536]:old int[0..47]:x int[0..31]:y
  (+ (alive old (- x 1) (- y 1)) (alive old x (- y 1)) (alive old (+ x 1) (- y 1))
     (alive old (- x 1) y)                             (alive old (+ x 1) y)
     (alive old (- x 1) (+ y 1)) (alive old x (+ y 1)) (alive old (+ x 1) (+ y 1))))

(fn:tick uint32:t uint24[1536]:screen
  (let (uint1[1536]:old 0)
    (for i 0 (len screen)
      (if (!= (at screen i) 0) (set (at old i) 1)))
    (for y 0 32
      (for x 0 48
        (let (n (neighbours old x y)
              i (+ (* y 48) x))
          (set (at screen i)
            (if (or (= n 3) (and (= n 2) (= (at old i) 1))) 8454016 0)))))))
