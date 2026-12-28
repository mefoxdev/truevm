; Мяч и ракетка. Ракетка следует за мышью, счёт печатается при промахе.
; Ячейки памяти: 0 и 1 - место мяча, 2 и 3 - направление, 4 - счёт.
(extern nil:put int[0..47]:x int[0..31]:y uint24:color)
(extern int32:load uint6:slot)
(extern nil:store uint6:slot int32:value)
(extern int[0..47]:mouse-x)
(extern nil:print int64:x)

; Направление следующего шага. ensures обещает, что шаг не выведет за край,
; поэтому ниже (put (+ x dx) ..) проходит без clamp.
(fn:turn int[0..47]:pos int[-1..1]:dir int[1..47]:last
  (requires (<= pos last))
  (ensures (>= (+ pos result) 0) (<= (+ pos result) last))
  (if (= pos 0) 1 (if (= pos last) -1 dir)))

(fn:sign int32:v (if (= v 0) -1 1))

(fn:init (store 0 24) (store 3 1))

(fn:tick uint32:t
  (let (x (clamp:int[0..47] (load 0))
        y (clamp:int[0..30] (load 1))
        paddle (clamp:int[0..39] (- (mouse-x) 4)))
    (for cy 0 32 (for cx 0 48 (put cx cy 1118498)))
    (for i 0 9 (put (+ paddle i) 31 5025616))
    (if (and (= y 30) (or (< x paddle) (> x (+ paddle 8))))
      (do
        (print (load 4))
        (store 4 0) (store 0 24) (store 1 0) (store 3 1))
      (let (dx (turn x (sign (load 2)) 47)
            dy (turn y (sign (load 3)) 30))
        (if (= y 30) (store 4 (wrap:int32 (+ (load 4) 1))))
        (store 0 (+ x dx))
        (store 1 (+ y dy))
        (store 2 (if (> dx 0) 1 0))
        (store 3 (if (> dy 0) 1 0))
        (put (+ x dx) (+ y dy) 16763904)))))
