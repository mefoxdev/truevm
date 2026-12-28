; Contracts are proved at compile time. Only the host's own calls are checked
; at run time, and only against requires.

(fn:withdraw uint32:balance uint32:amount
  (requires (<= amount balance))
  (ensures (<= result balance) (= (+ result amount) balance))
  (- balance amount))

; The callee's requires follows from the condition.
(fn:buy uint32:gold uint32:price
  (ensures (<= result gold))
  (if (>= gold price) (withdraw gold price) gold))

(fn:max int32:a int32:b
  (ensures (>= result a) (>= result b) (or (= result a) (= result b)))
  (if (> a b) a b))

; An invariant carries a fact through the loop.
(fn:count-even uint16:n
  (ensures (<= result n))
  (let (uint16:c 0)
    (for i 0 n
      (invariant (<= c i))
      (if (= (% i 2) 0) (set c (+ c 1))))
    c))

(buy 100 30)
