; Poison hits everyone on the level. Returns how many are still alive.
(fn:poison int[0..100][]:hp uint8:dose
  (ensures (<= result (len hp)))
  (let (uint24:alive 0)
    (for i 0 (len hp)
      (invariant (<= alive i))
      (let (left (clamp:int[0..100] (- (at hp i) dose)))
        (set (at hp i) left)
        (if (> left 0) (set alive (+ alive 1)))))
    alive))
