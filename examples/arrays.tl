; An index is proved to be inside the array, so reading and writing cannot fail.
(extern nil:print int64:x)

; [] takes any length and int64 takes any narrower integers.
(fn:max int64[]:xs
  (requires (> (len xs) 0))
  (let (int64:best (at xs 0))
    (for i 1 (len xs)
      (let (x (at xs i))
        (if (> x best) (set best x))))
    best))

; Sorts in place. The invariant keeps j inside the array.
(fn:sort int16[]:xs
  (for i 1 (len xs)
    (let (uint24:j i)
      (while (and (> j 0) (> (at xs (- j 1)) (at xs j)))
        (invariant (<= j i))
        (let (x (at xs j))
          (set (at xs j) (at xs (- j 1)))
          (set (at xs (- j 1)) x))
        (set j (- j 1))))))

(fn:demo uint8:seed
  (let (int16[10]:xs 0  uint16:s seed)
    (for i 0 (len xs)
      (set s (% (+ (* s 75) 74) 65521))
      (set (at xs i) (- (% s 100) 50)))
    (sort xs)
    (for i 0 (len xs) (print (at xs i)))
    (max xs)))

(demo 1)
