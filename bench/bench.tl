(fn:fib int[0..40]:n
  (if (< n 2)
    n
    (check:int32 (+ (fib (- n 1)) (fib (- n 2))))))

(fn:sum uint32:n
  (let (int64:acc 0)
    (for i 0 n
      (set acc (wrap:int64 (+ acc i))))
    acc))

(fn:primes uint24:n
  (let (uint24:count 0)
    (for i 2 n
      (let (int[2..16777215]:d 2  bool:prime true)
        (while (and prime (<= (* d d) i))
          (if (= (% i d) 0)
            (set prime false)
            (set d (check:int[2..16777215] (+ d 1)))))
        (if prime (set count (check:uint24 (+ count 1))))))
    count))

(fn:sieve int[2..1000000]:n
  (let (bool[1000000]:composite false  uint24:count 0)
    (for i 2 n
      (if (not (at composite i))
        (let (uint40:j (* i i))
          (set count (check:uint24 (+ count 1)))
          (while (< j n)
            (set (at composite j) true)
            (set j (+ j i))))))
    count))
