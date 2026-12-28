; A game mod. It can only touch what the host grants.
(extern nil:print int64:x)

(fn:hit int[0..100]:hp uint8:damage uint4:armor
  (let (dealt (/ damage (+ armor 1)))
    (clamp:int[0..100] (- hp dealt))))

(fn:percent uint16:part uint16:whole
  (if (= whole 0)
    0
    (/ (* part 100) whole)))

(print (hit 100 90 2))
(print (percent 3 4))
