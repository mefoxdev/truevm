; A struct: several values of different types under one name.
(struct:player str[..16]:name int[0..100]:hp uint16:coins)

(extern nil:show str:text)

(fn:new str:name
  (requires (<= (len name) 16))
  (ensures (= (at:hp result) 100))
  (type:player name 100 0))

; Fields can stand in contracts. Whoever calls `spend` proves there is enough.
(fn:spend player:p uint16:price
  (requires (<= price (at:coins p)))
  (set (at:coins p) (- (at:coins p) price)))

(fn:describe player:p
  (type:str (at:name p) ": " (at:hp p) " HP, " (at:coins p) " coins"))

(let (player:fox (new "Fox"))
  (set (at:coins fox) 50)
  (spend fox 20)
  (show (describe fox)))
