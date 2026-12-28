; A shop's discount rule. The shop calls price; the rule may ask for the stock.
(extern uint32:stock uint16:item)

(fn:price uint32:base uint16:item
  (requires (> base 0))
  (ensures (<= result base))
  (if (> (stock item) 100)
    (- base (/ base 10))
    base))
