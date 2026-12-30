; The game lends a player to the script for one call.
(struct:player str[..16]:name int[0..100]:hp uint16:coins)

(extern nil:save player:p)

(fn:hit player:p int[0..100]:dose
  (set (at:hp p) (clamp:int[0..100] (- (at:hp p) dose)))
  (if (= (at:hp p) 0) (set (at:coins p) 0))
  (save p))

; The whole team is an array of structs.
(fn:richest player[]:team
  (requires (> (len team) 0))
  (let (uint24:best 0)
    (for i 0 (len team)
      (invariant (< best (len team)))
      (if (> (at:coins (at team i)) (at:coins (at team best)))
        (set best i)))
    (at:name (at team best))))
