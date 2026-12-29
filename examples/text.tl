; Text: what the language gives (literals, slice, =, type:str) and what is
; written with it. Copy what you need.

; The first place of `word` in `text`, or -1.
(fn:find str:text str:word
  (ensures (or (< result 0) (<= (+ result (len word)) (len text))))
  (let (uint24:i 0)
    (while (and (<= (+ i (len word)) (len text))
                (!= (slice text i (+ i (len word))) word))
      (set i (clamp:uint24 (+ i 1))))
    (if (<= (+ i (len word)) (len text)) i -1)))

(fn:starts str:text str:word
  (and (<= (len word) (len text))
       (= (slice text 0 (len word)) word)))

; How many letters: `len` counts bytes, and a Russian letter takes two.
(fn:letters str:text
  (let (uint24:n 0)
    (for i 0 (len text)
      (invariant (<= n i))
      (let (byte (at text i))
        (if (or (< byte 128) (> byte 191)) (set n (+ n 1)))))
    n))

; Everything up to the first space.
(fn:first-word str:text
  (ensures (<= (len result) (len text)))
  (let (space (find text " "))
    (if (< space 0) text (slice text 0 space))))

; Looks like a secret: eight characters or more, with a digit and a letter.
(fn:secret str:word
  (let (bool:digit false bool:letter false)
    (for i 0 (len word)
      (let (c (at word i))
        (if (and (>= c 48) (<= c 57)) (set digit true))
        (if (or (>= c 128) (and (>= c 65) (<= c 90)) (and (>= c 97) (<= c 122)))
          (set letter true))))
    (and digit letter (>= (len word) 8))))

; Does the text give a password away?
(fn:leak str:text
  (let (start (find text "password="))
    (if (< start 0)
      false
      (secret (first-word (slice text (+ start 9) (len text)))))))

(fn:item-name uint8:item
  (if (= item 0) "меч"
    (if (= item 1) "щит" (type:str "предмет №" item))))

(extern nil:show str:text)

(fn:found uint8:item uint16:coins
  (show (type:str "Вы нашли " (item-name item) " и монеты: " coins)))

(found 1 250)
