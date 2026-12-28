# Контракты

Тип говорит, каким бывает одно значение. Контракт говорит, как значения связаны.

```lisp
(fn:withdraw uint32:balance uint32:amount
  (requires (<= amount balance))
  (ensures (= (+ result amount) balance))
  (- balance amount))

(withdraw 100 30)
; => 70 : uint32
```

- `requires` — чего функция требует от вызывающего.
- `ensures` — что она обещает взамен. `result` в нём означает результат функции.

Оба пишутся сразу после параметров. Условий может быть несколько:
`(requires (> a 0) (< a b))`.

## requires доказывает вызывающий

```lisp
(fn:withdraw uint32:balance uint32:amount
  (requires (<= amount balance))
  (- balance amount))

(withdraw 10 30)
; ошибка: withdraw requires: this is false: (<= amount balance)
```

Внутри программы проверок во время работы нет: условие доказано для каждого вызова заранее.
Хост ничего доказать не может, поэтому при его вызове `requires` проверяет сама TrueVM:

```lisp
(fn:withdraw uint32:balance uint32:amount
  (requires (<= amount balance))
  (- balance amount))

; хост: (withdraw 100 30) => 70
; хост: (withdraw 10 30) => остановка: arguments break the requires of withdraw
```

## ensures доказывается один раз

Компилятор проверяет обещание по телу функции, а вызывающий код на него опирается, не
заглядывая внутрь:

```lisp
(fn:turn int[0..47]:pos int[-1..1]:dir
  (ensures (>= (+ pos result) 0) (<= (+ pos result) 47))
  (if (= pos 0) 1
    (if (= pos 47) -1 dir)))

(fn:move int[0..47]:pos int[-1..1]:dir
  (+ pos (turn pos dir)))

(extern nil:draw int[0..47]:x)
(fn:step int[0..47]:pos int[-1..1]:dir
  (draw (move pos dir)))
; ошибка: x is int7 [0..47], but this value can be int7 [-1..48]
```

Почему отказ, если `turn` всё обещает? Обещание есть у `turn`, но не у `move`: для `step`
функция `move` — это только её тип, `int[-1..48]`. Обещание нужно передать дальше:

```lisp
(fn:turn int[0..47]:pos int[-1..1]:dir
  (ensures (>= (+ pos result) 0) (<= (+ pos result) 47))
  (if (= pos 0) 1
    (if (= pos 47) -1 dir)))

(fn:move int[0..47]:pos int[-1..1]:dir
  (ensures (>= result 0) (<= result 47))
  (+ pos (turn pos dir)))

(extern nil:draw int[0..47]:x)
(fn:step int[0..47]:pos int[-1..1]:dir
  (draw (move pos dir)))
```

## Циклы

О переменных, которые меняет цикл, после него известен только тип. Инвариант — условие,
верное перед циклом и после каждого шага, — сохраняет больше:

```lisp
(fn:triple uint8:n
  (ensures (= result (* 3 n)))
  (let (uint16:s 0)
    (for i 0 n
      (invariant (= s (* 3 i)))
      (set s (+ s 3)))
    s))

(triple 14)
; => 42 : uint16
```

Компилятор проверяет инвариант дважды: для начала цикла и для одного произвольного шага. После
цикла `i` дошло до `n`, поэтому `s` равно `3n`.

Без инварианта не прошла бы даже строка с `set`: кажется, что `s` может вырасти за `uint16`.

В `while` инвариант пишется так же, первым в теле. После цикла верны и он, и отрицание
условия.

## prove

`(prove условие)` просит доказать что-то на месте. Кода он не создаёт. Это способ проверить,
понимает ли компилятор то же, что и вы:

```lisp
(fn:f int16:a int16:b
  (if (< a b)
    (prove (> (- b a) 0))))
```

## Что можно писать в условиях

Арифметику, сравнения, `and`, `or`, `not`, параметры и переменные. Вызывать функции нельзя:
контракт не должен ничего менять.
