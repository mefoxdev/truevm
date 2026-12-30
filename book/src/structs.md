# Структуры

Структура — это несколько значений разных типов под одним именем:

```lisp
(struct:player str[..16]:name int[0..100]:hp uint16:coins)

(fn:hit player:p int[0..100]:dose
  (set (at:hp p) (clamp:int[0..100] (- (at:hp p) dose))))

(let (player:fox (type:player "Лиса" 100 0))
  (hit fox 30)
  (at:hp fox))
; => 70 : int8 [0..100]
```

| Запись | Смысл |
|---|---|
| `(struct:player тип:поле ..)` | объявить структуру, на верхнем уровне программы |
| `(type:player "Лиса" 100 0)` | создать, поля по порядку |
| `(at:hp p)` | прочитать поле |
| `(set (at:hp p) 50)` | записать поле |
| `player:p` | параметр или переменная |
| `player[8]:team` `player[]:team` | массив структур |

После объявления `player` — обычный тип. `(at a i)` берёт элемент по номеру, `(at:hp p)` — поле по
имени.

## Поля

Поле — это число, `bool`, массив известной длины или текст. Значение никогда не выйдет за свой тип:

```lisp
(struct:player str[..16]:name int[0..100]:hp)

(type:player "Лиса" 101)
; ошибка: player:hp is int8 [0..100], but this value can be int8 [101..101]
```

`str[..16]` — текст до 16 байт. Предел нужен, чтобы структура занимала известное место. Русская буква
занимает два байта. Что помещается, нужно доказать, как и везде:

```lisp
(struct:player str[..16]:name int[0..100]:hp)

(fn:rename player:p str:name
  (if (<= (len name) 16)
    (set (at:name p) name)))
```

Структура внутри структуры пока не поддерживается.

## Менять можно то, у чего указан тип

Правило то же, что для [массивов](arrays.md). Имя без типа постоянное:

```lisp
(struct:point int16:x int16:y)

(let (p (type:point 1 2)
      point:q p)
  (set (at:x q) 9)
  (+ (at:x p) (at:x q)))
; => 10 : int5 [10..10]
```

`q` — своя копия, поэтому `p` остался прежним. Структуры сравнивают целиком через `=` и `!=`.

## Функции

Внутрь функции структура передаётся без копирования, и изменения видны снаружи. Возвращается копия.

Поля можно писать в контрактах:

```lisp
(struct:player int[0..100]:hp uint16:coins)

(fn:spend player:p uint16:price
  (requires (<= price (at:coins p)))
  (set (at:coins p) (- (at:coins p) price)))

(let (player:fox (type:player 100 50))
  (spend fox 30)
  (spend fox 30))
; ошибка: spend requires: cannot prove: (<= price (at:coins p))
```

После первого вызова о монетах известно только то, что обещает `ensures` функции `spend`, а она ничего
не обещает. Допишите `(ensures ..)` про `(at:coins p)`, и компилятор будет это знать.

Две структуры в параметрах могут оказаться одной и той же. Поэтому запись в поле одной заставляет
компилятор забыть всё, что он знал о другой:

```lisp
(struct:point int16:x int16:y)

(fn:f point:p point:q
  (if (!= (at:x p) 0)
    (do (set (at:x q) 0)
        (/ 100 (at:x p)))
    0))
; ошибка: cannot prove the divisor is not 0
```

## Массив структур

```lisp
(struct:player str[..16]:name uint16:coins)

(fn:total player[]:team
  (let (uint40:sum 0)
    (for i 0 (len team)
      (set sum (clamp:uint40 (+ sum (at:coins (at team i))))))
    sum))

(let (player[3]:team (type:player "?" 5))
  (set (at:coins (at team 0)) 100)
  (set (at team 1) (type:player "Ёж" 7))
  (total team))
; => 112 : uint40
```

`(let (player[3]:team x) ..)` заполняет массив копиями `x`. Разные структуры собирают так:
`(type:player[] a b c)`. Куски через `slice` работают как обычно.

О структурах внутри массива компилятор знает только типы полей. Чтобы проверить поле и потом на него
опереться, дайте ему имя: `(let (n (at:coins (at team i))) ..)`.

## Сколько места

Число и `bool` занимают 8 байт, текст — 8 байт для длины и место под самый длинный, массив — столько
же, сколько [отдельно](arrays.md#сколько-живёт-массив). `player` из первого примера занимает 40 байт.

Как отдать структуру скрипту и получить её обратно, рассказано в главе
[о хосте](host-arrays.md#структуры).
