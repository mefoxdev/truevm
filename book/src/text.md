# Текст

```lisp
(extern nil:show str:text)

(fn:hit str:name uint16:hp
  (show (type:str name " теряет силы, осталось " hp)))

(hit "Лиса" 40)
; показывает: Лиса теряет силы, осталось 40
```

Строка — это [массив](arrays.md) байтов. `str` — второе имя типа `uint8[]`, поэтому с текстом
работает всё, что работает с массивами: `at`, `len`, цикл `for`, доказательства про индексы.

| Запись | Смысл |
|---|---|
| `"Привет"` | строка |
| `(type:str "HP: " hp)` | собрать строку из строк и чисел |
| `(slice s от до)` | кусок, `до` не входит |
| `(= s "да")` `(!= s "да")` | сравнить |
| `(len s)` | длина в байтах |
| `str:name` | параметр или функция хоста принимает строку |

Внутри кавычек `\"` — кавычка, `\\` — обратная черта, `\n` — новая строка, `\t` — табуляция.
Строка в коде заканчивается на той же строке файла, где началась.

## Байты и буквы

Текст хранится в UTF-8. Латинская буква занимает один байт, русская — два, а `len` считает байты:

```lisp
(len "Привет")
; => 12 : int5 [12..12]
```

Сколько в тексте букв, скажет короткая функция: у байтов, которые продолжают букву, значения от
128 до 191.

```lisp
(fn:letters str:text
  (let (uint24:n 0)
    (for i 0 (len text)
      (invariant (<= n i))
      (let (byte (at text i))
        (if (or (< byte 128) (> byte 191)) (set n (+ n 1)))))
    n))

(letters "Привет")
; => 6 : uint24
```

TrueVM не проверяет, что байты складываются в правильный UTF-8. Испорченный текст от хоста дойдёт до
скрипта как есть, поэтому фильтр увидит его целиком. А если разрезать строку посреди буквы, хост
получит её половину и покажет вместо неё `�`.

Код одной буквы — это элемент строки: `(at "=" 0)`.

## Собрать строку

`(type:str ..)` соединяет строки и числа. Число пишется цифрами:

```lisp
(fn:score int16:won int16:lost
  (type:str won " : " lost))

(score 3 -1)
; => "3 : -1" : uint8[]
```

`type:` работает с любым типом и всегда значит одно: собрать значение этого типа.
С [массивом](arrays.md#разные-значения) и числом — так же.

У `bool` нет текста, выберите его сами: `(if ready "да" "нет")`.

## Кусок строки

`slice` не копирует, а показывает часть той же строки. Границы доказываются, как и индексы:

```lisp
(fn:short str:name
  (if (> (len name) 8) (slice name 0 8) name))

(short "Alexander")
; => "Alexande" : uint8[]
```

```lisp
(fn:short str:name (slice name 0 8))
; ошибка: cannot prove the slice ends inside name
```

## Сравнить и найти

`=` сравнивает строки целиком. Вместе с `slice` этого хватает, чтобы искать:

```lisp
(fn:find str:text str:word
  (ensures (or (< result 0) (<= (+ result (len word)) (len text))))
  (let (uint24:i 0)
    (while (and (<= (+ i (len word)) (len text))
                (!= (slice text i (+ i (len word))) word))
      (set i (clamp:uint24 (+ i 1))))
    (if (<= (+ i (len word)) (len text)) i -1)))

; хост: (find "user=fox password=abc" "password=") => 9
; хост: (find "user=fox" "password=") => -1
; хост: (find "abc" "") => 0
```

`find` возвращает место первого совпадения или `-1`. Контракт обещает, что найденное слово
помещается в текст, поэтому после проверки `(>= start 0)` можно сразу брать `slice` за ним.

Больше и меньше для строк нет: порядок букв зависит от языка.

## Вернуть строку

```lisp
(fn:item-name uint8:item
  (if (= item 0) "меч"
    (if (= item 1) "щит" (type:str "предмет №" item))))

; хост: (item-name 1) => "щит"
; хост: (item-name 7) => "предмет №7"
```

Вызывающий получает свою копию. Память для новых строк берётся из того же стека, что и
переменные, и освобождается сама: в конце каждого шага цикла и при выходе из функции. Сборщика
мусора нет, а если строк слишком много, скрипт остановится с `stack limit reached`.

Топливо на сборку, копирование и сравнение тратится по длине: единица на байт.

## Пример: не выдаёт ли текст пароль

Фильтр получает строку журнала и решает, похоже ли слово после `password=` на секрет:

<!-- file: examples/text.tl -->
```lisp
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
```

```console
$ tvm run examples/text.tl leak 'user=fox password=hunter2024 ok'
true : bool
$ tvm run examples/text.tl leak 'password=short'
false : bool
```

В `examples/text.tl` лежат готовые `find`, `starts`, `letters` и `first-word`. Модулей в языке пока
нет, поэтому нужные функции копируют в свой скрипт.

На машине разработки `leak` проверяет такую строку за 4 мкс, а `find` проходит мегабайт текста за
36 мс. Для текста длиннее 128 КБ хосту нужно
[увеличить стек](safety.md#как-выбрать-лимиты).
