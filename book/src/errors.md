# Ошибки и остановки

Сообщения компилятора и TrueVM пока на английском. Здесь — что они значат. Многоточием отмечены
места, где стоят имена и числа из вашей программы.

## При компиляции

| Сообщение | Что случилось | Что делать |
|---|---|---|
| `cannot prove the divisor is not 0` | делитель может быть нулём | проверить его в `if` |
| `, but this value can be ` | значение не помещается в тип | `clamp`, `check` или условие |
| `, but the widest integer is int64` | результат шире 64 бит | сузить операнды или `wrap:int64` |
| `requires: cannot prove`, `ensures: cannot prove` | нет доказательства контракта | [по шагам](unproved.md) |
| `this is false` | доказано, что условие неверно | исправить программу |
| `invariant before the loop` | инвариант неверен до первого шага | проверить начальные значения |
| `invariant after an iteration` | шаг цикла ломает инвариант | усилить или исправить инвариант |
| `a recursive result keeps growing here` | у результата рекурсии нет предела | добавить `check`, `clamp` или `wrap` |
| `the prover's budget ran out` | программа слишком сложна для доказателя | разбить функции |
| `requires can never hold` | условия `requires` противоречат друг другу | исправить их |
| `this check always fails` | `check` не может пройти | исправить границы |
| ` is set inside an operand` | присваивание внутри выражения | вынести его отдельным шагом |
| ` is constant; declare it with a type` | `set` для имени без типа | указать тип в `let` |
| `branches have different types` | ветки `if` дают разное | привести к одному типу |
| `a condition must be bool` | число вместо условия | добавить сравнение |
| ` needs a size` | написано просто `int` | указать размер |
| `cannot prove the index is inside ` | индекс может выйти за границу массива | [проверить его](arrays.md#выйти-за-границу-нельзя) или сузить |
| `the index is always outside ` | такого элемента точно нет | исправить индекс или длину |
| `expected an integer, found an array` | массив или строка там, где нужно число | `(at a i)` или `(len a)` |
| `cannot prove the slice ` | кусок может выйти за границу | [проверить границы](text.md#кусок-строки) |
| `the length of ` | длины массивов не совпадают | исправить длину или проверить `(len a)` |
| ` so it needs an array that has a name` | функция меняет массив, а ей дали строку из кода | создать массив в `let` с типом |
| ` has no field ` | в структуре нет такого поля | исправить имя, список есть в сообщении |
| ` has room for ` | текст может не поместиться в поле | [проверить длину](structs.md#поля) |
| `found a struct` | структура там, где нужно число | взять поле: `(at:поле s)` |
| `a bool has no text` | `bool` внутри `type:str` | `(if x "да" "нет")` |
| `an array of what?` | написано `type:array` | указать тип: `type:uint8[]` |
| ` is never closed` | нет закрывающей скобки или кавычки | добавить её |
| `a contract cannot look inside an array` | `at` в контракте | проверять элементы в коде |
| `and can put any ` | функция записала бы в массив слишком широкие числа | сделать типы элементов одинаковыми |
| ` is too big` | массив не помещается в функцию | уменьшить длину или тип элемента |

## При запуске

| Сообщение | Что случилось |
|---|---|
| `host did not grant ` | хост не выдал функцию из `extern` |
| `, but the host grants (` | функция есть, но типы другие |
| `rejected bytecode` | байткод повреждён или опасен |
| `bad module` | это не байткод TrueVM или он другой версии |

## Во время работы

| Сообщение | Что случилось | Go | C |
|---|---|---|---|
| `out of fuel` | кончилось топливо: цикл или рекурсия не закончились вовремя | `OutOfFuel` | `TVM_TRAP_FUEL` |
| `stack limit reached` | слишком глубокая рекурсия или слишком много массивов и строк | `StackOverflow` | `TVM_TRAP_STACK` |
| `division by zero` | деление на ноль | `DivideByZero` | `TVM_TRAP_DIVISION` |
| ` is out of range` | не прошёл `check`, или число на границе с хостом не поместилось в тип | `OutOfRange` | `TVM_TRAP_RANGE` |
| `arguments break the requires of ` | хост вызвал функцию, нарушив её `requires` | `RequiresBroken` | `TVM_TRAP_REQUIRES` |
| `host error` | функция хоста вернула ошибку | `HostError` | `TVM_TRAP_HOST` |
| `no function named ` | такой функции в скрипте нет | `NoFunction` | `TVM_E_NO_FUNCTION` |
| ` arguments, got ` | хост передал не то число аргументов | `WrongCount` | `TVM_E_ARG_COUNT` |
| ` must be `, `, but it is ` | вместо массива число, наоборот, или массив другой длины | `BadArgument` | `TVM_E_ARGUMENT` |

`division by zero` в программе из нашего компилятора случиться не может: делитель уже доказан.
Она бывает только в байткоде, который сделал кто-то другой.
