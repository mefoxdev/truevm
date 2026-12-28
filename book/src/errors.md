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
| ` is an array, not a value` | массив стоит там, где нужно число | `(at a i)`, `(len a)` или передать в функцию |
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

| Сообщение | Go | C |
|---|---|---|
| `out of fuel` | `OutOfFuel` | `TVM_TRAP_FUEL` |
| `stack limit reached` | `StackOverflow` | `TVM_TRAP_STACK` |
| `division by zero` | `DivideByZero` | `TVM_TRAP_DIVISION` |
| ` is out of range` | `OutOfRange` | `TVM_TRAP_RANGE` |
| `arguments break the requires of ` | `RequiresBroken` | `TVM_TRAP_REQUIRES` |
| `host error` | `HostError` | `TVM_TRAP_HOST` |
| `no function named ` | `NoFunction` | `TVM_E_NO_FUNCTION` |
| ` arguments, got ` | `WrongCount` | `TVM_E_ARG_COUNT` |
| ` takes an array, so only the script itself can call it` | `BadArgument` | `TVM_E_ARGUMENT` |

`division by zero` в программе из нашего компилятора случиться не может: делитель уже доказан.
Она бывает только в байткоде, который сделал кто-то другой.
