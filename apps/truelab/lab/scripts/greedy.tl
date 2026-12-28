; Скрипт просит то, чего приложение не выдаёт.
(extern nil:delete-file uint32:id)

(fn:tick uint32:t
  (delete-file t))
