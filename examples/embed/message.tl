; Text goes both ways: the script shows messages and gives names back.
(extern nil:show str:text)

(fn:item-name uint8:item
  (if (= item 0) "меч"
    (if (= item 1) "щит" (type:str "предмет №" item))))

(fn:found str:player uint8:item uint16:coins
  (show (type:str player " находит " (item-name item) " и монеты: " coins)))
