# CodeRun Snow Challenge

1. [Кодерун украшает ёлку](task01/)
2. [Кодерун и выставка ледяных скульптур](task02/)
3. [Кодерун проходит трассы](task03/)
4. [Кодерун и зимний фестиваль](task04/)
5. [Кодерун и снежные классики](task05/)
6. [Кодерун на метеостанции](task06/)
7. [Кодерун прыгает по льдинкам](task07/)
8. [Кодерун и друзья строят снеговика](task08/)
9. [Кодерун на льду](task09/)
10. [Кодерун и змейка Рубика](task10/)

[Общие заметки по решениям](CodeRun_Handoff_RU.md)

## Бенчмарки CodeRun · C#

В таблице — время **зачётного теста на судье CodeRun**, не локальные замеры. «Лучшее» означает лучший зафиксированный результат участника; следующая колонка показывает отдельные проверенные версии, в том числе те, что не побили рекорд.

| Задача | Лучшее, мс | Версии и замеры на CodeRun |
|---|---:|---|
| [01 · Ёлка](task01/) | **83** | Версию на 83 мс не привязал к файлу; [adaptive histogram](task01/task01_managed_adaptive_histogram.cs) — 90 мс. |
| [02 · Ледяные скульптуры](task02/) | [**175**](https://coderun.yandex.ru/seasons/2026-winter/tracks/common/problem/koderun-and-ice-sculpture-exhibition/solutions/1001006b-2467-2f16-786c-6fc7f5019532) | [v22](task02/Skyline_v22.cs) — 296 мс; [v23](task02/Skyline_v23.cs) — 269 мс; [grouped decimal](task02/task02_managed_grouped_decimal.cs) — 175 мс. Тест №68. |
| [03 · Трассы](task03/) | **37** | [v22](task03/Snow3_v22.cs) — 37 мс, тест №33. |
| [04 · Зимний фестиваль](task04/) | **288** | [v18](task04/Festival_v18_Managed.cs) — 288 мс; [v19](task04/Festival_v19_Managed.cs) — 320 мс; [v20](task04/Festival_v20_Managed.cs) — 317 мс. |
| [05 · Снежные классики](task05/) | **177** | [v14](task05/FibonacciSnow_v14.cs) — 177 мс, тест №30; [v23](task05/FibonacciSnow_v23_Managed.cs) — 182 мс. |
| [06 · Метеостанция](task06/) | **366** | [v7](task06/Meteo_v7.cs) — 366 мс на тесте №32; 365 мс на тесте №31. |
| [07 · Льдинки](task07/) | **94** | Версию на 94 мс не привязал к файлу; [v12](task07/task7_v12_reward_cuts_managed.cs) — 106 мс. |
| [08 · Снеговик](task08/) | **77** | Версию на 77 мс не привязал к файлу; [другая зачтённая отправка](https://coderun.yandex.ru/seasons/2026-winter/tracks/common/problem/koderun-and-friends-build-a-snowman/solutions/1001006b-2373-4963-a0ed-87e3c55e40b1) — 111 мс. |
| [09 · На льду](task09/) | **56** | [v34](task09/task9_v34_managed.cs), [v35](task09/task9_v35_managed.cs), [v36](task09/task9_v36_managed.cs) и [v37](task09/task9_v37_ranked_hybrid_managed.cs) — по 56 мс на тесте №9. [История с v15 до v36](task09/README.md). |
| [10 · Змейка Рубика](task10/) | [**110**](https://coderun.yandex.ru/seasons/2026-winter/tracks/common/problem/koderun-and-the-rubiks-snake/solutions/1001006b-2377-6648-2846-8c9429e13ad5) | [v4](task10/task10_v4.cs) — 130 мс; [v5](task10/task10_v5.cs) — 119 мс; [v6](task10/task10_v6.cs) — 110 мс; [v7](task10/task10_v7.cs) — 113 мс. Тест №48. |

Для версий без подтверждённой отправки время не указано. Источники: ссылки на вердикты в таблице, [архив замеров №9](task09/README.md) и [заметки по решениям](CodeRun_Handoff_RU.md).
