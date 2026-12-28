> 1st column is structure , other columns is whether it allowed in Acc, WellF, by trich, by trans , by irrefl

Here is the exact matrix showing what each condition allows (`✅`) or forbids (`❌`):

| Structure / Example | `Acc r x` | `WellFounded r` | `trichotomous` | `trans` | `irrefl` | `IsWellOrder` |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: |
| **Self-loop on `x`**<br>(`r x x` holds) | ❌ | ❌ | ✅ | ✅ | ❌ | ❌ |
| **Self-loop elsewhere**<br>(`r y y` holds, `y` not below `x`) | ✅ | ❌ | ✅ | ✅ | ❌ | ❌ |
| **Infinite descent elsewhere**<br>(e.g. `Sum.Lex ℕ ℤ`, looking at `x = inl 5`) | ✅ | ❌ | ✅ | ✅ | ✅ | ❌ |
| **2-cycle below `x`**<br>(`r a b` and `r b a`, no self-loops) | ❌ | ❌ | ✅ | ❌ | ✅ | ❌ |
| **Disconnected points**<br>(empty relation on `{0, 1}`) | ✅ | ✅ | ❌ | ✅ | ✅ | ❌ |
| **Branching tree / partial order**<br>(e.g. `⊂` on `{∅, {a}, {b}}`) | ✅ | ✅ | ❌ | ✅ | ✅ | ❌ |
| **One-step chain**<br>(e.g. `r a b := a + 1 = b` on `ℕ`) | ✅ | ✅ | ❌ | ❌ | ✅ | ❌ |
| **Well-ordered line**<br>(e.g. `Seq1`, `Seq2`, `(Unit, emptyRelation)`) | ✅ | ✅ | ✅ | ✅ | ✅ | ✅ |

A fun detail visible in the table:
* Notice that **`WellFounded r`** already implies **`irrefl`** (no self-loops anywhere).
* **`IsWellOrder`** is simply the intersection of all the columns—the only shape that gets `✅` across the board is a **strictly ordered single line with no infinite descending chains anywhere**.
