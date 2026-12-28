/-!
# BMSOrdinal

A minimal computable Bashicu Matrix System (BMS) notation & expansion step,
inspired by `Ember-Institute/YesBMSNow` and `apgoucher/z2_eq_bm4`.

A BMS matrix is a list of columns (`List (List Nat)`).
Examples:
- `()` = `0`
- `(0)` = `1`
- `(0)(0)` = `2`
- `(0)(1)` = `ω`
- `(0)(1)(1)` = `ω * 2`
- `(0)(1)(2)` = `ω^ω`
- `(0,0)(1,1)` = `ε₀`
-/

namespace BMSOrdinal

/-- A column is a list of natural numbers (one per row). -/
abbrev Col := List Nat

/-- A BMS matrix is a list of columns. -/
abbrev Matrix := List Col

/-- Get entry at row `r` of column `c` (defaults to `0`). -/
def getRow (c : Col) (r : Nat) : Nat :=
  c.getD r 0

/-- Find the parent index of column `idx` in row `r`:
the largest `j < idx` such that `matrix[j][r] < matrix[idx][r]`. -/
def findParent (m : Matrix) (idx r : Nat) : Option Nat :=
  let target := getRow (m.getD idx []) r
  let rec go (j : Nat) : Option Nat :=
    if getRow (m.getD j []) r < target then some j
    else match j with
      | 0 => none
      | k + 1 => go k
  match idx with
  | 0 => none
  | k + 1 => go k

/-- Classic BMS examples: -/
def zero : Matrix := []
def one : Matrix := [[0]]
def two : Matrix := [[0], [0]]
def omega0 : Matrix := [[0], [1]]
def omegaPowOmega : Matrix := [[0], [1], [2]]
def epsilon0 : Matrix := [[0, 0], [1, 1]]
def zeta0 : Matrix := [[0, 0, 0], [1, 1, 1]]

/-- Single-row BMS expansion (Hydra/pair sequence rule) at step `n`:
copies the "bad part" starting at the bad root `r`, `n` times. -/
def expand1Row (m : Matrix) (n : Nat) : Matrix :=
  match m.reverse with
  | [] => []
  | last :: revInit =>
    let init := revInit.reverse
    let idx := init.length
    let v := getRow last 0
    if v == 0 then
      init
    else
      match findParent m idx 0 with
      | none => init
      | some r =>
        let good := init.take r
        let bad := init.drop r
        let copies := (List.replicate n bad).flatten
        good ++ copies

-- Watch BMS fundamental sequences compute!
#eval expand1Row one 3           -- []                        (1[3] = 0)
#eval expand1Row omega0 3        -- [[0], [0], [0]]           (ω[3] = 3)
#eval expand1Row omegaPowOmega 2 -- [[0], [1], [1]]           (ω^ω[2] = ...)
#eval findParent omega0 1 0      -- some 0
#eval findParent epsilon0 1 1    -- some 0

end BMSOrdinal
