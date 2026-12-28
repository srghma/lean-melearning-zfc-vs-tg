/-!
# BMSOrdinal

A minimal computable Bashicu Matrix System (BMS) notation & 1-row expansion step,
inspired by `Ember-Institute/YesBMSNow` and `apgoucher/z2_eq_bm4`.

A BMS matrix is a list of columns (`List (List Nat)`).
Examples (1-row PrSS):
- `()` = `0`
- `(0)` = `1`
- `(0)(0)` = `2`
- `(0)(1)` = `ω`
- `(0)(1)(0)(1)` = `ω * 2`
- `(0)(1)(1)` = `ω^2`
- `(0)(1)(2)` = `ω^ω`
2-row / 3-row examples:
- `(0,0)(1,1)` = `ε₀`
- `(0,0,0)(1,1,1)` = limit of `(0,0)(1,1)…(n-1,n-1)` (far past `ζ₀`, `Γ₀`, and Bachmann-Howard)

Note: `expand1Row` implements **1-row PrSS expansion only** (it ignores rows `> 0`).
-/

namespace BMSOrdinal

/-- A column is a list of natural numbers (one per row). -/
abbrev Col := List Nat

/-- A BMS matrix is a list of columns. -/
abbrev Matrix := List Col

/-- Get entry at row `r` of column `c` (defaults to `0`). -/
def getRow (c : Col) (r : Nat) : Nat := c.getD r 0

/--
Find the row-`r` parent of column `idx`:
- For `r = 0`: largest `j < idx` with `m[j][0] < m[idx][0]`.
- For `r > 0`: largest `j < idx` that is a row-`(r - 1)` ancestor of `idx`
  AND satisfies `m[j][r] < m[idx][r]`.
-/
def findParent (m : Matrix) (idx : Nat) : Nat → Option Nat
  | 0 =>
    let target := getRow (m.getD idx []) 0
    let rec go : Nat → Option Nat
      | 0 => none
      | k + 1 =>
        if getRow (m.getD k []) 0 < target then
          some k
        else
          go k
    go idx
  | r + 1 =>
    let target := getRow (m.getD idx []) (r + 1)
    let rec walk (cur fuel : Nat) : Option Nat :=
      match fuel with
      | 0 => none
      | fuel' + 1 =>
        match findParent m cur r with
        | none => none
        | some p =>
          if getRow (m.getD p []) (r + 1) < target then
            some p
          else
            walk p fuel'
    walk idx (idx + 1)

/-- Classic BMS examples: -/
def zero : Matrix := []
def one : Matrix := [[0]]
def two : Matrix := [[0], [0]]
def omega0 : Matrix := [[0], [1]]
def omegaMul2 : Matrix := [[0], [1], [0], [1]]
def omegaSq : Matrix := [[0], [1], [1]]
def omegaPowOmega : Matrix := [[0], [1], [2]]
def epsilon0 : Matrix := [[0, 0], [1, 1]]
def threeRowSeed : Matrix := [[0, 0, 0], [1, 1, 1]]

/--
**1-row PrSS expansion** at step `n` (ignores rows `> 0`):
copies the "bad part" starting at the row-0 bad root `r`, `n` times.
-/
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

-- Watch BMS fundamental sequences & ancestry-aware `findParent`:
#eval expand1Row one 3 -- []                        (1[3] = 0)
#eval expand1Row omega0 3 -- [[0], [0], [0]]           (ω[3] = 3)
#eval expand1Row omegaPowOmega 2 -- [[0], [1], [1]]           (ω^ω[2] = ω²)
#eval findParent omega0 1 0 -- some 0
#eval findParent epsilon0 1 1 -- some 0
-- Regression test: row-0 parent of col 2 is col 0 (NOT col 1), so row-1 parent must be col 0!
#eval findParent [[0, 0], [1, 1], [1, 2]] 2 1 -- some 0

end BMSOrdinal
