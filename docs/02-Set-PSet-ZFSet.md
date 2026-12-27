| PSet presentation | children | becomes in `ZFSet` | `Set` possible? | How to construct in `Set` |
|---|---|---|---|---|
| `∅ₚ = ⟨PEmpty, _⟩` | none | `∅` | ✅ Yes | `(∅ : Set α)` *(i.e. `fun _ => False`)* |
| `one = ⟨PUnit, fun _ => ∅ₚ⟩` | `∅` | `{∅}` — von Neumann `1` | ✅ Yes | `({∅} : Set (Set α))` *(note: type bumped one level!)* |
| `one' = ⟨Bool, fun _ => ∅ₚ⟩` | `∅, ∅` | `{∅}` — same ZFSet, multiplicity lost | ✅ Yes | `Set.range (fun _ : Bool => (∅ : Set α))` *(already `= {∅}`)* |
| `one'' = ⟨Fin 3, fun _ => ∅ₚ⟩` | `∅, ∅, ∅` | `{∅}` — same ZFSet again | ✅ Yes | `Set.range (fun _ : Fin 3 => (∅ : Set α))` *(already `= {∅}`)* |
| `⟨PUnit, fun _ => one⟩` | `{∅}` | `{{∅}}` | ✅ Yes | `({{∅}} : Set (Set (Set α)))` *(bumped two levels!)* |
| `⟨Fin 2, fun _ => one⟩` | `{∅}, {∅}` | `{{∅}}` — same ZFSet, duplicates collapse | ✅ Yes | `Set.range (fun _ : Fin 2 => ({∅} : Set (Set α)))` *(already `= {{∅}}`)* |
| `two = ⟨Bool, fun b => if b then ∅ₚ else one⟩` | `∅, {∅}` | `{∅, {∅}}` — von Neumann `2` | ❌ No | `∅ : Set α` and `{∅} : Set (Set α)` have different types |
| `⟨Bool, fun b => if b then one else ∅ₚ⟩` | `{∅}, ∅` | `{∅, {∅}}` — same ZFSet, order lost | ❌ No | Same type mismatch: can’t mix `Set α` and `Set (Set α)` |
| `upair a b = ⟨PUnit ⊕ PUnit, Sum.elim (fun _ => a) (fun _ => b)⟩` | `a, b` | `{a, b}` (or `{a}` if `a ≈ b`) | ✅ Yes | `({a, b} : Set α)` *(requires `a, b : α` of the same type)* |
| `pair a b = ⟨Fin 2, fun i => if i = 0 then ⟨PUnit, fun _ => a⟩ else upair a b⟩` | `{a}, {a,b}` | `{{a}, {a, b}}` — Kuratowski pair | ✅ Yes | `({{a}, {a, b}} : Set (Set α))` *(works! both `{a}` and `{a, b}` have type `Set α`)* |
| `omega = ⟨Nat, fun n => vn n⟩` | `∅, {∅}, {∅,{∅}}, …` | `ω = {0, 1, 2, …}` | ❌ No | Von Neumann `n` needs `Set^n α`; use `(Set.univ : Set Nat)` instead |
| `sing a = ⟨PUnit, fun _ => a⟩` | `a` | `{a}` | ✅ Yes | `({a} : Set α)` *(for `a : α`)* |
| `three = ⟨Fin 3, fun i => vn i⟩` | `∅, {∅}, {∅,{∅}}` | `{0, 1, 2}` — von Neumann `3` | ❌ No | Needs 3 different nesting levels (`Set α`, `Set (Set α)`, `Set³ α`) |
| `insert a x = ⟨PUnit ⊕ x.Type, Sum.elim (fun _ => a) x.Func⟩` | `a` and children of `x` | `insert a x` (`x ∪ {a}`) | ✅ Yes | `(insert a x : Set α)` *(requires `a : α` and `x : Set α`)* |
| `succ x = insert x x` | `x` and children of `x` | `x ∪ {x}` — von Neumann successor | ❌ No | `x` and its elements cannot have the same type `Set α` |
| `bun x y = ⟨x.Type ⊕ y.Type, Sum.elim x.Func y.Func⟩` | children of `x` and `y` | `x ∪ y` — binary union | ✅ Yes | `(x ∪ y : Set α)` *(requires `x, y : Set α`)* |
| `sUnion x = ⟨Σ b : x.Type, (x.Func b).Type, fun ⟨b, c⟩ => (x.Func b).Func c⟩` | grandchildren of `x` | `⋃ x` — unary union | ✅ Yes | `(⋃₀ x : Set α)` *(for `x : Set (Set α)`)* |
| `powerset x = ⟨x.Type → Prop, fun P => ⟨{b // P b}, fun b => x.Func b.1⟩⟩` | all subsets of `x` | `𝒫(x)` — powerset | ✅ Yes | `(Set.powerset x : Set (Set α))` *(for `x : Set α`)* |
| `sep x P = ⟨{b : x.Type // P (x.Func b)}, fun b => x.Func b.1⟩` | children of `x` satisfying `P` | `{y ∈ x \| P y}` — separation | ✅ Yes | `({y ∈ x \| P y} : Set α)` *(for `x : Set α`, `P : α → Prop`)* |
| `image F x = ⟨x.Type, fun b => F (x.Func b)⟩` | `F(child)` for each child of `x` | `{F y \| y ∈ x}` — replacement / image | ✅ Yes | `(F '' x : Set β)` *(for `x : Set α`, `F : α → β`)* |
| `prod x y = ⟨x.Type × y.Type, fun ⟨a, b⟩ => pair (x.Func a) (y.Func b)⟩` | `(a, b)` for `a ∈ x, b ∈ y` | `x × y` — Cartesian product | ✅ Yes | `(x ×ˢ y : Set (α × β))` *(or `Set (Set (Set α))` if Kuratowski-encoded)* |

### Quick rule of thumb for the `Set` column
* **Uniform nesting depth** (all elements live at the same level: `∅`, `{∅}`, `{{a}, {a, b}}`, `x ∪ y`, `⋃ x`, `𝒫(x)`, `{y ∈ x | P y}`, `F '' x`, `x × y`) $\implies$ **✅ works in `Set`**.
* **Mixed nesting depth** (elements include both a set and a member of that set: `two`, `three`, `succ x`, `omega`) $\implies$ **❌ impossible in `Set`** (requires `PSet` / `ZFSet`).
