module

public import PaperLib.Computability.Complexity.RealRAM.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Real-RAM Time Complexity, Polynomial-Time Relations, and Geometric Array Encodings

This module defines asymptotic step-count complexity predicates on top of the canonical two-bank
Real RAM (`PaperLib.Computability.RealRAM.Instr`, `State`, `run`, `HaltsIn`), together with
concrete memory encodings for finite Euclidean point lists:

1. **Asymptotic Real-RAM time complexity**:
   - `PaperLib.Computability.RealRAM.ComputableInTime`: existence of a fixed finite program
     `prog : List Instr` and linear overhead constant `C > 0` halting within `C * bound x + C`
     steps from `State.init (enc x).1 (enc x).2` on a state decoding to a valid output `y` with
     `rel x y`.
   - `PaperLib.Computability.RealRAM.ComputableInPolyTime` and
     `PaperLib.Computability.RealRAM.ComputableInPseudopolyTime`: polynomial $O(n^k)$ and
     pseudopolynomial $O(n^k \cdot S^m)$ Real-RAM relation computability.
   - Monotonicity (`ComputableInTime.mono_bound`, `ComputableInTime.mono_rel`), polynomial lifting
     (`ComputableInTime.computableInPolyTime`), and constant-time witness
     (`computableInTime_constVal`).
2. **Canonical Euclidean point-list memory encoding**:
   - `PaperLib.Computability.RealRAM.encodeEuclideanPoints`: writes list length $n$ into `imem 0`
     and stores coordinate $j \in \mathrm{Fin}\, d$ of the $k$-th point into `rmem (k * d + j)`,
     with exact readback lemmas (`encodeEuclideanPoints_imem_zero`,
     `encodeEuclideanPoints_rmem_coord`).

## Main declarations

- `PaperLib.Computability.RealRAM.InputEncoding`, `PaperLib.Computability.RealRAM.OutputSpec`
- `PaperLib.Computability.RealRAM.ComputableInTime`,
  `PaperLib.Computability.RealRAM.ComputableInPolyTime`,
  `PaperLib.Computability.RealRAM.ComputableInPseudopolyTime`
- `PaperLib.Computability.RealRAM.ComputableInTime.mono_bound`,
  `PaperLib.Computability.RealRAM.ComputableInTime.computableInPolyTime`,
  `PaperLib.Computability.RealRAM.computableInTime_constVal`
- `PaperLib.Computability.RealRAM.encodeEuclideanPoints`,
  `PaperLib.Computability.RealRAM.encodeEuclideanPoints_imem_zero`,
  `PaperLib.Computability.RealRAM.encodeEuclideanPoints_rmem_coord`
-/

public section

namespace PaperLib.Computability.RealRAM

/-! ### 1. Asymptotic Real-RAM Time Complexity Predicates -/

section Complexity

universe u v

/-- Initial two-bank Real-RAM memory encoding for inputs of type `α`. -/
abbrev InputEncoding (α : Type u) : Type u :=
  α → (ℕ → ℝ) × (ℕ → ℤ)

/-- Halting-state output decoding relation for outputs of type `β`. -/
abbrev OutputSpec (β : Type v) : Type v :=
  State → β → Prop

/-- A relation `rel : α → β → Prop` is **Real-RAM computable in asymptotic time `bound`** with
respect to input encoding `enc` and output specification `outSpec` if a fixed program
`prog : List Instr` and constant `C > 0` halt within `C * bound x + C` steps on every input `x : α`
in a state representing some `y : β` with `rel x y`. -/
def ComputableInTime {α : Type u} {β : Type v} (enc : InputEncoding α)
    (outSpec : OutputSpec β) (bound : α → ℕ) (rel : α → β → Prop) : Prop :=
  ∃ (prog : List Instr) (C : ℕ), 0 < C ∧
    ∀ x : α, ∃ t ≤ C * bound x + C,
      HaltsIn prog (State.init (enc x).1 (enc x).2) t ∧
        ∃ y : β, rel x y ∧ outSpec (run prog t (State.init (enc x).1 (enc x).2)) y

theorem computableInTime_def {α : Type u} {β : Type v} (enc : InputEncoding α)
    (outSpec : OutputSpec β) (bound : α → ℕ) (rel : α → β → Prop) :
    ComputableInTime enc outSpec bound rel =
      (∃ (prog : List Instr) (C : ℕ), 0 < C ∧
        ∀ x : α, ∃ t ≤ C * bound x + C,
          HaltsIn prog (State.init (enc x).1 (enc x).2) t ∧
            ∃ y : β, rel x y ∧ outSpec (run prog t (State.init (enc x).1 (enc x).2)) y) := by
  rfl

@[grind =]
theorem computableInTime_iff {α : Type u} {β : Type v} {enc : InputEncoding α}
    {outSpec : OutputSpec β} {bound : α → ℕ} {rel : α → β → Prop} :
    ComputableInTime enc outSpec bound rel ↔
      ∃ (prog : List Instr) (C : ℕ), 0 < C ∧
        ∀ x : α, ∃ t ≤ C * bound x + C,
          HaltsIn prog (State.init (enc x).1 (enc x).2) t ∧
            ∃ y : β, rel x y ∧ outSpec (run prog t (State.init (enc x).1 (enc x).2)) y := by
  rfl

/-- Polynomial-time Real-RAM computability in an integer input-size measure `size : α → ℕ`. -/
def ComputableInPolyTime {α : Type u} {β : Type v} (enc : InputEncoding α)
    (outSpec : OutputSpec β) (size : α → ℕ) (rel : α → β → Prop) : Prop :=
  ∃ k : ℕ, ComputableInTime enc outSpec (fun x ↦ size x ^ k) rel

theorem computableInPolyTime_def {α : Type u} {β : Type v} (enc : InputEncoding α)
    (outSpec : OutputSpec β) (size : α → ℕ) (rel : α → β → Prop) :
    ComputableInPolyTime enc outSpec size rel =
      (∃ k : ℕ, ComputableInTime enc outSpec (fun x ↦ size x ^ k) rel) := by
  rfl

@[grind =]
theorem computableInPolyTime_iff {α : Type u} {β : Type v} {enc : InputEncoding α}
    {outSpec : OutputSpec β} {size : α → ℕ} {rel : α → β → Prop} :
    ComputableInPolyTime enc outSpec size rel ↔
      ∃ k : ℕ, ComputableInTime enc outSpec (fun x ↦ size x ^ k) rel := by
  rfl

/-- Pseudopolynomial-time Real-RAM computability in combinatorial size `size` and numeric aspect
ratio / spread parameter `spread`. -/
def ComputableInPseudopolyTime {α : Type u} {β : Type v} (enc : InputEncoding α)
    (outSpec : OutputSpec β) (size spread : α → ℕ) (rel : α → β → Prop) : Prop :=
  ∃ k m : ℕ, ComputableInTime enc outSpec (fun x ↦ size x ^ k * spread x ^ m) rel

theorem computableInPseudopolyTime_def {α : Type u} {β : Type v} (enc : InputEncoding α)
    (outSpec : OutputSpec β) (size spread : α → ℕ) (rel : α → β → Prop) :
    ComputableInPseudopolyTime enc outSpec size spread rel =
      (∃ k m : ℕ, ComputableInTime enc outSpec (fun x ↦ size x ^ k * spread x ^ m) rel) := by
  rfl

@[grind =]
theorem computableInPseudopolyTime_iff {α : Type u} {β : Type v} {enc : InputEncoding α}
    {outSpec : OutputSpec β} {size spread : α → ℕ} {rel : α → β → Prop} :
    ComputableInPseudopolyTime enc outSpec size spread rel ↔
      ∃ k m : ℕ, ComputableInTime enc outSpec (fun x ↦ size x ^ k * spread x ^ m) rel := by
  rfl

/-- Monotonicity of `ComputableInTime` under pointwise domination of the step bound. -/
theorem ComputableInTime.mono_bound {α : Type u} {β : Type v} {enc : InputEncoding α}
    {outSpec : OutputSpec β} {b₁ b₂ : α → ℕ} {rel : α → β → Prop}
    (h : ComputableInTime enc outSpec b₁ rel) (hb : ∀ x, b₁ x ≤ b₂ x) :
    ComputableInTime enc outSpec b₂ rel := by
  rw [computableInTime_iff] at h ⊢
  rcases h with ⟨prog, C, hC, hrun⟩
  refine ⟨prog, C, hC, fun x ↦ ?_⟩
  rcases hrun x with ⟨t, ht, hhalt, hwit⟩
  exact ⟨t, ht.trans (Nat.add_le_add_right (Nat.mul_le_mul_left C (hb x)) C), hhalt, hwit⟩

/-- Monotonicity of `ComputableInTime` under weakening of the target input-output relation. -/
theorem ComputableInTime.mono_rel {α : Type u} {β : Type v} {enc : InputEncoding α}
    {outSpec : OutputSpec β} {bound : α → ℕ} {rel₁ rel₂ : α → β → Prop}
    (h : ComputableInTime enc outSpec bound rel₁)
    (hrel : ∀ x y, rel₁ x y → rel₂ x y) :
    ComputableInTime enc outSpec bound rel₂ := by
  rw [computableInTime_iff] at h ⊢
  rcases h with ⟨prog, C, hC, hrun⟩
  refine ⟨prog, C, hC, fun x ↦ ?_⟩
  rcases hrun x with ⟨t, ht, hhalt, y, hy, hout⟩
  exact ⟨t, ht, hhalt, y, hrel x y hy, hout⟩

/-- Every $O(\mathrm{size}(x)^k)$ Real-RAM algorithm witnesses `ComputableInPolyTime`. -/
theorem ComputableInTime.computableInPolyTime {α : Type u} {β : Type v} {enc : InputEncoding α}
    {outSpec : OutputSpec β} {size : α → ℕ} {k : ℕ} {rel : α → β → Prop}
    (h : ComputableInTime enc outSpec (fun x ↦ size x ^ k) rel) :
    ComputableInPolyTime enc outSpec size rel :=
  computableInPolyTime_iff.mpr ⟨k, h⟩

/-- Every polynomial-time Real-RAM algorithm is also pseudopolynomial-time for any spread
measure. -/
theorem ComputableInPolyTime.computableInPseudopolyTime {α : Type u} {β : Type v}
    {enc : InputEncoding α} {outSpec : OutputSpec β} {size spread : α → ℕ} {rel : α → β → Prop}
    (h : ComputableInPolyTime enc outSpec size rel) :
    ComputableInPseudopolyTime enc outSpec size spread rel := by
  rcases computableInPolyTime_iff.mp h with ⟨k, hk⟩
  refine computableInPseudopolyTime_iff.mpr ⟨k, 0, ?_⟩
  simpa using hk

/-- Concrete $O(1)$ witness: outputting a fixed real constant `v` into `rmem 0` is computable in
time `0` (halting in `2 ≤ 2 * 0 + 2` steps via `constValHaltProg v`). -/
theorem computableInTime_constVal {α : Type u} (enc : InputEncoding α) (v : ℝ) :
    ComputableInTime enc (fun s y ↦ s.rmem 0 = y) (fun _ ↦ 0) (fun _ y ↦ y = v) := by
  rw [computableInTime_iff]
  refine ⟨constValHaltProg v, 2, by decide, fun x ↦ ⟨2, by omega,
    constValHaltProg_haltsIn v (enc x).1 (enc x).2, v, rfl,
    constValHaltProg_rmem_zero v (enc x).1 (enc x).2⟩⟩

end Complexity

/-! ### 2. Canonical Euclidean Point-List Memory Encoding -/

section PointEncoding

/-- Encodes a finite list of points `pts : List (EuclideanSpace ℝ (Fin d))` into two-bank Real-RAM
memory by storing `pts.length` at `imem 0`, dimension `d` at `imem 1`, and coordinate `j < d` of
`pts[k]` at `rmem (k * d + j)` (with `0` elsewhere). -/
noncomputable def encodeEuclideanPoints {d : ℕ} (pts : List (EuclideanSpace ℝ (Fin d))) :
    (ℕ → ℝ) × (ℕ → ℤ) :=
  (fun addr ↦
      if hd : 0 < d then
        match pts[addr / d]? with
        | some p => p ⟨addr % d, Nat.mod_lt addr hd⟩
        | none => 0
      else 0,
    fun idx ↦
      if idx = 0 then (pts.length : ℤ)
      else if idx = 1 then (d : ℤ)
      else 0)

theorem encodeEuclideanPoints_def {d : ℕ} (pts : List (EuclideanSpace ℝ (Fin d))) :
    encodeEuclideanPoints pts =
      (fun addr ↦
          if hd : 0 < d then
            match pts[addr / d]? with
            | some p => p ⟨addr % d, Nat.mod_lt addr hd⟩
            | none => 0
          else 0,
        fun idx ↦
          if idx = 0 then (pts.length : ℤ)
          else if idx = 1 then (d : ℤ)
          else 0) := by
  rfl

@[simp]
theorem encodeEuclideanPoints_imem_zero {d : ℕ} (pts : List (EuclideanSpace ℝ (Fin d))) :
    (encodeEuclideanPoints pts).2 0 = (pts.length : ℤ) := by
  simp [encodeEuclideanPoints_def]

@[simp]
theorem encodeEuclideanPoints_imem_one {d : ℕ} (pts : List (EuclideanSpace ℝ (Fin d))) :
    (encodeEuclideanPoints pts).2 1 = (d : ℤ) := by
  simp [encodeEuclideanPoints_def]

/-- Exact coordinate readback from `encodeEuclideanPoints pts` at address `k * d + j`. -/
@[simp]
theorem encodeEuclideanPoints_rmem_coord {d : ℕ} (pts : List (EuclideanSpace ℝ (Fin d)))
    {k : ℕ} (hk : k < pts.length) (j : Fin d) :
    (encodeEuclideanPoints pts).1 (k * d + j.val) = pts[k] j := by
  have hd : 0 < d := Nat.zero_lt_of_lt j.isLt
  have hdiv : (k * d + j.val) / d = k := by
    rw [mul_comm k d, Nat.mul_add_div hd, Nat.div_eq_of_lt j.isLt, add_zero]
  have hmod : (k * d + j.val) % d = j.val := by
    rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt j.isLt]
  simp [encodeEuclideanPoints_def, hd, hdiv, hk, hmod]

end PointEncoding

end PaperLib.Computability.RealRAM
