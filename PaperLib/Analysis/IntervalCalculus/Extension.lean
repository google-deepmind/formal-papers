module

public import PaperLib.Analysis.IntervalCalculus.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

/-!
# Interval Extensions, Moore Optimality, and Rectangular Complex Intervals

This module extends `PaperLib.Analysis.IntervalCalculus.Basic` with set-valued real interval
arithmetic and division, multivariate interval boxes and united extensions, algebraic interval
expressions with Moore's conservatism and single-occurrence optimality theorems, and rectangular
complex intervals with exact amplitude and argument ranges:

1. **Set-valued interval operations and division**: exact set equality for `+`, `-`, reciprocal,
   and division away from `0`, together with inclusion monotonicity.
2. **Interval boxes, united extensions, and coordinate ranges**: compactness, preconnectedness, and
   monotonicity of `boxSet`, equivalence of `unitedExtensionSet` with set images, and tightness of
   `intervalRange` on compact preconnected sets.
3. **Algebraic interval expressions and Moore's theorems**: natural interval extensions, inclusion
   monotonicity, Moore's conservatism (`unitedExtensionBox_subset_evalInterval`), single-occurrence
   optimality (`coe_evalInterval_eq_unitedExtensionBox`), and concrete dependency vs. optimality
   witnesses.
4. **Rectangular complex intervals**: `ComplexInterval`, exact 4-case `amplitudeInterval`, vertex-
   extremum criterion for `argSet` away from the negative real branch cut, split-interval branch-cut
   decomposition, and concrete amplitude and branch-cut witnesses.

## Main declarations

* `NonemptyInterval`: `coe_add`, `coe_sub`, `invOfNotMemZero`, `divOfNotMemZero`,
  `coe_invOfNotMemZero`, `coe_divOfNotMemZero`, `add_mono_interval`, `sub_mono_interval`,
  `mul_mono_interval`, `divOfNotMemZero_mono`, `boxSet`, `boxSet_mono`, `isCompact_boxSet`,
  `isPreconnected_boxSet`, `boxSet_nonempty`, `IsInclusionMonotonic`, `IsInclusionMonotonic₁`,
  `unitedExtensionSet`, `unitedExtensionBox`, `unitedExtensionSet_eq_image`,
  `unitedExtensionBox_eq_image`, `unitedExtensionSet_mono`, `intervalRange`,
  `subset_intervalRange`, `intervalRange_min`, `coe_intervalRange_of_isPreconnected`.
* `NonemptyInterval.IntervalExpr`: `evalReal`, `WellDefinedOn`, `evalInterval`,
  `evalInterval_mono`, `unitedExtensionBox_subset_evalInterval`, `vars`, `NoRepeatedVars`,
  `coe_evalInterval_eq_unitedExtensionBox`, `intervalRange_eq_evalInterval`,
  `exists_nonoptimal_repeated_expr`, `exists_optimal_linear_expr`.
* `ComplexInterval`: `pure`, `vertices`, `coe_add`, `coe_sub`, `smulReal`, `mem_smulReal_of_mem`,
  `intervalRange`, `subset_intervalRange`, `intervalRange_min`, `amplitudeSet`,
  `amplitudeInterval`, `coe_amplitudeInterval`, `argSet`, `minVertexArg`, `maxVertexArg`,
  `argSet_eq_Icc_vertices_iff`, `argSet_branchCut_eq`, `exists_amplitude_witness`,
  `exists_arg_branchCut_witness`.

## References

* Marco de Angelis, *Exact bounds on the amplitude and phase of the interval discrete Fourier
  transform in polynomial time*, arXiv:2205.13978 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Set Filter Topology
open scoped Pointwise

namespace NonemptyInterval

/-! ### Set-valued interval operations and division -/

@[norm_cast] theorem coe_add (a b : NonemptyInterval ℝ) :
    ((a + b : NonemptyInterval ℝ) : Set ℝ) = (a : Set ℝ) + (b : Set ℝ) :=
  (Set.Icc_add_Icc a.fst_le_snd b.fst_le_snd).symm

@[norm_cast] theorem coe_sub (a b : NonemptyInterval ℝ) :
    ((a - b : NonemptyInterval ℝ) : Set ℝ) = (a : Set ℝ) - (b : Set ℝ) :=
  (Set.Icc_sub_Icc a.fst_le_snd b.fst_le_snd).symm

theorem pos_or_neg_of_notMem_zero {b : NonemptyInterval ℝ} (hb : (0 : ℝ) ∉ b) :
    0 < b.fst ∨ b.snd < 0 := by
  rw [mem_def, not_and_or, not_le, not_le] at hb
  exact hb

/-- Multiplicative inverse of a compact real interval `b` not containing `0`:
`[b.snd⁻¹, b.fst⁻¹]`. -/
noncomputable def invOfNotMemZero (b : NonemptyInterval ℝ) (hb : (0 : ℝ) ∉ b) :
    NonemptyInterval ℝ :=
  ⟨(b.snd⁻¹, b.fst⁻¹), by
    rcases pos_or_neg_of_notMem_zero hb with hpos | hneg
    · exact (inv_le_inv₀ (lt_of_lt_of_le hpos b.fst_le_snd) hpos).mpr b.fst_le_snd
    · exact (inv_le_inv_of_neg hneg (lt_of_le_of_lt b.fst_le_snd hneg)).mpr b.fst_le_snd⟩

@[simp, grind =] theorem fst_invOfNotMemZero (b : NonemptyInterval ℝ) (hb : (0 : ℝ) ∉ b) :
    (invOfNotMemZero b hb).fst = b.snd⁻¹ := rfl

@[simp, grind =] theorem snd_invOfNotMemZero (b : NonemptyInterval ℝ) (hb : (0 : ℝ) ∉ b) :
    (invOfNotMemZero b hb).snd = b.fst⁻¹ := rfl

/-- Division `a / b` on compact real intervals when `(0 : ℝ) ∉ b`, defined by
`a * invOfNotMemZero b hb`. -/
noncomputable def divOfNotMemZero (a b : NonemptyInterval ℝ) (hb : (0 : ℝ) ∉ b) :
    NonemptyInterval ℝ := a * invOfNotMemZero b hb

theorem divOfNotMemZero_def (a b : NonemptyInterval ℝ) (hb : (0 : ℝ) ∉ b) :
    divOfNotMemZero a b hb = a * invOfNotMemZero b hb := rfl

private lemma inv_mem_Icc_of_pos {a b x : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    x ∈ Set.Icc b⁻¹ a⁻¹ ↔ x⁻¹ ∈ Set.Icc a b := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨inv_inv a ▸ (inv_le_inv₀ (inv_pos.mpr ha) (lt_of_lt_of_le (inv_pos.mpr hb) h1)).mpr h2,
      inv_inv b ▸ (inv_le_inv₀ (lt_of_lt_of_le (inv_pos.mpr hb) h1) (inv_pos.mpr hb)).mpr h1⟩
  · rintro ⟨h1, h2⟩
    exact ⟨inv_inv x ▸ (inv_le_inv₀ hb (inv_pos.mpr (inv_pos.mp (lt_of_lt_of_le ha h1)))).mpr h2,
      inv_inv x ▸ (inv_le_inv₀ (inv_pos.mpr (inv_pos.mp (lt_of_lt_of_le ha h1))) ha).mpr h1⟩

@[simp, norm_cast] theorem coe_invOfNotMemZero (b : NonemptyInterval ℝ) (hb : (0 : ℝ) ∉ b) :
    ((invOfNotMemZero b hb : NonemptyInterval ℝ) : Set ℝ) = (b : Set ℝ)⁻¹ := by
  ext x
  simp only [coe_def, fst_invOfNotMemZero, snd_invOfNotMemZero, Set.mem_inv]
  rcases pos_or_neg_of_notMem_zero hb with hpos | hneg
  · exact inv_mem_Icc_of_pos hpos b.fst_le_snd
  · have h := inv_mem_Icc_of_pos (neg_pos.mpr hneg) (neg_le_neg b.fst_le_snd) (x := -x)
    simp only [Set.mem_Icc, inv_neg, neg_le_neg_iff] at h
    rw [Set.mem_Icc, Set.mem_Icc]
    exact (and_comm.trans h).trans and_comm

@[simp, norm_cast] theorem coe_divOfNotMemZero (a b : NonemptyInterval ℝ) (hb : (0 : ℝ) ∉ b) :
    ((divOfNotMemZero a b hb : NonemptyInterval ℝ) : Set ℝ) = (a : Set ℝ) / (b : Set ℝ) := by
  rw [divOfNotMemZero_def, coe_mul, coe_invOfNotMemZero, div_eq_mul_inv]

theorem add_mono_interval {a₁ a₂ b₁ b₂ : NonemptyInterval ℝ} (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) :
    a₁ + b₁ ≤ a₂ + b₂ := ⟨add_le_add ha.1 hb.1, add_le_add ha.2 hb.2⟩

theorem sub_mono_interval {a₁ a₂ b₁ b₂ : NonemptyInterval ℝ} (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) :
    a₁ - b₁ ≤ a₂ - b₂ := ⟨sub_le_sub ha.1 hb.2, sub_le_sub ha.2 hb.1⟩

theorem mul_mono_interval {a₁ a₂ b₁ b₂ : NonemptyInterval ℝ} (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) :
    a₁ * b₁ ≤ a₂ * b₂ :=
  coe_subset_coe.mp (coe_mul a₁ b₁ ▸ coe_mul a₂ b₂ ▸
    Set.mul_subset_mul (coe_subset_coe.mpr ha) (coe_subset_coe.mpr hb))

theorem invOfNotMemZero_mono {b₁ b₂ : NonemptyInterval ℝ}
    (hb : b₁ ≤ b₂) (hb₁ : (0 : ℝ) ∉ b₁) (hb₂ : (0 : ℝ) ∉ b₂) :
    invOfNotMemZero b₁ hb₁ ≤ invOfNotMemZero b₂ hb₂ :=
  coe_subset_coe.mp (coe_invOfNotMemZero b₁ hb₁ ▸ coe_invOfNotMemZero b₂ hb₂ ▸
    Set.inv_subset_inv.mpr (coe_subset_coe.mpr hb))

theorem divOfNotMemZero_mono {a₁ a₂ b₁ b₂ : NonemptyInterval ℝ}
    (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) (hb₁ : (0 : ℝ) ∉ b₁) (hb₂ : (0 : ℝ) ∉ b₂) :
    divOfNotMemZero a₁ b₁ hb₁ ≤ divOfNotMemZero a₂ b₂ hb₂ :=
  mul_mono_interval ha (invOfNotMemZero_mono hb hb₁ hb₂)

/-! ### Interval boxes, united extensions, and coordinate ranges -/

/-- The coordinate box `X 0 × ⋯ × X (n - 1) ⊆ (Fin n → ℝ)` associated to an `n`-tuple of
compact real intervals. -/
def boxSet {n : ℕ} (X : Fin n → NonemptyInterval ℝ) : Set (Fin n → ℝ) := {x | ∀ i, x i ∈ X i}

theorem boxSet_def {n : ℕ} (X : Fin n → NonemptyInterval ℝ) : boxSet X = {x | ∀ i, x i ∈ X i} := rfl

@[simp, grind =] theorem mem_boxSet_iff {n : ℕ} {X : Fin n → NonemptyInterval ℝ} {x : Fin n → ℝ} :
    x ∈ boxSet X ↔ ∀ i, x i ∈ X i := Iff.rfl

theorem boxSet_mono {n : ℕ} {X' X : Fin n → NonemptyInterval ℝ} (h : ∀ i, X' i ≤ X i) :
    boxSet X' ⊆ boxSet X := fun _ hx i ↦ coe_subset_coe.mpr (h i) (hx i)

theorem isCompact_boxSet {n : ℕ} (X : Fin n → NonemptyInterval ℝ) : IsCompact (boxSet X) := by
  have hpi : boxSet X = Set.pi Set.univ fun i ↦ (X i : Set ℝ) := by
    ext x
    simp
  exact hpi ▸ isCompact_univ_pi fun i ↦ isCompact_Icc

theorem isPreconnected_boxSet {n : ℕ} (X : Fin n → NonemptyInterval ℝ) :
    IsPreconnected (boxSet X) := by
  have hconv : Convex ℝ (boxSet X) := fun x hx y hy a b ha hb hab i ↦
    convex_Icc (X i).fst (X i).snd (hx i) (hy i) ha hb hab
  exact hconv.isPreconnected

theorem boxSet_nonempty {n : ℕ} (X : Fin n → NonemptyInterval ℝ) : (boxSet X).Nonempty :=
  ⟨fun i ↦ (X i).fst, fun i ↦ left_mem_Icc.mpr (X i).fst_le_snd⟩

/-- An interval map `F : (Fin n → NonemptyInterval ℝ) → (Fin m → NonemptyInterval ℝ)` is
inclusion monotonic if coordinatewise subboxes map to coordinatewise subboxes. -/
def IsInclusionMonotonic {n m : ℕ}
    (F : (Fin n → NonemptyInterval ℝ) → (Fin m → NonemptyInterval ℝ)) : Prop :=
  ∀ X' X, (∀ i, X' i ≤ X i) → (∀ j, F X' j ≤ F X j)

/-- A scalar-valued interval map `F : (Fin n → NonemptyInterval ℝ) → NonemptyInterval ℝ` is
inclusion monotonic if `X' ≤ X` implies `F X' ≤ F X`. -/
def IsInclusionMonotonic₁ {n : ℕ}
    (F : (Fin n → NonemptyInterval ℝ) → NonemptyInterval ℝ) : Prop :=
  ∀ X' X, (∀ i, X' i ≤ X i) → F X' ≤ F X

/-- The united extension `⋃_{boxSet X ⊆ A} f '' boxSet X` of a function `f : (Fin n → ℝ) → β`
over a domain `A ⊆ (Fin n → ℝ)`. -/
def unitedExtensionSet {n : ℕ} {β : Type*} (f : (Fin n → ℝ) → β) (A : Set (Fin n → ℝ)) : Set β :=
  ⋃ (X : Fin n → NonemptyInterval ℝ) (_ : boxSet X ⊆ A), f '' boxSet X

/-- The united extension of `f : (Fin n → ℝ) → β` over a coordinate interval box `X`. -/
def unitedExtensionBox {n : ℕ} {β : Type*} (f : (Fin n → ℝ) → β)
    (X : Fin n → NonemptyInterval ℝ) : Set β := unitedExtensionSet f (boxSet X)

theorem unitedExtensionSet_eq_image {n : ℕ} {β : Type*} (f : (Fin n → ℝ) → β)
    (A : Set (Fin n → ℝ)) : unitedExtensionSet f A = f '' A := by
  apply Subset.antisymm
  · rintro y hy
    simp only [unitedExtensionSet, mem_iUnion, mem_image, exists_prop] at hy
    rcases hy with ⟨X, hXA, x, hx, rfl⟩
    exact ⟨x, hXA hx, rfl⟩
  · rintro y ⟨x, hxA, rfl⟩
    simp only [unitedExtensionSet, mem_iUnion, mem_image, exists_prop]
    exact ⟨fun i ↦ pure (x i), fun z hz ↦ (funext fun i ↦ mem_pure.mp (hz i)) ▸ hxA,
      x, fun _ ↦ mem_pure.mpr rfl, rfl⟩

theorem unitedExtensionBox_eq_image {n : ℕ} {β : Type*} (f : (Fin n → ℝ) → β)
    (X : Fin n → NonemptyInterval ℝ) : unitedExtensionBox f X = f '' boxSet X :=
  unitedExtensionSet_eq_image f (boxSet X)

theorem unitedExtensionSet_mono {n : ℕ} {β : Type*} (f : (Fin n → ℝ) → β)
    {A' A : Set (Fin n → ℝ)} (h : A' ⊆ A) :
    unitedExtensionSet f A' ⊆ unitedExtensionSet f A := by
  rw [unitedExtensionSet_eq_image, unitedExtensionSet_eq_image]
  exact Set.image_mono h

/-- The tightest compact real interval `[sInf S, sSup S]` enclosing a nonempty bounded set
`S : Set ℝ`. -/
noncomputable def intervalRange (S : Set ℝ) (hne : S.Nonempty) (hbdd : Bornology.IsBounded S) :
    NonemptyInterval ℝ := ⟨(sInf S, sSup S), csInf_le_csSup hne hbdd.bddBelow hbdd.bddAbove⟩

theorem subset_intervalRange (S : Set ℝ) (hne : S.Nonempty) (hbdd : Bornology.IsBounded S) :
    S ⊆ (intervalRange S hne hbdd : Set ℝ) :=
  fun _ hx ↦ ⟨csInf_le hbdd.bddBelow hx, le_csSup hbdd.bddAbove hx⟩

theorem intervalRange_min (S : Set ℝ) (hne : S.Nonempty) (hbdd : Bornology.IsBounded S)
    (I : NonemptyInterval ℝ) (hI : S ⊆ (I : Set ℝ)) : intervalRange S hne hbdd ≤ I :=
  ⟨le_csInf hne fun _ hx ↦ (hI hx).1, csSup_le hne fun _ hx ↦ (hI hx).2⟩

theorem coe_intervalRange_of_isPreconnected (S : Set ℝ) (hne : S.Nonempty)
    (hcomp : IsCompact S) (hconn : IsPreconnected S) :
    (intervalRange S hne hcomp.isBounded : Set ℝ) = S :=
  Subset.antisymm
    (hconn.Icc_subset (hcomp.isClosed.csInf_mem hne hcomp.isBounded.bddBelow)
      (hcomp.isClosed.csSup_mem hne hcomp.isBounded.bddAbove))
    (subset_intervalRange S hne hcomp.isBounded)

/-! ### Algebraic expressions, Moore's conservatism, and single-occurrence optimality -/

/-- Formal algebraic expressions in `n` real variables with constants and arithmetic operations
`+`, `-`, `*`, `/`. -/
inductive IntervalExpr (n : ℕ) : Type
  | var (i : Fin n)
  | const (c : ℝ)
  | add (e₁ e₂ : IntervalExpr n)
  | sub (e₁ e₂ : IntervalExpr n)
  | mul (e₁ e₂ : IntervalExpr n)
  | div (e₁ e₂ : IntervalExpr n)

/-- Pointwise real evaluation of an algebraic expression `e : IntervalExpr n` at `x : Fin n → ℝ`. -/
noncomputable def IntervalExpr.evalReal {n : ℕ} : IntervalExpr n → (Fin n → ℝ) → ℝ
  | .var i, x => x i
  | .const c, _ => c
  | .add e₁ e₂, x => e₁.evalReal x + e₂.evalReal x
  | .sub e₁ e₂, x => e₁.evalReal x - e₂.evalReal x
  | .mul e₁ e₂, x => e₁.evalReal x * e₂.evalReal x
  | .div e₁ e₂, x => e₁.evalReal x / e₂.evalReal x

/-- Total auxiliary interval evaluator returning `0` on division by intervals containing `0`. -/
noncomputable def IntervalExpr.rawEval {n : ℕ} :
    IntervalExpr n → (Fin n → NonemptyInterval ℝ) → NonemptyInterval ℝ
  | .var i, X => X i
  | .const c, _ => pure c
  | .add e₁ e₂, X => e₁.rawEval X + e₂.rawEval X
  | .sub e₁ e₂, X => e₁.rawEval X - e₂.rawEval X
  | .mul e₁ e₂, X => e₁.rawEval X * e₂.rawEval X
  | .div e₁ e₂, X => by
      classical
      exact if hb : (0 : ℝ) ∉ e₂.rawEval X then
        divOfNotMemZero (e₁.rawEval X) (e₂.rawEval X) hb else 0

/-- An algebraic expression `e` is well-defined on an interval box `X` if every divisor
subexpression evaluated on `X` does not contain `0`. -/
def IntervalExpr.WellDefinedOn {n : ℕ} :
    IntervalExpr n → (Fin n → NonemptyInterval ℝ) → Prop
  | .var _, _ => True
  | .const _, _ => True
  | .add e₁ e₂, X => e₁.WellDefinedOn X ∧ e₂.WellDefinedOn X
  | .sub e₁ e₂, X => e₁.WellDefinedOn X ∧ e₂.WellDefinedOn X
  | .mul e₁ e₂, X => e₁.WellDefinedOn X ∧ e₂.WellDefinedOn X
  | .div e₁ e₂, X => e₁.WellDefinedOn X ∧ e₂.WellDefinedOn X ∧ (0 : ℝ) ∉ e₂.rawEval X

/-- Natural interval extension of `e : IntervalExpr n` on a well-defined interval box `X`. -/
noncomputable def IntervalExpr.evalInterval {n : ℕ} (e : IntervalExpr n)
    (X : Fin n → NonemptyInterval ℝ) (_h : e.WellDefinedOn X) : NonemptyInterval ℝ :=
  e.rawEval X

@[simp] theorem IntervalExpr.evalInterval_var {n : ℕ} (i : Fin n)
    (X : Fin n → NonemptyInterval ℝ) (h : (IntervalExpr.var i).WellDefinedOn X) :
    (IntervalExpr.var i).evalInterval X h = X i := rfl

@[simp] theorem IntervalExpr.evalInterval_const {n : ℕ} (c : ℝ)
    (X : Fin n → NonemptyInterval ℝ) (h : (IntervalExpr.const (n := n) c).WellDefinedOn X) :
    (IntervalExpr.const (n := n) c).evalInterval X h = pure c := rfl

@[simp] theorem IntervalExpr.evalInterval_add {n : ℕ} (e₁ e₂ : IntervalExpr n)
    (X : Fin n → NonemptyInterval ℝ) (h : (e₁.add e₂).WellDefinedOn X) :
    (e₁.add e₂).evalInterval X h = e₁.evalInterval X h.1 + e₂.evalInterval X h.2 := rfl

@[simp] theorem IntervalExpr.evalInterval_sub {n : ℕ} (e₁ e₂ : IntervalExpr n)
    (X : Fin n → NonemptyInterval ℝ) (h : (e₁.sub e₂).WellDefinedOn X) :
    (e₁.sub e₂).evalInterval X h = e₁.evalInterval X h.1 - e₂.evalInterval X h.2 := rfl

@[simp] theorem IntervalExpr.evalInterval_mul {n : ℕ} (e₁ e₂ : IntervalExpr n)
    (X : Fin n → NonemptyInterval ℝ) (h : (e₁.mul e₂).WellDefinedOn X) :
    (e₁.mul e₂).evalInterval X h = e₁.evalInterval X h.1 * e₂.evalInterval X h.2 := rfl

@[simp] theorem IntervalExpr.evalInterval_div {n : ℕ} (e₁ e₂ : IntervalExpr n)
    (X : Fin n → NonemptyInterval ℝ) (h : (e₁.div e₂).WellDefinedOn X) :
    (e₁.div e₂).evalInterval X h =
      divOfNotMemZero (e₁.evalInterval X h.1) (e₂.evalInterval X h.2.1) h.2.2 := by
  classical
  exact dite_eq_left h.2.2

private theorem IntervalExpr.wellDefinedOn_and_rawEval_mono {n : ℕ} (e : IntervalExpr n) :
    ∀ {X' X : Fin n → NonemptyInterval ℝ}, (∀ i, X' i ≤ X i) →
      e.WellDefinedOn X → e.WellDefinedOn X' ∧ e.rawEval X' ≤ e.rawEval X := by
  induction e with
  | var i => intro _ _ hsub _; exact ⟨trivial, hsub i⟩
  | const c => intro _ _ _ _; exact ⟨trivial, le_rfl⟩
  | add e₁ e₂ ih₁ ih₂ =>
    intro X' X hsub hX
    exact ⟨⟨(ih₁ hsub hX.1).1, (ih₂ hsub hX.2).1⟩,
      add_mono_interval (ih₁ hsub hX.1).2 (ih₂ hsub hX.2).2⟩
  | sub e₁ e₂ ih₁ ih₂ =>
    intro X' X hsub hX
    exact ⟨⟨(ih₁ hsub hX.1).1, (ih₂ hsub hX.2).1⟩,
      sub_mono_interval (ih₁ hsub hX.1).2 (ih₂ hsub hX.2).2⟩
  | mul e₁ e₂ ih₁ ih₂ =>
    intro X' X hsub hX
    exact ⟨⟨(ih₁ hsub hX.1).1, (ih₂ hsub hX.2).1⟩,
      mul_mono_interval (ih₁ hsub hX.1).2 (ih₂ hsub hX.2).2⟩
  | div e₁ e₂ ih₁ ih₂ =>
    classical
    intro X' X hsub hX
    obtain ⟨h1', hm1⟩ := ih₁ hsub hX.1
    obtain ⟨h2', hm2⟩ := ih₂ hsub hX.2.1
    have hb1 : (0 : ℝ) ∉ e₂.rawEval X' := fun h0 ↦ hX.2.2 (coe_subset_coe.mpr hm2 h0)
    refine ⟨⟨h1', h2', hb1⟩, ?_⟩
    dsimp only [rawEval]
    rw [dite_eq_left hb1, dite_eq_left hX.2.2]
    exact divOfNotMemZero_mono hm1 hm2 hb1 hX.2.2

theorem IntervalExpr.wellDefinedOn_mono {n : ℕ} (e : IntervalExpr n)
    {X' X : Fin n → NonemptyInterval ℝ} (hsub : ∀ i, X' i ≤ X i)
    (hX : e.WellDefinedOn X) : e.WellDefinedOn X' :=
  (e.wellDefinedOn_and_rawEval_mono hsub hX).1

theorem IntervalExpr.evalInterval_mono {n : ℕ} (e : IntervalExpr n)
    {X' X : Fin n → NonemptyInterval ℝ} (hsub : ∀ i, X' i ≤ X i)
    (hX : e.WellDefinedOn X)
    (hX' : e.WellDefinedOn X' := e.wellDefinedOn_mono hsub hX) :
    e.evalInterval X' hX' ≤ e.evalInterval X hX :=
  (e.wellDefinedOn_and_rawEval_mono hsub hX).2

theorem IntervalExpr.evalReal_mem_evalInterval {n : ℕ} (e : IntervalExpr n)
    (X : Fin n → NonemptyInterval ℝ) (hX : e.WellDefinedOn X)
    {x : Fin n → ℝ} (hx : x ∈ boxSet X) :
    e.evalReal x ∈ e.evalInterval X hX := by
  induction e with
  | var i => exact hx i
  | const c => exact mem_pure.mpr rfl
  | add e₁ e₂ ih₁ ih₂ =>
    exact ⟨add_le_add (ih₁ hX.1).1 (ih₂ hX.2).1, add_le_add (ih₁ hX.1).2 (ih₂ hX.2).2⟩
  | sub e₁ e₂ ih₁ ih₂ =>
    exact ⟨sub_le_sub (ih₁ hX.1).1 (ih₂ hX.2).2, sub_le_sub (ih₁ hX.1).2 (ih₂ hX.2).1⟩
  | mul e₁ e₂ ih₁ ih₂ => exact mem_mul_of_mem (ih₁ hX.1) (ih₂ hX.2)
  | div e₁ e₂ ih₁ ih₂ =>
    classical
    dsimp only [evalInterval, rawEval]
    rw [dite_eq_left hX.2.2, ← SetLike.mem_coe, coe_divOfNotMemZero]
    exact Set.div_mem_div (ih₁ hX.1) (ih₂ hX.2.1)

/-- **Moore's Fundamental Theorem of Interval Analysis (Conservatism)**: the united extension of
`e.evalReal` over a well-defined box `X` is contained in `e.evalInterval X hX`. -/
theorem IntervalExpr.unitedExtensionBox_subset_evalInterval {n : ℕ} (e : IntervalExpr n)
    (X : Fin n → NonemptyInterval ℝ) (hX : e.WellDefinedOn X) :
    unitedExtensionBox e.evalReal X ⊆ e.evalInterval X hX :=
  (unitedExtensionBox_eq_image e.evalReal X) ▸
    fun _ ⟨_, hx, h⟩ ↦ h ▸ e.evalReal_mem_evalInterval X hX hx

/-- The finite set of variable indices occurring in `e : IntervalExpr n`. -/
def IntervalExpr.vars {n : ℕ} : IntervalExpr n → Finset (Fin n)
  | .var i => {i}
  | .const _ => ∅
  | .add e₁ e₂ => e₁.vars ∪ e₂.vars
  | .sub e₁ e₂ => e₁.vars ∪ e₂.vars
  | .mul e₁ e₂ => e₁.vars ∪ e₂.vars
  | .div e₁ e₂ => e₁.vars ∪ e₂.vars

/-- `e : IntervalExpr n` has no repeated variable occurrences if the variable sets of the two
subexpressions at every binary node are disjoint. -/
def IntervalExpr.NoRepeatedVars {n : ℕ} : IntervalExpr n → Prop
  | .var _ => True
  | .const _ => True
  | .add e₁ e₂ => e₁.NoRepeatedVars ∧ e₂.NoRepeatedVars ∧ Disjoint e₁.vars e₂.vars
  | .sub e₁ e₂ => e₁.NoRepeatedVars ∧ e₂.NoRepeatedVars ∧ Disjoint e₁.vars e₂.vars
  | .mul e₁ e₂ => e₁.NoRepeatedVars ∧ e₂.NoRepeatedVars ∧ Disjoint e₁.vars e₂.vars
  | .div e₁ e₂ => e₁.NoRepeatedVars ∧ e₂.NoRepeatedVars ∧ Disjoint e₁.vars e₂.vars

private theorem IntervalExpr.evalReal_eqOn_vars {n : ℕ} (e : IntervalExpr n)
    {x y : Fin n → ℝ} (h : ∀ i ∈ e.vars, x i = y i) : e.evalReal x = e.evalReal y := by
  induction e with
  | var i => exact h i (Finset.mem_singleton_self i)
  | const _ => rfl
  | add e₁ e₂ ih₁ ih₂ | sub e₁ e₂ ih₁ ih₂ | mul e₁ e₂ ih₁ ih₂ | div e₁ e₂ ih₁ ih₂ =>
    simp only [evalReal]
    rw [ih₁ fun i hi ↦ h i (Finset.mem_union_left _ hi),
      ih₂ fun i hi ↦ h i (Finset.mem_union_right _ hi)]

private theorem IntervalExpr.exists_glue_boxSet {n : ℕ} (e₁ e₂ : IntervalExpr n)
    (X : Fin n → NonemptyInterval ℝ) (hdisj : Disjoint e₁.vars e₂.vars)
    {x₁ x₂ : Fin n → ℝ} (hx₁ : x₁ ∈ boxSet X) (hx₂ : x₂ ∈ boxSet X) :
    ∃ x ∈ boxSet X, e₁.evalReal x = e₁.evalReal x₁ ∧ e₂.evalReal x = e₂.evalReal x₂ := by
  classical
  let x : Fin n → ℝ := fun i ↦ if i ∈ e₁.vars then x₁ i else x₂ i
  refine ⟨x, fun i ↦ ?_, e₁.evalReal_eqOn_vars fun i hi ↦ by simp [x, hi],
    e₂.evalReal_eqOn_vars fun i hi ↦ by simp [x, Finset.disjoint_right.mp hdisj hi]⟩
  by_cases hi : i ∈ e₁.vars <;> simp [x, hi, hx₁ i, hx₂ i]

private theorem IntervalExpr.glue_binop_image {n : ℕ} (e₁ e₂ : IntervalExpr n)
    (X : Fin n → NonemptyInterval ℝ) (hdisj : Disjoint e₁.vars e₂.vars)
    (op : ℝ → ℝ → ℝ) {S₁ S₂ : Set ℝ}
    (h1 : S₁ ⊆ e₁.evalReal '' boxSet X) (h2 : S₂ ⊆ e₂.evalReal '' boxSet X) :
    Set.image2 op S₁ S₂ ⊆ (fun x ↦ op (e₁.evalReal x) (e₂.evalReal x)) '' boxSet X := by
  rintro _ ⟨y₁, hy₁, y₂, hy₂, rfl⟩
  rcases h1 hy₁ with ⟨x₁, hx₁, rfl⟩
  rcases h2 hy₂ with ⟨x₂, hx₂, rfl⟩
  obtain ⟨x, hx, he1, he2⟩ := IntervalExpr.exists_glue_boxSet e₁ e₂ X hdisj hx₁ hx₂
  exact ⟨x, hx, by simp [he1, he2]⟩

/-- **Moore's Single-Occurrence Optimality Theorem**: when `e` contains no repeated variables
(`e.NoRepeatedVars`) and is well-defined on `X`, its natural interval evaluation equals the exact
range `unitedExtensionBox e.evalReal X`. -/
theorem IntervalExpr.coe_evalInterval_eq_unitedExtensionBox {n : ℕ} (e : IntervalExpr n)
    (X : Fin n → NonemptyInterval ℝ) (hX : e.WellDefinedOn X) (hnorep : e.NoRepeatedVars) :
    (e.evalInterval X hX : Set ℝ) = unitedExtensionBox e.evalReal X := by
  apply Subset.antisymm
  · rw [unitedExtensionBox_eq_image]
    induction e with
    | var i =>
      intro y hy
      classical
      refine ⟨Function.update (fun j ↦ (X j).fst) i y, fun j ↦ ?_, by simp [evalReal]⟩
      by_cases hj : j = i
      · subst hj
        simpa using hy
      · rw [Function.update_of_ne hj]
        exact left_mem_Icc.mpr (X j).fst_le_snd
    | const c =>
      intro y hy
      rw [evalInterval_const, coe_pure, mem_singleton_iff] at hy
      obtain ⟨x₀, hx₀⟩ := boxSet_nonempty X
      exact ⟨x₀, hx₀, hy.symm⟩
    | add e₁ e₂ ih₁ ih₂ =>
      rw [evalInterval_add, coe_add, ← Set.image2_add]
      exact IntervalExpr.glue_binop_image e₁ e₂ X hnorep.2.2 (· + ·)
        (ih₁ hX.1 hnorep.1) (ih₂ hX.2 hnorep.2.1)
    | sub e₁ e₂ ih₁ ih₂ =>
      rw [evalInterval_sub, coe_sub, ← Set.image2_sub]
      exact IntervalExpr.glue_binop_image e₁ e₂ X hnorep.2.2 (· - ·)
        (ih₁ hX.1 hnorep.1) (ih₂ hX.2 hnorep.2.1)
    | mul e₁ e₂ ih₁ ih₂ =>
      rw [evalInterval_mul, coe_mul, ← Set.image2_mul]
      exact IntervalExpr.glue_binop_image e₁ e₂ X hnorep.2.2 (· * ·)
        (ih₁ hX.1 hnorep.1) (ih₂ hX.2 hnorep.2.1)
    | div e₁ e₂ ih₁ ih₂ =>
      classical
      dsimp only [evalInterval, rawEval]
      rw [dite_eq_left hX.2.2, coe_divOfNotMemZero, ← Set.image2_div]
      exact IntervalExpr.glue_binop_image e₁ e₂ X hnorep.2.2 (· / ·)
        (ih₁ hX.1 hnorep.1) (ih₂ hX.2.1 hnorep.2.1)
  · exact e.unitedExtensionBox_subset_evalInterval X hX

theorem IntervalExpr.unitedExtensionBox_nonempty {n : ℕ} (e : IntervalExpr n)
    (X : Fin n → NonemptyInterval ℝ) : (unitedExtensionBox e.evalReal X).Nonempty :=
  (unitedExtensionBox_eq_image e.evalReal X) ▸ (boxSet_nonempty X).image e.evalReal

theorem IntervalExpr.isBounded_unitedExtensionBox {n : ℕ} (e : IntervalExpr n)
    (X : Fin n → NonemptyInterval ℝ) (hX : e.WellDefinedOn X) :
    Bornology.IsBounded (unitedExtensionBox e.evalReal X) :=
  (Metric.isBounded_Icc (e.evalInterval X hX).fst (e.evalInterval X hX).snd).subset
    (e.unitedExtensionBox_subset_evalInterval X hX)

theorem IntervalExpr.intervalRange_eq_evalInterval {n : ℕ} (e : IntervalExpr n)
    (X : Fin n → NonemptyInterval ℝ) (hX : e.WellDefinedOn X) (hnorep : e.NoRepeatedVars)
    (hne : (unitedExtensionBox e.evalReal X).Nonempty)
    (hbdd : Bornology.IsBounded (unitedExtensionBox e.evalReal X)) :
    intervalRange (unitedExtensionBox e.evalReal X) hne hbdd = e.evalInterval X hX :=
  le_antisymm (intervalRange_min _ hne hbdd _ (e.unitedExtensionBox_subset_evalInterval X hX))
    (coe_subset_coe.mp ((e.coe_evalInterval_eq_unitedExtensionBox X hX hnorep).symm ▸
      subset_intervalRange _ hne hbdd))

/-- Dependency problem witness: for `e(x) = x - x` on `X = [0, 1]`, `e` has repeated variables
and `unitedExtensionBox e.evalReal X = {0}` is strictly contained in `[-1, 1]`. -/
theorem exists_nonoptimal_repeated_expr :
    ∃ (e : IntervalExpr 1) (X : Fin 1 → NonemptyInterval ℝ) (hX : e.WellDefinedOn X),
      ¬ e.NoRepeatedVars ∧ unitedExtensionBox e.evalReal X ⊂ (e.evalInterval X hX : Set ℝ) := by
  let e : IntervalExpr 1 := .sub (.var 0) (.var 0)
  let X : Fin 1 → NonemptyInterval ℝ := fun _ ↦ ⟨(0, 1), by norm_num⟩
  have hX : e.WellDefinedOn X := ⟨trivial, trivial⟩
  refine ⟨e, X, hX, by simp [e, IntervalExpr.NoRepeatedVars, IntervalExpr.vars],
    ⟨e.unitedExtensionBox_subset_evalInterval X hX, fun hsub ↦ ?_⟩⟩
  have h1_mem : (1 : ℝ) ∈ (e.evalInterval X hX : Set ℝ) := by
    change (1 : ℝ) ∈ Set.Icc ((0 : ℝ) - 1) (1 - 0)
    norm_num
  obtain ⟨_, _, hx⟩ := (unitedExtensionBox_eq_image e.evalReal X) ▸ hsub h1_mem
  simp [e, IntervalExpr.evalReal] at hx

/-- Optimality witness: for the linear expression `e(x₀, x₁) = 2 * x₀ + x₁` on
`X = ([1, 3], [-2, 4])`, `e.NoRepeatedVars` holds and natural interval evaluation equals the
united extension `[0, 10]`. -/
theorem exists_optimal_linear_expr :
    ∃ (e : IntervalExpr 2) (X : Fin 2 → NonemptyInterval ℝ) (hX : e.WellDefinedOn X),
      e.NoRepeatedVars ∧ (e.evalInterval X hX : Set ℝ) = unitedExtensionBox e.evalReal X := by
  let e : IntervalExpr 2 := .add (.mul (.const 2) (.var 0)) (.var 1)
  let X : Fin 2 → NonemptyInterval ℝ := ![⟨(1, 3), by norm_num⟩, ⟨(-2, 4), by norm_num⟩]
  have hX : e.WellDefinedOn X := ⟨⟨trivial, trivial⟩, trivial⟩
  have hnorep : e.NoRepeatedVars := by simp [e, IntervalExpr.NoRepeatedVars, IntervalExpr.vars]
  exact ⟨e, X, hX, hnorep, e.coe_evalInterval_eq_unitedExtensionBox X hX hnorep⟩

end NonemptyInterval

/-! ### Rectangular complex intervals -/

/-- A rectangular complex interval `I = I.re × I.im ⊆ ℂ` specified by compact real intervals for
its real and imaginary parts. -/
@[ext]
structure ComplexInterval where
  /-- Compact real interval for the real part. -/
  re : NonemptyInterval ℝ
  /-- Compact real interval for the imaginary part. -/
  im : NonemptyInterval ℝ

namespace ComplexInterval

instance : SetLike ComplexInterval ℂ where
  coe I := {z : ℂ | z.re ∈ I.re ∧ z.im ∈ I.im}
  coe_injective I J h := by
    have hsub : ∀ A B : ComplexInterval,
        ({z : ℂ | z.re ∈ A.re ∧ z.im ∈ A.im} : Set ℂ) =
          {z : ℂ | z.re ∈ B.re ∧ z.im ∈ B.im} → A.re ≤ B.re ∧ A.im ≤ B.im := fun A B hab ↦
      ⟨NonemptyInterval.coe_subset_coe.mp fun x hx ↦
          ((Set.ext_iff.mp hab ⟨x, A.im.fst⟩).mp ⟨hx, left_mem_Icc.mpr A.im.fst_le_snd⟩).1,
        NonemptyInterval.coe_subset_coe.mp fun y hy ↦
          ((Set.ext_iff.mp hab ⟨A.re.fst, y⟩).mp ⟨left_mem_Icc.mpr A.re.fst_le_snd, hy⟩).2⟩
    exact ComplexInterval.ext (le_antisymm (hsub I J h).1 (hsub J I h.symm).1)
      (le_antisymm (hsub I J h).2 (hsub J I h.symm).2)

@[simp, grind =] theorem mem_def (I : ComplexInterval) (z : ℂ) :
    z ∈ I ↔ z.re ∈ I.re ∧ z.im ∈ I.im := Iff.rfl

theorem mk_mem_iff (I : ComplexInterval) (x y : ℝ) :
    (⟨x, y⟩ : ℂ) ∈ I ↔ x ∈ I.re ∧ y ∈ I.im := Iff.rfl

theorem nonempty (I : ComplexInterval) : (I : Set ℂ).Nonempty :=
  ⟨⟨I.re.fst, I.im.fst⟩, left_mem_Icc.mpr I.re.fst_le_snd, left_mem_Icc.mpr I.im.fst_le_snd⟩

theorem isPreconnected_coe (I : ComplexInterval) : IsPreconnected (I : Set ℂ) := by
  have hconv : Convex ℝ (I : Set ℂ) := fun z hz w hw a b ha hb hab ↦ by
    simp only [SetLike.mem_coe, mem_def, Complex.add_re, Complex.add_im, Complex.smul_re,
      Complex.smul_im, smul_eq_mul]
    exact ⟨convex_Icc I.re.fst I.re.snd hz.1 hw.1 ha hb hab,
      convex_Icc I.im.fst I.im.snd hz.2 hw.2 ha hb hab⟩
  exact hconv.isPreconnected

instance : PartialOrder ComplexInterval where
  le I J := I.re ≤ J.re ∧ I.im ≤ J.im
  le_refl _ := ⟨le_rfl, le_rfl⟩
  le_trans _ _ _ h1 h2 := ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩
  le_antisymm _ _ h1 h2 := ComplexInterval.ext (le_antisymm h1.1 h2.1) (le_antisymm h1.2 h2.2)

theorem le_iff_subset {I J : ComplexInterval} : I ≤ J ↔ (I : Set ℂ) ⊆ (J : Set ℂ) :=
  ⟨fun ⟨hre, him⟩ _ hz ↦
      ⟨NonemptyInterval.coe_subset_coe.mpr hre hz.1, NonemptyInterval.coe_subset_coe.mpr him hz.2⟩,
    fun hsub ↦ ⟨NonemptyInterval.coe_subset_coe.mp fun x hx ↦
        (@hsub ⟨x, I.im.fst⟩ ⟨hx, left_mem_Icc.mpr I.im.fst_le_snd⟩).1,
      NonemptyInterval.coe_subset_coe.mp fun y hy ↦
        (@hsub ⟨I.re.fst, y⟩ ⟨left_mem_Icc.mpr I.re.fst_le_snd, hy⟩).2⟩⟩

/-- Degenerate rectangular complex interval `{z}` at `z : ℂ`. -/
def pure (z : ℂ) : ComplexInterval := ⟨NonemptyInterval.pure z.re, NonemptyInterval.pure z.im⟩

@[simp] theorem pure_re (z : ℂ) : (pure z).re = NonemptyInterval.pure z.re := rfl

@[simp] theorem pure_im (z : ℂ) : (pure z).im = NonemptyInterval.pure z.im := rfl

theorem mem_pure {z w : ℂ} : w ∈ pure z ↔ w = z := by simp [pure, Complex.ext_iff]

/-- The four corner vertices of a rectangular complex interval `I` in counterclockwise order. -/
def vertices (I : ComplexInterval) : Fin 4 → ℂ
  | 0 => ⟨I.re.fst, I.im.fst⟩
  | 1 => ⟨I.re.snd, I.im.fst⟩
  | 2 => ⟨I.re.snd, I.im.snd⟩
  | 3 => ⟨I.re.fst, I.im.snd⟩

theorem vertex_mem (I : ComplexInterval) (k : Fin 4) : I.vertices k ∈ I := by
  fin_cases k
  · exact ⟨left_mem_Icc.mpr I.re.fst_le_snd, left_mem_Icc.mpr I.im.fst_le_snd⟩
  · exact ⟨right_mem_Icc.mpr I.re.fst_le_snd, left_mem_Icc.mpr I.im.fst_le_snd⟩
  · exact ⟨right_mem_Icc.mpr I.re.fst_le_snd, right_mem_Icc.mpr I.im.fst_le_snd⟩
  · exact ⟨left_mem_Icc.mpr I.re.fst_le_snd, right_mem_Icc.mpr I.im.fst_le_snd⟩

instance : Zero ComplexInterval := ⟨⟨0, 0⟩⟩

@[simp] theorem zero_re : (0 : ComplexInterval).re = 0 := rfl

@[simp] theorem zero_im : (0 : ComplexInterval).im = 0 := rfl

theorem mem_zero_iff {z : ℂ} : z ∈ (0 : ComplexInterval) ↔ z = 0 := by
  simp only [mem_def, zero_re, zero_im, NonemptyInterval.mem_def, NonemptyInterval.toProd_zero,
    Prod.fst_zero, Prod.snd_zero, Complex.ext_iff, Complex.zero_re, Complex.zero_im]
  exact ⟨fun ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ ↦ ⟨le_antisymm h2 h1, le_antisymm h4 h3⟩,
    fun ⟨h1, h2⟩ ↦ ⟨⟨h1.ge, h1.le⟩, ⟨h2.ge, h2.le⟩⟩⟩

instance : Add ComplexInterval := ⟨fun I J ↦ ⟨I.re + J.re, I.im + J.im⟩⟩

@[simp] theorem add_re (I J : ComplexInterval) : (I + J).re = I.re + J.re := rfl

@[simp] theorem add_im (I J : ComplexInterval) : (I + J).im = I.im + J.im := rfl

@[simp, norm_cast] theorem coe_add (I J : ComplexInterval) :
    ((I + J : ComplexInterval) : Set ℂ) = (I : Set ℂ) + (J : Set ℂ) := by
  ext ⟨x, y⟩
  simp only [SetLike.mem_coe, mem_def, add_re, add_im]
  rw [← SetLike.mem_coe, ← SetLike.mem_coe, NonemptyInterval.coe_add, NonemptyInterval.coe_add,
    Set.mem_add, Set.mem_add, Set.mem_add]
  exact ⟨fun ⟨⟨x₁, hx₁, x₂, hx₂, hx⟩, ⟨y₁, hy₁, y₂, hy₂, hy⟩⟩ ↦
      ⟨⟨x₁, y₁⟩, ⟨hx₁, hy₁⟩, ⟨x₂, y₂⟩, ⟨hx₂, hy₂⟩, Complex.ext hx hy⟩,
    fun ⟨⟨x₁, y₁⟩, ⟨hx₁, hy₁⟩, ⟨x₂, y₂⟩, ⟨hx₂, hy₂⟩, h⟩ ↦
      ⟨⟨x₁, hx₁, x₂, hx₂, congrArg Complex.re h⟩, ⟨y₁, hy₁, y₂, hy₂, congrArg Complex.im h⟩⟩⟩

instance : Sub ComplexInterval := ⟨fun I J ↦ ⟨I.re - J.re, I.im - J.im⟩⟩

@[simp] theorem sub_re (I J : ComplexInterval) : (I - J).re = I.re - J.re := rfl

@[simp] theorem sub_im (I J : ComplexInterval) : (I - J).im = I.im - J.im := rfl

@[simp, norm_cast] theorem coe_sub (I J : ComplexInterval) :
    ((I - J : ComplexInterval) : Set ℂ) = (I : Set ℂ) - (J : Set ℂ) := by
  ext ⟨x, y⟩
  simp only [SetLike.mem_coe, mem_def, sub_re, sub_im]
  rw [← SetLike.mem_coe, ← SetLike.mem_coe, NonemptyInterval.coe_sub, NonemptyInterval.coe_sub,
    Set.mem_sub, Set.mem_sub, Set.mem_sub]
  exact ⟨fun ⟨⟨x₁, hx₁, x₂, hx₂, hx⟩, ⟨y₁, hy₁, y₂, hy₂, hy⟩⟩ ↦
      ⟨⟨x₁, y₁⟩, ⟨hx₁, hy₁⟩, ⟨x₂, y₂⟩, ⟨hx₂, hy₂⟩, Complex.ext hx hy⟩,
    fun ⟨⟨x₁, y₁⟩, ⟨hx₁, hy₁⟩, ⟨x₂, y₂⟩, ⟨hx₂, hy₂⟩, h⟩ ↦
      ⟨⟨x₁, hx₁, x₂, hx₂, congrArg Complex.re h⟩, ⟨y₁, hy₁, y₂, hy₂, congrArg Complex.im h⟩⟩⟩

/-- Multiplication of a real compact interval `x` by a fixed complex scalar `z : ℂ`. -/
def smulReal (x : NonemptyInterval ℝ) (z : ℂ) : ComplexInterval := ⟨z.re • x, z.im • x⟩

theorem mem_smulReal_of_mem {x : NonemptyInterval ℝ} {r : ℝ} (hr : r ∈ x) (z : ℂ) :
    (r : ℂ) * z ∈ smulReal x z :=
  ⟨by simpa [smulReal, mul_comm] using NonemptyInterval.smul_mem_smul (c := z.re) hr,
    by simpa [smulReal, mul_comm] using NonemptyInterval.smul_mem_smul (c := z.im) hr⟩

theorem isBounded_re_image {S : Set ℂ} (hbdd : Bornology.IsBounded S) :
    Bornology.IsBounded (Complex.re '' S) :=
  (LipschitzWith.mk_one fun z w ↦ by
    simpa [Real.dist_eq, Complex.dist_eq, Complex.sub_re] using
      Complex.abs_re_le_norm (z - w)).isBounded_image hbdd

theorem isBounded_im_image {S : Set ℂ} (hbdd : Bornology.IsBounded S) :
    Bornology.IsBounded (Complex.im '' S) :=
  (LipschitzWith.mk_one fun z w ↦ by
    simpa [Real.dist_eq, Complex.dist_eq, Complex.sub_im] using
      Complex.abs_im_le_norm (z - w)).isBounded_image hbdd

/-- The tightest rectangular complex interval enclosing a nonempty bounded set `S : Set ℂ`. -/
noncomputable def intervalRange (S : Set ℂ) (hne : S.Nonempty) (hbdd : Bornology.IsBounded S) :
    ComplexInterval where
  re := NonemptyInterval.intervalRange (Complex.re '' S) (hne.image Complex.re)
    (isBounded_re_image hbdd)
  im := NonemptyInterval.intervalRange (Complex.im '' S) (hne.image Complex.im)
    (isBounded_im_image hbdd)

theorem subset_intervalRange (S : Set ℂ) (hne : S.Nonempty) (hbdd : Bornology.IsBounded S) :
    S ⊆ (intervalRange S hne hbdd : Set ℂ) := fun _ hz ↦
  ⟨NonemptyInterval.subset_intervalRange _ (hne.image Complex.re) (isBounded_re_image hbdd)
      (mem_image_of_mem Complex.re hz),
    NonemptyInterval.subset_intervalRange _ (hne.image Complex.im) (isBounded_im_image hbdd)
      (mem_image_of_mem Complex.im hz)⟩

theorem intervalRange_min (S : Set ℂ) (hne : S.Nonempty) (hbdd : Bornology.IsBounded S)
    (I : ComplexInterval) (hI : S ⊆ (I : Set ℂ)) : intervalRange S hne hbdd ≤ I :=
  ⟨NonemptyInterval.intervalRange_min _ (hne.image Complex.re) (isBounded_re_image hbdd) _
      fun _ ⟨_, hz, h⟩ ↦ h ▸ (hI hz).1,
    NonemptyInterval.intervalRange_min _ (hne.image Complex.im) (isBounded_im_image hbdd) _
      fun _ ⟨_, hz, h⟩ ↦ h ▸ (hI hz).2⟩

/-! #### Amplitude interval -/

/-- The set of complex amplitudes `{‖z‖ | z ∈ I}` over a rectangular complex interval `I`. -/
def amplitudeSet (I : ComplexInterval) : Set ℝ := {‖z‖ | z ∈ I}

private noncomputable def intervalMinAbs (a : NonemptyInterval ℝ) : ℝ := by
  classical
  exact if (0 : ℝ) ∈ a then 0 else min |a.fst| |a.snd|

private noncomputable def intervalMaxAbs (a : NonemptyInterval ℝ) : ℝ := max |a.fst| |a.snd|

private lemma intervalMinAbs_nonneg (a : NonemptyInterval ℝ) : 0 ≤ intervalMinAbs a := by
  unfold intervalMinAbs
  split_ifs <;> simp

private lemma intervalMinAbs_le_abs {a : NonemptyInterval ℝ} {x : ℝ} (hx : x ∈ a) :
    intervalMinAbs a ≤ |x| := by
  unfold intervalMinAbs
  split_ifs with h0
  · exact abs_nonneg x
  · rcases NonemptyInterval.pos_or_neg_of_notMem_zero h0 with hpos | hneg
    · have hxpos : 0 < x := lt_of_lt_of_le hpos hx.1
      rw [abs_of_pos hpos, abs_of_pos hxpos]
      exact le_trans (min_le_left _ _) hx.1
    · have hxneg : x < 0 := lt_of_le_of_lt hx.2 hneg
      rw [abs_of_neg hneg, abs_of_neg hxneg]
      exact le_trans (min_le_right _ _) (neg_le_neg hx.2)

private lemma abs_le_intervalMaxAbs {a : NonemptyInterval ℝ} {x : ℝ} (hx : x ∈ a) :
    |x| ≤ intervalMaxAbs a := NonemptyInterval.abs_mem_le_norm hx

private lemma exists_mem_abs_eq_intervalMinAbs (a : NonemptyInterval ℝ) :
    ∃ x ∈ a, |x| = intervalMinAbs a := by
  unfold intervalMinAbs
  split_ifs with h0
  · exact ⟨0, h0, abs_zero⟩
  · rcases min_cases |a.fst| |a.snd| with ⟨hm, _⟩ | ⟨hm, _⟩
    · exact ⟨a.fst, left_mem_Icc.mpr a.fst_le_snd, hm.symm⟩
    · exact ⟨a.snd, right_mem_Icc.mpr a.fst_le_snd, hm.symm⟩

private lemma exists_mem_abs_eq_intervalMaxAbs (a : NonemptyInterval ℝ) :
    ∃ x ∈ a, |x| = intervalMaxAbs a := by
  unfold intervalMaxAbs
  rcases max_cases |a.fst| |a.snd| with ⟨hm, _⟩ | ⟨hm, _⟩
  · exact ⟨a.fst, left_mem_Icc.mpr a.fst_le_snd, hm.symm⟩
  · exact ⟨a.snd, right_mem_Icc.mpr a.fst_le_snd, hm.symm⟩

private lemma complex_norm_eq_sqrt_abs_sq (z : ℂ) : ‖z‖ = √(|z.re| ^ 2 + |z.im| ^ 2) := by
  rw [Complex.norm_def, Complex.normSq_apply, sq_abs, sq_abs, sq, sq]

private lemma sqrt_le_sqrt_add_sq {a b c d : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hac : a ≤ c) (hbd : b ≤ d) :
    √(a ^ 2 + b ^ 2) ≤ √(c ^ 2 + d ^ 2) :=
  Real.sqrt_le_sqrt (add_le_add (sq_le_sq' (by linarith) hac) (sq_le_sq' (by linarith) hbd))

/-- Exact amplitude range `[min_{z ∈ I} ‖z‖, max_{z ∈ I} ‖z‖]` of a rectangular complex interval
`I`, partitioned into the four mutually exclusive sign cases `0 ∈ I.re` and `0 ∈ I.im`. -/
noncomputable def amplitudeInterval (I : ComplexInterval) : NonemptyInterval ℝ := by
  classical
  let uMax := max |I.re.fst| |I.re.snd|
  let vMax := max |I.im.fst| |I.im.snd|
  exact if _ : (0 : ℝ) ∈ I.re then
    if _ : (0 : ℝ) ∈ I.im then ⟨(0, √(uMax ^ 2 + vMax ^ 2)), Real.sqrt_nonneg _⟩
    else ⟨(min |I.im.fst| |I.im.snd|, √(uMax ^ 2 + vMax ^ 2)), Real.le_sqrt_of_sq_le
      (le_add_of_nonneg_of_le (sq_nonneg _)
        (pow_le_pow_left₀ (le_min (abs_nonneg _) (abs_nonneg _)) min_le_max 2))⟩
  else
    let uMin := min |I.re.fst| |I.re.snd|
    if _ : (0 : ℝ) ∈ I.im then ⟨(uMin, √(uMax ^ 2 + vMax ^ 2)), Real.le_sqrt_of_sq_le
      (le_add_of_le_of_nonneg
        (pow_le_pow_left₀ (le_min (abs_nonneg _) (abs_nonneg _)) min_le_max 2) (sq_nonneg _))⟩
    else ⟨(√(uMin ^ 2 + min |I.im.fst| |I.im.snd| ^ 2), √(uMax ^ 2 + vMax ^ 2)),
      Real.sqrt_le_sqrt (add_le_add
        (pow_le_pow_left₀ (le_min (abs_nonneg _) (abs_nonneg _)) min_le_max 2)
        (pow_le_pow_left₀ (le_min (abs_nonneg _) (abs_nonneg _)) min_le_max 2))⟩

private lemma amplitudeInterval_fst_eq (I : ComplexInterval) :
    I.amplitudeInterval.fst = √(intervalMinAbs I.re ^ 2 + intervalMinAbs I.im ^ 2) := by
  classical
  unfold amplitudeInterval intervalMinAbs
  dsimp only
  split_ifs <;> simp [Real.sqrt_sq (le_min (abs_nonneg _) (abs_nonneg _))]

private lemma amplitudeInterval_snd_eq (I : ComplexInterval) :
    I.amplitudeInterval.snd = √(intervalMaxAbs I.re ^ 2 + intervalMaxAbs I.im ^ 2) := by
  classical
  unfold amplitudeInterval intervalMaxAbs
  dsimp only
  split_ifs <;> rfl

theorem coe_amplitudeInterval (I : ComplexInterval) :
    (I.amplitudeInterval : Set ℝ) = I.amplitudeSet := by
  apply Subset.antisymm
  · obtain ⟨xMin, hxMin, haxMin⟩ := exists_mem_abs_eq_intervalMinAbs I.re
    obtain ⟨yMin, hyMin, hayMin⟩ := exists_mem_abs_eq_intervalMinAbs I.im
    obtain ⟨xMax, hxMax, haxMax⟩ := exists_mem_abs_eq_intervalMaxAbs I.re
    obtain ⟨yMax, hyMax, hayMax⟩ := exists_mem_abs_eq_intervalMaxAbs I.im
    have him : I.amplitudeSet = (fun z : ℂ ↦ ‖z‖) '' (I : Set ℂ) := by
      ext r
      simp [amplitudeSet, eq_comm]
    exact (him ▸ I.isPreconnected_coe.image _ continuous_norm.continuousOn).Icc_subset
      ⟨⟨xMin, yMin⟩, ⟨hxMin, hyMin⟩, by
        rw [complex_norm_eq_sqrt_abs_sq, amplitudeInterval_fst_eq, haxMin, hayMin]⟩
      ⟨⟨xMax, yMax⟩, ⟨hxMax, hyMax⟩, by
        rw [complex_norm_eq_sqrt_abs_sq, amplitudeInterval_snd_eq, haxMax, hayMax]⟩
  · rintro _ ⟨z, hz, rfl⟩
    rw [SetLike.mem_coe, NonemptyInterval.mem_def, amplitudeInterval_fst_eq,
      amplitudeInterval_snd_eq, complex_norm_eq_sqrt_abs_sq]
    exact ⟨sqrt_le_sqrt_add_sq (intervalMinAbs_nonneg _) (intervalMinAbs_nonneg _)
        (intervalMinAbs_le_abs hz.1) (intervalMinAbs_le_abs hz.2),
      sqrt_le_sqrt_add_sq (abs_nonneg _) (abs_nonneg _)
        (abs_le_intervalMaxAbs hz.1) (abs_le_intervalMaxAbs hz.2)⟩

/-! #### Argument range and branch-cut characterization -/

/-- The set of principal arguments `{Complex.arg z | z ∈ I}` over `I : ComplexInterval`. -/
def argSet (I : ComplexInterval) : Set ℝ := {Complex.arg z | z ∈ I}

/-- Minimum of `Complex.arg` over the four vertices of `I`. -/
noncomputable def minVertexArg (I : ComplexInterval) : ℝ :=
  min (min (Complex.arg (I.vertices 0)) (Complex.arg (I.vertices 1)))
    (min (Complex.arg (I.vertices 2)) (Complex.arg (I.vertices 3)))

/-- Maximum of `Complex.arg` over the four vertices of `I`. -/
noncomputable def maxVertexArg (I : ComplexInterval) : ℝ :=
  max (max (Complex.arg (I.vertices 0)) (Complex.arg (I.vertices 1)))
    (max (Complex.arg (I.vertices 2)) (Complex.arg (I.vertices 3)))

private lemma minVertexArg_le (I : ComplexInterval) (k : Fin 4) :
    minVertexArg I ≤ Complex.arg (I.vertices k) := by
  fin_cases k
  · exact (min_le_left _ _).trans (min_le_left _ _)
  · exact (min_le_left _ _).trans (min_le_right _ _)
  · exact (min_le_right _ _).trans (min_le_left _ _)
  · exact (min_le_right _ _).trans (min_le_right _ _)

private lemma le_maxVertexArg (I : ComplexInterval) (k : Fin 4) :
    Complex.arg (I.vertices k) ≤ maxVertexArg I := by
  fin_cases k
  · exact (le_max_left _ _).trans (le_max_left _ _)
  · exact (le_max_right _ _).trans (le_max_left _ _)
  · exact (le_max_left _ _).trans (le_max_right _ _)
  · exact (le_max_right _ _).trans (le_max_right _ _)

private lemma minVertexArg_le_of_eq (I : ComplexInterval) (k : Fin 4) {a b : ℝ}
    (h : Complex.arg (I.vertices k) = a) (hab : a ≤ b) : minVertexArg I ≤ b :=
  (I.minVertexArg_le k).trans (h ▸ hab)

private lemma le_maxVertexArg_of_eq (I : ComplexInterval) (k : Fin 4) {a b : ℝ}
    (h : Complex.arg (I.vertices k) = b) (hab : a ≤ b) : a ≤ maxVertexArg I :=
  (hab.trans h.symm.le).trans (I.le_maxVertexArg k)

private lemma minVertexArg_mem_argSet (I : ComplexInterval) : minVertexArg I ∈ I.argSet := by
  unfold minVertexArg
  rcases min_cases (min (Complex.arg (I.vertices 0)) (Complex.arg (I.vertices 1)))
      (min (Complex.arg (I.vertices 2)) (Complex.arg (I.vertices 3))) with ⟨hm, _⟩ | ⟨hm, _⟩
  · rcases min_cases (Complex.arg (I.vertices 0)) (Complex.arg (I.vertices 1)) with ⟨h, _⟩ | ⟨h, _⟩
    · exact ⟨I.vertices 0, I.vertex_mem 0, (hm.trans h).symm⟩
    · exact ⟨I.vertices 1, I.vertex_mem 1, (hm.trans h).symm⟩
  · rcases min_cases (Complex.arg (I.vertices 2)) (Complex.arg (I.vertices 3)) with ⟨h, _⟩ | ⟨h, _⟩
    · exact ⟨I.vertices 2, I.vertex_mem 2, (hm.trans h).symm⟩
    · exact ⟨I.vertices 3, I.vertex_mem 3, (hm.trans h).symm⟩

private lemma maxVertexArg_mem_argSet (I : ComplexInterval) : maxVertexArg I ∈ I.argSet := by
  unfold maxVertexArg
  rcases max_cases (max (Complex.arg (I.vertices 0)) (Complex.arg (I.vertices 1)))
      (max (Complex.arg (I.vertices 2)) (Complex.arg (I.vertices 3))) with ⟨hm, _⟩ | ⟨hm, _⟩
  · rcases max_cases (Complex.arg (I.vertices 0)) (Complex.arg (I.vertices 1)) with ⟨h, _⟩ | ⟨h, _⟩
    · exact ⟨I.vertices 0, I.vertex_mem 0, (hm.trans h).symm⟩
    · exact ⟨I.vertices 1, I.vertex_mem 1, (hm.trans h).symm⟩
  · rcases max_cases (Complex.arg (I.vertices 2)) (Complex.arg (I.vertices 3)) with ⟨h, _⟩ | ⟨h, _⟩
    · exact ⟨I.vertices 2, I.vertex_mem 2, (hm.trans h).symm⟩
    · exact ⟨I.vertices 3, I.vertex_mem 3, (hm.trans h).symm⟩

private lemma arg_eq_of_cos_sin_div {x y r θ : ℝ} (hr : 0 < r)
    (hθ : θ ∈ Set.Ioc (-Real.pi) Real.pi)
    (hcos : Real.cos θ = x / r) (hsin : Real.sin θ = y / r) : Complex.arg ⟨x, y⟩ = θ := by
  have hrep : (r : ℂ) * (Complex.cos θ + Complex.sin θ * Complex.I) = ⟨x, y⟩ := by
    rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, hcos, hsin]
    apply Complex.ext <;> simp [mul_div_cancel₀ _ hr.ne']
  rw [← hrep, Complex.arg_mul_cos_add_sin_mul_I hr hθ]

private lemma sqrt_sq_add_sq_eq {a b : ℝ} (ha : 0 < a) :
    √(a ^ 2 + b ^ 2) = a * √(1 + (b / a) ^ 2) := by
  rw [show a ^ 2 + b ^ 2 = a ^ 2 * (1 + (b / a) ^ 2) by field_simp,
    Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha.le]

private lemma arg_eq_arctan_of_re_pos {x y : ℝ} (hx : 0 < x) :
    Complex.arg ⟨x, y⟩ = Real.arctan (y / x) := by
  have hr := Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg (sq_pos_of_pos hx) (sq_nonneg y))
  obtain ⟨h1, h2⟩ := Real.arctan_mem_Ioo (y / x)
  have hs := sqrt_sq_add_sq_eq hx (b := y)
  refine arg_eq_of_cos_sin_div hr ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ ?_ ?_
  · rw [Real.cos_arctan, hs, ← mul_div_mul_left 1 _ hx.ne', mul_one]
  · rw [Real.sin_arctan, hs, ← mul_div_mul_left (y / x) _ hx.ne', mul_div_cancel₀ _ hx.ne']

private lemma arg_eq_pi_div_two_sub_arctan_of_im_pos {x y : ℝ} (hy : 0 < y) :
    Complex.arg ⟨x, y⟩ = Real.pi / 2 - Real.arctan (x / y) := by
  have hr := Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (sq_nonneg x) (sq_pos_of_pos hy))
  obtain ⟨h1, h2⟩ := Real.arctan_mem_Ioo (x / y)
  have hs : √(x ^ 2 + y ^ 2) = y * √(1 + (x / y) ^ 2) :=
    (add_comm (x ^ 2) (y ^ 2)) ▸ sqrt_sq_add_sq_eq hy
  refine arg_eq_of_cos_sin_div hr ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ ?_ ?_
  · rw [Real.cos_pi_div_two_sub, Real.sin_arctan, hs,
      ← mul_div_mul_left (x / y) _ hy.ne', mul_div_cancel₀ _ hy.ne']
  · rw [Real.sin_pi_div_two_sub, Real.cos_arctan, hs, ← mul_div_mul_left 1 _ hy.ne', mul_one]

private lemma arg_eq_arctan_sub_pi_div_two_of_im_neg {x y : ℝ} (hy : y < 0) :
    Complex.arg ⟨x, y⟩ = Real.arctan (x / (-y)) - Real.pi / 2 := by
  have hy' : 0 < -y := neg_pos.mpr hy
  have hne : Complex.arg ⟨x, -y⟩ ≠ Real.pi := by
    obtain ⟨h1, h2⟩ := Real.arctan_mem_Ioo (x / (-y))
    rw [arg_eq_pi_div_two_sub_arctan_of_im_pos hy']
    linarith [Real.pi_pos]
  rw [show (⟨x, y⟩ : ℂ) = starRingEnd ℂ ⟨x, -y⟩ from Complex.ext rfl (neg_neg y).symm,
    Complex.arg_conj, ite_eq_right (fun h ↦ absurd h hne),
    arg_eq_pi_div_two_sub_arctan_of_im_pos hy']
  ring

private lemma arg_eq_pi_sub_arctan_of_re_neg_of_im_nonneg {x y : ℝ} (hx : x < 0) (hy : 0 ≤ y) :
    Complex.arg ⟨x, y⟩ = Real.pi - Real.arctan (y / (-x)) := by
  have hx' : 0 < -x := neg_pos.mpr hx
  have hr := Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg (sq_pos_of_neg hx) (sq_nonneg y))
  have hnn := Real.arctan_nonneg.mpr (div_nonneg hy hx'.le)
  have hlt := Real.arctan_lt_pi_div_two (y / (-x))
  have hs : √(x ^ 2 + y ^ 2) = (-x) * √(1 + (y / (-x)) ^ 2) :=
    (show x ^ 2 + y ^ 2 = (-x) ^ 2 + y ^ 2 by ring) ▸ sqrt_sq_add_sq_eq hx'
  refine arg_eq_of_cos_sin_div hr ⟨by linarith [Real.pi_pos], by linarith⟩ ?_ ?_
  · rw [Real.cos_pi_sub, Real.cos_arctan, hs,
      ← mul_div_mul_left 1 _ hx'.ne', mul_one, ← neg_div, neg_neg]
  · rw [Real.sin_pi_sub, Real.sin_arctan, hs,
      ← mul_div_mul_left (y / (-x)) _ hx'.ne', mul_div_cancel₀ _ hx'.ne']

private lemma arg_eq_arctan_sub_pi_of_re_neg_of_im_neg {x y : ℝ} (hx : x < 0) (hy : y < 0) :
    Complex.arg ⟨x, y⟩ = Real.arctan ((-y) / (-x)) - Real.pi := by
  have hy' : 0 < -y := neg_pos.mpr hy
  have hpos := Real.arctan_pos.mpr (div_pos hy' (neg_pos.mpr hx))
  have hne : Complex.arg ⟨x, -y⟩ ≠ Real.pi := by
    rw [arg_eq_pi_sub_arctan_of_re_neg_of_im_nonneg hx hy'.le]
    linarith
  rw [show (⟨x, y⟩ : ℂ) = starRingEnd ℂ ⟨x, -y⟩ from Complex.ext rfl (neg_neg y).symm,
    Complex.arg_conj, ite_eq_right (fun h ↦ absurd h hne),
    arg_eq_pi_sub_arctan_of_re_neg_of_im_nonneg hx hy'.le]
  ring

private lemma quotient_bounds_of_pos_denom {a₁ a₂ b₁ b₂ x y : ℝ}
    (hx : x ∈ Set.Icc a₁ a₂) (hy : y ∈ Set.Icc b₁ b₂) (hb : 0 < b₁) :
    min (a₁ / b₁) (a₁ / b₂) ≤ x / y ∧ x / y ≤ max (a₂ / b₁) (a₂ / b₂) := by
  have hypos : 0 < y := lt_of_lt_of_le hb hy.1
  refine ⟨le_trans ?_ (div_le_div_of_nonneg_right hx.1 hypos.le),
      le_trans (div_le_div_of_nonneg_right hx.2 hypos.le) ?_⟩
  · rcases le_total 0 a₁ with ha₁ | ha₁
    · exact (min_le_right _ _).trans (div_le_div_of_nonneg_left ha₁ hypos hy.2)
    · have hneg := div_le_div_of_nonneg_left (neg_nonneg.mpr ha₁) hb hy.1
      rw [neg_div, neg_div, neg_le_neg_iff] at hneg
      exact (min_le_left _ _).trans hneg
  · rcases le_total 0 a₂ with ha₂ | ha₂
    · exact (div_le_div_of_nonneg_left ha₂ hb hy.1).trans (le_max_left _ _)
    · have hneg := div_le_div_of_nonneg_left (neg_nonneg.mpr ha₂) hypos hy.2
      rw [neg_div, neg_div, neg_le_neg_iff] at hneg
      exact hneg.trans (le_max_right _ _)

private lemma argSet_eq_Icc_of_formula (I : ComplexInterval) (f : ℂ → ℝ)
    (hf : ContinuousOn f (I : Set ℂ)) (harg : ∀ z ∈ I, Complex.arg z = f z)
    (hmin : ∀ z ∈ I, minVertexArg I ≤ f z) (hmax : ∀ z ∈ I, f z ≤ maxVertexArg I) :
    I.argSet = Set.Icc (minVertexArg I) (maxVertexArg I) := by
  have him : I.argSet = Complex.arg '' (I : Set ℂ) := by
    ext
    simp [argSet, eq_comm]
  exact Subset.antisymm (fun _ ⟨z, hz, h⟩ ↦ h ▸ ⟨harg z hz ▸ hmin z hz, harg z hz ▸ hmax z hz⟩)
    ((him ▸ I.isPreconnected_coe.image _ (hf.congr harg)).Icc_subset
      I.minVertexArg_mem_argSet I.maxVertexArg_mem_argSet)

private lemma argSet_eq_Icc_of_re_pos (I : ComplexInterval) (h : 0 < I.re.fst) :
    I.argSet = Set.Icc (minVertexArg I) (maxVertexArg I) := by
  refine argSet_eq_Icc_of_formula I (fun z ↦ Real.arctan (z.im / z.re))
    (Real.continuous_arctan.continuousOn.comp
      (Complex.continuous_im.continuousOn.div Complex.continuous_re.continuousOn
        fun (z : ℂ) (hz : z ∈ I) ↦ (lt_of_lt_of_le h hz.1.1).ne') (fun _ _ ↦ mem_univ _))
    (fun z hz ↦ arg_eq_arctan_of_re_pos (lt_of_lt_of_le h hz.1.1)) (fun z hz ↦ ?_) (fun z hz ↦ ?_)
  · obtain ⟨hm, _⟩ | ⟨hm, _⟩ := min_cases (I.im.fst / I.re.fst) (I.im.fst / I.re.snd)
    · exact I.minVertexArg_le_of_eq 0 (arg_eq_arctan_of_re_pos h)
        (Real.arctan_mono (hm ▸ (quotient_bounds_of_pos_denom hz.2 hz.1 h).1))
    · exact I.minVertexArg_le_of_eq 1 (arg_eq_arctan_of_re_pos (lt_of_lt_of_le h I.re.fst_le_snd))
        (Real.arctan_mono (hm ▸ (quotient_bounds_of_pos_denom hz.2 hz.1 h).1))
  · obtain ⟨hm, _⟩ | ⟨hm, _⟩ := max_cases (I.im.snd / I.re.fst) (I.im.snd / I.re.snd)
    · exact I.le_maxVertexArg_of_eq 3 (arg_eq_arctan_of_re_pos h)
        (Real.arctan_mono (hm ▸ (quotient_bounds_of_pos_denom hz.2 hz.1 h).2))
    · exact I.le_maxVertexArg_of_eq 2 (arg_eq_arctan_of_re_pos (lt_of_lt_of_le h I.re.fst_le_snd))
        (Real.arctan_mono (hm ▸ (quotient_bounds_of_pos_denom hz.2 hz.1 h).2))

private lemma argSet_eq_Icc_of_im_pos (I : ComplexInterval) (h : 0 < I.im.fst) :
    I.argSet = Set.Icc (minVertexArg I) (maxVertexArg I) := by
  refine argSet_eq_Icc_of_formula I (fun z ↦ Real.pi / 2 - Real.arctan (z.re / z.im))
    (continuousOn_const.sub (Real.continuous_arctan.continuousOn.comp
      (Complex.continuous_re.continuousOn.div Complex.continuous_im.continuousOn
        fun (z : ℂ) (hz : z ∈ I) ↦ (lt_of_lt_of_le h hz.2.1).ne') (fun _ _ ↦ mem_univ _)))
    (fun z hz ↦ arg_eq_pi_div_two_sub_arctan_of_im_pos (lt_of_lt_of_le h hz.2.1))
    (fun z hz ↦ ?_) (fun z hz ↦ ?_)
  · obtain ⟨hm, _⟩ | ⟨hm, _⟩ := max_cases (I.re.snd / I.im.fst) (I.re.snd / I.im.snd)
    · exact I.minVertexArg_le_of_eq 1 (arg_eq_pi_div_two_sub_arctan_of_im_pos h)
        (sub_le_sub_left (Real.arctan_mono (hm ▸ (quotient_bounds_of_pos_denom hz.1 hz.2 h).2)) _)
    · exact I.minVertexArg_le_of_eq 2
        (arg_eq_pi_div_two_sub_arctan_of_im_pos (lt_of_lt_of_le h I.im.fst_le_snd))
        (sub_le_sub_left (Real.arctan_mono (hm ▸ (quotient_bounds_of_pos_denom hz.1 hz.2 h).2)) _)
  · obtain ⟨hm, _⟩ | ⟨hm, _⟩ := min_cases (I.re.fst / I.im.fst) (I.re.fst / I.im.snd)
    · exact I.le_maxVertexArg_of_eq 0 (arg_eq_pi_div_two_sub_arctan_of_im_pos h)
        (sub_le_sub_left (Real.arctan_mono (hm ▸ (quotient_bounds_of_pos_denom hz.1 hz.2 h).1)) _)
    · exact I.le_maxVertexArg_of_eq 3
        (arg_eq_pi_div_two_sub_arctan_of_im_pos (lt_of_lt_of_le h I.im.fst_le_snd))
        (sub_le_sub_left (Real.arctan_mono (hm ▸ (quotient_bounds_of_pos_denom hz.1 hz.2 h).1)) _)

private lemma argSet_eq_Icc_of_im_neg (I : ComplexInterval) (h : I.im.snd < 0) :
    I.argSet = Set.Icc (minVertexArg I) (maxVertexArg I) := by
  refine argSet_eq_Icc_of_formula I (fun z ↦ Real.arctan (z.re / (-z.im)) - Real.pi / 2)
    ((Real.continuous_arctan.continuousOn.comp
      (Complex.continuous_re.continuousOn.div
        (continuous_neg.comp Complex.continuous_im).continuousOn
        fun (z : ℂ) (hz : z ∈ I) ↦ neg_ne_zero.mpr (lt_of_le_of_lt hz.2.2 h).ne)
      (fun _ _ ↦ mem_univ _)).sub continuousOn_const)
    (fun z hz ↦ arg_eq_arctan_sub_pi_div_two_of_im_neg (lt_of_le_of_lt hz.2.2 h))
    (fun z hz ↦ ?_) (fun z hz ↦ ?_)
  · have hq := (quotient_bounds_of_pos_denom hz.1 ⟨neg_le_neg hz.2.2, neg_le_neg hz.2.1⟩
      (neg_pos.mpr h)).1
    obtain ⟨hm, _⟩ | ⟨hm, _⟩ := min_cases (I.re.fst / (-I.im.snd)) (I.re.fst / (-I.im.fst))
    · exact I.minVertexArg_le_of_eq 3 (arg_eq_arctan_sub_pi_div_two_of_im_neg h)
        (sub_le_sub_right (Real.arctan_mono (hm ▸ hq)) _)
    · exact I.minVertexArg_le_of_eq 0
        (arg_eq_arctan_sub_pi_div_two_of_im_neg (lt_of_le_of_lt I.im.fst_le_snd h))
        (sub_le_sub_right (Real.arctan_mono (hm ▸ hq)) _)
  · have hq := (quotient_bounds_of_pos_denom hz.1 ⟨neg_le_neg hz.2.2, neg_le_neg hz.2.1⟩
      (neg_pos.mpr h)).2
    obtain ⟨hm, _⟩ | ⟨hm, _⟩ := max_cases (I.re.snd / (-I.im.snd)) (I.re.snd / (-I.im.fst))
    · exact I.le_maxVertexArg_of_eq 2 (arg_eq_arctan_sub_pi_div_two_of_im_neg h)
        (sub_le_sub_right (Real.arctan_mono (hm ▸ hq)) _)
    · exact I.le_maxVertexArg_of_eq 1
        (arg_eq_arctan_sub_pi_div_two_of_im_neg (lt_of_le_of_lt I.im.fst_le_snd h))
        (sub_le_sub_right (Real.arctan_mono (hm ▸ hq)) _)

private lemma argSet_eq_Icc_of_re_neg_of_im_nonneg (I : ComplexInterval)
    (hre : I.re.snd < 0) (him : 0 ≤ I.im.fst) :
    I.argSet = Set.Icc (minVertexArg I) (maxVertexArg I) := by
  refine argSet_eq_Icc_of_formula I (fun z ↦ Real.pi - Real.arctan (z.im / (-z.re)))
    (continuousOn_const.sub (Real.continuous_arctan.continuousOn.comp
      (Complex.continuous_im.continuousOn.div
        (continuous_neg.comp Complex.continuous_re).continuousOn
        fun (z : ℂ) (hz : z ∈ I) ↦ neg_ne_zero.mpr (lt_of_le_of_lt hz.1.2 hre).ne)
      (fun _ _ ↦ mem_univ _)))
    (fun z hz ↦ arg_eq_pi_sub_arctan_of_re_neg_of_im_nonneg
      (lt_of_le_of_lt hz.1.2 hre) (le_trans him hz.2.1))
    (fun z hz ↦ ?_) (fun z hz ↦ ?_)
  · have hxneg := lt_of_le_of_lt hz.1.2 hre
    exact I.minVertexArg_le_of_eq 2
      (arg_eq_pi_sub_arctan_of_re_neg_of_im_nonneg hre (le_trans him I.im.fst_le_snd))
      (sub_le_sub_left (Real.arctan_mono ((div_le_div_of_nonneg_right hz.2.2
        (neg_pos.mpr hxneg).le).trans (div_le_div_of_nonneg_left (le_trans him I.im.fst_le_snd)
          (neg_pos.mpr hre) (neg_le_neg hz.1.2)))) _)
  · have hxneg := lt_of_le_of_lt hz.1.2 hre
    exact I.le_maxVertexArg_of_eq 0
      (arg_eq_pi_sub_arctan_of_re_neg_of_im_nonneg (lt_of_le_of_lt I.re.fst_le_snd hre) him)
      (sub_le_sub_left (Real.arctan_mono ((div_le_div_of_nonneg_left him (neg_pos.mpr hxneg)
        (neg_le_neg hz.1.1)).trans (div_le_div_of_nonneg_right hz.2.1 (neg_pos.mpr hxneg).le))) _)

/-- **Vertex-Extremum Criterion for Complex Interval Arguments**: for a rectangular complex
interval `I` not containing `0`, `{Complex.arg z | z ∈ I}` equals the closed interval between the
minimum and maximum vertex arguments if and only if `I` does not cross the negative real branch cut
(`0 < I.re.fst ∨ 0 ≤ I.im.fst ∨ I.im.snd < 0`). -/
theorem argSet_eq_Icc_vertices_iff (I : ComplexInterval) (h0 : (0 : ℂ) ∉ I) :
    I.argSet = Set.Icc (minVertexArg I) (maxVertexArg I) ↔
      0 < I.re.fst ∨ 0 ≤ I.im.fst ∨ I.im.snd < 0 := by
  constructor
  · intro heq
    by_contra! h
    rcases h with ⟨hre_fst, him_fst, him_snd⟩
    have hre0 : (0 : ℝ) ∉ I.re := fun hre ↦ h0 ⟨hre, him_fst.le, him_snd⟩
    rw [NonemptyInterval.mem_def, not_and_or, not_le, not_le] at hre0
    have h0_mem : (0 : ℝ) ∈ I.argSet := heq ▸
      ⟨((I.minVertexArg_le 0).trans_lt (Complex.arg_neg_iff.mpr him_fst)).le,
        (Complex.arg_nonneg_iff.mpr him_snd).trans (I.le_maxVertexArg 2)⟩
    rcases h0_mem with ⟨z, hz, harg0⟩
    rw [Complex.arg_eq_zero_iff] at harg0
    exact (lt_of_le_of_lt hz.1.2 (hre0.resolve_left hre_fst.not_gt)).not_ge harg0.1
  · rintro (hre | him1 | him2)
    · exact argSet_eq_Icc_of_re_pos I hre
    · rcases him1.eq_or_lt with him_zero | him_pos
      · by_cases hre_pos : 0 < I.re.fst
        · exact argSet_eq_Icc_of_re_pos I hre_pos
        · push Not at hre_pos
          have hre0 : (0 : ℝ) ∉ I.re :=
            fun hre ↦ h0 ⟨hre, him_zero.ge, le_trans him1 I.im.fst_le_snd⟩
          rw [NonemptyInterval.mem_def, not_and_or, not_le, not_le] at hre0
          exact argSet_eq_Icc_of_re_neg_of_im_nonneg I (hre0.resolve_left hre_pos.not_gt) him1
      · exact argSet_eq_Icc_of_im_pos I him_pos
    · exact argSet_eq_Icc_of_im_neg I him2

/-- **Branch-Cut Argument Decomposition**: when `I` lies in the left half-plane (`I.re.snd < 0`)
and straddles the negative real axis (`I.im.fst < 0 ≤ I.im.snd`), `{Complex.arg z | z ∈ I}` splits
into `(-π, arg ⟨I.re.snd, I.im.fst⟩] ∪ [arg ⟨I.re.snd, I.im.snd⟩, π]`. -/
theorem argSet_branchCut_eq (I : ComplexInterval) (hu : I.re.snd < 0)
    (hv1 : I.im.fst < 0) (hv2 : 0 ≤ I.im.snd) :
    I.argSet = Set.Ioc (-Real.pi) (Complex.arg ⟨I.re.snd, I.im.fst⟩) ∪
      Set.Icc (Complex.arg ⟨I.re.snd, I.im.snd⟩) Real.pi := by
  let Ipos : ComplexInterval := ⟨I.re, ⟨(0, I.im.snd), hv2⟩⟩
  have hIpos_eq : Ipos.argSet = Set.Icc (Complex.arg ⟨I.re.snd, I.im.snd⟩) Real.pi := by
    have h0 : Complex.arg ⟨I.re.fst, (0 : ℝ)⟩ = Real.pi :=
      Complex.arg_eq_pi_iff.mpr ⟨lt_of_le_of_lt I.re.fst_le_snd hu, rfl⟩
    have h1 : Complex.arg ⟨I.re.snd, (0 : ℝ)⟩ = Real.pi := Complex.arg_eq_pi_iff.mpr ⟨hu, rfl⟩
    have h23 : Complex.arg ⟨I.re.snd, I.im.snd⟩ ≤ Complex.arg ⟨I.re.fst, I.im.snd⟩ := by
      rw [arg_eq_pi_sub_arctan_of_re_neg_of_im_nonneg hu hv2,
        arg_eq_pi_sub_arctan_of_re_neg_of_im_nonneg (lt_of_le_of_lt I.re.fst_le_snd hu) hv2]
      exact sub_le_sub_left (Real.arctan_mono (div_le_div_of_nonneg_left hv2 (neg_pos.mpr hu)
        (neg_le_neg I.re.fst_le_snd))) _
    have h3pi : Complex.arg ⟨I.re.fst, I.im.snd⟩ ≤ Real.pi := by
      rw [arg_eq_pi_sub_arctan_of_re_neg_of_im_nonneg (lt_of_le_of_lt I.re.fst_le_snd hu) hv2]
      linarith [Real.arctan_nonneg.mpr
        (div_nonneg hv2 (neg_pos.mpr (lt_of_le_of_lt I.re.fst_le_snd hu)).le)]
    simpa [minVertexArg, maxVertexArg, vertices, Ipos, h0, h1, h23, h3pi, h23.trans h3pi] using
      argSet_eq_Icc_of_re_neg_of_im_nonneg Ipos hu le_rfl
  apply Subset.antisymm
  · rintro _ ⟨z, hz, rfl⟩
    rcases le_or_gt 0 z.im with him | him
    · exact Or.inr (hIpos_eq ▸ ⟨z, ⟨hz.1, him, hz.2.2⟩, rfl⟩)
    · refine Or.inl ⟨Complex.neg_pi_lt_arg z, ?_⟩
      have hxneg := lt_of_le_of_lt hz.1.2 hu
      rw [show z = ⟨z.re, z.im⟩ from Complex.ext rfl rfl,
        arg_eq_arctan_sub_pi_of_re_neg_of_im_neg hxneg him,
        arg_eq_arctan_sub_pi_of_re_neg_of_im_neg hu hv1]
      exact sub_le_sub_right (Real.arctan_mono ((div_le_div_of_nonneg_right
        (neg_le_neg hz.2.1) (neg_pos.mpr hxneg).le).trans (div_le_div_of_nonneg_left
          (neg_pos.mpr hv1).le (neg_pos.mpr hu) (neg_le_neg hz.1.2)))) _
  · rintro θ (hθ | hθ)
    · rcases eq_or_lt_of_le hθ.2 with rfl | hlt
      · exact ⟨⟨I.re.snd, I.im.fst⟩, ⟨right_mem_Icc.mpr I.re.fst_le_snd,
          left_mem_Icc.mpr I.im.fst_le_snd⟩, rfl⟩
      · rw [arg_eq_arctan_sub_pi_of_re_neg_of_im_neg hu hv1] at hlt
        set φ := θ + Real.pi
        have hφ_Ioo : φ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
          ⟨by linarith [hθ.1, Real.pi_pos], lt_trans (by linarith) (Real.arctan_lt_pi_div_two _)⟩
        have h0_Ioo : (0 : ℝ) ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
          ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
        have htan_pos : 0 < Real.tan φ := by
          simpa using Real.strictMonoOn_tan h0_Ioo hφ_Ioo (by linarith [hθ.1])
        have htan_lt : Real.tan φ < (-I.im.fst) / (-I.re.snd) := by
          simpa [Real.tan_arctan] using Real.strictMonoOn_tan hφ_Ioo
            (Real.arctan_mem_Ioo ((-I.im.fst) / (-I.re.snd))) (by linarith)
        have hu' : 0 < -I.re.snd := neg_pos.mpr hu
        let y : ℝ := -((-I.re.snd) * Real.tan φ)
        have hy_neg : y < 0 := neg_lt_zero.mpr (mul_pos hu' htan_pos)
        refine ⟨⟨I.re.snd, y⟩, ⟨right_mem_Icc.mpr I.re.fst_le_snd,
          by linarith [(lt_div_iff₀' hu').mp htan_lt], le_trans hy_neg.le hv2⟩, ?_⟩
        rw [arg_eq_arctan_sub_pi_of_re_neg_of_im_neg hu hy_neg,
          show (-y) / (-I.re.snd) = Real.tan φ by simp [y, hu.ne],
          Real.arctan_tan hφ_Ioo.1 hφ_Ioo.2]
        ring
    · obtain ⟨z, hz, rfl⟩ := hIpos_eq ▸ hθ
      exact ⟨z, ⟨hz.1, le_trans hv1.le hz.2.1, hz.2.2⟩, rfl⟩

/-! ### Non-vacuity and branch-cut witnesses for complex intervals -/

/-- Amplitude interval witness: for `I = [3, 4] × [-2, 1]`, `0 ∉ I.re` and `0 ∈ I.im`, and
`I.amplitudeInterval = [3, √20]` matches `{‖z‖ | z ∈ I}`. -/
theorem exists_amplitude_witness :
    ∃ I : ComplexInterval, (I.amplitudeInterval : Set ℝ) = I.amplitudeSet ∧
      I.amplitudeInterval.fst = 3 ∧ I.amplitudeInterval.snd = √20 := by
  classical
  let I : ComplexInterval := ⟨⟨(3, 4), by norm_num⟩, ⟨(-2, 1), by norm_num⟩⟩
  refine ⟨I, I.coe_amplitudeInterval, ?_, ?_⟩ <;>
    · dsimp only [amplitudeInterval]
      split_ifs <;> simp_all [I] <;> norm_num at *

/-- Branch-cut witness: for `I = [-2, -1] × [-1, 1]`, `I` crosses the negative real axis so
`I.argSet = (-π, -3π/4] ∪ [3π/4, π] ≠ [minVertexArg I, maxVertexArg I]`. -/
theorem exists_arg_branchCut_witness :
    ∃ I : ComplexInterval, (0 : ℂ) ∉ I ∧
      I.argSet = Set.Ioc (-Real.pi) (-(3 * Real.pi / 4)) ∪ Set.Icc (3 * Real.pi / 4) Real.pi ∧
      I.argSet ≠ Set.Icc (minVertexArg I) (maxVertexArg I) := by
  let I : ComplexInterval := ⟨⟨(-2, -1), by norm_num⟩, ⟨(-1, 1), by norm_num⟩⟩
  have h0 : (0 : ℂ) ∉ I := fun ⟨hre, _⟩ ↦ absurd hre.2 (by norm_num [I])
  have hbranch := argSet_branchCut_eq I (by norm_num [I]) (by norm_num [I]) (by norm_num [I])
  have harg1 : Complex.arg ⟨I.re.snd, I.im.fst⟩ = -(3 * Real.pi / 4) := by
    rw [arg_eq_arctan_sub_pi_of_re_neg_of_im_neg (by norm_num) (by norm_num)]
    norm_num
    ring
  have harg2 : Complex.arg ⟨I.re.snd, I.im.snd⟩ = 3 * Real.pi / 4 := by
    rw [arg_eq_pi_sub_arctan_of_re_neg_of_im_nonneg (by norm_num) (by norm_num)]
    norm_num
    ring
  refine ⟨I, h0, harg1 ▸ harg2 ▸ hbranch, ?_⟩
  rw [ne_eq, argSet_eq_Icc_vertices_iff I h0]
  push Not
  norm_num [I]

end ComplexInterval
