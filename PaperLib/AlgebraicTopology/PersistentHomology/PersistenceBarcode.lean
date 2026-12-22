module

public import PaperLib.AlgebraicTopology.PersistentHomology.IntervalModule
public import PaperLib.AlgebraicTopology.PersistentHomology.ColumnReduction
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Set.Basic

import Mathlib.Data.Finset.Sort
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Persistence Intervals, Barcode Order, Associated Matrices, and Induced Block Functions

This module develops persistence intervals over $\mathbb{R}$ (closed $[a, b]$, half-open $[a, b)$,
and infinite rays $[a, \infty)$), the barcode total order
$I_1 \le I_2 \iff I_1.\mathrm{right} < I_2.\mathrm{right} \lor
(I_1.\mathrm{right} = I_2.\mathrm{right} \land a_1 \le a_2)$, nestedness and lower-corner subsets
$\mathbf{B}^+_I$, finite multiplicity-free interval decompositions (persistence bases) of
$1$-parameter persistence modules $V : \mathbb{R} \to \mathrm{ModuleCat}\,K$, the associated matrix
$F$ of a persistence morphism $f : V \longrightarrow U$, the induced block function $\mathcal{M}_f$
via Gaussian column reduction of $F_I$, isomorphism invariance of $\mathcal{M}_f$, and partial
matchings extracted from $\mathcal{M}_f$.

## Main declarations

- `AlgebraicTopology.RightBound`, `AlgebraicTopology.PersistenceInterval`: right-endpoint types
  (`lt b`, `le b`, `top`) and nonempty persistence intervals equipped with `LinearOrder`, `toSet`,
  `IsNested`, and `lowerCorner` ($\mathbf{B}^+_I$).
- `AlgebraicTopology.IntervalDecomp`: finite multiplicity-free interval decomposition of a
  persistence module $V : \mathbb{R} \to \mathrm{ModuleCat}\,K$.
- `AlgebraicTopology.IntervalDecomp.associatedMatrix`: the matrix $F$ of a morphism
  $f : V \longrightarrow U$ in ordered persistence bases, together with its support condition and
  fixed-parameter rank identification.
- `AlgebraicTopology.IntervalDecomp.submatrixAt`,
  `AlgebraicTopology.IntervalDecomp.blockFunction`, `AlgebraicTopology.IntervalDecomp.blockMap`,
  `AlgebraicTopology.IntervalDecomp.blockTargetSupport`: submatrix $F_I$, induced block function
  $\mathcal{M}_f$, functional assignment form, and target support.
- `AlgebraicTopology.IntervalDecomp.sum_blockFunction_le_one`,
  `AlgebraicTopology.IntervalDecomp.blockFunction_mapIso`,
  `AlgebraicTopology.IntervalDecomp.blockMap_eq_global_pivot_of_birth_const`,
  `AlgebraicTopology.IntervalDecomp.blockMap_isSome_and_injective_of_birth_const_of_full_rank`,
  `AlgebraicTopology.IntervalDecomp.card_blockTargetSupport_eq_of_birth_const_of_full_rank`:
  row-sum bound, isomorphism invariance, and full-rank embedding for constant-birth barcodes.
- `AlgebraicTopology.PartialMatching`,
  `AlgebraicTopology.IntervalDecomp.IsInducedPartialMatching`,
  `AlgebraicTopology.IntervalDecomp.exists_isInducedPartialMatching`,
  `AlgebraicTopology.IntervalDecomp.card_pairs_eq_card_blockTargetSupport`: partial matchings
  induced by a block function and their invariant cardinality.

## References

* Álvaro Torras-Casas, Eduardo Paluzo-Hidalgo, Rocio Gonzalez-Diaz, *Topological Quality of
  Subsets via Persistence Matching Diagrams*, arXiv:2306.02411 (2023) (source licensed under CC
  BY 4.0).
-/

@[expose] public section

open CategoryTheory PaperLib.CategoryTheory

namespace AlgebraicTopology

/-! ### Persistence intervals (`[a, b]`, `[a, b)`, `[a, ∞)`), barcode order, and lower corners -/

/-- Right-endpoint specification of a persistence interval over `ℝ`:
- `lt b`: open right endpoint `< b` (giving `[a, b)` when `a < b`);
- `le b`: closed right endpoint `≤ b` (giving `[a, b]` when `a ≤ b`);
- `top`: unbounded on the right `+∞` (giving `[a, ∞)`). -/
inductive RightBound : Type where
  | lt (val : ℝ) : RightBound
  | le (val : ℝ) : RightBound
  | top : RightBound

namespace RightBound

/-- Upper-bound predicate `t ↦ ...` cut out on `ℝ` by a `RightBound`. -/
def toPred : RightBound → ℝ → Prop
  | lt b, t => t < b
  | le b, t => t ≤ b
  | top, _ => True

/-- Definitional unfolding of `RightBound.toPred` at `.lt b`. -/
lemma toPred_lt (b t : ℝ) : (lt b).toPred t ↔ t < b := Iff.rfl

/-- Definitional unfolding of `RightBound.toPred` at `.le b`. -/
lemma toPred_le (b t : ℝ) : (le b).toPred t ↔ t ≤ b := Iff.rfl

/-- Definitional unfolding of `RightBound.toPred` at `.top`. -/
lemma toPred_top (t : ℝ) : top.toPred t ↔ True := Iff.rfl

/-- Downward closure of `RightBound.toPred`. -/
lemma toPred_anti {r : RightBound} {s t : ℝ} (hst : s ≤ t) (ht : r.toPred t) : r.toPred s := by
  cases r with
  | lt b => exact lt_of_le_of_lt hst ht
  | le b => exact hst.trans ht
  | top => trivial

/-- Conversion of a `RightBound` to its underlying endpoint value in `WithTop ℝ`. -/
def toWithTop : RightBound → WithTop ℝ
  | lt b => (b : WithTop ℝ)
  | le b => (b : WithTop ℝ)
  | top => ⊤

/-- Explicit inclusion relation on `RightBound` (`lt b < le b < top`). -/
def leRel : RightBound → RightBound → Prop
  | lt b₁, lt b₂ => b₁ ≤ b₂
  | lt b₁, le b₂ => b₁ ≤ b₂
  | le b₁, lt b₂ => b₁ < b₂
  | le b₁, le b₂ => b₁ ≤ b₂
  | _, top => True
  | top, lt _ => False
  | top, le _ => False

/-- Inclusion order on `RightBound`: `r₁ ≤ r₂` iff every `t : ℝ` satisfying `r₁.toPred t` also
satisfies `r₂.toPred t` (so `lt b < le b < top`). -/
instance instLE : LE RightBound where
  le := leRel

/-- Strict order on `RightBound`. -/
instance instLT : LT RightBound where
  lt r₁ r₂ := r₁ ≤ r₂ ∧ ¬ r₂ ≤ r₁

@[simp] lemma lt_leRel_lt (b₁ b₂ : ℝ) : (lt b₁ ≤ lt b₂) ↔ b₁ ≤ b₂ := Iff.rfl

@[simp] lemma lt_leRel_le (b₁ b₂ : ℝ) : (lt b₁ ≤ le b₂) ↔ b₁ ≤ b₂ := Iff.rfl

@[simp] lemma le_leRel_lt (b₁ b₂ : ℝ) : (le b₁ ≤ lt b₂) ↔ b₁ < b₂ := Iff.rfl

@[simp] lemma le_leRel_le (b₁ b₂ : ℝ) : (le b₁ ≤ le b₂) ↔ b₁ ≤ b₂ := Iff.rfl

@[simp] lemma any_leRel_top (r : RightBound) : r ≤ top := by cases r <;> trivial

@[simp] lemma not_top_le_lt (b : ℝ) : ¬ (top ≤ lt b) := not_false

@[simp] lemma not_top_le_le (b : ℝ) : ¬ (top ≤ le b) := not_false

@[simp] lemma lt_lt_lt (b₁ b₂ : ℝ) : lt b₁ < lt b₂ ↔ b₁ < b₂ := by
  change (lt b₁ ≤ lt b₂ ∧ ¬ lt b₂ ≤ lt b₁) ↔ b₁ < b₂
  simp only [lt_leRel_lt]; exact lt_iff_le_not_ge.symm

@[simp] lemma le_lt_le (b₁ b₂ : ℝ) : le b₁ < le b₂ ↔ b₁ < b₂ := by
  change (le b₁ ≤ le b₂ ∧ ¬ le b₂ ≤ le b₁) ↔ b₁ < b₂
  simp only [le_leRel_le]; exact lt_iff_le_not_ge.symm

/-- Equivalence between `r₁ ≤ r₂` and pointwise implication of `toPred`. -/
theorem le_iff_forall_imp {r₁ r₂ : RightBound} :
    r₁ ≤ r₂ ↔ ∀ t : ℝ, r₁.toPred t → r₂.toPred t := by
  cases r₁ with
  | lt b₁ =>
    cases r₂ with
    | lt b₂ =>
      simp only [lt_leRel_lt, toPred]
      exact ⟨fun h t ht ↦ lt_of_lt_of_le ht h, fun h ↦ by
        by_contra hlt
        have hgt := lt_of_not_ge hlt
        exact not_lt_of_ge ((h ((b₁ + b₂) / 2) (by linarith)).le) (by linarith)⟩
    | le b₂ =>
      simp only [lt_leRel_le, toPred]
      exact ⟨fun h t ht ↦ le_trans ht.le h, fun h ↦ by
        by_contra hlt
        have hgt := lt_of_not_ge hlt
        exact not_le_of_gt (by linarith : b₂ < (b₁ + b₂) / 2) (h ((b₁ + b₂) / 2) (by linarith))⟩
    | top =>
      simp only [any_leRel_top, toPred, implies_true]
  | le b₁ =>
    cases r₂ with
    | lt b₂ =>
      simp only [le_leRel_lt, toPred]
      exact ⟨fun h t ht ↦ lt_of_le_of_lt ht h, fun h ↦ h b₁ le_rfl⟩
    | le b₂ =>
      simp only [le_leRel_le, toPred]
      exact ⟨fun h t ht ↦ ht.trans h, fun h ↦ h b₁ le_rfl⟩
    | top =>
      simp only [any_leRel_top, toPred, implies_true]
  | top =>
    cases r₂ with
    | lt b₂ =>
      simp only [not_top_le_lt, toPred, true_implies, false_iff, not_forall, not_lt]
      exact ⟨b₂, le_rfl⟩
    | le b₂ =>
      simp only [not_top_le_le, toPred, true_implies, false_iff, not_forall, not_le]
      exact ⟨b₂ + 1, by linarith⟩
    | top =>
      simp only [any_leRel_top, toPred, implies_true]

/-- Linear order on `RightBound`. -/
noncomputable instance instLinearOrder : LinearOrder RightBound where
  le := (· ≤ ·)
  lt := (· < ·)
  le_refl r := le_iff_forall_imp.mpr fun _ h ↦ h
  le_trans r₁ r₂ r₃ h₁₂ h₂₃ :=
    le_iff_forall_imp.mpr fun t ht ↦
      le_iff_forall_imp.mp h₂₃ t (le_iff_forall_imp.mp h₁₂ t ht)
  le_antisymm r₁ r₂ h₁₂ h₂₁ := by
    cases r₁ with
    | lt b₁ =>
      cases r₂ with
      | lt b₂ => exact congrArg lt (le_antisymm h₁₂ h₂₁)
      | le b₂ =>
        rw [lt_leRel_le] at h₁₂; rw [le_leRel_lt] at h₂₁
        exact (not_lt_of_ge h₁₂ h₂₁).elim
      | top => exact (not_top_le_lt _ h₂₁).elim
    | le b₁ =>
      cases r₂ with
      | lt b₂ =>
        rw [le_leRel_lt] at h₁₂; rw [lt_leRel_le] at h₂₁
        exact (not_lt_of_ge h₂₁ h₁₂).elim
      | le b₂ => exact congrArg le (le_antisymm h₁₂ h₂₁)
      | top => exact (not_top_le_le _ h₂₁).elim
    | top =>
      cases r₂ with
      | lt b₂ => exact (not_top_le_lt _ h₁₂).elim
      | le b₂ => exact (not_top_le_le _ h₁₂).elim
      | top => rfl
  le_total r₁ r₂ := by
    cases r₁ <;> cases r₂
    · simp only [lt_leRel_lt]; exact le_total _ _
    · simp only [lt_leRel_le, le_leRel_lt]; exact le_or_gt _ _
    · simp
    · simp only [le_leRel_lt, lt_leRel_le]; exact lt_or_ge _ _
    · simp only [le_leRel_le]; exact le_total _ _
    · simp
    · simp
    · simp
    · simp
  lt_iff_le_not_ge _ _ := Iff.rfl
  toDecidableLE := Classical.decRel _

/-- Strict order `r₁ < r₂` holds iff there is `t : ℝ` satisfying `r₂.toPred t` and
`¬ r₁.toPred t`. -/
theorem lt_iff_exists_not_imp {r₁ r₂ : RightBound} :
    r₁ < r₂ ↔ ∃ t : ℝ, r₂.toPred t ∧ ¬ r₁.toPred t := by
  rw [lt_iff_le_not_ge]
  constructor
  · intro ⟨_, hnot⟩
    rw [le_iff_forall_imp] at hnot
    push Not at hnot
    exact hnot
  · rintro ⟨t, ht₂, ht₁⟩
    refine ⟨?_, fun h₂₁ ↦ ht₁ (le_iff_forall_imp.mp h₂₁ t ht₂)⟩
    rcases le_total r₁ r₂ with h | h
    · exact h
    · exact (ht₁ (le_iff_forall_imp.mp h t ht₂)).elim

end RightBound

/-- A nonempty persistence interval over `ℝ`, supporting closed `[a, b]` (`RightBound.le`),
half-open `[a, b)` (`RightBound.lt`), and infinite rays `[a, ∞)` (`RightBound.top`). -/
@[ext]
structure PersistenceInterval where
  /-- Birth parameter `a ∈ ℝ`. -/
  birth : ℝ
  /-- Right-endpoint specification (`lt b`, `le b`, or `top`). -/
  right : RightBound
  /-- Nonemptiness: `birth` satisfies the right bound. -/
  birth_valid : right.toPred birth

namespace PersistenceInterval

/-- Construct a closed persistence interval `[a, b]` for `a ≤ b`. -/
def closed (a b : ℝ) (hab : a ≤ b) : PersistenceInterval :=
  ⟨a, .le b, hab⟩

/-- Construct a half-open persistence interval `[a, b)` for `a < b`. -/
def ico (a b : ℝ) (hab : a < b) : PersistenceInterval :=
  ⟨a, .lt b, hab⟩

/-- Construct an infinite persistence interval `[a, ∞)`. -/
def ici (a : ℝ) : PersistenceInterval :=
  ⟨a, .top, trivial⟩

@[simp] lemma birth_closed (a b : ℝ) (hab : a ≤ b) : (closed a b hab).birth = a := rfl

@[simp] lemma right_closed (a b : ℝ) (hab : a ≤ b) : (closed a b hab).right = .le b := rfl

@[simp] lemma birth_ico (a b : ℝ) (hab : a < b) : (ico a b hab).birth = a := rfl

@[simp] lemma right_ico (a b : ℝ) (hab : a < b) : (ico a b hab).right = .lt b := rfl

@[simp] lemma birth_ici (a : ℝ) : (ici a).birth = a := rfl

@[simp] lemma right_ici (a : ℝ) : (ici a).right = .top := rfl

/-- Right endpoint of `I` in `WithTop ℝ`. -/
def death (I : PersistenceInterval) : WithTop ℝ :=
  I.right.toWithTop

@[simp] lemma death_closed (a b : ℝ) (hab : a ≤ b) :
    (closed a b hab).death = (b : WithTop ℝ) := rfl

@[simp] lemma death_ico (a b : ℝ) (hab : a < b) :
    (ico a b hab).death = (b : WithTop ℝ) := rfl

@[simp] lemma death_ici (a : ℝ) : (ici a).death = ⊤ := rfl

/-- Underlying order-convex subset of `ℝ` cut out by `I`. -/
def toSet (I : PersistenceInterval) : Set ℝ :=
  {t : ℝ | I.birth ≤ t ∧ I.right.toPred t}

/-- Definitional unfolding of `PersistenceInterval.toSet`. -/
lemma toSet_def (I : PersistenceInterval) :
    I.toSet = {t : ℝ | I.birth ≤ t ∧ I.right.toPred t} := rfl

/-- Membership in `I.toSet`. -/
@[simp, grind =]
lemma mem_toSet_iff {I : PersistenceInterval} {t : ℝ} :
    t ∈ I.toSet ↔ I.birth ≤ t ∧ I.right.toPred t := Iff.rfl

/-- `toSet` of a closed interval `closed a b hab` is `Set.Icc a b`. -/
@[simp]
lemma toSet_closed (a b : ℝ) (hab : a ≤ b) :
    (closed a b hab).toSet = Set.Icc a b := rfl

/-- `toSet` of a half-open interval `ico a b hab` is `Set.Ico a b`. -/
@[simp]
lemma toSet_ico (a b : ℝ) (hab : a < b) :
    (ico a b hab).toSet = Set.Ico a b := rfl

/-- `toSet` of an infinite ray `ici a` is `Set.Ici a`. -/
@[simp]
lemma toSet_ici (a : ℝ) :
    (ici a).toSet = Set.Ici a := by
  ext t
  simp [ici, RightBound.toPred]

/-- Every persistence interval is order-convex. -/
instance instOrdConnectedToSet (I : PersistenceInterval) : I.toSet.OrdConnected :=
  ⟨fun _ hx _ hy _ hz ↦ ⟨hx.1.trans hz.1, RightBound.toPred_anti hz.2 hy.2⟩⟩

/-- Every persistence interval contains `I.birth`. -/
lemma birth_mem_toSet (I : PersistenceInterval) : I.birth ∈ I.toSet :=
  ⟨le_rfl, I.birth_valid⟩

/-- Every closed persistence interval `closed a b hab` contains `b`. -/
lemma right_mem_toSet_closed {a b : ℝ} (hab : a ≤ b) : b ∈ (closed a b hab).toSet :=
  ⟨hab, le_rfl⟩

/-- The persistence barcode order:
`I ≤ J ↔ I.right < J.right ∨ (I.right = J.right ∧ I.birth ≤ J.birth)`. -/
instance instLE : LE PersistenceInterval where
  le I J := I.right < J.right ∨ (I.right = J.right ∧ I.birth ≤ J.birth)

/-- Strict barcode order:
`I < J ↔ I.right < J.right ∨ (I.right = J.right ∧ I.birth < J.birth)`. -/
instance instLT : LT PersistenceInterval where
  lt I J := I.right < J.right ∨ (I.right = J.right ∧ I.birth < J.birth)

/-- Unfolding characterization of `≤` on `PersistenceInterval`. -/
@[grind =]
lemma le_iff {I J : PersistenceInterval} :
    I ≤ J ↔ I.right < J.right ∨ (I.right = J.right ∧ I.birth ≤ J.birth) := Iff.rfl

/-- Unfolding characterization of `<` on `PersistenceInterval`. -/
@[grind =]
lemma lt_iff {I J : PersistenceInterval} :
    I < J ↔ I.right < J.right ∨ (I.right = J.right ∧ I.birth < J.birth) := Iff.rfl

/-- `PersistenceInterval` is linearly ordered by `(right, birth)` lexicographically. -/
noncomputable instance instLinearOrder : LinearOrder PersistenceInterval where
  le := (· ≤ ·)
  lt := (· < ·)
  le_refl I := Or.inr ⟨rfl, le_rfl⟩
  le_trans _ _ _ h₁ h₂ := by
    rcases h₁ with h₁ | ⟨hd₁, hb₁⟩
    · rcases h₂ with h₂ | ⟨hd₂, _⟩
      · exact Or.inl (h₁.trans h₂)
      · exact Or.inl (hd₂ ▸ h₁)
    · rcases h₂ with h₂ | ⟨hd₂, hb₂⟩
      · exact Or.inl (hd₁.symm ▸ h₂)
      · exact Or.inr ⟨hd₁.trans hd₂, hb₁.trans hb₂⟩
  le_antisymm _ _ h₁ h₂ := by
    rcases h₁ with h₁ | ⟨hd₁, hb₁⟩
    · rcases h₂ with h₂ | ⟨hd₂, _⟩
      · exact (lt_asymm h₁ h₂).elim
      · exact (ne_of_lt h₁ hd₂.symm).elim
    · rcases h₂ with h₂ | ⟨_, hb₂⟩
      · exact (ne_of_lt h₂ hd₁.symm).elim
      · exact PersistenceInterval.ext (le_antisymm hb₁ hb₂) hd₁
  le_total I J := by
    rcases lt_trichotomy I.right J.right with h | h | h
    · exact Or.inl (Or.inl h)
    · rcases le_total I.birth J.birth with hb | hb
      · exact Or.inl (Or.inr ⟨h, hb⟩)
      · exact Or.inr (Or.inr ⟨h.symm, hb⟩)
    · exact Or.inr (Or.inl h)
  lt_iff_le_not_ge I J := by
    constructor
    · rintro (h | ⟨hd, hb⟩)
      · refine ⟨Or.inl h, fun hJI ↦ ?_⟩
        rcases hJI with hJI | ⟨hd', _⟩
        · exact lt_asymm h hJI
        · exact ne_of_lt h hd'.symm
      · refine ⟨Or.inr ⟨hd, hb.le⟩, fun hJI ↦ ?_⟩
        rcases hJI with hJI | ⟨_, hb'⟩
        · exact lt_irrefl I.right (hd ▸ hJI)
        · exact not_lt_of_ge hb' hb
    · rintro ⟨hIJ, hnot⟩
      rcases hIJ with h | ⟨hd, hb⟩
      · exact Or.inl h
      · rcases eq_or_lt_of_le hb with hbeq | hblt
        · exact (hnot (Or.inr ⟨hd.symm, hbeq.symm.le⟩)).elim
        · exact Or.inr ⟨hd, hblt⟩
  toDecidableLE := Classical.decRel _

/-- Two intervals $I_1$ and $I_2$ are nested if $I_1 \neq I_2$, $a_1 \le a_2$, and
$I_2.\mathrm{right} \le I_1.\mathrm{right}$ (i.e. $I_2 \subsetneq I_1$). -/
def IsNested (I₁ I₂ : PersistenceInterval) : Prop :=
  I₁ ≠ I₂ ∧ I₁.birth ≤ I₂.birth ∧ I₂.right ≤ I₁.right

/-- Unfolding characterization of `PersistenceInterval.IsNested`. -/
@[grind =]
lemma isNested_iff {I₁ I₂ : PersistenceInterval} :
    IsNested I₁ I₂ ↔ I₁ ≠ I₂ ∧ I₁.birth ≤ I₂.birth ∧ I₂.right ≤ I₁.right := Iff.rfl

/-- Strict nesting in the sense of Gonzalez-Diaz et al. Theorem 5.5: $a_1 < a_2$ and
$I_2.\mathrm{right} \le I_1.\mathrm{right}$. -/
def IsStrictlyNested (I₁ I₂ : PersistenceInterval) : Prop :=
  I₁.birth < I₂.birth ∧ I₂.right ≤ I₁.right

/-- Unfolding characterization of `PersistenceInterval.IsStrictlyNested`. -/
@[grind =]
lemma isStrictlyNested_iff {I₁ I₂ : PersistenceInterval} :
    IsStrictlyNested I₁ I₂ ↔ I₁.birth < I₂.birth ∧ I₂.right ≤ I₁.right := Iff.rfl

/-- Equal birth parameters preclude strict nesting. -/
lemma not_isStrictlyNested_of_birth_eq {I₁ I₂ : PersistenceInterval}
    (hb : I₁.birth = I₂.birth) : ¬ IsStrictlyNested I₁ I₂ :=
  fun h ↦ lt_irrefl I₁.birth (hb ▸ h.1)

/-- Equivalent characterization of set inclusion `I₁.toSet ⊆ I₂.toSet` via endpoints. -/
theorem toSet_subset_iff {I₁ I₂ : PersistenceInterval} :
    I₁.toSet ⊆ I₂.toSet ↔ I₂.birth ≤ I₁.birth ∧ I₁.right ≤ I₂.right := by
  constructor
  · intro hsub
    refine ⟨(hsub I₁.birth_mem_toSet).1, RightBound.le_iff_forall_imp.mpr fun t ht ↦ ?_⟩
    rcases le_or_gt I₁.birth t with hle | hlt
    · exact (hsub ⟨hle, ht⟩).2
    · exact RightBound.toPred_anti hlt.le (hsub I₁.birth_mem_toSet).2
  · rintro ⟨hb, hr⟩ t ⟨htb, htr⟩
    exact ⟨hb.trans htb, RightBound.le_iff_forall_imp.mp hr t htr⟩

/-- Equivalent characterization of `IsNested` via strict subset of underlying real sets. -/
lemma isNested_iff_ssubset {I₁ I₂ : PersistenceInterval} :
    IsNested I₁ I₂ ↔ I₂.toSet ⊂ I₁.toSet := by
  rw [isNested_iff, Set.ssubset_iff_subset_ne, toSet_subset_iff]
  refine ⟨fun ⟨hne, h⟩ ↦ ⟨h, fun heq ↦ hne ?_⟩,
    fun ⟨h, hne⟩ ↦ ⟨fun heq ↦ hne (by rw [heq]), h⟩⟩
  obtain ⟨hb1, hr1⟩ := toSet_subset_iff.mp (heq.subset : I₂.toSet ⊆ I₁.toSet)
  obtain ⟨hb2, hr2⟩ := toSet_subset_iff.mp (heq.symm.subset : I₁.toSet ⊆ I₂.toSet)
  exact PersistenceInterval.ext (le_antisymm hb1 hb2) (le_antisymm hr2 hr1)

/-- Lower-corner subset
$\mathbf{B}^+_I = \{J \in \mathbf{B} \mid a_J \le a_I \land J.\mathrm{right} \le I.\mathrm{right}\}$
associated to an interval $I$ and a finite barcode $\mathbf{B}$. -/
noncomputable def lowerCorner (B : Finset PersistenceInterval) (I : PersistenceInterval) :
    Finset PersistenceInterval := by
  classical
  exact B.filter fun J ↦ J.birth ≤ I.birth ∧ J.right ≤ I.right

/-- Membership characterization for `PersistenceInterval.lowerCorner`. -/
@[simp, grind =]
lemma mem_lowerCorner_iff {B : Finset PersistenceInterval} {I J : PersistenceInterval} :
    J ∈ lowerCorner B I ↔ J ∈ B ∧ J.birth ≤ I.birth ∧ J.right ≤ I.right := by
  classical
  simp [lowerCorner]

/-- Every element of `lowerCorner B I` is `≤ I` in the barcode order. -/
lemma le_of_mem_lowerCorner {B : Finset PersistenceInterval} {I J : PersistenceInterval}
    (hJ : J ∈ lowerCorner B I) : J ≤ I := by
  rw [mem_lowerCorner_iff] at hJ
  rcases eq_or_lt_of_le hJ.2.2 with hd | hd
  · exact Or.inr ⟨hd, hJ.2.1⟩
  · exact Or.inl hd

/-- If $I \in \mathbf{B}$, then $I \in \mathbf{B}^+_I$. -/
lemma mem_lowerCorner_self {B : Finset PersistenceInterval} {I : PersistenceInterval} (hI : I ∈ B) :
    I ∈ lowerCorner B I :=
  mem_lowerCorner_iff.mpr ⟨hI, le_rfl, le_rfl⟩

/-- When all intervals in $\mathbf{B}$ have the same birth parameter $a_0$, the lower corner
$\mathbf{B}^+_I$ coincides with the order prefix $\{L \in \mathbf{B} \mid L \le I\}$. -/
theorem lowerCorner_eq_filter_le_of_birth_const {B : Finset PersistenceInterval} {a₀ : ℝ}
    (hB : ∀ L ∈ B, L.birth = a₀) {I : PersistenceInterval} (hI : I.birth = a₀) :
    lowerCorner B I = B.filter (fun L ↦ L ≤ I) := by
  ext L
  simp only [mem_lowerCorner_iff, Finset.mem_filter, le_iff]
  refine ⟨fun ⟨hLB, hb, hd⟩ ↦ ⟨hLB, ?_⟩, fun ⟨hLB, hle⟩ ↦ ⟨hLB, ?_, ?_⟩⟩
  · rcases eq_or_lt_of_le hd with hdeq | hdlt
    · exact Or.inr ⟨hdeq, hb⟩
    · exact Or.inl hdlt
  · rw [hB L hLB, hI]
  · rcases hle with hdlt | ⟨hdeq, _⟩
    · exact hdlt.le
    · exact hdeq.le

/-- When two intervals share a common birth parameter, `I ≤ J ↔ I.right ≤ J.right`. -/
lemma le_iff_right_le_of_birth_eq {I J : PersistenceInterval} (hb : I.birth = J.birth) :
    I ≤ J ↔ I.right ≤ J.right := by
  rw [le_iff]
  constructor
  · rintro (h | ⟨hd, _⟩)
    · exact h.le
    · exact hd.le
  · intro h
    rcases eq_or_lt_of_le h with hd | hd
    · exact Or.inr ⟨hd, hb.le⟩
    · exact Or.inl hd

end PersistenceInterval

/-! ### Partial matchings between finite barcodes -/

/-- A partial matching between finite barcodes `A` and `B` is a finite set of pairs
`(I, J) ∈ A × B` such that each `I ∈ A` and each `J ∈ B` appears in at most one matched pair. -/
structure PartialMatching (A B : Finset PersistenceInterval) where
  /-- The finite set of matched pairs `(I, J)`. -/
  pairs : Finset (PersistenceInterval × PersistenceInterval)
  /-- Every matched pair lies in `A × B`. -/
  subset_prod : ∀ p ∈ pairs, p.1 ∈ A ∧ p.2 ∈ B
  /-- Each `I ∈ A` is matched to at most one `J ∈ B`. -/
  unique_right : ∀ p₁ ∈ pairs, ∀ p₂ ∈ pairs, p₁.1 = p₂.1 → p₁.2 = p₂.2
  /-- Each `J ∈ B` is matched to at most one `I ∈ A`. -/
  unique_left : ∀ p₁ ∈ pairs, ∀ p₂ ∈ pairs, p₁.2 = p₂.2 → p₁.1 = p₂.1

/-! ### Interval decompositions, associated matrices, and induced block functions -/

section IntervalDecomp

variable {K : Type*} [Field K]

/-- A finite multiplicity-free interval-module decomposition (persistence basis) of a
$1$-parameter persistence module $V : \mathbb{R} \to \mathrm{ModuleCat}\,K$ over a field $K$. -/
structure IntervalDecomp (V : ℝ ⥤ ModuleCat K) where
  /-- The finite barcode $\mathbf{B}(V)$ (without repeated intervals). -/
  barcode : Finset PersistenceInterval
  /-- Objectwise $K$-linear equivalence with the finite product of interval modules. -/
  equiv : ∀ t : ℝ, V.obj t ≃ₗ[K] (∀ I : barcode, (intervalModule K I.val.toSet).obj t)
  /-- Naturality: the equivalence intertwines transition maps along every $s \le t$. -/
  map_equiv : ∀ ⦃s t : ℝ⦄ (h : s ≤ t) (v : V.obj s) (I : barcode),
    equiv t (V.map (homOfLE h) v) I = (intervalModule K I.val.toSet).map (homOfLE h) (equiv s v I)

namespace IntervalDecomp

/-- Order isomorphism `Fin d.barcode.card ≃o d.barcode` sorting the barcode in barcode order. -/
noncomputable def orderIsoFin {V : ℝ ⥤ ModuleCat K} (d : IntervalDecomp V) :
    Fin d.barcode.card ≃o d.barcode :=
  d.barcode.orderIsoOfFin rfl

/-- The `j`-th interval in the ordered barcode of `d`. -/
noncomputable def intervalAt {V : ℝ ⥤ ModuleCat K} (d : IntervalDecomp V)
    (j : Fin d.barcode.card) : PersistenceInterval :=
  (d.orderIsoFin j).val

/-- Definitional unfolding of `IntervalDecomp.intervalAt`. -/
lemma intervalAt_def {V : ℝ ⥤ ModuleCat K} (d : IntervalDecomp V) (j : Fin d.barcode.card) :
    d.intervalAt j = (d.orderIsoFin j).val := rfl

/-- Every `d.intervalAt j` belongs to `d.barcode`. -/
lemma intervalAt_mem {V : ℝ ⥤ ModuleCat K} (d : IntervalDecomp V) (j : Fin d.barcode.card) :
    d.intervalAt j ∈ d.barcode :=
  (d.orderIsoFin j).property

/-- Strict monotonicity of `d.intervalAt`. -/
lemma strictMono_intervalAt {V : ℝ ⥤ ModuleCat K} (d : IntervalDecomp V) :
    StrictMono d.intervalAt :=
  fun _ _ h ↦ d.orderIsoFin.strictMono h

/-- Injectivity of `d.intervalAt`. -/
lemma intervalAt_injective {V : ℝ ⥤ ModuleCat K} (d : IntervalDecomp V) :
    Function.Injective d.intervalAt :=
  d.strictMono_intervalAt.injective

/-- Transporting an interval decomposition `dV` of `V` along a persistence isomorphism
`e : V ≅ V'` produces an interval decomposition of `V'` with the exact same barcode. -/
noncomputable def mapIso {V V' : ℝ ⥤ ModuleCat K} (dV : IntervalDecomp V) (e : V ≅ V') :
    IntervalDecomp V' where
  barcode := dV.barcode
  equiv t := (e.symm.app t).toLinearEquiv.trans (dV.equiv t)
  map_equiv s t h v I := by
    simp only [LinearEquiv.trans_apply]
    have hnat := congrArg (fun φ : V'.obj s ⟶ V.obj t ↦ φ.hom v) (e.inv.naturality (homOfLE h))
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hnat
    have h1 : (e.symm.app t).toLinearEquiv (V'.map (homOfLE h) v) =
        V.map (homOfLE h) ((e.symm.app s).toLinearEquiv v) := hnat
    rw [h1, dV.map_equiv h]

/-- Canonical persistence basis element `basisVec d I ht : V.obj t` corresponding to generator `1`
of interval `I ∈ d.barcode` at parameter `t ∈ I.toSet`. -/
noncomputable def basisVec {V : ℝ ⥤ ModuleCat K} (d : IntervalDecomp V)
    (I : d.barcode) {t : ℝ} (ht : t ∈ I.val.toSet) : V.obj t := by
  classical
  exact (d.equiv t).symm (Pi.single I ((intervalModuleObjLinearEquiv K ht).symm 1))

/-- Coordinate evaluation of `basisVec d I ht` under `d.equiv t`. -/
@[simp]
lemma equiv_basisVec {V : ℝ ⥤ ModuleCat K} (d : IntervalDecomp V) (I : d.barcode)
    {t : ℝ} (ht : t ∈ I.val.toSet) (J : d.barcode) :
    d.equiv t (d.basisVec I ht) J =
      have := Classical.decEq d.barcode
      if h : J = I then h ▸ (intervalModuleObjLinearEquiv K ht).symm 1 else 0 := by
  classical
  simp only [basisVec, LinearEquiv.apply_symm_apply]
  by_cases h : J = I
  · subst h; simp
  · simp [h]

/-- Transition maps carry `basisVec d I hs` to `basisVec d I ht` when `s ≤ t` and both lie in
`I.toSet`. -/
lemma map_basisVec {V : ℝ ⥤ ModuleCat K} (d : IntervalDecomp V) (I : d.barcode)
    {s t : ℝ} (hst : s ≤ t) (hs : s ∈ I.val.toSet) (ht : t ∈ I.val.toSet) :
    V.map (homOfLE hst) (d.basisVec I hs) = d.basisVec I ht := by
  classical
  apply (d.equiv t).injective
  funext J
  rw [d.map_equiv hst, d.equiv_basisVec, d.equiv_basisVec]
  by_cases h : J = I
  · subst h
    simp only [↓reduceDIte]
    exact intervalModule_map_symm_apply K (homOfLE hst) hs ht 1
  · simp [h]

/-- Transition maps kill `basisVec d I hs` when `t ∉ I.toSet`. -/
lemma map_basisVec_eq_zero {V : ℝ ⥤ ModuleCat K} (d : IntervalDecomp V) (I : d.barcode)
    {s t : ℝ} (hst : s ≤ t) (hs : s ∈ I.val.toSet) (ht : t ∉ I.val.toSet) :
    V.map (homOfLE hst) (d.basisVec I hs) = 0 := by
  classical
  apply (d.equiv t).injective
  funext J
  rw [d.map_equiv hst, map_zero, Pi.zero_apply, d.equiv_basisVec]
  by_cases h : J = I
  · subst h
    simp only [↓reduceDIte]
    have hsub := subsingleton_intervalModule_obj_of_notMem K ht
    exact Subsingleton.elim _ _
  · simp [h]

/-- Matrix entry $F_{J, I} \in K$ of a morphism $f : V \longrightarrow U$ between decomposed
persistence modules. -/
noncomputable def matrixEntry {V U : ℝ ⥤ ModuleCat K} (dV : IntervalDecomp V)
    (dU : IntervalDecomp U) (f : V ⟶ U) (J : dU.barcode) (I : dV.barcode) : K := by
  classical
  exact if h : I.val.birth ∈ J.val.toSet then
    intervalModuleObjLinearEquiv K h
      (dU.equiv I.val.birth (f.app I.val.birth (dV.basisVec I I.val.birth_mem_toSet)) J)
  else 0

/-- Definitional unfolding of `IntervalDecomp.matrixEntry`. -/
lemma matrixEntry_def {V U : ℝ ⥤ ModuleCat K} (dV : IntervalDecomp V)
    (dU : IntervalDecomp U) (f : V ⟶ U) (J : dU.barcode) (I : dV.barcode) :
    matrixEntry dV dU f J I =
      have := Classical.propDecidable (I.val.birth ∈ J.val.toSet)
      if h : I.val.birth ∈ J.val.toSet then
        intervalModuleObjLinearEquiv K h
          (dU.equiv I.val.birth (f.app I.val.birth (dV.basisVec I I.val.birth_mem_toSet)) J)
      else 0 := by
  unfold matrixEntry
  split_ifs <;> rfl

/-- `matrixEntry dV dU f J I = 0` whenever `I.birth ∉ J.toSet`. -/
lemma matrixEntry_eq_zero_of_notMem {V U : ℝ ⥤ ModuleCat K} (dV : IntervalDecomp V)
    (dU : IntervalDecomp U) (f : V ⟶ U) {J : dU.barcode} {I : dV.barcode}
    (h : I.val.birth ∉ J.val.toSet) :
    matrixEntry dV dU f J I = 0 := by
  simp [matrixEntry, h]

/-- For any $t \in I \cap J$, the $J$-coordinate of $f_t(e_I(t))$ equals
`matrixEntry dV dU f J I`. -/
theorem matrixEntry_eq_coord_at {V U : ℝ ⥤ ModuleCat K} (dV : IntervalDecomp V)
    (dU : IntervalDecomp U) (f : V ⟶ U) (J : dU.barcode) (I : dV.barcode)
    {t : ℝ} (htI : t ∈ I.val.toSet) (htJ : t ∈ J.val.toSet) :
    intervalModuleObjLinearEquiv K htJ (dU.equiv t (f.app t (dV.basisVec I htI)) J) =
      matrixEntry dV dU f J I := by
  classical
  have hle : I.val.birth ≤ t := htI.1
  have hnat := congrArg (fun φ : V.obj I.val.birth ⟶ U.obj t ↦
    φ (dV.basisVec I I.val.birth_mem_toSet)) (f.naturality (homOfLE hle))
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hnat
  rw [dV.map_basisVec I hle I.val.birth_mem_toSet htI] at hnat
  have hcoord : dU.equiv t (f.app t (dV.basisVec I htI)) J =
      (intervalModule K J.val.toSet).map (homOfLE hle)
        (dU.equiv I.val.birth (f.app I.val.birth (dV.basisVec I I.val.birth_mem_toSet)) J) := by
    rw [← dU.map_equiv hle]
    exact congrArg (fun u ↦ dU.equiv t u J) hnat
  by_cases hbirthJ : I.val.birth ∈ J.val.toSet
  · rw [hcoord, intervalModuleObjLinearEquiv_map_apply K (homOfLE hle) hbirthJ htJ]
    simp [matrixEntry, hbirthJ]
  · have hzero : (intervalModule K J.val.toSet).map (homOfLE hle) = 0 :=
      intervalModule_map_eq_zero_of_notMem_left K (homOfLE hle) hbirthJ
    rw [hcoord, hzero]
    simp only [matrixEntry, hbirthJ, ↓reduceDIte]
    exact map_zero _

/-- A morphism $f : V \longrightarrow U$ has `matrixEntry dV dU f J I = 0` whenever
`I.1.right < J.1.right`. -/
theorem matrixEntry_eq_zero_of_right_lt {V U : ℝ ⥤ ModuleCat K} (dV : IntervalDecomp V)
    (dU : IntervalDecomp U) (f : V ⟶ U) (J : dU.barcode) (I : dV.barcode)
    (h : I.val.right < J.val.right) :
    matrixEntry dV dU f J I = 0 := by
  classical
  by_cases hbirthJ : I.val.birth ∈ J.val.toSet
  · obtain ⟨t, htJ, htI⟩ := RightBound.lt_iff_exists_not_imp.mp h
    have hle : I.val.birth ≤ t := by
      by_contra hnot
      exact htI (RightBound.toPred_anti (le_of_not_ge hnot) I.val.birth_valid)
    have ht_memJ : t ∈ J.val.toSet := ⟨hbirthJ.1.trans hle, htJ⟩
    have ht_notI : t ∉ I.val.toSet := fun hmem ↦ htI hmem.2
    have hnat := congrArg (fun φ : V.obj I.val.birth ⟶ U.obj t ↦
      φ (dV.basisVec I I.val.birth_mem_toSet)) (f.naturality (homOfLE hle))
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hnat
    rw [dV.map_basisVec_eq_zero I hle I.val.birth_mem_toSet ht_notI, map_zero] at hnat
    have hcoord := congrArg (fun u ↦ dU.equiv t u J) hnat.symm
    rw [dU.map_equiv hle, map_zero, Pi.zero_apply] at hcoord
    have heq := congrArg (intervalModuleObjLinearEquiv K ht_memJ) hcoord
    rw [intervalModuleObjLinearEquiv_map_apply K (homOfLE hle) hbirthJ ht_memJ,
      map_zero] at heq
    simpa [matrixEntry, hbirthJ] using heq
  · simp [matrixEntry, hbirthJ]

/-- Support condition: if `matrixEntry dV dU f J I ≠ 0`, then
`J.birth ≤ I.birth`, `I.birth ∈ J.toSet`, and `J.right ≤ I.right`. -/
theorem support_of_matrixEntry_ne_zero {V U : ℝ ⥤ ModuleCat K} (dV : IntervalDecomp V)
    (dU : IntervalDecomp U) (f : V ⟶ U) {J : dU.barcode} {I : dV.barcode}
    (hne : matrixEntry dV dU f J I ≠ 0) :
    J.val.birth ≤ I.val.birth ∧ I.val.birth ∈ J.val.toSet ∧ J.val.right ≤ I.val.right := by
  classical
  have hbirthJ : I.val.birth ∈ J.val.toSet := by
    by_contra hnot
    exact hne (by simp [matrixEntry, hnot])
  have hright : J.val.right ≤ I.val.right := by
    by_contra hnot
    exact hne (matrixEntry_eq_zero_of_right_lt dV dU f J I (lt_of_not_ge hnot))
  exact ⟨hbirthJ.1, hbirthJ, hright⟩

/-- `matrixEntry dV dU f J I = 0` whenever `I < J` in the barcode order. -/
theorem matrixEntry_eq_zero_of_lt {V U : ℝ ⥤ ModuleCat K} (dV : IntervalDecomp V)
    (dU : IntervalDecomp U) (f : V ⟶ U) {J : dU.barcode} {I : dV.barcode} (h : I.val < J.val) :
    matrixEntry dV dU f J I = 0 := by
  by_contra hne
  obtain ⟨hb, _, hd⟩ := support_of_matrixEntry_ne_zero dV dU f hne
  rw [PersistenceInterval.lt_iff] at h
  rcases h with hdt | ⟨_, hbt⟩
  · exact not_lt_of_ge hd hdt
  · exact not_lt_of_ge hb hbt

/-- The associated matrix $F \in M_{\#\mathbf{B}(U) \times \#\mathbf{B}(V)}(K)$ of a morphism
$f : V \longrightarrow U$ with respect to interval decompositions `dV` and `dU`. -/
noncomputable def associatedMatrix {V U : ℝ ⥤ ModuleCat K} (dV : IntervalDecomp V)
    (dU : IntervalDecomp U) (f : V ⟶ U) :
    Matrix (Fin dU.barcode.card) (Fin dV.barcode.card) K :=
  Matrix.of fun r c ↦ matrixEntry dV dU f (dU.orderIsoFin r) (dV.orderIsoFin c)

/-- Definitional entry formula for `IntervalDecomp.associatedMatrix`. -/
@[simp, grind =]
lemma associatedMatrix_apply {V U : ℝ ⥤ ModuleCat K} (dV : IntervalDecomp V)
    (dU : IntervalDecomp U) (f : V ⟶ U) (r : Fin dU.barcode.card) (c : Fin dV.barcode.card) :
    associatedMatrix dV dU f r c = matrixEntry dV dU f (dU.orderIsoFin r) (dV.orderIsoFin c) :=
  rfl

/-- Reconstruction of `(f.app t) v` at `t ∈ J` from `matrixEntry`. -/
theorem equiv_app_eq_sum_matrixEntry {V U : ℝ ⥤ ModuleCat K} (dV : IntervalDecomp V)
    (dU : IntervalDecomp U) (f : V ⟶ U) (t : ℝ) (v : V.obj t) (J : dU.barcode)
    (htJ : t ∈ J.val.toSet) :
    intervalModuleObjLinearEquiv K htJ (dU.equiv t (f.app t v) J) =
      ∑ I : dV.barcode,
        have := Classical.propDecidable (t ∈ I.val.toSet)
        if htI : t ∈ I.val.toSet then
          matrixEntry dV dU f J I * intervalModuleObjLinearEquiv K htI (dV.equiv t v I)
        else 0 := by
  classical
  have hv_eq : v = ∑ I : dV.barcode,
      if htI : t ∈ I.val.toSet then
        (intervalModuleObjLinearEquiv K htI (dV.equiv t v I)) • dV.basisVec I htI
      else 0 := by
    apply (dV.equiv t).injective
    funext I'
    rw [map_sum, Finset.sum_apply, Finset.sum_eq_single I']
    · by_cases htI' : t ∈ I'.val.toSet
      · simp only [htI', ↓reduceDIte, map_smul, Pi.smul_apply, dV.equiv_basisVec]
        funext ⟨_⟩
        change (dV.equiv t v I') ⟨_⟩ =
          intervalModuleObjLinearEquiv K htI' (dV.equiv t v I') *
            (intervalModuleObjLinearEquiv K htI').symm 1 ⟨_⟩
        rw [intervalModuleObjLinearEquiv_symm_apply, mul_one, intervalModuleObjLinearEquiv_apply]
      · simp only [htI', ↓reduceDIte, map_zero, Pi.zero_apply]
        have hsub := subsingleton_intervalModule_obj_of_notMem K htI'
        exact Subsingleton.elim _ _
    · intro I _ hII'
      by_cases htI : t ∈ I.val.toSet
      · simp [htI, hII'.symm]
      · simp [htI]
    · intro h; exact (h (Finset.mem_univ I')).elim
  conv_lhs => rw [hv_eq]
  rw [map_sum, map_sum, Finset.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  by_cases htI : t ∈ I.val.toSet
  · simp only [htI, ↓reduceDIte, map_smul, Pi.smul_apply, smul_eq_mul]
    rw [matrixEntry_eq_coord_at dV dU f J I htI htJ, mul_comm]
  · simp only [htI, ↓reduceDIte, map_zero, Pi.zero_apply]

/-- Composition formula for `matrixEntry` whenever `I_int.birth ∈ K_int`. -/
theorem matrixEntry_comp_of_birth_mem {V U W : ℝ ⥤ ModuleCat K} (dV : IntervalDecomp V)
    (dU : IntervalDecomp U) (dW : IntervalDecomp W) (f : V ⟶ U) (g : U ⟶ W)
    (K_int : dW.barcode) (I_int : dV.barcode) (hbirth : I_int.val.birth ∈ K_int.val.toSet) :
    matrixEntry dV dW (f ≫ g) K_int I_int =
      ∑ J : dU.barcode, matrixEntry dU dW g K_int J * matrixEntry dV dU f J I_int := by
  classical
  have hLHS : matrixEntry dV dW (f ≫ g) K_int I_int =
      intervalModuleObjLinearEquiv K hbirth
        (dW.equiv I_int.val.birth (g.app I_int.val.birth
          (f.app I_int.val.birth (dV.basisVec I_int I_int.val.birth_mem_toSet))) K_int) := by
    simp [matrixEntry, hbirth]
  rw [hLHS, equiv_app_eq_sum_matrixEntry dU dW g I_int.val.birth _ K_int hbirth]
  refine Finset.sum_congr rfl fun J _ ↦ ?_
  by_cases hJ : I_int.val.birth ∈ J.val.toSet
  · simp only [hJ, ↓reduceDIte]
    have hcoord : intervalModuleObjLinearEquiv K hJ
        (dU.equiv I_int.val.birth (f.app I_int.val.birth
          (dV.basisVec I_int I_int.val.birth_mem_toSet)) J) =
        matrixEntry dV dU f J I_int := by
      simp [matrixEntry, hJ]
    rw [hcoord]
  · simp only [hJ, ↓reduceDIte]
    have hf0 : matrixEntry dV dU f J I_int = 0 := by simp [matrixEntry, hJ]
    rw [hf0, mul_zero]

/-- `matrixEntry` of `𝟙 V` is the Kronecker delta. -/
theorem matrixEntry_id_eq {V : ℝ ⥤ ModuleCat K} (dV : IntervalDecomp V)
    (J I : dV.barcode) :
    matrixEntry dV dV (𝟙 V) J I =
      have := Classical.decEq dV.barcode
      if J = I then 1 else 0 := by
  classical
  simp only [matrixEntry, NatTrans.id_app, ModuleCat.hom_id, LinearMap.id_apply, dV.equiv_basisVec]
  by_cases hJI : J = I
  · subst hJI
    rw [dite_eq_left J.val.birth_mem_toSet]
    simp
  · by_cases hmem : I.val.birth ∈ J.val.toSet
    · rw [dite_eq_left hmem, dite_eq_right hJI, ite_eq_right hJI, map_zero]
    · rw [dite_eq_right hmem, ite_eq_right hJI]

/-- The associated matrix of `𝟙 V` is the identity matrix `1`. -/
@[simp]
theorem associatedMatrix_id {V : ℝ ⥤ ModuleCat K} (dV : IntervalDecomp V) :
    associatedMatrix dV dV (𝟙 V) = 1 := by
  classical
  ext r c
  rw [associatedMatrix_apply, matrixEntry_id_eq, Matrix.one_apply]
  by_cases hrc : r = c
  · subst hrc; simp
  · have hne : dV.orderIsoFin r ≠ dV.orderIsoFin c := fun h ↦ hrc (dV.orderIsoFin.injective h)
    simp [hrc, hne]

/-- Transporting `f : V ⟶ U` along isomorphisms `eV : V ≅ V'` and `eU : U ≅ U'` preserves
`matrixEntry` verbatim when the decompositions are transported via `mapIso`. -/
theorem matrixEntry_mapIso {V V' U U' : ℝ ⥤ ModuleCat K} (dV : IntervalDecomp V)
    (dU : IntervalDecomp U) (eV : V ≅ V') (eU : U ≅ U') (f : V ⟶ U) (f' : V' ⟶ U')
    (hcomm : f ≫ eU.hom = eV.hom ≫ f') (J : dU.barcode) (I : dV.barcode) :
    matrixEntry (dV.mapIso eV) (dU.mapIso eU) f' J I = matrixEntry dV dU f J I := by
  classical
  have hVinv : ∀ (t : ℝ) (x : V.obj t), eV.inv.app t (eV.hom.app t x) = x := fun t x ↦ by
    have h := congrArg (fun φ : V ⟶ V ↦ φ.app t x) eV.hom_inv_id
    simpa only [NatTrans.comp_app, ModuleCat.hom_comp, LinearMap.comp_apply, NatTrans.id_app,
      ModuleCat.hom_id, LinearMap.id_apply] using h
  have hUinv : ∀ (t : ℝ) (y : U.obj t), eU.inv.app t (eU.hom.app t y) = y := fun t y ↦ by
    have h := congrArg (fun φ : U ⟶ U ↦ φ.app t y) eU.hom_inv_id
    simpa only [NatTrans.comp_app, ModuleCat.hom_comp, LinearMap.comp_apply, NatTrans.id_app,
      ModuleCat.hom_id, LinearMap.id_apply] using h
  have hbasis : (dV.mapIso eV).basisVec I I.val.birth_mem_toSet =
      eV.hom.app I.val.birth (dV.basisVec I I.val.birth_mem_toSet) := by
    apply ((dV.mapIso eV).equiv I.val.birth).injective
    have hL : ((dV.mapIso eV).equiv I.val.birth) ((dV.mapIso eV).basisVec I I.val.birth_mem_toSet) =
        Pi.single I ((intervalModuleObjLinearEquiv K I.val.birth_mem_toSet).symm 1) := by
      unfold basisVec
      exact ((dV.mapIso eV).equiv I.val.birth).apply_symm_apply _
    rw [hL]
    change Pi.single I _ = dV.equiv I.val.birth (eV.inv.app I.val.birth
      (eV.hom.app I.val.birth (dV.basisVec I I.val.birth_mem_toSet)))
    rw [hVinv]
    unfold basisVec
    exact ((dV.equiv I.val.birth).apply_symm_apply _).symm
  unfold matrixEntry
  split_ifs with h
  · congr 1
    change dU.equiv I.val.birth (eU.inv.app I.val.birth (f'.app I.val.birth
      ((dV.mapIso eV).basisVec I I.val.birth_mem_toSet))) J = _
    rw [hbasis]
    have h1 := congrArg (fun φ : V ⟶ U' ↦ φ.app I.val.birth (dV.basisVec I I.val.birth_mem_toSet))
      hcomm.symm
    simp only [NatTrans.comp_app, ModuleCat.hom_comp, LinearMap.comp_apply] at h1
    rw [h1, hUinv]
  · rfl

/-- At a fixed parameter `t : ℝ`, when all intervals in `dV` and `dU` contain `t`,
`associatedMatrix` has rank equal to `Module.finrank K (LinearMap.range (f.app t).hom)`. -/
theorem rank_associatedMatrix_eq_finrank_range_at {V U : ℝ ⥤ ModuleCat K} (dV : IntervalDecomp V)
    (dU : IntervalDecomp U) (f : V ⟶ U) (t : ℝ)
    (htV : ∀ I ∈ dV.barcode, t ∈ I.toSet) (htU : ∀ J ∈ dU.barcode, t ∈ J.toSet) :
    (associatedMatrix dV dU f).rank = Module.finrank K (LinearMap.range (f.app t).hom) := by
  classical
  let eV : V.obj t ≃ₗ[K] (Fin dV.barcode.card → K) :=
    (dV.equiv t).trans
      ((LinearEquiv.piCongrLeft' K (fun I : dV.barcode ↦ (intervalModule K I.val.toSet).obj t)
        dV.orderIsoFin.symm.toEquiv).trans
        (LinearEquiv.piCongrRight fun c : Fin dV.barcode.card ↦
          intervalModuleObjLinearEquiv K (htV (dV.orderIsoFin c).val (dV.orderIsoFin c).property)))
  let eU : U.obj t ≃ₗ[K] (Fin dU.barcode.card → K) :=
    (dU.equiv t).trans
      ((LinearEquiv.piCongrLeft' K (fun J : dU.barcode ↦ (intervalModule K J.val.toSet).obj t)
        dU.orderIsoFin.symm.toEquiv).trans
        (LinearEquiv.piCongrRight fun r : Fin dU.barcode.card ↦
          intervalModuleObjLinearEquiv K (htU (dU.orderIsoFin r).val (dU.orderIsoFin r).property)))
  have hcomm : ∀ v : V.obj t,
      eU ((f.app t).hom v) = (associatedMatrix dV dU f).mulVecLin (eV v) := by
    intro v
    funext r
    simp only [eU, eV, LinearEquiv.trans_apply, LinearEquiv.piCongrRight_apply,
      LinearEquiv.piCongrLeft'_apply]
    have hhtU := htU (dU.orderIsoFin r).val (dU.orderIsoFin r).property
    change intervalModuleObjLinearEquiv K hhtU (dU.equiv t (f.app t v) (dU.orderIsoFin r)) = _
    rw [equiv_app_eq_sum_matrixEntry dV dU f t v (dU.orderIsoFin r) hhtU,
      Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
      ← Equiv.sum_comp dV.orderIsoFin.toEquiv]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    have hhtV := htV (dV.orderIsoFin c).val (dV.orderIsoFin c).property
    simp only [RelIso.coe_fn_toEquiv, associatedMatrix_apply, hhtV, ↓reduceDIte]
    rfl
  have hlin : eU.toLinearMap.comp (f.app t).hom =
      (associatedMatrix dV dU f).mulVecLin.comp eV.toLinearMap :=
    LinearMap.ext hcomm
  rw [← Matrix.finrank_range_mulVecLin]
  have hrange : LinearMap.range ((associatedMatrix dV dU f).mulVecLin) =
      (LinearMap.range (f.app t).hom).map eU.toLinearMap := by
    rw [← LinearMap.range_comp, hlin, LinearMap.range_comp_of_range_eq_top]
    exact LinearMap.range_eq_top.mpr eV.surjective
  rw [hrange]
  exact (eU.submoduleMap (LinearMap.range (f.app t).hom)).finrank_eq.symm

/-- If `(f.app t).hom` is injective and all intervals in `dV` and `dU` contain `t`, then
`associatedMatrix dV dU f` has full column rank `dV.barcode.card`. -/
theorem rank_associatedMatrix_eq_card_of_injective_at {V U : ℝ ⥤ ModuleCat K}
    (dV : IntervalDecomp V) (dU : IntervalDecomp U) (f : V ⟶ U) (t : ℝ)
    (htV : ∀ I ∈ dV.barcode, t ∈ I.toSet) (htU : ∀ J ∈ dU.barcode, t ∈ J.toSet)
    (hinj : Function.Injective (f.app t).hom) :
    (associatedMatrix dV dU f).rank = dV.barcode.card := by
  classical
  rw [rank_associatedMatrix_eq_finrank_range_at dV dU f t htV htU]
  have hfinV : Module.finrank K (V.obj t) = dV.barcode.card := by
    let eV : V.obj t ≃ₗ[K] (Fin dV.barcode.card → K) :=
      (dV.equiv t).trans
        ((LinearEquiv.piCongrLeft' K (fun I : dV.barcode ↦ (intervalModule K I.val.toSet).obj t)
          dV.orderIsoFin.symm.toEquiv).trans
          (LinearEquiv.piCongrRight fun c : Fin dV.barcode.card ↦
            intervalModuleObjLinearEquiv K (htV (dV.orderIsoFin c).val
                (dV.orderIsoFin c).property)))
    rw [eV.finrank_eq, Module.finrank_fin_fun]
  rw [LinearMap.finrank_range_of_inj hinj, hfinV]

/-! ### Submatrix $F_I$, Gaussian reduction $\widetilde{F}_I$, and block function $\mathcal{M}_f$ -/

/-- Submatrix `F_I` of `associatedMatrix dV dU f` retaining the columns indexed by the lower corner
`PersistenceInterval.lowerCorner dV.barcode I` in barcode order. -/
noncomputable def submatrixAt {V U : ℝ ⥤ ModuleCat K} (dV : IntervalDecomp V)
    (dU : IntervalDecomp U) (f : V ⟶ U) (I : PersistenceInterval) :
    Matrix (Fin dU.barcode.card) (Fin (PersistenceInterval.lowerCorner dV.barcode I).card) K :=
  let ordA := (PersistenceInterval.lowerCorner dV.barcode I).orderIsoOfFin rfl
  Matrix.of fun r c ↦
    matrixEntry dV dU f (dU.orderIsoFin r)
      ⟨(ordA c).val, (PersistenceInterval.mem_lowerCorner_iff.mp (ordA c).property).1⟩

/-- Entry evaluation of `IntervalDecomp.submatrixAt`. -/
@[simp]
lemma submatrixAt_apply {V U : ℝ ⥤ ModuleCat K} (dV : IntervalDecomp V)
    (dU : IntervalDecomp U) (f : V ⟶ U) (I : PersistenceInterval)
    (r : Fin dU.barcode.card) (c : Fin (PersistenceInterval.lowerCorner dV.barcode I).card) :
    submatrixAt dV dU f I r c =
      matrixEntry dV dU f (dU.orderIsoFin r)
        ⟨(((PersistenceInterval.lowerCorner dV.barcode I).orderIsoOfFin rfl) c).val,
          (PersistenceInterval.mem_lowerCorner_iff.mp
            (((PersistenceInterval.lowerCorner dV.barcode I).orderIsoOfFin rfl) c).property).1⟩ :=
  rfl

/-- Last column index of `submatrixAt dV dU f I` when `I ∈ dV.barcode`. -/
noncomputable def lastColOfMem {V : ℝ ⥤ ModuleCat K} (dV : IntervalDecomp V)
    {I : PersistenceInterval} (hI : I ∈ dV.barcode) :
    Fin (PersistenceInterval.lowerCorner dV.barcode I).card :=
  ⟨(PersistenceInterval.lowerCorner dV.barcode I).card - 1,
    Nat.sub_lt (Finset.card_pos.mpr ⟨I, PersistenceInterval.mem_lowerCorner_self hI⟩) Nat.one_pos⟩

/-- Underlying natural-number value of `IntervalDecomp.lastColOfMem`. -/
@[simp]
lemma val_lastColOfMem {V : ℝ ⥤ ModuleCat K} (dV : IntervalDecomp V)
    {I : PersistenceInterval} (hI : I ∈ dV.barcode) :
    (lastColOfMem dV hI).val = (PersistenceInterval.lowerCorner dV.barcode I).card - 1 := rfl

/-- In `lowerCorner dV.barcode I`, the last index `lastColOfMem dV hI` maps to `I`. -/
lemma orderIsoOfFin_lastColOfMem {V : ℝ ⥤ ModuleCat K} (dV : IntervalDecomp V)
    {I : PersistenceInterval} (hI : I ∈ dV.barcode) :
    (((PersistenceInterval.lowerCorner dV.barcode I).orderIsoOfFin rfl)
      (lastColOfMem dV hI)).val = I := by
  set S := PersistenceInterval.lowerCorner dV.barcode I
  set iso := S.orderIsoOfFin rfl
  have hIS : I ∈ S := PersistenceInterval.mem_lowerCorner_self hI
  set jI := iso.symm ⟨I, hIS⟩
  have hle : jI ≤ lastColOfMem dV hI := by
    change jI.val ≤ S.card - 1
    omega
  have h1 : I ≤ (iso (lastColOfMem dV hI)).val := by
    have h : (⟨I, hIS⟩ : S) ≤ iso (lastColOfMem dV hI) := by
      simpa [jI] using iso.monotone hle
    exact h
  have h2 : (iso (lastColOfMem dV hI)).val ≤ I :=
    PersistenceInterval.le_of_mem_lowerCorner (iso (lastColOfMem dV hI)).property
  exact le_antisymm h2 h1

/-- Induced block function $\mathcal{M}_f : \mathbf{B}(V) \times \mathbf{B}(U) \to \mathbb{N}$
computed from the Gaussian column reduction $\widetilde{F}_I$ of $F_I$. -/
noncomputable def blockFunction {V U : ℝ ⥤ ModuleCat K} (dV : IntervalDecomp V)
    (dU : IntervalDecomp U) (f : V ⟶ U) (I J : PersistenceInterval) : ℕ := by
  classical
  exact if hI : I ∈ dV.barcode then
    if hJ : J ∈ dU.barcode then
      if (submatrixAt dV dU f I).columnReduce.columnPivot (lastColOfMem dV hI) =
          some (dU.orderIsoFin.symm ⟨J, hJ⟩) then 1 else 0
    else 0
  else 0

/-- Definitional unfolding of `IntervalDecomp.blockFunction`. -/
lemma blockFunction_def {V U : ℝ ⥤ ModuleCat K} (dV : IntervalDecomp V)
    (dU : IntervalDecomp U) (f : V ⟶ U) (I J : PersistenceInterval) :
    blockFunction dV dU f I J =
      have := Classical.propDecidable (I ∈ dV.barcode)
      have := Classical.propDecidable (J ∈ dU.barcode)
      if hI : I ∈ dV.barcode then
        if hJ : J ∈ dU.barcode then
          if (submatrixAt dV dU f I).columnReduce.columnPivot (lastColOfMem dV hI) =
              some (dU.orderIsoFin.symm ⟨J, hJ⟩) then 1 else 0
        else 0
      else 0 := by
  unfold blockFunction
  split_ifs <;> rfl

/-- `blockFunction dV dU f I J = 0` when `I ∉ dV.barcode`. -/
lemma blockFunction_eq_zero_of_notMem_left {V U : ℝ ⥤ ModuleCat K} (dV : IntervalDecomp V)
    (dU : IntervalDecomp U) (f : V ⟶ U) {I : PersistenceInterval} (hI : I ∉ dV.barcode)
    (J : PersistenceInterval) :
    blockFunction dV dU f I J = 0 := by
  simp [blockFunction, hI]

/-- Functional (assignment) form of `blockFunction`. -/
noncomputable def blockMap {V U : ℝ ⥤ ModuleCat K} (dV : IntervalDecomp V)
    (dU : IntervalDecomp U) (f : V ⟶ U) (I : PersistenceInterval) : Option PersistenceInterval := by
  classical
  exact if hI : I ∈ dV.barcode then
    ((submatrixAt dV dU f I).columnReduce.columnPivot (lastColOfMem dV hI)).map
      fun r ↦ (dU.orderIsoFin r).val
  else none

/-- Definitional unfolding of `IntervalDecomp.blockMap`. -/
lemma blockMap_def {V U : ℝ ⥤ ModuleCat K} (dV : IntervalDecomp V)
    (dU : IntervalDecomp U) (f : V ⟶ U) (I : PersistenceInterval) :
    blockMap dV dU f I =
      have := Classical.propDecidable (I ∈ dV.barcode)
      if hI : I ∈ dV.barcode then
        ((submatrixAt dV dU f I).columnReduce.columnPivot (lastColOfMem dV hI)).map
          fun r ↦ (dU.orderIsoFin r).val
      else none := by
  unfold blockMap
  split_ifs <;> rfl

/-- `blockFunction dV dU f I J = 1` iff `blockMap dV dU f I = some J`. -/
lemma blockFunction_eq_one_iff {V U : ℝ ⥤ ModuleCat K} (dV : IntervalDecomp V)
    (dU : IntervalDecomp U) (f : V ⟶ U) {I J : PersistenceInterval} :
    blockFunction dV dU f I J = 1 ↔ blockMap dV dU f I = some J := by
  classical
  unfold blockFunction blockMap
  split_ifs with hI hJ hpiv
  · simp only [hpiv, Option.map_some, OrderIso.apply_symm_apply]
  · simp only [false_iff]
    intro hmap
    cases hp : (submatrixAt dV dU f I).columnReduce.columnPivot (lastColOfMem dV hI) with
    | none => rw [hp] at hmap; cases hmap
    | some r =>
      rw [hp, Option.map_some, Option.some.injEq] at hmap
      have hr : r = dU.orderIsoFin.symm ⟨J, hJ⟩ := by
        apply dU.orderIsoFin.injective
        exact Subtype.ext (by simpa using hmap)
      exact hpiv (hr ▸ hp)
  · simp only [false_iff]
    intro hmap
    cases hp : (submatrixAt dV dU f I).columnReduce.columnPivot (lastColOfMem dV hI) with
    | none => rw [hp] at hmap; cases hmap
    | some r =>
      rw [hp, Option.map_some, Option.some.injEq] at hmap
      exact hJ (hmap ▸ (dU.orderIsoFin r).property)
  · simp

/-- `blockFunction` takes values in `{0, 1}`. -/
lemma blockFunction_eq_zero_or_one {V U : ℝ ⥤ ModuleCat K} (dV : IntervalDecomp V)
    (dU : IntervalDecomp U) (f : V ⟶ U) (I J : PersistenceInterval) :
    blockFunction dV dU f I J = 0 ∨ blockFunction dV dU f I J = 1 := by
  classical
  unfold blockFunction
  split_ifs <;> simp

/-- `blockFunction dV dU f I J ≠ 0` iff `blockMap dV dU f I = some J`. -/
lemma blockFunction_ne_zero_iff {V U : ℝ ⥤ ModuleCat K} (dV : IntervalDecomp V)
    (dU : IntervalDecomp U) (f : V ⟶ U) {I J : PersistenceInterval} :
    blockFunction dV dU f I J ≠ 0 ↔ blockMap dV dU f I = some J := by
  rcases blockFunction_eq_zero_or_one dV dU f I J with h0 | h1
  · rw [h0]
    simp only [ne_eq, not_true_eq_false, false_iff]
    intro hmap
    have := (blockFunction_eq_one_iff dV dU f).mpr hmap
    omega
  · rw [h1]
    simp only [ne_eq, one_ne_zero, not_false_eq_true, true_iff]
    exact (blockFunction_eq_one_iff dV dU f).mp h1

/-- If `blockMap dV dU f I = some J`, then `I ∈ dV.barcode` and `J ∈ dU.barcode`. -/
lemma mem_of_blockMap_eq_some {V U : ℝ ⥤ ModuleCat K} (dV : IntervalDecomp V)
    (dU : IntervalDecomp U) (f : V ⟶ U) {I J : PersistenceInterval}
    (h : blockMap dV dU f I = some J) :
    I ∈ dV.barcode ∧ J ∈ dU.barcode := by
  classical
  unfold blockMap at h
  split_ifs at h with hI
  · cases hp : (submatrixAt dV dU f I).columnReduce.columnPivot (lastColOfMem dV hI) with
    | none => rw [hp] at h; cases h
    | some r =>
      rw [hp, Option.map_some, Option.some.injEq] at h
      exact ⟨hI, h ▸ (dU.orderIsoFin r).property⟩

/-- Block function row-sum bound: $\sum_{J \in \mathbf{B}(U)} \mathcal{M}_f(I, J) \le 1$. -/
theorem sum_blockFunction_le_one {V U : ℝ ⥤ ModuleCat K} (dV : IntervalDecomp V)
    (dU : IntervalDecomp U) (f : V ⟶ U) (I : PersistenceInterval) :
    ∑ J ∈ dU.barcode, blockFunction dV dU f I J ≤ 1 := by
  classical
  cases hm : blockMap dV dU f I with
  | none =>
    have hzero : ∀ J ∈ dU.barcode, blockFunction dV dU f I J = 0 := by
      intro J _
      by_contra hne
      have hne' : blockFunction dV dU f I J ≠ 0 := hne
      rw [blockFunction_ne_zero_iff, hm] at hne'
      cases hne'
    rw [Finset.sum_eq_zero hzero]
    exact Nat.zero_le 1
  | some J₀ =>
    have hJ₀ : J₀ ∈ dU.barcode := (mem_of_blockMap_eq_some dV dU f hm).2
    rw [Finset.sum_eq_single J₀]
    · rw [(blockFunction_eq_one_iff dV dU f).mpr hm]
    · intro J _ hne
      by_contra hnz
      have hnz' : blockFunction dV dU f I J ≠ 0 := hnz
      rw [blockFunction_ne_zero_iff, hm, Option.some.injEq] at hnz'
      exact hne hnz'.symm
    · intro h; exact (h hJ₀).elim

/-- At most one $J \in \mathbf{B}(U)$ satisfies $\mathcal{M}_f(I, J) = 1$ for any given $I$. -/
theorem blockFunction_unique_right {V U : ℝ ⥤ ModuleCat K} (dV : IntervalDecomp V)
    (dU : IntervalDecomp U) (f : V ⟶ U) {I J₁ J₂ : PersistenceInterval}
    (h₁ : blockFunction dV dU f I J₁ = 1) (h₂ : blockFunction dV dU f I J₂ = 1) :
    J₁ = J₂ := by
  rw [blockFunction_eq_one_iff] at h₁ h₂
  rw [h₁] at h₂
  exact Option.some.inj h₂

/-- Invariance of `blockFunction` under isomorphism of persistence morphisms
(`f ≫ eU.hom = eV.hom ≫ f'`) with transported interval decompositions. -/
theorem blockFunction_mapIso {V V' U U' : ℝ ⥤ ModuleCat K} (dV : IntervalDecomp V)
    (dU : IntervalDecomp U) (eV : V ≅ V') (eU : U ≅ U') (f : V ⟶ U) (f' : V' ⟶ U')
    (hcomm : f ≫ eU.hom = eV.hom ≫ f') (I J : PersistenceInterval) :
    blockFunction (dV.mapIso eV) (dU.mapIso eU) f' I J = blockFunction dV dU f I J := by
  have hsub : submatrixAt (dV.mapIso eV) (dU.mapIso eU) f' I = submatrixAt dV dU f I := by
    ext r c
    exact matrixEntry_mapIso dV dU eV eU f f' hcomm _ _
  unfold blockFunction
  change (if hI : I ∈ dV.barcode then
    if hJ : J ∈ dU.barcode then
      if ((submatrixAt (dV.mapIso eV) (dU.mapIso eU) f' I).columnReduce.columnPivot
          (lastColOfMem (dV.mapIso eV) hI)) =
          some ((dU.mapIso eU).orderIsoFin.symm ⟨J, hJ⟩) then 1 else 0
    else 0
  else 0) = _
  rw [hsub]
  rfl

/-- Target support of the block function:
$\{J \in \mathbf{B}(U) \mid \exists I \in \mathbf{B}(V),\, \mathcal{M}_f(I, J) \neq 0\}$. -/
noncomputable def blockTargetSupport {V U : ℝ ⥤ ModuleCat K} (dV : IntervalDecomp V)
    (dU : IntervalDecomp U) (f : V ⟶ U) : Finset PersistenceInterval := by
  classical
  exact dU.barcode.filter fun J ↦ ∃ I ∈ dV.barcode, blockFunction dV dU f I J ≠ 0

/-- Membership in `blockTargetSupport`. -/
@[simp, grind =]
lemma mem_blockTargetSupport_iff {V U : ℝ ⥤ ModuleCat K} (dV : IntervalDecomp V)
    (dU : IntervalDecomp U) (f : V ⟶ U) {J : PersistenceInterval} :
    J ∈ blockTargetSupport dV dU f ↔
      J ∈ dU.barcode ∧ ∃ I ∈ dV.barcode, blockFunction dV dU f I J ≠ 0 := by
  classical
  simp [blockTargetSupport]

/-- Invariance of `blockTargetSupport` under isomorphism of persistence morphisms. -/
theorem blockTargetSupport_mapIso {V V' U U' : ℝ ⥤ ModuleCat K} (dV : IntervalDecomp V)
    (dU : IntervalDecomp U) (eV : V ≅ V') (eU : U ≅ U') (f : V ⟶ U) (f' : V' ⟶ U')
    (hcomm : f ≫ eU.hom = eV.hom ≫ f') :
    blockTargetSupport (dV.mapIso eV) (dU.mapIso eU) f' = blockTargetSupport dV dU f := by
  ext J
  simp only [mem_blockTargetSupport_iff, blockFunction_mapIso dV dU eV eU f f' hcomm]
  rfl

/-- When all intervals in `dV.barcode` share a common birth parameter `a₀`, for every
`c : Fin dV.barcode.card` the local pivot of `submatrixAt dV dU f (dV.intervalAt c)` equals the
global pivot of column `c` in `(associatedMatrix dV dU f).columnReduce`. -/
theorem blockMap_eq_global_pivot_of_birth_const {V U : ℝ ⥤ ModuleCat K} (dV : IntervalDecomp V)
    (dU : IntervalDecomp U) (f : V ⟶ U) {a₀ : ℝ}
    (hV : ∀ L ∈ dV.barcode, L.birth = a₀) (c : Fin dV.barcode.card) :
    blockMap dV dU f (dV.intervalAt c) =
      ((associatedMatrix dV dU f).columnReduce.columnPivot c).map
        fun r ↦ (dU.orderIsoFin r).val := by
  classical
  set I := dV.intervalAt c
  have hI : I ∈ dV.barcode := dV.intervalAt_mem c
  have hI_birth : I.birth = a₀ := hV I hI
  have hlc : PersistenceInterval.lowerCorner dV.barcode I = dV.barcode.filter (fun L ↦ L ≤ I) :=
    PersistenceInterval.lowerCorner_eq_filter_le_of_birth_const hV hI_birth
  have hcard : (PersistenceInterval.lowerCorner dV.barcode I).card = c.val + 1 := by
    rw [hlc]
    have hbij : dV.barcode.filter (fun L ↦ L ≤ I) =
        (Finset.univ.filter fun j : Fin dV.barcode.card ↦ j ≤ c).image dV.intervalAt := by
      ext L
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hLB, hLI⟩
        refine ⟨dV.orderIsoFin.symm ⟨L, hLB⟩, ?_, by simp [intervalAt]⟩
        have hle_sub : (⟨L, hLB⟩ : dV.barcode) ≤ dV.orderIsoFin c := hLI
        exact dV.orderIsoFin.le_iff_le.mp (by simpa using hle_sub)
      · rintro ⟨j, hjc, rfl⟩
        exact ⟨dV.intervalAt_mem j, dV.orderIsoFin.monotone hjc⟩
    rw [hbij, Finset.card_image_of_injective _ dV.intervalAt_injective]
    have hfin : (Finset.univ.filter fun j : Fin dV.barcode.card ↦ j ≤ c) =
        Finset.Iic c := by ext j; simp
    rw [hfin, Fin.card_Iic]
  have hle_card : (PersistenceInterval.lowerCorner dV.barcode I).card ≤ dV.barcode.card := by
    have := c.isLt; omega
  let F := associatedMatrix dV dU f
  let R := F.columnReduce
  have hR : R.IsColumnReductionOf F := Matrix.isColumnReductionOf_columnReduce F
  have hpref := Matrix.isColumnReductionOf_prefix hR hle_card
  have hsub_eq : submatrixAt dV dU f I = F.submatrix id (Fin.castLE hle_card) := by
    ext r j
    simp only [submatrixAt, F, Matrix.of_apply, Matrix.submatrix_apply, id_eq,
      associatedMatrix_apply]
    congr 1
    apply Subtype.ext
    let S := PersistenceInterval.lowerCorner dV.barcode I
    have hScard : S.card = c.val + 1 := hcard
    let f₁ : Fin S.card → PersistenceInterval := fun k ↦ (S.orderIsoOfFin rfl k).val
    let f₂ : Fin S.card → PersistenceInterval :=
        fun k ↦ (dV.orderIsoFin (Fin.castLE hle_card k)).val
    have hf₁_mono : StrictMono f₁ := fun _ _ h ↦ (S.orderIsoOfFin rfl).strictMono h
    have hf₂_mono : StrictMono f₂ := fun _ _ h ↦ dV.orderIsoFin.strictMono h
    have hrange : Set.range f₁ = Set.range f₂ := by
      ext L
      simp only [Set.mem_range, f₁, f₂]
      constructor
      · rintro ⟨k, rfl⟩
        have hkS : (S.orderIsoOfFin rfl k).val ∈ S := (S.orderIsoOfFin rfl k).property
        have hLB : (S.orderIsoOfFin rfl k).val ∈ dV.barcode :=
          (PersistenceInterval.mem_lowerCorner_iff.mp hkS).1
        have hLI : (S.orderIsoOfFin rfl k).val ≤ I := PersistenceInterval.le_of_mem_lowerCorner hkS
        let idx := dV.orderIsoFin.symm ⟨(S.orderIsoOfFin rfl k).val, hLB⟩
        have hidx_le : idx ≤ c := by
          have hsub : (⟨(S.orderIsoOfFin rfl k).val, hLB⟩ : dV.barcode) ≤ dV.orderIsoFin c := hLI
          exact dV.orderIsoFin.le_iff_le.mp (by simpa [idx] using hsub)
        have hidx_lt : idx.val < S.card := by
          have : idx.val ≤ c.val := hidx_le
          omega
        refine ⟨⟨idx.val, hidx_lt⟩, ?_⟩
        change (dV.orderIsoFin idx).val = _
        simp [idx]
      · rintro ⟨k, rfl⟩
        have hk_lt : k.val < c.val + 1 := hScard ▸ k.isLt
        have hkc : Fin.castLE hle_card k ≤ c := by
          change k.val ≤ c.val; omega
        have hmemS : (dV.orderIsoFin (Fin.castLE hle_card k)).val ∈ S :=
          (Finset.ext_iff.mp hlc _).mpr
            (Finset.mem_filter.mpr ⟨(dV.orderIsoFin _).property, dV.orderIsoFin.monotone hkc⟩)
        refine ⟨(S.orderIsoOfFin rfl).symm ⟨_, hmemS⟩, ?_⟩
        simp
    have hfun : ∀ k : Fin S.card, f₁ k = f₂ k := by
      intro k
      suffices ∀ m : ℕ, ∀ (hm : m < S.card), f₁ ⟨m, hm⟩ = f₂ ⟨m, hm⟩ from this k.val k.isLt
      intro m
      induction m using Nat.strong_induction_on with
      | ind m ih =>
        intro hm
        have h1_in : f₁ ⟨m, hm⟩ ∈ Set.range f₂ := hrange ▸ ⟨⟨m, hm⟩, rfl⟩
        have h2_in : f₂ ⟨m, hm⟩ ∈ Set.range f₁ := hrange.symm ▸ ⟨⟨m, hm⟩, rfl⟩
        rcases h1_in with ⟨k₂, hk₂⟩
        rcases h2_in with ⟨k₁, hk₁⟩
        have hm_le_k₂ : m ≤ k₂.val := by
          by_contra hlt
          have hlt' : k₂.val < m := Nat.lt_of_not_ge hlt
          have heq := ih k₂.val hlt' k₂.isLt
          have : f₁ k₂ = f₁ ⟨m, hm⟩ := heq.trans hk₂
          exact ne_of_lt hlt' (congrArg Fin.val (hf₁_mono.injective this))
        have hm_le_k₁ : m ≤ k₁.val := by
          by_contra hlt
          have hlt' : k₁.val < m := Nat.lt_of_not_ge hlt
          have heq := ih k₁.val hlt' k₁.isLt
          have : f₂ k₁ = f₂ ⟨m, hm⟩ := heq.symm.trans hk₁
          exact ne_of_lt hlt' (congrArg Fin.val (hf₂_mono.injective this))
        have hle1 : f₂ ⟨m, hm⟩ ≤ f₁ ⟨m, hm⟩ := hk₂ ▸ hf₂_mono.monotone hm_le_k₂
        have hle2 : f₁ ⟨m, hm⟩ ≤ f₂ ⟨m, hm⟩ := hk₁ ▸ hf₁_mono.monotone hm_le_k₁
        exact le_antisymm hle2 hle1
    exact hfun j
  unfold blockMap
  rw [dite_eq_left hI]
  have hlast_eq : Fin.castLE hle_card (lastColOfMem dV hI) = c := by
    apply Fin.ext
    simp only [Fin.val_castLE, lastColOfMem]
    omega
  rw [hsub_eq]
  have hpiv_eq := Matrix.columnPivot_eq_columnReduce hpref (lastColOfMem dV hI)
  rw [← hpiv_eq]
  change ((R.submatrix id (Fin.castLE hle_card)).columnPivot (lastColOfMem dV hI)).map _ = _
  have hcol_eq : (R.submatrix id (Fin.castLE hle_card)).columnPivot
      (lastColOfMem dV hI) = R.columnPivot c := by
    rw [Matrix.columnPivot_def, Matrix.columnPivot_def, ← hlast_eq]
    rfl
  rw [hcol_eq]

/-- Injectivity and totality (embedding) of the induced block function when all intervals in
`dV.barcode` share a common birth parameter `a₀` and the associated matrix has full column rank. -/
theorem blockMap_isSome_and_injective_of_birth_const_of_full_rank {V U : ℝ ⥤ ModuleCat K}
    (dV : IntervalDecomp V) (dU : IntervalDecomp U) (f : V ⟶ U) {a₀ : ℝ}
    (hV : ∀ L ∈ dV.barcode, L.birth = a₀)
    (hrank : (associatedMatrix dV dU f).rank = dV.barcode.card) :
    (∀ I ∈ dV.barcode, ∃ J ∈ dU.barcode, blockFunction dV dU f I J = 1) ∧
    (∀ I₁ ∈ dV.barcode, ∀ I₂ ∈ dV.barcode, ∀ J,
      blockFunction dV dU f I₁ J = 1 → blockFunction dV dU f I₂ J = 1 → I₁ = I₂) := by
  have hall_piv := (Matrix.rank_eq_cols_iff_forall_pivot_isSome (associatedMatrix dV dU f)).mp hrank
  have hred := Matrix.isColumnReduced_columnReduce (associatedMatrix dV dU f)
  constructor
  · intro I hI
    set c := dV.orderIsoFin.symm ⟨I, hI⟩
    have hc_eq : dV.intervalAt c = I := by simp [intervalAt, c]
    have hbm := blockMap_eq_global_pivot_of_birth_const dV dU f hV c
    rw [hc_eq] at hbm
    have hisSome := hall_piv c
    cases hp : (associatedMatrix dV dU f).columnReduce.columnPivot c with
    | none => rw [hp] at hisSome; simp at hisSome
    | some r =>
      rw [hp, Option.map_some] at hbm
      refine ⟨(dU.orderIsoFin r).val, (dU.orderIsoFin r).property, ?_⟩
      exact (blockFunction_eq_one_iff dV dU f).mpr hbm
  · intro I₁ hI₁ I₂ hI₂ J h₁ h₂
    rw [blockFunction_eq_one_iff] at h₁ h₂
    set c₁ := dV.orderIsoFin.symm ⟨I₁, hI₁⟩
    set c₂ := dV.orderIsoFin.symm ⟨I₂, hI₂⟩
    have hbm₁ := blockMap_eq_global_pivot_of_birth_const dV dU f hV c₁
    have hbm₂ := blockMap_eq_global_pivot_of_birth_const dV dU f hV c₂
    have heq₁ : dV.intervalAt c₁ = I₁ := by simp [intervalAt, c₁]
    have heq₂ : dV.intervalAt c₂ = I₂ := by simp [intervalAt, c₂]
    rw [heq₁, h₁] at hbm₁
    rw [heq₂, h₂] at hbm₂
    cases hp₁ : (associatedMatrix dV dU f).columnReduce.columnPivot c₁ with
    | none => rw [hp₁] at hbm₁; cases hbm₁
    | some r₁ =>
      cases hp₂ : (associatedMatrix dV dU f).columnReduce.columnPivot c₂ with
      | none => rw [hp₂] at hbm₂; cases hbm₂
      | some r₂ =>
        rw [hp₁, Option.map_some, Option.some.injEq] at hbm₁
        rw [hp₂, Option.map_some, Option.some.injEq] at hbm₂
        have hr : r₁ = r₂ := dU.orderIsoFin.injective (Subtype.ext (hbm₁.symm.trans hbm₂))
        have hc : c₁ = c₂ := hred c₁ c₂ r₁ hp₁ (hr ▸ hp₂)
        exact heq₁.symm.trans ((congrArg dV.intervalAt hc).trans heq₂)

/-- When all intervals in `dV.barcode` share a common birth parameter and `associatedMatrix` has
full column rank, `(blockTargetSupport dV dU f).card = dV.barcode.card`. -/
theorem card_blockTargetSupport_eq_of_birth_const_of_full_rank {V U : ℝ ⥤ ModuleCat K}
    (dV : IntervalDecomp V) (dU : IntervalDecomp U) (f : V ⟶ U) {a₀ : ℝ}
    (hV : ∀ L ∈ dV.barcode, L.birth = a₀)
    (hrank : (associatedMatrix dV dU f).rank = dV.barcode.card) :
    (blockTargetSupport dV dU f).card = dV.barcode.card := by
  classical
  obtain ⟨htot, hinj⟩ :=
    blockMap_isSome_and_injective_of_birth_const_of_full_rank dV dU f hV hrank
  let g : dV.barcode → PersistenceInterval := fun I ↦ (htot I.val I.property).choose
  have hg_mem : ∀ I : dV.barcode, g I ∈ dU.barcode := fun I ↦ (htot I.val I.property).choose_spec.1
  have hg_bf : ∀ I : dV.barcode, blockFunction dV dU f I.val (g I) = 1 :=
    fun I ↦ (htot I.val I.property).choose_spec.2
  have hg_inj : Function.Injective g := fun I₁ I₂ heq ↦
    Subtype.ext (hinj I₁.val I₁.property I₂.val I₂.property (g I₁) (hg_bf I₁) (heq ▸ hg_bf I₂))
  have himg : blockTargetSupport dV dU f = Finset.univ.image g := by
    ext J
    simp only [mem_blockTargetSupport_iff, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨_, I, hI, hnz⟩
      have h1 : blockFunction dV dU f I J = 1 := by
        rcases blockFunction_eq_zero_or_one dV dU f I J with h0 | h1
        · exact (hnz h0).elim
        · exact h1
      refine ⟨⟨I, hI⟩, ?_⟩
      exact blockFunction_unique_right dV dU f (hg_bf ⟨I, hI⟩) h1
    · rintro ⟨I, rfl⟩
      exact ⟨hg_mem I, I.val, I.property, by rw [hg_bf I]; exact one_ne_zero⟩
  rw [himg, Finset.card_image_of_injective _ hg_inj, Finset.card_univ, Fintype.card_coe]

/-- A partial matching `M` between `dV.barcode` and `dU.barcode` is *obtained from* (induced by)
the block function `blockFunction dV dU f` when every matched pair `(I, J) ∈ M.pairs` satisfies
`blockFunction dV dU f I J = 1`, and every $J \in \mathrm{blockTargetSupport}\,d_V\,d_U\,f$ is
matched to some $I \in \mathbf{B}(V)$. -/
def IsInducedPartialMatching {V U : ℝ ⥤ ModuleCat K} (dV : IntervalDecomp V)
    (dU : IntervalDecomp U) (f : V ⟶ U) (M : PartialMatching dV.barcode dU.barcode) : Prop :=
  (∀ p ∈ M.pairs, blockFunction dV dU f p.1 p.2 = 1) ∧
  (∀ J ∈ blockTargetSupport dV dU f, ∃ I, (I, J) ∈ M.pairs)

/-- Every induced block function admits an induced partial matching. -/
theorem exists_isInducedPartialMatching {V U : ℝ ⥤ ModuleCat K} (dV : IntervalDecomp V)
    (dU : IntervalDecomp U) (f : V ⟶ U) :
    ∃ M : PartialMatching dV.barcode dU.barcode, IsInducedPartialMatching dV dU f M := by
  classical
  let src : ∀ J : blockTargetSupport dV dU f, PersistenceInterval :=
    fun J ↦ ((mem_blockTargetSupport_iff dV dU f).mp J.property).2.choose
  have hsrc_mem : ∀ J : blockTargetSupport dV dU f, src J ∈ dV.barcode :=
    fun J ↦ ((mem_blockTargetSupport_iff dV dU f).mp J.property).2.choose_spec.1
  have hsrc_bf : ∀ J : blockTargetSupport dV dU f, blockFunction dV dU f (src J) J.val = 1 := by
    intro J
    have hnz := ((mem_blockTargetSupport_iff dV dU f).mp J.property).2.choose_spec.2
    rcases blockFunction_eq_zero_or_one dV dU f (src J) J.val with h0 | h1
    · exact (hnz h0).elim
    · exact h1
  let pairs := Finset.univ.image fun J : blockTargetSupport dV dU f ↦ (src J, J.val)
  refine ⟨⟨pairs, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro p hp
    rcases Finset.mem_image.mp hp with ⟨J, _, rfl⟩
    exact ⟨hsrc_mem J, ((mem_blockTargetSupport_iff dV dU f).mp J.property).1⟩
  · intro p₁ hp₁ p₂ hp₂ h1
    rcases Finset.mem_image.mp hp₁ with ⟨J₁, _, rfl⟩
    rcases Finset.mem_image.mp hp₂ with ⟨J₂, _, rfl⟩
    have hs : src J₁ = src J₂ := h1
    exact blockFunction_unique_right dV dU f (hsrc_bf J₁) (hs ▸ hsrc_bf J₂)
  · intro p₁ hp₁ p₂ hp₂ h2
    rcases Finset.mem_image.mp hp₁ with ⟨J₁, _, rfl⟩
    rcases Finset.mem_image.mp hp₂ with ⟨J₂, _, rfl⟩
    have hJ : J₁ = J₂ := Subtype.ext h2
    rw [hJ]
  · intro p hp
    rcases Finset.mem_image.mp hp with ⟨J, _, rfl⟩
    exact hsrc_bf J
  · intro J hJ
    refine ⟨src ⟨J, hJ⟩, Finset.mem_image.mpr ⟨⟨J, hJ⟩, Finset.mem_univ _, rfl⟩⟩

/-- Any partial matching obtained from the block function `blockFunction dV dU f` has cardinality
equal to `(blockTargetSupport dV dU f).card`. -/
theorem card_pairs_eq_card_blockTargetSupport {V U : ℝ ⥤ ModuleCat K} (dV : IntervalDecomp V)
    (dU : IntervalDecomp U) (f : V ⟶ U) {M : PartialMatching dV.barcode dU.barcode}
    (hM : IsInducedPartialMatching dV dU f M) :
    M.pairs.card = (blockTargetSupport dV dU f).card := by
  classical
  have himg : M.pairs.image Prod.snd = blockTargetSupport dV dU f := by
    ext J
    simp only [Finset.mem_image, mem_blockTargetSupport_iff]
    constructor
    · rintro ⟨⟨I, J'⟩, hp, rfl⟩
      have hsub := M.subset_prod (I, J') hp
      have hbf := hM.1 (I, J') hp
      exact ⟨hsub.2, I, hsub.1, by rw [hbf]; exact one_ne_zero⟩
    · rintro ⟨hJ, hI⟩
      obtain ⟨I, hp⟩ := hM.2 J ((mem_blockTargetSupport_iff dV dU f).mpr ⟨hJ, hI⟩)
      exact ⟨(I, J), hp, rfl⟩
  rw [← himg, Finset.card_image_of_injOn]
  intro p₁ hp₁ p₂ hp₂ h2
  exact Prod.ext (M.unique_left p₁ hp₁ p₂ hp₂ h2) h2

end IntervalDecomp

end IntervalDecomp

end AlgebraicTopology
