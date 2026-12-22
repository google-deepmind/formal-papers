module

public import PaperLib.Combinatorics.Additive.SumOfDilates.ExpansionFactor
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Data.EReal.Basic
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.Order.LiminfLimsup
public import Mathlib.RingTheory.Algebraic.Defs
public import Mathlib.RingTheory.Localization.Integral
public import Mathlib.RingTheory.Polynomial.Content
public import TauCeti.Data.EReal.Operations

import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Combinatorics.Additive.CauchyDavenport
import Mathlib.Data.Fintype.EquivFin
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Sum-of-Dilates Expansion Conjectures and Unconditional Base Cases

This module formalizes the canonical sum-of-dilates expansion ratios, asymptotic `liminf`
functionals along finite subsets of growing cardinality, the open operator and algebraic-scalar
sum-of-dilates conjectures, and unconditional base cases proved under standard Lean axioms.

## Main declarations

- `Finset.sumDilate`, `Finset.sumDilateRatio`, `Finset.atTopCardFilter`,
  `Finset.atTopCardFilter_neBot`: finite sum-of-dilates sets `A + f(A)`, expansion ratios
  `|A + f(A)| / |A|`, and the cardinality filter on `Finset E`.
- `LinearMap.asympDilateRatio`: asymptotic lower expansion limit
  `liminf_{|A| → ∞} |A + f(A)| / |A|` in `EReal`, with `(ε, N)` and `⊤` characterizations
  (`LinearMap.asympDilateRatio_eq_coe_iff`, `LinearMap.asympDilateRatio_eq_top_iff`).
- `LinearMap.SumDilateOperatorConjecture`: the open operator sum-of-dilates conjecture asserting
  `asympDilateRatio T = T.circDilateExpansion.toEReal` for real linear endomorphisms
  `T : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)` (`1 ≤ d`).
- `Complex.intMinpoly`, `Complex.intMinpolyFactor`, `Complex.SumDilateAlgebraicConjecture`:
  canonical primitive integer minimal polynomial factor of an algebraic complex number and the
  open sum-of-dilates conjecture for algebraic complex scalars.
- Unconditional base cases under standard Lean axioms:
  `LinearMap.sumDilateOperatorConjecture_of_det_eq_zero`,
  `Complex.sumDilateAlgebraicConjecture_zero`, and `Complex.sumDilateAlgebraicConjecture_one`.

## References

* D. Krachun, F. Petrov, *Tight lower bound on $|A+\lambda A|$ for algebraic integer $\lambda$*,
  arXiv:2311.09399 (2023) (source licensed under CC BY 4.0).
-/

public section

open Filter
open scoped Pointwise Polynomial nonZeroDivisors

/-! ### 1. Finite Sum-of-Dilates Ratios and the Cardinality Filter -/

namespace Finset

section SumDilate

variable {E : Type*} [Add E]

/-- The finite **sum-of-dilates** `A + f(A) = {a + f(b) | a, b ∈ A}` in an additive type `E`.
-/
noncomputable def sumDilate (f : E → E) (A : Finset E) : Finset E :=
  @Finset.image (E × E) E (Classical.decEq E) (fun p ↦ p.1 + f p.2) (A ×ˢ A)

/-- Definitional expansion of `Finset.sumDilate`. -/
theorem sumDilate_def (f : E → E) (A : Finset E) :
    sumDilate f A =
      @Finset.image (E × E) E (Classical.decEq E) (fun p ↦ p.1 + f p.2) (A ×ˢ A) := by
  rfl

/-- Membership characterization for `Finset.sumDilate`. -/
@[simp]
theorem mem_sumDilate (f : E → E) (A : Finset E) (x : E) :
    x ∈ sumDilate f A ↔ ∃ a ∈ A, ∃ b ∈ A, a + f b = x := by
  rw [sumDilate_def]
  simp only [Finset.mem_image, Finset.mem_product, Prod.exists]
  constructor
  · rintro ⟨a, b, ⟨ha, hb⟩, hab⟩
    exact ⟨a, ha, b, hb, hab⟩
  · rintro ⟨a, ha, b, hb, hab⟩
    exact ⟨a, b, ⟨ha, hb⟩, hab⟩

/-- The sum-of-dilates of the empty set is empty. -/
@[simp]
theorem sumDilate_empty (f : E → E) : sumDilate f (∅ : Finset E) = ∅ := by
  ext x
  simp

/-- When `[DecidableEq E]` is available, `Finset.sumDilate f A` coincides with `A + A.image f`.
-/
theorem sumDilate_eq_add_image [DecidableEq E] (f : E → E) (A : Finset E) :
    sumDilate f A = A + A.image f := by
  ext x
  simp only [mem_sumDilate, Finset.mem_add, Finset.mem_image]
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact ⟨a, ha, f b, ⟨b, hb, rfl⟩, rfl⟩
  · rintro ⟨a, ha, _, ⟨b, hb, rfl⟩, rfl⟩
    exact ⟨a, ha, b, hb, rfl⟩

/-- Trivial quadratic upper bound `|A + f(A)| ≤ |A|^2`. -/
theorem card_sumDilate_le (f : E → E) (A : Finset E) :
    (sumDilate f A).card ≤ A.card * A.card := by
  classical
  rw [sumDilate_def]
  exact Finset.card_image_le.trans_eq (Finset.card_product A A)

/-- In a right-cancellative additive type, any nonempty finite set satisfies `|A| ≤ |A + f(A)|`.
-/
theorem card_le_card_sumDilate [IsRightCancelAdd E] (f : E → E) {A : Finset E}
    (hA : A.Nonempty) : A.card ≤ (sumDilate f A).card := by
  classical
  obtain ⟨b, hb⟩ := hA
  have hsub : Finset.image (fun a ↦ a + f b) A ⊆ sumDilate f A := by
    intro x hx
    rw [Finset.mem_image] at hx
    obtain ⟨a, ha, rfl⟩ := hx
    exact (mem_sumDilate f A (a + f b)).mpr ⟨a, ha, b, hb, rfl⟩
  have hinj : Function.Injective (fun a : E ↦ a + f b) := fun x y hxy ↦ add_right_cancel hxy
  rw [← Finset.card_image_of_injective A hinj]
  exact Finset.card_le_card hsub

/-- The **sum-of-dilates expansion ratio** `|A + f(A)| / |A|` of a finite set `A ⊆ E` under
`f : E → E`, taking the real division value `0` when `A = ∅`. -/
noncomputable def sumDilateRatio (f : E → E) (A : Finset E) : ℝ :=
  ((sumDilate f A).card : ℝ) / (A.card : ℝ)

/-- Definitional expansion of `Finset.sumDilateRatio`. -/
theorem sumDilateRatio_def (f : E → E) (A : Finset E) :
    sumDilateRatio f A = ((sumDilate f A).card : ℝ) / (A.card : ℝ) := by
  rfl

/-- The sum-of-dilates ratio is always nonnegative. -/
theorem sumDilateRatio_nonneg (f : E → E) (A : Finset E) : 0 ≤ sumDilateRatio f A := by
  rw [sumDilateRatio_def]
  positivity

/-- The sum-of-dilates ratio on the empty finset is `0`. -/
@[simp]
theorem sumDilateRatio_empty (f : E → E) : sumDilateRatio f (∅ : Finset E) = 0 := by
  simp [sumDilateRatio_def]

/-- Lower bound equivalence for `Finset.sumDilateRatio` on nonempty finite sets. -/
theorem le_sumDilateRatio_iff (f : E → E) {A : Finset E} (hA : A.Nonempty) (c : ℝ) :
    c ≤ sumDilateRatio f A ↔ c * (A.card : ℝ) ≤ ((sumDilate f A).card : ℝ) := by
  have hpos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr hA.card_pos
  rw [sumDilateRatio_def, le_div_iff₀ hpos]

/-- Upper bound equivalence for `Finset.sumDilateRatio` on nonempty finite sets. -/
theorem sumDilateRatio_le_iff (f : E → E) {A : Finset E} (hA : A.Nonempty) (c : ℝ) :
    sumDilateRatio f A ≤ c ↔ ((sumDilate f A).card : ℝ) ≤ c * (A.card : ℝ) := by
  have hpos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr hA.card_pos
  rw [sumDilateRatio_def, div_le_iff₀ hpos]

/-- In a right-cancellative additive type, any nonempty finite set has ratio at least `1`. -/
theorem one_le_sumDilateRatio [IsRightCancelAdd E] (f : E → E) {A : Finset E} (hA : A.Nonempty) :
    1 ≤ sumDilateRatio f A := by
  rw [le_sumDilateRatio_iff f hA, one_mul]
  exact_mod_cast card_le_card_sumDilate f hA

end SumDilate

section CardFilter

/-- The asymptotic filter on `Finset E` along growing cardinality: the comap of
`Filter.atTop` along `Finset.card`. -/
def atTopCardFilter (E : Type*) : Filter (Finset E) :=
  Filter.comap Finset.card Filter.atTop

/-- Definitional expansion of `Finset.atTopCardFilter`. -/
theorem atTopCardFilter_def (E : Type*) :
    atTopCardFilter E = Filter.comap Finset.card Filter.atTop := by
  rfl

/-- Membership characterization for `Finset.atTopCardFilter`. -/
theorem mem_atTopCardFilter_iff {E : Type*} (S : Set (Finset E)) :
    S ∈ atTopCardFilter E ↔ ∃ N : ℕ, ∀ A : Finset E, N ≤ A.card → A ∈ S := by
  rw [atTopCardFilter_def, Filter.mem_comap]
  constructor
  · rintro ⟨t, ht, hsub⟩
    obtain ⟨N, hN⟩ := Filter.mem_atTop_sets.mp ht
    exact ⟨N, fun A hA ↦ hsub (hN A.card hA)⟩
  · rintro ⟨N, hN⟩
    exact ⟨Set.Ici N, Filter.Ici_mem_atTop N, fun A hA ↦ hN A hA⟩

/-- Characterization of `∀ᶠ A in Finset.atTopCardFilter E, P A`. -/
theorem eventually_atTopCardFilter {E : Type*} (P : Finset E → Prop) :
    (∀ᶠ A in atTopCardFilter E, P A) ↔ ∃ N : ℕ, ∀ A : Finset E, N ≤ A.card → P A :=
  mem_atTopCardFilter_iff {A | P A}

/-- Characterization of `∃ᶠ A in Finset.atTopCardFilter E, P A`. -/
theorem frequently_atTopCardFilter {E : Type*} (P : Finset E → Prop) :
    (∃ᶠ A in atTopCardFilter E, P A) ↔ ∀ N : ℕ, ∃ A : Finset E, N ≤ A.card ∧ P A := by
  rw [Filter.Frequently, eventually_atTopCardFilter]
  push Not
  rfl

/-- On any infinite type `E`, `Finset.atTopCardFilter E` is a nontrivial (`NeBot`) filter. -/
instance atTopCardFilter_neBot (E : Type*) [Infinite E] : (atTopCardFilter E).NeBot := by
  rw [atTopCardFilter_def, Filter.comap_neBot_iff]
  intro t ht
  obtain ⟨N, hN⟩ := Filter.mem_atTop_sets.mp ht
  obtain ⟨A, hA⟩ := Infinite.exists_subset_card_eq E N
  exact ⟨A, by rw [hA]; exact hN N le_rfl⟩

end CardFilter

end Finset

/-! ### 2. Asymptotic Lower Expansion Ratio and Operator Conjecture -/

namespace LinearMap

section AsymptoticRatio

variable {E : Type*} [Add E]

/-- The **asymptotic lower sum-of-dilates expansion ratio**
`liminf_{|A| → ∞} |A + f(A)| / |A| ∈ EReal` of a map `f : E → E`. -/
noncomputable def asympDilateRatio (f : E → E) : EReal :=
  Filter.liminf (fun A : Finset E ↦ (Finset.sumDilateRatio f A : EReal))
    (Finset.atTopCardFilter E)

/-- Definitional expansion of `LinearMap.asympDilateRatio`. -/
theorem asympDilateRatio_def (f : E → E) :
    asympDilateRatio f =
      Filter.liminf (fun A : Finset E ↦ (Finset.sumDilateRatio f A : EReal))
        (Finset.atTopCardFilter E) := by
  rfl

/-- `LinearMap.asympDilateRatio f` is always nonnegative. -/
theorem asympDilateRatio_nonneg (f : E → E) : (0 : EReal) ≤ asympDilateRatio f := by
  rw [asympDilateRatio_def]
  exact Filter.le_liminf_of_le (by isBoundedDefault) <|
    Filter.Eventually.of_forall fun A ↦ EReal.coe_nonneg.mpr (Finset.sumDilateRatio_nonneg f A)

/-- In a right-cancellative additive type, `1 ≤ LinearMap.asympDilateRatio f`. -/
theorem one_le_asympDilateRatio [IsRightCancelAdd E] (f : E → E) :
    (1 : EReal) ≤ asympDilateRatio f := by
  rw [asympDilateRatio_def]
  refine Filter.le_liminf_of_le (by isBoundedDefault) ?_
  rw [Finset.eventually_atTopCardFilter]
  refine ⟨1, fun A hA ↦ ?_⟩
  simpa only [EReal.coe_one] using
    EReal.coe_le_coe (Finset.one_le_sumDilateRatio f (Finset.card_pos.mp hA))

/-- Lower bound characterization for `LinearMap.asympDilateRatio`:
`(h : EReal) ≤ asympDilateRatio f` if and only if for every `ε > 0`, `|A + f(A)| ≥ (h - ε)|A|`
for all sufficiently large `|A|`. -/
theorem coe_le_asympDilateRatio_iff (f : E → E) (h : ℝ) :
    (h : EReal) ≤ asympDilateRatio f ↔
      ∀ ε > 0, ∃ N : ℕ, ∀ A : Finset E, N ≤ A.card →
        (h - ε) * (A.card : ℝ) ≤ ((Finset.sumDilate f A).card : ℝ) := by
  constructor
  · intro hle ε hε
    have hlt : ((h - ε : ℝ) : EReal) < asympDilateRatio f :=
      (EReal.coe_lt_coe_iff.mpr (sub_lt_self h hε)).trans_le hle
    have hev := Filter.eventually_lt_of_lt_liminf hlt
    rw [Finset.eventually_atTopCardFilter] at hev
    obtain ⟨N₀, hN₀⟩ := hev
    refine ⟨max N₀ 1, fun A hA ↦ ?_⟩
    have hA_ne : A.Nonempty := Finset.card_pos.mp ((le_max_right N₀ 1).trans hA)
    have hratio := EReal.coe_lt_coe_iff.mp (hN₀ A ((le_max_left N₀ 1).trans hA))
    exact (Finset.le_sumDilateRatio_iff f hA_ne (h - ε)).mp hratio.le
  · intro hbound
    by_contra! hlt
    obtain ⟨r, hlt_r, hr_h⟩ := EReal.lt_iff_exists_real_btwn.mp hlt
    have hr_lt : r < h := EReal.coe_lt_coe_iff.mp hr_h
    obtain ⟨N, hN⟩ := hbound (h - r) (sub_pos.mpr hr_lt)
    have hle_r : (r : EReal) ≤ asympDilateRatio f := by
      rw [asympDilateRatio_def]
      refine Filter.le_liminf_of_le (by isBoundedDefault) ?_
      rw [Finset.eventually_atTopCardFilter]
      refine ⟨max N 1, fun A hA ↦ ?_⟩
      have hA_ne : A.Nonempty := Finset.card_pos.mp ((le_max_right N 1).trans hA)
      have hratio : r ≤ Finset.sumDilateRatio f A := by
        rw [Finset.le_sumDilateRatio_iff f hA_ne]
        simpa [sub_sub_cancel] using hN A ((le_max_left N 1).trans hA)
      exact EReal.coe_le_coe hratio
    exact (not_lt_of_ge hle_r) hlt_r

/-- Upper bound characterization for `LinearMap.asympDilateRatio`:
`asympDilateRatio f ≤ (h : EReal)` if and only if for every `ε > 0` and every `N : ℕ`, there
exists a finite set `A` with `N ≤ |A|` and `|A + f(A)| ≤ (h + ε)|A|`. -/
theorem asympDilateRatio_le_coe_iff (f : E → E) (h : ℝ) :
    asympDilateRatio f ≤ (h : EReal) ↔
      ∀ ε > 0, ∀ N : ℕ, ∃ A : Finset E, N ≤ A.card ∧
        ((Finset.sumDilate f A).card : ℝ) ≤ (h + ε) * (A.card : ℝ) := by
  constructor
  · intro hle ε hε N
    have hlt : asympDilateRatio f < ((h + ε : ℝ) : EReal) :=
      hle.trans_lt (EReal.coe_lt_coe_iff.mpr (lt_add_of_pos_right h hε))
    have hfreq := Filter.frequently_lt_of_liminf_lt (by isBoundedDefault) hlt
    rw [Finset.frequently_atTopCardFilter] at hfreq
    obtain ⟨A, hA_card, hA_lt⟩ := hfreq (max N 1)
    have hA_ne : A.Nonempty := Finset.card_pos.mp ((le_max_right N 1).trans hA_card)
    refine ⟨A, (le_max_left N 1).trans hA_card, ?_⟩
    exact (Finset.sumDilateRatio_le_iff f hA_ne (h + ε)).mp
      (EReal.coe_lt_coe_iff.mp hA_lt).le
  · intro hex
    have hle_eps : ∀ ε > 0, asympDilateRatio f ≤ ((h + ε : ℝ) : EReal) := by
      intro ε hε
      rw [asympDilateRatio_def]
      refine Filter.liminf_le_of_frequently_le ?_ (by isBoundedDefault)
      rw [Finset.frequently_atTopCardFilter]
      intro N
      obtain ⟨A, hA_card, hA_bound⟩ := hex ε hε (max N 1)
      have hA_ne : A.Nonempty := Finset.card_pos.mp ((le_max_right N 1).trans hA_card)
      refine ⟨A, (le_max_left N 1).trans hA_card, ?_⟩
      exact EReal.coe_le_coe ((Finset.sumDilateRatio_le_iff f hA_ne (h + ε)).mpr hA_bound)
    generalize hval : asympDilateRatio f = x at hle_eps ⊢
    induction x using EReal.rec with
    | bot => exact bot_le
    | coe r =>
      refine EReal.coe_le_coe (le_of_forall_pos_le_add fun ε hε ↦ ?_)
      exact EReal.coe_le_coe_iff.mp (hle_eps ε hε)
    | top =>
      exact (not_le_of_gt (EReal.coe_lt_top (h + 1)) (hle_eps 1 zero_lt_one)).elim

/-- Concrete `(ε, N)` characterization of `LinearMap.asympDilateRatio f = (h : EReal)` for
`h : ℝ`. -/
theorem asympDilateRatio_eq_coe_iff (f : E → E) (h : ℝ) :
    asympDilateRatio f = (h : EReal) ↔
      (∀ ε > 0, ∃ N : ℕ, ∀ A : Finset E, N ≤ A.card →
        (h - ε) * (A.card : ℝ) ≤ ((Finset.sumDilate f A).card : ℝ)) ∧
      (∀ ε > 0, ∀ N : ℕ, ∃ A : Finset E, N ≤ A.card ∧
        ((Finset.sumDilate f A).card : ℝ) ≤ (h + ε) * (A.card : ℝ)) := by
  rw [eq_comm, le_antisymm_iff, coe_le_asympDilateRatio_iff, asympDilateRatio_le_coe_iff]

/-- Concrete unboundedness characterization of `LinearMap.asympDilateRatio f = ⊤`. -/
theorem asympDilateRatio_eq_top_iff (f : E → E) :
    asympDilateRatio f = ⊤ ↔
      ∀ M : ℝ, ∃ N : ℕ, ∀ A : Finset E, N ≤ A.card →
        M * (A.card : ℝ) ≤ ((Finset.sumDilate f A).card : ℝ) := by
  constructor
  · intro htop M
    have hlt : (M : EReal) < asympDilateRatio f := by
      rw [htop]; exact EReal.coe_lt_top M
    have hev := Filter.eventually_lt_of_lt_liminf hlt
    rw [Finset.eventually_atTopCardFilter] at hev
    obtain ⟨N₀, hN₀⟩ := hev
    refine ⟨max N₀ 1, fun A hA ↦ ?_⟩
    have hA_ne : A.Nonempty := Finset.card_pos.mp ((le_max_right N₀ 1).trans hA)
    have hratio := EReal.coe_lt_coe_iff.mp (hN₀ A ((le_max_left N₀ 1).trans hA))
    exact (Finset.le_sumDilateRatio_iff f hA_ne M).mp hratio.le
  · intro hbound
    have hle : ∀ M : ℝ, (M : EReal) ≤ asympDilateRatio f := by
      intro M
      rw [asympDilateRatio_def]
      refine Filter.le_liminf_of_le (by isBoundedDefault) ?_
      rw [Finset.eventually_atTopCardFilter]
      obtain ⟨N, hN⟩ := hbound M
      refine ⟨max N 1, fun A hA ↦ ?_⟩
      have hA_ne : A.Nonempty := Finset.card_pos.mp ((le_max_right N 1).trans hA)
      exact EReal.coe_le_coe
        ((Finset.le_sumDilateRatio_iff f hA_ne M).mpr (hN A ((le_max_left N 1).trans hA)))
    generalize hval : asympDilateRatio f = x at hle ⊢
    induction x using EReal.rec with
    | bot => exact False.elim (not_lt_of_ge (hle 0) (EReal.bot_lt_coe 0))
    | coe r => linarith [EReal.coe_le_coe_iff.mp (hle (r + 1))]
    | top => rfl

end AsymptoticRatio

section OperatorConjecture

/-- **Sum-of-dilates operator conjecture**: for any real linear endomorphism
`T : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)` with `1 ≤ d`, the asymptotic lower expansion ratio
`liminf_{|A| → ∞} |A + T(A)| / |A|` equals the minimal arithmetic-progression expansion factor
`T.circDilateExpansion = H^\circ(T)`. -/
def SumDilateOperatorConjecture {d : ℕ}
    (T : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)) : Prop :=
  1 ≤ d → asympDilateRatio T = T.circDilateExpansion.toEReal

/-- Definitional equality for `LinearMap.SumDilateOperatorConjecture`. -/
theorem sumDilateOperatorConjecture_def {d : ℕ}
    (T : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)) :
    SumDilateOperatorConjecture T =
      (1 ≤ d → asympDilateRatio T = T.circDilateExpansion.toEReal) := by
  rfl

/-- Unfolding characterization for `LinearMap.SumDilateOperatorConjecture`. -/
@[grind =]
theorem sumDilateOperatorConjecture_iff {d : ℕ} (hd : 1 ≤ d)
    (T : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)) :
    SumDilateOperatorConjecture T ↔ asympDilateRatio T = T.circDilateExpansion.toEReal :=
  ⟨fun h ↦ h hd, fun h _ ↦ h⟩

/-- Real-threshold `(r, N)` characterization of `LinearMap.SumDilateOperatorConjecture`, covering
both finite and infinite values of `T.circDilateExpansion`. -/
theorem sumDilateOperatorConjecture_iff_eps {d : ℕ} (hd : 1 ≤ d)
    (T : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)) :
    SumDilateOperatorConjecture T ↔
      (∀ r : ℝ, (r : WithTop ℝ) < T.circDilateExpansion →
        ∃ N : ℕ, ∀ A : Finset (Fin d → ℝ), N ≤ A.card →
          r * (A.card : ℝ) ≤ ((Finset.sumDilate T A).card : ℝ)) ∧
      (∀ r : ℝ, T.circDilateExpansion < (r : WithTop ℝ) →
        ∀ N : ℕ, ∃ A : Finset (Fin d → ℝ), N ≤ A.card ∧
          ((Finset.sumDilate T A).card : ℝ) ≤ r * (A.card : ℝ)) := by
  rw [sumDilateOperatorConjecture_iff hd]
  cases hT : T.circDilateExpansion with
  | top =>
    rw [WithTop.toEReal_top, asympDilateRatio_eq_top_iff]
    simp only [WithTop.coe_lt_top, not_top_lt, IsEmpty.forall_iff, forall_const, and_true]
  | coe h =>
    rw [WithTop.toEReal_coe, asympDilateRatio_eq_coe_iff]
    simp only [WithTop.coe_lt_coe]
    constructor
    · rintro ⟨hlo, hhi⟩
      refine ⟨fun r hr ↦ ?_, fun r hr N ↦ ?_⟩
      · simpa [sub_sub_cancel] using hlo (h - r) (sub_pos.mpr hr)
      · simpa [add_sub_cancel] using hhi (r - h) (sub_pos.mpr hr) N
    · rintro ⟨hlo, hhi⟩
      exact ⟨fun ε hε ↦ hlo (h - ε) (sub_lt_self h hε),
        fun ε hε N ↦ hhi (h + ε) (lt_add_of_pos_right h hε) N⟩

/-- Explicit `(ε, N)` characterization of `LinearMap.SumDilateOperatorConjecture` when
`T.circDilateExpansion = (h : WithTop ℝ)` is finite. -/
theorem sumDilateOperatorConjecture_iff_eps_of_eq_coe {d : ℕ} (hd : 1 ≤ d)
    (T : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)) {h : ℝ}
    (hT : T.circDilateExpansion = (h : WithTop ℝ)) :
    SumDilateOperatorConjecture T ↔
      (∀ ε > 0, ∃ N : ℕ, ∀ A : Finset (Fin d → ℝ), N ≤ A.card →
        (h - ε) * (A.card : ℝ) ≤ ((Finset.sumDilate T A).card : ℝ)) ∧
      (∀ ε > 0, ∀ N : ℕ, ∃ A : Finset (Fin d → ℝ), N ≤ A.card ∧
        ((Finset.sumDilate T A).card : ℝ) ≤ (h + ε) * (A.card : ℝ)) := by
  rw [sumDilateOperatorConjecture_iff hd, hT, WithTop.toEReal_coe, asympDilateRatio_eq_coe_iff]

/-- Explicit unboundedness characterization of `LinearMap.SumDilateOperatorConjecture` when
`T.circDilateExpansion = ⊤`. -/
theorem sumDilateOperatorConjecture_iff_of_eq_top {d : ℕ} (hd : 1 ≤ d)
    (T : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)) (hT : T.circDilateExpansion = ⊤) :
    SumDilateOperatorConjecture T ↔
      ∀ M : ℝ, ∃ N : ℕ, ∀ A : Finset (Fin d → ℝ), N ≤ A.card →
        M * (A.card : ℝ) ≤ ((Finset.sumDilate T A).card : ℝ) := by
  rw [sumDilateOperatorConjecture_iff hd, hT, WithTop.toEReal_top, asympDilateRatio_eq_top_iff]

/-- When `T_ℝ` extends an integer lattice endomorphism `T_ℤ : Module.End ℤ (Fin d → ℤ)` for
`1 ≤ d`, `T_ℝ.circDilateExpansion` is finite and `LinearMap.SumDilateOperatorConjecture` takes
the concrete `(ε, N)` form around the real untop value of `T_ℝ.circDilateExpansion`. -/
theorem sumDilateOperatorConjecture_iff_eps_of_extends {d : ℕ} (hd : 1 ≤ d)
    (T_ℤ : Module.End ℤ (Fin d → ℤ)) (T_ℝ : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ))
    (hℝ : ∀ v : Fin d → ℤ, T_ℝ (fun i ↦ (v i : ℝ)) = fun i ↦ (T_ℤ v i : ℝ)) :
    let hne := circDilateExpansion_ne_top_of_extends hd T_ℤ T_ℝ hℝ
    SumDilateOperatorConjecture T_ℝ ↔
      (∀ ε > 0, ∃ N : ℕ, ∀ A : Finset (Fin d → ℝ), N ≤ A.card →
        (T_ℝ.circDilateExpansion.untop hne - ε) * (A.card : ℝ) ≤
          ((Finset.sumDilate T_ℝ A).card : ℝ)) ∧
      (∀ ε > 0, ∀ N : ℕ, ∃ A : Finset (Fin d → ℝ), N ≤ A.card ∧
        ((Finset.sumDilate T_ℝ A).card : ℝ) ≤
          (T_ℝ.circDilateExpansion.untop hne + ε) * (A.card : ℝ)) := by
  intro hne
  exact sumDilateOperatorConjecture_iff_eps_of_eq_coe hd T_ℝ (WithTop.coe_untop _ hne).symm

/-- If `T_ℝ` extends an integer lattice endomorphism `T_ℤ : Module.End ℤ (Fin d → ℤ)`, then
`T_ℝ.circDilateExpansion` equals `Polynomial.dilateFactorMin` of `T_ℤ.charpoly` over `ℂ`. -/
theorem circDilateExpansion_eq_dilateFactorMin_of_extends {d : ℕ}
    (T_ℤ : Module.End ℤ (Fin d → ℤ)) (T_ℝ : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ))
    (hℝ : ∀ v : Fin d → ℤ, T_ℝ (fun i ↦ (v i : ℝ)) = fun i ↦ (T_ℤ v i : ℝ)) :
    T_ℝ.circDilateExpansion =
      Polynomial.dilateFactorMin (T_ℤ.charpoly.map (algebraMap ℤ ℂ)) := by
  rw [circDilateExpansion_def, charpoly_real_eq_map_int T_ℤ T_ℝ hℝ, Polynomial.map_map]
  have hmap : (algebraMap ℝ ℂ).comp (algebraMap ℤ ℝ) = algebraMap ℤ ℂ := RingHom.ext_int _ _
  rw [hmap]

/-- When `1 ≤ d` and `T_ℝ` extends an integer lattice endomorphism
`T_ℤ : Module.End ℤ (Fin d → ℤ)` with irreducible characteristic polynomial,
`LinearMap.SumDilateOperatorConjecture` reduces to
`asympDilateRatio T_ℝ = (T_ℤ.charpoly.intDilateFactor : EReal)`. -/
theorem sumDilateOperatorConjecture_iff_of_extends_irreducible {d : ℕ} (hd : 1 ≤ d)
    (T_ℤ : Module.End ℤ (Fin d → ℤ)) (T_ℝ : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ))
    (hℝ : ∀ v : Fin d → ℤ, T_ℝ (fun i ↦ (v i : ℝ)) = fun i ↦ (T_ℤ v i : ℝ))
    (hirr : Irreducible T_ℤ.charpoly) :
    SumDilateOperatorConjecture T_ℝ ↔
      asympDilateRatio T_ℝ = (T_ℤ.charpoly.intDilateFactor : EReal) := by
  have hdeg : 1 ≤ T_ℤ.charpoly.natDegree := by
    rw [charpoly_natDegree, Module.finrank_pi, Fintype.card_fin]
    exact hd
  rw [sumDilateOperatorConjecture_iff hd,
    circDilateExpansion_eq_dilateFactorMin_of_extends T_ℤ T_ℝ hℝ,
    Polynomial.dilateFactorMin_eq_intDilateFactor_of_irreducible hirr hdeg,
    WithTop.toEReal_coe]

/-- Whenever `T : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)` has determinant `0`, its minimal
arithmetic-progression expansion factor satisfies `T.circDilateExpansion = (1 : WithTop ℝ)`. -/
theorem circDilateExpansion_eq_one_of_det_eq_zero {d : ℕ}
    (T : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)) (hdet : LinearMap.det T = 0) :
    T.circDilateExpansion = (1 : WithTop ℝ) := by
  refine le_antisymm ?_ (one_le_circDilateExpansion T)
  have hker : LinearMap.ker T ≠ ⊥ := (LinearMap.det_eq_zero_iff_ker_ne_bot).mp hdet
  obtain ⟨v, hv_ker, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  have hv_eig : v ∈ Module.End.eigenspace T 0 :=
    Module.End.mem_eigenspace_iff.mpr (by simpa using LinearMap.mem_ker.mp hv_ker)
  have heig : Module.End.HasEigenvalue T 0 :=
    Module.End.hasEigenvalue_of_hasEigenvector ⟨hv_eig, hv_ne⟩
  have hroot : T.charpoly.IsRoot 0 := (Module.End.hasEigenvalue_iff_isRoot_charpoly T 0).mp heig
  have hdvdR : Polynomial.X ∣ T.charpoly := by
    simpa [Polynomial.C_0, sub_zero] using Polynomial.dvd_iff_isRoot.mpr hroot
  have hdvdC : (Polynomial.X : ℤ[X]).map (algebraMap ℤ ℂ) ∣ T.charpoly.map (algebraMap ℝ ℂ) := by
    rw [Polynomial.map_X]
    simpa [Polynomial.map_X] using Polynomial.map_dvd (algebraMap ℝ ℂ) hdvdR
  have hle := Polynomial.dilateFactorMin_le_of_mem Polynomial.irreducible_X (by simp) hdvdC
  rw [Polynomial.intDilateFactor_X, WithTop.coe_one] at hle
  rw [circDilateExpansion_def]
  exact hle

/-- Whenever `T : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)` has determinant `0`, its asymptotic lower
expansion ratio equals `1`, witnessed by arithmetic progressions `{0, …, N - 1} • v` along a
nonzero kernel vector `v ∈ ker T`. -/
theorem asympDilateRatio_eq_one_of_det_eq_zero {d : ℕ}
    (T : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)) (hdet : LinearMap.det T = 0) :
    asympDilateRatio T = 1 := by
  refine le_antisymm ?_ ?_
  · rw [show (1 : EReal) = ((1 : ℝ) : EReal) by rfl, asympDilateRatio_le_coe_iff]
    have hker : LinearMap.ker T ≠ ⊥ := (LinearMap.det_eq_zero_iff_ker_ne_bot).mp hdet
    obtain ⟨v, hv_ker, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
    have hTv : T v = 0 := LinearMap.mem_ker.mp hv_ker
    intro ε hε N
    let n := max N 1
    let φ : ℕ → Fin d → ℝ := fun k ↦ (k : ℝ) • v
    have hφ_inj : Function.Injective φ := by
      intro k₁ k₂ hk
      have hsub : ((k₁ : ℝ) - (k₂ : ℝ)) • v = 0 := by
        rw [sub_smul, sub_eq_zero]
        exact hk
      rcases smul_eq_zero.mp hsub with hk0 | hv0
      · exact Nat.cast_injective (sub_eq_zero.mp hk0)
      · exact False.elim (hv_ne hv0)
    let A : Finset (Fin d → ℝ) := (Finset.range n).image φ
    have hA_card : A.card = n := by
      rw [Finset.card_image_of_injective _ hφ_inj, Finset.card_range]
    have hsub : Finset.sumDilate T A ⊆ A := by
      intro x hx
      rw [Finset.mem_sumDilate] at hx
      obtain ⟨a, ha, b, hb, rfl⟩ := hx
      rw [Finset.mem_image] at hb
      obtain ⟨k, _, rfl⟩ := hb
      have hTb : T (φ k) = 0 := by simp [φ, map_smul, hTv]
      simpa [hTb] using ha
    refine ⟨A, hA_card ▸ le_max_left N 1, ?_⟩
    have hcard_le : ((Finset.sumDilate T A).card : ℝ) ≤ (A.card : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card hsub)
    have hAnn : (0 : ℝ) ≤ (A.card : ℝ) := Nat.cast_nonneg _
    nlinarith
  · simpa only [EReal.coe_one] using one_le_asympDilateRatio (E := Fin d → ℝ) T

/-- Unconditional verification of `LinearMap.SumDilateOperatorConjecture` whenever
`LinearMap.det T = 0`. -/
theorem sumDilateOperatorConjecture_of_det_eq_zero {d : ℕ}
    (T : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)) (hdet : LinearMap.det T = 0) :
    SumDilateOperatorConjecture T := by
  intro _hd
  rw [circDilateExpansion_eq_one_of_det_eq_zero T hdet,
    ← WithTop.coe_one, WithTop.toEReal_coe]
  simpa only [EReal.coe_one] using asympDilateRatio_eq_one_of_det_eq_zero T hdet

end OperatorConjecture

end LinearMap

/-! ### 3. Algebraic Complex Scalar Conjecture and Base Cases `μ = 0, 1` -/

namespace Complex

section AlgebraicConjecture

/-- Canonical primitive irreducible integer minimal polynomial of a complex number `μ : ℂ` when
`IsAlgebraic ℚ μ` (taken as the primitive part of an integer normalization of `minpoly ℚ μ`), and
`0` otherwise. -/
noncomputable def intMinpoly (μ : ℂ) : ℤ[X] :=
  @ite ℤ[X] (IsAlgebraic ℚ μ) (Classical.propDecidable _)
    (IsLocalization.integerNormalization ℤ⁰ (minpoly ℚ μ)).primPart 0

/-- Definitional expansion of `Complex.intMinpoly`. -/
theorem intMinpoly_def (μ : ℂ) :
    intMinpoly μ =
      @ite ℤ[X] (IsAlgebraic ℚ μ) (Classical.propDecidable _)
        (IsLocalization.integerNormalization ℤ⁰ (minpoly ℚ μ)).primPart 0 := by
  rfl

private lemma coe_intCast_rat_complex :
    (algebraMap ℚ ℂ).comp (algebraMap ℤ ℚ) = algebraMap ℤ ℂ :=
  RingHom.ext_int _ _

private lemma associated_map_intMinpoly_minpoly {μ : ℂ} (hμ : IsAlgebraic ℚ μ) :
    Associated ((intMinpoly μ).map (algebraMap ℤ ℚ)) (minpoly ℚ μ) := by
  classical
  rw [intMinpoly_def, ite_eq_left_iff.mpr fun h ↦ absurd hμ h]
  let p : ℚ[X] := minpoly ℚ μ
  let qZ : ℤ[X] := IsLocalization.integerNormalization ℤ⁰ p
  obtain ⟨b, hb_mem, hb_eq⟩ := IsLocalization.integerNormalization_spec ℤ⁰ p
  have hb_ne : (b : ℤ) ≠ 0 := nonZeroDivisors.ne_zero hb_mem
  have hp_ne : p ≠ 0 := minpoly.ne_zero hμ.isIntegral
  have h2 : qZ.map (algebraMap ℤ ℚ) = Polynomial.C (b : ℚ) * p := by
    simpa [Algebra.smul_def, Polynomial.smul_eq_C_mul] using hb_eq
  have hqZ_ne : qZ ≠ 0 := by
    intro h0
    have hq0 : qZ.map (algebraMap ℤ ℚ) = 0 := by rw [h0, Polynomial.map_zero]
    rw [h2, mul_eq_zero, Polynomial.C_eq_zero] at hq0
    exact hq0.elim (fun hb0 ↦ hb_ne (by exact_mod_cast hb0)) hp_ne
  have hcontent_ne : qZ.content ≠ 0 := Polynomial.content_eq_zero_iff.not.mpr hqZ_ne
  have h1 : qZ.map (algebraMap ℤ ℚ) =
      Polynomial.C (qZ.content : ℚ) * qZ.primPart.map (algebraMap ℤ ℚ) := by
    conv_lhs => rw [qZ.eq_C_content_mul_primPart, Polynomial.map_mul, Polynomial.map_C]
    rfl
  have hc0 : (Polynomial.C (qZ.content : ℚ) : ℚ[X]) ≠ 0 :=
    Polynomial.C_ne_zero.mpr (by exact_mod_cast hcontent_ne)
  have h3 : qZ.primPart.map (algebraMap ℤ ℚ) =
      Polynomial.C ((b : ℚ) / (qZ.content : ℚ)) * p := by
    apply mul_left_cancel₀ hc0
    rw [← h1, h2, ← mul_assoc, ← Polynomial.C_mul,
      mul_div_cancel₀ _ (by exact_mod_cast hcontent_ne)]
  have hunit : IsUnit (Polynomial.C ((b : ℚ) / (qZ.content : ℚ))) :=
    Polynomial.isUnit_C.mpr
      (Ne.isUnit (div_ne_zero (by exact_mod_cast hb_ne) (by exact_mod_cast hcontent_ne)))
  exact (Associated.of_eq h3).trans (associated_unit_mul_left p _ hunit)

/-- Whenever `μ : ℂ` is algebraic over `ℚ`, `Complex.intMinpoly μ` is primitive. -/
theorem intMinpoly_isPrimitive {μ : ℂ} (hμ : IsAlgebraic ℚ μ) : (intMinpoly μ).IsPrimitive := by
  classical
  rw [intMinpoly_def, ite_eq_left_iff.mpr fun h ↦ absurd hμ h]
  exact Polynomial.isPrimitive_primPart _

/-- Whenever `μ : ℂ` is algebraic over `ℚ`, `Complex.intMinpoly μ` is irreducible in `ℤ[X]`. -/
theorem intMinpoly_irreducible {μ : ℂ} (hμ : IsAlgebraic ℚ μ) : Irreducible (intMinpoly μ) := by
  have hirrQ : Irreducible ((intMinpoly μ).map (Int.castRingHom ℚ)) :=
    (associated_map_intMinpoly_minpoly hμ).irreducible_iff.mpr
      (minpoly.irreducible hμ.isIntegral)
  exact (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast
    (intMinpoly_isPrimitive hμ)).mpr hirrQ

/-- Whenever `μ : ℂ` is algebraic over `ℚ`, `1 ≤ (Complex.intMinpoly μ).natDegree`. -/
theorem one_le_natDegree_intMinpoly {μ : ℂ} (hμ : IsAlgebraic ℚ μ) :
    1 ≤ (intMinpoly μ).natDegree := by
  obtain ⟨u, hu⟩ := associated_map_intMinpoly_minpoly hμ
  obtain ⟨c, hc, hcu⟩ := Polynomial.isUnit_iff.mp u.isUnit
  have hdeg : ((intMinpoly μ).map (algebraMap ℤ ℚ)).natDegree = (minpoly ℚ μ).natDegree := by
    rw [← hu, ← hcu, Polynomial.natDegree_mul_C hc.ne_zero]
  rw [← Polynomial.natDegree_map_eq_of_injective (FaithfulSMul.algebraMap_injective ℤ ℚ), hdeg]
  exact minpoly.natDegree_pos hμ.isIntegral

/-- Whenever `μ : ℂ` is algebraic over `ℚ`, `μ` is a root of `Complex.intMinpoly μ`. -/
theorem aeval_intMinpoly {μ : ℂ} (hμ : IsAlgebraic ℚ μ) :
    Polynomial.aeval μ (intMinpoly μ) = 0 := by
  obtain ⟨u, hu⟩ := (associated_map_intMinpoly_minpoly hμ).symm
  have hmap : ((intMinpoly μ).map (algebraMap ℤ ℚ)).map (algebraMap ℚ ℂ) =
      (intMinpoly μ).map (algebraMap ℤ ℂ) := by
    rw [Polynomial.map_map, coe_intCast_rat_complex]
  rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, ← hmap, ← hu, Polynomial.map_mul,
    Polynomial.eval_mul, Polynomial.eval_map_algebraMap, minpoly.aeval ℚ μ, zero_mul]

/-- Any irreducible integer polynomial `f : ℤ[X]` of positive degree vanishing at `μ : ℂ` is
associate in `ℤ[X]` to `Complex.intMinpoly μ`. -/
theorem associated_intMinpoly_of_irreducible {μ : ℂ} {f : ℤ[X]} (hf_irred : Irreducible f)
    (hf_deg : 1 ≤ f.natDegree) (hf_root : Polynomial.aeval μ f = 0) :
    Associated (intMinpoly μ) f := by
  have hf_prim : f.IsPrimitive := hf_irred.isPrimitive (by omega)
  have hfQ_irr : Irreducible (f.map (algebraMap ℤ ℚ)) :=
    (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast hf_prim).mp hf_irred
  have hf_rootQ : Polynomial.aeval μ (f.map (algebraMap ℤ ℚ)) = 0 := by
    rw [Polynomial.aeval_map_algebraMap, hf_root]
  have hμ : IsAlgebraic ℚ μ := ⟨f.map (algebraMap ℤ ℚ), hfQ_irr.ne_zero, hf_rootQ⟩
  have hmin_dvd : minpoly ℚ μ ∣ f.map (algebraMap ℤ ℚ) := minpoly.dvd ℚ μ hf_rootQ
  have hmin_not_unit : ¬ IsUnit (minpoly ℚ μ) := fun hu ↦ by
    have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    have hpos := minpoly.natDegree_pos hμ.isIntegral
    omega
  obtain ⟨q, hq⟩ := hmin_dvd
  have hq_unit : IsUnit q := (hfQ_irr.isUnit_or_isUnit hq).resolve_left hmin_not_unit
  have hassoc_min_f : Associated (minpoly ℚ μ) (f.map (algebraMap ℤ ℚ)) :=
    ⟨hq_unit.unit, by rw [hq, IsUnit.unit_spec]⟩
  have hassocQ : Associated ((intMinpoly μ).map (Int.castRingHom ℚ)) (f.map (Int.castRingHom ℚ)) :=
    (associated_map_intMinpoly_minpoly hμ).trans hassoc_min_f
  exact (intMinpoly_irreducible hμ).associated_of_dvd hf_irred <|
    (Polynomial.IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast _ _
      (intMinpoly_isPrimitive hμ)).mpr hassocQ.dvd

/-- The **Mahler-type dilation expansion factor** of an algebraic complex number `μ : ℂ`, defined
as `H_{\mathbb{Z}}(\mathrm{intMinpoly}(\mu))` (equal to `f.intDilateFactor` for any irreducible
`f : ℤ[X]` of degree `≥ 1` vanishing at `μ`, and `0` when `μ` is transcendental over `ℚ`). -/
noncomputable def intMinpolyFactor (μ : ℂ) : ℝ :=
  (intMinpoly μ).intDilateFactor

/-- Definitional expansion of `Complex.intMinpolyFactor`. -/
theorem intMinpolyFactor_def (μ : ℂ) :
    intMinpolyFactor μ = (intMinpoly μ).intDilateFactor := by
  rfl

/-- For any irreducible `f : ℤ[X]` with `1 ≤ f.natDegree` and `Polynomial.aeval μ f = 0`,
`Complex.intMinpolyFactor μ` equals `f.intDilateFactor`. -/
theorem intMinpolyFactor_eq_intDilateFactor {μ : ℂ} {f : ℤ[X]} (hf_irred : Irreducible f)
    (hf_deg : 1 ≤ f.natDegree) (hf_root : Polynomial.aeval μ f = 0) :
    intMinpolyFactor μ = f.intDilateFactor := by
  obtain ⟨u, hu⟩ := associated_intMinpoly_of_irreducible hf_irred hf_deg hf_root
  obtain ⟨r, hr, hru⟩ := Polynomial.isUnit_iff.mp u.isUnit
  rw [intMinpolyFactor_def, ← hu, ← hru]
  rcases Int.isUnit_iff.mp hr with rfl | rfl <;> simp

/-- For every algebraic `μ : ℂ`, `1 ≤ Complex.intMinpolyFactor μ`. -/
theorem one_le_intMinpolyFactor {μ : ℂ} (hμ : IsAlgebraic ℚ μ) : 1 ≤ intMinpolyFactor μ := by
  rw [intMinpolyFactor_def]
  exact Polynomial.one_le_intDilateFactor (intMinpoly_irreducible hμ).ne_zero

/-- For every algebraic `μ : ℂ`, `(Complex.intMinpolyFactor μ : WithTop ℝ)` agrees with
`Polynomial.dilateFactorMin ((minpoly ℚ μ).map (algebraMap ℚ ℂ))`. -/
theorem intMinpolyFactor_eq_dilateFactorMin_minpoly {μ : ℂ} (hμ : IsAlgebraic ℚ μ) :
    (intMinpolyFactor μ : WithTop ℝ) =
      Polynomial.dilateFactorMin ((minpoly ℚ μ).map (algebraMap ℚ ℂ)) := by
  have hassoc := (associated_map_intMinpoly_minpoly hμ).map (Polynomial.mapRingHom (algebraMap ℚ ℂ))
  have heq : ((intMinpoly μ).map (algebraMap ℤ ℂ)) =
      (((intMinpoly μ).map (algebraMap ℤ ℚ)).map (algebraMap ℚ ℂ)) := by
    rw [Polynomial.map_map, coe_intCast_rat_complex]
  have hdvd₁ : ((intMinpoly μ).map (algebraMap ℤ ℂ)) ∣ (minpoly ℚ μ).map (algebraMap ℚ ℂ) := by
    rw [heq]; exact hassoc.dvd
  have hdvd₂ : (minpoly ℚ μ).map (algebraMap ℚ ℂ) ∣ ((intMinpoly μ).map (algebraMap ℤ ℂ)) := by
    rw [heq]; exact hassoc.symm.dvd
  rw [intMinpolyFactor_def, ← Polynomial.dilateFactorMin_eq_intDilateFactor_of_irreducible
    (intMinpoly_irreducible hμ) (one_le_natDegree_intMinpoly hμ)]
  exact le_antisymm (Polynomial.dilateFactorMin_le_of_dvd hdvd₂)
    (Polynomial.dilateFactorMin_le_of_dvd hdvd₁)

/-- `Complex.intMinpolyFactor 0 = 1`. -/
@[simp]
theorem intMinpolyFactor_zero : intMinpolyFactor 0 = 1 := by
  rw [intMinpolyFactor_eq_intDilateFactor (f := Polynomial.X) Polynomial.irreducible_X
    (by simp) (by simp), Polynomial.intDilateFactor_X]

/-- `Complex.intMinpolyFactor 1 = 2`. -/
@[simp]
theorem intMinpolyFactor_one : intMinpolyFactor 1 = 2 := by
  have hirrQ : Irreducible ((Polynomial.X - 1 : ℤ[X]).map (algebraMap ℤ ℚ)) := by
    refine Polynomial.irreducible_of_degree_eq_one ?_
    rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_one, ← Polynomial.C_1,
      Polynomial.degree_X_sub_C]
  have hirr : Irreducible (Polynomial.X - 1 : ℤ[X]) :=
    (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast
      (Polynomial.monic_X_sub_C (1 : ℤ)).isPrimitive).mpr hirrQ
  have hdeg1 : 1 ≤ (Polynomial.X - 1 : ℤ[X]).natDegree := by
    rw [← Polynomial.C_1, Polynomial.natDegree_X_sub_C]
  have hroot1 : Polynomial.aeval (1 : ℂ) (Polynomial.X - 1 : ℤ[X]) = 0 := by simp
  rw [intMinpolyFactor_eq_intDilateFactor hirr hdeg1 hroot1,
    Polynomial.intDilateFactor_eq_dilateFactor_map, Polynomial.map_sub, Polynomial.map_X,
    Polynomial.map_one, ← Polynomial.C_1, Polynomial.dilateFactor_X_sub_C, ← Complex.ofReal_one,
    Complex.norm_real, Real.norm_eq_abs]
  norm_num

/-- **Sum-of-dilates algebraic scalar conjecture**: for an algebraic complex number `μ : ℂ`,
`liminf_{|A| → ∞} |A + μ A| / |A|` equals `Complex.intMinpolyFactor μ` (i.e., `f.intDilateFactor`
for any primitive irreducible `f : ℤ[X]` with `1 ≤ f.natDegree` and `f(μ) = 0`). -/
def SumDilateAlgebraicConjecture (μ : ℂ) : Prop :=
  IsAlgebraic ℚ μ →
    LinearMap.asympDilateRatio (fun z : ℂ ↦ μ * z) = (intMinpolyFactor μ : EReal)

/-- Definitional equality for `Complex.SumDilateAlgebraicConjecture`. -/
theorem sumDilateAlgebraicConjecture_def (μ : ℂ) :
    SumDilateAlgebraicConjecture μ =
      (IsAlgebraic ℚ μ →
        LinearMap.asympDilateRatio (fun z : ℂ ↦ μ * z) = (intMinpolyFactor μ : EReal)) := by
  rfl

/-- Unfolding characterization for `Complex.SumDilateAlgebraicConjecture`. -/
@[grind =]
theorem sumDilateAlgebraicConjecture_iff (μ : ℂ) :
    SumDilateAlgebraicConjecture μ ↔
      (IsAlgebraic ℚ μ →
        LinearMap.asympDilateRatio (fun z : ℂ ↦ μ * z) = (intMinpolyFactor μ : EReal)) :=
  Iff.rfl

/-- Characterization of `Complex.SumDilateAlgebraicConjecture μ` in terms of any irreducible
`f : ℤ[X]` of positive degree vanishing at `μ`. -/
theorem sumDilateAlgebraicConjecture_iff_of_irreducible {μ : ℂ} {f : ℤ[X]}
    (hf_irred : Irreducible f) (hf_deg : 1 ≤ f.natDegree)
    (hf_root : Polynomial.aeval μ f = 0) :
    SumDilateAlgebraicConjecture μ ↔
      LinearMap.asympDilateRatio (fun z : ℂ ↦ μ * z) = (f.intDilateFactor : EReal) := by
  have hf_prim : f.IsPrimitive := hf_irred.isPrimitive (by omega)
  have hfQ_irr : Irreducible (f.map (algebraMap ℤ ℚ)) :=
    (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast hf_prim).mp hf_irred
  have hμ : IsAlgebraic ℚ μ :=
    ⟨f.map (algebraMap ℤ ℚ), hfQ_irr.ne_zero, by rw [Polynomial.aeval_map_algebraMap, hf_root]⟩
  rw [sumDilateAlgebraicConjecture_iff,
    intMinpolyFactor_eq_intDilateFactor hf_irred hf_deg hf_root]
  exact ⟨fun h ↦ h hμ, fun h _ ↦ h⟩

/-- Concrete `(ε, N)` characterization of `Complex.SumDilateAlgebraicConjecture μ` for algebraic
`μ : ℂ`. -/
theorem sumDilateAlgebraicConjecture_iff_eps {μ : ℂ} (hμ : IsAlgebraic ℚ μ) :
    SumDilateAlgebraicConjecture μ ↔
      (∀ ε > 0, ∃ N : ℕ, ∀ A : Finset ℂ, N ≤ A.card →
        (intMinpolyFactor μ - ε) * (A.card : ℝ) ≤
          ((Finset.sumDilate (fun z : ℂ ↦ μ * z) A).card : ℝ)) ∧
      (∀ ε > 0, ∀ N : ℕ, ∃ A : Finset ℂ, N ≤ A.card ∧
        ((Finset.sumDilate (fun z : ℂ ↦ μ * z) A).card : ℝ) ≤
          (intMinpolyFactor μ + ε) * (A.card : ℝ)) := by
  rw [sumDilateAlgebraicConjecture_iff, LinearMap.asympDilateRatio_eq_coe_iff]
  exact ⟨fun h ↦ h hμ, fun h _ ↦ h⟩

/-- Concrete `(ε, N)` characterization of `Complex.SumDilateAlgebraicConjecture μ` in terms of
any irreducible `f : ℤ[X]` of positive degree vanishing at `μ`. -/
theorem sumDilateAlgebraicConjecture_iff_eps_of_irreducible {μ : ℂ} {f : ℤ[X]}
    (hf_irred : Irreducible f) (hf_deg : 1 ≤ f.natDegree)
    (hf_root : Polynomial.aeval μ f = 0) :
    SumDilateAlgebraicConjecture μ ↔
      (∀ ε > 0, ∃ N : ℕ, ∀ A : Finset ℂ, N ≤ A.card →
        (f.intDilateFactor - ε) * (A.card : ℝ) ≤
          ((Finset.sumDilate (fun z : ℂ ↦ μ * z) A).card : ℝ)) ∧
      (∀ ε > 0, ∀ N : ℕ, ∃ A : Finset ℂ, N ≤ A.card ∧
        ((Finset.sumDilate (fun z : ℂ ↦ μ * z) A).card : ℝ) ≤
          (f.intDilateFactor + ε) * (A.card : ℝ)) := by
  rw [sumDilateAlgebraicConjecture_iff_of_irreducible hf_irred hf_deg hf_root,
    LinearMap.asympDilateRatio_eq_coe_iff]

/-- Unconditional asymptotic ratio for `μ = 0`: `liminf_{|A| → ∞} |A + 0 · A| / |A| = 1`. -/
theorem asympDilateRatio_zero_mul :
    LinearMap.asympDilateRatio (fun z : ℂ ↦ (0 : ℂ) * z) = 1 := by
  refine le_antisymm ?_ ?_
  · rw [show (1 : EReal) = ((1 : ℝ) : EReal) by rfl, LinearMap.asympDilateRatio_le_coe_iff]
    intro ε hε N
    let n := max N 1
    let A : Finset ℂ := (Finset.range n).image (fun k : ℕ ↦ (k : ℂ))
    have hA_card : A.card = n := by
      rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
    have hsub : Finset.sumDilate (fun z : ℂ ↦ (0 : ℂ) * z) A ⊆ A := by
      intro x hx
      rw [Finset.mem_sumDilate] at hx
      obtain ⟨a, ha, b, _, rfl⟩ := hx
      simpa using ha
    refine ⟨A, hA_card ▸ le_max_left N 1, ?_⟩
    have hcard_le : ((Finset.sumDilate (fun z : ℂ ↦ (0 : ℂ) * z) A).card : ℝ) ≤ (A.card : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card hsub)
    have hAnn : (0 : ℝ) ≤ (A.card : ℝ) := Nat.cast_nonneg _
    nlinarith
  · simpa only [EReal.coe_one] using
      LinearMap.one_le_asympDilateRatio (E := ℂ) (fun z : ℂ ↦ (0 : ℂ) * z)

/-- Unconditional verification of `Complex.SumDilateAlgebraicConjecture 0`. -/
theorem sumDilateAlgebraicConjecture_zero : SumDilateAlgebraicConjecture 0 := by
  intro _
  rw [intMinpolyFactor_zero, EReal.coe_one]
  exact asympDilateRatio_zero_mul

/-- Unconditional asymptotic ratio for `μ = 1`: `liminf_{|A| → ∞} |A + A| / |A| = 2`, proved via
the torsion-free Cauchy--Davenport theorem and integer intervals `{0, …, N - 1}`. -/
theorem asympDilateRatio_one_mul :
    LinearMap.asympDilateRatio (fun z : ℂ ↦ (1 : ℂ) * z) = 2 := by
  rw [show (2 : EReal) = ((2 : ℝ) : EReal) by rfl, LinearMap.asympDilateRatio_eq_coe_iff]
  constructor
  · intro ε hε
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt (1 / ε)
    have hN₀_pos : 0 < (N₀ : ℝ) := lt_trans (div_pos one_pos hε) hN₀
    have hεN₀ : 1 ≤ ε * (N₀ : ℝ) := by
      rw [div_lt_iff₀ hε] at hN₀
      linarith
    refine ⟨max N₀ 1, fun A hA ↦ ?_⟩
    have hA_ne : A.Nonempty := Finset.card_pos.mp ((le_max_right N₀ 1).trans hA)
    have hsum_eq : Finset.sumDilate (fun z : ℂ ↦ (1 : ℂ) * z) A = A + A := by
      ext x
      simp only [Finset.mem_sumDilate, Finset.mem_add, one_mul]
    have hcd : A.card + A.card - 1 ≤ (A + A).card :=
      cauchy_davenport_of_isAddTorsionFree hA_ne hA_ne
    have hge1 : 1 ≤ A.card + A.card := by
      have := hA_ne.card_pos
      omega
    have hcdR : (2 : ℝ) * (A.card : ℝ) - 1 ≤ ((A + A).card : ℝ) := by
      have hcd' : (A.card + A.card - 1 : ℕ) ≤ (A + A).card := hcd
      have hcast : ((A.card + A.card - 1 : ℕ) : ℝ) = (2 : ℝ) * (A.card : ℝ) - 1 := by
        rw [Nat.cast_sub hge1, Nat.cast_add, Nat.cast_one]
        ring
      rw [← hcast]
      exact Nat.cast_le.mpr hcd'
    have hA_ge : (N₀ : ℝ) ≤ (A.card : ℝ) :=
      Nat.cast_le.mpr ((le_max_left N₀ 1).trans hA)
    have hεA : 1 ≤ ε * (A.card : ℝ) := hεN₀.trans (mul_le_mul_of_nonneg_left hA_ge hε.le)
    rw [hsum_eq]
    linarith
  · intro ε hε N
    let n := max N 1
    let A : Finset ℂ := (Finset.range n).image (fun k : ℕ ↦ (k : ℂ))
    have hA_card : A.card = n := by
      rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
    let B : Finset ℂ := (Finset.range (2 * n)).image (fun k : ℕ ↦ (k : ℂ))
    have hB_card : B.card ≤ 2 * n :=
      Finset.card_image_le.trans_eq (Finset.card_range (2 * n))
    have hsub : Finset.sumDilate (fun z : ℂ ↦ (1 : ℂ) * z) A ⊆ B := by
      intro x hx
      rw [Finset.mem_sumDilate] at hx
      obtain ⟨a, ha, b, hb, rfl⟩ := hx
      rw [Finset.mem_image] at ha hb
      obtain ⟨k₁, hk₁, rfl⟩ := ha
      obtain ⟨k₂, hk₂, rfl⟩ := hb
      rw [Finset.mem_range] at hk₁ hk₂
      refine Finset.mem_image.mpr ⟨k₁ + k₂, Finset.mem_range.mpr (by omega), ?_⟩
      simp [Nat.cast_add]
    refine ⟨A, hA_card ▸ le_max_left N 1, ?_⟩
    have hcard_le : ((Finset.sumDilate (fun z : ℂ ↦ (1 : ℂ) * z) A).card : ℝ) ≤
        2 * (A.card : ℝ) := by
      have h1 : (Finset.sumDilate (fun z : ℂ ↦ (1 : ℂ) * z) A).card ≤ 2 * A.card := by
        rw [hA_card]
        exact (Finset.card_le_card hsub).trans hB_card
      exact_mod_cast h1
    have hAnn : (0 : ℝ) ≤ (A.card : ℝ) := Nat.cast_nonneg _
    nlinarith

/-- Unconditional verification of `Complex.SumDilateAlgebraicConjecture 1`. -/
theorem sumDilateAlgebraicConjecture_one : SumDilateAlgebraicConjecture 1 := by
  intro _
  rw [intMinpolyFactor_one, show ((2 : ℝ) : EReal) = 2 from rfl]
  exact asympDilateRatio_one_mul

end AlgebraicConjecture

end Complex
