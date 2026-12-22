module

public import PaperLib.Combinatorics.Polymatroid.DeletionContraction

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.Polynomial.BigOperators

/-!
# Linear Coefficients, Monotonicity, and No Internal Zeros for Interior and Exterior Polynomials

This module establishes the linear coefficient formulas, containment and minor monotonicity, and
the interpolatory (no internal zeros) property for the Kálmán interior and exterior polynomials
`BasePolymatroid.interiorPoly` and `BasePolymatroid.exteriorPoly` of signed integer base
polymatroids, together with explicit counterexamples showing that bivariate Tutte monotonicity
fails on two-element ground sets:

* **Coefficientwise order (`Polynomial.CoeffLe`)**: partial-order laws (`refl`, `trans`,
  `antisymm`), stability under `+`, `Polynomial.X * ·`, and `Finset.sum`, and `[Nontrivial R]`
  witnesses.
* **Small-ground evaluations and linear coefficients**: closed forms for `P.E.card ≤ 1`, linear
  coefficients `coeff_one_interiorPoly` and `coeff_one_exteriorPoly`, and sub-top specialization
  bridges `coeff_card_sub_one_aeval_X_one_tuttePoly` and `coeff_card_sub_one_aeval_one_X_tuttePoly`.
* **Upper coordinate truncations and containment monotonicity**: `upperCoordTruncate` (`{a ∈ P |
  a t ≤ c}`), truncation monotonicity, and monotonicity under `P'.basesFinset ⊆ P.basesFinset`.
* **Deletion, contraction, and minor monotonicity**: coefficientwise monotonicity under deletion,
  contraction, and general minors `P'.IsMinor P`.
* **Interpolatory property (no internal zeros)**: downward positivity closure and exact support
  characterizations `0 < coeff i ↔ i ≤ natDegree`.
* **Failure of bivariate monotonicity for `tuttePoly`**: explicit two-element polymatroid witnesses
  refuting containment monotonicity (at `(0, 0)`) and deletion/minor monotonicity (at `(1, 0)`).

## Main declarations

* `Polynomial.CoeffLe`, `Polynomial.coeffLe_def`, `Polynomial.coeffLe_iff`,
  `Polynomial.exists_coeffLe_and_not_coeffLe`.
* `BasePolymatroid.interiorPoly_eq_one_of_card_le_one`, `BasePolymatroid.tuttePoly_of_card_eq_one`,
  `BasePolymatroid.exteriorPoly_eq_one_of_card_le_one`, `BasePolymatroid.coeff_one_interiorPoly`,
  `BasePolymatroid.coeff_one_exteriorPoly`, `BasePolymatroid.coeff_one_exteriorPoly_delete`,
  `BasePolymatroid.coeff_one_exteriorPoly_eq_rk_sub_sum_minCoord`,
  `BasePolymatroid.coeff_card_sub_one_aeval_X_one_tuttePoly`,
  `BasePolymatroid.coeff_card_sub_one_aeval_one_X_tuttePoly`.
* `BasePolymatroid.upperCoordTruncate`, `BasePolymatroid.coeff_exteriorPoly_upperCoordTruncate_le`,
  `BasePolymatroid.coeff_interiorPoly_upperCoordTruncate_le`,
  `BasePolymatroid.coeff_interiorPoly_le_of_basesFinset_subset`,
  `BasePolymatroid.coeff_exteriorPoly_le_of_basesFinset_subset`.
* `BasePolymatroid.coeff_interiorPoly_delete_le`, `BasePolymatroid.coeff_interiorPoly_contract_le`,
  `BasePolymatroid.coeff_exteriorPoly_delete_le`, `BasePolymatroid.coeff_exteriorPoly_contract_le`,
  `BasePolymatroid.IsMinor.coeff_interiorPoly_le`, `BasePolymatroid.IsMinor.coeff_exteriorPoly_le`.
* `BasePolymatroid.coeff_interiorPoly_pos_of_le`, `BasePolymatroid.coeff_exteriorPoly_pos_of_le`,
  `BasePolymatroid.coeff_interiorPoly_pos_iff_le_natDegree`,
  `BasePolymatroid.coeff_exteriorPoly_pos_iff_le_natDegree`.
* `BasePolymatroid.exists_tuttePoly_coeff_lt_of_basesFinset_subset`,
  `BasePolymatroid.exists_tuttePoly_coeff_lt_delete_singleton`,
  `BasePolymatroid.exists_tuttePoly_coeff_lt_of_isMinor`.

## References

* Xiaxia Guan, Xian'an Jin, Tamás Kálmán, *A deletion-contraction formula and monotonicity
  properties for the polymatroid Tutte polynomial*, arXiv:2309.13639 (2023) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

open scoped BigOperators

/-! ### 1. Coefficientwise Order on Univariate Polynomials -/

namespace Polynomial

/-- Coefficientwise inequality on univariate polynomials: `p.CoeffLe q` holds when
`p.coeff k ≤ q.coeff k` for every `k : ℕ`. -/
def CoeffLe {R : Type*} [Semiring R] [LE R] (p q : Polynomial R) : Prop :=
  ∀ k : ℕ, p.coeff k ≤ q.coeff k

/-- Definitional expansion of `Polynomial.CoeffLe`. -/
theorem coeffLe_def {R : Type*} [Semiring R] [LE R] (p q : Polynomial R) :
    p.CoeffLe q = ∀ k : ℕ, p.coeff k ≤ q.coeff k := rfl

/-- Characterization of `Polynomial.CoeffLe`. -/
@[simp, grind =] theorem coeffLe_iff {R : Type*} [Semiring R] [LE R] {p q : Polynomial R} :
    p.CoeffLe q ↔ ∀ k : ℕ, p.coeff k ≤ q.coeff k := Iff.rfl

/-- Reflexivity of `Polynomial.CoeffLe`. -/
@[refl] theorem CoeffLe.refl {R : Type*} [Semiring R] [Preorder R] (p : Polynomial R) :
    p.CoeffLe p := fun _ ↦ le_rfl

/-- Transitivity of `Polynomial.CoeffLe`. -/
@[trans] theorem CoeffLe.trans {R : Type*} [Semiring R] [Preorder R] {p q r : Polynomial R}
    (hpq : p.CoeffLe q) (hqr : q.CoeffLe r) : p.CoeffLe r :=
  fun k ↦ (hpq k).trans (hqr k)

/-- Antisymmetry of `Polynomial.CoeffLe` over a partially ordered semiring. -/
theorem CoeffLe.antisymm {R : Type*} [Semiring R] [PartialOrder R] {p q : Polynomial R}
    (hpq : p.CoeffLe q) (hqp : q.CoeffLe p) : p = q := by
  ext k; exact le_antisymm (hpq k) (hqp k)

/-- Addition preserves `Polynomial.CoeffLe`. -/
theorem CoeffLe.add {R : Type*} [Semiring R] [Preorder R] [IsOrderedAddMonoid R]
    {p₁ p₂ q₁ q₂ : Polynomial R} (hp : p₁.CoeffLe q₁) (hq : p₂.CoeffLe q₂) :
    (p₁ + p₂).CoeffLe (q₁ + q₂) := fun k ↦ by
  rw [Polynomial.coeff_add, Polynomial.coeff_add]; exact add_le_add (hp k) (hq k)

/-- Left multiplication by `Polynomial.X` preserves `Polynomial.CoeffLe`. -/
theorem CoeffLe.mul_X {R : Type*} [Semiring R] [Preorder R] {p q : Polynomial R}
    (hpq : p.CoeffLe q) : (Polynomial.X * p).CoeffLe (Polynomial.X * q) := fun k ↦ by
  cases k with
  | zero => simp
  | succ n => rw [Polynomial.coeff_X_mul, Polynomial.coeff_X_mul]; exact hpq n

/-- Finite summation preserves `Polynomial.CoeffLe`. -/
theorem CoeffLe.sum {ι R : Type*} [Semiring R] [Preorder R] [IsOrderedAddMonoid R]
    {s : Finset ι} {f g : ι → Polynomial R} (h : ∀ i ∈ s, (f i).CoeffLe (g i)) :
    (∑ i ∈ s, f i).CoeffLe (∑ i ∈ s, g i) := fun k ↦ by
  rw [Polynomial.finsetSum_coeff, Polynomial.finsetSum_coeff]
  exact Finset.sum_le_sum fun i hi ↦ h i hi k

/-- Positive and negative witnesses for `Polynomial.CoeffLe` over any nontrivial partially ordered
semiring satisfying `0 ≤ 1`: `(0 : Polynomial R).CoeffLe 1` holds whereas
`¬ (1 : Polynomial R).CoeffLe 0`. -/
theorem exists_coeffLe_and_not_coeffLe {R : Type*} [Semiring R] [PartialOrder R]
    [ZeroLEOneClass R] [Nontrivial R] :
    ∃ p q : Polynomial R, p.CoeffLe q ∧ ¬ q.CoeffLe p := by
  refine ⟨0, 1, fun k ↦ ?_, fun h ↦ ?_⟩
  · cases k with | zero => simp [zero_le_one] | succ n => simp [Polynomial.coeff_one]
  · have h0 := h 0
    simp only [AddMonoidAlgebra.coeff_one_zero, Polynomial.coeff_zero] at h0
    exact one_ne_zero (le_antisymm h0 zero_le_one)

end Polynomial

namespace BasePolymatroid

/-! ### 2. Small-Ground Evaluations and Linear / Sub-Top Degree Coefficients -/

section LinearCoefficients
variable {α : Type*}

/-- Linear coefficient of `(empty α).interiorPoly` vanishes. -/
theorem coeff_one_empty_interiorPoly : (empty α).interiorPoly.coeff 1 = 0 := by
  simp [Polynomial.coeff_one]

/-- Linear coefficient of `(empty α).exteriorPoly` vanishes. -/
theorem coeff_one_empty_exteriorPoly : (empty α).exteriorPoly.coeff 1 = 0 := by
  simp [Polynomial.coeff_one]

/-- When `P.E = ∅`, the linear coefficient of `P.interiorPoly` vanishes. -/
theorem coeff_one_interiorPoly_of_E_eq_empty {P : BasePolymatroid α} (hE : P.E = ∅) :
    P.interiorPoly.coeff 1 = 0 := by
  rw [P.interiorPoly_of_E_eq_empty hE]; simp [Polynomial.coeff_one]

/-- When `P.E = ∅`, the linear coefficient of `P.exteriorPoly` vanishes. -/
theorem coeff_one_exteriorPoly_of_E_eq_empty {P : BasePolymatroid α} (hE : P.E = ∅) :
    P.exteriorPoly.coeff 1 = 0 := by
  rw [P.exteriorPoly_of_E_eq_empty hE]; simp [Polynomial.coeff_one]

/-- Whenever `P.E.card ≤ 1`, `P.interiorPoly = 1`. -/
theorem interiorPoly_eq_one_of_card_le_one {P : BasePolymatroid α} (hcard : P.E.card ≤ 1) :
    P.interiorPoly = 1 := by
  have hd : P.interiorPoly.natDegree = 0 := by have := P.natDegree_interiorPoly_le; omega
  rw [Polynomial.eq_C_of_natDegree_eq_zero hd, P.coeff_zero_interiorPoly, map_one]

/-- Whenever `P.E.card ≤ 1`, `P.exteriorPoly = 1`. -/
theorem exteriorPoly_eq_one_of_card_le_one {P : BasePolymatroid α} (hcard : P.E.card ≤ 1) :
    P.exteriorPoly = 1 := by
  rw [← neg_interiorPoly]; exact interiorPoly_eq_one_of_card_le_one (by simpa using hcard)

/-- Whenever `P.E.card = 1`, `P.tuttePoly = X 0 + X 1 - 1`. -/
theorem tuttePoly_of_card_eq_one {P : BasePolymatroid α} (hcard : P.E.card = 1) :
    P.tuttePoly = MvPolynomial.X 0 + MvPolynomial.X 1 - 1 := by
  classical
  obtain ⟨t, htE⟩ := Finset.card_eq_one.mp hcard
  have ht : t ∈ P.E := htE ▸ Finset.mem_singleton_self t
  have hdeg : P.maxCoord t = P.minCoord t := by
    rw [maxCoord_def, minCoord_eq, htE, Finset.erase_singleton, P.rk_empty, sub_zero]
  have hdelE : (P.delete {t}).E = ∅ := by rw [delete_E, htE, Finset.sdiff_self]
  rw [tuttePoly_eq_mul_delete_of_maxCoord_eq_minCoord ht hdeg,
    tuttePoly_of_E_eq_empty hdelE, mul_one]

private lemma coeff_one_interiorPoly_aux :
    ∀ (n : ℕ) {P : BasePolymatroid α}, P.E.card = n → P.E.Nonempty →
      P.interiorPoly.coeff 1 = (∑ e ∈ P.E, P.rk {e}) - P.rk P.E
  | 0, _, hcard, hE => by simp [Finset.card_eq_zero.mp hcard] at hE
  | 1, P, hcard, _ => by
    obtain ⟨t, htE⟩ := Finset.card_eq_one.mp hcard
    rw [P.interiorPoly_eq_one_of_card_le_one hcard.le, htE, Finset.sum_singleton, sub_self]
    simp [Polynomial.coeff_one]
  | m + 2, P, hcard, hE => by
    classical
    obtain ⟨t, ht⟩ := hE
    have hdelE : (P.delete {t}).E = P.E.erase t := by
      rw [delete_E, Finset.sdiff_singleton_eq_erase]
    have hcard_del : (P.delete {t}).E.card = m + 1 := by
      rw [hdelE, Finset.card_erase_of_mem ht]; omega
    have hih := coeff_one_interiorPoly_aux (m + 1) hcard_del (Finset.card_pos.mp (by omega))
    have hsum_rk : ∑ e ∈ (P.delete {t}).E, (P.delete {t}).rk {e} =
        ∑ e ∈ P.E.erase t, P.rk {e} := by
      rw [hdelE]
      exact Finset.sum_congr rfl fun e he ↦
        P.delete_rk_of_subset {t} (Finset.singleton_subset_iff.mpr (hdelE ▸ he))
    have hrk_del : (P.delete {t}).rk (P.delete {t}).E = P.rk (P.E.erase t) := by
      rw [P.delete_rk_of_subset {t} Finset.Subset.rfl, hdelE]
    rw [hsum_rk, hrk_del] at hih
    have hrec := congrArg (fun p : Polynomial ℤ ↦ p.coeff (0 + 1))
      (P.interiorPoly_eq_delete_add_sum ht)
    rw [Polynomial.coeff_add, Polynomial.coeff_X_mul, Polynomial.finsetSum_coeff] at hrec
    simp only [coeff_zero_interiorPoly, Finset.sum_const, Finset.card_attach, nsmul_eq_mul,
      mul_one, Int.card_Ioc, Int.toNat_sub_of_le (P.minCoord_le_maxCoord ht)] at hrec
    change P.interiorPoly.coeff 1 =
      (P.delete {t}).interiorPoly.coeff 1 + (P.maxCoord t - P.minCoord t) at hrec
    rw [hrec, hih, maxCoord_def, minCoord_eq]
    have hsplit := Finset.add_sum_erase P.E (fun e ↦ P.rk {e}) ht
    omega

/-- Linear coefficient of `P.interiorPoly` on a nonempty ground set:
`[x^1] I_P(x) = (∑ e ∈ P.E, P.rk {e}) - P.rk P.E`. -/
theorem coeff_one_interiorPoly {P : BasePolymatroid α} (hE : P.E.Nonempty) :
    P.interiorPoly.coeff 1 = (∑ e ∈ P.E, P.rk {e}) - P.rk P.E :=
  coeff_one_interiorPoly_aux P.E.card rfl hE

/-- `maxCoord` form of the linear coefficient of `P.interiorPoly` on a nonempty ground set. -/
theorem coeff_one_interiorPoly_eq_sum_maxCoord {P : BasePolymatroid α} (hE : P.E.Nonempty) :
    P.interiorPoly.coeff 1 = (∑ e ∈ P.E, P.maxCoord e) - P.rk P.E :=
  coeff_one_interiorPoly hE

/-- `[DecidableEq α]`-free `minCoord` formula for the linear coefficient of `P.exteriorPoly` on a
nonempty ground set: `[y^1] X_P(y) = P.rk P.E - ∑ e ∈ P.E, P.minCoord e`. -/
theorem coeff_one_exteriorPoly_eq_rk_sub_sum_minCoord {P : BasePolymatroid α} (hE : P.E.Nonempty) :
    P.exteriorPoly.coeff 1 = P.rk P.E - ∑ e ∈ P.E, P.minCoord e := by
  rw [← neg_interiorPoly, coeff_one_interiorPoly (by simpa using hE), neg_E]
  have hsum : ∑ e ∈ P.E, (-P).rk {e} = -∑ e ∈ P.E, P.minCoord e := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun e _ ↦ by rw [← maxCoord_def, neg_maxCoord]
  have hrkE : (-P).rk P.E = -P.rk P.E := by
    classical rw [neg_rk, Finset.sdiff_self, P.rk_empty, zero_sub]
  rw [hsum, hrkE]; ring

/-- `[DecidableEq α]`-free deletion-rank formula for the linear coefficient of `P.exteriorPoly` on
a nonempty ground set:
`[y^1] X_P(y) = (∑ e ∈ P.E, (P.delete {e}).rk (P.delete {e}).E) - (|P.E| - 1) * P.rk P.E`. -/
theorem coeff_one_exteriorPoly_delete {P : BasePolymatroid α} (hE : P.E.Nonempty) :
    P.exteriorPoly.coeff 1 =
      (∑ e ∈ P.E, (P.delete {e}).rk (P.delete {e}).E) - ((P.E.card : ℤ) - 1) * P.rk P.E := by
  classical
  rw [coeff_one_exteriorPoly_eq_rk_sub_sum_minCoord hE]
  have hmin : ∑ e ∈ P.E, P.minCoord e =
      (P.E.card : ℤ) * P.rk P.E - ∑ e ∈ P.E, (P.delete {e}).rk (P.delete {e}).E := by
    have hcongr : ∑ e ∈ P.E, P.minCoord e =
        ∑ e ∈ P.E, (P.rk P.E - (P.delete {e}).rk (P.delete {e}).E) :=
      Finset.sum_congr rfl fun e _ ↦ by
        rw [minCoord_eq, P.delete_rk_of_subset {e} Finset.Subset.rfl, delete_E,
          Finset.sdiff_singleton_eq_erase]
    rw [hcongr, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  rw [hmin]; ring

/-- Linear coefficient of `P.exteriorPoly` on a nonempty ground set:
`[y^1] X_P(y) = (∑ e ∈ P.E, P.rk (P.E \ {e})) - (|P.E| - 1) * P.rk P.E`. -/
theorem coeff_one_exteriorPoly [DecidableEq α] {P : BasePolymatroid α} (hE : P.E.Nonempty) :
    P.exteriorPoly.coeff 1 =
      (∑ e ∈ P.E, P.rk (P.E \ {e})) - ((P.E.card : ℤ) - 1) * P.rk P.E := by
  rw [coeff_one_exteriorPoly_delete hE]
  refine congrArg (· - ((P.E.card : ℤ) - 1) * P.rk P.E) (Finset.sum_congr rfl fun e _ ↦ ?_)
  rw [P.delete_rk_of_subset {e} Finset.Subset.rfl, delete_E]

/-- Sub-top degree coefficient of `𝒯_P(X, 1)` on a nonempty ground set:
`[X^{|P.E| - 1}] 𝒯_P(X, 1) = [X^1] I_P(X)`. -/
theorem coeff_card_sub_one_aeval_X_one_tuttePoly {P : BasePolymatroid α} (hE : P.E.Nonempty) :
    (MvPolynomial.aeval ![Polynomial.X, (1 : Polynomial ℤ)] P.tuttePoly).coeff (P.E.card - 1) =
      P.interiorPoly.coeff 1 :=
  P.coeff_aeval_X_one_tuttePoly (Finset.one_le_card.mpr hE)

/-- Sub-top degree coefficient of `𝒯_P(1, X)` on a nonempty ground set:
`[X^{|P.E| - 1}] 𝒯_P(1, X) = [X^1] X_P(X)`. -/
theorem coeff_card_sub_one_aeval_one_X_tuttePoly {P : BasePolymatroid α} (hE : P.E.Nonempty) :
    (MvPolynomial.aeval ![(1 : Polynomial ℤ), Polynomial.X] P.tuttePoly).coeff (P.E.card - 1) =
      P.exteriorPoly.coeff 1 :=
  P.coeff_aeval_one_X_tuttePoly (Finset.one_le_card.mpr hE)

end LinearCoefficients

/-! ### 3. Upper Coordinate Truncations and Containment Monotonicity -/

section ContainmentMonotonicity
variable {α : Type*}

@[instance_reducible]
private noncomputable def baseOrder (γ : Type*) : LinearOrder γ :=
  @linearOrderOfSTO γ WellOrderingRel inferInstance (Classical.decRel _)

private noncomputable def botAtEmbed (t : α) (x : α) : WithBot α :=
  @ite (WithBot α) (x = t) (Classical.dec _) ⊥ (WithBot.some x)

private lemma botAtEmbed_injective (t : α) : Function.Injective (botAtEmbed t) := fun x y h ↦ by
  classical
  have hx_eq : ∀ z, botAtEmbed t z = if z = t then (⊥ : WithBot α) else (z : WithBot α) :=
    fun z ↦ by dsimp [botAtEmbed]
  rw [hx_eq x, hx_eq y] at h
  by_cases hx : x = t <;> by_cases hy : y = t
  · exact hx.trans hy.symm
  · simp [hx, hy] at h
  · simp [hx, hy] at h
  · simpa [hx, hy] using h

@[instance_reducible]
private noncomputable def botAtOrder (α : Type*) (t : α) : LinearOrder α :=
  @LinearOrder.lift' α (WithBot α) (@WithBot.linearOrder α (baseOrder α))
    (botAtEmbed t) (botAtEmbed_injective t)

private lemma botAtOrder_ne_of_lt {t u v : α}
    (hlt : @LT.lt α (botAtOrder α t).toLT u v) : v ≠ t := fun hvt ↦ by
  subst hvt
  let _ : LinearOrder α := baseOrder α
  have hlt' : (botAtEmbed v u : WithBot α) < botAtEmbed v v := hlt
  have hv_bot : botAtEmbed v v = ⊥ := by simp [botAtEmbed]
  rw [hv_bot] at hlt'
  exact WithBot.not_lt_bot _ hlt'

/-- Restricting integer bases by an upper bound `a t ≤ c` (`c ≥ P.minCoord t`) preserves
Herzog–Hibi's base polymatroid axioms (`IsBasePolymatroidSet`). -/
theorem isBasePolymatroidSet_upperCoordTruncate {P : BasePolymatroid α} {t : α} (ht : t ∈ P.E)
    {c : ℤ} (hc : P.minCoord t ≤ c) :
    IsBasePolymatroidSet P.E
      (@Finset.filter (α → ℤ) (fun a ↦ a t ≤ c) (Classical.decPred _) P.basesFinset) := by
  classical
  have hflt : @Finset.filter (α → ℤ) (fun a ↦ a t ≤ c) (Classical.decPred _) P.basesFinset =
      P.basesFinset.filter (fun a ↦ a t ≤ c) := by congr
  rw [hflt]
  have hHP := P.isBasePolymatroidSet_basesFinset
  obtain ⟨a₀, ha₀, ha₀t⟩ :=
    (P.exists_isBase_apply_eq_iff_mem_coordRange ht (P.minCoord t)).mpr
      (P.minCoord_mem_coordRange ht)
  refine ⟨⟨a₀, Finset.mem_filter.mpr ⟨ha₀, ha₀t.trans_le hc⟩⟩,
    fun a ha ↦ hHP.support a (Finset.mem_filter.mp ha).1,
    fun a ha b hb ↦ hHP.sum_eq a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1,
    fun a ha b hb i hi hbi ↦ ?_⟩
  obtain ⟨haP, hat⟩ := Finset.mem_filter.mp ha
  obtain ⟨hbP, hbt⟩ := Finset.mem_filter.mp hb
  obtain ⟨u, huE, hau, ha'P, hb'P⟩ := hHP.exchange a haP b hbP i hi hbi
  refine ⟨u, huE, hau, Finset.mem_filter.mpr ⟨ha'P, ?_⟩, Finset.mem_filter.mpr ⟨hb'P, ?_⟩⟩
  · rw [elemStep_apply]
    by_cases hti : t = i <;> by_cases htu : t = u <;> simp_all <;> omega
  · rw [elemStep_apply]
    by_cases hti : t = i <;> by_cases htu : t = u <;> simp_all <;> omega

/-- Upper coordinate truncation `P^t_{≤ c} = {a ∈ P | a t ≤ c}` on ground set `P.E` for `t ∈ P.E`
and `P.minCoord t ≤ c`. -/
noncomputable def upperCoordTruncate (P : BasePolymatroid α) {t : α} (ht : t ∈ P.E) {c : ℤ}
    (hc : P.minCoord t ≤ c) : BasePolymatroid α :=
  ofBaseSet P.E (@Finset.filter (α → ℤ) (fun a ↦ a t ≤ c) (Classical.decPred _) P.basesFinset)
    (isBasePolymatroidSet_upperCoordTruncate ht hc)

/-- Definitional expansion of `BasePolymatroid.upperCoordTruncate`. -/
theorem upperCoordTruncate_def (P : BasePolymatroid α) {t : α} (ht : t ∈ P.E) {c : ℤ}
    (hc : P.minCoord t ≤ c) :
    P.upperCoordTruncate ht hc =
      ofBaseSet P.E
        (@Finset.filter (α → ℤ) (fun a ↦ a t ≤ c) (Classical.decPred _) P.basesFinset)
        (isBasePolymatroidSet_upperCoordTruncate ht hc) := rfl

/-- Ground set of `P.upperCoordTruncate ht hc`. -/
@[simp, grind =] theorem upperCoordTruncate_E (P : BasePolymatroid α) {t : α} (ht : t ∈ P.E)
    {c : ℤ} (hc : P.minCoord t ≤ c) :
    (P.upperCoordTruncate ht hc).E = P.E := rfl

/-- Base characterization for `P.upperCoordTruncate ht hc`. -/
@[simp, grind =] theorem isBase_upperCoordTruncate_iff {P : BasePolymatroid α} {t : α}
    (ht : t ∈ P.E) {c : ℤ} (hc : P.minCoord t ≤ c) {a : α → ℤ} :
    (P.upperCoordTruncate ht hc).IsBase a ↔ P.IsBase a ∧ a t ≤ c := by
  rw [← mem_basesFinset_iff, upperCoordTruncate_def, ofBaseSet_basesFinset,
    @Finset.mem_filter _ _ (Classical.decPred _), mem_basesFinset_iff]

/-- Integer base finset of `P.upperCoordTruncate ht hc`. -/
theorem upperCoordTruncate_basesFinset (P : BasePolymatroid α) {t : α} (ht : t ∈ P.E) {c : ℤ}
    (hc : P.minCoord t ≤ c) :
    (P.upperCoordTruncate ht hc).basesFinset = P.basesFinset.filter (fun a ↦ a t ≤ c) := by
  ext a; simp

/-- Integer bases of `P.upperCoordTruncate ht hc` form a subset of `P.basesFinset`. -/
theorem upperCoordTruncate_basesFinset_subset (P : BasePolymatroid α) {t : α} (ht : t ∈ P.E)
    {c : ℤ} (hc : P.minCoord t ≤ c) :
    (P.upperCoordTruncate ht hc).basesFinset ⊆ P.basesFinset := by
  rw [upperCoordTruncate_basesFinset]; exact Finset.filter_subset _ _

/-- When `c ≤ P.maxCoord t`, the upper coordinate bound of `P.upperCoordTruncate ht hc` at `t`
equals `c`. -/
theorem upperCoordTruncate_maxCoord_of_le (P : BasePolymatroid α) {t : α} (ht : t ∈ P.E) {c : ℤ}
    (hc : P.minCoord t ≤ c) (hc_le : c ≤ P.maxCoord t) :
    (P.upperCoordTruncate ht hc).maxCoord t = c := by
  refine le_antisymm ?_ ?_
  · obtain ⟨a, ha, htA⟩ := (P.upperCoordTruncate ht hc).exists_isBase_isTight
      (Finset.singleton_subset_iff.mpr (by simpa using ht))
    have haU := (isBase_upperCoordTruncate_iff ht hc).mp (mem_basesFinset_iff.mp ha)
    have hsum := htA.2; rw [Finset.sum_singleton] at hsum
    rw [maxCoord_def, ← hsum]; exact haU.2
  · obtain ⟨a, ha, hat⟩ := (P.exists_isBase_apply_eq_iff_mem_coordRange ht c).mpr
      (mem_coordRange_iff.mpr ⟨hc, hc_le⟩)
    have haU : (P.upperCoordTruncate ht hc).IsBase a :=
      (isBase_upperCoordTruncate_iff ht hc).mpr ⟨mem_basesFinset_iff.mp ha, hat.le⟩
    exact hat ▸ haU.le_maxCoord t

/-- Upper coordinate truncation decreases `exteriorPoly` coefficientwise. -/
theorem coeff_exteriorPoly_upperCoordTruncate_le (P : BasePolymatroid α) {t : α} (ht : t ∈ P.E)
    {c : ℤ} (hc : P.minCoord t ≤ c) (k : ℕ) :
    (P.upperCoordTruncate ht hc).exteriorPoly.coeff k ≤ P.exteriorPoly.coeff k := by
    let l := botAtOrder α t
    let P'' := P.upperCoordTruncate ht hc
    have hex_eq : ∀ b ∈ P''.basesFinset, @extInact α l P'' b = @extInact α l P b := fun b hb ↦ by
      obtain ⟨_, hbt⟩ := (isBase_upperCoordTruncate_iff ht hc).mp (mem_basesFinset_iff.mp hb)
      have hact : @extActFinset α l P'' b = @extActFinset α l P b := by
        ext i; simp only [@mem_extActFinset_iff α l, @isExternallyActive_iff α l]
        change (i ∈ P.E ∧ _) ↔ (i ∈ P.E ∧ _)
        refine and_congr_right fun _ ↦ forall₂_congr fun j _ ↦ forall_congr' fun hji ↦ not_congr ?_
        have hit : i ≠ t := botAtOrder_ne_of_lt hji
        rw [isBase_upperCoordTruncate_iff ht hc]; refine ⟨fun h ↦ h.1, fun hstep ↦ ⟨hstep, ?_⟩⟩
        rw [elemStep_apply]
        rcases eq_or_ne t j with rfl | htj
        · simp [hit.symm]; omega
        · simp [htj, hit.symm]; omega
      rw [@extInact_def α l, @extInact_def α l, upperCoordTruncate_E, @extAct_def α l,
        @extAct_def α l, hact]
    rw [@exteriorPoly_eq_exteriorPolyOrd α l P'', @exteriorPoly_eq_exteriorPolyOrd α l P,
      @exteriorPolyOrd_def α l, @exteriorPolyOrd_def α l, Polynomial.finsetSum_coeff,
      Polynomial.finsetSum_coeff]
    calc
      ∑ b ∈ P''.basesFinset, (Polynomial.X ^ @extInact α l P'' b : Polynomial ℤ).coeff k
        = ∑ b ∈ P''.basesFinset, (Polynomial.X ^ @extInact α l P b : Polynomial ℤ).coeff k :=
          Finset.sum_congr rfl fun b hb ↦ by rw [hex_eq b hb]
      _ ≤ ∑ b ∈ P.basesFinset, (Polynomial.X ^ @extInact α l P b : Polynomial ℤ).coeff k :=
          Finset.sum_le_sum_of_subset_of_nonneg (P.upperCoordTruncate_basesFinset_subset ht hc)
            fun b _ _ ↦ by rw [Polynomial.coeff_X_pow]; split_ifs <;> omega

/-- `Polynomial.CoeffLe` form of upper-coordinate-truncation monotonicity for `exteriorPoly`. -/
theorem exteriorPoly_upperCoordTruncate_coeffLe (P : BasePolymatroid α) {t : α} (ht : t ∈ P.E)
    {c : ℤ} (hc : P.minCoord t ≤ c) :
    (P.upperCoordTruncate ht hc).exteriorPoly.CoeffLe P.exteriorPoly :=
  Polynomial.coeffLe_iff.mpr (coeff_exteriorPoly_upperCoordTruncate_le P ht hc)

private lemma exteriorPoly_coeffLe_aux :
    ∀ (n : ℕ) {P' P : BasePolymatroid α}, P.E.card = n → P'.E = P.E →
      P'.basesFinset ⊆ P.basesFinset → P'.exteriorPoly.CoeffLe P.exteriorPoly
  | 0, P', P, hcard, hE, _ => by
    have hcard' : P'.E.card ≤ 1 := by rw [hE, hcard]; omega
    rw [P'.exteriorPoly_eq_one_of_card_le_one hcard',
      P.exteriorPoly_eq_one_of_card_le_one (by omega)]
  | m + 1, P', P, hcard, hE, hsub => by
    classical
    obtain ⟨t, ht⟩ : P.E.Nonempty := Finset.card_pos.mp (by omega)
    have ht' : t ∈ P'.E := hE ▸ ht
    obtain ⟨hrkE, hrk_le⟩ := (basesFinset_subset_iff hE).mp hsub
    have hmin_le : P.minCoord t ≤ P'.minCoord t := by
      rw [minCoord_eq, minCoord_eq, hE, hrkE]
      have her := hrk_le (P.E.erase t) (Finset.erase_subset t P.E); omega
    have hc_ge : P.minCoord t ≤ P'.maxCoord t := hmin_le.trans (P'.minCoord_le_maxCoord ht')
    have hc_le : P'.maxCoord t ≤ P.maxCoord t := hrk_le {t} (Finset.singleton_subset_iff.mpr ht)
    have hstep : ∀ {Q : BasePolymatroid α}, Q.E = P.E → P'.basesFinset ⊆ Q.basesFinset →
        Q.maxCoord t = P'.maxCoord t → P'.exteriorPoly.CoeffLe Q.exteriorPoly :=
      fun {Q} hEQ hsubQ hmaxQ ↦ by
        have htQ : t ∈ Q.E := hEQ.symm ▸ ht
        obtain ⟨hrkEQ, hrk_leQ⟩ := (basesFinset_subset_iff (hE.trans hEQ.symm)).mp hsubQ
        have hmin_leQ : Q.minCoord t ≤ P'.minCoord t := by
          rw [minCoord_eq, minCoord_eq, hE, ← hEQ, hrkEQ]
          have her := hrk_leQ (Q.E.erase t) (Finset.erase_subset t Q.E); omega
        have hcon_E : (P'.contract {t}).E = (Q.contract {t}).E := by
          rw [contract_E, contract_E, hE, hEQ]
        have hcon_card : (Q.contract {t}).E.card = m := by
          rw [contract_E, hEQ, Finset.sdiff_singleton_eq_erase, Finset.card_erase_of_mem ht]; omega
        have hcon_sub : (P'.contract {t}).basesFinset ⊆ (Q.contract {t}).basesFinset :=
          fun b hb ↦ by
            rw [mem_basesFinset_iff, isBase_contract_singleton_iff ht'] at hb
            rw [mem_basesFinset_iff, isBase_contract_singleton_iff htQ, hmaxQ]
            exact ⟨hb.1, mem_basesFinset_iff.mp (hsubQ (mem_basesFinset_iff.mpr hb.2))⟩
        have hcon_le := exteriorPoly_coeffLe_aux m hcon_card hcon_E hcon_sub
        have hIco_sub : Finset.Ico (P'.minCoord t) (P'.maxCoord t) ⊆
            Finset.Ico (Q.minCoord t) (Q.maxCoord t) := fun j hj ↦ by
          rw [Finset.mem_Ico] at hj ⊢; exact ⟨hmin_leQ.trans hj.1, hj.2.trans_le hmaxQ.symm.le⟩
        let emb : {j // j ∈ Finset.Ico (P'.minCoord t) (P'.maxCoord t)} ↪
            {j // j ∈ Finset.Ico (Q.minCoord t) (Q.maxCoord t)} :=
          ⟨fun x ↦ ⟨x.val, hIco_sub x.property⟩, fun a b h ↦ Subtype.ext (Subtype.mk.inj h)⟩
        have hsum_le :
            (∑ j ∈ (Finset.Ico (P'.minCoord t) (P'.maxCoord t)).attach,
              (P'.eraseSlice ht' (P'.mem_coordRange_of_mem_Ico j.property)).exteriorPoly).CoeffLe
            (∑ j ∈ (Finset.Ico (Q.minCoord t) (Q.maxCoord t)).attach,
              (Q.eraseSlice htQ (Q.mem_coordRange_of_mem_Ico j.property)).exteriorPoly) :=
          Polynomial.coeffLe_iff.mpr fun k ↦ by
            rw [Polynomial.finsetSum_coeff, Polynomial.finsetSum_coeff]
            let fQ : {j // j ∈ Finset.Ico (Q.minCoord t) (Q.maxCoord t)} → ℤ := fun y ↦
              (Q.eraseSlice htQ (Q.mem_coordRange_of_mem_Ico y.property)).exteriorPoly.coeff k
            calc
              ∑ j ∈ (Finset.Ico (P'.minCoord t) (P'.maxCoord t)).attach,
                  (P'.eraseSlice ht' (P'.mem_coordRange_of_mem_Ico j.property)).exteriorPoly.coeff k
                ≤ ∑ j ∈ (Finset.Ico (P'.minCoord t) (P'.maxCoord t)).attach, fQ (emb j) := by
                  refine Finset.sum_le_sum fun j _ ↦ ?_
                  have hj' : j.val ∈ P'.coordRange t := P'.mem_coordRange_of_mem_Ico j.property
                  have hjQ : j.val ∈ Q.coordRange t := Q.mem_coordRange_of_mem_Ico (emb j).property
                  have her_E : (P'.eraseSlice ht' hj').E = (Q.eraseSlice htQ hjQ).E := by
                    rw [eraseSlice_E, eraseSlice_E, hE, hEQ]
                  have her_card : (Q.eraseSlice htQ hjQ).E.card = m := by
                    rw [eraseSlice_E, hEQ, Finset.card_erase_of_mem ht]; omega
                  have her_sub : (P'.eraseSlice ht' hj').basesFinset ⊆
                      (Q.eraseSlice htQ hjQ).basesFinset := fun b hb ↦ by
                    rw [mem_basesFinset_iff, isBase_eraseSlice_iff ht' hj'] at hb
                    rw [mem_basesFinset_iff, isBase_eraseSlice_iff htQ hjQ]
                    exact ⟨hb.1, mem_basesFinset_iff.mp (hsubQ (mem_basesFinset_iff.mpr hb.2))⟩
                  exact Polynomial.coeffLe_iff.mp
                    (exteriorPoly_coeffLe_aux m her_card her_E her_sub) k
              _ = ∑ y ∈ ((Finset.Ico (P'.minCoord t) (P'.maxCoord t)).attach).map emb, fQ y :=
                  (Finset.sum_map _ emb fQ).symm
              _ ≤ ∑ y ∈ (Finset.Ico (Q.minCoord t) (Q.maxCoord t)).attach, fQ y :=
                  Finset.sum_le_sum_of_subset_of_nonneg (fun _ _ ↦ Finset.mem_attach _ _)
                    fun _ _ _ ↦ coeff_exteriorPoly_nonneg _ k
        rw [P'.exteriorPoly_eq_contract_add_sum ht', Q.exteriorPoly_eq_contract_add_sum htQ]
        exact hcon_le.add hsum_le.mul_X
    have hsub'' : P'.basesFinset ⊆ (P.upperCoordTruncate ht hc_ge).basesFinset := fun a ha ↦ by
      rw [mem_basesFinset_iff, isBase_upperCoordTruncate_iff ht hc_ge]
      exact ⟨mem_basesFinset_iff.mp (hsub ha), (mem_basesFinset_iff.mp ha).le_maxCoord t⟩
    exact (hstep (P.upperCoordTruncate_E ht hc_ge) hsub''
      (P.upperCoordTruncate_maxCoord_of_le ht hc_ge hc_le)).trans
        (P.exteriorPoly_upperCoordTruncate_coeffLe ht hc_ge)

/-- Containment monotonicity of `exteriorPoly` in `Polynomial.CoeffLe` form: if `P'.E = P.E` and
`P'.basesFinset ⊆ P.basesFinset`, then `P'.exteriorPoly.CoeffLe P.exteriorPoly`. -/
theorem exteriorPoly_coeffLe_of_basesFinset_subset {P' P : BasePolymatroid α} (hE : P'.E = P.E)
    (hsub : P'.basesFinset ⊆ P.basesFinset) :
    P'.exteriorPoly.CoeffLe P.exteriorPoly :=
  exteriorPoly_coeffLe_aux P.E.card rfl hE hsub

/-- Containment monotonicity of `exteriorPoly`: if `P'.E = P.E` and
`P'.basesFinset ⊆ P.basesFinset`, then `P'.exteriorPoly.coeff k ≤ P.exteriorPoly.coeff k` for all
`k : ℕ`. -/
theorem coeff_exteriorPoly_le_of_basesFinset_subset {P' P : BasePolymatroid α} (hE : P'.E = P.E)
    (hsub : P'.basesFinset ⊆ P.basesFinset) (k : ℕ) :
    P'.exteriorPoly.coeff k ≤ P.exteriorPoly.coeff k :=
  Polynomial.coeffLe_iff.mp (exteriorPoly_coeffLe_of_basesFinset_subset hE hsub) k

/-- Containment monotonicity of `interiorPoly` in `Polynomial.CoeffLe` form: if `P'.E = P.E` and
`P'.basesFinset ⊆ P.basesFinset`, then `P'.interiorPoly.CoeffLe P.interiorPoly`. -/
theorem interiorPoly_coeffLe_of_basesFinset_subset {P' P : BasePolymatroid α} (hE : P'.E = P.E)
    (hsub : P'.basesFinset ⊆ P.basesFinset) :
    P'.interiorPoly.CoeffLe P.interiorPoly := by
  rw [← neg_exteriorPoly P', ← neg_exteriorPoly P]
  refine exteriorPoly_coeffLe_of_basesFinset_subset (by simpa using hE) fun a ha ↦ ?_
  rw [mem_basesFinset_iff, isBase_neg_iff] at ha ⊢
  exact mem_basesFinset_iff.mp (hsub (mem_basesFinset_iff.mpr ha))

/-- Containment monotonicity of `interiorPoly`: if `P'.E = P.E` and
`P'.basesFinset ⊆ P.basesFinset`, then `P'.interiorPoly.coeff k ≤ P.interiorPoly.coeff k` for all
`k : ℕ`. -/
theorem coeff_interiorPoly_le_of_basesFinset_subset {P' P : BasePolymatroid α} (hE : P'.E = P.E)
    (hsub : P'.basesFinset ⊆ P.basesFinset) (k : ℕ) :
    P'.interiorPoly.coeff k ≤ P.interiorPoly.coeff k :=
  Polynomial.coeffLe_iff.mp (interiorPoly_coeffLe_of_basesFinset_subset hE hsub) k

/-- Upper coordinate truncation decreases `interiorPoly` coefficientwise. -/
theorem coeff_interiorPoly_upperCoordTruncate_le (P : BasePolymatroid α) {t : α} (ht : t ∈ P.E)
    {c : ℤ} (hc : P.minCoord t ≤ c) (k : ℕ) :
    (P.upperCoordTruncate ht hc).interiorPoly.coeff k ≤ P.interiorPoly.coeff k :=
  coeff_interiorPoly_le_of_basesFinset_subset (P.upperCoordTruncate_E ht hc)
    (P.upperCoordTruncate_basesFinset_subset ht hc) k

/-- `Polynomial.CoeffLe` form of upper-coordinate-truncation monotonicity for `interiorPoly`. -/
theorem interiorPoly_upperCoordTruncate_coeffLe (P : BasePolymatroid α) {t : α} (ht : t ∈ P.E)
    {c : ℤ} (hc : P.minCoord t ≤ c) :
    (P.upperCoordTruncate ht hc).interiorPoly.CoeffLe P.interiorPoly :=
  Polynomial.coeffLe_iff.mpr (coeff_interiorPoly_upperCoordTruncate_le P ht hc)

/-- Predicate-implication wrapper for containment monotonicity of `interiorPoly`. -/
theorem coeff_interiorPoly_le_of_isBase_imp {P' P : BasePolymatroid α} (hE : P'.E = P.E)
    (hsub : ∀ a, P'.IsBase a → P.IsBase a) (k : ℕ) :
    P'.interiorPoly.coeff k ≤ P.interiorPoly.coeff k :=
  coeff_interiorPoly_le_of_basesFinset_subset hE
    (fun a ha ↦ mem_basesFinset_iff.mpr (hsub a (mem_basesFinset_iff.mp ha))) k

/-- Predicate-implication wrapper for containment monotonicity of `exteriorPoly`. -/
theorem coeff_exteriorPoly_le_of_isBase_imp {P' P : BasePolymatroid α} (hE : P'.E = P.E)
    (hsub : ∀ a, P'.IsBase a → P.IsBase a) (k : ℕ) :
    P'.exteriorPoly.coeff k ≤ P.exteriorPoly.coeff k :=
  coeff_exteriorPoly_le_of_basesFinset_subset hE
    (fun a ha ↦ mem_basesFinset_iff.mpr (hsub a (mem_basesFinset_iff.mp ha))) k

/-- Positive and negative witnesses on `[Nontrivial α]` for `upperCoordTruncate`: truncating
`uniformTop {x, y} 1` at `0` strictly shrinks the base set, while truncating at `1` recovers `P`. -/
theorem exists_upperCoordTruncate_ssubset_and_eq [Nontrivial α] :
    ∃ (P : BasePolymatroid α) (t : α) (ht : t ∈ P.E),
      (P.upperCoordTruncate ht le_rfl).basesFinset ⊂ P.basesFinset ∧
        P.upperCoordTruncate ht (P.minCoord_le_maxCoord ht) = P := by
  classical
  obtain ⟨x, y, hxy⟩ := exists_pair_ne α
  let P := uniformTop ({x, y} : Finset α) 1 zero_le_one
  have hx : x ∈ P.E := by simp [P]
  have hmin0 : P.minCoord x = 0 := by
    have hy_er : y ∈ ({x, y} : Finset α).erase x := by simp [hxy.symm]
    rw [minCoord_eq, show P.E = {x, y} from rfl,
      uniformTop_rk_of_exists zero_le_one ⟨x, by simp, by simp⟩,
      uniformTop_rk_of_exists zero_le_one ⟨y, by simp, hy_er⟩, sub_self]
  refine ⟨P, x, hx, ?_, ?_⟩
  · refine Finset.ssubset_iff_subset_ne.mpr
      ⟨P.upperCoordTruncate_basesFinset_subset hx le_rfl, fun heq ↦ ?_⟩
    have hmax1 : P.maxCoord x = 1 := by simp [P]
    obtain ⟨a, ha, hax⟩ := (P.exists_isBase_apply_eq_iff_mem_coordRange hx 1).mpr
      (mem_coordRange_iff.mpr ⟨by omega, by omega⟩)
    rw [← heq, mem_basesFinset_iff, isBase_upperCoordTruncate_iff hx le_rfl] at ha; omega
  · refine ext_basesFinset (P.upperCoordTruncate_E hx _)
      (Finset.Subset.antisymm (P.upperCoordTruncate_basesFinset_subset hx _) fun a ha ↦ ?_)
    rw [mem_basesFinset_iff, isBase_upperCoordTruncate_iff hx _]
    exact ⟨mem_basesFinset_iff.mp ha, (mem_basesFinset_iff.mp ha).le_maxCoord x⟩

end ContainmentMonotonicity

/-! ### 4. Deletion, Contraction, and Minor Monotonicity -/

section MinorMonotonicity
variable {α : Type*}

private lemma delete_singleton_eq_self_of_notMem {P : BasePolymatroid α} {t : α} (ht : t ∉ P.E) :
    P.delete {t} = P := by
  classical
  have hsdiff : P.E \ {t} = P.E := Finset.sdiff_eq_self_of_disjoint (by simp [ht])
  refine ext (by simp [hsdiff]) fun I hI ↦ ?_
  rw [delete_E, hsdiff] at hI
  rw [delete_rk, Finset.sdiff_eq_self_of_disjoint
    (Finset.disjoint_singleton_right.mpr fun h ↦ ht (hI h))]

/-- Single-element deletion monotonicity for `interiorPoly`. -/
theorem coeff_interiorPoly_delete_singleton_le (P : BasePolymatroid α) (t : α) (k : ℕ) :
    (P.delete {t}).interiorPoly.coeff k ≤ P.interiorPoly.coeff k := by
  by_cases ht : t ∈ P.E
  · rw [← P.slice_minCoord_interiorPoly ht]
    refine coeff_interiorPoly_le_of_basesFinset_subset (slice_E _ ht _) ?_ k
    rw [slice_basesFinset]; exact Finset.filter_subset _ _
  · rw [delete_singleton_eq_self_of_notMem ht]

/-- Single-element deletion monotonicity for `exteriorPoly`. -/
theorem coeff_exteriorPoly_delete_singleton_le (P : BasePolymatroid α) (t : α) (k : ℕ) :
    (P.delete {t}).exteriorPoly.coeff k ≤ P.exteriorPoly.coeff k := by
  by_cases ht : t ∈ P.E
  · rw [← P.slice_minCoord_exteriorPoly ht]
    refine coeff_exteriorPoly_le_of_basesFinset_subset (slice_E _ ht _) ?_ k
    rw [slice_basesFinset]; exact Finset.filter_subset _ _
  · rw [delete_singleton_eq_self_of_notMem ht]

/-- Single-element contraction monotonicity for `interiorPoly`. -/
theorem coeff_interiorPoly_contract_singleton_le (P : BasePolymatroid α) (t : α) (k : ℕ) :
    (P.contract {t}).interiorPoly.coeff k ≤ P.interiorPoly.coeff k := by
  rw [← neg_exteriorPoly (P.contract {t}), neg_contract, ← neg_exteriorPoly P]
  exact coeff_exteriorPoly_delete_singleton_le (-P) t k

/-- Single-element contraction monotonicity for `exteriorPoly`. -/
theorem coeff_exteriorPoly_contract_singleton_le (P : BasePolymatroid α) (t : α) (k : ℕ) :
    (P.contract {t}).exteriorPoly.coeff k ≤ P.exteriorPoly.coeff k := by
  rw [← neg_interiorPoly (P.contract {t}), neg_contract, ← neg_interiorPoly P]
  exact coeff_interiorPoly_delete_singleton_le (-P) t k

/-- Deletion monotonicity for `interiorPoly`: for every `D : Finset α` and `k : ℕ`,
`(P.delete D).interiorPoly.coeff k ≤ P.interiorPoly.coeff k`. -/
theorem coeff_interiorPoly_delete_le (P : BasePolymatroid α) (D : Finset α) (k : ℕ) :
    (P.delete D).interiorPoly.coeff k ≤ P.interiorPoly.coeff k := by
  classical
  induction D using Finset.induction_on with
  | empty => simp
  | insert t s _ ih =>
    rw [Finset.insert_eq t s, Finset.union_comm, ← delete_delete]
    exact (coeff_interiorPoly_delete_singleton_le (P.delete s) t k).trans ih

/-- Deletion monotonicity for `exteriorPoly`: for every `D : Finset α` and `k : ℕ`,
`(P.delete D).exteriorPoly.coeff k ≤ P.exteriorPoly.coeff k`. -/
theorem coeff_exteriorPoly_delete_le (P : BasePolymatroid α) (D : Finset α) (k : ℕ) :
    (P.delete D).exteriorPoly.coeff k ≤ P.exteriorPoly.coeff k := by
  classical
  induction D using Finset.induction_on with
  | empty => simp
  | insert t s _ ih =>
    rw [Finset.insert_eq t s, Finset.union_comm, ← delete_delete]
    exact (coeff_exteriorPoly_delete_singleton_le (P.delete s) t k).trans ih

/-- Contraction monotonicity for `interiorPoly`: for every `D : Finset α` and `k : ℕ`,
`(P.contract D).interiorPoly.coeff k ≤ P.interiorPoly.coeff k`. -/
theorem coeff_interiorPoly_contract_le (P : BasePolymatroid α) (D : Finset α) (k : ℕ) :
    (P.contract D).interiorPoly.coeff k ≤ P.interiorPoly.coeff k := by
  rw [← neg_exteriorPoly (P.contract D), neg_contract, ← neg_exteriorPoly P]
  exact coeff_exteriorPoly_delete_le (-P) D k

/-- Contraction monotonicity for `exteriorPoly`: for every `D : Finset α` and `k : ℕ`,
`(P.contract D).exteriorPoly.coeff k ≤ P.exteriorPoly.coeff k`. -/
theorem coeff_exteriorPoly_contract_le (P : BasePolymatroid α) (D : Finset α) (k : ℕ) :
    (P.contract D).exteriorPoly.coeff k ≤ P.exteriorPoly.coeff k := by
  rw [← neg_interiorPoly (P.contract D), neg_contract, ← neg_interiorPoly P]
  exact coeff_interiorPoly_delete_le (-P) D k

/-- `Polynomial.CoeffLe` form of deletion monotonicity for `interiorPoly`. -/
theorem interiorPoly_delete_coeffLe (P : BasePolymatroid α) (D : Finset α) :
    (P.delete D).interiorPoly.CoeffLe P.interiorPoly :=
  Polynomial.coeffLe_iff.mpr (coeff_interiorPoly_delete_le P D)

/-- `Polynomial.CoeffLe` form of contraction monotonicity for `interiorPoly`. -/
theorem interiorPoly_contract_coeffLe (P : BasePolymatroid α) (D : Finset α) :
    (P.contract D).interiorPoly.CoeffLe P.interiorPoly :=
  Polynomial.coeffLe_iff.mpr (coeff_interiorPoly_contract_le P D)

/-- `Polynomial.CoeffLe` form of deletion monotonicity for `exteriorPoly`. -/
theorem exteriorPoly_delete_coeffLe (P : BasePolymatroid α) (D : Finset α) :
    (P.delete D).exteriorPoly.CoeffLe P.exteriorPoly :=
  Polynomial.coeffLe_iff.mpr (coeff_exteriorPoly_delete_le P D)

/-- `Polynomial.CoeffLe` form of contraction monotonicity for `exteriorPoly`. -/
theorem exteriorPoly_contract_coeffLe (P : BasePolymatroid α) (D : Finset α) :
    (P.contract D).exteriorPoly.CoeffLe P.exteriorPoly :=
  Polynomial.coeffLe_iff.mpr (coeff_exteriorPoly_contract_le P D)

/-- Minor monotonicity for `interiorPoly`: if `P'.IsMinor P`, then
`P'.interiorPoly.coeff k ≤ P.interiorPoly.coeff k` for every `k : ℕ`. -/
theorem IsMinor.coeff_interiorPoly_le {P' P : BasePolymatroid α} (h : P'.IsMinor P) (k : ℕ) :
    P'.interiorPoly.coeff k ≤ P.interiorPoly.coeff k := by
  obtain ⟨C, D, _, _, _, rfl⟩ := h
  exact ((P.delete D).coeff_interiorPoly_contract_le C k).trans (P.coeff_interiorPoly_delete_le D k)

/-- Minor monotonicity for `exteriorPoly`: if `P'.IsMinor P`, then
`P'.exteriorPoly.coeff k ≤ P.exteriorPoly.coeff k` for every `k : ℕ`. -/
theorem IsMinor.coeff_exteriorPoly_le {P' P : BasePolymatroid α} (h : P'.IsMinor P) (k : ℕ) :
    P'.exteriorPoly.coeff k ≤ P.exteriorPoly.coeff k := by
  obtain ⟨C, D, _, _, _, rfl⟩ := h
  exact ((P.delete D).coeff_exteriorPoly_contract_le C k).trans (P.coeff_exteriorPoly_delete_le D k)

/-- `Polynomial.CoeffLe` form of minor monotonicity for `interiorPoly`. -/
theorem IsMinor.interiorPoly_coeffLe {P' P : BasePolymatroid α} (h : P'.IsMinor P) :
    P'.interiorPoly.CoeffLe P.interiorPoly :=
  Polynomial.coeffLe_iff.mpr h.coeff_interiorPoly_le

/-- `Polynomial.CoeffLe` form of minor monotonicity for `exteriorPoly`. -/
theorem IsMinor.exteriorPoly_coeffLe {P' P : BasePolymatroid α} (h : P'.IsMinor P) :
    P'.exteriorPoly.CoeffLe P.exteriorPoly :=
  Polynomial.coeffLe_iff.mpr h.coeff_exteriorPoly_le

end MinorMonotonicity

/-! ### 5. Interpolatory Property (No Internal Zeros) -/

section NoInternalZeros
variable {α : Type*}

private lemma coeff_exteriorPoly_pos_aux :
    ∀ (n : ℕ) {P : BasePolymatroid α}, P.E.card = n →
      ∀ {i k : ℕ}, i ≤ k → 0 < P.exteriorPoly.coeff k → 0 < P.exteriorPoly.coeff i
  | _, P, _, 0, _, _, _ => by simp
  | 0, P, hcard, i + 1, k, _, hk => by
    rw [P.exteriorPoly_of_E_eq_empty (Finset.card_eq_zero.mp hcard), Polynomial.coeff_one] at hk
    split_ifs at hk <;> omega
  | m + 1, P, hcard, i + 1, k + 1, hik, hk => by
    classical
    obtain ⟨t, ht⟩ : P.E.Nonempty := Finset.card_pos.mp (by omega)
    have hrec_k :=
      congrArg (fun p : Polynomial ℤ ↦ p.coeff (k + 1)) (P.exteriorPoly_eq_contract_add_sum ht)
    simp only [Polynomial.coeff_add, Polynomial.coeff_X_mul, Polynomial.finsetSum_coeff] at hrec_k
    have hrec_i :=
      congrArg (fun p : Polynomial ℤ ↦ p.coeff (i + 1)) (P.exteriorPoly_eq_contract_add_sum ht)
    simp only [Polynomial.coeff_add, Polynomial.coeff_X_mul, Polynomial.finsetSum_coeff] at hrec_i
    by_cases hcon : 0 < (P.contract {t}).exteriorPoly.coeff (k + 1)
    · have hcard_con : (P.contract {t}).E.card = m := by
        rw [contract_E, Finset.sdiff_singleton_eq_erase, Finset.card_erase_of_mem ht]; omega
      exact lt_of_lt_of_le (coeff_exteriorPoly_pos_aux m hcard_con hik hcon)
        (P.coeff_exteriorPoly_contract_singleton_le t (i + 1))
    · have hsum_pos : 0 < ∑ j ∈ (Finset.Ico (P.minCoord t) (P.maxCoord t)).attach,
          (P.eraseSlice ht (P.mem_coordRange_of_mem_Ico j.property)).exteriorPoly.coeff k := by
              omega
      obtain ⟨j₀, hj₀_mem, hj₀_pos⟩ :
          ∃ j₀ ∈ (Finset.Ico (P.minCoord t) (P.maxCoord t)).attach,
            0 < (P.eraseSlice ht
                (P.mem_coordRange_of_mem_Ico j₀.property)).exteriorPoly.coeff k := by
        by_contra! hle; have := Finset.sum_nonpos hle; omega
      have hcard_er : (P.eraseSlice ht (P.mem_coordRange_of_mem_Ico j₀.property)).E.card = m := by
        rw [eraseSlice_E, Finset.card_erase_of_mem ht]; omega
      have hpos_er := coeff_exteriorPoly_pos_aux m hcard_er (by omega : i ≤ k) hj₀_pos
      have hle_sum := Finset.single_le_sum
        (f := fun j : {z // z ∈ Finset.Ico (P.minCoord t) (P.maxCoord t)} ↦
          (P.eraseSlice ht (P.mem_coordRange_of_mem_Ico j.property)).exteriorPoly.coeff i)
        (fun _ _ ↦ coeff_exteriorPoly_nonneg _ i) hj₀_mem
      have hcon_nn := coeff_exteriorPoly_nonneg (P.contract {t}) (i + 1); omega

/-- Interpolatory property (no internal zeros) for `exteriorPoly`: if `i ≤ k` and
`0 < P.exteriorPoly.coeff k`, then `0 < P.exteriorPoly.coeff i`. -/
theorem coeff_exteriorPoly_pos_of_le {P : BasePolymatroid α} {i k : ℕ} (hik : i ≤ k)
    (hk : 0 < P.exteriorPoly.coeff k) : 0 < P.exteriorPoly.coeff i :=
  coeff_exteriorPoly_pos_aux P.E.card rfl hik hk

/-- Interpolatory property (no internal zeros) for `interiorPoly`: if `i ≤ k` and
`0 < P.interiorPoly.coeff k`, then `0 < P.interiorPoly.coeff i`. -/
theorem coeff_interiorPoly_pos_of_le {P : BasePolymatroid α} {i k : ℕ} (hik : i ≤ k)
    (hk : 0 < P.interiorPoly.coeff k) : 0 < P.interiorPoly.coeff i := by
  rw [← neg_exteriorPoly] at hk ⊢; exact coeff_exteriorPoly_pos_of_le hik hk

/-- Exact support characterization for `exteriorPoly`: `0 < P.exteriorPoly.coeff i` if and only if
`i ≤ P.exteriorPoly.natDegree`. -/
theorem coeff_exteriorPoly_pos_iff_le_natDegree (P : BasePolymatroid α) (i : ℕ) :
    0 < P.exteriorPoly.coeff i ↔ i ≤ P.exteriorPoly.natDegree := by
  refine ⟨fun hpos ↦ le_of_not_gt fun hgt ↦ ?_, fun hle ↦ ?_⟩
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt] at hpos; exact lt_irrefl 0 hpos
  · have hlead_ne : P.exteriorPoly.coeff P.exteriorPoly.natDegree ≠ 0 := by
      rw [← Polynomial.leadingCoeff, Polynomial.leadingCoeff_ne_zero]; exact P.exteriorPoly_ne_zero
    exact coeff_exteriorPoly_pos_of_le hle
      (lt_of_le_of_ne (P.coeff_exteriorPoly_nonneg _) hlead_ne.symm)

/-- Exact support characterization for `interiorPoly`: `0 < P.interiorPoly.coeff i` if and only if
`i ≤ P.interiorPoly.natDegree`. -/
theorem coeff_interiorPoly_pos_iff_le_natDegree (P : BasePolymatroid α) (i : ℕ) :
    0 < P.interiorPoly.coeff i ↔ i ≤ P.interiorPoly.natDegree := by
  rw [← neg_exteriorPoly, coeff_exteriorPoly_pos_iff_le_natDegree]

end NoInternalZeros

/-! ### 6. Failure of Bivariate Monotonicity for `tuttePoly` -/

section BivariateNonMonotonicity
variable {α : Type*}

private lemma uniformTop_pair_tuttePoly [DecidableEq α] {x y : α} (hxy : x ≠ y) :
    let P := uniformTop ({x, y} : Finset α) 2 (by omega)
    P.tuttePoly =
        (MvPolynomial.X 0 + MvPolynomial.X 1 + 1) * (MvPolynomial.X 0 + MvPolynomial.X 1 - 1) ∧
      (P.delete {x}).tuttePoly = MvPolynomial.X 0 + MvPolynomial.X 1 - 1 := by
  intro P
  have hx : x ∈ P.E := by simp [P]
  have hy_er : y ∈ ({x, y} : Finset α).erase x := by simp [hxy.symm]
  have hmax : P.maxCoord x = 2 := by simp [P]
  have hmin : P.minCoord x = 0 := by
    rw [minCoord_eq, show P.E = {x, y} from rfl,
      uniformTop_rk_of_exists (by omega) ⟨x, by simp, by simp⟩,
      uniformTop_rk_of_exists (by omega) ⟨y, by simp, hy_er⟩, sub_self]
  have hdel_card : (P.delete {x}).E.card = 1 := by
    rw [delete_E, show P.E = {x, y} from rfl, Finset.sdiff_singleton_eq_erase,
      Finset.erase_insert (by simp [hxy])]; simp
  have hcon_card : (P.contract {x}).E.card = 1 := by
    rw [contract_E, show P.E = {x, y} from rfl, Finset.sdiff_singleton_eq_erase,
      Finset.erase_insert (by simp [hxy])]; simp
  have hdel_poly : (P.delete {x}).tuttePoly = MvPolynomial.X 0 + MvPolynomial.X 1 - 1 :=
    tuttePoly_of_card_eq_one hdel_card
  have hcon_poly : (P.contract {x}).tuttePoly = MvPolynomial.X 0 + MvPolynomial.X 1 - 1 :=
    tuttePoly_of_card_eq_one hcon_card
  refine ⟨?_, hdel_poly⟩
  rw [P.tuttePoly_eq_of_minCoord_lt_maxCoord hx (by omega), hdel_poly, hcon_poly]
  have hIoo : Finset.Ioo (P.minCoord x) (P.maxCoord x) = {1} := by
    rw [hmin, hmax]; ext j; simp only [Finset.mem_Ioo, Finset.mem_singleton]; omega
  have hsum : (∑ j ∈ (Finset.Ioo (P.minCoord x) (P.maxCoord x)).attach,
      (P.eraseSlice hx (P.mem_coordRange_of_mem_Ioo j.property)).tuttePoly) =
      MvPolynomial.X 0 + MvPolynomial.X 1 - 1 := by
    have hcongr : ∀ j : {z // z ∈ Finset.Ioo (P.minCoord x) (P.maxCoord x)},
        (P.eraseSlice hx (P.mem_coordRange_of_mem_Ioo j.property)).tuttePoly =
          MvPolynomial.X 0 + MvPolynomial.X 1 - 1 := fun j ↦ by
      refine tuttePoly_of_card_eq_one ?_
      rw [eraseSlice_E, show P.E = {x, y} from rfl, Finset.erase_insert (by simp [hxy])]; simp
    simp_rw [hcongr, Finset.sum_const, Finset.card_attach, hIoo, Finset.card_singleton, one_smul]
  rw [hsum]; ring

/-- Sharp containment counterexample on `[Nontrivial α]`: on a two-element ground set, there exist
`P', P` with `P'.E = P.E` and `P'.basesFinset ⊂ P.basesFinset` whose constant coefficients satisfy
`P.tuttePoly.coeff 0 = -1 < 1 = P'.tuttePoly.coeff 0`. -/
theorem exists_tuttePoly_coeff_zero_neg_one_lt_one [Nontrivial α] :
    ∃ P' P : BasePolymatroid α, P'.E = P.E ∧ P'.basesFinset ⊂ P.basesFinset ∧
      P.tuttePoly.coeff 0 = -1 ∧ P'.tuttePoly.coeff 0 = 1 := by
  classical
  obtain ⟨x, y, hxy⟩ := exists_pair_ne α
  let P := uniformTop ({x, y} : Finset α) 2 (by omega)
  let Q₀ := uniformTop ({x, y} : Finset α) 0 le_rfl
  let P' := Q₀.translate 1
  have hEP : P'.E = P.E := Q₀.translate_E 1
  have hcard2 : ({x, y} : Finset α).card = 2 := Finset.card_pair hxy
  have hsub : P'.basesFinset ⊆ P.basesFinset := by
    rw [basesFinset_subset_iff hEP]
    refine ⟨?_, fun I hI ↦ ?_⟩
    · change (Q₀.translate 1).rk Q₀.E = P.rk {x, y}
      rw [Q₀.translate_rk_of_subset 1 Finset.Subset.rfl]
      have hQ0 : Q₀.rk {x, y} = 0 := uniformTop_rk_of_exists le_rfl ⟨x, by simp, by simp⟩
      have hP2 : P.rk {x, y} = 2 := uniformTop_rk_of_exists (by omega) ⟨x, by simp, by simp⟩
      change Q₀.rk {x, y} + ∑ e ∈ ({x, y} : Finset α), (1 : α → ℤ) e = P.rk {x, y}
      simp [hQ0, hP2, hcard2]
    · rcases I.eq_empty_or_nonempty with rfl | ⟨z, hz⟩
      · simp
      · change (Q₀.translate 1).rk I ≤ P.rk I
        rw [Q₀.translate_rk_of_subset 1 hI]
        have hP2 : P.rk I = 2 := uniformTop_rk_of_exists (by omega) ⟨z, hI hz, hz⟩
        have hQ0 : Q₀.rk I = 0 := uniformTop_rk_of_exists le_rfl ⟨z, hI hz, hz⟩
        have hle : I.card ≤ ({x, y} : Finset α).card := Finset.card_le_card hI
        simp only [hP2, hQ0, Pi.one_apply, Finset.sum_const, nsmul_eq_mul, mul_one]; omega
  have hne : P'.basesFinset ≠ P.basesFinset := fun heq ↦ by
    have hrk := congrArg (fun R : BasePolymatroid α ↦ R.rk {x}) (ext_basesFinset hEP heq)
    have hrkP' : P'.rk {x} = 1 := by
      change (Q₀.translate 1).rk {x} = 1; rw [Q₀.translate_rk_of_subset 1 (by simp [Q₀])]
      have hQ0 : Q₀.rk {x} = 0 := uniformTop_rk_singleton le_rfl (by simp); simp [hQ0]
    have hrkP : P.rk {x} = 2 := uniformTop_rk_singleton (by omega) (by simp); omega
  have hP_poly := (uniformTop_pair_tuttePoly hxy).1
  have hP'_poly : P'.tuttePoly = (MvPolynomial.X 0 + MvPolynomial.X 1 - 1) ^ 2 := by
    have hxQ : x ∈ Q₀.E := by simp [Q₀]
    have hdegQ : Q₀.maxCoord x = Q₀.minCoord x := by
      have hy_er : y ∈ ({x, y} : Finset α).erase x := by simp [hxy.symm]
      rw [maxCoord_def, minCoord_eq, show Q₀.E = {x, y} from rfl,
        uniformTop_rk_singleton le_rfl (by simp),
        uniformTop_rk_of_exists le_rfl ⟨x, by simp, by simp⟩,
        uniformTop_rk_of_exists le_rfl ⟨y, by simp, hy_er⟩]; omega
    have hdelQ : (Q₀.delete {x}).tuttePoly = MvPolynomial.X 0 + MvPolynomial.X 1 - 1 := by
      refine tuttePoly_of_card_eq_one ?_
      rw [delete_E, show Q₀.E = {x, y} from rfl, Finset.sdiff_singleton_eq_erase,
        Finset.erase_insert (by simp [hxy])]; simp
    rw [show P' = Q₀.translate 1 from rfl, translate_tuttePoly,
      tuttePoly_eq_mul_delete_of_maxCoord_eq_minCoord hxQ hdegQ, hdelQ, sq]
  refine ⟨P', P, hEP, Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩, ?_, ?_⟩
  · rw [← MvPolynomial.constantCoeff_eq, hP_poly]; simp
  · rw [← MvPolynomial.constantCoeff_eq, hP'_poly]; simp

/-- Containment monotonicity fails for the bivariate polymatroid Tutte polynomial `tuttePoly`: on
any `[Nontrivial α]`, there exist `P', P` on the same ground set with
`P'.basesFinset ⊆ P.basesFinset` and a monomial `m` such that
`P.tuttePoly.coeff m < P'.tuttePoly.coeff m`. -/
theorem exists_tuttePoly_coeff_lt_of_basesFinset_subset [Nontrivial α] :
    ∃ P' P : BasePolymatroid α, P'.E = P.E ∧ P'.basesFinset ⊆ P.basesFinset ∧
      ∃ m : Fin 2 →₀ ℕ, P.tuttePoly.coeff m < P'.tuttePoly.coeff m := by
  obtain ⟨P', P, hE, hssub, hP0, hP'0⟩ := exists_tuttePoly_coeff_zero_neg_one_lt_one (α := α)
  exact ⟨P', P, hE, hssub.subset, 0, by omega⟩

private lemma mvCoeff_add (p q : MvPolynomial (Fin 2) ℤ) (m : Fin 2 →₀ ℕ) :
    (p + q).coeff m = p.coeff m + q.coeff m := rfl

/-- Sharp deletion counterexample on `[Nontrivial α]`: on a two-element ground set, there exist `P`
and `t ∈ P.E` such that `[x^1 y^0] 𝒯_P = 0 < 1 = [x^1 y^0] 𝒯_{P \ {t}}`. -/
theorem exists_tuttePoly_coeff_single_lt_delete_singleton [Nontrivial α] :
    ∃ P : BasePolymatroid α, ∃ t ∈ P.E,
      P.tuttePoly.coeff (Finsupp.single 0 1) = 0 ∧
        (P.delete {t}).tuttePoly.coeff (Finsupp.single 0 1) = 1 := by
  classical
  obtain ⟨x, y, hxy⟩ := exists_pair_ne α
  let P := uniformTop ({x, y} : Finset α) 2 (by omega)
  have hx : x ∈ P.E := by simp [P]
  obtain ⟨hP_poly, hdel_poly⟩ := uniformTop_pair_tuttePoly hxy
  refine ⟨P, x, hx, ?_, ?_⟩
  · have hexp : (MvPolynomial.X 0 + MvPolynomial.X 1 + 1) *
        (MvPolynomial.X 0 + MvPolynomial.X 1 - (1 : MvPolynomial (Fin 2) ℤ)) =
        MvPolynomial.X 0 * (MvPolynomial.X 0 + MvPolynomial.X 1 + MvPolynomial.X 1) +
          MvPolynomial.X 1 * MvPolynomial.X 1 - 1 := by ring
    rw [hP_poly, hexp, AddMonoidAlgebra.coeff_sub_apply, mvCoeff_add]
    have h1 : (MvPolynomial.X 0 *
        (MvPolynomial.X 0 + MvPolynomial.X 1 + MvPolynomial.X 1 : MvPolynomial (Fin 2) ℤ)).coeff
          (Finsupp.single 0 1) = 0 := by
      have h0 := MvPolynomial.coeff_X_mul (0 : Fin 2 →₀ ℕ) (0 : Fin 2)
        (MvPolynomial.X 0 + MvPolynomial.X 1 + MvPolynomial.X 1 : MvPolynomial (Fin 2) ℤ)
      rw [add_zero, ← MvPolynomial.constantCoeff_eq] at h0; simpa using h0
    have h2 : (MvPolynomial.X 1 * MvPolynomial.X 1 : MvPolynomial (Fin 2) ℤ).coeff
        (Finsupp.single 0 1) = 0 := by rw [MvPolynomial.coeff_X_mul']; simp
    have h3 : (1 : MvPolynomial (Fin 2) ℤ).coeff (Finsupp.single 0 1) = 0 := by
      rw [MvPolynomial.coeff_one]; simp
    omega
  · rw [hdel_poly, AddMonoidAlgebra.coeff_sub_apply, mvCoeff_add, MvPolynomial.coeff_single_X,
      MvPolynomial.coeff_single_X, MvPolynomial.coeff_one]; simp

/-- Deletion monotonicity fails for the bivariate polymatroid Tutte polynomial `tuttePoly`: on any
`[Nontrivial α]`, there exist `P`, `t ∈ P.E`, and a monomial `m` such that
`P.tuttePoly.coeff m < (P.delete {t}).tuttePoly.coeff m`. -/
theorem exists_tuttePoly_coeff_lt_delete_singleton [Nontrivial α] :
    ∃ P : BasePolymatroid α, ∃ t ∈ P.E, ∃ m : Fin 2 →₀ ℕ,
      P.tuttePoly.coeff m < (P.delete {t}).tuttePoly.coeff m := by
  obtain ⟨P, t, ht, h0, h1⟩ := exists_tuttePoly_coeff_single_lt_delete_singleton (α := α)
  exact ⟨P, t, ht, Finsupp.single 0 1, by omega⟩

/-- Minor monotonicity fails for the bivariate polymatroid Tutte polynomial `tuttePoly`: on any
`[Nontrivial α]`, there exist `P', P` with `P'.IsMinor P` and a monomial `m` such that
`P.tuttePoly.coeff m < P'.tuttePoly.coeff m`. -/
theorem exists_tuttePoly_coeff_lt_of_isMinor [Nontrivial α] :
    ∃ P' P : BasePolymatroid α, P'.IsMinor P ∧
      ∃ m : Fin 2 →₀ ℕ, P.tuttePoly.coeff m < P'.tuttePoly.coeff m := by
  obtain ⟨P, t, ht, m, hlt⟩ := exists_tuttePoly_coeff_lt_delete_singleton (α := α)
  exact ⟨P.delete {t}, P, ⟨∅, {t}, Finset.empty_subset _, Finset.singleton_subset_iff.mpr ht,
    disjoint_bot_left, by simp⟩, m, hlt⟩

end BivariateNonMonotonicity

end BasePolymatroid
