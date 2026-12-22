module

public import PaperLib.Algebra.Tropical.Semiring
public import PaperLib.Algebra.Tropical.Valuation
public import Mathlib.Algebra.Order.WithTop.Untop0
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import TauCeti.RingTheory.LaurentSeries.Puiseux.AlgClosure
public import TauCeti.RingTheory.LaurentSeries.Puiseux.Valuation

import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Tropical Polynomials, Bending Loci, and the 1D Fundamental Theorem over Puiseux Series

Univariate tropical polynomial evaluation over valued fields, Gauss's Lemma, bending-locus
equivalence (`IsTropicalRoot ↔ ¬ DifferentiableAt`), rationality and finiteness of tropical
roots for rational-valued valuations, and the 1D Fundamental Theorem of Tropical Geometry over
`TauCeti.puiseuxField K` (including denominator matching and ramification-level bounds).

## Main declarations

* `AddValuation.castReal`, `AddValuation.castReal_def`, `AddValuation.castReal_apply`
* `Polynomial.tropicalTerm`, `Polynomial.tropicalTopEval`, `Polynomial.tropicalEval`,
  `Polynomial.tropicalTopEval_eq_coe_tropicalEval`, `Polynomial.le_tropicalEval_iff`,
  `Polynomial.tropicalEval_le_of_mem_support`, `Polynomial.tropicalEval_C_mul`,
  `Polynomial.tropicalEval_X_sub_C`, `Polynomial.tropicalEval_mul`,
  `Polynomial.tropicalEval_multiset_prod`
* `Polynomial.IsTropicalRoot`, `Polynomial.isTropicalRoot_def`, `Polynomial.isTropicalRoot_iff`,
  `Polynomial.not_isTropicalRoot_zero`, `Polynomial.not_isTropicalRoot_monomial`,
  `Polynomial.isTropicalRoot_X_sub_C_iff`, `Polynomial.isTropicalRoot_iff_not_differentiableAt`
* `Polynomial.exists_rat_eq_of_isTropicalRoot_castReal`, `Polynomial.isTropicalRoot_castReal_iff`,
  `Polynomial.finite_isTropicalRoot`, `Polynomial.tropicalRootFinset`,
  `Polynomial.mem_tropicalRootFinset_iff`
* `Polynomial.isTropicalRoot_of_isRoot`, `Polynomial.isTropicalRoot_puiseux_iff_exists_isRoot`,
  `Polynomial.isTropicalRoot_puiseux_real_iff_exists_isRoot`,
  `Polynomial.not_differentiableAt_tropicalEval_puiseux_iff`, `Polynomial.rootValuationFinset`,
  `Polynomial.tropicalRootFinset_eq_rootValuationFinset`,
  `Polynomial.sup'_den_nonzero_tropicalRootFinset_eq`,
  `Polynomial.sup_den_nonzero_tropicalRootFinset_eq`,
  `Polynomial.den_dvd_of_mem_range_levelEmbedding`,
  `Polynomial.den_dvd_of_isRoot_mem_range_levelEmbedding`,
  `Polynomial.sup'_den_nonzero_tropicalRootFinset_dvd`
* `Polynomial.exists_unique_tropicalRoot_half_puiseux_complex`,
  `Polynomial.exists_unique_tropicalRoot_one_puiseux_complex`,
  `Polynomial.exists_isRoot_addVal_not_isTropicalRoot_zero`

## References

* Ayan Banerjee, Rimika Jaiswal, Madhusudan Manjunath, Awadhesh Narayan, *A Tropical Geometric
  Approach To Exceptional Points*, arXiv:2301.13485 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Topology

/-! ### Embedding `WithTop ℚ`-Valued Additive Valuations into `WithTop ℝ` -/

namespace AddValuation

section CastReal

variable {R : Type*} [Ring R]

/-- Embeds a `WithTop ℚ`-valued additive valuation into `WithTop ℝ` via `WithTop ℚ →+ WithTop ℝ`. -/
noncomputable def castReal (v : AddValuation R (WithTop ℚ)) : AddValuation R (WithTop ℝ) :=
  AddValuation.of (fun x ↦ (Rat.castHom ℝ).toAddMonoidHom.withTopMap (v x)) (by simp) (by simp)
    (fun x y ↦ by
      simp only [AddMonoidHom.withTopMap_apply, RingHom.toAddMonoidHom_eq_coe,
        AddMonoidHom.coe_ofClass, min_le_iff]
      rcases v.map_add' x y with h | h
      · exact Or.inl (by cases hx : v x <;> cases hxy : v (x + y) <;> simp_all)
      · exact Or.inr (by cases hy : v y <;> cases hxy : v (x + y) <;> simp_all))
    (fun x y ↦ by
      simp only [AddMonoidHom.withTopMap_apply, RingHom.toAddMonoidHom_eq_coe,
        AddMonoidHom.coe_ofClass, v.map_mul]
      exact WithTop.map_add _ (v x) (v y))

/-- Definitional unfolding of `AddValuation.castReal`. -/
theorem castReal_def (v : AddValuation R (WithTop ℚ)) (x : R) :
    v.castReal x = (Rat.castHom ℝ).toAddMonoidHom.withTopMap (v x) := rfl

/-- Pointwise evaluation formula for `AddValuation.castReal`. -/
@[simp, grind =]
theorem castReal_apply (v : AddValuation R (WithTop ℚ)) (x : R) :
    v.castReal x = WithTop.map (Rat.cast : ℚ → ℝ) (v x) := rfl

/-- `AddValuation.castReal` preserves inequality `≤`. -/
@[grind =]
theorem castReal_le_castReal_iff (v : AddValuation R (WithTop ℚ)) {x y : R} :
    v.castReal x ≤ v.castReal y ↔ v x ≤ v y := by
  cases hx : v x <;> cases hy : v y <;> simp [hx, hy]

/-- `AddValuation.castReal` preserves strict inequality `<`. -/
@[grind =]
theorem castReal_lt_castReal_iff (v : AddValuation R (WithTop ℚ)) {x y : R} :
    v.castReal x < v.castReal y ↔ v x < v y := by
  cases hx : v x <;> cases hy : v y <;> simp [hx, hy]

/-- `AddValuation.castReal` is injective on values. -/
@[grind =]
theorem castReal_eq_castReal_iff (v : AddValuation R (WithTop ℚ)) {x y : R} :
    v.castReal x = v.castReal y ↔ v x = v y := by
  cases hx : v x <;> cases hy : v y <;> simp [hx, hy]

/-- `v.castReal x` equals the finite real cast `(q : ℝ)` iff `v x = q`. -/
@[grind =]
theorem castReal_eq_coe_iff (v : AddValuation R (WithTop ℚ)) {x : R} {q : ℚ} :
    v.castReal x = ((q : ℝ) : WithTop ℝ) ↔ v x = (q : WithTop ℚ) := by
  cases hx : v x <;> simp [hx]

/-- `v.castReal x` equals `⊤` iff `v x = ⊤`. -/
@[grind =]
theorem castReal_eq_top_iff (v : AddValuation R (WithTop ℚ)) {x : R} :
    v.castReal x = ⊤ ↔ v x = ⊤ := by
  cases hx : v x <;> simp [hx]

end CastReal

end AddValuation

/-! ### Tropical Terms, Tropical Polynomial Evaluation, and Gauss's Lemma -/

namespace Polynomial

section TropicalTermAndTopEval

variable {R Γ : Type*} [Ring R] [AddCancelCommMonoid Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]

/-- The `i`-th tropical monomial term `v (p.coeff i) + i • ω` of `p : R[X]` at `ω : Γ`. -/
def tropicalTerm (v : AddValuation R (WithTop Γ)) (p : R[X]) (ω : Γ) (i : ℕ) : WithTop Γ :=
  v (p.coeff i) + ((i • ω : Γ) : WithTop Γ)

/-- Definitional unfolding of `Polynomial.tropicalTerm`. -/
theorem tropicalTerm_def (v : AddValuation R (WithTop Γ)) (p : R[X]) (ω : Γ) (i : ℕ) :
    tropicalTerm v p ω i = v (p.coeff i) + ((i • ω : Γ) : WithTop Γ) := rfl

/-- Pointwise evaluation formula for `Polynomial.tropicalTerm`. -/
@[simp, grind =]
theorem tropicalTerm_apply (v : AddValuation R (WithTop Γ)) (p : R[X]) (ω : Γ) (i : ℕ) :
    tropicalTerm v p ω i = v (p.coeff i) + ((i • ω : Γ) : WithTop Γ) := rfl

/-- Every tropical term of the zero polynomial equals `⊤`. -/
theorem tropicalTerm_zero (v : AddValuation R (WithTop Γ)) (ω : Γ) (i : ℕ) :
    tropicalTerm v (0 : R[X]) ω i = ⊤ := by simp

/-- Any index outside `p.support` has tropical term `⊤`. -/
theorem tropicalTerm_eq_top_of_notMem_support (v : AddValuation R (WithTop Γ)) (p : R[X]) (ω : Γ)
    {i : ℕ} (hi : i ∉ p.support) : tropicalTerm v p ω i = ⊤ := by
  rw [tropicalTerm_apply, notMem_support_iff.mp hi, v.map_zero, WithTop.top_add]

/-- Any index in `p.support` over a field has finite (`≠ ⊤`) tropical term. -/
theorem tropicalTerm_ne_top_of_mem_support {K : Type*} [Field K] (v : AddValuation K (WithTop Γ))
    (p : K[X]) (ω : Γ) {i : ℕ} (hi : i ∈ p.support) : tropicalTerm v p ω i ≠ ⊤ :=
  WithTop.add_ne_top.mpr ⟨v.ne_top_iff.mpr (mem_support_iff.mp hi), WithTop.coe_ne_top⟩

/-- Compatibility of `Polynomial.tropicalTerm` with `AddValuation.castReal`. -/
theorem tropicalTerm_castReal (v : AddValuation R (WithTop ℚ)) (p : R[X]) (q : ℚ) (i : ℕ) :
    tropicalTerm v.castReal p (q : ℝ) i = WithTop.map Rat.cast (tropicalTerm v p q i) := by
  rw [tropicalTerm_apply, tropicalTerm_apply, AddValuation.castReal_apply]
  cases v (p.coeff i) with
  | top => simp
  | coe a =>
    rw [WithTop.map_coe, ← WithTop.coe_add, ← WithTop.coe_add, WithTop.map_coe,
      WithTop.coe_eq_coe, nsmul_eq_mul, nsmul_eq_mul]
    push_cast; rfl

/-- Tropical evaluation of `p : R[X]` at `ω : Γ` in `WithTop Γ` via `MinTropical (WithTop Γ)`. -/
def tropicalTopEval (v : AddValuation R (WithTop Γ)) (p : R[X]) (ω : Γ) : WithTop Γ :=
  MinTropical.withTopOrderIso.symm
    (IdempotentSemiring.tsum p.support fun i ↦ MinTropical.withTopOrderIso (tropicalTerm v p ω i))

/-- Definitional unfolding of `Polynomial.tropicalTopEval`. -/
theorem tropicalTopEval_def (v : AddValuation R (WithTop Γ)) (p : R[X]) (ω : Γ) :
    tropicalTopEval v p ω = MinTropical.withTopOrderIso.symm (IdempotentSemiring.tsum p.support
      fun i ↦ MinTropical.withTopOrderIso (tropicalTerm v p ω i)) := rfl

/-- Tropical evaluation of the zero polynomial equals `⊤`. -/
@[simp]
theorem tropicalTopEval_zero (v : AddValuation R (WithTop Γ)) (ω : Γ) :
    tropicalTopEval v (0 : R[X]) ω = ⊤ := by simp [tropicalTopEval]

/-- Universal lower-bound characterization for `Polynomial.tropicalTopEval` over `p.support`. -/
@[simp, grind =]
theorem le_tropicalTopEval_iff (v : AddValuation R (WithTop Γ)) (p : R[X]) (ω : Γ)
    (r : WithTop Γ) : r ≤ tropicalTopEval v p ω ↔ ∀ i ∈ p.support, r ≤ tropicalTerm v p ω i := by
  rw [tropicalTopEval, OrderIso.le_symm_apply, IdempotentSemiring.le_tsum_iff]
  simp only [OrderIso.le_iff_le]

/-- Universal lower-bound characterization for `Polynomial.tropicalTopEval` over all `i : ℕ`. -/
theorem le_tropicalTopEval_iff_forall (v : AddValuation R (WithTop Γ)) (p : R[X]) (ω : Γ)
    (r : WithTop Γ) : r ≤ tropicalTopEval v p ω ↔ ∀ i : ℕ, r ≤ tropicalTerm v p ω i := by
  rw [le_tropicalTopEval_iff]; refine ⟨fun h i ↦ ?_, fun h i _ ↦ h i⟩
  by_cases hi : i ∈ p.support
  · exact h i hi
  · rw [tropicalTerm_eq_top_of_notMem_support v p ω hi]; exact le_top

/-- Every tropical term bounds `Polynomial.tropicalTopEval` from above. -/
theorem tropicalTopEval_le (v : AddValuation R (WithTop Γ)) (p : R[X]) (ω : Γ) (i : ℕ) :
    tropicalTopEval v p ω ≤ tropicalTerm v p ω i :=
  (le_tropicalTopEval_iff_forall v p ω (tropicalTopEval v p ω)).mp le_rfl i

/-- Tropical evaluation of a constant polynomial `C c` equals `v c`. -/
@[simp]
theorem tropicalTopEval_C (v : AddValuation R (WithTop Γ)) (c : R) (ω : Γ) :
    tropicalTopEval v (C c) ω = v c := by
  by_cases hc : c = 0; · simp [hc]
  rw [tropicalTopEval, support_C hc, IdempotentSemiring.tsum_singleton, OrderIso.symm_apply_apply]
  simp

/-- Tropical evaluation of the constant polynomial `1` equals `0`. -/
@[simp]
theorem tropicalTopEval_one (v : AddValuation R (WithTop Γ)) (ω : Γ) :
    tropicalTopEval v (1 : R[X]) ω = 0 := by simpa using tropicalTopEval_C v 1 ω

/-- Tropical evaluation of `X` over a nontrivial ring equals `ω`. -/
@[simp]
theorem tropicalTopEval_X [Nontrivial R] (v : AddValuation R (WithTop Γ)) (ω : Γ) :
    tropicalTopEval v (X : R[X]) ω = (ω : WithTop Γ) := by
  rw [tropicalTopEval, support_X, IdempotentSemiring.tsum_singleton, OrderIso.symm_apply_apply]
  simp

/-- Every nonzero polynomial attains `tropicalTopEval` at some index in `p.support`. -/
theorem exists_mem_support_tropicalTerm_eq_tropicalTopEval (v : AddValuation R (WithTop Γ))
    {p : R[X]} (hp : p ≠ 0) (ω : Γ) :
    ∃ i ∈ p.support, tropicalTerm v p ω i = tropicalTopEval v p ω := by
  by_contra hnone; push Not at hnone
  obtain ⟨i₀, hi₀⟩ := support_nonempty.mpr hp
  have hm_le : p.support.inf' ⟨i₀, hi₀⟩ (tropicalTerm v p ω) ≤ tropicalTopEval v p ω :=
    (le_tropicalTopEval_iff v p ω _).mpr fun i hi ↦ Finset.inf'_le (tropicalTerm v p ω) hi
  obtain ⟨j, hj, hj_eq⟩ := Finset.exists_mem_eq_inf' ⟨i₀, hi₀⟩ (tropicalTerm v p ω)
  exact (lt_of_le_of_ne (tropicalTopEval_le v p ω j) (Ne.symm (hnone j hj))).not_ge
    (hj_eq ▸ hm_le)

/-- Over a field, `tropicalTopEval` is finite (`≠ ⊤`) whenever `p ≠ 0`. -/
theorem tropicalTopEval_ne_top_of_ne_zero {K : Type*} [Field K] (v : AddValuation K (WithTop Γ))
    {p : K[X]} (hp : p ≠ 0) (ω : Γ) : tropicalTopEval v p ω ≠ ⊤ := by
  obtain ⟨i, hi, heq⟩ := exists_mem_support_tropicalTerm_eq_tropicalTopEval v hp ω
  exact heq ▸ tropicalTerm_ne_top_of_mem_support v p ω hi

/-- Over a field, `tropicalTopEval v p ω = ⊤` if and only if `p = 0`. -/
@[simp]
theorem tropicalTopEval_eq_top_iff {K : Type*} [Field K] (v : AddValuation K (WithTop Γ))
    (p : K[X]) (ω : Γ) : tropicalTopEval v p ω = ⊤ ↔ p = 0 :=
  ⟨fun htop ↦ by_contra fun hp ↦ tropicalTopEval_ne_top_of_ne_zero v hp ω htop,
    fun hp ↦ hp ▸ tropicalTopEval_zero v ω⟩

/-- Compatibility of `Polynomial.tropicalTopEval` with `AddValuation.castReal`. -/
theorem tropicalTopEval_castReal (v : AddValuation R (WithTop ℚ)) (p : R[X]) (q : ℚ) :
    tropicalTopEval v.castReal p (q : ℝ) = WithTop.map Rat.cast (tropicalTopEval v p q) := by
  refine le_antisymm ?_ ?_
  · rcases eq_or_ne p 0 with rfl | hp; · simp
    obtain ⟨i₀, _, hi₀_eq⟩ := exists_mem_support_tropicalTerm_eq_tropicalTopEval v hp q
    exact (tropicalTopEval_le v.castReal p (q : ℝ) i₀).trans_eq
      (by rw [tropicalTerm_castReal, hi₀_eq])
  · rw [le_tropicalTopEval_iff]; intro i _; rw [tropicalTerm_castReal]
    have hle := tropicalTopEval_le v p q i
    cases h1 : tropicalTopEval v p q with
    | top => rw [h1] at hle; rw [top_le_iff.mp hle]
    | coe a =>
      cases h2 : tropicalTerm v p q i with
      | top => simp
      | coe b => rw [h1, h2, WithTop.coe_le_coe] at hle; simp [hle]

end TropicalTermAndTopEval

private theorem withTop_add_coe_add_neg_eq {Γ : Type*} [AddCommGroup Γ]
    (a b : WithTop Γ) {x y z : Γ} (h : x + y = z) :
    (a + (x : WithTop Γ)) + (b + (y : WithTop Γ)) + ((-z : Γ) : WithTop Γ) = a + b := by
  have h0 : (x : WithTop Γ) + (y : WithTop Γ) + ((-z : Γ) : WithTop Γ) = 0 := by
    rw [← WithTop.coe_add, ← WithTop.coe_add, h, add_neg_cancel, WithTop.coe_zero]
  calc (a + (x : WithTop Γ)) + (b + (y : WithTop Γ)) + ((-z : Γ) : WithTop Γ)
      = a + b + ((x : WithTop Γ) + (y : WithTop Γ) + ((-z : Γ) : WithTop Γ)) := by abel
    _ = a + b := by rw [h0, add_zero]

section TropicalTopEvalGroup

variable {K Γ : Type*} [Field K] [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]

private theorem support_X_sub_C_subset (a : K) : (X - C a).support ⊆ {0, 1} := by
  intro i hi; rw [mem_support_iff] at hi; rcases i with _ | _ | i <;> simp_all [coeff_X]

/-- Tropical evaluation of a linear binomial `X - C a` equals `min ω (v a)`. -/
@[simp]
theorem tropicalTopEval_X_sub_C (v : AddValuation K (WithTop Γ)) (a : K) (ω : Γ) :
    tropicalTopEval v (X - C a) ω = min (ω : WithTop Γ) (v a) := by
  by_cases ha : a = 0; · simp [ha]
  refine le_antisymm (le_min ((tropicalTopEval_le v (X - C a) ω 1).trans_eq (by simp))
    ((tropicalTopEval_le v (X - C a) ω 0).trans_eq (by simp))) ?_
  rw [le_tropicalTopEval_iff]; intro i hi
  rcases (by simpa using support_X_sub_C_subset a hi : i = 0 ∨ i = 1) with rfl | rfl <;> simp

private theorem tropicalTerm_add_eq (v : AddValuation K (WithTop Γ)) (p q : K[X]) (ω : Γ)
    {a b : ℕ} (hcoeff : v ((p * q).coeff (a + b)) = v (p.coeff a * q.coeff b)) :
    tropicalTerm v (p * q) ω (a + b) = tropicalTerm v p ω a + tropicalTerm v q ω b := by
  rw [tropicalTerm_apply, hcoeff, v.map_mul, add_nsmul, WithTop.coe_add,
    tropicalTerm_apply, tropicalTerm_apply]
  abel

private theorem exists_extreme_active_index (v : AddValuation K (WithTop Γ)) {p : K[X]}
    (hp : p ≠ 0) (ω : Γ) (isMax : Bool) :
    ∃ i₀ ∈ p.support, tropicalTerm v p ω i₀ = tropicalTopEval v p ω ∧
      ∀ i, (if isMax then i₀ < i else i < i₀) → tropicalTopEval v p ω < tropicalTerm v p ω i := by
  classical
  let A : Finset ℕ := p.support.filter fun i ↦ tropicalTerm v p ω i = tropicalTopEval v p ω
  obtain ⟨j, hj, hj_eq⟩ := exists_mem_support_tropicalTerm_eq_tropicalTopEval v hp ω
  have hA : A.Nonempty := ⟨j, Finset.mem_filter.mpr ⟨hj, hj_eq⟩⟩
  let i₀ : ℕ := if h : isMax then A.max' hA else A.min' hA
  have hi₀_mem : i₀ ∈ A := by cases isMax <;> simp [i₀, Finset.min'_mem, Finset.max'_mem]
  refine ⟨i₀, (Finset.mem_filter.mp hi₀_mem).1, (Finset.mem_filter.mp hi₀_mem).2, fun i hi ↦ ?_⟩
  by_cases his : i ∈ p.support
  · refine lt_of_le_of_ne (tropicalTopEval_le v p ω i) fun heq ↦ ?_
    have hiA : i ∈ A := Finset.mem_filter.mpr ⟨his, heq.symm⟩
    cases isMax <;> [exact not_le_of_gt hi (A.min'_le i hiA);
      exact not_le_of_gt hi (A.le_max' i hiA)]
  · rw [tropicalTerm_eq_top_of_notMem_support v p ω his]
    exact lt_top_iff_ne_top.mpr (tropicalTopEval_ne_top_of_ne_zero v hp ω)

private theorem add_lt_add_of_lt_of_le_top {a b c d : WithTop Γ} (hac : a < c) (hbd : b ≤ d)
    (hb : b ≠ ⊤) : a + b < c + d := by
  lift a to Γ using hac.ne_top; lift b to Γ using hb
  cases c with
  | top => simp
  | coe c' => cases d with
    | top => simp
    | coe d' =>
      rw [← WithTop.coe_add, ← WithTop.coe_add, WithTop.coe_lt_coe]
      exact add_lt_add_of_lt_of_le (WithTop.coe_lt_coe.mp hac) (WithTop.coe_le_coe.mp hbd)

private theorem topEval_add_neg_lt_coeff_mul (v : AddValuation K (WithTop Γ))
    {p q : K[X]} (hp : p ≠ 0) (hq : q ≠ 0) (ω : Γ) {i j k : ℕ} (hij : i + j = k)
    (hlt : tropicalTopEval v p ω < tropicalTerm v p ω i ∨
      tropicalTopEval v q ω < tropicalTerm v q ω j) :
    (tropicalTopEval v p ω + tropicalTopEval v q ω) + (((-(k • ω) : Γ) : WithTop Γ)) <
      v (p.coeff i * q.coeff j) := by
  have hlt_ij : tropicalTopEval v p ω + tropicalTopEval v q ω <
      tropicalTerm v p ω i + tropicalTerm v q ω j := by
    rcases hlt with hi | hj
    · exact add_lt_add_of_lt_of_le_top hi (tropicalTopEval_le v q ω j)
        (tropicalTopEval_ne_top_of_ne_zero v hq ω)
    · rw [add_comm (tropicalTopEval v p ω), add_comm (tropicalTerm v p ω i)]
      exact add_lt_add_of_lt_of_le_top hj (tropicalTopEval_le v p ω i)
        (tropicalTopEval_ne_top_of_ne_zero v hp ω)
  have h1 := WithTop.add_lt_add_right
    (z := (((-(k • ω) : Γ) : WithTop Γ))) WithTop.coe_ne_top hlt_ij
  have hrhs : tropicalTerm v p ω i + tropicalTerm v q ω j + (((-(k • ω) : Γ) : WithTop Γ)) =
      v (p.coeff i * q.coeff j) := by
    rw [tropicalTerm_apply, tropicalTerm_apply, v.map_mul, ← hij, add_nsmul]
    exact withTop_add_coe_add_neg_eq _ _ rfl
  exact h1.trans_eq hrhs

private theorem coeff_add_eq_of_one_sided_lt (v : AddValuation K (WithTop Γ))
    {p q : K[X]} (hp : p ≠ 0) (hq : q ≠ 0) (ω : Γ) {i₀ j₀ : ℕ} (isMax : Bool)
    (hi₀_eq : tropicalTerm v p ω i₀ = tropicalTopEval v p ω)
    (hj₀_eq : tropicalTerm v q ω j₀ = tropicalTopEval v q ω)
    (hi₀_lt : ∀ i, (if isMax then i₀ < i else i < i₀) →
      tropicalTopEval v p ω < tropicalTerm v p ω i)
    (hj₀_lt : ∀ j, (if isMax then j₀ < j else j < j₀) →
      tropicalTopEval v q ω < tropicalTerm v q ω j) :
    v ((p * q).coeff (i₀ + j₀)) = v (p.coeff i₀ * q.coeff j₀) := by
  rw [coeff_mul]
  refine v.map_sum_eq_of_lt ((Finset.HasAntidiagonal.mem_antidiagonal (a := (i₀, j₀))).mpr rfl)
    fun ⟨i, j⟩ hij hne ↦ ?_
  have hij_eq : i + j = i₀ + j₀ := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
  have hlt_or : (if isMax then i₀ < i else i < i₀) ∨ (if isMax then j₀ < j else j < j₀) := by
    cases isMax <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
      by_contra hnot <;> push Not at hnot <;> exact hne (Prod.ext (by omega) (by omega))
  have hsum_eq : (tropicalTopEval v p ω + tropicalTopEval v q ω) +
      (((-((i₀ + j₀) • ω) : Γ) : WithTop Γ)) = v (p.coeff i₀ * q.coeff j₀) := by
    rw [← hi₀_eq, ← hj₀_eq, tropicalTerm_apply, tropicalTerm_apply, v.map_mul, add_nsmul]
    exact withTop_add_coe_add_neg_eq _ _ rfl
  exact hsum_eq ▸ topEval_add_neg_lt_coeff_mul v hp hq ω hij_eq (hlt_or.imp (hi₀_lt i) (hj₀_lt j))

/-- **Gauss's Lemma for `Polynomial.tropicalTopEval`**: tropical evaluation of a product of
polynomials equals the sum of their tropical evaluations. -/
theorem tropicalTopEval_mul (v : AddValuation K (WithTop Γ)) (p q : K[X]) (ω : Γ) :
    tropicalTopEval v (p * q) ω = tropicalTopEval v p ω + tropicalTopEval v q ω := by
  rcases eq_or_ne p 0 with rfl | hp; · simp
  rcases eq_or_ne q 0 with rfl | hq; · simp
  refine le_antisymm ?_ ?_
  · obtain ⟨i₀, _, hi₀_eq, hi₀_lt⟩ := exists_extreme_active_index v hp ω false
    obtain ⟨j₀, _, hj₀_eq, hj₀_lt⟩ := exists_extreme_active_index v hq ω false
    have hc := coeff_add_eq_of_one_sided_lt v hp hq ω false hi₀_eq hj₀_eq hi₀_lt hj₀_lt
    exact (tropicalTopEval_le v (p * q) ω (i₀ + j₀)).trans_eq
      (by rw [tropicalTerm_add_eq v p q ω hc, hi₀_eq, hj₀_eq])
  · rw [le_tropicalTopEval_iff]; intro k _
    have hsum : (tropicalTopEval v p ω + tropicalTopEval v q ω) + (((-(k • ω) : Γ) : WithTop Γ)) ≤
        v (∑ x ∈ Finset.HasAntidiagonal.antidiagonal k, p.coeff x.1 * q.coeff x.2) := by
      refine v.map_le_sum fun ⟨i, j⟩ hij ↦ ?_
      have hij_eq : i + j = k := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
      have hsum_ij := add_le_add (tropicalTopEval_le v p ω i) (tropicalTopEval_le v q ω j)
      rw [tropicalTerm_apply, tropicalTerm_apply] at hsum_ij
      refine (add_le_add hsum_ij (le_rfl : (((-(k • ω) : Γ) : WithTop Γ)) ≤ _)).trans_eq ?_
      rw [v.map_mul]; exact withTop_add_coe_add_neg_eq _ _ (by rw [← add_nsmul, hij_eq])
    have hadd := add_le_add hsum (le_rfl : (((k • ω : Γ) : WithTop Γ)) ≤ _)
    rw [add_assoc, ← WithTop.coe_add, neg_add_cancel, WithTop.coe_zero, add_zero] at hadd
    simpa [tropicalTerm_apply, coeff_mul] using hadd

/-- Tropical evaluation of a scalar multiple `C c * p` equals `v c + tropicalTopEval v p ω`. -/
@[simp]
theorem tropicalTopEval_C_mul (v : AddValuation K (WithTop Γ)) (c : K) (p : K[X]) (ω : Γ) :
    tropicalTopEval v (C c * p) ω = v c + tropicalTopEval v p ω := by
  rw [tropicalTopEval_mul, tropicalTopEval_C]

/-- Tropical evaluation of a multiset product equals the sum of the factor evaluations. -/
theorem tropicalTopEval_multiset_prod (v : AddValuation K (WithTop Γ)) (s : Multiset K[X]) (ω : Γ) :
    tropicalTopEval v s.prod ω = (s.map fun p ↦ tropicalTopEval v p ω).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons p s ih =>
    rw [Multiset.prod_cons, tropicalTopEval_mul, ih, Multiset.map_cons, Multiset.sum_cons]

end TropicalTopEvalGroup

section TropicalEvalReal

variable {K : Type*} [Field K]

/-- Real-valued tropical evaluation of `p : K[X]` at `ω : ℝ` (`0` when `p = 0`). -/
noncomputable def tropicalEval (v : AddValuation K (WithTop ℝ)) (p : K[X]) (ω : ℝ) : ℝ :=
  (tropicalTopEval v p ω).untop₀

/-- Definitional unfolding of `Polynomial.tropicalEval`. -/
theorem tropicalEval_def (v : AddValuation K (WithTop ℝ)) (p : K[X]) (ω : ℝ) :
    tropicalEval v p ω = (tropicalTopEval v p ω).untop₀ := rfl

/-- Real-valued tropical evaluation of `0` equals `0`. -/
@[simp]
theorem tropicalEval_zero (v : AddValuation K (WithTop ℝ)) (ω : ℝ) :
    tropicalEval v (0 : K[X]) ω = 0 := by simp [tropicalEval]

/-- Real-valued tropical evaluation of `1` equals `0`. -/
@[simp]
theorem tropicalEval_one (v : AddValuation K (WithTop ℝ)) (ω : ℝ) :
    tropicalEval v (1 : K[X]) ω = 0 := by simp [tropicalEval]

/-- Real-valued tropical evaluation of `X` at `ω` equals `ω`. -/
@[simp]
theorem tropicalEval_X (v : AddValuation K (WithTop ℝ)) (ω : ℝ) :
    tropicalEval v (X : K[X]) ω = ω := by simp [tropicalEval]

/-- For `p ≠ 0`, `tropicalTopEval v p ω` is the coercion of `tropicalEval v p ω : ℝ`. -/
theorem tropicalTopEval_eq_coe_tropicalEval (v : AddValuation K (WithTop ℝ)) {p : K[X]}
    (hp : p ≠ 0) (ω : ℝ) : tropicalTopEval v p ω = (tropicalEval v p ω : WithTop ℝ) :=
  (WithTop.coe_untop₀_of_ne_top (tropicalTopEval_ne_top_of_ne_zero v hp ω)).symm

/-- Universal lower-bound characterization for `Polynomial.tropicalEval` of a nonzero polynomial. -/
theorem le_tropicalEval_iff (v : AddValuation K (WithTop ℝ)) {p : K[X]} (hp : p ≠ 0) (ω r : ℝ) :
    r ≤ tropicalEval v p ω ↔ ∀ i ∈ p.support, (r : WithTop ℝ) ≤ tropicalTerm v p ω i := by
  rw [← WithTop.coe_le_coe, ← tropicalTopEval_eq_coe_tropicalEval v hp ω, le_tropicalTopEval_iff]

/-- Every term in `p.support` bounds `tropicalEval v p ω` from above. -/
theorem tropicalEval_le_of_mem_support (v : AddValuation K (WithTop ℝ)) {p : K[X]} {ω : ℝ}
    {i : ℕ} (hi : i ∈ p.support) : (tropicalEval v p ω : WithTop ℝ) ≤ tropicalTerm v p ω i := by
  rw [← tropicalTopEval_eq_coe_tropicalEval v (support_nonempty.mp ⟨i, hi⟩) ω]
  exact tropicalTopEval_le v p ω i

/-- Real-valued tropical evaluation of a constant `C c` equals `(v c).untop₀`. -/
theorem tropicalEval_C (v : AddValuation K (WithTop ℝ)) (c : K) (ω : ℝ) :
    tropicalEval v (C c) ω = (v c).untop₀ := by rw [tropicalEval, tropicalTopEval_C]

/-- Real-valued tropical evaluation of `C c * p` for `c ≠ 0` and `p ≠ 0`. -/
theorem tropicalEval_C_mul (v : AddValuation K (WithTop ℝ)) {c : K} (hc : c ≠ 0) {p : K[X]}
    (hp : p ≠ 0) (ω : ℝ) : tropicalEval v (C c * p) ω = (v c).untop₀ + tropicalEval v p ω := by
  rw [tropicalEval, tropicalTopEval_mul, tropicalTopEval_C]
  exact WithTop.untop₀_add (v.ne_top_iff.mpr hc) (tropicalTopEval_ne_top_of_ne_zero v hp ω)

/-- Real-valued tropical evaluation of `X - C a` for `a ≠ 0` equals `min ω ((v a).untop₀)`. -/
theorem tropicalEval_X_sub_C (v : AddValuation K (WithTop ℝ)) {a : K} (ha : a ≠ 0) (ω : ℝ) :
    tropicalEval v (X - C a) ω = min ω ((v a).untop₀) := by
  rw [tropicalEval, tropicalTopEval_X_sub_C]
  simpa using WithTop.untop₀_min WithTop.coe_ne_top (v.ne_top_iff.mpr ha)

/-- Compatibility of `Polynomial.tropicalEval` with `AddValuation.castReal`. -/
theorem tropicalEval_castReal (v : AddValuation K (WithTop ℚ)) (p : K[X]) (q : ℚ) :
    tropicalEval v.castReal p (q : ℝ) = ((tropicalTopEval v p q).untop₀ : ℝ) := by
  rw [tropicalEval, tropicalTopEval_castReal]; cases h : tropicalTopEval v p q <;> simp

/-- **Gauss's Lemma for `Polynomial.tropicalEval`**: for nonzero `p, q`,
`tropicalEval v (p * q) ω = tropicalEval v p ω + tropicalEval v q ω`. -/
theorem tropicalEval_mul (v : AddValuation K (WithTop ℝ)) {p q : K[X]} (hp : p ≠ 0) (hq : q ≠ 0)
    (ω : ℝ) : tropicalEval v (p * q) ω = tropicalEval v p ω + tropicalEval v q ω := by
  apply WithTop.coe_injective
  rw [WithTop.coe_add, ← tropicalTopEval_eq_coe_tropicalEval v hp ω,
    ← tropicalTopEval_eq_coe_tropicalEval v hq ω,
    ← tropicalTopEval_eq_coe_tropicalEval v (mul_ne_zero hp hq) ω, tropicalTopEval_mul]

/-- Real-valued tropical evaluation of a multiset product of nonzero polynomials equals the sum of
their tropical evaluations. -/
theorem tropicalEval_multiset_prod (v : AddValuation K (WithTop ℝ)) {s : Multiset K[X]}
    (hs : ∀ p ∈ s, p ≠ 0) (ω : ℝ) :
    tropicalEval v s.prod ω = (s.map fun p ↦ tropicalEval v p ω).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons p s ih =>
    have hp : p ≠ 0 := hs p (Multiset.mem_cons_self p s)
    have hs' : ∀ q ∈ s, q ≠ 0 := fun q hq ↦ hs q (Multiset.mem_cons_of_mem hq)
    rw [Multiset.prod_cons, tropicalEval_mul v hp
      (Multiset.prod_ne_zero fun h0 ↦ hs' 0 h0 rfl) ω, ih hs', Multiset.map_cons, Multiset.sum_cons]

end TropicalEvalReal

end Polynomial

/-! ### Tropical Roots, Bend-Locus Equivalence, and Finiteness -/

namespace Polynomial

section TropicalRootBasic

variable {R Γ : Type*} [Ring R] [AddCancelCommMonoid Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]

/-- An element `ω₀ : Γ` is a *tropical root* of `p : R[X]` with respect to `v` if at least two
distinct monomials in `p.support` attain `tropicalTopEval v p ω₀`. -/
def IsTropicalRoot (v : AddValuation R (WithTop Γ)) (p : R[X]) (ω₀ : Γ) : Prop :=
  ∃ j ∈ p.support, ∃ k ∈ p.support, j ≠ k ∧
    tropicalTerm v p ω₀ j = tropicalTopEval v p ω₀ ∧
    tropicalTerm v p ω₀ k = tropicalTopEval v p ω₀

/-- Definitional unfolding of `Polynomial.IsTropicalRoot`. -/
theorem isTropicalRoot_def (v : AddValuation R (WithTop Γ)) (p : R[X]) (ω₀ : Γ) :
    IsTropicalRoot v p ω₀ = (∃ j ∈ p.support, ∃ k ∈ p.support, j ≠ k ∧
      tropicalTerm v p ω₀ j = tropicalTopEval v p ω₀ ∧
      tropicalTerm v p ω₀ k = tropicalTopEval v p ω₀) := rfl

/-- Characterization of `Polynomial.IsTropicalRoot`. -/
@[grind =]
theorem isTropicalRoot_iff (v : AddValuation R (WithTop Γ)) (p : R[X]) (ω₀ : Γ) :
    IsTropicalRoot v p ω₀ ↔ ∃ j ∈ p.support, ∃ k ∈ p.support, j ≠ k ∧
      tropicalTerm v p ω₀ j = tropicalTopEval v p ω₀ ∧
      tropicalTerm v p ω₀ k = tropicalTopEval v p ω₀ := Iff.rfl

/-- The zero polynomial has no tropical roots. -/
@[simp]
theorem not_isTropicalRoot_zero (v : AddValuation R (WithTop Γ)) (ω₀ : Γ) :
    ¬ IsTropicalRoot v (0 : R[X]) ω₀ := by rintro ⟨j, hj, -⟩; simp at hj

/-- No monomial `monomial n c` has a tropical root. -/
@[simp]
theorem not_isTropicalRoot_monomial (v : AddValuation R (WithTop Γ)) (n : ℕ) (c : R) (ω₀ : Γ) :
    ¬ IsTropicalRoot v (monomial n c) ω₀ := by
  rintro ⟨j, hj, k, hk, hne, -⟩
  exact hne ((Finset.mem_singleton.mp (support_monomial_subset n c hj)).trans
    (Finset.mem_singleton.mp (support_monomial_subset n c hk)).symm)

end TropicalRootBasic

section TropicalRootAlgebra

variable {K Γ : Type*} [Field K] [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]

/-- `ω₀ : Γ` is a tropical root of `X - C a` if and only if `v a = ω₀`. -/
@[simp]
theorem isTropicalRoot_X_sub_C_iff (v : AddValuation K (WithTop Γ)) (a : K) (ω₀ : Γ) :
    IsTropicalRoot v (X - C a) ω₀ ↔ v a = (ω₀ : WithTop Γ) := by
  by_cases ha : a = 0
  · subst ha
    have hX : (X - C (0 : K) : K[X]) = monomial 1 (1 : K) := by simp [monomial_one_one_eq_X]
    rw [hX, v.map_zero]; simp
  · constructor
    · rintro ⟨j, hj, k, hk, hjk, hj_eq, hk_eq⟩
      rcases (by simpa using support_X_sub_C_subset a hj : j = 0 ∨ j = 1) with rfl | rfl <;>
        rcases (by simpa using support_X_sub_C_subset a hk : k = 0 ∨ k = 1) with rfl | rfl <;>
        first | exact absurd rfl hjk | simpa using hj_eq.trans hk_eq.symm |
          simpa using hk_eq.trans hj_eq.symm
    · intro hva; refine ⟨0, by simp [ha], 1, by simp, by decide, ?_, ?_⟩ <;> simp [hva]

private theorem strict_of_not_isTropicalRoot (v : AddValuation K (WithTop Γ)) {p : K[X]}
    (hp : p ≠ 0) (ω₀ : Γ) (hnp : ¬ IsTropicalRoot v p ω₀) {i₀ : ℕ} (hi₀ : i₀ ∈ p.support)
    (hi₀_eq : tropicalTerm v p ω₀ i₀ = tropicalTopEval v p ω₀) (i : ℕ) (hi : i ≠ i₀) :
    tropicalTopEval v p ω₀ < tropicalTerm v p ω₀ i := by
  by_cases his : i ∈ p.support
  · exact lt_of_le_of_ne (tropicalTopEval_le v p ω₀ i) fun heq ↦
      hnp ⟨i, his, i₀, hi₀, hi, heq.symm, hi₀_eq⟩
  · rw [tropicalTerm_eq_top_of_notMem_support v p ω₀ his]
    exact lt_top_iff_ne_top.mpr (tropicalTopEval_ne_top_of_ne_zero v hp ω₀)

private theorem extreme_index_bounds (v : AddValuation K (WithTop Γ)) {p : K[X]} (ω₀ : Γ)
    {i_min i_max a : ℕ} (ha_eq : tropicalTerm v p ω₀ a = tropicalTopEval v p ω₀)
    (hmin : ∀ i < i_min, tropicalTopEval v p ω₀ < tropicalTerm v p ω₀ i)
    (hmax : ∀ i, i_max < i → tropicalTopEval v p ω₀ < tropicalTerm v p ω₀ i) :
    i_min ≤ a ∧ a ≤ i_max :=
  ⟨by_contra fun h ↦ (hmin a (lt_of_not_ge h)).ne' ha_eq,
    by_contra fun h ↦ (hmax a (lt_of_not_ge h)).ne' ha_eq⟩

private theorem add_mem_support_of_val_eq (v : AddValuation K (WithTop Γ)) {p q : K[X]}
    {a b : ℕ} (ha : a ∈ p.support) (hb : b ∈ q.support)
    (hcoeff : v ((p * q).coeff (a + b)) = v (p.coeff a * q.coeff b)) :
    a + b ∈ (p * q).support := by
  rw [mem_support_iff, ← v.ne_top_iff, hcoeff, v.map_mul]
  exact WithTop.add_ne_top.mpr
    ⟨v.ne_top_iff.mpr (mem_support_iff.mp ha), v.ne_top_iff.mpr (mem_support_iff.mp hb)⟩

/-- A point `ω₀ : Γ` is a tropical root of `p * q` (for `p ≠ 0`, `q ≠ 0`) if and only if it is
a tropical root of `p` or of `q`. -/
theorem isTropicalRoot_mul_iff (v : AddValuation K (WithTop Γ)) {p q : K[X]} (hp : p ≠ 0)
    (hq : q ≠ 0) (ω₀ : Γ) :
    IsTropicalRoot v (p * q) ω₀ ↔ IsTropicalRoot v p ω₀ ∨ IsTropicalRoot v q ω₀ := by
  constructor
  · intro hpq; by_contra hnot; push Not at hnot; obtain ⟨hnp, hnq⟩ := hnot
    obtain ⟨i₀, hi₀, hi₀_eq⟩ := exists_mem_support_tropicalTerm_eq_tropicalTopEval v hp ω₀
    obtain ⟨j₀, hj₀, hj₀_eq⟩ := exists_mem_support_tropicalTerm_eq_tropicalTopEval v hq ω₀
    have hi₀_uniq := strict_of_not_isTropicalRoot v hp ω₀ hnp hi₀ hi₀_eq
    have hj₀_uniq := strict_of_not_isTropicalRoot v hq ω₀ hnq hj₀ hj₀_eq
    have hstrict_k : ∀ k ≠ i₀ + j₀,
        tropicalTopEval v (p * q) ω₀ < tropicalTerm v (p * q) ω₀ k := by
      intro k hk; rw [tropicalTopEval_mul, tropicalTerm_apply, coeff_mul]
      have hk_sum : (tropicalTopEval v p ω₀ + tropicalTopEval v q ω₀) +
          (((-(k • ω₀) : Γ) : WithTop Γ)) <
          v (∑ x ∈ Finset.HasAntidiagonal.antidiagonal k, p.coeff x.1 * q.coeff x.2) := by
        refine v.map_lt_sum (WithTop.add_ne_top.mpr ⟨WithTop.add_ne_top.mpr
          ⟨tropicalTopEval_ne_top_of_ne_zero v hp ω₀,
            tropicalTopEval_ne_top_of_ne_zero v hq ω₀⟩, WithTop.coe_ne_top⟩) ?_
        rintro ⟨i, j⟩ hij
        have hij_eq : i + j = k := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
        have hne_or : i ≠ i₀ ∨ j ≠ j₀ := by
          by_contra heq; push Not at heq; exact hk (by omega)
        exact topEval_add_neg_lt_coeff_mul v hp hq ω₀ hij_eq (hne_or.imp (hi₀_uniq i) (hj₀_uniq j))
      have hlt_add := WithTop.add_lt_add_right
        (z := (((k • ω₀ : Γ) : WithTop Γ))) WithTop.coe_ne_top hk_sum
      rw [add_assoc, ← WithTop.coe_add, neg_add_cancel, WithTop.coe_zero, add_zero] at hlt_add
      exact hlt_add
    obtain ⟨k₁, _, k₂, _, hk₁₂, hk₁_eq, hk₂_eq⟩ := hpq
    by_cases hk₁ : k₁ = i₀ + j₀
    · exact (hstrict_k k₂ (hk₁ ▸ hk₁₂.symm)).ne' hk₂_eq
    · exact (hstrict_k k₁ hk₁).ne' hk₁_eq
  · intro hor
    obtain ⟨i₁, hi₁_s, hi₁_eq, hi₁_lt⟩ := exists_extreme_active_index v hp ω₀ false
    obtain ⟨j₁, hj₁_s, hj₁_eq, hj₁_lt⟩ := exists_extreme_active_index v hq ω₀ false
    obtain ⟨i₂, hi₂_s, hi₂_eq, hi₂_lt⟩ := exists_extreme_active_index v hp ω₀ true
    obtain ⟨j₂, hj₂_s, hj₂_eq, hj₂_lt⟩ := exists_extreme_active_index v hq ω₀ true
    have hi_le := (extreme_index_bounds v ω₀ hi₂_eq hi₁_lt hi₂_lt).1
    have hj_le := (extreme_index_bounds v ω₀ hj₂_eq hj₁_lt hj₂_lt).1
    have hk_lt : i₁ + j₁ < i₂ + j₂ := by
      rcases hor with ⟨a, _, b, _, hab, ha_eq, hb_eq⟩ | ⟨a, _, b, _, hab, ha_eq, hb_eq⟩
      · have ha := extreme_index_bounds v ω₀ ha_eq hi₁_lt hi₂_lt
        have hb := extreme_index_bounds v ω₀ hb_eq hi₁_lt hi₂_lt; omega
      · have ha := extreme_index_bounds v ω₀ ha_eq hj₁_lt hj₂_lt
        have hb := extreme_index_bounds v ω₀ hb_eq hj₁_lt hj₂_lt; omega
    have hc₁ := coeff_add_eq_of_one_sided_lt v hp hq ω₀ false hi₁_eq hj₁_eq hi₁_lt hj₁_lt
    have hc₂ := coeff_add_eq_of_one_sided_lt v hp hq ω₀ true hi₂_eq hj₂_eq hi₂_lt hj₂_lt
    refine ⟨i₁ + j₁, add_mem_support_of_val_eq v hi₁_s hj₁_s hc₁,
      i₂ + j₂, add_mem_support_of_val_eq v hi₂_s hj₂_s hc₂, hk_lt.ne, ?_, ?_⟩
    · rw [tropicalTopEval_mul, tropicalTerm_add_eq v p q ω₀ hc₁, hi₁_eq, hj₁_eq]
    · rw [tropicalTopEval_mul, tropicalTerm_add_eq v p q ω₀ hc₂, hi₂_eq, hj₂_eq]

/-- Multiplying by a nonzero constant `C c` preserves tropical roots. -/
theorem isTropicalRoot_C_mul_iff (v : AddValuation K (WithTop Γ)) {c : K} (hc : c ≠ 0)
    (p : K[X]) (ω₀ : Γ) : IsTropicalRoot v (C c * p) ω₀ ↔ IsTropicalRoot v p ω₀ := by
  rcases eq_or_ne p 0 with rfl | hp; · simp
  have h0 : ¬ IsTropicalRoot v (C c) ω₀ := by
    simpa only [← monomial_zero_left] using not_isTropicalRoot_monomial v 0 c ω₀
  simp [isTropicalRoot_mul_iff v (C_ne_zero.mpr hc) hp ω₀, h0]

/-- A point `ω₀ : Γ` is a tropical root of a multiset product of nonzero polynomials if and only
if it is a tropical root of at least one factor. -/
theorem isTropicalRoot_multiset_prod_iff (v : AddValuation K (WithTop Γ)) {s : Multiset K[X]}
    (hs : ∀ p ∈ s, p ≠ 0) (ω₀ : Γ) :
    IsTropicalRoot v s.prod ω₀ ↔ ∃ p ∈ s, IsTropicalRoot v p ω₀ := by
  induction s using Multiset.induction_on with
  | empty => rw [Multiset.prod_zero]; convert not_isTropicalRoot_monomial v 0 (1 : K) ω₀; simp
  | cons p s ih =>
    have hp : p ≠ 0 := hs p (Multiset.mem_cons_self p s)
    have hs' : ∀ q ∈ s, q ≠ 0 := fun q hq ↦ hs q (Multiset.mem_cons_of_mem hq)
    rw [Multiset.prod_cons, isTropicalRoot_mul_iff v hp
      (Multiset.prod_ne_zero fun h0 ↦ hs' 0 h0 rfl) ω₀, ih hs']; simp

end TropicalRootAlgebra

/-! ### Bend-Locus Equivalence (`IsTropicalRoot ↔ ¬ DifferentiableAt`) -/

section BendLocusEquivalence

variable {K : Type*} [Field K]

private theorem tropicalEval_eq_inf' (v : AddValuation K (WithTop ℝ)) {p : K[X]}
    (hp : p ≠ 0) (ω : ℝ) :
    tropicalEval v p ω =
      p.support.inf' (support_nonempty.mpr hp) fun i ↦ (v (p.coeff i)).untop₀ + (i : ℝ) * ω := by
  have hterm : ∀ i ∈ p.support,
      tropicalTerm v p ω i = (((v (p.coeff i)).untop₀ + (i : ℝ) * ω : ℝ) : WithTop ℝ) := by
    intro i hi
    have hv_eq : v (p.coeff i) = ((v (p.coeff i)).untop₀ : WithTop ℝ) :=
      (WithTop.coe_untop₀_of_ne_top (v.ne_top_iff.mpr (mem_support_iff.mp hi))).symm
    conv_lhs => rw [tropicalTerm_apply, nsmul_eq_mul, hv_eq, ← WithTop.coe_add]
  refine le_antisymm (Finset.le_inf' _ _ fun i hi ↦
    WithTop.coe_le_coe.mp ((tropicalEval_le_of_mem_support v hi).trans_eq (hterm i hi))) ?_
  rw [le_tropicalEval_iff v hp]; intro i hi; rw [hterm i hi, WithTop.coe_le_coe]
  exact Finset.inf'_le (fun j ↦ (v (p.coeff j)).untop₀ + (j : ℝ) * ω) hi

private theorem tropicalTerm_eq_topEval_iff_real (v : AddValuation K (WithTop ℝ)) {p : K[X]}
    (hp : p ≠ 0) (ω₀ : ℝ) {i : ℕ} (hi : i ∈ p.support) :
    tropicalTerm v p ω₀ i = tropicalTopEval v p ω₀ ↔
      (v (p.coeff i)).untop₀ + (i : ℝ) * ω₀ = tropicalEval v p ω₀ := by
  have hv_eq : v (p.coeff i) = ((v (p.coeff i)).untop₀ : WithTop ℝ) :=
    (WithTop.coe_untop₀_of_ne_top (v.ne_top_iff.mpr (mem_support_iff.mp hi))).symm
  conv_lhs =>
    rw [tropicalTopEval_eq_coe_tropicalEval v hp ω₀, tropicalTerm_apply, nsmul_eq_mul, hv_eq,
      ← WithTop.coe_add, WithTop.coe_eq_coe]

private theorem eventually_lt_of_lt_at {g : ℕ → ℝ → ℝ} (hg : ∀ i, Continuous (g i))
    (ω₀ : ℝ) (i₀ : ℕ) (S : Finset ℕ) (hlt : ∀ i ∈ S, g i₀ ω₀ < g i ω₀) :
    ∀ᶠ ω in 𝓝 ω₀, ∀ i ∈ S, g i₀ ω < g i ω :=
  (eventually_all_finset S).mpr fun i hi ↦
    (hg i₀).continuousAt.eventually_lt (hg i).continuousAt (hlt i hi)

private theorem eventuallyEq_tropicalEval_Ioi_Iio (v : AddValuation K (WithTop ℝ)) {p : K[X]}
    (hp : p ≠ 0) (ω₀ : ℝ) (hroot : IsTropicalRoot v p ω₀) :
    ∃ i_min i_max : ℕ, i_min < i_max ∧
      (∀ᶠ ω in 𝓝[>] ω₀, tropicalEval v p ω = (v (p.coeff i_min)).untop₀ + (i_min : ℝ) * ω) ∧
      tropicalEval v p ω₀ = (v (p.coeff i_min)).untop₀ + (i_min : ℝ) * ω₀ ∧
      (∀ᶠ ω in 𝓝[<] ω₀, tropicalEval v p ω = (v (p.coeff i_max)).untop₀ + (i_max : ℝ) * ω) ∧
      tropicalEval v p ω₀ = (v (p.coeff i_max)).untop₀ + (i_max : ℝ) * ω₀ := by
  classical
  have hp_supp := support_nonempty.mpr hp
  let g : ℕ → ℝ → ℝ := fun i ω ↦ (v (p.coeff i)).untop₀ + (i : ℝ) * ω
  have hf_eq : ∀ ω, tropicalEval v p ω = p.support.inf' hp_supp (fun i ↦ g i ω) :=
    tropicalEval_eq_inf' v hp
  have hg_cont : ∀ i, Continuous (g i) := fun i ↦
    continuous_const.add (continuous_const.mul continuous_id)
  let A : Finset ℕ := p.support.filter fun i ↦ g i ω₀ = tropicalEval v p ω₀
  obtain ⟨j, hj, k, hk, hjk, hj_eq, hk_eq⟩ := hroot
  have hjA : j ∈ A :=
    Finset.mem_filter.mpr ⟨hj, (tropicalTerm_eq_topEval_iff_real v hp ω₀ hj).mp hj_eq⟩
  have hkA : k ∈ A :=
    Finset.mem_filter.mpr ⟨hk, (tropicalTerm_eq_topEval_iff_real v hp ω₀ hk).mp hk_eq⟩
  have hA : A.Nonempty := ⟨j, hjA⟩
  have hev_side : ∀ isMax : Bool,
      let i₀ := if h : isMax then A.max' hA else A.min' hA
      (∀ᶠ ω in 𝓝[if isMax then Set.Iio ω₀ else Set.Ioi ω₀] ω₀,
        tropicalEval v p ω = g i₀ ω) ∧ tropicalEval v p ω₀ = g i₀ ω₀ := by
    intro isMax
    let i₀ : ℕ := if h : isMax then A.max' hA else A.min' hA
    have hi₀_mem : i₀ ∈ A := by cases isMax <;> simp [i₀, Finset.min'_mem, Finset.max'_mem]
    have hi₀_eq : g i₀ ω₀ = tropicalEval v p ω₀ := (Finset.mem_filter.mp hi₀_mem).2
    have hev : ∀ᶠ ω in 𝓝 ω₀, ∀ i ∈ p.support \ A, g i₀ ω < g i ω := by
      refine eventually_lt_of_lt_at hg_cont ω₀ i₀ (p.support \ A) fun i hi ↦ ?_
      rw [Finset.mem_sdiff, Finset.mem_filter, not_and] at hi
      rw [hi₀_eq]; refine lt_of_le_of_ne ?_ (Ne.symm (hi.2 hi.1))
      rw [hf_eq]; exact Finset.inf'_le (fun m ↦ g m ω₀) hi.1
    refine ⟨?_, hi₀_eq.symm⟩
    filter_upwards [nhdsWithin_le_nhds hev, self_mem_nhdsWithin] with ω hω hmem
    rw [hf_eq]
    refine le_antisymm (Finset.inf'_le (fun m ↦ g m ω) (Finset.mem_filter.mp hi₀_mem).1)
      (Finset.le_inf' _ _ fun i hi ↦ ?_)
    by_cases hiA : i ∈ A
    · have hi_eq : g i ω₀ = tropicalEval v p ω₀ := (Finset.mem_filter.mp hiA).2
      have hdiff : g i ω - g i₀ ω = ((i : ℝ) - (i₀ : ℝ)) * (ω - ω₀) := by
        dsimp only [g]; linear_combination hi_eq - hi₀_eq
      refine sub_nonneg.mp (hdiff ▸ ?_)
      cases isMax
      · exact mul_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr (A.min'_le i hiA)))
          (sub_nonneg.mpr (le_of_lt hmem))
      · exact mul_nonneg_of_nonpos_of_nonpos
          (sub_nonpos.mpr (Nat.cast_le.mpr (A.le_max' i hiA))) (sub_nonpos.mpr (le_of_lt hmem))
    · exact (hω i (Finset.mem_sdiff.mpr ⟨hi, hiA⟩)).le
  obtain ⟨hright, hright0⟩ := hev_side false
  obtain ⟨hleft, hleft0⟩ := hev_side true
  have hlt_nat : A.min' hA < A.max' hA := by
    have h1 := A.min'_le j hjA; have h2 := A.le_max' j hjA
    have h3 := A.min'_le k hkA; have h4 := A.le_max' k hkA; omega
  exact ⟨A.min' hA, A.max' hA, hlt_nat, hright, hright0, hleft, hleft0⟩

private theorem deriv_eq_of_eventuallyEq_within {f : ℝ → ℝ} {s : Set ℝ} {ω₀ v₀ c : ℝ}
    (hs : UniqueDiffWithinAt ℝ s ω₀) (hf : DifferentiableAt ℝ f ω₀)
    (hev : ∀ᶠ ω in 𝓝[s] ω₀, f ω = v₀ + c * ω) (h0 : f ω₀ = v₀ + c * ω₀) :
    deriv f ω₀ = c := by
  have hg : HasDerivAt (fun ω : ℝ ↦ v₀ + c * ω) c ω₀ := by
    simpa using ((hasDerivAt_id ω₀).const_mul c).const_add v₀
  simpa using congrArg (fun L : ℝ →L[ℝ] ℝ ↦ L 1)
    (hs.eq (hf.hasDerivAt.hasDerivWithinAt (s := s))
      (hg.hasDerivWithinAt.congr_of_eventuallyEq hev h0))

/-- **Bend-locus equivalence**: for `p ≠ 0` and `v : AddValuation K (WithTop ℝ)`, `ω₀ : ℝ` is a
tropical root of `p` iff `ω ↦ tropicalEval v p ω` is not differentiable at `ω₀`. -/
theorem isTropicalRoot_iff_not_differentiableAt (v : AddValuation K (WithTop ℝ)) {p : K[X]}
    (hp : p ≠ 0) (ω₀ : ℝ) :
    IsTropicalRoot v p ω₀ ↔ ¬ DifferentiableAt ℝ (tropicalEval v p) ω₀ := by
  classical
  have hp_supp := support_nonempty.mpr hp
  let g : ℕ → ℝ → ℝ := fun i ω ↦ (v (p.coeff i)).untop₀ + (i : ℝ) * ω
  have hf_eq : ∀ ω, tropicalEval v p ω = p.support.inf' hp_supp (fun i ↦ g i ω) :=
    tropicalEval_eq_inf' v hp
  have hg_cont : ∀ i, Continuous (g i) := fun i ↦
    continuous_const.add (continuous_const.mul continuous_id)
  constructor
  · intro hroot hdiff
    obtain ⟨i_min, i_max, hlt_nat, hright, hright0, hleft, hleft0⟩ :=
      eventuallyEq_tropicalEval_Ioi_Iio v hp ω₀ hroot
    have hd_min := deriv_eq_of_eventuallyEq_within (uniqueDiffWithinAt_Ioi ω₀) hdiff hright hright0
    have hd_max := deriv_eq_of_eventuallyEq_within (uniqueDiffWithinAt_Iio ω₀) hdiff hleft hleft0
    exact (Nat.cast_injective.ne hlt_nat.ne) (hd_min.symm.trans hd_max)
  · intro hnot; by_contra hnot_root
    obtain ⟨i₀, hi₀, hi₀_eq⟩ := Finset.exists_mem_eq_inf' hp_supp (fun i ↦ g i ω₀)
    have hev : ∀ᶠ ω in 𝓝 ω₀, ∀ i ∈ p.support.erase i₀, g i₀ ω < g i ω := by
      refine eventually_lt_of_lt_at hg_cont ω₀ i₀ (p.support.erase i₀) fun i hi ↦ ?_
      rw [Finset.mem_erase] at hi
      refine lt_of_le_of_ne (hi₀_eq ▸ Finset.inf'_le (fun m ↦ g m ω₀) hi.2) fun heq ↦ ?_
      apply hnot_root; refine ⟨i₀, hi₀, i, hi.2, hi.1.symm, ?_, ?_⟩
      · rw [tropicalTerm_eq_topEval_iff_real v hp ω₀ hi₀, hf_eq, hi₀_eq]
      · rw [tropicalTerm_eq_topEval_iff_real v hp ω₀ hi.2, hf_eq, hi₀_eq, heq]
    have hev_eq : ∀ᶠ ω in 𝓝 ω₀, tropicalEval v p ω = g i₀ ω := by
      filter_upwards [hev] with ω hω
      rw [hf_eq]; refine le_antisymm (Finset.inf'_le (fun m ↦ g m ω) hi₀)
        (Finset.le_inf' _ _ fun i hi ↦ ?_)
      rcases eq_or_ne i i₀ with rfl | hii₀
      · exact le_rfl
      · exact (hω i (Finset.mem_erase.mpr ⟨hii₀, hi⟩)).le
    have hg_deriv : HasDerivAt (g i₀) (i₀ : ℝ) ω₀ := by
      simpa [g] using ((hasDerivAt_id ω₀).const_mul (i₀ : ℝ)).const_add ((v (p.coeff i₀)).untop₀)
    exact hnot (hg_deriv.differentiableAt.congr_of_eventuallyEq hev_eq)

end BendLocusEquivalence

/-! ### Rationality and Finiteness of Tropical Roots -/

section Rationality

variable {K : Type*} [Field K]

/-- Every real tropical root of `v.castReal` for a `WithTop ℚ`-valued valuation `v` is rational. -/
theorem exists_rat_eq_of_isTropicalRoot_castReal (v : AddValuation K (WithTop ℚ)) {p : K[X]}
    {ω₀ : ℝ} (h : IsTropicalRoot v.castReal p ω₀) : ∃ q : ℚ, (q : ℝ) = ω₀ := by
  obtain ⟨j, hj, k, hk, hjk, hj_eq, hk_eq⟩ := h
  obtain ⟨qj, hqj⟩ := WithTop.ne_top_iff_exists.mp (v.ne_top_iff.mpr (mem_support_iff.mp hj))
  obtain ⟨qk, hqk⟩ := WithTop.ne_top_iff_exists.mp (v.ne_top_iff.mpr (mem_support_iff.mp hk))
  have heq_top := hj_eq.trans hk_eq.symm
  rw [tropicalTerm_apply, tropicalTerm_apply, AddValuation.castReal_apply,
    AddValuation.castReal_apply, ← hqj, ← hqk, WithTop.map_coe, WithTop.map_coe,
    nsmul_eq_mul, nsmul_eq_mul, ← WithTop.coe_add, ← WithTop.coe_add,
    WithTop.coe_eq_coe] at heq_top
  refine ⟨(qk - qj) / ((j : ℚ) - (k : ℚ)), ?_⟩
  push_cast; rw [div_eq_iff (sub_ne_zero.mpr (Nat.cast_injective.ne hjk))]; linarith

/-- A rational number `q : ℚ` is a tropical root of `v.castReal` iff it is a root of `v`. -/
@[simp]
theorem isTropicalRoot_castReal_iff (v : AddValuation K (WithTop ℚ)) (p : K[X]) (q : ℚ) :
    IsTropicalRoot v.castReal p (q : ℝ) ↔ IsTropicalRoot v p q := by
  have hinj : Function.Injective (WithTop.map (Rat.cast : ℚ → ℝ)) :=
    WithTop.map_injective Rat.cast_injective
  simp only [isTropicalRoot_iff, tropicalTerm_castReal, tropicalTopEval_castReal, hinj.eq_iff]

end Rationality

section Finiteness

variable {K Γ : Type*} [Field K] [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]

private theorem nsmul_injective_of_pos {d : ℕ} (hd : 0 < d) :
    Function.Injective (fun ω : Γ ↦ d • ω) := by
  have hmono : StrictMono (fun ω : Γ ↦ d • ω) := by
    intro a b hab; dsimp only
    induction d with
    | zero => omega
    | succ m ih =>
      rcases eq_or_ne m 0 with rfl | hm
      · simpa using hab
      · rw [add_nsmul, add_nsmul, one_nsmul, one_nsmul]
        exact add_lt_add (ih (Nat.pos_of_ne_zero hm)) hab
  exact hmono.injective

/-- For any nonzero polynomial `p : K[X]` and additive valuation `v : AddValuation K (WithTop Γ)`,
the set of tropical roots `{ω₀ : Γ | IsTropicalRoot v p ω₀}` is finite. -/
theorem finite_isTropicalRoot (v : AddValuation K (WithTop Γ)) {p : K[X]} (hp : p ≠ 0) :
    {ω₀ : Γ | IsTropicalRoot v p ω₀}.Finite := by
  classical
  rcases Nat.lt_trichotomy p.support.card 1 with hlt | hcard | _
  · exact absurd (support_nonempty.mpr hp)
      (Finset.not_nonempty_iff_eq_empty.mpr (Finset.card_eq_zero.mp (Nat.lt_one_iff.mp hlt)))
  · have hempty : {ω₀ : Γ | IsTropicalRoot v p ω₀} = ∅ := by
      ext ω₀; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨j, hj, k, hk, hjk, -⟩; exact hjk (Finset.card_le_one.mp hcard.le j hj k hk)
    rw [hempty]; exact Set.finite_empty
  · let P : Finset (ℕ × ℕ) := (p.support ×ˢ p.support).filter fun x ↦ x.1 < x.2
    have hsub : {ω₀ : Γ | IsTropicalRoot v p ω₀} ⊆
        ⋃ x ∈ (P : Set (ℕ × ℕ)), {ω₀ : Γ | tropicalTerm v p ω₀ x.1 = tropicalTerm v p ω₀ x.2} := by
      intro ω₀ ⟨j, hj, k, hk, hjk, hj_eq, hk_eq⟩
      rcases lt_or_gt_of_ne hjk with hlt | hlt
      · exact Set.mem_biUnion (x := (j, k))
          (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hj, hk⟩, hlt⟩) (hj_eq.trans hk_eq.symm)
      · exact Set.mem_biUnion (x := (k, j))
          (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hk, hj⟩, hlt⟩) (hk_eq.trans hj_eq.symm)
    refine Set.Finite.subset (P.finite_toSet.biUnion fun x hx ↦ ?_) hsub
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hx
    obtain ⟨⟨hx1, hx2⟩, hx_lt⟩ := hx
    obtain ⟨a₁, ha₁⟩ := WithTop.ne_top_iff_exists.mp (v.ne_top_iff.mpr (mem_support_iff.mp hx1))
    obtain ⟨a₂, ha₂⟩ := WithTop.ne_top_iff_exists.mp (v.ne_top_iff.mpr (mem_support_iff.mp hx2))
    refine Set.Subsingleton.finite fun ω₁ hω₁ ω₂ hω₂ ↦ ?_
    have hdiff : ∀ ω : Γ, tropicalTerm v p ω x.1 = tropicalTerm v p ω x.2 →
        (x.2 - x.1) • ω = a₁ - a₂ := by
      intro ω hω
      rw [tropicalTerm_apply, tropicalTerm_apply, ← ha₁, ← ha₂, ← WithTop.coe_add,
        ← WithTop.coe_add, WithTop.coe_eq_coe] at hω
      have hsplit : x.2 • ω = x.1 • ω + (x.2 - x.1) • ω := by
        rw [← add_nsmul, Nat.add_sub_cancel' hx_lt.le]
      rw [hsplit] at hω
      exact eq_sub_of_add_eq' (add_left_cancel (by
        calc x.1 • ω + (a₂ + (x.2 - x.1) • ω) = a₂ + (x.1 • ω + (x.2 - x.1) • ω) := by abel
          _ = x.1 • ω + a₁ := by rw [← hω, add_comm]))
    exact nsmul_injective_of_pos (Nat.sub_pos_of_lt hx_lt)
      ((hdiff ω₁ hω₁).trans (hdiff ω₂ hω₂).symm)

/-- The finite set of tropical roots of `p : K[X]` in `Γ` with respect to `v` (`∅` when `p = 0`). -/
noncomputable def tropicalRootFinset (v : AddValuation K (WithTop Γ)) (p : K[X]) : Finset Γ := by
  classical exact if hp : p = 0 then ∅ else (finite_isTropicalRoot v hp).toFinset

/-- Membership in `Polynomial.tropicalRootFinset v p` characterizes `Polynomial.IsTropicalRoot`. -/
@[simp, grind =]
theorem mem_tropicalRootFinset_iff (v : AddValuation K (WithTop Γ)) (p : K[X]) (ω₀ : Γ) :
    ω₀ ∈ tropicalRootFinset v p ↔ IsTropicalRoot v p ω₀ := by
  by_cases hp : p = 0 <;> simp [tropicalRootFinset, hp]

/-- Image of `tropicalRootFinset v p` under `Rat.cast` equals `tropicalRootFinset v.castReal p`. -/
theorem tropicalRootFinset_castReal (v : AddValuation K (WithTop ℚ)) (p : K[X]) :
    (tropicalRootFinset v p).image (Rat.cast : ℚ → ℝ) = tropicalRootFinset v.castReal p := by
  ext ω₀; simp only [Finset.mem_image, mem_tropicalRootFinset_iff]
  refine ⟨fun ⟨q, hq, h⟩ ↦ h ▸ (isTropicalRoot_castReal_iff v p q).mpr hq, fun h ↦ ?_⟩
  obtain ⟨q, rfl⟩ := exists_rat_eq_of_isTropicalRoot_castReal v h
  exact ⟨q, (isTropicalRoot_castReal_iff v p q).mp h, rfl⟩

end Finiteness

/-! ### 1D Fundamental Theorem of Tropical Geometry over Puiseux Series -/

section FundamentalTheoremPuiseux

/-- **Fundamental Theorem (soundness direction)**: over any valued field `(L, w)`, the valuation
`ω₀` of any root `r` of a nonzero polynomial `p : L[X]` is a tropical root of `p`. -/
theorem isTropicalRoot_of_isRoot {L Γ : Type*} [Field L] [AddCancelCommMonoid Γ] [LinearOrder Γ]
    [IsOrderedAddMonoid Γ] (w : AddValuation L (WithTop Γ)) {p : L[X]} (hp : p ≠ 0) {r : L}
    (hr : p.IsRoot r) {ω₀ : Γ} (hvr : w r = (ω₀ : WithTop Γ)) : IsTropicalRoot w p ω₀ := by
  by_contra hnot
  obtain ⟨i₀, hi₀, hi₀_eq⟩ := exists_mem_support_tropicalTerm_eq_tropicalTopEval w hp ω₀
  have hterm_val : ∀ i, w (p.coeff i * r ^ i) = tropicalTerm w p ω₀ i := fun i ↦ by
    rw [w.map_mul, w.map_pow, hvr, ← WithTop.coe_nsmul, tropicalTerm_apply]
  have hmin : ∀ i ∈ p.support, i ≠ i₀ → w (p.coeff i₀ * r ^ i₀) < w (p.coeff i * r ^ i) := by
    intro i hi hne; rw [hterm_val i₀, hterm_val i, hi₀_eq]
    exact lt_of_le_of_ne (tropicalTopEval_le w p ω₀ i) fun heq ↦
      hnot ⟨i, hi, i₀, hi₀, hne, heq.symm, hi₀_eq⟩
  have hsum_val := w.map_sum_eq_of_lt (f := fun i ↦ p.coeff i * r ^ i) hi₀ hmin
  have hzero : (∑ i ∈ p.support, p.coeff i * r ^ i) = 0 := by
    simpa [eval_eq_sum, Polynomial.sum] using hr.eq_zero
  rw [hzero, w.map_zero, hterm_val i₀] at hsum_val
  exact (tropicalTerm_ne_top_of_mem_support w p ω₀ hi₀) hsum_val.symm

/-- **1D Fundamental Theorem over Algebraically Closed Valued Fields**: over an algebraically closed
valued field `(L, w)`, `ω₀ : Γ` is a tropical root of `p ≠ 0` iff `p` has a root `r : L` with
`w r = ω₀`. -/
theorem isTropicalRoot_iff_exists_isRoot_of_isAlgClosed {L Γ : Type*} [Field L] [IsAlgClosed L]
    [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ] (w : AddValuation L (WithTop Γ))
    {p : L[X]} (hp : p ≠ 0) (ω₀ : Γ) :
    IsTropicalRoot w p ω₀ ↔ ∃ r : L, p.IsRoot r ∧ w r = (ω₀ : WithTop Γ) := by
  refine ⟨fun hroot ↦ ?_, fun ⟨r, hr, hvr⟩ ↦ isTropicalRoot_of_isRoot w hp hr hvr⟩
  have hlin : ∀ q ∈ p.roots.map (X - C ·), q ≠ 0 := by
    rintro q hq; obtain ⟨r, _, rfl⟩ := Multiset.mem_map.mp hq; exact X_sub_C_ne_zero r
  rw [(IsAlgClosed.splits p).eq_prod_roots,
    isTropicalRoot_C_mul_iff w (leadingCoeff_ne_zero.mpr hp) _ ω₀,
    isTropicalRoot_multiset_prod_iff w hlin ω₀] at hroot
  obtain ⟨q, hq, hq_root⟩ := hroot; obtain ⟨r, hr_mem, rfl⟩ := Multiset.mem_map.mp hq
  rw [isTropicalRoot_X_sub_C_iff] at hq_root; exact ⟨r, (mem_roots hp).mp hr_mem, hq_root⟩

/-- **1D Fundamental Theorem over Puiseux Series (rational exponents)**: for algebraically closed
`K` of characteristic zero, `ω₀ : ℚ` is a tropical root of `p ≠ 0` over `TauCeti.puiseuxField K` iff
`p` has a Puiseux root `r` of order `ω₀`. -/
theorem isTropicalRoot_puiseux_iff_exists_isRoot {K : Type*} [Field K] [IsAlgClosed K] [CharZero K]
    {p : (TauCeti.puiseuxField K)[X]} (hp : p ≠ 0) (ω₀ : ℚ) :
    IsTropicalRoot (TauCeti.puiseuxField.addVal K) p ω₀ ↔
      ∃ r : TauCeti.puiseuxField K,
        p.IsRoot r ∧ TauCeti.puiseuxField.addVal K r = (ω₀ : WithTop ℚ) :=
  isTropicalRoot_iff_exists_isRoot_of_isAlgClosed (TauCeti.puiseuxField.addVal K) hp ω₀

/-- **1D Fundamental Theorem over Puiseux Series (real exponents)**: for algebraically closed `K`
of characteristic zero, `ω₀ : ℝ` is a tropical root of `p ≠ 0` under
`(TauCeti.puiseuxField.addVal K).castReal` iff `p` has a Puiseux root of real-cast order `ω₀`. -/
theorem isTropicalRoot_puiseux_real_iff_exists_isRoot {K : Type*} [Field K] [IsAlgClosed K]
    [CharZero K] {p : (TauCeti.puiseuxField K)[X]} (hp : p ≠ 0) (ω₀ : ℝ) :
    IsTropicalRoot (TauCeti.puiseuxField.addVal K).castReal p ω₀ ↔
      ∃ r : TauCeti.puiseuxField K,
        p.IsRoot r ∧ (TauCeti.puiseuxField.addVal K).castReal r = (ω₀ : WithTop ℝ) := by
  refine ⟨fun hroot ↦ ?_, fun ⟨r, hr, hvr⟩ ↦
    isTropicalRoot_of_isRoot (TauCeti.puiseuxField.addVal K).castReal hp hr hvr⟩
  obtain ⟨q, rfl⟩ := exists_rat_eq_of_isTropicalRoot_castReal (TauCeti.puiseuxField.addVal K) hroot
  rw [isTropicalRoot_castReal_iff] at hroot
  obtain ⟨r, hr, hvr⟩ := (isTropicalRoot_puiseux_iff_exists_isRoot hp q).mp hroot
  exact ⟨r, hr, by rw [AddValuation.castReal_apply, hvr, WithTop.map_coe]⟩

/-- **Bend-locus characterization over Puiseux Series**: for `p ≠ 0` over `TauCeti.puiseuxField K`
(`K` algebraically closed of characteristic zero), non-differentiability of
`tropicalEval (TauCeti.puiseuxField.addVal K).castReal p` characterizes nonzero root orders. -/
theorem not_differentiableAt_tropicalEval_puiseux_iff {K : Type*} [Field K] [IsAlgClosed K]
    [CharZero K] {p : (TauCeti.puiseuxField K)[X]} (hp : p ≠ 0) (ω₀ : ℝ) :
    ¬ DifferentiableAt ℝ (tropicalEval (TauCeti.puiseuxField.addVal K).castReal p) ω₀ ↔
      ∃ r : TauCeti.puiseuxField K,
        r ≠ 0 ∧ p.IsRoot r ∧ (TauCeti.puiseuxField.addVal K).castReal r = (ω₀ : WithTop ℝ) := by
  rw [← isTropicalRoot_iff_not_differentiableAt (TauCeti.puiseuxField.addVal K).castReal hp ω₀,
    isTropicalRoot_puiseux_real_iff_exists_isRoot hp ω₀]
  refine ⟨fun ⟨r, hr, hvr⟩ ↦ ⟨r, fun hr0 ↦ ?_, hr, hvr⟩, fun ⟨r, _, hr, hvr⟩ ↦ ⟨r, hr, hvr⟩⟩
  rw [hr0, AddValuation.map_zero] at hvr; exact WithTop.top_ne_coe hvr

/-! ### Denominator and Ramification-Level Matching -/

/-- The finite set of rational valuations `(TauCeti.puiseuxField.addVal K r).untop₀` of nonzero
roots `r` of `p : (TauCeti.puiseuxField K)[X]`. -/
noncomputable def rootValuationFinset {K : Type*} [Field K] (p : (TauCeti.puiseuxField K)[X]) :
    Finset ℚ := by
  classical exact (p.roots.toFinset.filter (· ≠ 0)).image fun r ↦
    (TauCeti.puiseuxField.addVal K r).untop₀

/-- Membership in `Polynomial.rootValuationFinset p` for `p ≠ 0` characterizes `q : ℚ` being the
valuation of a nonzero Puiseux root of `p`. -/
theorem mem_rootValuationFinset_iff {K : Type*} [Field K] {p : (TauCeti.puiseuxField K)[X]}
    (hp : p ≠ 0) (q : ℚ) :
    q ∈ rootValuationFinset p ↔
      ∃ r : TauCeti.puiseuxField K,
        r ≠ 0 ∧ p.IsRoot r ∧ TauCeti.puiseuxField.addVal K r = (q : WithTop ℚ) := by
  classical
  rw [rootValuationFinset, Finset.mem_image]; constructor
  · rintro ⟨r, hr, rfl⟩; rw [Finset.mem_filter, Multiset.mem_toFinset, mem_roots hp] at hr
    exact ⟨r, hr.2, hr.1,
      (WithTop.coe_untop₀_of_ne_top ((TauCeti.puiseuxField.addVal K).ne_top_iff.mpr hr.2)).symm⟩
  · rintro ⟨r, hr0, hr_root, hvr⟩
    exact ⟨r, Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr ((mem_roots hp).mpr hr_root), hr0⟩,
      by rw [hvr, WithTop.untop₀_coe]⟩

/-- For `p ≠ 0` over `TauCeti.puiseuxField K` (`K` algebraically closed of characteristic zero),
`tropicalRootFinset` coincides with `rootValuationFinset`. -/
theorem tropicalRootFinset_eq_rootValuationFinset {K : Type*} [Field K] [IsAlgClosed K] [CharZero K]
    {p : (TauCeti.puiseuxField K)[X]} (hp : p ≠ 0) :
    tropicalRootFinset (TauCeti.puiseuxField.addVal K) p = rootValuationFinset p := by
  ext q; rw [mem_tropicalRootFinset_iff, mem_rootValuationFinset_iff hp,
    isTropicalRoot_puiseux_iff_exists_isRoot hp q]
  refine ⟨fun ⟨r, hr, hvr⟩ ↦ ⟨r, fun hr0 ↦ ?_, hr, hvr⟩, fun ⟨r, _, hr, hvr⟩ ↦ ⟨r, hr, hvr⟩⟩
  rw [hr0, AddValuation.map_zero] at hvr; exact WithTop.top_ne_coe hvr

/-- Removing `0` from `rootValuationFinset p` agrees with taking the image of nonzero valuations
of nonzero roots of `p`. -/
theorem erase_zero_rootValuationFinset_eq {K : Type*} [Field K]
    (p : (TauCeti.puiseuxField K)[X]) :
    (rootValuationFinset p).erase 0 = by
      classical
      exact (p.roots.toFinset.filter fun r ↦
        r ≠ 0 ∧ TauCeti.puiseuxField.addVal K r ≠ 0).image fun r ↦
          (TauCeti.puiseuxField.addVal K r).untop₀ := by
  classical
  ext q; rw [Finset.mem_erase, rootValuationFinset, Finset.mem_image, Finset.mem_image]; constructor
  · rintro ⟨hq0, r, hr, rfl⟩; rw [Finset.mem_filter] at hr
    exact ⟨r, Finset.mem_filter.mpr ⟨hr.1, hr.2, fun h0 ↦ hq0 (by simp [h0])⟩, rfl⟩
  · rintro ⟨r, hr, rfl⟩; rw [Finset.mem_filter] at hr
    have hne_top := (TauCeti.puiseuxField.addVal K).ne_top_iff.mpr hr.2.1
    refine ⟨fun h0 ↦ hr.2.2 ?_, r, Finset.mem_filter.mpr ⟨hr.1, hr.2.1⟩, rfl⟩
    rw [← WithTop.coe_untop₀_of_ne_top hne_top, h0, WithTop.coe_zero]

/-- **Denominator matching (`Finset.sup'` over nonzero tropical roots)**: the maximum `Rat.den`
over nonzero tropical roots of `p ≠ 0` equals that over nonzero valuations of nonzero roots. -/
theorem sup'_den_nonzero_tropicalRootFinset_eq {K : Type*} [Field K] [IsAlgClosed K] [CharZero K]
    {p : (TauCeti.puiseuxField K)[X]} (hp : p ≠ 0)
    (hne : ((tropicalRootFinset (TauCeti.puiseuxField.addVal K) p).erase 0).Nonempty) :
    ((tropicalRootFinset (TauCeti.puiseuxField.addVal K) p).erase 0).sup' hne Rat.den =
      ((rootValuationFinset p).erase 0).sup'
        (by rwa [← tropicalRootFinset_eq_rootValuationFinset hp]) Rat.den := by
  congr 1; rw [tropicalRootFinset_eq_rootValuationFinset hp]

/-- **Denominator matching (`Finset.sup` over nonzero tropical roots)**: the supremum of `Rat.den`
over nonzero tropical roots of `p ≠ 0` equals that over nonzero valuations of nonzero roots. -/
theorem sup_den_nonzero_tropicalRootFinset_eq {K : Type*} [Field K] [IsAlgClosed K] [CharZero K]
    {p : (TauCeti.puiseuxField K)[X]} (hp : p ≠ 0) :
    ((tropicalRootFinset (TauCeti.puiseuxField.addVal K) p).erase 0).sup Rat.den =
      ((rootValuationFinset p).erase 0).sup Rat.den := by
  rw [tropicalRootFinset_eq_rootValuationFinset hp]

/-- **Denominator matching (`Finset.sup'` over all tropical roots)**: when `p ≠ 0` has a tropical
root, the maximum `Rat.den` over `tropicalRootFinset` equals that over `rootValuationFinset`. -/
theorem sup'_den_tropicalRootFinset_eq {K : Type*} [Field K] [IsAlgClosed K] [CharZero K]
    {p : (TauCeti.puiseuxField K)[X]} (hp : p ≠ 0)
    (hne : (tropicalRootFinset (TauCeti.puiseuxField.addVal K) p).Nonempty) :
    (tropicalRootFinset (TauCeti.puiseuxField.addVal K) p).sup' hne Rat.den =
      (rootValuationFinset p).sup'
        (by rwa [← tropicalRootFinset_eq_rootValuationFinset hp]) Rat.den := by
  congr 1; rw [tropicalRootFinset_eq_rootValuationFinset hp]

/-- If a nonzero Puiseux series `r` lies in `(TauCeti.puiseuxField.levelEmbedding K n).range`,
then the denominator of `(TauCeti.puiseuxField.addVal K r).untop₀` divides `n`. -/
theorem den_dvd_of_mem_range_levelEmbedding {K : Type*} [Field K] {n : ℕ+}
    {r : TauCeti.puiseuxField K} (hr0 : r ≠ 0)
    (hn : r ∈ (TauCeti.puiseuxField.levelEmbedding K n).range) :
    (TauCeti.puiseuxField.addVal K r).untop₀.den ∣ (n : ℕ) := by
  obtain ⟨f, rfl⟩ := hn; have hf0 : f ≠ 0 := fun h0 ↦ hr0 (by simp [h0])
  have hval : (TauCeti.puiseuxField.addVal K (TauCeti.puiseuxField.levelEmbedding K n f)).untop₀ =
      (f.order : ℚ) / (n : ℕ) := by
    rw [TauCeti.puiseuxField.addVal_levelEmbedding, ← HahnSeries.order_eq_orderTop_of_ne_zero hf0,
      WithTop.map_coe, WithTop.untop₀_coe]
  change (TauCeti.puiseuxField.addVal K
    (TauCeti.puiseuxField.levelEmbedding K n f)).untop₀.den ∣ (n : ℕ)
  rw [hval, ← Int.cast_natCast (n : ℕ), ← Rat.divInt_eq_div]
  exact Int.natCast_dvd_natCast.mp (Rat.den_dvd f.order (n : ℕ))

/-- If `r` is a root of `p : (TauCeti.puiseuxField K)[X]` with `p.coeff 0 ≠ 0` lying in
`(TauCeti.puiseuxField.levelEmbedding K n).range`, its order denominator divides `n`. -/
theorem den_dvd_of_isRoot_mem_range_levelEmbedding {K : Type*} [Field K]
    {p : (TauCeti.puiseuxField K)[X]} (hc0 : p.coeff 0 ≠ 0) {n : ℕ+}
    {r : TauCeti.puiseuxField K} (hr : p.IsRoot r)
    (hn : r ∈ (TauCeti.puiseuxField.levelEmbedding K n).range) :
    (TauCeti.puiseuxField.addVal K r).untop₀.den ∣ (n : ℕ) := by
  refine den_dvd_of_mem_range_levelEmbedding (fun hr0 ↦ ?_) hn
  rw [hr0, IsRoot, ← coeff_zero_eq_eval_zero] at hr; exact hc0 hr

/-- If every nonzero root of `p ≠ 0` lies in level `n`, then every tropical root `ω₀` of `p` has
`ω₀.den ∣ n`. -/
theorem den_dvd_of_mem_tropicalRootFinset {K : Type*} [Field K] [IsAlgClosed K] [CharZero K]
    {p : (TauCeti.puiseuxField K)[X]} (hp : p ≠ 0) {n : ℕ+}
    (hroots : ∀ r : TauCeti.puiseuxField K,
      r ≠ 0 → p.IsRoot r → r ∈ (TauCeti.puiseuxField.levelEmbedding K n).range)
    {ω₀ : ℚ} (hω : ω₀ ∈ tropicalRootFinset (TauCeti.puiseuxField.addVal K) p) :
    ω₀.den ∣ (n : ℕ) := by
  rw [tropicalRootFinset_eq_rootValuationFinset hp, mem_rootValuationFinset_iff hp] at hω
  obtain ⟨r, hr0, hr_root, hvr⟩ := hω
  have hden := den_dvd_of_mem_range_levelEmbedding hr0 (hroots r hr0 hr_root)
  rwa [hvr, WithTop.untop₀_coe] at hden

/-- If every nonzero root of `p ≠ 0` lies in level `n`, then the maximum denominator `Rat.den` over
nonzero tropical roots of `p` divides `n`. -/
theorem sup'_den_nonzero_tropicalRootFinset_dvd {K : Type*} [Field K] [IsAlgClosed K] [CharZero K]
    {p : (TauCeti.puiseuxField K)[X]} (hp : p ≠ 0) {n : ℕ+}
    (hroots : ∀ r : TauCeti.puiseuxField K,
      r ≠ 0 → p.IsRoot r → r ∈ (TauCeti.puiseuxField.levelEmbedding K n).range)
    (hne : ((tropicalRootFinset (TauCeti.puiseuxField.addVal K) p).erase 0).Nonempty) :
    ((tropicalRootFinset (TauCeti.puiseuxField.addVal K) p).erase 0).sup' hne Rat.den ∣
      (n : ℕ) := by
  obtain ⟨ω₀, hω₀, heq⟩ := Finset.exists_mem_eq_sup' hne Rat.den
  rw [heq]; exact den_dvd_of_mem_tropicalRootFinset hp hroots (Finset.mem_of_mem_erase hω₀)

end FundamentalTheoremPuiseux

/-! ### Concrete Witnesses over `TauCeti.puiseuxField ℂ` and Sharpness Counterexample -/

section Witnesses

/-- **Intended-domain witness (fractional slope `1 / 2`)**: over `TauCeti.puiseuxField ℂ`,
`X ^ 2 - C (single ℂ 1 (2 * Complex.I)) * X - C (single ℂ 1 1)` has unique tropical root `1 / 2`
and admits a nonzero Puiseux root of valuation `1 / 2`. -/
theorem exists_unique_tropicalRoot_half_puiseux_complex :
    ∃ p : (TauCeti.puiseuxField ℂ)[X],
      p ≠ 0 ∧
      (∀ ω₀ : ℚ, IsTropicalRoot (TauCeti.puiseuxField.addVal ℂ) p ω₀ ↔ ω₀ = 1 / 2) ∧
      (∃ r : TauCeti.puiseuxField ℂ,
        r ≠ 0 ∧ p.IsRoot r ∧
          TauCeti.puiseuxField.addVal ℂ r = ((1 / 2 : ℚ) : WithTop ℚ)) := by
  let a : TauCeti.puiseuxField ℂ := TauCeti.puiseuxField.single ℂ 1 (2 * Complex.I)
  let b : TauCeti.puiseuxField ℂ := TauCeti.puiseuxField.single ℂ 1 1
  let p : (TauCeti.puiseuxField ℂ)[X] := X ^ 2 - C a * X - C b
  let v := TauCeti.puiseuxField.addVal ℂ
  have ha_ne : a ≠ 0 := by simp [a, Complex.I_ne_zero]
  have hb_ne : b ≠ 0 := by simp [b]
  have hva : v a = ((1 : ℚ) : WithTop ℚ) :=
    TauCeti.puiseuxField.addVal_single 1 (by simp [Complex.I_ne_zero])
  have hvb : v b = ((1 : ℚ) : WithTop ℚ) := TauCeti.puiseuxField.addVal_single 1 one_ne_zero
  have hc0 : p.coeff 0 = -b := by simp [p, coeff_X_pow]
  have hc1 : p.coeff 1 = -a := by simp [p, coeff_X_pow]
  have hc2 : p.coeff 2 = 1 := by simp [p, coeff_X_pow]
  have hp_ne : p ≠ 0 := fun h0 ↦
    (one_ne_zero : (1 : TauCeti.puiseuxField ℂ) ≠ 0) (by simpa [h0] using hc2.symm)
  have hsupp : p.support = {0, 1, 2} := by
    ext k; rw [mem_support_iff]
    rcases k with _ | _ | _ | k <;> simp [p, coeff_X_pow, ha_ne, hb_ne]
  have hterm0 : ∀ ω : ℚ, tropicalTerm v p ω 0 = ((1 : ℚ) : WithTop ℚ) := fun ω ↦ by
    rw [tropicalTerm_apply, hc0]; simp [hvb]
  have hterm1 : ∀ ω : ℚ, tropicalTerm v p ω 1 = ((1 + ω : ℚ) : WithTop ℚ) := fun ω ↦ by
    rw [tropicalTerm_apply, hc1, v.map_neg, hva, one_smul, ← WithTop.coe_add]
  have hterm2 : ∀ ω : ℚ, tropicalTerm v p ω 2 = ((2 * ω : ℚ) : WithTop ℚ) := fun ω ↦ by
    rw [tropicalTerm_apply, hc2]; simp [nsmul_eq_mul]
  have hnot_one : ∀ ω : ℚ, tropicalTerm v p ω 1 ≠ tropicalTopEval v p ω := fun ω heq ↦ by
    have hle0 := WithTop.coe_le_coe.mp
      ((hterm1 ω ▸ heq.symm ▸ tropicalTopEval_le v p ω 0).trans_eq (hterm0 ω))
    have hle2 := WithTop.coe_le_coe.mp
      ((hterm1 ω ▸ heq.symm ▸ tropicalTopEval_le v p ω 2).trans_eq (hterm2 ω))
    linarith
  have hroot_iff : ∀ ω₀ : ℚ, IsTropicalRoot v p ω₀ ↔ ω₀ = 1 / 2 := by
    intro ω₀; constructor
    · rintro ⟨j, hj, k, hk, hjk, hj_eq, hk_eq⟩; rw [hsupp] at hj hk
      rcases (by simpa using hj : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl <;>
        rcases (by simpa using hk : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl <;>
        first
        | exact absurd rfl hjk | exact absurd hj_eq (hnot_one ω₀) | exact absurd hk_eq (hnot_one ω₀)
        | (have h02 := hj_eq.trans hk_eq.symm
           rw [hterm0, hterm2, WithTop.coe_eq_coe] at h02; linarith)
    · rintro rfl
      have heval : tropicalTopEval v p (1 / 2) = ((1 : ℚ) : WithTop ℚ) := by
        refine le_antisymm ((tropicalTopEval_le v p (1 / 2) 0).trans_eq (hterm0 (1 / 2))) ?_
        rw [le_tropicalTopEval_iff, hsupp]; intro i hi
        rcases (by simpa using hi : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
        · rw [hterm0]
        · rw [hterm1, WithTop.coe_le_coe]; norm_num
        · rw [hterm2, WithTop.coe_le_coe]; norm_num
      exact ⟨0, by rw [hsupp]; simp, 2, by rw [hsupp]; simp, by decide,
        by rw [hterm0, heval], by rw [hterm2, heval]; norm_num⟩
  obtain ⟨r, hr, hvr⟩ :=
    (isTropicalRoot_puiseux_iff_exists_isRoot hp_ne (1 / 2)).mp ((hroot_iff (1 / 2)).mpr rfl)
  refine ⟨p, hp_ne, hroot_iff, ⟨r, fun hr0 ↦ ?_, hr, hvr⟩⟩
  rw [hr0, AddValuation.map_zero] at hvr; exact WithTop.top_ne_coe hvr

/-- **Intended-domain witness (integer slope `1`)**: over `TauCeti.puiseuxField ℂ`,
`X ^ 2 - C (single ℂ 1 (2 * Complex.I)) * X - C (single ℂ 2 1)` has unique tropical root `1`
and admits the nonzero Puiseux root `single ℂ 1 Complex.I` of valuation `1`. -/
theorem exists_unique_tropicalRoot_one_puiseux_complex :
    ∃ p : (TauCeti.puiseuxField ℂ)[X],
      p ≠ 0 ∧
      (∀ ω₀ : ℚ, IsTropicalRoot (TauCeti.puiseuxField.addVal ℂ) p ω₀ ↔ ω₀ = 1) ∧
      (∃ r : TauCeti.puiseuxField ℂ,
        r ≠ 0 ∧ p.IsRoot r ∧
          TauCeti.puiseuxField.addVal ℂ r = (1 : WithTop ℚ)) := by
  let r₀ : TauCeti.puiseuxField ℂ := TauCeti.puiseuxField.single ℂ 1 Complex.I
  let p : (TauCeti.puiseuxField ℂ)[X] :=
    X ^ 2 - C (TauCeti.puiseuxField.single ℂ 1 (2 * Complex.I)) * X -
      C (TauCeti.puiseuxField.single ℂ 2 1)
  let v := TauCeti.puiseuxField.addVal ℂ
  have hr₀_ne : r₀ ≠ 0 := by simp [r₀, Complex.I_ne_zero]
  have hvr₀ : v r₀ = ((1 : ℚ) : WithTop ℚ) :=
    TauCeti.puiseuxField.addVal_single 1 Complex.I_ne_zero
  have hp_eq : p = (X - C r₀) * (X - C r₀) := by
    have h2r : (2 : TauCeti.puiseuxField ℂ) * r₀ =
        TauCeti.puiseuxField.single ℂ 1 (2 * Complex.I) := Subtype.ext <| by
      rw [two_mul, IntermediateField.coe_add, TauCeti.puiseuxField.coe_single,
        ← HahnSeries.single_add, ← two_mul, ← TauCeti.puiseuxField.coe_single]
    have hr_sq : r₀ * r₀ = -TauCeti.puiseuxField.single ℂ 2 1 := Subtype.ext <| by
      rw [IntermediateField.coe_mul, IntermediateField.coe_neg, TauCeti.puiseuxField.coe_single,
        TauCeti.puiseuxField.coe_single, HahnSeries.single_mul_single, one_add_one_eq_two,
        Complex.I_mul_I, ← HahnSeries.single_neg]
    dsimp [p]; rw [← h2r, ← neg_eq_iff_eq_neg.mpr hr_sq, map_neg, map_mul, map_ofNat, map_mul]; ring
  have hp_ne : p ≠ 0 := by rw [hp_eq]; exact mul_ne_zero (X_sub_C_ne_zero r₀) (X_sub_C_ne_zero r₀)
  refine ⟨p, hp_ne, fun ω₀ ↦ ?_, ⟨r₀, hr₀_ne, ?_, by rw [← WithTop.coe_one]; exact hvr₀⟩⟩
  · rw [hp_eq, isTropicalRoot_mul_iff v (X_sub_C_ne_zero r₀) (X_sub_C_ne_zero r₀) ω₀, or_self,
      isTropicalRoot_X_sub_C_iff, hvr₀, WithTop.coe_eq_coe, eq_comm]
  · rw [hp_eq, IsRoot, eval_mul, eval_sub, eval_X, eval_C, sub_self, mul_zero]

/-- **Sharpness counterexample**: `0 : (TauCeti.puiseuxField ℂ)[X]` has nonzero root
`single ℂ 1 1` of valuation `1`, yet `1` is not a tropical root of `0`, showing `p ≠ 0` is
necessary in `isTropicalRoot_of_isRoot` and `isTropicalRoot_puiseux_iff_exists_isRoot`. -/
theorem exists_isRoot_addVal_not_isTropicalRoot_zero :
    ∃ r : TauCeti.puiseuxField ℂ,
      r ≠ 0 ∧ (0 : (TauCeti.puiseuxField ℂ)[X]).IsRoot r ∧
        TauCeti.puiseuxField.addVal ℂ r = (1 : WithTop ℚ) ∧
        ¬ IsTropicalRoot (TauCeti.puiseuxField.addVal ℂ) (0 : (TauCeti.puiseuxField ℂ)[X]) 1 := by
  refine ⟨TauCeti.puiseuxField.single ℂ 1 1, by simp, by simp,
    TauCeti.puiseuxField.addVal_single 1 one_ne_zero, not_isTropicalRoot_zero _ 1⟩

end Witnesses

end Polynomial
