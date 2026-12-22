module

public import PaperLib.Probability.MarkovChain.FiniteMixing
public import PaperLib.Probability.MarkovChain.RelaxationTime
public import PaperLib.Probability.MarkovProcess.ContinuousMixing
public import PaperLib.Probability.MarkovProcess.MatrixUniformization

import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Basic.Real.Pointwise
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# Reversible Continuous-Time Markov Semigroups, Spectral Gaps, and Pointwise Mixing Bounds

Detailed balance, stationarity, and irreducibility criteria for finite-state continuous-time
Markov semigroups `NormedSpace.exp (t • Q)`; sharp discrete-time pointwise reversible mixing bounds
via weighted $\ell^2(\pi)$ spectral contraction; the canonical continuous-time spectral gap
`Matrix.markovSpectralGap` with rate-independence and positive-homogeneity laws; Saloff-Coste's
pointwise continuous-time reversible mixing inequality via lazy Poisson uniformization; and
generator-semigroup entrywise and row-norm exponential decay bounds.

## Main declarations

* `Matrix.vecMul_eq_zero_of_isReversibleMeasure`,
  `Matrix.IsMarkovGenerator.vecMul_eq_zero_of_isReversibleMeasure`,
  `Matrix.isReversibleMeasure_exp_smul`, `Matrix.detailedBalance_exp_smul`,
  `Matrix.isStationaryMeasure_exp_smul`, `Matrix.sum_stationary_mul_exp_smul`,
  `Matrix.IsMarkovGenerator.isStationaryMeasure_of_isReversibleMeasure`,
  `Matrix.pos_of_isIrreducible_uniformizedChain`,
  `Matrix.pos_of_isIrreducible_uniformizedChain_of_isReversibleMeasure`,
  `Matrix.isIrreducible_uniformizedChain_of_offDiag_pos`,
  `Matrix.uniformizedChain_two_mul_eq_lazyChain`.
* `Matrix.abs_pow_sub_stationary_le_sqrt_sub`, `Matrix.abs_pow_sub_stationary_le`.
* `Matrix.markovSpectralGap`, `Matrix.markovSpectralGap_def`, `Matrix.markovSpectralGap_zero`,
  `Matrix.markovSpectralGap_eq_zero_of_subsingleton`, `Matrix.markovSpectralGap_eq_sInf`,
  `Matrix.markovSpectralGap_eq`, `Matrix.markovSpectralGap_smul`,
  `Matrix.markovSpectralGap_nonneg`, `Matrix.markovSpectralGap_pos`,
  `Matrix.abs_exp_smul_sub_stationary_le_sqrt_sub`, `Matrix.abs_exp_smul_sub_stationary_le`.
* `Matrix.mul_exp_smul_apply_eq_sum_sub_const`, `Matrix.exp_smul_mul_apply_eq_sum_sub_const`,
  `Matrix.sum_abs_row_of_isMarkovGenerator`, `Matrix.abs_mul_exp_smul_le`,
  `Matrix.abs_exp_smul_mul_le`, `Matrix.abs_mul_exp_smul_le_departureRate`,
  `Matrix.sum_abs_mul_exp_smul_row_le`, `Matrix.sum_abs_exp_smul_mul_row_le`.
* `Matrix.isReversibleMeasure_flipGeneratorFinTwo`,
  `Matrix.markovSpectralGap_flipGeneratorFinTwo`,
  `Matrix.markovSpectralGap_flipGeneratorFinTwo_pos`,
  `Matrix.abs_exp_smul_flipGeneratorFinTwo_sub_half_le`,
  `Matrix.not_tendsto_exp_smul_zero_sub_half`.

## References

* Adam Bobrowski, Elżbieta Ratajczyk, *From snapping out Brownian motions to Walsh's spider
  processes on star-like graphs*, arXiv:2406.16800 (2025) (source licensed under CC BY 4.0).
-/

open scoped BigOperators Matrix Pointwise Topology
open Filter Finset ProbabilityTheory

namespace Matrix

/-! ### 1. Detailed balance, stationarity, and irreducibility of uniformized semigroups -/

section ReversibilityFintype
variable {S : Type*} [Fintype S]

/-- Every reversible measure for a matrix `Q` with zero row sums satisfies `π ᵥ* Q = 0`. -/
public theorem vecMul_eq_zero_of_isReversibleMeasure {Q : Matrix S S ℝ}
    (hrow : ∀ i, ∑ j, Q i j = 0) {π : S → ℝ} (hrev : IsReversibleMeasure Q π) : π ᵥ* Q = 0 := by
  ext j; simp only [vecMul, dotProduct, Pi.zero_apply]
  calc ∑ i : S, π i * Q i j = ∑ i : S, π j * Q j i := sum_congr rfl fun i _ ↦ hrev i j
    _ = π j * ∑ i : S, Q j i := (mul_sum ..).symm
    _ = 0 := by rw [hrow j, mul_zero]

/-- Every reversible measure for a Markov generator `Q` satisfies `π ᵥ* Q = 0`. -/
public theorem IsMarkovGenerator.vecMul_eq_zero_of_isReversibleMeasure {Q : Matrix S S ℝ}
    (hQ : Q.IsMarkovGenerator) {π : S → ℝ} (hrev : IsReversibleMeasure Q π) : π ᵥ* Q = 0 :=
  Matrix.vecMul_eq_zero_of_isReversibleMeasure hQ.row_sum hrev

end ReversibilityFintype

section LazyUniformizedChain
variable {S : Type*} [DecidableEq S]

/-- Doubling the uniformization rate produces the lazy chain:
`Q.uniformizedChain (2 * c) = (Q.uniformizedChain c).lazyChain`. -/
public theorem uniformizedChain_two_mul_eq_lazyChain (Q : Matrix S S ℝ) (c : ℝ) :
    Q.uniformizedChain (2 * c) = (Q.uniformizedChain c).lazyChain := by
  ext i j
  by_cases hij : i = j
  · subst hij
    simp only [uniformizedChain_diag, lazyChain_apply, ↓reduceIte, mul_inv]
    ring
  · simp only [uniformizedChain_of_ne Q _ hij, lazyChain_apply, hij, ↓reduceIte, zero_add, mul_inv]
    ring

end LazyUniformizedChain

section ReversibilityAndStationarity
variable {S : Type*} [Fintype S] [DecidableEq S]

/-- Detailed balance for `Q` transfers to `NormedSpace.exp (t • Q)` for every `t : ℝ`. -/
public theorem isReversibleMeasure_exp_smul {Q : Matrix S S ℝ} {π : S → ℝ}
    (hrev : IsReversibleMeasure Q π) (t : ℝ) :
    IsReversibleMeasure (NormedSpace.exp (t • Q)) π := by
  intro x y
  have hrevP : IsReversibleMeasure (Q.uniformizedChain 1) π :=
    (isReversibleMeasure_iff _ _).mpr
      ((detailedBalance_uniformizedChain_iff Q one_ne_zero π).mpr
        ((isReversibleMeasure_iff _ _).mp hrev))
  have hlhs := (hasSum_exp_smul_uniformizedChain_apply Q one_ne_zero t x y).mul_left (π x)
  have hrhs := (hasSum_exp_smul_uniformizedChain_apply Q one_ne_zero t y x).mul_left (π y)
  refine hlhs.unique (hrhs.congr_fun fun n ↦ ?_)
  have hdb : π x * (Q.uniformizedChain 1 ^ n) x y = π y * (Q.uniformizedChain 1 ^ n) y x :=
    (hrevP.pow n) x y
  linear_combination Real.exp (-(1 * t)) * ((1 * t) ^ n / (n.factorial : ℝ)) * hdb

/-- Pointwise detailed-balance equation for `NormedSpace.exp (t • Q)`. -/
public theorem detailedBalance_exp_smul {Q : Matrix S S ℝ} {π : S → ℝ}
    (hrev : IsReversibleMeasure Q π) (t : ℝ) (x y : S) :
    π x * NormedSpace.exp (t • Q) x y = π y * NormedSpace.exp (t • Q) y x :=
  isReversibleMeasure_exp_smul hrev t x y

/-- If `π ᵥ* Q = 0`, then `π` is a stationary measure for `NormedSpace.exp (t • Q)` for all `t`. -/
public theorem isStationaryMeasure_exp_smul {Q : Matrix S S ℝ} {π : S → ℝ}
    (hπ : π ᵥ* Q = 0) (t : ℝ) :
    IsStationaryMeasure (NormedSpace.exp (t • Q)) π :=
  (isStationaryMeasure_iff _ _).mpr (vecMul_exp_smul_eq_self_of_vecMul_eq_zero hπ t)

/-- Entrywise stationarity `∑ i, π i * exp (t • Q) i j = π j` when `π ᵥ* Q = 0`. -/
public theorem sum_stationary_mul_exp_smul {Q : Matrix S S ℝ} {π : S → ℝ} (hπ : π ᵥ* Q = 0)
    (t : ℝ) (j : S) : ∑ i : S, π i * NormedSpace.exp (t • Q) i j = π j :=
  congrFun (vecMul_exp_smul_eq_self_of_vecMul_eq_zero hπ t) j

/-- Every reversible measure for a Markov generator `Q` is stationary for `exp (t • Q)`. -/
public theorem IsMarkovGenerator.isStationaryMeasure_of_isReversibleMeasure {Q : Matrix S S ℝ}
    (hQ : Q.IsMarkovGenerator) {π : S → ℝ} (hrev : IsReversibleMeasure Q π) (t : ℝ) :
    IsStationaryMeasure (NormedSpace.exp (t • Q)) π :=
  isStationaryMeasure_exp_smul (hQ.vecMul_eq_zero_of_isReversibleMeasure hrev) t

/-- Strict positivity of any stationary probability distribution of a generator with an
irreducible uniformized chain at rate `c ≠ 0`. -/
public theorem pos_of_isIrreducible_uniformizedChain {Q : Matrix S S ℝ} {c : ℝ} (hc : c ≠ 0)
    (hIrr : (Q.uniformizedChain c).IsIrreducible) {π : S → ℝ} (hπ : IsProbDist π)
    (hstat : π ᵥ* Q = 0) : ∀ x : S, 0 < π x :=
  hπ.pos_of_isIrreducible_of_isStationaryMeasure hIrr
    ((isStationaryMeasure_uniformizedChain_iff Q hc π).mpr hstat)

/-- Strict positivity of any reversible probability distribution of a Markov generator with an
irreducible uniformized chain at rate `c ≠ 0`. -/
public theorem pos_of_isIrreducible_uniformizedChain_of_isReversibleMeasure {Q : Matrix S S ℝ}
    (hQ : Q.IsMarkovGenerator) {c : ℝ} (hc : c ≠ 0) (hIrr : (Q.uniformizedChain c).IsIrreducible)
    {π : S → ℝ} (hπ : IsProbDist π) (hrev : IsReversibleMeasure Q π) : ∀ x : S, 0 < π x :=
  pos_of_isIrreducible_uniformizedChain hc hIrr hπ (hQ.vecMul_eq_zero_of_isReversibleMeasure hrev)

/-- Off-diagonal positivity criterion: if every off-diagonal entry of a Markov generator `Q` is
strictly positive and `c > 0` dominates `Q.maxDepartureRate`, then `Q.uniformizedChain c` is
irreducible. -/
public theorem isIrreducible_uniformizedChain_of_offDiag_pos [Nonempty S] {Q : Matrix S S ℝ}
    (hQ : Q.IsMarkovGenerator) (hoff : ∀ i j : S, i ≠ j → 0 < Q i j) {c : ℝ} (hc0 : 0 < c)
    (hc : Q.maxDepartureRate ≤ c) : (Q.uniformizedChain c).IsIrreducible := by
  have hP : IsStochasticMatrix (Q.uniformizedChain c) :=
    isStochasticMatrix_uniformizedChain hQ hc0 ((maxDepartureRate_le_iff Q c).mp hc)
  rw [isIrreducible_iff_forall_hasAccess hP.nonneg]
  intro i j
  by_cases hij : i = j
  · subst hij
    by_cases hN : Nontrivial S
    · obtain ⟨k, hki⟩ := exists_ne i
      have hik : 0 < Q.uniformizedChain c i k := by
        rw [uniformizedChain_of_ne Q c hki.symm]
        exact mul_pos (inv_pos.mpr hc0) (hoff i k hki.symm)
      have hki' : 0 < Q.uniformizedChain c k i := by
        rw [uniformizedChain_of_ne Q c hki]
        exact mul_pos (inv_pos.mpr hc0) (hoff k i hki)
      refine ⟨2, by omega, ?_⟩
      simpa [pow_one] using pow_apply_add_pos_of_pos hP.nonneg (m := 1) (n := 1)
        (by simpa [pow_one] using hik) (by simpa [pow_one] using hki')
    · rw [not_nontrivial_iff_subsingleton] at hN
      have hdep : Q.departureRate i = 0 := by
        rw [departureRate_def]
        exact sum_eq_zero fun x hx ↦ absurd (Subsingleton.elim x i) (ne_of_mem_erase hx)
      refine ⟨1, le_rfl, ?_⟩
      rw [pow_one, uniformizedChain_diag, hQ.diag_eq_neg_departureRate i, hdep]
      norm_num
  · refine ⟨1, le_rfl, ?_⟩
    rw [pow_one, uniformizedChain_of_ne Q c hij]
    exact mul_pos (inv_pos.mpr hc0) (hoff i j hij)

end ReversibilityAndStationarity

/-! ### 2. Sharp discrete-time entrywise reversible mixing bounds -/

section DiscreteEntrywiseBound
variable {S : Type*} [Fintype S] [DecidableEq S]

/-- Sharp entrywise discrete-time reversible bound: for any reversible row-stochastic matrix `P`
with strictly positive stationary probability law `π`,
`|(P ^ n) i j - π j| ≤ √((1 - π i) * π j / π i) * P.secondEigenvalueAbs ^ n`. -/
public theorem abs_pow_sub_stationary_le_sqrt_sub {P : Matrix S S ℝ} (hP : IsStochasticMatrix P)
    {π : S → ℝ} (hrev : IsReversibleMeasure P π) (hπ : IsProbDist π) (hπpos : ∀ x, 0 < π x)
    (n : ℕ) (i j : S) :
    |(P ^ n) i j - π j| ≤ √((1 - π i) * π j / π i) * P.secondEigenvalueAbs ^ n := by
  set f : S → ℝ := pointwiseTestFun π i
  have hsingle : π j * (P ^ n *ᵥ f) j ^ 2 ≤ l2Inner π (P ^ n *ᵥ f) (P ^ n *ᵥ f) := by
    rw [l2Inner_def]
    simpa only [sq] using single_le_sum
      (fun y _ ↦ mul_nonneg (hπpos y).le (mul_self_nonneg ((P ^ n *ᵥ f) y))) (mem_univ j)
  have hcontr : l2Inner π (P ^ n *ᵥ f) (P ^ n *ᵥ f) ≤
      P.secondEigenvalueAbs ^ (2 * n) * ((1 - π i) / π i) :=
    l2Inner_pointwiseTestFun_self hπ (hπpos i) ▸
      l2Inner_pow_mulVec_le hP hrev hπ hπpos n (l2Inner_pointwiseTestFun_one hπ (hπpos i))
  have hval : π j * (P ^ n *ᵥ f) j ^ 2 = ((P ^ n) i j - π j) ^ 2 / π j := by
    rw [pow_mulVec_pointwiseTestFun hP hrev hπpos n i j]
    have hjne : π j ≠ 0 := (hπpos j).ne'
    field_simp [hjne]
  have hsq : ((P ^ n) i j - π j) ^ 2 ≤
      ((1 - π i) * π j / π i) * (P.secondEigenvalueAbs ^ n) ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_right (hsingle.trans hcontr) (hπpos j).le
    rw [hval, div_mul_cancel₀ _ (hπpos j).ne'] at hmul
    exact hmul.trans_eq (by rw [← pow_mul, mul_comm n 2]; ring)
  have h1sub : 0 ≤ 1 - π i := sub_nonneg.mpr
    ((single_le_sum (fun y _ ↦ hπ.nonneg y) (mem_univ i)).trans_eq hπ.sum_eq_one)
  have hrad : 0 ≤ (1 - π i) * π j / π i :=
    div_nonneg (mul_nonneg h1sub (hπpos j).le) (hπpos i).le
  have hrhs_nn : 0 ≤ √((1 - π i) * π j / π i) * P.secondEigenvalueAbs ^ n :=
    mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg (secondEigenvalueAbs_nonneg P) n)
  rw [← abs_of_nonneg hrhs_nn, ← sq_le_sq]
  exact hsq.trans_eq (by rw [mul_pow, Real.sq_sqrt hrad])

/-- Entrywise discrete-time reversible bound (Saloff-Coste form):
`|(P ^ n) i j - π j| ≤ √(π j / π i) * P.secondEigenvalueAbs ^ n`. -/
public theorem abs_pow_sub_stationary_le {P : Matrix S S ℝ} (hP : IsStochasticMatrix P)
    {π : S → ℝ} (hrev : IsReversibleMeasure P π) (hπ : IsProbDist π) (hπpos : ∀ x, 0 < π x)
    (n : ℕ) (i j : S) :
    |(P ^ n) i j - π j| ≤ √(π j / π i) * P.secondEigenvalueAbs ^ n := by
  refine (abs_pow_sub_stationary_le_sqrt_sub hP hrev hπ hπpos n i j).trans ?_
  refine mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt ?_)
    (pow_nonneg (secondEigenvalueAbs_nonneg P) n)
  exact div_le_div_of_nonneg_right (by nlinarith [hπpos i, hπpos j]) (hπpos i).le

end DiscreteEntrywiseBound

/-! ### 3. Continuous-time spectral gap and Saloff-Coste pointwise mixing bound -/

section ContinuousSpectralGap
variable {S : Type*} [Fintype S] [DecidableEq S]

/-- Continuous-time spectral gap of a matrix `Q : Matrix S S ℝ`: the infimum of `- Re(μ)` over
complex roots `μ ≠ 0` of `(Q.map Complex.ofReal).charpoly` (including `0` when `0` has algebraic
multiplicity at least `2`, and defaulting to `0` on state spaces of cardinality at most `1`). -/
@[expose] public noncomputable def markovSpectralGap (Q : Matrix S S ℝ) : ℝ :=
  sInf {s : ℝ | ∃ μ : ℂ, ((μ ≠ 0 ∧ (Q.map Complex.ofReal).charpoly.IsRoot μ) ∨
    (μ = 0 ∧ 2 ≤ (Q.map Complex.ofReal).charpoly.rootMultiplicity 0)) ∧ s = -μ.re}

/-- Definitional expansion of `Matrix.markovSpectralGap`. -/
public theorem markovSpectralGap_def (Q : Matrix S S ℝ) :
    Q.markovSpectralGap = sInf {s : ℝ | ∃ μ : ℂ,
      ((μ ≠ 0 ∧ (Q.map Complex.ofReal).charpoly.IsRoot μ) ∨
        (μ = 0 ∧ 2 ≤ (Q.map Complex.ofReal).charpoly.rootMultiplicity 0)) ∧ s = -μ.re} := rfl

private lemma markovSpectralGap_set_finite (Q : Matrix S S ℝ) :
    {s : ℝ | ∃ μ : ℂ, ((μ ≠ 0 ∧ (Q.map Complex.ofReal).charpoly.IsRoot μ) ∨
      (μ = 0 ∧ 2 ≤ (Q.map Complex.ofReal).charpoly.rootMultiplicity 0)) ∧ s = -μ.re}.Finite := by
  have h1 : (((Q.map Complex.ofReal).charpoly.roots.toFinset : Set ℂ).image
      (fun μ : ℂ ↦ -μ.re)).Finite :=
    (Q.map Complex.ofReal).charpoly.roots.toFinset.finite_toSet.image (fun μ : ℂ ↦ -μ.re)
  refine (h1.union (Set.finite_singleton 0)).subset ?_
  rintro s ⟨μ, hcond, rfl⟩
  rcases hcond with ⟨_, hr⟩ | ⟨rfl, _⟩
  · refine Or.inl ⟨μ, ?_, rfl⟩
    rw [Finset.mem_coe, Multiset.mem_toFinset,
      Polynomial.mem_roots (Q.map Complex.ofReal).charpoly_monic.ne_zero]
    exact hr
  · simp

/-- The zero matrix on any finite state space has `markovSpectralGap = 0`. -/
@[simp, grind =] public theorem markovSpectralGap_zero :
    (0 : Matrix S S ℝ).markovSpectralGap = 0 := by
  have hmap0 : (0 : Matrix S S ℝ).map Complex.ofReal = (0 : Matrix S S ℂ) := by ext; simp
  rw [markovSpectralGap_def, hmap0]
  by_cases hcard : 2 ≤ Fintype.card S
  · have hset : {s : ℝ | ∃ μ : ℂ, ((μ ≠ 0 ∧ (0 : Matrix S S ℂ).charpoly.IsRoot μ) ∨
        (μ = 0 ∧ 2 ≤ (0 : Matrix S S ℂ).charpoly.rootMultiplicity 0)) ∧ s = -μ.re} = {0} := by
      ext s; rw [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨μ, (⟨hμ0, hr⟩ | ⟨rfl, _⟩), rfl⟩
        · rw [charpoly_zero, Polynomial.IsRoot.def, Polynomial.eval_pow, Polynomial.eval_X,
            pow_eq_zero_iff'] at hr
          exact absurd hr.1 hμ0
        · simp
      · rintro rfl
        refine ⟨0, Or.inr ⟨rfl, ?_⟩, by simp⟩
        have hrm0 : (0 : Matrix S S ℂ).charpoly.rootMultiplicity 0 = Fintype.card S := by
          simpa [charpoly_zero] using Polynomial.rootMultiplicity_X_sub_C_pow (0 : ℂ)
            (Fintype.card S)
        omega
    rw [hset, csInf_singleton]
  · have hset : {s : ℝ | ∃ μ : ℂ, ((μ ≠ 0 ∧ (0 : Matrix S S ℂ).charpoly.IsRoot μ) ∨
        (μ = 0 ∧ 2 ≤ (0 : Matrix S S ℂ).charpoly.rootMultiplicity 0)) ∧ s = -μ.re} = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      rintro s ⟨μ, (⟨hμ0, hr⟩ | ⟨rfl, hm⟩), _⟩
      · rw [charpoly_zero, Polynomial.IsRoot.def, Polynomial.eval_pow, Polynomial.eval_X,
          pow_eq_zero_iff'] at hr
        exact hμ0 hr.1
      · have hrm0 : (0 : Matrix S S ℂ).charpoly.rootMultiplicity 0 = Fintype.card S := by
          simpa [charpoly_zero] using Polynomial.rootMultiplicity_X_sub_C_pow (0 : ℂ)
            (Fintype.card S)
        omega
    rw [hset, Real.sInf_empty]

/-- On a subsingleton state space, any matrix with zero row sums has `markovSpectralGap = 0`. -/
public theorem markovSpectralGap_eq_zero_of_subsingleton [Subsingleton S] {Q : Matrix S S ℝ}
    (hrow : ∀ i, ∑ j, Q i j = 0) : Q.markovSpectralGap = 0 := by
  have hQ0 : Q = 0 := by
    ext i j
    rcases Subsingleton.elim i j with rfl
    have hsum := hrow i
    rw [sum_eq_single i (fun k _ hki ↦ absurd (Subsingleton.elim k i) hki)
      (fun hi ↦ absurd (mem_univ i) hi)] at hsum
    exact hsum
  rw [hQ0, markovSpectralGap_zero]

private lemma charpoly_map_ofReal (M : Matrix S S ℝ) :
    (M.map Complex.ofReal).charpoly = M.charpoly.map Complex.ofRealHom := by
  rw [show M.map Complex.ofReal = M.map ⇑Complex.ofRealHom from rfl]
  exact Matrix.charpoly_map M Complex.ofRealHom

private lemma rootMultiplicity_map_ofReal (M : Matrix S S ℝ) (x : ℝ) :
    (M.map Complex.ofReal).charpoly.rootMultiplicity (x : ℂ) = M.charpoly.rootMultiplicity x := by
  rw [charpoly_map_ofReal M, show (x : ℂ) = Complex.ofRealHom x from rfl]
  exact (Polynomial.eq_rootMultiplicity_map Complex.ofReal_injective x).symm

private lemma isRoot_map_ofReal_iff (M : Matrix S S ℝ) (x : ℝ) :
    (M.map Complex.ofReal).charpoly.IsRoot (x : ℂ) ↔ M.charpoly.IsRoot x := by
  rw [charpoly_map_ofReal M, Polynomial.IsRoot.def, Polynomial.IsRoot.def,
    show (x : ℂ) = Complex.ofRealHom x from rfl, Polynomial.eval_map_apply]
  exact map_eq_zero_iff Complex.ofRealHom Complex.ofReal_injective

private lemma charpoly_affine_comp {K : Type*} [Field K] (A : Matrix S S K) {a : K} (ha : a ≠ 0)
    (b : K) :
    (b • (1 : Matrix S S K) + a • A).charpoly =
      Polynomial.C (a ^ Fintype.card S) *
        A.charpoly.comp (Polynomial.C a⁻¹ * Polynomial.X + Polynomial.C (-a⁻¹ * b)) := by
  let φ : Polynomial K →+* Polynomial K :=
    Polynomial.compRingHom (Polynomial.C a⁻¹ * Polynomial.X + Polynomial.C (-a⁻¹ * b))
  have hmat : (b • (1 : Matrix S S K) + a • A).charmatrix =
      (Polynomial.C a) • (φ.mapMatrix A.charmatrix) := by
    refine Matrix.ext fun i j ↦ ?_
    by_cases hij : i = j
    · subst hij
      simp only [charmatrix_apply_eq, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq,
        smul_eq_mul, mul_one, RingHom.mapMatrix_apply, Matrix.map_apply, φ,
        Polynomial.coe_compRingHom, Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp]
      rw [mul_sub, mul_add, ← mul_assoc, ← Polynomial.C_mul, mul_inv_cancel₀ ha, Polynomial.C_1,
        one_mul, ← Polynomial.C_mul, ← Polynomial.C_mul]
      have hb_eq : a * (-a⁻¹ * b) = -b := by field_simp [ha]
      rw [hb_eq, Polynomial.C_add, Polynomial.C_neg]
      ring
    · simp only [charmatrix_apply_ne _ _ _ hij, Matrix.add_apply, Matrix.smul_apply,
        Matrix.one_apply_ne hij, smul_eq_mul, mul_zero, zero_add, RingHom.mapMatrix_apply,
        Matrix.map_apply, φ, Polynomial.coe_compRingHom, Polynomial.neg_comp, Polynomial.C_comp]
      rw [mul_neg, ← Polynomial.C_mul]
  rw [Matrix.charpoly, hmat, Matrix.det_smul, ← RingHom.map_det, ← Matrix.charpoly, ← map_pow]
  rfl

private lemma charpoly_uniformizedChain_complex (Q : Matrix S S ℝ) {c : ℝ} (hc : c ≠ 0) :
    ((Q.uniformizedChain c).map Complex.ofReal).charpoly =
      Polynomial.C ((c : ℂ)⁻¹ ^ Fintype.card S) *
        (Q.map Complex.ofReal).charpoly.comp
          (Polynomial.C (c : ℂ) * Polynomial.X + Polynomial.C (-(c : ℂ))) := by
  have hmap : (Q.uniformizedChain c).map Complex.ofReal =
      (1 : ℂ) • (1 : Matrix S S ℂ) + (c : ℂ)⁻¹ • Q.map Complex.ofReal := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [uniformizedChain_diag]
    · simp [uniformizedChain_of_ne Q c hij, Matrix.one_apply_ne hij]
  have hcC : ((c : ℂ))⁻¹ ≠ 0 := inv_ne_zero (Complex.ofReal_ne_zero.mpr hc)
  rw [hmap, charpoly_affine_comp (Q.map Complex.ofReal) hcC 1]
  simp [inv_inv]

private lemma isRoot_uniformizedChain_complex_iff (Q : Matrix S S ℝ) {c : ℝ} (hc : c ≠ 0) (z : ℂ) :
    ((Q.uniformizedChain c).map Complex.ofReal).charpoly.IsRoot z ↔
      (Q.map Complex.ofReal).charpoly.IsRoot ((c : ℂ) * (z - 1)) := by
  have hcC : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc
  rw [charpoly_uniformizedChain_complex Q hc, Polynomial.IsRoot.def, Polynomial.IsRoot.def,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp, Polynomial.eval_add,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_C,
    mul_eq_zero, or_iff_right (pow_ne_zero _ (inv_ne_zero hcC)),
    show (c : ℂ) * z + -(c : ℂ) = (c : ℂ) * (z - 1) by ring]

private lemma rootMultiplicity_uniformizedChain_complex_one (Q : Matrix S S ℝ) {c : ℝ}
    (hc : c ≠ 0) :
    ((Q.uniformizedChain c).map Complex.ofReal).charpoly.rootMultiplicity 1 =
      (Q.map Complex.ofReal).charpoly.rootMultiplicity 0 := by
  have hcC : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc
  have hC0 : Polynomial.C ((c : ℂ)⁻¹ ^ Fintype.card S) ≠ (0 : Polynomial ℂ) :=
    Polynomial.C_ne_zero.mpr (pow_ne_zero _ (inv_ne_zero hcC))
  have hcomp0 : (Q.map Complex.ofReal).charpoly.comp
      (Polynomial.C (c : ℂ) * Polynomial.X + Polynomial.C (-(c : ℂ))) ≠ 0 := by
    intro h0
    have h1 := congrArg Polynomial.leadingCoeff (charpoly_uniformizedChain_complex Q hc)
    rw [h0, mul_zero, ((Q.uniformizedChain c).map Complex.ofReal).charpoly_monic.leadingCoeff] at h1
    exact one_ne_zero h1
  rw [charpoly_uniformizedChain_complex Q hc,
    Polynomial.rootMultiplicity_mul (mul_ne_zero hC0 hcomp0), Polynomial.rootMultiplicity_C,
    zero_add,
    Polynomial.rootMultiplicity_comp_C_mul_X_add_C _ (c : ℂ) (-(c : ℂ)) 1 (IsUnit.mk0 _ hcC)]
  ring_nf

/-- Positive scalar homogeneity of `Matrix.markovSpectralGap`: for any `r ≥ 0` and any square
real matrix `Q`, `(r • Q).markovSpectralGap = r * Q.markovSpectralGap`. -/
public theorem markovSpectralGap_smul (Q : Matrix S S ℝ) {r : ℝ} (hr : 0 ≤ r) :
    (r • Q).markovSpectralGap = r * Q.markovSpectralGap := by
  rcases hr.eq_or_lt with rfl | hr0
  · simp [zero_smul]
  · let U : Set ℝ := {s : ℝ | ∃ μ : ℂ,
      ((μ ≠ 0 ∧ (Q.map Complex.ofReal).charpoly.IsRoot μ) ∨
        (μ = 0 ∧ 2 ≤ (Q.map Complex.ofReal).charpoly.rootMultiplicity 0)) ∧ s = -μ.re}
    let Ur : Set ℝ := {s : ℝ | ∃ μ : ℂ,
      ((μ ≠ 0 ∧ ((r • Q).map Complex.ofReal).charpoly.IsRoot μ) ∨
        (μ = 0 ∧ 2 ≤ ((r • Q).map Complex.ofReal).charpoly.rootMultiplicity 0)) ∧ s = -μ.re}
    have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr0.ne'
    have hcp : ((r • Q).map Complex.ofReal).charpoly =
        Polynomial.C ((r : ℂ) ^ Fintype.card S) *
          (Q.map Complex.ofReal).charpoly.comp
            (Polynomial.C (r : ℂ)⁻¹ * Polynomial.X + Polynomial.C 0) := by
      have hmap : (r • Q).map Complex.ofReal =
          (0 : ℂ) • (1 : Matrix S S ℂ) + (r : ℂ) • Q.map Complex.ofReal := by
        ext i j; simp
      simpa [hmap] using charpoly_affine_comp (Q.map Complex.ofReal) hrC 0
    have hroot (z : ℂ) : ((r • Q).map Complex.ofReal).charpoly.IsRoot z ↔
        (Q.map Complex.ofReal).charpoly.IsRoot ((r : ℂ)⁻¹ * z) := by
      rw [hcp, Polynomial.IsRoot.def, Polynomial.IsRoot.def, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X, Polynomial.eval_C, mul_eq_zero,
        or_iff_right (pow_ne_zero _ hrC), add_zero]
    have hrm : ((r • Q).map Complex.ofReal).charpoly.rootMultiplicity 0 =
        (Q.map Complex.ofReal).charpoly.rootMultiplicity 0 := by
      have hC0 : Polynomial.C ((r : ℂ) ^ Fintype.card S) ≠ (0 : Polynomial ℂ) :=
        Polynomial.C_ne_zero.mpr (pow_ne_zero _ hrC)
      have hcomp0 : (Q.map Complex.ofReal).charpoly.comp
          (Polynomial.C (r : ℂ)⁻¹ * Polynomial.X + Polynomial.C 0) ≠ 0 := by
        intro h0
        have h1 := congrArg Polynomial.leadingCoeff hcp
        rw [h0, mul_zero, ((r • Q).map Complex.ofReal).charpoly_monic.leadingCoeff] at h1
        exact one_ne_zero h1
      rw [hcp, Polynomial.rootMultiplicity_mul (mul_ne_zero hC0 hcomp0),
        Polynomial.rootMultiplicity_C, zero_add,
        Polynomial.rootMultiplicity_comp_C_mul_X_add_C _ (r : ℂ)⁻¹ 0 0
          (IsUnit.mk0 _ (inv_ne_zero hrC)), mul_zero, add_zero]
    have hset : Ur = r • U := by
      ext s
      simp only [Ur, U, Set.mem_smul_set, smul_eq_mul, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨μ, hcond, rfl⟩
        refine ⟨-((r : ℂ)⁻¹ * μ).re, ⟨(r : ℂ)⁻¹ * μ, ?_, rfl⟩, ?_⟩
        · rcases hcond with ⟨hμ0, hr_root⟩ | ⟨rfl, hm⟩
          · exact Or.inl ⟨mul_ne_zero (inv_ne_zero hrC) hμ0, (hroot μ).mp hr_root⟩
          · rw [hrm] at hm; exact Or.inr ⟨mul_zero _, hm⟩
        · rw [← Complex.ofReal_inv, Complex.re_ofReal_mul]; field_simp [hr0.ne']
      · rintro ⟨_, ⟨ν, hcond, rfl⟩, rfl⟩
        refine ⟨(r : ℂ) * ν, ?_, ?_⟩
        · rcases hcond with ⟨hν0, hr_root⟩ | ⟨rfl, hm⟩
          · refine Or.inl ⟨mul_ne_zero hrC hν0, (hroot ((r : ℂ) * ν)).mpr ?_⟩
            rwa [← mul_assoc, inv_mul_cancel₀ hrC, one_mul]
          · rw [hrm]; exact Or.inr ⟨mul_zero _, hm⟩
        · rw [Complex.re_ofReal_mul]; ring
    change sInf Ur = r * sInf U
    rw [hset, Real.sInf_smul_of_nonneg hr0.le, smul_eq_mul]

/-- Every Markov generator `Q` has `0 ≤ Q.markovSpectralGap` (every eigenvalue has nonpositive
real part). -/
public theorem markovSpectralGap_nonneg {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator) :
    0 ≤ Q.markovSpectralGap := by
  by_cases hE : IsEmpty S
  · have hQ0 : Q = 0 := by ext i; exact (IsEmpty.false i).elim
    rw [hQ0, markovSpectralGap_zero]
  · have : Nonempty S := not_isEmpty_iff.mp hE
    set c : ℝ := Q.maxDepartureRate + 1
    have hc0 : 0 < c := by linarith [maxDepartureRate_nonneg hQ.isMetzler]
    have hP : IsStochasticMatrix (Q.uniformizedChain c) :=
      isStochasticMatrix_uniformizedChain hQ hc0 fun i ↦
        (departureRate_le_maxDepartureRate Q i).trans (by dsimp only [c]; linarith)
    refine Real.sInf_nonneg ?_
    rintro s ⟨μ, hcond, rfl⟩
    rcases hcond with ⟨_, hr⟩ | ⟨rfl, _⟩
    · set z : ℂ := 1 + (c : ℂ)⁻¹ * μ
      have hz_root : ((Q.uniformizedChain c).map Complex.ofReal).charpoly.IsRoot z := by
        rw [isRoot_uniformizedChain_complex_iff Q hc0.ne']
        have hz_eq : (c : ℂ) * (z - 1) = μ := by
          dsimp only [z]; rw [add_sub_cancel_left, ← mul_assoc,
            mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hc0.ne'), one_mul]
        rwa [hz_eq]
      have hz_norm : ‖z‖ ≤ 1 := norm_le_one_of_mem_spectrum_of_isStochasticMatrix hP
        (Matrix.mem_spectrum_iff_isRoot_charpoly.mpr hz_root)
      have hz_re : z.re ≤ 1 := (Complex.re_le_norm z).trans hz_norm
      have hre_eq : z.re = 1 + c⁻¹ * μ.re := by
        dsimp only [z]
        rw [Complex.add_re, Complex.one_re, ← Complex.ofReal_inv, Complex.re_ofReal_mul]
      have hcinv_pos : 0 < c⁻¹ := inv_pos.mpr hc0
      have hmul_nonpos : c⁻¹ * μ.re ≤ 0 := by linarith
      have hμ_nonpos : μ.re ≤ 0 := nonpos_of_mul_nonpos_right hmul_nonpos hcinv_pos
      linarith
    · simp

/-- Real-root characterization of `markovSpectralGap` when `Q` is reversible with respect to a
strictly positive measure `π`: all complex eigenvalues are real, so `Q.markovSpectralGap` equals
the infimum over real roots of `Q.charpoly`. -/
public theorem markovSpectralGap_eq_sInf {Q : Matrix S S ℝ} {π : S → ℝ}
    (hrev : IsReversibleMeasure Q π) (hπpos : ∀ x, 0 < π x) :
    Q.markovSpectralGap = sInf {s : ℝ | (s ≠ 0 ∧ Q.charpoly.IsRoot (-s)) ∨
      (s = 0 ∧ 2 ≤ Q.charpoly.rootMultiplicity 0)} := by
  rw [markovSpectralGap_def]
  congr 1; ext s; simp only [Set.mem_ofPred_eq]
  have hrm0 : (Q.map Complex.ofReal).charpoly.rootMultiplicity (0 : ℂ) =
      Q.charpoly.rootMultiplicity (0 : ℝ) := by
    simpa using rootMultiplicity_map_ofReal Q 0
  constructor
  · rintro ⟨μ, hcond, rfl⟩
    rcases hcond with ⟨hμ0, hr⟩ | ⟨rfl, hm⟩
    · have him : μ.im = 0 := im_eq_zero_of_mem_spectrum_of_isReversibleMeasure hrev hπpos
        (Matrix.mem_spectrum_iff_isRoot_charpoly.mpr hr)
      have hμeq : ((μ.re : ℝ) : ℂ) = μ := Complex.ext rfl him.symm
      refine Or.inl ⟨neg_ne_zero.mpr fun hre0 ↦ hμ0 (by rw [← hμeq, hre0]; rfl), ?_⟩
      rw [neg_neg, ← isRoot_map_ofReal_iff Q μ.re, hμeq]
      exact hr
    · rw [hrm0] at hm; exact Or.inr ⟨by simp, hm⟩
  · rintro (⟨hs0, hr⟩ | ⟨rfl, hm⟩)
    · refine ⟨((-s : ℝ) : ℂ), Or.inl ⟨by exact_mod_cast neg_ne_zero.mpr hs0, ?_⟩, by simp⟩
      exact (isRoot_map_ofReal_iff Q (-s)).mpr hr
    · exact ⟨0, Or.inr ⟨rfl, hrm0 ▸ hm⟩, by simp⟩

/-- Rate-independence of `markovSpectralGap` on `[Nontrivial S]`: for any Markov generator `Q`
reversible with respect to a strictly positive probability law `π` and any clock rate `c > 0`,
`Q.markovSpectralGap = c * (1 - (Q.uniformizedChain c).secondEigenvalue)`. -/
public theorem markovSpectralGap_eq [Nontrivial S] {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator)
    {π : S → ℝ} (hrev : IsReversibleMeasure Q π) (hπ : IsProbDist π) (hπpos : ∀ x, 0 < π x)
    {c : ℝ} (hc0 : 0 < c) :
    Q.markovSpectralGap = c * (1 - (Q.uniformizedChain c).secondEigenvalue) := by
  let U : Set ℝ := {s : ℝ | (s ≠ 0 ∧ Q.charpoly.IsRoot (-s)) ∨
    (s = 0 ∧ 2 ≤ Q.charpoly.rootMultiplicity 0)}
  let T : Set ℝ := {r : ℝ | (r ≠ 1 ∧ (Q.uniformizedChain c).charpoly.IsRoot r) ∨
    (r = 1 ∧ 2 ≤ (Q.uniformizedChain c).charpoly.rootMultiplicity 1)}
  have hcp_real : (Q.uniformizedChain c).charpoly =
      Polynomial.C (c⁻¹ ^ Fintype.card S) *
        Q.charpoly.comp (Polynomial.C c * Polynomial.X + Polynomial.C (-c)) := by
    have hmap : Q.uniformizedChain c = (1 : ℝ) • (1 : Matrix S S ℝ) + c⁻¹ • Q := by
      ext i j; simp [uniformizedChain_apply]
    rw [hmap, charpoly_affine_comp Q (inv_ne_zero hc0.ne') 1]
    simp [inv_inv]
  have hroot_real (r : ℝ) : (Q.uniformizedChain c).charpoly.IsRoot r ↔
      Q.charpoly.IsRoot (c * (r - 1)) := by
    rw [hcp_real, Polynomial.IsRoot.def, Polynomial.IsRoot.def, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_C, mul_eq_zero,
      or_iff_right (pow_ne_zero _ (inv_ne_zero hc0.ne')), show c * r + -c = c * (r - 1) by ring]
  have hrm_real : (Q.uniformizedChain c).charpoly.rootMultiplicity 1 =
      Q.charpoly.rootMultiplicity 0 := by
    have h1 := rootMultiplicity_map_ofReal (Q.uniformizedChain c) 1
    have h0 := rootMultiplicity_map_ofReal Q 0
    have hcplx := rootMultiplicity_uniformizedChain_complex_one Q hc0.ne'
    norm_cast at h1 h0
    omega
  have hbij : (-c) • T = (fun s ↦ s - c) '' U := by
    ext y
    simp only [Set.mem_smul_set, Set.mem_image, smul_eq_mul, T, U, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨r, hcond, rfl⟩
      refine ⟨c * (1 - r), ?_, by ring⟩
      rcases hcond with ⟨hr1, hroot⟩ | ⟨rfl, hm⟩
      · refine Or.inl ⟨mul_ne_zero hc0.ne' (sub_ne_zero.mpr hr1.symm), ?_⟩
        rw [hroot_real] at hroot
        simpa [show -(c * (1 - r)) = c * (r - 1) by ring] using hroot
      · rw [hrm_real] at hm; exact Or.inr ⟨by ring, hm⟩
    · rintro ⟨s, hcond, rfl⟩
      refine ⟨1 - c⁻¹ * s, ?_, by field_simp [hc0.ne']; ring⟩
      rcases hcond with ⟨hs0, hroot⟩ | ⟨rfl, hm⟩
      · refine Or.inl ⟨fun h1 ↦ hs0 ?_, ?_⟩
        · have : c⁻¹ * s = 0 := by linarith
          exact (mul_eq_zero.mp this).resolve_left (inv_ne_zero hc0.ne')
        · rw [hroot_real]; convert hroot using 1; field_simp [hc0.ne']; ring
      · simp only [mul_zero, sub_zero, true_and]; rw [hrm_real]; exact Or.inr hm
  set Λ₀ : ℝ := Q.maxDepartureRate + 1
  have hΛ₀ : 0 < Λ₀ := by linarith [maxDepartureRate_nonneg hQ.isMetzler]
  have hP₀ : IsStochasticMatrix (Q.uniformizedChain Λ₀) := isStochasticMatrix_uniformizedChain hQ
    hΛ₀ fun i ↦ (departureRate_le_maxDepartureRate Q i).trans (by dsimp only [Λ₀]; linarith)
  have hrev₀ : IsReversibleMeasure (Q.uniformizedChain Λ₀) π :=
    (isReversibleMeasure_iff _ _).mpr
      ((detailedBalance_uniformizedChain_iff Q hΛ₀.ne' π).mpr
        ((isReversibleMeasure_iff _ _).mp hrev))
  have hUne : U.Nonempty := by
    obtain ⟨j₀, _⟩ := meanZeroFin_nonempty hπ
    set r₀ : ℝ := meanZeroEigenvalues hP₀ hrev₀ hπpos j₀
    refine ⟨Λ₀ * (1 - r₀), ?_⟩
    by_cases hr1 : r₀ = 1
    · refine Or.inr ⟨by rw [hr1, sub_self, mul_zero], ?_⟩
      have hrm₀ : (Q.uniformizedChain Λ₀).charpoly.rootMultiplicity 1 =
          Q.charpoly.rootMultiplicity 0 := by
        have h1 := rootMultiplicity_map_ofReal (Q.uniformizedChain Λ₀) 1
        have h0 := rootMultiplicity_map_ofReal Q 0
        have hcplx := rootMultiplicity_uniformizedChain_complex_one Q hΛ₀.ne'
        norm_cast at h1 h0
        omega
      rw [← hrm₀, charpoly_eq_X_sub_one_mul_prod_meanZeroEigenvalues hP₀ hrev₀ hπ hπpos]
      set p : Polynomial ℝ := ∏ j : Fin (Module.finrank ℝ (meanZeroSubmodule π)),
        (Polynomial.X - Polynomial.C (meanZeroEigenvalues hP₀ hrev₀ hπpos j))
      have hp0 : p ≠ 0 := prod_ne_zero_iff.mpr fun _ _ ↦ Polynomial.X_sub_C_ne_zero _
      have hq0 : (Polynomial.X - Polynomial.C (1 : ℝ)) * p ≠ 0 :=
        mul_ne_zero (Polynomial.X_sub_C_ne_zero _) hp0
      rw [Polynomial.rootMultiplicity_mul hq0, Polynomial.rootMultiplicity_X_sub_C_self]
      have hpos : 0 < p.rootMultiplicity 1 := (Polynomial.rootMultiplicity_pos hp0).mpr <| by
        simp only [p, Polynomial.IsRoot.def, Polynomial.eval_prod, Polynomial.eval_sub,
          Polynomial.eval_X, Polynomial.eval_C, prod_eq_zero_iff]
        exact ⟨j₀, mem_univ j₀, sub_eq_zero.mpr hr1.symm⟩
      omega
    · refine Or.inl ⟨mul_ne_zero hΛ₀.ne' (sub_ne_zero.mpr (Ne.symm hr1)), ?_⟩
      have hr_rootC : ((Q.uniformizedChain Λ₀).map Complex.ofReal).charpoly.IsRoot (r₀ : ℂ) :=
        (isRoot_map_ofReal_iff (Q.uniformizedChain Λ₀) r₀).mpr
          (Matrix.mem_spectrum_iff_isRoot_charpoly.mp
            (meanZeroEigenvalues_mem_spectrum_real hP₀ hrev₀ hπ hπpos j₀))
      rw [isRoot_uniformizedChain_complex_iff Q hΛ₀.ne'] at hr_rootC
      have hval : (Λ₀ : ℂ) * ((r₀ : ℂ) - 1) = ((-(Λ₀ * (1 - r₀)) : ℝ) : ℂ) := by push_cast; ring
      rw [hval] at hr_rootC
      exact (isRoot_map_ofReal_iff Q (-(Λ₀ * (1 - r₀)))).mp hr_rootC
  have hUfin : U.Finite := by
    have h1 : ((Q.charpoly.roots.toFinset : Set ℝ).image Neg.neg).Finite :=
      Q.charpoly.roots.toFinset.finite_toSet.image Neg.neg
    refine (h1.union (Set.finite_singleton 0)).subset ?_
    rintro s (⟨_, hr⟩ | ⟨rfl, _⟩)
    · refine Or.inl ⟨-s, ?_, neg_neg s⟩
      rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots Q.charpoly_monic.ne_zero]
      exact hr
    · simp
  have hsInf_shift : sInf ((fun s ↦ s - c) '' U) = sInf U - c := by
    have heq : (fun s ↦ s - c) = ⇑(OrderIso.addRight (-c)) := funext fun s ↦ sub_eq_add_neg s c
    rw [heq, ← OrderIso.map_csInf' (OrderIso.addRight (-c)) hUne hUfin.bddBelow]
    exact sub_eq_add_neg _ _
  have hsInf_smul := Real.sInf_smul_of_nonpos (a := -c) (by linarith) T
  rw [hbij, hsInf_shift, smul_eq_mul, ← secondEigenvalue_def] at hsInf_smul
  rw [markovSpectralGap_eq_sInf hrev hπpos]
  change sInf U = _
  linarith

/-- Strict positivity of `Q.markovSpectralGap` on a nontrivial finite state space whenever some
uniformized chain `Q.uniformizedChain c` (`c > 0`, `Q.maxDepartureRate ≤ c`) is irreducible. -/
public theorem markovSpectralGap_pos [Nontrivial S] {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator)
    {c : ℝ} (hc0 : 0 < c) (hc : Q.maxDepartureRate ≤ c)
    (hIrr : (Q.uniformizedChain c).IsIrreducible) :
    0 < Q.markovSpectralGap := by
  set P₂ : Matrix S S ℝ := Q.uniformizedChain (2 * c)
  have h2c : 0 < 2 * c := by linarith
  have hP₂_stoch : IsStochasticMatrix P₂ := isStochasticMatrix_uniformizedChain hQ h2c
    fun i ↦ ((maxDepartureRate_le_iff Q c).mp hc i).trans (by linarith)
  have hP₂_prim : P₂.IsPrimitive := by
    rw [show P₂ = (Q.uniformizedChain c).lazyChain from uniformizedChain_two_mul_eq_lazyChain Q c]
    exact isPrimitive_lazyChain_of_isIrreducible hIrr
  let U : Set ℝ := {s : ℝ | ∃ μ : ℂ,
    ((μ ≠ 0 ∧ (Q.map Complex.ofReal).charpoly.IsRoot μ) ∨
      (μ = 0 ∧ 2 ≤ (Q.map Complex.ofReal).charpoly.rootMultiplicity 0)) ∧ s = -μ.re}
  have hUne : U.Nonempty := by
    have hdeg : ((Q.map Complex.ofReal).charpoly).natDegree = Fintype.card S :=
      (Q.map Complex.ofReal).charpoly_natDegree_eq_dim
    by_cases hm2 : 2 ≤ (Q.map Complex.ofReal).charpoly.rootMultiplicity 0
    · exact ⟨0, ⟨0, Or.inr ⟨rfl, hm2⟩, by simp⟩⟩
    · have hcard : 2 ≤ Fintype.card S := Fintype.one_lt_card
      have hroots_card : (Q.map Complex.ofReal).charpoly.roots.card = Fintype.card S := by
        rw [IsAlgClosed.card_roots_eq_natDegree (k := ℂ), hdeg]
      have hcnt : Multiset.count (0 : ℂ) (Q.map Complex.ofReal).charpoly.roots <
          (Q.map Complex.ofReal).charpoly.roots.card := by
        rw [Polynomial.count_roots, hroots_card]; omega
      obtain ⟨μ, hμ_mem, hμ0⟩ : ∃ μ ∈ (Q.map Complex.ofReal).charpoly.roots, μ ≠ 0 := by
        by_contra! hall
        have heq_nsmul : (Q.map Complex.ofReal).charpoly.roots =
            Multiset.replicate (Q.map Complex.ofReal).charpoly.roots.card 0 :=
          Multiset.eq_replicate.mpr ⟨rfl, hall⟩
        have hcnt_eq : Multiset.count (0 : ℂ) (Q.map Complex.ofReal).charpoly.roots =
            (Q.map Complex.ofReal).charpoly.roots.card := by
          conv_lhs => rw [heq_nsmul]
          simp
        exact hcnt.ne hcnt_eq
      rw [Polynomial.mem_roots (Q.map Complex.ofReal).charpoly_monic.ne_zero] at hμ_mem
      exact ⟨-μ.re, ⟨μ, Or.inl ⟨hμ0, hμ_mem⟩, rfl⟩⟩
  obtain ⟨s₀, hs₀, hmin⟩ := (markovSpectralGap_set_finite Q).exists_minimal hUne
  have hsInf_eq : Q.markovSpectralGap = s₀ := by
    rw [markovSpectralGap_def]
    refine le_antisymm (csInf_le (markovSpectralGap_set_finite Q).bddBelow hs₀)
      (le_csInf hUne fun s hs ↦ ?_)
    by_contra! hlt
    exact (hmin hs hlt.le).not_gt hlt
  rw [hsInf_eq]
  obtain ⟨μ, hcond, rfl⟩ := hs₀
  rcases hcond with ⟨hμ0, hr⟩ | ⟨rfl, hm⟩
  · set z : ℂ := 1 + ((2 * c : ℝ) : ℂ)⁻¹ * μ
    have hz_ne1 : z ≠ 1 := by
      intro hz1
      have : ((2 * c : ℝ) : ℂ)⁻¹ * μ = 0 := by linear_combination hz1
      exact hμ0 ((mul_eq_zero.mp this).resolve_left
        (inv_ne_zero (Complex.ofReal_ne_zero.mpr h2c.ne')))
    have hz_root : (P₂.map Complex.ofReal).charpoly.IsRoot z := by
      dsimp only [P₂]
      rw [isRoot_uniformizedChain_complex_iff Q h2c.ne']
      have hz_eq : ((2 * c : ℝ) : ℂ) * (z - 1) = μ := by
        dsimp only [z]
        rw [add_sub_cancel_left, ← mul_assoc,
          mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr h2c.ne'), one_mul]
      rwa [hz_eq]
    have hnorm_lt : ‖z‖ < 1 :=
      (norm_le_secondEigenvalueAbs_of_mem_spectrum
        (Matrix.mem_spectrum_iff_isRoot_charpoly.mpr hz_root) hz_ne1).trans_lt
        (secondEigenvalueAbs_lt_one_of_isPrimitive hP₂_stoch hP₂_prim)
    have hz_re_lt : z.re < 1 := (Complex.re_le_norm z).trans_lt hnorm_lt
    have hre_eq : z.re = 1 + (2 * c)⁻¹ * μ.re := by
      dsimp only [z]
      rw [Complex.add_re, Complex.one_re, ← Complex.ofReal_inv, Complex.re_ofReal_mul]
    have hmul_neg : (2 * c)⁻¹ * μ.re < 0 := by linarith
    have hμ_neg : μ.re < 0 := by
      by_contra! hnn
      have : 0 ≤ (2 * c)⁻¹ * μ.re := mul_nonneg (inv_nonneg.mpr h2c.le) hnn
      linarith
    linarith
  · rw [← rootMultiplicity_uniformizedChain_complex_one Q h2c.ne'] at hm
    have hrm_eq : ((P₂.map Complex.ofReal).charpoly).rootMultiplicity (1 : ℂ) =
        P₂.charpoly.rootMultiplicity (1 : ℝ) := by
      simpa using rootMultiplicity_map_ofReal P₂ 1
    have hone : P₂ *ᵥ (fun _ : S ↦ (1 : ℝ)) = (1 : ℝ) • (fun _ : S ↦ (1 : ℝ)) := by
      ext x; simp [mulVec, dotProduct, hP₂_stoch.row_sum x]
    have hrm1 := hP₂_prim.isIrreducible.rootMultiplicity_charpoly_eq_one (fun _ ↦ zero_lt_one) hone
    dsimp only [P₂] at hrm_eq hrm1
    omega

/-- Sharp pointwise continuous-time reversible mixing bound (with `1 - π i` factor): for any
reversible Markov generator `Q` with strictly positive stationary probability law `π` and `0 ≤ t`,
`|(exp (t • Q)) i j - π j| ≤ exp (- Q.markovSpectralGap * t) * √((1 - π i) * π j / π i)`. -/
public theorem abs_exp_smul_sub_stationary_le_sqrt_sub {Q : Matrix S S ℝ}
    (hQ : Q.IsMarkovGenerator) {π : S → ℝ} (hrev : IsReversibleMeasure Q π) (hπ : IsProbDist π)
    (hπpos : ∀ x, 0 < π x) {t : ℝ} (ht : 0 ≤ t) (i j : S) :
    |NormedSpace.exp (t • Q) i j - π j| ≤
      Real.exp (-Q.markovSpectralGap * t) * √((1 - π i) * π j / π i) := by
  have : Nonempty S := ⟨i⟩
  by_cases hN : Nontrivial S
  · set Λ₀ : ℝ := Q.maxDepartureRate + 1
    have hΛ₀ : 0 < Λ₀ := by linarith [maxDepartureRate_nonneg hQ.isMetzler]
    have h2Λ₀ : 0 < 2 * Λ₀ := by linarith
    set P₀ : Matrix S S ℝ := Q.uniformizedChain Λ₀
    set P_lazy : Matrix S S ℝ := Q.uniformizedChain (2 * Λ₀)
    have hP₀_stoch : IsStochasticMatrix P₀ := isStochasticMatrix_uniformizedChain hQ hΛ₀
      fun x ↦ (departureRate_le_maxDepartureRate Q x).trans (by dsimp only [Λ₀]; linarith)
    have hP₀_rev : IsReversibleMeasure P₀ π :=
      (isReversibleMeasure_iff _ _).mpr
        ((detailedBalance_uniformizedChain_iff Q hΛ₀.ne' π).mpr
          ((isReversibleMeasure_iff _ _).mp hrev))
    have hPlazy_eq : P_lazy = P₀.lazyChain := uniformizedChain_two_mul_eq_lazyChain Q Λ₀
    have hPlazy_stoch : IsStochasticMatrix P_lazy :=
      hPlazy_eq ▸ isStochasticMatrix_lazyChain hP₀_stoch
    have hPlazy_rev : IsReversibleMeasure P_lazy π :=
      hPlazy_eq ▸ isReversibleMeasure_lazyChain hP₀_rev
    let a : ℝ := 2 * Λ₀ * t
    have ha : 0 ≤ a := mul_nonneg h2Λ₀.le ht
    let w : ℕ → ℝ := fun n ↦ Real.exp (-a) * (a ^ n / (n.factorial : ℝ))
    have hw_nn (n : ℕ) : 0 ≤ w n :=
      mul_nonneg (Real.exp_pos _).le (div_nonneg (pow_nonneg ha n) (Nat.cast_nonneg _))
    have hw_sum : HasSum w 1 := by
      have h := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) a).mul_left (Real.exp (-a))
      rw [← Real.exp_eq_exp_ℝ, ← Real.exp_add, neg_add_cancel, Real.exp_zero] at h
      exact h.congr_fun fun n ↦ by simp only [smul_eq_mul]; ring
    have hexp_sum : HasSum (fun n : ℕ ↦ w n * (P_lazy ^ n) i j)
        (NormedSpace.exp (t • Q) i j) := by
      simpa [w, a, P_lazy] using hasSum_exp_smul_uniformizedChain_apply Q h2Λ₀.ne' t i j
    have hsub_sum : HasSum (fun n : ℕ ↦ w n * ((P_lazy ^ n) i j - π j))
        (NormedSpace.exp (t • Q) i j - π j) := by
      simpa [one_mul, mul_sub] using hexp_sum.sub (hw_sum.mul_right (π j))
    set C : ℝ := √((1 - π i) * π j / π i)
    set lam : ℝ := P_lazy.secondEigenvalueAbs
    have hterm_le (n : ℕ) : |w n * ((P_lazy ^ n) i j - π j)| ≤ w n * (C * lam ^ n) := by
      rw [abs_mul, abs_of_nonneg (hw_nn n)]
      exact mul_le_mul_of_nonneg_left
        (abs_pow_sub_stationary_le_sqrt_sub hPlazy_stoch hPlazy_rev hπ hπpos n i j) (hw_nn n)
    have hdom_hasSum : HasSum (fun n : ℕ ↦ w n * (C * lam ^ n))
        (C * Real.exp (-(a * (1 - lam)))) := by
      have hexp_lam : HasSum (fun n : ℕ ↦ ((a * lam) ^ n / (n.factorial : ℝ)))
          (Real.exp (a * lam)) := by
        have h := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (a * lam)
        rw [← Real.exp_eq_exp_ℝ] at h
        exact h.congr_fun fun n ↦ by simp only [smul_eq_mul]; ring
      have hmul := (hexp_lam.mul_left (Real.exp (-a))).mul_left C
      have hexp_combine : C * (Real.exp (-a) * Real.exp (a * lam)) =
          C * Real.exp (-(a * (1 - lam))) := by
        rw [← Real.exp_add]; congr 2; ring
      rw [hexp_combine] at hmul
      refine hmul.congr_fun fun n ↦ ?_
      dsimp only [w, a]
      simp only [mul_pow]
      ring
    have hs_abs : Summable (fun n : ℕ ↦ ‖w n * ((P_lazy ^ n) i j - π j)‖) :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
        (fun n ↦ by simpa [Real.norm_eq_abs] using hterm_le n) hdom_hasSum.summable
    have hbound1 : |NormedSpace.exp (t • Q) i j - π j| ≤ C * Real.exp (-(a * (1 - lam))) := by
      rw [← hsub_sum.tsum_eq, ← hdom_hasSum.tsum_eq]
      exact (Real.norm_eq_abs _ ▸ norm_tsum_le_tsum_norm hs_abs).trans
        (hs_abs.tsum_le_tsum (fun n ↦ by simpa [Real.norm_eq_abs] using hterm_le n)
          hdom_hasSum.summable)
    have hgap_eq : a * (1 - lam) = Q.markovSpectralGap * t := by
      have hlam_eq : lam = (1 + P₀.secondEigenvalue) / 2 := by
        dsimp only [lam]; rw [hPlazy_eq]
        exact secondEigenvalueAbs_lazyChain hP₀_stoch hP₀_rev hπ hπpos
      have hgap := markovSpectralGap_eq hQ hrev hπ hπpos hΛ₀
      rw [hlam_eq, hgap]
      dsimp only [a, P₀]; ring
    rw [hgap_eq, ← neg_mul, mul_comm C] at hbound1
    exact hbound1
  · rw [not_nontrivial_iff_subsingleton] at hN
    rcases Subsingleton.elim i j with rfl
    have hexp1 : NormedSpace.exp (t • Q) i i = 1 := by
      have h := sum_exp_smul_row_eq_one hQ.row_sum t i
      rwa [sum_eq_single i (fun k _ hki ↦ absurd (Subsingleton.elim k i) hki)
        (fun hi ↦ absurd (mem_univ i) hi)] at h
    have hπ1 : π i = 1 := by
      have h := hπ.sum_eq_one
      rwa [sum_eq_single i (fun k _ hki ↦ absurd (Subsingleton.elim k i) hki)
        (fun hi ↦ absurd (mem_univ i) hi)] at h
    rw [hexp1, hπ1, sub_self, abs_zero]
    positivity

/-- **Saloff-Coste's pointwise continuous-time reversible mixing bound**: for any reversible
Markov generator `Q` with strictly positive stationary probability law `π` and `0 ≤ t`,
`|(exp (t • Q)) i j - π j| ≤ exp (- Q.markovSpectralGap * t) * √(π j / π i)`. -/
public theorem abs_exp_smul_sub_stationary_le {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator)
    {π : S → ℝ} (hrev : IsReversibleMeasure Q π) (hπ : IsProbDist π) (hπpos : ∀ x, 0 < π x)
    {t : ℝ} (ht : 0 ≤ t) (i j : S) :
    |NormedSpace.exp (t • Q) i j - π j| ≤
      Real.exp (-Q.markovSpectralGap * t) * √(π j / π i) := by
  refine (abs_exp_smul_sub_stationary_le_sqrt_sub hQ hrev hπ hπpos ht i j).trans ?_
  refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (Real.exp_pos _).le
  exact div_le_div_of_nonneg_right (by nlinarith [hπpos i, hπpos j]) (hπpos i).le

end ContinuousSpectralGap

/-! ### 4. Generator-semigroup exponential decay corollaries -/

section GeneratorSemigroupDecay
variable {S : Type*} [Fintype S] [DecidableEq S]

/-- Zero-row-sum centering identity for `Q * exp (t • Q)`: subtracting any column-constant `c`
from `exp (t • Q)` leaves `(Q * exp (t • Q)) i j` unchanged. -/
public theorem mul_exp_smul_apply_eq_sum_sub_const {Q : Matrix S S ℝ} (hrow : ∀ i, ∑ k, Q i k = 0)
    (t : ℝ) (c : ℝ) (i j : S) :
    (Q * NormedSpace.exp (t • Q)) i j = ∑ k : S, Q i k * (NormedSpace.exp (t • Q) k j - c) := by
  simp only [Matrix.mul_apply, mul_sub, sum_sub_distrib, ← sum_mul, hrow i, zero_mul, sub_zero]

/-- Commuted centering identity for `exp (t • Q) * Q`. -/
public theorem exp_smul_mul_apply_eq_sum_sub_const {Q : Matrix S S ℝ} (hrow : ∀ i, ∑ k, Q i k = 0)
    (t : ℝ) (c : ℝ) (i j : S) :
    (NormedSpace.exp (t • Q) * Q) i j = ∑ k : S, Q i k * (NormedSpace.exp (t • Q) k j - c) := by
  rw [exp_smul_mul_self Q t, mul_exp_smul_apply_eq_sum_sub_const hrow t c i j]

/-- Every row `i` of a Markov generator `Q` has `L¹` norm equal to `2 * Q.departureRate i`. -/
public theorem sum_abs_row_of_isMarkovGenerator {Q : Matrix S S ℝ}
    (hQ : Q.IsMarkovGenerator) (i : S) :
    ∑ k : S, |Q i k| = 2 * Q.departureRate i := by
  rw [← add_sum_erase _ _ (mem_univ i), hQ.diag_eq_neg_departureRate i, abs_neg,
    abs_of_nonneg (departureRate_nonneg hQ.isMetzler i),
    sum_congr rfl fun k hk ↦ abs_of_nonneg (hQ.offDiag (ne_of_mem_erase hk).symm),
    ← departureRate_def, two_mul]

/-- Entrywise exponential decay of `Q * exp (t • Q)` for a reversible Markov generator:
`|(Q * exp (t • Q)) i j| ≤ (∑ k, |Q i k| / √(π k)) * √(π j) * exp (- Q.markovSpectralGap * t)`. -/
public theorem abs_mul_exp_smul_le {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator) {π : S → ℝ}
    (hrev : IsReversibleMeasure Q π) (hπ : IsProbDist π) (hπpos : ∀ x, 0 < π x) {t : ℝ}
    (ht : 0 ≤ t) (i j : S) :
    |(Q * NormedSpace.exp (t • Q)) i j| ≤
      (∑ k : S, |Q i k| / √(π k)) * √(π j) * Real.exp (-Q.markovSpectralGap * t) := by
  rw [mul_exp_smul_apply_eq_sum_sub_const hQ.row_sum t (π j) i j]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ k : S, |Q i k * (NormedSpace.exp (t • Q) k j - π j)|
      = ∑ k : S, |Q i k| * |NormedSpace.exp (t • Q) k j - π j| :=
        sum_congr rfl fun _ _ ↦ abs_mul _ _
    _ ≤ ∑ k : S, |Q i k| * (Real.exp (-Q.markovSpectralGap * t) * √(π j / π k)) :=
        sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left
          (abs_exp_smul_sub_stationary_le hQ hrev hπ hπpos ht k j) (abs_nonneg _)
    _ = (∑ k : S, |Q i k| / √(π k)) * √(π j) * Real.exp (-Q.markovSpectralGap * t) := by
        rw [sum_mul, sum_mul]
        refine sum_congr rfl fun k _ ↦ ?_
        rw [Real.sqrt_div (hπpos j).le]
        ring

/-- Commuted entrywise exponential decay of `exp (t • Q) * Q` for a reversible Markov generator. -/
public theorem abs_exp_smul_mul_le {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator) {π : S → ℝ}
    (hrev : IsReversibleMeasure Q π) (hπ : IsProbDist π) (hπpos : ∀ x, 0 < π x) {t : ℝ}
    (ht : 0 ≤ t) (i j : S) :
    |(NormedSpace.exp (t • Q) * Q) i j| ≤
      (∑ k : S, |Q i k| / √(π k)) * √(π j) * Real.exp (-Q.markovSpectralGap * t) := by
  rw [exp_smul_mul_self Q t]
  exact abs_mul_exp_smul_le hQ hrev hπ hπpos ht i j

/-- Uniform departure-rate exponential decay bound for `|(Q * exp (t • Q)) i j|` in terms of
`π_min = inf' univ π`. -/
public theorem abs_mul_exp_smul_le_departureRate [Nonempty S] {Q : Matrix S S ℝ}
    (hQ : Q.IsMarkovGenerator) {π : S → ℝ} (hrev : IsReversibleMeasure Q π) (hπ : IsProbDist π)
    (hπpos : ∀ x, 0 < π x) {t : ℝ} (ht : 0 ≤ t) (i j : S) :
    |(Q * NormedSpace.exp (t • Q)) i j| ≤
      (2 * Q.departureRate i * √(π j / univ.inf' univ_nonempty π)) *
        Real.exp (-Q.markovSpectralGap * t) := by
  refine (abs_mul_exp_smul_le hQ hrev hπ hπpos ht i j).trans ?_
  have hm_pos : 0 < univ.inf' univ_nonempty π := (lt_inf'_iff univ_nonempty).mpr fun x _ ↦ hπpos x
  have hsum_le : ∑ k : S, |Q i k| / √(π k) ≤
      (2 * Q.departureRate i) / √(univ.inf' univ_nonempty π) := by
    rw [← sum_abs_row_of_isMarkovGenerator hQ i, sum_div]
    exact sum_le_sum fun k _ ↦ div_le_div_of_nonneg_left (abs_nonneg _)
      (Real.sqrt_pos.mpr hm_pos) (Real.sqrt_le_sqrt (inf'_le π (mem_univ k)))
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  calc (∑ k : S, |Q i k| / √(π k)) * √(π j)
      ≤ ((2 * Q.departureRate i) / √(univ.inf' univ_nonempty π)) * √(π j) :=
        mul_le_mul_of_nonneg_right hsum_le (Real.sqrt_nonneg _)
    _ = 2 * Q.departureRate i * √(π j / univ.inf' univ_nonempty π) := by
        rw [Real.sqrt_div (hπpos j).le]; ring

/-- Row `L¹` exponential decay of `Q * exp (t • Q)` for a reversible Markov generator. -/
public theorem sum_abs_mul_exp_smul_row_le {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator)
    {π : S → ℝ} (hrev : IsReversibleMeasure Q π) (hπ : IsProbDist π) (hπpos : ∀ x, 0 < π x)
    {t : ℝ} (ht : 0 ≤ t) (i : S) :
    ∑ j : S, |(Q * NormedSpace.exp (t • Q)) i j| ≤
      (∑ k : S, |Q i k| / √(π k)) * (∑ j : S, √(π j)) * Real.exp (-Q.markovSpectralGap * t) := by
  refine (sum_le_sum fun j _ ↦ abs_mul_exp_smul_le hQ hrev hπ hπpos ht i j).trans_eq ?_
  rw [← sum_mul, ← mul_sum]

/-- Commuted row `L¹` exponential decay of `exp (t • Q) * Q` for a reversible Markov generator. -/
public theorem sum_abs_exp_smul_mul_row_le {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator)
    {π : S → ℝ} (hrev : IsReversibleMeasure Q π) (hπ : IsProbDist π) (hπpos : ∀ x, 0 < π x)
    {t : ℝ} (ht : 0 ≤ t) (i : S) :
    ∑ j : S, |(NormedSpace.exp (t • Q) * Q) i j| ≤
      (∑ k : S, |Q i k| / √(π k)) * (∑ j : S, √(π j)) * Real.exp (-Q.markovSpectralGap * t) := by
  simp_rw [exp_smul_mul_self Q t]
  exact sum_abs_mul_exp_smul_row_le hQ hrev hπ hπpos ht i

end GeneratorSemigroupDecay

/-! ### 5. Two-state examples on `Fin 2` -/

section Witnesses

/-- `flipGeneratorFinTwo` is reversible with respect to the uniform distribution `(1/2, 1/2)`. -/
public theorem isReversibleMeasure_flipGeneratorFinTwo :
    IsReversibleMeasure flipGeneratorFinTwo (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) := by
  intro i j; fin_cases i <;> fin_cases j <;> norm_num [flipGeneratorFinTwo_apply]

/-- Exact spectral gap of `flipGeneratorFinTwo`: `flipGeneratorFinTwo.markovSpectralGap = 2`
(note that `uniformizedChain flipGeneratorFinTwo 1 = swapMatrixFinTwo` has period `2` with
`secondEigenvalue = -1`, illustrating why lazy uniformization is needed). -/
public theorem markovSpectralGap_flipGeneratorFinTwo :
    flipGeneratorFinTwo.markovSpectralGap = 2 := by
  have hπ : IsProbDist (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) :=
    ⟨fun _ ↦ by norm_num, by norm_num [Fin.sum_univ_two]⟩
  rw [markovSpectralGap_eq isMarkovGenerator_flipGeneratorFinTwo
    isReversibleMeasure_flipGeneratorFinTwo hπ (fun _ ↦ by norm_num) zero_lt_one,
    uniformizedChain_flipGeneratorFinTwo_one, secondEigenvalue_swapMatrixFinTwo]
  norm_num

/-- The two-state flip generator has strictly positive spectral gap. -/
public theorem markovSpectralGap_flipGeneratorFinTwo_pos :
    0 < flipGeneratorFinTwo.markovSpectralGap := by
  rw [markovSpectralGap_flipGeneratorFinTwo]; norm_num

/-- Instantiation of `abs_exp_smul_sub_stationary_le` on `flipGeneratorFinTwo`: for all `t ≥ 0`
and `i, j : Fin 2`, `|exp (t • flipGeneratorFinTwo) i j - 1 / 2| ≤ exp (-2 * t)`. -/
public theorem abs_exp_smul_flipGeneratorFinTwo_sub_half_le {t : ℝ} (ht : 0 ≤ t) (i j : Fin 2) :
    |NormedSpace.exp (t • flipGeneratorFinTwo) i j - 1 / 2| ≤ Real.exp (-2 * t) := by
  have hπ : IsProbDist (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) :=
    ⟨fun _ ↦ by norm_num, by norm_num [Fin.sum_univ_two]⟩
  have h := abs_exp_smul_sub_stationary_le isMarkovGenerator_flipGeneratorFinTwo
    isReversibleMeasure_flipGeneratorFinTwo hπ (fun _ ↦ by norm_num) ht i j
  simpa [markovSpectralGap_flipGeneratorFinTwo] using h

/-- On `Fin 2`, the reducible zero Markov generator has `markovSpectralGap = 0` and is reversible
with respect to `(1/2, 1/2)`, yet `exp (t • 0) 0 1 - 1 / 2 = -1 / 2` does not converge to `0`
as `t → ∞`. -/
public theorem not_tendsto_exp_smul_zero_sub_half :
    (0 : Matrix (Fin 2) (Fin 2) ℝ).IsMarkovGenerator ∧
      IsReversibleMeasure (0 : Matrix (Fin 2) (Fin 2) ℝ) (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) ∧
      (0 : Matrix (Fin 2) (Fin 2) ℝ).markovSpectralGap = 0 ∧
      ¬ Tendsto (fun t : ℝ ↦
          NormedSpace.exp (t • (0 : Matrix (Fin 2) (Fin 2) ℝ)) 0 1 - 1 / 2) atTop (𝓝 0) := by
  refine ⟨isMarkovGenerator_zero, fun _ _ ↦ by simp, markovSpectralGap_zero, ?_⟩
  have hconst : (fun t : ℝ ↦ NormedSpace.exp (t • (0 : Matrix (Fin 2) (Fin 2) ℝ)) 0 1 - 1 / 2) =
      fun _ : ℝ ↦ -(1 / 2 : ℝ) := by
    ext t
    have h01 : (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 1 = 0 := one_apply_ne (by decide)
    simp [smul_zero, NormedSpace.exp_zero, h01]
  rw [hconst, tendsto_const_nhds_iff]
  norm_num

end Witnesses

end Matrix
