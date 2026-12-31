module

public import PaperLib.LinearAlgebra.Matrix.NonnegCyclic
public import PaperLib.Probability.MarkovProcess.IntertwiningDuality
public import PaperLib.Probability.ProbabilityMassFunction.Basic
public import PaperLib.Probability.StatisticalMechanics.LocalSpecification
public import Mathlib.Analysis.Matrix.Spectrum
public import TauCeti.Probability.Kernel.Matrix.Invariance
public import TauCeti.Probability.MarkovChain.Period

import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Primitive
import TauCeti.MeasureTheory.Measure.TotalVariation.Countable

/-!
# Finite-State Total Variation, Reversibility, and Discrete Mixing Times

Finite-state Markov-chain distances (`tvDistVec`, `l2Dist`), matrix aperiodicity (`IsAperiodic`),
reversibility (`IsReversibleMeasure`), weighted $\ell^2(\pi)$ inner product (`l2Inner`),
symmetrized Markov operator (`symmetrizedMarkov`), spectral gap (`secondEigenvalueAbs`,
`absSpectralGap`, `relaxationTime`), lazy damping (`lazyChain`), and discrete mixing times
(`maxTvDist`, `mixingTime`, `maxL2Dist`, `l2MixingTime`).

## Main declarations

* `ProbabilityTheory`: `tvDistVec`, `tvDistVec_eq_sup'`, `tvDistVec_eq_sSup`, `l2Dist`,
  `IsReversibleMeasure`, `l2Inner`, `l2Inner_mulVec_eq`, `mixingTime_submatrix_equiv`.
* `Matrix`: `IsAperiodic`, `isPrimitive_iff_isIrreducible_and_isAperiodic`, `symmetrizedMarkov`,
  `im_eq_zero_of_mem_spectrum_of_isReversibleMeasure`, `secondEigenvalueAbs`, `absSpectralGap`,
  `relaxationTime`, `lazyChain`, `maxTvDist`, `mixingTime`, `maxL2Dist`, `l2MixingTime`.
-/

@[expose] public section

open scoped BigOperators Matrix NNReal ENNReal Topology
open Filter Finset MeasureTheory

namespace ProbabilityTheory

/-! ### 1. Finite-state vector total-variation distance -/

section TvDistVec
variable {S : Type*} [Fintype S]

/-- Total-variation distance on `S → ℝ`: `(1 / 2) * ∑ x, |μ x - ν x|`. -/
noncomputable def tvDistVec (μ ν : S → ℝ) : ℝ := (1 / 2 : ℝ) * ∑ x : S, |μ x - ν x|

lemma tvDistVec_def : tvDistVec (S := S) = fun μ ν ↦ (1 / 2 : ℝ) * ∑ x : S, |μ x - ν x| := rfl

lemma tvDistVec_apply (μ ν : S → ℝ) : tvDistVec μ ν = (1 / 2 : ℝ) * ∑ x : S, |μ x - ν x| := rfl

lemma tvDistVec_nonneg (μ ν : S → ℝ) : 0 ≤ tvDistVec μ ν :=
  mul_nonneg (by norm_num) (sum_nonneg fun _ _ ↦ abs_nonneg _)

@[simp, grind =] lemma tvDistVec_self (μ : S → ℝ) : tvDistVec μ μ = 0 := by simp [tvDistVec_apply]

lemma tvDistVec_comm (μ ν : S → ℝ) : tvDistVec μ ν = tvDistVec ν μ :=
  congrArg _ (sum_congr rfl fun _ _ ↦ abs_sub_comm _ _)

@[simp, grind =] lemma tvDistVec_eq_zero_iff {μ ν : S → ℝ} : tvDistVec μ ν = 0 ↔ μ = ν := by
  rw [tvDistVec_apply, mul_eq_zero, or_iff_right (by norm_num : (1 / 2 : ℝ) ≠ 0),
    sum_eq_zero_iff_of_nonneg fun _ _ ↦ abs_nonneg _]
  exact ⟨fun h ↦ funext fun x ↦ sub_eq_zero.mp (abs_eq_zero.mp (h x (mem_univ x))),
    fun h _ _ ↦ by simp [h]⟩

lemma tvDistVec_triangle (μ ρ ν : S → ℝ) : tvDistVec μ ν ≤ tvDistVec μ ρ + tvDistVec ρ ν := by
  simp only [tvDistVec_apply, ← mul_add, ← sum_add_distrib]
  exact mul_le_mul_of_nonneg_left (sum_le_sum fun _ _ ↦ abs_sub_le _ _ _) (by norm_num)

/-- Total-variation distance between two finite probability distributions is at most $1$. -/
lemma tvDistVec_le_one {μ ν : S → ℝ} (hμ : IsProbDist μ) (hν : IsProbDist ν) :
    tvDistVec μ ν ≤ 1 := by
  have h : ∑ x : S, |μ x - ν x| ≤ ∑ x : S, (μ x + ν x) := sum_le_sum fun x _ ↦
    (abs_sub _ _).trans_eq (by rw [abs_of_nonneg (hμ.nonneg x), abs_of_nonneg (hν.nonneg x)])
  rw [sum_add_distrib, hμ.sum_eq_one, hν.sum_eq_one] at h; rw [tvDistVec_apply]; linarith

/-- Event-sum bound when $\sum_x \mu(x) = \sum_x \nu(x)$. -/
lemma abs_sum_sub_le_tvDistVec {μ ν : S → ℝ} (heq : ∑ x : S, μ x = ∑ x : S, ν x) (A : Finset S) :
    |∑ x ∈ A, (μ x - ν x)| ≤ tvDistVec μ ν := by
  classical
  have hzero : ∑ x : S, (μ x - ν x) = 0 := by rw [sum_sub_distrib, heq, sub_self]
  have h1 := abs_sum_le_sum_abs (fun x ↦ μ x - ν x) A
  have h2 := abs_sum_le_sum_abs (fun x ↦ μ x - ν x) Aᶜ
  rw [show ∑ x ∈ Aᶜ, (μ x - ν x) = -∑ x ∈ A, (μ x - ν x) by
    linarith [sum_add_sum_compl A (fun x ↦ μ x - ν x)], abs_neg] at h2
  rw [tvDistVec_apply]; linarith [sum_add_sum_compl A (fun x ↦ |μ x - ν x|)]

/-- Variational `Finset.sup'` formula for `tvDistVec` when $\sum_x \mu(x) = \sum_x \nu(x)$. -/
theorem tvDistVec_eq_sup' {μ ν : S → ℝ} (heq : ∑ x : S, μ x = ∑ x : S, ν x) :
    tvDistVec μ ν = univ.sup' univ_nonempty (fun A : Finset S ↦ |∑ x ∈ A, (μ x - ν x)|) := by
  classical
  refine le_antisymm ?_ (sup'_le _ _ fun A _ ↦ abs_sum_sub_le_tvDistVec heq A)
  set A : Finset S := univ.filter (fun x ↦ 0 ≤ μ x - ν x)
  have hpos : ∑ x ∈ A, |μ x - ν x| = ∑ x ∈ A, (μ x - ν x) :=
    sum_congr rfl fun _ hx ↦ abs_of_nonneg (mem_filter.mp hx).2
  have hneg : ∑ x ∈ Aᶜ, |μ x - ν x| = -∑ x ∈ Aᶜ, (μ x - ν x) := by
    rw [← sum_neg_distrib]; exact sum_congr rfl fun x hx ↦
      abs_of_neg (not_le.mp fun h ↦ (mem_compl.mp hx) (mem_filter.mpr ⟨mem_univ x, h⟩))
  have hzero : ∑ x : S, (μ x - ν x) = 0 := by rw [sum_sub_distrib, heq, sub_self]
  have hsum : ∑ x : S, |μ x - ν x| = 2 * ∑ x ∈ A, (μ x - ν x) := by
    rw [← sum_add_sum_compl A (fun x ↦ |μ x - ν x|), hpos, hneg]
    linarith [sum_add_sum_compl A (fun x ↦ μ x - ν x)]
  exact (show tvDistVec μ ν = |∑ x ∈ A, (μ x - ν x)| by
    rw [tvDistVec_apply, hsum, abs_of_nonneg (sum_nonneg fun _ hx ↦ (mem_filter.mp hx).2)]; ring) ▸
    le_sup' (fun B : Finset S ↦ |∑ x ∈ B, (μ x - ν x)|) (mem_univ A)

/-- Variational `sSup` formula over subsets $A \subseteq S$ when $\sum_x \mu(x) = \sum_x \nu(x)$. -/
theorem tvDistVec_eq_sSup {μ ν : S → ℝ} (heq : ∑ x : S, μ x = ∑ x : S, ν x) :
    tvDistVec μ ν = sSup {r : ℝ | ∃ A : Set S,
      r = |∑ x : S, A.indicator μ x - ∑ x : S, A.indicator ν x|} := by
  classical
  have hterm (A : Set S) : ∑ x : S, A.indicator μ x - ∑ x : S, A.indicator ν x =
      ∑ x ∈ univ.filter (· ∈ A), (μ x - ν x) := by
    rw [← sum_sub_distrib, sum_filter]
    exact sum_congr rfl fun x _ ↦ by by_cases hx : x ∈ A <;> simp [hx]
  have hbd : ∀ r ∈ {r : ℝ | ∃ A : Set S,
      r = |∑ x : S, A.indicator μ x - ∑ x : S, A.indicator ν x|}, r ≤ tvDistVec μ ν :=
    fun _ ⟨A, hr⟩ ↦ hr ▸ hterm A ▸ abs_sum_sub_le_tvDistVec heq _
  refine le_antisymm ?_ (Real.sSup_le hbd (tvDistVec_nonneg μ ν))
  rw [tvDistVec_eq_sup' heq]
  refine sup'_le _ _ fun B _ ↦ le_csSup ⟨tvDistVec μ ν, hbd⟩ ⟨(B : Set S), ?_⟩
  rw [hterm (B : Set S)]; congr 1; exact sum_congr (by ext x; simp) fun _ _ ↦ rfl

/-- Bridge to `MeasureTheory.tvDist`: `2 * tvDistVec μ ν` equals the unnormalized TV distance. -/
theorem two_mul_tvDistVec_eq_tvDist [MeasurableSpace S] [MeasurableSingletonClass S]
    {μ ν : S → ℝ} (hμ : IsProbDist μ) (hν : IsProbDist ν) :
    2 * tvDistVec μ ν = MeasureTheory.tvDist hμ.toPMF.toMeasure hν.toPMF.toMeasure := by
  rw [MeasureTheory.tvDist_eq_tsum_abs_singleton, tsum_fintype, tvDistVec_apply]
  have hreal {p : S → ℝ} (hp : IsProbDist p) (x : S) : hp.toPMF.toMeasure.real {x} = p x := by
    rw [Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton x),
      IsProbDist.toPMF_apply, ENNReal.toReal_ofReal (hp.nonneg x)]
  simp_rw [hreal hμ, hreal hν]; ring

/-- Bridge to `ProbabilityTheory.probTvDist` for induced PMF measures. -/
theorem tvDistVec_eq_probTvDist [MeasurableSpace S] [MeasurableSingletonClass S]
    {μ ν : S → ℝ} (hμ : IsProbDist μ) (hν : IsProbDist ν) :
    tvDistVec μ ν = probTvDist hμ.toPMF.toMeasure hν.toPMF.toMeasure := by
  rw [probTvDist_def, ← two_mul_tvDistVec_eq_tvDist hμ hν]; ring
end TvDistVec

/-! ### 2. Finite-state vector $\ell^2$ distance and comparison inequalities -/
section L2Dist
variable {S : Type*} [Fintype S]
/-- Euclidean $\ell^2$ distance on `S → ℝ`: `√(∑ x, (μ x - ν x) ^ 2)`. -/
noncomputable def l2Dist (μ ν : S → ℝ) : ℝ := √(∑ x : S, (μ x - ν x) ^ 2)

lemma l2Dist_def : l2Dist (S := S) = fun μ ν ↦ √(∑ x : S, (μ x - ν x) ^ 2) := rfl

lemma l2Dist_apply (μ ν : S → ℝ) : l2Dist μ ν = √(∑ x : S, (μ x - ν x) ^ 2) := rfl

/-- Bridge to `EuclideanSpace ℝ S`: `l2Dist μ ν = ‖WithLp.toLp 2 (μ - ν)‖`. -/
theorem l2Dist_eq_norm_toLp (μ ν : S → ℝ) :
    l2Dist μ ν = ‖(WithLp.toLp 2 (μ - ν) : EuclideanSpace ℝ S)‖ := by
  rw [PiLp.norm_eq_of_L2, l2Dist_apply]
  exact congrArg Real.sqrt (sum_congr rfl fun _ _ ↦ by simp [Real.norm_eq_abs, sq_abs])

lemma l2Dist_nonneg (μ ν : S → ℝ) : 0 ≤ l2Dist μ ν := Real.sqrt_nonneg _

@[simp, grind =] lemma l2Dist_self (μ : S → ℝ) : l2Dist μ μ = 0 := by simp [l2Dist_apply]

lemma l2Dist_comm (μ ν : S → ℝ) : l2Dist μ ν = l2Dist ν μ :=
  congrArg Real.sqrt (sum_congr rfl fun _ _ ↦ by ring)

@[simp, grind =] lemma l2Dist_eq_zero_iff {μ ν : S → ℝ} : l2Dist μ ν = 0 ↔ μ = ν := by
  rw [l2Dist_eq_norm_toLp, norm_eq_zero]
  exact ⟨fun h ↦ funext fun x ↦ sub_eq_zero.mp (congrArg (fun v : EuclideanSpace ℝ S ↦ v x) h),
    fun h ↦ by subst h; ext x; simp⟩

lemma l2Dist_triangle (μ ρ ν : S → ℝ) : l2Dist μ ν ≤ l2Dist μ ρ + l2Dist ρ ν := by
  simp only [l2Dist_eq_norm_toLp]
  rw [show (WithLp.toLp 2 (μ - ν) : EuclideanSpace ℝ S) =
    WithLp.toLp 2 (μ - ρ) + WithLp.toLp 2 (ρ - ν) by ext x; simp [sub_add_sub_cancel]]
  exact norm_add_le _ _

/-- Convexity of `l2Dist · ν` in its first argument. -/
theorem l2Dist_convex_left {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (μ₁ μ₂ ν : S → ℝ) : l2Dist (a • μ₁ + b • μ₂) ν ≤ a * l2Dist μ₁ ν + b * l2Dist μ₂ ν := by
  simp only [l2Dist_eq_norm_toLp]
  rw [show (WithLp.toLp 2 (a • μ₁ + b • μ₂ - ν) : EuclideanSpace ℝ S) =
      a • WithLp.toLp 2 (μ₁ - ν) + b • WithLp.toLp 2 (μ₂ - ν) by
    ext x; simp only [PiLp.add_apply, PiLp.smul_apply, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]; linear_combination ν x * hab]
  exact (norm_add_le _ _).trans_eq (by
    rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb])

/-- Norm comparison: $\ell^2$ distance is bounded above by $2\,d_{\mathrm{TV}}$. -/
theorem l2Dist_le_two_mul_tvDistVec (μ ν : S → ℝ) : l2Dist μ ν ≤ 2 * tvDistVec μ ν := by
  rw [l2Dist_apply, tvDistVec_apply,
    show 2 * ((1 / 2 : ℝ) * ∑ x : S, |μ x - ν x|) = ∑ x : S, |μ x - ν x| by ring]
  refine Real.sqrt_le_iff.mpr ⟨sum_nonneg fun _ _ ↦ abs_nonneg _, ?_⟩
  rw [sum_congr rfl fun _ _ ↦ (sq_abs _).symm]
  exact sum_sq_le_sq_sum_of_nonneg fun _ _ ↦ abs_nonneg _

/-- Cauchy–Schwarz bound: $d_{\mathrm{TV}}(\mu, \nu) \le \frac{1}{2}\sqrt{|S|}\|\mu - \nu\|_2$. -/
theorem tvDistVec_le_half_sqrt_card_mul_l2Dist (μ ν : S → ℝ) :
    tvDistVec μ ν ≤ (1 / 2 : ℝ) * √(Fintype.card S : ℝ) * l2Dist μ ν := by
  rw [tvDistVec_apply, l2Dist_apply, mul_assoc]; refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  have hcs := sum_mul_sq_le_sq_mul_sq (univ : Finset S) (fun _ ↦ (1 : ℝ)) (fun x ↦ |μ x - ν x|)
  simp only [one_mul, one_pow, sum_const, card_univ, nsmul_eq_mul, mul_one, sq_abs] at hcs
  simpa [Real.sqrt_mul (Nat.cast_nonneg _)] using Real.le_sqrt_of_sq_le hcs
end L2Dist

/-! ### 3. Reversible measures, weighted $\ell^2(\pi)$ inner product, and contraction -/

section Reversible
variable {S R : Type*}

/-- Detailed balance: $\pi(x)\,P(x, y) = \pi(y)\,P(y, x)$ for all $x, y \in S$. -/
def IsReversibleMeasure [Mul R] (P : Matrix S S R) (π : S → R) : Prop :=
  ∀ x y : S, π x * P x y = π y * P y x

lemma isReversibleMeasure_def [Mul R] (P : Matrix S S R) (π : S → R) :
    IsReversibleMeasure P π = ∀ x y : S, π x * P x y = π y * P y x := rfl

@[simp, grind =] lemma isReversibleMeasure_iff [Mul R] (P : Matrix S S R) (π : S → R) :
    IsReversibleMeasure P π ↔ ∀ x y : S, π x * P x y = π y * P y x := Iff.rfl

/-- Detailed balance is equivalent to symmetry of `Matrix.diagonal π * P`. -/
theorem isReversibleMeasure_iff_isSymm_diagonal_mul [Fintype S] [DecidableEq S] [Semiring R]
    (P : Matrix S S R) (π : S → R) : IsReversibleMeasure P π ↔ (Matrix.diagonal π * P).IsSymm := by
  rw [Matrix.IsSymm.ext_iff, isReversibleMeasure_iff]
  exact forall₂_congr fun _ _ ↦ by simp only [Matrix.diagonal_mul]; exact eq_comm

/-- Bridge to `ProbabilityTheory.Kernel.IsReversible` for a finite row-stochastic matrix. -/
theorem isReversible_toKernel_iff_isReversibleMeasure [Fintype S] [DecidableEq S]
    [MeasurableSpace S] [MeasurableSingletonClass S] (M : Matrix.rowStochastic ℝ≥0 S)
    (μ : Measure S) [IsFiniteMeasure μ] :
    (Matrix.rowStochastic.toKernel M).IsReversible μ ↔
      IsReversibleMeasure M.val (fun a ↦ (μ {a}).toNNReal) := by
  rw [Matrix.rowStochastic.isReversible_toKernel_iff_isSymm_diagonal_mul,
    ← isReversibleMeasure_iff_isSymm_diagonal_mul]

/-- Every reversible measure for a row-stochastic matrix is stationary (`π ᵥ* P = π`). -/
theorem IsReversibleMeasure.isStationaryMeasure [Fintype S] [Semiring R] [PartialOrder R]
    {P : Matrix S S R} {π : S → R} (hP : IsStochasticMatrix P)
    (hrev : IsReversibleMeasure P π) : IsStationaryMeasure P π := by
  ext y; simp only [Matrix.vecMul, dotProduct]
  calc ∑ x, π x * P x y = ∑ x, π y * P y x := sum_congr rfl fun x _ ↦ hrev x y
    _ = π y * ∑ x, P y x := (mul_sum ..).symm
    _ = π y := by rw [hP.row_sum y, mul_one]

/-- Reversibility is preserved by all natural-number matrix powers $P^k$. -/
theorem IsReversibleMeasure.pow [Fintype S] [DecidableEq S] [CommSemiring R]
    {P : Matrix S S R} {π : S → R} (hrev : IsReversibleMeasure P π) (k : ℕ) :
    IsReversibleMeasure (P ^ k) π := by
  induction k with
  | zero => intro x y; by_cases hxy : x = y <;> [subst hxy; simp [pow_zero, hxy, Ne.symm hxy]]; rfl
  | succ k ih =>
    intro x y; conv_lhs => rw [pow_succ' P k, Matrix.mul_apply]
    conv_rhs => rw [pow_succ P k, Matrix.mul_apply]
    rw [mul_sum, mul_sum]; refine sum_congr rfl fun z _ ↦ ?_
    calc π x * (P x z * (P ^ k) z y) = (π x * P x z) * (P ^ k) z y := (mul_assoc ..).symm
      _ = P z x * (π z * (P ^ k) z y) := by rw [hrev x z]; ring
      _ = π y * ((P ^ k) y z * P z x) := by rw [ih z y]; ring
end Reversible

section L2Inner
variable {S : Type*} [Fintype S]
/-- Weighted inner product $\langle f, g \rangle_\pi = \sum_{x \in S} \pi(x)\,f(x)\,g(x)$. -/
def l2Inner (π f g : S → ℝ) : ℝ := ∑ x : S, π x * (f x * g x)

lemma l2Inner_def (π f g : S → ℝ) : l2Inner π f g = ∑ x : S, π x * (f x * g x) := rfl

lemma l2Inner_comm (π f g : S → ℝ) : l2Inner π f g = l2Inner π g f :=
  sum_congr rfl fun _ _ ↦ by rw [mul_comm (f _)]

lemma l2Inner_add_left (π f₁ f₂ g : S → ℝ) :
    l2Inner π (f₁ + f₂) g = l2Inner π f₁ g + l2Inner π f₂ g := by
  simp only [l2Inner_def, Pi.add_apply, ← sum_add_distrib]; exact sum_congr rfl fun _ _ ↦ by ring

lemma l2Inner_smul_left (π : S → ℝ) (c : ℝ) (f g : S → ℝ) :
    l2Inner π (c • f) g = c * l2Inner π f g := by
  simp only [l2Inner_def, Pi.smul_apply, smul_eq_mul, mul_sum]
  exact sum_congr rfl fun _ _ ↦ by ring

lemma l2Inner_self_nonneg {π : S → ℝ} (hπ : ∀ x, 0 ≤ π x) (f : S → ℝ) : 0 ≤ l2Inner π f f :=
  sum_nonneg fun x _ ↦ mul_nonneg (hπ x) (mul_self_nonneg (f x))

/-- Self-adjointness in $\ell^2(\pi)$: $\langle P f, g \rangle_\pi = \langle f, P g \rangle_\pi$. -/
theorem l2Inner_mulVec_eq {P : Matrix S S ℝ} {π : S → ℝ} (hrev : IsReversibleMeasure P π)
    (f g : S → ℝ) : l2Inner π (P *ᵥ f) g = l2Inner π f (P *ᵥ g) := by
  simp only [l2Inner_def, Matrix.mulVec, dotProduct]
  calc ∑ x, π x * ((∑ y, P x y * f y) * g x) = ∑ x, ∑ y, (π x * P x y) * (f y * g x) :=
        sum_congr rfl fun _ _ ↦ by rw [sum_mul, mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring
    _ = ∑ y, ∑ x, π y * (f y * (P y x * g x)) := by
        rw [sum_comm]; exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun x _ ↦ by rw [hrev x _]; ring
    _ = ∑ y, π y * (f y * ∑ x, P y x * g x) :=
        sum_congr rfl fun _ _ ↦ by rw [← mul_sum, ← mul_sum]
end L2Inner

section StochasticContraction
variable {S : Type*} [Fintype S] {P : Matrix S S ℝ}

/-- Row-stochastic pushforward preserves `ProbabilityTheory.IsProbDist`. -/
theorem IsStochasticMatrix.vecMul_isProbDist (hP : IsStochasticMatrix P) {ν : S → ℝ}
    (hν : IsProbDist ν) : IsProbDist (ν ᵥ* P) := by
  refine ⟨fun y ↦ sum_nonneg fun x _ ↦ mul_nonneg (hν.nonneg x) (hP.nonneg x y), ?_⟩
  simp only [Matrix.vecMul, dotProduct]; rw [sum_comm]
  calc ∑ x, ∑ y, ν x * P x y = ∑ x, ν x * ∑ y, P x y := sum_congr rfl fun _ _ ↦ (mul_sum ..).symm
    _ = ∑ x, ν x := sum_congr rfl fun x _ ↦ by rw [hP.row_sum x, mul_one]
    _ = 1 := hν.sum_eq_one

/-- Every power of a square row-stochastic matrix is row-stochastic. -/
theorem IsStochasticMatrix.pow [DecidableEq S] (hP : IsStochasticMatrix P) (t : ℕ) :
    IsStochasticMatrix (P ^ t) :=
  Nat.rec (by rw [pow_zero]; exact isStochasticMatrix_one)
    (fun _ ih ↦ by rw [pow_succ]; exact ih.mul hP) t

/-- Total-variation contraction: right multiplication by a stochastic matrix is nonexpansive. -/
theorem IsStochasticMatrix.tvDistVec_vecMul_le (hP : IsStochasticMatrix P) (μ ν : S → ℝ) :
    tvDistVec (μ ᵥ* P) (ν ᵥ* P) ≤ tvDistVec μ ν := by
  simp only [tvDistVec_apply]; refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  calc ∑ y, |(μ ᵥ* P) y - (ν ᵥ* P) y| = ∑ y, |∑ x, (μ x - ν x) * P x y| :=
        sum_congr rfl fun _ _ ↦ by
          simp only [Matrix.vecMul, dotProduct, ← sum_sub_distrib, ← sub_mul]
    _ ≤ ∑ y, ∑ x, |(μ x - ν x) * P x y| := sum_le_sum fun _ _ ↦ abs_sum_le_sum_abs _ _
    _ = ∑ x, ∑ y, |μ x - ν x| * P x y := by
        rw [sum_comm]; exact sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ by
          rw [abs_mul, abs_of_nonneg (hP.nonneg x y)]
    _ = ∑ x, |μ x - ν x| := sum_congr rfl fun x _ ↦ by rw [← mul_sum, hP.row_sum x, mul_one]

/-- Stationarity is preserved by powers of $P$. -/
lemma IsStationaryMeasure.pow [DecidableEq S] {π : S → ℝ} (hπ : IsStationaryMeasure P π) (t : ℕ) :
    IsStationaryMeasure (P ^ t) π :=
  Nat.rec (by simp [isStationaryMeasure_iff])
    (fun _ ih ↦ by rw [isStationaryMeasure_iff, pow_succ, ← Matrix.vecMul_vecMul, ih, hπ]) t

/-- Monotonicity: $t \mapsto d_{\mathrm{TV}}(\nu P^t, \pi)$ is antitone when $\pi P = \pi$. -/
theorem IsStochasticMatrix.tvDistVec_vecMul_pow_antitone [DecidableEq S] {π : S → ℝ}
    (hP : IsStochasticMatrix P) (hπ : IsStationaryMeasure P π) (ν : S → ℝ) :
    Antitone (fun t : ℕ ↦ tvDistVec (ν ᵥ* P ^ t) π) :=
  antitone_nat_of_succ_le fun t ↦ calc
    tvDistVec (ν ᵥ* P ^ (t + 1)) π = tvDistVec ((ν ᵥ* P ^ t) ᵥ* P) (π ᵥ* P) := by
      rw [pow_succ, ← Matrix.vecMul_vecMul, (isStationaryMeasure_iff P π).mp hπ]
    _ ≤ tvDistVec (ν ᵥ* P ^ t) π := hP.tvDistVec_vecMul_le _ _
end StochasticContraction

/-- Positive witness: `swapMatrixFinTwo` is reversible with respect to `(1/2, 1/2)`. -/
lemma isReversibleMeasure_swapMatrixFinTwo :
    IsReversibleMeasure swapMatrixFinTwo (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) := fun i j ↦ by
  fin_cases i <;> fin_cases j <;> norm_num [swapMatrixFinTwo_apply]

end ProbabilityTheory

namespace Matrix
open ProbabilityTheory

/-! ### 4. Matrix aperiodicity, kernel bridge, and primitivity characterization -/

section Aperiodic
variable {S R : Type*} [Fintype S] [DecidableEq S]

section SemiringOrder
variable [Semiring R] [PartialOrder R]
/-- Matrix $A$ is *aperiodic* if $(A^k)_{x, x} > 0$ for all sufficiently large $k$ and all $x$. -/
def IsAperiodic (A : Matrix S S R) : Prop := ∀ x : S, ∃ N : ℕ, ∀ k : ℕ, N ≤ k → 0 < (A ^ k) x x

lemma isAperiodic_def (A : Matrix S S R) :
    A.IsAperiodic = ∀ x : S, ∃ N : ℕ, ∀ k : ℕ, N ≤ k → 0 < (A ^ k) x x := rfl

@[simp, grind =] lemma isAperiodic_iff (A : Matrix S S R) :
    A.IsAperiodic ↔ ∀ x : S, ∃ N : ℕ, ∀ k : ℕ, N ≤ k → 0 < (A ^ k) x x := Iff.rfl
end SemiringOrder

section OrderedCommRing
variable [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
/-- For an irreducible matrix on a nonempty finite space, `A.IsAperiodic ↔ matrixPeriod A = 1`. -/
theorem isAperiodic_iff_matrixPeriod_eq_one [Nonempty S] {A : Matrix S S R}
    (hA : A.IsIrreducible) : A.IsAperiodic ↔ matrixPeriod A = 1 := by
  refine ⟨fun hAp ↦ ?_, fun hper x ↦ ?_⟩
  · obtain ⟨x₀⟩ := ‹Nonempty S›; obtain ⟨N, hN⟩ := hAp x₀; set k := max N 1
    have h1 : (k : ℤ) ∈ returnTimeSubgroup A x₀ :=
      mem_returnTimeSubgroup_of_pow_pos (le_max_right N 1) (hN k (le_max_left N 1))
    have h2 : ((k + 1 : ℕ) : ℤ) ∈ returnTimeSubgroup A x₀ :=
      mem_returnTimeSubgroup_of_pow_pos (by omega) (hN (k + 1) (by omega))
    have hone : (1 : ℤ) ∈ returnTimeSubgroup A x₀ := by
      simpa using (returnTimeSubgroup A x₀).sub_mem h2 h1
    rw [returnTimeSubgroup_eq_zmultiples_statePeriod, Int.mem_zmultiples_iff,
      show (1 : ℤ) = ((1 : ℕ) : ℤ) by rfl, Int.ofNat_dvd] at hone
    rw [matrixPeriod_eq_statePeriod hA x₀]; exact Nat.dvd_one.mp hone
  · have hadd : ∀ a ∈ {k : ℕ | 1 ≤ k ∧ 0 < (A ^ k) x x}, ∀ b ∈ {k : ℕ | 1 ≤ k ∧ 0 < (A ^ k) x x},
        a + b ∈ {k : ℕ | 1 ≤ k ∧ 0 < (A ^ k) x x} :=
      fun _ ha _ hb ↦ ⟨le_add_of_le_left ha.1, pow_apply_add_pos_of_pos hA.nonneg ha.2 hb.2⟩
    obtain ⟨N, hN⟩ := eventually_atTop.mp (Nat.eventually_mem_of_setGcd_dvd hadd)
    refine ⟨N, fun k hk ↦ (hN k hk ?_).2⟩
    rw [← statePeriod_def, (matrixPeriod_eq_statePeriod hA x).symm.trans hper]; exact one_dvd k

/-- A matrix over a linearly ordered commutative ring is primitive iff irreducible and aperiodic. -/
theorem isPrimitive_iff_isIrreducible_and_isAperiodic (A : Matrix S S R) :
    A.IsPrimitive ↔ A.IsIrreducible ∧ A.IsAperiodic := by
  refine ⟨fun hP ↦ let ⟨k, hk0, hk⟩ := hP.exists_pos_pow
    ⟨hP.isIrreducible, fun x ↦ ⟨k, fun m hm ↦ pow_apply_pos_of_le hP.nonneg hk0 hk hm x x⟩⟩,
    fun ⟨hIrr, hAp⟩ ↦ ?_⟩
  choose m hm1 hm using fun x y : S ↦ hIrr.hasAccess x y; choose N hN using hAp
  set K : ℕ := (univ.sup fun p : S × S ↦ N p.1 + m p.1 p.2) + 1
  refine ⟨hIrr.nonneg, K, Nat.succ_pos _, fun x y ↦ ?_⟩
  have hle : N x + m x y ≤ K :=
    (le_sup (f := fun p : S × S ↦ N p.1 + m p.1 p.2) (mem_univ (x, y))).trans (Nat.le_succ _)
  rw [show K = (K - m x y) + m x y by omega]
  exact pow_apply_add_pos_of_pos hIrr.nonneg (hN x (K - m x y) (by omega)) (hm x y)
end OrderedCommRing

/-- Unconditional bridge to `TauCeti`'s kernel aperiodicity via `Matrix.rowStochastic.toKernel`. -/
theorem isAperiodic_iff_isAperiodic_toKernel [MeasurableSpace S] [MeasurableSingletonClass S]
    (M : rowStochastic ℝ≥0 S) : M.val.IsAperiodic ↔ (rowStochastic.toKernel M).IsAperiodic := by
  have hpow (k : ℕ) (x : S) :
      ((rowStochastic.toKernel M) ^ k) x {x} = (((M.val ^ k) x x : ℝ≥0) : ℝ≥0∞) := by
    rw [← rowStochastic.toKernel_pow, rowStochastic.toKernel_apply_singleton,
      SubmonoidClass.coe_pow]
  rw [Kernel.isAperiodic_iff]; refine ⟨fun hAp x ↦ ?_, fun hAp x ↦ ?_⟩
  · obtain ⟨N, hN⟩ := hAp x; set k := max N 1
    have hmem {m : ℕ} (hm0 : 0 < m) (hpos : 0 < (M.val ^ m) x x) :
        m ∈ (rowStochastic.toKernel M).returnLengths x := by
      rw [Kernel.mem_returnLengths, hpow, ENNReal.coe_pos]; exact ⟨hm0, hpos⟩
    exact Nat.dvd_one.mp ((Nat.dvd_add_right (Kernel.period_dvd_of_mem_returnLengths
      (hmem (lt_of_lt_of_le Nat.zero_lt_one (le_max_right N 1)) (hN k (le_max_left N 1))))).mp
      (Kernel.period_dvd_of_mem_returnLengths (hmem (Nat.succ_pos k) (hN (k + 1) (by omega)))))
  · obtain ⟨N, hN⟩ := eventually_atTop.mp
      (Kernel.eventually_pos_pow_apply_singleton_self_of_period_eq_one (hAp x))
    exact ⟨N, fun k hk ↦ by simpa [hpow k x, ENNReal.coe_pos] using hN k hk⟩
end Aperiodic

/-! ### 5. Symmetrized Markov operator and reality of reversible eigenvalues -/

section SymmetrizedMarkov
variable {S : Type*}

/-- The symmetrized Markov matrix $A_{x, y} = \sqrt{\pi(x)}\,P(x, y) / \sqrt{\pi(y)}$. -/
noncomputable def symmetrizedMarkov (P : Matrix S S ℝ) (π : S → ℝ) : Matrix S S ℝ :=
  fun x y ↦ √(π x) * P x y / √(π y)

lemma symmetrizedMarkov_def (P : Matrix S S ℝ) (π : S → ℝ) :
    symmetrizedMarkov P π = fun x y ↦ √(π x) * P x y / √(π y) := rfl

@[simp, grind =] lemma symmetrizedMarkov_apply (P : Matrix S S ℝ) (π : S → ℝ) (x y : S) :
    symmetrizedMarkov P π x y = √(π x) * P x y / √(π y) := rfl

/-- Under detailed balance and $\pi > 0$, `symmetrizedMarkov P π` is symmetric. -/
theorem isSymm_symmetrizedMarkov {P : Matrix S S ℝ} {π : S → ℝ}
    (hrev : IsReversibleMeasure P π) (hπ : ∀ x, 0 < π x) : (symmetrizedMarkov P π).IsSymm := by
  ext x y; simp only [transpose_apply, symmetrizedMarkov_apply]
  rw [div_eq_div_iff (Real.sqrt_pos.mpr (hπ x)).ne' (Real.sqrt_pos.mpr (hπ y)).ne']
  calc √(π y) * P y x * √(π y) = (√(π y) * √(π y)) * P y x := by ring
    _ = π y * P y x := by rw [Real.mul_self_sqrt (hπ y).le]
    _ = π x * P x y := (hrev x y).symm
    _ = (√(π x) * √(π x)) * P x y := by rw [Real.mul_self_sqrt (hπ x).le]
    _ = √(π x) * P x y * √(π x) := by ring

/-- Eigenvector correspondence between $P$ and `symmetrizedMarkov P π` when $\pi > 0$. -/
theorem mulVec_eq_smul_iff_symmetrizedMarkov [Fintype S] {P : Matrix S S ℝ} {π : S → ℝ}
    (hπ : ∀ x, 0 < π x) (v : S → ℝ) (r : ℝ) :
    P *ᵥ v = r • v ↔
      symmetrizedMarkov P π *ᵥ (fun x ↦ √(π x) * v x) = r • (fun x ↦ √(π x) * v x) := by
  have hentry (x : S) : (symmetrizedMarkov P π *ᵥ (fun y ↦ √(π y) * v y)) x =
      √(π x) * (P *ᵥ v) x := by
    simp only [mulVec, dotProduct, symmetrizedMarkov_apply, mul_sum]
    exact sum_congr rfl fun y _ ↦ by
      have hsy : √(π y) ≠ 0 := (Real.sqrt_pos.mpr (hπ y)).ne'; field_simp [hsy]
  refine ⟨fun hv ↦ funext fun x ↦ by rw [hentry x, congrFun hv x]; simp [mul_left_comm],
    fun hAv ↦ funext fun x ↦ mul_left_cancel₀ (Real.sqrt_pos.mpr (hπ x)).ne'
      (by simpa [mul_left_comm, hentry x] using congrFun hAv x)⟩

variable [Fintype S] [DecidableEq S]

private lemma spectrum_eq_of_conj {K : Type*} [CommRing K] {D Dinv A B : Matrix S S K}
    (h1 : D * Dinv = 1) (h2 : Dinv * D = 1) (hB : B = D * A * Dinv) :
    spectrum K B = spectrum K A := by
  have hD : IsUnit D := ⟨⟨D, Dinv, h1, h2⟩, rfl⟩
  have hDi : IsUnit Dinv := ⟨⟨Dinv, D, h2, h1⟩, rfl⟩
  ext r; simp only [spectrum.mem_iff, not_iff_not]
  rw [show algebraMap K (Matrix S S K) r - B = D * (algebraMap K (Matrix S S K) r - A) * Dinv by
    rw [Matrix.mul_sub, Matrix.sub_mul, ← Algebra.commutes r D, hB]; congr 1
    rw [Matrix.mul_assoc, h1, Matrix.mul_one]]
  refine ⟨fun h ↦ ?_, fun h ↦ (hD.mul h).mul hDi⟩
  have hinv : Dinv * (D * (algebraMap K (Matrix S S K) r - A) * Dinv) * D =
      algebraMap K (Matrix S S K) r - A := by
    simp only [Matrix.mul_assoc, h2, Matrix.mul_one]; rw [← Matrix.mul_assoc, h2, Matrix.one_mul]
  exact hinv ▸ (hDi.mul h).mul hD

private lemma diag_sqrt_mul_inv {π : S → ℝ} (hπ : ∀ x, 0 < π x) :
    diagonal (fun x ↦ √(π x)) * diagonal (fun x ↦ (√(π x))⁻¹) = 1 := by
  rw [diagonal_mul_diagonal, show (fun x ↦ √(π x) * (√(π x))⁻¹) = fun _ ↦ 1 from funext fun x ↦
    mul_inv_cancel₀ (Real.sqrt_pos.mpr (hπ x)).ne', diagonal_one]

private lemma diag_inv_mul_sqrt {π : S → ℝ} (hπ : ∀ x, 0 < π x) :
    diagonal (fun x ↦ (√(π x))⁻¹) * diagonal (fun x ↦ √(π x)) = 1 := by
  rw [diagonal_mul_diagonal, show (fun x ↦ (√(π x))⁻¹ * √(π x)) = fun _ ↦ 1 from funext fun x ↦
    inv_mul_cancel₀ (Real.sqrt_pos.mpr (hπ x)).ne', diagonal_one]

/-- Explicit similarity factorization `symmetrizedMarkov P π = D * P * D⁻¹`. -/
theorem symmetrizedMarkov_eq_diagonal_mul_diagonal (P : Matrix S S ℝ) (π : S → ℝ) :
    symmetrizedMarkov P π = diagonal (fun x ↦ √(π x)) * P * diagonal (fun x ↦ (√(π x))⁻¹) := by
  ext x y; simp [symmetrizedMarkov_apply, mul_diagonal, diagonal_mul, div_eq_mul_inv]

section SymmSpectrum
variable {P : Matrix S S ℝ} {π : S → ℝ}
/-- Intertwining similarity identity $D P = A D$ for $D = \mathrm{diag}(\sqrt{\pi})$, $\pi > 0$. -/
theorem diagonal_sqrt_mul_eq_symmetrizedMarkov_mul_diagonal_sqrt (hπ : ∀ x, 0 < π x) :
    diagonal (fun x ↦ √(π x)) * P = symmetrizedMarkov P π * diagonal (fun x ↦ √(π x)) := by
  ext x y; simp [diagonal_mul, mul_diagonal, symmetrizedMarkov_apply,
    div_mul_cancel₀ _ (Real.sqrt_pos.mpr (hπ y)).ne']

/-- Matrix powers commute with symmetrization when $\pi > 0$. -/
theorem symmetrizedMarkov_pow (hπ : ∀ x, 0 < π x) (k : ℕ) :
    (symmetrizedMarkov P π) ^ k = symmetrizedMarkov (P ^ k) π := by
  induction k with
  | zero => simp [symmetrizedMarkov_eq_diagonal_mul_diagonal, diag_sqrt_mul_inv hπ]
  | succ k ih =>
    rw [pow_succ, ih, pow_succ, symmetrizedMarkov_eq_diagonal_mul_diagonal (P ^ k),
      symmetrizedMarkov_eq_diagonal_mul_diagonal P, symmetrizedMarkov_eq_diagonal_mul_diagonal]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (diagonal (fun x ↦ (√(π x))⁻¹)) (diagonal (fun x ↦ √(π x))),
      diag_inv_mul_sqrt hπ, Matrix.one_mul]

/-- Characteristic polynomial invariance under symmetrization when $\pi > 0$. -/
theorem charpoly_symmetrizedMarkov (hπ : ∀ x, 0 < π x) :
    (symmetrizedMarkov P π).charpoly = P.charpoly := by
  rw [symmetrizedMarkov_eq_diagonal_mul_diagonal, charpoly_mul_comm, ← Matrix.mul_assoc,
    diag_inv_mul_sqrt hπ, Matrix.one_mul]

/-- Real spectrum invariance under symmetrization when $\pi > 0$. -/
theorem spectrum_symmetrizedMarkov_real (hπ : ∀ x, 0 < π x) :
    spectrum ℝ (symmetrizedMarkov P π) = spectrum ℝ P :=
  spectrum_eq_of_conj (diag_sqrt_mul_inv hπ) (diag_inv_mul_sqrt hπ)
    (symmetrizedMarkov_eq_diagonal_mul_diagonal P π)

/-- Complex spectrum invariance under symmetrization when $\pi > 0$. -/
theorem spectrum_symmetrizedMarkov_complex (hπ : ∀ x, 0 < π x) :
    spectrum ℂ ((symmetrizedMarkov P π).map Complex.ofReal) =
      spectrum ℂ (P.map Complex.ofReal) := by
  have hm := congrArg Complex.ofRealHom.mapMatrix (diag_sqrt_mul_inv hπ)
  have hm' := congrArg Complex.ofRealHom.mapMatrix (diag_inv_mul_sqrt hπ)
  rw [map_mul, map_one] at hm hm'
  exact spectrum_eq_of_conj hm hm' (by ext x y; simp [RingHom.mapMatrix_apply, mul_diagonal,
    diagonal_mul, symmetrizedMarkov_apply, div_eq_mul_inv])

/-- Complex eigenvalues of reversible $P$ ($\pi > 0$) are eigenvalues of `symmetrizedMarkov`. -/
theorem exists_eigenvalue_eq_of_mem_spectrum_complex (hrev : IsReversibleMeasure P π)
    (hπ : ∀ x, 0 < π x) {μ : ℂ} (hμ : μ ∈ spectrum ℂ (P.map Complex.ofReal)) :
    ∃ i : S, μ = ((isHermitian_iff_isSymm.mpr (isSymm_symmetrizedMarkov hrev hπ)).eigenvalues i :
      ℂ) := by
  have hroot := mem_spectrum_iff_isRoot_charpoly.mp hμ
  rw [show (P.map Complex.ofReal).charpoly = P.charpoly.map Complex.ofRealHom from
      Matrix.charpoly_map P Complex.ofRealHom, ← charpoly_symmetrizedMarkov hπ,
    (isHermitian_iff_isSymm.mpr (isSymm_symmetrizedMarkov hrev hπ)).charpoly_eq] at hroot
  simp only [Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
    Polynomial.IsRoot.def, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C, prod_eq_zero_iff] at hroot
  obtain ⟨i, _, hi⟩ := hroot; exact ⟨i, sub_eq_zero.mp hi⟩

/-- Every complex eigenvalue of a reversible matrix with $\pi > 0$ has zero imaginary part. -/
theorem im_eq_zero_of_mem_spectrum_of_isReversibleMeasure (hrev : IsReversibleMeasure P π)
    (hπ : ∀ x, 0 < π x) {μ : ℂ} (hμ : μ ∈ spectrum ℂ (P.map Complex.ofReal)) : μ.im = 0 := by
  obtain ⟨i, rfl⟩ := exists_eigenvalue_eq_of_mem_spectrum_complex hrev hπ hμ; simp

/-- Every eigenvalue of `symmetrizedMarkov P π` belongs to `spectrum ℝ P`. -/
theorem eigenvalues_symmetrizedMarkov_mem_spectrum_real (hrev : IsReversibleMeasure P π)
    (hπ : ∀ x, 0 < π x) (i : S) :
    (isHermitian_iff_isSymm.mpr (isSymm_symmetrizedMarkov hrev hπ)).eigenvalues i ∈ spectrum ℝ P :=
  (spectrum_symmetrizedMarkov_real hπ) ▸
    (isHermitian_iff_isSymm.mpr (isSymm_symmetrizedMarkov hrev hπ)).eigenvalues_mem_spectrum_real i
end SymmSpectrum
end SymmetrizedMarkov

/-! ### 6. Lazy chains, spectral gap, and relaxation time -/

private lemma mulVec_one_of_isStochasticMatrix {S : Type*} [Fintype S] {P : Matrix S S ℝ}
    (hP : IsStochasticMatrix P) : P *ᵥ (fun _ : S ↦ (1 : ℝ)) = (1 : ℝ) • (fun _ : S ↦ (1 : ℝ)) := by
  ext x; simp [mulVec, dotProduct, hP.row_sum x]

section LazyChain
variable {S : Type*} [DecidableEq S]

/-- The standard $\frac{1}{2}$-lazy Markov chain $P_{\mathrm{lazy}} = \frac{1}{2}(I + P)$. -/
noncomputable def lazyChain (P : Matrix S S ℝ) : Matrix S S ℝ := (1 / 2 : ℝ) • (1 + P)

lemma lazyChain_def (P : Matrix S S ℝ) : P.lazyChain = (1 / 2 : ℝ) • (1 + P) := rfl

@[simp, grind =] lemma lazyChain_apply (P : Matrix S S ℝ) (x y : S) :
    P.lazyChain x y = (1 / 2 : ℝ) * ((if x = y then 1 else 0) + P x y) := by
  simp [lazyChain_def, Matrix.one_apply]

/-- Detailed balance is preserved by `lazyChain`. -/
theorem isReversibleMeasure_lazyChain {P : Matrix S S ℝ} {π : S → ℝ}
    (hrev : IsReversibleMeasure P π) : IsReversibleMeasure P.lazyChain π := fun x y ↦ by
  simp only [lazyChain_apply]
  by_cases hxy : x = y
  · subst hxy; rfl
  · simp only [hxy, Ne.symm hxy, ↓reduceIte, zero_add]; linarith [hrev x y]

variable [Fintype S] {P : Matrix S S ℝ}
/-- The lazy chain of a row-stochastic matrix is row-stochastic. -/
theorem isStochasticMatrix_lazyChain (hP : IsStochasticMatrix P) :
    IsStochasticMatrix P.lazyChain :=
  ⟨fun x y ↦ by rw [lazyChain_apply]; have := hP.nonneg x y; split_ifs <;> linarith, fun x ↦ by
    simp only [lazyChain_apply, ← mul_sum, sum_add_distrib, sum_ite_eq, mem_univ, ↓reduceIte,
      hP.row_sum x]; norm_num⟩

/-- A weight vector $\pi$ is stationary for `P.lazyChain` iff it is stationary for $P$. -/
theorem isStationaryMeasure_lazyChain_iff {π : S → ℝ} :
    IsStationaryMeasure P.lazyChain π ↔ IsStationaryMeasure P π := by
  simp only [isStationaryMeasure_iff, lazyChain_def, vecMul_smul, vecMul_add, vecMul_one]
  constructor <;> intro h <;> ext x <;>
    have hx := congrFun h x <;> simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul] at hx ⊢ <;>
    linarith

/-- The lazy chain of any irreducible real matrix is primitive. -/
theorem isPrimitive_lazyChain_of_isIrreducible (hIrr : P.IsIrreducible) :
    P.lazyChain.IsPrimitive := by
  obtain ⟨hnn, k, hk0, hk⟩ := hIrr.isPrimitive_one_add
  refine ⟨fun x y ↦ ?_, k, hk0, fun x y ↦ ?_⟩
  · rw [lazyChain_def, Matrix.smul_apply, smul_eq_mul]; exact mul_nonneg (by norm_num) (hnn x y)
  · rw [lazyChain_def, smul_pow, Matrix.smul_apply, smul_eq_mul]
    exact mul_pos (by positivity) (hk x y)
end LazyChain

section SpectralGap
variable {S : Type*} [Fintype S] [DecidableEq S]

/-- Second-largest eigenvalue modulus $\lambda_*$: supremum of $\|\mu\|$ over roots $\mu \ne 1$ of
$(P.\mathrm{map}\ \mathbb{C}).\mathrm{charpoly}$, plus $1$ if $1$ has multiplicity $\ge 2$. -/
noncomputable def secondEigenvalueAbs (P : Matrix S S ℝ) : ℝ :=
  sSup {r : ℝ | ∃ μ : ℂ, ((μ ≠ 1 ∧ (P.map Complex.ofReal).charpoly.IsRoot μ) ∨
    (μ = 1 ∧ 2 ≤ (P.map Complex.ofReal).charpoly.rootMultiplicity 1)) ∧ r = ‖μ‖}

lemma secondEigenvalueAbs_def (P : Matrix S S ℝ) :
    P.secondEigenvalueAbs = sSup {r : ℝ | ∃ μ : ℂ,
      ((μ ≠ 1 ∧ (P.map Complex.ofReal).charpoly.IsRoot μ) ∨
        (μ = 1 ∧ 2 ≤ (P.map Complex.ofReal).charpoly.rootMultiplicity 1)) ∧ r = ‖μ‖} := rfl

lemma secondEigenvalueAbs_nonneg (P : Matrix S S ℝ) : 0 ≤ P.secondEigenvalueAbs :=
  Real.sSup_nonneg fun _ ⟨_, _, hr⟩ ↦ hr ▸ norm_nonneg _

/-- Absolute spectral gap $\gamma_* = 1 - \lambda_*$. -/
noncomputable def absSpectralGap (P : Matrix S S ℝ) : ℝ := 1 - P.secondEigenvalueAbs

lemma absSpectralGap_def (P : Matrix S S ℝ) : P.absSpectralGap = 1 - P.secondEigenvalueAbs := rfl

lemma absSpectralGap_le_one (P : Matrix S S ℝ) : P.absSpectralGap ≤ 1 := by
  rw [absSpectralGap_def]; linarith [secondEigenvalueAbs_nonneg P]

/-- Relaxation time $\tau_{\mathrm{rel}} = 1 / \gamma_*$ (guard with `0 < P.absSpectralGap`). -/
noncomputable def relaxationTime (P : Matrix S S ℝ) : ℝ := 1 / P.absSpectralGap

lemma relaxationTime_def (P : Matrix S S ℝ) : P.relaxationTime = 1 / P.absSpectralGap := rfl

private lemma secondEigenvalueAbs_set_finite (P : Matrix S S ℝ) :
    {r : ℝ | ∃ μ : ℂ, ((μ ≠ 1 ∧ (P.map Complex.ofReal).charpoly.IsRoot μ) ∨
      (μ = 1 ∧ 2 ≤ (P.map Complex.ofReal).charpoly.rootMultiplicity 1)) ∧ r = ‖μ‖}.Finite := by
  refine ((P.map Complex.ofReal).charpoly.roots.toFinset.finite_toSet.image
    (fun μ : ℂ ↦ ‖μ‖)).subset fun _ ⟨μ, hcond, hr⟩ ↦ ⟨μ, ?_, hr.symm⟩
  have hne : (P.map Complex.ofReal).charpoly ≠ 0 := (charpoly_monic _).ne_zero
  rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hne]
  rcases hcond with ⟨_, h⟩ | ⟨rfl, hm⟩ <;> [exact h;
    exact (Polynomial.rootMultiplicity_pos hne).mp (by omega)]

section SpectralGapProps
variable {P : Matrix S S ℝ}
lemma secondEigenvalueAbs_le_iff {c : ℝ} (hc : 0 ≤ c) :
    P.secondEigenvalueAbs ≤ c ↔
      ∀ μ : ℂ, ((μ ≠ 1 ∧ (P.map Complex.ofReal).charpoly.IsRoot μ) ∨
        (μ = 1 ∧ 2 ≤ (P.map Complex.ofReal).charpoly.rootMultiplicity 1)) → ‖μ‖ ≤ c :=
  ⟨fun h μ hμ ↦ (le_csSup (secondEigenvalueAbs_set_finite P).bddAbove ⟨μ, hμ, rfl⟩).trans h,
    fun h ↦ Real.sSup_le (fun _ ⟨μ, hμ, hr⟩ ↦ hr ▸ h μ hμ) hc⟩

lemma norm_le_secondEigenvalueAbs_of_mem_spectrum {μ : ℂ}
    (hμ : μ ∈ spectrum ℂ (P.map Complex.ofReal)) (hne : μ ≠ 1) : ‖μ‖ ≤ P.secondEigenvalueAbs :=
  le_csSup (secondEigenvalueAbs_set_finite P).bddAbove
    ⟨μ, Or.inl ⟨hne, mem_spectrum_iff_isRoot_charpoly.mp hμ⟩, rfl⟩

/-- Every complex eigenvalue of a row-stochastic matrix has modulus at most $1$. -/
theorem norm_le_one_of_mem_spectrum_of_isStochasticMatrix (hP : IsStochasticMatrix P) {μ : ℂ}
    (hμ : μ ∈ spectrum ℂ (P.map Complex.ofReal)) : ‖μ‖ ≤ 1 := by
  obtain ⟨z, hz, hPz⟩ := mem_spectrum_iff_exists_mulVec_eq_smul.mp hμ
  exact norm_le_of_mulVec_le_smul hP.nonneg (fun _ ↦ zero_lt_one)
    (mulVec_one_of_isStochasticMatrix hP).le hz hPz

/-- For every row-stochastic matrix $P$, `P.secondEigenvalueAbs ≤ 1`. -/
theorem secondEigenvalueAbs_le_one (hP : IsStochasticMatrix P) : P.secondEigenvalueAbs ≤ 1 := by
  rw [secondEigenvalueAbs_le_iff zero_le_one]
  rintro μ (⟨_, hr⟩ | ⟨rfl, _⟩) <;> [exact norm_le_one_of_mem_spectrum_of_isStochasticMatrix hP
    (mem_spectrum_iff_isRoot_charpoly.mpr hr); simp]

/-- For every primitive row-stochastic matrix $P$, `P.secondEigenvalueAbs < 1`. -/
theorem secondEigenvalueAbs_lt_one_of_isPrimitive (hP : IsStochasticMatrix P)
    (hPrim : P.IsPrimitive) : P.secondEigenvalueAbs < 1 := by
  set T : Set ℝ := {r : ℝ | ∃ μ : ℂ, ((μ ≠ 1 ∧ (P.map Complex.ofReal).charpoly.IsRoot μ) ∨
    (μ = 1 ∧ 2 ≤ (P.map Complex.ofReal).charpoly.rootMultiplicity 1)) ∧ r = ‖μ‖}
  by_cases hT : T.Nonempty
  · obtain ⟨r₀, hr₀, hmax⟩ := (secondEigenvalueAbs_set_finite P).exists_maximal hT
    refine (Real.sSup_le (fun r hr ↦ by by_contra! h; exact (hmax hr h.le).not_gt h)
      (by rcases hr₀ with ⟨_, _, rfl⟩; exact norm_nonneg _)).trans_lt ?_
    obtain ⟨μ, hcond, rfl⟩ := hr₀; have h1 := mulVec_one_of_isStochasticMatrix hP
    rcases hcond with ⟨hne, hr⟩ | ⟨rfl, hm⟩
    · exact hPrim.norm_lt_of_mem_spectrum (fun _ ↦ zero_lt_one) h1
        (mem_spectrum_iff_isRoot_charpoly.mpr hr) (by simpa using hne)
    · have : Nonempty S := by
        by_contra hE; have := not_nonempty_iff.mp hE
        have hp : (P.map Complex.ofReal).charpoly = 1 := by simp [charpoly, det_isEmpty]
        rw [hp, Polynomial.rootMultiplicity_eq_zero (by simp)] at hm; omega
      have hrm : (P.map Complex.ofReal).charpoly.rootMultiplicity (1 : ℂ) =
          P.charpoly.rootMultiplicity (1 : ℝ) := by
        rw [show (P.map Complex.ofReal).charpoly = P.charpoly.map Complex.ofRealHom from
          Matrix.charpoly_map P Complex.ofRealHom, ← map_one Complex.ofRealHom]
        exact (Polynomial.eq_rootMultiplicity_map Complex.ofReal_injective 1).symm
      have := hPrim.isIrreducible.rootMultiplicity_charpoly_eq_one (fun _ ↦ zero_lt_one) h1; omega
  · rw [Set.not_nonempty_iff_eq_empty] at hT
    change sSup T < 1; rw [hT, Real.sSup_empty]; exact zero_lt_one

lemma absSpectralGap_nonneg (hP : IsStochasticMatrix P) : 0 ≤ P.absSpectralGap :=
  sub_nonneg.mpr (secondEigenvalueAbs_le_one hP)

/-- Every primitive row-stochastic matrix has strictly positive absolute spectral gap. -/
theorem absSpectralGap_pos_of_isPrimitive (hP : IsStochasticMatrix P) (hPrim : P.IsPrimitive) :
    0 < P.absSpectralGap := sub_pos.mpr (secondEigenvalueAbs_lt_one_of_isPrimitive hP hPrim)

lemma relaxationTime_mul_absSpectralGap (h : P.absSpectralGap ≠ 0) :
    P.relaxationTime * P.absSpectralGap = 1 := one_div_mul_cancel h

/-- Every primitive row-stochastic matrix satisfies `1 ≤ P.relaxationTime`. -/
theorem one_le_relaxationTime_of_isPrimitive (hP : IsStochasticMatrix P) (hPrim : P.IsPrimitive) :
    1 ≤ P.relaxationTime :=
  (one_le_div (absSpectralGap_pos_of_isPrimitive hP hPrim)).mpr (absSpectralGap_le_one P)

/-- Every primitive row-stochastic matrix satisfies `0 < P.relaxationTime`. -/
theorem relaxationTime_pos_of_isPrimitive (hP : IsStochasticMatrix P) (hPrim : P.IsPrimitive) :
    0 < P.relaxationTime := zero_lt_one.trans_le (one_le_relaxationTime_of_isPrimitive hP hPrim)
end SpectralGapProps
end SpectralGap

/-! ### 7. Worst-case distances, mixing times, and finite-time convergence -/

section MixingTimes
variable {S : Type*} [Fintype S]

/-- Convexity: $d_{\mathrm{TV}}(\nu P, \pi) \le \sum_x \nu(x)\,d_{\mathrm{TV}}(P_x, \pi)$. -/
lemma tvDistVec_vecMul_le_sum (P : Matrix S S ℝ) (π : S → ℝ) {ν : S → ℝ} (hν : IsProbDist ν) :
    tvDistVec (ν ᵥ* P) π ≤ ∑ x : S, ν x * tvDistVec (P x) π := by
  have h1 (y : S) : (ν ᵥ* P) y - π y = ∑ x : S, ν x * (P x y - π y) := by
    simp only [vecMul, dotProduct, mul_sub, sum_sub_distrib, ← sum_mul, hν.sum_eq_one, one_mul]
  have hsum : ∑ y, |(ν ᵥ* P) y - π y| ≤ ∑ x, ν x * ∑ y, |P x y - π y| := calc
    _ = ∑ y, |∑ x, ν x * (P x y - π y)| := sum_congr rfl fun y _ ↦ by rw [h1 y]
    _ ≤ ∑ y, ∑ x, |ν x * (P x y - π y)| := sum_le_sum fun _ _ ↦ abs_sum_le_sum_abs _ _
    _ = ∑ x, ∑ y, ν x * |P x y - π y| := by
        rw [sum_comm]; exact sum_congr rfl fun x _ ↦ sum_congr rfl fun _ _ ↦ by
          rw [abs_mul, abs_of_nonneg (hν.nonneg x)]
    _ = ∑ x, ν x * ∑ y, |P x y - π y| := sum_congr rfl fun _ _ ↦ (mul_sum ..).symm
  calc tvDistVec (ν ᵥ* P) π ≤ (1 / 2 : ℝ) * ∑ x, ν x * ∑ y, |P x y - π y| :=
        mul_le_mul_of_nonneg_left hsum (by norm_num)
    _ = ∑ x, ν x * tvDistVec (P x) π := by
        rw [mul_sum]; exact sum_congr rfl fun _ _ ↦ by rw [tvDistVec_apply]; ring

variable [DecidableEq S]

/-- Worst-case TV distance at step $t$: $d(t) = \sup_{\nu} d_{\mathrm{TV}}(\nu P^t, \pi)$. -/
noncomputable def maxTvDist (P : Matrix S S ℝ) (π : S → ℝ) (t : ℕ) : ℝ :=
  sSup {r : ℝ | ∃ ν : S → ℝ, IsProbDist ν ∧ r = tvDistVec (ν ᵥ* P ^ t) π}

lemma maxTvDist_def (P : Matrix S S ℝ) (π : S → ℝ) (t : ℕ) :
    P.maxTvDist π t = sSup {r : ℝ | ∃ ν : S → ℝ, IsProbDist ν ∧ r = tvDistVec (ν ᵥ* P ^ t) π} := rfl

lemma maxTvDist_nonneg (P : Matrix S S ℝ) (π : S → ℝ) (t : ℕ) : 0 ≤ P.maxTvDist π t :=
  Real.sSup_nonneg fun _ ⟨_, _, hr⟩ ↦ hr ▸ tvDistVec_nonneg _ _

private lemma maxTvDist_le_sup'_aux [Nonempty S] (P : Matrix S S ℝ) (π : S → ℝ) (t : ℕ)
    {ν : S → ℝ} (hν : IsProbDist ν) :
    tvDistVec (ν ᵥ* P ^ t) π ≤ univ.sup' univ_nonempty (fun x : S ↦ tvDistVec ((P ^ t) x) π) := by
  set M := univ.sup' univ_nonempty (fun x : S ↦ tvDistVec ((P ^ t) x) π)
  refine (tvDistVec_vecMul_le_sum (P ^ t) π hν).trans ?_
  calc ∑ x, ν x * tvDistVec ((P ^ t) x) π ≤ ∑ x, ν x * M := sum_le_sum fun x _ ↦
        mul_le_mul_of_nonneg_left (le_sup' (f := fun y ↦ tvDistVec ((P ^ t) y) π) (mem_univ x))
          (hν.nonneg x)
    _ = M := by rw [← sum_mul, hν.sum_eq_one, one_mul]

private lemma maxTvDist_bddAbove (P : Matrix S S ℝ) (π : S → ℝ) (t : ℕ) :
    BddAbove {r : ℝ | ∃ ν : S → ℝ, IsProbDist ν ∧ r = tvDistVec (ν ᵥ* P ^ t) π} := by
  by_cases hE : IsEmpty S
  · exact ⟨0, fun _ ⟨_, _, hr⟩ ↦ by subst hr; simp [tvDistVec_apply]⟩
  · have := not_isEmpty_iff.mp hE
    exact ⟨_, fun _ ⟨ν, hν, hr⟩ ↦ hr ▸ maxTvDist_le_sup'_aux P π t hν⟩

lemma tvDistVec_vecMul_pow_le_maxTvDist (P : Matrix S S ℝ) (π : S → ℝ) (t : ℕ)
    {ν : S → ℝ} (hν : IsProbDist ν) : tvDistVec (ν ᵥ* P ^ t) π ≤ P.maxTvDist π t :=
  le_csSup (maxTvDist_bddAbove P π t) ⟨ν, hν, rfl⟩

/-- On a nonempty finite space, `maxTvDist` equals the maximum over Dirac point masses. -/
theorem maxTvDist_eq_sup' [Nonempty S] (P : Matrix S S ℝ) (π : S → ℝ) (t : ℕ) :
    P.maxTvDist π t = univ.sup' univ_nonempty (fun x : S ↦ tvDistVec ((P ^ t) x) π) := by
  refine le_antisymm (Real.sSup_le (fun _ ⟨ν, hν, hr⟩ ↦ hr ▸ maxTvDist_le_sup'_aux P π t hν)
    ((tvDistVec_nonneg _ _).trans (le_sup' (f := fun x : S ↦ tvDistVec ((P ^ t) x) π)
      (mem_univ (Classical.arbitrary S))))) (sup'_le _ _ fun x _ ↦ ?_)
  exact (show Pi.single x (1 : ℝ) ᵥ* P ^ t = (P ^ t) x by
    ext y; simp [vecMul, dotProduct, Pi.single_apply]) ▸
    tvDistVec_vecMul_pow_le_maxTvDist P π t (isProbDist_pi_single x)

/-- Discrete TV mixing time `sInf {t | P.maxTvDist π t ≤ ε}` (guard with `∃ t, ...`). -/
noncomputable def mixingTime (P : Matrix S S ℝ) (π : S → ℝ) (ε : ℝ) : ℕ :=
  sInf {t : ℕ | P.maxTvDist π t ≤ ε}

lemma mixingTime_def (P : Matrix S S ℝ) (π : S → ℝ) (ε : ℝ) :
    P.mixingTime π ε = sInf {t : ℕ | P.maxTvDist π t ≤ ε} := rfl

/-- Worst-case $\ell^2$ distance at step $t$: $d_2(t) = \sup_{\nu} \|\nu P^t - \pi\|_2$. -/
noncomputable def maxL2Dist (P : Matrix S S ℝ) (π : S → ℝ) (t : ℕ) : ℝ :=
  sSup {r : ℝ | ∃ ν : S → ℝ, IsProbDist ν ∧ r = l2Dist (ν ᵥ* P ^ t) π}

lemma maxL2Dist_def (P : Matrix S S ℝ) (π : S → ℝ) (t : ℕ) :
    P.maxL2Dist π t = sSup {r : ℝ | ∃ ν : S → ℝ, IsProbDist ν ∧ r = l2Dist (ν ᵥ* P ^ t) π} := rfl

lemma maxL2Dist_nonneg (P : Matrix S S ℝ) (π : S → ℝ) (t : ℕ) : 0 ≤ P.maxL2Dist π t :=
  Real.sSup_nonneg fun _ ⟨_, _, hr⟩ ↦ hr ▸ l2Dist_nonneg _ _

private lemma maxL2Dist_bddAbove (P : Matrix S S ℝ) (π : S → ℝ) (t : ℕ) :
    BddAbove {r : ℝ | ∃ ν : S → ℝ, IsProbDist ν ∧ r = l2Dist (ν ᵥ* P ^ t) π} :=
  ⟨2 * P.maxTvDist π t, fun _ ⟨ν, hν, hr⟩ ↦ hr ▸ (l2Dist_le_two_mul_tvDistVec _ _).trans
    (mul_le_mul_of_nonneg_left (tvDistVec_vecMul_pow_le_maxTvDist P π t hν) (by norm_num))⟩

/-- Comparison `P.maxL2Dist π t ≤ 2 * P.maxTvDist π t`. -/
theorem maxL2Dist_le_two_mul_maxTvDist (P : Matrix S S ℝ) (π : S → ℝ) (t : ℕ) :
    P.maxL2Dist π t ≤ 2 * P.maxTvDist π t :=
  Real.sSup_le (fun _ ⟨ν, hν, hr⟩ ↦ hr ▸ (l2Dist_le_two_mul_tvDistVec _ _).trans
    (mul_le_mul_of_nonneg_left (tvDistVec_vecMul_pow_le_maxTvDist P π t hν) (by norm_num)))
    (mul_nonneg (by norm_num) (maxTvDist_nonneg P π t))

/-- Cauchy–Schwarz comparison `P.maxTvDist π t ≤ (1 / 2) * √(card S) * P.maxL2Dist π t`. -/
theorem maxTvDist_le_half_sqrt_card_mul_maxL2Dist (P : Matrix S S ℝ) (π : S → ℝ) (t : ℕ) :
    P.maxTvDist π t ≤ (1 / 2 : ℝ) * √(Fintype.card S : ℝ) * P.maxL2Dist π t :=
  Real.sSup_le (fun _ ⟨ν, hν, hr⟩ ↦ hr ▸ (tvDistVec_le_half_sqrt_card_mul_l2Dist _ _).trans
    (mul_le_mul_of_nonneg_left (le_csSup (maxL2Dist_bddAbove P π t) ⟨ν, hν, rfl⟩)
      (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))))
    (mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) (maxL2Dist_nonneg P π t))

/-- Discrete $\ell^2$ mixing time `sInf {t | P.maxL2Dist π t ≤ ε}` (guard with `∃ t, ...`). -/
noncomputable def l2MixingTime (P : Matrix S S ℝ) (π : S → ℝ) (ε : ℝ) : ℕ :=
  sInf {t : ℕ | P.maxL2Dist π t ≤ ε}

lemma l2MixingTime_def (P : Matrix S S ℝ) (π : S → ℝ) (ε : ℝ) :
    P.l2MixingTime π ε = sInf {t : ℕ | P.maxL2Dist π t ≤ ε} := rfl

section MixingProps
variable {P : Matrix S S ℝ} {π : S → ℝ}
lemma maxTvDist_le_of_forall {t : ℕ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ ν : S → ℝ, IsProbDist ν → tvDistVec (ν ᵥ* P ^ t) π ≤ c) : P.maxTvDist π t ≤ c :=
  Real.sSup_le (fun _ ⟨ν, hν, hr⟩ ↦ hr ▸ h ν hν) hc

/-- For a row-stochastic matrix $P$ with stationary $\pi$, `P.maxTvDist π` is antitone. -/
theorem maxTvDist_antitone (hP : IsStochasticMatrix P) (hπ : IsStationaryMeasure P π) :
    Antitone (P.maxTvDist π) :=
  fun s _ hst ↦ maxTvDist_le_of_forall (maxTvDist_nonneg P π s) fun ν hν ↦
    (hP.tvDistVec_vecMul_pow_antitone hπ ν hst).trans (tvDistVec_vecMul_pow_le_maxTvDist P π s hν)

lemma mixingTime_le_of_le {ε : ℝ} {t : ℕ} (ht : P.maxTvDist π t ≤ ε) : P.mixingTime π ε ≤ t :=
  Nat.sInf_le ht

/-- Guarded attainment for `mixingTime`. -/
theorem maxTvDist_mixingTime_le {ε : ℝ} (h : ∃ t : ℕ, P.maxTvDist π t ≤ ε) :
    P.maxTvDist π (P.mixingTime π ε) ≤ ε :=
  Nat.sInf_mem (show {t : ℕ | P.maxTvDist π t ≤ ε}.Nonempty from h)

lemma l2MixingTime_le_of_le {ε : ℝ} {t : ℕ} (ht : P.maxL2Dist π t ≤ ε) : P.l2MixingTime π ε ≤ t :=
  Nat.sInf_le ht

/-- Guarded attainment for `l2MixingTime`. -/
theorem maxL2Dist_l2MixingTime_le {ε : ℝ} (h : ∃ t : ℕ, P.maxL2Dist π t ≤ ε) :
    P.maxL2Dist π (P.l2MixingTime π ε) ≤ ε :=
  Nat.sInf_mem (show {t : ℕ | P.maxL2Dist π t ≤ ε}.Nonempty from h)

/-- Convergence to equilibrium: for a primitive stochastic matrix $P$, `P.maxTvDist π t → 0`. -/
theorem IsPrimitive.tendsto_maxTvDist (hP : IsStochasticMatrix P) (hPrim : P.IsPrimitive)
    (hπ : IsStationaryMeasure P π) (hπ_prob : IsProbDist π) :
    Tendsto (P.maxTvDist π) atTop (𝓝 0) := by
  have : Nonempty S := hπ_prob.nonempty
  have hIrr : P.IsIrreducible := hPrim.isIrreducible
  have hper : matrixPeriod P = 1 := (isAperiodic_iff_matrixPeriod_eq_one hIrr).mp
    ((isPrimitive_iff_isIrreducible_and_isAperiodic P).mp hPrim).2
  have hπ_pos : ∀ i, 0 < π i := hIrr.transpose.pos_of_mulVec_eq_smul hπ_prob.nonneg
    (fun h0 ↦ by have := hπ_prob.sum_eq_one; simp [h0] at this)
    (by rw [mulVec_transpose, one_smul]; exact hπ)
  have hentry (i j : S) : Tendsto (fun t : ℕ ↦ (P ^ t) i j) atTop (𝓝 (π j)) := by
    obtain ⟨k, _, hk⟩ := hPrim.exists_pos_pow
    simpa [hper] using tendsto_pow_cyclic_of_isIrreducible hIrr zero_lt_one (fun _ ↦ zero_lt_one)
      hπ_pos (mulVec_one_of_isStochasticMatrix hP) (by simpa using hπ)
      (by simpa [dotProduct] using hπ_prob.sum_eq_one) i j 0 ⟨k, by simpa [hper] using hk i j⟩
  rw [Metric.tendsto_atTop]; intro ε hε
  have hpick (i : S) : ∃ N : ℕ, ∀ t ≥ N, tvDistVec ((P ^ t) i) π < ε := by
    have hrow : Tendsto (fun t : ℕ ↦ tvDistVec ((P ^ t) i) π) atTop (𝓝 0) := by
      have hsum : Tendsto (fun t : ℕ ↦ ∑ j : S, |(P ^ t) i j - π j|) atTop (𝓝 0) := by
        simpa using tendsto_finsetSum univ fun j _ ↦
          ((hentry i j).sub (tendsto_const_nhds (x := π j))).abs
      simpa [tvDistVec_apply] using hsum.const_mul (1 / 2 : ℝ)
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hrow) ε hε
    exact ⟨N, fun t ht ↦ by
      simpa [Real.dist_eq, abs_of_nonneg (tvDistVec_nonneg _ _)] using hN t ht⟩
  choose N hN using hpick; refine ⟨univ.sup N, fun t ht ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (maxTvDist_nonneg P π t), maxTvDist_eq_sup']
  exact (sup'_lt_iff univ_nonempty).mpr fun i _ ↦ hN i t ((le_sup (f := N) (mem_univ i)).trans ht)

/-- Uniform finite-time TV convergence for primitive stochastic matrices. -/
theorem IsPrimitive.exists_forall_tvDistVec_vecMul_pow_le (hP : IsStochasticMatrix P)
    (hPrim : P.IsPrimitive) (hπ : IsStationaryMeasure P π) (hπ_prob : IsProbDist π) {ε : ℝ}
    (hε : 0 < ε) : ∃ t : ℕ, ∀ ν : S → ℝ, IsProbDist ν → tvDistVec (ν ᵥ* P ^ t) π ≤ ε := by
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hPrim.tendsto_maxTvDist hP hπ hπ_prob) ε hε
  exact ⟨N, fun ν hν ↦ (tvDistVec_vecMul_pow_le_maxTvDist P π N hν).trans (by
    simpa [Real.dist_eq, abs_of_nonneg (maxTvDist_nonneg P π N)] using (hN N le_rfl).le)⟩

/-- Well-definedness of `mixingTime` for primitive stochastic matrices. -/
theorem IsPrimitive.maxTvDist_mixingTime_le (hP : IsStochasticMatrix P) (hPrim : P.IsPrimitive)
    (hπ : IsStationaryMeasure P π) (hπ_prob : IsProbDist π) {ε : ℝ} (hε : 0 < ε) :
    P.maxTvDist π (P.mixingTime π ε) ≤ ε :=
  let ⟨t, ht⟩ := hPrim.exists_forall_tvDistVec_vecMul_pow_le hP hπ hπ_prob hε
  _root_.Matrix.maxTvDist_mixingTime_le ⟨t, maxTvDist_le_of_forall hε.le ht⟩

/-- Well-definedness of `l2MixingTime` for primitive stochastic matrices. -/
theorem IsPrimitive.maxL2Dist_l2MixingTime_le (hP : IsStochasticMatrix P) (hPrim : P.IsPrimitive)
    (hπ : IsStationaryMeasure P π) (hπ_prob : IsProbDist π) {ε : ℝ} (hε : 0 < ε) :
    P.maxL2Dist π (P.l2MixingTime π ε) ≤ ε :=
  let ⟨t, ht⟩ := hPrim.exists_forall_tvDistVec_vecMul_pow_le hP hπ hπ_prob (half_pos hε)
  _root_.Matrix.maxL2Dist_l2MixingTime_le ⟨t, (maxL2Dist_le_two_mul_maxTvDist P π t).trans (by
    linarith [maxTvDist_le_of_forall (half_pos hε).le ht])⟩
end MixingProps
end MixingTimes

/-! ### 8. Concrete nontrivial witnesses on `Fin 2` and `Fin 3` -/

private lemma swapMatrixFinTwo_sq : swapMatrixFinTwo ^ 2 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    norm_num [pow_two, Matrix.mul_apply, Fin.sum_univ_two, swapMatrixFinTwo_apply, one_apply]

/-- `swapMatrixFinTwo` is irreducible on `Fin 2`. -/
lemma isIrreducible_swapMatrixFinTwo : swapMatrixFinTwo.IsIrreducible := by
  rw [isIrreducible_iff_exists_pow_pos isStochasticMatrix_swapMatrixFinTwo.nonneg]
  intro i j; by_cases h : i = j
  · exact ⟨2, by decide, by subst h; rw [swapMatrixFinTwo_sq]; simp⟩
  · exact ⟨1, by decide, by simp [swapMatrixFinTwo_apply, h]⟩

/-- Negative witness: the periodic 2-cycle `swapMatrixFinTwo` fails `IsAperiodic`. -/
lemma not_isAperiodic_swapMatrixFinTwo : ¬ swapMatrixFinTwo.IsAperiodic := by
  intro hAp; obtain ⟨N, hN⟩ := hAp 0
  have hodd : (swapMatrixFinTwo ^ (2 * N + 1)) 0 0 = 0 := by
    rw [pow_add, pow_mul, swapMatrixFinTwo_sq, one_pow, Matrix.one_mul, pow_one]
    norm_num [swapMatrixFinTwo_apply]
  linarith [hN (2 * N + 1) (by omega)]

/-- Negative witness: `swapMatrixFinTwo` is irreducible yet not primitive. -/
lemma not_isPrimitive_swapMatrixFinTwo : ¬ swapMatrixFinTwo.IsPrimitive := fun h ↦
  not_isAperiodic_swapMatrixFinTwo ((isPrimitive_iff_isIrreducible_and_isAperiodic _).mp h).2

/-- Positive witness: `swapMatrixFinTwo.lazyChain` is primitive on `Fin 2`. -/
lemma isPrimitive_lazyChain_swapMatrixFinTwo : swapMatrixFinTwo.lazyChain.IsPrimitive :=
  isPrimitive_lazyChain_of_isIrreducible isIrreducible_swapMatrixFinTwo

/-- Positive witness: `swapMatrixFinTwo.lazyChain` is aperiodic on `Fin 2`. -/
lemma isAperiodic_lazyChain_swapMatrixFinTwo : swapMatrixFinTwo.lazyChain.IsAperiodic :=
  ((isPrimitive_iff_isIrreducible_and_isAperiodic _).mp isPrimitive_lazyChain_swapMatrixFinTwo).2

private lemma lazyChain_swapMatrixFinTwo_entry (i j : Fin 2) :
    swapMatrixFinTwo.lazyChain i j = (1 / 2 : ℝ) := by
  fin_cases i <;> fin_cases j <;> norm_num [lazyChain_apply, swapMatrixFinTwo_apply]

private lemma secondEigenvalueAbs_symm_fin_two {M : Matrix (Fin 2) (Fin 2) ℝ} {a b : ℝ}
    (h00 : M 0 0 = a) (h11 : M 1 1 = a) (h01 : M 0 1 = b) (h10 : M 1 0 = b)
    (hsum : a + b = 1) (hne : a - b ≠ 1) : M.secondEigenvalueAbs = |a - b| := by
  open Polynomial in
  have hcp : (M.map Complex.ofReal).charpoly = (X - C ((a - b : ℝ) : ℂ)) * (X - C (1 : ℂ)) := by
    rw [charpoly, det_fin_two]
    simp only [charmatrix_apply, map_apply, h00, h11, h01, h10, diagonal_apply_eq,
      diagonal_apply_ne _ (by decide : (0 : Fin 2) ≠ 1),
      diagonal_apply_ne _ (by decide : (1 : Fin 2) ≠ 0), zero_sub]
    have h1 : (a : ℂ) + b = 1 := by exact_mod_cast hsum
    rw [show C ((a - b : ℝ) : ℂ) = C (a : ℂ) - C (b : ℂ) by push_cast; rw [map_sub],
      show C (1 : ℂ) = C (a : ℂ) + C (b : ℂ) by rw [← h1, map_add]]; ring
  have hneC : ((a - b : ℝ) : ℂ) ≠ 1 := by exact_mod_cast hne
  refine le_antisymm ((secondEigenvalueAbs_le_iff (abs_nonneg _)).mpr ?_)
    (by have h := norm_le_secondEigenvalueAbs_of_mem_spectrum
          (mem_spectrum_iff_isRoot_charpoly.mpr (by rw [hcp]; simp)) hneC
        rwa [Complex.norm_real, Real.norm_eq_abs] at h)
  rintro μ (⟨hμne, hr⟩ | ⟨rfl, hm⟩)
  · rw [hcp] at hr; simp only [Polynomial.IsRoot.def, Polynomial.eval_mul, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C, mul_eq_zero, sub_eq_zero] at hr
    rcases hr with rfl | rfl <;> [rw [Complex.norm_real, Real.norm_eq_abs]; exact absurd rfl hμne]
  · rw [hcp, Polynomial.rootMultiplicity_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero _)
      (Polynomial.X_sub_C_ne_zero _)), Polynomial.rootMultiplicity_X_sub_C,
      Polynomial.rootMultiplicity_X_sub_C] at hm
    simp only [hneC.symm, ↓reduceIte, zero_add] at hm; omega

/-- The periodic 2-cycle `swapMatrixFinTwo` has `secondEigenvalueAbs = 1`. -/
lemma secondEigenvalueAbs_swapMatrixFinTwo : swapMatrixFinTwo.secondEigenvalueAbs = 1 := by
  simpa using secondEigenvalueAbs_symm_fin_two (M := swapMatrixFinTwo) (a := 0) (b := 1)
    (by simp) (by simp) (by simp) (by simp) (by norm_num) (by norm_num)

/-- The lazy swap chain on `Fin 2` has `secondEigenvalueAbs = 0`. -/
lemma secondEigenvalueAbs_lazyChain_swapMatrixFinTwo :
    swapMatrixFinTwo.lazyChain.secondEigenvalueAbs = 0 := by
  simpa using secondEigenvalueAbs_symm_fin_two (M := swapMatrixFinTwo.lazyChain) (a := 1 / 2)
    (b := 1 / 2) (lazyChain_swapMatrixFinTwo_entry 0 0) (lazyChain_swapMatrixFinTwo_entry 1 1)
    (lazyChain_swapMatrixFinTwo_entry 0 1) (lazyChain_swapMatrixFinTwo_entry 1 0)
    (by norm_num) (by norm_num)

lemma absSpectralGap_lazyChain_swapMatrixFinTwo : swapMatrixFinTwo.lazyChain.absSpectralGap = 1 :=
  by rw [absSpectralGap_def, secondEigenvalueAbs_lazyChain_swapMatrixFinTwo, sub_zero]

lemma relaxationTime_lazyChain_swapMatrixFinTwo : swapMatrixFinTwo.lazyChain.relaxationTime = 1 :=
  by rw [relaxationTime_def, absSpectralGap_lazyChain_swapMatrixFinTwo, div_one]

/-- The lazy swap chain on `Fin 2` mixes in `1` step (`mixingTime ≤ 1` for `ε ≥ 0`). -/
lemma mixingTime_lazyChain_swapMatrixFinTwo_le_one {ε : ℝ} (hε : 0 ≤ ε) :
    swapMatrixFinTwo.lazyChain.mixingTime (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) ε ≤ 1 := by
  refine mixingTime_le_of_le (maxTvDist_le_of_forall hε fun ν hν ↦ ?_)
  rw [show ν ᵥ* swapMatrixFinTwo.lazyChain ^ 1 = fun _ : Fin 2 ↦ 1 / 2 by
    ext j; simp only [pow_one, vecMul, dotProduct, lazyChain_swapMatrixFinTwo_entry,
      ← sum_mul, hν.sum_eq_one, one_mul], tvDistVec_self]; exact hε

/-- Lazy flip chain on `Fin 2`: stay with probability $3/4$, flip with probability $1/4$. -/
noncomputable def flipChainFinTwo : Matrix (Fin 2) (Fin 2) ℝ :=
  of fun i j ↦ if i = j then (3 / 4 : ℝ) else (1 / 4 : ℝ)

lemma flipChainFinTwo_def :
    flipChainFinTwo = of (fun i j : Fin 2 ↦ if i = j then 3 / 4 else 1 / 4) := rfl

@[simp, grind =] lemma flipChainFinTwo_apply (i j : Fin 2) :
    flipChainFinTwo i j = if i = j then 3 / 4 else 1 / 4 := rfl

lemma isStochasticMatrix_flipChainFinTwo : IsStochasticMatrix flipChainFinTwo :=
  ⟨fun i j ↦ by simp only [flipChainFinTwo_apply]; split_ifs <;> norm_num, fun i ↦ by
    fin_cases i <;> norm_num [Fin.sum_univ_two, flipChainFinTwo_apply]⟩

lemma isReversibleMeasure_flipChainFinTwo :
    IsReversibleMeasure flipChainFinTwo (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) := fun i j ↦ by
  fin_cases i <;> fin_cases j <;> norm_num [flipChainFinTwo_apply]

/-- `Matrix.flipChainFinTwo` has `secondEigenvalueAbs = 1 / 2`. -/
lemma secondEigenvalueAbs_flipChainFinTwo : flipChainFinTwo.secondEigenvalueAbs = 1 / 2 := by
  have h := secondEigenvalueAbs_symm_fin_two (M := flipChainFinTwo) (a := 3 / 4) (b := 1 / 4)
    (by simp) (by simp) (by simp) (by simp) (by norm_num) (by norm_num)
  norm_num at h; exact h

lemma absSpectralGap_flipChainFinTwo : flipChainFinTwo.absSpectralGap = 1 / 2 := by
  rw [absSpectralGap_def, secondEigenvalueAbs_flipChainFinTwo]; norm_num

lemma relaxationTime_flipChainFinTwo : flipChainFinTwo.relaxationTime = 2 := by
  rw [relaxationTime_def, absSpectralGap_flipChainFinTwo]; norm_num

/-- Negative witness for `IsReversibleMeasure`: directed 3-cycle on `Fin 3` is non-reversible. -/
lemma exists_nonreversible_stochastic_fin_three :
    ∃ P : Matrix (Fin 3) (Fin 3) ℝ, IsStochasticMatrix P ∧
      IsStationaryMeasure P (fun _ : Fin 3 ↦ (1 / 3 : ℝ)) ∧
      ∀ π : Fin 3 → ℝ, (∀ i, 0 < π i) → ¬ IsReversibleMeasure P π := by
  refine ⟨of fun i j : Fin 3 ↦ if j = i + 1 then (1 : ℝ) else 0,
    ⟨fun i j ↦ by simp only [of_apply]; split_ifs <;> norm_num, fun i ↦ by
      fin_cases i <;> norm_num [Fin.sum_univ_three]⟩,
    by ext j; fin_cases j <;> norm_num [vecMul, dotProduct, Fin.sum_univ_three],
    fun π hπ hrev ↦ ?_⟩
  have h01 := hrev 0 1; simp only [of_apply] at h01
  rw [show (0 : Fin 3) + 1 = 1 from rfl, show (1 : Fin 3) + 1 = 2 from rfl] at h01
  norm_num at h01; linarith [hπ 0]

end Matrix

namespace ProbabilityTheory

section Relabel

variable {S T : Type*} [Fintype S] [Fintype T] [DecidableEq S] [DecidableEq T]

/-- Powers commute with relabeling along an equivalence. -/
lemma submatrix_pow_equiv (e : S ≃ T) (P : Matrix T T ℝ) (t : ℕ) :
    (P.submatrix e e) ^ t = (P ^ t).submatrix e e := by
  induction t with
  | zero => simp
  | succ t ih => rw [pow_succ, ih, Matrix.submatrix_mul_equiv, ← pow_succ]

omit [DecidableEq S] [DecidableEq T] in
/-- Total-variation distance does not change under relabeling. -/
lemma tvDistVec_comp_equiv (e : S ≃ T) (μ ν : T → ℝ) :
    tvDistVec (μ ∘ e) (ν ∘ e) = tvDistVec μ ν := by
  rw [tvDistVec_apply, tvDistVec_apply]
  congr 1
  exact Equiv.sum_comp e fun x ↦ |μ x - ν x|

/-- The worst-case total-variation distance does not change under relabeling. -/
lemma maxTvDist_submatrix_equiv (e : S ≃ T) (P : Matrix T T ℝ) (π : T → ℝ) (t : ℕ) :
    (P.submatrix e e).maxTvDist (π ∘ e) t = P.maxTvDist π t := by
  rw [Matrix.maxTvDist_def, Matrix.maxTvDist_def]
  congr 1
  ext r
  simp only [Set.mem_ofPred_eq, submatrix_pow_equiv, Matrix.submatrix_vecMul_equiv,
    tvDistVec_comp_equiv]
  constructor
  · rintro ⟨ν, hν, rfl⟩
    exact ⟨ν ∘ e.symm, hν.comp_equiv e.symm, rfl⟩
  · rintro ⟨ν, hν, rfl⟩
    refine ⟨ν ∘ e, hν.comp_equiv e, ?_⟩
    congr 2
    ext x
    simp

/-- Relabeling the states of a chain along an equivalence does not change its mixing time. -/
theorem mixingTime_submatrix_equiv (e : S ≃ T) (P : Matrix T T ℝ) (π : T → ℝ) (ε : ℝ) :
    (P.submatrix e e).mixingTime (π ∘ e) ε = P.mixingTime π ε := by
  simp only [Matrix.mixingTime_def, maxTvDist_submatrix_equiv]

end Relabel

end ProbabilityTheory
