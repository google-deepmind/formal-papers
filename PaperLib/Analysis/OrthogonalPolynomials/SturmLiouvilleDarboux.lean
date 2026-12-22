module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Orthogonality
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Def
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Measure
import TauCeti.MeasureTheory.Function.L1Space.Integrable
import TauCeti.MeasureTheory.Function.PolynomialMemLp
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Topology.Algebra.Polynomial

/-!
# Orthogonal Polynomial Inner Products, Banded Recurrences, and Sturm–Liouville / Darboux Operators

General real measure-theoretic and algebraic infrastructure for orthogonal and exceptional
orthogonal polynomial families: finite-moment measures, the polynomial `L²` inner product and
orthonormal polynomial systems, the Christoffel–Darboux reproducing kernel and normalized
Christoffel probability measure, polynomial antiderivatives and stabilizer subrings yielding banded
recurrence relations, first- and second-order polynomial/analytic differential operators with
Lagrange–Green symmetry, Darboux partner-weight interior nonvanishing, and weighted interval
measures.

## Main declarations

* `MeasureTheory.HasFiniteMoments`, `MeasureTheory.integrable_eval_of_hasFiniteMoments`,
  `MeasureTheory.memLp_two_eval_of_hasFiniteMoments`,
  `MeasureTheory.integrable_mul_eval_of_hasFiniteMoments`,
  `MeasureTheory.isFiniteMeasure_of_hasFiniteMoments`,
  `MeasureTheory.hasFiniteMoments_chebyshevMeasureT`, `MeasureTheory.not_hasFiniteMoments_volume`.
* `MeasureTheory.polyInner`, `MeasureTheory.polyInner_mul_left_comm`,
  `MeasureTheory.IsOrthonormalPolySystem`, `MeasureTheory.polyInner_sum_eq_coeff`,
  `MeasureTheory.linearIndependent_of_isOrthonormalPolySystem`,
  `MeasureTheory.isOrthonormalPolySystem_normalizedChebyshevT`,
  `MeasureTheory.not_isOrthonormalPolySystem_dirac`.
* `Polynomial.christoffelKernel`, `MeasureTheory.integral_christoffelKernel_mul_eval`,
  `MeasureTheory.christoffelMeasure`, `MeasureTheory.integral_christoffelMeasure`,
  `MeasureTheory.isProbabilityMeasure_christoffelMeasure`,
  `MeasureTheory.christoffelMeasure_compl_eq_zero`.
* `Polynomial.linearIndependent_of_injective_natDegree`, `Polynomial.polyAntideriv`,
  `Polynomial.derivative_polyAntideriv`, `Polynomial.natDegree_polyAntideriv`,
  `Polynomial.polySpan`, `Polynomial.polySpanPrefix`,
  `Polynomial.iSup_polySpanPrefix_eq_polySpan`, `Polynomial.stabilizationSubring`,
  `Polynomial.shiftedPoly`, `MeasureTheory.stabilizerRecCoeff`,
  `MeasureTheory.stabilizerRecCoeff_symm`, `Polynomial.SatisfiesBandRecurrence`,
  `MeasureTheory.bandRecCoeff_eq_stabilizerRecCoeff`,
  `MeasureTheory.satisfiesBandRecurrence_of_mem_polySpanPrefix`,
  `MeasureTheory.satisfiesBandRecurrence_of_mem_stabilizationSubring`.
* `Polynomial.firstOrderDiffOp`, `Polynomial.firstOrderDiffAnalyticOp`,
  `Polynomial.sturmLiouvilleOp`, `Polynomial.sturmLiouvilleAnalyticOp`,
  `Polynomial.darbouxFactorOp`, `Polynomial.darbouxFactorOp_comp`,
  `Polynomial.hasDerivAt_pearson_wronskian`, `Polynomial.deriv_pearson_wronskian`,
  `Polynomial.intervalIntegral_sturmLiouville_lagrange_green`,
  `Polynomial.intervalIntegral_eigenfunction_eq_zero`,
  `Polynomial.eval_ne_zero_of_integrableOn_div_sq`,
  `Polynomial.integrableOn_div_sq_zero_poly`.
* `MeasureTheory.weightedIntervalMeasure`,
  `MeasureTheory.integral_weightedIntervalMeasure_eq_intervalIntegral`,
  `MeasureTheory.isFiniteMeasure_weightedIntervalMeasure`.
-/

public section
noncomputable section

open Filter Finset MeasureTheory Polynomial Set
open scoped ENNReal Topology

/-! ### Section 1: Finite moments, polynomial inner product, and orthonormal systems -/

namespace MeasureTheory

/-- A Borel measure `μ` on `ℝ` has finite moments if every monomial `x ↦ x ^ n` is `μ`-integrable.
-/
def HasFiniteMoments (μ : Measure ℝ) : Prop := ∀ n : ℕ, Integrable (fun x : ℝ ↦ x ^ n) μ

@[simp, grind =] lemma hasFiniteMoments_iff {μ : Measure ℝ} :
    HasFiniteMoments μ ↔ ∀ n : ℕ, Integrable (fun x : ℝ ↦ x ^ n) μ := by rfl

section FiniteMoments
variable {μ : Measure ℝ}

/-- Every real polynomial is integrable against a measure with finite moments. -/
theorem integrable_eval_of_hasFiniteMoments (hμ : HasFiniteMoments μ) (f : ℝ[X]) :
    Integrable (fun x : ℝ ↦ f.eval x) μ :=
  TauCeti.integrable_eval_of_forall_integrable_pow hμ f

/-- Every real polynomial lies in `L²(μ)` when `μ` has finite moments. -/
theorem memLp_two_eval_of_hasFiniteMoments (hμ : HasFiniteMoments μ) (f : ℝ[X]) :
    MemLp (fun x : ℝ ↦ f.eval x) 2 μ :=
  TauCeti.memLp_eval_of_forall_integrable_pow (fun x _ _ ↦ norm_pow x _) (by simp) hμ f

/-- Products of real polynomials are integrable against a measure with finite moments. -/
theorem integrable_mul_eval_of_hasFiniteMoments (hμ : HasFiniteMoments μ) (f g : ℝ[X]) :
    Integrable (fun x : ℝ ↦ f.eval x * g.eval x) μ := by
  simpa only [← eval_mul] using integrable_eval_of_hasFiniteMoments hμ (f * g)

/-- Any measure with finite moments is finite, since `x ↦ x ^ 0 = 1` is integrable. -/
theorem isFiniteMeasure_of_hasFiniteMoments (hμ : HasFiniteMoments μ) : IsFiniteMeasure μ := by
  have h0 : Integrable (fun _ : ℝ ↦ (1 : ℝ)) μ := by simpa only [pow_zero] using hμ 0
  exact (integrable_const_iff.mp h0).resolve_left one_ne_zero

/-- Any finite measure supported almost everywhere on `[-R, R]` has finite moments. -/
theorem hasFiniteMoments_of_ae_abs_le [IsFiniteMeasure μ] {R : ℝ}
    (h : ∀ᵐ x ∂μ, |x| ≤ R) : HasFiniteMoments μ := TauCeti.integrable_pow_of_ae_abs_le h

end FiniteMoments

/-- Positive witness: every Dirac measure on `ℝ` has finite moments. -/
theorem hasFiniteMoments_dirac (a : ℝ) : HasFiniteMoments (Measure.dirac a) := fun _ ↦
  integrable_dirac (by simp)

/-- Positive witness: the Chebyshev `T` orthogonality measure on `[-1, 1]` has finite moments. -/
theorem hasFiniteMoments_chebyshevMeasureT : HasFiniteMoments Polynomial.Chebyshev.measureT :=
  hasFiniteMoments_of_ae_abs_le (R := 1) <|
    TauCeti.ae_mem_Icc_measureT.mono fun _ hx ↦ abs_le.mpr hx

/-- Positive nontrivial witness: there exists a nonzero measure on `ℝ` with finite moments. -/
theorem exists_hasFiniteMoments_ne_zero : ∃ μ : Measure ℝ, μ ≠ 0 ∧ HasFiniteMoments μ :=
  ⟨Measure.dirac 0, Measure.dirac_ne_zero, hasFiniteMoments_dirac 0⟩

/-- Negative witness: Lebesgue measure on `ℝ` does not have finite moments. -/
theorem not_hasFiniteMoments_volume : ¬ HasFiniteMoments (volume : Measure ℝ) := fun hvol ↦ by
  have hlt : (volume : Measure ℝ) Set.univ < ∞ :=
    (isFiniteMeasure_of_hasFiniteMoments hvol).measure_univ_lt_top
  simp at hlt

/-- The `L²(μ)` inner product of two real polynomials, defined as `∫ x, f(x) g(x) dμ`. -/
def polyInner (μ : Measure ℝ) (f g : ℝ[X]) : ℝ := ∫ x, f.eval x * g.eval x ∂μ

lemma polyInner_def (μ : Measure ℝ) (f g : ℝ[X]) :
    polyInner μ f g = ∫ x, f.eval x * g.eval x ∂μ := by rfl

section PolyInner
variable (μ : Measure ℝ)
@[simp, grind =] lemma polyInner_zero_left (g : ℝ[X]) : polyInner μ 0 g = 0 := by
  simp [polyInner_def]

@[simp, grind =] lemma polyInner_zero_right (f : ℝ[X]) : polyInner μ f 0 = 0 := by
  simp [polyInner_def]

lemma polyInner_comm (f g : ℝ[X]) : polyInner μ f g = polyInner μ g f := by
  simp_rw [polyInner_def, mul_comm]

@[simp, grind =] lemma polyInner_neg_left (f g : ℝ[X]) :
    polyInner μ (-f) g = -polyInner μ f g := by simp [polyInner_def, integral_neg]

@[simp, grind =] lemma polyInner_neg_right (f g : ℝ[X]) :
    polyInner μ f (-g) = -polyInner μ f g := by simp [polyInner_def, integral_neg]

@[simp, grind =] lemma polyInner_C_mul_left (c : ℝ) (f g : ℝ[X]) :
    polyInner μ (C c * f) g = c * polyInner μ f g := by
  simp [polyInner_def, mul_assoc, integral_const_mul]

@[simp, grind =] lemma polyInner_C_mul_right (c : ℝ) (f g : ℝ[X]) :
    polyInner μ f (C c * g) = c * polyInner μ f g := by
  rw [polyInner_comm, polyInner_C_mul_left, polyInner_comm]

@[simp, grind =] lemma polyInner_smul_left (c : ℝ) (f g : ℝ[X]) :
    polyInner μ (c • f) g = c * polyInner μ f g := by rw [smul_eq_C_mul, polyInner_C_mul_left]

@[simp, grind =] lemma polyInner_smul_right (c : ℝ) (f g : ℝ[X]) :
    polyInner μ f (c • g) = c * polyInner μ f g := by rw [smul_eq_C_mul, polyInner_C_mul_right]

/-- Multiplication by any real polynomial is symmetric with respect to `polyInner μ`. -/
lemma polyInner_mul_left_comm (Q f g : ℝ[X]) : polyInner μ (Q * f) g = polyInner μ f (Q * g) := by
  simp_rw [polyInner_def, eval_mul]; congr 1; ext x; ring

/-- The polynomial quadratic form `polyInner μ f f` is nonnegative. -/
lemma polyInner_self_nonneg (f : ℝ[X]) : 0 ≤ polyInner μ f f :=
  integral_nonneg fun x ↦ mul_self_nonneg (f.eval x)
end PolyInner

section PolyInnerLinear
variable {μ : Measure ℝ}
lemma polyInner_add_left_of_integrable {f₁ f₂ g : ℝ[X]}
    (h₁ : Integrable (fun x : ℝ ↦ f₁.eval x * g.eval x) μ)
    (h₂ : Integrable (fun x : ℝ ↦ f₂.eval x * g.eval x) μ) :
    polyInner μ (f₁ + f₂) g = polyInner μ f₁ g + polyInner μ f₂ g := by
  simp_rw [polyInner_def, eval_add, add_mul]; exact integral_add h₁ h₂

lemma polyInner_add_left (hμ : HasFiniteMoments μ) (f₁ f₂ g : ℝ[X]) :
    polyInner μ (f₁ + f₂) g = polyInner μ f₁ g + polyInner μ f₂ g :=
  polyInner_add_left_of_integrable (integrable_mul_eval_of_hasFiniteMoments hμ f₁ g)
    (integrable_mul_eval_of_hasFiniteMoments hμ f₂ g)

lemma polyInner_add_right (hμ : HasFiniteMoments μ) (f g₁ g₂ : ℝ[X]) :
    polyInner μ f (g₁ + g₂) = polyInner μ f g₁ + polyInner μ f g₂ := by
  rw [polyInner_comm, polyInner_add_left hμ, polyInner_comm μ g₁ f, polyInner_comm μ g₂ f]

lemma polyInner_sub_left (hμ : HasFiniteMoments μ) (f₁ f₂ g : ℝ[X]) :
    polyInner μ (f₁ - f₂) g = polyInner μ f₁ g - polyInner μ f₂ g := by
  rw [sub_eq_add_neg, polyInner_add_left hμ, polyInner_neg_left, sub_eq_add_neg]

lemma polyInner_sub_right (hμ : HasFiniteMoments μ) (f g₁ g₂ : ℝ[X]) :
    polyInner μ f (g₁ - g₂) = polyInner μ f g₁ - polyInner μ f g₂ := by
  rw [polyInner_comm, polyInner_sub_left hμ, polyInner_comm μ g₁ f, polyInner_comm μ g₂ f]

lemma polyInner_sum_left_of_integrable {ι : Type*} {s : Finset ι} {f : ι → ℝ[X]} {g : ℝ[X]}
    (hf : ∀ i ∈ s, Integrable (fun x : ℝ ↦ (f i).eval x * g.eval x) μ) :
    polyInner μ (∑ i ∈ s, f i) g = ∑ i ∈ s, polyInner μ (f i) g := by
  simp_rw [polyInner_def, eval_finsetSum, sum_mul]; exact integral_finsetSum s hf

lemma polyInner_sum_left {ι : Type*} (hμ : HasFiniteMoments μ) (s : Finset ι) (f : ι → ℝ[X])
    (g : ℝ[X]) : polyInner μ (∑ i ∈ s, f i) g = ∑ i ∈ s, polyInner μ (f i) g :=
  polyInner_sum_left_of_integrable fun i _ ↦ integrable_mul_eval_of_hasFiniteMoments hμ (f i) g

lemma polyInner_sum_right {ι : Type*} (hμ : HasFiniteMoments μ) (s : Finset ι) (f : ℝ[X])
    (g : ι → ℝ[X]) : polyInner μ f (∑ i ∈ s, g i) = ∑ i ∈ s, polyInner μ f (g i) := by
  rw [polyInner_comm, polyInner_sum_left hμ]
  exact Finset.sum_congr rfl fun i _ ↦ polyInner_comm μ (g i) f
end PolyInnerLinear

/-- A sequence `P : ℕ → ℝ[X]` is an orthonormal polynomial system with respect to `μ` if every
`P n` lies in `L²(μ)` and their pairwise `polyInner μ` inner products satisfy the Kronecker delta
relation `⟨P m, P n⟩_μ = δ_{m, n}`. -/
def IsOrthonormalPolySystem (μ : Measure ℝ) (P : ℕ → ℝ[X]) : Prop :=
  (∀ n, MemLp (fun x : ℝ ↦ (P n).eval x) 2 μ) ∧
    ∀ m n, polyInner μ (P m) (P n) = if m = n then 1 else 0

@[simp, grind =] lemma isOrthonormalPolySystem_iff {μ : Measure ℝ} {P : ℕ → ℝ[X]} :
    IsOrthonormalPolySystem μ P ↔ (∀ n, MemLp (fun x : ℝ ↦ (P n).eval x) 2 μ) ∧
      ∀ m n, polyInner μ (P m) (P n) = if m = n then 1 else 0 := by rfl

section Orthonormal
variable {μ : Measure ℝ} {P : ℕ → ℝ[X]}
lemma IsOrthonormalPolySystem.memLp (hP : IsOrthonormalPolySystem μ P) (n : ℕ) :
    MemLp (fun x : ℝ ↦ (P n).eval x) 2 μ := hP.1 n

lemma IsOrthonormalPolySystem.polyInner_eq (hP : IsOrthonormalPolySystem μ P) (m n : ℕ) :
    polyInner μ (P m) (P n) = if m = n then 1 else 0 := hP.2 m n

lemma IsOrthonormalPolySystem.polyInner_self (hP : IsOrthonormalPolySystem μ P) (n : ℕ) :
    polyInner μ (P n) (P n) = 1 := by simpa using hP.2 n n

lemma IsOrthonormalPolySystem.polyInner_ne (hP : IsOrthonormalPolySystem μ P) {m n : ℕ}
    (hmn : m ≠ n) : polyInner μ (P m) (P n) = 0 := by simpa [hmn] using hP.2 m n

lemma IsOrthonormalPolySystem.integrable_mul (hP : IsOrthonormalPolySystem μ P) (m n : ℕ) :
    Integrable (fun x : ℝ ↦ (P m).eval x * (P n).eval x) μ :=
  (hP.memLp m).integrable_mul (hP.memLp n)

lemma IsOrthonormalPolySystem.integrable_sq (hP : IsOrthonormalPolySystem μ P) (n : ℕ) :
    Integrable (fun x : ℝ ↦ (P n).eval x ^ 2) μ := by simpa only [sq] using hP.integrable_mul n n

lemma IsOrthonormalPolySystem.ne_zero (hP : IsOrthonormalPolySystem μ P) (n : ℕ) : P n ≠ 0 := by
  intro h0; have h1 := hP.polyInner_self n; rw [h0, polyInner_zero_left] at h1; norm_num at h1

/-- Inner product of a finite linear combination of orthonormal polynomials against `P k`
extracts the `k`-th coefficient. -/
theorem polyInner_sum_eq_coeff (hP : IsOrthonormalPolySystem μ P) (s : Finset ℕ) (c : ℕ → ℝ)
    (k : ℕ) : polyInner μ (∑ i ∈ s, C (c i) * P i) (P k) = if k ∈ s then c k else 0 := by
  rw [polyInner_sum_left_of_integrable]
  · simp_rw [polyInner_C_mul_left, hP.polyInner_eq]
    by_cases hk : k ∈ s
    · simp only [hk, ↓reduceIte]
      rw [Finset.sum_eq_single k (fun i _ hik ↦ by simp [hik]) (fun hkn ↦ (hkn hk).elim)]; simp
    · simp only [hk, ↓reduceIte]
      exact Finset.sum_eq_zero fun i hi ↦ by simp [show i ≠ k from fun h ↦ hk (h ▸ hi)]
  · intro i _
    have hmul : (fun x : ℝ ↦ (C (c i) * P i).eval x * (P k).eval x) =
        fun x : ℝ ↦ c i * ((P i).eval x * (P k).eval x) := by ext x; simp [mul_assoc]
    rw [hmul]; exact (hP.integrable_mul i k).const_mul (c i)

/-- If a finite linear combination of orthonormal polynomials vanishes, every coefficient is zero.
-/
theorem eq_zero_of_isOrthonormalPolySystem_sum (hP : IsOrthonormalPolySystem μ P) {s : Finset ℕ}
    {c : ℕ → ℝ} (hsum : ∑ i ∈ s, C (c i) * P i = 0) {k : ℕ} (hk : k ∈ s) : c k = 0 := by
  have h := polyInner_sum_eq_coeff hP s c k
  rw [hsum, polyInner_zero_left] at h; simpa [hk] using h.symm

/-- Every orthonormal polynomial system is linearly independent over `ℝ`. -/
theorem linearIndependent_of_isOrthonormalPolySystem (hP : IsOrthonormalPolySystem μ P) :
    LinearIndependent ℝ P := by
  rw [linearIndependent_iff']
  exact fun s c hsum k hk ↦
    eq_zero_of_isOrthonormalPolySystem_sum hP (by simpa only [smul_eq_C_mul] using hsum) hk
end Orthonormal

/-- Positive witness: normalized Chebyshev `T` polynomials form an orthonormal polynomial system
for `Polynomial.Chebyshev.measureT`. -/
theorem isOrthonormalPolySystem_normalizedChebyshevT :
    IsOrthonormalPolySystem Polynomial.Chebyshev.measureT
      (fun n : ℕ ↦ C (Real.sqrt (if n = 0 then Real.pi else Real.pi / 2))⁻¹ *
        Polynomial.Chebyshev.T ℝ n) := by
  have heval : ∀ (n : ℕ) (x : ℝ),
      (C (Real.sqrt (if n = 0 then Real.pi else Real.pi / 2))⁻¹ *
        Polynomial.Chebyshev.T ℝ n).eval x = TauCeti.normalizedChebyshevT n x := fun n x ↦ by
    rw [TauCeti.normalizedChebyshevT_def, eval_mul, eval_C]
    have hnorm : (if n = 0 then Real.pi else Real.pi / 2) = TauCeti.chebyshevTNormSq n := by
      by_cases hn : n = 0 <;> simp [hn]
    rw [hnorm, div_eq_inv_mul]
  refine ⟨fun n ↦ ?_, fun m n ↦ ?_⟩
  · have hfn : (fun x : ℝ ↦ (C (Real.sqrt (if n = 0 then Real.pi else Real.pi / 2))⁻¹ *
        Polynomial.Chebyshev.T ℝ n).eval x) = TauCeti.normalizedChebyshevT n := funext (heval n)
    rw [hfn]; exact TauCeti.memLp_normalizedChebyshevT_measureT n
  · rw [polyInner_def]; simp_rw [heval]
    exact TauCeti.integral_normalizedChebyshevT_mul_normalizedChebyshevT_measureT_eq_ite m n

/-- Positive nontrivial witness: there exists a nonzero measure admitting an orthonormal polynomial
system. -/
theorem exists_isOrthonormalPolySystem :
    ∃ (μ : Measure ℝ) (P : ℕ → ℝ[X]), μ ≠ 0 ∧ IsOrthonormalPolySystem μ P :=
  ⟨Polynomial.Chebyshev.measureT, _, TauCeti.chebyshevMeasureT_ne_zero,
    isOrthonormalPolySystem_normalizedChebyshevT⟩

/-- Negative witness: no polynomial sequence is orthonormal with respect to a Dirac point mass. -/
theorem not_isOrthonormalPolySystem_dirac (a : ℝ) (P : ℕ → ℝ[X]) :
    ¬ IsOrthonormalPolySystem (Measure.dirac a) P := fun hP ↦ by
  have h00 : (P 0).eval a * (P 0).eval a = 1 := by simpa [polyInner_def] using hP.polyInner_self 0
  have h11 : (P 1).eval a * (P 1).eval a = 1 := by simpa [polyInner_def] using hP.polyInner_self 1
  have h01 : (P 0).eval a * (P 1).eval a = 0 := by
    simpa [polyInner_def] using hP.polyInner_ne (show (0 : ℕ) ≠ 1 by decide)
  rcases mul_eq_zero.mp h01 with h0 | h1
  · rw [h0, zero_mul] at h00; norm_num at h00
  · rw [h1, zero_mul] at h11; norm_num at h11

end MeasureTheory

/-! ### Section 2: Christoffel–Darboux kernel and normalized Christoffel measure -/

namespace Polynomial

/-- The degree-`N` Christoffel–Darboux reproducing kernel
`K_N(x, y) = ∑_{k=0}^{N-1} P_k(x) P_k(y)`. -/
def christoffelKernel (P : ℕ → ℝ[X]) (N : ℕ) (x y : ℝ) : ℝ :=
  ∑ k ∈ Finset.range N, (P k).eval x * (P k).eval y

lemma christoffelKernel_def (P : ℕ → ℝ[X]) (N : ℕ) (x y : ℝ) :
    christoffelKernel P N x y = ∑ k ∈ Finset.range N, (P k).eval x * (P k).eval y := by rfl

section Kernel
variable (P : ℕ → ℝ[X])
@[simp, grind =] lemma christoffelKernel_zero (x y : ℝ) : christoffelKernel P 0 x y = 0 := by
  simp [christoffelKernel_def]

lemma christoffelKernel_succ (N : ℕ) (x y : ℝ) :
    christoffelKernel P (N + 1) x y = christoffelKernel P N x y + (P N).eval x * (P N).eval y := by
  simp [christoffelKernel_def, Finset.sum_range_succ]

lemma christoffelKernel_comm (N : ℕ) (x y : ℝ) :
    christoffelKernel P N x y = christoffelKernel P N y x := by
  simp only [christoffelKernel_def]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

lemma christoffelKernel_diag_eq_sum_sq (N : ℕ) (x : ℝ) :
    christoffelKernel P N x x = ∑ k ∈ Finset.range N, (P k).eval x ^ 2 := by
  simp only [christoffelKernel_def, sq]

lemma christoffelKernel_diag_nonneg (N : ℕ) (x : ℝ) : 0 ≤ christoffelKernel P N x x := by
  rw [christoffelKernel_diag_eq_sum_sq]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

lemma continuous_christoffelKernel (N : ℕ) :
    Continuous (fun p : ℝ × ℝ ↦ christoffelKernel P N p.1 p.2) := by
  simp only [christoffelKernel_def]
  exact continuous_finsetSum _ fun k _ ↦
    ((Polynomial.continuous (P k)).comp continuous_fst).mul
      ((Polynomial.continuous (P k)).comp continuous_snd)

lemma continuous_christoffelKernel_right (N : ℕ) (x : ℝ) :
    Continuous (fun y : ℝ ↦ christoffelKernel P N x y) :=
  (continuous_christoffelKernel P N).comp (continuous_const.prodMk continuous_id)

lemma continuous_christoffelKernel_diag (N : ℕ) :
    Continuous (fun x : ℝ ↦ christoffelKernel P N x x) :=
  (continuous_christoffelKernel P N).comp (continuous_id.prodMk continuous_id)

lemma measurable_christoffelKernel_diag (N : ℕ) :
    Measurable (fun x : ℝ ↦ christoffelKernel P N x x) :=
  (continuous_christoffelKernel_diag P N).measurable
end Kernel

end Polynomial

namespace MeasureTheory

/-- Reproducing property of the Christoffel–Darboux kernel against an orthonormal polynomial
system: `∫ K_N(x, t) P_k(t) dμ(t)` equals `P_k(x)` for `k < N` and `0` for `N ≤ k`. -/
theorem integral_christoffelKernel_mul_eval {μ : Measure ℝ} {P : ℕ → ℝ[X]}
    (hP : IsOrthonormalPolySystem μ P) (N : ℕ) (x : ℝ) (k : ℕ) :
    ∫ t, Polynomial.christoffelKernel P N x t * (P k).eval t ∂μ =
      if k < N then (P k).eval x else 0 := by
  simp_rw [Polynomial.christoffelKernel_def, Finset.sum_mul, mul_assoc]
  rw [integral_finsetSum _ fun j _ ↦ (hP.integrable_mul j k).const_mul ((P j).eval x)]
  simp_rw [integral_const_mul]
  have hterm : ∀ j ∈ Finset.range N,
      (P j).eval x * ∫ t, (P j).eval t * (P k).eval t ∂μ =
        if j = k then (P k).eval x else 0 := fun j _ ↦ by
    have hjk := hP.polyInner_eq j k
    rw [polyInner_def] at hjk; rw [hjk]
    split_ifs with h
    · subst h; ring
    · ring
  rw [Finset.sum_congr rfl hterm]
  by_cases hk : k < N
  · simp only [hk, ↓reduceIte]
    rw [Finset.sum_eq_single k (fun j _ hjk ↦ by simp [hjk])
      (fun hkn ↦ (hkn (Finset.mem_range.mpr hk)).elim)]; simp
  · simp only [hk, ↓reduceIte]
    exact Finset.sum_eq_zero fun j hj ↦ by
      simp [ne_of_lt (lt_of_lt_of_le (Finset.mem_range.mp hj) (Nat.le_of_not_lt hk))]

lemma integral_christoffelKernel_mul_eval_of_lt {μ : Measure ℝ} {P : ℕ → ℝ[X]}
    (hP : IsOrthonormalPolySystem μ P) {N k : ℕ} (hk : k < N) (x : ℝ) :
    ∫ t, Polynomial.christoffelKernel P N x t * (P k).eval t ∂μ = (P k).eval x := by
  simpa [hk] using integral_christoffelKernel_mul_eval hP N x k

lemma integral_christoffelKernel_mul_eval_of_le {μ : Measure ℝ} {P : ℕ → ℝ[X]}
    (hP : IsOrthonormalPolySystem μ P) {N k : ℕ} (hk : N ≤ k) (x : ℝ) :
    ∫ t, Polynomial.christoffelKernel P N x t * (P k).eval t ∂μ = 0 := by
  simpa [Nat.not_lt.mpr hk] using integral_christoffelKernel_mul_eval hP N x k

/-- The normalized degree-`N` Christoffel measure
`dν_N(x) = N⁻¹ (∑_{k=0}^{N-1} P_k(x)²) dμ(x)`. -/
def christoffelMeasure (μ : Measure ℝ) (P : ℕ → ℝ[X]) (N : ℕ) : Measure ℝ :=
  (ENNReal.ofReal (N : ℝ)⁻¹) •
    μ.withDensity (fun x ↦ ENNReal.ofReal (Polynomial.christoffelKernel P N x x))

lemma christoffelMeasure_def (μ : Measure ℝ) (P : ℕ → ℝ[X]) (N : ℕ) :
    christoffelMeasure μ P N = (ENNReal.ofReal (N : ℝ)⁻¹) •
      μ.withDensity (fun x ↦ ENNReal.ofReal (Polynomial.christoffelKernel P N x x)) := by rfl

@[simp, grind =] lemma christoffelMeasure_zero (μ : Measure ℝ) (P : ℕ → ℝ[X]) :
    christoffelMeasure μ P 0 = 0 := by simp [christoffelMeasure_def]

/-- Integration against `christoffelMeasure` reduces unconditionally to a weighted `μ`-integral
with density `N⁻¹ * K_N(x, x)`. -/
theorem integral_christoffelMeasure_eq (μ : Measure ℝ) (P : ℕ → ℝ[X]) (N : ℕ) (f : ℝ → ℝ) :
    ∫ x, f x ∂(christoffelMeasure μ P N) =
      (N : ℝ)⁻¹ * ∫ x, Polynomial.christoffelKernel P N x x * f x ∂μ := by
  rw [christoffelMeasure_def, integral_smul_measure,
    integral_withDensity_eq_integral_toReal_smul
      (Polynomial.measurable_christoffelKernel_diag P N).ennreal_ofReal
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top),
    smul_eq_mul, ENNReal.toReal_ofReal (by positivity)]
  congr 1; refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [smul_eq_mul, ENNReal.toReal_ofReal (Polynomial.christoffelKernel_diag_nonneg P N x)]

/-- Sum-expanded expectation formula for the Christoffel measure: when `f * P_k²` is `μ`-integrable
for all `k < N`, the integral splits into the average of `∫ f(x) P_k(x)² dμ(x)`. -/
theorem integral_christoffelMeasure {μ : Measure ℝ} {P : ℕ → ℝ[X]} {N : ℕ} {f : ℝ → ℝ}
    (hf : ∀ k ∈ Finset.range N, Integrable (fun x : ℝ ↦ f x * (P k).eval x ^ 2) μ) :
    ∫ x, f x ∂(christoffelMeasure μ P N) =
      (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, ∫ x, f x * (P k).eval x ^ 2 ∂μ := by
  rw [integral_christoffelMeasure_eq]; congr 1
  have hrew : (fun x : ℝ ↦ Polynomial.christoffelKernel P N x x * f x) =
      fun x : ℝ ↦ ∑ k ∈ Finset.range N, f x * (P k).eval x ^ 2 := funext fun x ↦ by
    rw [Polynomial.christoffelKernel_diag_eq_sum_sq, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  rw [hrew, integral_finsetSum (Finset.range N) hf]

/-- Bounded `μ`-a.e.-measurable functions satisfy the sum-expanded Christoffel expectation formula
for any orthonormal polynomial system. -/
theorem integral_christoffelMeasure_of_ae_bound {μ : Measure ℝ} {P : ℕ → ℝ[X]}
    (hP : IsOrthonormalPolySystem μ P) (N : ℕ) {f : ℝ → ℝ}
    (hf_meas : AEStronglyMeasurable f μ) {C : ℝ} (hf_bound : ∀ᵐ x ∂μ, ‖f x‖ ≤ C) :
    ∫ x, f x ∂(christoffelMeasure μ P N) =
      (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, ∫ x, f x * (P k).eval x ^ 2 ∂μ :=
  integral_christoffelMeasure fun k _ ↦ (hP.integrable_sq k).bdd_mul hf_meas hf_bound

/-- For an orthonormal polynomial system and `1 ≤ N`, `christoffelMeasure μ P N` is a probability
measure on `ℝ`. -/
theorem isProbabilityMeasure_christoffelMeasure {μ : Measure ℝ} {P : ℕ → ℝ[X]}
    (hP : IsOrthonormalPolySystem μ P) {N : ℕ} (hN : 1 ≤ N) :
    IsProbabilityMeasure (christoffelMeasure μ P N) := by
  refine ⟨?_⟩
  rw [christoffelMeasure_def, smul_apply, smul_eq_mul,
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have heq : (fun x : ℝ ↦ Polynomial.christoffelKernel P N x x) =
      fun x : ℝ ↦ ∑ k ∈ Finset.range N, (P k).eval x ^ 2 :=
    funext fun x ↦ Polynomial.christoffelKernel_diag_eq_sum_sq P N x
  have hint : Integrable (fun x : ℝ ↦ Polynomial.christoffelKernel P N x x) μ := by
    rw [heq]; exact integrable_finsetSum _ fun k _ ↦ hP.integrable_sq k
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (Eventually.of_forall fun x ↦ Polynomial.christoffelKernel_diag_nonneg P N x)]
  have hmass : ∫ x, Polynomial.christoffelKernel P N x x ∂μ = (N : ℝ) := by
    rw [heq, integral_finsetSum _ fun k _ ↦ hP.integrable_sq k]
    have hterm : ∀ k ∈ Finset.range N, ∫ x, (P k).eval x ^ 2 ∂μ = 1 := fun k _ ↦ by
      simpa only [polyInner_def, sq] using hP.polyInner_self k
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  rw [hmass, ← ENNReal.ofReal_mul (by positivity),
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega)), ENNReal.ofReal_one]

/-- Support preservation: if `μ` assigns zero measure to `sᶜ`, so does `christoffelMeasure μ P N`.
-/
theorem christoffelMeasure_compl_eq_zero {μ : Measure ℝ} {P : ℕ → ℝ[X]} {N : ℕ}
    {s : Set ℝ} (hs : μ sᶜ = 0) : christoffelMeasure μ P N sᶜ = 0 := by
  rw [christoffelMeasure_def, smul_apply, smul_eq_mul,
    withDensity_absolutelyContinuous _ _ hs, mul_zero]

end MeasureTheory

/-! ### Section 3: Antiderivative, degree independence, stabilizer subring, and recurrences -/

namespace Polynomial

/-- Any family of nonzero polynomials with pairwise distinct `natDegree` is linearly independent
over a ring without zero divisors. -/
theorem linearIndependent_of_injective_natDegree {R : Type*} [Ring R] [NoZeroDivisors R]
    {ι : Type*} {P : ι → R[X]} (hP_ne : ∀ i, P i ≠ 0)
    (hinj : Function.Injective fun i ↦ (P i).natDegree) : LinearIndependent R P := by
  classical
  rw [linearIndependent_iff']
  intro s c hsum; by_contra hne; push Not at hne
  let t : Finset ι := s.filter fun i ↦ c i ≠ 0
  have ht : t.Nonempty :=
    let ⟨i, hi, hci⟩ := hne; ⟨i, Finset.mem_filter.mpr ⟨hi, hci⟩⟩
  obtain ⟨i₀, hi₀t, hmax⟩ := Finset.exists_max_image t (fun i ↦ (P i).natDegree) ht
  have hcoeff_sum : (∑ i ∈ s, c i • P i).coeff (P i₀).natDegree = 0 := by rw [hsum, coeff_zero]
  rw [finsetSum_coeff] at hcoeff_sum
  have hterm : ∑ i ∈ s, (c i • P i).coeff (P i₀).natDegree = c i₀ * (P i₀).leadingCoeff := by
    rw [Finset.sum_eq_single i₀]
    · rw [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, leadingCoeff]
    · intro i his hii₀
      by_cases hci : c i = 0
      · simp [hci]
      · have hlt : (P i).natDegree < (P i₀).natDegree :=
          lt_of_le_of_ne (hmax i (Finset.mem_filter.mpr ⟨his, hci⟩)) (fun h ↦ hii₀ (hinj h))
        rw [AddMonoidAlgebra.coeff_smul_apply, coeff_eq_zero_of_natDegree_lt hlt, smul_zero]
    · intro hnot; exact (hnot (Finset.mem_filter.mp hi₀t).1).elim
  rw [hterm] at hcoeff_sum
  exact mul_ne_zero (Finset.mem_filter.mp hi₀t).2 (leadingCoeff_ne_zero.mpr (hP_ne i₀)) hcoeff_sum

section PolyAntideriv
variable {K : Type*} [Field K]

/-- Formal polynomial antiderivative with constant term `0`:
`polyAntideriv f = ∑_{k=0}^{\deg f} (f.coeff k / (k + 1)) X^{k + 1}`. -/
def polyAntideriv (f : K[X]) : K[X] :=
  ∑ k ∈ Finset.range (f.natDegree + 1), monomial (k + 1) (f.coeff k / (k + 1 : K))

lemma polyAntideriv_def (f : K[X]) : polyAntideriv f =
    ∑ k ∈ Finset.range (f.natDegree + 1), monomial (k + 1) (f.coeff k / (k + 1 : K)) := by rfl

@[simp, grind =] lemma coeff_polyAntideriv_zero (f : K[X]) : (polyAntideriv f).coeff 0 = 0 := by
  rw [polyAntideriv_def, finsetSum_coeff]
  exact Finset.sum_eq_zero fun _ _ ↦ by simp [coeff_monomial]

@[simp, grind =] lemma coeff_polyAntideriv_succ (f : K[X]) (k : ℕ) :
    (polyAntideriv f).coeff (k + 1) = f.coeff k / (k + 1 : K) := by
  rw [polyAntideriv_def, finsetSum_coeff]
  by_cases hk : k ∈ Finset.range (f.natDegree + 1)
  · rw [Finset.sum_eq_single k (fun j _ hjk ↦ by simp [coeff_monomial, hjk])
      (fun hkn ↦ (hkn hk).elim)]; simp
  · rw [Finset.mem_range] at hk
    rw [coeff_eq_zero_of_natDegree_lt (by omega), zero_div]
    exact Finset.sum_eq_zero fun j hj ↦ by
      rw [Finset.mem_range] at hj; simp [coeff_monomial, show j ≠ k by omega]

@[simp, grind =] lemma polyAntideriv_zero : polyAntideriv (0 : K[X]) = 0 := by
  ext n; cases n <;> simp

@[simp, grind =] lemma eval_zero_polyAntideriv (f : K[X]) : (polyAntideriv f).eval 0 = 0 := by
  rw [← coeff_zero_eq_eval_zero, coeff_polyAntideriv_zero]

@[simp, grind =] lemma derivative_polyAntideriv [CharZero K] (f : K[X]) :
    (polyAntideriv f).derivative = f := by
  ext k; rw [coeff_derivative, coeff_polyAntideriv_succ]
  exact div_mul_cancel₀ (f.coeff k) (by exact_mod_cast Nat.succ_ne_zero k)

lemma natDegree_polyAntideriv [CharZero K] {f : K[X]} (hf : f ≠ 0) :
    (polyAntideriv f).natDegree = f.natDegree + 1 := by
  apply le_antisymm
  · refine natDegree_le_iff_coeff_eq_zero.mpr fun n hn ↦ ?_
    cases n with
    | zero => omega
    | succ k => rw [coeff_polyAntideriv_succ, coeff_eq_zero_of_natDegree_lt (by omega), zero_div]
  · refine le_natDegree_of_ne_zero ?_; rw [coeff_polyAntideriv_succ]
    exact div_ne_zero (leadingCoeff_ne_zero.mpr hf) (by exact_mod_cast Nat.succ_ne_zero f.natDegree)

@[simp, grind =] lemma polyAntideriv_add (f g : K[X]) :
    polyAntideriv (f + g) = polyAntideriv f + polyAntideriv g := by
  ext n; cases n <;> simp [add_div]

@[simp, grind =] lemma polyAntideriv_neg (f : K[X]) :
    polyAntideriv (-f) = -polyAntideriv f := by ext n; cases n <;> simp [neg_div]

@[simp, grind =] lemma polyAntideriv_sub (f g : K[X]) :
    polyAntideriv (f - g) = polyAntideriv f - polyAntideriv g := by
  rw [sub_eq_add_neg, polyAntideriv_add, polyAntideriv_neg, sub_eq_add_neg]

@[simp, grind =] lemma polyAntideriv_smul (c : K) (f : K[X]) :
    polyAntideriv (c • f) = c • polyAntideriv f := by ext n; cases n <;> simp [mul_div_assoc]

lemma polyAntideriv_eq_sum_Icc (f : K[X]) : polyAntideriv f =
    ∑ k ∈ Finset.Icc 1 (f.natDegree + 1), monomial k (f.coeff (k - 1) / (k : K)) := by
  rw [polyAntideriv_def]
  refine Finset.sum_bij (fun k _ ↦ k + 1) ?_ (fun _ _ _ _ h ↦ by omega) ?_ (fun _ _ ↦ by simp)
  · intro k hk; rw [Finset.mem_range] at hk; exact Finset.mem_Icc.mpr ⟨Nat.succ_pos k, hk⟩
  · intro k hk; rw [Finset.mem_Icc] at hk
    exact ⟨k - 1, Finset.mem_range.mpr (by omega), by omega⟩
end PolyAntideriv

section SpanStabilizer
variable {R : Type*} [CommSemiring R]

/-- The linear span of a polynomial sequence `P : ℕ → R[X]`. -/
def polySpan (P : ℕ → R[X]) : Submodule R R[X] := Submodule.span R (Set.range P)

lemma polySpan_def (P : ℕ → R[X]) : polySpan P = Submodule.span R (Set.range P) := by rfl

/-- The linear span of the first `N` polynomials `P 0, ..., P (N - 1)`. -/
def polySpanPrefix (P : ℕ → R[X]) (N : ℕ) : Submodule R R[X] :=
  Submodule.span R (P '' Set.Iio N)

lemma polySpanPrefix_def (P : ℕ → R[X]) (N : ℕ) :
    polySpanPrefix P N = Submodule.span R (P '' Set.Iio N) := by rfl

lemma mem_polySpan_of_index (P : ℕ → R[X]) (n : ℕ) : P n ∈ polySpan P :=
  Submodule.subset_span ⟨n, rfl⟩

lemma mem_polySpanPrefix_of_lt (P : ℕ → R[X]) {n N : ℕ} (hn : n < N) :
    P n ∈ polySpanPrefix P N := Submodule.subset_span ⟨n, hn, rfl⟩

lemma polySpanPrefix_mono (P : ℕ → R[X]) {M N : ℕ} (hMN : M ≤ N) :
    polySpanPrefix P M ≤ polySpanPrefix P N :=
  Submodule.span_mono (Set.image_mono (Set.Iio_subset_Iio hMN))

lemma polySpanPrefix_le_polySpan (P : ℕ → R[X]) (N : ℕ) : polySpanPrefix P N ≤ polySpan P :=
  Submodule.span_mono (Set.image_subset_range P (Set.Iio N))

/-- The increasing union of prefix spans `polySpanPrefix P N` equals the full span `polySpan P`. -/
theorem iSup_polySpanPrefix_eq_polySpan (P : ℕ → R[X]) :
    ⨆ N : ℕ, polySpanPrefix P N = polySpan P := by
  apply le_antisymm (iSup_le fun N ↦ polySpanPrefix_le_polySpan P N)
  rw [polySpan_def, Submodule.span_le]; rintro _ ⟨n, rfl⟩
  exact Submodule.mem_iSup_of_mem (n + 1) (mem_polySpanPrefix_of_lt P (Nat.lt_succ_self n))

private lemma mul_mem_polySpan_of_forall {P : ℕ → R[X]} {s : R[X]}
    (hs : ∀ n : ℕ, s * P n ∈ polySpan P) {q : R[X]} (hq : q ∈ polySpan P) :
    s * q ∈ polySpan P := by
  refine Submodule.span_induction (fun _ h ↦ ?_) (by rw [mul_zero]; exact Submodule.zero_mem _)
    (fun _ _ _ _ hx hy ↦ by rw [mul_add]; exact Submodule.add_mem _ hx hy)
    (fun a _ _ hx ↦ by rw [mul_smul_comm]; exact Submodule.smul_mem _ a hx) hq
  rcases h with ⟨n, rfl⟩; exact hs n

/-- The stabilizer subalgebra `{s ∈ R[X] | ∀ n, s * P n ∈ polySpan P}` of a polynomial sequence
`P : ℕ → R[X]`. -/
def stabilizationSubring (P : ℕ → R[X]) : Subalgebra R R[X] where
  carrier := {s : R[X] | ∀ n : ℕ, s * P n ∈ polySpan P}
  mul_mem' hs ht n := by rw [mul_assoc]; exact mul_mem_polySpan_of_forall hs (ht n)
  one_mem' n := by rw [one_mul]; exact mem_polySpan_of_index P n
  add_mem' hs ht n := by rw [add_mul]; exact Submodule.add_mem _ (hs n) (ht n)
  zero_mem' n := by rw [zero_mul]; exact Submodule.zero_mem _
  algebraMap_mem' r n := by
    change C r * P n ∈ polySpan P; rw [← smul_eq_C_mul]
    exact Submodule.smul_mem _ r (mem_polySpan_of_index P n)

@[simp, grind =] lemma mem_stabilizationSubring_iff {P : ℕ → R[X]} {s : R[X]} :
    s ∈ stabilizationSubring P ↔ ∀ n : ℕ, s * P n ∈ polySpan P := by rfl

lemma mul_mem_polySpan_of_mem_stabilizationSubring {P : ℕ → R[X]} {s q : R[X]}
    (hs : s ∈ stabilizationSubring P) (hq : q ∈ polySpan P) : s * q ∈ polySpan P :=
  mul_mem_polySpan_of_forall (mem_stabilizationSubring_iff.mp hs) hq
end SpanStabilizer

/-- If `P` consists of nonzero polynomials with strictly increasing `natDegree`, then every element
of `polySpan P` of degree at most `(P M).natDegree` belongs to `polySpanPrefix P (M + 1)`. -/
theorem mem_polySpanPrefix_of_mem_polySpan_of_natDegree_le {R : Type*} [CommRing R]
    [NoZeroDivisors R] {P : ℕ → R[X]} (hP_ne : ∀ n, P n ≠ 0)
    (hmono : StrictMono fun n ↦ (P n).natDegree) {f : R[X]} (hf : f ∈ polySpan P) {M : ℕ}
    (hdeg : f = 0 ∨ f.natDegree ≤ (P M).natDegree) : f ∈ polySpanPrefix P (M + 1) := by
  classical
  rcases hdeg with rfl | hdeg
  · exact Submodule.zero_mem _
  · rw [polySpan_def, Finsupp.mem_span_range_iff_exists_finsupp] at hf; rcases hf with ⟨c, hfc⟩
    have hc_supp : ∀ i ∈ c.support, i ≤ M := by
      by_contra hbad; push Not at hbad
      have hne : c.support.Nonempty := let ⟨i, hi, _⟩ := hbad; ⟨i, hi⟩
      let k₀ : ℕ := c.support.max' hne
      have hk₀_mem : k₀ ∈ c.support := Finset.max'_mem c.support hne
      have hM_lt : M < k₀ :=
        let ⟨i, hi, hMi⟩ := hbad; lt_of_lt_of_le hMi (Finset.le_max' c.support i hi)
      have hcoeff : f.coeff (P k₀).natDegree = c k₀ * (P k₀).leadingCoeff := by
        rw [← hfc, Finsupp.sum, finsetSum_coeff, Finset.sum_eq_single k₀]
        · rw [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, leadingCoeff]
        · intro i hi hik
          have hlt : i < k₀ := lt_of_le_of_ne (Finset.le_max' c.support i hi) hik
          rw [AddMonoidAlgebra.coeff_smul_apply, coeff_eq_zero_of_natDegree_lt (hmono hlt),
            smul_zero]
        · intro hnot; exact (hnot hk₀_mem).elim
      have hle : (P k₀).natDegree ≤ f.natDegree := le_natDegree_of_ne_zero <| by
        rw [hcoeff]
        exact mul_ne_zero (Finsupp.mem_support_iff.mp hk₀_mem)
          (leadingCoeff_ne_zero.mpr (hP_ne k₀))
      have hstrict : (P M).natDegree < (P k₀).natDegree := hmono hM_lt
      omega
    rw [← hfc, Finsupp.sum]
    exact Submodule.sum_mem _ fun i hi ↦ Submodule.smul_mem _ (c i)
      (mem_polySpanPrefix_of_lt P (Nat.lt_succ_of_le (hc_supp i hi)))

/-- Signed-index polynomial shift: `shiftedPoly P k = P k.toNat` for `0 ≤ k` and `0` for `k < 0`. -/
def shiftedPoly {R : Type*} [Semiring R] (P : ℕ → R[X]) (k : ℤ) : R[X] :=
  if 0 ≤ k then P k.toNat else 0

lemma shiftedPoly_def {R : Type*} [Semiring R] (P : ℕ → R[X]) (k : ℤ) :
    shiftedPoly P k = if 0 ≤ k then P k.toNat else 0 := by rfl

@[simp, grind =] lemma shiftedPoly_of_nonneg {R : Type*} [Semiring R] {P : ℕ → R[X]} {k : ℤ}
    (hk : 0 ≤ k) : shiftedPoly P k = P k.toNat := by simp [shiftedPoly_def, hk]

@[grind =] lemma shiftedPoly_natCast {R : Type*} [Semiring R] (P : ℕ → R[X]) (n : ℕ) :
    shiftedPoly P (n : ℤ) = P n := by simp

@[simp, grind =] lemma shiftedPoly_of_neg {R : Type*} [Semiring R] {P : ℕ → R[X]} {k : ℤ}
    (hk : k < 0) : shiftedPoly P k = 0 := by simp [shiftedPoly_def, not_le.mpr hk]

/-- A polynomial sequence `P` satisfies a banded recurrence with multiplier `Q`, half-bandwidth `L`,
and coefficients `u : ℕ → ℤ → R` if `Q * P n = ∑_{j=-L}^{L} u(n, j) P_{n + j}` for all `n`. -/
def SatisfiesBandRecurrence {R : Type*} [Semiring R] (P : ℕ → R[X]) (Q : R[X]) (L : ℕ)
    (u : ℕ → ℤ → R) : Prop :=
  ∀ n : ℕ, Q * P n = ∑ j ∈ Finset.Icc (-(L : ℤ)) L, C (u n j) * shiftedPoly P ((n : ℤ) + j)

@[simp, grind =] lemma satisfiesBandRecurrence_iff {R : Type*} [Semiring R] {P : ℕ → R[X]}
    {Q : R[X]} {L : ℕ} {u : ℕ → ℤ → R} :
    SatisfiesBandRecurrence P Q L u ↔ ∀ n : ℕ, Q * P n =
      ∑ j ∈ Finset.Icc (-(L : ℤ)) L, C (u n j) * shiftedPoly P ((n : ℤ) + j) := by rfl

/-- Positive witness: the monomial basis `X ^ n` satisfies a bandwidth-`1` recurrence for `Q = X`.
-/
theorem satisfiesBandRecurrence_pow_X :
    SatisfiesBandRecurrence (fun n : ℕ ↦ (X : ℝ[X]) ^ n) X 1
      (fun _ j ↦ if j = 1 then 1 else 0) := fun n ↦ by
  rw [Finset.sum_eq_single (1 : ℤ)]
  · rw [show (n : ℤ) + 1 = ((n + 1 : ℕ) : ℤ) by omega, shiftedPoly_natCast]; simp [pow_succ']
  · intro _ _ h; simp [h]
  · intro h; exact (h (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)).elim

/-- Negative witness: `X * X ^ n = X ^ (n + 1)` cannot satisfy a bandwidth-`0` recurrence for any
coefficient table `u`. -/
theorem not_satisfiesBandRecurrence_pow_X_zero (u : ℕ → ℤ → ℝ) :
    ¬ SatisfiesBandRecurrence (fun n : ℕ ↦ (X : ℝ[X]) ^ n) X 0 u := fun hrec ↦ by
  have h0 := hrec 0
  simp only [Nat.cast_zero, neg_zero, Finset.Icc_self, Finset.sum_singleton, pow_zero, mul_one,
    add_zero] at h0
  rw [show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl, shiftedPoly_natCast] at h0
  have hc := congrArg (fun p : ℝ[X] ↦ p.coeff 1) h0; simp at hc

end Polynomial

namespace MeasureTheory

/-- Matrix entries of multiplication by `Q` in the basis `P`:
`stabilizerRecCoeff μ P Q n j = ⟨Q * P n, P (n + j)⟩_μ` when `0 ≤ n + j` and `0` otherwise. -/
def stabilizerRecCoeff (μ : Measure ℝ) (P : ℕ → ℝ[X]) (Q : ℝ[X]) (n : ℕ) (j : ℤ) : ℝ :=
  if 0 ≤ (n : ℤ) + j then polyInner μ (Q * P n) (P ((n : ℤ) + j).toNat) else 0

lemma stabilizerRecCoeff_def (μ : Measure ℝ) (P : ℕ → ℝ[X]) (Q : ℝ[X]) (n : ℕ) (j : ℤ) :
    stabilizerRecCoeff μ P Q n j =
      if 0 ≤ (n : ℤ) + j then polyInner μ (Q * P n) (P ((n : ℤ) + j).toNat) else 0 := by rfl

@[simp, grind =] lemma stabilizerRecCoeff_of_nonneg {μ : Measure ℝ} {P : ℕ → ℝ[X]} {Q : ℝ[X]}
    {n : ℕ} {j : ℤ} (h : 0 ≤ (n : ℤ) + j) :
    stabilizerRecCoeff μ P Q n j = polyInner μ (Q * P n) (P ((n : ℤ) + j).toNat) := by
  simp [stabilizerRecCoeff_def, h]

@[simp, grind =] lemma stabilizerRecCoeff_of_neg {μ : Measure ℝ} {P : ℕ → ℝ[X]} {Q : ℝ[X]}
    {n : ℕ} {j : ℤ} (h : (n : ℤ) + j < 0) : stabilizerRecCoeff μ P Q n j = 0 := by
  simp [stabilizerRecCoeff_def, not_le.mpr h]

lemma stabilizerRecCoeff_eq_polyInner_shifted (μ : Measure ℝ) (P : ℕ → ℝ[X]) (Q : ℝ[X])
    (n : ℕ) (j : ℤ) : stabilizerRecCoeff μ P Q n j =
      polyInner μ (Q * P n) (Polynomial.shiftedPoly P ((n : ℤ) + j)) := by
  by_cases h : 0 ≤ (n : ℤ) + j
  · simp [h]
  · rw [stabilizerRecCoeff_of_neg (not_le.mp h), Polynomial.shiftedPoly_of_neg (not_le.mp h),
      polyInner_zero_right]

/-- Symmetry of banded recurrence coefficients from symmetry of multiplication by `Q`:
`u(n, j) = u(n + j, -j)` whenever `0 ≤ n + j`. -/
theorem stabilizerRecCoeff_symm (μ : Measure ℝ) (P : ℕ → ℝ[X]) (Q : ℝ[X]) (n : ℕ) (j : ℤ)
    (h : 0 ≤ (n : ℤ) + j) :
    stabilizerRecCoeff μ P Q n j = stabilizerRecCoeff μ P Q ((n : ℤ) + j).toNat (-j) := by
  have hcast : (((n : ℤ) + j).toNat : ℤ) = (n : ℤ) + j := Int.toNat_of_nonneg h
  have hback : (((n : ℤ) + j).toNat : ℤ) + (-j) = (n : ℤ) := by omega
  rw [stabilizerRecCoeff_of_nonneg h, stabilizerRecCoeff_of_nonneg (by omega), hback,
    Int.toNat_natCast, polyInner_mul_left_comm, polyInner_comm]

private lemma integrable_shifted_mul {μ : Measure ℝ} {P : ℕ → ℝ[X]}
    (hP : IsOrthonormalPolySystem μ P) (c : ℝ) (k : ℤ) (m : ℕ) :
    Integrable (fun x : ℝ ↦ (C c * Polynomial.shiftedPoly P k).eval x * (P m).eval x) μ := by
  by_cases hk : 0 ≤ k
  · have hfn : (fun x : ℝ ↦ (C c * Polynomial.shiftedPoly P k).eval x * (P m).eval x) =
        fun x : ℝ ↦ c * ((P k.toNat).eval x * (P m).eval x) := funext fun x ↦ by
      simp [hk, mul_assoc]
    rw [hfn]; exact (hP.integrable_mul k.toNat m).const_mul c
  · have hfn : (fun x : ℝ ↦ (C c * Polynomial.shiftedPoly P k).eval x * (P m).eval x) = 0 :=
      funext fun x ↦ by simp [Polynomial.shiftedPoly_of_neg (not_le.mp hk)]
    rw [hfn]; exact integrable_zero _ _ _

/-- Uniqueness of banded recurrence coefficients for an orthonormal polynomial system:
in-band coefficients equal `stabilizerRecCoeff μ P Q n j`. -/
theorem bandRecCoeff_eq_stabilizerRecCoeff {μ : Measure ℝ} {P : ℕ → ℝ[X]}
    (hP : IsOrthonormalPolySystem μ P) {Q : ℝ[X]} {L : ℕ} {u : ℕ → ℤ → ℝ}
    (hrec : Polynomial.SatisfiesBandRecurrence P Q L u) {n : ℕ} {j : ℤ}
    (hjL : j ∈ Finset.Icc (-(L : ℤ)) L) (hnonneg : 0 ≤ (n : ℤ) + j) :
    u n j = stabilizerRecCoeff μ P Q n j := by
  set m : ℕ := ((n : ℤ) + j).toNat
  rw [stabilizerRecCoeff_of_nonneg hnonneg, hrec n,
    polyInner_sum_left_of_integrable fun i _ ↦ integrable_shifted_mul hP (u n i) _ m]
  symm; rw [Finset.sum_eq_single j]
  · rw [Polynomial.shiftedPoly_of_nonneg hnonneg, polyInner_C_mul_left,
      hP.polyInner_self m, mul_one]
  · intro i _ hij
    by_cases hi : 0 ≤ (n : ℤ) + i
    · rw [Polynomial.shiftedPoly_of_nonneg hi, polyInner_C_mul_left,
        hP.polyInner_ne (by omega), mul_zero]
    · rw [Polynomial.shiftedPoly_of_neg (not_le.mp hi), mul_zero, polyInner_zero_left]
  · intro hj; exact (hj hjL).elim

/-- Out-of-band recurrence coefficients vanish when `P` satisfies a banded recurrence of
half-bandwidth `L`. -/
theorem stabilizerRecCoeff_eq_zero_of_lt_natAbs {μ : Measure ℝ} {P : ℕ → ℝ[X]}
    (hP : IsOrthonormalPolySystem μ P) {Q : ℝ[X]} {L : ℕ} {u : ℕ → ℤ → ℝ}
    (hrec : Polynomial.SatisfiesBandRecurrence P Q L u) {n : ℕ} {j : ℤ} (hj : L < j.natAbs) :
    stabilizerRecCoeff μ P Q n j = 0 := by
  by_cases hnonneg : 0 ≤ (n : ℤ) + j
  · set m : ℕ := ((n : ℤ) + j).toNat
    rw [stabilizerRecCoeff_of_nonneg hnonneg, hrec n,
      polyInner_sum_left_of_integrable fun i _ ↦ integrable_shifted_mul hP (u n i) _ m]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    by_cases hi0 : 0 ≤ (n : ℤ) + i
    · rw [Polynomial.shiftedPoly_of_nonneg hi0, polyInner_C_mul_left]
      rw [Finset.mem_Icc] at hi; rw [hP.polyInner_ne (by omega), mul_zero]
    · rw [Polynomial.shiftedPoly_of_neg (not_le.mp hi0), mul_zero, polyInner_zero_left]
  · exact stabilizerRecCoeff_of_neg (not_le.mp hnonneg)

private lemma mem_polySpanPrefix_exists_sum {P : ℕ → ℝ[X]} {N : ℕ} {f : ℝ[X]}
    (hf : f ∈ Polynomial.polySpanPrefix P N) :
    ∃ c : ℕ → ℝ, f = ∑ k ∈ Finset.range N, C (c k) * P k := by
  classical
  rw [Polynomial.polySpanPrefix_def, Finsupp.mem_span_image_iff_linearCombination] at hf
  rcases hf with ⟨l, hl_supp, hsum⟩
  refine ⟨fun k ↦ if k < N then l k else 0, ?_⟩
  rw [← hsum, Finsupp.linearCombination_apply]
  have hsub : l.support ⊆ Finset.range N := fun k hk ↦
    Finset.mem_range.mpr ((Finsupp.mem_supported ℝ l).mp hl_supp hk)
  rw [Finsupp.sum, ← Finset.sum_subset hsub]
  · exact Finset.sum_congr rfl fun k hk ↦ by
      have hkN : k < N := Finset.mem_range.mp (hsub hk); simp [hkN, smul_eq_C_mul]
  · intro k _ hk; simp [Finsupp.notMem_support_iff.mp hk]

/-- Existence of a symmetric banded recurrence for an orthonormal polynomial system whenever
`Q * P n` stays inside `polySpanPrefix P (n + L + 1)` for all `n`. -/
theorem satisfiesBandRecurrence_of_mem_polySpanPrefix {μ : Measure ℝ} {P : ℕ → ℝ[X]}
    (hP : IsOrthonormalPolySystem μ P) {Q : ℝ[X]} {L : ℕ}
    (hspan : ∀ n : ℕ, Q * P n ∈ Polynomial.polySpanPrefix P (n + L + 1)) :
    Polynomial.SatisfiesBandRecurrence P Q L (stabilizerRecCoeff μ P Q) := fun n ↦ by
  obtain ⟨c, hc⟩ := mem_polySpanPrefix_exists_sum (hspan n)
  have hcoeff : ∀ k ∈ Finset.range (n + L + 1), c k = polyInner μ (Q * P n) (P k) := fun k hk ↦ by
    have h := polyInner_sum_eq_coeff hP (Finset.range (n + L + 1)) c k
    rw [← hc] at h; simpa [hk] using h.symm
  have hlow : ∀ k : ℕ, k + L < n → polyInner μ (Q * P n) (P k) = 0 := fun k hk ↦ by
    obtain ⟨d, hd⟩ := mem_polySpanPrefix_exists_sum (hspan k)
    rw [polyInner_mul_left_comm, polyInner_comm, hd, polyInner_sum_eq_coeff hP]
    simp [show n ∉ Finset.range (k + L + 1) by rw [Finset.mem_range]; omega]
  rw [hc]
  have hsub : Finset.Icc (n - L) (n + L) ⊆ Finset.range (n + L + 1) := fun k hk ↦ by
    rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega
  have h1 : ∑ k ∈ Finset.range (n + L + 1), C (c k) * P k =
      ∑ k ∈ Finset.Icc (n - L) (n + L), C (polyInner μ (Q * P n) (P k)) * P k := by
    rw [← Finset.sum_subset hsub]
    · exact Finset.sum_congr rfl fun k hk ↦ by rw [hcoeff k (hsub hk)]
    · intro k hk hnot; rw [hcoeff k hk]
      rw [Finset.mem_range] at hk; rw [Finset.mem_Icc] at hnot
      rw [hlow k (by omega), map_zero, zero_mul]
  have h2 : ∑ j ∈ Finset.Icc (-(L : ℤ)) L,
      C (stabilizerRecCoeff μ P Q n j) * Polynomial.shiftedPoly P ((n : ℤ) + j) =
      ∑ j ∈ (Finset.Icc (-(L : ℤ)) L).filter (fun j : ℤ ↦ 0 ≤ (n : ℤ) + j),
        C (stabilizerRecCoeff μ P Q n j) * Polynomial.shiftedPoly P ((n : ℤ) + j) := by
    rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs with hj
    · rfl
    · rw [Polynomial.shiftedPoly_of_neg (not_le.mp hj), mul_zero]
  rw [h1, h2]
  refine (Finset.sum_bij (fun (j : ℤ) _ ↦ ((n : ℤ) + j).toNat) ?_ ?_ ?_ ?_).symm
  · intro j hj; rw [Finset.mem_filter, Finset.mem_Icc] at hj
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · intro j₁ hj₁ j₂ hj₂ _; rw [Finset.mem_filter] at hj₁ hj₂; omega
  · intro k hk; rw [Finset.mem_Icc] at hk
    refine ⟨(k : ℤ) - (n : ℤ), ?_, by omega⟩
    rw [Finset.mem_filter, Finset.mem_Icc]; exact ⟨⟨by omega, by omega⟩, by omega⟩
  · intro j hj; rw [Finset.mem_filter] at hj
    rw [stabilizerRecCoeff_of_nonneg hj.2, Polynomial.shiftedPoly_of_nonneg hj.2]

/-- Strictly increasing degree version: if `Q ∈ stabilizationSubring P` and
`deg(Q * P n) ≤ deg(P (n + L))` for nonzero `Q`, then `P` satisfies a banded recurrence of
half-bandwidth `L`. -/
theorem satisfiesBandRecurrence_of_mem_stabilizationSubring_strictMono {μ : Measure ℝ}
    {P : ℕ → ℝ[X]} (hP : IsOrthonormalPolySystem μ P)
    (hmono : StrictMono fun n ↦ (P n).natDegree) {Q : ℝ[X]} {L : ℕ}
    (hQ : Q ∈ Polynomial.stabilizationSubring P)
    (hdeg : ∀ n : ℕ, Q ≠ 0 → (Q * P n).natDegree ≤ (P (n + L)).natDegree) :
    Polynomial.SatisfiesBandRecurrence P Q L (stabilizerRecCoeff μ P Q) :=
  satisfiesBandRecurrence_of_mem_polySpanPrefix hP fun n ↦
    Polynomial.mem_polySpanPrefix_of_mem_polySpan_of_natDegree_le hP.ne_zero hmono
      (Polynomial.mem_stabilizationSubring_iff.mp hQ n)
      (if hQ0 : Q = 0 then Or.inl (by simp [hQ0]) else Or.inr (hdeg n hQ0))

/-- Fixed-shift degree version: if `∀ n, (P n).natDegree = n + d`, `Q ∈ stabilizationSubring P`,
and `Q.natDegree ≤ L`, then `P` satisfies a symmetric banded recurrence of half-bandwidth `L`. -/
theorem satisfiesBandRecurrence_of_mem_stabilizationSubring {μ : Measure ℝ} {P : ℕ → ℝ[X]}
    (hP : IsOrthonormalPolySystem μ P) {d : ℕ} (hdeg : ∀ n : ℕ, (P n).natDegree = n + d)
    {Q : ℝ[X]} {L : ℕ} (hQ : Q ∈ Polynomial.stabilizationSubring P) (hQL : Q.natDegree ≤ L) :
    Polynomial.SatisfiesBandRecurrence P Q L (stabilizerRecCoeff μ P Q) :=
  satisfiesBandRecurrence_of_mem_stabilizationSubring_strictMono hP
    (fun a b hab ↦ by dsimp only; rw [hdeg a, hdeg b]; omega) hQ fun n hQ0 ↦ by
      rw [natDegree_mul hQ0 (hP.ne_zero n), hdeg n, hdeg (n + L)]; omega

/-- Bounded-shift degree version for codimension-`m` exceptional orthogonal polynomial systems:
if `StrictMono (natDegree ∘ P)` and `n ≤ (P n).natDegree ≤ n + m`, then every
`Q ∈ stabilizationSubring P` with `Q.natDegree + m ≤ L` generates a half-bandwidth `L` banded
recurrence. -/
theorem satisfiesBandRecurrence_of_mem_stabilizationSubring_boundedShift {μ : Measure ℝ}
    {P : ℕ → ℝ[X]} (hP : IsOrthonormalPolySystem μ P)
    (hmono : StrictMono fun n ↦ (P n).natDegree) {m L : ℕ}
    (hdeg : ∀ n : ℕ, n ≤ (P n).natDegree ∧ (P n).natDegree ≤ n + m) {Q : ℝ[X]}
    (hQ : Q ∈ Polynomial.stabilizationSubring P) (hQL : Q.natDegree + m ≤ L) :
    Polynomial.SatisfiesBandRecurrence P Q L (stabilizerRecCoeff μ P Q) :=
  satisfiesBandRecurrence_of_mem_stabilizationSubring_strictMono hP hmono hQ fun n hQ0 ↦ by
    rw [natDegree_mul hQ0 (hP.ne_zero n)]
    have hn := (hdeg n).2; have hnL := (hdeg (n + L)).1; omega

end MeasureTheory

/-! ### Section 4: Differential operators, Sturm–Liouville symmetry, and Darboux factorizations -/

namespace Polynomial

section PolyDiffOps
variable {R : Type*} [CommSemiring R]

/-- First-order polynomial differential operator `L(f) = F * f' + G * f`. -/
def firstOrderDiffOp (F G f : R[X]) : R[X] := F * f.derivative + G * f

lemma firstOrderDiffOp_def (F G f : R[X]) :
    firstOrderDiffOp F G f = F * f.derivative + G * f := by rfl

@[simp, grind =] lemma firstOrderDiffOp_zero (F G : R[X]) : firstOrderDiffOp F G 0 = 0 := by
  simp [firstOrderDiffOp_def]

@[simp, grind =] lemma firstOrderDiffOp_add (F G f g : R[X]) :
    firstOrderDiffOp F G (f + g) = firstOrderDiffOp F G f + firstOrderDiffOp F G g := by
  simp only [firstOrderDiffOp_def, derivative_add]; ring

@[simp, grind =] lemma firstOrderDiffOp_smul (F G : R[X]) (c : R) (f : R[X]) :
    firstOrderDiffOp F G (c • f) = c • firstOrderDiffOp F G f := by
  simp only [firstOrderDiffOp_def, derivative_smul, smul_add, mul_smul_comm]

/-- Product rule for the first-order polynomial differential operator `F * ∂ + G`. -/
lemma firstOrderDiffOp_mul (F G f g : R[X]) :
    firstOrderDiffOp F G (f * g) = f * (F * g.derivative) + g * firstOrderDiffOp F G f := by
  simp only [firstOrderDiffOp_def, derivative_mul]; ring

/-- Second-order polynomial Sturm–Liouville operator `L(f) = p * f'' + q * f' + r * f`. -/
def sturmLiouvilleOp (p q r f : R[X]) : R[X] :=
  p * f.derivative.derivative + q * f.derivative + r * f

lemma sturmLiouvilleOp_def (p q r f : R[X]) :
    sturmLiouvilleOp p q r f = p * f.derivative.derivative + q * f.derivative + r * f := by rfl

@[simp, grind =] lemma sturmLiouvilleOp_zero (p q r : R[X]) : sturmLiouvilleOp p q r 0 = 0 := by
  simp [sturmLiouvilleOp_def]

@[simp, grind =] lemma sturmLiouvilleOp_add (p q r f g : R[X]) :
    sturmLiouvilleOp p q r (f + g) = sturmLiouvilleOp p q r f + sturmLiouvilleOp p q r g := by
  simp only [sturmLiouvilleOp_def, derivative_add]; ring

@[simp, grind =] lemma sturmLiouvilleOp_smul (p q r : R[X]) (c : R) (f : R[X]) :
    sturmLiouvilleOp p q r (c • f) = c • sturmLiouvilleOp p q r f := by
  simp only [sturmLiouvilleOp_def, derivative_smul, smul_add, mul_smul_comm]
end PolyDiffOps

section PolyDiffOpsRing
variable {R : Type*} [CommRing R]

@[simp, grind =] lemma sturmLiouvilleOp_sub (p q r f g : R[X]) :
    sturmLiouvilleOp p q r (f - g) = sturmLiouvilleOp p q r f - sturmLiouvilleOp p q r g := by
  simp only [sturmLiouvilleOp_def, derivative_sub]; ring

/-- First-order Darboux factorization operator `A(f) = b * f' - g * f`. -/
def darbouxFactorOp (b g f : R[X]) : R[X] := b * f.derivative - g * f

lemma darbouxFactorOp_def (b g f : R[X]) :
    darbouxFactorOp b g f = b * f.derivative - g * f := by rfl

@[simp, grind =] lemma darbouxFactorOp_zero (b g : R[X]) : darbouxFactorOp b g 0 = 0 := by
  simp [darbouxFactorOp_def]

@[simp, grind =] lemma darbouxFactorOp_add (b g f h : R[X]) :
    darbouxFactorOp b g (f + h) = darbouxFactorOp b g f + darbouxFactorOp b g h := by
  simp only [darbouxFactorOp_def, derivative_add]; ring

@[simp, grind =] lemma darbouxFactorOp_sub (b g f h : R[X]) :
    darbouxFactorOp b g (f - h) = darbouxFactorOp b g f - darbouxFactorOp b g h := by
  simp only [darbouxFactorOp_def, derivative_sub]; ring

@[simp, grind =] lemma darbouxFactorOp_neg (b g f : R[X]) :
    darbouxFactorOp b g (-f) = -darbouxFactorOp b g f := by
  simp only [darbouxFactorOp_def, derivative_neg]; ring

@[simp, grind =] lemma darbouxFactorOp_smul (b g : R[X]) (c : R) (f : R[X]) :
    darbouxFactorOp b g (c • f) = c • darbouxFactorOp b g f := by
  simp only [darbouxFactorOp_def, derivative_smul, smul_sub, mul_smul_comm]

lemma darbouxFactorOp_eq_firstOrderDiffOp (b g f : R[X]) :
    darbouxFactorOp b g f = firstOrderDiffOp b (-g) f := by
  simp [darbouxFactorOp_def, firstOrderDiffOp_def, sub_eq_add_neg]

lemma darbouxFactorOp_mul (b g f h : R[X]) :
    darbouxFactorOp b g (f * h) = f * (b * h.derivative) + h * darbouxFactorOp b g f := by
  simp only [darbouxFactorOp_def, derivative_mul]; ring

/-- Composition of two first-order Darboux factor operators is a second-order Sturm–Liouville
operator. -/
theorem darbouxFactorOp_comp (b₁ g₁ b₂ g₂ f : R[X]) :
    darbouxFactorOp b₂ g₂ (darbouxFactorOp b₁ g₁ f) =
      sturmLiouvilleOp (b₂ * b₁) (b₂ * (b₁.derivative - g₁) - g₂ * b₁)
        (g₂ * g₁ - b₂ * g₁.derivative) f := by
  simp only [darbouxFactorOp_def, sturmLiouvilleOp_def, derivative_sub, derivative_mul]; ring
end PolyDiffOpsRing

/-- Analytic first-order differential operator `(F ∂ + G) f (x) = F(x) f'(x) + G(x) f(x)`. -/
def firstOrderDiffAnalyticOp (F G f : ℝ → ℝ) (x : ℝ) : ℝ := F x * deriv f x + G x * f x

lemma firstOrderDiffAnalyticOp_def (F G f : ℝ → ℝ) (x : ℝ) :
    firstOrderDiffAnalyticOp F G f x = F x * deriv f x + G x * f x := by rfl

/-- Product rule for the analytic first-order differential operator at a point of differentiability.
-/
lemma firstOrderDiffAnalyticOp_mul {F G f g : ℝ → ℝ} {x : ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    firstOrderDiffAnalyticOp F G (fun t ↦ f t * g t) x =
      f x * (F x * deriv g x) + g x * firstOrderDiffAnalyticOp F G f x := by
  simp only [firstOrderDiffAnalyticOp_def, deriv_fun_mul hf hg]; ring

lemma firstOrderDiffAnalyticOp_eval (F G f : ℝ[X]) (x : ℝ) :
    (firstOrderDiffOp F G f).eval x =
      firstOrderDiffAnalyticOp (fun t ↦ F.eval t) (fun t ↦ G.eval t) (fun t ↦ f.eval t) x := by
  simp only [firstOrderDiffOp_def, firstOrderDiffAnalyticOp_def, eval_add, eval_mul]
  rw [(f.hasDerivAt x).deriv]

/-- Analytic second-order Sturm–Liouville operator
`L(f)(x) = p(x) f''(x) + q(x) f'(x) + r(x) f(x)`. -/
def sturmLiouvilleAnalyticOp (p q r f : ℝ → ℝ) (x : ℝ) : ℝ :=
  p x * deriv (deriv f) x + q x * deriv f x + r x * f x

lemma sturmLiouvilleAnalyticOp_def (p q r f : ℝ → ℝ) (x : ℝ) :
    sturmLiouvilleAnalyticOp p q r f x =
      p x * deriv (deriv f) x + q x * deriv f x + r x * f x := by rfl

lemma sturmLiouvilleAnalyticOp_eval (p q r f : ℝ[X]) (x : ℝ) :
    (sturmLiouvilleOp p q r f).eval x = sturmLiouvilleAnalyticOp (fun t ↦ p.eval t)
      (fun t ↦ q.eval t) (fun t ↦ r.eval t) (fun t ↦ f.eval t) x := by
  have hd : (deriv fun t : ℝ ↦ f.eval t) = fun t : ℝ ↦ f.derivative.eval t := by
    ext t; exact (f.hasDerivAt t).deriv
  have hdd : deriv (deriv fun t : ℝ ↦ f.eval t) x = f.derivative.derivative.eval x := by
    rw [hd]; exact (f.derivative.hasDerivAt x).deriv
  simp only [sturmLiouvilleOp_def, sturmLiouvilleAnalyticOp_def, eval_add, eval_mul, hdd]
  rw [congrFun hd x]

/-- Pointwise Lagrange–Green Wronskian identity for a Pearson weight satisfying `(p * W)' = q * W`:
the derivative of `p * W * (u' * v - u * v')` equals `W * (L(u) * v - u * L(v))`. -/
theorem hasDerivAt_pearson_wronskian {p q r W u v : ℝ → ℝ} {x : ℝ}
    (hpW : HasDerivAt (fun t ↦ p t * W t) (q x * W x) x)
    (hu : DifferentiableAt ℝ u x) (hu' : DifferentiableAt ℝ (deriv u) x)
    (hv : DifferentiableAt ℝ v x) (hv' : DifferentiableAt ℝ (deriv v) x) :
    HasDerivAt (fun t ↦ p t * W t * (deriv u t * v t - u t * deriv v t))
      (W x * (sturmLiouvilleAnalyticOp p q r u x * v x -
        u x * sturmLiouvilleAnalyticOp p q r v x)) x := by
  have hw : HasDerivAt (fun t ↦ deriv u t * v t - u t * deriv v t)
      (deriv (deriv u) x * v x - u x * deriv (deriv v) x) x := by
    convert (hu'.hasDerivAt.mul hv.hasDerivAt).sub (hu.hasDerivAt.mul hv'.hasDerivAt) using 1
    ring
  convert hpW.mul hw using 1; simp only [sturmLiouvilleAnalyticOp_def]; ring

/-- Derivative form of the Lagrange–Green Wronskian identity for a Pearson weight. -/
theorem deriv_pearson_wronskian {p q r W u v : ℝ → ℝ} {x : ℝ}
    (hpW_diff : DifferentiableAt ℝ (fun t ↦ p t * W t) x)
    (hpW_eq : deriv (fun t ↦ p t * W t) x = q x * W x)
    (hu : DifferentiableAt ℝ u x) (hu' : DifferentiableAt ℝ (deriv u) x)
    (hv : DifferentiableAt ℝ v x) (hv' : DifferentiableAt ℝ (deriv v) x) :
    deriv (fun t ↦ p t * W t * (deriv u t * v t - u t * deriv v t)) x =
      W x * (sturmLiouvilleAnalyticOp p q r u x * v x -
        u x * sturmLiouvilleAnalyticOp p q r v x) :=
  (hasDerivAt_pearson_wronskian (hpW_eq ▸ hpW_diff.hasDerivAt) hu hu' hv hv').deriv

/-- Integral Lagrange–Green identity on `(a, b)` for a Pearson weight `W` with boundary limits
`La, Lb` for the weighted Wronskian `p * W * (u' * v - u * v')`. -/
theorem intervalIntegral_sturmLiouville_lagrange_green {p q r W u v : ℝ → ℝ} {a b La Lb : ℝ}
    (hab : a < b)
    (hpW : ∀ x ∈ Set.Ioo a b, HasDerivAt (fun t ↦ p t * W t) (q x * W x) x)
    (hu : ∀ x ∈ Set.Ioo a b, DifferentiableAt ℝ u x)
    (hu' : ∀ x ∈ Set.Ioo a b, DifferentiableAt ℝ (deriv u) x)
    (hv : ∀ x ∈ Set.Ioo a b, DifferentiableAt ℝ v x)
    (hv' : ∀ x ∈ Set.Ioo a b, DifferentiableAt ℝ (deriv v) x)
    (hint : IntervalIntegrable
      (fun x ↦ W x * (sturmLiouvilleAnalyticOp p q r u x * v x -
        u x * sturmLiouvilleAnalyticOp p q r v x)) volume a b)
    (ha : Tendsto (fun t ↦ p t * W t * (deriv u t * v t - u t * deriv v t)) (𝓝[>] a) (𝓝 La))
    (hb : Tendsto (fun t ↦ p t * W t * (deriv u t * v t - u t * deriv v t)) (𝓝[<] b) (𝓝 Lb)) :
    ∫ x in a..b, W x * (sturmLiouvilleAnalyticOp p q r u x * v x -
        u x * sturmLiouvilleAnalyticOp p q r v x) = Lb - La :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hab
    (fun x hx ↦ hasDerivAt_pearson_wronskian (hpW x hx) (hu x hx) (hu' x hx) (hv x hx) (hv' x hx))
    hint ha hb

/-- Orthogonality of Sturm–Liouville eigenfunctions corresponding to distinct eigenvalues `lam ≠ mu`
when the weighted Wronskian vanishes at both endpoints `a⁺` and `b⁻`. -/
theorem intervalIntegral_eigenfunction_eq_zero {p q r W u v : ℝ → ℝ} {a b lam mu : ℝ}
    (hab : a < b) (hne : lam ≠ mu)
    (hpW : ∀ x ∈ Set.Ioo a b, HasDerivAt (fun t ↦ p t * W t) (q x * W x) x)
    (hu : ∀ x ∈ Set.Ioo a b, DifferentiableAt ℝ u x)
    (hu' : ∀ x ∈ Set.Ioo a b, DifferentiableAt ℝ (deriv u) x)
    (hv : ∀ x ∈ Set.Ioo a b, DifferentiableAt ℝ v x)
    (hv' : ∀ x ∈ Set.Ioo a b, DifferentiableAt ℝ (deriv v) x)
    (heig_u : ∀ x ∈ Set.Ioo a b, sturmLiouvilleAnalyticOp p q r u x = lam * u x)
    (heig_v : ∀ x ∈ Set.Ioo a b, sturmLiouvilleAnalyticOp p q r v x = mu * v x)
    (hint : IntervalIntegrable (fun x ↦ W x * u x * v x) volume a b)
    (ha : Tendsto (fun t ↦ p t * W t * (deriv u t * v t - u t * deriv v t)) (𝓝[>] a) (𝓝 0))
    (hb : Tendsto (fun t ↦ p t * W t * (deriv u t * v t - u t * deriv v t)) (𝓝[<] b) (𝓝 0)) :
    ∫ x in a..b, W x * u x * v x = 0 := by
  have hae : (fun x ↦ W x * (sturmLiouvilleAnalyticOp p q r u x * v x -
      u x * sturmLiouvilleAnalyticOp p q r v x)) =ᵐ[volume.restrict (Set.uIoc a b)]
      fun x ↦ (lam - mu) * (W x * u x * v x) := by
    rw [Set.uIoc_of_le hab.le, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    rw [heig_u x hx, heig_v x hx]; ring
  have hint_lhs : IntervalIntegrable (fun x ↦ W x * (sturmLiouvilleAnalyticOp p q r u x * v x -
      u x * sturmLiouvilleAnalyticOp p q r v x)) volume a b := by
    have hint_c := hint.const_mul (lam - mu)
    rw [intervalIntegrable_iff] at hint_c ⊢; exact hint_c.congr_fun_ae hae.symm
  have hgreen := intervalIntegral_sturmLiouville_lagrange_green hab hpW hu hu' hv hv'
    hint_lhs ha hb
  rw [sub_zero, intervalIntegral.integral_congr_ae_restrict hae,
    intervalIntegral.integral_const_mul] at hgreen
  exact (mul_eq_zero.mp hgreen).resolve_left (sub_ne_zero.mpr hne)

private lemma exists_right_root_free_radius {b_poly : ℝ[X]} (hb_ne : b_poly ≠ 0) {x₀ δ₂ : ℝ}
    (hδ₂_pos : 0 < δ₂) : ∃ δ : ℝ, 0 < δ ∧ δ ≤ δ₂ ∧
      ∀ x ∈ Set.Ioo x₀ (x₀ + δ), b_poly.eval x ≠ 0 := by
  classical
  let S : Finset ℝ := b_poly.roots.toFinset.filter fun r ↦ x₀ < r
  by_cases hS : S.Nonempty
  · obtain ⟨r₀, hr₀S, hr₀_min⟩ := Finset.exists_min_image S id hS
    have hx₀_lt_r₀ : x₀ < r₀ := (Finset.mem_filter.mp hr₀S).2
    refine ⟨min δ₂ ((r₀ - x₀) / 2), lt_min hδ₂_pos (half_pos (sub_pos.mpr hx₀_lt_r₀)),
      min_le_left _ _, fun x hx hrx ↦ ?_⟩
    have h1 : r₀ ≤ x := hr₀_min x (Finset.mem_filter.mpr
      ⟨Multiset.mem_toFinset.mpr ((mem_roots hb_ne).mpr hrx), hx.1⟩)
    have h2 : min δ₂ ((r₀ - x₀) / 2) ≤ (r₀ - x₀) / 2 := min_le_right _ _
    linarith [hx.2]
  · refine ⟨δ₂, hδ₂_pos, le_rfl, fun x hx hrx ↦ hS ⟨x, Finset.mem_filter.mpr
      ⟨Multiset.mem_toFinset.mpr ((mem_roots hb_ne).mpr hrx), hx.1⟩⟩⟩

/-- Darboux partner weight interior nonvanishing: if `b_poly ≠ 0`, `p_fun * w` is continuous and
strictly positive at an interior point `x₀ ∈ (a, b)`, and `p_fun * w / b_poly²` is integrable on
`(a, b)`, then `b_poly.eval x₀ ≠ 0`.

The hypothesis `b_poly ≠ 0` is essential because Lean totalizes division by zero (`x / 0 = 0`); see
`integrableOn_div_sq_zero_poly`. -/
theorem eval_ne_zero_of_integrableOn_div_sq {a b x₀ : ℝ} {p_fun w : ℝ → ℝ} {b_poly : ℝ[X]}
    (hx₀ : x₀ ∈ Set.Ioo a b) (hb_ne : b_poly ≠ 0)
    (hcont : ContinuousAt (fun x ↦ p_fun x * w x) x₀) (hpos : 0 < p_fun x₀ * w x₀)
    (hint : IntegrableOn (fun x ↦ p_fun x * w x / (b_poly.eval x) ^ 2) (Set.Ioo a b) volume) :
    b_poly.eval x₀ ≠ 0 := by
  intro hroot
  obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr hroot
  let c₀ : ℝ := (p_fun x₀ * w x₀) / 2
  have hc₀ : 0 < c₀ := half_pos hpos
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.eventually_nhds_iff.mp <|
    (hcont.eventually (Ioi_mem_nhds (half_lt_self hpos))).mono fun _ hx ↦ le_of_lt hx
  let δ₂ : ℝ := min δ₁ (b - x₀) / 2
  have hδ₂_def : δ₂ = min δ₁ (b - x₀) / 2 := rfl
  have hδ₂_pos : 0 < δ₂ := by have : 0 < b - x₀ := sub_pos.mpr hx₀.2; positivity
  obtain ⟨δ, hδ_pos, hδ_le, hno_root⟩ := exists_right_root_free_radius hb_ne hδ₂_pos
  obtain ⟨M₀, hM₀⟩ := (isCompact_Icc (a := x₀) (b := x₀ + δ)).exists_bound_of_continuousOn
    (Polynomial.continuous q).continuousOn
  let M : ℝ := max 1 M₀
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left 1 M₀)
  let B : ℝ := ∫ x in Set.Ioo a b, ‖p_fun x * w x / (b_poly.eval x) ^ 2‖
  let K : ℝ := c₀ / M ^ 2
  have hK_pos : 0 < K := div_pos hc₀ (sq_pos_of_pos hM_pos)
  let ε : ℝ := min (δ / 2) (1 / (δ⁻¹ + (max 0 B + 1) / K))
  have hdenom_pos : 0 < δ⁻¹ + (max 0 B + 1) / K := by
    have : 0 ≤ max 0 B := le_max_left 0 B; positivity
  have hε_pos : 0 < ε := lt_min (half_pos hδ_pos) (one_div_pos.mpr hdenom_pos)
  have hε_lt_δ : ε < δ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ_pos)
  have hδ₂_lt_b : δ₂ < b - x₀ := by
    have := min_le_right δ₁ (b - x₀); have : 0 < b - x₀ := sub_pos.mpr hx₀.2; linarith
  have hδ₂_lt_δ₁ : δ₂ < δ₁ := by have := min_le_left δ₁ (b - x₀); linarith
  have hsub : Set.Ioc (x₀ + ε) (x₀ + δ) ⊆ Set.Ioo a b := fun x hx ↦
    ⟨lt_trans hx₀.1 (lt_trans (lt_add_of_pos_right x₀ hε_pos) hx.1), by linarith [hx.2]⟩
  have hlow_ae : ∀ᵐ x ∂volume.restrict (Set.Ioc (x₀ + ε) (x₀ + δ)),
      K * ((x - x₀) ^ 2)⁻¹ ≤ ‖p_fun x * w x / (b_poly.eval x) ^ 2‖ := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have hgt : x₀ < x := lt_trans (lt_add_of_pos_right x₀ hε_pos) hx.1
    have hdx_pos : 0 < x - x₀ := sub_pos.mpr hgt
    have hpw : c₀ ≤ p_fun x * w x := hδ₁ <| by
      rw [Real.dist_eq, abs_of_pos hdx_pos]; linarith [hx.2]
    have hq_bdd : |q.eval x| ≤ M :=
      le_trans (by simpa [Real.norm_eq_abs] using hM₀ x ⟨hgt.le, hx.2.le⟩) (le_max_right 1 M₀)
    have hbv : b_poly.eval x = (x - x₀) * q.eval x := by
      rw [hq, eval_mul, eval_sub, eval_X, eval_C]
    have hb_sq_pos : 0 < (b_poly.eval x) ^ 2 := sq_pos_of_ne_zero (hno_root x ⟨hgt, hx.2⟩)
    have hb_sq_le : (b_poly.eval x) ^ 2 ≤ M ^ 2 * (x - x₀) ^ 2 := by
      rw [hbv, mul_pow, mul_comm ((x - x₀) ^ 2)]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      rw [← sq_abs (q.eval x)]; exact sq_le_sq' (by linarith [abs_nonneg (q.eval x)]) hq_bdd
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (le_trans hc₀.le hpw) hb_sq_pos.le)]
    calc K * ((x - x₀) ^ 2)⁻¹
        = c₀ / (M ^ 2 * (x - x₀) ^ 2) := by
          change c₀ / M ^ 2 * ((x - x₀) ^ 2)⁻¹ = _; field_simp [hM_pos.ne', hdx_pos.ne']
      _ ≤ c₀ / (b_poly.eval x) ^ 2 := div_le_div_of_nonneg_left hc₀.le hb_sq_pos hb_sq_le
      _ ≤ p_fun x * w x / (b_poly.eval x) ^ 2 := div_le_div_of_nonneg_right hpw hb_sq_pos.le
  have hcont_inv : ContinuousOn (fun x : ℝ ↦ K * ((x - x₀) ^ 2)⁻¹)
      (Set.Icc (x₀ + ε) (x₀ + δ)) := continuousOn_const.mul <|
    ((continuousOn_id.sub continuousOn_const).pow 2).inv₀ fun x hx ↦
      pow_ne_zero 2 (show x - x₀ ≠ 0 by linarith [hx.1])
  have hle_int : ∫ x in Set.Ioc (x₀ + ε) (x₀ + δ), K * ((x - x₀) ^ 2)⁻¹ ≤ B :=
    (setIntegral_mono_ae_restrict (hcont_inv.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
      (IntegrableOn.mono_set hint.norm hsub) hlow_ae).trans <|
      setIntegral_mono_set hint.norm (Eventually.of_forall fun _ ↦ norm_nonneg _)
        (Eventually.of_forall hsub)
  have hftc : ∫ x in (x₀ + ε)..(x₀ + δ), K * ((x - x₀) ^ 2)⁻¹ = K * (ε⁻¹ - δ⁻¹) := by
    have hderiv : ∀ x ∈ Set.uIcc (x₀ + ε) (x₀ + δ),
        HasDerivAt (fun t : ℝ ↦ -K * (t - x₀)⁻¹) (K * ((x - x₀) ^ 2)⁻¹) x := fun x hx ↦ by
      rw [Set.uIcc_of_le (by linarith)] at hx
      have hne : x - x₀ ≠ 0 := by linarith [hx.1]
      exact ((((hasDerivAt_id' x).sub_const x₀).inv hne).const_mul (-K)).congr_deriv
        (by field_simp [hne])
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (hcont_inv.intervalIntegrable_of_Icc (by linarith))]; ring
  rw [← intervalIntegral.integral_of_le (by linarith : x₀ + ε ≤ x₀ + δ), hftc] at hle_int
  have hε_le : ε ≤ (δ⁻¹ + (max 0 B + 1) / K)⁻¹ := by rw [← one_div]; exact min_le_right _ _
  have hinv_ge : δ⁻¹ + (max 0 B + 1) / K ≤ ε⁻¹ := (le_inv_comm₀ hε_pos hdenom_pos).mp hε_le
  have h2 : max 0 B + 1 ≤ K * (ε⁻¹ - δ⁻¹) := by
    have h1 := mul_le_mul_of_nonneg_left (show (max 0 B + 1) / K ≤ ε⁻¹ - δ⁻¹ by linarith) hK_pos.le
    rwa [mul_div_cancel₀ _ hK_pos.ne'] at h1
  linarith [le_max_right 0 B]

/-- Convenience form of `eval_ne_zero_of_integrableOn_div_sq` taking `ContinuousOn` hypotheses for
`p_fun` and `w` on `(a, b)`. -/
theorem eval_ne_zero_of_continuousOn_integrableOn_div_sq {a b x₀ : ℝ} {p_fun w : ℝ → ℝ}
    {b_poly : ℝ[X]} (hx₀ : x₀ ∈ Set.Ioo a b) (hb_ne : b_poly ≠ 0)
    (hp_cont : ContinuousOn p_fun (Set.Ioo a b)) (hw_cont : ContinuousOn w (Set.Ioo a b))
    (hpos : 0 < p_fun x₀ * w x₀)
    (hint : IntegrableOn (fun x ↦ p_fun x * w x / (b_poly.eval x) ^ 2) (Set.Ioo a b) volume) :
    b_poly.eval x₀ ≠ 0 :=
  eval_ne_zero_of_integrableOn_div_sq hx₀ hb_ne
    ((hp_cont.mul hw_cont).continuousAt (isOpen_Ioo.mem_nhds hx₀)) hpos hint

/-- Sharpness witness: dropping `b_poly ≠ 0` from `eval_ne_zero_of_integrableOn_div_sq` fails
because Lean totalizes real division by zero (`x / 0 = 0`), making the zero polynomial artificially
integrable on any interval `(a, b)`. -/
theorem integrableOn_div_sq_zero_poly (a b : ℝ) (p_fun w : ℝ → ℝ) :
    IntegrableOn (fun x ↦ p_fun x * w x / ((0 : ℝ[X]).eval x) ^ 2) (Set.Ioo a b) volume := by
  simp only [eval_zero, sq, mul_zero, div_zero]; exact integrableOn_zero

end Polynomial

/-! ### Section 5: Weighted interval measure helper -/

namespace MeasureTheory

/-- The Borel measure on `ℝ` obtained by restricting Lebesgue measure to `(a, b]` with nonnegative
density `W`. -/
def weightedIntervalMeasure (W : ℝ → ℝ) (a b : ℝ) : Measure ℝ :=
  (volume.restrict (Set.Ioc a b)).withDensity fun x ↦ ENNReal.ofReal (W x)

lemma weightedIntervalMeasure_def (W : ℝ → ℝ) (a b : ℝ) : weightedIntervalMeasure W a b =
    (volume.restrict (Set.Ioc a b)).withDensity fun x ↦ ENNReal.ofReal (W x) := by rfl

@[simp, grind =] lemma weightedIntervalMeasure_of_ge (W : ℝ → ℝ) {a b : ℝ} (hba : b ≤ a) :
    weightedIntervalMeasure W a b = 0 := by
  rw [weightedIntervalMeasure_def, Set.Ioc_eq_empty (not_lt.mpr hba), Measure.restrict_empty]; simp

lemma weightedIntervalMeasure_compl_Ioc_eq_zero (W : ℝ → ℝ) (a b : ℝ) :
    weightedIntervalMeasure W a b (Set.Ioc a b)ᶜ = 0 := by
  rw [weightedIntervalMeasure_def]
  exact withDensity_absolutelyContinuous _ _ <| by
    rw [Measure.restrict_apply measurableSet_Ioc.compl, Set.compl_inter_self, measure_empty]

lemma weightedIntervalMeasure_compl_Icc_eq_zero (W : ℝ → ℝ) (a b : ℝ) :
    weightedIntervalMeasure W a b (Set.Icc a b)ᶜ = 0 :=
  measure_mono_null (Set.compl_subset_compl.mpr Set.Ioc_subset_Icc_self)
    (weightedIntervalMeasure_compl_Ioc_eq_zero W a b)

/-- Integration against `weightedIntervalMeasure W a b` equals the weighted interval integral
`∫ x in a..b, W x * f x` whenever `a ≤ b` and `W` is almost everywhere measurable and nonnegative
on `(a, b]`. -/
theorem integral_weightedIntervalMeasure_eq_intervalIntegral {W : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hWm : AEMeasurable W (volume.restrict (Set.Ioc a b)))
    (hW0 : ∀ᵐ x ∂volume.restrict (Set.Ioc a b), 0 ≤ W x) (f : ℝ → ℝ) :
    ∫ x, f x ∂(weightedIntervalMeasure W a b) = ∫ x in a..b, W x * f x := by
  rw [weightedIntervalMeasure_def,
    integral_withDensity_eq_integral_toReal_smul₀ hWm.ennreal_ofReal
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top),
    intervalIntegral.integral_of_le hab]
  refine integral_congr_ae ?_
  filter_upwards [hW0] with x hx; rw [smul_eq_mul, ENNReal.toReal_ofReal hx]

/-- When `W` is integrable on `(a, b]`, `weightedIntervalMeasure W a b` is a finite measure. -/
theorem isFiniteMeasure_weightedIntervalMeasure {W : ℝ → ℝ} {a b : ℝ}
    (hW : IntegrableOn W (Set.Ioc a b) volume) :
    IsFiniteMeasure (weightedIntervalMeasure W a b) := by
  refine ⟨?_⟩
  rw [weightedIntervalMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hle : ∫⁻ x, ENNReal.ofReal (W x) ∂volume.restrict (Set.Ioc a b) ≤
      ∫⁻ x, ‖W x‖ₑ ∂volume.restrict (Set.Ioc a b) :=
    lintegral_mono fun x ↦ by
      rw [Real.eNorm_eq_ofReal_abs]; exact ENNReal.ofReal_le_ofReal (le_abs_self (W x))
  exact lt_of_le_of_lt hle hW.2

end MeasureTheory
