module

public import PaperLib.Analysis.Analytic.ZeroSet
public import PaperLib.NumericalAnalysis.Approximation.PolyharmonicSpline.EllipticAnalytic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Probability.Density
public import Mathlib.Probability.Independence.Basic

import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Topology.Algebra.Module.Cardinality
import TauCeti.MeasureTheory.Measure.PiWithDensity

/-!
# Random Polyharmonic Kansa Collocation and Almost-Sure Nonsingularity

This module develops the probabilistic nonsingularity theory for unsymmetric polyharmonic Kansa
collocation matrices and general random matrices of locally real-analytic functions:

1. **Continuity in the collocation center (`RadialBasis`)**: global continuity in `A` of the
   polyharmonic kernel `A ↦ Φ_ℓ(P, A)`, the normal derivative `A ↦ ⟪∇_z Φ_ℓ(·, A)(Q), ν⟫`, and
   the non-divergence elliptic evaluation `A ↦ ℒ(Φ_ℓ(·, A))(P)` for $\ell \ge 3$ (including across
   the diagonal $A = P, Q$).
2. **Punctured spaces, dense restrictions, and Haar-null zero sets (`RadialBasis`)**: density and
   (path-)connectedness of `Sᶜ` for countable `S` when `1 < Module.rank ℝ E`, preservation of
   linear independence under restriction to a dense subset for continuous functions, Haar nullity
   of singletons and countable sets, and Haar nullity of zero sets of continuous functions
   real-analytic off `S`.
3. **Random analytic matrices (`RadialBasis`)**: almost-sure invertibility and determinant
   nonvanishing of square random matrices `(g i (A j ω))` for independent random centers `A j`
   whose laws are absolutely continuous with respect to an additive Haar measure `μ` (including
   `HasPDF` and `withDensity` corollaries).
4. **Random polyharmonic Kansa collocation (`RadialBasis`)**: the mixed interior/Dirichlet/Neumann
   collocation matrix `polyharmonicKansaMatrix`, almost-sure invertibility (`IsUnit`), probability-1
   determinant nonvanishing, almost-sure unique solvability for arbitrary source/boundary data,
   and global $C^2(\mathbb{R}^d)$ collocation solutions.
5. **Sharpness witnesses (`RadialBasis`)**: explicit counterexamples showing necessity of $d \ge 2$
   (via `max(x, 0)` and `max(-x, 0)` on `ℝ` with independent $\mathrm{Unif}(-1, 1)$ centers,
   giving singular probability $1/2$) and of Lebesgue absolute continuity on `ℝ²` (via both
   line-supported uniform centers and i.i.d.\ two-point discrete centers).

## Main declarations

* `RadialBasis.continuous_polyharmonicKernel_center`,
  `RadialBasis.continuous_normalDeriv_polyharmonicKernel_center`,
  `RadialBasis.continuous_nonDivergenceOp_polyharmonicKernel_center`.
* `RadialBasis.isOpen_isConnected_dense_compl_of_finite`,
  `RadialBasis.linearIndependent_domRestrict_of_dense`,
  `RadialBasis.measure_singleton_eq_zero_of_isAddHaarMeasure`,
  `RadialBasis.measure_eq_zero_of_countable_of_isAddHaarMeasure`,
  `RadialBasis.measure_setOf_eq_zero_of_analyticOnNhd_compl`.
* `RadialBasis.measure_pi_det_eq_zero_of_linearIndependent_analyticOnNhd_compl`,
  `RadialBasis.prob_det_eq_zero_of_linearIndependent_analyticOnNhd_compl`,
  `RadialBasis.ae_isUnit_of_linearIndependent_analyticOnNhd_compl`,
  `RadialBasis.prob_det_ne_zero_of_linearIndependent_analyticOnNhd_compl`,
  `RadialBasis.prob_det_ne_zero_of_linearIndependent_analyticOnNhd_compl_hasPDF`,
  `RadialBasis.prob_det_ne_zero_of_linearIndependent_analyticOnNhd_compl_withDensity`,
  `RadialBasis.hasPDF_and_prob_det_ne_zero_of_withDensity`.
* `RadialBasis.polyharmonicKansaMatrix`,
  `RadialBasis.polyharmonicKansaMatrix_def`,
  `RadialBasis.polyharmonicKansaMatrix_apply_inl`,
  `RadialBasis.polyharmonicKansaMatrix_apply_inr_inl`,
  `RadialBasis.polyharmonicKansaMatrix_apply_inr_inr`,
  `RadialBasis.ae_isUnit_polyharmonicKansaMatrix`,
  `RadialBasis.prob_det_ne_zero_polyharmonicKansaMatrix_eq_one`,
  `RadialBasis.ae_existsUnique_mulVec_polyharmonicKansaMatrix`,
  `RadialBasis.contDiff_sum_polyharmonicKernel`,
  `RadialBasis.kansaInterpolant_collocation_equations`.
* `RadialBasis.sharpness_dim_one_witness`,
  `RadialBasis.sharpness_singular_line_witness`,
  `RadialBasis.sharpness_singular_discrete_witness`.

## References

* Maryam Mohammadi, Alvise Sommariva, Marco Vianello, *Unisolvence of Kansa collocation for
  elliptic equations by polyharmonic splines with random fictitious centers*, arXiv:2410.03279
  (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal InnerProductSpace Matrix

namespace RadialBasis

/-! ### 1. Continuity of Kansa Collocation Functionals in the Center -/

private lemma continuous_polyharmonicDivR {ℓ : ℕ} (hℓ : 3 ≤ ℓ) :
    Continuous (polyharmonicDivR ℓ) := by
  rcases Nat.even_or_odd ℓ with hev | hodd
  · have h4 : 4 ≤ ℓ := by
      rcases hev with ⟨k, rfl⟩
      omega
    have hfun : polyharmonicDivR ℓ =
        fun r : ℝ ↦ r ^ (ℓ - 3) * ((ℓ : ℝ) * (r * Real.log r) + r) := by
      ext r
      rw [polyharmonicDivR_of_even hev, show ℓ - 2 = (ℓ - 3) + 1 by omega, pow_succ]
      ring
    rw [hfun]
    exact (continuous_pow (ℓ - 3)).mul
      ((continuous_const.mul Real.continuous_mul_log).add continuous_id)
  · rw [show polyharmonicDivR ℓ = fun r : ℝ ↦ (ℓ : ℝ) * r ^ (ℓ - 2) from
      funext (polyharmonicDivR_of_odd hodd)]
    exact continuous_const.mul (continuous_pow (ℓ - 2))

private lemma continuous_polyharmonicSecondDiff {ℓ : ℕ} (hℓ : 3 ≤ ℓ) :
    Continuous (polyharmonicSecondDiff ℓ) := by
  rcases Nat.even_or_odd ℓ with hev | hodd
  · have h4 : 4 ≤ ℓ := by
      rcases hev with ⟨k, rfl⟩
      omega
    have hfun : polyharmonicSecondDiff ℓ =
        fun r : ℝ ↦
          r ^ (ℓ - 3) *
            ((ℓ : ℝ) * ((ℓ : ℝ) - 2) * (r * Real.log r) + (2 * (ℓ : ℝ) - 2) * r) := by
      ext r
      rw [polyharmonicSecondDiff_of_even hev, show ℓ - 2 = (ℓ - 3) + 1 by omega, pow_succ]
      ring
    rw [hfun]
    exact (continuous_pow (ℓ - 3)).mul
      ((continuous_const.mul Real.continuous_mul_log).add (continuous_const.mul continuous_id))
  · rw [show polyharmonicSecondDiff ℓ = fun r : ℝ ↦ (ℓ : ℝ) * ((ℓ : ℝ) - 2) * r ^ (ℓ - 2) from
      funext (polyharmonicSecondDiff_of_odd hodd)]
    exact continuous_const.mul (continuous_pow (ℓ - 2))

/-- Global continuity of the polyharmonic kernel `A ↦ polyharmonicKernel ℓ P A` in the center
`A` for every order $\ell \ge 1$. -/
theorem continuous_polyharmonicKernel_center {E : Type*} [NormedAddCommGroup E]
    {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (P : E) :
    Continuous fun A ↦ polyharmonicKernel ℓ P A :=
  (continuous_polyharmonicKernel hℓ).comp₂ continuous_const continuous_id

/-- Global continuity of the directional derivative
`A ↦ ⟪gradient (fun z ↦ polyharmonicKernel ℓ z A) Q, ν⟫_ℝ` in the center `A` for every order
$\ell \ge 3$. -/
theorem continuous_normalDeriv_polyharmonicKernel_center {d ℓ : ℕ} (hℓ : 3 ≤ ℓ)
    (Q ν : EuclideanSpace ℝ (Fin d)) :
    Continuous fun A ↦ ⟪gradient (fun z ↦ polyharmonicKernel ℓ z A) Q, ν⟫_ℝ := by
  have hfun : (fun A ↦ ⟪gradient (fun z ↦ polyharmonicKernel ℓ z A) Q, ν⟫_ℝ) =
      fun A ↦ polyharmonicDivR ℓ ‖Q - A‖ * ⟪Q - A, ν⟫_ℝ := by
    ext A
    rw [gradient_polyharmonicKernel hℓ Q A, real_inner_smul_left]
  rw [hfun]
  have hsub : Continuous fun A : EuclideanSpace ℝ (Fin d) ↦ Q - A :=
    continuous_const.sub continuous_id
  exact ((continuous_polyharmonicDivR hℓ).comp hsub.norm).mul (hsub.inner continuous_const)

/-- Global continuity of the elliptic operator evaluation
`A ↦ TauCeti.PDE.nonDivergenceOp c b ρ (fun z ↦ polyharmonicKernel ℓ z A) P` in the center `A`
for every order $\ell \ge 3$ (without regularity assumptions on `c`, `b`, `ρ`). -/
theorem continuous_nonDivergenceOp_polyharmonicKernel_center {d ℓ : ℕ} (hℓ : 3 ≤ ℓ)
    (c : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ρ : EuclideanSpace ℝ (Fin d) → ℝ) (P : EuclideanSpace ℝ (Fin d)) :
    Continuous fun A ↦
      TauCeti.PDE.nonDivergenceOp c b ρ (fun z ↦ polyharmonicKernel ℓ z A) P := by
  let F : EuclideanSpace ℝ (Fin d) → ℝ := fun A ↦
    polyharmonicSecondDiff ℓ ‖P - A‖ * ‖P - A‖⁻¹ ^ 2 *
        (∑ i, ∑ j, c P i j * (P - A) i * (P - A) j) +
      polyharmonicDivR ℓ ‖P - A‖ * (∑ i, c P i i + ⟪P - A, b P⟫_ℝ) +
      ρ P * polyharmonicKernel ℓ P A
  have hFeq : (fun A ↦ TauCeti.PDE.nonDivergenceOp c b ρ (fun z ↦ polyharmonicKernel ℓ z A) P) =
      F := by
    ext A
    exact nonDivergenceOp_polyharmonicKernel hℓ c b ρ P A
  rw [hFeq, continuous_iff_continuousAt]
  intro A
  by_cases hAP : A = P
  · subst hAP
    have hFA : F A = 0 := by
      simp [F, polyharmonicSecondDiff_zero hℓ, polyharmonicDivR_zero hℓ,
        polyharmonicKernel_self (by omega : 0 < ℓ)]
    rw [ContinuousAt, hFA]
    let Bnd : EuclideanSpace ℝ (Fin d) → ℝ := fun B ↦
      |polyharmonicSecondDiff ℓ ‖A - B‖| * (∑ i, ∑ j, |c A i j|) +
        |polyharmonicDivR ℓ ‖A - B‖| * (|∑ i, c A i i| + ‖A - B‖ * ‖b A‖) +
        |ρ A| * |polyharmonicKernel ℓ A B|
    have hsub : Continuous fun B : EuclideanSpace ℝ (Fin d) ↦ A - B :=
      continuous_const.sub continuous_id
    have hBnd_cont : Continuous Bnd := by
      refine ((((continuous_polyharmonicSecondDiff hℓ).comp hsub.norm).abs.mul
          continuous_const).add
        (((continuous_polyharmonicDivR hℓ).comp hsub.norm).abs.mul
          (continuous_const.add (hsub.norm.mul continuous_const)))).add ?_
      exact continuous_const.mul (continuous_polyharmonicKernel_center (by omega) A).abs
    have hBnd0 : Bnd A = 0 := by
      simp [Bnd, polyharmonicSecondDiff_zero hℓ, polyharmonicDivR_zero hℓ,
        polyharmonicKernel_self (by omega : 0 < ℓ)]
    have hBnd_tend : Tendsto Bnd (𝓝 A) (𝓝 0) := by
      rw [← hBnd0]
      exact hBnd_cont.continuousAt.tendsto
    refine squeeze_zero_norm (fun B ↦ ?_) hBnd_tend
    rw [Real.norm_eq_abs]
    by_cases hBA : B = A
    · subst hBA
      rw [hFA, abs_zero, hBnd0]
    · have hrpos : 0 < ‖A - B‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hBA))
      have hcoord : ∀ i : Fin d, |(A - B) i| ≤ ‖A - B‖ := fun i ↦ by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (A - B) i
      have hquad : |∑ i, ∑ j, c A i j * (A - B) i * (A - B) j| ≤
          (∑ i, ∑ j, |c A i j|) * ‖A - B‖ ^ 2 := by
        calc
          |∑ i, ∑ j, c A i j * (A - B) i * (A - B) j|
              ≤ ∑ i, |∑ j, c A i j * (A - B) i * (A - B) j| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ i, ∑ j, |c A i j * (A - B) i * (A - B) j| :=
              Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ i, ∑ j, |c A i j| * ‖A - B‖ ^ 2 := by
              refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
              rw [abs_mul, abs_mul, sq, ← mul_assoc]
              exact mul_le_mul (mul_le_mul_of_nonneg_left (hcoord i) (abs_nonneg _)) (hcoord j)
                (abs_nonneg _) (by positivity)
          _ = (∑ i, ∑ j, |c A i j|) * ‖A - B‖ ^ 2 := by
              simp_rw [← Finset.sum_mul]
      have ht1 :
          |polyharmonicSecondDiff ℓ ‖A - B‖ * ‖A - B‖⁻¹ ^ 2 *
              (∑ i, ∑ j, c A i j * (A - B) i * (A - B) j)| ≤
            |polyharmonicSecondDiff ℓ ‖A - B‖| * (∑ i, ∑ j, |c A i j|) := by
        rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg ‖A - B‖⁻¹)]
        calc
          |polyharmonicSecondDiff ℓ ‖A - B‖| * ‖A - B‖⁻¹ ^ 2 *
              |∑ i, ∑ j, c A i j * (A - B) i * (A - B) j|
              ≤ |polyharmonicSecondDiff ℓ ‖A - B‖| * ‖A - B‖⁻¹ ^ 2 *
                  ((∑ i, ∑ j, |c A i j|) * ‖A - B‖ ^ 2) := by gcongr
          _ = |polyharmonicSecondDiff ℓ ‖A - B‖| * (∑ i, ∑ j, |c A i j|) *
                (‖A - B‖⁻¹ ^ 2 * ‖A - B‖ ^ 2) := by ring
          _ = |polyharmonicSecondDiff ℓ ‖A - B‖| * (∑ i, ∑ j, |c A i j|) := by
                field_simp [hrpos.ne']
      have ht2 :
          |polyharmonicDivR ℓ ‖A - B‖ * (∑ i, c A i i + ⟪A - B, b A⟫_ℝ)| ≤
            |polyharmonicDivR ℓ ‖A - B‖| * (|∑ i, c A i i| + ‖A - B‖ * ‖b A‖) := by
        rw [abs_mul]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        refine (abs_add_le _ _).trans ?_
        gcongr
        exact abs_real_inner_le_norm (A - B) (b A)
      have ht3 : |ρ A * polyharmonicKernel ℓ A B| = |ρ A| * |polyharmonicKernel ℓ A B| :=
        abs_mul _ _
      calc
        |F B| ≤ |polyharmonicSecondDiff ℓ ‖A - B‖ * ‖A - B‖⁻¹ ^ 2 *
                    (∑ i, ∑ j, c A i j * (A - B) i * (A - B) j) +
                  polyharmonicDivR ℓ ‖A - B‖ * (∑ i, c A i i + ⟪A - B, b A⟫_ℝ)| +
                |ρ A * polyharmonicKernel ℓ A B| := abs_add_le _ _
        _ ≤ (|polyharmonicSecondDiff ℓ ‖A - B‖ * ‖A - B‖⁻¹ ^ 2 *
                (∑ i, ∑ j, c A i j * (A - B) i * (A - B) j)| +
              |polyharmonicDivR ℓ ‖A - B‖ * (∑ i, c A i i + ⟪A - B, b A⟫_ℝ)|) +
            |ρ A * polyharmonicKernel ℓ A B| := by
            gcongr
            exact abs_add_le _ _
        _ ≤ Bnd B := by
            rw [ht3]
            exact add_le_add (add_le_add ht1 ht2) le_rfl
  · have hsub : ContinuousAt (fun B : EuclideanSpace ℝ (Fin d) ↦ P - B) A :=
      continuousAt_const.sub continuousAt_id
    have hnorm : ContinuousAt (fun B : EuclideanSpace ℝ (Fin d) ↦ ‖P - B‖) A := hsub.norm
    have hPA : ‖P - A‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr (Ne.symm hAP))
    have hinv : ContinuousAt (fun B : EuclideanSpace ℝ (Fin d) ↦ ‖P - B‖⁻¹ ^ 2) A :=
      (hnorm.inv₀ hPA).pow 2
    have hquad_cont : Continuous
        (fun B : EuclideanSpace ℝ (Fin d) ↦ ∑ i, ∑ j, c P i j * (P - B) i * (P - B) j) := by
      refine continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦ ?_
      have hsubc : Continuous fun B : EuclideanSpace ℝ (Fin d) ↦ P - B :=
        continuous_const.sub continuous_id
      have hcoord : Continuous fun B : EuclideanSpace ℝ (Fin d) ↦ (P - B) i :=
        (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).comp hsubc
      have hcoordj : Continuous fun B : EuclideanSpace ℝ (Fin d) ↦ (P - B) j :=
        (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) j).comp hsubc
      exact (continuous_const.mul hcoord).mul hcoordj
    have ht1 : ContinuousAt (fun B : EuclideanSpace ℝ (Fin d) ↦
        polyharmonicSecondDiff ℓ ‖P - B‖ * ‖P - B‖⁻¹ ^ 2 *
          (∑ i, ∑ j, c P i j * (P - B) i * (P - B) j)) A :=
      (((continuous_polyharmonicSecondDiff hℓ).continuousAt.comp hnorm).mul hinv).mul
        hquad_cont.continuousAt
    have ht2 : ContinuousAt (fun B : EuclideanSpace ℝ (Fin d) ↦
        polyharmonicDivR ℓ ‖P - B‖ * (∑ i, c P i i + ⟪P - B, b P⟫_ℝ)) A :=
      ((continuous_polyharmonicDivR hℓ).continuousAt.comp hnorm).mul
        (continuousAt_const.add (hsub.inner continuousAt_const))
    have ht3 : ContinuousAt (fun B : EuclideanSpace ℝ (Fin d) ↦
        ρ P * polyharmonicKernel ℓ P B) A :=
      continuousAt_const.mul (continuous_polyharmonicKernel_center (by omega) P).continuousAt
    exact (ht1.add ht2).add ht3

/-! ### 2. Punctured Spaces, Dense Restrictions, and Haar-Null Zero Sets -/

/-- In a real normed space of dimension `> 1`, the complement of any finite set is nonempty, open,
dense, path-connected, and connected. -/
theorem isOpen_isConnected_dense_compl_of_finite {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (hrank : 1 < Module.rank ℝ E) {S : Set E} (hS : S.Finite) :
    Sᶜ.Nonempty ∧ IsOpen Sᶜ ∧ Dense Sᶜ ∧ IsPathConnected Sᶜ ∧ IsConnected Sᶜ := by
  have : Nontrivial E := (rank_pos_iff_nontrivial (R := ℝ)).1 (zero_lt_one.trans hrank)
  have hpc : IsPathConnected Sᶜ := hS.countable.isPathConnected_compl_of_one_lt_rank hrank
  exact ⟨hpc.nonempty, hS.isClosed.isOpen_compl, hS.countable.dense_compl ℝ, hpc, hpc.isConnected⟩

/-- Linear independence of continuous real-valued functions is preserved under restriction to any
dense subset. -/
theorem linearIndependent_domRestrict_of_dense {E ι : Type*} [TopologicalSpace E]
    {U : Set E} (hU : Dense U) {g : ι → E → ℝ} (hg : ∀ i, Continuous (g i))
    (hli : LinearIndependent ℝ g) :
    LinearIndependent ℝ (fun i ↦ U.domRestrict (g i)) := by
  classical
  rw [linearIndependent_iff'] at hli ⊢
  intro s c hc i hi
  let F : E → ℝ := fun x ↦ ∑ j ∈ s, c j * g j x
  have hF_cont : Continuous F :=
    continuous_finsetSum s fun j _ ↦ continuous_const.mul (hg j)
  have hF_eq : F = 0 := by
    refine Continuous.ext_on hU hF_cont continuous_const fun x hx ↦ ?_
    have hval := congrFun hc ⟨x, hx⟩
    simpa [F, Set.domRestrict_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hval
  have hc0 : ∑ j ∈ s, c j • g j = 0 := by
    ext x
    have := congrFun hF_eq x
    simpa [F, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using this
  exact hli s c hc0 i hi

/-- Every singleton has measure zero under an additive Haar measure on a nontrivial
finite-dimensional real normed space. -/
theorem measure_singleton_eq_zero_of_isAddHaarMeasure {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] (x₀ : E) :
    μ {x₀} = 0 := by
  let f : E → E := fun x ↦ x - x₀
  have hf : AnalyticOnNhd ℝ f Set.univ := fun x _ ↦ analyticAt_id.sub analyticAt_const
  obtain ⟨y, hy⟩ := exists_ne x₀
  have hne : ∃ x ∈ (Set.univ : Set E), f x ≠ 0 := ⟨y, mem_univ _, sub_ne_zero.mpr hy⟩
  have hset : {x ∈ (Set.univ : Set E) | f x = 0} = {x₀} := by
    ext x
    simp [f, sub_eq_zero]
  have hzero := hf.measure_setOf_eq_zero (μ := μ) isPreconnected_univ hne
  rwa [hset] at hzero

/-- Every countable set has measure zero under an additive Haar measure on a nontrivial
finite-dimensional real normed space. -/
theorem measure_eq_zero_of_countable_of_isAddHaarMeasure {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    {S : Set E} (hS : S.Countable) :
    μ S = 0 := by
  have : NullSingletonClass μ := ⟨measure_singleton_eq_zero_of_isAddHaarMeasure⟩
  exact hS.measure_zero μ

/-- If `f : E → ℝ` is real-analytic on the complement of a countable set `S` in a real normed
space of dimension `> 1` and does not vanish identically on `Sᶜ`, then its full zero set
`{x : E | f x = 0}` has measure zero under any additive Haar measure `μ`. -/
theorem measure_setOf_eq_zero_of_analyticOnNhd_compl {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddHaarMeasure] (hrank : 1 < Module.rank ℝ E)
    {S : Set E} (hS : S.Countable) {f : E → ℝ} (hf_an : AnalyticOnNhd ℝ f Sᶜ)
    (hf_ne : ∃ x ∈ Sᶜ, f x ≠ 0) :
    μ {x : E | f x = 0} = 0 := by
  have : Nontrivial E := (rank_pos_iff_nontrivial (R := ℝ)).1 (zero_lt_one.trans hrank)
  have hconn : IsPreconnected Sᶜ := (hS.isConnected_compl_of_one_lt_rank hrank).isPreconnected
  have hnullU : μ {x ∈ Sᶜ | f x = 0} = 0 := hf_an.measure_setOf_eq_zero hconn hf_ne
  have hnullS : μ S = 0 := measure_eq_zero_of_countable_of_isAddHaarMeasure hS
  have hsub : {x : E | f x = 0} ⊆ {x ∈ Sᶜ | f x = 0} ∪ S := fun x hx ↦ by
    by_cases hxS : x ∈ S
    · exact Or.inr hxS
    · exact Or.inl ⟨hxS, hx⟩
  exact measure_mono_null hsub (measure_union_null hnullU hnullS)

/-! ### 3. Random Matrices of Locally Analytic Functions -/

private lemma measurableSet_det_eq_zero {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] {n : ℕ} {g : Fin n → E → ℝ}
    (hg_cont : ∀ i, Continuous (g i)) :
    MeasurableSet {a : Fin n → E | (Matrix.of fun i j ↦ g i (a j)).det = 0} := by
  have hcont : Continuous fun a : Fin n → E ↦ (Matrix.of fun i j ↦ g i (a j)).det := by
    refine Continuous.matrix_det ?_
    refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
    exact (hg_cont i).comp (continuous_apply j)
  exact (isClosed_singleton.preimage hcont).measurableSet

/-- **Product Haar-nullity of the singular locus**: if `1 < Module.rank ℝ E`, `S ⊆ E` is
countable, and `g : Fin n → E → ℝ` consists of linearly independent continuous functions that are
real-analytic on `Sᶜ`, then the singular locus `{a | det (g i (a j)) = 0}` has zero product
Haar measure. -/
theorem measure_pi_det_eq_zero_of_linearIndependent_analyticOnNhd_compl
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    (hrank : 1 < Module.rank ℝ E) {n : ℕ} {S : Set E} (hS : S.Countable) :
    ∀ {g : Fin n → E → ℝ}, (∀ i, Continuous (g i)) → (∀ i, AnalyticOnNhd ℝ (g i) Sᶜ) →
      LinearIndependent ℝ g →
      (Measure.pi fun _ : Fin n ↦ μ)
        {a : Fin n → E | (Matrix.of fun i j ↦ g i (a j)).det = 0} = 0 := by
  have hnt : Nontrivial E := (rank_pos_iff_nontrivial (R := ℝ)).1 (zero_lt_one.trans hrank)
  induction n with
  | zero =>
    intro g _ _ _
    have hemp : {a : Fin 0 → E | (Matrix.of fun i j ↦ g i (a j)).det = 0} = ∅ := by
      ext a
      simp [Matrix.det_fin_zero]
    rw [hemp, measure_empty]
  | succ n ih =>
    intro g hg_cont hg_an hg_li
    let ν : Measure (Fin n → E) := Measure.pi fun _ : Fin n ↦ μ
    let Z : Set (Fin (n + 1) → E) :=
      {a : Fin (n + 1) → E | (Matrix.of fun i j ↦ g i (a j)).det = 0}
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ E) (Fin.last n)
    let Z' : Set (E × (Fin n → E)) := e.symm ⁻¹' Z
    have hZ_meas : MeasurableSet Z := measurableSet_det_eq_zero hg_cont
    have hZ'_meas : MeasurableSet Z' := hZ_meas.preimage e.symm.measurable
    have hmp : MeasurePreserving e (Measure.pi fun _ : Fin (n + 1) ↦ μ) (μ.prod ν) :=
      measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ μ) (Fin.last n)
    have hvol_eq : (Measure.pi fun _ : Fin (n + 1) ↦ μ) Z = (μ.prod ν) Z' := by
      have hpre : e ⁻¹' Z' = Z := by
        ext a
        simp [Z', e]
      rw [← hpre, hmp.measure_preimage_emb e.measurableEmbedding]
    let g' : Fin n → E → ℝ := fun i ↦ g i.castSucc
    have hg'_li : LinearIndependent ℝ g' := hg_li.comp Fin.castSucc (Fin.castSucc_injective n)
    have hZ_sub : ν {a' : Fin n → E | (Matrix.of fun r s ↦ g' r (a' s)).det = 0} = 0 :=
      ih (fun i ↦ hg_cont i.castSucc) (fun i ↦ hg_an i.castSucc) hg'_li
    have hae_nonz : ∀ᵐ a' ∂ν, (Matrix.of fun r s ↦ g' r (a' s)).det ≠ 0 := by
      rw [ae_iff]
      simpa using hZ_sub
    have hdense : Dense Sᶜ := hS.dense_compl ℝ
    have hli_res : LinearIndependent ℝ (fun i ↦ Sᶜ.domRestrict (g i)) :=
      linearIndependent_domRestrict_of_dense hdense hg_cont hg_li
    have hae_slice : ∀ᵐ a' ∂ν, μ ((fun x : E ↦ (x, a')) ⁻¹' Z') = 0 := by
      filter_upwards [hae_nonz] with a' ha'
      let c : Fin (n + 1) → ℝ := fun i ↦
        (-1 : ℝ) ^ ((i : ℕ) + n) * (Matrix.of fun r s ↦ g (i.succAbove r) (a' s)).det
      let F : E → ℝ := fun x ↦ ∑ i : Fin (n + 1), c i * g i x
      have hslice_eq : (fun x : E ↦ (x, a')) ⁻¹' Z' = {x : E | F x = 0} := by
        ext x
        simp only [mem_preimage, Z', Z, mem_ofPred_eq]
        have hdet : (Matrix.of fun i j ↦ g i (e.symm (x, a') j)).det = F x := by
          rw [Matrix.det_succ_column _ (Fin.last n)]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hsub :
              (Matrix.of fun r s ↦ g r (e.symm (x, a') s)).submatrix i.succAbove
                (Fin.last n).succAbove =
              Matrix.of fun r s ↦ g (i.succAbove r) (a' s) := by
            ext r s
            simp only [Matrix.submatrix_apply, Matrix.of_apply, e,
              MeasurableEquiv.piFinSuccAbove_symm_apply]
            change g (i.succAbove r)
              ((Fin.last n).insertNth (α := fun _ ↦ E) x a' ((Fin.last n).succAbove s)) =
              g (i.succAbove r) (a' s)
            rw [Fin.insertNth_apply_succAbove]
          have hlast_eq : e.symm (x, a') (Fin.last n) = x := by
            simp only [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
            exact Fin.insertNth_apply_same (α := fun _ ↦ E) (Fin.last n) x a'
          simp only [Matrix.of_apply, hlast_eq, hsub, c, Fin.val_last]
          ring
        rw [hdet]
      rw [hslice_eq]
      have hF_an : AnalyticOnNhd ℝ F Sᶜ := fun x hx ↦
        Finset.analyticAt_fun_sum Finset.univ fun i _ ↦ analyticAt_const.mul (hg_an i x hx)
      have hc_last : c (Fin.last n) ≠ 0 := by
        have hsign : (-1 : ℝ) ^ ((Fin.last n : ℕ) + n) = 1 := by
          simp [Fin.val_last, ← two_mul, pow_mul]
        have hmat : (Matrix.of fun r s ↦ g ((Fin.last n).succAbove r) (a' s)) =
            Matrix.of fun r s ↦ g' r (a' s) := by
          ext r s
          simp [g', Fin.succAbove_last]
        simpa [c, hsign, hmat] using ha'
      have hF_ne : ∃ x ∈ Sᶜ, F x ≠ 0 := by
        by_contra hvan
        push Not at hvan
        have hcomb : ∑ i : Fin (n + 1), c i • Sᶜ.domRestrict (g i) = 0 := by
          ext ⟨x, hx⟩
          simpa [F, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Set.domRestrict_apply]
            using hvan x hx
        exact hc_last ((linearIndependent_iff'.mp hli_res) Finset.univ c hcomb
          (Fin.last n) (Finset.mem_univ _))
      exact measure_setOf_eq_zero_of_analyticOnNhd_compl hrank hS hF_an hF_ne
    rw [hvol_eq, Measure.prod_apply_symm hZ'_meas]
    simpa using lintegral_congr_ae hae_slice

/-- **Almost-sure nonsingularity (null singular event)**: for independent random centers
`A : Fin n → Ω → E` whose laws are absolutely continuous with respect to an additive Haar measure
`μ` (`1 < Module.rank ℝ E`), and linearly independent continuous functions `g : Fin n → E → ℝ`
real-analytic off a countable set `S`, the determinant vanishes with probability `0`. -/
theorem prob_det_eq_zero_of_linearIndependent_analyticOnNhd_compl
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    (hrank : 1 < Module.rank ℝ E) {n : ℕ} {S : Set E} (hS : S.Countable)
    {g : Fin n → E → ℝ} (hg_cont : ∀ i, Continuous (g i))
    (hg_an : ∀ i, AnalyticOnNhd ℝ (g i) Sᶜ) (hg_li : LinearIndependent ℝ g)
    {Ω : Type*} [MeasurableSpace Ω] {ℙ : Measure Ω}
    {A : Fin n → Ω → E} (hA : ∀ j, AEMeasurable (A j) ℙ)
    (hIndep : ProbabilityTheory.iIndepFun A ℙ)
    (hac : ∀ j, ℙ.map (A j) ≪ μ) :
    ℙ {ω : Ω | (Matrix.of fun i j ↦ g i (A j ω)).det = 0} = 0 := by
  have : IsProbabilityMeasure ℙ := hIndep.isProbabilityMeasure
  have (j : Fin n) : SigmaFinite (ℙ.map (A j)) :=
    have : IsProbabilityMeasure (ℙ.map (A j)) := inferInstance
    inferInstance
  let Z : Set (Fin n → E) := {a : Fin n → E | (Matrix.of fun i j ↦ g i (a j)).det = 0}
  have hZ_meas : MeasurableSet Z := measurableSet_det_eq_zero hg_cont
  have hZ_null : (Measure.pi fun _ : Fin n ↦ μ) Z = 0 :=
    measure_pi_det_eq_zero_of_linearIndependent_analyticOnNhd_compl
      hrank hS hg_cont hg_an hg_li
  have hpi_ac : (Measure.pi fun j : Fin n ↦ ℙ.map (A j)) ≪ Measure.pi fun _ : Fin n ↦ μ :=
    Measure.AbsolutelyContinuous.pi hac
  have hmap_eq : ℙ.map (fun ω j ↦ A j ω) = Measure.pi fun j : Fin n ↦ ℙ.map (A j) :=
    hIndep.map_fun_eq_pi_map hA
  have hmap_null : (ℙ.map (fun ω j ↦ A j ω)) Z = 0 := by
    rw [hmap_eq]
    exact hpi_ac hZ_null
  have hA_pi : AEMeasurable (fun ω j ↦ A j ω) ℙ := aemeasurable_pi_iff.mpr hA
  simpa [Z, Measure.map_apply_of_aemeasurable hA_pi hZ_meas, Set.preimage] using hmap_null

/-- **Almost-sure invertibility of random analytic matrices**: under the hypotheses of
`prob_det_eq_zero_of_linearIndependent_analyticOnNhd_compl`, the matrix `(g i (A j ω))` is
almost surely a unit in `Matrix (Fin n) (Fin n) ℝ`. -/
theorem ae_isUnit_of_linearIndependent_analyticOnNhd_compl
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    (hrank : 1 < Module.rank ℝ E) {n : ℕ} {S : Set E} (hS : S.Countable)
    {g : Fin n → E → ℝ} (hg_cont : ∀ i, Continuous (g i))
    (hg_an : ∀ i, AnalyticOnNhd ℝ (g i) Sᶜ) (hg_li : LinearIndependent ℝ g)
    {Ω : Type*} [MeasurableSpace Ω] {ℙ : Measure Ω}
    {A : Fin n → Ω → E} (hA : ∀ j, AEMeasurable (A j) ℙ)
    (hIndep : ProbabilityTheory.iIndepFun A ℙ)
    (hac : ∀ j, ℙ.map (A j) ≪ μ) :
    ∀ᵐ ω ∂ℙ, IsUnit (Matrix.of fun i j ↦ g i (A j ω)) := by
  have hae : ∀ᵐ ω ∂ℙ, (Matrix.of fun i j ↦ g i (A j ω)).det ≠ 0 := by
    rw [ae_iff]
    simpa using prob_det_eq_zero_of_linearIndependent_analyticOnNhd_compl
      hrank hS hg_cont hg_an hg_li hA hIndep hac
  filter_upwards [hae] with ω hω
  exact (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hω)

/-- **Probability-1 nonsingularity of random analytic matrices**: under the hypotheses of
`prob_det_eq_zero_of_linearIndependent_analyticOnNhd_compl`, the nonsingular event
`{ω | det (g i (A j ω)) ≠ 0}` has probability `1`. -/
theorem prob_det_ne_zero_of_linearIndependent_analyticOnNhd_compl
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    (hrank : 1 < Module.rank ℝ E) {n : ℕ} {S : Set E} (hS : S.Countable)
    {g : Fin n → E → ℝ} (hg_cont : ∀ i, Continuous (g i))
    (hg_an : ∀ i, AnalyticOnNhd ℝ (g i) Sᶜ) (hg_li : LinearIndependent ℝ g)
    {Ω : Type*} [MeasurableSpace Ω] {ℙ : Measure Ω}
    {A : Fin n → Ω → E} (hA : ∀ j, AEMeasurable (A j) ℙ)
    (hIndep : ProbabilityTheory.iIndepFun A ℙ)
    (hac : ∀ j, ℙ.map (A j) ≪ μ) :
    ℙ {ω : Ω | (Matrix.of fun i j ↦ g i (A j ω)).det ≠ 0} = 1 := by
  have : IsProbabilityMeasure ℙ := hIndep.isProbabilityMeasure
  have hzero : ℙ {ω : Ω | (Matrix.of fun i j ↦ g i (A j ω)).det = 0} = 0 :=
    prob_det_eq_zero_of_linearIndependent_analyticOnNhd_compl
      hrank hS hg_cont hg_an hg_li hA hIndep hac
  refine le_antisymm ((measure_mono (subset_univ _)).trans measure_univ.le) ?_
  have huniv : (Set.univ : Set Ω) ⊆
      {ω : Ω | (Matrix.of fun i j ↦ g i (A j ω)).det ≠ 0} ∪
        {ω : Ω | (Matrix.of fun i j ↦ g i (A j ω)).det = 0} := fun ω _ ↦ by
    simpa [ne_eq] using em' ((Matrix.of fun i j ↦ g i (A j ω)).det = 0)
  calc
    (1 : ℝ≥0∞) = ℙ Set.univ := measure_univ.symm
    _ ≤ ℙ ({ω : Ω | (Matrix.of fun i j ↦ g i (A j ω)).det ≠ 0} ∪
          {ω : Ω | (Matrix.of fun i j ↦ g i (A j ω)).det = 0}) := measure_mono huniv
    _ ≤ ℙ {ω : Ω | (Matrix.of fun i j ↦ g i (A j ω)).det ≠ 0} +
          ℙ {ω : Ω | (Matrix.of fun i j ↦ g i (A j ω)).det = 0} := measure_union_le _ _
    _ = ℙ {ω : Ω | (Matrix.of fun i j ↦ g i (A j ω)).det ≠ 0} := by rw [hzero, add_zero]

/-- **Probability-1 nonsingularity under `HasPDF`**: specialization of
`prob_det_ne_zero_of_linearIndependent_analyticOnNhd_compl` when each independent center `A j`
admits a probability density function with respect to `μ`. -/
theorem prob_det_ne_zero_of_linearIndependent_analyticOnNhd_compl_hasPDF
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    (hrank : 1 < Module.rank ℝ E) {n : ℕ} {S : Set E} (hS : S.Countable)
    {g : Fin n → E → ℝ} (hg_cont : ∀ i, Continuous (g i))
    (hg_an : ∀ i, AnalyticOnNhd ℝ (g i) Sᶜ) (hg_li : LinearIndependent ℝ g)
    {Ω : Type*} [MeasurableSpace Ω] {ℙ : Measure Ω}
    {A : Fin n → Ω → E} [∀ j, HasPDF (A j) ℙ μ]
    (hIndep : ProbabilityTheory.iIndepFun A ℙ) :
    ℙ {ω : Ω | (Matrix.of fun i j ↦ g i (A j ω)).det ≠ 0} = 1 :=
  prob_det_ne_zero_of_linearIndependent_analyticOnNhd_compl
    hrank hS hg_cont hg_an hg_li
    (fun j ↦ HasPDF.aemeasurable (A j) ℙ μ) hIndep
    (fun j ↦ HasPDF.absolutelyContinuous (X := A j) (ℙ := ℙ) (μ := μ))

/-- **Probability-1 nonsingularity for `withDensity` laws**: specialization of
`prob_det_ne_zero_of_linearIndependent_analyticOnNhd_compl` when each `ℙ.map (A j)` equals
`μ.withDensity (fun x ↦ ENNReal.ofReal (σ j x))`. -/
theorem prob_det_ne_zero_of_linearIndependent_analyticOnNhd_compl_withDensity
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    (hrank : 1 < Module.rank ℝ E) {n : ℕ} {S : Set E} (hS : S.Countable)
    {g : Fin n → E → ℝ} (hg_cont : ∀ i, Continuous (g i))
    (hg_an : ∀ i, AnalyticOnNhd ℝ (g i) Sᶜ) (hg_li : LinearIndependent ℝ g)
    {Ω : Type*} [MeasurableSpace Ω] {ℙ : Measure Ω}
    {A : Fin n → Ω → E} (hA : ∀ j, AEMeasurable (A j) ℙ)
    (hIndep : ProbabilityTheory.iIndepFun A ℙ)
    (σ : Fin n → E → ℝ)
    (hmap : ∀ j, ℙ.map (A j) = μ.withDensity fun x ↦ ENNReal.ofReal (σ j x)) :
    ℙ {ω : Ω | (Matrix.of fun i j ↦ g i (A j ω)).det ≠ 0} = 1 :=
  prob_det_ne_zero_of_linearIndependent_analyticOnNhd_compl
    hrank hS hg_cont hg_an hg_li hA hIndep
    (fun j ↦ (hmap j).symm ▸ withDensity_absolutelyContinuous μ _)

/-- **PDF characterization and probability-1 nonsingularity for nonnegative measurable densities**:
if each `ℙ.map (A j)` has measurable nonnegative density `σ j` with respect to `μ`, then each
`A j` satisfies `HasPDF (A j) ℙ μ`, recovers `σ j` almost everywhere as `(pdf (A j) ℙ μ ·).toReal`,
and `(g i (A j ω))` is nonsingular with probability `1`. -/
theorem hasPDF_and_prob_det_ne_zero_of_withDensity
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    (hrank : 1 < Module.rank ℝ E) {n : ℕ} {S : Set E} (hS : S.Countable)
    {g : Fin n → E → ℝ} (hg_cont : ∀ i, Continuous (g i))
    (hg_an : ∀ i, AnalyticOnNhd ℝ (g i) Sᶜ) (hg_li : LinearIndependent ℝ g)
    {Ω : Type*} [MeasurableSpace Ω] {ℙ : Measure Ω}
    {A : Fin n → Ω → E} (hA : ∀ j, AEMeasurable (A j) ℙ)
    (hIndep : ProbabilityTheory.iIndepFun A ℙ)
    (σ : Fin n → E → ℝ) (hσ_meas : ∀ j, Measurable (σ j))
    (hσ_nonneg : ∀ j x, 0 ≤ σ j x)
    (hmap : ∀ j, ℙ.map (A j) = μ.withDensity fun x ↦ ENNReal.ofReal (σ j x)) :
    (∀ j, HasPDF (A j) ℙ μ) ∧
      (∀ j, (fun x ↦ (pdf (A j) ℙ μ x).toReal) =ᵐ[μ] σ j) ∧
      ℙ {ω : Ω | (Matrix.of fun i j ↦ g i (A j ω)).det ≠ 0} = 1 := by
  have : IsProbabilityMeasure ℙ := hIndep.isProbabilityMeasure
  have hpdf : ∀ j, HasPDF (A j) ℙ μ := fun j ↦
    hasPDF_of_map_eq_withDensity (hA j) (fun x ↦ ENNReal.ofReal (σ j x))
      (ENNReal.measurable_ofReal.comp (hσ_meas j)).aemeasurable (hmap j)
  refine ⟨hpdf, fun j ↦ ?_, ?_⟩
  · have h_ae : pdf (A j) ℙ μ =ᵐ[μ] fun x ↦ ENNReal.ofReal (σ j x) := by
      have := hpdf j
      exact (pdf.eq_of_map_eq_withDensity (fun x ↦ ENNReal.ofReal (σ j x))
        (ENNReal.measurable_ofReal.comp (hσ_meas j)).aemeasurable).mp (hmap j)
    filter_upwards [h_ae] with x hx
    rw [hx, ENNReal.toReal_ofReal (hσ_nonneg j x)]
  · exact prob_det_ne_zero_of_linearIndependent_analyticOnNhd_compl_hasPDF (A := A) (μ := μ)
      hrank hS hg_cont hg_an hg_li hIndep

/-! ### 4. Polyharmonic Kansa Collocation Matrices and Almost-Sure Unique Solvability -/

/-- The mixed interior/Dirichlet/Neumann polyharmonic Kansa collocation matrix
`K(A)` evaluated at centers `A : ιI ⊕ (ιD ⊕ ιN) → EuclideanSpace ℝ (Fin d)`. -/
noncomputable def polyharmonicKansaMatrix (d ℓ : ℕ) {ιI ιD ιN : Type*}
    (c : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ρ : EuclideanSpace ℝ (Fin d) → ℝ)
    (pI : ιI → EuclideanSpace ℝ (Fin d))
    (pD : ιD → EuclideanSpace ℝ (Fin d))
    (pN : ιN → EuclideanSpace ℝ (Fin d))
    (ν : ιN → EuclideanSpace ℝ (Fin d))
    (A : ιI ⊕ (ιD ⊕ ιN) → EuclideanSpace ℝ (Fin d)) :
    Matrix (ιI ⊕ (ιD ⊕ ιN)) (ιI ⊕ (ιD ⊕ ιN)) ℝ :=
  Matrix.of fun row col ↦
    Sum.elim
      (fun i x ↦ TauCeti.PDE.nonDivergenceOp c b ρ (fun z ↦ polyharmonicKernel ℓ z x) (pI i))
      (Sum.elim
        (fun j x ↦ polyharmonicKernel ℓ (pD j) x)
        (fun k x ↦ ⟪gradient (fun z ↦ polyharmonicKernel ℓ z x) (pN k), ν k⟫_ℝ))
      row (A col)

/-- Definitional formula for `RadialBasis.polyharmonicKansaMatrix`. -/
theorem polyharmonicKansaMatrix_def (d ℓ : ℕ) {ιI ιD ιN : Type*}
    (c : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ρ : EuclideanSpace ℝ (Fin d) → ℝ)
    (pI : ιI → EuclideanSpace ℝ (Fin d))
    (pD : ιD → EuclideanSpace ℝ (Fin d))
    (pN : ιN → EuclideanSpace ℝ (Fin d))
    (ν : ιN → EuclideanSpace ℝ (Fin d))
    (A : ιI ⊕ (ιD ⊕ ιN) → EuclideanSpace ℝ (Fin d)) :
    polyharmonicKansaMatrix d ℓ c b ρ pI pD pN ν A =
      Matrix.of fun row col ↦
        Sum.elim
          (fun i x ↦ TauCeti.PDE.nonDivergenceOp c b ρ (fun z ↦ polyharmonicKernel ℓ z x) (pI i))
          (Sum.elim
            (fun j x ↦ polyharmonicKernel ℓ (pD j) x)
            (fun k x ↦ ⟪gradient (fun z ↦ polyharmonicKernel ℓ z x) (pN k), ν k⟫_ℝ))
          row (A col) :=
  rfl

/-- Interior row evaluation of `RadialBasis.polyharmonicKansaMatrix`. -/
@[simp, grind =]
theorem polyharmonicKansaMatrix_apply_inl (d ℓ : ℕ) {ιI ιD ιN : Type*}
    (c : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ρ : EuclideanSpace ℝ (Fin d) → ℝ)
    (pI : ιI → EuclideanSpace ℝ (Fin d))
    (pD : ιD → EuclideanSpace ℝ (Fin d))
    (pN : ιN → EuclideanSpace ℝ (Fin d))
    (ν : ιN → EuclideanSpace ℝ (Fin d))
    (A : ιI ⊕ (ιD ⊕ ιN) → EuclideanSpace ℝ (Fin d))
    (i : ιI) (col : ιI ⊕ (ιD ⊕ ιN)) :
    polyharmonicKansaMatrix d ℓ c b ρ pI pD pN ν A (Sum.inl i) col =
      TauCeti.PDE.nonDivergenceOp c b ρ (fun z ↦ polyharmonicKernel ℓ z (A col)) (pI i) :=
  rfl

/-- Dirichlet boundary row evaluation of `RadialBasis.polyharmonicKansaMatrix`. -/
@[simp, grind =]
theorem polyharmonicKansaMatrix_apply_inr_inl (d ℓ : ℕ) {ιI ιD ιN : Type*}
    (c : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ρ : EuclideanSpace ℝ (Fin d) → ℝ)
    (pI : ιI → EuclideanSpace ℝ (Fin d))
    (pD : ιD → EuclideanSpace ℝ (Fin d))
    (pN : ιN → EuclideanSpace ℝ (Fin d))
    (ν : ιN → EuclideanSpace ℝ (Fin d))
    (A : ιI ⊕ (ιD ⊕ ιN) → EuclideanSpace ℝ (Fin d))
    (j : ιD) (col : ιI ⊕ (ιD ⊕ ιN)) :
    polyharmonicKansaMatrix d ℓ c b ρ pI pD pN ν A (Sum.inr (Sum.inl j)) col =
      polyharmonicKernel ℓ (pD j) (A col) :=
  rfl

/-- Neumann boundary row evaluation of `RadialBasis.polyharmonicKansaMatrix`. -/
@[simp, grind =]
theorem polyharmonicKansaMatrix_apply_inr_inr (d ℓ : ℕ) {ιI ιD ιN : Type*}
    (c : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ρ : EuclideanSpace ℝ (Fin d) → ℝ)
    (pI : ιI → EuclideanSpace ℝ (Fin d))
    (pD : ιD → EuclideanSpace ℝ (Fin d))
    (pN : ιN → EuclideanSpace ℝ (Fin d))
    (ν : ιN → EuclideanSpace ℝ (Fin d))
    (A : ιI ⊕ (ιD ⊕ ιN) → EuclideanSpace ℝ (Fin d))
    (k : ιN) (col : ιI ⊕ (ιD ⊕ ιN)) :
    polyharmonicKansaMatrix d ℓ c b ρ pI pD pN ν A (Sum.inr (Sum.inr k)) col =
      ⟪gradient (fun z ↦ polyharmonicKernel ℓ z (A col)) (pN k), ν k⟫_ℝ :=
  rfl

private lemma kansa_basis_reindexed_hypotheses {d ℓ : ℕ} (hd : 2 ≤ d) (hℓ : 3 ≤ ℓ)
    {ιI ιD ιN : Type*} [Fintype ιI] [Fintype ιD] [Fintype ιN]
    {pI : ιI → EuclideanSpace ℝ (Fin d)}
    {pD : ιD → EuclideanSpace ℝ (Fin d)}
    {pN : ιN → EuclideanSpace ℝ (Fin d)}
    (hinj : Function.Injective (Sum.elim pI (Sum.elim pD pN)))
    (c : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (hc : ∀ i : ιI, ∀ ξ : EuclideanSpace ℝ (Fin d), ξ ≠ 0 →
      (∑ a, ∑ b, c (pI i) a b * ξ a * ξ b) ≠ 0)
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ρ : EuclideanSpace ℝ (Fin d) → ℝ)
    {ν : ιN → EuclideanSpace ℝ (Fin d)} (hν : ∀ k : ιN, ν k ≠ 0) :
    let e := Fintype.equivFin (ιI ⊕ (ιD ⊕ ιN))
    let S : Set (EuclideanSpace ℝ (Fin d)) := Set.range (Sum.elim pI (Sum.elim pD pN))
    let g : Fin (Fintype.card (ιI ⊕ (ιD ⊕ ιN))) → EuclideanSpace ℝ (Fin d) → ℝ := fun r ↦
      Sum.elim
        (fun i x ↦ TauCeti.PDE.nonDivergenceOp c b ρ (fun z ↦ polyharmonicKernel ℓ z x) (pI i))
        (Sum.elim
          (fun j x ↦ polyharmonicKernel ℓ (pD j) x)
          (fun k x ↦ ⟪gradient (fun z ↦ polyharmonicKernel ℓ z x) (pN k), ν k⟫_ℝ))
        (e.symm r)
    S.Countable ∧ (∀ r, Continuous (g r)) ∧ (∀ r, AnalyticOnNhd ℝ (g r) Sᶜ) ∧
      LinearIndependent ℝ g := by
  intro e S g
  refine ⟨(Set.finite_range _).countable, ?_, ?_, ?_⟩
  · intro r
    dsimp only [g]
    rcases e.symm r with i | j | k
    · exact continuous_nonDivergenceOp_polyharmonicKernel_center hℓ c b ρ (pI i)
    · exact continuous_polyharmonicKernel_center (by omega : 1 ≤ ℓ) (pD j)
    · exact continuous_normalDeriv_polyharmonicKernel_center hℓ (pN k) (ν k)
  · intro r
    dsimp only [g]
    rcases e.symm r with i | j | k
    · refine (analyticOnNhd_nonDivergenceOp_polyharmonicKernel_center hℓ c b ρ (pI i)).mono ?_
      intro x hx hmem
      exact hx ⟨Sum.inl i, by simpa using hmem.symm⟩
    · refine (analyticOnNhd_polyharmonicKernel_center d ℓ (pD j)).mono ?_
      intro x hx hmem
      exact hx ⟨Sum.inr (Sum.inl j), by simpa using hmem.symm⟩
    · refine (analyticOnNhd_normalDeriv_polyharmonicKernel_center hℓ (pN k) (ν k)).mono ?_
      intro x hx hmem
      exact hx ⟨Sum.inr (Sum.inr k), by simpa using hmem.symm⟩
  · exact (linearIndependent_polyharmonicKansaBasis hd hℓ hinj c hc b ρ hν).comp
      e.symm e.symm.injective

/-- **Almost-sure invertibility of random polyharmonic Kansa collocation matrices**: for $d \ge 2$,
$\ell \ge 3$, pairwise distinct interior, Dirichlet, and Neumann collocation nodes, an elliptic
principal matrix `c` at every interior node, nonzero Neumann normals `ν`, and independent random
centers `A` whose laws are absolutely continuous with respect to `volume` on
`EuclideanSpace ℝ (Fin d)`, `polyharmonicKansaMatrix` is almost surely a unit. -/
theorem ae_isUnit_polyharmonicKansaMatrix {d ℓ : ℕ} (hd : 2 ≤ d) (hℓ : 3 ≤ ℓ)
    {ιI ιD ιN : Type*} [Fintype ιI] [Fintype ιD] [Fintype ιN]
    [DecidableEq ιI] [DecidableEq ιD] [DecidableEq ιN]
    {pI : ιI → EuclideanSpace ℝ (Fin d)}
    {pD : ιD → EuclideanSpace ℝ (Fin d)}
    {pN : ιN → EuclideanSpace ℝ (Fin d)}
    (hinj : Function.Injective (Sum.elim pI (Sum.elim pD pN)))
    (c : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (hc : ∀ i : ιI, ∀ ξ : EuclideanSpace ℝ (Fin d), ξ ≠ 0 →
      (∑ a, ∑ b, c (pI i) a b * ξ a * ξ b) ≠ 0)
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ρ : EuclideanSpace ℝ (Fin d) → ℝ)
    {ν : ιN → EuclideanSpace ℝ (Fin d)} (hν : ∀ k : ιN, ν k ≠ 0)
    {Ω : Type*} [MeasurableSpace Ω] {ℙ : Measure Ω}
    {A : ιI ⊕ (ιD ⊕ ιN) → Ω → EuclideanSpace ℝ (Fin d)}
    (hA : ∀ j, AEMeasurable (A j) ℙ) (hIndep : ProbabilityTheory.iIndepFun A ℙ)
    (hac : ∀ j, ℙ.map (A j) ≪ (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    ∀ᵐ ω ∂ℙ,
      IsUnit (polyharmonicKansaMatrix d ℓ c b ρ pI pD pN ν (fun j ↦ A j ω)) := by
  classical
  have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin d)) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    exact_mod_cast (by omega : 1 < d)
  let e := Fintype.equivFin (ιI ⊕ (ιD ⊕ ιN))
  obtain ⟨hS, hg_cont, hg_an, hg_li⟩ :=
    kansa_basis_reindexed_hypotheses hd hℓ hinj c hc b ρ hν
  have hae := ae_isUnit_of_linearIndependent_analyticOnNhd_compl hrank hS hg_cont hg_an hg_li
    (fun s ↦ hA (e.symm s)) (hIndep.precomp e.symm.injective) (fun s ↦ hac (e.symm s))
  filter_upwards [hae] with ω hω
  have hdet :
      (Matrix.of fun r s ↦
        Sum.elim
          (fun i x ↦ TauCeti.PDE.nonDivergenceOp c b ρ (fun z ↦ polyharmonicKernel ℓ z x) (pI i))
          (Sum.elim
            (fun j x ↦ polyharmonicKernel ℓ (pD j) x)
            (fun k x ↦ ⟪gradient (fun z ↦ polyharmonicKernel ℓ z x) (pN k), ν k⟫_ℝ))
          (e.symm r) (A (e.symm s) ω)).det =
        (polyharmonicKansaMatrix d ℓ c b ρ pI pD pN ν (fun j ↦ A j ω)).det := by
    rw [← Matrix.det_reindex_self e
      (polyharmonicKansaMatrix d ℓ c b ρ pI pD pN ν (fun j ↦ A j ω))]
    rfl
  rw [Matrix.isUnit_iff_isUnit_det] at hω ⊢
  rwa [← hdet]

/-- **Probability-1 nonsingularity of random polyharmonic Kansa collocation matrices**: under the
hypotheses of `ae_isUnit_polyharmonicKansaMatrix` (with `HasPDF` random centers), the determinant
of `polyharmonicKansaMatrix` is nonzero with probability `1`. -/
theorem prob_det_ne_zero_polyharmonicKansaMatrix_eq_one {d ℓ : ℕ} (hd : 2 ≤ d) (hℓ : 3 ≤ ℓ)
    {ιI ιD ιN : Type*} [Fintype ιI] [Fintype ιD] [Fintype ιN]
    [DecidableEq ιI] [DecidableEq ιD] [DecidableEq ιN]
    {pI : ιI → EuclideanSpace ℝ (Fin d)}
    {pD : ιD → EuclideanSpace ℝ (Fin d)}
    {pN : ιN → EuclideanSpace ℝ (Fin d)}
    (hinj : Function.Injective (Sum.elim pI (Sum.elim pD pN)))
    (c : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (hc : ∀ i : ιI, ∀ ξ : EuclideanSpace ℝ (Fin d), ξ ≠ 0 →
      (∑ a, ∑ b, c (pI i) a b * ξ a * ξ b) ≠ 0)
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ρ : EuclideanSpace ℝ (Fin d) → ℝ)
    {ν : ιN → EuclideanSpace ℝ (Fin d)} (hν : ∀ k : ιN, ν k ≠ 0)
    {Ω : Type*} [MeasurableSpace Ω] {ℙ : Measure Ω}
    {A : ιI ⊕ (ιD ⊕ ιN) → Ω → EuclideanSpace ℝ (Fin d)}
    [∀ j, HasPDF (A j) ℙ (volume : Measure (EuclideanSpace ℝ (Fin d)))]
    (hIndep : ProbabilityTheory.iIndepFun A ℙ) :
    ℙ {ω : Ω |
        (polyharmonicKansaMatrix d ℓ c b ρ pI pD pN ν (fun j ↦ A j ω)).det ≠ 0} = 1 := by
  have : IsProbabilityMeasure ℙ := hIndep.isProbabilityMeasure
  have hae := ae_isUnit_polyharmonicKansaMatrix hd hℓ hinj c hc b ρ hν
    (fun j ↦ HasPDF.aemeasurable (A j) ℙ volume) hIndep
    (fun j ↦ HasPDF.absolutelyContinuous (X := A j) (ℙ := ℙ) (μ := volume))
  have hzero :
      ℙ {ω : Ω |
          (polyharmonicKansaMatrix d ℓ c b ρ pI pD pN ν (fun j ↦ A j ω)).det = 0} = 0 := by
    have hae_det :
        ∀ᵐ ω ∂ℙ, ¬((polyharmonicKansaMatrix d ℓ c b ρ pI pD pN ν (fun j ↦ A j ω)).det = 0) := by
      filter_upwards [hae] with ω hω
      exact ((Matrix.isUnit_iff_isUnit_det _).mp hω).ne_zero
    simpa only [not_not] using ae_iff.mp hae_det
  refine le_antisymm ((measure_mono (subset_univ _)).trans measure_univ.le) ?_
  have huniv : (Set.univ : Set Ω) ⊆
      {ω : Ω | (polyharmonicKansaMatrix d ℓ c b ρ pI pD pN ν (fun j ↦ A j ω)).det ≠ 0} ∪
        {ω : Ω | (polyharmonicKansaMatrix d ℓ c b ρ pI pD pN ν (fun j ↦ A j ω)).det = 0} :=
    fun ω _ ↦ by
      simpa [ne_eq] using
        em' ((polyharmonicKansaMatrix d ℓ c b ρ pI pD pN ν (fun j ↦ A j ω)).det = 0)
  calc
    (1 : ℝ≥0∞) = ℙ Set.univ := measure_univ.symm
    _ ≤ ℙ ({ω : Ω | (polyharmonicKansaMatrix d ℓ c b ρ pI pD pN ν (fun j ↦ A j ω)).det ≠ 0} ∪
          {ω : Ω | (polyharmonicKansaMatrix d ℓ c b ρ pI pD pN ν (fun j ↦ A j ω)).det = 0}) :=
        measure_mono huniv
    _ ≤ ℙ {ω : Ω | (polyharmonicKansaMatrix d ℓ c b ρ pI pD pN ν (fun j ↦ A j ω)).det ≠ 0} +
          ℙ {ω : Ω | (polyharmonicKansaMatrix d ℓ c b ρ pI pD pN ν (fun j ↦ A j ω)).det = 0} :=
        measure_union_le _ _
    _ = ℙ {ω : Ω | (polyharmonicKansaMatrix d ℓ c b ρ pI pD pN ν (fun j ↦ A j ω)).det ≠ 0} := by
        rw [hzero, add_zero]

/-- **Almost-sure unique solvability of random polyharmonic Kansa collocation systems**: almost
surely, for every right-hand side `rhs`, the linear system `polyharmonicKansaMatrix ... *ᵥ lam =
rhs` admits a unique coefficient vector `lam`. -/
theorem ae_existsUnique_mulVec_polyharmonicKansaMatrix {d ℓ : ℕ} (hd : 2 ≤ d) (hℓ : 3 ≤ ℓ)
    {ιI ιD ιN : Type*} [Fintype ιI] [Fintype ιD] [Fintype ιN]
    {pI : ιI → EuclideanSpace ℝ (Fin d)}
    {pD : ιD → EuclideanSpace ℝ (Fin d)}
    {pN : ιN → EuclideanSpace ℝ (Fin d)}
    (hinj : Function.Injective (Sum.elim pI (Sum.elim pD pN)))
    (c : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (hc : ∀ i : ιI, ∀ ξ : EuclideanSpace ℝ (Fin d), ξ ≠ 0 →
      (∑ a, ∑ b, c (pI i) a b * ξ a * ξ b) ≠ 0)
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ρ : EuclideanSpace ℝ (Fin d) → ℝ)
    {ν : ιN → EuclideanSpace ℝ (Fin d)} (hν : ∀ k : ιN, ν k ≠ 0)
    {Ω : Type*} [MeasurableSpace Ω] {ℙ : Measure Ω}
    {A : ιI ⊕ (ιD ⊕ ιN) → Ω → EuclideanSpace ℝ (Fin d)}
    (hA : ∀ j, AEMeasurable (A j) ℙ) (hIndep : ProbabilityTheory.iIndepFun A ℙ)
    (hac : ∀ j, ℙ.map (A j) ≪ (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    ∀ᵐ ω ∂ℙ, ∀ rhs : ιI ⊕ (ιD ⊕ ιN) → ℝ,
      ∃! lam : ιI ⊕ (ιD ⊕ ιN) → ℝ,
        polyharmonicKansaMatrix d ℓ c b ρ pI pD pN ν (fun j ↦ A j ω) *ᵥ lam = rhs := by
  classical
  filter_upwards [ae_isUnit_polyharmonicKansaMatrix hd hℓ hinj c hc b ρ hν hA hIndep hac]
    with ω hω rhs
  obtain ⟨lam, hlam⟩ := (Matrix.mulVec_surjective_iff_isUnit).mpr hω rhs
  refine ⟨lam, hlam, fun lam' hlam' ↦ ?_⟩
  exact (Matrix.mulVec_injective_iff_isUnit).mpr hω (hlam'.trans hlam.symm)

/-- Global $C^2(\mathbb{R}^d)$ regularity of any finite polyharmonic RBF linear combination
`z ↦ ∑ j, lam j * polyharmonicKernel ℓ z (A j)` for $\ell \ge 3$. -/
theorem contDiff_sum_polyharmonicKernel {d ℓ : ℕ} (hℓ : 3 ≤ ℓ) {ι : Type*} [Fintype ι]
    (A : ι → EuclideanSpace ℝ (Fin d)) (lam : ι → ℝ) :
    ContDiff ℝ 2
      (fun z : EuclideanSpace ℝ (Fin d) ↦ ∑ j : ι, lam j * polyharmonicKernel ℓ z (A j)) :=
  ContDiff.sum fun j _ ↦ contDiff_const.mul (contDiff_polyharmonicKernel hℓ (A j))

private lemma nonDivergenceOp_finset_sum_mul {d : ℕ} {κ : Type*} (s : Finset κ)
    (c : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ρ : EuclideanSpace ℝ (Fin d) → ℝ)
    (lam : κ → ℝ) (g : κ → EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d))
    (hg : ∀ k ∈ s, ContDiffAt ℝ 2 (g k) x) :
    TauCeti.PDE.nonDivergenceOp c b ρ (fun z ↦ ∑ k ∈ s, lam k * g k z) x =
      ∑ k ∈ s, lam k * TauCeti.PDE.nonDivergenceOp c b ρ (g k) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp
  | @insert a s ha ih =>
    have hga : ContDiffAt ℝ 2 (g a) x := hg a (Finset.mem_insert_self a s)
    have hgs : ∀ k ∈ s, ContDiffAt ℝ 2 (g k) x := fun k hk ↦
      hg k (Finset.mem_insert_of_mem hk)
    have h1 : ContDiffAt ℝ 2 (lam a • g a) x := contDiffAt_const.smul hga
    have h2 : ContDiffAt ℝ 2 (fun z ↦ ∑ k ∈ s, lam k * g k z) x :=
      ContDiffAt.sum fun k hk ↦ contDiffAt_const.mul (hgs k hk)
    have hfun : (fun z ↦ ∑ k ∈ insert a s, lam k * g k z) =
        (lam a • g a) + fun z ↦ ∑ k ∈ s, lam k * g k z := by
      ext z
      simp [Finset.sum_insert ha, smul_eq_mul]
    rw [hfun, TauCeti.PDE.nonDivergenceOp_add c b ρ h1 h2, TauCeti.PDE.nonDivergenceOp_smul,
      ih hgs, Finset.sum_insert ha]

/-- Exact satisfaction of the interior elliptic PDE, Dirichlet boundary conditions, and Neumann
boundary conditions by the polyharmonic Kansa collocation interpolant associated to any solution
`lam` of `polyharmonicKansaMatrix ... A *ᵥ lam = Sum.elim f (Sum.elim gD gN)`. -/
theorem kansaInterpolant_collocation_equations {d ℓ : ℕ} (hℓ : 3 ≤ ℓ)
    {ιI ιD ιN : Type*} [Fintype ιI] [Fintype ιD] [Fintype ιN]
    (c : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ρ : EuclideanSpace ℝ (Fin d) → ℝ)
    (pI : ιI → EuclideanSpace ℝ (Fin d))
    (pD : ιD → EuclideanSpace ℝ (Fin d))
    (pN : ιN → EuclideanSpace ℝ (Fin d))
    (ν : ιN → EuclideanSpace ℝ (Fin d))
    (A : ιI ⊕ (ιD ⊕ ιN) → EuclideanSpace ℝ (Fin d))
    (lam : ιI ⊕ (ιD ⊕ ιN) → ℝ)
    (f : ιI → ℝ) (gD : ιD → ℝ) (gN : ιN → ℝ)
    (hsol : polyharmonicKansaMatrix d ℓ c b ρ pI pD pN ν A *ᵥ lam =
      Sum.elim f (Sum.elim gD gN)) :
    let uHat : EuclideanSpace ℝ (Fin d) → ℝ :=
      fun z ↦ ∑ col, lam col * polyharmonicKernel ℓ z (A col)
    (∀ i, TauCeti.PDE.nonDivergenceOp c b ρ uHat (pI i) = f i) ∧
      (∀ j, uHat (pD j) = gD j) ∧
      (∀ k, ⟪gradient uHat (pN k), ν k⟫_ℝ = gN k) := by
  intro uHat
  refine ⟨fun i ↦ ?_, fun j ↦ ?_, fun k ↦ ?_⟩
  · have hlin := nonDivergenceOp_finset_sum_mul Finset.univ c b ρ lam
      (fun col z ↦ polyharmonicKernel ℓ z (A col)) (pI i)
      fun col _ ↦ (contDiff_polyharmonicKernel hℓ (A col)).contDiffAt
    have hrow := congrFun hsol (Sum.inl i)
    simp only [Matrix.mulVec, dotProduct, polyharmonicKansaMatrix_apply_inl,
      Sum.elim_inl] at hrow
    calc
      TauCeti.PDE.nonDivergenceOp c b ρ uHat (pI i)
          = ∑ col, lam col *
              TauCeti.PDE.nonDivergenceOp c b ρ (fun z ↦ polyharmonicKernel ℓ z (A col)) (pI i) :=
            hlin
      _ = ∑ col,
            TauCeti.PDE.nonDivergenceOp c b ρ (fun z ↦ polyharmonicKernel ℓ z (A col)) (pI i) *
              lam col :=
          Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
      _ = f i := hrow
  · have hrow := congrFun hsol (Sum.inr (Sum.inl j))
    simp only [Matrix.mulVec, dotProduct, polyharmonicKansaMatrix_apply_inr_inl,
      Sum.elim_inr, Sum.elim_inl] at hrow
    calc
      uHat (pD j) = ∑ col, polyharmonicKernel ℓ (pD j) (A col) * lam col :=
        Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
      _ = gD j := hrow
  · have hfd : HasFDerivAt uHat
        (∑ col, lam col • fderiv ℝ (fun z ↦ polyharmonicKernel ℓ z (A col)) (pN k)) (pN k) := by
      have hterm : ∀ col ∈ (Finset.univ : Finset (ιI ⊕ (ιD ⊕ ιN))),
          HasFDerivAt (fun z ↦ lam col * polyharmonicKernel ℓ z (A col))
            (lam col • fderiv ℝ (fun z ↦ polyharmonicKernel ℓ z (A col)) (pN k)) (pN k) :=
        fun col _ ↦ ((contDiff_polyharmonicKernel hℓ (A col)).differentiable
          (by norm_num)).differentiableAt.hasFDerivAt.const_mul (lam col)
      convert HasFDerivAt.sum hterm
      ext z
      simp [uHat]
    have hgrad : ⟪gradient uHat (pN k), ν k⟫_ℝ =
        ∑ col, lam col * ⟪gradient (fun z ↦ polyharmonicKernel ℓ z (A col)) (pN k), ν k⟫_ℝ := by
      rw [inner_gradient_left, hfd.fderiv]
      simp only [sum_apply, smul_apply, smul_eq_mul, inner_gradient_left]
    have hrow := congrFun hsol (Sum.inr (Sum.inr k))
    simp only [Matrix.mulVec, dotProduct, polyharmonicKansaMatrix_apply_inr_inr,
      Sum.elim_inr] at hrow
    calc
      ⟪gradient uHat (pN k), ν k⟫_ℝ
          = ∑ col, ⟪gradient (fun z ↦ polyharmonicKernel ℓ z (A col)) (pN k), ν k⟫_ℝ * lam col := by
              rw [hgrad]
              exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
      _ = gN k := hrow

/-! ### 5. Sharpness Witnesses -/

private lemma ennreal_inv_two_mul_inv_two : (2⁻¹ : ℝ≥0∞) * 2⁻¹ = 4⁻¹ := by
  rw [show (4 : ℝ≥0∞) = (2 : ℝ≥0∞) * 2 by norm_num, ENNReal.mul_inv (by simp) (by simp)]

private lemma ennreal_quarter_add_quarter : (4⁻¹ : ℝ≥0∞) + 4⁻¹ = 2⁻¹ := by
  rw [← two_mul, show (4 : ℝ≥0∞) = 2 * 2 by norm_num, ENNReal.mul_inv (by simp) (by simp),
    ← mul_assoc, ENNReal.mul_inv_cancel two_ne_zero (by simp), one_mul]

private lemma sharpness_dim_one_basis_props :
    let g : Fin 2 → ℝ → ℝ := ![fun x ↦ max x 0, fun x ↦ max (-x) 0]
    (∀ i, Continuous (g i)) ∧
      (∀ i, AnalyticOnNhd ℝ (g i) ({0}ᶜ : Set ℝ)) ∧
      LinearIndependent ℝ g := by
  intro g
  have hcont : ∀ i, Continuous (g i) := by
    intro i
    fin_cases i
    · exact continuous_id.max continuous_const
    · exact continuous_id.neg.max continuous_const
  have han : ∀ i, AnalyticOnNhd ℝ (g i) ({0}ᶜ : Set ℝ) := by
    intro i x hx
    have hx0 : x ≠ 0 := hx
    fin_cases i
    · rcases lt_or_gt_of_ne hx0 with hlt | hgt
      · refine (analyticAt_const (v := (0 : ℝ))).congr ?_
        filter_upwards [Iio_mem_nhds hlt] with y (hy : y < 0)
        exact (max_eq_right hy.le).symm
      · refine analyticAt_id.congr ?_
        filter_upwards [Ioi_mem_nhds hgt] with y (hy : 0 < y)
        exact (max_eq_left hy.le).symm
    · rcases lt_or_gt_of_ne hx0 with hlt | hgt
      · refine analyticAt_id.neg.congr ?_
        filter_upwards [Iio_mem_nhds hlt] with y (hy : y < 0)
        exact (max_eq_left (neg_nonneg.mpr hy.le)).symm
      · refine (analyticAt_const (v := (0 : ℝ))).congr ?_
        filter_upwards [Ioi_mem_nhds hgt] with y (hy : 0 < y)
        exact (max_eq_right (neg_nonpos.mpr hy.le)).symm
  have hli : LinearIndependent ℝ g := by
    refine Fintype.linearIndependent_iff.mpr fun c hc ↦ ?_
    have hc1 := congrFun hc 1
    have hc_neg1 := congrFun hc (-1)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, g, Pi.zero_apply] at hc1 hc_neg1
    have h1 : max (1 : ℝ) 0 = 1 := by norm_num
    have h2 : max (-1 : ℝ) 0 = 0 := by norm_num
    have h3 : max (- -1 : ℝ) 0 = 1 := by norm_num
    rw [h1, h2] at hc1
    rw [h2, h3] at hc_neg1
    exact Fin.forall_fin_two.mpr ⟨by linarith, by linarith⟩
  exact ⟨hcont, han, hli⟩

/-- **Sharpness witness for dimension $d = 1$**: on `ℝ` with singular set `S = {0}`,
`g₁(x) = max x 0` and `g₂(x) = max (-x) 0` are continuous on `ℝ`, real-analytic on `{0}ᶜ`, and
linearly independent over `ℝ`; yet for independent random variables `A j (ω) = ω j` distributed
uniformly on `(-1, 1)` (each having `HasPDF` with respect to `volume`), the matrix `(g i (A j ω))`
is singular with probability `1 / 2 ≠ 0`. -/
theorem sharpness_dim_one_witness :
    let g : Fin 2 → ℝ → ℝ := ![fun x ↦ max x 0, fun x ↦ max (-x) 0]
    let μ₀ : Measure ℝ := ((1 / 2 : ℝ≥0∞)) • (volume : Measure ℝ).restrict (Set.Ioo (-1 : ℝ) 1)
    let ℙ₀ : Measure (Fin 2 → ℝ) := Measure.pi fun _ : Fin 2 ↦ μ₀
    let A : Fin 2 → (Fin 2 → ℝ) → ℝ := fun j ω ↦ ω j
    (∀ i, Continuous (g i)) ∧
      (∀ i, AnalyticOnNhd ℝ (g i) ({0}ᶜ : Set ℝ)) ∧
      LinearIndependent ℝ g ∧
      IsProbabilityMeasure ℙ₀ ∧
      ProbabilityTheory.iIndepFun A ℙ₀ ∧
      (∀ j, HasPDF (A j) ℙ₀ (volume : Measure ℝ)) ∧
      ℙ₀ {ω : Fin 2 → ℝ | (Matrix.of fun i j ↦ g i (A j ω)).det = 0} = 1 / 2 := by
  intro g μ₀ ℙ₀ A
  obtain ⟨hcont, han, hli⟩ := sharpness_dim_one_basis_props
  have hμ₀_univ : μ₀ Set.univ = 1 := by
    simp only [μ₀, smul_apply, Measure.restrict_apply_univ, Real.volume_Ioo, smul_eq_mul, one_div]
    rw [show ENNReal.ofReal (1 - -1) = (2 : ℝ≥0∞) by norm_num]
    exact ENNReal.inv_mul_cancel two_ne_zero (by simp)
  have hprob_μ₀ : IsProbabilityMeasure μ₀ := ⟨hμ₀_univ⟩
  have hprob_ℙ₀ : IsProbabilityMeasure ℙ₀ := inferInstance
  have hindep : ProbabilityTheory.iIndepFun A ℙ₀ :=
    ProbabilityTheory.iIndepFun_pi (X := fun _ : Fin 2 ↦ id) fun _ ↦ aemeasurable_id
  have hmap_eval : ∀ j : Fin 2, ℙ₀.map (A j) = μ₀ := fun j ↦
    (MeasureTheory.measurePreserving_eval (fun _ : Fin 2 ↦ μ₀) j).map_eq
  have hμ₀_dens :
      μ₀ = (volume : Measure ℝ).withDensity
        ((Set.Ioo (-1 : ℝ) 1).indicator fun _ ↦ (1 / 2 : ℝ≥0∞)) := by
    ext s hs
    rw [smul_apply, Measure.restrict_apply hs, withDensity_apply _ hs,
      lintegral_indicator measurableSet_Ioo, setLIntegral_const, smul_eq_mul,
      Measure.restrict_apply measurableSet_Ioo, Set.inter_comm]
  have hpdf : ∀ j, HasPDF (A j) ℙ₀ (volume : Measure ℝ) := fun j ↦
    hasPDF_of_map_eq_withDensity (measurable_pi_apply j).aemeasurable
      ((Set.Ioo (-1 : ℝ) 1).indicator fun _ ↦ (1 / 2 : ℝ≥0∞))
      (measurable_const.indicator measurableSet_Ioo).aemeasurable
      ((hmap_eval j).trans hμ₀_dens)
  refine ⟨hcont, han, hli, hprob_ℙ₀, hindep, hpdf, ?_⟩
  let S₁ : Set (Fin 2 → ℝ) := Set.univ.pi ![Set.Ioo (-1 : ℝ) 0, Set.Ioo (-1 : ℝ) 0]
  let S₂ : Set (Fin 2 → ℝ) := Set.univ.pi ![Set.Ioo (0 : ℝ) 1, Set.Ioo (0 : ℝ) 1]
  let B : Set (Fin 2 → ℝ) := Set.univ.pi fun _ : Fin 2 ↦ Set.Ioo (-1 : ℝ) 1
  let Z : Set (Fin 2 → ℝ) := {ω : Fin 2 → ℝ | (Matrix.of fun i j ↦ g i (A j ω)).det = 0}
  have hS₁_sub : S₁ ⊆ Z := by
    intro ω hω
    have h0 : ω 0 < 0 := (hω 0 trivial).2
    have h1 : ω 1 < 0 := (hω 1 trivial).2
    simp only [Z, mem_ofPred_eq, Matrix.det_fin_two, Matrix.of_apply, g, A,
      Matrix.cons_val_zero, Matrix.cons_val_one, max_eq_right h0.le, max_eq_right h1.le]
    ring
  have hS₂_sub : S₂ ⊆ Z := by
    intro ω hω
    have h0 : 0 < ω 0 := (hω 0 trivial).1
    have h1 : 0 < ω 1 := (hω 1 trivial).1
    simp only [Z, mem_ofPred_eq, Matrix.det_fin_two, Matrix.of_apply, g, A,
      Matrix.cons_val_zero, Matrix.cons_val_one, max_eq_right (neg_nonpos.mpr h0.le),
      max_eq_right (neg_nonpos.mpr h1.le)]
    ring
  have hdisj : Disjoint S₁ S₂ := by
    rw [Set.disjoint_left]
    intro ω hω1 hω2
    have h01 : ω 0 < 0 := (hω1 0 trivial).2
    have h02 : 0 < ω 0 := (hω2 0 trivial).1
    linarith
  have hS₁_meas : MeasurableSet S₁ :=
    MeasurableSet.univ_pi (Fin.forall_fin_two.mpr ⟨measurableSet_Ioo, measurableSet_Ioo⟩)
  have hS₂_meas : MeasurableSet S₂ :=
    MeasurableSet.univ_pi (Fin.forall_fin_two.mpr ⟨measurableSet_Ioo, measurableSet_Ioo⟩)
  have hμ₀_neg : μ₀ (Set.Ioo (-1 : ℝ) 0) = 1 / 2 := by
    rw [show μ₀ = ((1 / 2 : ℝ≥0∞)) • (volume : Measure ℝ).restrict (Set.Ioo (-1 : ℝ) 1) from rfl,
      smul_apply, Measure.restrict_apply measurableSet_Ioo,
      Set.inter_eq_left.mpr (Set.Ioo_subset_Ioo le_rfl (by norm_num)),
      Real.volume_Ioo, smul_eq_mul]
    simp
  have hμ₀_pos : μ₀ (Set.Ioo (0 : ℝ) 1) = 1 / 2 := by
    rw [show μ₀ = ((1 / 2 : ℝ≥0∞)) • (volume : Measure ℝ).restrict (Set.Ioo (-1 : ℝ) 1) from rfl,
      smul_apply, Measure.restrict_apply measurableSet_Ioo,
      Set.inter_eq_left.mpr (Set.Ioo_subset_Ioo (by norm_num) le_rfl),
      Real.volume_Ioo, smul_eq_mul]
    simp
  have hℙ₀_S₁ : ℙ₀ S₁ = 1 / 4 := by
    simp only [ℙ₀, S₁, Measure.pi_pi, Fin.prod_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, hμ₀_neg, one_div]
    exact ennreal_inv_two_mul_inv_two
  have hℙ₀_S₂ : ℙ₀ S₂ = 1 / 4 := by
    simp only [ℙ₀, S₂, Measure.pi_pi, Fin.prod_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, hμ₀_pos, one_div]
    exact ennreal_inv_two_mul_inv_two
  have hℙ₀_union : ℙ₀ (S₁ ∪ S₂) = 1 / 2 := by
    rw [measure_union hdisj hS₂_meas, hℙ₀_S₁, hℙ₀_S₂, one_div, one_div]
    exact ennreal_quarter_add_quarter
  have hB_meas : MeasurableSet B := MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo
  have hℙ₀_B : ℙ₀ B = 1 := by
    simp only [ℙ₀, B, Measure.pi_pi, Fin.prod_univ_two]
    have hIoo : μ₀ (Set.Ioo (-1 : ℝ) 1) = 1 := by
      simpa [μ₀, Measure.restrict_apply_univ] using hμ₀_univ
    rw [hIoo, mul_one]
  have hBc_null : ℙ₀ Bᶜ = 0 := by
    rw [measure_compl hB_meas (measure_ne_top ℙ₀ B), hℙ₀_B, measure_univ, tsub_self]
  have hzero_null : ∀ j : Fin 2, ℙ₀ {ω : Fin 2 → ℝ | ω j = 0} = 0 := by
    intro j
    have hpre : {ω : Fin 2 → ℝ | ω j = 0} = A j ⁻¹' ({0} : Set ℝ) := rfl
    rw [hpre, ← Measure.map_apply (measurable_pi_apply j) (measurableSet_singleton 0), hmap_eval j]
    simp [μ₀, Measure.restrict_apply (measurableSet_singleton (0 : ℝ))]
  have hZ_sub : Z ⊆ (S₁ ∪ S₂) ∪ (Bᶜ ∪ ({ω : Fin 2 → ℝ | ω 0 = 0} ∪
      {ω : Fin 2 → ℝ | ω 1 = 0})) := by
    intro ω hω
    by_cases hωB : ω ∈ B
    · by_cases hω0 : ω 0 = 0
      · exact Or.inr (Or.inr (Or.inl hω0))
      · by_cases hω1 : ω 1 = 0
        · exact Or.inr (Or.inr (Or.inr hω1))
        · have hB0 := hωB 0 trivial
          have hB1 := hωB 1 trivial
          rcases lt_or_gt_of_ne hω0 with h0lt | h0gt <;>
            rcases lt_or_gt_of_ne hω1 with h1lt | h1gt
          · exact Or.inl (Or.inl (Set.mem_univ_pi.mpr
              (Fin.forall_fin_two.mpr ⟨⟨hB0.1, h0lt⟩, ⟨hB1.1, h1lt⟩⟩)))
          · exfalso
            have hdet : (Matrix.of fun i j ↦ g i (A j ω)).det = 0 := hω
            simp only [Matrix.det_fin_two, Matrix.of_apply, g, A, Matrix.cons_val_zero,
              Matrix.cons_val_one, max_eq_right h0lt.le, max_eq_left h1gt.le,
              max_eq_right (neg_nonpos.mpr h1gt.le),
              max_eq_left (neg_nonneg.mpr h0lt.le)] at hdet
            nlinarith
          · exfalso
            have hdet : (Matrix.of fun i j ↦ g i (A j ω)).det = 0 := hω
            simp only [Matrix.det_fin_two, Matrix.of_apply, g, A, Matrix.cons_val_zero,
              Matrix.cons_val_one, max_eq_left h0gt.le, max_eq_right h1lt.le,
              max_eq_left (neg_nonneg.mpr h1lt.le),
              max_eq_right (neg_nonpos.mpr h0gt.le)] at hdet
            nlinarith
          · exact Or.inl (Or.inr (Set.mem_univ_pi.mpr
              (Fin.forall_fin_two.mpr ⟨⟨h0gt, hB0.2⟩, ⟨h1gt, hB1.2⟩⟩)))
    · exact Or.inr (Or.inl hωB)
  have hbad_null :
      ℙ₀ (Bᶜ ∪ ({ω : Fin 2 → ℝ | ω 0 = 0} ∪ {ω : Fin 2 → ℝ | ω 1 = 0})) = 0 :=
    measure_union_null hBc_null (measure_union_null (hzero_null 0) (hzero_null 1))
  have hlo : (1 / 2 : ℝ≥0∞) ≤ ℙ₀ Z :=
    hℙ₀_union ▸ measure_mono (Set.union_subset hS₁_sub hS₂_sub)
  have hhi : ℙ₀ Z ≤ 1 / 2 := by
    calc
      ℙ₀ Z ≤ ℙ₀ ((S₁ ∪ S₂) ∪
            (Bᶜ ∪ ({ω : Fin 2 → ℝ | ω 0 = 0} ∪ {ω : Fin 2 → ℝ | ω 1 = 0}))) :=
          measure_mono hZ_sub
      _ ≤ ℙ₀ (S₁ ∪ S₂) +
            ℙ₀ (Bᶜ ∪ ({ω : Fin 2 → ℝ | ω 0 = 0} ∪ {ω : Fin 2 → ℝ | ω 1 = 0})) :=
          measure_union_le _ _
      _ = 1 / 2 := by rw [hℙ₀_union, hbad_null, add_zero]
  exact le_antisymm hhi hlo

/-- **Sharpness witness without Lebesgue absolute continuity (line-supported law)**: on
`EuclideanSpace ℝ (Fin 2)`, the functions `g₁(x) = 1` and `g₂(x) = x 1` are globally real-analytic
and linearly independent over `ℝ`, yet independent uniform random vectors supported on the line
`{x | x 1 = 0}` yield a singular matrix with probability `1`. -/
theorem sharpness_singular_line_witness :
    let E := EuclideanSpace ℝ (Fin 2)
    let g : Fin 2 → E → ℝ := ![fun _ ↦ 1, fun x ↦ x 1]
    let μ₁ : Measure ℝ := (volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1)
    let ℙ₁ : Measure (Fin 2 → ℝ) := Measure.pi fun _ : Fin 2 ↦ μ₁
    let A : Fin 2 → (Fin 2 → ℝ) → E := fun j ω ↦ WithLp.toLp 2 ![ω j, 0]
    (∀ i, AnalyticOnNhd ℝ (g i) Set.univ) ∧
      LinearIndependent ℝ g ∧
      IsProbabilityMeasure ℙ₁ ∧
      (∀ j, Measurable (A j)) ∧
      ProbabilityTheory.iIndepFun A ℙ₁ ∧
      ℙ₁ {ω : Fin 2 → ℝ | (Matrix.of fun i j ↦ g i (A j ω)).det = 0} = 1 := by
  intro E g μ₁ ℙ₁ A
  have han : ∀ i, AnalyticOnNhd ℝ (g i) Set.univ := by
    intro i x _
    fin_cases i
    · exact analyticAt_const
    · exact (EuclideanSpace.proj (𝕜 := ℝ) 1).analyticAt x
  have hli : LinearIndependent ℝ g := by
    refine Fintype.linearIndependent_iff.mpr fun c hc ↦ ?_
    have hc0 := congrFun hc 0
    have hc1 := congrFun hc (EuclideanSpace.single 1 1)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, g, Pi.zero_apply, PiLp.zero_apply,
      PiLp.single_apply] at hc0 hc1
    norm_num at hc0 hc1
    exact Fin.forall_fin_two.mpr ⟨hc0, by linarith⟩
  have hμ₁_univ : μ₁ Set.univ = 1 := by
    simp only [μ₁, Measure.restrict_apply_univ, Real.volume_Ioo]
    norm_num
  have hprob_μ₁ : IsProbabilityMeasure μ₁ := ⟨hμ₁_univ⟩
  have hprob_ℙ₁ : IsProbabilityMeasure ℙ₁ := inferInstance
  let φ : ℝ → E := fun t ↦ WithLp.toLp 2 ![t, 0]
  have hφ_cont : Continuous φ := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp ?_
    refine continuous_pi fun i ↦ ?_
    fin_cases i
    · exact continuous_id
    · exact continuous_const
  have hφ_meas : Measurable φ := hφ_cont.measurable
  have hA_meas : ∀ j : Fin 2, Measurable (A j) := fun j ↦
    hφ_meas.comp (measurable_pi_apply j)
  have hindep : ProbabilityTheory.iIndepFun A ℙ₁ :=
    (ProbabilityTheory.iIndepFun_pi (X := fun _ : Fin 2 ↦ id)
      fun _ ↦ aemeasurable_id).comp (fun _ ↦ φ) (fun _ ↦ hφ_meas)
  have hdet0 : ∀ ω : Fin 2 → ℝ, (Matrix.of fun i j ↦ g i (A j ω)).det = 0 := fun ω ↦ by
    simp [Matrix.det_fin_two, g, A]
  have hset : {ω : Fin 2 → ℝ | (Matrix.of fun i j ↦ g i (A j ω)).det = 0} = Set.univ := by
    ext ω
    simp [hdet0 ω]
  refine ⟨han, hli, hprob_ℙ₁, hA_meas, hindep, ?_⟩
  rw [hset, measure_univ]

/-- **Sharpness witness without Lebesgue absolute continuity (i.i.d. discrete law)**: on
`EuclideanSpace ℝ (Fin 2)`, with `g₁(x) = 1` and `g₂(x) = x 1`, i.i.d. centers `A j` taking each
coordinate vector `e₀, e₁` with probability `1 / 2` satisfy `ℙ(A 0 = A 1) = 1 / 2` and
`ℙ(det (g i (A j)) = 0) = 1 / 2`. -/
theorem sharpness_singular_discrete_witness :
    let E := EuclideanSpace ℝ (Fin 2)
    let e₀ : E := EuclideanSpace.single 0 1
    let e₁ : E := EuclideanSpace.single 1 1
    let g : Fin 2 → E → ℝ := ![fun _ ↦ 1, fun x ↦ x 1]
    let μd : Measure E := (1 / 2 : ℝ≥0∞) • Measure.dirac e₀ + (1 / 2 : ℝ≥0∞) • Measure.dirac e₁
    let ℙd : Measure (Fin 2 → E) := Measure.pi fun _ : Fin 2 ↦ μd
    let A : Fin 2 → (Fin 2 → E) → E := fun j ω ↦ ω j
    (∀ i, AnalyticOnNhd ℝ (g i) Set.univ) ∧
      LinearIndependent ℝ g ∧
      IsProbabilityMeasure ℙd ∧
      (∀ j, Measurable (A j)) ∧
      ProbabilityTheory.iIndepFun A ℙd ∧
      ℙd {ω : Fin 2 → E | A 0 ω = A 1 ω} = 1 / 2 ∧
      ℙd {ω : Fin 2 → E | (Matrix.of fun i j ↦ g i (A j ω)).det = 0} = 1 / 2 := by
  intro E e₀ e₁ g μd ℙd A
  have han : ∀ i, AnalyticOnNhd ℝ (g i) Set.univ := by
    intro i x _
    fin_cases i
    · exact analyticAt_const
    · exact (EuclideanSpace.proj (𝕜 := ℝ) 1).analyticAt x
  have hli : LinearIndependent ℝ g := by
    refine Fintype.linearIndependent_iff.mpr fun c hc ↦ ?_
    have hc0 := congrFun hc 0
    have hc1 := congrFun hc (EuclideanSpace.single 1 1)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, g, Pi.zero_apply, PiLp.zero_apply,
      PiLp.single_apply] at hc0 hc1
    norm_num at hc0 hc1
    exact Fin.forall_fin_two.mpr ⟨hc0, by linarith⟩
  have hμd_univ : μd Set.univ = 1 := by
    simp only [μd, add_apply, smul_apply, Measure.dirac_apply_of_mem (mem_univ _),
      smul_eq_mul, mul_one, one_div]
    exact ENNReal.inv_two_add_inv_two
  have hprob_μd : IsProbabilityMeasure μd := ⟨hμd_univ⟩
  have hprob_ℙd : IsProbabilityMeasure ℙd := inferInstance
  have hA_meas : ∀ j : Fin 2, Measurable (A j) := fun j ↦ measurable_pi_apply j
  have hindep : ProbabilityTheory.iIndepFun A ℙd :=
    ProbabilityTheory.iIndepFun_pi (X := fun _ : Fin 2 ↦ id) fun _ ↦ aemeasurable_id
  have he_ne : e₀ ≠ e₁ := by
    intro h
    have := congrFun (congrArg WithLp.ofLp h) 0
    simp [e₀, e₁] at this
  have hμd_e₀ : μd {e₀} = 1 / 2 := by
    simp [μd, Measure.dirac_apply' _ (measurableSet_singleton _), he_ne.symm]
  have hμd_e₁ : μd {e₁} = 1 / 2 := by
    simp [μd, Measure.dirac_apply' _ (measurableSet_singleton _), he_ne]
  have hpt : ∀ x y : E,
      (x = e₀ ∨ x = e₁) → (y = e₀ ∨ y = e₁) → ℙd {![x, y]} = 1 / 4 := by
    intro x y hx hy
    have hpi : ({![x, y]} : Set (Fin 2 → E)) = Set.univ.pi ![{x}, {y}] := by
      ext ω
      simp only [mem_singleton_iff, mem_univ_pi, Fin.forall_fin_two, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      constructor
      · rintro rfl; exact ⟨rfl, rfl⟩
      · rintro ⟨h0, h1⟩
        funext i; fin_cases i <;> assumption
    rw [hpi, Measure.pi_pi, Fin.prod_univ_two]
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
      · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hμd_e₀, hμd_e₁, one_div]
        exact ennreal_inv_two_mul_inv_two
  have h_atom_e₀ : ℙd {![e₀, e₀]} = 1 / 4 := hpt e₀ e₀ (Or.inl rfl) (Or.inl rfl)
  have h_atom_e₁ : ℙd {![e₁, e₁]} = 1 / 4 := hpt e₁ e₁ (Or.inr rfl) (Or.inr rfl)
  have h_atom_01 : ℙd {![e₀, e₁]} = 1 / 4 := hpt e₀ e₁ (Or.inl rfl) (Or.inr rfl)
  have h_atom_10 : ℙd {![e₁, e₀]} = 1 / 4 := hpt e₁ e₀ (Or.inr rfl) (Or.inl rfl)
  let U₄ : Set (Fin 2 → E) := {![e₀, e₀], ![e₁, e₁], ![e₀, e₁], ![e₁, e₀]}
  have hne_pair : ∀ x y a b : E, x ≠ a ∨ y ≠ b → (![x, y] : Fin 2 → E) ≠ ![a, b] := by
    intro x y a b h heq
    rcases h with hx | hy
    · exact hx (congrFun heq 0)
    · exact hy (congrFun heq 1)
  have hℙd_U₄ : ℙd U₄ = 1 := by
    have hU₄_eq : U₄ = ({![e₀, e₀]} ∪ {![e₁, e₁]}) ∪ ({![e₀, e₁]} ∪ {![e₁, e₀]}) := by
      ext ω; simp [U₄]; tauto
    rw [hU₄_eq, measure_union, measure_union, measure_union]
    · rw [h_atom_e₀, h_atom_e₁, h_atom_01, h_atom_10, one_div,
        ennreal_quarter_add_quarter, ENNReal.inv_two_add_inv_two]
    · exact disjoint_singleton.mpr (hne_pair _ _ _ _ (Or.inl he_ne))
    · exact measurableSet_singleton _
    · exact disjoint_singleton.mpr (hne_pair _ _ _ _ (Or.inl he_ne))
    · exact measurableSet_singleton _
    · rw [Set.disjoint_left]
      intro ω h1 h2
      simp only [mem_union, mem_singleton_iff] at h1 h2
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
      · exact hne_pair _ _ _ _ (Or.inr he_ne) (h1.symm.trans h2)
      · exact hne_pair _ _ _ _ (Or.inl he_ne) (h1.symm.trans h2)
      · exact hne_pair _ _ _ _ (Or.inl he_ne.symm) (h1.symm.trans h2)
      · exact hne_pair _ _ _ _ (Or.inr he_ne.symm) (h1.symm.trans h2)
    · exact (measurableSet_singleton _).union (measurableSet_singleton _)
  have hU₄c_null : ℙd U₄ᶜ = 0 := by
    have hU₄_meas : MeasurableSet U₄ :=
      (measurableSet_singleton _).insert _ |>.insert _ |>.insert _
    rw [measure_compl hU₄_meas (measure_ne_top ℙd U₄), hℙd_U₄, measure_univ, tsub_self]
  have heq_sub₁ : {![e₀, e₀], ![e₁, e₁]} ⊆ {ω : Fin 2 → E | A 0 ω = A 1 ω} := by
    rintro ω (rfl | rfl) <;> simp [A]
  have heq_sub₂ : {ω : Fin 2 → E | A 0 ω = A 1 ω} ⊆ {![e₀, e₀], ![e₁, e₁]} ∪ U₄ᶜ := by
    intro ω hω
    by_cases hmem : ω ∈ U₄
    · rcases hmem with rfl | rfl | rfl | rfl
      · exact Or.inl (Or.inl rfl)
      · exact Or.inl (Or.inr rfl)
      · exfalso; exact he_ne (by simpa [A] using hω)
      · exfalso; exact he_ne.symm (by simpa [A] using hω)
    · exact Or.inr hmem
  have hdiag_meas : ℙd ({![e₀, e₀], ![e₁, e₁]} : Set (Fin 2 → E)) = 1 / 2 := by
    rw [show ({![e₀, e₀], ![e₁, e₁]} : Set (Fin 2 → E)) = {![e₀, e₀]} ∪ {![e₁, e₁]} from rfl,
      measure_union (disjoint_singleton.mpr (hne_pair _ _ _ _ (Or.inl he_ne)))
        (measurableSet_singleton _), h_atom_e₀, h_atom_e₁, one_div, one_div]
    exact ennreal_quarter_add_quarter
  have hℙd_eq : ℙd {ω : Fin 2 → E | A 0 ω = A 1 ω} = 1 / 2 := by
    refine le_antisymm ?_ (hdiag_meas ▸ measure_mono heq_sub₁)
    calc
      ℙd {ω : Fin 2 → E | A 0 ω = A 1 ω}
          ≤ ℙd ({![e₀, e₀], ![e₁, e₁]} ∪ U₄ᶜ) := measure_mono heq_sub₂
      _ ≤ ℙd {![e₀, e₀], ![e₁, e₁]} + ℙd U₄ᶜ := measure_union_le _ _
      _ = 1 / 2 := by rw [hdiag_meas, hU₄c_null, add_zero]
  have hdet_sub₁ : {![e₀, e₀], ![e₁, e₁]} ⊆
      {ω : Fin 2 → E | (Matrix.of fun i j ↦ g i (A j ω)).det = 0} := by
    rintro ω (rfl | rfl) <;>
      simp [Matrix.det_fin_two, g, A, e₀, e₁]
  have hdet_sub₂ : {ω : Fin 2 → E | (Matrix.of fun i j ↦ g i (A j ω)).det = 0} ⊆
      {![e₀, e₀], ![e₁, e₁]} ∪ U₄ᶜ := by
    intro ω hω
    by_cases hmem : ω ∈ U₄
    · rcases hmem with rfl | rfl | rfl | rfl
      · exact Or.inl (Or.inl rfl)
      · exact Or.inl (Or.inr rfl)
      · exfalso
        simp [Matrix.det_fin_two, g, A, e₀, e₁] at hω
      · exfalso
        simp [Matrix.det_fin_two, g, A, e₀, e₁] at hω
    · exact Or.inr hmem
  have hℙd_det : ℙd {ω : Fin 2 → E | (Matrix.of fun i j ↦ g i (A j ω)).det = 0} = 1 / 2 := by
    refine le_antisymm ?_ (hdiag_meas ▸ measure_mono hdet_sub₁)
    calc
      ℙd {ω : Fin 2 → E | (Matrix.of fun i j ↦ g i (A j ω)).det = 0}
          ≤ ℙd ({![e₀, e₀], ![e₁, e₁]} ∪ U₄ᶜ) := measure_mono hdet_sub₂
      _ ≤ ℙd {![e₀, e₀], ![e₁, e₁]} + ℙd U₄ᶜ := measure_union_le _ _
      _ = 1 / 2 := by rw [hdiag_meas, hU₄c_null, add_zero]
  exact ⟨han, hli, hprob_ℙd, hA_meas, hindep, hℙd_eq, hℙd_det⟩

end RadialBasis
