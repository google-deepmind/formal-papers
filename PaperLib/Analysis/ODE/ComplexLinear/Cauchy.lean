module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Exp

import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-!
# Holomorphic Linear ODE Systems, Scalar Cauchy Problems, and Zero-Multiplicity Factorization

This module develops local existence, uniqueness, companion-matrix reduction, and zero-multiplicity
factorization for holomorphic linear ordinary differential equations on open sets and disks in `ℂ`:

1. **First-order holomorphic linear differential systems
   (`PaperLib.ODE.IsComplexLinearSystemSolOn`)**:
   subset and open-set solution predicates, complex vector-space closure, Cauchy majorant
   power-series existence on open balls and analytic germs, and radial Grönwall uniqueness on balls
   and germs.
2. **Scalar `n`-th order holomorphic linear Cauchy problems (`PaperLib.ODE.companionMatrix`)**:
   the `n × n` companion matrix and jet reduction, local holomorphic existence on balls and germs,
   and ball/germ uniqueness.
3. **Zero-multiplicity factorization
   (`PaperLib.ODE.exists_analyticOnNhd_pow_factor_of_iteratedDeriv_eq_zero`)**:
   global disk factorization `ψ(z) = (z - z₀)^k * g(z)` on `Metric.ball z₀ δ` from vanishing
   iterated derivatives up to order `k - 1`, together with the descending-factorial formula
   `iteratedDeriv (k + r) ψ z₀ = ((k + r).descFactorial k : ℂ) * iteratedDeriv r g z₀`.
4. **Abel–Liouville Wronskians and domain-authentic witnesses**:
   second-order Wronskian derivative and disk constancy, exponential Cauchy identification, Airy
   fundamental pair with unit Wronskian and zero factorization, and a Fuchsian simple-pole
   counterexample.

## Main definitions

- `PaperLib.ODE.IsComplexLinearSystemSolOn`: first-order complex linear system solution predicate.
- `PaperLib.ODE.companionMatrix`: companion matrix of a scalar `n`-th order linear ODE.

## Main results

- `PaperLib.ODE.isComplexLinearSystemSolOn_def`, `PaperLib.ODE.isComplexLinearSystemSolOn_iff`,
  `PaperLib.ODE.isComplexLinearSystemSolOn_of_isOpen_iff`: open-set characterization.
- `PaperLib.ODE.exists_analyticOnNhd_ball_complex_linear_system`,
  `PaperLib.ODE.exists_analyticAt_complex_linear_system`: local holomorphic Cauchy existence on
  balls and germs.
- `PaperLib.ODE.eqOn_ball_of_complex_linear_system`,
  `PaperLib.ODE.eventuallyEq_of_complex_linear_system`: uniqueness on open balls and germs under
  continuous coefficients.
- `PaperLib.ODE.companionMatrix_def`, `PaperLib.ODE.companionMatrix_apply`,
  `PaperLib.ODE.companionMatrix_mulVec_apply_of_lt`,
  `PaperLib.ODE.companionMatrix_mulVec_apply_of_not_lt`: companion-matrix jet action.
- `PaperLib.ODE.exists_analyticOnNhd_ball_scalar_linear_ode`,
  `PaperLib.ODE.exists_analyticAt_scalar_linear_ode`,
  `PaperLib.ODE.eqOn_ball_of_scalar_linear_ode`,
  `PaperLib.ODE.eventuallyEq_of_scalar_linear_ode`: scalar `n`-th order holomorphic Cauchy
  existence and uniqueness.
- `PaperLib.ODE.iteratedDeriv_pow_sub_mul_at_center`,
  `PaperLib.ODE.exists_analyticOnNhd_pow_factor_of_iteratedDeriv_eq_zero`: Leibniz
  descending-factorial identity and global disk zero-multiplicity factorization.
- `PaperLib.ODE.hasDerivAt_wronskian_of_second_order_complex_ode`,
  `PaperLib.ODE.wronskian_eq_const_on_ball_of_second_order_complex_ode`,
  `PaperLib.ODE.eqOn_ball_exp_of_first_order_complex_ode`,
  `PaperLib.ODE.eqOn_ball_zero_exp_of_first_order_complex_ode`,
  `PaperLib.ODE.exists_airy_holomorphic_fundamental_pair`,
  `PaperLib.ODE.exists_ne_of_discontinuous_coeff_scalar_linear_ode`: Abel–Liouville Wronskian
  calculus and concrete exponential, Airy, and Fuchsian witnesses.

## References

- Y. Ilyashenko and S. Yakovenko, *Lectures on Analytic Differential Equations*, Graduate Studies
  in Mathematics 86, American Mathematical Society, 2007. DOI: `10.1090/gsm/086`.
- P.-F. Hsieh and Y. Sibuya, *Basic Theory of Ordinary Differential Equations*, Springer, 1999.
  DOI: `10.1007/978-1-4612-1506-6`.
- V. I. Arnold, *Geometrical Methods in the Theory of Ordinary Differential Equations*, Springer,
  1988. DOI: `10.1007/978-1-4612-1037-5`.
* Changyu Zhou, *Kovalevskaya exponents of the Riccati hierarchy*, arXiv:2511.16994 (2025)
  (source licensed under CC0 1.0).
-/

public section

namespace PaperLib.ODE

open Filter Metric Set
open scoped Matrix Topology NNReal

/-! ### 1. First-Order Holomorphic Linear ODE Systems on `Fin n → ℂ` -/

section ComplexLinearSystem

/-- `y : ℂ → Fin n → ℂ` is a solution on `S ⊆ ℂ` of the `n`-dimensional first-order complex linear
differential system `y'(z) = A(z) *ᵥ y(z)`, formulated via complex derivatives within `S`. -/
def IsComplexLinearSystemSolOn (n : ℕ) (A : ℂ → Matrix (Fin n) (Fin n) ℂ)
    (y : ℂ → Fin n → ℂ) (S : Set ℂ) : Prop :=
  ∀ z ∈ S, ∀ i : Fin n, HasDerivWithinAt (fun w ↦ y w i) ((A z *ᵥ y z) i) S z

/-- Definitional unfolding of `PaperLib.ODE.IsComplexLinearSystemSolOn`. -/
theorem isComplexLinearSystemSolOn_def (n : ℕ) (A : ℂ → Matrix (Fin n) (Fin n) ℂ)
    (y : ℂ → Fin n → ℂ) (S : Set ℂ) :
    IsComplexLinearSystemSolOn n A y S =
      (∀ z ∈ S, ∀ i : Fin n, HasDerivWithinAt (fun w ↦ y w i) ((A z *ᵥ y z) i) S z) := by rfl

@[grind =]
theorem isComplexLinearSystemSolOn_iff {n : ℕ} {A : ℂ → Matrix (Fin n) (Fin n) ℂ}
    {y : ℂ → Fin n → ℂ} {S : Set ℂ} :
    IsComplexLinearSystemSolOn n A y S ↔
      ∀ z ∈ S, ∀ i : Fin n, HasDerivWithinAt (fun w ↦ y w i) ((A z *ᵥ y z) i) S z := by rfl

/-- On an open set `U ⊆ ℂ`, solving `y'(z) = A(z) *ᵥ y(z)` within `U` is equivalent to entrywise
two-sided complex differentiability `HasDerivAt`. -/
theorem isComplexLinearSystemSolOn_of_isOpen_iff {n : ℕ} {A : ℂ → Matrix (Fin n) (Fin n) ℂ}
    {y : ℂ → Fin n → ℂ} {U : Set ℂ} (hU : IsOpen U) :
    IsComplexLinearSystemSolOn n A y U ↔
      ∀ z ∈ U, ∀ i : Fin n, HasDerivAt (fun w ↦ y w i) ((A z *ᵥ y z) i) z :=
  forall₂_congr fun _ hz ↦ forall_congr' fun _ ↦
    ⟨fun h ↦ h.hasDerivAt (hU.mem_nhds hz), fun h ↦ h.hasDerivWithinAt⟩

/-- Subset restriction for solutions of a first-order complex linear system. -/
theorem IsComplexLinearSystemSolOn.mono {n : ℕ} {A : ℂ → Matrix (Fin n) (Fin n) ℂ}
    {y : ℂ → Fin n → ℂ} {S T : Set ℂ} (hy : IsComplexLinearSystemSolOn n A y S) (hTS : T ⊆ S) :
    IsComplexLinearSystemSolOn n A y T :=
  fun z hz i ↦ (hy z (hTS hz) i).mono hTS

/-- The zero vector map solves every homogeneous complex linear differential system on `S`. -/
theorem IsComplexLinearSystemSolOn.zero (n : ℕ) (A : ℂ → Matrix (Fin n) (Fin n) ℂ) (S : Set ℂ) :
    IsComplexLinearSystemSolOn n A 0 S := fun z _ _ ↦ by
  simpa using hasDerivWithinAt_const z S (0 : ℂ)

/-- Pointwise sum of two solutions of a first-order complex linear system on `S`. -/
theorem IsComplexLinearSystemSolOn.add {n : ℕ} {A : ℂ → Matrix (Fin n) (Fin n) ℂ}
    {y₁ y₂ : ℂ → Fin n → ℂ} {S : Set ℂ} (hy₁ : IsComplexLinearSystemSolOn n A y₁ S)
    (hy₂ : IsComplexLinearSystemSolOn n A y₂ S) :
    IsComplexLinearSystemSolOn n A (y₁ + y₂) S := fun z hz i ↦ by
  simpa [Pi.add_apply, Matrix.mulVec_add] using (hy₁ z hz i).fun_add (hy₂ z hz i)

/-- Pointwise negation of a solution of a first-order complex linear system on `S`. -/
theorem IsComplexLinearSystemSolOn.neg {n : ℕ} {A : ℂ → Matrix (Fin n) (Fin n) ℂ}
    {y : ℂ → Fin n → ℂ} {S : Set ℂ} (hy : IsComplexLinearSystemSolOn n A y S) :
    IsComplexLinearSystemSolOn n A (-y) S := fun z hz i ↦ by
  simpa [Pi.neg_apply, Matrix.mulVec_neg] using (hy z hz i).fun_neg

/-- Pointwise difference of two solutions of a first-order complex linear system on `S`. -/
theorem IsComplexLinearSystemSolOn.sub {n : ℕ} {A : ℂ → Matrix (Fin n) (Fin n) ℂ}
    {y₁ y₂ : ℂ → Fin n → ℂ} {S : Set ℂ} (hy₁ : IsComplexLinearSystemSolOn n A y₁ S)
    (hy₂ : IsComplexLinearSystemSolOn n A y₂ S) :
    IsComplexLinearSystemSolOn n A (y₁ - y₂) S := by
  simpa [sub_eq_add_neg] using hy₁.add hy₂.neg

/-- Complex scalar multiplication of a solution of a first-order complex linear system on `S`. -/
theorem IsComplexLinearSystemSolOn.smul {n : ℕ} {A : ℂ → Matrix (Fin n) (Fin n) ℂ}
    {y : ℂ → Fin n → ℂ} {S : Set ℂ} (c : ℂ) (hy : IsComplexLinearSystemSolOn n A y S) :
    IsComplexLinearSystemSolOn n A (c • y) S := fun z hz i ↦ by
  simpa [Pi.smul_apply, Matrix.mulVec_smul, smul_eq_mul] using (hy z hz i).const_mul c

/-- Formal Taylor coefficients of the vector solution `y(z) = ∑ k, (z - z₀)^k • yc k` of
`y'(z) = A(z) *ᵥ y(z)` with `y(z₀) = y₀` when `A(z) = ∑ k, (z - z₀)^k • Fc k`. -/
private noncomputable def vecSeriesCoeff {n : ℕ} (Fc : ℕ → Matrix (Fin n) (Fin n) ℂ)
    (y₀ : Fin n → ℂ) : ℕ → Fin n → ℂ
  | 0 => y₀
  | k + 1 =>
    (((k + 1 : ℕ) : ℂ)⁻¹) • ∑ j ∈ Finset.range (k + 1), Fc j *ᵥ vecSeriesCoeff Fc y₀ (k - j)

/-- Cauchy majorant bound `‖vecSeriesCoeff Fc y₀ k i‖ ≤ B * ρ ^ k`. -/
private lemma vecSeriesCoeff_bound {n : ℕ} {Fc : ℕ → Matrix (Fin n) (Fin n) ℂ}
    {y₀ : Fin n → ℂ} {R M B ρ : ℝ}
    (hR : 0 < R) (hM : 0 ≤ M) (hB : 0 ≤ B) (hρR : R⁻¹ ≤ ρ) (hρM : (n : ℝ) * M ≤ ρ)
    (hy₀ : ∀ i : Fin n, ‖y₀ i‖ ≤ B)
    (hFc : ∀ k : ℕ, ∀ i j : Fin n, ‖Fc k i j‖ ≤ M * (R⁻¹) ^ k) :
    ∀ k : ℕ, ∀ i : Fin n, ‖vecSeriesCoeff Fc y₀ k i‖ ≤ B * ρ ^ k := by
  have hρ0 : 0 ≤ ρ := (inv_nonneg.mpr hR.le).trans hρR
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    cases k with
    | zero => intro i; simpa [vecSeriesCoeff] using hy₀ i
    | succ k =>
      intro i
      have hterm : ∀ j ∈ Finset.range (k + 1),
          ‖(Fc j *ᵥ vecSeriesCoeff Fc y₀ (k - j)) i‖ ≤ (n : ℝ) * M * B * ρ ^ k := by
        intro j hj
        have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        calc
          ‖(Fc j *ᵥ vecSeriesCoeff Fc y₀ (k - j)) i‖
              ≤ ∑ l : Fin n, ‖Fc j i l‖ * ‖vecSeriesCoeff Fc y₀ (k - j) l‖ := by
                simpa [Matrix.mulVec, dotProduct] using
                  norm_sum_le Finset.univ fun l ↦ Fc j i l * vecSeriesCoeff Fc y₀ (k - j) l
          _ ≤ ∑ _l : Fin n, (M * ρ ^ j) * (B * ρ ^ (k - j)) :=
            Finset.sum_le_sum fun l _ ↦ mul_le_mul
              ((hFc j i l).trans (mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ (inv_nonneg.mpr hR.le) hρR j) hM))
              (ih (k - j) (by omega) l) (norm_nonneg _) (mul_nonneg hM (pow_nonneg hρ0 _))
          _ = (n : ℝ) * M * B * ρ ^ k := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            rw [show (n : ℝ) * (M * ρ ^ j * (B * ρ ^ (k - j))) =
              (n : ℝ) * M * B * (ρ ^ j * ρ ^ (k - j)) by ring,
              ← pow_add, Nat.add_sub_of_le hjk]
      have hsum_le :
          ‖(∑ j ∈ Finset.range (k + 1), Fc j *ᵥ vecSeriesCoeff Fc y₀ (k - j)) i‖ ≤
            ((k + 1 : ℕ) : ℝ) * ((n : ℝ) * M * B * ρ ^ k) := by
        rw [Finset.sum_apply]
        exact (norm_sum_le _ _).trans ((Finset.sum_le_sum hterm).trans (by simp))
      have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      calc
        ‖vecSeriesCoeff Fc y₀ (k + 1) i‖
            = (((k + 1 : ℕ) : ℝ)⁻¹) *
                ‖(∑ j ∈ Finset.range (k + 1), Fc j *ᵥ vecSeriesCoeff Fc y₀ (k - j)) i‖ := by
              rw [vecSeriesCoeff, Pi.smul_apply, smul_eq_mul, norm_mul, norm_inv,
                Complex.norm_natCast]
        _ ≤ (((k + 1 : ℕ) : ℝ)⁻¹) * (((k + 1 : ℕ) : ℝ) * ((n : ℝ) * M * B * ρ ^ k)) := by gcongr
        _ = ((n : ℝ) * M) * (B * ρ ^ k) := by field_simp [hk1_pos.ne']
        _ ≤ ρ * (B * ρ ^ k) :=
              mul_le_mul_of_nonneg_right hρM (mul_nonneg hB (pow_nonneg hρ0 k))
        _ = B * ρ ^ (k + 1) := by rw [pow_succ']; ring

/-- Power-series analyticity helper on `Metric.ball z₀ δ` from geometric coefficient bounds. -/
private lemma analyticOnNhd_tsum_of_geom_bound {c : ℕ → ℂ} {z₀ : ℂ} {B ρ δ : ℝ}
    (hB : 0 ≤ B) (hρ : 0 < ρ) (hδ : 0 < δ) (hδρ : δ ≤ 1 / (2 * ρ))
    (hc : ∀ k : ℕ, ‖c k‖ ≤ B * ρ ^ k) :
    AnalyticOnNhd ℂ (fun z ↦ ∑' k : ℕ, (z - z₀) ^ k * c k) (ball z₀ δ) := by
  let δ_nn : ℝ≥0 := ⟨δ, hδ.le⟩
  let p : FormalMultilinearSeries ℂ ℂ ℂ := FormalMultilinearSeries.ofScalars ℂ c
  have hδρ_le : δ * ρ ≤ 1 := by
    have h1 : δ * (2 * ρ) ≤ 1 := (le_div_iff₀ (by positivity)).mp hδρ
    nlinarith
  have hrad : (δ_nn : ENNReal) ≤ p.radius := by
    refine FormalMultilinearSeries.le_radius_of_bound p B fun k ↦ ?_
    rw [FormalMultilinearSeries.ofScalars_norm ℂ c k]
    calc
      ‖c k‖ * (δ_nn : ℝ) ^ k ≤ (B * ρ ^ k) * δ ^ k :=
        mul_le_mul_of_nonneg_right (hc k) (pow_nonneg hδ.le k)
      _ = B * (δ * ρ) ^ k := by rw [mul_pow]; ring
      _ ≤ B * 1 ^ k :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hδρ_le k) hB
      _ = B := by simp
  have hfps : HasFPowerSeriesOnBall (fun z ↦ ∑' k : ℕ, (z - z₀) ^ k * c k) p z₀
      (δ_nn : ENNReal) := by
    refine ⟨hrad, ENNReal.coe_pos.mpr hδ, fun {w} hw ↦ ?_⟩
    rw [Metric.eball_coe, mem_ball, dist_zero_right] at hw
    have hwρ_lt : ‖w‖ * ρ < 1 := (mul_lt_mul_of_pos_right hw hρ).trans_le hδρ_le
    have hsumm : Summable fun k : ℕ ↦ w ^ k * c k :=
      Summable.of_norm_bounded
        ((summable_geometric_of_lt_one (by positivity) hwρ_lt).mul_left B) fun k ↦ by
        calc
          ‖w ^ k * c k‖ = ‖w‖ ^ k * ‖c k‖ := by rw [norm_mul, norm_pow]
          _ ≤ ‖w‖ ^ k * (B * ρ ^ k) := mul_le_mul_of_nonneg_left (hc k) (by positivity)
          _ = B * (‖w‖ * ρ) ^ k := by rw [mul_pow]; ring
    simpa only [add_sub_cancel_left, p, FormalMultilinearSeries.ofScalars_apply_eq,
      smul_eq_mul, mul_comm (c _)] using hsumm.hasSum
  have hana := hfps.analyticOnNhd
  rwa [Metric.eball_coe] at hana

/-- Termwise complex differentiation and Cauchy-product verification for `vecSeriesCoeff`. -/
private lemma hasDerivAt_tsum_vecSeriesCoeff {n : ℕ} {A : ℂ → Matrix (Fin n) (Fin n) ℂ}
    {Fc : ℕ → Matrix (Fin n) (Fin n) ℂ} {y₀ : Fin n → ℂ} {z₀ : ℂ} {R M B ρ δ : ℝ}
    (hR_pos : 0 < R) (hM0 : 0 ≤ M) (hB0 : 0 ≤ B) (hρ_pos : 0 < ρ) (hδ_le_R : δ ≤ R)
    (hδ_le_ρ : δ ≤ 1 / (2 * ρ)) (hR_inv : R⁻¹ ≤ ρ)
    (hFc : ∀ k : ℕ, ∀ i j : Fin n, ‖Fc k i j‖ ≤ M * (R⁻¹) ^ k)
    (hyc_bound : ∀ k : ℕ, ∀ i : Fin n, ‖vecSeriesCoeff Fc y₀ k i‖ ≤ B * ρ ^ k)
    (hA_hasSum : ∀ z ∈ ball z₀ R, ∀ i j : Fin n,
      HasSum (fun k ↦ (z - z₀) ^ k * Fc k i j) (A z i j))
    {z : ℂ} (hz : z ∈ ball z₀ δ) (i : Fin n) :
    HasDerivAt (fun w ↦ ∑' k : ℕ, (w - z₀) ^ k * vecSeriesCoeff Fc y₀ k i)
      ((A z *ᵥ fun j ↦ ∑' k : ℕ, (z - z₀) ^ k * vecSeriesCoeff Fc y₀ k j) i) z := by
  let yc := vecSeriesCoeff Fc y₀
  have hdist_lt : ‖z - z₀‖ < δ := by simpa [mem_ball, dist_eq_norm] using hz
  let r' : ℝ := (‖z - z₀‖ + δ) / 2
  have hr'_gt : ‖z - z₀‖ < r' := by dsimp [r']; linarith
  have hr'_lt : r' < δ := by dsimp [r']; linarith
  have hr'_pos : 0 < r' := (norm_nonneg _).trans_lt hr'_gt
  let q : ℝ := r' * ρ
  have hq0 : 0 ≤ q := mul_nonneg hr'_pos.le hρ_pos.le
  have hq_lt1 : q < 1 := by
    have h1 : r' * (2 * ρ) < 1 := (lt_div_iff₀ (by positivity)).mp (hr'_lt.trans_le hδ_le_ρ)
    dsimp [q]; linarith
  let u : ℕ → ℝ := fun k ↦ (k : ℝ) * B * ρ * q ^ (k - 1)
  have hu_summ : Summable u := by
    have h1 : Summable fun k : ℕ ↦ (k : ℝ) * q ^ k :=
      (hasSum_coe_mul_geometric_of_norm_lt_one (by rwa [Real.norm_of_nonneg hq0])).summable
    have h2 : Summable fun k : ℕ ↦ (B * ρ) * ((k + 1 : ℝ) * q ^ k) :=
      ((h1.add (summable_geometric_of_lt_one hq0 hq_lt1)).congr fun k ↦ by ring).mul_left (B * ρ)
    rw [← summable_nat_add_iff 1]
    exact h2.congr fun k ↦ by simp [u]; ring
  have hterm_d : ∀ (k : ℕ) (w : ℂ), w ∈ ball z₀ r' →
      HasDerivAt (fun ζ : ℂ ↦ (ζ - z₀) ^ k * yc k i)
        ((k : ℂ) * (w - z₀) ^ (k - 1) * yc k i) w := fun k w _ ↦ by
    simpa [mul_assoc] using (((hasDerivAt_id w).sub_const z₀).pow k).mul_const (yc k i)
  have hterm_b : ∀ (k : ℕ) (w : ℂ), w ∈ ball z₀ r' →
      ‖(k : ℂ) * (w - z₀) ^ (k - 1) * yc k i‖ ≤ u k := by
    intro k w hw
    cases k with
    | zero => simp [u]
    | succ l =>
      have hw_le : ‖w - z₀‖ ≤ r' :=
        (by simpa [mem_ball, dist_eq_norm] using hw : ‖w - z₀‖ < r').le
      calc
        ‖((l + 1 : ℕ) : ℂ) * (w - z₀) ^ l * yc (l + 1) i‖
            = ((l + 1 : ℕ) : ℝ) * ‖w - z₀‖ ^ l * ‖yc (l + 1) i‖ := by
              rw [norm_mul, norm_mul, norm_pow, Complex.norm_natCast]
        _ ≤ ((l + 1 : ℕ) : ℝ) * r' ^ l * (B * ρ ^ (l + 1)) := by
              have := hB0
              gcongr
              exact hyc_bound (l + 1) i
        _ = u (l + 1) := by simp only [u, q, Nat.add_sub_cancel, mul_pow, pow_succ']; ring
  have hg0 : Summable fun k : ℕ ↦ (z₀ - z₀) ^ k * yc k i :=
    summable_of_ne_finset_zero (s := {0}) fun k hk ↦ by
      simp [zero_pow (Finset.notMem_singleton.mp hk)]
  have hderiv_tsum := hasDerivAt_tsum_of_isPreconnected hu_summ Metric.isOpen_ball
    (convex_ball z₀ r').isPreconnected hterm_d hterm_b (Metric.mem_ball_self hr'_pos) hg0
    (Metric.mem_ball.mpr (by rwa [dist_eq_norm]))
  have hz_q : ‖z - z₀‖ * ρ < 1 := (mul_lt_mul_of_pos_right hr'_gt hρ_pos).trans hq_lt1
  have hR_nn : 0 ≤ R⁻¹ := inv_nonneg.mpr hR_pos.le
  have hA_abs : ∀ l : Fin n, Summable fun k : ℕ ↦ ‖(z - z₀) ^ k * Fc k i l‖ := fun l ↦
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ by
      calc
        ‖(z - z₀) ^ k * Fc k i l‖ = ‖z - z₀‖ ^ k * ‖Fc k i l‖ := by simp
        _ ≤ ‖z - z₀‖ ^ k * (M * (R⁻¹) ^ k) :=
          mul_le_mul_of_nonneg_left (hFc k i l) (by positivity)
        _ ≤ ‖z - z₀‖ ^ k * (M * ρ ^ k) := by gcongr
        _ = M * (‖z - z₀‖ * ρ) ^ k := by rw [mul_pow]; ring)
      ((summable_geometric_of_lt_one (by positivity) hz_q).mul_left M)
  have hyc_abs : ∀ l : Fin n, Summable fun k : ℕ ↦ ‖(z - z₀) ^ k * yc k l‖ := fun l ↦
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ by
      calc
        ‖(z - z₀) ^ k * yc k l‖ = ‖z - z₀‖ ^ k * ‖yc k l‖ := by simp
        _ ≤ ‖z - z₀‖ ^ k * (B * ρ ^ k) :=
          mul_le_mul_of_nonneg_left (hyc_bound k l) (by positivity)
        _ = B * (‖z - z₀‖ * ρ) ^ k := by rw [mul_pow]; ring)
      ((summable_geometric_of_lt_one (by positivity) hz_q).mul_left B)
  have hshift : (∑' k : ℕ, (k : ℂ) * (z - z₀) ^ (k - 1) * yc k i) =
      ∑' k : ℕ, ((k + 1 : ℕ) : ℂ) * (z - z₀) ^ k * yc (k + 1) i := by
    have hsumm : Summable fun k : ℕ ↦ (k : ℂ) * (z - z₀) ^ (k - 1) * yc k i :=
      Summable.of_norm_bounded hu_summ fun k ↦
        hterm_b k z (Metric.mem_ball.mpr (by rwa [dist_eq_norm]))
    rw [hsumm.tsum_eq_zero_add]; simp
  have hterm_eq : ∀ k : ℕ,
      ((k + 1 : ℕ) : ℂ) * (z - z₀) ^ k * yc (k + 1) i =
        ∑ l : Fin n, ∑ j ∈ Finset.range (k + 1),
          ((z - z₀) ^ j * Fc j i l) * ((z - z₀) ^ (k - j) * yc (k - j) l) := by
    intro k
    have hk1_ne : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    simp only [yc, vecSeriesCoeff, Pi.smul_apply, Finset.sum_apply, Matrix.mulVec,
      dotProduct, smul_eq_mul]
    have hcancel : ((k + 1 : ℕ) : ℂ) * (z - z₀) ^ k *
        (((k + 1 : ℕ) : ℂ)⁻¹ *
          ∑ j ∈ Finset.range (k + 1), ∑ l : Fin n, Fc j i l * yc (k - j) l) =
        (z - z₀) ^ k * ∑ j ∈ Finset.range (k + 1), ∑ l : Fin n, Fc j i l * yc (k - j) l := by
      field_simp [hk1_ne]
    rw [hcancel, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [show (z - z₀) ^ k = (z - z₀) ^ j * (z - z₀) ^ (k - j) by
      rw [← pow_add, Nat.add_sub_of_le hjk]]
    ring
  have hcauchy : ∀ l : Fin n,
      (∑' k : ℕ, ∑ j ∈ Finset.range (k + 1),
        ((z - z₀) ^ j * Fc j i l) * ((z - z₀) ^ (k - j) * yc (k - j) l)) =
      A z i l * ∑' k : ℕ, (z - z₀) ^ k * yc k l := fun l ↦ by
    rw [← tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm (hA_abs l) (hyc_abs l),
      (hA_hasSum z (Metric.ball_subset_ball hδ_le_R hz) i l).tsum_eq]
  have hsumm_c : ∀ l : Fin n,
      Summable fun k : ℕ ↦ ∑ j ∈ Finset.range (k + 1),
        ((z - z₀) ^ j * Fc j i l) * ((z - z₀) ^ (k - j) * yc (k - j) l) :=
    fun l ↦ (hasSum_sum_range_mul_of_summable_norm (hA_abs l) (hyc_abs l)).summable
  have hderiv_eq : (∑' k : ℕ, (k : ℂ) * (z - z₀) ^ (k - 1) * yc k i) =
      (A z *ᵥ fun j ↦ ∑' k : ℕ, (z - z₀) ^ k * yc k j) i := by
    rw [hshift]
    simp_rw [hterm_eq]
    rw [Summable.tsum_finsetSum (fun l _ ↦ hsumm_c l)]
    simp_rw [hcauchy]
    simp [Matrix.mulVec, dotProduct]
  rwa [hderiv_eq] at hderiv_tsum

/-- Local Cauchy existence for `n × n` holomorphic linear differential systems: around any point
`z₀ ∈ U` of an open set `U ⊆ ℂ` where `A` is entrywise complex-analytic, there exists an open disk
`Metric.ball z₀ δ ⊆ U` carrying an entrywise complex-analytic solution `y` of
`y'(z) = A(z) *ᵥ y(z)` with `y(z₀) = y₀`. -/
theorem exists_analyticOnNhd_ball_complex_linear_system {n : ℕ} {U : Set ℂ} (hU : IsOpen U)
    {A : ℂ → Matrix (Fin n) (Fin n) ℂ} (hA : ∀ i j : Fin n, AnalyticOnNhd ℂ (fun z ↦ A z i j) U)
    {z₀ : ℂ} (hz₀ : z₀ ∈ U) (y₀ : Fin n → ℂ) :
    ∃ δ > 0, ball z₀ δ ⊆ U ∧ ∃ y : ℂ → Fin n → ℂ, y z₀ = y₀ ∧
      (∀ i : Fin n, AnalyticOnNhd ℂ (fun z ↦ y z i) (ball z₀ δ)) ∧
      ∀ z ∈ ball z₀ δ, ∀ i : Fin n, HasDerivAt (fun w ↦ y w i) ((A z *ᵥ y z) i) z := by
  obtain ⟨rU, hrU_pos, hrU_sub⟩ := Metric.isOpen_iff.mp hU z₀ hz₀
  cases n with
  | zero =>
    exact ⟨rU, hrU_pos, hrU_sub, fun _ ↦ y₀, rfl, fun i ↦ Fin.elim0 i, fun _ _ i ↦ Fin.elim0 i⟩
  | succ m =>
    let N := m + 1
    choose p rad hrad using fun i j : Fin N ↦ hA i j z₀ hz₀
    have huniv_ne : (Finset.univ : Finset (Fin N × Fin N)).Nonempty := Finset.univ_nonempty
    let radMin : ENNReal :=
      min (ENNReal.ofReal rU) (Finset.inf' Finset.univ huniv_ne fun ij ↦ rad ij.1 ij.2)
    have hmin_pos : 0 < radMin := by
      simp only [radMin, lt_min_iff, ENNReal.ofReal_pos, Finset.lt_inf'_iff]
      exact ⟨hrU_pos, fun ij _ ↦ (hrad ij.1 ij.2).r_pos⟩
    obtain ⟨R_en, hR_pos_en, hR_lt_en⟩ := exists_between hmin_pos
    have hR_lt_top : R_en < ⊤ :=
      lt_of_le_of_lt ((hR_lt_en.trans_le (min_le_left _ _)).le) ENNReal.ofReal_lt_top
    have hR_ne_top : R_en ≠ ⊤ := hR_lt_top.ne
    let R : ℝ := R_en.toReal
    have hR_pos : 0 < R := ENNReal.toReal_pos hR_pos_en.ne' hR_ne_top
    have hR_lt_rU : R < rU := by
      have h1 : R_en < ENNReal.ofReal rU := hR_lt_en.trans_le (min_le_left _ _)
      rw [← ENNReal.ofReal_toReal hR_ne_top] at h1
      exact (ENNReal.ofReal_lt_ofReal_iff hrU_pos).mp h1
    have hR_lt_rad : ∀ i j : Fin N, ENNReal.ofReal R < rad i j := fun i j ↦ by
      rw [ENNReal.ofReal_toReal hR_ne_top]
      exact (hR_lt_en.trans_le (min_le_right _ _)).trans_le
        (Finset.inf'_le (fun ij : Fin N × Fin N ↦ rad ij.1 ij.2) (Finset.mem_univ (i, j)))
    let Fc : ℕ → Matrix (Fin N) (Fin N) ℂ := fun k ↦ Matrix.of fun i j ↦ p i j k (fun _ ↦ 1)
    have hA_hasSum : ∀ z ∈ ball z₀ R, ∀ i j : Fin N,
        HasSum (fun k ↦ (z - z₀) ^ k * Fc k i j) (A z i j) := by
      intro z hz i j
      have heb : z ∈ Metric.eball z₀ (rad i j) := by
        rw [Metric.mem_eball, edist_dist]
        exact (ENNReal.ofReal_lt_ofReal_iff hR_pos).mpr (mem_ball.mp hz) |>.trans (hR_lt_rad i j)
      convert (hrad i j).hasSum_sub heb using 1
      ext k
      have h1 : (fun _ : Fin k ↦ z - z₀) = fun _ : Fin k ↦ (z - z₀) • (1 : ℂ) := by ext _; simp
      simp [Fc, h1, ContinuousMultilinearMap.map_smul_univ, Finset.prod_const, smul_eq_mul]
    have hFc_bound_ij : ∀ i j : Fin N, ∃ Mij ≥ (0 : ℝ), ∀ k, ‖Fc k i j‖ ≤ Mij * (R⁻¹) ^ k := by
      intro i j
      have heb : z₀ + (R : ℂ) ∈ Metric.eball z₀ (rad i j) := by
        rw [Metric.mem_eball, edist_dist, dist_eq_norm, add_sub_cancel_left, Complex.norm_real,
          Real.norm_of_nonneg hR_pos.le]
        exact hR_lt_rad i j
      have hs : HasSum (fun k ↦ (p i j k) (fun _ ↦ (R : ℂ))) (A (z₀ + (R : ℂ)) i j) := by
        simpa [add_sub_cancel_left] using (hrad i j).hasSum_sub heb
      have htend : Tendsto (fun k ↦ ‖(p i j k) (fun _ ↦ (R : ℂ))‖) atTop (𝓝 0) := by
        have h0 := Summable.tendsto_cofinite_zero hs.summable
        rw [Nat.cofinite_eq_atTop] at h0
        simpa using h0.norm
      obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp htend) 1 zero_lt_one
      let Mij : ℝ := max 1
        ((Finset.sup (Finset.range K) (fun k ↦ ‖(R : ℂ) ^ k * Fc k i j‖₊) : NNReal) : ℝ)
      refine ⟨Mij, by positivity, fun k ↦ ?_⟩
      have hterm : ‖(R : ℂ) ^ k * Fc k i j‖ ≤ Mij := by
        by_cases hk : k < K
        · exact (NNReal.coe_le_coe.mpr (Finset.le_sup
            (f := fun l ↦ ‖(R : ℂ) ^ l * Fc l i j‖₊) (Finset.mem_range.mpr hk))).trans
            (le_max_right _ _)
        · have h1 := hK k (not_lt.mp hk)
          rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at h1
          have h2 : (fun _ : Fin k ↦ (R : ℂ)) = fun _ : Fin k ↦ (R : ℂ) • (1 : ℂ) := by
            ext _; simp
          have hsmul : (p i j k) (fun _ ↦ (R : ℂ)) = (R : ℂ) ^ k * Fc k i j := by
            rw [h2, ContinuousMultilinearMap.map_smul_univ]
            simp [Fc, Finset.prod_const, smul_eq_mul]
          rw [← hsmul]
          exact h1.le.trans (le_max_left _ _)
      have hRk_pos : (0 : ℝ) < R ^ k := pow_pos hR_pos k
      have hnorm : R ^ k * ‖Fc k i j‖ ≤ Mij := by
        simpa [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hR_pos.le] using hterm
      calc
        ‖Fc k i j‖ = (R ^ k * ‖Fc k i j‖) * (R⁻¹) ^ k := by rw [inv_pow]; field_simp [hRk_pos.ne']
        _ ≤ Mij * (R⁻¹) ^ k :=
          mul_le_mul_of_nonneg_right hnorm (pow_nonneg (inv_nonneg.mpr hR_pos.le) k)
    choose Mij hMij0 hMij using hFc_bound_ij
    let M : ℝ := Finset.sup' Finset.univ huniv_ne fun ij ↦ Mij ij.1 ij.2
    have hM0 : 0 ≤ M := (hMij0 0 0).trans
      (Finset.le_sup' (fun ij : Fin N × Fin N ↦ Mij ij.1 ij.2) (Finset.mem_univ (0, 0)))
    have hFc : ∀ k : ℕ, ∀ i j : Fin N, ‖Fc k i j‖ ≤ M * (R⁻¹) ^ k := fun k i j ↦
      (hMij i j k).trans (mul_le_mul_of_nonneg_right
        (Finset.le_sup' (fun ij : Fin N × Fin N ↦ Mij ij.1 ij.2) (Finset.mem_univ (i, j)))
        (pow_nonneg (inv_nonneg.mpr hR_pos.le) k))
    let B : ℝ := max 1 (Finset.sup' Finset.univ Finset.univ_nonempty fun i : Fin N ↦ ‖y₀ i‖)
    have hB0 : 0 ≤ B := zero_le_one.trans (le_max_left _ _)
    have hy₀_le : ∀ i : Fin N, ‖y₀ i‖ ≤ B := fun i ↦
      (Finset.le_sup' (fun l : Fin N ↦ ‖y₀ l‖) (Finset.mem_univ i)).trans (le_max_right _ _)
    let ρ : ℝ := max R⁻¹ ((N : ℝ) * M)
    have hρ_pos : 0 < ρ := (inv_pos.mpr hR_pos).trans_le (le_max_left _ _)
    let yc : ℕ → Fin N → ℂ := vecSeriesCoeff Fc y₀
    have hyc_bound : ∀ k : ℕ, ∀ i : Fin N, ‖yc k i‖ ≤ B * ρ ^ k :=
      vecSeriesCoeff_bound hR_pos hM0 hB0 (le_max_left _ _) (le_max_right _ _) hy₀_le hFc
    let δ : ℝ := min R (1 / (2 * ρ))
    have hδ_pos : 0 < δ := lt_min hR_pos (by positivity)
    let y : ℂ → Fin N → ℂ := fun z i ↦ ∑' k : ℕ, (z - z₀) ^ k * yc k i
    have hy_z₀ : y z₀ = y₀ := by
      ext i
      have hsum : (∑' k : ℕ, (z₀ - z₀) ^ k * yc k i) = yc 0 i :=
        tsum_eq_single 0 (fun k hk ↦ by simp [zero_pow hk]) |>.trans (by simp)
      simpa [y, yc, vecSeriesCoeff] using hsum
    exact ⟨δ, hδ_pos,
      (Metric.ball_subset_ball ((min_le_left _ _).trans hR_lt_rU.le)).trans hrU_sub,
      y, hy_z₀,
      fun i ↦ analyticOnNhd_tsum_of_geom_bound hB0 hρ_pos hδ_pos (min_le_right _ _)
        (fun k ↦ hyc_bound k i),
      fun z hz i ↦ hasDerivAt_tsum_vecSeriesCoeff hR_pos hM0 hB0 hρ_pos (min_le_left _ _)
        (min_le_right _ _) (le_max_left _ _) hFc hyc_bound hA_hasSum hz i⟩

/-- Germ Cauchy existence for `n × n` holomorphic linear differential systems: if `A` is entrywise
complex-analytic at `z₀`, then for any initial vector `y₀ : Fin n → ℂ` there exists a map `y` with
`y z₀ = y₀` that is entrywise complex-analytic at `z₀` and solves `y'(z) = A(z) *ᵥ y(z)` near
`z₀`. -/
theorem exists_analyticAt_complex_linear_system {n : ℕ}
    {A : ℂ → Matrix (Fin n) (Fin n) ℂ} {z₀ : ℂ}
    (hA : ∀ i j : Fin n, AnalyticAt ℂ (fun z ↦ A z i j) z₀) (y₀ : Fin n → ℂ) :
    ∃ y : ℂ → Fin n → ℂ, y z₀ = y₀ ∧
      (∀ i : Fin n, AnalyticAt ℂ (fun z ↦ y z i) z₀) ∧
      ∀ᶠ z in 𝓝 z₀, ∀ i : Fin n, HasDerivAt (fun w ↦ y w i) ((A z *ᵥ y z) i) z := by
  cases n with
  | zero =>
    exact ⟨fun _ ↦ y₀, rfl, fun i ↦ Fin.elim0 i, Eventually.of_forall fun _ i ↦ Fin.elim0 i⟩
  | succ m =>
    let N := m + 1
    choose r hr_pos hr_ana using fun i j : Fin N ↦ (hA i j).exists_ball_analyticOnNhd
    let R : ℝ := Finset.inf' Finset.univ Finset.univ_nonempty fun ij : Fin N × Fin N ↦ r ij.1 ij.2
    have hR_pos : 0 < R := (Finset.lt_inf'_iff _).mpr fun ij _ ↦ hr_pos ij.1 ij.2
    have hA_ball : ∀ i j : Fin N, AnalyticOnNhd ℂ (fun z ↦ A z i j) (ball z₀ R) := fun i j ↦
      (hr_ana i j).mono (Metric.ball_subset_ball
        (Finset.inf'_le (fun ij : Fin N × Fin N ↦ r ij.1 ij.2) (Finset.mem_univ (i, j))))
    obtain ⟨δ, hδ_pos, _, y, hy₀, hy_ana, hy_deriv⟩ :=
      exists_analyticOnNhd_ball_complex_linear_system isOpen_ball hA_ball
        (mem_ball_self hR_pos) y₀
    exact ⟨y, hy₀, fun i ↦ hy_ana i z₀ (mem_ball_self hδ_pos),
      Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self hδ_pos)) hy_deriv⟩

/-- Complex-to-real chain rule along a differentiable curve `γ : ℝ → ℂ`. -/
private lemma hasDerivAt_complex_comp_real {g : ℂ → ℂ} {g' : ℂ} {γ : ℝ → ℂ} {γ' : ℂ} {t : ℝ}
    (hg : HasDerivAt g g' (γ t)) (hγ : HasDerivAt γ γ' t) :
    HasDerivAt (fun u ↦ g (γ u)) (γ' * g') t := by
  have h1 := (hg.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t hγ
  have heq : (ContinuousLinearMap.toSpanSingleton ℂ g').restrictScalars ℝ γ' = γ' * g' :=
    smul_eq_mul γ' g'
  rwa [heq] at h1

/-- Radial segment Grönwall uniqueness helper under a row-sum bound along the segment from `z₀`
to `z`. -/
private lemma eq_at_of_complex_linear_system_segment {n : ℕ} {z₀ z : ℂ} {δ C : ℝ}
    (hδ : 0 < δ) (hz : z ∈ ball z₀ δ) (hC : 0 ≤ C)
    {A : ℂ → Matrix (Fin n) (Fin n) ℂ} {y₁ y₂ : ℂ → Fin n → ℂ}
    (hy₁ : ∀ w ∈ ball z₀ δ, ∀ i : Fin n, HasDerivAt (fun ζ ↦ y₁ ζ i) ((A w *ᵥ y₁ w) i) w)
    (hy₂ : ∀ w ∈ ball z₀ δ, ∀ i : Fin n, HasDerivAt (fun ζ ↦ y₂ ζ i) ((A w *ᵥ y₂ w) i) w)
    (h0 : y₁ z₀ = y₂ z₀)
    (hA_seg : ∀ t ∈ Icc (0 : ℝ) 1, ∀ i : Fin n,
      ∑ j : Fin n, ‖A (z₀ + (t : ℂ) * (z - z₀)) i j‖ ≤ C) :
    y₁ z = y₂ z := by
  let γ : ℝ → ℂ := fun t ↦ z₀ + (t : ℂ) * (z - z₀)
  have hγ_mem : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ ball z₀ δ := by
    intro t ht
    have hconv := (convex_ball z₀ δ) (mem_ball_self hδ) hz (sub_nonneg.mpr ht.2) ht.1
      (sub_add_cancel 1 t)
    convert hconv using 1
    simp [γ, Complex.real_smul]
    ring
  have hγ_deriv : ∀ t : ℝ, HasDerivAt γ (z - z₀) t := fun t ↦ by
    simpa [γ] using ((Complex.ofRealCLM.hasFDerivAt (x := t)).hasDerivAt.mul_const
      (z - z₀)).const_add z₀
  let f : ℝ → Fin n → ℂ := fun t ↦ y₁ (γ t) - y₂ (γ t)
  let f' : ℝ → Fin n → ℂ := fun t i ↦ (z - z₀) * ((A (γ t) *ᵥ f t) i)
  have hf_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt f (f' t) t := fun t ht ↦ by
    rw [hasDerivAt_pi]
    intro i
    have hd₁ := hasDerivAt_complex_comp_real (hy₁ (γ t) (hγ_mem t ht) i) (hγ_deriv t)
    have hd₂ := hasDerivAt_complex_comp_real (hy₂ (γ t) (hγ_mem t ht) i) (hγ_deriv t)
    simpa [f, f', Pi.sub_apply, Matrix.mulVec_sub, mul_sub] using hd₁.fun_sub hd₂
  have hf_cont : ContinuousOn f (Icc 0 1) := fun t ht ↦
    (hf_deriv t ht).continuousAt.continuousWithinAt
  have hf_right : ∀ t ∈ Ico (0 : ℝ) 1, HasDerivWithinAt f (f' t) (Ici t) t := fun t ht ↦
    (hf_deriv t (Ico_subset_Icc_self ht)).hasDerivWithinAt
  have hf0 : f 0 = 0 := by simp [f, γ, h0]
  let K : ℝ := ‖z - z₀‖ * C
  have hbound : ∀ t ∈ Ico (0 : ℝ) 1, ‖f' t‖ ≤ K * ‖f t‖ := by
    intro t ht
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro i
    calc
      ‖f' t i‖ = ‖z - z₀‖ * ‖∑ j : Fin n, A (γ t) i j * f t j‖ := by
        simp [f', Matrix.mulVec, dotProduct]
      _ ≤ ‖z - z₀‖ * ∑ j : Fin n, ‖A (γ t) i j‖ * ‖f t j‖ := by
        gcongr
        simpa using norm_sum_le Finset.univ fun j ↦ A (γ t) i j * f t j
      _ ≤ ‖z - z₀‖ * ∑ j : Fin n, ‖A (γ t) i j‖ * ‖f t‖ := by
        gcongr with j
        exact norm_le_pi_norm (f t) j
      _ = ‖z - z₀‖ * ((∑ j : Fin n, ‖A (γ t) i j‖) * ‖f t‖) := by rw [Finset.sum_mul]
      _ ≤ ‖z - z₀‖ * (C * ‖f t‖) := by
        gcongr
        exact hA_seg t (Ico_subset_Icc_self ht) i
      _ = K * ‖f t‖ := by dsimp [K]; ring
  have hf1 : f 1 = 0 :=
    eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right hf_cont hf_right hf0 hbound 1
      ⟨zero_le_one, le_rfl⟩
  have hγ1 : γ 1 = z := by simp [γ]
  exact sub_eq_zero.mp (by simpa [f, hγ1] using hf1)

/-- Uniqueness on an open ball `Metric.ball z₀ δ` for `n × n` complex linear differential systems
`y'(z) = A(z) *ᵥ y(z)` with entrywise continuous coefficient matrix `A`. -/
theorem eqOn_ball_of_complex_linear_system {n : ℕ} {z₀ : ℂ} {δ : ℝ} (hδ : 0 < δ)
    {A : ℂ → Matrix (Fin n) (Fin n) ℂ}
    (hA : ∀ i j : Fin n, ContinuousOn (fun z ↦ A z i j) (ball z₀ δ))
    {y₁ y₂ : ℂ → Fin n → ℂ}
    (hy₁ : ∀ z ∈ ball z₀ δ, ∀ i : Fin n, HasDerivAt (fun w ↦ y₁ w i) ((A z *ᵥ y₁ z) i) z)
    (hy₂ : ∀ z ∈ ball z₀ δ, ∀ i : Fin n, HasDerivAt (fun w ↦ y₂ w i) ((A z *ᵥ y₂ z) i) z)
    (h0 : y₁ z₀ = y₂ z₀) :
    EqOn y₁ y₂ (ball z₀ δ) := by
  intro z hz
  let γ : ℝ → ℂ := fun t ↦ z₀ + (t : ℂ) * (z - z₀)
  have hγ_cont : ContinuousOn γ (Icc 0 1) :=
    (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn
  have hγ_maps : MapsTo γ (Icc 0 1) (ball z₀ δ) := by
    intro t ht
    have hconv := (convex_ball z₀ δ) (mem_ball_self hδ) hz (sub_nonneg.mpr ht.2) ht.1
      (sub_add_cancel 1 t)
    convert hconv using 1
    simp [γ, Complex.real_smul]
    ring
  choose Cij hCij using fun i j : Fin n ↦
    isCompact_Icc.exists_bound_of_continuousOn (((hA i j).comp hγ_cont hγ_maps).norm)
  let C : ℝ := ∑ i : Fin n, ∑ j : Fin n, max (Cij i j) 0
  have hC0 : 0 ≤ C := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ le_max_right _ _
  refine eq_at_of_complex_linear_system_segment hδ hz hC0 hy₁ hy₂ h0 fun t ht i ↦ ?_
  have hrow : ∑ j : Fin n, ‖A (γ t) i j‖ ≤ ∑ j : Fin n, max (Cij i j) 0 :=
    Finset.sum_le_sum fun j _ ↦ by
      have h1 := hCij i j t ht
      rw [Real.norm_of_nonneg (norm_nonneg _)] at h1
      exact h1.trans (le_max_left _ _)
  exact hrow.trans (Finset.single_le_sum
    (fun l _ ↦ Finset.sum_nonneg fun _ _ ↦ le_max_right _ _) (Finset.mem_univ i))

/-- Germ uniqueness for `n × n` complex linear differential systems `y'(z) = A(z) *ᵥ y(z)` assuming
entrywise continuity of `A` at the base point `z₀`. -/
theorem eventuallyEq_of_complex_linear_system {n : ℕ} {z₀ : ℂ}
    {A : ℂ → Matrix (Fin n) (Fin n) ℂ}
    (hA : ∀ i j : Fin n, ContinuousAt (fun z ↦ A z i j) z₀)
    {y₁ y₂ : ℂ → Fin n → ℂ}
    (hy₁ : ∀ᶠ z in 𝓝 z₀, ∀ i : Fin n, HasDerivAt (fun w ↦ y₁ w i) ((A z *ᵥ y₁ z) i) z)
    (hy₂ : ∀ᶠ z in 𝓝 z₀, ∀ i : Fin n, HasDerivAt (fun w ↦ y₂ w i) ((A z *ᵥ y₂ z) i) z)
    (h0 : y₁ z₀ = y₂ z₀) :
    y₁ =ᶠ[𝓝 z₀] y₂ := by
  have hA_bdd : ∀ᶠ z in 𝓝 z₀, ∀ i j : Fin n, ‖A z i j‖ ≤ ‖A z₀ i j‖ + 1 := by
    rw [eventually_all]; intro i; rw [eventually_all]; intro j
    filter_upwards [(hA i j).tendsto (Metric.ball_mem_nhds (A z₀ i j) zero_lt_one)] with z hz
    rw [mem_preimage, mem_ball, dist_eq_norm] at hz
    linarith [norm_sub_norm_le (A z i j) (A z₀ i j)]
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.eventually_nhds_iff_ball.mp (hA_bdd.and (hy₁.and hy₂))
  let C : ℝ := ∑ i : Fin n, ∑ j : Fin n, (‖A z₀ i j‖ + 1)
  have hC0 : 0 ≤ C := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity
  refine Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self hδ_pos)) fun z hz ↦ ?_
  refine eq_at_of_complex_linear_system_segment hδ_pos hz hC0
    (fun w hw ↦ (hball w hw).2.1) (fun w hw ↦ (hball w hw).2.2) h0 fun t ht i ↦ ?_
  have hγ_mem : z₀ + (t : ℂ) * (z - z₀) ∈ ball z₀ δ := by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg ht.1]
    have hz_lt : ‖z - z₀‖ < δ := by simpa [mem_ball, dist_eq_norm] using hz
    nlinarith [ht.2, norm_nonneg (z - z₀)]
  have hrow : ∑ j : Fin n, ‖A (z₀ + (t : ℂ) * (z - z₀)) i j‖ ≤ ∑ j : Fin n, (‖A z₀ i j‖ + 1) :=
    Finset.sum_le_sum fun j _ ↦ (hball _ hγ_mem).1 i j
  have hcol : ∑ j : Fin n, (‖A z₀ i j‖ + 1) ≤ C :=
    Finset.single_le_sum (f := fun l : Fin n ↦ ∑ j : Fin n, (‖A z₀ l j‖ + 1))
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity) (Finset.mem_univ i)
  exact hrow.trans hcol

end ComplexLinearSystem

/-! ### 2. Scalar `n`-th Order Holomorphic Linear Cauchy Problem -/

section ScalarLinearODE

/-- The `n × n` companion matrix associated with the scalar `n`-th order linear differential
equation `ψ^{(n)}(z) + ∑ j : Fin n, a j z * ψ^{(j)}(z) = 0`, having `1` on the superdiagonal in
rows `i.1 + 1 < n` and `-a j z` across the final row `i.1 + 1 = n`. -/
def companionMatrix (n : ℕ) (a : Fin n → ℂ → ℂ) (z : ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j ↦
    if i.val + 1 < n then (if j.val = i.val + 1 then 1 else 0) else -a j z

/-- Definitional unfolding of `PaperLib.ODE.companionMatrix`. -/
theorem companionMatrix_def (n : ℕ) (a : Fin n → ℂ → ℂ) (z : ℂ) :
    companionMatrix n a z = Matrix.of fun i j ↦
      if i.val + 1 < n then (if j.val = i.val + 1 then 1 else 0) else -a j z := by rfl

@[simp, grind =]
theorem companionMatrix_apply (n : ℕ) (a : Fin n → ℂ → ℂ) (z : ℂ) (i j : Fin n) :
    companionMatrix n a z i j =
      if i.val + 1 < n then (if j.val = i.val + 1 then 1 else 0) else -a j z := by rfl

/-- On sub-top rows `i.1 + 1 < n`, multiplying `PaperLib.ODE.companionMatrix n a z` by `v` shifts
to `v ⟨i.1 + 1, hi⟩`. -/
theorem companionMatrix_mulVec_apply_of_lt {n : ℕ} (a : Fin n → ℂ → ℂ) (z : ℂ)
    (v : Fin n → ℂ) {i : Fin n} (hi : i.val + 1 < n) :
    (companionMatrix n a z *ᵥ v) i = v ⟨i.val + 1, hi⟩ := by
  simp only [Matrix.mulVec, dotProduct, companionMatrix_apply, hi, ↓reduceIte]
  rw [Finset.sum_eq_single ⟨i.val + 1, hi⟩]
  · simp
  · intro j _ hj
    have hj_ne : j.val ≠ i.val + 1 := fun h ↦ hj (Fin.ext h)
    simp [hj_ne]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- On the final row `¬ (i.1 + 1 < n)`, multiplying `PaperLib.ODE.companionMatrix n a z` by `v`
evaluates `-∑ j : Fin n, a j z * v j`. -/
theorem companionMatrix_mulVec_apply_of_not_lt {n : ℕ} (a : Fin n → ℂ → ℂ) (z : ℂ)
    (v : Fin n → ℂ) {i : Fin n} (hi : ¬ (i.val + 1 < n)) :
    (companionMatrix n a z *ᵥ v) i = -∑ j : Fin n, a j z * v j := by
  simp [Matrix.mulVec, dotProduct, companionMatrix_apply, hi, Finset.sum_neg_distrib]

/-- Iterated derivatives of a complex-analytic function on an open set remain complex-analytic on
that open set. -/
private lemma analyticOnNhd_iteratedDeriv {U : Set ℂ} {ψ : ℂ → ℂ} (hψ : AnalyticOnNhd ℂ ψ U) :
    ∀ k : ℕ, AnalyticOnNhd ℂ (iteratedDeriv k ψ) U
  | 0 => by simpa using hψ
  | k + 1 => by rw [iteratedDeriv_succ]; exact (analyticOnNhd_iteratedDeriv hψ k).deriv

/-- Companion-system jet reduction: if `ψ` is complex-analytic on an open set `U ⊆ ℂ` and solves
`iteratedDeriv n ψ z + ∑ j : Fin n, a j z * iteratedDeriv j.1 ψ z = 0` on `U`, then its jet map
`z ↦ (fun j : Fin n ↦ iteratedDeriv j.1 ψ z)` solves the companion linear system on `U`. -/
theorem hasDerivAt_jet_of_scalar_linear_ode {n : ℕ} {U : Set ℂ} {a : Fin n → ℂ → ℂ}
    {ψ : ℂ → ℂ} (hψ : AnalyticOnNhd ℂ ψ U)
    (heq : ∀ z ∈ U, iteratedDeriv n ψ z + ∑ j : Fin n, a j z * iteratedDeriv j.val ψ z = 0) :
    ∀ z ∈ U, ∀ i : Fin n,
      HasDerivAt (fun w ↦ iteratedDeriv i.val ψ w)
        ((companionMatrix n a z *ᵥ fun j : Fin n ↦ iteratedDeriv j.val ψ z) i) z := by
  intro z hz i
  have hd : HasDerivAt (iteratedDeriv i.val ψ) (iteratedDeriv (i.val + 1) ψ z) z := by
    rw [iteratedDeriv_succ]
    exact ((analyticOnNhd_iteratedDeriv hψ i.val) z hz).differentiableAt.hasDerivAt
  by_cases hi : i.val + 1 < n
  · rwa [companionMatrix_mulVec_apply_of_lt a z _ hi]
  · have hin : i.val + 1 = n := by omega
    rw [hin] at hd
    rw [companionMatrix_mulVec_apply_of_not_lt a z _ hi]
    rwa [eq_neg_of_add_eq_zero_left (heq z hz)] at hd

/-- Local holomorphic existence for scalar `n`-th order linear Cauchy problems (`1 ≤ n`) on an open
set `U ⊆ ℂ` with complex-analytic coefficients `a j`. -/
theorem exists_analyticOnNhd_ball_scalar_linear_ode {n : ℕ} (hn : 1 ≤ n)
    {U : Set ℂ} (hU : IsOpen U) {a : Fin n → ℂ → ℂ}
    (ha : ∀ j : Fin n, AnalyticOnNhd ℂ (a j) U) {z₀ : ℂ} (hz₀ : z₀ ∈ U) (v₀ : Fin n → ℂ) :
    ∃ δ > 0, ball z₀ δ ⊆ U ∧ ∃ ψ : ℂ → ℂ,
      AnalyticOnNhd ℂ ψ (ball z₀ δ) ∧
      (∀ j : Fin n, iteratedDeriv j.val ψ z₀ = v₀ j) ∧
      ∀ z ∈ ball z₀ δ,
        iteratedDeriv n ψ z + ∑ j : Fin n, a j z * iteratedDeriv j.val ψ z = 0 := by
  have hcomp_ana : ∀ i j : Fin n, AnalyticOnNhd ℂ (fun z ↦ companionMatrix n a z i j) U := by
    intro i j
    by_cases hi : i.val + 1 < n
    · simp only [companionMatrix_apply, hi, ↓reduceIte]; exact analyticOnNhd_const
    · simp only [companionMatrix_apply, hi, ↓reduceIte]; exact (ha j).neg
  obtain ⟨δ, hδ_pos, hδ_sub, y, hy₀, hy_ana, hy_deriv⟩ :=
    exists_analyticOnNhd_ball_complex_linear_system hU hcomp_ana hz₀ v₀
  let ψ : ℂ → ℂ := fun z ↦ y z ⟨0, hn⟩
  have hjet : ∀ (k : ℕ) (hk : k < n), ∀ z ∈ ball z₀ δ, iteratedDeriv k ψ z = y z ⟨k, hk⟩ := by
    intro k
    induction k with
    | zero => intro _ z _; simp [ψ]
    | succ k ih =>
      intro hk z hz
      have hk' : k < n := Nat.lt_of_succ_lt hk
      have hev : iteratedDeriv k ψ =ᶠ[𝓝 z] fun w ↦ y w ⟨k, hk'⟩ :=
        Filter.eventually_of_mem (isOpen_ball.mem_nhds hz) fun w hw ↦ ih hk' w hw
      rw [iteratedDeriv_succ, hev.deriv_eq, (hy_deriv z hz ⟨k, hk'⟩).deriv,
        companionMatrix_mulVec_apply_of_lt a z (y z) hk]
  refine ⟨δ, hδ_pos, hδ_sub, ψ, hy_ana ⟨0, hn⟩,
    fun j ↦ by rw [hjet j.val j.isLt z₀ (mem_ball_self hδ_pos), hy₀], ?_⟩
  intro z hz
  let m : ℕ := n - 1
  have hm_lt : m < n := Nat.sub_lt hn zero_lt_one
  have hm_succ : m + 1 = n := Nat.sub_add_cancel hn
  have hev : iteratedDeriv m ψ =ᶠ[𝓝 z] fun w ↦ y w ⟨m, hm_lt⟩ :=
    Filter.eventually_of_mem (isOpen_ball.mem_nhds hz) fun w hw ↦ hjet m hm_lt w hw
  have hnot_lt : ¬ ((⟨m, hm_lt⟩ : Fin n).val + 1 < n) := by simp [hm_succ]
  have hm_eq : iteratedDeriv (m + 1) ψ z = -∑ j : Fin n, a j z * iteratedDeriv j.val ψ z := by
    rw [iteratedDeriv_succ, hev.deriv_eq, (hy_deriv z hz ⟨m, hm_lt⟩).deriv,
      companionMatrix_mulVec_apply_of_not_lt a z (y z) hnot_lt]
    congr 1
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hjet j.val j.isLt z hz]
  rw [hm_succ] at hm_eq
  rw [hm_eq, neg_add_cancel]

/-- Germ holomorphic existence for scalar `n`-th order linear Cauchy problems (`1 ≤ n`) when the
coefficients `a j` are complex-analytic at `z₀`. -/
theorem exists_analyticAt_scalar_linear_ode {n : ℕ} (hn : 1 ≤ n)
    {a : Fin n → ℂ → ℂ} {z₀ : ℂ} (ha : ∀ j : Fin n, AnalyticAt ℂ (a j) z₀) (v₀ : Fin n → ℂ) :
    ∃ ψ : ℂ → ℂ, AnalyticAt ℂ ψ z₀ ∧
      (∀ j : Fin n, iteratedDeriv j.val ψ z₀ = v₀ j) ∧
      ∀ᶠ z in 𝓝 z₀, iteratedDeriv n ψ z + ∑ j : Fin n, a j z * iteratedDeriv j.val ψ z = 0 := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  choose r hr_pos hr_ana using fun j : Fin n ↦ (ha j).exists_ball_analyticOnNhd
  let R : ℝ := Finset.inf' Finset.univ hne r
  have hR_pos : 0 < R := (Finset.lt_inf'_iff _).mpr fun j _ ↦ hr_pos j
  have ha_ball : ∀ j : Fin n, AnalyticOnNhd ℂ (a j) (ball z₀ R) := fun j ↦
    (hr_ana j).mono (Metric.ball_subset_ball (Finset.inf'_le r (Finset.mem_univ j)))
  obtain ⟨δ, hδ_pos, _, ψ, hψ_ana, hψ_init, hψ_ode⟩ :=
    exists_analyticOnNhd_ball_scalar_linear_ode hn isOpen_ball ha_ball (mem_ball_self hR_pos) v₀
  exact ⟨ψ, hψ_ana z₀ (mem_ball_self hδ_pos), hψ_init,
    Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self hδ_pos)) hψ_ode⟩

/-- Uniqueness on an open ball `Metric.ball z₀ δ` for complex-analytic solutions of the scalar
`n`-th order linear differential equation with continuous coefficients `a j`. -/
theorem eqOn_ball_of_scalar_linear_ode {n : ℕ} {z₀ : ℂ} {δ : ℝ} (hδ : 0 < δ)
    {a : Fin n → ℂ → ℂ} (ha : ∀ j : Fin n, ContinuousOn (a j) (ball z₀ δ))
    {ψ₁ ψ₂ : ℂ → ℂ}
    (hψ₁ : AnalyticOnNhd ℂ ψ₁ (ball z₀ δ))
    (hψ₂ : AnalyticOnNhd ℂ ψ₂ (ball z₀ δ))
    (heq₁ : ∀ z ∈ ball z₀ δ,
      iteratedDeriv n ψ₁ z + ∑ j : Fin n, a j z * iteratedDeriv j.val ψ₁ z = 0)
    (heq₂ : ∀ z ∈ ball z₀ δ,
      iteratedDeriv n ψ₂ z + ∑ j : Fin n, a j z * iteratedDeriv j.val ψ₂ z = 0)
    (h0 : ∀ j : Fin n, iteratedDeriv j.val ψ₁ z₀ = iteratedDeriv j.val ψ₂ z₀) :
    EqOn ψ₁ ψ₂ (ball z₀ δ) := by
  cases n with
  | zero =>
    intro z hz
    have h1 : ψ₁ z = 0 := by simpa using heq₁ z hz
    have h2 : ψ₂ z = 0 := by simpa using heq₂ z hz
    exact h1.trans h2.symm
  | succ m =>
    have hcomp_cont : ∀ i j : Fin (m + 1),
        ContinuousOn (fun z ↦ companionMatrix (m + 1) a z i j) (ball z₀ δ) := by
      intro i j
      by_cases hi : i.val + 1 < m + 1
      · simp only [companionMatrix_apply, hi, ↓reduceIte]; exact continuousOn_const
      · simp only [companionMatrix_apply, hi, ↓reduceIte]; exact (ha j).neg
    have heq_jet := eqOn_ball_of_complex_linear_system hδ hcomp_cont
      (hasDerivAt_jet_of_scalar_linear_ode hψ₁ heq₁)
      (hasDerivAt_jet_of_scalar_linear_ode hψ₂ heq₂) (funext h0)
    exact fun z hz ↦ by simpa using congr_fun (heq_jet hz) ⟨0, Nat.succ_pos m⟩

/-- Germ uniqueness for complex-analytic solutions at `z₀` of the scalar `n`-th order linear
differential equation assuming continuity of the coefficients `a j` at `z₀`. -/
theorem eventuallyEq_of_scalar_linear_ode {n : ℕ} {z₀ : ℂ}
    {a : Fin n → ℂ → ℂ} (ha : ∀ j : Fin n, ContinuousAt (a j) z₀)
    {ψ₁ ψ₂ : ℂ → ℂ} (hψ₁ : AnalyticAt ℂ ψ₁ z₀) (hψ₂ : AnalyticAt ℂ ψ₂ z₀)
    (heq₁ : ∀ᶠ z in 𝓝 z₀,
      iteratedDeriv n ψ₁ z + ∑ j : Fin n, a j z * iteratedDeriv j.val ψ₁ z = 0)
    (heq₂ : ∀ᶠ z in 𝓝 z₀,
      iteratedDeriv n ψ₂ z + ∑ j : Fin n, a j z * iteratedDeriv j.val ψ₂ z = 0)
    (h0 : ∀ j : Fin n, iteratedDeriv j.val ψ₁ z₀ = iteratedDeriv j.val ψ₂ z₀) :
    ψ₁ =ᶠ[𝓝 z₀] ψ₂ := by
  cases n with
  | zero =>
    filter_upwards [heq₁, heq₂] with z h1 h2
    exact (by simpa using h1 : ψ₁ z = 0).trans (by simpa using h2 : ψ₂ z = 0).symm
  | succ m =>
    obtain ⟨r₁, hr₁_pos, hr₁_ana⟩ := hψ₁.exists_ball_analyticOnNhd
    obtain ⟨r₂, hr₂_pos, hr₂_ana⟩ := hψ₂.exists_ball_analyticOnNhd
    obtain ⟨r₃, hr₃_pos, hr₃⟩ := Metric.eventually_nhds_iff_ball.mp (heq₁.and heq₂)
    let r : ℝ := min r₁ (min r₂ r₃)
    have hr_pos : 0 < r := lt_min hr₁_pos (lt_min hr₂_pos hr₃_pos)
    have hψ₁_r : AnalyticOnNhd ℂ ψ₁ (ball z₀ r) :=
      hr₁_ana.mono (Metric.ball_subset_ball (min_le_left _ _))
    have hψ₂_r : AnalyticOnNhd ℂ ψ₂ (ball z₀ r) :=
      hr₂_ana.mono (Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)))
    have hr_le₃ : r ≤ r₃ := (min_le_right _ _).trans (min_le_right _ _)
    have hjet₁ := hasDerivAt_jet_of_scalar_linear_ode hψ₁_r
      (fun z hz ↦ (hr₃ z (Metric.ball_subset_ball hr_le₃ hz)).1)
    have hjet₂ := hasDerivAt_jet_of_scalar_linear_ode hψ₂_r
      (fun z hz ↦ (hr₃ z (Metric.ball_subset_ball hr_le₃ hz)).2)
    have hcomp_cont : ∀ i j : Fin (m + 1),
        ContinuousAt (fun z ↦ companionMatrix (m + 1) a z i j) z₀ := by
      intro i j
      by_cases hi : i.val + 1 < m + 1
      · simp only [companionMatrix_apply, hi, ↓reduceIte]; exact continuousAt_const
      · simp only [companionMatrix_apply, hi, ↓reduceIte]; exact (ha j).neg
    have hnhds : ball z₀ r ∈ 𝓝 z₀ := isOpen_ball.mem_nhds (mem_ball_self hr_pos)
    have hev := eventuallyEq_of_complex_linear_system hcomp_cont
      (Filter.eventually_of_mem hnhds hjet₁) (Filter.eventually_of_mem hnhds hjet₂) (funext h0)
    filter_upwards [hev] with z hz
    simpa using congr_fun hz ⟨0, Nat.succ_pos m⟩

end ScalarLinearODE

/-! ### 3. Zero-Multiplicity Factorization of Holomorphic Functions -/

section ZeroMultiplicityFactorization

/-- Descending-factorial Leibniz identity for iterated derivatives of a power-factorized analytic
germ: if `ψ` agrees near `z₀` with `z ↦ (z - z₀) ^ k * g z` where `g` is complex-analytic at `z₀`,
then `iteratedDeriv (k + r) ψ z₀ = ((k + r).descFactorial k : ℂ) * iteratedDeriv r g z₀`. -/
theorem iteratedDeriv_pow_sub_mul_at_center {z₀ : ℂ} {ψ g : ℂ → ℂ} {k : ℕ}
    (hg : AnalyticAt ℂ g z₀) (hψ : ψ =ᶠ[𝓝 z₀] fun z ↦ (z - z₀) ^ k * g z) (r : ℕ) :
    iteratedDeriv (k + r) ψ z₀ = (((k + r).descFactorial k : ℕ) : ℂ) * iteratedDeriv r g z₀ := by
  let m : ℕ := k + r
  change iteratedDeriv m ψ z₀ = ((m.descFactorial k : ℕ) : ℂ) * iteratedDeriv r g z₀
  rw [hψ.iteratedDeriv_eq m]
  have hp_cd : ContDiffAt ℂ m (fun z : ℂ ↦ (z - z₀) ^ k) z₀ :=
    ((analyticAt_id.sub analyticAt_const).pow k).contDiffAt
  have hmul := iteratedDeriv_mul (n := m) hp_cd (hg.contDiffAt (n := m))
  change iteratedDeriv m ((fun z : ℂ ↦ (z - z₀) ^ k) * g) z₀ = _
  rw [hmul, Finset.sum_eq_single k]
  · have hshift := congr_fun (iteratedDeriv_comp_sub_const k (fun w : ℂ ↦ w ^ k) z₀) z₀
    have hpow_k : iteratedDeriv k (fun z : ℂ ↦ (z - z₀) ^ k) z₀ = (k.factorial : ℂ) := by
      change iteratedDeriv k (fun z : ℂ ↦ (fun w : ℂ ↦ w ^ k) (z - z₀)) z₀ = _
      rw [hshift, sub_self, iteratedDeriv_pow]
      simp [Nat.descFactorial_self]
    have hmr : m - k = r := Nat.add_sub_cancel_left k r
    rw [hpow_k, hmr, Nat.descFactorial_eq_factorial_mul_choose]
    push_cast
    ring
  · intro i _ hik
    have hshift := congr_fun (iteratedDeriv_comp_sub_const i (fun w : ℂ ↦ w ^ k) z₀) z₀
    have hpow_i : iteratedDeriv i (fun z : ℂ ↦ (z - z₀) ^ k) z₀ = 0 := by
      change iteratedDeriv i (fun z : ℂ ↦ (fun w : ℂ ↦ w ^ k) (z - z₀)) z₀ = 0
      rw [hshift, sub_self, iteratedDeriv_pow]
      rcases lt_trichotomy i k with hlt | rfl | hgt
      · simp [zero_pow (show k - i ≠ 0 by omega)]
      · exact (hik rfl).elim
      · simp [Nat.descFactorial_of_lt hgt]
    simp [hpow_i]
  · intro hk_not_mem
    exact (hk_not_mem (Finset.mem_range.mpr (by dsimp [m]; omega))).elim

/-- Zero-multiplicity factorization on a full open disk: if `ψ` is complex-analytic on
`Metric.ball z₀ δ` (`δ > 0`) and `iteratedDeriv r ψ z₀ = 0` for all `r < k`, then `ψ` factors on
the entire disk `Metric.ball z₀ δ` as `ψ z = (z - z₀) ^ k * g z` with `g` complex-analytic on
`Metric.ball z₀ δ` and `iteratedDeriv (k + r) ψ z₀ = ((k + r).descFactorial k : ℂ) *
iteratedDeriv r g z₀` for every `r : ℕ`. -/
theorem exists_analyticOnNhd_pow_factor_of_iteratedDeriv_eq_zero {z₀ : ℂ} {δ : ℝ} (hδ : 0 < δ)
    {ψ : ℂ → ℂ} (hψ : AnalyticOnNhd ℂ ψ (ball z₀ δ)) (k : ℕ)
    (hzero : ∀ r < k, iteratedDeriv r ψ z₀ = 0) :
    ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g (ball z₀ δ) ∧
      (∀ z ∈ ball z₀ δ, ψ z = (z - z₀) ^ k * g z) ∧
      ∀ r : ℕ, iteratedDeriv (k + r) ψ z₀ =
        (((k + r).descFactorial k : ℕ) : ℂ) * iteratedDeriv r g z₀ := by
  have hz₀_mem : z₀ ∈ ball z₀ δ := mem_ball_self hδ
  induction k with
  | zero =>
    refine ⟨ψ, hψ, fun _ _ ↦ by simp, fun r ↦ ?_⟩
    exact iteratedDeriv_pow_sub_mul_at_center (hψ z₀ hz₀_mem)
      (Filter.eventually_of_mem (isOpen_ball.mem_nhds hz₀_mem) fun _ _ ↦ by simp) r
  | succ k ih =>
    obtain ⟨g₀, hg₀_ana, hg₀_eq, hg₀_deriv⟩ := ih fun r hr ↦ hzero r (Nat.lt_succ_of_lt hr)
    have hg₀_zero : g₀ z₀ = 0 := by
      have hk0 := hg₀_deriv 0
      rw [Nat.add_zero, hzero k (Nat.lt_succ_self k), Nat.descFactorial_self,
        iteratedDeriv_zero] at hk0
      exact (mul_eq_zero.mp hk0.symm).resolve_left (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))
    let g : ℂ → ℂ := dslope g₀ z₀
    have hg_ana : AnalyticOnNhd ℂ g (ball z₀ δ) := hg₀_ana.dslope z₀
    have hg_eq : ∀ z ∈ ball z₀ δ, ψ z = (z - z₀) ^ (k + 1) * g z := fun z hz ↦ by
      have hdsl : (z - z₀) * g z = g₀ z := by
        simpa [g, smul_eq_mul] using sub_smul_dslope_of_zero hg₀_zero z
      rw [hg₀_eq z hz, ← hdsl, pow_succ, mul_assoc]
    exact ⟨g, hg_ana, hg_eq, fun r ↦ iteratedDeriv_pow_sub_mul_at_center (hg_ana z₀ hz₀_mem)
      (Filter.eventually_of_mem (isOpen_ball.mem_nhds hz₀_mem) hg_eq) r⟩

end ZeroMultiplicityFactorization

/-! ### 4. Abel–Liouville Wronskians and Domain-Authentic Witnesses -/

section Witnesses

/-- Complex Abel–Liouville Wronskian derivative law: for two complex-analytic solutions `ψ₁, ψ₂`
of `ψ''(z) + a₁(z) * ψ'(z) + a₀(z) * ψ(z) = 0` on an open set `U ⊆ ℂ`, the Wronskian
`W(z) = ψ₁(z) * ψ₂'(z) - ψ₂(z) * ψ₁'(z)` has complex derivative `-a₁(z) * W(z)` at every `z ∈ U`. -/
theorem hasDerivAt_wronskian_of_second_order_complex_ode {U : Set ℂ} {a₁ a₀ ψ₁ ψ₂ : ℂ → ℂ}
    (hψ₁ : AnalyticOnNhd ℂ ψ₁ U) (hψ₂ : AnalyticOnNhd ℂ ψ₂ U)
    (heq₁ : ∀ z ∈ U, iteratedDeriv 2 ψ₁ z + a₁ z * deriv ψ₁ z + a₀ z * ψ₁ z = 0)
    (heq₂ : ∀ z ∈ U, iteratedDeriv 2 ψ₂ z + a₁ z * deriv ψ₂ z + a₀ z * ψ₂ z = 0)
    {z : ℂ} (hz : z ∈ U) :
    HasDerivAt (fun w ↦ ψ₁ w * deriv ψ₂ w - ψ₂ w * deriv ψ₁ w)
      (-a₁ z * (ψ₁ z * deriv ψ₂ z - ψ₂ z * deriv ψ₁ z)) z := by
  have hd₁ : HasDerivAt ψ₁ (deriv ψ₁ z) z := (hψ₁ z hz).differentiableAt.hasDerivAt
  have hd₂ : HasDerivAt ψ₂ (deriv ψ₂ z) z := (hψ₂ z hz).differentiableAt.hasDerivAt
  have hdd₁ : HasDerivAt (deriv ψ₁) (iteratedDeriv 2 ψ₁ z) z := by
    rw [show iteratedDeriv 2 ψ₁ z = deriv (deriv ψ₁) z by
      rw [iteratedDeriv_succ, iteratedDeriv_one]]
    exact (hψ₁.deriv z hz).differentiableAt.hasDerivAt
  have hdd₂ : HasDerivAt (deriv ψ₂) (iteratedDeriv 2 ψ₂ z) z := by
    rw [show iteratedDeriv 2 ψ₂ z = deriv (deriv ψ₂) z by
      rw [iteratedDeriv_succ, iteratedDeriv_one]]
    exact (hψ₂.deriv z hz).differentiableAt.hasDerivAt
  have h₁ : iteratedDeriv 2 ψ₁ z = -(a₁ z * deriv ψ₁ z + a₀ z * ψ₁ z) :=
    eq_neg_of_add_eq_zero_left (by linear_combination heq₁ z hz)
  have h₂ : iteratedDeriv 2 ψ₂ z = -(a₁ z * deriv ψ₂ z + a₀ z * ψ₂ z) :=
    eq_neg_of_add_eq_zero_left (by linear_combination heq₂ z hz)
  refine ((hd₁.mul hdd₂).sub (hd₂.mul hdd₁)).congr_deriv ?_
  rw [h₁, h₂]; ring

/-- On any open disk `Metric.ball z₀ δ` (`δ > 0`), the Wronskian of two complex-analytic solutions
of `ψ''(z) + a₀(z) * ψ(z) = 0` is identically equal to its value at `z₀`. -/
theorem wronskian_eq_const_on_ball_of_second_order_complex_ode {z₀ : ℂ} {δ : ℝ} (hδ : 0 < δ)
    {a₀ ψ₁ ψ₂ : ℂ → ℂ}
    (hψ₁ : AnalyticOnNhd ℂ ψ₁ (ball z₀ δ)) (hψ₂ : AnalyticOnNhd ℂ ψ₂ (ball z₀ δ))
    (heq₁ : ∀ z ∈ ball z₀ δ, iteratedDeriv 2 ψ₁ z + a₀ z * ψ₁ z = 0)
    (heq₂ : ∀ z ∈ ball z₀ δ, iteratedDeriv 2 ψ₂ z + a₀ z * ψ₂ z = 0) :
    ∀ z ∈ ball z₀ δ,
      ψ₁ z * deriv ψ₂ z - ψ₂ z * deriv ψ₁ z = ψ₁ z₀ * deriv ψ₂ z₀ - ψ₂ z₀ * deriv ψ₁ z₀ := by
  let W : ℂ → Fin 1 → ℂ := fun z _ ↦ ψ₁ z * deriv ψ₂ z - ψ₂ z * deriv ψ₁ z
  let W₀ : ℂ → Fin 1 → ℂ := fun _ _ ↦ ψ₁ z₀ * deriv ψ₂ z₀ - ψ₂ z₀ * deriv ψ₁ z₀
  have hW_deriv : ∀ z ∈ ball z₀ δ, ∀ i : Fin 1,
      HasDerivAt (fun w ↦ W w i) (((0 : Matrix (Fin 1) (Fin 1) ℂ) *ᵥ W z) i) z := fun z hz _ ↦ by
    simpa [W] using hasDerivAt_wronskian_of_second_order_complex_ode (a₁ := 0) hψ₁ hψ₂
      (fun w hw ↦ by simpa using heq₁ w hw) (fun w hw ↦ by simpa using heq₂ w hw) hz
  have hW₀_deriv : ∀ z ∈ ball z₀ δ, ∀ i : Fin 1,
      HasDerivAt (fun w ↦ W₀ w i) (((0 : Matrix (Fin 1) (Fin 1) ℂ) *ᵥ W₀ z) i) z := fun z _ _ ↦ by
    simpa [W₀] using hasDerivAt_const z (ψ₁ z₀ * deriv ψ₂ z₀ - ψ₂ z₀ * deriv ψ₁ z₀)
  have heq := eqOn_ball_of_complex_linear_system hδ (fun _ _ ↦ continuousOn_const)
    hW_deriv hW₀_deriv rfl
  exact fun z hz ↦ congr_fun (heq hz) 0

/-- Constant-coefficient exponential Cauchy characterization: every complex-analytic solution of
`ψ'(z) - c * ψ(z) = 0` on `Metric.ball z₀ δ` (`δ > 0`) with `ψ z₀ = y₀` coincides on
`Metric.ball z₀ δ` with `z ↦ y₀ * Complex.exp (c * (z - z₀))`. -/
theorem eqOn_ball_exp_of_first_order_complex_ode {c z₀ y₀ : ℂ} {δ : ℝ} (hδ : 0 < δ)
    {ψ : ℂ → ℂ} (hψ : AnalyticOnNhd ℂ ψ (ball z₀ δ)) (h0 : ψ z₀ = y₀)
    (heq : ∀ z ∈ ball z₀ δ, deriv ψ z - c * ψ z = 0) :
    EqOn ψ (fun z ↦ y₀ * Complex.exp (c * (z - z₀))) (ball z₀ δ) := by
  let ψ_exp : ℂ → ℂ := fun z ↦ y₀ * Complex.exp (c * (z - z₀))
  have hexp_ana : AnalyticOnNhd ℂ ψ_exp (ball z₀ δ) := fun _ _ ↦
    analyticAt_const.mul ((analyticAt_const.mul (analyticAt_id.sub analyticAt_const)).cexp)
  have hexp_deriv : ∀ z : ℂ, deriv ψ_exp z = c * ψ_exp z := fun z ↦ by
    have hd : HasDerivAt ψ_exp (y₀ * (Complex.exp (c * (z - z₀)) * (c * 1))) z :=
      (((hasDerivAt_id z).sub_const z₀).const_mul c).cexp.const_mul y₀
    rw [hd.deriv]; dsimp [ψ_exp]; ring
  refine eqOn_ball_of_scalar_linear_ode (n := 1) (a := fun _ _ ↦ -c) (ψ₂ := ψ_exp) hδ
    (fun _ ↦ continuousOn_const) hψ hexp_ana ?_ ?_ ?_
  · intro z hz
    rw [Fin.sum_univ_one]
    simp only [Fin.val_zero, iteratedDeriv_one, iteratedDeriv_zero]
    linear_combination heq z hz
  · intro z _
    rw [Fin.sum_univ_one]
    simp only [Fin.val_zero, iteratedDeriv_one, iteratedDeriv_zero, hexp_deriv z]
    ring
  · intro j
    rw [Subsingleton.elim j 0]
    simp [ψ_exp, h0]

/-- Specialization at `z₀ = 0`: every complex-analytic solution of `ψ'(z) - c * ψ(z) = 0` on
`Metric.ball 0 δ` (`δ > 0`) with `ψ 0 = y₀` coincides on `Metric.ball 0 δ` with
`z ↦ y₀ * Complex.exp (c * z)`. -/
theorem eqOn_ball_zero_exp_of_first_order_complex_ode {c y₀ : ℂ} {δ : ℝ} (hδ : 0 < δ)
    {ψ : ℂ → ℂ} (hψ : AnalyticOnNhd ℂ ψ (ball 0 δ)) (h0 : ψ 0 = y₀)
    (heq : ∀ z ∈ ball (0 : ℂ) δ, deriv ψ z - c * ψ z = 0) :
    EqOn ψ (fun z ↦ y₀ * Complex.exp (c * z)) (ball 0 δ) := by
  simpa using eqOn_ball_exp_of_first_order_complex_ode hδ hψ h0 heq

/-- Airy differential equation benchmark witness: for `ψ''(z) - z * ψ(z) = 0` around `0 ∈ ℂ`,
there exist `δ > 0`, a fundamental pair `ψ₁, ψ₂` complex-analytic on `Metric.ball 0 δ`, and a
complex-analytic zero-multiplicity factor `g` on `Metric.ball 0 δ` such that `ψ₁ 0 = 1`,
`deriv ψ₁ 0 = 0`, `ψ₂ 0 = 0`, `deriv ψ₂ 0 = 1`, both solve `ψ''(z) - z * ψ(z) = 0` on
`Metric.ball 0 δ`, their Wronskian is identically `1` on `Metric.ball 0 δ` (hence `ψ₁, ψ₂` are
`ℂ`-linearly independent on `Metric.ball 0 δ`), and `ψ₂ z = z * g z` on `Metric.ball 0 δ` with
`g 0 = 1` and `deriv g 0 = 0`. -/
theorem exists_airy_holomorphic_fundamental_pair :
    ∃ δ > 0, ∃ ψ₁ ψ₂ g : ℂ → ℂ,
      AnalyticOnNhd ℂ ψ₁ (ball 0 δ) ∧
      AnalyticOnNhd ℂ ψ₂ (ball 0 δ) ∧
      AnalyticOnNhd ℂ g (ball 0 δ) ∧
      ψ₁ 0 = 1 ∧ deriv ψ₁ 0 = 0 ∧ ψ₂ 0 = 0 ∧ deriv ψ₂ 0 = 1 ∧
      (∀ z ∈ ball (0 : ℂ) δ,
        iteratedDeriv 2 ψ₁ z - z * ψ₁ z = 0 ∧ iteratedDeriv 2 ψ₂ z - z * ψ₂ z = 0) ∧
      (∀ z ∈ ball (0 : ℂ) δ, ψ₁ z * deriv ψ₂ z - ψ₂ z * deriv ψ₁ z = 1) ∧
      (∀ c₁ c₂ : ℂ, (∀ z ∈ ball (0 : ℂ) δ, c₁ * ψ₁ z + c₂ * ψ₂ z = 0) → c₁ = 0 ∧ c₂ = 0) ∧
      (∀ z ∈ ball (0 : ℂ) δ, ψ₂ z = z * g z) ∧ g 0 = 1 ∧ deriv g 0 = 0 := by
  let a : Fin 2 → ℂ → ℂ := ![fun z ↦ -z, fun _ ↦ 0]
  have ha : ∀ j : Fin 2, AnalyticOnNhd ℂ (a j) univ := fun j ↦ by
    fin_cases j
    · exact analyticOnNhd_id.neg
    · exact analyticOnNhd_const
  obtain ⟨δ₁, hδ₁, _, ψ₁, hψ₁_ana, hψ₁_init, hψ₁_ode⟩ :=
    exists_analyticOnNhd_ball_scalar_linear_ode (by decide : 1 ≤ 2) isOpen_univ ha (mem_univ 0)
      ![1, 0]
  obtain ⟨δ₂, hδ₂, _, ψ₂, hψ₂_ana, hψ₂_init, hψ₂_ode⟩ :=
    exists_analyticOnNhd_ball_scalar_linear_ode (by decide : 1 ≤ 2) isOpen_univ ha (mem_univ 0)
      ![0, 1]
  let δ : ℝ := min δ₁ δ₂
  have hδ : 0 < δ := lt_min hδ₁ hδ₂
  have hψ₁_ball : AnalyticOnNhd ℂ ψ₁ (ball 0 δ) :=
    hψ₁_ana.mono (Metric.ball_subset_ball (min_le_left _ _))
  have hψ₂_ball : AnalyticOnNhd ℂ ψ₂ (ball 0 δ) :=
    hψ₂_ana.mono (Metric.ball_subset_ball (min_le_right _ _))
  have hψ₁_0 : ψ₁ 0 = 1 := by simpa using hψ₁_init 0
  have hψ₁_d0 : deriv ψ₁ 0 = 0 := by simpa using hψ₁_init 1
  have hψ₂_0 : ψ₂ 0 = 0 := by simpa using hψ₂_init 0
  have hψ₂_d0 : deriv ψ₂ 0 = 1 := by simpa using hψ₂_init 1
  have hairy₁ : ∀ z ∈ ball (0 : ℂ) δ, iteratedDeriv 2 ψ₁ z - z * ψ₁ z = 0 := fun z hz ↦ by
    have h := hψ₁_ode z (Metric.ball_subset_ball (min_le_left _ _) hz)
    rw [Fin.sum_univ_two] at h
    simp only [a, Fin.isValue, Fin.val_zero, Fin.val_one, Matrix.cons_val_zero,
      Matrix.cons_val_one, iteratedDeriv_zero, iteratedDeriv_one] at h
    linear_combination h
  have hairy₂ : ∀ z ∈ ball (0 : ℂ) δ, iteratedDeriv 2 ψ₂ z - z * ψ₂ z = 0 := fun z hz ↦ by
    have h := hψ₂_ode z (Metric.ball_subset_ball (min_le_right _ _) hz)
    rw [Fin.sum_univ_two] at h
    simp only [a, Fin.isValue, Fin.val_zero, Fin.val_one, Matrix.cons_val_zero,
      Matrix.cons_val_one, iteratedDeriv_zero, iteratedDeriv_one] at h
    linear_combination h
  have hwronsk : ∀ z ∈ ball (0 : ℂ) δ, ψ₁ z * deriv ψ₂ z - ψ₂ z * deriv ψ₁ z = 1 := fun z hz ↦ by
    have hw := wronskian_eq_const_on_ball_of_second_order_complex_ode (a₀ := fun w ↦ -w) hδ
      hψ₁_ball hψ₂_ball
      (fun w hw ↦ by linear_combination hairy₁ w hw)
      (fun w hw ↦ by linear_combination hairy₂ w hw) z hz
    rw [hw, hψ₁_0, hψ₂_d0, hψ₂_0, hψ₁_d0]; ring
  have hlin : ∀ c₁ c₂ : ℂ,
      (∀ z ∈ ball (0 : ℂ) δ, c₁ * ψ₁ z + c₂ * ψ₂ z = 0) → c₁ = 0 ∧ c₂ = 0 := by
    intro c₁ c₂ hc
    have hc₁ : c₁ = 0 := by
      have h0 := hc 0 (mem_ball_self hδ)
      rw [hψ₁_0, hψ₂_0] at h0; linear_combination h0
    refine ⟨hc₁, ?_⟩
    have hev : (fun z ↦ c₂ * ψ₂ z) =ᶠ[𝓝 (0 : ℂ)] fun _ ↦ (0 : ℂ) :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self hδ)) fun z hz ↦ by
        have h := hc z hz; rw [hc₁, zero_mul, zero_add] at h; exact h
    have hd : deriv (fun z ↦ c₂ * ψ₂ z) 0 = 0 := by rw [hev.deriv_eq, deriv_const]
    rwa [deriv_const_mul_field, hψ₂_d0, mul_one] at hd
  obtain ⟨g, hg_ana, hg_fac, hg_deriv⟩ :=
    exists_analyticOnNhd_pow_factor_of_iteratedDeriv_eq_zero hδ hψ₂_ball 1 fun r hr ↦ by
      obtain rfl : r = 0 := Nat.lt_one_iff.mp hr
      simpa using hψ₂_0
  have hg0 : g 0 = 1 := by simpa [hψ₂_d0] using (hg_deriv 0).symm
  have hgd0 : deriv g 0 = 0 := by
    have h1 := hg_deriv 1
    have hψ₂_dd0 : iteratedDeriv 2 ψ₂ 0 = 0 := by simpa using hairy₂ 0 (mem_ball_self hδ)
    rw [show 1 + 1 = 2 from rfl, hψ₂_dd0,
      show ((2 : ℕ).descFactorial 1 : ℂ) = 2 by norm_num, iteratedDeriv_one] at h1
    exact (mul_eq_zero.mp h1.symm).resolve_left two_ne_zero
  exact ⟨δ, hδ, ψ₁, ψ₂, g, hψ₁_ball, hψ₂_ball, hg_ana, hψ₁_0, hψ₁_d0, hψ₂_0, hψ₂_d0,
    fun z hz ↦ ⟨hairy₁ z hz, hairy₂ z hz⟩, hwronsk, hlin,
    fun z hz ↦ by simpa using hg_fac z hz, hg0, hgd0⟩

/-- Fuchsian simple-pole sharpness counterexample: for the discontinuous coefficient
`a₀(z) = if z = 0 then 0 else -2 / z`, the entire functions `ψ₁(z) = 0` and `ψ₂(z) = z ^ 2` both
satisfy `ψ₁ 0 = ψ₂ 0 = 0` and `deriv ψ z + a₀ z * ψ z = 0` at every `z : ℂ`, yet `ψ₁` and `ψ₂` do
not agree on any neighborhood of `0`. -/
theorem exists_ne_of_discontinuous_coeff_scalar_linear_ode :
    ∃ (a₀ ψ₁ ψ₂ : ℂ → ℂ),
      AnalyticOnNhd ℂ ψ₁ univ ∧ AnalyticOnNhd ℂ ψ₂ univ ∧
      ψ₁ 0 = ψ₂ 0 ∧
      (∀ z : ℂ, deriv ψ₁ z + a₀ z * ψ₁ z = 0) ∧
      (∀ z : ℂ, deriv ψ₂ z + a₀ z * ψ₂ z = 0) ∧
      ¬ (ψ₁ =ᶠ[𝓝 (0 : ℂ)] ψ₂) := by
  let a₀ : ℂ → ℂ := fun z ↦ if z = 0 then 0 else -2 / z
  refine ⟨a₀, fun _ ↦ 0, fun z ↦ z ^ 2, analyticOnNhd_const, analyticOnNhd_id.pow 2, by simp,
    fun _ ↦ by simp, fun z ↦ ?_, ?_⟩
  · have hd : deriv (fun w : ℂ ↦ w ^ 2) z = 2 * z := by simp
    rw [hd]
    by_cases hz : z = 0
    · simp [a₀, hz]
    · simp only [a₀, hz, ↓reduceIte]; field_simp [hz]; ring
  · intro hev
    obtain ⟨r, hr_pos, hr⟩ := Metric.eventually_nhds_iff_ball.mp hev
    have hmem : ((r / 2 : ℝ) : ℂ) ∈ ball (0 : ℂ) r := by
      rw [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg (half_pos hr_pos).le]
      exact half_lt_self hr_pos
    have heq : (0 : ℂ) = ((r / 2 : ℝ) : ℂ) ^ 2 := hr _ hmem
    exact pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr (half_pos hr_pos).ne') heq.symm

end Witnesses

end PaperLib.ODE
