module

public import PaperLib.Analysis.Asymptotics.SectorDerivative
public import PaperLib.Analysis.ODE.IrregularSingularContraction

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Wasow's Sectorial Existence Theorem for Rank-One Irregular-Singular ODEs

Sectorial existence theory (Wasow, *Asymptotic Expansions for Ordinary Differential Equations*,
Chapter IV, Theorem 12.1) for nonlinear second-order complex ordinary differential equations
with a rank-one irregular singularity at $z = \infty$:
$$
  w''(z) - \lambda^2 w(z) = F\bigl(z^{-1}, w(z), w'(z)\bigr),
  \qquad \lambda \in \mathbb{C} \setminus \{0\}.
$$
Building on the sectorial Volterra infrastructure of
`PaperLib.Analysis.ODE.IrregularSingularSector`, the weighted Banach contraction theorem of
`PaperLib.Analysis.ODE.IrregularSingularContraction`, and the sectorial asymptotic
differentiation theory of `PaperLib.Analysis.Asymptotics.SectorDerivative`, this module proves
Wasow's sectorial existence theorem under standard Lean axioms by truncation-order consistency
for $\lambda = i$ followed by coordinate rescaling $z \mapsto (-i\lambda) z$ for general
$\lambda \neq 0$.

## Main declarations

- `ODE.closedTruncatedSector_eq_truncatedRotatedClosedSector`: bridge identity matching
  `ODE.closedTruncatedSector` with `Complex.truncatedRotatedClosedSector`.
- `ODE.exists_holomorphic_irregularSingularSector`: Wasow's sectorial existence theorem realizing
  every formal irregular-singular solution as the all-orders Poincaré expansion of a genuine
  holomorphic solution and its derivative on an open neighborhood of any closed truncated sector
  of opening $2\delta < \pi$ ($0 \le \delta < \pi / 2$).

## References

* Joshua Holroyd, Nalini Joshi, *On the Perturbed Second Painlevé Equation*, arXiv:2209.01523
  (2022) (source licensed under CC BY 4.0).
-/

public section

open Filter Finset Metric Set
open scoped Topology BigOperators Nat

namespace ODE

/-! ### 1. Bridge Between Closed Truncated Sectors -/

/-- Exact agreement between `ODE.closedTruncatedSector` and
`Complex.truncatedRotatedClosedSector`. -/
theorem closedTruncatedSector_eq_truncatedRotatedClosedSector (θ₀ δ R : ℝ) :
    closedTruncatedSector θ₀ δ R = Complex.truncatedRotatedClosedSector θ₀ δ R := by
  ext z
  simp only [mem_closedTruncatedSector_iff, Complex.mem_truncatedRotatedClosedSector_iff,
    Complex.mul_exp_neg_mem_closedSector_iff]

/-! ### 2. Truncation-Order Consistency and Existence for $\lambda = i$ -/

/-- Wasow's sectorial existence theorem specialized to $\lambda = i$. -/
private theorem exists_holomorphic_irregularSingularSector_I {F : ℂ × ℂ × ℂ → ℂ}
    (hF : IsSuperlinearIrregularRHS F) {a : ℕ → ℂ} (ha : IsFormalIrregularSol Complex.I F a)
    (θ₀ : ℝ) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ < Real.pi / 2) :
    ∃ R > (0 : ℝ), ∃ U : Set ℂ, IsOpen U ∧ closedTruncatedSector θ₀ δ R ⊆ U ∧
      (∀ z ∈ U, z ≠ 0) ∧ ∃ w : ℂ → ℂ,
        DifferentiableOn ℂ w U ∧ DifferentiableOn ℂ (deriv w) U ∧
        (∀ z ∈ U, deriv (deriv w) z - Complex.I ^ 2 * w z = F (z⁻¹, w z, deriv w z)) ∧
        Asymptotics.HasAllOrdersPoincareExpansion
          (Asymptotics.closedSectorAtInfFilter θ₀ δ) (fun n z ↦ (z ^ n)⁻¹) w a ∧
        Asymptotics.HasAllOrdersPoincareExpansion
          (Asymptotics.closedSectorAtInfFilter θ₀ δ) (fun n z ↦ (z ^ n)⁻¹)
          (deriv w) (formalIrregularDerivCoeff a) := by
  obtain ⟨φ₁, φ₂, _, hφ₁, hφ₂, hdiff_pos, hdiff_lt, _, _, _, _, _,
    ψ_pos, hψp_mem, ψ_neg, hψn_mem, hsin_p, hsin_n⟩ := exists_stokes_enlargement θ₀ hδ0 hδ
  let φ_m : ℝ := (φ₁ + φ₂) / 2
  let η : ℝ := (φ₂ - φ₁) / 2
  have hη0 : 0 < η := by dsimp only [η]; linarith
  have hη : η < Real.pi / 2 := by dsimp only [η]; linarith
  have hφ_set : ({φ₁, φ₂} : Set ℝ) = {φ_m - η, φ_m + η} := by
    have h1 : φ₁ = φ_m - η := by dsimp only [φ_m, η]; ring
    have h2 : φ₂ = φ_m + η := by dsimp only [φ_m, η]; ring
    rw [h1, h2]
  have hψp : ψ_pos ∈ ({φ_m - η, φ_m + η} : Set ℝ) := hφ_set ▸ hψp_mem
  have hψn : ψ_neg ∈ ({φ_m - η, φ_m + η} : Set ℝ) := hφ_set ▸ hψn_mem
  have hνp : 0 < (Complex.I * Complex.exp ((ψ_pos : ℂ) * Complex.I)).re := by
    rw [Complex.mul_re, Complex.I_re, Complex.I_im, Complex.exp_ofReal_mul_I_im, zero_mul,
      one_mul, zero_sub]
    linarith
  have hνn : 0 < ((-Complex.I) * Complex.exp ((ψ_neg : ℂ) * Complex.I)).re := by
    rw [Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im,
      Complex.exp_ofReal_mul_I_im, neg_zero, zero_mul, neg_mul, zero_sub, neg_neg, one_mul]
    exact hsin_n
  obtain ⟨M₁, hM₁_ge1, hBase⟩ := exists_contraction_fixedPoint_at_order hF ha hη0 hη
    hψp hψn hsin_p hsin_n 1 le_rfl
  obtain ⟨⟨q₁, q₂, hq₁_d, hq₂_d, hq₁_b, hq₂_b, hq₁_v, hq₂_v, hq₁_ode, hq₂_ode⟩, _⟩ :=
    hBase M₁ le_rfl
  let U : Set ℂ := openIrregularCone φ_m η M₁
  have hU_open : IsOpen U := isOpen_openIrregularCone φ_m η M₁
  have hM₁_pos : 0 < M₁ := zero_lt_one.trans_le hM₁_ge1
  have hU_ne : ∀ z ∈ U, z ≠ 0 := fun z hz ↦
    ne_zero_of_mem_irregularCone hM₁_pos (openIrregularCone_subset_irregularCone _ _ _ hz)
  let r₁ : ℂ → ℂ := fun z ↦ (z ^ 1)⁻¹ * q₁ z
  let r₂ : ℂ → ℂ := fun z ↦ (z ^ 1)⁻¹ * q₂ z
  let w : ℂ → ℂ := fun z ↦ irregularPartialSum a 3 z + (r₁ z + r₂ z) / 2
  let w₁ : ℂ → ℂ := fun z ↦ irregularPartialSumDeriv a 3 z + Complex.I * (r₁ z - r₂ z) / 2
  have hw_deriv : ∀ z ∈ U, HasDerivAt w (w₁ z) z := by
    intro z hz
    have hS := hasDerivAt_irregularPartialSum (hU_ne z hz) a 3
    refine (hS.add (((hq₁_ode z hz).add (hq₂_ode z hz)).div_const 2)).congr_deriv ?_
    dsimp only [w₁, r₁, r₂]
    ring
  have hw₁_deriv : ∀ z ∈ U, HasDerivAt w₁
      (Complex.I ^ 2 * w z + F (z⁻¹, w z, w₁ z)) z := by
    intro z hz
    have hS1 := hasDerivAt_irregularPartialSumDeriv (hU_ne z hz) a 3
    refine (hS1.add ((((hq₁_ode z hz).sub (hq₂_ode z hz)).const_mul
      Complex.I).div_const 2)).congr_deriv ?_
    dsimp only [w, w₁, r₁, r₂]
    rw [diagRHS_apply, show (1 : ℕ) + 2 = 3 from rfl]
    simp only [pow_one]
    ring_nf
    simp only [Complex.I_sq]
    ring
  have hw_diff : DifferentiableOn ℂ w U := fun z hz ↦
    (hw_deriv z hz).differentiableAt.differentiableWithinAt
  have hderiv_w_eq : ∀ z ∈ U, deriv w z = w₁ z := fun z hz ↦ (hw_deriv z hz).deriv
  have hw'_diff : DifferentiableOn ℂ (deriv w) U := fun z hz ↦ by
    have hd : HasDerivAt (deriv w) (Complex.I ^ 2 * w z + F (z⁻¹, w z, w₁ z)) z :=
      (hw₁_deriv z hz).congr_of_eventuallyEq
        (Filter.eventually_of_mem (hU_open.mem_nhds hz) fun u hu ↦ hderiv_w_eq u hu)
    exact hd.differentiableAt.differentiableWithinAt
  have hode : ∀ z ∈ U, deriv (deriv w) z - Complex.I ^ 2 * w z = F (z⁻¹, w z, deriv w z) := by
    intro z hz
    have hd : HasDerivAt (deriv w) (Complex.I ^ 2 * w z + F (z⁻¹, w z, w₁ z)) z :=
      (hw₁_deriv z hz).congr_of_eventuallyEq
        (Filter.eventually_of_mem (hU_open.mem_nhds hz) fun u hu ↦ hderiv_w_eq u hu)
    rw [hd.deriv, hderiv_w_eq z hz]
    ring
  let η₀ : ℝ := |θ₀ - φ_m| + δ
  have hη₀_lt : η₀ < η := by
    dsimp only [η₀, φ_m, η]
    have habs : |θ₀ - (φ₁ + φ₂) / 2| < (φ₂ - φ₁) / 2 - δ :=
      abs_lt.mpr ⟨by linarith, by linarith⟩
    linarith
  have hcos₀ : 0 < Real.cos η₀ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [abs_nonneg (θ₀ - φ_m), Real.pi_pos], hη₀_lt.trans hη⟩
  let R : ℝ := M₁ / Real.cos η₀ + 1
  have hR_pos : 0 < R := by dsimp only [R]; positivity
  have hsect_sub : closedTruncatedSector θ₀ δ R ⊆ U :=
    closedTruncatedSector_subset_openIrregularCone hδ0 hφ₁ hφ₂ hdiff_lt hM₁_pos
      (show M₁ / Real.cos η₀ < R by dsimp only [R]; linarith)
  have horder_bounds : ∀ N : ℕ, 2 ≤ N → ∃ M' : ℝ, M₁ ≤ M' ∧
      ∀ z ∈ openIrregularCone φ_m η M',
        ‖w z - irregularPartialSum a (N + 2) z‖ ≤ (‖z‖ ^ N)⁻¹ ∧
          ‖deriv w z - irregularPartialSumDeriv a (N + 2) z‖ ≤ (‖z‖ ^ N)⁻¹ := by
    intro N hN2
    obtain ⟨M_N0, _, hOrderN⟩ := exists_contraction_fixedPoint_at_order hF ha hη0 hη
      hψp hψn hsin_p hsin_n N (by omega)
    let M_N : ℝ := max M₁ M_N0
    have hMN_ge1 : M₁ ≤ M_N := le_max_left _ _
    have hMN_geN : M_N0 ≤ M_N := le_max_right _ _
    have hMN_pos : 0 < M_N := hM₁_pos.trans_le hMN_ge1
    obtain ⟨⟨p₁, p₂, _, _, hp₁_b, hp₂_b, _, _, hp₁_ode, hp₂_ode⟩, _⟩ :=
      hOrderN M_N hMN_geN
    let Δ : ℂ → ℂ := fun z ↦ irregularPartialSum a (N + 2) z - irregularPartialSum a 3 z
    let Δ₁ : ℂ → ℂ := fun z ↦
      irregularPartialSumDeriv a (N + 2) z - irregularPartialSumDeriv a 3 z
    let rTilde1 : ℂ → ℂ := fun z ↦ (z ^ N)⁻¹ * p₁ z + Δ z - Complex.I * Δ₁ z
    let rTilde2 : ℂ → ℂ := fun z ↦ (z ^ N)⁻¹ * p₂ z + Δ z + Complex.I * Δ₁ z
    obtain ⟨C_Δ, hCΔ0, hCΔ⟩ := partialSum_diff_bound a (show 3 ≤ N + 2 by omega)
    let C_tot : ℝ := 1 + 2 * C_Δ
    have hCtot_pos : 0 < C_tot := by dsimp only [C_tot]; linarith
    obtain ⟨ρ₀, hρ₀, C_F, hCF, hF_nl⟩ := hF.norm_le
    obtain ⟨B_3, hB30, hB3⟩ := partialSum_bound_one a 3
    let M' : ℝ := max M_N (max C_tot (2 * (B_3 + 2) / ρ₀ + 1))
    have hM'_ge_MN : M_N ≤ M' := le_max_left _ _
    have hM'_ge_M₁ : M₁ ≤ M' := hMN_ge1.trans hM'_ge_MN
    have hM'_ge_C : C_tot ≤ M' := (le_max_left _ _).trans (le_max_right _ _)
    have hM'_ge_ρ : 2 * (B_3 + 2) / ρ₀ < M' :=
      lt_of_lt_of_le (by linarith) ((le_max_right _ _).trans (le_max_right _ _))
    have hM'_pos : 0 < M' := hMN_pos.trans_le hM'_ge_MN
    let Ω' := openIrregularCone φ_m η M'
    have hΩ'_open : IsOpen Ω' := isOpen_openIrregularCone φ_m η M'
    have hΩ'_sub_MN : Ω' ⊆ openIrregularCone φ_m η M_N := fun z hz ↦ by
      rw [mem_openIrregularCone_iff] at hz ⊢
      exact ⟨hz.1, hM'_ge_MN.trans_lt hz.2⟩
    have hΩ'_sub_U : Ω' ⊆ U := fun z hz ↦ by
      rw [mem_openIrregularCone_iff] at hz ⊢
      exact ⟨hz.1, hM'_ge_M₁.trans_lt hz.2⟩
    have hΩ'_norm : ∀ z ∈ Ω', M' ≤ ‖z‖ := fun z hz ↦
      norm_ge_of_mem_irregularCone (openIrregularCone_subset_irregularCone _ _ _ hz)
    have hΩ'_ge1 : ∀ z ∈ Ω', 1 ≤ ‖z‖ := fun z hz ↦
      (hM₁_ge1.trans hM'_ge_M₁).trans (hΩ'_norm z hz)
    have hΩ'_ne : ∀ z ∈ Ω', z ≠ 0 := fun z hz ↦
      norm_pos_iff.mp (hM'_pos.trans_le (hΩ'_norm z hz))
    have hrTilde_b2 : ∀ z ∈ Ω',
        ‖rTilde1 z‖ ≤ C_tot * (‖z‖ ^ 2)⁻¹ ∧ ‖rTilde2 z‖ ≤ C_tot * (‖z‖ ^ 2)⁻¹ := by
      intro z hz
      have hge1 := hΩ'_ge1 z hz
      have hz_pos : 0 < ‖z‖ := zero_lt_one.trans_le hge1
      have hΔ_bd := hCΔ z hge1
      have hpowN : (‖z‖ ^ N)⁻¹ ≤ (‖z‖ ^ 2)⁻¹ :=
        inv_anti₀ (pow_pos hz_pos 2) (pow_le_pow_right₀ hge1 hN2)
      have hpow3 : (‖z‖ ^ 3)⁻¹ ≤ (‖z‖ ^ 2)⁻¹ :=
        inv_anti₀ (pow_pos hz_pos 2) (pow_le_pow_right₀ hge1 (by omega : 2 ≤ 3))
      have hpow4 : (‖z‖ ^ 4)⁻¹ ≤ (‖z‖ ^ 2)⁻¹ :=
        inv_anti₀ (pow_pos hz_pos 2) (pow_le_pow_right₀ hge1 (by omega : 2 ≤ 4))
      have hp1_bd : ‖(z ^ N)⁻¹ * p₁ z‖ ≤ (‖z‖ ^ 2)⁻¹ := by
        rw [norm_mul, norm_inv, norm_pow]
        exact (mul_le_of_le_one_right (by positivity) (hp₁_b z (hΩ'_sub_MN hz))).trans hpowN
      have hp2_bd : ‖(z ^ N)⁻¹ * p₂ z‖ ≤ (‖z‖ ^ 2)⁻¹ := by
        rw [norm_mul, norm_inv, norm_pow]
        exact (mul_le_of_le_one_right (by positivity) (hp₂_b z (hΩ'_sub_MN hz))).trans hpowN
      have hΔ_le : ‖Δ z‖ ≤ C_Δ * (‖z‖ ^ 2)⁻¹ :=
        hΔ_bd.1.trans (mul_le_mul_of_nonneg_left hpow3 hCΔ0)
      have hΔ1_le : ‖Complex.I * Δ₁ z‖ ≤ C_Δ * (‖z‖ ^ 2)⁻¹ := by
        rw [norm_mul, Complex.norm_I, one_mul]
        exact hΔ_bd.2.trans (mul_le_mul_of_nonneg_left hpow4 hCΔ0)
      constructor
      · calc ‖rTilde1 z‖ ≤ ‖(z ^ N)⁻¹ * p₁ z + Δ z‖ + ‖Complex.I * Δ₁ z‖ := norm_sub_le _ _
          _ ≤ ‖(z ^ N)⁻¹ * p₁ z‖ + ‖Δ z‖ + ‖Complex.I * Δ₁ z‖ := by gcongr; exact norm_add_le _ _
          _ ≤ (‖z‖ ^ 2)⁻¹ + C_Δ * (‖z‖ ^ 2)⁻¹ + C_Δ * (‖z‖ ^ 2)⁻¹ := by linarith
          _ = C_tot * (‖z‖ ^ 2)⁻¹ := by dsimp only [C_tot]; ring
      · calc ‖rTilde2 z‖ ≤ ‖(z ^ N)⁻¹ * p₂ z + Δ z‖ + ‖Complex.I * Δ₁ z‖ := norm_add_le _ _
          _ ≤ ‖(z ^ N)⁻¹ * p₂ z‖ + ‖Δ z‖ + ‖Complex.I * Δ₁ z‖ := by gcongr; exact norm_add_le _ _
          _ ≤ (‖z‖ ^ 2)⁻¹ + C_Δ * (‖z‖ ^ 2)⁻¹ + C_Δ * (‖z‖ ^ 2)⁻¹ := by linarith
          _ = C_tot * (‖z‖ ^ 2)⁻¹ := by dsimp only [C_tot]; ring
    have hrTilde_b1 : ∀ z ∈ Ω', ‖rTilde1 z‖ ≤ ‖z‖⁻¹ ∧ ‖rTilde2 z‖ ≤ ‖z‖⁻¹ := fun z hz ↦ by
      have hz_pos : 0 < ‖z‖ := hM'_pos.trans_le (hΩ'_norm z hz)
      have hstep : ∀ f : ℂ → ℂ, ‖f z‖ ≤ C_tot * (‖z‖ ^ 2)⁻¹ → ‖f z‖ ≤ ‖z‖⁻¹ := fun f hf ↦
        hf.trans (by
          calc C_tot * (‖z‖ ^ 2)⁻¹ ≤ ‖z‖ * (‖z‖ ^ 2)⁻¹ :=
                mul_le_mul_of_nonneg_right (hM'_ge_C.trans (hΩ'_norm z hz)) (by positivity)
            _ = ‖z‖⁻¹ := by
                rw [sq, mul_inv_rev, ← mul_assoc, mul_inv_cancel₀ hz_pos.ne', one_mul])
      exact ⟨hstep rTilde1 (hrTilde_b2 z hz).1, hstep rTilde2 (hrTilde_b2 z hz).2⟩
    let qTilde1 : ℂ → ℂ := fun z ↦ z * rTilde1 z
    let qTilde2 : ℂ → ℂ := fun z ↦ z * rTilde2 z
    have hqTilde_b : (∀ z ∈ Ω', ‖qTilde1 z‖ ≤ 1) ∧ (∀ z ∈ Ω', ‖qTilde2 z‖ ≤ 1) := by
      have hstep : ∀ f : ℂ → ℂ, (∀ z ∈ Ω', ‖f z‖ ≤ ‖z‖⁻¹) →
          ∀ z ∈ Ω', ‖z * f z‖ ≤ 1 := fun f hf z hz ↦ by
        have hz_pos : 0 < ‖z‖ := hM'_pos.trans_le (hΩ'_norm z hz)
        rw [norm_mul]
        calc ‖z‖ * ‖f z‖ ≤ ‖z‖ * ‖z‖⁻¹ := mul_le_mul_of_nonneg_left (hf z hz) hz_pos.le
          _ = 1 := mul_inv_cancel₀ hz_pos.ne'
      exact ⟨hstep rTilde1 fun z hz ↦ (hrTilde_b1 z hz).1,
        hstep rTilde2 fun z hz ↦ (hrTilde_b1 z hz).2⟩
    have hsum_eq : ∀ z ∈ Ω',
        irregularPartialSum a 3 z + ((z ^ 1)⁻¹ * qTilde1 z + (z ^ 1)⁻¹ * qTilde2 z) / 2 =
          irregularPartialSum a (N + 2) z + ((z ^ N)⁻¹ * p₁ z + (z ^ N)⁻¹ * p₂ z) / 2 ∧
        irregularPartialSumDeriv a 3 z +
            Complex.I * ((z ^ 1)⁻¹ * qTilde1 z - (z ^ 1)⁻¹ * qTilde2 z) / 2 =
          irregularPartialSumDeriv a (N + 2) z +
            Complex.I * ((z ^ N)⁻¹ * p₁ z - (z ^ N)⁻¹ * p₂ z) / 2 := by
      intro z hz
      have hne := hΩ'_ne z hz
      have hq1 : (z ^ 1)⁻¹ * qTilde1 z = rTilde1 z := by
        dsimp only [qTilde1]; rw [pow_one, ← mul_assoc, inv_mul_cancel₀ hne, one_mul]
      have hq2 : (z ^ 1)⁻¹ * qTilde2 z = rTilde2 z := by
        dsimp only [qTilde2]; rw [pow_one, ← mul_assoc, inv_mul_cancel₀ hne, one_mul]
      rw [hq1, hq2]
      dsimp only [rTilde1, rTilde2, Δ, Δ₁]
      constructor
      · ring
      · ring_nf
        simp only [Complex.I_sq]
        ring
    have hrTilde_ode : ∀ z ∈ Ω',
        HasDerivAt rTilde1 (Complex.I * rTilde1 z + diagRHS F a 1 qTilde1 qTilde2 z) z ∧
        HasDerivAt rTilde2 ((-Complex.I) * rTilde2 z - diagRHS F a 1 qTilde1 qTilde2 z) z := by
      intro z hz
      have hne := hΩ'_ne z hz
      have hΔ_d : HasDerivAt Δ (Δ₁ z) z :=
        (hasDerivAt_irregularPartialSum hne a (N + 2)).sub
          (hasDerivAt_irregularPartialSum hne a 3)
      have hΔ1_d : HasDerivAt Δ₁
          (irregularPartialSumDeriv2 a (N + 2) z - irregularPartialSumDeriv2 a 3 z) z :=
        (hasDerivAt_irregularPartialSumDeriv hne a (N + 2)).sub
          (hasDerivAt_irregularPartialSumDeriv hne a 3)
      have hp1_d := hp₁_ode z (hΩ'_sub_MN hz)
      have hp2_d := hp₂_ode z (hΩ'_sub_MN hz)
      obtain ⟨heq0, heq1⟩ := hsum_eq z hz
      have hF_eq : F (z⁻¹,
          irregularPartialSum a 3 z + ((z ^ 1)⁻¹ * qTilde1 z + (z ^ 1)⁻¹ * qTilde2 z) / 2,
          irregularPartialSumDeriv a 3 z +
            Complex.I * ((z ^ 1)⁻¹ * qTilde1 z - (z ^ 1)⁻¹ * qTilde2 z) / 2) =
          F (z⁻¹,
            irregularPartialSum a (N + 2) z + ((z ^ N)⁻¹ * p₁ z + (z ^ N)⁻¹ * p₂ z) / 2,
            irregularPartialSumDeriv a (N + 2) z +
              Complex.I * ((z ^ N)⁻¹ * p₁ z - (z ^ N)⁻¹ * p₂ z) / 2) := by
        rw [heq0, heq1]
      constructor
      · refine ((hp1_d.add hΔ_d).sub (hΔ1_d.const_mul Complex.I)).congr_deriv ?_
        dsimp only [rTilde1, Δ, Δ₁]
        rw [diagRHS_apply, diagRHS_apply, show (1 : ℕ) + 2 = 3 from rfl, hF_eq]
        ring_nf
        simp only [Complex.I_sq]
        ring
      · refine ((hp2_d.add hΔ_d).add (hΔ1_d.const_mul Complex.I)).congr_deriv ?_
        dsimp only [rTilde2, Δ, Δ₁]
        rw [diagRHS_apply, diagRHS_apply, show (1 : ℕ) + 2 = 3 from rfl, hF_eq]
        ring_nf
        simp only [Complex.I_sq]
        ring
    have hqTilde1_d : DifferentiableOn ℂ qTilde1 Ω' :=
      differentiableOn_id.mul fun z hz ↦
        (hrTilde_ode z hz).1.differentiableAt.differentiableWithinAt
    have hqTilde2_d : DifferentiableOn ℂ qTilde2 Ω' :=
      differentiableOn_id.mul fun z hz ↦
        (hrTilde_ode z hz).2.differentiableAt.differentiableWithinAt
    have hH₁_qTilde_d : DifferentiableOn ℂ (diagRHS F a 1 qTilde1 qTilde2) Ω' := by
      have hrTilde1_d : DifferentiableOn ℂ rTilde1 Ω' :=
        fun z hz ↦ (hrTilde_ode z hz).1.differentiableAt.differentiableWithinAt
      have hderiv_rTilde1 : DifferentiableOn ℂ (deriv rTilde1) Ω' := hrTilde1_d.deriv hΩ'_open
      exact (hderiv_rTilde1.sub ((differentiableOn_const Complex.I).mul hrTilde1_d)).congr
        fun z hz ↦ by
          dsimp only [Pi.sub_apply, Pi.mul_apply]
          rw [(hrTilde_ode z hz).1.deriv]
          ring
    have hM'ρ : B_3 + 2 < M' * (ρ₀ / 2) := by
      have hmul := (div_lt_iff₀ hρ₀).mp hM'_ge_ρ
      linarith
    have harg_qTilde_bd : ∀ z ∈ Ω', ‖z⁻¹‖ ≤ ρ₀ / 2 ∧
        ‖irregularPartialSum a 3 z +
            ((z ^ 1)⁻¹ * qTilde1 z + (z ^ 1)⁻¹ * qTilde2 z) / 2‖ ≤ ρ₀ / 2 ∧
        ‖irregularPartialSumDeriv a 3 z +
            Complex.I * ((z ^ 1)⁻¹ * qTilde1 z - (z ^ 1)⁻¹ * qTilde2 z) / 2‖ ≤ ρ₀ / 2 := by
      intro z hz
      have hz_norm := hΩ'_norm z hz
      have hge1 := hΩ'_ge1 z hz
      have hz_pos : 0 < ‖z‖ := hM'_pos.trans_le hz_norm
      have hinv_M' : ‖z‖⁻¹ ≤ M'⁻¹ := inv_anti₀ hM'_pos hz_norm
      have hinv_le : (B_3 + 2) * ‖z‖⁻¹ ≤ ρ₀ / 2 := by
        calc (B_3 + 2) * ‖z‖⁻¹ ≤ (B_3 + 2) * M'⁻¹ :=
              mul_le_mul_of_nonneg_left hinv_M' (by linarith)
          _ = (B_3 + 2) / M' := by rw [div_eq_mul_inv]
          _ ≤ ρ₀ / 2 := (div_le_iff₀ hM'_pos).mpr (by linarith)
      have hS3 := hB3 z hge1
      have hq1_eq : (z ^ 1)⁻¹ * qTilde1 z = rTilde1 z := by
        dsimp only [qTilde1]; rw [pow_one, ← mul_assoc, inv_mul_cancel₀ (hΩ'_ne z hz), one_mul]
      have hq2_eq : (z ^ 1)⁻¹ * qTilde2 z = rTilde2 z := by
        dsimp only [qTilde2]; rw [pow_one, ← mul_assoc, inv_mul_cancel₀ (hΩ'_ne z hz), one_mul]
      refine ⟨by rw [norm_inv]; exact (le_mul_of_one_le_left (by positivity)
        (by linarith)).trans hinv_le, ?_, ?_⟩
      · rw [hq1_eq, hq2_eq]
        calc ‖irregularPartialSum a 3 z + (rTilde1 z + rTilde2 z) / 2‖
            ≤ ‖irregularPartialSum a 3 z‖ + (‖rTilde1 z‖ + ‖rTilde2 z‖) / 2 := by
              calc ‖irregularPartialSum a 3 z + (rTilde1 z + rTilde2 z) / 2‖
                  ≤ ‖irregularPartialSum a 3 z‖ + ‖(rTilde1 z + rTilde2 z) / 2‖ :=
                    norm_add_le _ _
                _ ≤ ‖irregularPartialSum a 3 z‖ + (‖rTilde1 z‖ + ‖rTilde2 z‖) / 2 := by
                    gcongr
                    rw [norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num]
                    exact div_le_div_of_nonneg_right (norm_add_le _ _) (by norm_num)
          _ ≤ B_3 * ‖z‖⁻¹ + (‖z‖⁻¹ + ‖z‖⁻¹) / 2 := by
              linarith [hS3.1, (hrTilde_b1 z hz).1, (hrTilde_b1 z hz).2]
          _ ≤ (B_3 + 2) * ‖z‖⁻¹ := by linarith [inv_nonneg.mpr hz_pos.le]
          _ ≤ ρ₀ / 2 := hinv_le
      · rw [hq1_eq, hq2_eq]
        calc ‖irregularPartialSumDeriv a 3 z + Complex.I * (rTilde1 z - rTilde2 z) / 2‖
            ≤ ‖irregularPartialSumDeriv a 3 z‖ + (‖rTilde1 z‖ + ‖rTilde2 z‖) / 2 := by
              calc ‖irregularPartialSumDeriv a 3 z + Complex.I * (rTilde1 z - rTilde2 z) / 2‖
                  ≤ ‖irregularPartialSumDeriv a 3 z‖ +
                      ‖Complex.I * (rTilde1 z - rTilde2 z) / 2‖ := norm_add_le _ _
                _ ≤ ‖irregularPartialSumDeriv a 3 z‖ + (‖rTilde1 z‖ + ‖rTilde2 z‖) / 2 := by
                    gcongr
                    rw [norm_div, norm_mul, Complex.norm_I, one_mul,
                      show ‖(2 : ℂ)‖ = 2 by norm_num]
                    exact div_le_div_of_nonneg_right (norm_sub_le _ _) (by norm_num)
          _ ≤ B_3 * ‖z‖⁻¹ + (‖z‖⁻¹ + ‖z‖⁻¹) / 2 := by
              linarith [hS3.2, (hrTilde_b1 z hz).1, (hrTilde_b1 z hz).2]
          _ ≤ (B_3 + 2) * ‖z‖⁻¹ := by linarith [inv_nonneg.mpr hz_pos.le]
          _ ≤ ρ₀ / 2 := hinv_le
    let B_S3_2 : ℝ := ∑ n ∈ Finset.Ico (1 : ℕ) 3, (n : ℝ) * ((n + 1 : ℕ) : ℝ) * ‖a n‖
    let B_H : ℝ := C_F * (ρ₀ / 2) + C_F * (3 * (ρ₀ / 2)) * ρ₀ + B_S3_2 + B_3
    have hH₁_qTilde_b : ∀ z ∈ Ω', ‖diagRHS F a 1 qTilde1 qTilde2 z‖ ≤ B_H := by
      intro z hz
      obtain ⟨hu_b, hw0_b, hw1_b⟩ := harg_qTilde_bd z hz
      have hge1 := hΩ'_ge1 z hz
      let w₀z : ℂ :=
        irregularPartialSum a 3 z + ((z ^ 1)⁻¹ * qTilde1 z + (z ^ 1)⁻¹ * qTilde2 z) / 2
      let w₁z : ℂ := irregularPartialSumDeriv a 3 z +
        Complex.I * ((z ^ 1)⁻¹ * qTilde1 z - (z ^ 1)⁻¹ * qTilde2 z) / 2
      have hF_bd := hF_nl z⁻¹ w₀z w₁z hu_b hw0_b hw1_b
      have hS2_bd : ‖irregularPartialSumDeriv2 a 3 z‖ ≤ B_S3_2 := by
        rw [irregularPartialSumDeriv2_apply]
        calc ‖∑ n ∈ Finset.Ico (1 : ℕ) 3,
                (n : ℂ) * ((n + 1 : ℕ) : ℂ) * a n * (z ^ (n + 2))⁻¹‖
            ≤ ∑ n ∈ Finset.Ico (1 : ℕ) 3,
                ‖(n : ℂ) * ((n + 1 : ℕ) : ℂ) * a n * (z ^ (n + 2))⁻¹‖ := norm_sum_le _ _
          _ = ∑ n ∈ Finset.Ico (1 : ℕ) 3,
                (n : ℝ) * ((n + 1 : ℕ) : ℝ) * ‖a n‖ * (‖z‖ ^ (n + 2))⁻¹ :=
              sum_congr rfl fun n _ ↦ by
                simp only [norm_mul, Complex.norm_natCast, norm_inv, norm_pow]
          _ ≤ ∑ n ∈ Finset.Ico (1 : ℕ) 3, (n : ℝ) * ((n + 1 : ℕ) : ℝ) * ‖a n‖ :=
              sum_le_sum fun n _ ↦ mul_le_of_le_one_right (by positivity)
                (inv_le_one_of_one_le₀ (one_le_pow₀ hge1))
      have hS3_bd : ‖irregularPartialSum a 3 z‖ ≤ B_3 :=
        (hB3 z hge1).1.trans (mul_le_of_le_one_right hB30 (inv_le_one_of_one_le₀ hge1))
      rw [diagRHS_apply, show (1 : ℕ) + 2 = 3 from rfl, norm_mul, norm_neg, Complex.norm_I,
        one_mul]
      change ‖F (z⁻¹, w₀z, w₁z) -
        (irregularPartialSumDeriv2 a 3 z + irregularPartialSum a 3 z)‖ ≤ B_H
      have hF1 : C_F * ‖z⁻¹‖ + C_F * (‖z⁻¹‖ + ‖w₀z‖ + ‖w₁z‖) * (‖w₀z‖ + ‖w₁z‖) ≤
          C_F * (ρ₀ / 2) + C_F * (3 * (ρ₀ / 2)) * ρ₀ :=
        add_le_add (mul_le_mul_of_nonneg_left hu_b hCF)
          (mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) hCF) (by linarith)
            (by positivity) (by positivity))
      calc ‖F (z⁻¹, w₀z, w₁z) -
              (irregularPartialSumDeriv2 a 3 z + irregularPartialSum a 3 z)‖
          ≤ ‖F (z⁻¹, w₀z, w₁z)‖ +
              (‖irregularPartialSumDeriv2 a 3 z‖ + ‖irregularPartialSum a 3 z‖) := by
            calc ‖F (z⁻¹, w₀z, w₁z) -
                    (irregularPartialSumDeriv2 a 3 z + irregularPartialSum a 3 z)‖
                ≤ ‖F (z⁻¹, w₀z, w₁z)‖ +
                    ‖irregularPartialSumDeriv2 a 3 z + irregularPartialSum a 3 z‖ :=
                  norm_sub_le _ _
              _ ≤ ‖F (z⁻¹, w₀z, w₁z)‖ +
                    (‖irregularPartialSumDeriv2 a 3 z‖ + ‖irregularPartialSum a 3 z‖) := by
                  gcongr; exact norm_add_le _ _
        _ ≤ C_F * (ρ₀ / 2) + C_F * (3 * (ρ₀ / 2)) * ρ₀ + B_S3_2 + B_3 := by
            linarith [hF_bd, hF1, hS2_bd, hS3_bd]
    have hqTilde1_v : ∀ z ∈ Ω', (z ^ 1)⁻¹ * qTilde1 z =
        sectorVolterraOp Complex.I ψ_pos (diagRHS F a 1 qTilde1 qTilde2) z :=
      fun z hz ↦ by
        rw [show (z ^ 1)⁻¹ * qTilde1 z = rTilde1 z by
          dsimp only [qTilde1]; rw [pow_one, ← mul_assoc, inv_mul_cancel₀ (hΩ'_ne z hz), one_mul]]
        exact eq_sectorVolterraOp_of_hasDerivAt_of_bdd hη0 hη hψp hνp hH₁_qTilde_d hH₁_qTilde_b
          (fun w hw ↦ le_trans (hrTilde_b1 w hw).1 (inv_le_one_of_one_le₀ (hΩ'_ge1 w hw)))
          (fun w hw ↦ (hrTilde_ode w hw).1) hz
    have hqTilde2_v : ∀ z ∈ Ω', (z ^ 1)⁻¹ * qTilde2 z =
        sectorVolterraOp (-Complex.I) ψ_neg (fun w ↦ -diagRHS F a 1 qTilde1 qTilde2 w) z :=
      fun z hz ↦ by
        rw [show (z ^ 1)⁻¹ * qTilde2 z = rTilde2 z by
          dsimp only [qTilde2]; rw [pow_one, ← mul_assoc, inv_mul_cancel₀ (hΩ'_ne z hz), one_mul]]
        exact eq_sectorVolterraOp_of_hasDerivAt_of_bdd hη0 hη hψn hνn hH₁_qTilde_d.fun_neg
          (fun w hw ↦ by rw [norm_neg]; exact hH₁_qTilde_b w hw)
          (fun w hw ↦ le_trans (hrTilde_b1 w hw).2 (inv_le_one_of_one_le₀ (hΩ'_ge1 w hw)))
          (fun w hw ↦ by simpa only [sub_eq_add_neg] using (hrTilde_ode w hw).2) hz
    have huniq := (hBase M' hM'_ge_M₁).2 q₁ q₂ qTilde1 qTilde2
      (hq₁_d.mono hΩ'_sub_U) (hq₂_d.mono hΩ'_sub_U) hqTilde1_d hqTilde2_d
      (fun z hz ↦ hq₁_b z (hΩ'_sub_U hz)) (fun z hz ↦ hq₂_b z (hΩ'_sub_U hz))
      hqTilde_b.1 hqTilde_b.2
      (fun z hz ↦ hq₁_v z (hΩ'_sub_U hz)) (fun z hz ↦ hq₂_v z (hΩ'_sub_U hz))
      hqTilde1_v hqTilde2_v
    refine ⟨M', hM'_ge_M₁, fun z hz ↦ ?_⟩
    obtain ⟨heq1, heq2⟩ := huniq z hz
    have hr1_eq : r₁ z = rTilde1 z := by
      dsimp only [r₁]
      rw [heq1]
      dsimp only [qTilde1]
      rw [pow_one, ← mul_assoc, inv_mul_cancel₀ (hΩ'_ne z hz), one_mul]
    have hr2_eq : r₂ z = rTilde2 z := by
      dsimp only [r₂]
      rw [heq2]
      dsimp only [qTilde2]
      rw [pow_one, ← mul_assoc, inv_mul_cancel₀ (hΩ'_ne z hz), one_mul]
    have hw_eq : w z - irregularPartialSum a (N + 2) z =
        ((z ^ N)⁻¹ * p₁ z + (z ^ N)⁻¹ * p₂ z) / 2 := by
      dsimp only [w]
      rw [hr1_eq, hr2_eq]
      dsimp only [rTilde1, rTilde2, Δ]
      ring
    have hw'_eq : deriv w z - irregularPartialSumDeriv a (N + 2) z =
        Complex.I * ((z ^ N)⁻¹ * p₁ z - (z ^ N)⁻¹ * p₂ z) / 2 := by
      rw [hderiv_w_eq z (hΩ'_sub_U hz)]
      dsimp only [w₁]
      rw [hr1_eq, hr2_eq]
      dsimp only [rTilde1, rTilde2, Δ, Δ₁]
      ring_nf
      simp only [Complex.I_sq]
      ring
    constructor
    · rw [hw_eq, norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num]
      calc ‖(z ^ N)⁻¹ * p₁ z + (z ^ N)⁻¹ * p₂ z‖ / 2
          ≤ (‖(z ^ N)⁻¹ * p₁ z‖ + ‖(z ^ N)⁻¹ * p₂ z‖) / 2 :=
            div_le_div_of_nonneg_right (norm_add_le _ _) (by norm_num)
        _ ≤ ((‖z‖ ^ N)⁻¹ + (‖z‖ ^ N)⁻¹) / 2 := by
            simp only [norm_mul, norm_inv, norm_pow]
            have h1 : (‖z‖ ^ N)⁻¹ * ‖p₁ z‖ ≤ (‖z‖ ^ N)⁻¹ :=
              mul_le_of_le_one_right (by positivity) (hp₁_b z (hΩ'_sub_MN hz))
            have h2 : (‖z‖ ^ N)⁻¹ * ‖p₂ z‖ ≤ (‖z‖ ^ N)⁻¹ :=
              mul_le_of_le_one_right (by positivity) (hp₂_b z (hΩ'_sub_MN hz))
            linarith
        _ = (‖z‖ ^ N)⁻¹ := by ring
    · rw [hw'_eq, norm_div, norm_mul, Complex.norm_I, one_mul, show ‖(2 : ℂ)‖ = 2 by norm_num]
      calc ‖(z ^ N)⁻¹ * p₁ z - (z ^ N)⁻¹ * p₂ z‖ / 2
          ≤ (‖(z ^ N)⁻¹ * p₁ z‖ + ‖(z ^ N)⁻¹ * p₂ z‖) / 2 :=
            div_le_div_of_nonneg_right (norm_sub_le _ _) (by norm_num)
        _ ≤ ((‖z‖ ^ N)⁻¹ + (‖z‖ ^ N)⁻¹) / 2 := by
            simp only [norm_mul, norm_inv, norm_pow]
            have h1 : (‖z‖ ^ N)⁻¹ * ‖p₁ z‖ ≤ (‖z‖ ^ N)⁻¹ :=
              mul_le_of_le_one_right (by positivity) (hp₁_b z (hΩ'_sub_MN hz))
            have h2 : (‖z‖ ^ N)⁻¹ * ‖p₂ z‖ ≤ (‖z‖ ^ N)⁻¹ :=
              mul_le_of_le_one_right (by positivity) (hp₂_b z (hΩ'_sub_MN hz))
            linarith
        _ = (‖z‖ ^ N)⁻¹ := by ring
  have ha0 : a 0 = 0 := (isFormalIrregularSol_iff.mp ha).1
  have hmem_cone : ∀ {M' : ℝ}, 0 < M' →
      openIrregularCone φ_m η M' ∈ Asymptotics.closedSectorAtInfFilter θ₀ δ := fun {M'} hM' ↦
    Filter.mem_of_superset
      ((closedTruncatedSector_eq_truncatedRotatedClosedSector θ₀ δ (M' / Real.cos η₀ + 1)) ▸
        Asymptotics.truncatedRotatedClosedSector_mem_closedSectorAtInfFilter θ₀ δ
          (M' / Real.cos η₀ + 1))
      (closedTruncatedSector_subset_openIrregularCone hδ0 hφ₁ hφ₂ hdiff_lt hM' (by linarith))
  refine ⟨R, hR_pos, U, hU_open, hsect_sub, hU_ne, w, hw_diff, hw'_diff, hode, ?_, ?_⟩
  · rw [Asymptotics.hasAllOrdersPoincareExpansion_iff]
    intro N
    rw [Asymptotics.hasPoincareExpansion_iff]
    rcases eq_or_lt_of_le (Nat.zero_le N) with rfl | hN_pos
    · obtain ⟨M', hM'_ge, hbd⟩ := horder_bounds 2 le_rfl
      obtain ⟨B_4, hB40, hB4⟩ := partialSum_bound_one a 4
      have hM'1 : 1 ≤ M' := hM₁_ge1.trans hM'_ge
      refine Asymptotics.IsBigO.of_bound (1 + B_4) ?_
      filter_upwards [hmem_cone (hM₁_pos.trans_le hM'_ge)] with z hz
      have hge1 : 1 ≤ ‖z‖ := hM'1.trans
        (norm_ge_of_mem_irregularCone (openIrregularCone_subset_irregularCone _ _ _ hz))
      simp only [Finset.range_zero, Finset.sum_empty, sub_zero, pow_zero, inv_one, norm_one,
        mul_one]
      calc ‖w z‖ ≤ ‖w z - irregularPartialSum a 4 z‖ + ‖irregularPartialSum a 4 z‖ :=
            (norm_le_insert' _ _).trans_eq (add_comm _ _)
        _ ≤ (‖z‖ ^ 2)⁻¹ + B_4 * ‖z‖⁻¹ := add_le_add (hbd z hz).1 (hB4 z hge1).1
        _ ≤ 1 + B_4 := add_le_add (inv_le_one_of_one_le₀ (one_le_pow₀ hge1))
            (mul_le_of_le_one_right hB40 (inv_le_one_of_one_le₀ hge1))
    · obtain ⟨M', hM'_ge, hbd⟩ := horder_bounds (max N 2) (le_max_right N 2)
      obtain ⟨C_N, hCN0, hCN⟩ := partialSum_diff_bound a (show N ≤ max N 2 + 2 by omega)
      have hM'1 : 1 ≤ M' := hM₁_ge1.trans hM'_ge
      refine Asymptotics.IsBigO.of_bound (1 + C_N) ?_
      filter_upwards [hmem_cone (hM₁_pos.trans_le hM'_ge)] with z hz
      have hge1 : 1 ≤ ‖z‖ := hM'1.trans
        (norm_ge_of_mem_irregularCone (openIrregularCone_subset_irregularCone _ _ _ hz))
      have hz_pos : 0 < ‖z‖ := zero_lt_one.trans_le hge1
      rw [← irregularPartialSum_eq_sum_range ha0 N z, norm_inv, norm_pow]
      have hpow_le : (‖z‖ ^ max N 2)⁻¹ ≤ (‖z‖ ^ N)⁻¹ :=
        inv_anti₀ (pow_pos hz_pos N) (pow_le_pow_right₀ hge1 (le_max_left N 2))
      calc ‖w z - irregularPartialSum a N z‖
          ≤ ‖w z - irregularPartialSum a (max N 2 + 2) z‖ +
              ‖irregularPartialSum a (max N 2 + 2) z - irregularPartialSum a N z‖ :=
            norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ (‖z‖ ^ max N 2)⁻¹ + C_N * (‖z‖ ^ N)⁻¹ := add_le_add (hbd z hz).1 (hCN z hge1).1
        _ ≤ (‖z‖ ^ N)⁻¹ + C_N * (‖z‖ ^ N)⁻¹ := by gcongr
        _ = (1 + C_N) * (‖z‖ ^ N)⁻¹ := by ring
  · rw [Asymptotics.hasAllOrdersPoincareExpansion_iff]
    intro N
    rw [Asymptotics.hasPoincareExpansion_iff]
    rcases eq_or_lt_of_le (Nat.zero_le N) with rfl | hN_pos
    · obtain ⟨M', hM'_ge, hbd⟩ := horder_bounds 2 le_rfl
      obtain ⟨B_4, hB40, hB4⟩ := partialSum_bound_one a 4
      have hM'1 : 1 ≤ M' := hM₁_ge1.trans hM'_ge
      refine Asymptotics.IsBigO.of_bound (1 + B_4) ?_
      filter_upwards [hmem_cone (hM₁_pos.trans_le hM'_ge)] with z hz
      have hge1 : 1 ≤ ‖z‖ := hM'1.trans
        (norm_ge_of_mem_irregularCone (openIrregularCone_subset_irregularCone _ _ _ hz))
      simp only [Finset.range_zero, Finset.sum_empty, sub_zero, pow_zero, inv_one, norm_one,
        mul_one]
      calc ‖deriv w z‖ ≤ ‖deriv w z - irregularPartialSumDeriv a 4 z‖ +
              ‖irregularPartialSumDeriv a 4 z‖ := (norm_le_insert' _ _).trans_eq (add_comm _ _)
        _ ≤ (‖z‖ ^ 2)⁻¹ + B_4 * ‖z‖⁻¹ := add_le_add (hbd z hz).2 (hB4 z hge1).2
        _ ≤ 1 + B_4 := add_le_add (inv_le_one_of_one_le₀ (one_le_pow₀ hge1))
            (mul_le_of_le_one_right hB40 (inv_le_one_of_one_le₀ hge1))
    · obtain ⟨M', hM'_ge, hbd⟩ := horder_bounds (max N 2) (le_max_right N 2)
      obtain ⟨C_N, hCN0, hCN⟩ := partialSum_diff_bound a (show N - 1 ≤ max N 2 + 2 by omega)
      have hM'1 : 1 ≤ M' := hM₁_ge1.trans hM'_ge
      refine Asymptotics.IsBigO.of_bound (1 + C_N) ?_
      filter_upwards [hmem_cone (hM₁_pos.trans_le hM'_ge)] with z hz
      have hge1 : 1 ≤ ‖z‖ := hM'1.trans
        (norm_ge_of_mem_irregularCone (openIrregularCone_subset_irregularCone _ _ _ hz))
      have hz_pos : 0 < ‖z‖ := zero_lt_one.trans_le hge1
      have hN_succ : N - 1 + 1 = N := Nat.sub_add_cancel hN_pos
      have hsum_d : ∑ k ∈ Finset.range N, (z ^ k)⁻¹ • formalIrregularDerivCoeff a k =
          irregularPartialSumDeriv a (N - 1) z := by
        rw [show Finset.range N = Finset.range ((N - 1) + 1) by rw [hN_succ],
          ← irregularPartialSumDeriv_eq_sum_range a (N - 1) z]
      rw [hsum_d, norm_inv, norm_pow]
      have hpow_le : (‖z‖ ^ max N 2)⁻¹ ≤ (‖z‖ ^ N)⁻¹ :=
        inv_anti₀ (pow_pos hz_pos N) (pow_le_pow_right₀ hge1 (le_max_left N 2))
      have hCN_2 := (hCN z hge1).2
      rw [hN_succ] at hCN_2
      calc ‖deriv w z - irregularPartialSumDeriv a (N - 1) z‖
          ≤ ‖deriv w z - irregularPartialSumDeriv a (max N 2 + 2) z‖ +
              ‖irregularPartialSumDeriv a (max N 2 + 2) z -
                irregularPartialSumDeriv a (N - 1) z‖ :=
            norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ (‖z‖ ^ max N 2)⁻¹ + C_N * (‖z‖ ^ N)⁻¹ := add_le_add (hbd z hz).2 hCN_2
        _ ≤ (‖z‖ ^ N)⁻¹ + C_N * (‖z‖ ^ N)⁻¹ := by gcongr
        _ = (1 + C_N) * (‖z‖ ^ N)⁻¹ := by ring

/-! ### 3. Wasow's Sectorial Existence Theorem for General $\lambda \neq 0$ -/

/-- **Wasow's sectorial existence theorem** for second-order irregular-singular ODEs of rank one:
for any $\lambda \neq 0$, any admissible superlinear perturbation $F$, any formal inverse-power
solution $a = (a_n)_{n \ge 0}$, and any closed sector $|\arg z - \theta_0| \le \delta$ of
half-opening $0 \le \delta < \pi / 2$, there exist $R > 0$, an open neighborhood $U$ of
$\overline{\Sigma}(\theta_0, \delta, R)$ avoiding $0$, and a holomorphic solution $w$ on $U$ whose
all-orders Poincaré asymptotic expansions for $w$ and $w'$ along the closed sectorial filter at
infinity coincide with $\sum a_n z^{-n}$ and its formal termwise derivative. -/
theorem exists_holomorphic_irregularSingularSector {lam : ℂ} (hlam : lam ≠ 0)
    {F : ℂ × ℂ × ℂ → ℂ} (hF : IsSuperlinearIrregularRHS F)
    {a : ℕ → ℂ} (ha : IsFormalIrregularSol lam F a)
    (θ₀ : ℝ) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ < Real.pi / 2) :
    ∃ R > (0 : ℝ), ∃ U : Set ℂ, IsOpen U ∧ closedTruncatedSector θ₀ δ R ⊆ U ∧
      (∀ z ∈ U, z ≠ 0) ∧ ∃ w : ℂ → ℂ,
        DifferentiableOn ℂ w U ∧ DifferentiableOn ℂ (deriv w) U ∧
        (∀ z ∈ U, deriv (deriv w) z - lam ^ 2 * w z = F (z⁻¹, w z, deriv w z)) ∧
        Asymptotics.HasAllOrdersPoincareExpansion
          (Asymptotics.closedSectorAtInfFilter θ₀ δ) (fun n z ↦ (z ^ n)⁻¹) w a ∧
        Asymptotics.HasAllOrdersPoincareExpansion
          (Asymptotics.closedSectorAtInfFilter θ₀ δ) (fun n z ↦ (z ^ n)⁻¹)
          (deriv w) (formalIrregularDerivCoeff a) := by
  let c : ℂ := -Complex.I * lam
  have hc : c ≠ 0 := mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) hlam
  have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
  have hlam_eq : lam = Complex.I * c := by
    dsimp only [c]
    rw [← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul]
  let FTilde : ℂ × ℂ × ℂ → ℂ := fun p ↦ (c ^ 2)⁻¹ * F (c * p.1, p.2.1, c * p.2.2)
  let ã : ℕ → ℂ := fun n ↦ c ^ n * a n
  have hFTilde : IsSuperlinearIrregularRHS FTilde := by
    rcases isSuperlinearIrregularRHS_iff.mp hF with ⟨ρ₀, hρ₀, C_F, hCF, hF_hol, hF0, hF_lip⟩
    rw [isSuperlinearIrregularRHS_iff]
    let M_c : ℝ := max 1 ‖c‖
    have hMc_ge1 : 1 ≤ M_c := le_max_left 1 ‖c‖
    have hMc_pos : 0 < M_c := zero_lt_one.trans_le hMc_ge1
    have hc_le_Mc : ‖c‖ ≤ M_c := le_max_right 1 ‖c‖
    refine ⟨ρ₀ / M_c, div_pos hρ₀ hMc_pos, (‖c‖ ^ 2)⁻¹ * C_F * M_c ^ 2, by positivity,
      ?_, ?_, ?_⟩
    · intro U hU u w₀ w₁ hu hw₀ hw₁ hbd
      have hmul : ∀ {f : ℂ → ℂ}, (∀ z ∈ U, ‖f z‖ < ρ₀ / M_c) →
          ∀ z ∈ U, ‖c * f z‖ < ρ₀ := fun {f} hf z hz ↦ by
        rw [norm_mul]
        calc ‖c‖ * ‖f z‖ ≤ M_c * ‖f z‖ := mul_le_mul_of_nonneg_right hc_le_Mc (norm_nonneg _)
          _ < M_c * (ρ₀ / M_c) := mul_lt_mul_of_pos_left (hf z hz) hMc_pos
          _ = ρ₀ := mul_div_cancel₀ ρ₀ hMc_pos.ne'
      have h1 : ∀ z ∈ U, ‖w₀ z‖ < ρ₀ := fun z hz ↦
        (hbd z hz).2.1.trans_le (div_le_self hρ₀.le hMc_ge1)
      exact (differentiableOn_const _).mul (hF_hol U hU _ _ _
        ((differentiableOn_const c).mul hu) hw₀ ((differentiableOn_const c).mul hw₁)
        fun z hz ↦ ⟨hmul (fun w hw ↦ (hbd w hw).1) z hz, h1 z hz,
          hmul (fun w hw ↦ (hbd w hw).2.2) z hz⟩)
    · intro u hu
      have hcu : ‖c * u‖ ≤ ρ₀ / 2 := by
        rw [norm_mul]
        calc ‖c‖ * ‖u‖ ≤ M_c * (ρ₀ / M_c / 2) := mul_le_mul hc_le_Mc hu (norm_nonneg _) hMc_pos.le
          _ = ρ₀ / 2 := by field_simp [hMc_pos.ne']
      dsimp only [FTilde]
      rw [mul_zero, norm_mul, norm_inv, norm_pow]
      calc (‖c‖ ^ 2)⁻¹ * ‖F (c * u, 0, 0)‖
          ≤ (‖c‖ ^ 2)⁻¹ * (C_F * ‖c * u‖) := mul_le_mul_of_nonneg_left (hF0 _ hcu) (by positivity)
        _ = (‖c‖ ^ 2)⁻¹ * C_F * ‖c‖ * ‖u‖ := by rw [norm_mul c u]; ring
        _ ≤ (‖c‖ ^ 2)⁻¹ * C_F * M_c ^ 2 * ‖u‖ := by
            have hle : ‖c‖ ≤ M_c ^ 2 := hc_le_Mc.trans (le_self_pow₀ hMc_ge1 (by norm_num))
            gcongr
    · intro u w₀ y₀ w₁ y₁ hu hw₀ hy₀ hw₁ hy₁
      have hsc : ∀ {x : ℂ}, ‖x‖ ≤ ρ₀ / M_c / 2 → ‖c * x‖ ≤ ρ₀ / 2 := fun {x} hx ↦ by
        rw [norm_mul]
        calc ‖c‖ * ‖x‖ ≤ M_c * (ρ₀ / M_c / 2) := mul_le_mul hc_le_Mc hx (norm_nonneg _) hMc_pos.le
          _ = ρ₀ / 2 := by field_simp [hMc_pos.ne']
      have hw₀' : ‖w₀‖ ≤ ρ₀ / 2 := hw₀.trans (div_le_div_of_nonneg_right
        (div_le_self hρ₀.le hMc_ge1) (by norm_num))
      have hy₀' : ‖y₀‖ ≤ ρ₀ / 2 := hy₀.trans (div_le_div_of_nonneg_right
        (div_le_self hρ₀.le hMc_ge1) (by norm_num))
      dsimp only [FTilde]
      rw [← mul_sub, norm_mul, norm_inv, norm_pow]
      have hl := hF_lip (c * u) w₀ y₀ (c * w₁) (c * y₁) (hsc hu) hw₀' hy₀' (hsc hw₁) (hsc hy₁)
      have hfac1 : ‖c * u‖ + max ‖w₀‖ ‖y₀‖ + max ‖c * w₁‖ ‖c * y₁‖ ≤
          M_c * (‖u‖ + max ‖w₀‖ ‖y₀‖ + max ‖w₁‖ ‖y₁‖) := by
        rw [norm_mul c u, norm_mul c w₁, norm_mul c y₁, ← mul_max_of_nonneg _ _ (norm_nonneg c)]
        calc ‖c‖ * ‖u‖ + max ‖w₀‖ ‖y₀‖ + ‖c‖ * max ‖w₁‖ ‖y₁‖
            ≤ M_c * ‖u‖ + M_c * max ‖w₀‖ ‖y₀‖ + M_c * max ‖w₁‖ ‖y₁‖ :=
              add_le_add (add_le_add (mul_le_mul_of_nonneg_right hc_le_Mc (norm_nonneg _))
                (le_mul_of_one_le_left (by positivity) hMc_ge1))
                (mul_le_mul_of_nonneg_right hc_le_Mc (by positivity))
          _ = M_c * (‖u‖ + max ‖w₀‖ ‖y₀‖ + max ‖w₁‖ ‖y₁‖) := by ring
      have hfac2 : ‖w₀ - y₀‖ + ‖c * w₁ - c * y₁‖ ≤ M_c * (‖w₀ - y₀‖ + ‖w₁ - y₁‖) := by
        rw [← mul_sub, norm_mul]
        calc ‖w₀ - y₀‖ + ‖c‖ * ‖w₁ - y₁‖
            ≤ M_c * ‖w₀ - y₀‖ + M_c * ‖w₁ - y₁‖ :=
              add_le_add (le_mul_of_one_le_left (norm_nonneg _) hMc_ge1)
                (mul_le_mul_of_nonneg_right hc_le_Mc (norm_nonneg _))
          _ = M_c * (‖w₀ - y₀‖ + ‖w₁ - y₁‖) := by ring
      calc (‖c‖ ^ 2)⁻¹ * ‖F (c * u, w₀, c * w₁) - F (c * u, y₀, c * y₁)‖
          ≤ (‖c‖ ^ 2)⁻¹ * (C_F * (‖c * u‖ + max ‖w₀‖ ‖y₀‖ + max ‖c * w₁‖ ‖c * y₁‖) *
              (‖w₀ - y₀‖ + ‖c * w₁ - c * y₁‖)) := mul_le_mul_of_nonneg_left hl (by positivity)
        _ ≤ (‖c‖ ^ 2)⁻¹ * (C_F * (M_c * (‖u‖ + max ‖w₀‖ ‖y₀‖ + max ‖w₁‖ ‖y₁‖)) *
              (M_c * (‖w₀ - y₀‖ + ‖w₁ - y₁‖))) := by
            gcongr
        _ = (‖c‖ ^ 2)⁻¹ * C_F * M_c ^ 2 * (‖u‖ + max ‖w₀‖ ‖y₀‖ + max ‖w₁‖ ‖y₁‖) *
              (‖w₀ - y₀‖ + ‖w₁ - y₁‖) := by ring
  have haTilde : IsFormalIrregularSol Complex.I FTilde ã := by
    rcases isFormalIrregularSol_iff.mp ha with ⟨ha0, ha_res⟩
    rw [isFormalIrregularSol_iff]
    refine ⟨by dsimp only [ã]; simp [ha0], fun N hN ↦ ?_⟩
    obtain ⟨R_N, hRN_pos, K_N, hKN, hres⟩ := ha_res N hN
    refine ⟨R_N * ‖c‖, mul_pos hRN_pos hc_pos, (‖c‖ ^ 2)⁻¹ * K_N * ‖c‖ ^ N, by positivity,
      fun ζ hζ ↦ ?_⟩
    have hζ_ne : ζ ≠ 0 := norm_pos_iff.mp ((mul_pos hRN_pos hc_pos).trans_le hζ)
    have hzn : R_N ≤ ‖c⁻¹ * ζ‖ := by
      rw [norm_mul, norm_inv]
      exact (le_inv_mul_iff₀ hc_pos).mpr (by simpa [mul_comm] using hζ)
    have hS0 : irregularPartialSum ã N ζ = irregularPartialSum a N (c⁻¹ * ζ) := by
      simp only [irregularPartialSum_apply]
      refine sum_congr rfl fun n _ ↦ ?_
      change c ^ n * a n * (ζ ^ n)⁻¹ = a n * ((c⁻¹ * ζ) ^ n)⁻¹
      rw [mul_pow c⁻¹ ζ n, mul_inv_rev, inv_pow, inv_inv]
      ring
    have hS1 : irregularPartialSumDeriv ã N ζ = c⁻¹ * irregularPartialSumDeriv a N (c⁻¹ * ζ) := by
      simp only [irregularPartialSumDeriv_apply, mul_neg, neg_inj, Finset.mul_sum]
      refine sum_congr rfl fun n _ ↦ ?_
      change (n : ℂ) * (c ^ n * a n) * (ζ ^ (n + 1))⁻¹ =
        c⁻¹ * ((n : ℂ) * a n * ((c⁻¹ * ζ) ^ (n + 1))⁻¹)
      have hterm : ((c⁻¹ * ζ) ^ (n + 1))⁻¹ = c ^ (n + 1) * (ζ ^ (n + 1))⁻¹ := by
        refine inv_eq_of_mul_eq_one_right ?_
        calc (c⁻¹ * ζ) ^ (n + 1) * (c ^ (n + 1) * (ζ ^ (n + 1))⁻¹)
            = (c⁻¹ * c) ^ (n + 1) * (ζ ^ (n + 1) * (ζ ^ (n + 1))⁻¹) := by
                rw [mul_pow c⁻¹ c (n + 1), mul_pow c⁻¹ ζ (n + 1)]; ring
          _ = 1 := by
                rw [inv_mul_cancel₀ hc, one_pow, one_mul,
                  mul_inv_cancel₀ (pow_ne_zero (n + 1) hζ_ne)]
      rw [hterm, pow_succ c n]
      calc (n : ℂ) * (c ^ n * a n) * (ζ ^ (n + 1))⁻¹
          = (c⁻¹ * c) * ((n : ℂ) * (c ^ n * a n) * (ζ ^ (n + 1))⁻¹) := by
              rw [inv_mul_cancel₀ hc, one_mul]
        _ = c⁻¹ * ((n : ℂ) * a n * (c ^ n * c * (ζ ^ (n + 1))⁻¹)) := by ring
    have hS2 : irregularPartialSumDeriv2 ã N ζ =
        (c ^ 2)⁻¹ * irregularPartialSumDeriv2 a N (c⁻¹ * ζ) := by
      simp only [irregularPartialSumDeriv2_apply, Finset.mul_sum]
      refine sum_congr rfl fun n _ ↦ ?_
      change (n : ℂ) * ((n + 1 : ℕ) : ℂ) * (c ^ n * a n) * (ζ ^ (n + 2))⁻¹ =
        (c ^ 2)⁻¹ * ((n : ℂ) * ((n + 1 : ℕ) : ℂ) * a n * ((c⁻¹ * ζ) ^ (n + 2))⁻¹)
      rw [mul_pow c⁻¹ ζ (n + 2), mul_inv_rev, inv_pow, inv_inv]
      have hpow : c ^ (n + 2) = c ^ 2 * c ^ n := by ring
      rw [hpow]
      field_simp [hc]
    have hres_z := hres (c⁻¹ * ζ) hzn
    have hid : irregularPartialSumDeriv2 ã N ζ - Complex.I ^ 2 * irregularPartialSum ã N ζ -
        FTilde (ζ⁻¹, irregularPartialSum ã N ζ, irregularPartialSumDeriv ã N ζ) =
        (c ^ 2)⁻¹ * (irregularPartialSumDeriv2 a N (c⁻¹ * ζ) -
          lam ^ 2 * irregularPartialSum a N (c⁻¹ * ζ) -
          F ((c⁻¹ * ζ)⁻¹, irregularPartialSum a N (c⁻¹ * ζ),
            irregularPartialSumDeriv a N (c⁻¹ * ζ))) := by
      rw [hS0, hS1, hS2]
      dsimp only [FTilde]
      have hcz_inv : c * ζ⁻¹ = (c⁻¹ * ζ)⁻¹ := by rw [mul_inv, inv_inv, mul_comm]
      have hc_s1 : c * (c⁻¹ * irregularPartialSumDeriv a N (c⁻¹ * ζ)) =
          irregularPartialSumDeriv a N (c⁻¹ * ζ) := by
        rw [← mul_assoc, mul_inv_cancel₀ hc, one_mul]
      have hlam2 : lam ^ 2 = -c ^ 2 := by
        rw [hlam_eq, mul_pow Complex.I c 2, Complex.I_sq]; ring
      rw [hcz_inv, hc_s1, hlam2, Complex.I_sq]
      calc (c ^ 2)⁻¹ * irregularPartialSumDeriv2 a N (c⁻¹ * ζ) -
              (-1) * irregularPartialSum a N (c⁻¹ * ζ) -
              (c ^ 2)⁻¹ * F ((c⁻¹ * ζ)⁻¹, irregularPartialSum a N (c⁻¹ * ζ),
                irregularPartialSumDeriv a N (c⁻¹ * ζ))
          = (c ^ 2)⁻¹ * irregularPartialSumDeriv2 a N (c⁻¹ * ζ) +
              ((c ^ 2)⁻¹ * c ^ 2) * irregularPartialSum a N (c⁻¹ * ζ) -
              (c ^ 2)⁻¹ * F ((c⁻¹ * ζ)⁻¹, irregularPartialSum a N (c⁻¹ * ζ),
                irregularPartialSumDeriv a N (c⁻¹ * ζ)) := by
              rw [inv_mul_cancel₀ (pow_ne_zero 2 hc)]; ring
        _ = (c ^ 2)⁻¹ * (irregularPartialSumDeriv2 a N (c⁻¹ * ζ) -
              (-c ^ 2) * irregularPartialSum a N (c⁻¹ * ζ) -
              F ((c⁻¹ * ζ)⁻¹, irregularPartialSum a N (c⁻¹ * ζ),
                irregularPartialSumDeriv a N (c⁻¹ * ζ))) := by ring
    rw [hid, norm_mul, norm_inv, norm_pow]
    calc (‖c‖ ^ 2)⁻¹ * ‖irregularPartialSumDeriv2 a N (c⁻¹ * ζ) -
            lam ^ 2 * irregularPartialSum a N (c⁻¹ * ζ) -
            F ((c⁻¹ * ζ)⁻¹, irregularPartialSum a N (c⁻¹ * ζ),
              irregularPartialSumDeriv a N (c⁻¹ * ζ))‖
        ≤ (‖c‖ ^ 2)⁻¹ * (K_N * (‖c⁻¹ * ζ‖ ^ N)⁻¹) :=
          mul_le_mul_of_nonneg_left hres_z (by positivity)
      _ = (‖c‖ ^ 2)⁻¹ * K_N * ‖c‖ ^ N * (‖ζ‖ ^ N)⁻¹ := by
          have hnorm_cz : ‖c⁻¹ * ζ‖ = ‖c‖⁻¹ * ‖ζ‖ := by rw [norm_mul, norm_inv]
          rw [hnorm_cz, mul_pow, inv_pow, mul_inv_rev, inv_inv]
          ring
  let thetaTilde0 : ℝ := θ₀ + c.arg
  obtain ⟨RTilde, hRTilde_pos, UTilde, hUTilde_open, hUTilde_sub, hUTilde_ne, wTilde, hwTilde_d,
    hwTilde'_d, hode_wTilde, hwTilde_exp, hwTilde'_exp⟩ :=
    exists_holomorphic_irregularSingularSector_I hFTilde haTilde thetaTilde0 hδ0 hδ
  let R : ℝ := RTilde / ‖c‖
  have hR_pos : 0 < R := div_pos hRTilde_pos hc_pos
  let U : Set ℂ := (fun z ↦ c * z) ⁻¹' UTilde
  have hU_open : IsOpen U :=
    (continuous_const.mul continuous_id).isOpen_preimage UTilde hUTilde_open
  have hsect_map : ∀ {r : ℝ} {z : ℂ}, z ∈ closedTruncatedSector θ₀ δ r →
      c * z ∈ closedTruncatedSector thetaTilde0 δ (‖c‖ * r) := fun {r z} hz ↦ by
    rw [mem_closedTruncatedSector_iff] at hz ⊢
    constructor
    · rw [norm_mul c z]; exact mul_le_mul_of_nonneg_left hz.1 hc_pos.le
    · have hc_pol : c = (‖c‖ : ℂ) * Complex.exp ((c.arg : ℂ) * Complex.I) :=
        (Complex.norm_mul_exp_arg_mul_I c).symm
      have hrot : (c * z) * Complex.exp (-(thetaTilde0 : ℂ) * Complex.I) =
          (‖c‖ : ℂ) * (z * Complex.exp (-(θ₀ : ℂ) * Complex.I)) := by
        calc (c * z) * Complex.exp (-(thetaTilde0 : ℂ) * Complex.I)
            = ((‖c‖ : ℂ) * Complex.exp ((c.arg : ℂ) * Complex.I) * z) *
                Complex.exp (-((θ₀ + c.arg : ℝ) : ℂ) * Complex.I) := by rw [← hc_pol]
          _ = (‖c‖ : ℂ) * (z * (Complex.exp ((c.arg : ℂ) * Complex.I) *
                Complex.exp ((-(θ₀ : ℂ) * Complex.I) + (-(c.arg : ℂ) * Complex.I)))) := by
              push_cast; ring_nf
          _ = (‖c‖ : ℂ) * (z * Complex.exp (-(θ₀ : ℂ) * Complex.I)) := by
              rw [← Complex.exp_add,
                show (c.arg : ℂ) * Complex.I +
                    (-(θ₀ : ℂ) * Complex.I + -(c.arg : ℂ) * Complex.I) =
                  -(θ₀ : ℂ) * Complex.I by ring]
      rw [hrot, Complex.mem_closedSector_iff]
      rcases Complex.mem_closedSector_iff.mp hz.2 with hw0 | hwarg
      · left; rw [hw0, mul_zero]
      · right
        rw [Complex.arg_ofReal_mul hc_pos _]
        exact hwarg
  have hsect_sub : closedTruncatedSector θ₀ δ R ⊆ U := fun z hz ↦
    hUTilde_sub (by simpa only [R, mul_div_cancel₀ _ hc_pos.ne'] using hsect_map hz)
  have hU_ne : ∀ z ∈ U, z ≠ 0 := fun z hz ↦ right_ne_zero_of_mul (hUTilde_ne (c * z) hz)
  let w : ℂ → ℂ := fun z ↦ wTilde (c * z)
  have hw_deriv : ∀ z ∈ U, HasDerivAt w (c * deriv wTilde (c * z)) z := fun z hz ↦ by
    have hd_wTilde : HasDerivAt wTilde (deriv wTilde (c * z)) (c * z) :=
      (hwTilde_d.differentiableAt (hUTilde_open.mem_nhds hz)).hasDerivAt
    have hcz : HasDerivAt (fun u : ℂ ↦ c * u) c z := by
      simpa using (hasDerivAt_id z).const_mul c
    exact (hd_wTilde.comp z hcz).congr_deriv (mul_comm _ c)
  have hw_diff : DifferentiableOn ℂ w U := fun z hz ↦
    (hw_deriv z hz).differentiableAt.differentiableWithinAt
  have hderiv_w_eq : ∀ z ∈ U, deriv w z = c * deriv wTilde (c * z) :=
    fun z hz ↦ (hw_deriv z hz).deriv
  have hw'_diff : DifferentiableOn ℂ (deriv w) U := by
    have hcomp : DifferentiableOn ℂ (fun z ↦ c * deriv wTilde (c * z)) U :=
      (differentiableOn_const c).mul
        (hwTilde'_d.comp ((differentiableOn_const c).mul differentiableOn_id) fun z hz ↦ hz)
    exact hcomp.congr hderiv_w_eq
  have hode : ∀ z ∈ U, deriv (deriv w) z - lam ^ 2 * w z = F (z⁻¹, w z, deriv w z) := by
    intro z hz
    have hd_wTilde' : HasDerivAt (deriv wTilde) (deriv (deriv wTilde) (c * z)) (c * z) :=
      (hwTilde'_d.differentiableAt (hUTilde_open.mem_nhds hz)).hasDerivAt
    have hcz : HasDerivAt (fun u : ℂ ↦ c * u) c z := by
      simpa using (hasDerivAt_id z).const_mul c
    have hd2 : HasDerivAt (deriv w) (c * (deriv (deriv wTilde) (c * z) * c)) z :=
      ((hd_wTilde'.comp z hcz).const_mul c).congr_of_eventuallyEq
        (Filter.eventually_of_mem (hU_open.mem_nhds hz) fun u hu ↦ hderiv_w_eq u hu)
    rw [hd2.deriv, hderiv_w_eq z hz]
    have hode_z := hode_wTilde (c * z) hz
    dsimp only [FTilde] at hode_z
    have hcz_inv : c * (c * z)⁻¹ = z⁻¹ := by field_simp [hc, hU_ne z hz]
    rw [hcz_inv] at hode_z
    have hI2 : lam ^ 2 = c ^ 2 * Complex.I ^ 2 := by rw [hlam_eq]; ring
    calc c * (deriv (deriv wTilde) (c * z) * c) - lam ^ 2 * wTilde (c * z)
        = c ^ 2 * (deriv (deriv wTilde) (c * z) - Complex.I ^ 2 * wTilde (c * z)) := by
          rw [hI2]; ring
      _ = c ^ 2 * ((c ^ 2)⁻¹ * F (z⁻¹, wTilde (c * z), c * deriv wTilde (c * z))) := by
          rw [hode_z]
      _ = F (z⁻¹, wTilde (c * z), c * deriv wTilde (c * z)) := by field_simp [hc]
  have htend : Tendsto (fun z : ℂ ↦ c * z) (Asymptotics.closedSectorAtInfFilter θ₀ δ)
      (Asymptotics.closedSectorAtInfFilter thetaTilde0 δ) := by
    intro s hs
    change (fun z : ℂ ↦ c * z) ⁻¹' s ∈ Asymptotics.closedSectorAtInfFilter θ₀ δ
    obtain ⟨R₁, hR₁⟩ := Asymptotics.eventually_closedSectorAtInfFilter_iff.mp hs
    refine Filter.mem_of_superset
      ((closedTruncatedSector_eq_truncatedRotatedClosedSector θ₀ δ (max R₁ 1 / ‖c‖)) ▸
        Asymptotics.truncatedRotatedClosedSector_mem_closedSectorAtInfFilter θ₀ δ
          (max R₁ 1 / ‖c‖))
      fun z hz ↦ show c * z ∈ s from hR₁ (c * z) ?_
    rw [← closedTruncatedSector_eq_truncatedRotatedClosedSector]
    have hcs := hsect_map hz
    rw [mul_div_cancel₀ _ hc_pos.ne'] at hcs
    rw [mem_closedTruncatedSector_iff] at hcs ⊢
    exact ⟨(le_max_left R₁ 1).trans hcs.1, hcs.2⟩
  refine ⟨R, hR_pos, U, hU_open, hsect_sub, hU_ne, w, hw_diff, hw'_diff, hode, ?_, ?_⟩
  · rw [Asymptotics.hasAllOrdersPoincareExpansion_iff]
    intro N
    rw [Asymptotics.hasPoincareExpansion_iff]
    have hbig := (Asymptotics.hasAllOrdersPoincareExpansion_iff.mp hwTilde_exp N).comp_tendsto
      htend
    have hsum : ∀ z : ℂ, ∑ k ∈ Finset.range N, ((c * z) ^ k)⁻¹ • ã k =
        ∑ k ∈ Finset.range N, (z ^ k)⁻¹ • a k := fun z ↦
      sum_congr rfl fun k _ ↦ by
        dsimp only [ã]
        simp only [smul_eq_mul]
        rw [mul_pow, mul_inv_rev, mul_assoc (z ^ k)⁻¹ (c ^ k)⁻¹,
          ← mul_assoc (c ^ k)⁻¹ (c ^ k) (a k), inv_mul_cancel₀ (pow_ne_zero k hc), one_mul]
    have hscale : (fun z : ℂ ↦ ((c * z) ^ N)⁻¹) =O[Asymptotics.closedSectorAtInfFilter θ₀ δ]
        (fun z : ℂ ↦ (z ^ N)⁻¹) := by
      refine Asymptotics.IsBigO.of_bound (‖c‖ ^ N)⁻¹ (Filter.Eventually.of_forall fun z ↦ ?_)
      rw [mul_pow, mul_inv_rev, norm_mul, norm_inv, norm_pow, mul_comm (‖z‖ ^ N)⁻¹]
      simp [norm_inv, norm_pow]
    exact (hbig.congr (fun z ↦ by dsimp only [Function.comp_def, w]; rw [hsum z])
      fun _ ↦ rfl).trans hscale
  · rw [Asymptotics.hasAllOrdersPoincareExpansion_iff]
    intro N
    rw [Asymptotics.hasPoincareExpansion_iff]
    have hbig := ((Asymptotics.hasAllOrdersPoincareExpansion_iff.mp hwTilde'_exp N).comp_tendsto
      htend).const_mul_left c
    have hsum : ∀ z : ℂ, c * ∑ k ∈ Finset.range N, ((c * z) ^ k)⁻¹ •
          formalIrregularDerivCoeff ã k =
        ∑ k ∈ Finset.range N, (z ^ k)⁻¹ • formalIrregularDerivCoeff a k := fun z ↦ by
      rw [Finset.mul_sum]
      refine sum_congr rfl fun k _ ↦ ?_
      cases k with
      | zero => simp [formalIrregularDerivCoeff_zero]
      | succ m =>
          simp only [formalIrregularDerivCoeff_succ, smul_eq_mul, ã]
          rw [mul_pow, mul_inv_rev, pow_succ c m]
          field_simp [hc]
    have hmem_U : U ∈ Asymptotics.closedSectorAtInfFilter θ₀ δ :=
      Filter.mem_of_superset
        ((closedTruncatedSector_eq_truncatedRotatedClosedSector θ₀ δ R) ▸
          Asymptotics.truncatedRotatedClosedSector_mem_closedSectorAtInfFilter θ₀ δ R) hsect_sub
    have hscale : (fun z : ℂ ↦ ((c * z) ^ N)⁻¹) =O[Asymptotics.closedSectorAtInfFilter θ₀ δ]
        (fun z : ℂ ↦ (z ^ N)⁻¹) := by
      refine Asymptotics.IsBigO.of_bound (‖c‖ ^ N)⁻¹ (Filter.Eventually.of_forall fun z ↦ ?_)
      rw [mul_pow, mul_inv_rev, norm_mul, norm_inv, norm_pow, mul_comm (‖z‖ ^ N)⁻¹]
      simp [norm_inv, norm_pow]
    have hcongr : (fun z : ℂ ↦ deriv w z - ∑ k ∈ Finset.range N,
          (z ^ k)⁻¹ • formalIrregularDerivCoeff a k) =ᶠ[Asymptotics.closedSectorAtInfFilter θ₀ δ]
        (fun z : ℂ ↦ c * (deriv wTilde (c * z) - ∑ k ∈ Finset.range N,
          ((c * z) ^ k)⁻¹ • formalIrregularDerivCoeff ã k)) := by
      filter_upwards [hmem_U] with z hz
      rw [hderiv_w_eq z hz, mul_sub, hsum z]
    exact (hbig.congr' hcongr.symm EventuallyEq.rfl).trans hscale

end ODE
