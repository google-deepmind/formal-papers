module

public import PaperLib.Analysis.Fourier.PeriodicSobolev.Ladyzhenskaya
public import PaperLib.Analysis.PDE.PeriodicStokesEigen

import Mathlib.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-!
# Spectral Partial Derivatives and Solenoidal Convective Form

This module defines spectral spatial partial derivatives `periodicPartDeriv` on
`PeriodicSobolev d L 1` and the solenoidal convective trilinear form `stokesConvective` on
`PeriodicSolenoidalH1 d L`, establishing trilinearity, smooth-representative evaluation, vanishing
self-convection for every Stokes eigenmode, 2D and 3D Ladyzhenskaya bounds, and full skew-symmetry
$b(u, v, w) + b(u, w, v) = 0$ via Galerkin smooth approximation.

## Main declarations

* `UnitAddTorus.periodicPartDeriv`, `UnitAddTorus.sum_norm_sq_periodicPartDeriv`,
  `UnitAddTorus.norm_periodicPartDeriv_le`,
  `UnitAddTorus.periodicPartDeriv_ae_eq_scaledTorusPartDeriv`: continuous spectral partial
  derivative $H^1_{\mathrm{per}}([0, L]^d) \to L^2([0, L]^d)$.
* `UnitAddTorus.stokesConvective`, `UnitAddTorus.integrable_stokesConvective_term`,
  `UnitAddTorus.stokesConvective_add_left`, `UnitAddTorus.stokesConvective_add_mid`,
  `UnitAddTorus.stokesConvective_add_right`: convective trilinear form and trilinearity for
  $d \le 3$.
* `UnitAddTorus.stokesConvective_eq_of_smoothRep`,
  `UnitAddTorus.stokesConvective_stokesEigenbasisH1_self`: smooth-representative evaluation and
  mode self-convection vanishing $b(w_n, w_n, w) = 0$.
* `UnitAddTorus.exists_stokesConvective_bound_two`,
  `UnitAddTorus.exists_stokesConvective_self_bound_two`,
  `UnitAddTorus.exists_stokesConvective_bound_of_le_three`,
  `UnitAddTorus.exists_stokesConvective_self_bound_of_le_three`,
  `UnitAddTorus.exists_stokesConvective_bound_three`,
  `UnitAddTorus.exists_stokesConvective_self_bound_three`,
  `UnitAddTorus.exists_stokesConvective_norm_bound`: 2D and 3D Ladyzhenskaya bounds.
* `UnitAddTorus.stokesConvective_skew`, `UnitAddTorus.stokesConvective_self`: skew-symmetry
  $b(u, v, w) + b(u, w, v) = 0$ and self-orthogonality $b(u, v, v) = 0$ for $d \le 3$.

## References

* Dixi Wang, Cheng Yu, *Learning operators for identifying weak solutions to the Navier-Stokes
  equations*, arXiv:2306.10685 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal InnerProductSpace NNReal Real

namespace UnitAddTorus

private theorem subsingleton_periodicSolenoidalL2_of_lt_two {d : ℕ} (hd : d < 2) (L : ℝ)
    [hL : Fact (0 < L)] : Subsingleton (PeriodicSolenoidalL2 d L) := by
  refine ⟨fun u v ↦ PeriodicSolenoidalL2.ext_comp fun i ↦ ?_⟩
  match d with
  | 0 => exact i.elim0
  | 1 =>
    have hu := (isPeriodicDivFree_iff 1 u.val).1
      ((mem_periodicSolenoidalL2Submodule_iff _).1 u.property)
    have hv := (isPeriodicDivFree_iff 1 v.val).1
      ((mem_periodicSolenoidalL2Submodule_iff _).1 v.property)
    have hk0 : ∀ {k : Fin 1 → ℤ}, k ≠ 0 → (k 0 : ℝ) ≠ 0 := fun hne h0 ↦
      hne (funext fun j ↦ by rw [Fin.fin_one_eq_zero j]; exact_mod_cast h0)
    refine eq_of_torusCoeff_eq_periodic hL.out (fun k ↦ ?_) (fun k ↦ ?_)
    · by_cases hk : k = 0
      · subst hk; have h0u := (isPeriodicZeroMean_iff _).1 (hu.1 i)
        have h0v := (isPeriodicZeroMean_iff _).1 (hv.1 i)
        rw [← PeriodicSolenoidalL2.comp_def] at h0u h0v; exact h0u.trans h0v.symm
      · have hu0 := (hu.2 k).1; have hv0 := (hv.2 k).1; rw [Fin.sum_univ_one] at hu0 hv0
        simp_rw [Fin.fin_one_eq_zero i, PeriodicSolenoidalL2.comp_def]
        exact ((mul_eq_zero.1 hu0).resolve_left (hk0 hk)).trans
          ((mul_eq_zero.1 hv0).resolve_left (hk0 hk)).symm
    · by_cases hk : k = 0
      · subst hk; simp [torusSinCoeff_zero]
      · have hu0 := (hu.2 k).2; have hv0 := (hv.2 k).2; rw [Fin.sum_univ_one] at hu0 hv0
        simp_rw [Fin.fin_one_eq_zero i, PeriodicSolenoidalL2.comp_def]
        exact ((mul_eq_zero.1 hu0).resolve_left (hk0 hk)).trans
          ((mul_eq_zero.1 hv0).resolve_left (hk0 hk)).symm
  | n + 2 => omega


/-! ### 4. Spectral Partial Derivatives and Solenoidal Convective Form -/

section SpectralDerivAndConvective

private theorem coord_freq_sq_le {d : ℕ} (L : ℝ) (i : Fin d) (k : Fin d → ℤ) :
    (2 * Real.pi * (k i : ℝ) / L) ^ 2 ≤ 1 + periodicFreqSq L k := by
  rw [periodicFreqSq_def]
  linarith [Finset.single_le_sum (fun j _ ↦ sq_nonneg (2 * Real.pi * (k j : ℝ) / L))
    (Finset.mem_univ i)]

private def periodicPartDerivAux {d : ℕ} {L : ℝ} [hL : Fact (0 < L)] (i : Fin d)
    (g : PeriodicSobolev d L 1) : Lp ℝ 2 (periodicBoxMeasure d L) :=
  let c : (Fin d → ℤ) → ℝ := fun k ↦ -(2 * Real.pi * (k i : ℝ) / L) * torusSinCoeff g.val k
  let s : (Fin d → ℤ) → ℝ := fun k ↦ (2 * Real.pi * (k i : ℝ) / L) * torusCosCoeff g.val k
  have hsum : Summable fun k : Fin d → ℤ ↦ c k ^ 2 + s k ^ 2 := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_)
      ((memPeriodicSobolev_iff L 1 g.val).1 g.mem)
    have : c k ^ 2 + s k ^ 2 = (2 * Real.pi * (k i : ℝ) / L) ^ 2 *
        (torusCosCoeff g.val k ^ 2 + torusSinCoeff g.val k ^ 2) := by simp only [c, s]; ring
    rw [this, pow_one]; exact mul_le_mul_of_nonneg_right (coord_freq_sq_le L i k) (by positivity)
  ofRealFourierCoeffs hL.out c s hsum

private theorem torusCoeff_periodicPartDerivAux {d : ℕ} {L : ℝ} [hL : Fact (0 < L)] (i : Fin d)
    (g : PeriodicSobolev d L 1) (k : Fin d → ℤ) :
    torusCosCoeff (periodicPartDerivAux i g) k =
      -(2 * Real.pi * (k i : ℝ) / L) * torusSinCoeff g.val k ∧
    torusSinCoeff (periodicPartDerivAux i g) k =
      (2 * Real.pi * (k i : ℝ) / L) * torusCosCoeff g.val k :=
  let hc m : -(2 * Real.pi * ((-m) i : ℝ) / L) * torusSinCoeff g.val (-m) =
      -(2 * Real.pi * (m i : ℝ) / L) * torusSinCoeff g.val m := by
    simp only [Pi.neg_apply, Int.cast_neg, torusSinCoeff_neg]; ring
  let hs m : (2 * Real.pi * ((-m) i : ℝ) / L) * torusCosCoeff g.val (-m) =
      -((2 * Real.pi * (m i : ℝ) / L) * torusCosCoeff g.val m) := by
    simp only [Pi.neg_apply, Int.cast_neg, torusCosCoeff_neg]; ring
  ⟨torusCosCoeff_ofRealFourierCoeffs hL.out _ _ hc hs _ k,
   torusSinCoeff_ofRealFourierCoeffs hL.out _ _ hc hs _ k⟩

/-- Continuous spectral partial derivative $\partial_{x_i} \colon H^1_{\mathrm{per}}([0, L]^d)
\to L^2([0, L]^d)$ defined in Fourier coordinates. -/
def periodicPartDeriv {d : ℕ} {L : ℝ} [hL : Fact (0 < L)] (i : Fin d) :
    PeriodicSobolev d L 1 →L[ℝ] Lp ℝ 2 (periodicBoxMeasure d L) :=
  LinearMap.mkContinuous
    { toFun := periodicPartDerivAux i
      map_add' := fun f g ↦ eq_of_torusCoeff_eq_periodic hL.out
        (fun k ↦ by simp only [(torusCoeff_periodicPartDerivAux i _ k).1,
          PeriodicSobolev.val_add, torusCosCoeff_add_periodic hL.out,
          torusSinCoeff_add_periodic hL.out]; ring)
        (fun k ↦ by simp only [(torusCoeff_periodicPartDerivAux i _ k).2,
          PeriodicSobolev.val_add, torusCosCoeff_add_periodic hL.out,
          torusSinCoeff_add_periodic hL.out]; ring)
      map_smul' := fun r g ↦ eq_of_torusCoeff_eq_periodic hL.out
        (fun k ↦ by simp only [(torusCoeff_periodicPartDerivAux i _ k).1,
          PeriodicSobolev.val_smul, torusCosCoeff_smul_periodic hL.out,
          torusSinCoeff_smul_periodic hL.out, RingHom.id_apply]; ring)
        (fun k ↦ by simp only [(torusCoeff_periodicPartDerivAux i _ k).2,
          PeriodicSobolev.val_smul, torusCosCoeff_smul_periodic hL.out,
          torusSinCoeff_smul_periodic hL.out, RingHom.id_apply]; ring) }
    1 fun g ↦ by
      rw [one_mul]; dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      have h1 := hasSum_norm_sq_periodicBoxMeasure hL.out (periodicPartDerivAux i g)
      have h2 := PeriodicSobolev.hasSum_norm_sq g
      have hsq : ‖periodicPartDerivAux i g‖ ^ 2 ≤ ‖g‖ ^ 2 := by
        rw [← h1.tsum_eq, ← h2.tsum_eq]
        refine h1.summable.tsum_le_tsum (fun k ↦ ?_) h2.summable
        rw [(torusCoeff_periodicPartDerivAux i g k).1, (torusCoeff_periodicPartDerivAux i g k).2]
        have heq : L ^ d * ((-(2 * Real.pi * (k i : ℝ) / L) * torusSinCoeff g.val k) ^ 2 +
              ((2 * Real.pi * (k i : ℝ) / L) * torusCosCoeff g.val k) ^ 2) =
            L ^ d * (2 * Real.pi * (k i : ℝ) / L) ^ 2 *
              (torusCosCoeff g.val k ^ 2 + torusSinCoeff g.val k ^ 2) := by ring
        rw [heq, pow_one]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (coord_freq_sq_le L i k) (pow_nonneg hL.out.le d))
          (by positivity)
      nlinarith [norm_nonneg (periodicPartDerivAux i g), norm_nonneg g]

/-- Cosine Fourier coefficient of `periodicPartDeriv i g`. -/
@[simp, grind =]
theorem torusCosCoeff_periodicPartDeriv {d : ℕ} {L : ℝ} [Fact (0 < L)] (i : Fin d)
    (g : PeriodicSobolev d L 1) (k : Fin d → ℤ) :
    torusCosCoeff (periodicPartDeriv i g) k =
      -(2 * Real.pi * (k i : ℝ) / L) * torusSinCoeff g.val k :=
  (torusCoeff_periodicPartDerivAux i g k).1

/-- Sine Fourier coefficient of `periodicPartDeriv i g`. -/
@[simp, grind =]
theorem torusSinCoeff_periodicPartDeriv {d : ℕ} {L : ℝ} [Fact (0 < L)] (i : Fin d)
    (g : PeriodicSobolev d L 1) (k : Fin d → ℤ) :
    torusSinCoeff (periodicPartDeriv i g) k =
      (2 * Real.pi * (k i : ℝ) / L) * torusCosCoeff g.val k :=
  (torusCoeff_periodicPartDerivAux i g k).2

/-- Sum of squared $L^2$ norms of `periodicPartDeriv i g` equals `periodicGradEnergy d L g`. -/
theorem sum_norm_sq_periodicPartDeriv {d : ℕ} {L : ℝ} [hL : Fact (0 < L)]
    (g : PeriodicSobolev d L 1) :
    ∑ i : Fin d, ‖periodicPartDeriv i g‖ ^ 2 = periodicGradEnergy d L g := by
  have hsum := hasSum_sum (s := (Finset.univ : Finset (Fin d))) fun i _ ↦
    hasSum_norm_sq_periodicBoxMeasure hL.out (periodicPartDeriv i g)
  refine (hsum.congr_fun fun k ↦ ?_).unique (hasSum_periodicGradEnergy g)
  simp only [torusCosCoeff_periodicPartDeriv, torusSinCoeff_periodicPartDeriv, periodicFreqSq_def]
  rw [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Squared $L^2$ norm of `periodicPartDeriv i g` is bounded by `periodicGradEnergy d L g`. -/
theorem norm_sq_periodicPartDeriv_le {d : ℕ} {L : ℝ} [Fact (0 < L)] (i : Fin d)
    (g : PeriodicSobolev d L 1) : ‖periodicPartDeriv i g‖ ^ 2 ≤ periodicGradEnergy d L g := by
  rw [← sum_norm_sq_periodicPartDeriv g]
  exact Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖periodicPartDeriv j g‖) (Finset.mem_univ i)

/-- Contraction bound `‖periodicPartDeriv i g‖ ≤ ‖g‖`. -/
theorem norm_periodicPartDeriv_le {d : ℕ} {L : ℝ} [Fact (0 < L)] (i : Fin d)
    (g : PeriodicSobolev d L 1) : ‖periodicPartDeriv i g‖ ≤ ‖g‖ := by
  have hsq : ‖periodicPartDeriv i g‖ ^ 2 ≤ ‖g‖ ^ 2 := by
    rw [norm_sq_one_eq_L2_add_periodicGradEnergy]
    linarith [norm_sq_periodicPartDeriv_le i g, sq_nonneg ‖PeriodicSobolev.toL2 g‖]
  nlinarith [norm_nonneg (periodicPartDeriv i g), norm_nonneg g]

/-- For a $C^1$ periodic representative `g` of `gS`, `periodicPartDeriv i gS` agrees a.e. with
`scaledTorusPartDeriv d L g i`. -/
theorem periodicPartDeriv_ae_eq_scaledTorusPartDeriv {d : ℕ} {L : ℝ} [hL : Fact (0 < L)]
    {g : UnitAddTorus (Fin d) → ℝ} (hg : ContDiff ℝ 1 (TauCeti.UnitAddTorus.torusLift g))
    (gS : PeriodicSobolev d L 1)
    (hrep : (gS.val : UnitAddTorus (Fin d) → ℝ) =ᵐ[periodicBoxMeasure d L] g) (i : Fin d) :
    (periodicPartDeriv i gS : UnitAddTorus (Fin d) → ℝ) =ᵐ[periodicBoxMeasure d L]
      scaledTorusPartDeriv d L g i := by
  have hmem : MemLp (scaledTorusPartDeriv d L g i) 2 (periodicBoxMeasure d L) :=
    (continuous_scaledTorusPartDeriv L hg i).memLp_of_hasCompactSupport (.of_compactSpace _)
  have hae := (ae_periodicBoxMeasure_iff hL.out).1 hmem.coeFn_toLp
  have heq : periodicPartDeriv i gS = hmem.toLp (scaledTorusPartDeriv d L g i) :=
    eq_of_torusCoeff_eq_periodic hL.out
      (fun k ↦ by rw [torusCosCoeff_periodicPartDeriv, torusCosCoeff_congr_ae hae,
        torusCosCoeff_scaledTorusPartDeriv L hg i k,
        torusSinCoeff_congr_ae ((ae_periodicBoxMeasure_iff hL.out).1 hrep)])
      (fun k ↦ by rw [torusSinCoeff_periodicPartDeriv, torusSinCoeff_congr_ae hae,
        torusSinCoeff_scaledTorusPartDeriv L hg i k,
        torusCosCoeff_congr_ae ((ae_periodicBoxMeasure_iff hL.out).1 hrep)])
  exact heq ▸ hmem.coeFn_toLp

/-- Solenoidal convective trilinear form
$b(u, v, w) = \sum_{i, j} \int_{[0, L]^d} u_i (\partial_i v_j) w_j \, dx$
for `u, v, w : PeriodicSolenoidalH1 d L`. -/
def stokesConvective {d : ℕ} {L : ℝ} [Fact (0 < L)] (u v w : PeriodicSolenoidalH1 d L) : ℝ :=
  ∑ i : Fin d, ∑ j : Fin d,
    ∫ z, ((u.comp i).val : UnitAddTorus (Fin d) → ℝ) z *
      (periodicPartDeriv i (v.comp j) : UnitAddTorus (Fin d) → ℝ) z *
      ((w.comp j).val : UnitAddTorus (Fin d) → ℝ) z ∂(periodicBoxMeasure d L)

/-- Definitional unfolding of `stokesConvective`. -/
theorem stokesConvective_def {d : ℕ} {L : ℝ} [Fact (0 < L)]
    (u v w : PeriodicSolenoidalH1 d L) :
    stokesConvective u v w = ∑ i : Fin d, ∑ j : Fin d,
      ∫ z, ((u.comp i).val : UnitAddTorus (Fin d) → ℝ) z *
        (periodicPartDeriv i (v.comp j) : UnitAddTorus (Fin d) → ℝ) z *
        ((w.comp j).val : UnitAddTorus (Fin d) → ℝ) z ∂(periodicBoxMeasure d L) := by rfl

private theorem holderTriple_four_four_two : ENNReal.HolderTriple 4 4 2 :=
  ⟨by rw [← ENNReal.toReal_eq_toReal_iff' (by simp) (by simp),
    ENNReal.toReal_add (by simp) (by simp)]; norm_num⟩

/-- Integrability of each convective integrand term for `d ≤ 3`. -/
theorem integrable_stokesConvective_term {d : ℕ} (hd : d ≤ 3) {L : ℝ} [Fact (0 < L)]
    (u v w : PeriodicSolenoidalH1 d L) (i j : Fin d) :
    Integrable (fun z ↦ ((u.comp i).val : UnitAddTorus (Fin d) → ℝ) z *
      (periodicPartDeriv i (v.comp j) : UnitAddTorus (Fin d) → ℝ) z *
      ((w.comp j).val : UnitAddTorus (Fin d) → ℝ) z) (periodicBoxMeasure d L) := by
  have : ENNReal.HolderTriple 4 4 2 := holderTriple_four_four_two
  exact (((PeriodicSobolev.memLp_four_of_le_three hd (u.comp i)).mul (r := 2)
    (PeriodicSobolev.memLp_four_of_le_three hd (w.comp j))).integrable_mul
    (Lp.memLp (periodicPartDeriv i (v.comp j)))).congr
    (Eventually.of_forall fun z ↦ by dsimp only [Pi.mul_apply]; ring)

private theorem stokesConvective_eq_zero_of_ae {d : ℕ} {L : ℝ} [Fact (0 < L)]
    {u v w : PeriodicSolenoidalH1 d L}
    (h : ∀ i j : Fin d, (fun z ↦ ((u.comp i).val : UnitAddTorus (Fin d) → ℝ) z *
      (periodicPartDeriv i (v.comp j) : UnitAddTorus (Fin d) → ℝ) z *
      ((w.comp j).val : UnitAddTorus (Fin d) → ℝ) z) =ᵐ[periodicBoxMeasure d L] fun _ ↦ 0) :
    stokesConvective u v w = 0 :=
  Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦
    (integral_congr_ae (h i j)).trans (MeasureTheory.integral_zero (UnitAddTorus (Fin d)) ℝ)

/-- `stokesConvective 0 v w = 0`. -/
@[simp] theorem stokesConvective_zero_left {d : ℕ} {L : ℝ} [Fact (0 < L)]
    (v w : PeriodicSolenoidalH1 d L) : stokesConvective 0 v w = 0 :=
  stokesConvective_eq_zero_of_ae fun _ _ ↦ by
    filter_upwards [Lp.coeFn_zero ℝ 2 (periodicBoxMeasure d L)] with z hz
    rw [PeriodicSolenoidalH1.comp_zero, PeriodicSobolev.val_zero, hz, Pi.zero_apply,
      zero_mul, zero_mul]

/-- `stokesConvective u 0 w = 0`. -/
@[simp] theorem stokesConvective_zero_mid {d : ℕ} {L : ℝ} [Fact (0 < L)]
    (u w : PeriodicSolenoidalH1 d L) : stokesConvective u 0 w = 0 :=
  stokesConvective_eq_zero_of_ae fun _ _ ↦ by
    filter_upwards [Lp.coeFn_zero ℝ 2 (periodicBoxMeasure d L)] with z hz
    rw [PeriodicSolenoidalH1.comp_zero, map_zero, hz, Pi.zero_apply, mul_zero, zero_mul]

/-- `stokesConvective u v 0 = 0`. -/
@[simp] theorem stokesConvective_zero_right {d : ℕ} {L : ℝ} [Fact (0 < L)]
    (u v : PeriodicSolenoidalH1 d L) : stokesConvective u v 0 = 0 :=
  stokesConvective_eq_zero_of_ae fun _ _ ↦ by
    filter_upwards [Lp.coeFn_zero ℝ 2 (periodicBoxMeasure d L)] with z hz
    rw [PeriodicSolenoidalH1.comp_zero, PeriodicSobolev.val_zero, hz, Pi.zero_apply, mul_zero]

/-- Scalar homogeneity of `stokesConvective` in its first argument. -/
theorem stokesConvective_smul_left {d : ℕ} {L : ℝ} [Fact (0 < L)] (c : ℝ)
    (u v w : PeriodicSolenoidalH1 d L) :
    stokesConvective (c • u) v w = c * stokesConvective u v w := by
  simp only [stokesConvective_def, PeriodicSolenoidalH1.comp_smul, PeriodicSobolev.val_smul,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← integral_const_mul]; refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_smul c (u.comp i).val] with z hz; rw [hz]; dsimp; ring

/-- Scalar homogeneity of `stokesConvective` in its second argument. -/
theorem stokesConvective_smul_mid {d : ℕ} {L : ℝ} [Fact (0 < L)] (c : ℝ)
    (u v w : PeriodicSolenoidalH1 d L) :
    stokesConvective u (c • v) w = c * stokesConvective u v w := by
  simp only [stokesConvective_def, PeriodicSolenoidalH1.comp_smul, map_smul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← integral_const_mul]; refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_smul c (periodicPartDeriv i (v.comp j))] with z hz
  rw [hz]; dsimp; ring

/-- Scalar homogeneity of `stokesConvective` in its third argument. -/
theorem stokesConvective_smul_right {d : ℕ} {L : ℝ} [Fact (0 < L)] (c : ℝ)
    (u v w : PeriodicSolenoidalH1 d L) :
    stokesConvective u v (c • w) = c * stokesConvective u v w := by
  simp only [stokesConvective_def, PeriodicSolenoidalH1.comp_smul, PeriodicSobolev.val_smul,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← integral_const_mul]; refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_smul c (w.comp j).val] with z hz; rw [hz]; dsimp; ring

/-- Negation of `stokesConvective` in its first argument. -/
theorem stokesConvective_neg_left {d : ℕ} {L : ℝ} [Fact (0 < L)]
    (u v w : PeriodicSolenoidalH1 d L) :
    stokesConvective (-u) v w = -stokesConvective u v w := by
  rw [← neg_one_smul ℝ u, stokesConvective_smul_left]; ring

/-- Negation of `stokesConvective` in its second argument. -/
theorem stokesConvective_neg_mid {d : ℕ} {L : ℝ} [Fact (0 < L)]
    (u v w : PeriodicSolenoidalH1 d L) :
    stokesConvective u (-v) w = -stokesConvective u v w := by
  rw [← neg_one_smul ℝ v, stokesConvective_smul_mid]; ring

/-- Negation of `stokesConvective` in its third argument. -/
theorem stokesConvective_neg_right {d : ℕ} {L : ℝ} [Fact (0 < L)]
    (u v w : PeriodicSolenoidalH1 d L) :
    stokesConvective u v (-w) = -stokesConvective u v w := by
  rw [← neg_one_smul ℝ w, stokesConvective_smul_right]; ring

/-- Additivity of `stokesConvective` in its first argument for `d ≤ 3`. -/
theorem stokesConvective_add_left {d : ℕ} (hd : d ≤ 3) {L : ℝ} [Fact (0 < L)]
    (u₁ u₂ v w : PeriodicSolenoidalH1 d L) :
    stokesConvective (u₁ + u₂) v w = stokesConvective u₁ v w + stokesConvective u₂ v w := by
  simp only [stokesConvective_def, PeriodicSolenoidalH1.comp_add, PeriodicSobolev.val_add,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← integral_add (integrable_stokesConvective_term hd u₁ v w i j)
    (integrable_stokesConvective_term hd u₂ v w i j)]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_add (u₁.comp i).val (u₂.comp i).val] with z hz; rw [hz]; dsimp; ring

/-- Additivity of `stokesConvective` in its second argument for `d ≤ 3`. -/
theorem stokesConvective_add_mid {d : ℕ} (hd : d ≤ 3) {L : ℝ} [Fact (0 < L)]
    (u v₁ v₂ w : PeriodicSolenoidalH1 d L) :
    stokesConvective u (v₁ + v₂) w = stokesConvective u v₁ w + stokesConvective u v₂ w := by
  simp only [stokesConvective_def, PeriodicSolenoidalH1.comp_add, map_add,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← integral_add (integrable_stokesConvective_term hd u v₁ w i j)
    (integrable_stokesConvective_term hd u v₂ w i j)]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_add (periodicPartDeriv i (v₁.comp j))
    (periodicPartDeriv i (v₂.comp j))] with z hz; rw [hz]; dsimp; ring

/-- Additivity of `stokesConvective` in its third argument for `d ≤ 3`. -/
theorem stokesConvective_add_right {d : ℕ} (hd : d ≤ 3) {L : ℝ} [Fact (0 < L)]
    (u v w₁ w₂ : PeriodicSolenoidalH1 d L) :
    stokesConvective u v (w₁ + w₂) = stokesConvective u v w₁ + stokesConvective u v w₂ := by
  simp only [stokesConvective_def, PeriodicSolenoidalH1.comp_add, PeriodicSobolev.val_add,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← integral_add (integrable_stokesConvective_term hd u v w₁ i j)
    (integrable_stokesConvective_term hd u v w₂ i j)]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_add (w₁.comp j).val (w₂.comp j).val] with z hz; rw [hz]; dsimp; ring

/-- Subtraction in the first argument of `stokesConvective` for `d ≤ 3`. -/
theorem stokesConvective_sub_left {d : ℕ} (hd : d ≤ 3) {L : ℝ} [Fact (0 < L)]
    (u₁ u₂ v w : PeriodicSolenoidalH1 d L) :
    stokesConvective (u₁ - u₂) v w = stokesConvective u₁ v w - stokesConvective u₂ v w := by
  rw [sub_eq_add_neg, stokesConvective_add_left hd, stokesConvective_neg_left, sub_eq_add_neg]

/-- Subtraction in the second argument of `stokesConvective` for `d ≤ 3`. -/
theorem stokesConvective_sub_mid {d : ℕ} (hd : d ≤ 3) {L : ℝ} [Fact (0 < L)]
    (u v₁ v₂ w : PeriodicSolenoidalH1 d L) :
    stokesConvective u (v₁ - v₂) w = stokesConvective u v₁ w - stokesConvective u v₂ w := by
  rw [sub_eq_add_neg, stokesConvective_add_mid hd, stokesConvective_neg_mid, sub_eq_add_neg]

/-- Subtraction in the third argument of `stokesConvective` for `d ≤ 3`. -/
theorem stokesConvective_sub_right {d : ℕ} (hd : d ≤ 3) {L : ℝ} [Fact (0 < L)]
    (u v w₁ w₂ : PeriodicSolenoidalH1 d L) :
    stokesConvective u v (w₁ - w₂) = stokesConvective u v w₁ - stokesConvective u v w₂ := by
  rw [sub_eq_add_neg, stokesConvective_add_right hd, stokesConvective_neg_right, sub_eq_add_neg]

/-- Evaluation of `stokesConvective u v w` on smooth representatives `U, V, W`. -/
theorem stokesConvective_eq_of_smoothRep {d : ℕ} {L : ℝ} [hL : Fact (0 < L)]
    {u v w : PeriodicSolenoidalH1 d L} {U V W : UnitAddTorus (Fin d) → Fin d → ℝ}
    (hU : ∀ i : Fin d,
      ((u.comp i).val : UnitAddTorus (Fin d) → ℝ) =ᵐ[periodicBoxMeasure d L] fun z ↦ U z i)
    (hV_cont : ∀ i : Fin d, ContDiff ℝ 1 (TauCeti.UnitAddTorus.torusLift fun z ↦ V z i))
    (hV : ∀ i : Fin d,
      ((v.comp i).val : UnitAddTorus (Fin d) → ℝ) =ᵐ[periodicBoxMeasure d L] fun z ↦ V z i)
    (hW : ∀ i : Fin d,
      ((w.comp i).val : UnitAddTorus (Fin d) → ℝ) =ᵐ[periodicBoxMeasure d L] fun z ↦ W z i) :
    stokesConvective u v w = ∑ i : Fin d, ∑ j : Fin d,
      ∫ z, U z i * scaledTorusPartDeriv d L (fun z' ↦ V z' j) i z * W z j
        ∂(periodicBoxMeasure d L) := by
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ integral_congr_ae ?_
  filter_upwards [hU i, periodicPartDeriv_ae_eq_scaledTorusPartDeriv (hV_cont j) (v.comp j)
    (hV j) i, hW j] with z hz1 hz2 hz3
  rw [hz1, hz2, hz3]

/-- Exact vanishing of $b(w_n, w_n, w) = 0$ for any Stokes eigenbasis vector `w_n` (`d ≥ 2`). -/
theorem stokesConvective_stokesEigenbasisH1_self (d : ℕ) (hd : 2 ≤ d) (L : ℝ) [hL : Fact (0 < L)]
    (n : ℕ) (w : PeriodicSolenoidalH1 d L) :
    stokesConvective (stokesEigenbasisH1 d hd L n) (stokesEigenbasisH1 d hd L n) w = 0 := by
  let en := stokesEigenbasisH1 d hd L n; let wn := stokesEigenbasisSmoothRep d hd L n
  have hrep (i : Fin d) :
      ((en.comp i).val : UnitAddTorus (Fin d) → ℝ) =ᵐ[periodicBoxMeasure d L] fun z ↦ wn z i := by
    rw [← PeriodicSobolev.toL2_apply, ← PeriodicSolenoidalH1.toL2_comp, stokesEigenbasisH1_toL2]
    exact stokesEigenbasis_comp_ae_eq_smoothRep d hd L n i
  have hc1 (i : Fin d) : ContDiff ℝ 1 (TauCeti.UnitAddTorus.torusLift fun z ↦ wn z i) :=
    (isSmoothPeriodicTorus_stokesEigenbasisSmoothRep d hd hL.out.ne' n i
      ).contDiff_one_torusLift hL.out.ne'
  rw [stokesConvective_eq_of_smoothRep hrep hc1 hrep (fun _ ↦ EventuallyEq.rfl), Finset.sum_comm]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  have hint (i : Fin d) : Integrable (fun z ↦ wn z i *
      scaledTorusPartDeriv d L (fun z' ↦ wn z' j) i z *
      ((w.comp j).val : UnitAddTorus (Fin d) → ℝ) z) (periodicBoxMeasure d L) :=
    have hcont : Continuous (fun z ↦ wn z i * scaledTorusPartDeriv d L (fun z' ↦ wn z' j) i z) :=
      ((isSmoothPeriodicTorus_stokesEigenbasisSmoothRep d hd hL.out.ne' n i
        ).continuous hL.out.ne').mul (continuous_scaledTorusPartDeriv L (hc1 j) i)
    have hmem : MemLp (fun z ↦ wn z i * scaledTorusPartDeriv d L (fun z' ↦ wn z' j) i z) 2
        (periodicBoxMeasure d L) :=
      hcont.memLp_of_hasCompactSupport (.of_compactSpace _)
    (hmem.integrable_mul (Lp.memLp (w.comp j).val)).congr (Eventually.of_forall fun _ ↦ rfl)
  rw [← integral_finsetSum _ fun i _ ↦ hint i]
  rw [show (fun z ↦ ∑ i : Fin d, wn z i * scaledTorusPartDeriv d L (fun z' ↦ wn z' j) i z *
      ((w.comp j).val : UnitAddTorus (Fin d) → ℝ) z) = fun _ ↦ 0 from funext fun z ↦ by
    rw [← Finset.sum_mul, stokesEigenbasisSmoothRep_self_convection_eq_zero d hd L n z j, zero_mul]]
  exact MeasureTheory.integral_zero (UnitAddTorus (Fin d)) ℝ

private theorem norm_sq_L2_eq_integral_sq {d : ℕ} {L : ℝ} (g : Lp ℝ 2 (periodicBoxMeasure d L)) :
    ∫ z, ((g : UnitAddTorus (Fin d) → ℝ) z) ^ 2 ∂(periodicBoxMeasure d L) = ‖g‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  exact integral_congr_ae (Eventually.of_forall fun z ↦ by simp [sq])

private theorem stokesConvective_pow_four_le {d : ℕ} (hd : d ≤ 3) {L : ℝ} [Fact (0 < L)]
    (u v w : PeriodicSolenoidalH1 d L) :
    |stokesConvective u v w| ^ 4 ≤ (d : ℝ) ^ 2 *
      (∑ i : Fin d, ∫ z, ((u.comp i).val : UnitAddTorus (Fin d) → ℝ) z ^ 4
        ∂(periodicBoxMeasure d L)) *
      (∑ j : Fin d, ∫ z, ((w.comp j).val : UnitAddTorus (Fin d) → ℝ) z ^ 4
        ∂(periodicBoxMeasure d L)) * ‖v‖ ^ 4 := by
  let μ := periodicBoxMeasure d L
  let U : Fin d → UnitAddTorus (Fin d) → ℝ := fun i z ↦ ((u.comp i).val : _) z
  let W : Fin d → UnitAddTorus (Fin d) → ℝ := fun j z ↦ ((w.comp j).val : _) z
  let dV : Fin d → Fin d → UnitAddTorus (Fin d) → ℝ :=
    fun i j z ↦ (periodicPartDeriv i (v.comp j) : _) z
  let J : Fin d × Fin d → ℝ := fun p ↦ ∫ z, U p.1 z ^ 2 * W p.2 z ^ 2 ∂μ
  let K : Fin d × Fin d → ℝ := fun p ↦ ∫ z, dV p.1 p.2 z ^ 2 ∂μ
  have : ENNReal.HolderTriple 4 4 2 := holderTriple_four_four_two
  have hJK p : 0 ≤ J p ∧ 0 ≤ K p := ⟨integral_nonneg fun _ ↦ by positivity,
    integral_nonneg fun _ ↦ by positivity⟩
  have hterm p :
      |∫ z, U p.1 z * dV p.1 p.2 z * W p.2 z ∂μ| ≤ Real.sqrt (J p) * Real.sqrt (K p) := by
    let f1 : UnitAddTorus (Fin d) → ℝ := fun z ↦ U p.1 z * W p.2 z
    have hf1_mem : MemLp f1 2 μ := by
      have hm := (PeriodicSobolev.memLp_four_of_le_three hd (u.comp p.1)).mul (r := 2)
        (PeriodicSobolev.memLp_four_of_le_three hd (w.comp p.2))
      exact hm.ae_eq (Eventually.of_forall fun z ↦ rfl)
    have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq hf1_mem
      (Lp.memLp (periodicPartDeriv p.1 (v.comp p.2)))
    have h1 : (∫ z, U p.1 z * dV p.1 p.2 z * W p.2 z ∂μ) = ∫ z, f1 z * dV p.1 p.2 z ∂μ :=
      integral_congr_ae (Eventually.of_forall fun z ↦ by dsimp [f1, U, W, dV]; ring)
    have h2 : J p = ∫ z, f1 z ^ 2 ∂μ :=
      integral_congr_ae (Eventually.of_forall fun z ↦ by dsimp [f1, J, U, W]; ring)
    have hcs' : (∫ z, U p.1 z * dV p.1 p.2 z * W p.2 z ∂μ) ^ 2 ≤ J p * K p := by
      rw [h1, h2]; exact hcs
    have hsq : |∫ z, U p.1 z * dV p.1 p.2 z * W p.2 z ∂μ| ^ 2 ≤
        (Real.sqrt (J p) * Real.sqrt (K p)) ^ 2 := by
      rw [sq_abs, mul_pow, Real.sq_sqrt (hJK p).1, Real.sq_sqrt (hJK p).2]; exact hcs'
    nlinarith [abs_nonneg (∫ z, U p.1 z * dV p.1 p.2 z * W p.2 z ∂μ),
      mul_nonneg (Real.sqrt_nonneg (J p)) (Real.sqrt_nonneg (K p))]
  have hK_sum : ∑ p : Fin d × Fin d, K p = ‖v‖ ^ 2 := by
    rw [Fintype.sum_prod_type]
    simp_rw [show ∀ i j, K (i, j) = ‖periodicPartDeriv i (v.comp j)‖ ^ 2 from
      fun i j ↦ norm_sq_L2_eq_integral_sq (periodicPartDeriv i (v.comp j))]
    rw [Finset.sum_comm]; simp_rw [sum_norm_sq_periodicPartDeriv, PeriodicSolenoidalH1.comp_def]
    rw [PeriodicSolenoidalH1.norm_sq_eq_periodicVecGradEnergy, periodicVecGradEnergy_def]
  have hcs1 : |stokesConvective u v w| ^ 2 ≤ (∑ p : Fin d × Fin d, J p) * ‖v‖ ^ 2 := by
    have hp2 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d × Fin d))
      (fun p ↦ Real.sqrt (J p)) (fun p ↦ Real.sqrt (K p))
    simp_rw [Real.sq_sqrt (hJK _).1, Real.sq_sqrt (hJK _).2, hK_sum] at hp2
    have hsum_abs : |stokesConvective u v w| ≤
        ∑ p : Fin d × Fin d, Real.sqrt (J p) * Real.sqrt (K p) := by
      rw [stokesConvective_def, ← Fintype.sum_prod_type']
      exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ ↦ hterm p)
    exact (pow_le_pow_left₀ (abs_nonneg _) hsum_abs 2).trans hp2
  have hJ_sum_sq : (∑ p : Fin d × Fin d, J p) ^ 2 ≤ (d : ℝ) ^ 2 *
      ((∑ i : Fin d, ∫ z, U i z ^ 4 ∂μ) * ∑ j : Fin d, ∫ z, W j z ^ 4 ∂μ) := by
    have hp := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d × Fin d))
      (fun _ ↦ (1 : ℝ)) J
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_mul] at hp
    rw [← sq] at hp
    refine hp.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg (d : ℝ)))
    have hJ_sq (p : Fin d × Fin d) :
        J p ^ 2 ≤ (∫ z, U p.1 z ^ 4 ∂μ) * ∫ z, W p.2 z ^ 4 ∂μ := by
      let fu : UnitAddTorus (Fin d) → ℝ := fun z ↦ U p.1 z ^ 2
      let fw : UnitAddTorus (Fin d) → ℝ := fun z ↦ W p.2 z ^ 2
      have hf4 := PeriodicSobolev.memLp_four_of_le_three hd (u.comp p.1)
      have hg4 := PeriodicSobolev.memLp_four_of_le_three hd (w.comp p.2)
      have hfu : MemLp fu 2 μ := (hf4.mul (r := 2) hf4).ae_eq (Eventually.of_forall fun z ↦ by
        simp [fu, U, sq])
      have hfw : MemLp fw 2 μ := (hg4.mul (r := 2) hg4).ae_eq (Eventually.of_forall fun z ↦ by
        simp [fw, W, sq])
      have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq hfu hfw
      have h2 : (∫ z, fu z ^ 2 ∂μ) = ∫ z, U p.1 z ^ 4 ∂μ :=
        integral_congr_ae (Eventually.of_forall fun z ↦ by dsimp [fu]; ring)
      have h3 : (∫ z, fw z ^ 2 ∂μ) = ∫ z, W p.2 z ^ 4 ∂μ :=
        integral_congr_ae (Eventually.of_forall fun z ↦ by dsimp [fw]; ring)
      rw [← h2, ← h3]; exact hcs
    calc ∑ p : Fin d × Fin d, J p ^ 2
        ≤ ∑ p : Fin d × Fin d, (∫ z, U p.1 z ^ 4 ∂μ) * ∫ z, W p.2 z ^ 4 ∂μ :=
          Finset.sum_le_sum fun p _ ↦ hJ_sq p
      _ = _ := by rw [Fintype.sum_prod_type, Finset.sum_mul]
                  exact Finset.sum_congr rfl fun i _ ↦ by rw [Finset.mul_sum]
  calc |stokesConvective u v w| ^ 4 = (|stokesConvective u v w| ^ 2) ^ 2 := by ring
    _ ≤ ((∑ p : Fin d × Fin d, J p) * ‖v‖ ^ 2) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) hcs1 2
    _ = (∑ p : Fin d × Fin d, J p) ^ 2 * ‖v‖ ^ 4 := by ring
    _ ≤ (d : ℝ) ^ 2 * ((∑ i : Fin d, ∫ z, U i z ^ 4 ∂μ) *
          ∑ j : Fin d, ∫ z, W j z ^ 4 ∂μ) * ‖v‖ ^ 4 :=
        mul_le_mul_of_nonneg_right hJ_sum_sq (pow_nonneg (norm_nonneg v) 4)
    _ = _ := by ring

/-- **2D Ladyzhenskaya Bound for the Stokes Convective Form**:
$|b(u, v, w)| \le C_2 \|u\|_H^{1/2} \|u\|_V^{1/2} \|v\|_V \|w\|_H^{1/2} \|w\|_V^{1/2}$. -/
theorem exists_stokesConvective_bound_two (L : ℝ) [Fact (0 < L)] :
    ∃ C > 0, ∀ u v w : PeriodicSolenoidalH1 2 L,
      |stokesConvective u v w| ≤
        C * Real.sqrt (‖u.toL2‖ * ‖u‖) * ‖v‖ * Real.sqrt (‖w.toL2‖ * ‖w‖) := by
  let K2 : ℝ := (2 * Real.pi)⁻¹ ^ 2 + 8; have hK2 : 0 < K2 := by positivity
  refine ⟨Real.sqrt (2 * K2), Real.sqrt_pos.2 (by positivity), fun u v w ↦ ?_⟩
  have hsum4 (a : PeriodicSolenoidalH1 2 L) :
      ∑ i : Fin 2, ∫ z, ((a.comp i).val : UnitAddTorus (Fin 2) → ℝ) z ^ 4
          ∂(periodicBoxMeasure 2 L) ≤ K2 * ‖a.toL2‖ ^ 2 * ‖a‖ ^ 2 := by
    have hi (i : Fin 2) : ∫ z, ((a.comp i).val : UnitAddTorus (Fin 2) → ℝ) z ^ 4
        ∂(periodicBoxMeasure 2 L) ≤ K2 * ‖a.toL2‖ ^ 2 * periodicGradEnergy 2 L (a.comp i) := by
      have hz := ((isPeriodicDivFree_iff _ _).1 a.mem).1 i
      rw [periodicVecSobolevToL2_apply, ← PeriodicSolenoidalH1.comp_def] at hz
      have hci : ‖PeriodicSobolev.toL2 (a.comp i)‖ ^ 2 ≤ ‖a.toL2‖ ^ 2 := by
        rw [PeriodicSolenoidalL2.norm_sq_eq]; simp_rw [← PeriodicSolenoidalH1.toL2_comp]
        exact Finset.single_le_sum (fun r _ ↦ sq_nonneg ‖a.toL2.comp r‖) (Finset.mem_univ i)
      exact (PeriodicSobolev.integral_pow_four_le_of_zeroMean_two hz).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hci hK2.le)
          (periodicGradEnergy_nonneg _))
    exact (Finset.sum_le_sum fun i _ ↦ hi i).trans_eq (by
      simp_rw [PeriodicSolenoidalH1.comp_def, ← Finset.mul_sum, ← periodicVecGradEnergy_def,
        ← PeriodicSolenoidalH1.norm_sq_eq_periodicVecGradEnergy])
  let B := Real.sqrt (2 * K2) * Real.sqrt (‖u.toL2‖ * ‖u‖) * ‖v‖ * Real.sqrt (‖w.toL2‖ * ‖w‖)
  have h4 : |stokesConvective u v w| ^ 4 ≤ B ^ 4 := by
    calc |stokesConvective u v w| ^ 4
        ≤ (2 : ℝ) ^ 2 * (∑ i : Fin 2, ∫ z, ((u.comp i).val : _) z ^ 4
            ∂(periodicBoxMeasure 2 L)) * (∑ j : Fin 2, ∫ z, ((w.comp j).val : _) z ^ 4
            ∂(periodicBoxMeasure 2 L)) * ‖v‖ ^ 4 := stokesConvective_pow_four_le (by omega) u v w
      _ ≤ (2 : ℝ) ^ 2 * (K2 * ‖u.toL2‖ ^ 2 * ‖u‖ ^ 2) * (K2 * ‖w.toL2‖ ^ 2 * ‖w‖ ^ 2) *
            ‖v‖ ^ 4 := by gcongr; exacts [hsum4 u, hsum4 w]
      _ = B ^ 4 := by
          rw [show B ^ 4 = ((Real.sqrt (2 * K2)) ^ 2 * (Real.sqrt (‖u.toL2‖ * ‖u‖)) ^ 2 *
              (Real.sqrt (‖w.toL2‖ * ‖w‖)) ^ 2 * ‖v‖ ^ 2) ^ 2 by dsimp [B]; ring,
            Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
            Real.sq_sqrt (by positivity)]; ring
  have h2 : |stokesConvective u v w| ^ 2 ≤ B ^ 2 := by nlinarith
  nlinarith [abs_nonneg (stokesConvective u v w), show 0 ≤ B by positivity]

/-- **2D Ladyzhenskaya Self-Bound**: $|b(u, v, u)| \le C_2 \|u\|_H \|u\|_V \|v\|_V$. -/
theorem exists_stokesConvective_self_bound_two (L : ℝ) [Fact (0 < L)] :
    ∃ C > 0, ∀ u v : PeriodicSolenoidalH1 2 L,
      |stokesConvective u v u| ≤ C * ‖u.toL2‖ * ‖u‖ * ‖v‖ := by
  obtain ⟨C, hC, hb⟩ := exists_stokesConvective_bound_two L
  refine ⟨C, hC, fun u v ↦ (hb u v u).trans_eq ?_⟩
  rw [mul_assoc (C * Real.sqrt (‖u.toL2‖ * ‖u‖)) ‖v‖,
    mul_comm ‖v‖ (Real.sqrt (‖u.toL2‖ * ‖u‖)), ← mul_assoc, mul_assoc C,
    Real.mul_self_sqrt (mul_nonneg (norm_nonneg _) (norm_nonneg _))]; ring

/-- **3D (and `d ≤ 3`) Ladyzhenskaya Bound for the Stokes Convective Form**:
$|b(u, v, w)|^4 \le C \|u\|_H \|u\|_V^3 \|v\|_V^4 \|w\|_H \|w\|_V^3$. -/
theorem exists_stokesConvective_bound_of_le_three {d : ℕ} (hd : d ≤ 3) (L : ℝ) [Fact (0 < L)] :
    ∃ C > 0, ∀ u v w : PeriodicSolenoidalH1 d L,
      |stokesConvective u v w| ^ 4 ≤
        C * ‖u.toL2‖ * ‖u‖ ^ 3 * ‖v‖ ^ 4 * ‖w.toL2‖ * ‖w‖ ^ 3 := by
  obtain ⟨C1, hC1, h4⟩ := PeriodicSobolev.exists_integral_pow_four_le_periodicSobolev_one hd L
  let K : ℝ := Real.sqrt (1 + (L / (2 * Real.pi)) ^ 2)
  have hK : 0 < K := Real.sqrt_pos.2 (by positivity)
  let C' : ℝ := C1 * K ^ 3
  refine ⟨((d : ℝ) ^ 4 + 1) * C' ^ 2, by positivity, fun u v w ↦ ?_⟩
  have hsum4 (a : PeriodicSolenoidalH1 d L) :
      ∑ i : Fin d, ∫ z, ((a.comp i).val : UnitAddTorus (Fin d) → ℝ) z ^ 4
          ∂(periodicBoxMeasure d L) ≤ (d : ℝ) * C' * ‖a.toL2‖ * ‖a‖ ^ 3 := by
    have hi (i : Fin d) : ∫ z, ((a.comp i).val : UnitAddTorus (Fin d) → ℝ) z ^ 4
        ∂(periodicBoxMeasure d L) ≤ C' * ‖a.toL2‖ * ‖a‖ ^ 3 := by
      have hL2 : ‖PeriodicSobolev.toL2 (a.comp i)‖ ≤ ‖a.toL2‖ := by
        have hsq : ‖PeriodicSobolev.toL2 (a.comp i)‖ ^ 2 ≤ ‖a.toL2‖ ^ 2 := by
          rw [PeriodicSolenoidalL2.norm_sq_eq]; simp_rw [← PeriodicSolenoidalH1.toL2_comp]
          exact Finset.single_le_sum (fun r _ ↦ sq_nonneg ‖a.toL2.comp r‖) (Finset.mem_univ i)
        nlinarith [norm_nonneg (PeriodicSobolev.toL2 (a.comp i)), norm_nonneg a.toL2]
      have hH1 : ‖a.comp i‖ ≤ K * ‖a‖ := by
        have hsq : ‖a.comp i‖ ^ 2 ≤ (K * ‖a‖) ^ 2 := by
          rw [norm_sq_one_eq_L2_add_periodicGradEnergy, mul_pow, Real.sq_sqrt (by positivity)]
          have hg : periodicGradEnergy d L (a.comp i) ≤ ‖a‖ ^ 2 := by
            rw [PeriodicSolenoidalH1.norm_sq_eq_periodicVecGradEnergy, periodicVecGradEnergy_def]
            simpa only [PeriodicSolenoidalH1.comp_def] using Finset.single_le_sum
              (fun r _ ↦ periodicGradEnergy_nonneg (a.val.ofLp r)) (Finset.mem_univ i)
          linarith [(pow_le_pow_left₀ (norm_nonneg _) hL2 2).trans
            (PeriodicSolenoidalH1.norm_toL2_sq_le a)]
        nlinarith [norm_nonneg (a.comp i), mul_nonneg hK.le (norm_nonneg a)]
      calc ∫ z, ((a.comp i).val : _) z ^ 4 ∂(periodicBoxMeasure d L)
          ≤ C1 * ‖PeriodicSobolev.toL2 (a.comp i)‖ * ‖a.comp i‖ ^ 3 := h4 (a.comp i)
        _ ≤ C1 * ‖a.toL2‖ * (K * ‖a‖) ^ 3 := by gcongr
        _ = C' * ‖a.toL2‖ * ‖a‖ ^ 3 := by simp only [C']; ring
    exact (Finset.sum_le_sum fun i _ ↦ hi i).trans_eq (by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring)
  calc |stokesConvective u v w| ^ 4
      ≤ (d : ℝ) ^ 2 * (∑ i : Fin d, ∫ z, ((u.comp i).val : _) z ^ 4
          ∂(periodicBoxMeasure d L)) * (∑ j : Fin d, ∫ z, ((w.comp j).val : _) z ^ 4
          ∂(periodicBoxMeasure d L)) * ‖v‖ ^ 4 := stokesConvective_pow_four_le hd u v w
    _ ≤ (d : ℝ) ^ 2 * ((d : ℝ) * C' * ‖u.toL2‖ * ‖u‖ ^ 3) *
        ((d : ℝ) * C' * ‖w.toL2‖ * ‖w‖ ^ 3) * ‖v‖ ^ 4 := by gcongr; exacts [hsum4 u, hsum4 w]
    _ ≤ ((d : ℝ) ^ 4 + 1) * C' ^ 2 * ‖u.toL2‖ * ‖u‖ ^ 3 * ‖v‖ ^ 4 * ‖w.toL2‖ * ‖w‖ ^ 3 := by
        nlinarith [show (0 : ℝ) ≤ C' ^ 2 * (‖u.toL2‖ * ‖u‖ ^ 3 * ‖v‖ ^ 4 * ‖w.toL2‖ * ‖w‖ ^ 3)
          by positivity]

/-- **`d ≤ 3` Ladyzhenskaya Self-Bound**:
$|b(u, v, u)|^2 \le C \|u\|_H \|u\|_V^3 \|v\|_V^2$. -/
theorem exists_stokesConvective_self_bound_of_le_three {d : ℕ} (hd : d ≤ 3) (L : ℝ)
    [Fact (0 < L)] :
    ∃ C > 0, ∀ u v : PeriodicSolenoidalH1 d L,
      |stokesConvective u v u| ^ 2 ≤ C * ‖u.toL2‖ * ‖u‖ ^ 3 * ‖v‖ ^ 2 := by
  obtain ⟨C, hC, hb⟩ := exists_stokesConvective_bound_of_le_three hd L
  refine ⟨Real.sqrt C, Real.sqrt_pos.2 hC, fun u v ↦ ?_⟩
  have hsq : (|stokesConvective u v u| ^ 2) ^ 2 ≤
      (Real.sqrt C * ‖u.toL2‖ * ‖u‖ ^ 3 * ‖v‖ ^ 2) ^ 2 := by
    calc (|stokesConvective u v u| ^ 2) ^ 2 = |stokesConvective u v u| ^ 4 := by ring
      _ ≤ C * ‖u.toL2‖ * ‖u‖ ^ 3 * ‖v‖ ^ 4 * ‖u.toL2‖ * ‖u‖ ^ 3 := hb u v u
      _ = (Real.sqrt C * ‖u.toL2‖ * ‖u‖ ^ 3 * ‖v‖ ^ 2) ^ 2 := by
          rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hC.le]; ring
  nlinarith [sq_nonneg |stokesConvective u v u|,
    show 0 ≤ Real.sqrt C * ‖u.toL2‖ * ‖u‖ ^ 3 * ‖v‖ ^ 2 by positivity]

/-- **3D Ladyzhenskaya Bound for the Stokes Convective Form**:
$|b(u, v, w)|^4 \le C_3 \|u\|_H \|u\|_V^3 \|v\|_V^4 \|w\|_H \|w\|_V^3$. -/
theorem exists_stokesConvective_bound_three (L : ℝ) [Fact (0 < L)] :
    ∃ C > 0, ∀ u v w : PeriodicSolenoidalH1 3 L,
      |stokesConvective u v w| ^ 4 ≤
        C * ‖u.toL2‖ * ‖u‖ ^ 3 * ‖v‖ ^ 4 * ‖w.toL2‖ * ‖w‖ ^ 3 :=
  exists_stokesConvective_bound_of_le_three (d := 3) le_rfl L

/-- **3D Ladyzhenskaya Self-Bound**: $|b(u, v, u)|^2 \le C_3 \|u\|_H \|u\|_V^3 \|v\|_V^2$. -/
theorem exists_stokesConvective_self_bound_three (L : ℝ) [Fact (0 < L)] :
    ∃ C > 0, ∀ u v : PeriodicSolenoidalH1 3 L,
      |stokesConvective u v u| ^ 2 ≤ C * ‖u.toL2‖ * ‖u‖ ^ 3 * ‖v‖ ^ 2 :=
  exists_stokesConvective_self_bound_of_le_three (d := 3) le_rfl L

/-- Continuity bound $|b(u, v, w)| \le C \|u\|_V \|v\|_V \|w\|_V$ for `d ≤ 3`. -/
theorem exists_stokesConvective_norm_bound {d : ℕ} (hd : d ≤ 3) (L : ℝ) [hL : Fact (0 < L)] :
    ∃ C > 0, ∀ u v w : PeriodicSolenoidalH1 d L,
      |stokesConvective u v w| ≤ C * ‖u‖ * ‖v‖ * ‖w‖ := by
  obtain ⟨C4, hC4, hb⟩ := exists_stokesConvective_bound_of_le_three hd L
  let K : ℝ := L / (2 * Real.pi); have hK : 0 < K := div_pos hL.out (by positivity)
  let C : ℝ := Real.sqrt (Real.sqrt (C4 * K ^ 2))
  refine ⟨C, Real.sqrt_pos.2 (Real.sqrt_pos.2 (by positivity)), fun u v w ↦ ?_⟩
  have hu := PeriodicSolenoidalH1.norm_toL2_le u; have hw := PeriodicSolenoidalH1.norm_toL2_le w
  have hC4_eq : C ^ 4 = C4 * K ^ 2 := by
    rw [show C ^ 4 = (C ^ 2) ^ 2 by ring, Real.sq_sqrt (Real.sqrt_nonneg _),
      Real.sq_sqrt (by positivity)]
  have h4 : |stokesConvective u v w| ^ 4 ≤ (C * ‖u‖ * ‖v‖ * ‖w‖) ^ 4 := calc
    |stokesConvective u v w| ^ 4
      ≤ C4 * ‖u.toL2‖ * ‖u‖ ^ 3 * ‖v‖ ^ 4 * ‖w.toL2‖ * ‖w‖ ^ 3 := hb u v w
    _ ≤ C4 * (K * ‖u‖) * ‖u‖ ^ 3 * ‖v‖ ^ 4 * (K * ‖w‖) * ‖w‖ ^ 3 := by gcongr
    _ = (C * ‖u‖ * ‖v‖ * ‖w‖) ^ 4 := by
        rw [show (C * ‖u‖ * ‖v‖ * ‖w‖) ^ 4 = C ^ 4 * ‖u‖ ^ 4 * ‖v‖ ^ 4 * ‖w‖ ^ 4 by ring,
          hC4_eq]; ring
  have h2 : |stokesConvective u v w| ^ 2 ≤ (C * ‖u‖ * ‖v‖ * ‖w‖) ^ 2 := by nlinarith
  nlinarith [abs_nonneg (stokesConvective u v w), show 0 ≤ C * ‖u‖ * ‖v‖ * ‖w‖ by positivity]

private noncomputable def galerkinSmoothRep (d : ℕ) (hd : 2 ≤ d) (L : ℝ) [Fact (0 < L)] (m : ℕ)
    (u : PeriodicSolenoidalH1 d L) (z : UnitAddTorus (Fin d)) (i : Fin d) : ℝ :=
  ∑ n ∈ Finset.range m, ⟪stokesEigenbasis d hd L n, u.toL2⟫_ℝ *
    stokesEigenbasisSmoothRep d hd L n z i

private theorem contDiff_galerkinSmoothRep (d : ℕ) (hd : 2 ≤ d) (L : ℝ) [hL : Fact (0 < L)]
    (m : ℕ) (u : PeriodicSolenoidalH1 d L) (i : Fin d) :
    ContDiff ℝ 1 (TauCeti.UnitAddTorus.torusLift fun z ↦ galerkinSmoothRep d hd L m u z i) :=
  (show TauCeti.UnitAddTorus.torusLift (fun z ↦ galerkinSmoothRep d hd L m u z i) = fun y ↦
      ∑ n ∈ Finset.range m, ⟪stokesEigenbasis d hd L n, u.toL2⟫_ℝ *
        TauCeti.UnitAddTorus.torusLift (fun z ↦ stokesEigenbasisSmoothRep d hd L n z i) y from
      funext fun y ↦ by simp only [TauCeti.UnitAddTorus.torusLift_apply, galerkinSmoothRep]) ▸
    ContDiff.sum fun n _ ↦ contDiff_const.mul
      ((isSmoothPeriodicTorus_stokesEigenbasisSmoothRep d hd hL.out.ne' n i
        ).contDiff_one_torusLift hL.out.ne')

private theorem smoothPeriodicDiv_galerkinSmoothRep (d : ℕ) (hd : 2 ≤ d) (L : ℝ)
    [hL : Fact (0 < L)] (m : ℕ) (u : PeriodicSolenoidalH1 d L) (z : UnitAddTorus (Fin d)) :
    smoothPeriodicDiv d L (galerkinSmoothRep d hd L m u) z = 0 := by
  have hterm (r i : Fin d) :
      scaledTorusPartDeriv d L (fun z' ↦ galerkinSmoothRep d hd L m u z' i) r z =
        ∑ n ∈ Finset.range m, ⟪stokesEigenbasis d hd L n, u.toL2⟫_ℝ *
          scaledTorusPartDeriv d L (fun z' ↦ stokesEigenbasisSmoothRep d hd L n z' i) r z := by
    have hsum : HasDerivAt (fun s : ℝ ↦ ∑ n ∈ Finset.range m,
          ⟪stokesEigenbasis d hd L n, u.toL2⟫_ℝ *
            stokesEigenbasisSmoothRep d hd L n (z + Pi.single r (s : UnitAddCircle)) i)
        (∑ n ∈ Finset.range m, ⟪stokesEigenbasis d hd L n, u.toL2⟫_ℝ *
          TauCeti.UnitAddTorus.torusPartDeriv
            (fun w ↦ stokesEigenbasisSmoothRep d hd L n w i) r z) 0 :=
      HasDerivAt.fun_sum fun n _ ↦ by
        simpa using (TauCeti.UnitAddTorus.hasDerivAt_torus_single
          ((isSmoothPeriodicTorus_stokesEigenbasisSmoothRep d hd hL.out.ne' n i
            ).contDiff_one_torusLift hL.out.ne') r z 0).const_mul _
    rw [scaledTorusPartDeriv_apply, TauCeti.UnitAddTorus.torusPartDeriv_apply,
      show (fun s : ℝ ↦ galerkinSmoothRep d hd L m u (z + Pi.single r (s : UnitAddCircle)) i) =
        fun s : ℝ ↦ ∑ n ∈ Finset.range m, ⟪stokesEigenbasis d hd L n, u.toL2⟫_ℝ *
          stokesEigenbasisSmoothRep d hd L n (z + Pi.single r (s : UnitAddCircle)) i from rfl,
      hsum.deriv, Finset.mul_sum]
    exact Finset.sum_congr rfl fun n _ ↦ by rw [scaledTorusPartDeriv_apply]; ring
  rw [smoothPeriodicDiv_apply]; simp_rw [hterm, Finset.sum_comm (s := Finset.univ)]
  exact Finset.sum_eq_zero fun n _ ↦ by
    rw [← Finset.mul_sum, ← smoothPeriodicDiv_apply,
      smoothPeriodicDiv_stokesEigenbasisSmoothRep d hd L n z, mul_zero]

private theorem galerkinProjH1_comp_ae_eq_smoothRep (d : ℕ) (hd : 2 ≤ d) (L : ℝ) [Fact (0 < L)]
    (m : ℕ) (u : PeriodicSolenoidalH1 d L) (i : Fin d) :
    (((galerkinProjH1 d hd L m u).comp i).val : UnitAddTorus (Fin d) → ℝ)
      =ᵐ[periodicBoxMeasure d L] fun z ↦ galerkinSmoothRep d hd L m u z i := by
  induction m with
  | zero =>
    rw [galerkinProjH1_apply_eq, Finset.range_zero, Finset.sum_empty,
      PeriodicSolenoidalH1.comp_zero, PeriodicSobolev.val_zero]
    exact (Lp.coeFn_zero ℝ 2 (periodicBoxMeasure d L)).trans
      (Eventually.of_forall fun _ ↦ by simp [galerkinSmoothRep])
  | succ m hm =>
    have hgal : galerkinProjH1 d hd L (m + 1) u = galerkinProjH1 d hd L m u +
        ⟪stokesEigenbasis d hd L m, u.toL2⟫_ℝ • stokesEigenbasisH1 d hd L m := by
      rw [galerkinProjH1_apply_eq, galerkinProjH1_apply_eq, Finset.sum_range_succ]
    have hEq : ((stokesEigenbasisH1 d hd L m).comp i).val =
        (stokesEigenbasis d hd L m).comp i := by
      rw [← PeriodicSobolev.toL2_apply, ← PeriodicSolenoidalH1.toL2_comp, stokesEigenbasisH1_toL2]
    have hmode : (((⟪stokesEigenbasis d hd L m, u.toL2⟫_ℝ • stokesEigenbasisH1 d hd L m).comp i
        ).val : UnitAddTorus (Fin d) → ℝ) =ᵐ[periodicBoxMeasure d L] fun z ↦
        ⟪stokesEigenbasis d hd L m, u.toL2⟫_ℝ * stokesEigenbasisSmoothRep d hd L m z i := by
      rw [PeriodicSolenoidalH1.comp_smul, PeriodicSobolev.val_smul]
      filter_upwards [Lp.coeFn_smul ⟪stokesEigenbasis d hd L m, u.toL2⟫_ℝ
          ((stokesEigenbasisH1 d hd L m).comp i).val,
        hEq ▸ stokesEigenbasis_comp_ae_eq_smoothRep d hd L m i] with z hz1 hz2
      rw [hz1, Pi.smul_apply, smul_eq_mul, hz2]
    rw [hgal, PeriodicSolenoidalH1.comp_add, PeriodicSobolev.val_add]
    filter_upwards [Lp.coeFn_add ((galerkinProjH1 d hd L m u).comp i).val
        ((⟪stokesEigenbasis d hd L m, u.toL2⟫_ℝ • stokesEigenbasisH1 d hd L m).comp i).val,
      hm, hmode] with z hz hz1 hz2
    simp only [galerkinSmoothRep, Finset.sum_range_succ] at hz1 ⊢; rw [hz, Pi.add_apply, hz1, hz2]

private theorem stokesConvective_galerkinProjH1_skew (d : ℕ) (hd : 2 ≤ d) (L : ℝ)
    [hL : Fact (0 < L)] (m : ℕ) (u v w : PeriodicSolenoidalH1 d L) :
    stokesConvective (galerkinProjH1 d hd L m u) (galerkinProjH1 d hd L m v)
        (galerkinProjH1 d hd L m w) +
      stokesConvective (galerkinProjH1 d hd L m u) (galerkinProjH1 d hd L m w)
        (galerkinProjH1 d hd L m v) = 0 := by
  let U := galerkinSmoothRep d hd L m u; let V := galerkinSmoothRep d hd L m v
  let W := galerkinSmoothRep d hd L m w
  have hUc := contDiff_galerkinSmoothRep d hd L m u
  have hVc := contDiff_galerkinSmoothRep d hd L m v
  have hWc := contDiff_galerkinSmoothRep d hd L m w
  have hInt (A B C : UnitAddTorus (Fin d) → Fin d → ℝ)
      (hAc : ∀ i, ContDiff ℝ 1 (TauCeti.UnitAddTorus.torusLift fun z ↦ A z i))
      (hBc : ∀ i, ContDiff ℝ 1 (TauCeti.UnitAddTorus.torusLift fun z ↦ B z i))
      (hCc : ∀ i, ContDiff ℝ 1 (TauCeti.UnitAddTorus.torusLift fun z ↦ C z i)) (i j : Fin d) :
      Integrable (fun z ↦ A z i * scaledTorusPartDeriv d L (fun z' ↦ B z' j) i z * C z j)
        (periodicBoxMeasure d L) :=
    (((TauCeti.UnitAddTorus.continuous_of_contDiff_torusLift (hAc i)).mul
        (continuous_scaledTorusPartDeriv L (hBc j) i)).mul
      (TauCeti.UnitAddTorus.continuous_of_contDiff_torusLift (hCc j))
      ).integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [stokesConvective_eq_of_smoothRep (galerkinProjH1_comp_ae_eq_smoothRep d hd L m u) hVc
      (galerkinProjH1_comp_ae_eq_smoothRep d hd L m v)
      (galerkinProjH1_comp_ae_eq_smoothRep d hd L m w),
    stokesConvective_eq_of_smoothRep (galerkinProjH1_comp_ae_eq_smoothRep d hd L m u) hWc
      (galerkinProjH1_comp_ae_eq_smoothRep d hd L m w)
      (galerkinProjH1_comp_ae_eq_smoothRep d hd L m v), ← Finset.sum_add_distrib]
  have hStep : (∑ i : Fin d, ((∑ j : Fin d, ∫ z, U z i *
      scaledTorusPartDeriv d L (fun z' ↦ V z' j) i z * W z j ∂(periodicBoxMeasure d L)) +
      ∑ j : Fin d, ∫ z, U z i * scaledTorusPartDeriv d L (fun z' ↦ W z' j) i z * V z j
        ∂(periodicBoxMeasure d L))) =
      ∑ i : Fin d, ∑ j : Fin d, -∫ z, scaledTorusPartDeriv d L (fun z' ↦ U z' i) i z *
        (V z j * W z j) ∂(periodicBoxMeasure d L) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← integral_add (hInt U V W hUc hVc hWc i j) (hInt U W V hUc hWc hVc i j)]
    have hVW : ContDiff ℝ 1 (TauCeti.UnitAddTorus.torusLift fun z' ↦ V z' j * W z' j) :=
      (show TauCeti.UnitAddTorus.torusLift (fun z' ↦ V z' j * W z' j) = fun y ↦
          TauCeti.UnitAddTorus.torusLift (fun z' ↦ V z' j) y *
            TauCeti.UnitAddTorus.torusLift (fun z' ↦ W z' j) y from funext fun y ↦ by
        simp only [TauCeti.UnitAddTorus.torusLift_apply]) ▸ (hVc j).mul (hWc j)
    rw [show (fun z ↦ U z i * scaledTorusPartDeriv d L (fun z' ↦ V z' j) i z * W z j +
        U z i * scaledTorusPartDeriv d L (fun z' ↦ W z' j) i z * V z j) =
        fun z ↦ U z i * scaledTorusPartDeriv d L (fun z' ↦ V z' j * W z' j) i z from
        funext fun z ↦ by rw [scaledTorusPartDeriv_mul L (hVc j) (hWc j) i z]; ring,
      integral_mul_scaledTorusPartDeriv hL.out.le (hUc i) hVW i]
  rw [hStep, Finset.sum_comm]; refine Finset.sum_eq_zero fun j _ ↦ ?_
  have hint (i : Fin d) : Integrable (fun z ↦ scaledTorusPartDeriv d L (fun z' ↦ U z' i) i z *
      (V z j * W z j)) (periodicBoxMeasure d L) :=
    ((continuous_scaledTorusPartDeriv L (hUc i) i).mul
      ((TauCeti.UnitAddTorus.continuous_of_contDiff_torusLift (hVc j)).mul
        (TauCeti.UnitAddTorus.continuous_of_contDiff_torusLift (hWc j)))
      ).integrable_of_hasCompactSupport (.of_compactSpace _)
  simp_rw [Finset.sum_neg_distrib]
  rw [neg_eq_zero, ← integral_finsetSum _ fun i _ ↦ hint i, show (fun z ↦ ∑ i : Fin d,
      scaledTorusPartDeriv d L (fun z' ↦ U z' i) i z * (V z j * W z j)) = fun _ ↦ 0 from
    funext fun z ↦ by rw [← Finset.sum_mul, ← smoothPeriodicDiv_apply,
      smoothPeriodicDiv_galerkinSmoothRep d hd L m u z, zero_mul]]
  exact MeasureTheory.integral_zero (UnitAddTorus (Fin d)) ℝ

private theorem tendsto_stokesConvective_galerkinProjH1 {d : ℕ} (hd : d ≤ 3) (h2 : 2 ≤ d)
    (L : ℝ) [Fact (0 < L)] (u v w : PeriodicSolenoidalH1 d L) :
    Tendsto (fun m ↦ stokesConvective (galerkinProjH1 d h2 L m u)
        (galerkinProjH1 d h2 L m v) (galerkinProjH1 d h2 L m w))
      atTop (𝓝 (stokesConvective u v w)) := by
  obtain ⟨C, hC, hbd⟩ := exists_stokesConvective_norm_bound hd L
  let u_ := fun m ↦ galerkinProjH1 d h2 L m u; let v_ := fun m ↦ galerkinProjH1 d h2 L m v
  let w_ := fun m ↦ galerkinProjH1 d h2 L m w
  have hdiff (m : ℕ) : |stokesConvective (u_ m) (v_ m) (w_ m) - stokesConvective u v w| ≤
      C * ‖u_ m - u‖ * ‖v‖ * ‖w‖ + C * ‖u‖ * ‖v_ m - v‖ * ‖w‖ +
        C * ‖u‖ * ‖v‖ * ‖w_ m - w‖ := by
    have hv := norm_galerkinProjH1_le d h2 L m v; have hw := norm_galerkinProjH1_le d h2 L m w
    rw [show stokesConvective (u_ m) (v_ m) (w_ m) - stokesConvective u v w =
        stokesConvective (u_ m - u) (v_ m) (w_ m) + stokesConvective u (v_ m - v) (w_ m) +
          stokesConvective u v (w_ m - w) by
      rw [stokesConvective_sub_left hd, stokesConvective_sub_mid hd,
        stokesConvective_sub_right hd]; ring]
    exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
      ((hbd _ _ _).trans (by gcongr)) ((hbd _ _ _).trans (by gcongr)))) (hbd _ _ _))
  have h0u := tendsto_iff_norm_sub_tendsto_zero.1 (tendsto_galerkinProjH1 d h2 L u)
  have h0v := tendsto_iff_norm_sub_tendsto_zero.1 (tendsto_galerkinProjH1 d h2 L v)
  have h0w := tendsto_iff_norm_sub_tendsto_zero.1 (tendsto_galerkinProjH1 d h2 L w)
  exact tendsto_iff_norm_sub_tendsto_zero.2 <| squeeze_zero (fun _ ↦ norm_nonneg _) hdiff <| by
    simpa using ((((h0u.const_mul C).mul_const ‖v‖).mul_const ‖w‖).add
      (((h0v.const_mul (C * ‖u‖)).congr (fun m ↦ by ring)).mul_const ‖w‖)).add
      ((h0w.const_mul (C * ‖u‖ * ‖v‖)).congr (fun m ↦ by ring))

/-- **Skew-Symmetry of the Stokes Convective Form**:
$b(u, v, w) + b(u, w, v) = 0$ for all `u, v, w : PeriodicSolenoidalH1 d L` (`d ≤ 3`). -/
theorem stokesConvective_skew {d : ℕ} (hd : d ≤ 3) {L : ℝ} [Fact (0 < L)]
    (u v w : PeriodicSolenoidalH1 d L) :
    stokesConvective u v w + stokesConvective u w v = 0 := by
  by_cases h2 : 2 ≤ d
  · exact tendsto_nhds_unique
      ((tendsto_stokesConvective_galerkinProjH1 hd h2 L u v w).add
        (tendsto_stokesConvective_galerkinProjH1 hd h2 L u w v))
      (by simp [stokesConvective_galerkinProjH1_skew d h2 L])
  · have _ := subsingleton_periodicSolenoidalL2_of_lt_two (not_le.1 h2) L
    have _ := (PeriodicSolenoidalH1.toL2_injective (d := d) (L := L)).subsingleton
    rw [Subsingleton.elim u 0, stokesConvective_zero_left, stokesConvective_zero_left, add_zero]

/-- **Self-Orthogonality of the Stokes Convective Form**:
$b(u, v, v) = 0$ for all `u, v : PeriodicSolenoidalH1 d L` (`d ≤ 3`). -/
theorem stokesConvective_self {d : ℕ} (hd : d ≤ 3) {L : ℝ} [Fact (0 < L)]
    (u v : PeriodicSolenoidalH1 d L) : stokesConvective u v v = 0 := by
  linarith [stokesConvective_skew hd u v v]

end SpectralDerivAndConvective

end UnitAddTorus
