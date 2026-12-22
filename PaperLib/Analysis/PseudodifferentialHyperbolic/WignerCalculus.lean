module

public import PaperLib.Analysis.PseudodifferentialHyperbolic.WignerQuantization
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.Calculus.CoordinateDeriv

import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TauCeti.Analysis.Calculus.ContDiff.Bounds
import TauCeti.Analysis.Fourier.Decay

/-!
# Phase-Space and τ-Derivatives of the Wigner Distribution

This module develops the differential calculus of `wignerTau` and `quadTau`:

* Uniform-in-`τ` rapid decay `exists_one_add_norm_pow_mul_norm_wignerTau_le_uniform` on compact
  `τ`-intervals `[-R, R]`.
* Exact spatial, frequency, and `τ`-derivatives of `wignerTau τ u v`.
* Exact `τ`-derivative `hasDerivAt_quadTau` via two phase-space integrations by parts, and the
  second-order `τ`-Taylor identity `re_quadTau_one_sub_half` relating `τ = 1` and `τ = 1/2`
  Weyl (`τ = 1/2`) quadratic forms.
-/

public section

noncomputable section

open MeasureTheory Real FourierTransform Finset Metric Set Filter
open scoped ContDiff RealInnerProductSpace InnerProductSpace SchwartzMap ENNReal Topology

namespace TauCeti.Symbol

section WignerDeriv

/-- Multiplication of a Schwartz function by the `j`-th coordinate `x ↦ (x j : ℂ)`. -/
def schwartzCoordMul {n : ℕ} (j : Fin n) (u : 𝓢(CoordinateSpace n, ℂ)) :
    𝓢(CoordinateSpace n, ℂ) :=
  SchwartzMap.smulLeftCLM ℂ
    (fun x : CoordinateSpace n ↦ Complex.ofRealCLM (EuclideanSpace.proj j x)) u

@[simp]
theorem schwartzCoordMul_apply {n : ℕ} (j : Fin n) (u : 𝓢(CoordinateSpace n, ℂ))
    (x : CoordinateSpace n) :
    schwartzCoordMul j u x = (x j : ℂ) * u x := by
  have hg : (fun x : CoordinateSpace n ↦
      Complex.ofRealCLM (EuclideanSpace.proj j x)).HasTemperateGrowth :=
    (Complex.ofRealCLM.comp (EuclideanSpace.proj (𝕜 := ℝ) j)).hasTemperateGrowth
  rw [schwartzCoordMul, SchwartzMap.smulLeftCLM_apply_apply hg]
  rfl

/-- Partial derivative of a Schwartz function along the `j`-th coordinate basis vector. -/
def schwartzCoordDeriv {n : ℕ} (j : Fin n) (u : 𝓢(CoordinateSpace n, ℂ)) :
    𝓢(CoordinateSpace n, ℂ) :=
  LineDeriv.lineDerivOp (EuclideanSpace.single j (1 : ℝ)) u

@[simp]
theorem schwartzCoordDeriv_apply {n : ℕ} (j : Fin n) (u : 𝓢(CoordinateSpace n, ℂ))
    (x : CoordinateSpace n) :
    schwartzCoordDeriv j u x = fderiv ℝ u x (EuclideanSpace.single j (1 : ℝ)) := by
  rw [schwartzCoordDeriv, SchwartzMap.lineDerivOp_apply_eq_fderiv]

/-- The mixed spatial-frequency second-order operator `L f = ∑ j, ∂_{x_j} ∂_{ζ_j} f`
appearing in the `τ`-evolution of `quadTau`. -/
def mixedCrossDeriv {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] {n : ℕ}
    (f : CoordinateSpace (n + n) → A) (z : CoordinateSpace (n + n)) : A :=
  ∑ j : Fin n, coordinateDeriv [Fin.castAdd n j, Fin.natAdd n j] f z

@[simp]
theorem mixedCrossDeriv_apply {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] {n : ℕ}
    (f : CoordinateSpace (n + n) → A) (z : CoordinateSpace (n + n)) :
    mixedCrossDeriv f z = ∑ j : Fin n, coordinateDeriv [Fin.castAdd n j, Fin.natAdd n j] f z := by
  rfl

theorem mixedCrossDeriv_ofReal {n : ℕ} {f : CoordinateSpace (n + n) → ℝ}
    (hf : ContDiff ℝ 2 f) (z : CoordinateSpace (n + n)) :
    mixedCrossDeriv (fun w ↦ (f w : ℂ)) z = (mixedCrossDeriv (A := ℝ) f z : ℂ) := by
  simp only [mixedCrossDeriv, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  exact Complex.ofRealCLM.coordinateDeriv_comp_left [Fin.castAdd n j, Fin.natAdd n j]
    (by simpa using hf) z

private theorem eq_sum_single {n : ℕ} (t : CoordinateSpace n) :
    t = ∑ j : Fin n, t j • EuclideanSpace.single j (1 : ℝ) := by
  ext i
  simp [Pi.single_apply]

private theorem norm_sub_add_sub_le {E : Type*} [SeminormedAddCommGroup E] (a b c d : E) :
    ‖a - b + c - d‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ := by
  have h1 := norm_sub_le (a - b + c) d
  have h2 := norm_add_le (a - b) c
  have h3 := norm_sub_le a b
  linarith

private theorem integrable_wignerIntegrand {n : ℕ} (τ : ℝ) (u v : 𝓢(CoordinateSpace n, ℂ))
    (x ζ : CoordinateSpace n) :
    Integrable (fun t : CoordinateSpace n ↦
      (𝐞 (-⟪t, ζ⟫) : ℂ) *
        (u (x + τ • t) * starRingEnd ℂ (v (x - (1 - τ) • t)))) := by
  have hslice :=
    (SchwartzMap.sliceRightCLM ℂ x (wignerKernelSchwartz τ u v)).integrable (μ := volume)
  refine hslice.norm.mono' (by fun_prop : Continuous fun t : CoordinateSpace n ↦
      (𝐞 (-⟪t, ζ⟫) : ℂ) *
        (u (x + τ • t) * starRingEnd ℂ (v (x - (1 - τ) • t)))).aestronglyMeasurable
    (.of_forall fun t ↦ ?_)
  rw [norm_mul, Circle.norm_coe, one_mul, SchwartzMap.sliceRightCLM_apply,
    wignerKernelSchwartz_apply]

private theorem exists_schwartz_iteratedFDeriv_bound {n : ℕ} (u : 𝓢(CoordinateSpace n, ℂ))
    (M k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : CoordinateSpace n,
      (1 + ‖x‖) ^ M * ‖iteratedFDeriv ℝ k u x‖ ≤ C := by
  let S : Finset (ℕ × ℕ) := Finset.Iic (M, k)
  refine ⟨2 ^ M * S.sup (fun m ↦ SchwartzMap.seminorm ℝ m.1 m.2) u,
    by positivity, fun x ↦ ?_⟩
  exact u.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (M, k)) le_rfl le_rfl x

private theorem exists_schwartz_prod_bound_sub {n : ℕ}
    (f g : 𝓢(CoordinateSpace n, ℂ)) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a b : CoordinateSpace n,
      (1 + ‖a - b‖) ^ k * ‖f a‖ * ‖g b‖ ≤ C := by
  obtain ⟨Cf, hCf0, hCf⟩ := exists_schwartz_iteratedFDeriv_bound f k 0
  obtain ⟨Cg, hCg0, hCg⟩ := exists_schwartz_iteratedFDeriv_bound g k 0
  refine ⟨Cf * Cg, mul_nonneg hCf0 hCg0, fun a b ↦ ?_⟩
  have h1 : 1 + ‖a - b‖ ≤ (1 + ‖a‖) * (1 + ‖b‖) := by
    have htri : ‖a - b‖ ≤ ‖a‖ + ‖b‖ := norm_sub_le a b
    nlinarith [norm_nonneg a, norm_nonneg b]
  have hf := hCf a; rw [norm_iteratedFDeriv_zero] at hf
  have hg := hCg b; rw [norm_iteratedFDeriv_zero] at hg
  calc (1 + ‖a - b‖) ^ k * ‖f a‖ * ‖g b‖
      ≤ ((1 + ‖a‖) * (1 + ‖b‖)) ^ k * ‖f a‖ * ‖g b‖ := by gcongr
    _ = ((1 + ‖a‖) ^ k * ‖f a‖) * ((1 + ‖b‖) ^ k * ‖g b‖) := by rw [mul_pow]; ring
    _ ≤ Cf * Cg := mul_le_mul hf hg (by positivity) hCf0

private theorem norm_iteratedFDeriv_comp_affine_le {n : ℕ} {f : CoordinateSpace n → ℂ}
    {k : ℕ} (hf : ContDiff ℝ k f) (x : CoordinateSpace n) (c : ℝ) (t : CoordinateSpace n) :
    ‖iteratedFDeriv ℝ k (fun y ↦ f (x + c • y)) t‖ ≤
      |c| ^ k * ‖iteratedFDeriv ℝ k f (x + c • t)‖ := by
  let L : CoordinateSpace n →L[ℝ] CoordinateSpace n := c • ContinuousLinearMap.id ℝ _
  have hcomp : (fun y ↦ f (x + c • y)) = (fun y ↦ f (x + y)) ∘ L := rfl
  have hshift : ContDiff ℝ k (fun y ↦ f (x + y)) :=
    hf.comp (contDiff_const.add contDiff_id)
  rw [hcomp, L.iteratedFDeriv_comp_right hshift t le_rfl]
  have hL : ‖L‖ ≤ |c| := by
    calc ‖L‖ = |c| * ‖ContinuousLinearMap.id ℝ (CoordinateSpace n)‖ := by
          simp [L, norm_smul]
      _ ≤ |c| * 1 := mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le (abs_nonneg c)
      _ = |c| := mul_one _
  have hadd : iteratedFDeriv ℝ k (fun y ↦ f (x + y)) (L t) =
      iteratedFDeriv ℝ k f (x + c • t) := by
    rw [← iteratedFDerivWithin_univ, iteratedFDerivWithin_comp_add_left]
    simp [L, Set.vadd_set_univ, iteratedFDerivWithin_univ]
  calc ‖(iteratedFDeriv ℝ k (fun y ↦ f (x + y)) (L t)).compContinuousLinearMap fun _ ↦ L‖
      ≤ ‖iteratedFDeriv ℝ k (fun y ↦ f (x + y)) (L t)‖ * ∏ _ : Fin k, ‖L‖ :=
        ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
    _ = ‖iteratedFDeriv ℝ k f (x + c • t)‖ * ‖L‖ ^ k := by
        rw [hadd, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    _ ≤ ‖iteratedFDeriv ℝ k f (x + c • t)‖ * |c| ^ k :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hL k) (norm_nonneg _)
    _ = |c| ^ k * ‖iteratedFDeriv ℝ k f (x + c • t)‖ := mul_comm _ _

/-- Uniform-in-`τ` rapid decay of `wignerTau τ u v` for `τ ∈ [-R, R]`. -/
theorem exists_one_add_norm_pow_mul_norm_wignerTau_le_uniform {n : ℕ}
    (u v : 𝓢(CoordinateSpace n, ℂ)) {R : ℝ} (hR : 0 ≤ R) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ τ ∈ Icc (-R) R, ∀ z : CoordinateSpace (n + n),
      (1 + ‖z‖) ^ N * ‖wignerTau τ u v z‖ ≤ C := by
  let p : ℕ := (volume : Measure (CoordinateSpace n)).integrablePower
  let I : ℝ := ∫ t : CoordinateSpace n, (1 + ‖t‖) ^ (-(p : ℝ))
  have hI_int : Integrable (fun t : CoordinateSpace n ↦ (1 + ‖t‖) ^ (-(p : ℝ))) :=
    Measure.integrable_pow_neg_integrablePower volume
  have hI0 : 0 ≤ I := integral_nonneg fun _ ↦ by positivity
  have hk_bd : ∀ k : ℕ, ∃ Ck : ℝ, 0 ≤ Ck ∧ ∀ τ ∈ Icc (-R) R,
      ∀ z : CoordinateSpace (n + n),
        (1 + ‖phaseFst z‖) ^ N * (2 * π * ‖phaseSnd z‖) ^ k *
          ‖wignerTau τ u v z‖ ≤ Ck := by
    intro k
    have hex : ∀ i ∈ Finset.range (k + 1), ∃ Ci : ℝ, 0 ≤ Ci ∧
        ∀ τ ∈ Icc (-R) R, ∀ x t : CoordinateSpace n,
          (1 + ‖x‖) ^ N * (1 + ‖t‖) ^ p *
            ((k.choose i : ℝ) * ‖iteratedFDeriv ℝ i (fun y ↦ u (x + τ • y)) t‖ *
              ‖iteratedFDeriv ℝ (k - i)
                (fun y ↦ starRingEnd ℂ (v (x - (1 - τ) • y))) t‖) ≤ Ci := by
      intro i _
      obtain ⟨Cu, hCu0, hCu⟩ := exists_schwartz_iteratedFDeriv_bound u (N + p) i
      obtain ⟨Cv, hCv0, hCv⟩ := exists_schwartz_iteratedFDeriv_bound v (N + p) (k - i)
      refine ⟨(k.choose i : ℝ) * (R + 1) ^ N * R ^ i * (R + 1) ^ (k - i) * Cu * Cv,
        by positivity, fun τ hτ x t ↦ ?_⟩
      set a := x + τ • t
      set b := x - (1 - τ) • t
      have hτabs : |τ| ≤ R := abs_le.2 hτ
      have hτ1 : |τ - 1| ≤ R + 1 := by
        rw [abs_le]; constructor <;> linarith [hτ.1, hτ.2]
      have hab : a - b = t := by dsimp only [a, b]; module
      have hx_eq : x = (1 - τ) • a + τ • b := by dsimp only [a, b]; module
      have h1t : 1 + ‖t‖ ≤ (1 + ‖a‖) * (1 + ‖b‖) := by
        have htri : ‖t‖ ≤ ‖a‖ + ‖b‖ := by rw [← hab]; exact norm_sub_le a b
        nlinarith [norm_nonneg a, norm_nonneg b]
      have h1x : 1 + ‖x‖ ≤ (R + 1) * (1 + ‖a‖) * (1 + ‖b‖) := by
        have hx1 : ‖x‖ ≤ |1 - τ| * ‖a‖ + |τ| * ‖b‖ := by
          calc ‖x‖ = ‖(1 - τ) • a + τ • b‖ := by rw [hx_eq]
            _ ≤ ‖(1 - τ) • a‖ + ‖τ • b‖ := norm_add_le _ _
            _ = |1 - τ| * ‖a‖ + |τ| * ‖b‖ := by simp [norm_smul]
        have h1τ : |1 - τ| ≤ R + 1 := by rw [abs_sub_comm]; exact hτ1
        have ha1 := mul_le_mul_of_nonneg_right h1τ (norm_nonneg a)
        have hb1 := mul_le_mul_of_nonneg_right hτabs (norm_nonneg b)
        have h1x_lin : 1 + ‖x‖ ≤ (R + 1) + (R + 1) * ‖a‖ + (R + 1) * ‖b‖ := by
          nlinarith [norm_nonneg a, norm_nonneg b]
        have hprod : 0 ≤ (R + 1) * ‖a‖ * ‖b‖ := by positivity
        linarith
      have hu_d : ‖iteratedFDeriv ℝ i (fun y ↦ u (x + τ • y)) t‖ ≤
          R ^ i * ‖iteratedFDeriv ℝ i u a‖ :=
        (norm_iteratedFDeriv_comp_affine_le (u.smooth i) x τ t).trans
          (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hτabs i) (norm_nonneg _))
      have hv_eq : (fun y ↦ starRingEnd ℂ (v (x - (1 - τ) • y))) =
          (Complex.conjLIE : ℂ → ℂ) ∘ (fun y ↦ v (x + (τ - 1) • y)) := by
        ext y
        simp only [Function.comp_apply, Complex.conjLIE_apply]
        congr 2; module
      have hv_d : ‖iteratedFDeriv ℝ (k - i)
          (fun y ↦ starRingEnd ℂ (v (x - (1 - τ) • y))) t‖ ≤
          (R + 1) ^ (k - i) * ‖iteratedFDeriv ℝ (k - i) v b‖ := by
        rw [hv_eq, Complex.conjLIE.norm_iteratedFDeriv_comp_left]
        have hba : x + (τ - 1) • t = b := by dsimp only [b]; module
        simpa [hba] using
          (norm_iteratedFDeriv_comp_affine_le (v.smooth (k - i)) x (τ - 1) t).trans
            (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hτ1 (k - i))
              (norm_nonneg _))
      have hpow : (1 + ‖x‖) ^ N * (1 + ‖t‖) ^ p ≤
          (R + 1) ^ N * (1 + ‖a‖) ^ (N + p) * (1 + ‖b‖) ^ (N + p) := by
        calc (1 + ‖x‖) ^ N * (1 + ‖t‖) ^ p
            ≤ ((R + 1) * (1 + ‖a‖) * (1 + ‖b‖)) ^ N *
                ((1 + ‖a‖) * (1 + ‖b‖)) ^ p := by gcongr
          _ = (R + 1) ^ N * (1 + ‖a‖) ^ (N + p) * (1 + ‖b‖) ^ (N + p) := by
              simp only [mul_pow, pow_add]; ring
      calc (1 + ‖x‖) ^ N * (1 + ‖t‖) ^ p *
            ((k.choose i : ℝ) * ‖iteratedFDeriv ℝ i (fun y ↦ u (x + τ • y)) t‖ *
              ‖iteratedFDeriv ℝ (k - i)
                (fun y ↦ starRingEnd ℂ (v (x - (1 - τ) • y))) t‖)
          ≤ ((R + 1) ^ N * (1 + ‖a‖) ^ (N + p) * (1 + ‖b‖) ^ (N + p)) *
              ((k.choose i : ℝ) * (R ^ i * ‖iteratedFDeriv ℝ i u a‖) *
                ((R + 1) ^ (k - i) * ‖iteratedFDeriv ℝ (k - i) v b‖)) := by gcongr
        _ = (k.choose i : ℝ) * (R + 1) ^ N * R ^ i * (R + 1) ^ (k - i) *
              ((1 + ‖a‖) ^ (N + p) * ‖iteratedFDeriv ℝ i u a‖) *
              ((1 + ‖b‖) ^ (N + p) * ‖iteratedFDeriv ℝ (k - i) v b‖) := by ring
        _ ≤ (k.choose i : ℝ) * (R + 1) ^ N * R ^ i * (R + 1) ^ (k - i) * Cu * Cv := by
            have hmul : ((1 + ‖a‖) ^ (N + p) * ‖iteratedFDeriv ℝ i u a‖) *
                ((1 + ‖b‖) ^ (N + p) * ‖iteratedFDeriv ℝ (k - i) v b‖) ≤ Cu * Cv :=
              mul_le_mul (hCu a) (hCv b) (by positivity) hCu0
            have hpref : 0 ≤ (k.choose i : ℝ) * (R + 1) ^ N * R ^ i * (R + 1) ^ (k - i) := by
              positivity
            linarith [mul_le_mul_of_nonneg_left hmul hpref]
    choose Ci hCi0 hCi using hex
    let S : ℝ := ∑ i ∈ (Finset.range (k + 1)).attach, Ci i.val i.property
    have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ ↦ hCi0 i.val i.property
    refine ⟨S * I, mul_nonneg hS0 hI0, fun τ hτ z ↦ ?_⟩
    set x := phaseFst z
    set ζ := phaseSnd z
    let slice : 𝓢(CoordinateSpace n, ℂ) :=
      SchwartzMap.sliceRightCLM ℂ x (wignerKernelSchwartz τ u v)
    have hfour := TauCeti.pow_mul_norm_fourier_le_integral_norm_iteratedFDeriv (N := k)
      (fun j hj ↦ (slice.smooth k).differentiable_iteratedFDeriv (by exact_mod_cast hj))
      (fun j _ ↦ (SchwartzMap.integrable_pow_mul_iteratedFDeriv volume slice 0 j).mono'
        ((slice.smooth j).continuous_iteratedFDeriv le_rfl).aestronglyMeasurable
        (.of_forall fun t ↦ by simp)) ζ
    have hw : wignerTau τ u v z = 𝓕 (⇑slice) ζ := by
      rw [wignerTau_eq_fourier_slice, SchwartzMap.fourier_coe]
    rw [hw, mul_assoc]
    calc (1 + ‖x‖) ^ N * ((2 * π * ‖ζ‖) ^ k * ‖𝓕 (⇑slice) ζ‖)
        ≤ (1 + ‖x‖) ^ N * ∫ t, ‖iteratedFDeriv ℝ k (⇑slice) t‖ :=
          mul_le_mul_of_nonneg_left hfour (by positivity)
      _ = ∫ t, (1 + ‖x‖) ^ N * ‖iteratedFDeriv ℝ k (⇑slice) t‖ := by
          rw [integral_const_mul]
      _ ≤ ∫ t, S * (1 + ‖t‖) ^ (-(p : ℝ)) := by
          refine integral_mono_of_nonneg (.of_forall fun _ ↦ by positivity)
            (hI_int.const_mul S) (.of_forall fun t ↦ ?_)
          dsimp only
          have hpos : (0 : ℝ) < (1 + ‖t‖) ^ (p : ℝ) := by positivity
          rw [Real.rpow_neg (by positivity), ← div_eq_mul_inv,
            le_div_iff₀ hpos, Real.rpow_natCast]
          have hslice_eq : (⇑slice : CoordinateSpace n → ℂ) =
              fun y ↦ u (x + τ • y) * starRingEnd ℂ (v (x - (1 - τ) • y)) := by
            ext y; simp [slice, wignerKernelSchwartz_apply]
          have hleib := norm_iteratedFDeriv_mul_le (𝕜 := ℝ) (N := (k : ℕ∞))
            (f := fun y : CoordinateSpace n ↦ u (x + τ • y))
            (g := fun y : CoordinateSpace n ↦ starRingEnd ℂ (v (x - (1 - τ) • y)))
            ((u.smooth k).comp (by fun_prop))
            (Complex.conjCLE.contDiff.comp ((v.smooth k).comp (by fun_prop)))
            t le_rfl
          rw [hslice_eq]
          calc (1 + ‖x‖) ^ N * ‖iteratedFDeriv ℝ k
                  (fun y ↦ u (x + τ • y) * starRingEnd ℂ (v (x - (1 - τ) • y))) t‖ *
                  (1 + ‖t‖) ^ p
              = (1 + ‖x‖) ^ N * (1 + ‖t‖) ^ p * ‖iteratedFDeriv ℝ k
                  (fun y ↦ u (x + τ • y) *
                    starRingEnd ℂ (v (x - (1 - τ) • y))) t‖ := by ring
            _ ≤ (1 + ‖x‖) ^ N * (1 + ‖t‖) ^ p * ∑ i ∈ Finset.range (k + 1),
                  (k.choose i : ℝ) * ‖iteratedFDeriv ℝ i (fun y ↦ u (x + τ • y)) t‖ *
                    ‖iteratedFDeriv ℝ (k - i)
                      (fun y ↦ starRingEnd ℂ (v (x - (1 - τ) • y))) t‖ :=
                mul_le_mul_of_nonneg_left hleib (by positivity)
            _ = ∑ i ∈ (Finset.range (k + 1)).attach,
                  (1 + ‖x‖) ^ N * (1 + ‖t‖) ^ p *
                    ((k.choose i.val : ℝ) *
                      ‖iteratedFDeriv ℝ i.val (fun y ↦ u (x + τ • y)) t‖ *
                      ‖iteratedFDeriv ℝ (k - i.val)
                        (fun y ↦ starRingEnd ℂ (v (x - (1 - τ) • y))) t‖) := by
                rw [Finset.mul_sum, ← Finset.sum_attach (Finset.range (k + 1))]
            _ ≤ S := Finset.sum_le_sum fun i _ ↦ hCi i.val i.property τ hτ x t
      _ = S * I := integral_const_mul S _
  obtain ⟨C0, hC0, h0⟩ := hk_bd 0
  obtain ⟨CN, hCN, hN⟩ := hk_bd N
  refine ⟨2 ^ N * (C0 + CN), by positivity, fun τ hτ z ↦ ?_⟩
  have hz : 1 + ‖z‖ ≤ (1 + ‖phaseFst z‖) * (1 + 2 * π * ‖phaseSnd z‖) := by
    have h2π : (1 : ℝ) ≤ 2 * π := by linarith [Real.two_le_pi]
    have hle : ‖z‖ ≤ ‖phaseFst z‖ + ‖phaseSnd z‖ := by
      simpa using norm_phaseJoin_le_add (phaseFst z) (phaseSnd z)
    have h2πn : ‖phaseSnd z‖ ≤ 2 * π * ‖phaseSnd z‖ := by
      simpa using mul_le_mul_of_nonneg_right h2π (norm_nonneg (phaseSnd z))
    nlinarith [norm_nonneg (phaseFst z), norm_nonneg (phaseSnd z)]
  have hpow2 : (1 + 2 * π * ‖phaseSnd z‖) ^ N ≤
      2 ^ N * (1 + (2 * π * ‖phaseSnd z‖) ^ N) := by
    have hle1 : 1 + 2 * π * ‖phaseSnd z‖ ≤ 2 * max 1 (2 * π * ‖phaseSnd z‖) := by
      have := le_max_left (1 : ℝ) (2 * π * ‖phaseSnd z‖)
      have := le_max_right (1 : ℝ) (2 * π * ‖phaseSnd z‖)
      linarith
    calc (1 + 2 * π * ‖phaseSnd z‖) ^ N
        ≤ (2 * max 1 (2 * π * ‖phaseSnd z‖)) ^ N :=
          pow_le_pow_left₀ (by positivity) hle1 N
      _ = 2 ^ N * (max 1 (2 * π * ‖phaseSnd z‖)) ^ N := mul_pow _ _ _
      _ ≤ 2 ^ N * (1 + (2 * π * ‖phaseSnd z‖) ^ N) := by
          gcongr
          have hnn : (0 : ℝ) ≤ (2 * π * ‖phaseSnd z‖) ^ N := by positivity
          rcases le_total 1 (2 * π * ‖phaseSnd z‖) with h | h
          · rw [max_eq_right h]; linarith
          · rw [max_eq_left h, one_pow]; linarith
  calc (1 + ‖z‖) ^ N * ‖wignerTau τ u v z‖
      ≤ ((1 + ‖phaseFst z‖) * (1 + 2 * π * ‖phaseSnd z‖)) ^ N *
          ‖wignerTau τ u v z‖ := by
        gcongr
    _ = (1 + ‖phaseFst z‖) ^ N * (1 + 2 * π * ‖phaseSnd z‖) ^ N *
          ‖wignerTau τ u v z‖ := by rw [mul_pow]
    _ ≤ (1 + ‖phaseFst z‖) ^ N * (2 ^ N * (1 + (2 * π * ‖phaseSnd z‖) ^ N)) *
          ‖wignerTau τ u v z‖ := by gcongr
    _ = 2 ^ N *
          ((1 + ‖phaseFst z‖) ^ N * (2 * π * ‖phaseSnd z‖) ^ 0 * ‖wignerTau τ u v z‖ +
           (1 + ‖phaseFst z‖) ^ N * (2 * π * ‖phaseSnd z‖) ^ N *
             ‖wignerTau τ u v z‖) := by
        simp [pow_zero]; ring
    _ ≤ 2 ^ N * (C0 + CN) := by
        gcongr
        · exact h0 τ hτ z
        · exact hN τ hτ z

private theorem phaseFst_single_castAdd {n : ℕ} (j : Fin n) :
    phaseFst (EuclideanSpace.single (Fin.castAdd n j) (1 : ℝ)) =
      EuclideanSpace.single j (1 : ℝ) := by
  ext i
  simp [phaseFst_apply]

private theorem phaseSnd_single_castAdd {n : ℕ} (j : Fin n) :
    phaseSnd (EuclideanSpace.single (Fin.castAdd n j) (1 : ℝ)) = 0 := by
  ext i
  rw [phaseSnd_apply, PiLp.single_apply, ite_eq_right (by
    intro h; have hv := congrArg Fin.val h
    simp only [Fin.val_natAdd, Fin.val_castAdd] at hv; omega)]
  rfl

private theorem phaseFst_single_natAdd {n : ℕ} (j : Fin n) :
    phaseFst (EuclideanSpace.single (Fin.natAdd n j) (1 : ℝ)) = 0 := by
  ext i
  rw [phaseFst_apply, PiLp.single_apply, ite_eq_right (by
    intro h; have hv := congrArg Fin.val h
    simp only [Fin.val_natAdd, Fin.val_castAdd] at hv; omega)]
  rfl

private theorem phaseSnd_single_natAdd {n : ℕ} (j : Fin n) :
    phaseSnd (EuclideanSpace.single (Fin.natAdd n j) (1 : ℝ)) =
      EuclideanSpace.single j (1 : ℝ) := by
  ext i
  simp [phaseSnd_apply]

/-- Spatial directional derivative of `wignerTau τ u v`. -/
theorem hasLineDerivAt_wignerTau_fst {n : ℕ} (τ : ℝ) (u v : 𝓢(CoordinateSpace n, ℂ))
    (z : CoordinateSpace (n + n)) (j : Fin n) :
    HasLineDerivAt ℝ (wignerTau τ u v)
      (wignerTau τ (schwartzCoordDeriv j u) v z + wignerTau τ u (schwartzCoordDeriv j v) z)
      z (EuclideanSpace.single (Fin.castAdd n j) (1 : ℝ)) := by
  let ej := EuclideanSpace.single j (1 : ℝ)
  let x := phaseFst z
  let ζ := phaseSnd z
  let p : ℕ := (volume : Measure (CoordinateSpace n)).integrablePower
  obtain ⟨C1, hC1, h1⟩ := exists_schwartz_prod_bound_sub (schwartzCoordDeriv j u) v p
  obtain ⟨C2, hC2, h2⟩ := exists_schwartz_prod_bound_sub u (schwartzCoordDeriv j v) p
  let F : ℝ → CoordinateSpace n → ℂ := fun s t ↦
    (𝐞 (-⟪t, ζ⟫) : ℂ) *
      (u ((x + s • ej) + τ • t) * starRingEnd ℂ (v ((x + s • ej) - (1 - τ) • t)))
  let F' : ℝ → CoordinateSpace n → ℂ := fun s t ↦
    (𝐞 (-⟪t, ζ⟫) : ℂ) *
      (schwartzCoordDeriv j u ((x + s • ej) + τ • t) *
          starRingEnd ℂ (v ((x + s • ej) - (1 - τ) • t)) +
       u ((x + s • ej) + τ • t) *
          starRingEnd ℂ (schwartzCoordDeriv j v ((x + s • ej) - (1 - τ) • t)))
  have hparam := hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F')
    (s := univ) (bound := fun t ↦ (C1 + C2) * (1 + ‖t‖) ^ (-(p : ℝ))) Filter.univ_mem
    (Filter.Eventually.of_forall fun s ↦ (by fun_prop : Continuous (F s)).aestronglyMeasurable)
    (by
      have h0 : F 0 = fun t ↦ (𝐞 (-⟪t, ζ⟫) : ℂ) *
          (u (x + τ • t) * starRingEnd ℂ (v (x - (1 - τ) • t))) := by
        ext t; simp [F]
      rw [h0]
      exact integrable_wignerIntegrand τ u v x ζ)
    (by fun_prop : Continuous (F' 0)).aestronglyMeasurable
    (.of_forall fun t s _ ↦ by
      set a := (x + s • ej) + τ • t
      set b := (x + s • ej) - (1 - τ) • t
      have hab : a - b = t := by dsimp only [a, b]; module
      have hpos : (0 : ℝ) < (1 + ‖t‖) ^ (p : ℝ) := by positivity
      rw [Real.rpow_neg (by positivity), ← div_eq_mul_inv, le_div_iff₀ hpos, Real.rpow_natCast]
      have hle : ‖F' s t‖ ≤ ‖schwartzCoordDeriv j u a‖ * ‖v b‖ +
          ‖u a‖ * ‖schwartzCoordDeriv j v b‖ := by
        dsimp only [F']; rw [norm_mul, Circle.norm_coe, one_mul]
        exact (norm_add_le _ _).trans (by simp only [norm_mul, Complex.norm_conj, a, b]; rfl)
      calc ‖F' s t‖ * (1 + ‖t‖) ^ p
          ≤ (‖schwartzCoordDeriv j u a‖ * ‖v b‖ +
              ‖u a‖ * ‖schwartzCoordDeriv j v b‖) *
              (1 + ‖t‖) ^ p := mul_le_mul_of_nonneg_right hle (by positivity)
        _ = (1 + ‖a - b‖) ^ p * ‖schwartzCoordDeriv j u a‖ * ‖v b‖ +
            (1 + ‖a - b‖) ^ p * ‖u a‖ * ‖schwartzCoordDeriv j v b‖ := by rw [hab]; ring
        _ ≤ C1 + C2 := add_le_add (h1 a b) (h2 a b))
    ((Measure.integrable_pow_neg_integrablePower volume).const_mul (C1 + C2))
    (.of_forall fun t s _ ↦ by
      have ha : HasDerivAt (fun r : ℝ ↦ (x + r • ej) + τ • t) ej s := by
        have h1 := ((hasDerivAt_id s).smul_const ej).const_add x
        simpa [one_smul] using h1.add_const (τ • t)
      have hb : HasDerivAt (fun r : ℝ ↦ (x + r • ej) - (1 - τ) • t) ej s := by
        have h1 := ((hasDerivAt_id s).smul_const ej).const_add x
        simpa [one_smul] using h1.sub_const ((1 - τ) • t)
      have hu := u.differentiableAt.hasFDerivAt.comp_hasDerivAt s ha
      have hv := (Complex.conjCLE.hasFDerivAt.comp _ v.differentiableAt.hasFDerivAt).comp_hasDerivAt
        s hb
      simpa [F, F', schwartzCoordDeriv_apply] using
        (hu.mul hv).const_mul (𝐞 (-⟪t, ζ⟫) : ℂ))
  have heq : (fun s : ℝ ↦ wignerTau τ u v
      (z + s • EuclideanSpace.single (Fin.castAdd n j) 1)) = fun s ↦ ∫ t, F s t := by
    ext s
    simp only [wignerTau_def, phaseFst_add, phaseFst_smul, phaseFst_single_castAdd,
      phaseSnd_add, phaseSnd_smul, phaseSnd_single_castAdd, smul_zero, add_zero, F, x, ζ, ej]
  have hval : ∫ t, F' 0 t =
      wignerTau τ (schwartzCoordDeriv j u) v z + wignerTau τ u (schwartzCoordDeriv j v) z := by
    have hsplit : (fun t ↦ F' 0 t) =
        (fun t ↦ (𝐞 (-⟪t, ζ⟫) : ℂ) * (schwartzCoordDeriv j u (x + τ • t) *
            starRingEnd ℂ (v (x - (1 - τ) • t)))) +
        (fun t ↦ (𝐞 (-⟪t, ζ⟫) : ℂ) * (u (x + τ • t) *
            starRingEnd ℂ (schwartzCoordDeriv j v (x - (1 - τ) • t)))) := by
      ext t; simp [F', mul_add]
    rw [hsplit, Pi.add_def, integral_add]
    · simp only [wignerTau_def, x, ζ]
    · exact integrable_wignerIntegrand τ (schwartzCoordDeriv j u) v x ζ
    · exact integrable_wignerIntegrand τ u (schwartzCoordDeriv j v) x ζ
  rw [HasLineDerivAt, heq, ← hval]
  exact hparam.2

/-- Frequency directional derivative of `wignerTau τ u v`. -/
theorem hasLineDerivAt_wignerTau_snd {n : ℕ} (τ : ℝ) (u v : 𝓢(CoordinateSpace n, ℂ))
    (z : CoordinateSpace (n + n)) (j : Fin n) :
    HasLineDerivAt ℝ (wignerTau τ u v)
      (-(2 * π * Complex.I) *
        (wignerTau τ (schwartzCoordMul j u) v z - wignerTau τ u (schwartzCoordMul j v) z))
      z (EuclideanSpace.single (Fin.natAdd n j) (1 : ℝ)) := by
  let ej := EuclideanSpace.single j (1 : ℝ)
  let x := phaseFst z
  let ζ := phaseSnd z
  let p : ℕ := (volume : Measure (CoordinateSpace n)).integrablePower
  obtain ⟨C1, hC1, h1⟩ := exists_schwartz_prod_bound_sub (schwartzCoordMul j u) v p
  obtain ⟨C2, hC2, h2⟩ := exists_schwartz_prod_bound_sub u (schwartzCoordMul j v) p
  let F : ℝ → CoordinateSpace n → ℂ := fun s t ↦
    (𝐞 (-⟪t, ζ + s • ej⟫) : ℂ) *
      (u (x + τ • t) * starRingEnd ℂ (v (x - (1 - τ) • t)))
  let F' : ℝ → CoordinateSpace n → ℂ := fun s t ↦
    -(2 * π * Complex.I) * (𝐞 (-⟪t, ζ + s • ej⟫) : ℂ) *
      (schwartzCoordMul j u (x + τ • t) * starRingEnd ℂ (v (x - (1 - τ) • t)) -
       u (x + τ • t) * starRingEnd ℂ (schwartzCoordMul j v (x - (1 - τ) • t)))
  have hparam := hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F')
    (s := univ) (bound := fun t ↦ (2 * π * (C1 + C2)) * (1 + ‖t‖) ^ (-(p : ℝ)))
    Filter.univ_mem
    (Filter.Eventually.of_forall fun s ↦ (by fun_prop : Continuous (F s)).aestronglyMeasurable)
    (by
      have h0 : F 0 = fun t ↦ (𝐞 (-⟪t, ζ⟫) : ℂ) *
          (u (x + τ • t) * starRingEnd ℂ (v (x - (1 - τ) • t))) := by
        ext t; simp [F]
      rw [h0]
      exact integrable_wignerIntegrand τ u v x ζ)
    (by fun_prop : Continuous (F' 0)).aestronglyMeasurable
    (.of_forall fun t s _ ↦ by
      set a := x + τ • t
      set b := x - (1 - τ) • t
      have hab : a - b = t := by dsimp only [a, b]; module
      have hpos : (0 : ℝ) < (1 + ‖t‖) ^ (p : ℝ) := by positivity
      rw [Real.rpow_neg (by positivity), ← div_eq_mul_inv, le_div_iff₀ hpos, Real.rpow_natCast]
      have h2π : ‖-(2 * π * Complex.I)‖ = 2 * π := by
        simp [Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
      have hle : ‖F' s t‖ ≤ 2 * π * (‖schwartzCoordMul j u a‖ * ‖v b‖ +
          ‖u a‖ * ‖schwartzCoordMul j v b‖) := by
        dsimp only [F']
        rw [norm_mul, norm_mul, h2π, Circle.norm_coe, mul_one]
        exact mul_le_mul_of_nonneg_left
          ((norm_sub_le _ _).trans (by simp only [norm_mul, Complex.norm_conj, a, b]; rfl))
          Real.two_pi_pos.le
      calc ‖F' s t‖ * (1 + ‖t‖) ^ p
          ≤ 2 * π * (‖schwartzCoordMul j u a‖ * ‖v b‖ +
              ‖u a‖ * ‖schwartzCoordMul j v b‖) * (1 + ‖t‖) ^ p :=
            mul_le_mul_of_nonneg_right hle (by positivity)
        _ = 2 * π * ((1 + ‖a - b‖) ^ p * ‖schwartzCoordMul j u a‖ * ‖v b‖ +
            (1 + ‖a - b‖) ^ p * ‖u a‖ * ‖schwartzCoordMul j v b‖) := by rw [hab]; ring
        _ ≤ 2 * π * (C1 + C2) :=
            mul_le_mul_of_nonneg_left (add_le_add (h1 a b) (h2 a b)) Real.two_pi_pos.le)
    ((Measure.integrable_pow_neg_integrablePower volume).const_mul (2 * π * (C1 + C2)))
    (.of_forall fun t s _ ↦ by
      have hexp : ∀ r : ℝ, (𝐞 (-⟪t, ζ + r • ej⟫) : ℂ) =
          Complex.exp (-(2 * π * Complex.I) *
            ((⟪t, ζ⟫ : ℂ) + (r : ℂ) * (t j : ℂ))) := by
        intro r
        rw [Real.fourierChar_apply]
        have hip : ⟪t, ζ + r • ej⟫ = ⟪t, ζ⟫ + r * t j := by
          rw [inner_add_right, inner_smul_right, EuclideanSpace.inner_single_right]
          simp
        rw [hip]
        congr 1; push_cast; ring
      have hd_arg : HasDerivAt
          (fun r : ℝ ↦ -(2 * π * Complex.I) * ((⟪t, ζ⟫ : ℂ) + (r : ℂ) * (t j : ℂ)))
          (-(2 * π * Complex.I) * (t j : ℂ)) s := by
        have h1 : HasDerivAt (fun r : ℝ ↦ (r : ℂ)) 1 s := Complex.ofRealCLM.hasDerivAt
        have h2 := (h1.mul_const (t j : ℂ)).const_add (⟪t, ζ⟫ : ℂ)
        simpa [one_mul] using h2.const_mul (-(2 * π * Complex.I))
      have hd_char : HasDerivAt (fun r : ℝ ↦ (𝐞 (-⟪t, ζ + r • ej⟫) : ℂ))
          (-(2 * π * Complex.I) * (t j : ℂ) * (𝐞 (-⟪t, ζ + s • ej⟫) : ℂ)) s := by
        have h := hd_arg.cexp
        simp only [← hexp] at h
        simpa [mul_comm] using h
      have hprod := hd_char.mul_const (u (x + τ • t) * starRingEnd ℂ (v (x - (1 - τ) • t)))
      have ht_eq : (t j : ℂ) = ((x + τ • t) j : ℂ) - ((x - (1 - τ) • t) j : ℂ) := by
        have hcoord : t j = (x + τ • t) j - (x - (1 - τ) • t) j := by
          simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
        rw [hcoord, Complex.ofReal_sub]
      convert hprod using 1
      dsimp only [F']
      simp only [schwartzCoordMul_apply, map_mul, Complex.conj_ofReal, ht_eq]
      ring)
  have heq : (fun s : ℝ ↦ wignerTau τ u v
      (z + s • EuclideanSpace.single (Fin.natAdd n j) 1)) = fun s ↦ ∫ t, F s t := by
    ext s
    simp only [wignerTau_def, phaseFst_add, phaseFst_smul, phaseFst_single_natAdd,
      phaseSnd_add, phaseSnd_smul, phaseSnd_single_natAdd, smul_zero, add_zero, F, x, ζ, ej]
  have hval : ∫ t, F' 0 t = -(2 * π * Complex.I) *
      (wignerTau τ (schwartzCoordMul j u) v z - wignerTau τ u (schwartzCoordMul j v) z) := by
    have hsplit : (fun t ↦ F' 0 t) =
        fun t ↦ -(2 * π * Complex.I) *
          ((𝐞 (-⟪t, ζ⟫) : ℂ) * (schwartzCoordMul j u (x + τ • t) *
              starRingEnd ℂ (v (x - (1 - τ) • t))) -
           (𝐞 (-⟪t, ζ⟫) : ℂ) * (u (x + τ • t) *
              starRingEnd ℂ (schwartzCoordMul j v (x - (1 - τ) • t)))) := by
      ext t; simp [F']; ring
    rw [hsplit, integral_const_mul, integral_sub]
    · simp only [wignerTau_def, x, ζ]
    · exact integrable_wignerIntegrand τ (schwartzCoordMul j u) v x ζ
    · exact integrable_wignerIntegrand τ u (schwartzCoordMul j v) x ζ
  rw [HasLineDerivAt, heq, ← hval]
  exact hparam.2

/-- Exact `τ`-derivative of `wignerTau τ u v z` expressed as a finite sum of `wignerTau` terms. -/
theorem hasDerivAt_wignerTau {n : ℕ} (u v : 𝓢(CoordinateSpace n, ℂ))
    (z : CoordinateSpace (n + n)) (τ₀ : ℝ) :
    HasDerivAt (fun τ ↦ wignerTau τ u v z)
      (∑ j : Fin n,
        (wignerTau τ₀ (schwartzCoordMul j (schwartzCoordDeriv j u)) v z -
         wignerTau τ₀ (schwartzCoordDeriv j u) (schwartzCoordMul j v) z +
         wignerTau τ₀ (schwartzCoordMul j u) (schwartzCoordDeriv j v) z -
         wignerTau τ₀ u (schwartzCoordMul j (schwartzCoordDeriv j v)) z)) τ₀ := by
  let x := phaseFst z
  let ζ := phaseSnd z
  let p : ℕ := (volume : Measure (CoordinateSpace n)).integrablePower
  have hex : ∀ j : Fin n, ∃ Cj : ℝ, 0 ≤ Cj ∧ ∀ a b : CoordinateSpace n,
      (1 + ‖a - b‖) ^ p *
        (‖schwartzCoordMul j (schwartzCoordDeriv j u) a‖ * ‖v b‖ +
         ‖schwartzCoordDeriv j u a‖ * ‖schwartzCoordMul j v b‖ +
         ‖schwartzCoordMul j u a‖ * ‖schwartzCoordDeriv j v b‖ +
         ‖u a‖ * ‖schwartzCoordMul j (schwartzCoordDeriv j v) b‖) ≤ Cj := by
    intro j
    obtain ⟨C1, hC1, h1⟩ := exists_schwartz_prod_bound_sub
      (schwartzCoordMul j (schwartzCoordDeriv j u)) v p
    obtain ⟨C2, hC2, h2⟩ := exists_schwartz_prod_bound_sub
      (schwartzCoordDeriv j u) (schwartzCoordMul j v) p
    obtain ⟨C3, hC3, h3⟩ := exists_schwartz_prod_bound_sub
      (schwartzCoordMul j u) (schwartzCoordDeriv j v) p
    obtain ⟨C4, hC4, h4⟩ := exists_schwartz_prod_bound_sub
      u (schwartzCoordMul j (schwartzCoordDeriv j v)) p
    refine ⟨C1 + C2 + C3 + C4, by positivity, fun a b ↦ ?_⟩
    have := h1 a b; have := h2 a b; have := h3 a b; have := h4 a b
    linarith
  choose Cj hCj0 hCj using hex
  let Ctot : ℝ := ∑ j : Fin n, Cj j
  let F : ℝ → CoordinateSpace n → ℂ := fun τ t ↦
    (𝐞 (-⟪t, ζ⟫) : ℂ) * (u (x + τ • t) * starRingEnd ℂ (v (x - (1 - τ) • t)))
  let F' : ℝ → CoordinateSpace n → ℂ := fun τ t ↦
    ∑ j : Fin n, (𝐞 (-⟪t, ζ⟫) : ℂ) *
      (schwartzCoordMul j (schwartzCoordDeriv j u) (x + τ • t) *
          starRingEnd ℂ (v (x - (1 - τ) • t)) -
       schwartzCoordDeriv j u (x + τ • t) *
          starRingEnd ℂ (schwartzCoordMul j v (x - (1 - τ) • t)) +
       schwartzCoordMul j u (x + τ • t) *
          starRingEnd ℂ (schwartzCoordDeriv j v (x - (1 - τ) • t)) -
       u (x + τ • t) *
          starRingEnd ℂ (schwartzCoordMul j (schwartzCoordDeriv j v) (x - (1 - τ) • t)))
  have hparam := hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F')
    (s := univ) (bound := fun t ↦ Ctot * (1 + ‖t‖) ^ (-(p : ℝ))) Filter.univ_mem
    (Filter.Eventually.of_forall fun τ ↦ (by fun_prop : Continuous (F τ)).aestronglyMeasurable)
    (integrable_wignerIntegrand τ₀ u v x ζ)
    (by fun_prop : Continuous (F' τ₀)).aestronglyMeasurable
    (.of_forall fun t τ _ ↦ by
      set a := x + τ • t
      set b := x - (1 - τ) • t
      have hab : a - b = t := by dsimp only [a, b]; module
      have hpos : (0 : ℝ) < (1 + ‖t‖) ^ (p : ℝ) := by positivity
      rw [Real.rpow_neg (by positivity), ← div_eq_mul_inv, le_div_iff₀ hpos, Real.rpow_natCast]
      have hterm : ∀ j : Fin n,
          ‖(𝐞 (-⟪t, ζ⟫) : ℂ) *
            (schwartzCoordMul j (schwartzCoordDeriv j u) a * starRingEnd ℂ (v b) -
             schwartzCoordDeriv j u a * starRingEnd ℂ (schwartzCoordMul j v b) +
             schwartzCoordMul j u a * starRingEnd ℂ (schwartzCoordDeriv j v b) -
             u a * starRingEnd ℂ (schwartzCoordMul j (schwartzCoordDeriv j v) b))‖ ≤
          ‖schwartzCoordMul j (schwartzCoordDeriv j u) a‖ * ‖v b‖ +
          ‖schwartzCoordDeriv j u a‖ * ‖schwartzCoordMul j v b‖ +
          ‖schwartzCoordMul j u a‖ * ‖schwartzCoordDeriv j v b‖ +
          ‖u a‖ * ‖schwartzCoordMul j (schwartzCoordDeriv j v) b‖ := fun j ↦ by
        rw [norm_mul, Circle.norm_coe, one_mul]
        exact (norm_sub_add_sub_le _ _ _ _).trans (by simp)
      calc ‖F' τ t‖ * (1 + ‖t‖) ^ p
          ≤ (∑ j : Fin n,
              (‖schwartzCoordMul j (schwartzCoordDeriv j u) a‖ * ‖v b‖ +
               ‖schwartzCoordDeriv j u a‖ * ‖schwartzCoordMul j v b‖ +
               ‖schwartzCoordMul j u a‖ * ‖schwartzCoordDeriv j v b‖ +
               ‖u a‖ * ‖schwartzCoordMul j (schwartzCoordDeriv j v) b‖)) *
              (1 + ‖t‖) ^ p :=
            mul_le_mul_of_nonneg_right ((norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦
              hterm j)) (by positivity)
        _ = ∑ j : Fin n, (1 + ‖a - b‖) ^ p *
              (‖schwartzCoordMul j (schwartzCoordDeriv j u) a‖ * ‖v b‖ +
               ‖schwartzCoordDeriv j u a‖ * ‖schwartzCoordMul j v b‖ +
               ‖schwartzCoordMul j u a‖ * ‖schwartzCoordDeriv j v b‖ +
               ‖u a‖ * ‖schwartzCoordMul j (schwartzCoordDeriv j v) b‖) := by
            rw [hab, Finset.sum_mul]
            refine Finset.sum_congr rfl fun j _ ↦ by ring
        _ ≤ Ctot := Finset.sum_le_sum fun j _ ↦ hCj j a b)
    ((Measure.integrable_pow_neg_integrablePower volume).const_mul Ctot)
    (.of_forall fun t τ _ ↦ by
      have ha : HasDerivAt (fun r : ℝ ↦ x + r • t) t τ := by
        simpa [one_smul] using ((hasDerivAt_id τ).smul_const t).const_add x
      have hb : HasDerivAt (fun r : ℝ ↦ x - (1 - r) • t) t τ := by
        have hsub : (fun r : ℝ ↦ x - (1 - r) • t) = fun r ↦ (x - t) + r • t := by
          funext r; module
        rw [hsub]
        simpa [one_smul] using ((hasDerivAt_id τ).smul_const t).const_add (x - t)
      have hu := u.differentiableAt.hasFDerivAt.comp_hasDerivAt τ ha
      have hv := (Complex.conjCLE.hasFDerivAt.comp _ v.differentiableAt.hasFDerivAt).comp_hasDerivAt
        τ hb
      have hprod := (hu.mul hv).const_mul (𝐞 (-⟪t, ζ⟫) : ℂ)
      have heq_deriv : F' τ t =
          (𝐞 (-⟪t, ζ⟫) : ℂ) *
            (fderiv ℝ u (x + τ • t) t * starRingEnd ℂ (v (x - (1 - τ) • t)) +
              u (x + τ • t) * Complex.conjCLE (fderiv ℝ v (x - (1 - τ) • t) t)) := by
        set a := x + τ • t
        set b := x - (1 - τ) • t
        have hfu : fderiv ℝ u a t = ∑ j : Fin n, (t j : ℂ) * schwartzCoordDeriv j u a := by
          conv_lhs => rw [eq_sum_single t]
          rw [map_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [map_smul, Complex.real_smul, schwartzCoordDeriv_apply]
        have hfv : starRingEnd ℂ (fderiv ℝ v b t) =
            ∑ j : Fin n, (t j : ℂ) * starRingEnd ℂ (schwartzCoordDeriv j v b) := by
          conv_lhs => rw [eq_sum_single t]
          rw [map_sum, map_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [map_smul, Complex.real_smul, map_mul, Complex.conj_ofReal, schwartzCoordDeriv_apply]
        have ht_eq (j : Fin n) : (t j : ℂ) = (a j : ℂ) - (b j : ℂ) := by
          have hcoord : t j = a j - b j := by
            dsimp only [a, b]
            simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
          rw [hcoord, Complex.ofReal_sub]
        dsimp only [F']
        rw [Complex.conjCLE_apply, hfu, hfv, Finset.sum_mul, Finset.mul_sum,
          ← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [schwartzCoordMul_apply, map_mul, Complex.conj_ofReal, ht_eq j]
        ring
      rw [heq_deriv]
      exact hprod)
  have heq : (fun τ ↦ wignerTau τ u v z) = fun τ ↦ ∫ t, F τ t := by
    ext τ; simp [wignerTau_def, F, x, ζ]
  have hval : ∫ t, F' τ₀ t = ∑ j : Fin n,
      (wignerTau τ₀ (schwartzCoordMul j (schwartzCoordDeriv j u)) v z -
       wignerTau τ₀ (schwartzCoordDeriv j u) (schwartzCoordMul j v) z +
       wignerTau τ₀ (schwartzCoordMul j u) (schwartzCoordDeriv j v) z -
       wignerTau τ₀ u (schwartzCoordMul j (schwartzCoordDeriv j v)) z) := by
    have hsplit_j (j : Fin n) :
        (fun t ↦ (𝐞 (-⟪t, ζ⟫) : ℂ) *
          (schwartzCoordMul j (schwartzCoordDeriv j u) (x + τ₀ • t) *
              starRingEnd ℂ (v (x - (1 - τ₀) • t)) -
           schwartzCoordDeriv j u (x + τ₀ • t) *
              starRingEnd ℂ (schwartzCoordMul j v (x - (1 - τ₀) • t)) +
           schwartzCoordMul j u (x + τ₀ • t) *
              starRingEnd ℂ (schwartzCoordDeriv j v (x - (1 - τ₀) • t)) -
           u (x + τ₀ • t) *
              starRingEnd ℂ (schwartzCoordMul j (schwartzCoordDeriv j v)
                (x - (1 - τ₀) • t)))) =
        fun t ↦
          ((𝐞 (-⟪t, ζ⟫) : ℂ) *
              (schwartzCoordMul j (schwartzCoordDeriv j u) (x + τ₀ • t) *
                starRingEnd ℂ (v (x - (1 - τ₀) • t))) -
           (𝐞 (-⟪t, ζ⟫) : ℂ) *
              (schwartzCoordDeriv j u (x + τ₀ • t) *
                starRingEnd ℂ (schwartzCoordMul j v (x - (1 - τ₀) • t)))) +
          (𝐞 (-⟪t, ζ⟫) : ℂ) *
              (schwartzCoordMul j u (x + τ₀ • t) *
                starRingEnd ℂ (schwartzCoordDeriv j v (x - (1 - τ₀) • t))) -
          (𝐞 (-⟪t, ζ⟫) : ℂ) *
              (u (x + τ₀ • t) *
                starRingEnd ℂ (schwartzCoordMul j (schwartzCoordDeriv j v)
                  (x - (1 - τ₀) • t))) := by
      ext t; ring
    dsimp only [F']
    rw [integral_finsetSum]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hsplit_j j, integral_sub, integral_add, integral_sub]
      · simp only [wignerTau_def, x, ζ]
      · exact integrable_wignerIntegrand τ₀ _ _ x ζ
      · exact integrable_wignerIntegrand τ₀ _ _ x ζ
      · exact (integrable_wignerIntegrand τ₀ _ _ x ζ).sub
          (integrable_wignerIntegrand τ₀ _ _ x ζ)
      · exact integrable_wignerIntegrand τ₀ _ _ x ζ
      · exact ((integrable_wignerIntegrand τ₀ _ _ x ζ).sub
          (integrable_wignerIntegrand τ₀ _ _ x ζ)).add
          (integrable_wignerIntegrand τ₀ _ _ x ζ)
      · exact integrable_wignerIntegrand τ₀ _ _ x ζ
    · intro j _
      rw [hsplit_j j]
      exact (((integrable_wignerIntegrand τ₀ _ _ x ζ).sub
        (integrable_wignerIntegrand τ₀ _ _ x ζ)).add
        (integrable_wignerIntegrand τ₀ _ _ x ζ)).sub (integrable_wignerIntegrand τ₀ _ _ x ζ)
  rw [heq, ← hval]
  exact hparam.2

private theorem hasLineDerivAt_of_contDiff {n : ℕ} {f : CoordinateSpace (n + n) → ℂ}
    (hf : ContDiff ℝ 1 f) (z : CoordinateSpace (n + n)) (k : Fin (n + n)) :
    HasLineDerivAt ℝ f (coordinateDeriv [k] f z) z (EuclideanSpace.single k (1 : ℝ)) := by
  have hd : HasFDerivAt f (fderiv ℝ f z)
      (z + (0 : ℝ) • EuclideanSpace.single k (1 : ℝ)) := by
    simpa using (hf.differentiable (by norm_num) z).hasFDerivAt
  have hline : HasDerivAt (fun t : ℝ ↦ z + t • EuclideanSpace.single k (1 : ℝ))
      (EuclideanSpace.single k (1 : ℝ)) 0 := by
    simpa [one_smul] using
      ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single k (1 : ℝ))).const_add z
  simpa [HasLineDerivAt, Function.comp_def, coordinateDeriv_cons, coordinateDeriv_nil] using
    hd.comp_hasDerivAt 0 hline

private theorem contDiff_coordinateDeriv {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {n m : ℕ} (α : List (Fin (n + n))) {f : CoordinateSpace (n + n) → A}
    (hf : ContDiff ℝ (m + α.length : ℕ) f) :
    ContDiff ℝ m (coordinateDeriv α f) := by
  induction α generalizing m with
  | nil => simpa using hf
  | cons k α ih =>
    have hf' : ContDiff ℝ ((m + 1) + α.length : ℕ) f := by
      convert hf using 2; simp only [List.length_cons]; omega
    have hα : ContDiff ℝ (m + 1 : ℕ) (coordinateDeriv α f) := ih hf'
    have hfun : coordinateDeriv (k :: α) f =
        fun w ↦ fderiv ℝ (coordinateDeriv α f) w (EuclideanSpace.single k (1 : ℝ)) :=
      funext fun w ↦ coordinateDeriv_cons k α f w
    rw [hfun]
    have hle : ((m : ℕ) : WithTop ℕ∞) + 1 ≤ ((m + 1 : ℕ) : WithTop ℕ∞) := by
      exact_mod_cast (show m + 1 ≤ m + 1 by omega)
    exact (hα.fderiv_right hle).clm_apply contDiff_const

/-- Exact `τ`-derivative of `quadTau τ f u v`:
`d/dτ quadTau τ f u v = (I / (2π)) * quadTau τ (mixedCrossDeriv f) u v`. -/
theorem hasDerivAt_quadTau {n : ℕ} {f : CoordinateSpace (n + n) → ℂ} (hf : ContDiff ℝ 2 f)
    (hpoly : ∀ k ≤ 2, ∃ C M, ∀ z, ‖iteratedFDeriv ℝ k f z‖ ≤ C * (1 + ‖z‖) ^ M)
    (u v : 𝓢(CoordinateSpace n, ℂ)) (τ₀ : ℝ) :
    HasDerivAt (fun τ ↦ quadTau τ f u v)
      ((Complex.I / (2 * π)) * quadTau τ₀ (mixedCrossDeriv f) u v) τ₀ := by
  obtain ⟨C0, M0, hC0⟩ := hpoly 0 (by norm_num)
  obtain ⟨C1, M1, hC1⟩ := hpoly 1 (by norm_num)
  obtain ⟨C2, M2, hC2⟩ := hpoly 2 le_rfl
  have hf_bd : ∀ z, ‖f z‖ ≤ C0 * (1 + ‖z‖) ^ M0 := fun z ↦ by
    simpa [norm_iteratedFDeriv_zero] using hC0 z
  have hf1_bd : ∀ (k : Fin (n + n)) (z : CoordinateSpace (n + n)),
      ‖coordinateDeriv [k] f z‖ ≤ C1 * (1 + ‖z‖) ^ M1 := fun k z ↦
    (norm_coordinateDeriv_le [k] (hf.of_le (by norm_num)) z).trans (hC1 z)
  have hf2_bd : ∀ (k l : Fin (n + n)) (z : CoordinateSpace (n + n)),
      ‖coordinateDeriv [k, l] f z‖ ≤ C2 * (1 + ‖z‖) ^ M2 := fun k l z ↦
    (norm_coordinateDeriv_le [k, l] hf z).trans (hC2 z)
  let R : ℝ := |τ₀| + 1
  have hR : 0 ≤ R := by positivity
  let q : ℕ := (volume : Measure (CoordinateSpace (n + n))).integrablePower
  have hex_unif : ∀ j : Fin n, ∃ Bj : ℝ, 0 ≤ Bj ∧ ∀ τ ∈ Icc (-R) R,
      ∀ z : CoordinateSpace (n + n),
        (1 + ‖z‖) ^ (M0 + q) *
          (‖wignerTau τ (schwartzCoordMul j (schwartzCoordDeriv j u)) v z‖ +
           ‖wignerTau τ (schwartzCoordDeriv j u) (schwartzCoordMul j v) z‖ +
           ‖wignerTau τ (schwartzCoordMul j u) (schwartzCoordDeriv j v) z‖ +
           ‖wignerTau τ u (schwartzCoordMul j (schwartzCoordDeriv j v)) z‖) ≤ Bj := by
    intro j
    obtain ⟨B1, hB1, hb1⟩ := exists_one_add_norm_pow_mul_norm_wignerTau_le_uniform
      (schwartzCoordMul j (schwartzCoordDeriv j u)) v hR (M0 + q)
    obtain ⟨B2, hB2, hb2⟩ := exists_one_add_norm_pow_mul_norm_wignerTau_le_uniform
      (schwartzCoordDeriv j u) (schwartzCoordMul j v) hR (M0 + q)
    obtain ⟨B3, hB3, hb3⟩ := exists_one_add_norm_pow_mul_norm_wignerTau_le_uniform
      (schwartzCoordMul j u) (schwartzCoordDeriv j v) hR (M0 + q)
    obtain ⟨B4, hB4, hb4⟩ := exists_one_add_norm_pow_mul_norm_wignerTau_le_uniform
      u (schwartzCoordMul j (schwartzCoordDeriv j v)) hR (M0 + q)
    refine ⟨B1 + B2 + B3 + B4, by positivity, fun τ hτ z ↦ ?_⟩
    have := hb1 τ hτ z; have := hb2 τ hτ z; have := hb3 τ hτ z; have := hb4 τ hτ z
    linarith
  choose Bj hBj0 hBj using hex_unif
  let Btot : ℝ := max C0 0 * ∑ j : Fin n, Bj j
  let G : ℝ → CoordinateSpace (n + n) → ℂ := fun τ z ↦ f z * wignerTau τ u v z
  let G' : ℝ → CoordinateSpace (n + n) → ℂ := fun τ z ↦
    f z * ∑ j : Fin n,
      (wignerTau τ (schwartzCoordMul j (schwartzCoordDeriv j u)) v z -
       wignerTau τ (schwartzCoordDeriv j u) (schwartzCoordMul j v) z +
       wignerTau τ (schwartzCoordMul j u) (schwartzCoordDeriv j v) z -
       wignerTau τ u (schwartzCoordMul j (schwartzCoordDeriv j v)) z)
  have hcont_G' : Continuous (G' τ₀) := by
    dsimp only [G']
    have hf_cont : Continuous f := hf.continuous
    fun_prop
  have hparam := hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := G) (F' := G')
    (s := Icc (-R) R) (bound := fun z ↦ Btot * (1 + ‖z‖) ^ (-(q : ℝ)))
    (Icc_mem_nhds (by linarith [neg_abs_le τ₀]) (by linarith [le_abs_self τ₀]))
    (Filter.Eventually.of_forall fun τ ↦
      (hf.continuous.mul (continuous_wignerTau τ u v)).aestronglyMeasurable)
    (integrable_mul_wignerTau_of_poly τ₀ u v hf.continuous.aestronglyMeasurable hf_bd)
    hcont_G'.aestronglyMeasurable
    (.of_forall fun z τ hτ ↦ by
      have hpos : (0 : ℝ) < (1 + ‖z‖) ^ (q : ℝ) := by positivity
      rw [Real.rpow_neg (by positivity), ← div_eq_mul_inv, le_div_iff₀ hpos, Real.rpow_natCast]
      have hsum : ‖∑ j : Fin n,
          (wignerTau τ (schwartzCoordMul j (schwartzCoordDeriv j u)) v z -
           wignerTau τ (schwartzCoordDeriv j u) (schwartzCoordMul j v) z +
           wignerTau τ (schwartzCoordMul j u) (schwartzCoordDeriv j v) z -
           wignerTau τ u (schwartzCoordMul j (schwartzCoordDeriv j v)) z)‖ ≤
          ∑ j : Fin n,
            (‖wignerTau τ (schwartzCoordMul j (schwartzCoordDeriv j u)) v z‖ +
             ‖wignerTau τ (schwartzCoordDeriv j u) (schwartzCoordMul j v) z‖ +
             ‖wignerTau τ (schwartzCoordMul j u) (schwartzCoordDeriv j v) z‖ +
             ‖wignerTau τ u (schwartzCoordMul j (schwartzCoordDeriv j v)) z‖) :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ norm_sub_add_sub_le _ _ _ _)
      have hf_z : ‖f z‖ ≤ max C0 0 * (1 + ‖z‖) ^ M0 :=
        (hf_bd z).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
      calc ‖G' τ z‖ * (1 + ‖z‖) ^ q
          = ‖f z‖ * ‖∑ j : Fin n, _‖ * (1 + ‖z‖) ^ q := by
            dsimp only [G']; rw [norm_mul]
        _ ≤ (max C0 0 * (1 + ‖z‖) ^ M0) * (∑ j : Fin n, _) * (1 + ‖z‖) ^ q := by gcongr
        _ = max C0 0 * ∑ j : Fin n, (1 + ‖z‖) ^ (M0 + q) *
              (‖wignerTau τ (schwartzCoordMul j (schwartzCoordDeriv j u)) v z‖ +
               ‖wignerTau τ (schwartzCoordDeriv j u) (schwartzCoordMul j v) z‖ +
               ‖wignerTau τ (schwartzCoordMul j u) (schwartzCoordDeriv j v) z‖ +
               ‖wignerTau τ u (schwartzCoordMul j (schwartzCoordDeriv j v)) z‖) := by
            rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun j _ ↦ by rw [pow_add]; ring
        _ ≤ Btot := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ hBj j τ hτ z)
            (le_max_right _ _))
    ((Measure.integrable_pow_neg_integrablePower volume).const_mul Btot)
    (.of_forall fun z τ _ ↦ (hasDerivAt_wignerTau u v z τ).const_mul (f z))
  have hibp : ∫ z, G' τ₀ z =
      (Complex.I / (2 * π)) * quadTau τ₀ (mixedCrossDeriv f) u v := by
    have hcoeff : (Complex.I / (2 * π)) * (-(2 * π * Complex.I)) = 1 := by
      have h2π : (2 * π : ℂ) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
      field_simp [h2π]
      simp [Complex.I_sq]
    have hterm_int (j : Fin n) :
        Integrable (fun z ↦ f z *
          (wignerTau τ₀ (schwartzCoordMul j (schwartzCoordDeriv j u)) v z -
           wignerTau τ₀ (schwartzCoordDeriv j u) (schwartzCoordMul j v) z +
           wignerTau τ₀ (schwartzCoordMul j u) (schwartzCoordDeriv j v) z -
           wignerTau τ₀ u (schwartzCoordMul j (schwartzCoordDeriv j v)) z)) := by
      have hi (a b : 𝓢(CoordinateSpace n, ℂ)) :=
        integrable_mul_wignerTau_of_poly τ₀ a b hf.continuous.aestronglyMeasurable hf_bd
      have hrew : (fun z ↦ f z *
          (wignerTau τ₀ (schwartzCoordMul j (schwartzCoordDeriv j u)) v z -
           wignerTau τ₀ (schwartzCoordDeriv j u) (schwartzCoordMul j v) z +
           wignerTau τ₀ (schwartzCoordMul j u) (schwartzCoordDeriv j v) z -
           wignerTau τ₀ u (schwartzCoordMul j (schwartzCoordDeriv j v)) z)) =
          fun z ↦ (f z * wignerTau τ₀ (schwartzCoordMul j (schwartzCoordDeriv j u)) v z -
            f z * wignerTau τ₀ (schwartzCoordDeriv j u) (schwartzCoordMul j v) z) +
            f z * wignerTau τ₀ (schwartzCoordMul j u) (schwartzCoordDeriv j v) z -
            f z * wignerTau τ₀ u (schwartzCoordMul j (schwartzCoordDeriv j v)) z := by
        ext z; ring
      rw [hrew]
      exact (((hi _ _).sub (hi _ _)).add (hi _ _)).sub (hi _ _)
    have hG'_sum : (fun z ↦ G' τ₀ z) =
        fun z ↦ ∑ j : Fin n, f z *
          (wignerTau τ₀ (schwartzCoordMul j (schwartzCoordDeriv j u)) v z -
           wignerTau τ₀ (schwartzCoordDeriv j u) (schwartzCoordMul j v) z +
           wignerTau τ₀ (schwartzCoordMul j u) (schwartzCoordDeriv j v) z -
           wignerTau τ₀ u (schwartzCoordMul j (schwartzCoordDeriv j v)) z) := by
      ext z; exact Finset.mul_sum _ _ _
    rw [hG'_sum, integral_finsetSum _ fun j _ ↦ hterm_int j, quadTau_def]
    simp only [mixedCrossDeriv]
    have hrhs_sum : (fun z ↦
        (∑ j : Fin n, coordinateDeriv [Fin.castAdd n j, Fin.natAdd n j] f z) *
          wignerTau τ₀ u v z) =
        fun z ↦ ∑ j : Fin n,
          coordinateDeriv [Fin.castAdd n j, Fin.natAdd n j] f z * wignerTau τ₀ u v z := by
      ext z; rw [Finset.sum_mul]
    rw [hrhs_sum, integral_finsetSum, Finset.mul_sum]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      let g : CoordinateSpace (n + n) → ℂ := fun z ↦
        wignerTau τ₀ (schwartzCoordDeriv j u) v z + wignerTau τ₀ u (schwartzCoordDeriv j v) z
      let g' : CoordinateSpace (n + n) → ℂ := fun z ↦
        -(2 * π * Complex.I) *
          (wignerTau τ₀ (schwartzCoordMul j (schwartzCoordDeriv j u)) v z -
           wignerTau τ₀ (schwartzCoordDeriv j u) (schwartzCoordMul j v) z +
           wignerTau τ₀ (schwartzCoordMul j u) (schwartzCoordDeriv j v) z -
           wignerTau τ₀ u (schwartzCoordMul j (schwartzCoordDeriv j v)) z)
      have hg_deriv : ∀ z, HasLineDerivAt ℝ g (g' z) z
          (EuclideanSpace.single (Fin.natAdd n j) (1 : ℝ)) := fun z ↦ by
        have h1 := hasLineDerivAt_wignerTau_snd τ₀ (schwartzCoordDeriv j u) v z j
        have h2 := hasLineDerivAt_wignerTau_snd τ₀ u (schwartzCoordDeriv j v) z j
        exact (h1.add h2).congr_deriv (by dsimp only [g']; ring)
      have hmulB : ∀ a b : ℂ, (ContinuousLinearMap.mul ℝ ℂ) a b = a * b := fun _ _ ↦ rfl
      have hcd1 : ContDiff ℝ 1 (coordinateDeriv [Fin.natAdd n j] f) :=
        contDiff_coordinateDeriv [Fin.natAdd n j] (m := 1) hf
      have hcont_f1 : Continuous (coordinateDeriv [Fin.natAdd n j] f) := hcd1.continuous
      have hcont_f2 : Continuous (coordinateDeriv [Fin.castAdd n j, Fin.natAdd n j] f) :=
        (contDiff_coordinateDeriv [Fin.castAdd n j, Fin.natAdd n j] (m := 0) hf).continuous
      have hfg_int : Integrable (fun z ↦ f z * g z) := by
        have h1 := integrable_mul_wignerTau_of_poly τ₀ (schwartzCoordDeriv j u) v
          hf.continuous.aestronglyMeasurable hf_bd
        have h2 := integrable_mul_wignerTau_of_poly τ₀ u (schwartzCoordDeriv j v)
          hf.continuous.aestronglyMeasurable hf_bd
        have hrew : (fun z ↦ f z * g z) =
            (fun z ↦ f z * wignerTau τ₀ (schwartzCoordDeriv j u) v z) +
            (fun z ↦ f z * wignerTau τ₀ u (schwartzCoordDeriv j v) z) :=
          funext fun z ↦ mul_add _ _ _
        rw [hrew]; exact h1.add h2
      have hf'g_int : Integrable (fun z ↦ coordinateDeriv [Fin.natAdd n j] f z * g z) := by
        have h1 := integrable_mul_wignerTau_of_poly τ₀ (schwartzCoordDeriv j u) v
          hcont_f1.aestronglyMeasurable (hf1_bd (Fin.natAdd n j))
        have h2 := integrable_mul_wignerTau_of_poly τ₀ u (schwartzCoordDeriv j v)
          hcont_f1.aestronglyMeasurable (hf1_bd (Fin.natAdd n j))
        have hrew : (fun z ↦ coordinateDeriv [Fin.natAdd n j] f z * g z) =
            (fun z ↦ coordinateDeriv [Fin.natAdd n j] f z *
              wignerTau τ₀ (schwartzCoordDeriv j u) v z) +
            (fun z ↦ coordinateDeriv [Fin.natAdd n j] f z *
              wignerTau τ₀ u (schwartzCoordDeriv j v) z) :=
          funext fun z ↦ mul_add _ _ _
        rw [hrew]; exact h1.add h2
      have hfg'_int : Integrable (fun z ↦ f z * g' z) := by
        have hrew : (fun z ↦ f z * g' z) = fun z ↦ -(2 * π * Complex.I) * (f z *
            (wignerTau τ₀ (schwartzCoordMul j (schwartzCoordDeriv j u)) v z -
             wignerTau τ₀ (schwartzCoordDeriv j u) (schwartzCoordMul j v) z +
             wignerTau τ₀ (schwartzCoordMul j u) (schwartzCoordDeriv j v) z -
             wignerTau τ₀ u (schwartzCoordMul j (schwartzCoordDeriv j v)) z)) := by
          ext z; dsimp only [g']; ring
        rw [hrew]
        exact (hterm_int j).const_mul _
      have hibp1 := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
        (B := ContinuousLinearMap.mul ℝ ℂ) (μ := volume)
        hf'g_int hfg'_int hfg_int
        (fun z _ ↦ hasLineDerivAt_of_contDiff (hf.of_le (by norm_num)) z (Fin.natAdd n j))
        (fun z _ ↦ hg_deriv z)
      have hline2 : ∀ z, HasLineDerivAt ℝ (coordinateDeriv [Fin.natAdd n j] f)
          (coordinateDeriv [Fin.castAdd n j, Fin.natAdd n j] f z) z
          (EuclideanSpace.single (Fin.castAdd n j) (1 : ℝ)) := fun z ↦ by
        simpa [coordinateDeriv_cons] using hasLineDerivAt_of_contDiff hcd1 z (Fin.castAdd n j)
      have hibp2 := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
        (B := ContinuousLinearMap.mul ℝ ℂ) (μ := volume)
        (integrable_mul_wignerTau_of_poly τ₀ u v hcont_f2.aestronglyMeasurable
          (hf2_bd (Fin.castAdd n j) (Fin.natAdd n j)))
        hf'g_int
        (integrable_mul_wignerTau_of_poly τ₀ u v hcont_f1.aestronglyMeasurable
          (hf1_bd (Fin.natAdd n j)))
        (fun z _ ↦ hline2 z)
        (fun z _ ↦ hasLineDerivAt_wignerTau_fst τ₀ u v z j)
      simp only [hmulB] at hibp1 hibp2
      have hcomb : ∫ z, f z * g' z =
          ∫ z, coordinateDeriv [Fin.castAdd n j, Fin.natAdd n j] f z * wignerTau τ₀ u v z := by
        rw [hibp1, hibp2, neg_neg]
      have hfact : ∫ z, f z * g' z = -(2 * π * Complex.I) * ∫ z, f z *
          (wignerTau τ₀ (schwartzCoordMul j (schwartzCoordDeriv j u)) v z -
           wignerTau τ₀ (schwartzCoordDeriv j u) (schwartzCoordMul j v) z +
           wignerTau τ₀ (schwartzCoordMul j u) (schwartzCoordDeriv j v) z -
           wignerTau τ₀ u (schwartzCoordMul j (schwartzCoordDeriv j v)) z) := by
        rw [← integral_const_mul]
        refine integral_congr_ae (.of_forall fun z ↦ by dsimp only [g']; ring)
      calc ∫ z, f z *
            (wignerTau τ₀ (schwartzCoordMul j (schwartzCoordDeriv j u)) v z -
             wignerTau τ₀ (schwartzCoordDeriv j u) (schwartzCoordMul j v) z +
             wignerTau τ₀ (schwartzCoordMul j u) (schwartzCoordDeriv j v) z -
             wignerTau τ₀ u (schwartzCoordMul j (schwartzCoordDeriv j v)) z)
          = (Complex.I / (2 * π)) * (-(2 * π * Complex.I) * ∫ z, f z *
            (wignerTau τ₀ (schwartzCoordMul j (schwartzCoordDeriv j u)) v z -
             wignerTau τ₀ (schwartzCoordDeriv j u) (schwartzCoordMul j v) z +
             wignerTau τ₀ (schwartzCoordMul j u) (schwartzCoordDeriv j v) z -
             wignerTau τ₀ u (schwartzCoordMul j (schwartzCoordDeriv j v)) z)) := by
            rw [← mul_assoc, hcoeff, one_mul]
        _ = (Complex.I / (2 * π)) * ∫ z, f z * g' z := by rw [← hfact]
        _ = (Complex.I / (2 * π)) * ∫ z,
            coordinateDeriv [Fin.castAdd n j, Fin.natAdd n j] f z * wignerTau τ₀ u v z := by
            rw [hcomb]
    · intro j _
      have hcont_f2 : Continuous (coordinateDeriv [Fin.castAdd n j, Fin.natAdd n j] f) :=
        (contDiff_coordinateDeriv [Fin.castAdd n j, Fin.natAdd n j] (m := 0) hf).continuous
      exact integrable_mul_wignerTau_of_poly τ₀ u v hcont_f2.aestronglyMeasurable
        (hf2_bd (Fin.castAdd n j) (Fin.natAdd n j))
  have hq : (fun τ ↦ quadTau τ f u v) = fun τ ↦ ∫ z, G τ z := by
    ext τ; exact quadTau_def τ f u v
  rw [hq, ← hibp]
  exact hparam.2

private theorem contDiff_mixedCrossDeriv {n : ℕ} {f : CoordinateSpace (n + n) → ℝ} {m : ℕ}
    (hf : ContDiff ℝ (m + 2 : ℕ) f) :
    ContDiff ℝ m (mixedCrossDeriv (A := ℝ) f) :=
  ContDiff.sum fun j _ ↦ contDiff_coordinateDeriv [Fin.castAdd n j, Fin.natAdd n j] (m := m) hf

private theorem norm_iteratedFDeriv_coordinateDeriv_le {n : ℕ}
    {f : CoordinateSpace (n + n) → ℝ} {m : ℕ} (α : List (Fin (n + n)))
    (hf : ContDiff ℝ (m + α.length : ℕ) f) (z : CoordinateSpace (n + n)) :
    ‖iteratedFDeriv ℝ m (coordinateDeriv α f) z‖ ≤
      ‖iteratedFDeriv ℝ (m + α.length) f z‖ := by
  induction α generalizing m with
  | nil => simp
  | cons k α ih =>
    have hf' : ContDiff ℝ ((m + 1) + α.length : ℕ) f := by
      convert hf using 2; simp only [List.length_cons]; omega
    have hcd : ContDiff ℝ (m + 1 : ℕ) (coordinateDeriv α f) :=
      contDiff_coordinateDeriv α (m := m + 1) hf'
    have hfun : coordinateDeriv (k :: α) f =
        fun w ↦ fderiv ℝ (coordinateDeriv α f) w (EuclideanSpace.single k (1 : ℝ)) :=
      funext fun w ↦ coordinateDeriv_cons k α f w
    let ev : (CoordinateSpace (n + n) →L[ℝ] ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single k (1 : ℝ))
    have hev : ‖ev‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun L ↦ ?_
      simpa [ev] using L.le_opNorm (EuclideanSpace.single k (1 : ℝ))
    have hderiv : ContDiff ℝ m (fderiv ℝ (coordinateDeriv α f)) :=
      hcd.fderiv_right (by exact_mod_cast (show m + 1 ≤ m + 1 by omega))
    have hstep : ‖iteratedFDeriv ℝ m (coordinateDeriv (k :: α) f) z‖ ≤
        ‖iteratedFDeriv ℝ (m + 1) (coordinateDeriv α f) z‖ := by
      rw [hfun]
      change ‖iteratedFDeriv ℝ m (ev ∘ fderiv ℝ (coordinateDeriv α f)) z‖ ≤ _
      calc ‖iteratedFDeriv ℝ m (ev ∘ fderiv ℝ (coordinateDeriv α f)) z‖
          ≤ ‖ev‖ * ‖iteratedFDeriv ℝ m (fderiv ℝ (coordinateDeriv α f)) z‖ :=
            ev.norm_iteratedFDeriv_comp_left hderiv.contDiffAt le_rfl
        _ ≤ 1 * ‖iteratedFDeriv ℝ (m + 1) (coordinateDeriv α f) z‖ := by
            rw [norm_iteratedFDeriv_fderiv]
            exact mul_le_mul_of_nonneg_right hev (norm_nonneg _)
        _ = ‖iteratedFDeriv ℝ (m + 1) (coordinateDeriv α f) z‖ := one_mul _
    calc ‖iteratedFDeriv ℝ m (coordinateDeriv (k :: α) f) z‖
        ≤ ‖iteratedFDeriv ℝ (m + 1) (coordinateDeriv α f) z‖ := hstep
      _ ≤ ‖iteratedFDeriv ℝ ((m + 1) + α.length) f z‖ := ih hf'
      _ = ‖iteratedFDeriv ℝ (m + (k :: α).length) f z‖ := by
          rw [show (m + 1) + α.length = m + (k :: α).length by
            simp only [List.length_cons]; omega]

/-- Second-order `τ`-Taylor formula connecting Kohn–Nirenberg (`τ = 1`) and Weyl (`τ = 1/2`)
quadratic forms for a real-valued `C^4` symbol with polynomial derivative growth:
`Re Q_1(f) - Re Q_{1/2}(f) = -(1/(2π)²) ∫_{1/2}^1 (1 - τ) Re Q_τ(L² f) dτ`. -/
theorem re_quadTau_one_sub_half {n : ℕ} {f : CoordinateSpace (n + n) → ℝ}
    (hf : ContDiff ℝ 4 f)
    (hpoly : ∀ k ≤ 4, ∃ C M, ∀ z, ‖iteratedFDeriv ℝ k f z‖ ≤ C * (1 + ‖z‖) ^ M)
    (u : 𝓢(CoordinateSpace n, ℂ)) :
    (quadTau 1 (fun z ↦ (f z : ℂ)) u u).re -
      (quadTau (1 / 2) (fun z ↦ (f z : ℂ)) u u).re =
      -(1 / (2 * π) ^ 2) *
        ∫ τ in (1 / 2 : ℝ)..1,
          (1 - τ) * (quadTau τ (fun z ↦
            (mixedCrossDeriv (A := ℝ) (mixedCrossDeriv (A := ℝ) f) z : ℂ)) u u).re := by
  let fc : CoordinateSpace (n + n) → ℂ := fun z ↦ (f z : ℂ)
  let Lf : CoordinateSpace (n + n) → ℝ := mixedCrossDeriv (A := ℝ) f
  let Lfc : CoordinateSpace (n + n) → ℂ := fun z ↦ (Lf z : ℂ)
  let L2f : CoordinateSpace (n + n) → ℝ := mixedCrossDeriv (A := ℝ) Lf
  let L2fc : CoordinateSpace (n + n) → ℂ := fun z ↦ (L2f z : ℂ)
  have hfc_cd : ContDiff ℝ 2 fc :=
    Complex.ofRealCLM.contDiff.comp (hf.of_le (by norm_num))
  have hfc_poly : ∀ k ≤ 2, ∃ C M, ∀ z,
      ‖iteratedFDeriv ℝ k fc z‖ ≤ C * (1 + ‖z‖) ^ M := by
    intro k hk
    obtain ⟨C, M, hC⟩ := hpoly k (by omega)
    refine ⟨C, M, fun z ↦ ?_⟩
    have hcomp : fc = Complex.ofRealLI ∘ f := rfl
    rw [hcomp, Complex.ofRealLI.norm_iteratedFDeriv_comp_left (n := k)
      (hf.of_le (by exact_mod_cast (show k ≤ 4 by omega))).contDiffAt le_rfl]
    exact hC z
  have hLf_cd : ContDiff ℝ 2 Lf := contDiff_mixedCrossDeriv (m := 2) hf
  have hLfc_cd : ContDiff ℝ 2 Lfc := Complex.ofRealCLM.contDiff.comp hLf_cd
  have hLfc_poly : ∀ k ≤ 2, ∃ C M, ∀ z,
      ‖iteratedFDeriv ℝ k Lfc z‖ ≤ C * (1 + ‖z‖) ^ M := by
    intro k hk
    obtain ⟨C, M, hC⟩ := hpoly (k + 2) (by omega)
    refine ⟨n * max C 0, M, fun z ↦ ?_⟩
    have hcomp : Lfc = Complex.ofRealLI ∘ Lf := rfl
    rw [hcomp, Complex.ofRealLI.norm_iteratedFDeriv_comp_left (n := k)
      (hLf_cd.of_le (by exact_mod_cast hk)).contDiffAt le_rfl]
    have hsum : Lf = fun w ↦ ∑ j : Fin n,
        coordinateDeriv [Fin.castAdd n j, Fin.natAdd n j] f w := by
      funext w; rfl
    have hcd_j (j : Fin n) :
        ContDiff ℝ k (coordinateDeriv [Fin.castAdd n j, Fin.natAdd n j] f) :=
      contDiff_coordinateDeriv [Fin.castAdd n j, Fin.natAdd n j] (m := k)
        (hf.of_le (by exact_mod_cast (show k + 2 ≤ 4 by omega)))
    rw [hsum, iteratedFDeriv_sum (fun j _ ↦ hcd_j j), Finset.sum_apply]
    calc ‖∑ j : Fin n,
            iteratedFDeriv ℝ k (coordinateDeriv [Fin.castAdd n j, Fin.natAdd n j] f) z‖
        ≤ ∑ j : Fin n,
            ‖iteratedFDeriv ℝ k (coordinateDeriv [Fin.castAdd n j, Fin.natAdd n j] f) z‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _j : Fin n, max C 0 * (1 + ‖z‖) ^ M := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          have hhf : ContDiff ℝ (k + [Fin.castAdd n j, Fin.natAdd n j].length : ℕ) f :=
            hf.of_le (by exact_mod_cast (show k + 2 ≤ 4 by omega))
          exact (norm_iteratedFDeriv_coordinateDeriv_le
            [Fin.castAdd n j, Fin.natAdd n j] hhf z).trans
            ((hC z).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
      _ = n * max C 0 * (1 + ‖z‖) ^ M := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  let F : ℝ → ℝ := fun τ ↦ (quadTau τ fc u u).re
  let F' : ℝ → ℝ := fun τ ↦ -(1 / (2 * π)) * (quadTau τ Lfc u u).im
  let F'' : ℝ → ℝ := fun τ ↦ -(1 / (2 * π) ^ 2) * (quadTau τ L2fc u u).re
  have hF_deriv : ∀ τ : ℝ, HasDerivAt F (F' τ) τ := fun τ ↦ by
    have h1 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt τ
      (hasDerivAt_quadTau hfc_cd hfc_poly u u τ)
    have hmix : mixedCrossDeriv fc = Lfc := funext fun z ↦
      mixedCrossDeriv_ofReal (hf.of_le (by norm_num)) z
    rw [hmix] at h1
    refine h1.congr_deriv ?_
    change ((Complex.I / (2 * π)) * quadTau τ Lfc u u).re = F' τ
    dsimp only [F']
    have hrew : (Complex.I / (2 * π) : ℂ) = ((1 / (2 * π) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [hrew, mul_assoc, Complex.re_ofReal_mul, Complex.I_mul]
    simp
  have hF'_deriv : ∀ τ : ℝ, HasDerivAt F' (F'' τ) τ := fun τ ↦ by
    have h1 := Complex.imCLM.hasFDerivAt.comp_hasDerivAt τ
      (hasDerivAt_quadTau hLfc_cd hLfc_poly u u τ)
    have hmix : mixedCrossDeriv Lfc = L2fc := funext fun z ↦ mixedCrossDeriv_ofReal hLf_cd z
    rw [hmix] at h1
    have h2 := h1.const_mul (-(1 / (2 * π)))
    refine h2.congr_deriv ?_
    change -(1 / (2 * π)) * ((Complex.I / (2 * π)) * quadTau τ L2fc u u).im = F'' τ
    dsimp only [F'']
    have hrew : (Complex.I / (2 * π) : ℂ) = ((1 / (2 * π) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [hrew, mul_assoc, Complex.im_ofReal_mul, Complex.I_mul]
    simp; ring
  have hF'_half : F' (1 / 2) = 0 := by
    dsimp only [F']
    have him : (quadTau (1 / 2) Lfc u u).im = 0 := by
      obtain ⟨C, M, hC⟩ := hLfc_poly 0 (by norm_num)
      have hint : Integrable (fun z ↦ Lfc z * wignerTau (1 / 2) u u z) :=
        integrable_mul_wignerTau_of_poly (1 / 2) u u hLfc_cd.continuous.aestronglyMeasurable
          (C := C) (m := M) (fun z ↦ by simpa [norm_iteratedFDeriv_zero] using hC z)
      rw [quadTau_def, ← Complex.imCLM_apply, ← Complex.imCLM.integral_comp_comm hint]
      refine integral_eq_zero_of_ae (.of_forall fun z ↦ ?_)
      dsimp only
      rw [Complex.imCLM_apply]
      change ((Lf z : ℂ) * wignerTau (1 / 2) u u z).im = 0
      rw [Complex.im_ofReal_mul, im_wignerHalf_self, mul_zero]
    rw [him, mul_zero]
  have hF'_cont : Continuous F' :=
    Differentiable.continuous fun τ ↦ (hF'_deriv τ).differentiableAt
  have hF''_cont : Continuous F'' := by
    have hL2_cd : Continuous L2fc :=
      (Complex.ofRealCLM.contDiff.comp (contDiff_mixedCrossDeriv (m := 0) hLf_cd)).continuous
    have hL2_bd : ∃ C M, ∀ z, ‖L2fc z‖ ≤ C * (1 + ‖z‖) ^ M := by
      obtain ⟨C, M, hC⟩ := hLfc_poly 2 le_rfl
      refine ⟨n * max C 0, M, fun z ↦ ?_⟩
      have hmix : L2fc z = mixedCrossDeriv Lfc z := (mixedCrossDeriv_ofReal hLf_cd z).symm
      rw [hmix, mixedCrossDeriv]
      calc ‖∑ j : Fin n, coordinateDeriv [Fin.castAdd n j, Fin.natAdd n j] Lfc z‖
          ≤ ∑ j : Fin n, ‖coordinateDeriv [Fin.castAdd n j, Fin.natAdd n j] Lfc z‖ :=
            norm_sum_le _ _
        _ ≤ ∑ _j : Fin n, max C 0 * (1 + ‖z‖) ^ M :=
            Finset.sum_le_sum fun j _ ↦
              (norm_coordinateDeriv_le [Fin.castAdd n j, Fin.natAdd n j]
                (by simpa using hLfc_cd) z).trans
                ((hC z).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
        _ = n * max C 0 * (1 + ‖z‖) ^ M := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    obtain ⟨C, M, hC⟩ := hL2_bd
    have hq_cont : Continuous (fun τ ↦ quadTau τ L2fc u u) := by
      rw [continuous_iff_continuousAt]
      intro τ₀
      let R : ℝ := |τ₀| + 1
      let q : ℕ := (volume : Measure (CoordinateSpace (n + n))).integrablePower
      obtain ⟨B, hB0, hB⟩ := exists_one_add_norm_pow_mul_norm_wignerTau_le_uniform u u
        (by positivity : (0 : ℝ) ≤ R) (M + q)
      have hq_eq : (fun τ ↦ quadTau τ L2fc u u) = fun τ ↦ ∫ z, L2fc z * wignerTau τ u u z :=
        funext fun τ ↦ quadTau_def τ L2fc u u
      rw [hq_eq]
      exact continuousAt_of_dominated
        (bound := fun z ↦ (max C 0 * B) * (1 + ‖z‖) ^ (-(q : ℝ)))
        (Filter.Eventually.of_forall fun τ ↦
          (hL2_cd.mul (continuous_wignerTau τ u u)).aestronglyMeasurable)
        (Filter.eventually_of_mem
          (Icc_mem_nhds (a := -R) (b := R)
            (by linarith [neg_abs_le τ₀]) (by linarith [le_abs_self τ₀]))
          fun τ hτ ↦ .of_forall fun z ↦ by
            have hpos : (0 : ℝ) < (1 + ‖z‖) ^ (q : ℝ) := by positivity
            rw [Real.rpow_neg (by positivity), ← div_eq_mul_inv, le_div_iff₀ hpos,
              Real.rpow_natCast]
            calc ‖L2fc z * wignerTau τ u u z‖ * (1 + ‖z‖) ^ q
                = ‖L2fc z‖ * ‖wignerTau τ u u z‖ * (1 + ‖z‖) ^ q := by rw [norm_mul]
              _ ≤ (max C 0 * (1 + ‖z‖) ^ M) * ‖wignerTau τ u u z‖ *
                    (1 + ‖z‖) ^ q := by
                  gcongr
                  exact (hC z).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
                    (by positivity))
              _ = max C 0 * ((1 + ‖z‖) ^ (M + q) * ‖wignerTau τ u u z‖) := by
                  rw [pow_add]; ring
              _ ≤ max C 0 * B := mul_le_mul_of_nonneg_left (hB τ hτ z) (le_max_right _ _))
        ((Measure.integrable_pow_neg_integrablePower volume).const_mul (max C 0 * B))
        (.of_forall fun z ↦ Continuous.continuousAt (continuous_const.mul
          (Differentiable.continuous fun τ ↦ (hasDerivAt_wignerTau u u z τ).differentiableAt)))
    exact continuous_const.mul (Complex.continuous_re.comp hq_cont)
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (u := fun τ : ℝ ↦ 1 - τ) (u' := fun _ : ℝ ↦ (-1 : ℝ))
    (v := F') (v' := F'') (a := (1 / 2 : ℝ)) (b := 1)
    (continuous_const.sub continuous_id).continuousOn hF'_cont.continuousOn
    (fun τ _ ↦ by simpa using (hasDerivAt_id τ).const_sub (1 : ℝ))
    (fun τ _ ↦ hF'_deriv τ)
    intervalIntegrable_const (hF''_cont.intervalIntegrable _ _)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := F) (f' := F') (a := (1 / 2 : ℝ)) (b := 1)
    (fun τ _ ↦ hF_deriv τ) (hF'_cont.intervalIntegrable _ _)
  have hlhs : ∫ τ in (1 / 2 : ℝ)..1, (1 - τ) * F'' τ = F 1 - F (1 / 2) := by
    rw [hibp, hF'_half]
    simp only [sub_self, zero_mul, mul_zero, zero_sub, neg_one_mul,
      intervalIntegral.integral_neg, neg_neg, hftc]
  have hrhs : ∫ τ in (1 / 2 : ℝ)..1, (1 - τ) * F'' τ =
      -(1 / (2 * π) ^ 2) * ∫ τ in (1 / 2 : ℝ)..1,
        (1 - τ) * (quadTau τ L2fc u u).re := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun τ _ ↦ by dsimp only [F'']; ring
  exact hlhs.symm.trans hrhs

end WignerDeriv

end TauCeti.Symbol
