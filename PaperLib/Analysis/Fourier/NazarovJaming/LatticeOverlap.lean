module

public import TauCeti.Analysis.Fourier.LpSpace

import Mathlib.Analysis.Fourier.Inversion
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Matrix Shearing and Lattice-Overlap Averaging for Nazarov–Jaming

This module establishes the linear change-of-variables helpers and the lattice-overlap averaging
lemma used in the proof of the higher-dimensional Nazarov–Jaming uncertainty principle
(`PaperLib.Analysis.Fourier.NazarovJaming.MeasureProduct`).

Given any dimension `d ≥ 1`, measurable finite-measure set `B ⊆ ℝ^d`, and integrable nonnegative
weight `w : (Fin d → ℝ) → ℝ≥0∞`, averaging the lattice multiplicity
`#{k ∈ ℤ^d : ζ + ∑ j, k j • M j ∈ B}` over column-indexed matrices `M` in the small box
`PaperLib.shearBox d` around the identity (all satisfying `1/2 ≤ M.det ≤ 2`) yields a shear matrix
`M ∈ shearBox d` whose `w`-weighted average lattice multiplicity is at most
`1 + (shearDelta d)⁻¹ ^ d * volume B`.

## Main declarations

* `PaperLib.lintegral_comp_linearEquiv_volume`, `PaperLib.integral_comp_linearEquiv_volume`:
  Lebesgue and Bochner change of variables under linear equivalences on finite-dimensional spaces.
* `PaperLib.coeFn_fourierInv_toLp`, `PaperLib.norm_sq_Lp_eq_integral_measure`,
  `PaperLib.norm_sq_Lp_eq_integral`: `L²` Fourier inversion and norm-squared identities.
* `PaperLib.shearDelta`, `PaperLib.shearBox`, `PaperLib.det_bounds_of_mem_shearBox`:
  shear parameter, matrix box around the identity, and determinant bounds `1/2 ≤ det ≤ 2`.
* `PaperLib.exists_good_shear_matrix`: existence of a shear matrix in `shearBox d` bounding the
  `w`-weighted average lattice intersection count by `1 + (shearDelta d)⁻¹ ^ d * volume B`.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal FourierTransform InnerProductSpace SchwartzMap

namespace PaperLib

/-! ### Section 1: Elementary linear change-of-variables and Fourier helpers -/

section LinearChangeOfVar

/-- Lebesgue change of variables for a linear equivalence on a finite-dimensional real space. -/
lemma lintegral_comp_linearEquiv_volume {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
    [Measure.IsAddHaarMeasure (volume : Measure E)]
    (e : E ≃ₗ[ℝ] E) {g : E → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x : E, g (e x) = ENNReal.ofReal |(LinearMap.det (e : E →ₗ[ℝ] E))⁻¹| * ∫⁻ y : E, g y := by
  have hdet_ne : LinearMap.det (e : E →ₗ[ℝ] E) ≠ 0 := by
    intro h0
    have h1 : LinearMap.det (e.symm : E →ₗ[ℝ] E) * LinearMap.det (e : E →ₗ[ℝ] E) = 1 := by
      rw [← LinearMap.det_comp, LinearEquiv.comp_coe, LinearEquiv.self_trans_symm]
      exact LinearMap.det_id
    simp [h0] at h1
  have hf_meas : Measurable (e : E → E) := e.toLinearMap.continuous_of_finiteDimensional.measurable
  rw [← lintegral_map hg hf_meas,
    show Measure.map (e : E → E) volume = Measure.map (e : E →ₗ[ℝ] E) volume from rfl,
    Measure.map_linearMap_addHaar_eq_smul_addHaar volume hdet_ne,
    lintegral_smul_measure, smul_eq_mul]

/-- Bochner change of variables for a linear equivalence on a finite-dimensional real space. -/
lemma integral_comp_linearEquiv_volume {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
    [Measure.IsAddHaarMeasure (volume : Measure E)]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (e : E ≃ₗ[ℝ] E) (g : E → F) :
    ∫ x : E, g (e x) = |(LinearMap.det (e : E →ₗ[ℝ] E))⁻¹| • ∫ y : E, g y := by
  have hdet_ne : LinearMap.det (e : E →ₗ[ℝ] E) ≠ 0 := by
    intro h0
    have h1 : LinearMap.det (e.symm : E →ₗ[ℝ] E) * LinearMap.det (e : E →ₗ[ℝ] E) = 1 := by
      rw [← LinearMap.det_comp, LinearEquiv.comp_coe, LinearEquiv.self_trans_symm]
      exact LinearMap.det_id
    simp [h0] at h1
  let hcle : E ≃L[ℝ] E := e.toContinuousLinearEquiv
  have hemb : MeasurableEmbedding (e : E → E) := hcle.toHomeomorph.measurableEmbedding
  rw [← hemb.integral_map,
    show Measure.map (e : E → E) volume = Measure.map (e : E →ₗ[ℝ] E) volume from rfl,
    Measure.map_linearMap_addHaar_eq_smul_addHaar volume hdet_ne,
    integral_smul_measure, ENNReal.toReal_ofReal (abs_nonneg _)]

/-- On `L¹ ∩ L²`, the inverse `L²` Fourier transform agrees almost everywhere with the
Bochner inverse Fourier integral `𝓕⁻ h`. -/
lemma coeFn_fourierInv_toLp {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {h : E → ℂ} (hh : Integrable h) (hh₂ : MemLp h 2) :
    ⇑((Lp.fourierTransformₗᵢ E ℂ).symm (hh₂.toLp h)) =ᵐ[volume] 𝓕⁻ h := by
  refine Lp.ae_eq_of_toTemperedDistribution_apply_eq _
    hh.continuous_fourierInv.locallyIntegrable fun φ ↦ ?_
  change ((𝓕⁻ (hh₂.toLp h) : Lp ℂ 2 (volume : Measure E)) : 𝓢'(E, ℂ)) φ = _
  rw [← Lp.fourierInv_toTemperedDistribution_eq]
  exact Lp.fourierInv_toTemperedDistribution_apply (hh₂.toLp h) hh hh₂.coeFn_toLp φ

/-- The squared `L²` norm of `f : Lp F 2 μ` equals `∫ x, ‖f x‖ ^ 2 ∂μ` for any measure `μ`. -/
lemma norm_sq_Lp_eq_integral_measure {E F : Type*} [MeasurableSpace E] {μ : Measure E}
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] (f : Lp (α := E) F 2 μ) :
    ‖f‖ ^ 2 = ∫ x : E, ‖f x‖ ^ 2 ∂μ := by
  have hre : ‖f‖ ^ 2 = RCLike.re ⟪f, f⟫_ℂ := (inner_self_eq_norm_sq (𝕜 := ℂ) f).symm
  rw [hre, L2.inner_def, ← integral_re (L2.integrable_inner f f)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  exact inner_self_eq_norm_sq (𝕜 := ℂ) (f x)

/-- The squared `L²` norm of `f : Lp ℂ 2 volume` equals `∫ x, ‖f x‖ ^ 2`. -/
lemma norm_sq_Lp_eq_integral {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (f : Lp (α := E) ℂ 2 volume) :
    ‖f‖ ^ 2 = ∫ x : E, ‖f x‖ ^ 2 :=
  norm_sq_Lp_eq_integral_measure f

end LinearChangeOfVar

/-! ### Section 2: Shear box, determinant bounds, and lattice-overlap averaging -/

section LatticeOverlap

/-- The shear half-width `δ(d) = 1 / (8 d · d!)` for dimension `d`. -/
def shearDelta (d : ℕ) : ℝ :=
  1 / (8 * (d : ℝ) * (Nat.factorial d : ℝ))

lemma shearDelta_pos {d : ℕ} (hd : 0 < d) : 0 < shearDelta d := by
  unfold shearDelta
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hfac_pos : (0 : ℝ) < (Nat.factorial d : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos d)
  positivity

lemma mul_shearDelta_le {d : ℕ} (hd : 0 < d) :
    (d : ℝ) * shearDelta d ≤ 1 / 8 := by
  unfold shearDelta
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hfac_ge : (1 : ℝ) ≤ (Nat.factorial d : ℝ) := by
    exact_mod_cast Nat.factorial_pos d
  have hfac_pos : (0 : ℝ) < (Nat.factorial d : ℝ) := by linarith
  have heq : (d : ℝ) * (1 / (8 * (d : ℝ) * (Nat.factorial d : ℝ))) =
      1 / (8 * (Nat.factorial d : ℝ)) := by
    field_simp
  rw [heq, div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith

/-- Column-indexed box around the identity matrix: `M j` is the `j`-th column of `Mᵀ`,
satisfying `|M j i - δ_{i j}| ≤ shearDelta d` for all `i, j : Fin d`. -/
def shearBox (d : ℕ) : Set (Fin d → Fin d → ℝ) :=
  Set.pi Set.univ fun j : Fin d ↦
    Set.pi Set.univ fun i : Fin d ↦
      Set.Icc ((if i = j then (1 : ℝ) else 0) - shearDelta d)
        ((if i = j then (1 : ℝ) else 0) + shearDelta d)

lemma measurableSet_shearBox (d : ℕ) : MeasurableSet (shearBox d) :=
  MeasurableSet.univ_pi fun _ ↦ MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc

private lemma volume_shearBox (d : ℕ) :
    volume (shearBox d) = (ENNReal.ofReal (2 * shearDelta d)) ^ (d * d) := by
  have hcol : ∀ j : Fin d,
      volume (Set.pi Set.univ fun i : Fin d ↦
        Set.Icc ((if i = j then (1 : ℝ) else 0) - shearDelta d)
          ((if i = j then (1 : ℝ) else 0) + shearDelta d)) =
        (ENNReal.ofReal (2 * shearDelta d)) ^ d := by
    intro j
    rw [MeasureTheory.volume_pi, Measure.pi_pi]
    have hterm : ∀ i : Fin d,
        volume (Set.Icc ((if i = j then (1 : ℝ) else 0) - shearDelta d)
          ((if i = j then (1 : ℝ) else 0) + shearDelta d)) =
          ENNReal.ofReal (2 * shearDelta d) := by
      intro i
      rw [Real.volume_Icc]
      congr 1; ring
    simp [hterm]
  unfold shearBox
  rw [MeasureTheory.volume_pi, Measure.pi_pi]
  have hprod : (∏ j : Fin d,
      volume (Set.pi Set.univ fun i : Fin d ↦
        Set.Icc ((if i = j then (1 : ℝ) else 0) - shearDelta d)
          ((if i = j then (1 : ℝ) else 0) + shearDelta d))) =
      ∏ _j : Fin d, (ENNReal.ofReal (2 * shearDelta d)) ^ d :=
    Finset.prod_congr rfl fun j _ ↦ hcol j
  rw [hprod, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul]

lemma mem_shearBox_iff {d : ℕ} {M : Fin d → Fin d → ℝ} :
    M ∈ shearBox d ↔ ∀ i j : Fin d,
      |M j i - (if i = j then (1 : ℝ) else 0)| ≤ shearDelta d := by
  constructor
  · intro hM i j
    have hij := hM j trivial i trivial
    rw [Set.mem_Icc] at hij
    exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  · intro h j _ i _
    have hij := abs_sub_le_iff.mp (h i j)
    exact ⟨by linarith, by linarith⟩

/-- Elementary bound `exp x ≤ 1 + 2 x` for `0 ≤ x ≤ 1 / 8`. -/
private lemma exp_le_one_add_two_mul {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 8) :
    Real.exp x ≤ 1 + 2 * x := by
  have h1 := Real.exp_bound (x := x) (n := 2) (by rw [abs_of_nonneg hx0]; linarith) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, Nat.factorial_zero,
    Nat.cast_one, div_one, zero_add, pow_one, Nat.factorial_one, Nat.factorial_two,
    Nat.cast_ofNat] at h1
  have h2 := (abs_sub_le_iff.mp h1).1
  rw [abs_of_nonneg hx0] at h2
  norm_num at h2
  have hsq : x ^ 2 ≤ (1 / 8) * x := by nlinarith
  nlinarith

/-- Every matrix `M ∈ shearBox d` (`d ≥ 1`) satisfies `1 / 2 ≤ M.det ≤ 2`. -/
lemma det_bounds_of_mem_shearBox {d : ℕ} (hd : 0 < d) {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M ∈ shearBox d) :
    1 / 2 ≤ M.det ∧ M.det ≤ 2 := by
  have hδ_pos : 0 < shearDelta d := shearDelta_pos hd
  have hdδ : (d : ℝ) * shearDelta d ≤ 1 / 8 := mul_shearDelta_le hd
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hδ_le : shearDelta d ≤ 1 / 8 := by nlinarith
  have hM' : ∀ i j : Fin d, |M j i - (if i = j then (1 : ℝ) else 0)| ≤ shearDelta d :=
    mem_shearBox_iff.mp hM
  have h1p_pow : (1 + shearDelta d) ^ d ≤ 2 := by
    have hexp : (1 + shearDelta d) ^ d ≤ Real.exp ((d : ℝ) * shearDelta d) := by
      have h1 : 1 + shearDelta d ≤ Real.exp (shearDelta d) := by
        linarith [Real.add_one_le_exp (shearDelta d)]
      calc
        (1 + shearDelta d) ^ d ≤ (Real.exp (shearDelta d)) ^ d :=
          pow_le_pow_left₀ (by linarith) h1 d
        _ = Real.exp ((d : ℝ) * shearDelta d) := by rw [← Real.exp_natCast_mul]
    have hlin := exp_le_one_add_two_mul (by positivity) hdδ
    linarith
  have h1p_le_2 : ∀ k ≤ d, (1 + shearDelta d) ^ k ≤ 2 := by
    intro k hk
    exact (pow_le_pow_right₀ (by linarith) hk).trans h1p_pow
  -- Bound diagonal product |∏ M i i - 1| ≤ 1/4
  have hdiag_diff : |∏ i : Fin d, M i i - 1| ≤ 1 / 4 := by
    have hlb : 1 - (d : ℝ) * shearDelta d ≤ ∏ i : Fin d, M i i := by
      have hterm : ∀ i : Fin d, 1 - shearDelta d ≤ M i i := by
        intro i
        have := (abs_sub_le_iff.mp (hM' i i)).2
        simp only [ite_true] at this
        linarith
      have hnn : 0 ≤ 1 - shearDelta d := by linarith
      have hpow : (1 - shearDelta d) ^ d ≤ ∏ i : Fin d, M i i := by
        calc
          (1 - shearDelta d) ^ d = ∏ _i : Fin d, (1 - shearDelta d) := by simp
          _ ≤ ∏ i : Fin d, M i i := by
            gcongr with i _
            exact hterm i
      have hbern : 1 - (d : ℝ) * shearDelta d ≤ (1 - shearDelta d) ^ d := by
        have h1 := one_add_mul_le_pow (a := -shearDelta d) (by linarith) d
        have hrew : (1 + -shearDelta d) ^ d = (1 - shearDelta d) ^ d := by ring
        linarith
      exact hbern.trans hpow
    have hub : ∏ i : Fin d, M i i ≤ 1 + 2 * (d : ℝ) * shearDelta d := by
      have hterm : ∀ i : Fin d, M i i ≤ 1 + shearDelta d := by
        intro i
        have := (abs_sub_le_iff.mp (hM' i i)).1
        simp only [ite_true] at this
        linarith
      have hnn : ∀ i : Fin d, 0 ≤ M i i := by
        intro i
        have := (abs_sub_le_iff.mp (hM' i i)).2
        simp only [ite_true] at this
        linarith
      have hpow : ∏ i : Fin d, M i i ≤ (1 + shearDelta d) ^ d := by
        calc
          ∏ i : Fin d, M i i ≤ ∏ _i : Fin d, (1 + shearDelta d) := by
            gcongr with i _
            · exact fun j _ ↦ hnn j
            · exact hterm i
          _ = (1 + shearDelta d) ^ d := by simp
      have hexp : (1 + shearDelta d) ^ d ≤ Real.exp ((d : ℝ) * shearDelta d) := by
        have h1 : 1 + shearDelta d ≤ Real.exp (shearDelta d) := by
          linarith [Real.add_one_le_exp (shearDelta d)]
        calc
          (1 + shearDelta d) ^ d ≤ (Real.exp (shearDelta d)) ^ d :=
            pow_le_pow_left₀ (by linarith) h1 d
          _ = Real.exp ((d : ℝ) * shearDelta d) := by rw [← Real.exp_natCast_mul]
      have hlin := exp_le_one_add_two_mul (by positivity) hdδ
      linarith
    exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  -- Bound each off-diagonal permutation term
  have hoff_term : ∀ σ : Equiv.Perm (Fin d), σ ≠ 1 →
      |((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin d, M (σ i) i| ≤ 2 * shearDelta d := by
    intro σ hσ
    have hsign : |((Equiv.Perm.sign σ : ℤ) : ℝ)| = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    rw [abs_mul, hsign, one_mul, Finset.abs_prod]
    have hex : ∃ i₀ : Fin d, σ i₀ ≠ i₀ := by
      by_contra hall
      push Not at hall
      exact hσ (Equiv.ext hall)
    obtain ⟨i₀, hi₀⟩ := hex
    have hbound_all : ∀ i : Fin d, |M (σ i) i| ≤ 1 + shearDelta d := by
      intro i
      have h1 := hM' i (σ i)
      split_ifs at h1 with h
      · have hle := abs_sub_le_iff.mp h1
        rw [abs_le]; constructor <;> linarith
      · rw [sub_zero] at h1
        linarith
    have hbound_i0 : |M (σ i₀) i₀| ≤ shearDelta d := by
      have h1 := hM' i₀ (σ i₀)
      have hne : i₀ ≠ σ i₀ := hi₀.symm
      simpa [hne] using h1
    rw [← Finset.mul_prod_erase Finset.univ (fun i ↦ |M (σ i) i|) (Finset.mem_univ i₀)]
    have hprod_rest : ∏ i ∈ Finset.univ.erase i₀, |M (σ i) i| ≤ 2 := by
      calc
        ∏ i ∈ Finset.univ.erase i₀, |M (σ i) i|
          ≤ ∏ _i ∈ Finset.univ.erase i₀, (1 + shearDelta d) := by
            gcongr with i _
            exact hbound_all i
        _ = (1 + shearDelta d) ^ (Finset.univ.erase i₀).card := by simp
        _ ≤ 2 := h1p_le_2 _ (by
            have h1 : (Finset.univ.erase i₀).card ≤ (Finset.univ : Finset (Fin d)).card :=
              Finset.card_le_card (Finset.erase_subset _ _)
            simp)
    have hrest_nn : 0 ≤ ∏ i ∈ Finset.univ.erase i₀, |M (σ i) i| :=
      Finset.prod_nonneg fun _ _ ↦ abs_nonneg _
    nlinarith
  -- Sum over all permutations using Matrix.det_apply
  rw [Matrix.det_apply]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : Equiv.Perm (Fin d)))]
  simp only [Equiv.Perm.sign_one, one_smul, Equiv.Perm.coe_one, id_eq]
  have hoff_sum :
      |∑ σ ∈ Finset.univ.erase (1 : Equiv.Perm (Fin d)),
          ((Equiv.Perm.sign σ : ℤ) : ℝ) • ∏ i : Fin d, M (σ i) i| ≤ 1 / 4 := by
    calc
      |∑ σ ∈ Finset.univ.erase (1 : Equiv.Perm (Fin d)),
          ((Equiv.Perm.sign σ : ℤ) : ℝ) • ∏ i : Fin d, M (σ i) i|
        ≤ ∑ σ ∈ Finset.univ.erase (1 : Equiv.Perm (Fin d)),
            |((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin d, M (σ i) i| := by
          simpa [zsmul_eq_mul] using Finset.abs_sum_le_sum_abs
            (fun σ : Equiv.Perm (Fin d) ↦ ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin d, M (σ i) i)
            (Finset.univ.erase 1)
      _ ≤ ∑ _σ ∈ Finset.univ.erase (1 : Equiv.Perm (Fin d)), (2 * shearDelta d) :=
          Finset.sum_le_sum fun σ hσ ↦ hoff_term σ (Finset.ne_of_mem_erase hσ)
      _ = ((Finset.univ.erase (1 : Equiv.Perm (Fin d))).card : ℝ) * (2 * shearDelta d) := by
          simp
      _ ≤ (Nat.factorial d : ℝ) * (2 * shearDelta d) := by
          have hcard : (Finset.univ.erase (1 : Equiv.Perm (Fin d))).card ≤ Nat.factorial d := by
            have h1 : (Finset.univ.erase (1 : Equiv.Perm (Fin d))).card ≤
                Fintype.card (Equiv.Perm (Fin d)) := Finset.card_le_univ _
            rw [Fintype.card_perm, Fintype.card_fin] at h1
            exact h1
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
      _ ≤ 1 / 4 := by
          unfold shearDelta
          have hfac_ne : (Nat.factorial d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)
          have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
          have heq : (Nat.factorial d : ℝ) * (2 * (1 / (8 * (d : ℝ) * (Nat.factorial d : ℝ)))) =
              1 / (4 * (d : ℝ)) := by
            field_simp
            ring
          rw [heq, div_le_div_iff₀ (by positivity) (by norm_num)]
          linarith
  have hd_le := abs_sub_le_iff.mp hdiag_diff
  have ho_le := abs_le.mp hoff_sum
  have h1 : (1 : ℝ) - 1 / 4 ≤ ∏ i : Fin d, M i i := by linarith
  have h2 : ∏ i : Fin d, M i i ≤ 1 + 1 / 4 := by linarith
  have h3 : -(1 / 4 : ℝ) ≤ ∑ σ ∈ Finset.univ.erase (1 : Equiv.Perm (Fin d)),
      ((Equiv.Perm.sign σ : ℤ) : ℝ) • ∏ i : Fin d, M (σ i) i := ho_le.1
  have h4 : ∑ σ ∈ Finset.univ.erase (1 : Equiv.Perm (Fin d)),
      ((Equiv.Perm.sign σ : ℤ) : ℝ) • ∏ i : Fin d, M (σ i) i ≤ 1 / 4 := ho_le.2
  have hsmul_eq :
      (∑ σ ∈ Finset.univ.erase (1 : Equiv.Perm (Fin d)),
          Equiv.Perm.sign σ • ∏ i : Fin d, M (σ i) i) =
      ∑ σ ∈ Finset.univ.erase (1 : Equiv.Perm (Fin d)),
          ((Equiv.Perm.sign σ : ℤ) : ℝ) • ∏ i : Fin d, M (σ i) i := by
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  rw [hsmul_eq]
  constructor <;> linarith

/-- Geometric covering lemma: for fixed `ζ, y : Fin d → ℝ` (`d ≥ 1`), summing `‖k‖_∞⁻ᵈ` over all
nonzero `k ∈ ℤ^d` with `‖y - ζ - k‖_∞ ≤ (1/8) ‖k‖_∞` is bounded uniformly by `2^d`. -/
private lemma sum_inv_infNorm_pow_le {d : ℕ} (hd : 0 < d) (ζ y : Fin d → ℝ) :
    (∑' k : Fin d → ℤ,
      if k ≠ 0 ∧ ∀ i : Fin d, |y i - ζ i - (k i : ℝ)| ≤
          (1 / 8 : ℝ) * ((Finset.univ.sup fun j : Fin d ↦ (k j).natAbs : ℕ) : ℝ) then
        ENNReal.ofReal ((((Finset.univ.sup fun j : Fin d ↦ (k j).natAbs : ℕ) : ℝ) ^ d)⁻¹)
      else 0) ≤ ENNReal.ofReal ((2 : ℝ) ^ d) := by
  classical
  let K : (Fin d → ℤ) → ℕ := fun k ↦ Finset.univ.sup fun j : Fin d ↦ (k j).natAbs
  let r : ℝ := (Finset.univ.sup' ⟨⟨0, hd⟩, Finset.mem_univ _⟩ fun i : Fin d ↦ |y i - ζ i|)
  have hr_ge : ∀ i : Fin d, |y i - ζ i| ≤ r := fun i ↦
    Finset.le_sup' (f := fun i : Fin d ↦ |y i - ζ i|) (Finset.mem_univ i)
  have hvalid : ∀ k : Fin d → ℤ,
      k ≠ 0 → (∀ i : Fin d, |y i - ζ i - (k i : ℝ)| ≤ (1 / 8 : ℝ) * (K k : ℝ)) →
      (1 : ℝ) ≤ (K k : ℝ) ∧ (7 / 8 : ℝ) * (K k : ℝ) ≤ r ∧ r ≤ (9 / 8 : ℝ) * (K k : ℝ) ∧
      ∀ i : Fin d, |(k i : ℝ) - (y i - ζ i)| ≤ (1 / 7 : ℝ) * r := by
    intro k hk hclose
    have hK_ge1 : 1 ≤ K k := by
      have hex : ∃ j : Fin d, k j ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hk (funext hall)
      obtain ⟨j, hj⟩ := hex
      have h1 : 1 ≤ (k j).natAbs := Int.natAbs_pos.mpr hj
      exact h1.trans (Finset.le_sup (f := fun j : Fin d ↦ (k j).natAbs) (Finset.mem_univ j))
    have hK_real : (1 : ℝ) ≤ (K k : ℝ) := by exact_mod_cast hK_ge1
    obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_sup Finset.univ
      ⟨⟨0, hd⟩, Finset.mem_univ _⟩ (fun j : Fin d ↦ (k j).natAbs)
    have hK_eq : (K k : ℝ) = |(k j₀ : ℝ)| := by
      have : K k = (k j₀).natAbs := hj₀
      rw [this, ← Int.cast_natCast, ← Int.abs_eq_natAbs, Int.cast_abs]
    have hlb : (7 / 8 : ℝ) * (K k : ℝ) ≤ r := by
      have h1 := hclose j₀
      have h2 := hr_ge j₀
      have h3 : |(k j₀ : ℝ)| - |y j₀ - ζ j₀| ≤ |y j₀ - ζ j₀ - (k j₀ : ℝ)| := by
        have htri := abs_sub_abs_le_abs_sub (k j₀ : ℝ) (y j₀ - ζ j₀)
        rw [abs_sub_comm (k j₀ : ℝ) (y j₀ - ζ j₀)] at htri
        exact htri
      linarith
    have hub : r ≤ (9 / 8 : ℝ) * (K k : ℝ) := by
      refine Finset.sup'_le _ _ fun i _ ↦ ?_
      have h1 := hclose i
      have h2 : |(k i : ℝ)| ≤ (K k : ℝ) := by
        have hle : (k i).natAbs ≤ K k :=
          Finset.le_sup (f := fun j : Fin d ↦ (k j).natAbs) (Finset.mem_univ i)
        rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
        exact_mod_cast hle
      have h3 : |y i - ζ i| - |(k i : ℝ)| ≤ |y i - ζ i - (k i : ℝ)| :=
        abs_sub_abs_le_abs_sub _ _
      linarith
    refine ⟨hK_real, hlb, hub, fun i ↦ ?_⟩
    have h1 := hclose i
    rw [abs_sub_comm] at h1
    linarith
  let lo : Fin d → ℤ := fun i ↦ ⌈(y i - ζ i) - (1 / 7 : ℝ) * r⌉
  let hi : Fin d → ℤ := fun i ↦ ⌊(y i - ζ i) + (1 / 7 : ℝ) * r⌋
  let box : Finset (Fin d → ℤ) := Fintype.piFinset fun i : Fin d ↦ Finset.Icc (lo i) (hi i)
  have hmem_box : ∀ k : Fin d → ℤ,
      (k ≠ 0 ∧ ∀ i : Fin d, |y i - ζ i - (k i : ℝ)| ≤ (1 / 8 : ℝ) * (K k : ℝ)) → k ∈ box := by
    intro k ⟨hk, hclose⟩
    have ⟨_, _, _, hcoord⟩ := hvalid k hk hclose
    rw [Fintype.mem_piFinset]
    intro i
    rw [Finset.mem_Icc]
    have hi_le := abs_sub_le_iff.mp (hcoord i)
    exact ⟨Int.ceil_le.mpr (by linarith), Int.le_floor.mpr (by linarith)⟩
  rw [tsum_eq_sum (s := box) (fun k hk ↦ by
    exact ite_eq_right_iff.mpr fun h ↦ (hk (hmem_box k h)).elim)]
  by_cases hvalid_exists : ∃ k ∈ box,
      k ≠ 0 ∧ ∀ i : Fin d, |y i - ζ i - (k i : ℝ)| ≤ (1 / 8 : ℝ) * (K k : ℝ)
  · obtain ⟨k₀, _, hk₀, hcl₀⟩ := hvalid_exists
    have ⟨hK₀_ge1, hlb₀, _, _⟩ := hvalid k₀ hk₀ hcl₀
    have hr_ge78 : (7 / 8 : ℝ) ≤ r := by linarith
    have hr_pos : 0 < r := by linarith
    have hterm_le : ∀ k ∈ box,
        (if k ≠ 0 ∧ ∀ i : Fin d, |y i - ζ i - (k i : ℝ)| ≤ (1 / 8 : ℝ) * (K k : ℝ) then
          ENNReal.ofReal ((((K k : ℝ) ^ d)⁻¹))
        else 0) ≤ ENNReal.ofReal (((9 / 8 : ℝ) / r) ^ d) := by
      intro k _
      split_ifs with h
      · refine ENNReal.ofReal_le_ofReal ?_
        have ⟨hK1, _, hub, _⟩ := hvalid k h.1 h.2
        rw [← inv_pow]
        refine pow_le_pow_left₀ (by positivity) ?_ d
        rw [inv_le_comm₀ (by linarith) (by positivity), inv_div]
        linarith
      · exact zero_le
    have hcard_coord : ∀ i : Fin d, ((Finset.Icc (lo i) (hi i)).card : ℝ) ≤ (10 / 7 : ℝ) * r := by
      intro i
      by_cases hle : lo i ≤ hi i
      · rw [Int.card_Icc]
        have h1 : ((hi i + 1 - lo i).toNat : ℝ) = (hi i : ℝ) + 1 - (lo i : ℝ) := by
          have hnn : 0 ≤ hi i + 1 - lo i := by omega
          exact_mod_cast Int.toNat_of_nonneg hnn
        rw [h1]
        have hlo : (y i - ζ i) - (1 / 7 : ℝ) * r ≤ (lo i : ℝ) := Int.le_ceil _
        have hhi : (hi i : ℝ) ≤ (y i - ζ i) + (1 / 7 : ℝ) * r := Int.floor_le _
        linarith
      · have hemp : Finset.Icc (lo i) (hi i) = ∅ := Finset.Icc_eq_empty hle
        rw [hemp, Finset.card_empty, Nat.cast_zero]
        positivity
    have hcard_box : (box.card : ℝ) ≤ ((10 / 7 : ℝ) * r) ^ d := by
      have hprod : box.card = ∏ i : Fin d, (Finset.Icc (lo i) (hi i)).card :=
        Fintype.card_piFinset _
      rw [hprod, Nat.cast_prod]
      calc
        ∏ i : Fin d, ((Finset.Icc (lo i) (hi i)).card : ℝ)
          ≤ ∏ _i : Fin d, ((10 / 7 : ℝ) * r) := by
            gcongr with i _
            exact hcard_coord i
        _ = ((10 / 7 : ℝ) * r) ^ d := by simp
    calc
      ∑ k ∈ box, (if k ≠ 0 ∧ ∀ i : Fin d, |y i - ζ i - (k i : ℝ)| ≤ (1 / 8 : ℝ) * (K k : ℝ) then
            ENNReal.ofReal ((((K k : ℝ) ^ d)⁻¹)) else 0)
        ≤ ∑ _k ∈ box, ENNReal.ofReal (((9 / 8 : ℝ) / r) ^ d) := Finset.sum_le_sum hterm_le
      _ = (box.card : ℝ≥0∞) * ENNReal.ofReal (((9 / 8 : ℝ) / r) ^ d) := by simp
      _ = ENNReal.ofReal ((box.card : ℝ) * ((9 / 8 : ℝ) / r) ^ d) := by
          rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
      _ ≤ ENNReal.ofReal ((2 : ℝ) ^ d) := by
          refine ENNReal.ofReal_le_ofReal ?_
          calc
            (box.card : ℝ) * ((9 / 8 : ℝ) / r) ^ d
              ≤ ((10 / 7 : ℝ) * r) ^ d * ((9 / 8 : ℝ) / r) ^ d :=
                mul_le_mul_of_nonneg_right hcard_box (by positivity)
            _ = (((10 / 7 : ℝ) * r) * ((9 / 8 : ℝ) / r)) ^ d := (mul_pow _ _ d).symm
            _ = (45 / 28 : ℝ) ^ d := by
                congr 1; field_simp; ring
            _ ≤ (2 : ℝ) ^ d := pow_le_pow_left₀ (by norm_num) (by norm_num) d
  · push Not at hvalid_exists
    have hzero : ∀ k ∈ box,
        (if k ≠ 0 ∧ ∀ i : Fin d, |y i - ζ i - (k i : ℝ)| ≤ (1 / 8 : ℝ) * (K k : ℝ) then
          ENNReal.ofReal ((((K k : ℝ) ^ d)⁻¹)) else 0) = 0 := by
      intro k hk
      exact ite_eq_right_iff.mpr fun ⟨h1, h2⟩ ↦ by
        obtain ⟨i, hi⟩ := hvalid_exists k hk h1
        exact (not_le.mpr hi (h2 i)).elim
    rw [Finset.sum_eq_zero hzero]
    exact zero_le

/-- Column-integration bound for a single nonzero integer vector `k`: integrating
`1_B(ζ + ∑_j k_j M_j)` over `M ∈ shearBox d`. -/
private lemma lintegral_shearBox_single_k {d : ℕ} (hd : 0 < d) {B : Set (Fin d → ℝ)}
    (hB_meas : MeasurableSet B) (ζ : Fin d → ℝ) {k : Fin d → ℤ} (hk : k ≠ 0) :
    ∫⁻ M in shearBox d, B.indicator (fun _ ↦ (1 : ℝ≥0∞)) (ζ + ∑ j : Fin d, (k j : ℝ) • M j) ≤
      (ENNReal.ofReal (2 * shearDelta d)) ^ (d * (d - 1)) *
        ENNReal.ofReal ((((Finset.univ.sup fun j : Fin d ↦ (k j).natAbs : ℕ) : ℝ) ^ d)⁻¹) *
        volume (B ∩ {y : Fin d → ℝ | ∀ i : Fin d,
          |y i - ζ i - (k i : ℝ)| ≤
            (1 / 8 : ℝ) * ((Finset.univ.sup fun j : Fin d ↦ (k j).natAbs : ℕ) : ℝ)}) := by
  classical
  let K : ℕ := Finset.univ.sup fun j : Fin d ↦ (k j).natAbs
  obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_sup Finset.univ
    ⟨⟨0, hd⟩, Finset.mem_univ _⟩ (fun j : Fin d ↦ (k j).natAbs)
  have hK_eq : K = (k j₀).natAbs := hj₀
  have hK_pos : 0 < K := by
    have hex : ∃ j : Fin d, k j ≠ 0 := by
      by_contra hall; push Not at hall; exact hk (funext hall)
    obtain ⟨j, hj⟩ := hex
    exact lt_of_lt_of_le (Int.natAbs_pos.mpr hj)
      (Finset.le_sup (f := fun j : Fin d ↦ (k j).natAbs) (Finset.mem_univ j))
  have hkj0_ne : (k j₀ : ℝ) ≠ 0 := by
    have : k j₀ ≠ 0 := Int.natAbs_pos.mp (hK_eq ▸ hK_pos)
    exact_mod_cast this
  have hkj0_abs : |(k j₀ : ℝ)| = (K : ℝ) := by
    rw [hK_eq, ← Int.cast_natCast, ← Int.abs_eq_natAbs, Int.cast_abs]
  -- Split Fin d into {j₀} and {j | j ≠ j₀}
  let p : Fin d → Prop := fun j ↦ j = j₀
  let eqv := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin d ↦ (Fin d → ℝ)) p
  have hmp : MeasurePreserving eqv volume (volume.prod volume) := by
    convert measurePreserving_piEquivPiSubtypeProd
      (fun _ : Fin d ↦ (volume : Measure (Fin d → ℝ))) p
    rw [MeasureTheory.volume_pi]
    congr!
  let Cbox : Fin d → Set (Fin d → ℝ) := fun j ↦
    Set.pi Set.univ fun i : Fin d ↦
      Set.Icc ((if i = j then (1 : ℝ) else 0) - shearDelta d)
        ((if i = j then (1 : ℝ) else 0) + shearDelta d)
  let S1 : Set ({j : Fin d // p j} → Fin d → ℝ) := Set.pi Set.univ fun j ↦ Cbox j.val
  let S2 : Set ({j : Fin d // ¬ p j} → Fin d → ℝ) := Set.pi Set.univ fun j ↦ Cbox j.val
  have hS1_meas : MeasurableSet S1 :=
    MeasurableSet.univ_pi fun _ ↦ MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
  have hS2_meas : MeasurableSet S2 :=
    MeasurableSet.univ_pi fun _ ↦ MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
  have hpre_box : shearBox d = eqv ⁻¹' (S1 ×ˢ S2) := by
    ext M
    simp only [shearBox, Set.mem_preimage, Set.mem_prod, S1, S2, Cbox, Set.mem_univ_pi]
    constructor
    · intro hM
      exact ⟨fun j ↦ hM j.val, fun j ↦ hM j.val⟩
    · intro ⟨h1, h2⟩ j
      by_cases hj : p j
      · exact h1 ⟨j, hj⟩
      · exact h2 ⟨j, hj⟩
  -- Measurable target set B_k
  let Bk : Set (Fin d → ℝ) :=
    B ∩ {y : Fin d → ℝ | ∀ i : Fin d, |y i - ζ i - (k i : ℝ)| ≤ (1 / 8 : ℝ) * (K : ℝ)}
  have hBk_meas : MeasurableSet Bk := by
    refine hB_meas.inter ?_
    have hset : {y : Fin d → ℝ | ∀ i : Fin d, |y i - ζ i - (k i : ℝ)| ≤ (1 / 8 : ℝ) * (K : ℝ)} =
        ⋂ i : Fin d, {y : Fin d → ℝ | |y i - ζ i - (k i : ℝ)| ≤ (1 / 8 : ℝ) * (K : ℝ)} := by
      ext y; simp
    rw [hset]
    exact MeasurableSet.iInter fun i ↦
      measurableSet_le (by fun_prop) measurable_const
  -- For any M ∈ shearBox d, ζ + ∑ k_j M_j ∈ B → ζ + ∑ k_j M_j ∈ Bk
  have hclose_box : ∀ M ∈ shearBox d,
      ∀ i : Fin d, |(ζ + ∑ j : Fin d, (k j : ℝ) • M j) i - ζ i - (k i : ℝ)| ≤
        (1 / 8 : ℝ) * (K : ℝ) := by
    intro M hM i
    have hM' := mem_shearBox_iff.mp hM
    have hdiff : (ζ + ∑ j : Fin d, (k j : ℝ) • M j) i - ζ i - (k i : ℝ) =
        ∑ j : Fin d, (k j : ℝ) * (M j i - (if i = j then (1 : ℝ) else 0)) := by
      simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, add_sub_cancel_left]
      have hki : (k i : ℝ) = ∑ j : Fin d, (k j : ℝ) * (if i = j then (1 : ℝ) else 0) := by
        simp [mul_ite]
      rw [hki, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [hdiff]
    calc
      |∑ j : Fin d, (k j : ℝ) * (M j i - (if i = j then (1 : ℝ) else 0))|
        ≤ ∑ j : Fin d, |(k j : ℝ) * (M j i - (if i = j then (1 : ℝ) else 0))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin d, ((K : ℝ) * shearDelta d) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [abs_mul]
          have hkj : |(k j : ℝ)| ≤ (K : ℝ) := by
            have hle : (k j).natAbs ≤ K :=
              Finset.le_sup (f := fun j : Fin d ↦ (k j).natAbs) (Finset.mem_univ j)
            rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
            exact_mod_cast hle
          exact mul_le_mul hkj (hM' i j) (abs_nonneg _) (Nat.cast_nonneg _)
      _ = ((d : ℝ) * shearDelta d) * (K : ℝ) := by simp [mul_comm, mul_assoc]
      _ ≤ (1 / 8 : ℝ) * (K : ℝ) :=
          mul_le_mul_of_nonneg_right (mul_shearDelta_le hd) (Nat.cast_nonneg _)
  -- Replace B by Bk inside shearBox d
  have hle_Bk :
      ∫⁻ M in shearBox d, B.indicator (fun _ ↦ (1 : ℝ≥0∞)) (ζ + ∑ j : Fin d, (k j : ℝ) • M j) ≤
      ∫⁻ M in shearBox d, Bk.indicator (fun _ ↦ (1 : ℝ≥0∞)) (ζ + ∑ j : Fin d, (k j : ℝ) • M j) := by
    refine setLIntegral_mono' (measurableSet_shearBox d) fun M hM ↦ ?_
    by_cases hmem : (ζ + ∑ j : Fin d, (k j : ℝ) • M j) ∈ B
    · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem (Set.mem_inter hmem (hclose_box M hM))]
    · rw [Set.indicator_of_notMem hmem]; exact zero_le
  refine hle_Bk.trans ?_
  rw [← lintegral_indicator (measurableSet_shearBox d)]
  have hcomp_eq :
      ∫⁻ M, (shearBox d).indicator (fun M ↦
        Bk.indicator (fun _ ↦ (1 : ℝ≥0∞)) (ζ + ∑ j : Fin d, (k j : ℝ) • M j)) M =
      ∫⁻ q₂ : ({j : Fin d // ¬ p j} → Fin d → ℝ) in S2,
        ∫⁻ q₁ : ({j : Fin d // p j} → Fin d → ℝ) in S1,
          Bk.indicator (fun _ ↦ (1 : ℝ≥0∞))
            (ζ + ∑ j : Fin d, (k j : ℝ) • (eqv.symm (q₁, q₂)) j) := by
    have hmeas_q : Measurable (fun q : ({j : Fin d // p j} → Fin d → ℝ) ×
        ({j : Fin d // ¬ p j} → Fin d → ℝ) ↦
        (S1 ×ˢ S2).indicator (fun q ↦
          Bk.indicator (fun _ ↦ (1 : ℝ≥0∞)) (ζ + ∑ j : Fin d, (k j : ℝ) • (eqv.symm q) j)) q) := by
      refine ((measurable_const.indicator hBk_meas).comp ?_).indicator (hS1_meas.prod hS2_meas)
      exact measurable_const.add (Finset.measurable_sum Finset.univ fun j _ ↦
        ((measurable_pi_apply j).comp eqv.symm.measurable).const_smul (k j : ℝ))
    have hstep1 :
        ∫⁻ M, (shearBox d).indicator (fun M ↦
          Bk.indicator (fun _ ↦ (1 : ℝ≥0∞)) (ζ + ∑ j : Fin d, (k j : ℝ) • M j)) M =
        ∫⁻ q, (S1 ×ˢ S2).indicator (fun q ↦
          Bk.indicator (fun _ ↦ (1 : ℝ≥0∞)) (ζ + ∑ j : Fin d, (k j : ℝ) • (eqv.symm q) j)) q
          ∂(volume.prod volume) := by
      rw [← hmp.map_eq, lintegral_map hmeas_q eqv.measurable]
      refine lintegral_congr fun M ↦ ?_
      have h1 : M ∈ shearBox d ↔ eqv M ∈ S1 ×ˢ S2 := by rw [hpre_box]; rfl
      by_cases hM : M ∈ shearBox d
      · rw [Set.indicator_of_mem hM, Set.indicator_of_mem (h1.mp hM), eqv.symm_apply_apply]
      · rw [Set.indicator_of_notMem hM, Set.indicator_of_notMem (fun h ↦ hM (h1.mpr h))]
    rw [hstep1, lintegral_prod_symm _ hmeas_q.aemeasurable, ← lintegral_indicator hS2_meas]
    refine lintegral_congr fun q₂ ↦ ?_
    by_cases hq2 : q₂ ∈ S2
    · rw [Set.indicator_of_mem hq2, ← lintegral_indicator hS1_meas]
      refine lintegral_congr fun q₁ ↦ ?_
      by_cases hq1 : q₁ ∈ S1
      · rw [Set.indicator_of_mem hq1, Set.indicator_of_mem (Set.mk_mem_prod hq1 hq2)]
      · rw [Set.indicator_of_notMem hq1,
          Set.indicator_of_notMem (fun h : (q₁, q₂) ∈ S1 ×ˢ S2 ↦ hq1 h.1)]
    · rw [Set.indicator_of_notMem hq2]
      have h0 : ∀ q₁, (S1 ×ˢ S2).indicator (fun q ↦
          Bk.indicator (fun _ ↦ (1 : ℝ≥0∞)) (ζ + ∑ j : Fin d, (k j : ℝ) • (eqv.symm q) j))
          (q₁, q₂) = 0 := fun q₁ ↦
        Set.indicator_of_notMem (fun h : (q₁, q₂) ∈ S1 ×ˢ S2 ↦ hq2 h.2) _
      simp [h0]
  -- Bound the inner integral over q₁ ∈ S1 for every fixed q₂
  have hinner : ∀ q₂ : {j : Fin d // ¬ p j} → Fin d → ℝ,
      (∫⁻ q₁ : {j : Fin d // p j} → Fin d → ℝ in S1,
        Bk.indicator (fun _ ↦ (1 : ℝ≥0∞))
          (ζ + ∑ j : Fin d, (k j : ℝ) • (eqv.symm (q₁, q₂)) j)) ≤
        ENNReal.ofReal (((K : ℝ) ^ d)⁻¹) * volume Bk := by
    intro q₂
    have hdrop :
        (∫⁻ q₁ : {j : Fin d // p j} → Fin d → ℝ in S1,
          Bk.indicator (fun _ ↦ (1 : ℝ≥0∞))
            (ζ + ∑ j : Fin d, (k j : ℝ) • (eqv.symm (q₁, q₂)) j)) ≤
        ∫⁻ q₁ : {j : Fin d // p j} → Fin d → ℝ,
          Bk.indicator (fun _ ↦ (1 : ℝ≥0∞))
            (ζ + ∑ j : Fin d, (k j : ℝ) • (eqv.symm (q₁, q₂)) j) :=
      setLIntegral_le_lintegral _ _
    refine hdrop.trans_eq ?_
    let e_eval : ({j : Fin d // p j} → Fin d → ℝ) ≃ᵐ (Fin d → ℝ) :=
      MeasurableEquiv.funUnique {j : Fin d // p j} (Fin d → ℝ)
    have hmp_eval : MeasurePreserving e_eval volume volume :=
      volume_preserving_funUnique {j : Fin d // p j} (Fin d → ℝ)
    let v_rest : Fin d → ℝ :=
      ζ + ∑ j : Fin d, if hj : j = j₀ then 0 else (k j : ℝ) • q₂ ⟨j, hj⟩
    have hsum_eq : ∀ q₁ : {j : Fin d // p j} → Fin d → ℝ,
        ζ + ∑ j : Fin d, (k j : ℝ) • (eqv.symm (q₁, q₂)) j =
          v_rest + (k j₀ : ℝ) • (e_eval q₁) := by
      intro q₁
      have hsplit : ∑ j : Fin d, (k j : ℝ) • (eqv.symm (q₁, q₂)) j =
          (k j₀ : ℝ) • (e_eval q₁) +
          ∑ j : Fin d, if hj : j = j₀ then 0 else (k j : ℝ) • q₂ ⟨j, hj⟩ := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
        have h1 : (eqv.symm (q₁, q₂)) j₀ = e_eval q₁ := by
          simp only [eqv, e_eval, MeasurableEquiv.piEquivPiSubtypeProd_symm_apply,
            MeasurableEquiv.funUnique_apply]
          rw [dite_eq_left (by rfl)]
          exact congrArg q₁ (Subsingleton.elim _ _)
        rw [h1]
        congr 1
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀), dite_eq_left rfl, zero_add]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hne : j ≠ j₀ := Finset.ne_of_mem_erase hj
        rw [dite_eq_right hne]
        simp [eqv, p, hne]
      rw [hsplit]
      dsimp only [v_rest]
      abel
    simp_rw [hsum_eq]
    rw [hmp_eval.lintegral_comp_emb e_eval.measurableEmbedding
      (fun c : Fin d → ℝ ↦ Bk.indicator (fun _ ↦ (1 : ℝ≥0∞)) (v_rest + (k j₀ : ℝ) • c))]
    let e_smul : (Fin d → ℝ) ≃ₗ[ℝ] (Fin d → ℝ) :=
      LinearEquiv.ofLinearMap ((k j₀ : ℝ) • LinearMap.id) ((k j₀ : ℝ)⁻¹ • LinearMap.id)
        (by ext x i; simp [hkj0_ne]) (by ext x i; simp [hkj0_ne])
    have he_smul_apply : ∀ x : Fin d → ℝ, e_smul x = (k j₀ : ℝ) • x := fun _ ↦ rfl
    have hdet : LinearMap.det (e_smul : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)) = (k j₀ : ℝ) ^ d := by
      have hlm : (e_smul : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)) =
          (k j₀ : ℝ) • (LinearMap.id : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)) := rfl
      rw [hlm, LinearMap.det_smul, LinearMap.det_id, mul_one, Module.finrank_fin_fun]
    have hmeas_shift : Measurable (fun y : Fin d → ℝ ↦
        Bk.indicator (fun _ ↦ (1 : ℝ≥0∞)) (v_rest + y)) :=
      (measurable_const.indicator hBk_meas).comp (measurable_const.add measurable_id)
    have hscale := lintegral_comp_linearEquiv_volume e_smul hmeas_shift
    simpa only [he_smul_apply, hdet, abs_inv, abs_pow, hkj0_abs, lintegral_add_left_eq_self,
      lintegral_indicator hBk_meas, setLIntegral_const, one_mul] using hscale
  -- Compute volume S2
  have hvol_S2 : volume S2 = (ENNReal.ofReal (2 * shearDelta d)) ^ (d * (d - 1)) := by
    have hcard_notp : Fintype.card {j : Fin d // ¬ p j} = d - 1 := by
      have h1 : Fintype.card {j : Fin d // ¬ p j} =
          (Finset.univ.filter fun j : Fin d ↦ j ≠ j₀).card := by
        rw [Fintype.card_subtype]
      rw [h1, Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ j₀), Finset.card_univ,
        Fintype.card_fin]
    have hcol : ∀ j : {j : Fin d // ¬ p j}, volume (Cbox j.val) =
        (ENNReal.ofReal (2 * shearDelta d)) ^ d := by
      intro j
      rw [MeasureTheory.volume_pi, Measure.pi_pi]
      have hterm : ∀ i : Fin d,
          volume (Set.Icc ((if i = j.val then (1 : ℝ) else 0) - shearDelta d)
            ((if i = j.val then (1 : ℝ) else 0) + shearDelta d)) =
            ENNReal.ofReal (2 * shearDelta d) := by
        intro i; rw [Real.volume_Icc]; congr 1; ring
      simp [hterm]
    unfold S2
    rw [MeasureTheory.volume_pi, Measure.pi_pi]
    have hprod : (∏ j : {j : Fin d // ¬ p j}, volume (Cbox j.val)) =
        ∏ _j : {j : Fin d // ¬ p j}, (ENNReal.ofReal (2 * shearDelta d)) ^ d :=
      Finset.prod_congr rfl fun j _ ↦ hcol j
    rw [hprod, Finset.prod_const, Finset.card_univ, hcard_notp, ← pow_mul]
  rw [hcomp_eq]
  calc
    ∫⁻ q₂ in S2, ∫⁻ q₁ in S1,
        Bk.indicator (fun _ ↦ (1 : ℝ≥0∞))
          (ζ + ∑ j : Fin d, (k j : ℝ) • (eqv.symm (q₁, q₂)) j)
      ≤ ∫⁻ _q₂ in S2, ENNReal.ofReal (((K : ℝ) ^ d)⁻¹) * volume Bk :=
        setLIntegral_mono' hS2_meas fun q₂ _ ↦ hinner q₂
    _ = (ENNReal.ofReal (((K : ℝ) ^ d)⁻¹) * volume Bk) * volume S2 := setLIntegral_const _ _
    _ = (ENNReal.ofReal (2 * shearDelta d)) ^ (d * (d - 1)) *
          ENNReal.ofReal (((K : ℝ) ^ d)⁻¹) * volume Bk := by
        rw [hvol_S2]; ring

/-- Average lattice-overlap bound over `M ∈ shearBox d` for a fixed `ζ : Fin d → ℝ`. -/
private lemma lattice_overlap_avg_bound {d : ℕ} (hd : 0 < d) {B : Set (Fin d → ℝ)}
    (hB_meas : MeasurableSet B) (ζ : Fin d → ℝ) :
    ∫⁻ M in shearBox d,
        (∑' k : Fin d → ℤ,
          B.indicator (fun _ ↦ (1 : ℝ≥0∞)) (ζ + ∑ j : Fin d, (k j : ℝ) • M j)) ≤
      (1 + ENNReal.ofReal ((shearDelta d)⁻¹ ^ d) * volume B) * volume (shearBox d) := by
  classical
  have hδ_pos : 0 < shearDelta d := shearDelta_pos hd
  have hmeas_k : ∀ k : Fin d → ℤ, Measurable (fun M : Fin d → Fin d → ℝ ↦
      B.indicator (fun _ ↦ (1 : ℝ≥0∞)) (ζ + ∑ j : Fin d, (k j : ℝ) • M j)) := by
    intro k
    refine (measurable_const.indicator hB_meas).comp ?_
    exact measurable_const.add (Finset.measurable_sum Finset.univ fun j _ ↦
      (measurable_pi_apply j).const_smul (k j : ℝ))
  rw [lintegral_tsum (fun k ↦ (hmeas_k k).aemeasurable)]
  have hsplit :
      (∑' k : Fin d → ℤ, ∫⁻ M in shearBox d,
        B.indicator (fun _ ↦ (1 : ℝ≥0∞)) (ζ + ∑ j : Fin d, (k j : ℝ) • M j)) =
      (∫⁻ M in shearBox d, B.indicator (fun _ ↦ (1 : ℝ≥0∞))
        (ζ + ∑ j : Fin d, ((0 : Fin d → ℤ) j : ℝ) • M j)) +
      (∑' k : Fin d → ℤ, if k ≠ 0 then
        ∫⁻ M in shearBox d, B.indicator (fun _ ↦ (1 : ℝ≥0∞)) (ζ + ∑ j : Fin d, (k j : ℝ) • M j)
        else 0) := by
    rw [tsum_eq_add_tsum_ite (0 : Fin d → ℤ)]
    congr 1
    refine tsum_congr fun k ↦ ?_
    by_cases hk : k = 0 <;> simp [hk]
  rw [hsplit]
  have hk0_le :
      (∫⁻ M in shearBox d,
        B.indicator (fun _ ↦ (1 : ℝ≥0∞)) (ζ + ∑ j : Fin d, ((0 : Fin d → ℤ) j : ℝ) • M j)) ≤
      volume (shearBox d) := by
    calc
      ∫⁻ M in shearBox d,
          B.indicator (fun _ ↦ (1 : ℝ≥0∞)) (ζ + ∑ j : Fin d, ((0 : Fin d → ℤ) j : ℝ) • M j)
        ≤ ∫⁻ _M in shearBox d, (1 : ℝ≥0∞) := by
          refine setLIntegral_mono' (measurableSet_shearBox d) fun M _ ↦ ?_
          by_cases h : (ζ + ∑ j : Fin d, ((0 : Fin d → ℤ) j : ℝ) • M j) ∈ B
          · rw [Set.indicator_of_mem h]
          · rw [Set.indicator_of_notMem h]; exact zero_le
      _ = volume (shearBox d) := by rw [setLIntegral_const, one_mul]
  have hkne_le :
      (∑' k : Fin d → ℤ, if k ≠ 0 then
        ∫⁻ M in shearBox d, B.indicator (fun _ ↦ (1 : ℝ≥0∞)) (ζ + ∑ j : Fin d, (k j : ℝ) • M j)
        else 0) ≤
      (ENNReal.ofReal ((shearDelta d)⁻¹ ^ d) * volume B) * volume (shearBox d) := by
    let g : (Fin d → ℤ) → (Fin d → ℝ) → ℝ≥0∞ := fun k y ↦
      if k ≠ 0 ∧ ∀ i : Fin d, |y i - ζ i - (k i : ℝ)| ≤
          (1 / 8 : ℝ) * ((Finset.univ.sup fun j : Fin d ↦ (k j).natAbs : ℕ) : ℝ) then
        ENNReal.ofReal ((((Finset.univ.sup fun j : Fin d ↦ (k j).natAbs : ℕ) : ℝ) ^ d)⁻¹)
      else 0
    have hg_meas : ∀ k, Measurable (g k) := by
      intro k
      by_cases hk : k = 0
      · simp [g, hk]
      · let A_k : Set (Fin d → ℝ) := {y : Fin d → ℝ | ∀ i : Fin d, |y i - ζ i - (k i : ℝ)| ≤
          (1 / 8 : ℝ) * ((Finset.univ.sup fun j : Fin d ↦ (k j).natAbs : ℕ) : ℝ)}
        have hset : MeasurableSet A_k := by
          have heq : A_k = ⋂ i : Fin d, {y : Fin d → ℝ | |y i - ζ i - (k i : ℝ)| ≤
              (1 / 8 : ℝ) * ((Finset.univ.sup fun j : Fin d ↦ (k j).natAbs : ℕ) : ℝ)} := by
            ext y; simp [A_k]
          rw [heq]
          exact MeasurableSet.iInter fun i ↦ measurableSet_le (by fun_prop) measurable_const
        have hge : g k = A_k.indicator
            (fun _ ↦ ENNReal.ofReal
              ((((Finset.univ.sup fun j : Fin d ↦ (k j).natAbs : ℕ) : ℝ) ^ d)⁻¹)) := by
          funext y
          by_cases hy : y ∈ A_k
          · rw [Set.indicator_of_mem hy]
            exact ite_eq_left_iff.mpr fun h ↦ (h ⟨hk, hy⟩).elim
          · rw [Set.indicator_of_notMem hy]
            exact ite_eq_right_iff.mpr fun h ↦ (hy h.2).elim
        rw [hge]
        exact measurable_const.indicator hset
    have hstep1 :
        (∑' k : Fin d → ℤ, if k ≠ 0 then
          ∫⁻ M in shearBox d, B.indicator (fun _ ↦ (1 : ℝ≥0∞)) (ζ + ∑ j : Fin d, (k j : ℝ) • M j)
          else 0) ≤
        (ENNReal.ofReal (2 * shearDelta d)) ^ (d * (d - 1)) *
          ∑' k : Fin d → ℤ, ∫⁻ y in B, g k y := by
      rw [← ENNReal.tsum_mul_left]
      refine tsum_le_tsum fun k ↦ ?_
      by_cases hk : k = 0
      · simp [hk, g]
      · rw [ite_eq_left_iff.mpr (fun h ↦ (h hk).elim)]
        refine (lintegral_shearBox_single_k hd hB_meas ζ hk).trans_eq ?_
        rw [mul_assoc]
        congr 1
        let A_k : Set (Fin d → ℝ) := {y : Fin d → ℝ | ∀ i : Fin d,
          |y i - ζ i - (k i : ℝ)| ≤
            (1 / 8 : ℝ) * ((Finset.univ.sup fun j : Fin d ↦ (k j).natAbs : ℕ) : ℝ)}
        have hAk_meas : MeasurableSet A_k := by
          have heq : A_k = ⋂ i : Fin d, {y : Fin d → ℝ | |y i - ζ i - (k i : ℝ)| ≤
              (1 / 8 : ℝ) * ((Finset.univ.sup fun j : Fin d ↦ (k j).natAbs : ℕ) : ℝ)} := by
            ext y; simp [A_k]
          rw [heq]
          exact MeasurableSet.iInter fun i ↦ measurableSet_le (by fun_prop) measurable_const
        have hgk : ∀ y, g k y = A_k.indicator
            (fun _ ↦ ENNReal.ofReal
              ((((Finset.univ.sup fun j : Fin d ↦ (k j).natAbs : ℕ) : ℝ) ^ d)⁻¹)) y := by
          intro y
          by_cases hy : y ∈ A_k
          · rw [Set.indicator_of_mem hy]
            exact ite_eq_left_iff.mpr fun h ↦ (h ⟨hk, hy⟩).elim
          · rw [Set.indicator_of_notMem hy]
            exact ite_eq_right_iff.mpr fun h ↦ (hy h.2).elim
        simp_rw [hgk, lintegral_indicator hAk_meas, Measure.restrict_restrict hAk_meas,
          setLIntegral_const, Set.inter_comm]
        rfl
    refine hstep1.trans ?_
    rw [← lintegral_tsum (fun k ↦ (hg_meas k).aemeasurable)]
    have hinner_le :
        (∫⁻ y in B, ∑' k : Fin d → ℤ, g k y) ≤ ENNReal.ofReal ((2 : ℝ) ^ d) * volume B := by
      calc
        ∫⁻ y in B, ∑' k : Fin d → ℤ, g k y
          ≤ ∫⁻ _y in B, ENNReal.ofReal ((2 : ℝ) ^ d) :=
            setLIntegral_mono' hB_meas fun y _ ↦ sum_inv_infNorm_pow_le hd ζ y
        _ = ENNReal.ofReal ((2 : ℝ) ^ d) * volume B := setLIntegral_const _ _
    calc
      (ENNReal.ofReal (2 * shearDelta d)) ^ (d * (d - 1)) * (∫⁻ y in B, ∑' k : Fin d → ℤ, g k y)
        ≤ (ENNReal.ofReal (2 * shearDelta d)) ^ (d * (d - 1)) *
            (ENNReal.ofReal ((2 : ℝ) ^ d) * volume B) := by gcongr
      _ = (ENNReal.ofReal ((shearDelta d)⁻¹ ^ d) * volume B) * volume (shearBox d) := by
          rw [volume_shearBox d]
          have hpow_split : d * d = d * (d - 1) + d := by
            cases d with
            | zero => omega
            | succ n => simp [Nat.mul_succ]
          rw [hpow_split, pow_add]
          have hcancel : ENNReal.ofReal ((shearDelta d)⁻¹ ^ d) *
              (ENNReal.ofReal (2 * shearDelta d)) ^ d = ENNReal.ofReal ((2 : ℝ) ^ d) := by
            rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity),
              ← mul_pow]
            congr 2
            field_simp
          calc
            (ENNReal.ofReal (2 * shearDelta d)) ^ (d * (d - 1)) *
                (ENNReal.ofReal ((2 : ℝ) ^ d) * volume B)
              = (ENNReal.ofReal (2 * shearDelta d)) ^ (d * (d - 1)) *
                  ((ENNReal.ofReal ((shearDelta d)⁻¹ ^ d) *
                    (ENNReal.ofReal (2 * shearDelta d)) ^ d) * volume B) := by
                rw [hcancel]
            _ = (ENNReal.ofReal ((shearDelta d)⁻¹ ^ d) * volume B) *
                  ((ENNReal.ofReal (2 * shearDelta d)) ^ (d * (d - 1)) *
                    (ENNReal.ofReal (2 * shearDelta d)) ^ d) := by ring
  calc
    (∫⁻ M in shearBox d, B.indicator (fun _ ↦ (1 : ℝ≥0∞))
        (ζ + ∑ j : Fin d, ((0 : Fin d → ℤ) j : ℝ) • M j)) +
      (∑' k : Fin d → ℤ, if k ≠ 0 then
        ∫⁻ M in shearBox d, B.indicator (fun _ ↦ (1 : ℝ≥0∞)) (ζ + ∑ j : Fin d, (k j : ℝ) • M j)
        else 0)
      ≤ volume (shearBox d) +
          (ENNReal.ofReal ((shearDelta d)⁻¹ ^ d) * volume B) * volume (shearBox d) :=
        add_le_add hk0_le hkne_le
    _ = (1 + ENNReal.ofReal ((shearDelta d)⁻¹ ^ d) * volume B) * volume (shearBox d) := by ring

/-- Existence of a shear matrix `M ∈ shearBox d` achieving at most the average `w`-weighted
lattice multiplicity `1 + (shearDelta d)⁻¹ ^ d * volume B`. -/
theorem exists_good_shear_matrix {d : ℕ} (hd : 0 < d) {B : Set (Fin d → ℝ)}
    (hB_meas : MeasurableSet B) (hB_fin : volume B ≠ ⊤)
    {w : (Fin d → ℝ) → ℝ≥0∞} (hw_meas : Measurable w) (hw_fin : ∫⁻ ζ, w ζ ≠ ⊤) :
    ∃ M ∈ shearBox d,
      ∫⁻ ζ, w ζ * (∑' k : Fin d → ℤ,
        B.indicator (fun _ ↦ (1 : ℝ≥0∞)) (ζ + ∑ j : Fin d, (k j : ℝ) • M j)) ≤
        (1 + ENNReal.ofReal ((shearDelta d)⁻¹ ^ d) * volume B) * ∫⁻ ζ, w ζ := by
  let F : (Fin d → Fin d → ℝ) → (Fin d → ℝ) → ℝ≥0∞ := fun M ζ ↦
    w ζ * (∑' k : Fin d → ℤ,
      B.indicator (fun _ ↦ (1 : ℝ≥0∞)) (ζ + ∑ j : Fin d, (k j : ℝ) • M j))
  have hF_meas : Measurable (Function.uncurry F) := by
    have h1 : Measurable (fun p : (Fin d → Fin d → ℝ) × (Fin d → ℝ) ↦ w p.2) :=
      hw_meas.comp measurable_snd
    have h2 : Measurable (fun p : (Fin d → Fin d → ℝ) × (Fin d → ℝ) ↦
        ∑' k : Fin d → ℤ,
          B.indicator (fun _ ↦ (1 : ℝ≥0∞)) (p.2 + ∑ j : Fin d, (k j : ℝ) • p.1 j)) := by
      refine Measurable.tsum fun k ↦ ?_
      refine (measurable_const.indicator hB_meas).comp ?_
      exact measurable_snd.add (Finset.measurable_sum Finset.univ fun j _ ↦
        ((measurable_pi_apply j).comp measurable_fst).const_smul (k j : ℝ))
    exact h1.mul h2
  let c : ℝ≥0∞ := (1 + ENNReal.ofReal ((shearDelta d)⁻¹ ^ d) * volume B) * ∫⁻ ζ, w ζ
  have havg : ∫⁻ M in shearBox d, (∫⁻ ζ, F M ζ) ≤ c * volume (shearBox d) := by
    rw [lintegral_lintegral_swap hF_meas.aemeasurable]
    calc
      ∫⁻ ζ, ∫⁻ M in shearBox d, F M ζ
        = ∫⁻ ζ, w ζ * ∫⁻ M in shearBox d,
            (∑' k : Fin d → ℤ,
              B.indicator (fun _ ↦ (1 : ℝ≥0∞)) (ζ + ∑ j : Fin d, (k j : ℝ) • M j)) := by
          refine lintegral_congr fun ζ ↦ lintegral_const_mul _ ?_
          refine Measurable.tsum fun k ↦ ?_
          refine (measurable_const.indicator hB_meas).comp ?_
          exact measurable_const.add (Finset.measurable_sum Finset.univ fun j _ ↦
            (measurable_pi_apply j).const_smul (k j : ℝ))
      _ ≤ ∫⁻ ζ, w ζ * ((1 + ENNReal.ofReal ((shearDelta d)⁻¹ ^ d) * volume B) *
            volume (shearBox d)) :=
          lintegral_mono fun ζ ↦ by
            gcongr
            exact lattice_overlap_avg_bound hd hB_meas ζ
      _ = c * volume (shearBox d) := by
          rw [lintegral_mul_const _ hw_meas]
          dsimp only [c]
          ring
  have hvol_pos : 0 < volume (shearBox d) := by
    rw [volume_shearBox d]
    exact ENNReal.pow_pos (ENNReal.ofReal_pos.mpr (by linarith [shearDelta_pos hd])) _
  have hvol_ne_top : volume (shearBox d) ≠ ⊤ := by
    rw [volume_shearBox d]
    exact ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  have hc_ne_top : c ≠ ⊤ := by
    dsimp only [c]
    exact ENNReal.mul_ne_top (ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top,
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top hB_fin⟩) hw_fin
  by_contra hnone
  push Not at hnone
  let Φ : (Fin d → Fin d → ℝ) → ℝ≥0∞ := fun M ↦ ∫⁻ ζ, F M ζ
  have hΦ_meas : Measurable Φ := hF_meas.lintegral_prod_right'
  let Sn : ℕ → Set (Fin d → Fin d → ℝ) := fun n ↦
    shearBox d ∩ {M | c + ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ ≤ Φ M}
  have hSn_meas : ∀ n, MeasurableSet (Sn n) := fun n ↦
    (measurableSet_shearBox d).inter (measurableSet_le measurable_const hΦ_meas)
  have hcov : shearBox d ⊆ ⋃ n : ℕ, Sn n := by
    intro M hM
    have hlt : c < Φ M := hnone M hM
    obtain ⟨n, hn⟩ : ∃ n : ℕ, c + ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ ≤ Φ M := by
      by_cases htop : Φ M = ⊤
      · exact ⟨0, by simp [htop]⟩
      · have hdiff_pos : 0 < (Φ M).toReal - c.toReal := by
          have := ENNReal.toReal_strict_mono htop hlt
          linarith
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt hdiff_pos
        refine ⟨n, ?_⟩
        rw [← ENNReal.ofReal_toReal hc_ne_top, ← ENNReal.ofReal_toReal htop]
        have hinv : (((n + 1 : ℕ) : ℝ≥0∞)⁻¹) = ENNReal.ofReal (1 / ((n : ℝ) + 1)) := by
          rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_one, one_div]
          congr 1
          rw [← ENNReal.ofReal_natCast]
          push_cast; rfl
        rw [hinv, ← ENNReal.ofReal_add ENNReal.toReal_nonneg (by positivity)]
        exact ENNReal.ofReal_le_ofReal (by linarith)
    exact Set.mem_iUnion.mpr ⟨n, hM, hn⟩
  have hex_pos : ∃ n : ℕ, 0 < volume (Sn n) := by
    by_contra hall
    push Not at hall
    have h0 : volume (⋃ n : ℕ, Sn n) = 0 := by
      refine le_antisymm ?_ zero_le
      calc
        volume (⋃ n : ℕ, Sn n) ≤ ∑' n : ℕ, volume (Sn n) := measure_iUnion_le _
        _ = 0 := by
          have hSn0 : ∀ n, volume (Sn n) = 0 := fun n ↦ le_antisymm (hall n) zero_le
          simp [hSn0]
    exact not_lt_of_ge (le_trans (measure_mono hcov) h0.le) hvol_pos
  obtain ⟨n, hn_pos⟩ := hex_pos
  let ε : ℝ≥0∞ := ((n + 1 : ℕ) : ℝ≥0∞)⁻¹
  have hε_pos : 0 < ε := ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top _)
  have hSn_sub : Sn n ⊆ shearBox d := Set.inter_subset_left
  have hunion : Sn n ∪ (shearBox d \ Sn n) = shearBox d := by
    ext M
    by_cases hM : M ∈ Sn n
    · simp [hM, hSn_sub hM]
    · simp [hM]
  have hsplit_int :
      ∫⁻ M in shearBox d, Φ M =
        (∫⁻ M in Sn n, Φ M) + ∫⁻ M in (shearBox d \ Sn n), Φ M := by
    conv_lhs => rw [← hunion]
    rw [lintegral_union ((measurableSet_shearBox d).diff (hSn_meas n)) disjoint_sdiff_self_right]
  have h1 : (c + ε) * volume (Sn n) ≤ ∫⁻ M in Sn n, Φ M := by
    calc
      (c + ε) * volume (Sn n) = ∫⁻ _M in Sn n, (c + ε) := (setLIntegral_const _ _).symm
      _ ≤ ∫⁻ M in Sn n, Φ M := setLIntegral_mono' (hSn_meas n) fun M hM ↦ hM.2
  have h2 : c * volume (shearBox d \ Sn n) ≤ ∫⁻ M in (shearBox d \ Sn n), Φ M := by
    calc
      c * volume (shearBox d \ Sn n) = ∫⁻ _M in (shearBox d \ Sn n), c :=
        (setLIntegral_const _ _).symm
      _ ≤ ∫⁻ M in (shearBox d \ Sn n), Φ M :=
        setLIntegral_mono' ((measurableSet_shearBox d).diff (hSn_meas n))
          fun M hM ↦ (hnone M hM.1).le
  have hvol_split : volume (Sn n) + volume (shearBox d \ Sn n) = volume (shearBox d) := by
    rw [← measure_union disjoint_sdiff_self_right ((measurableSet_shearBox d).diff (hSn_meas n)),
      hunion]
  have hlt : c * volume (shearBox d) < ∫⁻ M in shearBox d, Φ M := by
    have hsum_eq :
        (c + ε) * volume (Sn n) + c * volume (shearBox d \ Sn n) =
          c * volume (shearBox d) + ε * volume (Sn n) := by
      rw [← hvol_split]; ring
    have hfin_lhs : c * volume (shearBox d) ≠ ⊤ := ENNReal.mul_ne_top hc_ne_top hvol_ne_top
    have hpos_add : 0 < ε * volume (Sn n) := ENNReal.mul_pos hε_pos.ne' hn_pos.ne'
    calc
      c * volume (shearBox d) < c * volume (shearBox d) + ε * volume (Sn n) :=
        ENNReal.lt_add_right hfin_lhs hpos_add.ne'
      _ = (c + ε) * volume (Sn n) + c * volume (shearBox d \ Sn n) := hsum_eq.symm
      _ ≤ (∫⁻ M in Sn n, Φ M) + ∫⁻ M in (shearBox d \ Sn n), Φ M := add_le_add h1 h2
      _ = ∫⁻ M in shearBox d, Φ M := hsplit_int.symm
  exact not_lt_of_ge havg hlt

end LatticeOverlap

end PaperLib
