module

public import PaperLib.Analysis.Fourier.BeurlingFrame.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Positive Lattice Witness and Sharpness Counterexamples for Beurling Frames

Unconditional theorems under standard Lean axioms (no external axioms or `megatheorem`
dependencies) witnessing non-vacuity and exact hypothesis sharpness for Beurling's exponential frame
theorem:

1. **General-dimension positive lattice witness (`0 < d`)**:
   `Λ_d = (π / (2 √d)) • ℤ^d ⊂ ℝ^d` is uniformly discrete, satisfies covering radius `≤ π / 4`
   (`< π / 2`), and generates a Hilbert frame of `L²(E)` for every measurable subset
   `E ⊆ Metric.closedBall 0 1` under the angular character mapping `ξ ↦ (2π)⁻¹ • ξ`.
2. **Sharpness witness 1 (dropped covering radius)**: on `d = 1`, `Λ = (2π) • ℤ` is uniformly
   discrete, violates every covering-radius bound `< π`, and fails to generate a Hilbert frame on
   `L²(Metric.closedBall 0 1)` (witnessed by the odd step function `1_{[0, 1)} - 1_{[-1, 0)}`).
3. **Sharpness witness 2 (dropped unit-ball containment)**: on `d = 1`, `Λ = (π / 2) • ℤ` is
   uniformly discrete and satisfies covering radius `≤ π / 4` (`< π / 2`), yet fails to generate
   a Hilbert frame on `L²(Metric.closedBall 0 4)` (witnessed by `1_{[0, 4)} - 1_{[-4, 0)}`).
4. **Sharpness witness 3 (dropped uniform discreteness)**: on `d = 1`,
   `Λ = {(k + 1)⁻¹ : k ∈ ℕ} ∪ (π / 4) • ℤ` satisfies covering radius `≤ π / 8` (`< π / 2`),
   is not uniformly discrete, and fails to generate a Hilbert frame (and even fails to be a Bessel
   family) on `L²(Metric.closedBall 0 1)` (witnessed by testing Bessel summability on `1_E`).

## Main declarations

* `MeasureTheory.beurling_lattice_witness`,
  `MeasureTheory.beurling_lattice_subtype_witness`.
* `MeasureTheory.not_isHilbertFrame_closedBall_two_pi_lattice_finOne`.
* `MeasureTheory.not_isHilbertFrame_closedBall_four_pi_div_two_lattice_finOne`.
* `MeasureTheory.not_isHilbertFrame_closedBall_inv_natSucc_union_lattice_finOne`.

## References

* Benjamin Aaron Bailey, *Sampling and Recovery of Multidimensional Bandlimited Functions via
  Frames*, arXiv:1009.2043 (2010) (source licensed under CC BY 3.0).
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace Pointwise RealInnerProductSpace

namespace MeasureTheory

/-! ### 1. Positive lattice witness in every dimension `d ≥ 1` -/

section PositiveLatticeWitness

private lemma range_zLatticeVec_smul_eq {d : ℕ} (c : ℝ) :
    Set.range (fun n : Fin d → ℤ ↦ c • zLatticeVec n) = c • Set.range (zLatticeVec (d := d)) := by
  ext x
  simp only [Set.mem_range, Set.mem_smul_set]
  exact ⟨fun ⟨n, hn⟩ ↦ ⟨zLatticeVec n, ⟨n, rfl⟩, hn⟩, fun ⟨_, ⟨n, rfl⟩, hn⟩ ↦ ⟨n, hn⟩⟩

private lemma closedBall_one_subset_four_sqrt_smul_centeredCube {d : ℕ} (hd : 0 < d) :
    Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 ⊆
      (4 * Real.sqrt d) • centeredCube d := by
  have hsqd_ge : (1 : ℝ) ≤ Real.sqrt d := by
    have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
    simpa using Real.sqrt_le_sqrt hd1
  have hs_pos : 0 < 4 * Real.sqrt d := by positivity
  intro x hx
  refine Set.mem_smul_set.mpr ⟨(4 * Real.sqrt d)⁻¹ • x, fun i ↦ ?_, by
    rw [smul_smul, mul_inv_cancel₀ hs_pos.ne', one_smul]⟩
  have hx_norm : ‖x‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
  have hxi : |x i| ≤ 1 :=
    (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le x i).trans hx_norm
  have hcoord : |((4 * Real.sqrt d)⁻¹ • x) i| < 1 / 2 := by
    rw [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hs_pos)]
    have hinv_le : (4 * Real.sqrt d)⁻¹ ≤ 1 / 4 := by
      rw [inv_eq_one_div, div_le_div_iff₀ hs_pos (by norm_num)]
      linarith
    calc
      (4 * Real.sqrt d)⁻¹ * |x i| ≤ (4 * Real.sqrt d)⁻¹ * 1 :=
        mul_le_mul_of_nonneg_left hxi (inv_nonneg.mpr (by positivity))
      _ ≤ (1 / 4 : ℝ) * 1 := by linarith
      _ < 1 / 2 := by norm_num
  have habs := abs_lt.mp hcoord
  exact ⟨habs.1.le, habs.2⟩

/-- **Positive Beurling lattice witness (`0 < d`)**: the scaled integer lattice
`Λ = (π / (2√d)) • ℤ^d ⊂ EuclideanSpace ℝ (Fin d)` is uniformly discrete, has covering radius
at most `π / 4` (`< π / 2`), and yields a Hilbert frame of `L²(E)` for every measurable subset
`E ⊆ Metric.closedBall 0 1` (proved unconditionally under standard Lean axioms). -/
theorem beurling_lattice_witness {d : ℕ} (hd : 0 < d) :
    Metric.IsUniformlyDiscrete
      (Set.range (fun n : Fin d → ℤ ↦ (Real.pi / (2 * Real.sqrt d)) • zLatticeVec n)) ∧
    Metric.HasCoveringRadiusLe (Real.pi / 4)
      (Set.range (fun n : Fin d → ℤ ↦ (Real.pi / (2 * Real.sqrt d)) • zLatticeVec n)) ∧
    ∀ {E : Set (EuclideanSpace ℝ (Fin d))}, MeasurableSet E →
      ∀ (hE_sub : E ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1),
      ∃ A B : ℝ, InnerProductSpace.IsHilbertFrame ℂ
        (fun n : Fin d → ℤ ↦
          expBasisLp E
            (ne_top_of_le_ne_top (volume_closedBall_ne_top d 0 1) (measure_mono hE_sub))
            ((2 * Real.pi)⁻¹ • ((Real.pi / (2 * Real.sqrt d)) • zLatticeVec n))) A B := by
  have hsqd_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd)
  let c : ℝ := Real.pi / (2 * Real.sqrt d)
  have hc_pos : 0 < c := by dsimp [c]; positivity
  have hc_ne : c ≠ 0 := hc_pos.ne'
  have hsep : Metric.IsUniformlyDiscrete (Set.range (fun n : Fin d → ℤ ↦ c • zLatticeVec n)) := by
    rw [range_zLatticeVec_smul_eq]
    exact (Metric.isUniformlyDiscrete_smul_iff hc_ne _).mpr
      (isUniformlyDiscreteWith_zLattice_range d).isUniformlyDiscrete
  have hcov : Metric.HasCoveringRadiusLe (Real.pi / 4)
      (Set.range (fun n : Fin d → ℤ ↦ c • zLatticeVec n)) := by
    rw [range_zLatticeVec_smul_eq]
    have hscaled := (Metric.hasCoveringRadiusLe_smul_iff hc_ne (Real.sqrt d / 2)
      (Set.range (zLatticeVec (d := d)))).mpr (hasCoveringRadiusLe_zLattice_range d)
    have hnorm : ‖c‖ * (Real.sqrt d / 2) = Real.pi / 4 := by
      rw [Real.norm_of_nonneg hc_pos.le]
      dsimp [c]
      field_simp [hsqd_pos.ne']
      norm_num
    exact hnorm ▸ hscaled
  refine ⟨hsep, hcov, fun {E} hE_meas hE_sub ↦ ?_⟩
  let s : ℝ := 4 * Real.sqrt d
  have hs_pos : 0 < s := by dsimp [s]; positivity
  have hs_ne : s ≠ 0 := hs_pos.ne'
  have hcube_frame : InnerProductSpace.IsHilbertFrame ℂ
      (fun n : Fin d → ℤ ↦ expBasisLp (centeredCube d) (by simp) (zLatticeVec n)) 1 1 :=
    (isRieszBasis_expBasisLp_centeredCube d).isHilbertFrame
  have hdil := (isHilbertFrame_expBasisLp_smul_iff (by simp : volume (centeredCube d) ≠ ⊤)
    hs_ne (fun n : Fin d → ℤ ↦ zLatticeVec n) 1 1).mpr hcube_frame
  have hsub_cube : E ⊆ s • centeredCube d :=
    hE_sub.trans (closedBall_one_subset_four_sqrt_smul_centeredCube hd)
  have hmono := hdil.expBasisLp_mono hsub_cube hE_meas
  have hfreq : ∀ n : Fin d → ℤ,
      s⁻¹ • zLatticeVec n = (2 * Real.pi)⁻¹ • (c • zLatticeVec n) := fun n ↦ by
    rw [smul_smul]
    congr 1
    dsimp [s, c]
    field_simp [Real.pi_ne_zero, hsqd_pos.ne']
    norm_num
  simp_rw [hfreq] at hmono
  exact ⟨|s| ^ d * 1, |s| ^ d * 1, hmono⟩

/-- Subtype-indexed version of `beurling_lattice_witness`, directly matching the set-indexed
signature of Beurling's frame theorem on `Λ = (π / (2√d)) • ℤ^d`. -/
theorem beurling_lattice_subtype_witness {d : ℕ} (hd : 0 < d) :
    let Λ : Set (EuclideanSpace ℝ (Fin d)) :=
      Set.range (fun n : Fin d → ℤ ↦ (Real.pi / (2 * Real.sqrt d)) • zLatticeVec n)
    Metric.IsUniformlyDiscrete Λ ∧ Metric.HasCoveringRadiusLe (Real.pi / 4) Λ ∧
      ∀ {E : Set (EuclideanSpace ℝ (Fin d))}, MeasurableSet E →
        ∀ (hE_sub : E ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1),
        ∃ A B : ℝ, InnerProductSpace.IsHilbertFrame ℂ
          (fun x : Λ ↦
            expBasisLp E
              (ne_top_of_le_ne_top (volume_closedBall_ne_top d 0 1) (measure_mono hE_sub))
              ((2 * Real.pi)⁻¹ • x.val)) A B := by
  intro Λ
  obtain ⟨hsep, hcov, hframe⟩ := beurling_lattice_witness hd
  refine ⟨hsep, hcov, fun {E} hE_meas hE_sub ↦ ?_⟩
  obtain ⟨A, B, hf⟩ := hframe hE_meas hE_sub
  have hinj : Function.Injective
      (fun n : Fin d → ℤ ↦ (Real.pi / (2 * Real.sqrt d)) • zLatticeVec n) := by
    have hsqd_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd)
    have hc_ne : (Real.pi / (2 * Real.sqrt d)) ≠ 0 := by positivity
    exact (smul_right_injective (EuclideanSpace ℝ (Fin d)) hc_ne).comp (zLatticeVec_injective d)
  let σ : (Fin d → ℤ) ≃ Λ := Equiv.ofInjective _ hinj
  refine ⟨A, B, (InnerProductSpace.isHilbertFrame_comp_equiv_iff
    (v := fun x : Λ ↦
      expBasisLp E
        (ne_top_of_le_ne_top (volume_closedBall_ne_top d 0 1) (measure_mono hE_sub))
        ((2 * Real.pi)⁻¹ • x.val)) σ).mp ?_⟩
  exact hf

end PositiveLatticeWitness

/-! ### 2. Sharpness counterexamples in dimension `d = 1` -/

section SharpnessCounterexamples

private lemma norm_eq_abs_zero_finOne (t : EuclideanSpace ℝ (Fin 1)) : ‖t‖ = |t 0| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]

private lemma range_zLatticeVec_finOne_eq :
    Set.range (fun n : ℤ ↦ zLatticeVec (d := 1) (fun _ ↦ n)) =
      Set.range (zLatticeVec (d := 1)) := by
  ext x
  simp only [Set.mem_range]
  exact ⟨fun ⟨n, hn⟩ ↦ ⟨fun _ ↦ n, hn⟩, fun ⟨f, hf⟩ ↦ ⟨f 0, by
    simpa [show (fun _ : Fin 1 ↦ f 0) = f from funext fun i ↦ by fin_cases i; rfl] using hf⟩⟩

private lemma not_isHilbertFrame_closedBall_of_div_lattice {ι : Type*} {r : ℝ} (hr : 0 < r)
    {ξ : ι → EuclideanSpace ℝ (Fin 1)} (hξ : ∀ i : ι, ∃ n : ℤ, (ξ i) 0 = (n : ℝ) / r)
    (A B : ℝ) :
    ¬ InnerProductSpace.IsHilbertFrame ℂ
      (fun i : ι ↦ expBasisLp (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) r)
        (volume_closedBall_ne_top 1 0 r) (ξ i)) A B := by
  intro hf
  let E : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 r
  let E₁ : Set (EuclideanSpace ℝ (Fin 1)) := {t | t 0 ∈ Set.Ico 0 r}
  let E₂ : Set (EuclideanSpace ℝ (Fin 1)) := {t | t 0 ∈ Set.Ico (-r) 0}
  have hmeas0 : Measurable (fun t : EuclideanSpace ℝ (Fin 1) ↦ t 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous.measurable
  have hE₁_meas : MeasurableSet E₁ := measurableSet_Ico.preimage hmeas0
  have hE₂_meas : MeasurableSet E₂ := measurableSet_Ico.preimage hmeas0
  have hE₁_sub : E₁ ⊆ E := fun t ht ↦ by
    rw [Metric.mem_closedBall, dist_zero_right, norm_eq_abs_zero_finOne]
    exact abs_le.mpr ⟨by linarith [ht.1], ht.2.le⟩
  have hE₂_sub : E₂ ⊆ E := fun t ht ↦ by
    rw [Metric.mem_closedBall, dist_zero_right, norm_eq_abs_zero_finOne]
    exact abs_le.mpr ⟨ht.1, by linarith [ht.2]⟩
  have hE_vol : volume E ≠ ⊤ := volume_closedBall_ne_top 1 0 r
  have hE₁_vol_res : (volume.restrict E) E₁ ≠ ⊤ := by
    rw [Measure.restrict_apply hE₁_meas, Set.inter_eq_left.mpr hE₁_sub]
    exact ne_top_of_le_ne_top hE_vol (measure_mono hE₁_sub)
  have hE₂_vol_res : (volume.restrict E) E₂ ≠ ⊤ := by
    rw [Measure.restrict_apply hE₂_meas, Set.inter_eq_left.mpr hE₂_sub]
    exact ne_top_of_le_ne_top hE_vol (measure_mono hE₂_sub)
  let f₁ : Lp ℂ 2 (volume.restrict E) := indicatorConstLp 2 hE₁_meas hE₁_vol_res (1 : ℂ)
  let f₂ : Lp ℂ 2 (volume.restrict E) := indicatorConstLp 2 hE₂_meas hE₂_vol_res (1 : ℂ)
  let f : Lp ℂ 2 (volume.restrict E) := f₁ - f₂
  have hdisj : Disjoint E₁ E₂ := Set.disjoint_left.mpr fun t ht₁ ht₂ ↦ by
    have h1 : 0 ≤ t 0 := ht₁.1
    have h2 : t 0 < 0 := ht₂.2
    linarith
  have hE₁_vol_eq : volume E₁ = ENNReal.ofReal r := by
    have hpre : E₁ = (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm ⁻¹'
        (Set.univ.pi fun _ : Fin 1 ↦ Set.Ico 0 r) := by
      ext t
      simp only [E₁, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_univ_pi]
      exact ⟨fun ht i ↦ by fin_cases i; exact ht, fun ht ↦ ht 0⟩
    rw [hpre, (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1)).measure_preimage
      (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico).nullMeasurableSet, volume_pi_pi]
    simp [Real.volume_Ico, sub_zero]
  have hf_ne : f ≠ 0 := by
    intro hf0
    have hinner0 : ⟪f₁, f⟫_ℂ = 0 := by rw [hf0, inner_zero_right]
    have hinner_val : ⟪f₁, f⟫_ℂ = (r : ℂ) := by
      have h11 : ⟪f₁, f₁⟫_ℂ = (r : ℂ) := by
        rw [L2.inner_def]
        have hae : (fun t ↦ ⟪f₁ t, f₁ t⟫_ℂ) =ᵐ[volume.restrict E]
            E₁.indicator (fun _ ↦ (1 : ℂ)) := by
          filter_upwards [(indicatorConstLp_coeFn :
            (f₁ : EuclideanSpace ℝ (Fin 1) → ℂ) =ᵐ[volume.restrict E]
              E₁.indicator (fun _ ↦ (1 : ℂ)))] with t ht
          rw [ht]
          by_cases ht1 : t ∈ E₁
          · simp [Set.indicator_of_mem ht1]
          · simp [Set.indicator_of_notMem ht1]
        rw [integral_congr_ae hae, integral_indicator hE₁_meas, Measure.restrict_restrict hE₁_meas,
          Set.inter_eq_left.mpr hE₁_sub, setIntegral_const, Complex.real_smul, mul_one,
          Measure.real_def, hE₁_vol_eq, ENNReal.toReal_ofReal hr.le]
      have h12 : ⟪f₁, f₂⟫_ℂ = 0 := by
        rw [L2.inner_def]
        have hae : (fun t ↦ ⟪f₁ t, f₂ t⟫_ℂ) =ᵐ[volume.restrict E] 0 := by
          filter_upwards
            [(indicatorConstLp_coeFn :
              (f₁ : EuclideanSpace ℝ (Fin 1) → ℂ) =ᵐ[volume.restrict E]
                E₁.indicator (fun _ ↦ (1 : ℂ))),
             (indicatorConstLp_coeFn :
              (f₂ : EuclideanSpace ℝ (Fin 1) → ℂ) =ᵐ[volume.restrict E]
                E₂.indicator (fun _ ↦ (1 : ℂ)))] with t ht1 ht2
          rw [ht1, ht2]
          by_cases h1 : t ∈ E₁
          · have h2 : t ∉ E₂ := Set.disjoint_left.mp hdisj h1
            simp [Set.indicator_of_mem h1, Set.indicator_of_notMem h2]
          · simp [Set.indicator_of_notMem h1]
        rw [integral_congr_ae hae]
        simp
      rw [show f = f₁ - f₂ from rfl, inner_sub_right, h11, h12, sub_zero]
    rw [hinner_val] at hinner0
    exact hr.ne' (Complex.ofReal_eq_zero.mp hinner0)
  have horth : ∀ i : ι, ⟪expBasisLp E hE_vol (ξ i), f⟫_ℂ = 0 := by
    intro i
    let a : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ -r)
    have hE₂_eq : E₂ = a +ᵥ E₁ := by
      ext t
      simp only [E₁, E₂, Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, PiLp.add_apply,
        PiLp.neg_apply, Set.mem_ofPred_eq, Set.mem_Ico, a]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
    have hint_eq : ∀ {S : Set (EuclideanSpace ℝ (Fin 1))} (hS_meas : MeasurableSet S)
        (hS_sub : S ⊆ E) (hS_vol : (volume.restrict E) S ≠ ⊤),
        ⟪expBasisLp E hE_vol (ξ i), indicatorConstLp 2 hS_meas hS_vol (1 : ℂ)⟫_ℂ =
          ∫ t in S, star (expBasisFun (ξ i) t) ∂volume := by
      intro S hS_meas hS_sub hS_vol
      rw [L2.inner_def]
      have hae : (fun t ↦ ⟪(expBasisLp E hE_vol (ξ i)) t,
          (indicatorConstLp 2 hS_meas hS_vol (1 : ℂ)) t⟫_ℂ) =ᵐ[volume.restrict E]
          S.indicator (fun t ↦ star (expBasisFun (ξ i) t)) := by
        filter_upwards [coeFn_expBasisLp E hE_vol (ξ i),
          (indicatorConstLp_coeFn :
            (indicatorConstLp 2 hS_meas hS_vol (1 : ℂ) :
              EuclideanSpace ℝ (Fin 1) → ℂ) =ᵐ[volume.restrict E]
              S.indicator (fun _ ↦ (1 : ℂ)))] with t h_exp h_ind
        rw [h_exp, h_ind]
        by_cases htS : t ∈ S
        · rw [Set.indicator_of_mem htS, Set.indicator_of_mem htS, RCLike.inner_apply, one_mul,
            ← Complex.star_def]
        · simp [Set.indicator_of_notMem htS]
      rw [integral_congr_ae hae, integral_indicator hS_meas, Measure.restrict_restrict hS_meas,
        Set.inter_eq_left.mpr hS_sub]
    have h1 : ⟪expBasisLp E hE_vol (ξ i), f₁⟫_ℂ =
        ∫ t in E₁, star (expBasisFun (ξ i) t) ∂volume := hint_eq hE₁_meas hE₁_sub hE₁_vol_res
    have h2 : ⟪expBasisLp E hE_vol (ξ i), f₂⟫_ℂ =
        ∫ t in E₂, star (expBasisFun (ξ i) t) ∂volume := hint_eq hE₂_meas hE₂_sub hE₂_vol_res
    have hmp : MeasurePreserving (a + ·) (volume.restrict E₁) (volume.restrict (a +ᵥ E₁)) :=
      (measurePreserving_add_left volume a).restrict_image_emb (measurableEmbedding_addLeft a) E₁
    have hshift : ∫ t in E₂, star (expBasisFun (ξ i) t) ∂volume =
        ∫ t in E₁, star (expBasisFun (ξ i) (a + t)) ∂volume := by
      rw [hE₂_eq]
      exact (hmp.integral_comp (measurableEmbedding_addLeft a)
        (fun t ↦ star (expBasisFun (ξ i) t))).symm
    obtain ⟨n, hn⟩ := hξ i
    have hexp_a : expBasisFun (ξ i) a = 1 := by
      rw [expBasisFun_eq_exp]
      have hinn : ⟪ξ i, a⟫_ℝ = ((-n : ℤ) : ℝ) := by
        rw [PiLp.inner_apply, Fin.sum_univ_one, RCLike.inner_apply, conj_trivial]
        dsimp [a]
        rw [hn]
        field_simp [hr.ne']
        simp
      rw [hinn]
      have harg : 2 * (Real.pi : ℂ) * Complex.I * (((-n : ℤ) : ℝ) : ℂ) =
          ((-n : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast; ring
      rw [harg]
      exact Complex.exp_int_mul_two_pi_mul_I (-n)
    have hper : (fun t ↦ star (expBasisFun (ξ i) (a + t))) =
        fun t ↦ star (expBasisFun (ξ i) t) := by
      ext t
      rw [expBasisFun_add_right, hexp_a, one_mul]
    rw [show f = f₁ - f₂ from rfl, inner_sub_right, h1, h2, hshift, hper, sub_self]
  exact hf_ne (hf.eq_zero_of_forall_inner_eq_zero horth)

/-- **Sharpness witness 1 (dropped covering radius)**: on `d = 1`, `Λ = (2π) • ℤ` is uniformly
discrete, fails to satisfy `Metric.HasCoveringRadiusLe ρ Λ` for every `ρ < π`, and fails to
generate a Hilbert frame of `L²(Metric.closedBall 0 1)` for any bounds `A, B`. -/
theorem not_isHilbertFrame_closedBall_two_pi_lattice_finOne :
    let Λ : Set (EuclideanSpace ℝ (Fin 1)) :=
      Set.range (fun n : ℤ ↦ (2 * Real.pi) • zLatticeVec (d := 1) (fun _ ↦ n))
    Metric.IsUniformlyDiscrete Λ ∧
    (∀ ρ < Real.pi, ¬ Metric.HasCoveringRadiusLe ρ Λ) ∧
    ∀ A B : ℝ, ¬ InnerProductSpace.IsHilbertFrame ℂ
      (fun x : Λ ↦
        expBasisLp (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1)
          (volume_closedBall_ne_top 1 0 1) ((2 * Real.pi)⁻¹ • x.val)) A B := by
  intro Λ
  have hΛ_eq : Λ = (2 * Real.pi) • Set.range (zLatticeVec (d := 1)) := by
    rw [← range_zLatticeVec_finOne_eq]
    ext x
    simp only [Set.mem_smul_set, Set.mem_range, Λ]
    constructor
    · rintro ⟨n, rfl⟩; exact ⟨_, ⟨n, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨n, rfl⟩, rfl⟩; exact ⟨n, rfl⟩
  have hsep : Metric.IsUniformlyDiscrete Λ := by
    rw [hΛ_eq]
    exact (Metric.isUniformlyDiscrete_smul_iff (c := (2 * Real.pi : ℝ)) (by positivity) _).mpr
      (isUniformlyDiscreteWith_zLattice_range 1).isUniformlyDiscrete
  have hno_cov : ∀ ρ < Real.pi, ¬ Metric.HasCoveringRadiusLe ρ Λ := by
    intro ρ hρ hcov
    let ξ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ Real.pi)
    obtain ⟨x, ⟨n, rfl⟩, hdist⟩ := hcov.2 ξ
    have hcoord : |Real.pi - 2 * Real.pi * (n : ℝ)| ≤ ρ := by
      have h0 := Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (ξ - (2 * Real.pi) •
        zLatticeVec (d := 1) (fun _ ↦ n)) 0
      rw [dist_eq_norm] at hdist
      exact le_trans (by simp [ξ, mul_assoc]) (h0.trans hdist)
    have hodd : (1 : ℝ) ≤ |1 - 2 * (n : ℝ)| := by
      have hne : (1 - 2 * n : ℤ) ≠ 0 := by omega
      exact_mod_cast Int.one_le_abs hne
    have hpi_le : Real.pi ≤ |Real.pi - 2 * Real.pi * (n : ℝ)| := by
      calc
        Real.pi = Real.pi * 1 := (mul_one _).symm
        _ ≤ Real.pi * |1 - 2 * (n : ℝ)| := mul_le_mul_of_nonneg_left hodd Real.pi_pos.le
        _ = |Real.pi * (1 - 2 * (n : ℝ))| := by
          rw [abs_mul, abs_of_pos Real.pi_pos]
        _ = |Real.pi - 2 * Real.pi * (n : ℝ)| := by congr 1; ring
    linarith
  refine ⟨hsep, hno_cov, fun A B ↦ ?_⟩
  refine not_isHilbertFrame_closedBall_of_div_lattice (r := 1) zero_lt_one (fun x ↦ ?_) A B
  obtain ⟨n, hn⟩ := x.property
  refine ⟨n, ?_⟩
  rw [← hn, PiLp.smul_apply, PiLp.smul_apply, zLatticeVec_apply, smul_eq_mul, smul_eq_mul,
    div_one, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]

/-- **Sharpness witness 2 (dropped unit-ball containment)**: on `d = 1`, `Λ = (π / 2) • ℤ` is
uniformly discrete and satisfies `Metric.HasCoveringRadiusLe (π / 4) Λ` (`< π / 2`), yet fails to
generate a Hilbert frame of `L²(Metric.closedBall 0 4)` for any bounds `A, B`. -/
theorem not_isHilbertFrame_closedBall_four_pi_div_two_lattice_finOne :
    let Λ : Set (EuclideanSpace ℝ (Fin 1)) :=
      Set.range (fun n : ℤ ↦ (Real.pi / 2) • zLatticeVec (d := 1) (fun _ ↦ n))
    Metric.IsUniformlyDiscrete Λ ∧
    Metric.HasCoveringRadiusLe (Real.pi / 4) Λ ∧
    ∀ A B : ℝ, ¬ InnerProductSpace.IsHilbertFrame ℂ
      (fun x : Λ ↦
        expBasisLp (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 4)
          (volume_closedBall_ne_top 1 0 4) ((2 * Real.pi)⁻¹ • x.val)) A B := by
  intro Λ
  have hΛ_eq : Λ = (Real.pi / 2) • Set.range (zLatticeVec (d := 1)) := by
    rw [← range_zLatticeVec_finOne_eq]
    ext x
    simp only [Set.mem_smul_set, Set.mem_range, Λ]
    constructor
    · rintro ⟨n, rfl⟩; exact ⟨_, ⟨n, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨n, rfl⟩, rfl⟩; exact ⟨n, rfl⟩
  have hc_pos : (0 : ℝ) < Real.pi / 2 := by positivity
  have hsep : Metric.IsUniformlyDiscrete Λ := by
    rw [hΛ_eq]
    exact (Metric.isUniformlyDiscrete_smul_iff hc_pos.ne' _).mpr
      (isUniformlyDiscreteWith_zLattice_range 1).isUniformlyDiscrete
  have hcov : Metric.HasCoveringRadiusLe (Real.pi / 4) Λ := by
    rw [hΛ_eq]
    have hcov1 : Metric.HasCoveringRadiusLe (1 / 2) (Set.range (zLatticeVec (d := 1))) := by
      simpa using hasCoveringRadiusLe_zLattice_range 1
    have hscaled := (Metric.hasCoveringRadiusLe_smul_iff hc_pos.ne' (1 / 2) _).mpr hcov1
    have hnorm : ‖Real.pi / 2‖ * (1 / 2) = Real.pi / 4 := by
      rw [Real.norm_of_nonneg hc_pos.le]; ring
    exact hnorm ▸ hscaled
  refine ⟨hsep, hcov, fun A B ↦ ?_⟩
  refine not_isHilbertFrame_closedBall_of_div_lattice (r := 4) (by norm_num) (fun x ↦ ?_) A B
  obtain ⟨n, hn⟩ := x.property
  refine ⟨n, ?_⟩
  rw [← hn, PiLp.smul_apply, PiLp.smul_apply, zLatticeVec_apply, smul_eq_mul, smul_eq_mul]
  field_simp [Real.pi_ne_zero]
  ring

/-- **Sharpness witness 3 (dropped uniform discreteness)**: on `d = 1`,
`Λ = {x | ∃ k : ℕ, x 0 = (k + 1)⁻¹} ∪ (π / 4) • ℤ` satisfies
`Metric.HasCoveringRadiusLe (π / 8) Λ` (`< π / 2`), is not uniformly discrete, and fails to
generate a Hilbert frame of `L²(Metric.closedBall 0 1)` for any bounds `A, B`. -/
theorem not_isHilbertFrame_closedBall_inv_natSucc_union_lattice_finOne :
    let Λ : Set (EuclideanSpace ℝ (Fin 1)) :=
      {x : EuclideanSpace ℝ (Fin 1) | ∃ k : ℕ, x 0 = (k + 1 : ℝ)⁻¹} ∪
        Set.range (fun n : ℤ ↦ (Real.pi / 4) • zLatticeVec (d := 1) (fun _ ↦ n))
    Metric.HasCoveringRadiusLe (Real.pi / 8) Λ ∧
    ¬ Metric.IsUniformlyDiscrete Λ ∧
    ∀ A B : ℝ, ¬ InnerProductSpace.IsHilbertFrame ℂ
      (fun x : Λ ↦
        expBasisLp (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1)
          (volume_closedBall_ne_top 1 0 1) ((2 * Real.pi)⁻¹ • x.val)) A B := by
  intro Λ
  let Λ₂ : Set (EuclideanSpace ℝ (Fin 1)) :=
    Set.range (fun n : ℤ ↦ (Real.pi / 4) • zLatticeVec (d := 1) (fun _ ↦ n))
  have hΛ₂_eq : Λ₂ = (Real.pi / 4) • Set.range (zLatticeVec (d := 1)) := by
    rw [← range_zLatticeVec_finOne_eq]
    ext x
    simp only [Set.mem_smul_set, Set.mem_range, Λ₂]
    constructor
    · rintro ⟨n, rfl⟩; exact ⟨_, ⟨n, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨n, rfl⟩, rfl⟩; exact ⟨n, rfl⟩
  have hc_pos : (0 : ℝ) < Real.pi / 4 := by positivity
  have hcov : Metric.HasCoveringRadiusLe (Real.pi / 8) Λ := by
    have hcov1 : Metric.HasCoveringRadiusLe (1 / 2) (Set.range (zLatticeVec (d := 1))) := by
      simpa using hasCoveringRadiusLe_zLattice_range 1
    have hscaled : Metric.HasCoveringRadiusLe (Real.pi / 8) Λ₂ := by
      have hs := (Metric.hasCoveringRadiusLe_smul_iff hc_pos.ne' (1 / 2) _).mpr hcov1
      have hnorm : ‖Real.pi / 4‖ * (1 / 2) = Real.pi / 8 := by
        rw [Real.norm_of_nonneg hc_pos.le]; ring
      rw [hΛ₂_eq]
      exact hnorm ▸ hs
    exact hscaled.subset Set.subset_union_right
  have hnot_sep : ¬ Metric.IsUniformlyDiscrete Λ := by
    rintro ⟨δ, hδ, hpair⟩
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hδ
    let xk : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ (k + 1 : ℝ)⁻¹)
    let xk1 : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ (k + 2 : ℝ)⁻¹)
    have hxk_mem : xk ∈ Λ := Or.inl ⟨k, rfl⟩
    have hxk1_mem : xk1 ∈ Λ := Or.inl ⟨k + 1, by dsimp [xk1]; push_cast; ring_nf⟩
    have hne : xk ≠ xk1 := by
      intro h
      have h0 : xk 0 = xk1 0 := congrArg (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0) h
      simp [xk, xk1] at h0
    have hdist_ge : δ ≤ dist xk xk1 := hpair hxk_mem hxk1_mem hne
    have hdist_eq : dist xk xk1 = (k + 1 : ℝ)⁻¹ - (k + 2 : ℝ)⁻¹ := by
      rw [dist_eq_norm, norm_eq_abs_zero_finOne]
      have hsub_pos : 0 ≤ (k + 1 : ℝ)⁻¹ - (k + 2 : ℝ)⁻¹ := by
        refine sub_nonneg.mpr ?_
        exact (inv_le_inv₀ (by positivity) (by positivity)).mpr (by linarith)
      simpa [xk, xk1] using abs_of_nonneg hsub_pos
    have hlt_inv : (k + 1 : ℝ)⁻¹ - (k + 2 : ℝ)⁻¹ < (k + 1 : ℝ)⁻¹ :=
      sub_lt_self _ (inv_pos.mpr (by positivity))
    have hk' : (k + 1 : ℝ)⁻¹ < δ := by simpa [one_div] using hk
    linarith
  refine ⟨hcov, hnot_sep, fun A B hf ↦ ?_⟩
  let E : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 1
  have hE_vol : volume E ≠ ⊤ := volume_closedBall_ne_top 1 0 1
  have hE_vol_res : (volume.restrict E) E ≠ ⊤ := by
    rw [Measure.restrict_apply_self]
    exact hE_vol
  have : IsFiniteMeasure (volume.restrict E) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.mpr hE_vol⟩
  let f : Lp ℂ 2 (volume.restrict E) :=
    indicatorConstLp 2 measurableSet_closedBall hE_vol_res (1 : ℂ)
  let seq : ℕ → Λ := fun k ↦ ⟨WithLp.toLp 2 (fun _ : Fin 1 ↦ (k + 1 : ℝ)⁻¹), Or.inl ⟨k, rfl⟩⟩
  have hseq_inj : Function.Injective seq := by
    intro m n hmn
    have h0 := congrArg (fun z : Λ ↦ z.val 0) hmn
    have heq : ((m : ℝ) + 1)⁻¹ = ((n : ℝ) + 1)⁻¹ := by
      simpa [seq] using h0
    exact_mod_cast add_right_cancel (inv_injective heq)
  have hsum : Summable (fun k : ℕ ↦
      ‖⟪expBasisLp E hE_vol ((2 * Real.pi)⁻¹ • (seq k).val), f⟫_ℂ‖ ^ 2) :=
    (hf.isBesselFamily.summable f).comp_injective hseq_inj
  have hlim_zero : Tendsto (fun k : ℕ ↦
      ‖⟪expBasisLp E hE_vol ((2 * Real.pi)⁻¹ • (seq k).val), f⟫_ℂ‖ ^ 2) atTop (𝓝 0) :=
    hsum.tendsto_atTop_zero
  have hinner_fourier : ∀ ξ : EuclideanSpace ℝ (Fin 1),
      ⟪expBasisLp E hE_vol ξ, f⟫_ℂ = fourierMeasure (volume.restrict E) ξ := fun ξ ↦ by
    rw [L2.inner_def, fourierMeasure_def]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_expBasisLp E hE_vol ξ,
      (indicatorConstLp_coeFn :
        (f : EuclideanSpace ℝ (Fin 1) → ℂ) =ᵐ[volume.restrict E]
          E.indicator (fun _ ↦ (1 : ℂ))),
      ae_restrict_mem measurableSet_closedBall] with t h_exp h_ind htE
    rw [h_exp, h_ind, Set.indicator_of_mem htE, RCLike.inner_apply, one_mul,
      ← Complex.star_def, star_expBasisFun, expBasisFun_def, neg_neg]
  have hseq_lim : Tendsto (fun k : ℕ ↦ (2 * Real.pi)⁻¹ • (seq k).val) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨K, hK⟩ := exists_nat_one_div_lt (mul_pos hε (by positivity : 0 < 2 * Real.pi))
    refine ⟨K, fun n hn ↦ ?_⟩
    rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity), norm_eq_abs_zero_finOne]
    have hinv_pos : (0 : ℝ) < (n + 1 : ℝ)⁻¹ := by positivity
    have hK_le : (n + 1 : ℝ)⁻¹ ≤ (K + 1 : ℝ)⁻¹ := by
      refine (inv_le_inv₀ (by positivity) (by positivity)).mpr ?_
      exact_mod_cast Nat.add_le_add_right hn 1
    have hlt_prod : (K + 1 : ℝ)⁻¹ < ε * (2 * Real.pi) := by simpa [one_div] using hK
    have h0_eq : |(seq n).val 0| = (n + 1 : ℝ)⁻¹ := abs_of_pos hinv_pos
    rw [h0_eq]
    calc
      (2 * Real.pi)⁻¹ * (n + 1 : ℝ)⁻¹ ≤ (2 * Real.pi)⁻¹ * (K + 1 : ℝ)⁻¹ :=
        mul_le_mul_of_nonneg_left hK_le (by positivity)
      _ < (2 * Real.pi)⁻¹ * (ε * (2 * Real.pi)) := mul_lt_mul_of_pos_left hlt_prod (by positivity)
      _ = ε := by field_simp [Real.pi_ne_zero]
  have hcont : Continuous (fun ξ : EuclideanSpace ℝ (Fin 1) ↦
      ‖fourierMeasure (volume.restrict E) ξ‖ ^ 2) :=
    ((continuous_fourierMeasure (volume.restrict E)).norm).pow 2
  have hlim_vol : Tendsto (fun k : ℕ ↦
      ‖⟪expBasisLp E hE_vol ((2 * Real.pi)⁻¹ • (seq k).val), f⟫_ℂ‖ ^ 2)
      atTop (𝓝 ((volume E).toReal ^ 2)) := by
    simp_rw [hinner_fourier]
    have h0 : ‖fourierMeasure (volume.restrict E) 0‖ ^ 2 = (volume E).toReal ^ 2 := by
      rw [fourierMeasure_zero, Complex.norm_real, Measure.real_def, Measure.restrict_apply_univ,
        Real.norm_of_nonneg ENNReal.toReal_nonneg]
    exact h0 ▸ (hcont.continuousAt.tendsto.comp hseq_lim)
  have hvol_sq_zero : (volume E).toReal ^ 2 = 0 := tendsto_nhds_unique hlim_vol hlim_zero
  have hvol_pos : 0 < (volume E).toReal :=
    ENNReal.toReal_pos (Metric.measure_closedBall_pos volume 0 zero_lt_one).ne' hE_vol
  exact hvol_pos.ne' (sq_eq_zero_iff.mp hvol_sq_zero)

end SharpnessCounterexamples

end MeasureTheory
