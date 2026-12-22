module

public import PaperLib.InformationTheory.VectorQuantization.CubeApproximation
public import PaperLib.InformationTheory.VectorQuantization.Defs
public import PaperLib.InformationTheory.VectorQuantization.HypercubeConstant
public import PaperLib.InformationTheory.VectorQuantization.HypercubeExact1D
public import PaperLib.InformationTheory.VectorQuantization.Pierce
public import PaperLib.InformationTheory.VectorQuantization.SingularDecay
public import PaperLib.InformationTheory.VectorQuantization.ZadorLower
public import Mathlib.MeasureTheory.Measure.MutuallySingular
public import Mathlib.Order.LiminfLimsup

import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Graf–Luschgy's Regular Zador Theorem

Proves the sharp asymptotic limit of Graf–Luschgy's regular Zador theorem under a finite
`(r + δ)`-th moment for any finite Borel measure on $\mathbb{R}^d$ ($d \ge 1$) and any
positive-definite seminorm $N$, together with real-valued, `‖ξ‖ₑ`-moment, and
closed-convex-support corollaries (building on the hypercube/1D bridges in `SingularDecay` and the
universal `liminf` lower bound in `ZadorLower`).

## Main declarations

- Sharp asymptotic Zador theorem (`ℝ≥0∞`-valued and real-valued):
  `InformationTheory.tendsto_optQuantizationDistortion_zador`,
  `InformationTheory.tendsto_optQuantizationError_zador`,
  `InformationTheory.tendsto_realOptQuantizationDistortion_zador`,
  `InformationTheory.tendsto_realOptQuantizationError_zador`.
- Ambient Euclidean norm (`‖ξ‖ₑ`) variants:
  `InformationTheory.tendsto_optQuantizationDistortion_zador_of_enorm`,
  `InformationTheory.tendsto_optQuantizationError_zador_of_enorm`,
  `InformationTheory.tendsto_realOptQuantizationDistortion_zador_of_enorm`,
  `InformationTheory.tendsto_realOptQuantizationError_zador_of_enorm`.
- Closed convex codebook-support invariance and Zador corollaries:
  `InformationTheory.optQuantizationDistortion_edist_closedConvex_eq`,
  `InformationTheory.tendsto_optQuantizationDistortion_zador_edist_closedConvex`,
  `InformationTheory.tendsto_realOptQuantizationError_zador_edist_closedConvex`.

## References

- P. L. Zador, *Asymptotic quantization error of continuous signals and the quantization dimension*,
  IEEE Trans. Inform. Theory **28** (1982), 139–149.
- S. Graf and H. Luschgy, *Foundations of Quantization for Probability Distributions*,
  Lecture Notes in Math. **1730**, Springer, 2000, Section 6.2 (Theorem 6.2).
* Guillaume Boutoille, Gilles Pagès, *Zador Theorem for optimal quantization with respect to
  Bregman divergences*, arXiv:2604.02354 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Function MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

noncomputable section

namespace InformationTheory

section ZadorSharpLimit

private lemma rnDeriv_eq_ofReal_toReal_ae' {d : ℕ}
    (P : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure P] :
    (fun ξ ↦ ENNReal.ofReal (P.rnDeriv volume ξ).toReal) =ᵐ[volume] P.rnDeriv volume := by
  have hlt : ∀ᵐ ξ ∂volume, P.rnDeriv volume ξ < ⊤ := Measure.rnDeriv_lt_top P volume
  filter_upwards [hlt] with ξ hξ
  exact ENNReal.ofReal_toReal hξ.ne

private lemma integrable_toReal_rnDeriv_volume' {d : ℕ}
    (P : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure P] :
    Integrable (fun ξ ↦ (P.rnDeriv volume ξ).toReal) volume := by
  refine integrable_toReal_of_lintegral_ne_top
    (Measure.measurable_rnDeriv P volume).aemeasurable ?_
  exact (Measure.lintegral_rnDeriv_le.trans_lt (measure_lt_top P Set.univ)).ne

private lemma lintegral_rnDeriv_rpow_eq_ofReal_integral' {d : ℕ}
    (P : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure P] {p : ℝ} (hp : 0 ≤ p)
    (hint : ∫⁻ ξ, (P.rnDeriv volume ξ) ^ p ∂volume < ⊤) :
    ∫⁻ ξ, (P.rnDeriv volume ξ) ^ p ∂volume =
      ENNReal.ofReal (∫ ξ, (P.rnDeriv volume ξ).toReal ^ p) := by
  have hint_real : Integrable (fun ξ ↦ (P.rnDeriv volume ξ).toReal ^ p) volume := by
    refine ⟨Measurable.aestronglyMeasurable
      (((Measure.measurable_rnDeriv P volume).ennreal_toReal).pow_const p), ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    have hle : ∀ ξ : EuclideanSpace ℝ (Fin d),
        ‖(P.rnDeriv volume ξ).toReal ^ p‖ₑ ≤ (P.rnDeriv volume ξ) ^ p := fun ξ ↦ by
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg p),
        ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hp]
      exact ENNReal.rpow_le_rpow ENNReal.ofReal_toReal_le hp
    exact (lintegral_mono hle).trans_lt hint
  have h_ae : (fun ξ ↦ (P.rnDeriv volume ξ) ^ p) =ᵐ[volume]
      fun ξ ↦ ENNReal.ofReal ((P.rnDeriv volume ξ).toReal ^ p) := by
    filter_upwards [rnDeriv_eq_ofReal_toReal_ae' P] with ξ hξ
    rw [← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hp, hξ]
  rw [lintegral_congr_ae h_ae]
  exact (ofReal_integral_eq_lintegral_ofReal hint_real
    (ae_of_all _ fun _ ↦ Real.rpow_nonneg ENNReal.toReal_nonneg p)).symm

private lemma lintegral_rnDeriv_rpow_lt_top_of_seminorm_moment {d : ℕ}
    (N : Seminorm ℝ (EuclideanSpace ℝ (Fin d))) (hN : ∀ x, N x = 0 → x = 0)
    {r δ : ℝ} (hr : 0 < r) (hδ : 0 < δ)
    (P : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure P]
    (hmom : ∫⁻ ξ, ENNReal.ofReal (N ξ) ^ (r + δ) ∂P < ⊤) :
    ∫⁻ ξ, (P.rnDeriv volume ξ) ^ ((d : ℝ) / ((d : ℝ) + r)) ∂volume < ⊤ := by
  have hmom_e : ∫⁻ ξ, ‖ξ‖ₑ ^ (r + δ) ∂P < ⊤ :=
    (lintegral_seminorm_rpow_lt_top_iff_enorm N hN P (add_pos hr hδ).le).mp hmom
  simpa only [finrank_euclideanSpace_fin] using
    lintegral_rnDeriv_rpow_lt_top_of_moment P volume hr hδ hmom_e

private lemma withDensity_finset_sum {E ι : Type*} [MeasurableSpace E] (μ : Measure E)
    (s : Finset ι) (f : ι → E → ℝ≥0∞) (hf : ∀ i ∈ s, Measurable (f i)) :
    μ.withDensity (fun x ↦ ∑ i ∈ s, f i x) = ∑ i ∈ s, μ.withDensity (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    have hfun : (fun x ↦ f a x + ∑ i ∈ s, f i x) = f a + fun x ↦ ∑ i ∈ s, f i x := rfl
    rw [hfun, withDensity_add_left (hf a (Finset.mem_insert_self a s)),
      ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))]

private lemma finset_inf'_ofReal_seminorm' {d : ℕ}
    (N : Seminorm ℝ (EuclideanSpace ℝ (Fin d)))
    (Γ : Finset (EuclideanSpace ℝ (Fin d))) (hΓ : Γ.Nonempty)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    (Γ.inf' hΓ fun a ↦ seminormDist N ξ a) =
      ENNReal.ofReal (Γ.inf' hΓ fun a ↦ N (ξ - a)) := by
  induction hΓ using Finset.Nonempty.cons_induction with
  | singleton a => simp [seminormDist_apply]
  | cons a t _ ht ih =>
    rw [Finset.inf'_cons ht, ih, Finset.inf'_cons ht, seminormDist_apply, ENNReal.ofReal_min]

private lemma finset_inf'_const_mul' {α : Type*} {s : Finset α} (hs : s.Nonempty) {c : ℝ}
    (hc : 0 ≤ c) (f : α → ℝ) : s.inf' hs (fun a ↦ c * f a) = c * s.inf' hs f := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simp
  | cons a t _ ht ih => rw [Finset.inf'_cons ht, ih, Finset.inf'_cons ht, mul_min_of_nonneg _ _ hc]

private lemma optQuantizationDistortion_boxCell_le {d : ℕ}
    (N : Seminorm ℝ (EuclideanSpace ℝ (Fin d))) {r : ℝ} (hr : 0 ≤ r)
    (x0 : EuclideanSpace ℝ (Fin d)) {L : ℝ} (hL : 0 < L)
    {k : ℕ} (hk : 1 ≤ k) (j : Fin d → Fin k) (m : ℕ) :
    optQuantizationDistortion (seminormDist N) (volume.restrict (boxCell x0 L k j))
        Set.univ r m ≤
      ENNReal.ofReal ((L / k) ^ ((d : ℝ) + r)) * unitCubeOptDistortion d N r m := by
  classical
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
  let s : ℝ := L / k
  have hs : 0 < s := div_pos hL hk_pos
  let orig : EuclideanSpace ℝ (Fin d) :=
    WithLp.toLp 2 fun i : Fin d ↦ x0 i + ((j i : ℕ) : ℝ) * s
  let T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun u ↦ orig + s • u
  have hT_mp : MeasurePreserving T
      (ENNReal.ofReal (s ^ d) • (volume : Measure (EuclideanSpace ℝ (Fin d)))) volume := by
    refine (MeasureTheory.measurePreserving_add_left volume orig).comp
      ⟨(continuous_const_smul s).measurable, ?_⟩
    rw [Measure.map_smul _ (continuous_const_smul s).aemeasurable,
      Measure.map_addHaar_smul volume hs.ne', finrank_euclideanSpace_fin, abs_inv,
      abs_of_nonneg (pow_nonneg hs.le d), smul_smul, ← ENNReal.ofReal_mul (pow_nonneg hs.le d),
      mul_inv_cancel₀ (pow_ne_zero d hs.ne'), ENNReal.ofReal_one, one_smul]
  have hT_img : T '' unitCube d = boxClosed orig s := by
    ext ξ
    simp only [Set.mem_image, mem_unitCube_iff, mem_boxClosed_iff, Set.mem_Icc]
    refine ⟨fun ⟨u, hu, hEq⟩ i ↦ ?_, fun hξ ↦ ⟨s⁻¹ • (ξ - orig), fun i ↦ ?_, by
      ext i; simp only [T, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
      rw [← mul_assoc, mul_inv_cancel₀ hs.ne', one_mul, add_sub_cancel]⟩⟩
    · subst hEq; simp only [T, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      exact ⟨by nlinarith [(hu i).1], by nlinarith [(hu i).2]⟩
    · simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
      exact ⟨mul_nonneg (inv_nonneg.mpr hs.le) (by linarith [(hξ i).1]),
        by rw [← div_eq_inv_mul, div_le_one hs]; linarith [(hξ i).2]⟩
  have hcell_sub : boxCell x0 L k j ⊆ boxClosed orig s := fun ξ hξ i ↦ by
    have hji := hξ i
    simp only [Set.mem_Ico] at hji
    refine ⟨hji.1, hji.2.le.trans_eq ?_⟩
    dsimp [orig, s]
    push_cast
    ring
  rw [unitCubeOptDistortion_def, ENNReal.mul_iInf_of_ne
    (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hs _)).ne' ENNReal.ofReal_ne_top]
  refine le_iInf fun Γ₀ ↦ ?_
  rw [ENNReal.mul_iInf_of_ne
    (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hs _)).ne' ENNReal.ofReal_ne_top]
  refine le_iInf fun hΓ₀ ↦ ?_
  rw [ENNReal.mul_iInf_of_ne
    (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hs _)).ne' ENNReal.ofReal_ne_top]
  refine le_iInf fun hcard ↦ ?_
  let Γ : Finset (EuclideanSpace ℝ (Fin d)) := Γ₀.image T
  have hΓ : Γ.Nonempty := hΓ₀.image T
  have hΓ_card : Γ.card ≤ m := Finset.card_image_le.trans hcard
  have hdist_eq : ∀ u : EuclideanSpace ℝ (Fin d),
      (Γ.inf' hΓ fun a ↦ seminormDist N (T u) a) ^ r =
      ENNReal.ofReal (s ^ r) * ENNReal.ofReal ((Γ₀.inf' hΓ₀ fun b ↦ N (u - b)) ^ r) := fun u ↦ by
    have hsc : ∀ b, N (T u - T b) = s * N (u - b) := fun b ↦ by
      rw [show T u - T b = s • (u - b) by
        ext i; simp only [T, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring,
        map_smul_eq_mul, Real.norm_of_nonneg hs.le]
    have hnn' : 0 ≤ Γ₀.inf' hΓ₀ fun b ↦ N (u - b) := by
      obtain ⟨b, _, hb⟩ := Finset.exists_mem_eq_inf' hΓ₀ fun b ↦ N (u - b)
      rw [hb]; exact apply_nonneg N _
    have hinf_eq : (Γ.inf' hΓ fun a ↦ N (T u - a)) = s * (Γ₀.inf' hΓ₀ fun b ↦ N (u - b)) := by
      dsimp [Γ]
      rw [Finset.inf'_image]
      dsimp only [Function.comp_def]
      simp_rw [hsc]
      exact finset_inf'_const_mul' hΓ₀ hs.le _
    rw [finset_inf'_ofReal_seminorm' N Γ hΓ (T u), hinf_eq,
      ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hs.le hnn') hr, Real.mul_rpow hs.le hnn',
      ENNReal.ofReal_mul (Real.rpow_nonneg hs.le r)]
  refine (optQuantizationDistortion_le_of_subset (seminormDist N)
    (volume.restrict (boxCell x0 L k j)) Set.univ r (Set.subset_univ _) hΓ hΓ_card).trans ?_
  rw [quantizationDistortion_of_nonempty _ _ _ hΓ]
  calc ∫⁻ ξ in boxCell x0 L k j, (Γ.inf' hΓ fun a ↦ seminormDist N ξ a) ^ r ∂volume
    _ ≤ ∫⁻ ξ in boxClosed orig s, (Γ.inf' hΓ fun a ↦ seminormDist N ξ a) ^ r ∂volume :=
        lintegral_mono_set hcell_sub
    _ = ENNReal.ofReal (s ^ d) *
          ∫⁻ u in unitCube d, (Γ.inf' hΓ fun a ↦ seminormDist N (T u) a) ^ r ∂volume := by
        rw [← hT_img, ← hT_mp.setLIntegral_comp_emb
          ((Homeomorph.addLeft orig).measurableEmbedding.comp
            (measurableEmbedding_const_smul₀ hs.ne')) _ (unitCube d),
          Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul]
    _ = ENNReal.ofReal (s ^ d) * (ENNReal.ofReal (s ^ r) * unitCubeQuantDistortion N r Γ₀ hΓ₀) := by
        simp_rw [hdist_eq]
        have hmeas : Measurable fun u : EuclideanSpace ℝ (Fin d) ↦
            ENNReal.ofReal ((Γ₀.inf' hΓ₀ fun b ↦ N (u - b)) ^ r) :=
          (continuous_finset_inf'_seminorm N Γ₀ hΓ₀).measurable.pow_const r |>.ennreal_ofReal
        rw [lintegral_const_mul _ hmeas, unitCubeQuantDistortion_def, unitCubeMeasure_def]
    _ = ENNReal.ofReal (s ^ ((d : ℝ) + r)) * unitCubeQuantDistortion N r Γ₀ hΓ₀ := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (pow_nonneg hs.le d),
          ← Real.rpow_natCast s d, ← Real.rpow_add hs]

private lemma tendsto_lintegral_compl_symmBox {d : ℕ}
    (N : Seminorm ℝ (EuclideanSpace ℝ (Fin d))) (s : ℝ)
    (P : Measure (EuclideanSpace ℝ (Fin d)))
    (hmom : ∫⁻ ξ, ENNReal.ofReal (N ξ) ^ s ∂P < ⊤) :
    Tendsto (fun R : ℕ ↦
        ∫⁻ ξ in (symmBox d ((R : ℝ) + 1))ᶜ, ENNReal.ofReal (N ξ) ^ s ∂P)
      atTop (𝓝 0) := by
  let bound : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun ξ ↦ ENNReal.ofReal (N ξ) ^ s
  let F : ℕ → EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun R ξ ↦
    (symmBox d ((R : ℝ) + 1))ᶜ.indicator bound ξ
  have hF_meas : ∀ R : ℕ, Measurable (F R) := fun R ↦
    (((continuous_seminorm N).measurable.ennreal_ofReal).pow_const s).indicator
      (by rw [symmBox_eq_boxClosed]; exact (measurableSet_boxClosed _ _).compl)
  have hF_le : ∀ R : ℕ, ∀ᵐ ξ ∂P, F R ξ ≤ bound ξ := fun R ↦
    ae_of_all _ fun ξ ↦ Set.indicator_le_self _ _ ξ
  have hF_tend : ∀ᵐ ξ ∂P, Tendsto (fun R ↦ F R ξ) atTop (𝓝 0) := by
    refine ae_of_all _ fun ξ ↦ ?_
    obtain ⟨R₀, hR₀⟩ := exists_nat_ge ‖ξ‖
    refine tendsto_atTop_of_eventually_const (i₀ := R₀) fun R hR ↦ ?_
    have hmem : ξ ∈ symmBox d ((R : ℝ) + 1) := fun i ↦ by
      have hpi : |ξ i| ≤ ‖ξ‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le ξ i
      have habs : |ξ i| ≤ (R : ℝ) + 1 :=
        hpi.trans (hR₀.trans (by exact_mod_cast hR.trans (Nat.le_succ R)))
      exact abs_le.mp habs
    simp [F, hmem]
  have htend := tendsto_lintegral_of_dominated_convergence bound hF_meas hF_le hmom.ne hF_tend
  rw [lintegral_zero] at htend
  refine htend.congr' (Eventually.of_forall fun R ↦ ?_)
  rw [lintegral_indicator (by rw [symmBox_eq_boxClosed]; exact (measurableSet_boxClosed _ _).compl)]

private lemma tendsto_floor_mul {θ : ℝ} (hθ : 0 < θ) :
    Tendsto (fun n : ℕ ↦ Nat.floor (θ * (n : ℝ))) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro b
  obtain ⟨N₀, hN₀⟩ := exists_nat_ge ((b : ℝ) / θ)
  refine ⟨N₀, fun n hn ↦ Nat.le_floor ?_⟩
  have h1 : (b : ℝ) ≤ θ * (n : ℝ) := (div_le_iff₀' hθ).mp (hN₀.trans (by exact_mod_cast hn))
  exact_mod_cast h1

private lemma tendsto_nat_div_floor_mul {θ : ℝ} (hθ : 0 < θ) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) / (Nat.floor (θ * (n : ℝ)) : ℝ)) atTop (𝓝 θ⁻¹) := by
  have h_fl_div : Tendsto (fun n : ℕ ↦ (Nat.floor (θ * (n : ℝ)) : ℝ) / (n : ℝ)) atTop (𝓝 θ) := by
    have hev : ∀ᶠ n : ℕ in atTop,
        θ - (n : ℝ)⁻¹ ≤ (Nat.floor (θ * (n : ℝ)) : ℝ) / (n : ℝ) ∧
          (Nat.floor (θ * (n : ℝ)) : ℝ) / (n : ℝ) ≤ θ := by
      filter_upwards [eventually_ge_atTop 1] with n hn1
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
      have h1 : θ * (n : ℝ) - 1 < (Nat.floor (θ * (n : ℝ)) : ℝ) := by
        linarith [Nat.lt_floor_add_one (θ * (n : ℝ))]
      have h2 : (Nat.floor (θ * (n : ℝ)) : ℝ) ≤ θ * (n : ℝ) := Nat.floor_le (by positivity)
      exact ⟨by rw [le_div_iff₀ hn_pos]; nlinarith [mul_inv_cancel₀ hn_pos.ne'],
        by rw [div_le_iff₀ hn_pos]; linarith⟩
    have hlow : Tendsto (fun n : ℕ ↦ θ - (n : ℝ)⁻¹) atTop (𝓝 θ) := by
      simpa using tendsto_const_nhds.sub
        ((tendsto_inv_atTop_zero (𝕜 := ℝ)).comp tendsto_natCast_atTop_atTop)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds
      (hev.mono fun _ h ↦ h.1) (hev.mono fun _ h ↦ h.2)
  have hinv := h_fl_div.inv₀ hθ.ne'
  refine hinv.congr' ?_
  filter_upwards [eventually_ge_atTop 1, (tendsto_floor_mul hθ).eventually_ge_atTop 1] with n _ _
  rw [inv_div]

private lemma eventually_pierce_floor_le {d : ℕ} (hd : 1 ≤ d)
    (N : Seminorm ℝ (EuclideanSpace ℝ (Fin d))) (hN : ∀ x, N x = 0 → x = 0)
    {r δ θ C_P M_real η_q : ℝ} (hr : 0 < r) (hδ : 0 < δ) (hθ : 0 < θ)
    (hCP : 0 < C_P) (hM_nn : 0 ≤ M_real)
    (hpierce : ∀ (μ : Measure (EuclideanSpace ℝ (Fin d))), μ Set.univ ≤ 1 →
      ∀ n : ℕ, 1 ≤ n → optQuantizationDistortion (seminormDist N) μ Set.univ r n ≤
        ENNReal.ofReal (C_P ^ r) * ENNReal.ofReal ((n : ℝ) ^ (-r / (d : ℝ))) *
          (∫⁻ ξ, ENNReal.ofReal (N ξ) ^ (r * (1 + δ / r)) ∂μ) ^ (1 / (1 + δ / r)))
    (ν : Measure (EuclideanSpace ℝ (Fin d))) (hν_le1 : ν Set.univ ≤ 1)
    (hν_mom : ∫⁻ ξ, ENNReal.ofReal (N ξ) ^ (r * (1 + δ / r)) ∂ν ≤ ENNReal.ofReal M_real)
    (h_bd : C_P ^ r * (2 / θ) ^ (r / (d : ℝ)) * M_real ^ (r / (r + δ)) ≤ η_q) :
    ∀ᶠ n : ℕ in atTop,
      ENNReal.ofReal ((n : ℝ) ^ (r / (d : ℝ))) *
        optQuantizationDistortion (seminormDist N) ν Set.univ r
          (Nat.floor (θ * (n : ℝ))) ≤ ENNReal.ofReal η_q := by
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
  have _ := hN
  have h_inv : 1 / (1 + δ / r) = r / (r + δ) := by
    field_simp [hr.ne', (add_pos hr hδ).ne']
  have hev_ratio : ∀ᶠ n : ℕ in atTop,
      (n : ℝ) / (Nat.floor (θ * (n : ℝ)) : ℝ) ≤ 2 / θ := by
    have hlt : θ⁻¹ < 2 / θ := by
      rw [inv_eq_one_div, div_lt_div_iff_of_pos_right hθ]; norm_num
    exact ((tendsto_nat_div_floor_mul hθ).eventually (gt_mem_nhds hlt)).mono fun _ h ↦ h.le
  filter_upwards [eventually_ge_atTop 1, (tendsto_floor_mul hθ).eventually_ge_atTop 1,
    hev_ratio] with n hn1 hn2 hratio
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
  have hn2_pos : (0 : ℝ) < (Nat.floor (θ * (n : ℝ)) : ℝ) := by exact_mod_cast hn2
  have hp := hpierce ν hν_le1 (Nat.floor (θ * (n : ℝ))) hn2
  rw [h_inv] at hp
  calc ENNReal.ofReal ((n : ℝ) ^ (r / (d : ℝ))) *
        optQuantizationDistortion (seminormDist N) ν Set.univ r (Nat.floor (θ * (n : ℝ)))
    _ ≤ ENNReal.ofReal ((n : ℝ) ^ (r / (d : ℝ))) *
          (ENNReal.ofReal (C_P ^ r) *
            ENNReal.ofReal (((Nat.floor (θ * (n : ℝ)) : ℝ)) ^ (-r / (d : ℝ))) *
            ENNReal.ofReal (M_real ^ (r / (r + δ)))) := by
        refine mul_le_mul_right (hp.trans (mul_le_mul_right ?_ _)) _
        rw [← ENNReal.ofReal_rpow_of_nonneg hM_nn (by positivity)]
        exact ENNReal.rpow_le_rpow hν_mom (by positivity)
    _ = ENNReal.ofReal (C_P ^ r * ((n : ℝ) / (Nat.floor (θ * (n : ℝ)) : ℝ)) ^ (r / (d : ℝ)) *
          M_real ^ (r / (r + δ))) := by
        rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hCP.le r),
          ← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg hCP.le r)
            (Real.rpow_nonneg hn2_pos.le _)),
          ← ENNReal.ofReal_mul (Real.rpow_nonneg hn_pos.le _)]
        congr 1
        rw [Real.div_rpow hn_pos.le hn2_pos.le, neg_div, Real.rpow_neg hn2_pos.le,
          div_eq_mul_inv]
        ring
    _ ≤ ENNReal.ofReal (C_P ^ r * (2 / θ) ^ (r / (d : ℝ)) * M_real ^ (r / (r + δ))) := by
        refine ENNReal.ofReal_le_ofReal ?_
        gcongr
    _ ≤ ENNReal.ofReal η_q := ENNReal.ofReal_le_ofReal h_bd

private lemma eventually_boxCell_sum_opt_le {d : ℕ} (hd : 1 ≤ d)
    (N : Seminorm ℝ (EuclideanSpace ℝ (Fin d))) {r θ : ℝ} (hr : 0 < r)
    (hθ_pos : 0 < θ) (hθ_lt : 3 * θ < 1 / 2)
    (x0 : EuclideanSpace ℝ (Fin d)) {L : ℝ} (hL_pos : 0 < L) {k : ℕ} (hk1 : 1 ≤ k)
    (c : (Fin d → Fin k) → ℝ) (hc_nn : ∀ j, 0 ≤ c j)
    (ν₁ : Measure (EuclideanSpace ℝ (Fin d)))
    (hν₁_eq : ν₁ = ∑ j : Fin d → Fin k,
      ENNReal.ofReal (c j) • volume.restrict (boxCell x0 L k j))
    {M_bound : ℝ}
    (hM_lt : (1 - 3 * θ) ^ (-r / (d : ℝ)) * hypercubeConstant d N r *
      (∑ j : Fin d → Fin k, c j ^ ((d : ℝ) / ((d : ℝ) + r)) * (L / k) ^ d) ^
        (((d : ℝ) + r) / (d : ℝ)) < M_bound) :
    ∀ᶠ n : ℕ in atTop,
      ENNReal.ofReal ((n : ℝ) ^ (r / (d : ℝ))) *
        optQuantizationDistortion (seminormDist N) ν₁ Set.univ r
          (n - 3 * Nat.floor (θ * (n : ℝ))) ≤
        ENNReal.ofReal M_bound := by
  classical
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
  let p : ℝ := (d : ℝ) / ((d : ℝ) + r)
  let q : ℝ := ((d : ℝ) + r) / (d : ℝ)
  have hp_pos : 0 < p := by positivity
  have h13θ_pos : 0 < 1 - 3 * θ := by linarith
  let J : Finset (Fin d → Fin k) := Finset.univ.filter fun j ↦ 0 < c j
  have hν₁_J : ν₁ = ∑ j ∈ J, ENNReal.ofReal (c j) • volume.restrict (boxCell x0 L k j) := by
    rw [hν₁_eq, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j ↦ 0 < c j)]
    have hzero : ∑ j ∈ Finset.univ.filter (fun j ↦ ¬ 0 < c j),
        ENNReal.ofReal (c j) • volume.restrict (boxCell x0 L k j) = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        simp [ENNReal.ofReal_of_nonpos (not_lt.mp (Finset.mem_filter.mp hj).2)]
    rw [hzero, add_zero]
  by_cases hJ_ne : J.Nonempty
  · let η_cell : ℝ := L / k
    have hη_cell_pos : 0 < η_cell := div_pos hL_pos (by exact_mod_cast hk1)
    let w : (Fin d → Fin k) → ℝ := fun j ↦ c j * η_cell ^ ((d : ℝ) + r)
    have hw_pos : ∀ j ∈ J, 0 < w j := fun j hj ↦
      mul_pos (Finset.mem_filter.mp hj).2 (Real.rpow_pos_of_pos hη_cell_pos _)
    let S_w : ℝ := ∑ j ∈ J, w j ^ p
    have hSw_pos : 0 < S_w :=
      Finset.sum_pos (fun j hj ↦ Real.rpow_pos_of_pos (hw_pos j hj) p) hJ_ne
    have hSw_eq : S_w = ∑ j : Fin d → Fin k, c j ^ p * (L / k) ^ d := by
      dsimp [S_w]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j ↦ 0 < c j)]
      have hzero : ∑ j ∈ Finset.univ.filter (fun j ↦ ¬ 0 < c j),
          c j ^ p * (L / k) ^ d = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by
          have hc0 : c j = 0 := le_antisymm (not_lt.mp (Finset.mem_filter.mp hj).2) (hc_nn j)
          simp [hc0, Real.zero_rpow hp_pos.ne']
      rw [hzero, add_zero]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp [w, η_cell]
      rw [Real.mul_rpow (hc_nn j) (Real.rpow_nonneg hη_cell_pos.le _),
        ← Real.rpow_mul hη_cell_pos.le,
        show ((d : ℝ) + r) * p = d from by dsimp [p]; field_simp [(add_pos hd_pos hr).ne'],
        Real.rpow_natCast]
    let q_j : (Fin d → Fin k) → ℝ := fun j ↦ w j ^ p / S_w
    have hqj_pos : ∀ j ∈ J, 0 < q_j j := fun j hj ↦
      div_pos (Real.rpow_pos_of_pos (hw_pos j hj) p) hSw_pos
    have hqj_sum : ∑ j ∈ J, q_j j = 1 := by
      simp only [q_j, ← Finset.sum_div]; exact div_self hSw_pos.ne'
    let n₁_fn : ℕ → ℕ := fun n ↦ n - 3 * Nat.floor (θ * (n : ℝ))
    have hev_n_ge_3 : ∀ᶠ n : ℕ in atTop, 3 * Nat.floor (θ * (n : ℝ)) ≤ n := by
      filter_upwards [eventually_ge_atTop 1] with n _
      have hfl_le : (Nat.floor (θ * (n : ℝ)) : ℝ) ≤ θ * (n : ℝ) := Nat.floor_le (by positivity)
      exact_mod_cast (by nlinarith : (3 * (Nat.floor (θ * (n : ℝ)) : ℝ)) ≤ (n : ℝ))
    have hn₁_div_n : Tendsto (fun n : ℕ ↦ (n₁_fn n : ℝ) / (n : ℝ))
        atTop (𝓝 (1 - 3 * θ)) := by
      have hev : ∀ᶠ n : ℕ in atTop,
          1 - 3 * θ ≤ (n₁_fn n : ℝ) / (n : ℝ) ∧
            (n₁_fn n : ℝ) / (n : ℝ) ≤ 1 - 3 * θ + 3 * (n : ℝ)⁻¹ := by
        filter_upwards [eventually_ge_atTop 1, hev_n_ge_3] with n hn1 hsub_le
        have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
        have hfl_le : (Nat.floor (θ * (n : ℝ)) : ℝ) ≤ θ * (n : ℝ) := Nat.floor_le (by positivity)
        have hfl_gt : θ * (n : ℝ) - 1 < (Nat.floor (θ * (n : ℝ)) : ℝ) := by
          linarith [Nat.lt_floor_add_one (θ * (n : ℝ))]
        have hcast : (n₁_fn n : ℝ) = (n : ℝ) - 3 * (Nat.floor (θ * (n : ℝ)) : ℝ) := by
          dsimp [n₁_fn]; rw [Nat.cast_sub hsub_le, Nat.cast_mul, Nat.cast_ofNat]
        rw [hcast]
        exact ⟨by rw [le_div_iff₀ hn_pos]; nlinarith,
          by rw [div_le_iff₀ hn_pos]; nlinarith [mul_inv_cancel₀ hn_pos.ne']⟩
      have hhi : Tendsto (fun n : ℕ ↦ 1 - 3 * θ + 3 * (n : ℝ)⁻¹) atTop (𝓝 (1 - 3 * θ)) := by
        simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul
          ((tendsto_inv_atTop_zero (𝕜 := ℝ)).comp tendsto_natCast_atTop_atTop))
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhi
        (hev.mono fun _ h ↦ h.1) (hev.mono fun _ h ↦ h.2)
    have hn₁_top : Tendsto n₁_fn atTop atTop := by
      rw [tendsto_atTop_atTop]
      intro b
      obtain ⟨N₀, hN₀⟩ := exists_nat_ge ((b : ℝ) / (1 - 3 * θ))
      refine ⟨max 1 N₀, fun n hn ↦ ?_⟩
      have hfl_le : (Nat.floor (θ * (n : ℝ)) : ℝ) ≤ θ * (n : ℝ) := Nat.floor_le (by positivity)
      have hsub_le : 3 * Nat.floor (θ * (n : ℝ)) ≤ n := by
        exact_mod_cast (by nlinarith : (3 * (Nat.floor (θ * (n : ℝ)) : ℝ)) ≤ (n : ℝ))
      have hbn : (b : ℝ) ≤ (1 - 3 * θ) * (n : ℝ) :=
        (div_le_iff₀' h13θ_pos).mp (hN₀.trans (by exact_mod_cast (le_max_right 1 N₀).trans hn))
      have hcast : (n₁_fn n : ℝ) = (n : ℝ) - 3 * (Nat.floor (θ * (n : ℝ)) : ℝ) := by
        dsimp [n₁_fn]; rw [Nat.cast_sub hsub_le, Nat.cast_mul, Nat.cast_ofNat]
      exact_mod_cast (by linarith : (b : ℝ) ≤ (n₁_fn n : ℝ))
    let n₁j : (Fin d → Fin k) → ℕ → ℕ := fun j n ↦ Nat.floor (q_j j * (n₁_fn n : ℝ))
    have h_nj_top : ∀ j ∈ J, Tendsto (n₁j j) atTop atTop := fun j hj ↦ by
      rw [tendsto_atTop_atTop]
      intro b
      obtain ⟨N₁, hN₁⟩ := exists_nat_ge ((b : ℝ) / q_j j)
      obtain ⟨N₂, hN₂⟩ := (tendsto_atTop_atTop.mp hn₁_top) N₁
      refine ⟨N₂, fun n hn ↦ Nat.le_floor ?_⟩
      have h1 : (b : ℝ) / q_j j ≤ (n₁_fn n : ℝ) := hN₁.trans (by exact_mod_cast hN₂ n hn)
      exact_mod_cast ((div_le_iff₀' (hqj_pos j hj)).mp h1)
    have h_n_div_nj : ∀ j ∈ J,
        Tendsto (fun n : ℕ ↦ (n : ℝ) / (n₁j j n : ℝ)) atTop
          (𝓝 (((1 - 3 * θ) * q_j j)⁻¹)) := fun j hj ↦ by
      have h_ratio_j : Tendsto (fun n : ℕ ↦ (n₁j j n : ℝ) / (n₁_fn n : ℝ)) atTop (𝓝 (q_j j)) := by
        have hev : ∀ᶠ n : ℕ in atTop,
            q_j j - (n₁_fn n : ℝ)⁻¹ ≤ (n₁j j n : ℝ) / (n₁_fn n : ℝ) ∧
              (n₁j j n : ℝ) / (n₁_fn n : ℝ) ≤ q_j j := by
          filter_upwards [hn₁_top.eventually_ge_atTop 1] with n hn1
          have hn_pos : (0 : ℝ) < n₁_fn n := by exact_mod_cast hn1
          have h1 : q_j j * (n₁_fn n : ℝ) - 1 < (n₁j j n : ℝ) := by
            linarith [Nat.lt_floor_add_one (q_j j * (n₁_fn n : ℝ))]
          have h2 : (n₁j j n : ℝ) ≤ q_j j * (n₁_fn n : ℝ) :=
            Nat.floor_le (mul_nonneg (hqj_pos j hj).le (Nat.cast_nonneg _))
          exact ⟨by rw [le_div_iff₀ hn_pos]; nlinarith [mul_inv_cancel₀ hn_pos.ne'],
            by rw [div_le_iff₀ hn_pos]; linarith⟩
        have hlow_j : Tendsto (fun n : ℕ ↦ q_j j - (n₁_fn n : ℝ)⁻¹) atTop (𝓝 (q_j j)) := by
          simpa using tendsto_const_nhds.sub
            ((tendsto_inv_atTop_zero (𝕜 := ℝ)).comp (tendsto_natCast_atTop_atTop.comp hn₁_top))
        exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_j tendsto_const_nhds
          (hev.mono fun _ h ↦ h.1) (hev.mono fun _ h ↦ h.2)
      refine ((hn₁_div_n.mul h_ratio_j).inv₀ (mul_pos h13θ_pos (hqj_pos j hj)).ne').congr' ?_
      filter_upwards [eventually_ge_atTop 1, hn₁_top.eventually_ge_atTop 1,
        (h_nj_top j hj).eventually_ge_atTop 1] with n hn0 hn1 hnj1
      have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hn1_ne : (n₁_fn n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hnj_ne : (n₁j j n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hn_ne, hn1_ne, hnj_ne]
    let B_j : (Fin d → Fin k) → ℕ → ℝ≥0∞ := fun j n ↦
      ENNReal.ofReal (((n : ℝ) / (n₁j j n : ℝ)) ^ (r / (d : ℝ)) * w j) *
        (ENNReal.ofReal ((n₁j j n : ℝ) ^ (r / (d : ℝ))) *
          unitCubeOptDistortion d N r (n₁j j n))
    have h_Bj_tend : ∀ j ∈ J, Tendsto (B_j j) atTop
        (𝓝 (ENNReal.ofReal ((((1 - 3 * θ) * q_j j)⁻¹) ^ (r / (d : ℝ)) * w j) *
          hypercubeConstantENNReal d N r)) := fun j hj ↦ by
      have h_left : Tendsto (fun n : ℕ ↦
          ENNReal.ofReal (((n : ℝ) / (n₁j j n : ℝ)) ^ (r / (d : ℝ)) * w j))
          atTop (𝓝 (ENNReal.ofReal ((((1 - 3 * θ) * q_j j)⁻¹) ^ (r / (d : ℝ)) * w j))) := by
        have hrpow := ((ContinuousAt.rpow continuousAt_id (continuousAt_const (y := r / (d : ℝ)))
          (Or.inl (inv_pos.mpr (mul_pos h13θ_pos (hqj_pos j hj))).ne')).tendsto).comp
            (h_n_div_nj j hj)
        have hcomp := (ENNReal.continuous_ofReal.tendsto _).comp (hrpow.mul_const (w j))
        simpa only [Function.comp_def, id_eq] using hcomp
      have h_right : Tendsto (fun n : ℕ ↦
          ENNReal.ofReal ((n₁j j n : ℝ) ^ (r / (d : ℝ))) *
            unitCubeOptDistortion d N r (n₁j j n))
          atTop (𝓝 (hypercubeConstantENNReal d N r)) :=
        (tendsto_unitCubeOptDistortion_ennreal hd N hr).comp (h_nj_top j hj)
      exact ENNReal.Tendsto.mul h_left (Or.inr (hypercubeConstantENNReal_lt_top N hr).ne) h_right
        (Or.inr ENNReal.ofReal_ne_top)
    have h_term_nn : ∀ j ∈ J,
        0 ≤ (((1 - 3 * θ) * q_j j)⁻¹) ^ (r / (d : ℝ)) * w j := fun j hj ↦
      mul_nonneg (Real.rpow_nonneg (inv_nonneg.mpr (mul_nonneg h13θ_pos.le (hqj_pos j hj).le)) _)
        (hw_pos j hj).le
    have h_sum_lim_eq : (∑ j ∈ J,
        ENNReal.ofReal ((((1 - 3 * θ) * q_j j)⁻¹) ^ (r / (d : ℝ)) * w j) *
          hypercubeConstantENNReal d N r) =
        ENNReal.ofReal ((1 - 3 * θ) ^ (-r / (d : ℝ)) * hypercubeConstant d N r *
          (∑ j : Fin d → Fin k, c j ^ p * (L / k) ^ d) ^ q) := by
      rw [← Finset.sum_mul, ← ofReal_hypercubeConstant N hr,
        ← ENNReal.ofReal_sum_of_nonneg h_term_nn,
        ← ENNReal.ofReal_mul (Finset.sum_nonneg h_term_nn)]
      congr 1
      have h_term : ∀ j ∈ J,
          (((1 - 3 * θ) * q_j j)⁻¹) ^ (r / (d : ℝ)) * w j =
          (1 - 3 * θ) ^ (-r / (d : ℝ)) * (S_w ^ (r / (d : ℝ)) * w j ^ p) := fun j hj ↦ by
        have hqj_nn : 0 ≤ q_j j := (hqj_pos j hj).le
        have hwj_pos : 0 < w j := hw_pos j hj
        have hexp : p * (-r / (d : ℝ)) + 1 = p := by
          dsimp [p]; field_simp [hd_pos.ne', (add_pos hd_pos hr).ne']; ring
        rw [← Real.rpow_neg_one, ← Real.rpow_mul (by positivity),
          show (-1 : ℝ) * (r / (d : ℝ)) = -r / (d : ℝ) by ring,
          Real.mul_rpow h13θ_pos.le hqj_nn]
        have hq_rpow :
            q_j j ^ (-r / (d : ℝ)) = S_w ^ (r / (d : ℝ)) * w j ^ (p * (-r / (d : ℝ))) := by
          dsimp [q_j]
          rw [Real.div_rpow (Real.rpow_nonneg hwj_pos.le p) hSw_pos.le,
            ← Real.rpow_mul hwj_pos.le, div_eq_mul_inv, ← Real.rpow_neg hSw_pos.le,
            neg_div, neg_neg, mul_comm]
        rw [hq_rpow, mul_assoc, mul_assoc, ← Real.rpow_add_one hwj_pos.ne', hexp]
      rw [Finset.sum_congr rfl h_term, ← Finset.mul_sum, ← Finset.mul_sum]
      have hSw_q : S_w ^ (r / (d : ℝ)) * S_w =
          (∑ j : Fin d → Fin k, c j ^ p * (L / k) ^ d) ^ q := by
        rw [← Real.rpow_add_one hSw_pos.ne',
          show r / (d : ℝ) + 1 = q by dsimp [q]; field_simp [hd_pos.ne']; ring, hSw_eq]
      rw [hSw_q]
      ring
    have h_sum_tend_gen : ∀ s : Finset (Fin d → Fin k), (∀ j ∈ s, j ∈ J) →
        Tendsto (fun n : ℕ ↦ ∑ j ∈ s, B_j j n) atTop
          (𝓝 (∑ j ∈ s, ENNReal.ofReal ((((1 - 3 * θ) * q_j j)⁻¹) ^ (r / (d : ℝ)) * w j) *
            hypercubeConstantENNReal d N r)) := by
      intro s hs
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        simp only [Finset.sum_insert ha]
        exact (h_Bj_tend a (hs a (Finset.mem_insert_self a s))).add
          (ih fun j hj ↦ hs j (Finset.mem_insert_of_mem hj))
    have h_sum_tend : Tendsto (fun n : ℕ ↦ ∑ j ∈ J, B_j j n) atTop
        (𝓝 (ENNReal.ofReal ((1 - 3 * θ) ^ (-r / (d : ℝ)) * hypercubeConstant d N r *
          (∑ j : Fin d → Fin k, c j ^ p * (L / k) ^ d) ^ q))) := by
      rw [← h_sum_lim_eq]
      exact h_sum_tend_gen J fun _ hj ↦ hj
    have hM_pos : 0 < M_bound := by
      have hQ_nn : 0 ≤ hypercubeConstant d N r := by
        rw [hypercubeConstant_def]; exact ENNReal.toReal_nonneg
      have hsum_nn : 0 ≤ ∑ j : Fin d → Fin k, c j ^ p * (L / k) ^ d :=
        Finset.sum_nonneg fun j _ ↦
          mul_nonneg (Real.rpow_nonneg (hc_nn j) p) (pow_nonneg hη_cell_pos.le d)
      exact (mul_nonneg (mul_nonneg (Real.rpow_nonneg h13θ_pos.le _) hQ_nn)
        (Real.rpow_nonneg hsum_nn q)).trans_lt hM_lt
    have hev_sum_le := (h_sum_tend.eventually (gt_mem_nhds
      ((ENNReal.ofReal_lt_ofReal_iff hM_pos).mpr hM_lt))).mono fun _ h ↦ h.le
    have hev_nj_ge1 : ∀ᶠ n : ℕ in atTop, ∀ j ∈ J, 1 ≤ n₁j j n := by
      rw [eventually_all_finset]
      exact fun j hj ↦ (h_nj_top j hj).eventually_ge_atTop 1
    filter_upwards [eventually_ge_atTop 1, hn₁_top.eventually_ge_atTop 1, hev_nj_ge1,
      hev_sum_le] with n hn1 _ hnj1 hsum_le
    have hsum_nj_le : ∑ j ∈ J, n₁j j n ≤ n₁_fn n := by
      have h_real : (∑ j ∈ J, (n₁j j n : ℝ)) ≤ (n₁_fn n : ℝ) := by
        calc ∑ j ∈ J, (n₁j j n : ℝ)
          _ ≤ ∑ j ∈ J, q_j j * (n₁_fn n : ℝ) :=
            Finset.sum_le_sum fun j hj ↦
              Nat.floor_le (mul_nonneg (hqj_pos j hj).le (Nat.cast_nonneg _))
          _ = (∑ j ∈ J, q_j j) * (n₁_fn n : ℝ) := (Finset.sum_mul _ _ _).symm
          _ = (n₁_fn n : ℝ) := by rw [hqj_sum, one_mul]
      exact_mod_cast h_real
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
    calc ENNReal.ofReal ((n : ℝ) ^ (r / (d : ℝ))) *
          optQuantizationDistortion (seminormDist N) ν₁ Set.univ r (n₁_fn n)
      _ ≤ ENNReal.ofReal ((n : ℝ) ^ (r / (d : ℝ))) *
            optQuantizationDistortion (seminormDist N) ν₁ Set.univ r (∑ j ∈ J, n₁j j n) :=
          mul_le_mul_right (optQuantizationDistortion_antitone_card _ _ _ _ hsum_nj_le) _
      _ ≤ ENNReal.ofReal ((n : ℝ) ^ (r / (d : ℝ))) *
            ∑ j ∈ J, optQuantizationDistortion (seminormDist N)
              (ENNReal.ofReal (c j) • volume.restrict (boxCell x0 L k j)) Set.univ r (n₁j j n) := by
          rw [hν₁_J]
          exact mul_le_mul_right (optQuantizationDistortion_sum_le _ _ J hJ_ne Set.univ hr.le _) _
      _ ≤ ENNReal.ofReal ((n : ℝ) ^ (r / (d : ℝ))) *
            ∑ j ∈ J, ENNReal.ofReal (c j) * (ENNReal.ofReal (η_cell ^ ((d : ℝ) + r)) *
              unitCubeOptDistortion d N r (n₁j j n)) := by
          refine mul_le_mul_right (Finset.sum_le_sum fun j hj ↦ ?_) _
          have hcj_pos : 0 < c j := (Finset.mem_filter.mp hj).2
          rw [optQuantizationDistortion_smul_measure _ _ _
            (ENNReal.ofReal_pos.mpr hcj_pos).ne' ENNReal.ofReal_ne_top]
          exact mul_le_mul_right (optQuantizationDistortion_boxCell_le N hr.le x0 hL_pos hk1 j _) _
      _ = ∑ j ∈ J, B_j j n := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hnj_pos : (0 : ℝ) < n₁j j n := by exact_mod_cast hnj1 j hj
          dsimp [B_j, w]
          rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg hn_pos.le _),
            ← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg hn_pos.le _) (hc_nn j)),
            ← mul_assoc, ← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg (div_nonneg hn_pos.le
              hnj_pos.le) _) (mul_nonneg (hc_nn j) (Real.rpow_nonneg hη_cell_pos.le _))),
            Real.div_rpow hn_pos.le hnj_pos.le]
          congr 1
          field_simp [(Real.rpow_pos_of_pos hnj_pos _).ne']
      _ ≤ ENNReal.ofReal M_bound := hsum_le
  · rw [Finset.not_nonempty_iff_eq_empty] at hJ_ne
    have hν₁_zero : ν₁ = 0 := by simp [hν₁_J, hJ_ne]
    filter_upwards [eventually_ge_atTop 2] with n hn2
    have hfl_le : (Nat.floor (θ * (n : ℝ)) : ℝ) ≤ θ * (n : ℝ) := Nat.floor_le (by positivity)
    have hn_real : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
    have hsub_ge1 : (1 : ℝ) ≤ (n : ℝ) - 3 * (Nat.floor (θ * (n : ℝ)) : ℝ) := by nlinarith
    have hsub_le : 3 * Nat.floor (θ * (n : ℝ)) ≤ n := by
      exact_mod_cast (by nlinarith : (3 * (Nat.floor (θ * (n : ℝ)) : ℝ)) ≤ (n : ℝ))
    have hn₁1 : 1 ≤ n - 3 * Nat.floor (θ * (n : ℝ)) := by
      have hcast : ((n - 3 * Nat.floor (θ * (n : ℝ)) : ℕ) : ℝ) =
          (n : ℝ) - 3 * (Nat.floor (θ * (n : ℝ)) : ℝ) := by
        rw [Nat.cast_sub hsub_le, Nat.cast_mul, Nat.cast_ofNat]
      exact_mod_cast hcast.symm ▸ hsub_ge1
    have hopt0 : optQuantizationDistortion (seminormDist N) ν₁ Set.univ r
        (n - 3 * Nat.floor (θ * (n : ℝ))) = 0 := by
      refine le_antisymm ?_ bot_le
      refine (optQuantizationDistortion_le_of_subset (seminormDist N) ν₁ Set.univ r
        (Set.subset_univ _) (Finset.singleton_nonempty 0) (by simpa using hn₁1)).trans ?_
      rw [hν₁_zero, quantizationDistortion_of_nonempty _ _ _ (Finset.singleton_nonempty 0),
        lintegral_zero_measure]
    simp [hopt0]

private lemma tendsto_optQuantizationDistortion_zador_prob {d : ℕ} (hd : 1 ≤ d)
    (N : Seminorm ℝ (EuclideanSpace ℝ (Fin d))) (hN : ∀ x, N x = 0 → x = 0)
    {r δ : ℝ} (hr : 0 < r) (hδ : 0 < δ)
    (P : Measure (EuclideanSpace ℝ (Fin d))) (hP_univ : P Set.univ = 1)
    (hmom : ∫⁻ ξ, ENNReal.ofReal (N ξ) ^ (r + δ) ∂P < ⊤) :
    Tendsto (fun n : ℕ ↦
        ENNReal.ofReal ((n : ℝ) ^ (r / (d : ℝ))) *
          optQuantizationDistortion (seminormDist N) P Set.univ r n)
      atTop (𝓝 (hypercubeConstantENNReal d N r *
        (∫⁻ ξ, (P.rnDeriv volume ξ) ^ ((d : ℝ) / ((d : ℝ) + r)) ∂volume) ^
          (((d : ℝ) + r) / (d : ℝ)))) := by
  classical
  have : IsFiniteMeasure P := ⟨hP_univ ▸ ENNReal.one_lt_top⟩
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
  let p : ℝ := (d : ℝ) / ((d : ℝ) + r)
  let q : ℝ := ((d : ℝ) + r) / (d : ℝ)
  have hp_pos : 0 < p := by positivity
  have hq_pos : 0 < q := by positivity
  have hI_top : ∫⁻ ξ, (P.rnDeriv volume ξ) ^ p ∂volume < ⊤ :=
    lintegral_rnDeriv_rpow_lt_top_of_seminorm_moment N hN hr hδ P hmom
  have hI_eq : ∫⁻ ξ, (P.rnDeriv volume ξ) ^ p ∂volume =
      ENNReal.ofReal (∫ ξ, (P.rnDeriv volume ξ).toReal ^ p) :=
    lintegral_rnDeriv_rpow_eq_ofReal_integral' P hp_pos.le hI_top
  let h : EuclideanSpace ℝ (Fin d) → ℝ := fun ξ ↦ (P.rnDeriv volume ξ).toReal
  have hh_nn : ∀ ξ, 0 ≤ h ξ := fun _ ↦ ENNReal.toReal_nonneg
  have hh_int : Integrable h volume := integrable_toReal_rnDeriv_volume' P
  have hae_h : (fun ξ ↦ ENNReal.ofReal (h ξ)) =ᵐ[volume] P.rnDeriv volume :=
    rnDeriv_eq_ofReal_toReal_ae' P
  let I_real : ℝ := ∫ ξ, (h ξ) ^ p
  have hI_real_nn : 0 ≤ I_real := integral_nonneg fun _ ↦ Real.rpow_nonneg ENNReal.toReal_nonneg p
  let Q_real : ℝ := hypercubeConstant d N r
  have hQ_real_nn : 0 ≤ Q_real := by
    dsimp [Q_real]; rw [hypercubeConstant_def]; exact ENNReal.toReal_nonneg
  let L_target : ℝ≥0∞ :=
    hypercubeConstantENNReal d N r * (∫⁻ ξ, (P.rnDeriv volume ξ) ^ p ∂volume) ^ q
  let L_real : ℝ := Q_real * I_real ^ q
  have hL_real_nn : 0 ≤ L_real := mul_nonneg hQ_real_nn (Real.rpow_nonneg hI_real_nn q)
  have hL_eq : ENNReal.ofReal L_real = L_target := by
    dsimp [L_real, L_target, Q_real, I_real]
    rw [ENNReal.ofReal_mul hQ_real_nn, ofReal_hypercubeConstant N hr,
      ← ENNReal.ofReal_rpow_of_nonneg hI_real_nn hq_pos.le, hI_eq]
  have hL_top : L_target < ⊤ := hL_eq ▸ ENNReal.ofReal_lt_top
  let u : ℕ → ℝ≥0∞ := fun n ↦
    ENNReal.ofReal ((n : ℝ) ^ (r / (d : ℝ))) *
      optQuantizationDistortion (seminormDist N) P Set.univ r n
  refine ENNReal.tendsto_nhds_of_Icc fun η_enn hη_enn ↦ ?_
  have h_low_ev : ∀ᶠ n : ℕ in atTop, L_target - η_enn ≤ u n := by
    by_cases hL0 : L_target = 0
    · simp [hL0]
    · have hlt : L_target - η_enn < L_target :=
        ENNReal.sub_lt_self hL_top.ne hL0 hη_enn.ne'
      have hlt_lim := hlt.trans_le (le_liminf_optQuantizationDistortion_zador hd N hN hr P)
      exact (Filter.eventually_lt_of_lt_liminf hlt_lim).mono fun _ h ↦ h.le
  obtain ⟨η, _, hη_pos, hη_lt⟩ := ENNReal.lt_iff_exists_real_btwn.mp hη_enn
  have hη_pos_real : 0 < η := ENNReal.ofReal_pos.mp hη_pos
  have hη_le : ENNReal.ofReal η ≤ η_enn := hη_lt.le
  obtain ⟨C_P, hCP_pos, hpierce⟩ := exists_pierce_bound_subprob hd N hN hr (div_pos hδ hr)
  obtain ⟨C_N, hCN_nn, hCN_bd⟩ := Seminorm.exists_le_norm_of_finiteDimensional N
  have h_rδ : r * (1 + δ / r) = r + δ := by field_simp [hr.ne']
  have h_one_min_tend : Tendsto (fun t : ℝ ↦ (1 - 3 * t) ^ (-r / (d : ℝ))) (𝓝 0) (𝓝 1) := by
    have hlin : Tendsto (fun t : ℝ ↦ 1 - 3 * t) (𝓝 0) (𝓝 1) := by
      have hmul : Tendsto (fun t : ℝ ↦ 3 * t) (𝓝 0) (𝓝 (3 * 0)) :=
        tendsto_const_nhds.mul tendsto_id
      simpa using tendsto_const_nhds.sub hmul
    have hcont : ContinuousAt (fun x : ℝ ↦ x ^ (-r / (d : ℝ))) 1 :=
      ContinuousAt.rpow continuousAt_id continuousAt_const (Or.inl one_ne_zero)
    have hcomp := hcont.tendsto.comp hlin
    simpa only [Function.comp_def, Real.one_rpow] using hcomp
  have h_θ_tend : Tendsto (fun t : ℝ ↦
      (1 - 3 * t) ^ (-r / (d : ℝ)) * L_real) (𝓝 0) (𝓝 L_real) := by
    simpa only [one_mul] using h_one_min_tend.mul_const L_real
  obtain ⟨θ₀, hθ₀_pos, hθ₀_bd⟩ :=
    Metric.tendsto_nhds_nhds.mp h_θ_tend (η / 8) (by positivity)
  let θ : ℝ := min (1 / 8) (θ₀ / 2)
  have hθ_pos : 0 < θ := lt_min (by norm_num) (half_pos hθ₀_pos)
  have hθ_lt_quarter : 3 * θ < 1 / 2 := by
    have : θ ≤ 1 / 8 := min_le_left _ _
    linarith
  have h13θ_pos : 0 < 1 - 3 * θ := by linarith
  have hθ_dist : dist θ 0 < θ₀ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hθ_pos]
    exact (min_le_right _ _).trans_lt (half_lt_self hθ₀_pos)
  have hθ_gap : (1 - 3 * θ) ^ (-r / (d : ℝ)) * L_real ≤ L_real + η / 8 := by
    have hlt := hθ₀_bd hθ_dist
    rw [Real.dist_eq, abs_lt] at hlt
    linarith
  let c_tail : ℝ := C_P ^ r * (2 / θ) ^ (r / (d : ℝ))
  have hc_tail_nn : 0 ≤ c_tail := by positivity
  have htend_tail : Tendsto (fun R : ℕ ↦
      c_tail * ((∫⁻ ξ in (symmBox d ((R : ℝ) + 1))ᶜ,
        ENNReal.ofReal (N ξ) ^ (r + δ) ∂P).toReal) ^ (r / (r + δ))) atTop (𝓝 0) := by
    have h0 := tendsto_lintegral_compl_symmBox N (r + δ) P hmom
    have h0_real : Tendsto (fun R : ℕ ↦
        (∫⁻ ξ in (symmBox d ((R : ℝ) + 1))ᶜ, ENNReal.ofReal (N ξ) ^ (r + δ) ∂P).toReal)
        atTop (𝓝 0) := by
      have hcomp := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h0
      simpa only [Function.comp_def, ENNReal.toReal_zero] using hcomp
    have hrpow0 : Tendsto (fun R : ℕ ↦
        ((∫⁻ ξ in (symmBox d ((R : ℝ) + 1))ᶜ,
          ENNReal.ofReal (N ξ) ^ (r + δ) ∂P).toReal) ^ (r / (r + δ))) atTop (𝓝 0) := by
      have hcomp := ((Continuous.rpow_const continuous_id
        fun _ ↦ Or.inr (div_pos hr (add_pos hr hδ)).le).tendsto 0).comp h0_real
      simpa only [Function.comp_def, id_eq, Real.zero_rpow (div_pos hr (add_pos hr hδ)).ne']
        using hcomp
    simpa only [mul_zero] using hrpow0.const_mul c_tail
  obtain ⟨R₀, hR₀⟩ :=
    (htend_tail.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < η / 4))).exists_forall_of_atTop
  let R : ℝ := (R₀ : ℝ) + 1
  have hR_pos : 0 < R := by positivity
  have hR_tail_le : c_tail * ((∫⁻ ξ in (symmBox d R)ᶜ,
      ENNReal.ofReal (N ξ) ^ (r + δ) ∂P).toReal) ^ (r / (r + δ)) ≤ η / 4 :=
    (hR₀ R₀ le_rfl).le
  let x0 : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun _ ↦ -R
  let L : ℝ := 2 * R
  have hL_pos : 0 < L := by positivity
  have hbox_eq : boxClosed x0 L = symmBox d R := (symmBox_eq_boxClosed d R).symm
  have hh_box : IntegrableOn h (boxClosed x0 L) volume := hh_int.integrableOn
  have htend_l1 : Tendsto (fun k : ℕ ↦
      ∫ ξ in symmBox d R, |cubeAverage h x0 L k ξ - h ξ|) atTop (𝓝 0) := by
    rw [← hbox_eq]; exact tendsto_integral_abs_sub_cubeAverage x0 hL_pos hh_box
  have htend_rp : Tendsto (fun k : ℕ ↦
      ∫ ξ in symmBox d R, (cubeAverage h x0 L k ξ) ^ p)
      atTop (𝓝 (∫ ξ in symmBox d R, (h ξ) ^ p)) := by
    rw [← hbox_eq]; exact tendsto_integral_cubeAverage_rpow hd hr x0 hL_pos hh_nn hh_box
  have h_box_I_le : ∫ ξ in symmBox d R, (h ξ) ^ p ≤ I_real := by
    have hint_p : Integrable (fun ξ ↦ (h ξ) ^ p) volume := by
      refine ⟨Measurable.aestronglyMeasurable
        (((Measure.measurable_rnDeriv P volume).ennreal_toReal).pow_const p), ?_⟩
      rw [hasFiniteIntegral_iff_eNorm]
      have hle : ∀ ξ : EuclideanSpace ℝ (Fin d), ‖(h ξ) ^ p‖ₑ ≤ (P.rnDeriv volume ξ) ^ p :=
        fun ξ ↦ by
          rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (Real.rpow_nonneg (hh_nn ξ) p),
            ← ENNReal.ofReal_rpow_of_nonneg (hh_nn ξ) hp_pos.le]
          exact ENNReal.rpow_le_rpow ENNReal.ofReal_toReal_le hp_pos.le
      exact (lintegral_mono hle).trans_lt hI_top
    exact setIntegral_le_integral hint_p (ae_of_all _ fun ξ ↦ Real.rpow_nonneg (hh_nn ξ) p)
  have h_box_L_le : (1 - 3 * θ) ^ (-r / (d : ℝ)) * Q_real *
      (∫ ξ in symmBox d R, (h ξ) ^ p) ^ q ≤ L_real + η / 8 := by
    have h1 : Q_real * (∫ ξ in symmBox d R, (h ξ) ^ p) ^ q ≤ L_real := by
      have h_int_nn : 0 ≤ ∫ ξ in symmBox d R, (h ξ) ^ p :=
        setIntegral_nonneg (by rw [← hbox_eq]; exact measurableSet_boxClosed _ _)
          fun ξ _ ↦ Real.rpow_nonneg (hh_nn ξ) p
      have h_rpow : (∫ ξ in symmBox d R, (h ξ) ^ p) ^ q ≤ I_real ^ q :=
        Real.rpow_le_rpow h_int_nn h_box_I_le hq_pos.le
      exact mul_le_mul_of_nonneg_left h_rpow hQ_real_nn
    calc (1 - 3 * θ) ^ (-r / (d : ℝ)) * Q_real * (∫ ξ in symmBox d R, (h ξ) ^ p) ^ q
      _ = (1 - 3 * θ) ^ (-r / (d : ℝ)) * (Q_real * (∫ ξ in symmBox d R, (h ξ) ^ p) ^ q) := by
          ring
      _ ≤ (1 - 3 * θ) ^ (-r / (d : ℝ)) * L_real :=
          mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg h13θ_pos.le _)
      _ ≤ L_real + η / 8 := hθ_gap
  have htend_cube_term : Tendsto (fun k : ℕ ↦
      (1 - 3 * θ) ^ (-r / (d : ℝ)) * Q_real *
        (∫ ξ in symmBox d R, (cubeAverage h x0 L k ξ) ^ p) ^ q)
      atTop (𝓝 ((1 - 3 * θ) ^ (-r / (d : ℝ)) * Q_real *
        (∫ ξ in symmBox d R, (h ξ) ^ p) ^ q)) := by
    have hrpow_k := ((Continuous.rpow_const continuous_id
      fun _ ↦ Or.inr hq_pos.le).tendsto _).comp htend_rp
    simpa [Function.comp_def] using hrpow_k.const_mul ((1 - 3 * θ) ^ (-r / (d : ℝ)) * Q_real)
  let M_box : ℝ := C_N * Real.sqrt (d : ℝ) * R
  have hM_box_nn : 0 ≤ M_box := by positivity
  have htend_res_term : Tendsto (fun k : ℕ ↦
      c_tail * (M_box ^ (r + δ) *
        ∫ ξ in symmBox d R, |cubeAverage h x0 L k ξ - h ξ|) ^ (r / (r + δ))) atTop (𝓝 0) := by
    have hmul0 : Tendsto (fun k : ℕ ↦
        M_box ^ (r + δ) * ∫ ξ in symmBox d R, |cubeAverage h x0 L k ξ - h ξ|) atTop (𝓝 0) := by
      simpa only [mul_zero] using htend_l1.const_mul (M_box ^ (r + δ))
    have hrpow0 : Tendsto (fun k : ℕ ↦
        (M_box ^ (r + δ) *
          ∫ ξ in symmBox d R, |cubeAverage h x0 L k ξ - h ξ|) ^ (r / (r + δ))) atTop (𝓝 0) := by
      have hcomp := ((Continuous.rpow_const continuous_id
        fun _ ↦ Or.inr (div_pos hr (add_pos hr hδ)).le).tendsto 0).comp hmul0
      simpa only [Function.comp_def, id_eq, Real.zero_rpow (div_pos hr (add_pos hr hδ)).ne']
        using hcomp
    simpa only [mul_zero] using hrpow0.const_mul c_tail
  have hev_k1 : ∀ᶠ k : ℕ in atTop, 1 ≤ k := eventually_ge_atTop 1
  have hev_k_l1 : ∀ᶠ k : ℕ in atTop,
      ∫ ξ in symmBox d R, |cubeAverage h x0 L k ξ - h ξ| ≤ 1 :=
    (htend_l1.eventually (gt_mem_nhds zero_lt_one)).mono fun _ h ↦ h.le
  have hev_k_cube : ∀ᶠ k : ℕ in atTop,
      (1 - 3 * θ) ^ (-r / (d : ℝ)) * Q_real *
        (∫ ξ in symmBox d R, (cubeAverage h x0 L k ξ) ^ p) ^ q < L_real + η / 4 :=
    htend_cube_term.eventually (gt_mem_nhds (by linarith))
  have hev_k_res : ∀ᶠ k : ℕ in atTop,
      c_tail * (M_box ^ (r + δ) *
        ∫ ξ in symmBox d R, |cubeAverage h x0 L k ξ - h ξ|) ^ (r / (r + δ)) ≤ η / 4 :=
    (htend_res_term.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < η / 4))).mono
      fun _ h ↦ h.le
  obtain ⟨k, hk1, hk_l1, hk_cube, hk_res⟩ :=
    (hev_k1.and (hev_k_l1.and (hev_k_cube.and hev_k_res))).exists
  let c : (Fin d → Fin k) → ℝ := fun j ↦
    ((L / k) ^ d)⁻¹ * ∫ y in boxCell x0 L k j, h y
  have hc_nn : ∀ j, 0 ≤ c j := fun j ↦ mul_nonneg
    (inv_nonneg.mpr (pow_nonneg (div_nonneg hL_pos.le (Nat.cast_nonneg k)) d))
    (setIntegral_nonneg (measurableSet_boxCell x0 L k j) fun y _ ↦ hh_nn y)
  let h_avg := cubeAverage h x0 L k
  let B : Set (EuclideanSpace ℝ (Fin d)) := symmBox d R
  let B_o : Set (EuclideanSpace ℝ (Fin d)) := box x0 L
  have hB_meas : MeasurableSet B := by
    dsimp [B]; rw [← hbox_eq]; exact measurableSet_boxClosed x0 L
  have hBo_meas : MeasurableSet B_o := measurableSet_box x0 L
  let ν₁ : Measure (EuclideanSpace ℝ (Fin d)) :=
    volume.withDensity (B_o.indicator fun ξ ↦ ENNReal.ofReal (h_avg ξ))
  let ν₂ : Measure (EuclideanSpace ℝ (Fin d)) :=
    volume.withDensity (B.indicator fun ξ ↦ ENNReal.ofReal |h_avg ξ - h ξ|)
  let ν₃ : Measure (EuclideanSpace ℝ (Fin d)) := P.restrict Bᶜ
  let ν₄ : Measure (EuclideanSpace ℝ (Fin d)) := P.singularPart volume
  have hP_le_sum : P ≤ ν₁ + ν₂ + ν₃ + ν₄ := by
    have hdecomp : P = ν₄ + volume.withDensity (P.rnDeriv volume) :=
      (Measure.singularPart_add_rnDeriv P volume).symm
    have hwd_eq : volume.withDensity (P.rnDeriv volume) =
        volume.withDensity (fun ξ ↦ ENNReal.ofReal (h ξ)) :=
      withDensity_congr_ae hae_h.symm
    have hwd_split : volume.withDensity (fun ξ ↦ ENNReal.ofReal (h ξ)) =
        (volume.withDensity (fun ξ ↦ ENNReal.ofReal (h ξ))).restrict B +
          (volume.withDensity (fun ξ ↦ ENNReal.ofReal (h ξ))).restrict Bᶜ :=
      (Measure.restrict_add_restrict_compl hB_meas).symm
    have h_B_le : (volume.withDensity (fun ξ ↦ ENNReal.ofReal (h ξ))).restrict B ≤ ν₁ + ν₂ := by
      have hae_set : (B_o : Set (EuclideanSpace ℝ (Fin d))) =ᵐ[volume] B := by
        dsimp [B, B_o]; rw [← hbox_eq]; exact box_ae_eq_boxClosed x0 L
      have h_ind_eq : B.indicator (fun ξ ↦ ENNReal.ofReal (h ξ)) =ᵐ[volume]
          B_o.indicator (fun ξ ↦ ENNReal.ofReal (h ξ)) := by
        filter_upwards [Filter.eventuallyEqSet_iff.mp hae_set] with ξ hξ
        by_cases hmem : ξ ∈ B_o
        · simp [hmem, hξ.mp hmem]
        · have hnotB : ξ ∉ B := fun hB ↦ hmem (hξ.mpr hB)
          simp [hmem, hnotB]
      have h_pt : ∀ ξ : EuclideanSpace ℝ (Fin d),
          B_o.indicator (fun ξ ↦ ENNReal.ofReal (h ξ)) ξ ≤
          B_o.indicator (fun ξ ↦ ENNReal.ofReal (h_avg ξ)) ξ +
            B.indicator (fun ξ ↦ ENNReal.ofReal |h_avg ξ - h ξ|) ξ := fun ξ ↦ by
        by_cases hξ : ξ ∈ B_o
        · have hξB : ξ ∈ B := by dsimp [B]; rw [← hbox_eq]; exact box_subset_boxClosed x0 L hξ
          simp only [Set.indicator_of_mem hξ, Set.indicator_of_mem hξB]
          have havg_nn : 0 ≤ h_avg ξ := cubeAverage_nonneg hh_nn x0 L k ξ
          rw [← ENNReal.ofReal_add havg_nn (abs_nonneg _)]
          exact ENNReal.ofReal_le_ofReal (by linarith [neg_abs_le (h_avg ξ - h ξ)])
        · simp [hξ]
      have hmeas_a : Measurable (B_o.indicator fun ξ ↦ ENNReal.ofReal (h_avg ξ)) :=
        ((measurable_cubeAverage h x0 L k).ennreal_ofReal).indicator hBo_meas
      rw [Measure.le_iff]
      intro s hs
      rw [Measure.restrict_apply hs, withDensity_apply _ (hs.inter hB_meas),
        add_apply, withDensity_apply _ hs, withDensity_apply _ hs,
        Set.inter_comm s B, ← setLIntegral_indicator hB_meas]
      calc ∫⁻ ξ in s, B.indicator (fun ξ ↦ ENNReal.ofReal (h ξ)) ξ ∂volume
        _ = ∫⁻ ξ in s, B_o.indicator (fun ξ ↦ ENNReal.ofReal (h ξ)) ξ ∂volume :=
            lintegral_congr_ae (ae_restrict_of_ae h_ind_eq)
        _ ≤ ∫⁻ ξ in s, B_o.indicator (fun ξ ↦ ENNReal.ofReal (h_avg ξ)) ξ +
              B.indicator (fun ξ ↦ ENNReal.ofReal |h_avg ξ - h ξ|) ξ ∂volume :=
            setLIntegral_mono' hs fun ξ _ ↦ h_pt ξ
        _ = (∫⁻ ξ in s, B_o.indicator (fun ξ ↦ ENNReal.ofReal (h_avg ξ)) ξ ∂volume) +
              (∫⁻ ξ in s, B.indicator (fun ξ ↦ ENNReal.ofReal |h_avg ξ - h ξ|) ξ ∂volume) :=
            lintegral_add_left hmeas_a _
    have h_Bc_le : (volume.withDensity (fun ξ ↦ ENNReal.ofReal (h ξ))).restrict Bᶜ ≤ ν₃ := by
      rw [← hwd_eq]
      exact Measure.restrict_mono (le_refl Bᶜ) (Measure.withDensity_rnDeriv_le P volume)
    calc P
      _ = ν₄ + volume.withDensity (fun ξ ↦ ENNReal.ofReal (h ξ)) := by rw [hdecomp, hwd_eq]
      _ = ν₄ + ((volume.withDensity (fun ξ ↦ ENNReal.ofReal (h ξ))).restrict B +
            (volume.withDensity (fun ξ ↦ ENNReal.ofReal (h ξ))).restrict Bᶜ) := by
          nth_rw 1 [hwd_split]
      _ ≤ ν₄ + ((ν₁ + ν₂) + ν₃) := add_le_add le_rfl (add_le_add h_B_le h_Bc_le)
      _ = ν₁ + ν₂ + ν₃ + ν₄ := by abel
  have hν₁_eq : ν₁ = ∑ j : Fin d → Fin k,
      ENNReal.ofReal (c j) • volume.restrict (boxCell x0 L k j) := by
    have h_sum_pt : (B_o.indicator fun ξ ↦ ENNReal.ofReal (h_avg ξ)) =
        fun ξ ↦ ∑ j : Fin d → Fin k,
          (boxCell x0 L k j).indicator (fun _ ↦ ENNReal.ofReal (c j)) ξ := by
      ext ξ
      by_cases hξ : ξ ∈ B_o
      · rw [Set.indicator_of_mem hξ]
        have hξ_uni : ξ ∈ box x0 L := hξ
        rw [← iUnion_boxCell_eq x0 hL_pos hk1, Set.mem_iUnion] at hξ_uni
        obtain ⟨j₀, hj₀⟩ := hξ_uni
        rw [Finset.sum_eq_single j₀]
        · rw [Set.indicator_of_mem hj₀]
          dsimp [h_avg, c]
          rw [cubeAverage_eq_of_mem_boxCell h x0 L k hj₀]
        · intro j _ hne
          have hdisj := Set.disjoint_left.mp (pairwiseDisjoint_boxCell x0 L k
            (Set.mem_univ j₀) (Set.mem_univ j) hne.symm) hj₀
          simp [hdisj]
        · intro hmem; exact absurd (Finset.mem_univ j₀) hmem
      · rw [Set.indicator_of_notMem hξ, Finset.sum_eq_zero]
        intro j _
        have hnot : ξ ∉ boxCell x0 L k j := fun hmem ↦
          hξ (boxCell_subset_box x0 hL_pos.le hk1 j hmem)
        simp [hnot]
    have hmeas_j : ∀ j ∈ (Finset.univ : Finset (Fin d → Fin k)),
        Measurable ((boxCell x0 L k j).indicator fun _ ↦ ENNReal.ofReal (c j)) := fun j _ ↦
      measurable_const.indicator (measurableSet_boxCell x0 L k j)
    dsimp [ν₁]
    rw [h_sum_pt, withDensity_finset_sum volume Finset.univ _ hmeas_j]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [withDensity_indicator (measurableSet_boxCell x0 L k j), withDensity_const]
  have hev_n1_term : ∀ᶠ n : ℕ in atTop,
      ENNReal.ofReal ((n : ℝ) ^ (r / (d : ℝ))) *
        optQuantizationDistortion (seminormDist N) ν₁ Set.univ r
          (n - 3 * Nat.floor (θ * (n : ℝ))) ≤
        ENNReal.ofReal (L_real + η / 4) := by
    have h_avg_eq : ∫ ξ in symmBox d R, (h_avg ξ) ^ p =
        ∑ j : Fin d → Fin k, c j ^ p * (L / k) ^ d := by
      rw [← hbox_eq]; exact setIntegral_boxClosed_cubeAverage_rpow_eq_sum x0 hL_pos hk1 hp_pos
    exact eventually_boxCell_sum_opt_le hd N hr hθ_pos hθ_lt_quarter x0 hL_pos hk1 c hc_nn
      ν₁ hν₁_eq (by rw [← h_avg_eq]; exact hk_cube)
  have hev_n2_term : ∀ᶠ n : ℕ in atTop,
      ENNReal.ofReal ((n : ℝ) ^ (r / (d : ℝ))) *
        optQuantizationDistortion (seminormDist N) ν₂ Set.univ r
          (Nat.floor (θ * (n : ℝ))) ≤ ENNReal.ofReal (η / 4) := by
    have hint_abs : IntegrableOn (fun ξ ↦ |h_avg ξ - h ξ|) B volume :=
      ((integrable_cubeAverage h x0 L k).sub hh_int).abs.integrableOn
    have hν₂_univ : ν₂ Set.univ = ENNReal.ofReal (∫ ξ in B, |h_avg ξ - h ξ|) := by
      dsimp [ν₂]
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
        lintegral_indicator hB_meas]
      exact (ofReal_integral_eq_lintegral_ofReal hint_abs
        (ae_of_all _ fun _ ↦ abs_nonneg _)).symm
    have hν₂_le1 : ν₂ Set.univ ≤ 1 := by
      rw [hν₂_univ, ← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hk_l1
    have hν₂_mom : ∫⁻ ξ, ENNReal.ofReal (N ξ) ^ (r * (1 + δ / r)) ∂ν₂ ≤
        ENNReal.ofReal (M_box ^ (r + δ) * ∫ ξ in B, |h_avg ξ - h ξ|) := by
      simp_rw [h_rδ]
      have hmeas_mom : Measurable fun ξ : EuclideanSpace ℝ (Fin d) ↦
          ENNReal.ofReal (N ξ) ^ (r + δ) :=
        ((continuous_seminorm N).measurable.ennreal_ofReal).pow_const (r + δ)
      have hmeas_ind : Measurable (B.indicator fun ξ ↦ ENNReal.ofReal |h_avg ξ - h ξ|) :=
        ((continuous_abs.measurable.comp ((measurable_cubeAverage h x0 L k).sub
          (Measure.measurable_rnDeriv P volume).ennreal_toReal)).ennreal_ofReal).indicator
            hB_meas
      dsimp [ν₂]
      rw [lintegral_withDensity_eq_lintegral_mul volume hmeas_ind hmeas_mom]
      calc ∫⁻ ξ, (B.indicator fun ξ ↦ ENNReal.ofReal |h_avg ξ - h ξ|) ξ *
            ENNReal.ofReal (N ξ) ^ (r + δ) ∂volume
        _ = ∫⁻ ξ in B, ENNReal.ofReal |h_avg ξ - h ξ| * ENNReal.ofReal (N ξ) ^ (r + δ) ∂volume := by
            rw [← lintegral_indicator hB_meas]
            refine lintegral_congr fun ξ ↦ ?_
            by_cases hξ : ξ ∈ B <;> simp [hξ]
        _ ≤ ∫⁻ ξ in B,
              ENNReal.ofReal |h_avg ξ - h ξ| * ENNReal.ofReal (M_box ^ (r + δ)) ∂volume := by
            refine setLIntegral_mono' hB_meas fun ξ hξ ↦ ?_
            gcongr
            have hnorm_le : ‖ξ‖ ≤ Real.sqrt (d : ℝ) * R := by
              have hsq : ∑ i : Fin d, ‖ξ i‖ ^ 2 ≤ (d : ℝ) * R ^ 2 := by
                calc ∑ i : Fin d, ‖ξ i‖ ^ 2
                  _ ≤ ∑ _i : Fin d, R ^ 2 := Finset.sum_le_sum fun i _ ↦ by
                      rw [Real.norm_eq_abs, sq_abs]; exact sq_le_sq' (hξ i).1 (hξ i).2
                  _ = (d : ℝ) * R ^ 2 := by simp
              rw [EuclideanSpace.norm_eq]
              exact (Real.sqrt_le_sqrt hsq).trans_eq (by
                rw [Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq hR_pos.le])
            have hN_le : N ξ ≤ M_box := (hCN_bd ξ).trans
              ((mul_le_mul_of_nonneg_left hnorm_le hCN_nn).trans_eq (by dsimp [M_box]; ring))
            rw [ENNReal.ofReal_rpow_of_nonneg (apply_nonneg N ξ) (by positivity)]
            exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (apply_nonneg N ξ) hN_le
              (by positivity))
        _ = ENNReal.ofReal (M_box ^ (r + δ)) * ENNReal.ofReal (∫ ξ in B, |h_avg ξ - h ξ|) := by
            rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, mul_comm, ← hν₂_univ]
            dsimp [ν₂]
            rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
              lintegral_indicator hB_meas]
        _ = ENNReal.ofReal (M_box ^ (r + δ) * ∫ ξ in B, |h_avg ξ - h ξ|) :=
            (ENNReal.ofReal_mul (Real.rpow_nonneg hM_box_nn _)).symm
    have hM_nn : 0 ≤ M_box ^ (r + δ) * ∫ ξ in B, |h_avg ξ - h ξ| :=
      mul_nonneg (Real.rpow_nonneg hM_box_nn _) (setIntegral_nonneg hB_meas fun _ _ ↦ abs_nonneg _)
    exact eventually_pierce_floor_le hd N hN hr hδ hθ_pos hCP_pos hM_nn hpierce
      ν₂ hν₂_le1 hν₂_mom hk_res
  have hev_n3_term : ∀ᶠ n : ℕ in atTop,
      ENNReal.ofReal ((n : ℝ) ^ (r / (d : ℝ))) *
        optQuantizationDistortion (seminormDist N) ν₃ Set.univ r
          (Nat.floor (θ * (n : ℝ))) ≤ ENNReal.ofReal (η / 4) := by
    have hν₃_le1 : ν₃ Set.univ ≤ 1 := by
      dsimp [ν₃]; rw [Measure.restrict_apply_univ]
      exact (measure_mono (Set.subset_univ _)).trans hP_univ.le
    have hmom_lt_top : ∫⁻ ξ in Bᶜ, ENNReal.ofReal (N ξ) ^ (r + δ) ∂P ≠ ⊤ :=
      ((lintegral_mono' Measure.restrict_le_self le_rfl).trans_lt hmom).ne
    have hν₃_mom : ∫⁻ ξ, ENNReal.ofReal (N ξ) ^ (r * (1 + δ / r)) ∂ν₃ ≤
        ENNReal.ofReal ((∫⁻ ξ in Bᶜ, ENNReal.ofReal (N ξ) ^ (r + δ) ∂P).toReal) := by
      simp_rw [h_rδ]; dsimp [ν₃]; rw [ENNReal.ofReal_toReal hmom_lt_top]
    exact eventually_pierce_floor_le hd N hN hr hδ hθ_pos hCP_pos ENNReal.toReal_nonneg hpierce
      ν₃ hν₃_le1 hν₃_mom hR_tail_le
  have hev_n4_term : ∀ᶠ n : ℕ in atTop,
      ENNReal.ofReal ((n : ℝ) ^ (r / (d : ℝ))) *
        optQuantizationDistortion (seminormDist N) ν₄ Set.univ r
          (Nat.floor (θ * (n : ℝ))) ≤ ENNReal.ofReal (η / 4) := by
    have hν₄_le : ν₄ ≤ P := Measure.singularPart_le P volume
    have : IsFiniteMeasure ν₄ := isFiniteMeasure_of_le P hν₄_le
    have hν₄_mom : ∫⁻ ξ, ENNReal.ofReal (N ξ) ^ (r + δ) ∂ν₄ < ⊤ :=
      (lintegral_mono' hν₄_le le_rfl).trans_lt hmom
    have htend_comp := (tendsto_optQuantizationDistortion_singular hd N hN hr hδ ν₄
      (Measure.mutuallySingular_singularPart P volume) hν₄_mom).comp (tendsto_floor_mul hθ_pos)
    have htend_ratio : Tendsto (fun n : ℕ ↦
        ENNReal.ofReal (((n : ℝ) / (Nat.floor (θ * (n : ℝ)) : ℝ)) ^ (r / (d : ℝ))))
        atTop (𝓝 (ENNReal.ofReal ((θ⁻¹) ^ (r / (d : ℝ))))) := by
      have hrpow := ((ContinuousAt.rpow continuousAt_id (continuousAt_const (y := r / (d : ℝ)))
        (Or.inl (inv_pos.mpr hθ_pos).ne')).tendsto).comp (tendsto_nat_div_floor_mul hθ_pos)
      have hcomp := (ENNReal.continuous_ofReal.tendsto _).comp hrpow
      simpa only [Function.comp_def, id_eq] using hcomp
    have htend_prod : Tendsto (fun n : ℕ ↦
        ENNReal.ofReal (((n : ℝ) / (Nat.floor (θ * (n : ℝ)) : ℝ)) ^ (r / (d : ℝ))) *
          (ENNReal.ofReal ((Nat.floor (θ * (n : ℝ)) : ℝ) ^ (r / (d : ℝ))) *
            optQuantizationDistortion (seminormDist N) ν₄ Set.univ r
              (Nat.floor (θ * (n : ℝ)))))
        atTop (𝓝 (ENNReal.ofReal ((θ⁻¹) ^ (r / (d : ℝ))) * 0)) :=
      ENNReal.Tendsto.mul htend_ratio (Or.inr ENNReal.zero_ne_top) htend_comp
        (Or.inr ENNReal.ofReal_ne_top)
    rw [mul_zero] at htend_prod
    have hev_prod := htend_prod.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr (by positivity :
      (0 : ℝ) < η / 4)))
    filter_upwards [hev_prod, (tendsto_floor_mul hθ_pos).eventually_ge_atTop 1] with n hn_lt hn2
    have hn2_pos : (0 : ℝ) < (Nat.floor (θ * (n : ℝ)) : ℝ) := by exact_mod_cast hn2
    have h1θn : 1 ≤ θ * (n : ℝ) :=
      (by exact_mod_cast hn2 : (1 : ℝ) ≤ (Nat.floor (θ * (n : ℝ)) : ℝ)).trans
        (Nat.floor_le (by positivity))
    have hn_pos : (0 : ℝ) < n :=
      Nat.cast_pos.mpr (Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at h1θn; linarith)
    refine le_trans ?_ hn_lt.le
    rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg (div_nonneg hn_pos.le hn2_pos.le) _),
      Real.div_rpow hn_pos.le hn2_pos.le, div_mul_cancel₀ _ (Real.rpow_pos_of_pos hn2_pos _).ne']
  have hev_n_ge_3 : ∀ᶠ n : ℕ in atTop, 3 * Nat.floor (θ * (n : ℝ)) ≤ n := by
    filter_upwards [eventually_ge_atTop 1] with n _
    have hfl_le : (Nat.floor (θ * (n : ℝ)) : ℝ) ≤ θ * (n : ℝ) := Nat.floor_le (by positivity)
    exact_mod_cast (by nlinarith : (3 * (Nat.floor (θ * (n : ℝ)) : ℝ)) ≤ (n : ℝ))
  filter_upwards [h_low_ev, hev_n_ge_3, hev_n1_term, hev_n2_term, hev_n3_term, hev_n4_term]
    with n hlow hsub h1 h2 h3 h4
  refine ⟨hlow, ?_⟩
  let n2 : ℕ := Nat.floor (θ * (n : ℝ))
  have hn_split : n - 3 * n2 + n2 + n2 + n2 = n := by dsimp [n2]; omega
  have h_opt_add : optQuantizationDistortion (seminormDist N) P Set.univ r n ≤
      optQuantizationDistortion (seminormDist N) ν₁ Set.univ r (n - 3 * n2) +
        optQuantizationDistortion (seminormDist N) ν₂ Set.univ r n2 +
        optQuantizationDistortion (seminormDist N) ν₃ Set.univ r n2 +
        optQuantizationDistortion (seminormDist N) ν₄ Set.univ r n2 := by
    calc optQuantizationDistortion (seminormDist N) P Set.univ r n
      _ ≤ optQuantizationDistortion (seminormDist N) (ν₁ + ν₂ + ν₃ + ν₄) Set.univ r
            (n - 3 * n2 + n2 + n2 + n2) := by
          rw [hn_split]
          exact optQuantizationDistortion_mono_measure (seminormDist N) hP_le_sum Set.univ r n
      _ ≤ optQuantizationDistortion (seminormDist N) (ν₁ + ν₂ + ν₃) Set.univ r
            (n - 3 * n2 + n2 + n2) +
          optQuantizationDistortion (seminormDist N) ν₄ Set.univ r n2 :=
          optQuantizationDistortion_add_le _ _ _ _ hr.le _ _
      _ ≤ optQuantizationDistortion (seminormDist N) (ν₁ + ν₂) Set.univ r (n - 3 * n2 + n2) +
            optQuantizationDistortion (seminormDist N) ν₃ Set.univ r n2 +
            optQuantizationDistortion (seminormDist N) ν₄ Set.univ r n2 :=
          add_le_add (optQuantizationDistortion_add_le _ _ _ _ hr.le _ _) le_rfl
      _ ≤ _ :=
          add_le_add (add_le_add (optQuantizationDistortion_add_le _ _ _ _ hr.le _ _) le_rfl) le_rfl
  calc u n
    _ ≤ ENNReal.ofReal ((n : ℝ) ^ (r / (d : ℝ))) *
          (optQuantizationDistortion (seminormDist N) ν₁ Set.univ r (n - 3 * n2) +
            optQuantizationDistortion (seminormDist N) ν₂ Set.univ r n2 +
            optQuantizationDistortion (seminormDist N) ν₃ Set.univ r n2 +
            optQuantizationDistortion (seminormDist N) ν₄ Set.univ r n2) :=
        mul_le_mul_right h_opt_add _
    _ = ENNReal.ofReal ((n : ℝ) ^ (r / (d : ℝ))) *
          optQuantizationDistortion (seminormDist N) ν₁ Set.univ r (n - 3 * n2) +
        ENNReal.ofReal ((n : ℝ) ^ (r / (d : ℝ))) *
          optQuantizationDistortion (seminormDist N) ν₂ Set.univ r n2 +
        ENNReal.ofReal ((n : ℝ) ^ (r / (d : ℝ))) *
          optQuantizationDistortion (seminormDist N) ν₃ Set.univ r n2 +
        ENNReal.ofReal ((n : ℝ) ^ (r / (d : ℝ))) *
          optQuantizationDistortion (seminormDist N) ν₄ Set.univ r n2 := by
        simp only [mul_add]
    _ ≤ ENNReal.ofReal (L_real + η / 4) + ENNReal.ofReal (η / 4) +
          ENNReal.ofReal (η / 4) + ENNReal.ofReal (η / 4) :=
        add_le_add (add_le_add (add_le_add h1 h2) h3) h4
    _ = ENNReal.ofReal (L_real + η) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; ring
    _ = L_target + ENNReal.ofReal η := by
        rw [ENNReal.ofReal_add hL_real_nn hη_pos_real.le, hL_eq]
    _ ≤ L_target + η_enn := add_le_add le_rfl hη_le

/-- **Graf–Luschgy Regular Zador Theorem** (sharp asymptotic distortion limit in `ℝ≥0∞`):
for `1 ≤ d`, positive-definite seminorm `N`, `0 < r`, `0 < δ`, and any finite Borel measure `P`
on `ℝ^d` with finite `(r + δ)`-th moment `∫⁻ ξ, ENNReal.ofReal (N ξ) ^ (r + δ) ∂P < ⊤`,
`n^{r/d} e_{r,n}(P, N)^r → Q_r([0, 1]^d, N) * (∫ (dP^a / dλ_d)^{d/(d+r)})^{(d+r)/d}`. -/
theorem tendsto_optQuantizationDistortion_zador {d : ℕ} (hd : 1 ≤ d)
    (N : Seminorm ℝ (EuclideanSpace ℝ (Fin d))) (hN : ∀ x, N x = 0 → x = 0)
    {r δ : ℝ} (hr : 0 < r) (hδ : 0 < δ)
    (P : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure P]
    (hmom : ∫⁻ ξ, ENNReal.ofReal (N ξ) ^ (r + δ) ∂P < ⊤) :
    Tendsto (fun n : ℕ ↦
        ENNReal.ofReal ((n : ℝ) ^ (r / (d : ℝ))) *
          optQuantizationDistortion (seminormDist N) P Set.univ r n)
      atTop (𝓝 (hypercubeConstantENNReal d N r *
        (∫⁻ ξ, (P.rnDeriv volume ξ) ^ ((d : ℝ) / ((d : ℝ) + r)) ∂volume) ^
          (((d : ℝ) + r) / (d : ℝ)))) := by
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
  by_cases h0 : P Set.univ = 0
  · have hP0 : P = 0 := Measure.measure_univ_eq_zero.mp h0
    have hrn0 : (∫⁻ ξ, (P.rnDeriv volume ξ) ^ ((d : ℝ) / ((d : ℝ) + r)) ∂volume) = 0 := by
      have hae : P.rnDeriv volume =ᵐ[volume] 0 := by
        rw [hP0]; exact Measure.rnDeriv_zero volume
      rw [lintegral_congr_ae (hae.mono fun ξ hξ ↦ by
        simp only [Pi.zero_apply] at hξ
        rw [hξ, ENNReal.zero_rpow_of_pos (div_pos hd_pos (add_pos hd_pos hr))])]
      simp
    rw [hrn0, ENNReal.zero_rpow_of_pos (div_pos (add_pos hd_pos hr) hd_pos), mul_zero]
    refine tendsto_atTop_of_eventually_const (i₀ := 1) fun n hn ↦ ?_
    have hopt0 : optQuantizationDistortion (seminormDist N) P Set.univ r n = 0 := by
      refine le_antisymm ?_ bot_le
      refine (optQuantizationDistortion_le_of_subset (seminormDist N) P Set.univ r
        (Set.subset_univ _) (Finset.singleton_nonempty 0) (by simpa using hn)).trans ?_
      rw [hP0, quantizationDistortion_of_nonempty _ _ _ (Finset.singleton_nonempty 0),
        lintegral_zero_measure]
    simp [hopt0]
  · let a : ℝ≥0∞ := P Set.univ
    have ha0 : a ≠ 0 := h0
    have hatop : a ≠ ⊤ := measure_ne_top P Set.univ
    let P₁ : Measure (EuclideanSpace ℝ (Fin d)) := a⁻¹ • P
    have hP₁_univ : P₁ Set.univ = 1 := by simp [P₁, a, ENNReal.inv_mul_cancel ha0 hatop]
    have hP₁_mom : ∫⁻ ξ, ENNReal.ofReal (N ξ) ^ (r + δ) ∂P₁ < ⊤ := by
      simp only [P₁, lintegral_smul_measure, smul_eq_mul]
      exact ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr (pos_iff_ne_zero.mpr ha0)) hmom
    have htend₁ := tendsto_optQuantizationDistortion_zador_prob hd N hN hr hδ P₁ hP₁_univ hP₁_mom
    have hP_eq : P = a • P₁ := by
      simp [P₁, smul_smul, ENNReal.mul_inv_cancel ha0 hatop]
    have hrn_eq : P.rnDeriv volume =ᵐ[volume] a • P₁.rnDeriv volume := by
      conv_lhs => rw [hP_eq]
      exact Measure.rnDeriv_smul_left_of_ne_top' P₁ volume hatop
    have h_int_eq : (∫⁻ ξ, (P.rnDeriv volume ξ) ^ ((d : ℝ) / ((d : ℝ) + r)) ∂volume) ^
          (((d : ℝ) + r) / (d : ℝ)) =
        a * (∫⁻ ξ, (P₁.rnDeriv volume ξ) ^ ((d : ℝ) / ((d : ℝ) + r)) ∂volume) ^
          (((d : ℝ) + r) / (d : ℝ)) := by
      have hp_nn : 0 ≤ (d : ℝ) / ((d : ℝ) + r) := by positivity
      have hq_nn : 0 ≤ ((d : ℝ) + r) / (d : ℝ) := by positivity
      have h_ae : (fun ξ ↦ (P.rnDeriv volume ξ) ^ ((d : ℝ) / ((d : ℝ) + r))) =ᵐ[volume]
          fun ξ ↦ a ^ ((d : ℝ) / ((d : ℝ) + r)) *
            (P₁.rnDeriv volume ξ) ^ ((d : ℝ) / ((d : ℝ) + r)) := by
        filter_upwards [hrn_eq] with ξ hξ
        simp only [Pi.smul_apply, smul_eq_mul] at hξ
        rw [hξ, ENNReal.mul_rpow_of_nonneg _ _ hp_nn]
      rw [lintegral_congr_ae h_ae, lintegral_const_mul' _ _
        (ENNReal.rpow_ne_top_of_nonneg hp_nn hatop),
        ENNReal.mul_rpow_of_nonneg _ _ hq_nn, ← ENNReal.rpow_mul,
        show ((d : ℝ) / ((d : ℝ) + r)) * (((d : ℝ) + r) / (d : ℝ)) = 1 by
          field_simp [hd_pos.ne', (add_pos hd_pos hr).ne'],
        ENNReal.rpow_one]
    have heq_seq : (fun n : ℕ ↦ ENNReal.ofReal ((n : ℝ) ^ (r / (d : ℝ))) *
          optQuantizationDistortion (seminormDist N) P Set.univ r n) =
        fun n : ℕ ↦ a * (ENNReal.ofReal ((n : ℝ) ^ (r / (d : ℝ))) *
          optQuantizationDistortion (seminormDist N) P₁ Set.univ r n) := by
      ext n
      conv_lhs => rw [hP_eq, optQuantizationDistortion_smul_measure _ _ _ ha0 hatop]
      ring
    rw [heq_seq, h_int_eq, ← mul_assoc, mul_comm (hypercubeConstantENNReal d N r) a, mul_assoc]
    exact ENNReal.Tendsto.const_mul htend₁ (Or.inr hatop)

/-- **Graf–Luschgy Regular Zador Theorem** (sharp asymptotic `L^r`-error limit in `ℝ≥0∞`). -/
theorem tendsto_optQuantizationError_zador {d : ℕ} (hd : 1 ≤ d)
    (N : Seminorm ℝ (EuclideanSpace ℝ (Fin d))) (hN : ∀ x, N x = 0 → x = 0)
    {r δ : ℝ} (hr : 0 < r) (hδ : 0 < δ)
    (P : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure P]
    (hmom : ∫⁻ ξ, ENNReal.ofReal (N ξ) ^ (r + δ) ∂P < ⊤) :
    Tendsto (fun n : ℕ ↦
        ENNReal.ofReal ((n : ℝ) ^ ((1 : ℝ) / (d : ℝ))) *
          optQuantizationError (seminormDist N) P Set.univ r n)
      atTop (𝓝 (hypercubeConstantENNReal d N r ^ (1 / r) *
        (∫⁻ ξ, (P.rnDeriv volume ξ) ^ ((d : ℝ) / ((d : ℝ) + r)) ∂volume) ^
          (((d : ℝ) + r) / ((d : ℝ) * r)))) := by
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
  have hbase := tendsto_optQuantizationDistortion_zador hd N hN hr hδ P hmom
  have hrpow := ((ENNReal.continuous_rpow_const (y := 1 / r)).tendsto _).comp hbase
  have h_lim_eq : (hypercubeConstantENNReal d N r *
      (∫⁻ ξ, (P.rnDeriv volume ξ) ^ ((d : ℝ) / ((d : ℝ) + r)) ∂volume) ^
        (((d : ℝ) + r) / (d : ℝ))) ^ (1 / r) =
      hypercubeConstantENNReal d N r ^ (1 / r) *
        (∫⁻ ξ, (P.rnDeriv volume ξ) ^ ((d : ℝ) / ((d : ℝ) + r)) ∂volume) ^
          (((d : ℝ) + r) / ((d : ℝ) * r)) := by
    rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hr.le), ← ENNReal.rpow_mul,
      show (((d : ℝ) + r) / (d : ℝ)) * (1 / r) = ((d : ℝ) + r) / ((d : ℝ) * r) by ring]
  rw [← h_lim_eq]
  refine hrpow.congr' (Eventually.of_forall fun n ↦ ?_)
  dsimp only [Function.comp_def]
  rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hr.le),
    ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)
      (one_div_nonneg.mpr hr.le), ← Real.rpow_mul (Nat.cast_nonneg n),
    show (r / (d : ℝ)) * (1 / r) = (1 : ℝ) / (d : ℝ) by field_simp [hr.ne', hd_pos.ne'],
    ← optQuantizationError_def]

/-- Real-valued **Graf–Luschgy Regular Zador Theorem** (sharp asymptotic distortion limit). -/
theorem tendsto_realOptQuantizationDistortion_zador {d : ℕ} (hd : 1 ≤ d)
    (N : Seminorm ℝ (EuclideanSpace ℝ (Fin d))) (hN : ∀ x, N x = 0 → x = 0)
    {r δ : ℝ} (hr : 0 < r) (hδ : 0 < δ)
    (P : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure P]
    (hmom : ∫⁻ ξ, ENNReal.ofReal (N ξ) ^ (r + δ) ∂P < ⊤) :
    Tendsto (fun n : ℕ ↦
        (n : ℝ) ^ (r / (d : ℝ)) *
          realOptQuantizationDistortion (seminormDist N) P Set.univ r n)
      atTop (𝓝 (hypercubeConstant d N r *
        (∫ ξ, (P.rnDeriv volume ξ).toReal ^ ((d : ℝ) / ((d : ℝ) + r))) ^
          (((d : ℝ) + r) / (d : ℝ)))) := by
  let p : ℝ := (d : ℝ) / ((d : ℝ) + r)
  let q : ℝ := ((d : ℝ) + r) / (d : ℝ)
  have hp_nn : 0 ≤ p := by positivity
  have hq_nn : 0 ≤ q := by positivity
  have hI_top : ∫⁻ ξ, (P.rnDeriv volume ξ) ^ p ∂volume < ⊤ :=
    lintegral_rnDeriv_rpow_lt_top_of_seminorm_moment N hN hr hδ P hmom
  have hI_eq : ∫⁻ ξ, (P.rnDeriv volume ξ) ^ p ∂volume =
      ENNReal.ofReal (∫ ξ, (P.rnDeriv volume ξ).toReal ^ p) :=
    lintegral_rnDeriv_rpow_eq_ofReal_integral' P hp_nn hI_top
  have hI_nn : 0 ≤ ∫ ξ, (P.rnDeriv volume ξ).toReal ^ p :=
    integral_nonneg fun _ ↦ Real.rpow_nonneg ENNReal.toReal_nonneg p
  have h_lim_top : hypercubeConstantENNReal d N r *
      (∫⁻ ξ, (P.rnDeriv volume ξ) ^ p ∂volume) ^ q ≠ ⊤ :=
    ENNReal.mul_ne_top (hypercubeConstantENNReal_lt_top N hr).ne
      (ENNReal.rpow_ne_top_of_nonneg hq_nn hI_top.ne)
  have htend := (ENNReal.tendsto_toReal h_lim_top).comp
    (tendsto_optQuantizationDistortion_zador hd N hN hr hδ P hmom)
  have h_lim_eq : (hypercubeConstantENNReal d N r *
      (∫⁻ ξ, (P.rnDeriv volume ξ) ^ p ∂volume) ^ q).toReal =
      hypercubeConstant d N r *
        (∫ ξ, (P.rnDeriv volume ξ).toReal ^ p) ^ q := by
    rw [ENNReal.toReal_mul, ← hypercubeConstant_def, hI_eq, ← ENNReal.toReal_rpow,
      ENNReal.toReal_ofReal hI_nn]
  rw [← h_lim_eq]
  refine htend.congr' (Eventually.of_forall fun n ↦ ?_)
  dsimp only [Function.comp_def]
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.rpow_nonneg (Nat.cast_nonneg n) _),
    realOptQuantizationDistortion_def]

/-- Real-valued **Graf–Luschgy Regular Zador Theorem** (sharp asymptotic `L^r`-error limit). -/
theorem tendsto_realOptQuantizationError_zador {d : ℕ} (hd : 1 ≤ d)
    (N : Seminorm ℝ (EuclideanSpace ℝ (Fin d))) (hN : ∀ x, N x = 0 → x = 0)
    {r δ : ℝ} (hr : 0 < r) (hδ : 0 < δ)
    (P : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure P]
    (hmom : ∫⁻ ξ, ENNReal.ofReal (N ξ) ^ (r + δ) ∂P < ⊤) :
    Tendsto (fun n : ℕ ↦
        (n : ℝ) ^ ((1 : ℝ) / (d : ℝ)) *
          realOptQuantizationError (seminormDist N) P Set.univ r n)
      atTop (𝓝 ((hypercubeConstant d N r) ^ (1 / r) *
        (∫ ξ, (P.rnDeriv volume ξ).toReal ^ ((d : ℝ) / ((d : ℝ) + r))) ^
          (((d : ℝ) + r) / ((d : ℝ) * r)))) := by
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
  have htend := tendsto_realOptQuantizationDistortion_zador hd N hN hr hδ P hmom
  have hrpow := ((Continuous.rpow_const continuous_id
    fun _ ↦ Or.inr (one_div_nonneg.mpr hr.le)).tendsto _).comp htend
  have h_lim_eq : (hypercubeConstant d N r *
      (∫ ξ, (P.rnDeriv volume ξ).toReal ^ ((d : ℝ) / ((d : ℝ) + r))) ^
        (((d : ℝ) + r) / (d : ℝ))) ^ (1 / r) =
      (hypercubeConstant d N r) ^ (1 / r) *
        (∫ ξ, (P.rnDeriv volume ξ).toReal ^ ((d : ℝ) / ((d : ℝ) + r))) ^
          (((d : ℝ) + r) / ((d : ℝ) * r)) := by
    have hQ_nn : 0 ≤ hypercubeConstant d N r := by
      rw [hypercubeConstant_def]; exact ENNReal.toReal_nonneg
    have hI_nn : 0 ≤ ∫ ξ, (P.rnDeriv volume ξ).toReal ^ ((d : ℝ) / ((d : ℝ) + r)) :=
      integral_nonneg fun _ ↦ Real.rpow_nonneg ENNReal.toReal_nonneg _
    rw [Real.mul_rpow hQ_nn (Real.rpow_nonneg hI_nn _), ← Real.rpow_mul hI_nn,
      show (((d : ℝ) + r) / (d : ℝ)) * (1 / r) = ((d : ℝ) + r) / ((d : ℝ) * r) by ring]
  rw [← h_lim_eq]
  refine hrpow.congr' (Eventually.of_forall fun n ↦ ?_)
  change ((n : ℝ) ^ (r / (d : ℝ)) *
      realOptQuantizationDistortion (seminormDist N) P Set.univ r n) ^ (1 / r) =
    (n : ℝ) ^ ((1 : ℝ) / (d : ℝ)) *
      realOptQuantizationError (seminormDist N) P Set.univ r n
  rw [Real.mul_rpow (Real.rpow_nonneg (Nat.cast_nonneg n) _)
    (realOptQuantizationDistortion_nonneg _ _ _ _ _),
    ← Real.rpow_mul (Nat.cast_nonneg n),
    show (r / (d : ℝ)) * (1 / r) = (1 : ℝ) / (d : ℝ) by field_simp [hr.ne', hd_pos.ne'],
    realOptQuantizationDistortion_def, ENNReal.toReal_rpow,
    ← optQuantizationError_def, ← realOptQuantizationError_def]

/-- Sharp Zador distortion limit formulated with the ambient `‖ξ‖ₑ ^ (r + δ)` moment condition. -/
theorem tendsto_optQuantizationDistortion_zador_of_enorm {d : ℕ} (hd : 1 ≤ d)
    (N : Seminorm ℝ (EuclideanSpace ℝ (Fin d))) (hN : ∀ x, N x = 0 → x = 0)
    {r δ : ℝ} (hr : 0 < r) (hδ : 0 < δ)
    (P : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure P]
    (hmom : ∫⁻ ξ, ‖ξ‖ₑ ^ (r + δ) ∂P < ⊤) :
    Tendsto (fun n : ℕ ↦
        ENNReal.ofReal ((n : ℝ) ^ (r / (d : ℝ))) *
          optQuantizationDistortion (seminormDist N) P Set.univ r n)
      atTop (𝓝 (hypercubeConstantENNReal d N r *
        (∫⁻ ξ, (P.rnDeriv volume ξ) ^ ((d : ℝ) / ((d : ℝ) + r)) ∂volume) ^
          (((d : ℝ) + r) / (d : ℝ)))) :=
  tendsto_optQuantizationDistortion_zador hd N hN hr hδ P
    ((lintegral_seminorm_rpow_lt_top_iff_enorm N hN P (add_pos hr hδ).le).mpr hmom)

/-- Sharp Zador `L^r`-error limit formulated with the ambient `‖ξ‖ₑ ^ (r + δ)` moment condition. -/
theorem tendsto_optQuantizationError_zador_of_enorm {d : ℕ} (hd : 1 ≤ d)
    (N : Seminorm ℝ (EuclideanSpace ℝ (Fin d))) (hN : ∀ x, N x = 0 → x = 0)
    {r δ : ℝ} (hr : 0 < r) (hδ : 0 < δ)
    (P : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure P]
    (hmom : ∫⁻ ξ, ‖ξ‖ₑ ^ (r + δ) ∂P < ⊤) :
    Tendsto (fun n : ℕ ↦
        ENNReal.ofReal ((n : ℝ) ^ ((1 : ℝ) / (d : ℝ))) *
          optQuantizationError (seminormDist N) P Set.univ r n)
      atTop (𝓝 (hypercubeConstantENNReal d N r ^ (1 / r) *
        (∫⁻ ξ, (P.rnDeriv volume ξ) ^ ((d : ℝ) / ((d : ℝ) + r)) ∂volume) ^
          (((d : ℝ) + r) / ((d : ℝ) * r)))) :=
  tendsto_optQuantizationError_zador hd N hN hr hδ P
    ((lintegral_seminorm_rpow_lt_top_iff_enorm N hN P (add_pos hr hδ).le).mpr hmom)

/-- Real-valued Zador distortion limit under `‖ξ‖ₑ ^ (r + δ)` moment finiteness. -/
theorem tendsto_realOptQuantizationDistortion_zador_of_enorm {d : ℕ} (hd : 1 ≤ d)
    (N : Seminorm ℝ (EuclideanSpace ℝ (Fin d))) (hN : ∀ x, N x = 0 → x = 0)
    {r δ : ℝ} (hr : 0 < r) (hδ : 0 < δ)
    (P : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure P]
    (hmom : ∫⁻ ξ, ‖ξ‖ₑ ^ (r + δ) ∂P < ⊤) :
    Tendsto (fun n : ℕ ↦
        (n : ℝ) ^ (r / (d : ℝ)) *
          realOptQuantizationDistortion (seminormDist N) P Set.univ r n)
      atTop (𝓝 (hypercubeConstant d N r *
        (∫ ξ, (P.rnDeriv volume ξ).toReal ^ ((d : ℝ) / ((d : ℝ) + r))) ^
          (((d : ℝ) + r) / (d : ℝ)))) :=
  tendsto_realOptQuantizationDistortion_zador hd N hN hr hδ P
    ((lintegral_seminorm_rpow_lt_top_iff_enorm N hN P (add_pos hr hδ).le).mpr hmom)

/-- Real-valued Zador `L^r`-error limit under `‖ξ‖ₑ ^ (r + δ)` moment finiteness. -/
theorem tendsto_realOptQuantizationError_zador_of_enorm {d : ℕ} (hd : 1 ≤ d)
    (N : Seminorm ℝ (EuclideanSpace ℝ (Fin d))) (hN : ∀ x, N x = 0 → x = 0)
    {r δ : ℝ} (hr : 0 < r) (hδ : 0 < δ)
    (P : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure P]
    (hmom : ∫⁻ ξ, ‖ξ‖ₑ ^ (r + δ) ∂P < ⊤) :
    Tendsto (fun n : ℕ ↦
        (n : ℝ) ^ ((1 : ℝ) / (d : ℝ)) *
          realOptQuantizationError (seminormDist N) P Set.univ r n)
      atTop (𝓝 ((hypercubeConstant d N r) ^ (1 / r) *
        (∫ ξ, (P.rnDeriv volume ξ).toReal ^ ((d : ℝ) / ((d : ℝ) + r))) ^
          (((d : ℝ) + r) / ((d : ℝ) * r)))) :=
  tendsto_realOptQuantizationError_zador hd N hN hr hδ P
    ((lintegral_seminorm_rpow_lt_top_iff_enorm N hN P (add_pos hr hδ).le).mpr hmom)

/-- For Euclidean `edist` on `ℝ^d` and a nonempty closed convex set `S` carrying full `P`-measure
(`P Sᶜ = 0`), restricting codebooks to `S` leaves `optQuantizationDistortion` unchanged. -/
theorem optQuantizationDistortion_edist_closedConvex_eq {d : ℕ}
    (P : Measure (EuclideanSpace ℝ (Fin d)))
    {S : Set (EuclideanSpace ℝ (Fin d))} (hS_ne : S.Nonempty) (hS_closed : IsClosed S)
    (hS_conv : Convex ℝ S) (hP_supp : P Sᶜ = 0) {r : ℝ} (hr : 0 ≤ r) (n : ℕ) :
    optQuantizationDistortion edist P S r n =
      optQuantizationDistortion edist P Set.univ r n := by
  classical
  refine le_antisymm ?_ (optQuantizationDistortion_antitone_set edist P r n (Set.subset_univ S))
  have hproj : ∀ a : EuclideanSpace ℝ (Fin d), ∃ v ∈ S, ∀ ξ ∈ S, edist ξ v ≤ edist ξ a := by
    intro a
    obtain ⟨v, hvS, hv_min⟩ :=
      exists_norm_eq_iInf_of_complete_convex hS_ne hS_closed.isComplete hS_conv a
    refine ⟨v, hvS, fun ξ hξS ↦ ?_⟩
    have hinner : inner ℝ (a - v) (ξ - v) ≤ 0 :=
      (norm_eq_iInf_iff_real_inner_le_zero hS_conv hvS).mp hv_min ξ hξS
    have hsq : ‖ξ - v‖ ^ 2 ≤ ‖ξ - a‖ ^ 2 := by
      calc ‖ξ - v‖ ^ 2
        _ ≤ ‖ξ - v‖ ^ 2 - 2 * inner ℝ (ξ - v) (a - v) + ‖a - v‖ ^ 2 := by
            rw [real_inner_comm]
            have h0 : 0 ≤ ‖a - v‖ ^ 2 := sq_nonneg _
            linarith
        _ = ‖(ξ - v) - (a - v)‖ ^ 2 := (@norm_sub_sq ℝ _ _ _ _ (ξ - v) (a - v)).symm
        _ = ‖ξ - a‖ ^ 2 := by
            rw [show (ξ - v) - (a - v) = ξ - a by abel]
    have hnorm : ‖ξ - v‖ ≤ ‖ξ - a‖ :=
      nonneg_le_nonneg_of_sq_le_sq (norm_nonneg _) (by simpa [sq] using hsq)
    simpa only [edist_dist, dist_eq_norm] using ENNReal.ofReal_le_ofReal hnorm
  choose proj hproj_mem hproj_le using hproj
  refine le_iInf fun Γ ↦ le_iInf fun _ ↦ le_iInf fun hΓ ↦ le_iInf fun hcard ↦ ?_
  let Γ' : Finset (EuclideanSpace ℝ (Fin d)) := Γ.image proj
  have hΓ'S : (Γ' : Set (EuclideanSpace ℝ (Fin d))) ⊆ S := by
    intro b hb
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hb) with ⟨a, _, rfl⟩
    exact hproj_mem a
  have hΓ' : Γ'.Nonempty := hΓ.image proj
  have hΓ'_card : Γ'.card ≤ n := Finset.card_image_le.trans hcard
  refine (optQuantizationDistortion_le_of_subset edist P S r hΓ'S hΓ' hΓ'_card).trans ?_
  rw [quantizationDistortion_of_nonempty _ _ _ hΓ',
    quantizationDistortion_of_nonempty _ _ _ hΓ]
  refine lintegral_mono_ae ?_
  filter_upwards [mem_ae_iff.mpr hP_supp] with ξ hξS
  refine ENNReal.rpow_le_rpow ?_ hr
  obtain ⟨a, ha, ha_min⟩ := Finset.exists_mem_eq_inf' hΓ fun a ↦ edist ξ a
  rw [ha_min]
  exact (Finset.inf'_le (fun b ↦ edist ξ b) (Finset.mem_image_of_mem proj ha)).trans
    (hproj_le a ξ hξS)

/-- Euclidean Zador distortion limit restricted to codebooks inside a closed convex support `S`. -/
theorem tendsto_optQuantizationDistortion_zador_edist_closedConvex {d : ℕ} (hd : 1 ≤ d)
    {r δ : ℝ} (hr : 0 < r) (hδ : 0 < δ)
    (P : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure P]
    {S : Set (EuclideanSpace ℝ (Fin d))} (hS_ne : S.Nonempty) (hS_closed : IsClosed S)
    (hS_conv : Convex ℝ S) (hP_supp : P Sᶜ = 0)
    (hmom : ∫⁻ ξ, ‖ξ‖ₑ ^ (r + δ) ∂P < ⊤) :
    Tendsto (fun n : ℕ ↦
        ENNReal.ofReal ((n : ℝ) ^ (r / (d : ℝ))) *
          optQuantizationDistortion edist P S r n)
      atTop (𝓝 (hypercubeConstantENNReal d (normSeminorm ℝ (EuclideanSpace ℝ (Fin d))) r *
        (∫⁻ ξ, (P.rnDeriv volume ξ) ^ ((d : ℝ) / ((d : ℝ) + r)) ∂volume) ^
          (((d : ℝ) + r) / (d : ℝ)))) := by
  simp_rw [optQuantizationDistortion_edist_closedConvex_eq P hS_ne hS_closed hS_conv hP_supp hr.le,
    ← seminormDist_normSeminorm_eq_edist]
  exact tendsto_optQuantizationDistortion_zador_of_enorm hd
    (normSeminorm ℝ (EuclideanSpace ℝ (Fin d))) (fun _ h ↦ norm_eq_zero.mp h) hr hδ P hmom

/-- Real-valued Euclidean Zador `L^r`-error limit restricted to codebooks inside a closed convex
support `S`. -/
theorem tendsto_realOptQuantizationError_zador_edist_closedConvex {d : ℕ} (hd : 1 ≤ d)
    {r δ : ℝ} (hr : 0 < r) (hδ : 0 < δ)
    (P : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure P]
    {S : Set (EuclideanSpace ℝ (Fin d))} (hS_ne : S.Nonempty) (hS_closed : IsClosed S)
    (hS_conv : Convex ℝ S) (hP_supp : P Sᶜ = 0)
    (hmom : ∫⁻ ξ, ‖ξ‖ₑ ^ (r + δ) ∂P < ⊤) :
    Tendsto (fun n : ℕ ↦
        (n : ℝ) ^ ((1 : ℝ) / (d : ℝ)) *
          realOptQuantizationError edist P S r n)
      atTop (𝓝 ((hypercubeConstant d (normSeminorm ℝ (EuclideanSpace ℝ (Fin d))) r) ^ (1 / r) *
        (∫ ξ, (P.rnDeriv volume ξ).toReal ^ ((d : ℝ) / ((d : ℝ) + r))) ^
          (((d : ℝ) + r) / ((d : ℝ) * r)))) := by
  have heq : ∀ n : ℕ, realOptQuantizationError edist P S r n =
      realOptQuantizationError (seminormDist (normSeminorm ℝ (EuclideanSpace ℝ (Fin d))))
        P Set.univ r n := fun n ↦ by
    rw [realOptQuantizationError_def, optQuantizationError_def,
      optQuantizationDistortion_edist_closedConvex_eq P hS_ne hS_closed hS_conv hP_supp hr.le,
      ← seminormDist_normSeminorm_eq_edist, ← optQuantizationError_def,
      ← realOptQuantizationError_def]
  simp_rw [heq]
  exact tendsto_realOptQuantizationError_zador_of_enorm hd
    (normSeminorm ℝ (EuclideanSpace ℝ (Fin d))) (fun _ h ↦ norm_eq_zero.mp h) hr hδ P hmom

end ZadorSharpLimit

end InformationTheory

end
