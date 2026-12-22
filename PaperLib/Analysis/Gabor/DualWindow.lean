module

public import PaperLib.Analysis.Gabor.RonShen
public import PaperLib.Analysis.SeipSamplingInterpolation.FrameSynthesis

/-!
# Alternate Dual Frames and Dual Gabor Windows

Operator theory of alternate dual Hilbert frames, the Li–Christensen characterization of all dual
frames, Weyl commutation of mixed Gabor frame operators, canonical dual Gabor windows, Stoeva's
characterization of all dual Gabor windows and real-valued compactly supported dual windows, and
the Arefijamaal–Zekaee alternate dual construction.

## Main declarations

- Dual Hilbert frames (`InnerProductSpace`): `IsDualFrame`, `isDualFrame_def`, `isDualFrame_iff`,
  `IsDualFrame.symm`, `isDualFrame_comm`, `IsBesselFamily.zero`, `IsBesselFamily.neg`,
  `IsBesselFamily.smul`, `IsBesselFamily.add`, `IsBesselFamily.sub`, `IsBesselFamily.comp_clm`,
  `isDualFrame_iff_synthesisCLM_comp_analysisCLM`, `IsDualFrame.exists_isHilbertFrame_left`,
  `IsDualFrame.exists_isHilbertFrame_right`, `IsHilbertFrame.isDualFrame_dualFamily`,
  `isDualFrame_iff_exists_bessel_perturbation`, `isDualFrame_iff_exists_bessel_hasSum`,
  `exists_dualFrame_mercedesBenzFrame_ne_dualFamily`, `isDualFrame_basisFun_finTwo_iff_eq`.
- Dual Gabor windows & commutation (`Gabor`): `IsGaborBesselLp`, `IsGaborBessel`,
  `MemWienerShiftSpace.isGaborBessel`, `IsDualGaborWindowLp`, `IsDualGaborWindow`,
  `isDualGaborWindowLp_translateLp_iff`, `isDualGaborWindow_translateFun_iff`,
  `mixedGaborFrameCLM`, `mixedGaborFrameCLM_timeFreqShiftLp`, `frameCLM_timeFreqShiftLp`,
  `frameEquiv_symm_timeFreqShiftLp`, `dualFamily_gaborSystemLp_eq`,
  `isDualGaborWindowLp_frameEquiv_symm`.
- Stoeva & Arefijamaal–Zekaee dual characterizations (`Gabor`):
  `isDualGaborWindowLp_iff_exists_bessel`, `isDualGaborWindowLp_iff_exists_bessel_hasSum`,
  `isDualGaborWindowLp_arefijamaal`, `isDualGaborWindow_indicator_Ico_one_one`,
  `MeasureTheory.MemLp.ofReal_complex`, `trigModProj`, `trigModTermFun`, `trigModTermLp`,
  `exists_finset_inner_gaborSystemLp_eq_zero`, `real_compactSupport_dualGaborWindow_iff`.

## References

* Sruthi Raghoothaman, Noufal Asharaf, *Performance Assessment and Construction of Compactly
  Supported Dual Windows for B-spline and Exponential B-spline Gabor Frames*, arXiv:2511.01726
  (2025) (source licensed under CC BY 4.0).
-/

public noncomputable section

open Filter MeasureTheory Set Topology ContinuousLinearMap
open scoped InnerProductSpace ENNReal NNReal ComplexConjugate lp

namespace InnerProductSpace

/-! ### Alternate dual Hilbert frames and Bessel algebra -/

section DualFrames

variable {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

variable (𝕜) in
/-- Two indexed families `v, w : ι → H` over `𝕜` form a dual frame pair if both are Bessel
families and reconstruct every `x : H` via `x = ∑' i, ⟪v i, x⟫_𝕜 • w i = ∑' i, ⟪w i, x⟫_𝕜 • v i`. -/
def IsDualFrame (v w : ι → H) : Prop :=
  (∃ Bv : ℝ, IsBesselFamily 𝕜 v Bv) ∧ (∃ Bw : ℝ, IsBesselFamily 𝕜 w Bw) ∧
    (∀ x : H, HasSum (fun i ↦ ⟪v i, x⟫_𝕜 • w i) x) ∧
    (∀ x : H, HasSum (fun i ↦ ⟪w i, x⟫_𝕜 • v i) x)
variable (𝕜) in
theorem isDualFrame_def (v w : ι → H) : IsDualFrame 𝕜 v w =
    ((∃ Bv : ℝ, IsBesselFamily 𝕜 v Bv) ∧ (∃ Bw : ℝ, IsBesselFamily 𝕜 w Bw) ∧
      (∀ x : H, HasSum (fun i ↦ ⟪v i, x⟫_𝕜 • w i) x) ∧
      (∀ x : H, HasSum (fun i ↦ ⟪w i, x⟫_𝕜 • v i) x)) := by rfl
@[simp, grind =] theorem isDualFrame_iff {v w : ι → H} : IsDualFrame 𝕜 v w ↔
    (∃ Bv : ℝ, IsBesselFamily 𝕜 v Bv) ∧ (∃ Bw : ℝ, IsBesselFamily 𝕜 w Bw) ∧
      (∀ x : H, HasSum (fun i ↦ ⟪v i, x⟫_𝕜 • w i) x) ∧
      (∀ x : H, HasSum (fun i ↦ ⟪w i, x⟫_𝕜 • v i) x) := by rfl
/-- Left Bessel existence from `IsDualFrame`. -/
theorem IsDualFrame.exists_isBesselFamily_left {v w : ι → H} (h : IsDualFrame 𝕜 v w) :
    ∃ Bv : ℝ, IsBesselFamily 𝕜 v Bv := h.1
/-- Right Bessel existence from `IsDualFrame`. -/
theorem IsDualFrame.exists_isBesselFamily_right {v w : ι → H} (h : IsDualFrame 𝕜 v w) :
    ∃ Bw : ℝ, IsBesselFamily 𝕜 w Bw := h.2.1
/-- Symmetry of `IsDualFrame`. -/
theorem IsDualFrame.symm {v w : ι → H} (h : IsDualFrame 𝕜 v w) : IsDualFrame 𝕜 w v :=
  ⟨h.2.1, h.1, h.2.2.2, h.2.2.1⟩
/-- Symmetry equivalence for `IsDualFrame`. -/
theorem isDualFrame_comm {v w : ι → H} : IsDualFrame 𝕜 v w ↔ IsDualFrame 𝕜 w v :=
  ⟨IsDualFrame.symm, IsDualFrame.symm⟩

/-- Invariance of `IsBesselFamily` under coordinatewise unimodular scaling. -/
theorem isBesselFamily_unit_smul_iff {v : ι → H} {u : ι → 𝕜} (hu : ∀ i, ‖u i‖ = 1) {B : ℝ} :
    IsBesselFamily 𝕜 (fun i ↦ u i • v i) B ↔ IsBesselFamily 𝕜 v B := by
  simp only [isBesselFamily_iff]
  simp_rw [fun (x : H) (i : ι) ↦ show ‖⟪u i • v i, x⟫_𝕜‖ ^ 2 = ‖⟪v i, x⟫_𝕜‖ ^ 2 by
    rw [inner_smul_left, norm_mul, RCLike.norm_conj, hu i, one_mul]]

/-- Equivalence of `IsDualFrame` under index reparametrization by `σ : ι' ≃ ι`. -/
theorem isDualFrame_comp_equiv_iff {ι' : Type*} {v w : ι → H} (σ : ι' ≃ ι) :
    IsDualFrame 𝕜 (v ∘ σ) (w ∘ σ) ↔ IsDualFrame 𝕜 v w := by
  simp only [isDualFrame_iff, isBesselFamily_comp_equiv_iff σ]
  exact and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr (forall_congr' fun x ↦ σ.hasSum_iff (f := fun i ↦ ⟪v i, x⟫_𝕜 • w i))
      (forall_congr' fun x ↦ σ.hasSum_iff (f := fun i ↦ ⟪w i, x⟫_𝕜 • v i))

/-- Invariance of `IsDualFrame` under simultaneous coordinatewise unimodular scaling. -/
theorem isDualFrame_unit_smul_iff {v w : ι → H} {u : ι → 𝕜} (hu : ∀ i, ‖u i‖ = 1) :
    IsDualFrame 𝕜 (fun i ↦ u i • v i) (fun i ↦ u i • w i) ↔ IsDualFrame 𝕜 v w := by
  simp only [isDualFrame_iff, isBesselFamily_unit_smul_iff hu]
  simp_rw [fun (a b : ι → H) (x : H) (i : ι) ↦
    show ⟪u i • a i, x⟫_𝕜 • (u i • b i) = ⟪a i, x⟫_𝕜 • b i by
      rw [inner_smul_left, smul_smul, mul_right_comm ((starRingEnd 𝕜) (u i)) ⟪a i, x⟫_𝕜 (u i),
        mul_comm ((starRingEnd 𝕜) (u i)) (u i), RCLike.mul_conj, ← RCLike.ofReal_pow, hu i,
        one_pow, RCLike.ofReal_one, one_mul]]

/-- Invariance of `IsDualFrame` under a surjective linear isometry `e : H ≃ₗᵢ[𝕜] H'`. -/
theorem isDualFrame_map_linearIsometryEquiv_iff {H' : Type*} [NormedAddCommGroup H']
    [InnerProductSpace 𝕜 H'] {v w : ι → H} (e : H ≃ₗᵢ[𝕜] H') :
    IsDualFrame 𝕜 (fun i ↦ e (v i)) (fun i ↦ e (w i)) ↔ IsDualFrame 𝕜 v w := by
  have hs : ∀ a b : ι → H, (∀ y : H', HasSum (fun i ↦ ⟪e (a i), y⟫_𝕜 • e (b i)) y) ↔
      (∀ x : H, HasSum (fun i ↦ ⟪a i, x⟫_𝕜 • b i) x) := fun a b ↦ ⟨fun h x ↦ by
    have hx : HasSum (fun i ↦ e.symm (⟪e (a i), e x⟫_𝕜 • e (b i))) (e.symm (e x)) :=
      (h (e x)).map e.symm.toLinearEquiv.toAddMonoidHom e.symm.continuous
    simpa only [map_smul, e.symm_apply_apply, e.inner_map_map] using hx, fun h y ↦ by
    have hx : HasSum (fun i ↦ e (⟪a i, e.symm y⟫_𝕜 • b i)) (e (e.symm y)) :=
      (h (e.symm y)).map e.toLinearEquiv.toAddMonoidHom e.continuous
    have he : ∀ i, e (⟪a i, e.symm y⟫_𝕜 • b i) = ⟪e (a i), y⟫_𝕜 • e (b i) := fun i ↦ by
      rw [map_smul, ← e.apply_symm_apply y, e.inner_map_map, e.apply_symm_apply]
    simpa only [he, e.apply_symm_apply] using hx⟩
  simp only [isDualFrame_iff, isBesselFamily_map_linearIsometryEquiv_iff e, hs v w, hs w v]

end DualFrames

section BesselAlgebra

variable {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- The zero family `fun _ : ι ↦ (0 : H)` is a `0`-Bessel family. -/
theorem IsBesselFamily.zero : IsBesselFamily 𝕜 (fun _ : ι ↦ (0 : H)) 0 :=
  isBesselFamily_iff.mpr ⟨le_rfl, fun _ ↦ by simp⟩
/-- Negation preserves Bessel families with the same bound. -/
theorem IsBesselFamily.neg {v : ι → H} {B : ℝ} (hv : IsBesselFamily 𝕜 v B) :
    IsBesselFamily 𝕜 (fun i ↦ -v i) B := isBesselFamily_iff.mpr ⟨hv.nonneg, fun x ↦ by
  simpa [inner_neg_left, norm_neg] using ⟨hv.summable x, hv.tsum_le x⟩⟩
/-- Scaling a `B`-Bessel family by `c : 𝕜` gives a `(‖c‖ ^ 2 * B)`-Bessel family. -/
theorem IsBesselFamily.smul {v : ι → H} {B : ℝ} (hv : IsBesselFamily 𝕜 v B) (c : 𝕜) :
    IsBesselFamily 𝕜 (fun i ↦ c • v i) (‖c‖ ^ 2 * B) := by
  refine isBesselFamily_iff.mpr ⟨mul_nonneg (sq_nonneg _) hv.nonneg, fun x ↦ ?_⟩
  simp_rw [show ∀ i : ι, ‖⟪c • v i, x⟫_𝕜‖ ^ 2 = ‖c‖ ^ 2 * ‖⟪v i, x⟫_𝕜‖ ^ 2 from fun i ↦ by
    rw [inner_smul_left, norm_mul, RCLike.norm_conj, mul_pow]]
  exact ⟨(hv.summable x).mul_left _,
    by rw [tsum_mul_left, mul_assoc]; exact mul_le_mul_of_nonneg_left (hv.tsum_le x) (sq_nonneg _)⟩
/-- Pointwise sum of a `B₁`-Bessel family and a `B₂`-Bessel family is `(2 * B₁ + 2 * B₂)`-Bessel. -/
theorem IsBesselFamily.add {v₁ v₂ : ι → H} {B₁ B₂ : ℝ} (hv₁ : IsBesselFamily 𝕜 v₁ B₁)
    (hv₂ : IsBesselFamily 𝕜 v₂ B₂) : IsBesselFamily 𝕜 (fun i ↦ v₁ i + v₂ i) (2 * B₁ + 2 * B₂) := by
  refine isBesselFamily_iff.mpr ⟨by linarith [hv₁.nonneg, hv₂.nonneg], fun x ↦ ?_⟩
  have hle : ∀ i, ‖⟪v₁ i + v₂ i, x⟫_𝕜‖ ^ 2 ≤ 2 * ‖⟪v₁ i, x⟫_𝕜‖ ^ 2 + 2 * ‖⟪v₂ i, x⟫_𝕜‖ ^ 2 :=
    fun i ↦ by
      rw [inner_add_left]; have := norm_add_le ⟪v₁ i, x⟫_𝕜 ⟪v₂ i, x⟫_𝕜
      nlinarith [sq_nonneg (‖⟪v₁ i, x⟫_𝕜‖ - ‖⟪v₂ i, x⟫_𝕜‖), norm_nonneg ⟪v₁ i, x⟫_𝕜,
        norm_nonneg ⟪v₂ i, x⟫_𝕜, norm_nonneg (⟪v₁ i, x⟫_𝕜 + ⟪v₂ i, x⟫_𝕜)]
  have hdom := ((hv₁.summable x).mul_left 2).add ((hv₂.summable x).mul_left 2)
  have hsum := Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) hle hdom
  refine ⟨hsum, (hsum.tsum_le_tsum hle hdom).trans ?_⟩
  rw [Summable.tsum_add ((hv₁.summable x).mul_left 2) ((hv₂.summable x).mul_left 2),
    tsum_mul_left, tsum_mul_left]; nlinarith [hv₁.tsum_le x, hv₂.tsum_le x]
/-- Pointwise difference of a `B₁`- and `B₂`-Bessel family is `(2 * B₁ + 2 * B₂)`-Bessel. -/
theorem IsBesselFamily.sub {v₁ v₂ : ι → H} {B₁ B₂ : ℝ} (hv₁ : IsBesselFamily 𝕜 v₁ B₁)
    (hv₂ : IsBesselFamily 𝕜 v₂ B₂) : IsBesselFamily 𝕜 (fun i ↦ v₁ i - v₂ i) (2 * B₁ + 2 * B₂) := by
  simpa only [sub_eq_add_neg] using hv₁.add hv₂.neg

/-- `IsBesselFamily.analysisCLM` is independent of the Bessel bound. -/
theorem IsBesselFamily.analysisCLM_congr_bound {v : ι → H} {B₁ B₂ : ℝ}
    (hv₁ : IsBesselFamily 𝕜 v B₁) (hv₂ : IsBesselFamily 𝕜 v B₂) :
    hv₁.analysisCLM = hv₂.analysisCLM := by ext x i; simp
/-- Analysis operator of the zero family is `0`. -/
theorem IsBesselFamily.analysisCLM_zero :
    (IsBesselFamily.zero (𝕜 := 𝕜) (H := H) (ι := ι)).analysisCLM = 0 := by ext x i; simp
/-- Analysis operator of `-v` is `-hv.analysisCLM`. -/
theorem IsBesselFamily.analysisCLM_neg {v : ι → H} {B : ℝ} (hv : IsBesselFamily 𝕜 v B) :
    hv.neg.analysisCLM = -hv.analysisCLM := by ext x i; simp [inner_neg_left]
/-- Analysis operator of `c • v` is `star c • hv.analysisCLM`. -/
theorem IsBesselFamily.analysisCLM_smul {v : ι → H} {B : ℝ} (hv : IsBesselFamily 𝕜 v B) (c : 𝕜) :
    (hv.smul c).analysisCLM = star c • hv.analysisCLM := by ext x i; simp [inner_smul_left]
/-- Analysis operator of `v₁ + v₂` is `hv₁.analysisCLM + hv₂.analysisCLM`. -/
theorem IsBesselFamily.analysisCLM_add {v₁ v₂ : ι → H} {B₁ B₂ : ℝ}
    (hv₁ : IsBesselFamily 𝕜 v₁ B₁) (hv₂ : IsBesselFamily 𝕜 v₂ B₂) :
    (hv₁.add hv₂).analysisCLM = hv₁.analysisCLM + hv₂.analysisCLM := by
  ext x i; simp [inner_add_left]
/-- Analysis operator of `v₁ - v₂` is `hv₁.analysisCLM - hv₂.analysisCLM`. -/
theorem IsBesselFamily.analysisCLM_sub {v₁ v₂ : ι → H} {B₁ B₂ : ℝ}
    (hv₁ : IsBesselFamily 𝕜 v₁ B₁) (hv₂ : IsBesselFamily 𝕜 v₂ B₂) :
    (hv₁.sub hv₂).analysisCLM = hv₁.analysisCLM - hv₂.analysisCLM := by
  ext x i; simp [inner_sub_left]

section Complete

variable [CompleteSpace H]

/-- Image of a `B`-Bessel family under `T : H →L[𝕜] H'` is `(B * ‖T‖ ^ 2)`-Bessel. -/
theorem IsBesselFamily.comp_clm {H' : Type*} [NormedAddCommGroup H'] [InnerProductSpace 𝕜 H']
    [CompleteSpace H'] {v : ι → H} {B : ℝ} (hv : IsBesselFamily 𝕜 v B) (T : H →L[𝕜] H') :
    IsBesselFamily 𝕜 (fun i ↦ T (v i)) (B * ‖T‖ ^ 2) := by
  refine isBesselFamily_iff.mpr ⟨mul_nonneg hv.nonneg (sq_nonneg _), fun x ↦ ?_⟩
  simp_rw [fun i : ι ↦ show ‖⟪T (v i), x⟫_𝕜‖ ^ 2 = ‖⟪v i, T.adjoint x⟫_𝕜‖ ^ 2 by
    rw [T.adjoint_inner_right]]
  refine ⟨hv.summable (T.adjoint x), (hv.tsum_le (T.adjoint x)).trans ?_⟩
  have hnorm : ‖T.adjoint x‖ ^ 2 ≤ ‖T‖ ^ 2 * ‖x‖ ^ 2 :=
    (pow_le_pow_left₀ (norm_nonneg _) (T.adjoint.le_opNorm x) 2).trans_eq
      (by rw [mul_pow, LinearIsometryEquiv.norm_map])
  nlinarith [hv.nonneg]

/-- `IsBesselFamily.synthesisCLM` is independent of the Bessel bound. -/
theorem IsBesselFamily.synthesisCLM_congr_bound {v : ι → H} {B₁ B₂ : ℝ}
    (hv₁ : IsBesselFamily 𝕜 v B₁) (hv₂ : IsBesselFamily 𝕜 v B₂) :
    hv₁.synthesisCLM = hv₂.synthesisCLM := by
  rw [IsBesselFamily.synthesisCLM_def, IsBesselFamily.synthesisCLM_def,
    hv₁.analysisCLM_congr_bound hv₂]
/-- `IsBesselFamily.synthesisCLM` agrees for extensionally equal families. -/
theorem IsBesselFamily.synthesisCLM_congr {v w : ι → H} {B₁ B₂ : ℝ} (hvw : v = w)
    (hv : IsBesselFamily 𝕜 v B₁) (hw : IsBesselFamily 𝕜 w B₂) :
    hv.synthesisCLM = hw.synthesisCLM := by subst hvw; exact hv.synthesisCLM_congr_bound hw
/-- `IsBesselFamily.frameCLM` is independent of the Bessel bound. -/
theorem IsBesselFamily.frameCLM_congr_bound {v : ι → H} {B₁ B₂ : ℝ}
    (hv₁ : IsBesselFamily 𝕜 v B₁) (hv₂ : IsBesselFamily 𝕜 v B₂) :
    hv₁.frameCLM = hv₂.frameCLM := by
  rw [IsBesselFamily.frameCLM_def, IsBesselFamily.frameCLM_def,
    hv₁.synthesisCLM_congr_bound hv₂, hv₁.analysisCLM_congr_bound hv₂]
/-- Synthesis operator of the zero family is `0`. -/
theorem IsBesselFamily.synthesisCLM_zero :
    (IsBesselFamily.zero (𝕜 := 𝕜) (H := H) (ι := ι)).synthesisCLM = 0 := by
  rw [IsBesselFamily.synthesisCLM_def, IsBesselFamily.analysisCLM_zero, map_zero]
/-- Synthesis operator of `-v` is `-hv.synthesisCLM`. -/
theorem IsBesselFamily.synthesisCLM_neg {v : ι → H} {B : ℝ} (hv : IsBesselFamily 𝕜 v B) :
    hv.neg.synthesisCLM = -hv.synthesisCLM := by
  rw [IsBesselFamily.synthesisCLM_def, hv.analysisCLM_neg, map_neg,
    ← IsBesselFamily.synthesisCLM_def]
/-- Synthesis operator of `c • v` is `c • hv.synthesisCLM`. -/
theorem IsBesselFamily.synthesisCLM_smul {v : ι → H} {B : ℝ} (hv : IsBesselFamily 𝕜 v B) (c : 𝕜) :
    (hv.smul c).synthesisCLM = c • hv.synthesisCLM := by
  rw [IsBesselFamily.synthesisCLM_def, hv.analysisCLM_smul, map_smulₛₗ,
    ← IsBesselFamily.synthesisCLM_def]; simp [← RCLike.star_def]
/-- Synthesis operator of `v₁ + v₂` is `hv₁.synthesisCLM + hv₂.synthesisCLM`. -/
theorem IsBesselFamily.synthesisCLM_add {v₁ v₂ : ι → H} {B₁ B₂ : ℝ}
    (hv₁ : IsBesselFamily 𝕜 v₁ B₁) (hv₂ : IsBesselFamily 𝕜 v₂ B₂) :
    (hv₁.add hv₂).synthesisCLM = hv₁.synthesisCLM + hv₂.synthesisCLM := by
  rw [IsBesselFamily.synthesisCLM_def, hv₁.analysisCLM_add hv₂, map_add,
    ← IsBesselFamily.synthesisCLM_def, ← IsBesselFamily.synthesisCLM_def]
/-- Pointwise synthesis of `v₁ + v₂`. -/
theorem IsBesselFamily.synthesisCLM_add_apply {v₁ v₂ : ι → H} {B₁ B₂ : ℝ}
    (hv₁ : IsBesselFamily 𝕜 v₁ B₁) (hv₂ : IsBesselFamily 𝕜 v₂ B₂) (c : lp (fun _ : ι ↦ 𝕜) 2) :
    (hv₁.add hv₂).synthesisCLM c = hv₁.synthesisCLM c + hv₂.synthesisCLM c := by
  rw [hv₁.synthesisCLM_add hv₂, add_apply]
/-- Synthesis operator of `v₁ - v₂` is `hv₁.synthesisCLM - hv₂.synthesisCLM`. -/
theorem IsBesselFamily.synthesisCLM_sub {v₁ v₂ : ι → H} {B₁ B₂ : ℝ}
    (hv₁ : IsBesselFamily 𝕜 v₁ B₁) (hv₂ : IsBesselFamily 𝕜 v₂ B₂) :
    (hv₁.sub hv₂).synthesisCLM = hv₁.synthesisCLM - hv₂.synthesisCLM := by
  rw [IsBesselFamily.synthesisCLM_def, hv₁.analysisCLM_sub hv₂, map_sub,
    ← IsBesselFamily.synthesisCLM_def, ← IsBesselFamily.synthesisCLM_def]
/-- Pointwise synthesis of `v₁ - v₂`. -/
theorem IsBesselFamily.synthesisCLM_sub_apply {v₁ v₂ : ι → H} {B₁ B₂ : ℝ}
    (hv₁ : IsBesselFamily 𝕜 v₁ B₁) (hv₂ : IsBesselFamily 𝕜 v₂ B₂) (c : lp (fun _ : ι ↦ 𝕜) 2) :
    (hv₁.sub hv₂).synthesisCLM c = hv₁.synthesisCLM c - hv₂.synthesisCLM c := by
  rw [hv₁.synthesisCLM_sub hv₂, sub_apply]
/-- Analysis operator of `T ∘ v` is `hv.analysisCLM.comp T.adjoint`. -/
theorem IsBesselFamily.analysisCLM_comp_clm {H' : Type*} [NormedAddCommGroup H']
    [InnerProductSpace 𝕜 H'] [CompleteSpace H'] {v : ι → H} {B : ℝ}
    (hv : IsBesselFamily 𝕜 v B) (T : H →L[𝕜] H') :
    (hv.comp_clm T).analysisCLM = hv.analysisCLM.comp T.adjoint := by
  ext x i; simp [T.adjoint_inner_right]
/-- Synthesis operator of `T ∘ v` is `T.comp hv.synthesisCLM`. -/
theorem IsBesselFamily.synthesisCLM_comp_clm {H' : Type*} [NormedAddCommGroup H']
    [InnerProductSpace 𝕜 H'] [CompleteSpace H'] {v : ι → H} {B : ℝ}
    (hv : IsBesselFamily 𝕜 v B) (T : H →L[𝕜] H') :
    (hv.comp_clm T).synthesisCLM = T.comp hv.synthesisCLM := by
  rw [IsBesselFamily.synthesisCLM_def, hv.analysisCLM_comp_clm T,
    ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint,
    ← IsBesselFamily.synthesisCLM_def]
/-- Pointwise synthesis of `T ∘ v`. -/
theorem IsBesselFamily.synthesisCLM_comp_clm_apply {H' : Type*} [NormedAddCommGroup H']
    [InnerProductSpace 𝕜 H'] [CompleteSpace H'] {v : ι → H} {B : ℝ}
    (hv : IsBesselFamily 𝕜 v B) (T : H →L[𝕜] H') (c : lp (fun _ : ι ↦ 𝕜) 2) :
    (hv.comp_clm T).synthesisCLM c = T (hv.synthesisCLM c) := by
  rw [hv.synthesisCLM_comp_clm T, ContinuousLinearMap.comp_apply]

end Complete

end BesselAlgebra

/-! ### Operator characterization, automatic frame bounds, and Li–Christensen -/

section DualFrameOperators

variable {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- Taking adjoints swaps `hw.synthesisCLM.comp hv.analysisCLM = id` and
`hv.synthesisCLM.comp hw.analysisCLM = id`. -/
theorem IsBesselFamily.synthesisCLM_comp_analysisCLM_eq_id_symm {v w : ι → H} {Bv Bw : ℝ}
    (hv : IsBesselFamily 𝕜 v Bv) (hw : IsBesselFamily 𝕜 w Bw)
    (h : hw.synthesisCLM.comp hv.analysisCLM = ContinuousLinearMap.id 𝕜 H) :
    hv.synthesisCLM.comp hw.analysisCLM = ContinuousLinearMap.id 𝕜 H := by
  simpa only [ContinuousLinearMap.adjoint_comp, IsBesselFamily.adjoint_synthesisCLM,
    ← IsBesselFamily.synthesisCLM_def, ContinuousLinearMap.adjoint_id] using
    congrArg ContinuousLinearMap.adjoint h

/-- **Operator characterization of dual frames**: two Bessel families `v, w` form a dual frame
pair iff `T_w^* ∘ T_v = id_H`. -/
theorem isDualFrame_iff_synthesisCLM_comp_analysisCLM {v w : ι → H} {Bv Bw : ℝ}
    (hv : IsBesselFamily 𝕜 v Bv) (hw : IsBesselFamily 𝕜 w Bw) :
    IsDualFrame 𝕜 v w ↔ hw.synthesisCLM.comp hv.analysisCLM = ContinuousLinearMap.id 𝕜 H := by
  refine ⟨fun hdual ↦ ContinuousLinearMap.ext fun x ↦ ?_, fun hop ↦ ?_⟩
  · exact (hw.hasSum_synthesisCLM (hv.analysisCLM x)).unique
      (by simpa [IsBesselFamily.analysisCLM_apply] using hdual.2.2.1 x)
  · have hop' := hv.synthesisCLM_comp_analysisCLM_eq_id_symm hw hop
    refine ⟨⟨Bv, hv⟩, ⟨Bw, hw⟩, fun x ↦ ?_, fun x ↦ ?_⟩
    · have hx : hw.synthesisCLM (hv.analysisCLM x) = x := DFunLike.congr_fun hop x
      simpa [IsBesselFamily.analysisCLM_apply, hx] using hw.hasSum_synthesisCLM (hv.analysisCLM x)
    · have hx : hv.synthesisCLM (hw.analysisCLM x) = x := DFunLike.congr_fun hop' x
      simpa [IsBesselFamily.analysisCLM_apply, hx] using hv.hasSum_synthesisCLM (hw.analysisCLM x)

/-- Left constituent of a dual frame pair in a complete Hilbert space is automatically a Hilbert
frame (without assuming `[Nontrivial H]`). -/
theorem IsDualFrame.exists_isHilbertFrame_left {v w : ι → H} (h : IsDualFrame 𝕜 v w) :
    ∃ A B : ℝ, IsHilbertFrame 𝕜 v A B := by
  obtain ⟨Bv, hv⟩ := h.1; obtain ⟨Bw, hw⟩ := h.2.1
  let B' : ℝ := max Bw 1; have hB' : 0 < B' := lt_of_lt_of_le zero_lt_one (le_max_right Bw 1)
  have hw' := hw.mono (le_max_left Bw 1)
  have hop := (isDualFrame_iff_synthesisCLM_comp_analysisCLM hv hw').mp h
  refine ⟨B'⁻¹, max Bv B'⁻¹, isHilbertFrame_iff.mpr ⟨inv_pos.mpr hB', le_max_right _ _, fun x ↦ ?_⟩⟩
  have hv' := hv.mono (le_max_left Bv B'⁻¹)
  refine ⟨hv'.summable x, ?_, hv'.tsum_le x⟩
  by_cases hx : x = 0
  · rw [hx, norm_zero, zero_pow two_ne_zero, mul_zero]; exact tsum_nonneg fun _ ↦ sq_nonneg _
  have hrec : hw'.synthesisCLM (hv.analysisCLM x) = x := DFunLike.congr_fun hop x
  have hnorm : ‖x‖ * ‖x‖ ≤ ‖x‖ * (√B' * ‖hv.analysisCLM x‖) := by
    calc ‖x‖ * ‖x‖ = RCLike.re ⟪hw'.synthesisCLM (hv.analysisCLM x), x⟫_𝕜 := by
          rw [hrec, inner_self_eq_norm_sq, sq]
      _ = RCLike.re ⟪hv.analysisCLM x, hw'.analysisCLM x⟫_𝕜 := by rw [hw'.inner_synthesisCLM_left]
      _ ≤ ‖hv.analysisCLM x‖ * ‖hw'.analysisCLM x‖ :=
          (RCLike.re_le_norm _).trans (norm_inner_le_norm _ _)
      _ ≤ ‖hv.analysisCLM x‖ * (√B' * ‖x‖) := by
          gcongr; exact (hw'.analysisCLM.le_opNorm x).trans
            (mul_le_mul_of_nonneg_right hw'.norm_analysisCLM_le (norm_nonneg x))
      _ = ‖x‖ * (√B' * ‖hv.analysisCLM x‖) := by ring
  have hle := le_of_mul_le_mul_left hnorm (norm_pos_iff.mpr hx)
  exact (inv_mul_le_iff₀ hB').mpr ((pow_le_pow_left₀ (norm_nonneg _) hle 2).trans_eq
    (by rw [mul_pow, Real.sq_sqrt hB'.le, hv.norm_analysisCLM_apply_sq]))

/-- Right constituent of a dual frame pair in a complete Hilbert space is automatically a Hilbert
frame (without assuming `[Nontrivial H]`). -/
theorem IsDualFrame.exists_isHilbertFrame_right {v w : ι → H} (h : IsDualFrame 𝕜 v w) :
    ∃ A B : ℝ, IsHilbertFrame 𝕜 w A B := h.symm.exists_isHilbertFrame_left

/-- Every `(A, B)`-Hilbert frame and its canonical dual family `hf.dualFamily` form a dual frame
pair. -/
theorem IsHilbertFrame.isDualFrame_dualFamily {v : ι → H} {A B : ℝ}
    (hf : IsHilbertFrame 𝕜 v A B) : IsDualFrame 𝕜 v hf.dualFamily :=
  (isDualFrame_iff_synthesisCLM_comp_analysisCLM hf.isBesselFamily
    hf.isHilbertFrame_dualFamily.isBesselFamily).mpr hf.dualFamily_synthesisCLM_comp_analysisCLM

/-- **Li–Christensen characterization of all dual frames**: given a Hilbert frame `v` and any fixed
dual frame `vd`, `w` is a dual frame of `v` iff there exists a Bessel family `u` such that
`w i = vd i + u i - T_u^* (T_v (vd i))` for all `i : ι`. -/
theorem isDualFrame_iff_exists_bessel_perturbation {v vd w : ι → H} {A B : ℝ}
    (hf : IsHilbertFrame 𝕜 v A B) (hvd : IsDualFrame 𝕜 v vd) :
    IsDualFrame 𝕜 v w ↔
      ∃ (u : ι → H) (Bu : ℝ) (hu : IsBesselFamily 𝕜 u Bu),
        ∀ i : ι, w i = vd i + u i - hu.synthesisCLM (hf.isBesselFamily.analysisCLM (vd i)) := by
  obtain ⟨Bvd, hvd_bessel⟩ := hvd.2.1
  have hvd_op := (isDualFrame_iff_synthesisCLM_comp_analysisCLM hf.isBesselFamily hvd_bessel).mp hvd
  refine ⟨fun hw_dual ↦ ?_, fun ⟨u, Bu, hu, hw_eq⟩ ↦ ?_⟩
  · obtain ⟨Bw, hw⟩ := hw_dual.2.1
    have hw_op := (isDualFrame_iff_synthesisCLM_comp_analysisCLM hf.isBesselFamily hw).mp hw_dual
    refine ⟨w, Bw, hw, fun i ↦ ?_⟩
    have hid : hw.synthesisCLM (hf.isBesselFamily.analysisCLM (vd i)) = vd i :=
      DFunLike.congr_fun hw_op (vd i)
    rw [hid, add_sub_cancel_left]
  · let M : H →L[𝕜] H := hu.synthesisCLM.comp hf.isBesselFamily.analysisCLM
    have hw_eq' : w = fun i ↦ vd i + u i - M (vd i) := funext hw_eq
    rw [hw_eq']
    have hw_bessel := (hvd_bessel.add hu).sub (hvd_bessel.comp_clm M)
    refine (isDualFrame_iff_synthesisCLM_comp_analysisCLM hf.isBesselFamily hw_bessel).mpr ?_
    rw [(hvd_bessel.add hu).synthesisCLM_sub (hvd_bessel.comp_clm M),
      hvd_bessel.synthesisCLM_add hu, hvd_bessel.synthesisCLM_comp_clm M,
      ContinuousLinearMap.sub_comp, ContinuousLinearMap.add_comp, hvd_op,
      ContinuousLinearMap.comp_assoc, hvd_op, ContinuousLinearMap.comp_id]
    simp [M]

/-- Explicit `HasSum` perturbation characterization of all dual frames. -/
theorem isDualFrame_iff_exists_bessel_hasSum {v vd w : ι → H} {A B : ℝ}
    (hf : IsHilbertFrame 𝕜 v A B) (hvd : IsDualFrame 𝕜 v vd) :
    IsDualFrame 𝕜 v w ↔
      ∃ (u : ι → H) (Bu : ℝ), IsBesselFamily 𝕜 u Bu ∧
        ∀ i : ι, HasSum (fun j ↦ ⟪v j, vd i⟫_𝕜 • u j) (vd i + u i - w i) := by
  rw [isDualFrame_iff_exists_bessel_perturbation hf hvd]
  have hs : ∀ (u : ι → H) (Bu : ℝ) (hu : IsBesselFamily 𝕜 u Bu) (i : ι),
      HasSum (fun j ↦ ⟪v j, vd i⟫_𝕜 • u j)
        (hu.synthesisCLM (hf.isBesselFamily.analysisCLM (vd i))) := fun u _ hu i ↦ by
    simpa [IsBesselFamily.analysisCLM_apply] using
      hu.hasSum_synthesisCLM (hf.isBesselFamily.analysisCLM (vd i))
  refine ⟨fun ⟨u, Bu, hu, hw⟩ ↦ ⟨u, Bu, hu, fun i ↦ ?_⟩,
    fun ⟨u, Bu, hu, hsum⟩ ↦ ⟨u, Bu, hu, fun i ↦ ?_⟩⟩
  · have h1 := hs u Bu hu i
    rwa [show hu.synthesisCLM (hf.isBesselFamily.analysisCLM (vd i)) = vd i + u i - w i by
      rw [hw i]; abel] at h1
  · rw [(hs u Bu hu i).unique (hsum i)]; abel

end DualFrameOperators

/-! ### Non-vacuity and uniqueness/non-uniqueness witnesses on `EuclideanSpace ℂ (Fin 2)` -/

section DualFrameWitnesses

/-- Any dual frame of an orthonormal family equals the family itself. -/
theorem _root_.Orthonormal.eq_of_isDualFrame {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] {v w : ι → H} (hv : Orthonormal 𝕜 v) (h : IsDualFrame 𝕜 v w) :
    w = v := by
  classical
  ext i
  have hterm : (fun j ↦ ⟪v j, v i⟫_𝕜 • w j) = fun j ↦ if j = i then w i else 0 := by
    ext j; by_cases hji : j = i
    · subst hji; simp [hv.1 j]
    · simp [(orthonormal_iff_ite.mp hv) j i, hji]
  exact ((hterm ▸ h.2.2.1 (v i)).unique (hasSum_ite_eq i (w i))).symm

/-- A `HilbertBasis` has a unique dual frame, namely itself. -/
theorem _root_.HilbertBasis.isDualFrame_iff_eq {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] (b : HilbertBasis ι 𝕜 H) {w : ι → H} :
    IsDualFrame 𝕜 b w ↔ w = b := by
  refine ⟨fun h ↦ b.orthonormal.eq_of_isDualFrame h, fun hw ↦ ?_⟩; subst hw
  exact ⟨⟨1, b.orthonormal.isBesselFamily⟩, ⟨1, b.orthonormal.isBesselFamily⟩,
    fun x ↦ by simpa [b.repr_apply_apply] using b.hasSum_repr x,
    fun x ↦ by simpa [b.repr_apply_apply] using b.hasSum_repr x⟩

/-- The redundant Mercedes-Benz tight frame on `EuclideanSpace ℂ (Fin 2)` admits an alternate dual
frame distinct from its canonical dual `dualFamily`. -/
theorem exists_dualFrame_mercedesBenzFrame_ne_dualFamily :
    ∃ w : Fin 3 → EuclideanSpace ℂ (Fin 2),
      IsDualFrame ℂ mercedesBenzFrame w ∧
        w ≠ (isTightFrame_iff.mp isTightFrame_mercedesBenzFrame).dualFamily := by
  classical
  let hf := isTightFrame_iff.mp isTightFrame_mercedesBenzFrame
  let vd := hf.dualFamily
  let y : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have hy : y ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun z : EuclideanSpace ℂ (Fin 2) ↦ z 0) h; simp [y] at h0
  by_contra hall; push Not at hall
  have hdelta : ∀ i j : Fin 3, ⟪mercedesBenzFrame j, vd i⟫_ℂ = if i = j then 1 else 0 := by
    have heq_coord : ∀ (a : Fin 3 → ℂ) (i : Fin 3),
        a i = ∑ j : Fin 3, ⟪mercedesBenzFrame j, vd i⟫_ℂ * a j := fun a i ↦ by
      let u : Fin 3 → EuclideanSpace ℂ (Fin 2) := fun j ↦ a j • y
      have hu : IsBesselFamily ℂ u (∑ j : Fin 3, ‖u j‖ ^ 2) :=
        isBesselFamily_iff.mpr ⟨Finset.sum_nonneg fun _ _ ↦ sq_nonneg _, fun x ↦
          ⟨Summable.of_finite, by
            rw [tsum_fintype]
            calc ∑ j : Fin 3, ‖⟪u j, x⟫_ℂ‖ ^ 2 ≤ ∑ j : Fin 3, (‖u j‖ * ‖x‖) ^ 2 :=
                  Finset.sum_le_sum fun j _ ↦
                    pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm (u j) x) 2
              _ = (∑ j : Fin 3, ‖u j‖ ^ 2) * ‖x‖ ^ 2 := by simp_rw [mul_pow, ← Finset.sum_mul]⟩⟩
      let w : Fin 3 → EuclideanSpace ℂ (Fin 2) :=
        fun j ↦ vd j + u j - hu.synthesisCLM (hf.isBesselFamily.analysisCLM (vd j))
      have hw_eq := hall w ((isDualFrame_iff_exists_bessel_perturbation hf
        hf.isDualFrame_dualFamily).mpr ⟨u, _, hu, fun _ ↦ rfl⟩)
      have hs : HasSum (fun j ↦ ⟪mercedesBenzFrame j, vd i⟫_ℂ • u j)
          (hu.synthesisCLM (hf.isBesselFamily.analysisCLM (vd i))) := by
        simpa [IsBesselFamily.analysisCLM_apply] using
          hu.hasSum_synthesisCLM (hf.isBesselFamily.analysisCLM (vd i))
      have hsum : hu.synthesisCLM (hf.isBesselFamily.analysisCLM (vd i)) =
          (∑ j : Fin 3, ⟪mercedesBenzFrame j, vd i⟫_ℂ * a j) • y := by
        rw [hs.unique (hasSum_fintype _)]; simp_rw [u, smul_smul, ← Finset.sum_smul]
      have hi : vd i + a i • y - (∑ j : Fin 3, ⟪mercedesBenzFrame j, vd i⟫_ℂ * a j) • y = vd i := by
        simpa only [w, u, hsum] using congrFun hw_eq i
      have hdiff : (a i - ∑ j : Fin 3, ⟪mercedesBenzFrame j, vd i⟫_ℂ * a j) • y = 0 := by
        rw [sub_smul, show a i • y - (∑ j : Fin 3, ⟪mercedesBenzFrame j, vd i⟫_ℂ * a j) • y =
          (vd i + a i • y - (∑ j : Fin 3, ⟪mercedesBenzFrame j, vd i⟫_ℂ * a j) • y) - vd i by abel,
          hi, sub_self]
      exact sub_eq_zero.mp ((smul_eq_zero.mp hdiff).resolve_right hy)
    intro i j; simpa [Pi.single_apply, eq_comm] using heq_coord (Pi.single j 1) i
  let S : (Fin 3 → ℂ) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2) :=
    { toFun := fun b ↦ ∑ i : Fin 3, b i • vd i
      map_add' := fun _ _ ↦ by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by simp [Finset.smul_sum, smul_smul] }
  have hS_inj : Function.Injective S := (injective_iff_map_eq_zero S).mpr fun b hb ↦ by
    ext j; have hj := congrArg (fun z ↦ ⟪mercedesBenzFrame j, z⟫_ℂ) hb
    change ⟪mercedesBenzFrame j, ∑ i : Fin 3, b i • vd i⟫_ℂ = ⟪mercedesBenzFrame j, (0 : _)⟫_ℂ
      at hj
    simp only [inner_sum, inner_smul_right, hdelta, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, inner_zero_right] at hj
    exact hj
  have hle := LinearMap.finrank_le_finrank_of_injective hS_inj
  simp only [Module.finrank_fin_fun, finrank_euclideanSpace_fin] at hle; omega

/-- The standard orthonormal basis of `EuclideanSpace ℂ (Fin 2)` has a unique dual frame. -/
theorem isDualFrame_basisFun_finTwo_iff_eq (w : Fin 2 → EuclideanSpace ℂ (Fin 2)) :
    IsDualFrame ℂ (EuclideanSpace.basisFun (Fin 2) ℂ) w ↔
      w = EuclideanSpace.basisFun (Fin 2) ℂ := by
  simpa using (EuclideanSpace.basisFun (Fin 2) ℂ).toHilbertBasis.isDualFrame_iff_eq

end DualFrameWitnesses

end InnerProductSpace

namespace Gabor

/-! ### Dual Gabor windows and Gabor Bessel families -/

section DualGaborDefs

/-- Predicate that `gaborSystemLp g α β` forms a Bessel family in `L²(ℝ, ℂ)`. -/
def IsGaborBesselLp (g : Lp ℂ 2 (volume : Measure ℝ)) (α β : ℝ) : Prop :=
  ∃ B : ℝ, InnerProductSpace.IsBesselFamily ℂ (gaborSystemLp g α β) B
theorem isGaborBesselLp_def (g : Lp ℂ 2 (volume : Measure ℝ)) (α β : ℝ) :
    IsGaborBesselLp g α β =
      ∃ B : ℝ, InnerProductSpace.IsBesselFamily ℂ (gaborSystemLp g α β) B := by rfl
@[simp, grind =] theorem isGaborBesselLp_iff {g : Lp ℂ 2 (volume : Measure ℝ)} {α β : ℝ} :
    IsGaborBesselLp g α β ↔
      ∃ B : ℝ, InnerProductSpace.IsBesselFamily ℂ (gaborSystemLp g α β) B := by rfl
/-- Every Gabor frame in `L²(ℝ, ℂ)` is a Gabor Bessel family. -/
theorem IsGaborFrameLp.isGaborBesselLp {g : Lp ℂ 2 (volume : Measure ℝ)} {α β : ℝ}
    (hf : IsGaborFrameLp g α β) : IsGaborBesselLp g α β := by
  obtain ⟨_, B, h⟩ := isGaborFrameLp_iff.mp hf; exact ⟨B, h.isBesselFamily⟩

/-- Predicate that `g : ℝ → ℂ` lies in `L²(ℝ, ℂ)` and generates a Gabor Bessel family. -/
def IsGaborBessel (g : ℝ → ℂ) (α β : ℝ) : Prop :=
  ∃ hg : MemLp g 2 volume, IsGaborBesselLp (hg.toLp g) α β
theorem isGaborBessel_def (g : ℝ → ℂ) (α β : ℝ) :
    IsGaborBessel g α β = ∃ hg : MemLp g 2 volume, IsGaborBesselLp (hg.toLp g) α β := by rfl
@[simp, grind =] theorem isGaborBessel_iff {g : ℝ → ℂ} {α β : ℝ} :
    IsGaborBessel g α β ↔ ∃ hg : MemLp g 2 volume, IsGaborBesselLp (hg.toLp g) α β := by rfl
/-- Every Gabor Bessel window belongs to `L²(ℝ, ℂ)`. -/
theorem IsGaborBessel.memLp_two {g : ℝ → ℂ} {α β : ℝ} (hg : IsGaborBessel g α β) :
    MemLp g 2 volume := hg.1
/-- Every Gabor frame window generates a Gabor Bessel family. -/
theorem IsGaborFrame.isGaborBessel {g : ℝ → ℂ} {α β : ℝ} (hf : IsGaborFrame g α β) :
    IsGaborBessel g α β := by
  obtain ⟨hg, hf'⟩ := isGaborFrame_iff.mp hf; exact ⟨hg, hf'.isGaborBesselLp⟩
/-- Every window in `W(L∞, ℓ¹)` is Gabor Bessel for `α, β > 0`. -/
theorem MemWienerShiftSpace.isGaborBessel {g : ℝ → ℂ} (hg : MemWienerShiftSpace g)
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) : IsGaborBessel g α β :=
  ⟨hg.memLp_two, hg.isBesselFamily_gaborSystemLp hα hβ⟩

/-- Predicate that `g, h ∈ L²(ℝ, ℂ)` generate dual Gabor frames at `(α, β)`. -/
def IsDualGaborWindowLp (g h : Lp ℂ 2 (volume : Measure ℝ)) (α β : ℝ) : Prop :=
  InnerProductSpace.IsDualFrame ℂ (gaborSystemLp g α β) (gaborSystemLp h α β)
theorem isDualGaborWindowLp_def (g h : Lp ℂ 2 (volume : Measure ℝ)) (α β : ℝ) :
    IsDualGaborWindowLp g h α β =
      InnerProductSpace.IsDualFrame ℂ (gaborSystemLp g α β) (gaborSystemLp h α β) := by rfl
@[simp, grind =] theorem isDualGaborWindowLp_iff {g h : Lp ℂ 2 (volume : Measure ℝ)} {α β : ℝ} :
    IsDualGaborWindowLp g h α β ↔
      InnerProductSpace.IsDualFrame ℂ (gaborSystemLp g α β) (gaborSystemLp h α β) := by rfl
/-- Symmetry of `IsDualGaborWindowLp`. -/
theorem IsDualGaborWindowLp.symm {g h : Lp ℂ 2 (volume : Measure ℝ)} {α β : ℝ}
    (hd : IsDualGaborWindowLp g h α β) : IsDualGaborWindowLp h g α β :=
  InnerProductSpace.IsDualFrame.symm hd
/-- Symmetry equivalence for `IsDualGaborWindowLp`. -/
theorem isDualGaborWindowLp_comm {g h : Lp ℂ 2 (volume : Measure ℝ)} {α β : ℝ} :
    IsDualGaborWindowLp g h α β ↔ IsDualGaborWindowLp h g α β :=
  ⟨IsDualGaborWindowLp.symm, IsDualGaborWindowLp.symm⟩
/-- Left Gabor Bessel property from `IsDualGaborWindowLp`. -/
theorem IsDualGaborWindowLp.isGaborBesselLp_left {g h : Lp ℂ 2 (volume : Measure ℝ)} {α β : ℝ}
    (hd : IsDualGaborWindowLp g h α β) : IsGaborBesselLp g α β := hd.1
/-- Right Gabor Bessel property from `IsDualGaborWindowLp`. -/
theorem IsDualGaborWindowLp.isGaborBesselLp_right {g h : Lp ℂ 2 (volume : Measure ℝ)} {α β : ℝ}
    (hd : IsDualGaborWindowLp g h α β) : IsGaborBesselLp h α β := hd.2.1
/-- Left Gabor frame property from `IsDualGaborWindowLp`. -/
theorem IsDualGaborWindowLp.isGaborFrameLp_left {g h : Lp ℂ 2 (volume : Measure ℝ)} {α β : ℝ}
    (hd : IsDualGaborWindowLp g h α β) : IsGaborFrameLp g α β :=
  isGaborFrameLp_iff.mpr (InnerProductSpace.IsDualFrame.exists_isHilbertFrame_left hd)
/-- Right Gabor frame property from `IsDualGaborWindowLp`. -/
theorem IsDualGaborWindowLp.isGaborFrameLp_right {g h : Lp ℂ 2 (volume : Measure ℝ)} {α β : ℝ}
    (hd : IsDualGaborWindowLp g h α β) : IsGaborFrameLp h α β :=
  isGaborFrameLp_iff.mpr (InnerProductSpace.IsDualFrame.exists_isHilbertFrame_right hd)

/-- Predicate that `g, h : ℝ → ℂ` lie in `L²(ℝ, ℂ)` and generate dual Gabor frames at `(α, β)`. -/
def IsDualGaborWindow (g h : ℝ → ℂ) (α β : ℝ) : Prop :=
  ∃ (hg : MemLp g 2 volume) (hh : MemLp h 2 volume),
    IsDualGaborWindowLp (hg.toLp g) (hh.toLp h) α β
theorem isDualGaborWindow_def (g h : ℝ → ℂ) (α β : ℝ) :
    IsDualGaborWindow g h α β =
      ∃ (hg : MemLp g 2 volume) (hh : MemLp h 2 volume),
        IsDualGaborWindowLp (hg.toLp g) (hh.toLp h) α β := by rfl
@[simp, grind =] theorem isDualGaborWindow_iff {g h : ℝ → ℂ} {α β : ℝ} :
    IsDualGaborWindow g h α β ↔
      ∃ (hg : MemLp g 2 volume) (hh : MemLp h 2 volume),
        IsDualGaborWindowLp (hg.toLp g) (hh.toLp h) α β := by rfl
/-- Symmetry of `IsDualGaborWindow`. -/
theorem IsDualGaborWindow.symm {g h : ℝ → ℂ} {α β : ℝ} (hd : IsDualGaborWindow g h α β) :
    IsDualGaborWindow h g α β := ⟨hd.2.1, hd.1, hd.2.2.symm⟩
/-- Symmetry equivalence for `IsDualGaborWindow`. -/
theorem isDualGaborWindow_comm {g h : ℝ → ℂ} {α β : ℝ} :
    IsDualGaborWindow g h α β ↔ IsDualGaborWindow h g α β :=
  ⟨IsDualGaborWindow.symm, IsDualGaborWindow.symm⟩
/-- Left Gabor frame property from `IsDualGaborWindow`. -/
theorem IsDualGaborWindow.isGaborFrame_left {g h : ℝ → ℂ} {α β : ℝ}
    (hd : IsDualGaborWindow g h α β) : IsGaborFrame g α β :=
  isGaborFrame_iff.mpr ⟨hd.1, hd.2.2.isGaborFrameLp_left⟩
/-- Right Gabor frame property from `IsDualGaborWindow`. -/
theorem IsDualGaborWindow.isGaborFrame_right {g h : ℝ → ℂ} {α β : ℝ}
    (hd : IsDualGaborWindow g h α β) : IsGaborFrame h α β := hd.symm.isGaborFrame_left

/-- Almost-everywhere equal windows have identical dual Gabor window properties. -/
theorem isDualGaborWindow_congr_ae {g₁ g₂ h₁ h₂ : ℝ → ℂ} (hg : g₁ =ᵐ[volume] g₂)
    (hh : h₁ =ᵐ[volume] h₂) (α β : ℝ) :
    IsDualGaborWindow g₁ h₁ α β ↔ IsDualGaborWindow g₂ h₂ α β :=
  ⟨fun ⟨hg₁, hh₁, hd⟩ ↦ ⟨hg₁.ae_eq hg, hh₁.ae_eq hh, by
    rwa [← MemLp.toLp_congr hg₁ (hg₁.ae_eq hg) hg,
      ← MemLp.toLp_congr hh₁ (hh₁.ae_eq hh) hh]⟩,
   fun ⟨hg₂, hh₂, hd⟩ ↦ ⟨hg₂.ae_eq hg.symm, hh₂.ae_eq hh.symm, by
    rwa [MemLp.toLp_congr (hg₂.ae_eq hg.symm) hg₂ hg,
      MemLp.toLp_congr (hh₂.ae_eq hh.symm) hh₂ hh]⟩⟩

private lemma timeFreqShiftLp_translateLp (a b c : ℝ) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    timeFreqShiftLp a b (translateLp c f) =
      Complex.exp (2 * Real.pi * Complex.I * c * b) • translateLp c (timeFreqShiftLp a b f) := by
  have h1 : timeFreqShiftLp a b (translateLp c f) =
      modulateLp b (translateLp c (translateLp a f)) := by
    rw [timeFreqShiftLp_apply, ← translateLp_add, add_comm a c, translateLp_add]
  have h2 := congrArg (Complex.exp (2 * Real.pi * Complex.I * (c : ℂ) * (b : ℂ)) • ·)
    (translateLp_modulateLp_comm c b (translateLp a f))
  rw [smul_smul, ← Complex.exp_add, show 2 * (Real.pi : ℂ) * Complex.I * (c : ℂ) * (b : ℂ) +
    -2 * (Real.pi : ℂ) * Complex.I * (c : ℂ) * (b : ℂ) = 0 by ring, Complex.exp_zero,
    one_smul, timeFreqShiftLp_apply] at h2
  rw [h1, ← h2, timeFreqShiftLp_apply]

/-- Simultaneous translation invariance of `IsDualGaborWindowLp`. -/
theorem isDualGaborWindowLp_translateLp_iff (c : ℝ) (g h : Lp ℂ 2 (volume : Measure ℝ))
    (α β : ℝ) :
    IsDualGaborWindowLp (translateLp c g) (translateLp c h) α β ↔
      IsDualGaborWindowLp g h α β := by
  let u : ℤ × ℤ → ℂ := fun km ↦ Complex.exp (2 * Real.pi * Complex.I * c * (β * km.2))
  have hu : ∀ km : ℤ × ℤ, ‖u km‖ = 1 := fun km ↦ by
    dsimp only [u]; rw [show 2 * (Real.pi : ℂ) * Complex.I * (c : ℂ) * (β * (km.2 : ℂ)) =
      ((2 * Real.pi * c * (β * km.2) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  have hsys : ∀ f : Lp ℂ 2 (volume : Measure ℝ), gaborSystemLp (translateLp c f) α β =
      fun km ↦ u km • translateLp c (gaborSystemLp f α β km) := fun f ↦ funext fun ⟨k, m⟩ ↦ by
    simp only [gaborSystemLp_apply, u, timeFreqShiftLp_translateLp, Complex.ofReal_mul,
      Complex.ofReal_intCast]
  rw [isDualGaborWindowLp_iff, hsys g, hsys h, InnerProductSpace.isDualFrame_unit_smul_iff hu,
    InnerProductSpace.isDualFrame_map_linearIsometryEquiv_iff (translateLp c),
    ← isDualGaborWindowLp_iff]

/-- Simultaneous translation invariance of `IsDualGaborWindow`. -/
theorem isDualGaborWindow_translateFun_iff (c : ℝ) (g h : ℝ → ℂ) (α β : ℝ) :
    IsDualGaborWindow (translateFun c g) (translateFun c h) α β ↔
      IsDualGaborWindow g h α β := by
  have hmem : ∀ f : ℝ → ℂ, MemLp (translateFun c f) 2 volume ↔ MemLp f 2 volume := fun f ↦
    ⟨fun hcf ↦ (hcf.comp_measurePreserving (measurePreserving_sub_right volume (-c))).ae_eq
        (.of_forall fun x ↦ by simp [translateFun_apply]),
     fun hf ↦ (hf.comp_measurePreserving (measurePreserving_sub_right volume c)).ae_eq
        (.of_forall fun x ↦ by simp [translateFun_apply])⟩
  have htoLp : ∀ (f : ℝ → ℂ) (hf : MemLp f 2 volume) (hcf : MemLp (translateFun c f) 2 volume),
      hcf.toLp (translateFun c f) = translateLp c (hf.toLp f) := fun f hf hcf ↦
    Lp.ext (hcf.coeFn_toLp.trans (coeFn_translateLp_toLp c hf).symm)
  refine ⟨fun ⟨hcg, hch, hd⟩ ↦ ?_, fun ⟨hg, hh, hd⟩ ↦ ?_⟩
  · have hg := (hmem g).mp hcg; have hh := (hmem h).mp hch
    rw [htoLp g hg hcg, htoLp h hh hch, isDualGaborWindowLp_translateLp_iff] at hd
    exact ⟨hg, hh, hd⟩
  · have hcg := (hmem g).mpr hg; have hch := (hmem h).mpr hh
    refine ⟨hcg, hch, ?_⟩; rwa [htoLp g hg hcg, htoLp h hh hch, isDualGaborWindowLp_translateLp_iff]

end DualGaborDefs

/-! ### Mixed Gabor frame operator and Weyl commutation -/

section MixedGaborOperator

/-- Mixed Gabor frame operator `S_{g, h} := T_h^* ∘ T_g : L²(ℝ, ℂ) →L[ℂ] L²(ℝ, ℂ)`. -/
def mixedGaborFrameCLM {g h : Lp ℂ 2 (volume : Measure ℝ)} {α β Bg Bh : ℝ}
    (hg : InnerProductSpace.IsBesselFamily ℂ (gaborSystemLp g α β) Bg)
    (hh : InnerProductSpace.IsBesselFamily ℂ (gaborSystemLp h α β) Bh) :
    Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  hh.synthesisCLM.comp hg.analysisCLM
theorem mixedGaborFrameCLM_def {g h : Lp ℂ 2 (volume : Measure ℝ)} {α β Bg Bh : ℝ}
    (hg : InnerProductSpace.IsBesselFamily ℂ (gaborSystemLp g α β) Bg)
    (hh : InnerProductSpace.IsBesselFamily ℂ (gaborSystemLp h α β) Bh) :
    mixedGaborFrameCLM hg hh = hh.synthesisCLM.comp hg.analysisCLM := by rfl
theorem mixedGaborFrameCLM_apply {g h : Lp ℂ 2 (volume : Measure ℝ)} {α β Bg Bh : ℝ}
    (hg : InnerProductSpace.IsBesselFamily ℂ (gaborSystemLp g α β) Bg)
    (hh : InnerProductSpace.IsBesselFamily ℂ (gaborSystemLp h α β) Bh)
    (f : Lp ℂ 2 (volume : Measure ℝ)) :
    mixedGaborFrameCLM hg hh f = hh.synthesisCLM (hg.analysisCLM f) := by rfl

/-- Operator characterization of `IsDualGaborWindowLp` via `mixedGaborFrameCLM`. -/
theorem isDualGaborWindowLp_iff_mixedGaborFrameCLM {g h : Lp ℂ 2 (volume : Measure ℝ)}
    {α β Bg Bh : ℝ} (hg : InnerProductSpace.IsBesselFamily ℂ (gaborSystemLp g α β) Bg)
    (hh : InnerProductSpace.IsBesselFamily ℂ (gaborSystemLp h α β) Bh) :
    IsDualGaborWindowLp g h α β ↔ mixedGaborFrameCLM hg hh = ContinuousLinearMap.id ℂ _ :=
  InnerProductSpace.isDualFrame_iff_synthesisCLM_comp_analysisCLM hg hh

private lemma timeFreqShiftLp_comp_timeFreqShiftLp (a₁ b₁ a₂ b₂ : ℝ)
    (f : Lp ℂ 2 (volume : Measure ℝ)) :
    timeFreqShiftLp a₁ b₁ (timeFreqShiftLp a₂ b₂ f) =
      Complex.exp (-2 * Real.pi * Complex.I * a₁ * b₂) •
        timeFreqShiftLp (a₁ + a₂) (b₁ + b₂) f := by
  rw [timeFreqShiftLp_apply, timeFreqShiftLp_apply, translateLp_modulateLp_comm a₁ b₂,
    map_smul, timeFreqShiftLp_apply, ← modulateLp_add, ← translateLp_add, timeFreqShiftLp_apply]

private lemma timeFreqShiftLp_symm_apply (a b : ℝ) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    (timeFreqShiftLp a b).symm f =
      Complex.exp (-2 * Real.pi * Complex.I * a * b) • timeFreqShiftLp (-a) (-b) f := by
  apply (timeFreqShiftLp a b).injective
  rw [LinearIsometryEquiv.apply_symm_apply, map_smul, timeFreqShiftLp_comp_timeFreqShiftLp,
    smul_smul, ← Complex.exp_add, add_neg_cancel, add_neg_cancel, timeFreqShiftLp_zero_zero,
    show -2 * (Real.pi : ℂ) * Complex.I * (a : ℂ) * (b : ℂ) +
      -2 * (Real.pi : ℂ) * Complex.I * (a : ℂ) * ((-b : ℝ) : ℂ) = 0 by push_cast; ring,
    Complex.exp_zero, one_smul]

/-- **Weyl commutation of the mixed Gabor frame operator**: `S_{g, h}` commutes with every lattice
time-frequency shift `M_{β m} T_{α n}` for all `α, β ∈ ℝ` and `n, m ∈ ℤ`. -/
theorem mixedGaborFrameCLM_timeFreqShiftLp {g h : Lp ℂ 2 (volume : Measure ℝ)}
    {α β Bg Bh : ℝ} (hg : InnerProductSpace.IsBesselFamily ℂ (gaborSystemLp g α β) Bg)
    (hh : InnerProductSpace.IsBesselFamily ℂ (gaborSystemLp h α β) Bh)
    (n m : ℤ) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    mixedGaborFrameCLM hg hh (timeFreqShiftLp (α * n) (β * m) f) =
      timeFreqShiftLp (α * n) (β * m) (mixedGaborFrameCLM hg hh f) := by
  let π := timeFreqShiftLp (α * n) (β * m)
  let σ : ℤ × ℤ ≃ ℤ × ℤ := Equiv.prodCongr (Equiv.addRight n) (Equiv.addRight m)
  have hs1 : HasSum (fun km : ℤ × ℤ ↦
        ⟪gaborSystemLp g α β (σ km), π f⟫_ℂ • gaborSystemLp h α β (σ km))
      (mixedGaborFrameCLM hg hh (π f)) := by
    change HasSum ((fun pq ↦ ⟪gaborSystemLp g α β pq, π f⟫_ℂ • gaborSystemLp h α β pq) ∘ σ) _
    rw [σ.hasSum_iff (f := fun pq ↦ ⟪gaborSystemLp g α β pq, π f⟫_ℂ • gaborSystemLp h α β pq)]
    simpa [mixedGaborFrameCLM_apply, InnerProductSpace.IsBesselFamily.analysisCLM_apply] using
      hh.hasSum_synthesisCLM (hg.analysisCLM (π f))
  have hs2 : HasSum (fun km : ℤ × ℤ ↦
        π (⟪gaborSystemLp g α β km, f⟫_ℂ • gaborSystemLp h α β km))
      (π (mixedGaborFrameCLM hg hh f)) :=
    (by
      simpa [mixedGaborFrameCLM_apply, InnerProductSpace.IsBesselFamily.analysisCLM_apply] using
        hh.hasSum_synthesisCLM (hg.analysisCLM f) :
        HasSum _ (mixedGaborFrameCLM hg hh f)).map π.toLinearEquiv.toAddMonoidHom π.continuous
  have hterm : ∀ km : ℤ × ℤ, ⟪gaborSystemLp g α β (σ km), π f⟫_ℂ • gaborSystemLp h α β (σ km) =
      π (⟪gaborSystemLp g α β km, f⟫_ℂ • gaborSystemLp h α β km) := fun ⟨k, l⟩ ↦ by
    have hσ : σ (k, l) = (k + n, l + m) := rfl
    have hleft : π.symm (gaborSystemLp g α β (σ (k, l))) =
        Complex.exp (2 * Real.pi * Complex.I * (α * n) * (β * l)) •
          gaborSystemLp g α β (k, l) := by
      rw [hσ]; simp only [gaborSystemLp_apply, π, timeFreqShiftLp_symm_apply,
        timeFreqShiftLp_comp_timeFreqShiftLp, smul_smul, ← Complex.exp_add]
      congr 2
      · push_cast; ring
      · rw [show -(α * (n : ℝ)) + α * ((k + n : ℤ) : ℝ) = α * (k : ℝ) by push_cast; ring,
          show -(β * (m : ℝ)) + β * ((l + m : ℤ) : ℝ) = β * (l : ℝ) by push_cast; ring]
    have hright : π (gaborSystemLp h α β (k, l)) =
        Complex.exp (-2 * Real.pi * Complex.I * (α * n) * (β * l)) •
          gaborSystemLp h α β (σ (k, l)) := by
      rw [hσ]; simp only [π, gaborSystemLp_apply, timeFreqShiftLp_comp_timeFreqShiftLp,
        Complex.ofReal_mul, Complex.ofReal_intCast]
      rw [show α * (n : ℝ) + α * (k : ℝ) = α * ((k + n : ℤ) : ℝ) by push_cast; ring,
        show β * (m : ℝ) + β * (l : ℝ) = β * ((l + m : ℤ) : ℝ) by push_cast; ring]
    have hinner : ⟪gaborSystemLp g α β (σ (k, l)), π f⟫_ℂ =
        Complex.exp (-2 * Real.pi * Complex.I * (α * n) * (β * l)) *
          ⟪gaborSystemLp g α β (k, l), f⟫_ℂ := by
      rw [← π.symm.inner_map_map, π.symm_apply_apply, hleft, inner_smul_left]
      congr 1; rw [← Complex.exp_conj]
      simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat, map_intCast]
      congr 1; ring
    rw [map_smul, hright, hinner, smul_smul, mul_comm]
  simp_rw [hterm] at hs1; exact hs1.unique hs2

/-- Weyl commutation of the Gabor frame operator `hg.frameCLM` with `M_{β m} T_{α n}`. -/
theorem frameCLM_timeFreqShiftLp {g : Lp ℂ 2 (volume : Measure ℝ)} {α β B : ℝ}
    (hg : InnerProductSpace.IsBesselFamily ℂ (gaborSystemLp g α β) B) (n m : ℤ)
    (f : Lp ℂ 2 (volume : Measure ℝ)) :
    hg.frameCLM (timeFreqShiftLp (α * n) (β * m) f) =
      timeFreqShiftLp (α * n) (β * m) (hg.frameCLM f) := by
  rw [hg.frameCLM_def, ← mixedGaborFrameCLM_def hg hg]
  exact mixedGaborFrameCLM_timeFreqShiftLp hg hg n m f

/-- Weyl commutation of `hf.frameEquiv.symm` with `M_{β m} T_{α n}`. -/
theorem frameEquiv_symm_timeFreqShiftLp {g : Lp ℂ 2 (volume : Measure ℝ)} {α β A B : ℝ}
    (hf : InnerProductSpace.IsHilbertFrame ℂ (gaborSystemLp g α β) A B) (n m : ℤ)
    (f : Lp ℂ 2 (volume : Measure ℝ)) :
    hf.frameEquiv.symm (timeFreqShiftLp (α * n) (β * m) f) =
      timeFreqShiftLp (α * n) (β * m) (hf.frameEquiv.symm f) := by
  apply hf.frameEquiv.injective
  rw [hf.frameEquiv.apply_symm_apply, hf.frameEquiv_apply,
    frameCLM_timeFreqShiftLp hf.isBesselFamily n m, ← hf.frameEquiv_apply,
    hf.frameEquiv.apply_symm_apply]

/-- Canonical dual family of a Gabor frame equals `gaborSystemLp (hf.frameEquiv.symm g) α β`. -/
theorem dualFamily_gaborSystemLp_eq {g : Lp ℂ 2 (volume : Measure ℝ)} {α β A B : ℝ}
    (hf : InnerProductSpace.IsHilbertFrame ℂ (gaborSystemLp g α β) A B) :
    hf.dualFamily = gaborSystemLp (hf.frameEquiv.symm g) α β := by
  ext ⟨k, m⟩
  rw [hf.dualFamily_apply, gaborSystemLp_apply, gaborSystemLp_apply,
    frameEquiv_symm_timeFreqShiftLp hf k m g]

/-- The canonical dual window `hf.frameEquiv.symm g` forms a dual Gabor window pair with `g`. -/
theorem isDualGaborWindowLp_frameEquiv_symm {g : Lp ℂ 2 (volume : Measure ℝ)} {α β A B : ℝ}
    (hf : InnerProductSpace.IsHilbertFrame ℂ (gaborSystemLp g α β) A B) :
    IsDualGaborWindowLp g (hf.frameEquiv.symm g) α β := by
  rw [isDualGaborWindowLp_iff, ← dualFamily_gaborSystemLp_eq hf]; exact hf.isDualFrame_dualFamily

end MixedGaborOperator

/-! ### Stoeva and Arefijamaal–Zekaee dual Gabor window characterizations -/

section StoevaAndArefijamaal

/-- **Stoeva's characterization of all dual Gabor windows**: given a Gabor frame window `g` and
a dual window `gd`, `h` is dual to `g` iff `h = gd + u - S_{g, u} gd` for a Gabor Bessel `u`. -/
theorem isDualGaborWindowLp_iff_exists_bessel {g gd h : Lp ℂ 2 (volume : Measure ℝ)}
    {α β A B : ℝ} (hf : InnerProductSpace.IsHilbertFrame ℂ (gaborSystemLp g α β) A B)
    (hgd : IsDualGaborWindowLp g gd α β) :
    IsDualGaborWindowLp g h α β ↔
      ∃ (u : Lp ℂ 2 (volume : Measure ℝ)) (Bu : ℝ)
        (hu : InnerProductSpace.IsBesselFamily ℂ (gaborSystemLp u α β) Bu),
        h = gd + u - mixedGaborFrameCLM hf.isBesselFamily hu gd := by
  refine ⟨fun hh ↦ ?_, fun ⟨u, Bu, hu, heq⟩ ↦ ?_⟩
  · obtain ⟨Bh, hbh⟩ := hh.isGaborBesselLp_right
    have hop := (isDualGaborWindowLp_iff_mixedGaborFrameCLM hf.isBesselFamily hbh).mp hh
    refine ⟨h, Bh, hbh, ?_⟩
    rw [show mixedGaborFrameCLM hf.isBesselFamily hbh gd = gd from DFunLike.congr_fun hop gd,
      add_sub_cancel_left]
  · rw [isDualGaborWindowLp_iff,
      InnerProductSpace.isDualFrame_iff_exists_bessel_perturbation hf hgd]
    refine ⟨gaborSystemLp u α β, Bu, hu, fun km ↦ ?_⟩
    rcases km with ⟨k, m⟩
    rw [gaborSystemLp_apply, gaborSystemLp_apply, gaborSystemLp_apply]; dsimp only
    rw [heq, map_sub, map_add, ← mixedGaborFrameCLM_timeFreqShiftLp hf.isBesselFamily hu k m gd]
    rfl

/-- Explicit `HasSum` version of Stoeva's dual Gabor window characterization. -/
theorem isDualGaborWindowLp_iff_exists_bessel_hasSum {g gd h : Lp ℂ 2 (volume : Measure ℝ)}
    {α β A B : ℝ} (hf : InnerProductSpace.IsHilbertFrame ℂ (gaborSystemLp g α β) A B)
    (hgd : IsDualGaborWindowLp g gd α β) :
    IsDualGaborWindowLp g h α β ↔
      ∃ (u : Lp ℂ 2 (volume : Measure ℝ)) (Bu : ℝ),
        InnerProductSpace.IsBesselFamily ℂ (gaborSystemLp u α β) Bu ∧
        HasSum (fun kj : ℤ × ℤ ↦
          ⟪gaborSystemLp g α β kj, gd⟫_ℂ • gaborSystemLp u α β kj) (gd + u - h) := by
  rw [isDualGaborWindowLp_iff_exists_bessel hf hgd]
  have hs : ∀ (u : Lp ℂ 2 (volume : Measure ℝ)) (Bu : ℝ)
      (hu : InnerProductSpace.IsBesselFamily ℂ (gaborSystemLp u α β) Bu),
      HasSum (fun kj : ℤ × ℤ ↦ ⟪gaborSystemLp g α β kj, gd⟫_ℂ • gaborSystemLp u α β kj)
        (mixedGaborFrameCLM hf.isBesselFamily hu gd) := fun u Bu hu ↦ by
    simpa [mixedGaborFrameCLM_apply, InnerProductSpace.IsBesselFamily.analysisCLM_apply] using
      hu.hasSum_synthesisCLM (hf.isBesselFamily.analysisCLM gd)
  refine ⟨fun ⟨u, Bu, hu, heq⟩ ↦ ⟨u, Bu, hu, ?_⟩, fun ⟨u, Bu, hu, hsum⟩ ↦ ⟨u, Bu, hu, ?_⟩⟩
  · have h1 := hs u Bu hu
    rwa [show mixedGaborFrameCLM hf.isBesselFamily hu gd = gd + u - h by rw [heq]; abel] at h1
  · rw [(hs u Bu hu).unique hsum]; abel

/-- **Arefijamaal–Zekaee alternate dual construction**: if `h` is a dual Gabor window of a Gabor
frame window `g`, then `S⁻¹ g - g + S h` is again a dual Gabor window of `g`. -/
theorem isDualGaborWindowLp_arefijamaal {g h : Lp ℂ 2 (volume : Measure ℝ)} {α β A B : ℝ}
    (hf : InnerProductSpace.IsHilbertFrame ℂ (gaborSystemLp g α β) A B)
    (hh : IsDualGaborWindowLp g h α β) :
    IsDualGaborWindowLp g (hf.frameEquiv.symm g - g + hf.isBesselFamily.frameCLM h) α β := by
  obtain ⟨Bh, hbh⟩ := hh.isGaborBesselLp_right
  let S := hf.isBesselFamily.frameCLM
  have hS_sys : gaborSystemLp (S h) α β = fun km ↦ S (gaborSystemLp h α β km) :=
    funext fun ⟨k, m⟩ ↦ by
      rw [gaborSystemLp_apply, gaborSystemLp_apply,
        frameCLM_timeFreqShiftLp hf.isBesselFamily k m h]
  have hsub : gaborSystemLp (S h - g) α β =
      fun km ↦ S (gaborSystemLp h α β km) - gaborSystemLp g α β km := funext fun km ↦ by
    rw [gaborSystemLp_apply, map_sub, ← gaborSystemLp_apply (S h), ← gaborSystemLp_apply g, hS_sys]
  have hu : InnerProductSpace.IsBesselFamily ℂ (gaborSystemLp (S h - g) α β)
      (2 * (Bh * ‖S‖ ^ 2) + 2 * B) := by
    rw [hsub]; exact (hbh.comp_clm S).sub hf.isBesselFamily
  rw [isDualGaborWindowLp_iff_exists_bessel hf (isDualGaborWindowLp_frameEquiv_symm hf)]
  refine ⟨S h - g, 2 * (Bh * ‖S‖ ^ 2) + 2 * B, hu, ?_⟩
  have hmix : mixedGaborFrameCLM hf.isBesselFamily hu (hf.frameEquiv.symm g) = 0 := by
    rw [mixedGaborFrameCLM_apply,
      hu.synthesisCLM_congr hsub ((hbh.comp_clm S).sub hf.isBesselFamily),
      (hbh.comp_clm S).synthesisCLM_sub hf.isBesselFamily, hbh.synthesisCLM_comp_clm S,
      sub_apply, ContinuousLinearMap.comp_apply]
    have hid : hbh.synthesisCLM (hf.isBesselFamily.analysisCLM (hf.frameEquiv.symm g)) =
        hf.frameEquiv.symm g := DFunLike.congr_fun
      ((isDualGaborWindowLp_iff_mixedGaborFrameCLM hf.isBesselFamily hbh).mp hh) _
    rw [hid, ← InnerProductSpace.IsBesselFamily.frameCLM_apply, hf.frameCLM_frameEquiv_symm,
      sub_self]
  rw [hmix, sub_zero]; abel

/-- Non-vacuity witness: `1_{[0, 1)}` is self-dual at `(1, 1)`. -/
theorem isDualGaborWindow_indicator_Ico_one_one :
    IsDualGaborWindow (Set.indicator (Set.Ico (0 : ℝ) 1) (fun _ ↦ (1 : ℂ)))
      (Set.indicator (Set.Ico (0 : ℝ) 1) (fun _ ↦ (1 : ℂ))) 1 1 := by
  classical
  let g : ℝ → ℂ := Set.indicator (Set.Ico (0 : ℝ) 1) (fun _ ↦ (1 : ℂ))
  obtain ⟨hg, hfLp⟩ := isGaborFrame_iff.mp isGaborFrame_indicator_Ico_one_one
  obtain ⟨A, B, hf⟩ := isGaborFrameLp_iff.mp hfLp; refine ⟨hg, hg, ?_⟩
  have hcoeff : hf.isBesselFamily.analysisCLM (hg.toLp g) = lp.single 2 ((0, 0) : ℤ × ℤ) 1 := by
    ext ⟨k, m⟩
    rw [InnerProductSpace.IsBesselFamily.analysisCLM_apply, gaborSystemLp_apply, one_mul, one_mul,
      L2.inner_def, lp.single_apply]; dsimp only
    by_cases hk : k = 0
    · subst hk
      have heq : ∫ x : ℝ, ⟪(⇑(timeFreqShiftLp (0 : ℝ) (m : ℝ) (hg.toLp g)) : ℝ → ℂ) x,
          (⇑(hg.toLp g) : ℝ → ℂ) x⟫_ℂ ∂volume = ∫ x in Set.Ico (0 : ℝ) 1,
            Complex.exp (2 * Real.pi * Complex.I * ((-m : ℤ) : ℂ) * (x : ℂ)) ∂volume := by
        rw [← integral_indicator measurableSet_Ico]; refine integral_congr_ae ?_
        filter_upwards [coeFn_timeFreqShiftLp_toLp (0 : ℝ) (m : ℝ) hg, hg.coeFn_toLp] with x h1 h2
        simp only [RCLike.inner_apply, h1, h2, timeFreqShiftFun_apply, g, sub_zero,
          Set.indicator_apply, Set.mem_Ico]
        split_ifs with hx
        · rw [mul_one, one_mul, ← Complex.exp_conj]
          simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat, Int.cast_neg]
          congr 1; push_cast; ring
        · simp
      rw [Int.cast_zero, heq, Measure.restrict_congr_set Ico_ae_eq_Ioc,
        ← intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
      by_cases hm : m = 0
      · subst hm; simp
      · simp only [Pi.single_apply, Prod.mk.injEq, true_and, hm, ↓reduceIte]
        have hc : (2 * (Real.pi : ℂ) * Complex.I * ((-m : ℤ) : ℂ)) ≠ 0 := by
          simp [Real.pi_ne_zero, hm]
        rw [integral_exp_mul_complex hc, Complex.ofReal_one, Complex.ofReal_zero, mul_one, mul_zero,
          Complex.exp_zero, show 2 * (Real.pi : ℂ) * Complex.I * ((-m : ℤ) : ℂ) =
            ((-m : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by ring,
          Complex.exp_int_mul_two_pi_mul_I, sub_self, zero_div]
    · refine (integral_eq_zero_of_ae ?_).trans (by simp [hk])
      filter_upwards [coeFn_timeFreqShiftLp_toLp (k : ℝ) (m : ℝ) hg, hg.coeFn_toLp] with x h1 h2
      simp only [Pi.zero_apply, RCLike.inner_apply, h1, h2, timeFreqShiftFun_apply, g,
        Set.indicator_apply, Set.mem_Ico]
      split_ifs with h1 h2 <;> [exfalso; simp; simp; simp]
      have : (-1 : ℤ) < k := by exact_mod_cast (show (-1 : ℝ) < (k : ℝ) by linarith)
      have : k < 1 := by exact_mod_cast (show (k : ℝ) < 1 by linarith)
      omega
  have hcan : hf.frameEquiv.symm (hg.toLp g) = hg.toLp g := by
    apply hf.frameEquiv.injective
    rw [hf.frameEquiv.apply_symm_apply, hf.frameEquiv_apply,
      InnerProductSpace.IsBesselFamily.frameCLM_apply, hcoeff,
      hf.isBesselFamily.synthesisCLM_single, one_smul, gaborSystemLp_apply, Int.cast_zero,
      mul_zero, timeFreqShiftLp_zero_zero]
  have hdual := isDualGaborWindowLp_frameEquiv_symm hf
  rwa [show hf.frameEquiv.symm (hg.toLp g) = hg.toLp g from hcan] at hdual

end StoevaAndArefijamaal

/-! ### Stoeva's real-valued compactly supported dual window characterization -/

section RealCompactDualWindow

/-- Casting a real-valued `L²(ℝ, ℝ)` function into `ℂ` preserves `MemLp · 2 volume`. -/
theorem _root_.MeasureTheory.MemLp.ofReal_complex {f : ℝ → ℝ} (hf : MemLp f 2 volume) :
    MemLp (fun x ↦ (f x : ℂ)) 2 volume :=
  hf.norm.mono' (Complex.continuous_ofReal.comp_aestronglyMeasurable hf.aestronglyMeasurable)
    (.of_forall fun _ ↦ by simp)

/-- Trigonometric modulation projection:
`(∫ y, gd y * trig (2π j b y) * g (y - k a)) * trig (2π j b x)`. -/
def trigModProj (gd g : ℝ → ℝ) (a b : ℝ) (j k : ℤ) (trig : ℝ → ℝ) (x : ℝ) : ℝ :=
  (∫ y : ℝ, gd y * trig (2 * Real.pi * (j : ℝ) * b * y) * g (y - (k : ℝ) * a)) *
    trig (2 * Real.pi * (j : ℝ) * b * x)
theorem trigModProj_def (gd g : ℝ → ℝ) (a b : ℝ) (j k : ℤ) (trig : ℝ → ℝ) (x : ℝ) :
    trigModProj gd g a b j k trig x =
      (∫ y : ℝ, gd y * trig (2 * Real.pi * (j : ℝ) * b * y) * g (y - (k : ℝ) * a)) *
        trig (2 * Real.pi * (j : ℝ) * b * x) := by rfl
@[simp, grind =] theorem trigModProj_apply (gd g : ℝ → ℝ) (a b : ℝ) (j k : ℤ)
    (trig : ℝ → ℝ) (x : ℝ) :
    trigModProj gd g a b j k trig x =
      (∫ y : ℝ, gd y * trig (2 * Real.pi * (j : ℝ) * b * y) * g (y - (k : ℝ) * a)) *
        trig (2 * Real.pi * (j : ℝ) * b * x) := by rfl

/-- Real trigonometric dual-window perturbation summand embedded into `ℂ`. -/
def trigModTermFun (gd g w : ℝ → ℝ) (a b : ℝ) (j k : ℤ) (x : ℝ) : ℂ :=
  (((trigModProj gd g a b j k Real.cos x + trigModProj gd g a b j k Real.sin x) *
    w (x - (k : ℝ) * a) : ℝ) : ℂ)
theorem trigModTermFun_def (gd g w : ℝ → ℝ) (a b : ℝ) (j k : ℤ) (x : ℝ) :
    trigModTermFun gd g w a b j k x =
      (((trigModProj gd g a b j k Real.cos x + trigModProj gd g a b j k Real.sin x) *
        w (x - (k : ℝ) * a) : ℝ) : ℂ) := by rfl
@[simp, grind =] theorem trigModTermFun_apply (gd g w : ℝ → ℝ) (a b : ℝ) (j k : ℤ) (x : ℝ) :
    trigModTermFun gd g w a b j k x =
      (((trigModProj gd g a b j k Real.cos x + trigModProj gd g a b j k Real.sin x) *
        w (x - (k : ℝ) * a) : ℝ) : ℂ) := by rfl

/-- Square-integrability of `trigModTermFun gd g w a b j k`. -/
theorem memLp_trigModTermFun (gd g : ℝ → ℝ) {w : ℝ → ℝ} (hw : MemLp w 2 volume)
    (a b : ℝ) (j k : ℤ) : MemLp (trigModTermFun gd g w a b j k) 2 volume := by
  let c₁ := ∫ y : ℝ, gd y * Real.cos (2 * Real.pi * (j : ℝ) * b * y) * g (y - (k : ℝ) * a)
  let c₂ := ∫ y : ℝ, gd y * Real.sin (2 * Real.pi * (j : ℝ) * b * y) * g (y - (k : ℝ) * a)
  have hw_sh := hw.comp_measurePreserving (measurePreserving_sub_right volume ((k : ℝ) * a))
  have hm : AEStronglyMeasurable (trigModTermFun gd g w a b j k) volume :=
    Complex.continuous_ofReal.comp_aestronglyMeasurable
      (((by fun_prop : Continuous fun x ↦
        c₁ * Real.cos (2 * Real.pi * (j : ℝ) * b * x) +
          c₂ * Real.sin (2 * Real.pi * (j : ℝ) * b * x)).aestronglyMeasurable).mul
        hw_sh.aestronglyMeasurable)
  refine (hw_sh.const_mul (|c₁| + |c₂|)).norm.mono' hm (.of_forall fun x ↦ ?_)
  simp only [trigModTermFun_apply, trigModProj_apply, Complex.norm_real, Real.norm_eq_abs, abs_mul]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  calc |c₁ * Real.cos (2 * Real.pi * (j : ℝ) * b * x) +
          c₂ * Real.sin (2 * Real.pi * (j : ℝ) * b * x)|
      ≤ |c₁| * |Real.cos (2 * Real.pi * (j : ℝ) * b * x)| +
          |c₂| * |Real.sin (2 * Real.pi * (j : ℝ) * b * x)| := by
            rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
    _ ≤ |c₁| * 1 + |c₂| * 1 := by
        gcongr; exacts [Real.abs_cos_le_one _, Real.abs_sin_le_one _]
    _ = ‖|c₁| + |c₂|‖ := by rw [mul_one, mul_one, Real.norm_of_nonneg (by positivity)]

/-- `L²(ℝ, ℂ)` class of `trigModTermFun gd g w a b j k`. -/
def trigModTermLp (gd g : ℝ → ℝ) {w : ℝ → ℝ} (hw : MemLp w 2 volume) (a b : ℝ) (j k : ℤ) :
    Lp ℂ 2 (volume : Measure ℝ) :=
  (memLp_trigModTermFun gd g hw a b j k).toLp (trigModTermFun gd g w a b j k)

/-- Almost-everywhere evaluation formula for `Gabor.trigModTermLp`. -/
theorem coeFn_trigModTermLp (gd g : ℝ → ℝ) {w : ℝ → ℝ} (hw : MemLp w 2 volume)
    (a b : ℝ) (j k : ℤ) :
    (⇑(trigModTermLp gd g hw a b j k) : ℝ → ℂ) =ᵐ[volume]
      fun x ↦ (((trigModProj gd g a b j k Real.cos x +
        trigModProj gd g a b j k Real.sin x) * w (x - (k : ℝ) * a) : ℝ) : ℂ) :=
  (memLp_trigModTermFun gd g hw a b j k).coeFn_toLp

private lemma exists_nonneg_eq_zero_of_hasCompactSupport {α : Type*} [Zero α]
    {f : ℝ → α} (hf : HasCompactSupport f) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ x : ℝ, R < |x| → f x = 0 := by
  obtain ⟨R, hRpos, hsub⟩ := hf.isCompact.isBounded.subset_closedBall_lt 0 0
  refine ⟨R, hRpos.le, fun x hx ↦ ?_⟩
  by_contra hfx
  have hx' := hsub (subset_tsupport f hfx)
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hx'; linarith

private lemma hasCompactSupport_if_abs_le {f : ℝ → ℝ} (R : ℝ) :
    HasCompactSupport (fun x ↦ if |x| ≤ R then f x else 0) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -R) (b := R)) fun x hx ↦ by
    by_cases hle : |x| ≤ R; · exact abs_le.mp hle
    · simp [hle] at hx

/-- If `g, gd ∈ L²(ℝ, ℂ)` have compact support and `a > 0`, there is a finite index set
`K : Finset ℤ` (independent of `b` and `j`) outside which `⟪M_{b j} T_{a k} g, gd⟫ = 0`. -/
theorem exists_finset_inner_gaborSystemLp_eq_zero {g gd : ℝ → ℂ}
    (hg : MemLp g 2 volume) (hgd : MemLp gd 2 volume)
    (hcg : HasCompactSupport g) (hcgd : HasCompactSupport gd) {a : ℝ} (ha : 0 < a) :
    ∃ K : Finset ℤ, ∀ (b : ℝ) (k : ℤ), k ∉ K → ∀ j : ℤ,
      ⟪gaborSystemLp (hg.toLp g) a b (k, j), hgd.toLp gd⟫_ℂ = 0 := by
  obtain ⟨R₁, _, hR₁z⟩ := exists_nonneg_eq_zero_of_hasCompactSupport hcg
  obtain ⟨R₂, _, hR₂z⟩ := exists_nonneg_eq_zero_of_hasCompactSupport hcgd
  let N : ℤ := ⌈(R₁ + R₂) / a⌉ + 1
  refine ⟨Finset.Icc (-N) N, fun b k hk j ↦ ?_⟩
  have hkN : N < |k| := by
    rw [Finset.mem_Icc] at hk; push Not at hk
    rcases lt_or_ge k (-N) with hlt | hge
    · exact lt_abs.mpr (Or.inr (by omega))
    · exact lt_abs.mpr (Or.inl (hk hge))
  have hprod : R₁ + R₂ < |a * (k : ℝ)| := by
    have hceil : (R₁ + R₂) / a ≤ (⌈(R₁ + R₂) / a⌉ : ℝ) := Int.le_ceil _
    have hcast : ((N : ℤ) : ℝ) < |(k : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast hkN
    have hN : ((N : ℤ) : ℝ) = (⌈(R₁ + R₂) / a⌉ : ℝ) + 1 := by simp [N]
    rw [abs_mul, abs_of_pos ha]; exact (div_lt_iff₀ ha).mp (by linarith) |>.trans_eq (mul_comm _ _)
  rw [gaborSystemLp_apply, L2.inner_def]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [coeFn_timeFreqShiftLp_toLp (a * k) (b * j) hg, hgd.coeFn_toLp] with y hy1 hy2
  simp only [Pi.zero_apply, RCLike.inner_apply, hy1, hy2, timeFreqShiftFun_apply]
  by_cases hy : R₂ < |y|
  · simp [hR₂z y hy]
  · have hy' : R₁ < |y - a * (k : ℝ)| := by
      have htri : |a * (k : ℝ)| ≤ |y - a * (k : ℝ)| + |y| := by
        simpa [abs_sub_comm, sub_add_cancel] using abs_add_le (a * (k : ℝ) - y) y
      linarith [not_lt.mp hy]
    simp [hR₁z (y - a * k) hy']

private lemma integrable_real_trig_mul_shift {gd g : ℝ → ℝ}
    (hg : MemLp g 2 volume) (hgd : MemLp gd 2 volume) (a b : ℝ) (j k : ℤ) (trig : ℝ → ℝ)
    (hcont : Continuous trig) (hbdd : ∀ t, |trig t| ≤ 1) :
    Integrable (fun y : ℝ ↦ gd y * trig (2 * Real.pi * (j : ℝ) * b * y) *
      g (y - (k : ℝ) * a)) volume :=
  (hgd.norm.mono' (hgd.aestronglyMeasurable.mul (hcont.comp (by fun_prop : Continuous fun y : ℝ ↦
    2 * Real.pi * (j : ℝ) * b * y)).aestronglyMeasurable) (.of_forall fun y ↦ by
      simp only [Pi.mul_apply, Function.comp_apply, Real.norm_eq_abs, abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (hbdd _))).integrable_mul
    (hg.comp_measurePreserving (measurePreserving_sub_right volume _))

private lemma exp_two_pi_I_real_eq (θ : ℝ) :
    Complex.exp ((θ : ℂ) * Complex.I) =
      ((Real.cos θ : ℝ) : ℂ) + Complex.I * ((Real.sin θ : ℝ) : ℂ) := by
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]; ring

private lemma inner_gaborSystemLp_real_eq {g gd : ℝ → ℝ}
    (hg : MemLp g 2 volume) (hgd : MemLp gd 2 volume) (a b : ℝ) (k j : ℤ) :
    ⟪gaborSystemLp (hg.ofReal_complex.toLp (fun x ↦ (g x : ℂ))) a b (k, j),
      hgd.ofReal_complex.toLp (fun x ↦ (gd x : ℂ))⟫_ℂ =
      ((∫ y : ℝ, gd y * Real.cos (2 * Real.pi * (j : ℝ) * b * y) *
          g (y - (k : ℝ) * a) : ℝ) : ℂ) -
        Complex.I * ((∫ y : ℝ, gd y * Real.sin (2 * Real.pi * (j : ℝ) * b * y) *
          g (y - (k : ℝ) * a) : ℝ) : ℂ) := by
  let fc := fun y : ℝ ↦ gd y * Real.cos (2 * Real.pi * (j : ℝ) * b * y) * g (y - (k : ℝ) * a)
  let fs := fun y : ℝ ↦ gd y * Real.sin (2 * Real.pi * (j : ℝ) * b * y) * g (y - (k : ℝ) * a)
  have hfc := integrable_real_trig_mul_shift hg hgd a b j k Real.cos Real.continuous_cos
    Real.abs_cos_le_one
  have hfs := integrable_real_trig_mul_shift hg hgd a b j k Real.sin Real.continuous_sin
    Real.abs_sin_le_one
  rw [gaborSystemLp_apply, L2.inner_def]
  have hae : (fun y : ℝ ↦ ⟪(⇑(timeFreqShiftLp (a * k) (b * j)
        (hg.ofReal_complex.toLp (fun x ↦ (g x : ℂ)))) : ℝ → ℂ) y,
        (⇑(hgd.ofReal_complex.toLp (fun x ↦ (gd x : ℂ))) : ℝ → ℂ) y⟫_ℂ) =ᵐ[volume]
      fun y : ℝ ↦ ((fc y : ℝ) : ℂ) - Complex.I * ((fs y : ℝ) : ℂ) := by
    filter_upwards [coeFn_timeFreqShiftLp_toLp (a * k) (b * j) hg.ofReal_complex,
      hgd.ofReal_complex.coeFn_toLp] with y hy1 hy2
    simp only [RCLike.inner_apply, hy1, hy2, timeFreqShiftFun_apply, fc, fs, map_mul,
      Complex.conj_ofReal]
    have hexp : (starRingEnd ℂ) (Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
        ((b * (j : ℝ) : ℝ) : ℂ) * (y : ℂ))) =
        ((Real.cos (2 * Real.pi * (j : ℝ) * b * y) : ℝ) : ℂ) -
          Complex.I * ((Real.sin (2 * Real.pi * (j : ℝ) * b * y) : ℝ) : ℂ) := by
      rw [← Complex.exp_conj]; simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
      rw [show 2 * (Real.pi : ℂ) * -Complex.I * ((b * (j : ℝ) : ℝ) : ℂ) * (y : ℂ) =
          ((-(2 * Real.pi * (j : ℝ) * b * y) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        exp_two_pi_I_real_eq, Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]; ring
    rw [hexp, mul_comm (a : ℝ) (k : ℝ)]; push_cast; ring
  calc ∫ y : ℝ, ⟪(⇑(timeFreqShiftLp (a * k) (b * j)
          (hg.ofReal_complex.toLp (fun x ↦ (g x : ℂ)))) : ℝ → ℂ) y,
          (⇑(hgd.ofReal_complex.toLp (fun x ↦ (gd x : ℂ))) : ℝ → ℂ) y⟫_ℂ ∂volume
      = ∫ y : ℝ, ((fc y : ℝ) : ℂ) - Complex.I * ((fs y : ℝ) : ℂ) ∂volume :=
        integral_congr_ae hae
    _ = (∫ y : ℝ, (fc y : ℂ) ∂volume) - ∫ y : ℝ, Complex.I * (fs y : ℂ) ∂volume :=
        integral_sub hfc.ofReal (hfs.ofReal.const_mul Complex.I)
    _ = ((∫ y : ℝ, fc y ∂volume : ℝ) : ℂ) - Complex.I * ((∫ y : ℝ, fs y ∂volume : ℝ) : ℂ) := by
        rw [integral_const_mul]
        have hic : (∫ y : ℝ, (fc y : ℂ) ∂volume) = ((∫ y : ℝ, fc y ∂volume : ℝ) : ℂ) :=
          integral_ofReal
        have his : (∫ y : ℝ, (fs y : ℂ) ∂volume) = ((∫ y : ℝ, fs y ∂volume : ℝ) : ℂ) :=
          integral_ofReal
        rw [hic, his]

private lemma pair_gaborSystemLp_real_eq {g gd w : ℝ → ℝ}
    (hg : MemLp g 2 volume) (hgd : MemLp gd 2 volume) (hw : MemLp w 2 volume)
    (a b : ℝ) (k : ℤ) (n : ℕ) :
    ⟪gaborSystemLp (hg.ofReal_complex.toLp (fun x ↦ (g x : ℂ))) a b (k, (n + 1 : ℤ)),
      hgd.ofReal_complex.toLp (fun x ↦ (gd x : ℂ))⟫_ℂ •
        gaborSystemLp (hw.ofReal_complex.toLp (fun x ↦ (w x : ℂ))) a b (k, (n + 1 : ℤ)) +
      ⟪gaborSystemLp (hg.ofReal_complex.toLp (fun x ↦ (g x : ℂ))) a b (k, -((n + 1 : ℤ))),
        hgd.ofReal_complex.toLp (fun x ↦ (gd x : ℂ))⟫_ℂ •
        gaborSystemLp (hw.ofReal_complex.toLp (fun x ↦ (w x : ℂ))) a b (k, -((n + 1 : ℤ))) =
      2 • trigModTermLp gd g hw a b (n + 1 : ℤ) k := by
  let j : ℤ := (n + 1 : ℤ)
  let A := ∫ y : ℝ, gd y * Real.cos (2 * Real.pi * (j : ℝ) * b * y) * g (y - (k : ℝ) * a)
  let B := ∫ y : ℝ, gd y * Real.sin (2 * Real.pi * (j : ℝ) * b * y) * g (y - (k : ℝ) * a)
  have h1 : ⟪gaborSystemLp (hg.ofReal_complex.toLp (fun x ↦ (g x : ℂ))) a b (k, j),
      hgd.ofReal_complex.toLp (fun x ↦ (gd x : ℂ))⟫_ℂ = (A : ℂ) - Complex.I * (B : ℂ) :=
    inner_gaborSystemLp_real_eq hg hgd a b k j
  have h2 : ⟪gaborSystemLp (hg.ofReal_complex.toLp (fun x ↦ (g x : ℂ))) a b (k, -j),
      hgd.ofReal_complex.toLp (fun x ↦ (gd x : ℂ))⟫_ℂ = (A : ℂ) + Complex.I * (B : ℂ) := by
    rw [inner_gaborSystemLp_real_eq hg hgd a b k (-j)]
    have hA : ∫ y : ℝ, gd y * Real.cos (2 * Real.pi * ((-j : ℤ) : ℝ) * b * y) *
        g (y - (k : ℝ) * a) = A := integral_congr_ae (.of_forall fun y ↦ by
      simp only [Int.cast_neg]
      rw [show 2 * Real.pi * -(j : ℝ) * b * y = -(2 * Real.pi * (j : ℝ) * b * y) by ring,
        Real.cos_neg])
    have hB : ∫ y : ℝ, gd y * Real.sin (2 * Real.pi * ((-j : ℤ) : ℝ) * b * y) *
        g (y - (k : ℝ) * a) = -B := by
      rw [← integral_neg]; exact integral_congr_ae (.of_forall fun y ↦ by
        simp only [Int.cast_neg]
        rw [show 2 * Real.pi * -(j : ℝ) * b * y = -(2 * Real.pi * (j : ℝ) * b * y) by ring,
          Real.sin_neg]; ring)
    rw [hA, hB, Complex.ofReal_neg, mul_neg, sub_neg_eq_add]
  have h2eq : (2 : ℕ) • trigModTermLp gd g hw a b j k =
      (2 : ℂ) • trigModTermLp gd g hw a b j k := by rw [two_nsmul, two_smul ℂ]
  change ⟪gaborSystemLp (hg.ofReal_complex.toLp (fun x ↦ (g x : ℂ))) a b (k, j),
      hgd.ofReal_complex.toLp (fun x ↦ (gd x : ℂ))⟫_ℂ •
      gaborSystemLp (hw.ofReal_complex.toLp (fun x ↦ (w x : ℂ))) a b (k, j) +
    ⟪gaborSystemLp (hg.ofReal_complex.toLp (fun x ↦ (g x : ℂ))) a b (k, -j),
      hgd.ofReal_complex.toLp (fun x ↦ (gd x : ℂ))⟫_ℂ •
      gaborSystemLp (hw.ofReal_complex.toLp (fun x ↦ (w x : ℂ))) a b (k, -j) =
    (2 : ℕ) • trigModTermLp gd g hw a b j k
  rw [h1, h2, h2eq]; apply Lp.ext
  filter_upwards [Lp.coeFn_add
      (((A : ℂ) - Complex.I * (B : ℂ)) •
        gaborSystemLp (hw.ofReal_complex.toLp (fun x ↦ (w x : ℂ))) a b (k, j))
      (((A : ℂ) + Complex.I * (B : ℂ)) •
        gaborSystemLp (hw.ofReal_complex.toLp (fun x ↦ (w x : ℂ))) a b (k, -j)),
    Lp.coeFn_smul ((A : ℂ) - Complex.I * (B : ℂ))
      (gaborSystemLp (hw.ofReal_complex.toLp (fun x ↦ (w x : ℂ))) a b (k, j)),
    Lp.coeFn_smul ((A : ℂ) + Complex.I * (B : ℂ))
      (gaborSystemLp (hw.ofReal_complex.toLp (fun x ↦ (w x : ℂ))) a b (k, -j)),
    Lp.coeFn_smul (2 : ℂ) (trigModTermLp gd g hw a b j k),
    coeFn_timeFreqShiftLp_toLp (a * k) (b * j) hw.ofReal_complex,
    coeFn_timeFreqShiftLp_toLp (a * k) (b * (-j : ℤ)) hw.ofReal_complex,
    coeFn_trigModTermLp gd g hw a b j k] with x hadd hs1 hs2 hs3 ht1 ht2 hterm
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hadd hs1 hs2 hs3
  rw [hadd, hs1, hs2, hs3, gaborSystemLp_apply, gaborSystemLp_apply, ht1, ht2, hterm]
  simp only [timeFreqShiftFun_apply, trigModProj_apply]
  have hexp1 : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((b * (j : ℝ) : ℝ) : ℂ) * (x : ℂ)) =
      ((Real.cos (2 * Real.pi * (j : ℝ) * b * x) : ℝ) : ℂ) +
        Complex.I * ((Real.sin (2 * Real.pi * (j : ℝ) * b * x) : ℝ) : ℂ) := by
    rw [show 2 * (Real.pi : ℂ) * Complex.I * ((b * (j : ℝ) : ℝ) : ℂ) * (x : ℂ) =
        ((2 * Real.pi * (j : ℝ) * b * x : ℝ) : ℂ) * Complex.I by push_cast; ring,
      exp_two_pi_I_real_eq]
  have hexp2 : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((b * ((-j : ℤ) : ℝ) : ℝ) : ℂ) *
      (x : ℂ)) =
      ((Real.cos (2 * Real.pi * (j : ℝ) * b * x) : ℝ) : ℂ) -
        Complex.I * ((Real.sin (2 * Real.pi * (j : ℝ) * b * x) : ℝ) : ℂ) := by
    rw [show 2 * (Real.pi : ℂ) * Complex.I * ((b * ((-j : ℤ) : ℝ) : ℝ) : ℂ) * (x : ℂ) =
        ((-(2 * Real.pi * (j : ℝ) * b * x) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      exp_two_pi_I_real_eq, Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]; ring
  rw [hexp1, hexp2, mul_comm (a : ℝ) (k : ℝ)]
  simp only [Complex.ofReal_add, Complex.ofReal_mul]
  have halg : ∀ p q c s r : ℂ, (p - Complex.I * q) * ((c + Complex.I * s) * r) +
      (p + Complex.I * q) * ((c - Complex.I * s) * r) = 2 * ((p * c + q * s) * r) :=
    fun p q c s r ↦ by ring_nf; rw [Complex.I_sq]; ring
  exact halg _ _ _ _ _

private lemma mixedGaborFrameCLM_real_compactSupport_eq {g gd w : ℝ → ℝ}
    (hg : MemLp g 2 volume) (hgd : MemLp gd 2 volume) (hw : MemLp w 2 volume)
    (a b : ℝ) {K : Finset ℤ}
    (hK : ∀ k ∉ K, ∀ j : ℤ,
      ⟪gaborSystemLp (hg.ofReal_complex.toLp (fun x ↦ (g x : ℂ))) a b (k, j),
        hgd.ofReal_complex.toLp (fun x ↦ (gd x : ℂ))⟫_ℂ = 0)
    {Bg Bw : ℝ}
    (hgB : InnerProductSpace.IsBesselFamily ℂ
      (gaborSystemLp (hg.ofReal_complex.toLp (fun x ↦ (g x : ℂ))) a b) Bg)
    (hwB : InnerProductSpace.IsBesselFamily ℂ
      (gaborSystemLp (hw.ofReal_complex.toLp (fun x ↦ (w x : ℂ))) a b) Bw) :
    (∀ k : ℤ, Summable (fun n : ℕ ↦ 2 • trigModTermLp gd g hw a b (n + 1 : ℤ) k)) ∧
    mixedGaborFrameCLM hgB hwB (hgd.ofReal_complex.toLp (fun x ↦ (gd x : ℂ))) =
      ∑ k ∈ K, (((∫ y : ℝ, gd y * g (y - (k : ℝ) * a) : ℝ) : ℂ) •
        translateLp (a * k) (hw.ofReal_complex.toLp (fun x ↦ (w x : ℂ))) +
        ∑' n : ℕ, 2 • trigModTermLp gd g hw a b (n + 1 : ℤ) k) := by
  let T : ℤ × ℤ → Lp ℂ 2 (volume : Measure ℝ) := fun kj ↦
    ⟪gaborSystemLp (hg.ofReal_complex.toLp (fun x ↦ (g x : ℂ))) a b kj,
      hgd.ofReal_complex.toLp (fun x ↦ (gd x : ℂ))⟫_ℂ •
      gaborSystemLp (hw.ofReal_complex.toLp (fun x ↦ (w x : ℂ))) a b kj
  have hsumT : HasSum T
      (mixedGaborFrameCLM hgB hwB (hgd.ofReal_complex.toLp (fun x ↦ (gd x : ℂ)))) := by
    rw [mixedGaborFrameCLM_apply]
    simpa only [InnerProductSpace.IsBesselFamily.analysisCLM_apply] using
      hwB.hasSum_synthesisCLM (hgB.analysisCLM (hgd.ofReal_complex.toLp (fun x ↦ (gd x : ℂ))))
  have hsT := hsumT.summable
  have hs_k : ∀ k : ℤ, Summable (fun j : ℤ ↦ T (k, j)) := fun k ↦
    hsT.comp_injective fun _ _ h ↦ (Prod.ext_iff.mp h).2
  have hs_pos : ∀ k : ℤ, Summable (fun n : ℕ ↦ T (k, (n + 1 : ℤ))) := fun k ↦
    (hs_k k).comp_injective fun _ _ h ↦ by omega
  have hs_neg : ∀ k : ℤ, Summable (fun n : ℕ ↦ T (k, -((n + 1 : ℤ)))) := fun k ↦
    (hs_k k).comp_injective fun _ _ h ↦ by omega
  refine ⟨fun k ↦ ((hs_pos k).add (hs_neg k)).congr
    fun n ↦ pair_gaborSystemLp_real_eq hg hgd hw a b k n, ?_⟩
  have hprod : ∑' kj : ℤ × ℤ, T kj = ∑' (k : ℤ) (j : ℤ), T (k, j) := hsT.tsum_prod
  rw [← hsumT.tsum_eq, hprod]
  have hsupp : ∀ k : ℤ, k ∉ K → (∑' j : ℤ, T (k, j)) = 0 := fun k hk ↦ by
    have ht : ∀ j : ℤ, T (k, j) = 0 := fun j ↦ by
      change ⟪gaborSystemLp (hg.ofReal_complex.toLp (fun x ↦ (g x : ℂ))) a b (k, j),
        hgd.ofReal_complex.toLp (fun x ↦ (gd x : ℂ))⟫_ℂ • _ = 0
      rw [hK k hk j, zero_smul]
    simp only [ht, tsum_zero]
  rw [tsum_eq_sum hsupp]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hsplit : ∑' j : ℤ, T (k, j) =
      (∑' n : ℕ, T (k, (n + 1 : ℤ))) + T (k, 0) + ∑' n : ℕ, T (k, -((n + 1 : ℤ))) :=
    tsum_of_add_one_of_neg_add_one (hs_pos k) (hs_neg k)
  have hzero : T (k, 0) = ((∫ y : ℝ, gd y * g (y - (k : ℝ) * a) : ℝ) : ℂ) •
      translateLp (a * k) (hw.ofReal_complex.toLp (fun x ↦ (w x : ℂ))) := by
    have hc0 : ⟪gaborSystemLp (hg.ofReal_complex.toLp (fun x ↦ (g x : ℂ))) a b (k, 0),
        hgd.ofReal_complex.toLp (fun x ↦ (gd x : ℂ))⟫_ℂ =
        ((∫ y : ℝ, gd y * g (y - (k : ℝ) * a) : ℝ) : ℂ) := by
      rw [inner_gaborSystemLp_real_eq hg hgd a b k 0]; simp
    change ⟪gaborSystemLp (hg.ofReal_complex.toLp (fun x ↦ (g x : ℂ))) a b (k, 0),
        hgd.ofReal_complex.toLp (fun x ↦ (gd x : ℂ))⟫_ℂ •
      gaborSystemLp (hw.ofReal_complex.toLp (fun x ↦ (w x : ℂ))) a b (k, 0) = _
    rw [hc0, gaborSystemLp_apply, timeFreqShiftLp_apply, Int.cast_zero, mul_zero, modulateLp_zero]
  have hadd_tsum : (∑' n : ℕ, T (k, (n + 1 : ℤ))) + ∑' n : ℕ, T (k, -((n + 1 : ℤ))) =
      ∑' n : ℕ, (T (k, (n + 1 : ℤ)) + T (k, -((n + 1 : ℤ)))) :=
    ((hs_pos k).tsum_add (hs_neg k)).symm
  have hpair_tsum : ∑' n : ℕ, (T (k, (n + 1 : ℤ)) + T (k, -((n + 1 : ℤ)))) =
      ∑' n : ℕ, 2 • trigModTermLp gd g hw a b (n + 1 : ℤ) k :=
    tsum_congr fun n ↦ pair_gaborSystemLp_real_eq hg hgd hw a b k n
  rw [hsplit, hzero, add_comm (∑' n : ℕ, T (k, (n + 1 : ℤ))), add_assoc, hadd_tsum, hpair_tsum]

private lemma rhsLp_real_and_compactSupport {g gd w : ℝ → ℝ}
    (hgd : MemLp gd 2 volume) (hw : MemLp w 2 volume)
    (hcgd : HasCompactSupport gd) (hcw : HasCompactSupport w) (a b : ℝ) (K : Finset ℤ)
    (hsum : ∀ k ∈ K, Summable (fun n : ℕ ↦ 2 • trigModTermLp gd g hw a b (n + 1 : ℤ) k)) :
    let hgdLp := hgd.ofReal_complex.toLp (fun x ↦ (gd x : ℂ))
    let hwLp := hw.ofReal_complex.toLp (fun x ↦ (w x : ℂ))
    let rhs := hgdLp + hwLp - ∑ k ∈ K, (((∫ y : ℝ, gd y * g (y - (k : ℝ) * a) : ℝ) : ℂ) •
      translateLp (a * k) hwLp + ∑' n : ℕ, 2 • trigModTermLp gd g hw a b (n + 1 : ℤ) k)
    ∃ R : ℝ, 0 ≤ R ∧ ∀ᵐ x ∂volume, (⇑rhs x).im = 0 ∧ (R < |x| → ⇑rhs x = 0) := by
  intro hgdLp hwLp rhs
  obtain ⟨R₁, hR₁, hR₁z⟩ := exists_nonneg_eq_zero_of_hasCompactSupport hcgd
  obtain ⟨R₂, _, hR₂z⟩ := exists_nonneg_eq_zero_of_hasCompactSupport hcw
  let Kmax : ℕ := K.sup Int.natAbs; let R : ℝ := max R₁ (R₂ + |a| * (Kmax : ℝ))
  have hw_sh_zero : ∀ k ∈ K, ∀ x : ℝ, R < |x| → w (x - (k : ℝ) * a) = 0 := fun k hk x hx ↦ by
    apply hR₂z
    have hk_le : |(k : ℝ)| ≤ (Kmax : ℝ) := by
      have hk_nat : (k.natAbs : ℝ) ≤ (Kmax : ℝ) :=
        Nat.cast_le.mpr (Finset.le_sup (f := Int.natAbs) hk)
      rcases Int.natAbs_eq k with h | h <;>
        · rw [show |(k : ℝ)| = (k.natAbs : ℝ) by nth_rw 1 [h]; simp [abs_of_nonneg]]
          exact hk_nat
    have hka : |(k : ℝ) * a| ≤ |a| * (Kmax : ℝ) := by
      rw [abs_mul, mul_comm |(k : ℝ)|]; exact mul_le_mul_of_nonneg_left hk_le (abs_nonneg a)
    have h1 : R₂ + |a| * (Kmax : ℝ) < |x| := (le_max_right _ _).trans_lt hx
    have htri : |x| ≤ |x - (k : ℝ) * a| + |(k : ℝ) * a| := by
      simpa [sub_add_cancel] using abs_add_le (x - (k : ℝ) * a) ((k : ℝ) * a)
    linarith
  have hterm_ae : ∀ k ∈ K, ∀ᵐ x ∂volume,
      (⇑(∑' n : ℕ, 2 • trigModTermLp gd g hw a b (n + 1 : ℤ) k) x).im = 0 ∧
      (R < |x| → ⇑(∑' n : ℕ, 2 • trigModTermLp gd g hw a b (n + 1 : ℤ) k) x = 0) := by
    intro k hk
    have h2sm : ∀ z : Lp ℂ 2 (volume : Measure ℝ), (2 : ℕ) • z = (2 : ℂ) • z := fun z ↦ by
      rw [two_nsmul, two_smul ℂ]
    let s : ℕ → Lp ℂ 2 (volume : Measure ℝ) :=
      fun n ↦ (2 : ℂ) • trigModTermLp gd g hw a b (n + 1 : ℤ) k
    have hs_sum : Summable s :=
      (hsum k hk).congr fun n ↦ h2sm (trigModTermLp gd g hw a b (n + 1 : ℤ) k)
    obtain ⟨ns, _, hns⟩ :=
      (tendstoInMeasure_of_tendsto_Lp hs_sum.tendsto_sum_tsum_nat).exists_seq_tendsto_ae
    have hfin_ae := ae_all_iff.mpr fun N : ℕ ↦ Lp.coeFn_fun_finsetSum (Finset.range N) s
    have hsn_ae : ∀ᵐ x ∂volume, ∀ n : ℕ,
        ((⇑(s n) : ℝ → ℂ) x).im = 0 ∧ (R < |x| → (⇑(s n) : ℝ → ℂ) x = 0) :=
      ae_all_iff.mpr fun n ↦ by
        filter_upwards [Lp.coeFn_smul (2 : ℂ) (trigModTermLp gd g hw a b (n + 1 : ℤ) k),
          coeFn_trigModTermLp gd g hw a b (n + 1 : ℤ) k] with x hsm htr
        change (⇑(s n) : ℝ → ℂ) x = 2 * ⇑(trigModTermLp gd g hw a b (n + 1 : ℤ) k) x at hsm
        rw [hsm, htr]
        exact ⟨by norm_cast, fun hx ↦ by
          rw [hw_sh_zero k hk x hx, mul_zero, Complex.ofReal_zero, mul_zero]⟩
    filter_upwards [hns, hfin_ae, hsn_ae] with x hlim hfin hsn
    rw [show ∑' n : ℕ, s n = ∑' n : ℕ, 2 • trigModTermLp gd g hw a b (n + 1 : ℤ) k from
      tsum_congr fun n ↦ (h2sm _).symm] at hlim
    have him0 : (fun i ↦ ((⇑(∑ n ∈ Finset.range (ns i), s n) : ℝ → ℂ) x).im) = fun _ ↦ 0 :=
      funext fun i ↦ by rw [hfin, Complex.im_sum]; exact Finset.sum_eq_zero fun n _ ↦ (hsn n).1
    refine ⟨tendsto_nhds_unique (Complex.continuous_im.continuousAt.tendsto.comp hlim)
      (by simpa only [Function.comp_def, him0] using tendsto_const_nhds), fun hx ↦ ?_⟩
    have h0 : (fun i ↦ (⇑(∑ n ∈ Finset.range (ns i), s n) : ℝ → ℂ) x) = fun _ ↦ 0 :=
      funext fun i ↦ by rw [hfin]; exact Finset.sum_eq_zero fun n _ ↦ (hsn n).2 hx
    exact tendsto_nhds_unique hlim (by rw [h0]; exact tendsto_const_nhds)
  have hk_ae : ∀ k ∈ K, ∀ᵐ x ∂volume,
      (⇑(((∫ y : ℝ, gd y * g (y - (k : ℝ) * a) : ℝ) : ℂ) • translateLp (a * k) hwLp +
        ∑' n : ℕ, 2 • trigModTermLp gd g hw a b (n + 1 : ℤ) k) x).im = 0 ∧
      (R < |x| → ⇑(((∫ y : ℝ, gd y * g (y - (k : ℝ) * a) : ℝ) : ℂ) • translateLp (a * k) hwLp +
        ∑' n : ℕ, 2 • trigModTermLp gd g hw a b (n + 1 : ℤ) k) x = 0) := by
    intro k hk; let c₀ : ℂ := ((∫ y : ℝ, gd y * g (y - (k : ℝ) * a) : ℝ) : ℂ)
    filter_upwards [Lp.coeFn_add (c₀ • translateLp (a * k) hwLp) _,
      Lp.coeFn_smul c₀ (translateLp (a * k) hwLp),
      coeFn_translateLp_toLp (a * k) hw.ofReal_complex, hterm_ae k hk]
      with x hadd hsm htr ⟨htim, htz⟩
    rw [hadd, Pi.add_apply, hsm, Pi.smul_apply, smul_eq_mul, htr, translateFun_apply,
      mul_comm a (k : ℝ)]
    have hc_im : (c₀ * ((w (x - (k : ℝ) * a) : ℝ) : ℂ)).im = 0 := by
      simp only [c₀, ← Complex.ofReal_mul, Complex.ofReal_im]
    exact ⟨by rw [Complex.add_im, hc_im, htim, add_zero],
      fun hrx ↦ by rw [hw_sh_zero k hk x hrx, Complex.ofReal_zero, mul_zero, htz hrx, add_zero]⟩
  refine ⟨R, le_max_of_le_left hR₁, ?_⟩
  let fK : ℤ → Lp ℂ 2 (volume : Measure ℝ) := fun k ↦
    ((∫ y : ℝ, gd y * g (y - (k : ℝ) * a) : ℝ) : ℂ) • translateLp (a * k) hwLp +
      ∑' n : ℕ, 2 • trigModTermLp gd g hw a b (n + 1 : ℤ) k
  filter_upwards [Lp.coeFn_sub (hgdLp + hwLp) (∑ k ∈ K, fK k), Lp.coeFn_add hgdLp hwLp,
    Lp.coeFn_fun_finsetSum K fK, hgd.ofReal_complex.coeFn_toLp, hw.ofReal_complex.coeFn_toLp,
    (ae_ball_iff K.countable_toSet).mpr hk_ae] with x hrhs hadd hsumK h1 h2 hK1
  rw [hrhs, Pi.sub_apply, hadd, Pi.add_apply, h1, h2, hsumK]
  have him : (∑ k ∈ K, (⇑(fK k) x)).im = 0 := by
    rw [Complex.im_sum]; exact Finset.sum_eq_zero fun k hk ↦ (hK1 k hk).1
  refine ⟨by rw [Complex.sub_im, Complex.add_im, Complex.ofReal_im, Complex.ofReal_im, him,
    add_zero, sub_zero], fun hrx ↦ ?_⟩
  have hw0 : w x = 0 := hR₂z x (by
    have h1' : R₂ + |a| * (Kmax : ℝ) < |x| := lt_of_le_of_lt (le_max_right _ _) hrx
    have h2' : 0 ≤ |a| * (Kmax : ℝ) := mul_nonneg (abs_nonneg _) (Nat.cast_nonneg _); linarith)
  rw [hR₁z x (lt_of_le_of_lt (le_max_left _ _) hrx), hw0,
    Finset.sum_eq_zero fun k hk ↦ (hK1 k hk).2 hrx, Complex.ofReal_zero, add_zero, sub_zero]

private lemma isDualGaborWindow_iff_of_memLp {g h : ℝ → ℂ} (hg : MemLp g 2 volume)
    (hh : MemLp h 2 volume) (α β : ℝ) :
    IsDualGaborWindow g h α β ↔ IsDualGaborWindowLp (hg.toLp g) (hh.toLp h) α β :=
  ⟨fun ⟨hg', hh', hd⟩ ↦ by rwa [MemLp.toLp_congr hg' hg .rfl, MemLp.toLp_congr hh' hh .rfl] at hd,
   fun hd ↦ ⟨hg, hh, hd⟩⟩

private lemma memLp_ofReal_complex_iff {f : ℝ → ℝ} :
    MemLp (fun x ↦ (f x : ℂ)) 2 volume ↔ MemLp f 2 volume :=
  ⟨fun hf ↦ hf.norm.mono' (Complex.continuous_re.comp_aestronglyMeasurable hf.aestronglyMeasurable)
    (.of_forall fun _ ↦ by simp), MemLp.ofReal_complex⟩

/-- **Stoeva's characterization of real-valued compactly supported dual Gabor windows**:
given `a > 0`, `b : ℝ`, and real-valued compactly supported `L²` dual windows `g, gd`, there exists
a finite set `K : Finset ℤ` such that an essentially compactly supported real `L²` function `φ`
generates a dual Gabor window iff it admits a real compactly supported Gabor-Bessel perturbation
`w` via the real trigonometric projection expansion, and every such `w` realizes an everywhere
compactly supported representative `φ`. -/
theorem real_compactSupport_dualGaborWindow_iff {g gd : ℝ → ℝ}
    (hg : MemLp g 2 volume) (hgd : MemLp gd 2 volume)
    (hcg : HasCompactSupport g) (hcgd : HasCompactSupport gd)
    {a : ℝ} (ha : 0 < a) (b : ℝ)
    (hdual : IsDualGaborWindow (fun x ↦ (g x : ℂ)) (fun x ↦ (gd x : ℂ)) a b) :
    ∃ K : Finset ℤ,
      (∀ k ∉ K, ∀ j : ℤ,
        ⟪gaborSystemLp (hg.ofReal_complex.toLp (fun x ↦ (g x : ℂ))) a b (k, j),
          hgd.ofReal_complex.toLp (fun x ↦ (gd x : ℂ))⟫_ℂ = 0) ∧
      (∀ (φ : ℝ → ℝ) (hφ : MemLp φ 2 volume),
        ((∃ R : ℝ, ∀ᵐ x ∂volume, R < |x| → φ x = 0) ∧
          IsDualGaborWindow (fun x ↦ (g x : ℂ)) (fun x ↦ (φ x : ℂ)) a b) ↔
        ∃ (w : ℝ → ℝ) (hw : MemLp w 2 volume) (Bw : ℝ), HasCompactSupport w ∧
          InnerProductSpace.IsBesselFamily ℂ
            (gaborSystemLp (hw.ofReal_complex.toLp (fun x ↦ (w x : ℂ))) a b) Bw ∧
          hφ.ofReal_complex.toLp (fun x ↦ (φ x : ℂ)) =
            hgd.ofReal_complex.toLp (fun x ↦ (gd x : ℂ)) +
              hw.ofReal_complex.toLp (fun x ↦ (w x : ℂ)) -
              ∑ k ∈ K, (((∫ y : ℝ, gd y * g (y - (k : ℝ) * a) : ℝ) : ℂ) •
                translateLp (a * k) (hw.ofReal_complex.toLp (fun x ↦ (w x : ℂ))) +
                ∑' n : ℕ, 2 • trigModTermLp gd g hw a b (n + 1 : ℤ) k)) ∧
      (∀ (w : ℝ → ℝ) (hw : MemLp w 2 volume) (Bw : ℝ), HasCompactSupport w →
        InnerProductSpace.IsBesselFamily ℂ
          (gaborSystemLp (hw.ofReal_complex.toLp (fun x ↦ (w x : ℂ))) a b) Bw →
        ∃ (φ : ℝ → ℝ) (hφ : MemLp φ 2 volume), HasCompactSupport φ ∧
          IsDualGaborWindow (fun x ↦ (g x : ℂ)) (fun x ↦ (φ x : ℂ)) a b ∧
          hφ.ofReal_complex.toLp (fun x ↦ (φ x : ℂ)) =
            hgd.ofReal_complex.toLp (fun x ↦ (gd x : ℂ)) +
              hw.ofReal_complex.toLp (fun x ↦ (w x : ℂ)) -
              ∑ k ∈ K, (((∫ y : ℝ, gd y * g (y - (k : ℝ) * a) : ℝ) : ℂ) •
                translateLp (a * k) (hw.ofReal_complex.toLp (fun x ↦ (w x : ℂ))) +
                ∑' n : ℕ, 2 • trigModTermLp gd g hw a b (n + 1 : ℤ) k)) := by
  let hgLp := hg.ofReal_complex.toLp (fun x ↦ (g x : ℂ))
  let hgdLp := hgd.ofReal_complex.toLp (fun x ↦ (gd x : ℂ))
  have hdualLp := (isDualGaborWindow_iff_of_memLp hg.ofReal_complex hgd.ofReal_complex a b).mp hdual
  obtain ⟨A, B, hf⟩ := isGaborFrameLp_iff.mp hdualLp.isGaborFrameLp_left
  obtain ⟨K, hK⟩ := exists_finset_inner_gaborSystemLp_eq_zero hg.ofReal_complex hgd.ofReal_complex
    (hcg.comp_left Complex.ofReal_zero) (hcgd.comp_left Complex.ofReal_zero) ha
  refine ⟨K, fun k hk j ↦ hK b k hk j, fun φ hφ ↦ ⟨?_, ?_⟩, fun w hw Bw hcw hu ↦ ?_⟩
  · rintro ⟨⟨R, hR⟩, hφ_dual⟩
    let w : ℝ → ℝ := fun x ↦ if |x| ≤ R then φ x else 0
    have hw_ae : w =ᵐ[volume] φ := hR.mono fun x hx ↦ by
      by_cases hle : |x| ≤ R <;> [simp [w, hle]; simp [w, hle, hx (lt_of_not_ge hle)]]
    have hw_mem : MemLp w 2 volume := hφ.ae_eq hw_ae.symm
    have hw_toLp := MemLp.toLp_congr hw_mem.ofReal_complex hφ.ofReal_complex
      (hw_ae.mono fun x hx ↦ by simp [hx])
    have hφ_dualLp :=
      (isDualGaborWindow_iff_of_memLp hg.ofReal_complex hφ.ofReal_complex a b).mp hφ_dual
    obtain ⟨Bw, hu⟩ := hφ_dualLp.isGaborBesselLp_right
    rw [← hw_toLp] at hu
    have hmix_id : mixedGaborFrameCLM hf.isBesselFamily hu hgdLp = hgdLp :=
      DFunLike.congr_fun ((isDualGaborWindowLp_iff_mixedGaborFrameCLM hf.isBesselFamily hu).mp
        (by rwa [hw_toLp])) hgdLp
    refine ⟨w, hw_mem, Bw, hasCompactSupport_if_abs_le R, hu, ?_⟩
    rw [← (mixedGaborFrameCLM_real_compactSupport_eq hg hgd hw_mem a b
      (fun k hk j ↦ hK b k hk j) hf.isBesselFamily hu).2, hmix_id, hw_toLp, add_sub_cancel_left]
  · rintro ⟨w, hw, Bw, hcw, hu, hφ_eq⟩
    have hsum_pair := mixedGaborFrameCLM_real_compactSupport_eq hg hgd hw a b
      (fun k hk j ↦ hK b k hk j) hf.isBesselFamily hu
    obtain ⟨R, _, hR_ae⟩ := rhsLp_real_and_compactSupport hgd hw hcgd hcw a b K
      fun k _ ↦ hsum_pair.1 k
    refine ⟨⟨R, ?_⟩, ?_⟩
    · filter_upwards [hφ.ofReal_complex.coeFn_toLp, hR_ae] with x hx1 hx2 hrx
      rw [← hφ_eq, hx1] at hx2; exact Complex.ofReal_eq_zero.mp (hx2.2 hrx)
    · rw [isDualGaborWindow_iff_of_memLp hg.ofReal_complex hφ.ofReal_complex a b, hφ_eq,
        ← hsum_pair.2]
      exact (isDualGaborWindowLp_iff_exists_bessel hf hdualLp).mpr ⟨_, Bw, hu, rfl⟩
  · have hsum_pair := mixedGaborFrameCLM_real_compactSupport_eq hg hgd hw a b
      (fun k hk j ↦ hK b k hk j) hf.isBesselFamily hu
    obtain ⟨R, _, hR_ae⟩ := rhsLp_real_and_compactSupport hgd hw hcgd hcw a b K
      fun k _ ↦ hsum_pair.1 k
    let rhs := hgdLp + hw.ofReal_complex.toLp (fun x ↦ (w x : ℂ)) -
      ∑ k ∈ K, (((∫ y : ℝ, gd y * g (y - (k : ℝ) * a) : ℝ) : ℂ) •
        translateLp (a * k) (hw.ofReal_complex.toLp (fun x ↦ (w x : ℂ))) +
        ∑' n : ℕ, 2 • trigModTermLp gd g hw a b (n + 1 : ℤ) k)
    let φ : ℝ → ℝ := fun x ↦ if |x| ≤ R then (⇑rhs x).re else 0
    have hφ_ae : (fun x ↦ (φ x : ℂ)) =ᵐ[volume] ⇑rhs := hR_ae.mono fun x ⟨him, hzero⟩ ↦ by
      by_cases hle : |x| ≤ R
      · simp only [φ, hle, ↓reduceIte]; exact Complex.ext rfl him.symm
      · simp only [φ, hle, ↓reduceIte, Complex.ofReal_zero]; exact (hzero (lt_of_not_ge hle)).symm
    have hφ_mem := memLp_ofReal_complex_iff.mp ((Lp.memLp rhs).ae_eq hφ_ae.symm)
    have hφ_toLp : hφ_mem.ofReal_complex.toLp (fun x ↦ (φ x : ℂ)) = rhs :=
      Lp.ext (hφ_mem.ofReal_complex.coeFn_toLp.trans hφ_ae)
    refine ⟨φ, hφ_mem, hasCompactSupport_if_abs_le R, ?_, hφ_toLp⟩
    rw [isDualGaborWindow_iff_of_memLp hg.ofReal_complex hφ_mem.ofReal_complex a b, hφ_toLp]
    change IsDualGaborWindowLp hgLp rhs a b
    rw [show rhs = hgdLp + hw.ofReal_complex.toLp (fun x ↦ (w x : ℂ)) -
      mixedGaborFrameCLM hf.isBesselFamily hu hgdLp by rw [hsum_pair.2]]
    exact (isDualGaborWindowLp_iff_exists_bessel hf hdualLp).mpr ⟨_, Bw, hu, rfl⟩

end RealCompactDualWindow

end Gabor

end
