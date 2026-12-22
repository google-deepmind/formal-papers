module

public import PaperLib.Analysis.HarmonicMapping.Basic
public import PaperLib.Analysis.HarmonicMapping.Colonna

import PaperLib.Analysis.HarmonicMapping.BoundaryDisc
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.Schwarz
import TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain
import TauCeti.Analysis.Complex.Conformal.SchwarzPick.Basic
import TauCeti.Analysis.Complex.Conformal.SchwarzPick.Derivative

/-!
# Schlicht-Disk Bridges, Classical Bloch's Theorem, and Landau's Theorem

Geometric transfer lemmas for schlicht disks and complete proofs of classical Bloch's theorem
(1925) with universal radius `3 / 128` and classical Landau's theorem (1926) with sharp univalence
radius `1 / (M + √(M² - 1))`, sharp schlicht radius `M * r₀(M)²`, and extremal maps.

## Main declarations

* Schlicht-disk bridges: `Complex.isSchlichtDisk_of_continuousOn_of_injOn_subdisc`,
  `Complex.IsSchlichtDisk.mono_radius`, `Complex.HasSchlichtDisk.mono_radius`,
  `Complex.IsSchlichtDisk.of_comp_scaledDiskAut`, `Complex.HasSchlichtDisk.of_comp_scaledDiskAut`,
  `Complex.isSchlichtDisk_of_affine_mul`.
* Classical Bloch's theorem: `Complex.classicalBlochConstant`,
  `Complex.hasSchlichtDisk_classicalBlochConstant_of_differentiableOn_ball`,
  `Complex.hasSchlichtDisk_classicalBlochConstant_of_differentiableOn_closedBall`,
  `Complex.exists_pos_forall_hasSchlichtDisk_of_differentiableOn_ball`,
  `Complex.exists_pos_forall_hasSchlichtDisk_of_differentiableOn_closedBall`.
* Classical Landau's theorem and extremal sharpness: `Complex.classicalLandauRadius`,
  `Complex.classicalLandauSchlichtRadius`, `Complex.classicalLandauExtremal`,
  `Complex.injOn_ball_classicalLandauRadius`,
  `Complex.ball_classicalLandauSchlichtRadius_subset_image`,
  `Complex.isSchlichtDisk_classicalLandauSchlichtRadius`, and the `classicalLandauExtremal` lemmas.

## References

* Vasudevarao Allu, Rohit Kumar, *Landau-Bloch type theorem for elliptic and $K$-quasiregular
  harmonic mappings*, arXiv:2212.09021 (2022) (source licensed under CC BY 4.0).
-/

public section

namespace Complex

open Filter Metric Set Topology
open scoped ComplexConjugate

section SchlichtDiskBridges

/-- Subdisc univalence and a boundary distance bound yield a schlicht disk centered at `f 0`. -/
theorem isSchlichtDisk_of_continuousOn_of_injOn_subdisc {f : ℂ → ℂ} {s R : ℝ}
    (hs : 0 < s) (hs1 : s ≤ 1) (hR : 0 < R)
    (hcont : ContinuousOn f (closedBall (0 : ℂ) s)) (hinj : Set.InjOn f (ball (0 : ℂ) s))
    (hsphere : ∀ z ∈ sphere (0 : ℂ) s, R ≤ ‖f z - f 0‖) : IsSchlichtDisk f (f 0) R := by
  obtain ⟨hΩ_sub, hΩ_open, hΩ_conn, hΩ_inj, hΩ_img⟩ :=
    exists_open_connected_preimage_ball_of_continuousOn_of_injOn isOpen_ball
      (hcont.mono ball_subset_closedBall) hinj hR
      (ball_subset_image_ball_of_continuousOn_of_injOn hs hcont hinj hsphere)
  exact ⟨hR, _, hΩ_sub.trans (ball_subset_ball hs1), hΩ_open, hΩ_conn, hΩ_inj, hΩ_img⟩

/-- Radius monotonicity for `IsSchlichtDisk` when `f` is continuous on `Metric.ball 0 1`. -/
theorem IsSchlichtDisk.mono_radius {f : ℂ → ℂ} {w₀ : ℂ} {R R' : ℝ}
    (h : IsSchlichtDisk f w₀ R) (hcont : ContinuousOn f (ball (0 : ℂ) 1))
    (hR' : 0 < R') (hRR' : R' ≤ R) : IsSchlichtDisk f w₀ R' := by
  obtain ⟨_, Ω, hΩ_sub, hΩ_open, _, hΩ_inj, hΩ_img⟩ := h
  obtain ⟨hΩ'_sub, hΩ'_open, hΩ'_conn, hΩ'_inj, hΩ'_img⟩ :=
    exists_open_connected_preimage_ball_of_continuousOn_of_injOn hΩ_open (hcont.mono hΩ_sub)
      hΩ_inj hR' ((ball_subset_ball hRR').trans hΩ_img.symm.subset)
  exact ⟨hR', _, hΩ'_sub.trans hΩ_sub, hΩ'_open, hΩ'_conn, hΩ'_inj, hΩ'_img⟩

/-- Radius monotonicity for `HasSchlichtDisk` when `f` is continuous on `Metric.ball 0 1`. -/
theorem HasSchlichtDisk.mono_radius {f : ℂ → ℂ} {R R' : ℝ}
    (h : HasSchlichtDisk f R) (hcont : ContinuousOn f (ball (0 : ℂ) 1))
    (hR' : 0 < R') (hRR' : R' ≤ R) : HasSchlichtDisk f R' :=
  let ⟨w₀, hw₀⟩ := h; ⟨w₀, hw₀.mono_radius hcont hR' hRR'⟩

/-- Precomposition with `scaledDiskAut r z₀` (`r ≤ 1`, `z₀ ∈ ball 0 r`) transfers `IsSchlichtDisk`
backward. -/
theorem IsSchlichtDisk.of_comp_scaledDiskAut {f : ℂ → ℂ} {r : ℝ} {z₀ w₀ : ℂ} {R : ℝ}
    (hr1 : r ≤ 1) (hz₀ : z₀ ∈ ball (0 : ℂ) r)
    (h : IsSchlichtDisk (fun ζ ↦ f (scaledDiskAut r z₀ ζ)) w₀ R) : IsSchlichtDisk f w₀ R := by
  obtain ⟨hR, Ω, hΩ_sub, hΩ_open, hΩ_conn, hΩ_inj, hΩ_img⟩ := h
  have hφ_cont := (analyticOnNhd_scaledDiskAut_ball hz₀).continuousOn
  refine ⟨hR, scaledDiskAut r z₀ '' Ω,
    (image_mono hΩ_sub).trans ((mapsTo_scaledDiskAut_ball hz₀).image_subset.trans
      (ball_subset_ball hr1)),
    hΩ_open.image_of_continuousOn_of_injOn (E := ℂ) (F := ℂ) (hφ_cont.mono hΩ_sub)
      ((bijOn_scaledDiskAut_ball hz₀).injOn.mono hΩ_sub) rfl,
    hΩ_conn.image _ (hφ_cont.mono hΩ_sub),
    fun _ ⟨ζ₁, hζ₁, h₁⟩ _ ⟨ζ₂, hζ₂, h₂⟩ heq ↦ by
      rw [← h₁, ← h₂] at heq ⊢; exact congrArg (scaledDiskAut r z₀) (hΩ_inj hζ₁ hζ₂ heq),
    by rw [← image_comp]; exact hΩ_img⟩

/-- Precomposition with `scaledDiskAut r z₀` (`r ≤ 1`, `z₀ ∈ ball 0 r`) transfers `HasSchlichtDisk`
backward. -/
theorem HasSchlichtDisk.of_comp_scaledDiskAut {f : ℂ → ℂ} {r : ℝ} {z₀ : ℂ} {R : ℝ}
    (hr1 : r ≤ 1) (hz₀ : z₀ ∈ ball (0 : ℂ) r)
    (h : HasSchlichtDisk (fun ζ ↦ f (scaledDiskAut r z₀ ζ)) R) : HasSchlichtDisk f R :=
  let ⟨w₀, hw₀⟩ := h; ⟨w₀, hw₀.of_comp_scaledDiskAut hr1 hz₀⟩

/-- Positive real affine rescaling `z ↦ c * (f z - a)` transfers `IsSchlichtDisk` backward to
`f` with center `a + c⁻¹ * w₀` and radius `R / c`. -/
theorem isSchlichtDisk_of_affine_mul {f : ℂ → ℂ} {c : ℝ} {a w₀ : ℂ} {R : ℝ}
    (hc : 0 < c) (h : IsSchlichtDisk (fun z ↦ (c : ℂ) * (f z - a)) w₀ R) :
    IsSchlichtDisk f (a + (c : ℂ)⁻¹ * w₀) (R / c) := by
  obtain ⟨hR, Ω, hΩ_sub, hΩ_open, hΩ_conn, hΩ_inj, hΩ_img⟩ := h
  have hc_ne : (c : ℂ) ≠ 0 := ofReal_ne_zero.mpr hc.ne'
  have hmem (y : ℂ) :
      (c : ℂ) * (y - a) ∈ ball w₀ R ↔ y ∈ ball (a + (c : ℂ)⁻¹ * w₀) (R / c) := by
    have hfac : (c : ℂ) * (y - a) - w₀ = (c : ℂ) * (y - (a + (c : ℂ)⁻¹ * w₀)) := by
      field_simp [hc_ne]; ring
    rw [mem_ball, mem_ball, dist_eq_norm, dist_eq_norm, hfac, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hc.le, lt_div_iff₀' hc]
  refine ⟨div_pos hR hc, Ω, hΩ_sub, hΩ_open, hΩ_conn,
    fun z₁ hz₁ z₂ hz₂ heq ↦ hΩ_inj hz₁ hz₂ (by dsimp only; rw [heq]), ?_⟩
  ext y; constructor
  · rintro ⟨z, hz, rfl⟩; exact (hmem _).mp (hΩ_img ▸ ⟨z, hz, rfl⟩)
  · intro hy; obtain ⟨z, hz, hzeq⟩ := hΩ_img.symm.subset ((hmem y).mpr hy)
    exact ⟨z, hz, sub_left_inj.mp (mul_left_cancel₀ hc_ne hzeq)⟩

end SchlichtDiskBridges

section ClassicalBloch

/-- The explicit universal Bloch schlicht-disk radius `3 / 128`. -/
@[expose] noncomputable def classicalBlochConstant : ℝ := 3 / 128

lemma classicalBlochConstant_def : classicalBlochConstant = 3 / 128 := rfl

lemma classicalBlochConstant_pos : 0 < classicalBlochConstant := by
  rw [classicalBlochConstant_def]; norm_num

private lemma isSchlichtDisk_classicalBlochConstant_of_isBlochBoundedBy_one {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1)) (h0 : 1 ≤ ‖deriv g 0‖)
    (hbloch : IsBlochBoundedBy g 1) : IsSchlichtDisk g (g 0) classicalBlochConstant := by
  have hquarter : ∀ z ∈ closedBall (0 : ℂ) (1 / 4),
      ‖deriv (deriv g) z‖ + ‖deriv (deriv (fun _ : ℂ ↦ (0 : ℂ))) z‖ ≤ 16 / 3 := fun z hz ↦ by
    have h1 := norm_deriv_deriv_le_four_mul_of_norm_deriv_le_half hg
      (fun w hw ↦ by simpa only [mul_one] using hbloch.norm_deriv_le_four_thirds hw) hz
    simp only [deriv_const', norm_zero, add_zero]; linarith
  have hg_an := (hg.analyticOnNhd isOpen_ball).mono
    (closedBall_subset_ball (by norm_num : (1 / 4 : ℝ) < 1))
  have hlam : (1 : ℝ) ≤ |‖deriv g 0‖ - ‖deriv (fun _ : ℂ ↦ (0 : ℂ)) 0‖| := by
    simpa [abs_of_nonneg (norm_nonneg (deriv g 0))] using h0
  refine isSchlichtDisk_of_continuousOn_of_injOn_subdisc (s := 3 / 32) (by norm_num) (by norm_num)
    classicalBlochConstant_pos (hg.continuousOn.mono (closedBall_subset_ball (by norm_num)))
    ((show Set.InjOn g (closedBall (0 : ℂ) (3 / 32)) by
      simpa [map_zero] using injOn_add_conj_closedBall_of_mul_lt hg_an analyticOnNhd_const hlam
        hquarter (s := 3 / 32) (by norm_num) (by norm_num) (by norm_num)).mono
      ball_subset_closedBall) fun z hz ↦ ?_
  have hchord := half_mul_norm_sub_le_norm_add_conj_sub_closedBall hg_an analyticOnNhd_const hlam
    hquarter (s := 3 / 32) (by norm_num) (by norm_num) (by norm_num)
    (sphere_subset_closedBall hz) (mem_closedBall_self (by norm_num))
  simp only [map_zero, add_zero, sub_zero, mem_sphere_zero_iff_norm.mp hz] at hchord
  rw [classicalBlochConstant_def]; linarith

/-- **Classical Bloch's Theorem (1925) on the open unit disc**: every holomorphic function
`f : ℂ → ℂ` on `Metric.ball 0 1` with `1 ≤ ‖deriv f 0‖` has a schlicht disk of radius
`Complex.classicalBlochConstant = 3 / 128`. -/
theorem hasSchlichtDisk_classicalBlochConstant_of_differentiableOn_ball {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) (h0 : 1 ≤ ‖deriv f 0‖) :
    HasSchlichtDisk f classicalBlochConstant := by
  by_cases hbloch : IsBlochBoundedBy f 1
  · exact (isSchlichtDisk_classicalBlochConstant_of_isBlochBoundedBy_one hf h0
      hbloch).hasSchlichtDisk
  rw [isBlochBoundedBy_iff] at hbloch; push Not at hbloch; obtain ⟨z₁, hz₁, hz₁_gt⟩ := hbloch
  have hcont_r : Continuous fun t : ℝ ↦ (t ^ 2 - ‖z₁‖ ^ 2) * ‖deriv f z₁‖ - t := by fun_prop
  obtain ⟨r, hz₁_r, hr_lt, hr_gt⟩ := (Filter.Eventually.and
    (nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds (mem_ball_zero_iff.mp hz₁)))
    (Filter.Eventually.and (self_mem_nhdsWithin (s := Iio (1 : ℝ))) (nhdsWithin_le_nhds
      ((isOpen_Ioi.preimage hcont_r).mem_nhds
        (show 0 < ((1 : ℝ) ^ 2 - ‖z₁‖ ^ 2) * ‖deriv f z₁‖ - 1 by
          simpa only [one_pow] using sub_pos.mpr hz₁_gt))))).exists
  have hr_pos : 0 < r := (norm_nonneg z₁).trans_lt hz₁_r
  let W : ℂ → ℝ := fun z ↦ (r ^ 2 - ‖z‖ ^ 2) * ‖deriv f z‖
  have hW_cont : ContinuousOn W (closedBall (0 : ℂ) r) :=
    (continuousOn_const.sub (continuous_norm.continuousOn.pow 2)).mul
      (continuous_norm.comp_continuousOn ((hf.analyticOnNhd isOpen_ball).deriv.continuousOn.mono
        (closedBall_subset_ball hr_lt)))
  obtain ⟨z₀, hz₀_cb, hz₀_max⟩ :=
    (isCompact_closedBall (0 : ℂ) r).exists_isMaxOn ⟨0, mem_closedBall_self hr_pos.le⟩ hW_cont
  set C : ℝ := W z₀
  have hC_gt_r : r < C := by
    have h1 : W z₁ ≤ C := hz₀_max (mem_closedBall_zero_iff.mpr hz₁_r.le)
    dsimp only [W] at h1; linarith [mem_Ioi.mp hr_gt]
  have hC_pos : 0 < C := hr_pos.trans hC_gt_r
  have hz₀_ball : z₀ ∈ ball (0 : ℂ) r := mem_ball_zero_iff.mpr <|
    lt_of_le_of_ne (mem_closedBall_zero_iff.mp hz₀_cb) fun heq ↦ by
      have : C = 0 := by simp [C, W, heq]
      linarith
  let φ := scaledDiskAut r z₀; let g : ℂ → ℂ := fun ζ ↦ ((r / C : ℝ) : ℂ) * (f (φ ζ) - f z₀)
  have hφ_diff := (analyticOnNhd_scaledDiskAut_ball hz₀_ball).differentiableOn
  have hφ_maps_r := mapsTo_scaledDiskAut_ball hz₀_ball
  have hφ_maps_1 := hφ_maps_r.mono_right (ball_subset_ball hr_lt.le)
  have hg_diff : DifferentiableOn ℂ g (ball (0 : ℂ) 1) :=
    ((hf.comp hφ_diff hφ_maps_1).sub (differentiableOn_const _)).const_mul _
  have hg_bloch_eq : ∀ ζ ∈ ball (0 : ℂ) 1, (1 - ‖ζ‖ ^ 2) * ‖deriv g ζ‖ = W (φ ζ) / C := by
    intro ζ hζ
    have hg_at : HasDerivAt g (((r / C : ℝ) : ℂ) * (deriv f (φ ζ) * deriv φ ζ)) ζ :=
      (((hf.differentiableAt (isOpen_ball.mem_nhds (hφ_maps_1 hζ))).hasDerivAt.comp ζ
        (hφ_diff.differentiableAt (isOpen_ball.mem_nhds hζ)).hasDerivAt).sub_const _).const_mul _
    rw [hg_at.deriv, norm_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (div_pos hr_pos hC_pos).le,
      show (1 - ‖ζ‖ ^ 2) * ((r / C) * (‖deriv f (φ ζ)‖ * ‖deriv φ ζ‖)) =
        (r / C) * ‖deriv f (φ ζ)‖ * ((1 - ‖ζ‖ ^ 2) * ‖deriv φ ζ‖) by ring,
      one_sub_norm_sq_mul_norm_deriv_scaledDiskAut hz₀_ball (ball_subset_closedBall hζ)]
    dsimp only [W, φ]; field_simp [hr_pos.ne', hC_pos.ne']
  have hg_bloch : IsBlochBoundedBy g 1 := isBlochBoundedBy_iff.mpr fun ζ hζ ↦ by
    rw [hg_bloch_eq ζ hζ, div_le_one hC_pos]; exact hz₀_max (ball_subset_closedBall (hφ_maps_r hζ))
  have hg_deriv0 : 1 ≤ ‖deriv g 0‖ := by
    have h0eq := hg_bloch_eq 0 (mem_ball_self zero_lt_one)
    simp only [norm_zero, zero_pow two_ne_zero, sub_zero, one_mul, φ,
      scaledDiskAut_zero hr_pos.ne'] at h0eq
    rw [h0eq, div_self hC_pos.ne']
  exact (((isSchlichtDisk_of_affine_mul (div_pos hr_pos hC_pos)
    (isSchlichtDisk_classicalBlochConstant_of_isBlochBoundedBy_one hg_diff hg_deriv0
      hg_bloch)).of_comp_scaledDiskAut hr_lt.le hz₀_ball).mono_radius hf.continuousOn
    classicalBlochConstant_pos ((le_div_iff₀ (div_pos hr_pos hC_pos)).mpr
      (mul_le_of_le_one_right classicalBlochConstant_pos.le
        ((div_le_one hC_pos).mpr hC_gt_r.le)))).hasSchlichtDisk

/-- **Classical Bloch's Theorem (1925) on the closed unit disc**. -/
theorem hasSchlichtDisk_classicalBlochConstant_of_differentiableOn_closedBall {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (closedBall (0 : ℂ) 1)) (h0 : ‖deriv f 0‖ = 1) :
    HasSchlichtDisk f classicalBlochConstant :=
  hasSchlichtDisk_classicalBlochConstant_of_differentiableOn_ball
    (hf.mono ball_subset_closedBall) h0.ge

/-- Existential form of classical Bloch's theorem on `Metric.ball 0 1`. -/
theorem exists_pos_forall_hasSchlichtDisk_of_differentiableOn_ball :
    ∃ b : ℝ, 0 < b ∧ ∀ f : ℂ → ℂ,
      DifferentiableOn ℂ f (ball (0 : ℂ) 1) → ‖deriv f 0‖ = 1 → HasSchlichtDisk f b :=
  ⟨classicalBlochConstant, classicalBlochConstant_pos, fun _ hf h0 ↦
    hasSchlichtDisk_classicalBlochConstant_of_differentiableOn_ball hf h0.ge⟩

/-- Existential form of classical Bloch's theorem on `Metric.closedBall 0 1`. -/
theorem exists_pos_forall_hasSchlichtDisk_of_differentiableOn_closedBall :
    ∃ b : ℝ, 0 < b ∧ ∀ f : ℂ → ℂ,
      DifferentiableOn ℂ f (closedBall (0 : ℂ) 1) → ‖deriv f 0‖ = 1 → HasSchlichtDisk f b :=
  ⟨classicalBlochConstant, classicalBlochConstant_pos, fun _ hf h0 ↦
    hasSchlichtDisk_classicalBlochConstant_of_differentiableOn_closedBall hf h0⟩

end ClassicalBloch

section ClassicalLandau

/-- The sharp univalence radius `r₀(M) = 1 / (M + √(M² - 1))` in Landau's theorem (1926). -/
@[expose] noncomputable def classicalLandauRadius (M : ℝ) : ℝ := 1 / (M + Real.sqrt (M ^ 2 - 1))

lemma classicalLandauRadius_def (M : ℝ) :
    classicalLandauRadius M = 1 / (M + Real.sqrt (M ^ 2 - 1)) := rfl

lemma classicalLandauRadius_pos {M : ℝ} (hM : 1 ≤ M) : 0 < classicalLandauRadius M :=
  div_pos zero_lt_one (by linarith [Real.sqrt_nonneg (M ^ 2 - 1)])

lemma classicalLandauRadius_le_one {M : ℝ} (hM : 1 ≤ M) : classicalLandauRadius M ≤ 1 := by
  have := Real.sqrt_nonneg (M ^ 2 - 1); exact div_le_one_of_le₀ (by linarith) (by linarith)

private lemma classicalLandauRadius_lt_one {M : ℝ} (hM : 1 < M) : classicalLandauRadius M < 1 := by
  have := Real.sqrt_nonneg (M ^ 2 - 1); exact (div_lt_one (by linarith)).mpr (by linarith)

/-- Quadratic defining equation `r₀² - 2 M r₀ + 1 = 0` for `r₀ = classicalLandauRadius M`. -/
theorem classicalLandauRadius_sq_sub_two_mul_add_one {M : ℝ} (hM : 1 ≤ M) :
    classicalLandauRadius M ^ 2 - 2 * M * classicalLandauRadius M + 1 = 0 := by
  rw [classicalLandauRadius_def]
  have hsq : Real.sqrt (M ^ 2 - 1) ^ 2 = M ^ 2 - 1 := Real.sq_sqrt (by nlinarith)
  field_simp [show M + Real.sqrt (M ^ 2 - 1) ≠ 0 by linarith [Real.sqrt_nonneg (M ^ 2 - 1)]]
  nlinarith

/-- The sharp schlicht-disk radius `σ₀(M) = M * r₀(M)²` in Landau's theorem (1926). -/
@[expose] noncomputable def classicalLandauSchlichtRadius (M : ℝ) : ℝ :=
  M * classicalLandauRadius M ^ 2

lemma classicalLandauSchlichtRadius_def (M : ℝ) :
    classicalLandauSchlichtRadius M = M * classicalLandauRadius M ^ 2 := rfl

lemma classicalLandauSchlichtRadius_pos {M : ℝ} (hM : 1 ≤ M) :
    0 < classicalLandauSchlichtRadius M :=
  mul_pos (by linarith) (sq_pos_of_pos (classicalLandauRadius_pos hM))

/-- The extremal function `E_M(z) = M z (1 - M z) / (M - z)` for Landau's theorem. -/
@[expose] noncomputable def classicalLandauExtremal (M : ℝ) (z : ℂ) : ℂ :=
  (M : ℂ) * z * ((1 - (M : ℂ) * z) / ((M : ℂ) - z))

lemma classicalLandauExtremal_def (M : ℝ) :
    classicalLandauExtremal M = fun z ↦ (M : ℂ) * z * ((1 - (M : ℂ) * z) / ((M : ℂ) - z)) := rfl

@[simp, grind =]
lemma classicalLandauExtremal_apply (M : ℝ) (z : ℂ) :
    classicalLandauExtremal M z = (M : ℂ) * z * ((1 - (M : ℂ) * z) / ((M : ℂ) - z)) := rfl

private lemma one_le_of_landau_hyp {f : ℂ → ℂ} {M : ℝ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) (hf0 : f 0 = 0) (hdf0 : deriv f 0 = 1)
    (hbound : ∀ z ∈ ball (0 : ℂ) 1, ‖f z‖ < M) : 1 ≤ M := by
  have h1 := norm_deriv_le_div_of_mapsTo_ball hf
    (fun z hz ↦ by rw [hf0, mem_closedBall_zero_iff]; exact (hbound z hz).le) zero_lt_one
  rwa [hdf0, norm_one, div_one] at h1

private lemma eqOn_id_of_landau_hyp_one {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) (hf0 : f 0 = 0) (hdf0 : deriv f 0 = 1)
    (hbound : ∀ z ∈ ball (0 : ℂ) 1, ‖f z‖ < 1) : EqOn f id (ball (0 : ℂ) 1) := by
  have haff := affine_of_mapsTo_ball_of_norm_dslope_eq_div hf
    (fun z hz ↦ by rw [hf0, mem_closedBall_zero_iff]; exact (hbound z hz).le)
    (mem_ball_self zero_lt_one) (by rw [dslope_same, hdf0, norm_one, div_one])
  intro z hz; simpa [hf0, dslope_same, hdf0] using haff hz

private lemma blaschke_lower_bound_on_sphere {a w : ℂ} {R : ℝ}
    (ha : ‖a‖ < R) (hR : R < 1) (hw : ‖w‖ = R) :
    (R - ‖a‖) / (1 - ‖a‖ * R) ≤ ‖(w - a) / (1 - conj a * w)‖ := by
  have ha1 : ‖a‖ < 1 := ha.trans hR; have h1aR : 0 < 1 - ‖a‖ * R := by nlinarith [norm_nonneg a]
  have hden_ge : 1 - ‖a‖ * R ≤ ‖(1 : ℂ) - conj a * w‖ := by
    have hrev := norm_sub_norm_le (1 : ℂ) (conj a * w)
    rwa [norm_one, norm_mul, norm_conj, hw] at hrev
  rw [norm_div, div_le_div_iff₀ h1aR (h1aR.trans_le hden_ge), mul_comm ‖w - a‖]
  have hid : ‖(1 : ℂ) - conj a * w‖ ^ 2 - ‖w - a‖ ^ 2 = (1 - ‖a‖ ^ 2) * (1 - R ^ 2) := by
    rw [← hw]
    simp only [← normSq_eq_norm_sq, normSq_apply, sub_re, sub_im, mul_re, mul_im,
      conj_re, conj_im, one_re, one_im]; ring
  have hsq : ((R - ‖a‖) * ‖(1 : ℂ) - conj a * w‖) ^ 2 ≤ ((1 - ‖a‖ * R) * ‖w - a‖) ^ 2 := by
    have h12 : 0 ≤ (1 - ‖a‖ ^ 2) * (1 - R ^ 2) :=
      mul_nonneg (by nlinarith [norm_nonneg a]) (by nlinarith [norm_nonneg a])
    nlinarith [mul_nonneg h12 (sub_nonneg.mpr (pow_le_pow_left₀ h1aR.le hden_ge 2))]
  exact (sq_le_sq₀ (mul_nonneg (sub_nonneg.mpr ha.le) (h1aR.trans_le hden_ge).le)
    (mul_nonneg h1aR.le (norm_nonneg _))).mp hsq

private lemma mapsTo_ball_of_norm_le_one_of_norm_zero_lt {q : ℂ → ℂ}
    (hq : DifferentiableOn ℂ q (ball (0 : ℂ) 1))
    (hle : ∀ z ∈ ball (0 : ℂ) 1, ‖q z‖ ≤ 1) (h0 : ‖q 0‖ < 1) :
    MapsTo q (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := by
  intro z hz; rw [mem_ball_zero_iff]
  refine lt_of_le_of_ne (hle z hz) fun heq ↦ ?_
  have hconst := eqOn_of_isPreconnected_of_isMaxOn_norm (convex_ball (0 : ℂ) 1).isPreconnected
    isOpen_ball hq hz (fun w hw ↦ by simpa [Function.comp_apply, heq] using hle w hw)
  have hq0 : q 0 = q z := hconst (mem_ball_self zero_lt_one)
  linarith [congrArg norm hq0]

private lemma norm_deriv_zero_le_one_sub_sq_of_norm_le_one {q : ℂ → ℂ}
    (hq : DifferentiableOn ℂ q (ball (0 : ℂ) 1))
    (hle : ∀ z ∈ ball (0 : ℂ) 1, ‖q z‖ ≤ 1) : ‖deriv q 0‖ ≤ 1 - ‖q 0‖ ^ 2 := by
  rcases (hle 0 (mem_ball_self zero_lt_one)).eq_or_lt with h0_eq | h0_lt
  · have hconst := eqOn_of_isPreconnected_of_isMaxOn_norm (convex_ball (0 : ℂ) 1).isPreconnected
      isOpen_ball hq (mem_ball_self zero_lt_one)
      (fun z hz ↦ by simpa [Function.comp_apply, h0_eq] using hle z hz)
    have hev : q =ᶠ[𝓝 (0 : ℂ)] fun _ ↦ q 0 :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)) hconst
    rw [hev.deriv_eq, deriv_const, norm_zero, h0_eq]; norm_num
  · have hsp := TauCeti.norm_deriv_div_one_sub_norm_sq_le hq
      (mapsTo_ball_of_norm_le_one_of_norm_zero_lt hq hle h0_lt) (mem_ball_self zero_lt_one)
    simp only [norm_zero, zero_pow two_ne_zero, sub_zero, div_one] at hsp
    rwa [div_le_one (by nlinarith [norm_nonneg (q 0)])] at hsp

private lemma blaschke_double_quotient {φ : ℂ → ℂ} {z₁ z₂ : ℂ}
    (hφ : DifferentiableOn ℂ φ (ball (0 : ℂ) 1))
    (hφ_norm : ∀ z ∈ ball (0 : ℂ) 1, ‖φ z‖ < 1)
    (hz₁ : z₁ ∈ ball (0 : ℂ) 1) (hz₂ : z₂ ∈ ball (0 : ℂ) 1) (hne : z₁ ≠ z₂)
    (hφz₁ : φ z₁ = 0) (hφz₂ : φ z₂ = 0) :
    ∃ q : ℂ → ℂ, DifferentiableOn ℂ q (ball (0 : ℂ) 1) ∧
      (∀ z ∈ ball (0 : ℂ) 1, ‖q z‖ ≤ 1) ∧ (∀ z ∈ ball (0 : ℂ) 1,
        ((z - z₁) / (1 - conj z₁ * z)) * ((z - z₂) / (1 - conj z₂ * z)) * q z = φ z) := by
  let B₁ : ℂ → ℂ := fun z ↦ (z - z₁) / (1 - conj z₁ * z)
  let B₂ : ℂ → ℂ := fun z ↦ (z - z₂) / (1 - conj z₂ * z)
  let q₁ : ℂ → ℂ := fun z ↦ (1 - conj z₁ * z) * dslope φ z₁ z
  let q : ℂ → ℂ := fun z ↦ (1 - conj z₂ * z) * dslope q₁ z₂ z
  have hdenB : ∀ a ∈ ball (0 : ℂ) 1, ∀ z ∈ ball (0 : ℂ) 1, (1 : ℂ) - conj a * z ≠ 0 := by
    intro a ha z hz h0; have hnorm := congrArg norm (sub_eq_zero.mp h0)
    rw [norm_one, norm_mul, norm_conj] at hnorm
    linarith [mul_lt_mul'' (mem_ball_zero_iff.mp ha) (mem_ball_zero_iff.mp hz)
      (norm_nonneg a) (norm_nonneg z)]
  have hq₁_diff : DifferentiableOn ℂ q₁ (ball (0 : ℂ) 1) :=
    ((differentiableOn_const (1 : ℂ)).sub (differentiableOn_id.const_mul (conj z₁))).mul
      ((differentiableOn_dslope (isOpen_ball.mem_nhds hz₁)).mpr hφ)
  have hB₁q₁ : ∀ z ∈ ball (0 : ℂ) 1, B₁ z * q₁ z = φ z := fun z hz ↦ by
    dsimp only [B₁, q₁]; rw [← mul_assoc, div_mul_cancel₀ _ (hdenB z₁ hz₁ z hz),
      ← smul_eq_mul, sub_smul_dslope, hφz₁, sub_zero]
  have hq₁z₂ : q₁ z₂ = 0 := (mul_eq_zero.mp (hφz₂ ▸ hB₁q₁ z₂ hz₂)).resolve_left
    (div_ne_zero (sub_ne_zero.mpr (Ne.symm hne)) (hdenB z₁ hz₁ z₂ hz₂))
  have hq_diff : DifferentiableOn ℂ q (ball (0 : ℂ) 1) :=
    ((differentiableOn_const (1 : ℂ)).sub (differentiableOn_id.const_mul (conj z₂))).mul
      ((differentiableOn_dslope (isOpen_ball.mem_nhds hz₂)).mpr hq₁_diff)
  have hfac : ∀ z ∈ ball (0 : ℂ) 1, B₁ z * B₂ z * q z = φ z := fun z hz ↦ by
    have hB₂q : B₂ z * q z = q₁ z := by
      dsimp only [B₂, q]; rw [← mul_assoc, div_mul_cancel₀ _ (hdenB z₂ hz₂ z hz),
        ← smul_eq_mul, sub_smul_dslope, hq₁z₂, sub_zero]
    rw [mul_assoc, hB₂q, hB₁q₁ z hz]
  refine ⟨q, hq_diff, fun z hz ↦ ?_, hfac⟩
  have hz₁_lt := mem_ball_zero_iff.mp hz₁; have hz₂_lt := mem_ball_zero_iff.mp hz₂
  let b₁ : ℝ → ℝ := fun R ↦ (R - ‖z₁‖) / (1 - ‖z₁‖ * R)
  let b₂ : ℝ → ℝ := fun R ↦ (R - ‖z₂‖) / (1 - ‖z₂‖ * R)
  have hq_bound : ∀ᶠ R : ℝ in 𝓝[<] (1 : ℝ), ‖q z‖ ≤ 1 / (b₁ R * b₂ R) := by
    have hmax_lt := max_lt (mem_ball_zero_iff.mp hz) (max_lt hz₁_lt hz₂_lt)
    filter_upwards [nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds hmax_lt), self_mem_nhdsWithin]
      with R hR_gt hR_lt
    have hR_lt1 : R < 1 := mem_Iio.mp hR_lt
    have hz₁_R : ‖z₁‖ < R := ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hR_gt
    have hz₂_R : ‖z₂‖ < R := ((le_max_right _ _).trans (le_max_right _ _)).trans_lt hR_gt
    have hb₁_pos : 0 < b₁ R := div_pos (sub_pos.mpr hz₁_R) (by nlinarith [norm_nonneg z₁])
    have hb₂_pos : 0 < b₂ R := div_pos (sub_pos.mpr hz₂_R) (by nlinarith [norm_nonneg z₂])
    refine norm_le_of_forall_mem_frontier_norm_le isBounded_ball
      ⟨hq_diff.mono (ball_subset_ball hR_lt1.le), hq_diff.continuousOn.mono
        (closure_ball_subset_closedBall.trans (closedBall_subset_ball hR_lt1))⟩
      (fun u hu ↦ ?_) (subset_closure (mem_ball_zero_iff.mpr ((le_max_left _ _).trans_lt hR_gt)))
    have hu_norm : ‖u‖ = R := mem_sphere_zero_iff_norm.mp (frontier_ball_subset_sphere hu)
    have hu_1 : u ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr (hu_norm.trans_lt hR_lt1)
    rw [le_div_iff₀' (mul_pos hb₁_pos hb₂_pos)]
    calc b₁ R * b₂ R * ‖q u‖ ≤ ‖B₁ u‖ * ‖B₂ u‖ * ‖q u‖ := mul_le_mul_of_nonneg_right
          (mul_le_mul (blaschke_lower_bound_on_sphere hz₁_R hR_lt1 hu_norm)
            (blaschke_lower_bound_on_sphere hz₂_R hR_lt1 hu_norm) hb₂_pos.le
            (hb₁_pos.le.trans (blaschke_lower_bound_on_sphere hz₁_R hR_lt1 hu_norm)))
          (norm_nonneg _)
      _ = ‖φ u‖ := by rw [← norm_mul, ← norm_mul, hfac u hu_1]
      _ ≤ 1 := (hφ_norm u hu_1).le
  have htend_b : ∀ a : ℂ, ‖a‖ < 1 →
      Tendsto (fun R : ℝ ↦ (R - ‖a‖) / (1 - ‖a‖ * R)) (𝓝[<] (1 : ℝ)) (𝓝 1) := fun a ha ↦ by
    have ht : Tendsto (fun R : ℝ ↦ (R - ‖a‖) / (1 - ‖a‖ * R)) (𝓝 1)
        (𝓝 ((1 - ‖a‖) / (1 - ‖a‖ * 1))) := (tendsto_id.sub tendsto_const_nhds).div
      (tendsto_const_nhds.sub (tendsto_const_nhds.mul tendsto_id)) (by linarith)
    rw [mul_one, div_self (by linarith)] at ht; exact ht.mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto (by simpa only [one_div, mul_one, inv_one] using
    ((htend_b z₁ hz₁_lt).mul (htend_b z₂ hz₂_lt)).inv₀ (by norm_num)) hq_bound

private lemma landau_poly_contradiction {M r₀ r₁ r₂ a : ℝ}
    (hr₀_pos : 0 < r₀) (hr₀_lt : r₀ < 1) (hquad : r₀ ^ 2 - 2 * M * r₀ + 1 = 0)
    (hr₁_nn : 0 ≤ r₁) (hr₁_lt : r₁ < r₀) (hr₂_nn : 0 ≤ r₂) (hr₂_lt : r₂ < r₀)
    (ha_nn : 0 ≤ a) (ha_le : a ≤ 1)
    (hineq : (1 - r₁ ^ 2 * r₂ ^ 2 * a ^ 2) / M ≤
      (r₁ + r₂) * (1 - r₁ * r₂) * a + r₁ * r₂ * (1 - a ^ 2)) : False := by
  set s : ℝ := r₁ + r₂; set p : ℝ := r₁ * r₂
  have hp_nn : 0 ≤ p := mul_nonneg hr₁_nn hr₂_nn
  have ⟨hp_lt, h1_sub_p, h1_sub_r₀⟩ : p < r₀ ^ 2 ∧ 0 < 1 - p ∧ 0 < 1 - r₀ ^ 2 :=
    ⟨by nlinarith, by nlinarith, by nlinarith⟩
  have h1r₀ : 1 + r₀ ^ 2 ≠ 0 := by positivity
  have h1M : 1 / M = 2 * r₀ / (1 + r₀ ^ 2) := by
    field_simp [show M ≠ 0 by nlinarith, h1r₀]; linarith
  have hscaled : 2 * r₀ ^ 2 * (1 - p ^ 2 * a ^ 2) ≤
      (r₀ * s) * (1 - p) * (1 + r₀ ^ 2) * a + r₀ * p * (1 + r₀ ^ 2) * (1 - a ^ 2) := by
    have hmul := mul_le_mul_of_nonneg_left hineq (show 0 ≤ r₀ * (1 + r₀ ^ 2) by positivity)
    rw [show r₀ * (1 + r₀ ^ 2) * ((1 - r₁ ^ 2 * r₂ ^ 2 * a ^ 2) / M) =
      2 * r₀ ^ 2 * (1 - p ^ 2 * a ^ 2) by rw [div_eq_mul_one_div, h1M]; field_simp [h1r₀]; ring]
      at hmul
    linarith
  have hstep : 2 * r₀ ^ 2 * (1 - p ^ 2 * a ^ 2) ≤
      (r₀ ^ 2 + p) * (1 - p) * (1 + r₀ ^ 2) * a + r₀ * p * (1 + r₀ ^ 2) * (1 - a ^ 2) := by
    nlinarith [show r₀ * s < r₀ ^ 2 + p by nlinarith,
      show 0 ≤ (1 - p) * (1 + r₀ ^ 2) * a by positivity]
  have hid : 2 * r₀ ^ 2 * (1 - p ^ 2 * a ^ 2) -
      ((r₀ ^ 2 + p) * (1 - p) * (1 + r₀ ^ 2) * a + r₀ * p * (1 + r₀ ^ 2) * (1 - a ^ 2)) =
      (1 - r₀ ^ 2) * (r₀ ^ 2 - p) * (1 - p) + (1 - a) * ((1 + r₀ ^ 2) * (r₀ - p) ^ 2 +
        (1 - r₀ ^ 2) * p * (1 + r₀ ^ 2 - 2 * p) +
        r₀ * p * (1 - a) * (1 + r₀ ^ 2 - 2 * r₀ * p)) := by ring
  have h1a : 0 ≤ 1 - a := sub_nonneg.mpr ha_le
  have hpos1 : 0 < (1 - r₀ ^ 2) * (r₀ ^ 2 - p) * (1 - p) := by positivity
  have ht : 0 ≤ (1 + r₀ ^ 2) * (r₀ - p) ^ 2 + (1 - r₀ ^ 2) * p * (1 + r₀ ^ 2 - 2 * p) +
      r₀ * p * (1 - a) * (1 + r₀ ^ 2 - 2 * r₀ * p) :=
    add_nonneg (add_nonneg (by positivity) (mul_nonneg (mul_nonneg h1_sub_r₀.le hp_nn)
      (by nlinarith))) (mul_nonneg (by positivity) (by nlinarith))
  nlinarith

/-- **Landau's Univalence Theorem (1926)**: if `f : ℂ → ℂ` is holomorphic on `Metric.ball 0 1`
with `f 0 = 0`, `deriv f 0 = 1`, and `‖f z‖ < M` for all `z ∈ Metric.ball 0 1`, then `f` is
injective on `Metric.ball 0 (classicalLandauRadius M)`. -/
theorem injOn_ball_classicalLandauRadius {f : ℂ → ℂ} {M : ℝ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) (hf0 : f 0 = 0) (hdf0 : deriv f 0 = 1)
    (hbound : ∀ z ∈ ball (0 : ℂ) 1, ‖f z‖ < M) :
    Set.InjOn f (ball (0 : ℂ) (classicalLandauRadius M)) := by
  rcases (one_le_of_landau_hyp hf hf0 hdf0 hbound).eq_or_lt with rfl | hM
  · rw [show classicalLandauRadius 1 = 1 by simp [classicalLandauRadius_def]]
    exact Function.injective_id.injOn.congr (eqOn_id_of_landau_hyp_one hf hf0 hdf0 hbound).symm
  set r₀ : ℝ := classicalLandauRadius M
  have hr₀_pos := classicalLandauRadius_pos hM.le; have hr₀_lt := classicalLandauRadius_lt_one hM
  have hM_pos : 0 < M := by linarith
  have hMc_ne : (M : ℂ) ≠ 0 := ofReal_ne_zero.mpr hM_pos.ne'
  intro z₁ hz₁ z₂ hz₂ hfz; by_contra hne
  have hz₁_lt := mem_ball_zero_iff.mp hz₁; have hz₂_lt := mem_ball_zero_iff.mp hz₂
  have hz₁_1 := ball_subset_ball hr₀_lt.le hz₁; have hz₂_1 := ball_subset_ball hr₀_lt.le hz₂
  set w : ℂ := f z₁; have hw_lt : ‖w‖ < M := hbound z₁ hz₁_1
  let φ : ℂ → ℂ := fun z ↦ (M : ℂ) * (f z - w) / ((M : ℂ) ^ 2 - conj w * f z)
  have hφ_den : ∀ z ∈ ball (0 : ℂ) 1, (M : ℂ) ^ 2 - conj w * f z ≠ 0 := fun z hz h0 ↦ by
    have hnorm := congrArg norm (sub_eq_zero.mp h0)
    simp only [norm_pow, Complex.norm_real, Real.norm_of_nonneg hM_pos.le, norm_mul,
      norm_conj] at hnorm
    nlinarith [mul_lt_mul'' hw_lt (hbound z hz) (norm_nonneg w) (norm_nonneg (f z))]
  have hφ_norm : ∀ z ∈ ball (0 : ℂ) 1, ‖φ z‖ < 1 := fun z hz ↦ by
    have hid : ‖(M : ℂ) ^ 2 - conj w * f z‖ ^ 2 - ‖(M : ℂ) * (f z - w)‖ ^ 2 =
        (M ^ 2 - ‖w‖ ^ 2) * (M ^ 2 - ‖f z‖ ^ 2) := by
      rw [← normSq_eq_norm_sq, ← normSq_eq_norm_sq, ← normSq_eq_norm_sq, ← normSq_eq_norm_sq]
      simp only [normSq_apply, sub_re, sub_im, mul_re, mul_im, pow_two,
        conj_re, conj_im, ofReal_re, ofReal_im]; ring
    have hdiff : 0 < (M ^ 2 - ‖w‖ ^ 2) * (M ^ 2 - ‖f z‖ ^ 2) :=
      mul_pos (by nlinarith [norm_nonneg w]) (by nlinarith [hbound z hz, norm_nonneg (f z)])
    dsimp only [φ]; rw [norm_div, div_lt_one (norm_pos_iff.mpr (hφ_den z hz))]
    exact (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by linarith)
  have hφ_diff : DifferentiableOn ℂ φ (ball (0 : ℂ) 1) :=
    ((hf.sub (differentiableOn_const w)).const_mul (M : ℂ)).div
      ((differentiableOn_const ((M : ℂ) ^ 2)).sub (hf.const_mul (conj w))) hφ_den
  obtain ⟨q, hq_diff, hq_le, hfac⟩ :=
    blaschke_double_quotient hφ_diff hφ_norm hz₁_1 hz₂_1 hne (by simp [φ, w]) (by simp [φ, w, hfz])
  have hφ_deriv0 : deriv φ 0 = (((1 - (‖w‖ / M) ^ 2) / M : ℝ) : ℂ) := by
    have hf_at : HasDerivAt f 1 0 := hdf0 ▸
      (hf.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))).hasDerivAt
    have hq := ((hf_at.sub_const w).const_mul (M : ℂ)).fun_div
      ((hf_at.const_mul (conj w)).const_sub ((M : ℂ) ^ 2)) (hφ_den 0 (mem_ball_self zero_lt_one))
    rw [show φ = fun z ↦ (M : ℂ) * (f z - w) / ((M : ℂ) ^ 2 - conj w * f z) from rfl,
      hq.deriv, hf0]
    push_cast; field_simp [hMc_ne]; linear_combination -(M : ℂ) ^ 4 * (mul_conj' w)
  have hB_deriv0 : ∀ a : ℂ, HasDerivAt (fun z ↦ (z - a) / (1 - conj a * z))
      ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) 0 := fun a ↦ by
    convert ((hasDerivAt_id' (0 : ℂ)).sub_const a).fun_div
      (((hasDerivAt_id' (0 : ℂ)).const_mul (conj a)).const_sub 1) (by simp) using 1
    simp only [mul_zero, sub_zero, one_mul, zero_sub, neg_mul, sub_neg_eq_add, one_pow, div_one,
      ofReal_sub, ofReal_one, ofReal_pow]; linear_combination mul_conj' a
  have hφ_ev : φ =ᶠ[𝓝 (0 : ℂ)] fun z ↦
      ((z - z₁) / (1 - conj z₁ * z)) * ((z - z₂) / (1 - conj z₂ * z)) * q z :=
    Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))
      fun z hz ↦ (hfac z hz).symm
  have hderiv_eq : deriv φ 0 =
      (((1 - ‖z₁‖ ^ 2 : ℝ) : ℂ) * (-z₂) + (-z₁) * ((1 - ‖z₂‖ ^ 2 : ℝ) : ℂ)) * q 0 +
        (-z₁) * (-z₂) * deriv q 0 := by
    have hq0 :=
      (hq_diff.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))).hasDerivAt
    rw [hφ_ev.deriv_eq, (((hB_deriv0 z₁).fun_mul (hB_deriv0 z₂)).fun_mul hq0).deriv]
    simp only [zero_sub, mul_zero, sub_zero, div_one]
  have hw_eq : ‖w‖ / M = ‖z₁‖ * ‖z₂‖ * ‖q 0‖ := by
    have h0 := hfac 0 (mem_ball_self zero_lt_one)
    rw [show φ 0 = -w / (M : ℂ) by dsimp only [φ]; rw [hf0]; field_simp [hMc_ne]; ring] at h0
    simp only [zero_sub, mul_zero, sub_zero, div_one] at h0
    simpa only [norm_mul, norm_neg, norm_div, Complex.norm_real,
      Real.norm_of_nonneg hM_pos.le] using (congrArg norm h0).symm
  have hnorm_dφ0 : ‖deriv φ 0‖ = (1 - ‖z₁‖ ^ 2 * ‖z₂‖ ^ 2 * ‖q 0‖ ^ 2) / M := by
    have hwM : ‖w‖ / M < 1 := (div_lt_one hM_pos).mpr hw_lt
    rw [hφ_deriv0, Complex.norm_real, Real.norm_of_nonneg (div_nonneg
      (by nlinarith [div_nonneg (norm_nonneg w) hM_pos.le]) hM_pos.le), hw_eq]; ring
  have htri : ‖((1 - ‖z₁‖ ^ 2 : ℝ) : ℂ) * (-z₂) + (-z₁) * ((1 - ‖z₂‖ ^ 2 : ℝ) : ℂ)‖ ≤
      (1 - ‖z₁‖ ^ 2) * ‖z₂‖ + ‖z₁‖ * (1 - ‖z₂‖ ^ 2) := (norm_add_le _ _).trans_eq (by
    rw [norm_mul, norm_mul, norm_neg, norm_neg, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (by nlinarith [hz₁_lt.trans hr₀_lt, norm_nonneg z₁]),
      Real.norm_of_nonneg (by nlinarith [hz₂_lt.trans hr₀_lt, norm_nonneg z₂])])
  refine landau_poly_contradiction hr₀_pos hr₀_lt
    (classicalLandauRadius_sq_sub_two_mul_add_one hM.le) (norm_nonneg z₁) hz₁_lt (norm_nonneg z₂)
    hz₂_lt (norm_nonneg (q 0)) (hq_le 0 (mem_ball_self zero_lt_one)) ?_
  rw [← hnorm_dφ0, hderiv_eq]
  have h1 := (norm_add_le _ _).trans_eq (by simp only [norm_mul, norm_neg] :
    ‖(((1 - ‖z₁‖ ^ 2 : ℝ) : ℂ) * (-z₂) + (-z₁) * ((1 - ‖z₂‖ ^ 2 : ℝ) : ℂ)) * q 0‖ +
      ‖(-z₁) * (-z₂) * deriv q 0‖ =
    ‖((1 - ‖z₁‖ ^ 2 : ℝ) : ℂ) * (-z₂) + (-z₁) * ((1 - ‖z₂‖ ^ 2 : ℝ) : ℂ)‖ * ‖q 0‖ +
      ‖z₁‖ * ‖z₂‖ * ‖deriv q 0‖)
  have h2 := norm_deriv_zero_le_one_sub_sq_of_norm_le_one hq_diff hq_le
  nlinarith [mul_le_mul_of_nonneg_right htri (norm_nonneg (q 0)),
    mul_le_mul_of_nonneg_left h2 (mul_nonneg (norm_nonneg z₁) (norm_nonneg z₂))]

private lemma landau_sphere_lower_bound {f : ℂ → ℂ} {M : ℝ} (hM : 1 < M)
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) (hf0 : f 0 = 0) (hdf0 : deriv f 0 = 1)
    (hbound : ∀ z ∈ ball (0 : ℂ) 1, ‖f z‖ < M)
    {z : ℂ} (hz : z ∈ sphere (0 : ℂ) (classicalLandauRadius M)) :
    classicalLandauSchlichtRadius M ≤ ‖f z - f 0‖ := by
  set r₀ : ℝ := classicalLandauRadius M; set a : ℝ := 1 / M
  have hr₀_pos := classicalLandauRadius_pos hM.le; have hr₀_lt := classicalLandauRadius_lt_one hM
  have hM_pos : 0 < M := by linarith
  have ha_pos : 0 < a := div_pos one_pos hM_pos; have ha_lt : a < 1 := (div_lt_one hM_pos).mpr hM
  let g : ℂ → ℂ := fun w ↦ dslope f 0 w / (M : ℂ)
  have hg_diff : DifferentiableOn ℂ g (ball (0 : ℂ) 1) :=
    ((differentiableOn_dslope
      (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))).mpr hf).div_const _
  have hg_le : ∀ w ∈ ball (0 : ℂ) 1, ‖g w‖ ≤ 1 := fun w hw ↦ by
    dsimp only [g]
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hM_pos.le, div_le_one hM_pos]
    simpa only [div_one] using norm_dslope_le_div_of_mapsTo_ball hf
      (fun u hu ↦ by rw [hf0, mem_closedBall_zero_iff]; exact (hbound u hu).le) hw
  have hg0 : g 0 = (a : ℂ) := by dsimp only [g, a]; rw [dslope_same, hdf0]; push_cast; rfl
  have hg_maps := mapsTo_ball_of_norm_le_one_of_norm_zero_lt hg_diff hg_le
    (by rwa [hg0, Complex.norm_real, Real.norm_of_nonneg ha_pos.le])
  have hz_norm : ‖z‖ = r₀ := mem_sphere_zero_iff_norm.mp hz
  have hz_ball : z ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr (hz_norm.trans_lt hr₀_lt)
  have hsp :=
    TauCeti.pseudoHyperbolicExpr_map_le hg_diff hg_maps hz_ball (mem_ball_self zero_lt_one)
  rw [TauCeti.pseudoHyperbolicExpr_def, TauCeti.pseudoHyperbolicExpr_def] at hsp
  simp only [sub_zero, map_zero, zero_mul, div_one, hz_norm, hg0] at hsp
  have hden_pos : 0 < ‖(1 : ℂ) - conj (a : ℂ) * g z‖ := by
    have hrev := norm_sub_norm_le (1 : ℂ) (conj (a : ℂ) * g z)
    rw [norm_one, norm_mul, norm_conj, Complex.norm_real, Real.norm_of_nonneg ha_pos.le] at hrev
    nlinarith [mem_ball_zero_iff.mp (hg_maps hz_ball), norm_nonneg (g z)]
  rw [norm_div, div_le_iff₀ hden_pos] at hsp
  have hsq : ‖g z - (a : ℂ)‖ ^ 2 ≤ r₀ ^ 2 * ‖(1 : ℂ) - conj (a : ℂ) * g z‖ ^ 2 := by
    simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hsp 2
  have hquad_u : ((1 - a * r₀) * ‖g z‖ - (a - r₀)) * ((1 + a * r₀) * ‖g z‖ - (a + r₀)) ≤ 0 := by
    have hnorm1 : ‖g z - (a : ℂ)‖ ^ 2 = ‖g z‖ ^ 2 - 2 * a * (g z).re + a ^ 2 := by
      simp only [← normSq_eq_norm_sq, normSq_apply, sub_re, sub_im, ofReal_re, ofReal_im]; ring
    have hnorm2 : ‖(1 : ℂ) - conj (a : ℂ) * g z‖ ^ 2 =
        1 - 2 * a * (g z).re + a ^ 2 * ‖g z‖ ^ 2 := by
      simp only [← normSq_eq_norm_sq, normSq_apply, sub_re, sub_im, mul_re, mul_im,
        conj_ofReal, one_re, one_im, ofReal_re, ofReal_im]; ring
    rw [hnorm1, hnorm2] at hsq
    nlinarith [mul_le_mul_of_nonneg_left (re_le_norm (g z))
      (mul_nonneg (show 0 ≤ 2 * a by positivity) (by nlinarith : 0 ≤ 1 - r₀ ^ 2))]
  have hgz_ge : r₀ ≤ ‖g z‖ := by
    have har₀ : a - r₀ = r₀ * (1 - a * r₀) := by
      have := classicalLandauRadius_sq_sub_two_mul_add_one hM.le
      dsimp only [a]; field_simp [hM_pos.ne']; linarith
    by_contra hlt; push Not at hlt
    have h1 : (1 - a * r₀) * ‖g z‖ - (a - r₀) < 0 := by nlinarith [show 0 < 1 - a * r₀ by nlinarith]
    have h2 : (1 + a * r₀) * ‖g z‖ - (a + r₀) < 0 := by
      nlinarith [mul_lt_mul_of_pos_left hlt (show 0 < 1 + a * r₀ by positivity)]
    nlinarith
  have hz_ne : z ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hz_norm; linarith
  have hfz_eq : f z = (M : ℂ) * z * g z := by
    dsimp only [g]; rw [dslope_of_ne _ hz_ne, slope_def_field, hf0, sub_zero, sub_zero]
    field_simp [ofReal_ne_zero.mpr hM_pos.ne', hz_ne]
  rw [hf0, sub_zero, hfz_eq, norm_mul, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg hM_pos.le, hz_norm, classicalLandauSchlichtRadius_def]
  nlinarith [mul_le_mul_of_nonneg_left hgz_ge (show 0 ≤ M * r₀ by positivity)]

/-- **Landau's Covering Theorem (1926)**: `f '' ball 0 (classicalLandauRadius M)` contains
`ball 0 (classicalLandauSchlichtRadius M)`. -/
theorem ball_classicalLandauSchlichtRadius_subset_image {f : ℂ → ℂ} {M : ℝ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) (hf0 : f 0 = 0) (hdf0 : deriv f 0 = 1)
    (hbound : ∀ z ∈ ball (0 : ℂ) 1, ‖f z‖ < M) :
    ball (0 : ℂ) (classicalLandauSchlichtRadius M) ⊆
      f '' ball (0 : ℂ) (classicalLandauRadius M) := by
  rcases (one_le_of_landau_hyp hf hf0 hdf0 hbound).eq_or_lt with rfl | hM
  · simp only [classicalLandauSchlichtRadius_def, classicalLandauRadius_def]; norm_num
    exact fun z hz ↦ ⟨z, hz, eqOn_id_of_landau_hyp_one hf hf0 hdf0 hbound hz⟩
  simpa only [hf0] using ball_subset_image_ball_of_continuousOn_of_injOn
    (classicalLandauRadius_pos hM.le)
    (hf.continuousOn.mono (closedBall_subset_ball (classicalLandauRadius_lt_one hM)))
    (injOn_ball_classicalLandauRadius hf hf0 hdf0 hbound)
    (fun _ hz ↦ landau_sphere_lower_bound hM hf hf0 hdf0 hbound hz)

/-- **Landau's Schlicht-Disk Theorem (1926)**: `ball 0 (classicalLandauSchlichtRadius M)` is a
schlicht disk of `f`. -/
theorem isSchlichtDisk_classicalLandauSchlichtRadius {f : ℂ → ℂ} {M : ℝ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) (hf0 : f 0 = 0) (hdf0 : deriv f 0 = 1)
    (hbound : ∀ z ∈ ball (0 : ℂ) 1, ‖f z‖ < M) :
    IsSchlichtDisk f 0 (classicalLandauSchlichtRadius M) := by
  rcases (one_le_of_landau_hyp hf hf0 hdf0 hbound).eq_or_lt with rfl | hM
  · rw [show classicalLandauSchlichtRadius 1 = 1 by
      simp [classicalLandauSchlichtRadius_def, classicalLandauRadius_def]]
    exact isSchlichtDisk_id.congr_unitBall (eqOn_id_of_landau_hyp_one hf hf0 hdf0 hbound).symm
  simpa only [hf0] using isSchlichtDisk_of_continuousOn_of_injOn_subdisc
    (classicalLandauRadius_pos hM.le) (classicalLandauRadius_le_one hM.le)
    (classicalLandauSchlichtRadius_pos hM.le)
    (hf.continuousOn.mono (closedBall_subset_ball (classicalLandauRadius_lt_one hM)))
    (injOn_ball_classicalLandauRadius hf hf0 hdf0 hbound)
    (fun _ hz ↦ landau_sphere_lower_bound hM hf hf0 hdf0 hbound hz)

/-- For `1 < M`, `classicalLandauExtremal M` is holomorphic on `Metric.ball 0 1`. -/
theorem differentiableOn_classicalLandauExtremal {M : ℝ} (hM : 1 < M) :
    DifferentiableOn ℂ (classicalLandauExtremal M) (ball (0 : ℂ) 1) := by
  rw [classicalLandauExtremal_def]
  refine (differentiableOn_id.const_mul (M : ℂ)).mul
    (((differentiableOn_const (1 : ℂ)).sub (differentiableOn_id.const_mul (M : ℂ))).div
      ((differentiableOn_const (M : ℂ)).sub differentiableOn_id) fun z hz h0 ↦ ?_)
  have hnorm := congrArg norm (sub_eq_zero.mp h0).symm
  rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)] at hnorm
  linarith [mem_ball_zero_iff.mp hz]

/-- `classicalLandauExtremal M` vanishes at the origin. -/
theorem classicalLandauExtremal_zero (M : ℝ) : classicalLandauExtremal M 0 = 0 := by simp

/-- For `1 < M`, `deriv (classicalLandauExtremal M) 0 = 1`. -/
theorem deriv_classicalLandauExtremal_zero {M : ℝ} (hM : 1 < M) :
    deriv (classicalLandauExtremal M) 0 = 1 := by
  have hMc_ne : (M : ℂ) ≠ 0 := ofReal_ne_zero.mpr (by linarith)
  have hprod := ((hasDerivAt_id' (0 : ℂ)).const_mul (M : ℂ)).fun_mul
    ((((hasDerivAt_id' (0 : ℂ)).const_mul (M : ℂ)).const_sub 1).fun_div
      ((hasDerivAt_id' (0 : ℂ)).const_sub (M : ℂ)) (by simpa using hMc_ne))
  rw [classicalLandauExtremal_def, hprod.deriv]; field_simp [hMc_ne]; ring

/-- For `1 < M` and `z ∈ Metric.ball 0 1`, `‖classicalLandauExtremal M z‖ < M`. -/
theorem norm_classicalLandauExtremal_lt {M : ℝ} (hM : 1 < M) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ‖classicalLandauExtremal M z‖ < M := by
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz; have hM_pos : 0 < M := by linarith
  have hdiff : ‖(M : ℂ) - z‖ ^ 2 - ‖(1 : ℂ) - (M : ℂ) * z‖ ^ 2 = (M ^ 2 - 1) * (1 - ‖z‖ ^ 2) := by
    simp only [← normSq_eq_norm_sq, normSq_apply, sub_re, sub_im, mul_re, mul_im,
      ofReal_re, ofReal_im, one_re, one_im]; ring
  have hpos_diff : 0 < (M ^ 2 - 1) * (1 - ‖z‖ ^ 2) :=
    mul_pos (by nlinarith) (by nlinarith [norm_nonneg z])
  have hden_pos : 0 < ‖(M : ℂ) - z‖ := lt_of_le_of_ne (norm_nonneg _)
    (Ne.symm (sq_pos_iff.mp (by nlinarith [sq_nonneg ‖(1 : ℂ) - (M : ℂ) * z‖])))
  have hquot_lt : ‖(1 : ℂ) - (M : ℂ) * z‖ / ‖(M : ℂ) - z‖ < 1 :=
    (div_lt_one hden_pos).mpr ((sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by linarith))
  rw [classicalLandauExtremal_apply, norm_mul, norm_mul, norm_div, Complex.norm_real,
    Real.norm_of_nonneg hM_pos.le]
  nlinarith [(mul_le_mul_of_nonneg_left hquot_lt.le (norm_nonneg z)).trans_lt (by rwa [mul_one])]

/-- Sharpness of `classicalLandauRadius M`: for `1 < M` and `r > classicalLandauRadius M`,
`classicalLandauExtremal M` fails to be injective on `Metric.ball 0 r`. -/
theorem not_injOn_ball_classicalLandauExtremal_of_gt {M r : ℝ} (hM : 1 < M)
    (hr : classicalLandauRadius M < r) :
    ¬ Set.InjOn (classicalLandauExtremal M) (ball (0 : ℂ) r) := by
  intro hinj; set r₀ : ℝ := classicalLandauRadius M
  have hr₀_pos := classicalLandauRadius_pos hM.le; have hr₀_lt := classicalLandauRadius_lt_one hM
  have hquad := classicalLandauRadius_sq_sub_two_mul_add_one hM.le
  set ε : ℝ := min (r₀ / 2) (min ((r - r₀) / 2) ((1 - r₀) / 2))
  have hε_pos : 0 < ε := lt_min (half_pos hr₀_pos)
    (lt_min (half_pos (sub_pos.mpr hr)) (half_pos (sub_pos.mpr hr₀_lt)))
  have hε_r₀ : ε ≤ r₀ / 2 := min_le_left _ _
  have hε_r : ε ≤ (r - r₀) / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hε_1 : ε ≤ (1 - r₀) / 2 := (min_le_right _ _).trans (min_le_right _ _)
  set t₁ : ℝ := r₀ - ε; set t₂ : ℝ := (1 - M * t₁) / (M - t₁)
  have ⟨ht₁_pos, hMt₁_pos⟩ : 0 < t₁ ∧ 0 < M - t₁ := ⟨by linarith, by linarith⟩
  have ht₂_sub : t₂ - r₀ = (M - r₀) / (M - t₁) * (r₀ - t₁) := by
    dsimp only [t₂]; field_simp [hMt₁_pos.ne']; nlinarith
  have ht₂_gt_r₀ : r₀ < t₂ := by
    linarith [mul_pos (div_pos (by linarith : 0 < M - r₀) hMt₁_pos) (by linarith : 0 < r₀ - t₁)]
  have hfrac : (M - r₀) / (M - t₁) < 1 := (div_lt_one hMt₁_pos).mpr (by linarith)
  have hmem (x : ℝ) (hx0 : 0 < x) (hxr : x < r) : (x : ℂ) ∈ ball (0 : ℂ) r := by
    rwa [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hx0.le]
  have heq : classicalLandauExtremal M (t₁ : ℂ) = classicalLandauExtremal M (t₂ : ℂ) := by
    have hrel : 1 - M * (t₁ + t₂) + t₁ * t₂ = 0 := by
      dsimp only [t₂]; field_simp [hMt₁_pos.ne']; ring
    simp only [classicalLandauExtremal_apply]
    exact_mod_cast (show M * t₁ * ((1 - M * t₁) / (M - t₁)) =
        M * t₂ * ((1 - M * t₂) / (M - t₂)) by
      field_simp [show M - t₁ ≠ 0 by linarith, show M - t₂ ≠ 0 by nlinarith]
      linear_combination M * (t₁ - t₂) * hrel)
  linarith [ofReal_injective (hinj (hmem t₁ ht₁_pos (by linarith))
    (hmem t₂ (hr₀_pos.trans ht₂_gt_r₀) (by nlinarith)) heq)]

/-- Sharpness of `classicalLandauSchlichtRadius M`: for `1 < M`, the boundary value
`classicalLandauSchlichtRadius M` is not attained on `Metric.ball 0 (classicalLandauRadius M)`. -/
theorem classicalLandauSchlichtRadius_notMem_image_classicalLandauExtremal {M : ℝ} (hM : 1 < M) :
    ((classicalLandauSchlichtRadius M : ℝ) : ℂ) ∉
      classicalLandauExtremal M '' ball (0 : ℂ) (classicalLandauRadius M) := by
  rintro ⟨z, hz, heq⟩; set r₀ : ℝ := classicalLandauRadius M
  have hr₀_lt := classicalLandauRadius_lt_one hM; have hz_lt := mem_ball_zero_iff.mp hz
  have hM_pos : 0 < M := by linarith
  have hden : (M : ℂ) - z ≠ 0 := fun h0 ↦ by
    have := congrArg norm (sub_eq_zero.mp h0)
    rw [Complex.norm_real, Real.norm_of_nonneg hM_pos.le] at this; linarith
  rw [classicalLandauExtremal_apply, classicalLandauSchlichtRadius_def] at heq
  have hquad : (r₀ : ℂ) ^ 2 - 2 * (M : ℂ) * (r₀ : ℂ) + 1 = 0 := by
    exact_mod_cast classicalLandauRadius_sq_sub_two_mul_add_one hM.le
  push_cast at heq
  have hmul := congrArg (fun u ↦ u * ((M : ℂ) - z)) heq
  rw [mul_assoc, div_mul_cancel₀ _ hden] at hmul
  have hzr₀ : z = (r₀ : ℂ) := sub_eq_zero.mp (sq_eq_zero_iff.mp
    ((mul_eq_zero.mp (show (M : ℂ) ^ 2 * (z - (r₀ : ℂ)) ^ 2 = 0 by
      linear_combination -hmul + (M : ℂ) * z * hquad)).resolve_left
      (pow_ne_zero 2 (ofReal_ne_zero.mpr hM_pos.ne'))))
  rw [hzr₀, Complex.norm_real, Real.norm_of_nonneg (classicalLandauRadius_pos hM.le).le] at hz_lt
  exact lt_irrefl r₀ hz_lt

end ClassicalLandau

end Complex
