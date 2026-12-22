module

public import PaperLib.Topology.SurfaceMappingClass.PlanarAnnulus

import TauCeti.Analysis.Complex.PlaneSeparation.Inside
import TauCeti.Analysis.Complex.PlaneSeparation.LocalSeparation
import TauCeti.Topology.Homotopy.AmbientIsotopyConj

/-!
# Jordan-Disk Schoenflies, Crosscut Isotopy, and Planar Bigon Push

This module supplies the planar Jordan-disk and bigon-push geometry shared by the annulus mapping
class group theorem (`AnnulusIsotopy`) and the two-torus Dehn--Nielsen--Baer theorem (`TorusBaer`):

1. **Jordan-disk crosscut isotopy**:
   - `TauCeti.exists_ambientIsotopy_filledHull_crosscut_rel_boundary` transports
     `TauCeti.exists_ambientIsotopy_closedBall_crosscut_rel_boundary` to any planar Jordan disk.
2. **Two-path Schoenflies homeomorphism**:
   - `TauCeti.exists_homeomorph_complex_filledHull_of_two_paths` constructs a global plane
     homeomorphism `ℂ ≃ₜ ℂ` mapping `closedBall 0 1` onto `filledHull (range β ∪ range γ)` with
     the upper semicircle sent to `β` and the lower semicircle sent to `γ`.
3. **Planar Bigon-Push Theorem**:
   - `TauCeti.exists_ambientIsotopy_bigon_push` encloses a right-sided bigon bounded by an arc `β`
     (with straight non-vertical stubs near its endpoints on `re = x₀ - ε`) and the vertical
     segment on `re = x₀ - ε` inside a slightly larger Jordan disk `filledHull J ⊆ U`, and builds
     an ambient isotopy of `filledHull J` fixing `J` pointwise that pushes `β` strictly into
     `{z | x₀ - ε ≤ z.re ∧ z.re < x₀}`.
-/

public section

open Set Function Filter Metric Topology unitInterval Complex
open scoped Real

namespace TauCeti

/-! ### 1. Jordan-Disk Crosscut Isotopy and Basic Helpers -/

section JordanHelpers

/-- Homeomorphism from a compact space onto the range of a continuous injection into a `T2Space`. -/
noncomputable def homeoRangeOfCompact {D X : Type*} [TopologicalSpace D] [CompactSpace D]
    [TopologicalSpace X] [T2Space X] (ι : D → X) (hιc : Continuous ι) (hιi : Injective ι) :
    D ≃ₜ range ι :=
  Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofInjective ι hιi)
    (hιc.codRestrict (s := range ι) fun d ↦ ⟨d, rfl⟩)

/-- **Jordan-disk crosscut ambient isotopy relative to the boundary.** Transports
`TauCeti.exists_ambientIsotopy_closedBall_crosscut_rel_boundary` to any planar Jordan disk
`filledHull C`. -/
theorem exists_ambientIsotopy_filledHull_crosscut_rel_boundary {C : Set ℂ} (hC : IsJordanCurve C)
    {α β : I → ℂ} (hαc : Continuous α) (hαi : Injective α)
    (hβc : Continuous β) (hβi : Injective β)
    (h0 : α 0 = β 0) (h1 : α 1 = β 1)
    (hp : α 0 ∈ C) (hq : α 1 ∈ C)
    (hαint : α '' Ioo (0 : I) 1 ⊆ filledHull C \ C)
    (hβint : β '' Ioo (0 : I) 1 ⊆ filledHull C \ C) :
    ∃ Φ : AmbientIsotopy (filledHull C),
      (∀ s : I, ∀ u : filledHull C, (u : ℂ) ∈ C → Φ.toContinuousMap (s, u) = u) ∧
      (∀ t : I, ∀ ht : α t ∈ filledHull C, (Φ.finalHomeomorph ⟨α t, ht⟩ : ℂ) = β t) := by
  obtain ⟨E, hES, hEB, hED⟩ := hC.exists_homeomorph_image_sphere
  let eD : closedBall (0 : ℂ) 1 ≃ₜ filledHull C :=
    (E.image (closedBall (0 : ℂ) 1)).trans (Homeomorph.setCongr hED)
  have heD_coe (u : closedBall (0 : ℂ) 1) : (eD u : ℂ) = E u := rfl
  have hE_mem_S (z : ℂ) : E.symm z ∈ sphere (0 : ℂ) 1 ↔ z ∈ C := by
    rw [← hES]; exact ⟨fun h ↦ ⟨E.symm z, h, E.apply_symm_apply z⟩,
      by rintro ⟨u, hu, rfl⟩; simpa using hu⟩
  have hE_mem_B (z : ℂ) : E.symm z ∈ ball (0 : ℂ) 1 ↔ z ∈ filledHull C \ C := by
    rw [← hEB]; exact ⟨fun h ↦ ⟨E.symm z, h, E.apply_symm_apply z⟩,
      by rintro ⟨u, hu, rfl⟩; simpa using hu⟩
  obtain ⟨Ψ, hΨfix, hΨαβ⟩ := exists_ambientIsotopy_closedBall_crosscut_rel_boundary
    (E.symm.continuous.comp hαc) (E.symm.injective.comp hαi)
    (E.symm.continuous.comp hβc) (E.symm.injective.comp hβi)
    (congrArg E.symm h0) (congrArg E.symm h1)
    ((hE_mem_S _).mpr hp) ((hE_mem_S _).mpr hq)
    (fun w ⟨t, ht, htw⟩ ↦ htw ▸ (hE_mem_B _).mpr (hαint ⟨t, ht, rfl⟩))
    (fun w ⟨t, ht, htw⟩ ↦ htw ▸ (hE_mem_B _).mpr (hβint ⟨t, ht, rfl⟩))
  refine ⟨Ψ.transport eD, fun s u hu ↦ ?_, fun t ht ↦ ?_⟩
  · rw [AmbientIsotopy.transport_apply]
    have hEs : ((eD.symm u : closedBall (0 : ℂ) 1) : ℂ) ∈ sphere (0 : ℂ) 1 := by
      have : ((eD.symm u : closedBall (0 : ℂ) 1) : ℂ) = E.symm u := by
        apply E.injective; rw [E.apply_symm_apply, ← heD_coe, eD.apply_symm_apply]
      rw [this]; exact (hE_mem_S u).mpr hu
    rw [hΨfix s (eD.symm u) hEs, eD.apply_symm_apply]
  · have hmem : E.symm (α t) ∈ closedBall (0 : ℂ) 1 := by
      rw [← hED] at ht; rcases ht with ⟨u, hu, hEu⟩; simpa [← hEu] using hu
    have hsymm : eD.symm ⟨α t, ht⟩ = ⟨E.symm (α t), hmem⟩ := by
      apply eD.injective; apply Subtype.ext; rw [eD.apply_symm_apply, heD_coe, E.apply_symm_apply]
    rw [AmbientIsotopy.finalHomeomorph_transport]
    change (eD (Ψ.finalHomeomorph (eD.symm ⟨α t, ht⟩)) : ℂ) = β t
    rw [hsymm, heD_coe]
    have h2 : (Ψ.finalHomeomorph ⟨E.symm (α t), hmem⟩ : ℂ) = E.symm (β t) := hΨαβ t hmem
    rw [h2, E.apply_symm_apply]

/-- If a compact set `K ⊆ ℂ` lies in `{z | x₀ ≤ z.re}`, then so does `filledHull K`. -/
theorem filledHull_subset_re_ge {K : Set ℂ} (hK : IsCompact K) {x₀ : ℝ}
    (hge : ∀ z ∈ K, x₀ ≤ z.re) : ∀ z ∈ filledHull K, x₀ ≤ z.re := by
  intro z hz
  by_contra hlt; push Not at hlt
  let H : Set ℂ := {w : ℂ | w.re < x₀}
  have hH_pre : IsPreconnected H := by
    have hconv : Convex ℝ H := fun x hx y hy a b ha hb hab ↦ by
      change (a • x + b • y).re < x₀
      have hx' : x.re < x₀ := hx; have hy' : y.re < x₀ := hy
      simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]
      rcases eq_or_lt_of_le ha with rfl | hap
      · rw [zero_add] at hab; subst hab; linarith
      · have h1 := mul_lt_mul_of_pos_left hx' hap
        have h2 := mul_le_mul_of_nonneg_left hy'.le hb
        have h3 : a * x₀ + b * x₀ = x₀ := by rw [← add_mul, hab, one_mul]
        linarith
    exact hconv.isPreconnected
  have hH_cc : H ⊆ connectedComponentIn Kᶜ z :=
    hH_pre.subset_connectedComponentIn hlt fun w hw hwK ↦ not_le_of_gt hw (hge w hwK)
  have hH_unbdd : ¬ Bornology.IsBounded H := fun hbdd ↦ by
    obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hbdd
    let w : ℂ := ⟨min x₀ 0 - |C| - 1, 0⟩
    have hwH : w ∈ H := by
      change min x₀ 0 - |C| - 1 < x₀; linarith [min_le_left x₀ 0, abs_nonneg C]
    have hwn : ‖w‖ ≤ C := hC w hwH
    have hnorm : ‖w‖ = -(min x₀ 0 - |C| - 1) := by
      rw [Complex.norm_def, Complex.normSq_apply]
      have hneg : 0 ≤ -(min x₀ 0 - |C| - 1) := by linarith [min_le_right x₀ 0, abs_nonneg C]
      have hsq : (min x₀ 0 - |C| - 1) * (min x₀ 0 - |C| - 1) + 0 * 0 =
          (-(min x₀ 0 - |C| - 1)) ^ 2 := by ring
      dsimp only [w]; rw [hsq, Real.sqrt_sq hneg]
    linarith [le_abs_self C, min_le_right x₀ 0]
  exact hH_unbdd ((isBounded_filledHull.mpr hK.isBounded).subset
    (hH_cc.trans fun _ hw ↦ (mem_filledHull_iff_of_mem_connectedComponentIn hw).mpr hz))

/-- A global homeomorphism `E : ℂ ≃ₜ ℂ` preserves `filledHull` of any planar Jordan curve. -/
theorem homeomorph_image_filledHull_of_jordanCurve (E : ℂ ≃ₜ ℂ) {C : Set ℂ}
    (hC : IsJordanCurve C) : E '' filledHull C = filledHull (E '' C) := by
  have hEC : IsJordanCurve (E '' C) := hC.image_homeomorph E
  have hfront : frontier (E '' (filledHull C \ C)) = E '' C := by
    rw [← E.image_frontier, hC.frontier_filledHull_sdiff]
  have hopen : IsOpen (E '' (filledHull C \ C)) :=
    E.isOpenMap _ hC.isClosed.isOpen_filledHull_sdiff
  have hbdd : Bornology.IsBounded (E '' (filledHull C \ C)) :=
    (((Metric.isCompact_iff_isClosed_bounded.mpr
        ⟨hC.isClosed.isClosed_filledHull, isBounded_filledHull.mpr hC.isCompact.isBounded⟩).image
      E.continuous).isBounded.subset (image_mono sdiff_subset))
  have hins : E '' (filledHull C \ C) = filledHull (E '' C) \ (E '' C) := by
    have heq := (hfront.symm ▸ hEC).eq_filledHull_sdiff_of_isOpen_of_isBounded hopen hbdd
    rwa [hfront] at heq
  have h1 : filledHull C = (filledHull C \ C) ∪ C := (sdiff_union_of_subset subset_filledHull).symm
  have h2 : filledHull (E '' C) = (filledHull (E '' C) \ (E '' C)) ∪ (E '' C) :=
    (sdiff_union_of_subset subset_filledHull).symm
  rw [h1, image_union, hins, ← h2]

/-- If `K ⊆ E '' closedBall 0 ρ` for `0 < ρ` and `E : ℂ ≃ₜ ℂ`, then
`filledHull K ⊆ E '' closedBall 0 ρ`. -/
theorem filledHull_subset_image_closedBall_pos (E : ℂ ≃ₜ ℂ) {K : Set ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    (hK : K ⊆ E '' closedBall (0 : ℂ) ρ) : filledHull K ⊆ E '' closedBall (0 : ℂ) ρ := by
  have h1 : E '' closedBall (0 : ℂ) ρ = filledHull (E '' sphere (0 : ℂ) ρ) := by
    rw [← filledHull_sphere (0 : ℂ) hρ.le,
      homeomorph_image_filledHull_of_jordanCurve E (isJordanCurve_sphere 0 hρ)]
  rw [h1]; exact filledHull_filledHull (E '' sphere (0 : ℂ) ρ) ▸ filledHull_mono (h1 ▸ hK)

/-- First-hit lemma: for continuous `f : I → ℂ` and closed `K` with `f b ∈ K`, there exists a
smallest `t ∈ Icc a b` with `f t ∈ K`. -/
theorem exists_min_mem_of_isClosed {f : I → ℂ} (hf : Continuous f) {K : Set ℂ}
    (hK : IsClosed K) {a b : I} (hab : a ≤ b) (hb : f b ∈ K) :
    ∃ t ∈ Icc a b, f t ∈ K ∧ ∀ s ∈ Ico a t, f s ∉ K := by
  obtain ⟨t, htS, htmin⟩ := (isCompact_Icc.inter_right (hK.preimage hf)).exists_isMinOn
    ⟨b, ⟨hab, le_rfl⟩, hb⟩ continuous_id.continuousOn
  exact ⟨t, htS.1, htS.2, fun s hs hsK ↦
    not_le_of_gt hs.2 (htmin ⟨⟨hs.1, hs.2.le.trans htS.1.2⟩, hsK⟩)⟩

/-- Vertical-segment membership criterion: `⟨x, y⟩ ∈ segment ℝ ⟨x, a⟩ ⟨x, b⟩` for `a ≤ y ≤ b`. -/
private lemma mem_vertical_segment {x a b y : ℝ} (hab : a < b) (hlo : a ≤ y) (hhi : y ≤ b) :
    (⟨x, y⟩ : ℂ) ∈ segment ℝ (⟨x, a⟩ : ℂ) ⟨x, b⟩ := by
  rw [segment_eq_image]
  refine ⟨(y - a) / (b - a), ⟨div_nonneg (by linarith) (by linarith),
    (div_le_one (by linarith)).mpr (by linarith)⟩, Complex.ext ?_ ?_⟩
  · simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]; ring
  · simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero]; field_simp [(sub_pos.mpr hab).ne']; ring

end JordanHelpers

/-! ### 2. Two-Path Schoenflies Homeomorphism and Bigon Sub-Lemmas -/

section BigonSubLemmas

/-- Parametrization of the upper (`sgn = 1`) or lower (`sgn = -1`) unit semicircle by `I`. -/
private noncomputable def semicircleHomeo (sgn : ℝ) (hsgn : sgn = 1 ∨ sgn = -1) :
    I ≃ₜ {z : sphere (0 : ℂ) 1 | 0 ≤ sgn * (z : ℂ).im} where
  toFun s :=
    ⟨⟨Complex.exp ((sgn * (Real.pi * (1 - (s : ℝ))) : ℝ) * Complex.I), by
      rw [mem_sphere_zero_iff_norm, Complex.norm_exp_ofReal_mul_I]⟩, by
      change 0 ≤ sgn * (Complex.exp ((sgn * (Real.pi * (1 - (s : ℝ))) : ℝ) * Complex.I)).im
      rw [Complex.exp_ofReal_mul_I_im]
      have hsin : 0 ≤ Real.sin (Real.pi * (1 - (s : ℝ))) :=
        Real.sin_nonneg_of_nonneg_of_le_pi
          (mul_nonneg Real.pi_pos.le (sub_nonneg.mpr s.property.2))
          (mul_le_of_le_one_right Real.pi_pos.le (by linarith [s.property.1]))
      rcases hsgn with rfl | rfl <;> simp [hsin]⟩
  invFun z :=
    ⟨1 - Real.arccos (z.val : ℂ).re / Real.pi,
      sub_nonneg.mpr ((div_le_one Real.pi_pos).mpr (Real.arccos_le_pi _)),
      sub_le_self 1 (div_nonneg (Real.arccos_nonneg _) Real.pi_pos.le)⟩
  left_inv s := Subtype.ext <| by
    change 1 - Real.arccos
      (Complex.exp ((sgn * (Real.pi * (1 - (s : ℝ))) : ℝ) * Complex.I)).re / Real.pi = s
    rw [Complex.exp_ofReal_mul_I_re]
    have hcos : Real.cos (sgn * (Real.pi * (1 - (s : ℝ)))) =
        Real.cos (Real.pi * (1 - (s : ℝ))) := by rcases hsgn with rfl | rfl <;> simp
    rw [hcos, Real.arccos_cos (mul_nonneg Real.pi_pos.le (sub_nonneg.mpr s.property.2))
      (mul_le_of_le_one_right Real.pi_pos.le (by linarith [s.property.1])),
      mul_div_cancel_left₀ _ Real.pi_ne_zero]; ring
  right_inv z := Subtype.ext <| Subtype.ext <| by
    have hreI : (z.val : ℂ).re ∈ Icc (-1 : ℝ) 1 :=
      abs_le.mp ((Complex.abs_re_le_norm z.val).trans
          (mem_sphere_zero_iff_norm.mp z.val.property).le)
    have hsq : (z.val : ℂ).re ^ 2 + (z.val : ℂ).im ^ 2 = 1 := by
      have h1 : Complex.normSq (z.val : ℂ) = 1 := by
        rw [Complex.normSq_eq_norm_sq, mem_sphere_zero_iff_norm.mp z.val.property, one_pow]
      rw [Complex.normSq_apply] at h1; nlinarith
    refine Complex.ext ?_ ?_
    · change (Complex.exp ((sgn * (Real.pi * (1 - (1 - Real.arccos (z.val : ℂ).re / Real.pi))) : ℝ)
        * Complex.I)).re = (z.val : ℂ).re
      rw [sub_sub_cancel, mul_div_cancel₀ _ Real.pi_ne_zero, Complex.exp_ofReal_mul_I_re]
      rcases hsgn with rfl | rfl <;> simp [Real.cos_arccos hreI.1 hreI.2]
    · change (Complex.exp ((sgn * (Real.pi * (1 - (1 - Real.arccos (z.val : ℂ).re / Real.pi))) : ℝ)
        * Complex.I)).im = (z.val : ℂ).im
      rw [sub_sub_cancel, mul_div_cancel₀ _ Real.pi_ne_zero, Complex.exp_ofReal_mul_I_im]
      have hz2 : 0 ≤ sgn * (z.val : ℂ).im := z.property
      rcases hsgn with rfl | rfl
      · simp only [one_mul, Real.sin_arccos,
          show 1 - (z.val : ℂ).re ^ 2 = (z.val : ℂ).im ^ 2 by linarith]
        exact Real.sqrt_sq (by linarith)
      · simp only [neg_one_mul, Real.sin_neg, Real.sin_arccos,
          show 1 - (z.val : ℂ).re ^ 2 = (-(z.val : ℂ).im) ^ 2 by nlinarith]
        rw [Real.sqrt_sq (by linarith), neg_neg]
  continuous_toFun := Continuous.subtype_mk (Continuous.subtype_mk
    (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
      (continuous_const.mul (continuous_const.mul
        (continuous_const.sub continuous_subtypeVal)))).mul continuous_const)) _) _
  continuous_invFun := Continuous.subtype_mk (continuous_const.sub
    ((Real.continuous_arccos.comp (Complex.continuous_re.comp
      (continuous_subtypeVal.comp continuous_subtypeVal))).div_const _)) _

/-- **Two-path planar Schoenflies theorem.** Given two simple paths `β, γ : Path p₁ p₂` in `ℂ`
whose ranges meet only at `{p₁, p₂}`, `range β ∪ range γ` is a Jordan curve and there exists a
global plane homeomorphism `H : ℂ ≃ₜ ℂ` carrying `closedBall 0 1` onto
`filledHull (range β ∪ range γ)`, `ball 0 1` onto its interior, `exp (π (1 - s) i)` onto `β s`,
and `exp (-π (1 - s) i)` onto `γ s` for all `s : I`. -/
theorem exists_homeomorph_complex_filledHull_of_two_paths {p₁ p₂ : ℂ}
    (β γ : Path p₁ p₂) (hβi : Injective β) (hγi : Injective γ)
    (hinter : range β ∩ range γ = {p₁, p₂}) :
    IsJordanCurve (range β ∪ range γ) ∧
    ∃ H : ℂ ≃ₜ ℂ,
      H '' sphere (0 : ℂ) 1 = range β ∪ range γ ∧
      H '' ball (0 : ℂ) 1 = filledHull (range β ∪ range γ) \ (range β ∪ range γ) ∧
      H '' closedBall (0 : ℂ) 1 = filledHull (range β ∪ range γ) ∧
      (∀ s : I, H (Complex.exp ((Real.pi * (1 - (s : ℝ)) : ℝ) * Complex.I)) = β s) ∧
      (∀ s : I, H (Complex.exp ((-(Real.pi * (1 - (s : ℝ))) : ℝ) * Complex.I)) = γ s) := by
  let U_S : Set (sphere (0 : ℂ) 1) := {z | 0 ≤ (1 : ℝ) * (z : ℂ).im}
  let L_S : Set (sphere (0 : ℂ) 1) := {z | 0 ≤ (-1 : ℝ) * (z : ℂ).im}
  have hUS_cl : IsClosed U_S := isClosed_le continuous_const
    (continuous_const.mul (Complex.continuous_im.comp continuous_subtypeVal))
  have hLS_cl : IsClosed L_S := isClosed_le continuous_const
    (continuous_const.mul (Complex.continuous_im.comp continuous_subtypeVal))
  have hS_un : U_S ∪ L_S = univ := by
    ext z; simp only [U_S, L_S, mem_union, mem_ofPred_eq, mem_univ, iff_true, one_mul, neg_one_mul,
      Left.nonneg_neg_iff]; exact le_total _ _
  let toU := semicircleHomeo 1 (Or.inl rfl)
  let toL := semicircleHomeo (-1) (Or.inr rfl)
  let eβ : I ≃ₜ range β := homeoRangeOfCompact β β.continuous hβi
  let eγ : I ≃ₜ range γ := homeoRangeOfCompact γ γ.continuous hγi
  have hUL_inter (z : sphere (0 : ℂ) 1) (h1 : z ∈ U_S) (h2 : z ∈ L_S) :
      (z : ℂ) = -1 ∨ (z : ℂ) = 1 := by
    have him : (z : ℂ).im = 0 :=
      le_antisymm (by simpa [L_S] using h2) (by simpa [U_S] using h1)
    have hsq : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := by
      have hnorm : Complex.normSq (z : ℂ) = 1 := by
        rw [Complex.normSq_eq_norm_sq, mem_sphere_zero_iff_norm.mp z.property, one_pow]
      rw [Complex.normSq_apply] at hnorm; nlinarith
    rcases sq_eq_one_iff.mp (show (z : ℂ).re ^ 2 = 1 by nlinarith) with hre | hre
    · exact Or.inr (Complex.ext hre him)
    · exact Or.inl (Complex.ext (by simpa using hre) (by simpa using him))
  let ψGlued : ↥(U_S ∪ L_S) ≃ₜ ↥(range β ∪ range γ) :=
    homeomorphUnionOfClosed hUS_cl hLS_cl (isCompact_range β.continuous).isClosed
      (isCompact_range γ.continuous).isClosed (toU.symm.trans eβ) (toL.symm.trans eγ)
      (fun z h1 h2 ↦ by
        change β (toU.symm ⟨z, h1⟩) = γ (toL.symm ⟨z, h2⟩)
        rcases hUL_inter z h1 h2 with hz | hz
        · have h0 : 1 - Real.arccos (z : ℂ).re / Real.pi = 0 := by
            rw [hz, Complex.neg_re, Complex.one_re, Real.arccos_neg_one,
              div_self Real.pi_ne_zero, sub_self]
          rw [show toU.symm ⟨z, h1⟩ = 0 from Subtype.ext h0,
            show toL.symm ⟨z, h2⟩ = 0 from Subtype.ext h0, β.source, γ.source]
        · have h1' : 1 - Real.arccos (z : ℂ).re / Real.pi = 1 := by
            rw [hz, Complex.one_re, Real.arccos_one, zero_div, sub_zero]
          rw [show toU.symm ⟨z, h1⟩ = 1 from Subtype.ext h1',
            show toL.symm ⟨z, h2⟩ = 1 from Subtype.ext h1', β.target, γ.target])
      (fun z h1 hmem ↦ by
        have hpq : β (toU.symm ⟨z, h1⟩) ∈ ({p₁, p₂} : Set ℂ) :=
          hinter ▸ ⟨mem_range_self _, hmem⟩
        rcases hpq with h | h
        · have hz1 : (⟨z, h1⟩ : U_S) = toU 0 := by
            rw [← hβi (h.trans β.source.symm), toU.apply_symm_apply]
          have : (z : ℂ) = -1 := by
            simpa [toU, semicircleHomeo, Complex.exp_pi_mul_I] using
              congrArg (fun u : U_S ↦ (u.val : ℂ)) hz1
          change 0 ≤ (-1 : ℝ) * (z : ℂ).im; rw [this]; simp
        · have hz1 : (⟨z, h1⟩ : U_S) = toU 1 := by
            rw [← hβi (h.trans β.target.symm), toU.apply_symm_apply]
          have : (z : ℂ) = 1 := by
            simpa [toU, semicircleHomeo] using congrArg (fun u : U_S ↦ (u.val : ℂ)) hz1
          change 0 ≤ (-1 : ℝ) * (z : ℂ).im; rw [this]; simp)
      (fun z h2 hmem ↦ by
        have hpq : γ (toL.symm ⟨z, h2⟩) ∈ ({p₁, p₂} : Set ℂ) :=
          hinter ▸ ⟨hmem, mem_range_self _⟩
        rcases hpq with h | h
        · have hz1 : (⟨z, h2⟩ : L_S) = toL 0 := by
            rw [← hγi (h.trans γ.source.symm), toL.apply_symm_apply]
          have : (z : ℂ) = -1 := by
            simpa [toL, semicircleHomeo, Complex.exp_neg, Complex.exp_pi_mul_I] using
              congrArg (fun u : L_S ↦ (u.val : ℂ)) hz1
          change 0 ≤ (1 : ℝ) * (z : ℂ).im; rw [this]; simp
        · have hz1 : (⟨z, h2⟩ : L_S) = toL 1 := by
            rw [← hγi (h.trans γ.target.symm), toL.apply_symm_apply]
          have : (z : ℂ) = 1 := by
            simpa [toL, semicircleHomeo] using congrArg (fun u : L_S ↦ (u.val : ℂ)) hz1
          change 0 ≤ (1 : ℝ) * (z : ℂ).im; rw [this]; simp)
  let ψ : sphere (0 : ℂ) 1 ≃ₜ ↥(range β ∪ range γ) :=
    (Homeomorph.Set.univ _).symm.trans ((Homeomorph.setCongr hS_un.symm).trans ψGlued)
  have hJC : IsJordanCurve (range β ∪ range γ) :=
    isJordanCurve_iff.mpr ⟨ψ.symm.trans (sphereCircleHomeomorph 0 one_pos)⟩
  obtain ⟨H, hH_sph, hHS, hHB, hHD⟩ := exists_homeomorph_complex_filledHull_of_boundary hJC ψ
  refine ⟨hJC, H, hHS, hHB, hHD, fun s ↦ ?_, fun s ↦ ?_⟩
  · have hu : ((toU s).val : ℂ) = Complex.exp ((Real.pi * (1 - (s : ℝ)) : ℝ) * Complex.I) := by
      simp [toU, semicircleHomeo]
    rw [← hu, hH_sph]; change (ψGlued ⟨(toU s).val, Or.inl (toU s).property⟩ : ℂ) = β s
    rw [coe_homeomorphUnionOfClosed_left _ _ _ _ _ _ _ _ _ (toU s).property]
    change β (toU.symm (toU s)) = β s; rw [toU.symm_apply_apply]
  · have hl : ((toL s).val : ℂ) = Complex.exp ((-(Real.pi * (1 - (s : ℝ))) : ℝ) * Complex.I) := by
      simp [toL, semicircleHomeo]
    rw [← hl, hH_sph]; change (ψGlued ⟨(toL s).val, Or.inr (toL s).property⟩ : ℂ) = γ s
    rw [coe_homeomorphUnionOfClosed_right _ _ _ _ _ _ _ _ _ (toL s).property]
    change γ (toL.symm (toL s)) = γ s; rw [toL.symm_apply_apply]

/-- Unified exterior-wedge characterization near an endpoint `p` where a right-sided Jordan curve
`C ⊆ {re ≥ p.re}` agrees on `ball p r ∩ {re > p.re}` with `segment ℝ p q` (`p.re < q.re`,
`r ≤ ‖q - p‖`), and `q' = p + (0, -sgn * r / 2)` lies off `C`. -/
private lemma bigon_wedge_props {C : Set ℂ} (hJC : IsJordanCurve C)
    {p q : ℂ} {r sgn : ℝ} (hr : 0 < r) (hrq : r ≤ ‖q - p‖) (hq : p.re < q.re)
    (hsgn : sgn = 1 ∨ sgn = -1)
    (hC_ge : ∀ z ∈ C, p.re ≤ z.re)
    (hloc : ball p r ∩ C ∩ {z : ℂ | p.re < z.re} =
      ball p r ∩ segment ℝ p q ∩ {z : ℂ | p.re < z.re})
    (hq'_notC : (⟨p.re, p.im - sgn * (r / 2)⟩ : ℂ) ∉ C) :
    let q' : ℂ := ⟨p.re, p.im - sgn * (r / 2)⟩
    let W : Set ℂ := {z ∈ ball p r | p.re < z.re ∧ sgn * cross2 (q - p) (z - p) < 0}
    q' ∈ ball p r ∧
    (∀ w ∈ W, segment ℝ q' w ⊆ W ∪ {q'} ∧ Disjoint (segment ℝ q' w) C) ∧
    (W ∪ {q'} ⊆ (filledHull C)ᶜ) ∧
    (∀ z ∈ ball p r, p.re < z.re → z ∉ filledHull C → z ∈ W) := by
  let d : ℂ := q - p
  have hd_re : 0 < d.re := by simp [d]; linarith
  have hd_norm : 0 < ‖d‖ := norm_pos_iff.mpr fun h ↦ hd_re.ne' (by simp [h])
  have hsgn2 : sgn * sgn = 1 := by rcases hsgn with rfl | rfl <;> norm_num
  have hsgn_abs : |sgn| = 1 := by rcases hsgn with rfl | rfl <;> norm_num
  let q' : ℂ := ⟨p.re, p.im - sgn * (r / 2)⟩
  let W : Set ℂ := {z ∈ ball p r | p.re < z.re ∧ sgn * cross2 d (z - p) < 0}
  have hq'_ball : q' ∈ ball p r := by
    rw [mem_ball, Complex.dist_eq, show q' - p = ⟨0, -(sgn * (r / 2))⟩ from
      Complex.ext (by simp [q']) (by simp [q']), Complex.norm_def, Complex.normSq_apply]
    simp only [zero_mul, zero_add, Real.sqrt_mul_self_eq_abs, abs_neg, abs_mul, hsgn_abs, one_mul,
      abs_of_pos (half_pos hr)]; linarith
  have hseg_char : ∀ w ∈ ball p r, p.re < w.re → (w ∈ C ↔ cross2 d (w - p) = 0) := by
    intro w hwB hwre
    have hiff : w ∈ C ↔ w ∈ segment ℝ p q := by
      have h1 := Set.ext_iff.mp hloc w
      simp only [mem_inter_iff, mem_ofPred_eq, hwB, hwre, true_and, and_true] at h1; exact h1
    rw [hiff]; constructor
    · intro hwS; rw [segment_eq_image ℝ p q] at hwS; rcases hwS with ⟨t, -, rfl⟩
      simp only [cross2_def, d, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
        Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero, add_zero]; ring
    · intro hcr
      let t : ℝ := (w.re - p.re) / d.re
      have ht_pos : 0 < t := div_pos (sub_pos.mpr hwre) hd_re
      have hdiff : w - p = t • d := Complex.ext (by
        simp only [Complex.sub_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero, t]; exact (div_mul_cancel₀ _ hd_re.ne').symm) (by
        simp only [Complex.sub_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, add_zero, t]
        simp only [cross2_def, Complex.sub_re, Complex.sub_im] at hcr
        field_simp [hd_re.ne']; linarith)
      have ht_lt1 : t < 1 := by
        have hnw : ‖w - p‖ < r := by simpa [Complex.dist_eq] using mem_ball.mp hwB
        rw [hdiff, norm_smul, Real.norm_of_nonneg ht_pos.le] at hnw
        exact lt_of_mul_lt_mul_right (show t * ‖d‖ < 1 * ‖d‖ by linarith) hd_norm.le
      rw [segment_eq_image]
      refine ⟨t, ⟨ht_pos.le, ht_lt1.le⟩, ?_⟩
      have : (1 - t) • p + t • q = p + t • d := by
        simp only [d, Complex.real_smul]; apply Complex.ext <;> simp <;> ring
      dsimp only; rw [this, ← hdiff, add_sub_cancel]
  have hseg_W : ∀ w ∈ W, segment ℝ q' w ⊆ W ∪ {q'} ∧ Disjoint (segment ℝ q' w) C := by
    intro w hw
    have hsub : segment ℝ q' w ⊆ W ∪ {q'} := by
      rintro z ⟨a, b, ha, hb, hab, rfl⟩
      rcases eq_or_lt_of_le hb with rfl | hbpos
      · rw [add_zero] at hab; subst hab; simp
      · left
        have hzball : a • q' + b • w ∈ ball p r := (convex_ball p r) hq'_ball hw.1 ha hb hab
        have hzre : p.re < (a • q' + b • w).re := by
          simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
            Complex.ofReal_im, zero_mul, sub_zero, q']
          have h1 := mul_lt_mul_of_pos_left hw.2.1 hbpos
          have h2 : a * p.re + b * p.re = p.re := by rw [← add_mul, hab, one_mul]
          linarith
        have hlin : (a • q' + b • w) - p = a • (q' - p) + b • (w - p) := by
          calc (a • q' + b • w) - p = (a • q' + b • w) - (a + b) • p := by rw [hab, one_smul]
            _ = a • (q' - p) + b • (w - p) := by rw [add_smul, smul_sub, smul_sub]; abel
        have hq'cr : sgn * cross2 d (q' - p) < 0 := by
          have : sgn * cross2 d (q' - p) = -(sgn * sgn) * d.re * (r / 2) := by
            simp only [cross2_def, Complex.sub_re, Complex.sub_im, q']; ring
          rw [this, hsgn2]; nlinarith
        have hzcr : sgn * cross2 d ((a • q' + b • w) - p) < 0 := by
          rw [hlin]
          have hcr_add : sgn * cross2 d (a • (q' - p) + b • (w - p)) =
              a * (sgn * cross2 d (q' - p)) + b * (sgn * cross2 d (w - p)) := by
            simp only [cross2_def, Complex.add_re, Complex.add_im, Complex.real_smul,
              Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
              sub_zero, add_zero]; ring
          rw [hcr_add]; nlinarith [hw.2.2]
        exact ⟨hzball, hzre, hzcr⟩
    refine ⟨hsub, disjoint_left.mpr fun z hzS hzC ↦ ?_⟩
    rcases hsub hzS with hzW | rfl
    · have h0 := (hseg_char z hzW.1 hzW.2.1).mp hzC
      have := hzW.2.2; rw [h0, mul_zero] at this; exact lt_irrefl 0 this
    · exact hq'_notC hzC
  have hB_ge : ∀ z ∈ filledHull C, p.re ≤ z.re := filledHull_subset_re_ge hJC.isCompact hC_ge
  have hq'_out : q' ∉ filledHull C := by
    let qL : ℂ := ⟨p.re - 1, q'.im⟩
    have hsegL : segment ℝ qL q' ⊆ Cᶜ := by
      rintro z ⟨a, b, ha, hb, hab, rfl⟩ hzC
      have hre_eq : (a • qL + b • q').re = p.re - a := by
        simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero, qL, q']
        calc a * (p.re - 1) + b * p.re = (a + b) * p.re - a := by ring
          _ = p.re - a := by rw [hab, one_mul]
      have ha0 : a = 0 := by linarith [hC_ge _ hzC]
      subst ha0; rw [zero_add] at hab; subst hab
      simp only [zero_smul, one_smul, zero_add] at hzC; exact hq'_notC hzC
    have hcc := (convex_segment qL q').isPreconnected.subset_connectedComponentIn
      (right_mem_segment ℝ qL q') hsegL (left_mem_segment ℝ qL q')
    intro hqB
    have hqL_out : qL ∉ filledHull C := fun h ↦ by linarith [hB_ge _ h]
    exact hqL_out ((mem_filledHull_iff_of_mem_connectedComponentIn hcc).mpr hqB)
  have hW_out : W ∪ {q'} ⊆ (filledHull C)ᶜ := by
    rintro w (hw | rfl) hwB
    · have hcc := (convex_segment q' w).isPreconnected.subset_connectedComponentIn
        (right_mem_segment ℝ q' w) (subset_compl_iff_disjoint_right.mpr (hseg_W w hw).2)
        (left_mem_segment ℝ q' w)
      exact hq'_out ((mem_filledHull_iff_of_mem_connectedComponentIn hcc).mpr hwB)
    · exact hq'_out hwB
  -- Local-line separation at `m = p + (r / (2 * ‖d‖)) • d`.
  let s₀ : ℝ := r / (2 * ‖d‖)
  have hs₀_pos : 0 < s₀ := div_pos hr (by positivity)
  let m : ℂ := p + s₀ • d
  have hm_ball : m ∈ ball p r := by
    rw [mem_ball, Complex.dist_eq, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs₀_pos.le]
    have hmul : s₀ * ‖d‖ = r / 2 := by dsimp only [s₀]; field_simp [hd_norm.ne']
    linarith
  have hm_re : p.re < m.re := by
    simp only [m, Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]; nlinarith
  let rm : ℝ := min (r - ‖m - p‖) (m.re - p.re) / 2
  have hrm_pos : 0 < rm := half_pos (lt_min
    (sub_pos.mpr (by simpa [Complex.dist_eq] using mem_ball.mp hm_ball)) (sub_pos.mpr hm_re))
  have hBm_sub : ball m rm ⊆ ball p r ∩ {w : ℂ | p.re < w.re} := fun w hw ↦ by
    have hdw : ‖w - m‖ < rm := by simpa [Complex.dist_eq] using mem_ball.mp hw
    have hrm1 : rm ≤ (r - ‖m - p‖) / 2 :=
      div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
    have hrm2 : rm ≤ (m.re - p.re) / 2 :=
      div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
    refine ⟨?_, ?_⟩
    · rw [mem_ball, Complex.dist_eq]
      calc ‖w - p‖ = ‖(w - m) + (m - p)‖ := by rw [sub_add_sub_cancel]
        _ ≤ ‖w - m‖ + ‖m - p‖ := norm_add_le _ _
        _ < r := by linarith
    · change p.re < w.re
      have habs := abs_le.mp ((Complex.abs_re_le_norm (w - m)).trans hdw.le)
      simp only [Complex.sub_re] at habs; linarith [habs.1]
  let v : ℂ := (sgn : ℂ) * starRingEnd ℂ d
  have hv_im (w : ℂ) : (v * (w - m)).im = sgn * cross2 d (w - p) := by
    have hmp : cross2 d (m - p) = 0 := by
      simp only [m, add_sub_cancel_left, cross2_def, Complex.real_smul, Complex.mul_re,
        Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]; ring
    have hsplit : cross2 d (w - m) = cross2 d (w - p) - cross2 d (m - p) := by
      simp only [cross2_def, Complex.sub_re, Complex.sub_im]; ring
    rw [← sub_zero (cross2 d (w - p)), ← hmp, ← hsplit]
    simp only [v, cross2_def, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.conj_re, Complex.conj_im, Complex.sub_re, Complex.sub_im]; ring
  have hline : ∀ w ∈ ball m rm, w ∈ C ↔ (v * (w - m)).im = 0 := fun w hw ↦ by
    have ⟨hwB, hwre⟩ := hBm_sub hw
    rw [hseg_char w hwB hwre, hv_im w, mul_eq_zero]; rcases hsgn with rfl | rfl <;> norm_num
  let t₀ : ℝ := rm / (2 * ‖d‖)
  have ht₀_pos : 0 < t₀ := div_pos hrm_pos (by positivity)
  let step : ℂ := ((sgn * t₀ : ℝ) : ℂ) * (Complex.I * d)
  have hstep_norm : ‖step‖ = rm / 2 := by
    simp only [step, norm_mul, Complex.norm_real, Complex.norm_I, one_mul, Real.norm_eq_abs,
      hsgn_abs, abs_of_pos ht₀_pos]
    dsimp only [t₀]; field_simp [hd_norm.ne']
  let a : ℂ := m + step; let b : ℂ := m - step
  have ha_ball : a ∈ ball m rm := by
    rw [mem_ball, Complex.dist_eq, add_sub_cancel_left, hstep_norm]; linarith
  have hb_ball : b ∈ ball m rm := by
    rw [mem_ball, Complex.dist_eq, sub_sub_cancel_left, norm_neg, hstep_norm]; linarith
  have ha_im : 0 < (v * (a - m)).im := by
    rw [hv_im a]
    have hcr : cross2 d (a - p) = sgn * t₀ * (d.re ^ 2 + d.im ^ 2) := by
      have hap : a - p = s₀ • d + step := by simp [a, m]; ring
      rw [hap]; simp only [cross2_def, step, Complex.add_re, Complex.add_im, Complex.real_smul,
        Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
        Complex.I_im, zero_mul, one_mul, sub_zero, zero_sub, add_zero]; ring
    rw [hcr, show sgn * (sgn * t₀ * (d.re ^ 2 + d.im ^ 2)) =
      (sgn * sgn) * (t₀ * (d.re ^ 2 + d.im ^ 2)) by ring, hsgn2, one_mul]
    exact mul_pos ht₀_pos (by nlinarith)
  have hb_im : (v * (b - m)).im < 0 := by
    rw [hv_im b]
    have hcr : cross2 d (b - p) = -(sgn * t₀ * (d.re ^ 2 + d.im ^ 2)) := by
      have hbp : b - p = s₀ • d - step := by simp [b, m]; ring
      rw [hbp]; simp only [cross2_def, step, Complex.sub_re, Complex.sub_im, Complex.real_smul,
        Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
        Complex.I_im, zero_mul, one_mul, sub_zero, zero_sub, add_zero]; ring
    rw [hcr, show sgn * -(sgn * t₀ * (d.re ^ 2 + d.im ^ 2)) =
      -((sgn * sgn) * (t₀ * (d.re ^ 2 + d.im ^ 2))) by ring, hsgn2, one_mul]
    exact neg_neg_of_pos (mul_pos ht₀_pos (by nlinarith))
  have ha_in : a ∈ filledHull C :=
    (hJC.mem_filledHull_iff_notMem_filledHull_of_locally_eq_line hline ha_ball hb_ball
      ha_im hb_im).mpr (hW_out (Or.inl ⟨(hBm_sub hb_ball).1, (hBm_sub hb_ball).2, hv_im b ▸ hb_im⟩))
  refine ⟨hq'_ball, hseg_W, hW_out, fun z hzB hzre hznB ↦ ⟨hzB, hzre, ?_⟩⟩
  by_contra hge; push Not at hge
  rcases eq_or_lt_of_le hge with hzero | hpos
  · exact hznB (subset_filledHull ((hseg_char z hzB hzre).mpr
      (by rcases hsgn with rfl | rfl <;> linarith)))
  · have hseg_sub : segment ℝ z a ⊆ Cᶜ := by
      rintro w ⟨u, t, hu, ht, hut, rfl⟩ hwC
      have hwB : u • z + t • a ∈ ball p r := (convex_ball p r) hzB (hBm_sub ha_ball).1 hu ht hut
      have hwre : p.re < (u • z + t • a).re := by
        have hare : p.re < a.re := (hBm_sub ha_ball).2
        simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero]
        rcases eq_or_lt_of_le hu with rfl | hupos
        · rw [zero_add] at hut; subst hut; linarith
        · have h1 := mul_lt_mul_of_pos_left hzre hupos
          have h2 := mul_le_mul_of_nonneg_left hare.le ht
          have h3 : u * p.re + t * p.re = p.re := by rw [← add_mul, hut, one_mul]
          linarith
      have hlin : (u • z + t • a) - p = u • (z - p) + t • (a - p) := by
        calc (u • z + t • a) - p = (u • z + t • a) - (u + t) • p := by rw [hut, one_smul]
          _ = u • (z - p) + t • (a - p) := by rw [add_smul, smul_sub, smul_sub]; abel
      have hwcr : cross2 d ((u • z + t • a) - p) = 0 := (hseg_char _ hwB hwre).mp hwC
      have hcr_add : sgn * cross2 d ((u • z + t • a) - p) =
          u * (sgn * cross2 d (z - p)) + t * (sgn * cross2 d (a - p)) := by
        rw [hlin]; simp only [cross2_def, Complex.add_re, Complex.add_im, Complex.real_smul,
          Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
          sub_zero, add_zero]; ring
      rw [hwcr, mul_zero] at hcr_add
      have ha_pos : 0 < sgn * cross2 d (a - p) := hv_im a ▸ ha_im
      rcases eq_or_lt_of_le hu with rfl | hupos
      · rw [zero_add] at hut; subst hut; linarith
      · nlinarith
    have hcc := (convex_segment z a).isPreconnected.subset_connectedComponentIn
      (right_mem_segment ℝ z a) hseg_sub (left_mem_segment ℝ z a)
    exact hznB ((mem_filledHull_iff_of_mem_connectedComponentIn hcc).mpr ha_in)

/-- Replacement-arc helper: given `H : ℂ ≃ₜ ℂ` sending the lower semicircle onto
`complexSegmentPath p₁ p₂` inside `{re < x₀}`, produces a simple path `γ : Path p₁ p₂` inside
`H '' ball 0 1` with `re < x₀`. -/
private lemma exists_left_replacement_path {x₀ ε y₁ y₂ : ℝ} (hε : 0 < ε) (H : ℂ ≃ₜ ℂ)
    (hH_lower : ∀ s : I,
      H (Complex.exp ((-(Real.pi * (1 - (s : ℝ))) : ℝ) * Complex.I)) =
        complexSegmentPath (⟨x₀ - ε, y₁⟩ : ℂ) ⟨x₀ - ε, y₂⟩ s) :
    ∃ γ : Path (⟨x₀ - ε, y₁⟩ : ℂ) ⟨x₀ - ε, y₂⟩,
      Injective γ ∧ γ '' Ioo (0 : I) 1 ⊆ H '' ball (0 : ℂ) 1 ∧ ∀ s : I, (γ s).re < x₀ := by
  let p₁ : ℂ := ⟨x₀ - ε, y₁⟩; let p₂ : ℂ := ⟨x₀ - ε, y₂⟩
  let K_L : Set ℂ := {z : ℂ | z ∈ sphere (0 : ℂ) 1 ∧ z.im ≤ 0}
  have hKL_cpt : IsCompact K_L :=
    (isCompact_sphere (0 : ℂ) 1).inter_right (isClosed_le Complex.continuous_im continuous_const)
  obtain ⟨δL, hδL_pos, hδL_sub⟩ := hKL_cpt.exists_thickening_subset_open
    (isOpen_lt (Complex.continuous_re.comp H.continuous) continuous_const)
    (fun z ⟨hzS, hzim⟩ ↦ by
      have hreI : z.re ∈ Icc (-1 : ℝ) 1 :=
        abs_le.mp ((Complex.abs_re_le_norm z).trans (mem_sphere_zero_iff_norm.mp hzS).le)
      let s : I := ⟨1 - Real.arccos z.re / Real.pi,
        sub_nonneg.mpr ((div_le_one Real.pi_pos).mpr (Real.arccos_le_pi _)),
        sub_le_self 1 (div_nonneg (Real.arccos_nonneg _) Real.pi_pos.le)⟩
      have hz_eq : Complex.exp ((-(Real.pi * (1 - (s : ℝ))) : ℝ) * Complex.I) = z := by
        have hsq : z.re ^ 2 + z.im ^ 2 = 1 := by
          have h1 : Complex.normSq z = 1 := by
            rw [Complex.normSq_eq_norm_sq, mem_sphere_zero_iff_norm.mp hzS, one_pow]
          rw [Complex.normSq_apply] at h1; nlinarith
        refine Complex.ext ?_ ?_
        · rw [Complex.exp_ofReal_mul_I_re, Real.cos_neg]; dsimp only [s]
          rw [sub_sub_cancel, mul_div_cancel₀ _ Real.pi_ne_zero, Real.cos_arccos hreI.1 hreI.2]
        · rw [Complex.exp_ofReal_mul_I_im, Real.sin_neg]; dsimp only [s]
          rw [sub_sub_cancel, mul_div_cancel₀ _ Real.pi_ne_zero, Real.sin_arccos,
            show 1 - z.re ^ 2 = (-z.im) ^ 2 by nlinarith,
            Real.sqrt_sq (neg_nonneg.mpr hzim), neg_neg]
      change (H z).re < x₀
      rw [← hz_eq, hH_lower s, complexSegmentPath_apply]
      have hseg_re : (((1 - (s : ℝ)) • p₁ + (s : ℝ) • p₂) : ℂ).re = x₀ - ε := by
        simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero, p₁, p₂]; ring
      rw [hseg_re]; linarith)
  let cL : ℝ := min (δL / 2) (1 / 2)
  have hcL_pos : 0 < cL := lt_min (half_pos hδL_pos) (by norm_num)
  have hcL_lt1 : cL < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  let ζ : I → ℂ := fun s ↦
    (Real.cos (Real.pi * (1 - (s : ℝ))) : ℂ) +
      ((-(1 - cL) * Real.sin (Real.pi * (1 - (s : ℝ))) : ℝ) : ℂ) * Complex.I
  have hζ_cont : Continuous ζ := by fun_prop
  have hζ_re (s : I) : (ζ s).re = Real.cos (Real.pi * (1 - (s : ℝ))) := by
    simp only [ζ, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]
  have hζ_im (s : I) : (ζ s).im = -(1 - cL) * Real.sin (Real.pi * (1 - (s : ℝ))) := by
    simp only [ζ, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_re, Complex.I_im, mul_one, zero_mul, add_zero, zero_add]
  have hζ_inj : Injective ζ := fun s₁ s₂ h ↦ by
    have hre := congrArg Complex.re h; rw [hζ_re, hζ_re] at hre
    have heq := Real.injOn_cos
      ⟨mul_nonneg Real.pi_pos.le (sub_nonneg.mpr s₁.property.2),
       mul_le_of_le_one_right Real.pi_pos.le (by linarith [s₁.property.1])⟩
      ⟨mul_nonneg Real.pi_pos.le (sub_nonneg.mpr s₂.property.2),
       mul_le_of_le_one_right Real.pi_pos.le (by linarith [s₂.property.1])⟩ hre
    have := mul_left_cancel₀ Real.pi_ne_zero heq; exact Subtype.ext (by linarith)
  have hH_neg1 : H (-1) = p₁ := by
    have h0 := hH_lower 0
    have hexp : Complex.exp ((-(Real.pi * (1 - ((0 : I) : ℝ))) : ℝ) * Complex.I) = -1 := by
      simp only [Set.Icc.coe_zero, sub_zero, mul_one,
        show ((-(Real.pi) : ℝ) : ℂ) * Complex.I = -(Real.pi * Complex.I) by push_cast; ring,
        Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
    rw [hexp, (complexSegmentPath _ _).source] at h0; exact h0
  have hH_one : H 1 = p₂ := by
    have h1 := hH_lower 1
    have hexp : Complex.exp ((-(Real.pi * (1 - ((1 : I) : ℝ))) : ℝ) * Complex.I) = 1 := by simp
    rw [hexp, (complexSegmentPath _ _).target] at h1; exact h1
  let γ : Path p₁ p₂ :=
    { toFun := fun s ↦ H (ζ s)
      continuous_toFun := H.continuous.comp hζ_cont
      source' := by
        rw [show ζ 0 = -1 from Complex.ext (by simp [hζ_re]) (by simp [hζ_im]), hH_neg1]
      target' := by
        rw [show ζ 1 = 1 from Complex.ext (by simp [hζ_re]) (by simp [hζ_im]), hH_one] }
  refine ⟨γ, H.injective.comp hζ_inj, ?_, fun s ↦ ?_⟩
  · rintro _ ⟨s, hs, rfl⟩
    have hs0 : (0 : ℝ) < (s : ℝ) := hs.1; have hs1 : (s : ℝ) < 1 := hs.2
    refine ⟨ζ s, mem_ball_zero_iff.mpr ?_, rfl⟩
    have hsin : 0 < Real.sin (Real.pi * (1 - (s : ℝ))) :=
      Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos (sub_pos.mpr hs1))
        (by nlinarith [Real.pi_pos])
    have hsq : ‖ζ s‖ ^ 2 < 1 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hζ_re, hζ_im]
      have hcs := Real.cos_sq_add_sin_sq (Real.pi * (1 - (s : ℝ)))
      have hcL_sq : (1 - cL) ^ 2 < 1 := by nlinarith
      nlinarith [sq_pos_of_pos hsin]
    nlinarith [norm_nonneg (ζ s)]
  · apply hδL_sub; rw [mem_thickening_iff]
    let w : ℂ := ⟨Real.cos (Real.pi * (1 - (s : ℝ))), -Real.sin (Real.pi * (1 - (s : ℝ)))⟩
    have hwS : w ∈ sphere (0 : ℂ) 1 := by
      rw [mem_sphere_zero_iff_norm]
      have hsq : ‖w‖ ^ 2 = 1 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; dsimp only [w]
        linarith [Real.cos_sq_add_sin_sq (Real.pi * (1 - (s : ℝ)))]
      nlinarith [norm_nonneg w]
    have hwim : w.im ≤ 0 := neg_nonpos.mpr (Real.sin_nonneg_of_nonneg_of_le_pi
      (mul_nonneg Real.pi_pos.le (sub_nonneg.mpr s.property.2))
      (mul_le_of_le_one_right Real.pi_pos.le (by linarith [s.property.1])))
    refine ⟨w, ⟨hwS, hwim⟩, ?_⟩
    rw [Complex.dist_eq, show ζ s - w = ⟨0, cL * Real.sin (Real.pi * (1 - (s : ℝ)))⟩ from
      Complex.ext (by simp [hζ_re, w]) (by simp [hζ_im, w]; ring), Complex.norm_def,
      Complex.normSq_apply]
    simp only [zero_mul, zero_add, Real.sqrt_mul_self_eq_abs, abs_mul, abs_of_pos hcL_pos]
    have hsin_le : |Real.sin (Real.pi * (1 - (s : ℝ)))| ≤ 1 := Real.abs_sin_le_one _
    have hcL_le : cL ≤ δL / 2 := min_le_left _ _
    nlinarith

/-- Outer-arc shortcut helper: joins `q₁'` to `q₂'` via `segment ℝ q₁' (A 0)`, `A`, and
`segment ℝ (A 1) q₂'` to produce a simple path `τ : Path q₁' q₂'` whose interior lies in
`{re > x₀ - ε}`. -/
private lemma exists_outer_shortcut_path {x₀ ε : ℝ} {q₁' q₂' : ℂ} (A : I → ℂ)
    (hAc : Continuous A) (hAi : Injective A)
    (hq₁'_re : q₁'.re = x₀ - ε) (hq₂'_re : q₂'.re = x₀ - ε)
    (hA_re : ∀ t : I, x₀ - ε < (A t).re)
    (hseg1_re : ∀ z ∈ segment ℝ q₁' (A 0), z = q₁' ∨ x₀ - ε < z.re)
    (hseg2_re : ∀ z ∈ segment ℝ (A 1) q₂', z = q₂' ∨ x₀ - ε < z.re)
    (hdisj12 : Disjoint (segment ℝ q₁' (A 0)) (segment ℝ (A 1) q₂')) :
    ∃ τ : Path q₁' q₂', Injective τ ∧
      range τ ⊆ segment ℝ q₁' (A 0) ∪ range A ∪ segment ℝ (A 1) q₂' ∧
      ∀ t ∈ Ioo (0 : I) 1, x₀ - ε < (τ t).re := by
  have hq1_ne : q₁' ≠ A 0 := fun h ↦ by linarith [hA_re 0, h ▸ hq₁'_re]
  have hq2_ne : A 1 ≠ q₂' := fun h ↦ by linarith [hA_re 1, h ▸ hq₂'_re]
  obtain ⟨u₁, -, hu₁_hit, hu₁_min⟩ :=
    exists_min_mem_of_isClosed (complexSegmentPath q₁' (A 0)).continuous
    (isCompact_range hAc).isClosed (zero_le_one : (0 : I) ≤ 1)
    (by rw [(complexSegmentPath q₁' (A 0)).target]; exact mem_range_self 0)
  rcases hu₁_hit with ⟨t₁, ht₁⟩
  have hu₁_pos : 0 < u₁ := by
    rcases eq_or_lt_of_le u₁.property.1 with h0 | h0
    · exfalso; have : u₁ = 0 :=
      Subtype.ext h0.symm; rw [this, (complexSegmentPath _ _).source] at ht₁
      linarith [hA_re t₁, ht₁ ▸ hq₁'_re]
    · exact h0
  obtain ⟨t₂, ht₂_Icc, ht₂_hit, ht₂_min⟩ := exists_min_mem_of_isClosed hAc
    (range_segmentPath (A 1) q₂' ▸
      isCompact_range (complexSegmentPath (A 1) q₂').continuous).isClosed
    (t₁.property.2 : t₁ ≤ 1) (left_mem_segment ℝ (A 1) q₂')
  rw [← range_segmentPath (A 1) q₂'] at ht₂_hit
  rcases ht₂_hit with ⟨u₂, hu₂⟩
  have hu₂_lt1 : u₂ < 1 := by
    rcases eq_or_lt_of_le u₂.property.2 with h1 | h1
    · exfalso; have : u₂ = 1 := Subtype.ext h1; rw [this, (complexSegmentPath _ _).target] at hu₂
      linarith [hA_re t₂, hu₂ ▸ hq₂'_re]
    · exact h1
  have ht₁_lt_t₂ : t₁ < t₂ := by
    rcases eq_or_lt_of_le ht₂_Icc.1 with heq | hlt
    · exfalso
      have h1 : A t₁ ∈ segment ℝ q₁' (A 0) :=
        ht₁ ▸ range_segmentPath q₁' (A 0) ▸ mem_range_self u₁
      have h2 : A t₁ ∈ segment ℝ (A 1) q₂' :=
        heq ▸ hu₂ ▸ range_segmentPath (A 1) q₂' ▸ mem_range_self u₂
      exact disjoint_left.mp hdisj12 h1 h2
    · exact hlt
  let τ₁ : Path q₁' (A t₁) :=
    { toFun := fun s ↦ complexSegmentPath q₁' (A 0) ⟨(s : ℝ) * (u₁ : ℝ),
        mul_nonneg s.property.1 u₁.property.1,
            (mul_le_of_le_one_left u₁.property.1 s.property.2).trans u₁.property.2⟩
      continuous_toFun := (complexSegmentPath q₁' (A 0)).continuous.comp
        (Continuous.subtype_mk (continuous_subtypeVal.mul continuous_const) _)
      source' := by
        have h0 : (⟨((0 : I) : ℝ) * (u₁ : ℝ), mul_nonneg (0 : I).property.1 u₁.property.1,
            (mul_le_of_le_one_left u₁.property.1 (0 : I).property.2).trans u₁.property.2⟩ : I) =
                0 :=
          Subtype.ext (zero_mul _)
        rw [h0, (complexSegmentPath q₁' (A 0)).source]
      target' := by
        have h1 : (⟨((1 : I) : ℝ) * (u₁ : ℝ), mul_nonneg (1 : I).property.1 u₁.property.1,
            (mul_le_of_le_one_left u₁.property.1 (1 : I).property.2).trans u₁.property.2⟩ : I) =
                u₁ :=
          Subtype.ext (one_mul _)
        rw [h1, ht₁.symm] }
  let τ₂ : Path (A t₁) (A t₂) :=
    { toFun := fun s ↦ A ⟨(1 - (s : ℝ)) * (t₁ : ℝ) + (s : ℝ) * (t₂ : ℝ),
        by nlinarith [s.property.1, s.property.2, t₁.property.1, t₂.property.1],
        by nlinarith [s.property.1, s.property.2, t₁.property.2, t₂.property.2]⟩
      continuous_toFun := hAc.comp (Continuous.subtype_mk
        (((continuous_const.sub continuous_subtypeVal).mul continuous_const).add
          (continuous_subtypeVal.mul continuous_const)) _)
      source' := by congr 1; apply Subtype.ext; simp
      target' := by congr 1; apply Subtype.ext; simp }
  let τ₃ : Path (A t₂) q₂' :=
    { toFun := fun s ↦ complexSegmentPath (A 1) q₂' ⟨(1 - (s : ℝ)) * (u₂ : ℝ) + (s : ℝ),
        by nlinarith [s.property.1, s.property.2, u₂.property.1], by nlinarith [s.property.1,
            s.property.2, u₂.property.2]⟩
      continuous_toFun := (complexSegmentPath (A 1) q₂').continuous.comp
        (Continuous.subtype_mk (((continuous_const.sub continuous_subtypeVal).mul
          continuous_const).add continuous_subtypeVal) _)
      source' := by
        have h0 : (⟨(1 - ((0 : I) : ℝ)) * (u₂ : ℝ) + (0 : I),
            by nlinarith [(0 : I).property.1, (0 : I).property.2, u₂.property.1],
            by nlinarith [(0 : I).property.1, (0 : I).property.2, u₂.property.2]⟩ : I) = u₂ :=
                Subtype.ext (by simp)
        rw [h0, hu₂]
      target' := by
        have h1 : (⟨(1 - ((1 : I) : ℝ)) * (u₂ : ℝ) + (1 : I),
            by nlinarith [(1 : I).property.1, (1 : I).property.2, u₂.property.1],
            by nlinarith [(1 : I).property.1, (1 : I).property.2, u₂.property.2]⟩ : I) = 1 :=
                Subtype.ext (by simp)
        rw [h1, (complexSegmentPath (A 1) q₂').target] }
  have hτ₁_inj : Injective τ₁ := fun s a h ↦ Subtype.ext <|
    mul_right_cancel₀ (show (u₁ : ℝ) ≠ 0 from ne_of_gt hu₁_pos)
      (congrArg Subtype.val (injective_segmentPath hq1_ne h))
  have hτ₂_inj : Injective τ₂ := fun s a h ↦ by
    have hv := congrArg Subtype.val (hAi h); have hlt : (t₁ : ℝ) < (t₂ : ℝ) := ht₁_lt_t₂
    exact Subtype.ext (by nlinarith)
  have hτ₃_inj : Injective τ₃ := fun s a h ↦ by
    have hv := congrArg Subtype.val (injective_segmentPath hq2_ne h)
    have hlt : (u₂ : ℝ) < 1 := hu₂_lt1
    exact Subtype.ext (by nlinarith)
  have hτ₂₃_inter : range τ₂ ∩ range τ₃ = {A t₂} := by
    refine Subset.antisymm ?_ (by
      rintro z hz; rw [mem_singleton_iff.mp hz]; exact ⟨τ₂.target_mem_range, τ₃.source_mem_range⟩)
    rintro z ⟨⟨s, rfl⟩, ⟨a, ha⟩⟩
    let t : I := ⟨(1 - (s : ℝ)) * (t₁ : ℝ) + (s : ℝ) * (t₂ : ℝ),
      by nlinarith [s.property.1, s.property.2, t₁.property.1, t₂.property.1], by nlinarith
          [s.property.1, s.property.2, t₁.property.2, t₂.property.2]⟩
    have hlt12 : (t₁ : ℝ) < (t₂ : ℝ) := ht₁_lt_t₂
    have ht_ge : t₁ ≤ t := by
      change (t₁ : ℝ) ≤ (1 - (s : ℝ)) * (t₁ : ℝ) + (s : ℝ) * (t₂ : ℝ)
      have : (1 - (s : ℝ)) * (t₁ : ℝ) + (s : ℝ) * (t₂ : ℝ) =
          (t₁ : ℝ) + (s : ℝ) * ((t₂ : ℝ) - t₁) := by ring
      rw [this]; nlinarith [s.property.1]
    have ht_le : t ≤ t₂ := by
      change (1 - (s : ℝ)) * (t₁ : ℝ) + (s : ℝ) * (t₂ : ℝ) ≤ (t₂ : ℝ)
      have : (1 - (s : ℝ)) * (t₁ : ℝ) + (s : ℝ) * (t₂ : ℝ) =
          (t₂ : ℝ) - (1 - (s : ℝ)) * ((t₂ : ℝ) - t₁) := by ring
      rw [this]; nlinarith [s.property.2]
    rcases eq_or_lt_of_le ht_le with heq | hlt
    · simp only [mem_singleton_iff]; change A t = A t₂; rw [heq]
    · exact absurd (range_segmentPath (A 1) q₂' ▸ ⟨_, ha⟩) (ht₂_min t ⟨ht_ge, hlt⟩)
  have hτ₁_inter_τ₂ : range τ₁ ∩ range τ₂ = {A t₁} := by
    refine Subset.antisymm ?_ (by
      rintro z hz; rw [mem_singleton_iff.mp hz]; exact ⟨τ₁.target_mem_range, τ₂.source_mem_range⟩)
    rintro z ⟨⟨s, rfl⟩, ⟨a, ha⟩⟩
    rcases eq_or_lt_of_le s.property.2 with hs1 | hs1
    · have : s = 1 := Subtype.ext hs1; simp [this, τ₁.target]
    · let u : I := ⟨(s : ℝ) * (u₁ : ℝ), mul_nonneg s.property.1 u₁.property.1,
        (mul_le_of_le_one_left u₁.property.1 s.property.2).trans u₁.property.2⟩
      have hu1p : (0 : ℝ) < (u₁ : ℝ) := hu₁_pos
      have hu_lt : u < u₁ := by change (s : ℝ) * (u₁ : ℝ) < (u₁ : ℝ); nlinarith
      exact absurd ⟨_, ha⟩ (hu₁_min u ⟨u.property.1, hu_lt⟩)
  have hτ₁_disj_τ₃ : Disjoint (range τ₁) (range τ₃) :=
    hdisj12.mono (fun _ ⟨_, hs⟩ ↦ hs ▸ range_segmentPath q₁' (A 0) ▸ mem_range_self _)
      (fun _ ⟨_, hs⟩ ↦ hs ▸ range_segmentPath (A 1) q₂' ▸ mem_range_self _)
  let τ : Path q₁' q₂' := τ₁.trans (τ₂.trans τ₃)
  have hτ_inj : Injective τ := injective_path_trans_of_inter_singleton hτ₁_inj
    (injective_path_trans_of_inter_singleton hτ₂_inj hτ₃_inj hτ₂₃_inter)
    (by rw [Path.trans_range, inter_union_distrib_left, hτ₁_inter_τ₂, hτ₁_disj_τ₃.inter_eq,
      union_empty])
  have hτ_sub : range τ ⊆ segment ℝ q₁' (A 0) ∪ range A ∪ segment ℝ (A 1) q₂' := by
    rw [show range τ = range τ₁ ∪ range τ₂ ∪ range τ₃ by
      simp only [τ, Path.trans_range, union_assoc]]
    refine union_subset (union_subset ?_ ?_) ?_
    · rintro _ ⟨s, rfl⟩; exact Or.inl (Or.inl (range_segmentPath q₁' (A 0) ▸ mem_range_self _))
    · rintro _ ⟨s, rfl⟩; exact Or.inl (Or.inr (mem_range_self _))
    · rintro _ ⟨s, rfl⟩; exact Or.inr (range_segmentPath (A 1) q₂' ▸ mem_range_self _)
  refine ⟨τ, hτ_inj, hτ_sub, fun t ht ↦ ?_⟩
  rcases hτ_sub (mem_range_self t) with (h1 | ⟨s, hs⟩) | h2
  · exact (hseg1_re _ h1).resolve_left (fun hq ↦ ht.1.ne' (hτ_inj (hq.trans τ.source.symm)))
  · rw [← hs]; exact hA_re s
  · exact (hseg2_re _ h2).resolve_left (fun hq ↦ ht.2.ne (hτ_inj (hq.trans τ.target.symm)))

end BigonSubLemmas

/-! ### 3. Planar Bigon-Push Theorem -/

section BigonPush

/-- **Planar Bigon-Push Theorem.** Let `x₀ : ℝ`, `0 < ε`, and `p₁ = (x₀ - ε, y₁)`,
`p₂ = (x₀ - ε, y₂)` with `y₁ < y₂`. Suppose `β : Path p₁ p₂` is an injective path lying strictly
in `{re > x₀ - ε}` on `Ioo 0 1` whose initial and terminal segments coincide near `p₁, p₂` with
straight rays `segment ℝ p₁ q₁` and `segment ℝ q₂ p₂` into `{re > x₀ - ε}`, and let `U ⊆ ℂ` be
an open neighborhood of the bigon `filledHull (range β ∪ segment ℝ p₁ p₂)`. Then there exist a
planar Jordan curve `J ⊆ U`, a simple path `γ : Path p₁ p₂`, and an ambient isotopy
`Φ : AmbientIsotopy (filledHull J)` such that:
- `filledHull J ⊆ U ∩ {z | x₀ - ε ≤ z.re}`,
- `p₁ ∈ J`, `p₂ ∈ J`, and `β '' Ioo 0 1 ⊆ filledHull J \ J`,
- `Φ` fixes `J` pointwise at all times and carries `β` onto `γ` at time `1`,
- `γ` lies strictly to the left of `{re = x₀}`: `∀ t, x₀ - ε ≤ (γ t).re ∧ (γ t).re < x₀`. -/
theorem exists_ambientIsotopy_bigon_push {x₀ ε y₁ y₂ : ℝ} (hε : 0 < ε) (hy : y₁ < y₂)
    (β : Path (⟨x₀ - ε, y₁⟩ : ℂ) ⟨x₀ - ε, y₂⟩) (hβi : Injective β)
    (hβright : ∀ t ∈ Ioo (0 : I) 1, x₀ - ε < (β t).re)
    {q₁ q₂ : ℂ} {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hq₁ : x₀ - ε < q₁.re) (hq₂ : x₀ - ε < q₂.re)
    (hloc₁ : ball (⟨x₀ - ε, y₁⟩ : ℂ) r₁ ∩ range β =
      ball (⟨x₀ - ε, y₁⟩ : ℂ) r₁ ∩ segment ℝ (⟨x₀ - ε, y₁⟩ : ℂ) q₁)
    (hloc₂ : ball (⟨x₀ - ε, y₂⟩ : ℂ) r₂ ∩ range β =
      ball (⟨x₀ - ε, y₂⟩ : ℂ) r₂ ∩ segment ℝ (⟨x₀ - ε, y₂⟩ : ℂ) q₂)
    {U : Set ℂ} (hU : IsOpen U)
    (hBU : filledHull (range β ∪ segment ℝ (⟨x₀ - ε, y₁⟩ : ℂ) ⟨x₀ - ε, y₂⟩) ⊆ U) :
    ∃ (J : Set ℂ) (_ : IsJordanCurve J) (γ : Path (⟨x₀ - ε, y₁⟩ : ℂ) ⟨x₀ - ε, y₂⟩)
      (Φ : AmbientIsotopy (filledHull J)),
      filledHull J ⊆ U ∧
      (∀ z ∈ filledHull J, x₀ - ε ≤ z.re) ∧
      (⟨x₀ - ε, y₁⟩ : ℂ) ∈ J ∧ (⟨x₀ - ε, y₂⟩ : ℂ) ∈ J ∧
      (range β ⊆ filledHull J) ∧
      (β '' Ioo (0 : I) 1 ⊆ filledHull J \ J) ∧
      Injective γ ∧
      (∀ s : I, ∀ u : filledHull J, (u : ℂ) ∈ J → Φ.toContinuousMap (s, u) = u) ∧
      (∀ t : I, ∀ ht : β t ∈ filledHull J, (Φ.finalHomeomorph ⟨β t, ht⟩ : ℂ) = γ t) ∧
      (∀ t : I, x₀ - ε ≤ (γ t).re ∧ (γ t).re < x₀) := by
  let p₁ : ℂ := ⟨x₀ - ε, y₁⟩; let p₂ : ℂ := ⟨x₀ - ε, y₂⟩
  have hp₁₂ : p₁ ≠ p₂ := fun h ↦ hy.ne (congrArg Complex.im h)
  let V : Set ℂ := segment ℝ p₁ p₂
  let C : Set ℂ := range β ∪ V
  let B : Set ℂ := filledHull C
  have hV_re : ∀ z ∈ V, z.re = x₀ - ε := by
    rintro z ⟨a, b, -, -, hab, rfl⟩
    simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, p₁, p₂]
    calc a * (x₀ - ε) + b * (x₀ - ε) = (a + b) * (x₀ - ε) := by ring
      _ = x₀ - ε := by rw [hab, one_mul]
  have hV_im : ∀ z ∈ V, y₁ ≤ z.im ∧ z.im ≤ y₂ := by
    rintro z ⟨a, b, ha, hb, hab, rfl⟩
    simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero, p₁, p₂]
    have h1 : y₁ = a * y₁ + b * y₁ := by rw [← add_mul, hab, one_mul]
    have h2 : y₂ = a * y₂ + b * y₂ := by rw [← add_mul, hab, one_mul]
    exact ⟨by nlinarith, by nlinarith⟩
  have hβV_inter : range β ∩ range (complexSegmentPath p₁ p₂) = {p₁, p₂} := by
    rw [range_segmentPath]
    refine Subset.antisymm ?_ ?_
    · rintro z ⟨⟨t, rfl⟩, hzV⟩
      rcases eq_or_lt_of_le t.property.1 with ht0 | ht0
      · left; have : t = 0 := Subtype.ext ht0.symm; rw [this, β.source]
      · rcases eq_or_lt_of_le t.property.2 with ht1 | ht1
        · right; simp [show t = 1 from Subtype.ext ht1, β.target, p₂]
        · exfalso; linarith [hβright t ⟨ht0, ht1⟩, hV_re _ hzV]
    · rintro z (rfl | rfl)
      · exact ⟨β.source_mem_range, left_mem_segment ℝ p₁ p₂⟩
      · exact ⟨β.target_mem_range, right_mem_segment ℝ p₁ p₂⟩
  have hC_eq : C = range β ∪ range (complexSegmentPath p₁ p₂) := by rw [range_segmentPath]
  obtain ⟨hJC', H, hHS, hHB, hHD, hH_upper, hH_lower⟩ :=
    exists_homeomorph_complex_filledHull_of_two_paths β (complexSegmentPath p₁ p₂) hβi
      (injective_segmentPath hp₁₂) hβV_inter
  rw [← hC_eq] at hJC' hHS hHB hHD
  have hC_ge : ∀ z ∈ C, x₀ - ε ≤ z.re := by
    rintro z (⟨t, rfl⟩ | hzV)
    · rcases eq_or_lt_of_le t.property.1 with ht0 | ht0
      · have : t = 0 := Subtype.ext ht0.symm; rw [this, β.source]
      · rcases eq_or_lt_of_le t.property.2 with ht1 | ht1
        · have : t = 1 := Subtype.ext ht1; rw [this, β.target]
        · exact (hβright t ⟨ht0, ht1⟩).le
    · exact (hV_re z hzV).ge
  have hB_ge : ∀ z ∈ B, x₀ - ε ≤ z.re := filledHull_subset_re_ge hJC'.isCompact hC_ge
  have hH_neg1 : H (-1) = p₁ := by
    have h0 := hH_upper 0; simp only [Set.Icc.coe_zero, sub_zero, mul_one,
      Complex.exp_pi_mul_I, β.source] at h0; exact h0
  have hH_one : H 1 = p₂ := by
    have h1 := hH_upper 1; simp only [Set.Icc.coe_one, sub_self, mul_zero,
      Complex.ofReal_zero, zero_mul, Complex.exp_zero, β.target] at h1; exact h1
  -- Find `ρ > 1` with `H '' closedBall 0 ρ ⊆ U`.
  obtain ⟨δρ, hδρ_pos, hthick⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_thickening_subset_open
    (hU.preimage H.continuous) (fun z hz ↦ hBU (hHD ▸ ⟨z, hz, rfl⟩))
  let ρ : ℝ := 1 + δρ / 2
  have hρ_gt : 1 < ρ := by dsimp only [ρ]; linarith
  have hHρ_sub : H '' closedBall (0 : ℂ) ρ ⊆ U := by
    rintro _ ⟨z, hz, rfl⟩; refine hthick (mem_thickening_iff.mpr ?_)
    by_cases h1 : ‖z‖ ≤ 1
    · exact ⟨z, mem_closedBall_zero_iff.mpr h1, by simpa using hδρ_pos⟩
    · push Not at h1; let u : ℂ := (‖z‖⁻¹ : ℝ) • z
      refine ⟨u, mem_closedBall_zero_iff.mpr (by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg z)),
          inv_mul_cancel₀ (by linarith)]), ?_⟩
      rw [Complex.dist_eq, show z - u = (1 - ‖z‖⁻¹) • z by simp only [u, sub_smul, one_smul],
        norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr (inv_le_one_of_one_le₀ h1.le)),
        sub_mul, one_mul, inv_mul_cancel₀ (by linarith)]
      have hzle : ‖z‖ ≤ 1 + δρ / 2 := mem_closedBall_zero_iff.mp hz
      linarith
  -- Step A: replacement arc `γ : Path p₁ p₂` inside `B \ C` with `re < x₀`.
  obtain ⟨γ, hγ_inj, hγ_ball, hγ_lt⟩ := exists_left_replacement_path hε H hH_lower
  have hγ_int : γ '' Ioo (0 : I) 1 ⊆ B \ C := hγ_ball.trans hHB.subset
  -- Step B: uniform ball radius `r₀` at `p₁, p₂` and exterior wedges `W₁, W₂`.
  obtain ⟨r₁', hr₁'_pos, hr₁'_sub⟩ := Metric.isOpen_iff.mp (H.isOpenMap _ isOpen_ball) p₁
    ⟨-1, by rw [mem_ball_zero_iff, norm_neg, norm_one]; exact hρ_gt, hH_neg1⟩
  obtain ⟨r₂', hr₂'_pos, hr₂'_sub⟩ := Metric.isOpen_iff.mp (H.isOpenMap _ isOpen_ball) p₂
    ⟨1, by rw [mem_ball_zero_iff, norm_one]; exact hρ_gt, hH_one⟩
  have hd₁_norm : 0 < ‖q₁ - p₁‖ := norm_pos_iff.mpr fun h ↦ by
    have := congrArg Complex.re h; simp [p₁] at this; linarith
  have hd₂_norm : 0 < ‖q₂ - p₂‖ := norm_pos_iff.mpr fun h ↦ by
    have := congrArg Complex.re h; simp [p₂] at this; linarith
  let r₀ : ℝ :=
    min (min (min r₁ r₂) (min r₁' r₂')) (min (min ‖q₁ - p₁‖ ‖q₂ - p₂‖) ((y₂ - y₁) / 4))
  have hr₀_pos : 0 < r₀ := lt_min (lt_min (lt_min hr₁ hr₂) (lt_min hr₁'_pos hr₂'_pos))
    (lt_min (lt_min hd₁_norm hd₂_norm) (by linarith))
  have hr₀_r₁ : r₀ ≤ r₁ := ((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _)
  have hr₀_r₂ : r₀ ≤ r₂ := ((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _)
  have hB1_sub : ball p₁ r₀ ⊆ H '' ball (0 : ℂ) ρ :=
    (ball_subset_ball
      (((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_left _ _))).trans hr₁'_sub
  have hB2_sub : ball p₂ r₀ ⊆ H '' ball (0 : ℂ) ρ :=
    (ball_subset_ball
      (((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_right _ _))).trans hr₂'_sub
  have hB12_disj : Disjoint (ball p₁ r₀) (ball p₂ r₀) := by
    refine disjoint_left.mpr fun z hz1 hz2 ↦ ?_
    have hd : dist p₁ p₂ < 2 * r₀ := by
      have := dist_triangle p₁ z p₂; rw [dist_comm p₁ z] at this
      linarith [mem_ball.mp hz1, mem_ball.mp hz2]
    have hdp : y₂ - y₁ ≤ dist p₁ p₂ := by
      rw [Complex.dist_eq]; have := Complex.abs_im_le_norm (p₁ - p₂)
      simp only [Complex.sub_im, p₁, p₂] at this; rw [abs_of_neg (by linarith)] at this; linarith
    have hr₀_y : r₀ ≤ (y₂ - y₁) / 4 := (min_le_right _ _).trans (min_le_right _ _)
    linarith
  let q₁' : ℂ := ⟨x₀ - ε, y₁ - r₀ / 2⟩; let q₂' : ℂ := ⟨x₀ - ε, y₂ + r₀ / 2⟩
  have hmk_notC {p q : ℂ} {r sgn : ℝ} (hpre : p.re = x₀ - ε) (hrle : r₀ ≤ r) (hqre : x₀ - ε < q.re)
      (hloc : ball p r ∩ range β = ball p r ∩ segment ℝ p q) (hsgn : sgn = 1 ∨ sgn = -1)
      (hnotV : (⟨p.re, p.im - sgn * (r₀ / 2)⟩ : ℂ) ∉ V) :
      (⟨p.re, p.im - sgn * (r₀ / 2)⟩ : ℂ) ∉ C := by
    rintro (hβ | hV)
    · have hsgn1 : |sgn| = 1 := by rcases hsgn with rfl | rfl <;> norm_num
      have hball : (⟨p.re, p.im - sgn * (r₀ / 2)⟩ : ℂ) ∈ ball p r := by
        rw [mem_ball, Complex.dist_eq, show (⟨p.re, p.im - sgn * (r₀ / 2)⟩ : ℂ) - p =
          ⟨0, -(sgn * (r₀ / 2))⟩ from Complex.ext (by simp) (by simp), Complex.norm_def,
          Complex.normSq_apply]
        simp [Real.sqrt_mul_self_eq_abs, hsgn1, abs_of_pos (half_pos hr₀_pos)]; linarith
      have hseg := ((Set.ext_iff.mp hloc _).mp ⟨hball, hβ⟩).2
      rw [segment_eq_image] at hseg; rcases hseg with ⟨t, ht, htq⟩
      have hre := congrArg Complex.re htq
      simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, hpre] at hre
      have ht0 : t = 0 := by nlinarith [ht.1]
      subst ht0; have him := congrArg Complex.im htq
      simp only [sub_zero, one_smul, zero_smul, add_zero] at him
      rcases hsgn with rfl | rfl <;> linarith
    · exact hnotV hV
  have hmk_locC {p q : ℂ} {r : ℝ} (hpre : p.re = x₀ - ε) (hrle : r₀ ≤ r)
      (hloc : ball p r ∩ range β = ball p r ∩ segment ℝ p q) :
      ball p r₀ ∩ C ∩ {w : ℂ | p.re < w.re} =
        ball p r₀ ∩ segment ℝ p q ∩ {w : ℂ | p.re < w.re} := by
    ext w; simp only [mem_inter_iff, mem_ofPred_eq, C, mem_union]
    have h1 := Set.ext_iff.mp hloc w; simp only [mem_inter_iff] at h1
    constructor
    · rintro ⟨⟨hwB, hβ | hV⟩, hwre⟩
      · exact ⟨⟨hwB, (h1.mp ⟨ball_subset_ball hrle hwB, hβ⟩).2⟩, hwre⟩
      · linarith [hV_re w hV]
    · rintro ⟨⟨hwB, hseg⟩, hwre⟩
      exact ⟨⟨hwB, Or.inl (h1.mpr ⟨ball_subset_ball hrle hwB, hseg⟩).2⟩, hwre⟩
  obtain ⟨hq₁'_ball, hseg_W₁, hW₁_out, hside₁⟩ := bigon_wedge_props hJC' hr₀_pos
    (((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_left _ _)) hq₁ (Or.inl rfl) hC_ge
    (hmk_locC rfl hr₀_r₁ hloc₁)
    (hmk_notC rfl hr₀_r₁ hq₁ hloc₁ (Or.inl rfl)
      fun hV ↦ by have := (hV_im _ hV).1; simp [p₁] at this; linarith)
  obtain ⟨hq₂'_ball, hseg_W₂, hW₂_out, hside₂⟩ := bigon_wedge_props hJC' hr₀_pos
    (((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_right _ _)) hq₂ (Or.inr rfl) hC_ge
    (hmk_locC rfl hr₀_r₂ hloc₂)
    (hmk_notC rfl hr₀_r₂ hq₂ hloc₂ (Or.inr rfl)
      fun hV ↦ by have := (hV_im _ hV).2; simp [p₂] at this; linarith)
  have hq₁'_eq : (⟨p₁.re, p₁.im - (1 : ℝ) * (r₀ / 2)⟩ : ℂ) = q₁' :=
    Complex.ext rfl (by simp [q₁', p₁])
  have hq₂'_eq : (⟨p₂.re, p₂.im - (-1 : ℝ) * (r₀ / 2)⟩ : ℂ) = q₂' :=
    Complex.ext rfl (by simp [q₂', p₂])
  rw [hq₁'_eq] at hq₁'_ball hseg_W₁ hW₁_out; rw [hq₂'_eq] at hq₂'_ball hseg_W₂ hW₂_out
  -- Push a compact middle sub-arc of the upper semicircle outward to radius `rA ∈ (1, ρ)`.
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousAt_iff.mp (β.continuous.continuousAt (x := 0))
    (r₀ / 2) (half_pos hr₀_pos)
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.continuousAt_iff.mp (β.continuous.continuousAt (x := 1))
    (r₀ / 2) (half_pos hr₀_pos)
  let s₁ : I := ⟨min (δ₁ / 2) (1 / 4), le_min (half_pos hδ₁_pos).le (by norm_num),
    (min_le_right _ _).trans (by norm_num)⟩
  let s₂ : I := ⟨1 - min (δ₂ / 2) (1 / 4),
    by linarith [min_le_right (δ₂ / 2) (1 / 4 : ℝ)],
    sub_le_self 1 (le_min (half_pos hδ₂_pos).le (by norm_num))⟩
  have hs₁_lt : s₁ < s₂ := by
    change (s₁ : ℝ) < (s₂ : ℝ)
    have h1 : (s₁ : ℝ) ≤ 1 / 4 := min_le_right _ _
    have h2 : (s₂ : ℝ) ≥ 3 / 4 := by
      dsimp only [s₂]; linarith [min_le_right (δ₂ / 2) (1 / 4 : ℝ)]
    linarith
  have hs₁_Ioo : s₁ ∈ Ioo (0 : I) 1 :=
    ⟨by change (0 : ℝ) < min (δ₁ / 2) (1 / 4); exact lt_min (half_pos hδ₁_pos) (by norm_num),
     by change min (δ₁ / 2) (1 / 4) < 1; exact lt_of_le_of_lt (min_le_right _ _) (by norm_num)⟩
  have hs₂_Ioo : s₂ ∈ Ioo (0 : I) 1 :=
    ⟨by change (0 : ℝ) < _; dsimp only [s₂]; linarith [min_le_right (δ₂ / 2) (1 / 4 : ℝ)],
     by change (s₂ : ℝ) < 1; dsimp only [s₂]
        linarith [lt_min (half_pos hδ₂_pos) (by norm_num : (0 : ℝ) < 1 / 4)]⟩
  let uExp : I → ℂ := fun s ↦ Complex.exp ((Real.pi * (1 - (s : ℝ)) : ℝ) * Complex.I)
  have huExp_cont : Continuous uExp := by fun_prop
  have huExp_norm (s : I) : ‖uExp s‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have huExp_inj : Injective uExp := fun a b hab ↦ by
    have hre := congrArg Complex.re hab; simp only [uExp, Complex.exp_ofReal_mul_I_re] at hre
    have heq := Real.injOn_cos
      ⟨mul_nonneg Real.pi_pos.le (sub_nonneg.mpr a.property.2),
       mul_le_of_le_one_right Real.pi_pos.le (by linarith [a.property.1])⟩
      ⟨mul_nonneg Real.pi_pos.le (sub_nonneg.mpr b.property.2),
       mul_le_of_le_one_right Real.pi_pos.le (by linarith [b.property.1])⟩ hre
    have := mul_left_cancel₀ Real.pi_ne_zero heq; exact Subtype.ext (by linarith)
  obtain ⟨δA, hδA_pos, hδA_sub⟩ := (isCompact_Icc.image huExp_cont).exists_thickening_subset_open
    (isOpen_lt continuous_const (Complex.continuous_re.comp H.continuous))
    (by
      rintro _ ⟨s, hs, rfl⟩
      change x₀ - ε < (H (uExp s)).re
      rw [show uExp s = Complex.exp ((Real.pi * (1 - (s : ℝ)) : ℝ) * Complex.I) from rfl,
        hH_upper s]
      exact hβright s ⟨lt_of_lt_of_le hs₁_Ioo.1 hs.1, lt_of_le_of_lt hs.2 hs₂_Ioo.2⟩)
  obtain ⟨η₁, hη₁_pos, hη₁⟩ := Metric.continuousAt_iff.mp
    (H.continuous.continuousAt (x := uExp s₁)) (r₀ / 2) (half_pos hr₀_pos)
  obtain ⟨η₂, hη₂_pos, hη₂⟩ := Metric.continuousAt_iff.mp
    (H.continuous.continuousAt (x := uExp s₂)) (r₀ / 2) (half_pos hr₀_pos)
  let rA : ℝ := 1 + min (min (δA / 2) ((ρ - 1) / 2)) (min (η₁ / 2) (η₂ / 2))
  have hrA_gt : 1 < rA := by
    have hpos : 0 < min (min (δA / 2) ((ρ - 1) / 2)) (min (η₁ / 2) (η₂ / 2)) :=
      lt_min (lt_min (half_pos hδA_pos) (half_pos (sub_pos.mpr hρ_gt)))
        (lt_min (half_pos hη₁_pos) (half_pos hη₂_pos))
    dsimp only [rA]; linarith
  have hrA_ltρ : rA < ρ := by
    have hle : min (min (δA / 2) ((ρ - 1) / 2)) (min (η₁ / 2) (η₂ / 2)) ≤ (ρ - 1) / 2 :=
      (min_le_left _ _).trans (min_le_right _ _)
    dsimp only [rA]; linarith
  let linS : I → I := fun t ↦ ⟨(1 - (t : ℝ)) * (s₁ : ℝ) + (t : ℝ) * (s₂ : ℝ),
    by nlinarith [t.property.1, t.property.2, s₁.property.1, s₂.property.1], by nlinarith
        [t.property.1, t.property.2, s₁.property.2, s₂.property.2]⟩
  let A_arc : I → ℂ := fun t ↦ H ((rA : ℝ) • uExp (linS t))
  have hA_cont : Continuous A_arc := by fun_prop
  have hA_inj : Injective A_arc := fun t₁ t₂ h ↦ by
    have hv := congrArg Subtype.val
      (huExp_inj (smul_right_injective ℂ (show rA ≠ 0 by linarith) (H.injective h)))
    have hlt : (s₁ : ℝ) < (s₂ : ℝ) := hs₁_lt
    exact Subtype.ext (by dsimp only [linS] at hv; nlinarith)
  have hA_props (t : I) :
      A_arc t ∈ H '' ball (0 : ℂ) ρ ∧ A_arc t ∉ B ∧ x₀ - ε < (A_arc t).re := by
    have hr_norm : ‖(rA : ℝ) • uExp (linS t)‖ = rA := by
      rw [norm_smul, Real.norm_of_nonneg (by linarith), huExp_norm, mul_one]
    refine ⟨⟨_, by rw [mem_ball_zero_iff, hr_norm]; exact hrA_ltρ, rfl⟩, fun hmem ↦ ?_, ?_⟩
    · dsimp only [B] at hmem; rw [← hHD] at hmem; rcases hmem with ⟨z, hz, hzH⟩
      have := mem_closedBall_zero_iff.mp hz; rw [H.injective hzH, hr_norm] at this; linarith
    · apply hδA_sub; rw [mem_thickening_iff]
      have hlt12 : (s₁ : ℝ) < (s₂ : ℝ) := hs₁_lt
      refine ⟨uExp (linS t), ⟨linS t,
        ⟨by change (s₁ : ℝ) ≤ (1 - (t : ℝ)) * (s₁ : ℝ) + (t : ℝ) * (s₂ : ℝ)
            nlinarith [t.property.1, t.property.2],
         by change (1 - (t : ℝ)) * (s₁ : ℝ) + (t : ℝ) * (s₂ : ℝ) ≤ (s₂ : ℝ)
            nlinarith [t.property.1, t.property.2]⟩, rfl⟩, ?_⟩
      rw [Complex.dist_eq, show (rA : ℝ) • uExp (linS t) - uExp (linS t) =
          (rA - 1) • uExp (linS t) by rw [sub_smul, one_smul],
        norm_smul, Real.norm_of_nonneg (by linarith), huExp_norm, mul_one]
      have hle : rA - 1 ≤ δA / 2 := by
        dsimp only [rA]
        have h1 : min (min (δA / 2) ((ρ - 1) / 2)) (min (η₁ / 2) (η₂ / 2)) ≤ δA / 2 :=
          (min_le_left _ _).trans (min_le_left _ _)
        linarith
      linarith
  have hA0_W₁ : A_arc 0 ∈
      {z ∈ ball p₁ r₀ | p₁.re < z.re ∧ (1 : ℝ) * cross2 (q₁ - p₁) (z - p₁) < 0} := by
    have hlin0 : linS 0 = s₁ := Subtype.ext (by simp [linS])
    have hdist : dist ((rA : ℝ) • uExp s₁) (uExp s₁) < η₁ := by
      rw [Complex.dist_eq, show (rA : ℝ) • uExp s₁ - uExp s₁ = (rA - 1) • uExp s₁ by
        rw [sub_smul, one_smul], norm_smul, Real.norm_of_nonneg (by linarith), huExp_norm, mul_one]
      have hle : rA - 1 ≤ η₁ / 2 := by
        dsimp only [rA]
        have h1 : min (min (δA / 2) ((ρ - 1) / 2)) (min (η₁ / 2) (η₂ / 2)) ≤ η₁ / 2 :=
          (min_le_right _ _).trans (min_le_left _ _)
        linarith
      linarith
    have hβs₁ : dist (β s₁) p₁ < r₀ / 2 := by
      rw [show p₁ = β 0 from β.source.symm]; apply hδ₁
      rw [Subtype.dist_eq, Real.dist_eq, Set.Icc.coe_zero, sub_zero, abs_of_nonneg s₁.property.1]
      exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ₁_pos)
    have hball : A_arc 0 ∈ ball p₁ r₀ := by
      rw [mem_ball]; dsimp only [A_arc]; rw [hlin0]
      have h1 : dist (H ((rA : ℝ) • uExp s₁)) (β s₁) < r₀ / 2 := by
        have h1' := hη₁ hdist
        rwa [show H (uExp s₁) = β s₁ from hH_upper s₁] at h1'
      linarith [dist_triangle (H ((rA : ℝ) • uExp s₁)) (β s₁) p₁]
    exact hside₁ (A_arc 0) hball (hA_props 0).2.2 (hA_props 0).2.1
  have hA1_W₂ : A_arc 1 ∈
      {z ∈ ball p₂ r₀ | p₂.re < z.re ∧ (-1 : ℝ) * cross2 (q₂ - p₂) (z - p₂) < 0} := by
    have hlin1 : linS 1 = s₂ := Subtype.ext (by simp [linS])
    have hdist : dist ((rA : ℝ) • uExp s₂) (uExp s₂) < η₂ := by
      rw [Complex.dist_eq, show (rA : ℝ) • uExp s₂ - uExp s₂ = (rA - 1) • uExp s₂ by
        rw [sub_smul, one_smul], norm_smul, Real.norm_of_nonneg (by linarith), huExp_norm, mul_one]
      have hle : rA - 1 ≤ η₂ / 2 := by
        dsimp only [rA]
        have h1 : min (min (δA / 2) ((ρ - 1) / 2)) (min (η₁ / 2) (η₂ / 2)) ≤ η₂ / 2 :=
          (min_le_right _ _).trans (min_le_right _ _)
        linarith
      linarith
    have hβs₂ : dist (β s₂) p₂ < r₀ / 2 := by
      rw [show p₂ = β 1 from β.target.symm]; apply hδ₂
      rw [Subtype.dist_eq, Real.dist_eq, Set.Icc.coe_one, abs_sub_comm,
        abs_of_nonneg (sub_nonneg.mpr s₂.property.2)]
      dsimp only [s₂]; rw [sub_sub_cancel]
      exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ₂_pos)
    have hball : A_arc 1 ∈ ball p₂ r₀ := by
      rw [mem_ball]; dsimp only [A_arc]; rw [hlin1]
      have h1 : dist (H ((rA : ℝ) • uExp s₂)) (β s₂) < r₀ / 2 := by
        have h1' := hη₂ hdist
        rwa [show H (uExp s₂) = β s₂ from hH_upper s₂] at h1'
      linarith [dist_triangle (H ((rA : ℝ) • uExp s₂)) (β s₂) p₂]
    exact hside₂ (A_arc 1) hball (hA_props 1).2.2 (hA_props 1).2.1
  -- Shortcut into a simple outer path `τ : Path q₁' q₂'`.
  have hseg1_sub := (hseg_W₁ (A_arc 0) hA0_W₁).1
  have hseg2_sub : segment ℝ (A_arc 1) q₂' ⊆
      {z ∈ ball p₂ r₀ | p₂.re < z.re ∧ (-1 : ℝ) * cross2 (q₂ - p₂) (z - p₂) < 0} ∪ {q₂'} := by
    rw [segment_symm]; exact (hseg_W₂ (A_arc 1) hA1_W₂).1
  obtain ⟨τ, hτ_inj, hτ_sub_tri, hτ_right⟩ := exists_outer_shortcut_path A_arc hA_cont hA_inj
    rfl rfl (fun t ↦ (hA_props t).2.2)
    (fun z hz ↦ (hseg1_sub hz).elim (fun h ↦ Or.inr h.2.1) Or.inl)
    (fun z hz ↦ (hseg2_sub hz).elim (fun h ↦ Or.inr h.2.1) Or.inl)
    (hB12_disj.mono (fun z hz ↦ (hseg1_sub hz).elim (fun h ↦ h.1) (fun h ↦ h ▸ hq₁'_ball))
      (fun z hz ↦ (hseg2_sub hz).elim (fun h ↦ h.1) (fun h ↦ h ▸ hq₂'_ball)))
  have hτ_sub : range τ ⊆ H '' ball (0 : ℂ) ρ := hτ_sub_tri.trans <|
    union_subset (union_subset (fun z hz ↦ hB1_sub ((hseg1_sub hz).elim (fun h ↦ h.1)
      (fun h ↦ h ▸ hq₁'_ball))) (fun _ ⟨t, ht⟩ ↦ ht ▸ (hA_props t).1))
      (fun z hz ↦ hB2_sub ((hseg2_sub hz).elim (fun h ↦ h.1) (fun h ↦ h ▸ hq₂'_ball)))
  have hτ_outB : Disjoint (range τ) B := subset_compl_iff_disjoint_right.mp <|
    hτ_sub_tri.trans <| union_subset (union_subset (hseg1_sub.trans hW₁_out)
      (fun _ ⟨t, ht⟩ ↦ ht ▸ (hA_props t).2.1)) (hseg2_sub.trans hW₂_out)
  -- Build the outer Jordan curve `J := range (complexSegmentPath q₁' q₂') ∪ range τ` and apply
  -- crosscut.
  have hq₁₂' : q₁' ≠ q₂' := fun h ↦ by
    have := congrArg Complex.im h; simp only [q₁', q₂'] at this; linarith
  let V_big : Path q₁' q₂' := complexSegmentPath q₁' q₂'
  have hVbig_re : ∀ z ∈ range V_big, z.re = x₀ - ε := by
    rintro z ⟨t, rfl⟩; rw [complexSegmentPath_apply]
    simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, q₁', q₂']; ring
  have hVbig_im : ∀ z ∈ range V_big, y₁ - r₀ / 2 ≤ z.im ∧ z.im ≤ y₂ + r₀ / 2 := by
    rintro z ⟨t, rfl⟩; rw [complexSegmentPath_apply]
    simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero, q₁', q₂']
    exact ⟨by nlinarith [t.property.1, t.property.2], by nlinarith [t.property.1, t.property.2]⟩
  have hVbig_τ_inter : range V_big ∩ range τ = {q₁', q₂'} := by
    refine Subset.antisymm ?_ ?_
    · rintro z ⟨hzV, ⟨t, rfl⟩⟩
      rcases eq_or_lt_of_le t.property.1 with ht0 | ht0
      · left; have : t = 0 := Subtype.ext ht0.symm; rw [this, τ.source]
      · rcases eq_or_lt_of_le t.property.2 with ht1 | ht1
        · right; simp [show t = 1 from Subtype.ext ht1, τ.target]
        · exfalso; linarith [hτ_right t ⟨ht0, ht1⟩, hVbig_re _ hzV]
    · rintro z (rfl | rfl)
      · exact ⟨V_big.source_mem_range, τ.source_mem_range⟩
      · exact ⟨V_big.target_mem_range, τ.target_mem_range⟩
  let J : Set ℂ := range V_big ∪ range τ
  have hJJ : IsJordanCurve J :=
    (exists_homeomorph_complex_filledHull_of_two_paths V_big τ
      (injective_segmentPath hq₁₂') hτ_inj hVbig_τ_inter).1
  have hE_ge : ∀ z ∈ filledHull J, x₀ - ε ≤ z.re :=
    filledHull_subset_re_ge hJJ.isCompact (by
      rintro z (hzV | ⟨t, rfl⟩)
      · exact (hVbig_re z hzV).ge
      · rcases eq_or_lt_of_le t.property.1 with ht0 | ht0
        · have : t = 0 := Subtype.ext ht0.symm; rw [this, τ.source]
        · rcases eq_or_lt_of_le t.property.2 with ht1 | ht1
          · have : t = 1 := Subtype.ext ht1; rw [this, τ.target]
          · exact (hτ_right t ⟨ht0, ht1⟩).le)
  have hJ_sub_Hρ : J ⊆ H '' closedBall (0 : ℂ) ρ := by
    refine union_subset ?_ (hτ_sub.trans (image_mono ball_subset_closedBall))
    rintro z ⟨t, rfl⟩
    have hzre := hVbig_re _ (mem_range_self t); have hzim := hVbig_im _ (mem_range_self t)
    by_cases h1 : (V_big t).im < y₁
    · exact (image_mono ball_subset_closedBall) (hB1_sub (by
        rw [mem_ball, Complex.dist_eq, Complex.norm_def, Complex.normSq_apply]
        simp only [Complex.sub_re, Complex.sub_im, hzre, p₁, sub_self, zero_mul, zero_add,
          Real.sqrt_mul_self_eq_abs, abs_of_neg (sub_neg.mpr h1)]; linarith))
    · by_cases h2 : y₂ < (V_big t).im
      · exact (image_mono ball_subset_closedBall) (hB2_sub (by
          rw [mem_ball, Complex.dist_eq, Complex.norm_def, Complex.normSq_apply]
          simp only [Complex.sub_re, Complex.sub_im, hzre, p₂, sub_self, zero_mul, zero_add,
            Real.sqrt_mul_self_eq_abs, abs_of_pos (sub_pos.mpr h2)]; linarith))
      · have hzV : V_big t ∈ V := by
          have : V_big t = ⟨x₀ - ε, (V_big t).im⟩ := Complex.ext hzre rfl
          rw [this]; exact mem_vertical_segment hy (by linarith) (by linarith)
        have hzB : V_big t ∈ filledHull C := subset_filledHull (Or.inr hzV)
        rw [← hHD] at hzB; exact (image_mono (closedBall_subset_closedBall hρ_gt.le)) hzB
  have hE_sub_U : filledHull J ⊆ U :=
    (filledHull_subset_image_closedBall_pos H (by linarith) hJ_sub_Hρ).trans hHρ_sub
  have hp₁_mem_Vbig : p₁ ∈ range V_big :=
    range_segmentPath q₁' q₂' ▸ mem_vertical_segment (by linarith) (by linarith) (by linarith)
  have hp₂_mem_Vbig : p₂ ∈ range V_big :=
    range_segmentPath q₁' q₂' ▸ mem_vertical_segment (by linarith) (by linarith) (by linarith)
  -- Local-line separation at `p₁` places `β '' Ioo 0 1` and `B \ C` inside `filledHull J \ J`.
  have hB_int_sub : B \ C ⊆ filledHull J \ J ∧ β '' Ioo (0 : I) 1 ⊆ filledHull J \ J := by
    obtain ⟨rJ, hrJ_pos, hrJ_sub⟩ := Metric.isOpen_iff.mp
      (isCompact_range τ.continuous).isClosed.isOpen_compl p₁
      (disjoint_right.mp hτ_outB (subset_filledHull (Or.inl β.source_mem_range)))
    let rL : ℝ := min rJ (r₀ / 2)
    have hrL_pos : 0 < rL := lt_min hrJ_pos (half_pos hr₀_pos)
    have hline_J : ∀ z ∈ ball p₁ rL, z ∈ J ↔ (Complex.I * (z - p₁)).im = 0 := fun z hz ↦ by
      have hz_notτ : z ∉ range τ := hrJ_sub (ball_subset_ball (min_le_left _ _) hz)
      rw [show (Complex.I * (z - p₁)).im = 0 ↔ z.re = x₀ - ε by
        simp [Complex.mul_im, p₁, sub_eq_zero]]
      refine ⟨fun h ↦ h.elim (hVbig_re z) (fun hτ ↦ absurd hτ hz_notτ), fun hzre ↦ Or.inl ?_⟩
      have ⟨hlo, hhi⟩ := abs_lt.mp (show |z.im - y₁| < r₀ / 2 by
        simpa [p₁] using (Complex.abs_im_le_norm (z - p₁)).trans_lt
          (by simpa [Complex.dist_eq] using mem_ball.mp (ball_subset_ball (min_le_right _ _) hz)))
      rw [range_segmentPath, show z = ⟨x₀ - ε, z.im⟩ from Complex.ext hzre rfl]
      exact mem_vertical_segment (by linarith) (by linarith) (by linarith)
    obtain ⟨δ', hδ'_pos, hδ'⟩ := Metric.continuousAt_iff.mp (β.continuous.continuousAt (x := 0))
      rL hrL_pos
    let t₀ : I := ⟨min (δ' / 2) (1 / 2), le_min (half_pos hδ'_pos).le (by norm_num),
      (min_le_right _ _).trans (by norm_num)⟩
    have ht₀_Ioo : t₀ ∈ Ioo (0 : I) 1 :=
      ⟨by change (0 : ℝ) < min (δ' / 2) (1 / 2); exact lt_min (half_pos hδ'_pos) (by norm_num),
       by change min (δ' / 2) (1 / 2) < 1; exact lt_of_le_of_lt (min_le_right _ _) (by norm_num)⟩
    have hbt₀ : β t₀ ∈ ball p₁ rL := by
      rw [mem_ball, show p₁ = β 0 from β.source.symm]; apply hδ'
      rw [Subtype.dist_eq, Real.dist_eq, Set.Icc.coe_zero, sub_zero, abs_of_nonneg t₀.property.1]
      exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ'_pos)
    have hbt₀_in : β t₀ ∈ filledHull J \ J := by
      let b : ℂ := ⟨x₀ - ε - rL / 2, y₁⟩
      have hb_ball : b ∈ ball p₁ rL := by
        rw [mem_ball, Complex.dist_eq, show b - p₁ = ⟨-(rL / 2), 0⟩ from
          Complex.ext (by simp [b, p₁]) (by simp [b, p₁]), Complex.norm_def, Complex.normSq_apply]
        simp [Real.sqrt_mul_self_eq_abs, abs_of_pos (half_pos hrL_pos)]; linarith
      have hz_im : 0 < (Complex.I * (β t₀ - p₁)).im := by
        simp [Complex.mul_im, p₁]; linarith [hβright t₀ ht₀_Ioo]
      have hb_im : (Complex.I * (b - p₁)).im < 0 := by simp [Complex.mul_im, b, p₁]; linarith
      have hb_notE : b ∉ filledHull J := fun h ↦ by
        have hbre : b.re = x₀ - ε - rL / 2 := rfl; linarith [hE_ge b h]
      exact ⟨(hJJ.mem_filledHull_iff_notMem_filledHull_of_locally_eq_line hline_J hbt₀ hb_ball
        hz_im hb_im).mpr hb_notE,
        fun hJ ↦ hz_im.ne' ((hline_J _ hbt₀).mp hJ)⟩
    have hβ_sub : β '' Ioo (0 : I) 1 ⊆ filledHull J \ J := by
      have hdisj : Disjoint (β '' Ioo (0 : I) 1) J := disjoint_left.mpr fun z ⟨t, ht, htz⟩ hzJ ↦
        hzJ.elim (fun hzV ↦ by linarith [hβright t ht, htz ▸ hVbig_re z hzV])
          (fun hzτ ↦ disjoint_right.mp hτ_outB (subset_filledHull (Or.inl ⟨t, htz⟩)) hzτ)
      have hcc := ((isPreconnected_Ioo (a := (0 : I)) (b := 1)).image β
        β.continuous.continuousOn).subset_connectedComponentIn ⟨t₀, ht₀_Ioo, rfl⟩
        (subset_compl_iff_disjoint_right.mpr hdisj)
      rwa [← hJJ.filledHull_sdiff_eq_connectedComponentIn hbt₀_in] at hcc
    have hBint_sub : B \ C ⊆ filledHull J \ J := by
      have hdisj : Disjoint (B \ C) J := disjoint_left.mpr fun z hzB hzJ ↦
        hzJ.elim (fun hzV ↦ by
          obtain ⟨rz, hrz_pos, hrz_sub⟩ :=
            Metric.isOpen_iff.mp hJC'.isClosed.isOpen_filledHull_sdiff z hzB
          have hleft : (⟨x₀ - ε - rz / 2, z.im⟩ : ℂ) ∈ B := (hrz_sub (by
            rw [mem_ball, Complex.dist_eq, show (⟨x₀ - ε - rz / 2, z.im⟩ : ℂ) - z = ⟨-(rz / 2), 0⟩
              from Complex.ext (by simp [hVbig_re z hzV]) (by simp), Complex.norm_def,
              Complex.normSq_apply]
            simp [Real.sqrt_mul_self_eq_abs, abs_of_pos (half_pos hrz_pos)]; linarith)).1
          linarith [hB_ge _ hleft])
          (fun hzτ ↦ disjoint_right.mp hτ_outB hzB.1 hzτ)
      obtain ⟨rz, hrz_pos, hrz_sub⟩ := Metric.isOpen_iff.mp hJJ.isClosed.isOpen_filledHull_sdiff
        (β t₀) hbt₀_in
      have hcl : β t₀ ∈ closure (B \ C) := by
        rw [hJC'.closure_filledHull_sdiff]; exact subset_filledHull (Or.inl (mem_range_self t₀))
      obtain ⟨w, hwB, hwball⟩ := Metric.mem_closure_iff.mp hcl rz hrz_pos
      have hcc := hJC'.isConnected_filledHull_sdiff.isPreconnected.subset_connectedComponentIn hwB
        (subset_compl_iff_disjoint_right.mpr hdisj)
      rwa [← hJJ.filledHull_sdiff_eq_connectedComponentIn
        (hrz_sub (by rwa [mem_ball, dist_comm]))] at hcc
    exact ⟨hBint_sub, hβ_sub⟩
  have hβ_sub_E : range β ⊆ filledHull J := by
    rintro _ ⟨t, rfl⟩
    rcases eq_or_lt_of_le t.property.1 with ht0 | ht0
    · have : t = 0 := Subtype.ext ht0.symm; rw [this, β.source]
      exact subset_filledHull (Or.inl hp₁_mem_Vbig)
    · rcases eq_or_lt_of_le t.property.2 with ht1 | ht1
      · have : t = 1 := Subtype.ext ht1; rw [this, β.target]
        exact subset_filledHull (Or.inl hp₂_mem_Vbig)
      · exact (hB_int_sub.2 ⟨t, ⟨ht0, ht1⟩, rfl⟩).1
  obtain ⟨Φ, hΦfix, hΦβγ⟩ := exists_ambientIsotopy_filledHull_crosscut_rel_boundary hJJ
    β.continuous hβi γ.continuous hγ_inj (by rw [β.source, γ.source]) (by rw [β.target, γ.target])
    (by rw [β.source]; exact Or.inl hp₁_mem_Vbig) (by rw [β.target]; exact Or.inl hp₂_mem_Vbig)
    hB_int_sub.2 (hγ_int.trans hB_int_sub.1)
  refine ⟨J, hJJ, γ, Φ, hE_sub_U, hE_ge, Or.inl hp₁_mem_Vbig, Or.inl hp₂_mem_Vbig,
    hβ_sub_E, hB_int_sub.2, hγ_inj, hΦfix, hΦβγ, fun t ↦ ⟨?_, hγ_lt t⟩⟩
  rcases eq_or_lt_of_le t.property.1 with ht0 | ht0
  · have : t = 0 := Subtype.ext ht0.symm; rw [this, γ.source]
  · rcases eq_or_lt_of_le t.property.2 with ht1 | ht1
    · have : t = 1 := Subtype.ext ht1; rw [this, γ.target]
    · exact hB_ge (γ t) (hγ_int ⟨t, ⟨ht0, ht1⟩, rfl⟩).1

end BigonPush

end TauCeti
