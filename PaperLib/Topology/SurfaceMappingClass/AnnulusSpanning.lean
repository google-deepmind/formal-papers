module

public import PaperLib.Topology.SurfaceMappingClass.StripQuad

import Mathlib.Analysis.Convex.Segment
import TauCeti.Analysis.Normed.Module.Ball.Radial.Cone

/-!
# Four-Sided Jordan Domains and Annulus Spanning-Arc Separation

Combines the four-sided Schoenflies square parametrization with `StripQuad` and `BrickWall` /
`AnnulusBrickWall` to separate an annulus crossed by finitely many disjoint spanning arcs:

- `TopologicalSpace.exists_homeomorph_unitSquare_filledHull_fourSides`: Carathéodory–Schoenflies
  parametrization of a four-sided planar Jordan domain by `unitSquare ⊆ ℂ` respecting the four
  sides and carrying `openUnitSquare` into `jordanInside`.
- `TopologicalSpace.exists_jordanCurve_annulus_crossing_spanning`: given disjoint compact sets
  `B, T` containing `sphere 0 r₁` and `sphere 0 r₂` and finitely many pairwise disjoint simple
  spanning arcs `α_0, ..., α_{p-1}` avoiding `B ∪ T` on their open interiors, constructs a
  Jordan curve `Γ ⊆ openAnnulus r₁ r₂` enclosing `closedBall 0 r₁`, disjoint from
  `B ∪ T`, and meeting `⋃ k, range (α k)` in at most the `p` midpoints `α k (1/2)`.
-/

@[expose] public section

noncomputable section

open Complex Metric Real Set TauCeti Topology
open scoped unitInterval

namespace TopologicalSpace

/-! ### 1. Four-Sided Jordan Domain Homeomorphism onto `unitSquare` -/

section FourSidedSquare

private def unitSquareBoundarySet : Set ℂ :=
  {z : ℂ | z ∈ unitSquare ∧ (z.re = 0 ∨ z.re = 1 ∨ z.im = 0 ∨ z.im = 1)}

private def sqShift (z : ℂ) : ℂ :=
  ((2 * z.re - 1 : ℝ) : ℂ) + ((2 * z.im - 1 : ℝ) : ℂ) * Complex.I

private lemma sqShift_re (z : ℂ) : (sqShift z).re = 2 * z.re - 1 := by
  simp [sqShift]

private lemma sqShift_im (z : ℂ) : (sqShift z).im = 2 * z.im - 1 := by
  simp [sqShift]

private lemma continuous_sqShift : Continuous sqShift := by
  unfold sqShift
  fun_prop

private def sqInfNorm (z : ℂ) : ℝ := max |(sqShift z).re| |(sqShift z).im|

private lemma continuous_sqInfNorm : Continuous sqInfNorm :=
  ((Complex.continuous_re.comp continuous_sqShift).abs).max
    ((Complex.continuous_im.comp continuous_sqShift).abs)

private lemma sqInfNorm_nonneg (z : ℂ) : 0 ≤ sqInfNorm z := le_max_of_le_left (abs_nonneg _)

private lemma max_abs_pos_of_ne_zero {w : ℂ} (h0 : w ≠ 0) : 0 < max |w.re| |w.im| := by
  by_contra hle; push Not at hle
  exact h0 (Complex.ext (abs_eq_zero.mp (le_antisymm ((le_max_left _ _).trans hle) (abs_nonneg _)))
    (abs_eq_zero.mp (le_antisymm ((le_max_right _ _).trans hle) (abs_nonneg _))))

private lemma sqInfNorm_eq_zero_iff (z : ℂ) : sqInfNorm z = 0 ↔ sqShift z = 0 :=
  ⟨fun h ↦ by
    by_contra hne
    have hpos : 0 < sqInfNorm z := max_abs_pos_of_ne_zero hne
    linarith,
   fun h ↦ by simp [sqInfNorm, h]⟩

private def sqToBallMap (z : ℂ) : ℂ :=
  if sqShift z = 0 then 0 else (sqInfNorm z / ‖sqShift z‖) • sqShift z

private lemma norm_sqToBallMap (z : ℂ) : ‖sqToBallMap z‖ = sqInfNorm z := by
  unfold sqToBallMap; split_ifs with h
  · rw [norm_zero, (sqInfNorm_eq_zero_iff z).mpr h]
  · rw [norm_smul, Real.norm_of_nonneg (div_nonneg (sqInfNorm_nonneg z) (norm_nonneg _)),
      div_mul_cancel₀ _ (norm_ne_zero_iff.mpr h)]

private lemma sqToBallMap_mem_closedBall {z : ℂ} (hz : z ∈ unitSquare) :
    sqToBallMap z ∈ closedBall (0 : ℂ) 1 := by
  rw [mem_closedBall_zero_iff, norm_sqToBallMap]; rw [mem_unitSquare_iff] at hz
  exact max_le (by rw [sqShift_re, abs_le]; constructor <;> linarith [hz.1.1, hz.1.2])
    (by rw [sqShift_im, abs_le]; constructor <;> linarith [hz.2.1, hz.2.2])

private lemma continuous_sqToBallMap : Continuous sqToBallMap := by
  rw [continuous_iff_continuousAt]; intro z
  by_cases h0 : sqShift z = 0
  · rw [Metric.continuousAt_iff]; intro ε hε
    obtain ⟨δ, hδ, hδ'⟩ :=
      Metric.continuousAt_iff.mp continuous_sqInfNorm.continuousAt ε hε
    refine ⟨δ, hδ, fun y hy ↦ ?_⟩
    have hiz : sqInfNorm z = 0 := (sqInfNorm_eq_zero_iff z).mpr h0
    rw [show sqToBallMap z = 0 by simp [sqToBallMap, h0], dist_zero_right, norm_sqToBallMap]
    simpa [hiz, Real.dist_eq, abs_of_nonneg (sqInfNorm_nonneg y)] using hδ' hy
  · have hnhds : {y : ℂ | sqShift y ≠ 0} ∈ 𝓝 z :=
      (isOpen_ne.preimage continuous_sqShift).mem_nhds h0
    have hcongr :
        sqToBallMap =ᶠ[𝓝 z] fun y ↦ (sqInfNorm y / ‖sqShift y‖) • sqShift y :=
      Filter.eventually_of_mem hnhds fun y (hy : sqShift y ≠ 0) ↦ by simp [sqToBallMap, hy]
    exact ContinuousAt.congr ((continuous_sqInfNorm.continuousAt.div
      continuous_sqShift.norm.continuousAt (norm_ne_zero_iff.mpr h0)).smul
      continuous_sqShift.continuousAt) hcongr.symm

private def ballToSqMap (w : ℂ) : ℂ :=
  let q : ℂ := if w = 0 then 0 else (‖w‖ / max |w.re| |w.im|) • w
  (((q.re + 1) / 2 : ℝ) : ℂ) + (((q.im + 1) / 2 : ℝ) : ℂ) * Complex.I

private lemma sqShift_ballToSqMap (w : ℂ) :
    sqShift (ballToSqMap w) = if w = 0 then 0 else (‖w‖ / max |w.re| |w.im|) • w := by
  set q : ℂ := if w = 0 then 0 else (‖w‖ / max |w.re| |w.im|) • w
  have hre_b : (ballToSqMap w).re = (q.re + 1) / 2 := by unfold ballToSqMap; simp [q]
  have him_b : (ballToSqMap w).im = (q.im + 1) / 2 := by unfold ballToSqMap; simp [q]
  exact Complex.ext (by rw [sqShift_re, hre_b]; ring) (by rw [sqShift_im, him_b]; ring)

private lemma ballToSqMap_mem_unitSquare {w : ℂ} (hw : w ∈ closedBall (0 : ℂ) 1) :
    ballToSqMap w ∈ unitSquare := by
  rw [mem_closedBall_zero_iff] at hw
  have hq : |(sqShift (ballToSqMap w)).re| ≤ 1 ∧ |(sqShift (ballToSqMap w)).im| ≤ 1 := by
    rw [sqShift_ballToSqMap]; split_ifs with h0
    · simp
    · have hm := max_abs_pos_of_ne_zero h0
      have hdiv : 0 ≤ ‖w‖ / max |w.re| |w.im| := div_nonneg (norm_nonneg w) hm.le
      constructor
      · simp only [Complex.real_smul, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, abs_mul,
          abs_of_nonneg hdiv]
        exact ((mul_le_mul_of_nonneg_left (le_max_left _ _) hdiv).trans_eq
          (div_mul_cancel₀ _ hm.ne')).trans hw
      · simp only [Complex.real_smul, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero, abs_mul,
          abs_of_nonneg hdiv]
        exact ((mul_le_mul_of_nonneg_left (le_max_right _ _) hdiv).trans_eq
          (div_mul_cancel₀ _ hm.ne')).trans hw
  rw [sqShift_re, abs_le] at hq; rw [sqShift_im, abs_le] at hq; rw [mem_unitSquare_iff]
  exact ⟨⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩,
    ⟨by linarith [hq.2.1], by linarith [hq.2.2]⟩⟩

private lemma sqToBallMap_ballToSqMap (w : ℂ) : sqToBallMap (ballToSqMap w) = w := by
  by_cases h0 : w = 0
  · subst h0; simp [sqToBallMap, sqShift_ballToSqMap]
  · set m : ℝ := max |w.re| |w.im|
    have hm : 0 < m := max_abs_pos_of_ne_zero h0
    have hnw : 0 < ‖w‖ := norm_pos_iff.mpr h0
    have hs : sqShift (ballToSqMap w) = (‖w‖ / m) • w := by
      rw [sqShift_ballToSqMap]; simp [h0, m]
    have hsne : sqShift (ballToSqMap w) ≠ 0 := by
      rw [hs]; exact smul_ne_zero (div_pos hnw hm).ne' h0
    have hdiv : 0 ≤ ‖w‖ / m := (div_pos hnw hm).le
    have hinf : sqInfNorm (ballToSqMap w) = ‖w‖ := by
      unfold sqInfNorm; rw [hs]
      simp only [Complex.real_smul, mul_re, mul_im, ofReal_re, ofReal_im, zero_mul, sub_zero,
        add_zero, abs_mul, abs_of_nonneg hdiv]
      rw [← mul_max_of_nonneg _ _ hdiv, div_mul_cancel₀ _ hm.ne']
    have hns : ‖sqShift (ballToSqMap w)‖ = (‖w‖ / m) * ‖w‖ := by
      rw [hs, norm_smul, Real.norm_of_nonneg hdiv]
    unfold sqToBallMap; simp only [hsne, ↓reduceIte]
    have hfac : ‖w‖ / (‖w‖ / m * ‖w‖) * (‖w‖ / m) = 1 := by
      field_simp [hnw.ne', hm.ne']
    rw [hinf, hns, hs, smul_smul, hfac, one_smul]

private lemma ballToSqMap_sqToBallMap (z : ℂ) : ballToSqMap (sqToBallMap z) = z := by
  have hs : sqShift (ballToSqMap (sqToBallMap z)) = sqShift z := by
    rw [sqShift_ballToSqMap]
    by_cases h0 : sqShift z = 0
    · simp [sqToBallMap, h0]
    · have hinf : 0 < sqInfNorm z := max_abs_pos_of_ne_zero h0
      have hns : 0 < ‖sqShift z‖ := norm_pos_iff.mpr h0
      have hw : sqToBallMap z = (sqInfNorm z / ‖sqShift z‖) • sqShift z := by
        simp [sqToBallMap, h0]
      have hwne : sqToBallMap z ≠ 0 := by
        rw [hw]; exact smul_ne_zero (div_pos hinf hns).ne' h0
      have hdiv : 0 ≤ sqInfNorm z / ‖sqShift z‖ := (div_pos hinf hns).le
      simp only [hwne, ↓reduceIte]; rw [norm_sqToBallMap, hw]
      have hm : max |((sqInfNorm z / ‖sqShift z‖) • sqShift z).re|
          |((sqInfNorm z / ‖sqShift z‖) • sqShift z).im| =
          (sqInfNorm z / ‖sqShift z‖) * sqInfNorm z := by
        simp only [Complex.real_smul, mul_re, mul_im, ofReal_re, ofReal_im, zero_mul, sub_zero,
          add_zero, abs_mul, abs_of_nonneg hdiv]
        rw [← mul_max_of_nonneg _ _ hdiv]; rfl
      rw [hm, smul_smul,
        show sqInfNorm z / (sqInfNorm z / ‖sqShift z‖ * sqInfNorm z) *
          (sqInfNorm z / ‖sqShift z‖) = 1 by field_simp [hinf.ne', hns.ne'], one_smul]
  have hre := congrArg Complex.re hs; have him := congrArg Complex.im hs
  rw [sqShift_re, sqShift_re] at hre; rw [sqShift_im, sqShift_im] at him
  exact Complex.ext (by linarith) (by linarith)

/-- The closed unit square `unitSquare ⊆ ℂ` is compact. -/
theorem isCompact_unitSquare : IsCompact unitSquare := by
  have heq : unitSquare =
      Complex.equivRealProdCLM.symm '' (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := by
    ext z; simp only [mem_unitSquare_iff, mem_image, mem_prod]
    exact ⟨fun ⟨hr, hi⟩ ↦ ⟨(z.re, z.im), ⟨hr, hi⟩, Complex.ext (by simp) (by simp)⟩,
      fun ⟨⟨x, y⟩, ⟨hx, hy⟩, h⟩ ↦ h ▸ ⟨by simp [hx], by simp [hy]⟩⟩
  rw [heq]
  exact (isCompact_Icc.prod isCompact_Icc).image Complex.equivRealProdCLM.symm.continuous

private def unitSquareHomeomorphClosedBall : unitSquare ≃ₜ closedBall (0 : ℂ) 1 := by
  let _ : CompactSpace unitSquare := isCompact_iff_compactSpace.mp isCompact_unitSquare
  exact Continuous.homeoOfEquivCompactToT2 (f :=
    { toFun := fun z ↦ ⟨sqToBallMap z.val, sqToBallMap_mem_closedBall z.property⟩
      invFun := fun w ↦ ⟨ballToSqMap w.val, ballToSqMap_mem_unitSquare w.property⟩
      left_inv := fun z ↦ Subtype.ext (ballToSqMap_sqToBallMap z.val)
      right_inv := fun w ↦ Subtype.ext (sqToBallMap_ballToSqMap w.val) })
    ((continuous_sqToBallMap.comp continuous_subtypeVal).subtype_mk _)

private lemma norm_unitSquareHomeomorphClosedBall_eq_one_iff (z : unitSquare) :
    ‖(unitSquareHomeomorphClosedBall z : ℂ)‖ = 1 ↔ z.val ∈ unitSquareBoundarySet := by
  change ‖sqToBallMap z.val‖ = 1 ↔ z.val ∈ unitSquare ∧
    (z.val.re = 0 ∨ z.val.re = 1 ∨ z.val.im = 0 ∨ z.val.im = 1)
  rw [norm_sqToBallMap]
  have hz := mem_unitSquare_iff.mp z.property
  have h1 : |(sqShift z.val).re| ≤ 1 := by
    rw [sqShift_re, abs_le]; constructor <;> linarith [hz.1.1, hz.1.2]
  have h2 : |(sqShift z.val).im| ≤ 1 := by
    rw [sqShift_im, abs_le]; constructor <;> linarith [hz.2.1, hz.2.2]
  have ha : ∀ x : ℝ, x ∈ Icc (0 : ℝ) 1 → (|2 * x - 1| = 1 ↔ x = 0 ∨ x = 1) :=
    fun x _ ↦ ⟨fun h ↦ (eq_or_eq_neg_of_abs_eq h).elim (fun h' ↦ Or.inr (by linarith))
      (fun h' ↦ Or.inl (by linarith)), by rintro (rfl | rfl) <;> norm_num⟩
  constructor
  · intro hmax; unfold sqInfNorm at hmax; refine ⟨z.property, ?_⟩
    rcases max_choice |(sqShift z.val).re| |(sqShift z.val).im| with hm | hm
    · rw [hm, sqShift_re] at hmax
      exact ((ha z.val.re hz.1).mp hmax).elim Or.inl (Or.inr ∘ Or.inl)
    · rw [hm, sqShift_im] at hmax
      exact ((ha z.val.im hz.2).mp hmax).elim
        (Or.inr ∘ Or.inr ∘ Or.inl) (Or.inr ∘ Or.inr ∘ Or.inr)
  · rintro ⟨_, h | h | h | h⟩
    · exact le_antisymm (max_le h1 h2)
        (le_max_of_le_left (by rw [sqShift_re]; exact ((ha z.val.re hz.1).mpr (Or.inl h)).ge))
    · exact le_antisymm (max_le h1 h2)
        (le_max_of_le_left (by rw [sqShift_re]; exact ((ha z.val.re hz.1).mpr (Or.inr h)).ge))
    · exact le_antisymm (max_le h1 h2)
        (le_max_of_le_right (by rw [sqShift_im]; exact ((ha z.val.im hz.2).mpr (Or.inl h)).ge))
    · exact le_antisymm (max_le h1 h2)
        (le_max_of_le_right (by rw [sqShift_im]; exact ((ha z.val.im hz.2).mpr (Or.inr h)).ge))

theorem mem_unitSquare_of_bot (s : I) : ((s : ℝ) : ℂ) ∈ unitSquare := by
  rw [mem_unitSquare_iff]; exact ⟨s.property, by simp⟩

theorem mem_unitSquare_of_top (s : I) : ((s : ℝ) : ℂ) + Complex.I ∈ unitSquare := by
  rw [mem_unitSquare_iff]; exact ⟨by simp [s.property], by simp⟩

theorem mem_unitSquare_of_lft (t : I) : ((t : ℝ) : ℂ) * Complex.I ∈ unitSquare := by
  rw [mem_unitSquare_iff]; exact ⟨by simp, by simp [t.property]⟩

theorem mem_unitSquare_of_rgt (t : I) : 1 + ((t : ℝ) : ℂ) * Complex.I ∈ unitSquare := by
  rw [mem_unitSquare_iff]; exact ⟨by simp, by simp [t.property]⟩

/-- **Four-sided Jordan domain parametrization**: given four injective planar paths forming the
sides of a Jordan curve `J`, produces a homeomorphism `unitSquare ≃ₜ filledHull J` matching the
four sides of `unitSquare` to the four paths and carrying `openUnitSquare` into `jordanInside J`. -/
theorem exists_homeomorph_unitSquare_filledHull_fourSides
    {a₁ b₁ a₂ b₂ : ℂ} {bot : Path a₁ b₁} {top : Path a₂ b₂}
    {lft : Path a₁ a₂} {rgt : Path b₁ b₂}
    (hbot : Function.Injective bot) (htop : Function.Injective top)
    (hlft : Function.Injective lft) (hrgt : Function.Injective rgt)
    (hbl : range bot ∩ range lft = {a₁}) (hbr : range bot ∩ range rgt = {b₁})
    (htl : range top ∩ range lft = {a₂}) (htr : range top ∩ range rgt = {b₂})
    (hbt : Disjoint (range bot) (range top)) (hlr : Disjoint (range lft) (range rgt))
    (hJ : IsJordanCurve (range bot ∪ range top ∪ range lft ∪ range rgt)) :
    ∃ G : unitSquare ≃ₜ filledHull (range bot ∪ range top ∪ range lft ∪ range rgt),
      (∀ s : I, (G ⟨(s : ℝ), mem_unitSquare_of_bot s⟩ : ℂ) = bot s) ∧
      (∀ s : I, (G ⟨(s : ℝ) + Complex.I, mem_unitSquare_of_top s⟩ : ℂ) = top s) ∧
      (∀ t : I, (G ⟨(t : ℝ) * Complex.I, mem_unitSquare_of_lft t⟩ : ℂ) = lft t) ∧
      (∀ t : I, (G ⟨1 + (t : ℝ) * Complex.I, mem_unitSquare_of_rgt t⟩ : ℂ) = rgt t) ∧
      (∀ z : unitSquare, z.val ∈ openUnitSquare →
        (G z : ℂ) ∈ jordanInside (range bot ∪ range top ∪ range lft ∪ range rgt)) := by
  classical
  set J := range bot ∪ range top ∪ range lft ∪ range rgt
  let clamp : ℝ → I := projIcc 0 1 zero_le_one
  let bdyFun : ℂ → ℂ := fun z ↦
    if z.im = 0 then bot (clamp z.re)
    else if z.im = 1 then top (clamp z.re)
    else if z.re = 0 then lft (clamp z.im)
    else rgt (clamp z.im)
  have hclamp : ∀ t : I, clamp (t : ℝ) = t := fun t ↦ projIcc_of_mem zero_le_one t.property
  have hbdy_bot : ∀ s : I, bdyFun (s : ℝ) = bot s := fun s ↦ by
    simp [bdyFun, hclamp]
  have hbdy_top : ∀ s : I, bdyFun ((s : ℝ) + Complex.I) = top s := fun s ↦ by
    simp [bdyFun, hclamp]
  have hbdy_lft : ∀ t : I, bdyFun ((t : ℝ) * Complex.I) = lft t := fun t ↦ by
    dsimp only [bdyFun]
    simp only [mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re, mul_zero, add_zero, mul_re,
      sub_self]
    split_ifs with h0 h1
    · have ht : t = 0 := Subtype.ext h0
      subst ht; simp [clamp, bot.source, lft.source]
    · have ht : t = 1 := Subtype.ext h1
      subst ht; simp [clamp, top.source, lft.target]
    · rw [hclamp]
  have hbdy_rgt : ∀ t : I, bdyFun (1 + (t : ℝ) * Complex.I) = rgt t := fun t ↦ by
    dsimp only [bdyFun]
    simp only [add_im, one_im, mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re, mul_zero,
      add_zero, zero_add, add_re, one_re, mul_re, sub_self]
    split_ifs with h0 h1 h2
    · have ht : t = 0 := Subtype.ext h0
      subst ht; simp [clamp, bot.target, rgt.source]
    · have ht : t = 1 := Subtype.ext h1
      subst ht; simp [clamp, top.target, rgt.target]
    · norm_num at h2
    · rw [hclamp]
  have hbdy_eq_bot : ∀ (z : ℂ) (hz : z ∈ unitSquare), z.im = 0 →
      bdyFun z = bot ⟨z.re, (mem_unitSquare_iff.mp hz).1⟩ := by
    intro z hz him
    have hzeq : z = ((⟨z.re, (mem_unitSquare_iff.mp hz).1⟩ : I) : ℂ) :=
      Complex.ext (by simp) (by simp [him])
    conv_lhs => rw [hzeq]
    exact hbdy_bot _
  have hbdy_eq_top : ∀ (z : ℂ) (hz : z ∈ unitSquare), z.im = 1 →
      bdyFun z = top ⟨z.re, (mem_unitSquare_iff.mp hz).1⟩ := by
    intro z hz him
    have hzeq : z = ((⟨z.re, (mem_unitSquare_iff.mp hz).1⟩ : I) : ℂ) + Complex.I :=
      Complex.ext (by simp) (by simp [him])
    conv_lhs => rw [hzeq]
    exact hbdy_top _
  have hbdy_eq_lft : ∀ (z : ℂ) (hz : z ∈ unitSquare), z.re = 0 →
      bdyFun z = lft ⟨z.im, (mem_unitSquare_iff.mp hz).2⟩ := by
    intro z hz hre
    have hzeq : z = ((⟨z.im, (mem_unitSquare_iff.mp hz).2⟩ : I) : ℂ) * Complex.I :=
      Complex.ext (by simp [hre]) (by simp)
    conv_lhs => rw [hzeq]
    exact hbdy_lft _
  have hbdy_eq_rgt : ∀ (z : ℂ) (hz : z ∈ unitSquare), z.re = 1 →
      bdyFun z = rgt ⟨z.im, (mem_unitSquare_iff.mp hz).2⟩ := by
    intro z hz hre
    have hzeq : z = 1 + ((⟨z.im, (mem_unitSquare_iff.mp hz).2⟩ : I) : ℂ) * Complex.I :=
      Complex.ext (by simp [hre]) (by simp)
    conv_lhs => rw [hzeq]
    exact hbdy_rgt _
  have hbdy_mem : ∀ z ∈ unitSquareBoundarySet, bdyFun z ∈ J := by
    rintro z ⟨hz, hre0 | hre1 | him0 | him1⟩
    · rw [hbdy_eq_lft z hz hre0]; exact Or.inl (Or.inr (mem_range_self _))
    · rw [hbdy_eq_rgt z hz hre1]; exact Or.inr (mem_range_self _)
    · rw [hbdy_eq_bot z hz him0]; exact Or.inl (Or.inl (Or.inl (mem_range_self _)))
    · rw [hbdy_eq_top z hz him1]; exact Or.inl (Or.inl (Or.inr (mem_range_self _)))
  have hcl_sq : IsClosed unitSquare := isCompact_unitSquare.isClosed
  have hbdy_cont : ContinuousOn bdyFun unitSquareBoundarySet := by
    let S_bot : Set ℂ := unitSquare ∩ {z | z.im = 0}
    let S_top : Set ℂ := unitSquare ∩ {z | z.im = 1}
    let S_lft : Set ℂ := unitSquare ∩ {z | z.re = 0}
    let S_rgt : Set ℂ := unitSquare ∩ {z | z.re = 1}
    have hcov : unitSquareBoundarySet = (S_bot ∪ S_top) ∪ (S_lft ∪ S_rgt) := by
      ext z; simp only [unitSquareBoundarySet, S_bot, S_top, S_lft, S_rgt, mem_ofPred_eq,
        mem_union, mem_inter_iff]; tauto
    rw [hcov]
    have hc1 : ContinuousOn bdyFun S_bot :=
      (bot.continuous.comp (continuous_projIcc.comp Complex.continuous_re)).continuousOn.congr
        fun z hz ↦ by
          rw [hbdy_eq_bot z hz.1 hz.2]
          exact congrArg bot (projIcc_of_mem zero_le_one (mem_unitSquare_iff.mp hz.1).1).symm
    have hc2 : ContinuousOn bdyFun S_top :=
      (top.continuous.comp (continuous_projIcc.comp Complex.continuous_re)).continuousOn.congr
        fun z hz ↦ by
          rw [hbdy_eq_top z hz.1 hz.2]
          exact congrArg top (projIcc_of_mem zero_le_one (mem_unitSquare_iff.mp hz.1).1).symm
    have hc3 : ContinuousOn bdyFun S_lft :=
      (lft.continuous.comp (continuous_projIcc.comp Complex.continuous_im)).continuousOn.congr
        fun z hz ↦ by
          rw [hbdy_eq_lft z hz.1 hz.2]
          exact congrArg lft (projIcc_of_mem zero_le_one (mem_unitSquare_iff.mp hz.1).2).symm
    have hc4 : ContinuousOn bdyFun S_rgt :=
      (rgt.continuous.comp (continuous_projIcc.comp Complex.continuous_im)).continuousOn.congr
        fun z hz ↦ by
          rw [hbdy_eq_rgt z hz.1 hz.2]
          exact congrArg rgt (projIcc_of_mem zero_le_one (mem_unitSquare_iff.mp hz.1).2).symm
    have h1 : IsClosed S_bot := hcl_sq.inter (isClosed_eq Complex.continuous_im continuous_const)
    have h2 : IsClosed S_top := hcl_sq.inter (isClosed_eq Complex.continuous_im continuous_const)
    have h3 : IsClosed S_lft := hcl_sq.inter (isClosed_eq Complex.continuous_re continuous_const)
    have h4 : IsClosed S_rgt := hcl_sq.inter (isClosed_eq Complex.continuous_re continuous_const)
    exact (hc1.union_of_isClosed hc2 h1 h2).union_of_isClosed
      (hc3.union_of_isClosed hc4 h3 h4) (h1.union h2) (h3.union h4)
  have hbdy_inj : InjOn bdyFun unitSquareBoundarySet := by
    intro z₁ ⟨hz₁, h₁⟩ z₂ ⟨hz₂, h₂⟩ heq
    have c_bl : ∀ s t : I, bot s = lft t → (s : ℝ) = 0 ∧ (t : ℝ) = 0 := fun s t h ↦ by
      have ha : bot s = a₁ := by
        have hm : bot s ∈ range bot ∩ range lft :=
          ⟨mem_range_self s, h ▸ mem_range_self t⟩
        rwa [hbl, mem_singleton_iff] at hm
      exact ⟨congrArg Subtype.val (hbot (ha.trans bot.source.symm)),
        congrArg Subtype.val (hlft (h.symm.trans (ha.trans lft.source.symm)))⟩
    have c_br : ∀ s t : I, bot s = rgt t → (s : ℝ) = 1 ∧ (t : ℝ) = 0 := fun s t h ↦ by
      have hb : bot s = b₁ := by
        have hm : bot s ∈ range bot ∩ range rgt :=
          ⟨mem_range_self s, h ▸ mem_range_self t⟩
        rwa [hbr, mem_singleton_iff] at hm
      exact ⟨congrArg Subtype.val (hbot (hb.trans bot.target.symm)),
        congrArg Subtype.val (hrgt (h.symm.trans (hb.trans rgt.source.symm)))⟩
    have c_tl : ∀ s t : I, top s = lft t → (s : ℝ) = 0 ∧ (t : ℝ) = 1 := fun s t h ↦ by
      have ha : top s = a₂ := by
        have hm : top s ∈ range top ∩ range lft :=
          ⟨mem_range_self s, h ▸ mem_range_self t⟩
        rwa [htl, mem_singleton_iff] at hm
      exact ⟨congrArg Subtype.val (htop (ha.trans top.source.symm)),
        congrArg Subtype.val (hlft (h.symm.trans (ha.trans lft.target.symm)))⟩
    have c_tr : ∀ s t : I, top s = rgt t → (s : ℝ) = 1 ∧ (t : ℝ) = 1 := fun s t h ↦ by
      have hb : top s = b₂ := by
        have hm : top s ∈ range top ∩ range rgt :=
          ⟨mem_range_self s, h ▸ mem_range_self t⟩
        rwa [htr, mem_singleton_iff] at hm
      exact ⟨congrArg Subtype.val (htop (hb.trans top.target.symm)),
        congrArg Subtype.val (hrgt (h.symm.trans (hb.trans rgt.target.symm)))⟩
    rcases h₁ with hr₁ | hr₁ | hi₁ | hi₁
    all_goals rcases h₂ with hr₂ | hr₂ | hi₂ | hi₂
    · rw [hbdy_eq_lft z₁ hz₁ hr₁, hbdy_eq_lft z₂ hz₂ hr₂] at heq
      exact Complex.ext (hr₁.trans hr₂.symm) (congrArg Subtype.val (hlft heq))
    · rw [hbdy_eq_lft z₁ hz₁ hr₁, hbdy_eq_rgt z₂ hz₂ hr₂] at heq
      exact (disjoint_left.mp hlr (mem_range_self _) ⟨_, heq.symm⟩).elim
    · rw [hbdy_eq_lft z₁ hz₁ hr₁, hbdy_eq_bot z₂ hz₂ hi₂] at heq
      obtain ⟨h2, h1⟩ := c_bl _ _ heq.symm
      exact Complex.ext (hr₁.trans h2.symm) (h1.trans hi₂.symm)
    · rw [hbdy_eq_lft z₁ hz₁ hr₁, hbdy_eq_top z₂ hz₂ hi₂] at heq
      obtain ⟨h2, h1⟩ := c_tl _ _ heq.symm
      exact Complex.ext (hr₁.trans h2.symm) (h1.trans hi₂.symm)
    · rw [hbdy_eq_rgt z₁ hz₁ hr₁, hbdy_eq_lft z₂ hz₂ hr₂] at heq
      exact (disjoint_left.mp hlr ⟨_, heq.symm⟩ (mem_range_self _)).elim
    · rw [hbdy_eq_rgt z₁ hz₁ hr₁, hbdy_eq_rgt z₂ hz₂ hr₂] at heq
      exact Complex.ext (hr₁.trans hr₂.symm) (congrArg Subtype.val (hrgt heq))
    · rw [hbdy_eq_rgt z₁ hz₁ hr₁, hbdy_eq_bot z₂ hz₂ hi₂] at heq
      obtain ⟨h2, h1⟩ := c_br _ _ heq.symm
      exact Complex.ext (hr₁.trans h2.symm) (h1.trans hi₂.symm)
    · rw [hbdy_eq_rgt z₁ hz₁ hr₁, hbdy_eq_top z₂ hz₂ hi₂] at heq
      obtain ⟨h2, h1⟩ := c_tr _ _ heq.symm
      exact Complex.ext (hr₁.trans h2.symm) (h1.trans hi₂.symm)
    · rw [hbdy_eq_bot z₁ hz₁ hi₁, hbdy_eq_lft z₂ hz₂ hr₂] at heq
      obtain ⟨h1, h2⟩ := c_bl _ _ heq
      exact Complex.ext (h1.trans hr₂.symm) (hi₁.trans h2.symm)
    · rw [hbdy_eq_bot z₁ hz₁ hi₁, hbdy_eq_rgt z₂ hz₂ hr₂] at heq
      obtain ⟨h1, h2⟩ := c_br _ _ heq
      exact Complex.ext (h1.trans hr₂.symm) (hi₁.trans h2.symm)
    · rw [hbdy_eq_bot z₁ hz₁ hi₁, hbdy_eq_bot z₂ hz₂ hi₂] at heq
      exact Complex.ext (congrArg Subtype.val (hbot heq)) (hi₁.trans hi₂.symm)
    · rw [hbdy_eq_bot z₁ hz₁ hi₁, hbdy_eq_top z₂ hz₂ hi₂] at heq
      exact (disjoint_left.mp hbt (mem_range_self _) ⟨_, heq.symm⟩).elim
    · rw [hbdy_eq_top z₁ hz₁ hi₁, hbdy_eq_lft z₂ hz₂ hr₂] at heq
      obtain ⟨h1, h2⟩ := c_tl _ _ heq
      exact Complex.ext (h1.trans hr₂.symm) (hi₁.trans h2.symm)
    · rw [hbdy_eq_top z₁ hz₁ hi₁, hbdy_eq_rgt z₂ hz₂ hr₂] at heq
      obtain ⟨h1, h2⟩ := c_tr _ _ heq
      exact Complex.ext (h1.trans hr₂.symm) (hi₁.trans h2.symm)
    · rw [hbdy_eq_top z₁ hz₁ hi₁, hbdy_eq_bot z₂ hz₂ hi₂] at heq
      exact (disjoint_left.mp hbt ⟨_, heq.symm⟩ (mem_range_self _)).elim
    · rw [hbdy_eq_top z₁ hz₁ hi₁, hbdy_eq_top z₂ hz₂ hi₂] at heq
      exact Complex.ext (congrArg Subtype.val (htop heq)) (hi₁.trans hi₂.symm)
  have hbdy_surj : SurjOn bdyFun unitSquareBoundarySet J := by
    rintro w (((⟨s, rfl⟩ | ⟨s, rfl⟩) | ⟨t, rfl⟩) | ⟨t, rfl⟩)
    · exact ⟨(s : ℝ), ⟨mem_unitSquare_of_bot s,
        Or.inr (Or.inr (Or.inl (by simp)))⟩, hbdy_bot s⟩
    · exact ⟨(s : ℝ) + Complex.I,
        ⟨mem_unitSquare_of_top s, Or.inr (Or.inr (Or.inr (by simp)))⟩, hbdy_top s⟩
    · exact ⟨(t : ℝ) * Complex.I,
        ⟨mem_unitSquare_of_lft t, Or.inl (by simp)⟩, hbdy_lft t⟩
    · exact ⟨1 + (t : ℝ) * Complex.I,
        ⟨mem_unitSquare_of_rgt t, Or.inr (Or.inl (by simp))⟩, hbdy_rgt t⟩
  have hcl_bdy : IsClosed unitSquareBoundarySet := by
    have : unitSquareBoundarySet = unitSquare ∩
        ({z : ℂ | z.re = 0} ∪ {z | z.re = 1} ∪ {z | z.im = 0} ∪ {z | z.im = 1}) := by
      ext z; simp [unitSquareBoundarySet]; tauto
    rw [this]
    exact hcl_sq.inter ((((isClosed_eq Complex.continuous_re continuous_const).union
      (isClosed_eq Complex.continuous_re continuous_const)).union
      (isClosed_eq Complex.continuous_im continuous_const)).union
      (isClosed_eq Complex.continuous_im continuous_const))
  have hcomp_bdy : IsCompact unitSquareBoundarySet :=
    isCompact_unitSquare.of_isClosed_subset hcl_bdy fun _ hz ↦ hz.1
  let _ : CompactSpace unitSquareBoundarySet := isCompact_iff_compactSpace.mp hcomp_bdy
  have hbij : BijOn bdyFun unitSquareBoundarySet J := ⟨hbdy_mem, hbdy_inj, hbdy_surj⟩
  let B : unitSquareBoundarySet ≃ₜ J :=
    Continuous.homeoOfEquivCompactToT2 (f := hbij.equiv bdyFun)
      (hbdy_cont.mapsToRestrict hbij.mapsTo)
  obtain ⟨e, heS, heB, heD⟩ := hJ.exists_homeomorph_image_sphere
  let eS : Metric.sphere (0 : ℂ) 1 ≃ₜ J :=
    (e.image (Metric.sphere 0 1)).trans (Homeomorph.setCongr heS)
  let eD : closedBall (0 : ℂ) 1 ≃ₜ filledHull J :=
    (e.image (closedBall 0 1)).trans (Homeomorph.setCongr heD)
  let QS : unitSquareBoundarySet ≃ₜ Metric.sphere (0 : ℂ) 1 :=
    { toFun := fun z ↦ ⟨(unitSquareHomeomorphClosedBall ⟨z.val, z.property.1⟩ : ℂ),
        mem_sphere_zero_iff_norm.mpr
          ((norm_unitSquareHomeomorphClosedBall_eq_one_iff ⟨z.val, z.property.1⟩).mpr z.property)⟩
      invFun := fun u ↦
        ⟨(unitSquareHomeomorphClosedBall.symm ⟨u.val, sphere_subset_closedBall u.property⟩ : ℂ),
          (norm_unitSquareHomeomorphClosedBall_eq_one_iff _).mp (by
            have := congrArg Subtype.val
              (unitSquareHomeomorphClosedBall.apply_symm_apply
                ⟨u.val, sphere_subset_closedBall u.property⟩)
            rw [this]; exact mem_sphere_zero_iff_norm.mp u.property)⟩
      left_inv := fun z ↦ Subtype.ext (by
        dsimp only
        exact congrArg Subtype.val
          (unitSquareHomeomorphClosedBall.symm_apply_apply ⟨z.val, z.property.1⟩))
      right_inv := fun u ↦ Subtype.ext (by
        dsimp only
        exact congrArg Subtype.val
          (unitSquareHomeomorphClosedBall.apply_symm_apply ⟨u.val, sphere_subset_closedBall
              u.property⟩))
      continuous_toFun :=
        (continuous_subtypeVal.comp
          (unitSquareHomeomorphClosedBall.continuous.comp
            (continuous_subtypeVal.subtype_mk
              fun z : unitSquareBoundarySet ↦ z.property.1))).subtype_mk _
      continuous_invFun :=
        (continuous_subtypeVal.comp
          (unitSquareHomeomorphClosedBall.symm.continuous.comp
            (continuous_subtypeVal.subtype_mk fun u : Metric.sphere (0 : ℂ) 1 ↦
              sphere_subset_closedBall u.property))).subtype_mk _ }
  let circPerm : Metric.sphere (0 : ℂ) 1 ≃ₜ Metric.sphere (0 : ℂ) 1 :=
    (QS.symm.trans B).trans eS.symm
  let coneD : closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : ℂ) 1 :=
    { toFun := fun w ↦ ⟨circPerm.sphereCone w.val,
        mem_closedBall_zero_iff.mpr (by
          rw [circPerm.norm_sphereCone_apply]; exact mem_closedBall_zero_iff.mp w.property)⟩
      invFun := fun w ↦ ⟨circPerm.sphereCone.symm w.val,
        mem_closedBall_zero_iff.mpr (by
          rw [circPerm.sphereCone_symm, circPerm.symm.norm_sphereCone_apply]
          exact mem_closedBall_zero_iff.mp w.property)⟩
      left_inv := fun w ↦ Subtype.ext (circPerm.sphereCone.symm_apply_apply w.val)
      right_inv := fun w ↦ Subtype.ext (circPerm.sphereCone.apply_symm_apply w.val)
      continuous_toFun := (circPerm.sphereCone.continuous.comp continuous_subtypeVal).subtype_mk _
      continuous_invFun :=
        (circPerm.sphereCone.symm.continuous.comp continuous_subtypeVal).subtype_mk _ }
  let G : unitSquare ≃ₜ filledHull J := (unitSquareHomeomorphClosedBall.trans coneD).trans eD
  have hG_bdy : ∀ (z : unitSquare) (hz : z.val ∈ unitSquareBoundarySet),
      (G z : ℂ) = bdyFun z.val := by
    intro z hz
    change e (coneD (unitSquareHomeomorphClosedBall z) : ℂ) = bdyFun z.val
    have h1 : (coneD (unitSquareHomeomorphClosedBall z) : ℂ) =
        (circPerm (QS ⟨z.val, hz⟩) : ℂ) :=
      circPerm.sphereCone_apply_coe (QS ⟨z.val, hz⟩)
    rw [h1]
    exact congrArg Subtype.val
      (show eS (circPerm (QS ⟨z.val, hz⟩)) = B ⟨z.val, hz⟩ by simp [circPerm])
  refine ⟨G,
    fun s ↦ (hG_bdy _ ⟨mem_unitSquare_of_bot s, Or.inr (Or.inr (Or.inl (by simp)))⟩).trans
      (hbdy_bot s),
    fun s ↦ (hG_bdy _ ⟨mem_unitSquare_of_top s, Or.inr (Or.inr (Or.inr (by simp)))⟩).trans
      (hbdy_top s),
    fun t ↦ (hG_bdy _ ⟨mem_unitSquare_of_lft t, Or.inl (by simp)⟩).trans (hbdy_lft t),
    fun t ↦ (hG_bdy _ ⟨mem_unitSquare_of_rgt t, Or.inr (Or.inl (by simp))⟩).trans
      (hbdy_rgt t),
    fun z hzopen ↦ ?_⟩
  rw [mem_openUnitSquare_iff] at hzopen
  have hnot_bdy : z.val ∉ unitSquareBoundarySet := by
    rintro ⟨_, h | h | h | h⟩ <;> linarith [hzopen.1.1, hzopen.1.2, hzopen.2.1, hzopen.2.2]
  have hnorm_lt : ‖(unitSquareHomeomorphClosedBall z : ℂ)‖ < 1 := by
    have hle : ‖(unitSquareHomeomorphClosedBall z : ℂ)‖ ≤ 1 :=
      mem_closedBall_zero_iff.mp (unitSquareHomeomorphClosedBall z).property
    exact lt_of_le_of_ne hle fun h ↦
      hnot_bdy ((norm_unitSquareHomeomorphClosedBall_eq_one_iff z).mp h)
  have hcone_lt : ‖(coneD (unitSquareHomeomorphClosedBall z) : ℂ)‖ < 1 := by
    change ‖circPerm.sphereCone (unitSquareHomeomorphClosedBall z : ℂ)‖ < 1
    rwa [circPerm.norm_sphereCone_apply]
  have hmem : (G z : ℂ) ∈ e '' ball 0 1 :=
    ⟨(coneD (unitSquareHomeomorphClosedBall z) : ℂ), mem_ball_zero_iff.mpr hcone_lt, rfl⟩
  rwa [heB, ← jordanInside_def] at hmem

end FourSidedSquare

/-! ### 2. Lifting Spanning Arcs and Annulus Crossing Separation -/

section AnnulusCrossing

private lemma annulusMap_formula {r₁ r₂ : ℝ} (hr₁ : 0 < r₁)
    (hr₁₂ : r₁ < r₂) {z : ℂ} (hz : 0 ≤ z.im) :
    annulusMap r₁ r₂ z =
      ((r₁ + (r₂ - r₁) * z.im : ℝ) : ℂ) *
        Complex.exp (2 * π * Complex.I * (z.re : ℂ)) := by
  have hnorm := norm_annulusMap hr₁ hr₁₂ hz
  have hdiv := annulusMap_div_norm hr₁ hr₁₂ hz
  have hpos : (‖annulusMap r₁ r₂ z‖ : ℂ) ≠ 0 := by
    rw [hnorm]; exact Complex.ofReal_ne_zero.mpr (by nlinarith)
  have hval : annulusMap r₁ r₂ z =
      (‖annulusMap r₁ r₂ z‖ : ℂ) * Complex.exp (2 * π * Complex.I * (z.re : ℂ)) := by
    rw [← hdiv, mul_div_cancel₀ _ hpos]
  rw [hval, hnorm]

private lemma exists_lift_annulusMap {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂)
    (α : C(I, ℂ)) (hα_ann : ∀ t, α t ∈ closedAnnulus r₁ r₂) :
    ∃ α' : C(I, ℂ),
      (∀ t, annulusMap r₁ r₂ (α' t) = α t) ∧
      (∀ t, (α' t).im = (‖α t‖ - r₁) / (r₂ - r₁)) ∧
      (α' 0).re ∈ Ico (0 : ℝ) 1 := by
  have hne : ∀ t, α t ≠ 0 := fun t h ↦ by
    have := (mem_closedAnnulus_iff.mp (hα_ann t)).1
    rw [h, norm_zero] at this; linarith
  let u := dirPath (⟨α, rfl, rfl⟩ : Path (α 0) (α 1)) hne
  obtain ⟨θ, hθ⟩ := Circle.exists_lift u
  let shift : ℤ := ⌊θ 0 / (2 * π)⌋
  let f : I → ℂ := fun t ↦
    ((θ t / (2 * π) - (shift : ℝ) : ℝ) : ℂ) +
      (((‖α t‖ - r₁) / (r₂ - r₁) : ℝ) : ℂ) * Complex.I
  have hf_cont : Continuous f := by
    dsimp only [f]
    fun_prop
  have hre_f : ∀ t : I, (f t).re = θ t / (2 * π) - (shift : ℝ) := fun t ↦ by
    dsimp only [f]
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_zero,
      add_zero]
  have him_f : ∀ t : I, (f t).im = (‖α t‖ - r₁) / (r₂ - r₁) := fun t ↦ by
    dsimp only [f]
    simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero, add_zero,
      zero_add]
  refine ⟨⟨f, hf_cont⟩, fun t ↦ ?_, him_f, ?_⟩
  · change annulusMap r₁ r₂ (f t) = α t
    have him := him_f t
    have him_nn : 0 ≤ (f t).im := by
      rw [him]; exact div_nonneg (sub_nonneg.mpr (mem_closedAnnulus_iff.mp (hα_ann t)).1)
        (sub_pos.mpr hr₁₂).le
    rw [annulusMap_formula hr₁ hr₁₂ him_nn, him, hre_f t]
    have hr : r₁ + (r₂ - r₁) * ((‖α t‖ - r₁) / (r₂ - r₁)) = ‖α t‖ := by
      field_simp [(sub_pos.mpr hr₁₂).ne']; ring
    rw [hr]
    have hexp : Complex.exp (2 * π * Complex.I * ((θ t / (2 * π) - (shift : ℝ) : ℝ) : ℂ)) =
        Complex.exp ((θ t : ℂ) * Complex.I) := by
      have harg : 2 * π * Complex.I * ((θ t / (2 * π) - (shift : ℝ) : ℝ) : ℂ) =
          (θ t : ℂ) * Complex.I + ((-shift : ℤ) : ℂ) * (2 * π * Complex.I) := by
        push_cast; field_simp [Real.pi_ne_zero]; ring
      rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    rw [hexp]
    have hu_t : Complex.exp ((θ t : ℂ) * Complex.I) = α t / ‖α t‖ := by
      have := congrArg Subtype.val (hθ t)
      simpa [Circle.coe_exp, u, coe_dirPath_apply] using this
    rw [hu_t, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hne t)))]
  · change (f 0).re ∈ Ico (0 : ℝ) 1
    rw [hre_f 0, mem_Ico]
    exact ⟨sub_nonneg.mpr (Int.floor_le _), sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one _)⟩

private lemma exists_concat_path_fin {X : Type*} [TopologicalSpace X] :
    ∀ (n : ℕ) (c : ℕ → X) (η : ∀ k < n, Path (c k) (c (k + 1))),
      0 < n →
      (∀ k hk, Function.Injective (η k hk)) →
      (∀ k l hk hl, k < l → range (η k hk) ∩ range (η l hl) ⊆
        if l = k + 1 then {c (k + 1)} else ∅) →
      ∃ γ : Path (c 0) (c n), Function.Injective γ ∧
        range γ = ⋃ (k : Fin n), range (η k.val k.isLt) := by
  intro n
  induction n with
  | zero => intro _ _ h0; omega
  | succ m ih =>
    intro c η _ hinj hmeet
    cases m with
    | zero =>
      refine ⟨η 0 (by omega), hinj 0 (by omega), ?_⟩
      ext x
      simp only [mem_iUnion]
      constructor
      · intro hx; exact ⟨⟨0, by omega⟩, hx⟩
      · rintro ⟨⟨k, hk⟩, hx⟩
        have : k = 0 := by omega
        subst this; exact hx
    | succ m' =>
      obtain ⟨γ_pre, hγ_inj, hγ_rng⟩ := ih c (fun k hk ↦ η k (by omega)) (by omega)
        (fun k hk ↦ hinj k (by omega)) (fun k l hk hl hkl ↦ hmeet k l (by omega) (by omega) hkl)
      let γ_last := η (m' + 1) (by omega)
      have hmeet_last : range γ_pre ∩ range γ_last = {c (m' + 1)} := by
        ext x
        simp only [mem_inter_iff, mem_singleton_iff, hγ_rng, mem_iUnion]
        constructor
        · rintro ⟨⟨⟨k, hk⟩, hxk⟩, hxl⟩
          have hsub := hmeet k (m' + 1) (by omega) (by omega) hk ⟨hxk, hxl⟩
          split_ifs at hsub with heq
          · rw [mem_singleton_iff] at hsub
            rw [hsub, heq]
          · exact hsub.elim
        · rintro rfl
          exact ⟨⟨⟨m', by omega⟩, ⟨1, (η m' (by omega)).target⟩⟩,
            ⟨0, γ_last.source⟩⟩
      refine ⟨γ_pre.trans γ_last,
        path_trans_injective hγ_inj (hinj (m' + 1) (by omega)) hmeet_last, ?_⟩
      rw [Path.trans_range, hγ_rng]
      ext x; simp only [mem_union, mem_iUnion]
      constructor
      · rintro (⟨⟨k, hk⟩, hx⟩ | hx)
        · exact ⟨⟨k, by omega⟩, hx⟩
        · exact ⟨⟨m' + 1, by omega⟩, hx⟩
      · rintro ⟨⟨k, hk⟩, hx⟩
        by_cases hlt : k < m' + 1
        · exact Or.inl ⟨⟨k, hlt⟩, hx⟩
        · have heq : k = m' + 1 := by omega
          subst heq; exact Or.inr hx

/-- **Annulus spanning-arc brick-wall separation**: given disjoint compact sets `B, T` containing
`sphere 0 r₁` and `sphere 0 r₂` respectively, and `p` pairwise disjoint simple arcs
`α_0, ..., α_{p-1}` spanning `closedAnnulus r₁ r₂` from `sphere 0 r₁` to `sphere 0 r₂`
whose open interiors avoid `B ∪ T`, constructs a Jordan curve `Γ ⊆ openAnnulus r₁ r₂`
enclosing `closedBall 0 r₁`, disjoint from `B ∪ T`, and meeting `⋃ k, range (α k)` in at most
the `p` midpoints `α k (1/2)`. -/
theorem exists_jordanCurve_annulus_crossing_spanning
    {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂)
    {B T : Set ℂ} (hB_comp : IsCompact B) (hT_comp : IsCompact T)
    (hinner : Metric.sphere (0 : ℂ) r₁ ⊆ B)
    (houter : Metric.sphere (0 : ℂ) r₂ ⊆ T)
    (hdisj : Disjoint B T)
    {p : ℕ} (α : Fin p → C(I, ℂ))
    (hα_inj : ∀ k, Function.Injective (α k))
    (hα_0 : ∀ k, α k 0 ∈ Metric.sphere (0 : ℂ) r₁)
    (hα_1 : ∀ k, α k 1 ∈ Metric.sphere (0 : ℂ) r₂)
    (hα_open : ∀ k, ∀ t ∈ Ioo (0 : I) 1, α k t ∈ openAnnulus r₁ r₂)
    (hα_disj : ∀ k l, k ≠ l → Disjoint (range (α k)) (range (α l)))
    (hα_B : ∀ k, ∀ t ∈ Ioo (0 : I) 1, α k t ∉ B)
    (hα_T : ∀ k, ∀ t ∈ Ioo (0 : I) 1, α k t ∉ T) :
    ∃ Γ : Set ℂ, IsJordanCurve Γ ∧ Γ ⊆ openAnnulus r₁ r₂ ∧
      closedBall (0 : ℂ) r₁ ⊆ jordanInside Γ ∧
      Disjoint Γ (B ∪ T) ∧
      Γ ∩ (⋃ k, range (α k)) ⊆
        range (fun k : Fin p ↦ α k ⟨1 / 2, by norm_num, by norm_num⟩) := by
  classical
  cases p with
  | zero =>
    obtain ⟨Γ, hJ, hopen, hin, hdisj_BT⟩ :=
      exists_jordanCurve_annulus_disjoint hr₁ hr₁₂ hB_comp hT_comp isCompact_empty
        hinner houter (by simpa using hdisj)
    refine ⟨Γ, hJ, hopen, hin, by simpa using hdisj_BT, ?_⟩
    simp
  | succ p' =>
    let p : ℕ := p' + 1
    have hp_pos : 0 < p := Nat.succ_pos p'
    have hα_ann : ∀ k : Fin p, ∀ t : I, α k t ∈ closedAnnulus r₁ r₂ := fun k t ↦ by
      by_cases h0 : t = 0
      · subst h0
        have := mem_sphere_zero_iff_norm.mp (hα_0 k)
        rw [mem_closedAnnulus_iff, this]; exact ⟨le_rfl, hr₁₂.le⟩
      · by_cases h1 : t = 1
        · subst h1
          have := mem_sphere_zero_iff_norm.mp (hα_1 k)
          rw [mem_closedAnnulus_iff, this]; exact ⟨hr₁₂.le, le_rfl⟩
        · have ho := mem_openAnnulus_iff.mp
            (hα_open k t ⟨lt_of_le_of_ne t.property.1 (Ne.symm h0), lt_of_le_of_ne t.property.2 h1⟩)
          rw [mem_closedAnnulus_iff]; exact ⟨ho.1.le, ho.2.le⟩
    have hlift : ∀ k : Fin p, ∃ α' : C(I, ℂ),
        (∀ t, annulusMap r₁ r₂ (α' t) = α k t) ∧
        (∀ t, (α' t).im = (‖α k t‖ - r₁) / (r₂ - r₁)) ∧
        (α' 0).re ∈ Ico (0 : ℝ) 1 :=
      fun k ↦ exists_lift_annulusMap hr₁ hr₁₂ (α k) (hα_ann k)
    let lift0 : Fin p → C(I, ℂ) := fun k ↦ (hlift k).choose
    have hlift_map : ∀ k t, annulusMap r₁ r₂ (lift0 k t) = α k t :=
      fun k ↦ (hlift k).choose_spec.1
    have hlift_im : ∀ k t, (lift0 k t).im = (‖α k t‖ - r₁) / (r₂ - r₁) :=
      fun k ↦ (hlift k).choose_spec.2.1
    have hlift_re0 : ∀ k, (lift0 k 0).re ∈ Ico (0 : ℝ) 1 :=
      fun k ↦ (hlift k).choose_spec.2.2
    have hlift_inj_re0 : Function.Injective fun k : Fin p ↦ (lift0 k 0).re := by
      intro k l hkl
      have himk : (lift0 k 0).im = 0 := by
        rw [hlift_im, mem_sphere_zero_iff_norm.mp (hα_0 k), sub_self, zero_div]
      have himl : (lift0 l 0).im = 0 := by
        rw [hlift_im, mem_sphere_zero_iff_norm.mp (hα_0 l), sub_self, zero_div]
      have h0eq : lift0 k 0 = lift0 l 0 := Complex.ext hkl (himk.trans himl.symm)
      have hαeq : α k 0 = α l 0 := by rw [← hlift_map, ← hlift_map, h0eq]
      by_contra hne
      exact disjoint_left.mp (hα_disj k l hne) (mem_range_self 0) (hαeq ▸ mem_range_self 0)
    let S_re : Finset ℝ := Finset.univ.image fun k : Fin p ↦ (lift0 k 0).re
    have hcard : S_re.card = p := by
      rw [Finset.card_image_of_injective _ hlift_inj_re0, Finset.card_fin]
    let e_ord : Fin p ≃o S_re := S_re.orderIsoOfFin hcard
    have hperm_ex : ∀ j : Fin p, ∃ k : Fin p, (lift0 k 0).re = (e_ord j : ℝ) := fun j ↦
      Finset.mem_image.mp (e_ord j).property |>.imp fun k hk ↦ hk.2
    let perm : Fin p → Fin p := fun j ↦ (hperm_ex j).choose
    have hperm_re : ∀ j : Fin p, (lift0 (perm j) 0).re = (e_ord j : ℝ) :=
      fun j ↦ (hperm_ex j).choose_spec
    have hperm_strict : StrictMono fun j : Fin p ↦ (lift0 (perm j) 0).re := fun i j hij ↦ by
      dsimp only
      rw [hperm_re i, hperm_re j]; exact e_ord.strictMono hij
    have hperm_inj : Function.Injective perm := fun i j hij ↦ by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h := hperm_strict hlt; dsimp only at h; rw [hij] at h; exact lt_irrefl _ h
      · have h := hperm_strict hgt; dsimp only at h; rw [hij] at h; exact lt_irrefl _ h
    let α_ord : Fin p → C(I, ℂ) := fun j ↦ lift0 (perm j)
    let idxMod (n : ℤ) : Fin p := ⟨(n % (p : ℤ)).toNat, by
      have hm := Int.emod_lt_of_pos n (Int.natCast_pos.mpr hp_pos)
      have hnn := Int.emod_nonneg n (Int.natCast_ne_zero.mpr hp_pos.ne')
      omega⟩
    let β : ℤ → C(I, ℂ) := fun n ↦
      ⟨fun t ↦ α_ord (idxMod n) t + ((n / (p : ℤ) : ℤ) : ℝ),
        (α_ord (idxMod n)).continuous.add continuous_const⟩
    have hβ_map : ∀ n t, annulusMap r₁ r₂ (β n t) = α (perm (idxMod n)) t := fun n t ↦ by
      change annulusMap r₁ r₂ (lift0 (perm (idxMod n)) t + ((n / (p : ℤ) : ℤ) : ℝ)) = _
      rw [annulusMap_add_int, hlift_map]
    have hβ_inj : ∀ n, Function.Injective (β n) := fun n s t hst ↦
      hα_inj (perm (idxMod n)) (by rw [← hβ_map n s, ← hβ_map n t, hst])
    have hβ0 : ∀ n, (β n 0).im = 0 := fun n ↦ by
      change (lift0 (perm (idxMod n)) 0 + ((n / (p : ℤ) : ℤ) : ℝ)).im = 0
      simp only [add_im, ofReal_im, add_zero, hlift_im, mem_sphere_zero_iff_norm.mp (hα_0 _),
        sub_self, zero_div]
    have hβ1 : ∀ n, (β n 1).im = 1 := fun n ↦ by
      change (lift0 (perm (idxMod n)) 1 + ((n / (p : ℤ) : ℤ) : ℝ)).im = 1
      simp only [add_im, ofReal_im, add_zero, hlift_im, mem_sphere_zero_iff_norm.mp (hα_1 _),
        div_self (sub_pos.mpr hr₁₂).ne']
    have hβ_open : ∀ n, ∀ t ∈ Ioo (0 : I) 1,
        (β n t).im ∈ Ioo (0 : ℝ) 1 := fun n t ht ↦ by
      change (lift0 (perm (idxMod n)) t + ((n / (p : ℤ) : ℤ) : ℝ)).im ∈ Ioo (0 : ℝ) 1
      simp only [add_im, ofReal_im, add_zero, hlift_im, mem_Ioo]
      have ho := mem_openAnnulus_iff.mp (hα_open (perm (idxMod n)) t ht)
      exact ⟨div_pos (sub_pos.mpr ho.1) (sub_pos.mpr hr₁₂),
        (div_lt_one (sub_pos.mpr hr₁₂)).mpr (by linarith [ho.2])⟩
    have hβ_disj : ∀ n m, n ≠ m → Disjoint (range (β n)) (range (β m)) := by
      intro n m hnm
      rw [disjoint_left]
      rintro z ⟨s, rfl⟩ ⟨t, ht⟩
      have hmap : α (perm (idxMod n)) s = α (perm (idxMod m)) t := by
        rw [← hβ_map n s, ← hβ_map m t, ht]
      have hidx : idxMod n = idxMod m := by
        by_contra hne
        exact disjoint_left.mp (hα_disj _ _ fun heq ↦ hne (hperm_inj heq))
          (mem_range_self s) (hmap ▸ mem_range_self t)
      have hst : s = t := by
        rw [hidx] at hmap; exact hα_inj _ hmap
      subst hst
      have hre := congrArg Complex.re ht
      change (α_ord (idxMod m) s).re + ((m / (p : ℤ) : ℤ) : ℝ) =
        (α_ord (idxMod n) s).re + ((n / (p : ℤ) : ℤ) : ℝ) at hre
      rw [hidx] at hre
      have hdiv : m / (p : ℤ) = n / (p : ℤ) :=
        Int.cast_injective (by linarith : ((m / (p : ℤ) : ℤ) : ℝ) = (n / (p : ℤ) : ℤ))
      have hmod : m % (p : ℤ) = n % (p : ℤ) := by
        have h1 := congrArg Fin.val hidx
        dsimp [idxMod] at h1
        have hmn := Int.emod_nonneg m (Int.natCast_ne_zero.mpr hp_pos.ne')
        have hnn := Int.emod_nonneg n (Int.natCast_ne_zero.mpr hp_pos.ne')
        omega
      have heq : m = n := by
        have hm := Int.emod_add_mul_ediv m (p : ℤ)
        have hn := Int.emod_add_mul_ediv n (p : ℤ)
        rw [hdiv, hmod] at hm
        linarith
      exact hnm heq.symm
    have hβ_bot : ∀ n m, n < m → (β n 0).re < (β m 0).re := by
      intro n m hnm
      change (lift0 (perm (idxMod n)) 0).re + ((n / (p : ℤ) : ℤ) : ℝ) <
        (lift0 (perm (idxMod m)) 0).re + ((m / (p : ℤ) : ℤ) : ℝ)
      have hdiv_le : n / (p : ℤ) ≤ m / (p : ℤ) :=
        Int.ediv_le_ediv (Int.natCast_pos.mpr hp_pos) hnm.le
      rcases lt_or_eq_of_le hdiv_le with hdiv_lt | hdiv_eq
      · have h1 : ((n / (p : ℤ) : ℤ) : ℝ) + 1 ≤ ((m / (p : ℤ) : ℤ) : ℝ) := by
          exact_mod_cast (by omega : n / (p : ℤ) + 1 ≤ m / (p : ℤ))
        have hr1 := hlift_re0 (perm (idxMod n))
        have hr2 := hlift_re0 (perm (idxMod m))
        linarith [hr1.2, hr2.1]
      · have hmod_lt : idxMod n < idxMod m := by
          have hm := Int.emod_add_mul_ediv m (p : ℤ)
          have hn := Int.emod_add_mul_ediv n (p : ℤ)
          rw [hdiv_eq] at hn
          have hmn := Int.emod_nonneg m (Int.natCast_ne_zero.mpr hp_pos.ne')
          have hnn := Int.emod_nonneg n (Int.natCast_ne_zero.mpr hp_pos.ne')
          change (n % (p : ℤ)).toNat < (m % (p : ℤ)).toNat
          omega
        have := hperm_strict hmod_lt
        rw [hdiv_eq]; linarith
    have hβ_top : ∀ n m, n < m → (β n 1).re < (β m 1).re := fun n m hnm ↦
      strip_spanning_arcs_top_lt (hβ_inj n) (hβ_inj m) (hβ0 n) (hβ1 n) (hβ_open n)
        (hβ0 m) (hβ1 m) (hβ_open m) (hβ_disj n m hnm.ne) (hβ_bot n m hnm)
    have hβ_shift : ∀ (n m : ℤ) (t : I), β (n + m * (p : ℤ)) t = β n t + (m : ℝ) := by
      intro n m t
      have hidx : idxMod (n + m * (p : ℤ)) = idxMod n := by
        apply Fin.ext; dsimp [idxMod]
        rw [Int.add_mul_emod_self_right]
      have hdiv : (n + m * (p : ℤ)) / (p : ℤ) = n / (p : ℤ) + m :=
        Int.add_mul_ediv_right n m (Int.natCast_ne_zero.mpr hp_pos.ne')
      change α_ord (idxMod (n + m * (p : ℤ))) t +
          (((n + m * (p : ℤ)) / (p : ℤ) : ℤ) : ℝ) =
        α_ord (idxMod n) t + ((n / (p : ℤ) : ℤ) : ℝ) + (m : ℝ)
      rw [hidx, hdiv]; push_cast; ring
    let Btilde : Set ℂ := annulusMap r₁ r₂ ⁻¹' B
    let Ttilde : Set ℂ := annulusMap r₁ r₂ ⁻¹' T
    have hBtilde_cl : IsClosed Btilde := hB_comp.isClosed.preimage (continuous_annulusMap r₁ r₂)
    have hTtilde_cl : IsClosed Ttilde := hT_comp.isClosed.preimage (continuous_annulusMap r₁ r₂)
    let mid : I := ⟨1 / 2, by norm_num, by norm_num⟩
    have hη_ex : ∀ k : ℕ, k < p →
        ∃ η : Path (β k mid) (β ((k : ℤ) + 1) mid),
          Function.Injective η ∧
          (∀ t ∈ Ioo (0 : I) 1,
            η t ∈ jordanInside (stripQuadBdy (β k) (β ((k : ℤ) + 1)))) ∧
          Disjoint (range η) (Btilde ∪ Ttilde) := by
      intro k _
      have hJk : IsJordanCurve (stripQuadBdy (β k) (β ((k : ℤ) + 1))) :=
        stripQuad_isJordanCurve (hβ_inj k) (hβ_inj ((k : ℤ) + 1)) (hβ0 k) (hβ1 k) (hβ_open k)
          (hβ0 ((k : ℤ) + 1)) (hβ1 ((k : ℤ) + 1)) (hβ_open ((k : ℤ) + 1))
          (hβ_disj k ((k : ℤ) + 1) (by omega))
      let bot : Path (β k 0) (β ((k : ℤ) + 1) 0) := segPath (β k 0) (β ((k : ℤ) + 1) 0)
      let top : Path (β k 1) (β ((k : ℤ) + 1) 1) := segPath (β k 1) (β ((k : ℤ) + 1) 1)
      let lft : Path (β k 0) (β k 1) := ⟨β k, rfl, rfl⟩
      let rgt : Path (β ((k : ℤ) + 1) 0) (β ((k : ℤ) + 1) 1) :=
        ⟨β ((k : ℤ) + 1), rfl, rfl⟩
      have hJ_eq : range bot ∪ range top ∪ range lft ∪ range rgt =
          stripQuadBdy (β k) (β ((k : ℤ) + 1)) := by
        rw [stripQuadBdy_def]; simp [bot, top, lft, rgt, segPath_range]
      have hbot_inj : Function.Injective bot := segPath_injective fun h ↦
        disjoint_left.mp (hβ_disj k ((k : ℤ) + 1) (by omega)) (mem_range_self 0)
          (h ▸ mem_range_self 0)
      have htop_inj : Function.Injective top := segPath_injective fun h ↦
        disjoint_left.mp (hβ_disj k ((k : ℤ) + 1) (by omega)) (mem_range_self 1)
          (h ▸ mem_range_self 1)
      have hβ_eq0 : ∀ (n : ℤ) (t : I), (β n t).im = 0 → t = 0 := fun n t ht ↦ by
        by_contra h0; by_cases h1 : t = 1
        · subst h1; linarith [hβ1 n]
        · have ho := hβ_open n t
            ⟨lt_of_le_of_ne t.property.1 (Ne.symm h0), lt_of_le_of_ne t.property.2 h1⟩
          linarith [ho.1]
      have hβ_eq1 : ∀ (n : ℤ) (t : I), (β n t).im = 1 → t = 1 := fun n t ht ↦ by
        by_contra h1; by_cases h0 : t = 0
        · subst h0; linarith [hβ0 n]
        · have ho := hβ_open n t
            ⟨lt_of_le_of_ne t.property.1 (Ne.symm h0), lt_of_le_of_ne t.property.2 h1⟩
          linarith [ho.2]
      have hbl : range bot ∩ range lft = {β k 0} := by
        ext z; simp only [mem_inter_iff, mem_singleton_iff, bot, lft, segPath_range]
        refine ⟨?_, by rintro rfl; exact ⟨left_mem_segment ℝ _ _, ⟨0, rfl⟩⟩⟩
        rintro ⟨hb, ⟨t, rfl⟩⟩
        have him := mem_segment_im_eq hb ((hβ0 k).trans (hβ0 ((k : ℤ) + 1)).symm)
        rw [hβ0 k] at him; rw [hβ_eq0 k t him]; rfl
      have hbr : range bot ∩ range rgt = {β ((k : ℤ) + 1) 0} := by
        ext z; simp only [mem_inter_iff, mem_singleton_iff, bot, rgt, segPath_range]
        refine ⟨?_, by rintro rfl; exact ⟨right_mem_segment ℝ _ _, ⟨0, rfl⟩⟩⟩
        rintro ⟨hb, ⟨t, rfl⟩⟩
        have him := mem_segment_im_eq hb ((hβ0 k).trans (hβ0 ((k : ℤ) + 1)).symm)
        rw [hβ0 k] at him; rw [hβ_eq0 ((k : ℤ) + 1) t him]; rfl
      have htl : range top ∩ range lft = {β k 1} := by
        ext z; simp only [mem_inter_iff, mem_singleton_iff, top, lft, segPath_range]
        refine ⟨?_, by rintro rfl; exact ⟨left_mem_segment ℝ _ _, ⟨1, rfl⟩⟩⟩
        rintro ⟨ht, ⟨t, rfl⟩⟩
        have him := mem_segment_im_eq ht ((hβ1 k).trans (hβ1 ((k : ℤ) + 1)).symm)
        rw [hβ1 k] at him; rw [hβ_eq1 k t him]; rfl
      have htr : range top ∩ range rgt = {β ((k : ℤ) + 1) 1} := by
        ext z; simp only [mem_inter_iff, mem_singleton_iff, top, rgt, segPath_range]
        refine ⟨?_, by rintro rfl; exact ⟨right_mem_segment ℝ _ _, ⟨1, rfl⟩⟩⟩
        rintro ⟨ht, ⟨t, rfl⟩⟩
        have him := mem_segment_im_eq ht ((hβ1 k).trans (hβ1 ((k : ℤ) + 1)).symm)
        rw [hβ1 k] at him; rw [hβ_eq1 ((k : ℤ) + 1) t him]; rfl
      have hbt : Disjoint (range bot) (range top) := by
        rw [disjoint_left]
        intro z hb ht; rw [segPath_range] at hb ht
        have i0 := mem_segment_im_eq hb ((hβ0 k).trans (hβ0 ((k : ℤ) + 1)).symm)
        have i1 := mem_segment_im_eq ht ((hβ1 k).trans (hβ1 ((k : ℤ) + 1)).symm)
        linarith [hβ0 k, hβ1 k]
      obtain ⟨G, hG_bot, hG_top, hG_lft, hG_rgt, hG_open⟩ :=
        exists_homeomorph_unitSquare_filledHull_fourSides hbot_inj htop_inj
          (hβ_inj k) (hβ_inj ((k : ℤ) + 1)) hbl hbr htl htr hbt
          (hβ_disj k ((k : ℤ) + 1) (by omega)) (hJ_eq ▸ hJk)
      let B_sq : Set ℂ := {z : ℂ | ∃ hz : z ∈ unitSquare, (G ⟨z, hz⟩ : ℂ) ∈ Btilde}
      let T_sq : Set ℂ := {z : ℂ | ∃ hz : z ∈ unitSquare, (G ⟨z, hz⟩ : ℂ) ∈ Ttilde}
      let _ : CompactSpace unitSquare := isCompact_iff_compactSpace.mp isCompact_unitSquare
      have hsq_comp : ∀ K : Set ℂ, IsClosed K →
          IsCompact {z : ℂ | ∃ hz : z ∈ unitSquare, (G ⟨z, hz⟩ : ℂ) ∈ K} :=
        fun K hK ↦ by
        have heq : {z : ℂ | ∃ hz : z ∈ unitSquare, (G ⟨z, hz⟩ : ℂ) ∈ K} =
            Subtype.val '' ((fun w : unitSquare ↦ (G w : ℂ)) ⁻¹' K) := by ext z; simp
        rw [heq]
        exact (hK.preimage (continuous_subtypeVal.comp G.continuous)).isCompact.image
          continuous_subtypeVal
      have hB_sq_comp : IsCompact B_sq := hsq_comp Btilde hBtilde_cl
      have hT_sq_comp : IsCompact T_sq := hsq_comp Ttilde hTtilde_cl
      have hbot_sq : ∀ x ∈ Icc (0 : ℝ) 1, (x : ℂ) ∈ B_sq := fun x hx ↦ by
        refine ⟨mem_unitSquare_of_bot ⟨x, hx⟩, ?_⟩
        change annulusMap r₁ r₂
          (G ⟨(⟨x, hx⟩ : I), mem_unitSquare_of_bot ⟨x, hx⟩⟩ : ℂ) ∈ B
        rw [hG_bot ⟨x, hx⟩]; apply hinner; rw [mem_sphere_zero_iff_norm]
        have hm : bot ⟨x, hx⟩ ∈ segment ℝ (β k 0) (β ((k : ℤ) + 1) 0) :=
          segPath_range _ _ ▸ mem_range_self (⟨x, hx⟩ : I)
        have him : (bot ⟨x, hx⟩).im = 0 := by
          have h := mem_segment_im_eq hm ((hβ0 k).trans (hβ0 ((k : ℤ) + 1)).symm)
          rwa [hβ0 k] at h
        rw [norm_annulusMap hr₁ hr₁₂ him.ge, him, mul_zero, add_zero]
      have htop_sq : ∀ x ∈ Icc (0 : ℝ) 1, (x : ℂ) + Complex.I ∈ T_sq := fun x hx ↦ by
        refine ⟨mem_unitSquare_of_top ⟨x, hx⟩, ?_⟩
        change annulusMap r₁ r₂
          (G ⟨(⟨x, hx⟩ : I) + Complex.I, mem_unitSquare_of_top ⟨x, hx⟩⟩ : ℂ) ∈ T
        rw [hG_top ⟨x, hx⟩]; apply houter; rw [mem_sphere_zero_iff_norm]
        have hm : top ⟨x, hx⟩ ∈ segment ℝ (β k 1) (β ((k : ℤ) + 1) 1) :=
          segPath_range _ _ ▸ mem_range_self (⟨x, hx⟩ : I)
        have him : (top ⟨x, hx⟩).im = 1 := by
          have h := mem_segment_im_eq hm ((hβ1 k).trans (hβ1 ((k : ℤ) + 1)).symm)
          rwa [hβ1 k] at h
        rw [norm_annulusMap hr₁ hr₁₂ (by linarith), him]; ring
      have hside_eq : ∀ (z : ℂ) (hz : z ∈ unitSquare), z.re = 0 ∨ z.re = 1 →
          ∃ n : ℤ, (G ⟨z, hz⟩ : ℂ) = β n ⟨z.im, (mem_unitSquare_iff.mp hz).2⟩ := by
        rintro z hz (hre | hre)
        · let t : I := ⟨z.im, (mem_unitSquare_iff.mp hz).2⟩
          have hzeq : (⟨z, hz⟩ : unitSquare) =
              ⟨(t : ℝ) * Complex.I, mem_unitSquare_of_lft t⟩ :=
            Subtype.ext (Complex.ext (by simp [hre]) (by simp [t]))
          exact ⟨k, hzeq ▸ hG_lft t⟩
        · let t : I := ⟨z.im, (mem_unitSquare_iff.mp hz).2⟩
          have hzeq : (⟨z, hz⟩ : unitSquare) =
              ⟨1 + (t : ℝ) * Complex.I, mem_unitSquare_of_rgt t⟩ :=
            Subtype.ext (Complex.ext (by simp [hre]) (by simp [t]))
          exact ⟨(k : ℤ) + 1, hzeq ▸ hG_rgt t⟩
      have hB_side : ∀ z ∈ B_sq, z.re = 0 ∨ z.re = 1 → z.im = 0 := by
        rintro z ⟨hz, hGz⟩ hre
        obtain ⟨n, hn⟩ := hside_eq z hz hre
        let t : I := ⟨z.im, (mem_unitSquare_iff.mp hz).2⟩
        change annulusMap r₁ r₂ (G ⟨z, hz⟩ : ℂ) ∈ B at hGz
        rw [hn, hβ_map] at hGz
        change α (perm (idxMod n)) t ∈ B at hGz
        by_contra hne0; by_cases h1 : t = 1
        · rw [h1] at hGz; exact disjoint_left.mp hdisj hGz (houter (hα_1 _))
        · exact hα_B _ t
            ⟨lt_of_le_of_ne t.property.1 (Ne.symm fun h ↦ hne0 (congrArg Subtype.val h)),
             lt_of_le_of_ne t.property.2 h1⟩ hGz
      have hT_side : ∀ z ∈ T_sq, z.re = 0 ∨ z.re = 1 → z.im = 1 := by
        rintro z ⟨hz, hGz⟩ hre
        obtain ⟨n, hn⟩ := hside_eq z hz hre
        let t : I := ⟨z.im, (mem_unitSquare_iff.mp hz).2⟩
        change annulusMap r₁ r₂ (G ⟨z, hz⟩ : ℂ) ∈ T at hGz
        rw [hn, hβ_map] at hGz
        change α (perm (idxMod n)) t ∈ T at hGz
        by_contra hne1; by_cases h0 : t = 0
        · rw [h0] at hGz; exact disjoint_left.mp hdisj (hinner (hα_0 _)) hGz
        · exact hα_T _ t
            ⟨lt_of_le_of_ne t.property.1 (Ne.symm h0),
             lt_of_le_of_ne t.property.2 fun h ↦ hne1 (congrArg Subtype.val h)⟩ hGz
      have hdisj_sq : Disjoint B_sq (T_sq ∪ ∅) := by
        rw [union_empty, disjoint_left]
        rintro z ⟨hz, hB⟩ ⟨_, hT⟩; exact disjoint_left.mp hdisj hB hT
      obtain ⟨δ, hδ_inj, hδ_open, hδ_disj⟩ :=
        exists_simple_path_unitSquare_disjoint hB_sq_comp hT_sq_comp isCompact_empty
          hbot_sq htop_sq hB_side hT_side (fun _ h ↦ h.elim) hdisj_sq
          (by norm_num : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1)
          (by norm_num : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1)
      have hδ_sq : ∀ t : I, δ t ∈ unitSquare := fun t ↦ by
        by_cases h0 : t = 0
        · subst h0; rw [δ.source]; exact mem_unitSquare_of_lft mid
        · by_cases h1 : t = 1
          · subst h1; rw [δ.target]; exact mem_unitSquare_of_rgt mid
          · have ho := mem_openUnitSquare_iff.mp
              (hδ_open t ⟨lt_of_le_of_ne t.property.1 (Ne.symm h0), lt_of_le_of_ne t.property.2 h1⟩)
            rw [mem_unitSquare_iff]
            exact ⟨⟨ho.1.1.le, ho.1.2.le⟩, ⟨ho.2.1.le, ho.2.2.le⟩⟩
      let η : Path (β k mid) (β ((k : ℤ) + 1) mid) :=
        { toFun := fun t ↦ (G ⟨δ t, hδ_sq t⟩ : ℂ)
          continuous_toFun := continuous_subtypeVal.comp
            (G.continuous.comp (δ.continuous.subtype_mk hδ_sq))
          source' := by
            have h0 : (⟨δ 0, hδ_sq 0⟩ : unitSquare) =
                ⟨(mid : ℝ) * Complex.I, mem_unitSquare_of_lft mid⟩ :=
              Subtype.ext δ.source
            rw [h0, hG_lft mid]; rfl
          target' := by
            have h1 : (⟨δ 1, hδ_sq 1⟩ : unitSquare) =
                ⟨1 + (mid : ℝ) * Complex.I, mem_unitSquare_of_rgt mid⟩ :=
              Subtype.ext δ.target
            rw [h1, hG_rgt mid]; rfl }
      refine ⟨η, fun s t hst ↦ hδ_inj (congrArg Subtype.val (G.injective (Subtype.ext hst))),
        fun t ht ↦ by
          have h := hG_open ⟨δ t, hδ_sq t⟩ (hδ_open t ht)
          exact (congrArg
            (fun S ↦ (G ⟨δ t, hδ_sq t⟩ : ℂ) ∈ jordanInside S) hJ_eq).mp h, ?_⟩
      rw [disjoint_left]
      rintro z ⟨t, rfl⟩ (hB | hT)
      · exact disjoint_left.mp hδ_disj (mem_range_self t) (Or.inl (Or.inl ⟨hδ_sq t, hB⟩))
      · exact disjoint_left.mp hδ_disj (mem_range_self t) (Or.inl (Or.inr ⟨hδ_sq t, hT⟩))
    let η : ∀ k < p, Path (β (k : ℤ) mid) (β ((k + 1 : ℕ) : ℤ) mid) := fun k hk ↦
      (hη_ex k hk).choose
    have hη_inj : ∀ (k : ℕ) (hk : k < p), Function.Injective (η k hk) :=
      fun k hk ↦ (hη_ex k hk).choose_spec.1
    have hη_open : ∀ (k : ℕ) (hk : k < p), ∀ t ∈ Ioo (0 : I) 1,
        η k hk t ∈ jordanInside (stripQuadBdy (β k) (β ((k : ℤ) + 1))) :=
      fun k hk ↦ (hη_ex k hk).choose_spec.2.1
    have hη_disj_BT : ∀ (k : ℕ) (hk : k < p), Disjoint (range (η k hk)) (Btilde ∪ Ttilde) :=
      fun k hk ↦ (hη_ex k hk).choose_spec.2.2
    have hη_hull : ∀ k hk,
        range (η k hk) ⊆ filledHull (stripQuadBdy (β k) (β ((k : ℤ) + 1))) := by
      rintro k hk z ⟨t, rfl⟩
      by_cases h0 : t = 0
      · subst h0; rw [(η k hk).source]
        exact subset_filledHull (by
          rw [stripQuadBdy_def]; exact Or.inl (Or.inr (mem_range_self mid)))
      · by_cases h1 : t = 1
        · subst h1; rw [(η k hk).target]
          exact subset_filledHull (by rw [stripQuadBdy_def]; exact Or.inr (mem_range_self mid))
        · exact jordanInside_subset_filledHull _
            (hη_open k hk t ⟨lt_of_le_of_ne t.property.1
                (Ne.symm h0), lt_of_le_of_ne t.property.2 h1⟩)
    have hη_meet : ∀ k l hk hl, k < l →
        range (η k hk) ∩ range (η l hl) ⊆
          if l = k + 1 then {β ((k + 1 : ℕ) : ℤ) mid} else ∅ := by
      intro k l hk hl hkl
      have hklZ : (k : ℤ) < (l : ℤ) := by exact_mod_cast hkl
      have hquad := stripQuad_filledHull_inter_disjoint hβ_inj hβ0 hβ1 hβ_open hβ_disj
        hβ_bot hβ_top hklZ
      split_ifs with heq
      · rintro z ⟨⟨s, rfl⟩, ⟨t, ht⟩⟩
        have hmem_l : η k hk s ∈ filledHull (stripQuadBdy (β (l : ℤ)) (β ((l : ℤ) + 1))) :=
          hη_hull l hl ⟨t, ht⟩
        have hmem_k : η k hk s ∈ filledHull (stripQuadBdy (β (k : ℤ)) (β ((k : ℤ) + 1))) :=
          hη_hull k hk ⟨s, rfl⟩
        have hnot_in :
            η k hk s ∉ jordanInside (stripQuadBdy (β (k : ℤ)) (β ((k : ℤ) + 1))) :=
          fun hin ↦ disjoint_left.mp hquad.1 hin hmem_l
        have hs01 : s = 0 ∨ s = 1 := by
          by_contra h; push Not at h
          exact hnot_in (hη_open k hk s
            ⟨lt_of_le_of_ne s.property.1 (Ne.symm h.1), lt_of_le_of_ne s.property.2 h.2⟩)
        rcases hs01 with rfl | rfl
        · exfalso
          rw [(η k hk).source] at hmem_k hmem_l
          have hsub := hquad.2.2 (by exact_mod_cast heq) ⟨hmem_k, hmem_l⟩
          exact disjoint_left.mp (hβ_disj k ((k : ℤ) + 1) (by omega)) (mem_range_self mid) hsub
        · rw [(η k hk).target]; rfl
      · rintro z ⟨hz1, hz2⟩
        exact disjoint_left.mp (hquad.2.1 (by omega))
          (hη_hull k hk hz1) (hη_hull l hl hz2)
    obtain ⟨η_all, hη_all_inj, hη_all_rng⟩ :=
      exists_concat_path_fin p (fun k ↦ β (k : ℤ) mid) η hp_pos hη_inj hη_meet
    have hη_all_im : ∀ t : I, (η_all t).im ∈ Ioo (0 : ℝ) 1 := fun t ↦ by
      have hmem : η_all t ∈ ⋃ k : Fin p, range (η k.val k.isLt) :=
        hη_all_rng ▸ mem_range_self t
      obtain ⟨k, s, hs⟩ := mem_iUnion.mp hmem
      rw [← hs]
      by_cases h0 : s = 0
      · subst h0; rw [(η k.val k.isLt).source]
        exact hβ_open k.val mid ⟨by change (0 : ℝ) < 1 / 2; norm_num,
          by change (1 / 2 : ℝ) < 1; norm_num⟩
      · by_cases h1 : s = 1
        · subst h1; rw [(η k.val k.isLt).target]
          exact hβ_open ((k.val + 1 : ℕ) : ℤ) mid ⟨by change (0 : ℝ) < 1 / 2; norm_num,
            by change (1 / 2 : ℝ) < 1; norm_num⟩
        · have hJk := stripQuad_isJordanCurve (hβ_inj k.val) (hβ_inj ((k.val : ℤ) + 1))
            (hβ0 k.val) (hβ1 k.val) (hβ_open k.val) (hβ0 ((k.val : ℤ) + 1))
            (hβ1 ((k.val : ℤ) + 1)) (hβ_open ((k.val : ℤ) + 1))
            (hβ_disj k.val ((k.val : ℤ) + 1) (by omega))
          exact stripQuad_jordanInside_im_mem_Ioo hJk (hβ0 k.val) (hβ1 k.val) (hβ_open k.val)
            (hβ0 ((k.val : ℤ) + 1)) (hβ1 ((k.val : ℤ) + 1)) (hβ_open ((k.val : ℤ) + 1))
            (hβ_bot k.val ((k.val : ℤ) + 1) (by omega))
            (hβ_top k.val ((k.val : ℤ) + 1) (by omega))
            (hη_open k.val k.isLt s
              ⟨lt_of_le_of_ne s.property.1 (Ne.symm h0), lt_of_le_of_ne s.property.2 h1⟩)
    have hβp_eq : β (p : ℤ) mid = β 0 mid + (1 : ℝ) := by
      have := hβ_shift 0 1 mid; simpa using this
    let γ : Path (annulusMap r₁ r₂ (β 0 mid)) (annulusMap r₁ r₂ (β 0 mid)) :=
      { toFun := fun t ↦ annulusMap r₁ r₂ (η_all t)
        continuous_toFun := (continuous_annulusMap r₁ r₂).comp η_all.continuous
        source' := by rw [η_all.source]; rfl
        target' := by
          rw [η_all.target, hβp_eq, show (1 : ℝ) = ((1 : ℤ) : ℝ) by norm_num,
            annulusMap_add_int] }
    have hγ_simple :
        ∀ ⦃s t : I⦄, γ s = γ t → s = t ∨ (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0) := by
      intro s t hst
      have heq := (annulusMap_eq_iff hr₁ hr₁₂ (hη_all_im s).1.le (hη_all_im t).1.le).mp hst
      obtain ⟨him, m, hre⟩ := heq
      have hshift_eq : η_all s = η_all t + (m : ℝ) :=
        Complex.ext (by simp [hre]) (by simp [him])
      by_cases hm0 : m = 0
      · subst hm0
        simp only [Int.cast_zero, Complex.ofReal_zero, add_zero] at hshift_eq
        exact Or.inl (hη_all_inj hshift_eq)
      · have hs_mem : η_all s ∈ ⋃ k : Fin p, range (η k.val k.isLt) :=
          hη_all_rng ▸ mem_range_self s
        have ht_mem : η_all t ∈ ⋃ l : Fin p, range (η l.val l.isLt) :=
          hη_all_rng ▸ mem_range_self t
        obtain ⟨k, u, hu⟩ := mem_iUnion.mp hs_mem
        obtain ⟨l, v, hv⟩ := mem_iUnion.mp ht_mem
        set kZ : ℤ := (k.val : ℤ)
        set lZ : ℤ := (l.val : ℤ) + m * (p : ℤ)
        have hmem_k : η_all s ∈ filledHull (stripQuadBdy (β kZ) (β (kZ + 1))) :=
          hη_hull k.val k.isLt ⟨u, hu⟩
        have htr : stripQuadBdy (β lZ) (β (lZ + 1)) =
            (Homeomorph.addRight ((m : ℝ) : ℂ)) ''
              stripQuadBdy (β (l.val : ℤ)) (β ((l.val : ℤ) + 1)) := by
          have h1 : β lZ = ⟨fun x ↦ β (l.val : ℤ) x + (m : ℝ),
              (β (l.val : ℤ)).continuous.add continuous_const⟩ :=
            ContinuousMap.ext fun x ↦ hβ_shift l.val m x
          have h2 : β (lZ + 1) = ⟨fun x ↦ β ((l.val : ℤ) + 1) x + (m : ℝ),
              (β ((l.val : ℤ) + 1)).continuous.add continuous_const⟩ :=
            ContinuousMap.ext fun x ↦ by
              rw [show lZ + 1 = ((l.val : ℤ) + 1) + m * (p : ℤ) by dsimp [lZ]; ring]
              exact hβ_shift ((l.val : ℤ) + 1) m x
          rw [h1, h2]
          exact translate_stripQuadBdy (β (l.val : ℤ)) (β ((l.val : ℤ) + 1)) m
        have hmem_lm : η_all s ∈ filledHull (stripQuadBdy (β lZ) (β (lZ + 1))) := by
          rw [htr, ← image_filledHull_homeomorph]
          exact ⟨η_all t, hη_hull l.val l.isLt ⟨v, hv⟩, hshift_eq.symm⟩
        have hkl_ne : kZ ≠ lZ := by
          intro h; have hklt := k.isLt; have hllt := l.isLt
          have hmp : m * (p : ℤ) = kZ - (l.val : ℤ) := by omega
          have hlt1 : -(p : ℤ) < m * (p : ℤ) := by omega
          have hlt2 : m * (p : ℤ) < (p : ℤ) := by omega
          have : m = 0 := by nlinarith
          exact hm0 this
        rcases lt_or_gt_of_ne hkl_ne with hlt | hgt
        · have hquad := stripQuad_filledHull_inter_disjoint hβ_inj hβ0 hβ1 hβ_open hβ_disj
            hβ_bot hβ_top hlt
          by_cases hadj : lZ = kZ + 1
          · have hkZ : (k.val : ℤ) < p := Int.ofNat_lt.mpr k.isLt
            have hlZ : (l.val : ℤ) < p := Int.ofNat_lt.mpr l.isLt
            have hpZ : (0 : ℤ) < p := Int.natCast_pos.mpr hp_pos
            have hadj' : (l.val : ℤ) + m * (p : ℤ) = (k.val : ℤ) + 1 := hadj
            have hm_nz : m ≤ -1 ∨ 1 ≤ m := by omega
            have hm1 : m = 1 := by
              rcases hm_nz with hm_le | hm_ge
              · exfalso; nlinarith
              · by_contra hne; have : 2 ≤ m := by omega
                nlinarith
            have hl0 : l.val = 0 := by rw [hm1, one_mul] at hadj'; omega
            have hkp : k.val + 1 = p := by rw [hm1, one_mul] at hadj'; omega
            have hnot_in : η_all s ∉ jordanInside (stripQuadBdy (β kZ) (β (kZ + 1))) :=
              fun hin ↦ disjoint_left.mp hquad.1 hin hmem_lm
            have hu01 : u = 0 ∨ u = 1 := by
              by_contra h; push Not at h
              exact hnot_in (hu ▸ hη_open k.val k.isLt u
                ⟨lt_of_le_of_ne u.property.1 (Ne.symm h.1), lt_of_le_of_ne u.property.2 h.2⟩)
            rcases hu01 with rfl | rfl
            · exfalso
              have hsub := hquad.2.2 hadj ⟨hmem_k, hmem_lm⟩
              rw [← hu, (η k.val k.isLt).source] at hsub
              exact disjoint_left.mp (hβ_disj kZ (kZ + 1) (by omega)) (mem_range_self mid) hsub
            · have hs1 : η_all s = η_all 1 := by
                rw [← hu, (η k.val k.isLt).target, η_all.target, hkp]
              have ht0 : η_all t = η_all 0 := by
                have h1 : η_all t + (1 : ℝ) = β 0 mid + (1 : ℝ) := by
                  calc η_all t + (1 : ℝ) = η_all s := by rw [hshift_eq, hm1]; push_cast; rfl
                    _ = η_all 1 := hs1
                    _ = β (p : ℤ) mid := η_all.target
                    _ = β 0 mid + (1 : ℝ) := hβp_eq
                rw [η_all.source]
                exact add_right_cancel h1
              exact Or.inr (Or.inr ⟨hη_all_inj hs1, hη_all_inj ht0⟩)
          · exact (disjoint_left.mp (hquad.2.1 (by omega)) hmem_k hmem_lm).elim
        · have hquad := stripQuad_filledHull_inter_disjoint hβ_inj hβ0 hβ1 hβ_open hβ_disj
            hβ_bot hβ_top hgt
          by_cases hadj : kZ = lZ + 1
          · have hkZ : (k.val : ℤ) < p := Int.ofNat_lt.mpr k.isLt
            have hlZ : (l.val : ℤ) < p := Int.ofNat_lt.mpr l.isLt
            have hpZ : (0 : ℤ) < p := Int.natCast_pos.mpr hp_pos
            have hadj' : (k.val : ℤ) = (l.val : ℤ) + m * (p : ℤ) + 1 := hadj
            have hm_nz : m ≤ -1 ∨ 1 ≤ m := by omega
            have hm1 : m = -1 := by
              rcases hm_nz with hm_le | hm_ge
              · by_contra hne; have : m ≤ -2 := by omega
                nlinarith
              · exfalso; nlinarith
            have hk0 : k.val = 0 := by rw [hm1] at hadj'; omega
            have hlp : l.val + 1 = p := by rw [hm1] at hadj'; omega
            have hnot_in : η_all s ∉ jordanInside (stripQuadBdy (β lZ) (β (lZ + 1))) :=
              fun hin ↦ disjoint_left.mp hquad.1 hin hmem_k
            have hv01 : v = 0 ∨ v = 1 := by
              by_contra h; push Not at h
              have hvin : η_all t ∈
                  jordanInside (stripQuadBdy (β (l.val : ℤ)) (β ((l.val : ℤ) + 1))) :=
                hv ▸ hη_open l.val l.isLt v
                  ⟨lt_of_le_of_ne v.property.1 (Ne.symm h.1), lt_of_le_of_ne v.property.2 h.2⟩
              rw [htr, ← image_jordanInside_homeomorph] at hnot_in
              exact hnot_in ⟨η_all t, hvin, hshift_eq.symm⟩
            rcases hv01 with rfl | rfl
            · exfalso
              have hsub := hquad.2.2 hadj ⟨hmem_lm, hmem_k⟩
              rw [hshift_eq, ← hv, (η l.val l.isLt).source, ← hβ_shift l.val m mid] at hsub
              exact disjoint_left.mp (hβ_disj lZ (lZ + 1) (by omega)) (mem_range_self mid) hsub
            · have ht1 : η_all t = η_all 1 := by
                rw [← hv, (η l.val l.isLt).target, η_all.target, hlp]
              have hs0 : η_all s = η_all 0 := by
                rw [hshift_eq, ht1, η_all.target, η_all.source, hβp_eq, hm1]
                push_cast; ring
              exact Or.inr (Or.inl ⟨hη_all_inj hs0, hη_all_inj ht1⟩)
          · exact (disjoint_left.mp (hquad.2.1 (by omega)) hmem_lm hmem_k).elim
    have hJ : IsJordanCurve (range γ) := isJordanCurve_range_of_eq_or_eq_endpoints γ hγ_simple
    have hopen : range γ ⊆ openAnnulus r₁ r₂ := by
      rintro z ⟨t, rfl⟩
      rw [mem_openAnnulus_iff]
      change r₁ < ‖annulusMap r₁ r₂ (η_all t)‖ ∧
        ‖annulusMap r₁ r₂ (η_all t)‖ < r₂
      have him := hη_all_im t
      rw [norm_annulusMap hr₁ hr₁₂ him.1.le]
      exact ⟨by nlinarith [him.1], by nlinarith [him.2]⟩
    have h0_ne : ∀ t, γ t ≠ 0 := fun t h0 ↦ by
      have := mem_openAnnulus_iff.mp (hopen (mem_range_self t))
      rw [h0, norm_zero] at this; linarith
    let θ_loop : I → ℝ := fun t ↦ 2 * π * (η_all t).re
    have hθ_cont : Continuous θ_loop :=
      continuous_const.mul (Complex.continuous_re.comp η_all.continuous)
    have hθ_end : θ_loop 1 - θ_loop 0 = ((1 : ℤ) : ℝ) * (2 * π) := by
      dsimp [θ_loop]
      rw [η_all.target, η_all.source, show ((0 : ℕ) : ℤ) = 0 from rfl, hβp_eq,
        add_re, ofReal_re]
      push_cast; ring
    have hu_end : Circle.exp (θ_loop 1) = Circle.exp (θ_loop 0) := by
      have h1 : θ_loop 1 - θ_loop 0 = 2 * π := by simpa using hθ_end
      have h2 : θ_loop 1 = θ_loop 0 + 2 * π := by linarith
      rw [h2, Circle.exp_add, Circle.exp_two_pi, mul_one]
    let u_loop : Path (Circle.exp (θ_loop 0)) (Circle.exp (θ_loop 0)) :=
      ⟨⟨fun t ↦ Circle.exp (θ_loop t), Circle.exp.continuous.comp hθ_cont⟩, rfl, hu_end⟩
    have hu_eq : ∀ t, (u_loop t : ℂ) = γ t / ‖γ t‖ := fun t ↦ by
      change (Circle.exp (θ_loop t) : ℂ) =
        annulusMap r₁ r₂ (η_all t) / ‖annulusMap r₁ r₂ (η_all t)‖
      rw [annulusMap_div_norm hr₁ hr₁₂ (hη_all_im t).1.le, Circle.coe_exp]
      congr 1; dsimp [θ_loop]; push_cast; ring
    have hdeg : Circle.degree u_loop ≠ 0 := by
      rw [Circle.degree_eq_of_sub_eq u_loop hθ_cont (fun _ ↦ rfl) hθ_end]; decide
    have h0_in : (0 : ℂ) ∈ jordanInside (range γ) :=
      mem_jordanInside_of_degree_ne_zero γ hJ h0_ne u_loop hu_eq hdeg
    have hball_in : closedBall (0 : ℂ) r₁ ⊆ jordanInside (range γ) := by
      have hdisj_ball : Disjoint (closedBall (0 : ℂ) r₁) (range γ) :=
        disjoint_left.mpr fun z hz hzr ↦ by
          have h1 := mem_closedBall_zero_iff.mp hz
          have h2 := (mem_openAnnulus_iff.mp (hopen hzr)).1
          linarith
      rcases hJ.subset_jordanInside_or_jordanOutside
          (convex_closedBall (0 : ℂ) r₁).isPreconnected hdisj_ball with hin | hout
      · exact hin
      · exact (disjoint_left.mp (disjoint_jordanInside_jordanOutside _) h0_in
          (hout (mem_closedBall_self hr₁.le))).elim
    have hdisj_BT : Disjoint (range γ) (B ∪ T) := by
      rw [disjoint_left]
      rintro z ⟨t, rfl⟩ hBT
      have hmem : η_all t ∈ ⋃ k : Fin p, range (η k.val k.isLt) :=
        hη_all_rng ▸ mem_range_self t
      obtain ⟨k, s, hs⟩ := mem_iUnion.mp hmem
      have hBT' : η k.val k.isLt s ∈ Btilde ∪ Ttilde := by
        rw [hs]; exact hBT
      exact disjoint_left.mp (hη_disj_BT k.val k.isLt) (mem_range_self s) hBT'
    have hinter : range γ ∩ (⋃ j, range (α j)) ⊆ range (fun j : Fin p ↦ α j mid) := by
      rintro z ⟨⟨t, rfl⟩, hαmem⟩
      obtain ⟨j, s, hs⟩ := mem_iUnion.mp hαmem
      have hperm_surj : Function.Surjective perm := Finite.surjective_of_injective hperm_inj
      obtain ⟨j₀, rfl⟩ := hperm_surj j
      have hmap_eq : annulusMap r₁ r₂ (η_all t) = annulusMap r₁ r₂ (β j₀.val s) := by
        change γ t = _
        rw [← hs, hβ_map]
        have hidx : idxMod (j₀.val : ℤ) = j₀ := by
          apply Fin.ext; dsimp [idxMod]
          have hlt := j₀.isLt
          rw [Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr hlt)]
          exact Int.toNat_natCast _
        rw [hidx]
      have hs_im : 0 ≤ (β j₀.val s).im := by
        by_cases h0 : s = 0
        · subst h0; rw [hβ0]
        · by_cases h1 : s = 1
          · subst h1; rw [hβ1]; norm_num
          · exact (hβ_open j₀.val s
              ⟨lt_of_le_of_ne s.property.1 (Ne.symm h0), lt_of_le_of_ne s.property.2 h1⟩).1.le
      obtain ⟨him, m, hre⟩ :=
        (annulusMap_eq_iff hr₁ hr₁₂ (hη_all_im t).1.le hs_im).mp hmap_eq
      have hshift_eq : η_all t = β ((j₀.val : ℤ) + m * (p : ℤ)) s := by
        rw [hβ_shift]
        exact Complex.ext (by simp [hre]) (by simp [him])
      have hmem : η_all t ∈ ⋃ k : Fin p, range (η k.val k.isLt) :=
        hη_all_rng ▸ mem_range_self t
      obtain ⟨k, u, hu⟩ := mem_iUnion.mp hmem
      have hu01 : u = 0 ∨ u = 1 := by
        by_contra hnot; push Not at hnot
        have hin : η_all t ∈ jordanInside (stripQuadBdy (β k.val) (β ((k.val : ℤ) + 1))) :=
          hu ▸ hη_open k.val k.isLt u
            ⟨lt_of_le_of_ne u.property.1 (Ne.symm hnot.1), lt_of_le_of_ne u.property.2 hnot.2⟩
        set n : ℤ := (j₀.val : ℤ) + m * (p : ℤ)
        by_cases hnk : n = k.val
        · exact (mem_jordanInside_iff.mp hin).2 (by
            rw [stripQuadBdy_def]
            exact Or.inl (Or.inr ⟨s, by rw [← hnk, ← hshift_eq]⟩))
        · by_cases hnk1 : n = (k.val : ℤ) + 1
          · exact (mem_jordanInside_iff.mp hin).2
              (by rw [stripQuadBdy_def]; exact Or.inr ⟨s, by rw [← hnk1, ← hshift_eq]⟩)
          · have hJk := stripQuad_isJordanCurve (hβ_inj k.val) (hβ_inj ((k.val : ℤ) + 1))
              (hβ0 k.val) (hβ1 k.val) (hβ_open k.val) (hβ0 ((k.val : ℤ) + 1))
              (hβ1 ((k.val : ℤ) + 1)) (hβ_open ((k.val : ℤ) + 1))
              (hβ_disj k.val ((k.val : ℤ) + 1) (by omega))
            have hbot_out : (β n 0).re < (β k.val 0).re ∨
                (β ((k.val : ℤ) + 1) 0).re < (β n 0).re := by
              rcases lt_or_gt_of_ne hnk with hlt | hgt
              · exact Or.inl (hβ_bot n k.val hlt)
              · exact Or.inr (hβ_bot ((k.val : ℤ) + 1) n (by omega))
            have htop_out : (β n 1).re < (β k.val 1).re ∨
                (β ((k.val : ℤ) + 1) 1).re < (β n 1).re := by
              rcases lt_or_gt_of_ne hnk with hlt | hgt
              · exact Or.inl (hβ_top n k.val hlt)
              · exact Or.inr (hβ_top ((k.val : ℤ) + 1) n (by omega))
            have hout := stripQuad_arc_subset_jordanOutside hJk (hβ0 k.val) (hβ1 k.val)
              (hβ_open k.val) (hβ0 ((k.val : ℤ) + 1)) (hβ1 ((k.val : ℤ) + 1))
              (hβ_open ((k.val : ℤ) + 1)) (hβ0 n) (hβ1 n) (hβ_open n)
              (hβ_bot k.val ((k.val : ℤ) + 1) (by omega))
              (hβ_top k.val ((k.val : ℤ) + 1) (by omega))
              (hβ_disj n k.val hnk) (hβ_disj n ((k.val : ℤ) + 1) hnk1) hbot_out htop_out
              (mem_range_self s)
            exact disjoint_left.mp (disjoint_jordanInside_jordanOutside _) hin (hshift_eq ▸ hout)
      rcases hu01 with rfl | rfl
      · refine ⟨perm (idxMod k.val), ?_⟩
        change α (perm (idxMod k.val)) mid = annulusMap r₁ r₂ (η_all t)
        rw [← hu, (η k.val k.isLt).source, hβ_map]
      · refine ⟨perm (idxMod ((k.val + 1 : ℕ) : ℤ)), ?_⟩
        change α (perm (idxMod ((k.val + 1 : ℕ) : ℤ))) mid = annulusMap r₁ r₂ (η_all t)
        rw [← hu, (η k.val k.isLt).target, hβ_map]
    exact ⟨range γ, hJ, hopen, hball_in, hdisj_BT, hinter⟩

end AnnulusCrossing

end TopologicalSpace
