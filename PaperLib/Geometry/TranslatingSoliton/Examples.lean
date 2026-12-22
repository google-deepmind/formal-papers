module

public import PaperLib.Geometry.MeanCurvatureBernstein.ClassicalBernstein
public import PaperLib.Geometry.TranslatingSoliton.Defs

import PaperLib.Geometry.MeanCurvatureBernstein.HigherLimit
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Explicit Slab, Cylindrical, and One-Dimensional Graphical Translating Solitons

Constructions and extrinsic/intrinsic geometric properties under standard Lean axioms of canonical
graphical translating soliton families and one-dimensional horizontal translator rigidity for mean
curvature flow in `ℝ^{n+1}` (`namespace TranslatingSoliton`):

1. **Grim reaper curve and grim reaper cylinder** (`grimReaperSlab`, `grimReaperFun`) on
   `(-π/2, π/2) × ℝⁿ`: upward vertical translating velocity `e_{n+2}`, area element `(cos x₀)⁻¹`,
   mean curvature `cos x₀ > 0`, extrinsic closedness in `ℝ^{n+2}`, intrinsic Riemannian
   completeness, and non-affineness.
2. **Tilted and rotated grim reaper families** (`tiltedGrimReaperSlab`, `tiltedGrimReaperFun`,
   `rotatedGrimReaperVelocity`, `rotatedGrimReaperFun`) for `θ ∈ (-π/2, π/2)` on `ℝ^{n+2}`:
   - `tiltedGrimReaperFun θ` translates vertically (`T = e_{n+3}`) over a slab of width `π / cos θ`
     with `H = cos θ cos(x₀ cos θ) > 0`;
   - `rotatedGrimReaperFun θ` translates in the unit direction `T_θ = sin θ e₁ + cos θ e_{n+3}`
     (non-vertical whenever `θ ≠ 0`) over `(-π/2, π/2) × ℝ^{n+1}` with `H = cos x₀ > 0`,
     demonstrating sharpness of entireness in two-dimensional mean-convex non-vertical rigidity.
3. **Cylindrical minimal-graph translators, Bombieri–De Giorgi–Giusti horizontal translator, and
   one-dimensional horizontal translator rigidity**:
   - cylindrical extension `(x, x_{k+1}) ↦ u₀(x)` turns every entire smooth minimal graph on `ℝᵏ`
     into an entire horizontal graphical translator (`T = ± e_{k+1}`, `H ≡ 0`) on `ℝ^{k+1}`; at
     `k = 8`, the Bombieri–De Giorgi–Giusti non-affine minimal graph yields a smooth non-affine
     entire horizontal graphical translator on `ℝ⁹` in `ℝ¹⁰`;
   - conversely, in dimension `n = 1`, every entire graphical translating soliton on `ℝ¹` in `ℝ²`
     moving in a unit horizontal direction (`‖T‖ = 1` and `T₁ = 0`) is constant (and hence affine).

## Main declarations
- `TranslatingSoliton.grimReaperSlab`, `TranslatingSoliton.grimReaperSlabOpen`,
  `TranslatingSoliton.grimReaperFun`, `TranslatingSoliton.contDiffOn_grimReaperFun`,
  `TranslatingSoliton.graphAreaElement_grimReaperFun`,
  `TranslatingSoliton.graphMeanCurvature_grimReaperFun`,
  `TranslatingSoliton.isGraphicalTranslatorOn_grimReaperFun`,
  `TranslatingSoliton.isClosed_image_grimReaperFun`,
  `TranslatingSoliton.isIntrinsicCompleteGraphOn_grimReaperFun`,
  `TranslatingSoliton.not_isAffineGraphFunOn_grimReaperFun`.
- `TranslatingSoliton.tiltedGrimReaperSlab`, `TranslatingSoliton.tiltedGrimReaperSlabOpen`,
  `TranslatingSoliton.tiltedGrimReaperFun`, `TranslatingSoliton.contDiffOn_tiltedGrimReaperFun`,
  `TranslatingSoliton.graphAreaElement_tiltedGrimReaperFun`,
  `TranslatingSoliton.graphMeanCurvature_tiltedGrimReaperFun`,
  `TranslatingSoliton.isGraphicalTranslatorOn_tiltedGrimReaperFun`,
  `TranslatingSoliton.isClosed_image_tiltedGrimReaperFun`,
  `TranslatingSoliton.isIntrinsicCompleteGraphOn_tiltedGrimReaperFun`,
  `TranslatingSoliton.not_isAffineGraphFunOn_tiltedGrimReaperFun`.
- `TranslatingSoliton.rotatedGrimReaperVelocity`,
  `TranslatingSoliton.norm_rotatedGrimReaperVelocity`,
  `TranslatingSoliton.isNonVerticalDirection_rotatedGrimReaperVelocity`,
  `TranslatingSoliton.rotatedGrimReaperFun`, `TranslatingSoliton.contDiffOn_rotatedGrimReaperFun`,
  `TranslatingSoliton.graphAreaElement_rotatedGrimReaperFun`,
  `TranslatingSoliton.graphMeanCurvature_rotatedGrimReaperFun`,
  `TranslatingSoliton.graphMeanCurvature_rotatedGrimReaperFun_pos`,
  `TranslatingSoliton.isGraphicalTranslatorOn_rotatedGrimReaperFun`,
  `TranslatingSoliton.isClosed_image_rotatedGrimReaperFun`,
  `TranslatingSoliton.isIntrinsicCompleteGraphOn_rotatedGrimReaperFun`,
  `TranslatingSoliton.not_isAffineGraphFunOn_rotatedGrimReaperFun`.
- `TranslatingSoliton.isEntireGraphicalTranslator_cylindricalGraphLift`,
  `TranslatingSoliton.isEntireGraphicalTranslator_neg_cylindricalGraphLift`,
  `TranslatingSoliton.exists_nonAffine_entire_horizontal_translator_fin_nine`,
  `TranslatingSoliton.isConst_of_isEntireGraphicalTranslator_horizontal_fin_one`,
  `TranslatingSoliton.isAffineGraphFun_of_isEntireGraphicalTranslator_horizontal_fin_one`.

## References

* John Man Shun Ma, Yuan Shyong Ooi, Juncheol Pyo, *Rigidity results for mean curvature flow
  graphical translators moving in non-graphical direction*, arXiv:2210.03707 (2022) (source
  licensed under CC BY 4.0).
-/

public section

open Filter Function InnerProductSpace Set TauCeti TopologicalSpace Topology
open scoped ContDiff Gradient RealInnerProductSpace

namespace TranslatingSoliton

/-! ### Part 1: Grim reaper curve (`n = 0`) and grim reaper cylinder (`n ≥ 1`) -/

section GrimReaper

private lemma cos_pos_of_mem_Ioo_pi_div_two {t : ℝ}
    (ht : t ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2)) : 0 < Real.cos t :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1], ht.2⟩

private lemma hasDerivAt_neg_log_cos {t : ℝ} (ht : t ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2)) :
    HasDerivAt (fun s ↦ -Real.log (Real.cos s)) (Real.tan t) t := by
  have hcos : 0 < Real.cos t := cos_pos_of_mem_Ioo_pi_div_two ht
  have h1 := (HasDerivAt.log (Real.hasDerivAt_cos t) hcos.ne').neg
  rwa [neg_div, neg_neg, ← Real.tan_eq_sin_div_cos] at h1

private lemma mem_Ioo_pi_div_two_of_cos_pos {t : ℝ} (hle1 : -Real.pi / 2 ≤ t)
    (hle2 : t ≤ Real.pi / 2) (hpos : 0 < Real.cos t) :
    t ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2) := by
  refine ⟨lt_of_le_of_ne hle1 ?_, lt_of_le_of_ne hle2 ?_⟩
  · intro heq
    rw [← heq, neg_div, Real.cos_neg, Real.cos_pi_div_two] at hpos
    exact lt_irrefl 0 hpos
  · intro heq; rw [heq, Real.cos_pi_div_two] at hpos; exact lt_irrefl 0 hpos

/-- The open grim reaper slab `{x ∈ ℝ^{n+1} | -π/2 < x₀ < π/2}`. -/
def grimReaperSlab (n : ℕ) : Set (EuclideanSpace ℝ (Fin (n + 1))) :=
  {x | -Real.pi / 2 < x 0 ∧ x 0 < Real.pi / 2}

/-- Unfolding identity for `TranslatingSoliton.grimReaperSlab`. -/
theorem grimReaperSlab_def (n : ℕ) :
    grimReaperSlab n = {x | -Real.pi / 2 < x 0 ∧ x 0 < Real.pi / 2} := by rfl

@[simp, grind =]
theorem mem_grimReaperSlab_iff {n : ℕ} {x : EuclideanSpace ℝ (Fin (n + 1))} :
    x ∈ grimReaperSlab n ↔ -Real.pi / 2 < x 0 ∧ x 0 < Real.pi / 2 := Iff.rfl

private lemma cos_pos_of_mem_grimReaperSlab {n : ℕ} {x : EuclideanSpace ℝ (Fin (n + 1))}
    (hx : x ∈ grimReaperSlab n) : 0 < Real.cos (x 0) :=
  cos_pos_of_mem_Ioo_pi_div_two (mem_grimReaperSlab_iff.mp hx)

/-- `TranslatingSoliton.grimReaperSlab n` is open in `ℝ^{n+1}`. -/
theorem isOpen_grimReaperSlab (n : ℕ) : IsOpen (grimReaperSlab n) :=
  (isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous).inter
    (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous continuous_const)

/-- The origin belongs to `TranslatingSoliton.grimReaperSlab n`. -/
theorem zero_mem_grimReaperSlab (n : ℕ) :
    (0 : EuclideanSpace ℝ (Fin (n + 1))) ∈ grimReaperSlab n := by
  rw [mem_grimReaperSlab_iff, PiLp.zero_apply]
  exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩

/-- `TranslatingSoliton.grimReaperSlab n` is nonempty. -/
theorem nonempty_grimReaperSlab (n : ℕ) : (grimReaperSlab n).Nonempty :=
  ⟨0, zero_mem_grimReaperSlab n⟩

/-- `TranslatingSoliton.grimReaperSlab n` bundled as `Opens (EuclideanSpace ℝ (Fin (n + 1)))`. -/
@[expose] def grimReaperSlabOpen (n : ℕ) : Opens (EuclideanSpace ℝ (Fin (n + 1))) :=
  ⟨grimReaperSlab n, isOpen_grimReaperSlab n⟩

@[simp, grind =]
theorem coe_grimReaperSlabOpen (n : ℕ) :
    (grimReaperSlabOpen n : Set (EuclideanSpace ℝ (Fin (n + 1)))) = grimReaperSlab n := by rfl

/-- The grim reaper height function `u_{\mathrm{gr}}(x) = -log(cos x₀)` on `ℝ^{n+1}`. -/
noncomputable def grimReaperFun {n : ℕ} (x : EuclideanSpace ℝ (Fin (n + 1))) : ℝ :=
  -Real.log (Real.cos (x 0))

/-- Unfolding identity for `TranslatingSoliton.grimReaperFun`. -/
theorem grimReaperFun_def (n : ℕ) :
    (grimReaperFun : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) = fun x ↦ -Real.log (Real.cos (x 0)) := by
  rfl

/-- Pointwise evaluation formula for `TranslatingSoliton.grimReaperFun`. -/
@[simp, grind =]
theorem grimReaperFun_apply {n : ℕ} (x : EuclideanSpace ℝ (Fin (n + 1))) :
    grimReaperFun x = -Real.log (Real.cos (x 0)) := by rfl

/-- `TranslatingSoliton.grimReaperFun` vanishes at the origin. -/
theorem grimReaperFun_zero (n : ℕ) : grimReaperFun (0 : EuclideanSpace ℝ (Fin (n + 1))) = 0 := by
  simp

/-- `TranslatingSoliton.grimReaperFun` is `C^∞` on `TranslatingSoliton.grimReaperSlab n`. -/
theorem contDiffOn_grimReaperFun (n : ℕ) :
    ContDiffOn ℝ (∞ : ℕ∞ω) grimReaperFun (grimReaperSlab n) := by
  intro x hx
  have hcos : Real.cos (x 0) ≠ 0 := (cos_pos_of_mem_grimReaperSlab hx).ne'
  have hcd : ContDiffAt ℝ (∞ : ℕ∞ω) grimReaperFun x := by
    rw [grimReaperFun_def]
    exact ((Real.contDiffAt_log.mpr hcos).comp x
      (Real.contDiff_cos.contDiffAt.comp x
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (n + 1))).contDiff.contDiffAt)).neg
  exact hcd.contDiffWithinAt

private theorem gradient_grimReaperFun {n : ℕ} {x : EuclideanSpace ℝ (Fin (n + 1))}
    (hx : x ∈ grimReaperSlab n) (i : Fin (n + 1)) :
    (∇ grimReaperFun x) i = if i = 0 then Real.tan (x 0) else 0 := by
  have hfd : HasFDerivAt grimReaperFun
      (Real.tan (x 0) • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (n + 1)))) x := by
    rw [grimReaperFun_def]
    convert (hasDerivAt_neg_log_cos (mem_grimReaperSlab_iff.mp hx)).comp_hasFDerivAt x
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (n + 1))).hasFDerivAt using 1
    ext v; simp
  rw [gradient_euclidean_apply, hfd.fderiv]
  by_cases hi : i = 0 <;> simp [hi]

/-- Area element of `TranslatingSoliton.grimReaperFun` on `TranslatingSoliton.grimReaperSlab n`:
`v(x) = (cos x₀)⁻¹`. -/
theorem graphAreaElement_grimReaperFun {n : ℕ} {x : EuclideanSpace ℝ (Fin (n + 1))}
    (hx : x ∈ grimReaperSlab n) :
    graphAreaElement grimReaperFun x = (Real.cos (x 0))⁻¹ := by
  have hcos : 0 < Real.cos (x 0) := cos_pos_of_mem_grimReaperSlab hx
  have hnorm : ‖∇ grimReaperFun x‖ ^ 2 = (Real.tan (x 0)) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Finset.sum_eq_single 0]
    · simp [gradient_grimReaperFun hx 0]
    · intro i _ hi; simp [gradient_grimReaperFun hx i, hi]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hsq : 1 + ‖∇ grimReaperFun x‖ ^ 2 = (Real.cos (x 0))⁻¹ ^ 2 := by
    rw [hnorm, Real.tan_eq_sin_div_cos]
    field_simp [hcos.ne']
    linarith [Real.sin_sq_add_cos_sq (x 0)]
  rw [graphAreaElement_apply, hsq, Real.sqrt_sq (inv_nonneg.mpr hcos.le)]

/-- Mean curvature of `TranslatingSoliton.grimReaperFun` on `TranslatingSoliton.grimReaperSlab n`:
`H(x) = cos x₀`. -/
theorem graphMeanCurvature_grimReaperFun {n : ℕ} {x : EuclideanSpace ℝ (Fin (n + 1))}
    (hx : x ∈ grimReaperSlab n) :
    graphMeanCurvature grimReaperFun x = Real.cos (x 0) := by
  have hcd2 : ContDiffAt ℝ 2 grimReaperFun x :=
    ((contDiffOn_grimReaperFun n).contDiffAt ((isOpen_grimReaperSlab n).mem_nhds hx)).of_le
      (by simp)
  rw [graphMeanCurvature_eq_sum_fderiv_div_graphAreaElement hcd2]
  have hterm (i : Fin (n + 1)) :
      fderiv ℝ (fun y ↦ (∇ grimReaperFun y) i / graphAreaElement grimReaperFun y) x
          (EuclideanSpace.single i 1) =
        if i = 0 then Real.cos (x 0) else 0 := by
    by_cases hi : i = 0
    · subst hi
      simp only [↓reduceIte]
      have hev : (fun y ↦ (∇ grimReaperFun y) 0 / graphAreaElement grimReaperFun y) =ᶠ[𝓝 x]
          fun y ↦ Real.sin (y 0) := by
        filter_upwards [(isOpen_grimReaperSlab n).mem_nhds hx] with y hy
        have hcy : 0 < Real.cos (y 0) := cos_pos_of_mem_grimReaperSlab hy
        rw [gradient_grimReaperFun hy 0, graphAreaElement_grimReaperFun hy]
        simp only [↓reduceIte, Real.tan_eq_sin_div_cos, div_inv_eq_mul,
          div_mul_cancel₀ _ hcy.ne']
      have hsin : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin (n + 1)) ↦ Real.sin (y 0))
          (Real.cos (x 0) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (n + 1))) x := by
        convert (Real.hasDerivAt_sin (x 0)).comp_hasFDerivAt x
          (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (n + 1))).hasFDerivAt using 1
        ext v; simp
      rw [(hev.hasFDerivAt_iff.mpr hsin).fderiv]; simp
    · simp only [hi, ↓reduceIte]
      have hev : (fun y ↦ (∇ grimReaperFun y) i / graphAreaElement grimReaperFun y) =ᶠ[𝓝 x]
          fun _ ↦ (0 : ℝ) := by
        filter_upwards [(isOpen_grimReaperSlab n).mem_nhds hx] with y hy
        simp [gradient_grimReaperFun hy i, hi]
      rw [(hev.hasFDerivAt_iff.mpr (hasFDerivAt_const (0 : ℝ) x)).fderiv]; simp
  simp_rw [hterm]
  rw [Finset.sum_eq_single 0]
  · simp only [↓reduceIte]
  · intro i _ hi; simp [hi]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- `TranslatingSoliton.grimReaperFun` is a graphical translating soliton on
`TranslatingSoliton.grimReaperSlab n` moving in the upward vertical direction `e_{n+2}`. -/
theorem isGraphicalTranslatorOn_grimReaperFun (n : ℕ) :
    IsGraphicalTranslatorOn (grimReaperSlab n)
      (EuclideanSpace.single (Fin.last (n + 1)) (1 : ℝ)) grimReaperFun := by
  rw [isGraphicalTranslatorOn_iff]
  refine ⟨nonempty_grimReaperSlab n, isOpen_grimReaperSlab n, by simp, contDiffOn_grimReaperFun n,
    fun x hx ↦ ?_⟩
  rw [graphMeanCurvature_grimReaperFun hx, EuclideanSpace.inner_single_right, conj_trivial,
    graphUpwardNormal_last, one_mul, graphAreaElement_grimReaperFun hx, inv_inv]

private lemma tendsto_graphImmersion_proj_and_last {m : ℕ}
    {u : EuclideanSpace ℝ (Fin m) → ℝ} {seq : ℕ → EuclideanSpace ℝ (Fin (m + 1))}
    {p : EuclideanSpace ℝ (Fin (m + 1))} {x : ℕ → EuclideanSpace ℝ (Fin m)}
    (hxeq : ∀ k, graphImmersion u (x k) = seq k) (hp : Tendsto seq atTop (𝓝 p)) :
    Tendsto x atTop (𝓝 (horizontalProj p)) ∧
      Tendsto (fun k ↦ u (x k)) atTop (𝓝 (p (Fin.last m))) := by
  refine ⟨?_, ?_⟩
  · have heq : x = fun k ↦ horizontalProj (seq k) := by
      ext k i; rw [← hxeq k, horizontalProj_graphImmersion]
    rw [heq]; exact (horizontalProj.continuous.tendsto p).comp hp
  · have heq : (fun k ↦ u (x k)) = fun k ↦ seq k (Fin.last m) := by
      ext k; rw [← hxeq k, graphImmersion_last]
    rw [heq]; exact ((EuclideanSpace.proj (𝕜 := ℝ) (Fin.last m)).continuous.tendsto p).comp hp

/-- The grim reaper graph `X_{u_{\mathrm{gr}}}(\Omega_{\mathrm{gr}})` is closed in `ℝ^{n+2}`. -/
theorem isClosed_image_grimReaperFun (n : ℕ) :
    IsClosed (graphImmersion grimReaperFun '' grimReaperSlab n) := by
  refine isSeqClosed_iff_isClosed.mp fun seq p hmem hp ↦ ?_
  choose x hx hxeq using hmem
  let x₀ := horizontalProj p
  let y₀ := p (Fin.last (n + 1))
  obtain ⟨hx_lim, hy_lim⟩ := tendsto_graphImmersion_proj_and_last hxeq hp
  have hx0_lim : Tendsto (fun k ↦ x k 0) atTop (𝓝 (x₀ 0)) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (n + 1))).continuous.tendsto x₀).comp hx_lim
  have hle1 : -Real.pi / 2 ≤ x₀ 0 :=
    ge_of_tendsto hx0_lim (Eventually.of_forall fun k ↦ (mem_grimReaperSlab_iff.mp (hx k)).1.le)
  have hle2 : x₀ 0 ≤ Real.pi / 2 :=
    le_of_tendsto hx0_lim (Eventually.of_forall fun k ↦ (mem_grimReaperSlab_iff.mp (hx k)).2.le)
  have hcos_eq (k : ℕ) : Real.cos (x k 0) = Real.exp (-grimReaperFun (x k)) := by
    rw [grimReaperFun_apply, neg_neg, Real.exp_log (cos_pos_of_mem_grimReaperSlab (hx k))]
  have hcos_lim1 : Tendsto (fun k ↦ Real.cos (x k 0)) atTop (𝓝 (Real.cos (x₀ 0))) :=
    (Real.continuous_cos.tendsto (x₀ 0)).comp hx0_lim
  have hcos_lim2 : Tendsto (fun k ↦ Real.cos (x k 0)) atTop (𝓝 (Real.exp (-y₀))) := by
    simp_rw [hcos_eq]
    exact (Real.continuous_exp.tendsto (-y₀)).comp hy_lim.neg
  have hcos_val : Real.cos (x₀ 0) = Real.exp (-y₀) := tendsto_nhds_unique hcos_lim1 hcos_lim2
  have hx₀_mem : x₀ ∈ grimReaperSlab n :=
    mem_grimReaperSlab_iff.mpr
      (mem_Ioo_pi_div_two_of_cos_pos hle1 hle2 (hcos_val.symm ▸ Real.exp_pos (-y₀)))
  refine ⟨x₀, hx₀_mem, ?_⟩
  ext j; refine Fin.lastCases ?_ (fun i ↦ by simp [x₀]) j
  rw [graphImmersion_last, grimReaperFun_apply, hcos_val, Real.log_exp, neg_neg]

/-- `TranslatingSoliton.grimReaperFun` is intrinsically complete on
`TranslatingSoliton.grimReaperSlabOpen n`. -/
theorem isIntrinsicCompleteGraphOn_grimReaperFun (n : ℕ) :
    IsIntrinsicCompleteGraphOn (grimReaperSlabOpen n) grimReaperFun
      (contDiffOn_grimReaperFun n) :=
  isIntrinsicCompleteGraphOn_of_isClosed_image (contDiffOn_grimReaperFun n)
    (isClosed_image_grimReaperFun n)

/-- `TranslatingSoliton.grimReaperFun` is not affine on `TranslatingSoliton.grimReaperSlab n`. -/
theorem not_isAffineGraphFunOn_grimReaperFun (n : ℕ) :
    ¬ IsAffineGraphFunOn (grimReaperSlab n) grimReaperFun := by
  rw [isAffineGraphFunOn_iff]
  rintro ⟨a, c, haff⟩
  let v : EuclideanSpace ℝ (Fin (n + 1)) := (Real.pi / 3) • EuclideanSpace.single 0 (1 : ℝ)
  have hv_mem : v ∈ grimReaperSlab n := by
    simp only [v, mem_grimReaperSlab_iff, PiLp.smul_apply, PiLp.single_apply, ↓reduceIte,
      smul_eq_mul, mul_one]
    exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hnv_mem : -v ∈ grimReaperSlab n := by
    simp only [v, mem_grimReaperSlab_iff, PiLp.neg_apply, PiLp.smul_apply, PiLp.single_apply,
      ↓reduceIte, smul_eq_mul, mul_one]
    exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have h0 := haff 0 (zero_mem_grimReaperSlab n)
  have h1 := haff v hv_mem
  have h2 := haff (-v) hnv_mem
  simp only [grimReaperFun_zero, inner_zero_right, add_zero] at h0
  subst a
  have hcos_v : Real.cos (v 0) = 1 / 2 := by simp [v, Real.cos_pi_div_three]
  have hcos_nv : Real.cos ((-v) 0) = 1 / 2 := by simp [v, Real.cos_pi_div_three]
  rw [grimReaperFun_apply, hcos_v, zero_add] at h1
  rw [grimReaperFun_apply, hcos_nv, inner_neg_right, zero_add] at h2
  have hlog : -Real.log (1 / 2 : ℝ) = Real.log 2 := by rw [one_div, Real.log_inv, neg_neg]
  rw [hlog] at h1 h2
  linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]

end GrimReaper

/-! ### Part 2: Tilted and rotated grim reaper families (`n + 2 ≥ 2`) -/

section TiltedAndRotatedGrimReaper

private lemma fin_zero_ne_one_succ_succ (n : ℕ) : (0 : Fin (n + 2)) ≠ 1 := by
  intro h
  have hv := congrArg Fin.val h
  rw [Fin.val_zero, Fin.val_one', Nat.mod_eq_of_lt (by omega)] at hv
  omega

/-- The open slab `{x ∈ ℝ^{n+2} | |x₀| < π / (2 cos θ)}` of width `π / cos θ` supporting the
vertical tilted grim reaper. -/
noncomputable def tiltedGrimReaperSlab (n : ℕ) (θ : ℝ) : Set (EuclideanSpace ℝ (Fin (n + 2))) :=
  {x | |x 0| < Real.pi / (2 * Real.cos θ)}

/-- Unfolding identity for `TranslatingSoliton.tiltedGrimReaperSlab`. -/
theorem tiltedGrimReaperSlab_def (n : ℕ) (θ : ℝ) :
    tiltedGrimReaperSlab n θ = {x | |x 0| < Real.pi / (2 * Real.cos θ)} := by rfl

@[simp, grind =]
theorem mem_tiltedGrimReaperSlab_iff {n : ℕ} {θ : ℝ} {x : EuclideanSpace ℝ (Fin (n + 2))} :
    x ∈ tiltedGrimReaperSlab n θ ↔ |x 0| < Real.pi / (2 * Real.cos θ) := Iff.rfl

/-- `TranslatingSoliton.tiltedGrimReaperSlab n θ` is open in `ℝ^{n+2}`. -/
theorem isOpen_tiltedGrimReaperSlab (n : ℕ) (θ : ℝ) : IsOpen (tiltedGrimReaperSlab n θ) :=
  isOpen_lt (continuous_abs.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (n + 2))).continuous)
    continuous_const

/-- For `θ ∈ (-π/2, π/2)`, the origin lies in `TranslatingSoliton.tiltedGrimReaperSlab n θ`. -/
theorem zero_mem_tiltedGrimReaperSlab (n : ℕ) {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2)) :
    (0 : EuclideanSpace ℝ (Fin (n + 2))) ∈ tiltedGrimReaperSlab n θ := by
  have hc : 0 < Real.cos θ := cos_pos_of_mem_Ioo_pi_div_two hθ
  simp only [mem_tiltedGrimReaperSlab_iff, PiLp.zero_apply, abs_zero]
  exact div_pos Real.pi_pos (by positivity)

/-- For `θ ∈ (-π/2, π/2)`, `TranslatingSoliton.tiltedGrimReaperSlab n θ` is nonempty. -/
theorem nonempty_tiltedGrimReaperSlab (n : ℕ) {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2)) :
    (tiltedGrimReaperSlab n θ).Nonempty :=
  ⟨0, zero_mem_tiltedGrimReaperSlab n hθ⟩

/-- `TranslatingSoliton.tiltedGrimReaperSlab n θ` bundled as
`Opens (EuclideanSpace ℝ (Fin (n + 2)))`. -/
@[expose] noncomputable def tiltedGrimReaperSlabOpen (n : ℕ) (θ : ℝ) :
    Opens (EuclideanSpace ℝ (Fin (n + 2))) :=
  ⟨tiltedGrimReaperSlab n θ, isOpen_tiltedGrimReaperSlab n θ⟩

@[simp, grind =]
theorem coe_tiltedGrimReaperSlabOpen (n : ℕ) (θ : ℝ) :
    (tiltedGrimReaperSlabOpen n θ : Set (EuclideanSpace ℝ (Fin (n + 2)))) =
      tiltedGrimReaperSlab n θ := by rfl

private lemma mul_cos_mem_Ioo_of_mem_tiltedGrimReaperSlab {n : ℕ} {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2)) {x : EuclideanSpace ℝ (Fin (n + 2))}
    (hx : x ∈ tiltedGrimReaperSlab n θ) :
    x 0 * Real.cos θ ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2) := by
  have hc : 0 < Real.cos θ := cos_pos_of_mem_Ioo_pi_div_two hθ
  have habs : |x 0 * Real.cos θ| < Real.pi / 2 := by
    rw [abs_mul, abs_of_pos hc]
    have hlt := mul_lt_mul_of_pos_right (mem_tiltedGrimReaperSlab_iff.mp hx) hc
    have hrhs : Real.pi / (2 * Real.cos θ) * Real.cos θ = Real.pi / 2 := by field_simp [hc.ne']
    rwa [hrhs] at hlt
  have hb := abs_lt.mp habs
  exact ⟨by linarith, hb.2⟩

/-- The vertical tilted grim reaper height function
`u^θ_{\mathrm{tgr}}(x) = -log(cos(x₀ cos θ)) / cos² θ - x₁ tan θ` on `ℝ^{n+2}`. -/
noncomputable def tiltedGrimReaperFun {n : ℕ} (θ : ℝ) (x : EuclideanSpace ℝ (Fin (n + 2))) : ℝ :=
  -Real.log (Real.cos (x 0 * Real.cos θ)) / (Real.cos θ) ^ 2 - x 1 * Real.tan θ

/-- Unfolding identity for `TranslatingSoliton.tiltedGrimReaperFun`. -/
theorem tiltedGrimReaperFun_def (n : ℕ) (θ : ℝ) :
    (tiltedGrimReaperFun θ : EuclideanSpace ℝ (Fin (n + 2)) → ℝ) =
      fun x ↦ -Real.log (Real.cos (x 0 * Real.cos θ)) / (Real.cos θ) ^ 2 - x 1 * Real.tan θ := by
  rfl

@[simp, grind =]
theorem tiltedGrimReaperFun_apply {n : ℕ} (θ : ℝ) (x : EuclideanSpace ℝ (Fin (n + 2))) :
    tiltedGrimReaperFun θ x =
      -Real.log (Real.cos (x 0 * Real.cos θ)) / (Real.cos θ) ^ 2 - x 1 * Real.tan θ := by rfl

/-- For `θ ∈ (-π/2, π/2)`, `TranslatingSoliton.tiltedGrimReaperFun θ` is `C^∞` on
`TranslatingSoliton.tiltedGrimReaperSlab n θ`. -/
theorem contDiffOn_tiltedGrimReaperFun (n : ℕ) {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2)) :
    ContDiffOn ℝ (∞ : ℕ∞ω) (tiltedGrimReaperFun θ) (tiltedGrimReaperSlab n θ) := by
  intro x hx
  have hcos : Real.cos (x 0 * Real.cos θ) ≠ 0 :=
    (cos_pos_of_mem_Ioo_pi_div_two (mul_cos_mem_Ioo_of_mem_tiltedGrimReaperSlab hθ hx)).ne'
  have harg : ContDiff ℝ (∞ : ℕ∞ω) (fun y : EuclideanSpace ℝ (Fin (n + 2)) ↦ y 0 * Real.cos θ) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (n + 2))).contDiff.mul contDiff_const
  have hlin : ContDiff ℝ (∞ : ℕ∞ω) (fun y : EuclideanSpace ℝ (Fin (n + 2)) ↦ y 1 * Real.tan θ) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin (n + 2))).contDiff.mul contDiff_const
  have hcd : ContDiffAt ℝ (∞ : ℕ∞ω) (tiltedGrimReaperFun θ) x := by
    rw [tiltedGrimReaperFun_def]
    exact (((Real.contDiffAt_log.mpr hcos).comp x
      (Real.contDiff_cos.contDiffAt.comp x harg.contDiffAt)).neg.div_const _).sub hlin.contDiffAt
  exact hcd.contDiffWithinAt

private theorem gradient_tiltedGrimReaperFun {n : ℕ} {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2)) {x : EuclideanSpace ℝ (Fin (n + 2))}
    (hx : x ∈ tiltedGrimReaperSlab n θ) (i : Fin (n + 2)) :
    (∇ (tiltedGrimReaperFun θ) x) i =
      if i = 0 then Real.tan (x 0 * Real.cos θ) / Real.cos θ
      else if i = 1 then -Real.tan θ else 0 := by
  have hc : 0 < Real.cos θ := cos_pos_of_mem_Ioo_pi_div_two hθ
  have ht := mul_cos_mem_Ioo_of_mem_tiltedGrimReaperSlab hθ hx
  have h01 := fin_zero_ne_one_succ_succ n
  let π₀ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (n + 2))
  let π₁ := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin (n + 2))
  have harg : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin (n + 2)) ↦ y 0 * Real.cos θ)
      (Real.cos θ • π₀) x := by
    convert π₀.hasFDerivAt (x := x) |>.mul_const (Real.cos θ) using 1
    ext v; simp [π₀, mul_comm]
  have hterm1 : HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin (n + 2)) ↦
        -Real.log (Real.cos (y 0 * Real.cos θ)) / (Real.cos θ) ^ 2)
      (((Real.tan (x 0 * Real.cos θ) * Real.cos θ) / (Real.cos θ) ^ 2) • π₀) x := by
    have hcomp :=
      ((hasDerivAt_neg_log_cos ht).comp_hasFDerivAt x harg).const_mul (((Real.cos θ) ^ 2)⁻¹)
    convert hcomp using 1
    · ext y; simp only [Function.comp_apply, div_eq_inv_mul]
    · ext v; simp [div_eq_mul_inv]; ring
  have hterm2 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin (n + 2)) ↦ y 1 * Real.tan θ)
      (Real.tan θ • π₁) x := by
    convert π₁.hasFDerivAt (x := x) |>.mul_const (Real.tan θ) using 1
    ext v; simp [π₁, mul_comm]
  have hfd : HasFDerivAt (tiltedGrimReaperFun θ)
      (((Real.tan (x 0 * Real.cos θ) * Real.cos θ) / (Real.cos θ) ^ 2) • π₀ -
        Real.tan θ • π₁) x := by
    rw [tiltedGrimReaperFun_def]; exact hterm1.sub hterm2
  rw [gradient_euclidean_apply, hfd.fderiv]
  by_cases hi0 : i = 0
  · subst hi0
    have hp0 : π₀ (EuclideanSpace.single 0 1) = 1 := by simp [π₀]
    have hp1 : π₁ (EuclideanSpace.single 0 1) = 0 := by simp [π₁, h01.symm]
    simp only [↓reduceIte, sub_apply, smul_apply, hp0, hp1, smul_eq_mul, mul_one, mul_zero,
      sub_zero]
    field_simp [hc.ne']
  · by_cases hi1 : i = 1
    · subst hi1; simp [π₀, π₁, h01]
    · simp [π₀, π₁, hi0, hi1]

/-- Area element of `TranslatingSoliton.tiltedGrimReaperFun θ` on
`TranslatingSoliton.tiltedGrimReaperSlab n θ`. -/
theorem graphAreaElement_tiltedGrimReaperFun {n : ℕ} {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2)) {x : EuclideanSpace ℝ (Fin (n + 2))}
    (hx : x ∈ tiltedGrimReaperSlab n θ) :
    graphAreaElement (tiltedGrimReaperFun θ) x =
      (Real.cos θ * Real.cos (x 0 * Real.cos θ))⁻¹ := by
  have hc : 0 < Real.cos θ := cos_pos_of_mem_Ioo_pi_div_two hθ
  have ht := mul_cos_mem_Ioo_of_mem_tiltedGrimReaperSlab hθ hx
  have hct : 0 < Real.cos (x 0 * Real.cos θ) := cos_pos_of_mem_Ioo_pi_div_two ht
  have h01 := fin_zero_ne_one_succ_succ n
  have hnorm : ‖∇ (tiltedGrimReaperFun θ) x‖ ^ 2 =
      (Real.tan (x 0 * Real.cos θ) / Real.cos θ) ^ 2 + (-Real.tan θ) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (n + 2))),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ 1⟩)]
    have hrest : ∑ i ∈ (Finset.univ.erase 0).erase 1,
        ((∇ (tiltedGrimReaperFun θ) x) i) ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      rcases Finset.mem_erase.mp hi with ⟨hi1, hi0'⟩
      have hi0 : i ≠ 0 := (Finset.mem_erase.mp hi0').1
      simp [gradient_tiltedGrimReaperFun hθ hx i, hi0, hi1]
    rw [hrest, add_zero, gradient_tiltedGrimReaperFun hθ hx 0,
      gradient_tiltedGrimReaperFun hθ hx 1]
    simp [h01.symm]
  have hsq : 1 + ‖∇ (tiltedGrimReaperFun θ) x‖ ^ 2 =
      (Real.cos θ * Real.cos (x 0 * Real.cos θ))⁻¹ ^ 2 := by
    rw [hnorm, Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos]
    field_simp [hc.ne', hct.ne']
    nlinarith [Real.sin_sq_add_cos_sq (x 0 * Real.cos θ), Real.sin_sq_add_cos_sq θ]
  rw [graphAreaElement_apply, hsq, Real.sqrt_sq (inv_nonneg.mpr (mul_pos hc hct).le)]

/-- Mean curvature of `TranslatingSoliton.tiltedGrimReaperFun θ` on
`TranslatingSoliton.tiltedGrimReaperSlab n θ`: `H(x) = cos θ cos(x₀ cos θ)`. -/
theorem graphMeanCurvature_tiltedGrimReaperFun {n : ℕ} {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2)) {x : EuclideanSpace ℝ (Fin (n + 2))}
    (hx : x ∈ tiltedGrimReaperSlab n θ) :
    graphMeanCurvature (tiltedGrimReaperFun θ) x =
      Real.cos θ * Real.cos (x 0 * Real.cos θ) := by
  have hc : 0 < Real.cos θ := cos_pos_of_mem_Ioo_pi_div_two hθ
  have h01 := fin_zero_ne_one_succ_succ n
  let π₀ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (n + 2))
  have harg : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin (n + 2)) ↦ y 0 * Real.cos θ)
      (Real.cos θ • π₀) x := by
    convert π₀.hasFDerivAt (x := x) |>.mul_const (Real.cos θ) using 1
    ext v; simp [π₀, mul_comm]
  have hcd2 : ContDiffAt ℝ 2 (tiltedGrimReaperFun θ) x :=
    ((contDiffOn_tiltedGrimReaperFun n hθ).contDiffAt
      ((isOpen_tiltedGrimReaperSlab n θ).mem_nhds hx)).of_le (by simp)
  rw [graphMeanCurvature_eq_sum_fderiv_div_graphAreaElement hcd2]
  have hterm (i : Fin (n + 2)) :
      fderiv ℝ (fun y ↦ (∇ (tiltedGrimReaperFun θ) y) i /
          graphAreaElement (tiltedGrimReaperFun θ) y) x (EuclideanSpace.single i 1) =
        if i = 0 then Real.cos θ * Real.cos (x 0 * Real.cos θ) else 0 := by
    by_cases hi0 : i = 0
    · subst hi0
      simp only [↓reduceIte]
      have hev : (fun y ↦ (∇ (tiltedGrimReaperFun θ) y) 0 /
            graphAreaElement (tiltedGrimReaperFun θ) y) =ᶠ[𝓝 x]
          fun y ↦ Real.sin (y 0 * Real.cos θ) := by
        filter_upwards [(isOpen_tiltedGrimReaperSlab n θ).mem_nhds hx] with y hy
        have hcy : 0 < Real.cos (y 0 * Real.cos θ) :=
          cos_pos_of_mem_Ioo_pi_div_two (mul_cos_mem_Ioo_of_mem_tiltedGrimReaperSlab hθ hy)
        rw [gradient_tiltedGrimReaperFun hθ hy 0, graphAreaElement_tiltedGrimReaperFun hθ hy]
        simp only [↓reduceIte, Real.tan_eq_sin_div_cos]
        field_simp [hc.ne', hcy.ne']
      have hsin := (Real.hasDerivAt_sin (x 0 * Real.cos θ)).comp_hasFDerivAt x harg
      rw [(hev.hasFDerivAt_iff.mpr hsin).fderiv]; simp [π₀, mul_comm]
    · simp only [hi0, ↓reduceIte]
      by_cases hi1 : i = 1
      · subst hi1
        have hev : (fun y ↦ (∇ (tiltedGrimReaperFun θ) y) 1 /
              graphAreaElement (tiltedGrimReaperFun θ) y) =ᶠ[𝓝 x]
            fun y ↦ -Real.sin θ * Real.cos (y 0 * Real.cos θ) := by
          filter_upwards [(isOpen_tiltedGrimReaperSlab n θ).mem_nhds hx] with y hy
          rw [gradient_tiltedGrimReaperFun hθ hy 1, graphAreaElement_tiltedGrimReaperFun hθ hy]
          simp only [h01.symm, ↓reduceIte, Real.tan_eq_sin_div_cos]
          field_simp [hc.ne']
        have hcos_fd :=
          ((Real.hasDerivAt_cos (x 0 * Real.cos θ)).comp_hasFDerivAt x harg).const_mul (-Real.sin θ)
        rw [(hev.hasFDerivAt_iff.mpr hcos_fd).fderiv]
        have hp0 : π₀ (EuclideanSpace.single 1 1) = 0 := by simp [π₀, h01]
        simp [hp0]
      · have hev : (fun y ↦ (∇ (tiltedGrimReaperFun θ) y) i /
              graphAreaElement (tiltedGrimReaperFun θ) y) =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
          filter_upwards [(isOpen_tiltedGrimReaperSlab n θ).mem_nhds hx] with y hy
          simp [gradient_tiltedGrimReaperFun hθ hy i, hi0, hi1]
        rw [(hev.hasFDerivAt_iff.mpr (hasFDerivAt_const (0 : ℝ) x)).fderiv]; simp
  simp_rw [hterm]
  rw [Finset.sum_eq_single 0]
  · simp only [↓reduceIte]
  · intro i _ hi; simp [hi]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- `TranslatingSoliton.tiltedGrimReaperFun θ` is an upward vertical graphical translating soliton
on `TranslatingSoliton.tiltedGrimReaperSlab n θ`. -/
theorem isGraphicalTranslatorOn_tiltedGrimReaperFun (n : ℕ) {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2)) :
    IsGraphicalTranslatorOn (tiltedGrimReaperSlab n θ)
      (EuclideanSpace.single (Fin.last (n + 2)) (1 : ℝ)) (tiltedGrimReaperFun θ) := by
  rw [isGraphicalTranslatorOn_iff]
  refine ⟨nonempty_tiltedGrimReaperSlab n hθ, isOpen_tiltedGrimReaperSlab n θ, by simp,
    contDiffOn_tiltedGrimReaperFun n hθ, fun x hx ↦ ?_⟩
  rw [graphMeanCurvature_tiltedGrimReaperFun hθ hx, EuclideanSpace.inner_single_right, conj_trivial,
    graphUpwardNormal_last, one_mul, graphAreaElement_tiltedGrimReaperFun hθ hx, inv_inv]

/-- The tilted grim reaper graph is closed in `ℝ^{n+3}`. -/
theorem isClosed_image_tiltedGrimReaperFun (n : ℕ) {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2)) :
    IsClosed (graphImmersion (tiltedGrimReaperFun θ) '' tiltedGrimReaperSlab n θ) := by
  have hc : 0 < Real.cos θ := cos_pos_of_mem_Ioo_pi_div_two hθ
  refine isSeqClosed_iff_isClosed.mp fun seq p hmem hp ↦ ?_
  choose x hx hxeq using hmem
  let x₀ := horizontalProj p
  let y₀ := p (Fin.last (n + 2))
  obtain ⟨hx_lim, hy_lim⟩ := tendsto_graphImmersion_proj_and_last hxeq hp
  have hx0_lim : Tendsto (fun k ↦ x k 0) atTop (𝓝 (x₀ 0)) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (n + 2))).continuous.tendsto x₀).comp hx_lim
  have hx1_lim : Tendsto (fun k ↦ x k 1) atTop (𝓝 (x₀ 1)) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin (n + 2))).continuous.tendsto x₀).comp hx_lim
  have habs_le : |x₀ 0| ≤ Real.pi / (2 * Real.cos θ) :=
    le_of_tendsto (continuous_abs.tendsto (x₀ 0) |>.comp hx0_lim)
      (Eventually.of_forall fun k ↦ (mem_tiltedGrimReaperSlab_iff.mp (hx k)).le)
  have ht_le : |x₀ 0 * Real.cos θ| ≤ Real.pi / 2 := by
    rw [abs_mul, abs_of_pos hc]
    have hmul := mul_le_mul_of_nonneg_right habs_le hc.le
    have hrhs : Real.pi / (2 * Real.cos θ) * Real.cos θ = Real.pi / 2 := by field_simp [hc.ne']
    rwa [hrhs] at hmul
  have hcos_eq (k : ℕ) : Real.cos (x k 0 * Real.cos θ) =
      Real.exp (-(Real.cos θ) ^ 2 * (tiltedGrimReaperFun θ (x k) + x k 1 * Real.tan θ)) := by
    have hck : 0 < Real.cos (x k 0 * Real.cos θ) :=
      cos_pos_of_mem_Ioo_pi_div_two (mul_cos_mem_Ioo_of_mem_tiltedGrimReaperSlab hθ (hx k))
    have hexp : -(Real.cos θ) ^ 2 * (tiltedGrimReaperFun θ (x k) + x k 1 * Real.tan θ) =
        Real.log (Real.cos (x k 0 * Real.cos θ)) := by
      rw [tiltedGrimReaperFun_apply]; field_simp [hc.ne']; ring
    rw [hexp, Real.exp_log hck]
  have hcos_lim1 : Tendsto (fun k ↦ Real.cos (x k 0 * Real.cos θ)) atTop
      (𝓝 (Real.cos (x₀ 0 * Real.cos θ))) :=
    (Real.continuous_cos.tendsto _).comp (hx0_lim.mul_const _)
  let E₀ := -(Real.cos θ) ^ 2 * (y₀ + x₀ 1 * Real.tan θ)
  have hcos_lim2 : Tendsto (fun k ↦ Real.cos (x k 0 * Real.cos θ)) atTop (𝓝 (Real.exp E₀)) := by
    simp_rw [hcos_eq]
    exact (Real.continuous_exp.tendsto E₀).comp
      (tendsto_const_nhds.mul (hy_lim.add (hx1_lim.mul_const _)))
  have hcos_val : Real.cos (x₀ 0 * Real.cos θ) = Real.exp E₀ :=
    tendsto_nhds_unique hcos_lim1 hcos_lim2
  have ht_mem : x₀ 0 * Real.cos θ ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2) :=
    mem_Ioo_pi_div_two_of_cos_pos (by linarith [(abs_le.mp ht_le).1]) (abs_le.mp ht_le).2
      (hcos_val.symm ▸ Real.exp_pos E₀)
  have hx₀_mem : x₀ ∈ tiltedGrimReaperSlab n θ := by
    rw [mem_tiltedGrimReaperSlab_iff, lt_div_iff₀ (by positivity)]
    have habs_lt : |x₀ 0 * Real.cos θ| < Real.pi / 2 :=
      abs_lt.mpr ⟨by linarith [ht_mem.1], ht_mem.2⟩
    rw [abs_mul, abs_of_pos hc] at habs_lt
    linarith
  refine ⟨x₀, hx₀_mem, ?_⟩
  ext j; refine Fin.lastCases ?_ (fun i ↦ by simp [x₀]) j
  rw [graphImmersion_last, tiltedGrimReaperFun_apply, hcos_val, Real.log_exp]
  dsimp [E₀]; field_simp [hc.ne']; ring

/-- `TranslatingSoliton.tiltedGrimReaperFun θ` is intrinsically complete on
`TranslatingSoliton.tiltedGrimReaperSlabOpen n θ`. -/
theorem isIntrinsicCompleteGraphOn_tiltedGrimReaperFun (n : ℕ) {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2)) :
    IsIntrinsicCompleteGraphOn (tiltedGrimReaperSlabOpen n θ) (tiltedGrimReaperFun θ)
      (contDiffOn_tiltedGrimReaperFun n hθ) :=
  isIntrinsicCompleteGraphOn_of_isClosed_image (contDiffOn_tiltedGrimReaperFun n hθ)
    (isClosed_image_tiltedGrimReaperFun n hθ)

/-- `TranslatingSoliton.tiltedGrimReaperFun θ` is not affine on
`TranslatingSoliton.tiltedGrimReaperSlab n θ`. -/
theorem not_isAffineGraphFunOn_tiltedGrimReaperFun (n : ℕ) {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2)) :
    ¬ IsAffineGraphFunOn (tiltedGrimReaperSlab n θ) (tiltedGrimReaperFun θ) := by
  have hc : 0 < Real.cos θ := cos_pos_of_mem_Ioo_pi_div_two hθ
  have h01 := fin_zero_ne_one_succ_succ n
  rw [isAffineGraphFunOn_iff]
  rintro ⟨a, c, haff⟩
  let v : EuclideanSpace ℝ (Fin (n + 2)) :=
    (Real.pi / (3 * Real.cos θ)) • EuclideanSpace.single 0 (1 : ℝ)
  have hv_mem : v ∈ tiltedGrimReaperSlab n θ := by
    have h3c : 0 < 3 * Real.cos θ := mul_pos (by norm_num) hc
    simp only [v, mem_tiltedGrimReaperSlab_iff, PiLp.smul_apply, PiLp.single_apply, ↓reduceIte,
      smul_eq_mul, mul_one, abs_div, abs_of_pos Real.pi_pos, abs_of_pos h3c]
    exact div_lt_div_of_pos_left Real.pi_pos (by positivity) (by linarith)
  have hnv_mem : -v ∈ tiltedGrimReaperSlab n θ := by
    rw [mem_tiltedGrimReaperSlab_iff, PiLp.neg_apply, abs_neg]
    exact mem_tiltedGrimReaperSlab_iff.mp hv_mem
  have h0 := haff 0 (zero_mem_tiltedGrimReaperSlab n hθ)
  have h1 := haff v hv_mem
  have h2 := haff (-v) hnv_mem
  simp only [tiltedGrimReaperFun_apply, PiLp.zero_apply, zero_mul, Real.cos_zero, Real.log_one,
    neg_zero, zero_div, sub_zero, inner_zero_right, add_zero] at h0
  subst a
  have hv0 : v 0 * Real.cos θ = Real.pi / 3 := by
    simp only [v, PiLp.smul_apply, PiLp.single_apply, ↓reduceIte, smul_eq_mul, mul_one]
    field_simp [hc.ne']
  have hv1 : v 1 = 0 := by simp [v, h01.symm]
  have hnv0 : (-v) 0 * Real.cos θ = -(Real.pi / 3) := by
    rw [PiLp.neg_apply, neg_mul, hv0]
  have hnv1 : (-v) 1 = 0 := by simp [hv1]
  rw [tiltedGrimReaperFun_apply, hv0, hv1, Real.cos_pi_div_three, zero_mul, sub_zero, zero_add]
    at h1
  rw [tiltedGrimReaperFun_apply, hnv0, hnv1, Real.cos_neg, Real.cos_pi_div_three, zero_mul,
    sub_zero, inner_neg_right, zero_add] at h2
  have hpos : 0 < -Real.log (1 / 2 : ℝ) / (Real.cos θ) ^ 2 := by
    rw [one_div, Real.log_inv, neg_neg]
    exact div_pos (Real.log_pos (by norm_num)) (sq_pos_of_pos hc)
  linarith

/-- Unit translating velocity `T_θ = sin θ e₁ + cos θ e_{n+3} ∈ ℝ^{n+3}` of the rotated grim
reaper. -/
noncomputable def rotatedGrimReaperVelocity {n : ℕ} (θ : ℝ) : EuclideanSpace ℝ (Fin (n + 3)) :=
  Real.sin θ • EuclideanSpace.single (1 : Fin (n + 2)).castSucc (1 : ℝ) +
    Real.cos θ • EuclideanSpace.single (Fin.last (n + 2)) (1 : ℝ)

/-- Unfolding identity for `TranslatingSoliton.rotatedGrimReaperVelocity`. -/
theorem rotatedGrimReaperVelocity_def (n : ℕ) (θ : ℝ) :
    (rotatedGrimReaperVelocity θ : EuclideanSpace ℝ (Fin (n + 3))) =
      Real.sin θ • EuclideanSpace.single (1 : Fin (n + 2)).castSucc (1 : ℝ) +
        Real.cos θ • EuclideanSpace.single (Fin.last (n + 2)) (1 : ℝ) := by rfl

/-- `TranslatingSoliton.rotatedGrimReaperVelocity θ` has unit Euclidean norm. -/
@[simp, grind =]
theorem norm_rotatedGrimReaperVelocity {n : ℕ} (θ : ℝ) :
    ‖(rotatedGrimReaperVelocity θ : EuclideanSpace ℝ (Fin (n + 3)))‖ = 1 := by
  have hhp : horizontalProj (rotatedGrimReaperVelocity (n := n) θ) =
      Real.sin θ • EuclideanSpace.single (1 : Fin (n + 2)) (1 : ℝ) := by
    ext i
    simp only [rotatedGrimReaperVelocity, map_add, map_smul, horizontalProj_single_last, smul_zero,
      add_zero, PiLp.smul_apply, horizontalProj_apply_coord, PiLp.single_apply, Fin.castSucc_inj]
  have hlast : (rotatedGrimReaperVelocity (n := n) θ) (Fin.last (n + 2)) = Real.cos θ := by
    simp only [rotatedGrimReaperVelocity, PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply,
      Fin.castSucc_one, ↓reduceIte, smul_eq_mul, mul_one]
    have hne : Fin.last (n + 2) ≠ (1 : Fin (n + 3)) := fun h ↦ by
      have hv := congrArg Fin.val h; simp at hv
    simp [hne]
  have h1_norm : ‖(EuclideanSpace.single (1 : Fin (n + 2)) (1 : ℝ))‖ = 1 := by simp
  have hsq := norm_sq_eq_norm_sq_horizontalProj_add_sq_last (rotatedGrimReaperVelocity (n := n) θ)
  rw [hhp, hlast, norm_smul, Real.norm_eq_abs, h1_norm, mul_one, sq_abs,
    Real.sin_sq_add_cos_sq] at hsq
  nlinarith [norm_nonneg (rotatedGrimReaperVelocity (n := n) θ)]

/-- For `θ ∈ (-π/2, π/2)` with `θ ≠ 0`, `TranslatingSoliton.rotatedGrimReaperVelocity θ` is
non-vertical. -/
theorem isNonVerticalDirection_rotatedGrimReaperVelocity {n : ℕ} {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2)) (hθ0 : θ ≠ 0) :
    IsNonVerticalDirection (rotatedGrimReaperVelocity (n := n) θ) := by
  rw [isNonVerticalDirection_iff_horizontalProj_ne_zero]
  intro h0
  have hcoord := congrArg (fun v : EuclideanSpace ℝ (Fin (n + 2)) ↦ v 1) h0
  simp only [rotatedGrimReaperVelocity, map_add, map_smul, horizontalProj_single_last, smul_zero,
    add_zero, PiLp.smul_apply, horizontalProj_apply_coord, PiLp.single_apply, ↓reduceIte,
    smul_eq_mul, mul_one, PiLp.zero_apply] at hcoord
  rcases lt_or_gt_of_ne hθ0 with hlt | hgt
  · have hneg : Real.sin θ < 0 :=
      Real.sin_neg_of_neg_of_neg_pi_lt hlt (by linarith [hθ.1, Real.pi_pos])
    linarith
  · have hpos : 0 < Real.sin θ :=
      Real.sin_pos_of_pos_of_lt_pi hgt (by linarith [hθ.2, Real.pi_pos])
    linarith

/-- The non-vertical rotated grim reaper height function
`ũ^θ_{\mathrm{gr}}(x) = -log(cos x₀) / cos θ - x₁ tan θ` on `ℝ^{n+2}`. -/
noncomputable def rotatedGrimReaperFun {n : ℕ} (θ : ℝ) (x : EuclideanSpace ℝ (Fin (n + 2))) : ℝ :=
  -Real.log (Real.cos (x 0)) / Real.cos θ - x 1 * Real.tan θ

/-- Unfolding identity for `TranslatingSoliton.rotatedGrimReaperFun`. -/
theorem rotatedGrimReaperFun_def (n : ℕ) (θ : ℝ) :
    (rotatedGrimReaperFun θ : EuclideanSpace ℝ (Fin (n + 2)) → ℝ) =
      fun x ↦ -Real.log (Real.cos (x 0)) / Real.cos θ - x 1 * Real.tan θ := by rfl

@[simp, grind =]
theorem rotatedGrimReaperFun_apply {n : ℕ} (θ : ℝ) (x : EuclideanSpace ℝ (Fin (n + 2))) :
    rotatedGrimReaperFun θ x = -Real.log (Real.cos (x 0)) / Real.cos θ - x 1 * Real.tan θ := by rfl

/-- `TranslatingSoliton.rotatedGrimReaperFun θ` is `C^∞` on
`TranslatingSoliton.grimReaperSlab (n + 1)`. -/
theorem contDiffOn_rotatedGrimReaperFun (n : ℕ) (θ : ℝ) :
    ContDiffOn ℝ (∞ : ℕ∞ω) (rotatedGrimReaperFun θ) (grimReaperSlab (n + 1)) := by
  have heq : (rotatedGrimReaperFun θ : EuclideanSpace ℝ (Fin (n + 2)) → ℝ) =
      fun x ↦ grimReaperFun x / Real.cos θ - x 1 * Real.tan θ := by
    ext x; rfl
  have hlin : ContDiff ℝ (∞ : ℕ∞ω) (fun x : EuclideanSpace ℝ (Fin (n + 2)) ↦ x 1 * Real.tan θ) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin (n + 2))).contDiff.mul contDiff_const
  rw [heq]
  exact ((contDiffOn_grimReaperFun (n + 1)).div_const (Real.cos θ)).sub hlin.contDiffOn

private theorem gradient_rotatedGrimReaperFun {n : ℕ} {θ : ℝ}
    {x : EuclideanSpace ℝ (Fin (n + 2))} (hx : x ∈ grimReaperSlab (n + 1)) (i : Fin (n + 2)) :
    (∇ (rotatedGrimReaperFun θ) x) i =
      if i = 0 then Real.tan (x 0) / Real.cos θ
      else if i = 1 then -Real.tan θ else 0 := by
  have h01 := fin_zero_ne_one_succ_succ n
  let π₀ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (n + 2))
  let π₁ := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin (n + 2))
  have hterm1 : HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin (n + 2)) ↦ -Real.log (Real.cos (y 0)) / Real.cos θ)
      ((Real.tan (x 0) / Real.cos θ) • π₀) x := by
    have hcomp :=
      ((hasDerivAt_neg_log_cos (mem_grimReaperSlab_iff.mp hx)).comp_hasFDerivAt x
        π₀.hasFDerivAt).const_mul (Real.cos θ)⁻¹
    convert hcomp using 1
    · ext y; simp [π₀, div_eq_inv_mul]
    · ext v; simp [div_eq_mul_inv]; ring
  have hterm2 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin (n + 2)) ↦ y 1 * Real.tan θ)
      (Real.tan θ • π₁) x := by
    convert π₁.hasFDerivAt (x := x) |>.mul_const (Real.tan θ) using 1
    ext v; simp [π₁, mul_comm]
  have hfd : HasFDerivAt (rotatedGrimReaperFun θ)
      ((Real.tan (x 0) / Real.cos θ) • π₀ - Real.tan θ • π₁) x := by
    rw [rotatedGrimReaperFun_def]; exact hterm1.sub hterm2
  rw [gradient_euclidean_apply, hfd.fderiv]
  by_cases hi0 : i = 0
  · subst hi0; simp [π₀, π₁, h01.symm]
  · by_cases hi1 : i = 1
    · subst hi1; simp [π₀, π₁, h01]
    · simp [π₀, π₁, hi0, hi1]

/-- Area element of `TranslatingSoliton.rotatedGrimReaperFun θ` on
`TranslatingSoliton.grimReaperSlab (n + 1)`. -/
theorem graphAreaElement_rotatedGrimReaperFun {n : ℕ} {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2)) {x : EuclideanSpace ℝ (Fin (n + 2))}
    (hx : x ∈ grimReaperSlab (n + 1)) :
    graphAreaElement (rotatedGrimReaperFun θ) x =
      (Real.cos θ * Real.cos (x 0))⁻¹ := by
  have hc : 0 < Real.cos θ := cos_pos_of_mem_Ioo_pi_div_two hθ
  have hcx : 0 < Real.cos (x 0) := cos_pos_of_mem_grimReaperSlab hx
  have h01 := fin_zero_ne_one_succ_succ n
  have hnorm : ‖∇ (rotatedGrimReaperFun θ) x‖ ^ 2 =
      (Real.tan (x 0) / Real.cos θ) ^ 2 + (-Real.tan θ) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (n + 2))),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ 1⟩)]
    have hrest : ∑ i ∈ (Finset.univ.erase 0).erase 1,
        ((∇ (rotatedGrimReaperFun θ) x) i) ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      rcases Finset.mem_erase.mp hi with ⟨hi1, hi0'⟩
      have hi0 : i ≠ 0 := (Finset.mem_erase.mp hi0').1
      simp [gradient_rotatedGrimReaperFun hx i, hi0, hi1]
    rw [hrest, add_zero, gradient_rotatedGrimReaperFun hx 0, gradient_rotatedGrimReaperFun hx 1]
    simp [h01.symm]
  have hsq : 1 + ‖∇ (rotatedGrimReaperFun θ) x‖ ^ 2 =
      (Real.cos θ * Real.cos (x 0))⁻¹ ^ 2 := by
    rw [hnorm, Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos]
    field_simp [hc.ne', hcx.ne']
    nlinarith [Real.sin_sq_add_cos_sq (x 0), Real.sin_sq_add_cos_sq θ]
  rw [graphAreaElement_apply, hsq, Real.sqrt_sq (inv_nonneg.mpr (mul_pos hc hcx).le)]

/-- Mean curvature of `TranslatingSoliton.rotatedGrimReaperFun θ` on
`TranslatingSoliton.grimReaperSlab (n + 1)`: `H(x) = cos x₀`. -/
theorem graphMeanCurvature_rotatedGrimReaperFun {n : ℕ} {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2)) {x : EuclideanSpace ℝ (Fin (n + 2))}
    (hx : x ∈ grimReaperSlab (n + 1)) :
    graphMeanCurvature (rotatedGrimReaperFun θ) x = Real.cos (x 0) := by
  have hc : 0 < Real.cos θ := cos_pos_of_mem_Ioo_pi_div_two hθ
  have h01 := fin_zero_ne_one_succ_succ n
  let π₀ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (n + 2))
  have hcd2 : ContDiffAt ℝ 2 (rotatedGrimReaperFun θ) x :=
    ((contDiffOn_rotatedGrimReaperFun n θ).contDiffAt
      ((isOpen_grimReaperSlab (n + 1)).mem_nhds hx)).of_le (by simp)
  rw [graphMeanCurvature_eq_sum_fderiv_div_graphAreaElement hcd2]
  have hterm (i : Fin (n + 2)) :
      fderiv ℝ (fun y ↦ (∇ (rotatedGrimReaperFun θ) y) i /
          graphAreaElement (rotatedGrimReaperFun θ) y) x (EuclideanSpace.single i 1) =
        if i = 0 then Real.cos (x 0) else 0 := by
    by_cases hi0 : i = 0
    · subst hi0
      simp only [↓reduceIte]
      have hev : (fun y ↦ (∇ (rotatedGrimReaperFun θ) y) 0 /
            graphAreaElement (rotatedGrimReaperFun θ) y) =ᶠ[𝓝 x]
          fun y ↦ Real.sin (y 0) := by
        filter_upwards [(isOpen_grimReaperSlab (n + 1)).mem_nhds hx] with y hy
        have hcy : 0 < Real.cos (y 0) := cos_pos_of_mem_grimReaperSlab hy
        rw [gradient_rotatedGrimReaperFun hy 0, graphAreaElement_rotatedGrimReaperFun hθ hy]
        simp only [↓reduceIte, Real.tan_eq_sin_div_cos]
        field_simp [hc.ne', hcy.ne']
      have hsin : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin (n + 2)) ↦ Real.sin (y 0))
          (Real.cos (x 0) • π₀) x := by
        convert (Real.hasDerivAt_sin (x 0)).comp_hasFDerivAt x π₀.hasFDerivAt using 1
        ext v; simp [π₀]
      rw [(hev.hasFDerivAt_iff.mpr hsin).fderiv]; simp [π₀]
    · simp only [hi0, ↓reduceIte]
      by_cases hi1 : i = 1
      · subst hi1
        have hev : (fun y ↦ (∇ (rotatedGrimReaperFun θ) y) 1 /
              graphAreaElement (rotatedGrimReaperFun θ) y) =ᶠ[𝓝 x]
            fun y ↦ -Real.sin θ * Real.cos (y 0) := by
          filter_upwards [(isOpen_grimReaperSlab (n + 1)).mem_nhds hx] with y hy
          rw [gradient_rotatedGrimReaperFun hy 1, graphAreaElement_rotatedGrimReaperFun hθ hy]
          simp only [h01.symm, ↓reduceIte, Real.tan_eq_sin_div_cos]
          field_simp [hc.ne']
        have hcos_fd :=
          ((Real.hasDerivAt_cos (x 0)).comp_hasFDerivAt x π₀.hasFDerivAt).const_mul (-Real.sin θ)
        rw [(hev.hasFDerivAt_iff.mpr hcos_fd).fderiv]
        have hp0 : π₀ (EuclideanSpace.single 1 1) = 0 := by simp [π₀, h01]
        simp [hp0]
      · have hev : (fun y ↦ (∇ (rotatedGrimReaperFun θ) y) i /
              graphAreaElement (rotatedGrimReaperFun θ) y) =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
          filter_upwards [(isOpen_grimReaperSlab (n + 1)).mem_nhds hx] with y hy
          simp [gradient_rotatedGrimReaperFun hy i, hi0, hi1]
        rw [(hev.hasFDerivAt_iff.mpr (hasFDerivAt_const (0 : ℝ) x)).fderiv]; simp
  simp_rw [hterm]
  rw [Finset.sum_eq_single 0]
  · simp only [↓reduceIte]
  · intro i _ hi; simp [hi]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Strict mean-convexity `H(x) > 0` of `TranslatingSoliton.rotatedGrimReaperFun θ` on
`TranslatingSoliton.grimReaperSlab (n + 1)`. -/
theorem graphMeanCurvature_rotatedGrimReaperFun_pos {n : ℕ} {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2)) {x : EuclideanSpace ℝ (Fin (n + 2))}
    (hx : x ∈ grimReaperSlab (n + 1)) :
    0 < graphMeanCurvature (rotatedGrimReaperFun θ) x := by
  rw [graphMeanCurvature_rotatedGrimReaperFun hθ hx]
  exact cos_pos_of_mem_grimReaperSlab hx

/-- `TranslatingSoliton.rotatedGrimReaperFun θ` is a graphical translating soliton on
`TranslatingSoliton.grimReaperSlab (n + 1)` moving with velocity
`TranslatingSoliton.rotatedGrimReaperVelocity θ`. -/
theorem isGraphicalTranslatorOn_rotatedGrimReaperFun (n : ℕ) {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2)) :
    IsGraphicalTranslatorOn (grimReaperSlab (n + 1)) (rotatedGrimReaperVelocity θ)
      (rotatedGrimReaperFun θ) := by
  have hc : 0 < Real.cos θ := cos_pos_of_mem_Ioo_pi_div_two hθ
  have h01 := fin_zero_ne_one_succ_succ n
  rw [isGraphicalTranslatorOn_iff]
  refine ⟨nonempty_grimReaperSlab (n + 1), isOpen_grimReaperSlab (n + 1),
    norm_rotatedGrimReaperVelocity θ, contDiffOn_rotatedGrimReaperFun n θ, fun x hx ↦ ?_⟩
  rw [graphMeanCurvature_rotatedGrimReaperFun hθ hx,
    inner_graphUpwardNormal_eq_div_graphAreaElement, graphAreaElement_rotatedGrimReaperFun hθ hx]
  have hhp : horizontalProj (rotatedGrimReaperVelocity (n := n) θ) =
      Real.sin θ • EuclideanSpace.single (1 : Fin (n + 2)) (1 : ℝ) := by
    ext i
    simp only [rotatedGrimReaperVelocity, map_add, map_smul, horizontalProj_single_last, smul_zero,
      add_zero, PiLp.smul_apply, horizontalProj_apply_coord, PiLp.single_apply, Fin.castSucc_inj]
  have hlast : (rotatedGrimReaperVelocity (n := n) θ) (Fin.last (n + 2)) = Real.cos θ := by
    simp only [rotatedGrimReaperVelocity, PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply,
      Fin.castSucc_one, ↓reduceIte, smul_eq_mul, mul_one]
    have hne : Fin.last (n + 2) ≠ (1 : Fin (n + 3)) := fun h ↦ by
      have hv := congrArg Fin.val h; simp at hv
    simp [hne]
  rw [hhp, hlast, inner_smul_right, EuclideanSpace.inner_single_right, conj_trivial, one_mul,
    gradient_rotatedGrimReaperFun hx 1]
  simp only [h01.symm, ↓reduceIte, Real.tan_eq_sin_div_cos]
  field_simp [hc.ne']
  rw [Real.sin_sq_add_cos_sq θ]
  ring

/-- The rotated grim reaper graph is closed in `ℝ^{n+3}`. -/
theorem isClosed_image_rotatedGrimReaperFun (n : ℕ) {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2)) :
    IsClosed (graphImmersion (rotatedGrimReaperFun θ) '' grimReaperSlab (n + 1)) := by
  have hc : 0 < Real.cos θ := cos_pos_of_mem_Ioo_pi_div_two hθ
  refine isSeqClosed_iff_isClosed.mp fun seq p hmem hp ↦ ?_
  choose x hx hxeq using hmem
  let x₀ := horizontalProj p
  let y₀ := p (Fin.last (n + 2))
  obtain ⟨hx_lim, hy_lim⟩ := tendsto_graphImmersion_proj_and_last hxeq hp
  have hx0_lim : Tendsto (fun k ↦ x k 0) atTop (𝓝 (x₀ 0)) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (n + 2))).continuous.tendsto x₀).comp hx_lim
  have hx1_lim : Tendsto (fun k ↦ x k 1) atTop (𝓝 (x₀ 1)) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin (n + 2))).continuous.tendsto x₀).comp hx_lim
  have hle1 : -Real.pi / 2 ≤ x₀ 0 :=
    ge_of_tendsto hx0_lim (Eventually.of_forall fun k ↦ (mem_grimReaperSlab_iff.mp (hx k)).1.le)
  have hle2 : x₀ 0 ≤ Real.pi / 2 :=
    le_of_tendsto hx0_lim (Eventually.of_forall fun k ↦ (mem_grimReaperSlab_iff.mp (hx k)).2.le)
  have hcos_eq (k : ℕ) : Real.cos (x k 0) =
      Real.exp (-Real.cos θ * (rotatedGrimReaperFun θ (x k) + x k 1 * Real.tan θ)) := by
    have hck : 0 < Real.cos (x k 0) := cos_pos_of_mem_grimReaperSlab (hx k)
    have hexp : -Real.cos θ * (rotatedGrimReaperFun θ (x k) + x k 1 * Real.tan θ) =
        Real.log (Real.cos (x k 0)) := by
      rw [rotatedGrimReaperFun_apply]; field_simp [hc.ne']; ring
    rw [hexp, Real.exp_log hck]
  have hcos_lim1 : Tendsto (fun k ↦ Real.cos (x k 0)) atTop (𝓝 (Real.cos (x₀ 0))) :=
    (Real.continuous_cos.tendsto (x₀ 0)).comp hx0_lim
  let E₀ := -Real.cos θ * (y₀ + x₀ 1 * Real.tan θ)
  have hcos_lim2 : Tendsto (fun k ↦ Real.cos (x k 0)) atTop (𝓝 (Real.exp E₀)) := by
    simp_rw [hcos_eq]
    exact (Real.continuous_exp.tendsto E₀).comp
      (tendsto_const_nhds.mul (hy_lim.add (hx1_lim.mul_const _)))
  have hcos_val : Real.cos (x₀ 0) = Real.exp E₀ := tendsto_nhds_unique hcos_lim1 hcos_lim2
  have hx₀_mem : x₀ ∈ grimReaperSlab (n + 1) :=
    mem_grimReaperSlab_iff.mpr
      (mem_Ioo_pi_div_two_of_cos_pos hle1 hle2 (hcos_val.symm ▸ Real.exp_pos E₀))
  refine ⟨x₀, hx₀_mem, ?_⟩
  ext j; refine Fin.lastCases ?_ (fun i ↦ by simp [x₀]) j
  rw [graphImmersion_last, rotatedGrimReaperFun_apply, hcos_val, Real.log_exp]
  dsimp [E₀]; field_simp [hc.ne']; ring

/-- `TranslatingSoliton.rotatedGrimReaperFun θ` is intrinsically complete on
`TranslatingSoliton.grimReaperSlabOpen (n + 1)`. -/
theorem isIntrinsicCompleteGraphOn_rotatedGrimReaperFun (n : ℕ) {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2)) :
    IsIntrinsicCompleteGraphOn (grimReaperSlabOpen (n + 1)) (rotatedGrimReaperFun θ)
      (contDiffOn_rotatedGrimReaperFun n θ) :=
  isIntrinsicCompleteGraphOn_of_isClosed_image (contDiffOn_rotatedGrimReaperFun n θ)
    (isClosed_image_rotatedGrimReaperFun n hθ)

/-- `TranslatingSoliton.rotatedGrimReaperFun θ` is not affine on
`TranslatingSoliton.grimReaperSlab (n + 1)`. -/
theorem not_isAffineGraphFunOn_rotatedGrimReaperFun (n : ℕ) {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2)) :
    ¬ IsAffineGraphFunOn (grimReaperSlab (n + 1)) (rotatedGrimReaperFun θ) := by
  have hc : 0 < Real.cos θ := cos_pos_of_mem_Ioo_pi_div_two hθ
  have h01 := fin_zero_ne_one_succ_succ n
  rw [isAffineGraphFunOn_iff]
  rintro ⟨a, c, haff⟩
  let v : EuclideanSpace ℝ (Fin (n + 2)) := (Real.pi / 3) • EuclideanSpace.single 0 (1 : ℝ)
  have hv_mem : v ∈ grimReaperSlab (n + 1) := by
    simp only [v, mem_grimReaperSlab_iff, PiLp.smul_apply, PiLp.single_apply, ↓reduceIte,
      smul_eq_mul, mul_one]
    exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hnv_mem : -v ∈ grimReaperSlab (n + 1) := by
    simp only [v, mem_grimReaperSlab_iff, PiLp.neg_apply, PiLp.smul_apply, PiLp.single_apply,
      ↓reduceIte, smul_eq_mul, mul_one]
    exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have h0 := haff 0 (zero_mem_grimReaperSlab (n + 1))
  have h1 := haff v hv_mem
  have h2 := haff (-v) hnv_mem
  simp only [rotatedGrimReaperFun_apply, PiLp.zero_apply, Real.cos_zero, Real.log_one, neg_zero,
    zero_div, zero_mul, sub_zero, inner_zero_right, add_zero] at h0
  subst a
  have hv0 : Real.cos (v 0) = 1 / 2 := by simp [v, Real.cos_pi_div_three]
  have hv1 : v 1 = 0 := by simp [v, h01.symm]
  have hnv0 : Real.cos ((-v) 0) = 1 / 2 := by simp [v, Real.cos_pi_div_three]
  have hnv1 : (-v) 1 = 0 := by simp [hv1]
  rw [rotatedGrimReaperFun_apply, hv0, hv1, zero_mul, sub_zero, zero_add] at h1
  rw [rotatedGrimReaperFun_apply, hnv0, hnv1, zero_mul, sub_zero, inner_neg_right, zero_add] at h2
  have hpos : 0 < -Real.log (1 / 2 : ℝ) / Real.cos θ := by
    rw [one_div, Real.log_inv, neg_neg]
    exact div_pos (Real.log_pos (by norm_num)) hc
  linarith

end TiltedAndRotatedGrimReaper

/-! ### Part 3: Cylindrical minimal-graph translators and 9D BDGG horizontal translator -/

section CylindricalMinimalTranslators

/-- Cylindrical extension `cylindricalGraphLift (Nat.le_succ k) u₀` of an entire smooth minimal
graph `u₀ : ℝᵏ → ℝ` (`H_{u₀} ≡ 0`) defines an entire graphical translating soliton on `ℝ^{k+1}`
moving in the horizontal direction `+e_{k+1}`. -/
theorem isEntireGraphicalTranslator_cylindricalGraphLift {k : ℕ}
    {u₀ : EuclideanSpace ℝ (Fin k) → ℝ} (hu₀ : ContDiff ℝ (∞ : ℕ∞ω) u₀)
    (hmin : ∀ x : EuclideanSpace ℝ (Fin k), graphMeanCurvature u₀ x = 0) :
    IsEntireGraphicalTranslator (EuclideanSpace.single (Fin.last k).castSucc (1 : ℝ))
      (cylindricalGraphLift (Nat.le_succ k) u₀) := by
  have hu₀_c2 : ContDiff ℝ 2 u₀ := hu₀.of_le (by simp)
  have hu₀_diff : Differentiable ℝ u₀ := hu₀.differentiable (by simp)
  rw [isEntireGraphicalTranslator_iff]
  refine ⟨by simp, contDiff_cylindricalGraphLift (Nat.le_succ k) hu₀, fun x ↦ ?_⟩
  rw [graphMeanCurvature_cylindricalGraphLift (Nat.le_succ k) hu₀_c2.contDiffAt, hmin,
    EuclideanSpace.inner_single_right, graphUpwardNormal_castSucc,
    gradient_cylindricalGraphLift (Nat.le_succ k) (hu₀_diff _) (Fin.last k)]
  simp

/-- Cylindrical extension `cylindricalGraphLift (Nat.le_succ k) u₀` of an entire smooth minimal
graph `u₀ : ℝᵏ → ℝ` (`H_{u₀} ≡ 0`) defines an entire graphical translating soliton on `ℝ^{k+1}`
moving in the horizontal direction `-e_{k+1}`. -/
theorem isEntireGraphicalTranslator_neg_cylindricalGraphLift {k : ℕ}
    {u₀ : EuclideanSpace ℝ (Fin k) → ℝ} (hu₀ : ContDiff ℝ (∞ : ℕ∞ω) u₀)
    (hmin : ∀ x : EuclideanSpace ℝ (Fin k), graphMeanCurvature u₀ x = 0) :
    IsEntireGraphicalTranslator (-EuclideanSpace.single (Fin.last k).castSucc (1 : ℝ))
      (cylindricalGraphLift (Nat.le_succ k) u₀) := by
  have hpos := isEntireGraphicalTranslator_iff.mp
    (isEntireGraphicalTranslator_cylindricalGraphLift hu₀ hmin)
  rw [isEntireGraphicalTranslator_iff]
  refine ⟨by simp, hpos.2.1, fun x ↦ ?_⟩
  have h0 := hpos.2.2 x
  have hmc : graphMeanCurvature (cylindricalGraphLift (Nat.le_succ k) u₀) x = 0 := by
    rw [graphMeanCurvature_cylindricalGraphLift (Nat.le_succ k)
      ((hu₀.of_le (by simp) : ContDiff ℝ 2 u₀).contDiffAt), hmin]
  rw [hmc] at h0 ⊢
  rw [inner_neg_right, ← h0, neg_zero]

/-- **Bombieri–De Giorgi–Giusti Non-Affine Entire Horizontal Translator (`n = 9`)**: there exists
a smooth non-affine entire graphical translating soliton `u : ℝ⁹ → ℝ` in `ℝ¹⁰` moving in the
horizontal direction `-e₉` (and simultaneously `+e₉`) with identically vanishing mean curvature. -/
theorem exists_nonAffine_entire_horizontal_translator_fin_nine :
    ∃ u : EuclideanSpace ℝ (Fin 9) → ℝ,
      IsEntireGraphicalTranslator (-EuclideanSpace.single (8 : Fin 10) (1 : ℝ)) u ∧
      IsEntireGraphicalTranslator (EuclideanSpace.single (8 : Fin 10) (1 : ℝ)) u ∧
      (∀ x : EuclideanSpace ℝ (Fin 9), graphMeanCurvature u x = 0) ∧
      ¬ IsAffineGraphFun u := by
  obtain ⟨u₀, hu₀, hmin, hnotAff⟩ := exists_nonAffine_entire_minimal_graph_fin_eight
  have hlast : (Fin.last 8).castSucc = (8 : Fin 10) := rfl
  refine ⟨cylindricalGraphLift (Nat.le_succ 8) u₀,
    hlast ▸ isEntireGraphicalTranslator_neg_cylindricalGraphLift hu₀ hmin,
    hlast ▸ isEntireGraphicalTranslator_cylindricalGraphLift hu₀ hmin,
    fun x ↦ ?_, ?_⟩
  · rw [graphMeanCurvature_cylindricalGraphLift (Nat.le_succ 8)
      ((hu₀.of_le (by simp) : ContDiff ℝ 2 u₀).contDiffAt), hmin]
  · rwa [isAffineGraphFun_cylindricalGraphLift_iff]

end CylindricalMinimalTranslators

/-! ### Part 4: One-dimensional horizontal translator rigidity -/

section HorizontalRigidityDimOne

/-- **One-Dimensional Horizontal Translator Rigidity (`n = 1`)**: every entire graphical
translating soliton `u : ℝ¹ → ℝ` in `ℝ²` moving in a unit horizontal direction (`T₁ = 0`) is
constant. -/
theorem isConst_of_isEntireGraphicalTranslator_horizontal_fin_one
    {T : EuclideanSpace ℝ (Fin 2)} {u : EuclideanSpace ℝ (Fin 1) → ℝ}
    (hTh : T (Fin.last 1) = 0) (hu : IsEntireGraphicalTranslator T u) :
    ∃ c : ℝ, ∀ x : EuclideanSpace ℝ (Fin 1), u x = c := by
  have hu_univ : IsGraphicalTranslatorOn Set.univ T u :=
    isEntireGraphicalTranslator_iff_on_univ.mp hu
  obtain ⟨_, _, hTnorm, hcd_on, hpde⟩ := isGraphicalTranslatorOn_iff_divergencePDE.mp hu_univ
  have hcd : ContDiff ℝ (∞ : ℕ∞ω) u := contDiffOn_univ.mp hcd_on
  let σ : ℝ := T 0
  have hσ_sq : σ ^ 2 = 1 := by
    have hsq := norm_sq_eq_norm_sq_horizontalProj_add_sq_last T
    rw [hTnorm, one_pow, hTh, zero_pow two_ne_zero, add_zero,
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one, horizontalProj_apply_coord] at hsq
    simpa [σ] using hsq.symm
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
  let ι : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) := (ContinuousLinearMap.id ℝ ℝ).smulRight e₀
  let ψ : ℝ → ℝ := fun t ↦ fderiv ℝ u (ι t) e₀ / graphAreaElement u (ι t)
  have hψ_bound (t : ℝ) : |ψ t| < 1 := by
    dsimp only [ψ]
    rw [abs_div, abs_of_pos (graphAreaElement_pos u (ι t)),
      div_lt_one (graphAreaElement_pos u (ι t))]
    have hsq : |fderiv ℝ u (ι t) e₀| ^ 2 < graphAreaElement u (ι t) ^ 2 := by
      rw [sq_abs, sq_graphAreaElement, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one,
        gradient_euclidean_apply]
      dsimp only [e₀]
      linarith
    nlinarith [abs_nonneg (fderiv ℝ u (ι t) e₀), graphAreaElement_pos u (ι t)]
  have hF_cd : ContDiff ℝ 1 (fun y : EuclideanSpace ℝ (Fin 1) ↦
      fderiv ℝ u y e₀ / graphAreaElement u y) := by
    have hdu : ContDiff ℝ 1 (fun y : EuclideanSpace ℝ (Fin 1) ↦ fderiv ℝ u y e₀) :=
      ((hcd.of_le (by simp) : ContDiff ℝ 2 u).fderiv_right (m := 1) (by norm_num)).clm_apply
        contDiff_const
    have hv : ContDiff ℝ 1 (graphAreaElement u) := by
      have hsq : ContDiff ℝ 1 (fun y : EuclideanSpace ℝ (Fin 1) ↦
          1 + (fderiv ℝ u y e₀) ^ 2) := contDiff_const.add (hdu.pow 2)
      have heq : graphAreaElement u = fun y ↦ √(1 + (fderiv ℝ u y e₀) ^ 2) := by
        ext y
        rw [graphAreaElement_apply, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one,
          gradient_euclidean_apply]
      rw [heq]
      refine contDiff_iff_contDiffAt.mpr fun y ↦ ?_
      exact (Real.contDiffAt_sqrt (by positivity)).comp y hsq.contDiffAt
    exact hdu.div hv fun y ↦ graphAreaElement_ne_zero u y
  have hψ_hasDeriv (t : ℝ) : HasDerivAt ψ (-σ * ψ t) t := by
    have hι : HasFDerivAt ι ι t := ι.hasFDerivAt
    have hcomp : HasDerivAt ψ
        (fderiv ℝ (fun y ↦ fderiv ℝ u y e₀ / graphAreaElement u y) (ι t) e₀) t := by
      have h1 := ((hF_cd.differentiable one_ne_zero (ι t)).hasFDerivAt.comp t hι).hasDerivAt
      have hι1 : ι 1 = e₀ := by simp [ι]
      simpa [ψ, Function.comp_def, ContinuousLinearMap.comp_apply, hι1] using h1
    have heq := hpde (ι t) (Set.mem_univ _)
    rw [Fin.sum_univ_one] at heq
    have hinner : ⟪∇ u (ι t), horizontalProj T⟫_ℝ = fderiv ℝ u (ι t) e₀ * σ := by
      rw [PiLp.inner_apply, Fin.sum_univ_one, horizontalProj_apply_coord,
        gradient_euclidean_apply]
      simp [e₀, σ, mul_comm]
    rw [hinner, hTh, add_zero] at heq
    have hrhs : -(fderiv ℝ u (ι t) e₀ * σ) / graphAreaElement u (ι t) = -σ * ψ t := by
      dsimp only [ψ]; ring
    rw [hrhs] at heq
    rwa [heq] at hcomp
  let Φ : ℝ → ℝ := fun t ↦ Real.exp (σ * t) * ψ t
  have hΦ_hasDeriv (t : ℝ) : HasDerivAt Φ 0 t := by
    have hexp : HasDerivAt (fun s ↦ Real.exp (σ * s)) (Real.exp (σ * t) * σ) t := by
      simpa [mul_comm] using ((hasDerivAt_id t).const_mul σ).exp
    convert hexp.mul (hψ_hasDeriv t) using 1
    ring
  have hΦ_const (t : ℝ) : Φ t = ψ 0 := by
    have hd : Differentiable ℝ Φ := fun s ↦ (hΦ_hasDeriv s).differentiableAt
    have h0 : ∀ s, deriv Φ s = 0 := fun s ↦ (hΦ_hasDeriv s).deriv
    have hc := is_const_of_deriv_eq_zero hd h0 t 0
    simpa [Φ] using hc
  have hψ_formula (t : ℝ) : ψ t = ψ 0 * Real.exp (-σ * t) := by
    have h := congrArg (fun z ↦ Real.exp (-σ * t) * z) (hΦ_const t)
    dsimp only [Φ] at h
    rw [← mul_assoc, ← Real.exp_add] at h
    have h0 : -σ * t + σ * t = 0 := by ring
    rw [h0, Real.exp_zero, one_mul, mul_comm] at h
    exact h
  have hψ0 : ψ 0 = 0 := by
    by_contra hne
    have habs_pos : 0 < |ψ 0| := abs_pos.mpr hne
    let L : ℝ := |Real.log (|ψ 0|)| + 1
    let t₀ : ℝ := -σ * L
    have hlt := hψ_bound t₀
    rw [hψ_formula t₀, abs_mul, abs_of_pos (Real.exp_pos _)] at hlt
    have hexp_arg : -σ * t₀ = L := by
      dsimp only [t₀]
      calc -σ * (-σ * L) = σ ^ 2 * L := by ring
        _ = L := by rw [hσ_sq, one_mul]
    rw [hexp_arg] at hlt
    have hge_log : -Real.log (|ψ 0|) ≤ |Real.log (|ψ 0|)| := neg_le_abs _
    have hexp_ge : Real.exp (-Real.log (|ψ 0|) + 1) ≤ Real.exp L := by
      dsimp only [L]
      exact Real.exp_le_exp.mpr (by linarith)
    have hexp_val : |ψ 0| * Real.exp (-Real.log (|ψ 0|) + 1) = Real.exp 1 := by
      rw [Real.exp_add, Real.exp_neg, Real.exp_log habs_pos, ← mul_assoc,
        mul_inv_cancel₀ habs_pos.ne', one_mul]
    have hprod_ge : Real.exp 1 ≤ |ψ 0| * Real.exp L := by
      rw [← hexp_val]
      exact mul_le_mul_of_nonneg_left hexp_ge habs_pos.le
    have hexp1_gt : (1 : ℝ) < Real.exp 1 := by
      linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
    linarith
  have hdu_zero (t : ℝ) : fderiv ℝ u (ι t) e₀ = 0 := by
    have hψt : ψ t = 0 := by rw [hψ_formula t, hψ0, zero_mul]
    dsimp only [ψ] at hψt
    exact (div_eq_zero_iff.mp hψt).resolve_right (graphAreaElement_ne_zero u (ι t))
  let u₁ : ℝ → ℝ := fun t ↦ u (ι t)
  have hu₁_deriv (t : ℝ) : HasDerivAt u₁ 0 t := by
    have h1 := ((hcd.differentiable (by simp) (ι t)).hasFDerivAt.comp t ι.hasFDerivAt).hasDerivAt
    have hι1 : ι 1 = e₀ := by simp [ι]
    simpa [u₁, Function.comp_def, ContinuousLinearMap.comp_apply, hι1, hdu_zero t] using h1
  refine ⟨u₁ 0, fun x ↦ ?_⟩
  have hx : x = ι (x 0) := by
    ext i; fin_cases i; simp [ι, e₀]
  rw [hx]
  exact is_const_of_deriv_eq_zero (fun s ↦ (hu₁_deriv s).differentiableAt)
    (fun s ↦ (hu₁_deriv s).deriv) (x 0) 0

/-- Every entire graphical translating soliton `u : ℝ¹ → ℝ` in `ℝ²` moving in a unit horizontal
direction (`T₁ = 0`) is affine. -/
theorem isAffineGraphFun_of_isEntireGraphicalTranslator_horizontal_fin_one
    {T : EuclideanSpace ℝ (Fin 2)} {u : EuclideanSpace ℝ (Fin 1) → ℝ}
    (hTh : T (Fin.last 1) = 0) (hu : IsEntireGraphicalTranslator T u) :
    IsAffineGraphFun u := by
  obtain ⟨c, hc⟩ := isConst_of_isEntireGraphicalTranslator_horizontal_fin_one hTh hu
  have heq : u = fun _ ↦ c := funext hc
  rw [heq]
  exact isAffineGraphFun_const c

end HorizontalRigidityDimOne

end TranslatingSoliton
