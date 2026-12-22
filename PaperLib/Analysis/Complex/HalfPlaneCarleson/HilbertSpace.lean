module

public import PaperLib.Analysis.Complex.HardySpace.HalfPlaneHilbert
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

/-!
# Compatibility Shims for `Complex.HalfPlaneH2Space` onto `Complex.HalfPlaneHardySpace`

Backward-compatible aliases and theorem delegations onto the canonical half-plane Hardy Hilbert
space carrier `Complex.HalfPlaneHardySpace` (defined in
`PaperLib.Analysis.Complex.HardySpace.HalfPlaneHilbert`).

**Deprecation notice:** `Complex.HalfPlaneH2Space` and `Complex.laplaceToHardyEquiv` are deprecated
compatibility aliases for `Complex.halfPlaneHardySubmodule` and `Complex.paleyWienerEquiv`. New
developments should use `Complex.HalfPlaneHardySpace` directly.

## Main declarations

- Bundled Hilbert space & constructors (aliases/shims onto `Complex.HalfPlaneHardySpace`):
  `Complex.HalfPlaneH2Space`, `Complex.halfPlaneH2Space_def`,
  `Complex.mem_halfPlaneH2Space_iff`, `Complex.laplaceToHardyEquiv`,
  `Complex.laplaceToHardyEquiv_def`, `Complex.isClosed_halfPlaneH2Space`,
  `Complex.HalfPlaneH2Space.eval`, `Complex.HalfPlaneH2Space.mkOfIsInHalfPlaneHardy`,
  `Complex.HalfPlaneH2Space.mkOfIsInHalfPlaneHardy_def`,
  `Complex.HalfPlaneH2Space.mkOfVerticalBound`, `Complex.HalfPlaneH2Space.mkOfVerticalBound_def`.
- Bounded holomorphic multipliers:
  `Complex.HalfPlaneH2Space.mulBoundedHolomorphic`,
  `Complex.HalfPlaneH2Space.mulBoundedHolomorphic_def`,
  `Complex.HalfPlaneH2Space.norm_mulBoundedHolomorphic_le`,
  `Complex.HalfPlaneH2Space.norm_mulBoundedHolomorphic_apply_le`.
- Canonical measurable extension & integral formulas:
  `Complex.HalfPlaneH2Space.canonicalExt`, `Complex.HalfPlaneH2Space.measurable_canonicalExt`,
  `Complex.HalfPlaneH2Space.canonicalExt_ae_eq_coeLp`,
  `Complex.HalfPlaneH2Space.norm_sq_eq_integral_canonicalExt`,
  `Complex.HalfPlaneH2Space.inner_eq_integral_canonicalExt`,
  `Complex.HalfPlaneH2Space.eval_eq_integral_inv_sub_canonicalExt`,
  `Complex.HalfPlaneH2Space.eval_eq_poisson_integral_canonicalExt`,
  `Complex.HalfPlaneH2Space.canonicalExt_eq_of_continuousOn`.

## References

* I. Chalendar, J.R. Partington, *Boundedness and compactness of weighted composition operators
  and monomial operators*, arXiv:2212.02172 (2022) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal InnerProductSpace

namespace Complex

/-! ### Compatibility Aliases onto `Complex.HalfPlaneHardySpace` -/

section BundledHardy

/-- Deprecated compatibility alias for `Complex.halfPlaneHardySubmodule`
(`Complex.HalfPlaneHardySpace` as a submodule of `Lp ℂ 2 imagAxisMeasure`). New code should use
`Complex.halfPlaneHardySubmodule` / `Complex.HalfPlaneHardySpace`. -/
abbrev HalfPlaneH2Space : Submodule ℂ (Lp ℂ 2 imagAxisMeasure) :=
  halfPlaneHardySubmodule

/-- Definitional carrier expansion of `Complex.HalfPlaneH2Space`. -/
theorem halfPlaneH2Space_def :
    (HalfPlaneH2Space : Set (Lp ℂ 2 imagAxisMeasure)) =
      {f : Lp ℂ 2 imagAxisMeasure |
        ∃ F : ℂ → ℂ, IsInHalfPlaneHardy F ∧ (f : ℂ → ℂ) =ᵐ[imagAxisMeasure] F} :=
  Set.ext fun _ ↦ mem_halfPlaneHardySubmodule_iff

theorem mem_halfPlaneH2Space_iff {f : Lp ℂ 2 imagAxisMeasure} :
    f ∈ HalfPlaneH2Space ↔
      ∃ F : ℂ → ℂ, IsInHalfPlaneHardy F ∧ (f : ℂ → ℂ) =ᵐ[imagAxisMeasure] F :=
  mem_halfPlaneHardySubmodule_iff

/-- Deprecated compatibility alias for `Complex.paleyWienerEquiv`. New code should use
`Complex.paleyWienerEquiv`. -/
abbrev laplaceToHardyEquiv : Lp ℂ 2 (volume.restrict (Ioi (0 : ℝ))) ≃ₗᵢ[ℂ] HalfPlaneH2Space :=
  paleyWienerEquiv

/-- Definitional coercion formula for `Complex.laplaceToHardyEquiv`. -/
theorem laplaceToHardyEquiv_def :
    (laplaceToHardyEquiv : Lp ℂ 2 (volume.restrict (Ioi (0 : ℝ))) → HalfPlaneH2Space) =
      fun σ ↦
        ⟨(memLp_of_isInHalfPlaneHardy
            (isInHalfPlaneHardy_halfPlaneLaplaceExt (Lp.memLp σ))).toLp
            (halfPlaneLaplaceExt (σ : ℝ → ℂ)),
          mem_halfPlaneH2Space_iff.mpr ⟨halfPlaneLaplaceExt (σ : ℝ → ℂ),
            isInHalfPlaneHardy_halfPlaneLaplaceExt (Lp.memLp σ),
            (memLp_of_isInHalfPlaneHardy
              (isInHalfPlaneHardy_halfPlaneLaplaceExt (Lp.memLp σ))).coeFn_toLp⟩⟩ := by
  ext σ : 1
  exact Subtype.ext (Lp.ext ((coe_paleyWienerEquiv_ae σ).trans
    (memLp_of_isInHalfPlaneHardy
      (isInHalfPlaneHardy_halfPlaneLaplaceExt (Lp.memLp σ))).coeFn_toLp.symm))

/-- `Complex.HalfPlaneH2Space` is a closed subspace of `Lp ℂ 2 imagAxisMeasure`. -/
theorem isClosed_halfPlaneH2Space :
    IsClosed (HalfPlaneH2Space : Set (Lp ℂ 2 imagAxisMeasure)) :=
  isClosed_halfPlaneHardySubmodule

theorem coe_laplaceToHardyEquiv_ae (σ : Lp ℂ 2 (volume.restrict (Ioi (0 : ℝ)))) :
    ((laplaceToHardyEquiv σ : Lp ℂ 2 imagAxisMeasure) : ℂ → ℂ) =ᵐ[imagAxisMeasure]
      halfPlaneLaplaceExt (σ : ℝ → ℂ) :=
  coe_paleyWienerEquiv_ae σ

namespace HalfPlaneH2Space

/-- Interior holomorphic evaluation of `F : HalfPlaneH2Space` on `ℂ` (defined via the
Laplace transform of `laplaceToHardyEquiv.symm F`). -/
def eval (F : HalfPlaneH2Space) (s : ℂ) : ℂ :=
  halfPlaneLaplace (laplaceToHardyEquiv.symm F : ℝ → ℂ) s

/-- Definitional expansion of `Complex.HalfPlaneH2Space.eval`. -/
theorem eval_def (F : HalfPlaneH2Space) (s : ℂ) :
    eval F s = halfPlaneLaplace (laplaceToHardyEquiv.symm F : ℝ → ℂ) s := by rw [eval]

private lemma eval_eq_halfPlaneFunction (F : HalfPlaneH2Space) {s : ℂ}
    (hs : s ∈ openRightHalfPlane) : eval F s = HalfPlaneHardySpace.halfPlaneFunction F s :=
  (HalfPlaneHardySpace.halfPlaneFunction_of_mem F hs).symm

@[simp]
theorem eval_laplaceToHardyEquiv (σ : Lp ℂ 2 (volume.restrict (Ioi (0 : ℝ)))) (s : ℂ) :
    eval (laplaceToHardyEquiv σ) s = halfPlaneLaplace (σ : ℝ → ℂ) s := by
  rw [eval_def, laplaceToHardyEquiv.symm_apply_apply]

@[simp]
theorem eval_zero (s : ℂ) : eval (0 : HalfPlaneH2Space) s = 0 := by
  rw [eval_def, map_zero]
  exact (congrFun (halfPlaneLaplace_congr_ae (Lp.coeFn_zero ℂ 2 _)) s).trans
    (halfPlaneLaplace_zero s)

@[simp]
theorem eval_neg (F : HalfPlaneH2Space) (s : ℂ) : eval (-F) s = -eval F s := by
  rw [eval_def, map_neg, congrFun (halfPlaneLaplace_congr_ae (Lp.coeFn_neg _)) s,
    halfPlaneLaplace_neg, eval_def]

@[simp]
theorem eval_smul (c : ℂ) (F : HalfPlaneH2Space) (s : ℂ) : eval (c • F) s = c * eval F s := by
  rw [eval_def, map_smul, congrFun (halfPlaneLaplace_congr_ae (Lp.coeFn_smul c _)) s,
    halfPlaneLaplace_smul, eval_def]

@[simp]
theorem eval_add (F G : HalfPlaneH2Space) {s : ℂ} (hs : s ∈ openRightHalfPlane) :
    eval (F + G) s = eval F s + eval G s := by
  simp only [eval_eq_halfPlaneFunction _ hs, HalfPlaneHardySpace.halfPlaneFunction_add]

@[simp]
theorem eval_sub (F G : HalfPlaneH2Space) {s : ℂ} (hs : s ∈ openRightHalfPlane) :
    eval (F - G) s = eval F s - eval G s := by
  simp only [eval_eq_halfPlaneFunction _ hs, HalfPlaneHardySpace.halfPlaneFunction_sub]

/-- `eval F` is complex differentiable on `openRightHalfPlane`. -/
theorem differentiableOn_eval (F : HalfPlaneH2Space) :
    DifferentiableOn ℂ (eval F) openRightHalfPlane :=
  (HalfPlaneHardySpace.differentiableOn_halfPlaneFunction F).congr
    fun _ hs ↦ eval_eq_halfPlaneFunction F hs

/-- Every `F : HalfPlaneH2Space` satisfies the uniform vertical-`L²` condition on
`openRightHalfPlane`. -/
theorem hasHalfPlaneVerticalL2Bound_eval (F : HalfPlaneH2Space) :
    HasHalfPlaneVerticalL2Bound (eval F) :=
  (HalfPlaneHardySpace.hasHalfPlaneVerticalL2Bound_halfPlaneFunction F).congr
    fun _ hs ↦ (eval_eq_halfPlaneFunction F hs).symm

/-- **Sharp pointwise evaluation bound** on `HalfPlaneH2Space`:
`‖eval F s‖ ≤ (√(2 * s.re))⁻¹ * ‖F‖` for all `s ∈ openRightHalfPlane`. -/
theorem norm_eval_le (F : HalfPlaneH2Space) {s : ℂ} (hs : s ∈ openRightHalfPlane) :
    ‖eval F s‖ ≤ (Real.sqrt (2 * s.re))⁻¹ * ‖F‖ := by
  rw [eval_eq_halfPlaneFunction F hs, inv_mul_eq_div]
  exact HalfPlaneHardySpace.norm_halfPlaneFunction_le F hs

/-- Two elements of `HalfPlaneH2Space` agree iff their interior evaluations agree on
`openRightHalfPlane`. -/
theorem ext_eval {F G : HalfPlaneH2Space}
    (h : ∀ s ∈ openRightHalfPlane, eval F s = eval G s) : F = G :=
  HalfPlaneHardySpace.ext_halfPlaneFunction fun s hs ↦ by
    simpa [eval_eq_halfPlaneFunction _ hs] using h s hs

/-- An element of `HalfPlaneH2Space` is zero iff its interior evaluation vanishes on
`openRightHalfPlane`. -/
theorem eq_zero_iff_forall_eval_eq_zero (F : HalfPlaneH2Space) :
    F = 0 ↔ ∀ s ∈ openRightHalfPlane, eval F s = 0 :=
  ⟨fun h s _ ↦ by rw [h, eval_zero], fun h ↦ ext_eval fun s hs ↦ by rw [h s hs, eval_zero]⟩

/-- Deprecated compatibility alias for `Complex.HalfPlaneHardySpace.ofIsInHalfPlaneHardy`. -/
abbrev mkOfIsInHalfPlaneHardy {F : ℂ → ℂ} (hF : IsInHalfPlaneHardy F) : HalfPlaneH2Space :=
  HalfPlaneHardySpace.ofIsInHalfPlaneHardy hF

/-- Definitional expansion of `Complex.HalfPlaneH2Space.mkOfIsInHalfPlaneHardy`. -/
theorem mkOfIsInHalfPlaneHardy_def {F : ℂ → ℂ} (hF : IsInHalfPlaneHardy F) :
    mkOfIsInHalfPlaneHardy hF =
      ⟨(memLp_of_isInHalfPlaneHardy hF).toLp F,
        mem_halfPlaneH2Space_iff.mpr ⟨F, hF, (memLp_of_isInHalfPlaneHardy hF).coeFn_toLp⟩⟩ :=
  Subtype.ext (Lp.ext ((HalfPlaneHardySpace.coe_ofIsInHalfPlaneHardy_ae hF).trans
    (memLp_of_isInHalfPlaneHardy hF).coeFn_toLp.symm))

/-- Boundary `imagAxisMeasure`-a.e. equality between `mkOfIsInHalfPlaneHardy hF` and `F`. -/
theorem mkOfIsInHalfPlaneHardy_coeLp {F : ℂ → ℂ} (hF : IsInHalfPlaneHardy F) :
    ((mkOfIsInHalfPlaneHardy hF : Lp ℂ 2 imagAxisMeasure) : ℂ → ℂ) =ᵐ[imagAxisMeasure] F :=
  HalfPlaneHardySpace.coe_ofIsInHalfPlaneHardy_ae hF

@[simp]
theorem mkOfIsInHalfPlaneHardy_eval {F : ℂ → ℂ} (hF : IsInHalfPlaneHardy F) {s : ℂ}
    (hs : s ∈ openRightHalfPlane) : eval (mkOfIsInHalfPlaneHardy hF) s = F s := by
  rw [eval_eq_halfPlaneFunction _ hs]
  exact HalfPlaneHardySpace.halfPlaneFunction_ofIsInHalfPlaneHardy hF hs

/-- Squared norm identity `‖mkOfIsInHalfPlaneHardy hF‖ ^ 2 = halfPlaneHardyNormSq F`. -/
theorem norm_mkOfIsInHalfPlaneHardy_sq {F : ℂ → ℂ} (hF : IsInHalfPlaneHardy F) :
    ‖mkOfIsInHalfPlaneHardy hF‖ ^ 2 = halfPlaneHardyNormSq F :=
  HalfPlaneHardySpace.norm_sq_ofIsInHalfPlaneHardy hF

/-- Deprecated compatibility alias for `Complex.HalfPlaneHardySpace.mkOfVerticalBound`. -/
abbrev mkOfVerticalBound {F₀ : ℂ → ℂ} (hF₀ : HasHalfPlaneVerticalL2Bound F₀) :
    HalfPlaneH2Space :=
  HalfPlaneHardySpace.mkOfVerticalBound hF₀

/-- Definitional expansion of `Complex.HalfPlaneH2Space.mkOfVerticalBound`. -/
theorem mkOfVerticalBound_def {F₀ : ℂ → ℂ} (hF₀ : HasHalfPlaneVerticalL2Bound F₀) :
    mkOfVerticalBound hF₀ =
      let h := exists_memLp_halfPlaneLaplace_of_vertical_bound
        (hasHalfPlaneVerticalL2Bound_iff.mp hF₀).1
        (hasHalfPlaneVerticalL2Bound_iff.mp hF₀).2.choose_spec.1
        (hasHalfPlaneVerticalL2Bound_iff.mp hF₀).2.choose_spec.2
      laplaceToHardyEquiv (h.choose_spec.1.toLp h.choose) :=
  HalfPlaneHardySpace.mkOfVerticalBound_def hF₀

@[simp]
theorem mkOfVerticalBound_eval {F₀ : ℂ → ℂ} (hF₀ : HasHalfPlaneVerticalL2Bound F₀) {s : ℂ}
    (hs : s ∈ openRightHalfPlane) : eval (mkOfVerticalBound hF₀) s = F₀ s := by
  rw [eval_eq_halfPlaneFunction _ hs]
  exact HalfPlaneHardySpace.halfPlaneFunction_mkOfVerticalBound hF₀ hs

/-- Exact vertical supremum squared-norm identity for `mkOfVerticalBound hF₀`. -/
theorem norm_mkOfVerticalBound_sq {F₀ : ℂ → ℂ} (hF₀ : HasHalfPlaneVerticalL2Bound F₀) :
    ‖mkOfVerticalBound hF₀‖ ^ 2 =
      ⨆ x : Ioi (0 : ℝ), (2 * Real.pi)⁻¹ * ∫ ω : ℝ, ‖F₀ (((x : ℝ) : ℂ) + I * (ω : ℂ))‖ ^ 2 :=
  HalfPlaneHardySpace.norm_mkOfVerticalBound_sq hF₀

/-- Upper bound `‖mkOfVerticalBound hF₀‖ ^ 2 ≤ M / (2π)` from a uniform vertical `L²` bound `M`. -/
theorem norm_mkOfVerticalBound_sq_le {F₀ : ℂ → ℂ} (hF₀ : HasHalfPlaneVerticalL2Bound F₀)
    {M : ℝ} (hM : ∀ x : ℝ, 0 < x → (∫ ω : ℝ, ‖F₀ ((x : ℂ) + I * (ω : ℂ))‖ ^ 2) ≤ M) :
    ‖mkOfVerticalBound hF₀‖ ^ 2 ≤ M / (2 * Real.pi) :=
  HalfPlaneHardySpace.norm_mkOfVerticalBound_sq_le hF₀ hM

/-- Deprecated compatibility alias for `Complex.HalfPlaneHardySpace.mulBoundedHolomorphic`. -/
abbrev mulBoundedHolomorphic {m : ℂ → ℂ} {B : ℝ}
    (hm_diff : DifferentiableOn ℂ m openRightHalfPlane)
    (hm_le : ∀ s ∈ openRightHalfPlane, ‖m s‖ ≤ B) :
    HalfPlaneH2Space →L[ℂ] HalfPlaneH2Space :=
  HalfPlaneHardySpace.mulBoundedHolomorphic hm_diff hm_le

/-- Definitional coercion formula for `Complex.HalfPlaneH2Space.mulBoundedHolomorphic`. -/
theorem mulBoundedHolomorphic_def {m : ℂ → ℂ} {B : ℝ}
    (hm_diff : DifferentiableOn ℂ m openRightHalfPlane)
    (hm_le : ∀ s ∈ openRightHalfPlane, ‖m s‖ ≤ B) :
    (mulBoundedHolomorphic hm_diff hm_le : HalfPlaneH2Space → HalfPlaneH2Space) =
      fun G ↦ mkOfVerticalBound ((hasHalfPlaneVerticalL2Bound_eval G).mul_of_norm_le
        hm_diff hm_le) := by
  ext G : 1
  rw [mulBoundedHolomorphic, HalfPlaneHardySpace.mulBoundedHolomorphic_def]
  exact ext_eval fun s hs ↦ by
    rw [eval_eq_halfPlaneFunction _ hs,
      HalfPlaneHardySpace.halfPlaneFunction_mkOfVerticalBound _ hs,
      mkOfVerticalBound_eval _ hs, eval_eq_halfPlaneFunction _ hs]

@[simp]
theorem mulBoundedHolomorphic_eval {m : ℂ → ℂ} {B : ℝ}
    (hm_diff : DifferentiableOn ℂ m openRightHalfPlane)
    (hm_le : ∀ s ∈ openRightHalfPlane, ‖m s‖ ≤ B)
    (G : HalfPlaneH2Space) {s : ℂ} (hs : s ∈ openRightHalfPlane) :
    eval (mulBoundedHolomorphic hm_diff hm_le G) s = m s * eval G s := by
  rw [eval_eq_halfPlaneFunction _ hs, eval_eq_halfPlaneFunction _ hs]
  exact HalfPlaneHardySpace.halfPlaneFunction_mulBoundedHolomorphic hm_diff hm_le G hs

/-- Operator norm bound `‖mulBoundedHolomorphic hm_diff hm_le‖ ≤ B`. -/
theorem norm_mulBoundedHolomorphic_le {m : ℂ → ℂ} {B : ℝ}
    (hm_diff : DifferentiableOn ℂ m openRightHalfPlane)
    (hm_le : ∀ s ∈ openRightHalfPlane, ‖m s‖ ≤ B) :
    ‖mulBoundedHolomorphic hm_diff hm_le‖ ≤ B :=
  HalfPlaneHardySpace.norm_mulBoundedHolomorphic_le hm_diff hm_le

/-- Pointwise norm bound `‖mulBoundedHolomorphic hm_diff hm_le G‖ ≤ B * ‖G‖`. -/
theorem norm_mulBoundedHolomorphic_apply_le {m : ℂ → ℂ} {B : ℝ}
    (hm_diff : DifferentiableOn ℂ m openRightHalfPlane)
    (hm_le : ∀ s ∈ openRightHalfPlane, ‖m s‖ ≤ B) (G : HalfPlaneH2Space) :
    ‖mulBoundedHolomorphic hm_diff hm_le G‖ ≤ B * ‖G‖ :=
  HalfPlaneHardySpace.norm_mulBoundedHolomorphic_apply_le hm_diff hm_le G

/-- Deprecated compatibility wrapper for `Complex.HalfPlaneHardySpace.canonicalExt`. -/
def canonicalExt (F : HalfPlaneH2Space) (s : ℂ) : ℂ :=
  HalfPlaneHardySpace.canonicalExt F s

/-- Definitional expansion of `Complex.HalfPlaneH2Space.canonicalExt`. -/
theorem canonicalExt_def (F : HalfPlaneH2Space) (s : ℂ) :
    canonicalExt F s =
      let _ := Classical.propDecidable
      if s ∈ openRightHalfPlane then eval F s
      else if s ∈ imagAxisSet then
        if ∃ c : ℂ, Tendsto (fun n : ℕ ↦ eval F (((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) + s))
            atTop (𝓝 c) then
          limUnder atTop (fun n : ℕ ↦ eval F (((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) + s))
        else
          (Lp.aestronglyMeasurable (F : Lp ℂ 2 imagAxisMeasure)).mk
            (F : Lp ℂ 2 imagAxisMeasure) s
      else 0 := by
  classical
  rw [canonicalExt, HalfPlaneHardySpace.canonicalExt_def]
  by_cases hs1 : s ∈ openRightHalfPlane
  · simp only [hs1, ↓reduceIte, eval_eq_halfPlaneFunction F hs1]
  · by_cases hs2 : s ∈ imagAxisSet
    · have hseq : (fun n : ℕ ↦
          HalfPlaneHardySpace.halfPlaneFunction F (((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) + s)) =
          fun n : ℕ ↦ eval F (((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) + s) := funext fun n ↦
        (eval_eq_halfPlaneFunction F (by
          rw [mem_openRightHalfPlane_iff, add_re, Complex.ofReal_re,
            mem_imagAxisSet_iff.mp hs2, add_zero]; positivity)).symm
      simp only [hs1, hs2, ↓reduceIte, hseq]
    · simp only [hs1, hs2, ↓reduceIte]

@[simp]
theorem canonicalExt_of_mem_openRightHalfPlane (F : HalfPlaneH2Space) {s : ℂ}
    (hs : s ∈ openRightHalfPlane) : canonicalExt F s = eval F s := by
  rw [canonicalExt, HalfPlaneHardySpace.canonicalExt_of_mem_openRightHalfPlane F hs,
    eval_eq_halfPlaneFunction F hs]

@[simp]
theorem canonicalExt_of_notMem_closedRightHalfPlane (F : HalfPlaneH2Space) {s : ℂ}
    (hs : s ∉ closedRightHalfPlane) : canonicalExt F s = 0 :=
  HalfPlaneHardySpace.canonicalExt_of_notMem_closedRightHalfPlane F hs

/-- `canonicalExt F` is Borel measurable on `ℂ`. -/
theorem measurable_canonicalExt (F : HalfPlaneH2Space) : Measurable (canonicalExt F) :=
  HalfPlaneHardySpace.measurable_canonicalExt F

/-- `canonicalExt F` agrees almost everywhere on `imagAxisMeasure` with the boundary `L²` element
`(F : Lp ℂ 2 imagAxisMeasure)`. -/
theorem canonicalExt_ae_eq_coeLp (F : HalfPlaneH2Space) :
    canonicalExt F =ᵐ[imagAxisMeasure] (F : Lp ℂ 2 imagAxisMeasure) :=
  HalfPlaneHardySpace.canonicalExt_ae_eq_coeLp F

/-- Boundary agreement of `canonicalExt F` along the imaginary axis `ω ↦ I * ω`. -/
theorem canonicalExt_imagAxisParam_ae (F : HalfPlaneH2Space) :
    ∀ᵐ ω : ℝ, canonicalExt F (I * (ω : ℂ)) = (F : Lp ℂ 2 imagAxisMeasure) (I * (ω : ℂ)) :=
  HalfPlaneHardySpace.canonicalExt_imagAxisParam_ae F

/-- `L²(ℝ)` boundary convergence of vertical slices `eval F (η + iω) → canonicalExt F (iω)` as
`η → 0⁺`. -/
theorem tendsto_integral_norm_eval_sub_canonicalExt_sq (F : HalfPlaneH2Space) :
    Tendsto (fun η : ℝ ↦ ∫ ω : ℝ,
        ‖eval F ((η : ℂ) + I * (ω : ℂ)) - canonicalExt F (I * (ω : ℂ))‖ ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  refine (HalfPlaneHardySpace.tendsto_integral_norm_halfPlaneFunction_sub_canonicalExt_sq F).congr'
    (eventually_nhdsWithin_of_forall fun η (hη : 0 < η) ↦
      integral_congr_ae (ae_of_all _ fun ω ↦ by
        dsimp only
        rw [canonicalExt, eval_eq_halfPlaneFunction F
          (by rw [mem_openRightHalfPlane_iff]; simp [hη])]))

/-- Existence of a positive sequence `u k → 0⁺` along which
`eval F (u k + iω) → canonicalExt F (iω)` almost everywhere on `ℝ`. -/
theorem exists_seq_tendsto_eval_canonicalExt_ae (F : HalfPlaneH2Space) :
    ∃ u : ℕ → ℝ, (∀ k : ℕ, 0 < u k) ∧ Tendsto u atTop (𝓝 0) ∧
      ∀ᵐ ω : ℝ, Tendsto (fun k : ℕ ↦ eval F ((u k : ℂ) + I * (ω : ℂ)))
        atTop (𝓝 (canonicalExt F (I * (ω : ℂ)))) := by
  obtain ⟨u, hu_pos, hu_lim, hu_ae⟩ :=
    HalfPlaneHardySpace.exists_seq_tendsto_halfPlaneFunction_canonicalExt_ae F
  refine ⟨u, hu_pos, hu_lim, hu_ae.mono fun ω hω ↦ hω.congr fun k ↦ ?_⟩
  exact (eval_eq_halfPlaneFunction F
    (by rw [mem_openRightHalfPlane_iff]; simp [hu_pos k])).symm

/-- `ω ↦ ‖canonicalExt F (iω)‖²` is Lebesgue integrable on `ℝ`. -/
theorem integrable_norm_canonicalExt_sq (F : HalfPlaneH2Space) :
    Integrable (fun ω : ℝ ↦ ‖canonicalExt F (I * (ω : ℂ))‖ ^ 2) volume :=
  HalfPlaneHardySpace.integrable_norm_canonicalExt_sq F

/-- Exact boundary `L²` norm identity in terms of `canonicalExt`:
`‖F‖² = (2π)⁻¹ ∫_{-∞}^∞ ‖canonicalExt F (iω)‖² dω`. -/
theorem norm_sq_eq_integral_canonicalExt (F : HalfPlaneH2Space) :
    ‖F‖ ^ 2 = (2 * Real.pi)⁻¹ * ∫ ω : ℝ, ‖canonicalExt F (I * (ω : ℂ))‖ ^ 2 :=
  HalfPlaneHardySpace.norm_sq_eq_integral_canonicalExt F

/-- Exact boundary `L²` inner product identity in terms of `canonicalExt`:
`⟪F, G⟫_ℂ = (2π)⁻¹ ∫_{-∞}^∞ conj(canonicalExt F (iω)) * canonicalExt G (iω) dω`. -/
theorem inner_eq_integral_canonicalExt (F G : HalfPlaneH2Space) :
    ⟪F, G⟫_ℂ = ((2 * Real.pi)⁻¹ : ℝ) *
      ∫ ω : ℝ, star (canonicalExt F (I * (ω : ℂ))) * canonicalExt G (I * (ω : ℂ)) :=
  HalfPlaneHardySpace.inner_eq_integral_canonicalExt F G

/-- **Cauchy reproducing integral** in terms of `canonicalExt`: for `s ∈ openRightHalfPlane`,
`eval F s = (2π)⁻¹ ∫_{-∞}^∞ (s - iω)⁻¹ canonicalExt F (iω) dω`. -/
theorem eval_eq_integral_inv_sub_canonicalExt (F : HalfPlaneH2Space) {s : ℂ}
    (hs : s ∈ openRightHalfPlane) :
    eval F s = ((2 * Real.pi)⁻¹ : ℝ) *
      ∫ ω : ℝ, (s - I * (ω : ℂ))⁻¹ * canonicalExt F (I * (ω : ℂ)) := by
  rw [eval_eq_halfPlaneFunction F hs]
  exact HalfPlaneHardySpace.halfPlaneFunction_eq_integral_inv_sub_canonicalExt F hs

/-- **Poisson integral representation** in terms of `canonicalExt`: for `0 < x` and `y : ℝ`,
`eval F (x + iy) = π⁻¹ ∫_{-∞}^∞ (x / (x² + (y - ω)²)) canonicalExt F (iω) dω`. -/
theorem eval_eq_poisson_integral_canonicalExt (F : HalfPlaneH2Space) {x y : ℝ} (hx : 0 < x) :
    eval F ((x : ℂ) + I * (y : ℂ)) = Real.pi⁻¹ * ∫ ω : ℝ,
      ((x / (x ^ 2 + (y - ω) ^ 2) : ℝ) : ℂ) * canonicalExt F (I * (ω : ℂ)) := by
  rw [eval_eq_halfPlaneFunction F (by rw [mem_openRightHalfPlane_iff]; simp [hx])]
  exact HalfPlaneHardySpace.halfPlaneFunction_eq_poisson_integral_canonicalExt F hx

/-- If `G : ℂ → ℂ` is continuous on `closedRightHalfPlane` and agrees with `eval F` on
`openRightHalfPlane`, then `canonicalExt F = G` everywhere on `closedRightHalfPlane`. -/
theorem canonicalExt_eq_of_continuousOn (F : HalfPlaneH2Space) {G : ℂ → ℂ}
    (hcont : ContinuousOn G closedRightHalfPlane)
    (heval : ∀ s ∈ openRightHalfPlane, eval F s = G s)
    {s : ℂ} (hs : s ∈ closedRightHalfPlane) : canonicalExt F s = G s :=
  HalfPlaneHardySpace.canonicalExt_eq_of_continuousOn F hcont
    (fun z hz ↦ (eval_eq_halfPlaneFunction F hz).symm.trans (heval z hz)) hs

@[simp]
theorem canonicalExt_zero (s : ℂ) : canonicalExt (0 : HalfPlaneH2Space) s = 0 :=
  HalfPlaneHardySpace.canonicalExt_zero s

/-- Almost-everywhere additivity of `canonicalExt` on `imagAxisMeasure`. -/
theorem canonicalExt_add_ae (F G : HalfPlaneH2Space) :
    canonicalExt (F + G) =ᵐ[imagAxisMeasure] fun s ↦ canonicalExt F s + canonicalExt G s :=
  HalfPlaneHardySpace.canonicalExt_add_ae F G

/-- Almost-everywhere subtraction identity for `canonicalExt` on `imagAxisMeasure`. -/
theorem canonicalExt_sub_ae (F G : HalfPlaneH2Space) :
    canonicalExt (F - G) =ᵐ[imagAxisMeasure] fun s ↦ canonicalExt F s - canonicalExt G s :=
  HalfPlaneHardySpace.canonicalExt_sub_ae F G

/-- Almost-everywhere `ℂ`-scalar homogeneity of `canonicalExt` on `imagAxisMeasure`. -/
theorem canonicalExt_smul_ae (c : ℂ) (F : HalfPlaneH2Space) :
    canonicalExt (c • F) =ᵐ[imagAxisMeasure] fun s ↦ c * canonicalExt F s :=
  HalfPlaneHardySpace.canonicalExt_smul_ae c F

end HalfPlaneH2Space

end BundledHardy

end Complex

end
