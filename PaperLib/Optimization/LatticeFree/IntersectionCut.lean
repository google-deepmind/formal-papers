module

public import PaperLib.Optimization.LatticeFree.Basic

/-!
# General Intersection Cuts from $S$-Free Convex Sets

Boundary exit distances, inverse step-length functionals, Balas's general intersection cut theorem
for $S$-free closed convex sets in real topological vector spaces, closed-form half-space
specializations, and nontrivial `Fin 2 → ℝ` witnesses and sharpness counterexamples:

1. **Boundary exit distance (`stepLength` and `invStepLength`)**
: for a subset `B: Set E`, base point `xbar: E`, and
   ray direction `r: E`, `stepLength B xbar r` is the extended nonnegative supremum of step lengths
   `η: ℝ≥0` keeping `xbar + (η: ℝ) • r ∈ B`, and `invStepLength B xbar r` is its real reciprocal
   `(stepLength B xbar r)⁻¹.toReal` (vanishing on infinite recession rays). Includes convexity
   characterization of `stepLength = ⊤`, strict positivity from `xbar ∈ interior B`, boundary
   attainment when `B` is closed and `stepLength ≠ ⊤`, recession-cone membership when `B` is closed
   convex and `stepLength = ⊤`, and closed-form half-space and dot-product formulas
.
2. **Balas's Intersection Cut Theorem**: for any closed
   convex $S$-free set `B` with `xbar ∈ interior B`, any finite conic representation
   `xbar + ∑ j, s j • r j ∈ S` with `s j ≥ 0` satisfies the valid cut
   `1 ≤ ∑ j, invStepLength B xbar (r j) * s j` (`intersectionCut_valid_of_conic`), handling mixed
   finite and infinite (`⊤`) rays cleanly via `Set.recessionCone ℝ B` and
   `Convex.combo_interior_self_mem_interior`. Yields tableau validity and strict violation at `xbar`
   (`intersectionCut_valid_and_violated_of_tableau`) and explicit half-space / dot-product forms
   (`halfspace_intersectionCut_valid_and_violated`,
   `halfspace_dotProduct_intersectionCut_valid_and_violated`).
3. **Nontrivial `Fin 2 → ℝ` witnesses and sharpness counterexamples**
: a concrete mixed half-space intersection cut with
   one finite ray and one infinite ray (`exists_intersectionCut_mixed_fin_two`), together with
   counterexamples showing that neither `IsLatticeFreeOn`
   (`exists_not_intersectionCut_valid_of_not_isLatticeFreeOn`) nor `Convex ℝ B`
   (`exists_not_intersectionCut_valid_of_not_convex`) can be dropped.

## Main declarations

- `Optimization.LatticeFree.stepLength`, `Optimization.LatticeFree.stepLength_def`,
  `Optimization.LatticeFree.stepLength_eq_top_iff`,
  `Optimization.LatticeFree.pos_stepLength_of_mem_interior`,
  `Optimization.LatticeFree.add_toReal_stepLength_smul_mem`,
  `Optimization.LatticeFree.add_smul_mem_recessionCone_of_stepLength_eq_top`
- `Optimization.LatticeFree.invStepLength`, `Optimization.LatticeFree.invStepLength_def`,
  `Optimization.LatticeFree.invStepLength_nonneg`,
  `Optimization.LatticeFree.invStepLength_eq_zero_of_stepLength_eq_top`,
  `Optimization.LatticeFree.invStepLength_pos_of_mem_interior_of_ne_top`
- `Optimization.LatticeFree.stepLength_halfspace_le_of_nonpos`,
  `Optimization.LatticeFree.stepLength_halfspace_le_of_pos`,
  `Optimization.LatticeFree.invStepLength_halfspace_le`,
  `Optimization.LatticeFree.invStepLength_halfspace_dotProduct`
- `Optimization.LatticeFree.intersectionCut_valid_of_conic`,
  `Optimization.LatticeFree.intersectionCut_valid_and_violated_of_tableau`,
  `Optimization.LatticeFree.halfspace_intersectionCut_valid_and_violated`,
  `Optimization.LatticeFree.halfspace_dotProduct_intersectionCut_valid_and_violated`
- `Optimization.LatticeFree.exists_intersectionCut_mixed_fin_two`,
  `Optimization.LatticeFree.exists_not_intersectionCut_valid_of_not_isLatticeFreeOn`,
  `Optimization.LatticeFree.exists_not_intersectionCut_valid_of_not_convex`

## References

* Soumya Ranjan Pathy, Hamed Rahimian, *An Intersection Cutting Plane Algorithm for
  Chance-Constrained Programs with Finite Support*, arXiv:2609.33946 (2026) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

open Set Filter Topology PaperLib.Optimization.CutGenerating
open scoped ENNReal NNReal

namespace Optimization.LatticeFree

/-! ### 1. Boundary exit distance and inverse step length -/

section StepLength

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- **Boundary exit distance** (step length) from `xbar` along ray `r` inside `B`, given by the
extended supremum $\sup\{\eta \ge 0 : \bar{x} + \eta r \in B\} \in [0, \infty]$. -/
noncomputable def stepLength (B : Set E) (xbar r : E) : ℝ≥0∞ :=
  ⨆ (η : ℝ≥0) (_ : xbar + (η : ℝ) • r ∈ B), (η : ℝ≥0∞)

lemma stepLength_def (B : Set E) (xbar r : E) :
    stepLength B xbar r = ⨆ (η : ℝ≥0) (_ : xbar + (η : ℝ) • r ∈ B), (η : ℝ≥0∞) := rfl

/-- Any admissible nonnegative step length `η` bounds `stepLength B xbar r` from below. -/
theorem le_stepLength_of_mem {B : Set E} {xbar r : E} {η : ℝ≥0}
    (hmem : xbar + (η : ℝ) • r ∈ B) :
    (η : ℝ≥0∞) ≤ stepLength B xbar r := by
  rw [stepLength_def]
  exact le_iSup_of_le η (le_iSup (fun _ : xbar + (η : ℝ) • r ∈ B ↦ (η : ℝ≥0∞)) hmem)

/-- An upper bound on all admissible step lengths bounds `stepLength B xbar r` from above. -/
theorem stepLength_le_of_forall_mem {B : Set E} {xbar r : E} {c : ℝ≥0∞}
    (hc : ∀ η : ℝ≥0, xbar + (η : ℝ) • r ∈ B → (η : ℝ≥0∞) ≤ c) :
    stepLength B xbar r ≤ c := by
  rw [stepLength_def]
  exact iSup₂_le hc

/-- `stepLength` is monotone under inclusion of sets `B`. -/
theorem stepLength_mono {B₁ B₂ : Set E} (hB : B₁ ⊆ B₂) (xbar r : E) :
    stepLength B₁ xbar r ≤ stepLength B₂ xbar r :=
  stepLength_le_of_forall_mem fun _ hmem ↦ le_stepLength_of_mem (hB hmem)

/-- For a convex set `B` containing `xbar`, `stepLength B xbar r = ⊤` if and only if the entire
nonnegative ray `{xbar + η • r | η ≥ 0}` remains inside `B`. -/
theorem stepLength_eq_top_iff {B : Set E} (hconv : Convex ℝ B) {xbar : E} (hx : xbar ∈ B)
    {r : E} :
    stepLength B xbar r = ⊤ ↔ ∀ η : ℝ≥0, xbar + (η : ℝ) • r ∈ B := by
  constructor
  · intro htop η
    have hlt : (η : ℝ≥0∞) < stepLength B xbar r := by rw [htop]; exact ENNReal.coe_lt_top
    rw [stepLength_def, lt_iSup_iff] at hlt
    obtain ⟨η', hlt'⟩ := hlt
    rw [lt_iSup_iff] at hlt'
    obtain ⟨hmem', hlt''⟩ := hlt'
    have hη_lt : (η : ℝ) < (η' : ℝ) := by exact_mod_cast ENNReal.coe_lt_coe.mp hlt''
    have hη'_pos : (0 : ℝ) < (η' : ℝ) := (NNReal.coe_nonneg η).trans_lt hη_lt
    let θ : ℝ := (η : ℝ) / (η' : ℝ)
    have hθ_nn : 0 ≤ θ := div_nonneg (NNReal.coe_nonneg η) hη'_pos.le
    have hθ_le : θ ≤ 1 := (div_le_one hη'_pos).mpr hη_lt.le
    have hcomb : (1 - θ) • xbar + θ • (xbar + (η' : ℝ) • r) = xbar + (η : ℝ) • r := by
      dsimp only [θ]
      rw [smul_add, smul_smul, div_mul_cancel₀ _ hη'_pos.ne', sub_smul, one_smul]
      abel
    exact hcomb ▸ hconv hx hmem' (sub_nonneg.mpr hθ_le) hθ_nn (sub_add_cancel 1 θ)
  · intro hall
    by_contra hne
    let m : ℝ≥0 := (stepLength B xbar r).toNNReal + 1
    have hlt : stepLength B xbar r < (m : ℝ≥0∞) := by
      have hm : (stepLength B xbar r).toNNReal < m := lt_add_one _
      calc stepLength B xbar r = ((stepLength B xbar r).toNNReal : ℝ≥0∞) :=
            (ENNReal.coe_toNNReal hne).symm
        _ < (m : ℝ≥0∞) := ENNReal.coe_lt_coe.mpr hm
    exact not_lt_of_ge (le_stepLength_of_mem (hall m)) hlt

/-- If `xbar ∈ interior B` in a topological vector space, then `stepLength B xbar r > 0` for every
ray direction `r`. -/
theorem pos_stepLength_of_mem_interior [TopologicalSpace E] [ContinuousAdd E]
    [ContinuousSMul ℝ E] {B : Set E} {xbar : E} (hx : xbar ∈ interior B) (r : E) :
    0 < stepLength B xbar r := by
  have hcont : Continuous fun t : ℝ ↦ xbar + t • r :=
    continuous_const.add (continuous_id.smul continuous_const)
  have htend : Tendsto (fun t : ℝ ↦ xbar + t • r) (𝓝[>] (0 : ℝ)) (𝓝 xbar) := by
    simpa [zero_smul, add_zero] using
      (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  obtain ⟨t, ht_pos, ht_mem⟩ := (Filter.Eventually.and (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))
    (htend.eventually (mem_interior_iff_mem_nhds.mp hx))).exists
  have ht0 : 0 < t := mem_Ioi.mp ht_pos
  let η : ℝ≥0 := ⟨t, ht0.le⟩
  have hη_pos : (0 : ℝ≥0∞) < (η : ℝ≥0∞) := ENNReal.coe_pos.mpr ht0
  exact hη_pos.trans_le (le_stepLength_of_mem (η := η) ht_mem)

/-- When `B` is closed, `xbar ∈ B`, and `stepLength B xbar r ≠ ⊤`, the boundary point
`xbar + (stepLength B xbar r).toReal • r` belongs to `B`. -/
theorem add_toReal_stepLength_smul_mem [TopologicalSpace E] [ContinuousAdd E]
    [ContinuousSMul ℝ E] {B : Set E} (hclosed : IsClosed B) {xbar : E} (hx : xbar ∈ B)
    {r : E} (htop : stepLength B xbar r ≠ ⊤) :
    xbar + (stepLength B xbar r).toReal • r ∈ B := by
  rcases eq_or_ne (stepLength B xbar r) 0 with h0 | hne0
  · simpa [h0] using hx
  · have hpos_real : 0 < (stepLength B xbar r).toReal :=
      ENNReal.toReal_pos hne0 htop
    let g : ℝ → E := fun t ↦ xbar + t • r
    have hg_cont : Continuous g := continuous_const.add (continuous_id.smul continuous_const)
    have hg_closed : IsClosed (g ⁻¹' B) := hclosed.preimage hg_cont
    change (stepLength B xbar r).toReal ∈ g ⁻¹' B
    rw [← hg_closed.closure_eq]
    refine Metric.mem_closure_iff.mpr fun ε hε ↦ ?_
    let δ : ℝ := min (ε / 2) ((stepLength B xbar r).toReal / 2)
    have hδ_pos : 0 < δ := lt_min (half_pos hε) (half_pos hpos_real)
    have ha_nn : 0 ≤ (stepLength B xbar r).toReal - δ := by
      have : δ ≤ (stepLength B xbar r).toReal / 2 := min_le_right _ _
      linarith
    let a : ℝ≥0 := ⟨(stepLength B xbar r).toReal - δ, ha_nn⟩
    have ha_lt : (a : ℝ≥0∞) < stepLength B xbar r := by
      have ha_lt_nn : a < (stepLength B xbar r).toNNReal := by
        rw [← NNReal.coe_lt_coe]
        change (stepLength B xbar r).toReal - δ < (stepLength B xbar r).toReal
        linarith
      calc (a : ℝ≥0∞) < ((stepLength B xbar r).toNNReal : ℝ≥0∞) := ENNReal.coe_lt_coe.mpr ha_lt_nn
        _ = stepLength B xbar r := ENNReal.coe_toNNReal htop
    rw [stepLength_def, lt_iSup_iff] at ha_lt
    obtain ⟨η, hη_lt⟩ := ha_lt
    rw [lt_iSup_iff] at hη_lt
    obtain ⟨hmem, hlt_coe⟩ := hη_lt
    have hη_gt : (stepLength B xbar r).toReal - δ < (η : ℝ) := by
      exact_mod_cast ENNReal.coe_lt_coe.mp hlt_coe
    have hη_le : (η : ℝ) ≤ (stepLength B xbar r).toReal := by
      have h1 : (η : ℝ≥0∞) ≤ stepLength B xbar r := le_stepLength_of_mem hmem
      have h2 := ENNReal.toReal_mono htop h1
      simpa using h2
    refine ⟨(η : ℝ), hmem, ?_⟩
    rw [Real.dist_eq, abs_lt]
    have hδ_le : δ ≤ ε / 2 := min_le_left _ _
    exact ⟨by linarith, by linarith⟩

/-- Without closedness, `stepLength B xbar r = ⊤` for convex `B` with `xbar ∈ B` still implies
every nonnegative translate `xbar + t • r` belongs to `B`. -/
theorem add_smul_mem_of_stepLength_eq_top {B : Set E} (hconv : Convex ℝ B) {xbar : E}
    (hx : xbar ∈ B) {r : E} (htop : stepLength B xbar r = ⊤) {t : ℝ} (ht : 0 ≤ t) :
    xbar + t • r ∈ B :=
  (stepLength_eq_top_iff hconv hx).mp htop ⟨t, ht⟩

/-- When `B` is closed and convex with `xbar ∈ B`, `stepLength B xbar r = ⊤` implies `r` belongs
to the recession cone `Set.recessionCone ℝ B`. -/
theorem add_smul_mem_recessionCone_of_stepLength_eq_top [TopologicalSpace E] [ContinuousAdd E]
    [ContinuousSMul ℝ E] {B : Set E} (hconv : Convex ℝ B) (hclosed : IsClosed B)
    {xbar : E} (hx : xbar ∈ B) {r : E} (htop : stepLength B xbar r = ⊤) :
    r ∈ Set.recessionCone ℝ B := by
  rw [Set.mem_recessionCone]
  intro x hxB t ht
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simpa using hxB
  · have hray : ∀ s : ℝ, 0 ≤ s → xbar + s • r ∈ B := fun _ hs ↦
      add_smul_mem_of_stepLength_eq_top hconv hx htop hs
    have hcont : Continuous fun s : ℝ ↦ (1 - s) • x + s • xbar + t • r := by fun_prop
    have htend : Tendsto (fun s : ℝ ↦ (1 - s) • x + s • xbar + t • r)
        (𝓝[>] (0 : ℝ)) (𝓝 (x + t • r)) := by
      simpa [sub_zero, one_smul, zero_smul, add_zero] using
        (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left
          (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    refine hclosed.mem_of_tendsto htend ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with s hs
    have hs_pos : 0 < s := hs.1
    have hvec : (1 - s) • x + s • xbar + t • r = (1 - s) • x + s • (xbar + (t / s) • r) := by
      rw [smul_add, smul_smul, mul_div_cancel₀ _ hs_pos.ne', add_assoc]
    rw [hvec]
    exact hconv hxB (hray (t / s) (div_nonneg ht hs_pos.le)) (sub_nonneg.mpr hs.2.le) hs_pos.le
      (sub_add_cancel 1 s)

/-- **Inverse step length** along ray `r` from `xbar` with respect to `B`, defined as
`(stepLength B xbar r)⁻¹.toReal` (equal to `0` on infinite recession rays). -/
noncomputable def invStepLength (B : Set E) (xbar r : E) : ℝ :=
  (stepLength B xbar r)⁻¹.toReal

lemma invStepLength_def (B : Set E) (xbar r : E) :
    invStepLength B xbar r = (stepLength B xbar r)⁻¹.toReal := rfl

/-- `invStepLength` is always nonnegative. -/
theorem invStepLength_nonneg (B : Set E) (xbar r : E) :
    0 ≤ invStepLength B xbar r :=
  ENNReal.toReal_nonneg

/-- On an infinite ray (`stepLength B xbar r = ⊤`), `invStepLength B xbar r = 0`. -/
@[simp]
theorem invStepLength_eq_zero_of_stepLength_eq_top {B : Set E} {xbar r : E}
    (htop : stepLength B xbar r = ⊤) :
    invStepLength B xbar r = 0 := by
  rw [invStepLength_def, htop, ENNReal.inv_top, ENNReal.toReal_zero]

/-- When `xbar ∈ interior B` and `stepLength B xbar r ≠ ⊤`, `invStepLength B xbar r` is strictly
positive. -/
theorem invStepLength_pos_of_mem_interior_of_ne_top [TopologicalSpace E] [ContinuousAdd E]
    [ContinuousSMul ℝ E] {B : Set E} {xbar : E} (hx : xbar ∈ interior B) {r : E}
    (htop : stepLength B xbar r ≠ ⊤) :
    0 < invStepLength B xbar r := by
  have hpos : 0 < stepLength B xbar r := pos_stepLength_of_mem_interior hx r
  rw [invStepLength_def]
  exact ENNReal.toReal_pos (ENNReal.inv_ne_zero.mpr htop) (ENNReal.inv_ne_top.mpr hpos.ne')

/-- For `xbar ∈ interior B` and `stepLength B xbar r ≠ ⊤`, `invStepLength` is the exact real
reciprocal of `(stepLength B xbar r).toReal`. -/
theorem invStepLength_mul_toReal_stepLength [TopologicalSpace E] [ContinuousAdd E]
    [ContinuousSMul ℝ E] {B : Set E} {xbar : E} (hx : xbar ∈ interior B) {r : E}
    (htop : stepLength B xbar r ≠ ⊤) :
    invStepLength B xbar r * (stepLength B xbar r).toReal = 1 := by
  have hpos : 0 < stepLength B xbar r := pos_stepLength_of_mem_interior hx r
  have hpos_real : 0 < (stepLength B xbar r).toReal := ENNReal.toReal_pos hpos.ne' htop
  rw [invStepLength_def, ENNReal.toReal_inv, inv_mul_cancel₀ hpos_real.ne']

/-- Zero ray direction always has zero inverse step length. -/
@[simp]
theorem invStepLength_zero (B : Set E) (xbar : E) :
    invStepLength B xbar 0 = 0 := by
  by_cases hx : xbar ∈ B
  · have htop : stepLength B xbar 0 = ⊤ := by
      by_contra hne
      let m : ℝ≥0 := (stepLength B xbar 0).toNNReal + 1
      have hlt : stepLength B xbar 0 < (m : ℝ≥0∞) := by
        calc stepLength B xbar 0 = ((stepLength B xbar 0).toNNReal : ℝ≥0∞) :=
              (ENNReal.coe_toNNReal hne).symm
          _ < (m : ℝ≥0∞) := ENNReal.coe_lt_coe.mpr (lt_add_one _)
      exact not_lt_of_ge (le_stepLength_of_mem (η := m) (by simpa using hx)) hlt
    exact invStepLength_eq_zero_of_stepLength_eq_top htop
  · have h0 : stepLength B xbar 0 = 0 := le_antisymm
      (stepLength_le_of_forall_mem fun η hmem ↦ by
        rw [smul_zero, add_zero] at hmem; exact absurd hmem hx)
      zero_le
    rw [invStepLength_def, h0, ENNReal.inv_zero, ENNReal.toReal_top]

/-- `invStepLength` is antitone under set inclusion once `stepLength B₁ xbar r > 0`. -/
theorem invStepLength_anti {B₁ B₂ : Set E} (hB : B₁ ⊆ B₂) {xbar r : E}
    (hpos : 0 < stepLength B₁ xbar r) :
    invStepLength B₂ xbar r ≤ invStepLength B₁ xbar r := by
  rw [invStepLength_def, invStepLength_def]
  exact ENNReal.toReal_mono (ENNReal.inv_ne_top.mpr hpos.ne')
    (ENNReal.inv_le_inv' (stepLength_mono hB xbar r))

/-- `invStepLength` is positively homogeneous of degree `1` in the ray direction `r`. -/
theorem invStepLength_smul_of_nonneg (B : Set E) (xbar r : E) {c : ℝ} (hc : 0 ≤ c) :
    invStepLength B xbar (c • r) = c * invStepLength B xbar r := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · simp
  · let c_nn : ℝ≥0 := ⟨c, hc⟩
    have hc_nn_ne : c_nn ≠ 0 := NNReal.coe_ne_zero.mp hc_pos.ne'
    have hc_ne : (c_nn : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr hc_nn_ne
    have hc_top : (c_nn : ℝ≥0∞) ≠ ⊤ := ENNReal.coe_ne_top
    have hstep : stepLength B xbar (c • r) = stepLength B xbar r / (c_nn : ℝ≥0∞) := by
      apply le_antisymm
      · refine stepLength_le_of_forall_mem fun η hmem ↦ ?_
        have hmem' : xbar + ((η * c_nn : ℝ≥0) : ℝ) • r ∈ B := by
          have hsc : ((η * c_nn : ℝ≥0) : ℝ) • r = (η : ℝ) • (c • r) := by
            rw [NNReal.coe_mul, smul_smul]; rfl
          rwa [hsc]
        have hle := le_stepLength_of_mem hmem'
        rw [ENNReal.coe_mul] at hle
        exact (ENNReal.le_div_iff_mul_le (Or.inl hc_ne) (Or.inl hc_top)).mpr hle
      · rw [ENNReal.div_le_iff_le_mul (Or.inl hc_ne) (Or.inl hc_top)]
        refine stepLength_le_of_forall_mem fun η hmem ↦ ?_
        have hmem' : xbar + ((η / c_nn : ℝ≥0) : ℝ) • (c • r) ∈ B := by
          have hsc : ((η / c_nn : ℝ≥0) : ℝ) • (c • r) = (η : ℝ) • r := by
            rw [NNReal.coe_div, smul_smul]
            have hc_val : (c_nn : ℝ) = c := rfl
            rw [hc_val, div_mul_cancel₀ _ hc_pos.ne']
          rwa [hsc]
        have hle := le_stepLength_of_mem hmem'
        rw [ENNReal.coe_div hc_nn_ne] at hle
        exact (ENNReal.div_le_iff_le_mul (Or.inl hc_ne) (Or.inl hc_top)).mp hle
    rw [invStepLength_def, hstep, div_eq_mul_inv,
      ENNReal.mul_inv (Or.inr (ENNReal.inv_ne_top.mpr hc_ne))
        (Or.inr (ENNReal.inv_ne_zero.mpr hc_top)),
      inv_inv, mul_comm, ENNReal.toReal_mul, ENNReal.coe_toReal]
    rfl

end StepLength

section Halfspace

private def dotCLM {n : Type*} [Fintype n] (a : n → ℝ) : (n → ℝ) →L[ℝ] ℝ :=
  ∑ j : n, a j • ContinuousLinearMap.proj j

private lemma dotCLM_apply {n : Type*} [Fintype n] (a x : n → ℝ) : dotCLM a x = a ⬝ᵥ x := by
  simp [dotCLM, dotProduct]

/-- For a closed half-space `{x | f x ≤ b}` containing `xbar`, any ray with `f r ≤ 0` has infinite
step length `⊤`. -/
theorem stepLength_halfspace_le_of_nonpos {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] (f : E →L[ℝ] ℝ) {b : ℝ} {xbar r : E} (hxb : f xbar ≤ b)
    (hr : f r ≤ 0) :
    stepLength {x | f x ≤ b} xbar r = ⊤ := by
  have hconv : Convex ℝ {x : E | f x ≤ b} := (convex_Iic b).linear_preimage f.toLinearMap
  refine (stepLength_eq_top_iff hconv hxb).mpr fun η ↦ ?_
  change f (xbar + (η : ℝ) • r) ≤ b
  rw [map_add, map_smul, smul_eq_mul]
  exact add_le_of_le_of_nonpos hxb (mul_nonpos_of_nonneg_of_nonpos (NNReal.coe_nonneg η) hr)

/-- For a closed half-space `{x | f x ≤ b}` containing `xbar`, any ray with `0 < f r` has finite
step length `ENNReal.ofReal ((b - f xbar) / f r)`. -/
theorem stepLength_halfspace_le_of_pos {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] (f : E →L[ℝ] ℝ) {b : ℝ} {xbar r : E} (hxb : f xbar ≤ b)
    (hr : 0 < f r) :
    stepLength {x | f x ≤ b} xbar r = ENNReal.ofReal ((b - f xbar) / f r) := by
  have hnn : 0 ≤ (b - f xbar) / f r := div_nonneg (sub_nonneg.mpr hxb) hr.le
  let η₀ : ℝ≥0 := ⟨(b - f xbar) / f r, hnn⟩
  have hη₀_coe : (η₀ : ℝ≥0∞) = ENNReal.ofReal ((b - f xbar) / f r) := by
    rw [ENNReal.ofReal_eq_coe_nnreal hnn]; congr 1
  rw [← hη₀_coe]
  apply le_antisymm
  · refine stepLength_le_of_forall_mem fun η hmem ↦ ?_
    change f (xbar + (η : ℝ) • r) ≤ b at hmem
    rw [map_add, map_smul, smul_eq_mul] at hmem
    exact ENNReal.coe_le_coe.mpr (NNReal.coe_le_coe.mp ((le_div_iff₀ hr).mpr (by linarith)))
  · refine le_stepLength_of_mem (η := η₀) ?_
    change f (xbar + (η₀ : ℝ) • r) ≤ b
    rw [map_add, map_smul, smul_eq_mul]
    have hval : (η₀ : ℝ) * f r = b - f xbar := div_mul_cancel₀ _ hr.ne'
    linarith

/-- Closed-form inverse step length for a strict interior point `xbar` of a closed half-space
`{x | f x ≤ b}`: `invStepLength {x | f x ≤ b} xbar r = max 0 (f r / (b - f xbar))`. -/
theorem invStepLength_halfspace_le {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] (f : E →L[ℝ] ℝ) {b : ℝ} {xbar : E} (hxb : f xbar < b) (r : E) :
    invStepLength {x | f x ≤ b} xbar r = max 0 (f r / (b - f xbar)) := by
  have hgap : 0 < b - f xbar := sub_pos.mpr hxb
  rcases le_or_gt (f r) 0 with hr | hr
  · rw [invStepLength_eq_zero_of_stepLength_eq_top (stepLength_halfspace_le_of_nonpos f hxb.le hr)]
    exact (max_eq_left (div_nonpos_of_nonpos_of_nonneg hr hgap.le)).symm
  · have hstep := stepLength_halfspace_le_of_pos f hxb.le hr
    have hpos_val : 0 < (b - f xbar) / f r := div_pos hgap hr
    rw [invStepLength_def, hstep, ENNReal.toReal_inv, ENNReal.toReal_ofReal hpos_val.le, inv_div]
    exact (max_eq_right (div_nonneg hr.le hgap.le)).symm

/-- Closed-form dot-product inverse step length for `{x : n → ℝ | a ⬝ᵥ x ≤ b}` when
`a ⬝ᵥ xbar < b`. -/
theorem invStepLength_halfspace_dotProduct {n : Type*} [Fintype n]
    (a : n → ℝ) {b : ℝ} {xbar : n → ℝ} (hxb : a ⬝ᵥ xbar < b) (r : n → ℝ) :
    invStepLength {x : n → ℝ | a ⬝ᵥ x ≤ b} xbar r = max 0 ((a ⬝ᵥ r) / (b - a ⬝ᵥ xbar)) := by
  have hset : {x : n → ℝ | dotCLM a x ≤ b} = {x : n → ℝ | a ⬝ᵥ x ≤ b} := by
    ext x; simp [dotCLM_apply]
  have hxb' : dotCLM a xbar < b := by simpa [dotCLM_apply] using hxb
  simpa [hset, dotCLM_apply] using invStepLength_halfspace_le (dotCLM a) hxb' r

end Halfspace

/-! ### 2. Balas's Intersection Cut Theorem -/

section IntersectionCut

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]

omit [ContinuousSMul ℝ E] in
private lemma mem_interior_add_of_mem_recessionCone {B : Set E} {y v : E}
    (hy : y ∈ interior B) (hv : v ∈ Set.recessionCone ℝ B) :
    y + v ∈ interior B := by
  have hhomeo : Homeomorph.addRight v '' interior B = interior (Homeomorph.addRight v '' B) :=
    (Homeomorph.addRight v).image_interior B
  have himg_sub : Homeomorph.addRight v '' B ⊆ B := by
    rintro _ ⟨u, huB, rfl⟩
    simpa only [Homeomorph.coe_addRight, Function.comp_apply, one_smul] using
      Set.mem_recessionCone.mp hv u huB 1 zero_le_one
  refine interior_mono himg_sub ?_
  rw [← hhomeo]
  exact ⟨y, hy, rfl⟩

/-- **Balas's Intersection Cut Theorem (conic form)**: if `B` is a closed convex $S$-free set with
`xbar ∈ interior B`, then for any finite ray family `r : J → E` and nonnegative coefficients
`s : J → ℝ` with `xbar + ∑ j, s j • r j ∈ S`, the intersection cut inequality
`1 ≤ ∑ j, invStepLength B xbar (r j) * s j` holds. -/
theorem intersectionCut_valid_of_conic {S B : Set E} (hclosed : IsClosed B)
    (hconv : Convex ℝ B) (hlf : IsLatticeFreeOn S B) {xbar : E} (hxbar : xbar ∈ interior B)
    {J : Type*} [Fintype J] {r : J → E} {s : J → ℝ} (hs : ∀ j, 0 ≤ s j)
    (hxS : xbar + ∑ j, s j • r j ∈ S) :
    1 ≤ ∑ j, invStepLength B xbar (r j) * s j := by
  classical
  by_contra hlt
  push Not at hlt
  let Jfin : Finset J := Finset.univ.filter fun j ↦ stepLength B xbar (r j) ≠ ⊤
  let Jinf : Finset J := Finset.univ.filter fun j ↦ stepLength B xbar (r j) = ⊤
  have hsplit_sum :
      (∑ j : J, s j • r j) = (∑ j ∈ Jfin, s j • r j) + ∑ j ∈ Jinf, s j • r j := by
    simpa [Jfin, Jinf] using
      (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset J)
        (fun j : J ↦ stepLength B xbar (r j) ≠ ⊤) (fun j : J ↦ s j • r j)).symm
  have hsplit_cut :
      (∑ j : J, invStepLength B xbar (r j) * s j) =
        ∑ j ∈ Jfin, invStepLength B xbar (r j) * s j := by
    have hadd := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset J)
      (fun j : J ↦ stepLength B xbar (r j) ≠ ⊤)
      (fun j : J ↦ invStepLength B xbar (r j) * s j)).symm
    have hzero : ∑ j ∈ Jinf, invStepLength B xbar (r j) * s j = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        rw [invStepLength_eq_zero_of_stepLength_eq_top (Finset.mem_filter.mp hj).2, zero_mul]
    have hfilter : Finset.univ.filter (fun j : J ↦ ¬stepLength B xbar (r j) ≠ ⊤) = Jinf := by
      ext j; simp [Jinf]
    rw [hadd, hfilter, hzero, add_zero]
  let σ : ℝ := ∑ j ∈ Jfin, invStepLength B xbar (r j) * s j
  have hσ_lt : σ < 1 := by simpa [σ, hsplit_cut] using hlt
  have hσ_nn : 0 ≤ σ := Finset.sum_nonneg fun j _ ↦
    mul_nonneg (invStepLength_nonneg B xbar (r j)) (hs j)
  let yfin : E := xbar + ∑ j ∈ Jfin, s j • r j
  have hyfin_int : yfin ∈ interior B := by
    rcases eq_or_lt_of_le hσ_nn with hσ0 | hσ_pos
    · have hs0 : ∀ j ∈ Jfin, s j = 0 := fun j hj ↦ by
        have hterm0 : invStepLength B xbar (r j) * s j = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
            mul_nonneg (invStepLength_nonneg B xbar (r i)) (hs i)).mp hσ0.symm j hj
        have hpos_inv : 0 < invStepLength B xbar (r j) :=
          invStepLength_pos_of_mem_interior_of_ne_top hxbar (Finset.mem_filter.mp hj).2
        exact (mul_eq_zero.mp hterm0).resolve_left hpos_inv.ne'
      have hsum0 : ∑ j ∈ Jfin, s j • r j = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by rw [hs0 j hj, zero_smul]
      simpa [yfin, hsum0] using hxbar
    · let z : J → E := fun j ↦ xbar + (stepLength B xbar (r j)).toReal • r j
      let α : J → ℝ := fun j ↦ invStepLength B xbar (r j) * s j
      let bpt : E := ∑ j ∈ Jfin, (σ⁻¹ * α j) • z j
      have hbpt_mem : bpt ∈ B := by
        refine hconv.sum_mem (fun j _ ↦ mul_nonneg (inv_nonneg.mpr hσ_pos.le)
          (mul_nonneg (invStepLength_nonneg B xbar (r j)) (hs j))) ?_ fun j hj ↦ ?_
        · rw [← Finset.mul_sum]; exact inv_mul_cancel₀ hσ_pos.ne'
        · exact add_toReal_stepLength_smul_mem hclosed (interior_subset hxbar)
            (Finset.mem_filter.mp hj).2
      have hcombo : (1 - σ) • xbar + σ • bpt = yfin := by
        dsimp only [bpt, yfin]
        rw [Finset.smul_sum]
        have hterm : ∀ j ∈ Jfin, σ • ((σ⁻¹ * α j) • z j) =
            α j • xbar + s j • r j := fun j hj ↦ by
          have hmul1 : invStepLength B xbar (r j) * (stepLength B xbar (r j)).toReal = 1 :=
            invStepLength_mul_toReal_stepLength hxbar (Finset.mem_filter.mp hj).2
          rw [smul_smul, ← mul_assoc, mul_inv_cancel₀ hσ_pos.ne', one_mul]
          dsimp only [z]
          rw [smul_add, smul_smul]
          congr 1
          dsimp only [α]
          rw [mul_assoc, mul_comm (s j), ← mul_assoc, hmul1, one_mul]
        rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.sum_smul,
          ← add_assoc, ← add_smul]
        have h1 : 1 - σ + ∑ j ∈ Jfin, α j = 1 := by simp [σ, α]
        rw [h1, one_smul]
      exact hcombo ▸ hconv.combo_interior_self_mem_interior hxbar hbpt_mem
        (sub_pos.mpr hσ_lt) hσ_pos.le (sub_add_cancel 1 σ)
  have hv_rec : ∑ j ∈ Jinf, s j • r j ∈ Set.recessionCone ℝ B :=
    Submodule.sum_mem _ fun j hj ↦ (Set.recessionCone ℝ B).smul_mem (hs j)
      (add_smul_mem_recessionCone_of_stepLength_eq_top hconv hclosed (interior_subset hxbar)
        (Finset.mem_filter.mp hj).2)
  have hx_int : xbar + ∑ j, s j • r j ∈ interior B := by
    rw [hsplit_sum, ← add_assoc]
    exact mem_interior_add_of_mem_recessionCone hyfin_int hv_rec
  exact Set.disjoint_left.mp (isLatticeFreeOn_iff.mp hlf) hx_int hxS

/-- **Tableau intersection cut validity and strict violation at `xbar`**: given a set `P` whose
elements satisfy the nonnegative ray representation `x = xbar + ∑ j, φ j x • r j` with
`φ j xbar = 0`, the intersection cut is valid on `P ∩ S` and strictly violated at `xbar`. -/
theorem intersectionCut_valid_and_violated_of_tableau
    {P S B : Set E} (hclosed : IsClosed B) (hconv : Convex ℝ B)
    (hlf : IsLatticeFreeOn S B) {xbar : E} (hxbar : xbar ∈ interior B)
    {J : Type*} [Fintype J] {r : J → E} {φ : J → (E → ℝ)}
    (hnn : ∀ x ∈ P, ∀ j, 0 ≤ φ j x)
    (hrep : ∀ x ∈ P, x = xbar + ∑ j, φ j x • r j)
    (hxbar0 : ∀ j, φ j xbar = 0) :
    (∀ x ∈ P ∩ S, 1 ≤ ∑ j, invStepLength B xbar (r j) * φ j x) ∧
      ∑ j, invStepLength B xbar (r j) * φ j xbar < 1 := by
  refine ⟨fun x ⟨hxP, hxS⟩ ↦ ?_, ?_⟩
  · exact intersectionCut_valid_of_conic hclosed hconv hlf hxbar (hnn x hxP)
      (by simpa [← hrep x hxP] using hxS)
  · simp [hxbar0]

/-- **Half-space intersection cut**: specialization of Balas's intersection cut theorem to the
closed half-space `{x | f x ≤ b}` separating `xbar` (`f xbar < b`) from `S` (`∀ x ∈ S, b ≤ f x`). -/
theorem halfspace_intersectionCut_valid_and_violated
    {P S : Set E} (f : E →L[ℝ] ℝ) {b : ℝ} {xbar : E}
    (hxb : f xbar < b) (hS : ∀ x ∈ S, b ≤ f x)
    {J : Type*} [Fintype J] {r : J → E} {φ : J → (E → ℝ)}
    (hnn : ∀ x ∈ P, ∀ j, 0 ≤ φ j x)
    (hrep : ∀ x ∈ P, x = xbar + ∑ j, φ j x • r j)
    (hxbar0 : ∀ j, φ j xbar = 0) :
    (∀ x ∈ P ∩ S, 1 ≤ ∑ j, max 0 (f (r j) / (b - f xbar)) * φ j x) ∧
      ∑ j, max 0 (f (r j) / (b - f xbar)) * φ j xbar < 1 := by
  let B : Set E := {x | f x ≤ b}
  have hclosed : IsClosed B := isClosed_le f.continuous continuous_const
  have hconv : Convex ℝ B := (convex_Iic b).linear_preimage f.toLinearMap
  have hxbar : xbar ∈ interior B :=
    interior_maximal (fun _ hx ↦ le_of_lt hx) (isOpen_lt f.continuous continuous_const) hxb
  have hlf : IsLatticeFreeOn S B := by
    rw [isLatticeFreeOn_iff, Set.disjoint_left]
    intro x hx_int hxS
    have hcont : Continuous fun t : ℝ ↦ x + t • (x - xbar) :=
      continuous_const.add (continuous_id.smul continuous_const)
    have htend : Tendsto (fun t : ℝ ↦ x + t • (x - xbar)) (𝓝[>] (0 : ℝ)) (𝓝 x) := by
      simpa [zero_smul, add_zero] using
        (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left
          (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    obtain ⟨t, ht_pos, ht_mem⟩ := (Filter.Eventually.and (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))
      (htend.eventually (mem_interior_iff_mem_nhds.mp hx_int))).exists
    have hle : f (x + t • (x - xbar)) ≤ b := ht_mem
    rw [map_add, map_smul, map_sub, smul_eq_mul] at hle
    have hfx : b ≤ f x := hS x hxS
    have ht0 : 0 < t := mem_Ioi.mp ht_pos
    nlinarith
  have hcut := intersectionCut_valid_and_violated_of_tableau hclosed hconv hlf hxbar hnn hrep hxbar0
  dsimp only [B] at hcut
  simp_rw [invStepLength_halfspace_le f hxb] at hcut
  exact hcut

/-- **Dot-product half-space intersection cut** on `n → ℝ` for `{x | a ⬝ᵥ x ≤ b}`. -/
theorem halfspace_dotProduct_intersectionCut_valid_and_violated
    {n : Type*} [Fintype n] {P S : Set (n → ℝ)}
    (a : n → ℝ) {b : ℝ} {xbar : n → ℝ}
    (hxb : a ⬝ᵥ xbar < b) (hS : ∀ x ∈ S, b ≤ a ⬝ᵥ x)
    {J : Type*} [Fintype J] {r : J → n → ℝ} {φ : J → (n → ℝ) → ℝ}
    (hnn : ∀ x ∈ P, ∀ j, 0 ≤ φ j x)
    (hrep : ∀ x ∈ P, x = xbar + ∑ j, φ j x • r j)
    (hxbar0 : ∀ j, φ j xbar = 0) :
    (∀ x ∈ P ∩ S, 1 ≤ ∑ j, max 0 ((a ⬝ᵥ r j) / (b - a ⬝ᵥ xbar)) * φ j x) ∧
      ∑ j, max 0 ((a ⬝ᵥ r j) / (b - a ⬝ᵥ xbar)) * φ j xbar < 1 := by
  have hxb' : dotCLM a xbar < b := by simpa [dotCLM_apply] using hxb
  have hS' : ∀ x ∈ S, b ≤ dotCLM a x := fun x hx ↦ by simpa [dotCLM_apply] using hS x hx
  simpa [dotCLM_apply] using
    halfspace_intersectionCut_valid_and_violated (dotCLM a) hxb' hS' hnn hrep hxbar0

end IntersectionCut

/-! ### 3. Nontrivial witnesses and sharpness counterexamples on `Fin 2 → ℝ` -/

section Witnesses

/-- Positive witness on `Fin 2 → ℝ`: concrete mixed half-space intersection cut from
`xbar = (1 / 2, 0)` with one finite ray `r 0 = (1, 1)` (`stepLength ≠ ⊤`) and one infinite
recession ray `r 1 = (-1, 1)` (`stepLength = ⊤`), valid and nontrivial on `P ∩ S` and strictly
violated at `xbar`. -/
theorem exists_intersectionCut_mixed_fin_two :
    ∃ (P S : Set (Fin 2 → ℝ)) (a : Fin 2 → ℝ) (b : ℝ) (xbar : Fin 2 → ℝ)
      (r : Fin 2 → Fin 2 → ℝ) (φ : Fin 2 → (Fin 2 → ℝ) → ℝ),
      a ⬝ᵥ xbar < b ∧ (∀ x ∈ S, b ≤ a ⬝ᵥ x) ∧
      (P ∩ S).Nonempty ∧
      (∀ x ∈ P, ∀ j, 0 ≤ φ j x) ∧
      (∀ x ∈ P, x = xbar + ∑ j, φ j x • r j) ∧
      (∀ j, φ j xbar = 0) ∧
      stepLength {x | a ⬝ᵥ x ≤ b} xbar (r 0) ≠ ⊤ ∧
      stepLength {x | a ⬝ᵥ x ≤ b} xbar (r 1) = ⊤ ∧
      (∀ x ∈ P ∩ S, 1 ≤ ∑ j, invStepLength {x | a ⬝ᵥ x ≤ b} xbar (r j) * φ j x) ∧
      ∑ j, invStepLength {x | a ⬝ᵥ x ≤ b} xbar (r j) * φ j xbar < 1 := by
  let a : Fin 2 → ℝ := ![1, 0]
  let b : ℝ := 1
  let xbar : Fin 2 → ℝ := ![1 / 2, 0]
  let r : Fin 2 → Fin 2 → ℝ := ![![1, 1], ![-1, 1]]
  let φ : Fin 2 → (Fin 2 → ℝ) → ℝ :=
    ![fun x ↦ (x 0 - 1 / 2 + x 1) / 2, fun x ↦ (x 1 - x 0 + 1 / 2) / 2]
  let P : Set (Fin 2 → ℝ) := {x | ∀ j, 0 ≤ φ j x}
  let S : Set (Fin 2 → ℝ) := {x | 1 ≤ x 0}
  have hxb : a ⬝ᵥ xbar < b := by norm_num [a, b, xbar, dotProduct, Fin.sum_univ_two]
  have hS : ∀ x ∈ S, b ≤ a ⬝ᵥ x := fun x hx ↦ by
    dsimp only [S] at hx
    simpa [a, b, dotProduct, Fin.sum_univ_two] using hx
  have hne : (P ∩ S).Nonempty := ⟨![1, 1], fun j ↦ by
    fin_cases j <;> norm_num [φ], by norm_num [S]⟩
  have hnn : ∀ x ∈ P, ∀ j, 0 ≤ φ j x := fun _ hx j ↦ hx j
  have hrep : ∀ x ∈ P, x = xbar + ∑ j, φ j x • r j := fun x _ ↦ by
    ext k; fin_cases k <;>
      · simp [xbar, r, φ, Fin.sum_univ_two]; ring
  have hxbar0 : ∀ j, φ j xbar = 0 := fun j ↦ by
    fin_cases j <;> norm_num [φ, xbar]
  have hr0_pos : 0 < dotCLM a (r 0) := by
    norm_num [dotCLM_apply, a, r, dotProduct, Fin.sum_univ_two]
  have hr1_nonpos : dotCLM a (r 1) ≤ 0 := by
    norm_num [dotCLM_apply, a, r, dotProduct, Fin.sum_univ_two]
  have hxb_clm : dotCLM a xbar ≤ b := by simpa [dotCLM_apply] using hxb.le
  have hset : {x : Fin 2 → ℝ | dotCLM a x ≤ b} = {x : Fin 2 → ℝ | a ⬝ᵥ x ≤ b} := by
    ext x; simp [dotCLM_apply]
  have hstep0 : stepLength {x | a ⬝ᵥ x ≤ b} xbar (r 0) ≠ ⊤ := by
    rw [← hset, stepLength_halfspace_le_of_pos (dotCLM a) hxb_clm hr0_pos]
    exact ENNReal.ofReal_ne_top
  have hstep1 : stepLength {x | a ⬝ᵥ x ≤ b} xbar (r 1) = ⊤ := by
    rw [← hset]
    exact stepLength_halfspace_le_of_nonpos (dotCLM a) hxb_clm hr1_nonpos
  have hcut := halfspace_dotProduct_intersectionCut_valid_and_violated a hxb hS hnn hrep hxbar0
  refine ⟨P, S, a, b, xbar, r, φ, hxb, hS, hne, hnn, hrep, hxbar0, hstep0, hstep1, ?_, ?_⟩
  · simp_rw [invStepLength_halfspace_dotProduct a hxb]
    exact hcut.1
  · simp_rw [invStepLength_halfspace_dotProduct a hxb]
    exact hcut.2

/-- Sharpness counterexample on `Fin 2 → ℝ`: dropping `IsLatticeFreeOn S B` breaks Balas's
intersection cut inequality. -/
theorem exists_not_intersectionCut_valid_of_not_isLatticeFreeOn :
    ∃ (S B : Set (Fin 2 → ℝ)) (xbar : Fin 2 → ℝ) (r : Fin 2 → Fin 2 → ℝ) (s : Fin 2 → ℝ),
      IsClosed B ∧ Convex ℝ B ∧ xbar ∈ interior B ∧ ¬ IsLatticeFreeOn S B ∧
      (∀ j, 0 ≤ s j) ∧ xbar + ∑ j, s j • r j ∈ S ∧
      ∑ j, invStepLength B xbar (r j) * s j < 1 := by
  let a : Fin 2 → ℝ := ![1, 0]
  let B : Set (Fin 2 → ℝ) := {x | a ⬝ᵥ x ≤ 2}
  let S : Set (Fin 2 → ℝ) := {![1, 0]}
  let xbar : Fin 2 → ℝ := 0
  let r : Fin 2 → Fin 2 → ℝ := ![![1, 0], ![0, 1]]
  let s : Fin 2 → ℝ := ![1, 0]
  have hB_eq : B = {x : Fin 2 → ℝ | dotCLM a x ≤ 2} := by
    ext x; simp [B, dotCLM_apply]
  have hclosed : IsClosed B := by
    rw [hB_eq]; exact isClosed_le (dotCLM a).continuous continuous_const
  have hconv : Convex ℝ B := by
    rw [hB_eq]; exact (convex_Iic 2).linear_preimage (dotCLM a).toLinearMap
  have hxbar_int : xbar ∈ interior B := by
    rw [hB_eq]
    refine interior_maximal (fun _ hx ↦ le_of_lt hx)
      (isOpen_lt (dotCLM a).continuous continuous_const) ?_
    norm_num [xbar, dotCLM_apply]
  have h1_int : (![1, 0] : Fin 2 → ℝ) ∈ interior B := by
    rw [hB_eq]
    refine interior_maximal (fun _ hx ↦ le_of_lt hx)
      (isOpen_lt (dotCLM a).continuous continuous_const) ?_
    norm_num [a, dotCLM_apply, dotProduct, Fin.sum_univ_two]
  have hnot_lf : ¬ IsLatticeFreeOn S B := fun hlf ↦
    Set.disjoint_left.mp (isLatticeFreeOn_iff.mp hlf) h1_int rfl
  have hs_nn : ∀ j, 0 ≤ s j := fun j ↦ by fin_cases j <;> norm_num [s]
  have hxS : xbar + ∑ j, s j • r j ∈ S := by
    change xbar + ∑ j, s j • r j = ![1, 0]
    ext k; fin_cases k <;> norm_num [xbar, s, r, Fin.sum_univ_two]
  have hxb : a ⬝ᵥ xbar < 2 := by norm_num [a, xbar, dotProduct, Fin.sum_univ_two]
  have hlt : ∑ j, invStepLength B xbar (r j) * s j < 1 := by
    rw [Fin.sum_univ_two, invStepLength_halfspace_dotProduct a hxb (r 0),
      invStepLength_halfspace_dotProduct a hxb (r 1)]
    norm_num [a, xbar, r, s, dotProduct, Fin.sum_univ_two]
  exact ⟨S, B, xbar, r, s, hclosed, hconv, hxbar_int, hnot_lf, hs_nn, hxS, hlt⟩

/-- Sharpness counterexample on `Fin 2 → ℝ`: dropping `Convex ℝ B` breaks Balas's intersection cut
inequality even when `B` is closed, `S`-free, and contains `xbar` in its interior (`B` taken as the
nonconvex union `{x | x 0 ≤ 1 ∨ x 1 ≤ 1}` with `S = {![2, 2]}` and `xbar = 0`). -/
theorem exists_not_intersectionCut_valid_of_not_convex :
    ∃ (S B : Set (Fin 2 → ℝ)) (xbar : Fin 2 → ℝ) (r : Fin 2 → Fin 2 → ℝ) (s : Fin 2 → ℝ),
      IsClosed B ∧ ¬ Convex ℝ B ∧ IsLatticeFreeOn S B ∧ xbar ∈ interior B ∧
      (∀ j, 0 ≤ s j) ∧ xbar + ∑ j, s j • r j ∈ S ∧
      ∑ j, invStepLength B xbar (r j) * s j < 1 := by
  let B : Set (Fin 2 → ℝ) := {x | x 0 ≤ 1 ∨ x 1 ≤ 1}
  let S : Set (Fin 2 → ℝ) := {![2, 2]}
  let xbar : Fin 2 → ℝ := 0
  let r : Fin 2 → Fin 2 → ℝ := ![![1, 0], ![0, 1]]
  let s : Fin 2 → ℝ := ![2, 2]
  have hclosed : IsClosed B := by
    have hB_eq : B = {x : Fin 2 → ℝ | x 0 ≤ 1} ∪ {x : Fin 2 → ℝ | x 1 ≤ 1} := rfl
    rw [hB_eq]
    exact (isClosed_le (continuous_apply 0) continuous_const).union
      (isClosed_le (continuous_apply 1) continuous_const)
  have hnot_conv : ¬ Convex ℝ B := fun hconv ↦ by
    have h1 : (![3, 0] : Fin 2 → ℝ) ∈ B := Or.inr (by norm_num)
    have h2 : (![0, 3] : Fin 2 → ℝ) ∈ B := Or.inl (by norm_num)
    have hmid : (1 / 2 : ℝ) • (![3, 0] : Fin 2 → ℝ) + (1 / 2 : ℝ) • (![0, 3] : Fin 2 → ℝ) ∈ B :=
      hconv h1 h2 (by norm_num) (by norm_num) (by norm_num)
    rcases hmid with h0 | h1' <;> [norm_num at h0; norm_num at h1']
  have hlf : IsLatticeFreeOn S B := by
    rw [isLatticeFreeOn_iff, Set.disjoint_left]
    rintro x hx rfl
    rcases interior_subset hx with h0 | h1 <;> [norm_num at h0; norm_num at h1]
  have hxbar_int : xbar ∈ interior B := by
    refine interior_maximal (fun _ hx ↦ Or.inl (le_of_lt hx))
      (isOpen_lt (continuous_apply 0) continuous_const) ?_
    norm_num [xbar]
  have hs_nn : ∀ j, 0 ≤ s j := fun j ↦ by fin_cases j <;> norm_num [s]
  have hxS : xbar + ∑ j, s j • r j ∈ S := by
    change xbar + ∑ j, s j • r j = ![2, 2]
    ext k; fin_cases k <;> norm_num [xbar, s, r, Fin.sum_univ_two]
  have hstep_top : ∀ j : Fin 2, stepLength B xbar (r j) = ⊤ := fun j ↦ by
    by_contra hne
    let m : ℝ≥0 := (stepLength B xbar (r j)).toNNReal + 1
    have hlt : stepLength B xbar (r j) < (m : ℝ≥0∞) := by
      calc stepLength B xbar (r j) = ((stepLength B xbar (r j)).toNNReal : ℝ≥0∞) :=
            (ENNReal.coe_toNNReal hne).symm
        _ < (m : ℝ≥0∞) := ENNReal.coe_lt_coe.mpr (lt_add_one _)
    have hmem : xbar + (m : ℝ) • r j ∈ B := by
      fin_cases j
      · exact Or.inr (by norm_num [xbar, r])
      · exact Or.inl (by norm_num [xbar, r])
    exact not_lt_of_ge (le_stepLength_of_mem hmem) hlt
  have hlt : ∑ j, invStepLength B xbar (r j) * s j < 1 := by
    rw [Fin.sum_univ_two, invStepLength_eq_zero_of_stepLength_eq_top (hstep_top 0),
      invStepLength_eq_zero_of_stepLength_eq_top (hstep_top 1)]
    norm_num
  exact ⟨S, B, xbar, r, s, hclosed, hnot_conv, hlf, hxbar_int, hs_nn, hxS, hlt⟩

end Witnesses

end Optimization.LatticeFree
