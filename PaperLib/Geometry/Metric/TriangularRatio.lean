module

public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Topology.MetricSpace.Isometry

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.MetricSpace.ProperSpace.Lemmas

/-!
# The Triangular Ratio Metric

This module develops the general theory of the triangular ratio metric
$$s_D(u, v) = \frac{d(u, v)}{\inf_{w \in \partial D} (d(u, w) + d(w, v))}$$
(with $s_D(u, u) = 0$) for subsets $D$ of a pseudometric space, together with its exact formulas
on half-spaces and open unit balls in real inner product spaces.

## Main declarations

- `Metric.triangularRatio`: the triangular ratio $s_D(u, v)$ on a subset $D$ of a pseudometric
  space.
- `Metric.triangularRatio_def`, `Metric.triangularRatio_self`, `Metric.triangularRatio_comm`,
  `Metric.triangularRatio_nonneg`, `Metric.triangularRatio_le_one`, `Metric.triangularRatio_pos`:
  basic algebraic and order properties of the triangular ratio.
- `Metric.triangularRatio_le_of_forall_frontier`, `Metric.triangularRatio_ge_of_mem_frontier`,
  `Metric.exists_mem_frontier_triangularRatio_eq`: frontier comparison bounds and attainment of
  the boundary infimum in proper metric spaces.
- `Metric.triangularRatio_isometryEquiv_image`, `Metric.triangularRatio_anti_of_subset`: isometry
  invariance and domain monotonicity for open subsets of a real normed space.
- `Metric.frontier_halfSpace_inner_lt`, `Metric.triangularRatio_halfSpace`,
  `Metric.triangularRatio_upperHalfPlane`, `Metric.triangularRatio_rotatedHalfPlane`: exact
  reflection formulas for open half-spaces in real inner product spaces, the complex upper
  half-plane, and rotated unit-disk supporting half-planes.
- `Metric.exists_mem_sphere_triangularRatio_ball_eq_halfSpace`,
  `Metric.triangularRatio_ball_zero_one_eq_iSup_halfSpace`: representation of the triangular ratio
  on the open unit ball of a real inner product space as the supremum over supporting half-spaces,
  and attainment of the supremum in proper real inner product spaces.
- `Metric.triangularRatio_ball_complex_ofReal`, `Metric.triangularRatio_ball_complex_half_zero`,
  `Metric.triangularRatio_upperHalfPlane_I_two_I`: exact real-axis formula on the open complex
  unit disk and concrete non-degenerate witnesses.

## References

* S. Nasyrov, *Distortion of the triangular ratio metric under Moebius transformations*,
  arXiv:2605.25779 (2026) (source licensed under CC BY 4.0).
-/

public section

open Set
open scoped ComplexConjugate RealInnerProductSpace

namespace Metric

/-! ### Definition and basic properties -/

/-- The *triangular ratio* $s_D(u, v)$ of two points $u, v$ with respect to a subset $D$ of a
pseudometric space, defined as $0$ when $u = v$ and as
$d(u, v) / \inf_{w \in \partial D} (d(u, w) + d(w, v))$ when $u \ne v$ (which agrees with
$0 / \inf = 0$ at $u = v$). -/
noncomputable def triangularRatio {E : Type*} [PseudoMetricSpace E]
    (D : Set E) (u v : E) : ℝ :=
  dist u v / sInf ((fun w ↦ dist u w + dist w v) '' frontier D)

section PseudoMetricSpace

variable {E : Type*} [PseudoMetricSpace E]

/-- Definitional unfolding of `Metric.triangularRatio`. -/
theorem triangularRatio_def (D : Set E) (u v : E) :
    triangularRatio D u v =
      dist u v / sInf ((fun w ↦ dist u w + dist w v) '' frontier D) := by
  unfold triangularRatio
  rfl

@[simp]
theorem triangularRatio_self (D : Set E) (u : E) : triangularRatio D u u = 0 := by
  simp [triangularRatio_def]

private lemma bddBelow_dist_add_image (D : Set E) (u v : E) :
    BddBelow ((fun w ↦ dist u w + dist w v) '' frontier D) := by
  refine ⟨dist u v, ?_⟩
  rintro _ ⟨w, -, rfl⟩
  exact dist_triangle u w v

private lemma dist_le_sInf_frontier {D : Set E} (hbd : (frontier D).Nonempty) (u v : E) :
    dist u v ≤ sInf ((fun w ↦ dist u w + dist w v) '' frontier D) := by
  refine le_csInf (hbd.image _) ?_
  rintro _ ⟨w, -, rfl⟩
  exact dist_triangle u w v

/-- The triangular ratio is symmetric in its two point arguments. -/
theorem triangularRatio_comm (D : Set E) (u v : E) :
    triangularRatio D u v = triangularRatio D v u := by
  rw [triangularRatio_def, triangularRatio_def, dist_comm]
  congr 1
  have hfun : (fun w ↦ dist u w + dist w v) = (fun w ↦ dist v w + dist w u) := by
    funext w
    rw [dist_comm u w, dist_comm w v, add_comm]
  rw [hfun]

/-- The triangular ratio is always nonnegative. -/
theorem triangularRatio_nonneg (D : Set E) (u v : E) : 0 ≤ triangularRatio D u v := by
  rw [triangularRatio_def]
  refine div_nonneg dist_nonneg ?_
  exact Real.sInf_nonneg fun x hx ↦ by
    rcases hx with ⟨w, -, rfl⟩
    positivity

/-- When $\partial D$ is nonempty, the triangular ratio is bounded above by $1$. -/
theorem triangularRatio_le_one {D : Set E} (hbd : (frontier D).Nonempty) (u v : E) :
    triangularRatio D u v ≤ 1 := by
  rw [triangularRatio_def]
  have hle := dist_le_sInf_frontier hbd u v
  rcases eq_or_lt_of_le (dist_nonneg.trans hle) with h0 | hpos
  · rw [← h0, div_zero]
    exact zero_le_one
  · exact (div_le_one hpos).mpr hle

/-- Upper bound on `Metric.triangularRatio` from a uniform positive lower bound on
$d(u, w) + d(w, v)$ across $w \in \partial D$. -/
theorem triangularRatio_le_of_forall_frontier {D : Set E} (hbd : (frontier D).Nonempty)
    {u v : E} {c : ℝ} (hc : 0 < c) (h : ∀ w ∈ frontier D, c ≤ dist u w + dist w v) :
    triangularRatio D u v ≤ dist u v / c := by
  rw [triangularRatio_def]
  have hinf : c ≤ sInf ((fun w ↦ dist u w + dist w v) '' frontier D) := by
    refine le_csInf (hbd.image _) ?_
    rintro _ ⟨w, hw, rfl⟩
    exact h w hw
  exact div_le_div_of_nonneg_left dist_nonneg hc hinf

/-- Lower bound on `Metric.triangularRatio` from any single boundary point $w \in \partial D$,
provided the boundary infimum is strictly positive. -/
theorem triangularRatio_ge_of_mem_frontier {D : Set E} {u v w : E} (hw : w ∈ frontier D)
    (hpos : 0 < sInf ((fun z ↦ dist u z + dist z v) '' frontier D)) :
    dist u v / (dist u w + dist w v) ≤ triangularRatio D u v := by
  rw [triangularRatio_def]
  have hle : sInf ((fun z ↦ dist u z + dist z v) '' frontier D) ≤ dist u w + dist w v :=
    csInf_le (bddBelow_dist_add_image D u v) ⟨w, hw, rfl⟩
  exact div_le_div_of_nonneg_left dist_nonneg hpos hle

/-- Isometry equivalences preserve the triangular ratio. -/
theorem triangularRatio_isometryEquiv_image {F : Type*} [PseudoMetricSpace F]
    (Φ : E ≃ᵢ F) (D : Set E) (u v : E) :
    triangularRatio (Φ '' D) (Φ u) (Φ v) = triangularRatio D u v := by
  rw [triangularRatio_def, triangularRatio_def, Φ.dist_eq u v]
  congr 1
  have hfr : frontier (Φ '' D) = Φ '' frontier D :=
    (Φ.toHomeomorph.image_frontier D).symm
  rw [hfr, ← Set.image_comp]
  have hcomp : ((fun w ↦ dist (Φ u) w + dist w (Φ v)) ∘ Φ) =
      fun w ↦ dist u w + dist w v := by
    funext w
    simp [Φ.dist_eq]
  rw [hcomp]

end PseudoMetricSpace

section MetricSpace

variable {E : Type*} [MetricSpace E]

/-- On a subset $D$ with nonempty frontier, the triangular ratio $s_D(u, v)$ is strictly
positive for distinct points $u \ne v$. -/
theorem triangularRatio_pos {D : Set E} (hbd : (frontier D).Nonempty)
    {u v : E} (huv : u ≠ v) : 0 < triangularRatio D u v := by
  rw [triangularRatio_def]
  have hd : 0 < dist u v := dist_pos.mpr huv
  have hinf : 0 < sInf ((fun w ↦ dist u w + dist w v) '' frontier D) :=
    hd.trans_le (dist_le_sInf_frontier hbd u v)
  exact div_pos hd hinf

/-- In a proper metric space, for an open set $D$ with nonempty frontier and $u, v \in D$, the
boundary infimum $\inf_{w \in \partial D} (d(u, w) + d(w, v))$ is attained at some
$w \in \partial D$ with $0 < d(u, w) + d(w, v)$, and when $u \ne v$ this gives
$s_D(u, v) = d(u, v) / (d(u, w) + d(w, v))$. -/
theorem exists_mem_frontier_triangularRatio_eq [ProperSpace E] {D : Set E} (hD : IsOpen D)
    (hbd : (frontier D).Nonempty) {u v : E} (hu : u ∈ D) :
    ∃ w ∈ frontier D,
      dist u w + dist w v = sInf ((fun z ↦ dist u z + dist z v) '' frontier D) ∧
      0 < dist u w + dist w v ∧
      (u ≠ v → triangularRatio D u v = dist u v / (dist u w + dist w v)) := by
  obtain ⟨w₀, hw₀⟩ := hbd
  set R : ℝ := dist u w₀ + dist w₀ v
  set K : Set E := frontier D ∩ closedBall u R
  have hK_compact : IsCompact K :=
    (isCompact_closedBall u R).inter_left isClosed_frontier
  have hK_nonempty : K.Nonempty := by
    refine ⟨w₀, hw₀, ?_⟩
    rw [mem_closedBall, dist_comm]
    exact le_add_of_nonneg_right dist_nonneg
  have hcont : ContinuousOn (fun z ↦ dist u z + dist z v) K :=
    ((continuous_const.dist continuous_id).add (continuous_id.dist continuous_const)).continuousOn
  obtain ⟨w, hwK, hwMin⟩ := hK_compact.exists_isMinOn hK_nonempty hcont
  have hmin_all : ∀ z ∈ frontier D, dist u w + dist w v ≤ dist u z + dist z v := by
    intro z hz
    by_cases hzB : z ∈ closedBall u R
    · exact hwMin ⟨hz, hzB⟩
    · have hwle : dist u w + dist w v ≤ R := hwMin ⟨hw₀, by
        rw [mem_closedBall, dist_comm]
        exact le_add_of_nonneg_right dist_nonneg⟩
      have hRlt : R < dist u z := by
        rw [mem_closedBall, not_le, dist_comm] at hzB
        exact hzB
      linarith [dist_nonneg (x := z) (y := v)]
  have hinf_eq : dist u w + dist w v = sInf ((fun z ↦ dist u z + dist z v) '' frontier D) := by
    apply le_antisymm
    · refine le_csInf (Set.Nonempty.image _ ⟨w₀, hw₀⟩) ?_
      rintro _ ⟨z, hz, rfl⟩
      exact hmin_all z hz
    · exact csInf_le (bddBelow_dist_add_image D u v) ⟨w, hwK.1, rfl⟩
  have hw_not_mem : w ∉ D := by
    intro hmem
    exact hwK.1.2 (hD.interior_eq.symm ▸ hmem)
  have huw_ne : u ≠ w := fun h ↦ hw_not_mem (h ▸ hu)
  have hpos : 0 < dist u w + dist w v := add_pos_of_pos_of_nonneg (dist_pos.mpr huw_ne) dist_nonneg
  refine ⟨w, hwK.1, hinf_eq, hpos, fun _ ↦ ?_⟩
  rw [triangularRatio_def, hinf_eq]

end MetricSpace

/-! ### Domain monotonicity in real normed spaces -/

section NormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma exists_mem_frontier_on_segment {D : Set E} (hD : IsOpen D) {u w : E}
    (hu : u ∈ D) (hw : w ∉ D) :
    ∃ t ∈ Ioc (0 : ℝ) 1, (1 - t) • u + t • w ∈ frontier D := by
  let γ : ℝ → E := fun t ↦ (1 - t) • u + t • w
  have hγ_cont : Continuous γ := by fun_prop
  set S : Set ℝ := {t ∈ Icc (0 : ℝ) 1 | γ t ∉ D}
  have hS_nonempty : S.Nonempty := ⟨1, ⟨by norm_num, le_rfl⟩, by simpa [γ] using hw⟩
  have hS_bdd : BddBelow S := ⟨0, fun t ht ↦ ht.1.1⟩
  set t₀ : ℝ := sInf S
  have ht₀_ge : 0 ≤ t₀ := le_csInf hS_nonempty fun t ht ↦ ht.1.1
  have ht₀_le : t₀ ≤ 1 := csInf_le hS_bdd ⟨⟨by norm_num, le_rfl⟩, by simpa [γ] using hw⟩
  have hS_closed : IsClosed S := isClosed_Icc.inter (hD.isClosed_compl.preimage hγ_cont)
  have ht₀_mem : t₀ ∈ S := hS_closed.csInf_mem hS_nonempty hS_bdd
  have ht₀_pos : 0 < t₀ := by
    refine lt_of_le_of_ne ht₀_ge ?_
    intro h0
    have h0S : (0 : ℝ) ∈ S := h0 ▸ ht₀_mem
    have hγ0 : γ 0 = u := by simp [γ]
    exact h0S.2 (hγ0 ▸ hu)
  have hlt_mem : ∀ t, 0 ≤ t → t < t₀ → γ t ∈ D := by
    intro t ht0 htt0
    by_contra hnot
    have htS : t ∈ S := ⟨⟨ht0, htt0.le.trans ht₀_le⟩, hnot⟩
    exact not_lt_of_ge (csInf_le hS_bdd htS) htt0
  have hcl : γ t₀ ∈ closure D := by
    have hlim : Filter.Tendsto (fun n : ℕ ↦ γ ((1 - 1 / ((n : ℝ) + 2)) * t₀))
        Filter.atTop (nhds (γ t₀)) := by
      have harg : Filter.Tendsto (fun n : ℕ ↦ (1 - 1 / ((n : ℝ) + 2)) * t₀)
          Filter.atTop (nhds t₀) := by
        have h1 : Filter.Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) Filter.atTop (nhds (0 : ℝ)) :=
          tendsto_const_nhds.div_atTop
            (Filter.tendsto_atTop_add_const_right Filter.atTop 2 tendsto_natCast_atTop_atTop)
        simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub h1).mul_const t₀
      exact (hγ_cont.tendsto t₀).comp harg
    refine mem_closure_of_tendsto hlim (Filter.Eventually.of_forall fun n ↦ ?_)
    have hn_pos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hfrac_lt : 1 / ((n : ℝ) + 2) < 1 := by
      rw [div_lt_one hn_pos]
      linarith
    have hfrac_pos : 0 < 1 / ((n : ℝ) + 2) := by positivity
    refine hlt_mem _ ?_ ?_
    · exact mul_nonneg (by linarith) ht₀_pos.le
    · nlinarith
  have hfr : γ t₀ ∈ frontier D := ⟨hcl, by rw [hD.interior_eq]; exact ht₀_mem.2⟩
  exact ⟨t₀, ⟨ht₀_pos, ht₀_le⟩, hfr⟩

/-- Domain monotonicity of the triangular ratio: if $D_1 \subseteq D_2$ are open subsets of a
real normed space with nonempty $\partial D_2$, then $s_{D_2}(u, v) \le s_{D_1}(u, v)$ for all
$u, v \in D_1$. -/
theorem triangularRatio_anti_of_subset {D₁ D₂ : Set E} (hD₁ : IsOpen D₁) (hD₂ : IsOpen D₂)
    (hsub : D₁ ⊆ D₂) (hbd₂ : (frontier D₂).Nonempty) {u v : E} (hu : u ∈ D₁) :
    triangularRatio D₂ u v ≤ triangularRatio D₁ u v := by
  by_cases huv : u = v
  · subst huv
    simp
  · rw [triangularRatio_def, triangularRatio_def]
    have hinf₁_pos : 0 < sInf ((fun w ↦ dist u w + dist w v) '' frontier D₁) := by
      obtain ⟨w₂, hw₂⟩ := hbd₂
      have hw₂_not_D₁ : w₂ ∉ D₁ := fun h ↦ hw₂.2 (hD₂.interior_eq.symm ▸ hsub h)
      obtain ⟨t, -, hw₁⟩ := exists_mem_frontier_on_segment hD₁ hu hw₂_not_D₁
      exact (dist_pos.mpr huv).trans_le (dist_le_sInf_frontier ⟨_, hw₁⟩ u v)
    refine div_le_div_of_nonneg_left dist_nonneg hinf₁_pos ?_
    refine le_csInf (hbd₂.image _) ?_
    rintro _ ⟨w₂, hw₂, rfl⟩
    have hw₂_not_D₁ : w₂ ∉ D₁ := fun h ↦ hw₂.2 (hD₂.interior_eq.symm ▸ hsub h)
    obtain ⟨t, ⟨ht0, ht1⟩, hw₁⟩ := exists_mem_frontier_on_segment hD₁ hu hw₂_not_D₁
    set w₁ : E := (1 - t) • u + t • w₂
    have hinf_le : sInf ((fun w ↦ dist u w + dist w v) '' frontier D₁) ≤
        dist u w₁ + dist w₁ v :=
      csInf_le (bddBelow_dist_add_image D₁ u v) ⟨w₁, hw₁, rfl⟩
    have hseg : dist u w₁ + dist w₁ w₂ = dist u w₂ := by
      have h1 : u - w₁ = t • (u - w₂) := by
        simp only [w₁, sub_smul, one_smul, smul_sub]
        abel
      have h2 : w₁ - w₂ = (1 - t) • (u - w₂) := by
        simp only [w₁, sub_smul, one_smul, smul_sub]
        abel
      rw [dist_eq_norm, dist_eq_norm, dist_eq_norm, h1, h2, norm_smul, norm_smul,
        Real.norm_of_nonneg ht0.le, Real.norm_of_nonneg (sub_nonneg.mpr ht1)]
      ring
    have htri : dist w₁ v ≤ dist w₁ w₂ + dist w₂ v := dist_triangle w₁ w₂ v
    linarith

end NormedSpace

/-! ### Exact half-space formula in real inner product spaces -/

section InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The frontier of the open half-space $\{x \in E \mid \langle x, e \rangle < c\}$ for a unit
vector $e$ is the affine hyperplane $\{x \in E \mid \langle x, e \rangle = c\}$. -/
theorem frontier_halfSpace_inner_lt {e : E} (he : ‖e‖ = 1) (c : ℝ) :
    frontier {x : E | ⟪x, e⟫ < c} = {x : E | ⟪x, e⟫ = c} := by
  have hcont : Continuous fun x : E ↦ ⟪x, e⟫ := continuous_id.inner continuous_const
  have hopen : IsOpen {x : E | ⟪x, e⟫ < c} := isOpen_lt hcont continuous_const
  have hclosed : IsClosed {x : E | ⟪x, e⟫ ≤ c} := isClosed_le hcont continuous_const
  have hee : ⟪e, e⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, he, one_pow]
  ext x
  constructor
  · rintro ⟨hcl, hnotint⟩
    rw [hopen.interior_eq] at hnotint
    have hle : ⟪x, e⟫ ≤ c :=
      closure_minimal (fun y hy ↦ (le_of_lt hy : ⟪y, e⟫ ≤ c)) hclosed hcl
    have hge : c ≤ ⟪x, e⟫ := le_of_not_gt hnotint
    exact le_antisymm hle hge
  · intro hx
    refine ⟨?_, ?_⟩
    · have hlim : Filter.Tendsto (fun n : ℕ ↦ x - (1 / ((n : ℝ) + 1)) • e)
          Filter.atTop (nhds x) := by
        have h0 : Filter.Tendsto (fun n : ℕ ↦ (1 / ((n : ℝ) + 1)) • e)
            Filter.atTop (nhds (0 : E)) := by
          have h1 : Filter.Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1))
              Filter.atTop (nhds (0 : ℝ)) :=
            tendsto_const_nhds.div_atTop
              (Filter.tendsto_atTop_add_const_right Filter.atTop 1 tendsto_natCast_atTop_atTop)
          simpa using h1.smul_const e
        simpa using tendsto_const_nhds.sub h0
      refine mem_closure_of_tendsto hlim (Filter.Eventually.of_forall fun n ↦ ?_)
      change ⟪x - (1 / ((n : ℝ) + 1)) • e, e⟫ < c
      rw [inner_sub_left, inner_smul_left, hx, hee]
      simp only [conj_trivial, mul_one]
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
    · rw [hopen.interior_eq]
      exact not_lt_of_ge (le_of_eq hx.symm)

private lemma norm_sub_reflection_eq {e : E} (he : ‖e‖ = 1) (c : ℝ) {w v : E}
    (hw : ⟪w, e⟫ = c) :
    ‖w - (v + (2 * (c - ⟪v, e⟫)) • e)‖ = ‖w - v‖ := by
  have hee : ⟪e, e⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he, one_pow]
  have hsq : ‖w - (v + (2 * (c - ⟪v, e⟫)) • e)‖ ^ 2 = ‖w - v‖ ^ 2 := by
    have hrw : w - (v + (2 * (c - ⟪v, e⟫)) • e) = (w - v) - (2 * (c - ⟪v, e⟫)) • e := by
      abel
    rw [hrw, norm_sub_sq_real, inner_smul_right, inner_sub_left, hw, norm_smul, he, mul_one,
      Real.norm_eq_abs, sq_abs]
    ring
  nlinarith [norm_nonneg (w - (v + (2 * (c - ⟪v, e⟫)) • e)), norm_nonneg (w - v)]

private lemma norm_sub_reflection_sq {e : E} (he : ‖e‖ = 1) (c : ℝ) (u v : E) :
    ‖u - (v + (2 * (c - ⟪v, e⟫)) • e)‖ ^ 2 =
      ‖u - v‖ ^ 2 + 4 * (c - ⟪u, e⟫) * (c - ⟪v, e⟫) := by
  have hrw : u - (v + (2 * (c - ⟪v, e⟫)) • e) = (u - v) - (2 * (c - ⟪v, e⟫)) • e := by
    abel
  rw [hrw, norm_sub_sq_real, inner_smul_right, inner_sub_left, norm_smul, he, mul_one,
    Real.norm_eq_abs, sq_abs]
  ring

private lemma sInf_halfSpace_eq {e : E} (he : ‖e‖ = 1) (c : ℝ) {u v : E}
    (hu : ⟪u, e⟫ < c) (hv : ⟪v, e⟫ < c) :
    sInf ((fun w ↦ dist u w + dist w v) '' frontier {x : E | ⟪x, e⟫ < c}) =
      Real.sqrt (‖u - v‖ ^ 2 + 4 * (c - ⟪u, e⟫) * (c - ⟪v, e⟫)) := by
  set v' : E := v + (2 * (c - ⟪v, e⟫)) • e
  have hee : ⟪e, e⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he, one_pow]
  have hsq : ‖u - v'‖ ^ 2 = ‖u - v‖ ^ 2 + 4 * (c - ⟪u, e⟫) * (c - ⟪v, e⟫) :=
    norm_sub_reflection_sq he c u v
  have hnorm : ‖u - v'‖ = Real.sqrt (‖u - v‖ ^ 2 + 4 * (c - ⟪u, e⟫) * (c - ⟪v, e⟫)) := by
    rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
  rw [← hnorm, frontier_halfSpace_inner_lt he c]
  have hden_pos : 0 < (c - ⟪u, e⟫) + (c - ⟪v, e⟫) := by linarith
  set t : ℝ := (c - ⟪u, e⟫) / ((c - ⟪u, e⟫) + (c - ⟪v, e⟫))
  have ht0 : 0 ≤ t := by positivity
  have ht1 : t ≤ 1 := by
    rw [div_le_one hden_pos]
    linarith
  set w₀ : E := (1 - t) • u + t • v'
  have hv'_inner : ⟪v', e⟫ = 2 * c - ⟪v, e⟫ := by
    simp only [v', inner_add_left, inner_smul_left, hee, conj_trivial, mul_one]
    ring
  have hw₀_mem : w₀ ∈ {x : E | ⟪x, e⟫ = c} := by
    change ⟪(1 - t) • u + t • v', e⟫ = c
    rw [inner_add_left, inner_smul_left, inner_smul_left, hv'_inner]
    simp only [conj_trivial]
    have hden_ne : (c - ⟪u, e⟫) + (c - ⟪v, e⟫) ≠ 0 := hden_pos.ne'
    dsimp only [t]
    field_simp [hden_ne]
    ring
  have hw₀_eq : dist u w₀ + dist w₀ v = ‖u - v'‖ := by
    rw [dist_eq_norm, dist_eq_norm, ← norm_sub_reflection_eq he c hw₀_mem]
    have h1 : u - w₀ = t • (u - v') := by
      simp only [w₀, sub_smul, one_smul, smul_sub]
      abel
    have h2 : w₀ - v' = (1 - t) • (u - v') := by
      simp only [w₀, sub_smul, one_smul, smul_sub]
      abel
    rw [h1, h2, norm_smul, norm_smul, Real.norm_of_nonneg ht0,
      Real.norm_of_nonneg (sub_nonneg.mpr ht1)]
    ring
  apply le_antisymm
  · rw [← hw₀_eq]
    refine csInf_le ?_ ⟨w₀, hw₀_mem, rfl⟩
    refine ⟨0, ?_⟩
    rintro _ ⟨w, -, rfl⟩
    positivity
  · refine le_csInf ⟨_, ⟨w₀, hw₀_mem, rfl⟩⟩ ?_
    rintro _ ⟨w, hw, rfl⟩
    dsimp only
    rw [dist_eq_norm, dist_eq_norm, ← norm_sub_reflection_eq he c hw]
    simpa [sub_add_sub_cancel] using norm_add_le (u - w) (w - v')

/-- Exact formula for the triangular ratio on an open half-space
$H = \{x \in E \mid \langle x, e \rangle < c\}$ ($\|e\| = 1$) in a real inner product space:
$s_H(u, v) = \|u - v\| / \sqrt{D}$ where
$D = \|u - v\|^2 + 4(c - \langle u, e \rangle)(c - \langle v, e \rangle)$. -/
theorem triangularRatio_halfSpace {e : E} (he : ‖e‖ = 1) (c : ℝ) {u v : E}
    (hu : ⟪u, e⟫ < c) (hv : ⟪v, e⟫ < c) :
    triangularRatio {x : E | ⟪x, e⟫ < c} u v =
      ‖u - v‖ / Real.sqrt (‖u - v‖ ^ 2 + 4 * (c - ⟪u, e⟫) * (c - ⟪v, e⟫)) := by
  rw [triangularRatio_def, dist_eq_norm, sInf_halfSpace_eq he c hu hv]

end InnerProductSpace

/-! ### Complex half-planes -/

section ComplexHalfPlanes

/-- Exact formula for the triangular ratio on the complex upper half-plane
$\mathbb{H} = \{z \in \mathbb{C} \mid \mathrm{Im}\, z > 0\}$:
$s_{\mathbb{H}}(u, v) = \|u - v\| / \|u - \bar{v}\|$. -/
theorem triangularRatio_upperHalfPlane {u v : ℂ} (hu : 0 < u.im) (hv : 0 < v.im) :
    triangularRatio {z : ℂ | 0 < z.im} u v = ‖u - v‖ / ‖u - conj v‖ := by
  have hset : {z : ℂ | 0 < z.im} = {z : ℂ | ⟪z, -Complex.I⟫ < 0} := by
    ext z
    simp [Complex.inner]
  have he : ‖(-Complex.I : ℂ)‖ = 1 := by simp
  have hu' : ⟪u, -Complex.I⟫ < 0 := by simpa [Complex.inner] using hu
  have hv' : ⟪v, -Complex.I⟫ < 0 := by simpa [Complex.inner] using hv
  rw [hset, triangularRatio_halfSpace he 0 hu' hv']
  congr 1
  have hsq : ‖u - conj v‖ ^ 2 =
      ‖u - v‖ ^ 2 + 4 * (0 - ⟪u, -Complex.I⟫) * (0 - ⟪v, -Complex.I⟫) := by
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp [Complex.inner]
    ring
  rw [← hsq, Real.sqrt_sq (norm_nonneg _)]

/-- Exact formula for the triangular ratio on the rotated supporting half-plane
$H_\theta = \{z \in \mathbb{C} \mid \mathrm{Re}(1 - e^{-i\theta} z) > 0\}$ of the open unit
disk:
$$s_{H_\theta}(u, v) = \frac{\|u - v\|}{\|2 - e^{-i\theta} u - e^{i\theta} \bar{v}\|}.$$ -/
theorem triangularRatio_rotatedHalfPlane (θ : ℝ) {u v : ℂ}
    (hu : 0 < (1 - Complex.exp (-Complex.I * θ) * u).re)
    (hv : 0 < (1 - Complex.exp (-Complex.I * θ) * v).re) :
    triangularRatio {z : ℂ | 0 < (1 - Complex.exp (-Complex.I * θ) * z).re} u v =
      ‖u - v‖ / ‖2 - Complex.exp (-Complex.I * θ) * u - Complex.exp (Complex.I * θ) * conj v‖ := by
  set e : ℂ := Complex.exp (Complex.I * θ)
  have he_norm : ‖e‖ = 1 := Complex.norm_exp_I_mul_ofReal θ
  have he_conj : conj e = Complex.exp (-Complex.I * θ) := by
    simp only [e, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul]
  have hinner : ∀ z : ℂ, ⟪z, e⟫ = (Complex.exp (-Complex.I * θ) * z).re := by
    intro z
    rw [real_inner_comm, Complex.inner, he_conj, mul_comm]
  have hset : {z : ℂ | 0 < (1 - Complex.exp (-Complex.I * θ) * z).re} =
      {z : ℂ | ⟪z, e⟫ < 1} := by
    ext z
    simp [hinner, sub_pos]
  have hu' : ⟪u, e⟫ < 1 := by
    rw [hinner]
    simpa [sub_pos] using hu
  have hv' : ⟪v, e⟫ < 1 := by
    rw [hinner]
    simpa [sub_pos] using hv
  rw [hset, triangularRatio_halfSpace he_norm 1 hu' hv']
  congr 1
  set v' : ℂ := v + (2 * (1 - ⟪v, e⟫)) • e
  have hmul_e : Complex.exp (-Complex.I * θ) * e = 1 := by
    rw [← Complex.exp_add]
    simp
  have hrefl : ‖u - v'‖ =
      ‖2 - Complex.exp (-Complex.I * θ) * u - Complex.exp (Complex.I * θ) * conj v‖ := by
    have hmul_norm : ‖Complex.exp (-Complex.I * θ)‖ = 1 := by
      rw [← he_conj, Complex.norm_conj, he_norm]
    have hkey : Complex.exp (-Complex.I * θ) * (v' - u) =
        2 - Complex.exp (-Complex.I * θ) * u - Complex.exp (Complex.I * θ) * conj v := by
      have hre_two : ((2 * (1 - ⟪v, e⟫) : ℝ) : ℂ) =
          2 - (Complex.exp (-Complex.I * θ) * v + conj (Complex.exp (-Complex.I * θ) * v)) := by
        rw [hinner v, Complex.add_conj]
        push_cast
        ring
      have hconj_prod : conj (Complex.exp (-Complex.I * θ) * v) =
          Complex.exp (Complex.I * θ) * conj v := by
        rw [map_mul, ← he_conj, starRingEnd_self_apply]
      calc Complex.exp (-Complex.I * θ) * (v' - u)
          = Complex.exp (-Complex.I * θ) * v +
              ((2 * (1 - ⟪v, e⟫) : ℝ) : ℂ) * (Complex.exp (-Complex.I * θ) * e) -
              Complex.exp (-Complex.I * θ) * u := by
            simp only [v', Complex.real_smul]
            ring
        _ = Complex.exp (-Complex.I * θ) * v +
              (2 - (Complex.exp (-Complex.I * θ) * v + Complex.exp (Complex.I * θ) * conj v)) * 1 -
              Complex.exp (-Complex.I * θ) * u := by
            rw [hre_two, hconj_prod, hmul_e]
        _ = 2 - Complex.exp (-Complex.I * θ) * u - Complex.exp (Complex.I * θ) * conj v := by
            ring
    calc ‖u - v'‖ = ‖v' - u‖ := norm_sub_rev u v'
      _ = ‖Complex.exp (-Complex.I * θ)‖ * ‖v' - u‖ := by rw [hmul_norm, one_mul]
      _ = ‖Complex.exp (-Complex.I * θ) * (v' - u)‖ := (norm_mul _ _).symm
      _ = ‖2 - Complex.exp (-Complex.I * θ) * u - Complex.exp (Complex.I * θ) * conj v‖ := by
        rw [hkey]
  rw [← norm_sub_reflection_sq he_norm 1 u v, Real.sqrt_sq (norm_nonneg _), hrefl]

end ComplexHalfPlanes

/-! ### Unit ball supporting half-space representation -/

section UnitBall

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma ball_subset_halfSpace {e : E} (he : ‖e‖ = 1) :
    ball (0 : E) 1 ⊆ {x : E | ⟪x, e⟫ < 1} := by
  intro x hx
  rw [mem_ball_zero_iff] at hx
  calc ⟪x, e⟫ ≤ |⟪x, e⟫| := le_abs_self _
    _ ≤ ‖x‖ * ‖e‖ := abs_real_inner_le_norm x e
    _ = ‖x‖ := by rw [he, mul_one]
    _ < 1 := hx

private lemma triangularRatio_halfSpace_le_ball {e : E} (he : ‖e‖ = 1)
    {u v : E} (hu : u ∈ ball (0 : E) 1) :
    triangularRatio {x : E | ⟪x, e⟫ < 1} u v ≤ triangularRatio (ball (0 : E) 1) u v := by
  have hopenH : IsOpen {x : E | ⟪x, e⟫ < 1} :=
    isOpen_lt (continuous_id.inner continuous_const) continuous_const
  have hbdH : (frontier {x : E | ⟪x, e⟫ < 1}).Nonempty := by
    rw [frontier_halfSpace_inner_lt he 1]
    exact ⟨e, by change ⟪e, e⟫ = 1; rw [real_inner_self_eq_norm_sq, he, one_pow]⟩
  exact triangularRatio_anti_of_subset isOpen_ball hopenH (ball_subset_halfSpace he) hbdH hu

private lemma hasDerivAt_dist_circle {a w t : E} (haw : w ≠ a) :
    HasDerivAt (fun s : ℝ ↦ ‖(Real.cos s • w + Real.sin s • t) - a‖)
      (⟪w - a, t⟫ / ‖w - a‖) 0 := by
  let γ : ℝ → E := fun s ↦ (Real.cos s • w + Real.sin s • t) - a
  have hγ : HasDerivAt γ t 0 := by
    have hcos : HasDerivAt (fun s : ℝ ↦ Real.cos s • w) ((0 : ℝ) • w) 0 := by
      simpa using (Real.hasDerivAt_cos 0).smul_const w
    have hsin : HasDerivAt (fun s : ℝ ↦ Real.sin s • t) ((1 : ℝ) • t) 0 := by
      simpa using (Real.hasDerivAt_sin 0).smul_const t
    have hsum : HasDerivAt (fun s : ℝ ↦ Real.cos s • w + Real.sin s • t)
        ((0 : ℝ) • w + (1 : ℝ) • t) 0 := hcos.add hsin
    simpa [γ] using hsum.sub_const a
  have hγ0 : γ 0 = w - a := by simp [γ]
  have hne : γ 0 ≠ 0 := by
    rw [hγ0]
    exact sub_ne_zero.mpr haw
  have hnorm_sq : HasDerivAt (fun s : ℝ ↦ ‖γ s‖ ^ 2) (2 * ⟪w - a, t⟫) 0 := by
    have h := hγ.inner ℝ hγ
    simp only [hγ0, real_inner_comm t (w - a)] at h
    have heq : (fun s : ℝ ↦ ⟪γ s, γ s⟫) = (fun s : ℝ ↦ ‖γ s‖ ^ 2) := by
      funext s
      exact real_inner_self_eq_norm_sq (γ s)
    rw [heq] at h
    simpa [two_mul, real_inner_comm] using h
  have hpos : 0 < ‖γ 0‖ ^ 2 := by positivity
  have hsqrt := (Real.hasDerivAt_sqrt hpos.ne').comp 0 hnorm_sq
  have hfun : ((fun x ↦ Real.sqrt x) ∘ fun s ↦ ‖γ s‖ ^ 2) = fun s ↦ ‖γ s‖ := by
    funext s
    exact Real.sqrt_sq (norm_nonneg _)
  rw [hfun, hγ0, Real.sqrt_sq (norm_nonneg _)] at hsqrt
  have hderiv : 1 / (2 * ‖w - a‖) * (2 * ⟪w - a, t⟫) = ⟪w - a, t⟫ / ‖w - a‖ := by
    field_simp
  rwa [hderiv] at hsqrt

private lemma norm_sub_ge_linear {a w₀ x : E} (hne : w₀ ≠ a) :
    ‖w₀ - a‖ + ⟪w₀ - a, x - w₀⟫ / ‖w₀ - a‖ ≤ ‖x - a‖ := by
  have hpos : 0 < ‖w₀ - a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  rw [← mul_le_mul_iff_right₀ hpos]
  have h1 : ‖w₀ - a‖ * (‖w₀ - a‖ + ⟪w₀ - a, x - w₀⟫ / ‖w₀ - a‖) =
      ⟪w₀ - a, x - a⟫ := by
    field_simp [hpos.ne']
    rw [← real_inner_self_eq_norm_sq, ← inner_add_right]
    congr 1
    abel
  rw [h1]
  calc ⟪w₀ - a, x - a⟫ ≤ |⟪w₀ - a, x - a⟫| := le_abs_self _
    _ ≤ ‖w₀ - a‖ * ‖x - a‖ := abs_real_inner_le_norm _ _

private lemma min_on_sphere_implies_min_on_tangent {u v w₀ : E}
    (hu : u ∈ ball (0 : E) 1) (hv : v ∈ ball (0 : E) 1) (hw₀ : w₀ ∈ sphere (0 : E) 1)
    (hmin : ∀ w ∈ sphere (0 : E) 1, dist u w₀ + dist w₀ v ≤ dist u w + dist w v) :
    ∀ x : E, ⟪x, w₀⟫ = 1 → dist u w₀ + dist w₀ v ≤ dist u x + dist x v := by
  rw [mem_sphere_zero_iff_norm] at hw₀
  rw [mem_ball_zero_iff] at hu hv
  have hwu : w₀ ≠ u := fun h ↦ by linarith [h ▸ hw₀]
  have hwv : w₀ ≠ v := fun h ↦ by linarith [h ▸ hw₀]
  have horth : ∀ t : E, ⟪t, w₀⟫ = 0 →
      ⟪w₀ - u, t⟫ / ‖w₀ - u‖ + ⟪w₀ - v, t⟫ / ‖w₀ - v‖ = 0 := by
    intro t ht
    by_cases ht0 : t = 0
    · simp [ht0]
    · set e : E := ‖t‖⁻¹ • t
      have he_norm : ‖e‖ = 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg t)),
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr ht0)]
      have he_orth : ⟪w₀, e⟫ = 0 := by
        rw [real_inner_comm]
        simp [e, inner_smul_left, ht]
      let g : ℝ → ℝ := fun s ↦
        ‖(Real.cos s • w₀ + Real.sin s • e) - u‖ + ‖(Real.cos s • w₀ + Real.sin s • e) - v‖
      have hg_min : IsLocalMin g 0 := by
        refine Filter.Eventually.of_forall fun s ↦ ?_
        have hmem : Real.cos s • w₀ + Real.sin s • e ∈ sphere (0 : E) 1 := by
          rw [mem_sphere_zero_iff_norm]
          have hsq : ‖Real.cos s • w₀ + Real.sin s • e‖ ^ 2 = 1 := by
            rw [norm_add_sq_real, norm_smul, norm_smul, hw₀, he_norm, mul_one, mul_one,
              Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, inner_smul_left,
              inner_smul_right, he_orth]
            simp [Real.cos_sq_add_sin_sq]
          nlinarith [norm_nonneg (Real.cos s • w₀ + Real.sin s • e)]
        have hle := hmin _ hmem
        simpa [g, dist_eq_norm, norm_sub_rev u] using hle
      have hderiv : HasDerivAt g (⟪w₀ - u, e⟫ / ‖w₀ - u‖ + ⟪w₀ - v, e⟫ / ‖w₀ - v‖) 0 :=
        (hasDerivAt_dist_circle (t := e) hwu).add (hasDerivAt_dist_circle (t := e) hwv)
      have hzero : ⟪w₀ - u, e⟫ / ‖w₀ - u‖ + ⟪w₀ - v, e⟫ / ‖w₀ - v‖ = 0 := by
        rw [← hderiv.deriv]
        exact IsLocalMin.deriv_eq_zero hg_min
      have ht_eq : t = ‖t‖ • e := by
        simp [e, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr ht0)]
      have htu : ⟪w₀ - u, t⟫ = ‖t‖ * ⟪w₀ - u, e⟫ := by
        conv_lhs => rw [ht_eq]
        rw [inner_smul_right]
      have htv : ⟪w₀ - v, t⟫ = ‖t‖ * ⟪w₀ - v, e⟫ := by
        conv_lhs => rw [ht_eq]
        rw [inner_smul_right]
      rw [htu, htv]
      calc ‖t‖ * ⟪w₀ - u, e⟫ / ‖w₀ - u‖ + ‖t‖ * ⟪w₀ - v, e⟫ / ‖w₀ - v‖
          = ‖t‖ * (⟪w₀ - u, e⟫ / ‖w₀ - u‖ + ⟪w₀ - v, e⟫ / ‖w₀ - v‖) := by ring
        _ = 0 := by rw [hzero, mul_zero]
  intro x hx
  have hxw : ⟪x - w₀, w₀⟫ = 0 := by
    rw [inner_sub_left, hx, real_inner_self_eq_norm_sq, hw₀, one_pow, sub_self]
  have h1 := norm_sub_ge_linear (x := x) hwu
  have h2 := norm_sub_ge_linear (x := x) hwv
  have h0 := horth (x - w₀) hxw
  rw [dist_eq_norm, dist_eq_norm, dist_eq_norm, dist_eq_norm, norm_sub_rev u w₀, norm_sub_rev u x]
  linarith

/-- In a proper nontrivial real inner product space, the triangular ratio on the open unit ball
$B(0, 1)$ is achieved by some supporting half-space $\{x \in E \mid \langle x, e \rangle < 1\}$
with $\|e\| = 1$. -/
theorem exists_mem_sphere_triangularRatio_ball_eq_halfSpace [Nontrivial E] [ProperSpace E]
    {u v : E} (hu : u ∈ ball (0 : E) 1) (hv : v ∈ ball (0 : E) 1) :
    ∃ e ∈ sphere (0 : E) 1,
      triangularRatio (ball (0 : E) 1) u v = triangularRatio {x : E | ⟪x, e⟫ < 1} u v := by
  have hfr : frontier (ball (0 : E) 1) = sphere (0 : E) 1 := frontier_ball 0 one_ne_zero
  have hbd : (frontier (ball (0 : E) 1)).Nonempty := by
    rw [hfr]
    exact NormedSpace.sphere_nonempty.mpr zero_le_one
  obtain ⟨w₀, hw₀_fr, hw₀_inf, hw₀_pos, -⟩ :=
    exists_mem_frontier_triangularRatio_eq isOpen_ball hbd hu
  have hw₀_sp : w₀ ∈ sphere (0 : E) 1 := hfr ▸ hw₀_fr
  refine ⟨w₀, hw₀_sp, ?_⟩
  by_cases huv : u = v
  · subst huv
    simp
  · have hmin_sp : ∀ w ∈ sphere (0 : E) 1, dist u w₀ + dist w₀ v ≤ dist u w + dist w v := by
      intro w hw
      rw [hw₀_inf]
      exact csInf_le (bddBelow_dist_add_image (ball (0 : E) 1) u v) ⟨w, hfr.symm ▸ hw, rfl⟩
    have hmin_tan := min_on_sphere_implies_min_on_tangent hu hv hw₀_sp hmin_sp
    have hw₀_norm : ‖w₀‖ = 1 := mem_sphere_zero_iff_norm.mp hw₀_sp
    have hbdH : (frontier {x : E | ⟪x, w₀⟫ < 1}).Nonempty := by
      rw [frontier_halfSpace_inner_lt hw₀_norm 1]
      exact ⟨w₀, by change ⟪w₀, w₀⟫ = 1; rw [real_inner_self_eq_norm_sq, hw₀_norm, one_pow]⟩
    have hle1 :
        triangularRatio {x : E | ⟪x, w₀⟫ < 1} u v ≤ triangularRatio (ball (0 : E) 1) u v :=
      triangularRatio_halfSpace_le_ball hw₀_norm hu
    have hle2 :
        triangularRatio (ball (0 : E) 1) u v ≤ triangularRatio {x : E | ⟪x, w₀⟫ < 1} u v := by
      rw [triangularRatio_def, triangularRatio_def, ← hw₀_inf]
      have hinfH_le : sInf ((fun w ↦ dist u w + dist w v) '' frontier {x : E | ⟪x, w₀⟫ < 1}) ≤
          dist u w₀ + dist w₀ v := by
        refine csInf_le (bddBelow_dist_add_image _ u v) ⟨w₀, ?_, rfl⟩
        rw [frontier_halfSpace_inner_lt hw₀_norm 1, mem_ofPred_eq, real_inner_self_eq_norm_sq,
          hw₀_norm, one_pow]
      have hinfH_pos : 0 < sInf ((fun w ↦ dist u w + dist w v) ''
          frontier {x : E | ⟪x, w₀⟫ < 1}) := by
        refine lt_of_lt_of_le hw₀_pos ?_
        refine le_csInf (hbdH.image _) ?_
        rintro _ ⟨x, hx, rfl⟩
        rw [frontier_halfSpace_inner_lt hw₀_norm 1] at hx
        exact hmin_tan x hx
      exact div_le_div_of_nonneg_left dist_nonneg hinfH_pos hinfH_le
    exact le_antisymm hle2 hle1

private lemma convex_comb_sqrt_le {α a b : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    α * Real.sqrt a + (1 - α) * Real.sqrt b ≤ Real.sqrt (α * a + (1 - α) * b) := by
  have h1 : 0 ≤ α * Real.sqrt a + (1 - α) * Real.sqrt b := by positivity
  have h2 : 0 ≤ α * a + (1 - α) * b := by nlinarith
  have hsq : (α * Real.sqrt a + (1 - α) * Real.sqrt b) ^ 2 ≤ α * a + (1 - α) * b := by
    have ha_sq : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha
    have hb_sq : Real.sqrt b ^ 2 = b := Real.sq_sqrt hb
    have hdiff : α * a + (1 - α) * b - (α * Real.sqrt a + (1 - α) * Real.sqrt b) ^ 2 =
        α * (1 - α) * (Real.sqrt a - Real.sqrt b) ^ 2 := by
      nlinarith [ha_sq, hb_sq]
    have hnn : 0 ≤ α * (1 - α) * (Real.sqrt a - Real.sqrt b) ^ 2 := by
      have : 0 ≤ 1 - α := by linarith
      positivity
    linarith
  calc α * Real.sqrt a + (1 - α) * Real.sqrt b
      = Real.sqrt ((α * Real.sqrt a + (1 - α) * Real.sqrt b) ^ 2) := (Real.sqrt_sq h1).symm
    _ ≤ Real.sqrt (α * a + (1 - α) * b) := Real.sqrt_le_sqrt hsq

private lemma triangularRatio_ball_le_iSup_twoDim [Nontrivial E]
    {u v : E} (hu : u ∈ ball (0 : E) 1) (hv : v ∈ ball (0 : E) 1) :
    triangularRatio (ball (0 : E) 1) u v ≤
      ⨆ e : sphere (0 : E) 1, triangularRatio {x : E | ⟪x, (e : E)⟫ < 1} u v := by
  have hbdd : BddAbove (range fun e : sphere (0 : E) 1 ↦
      triangularRatio {x : E | ⟪x, (e : E)⟫ < 1} u v) := by
    refine ⟨triangularRatio (ball (0 : E) 1) u v, ?_⟩
    rintro _ ⟨e, rfl⟩
    exact triangularRatio_halfSpace_le_ball (mem_sphere_zero_iff_norm.mp e.property) hu
  obtain ⟨e₀, he₀⟩ := NormedSpace.sphere_nonempty (x := (0 : E)) (r := (1 : ℝ)) |>.mpr zero_le_one
  set S : Submodule ℝ E := Submodule.span ℝ ({u, v, e₀} : Set E)
  have : FiniteDimensional ℝ S := FiniteDimensional.span_of_finite ℝ (by simp)
  have : ProperSpace S := FiniteDimensional.proper ℝ S
  have : CompleteSpace S := FiniteDimensional.completeSpace ℝ S
  have : Nontrivial S := by
    refine ⟨⟨e₀, Submodule.subset_span (by simp)⟩, 0, ?_⟩
    intro h
    have h0 : e₀ = 0 := congrArg Subtype.val h
    rw [mem_sphere_zero_iff_norm, h0, norm_zero] at he₀
    exact zero_ne_one he₀
  let uS : S := ⟨u, Submodule.subset_span (by simp)⟩
  let vS : S := ⟨v, Submodule.subset_span (by simp)⟩
  let e₀S : S := ⟨e₀, Submodule.subset_span (by simp)⟩
  have huS : uS ∈ ball (0 : S) 1 := by
    simpa [mem_ball_zero_iff, uS] using hu
  have hvS : vS ∈ ball (0 : S) 1 := by
    simpa [mem_ball_zero_iff, vS] using hv
  obtain ⟨eS, heS_sp, heS_eq⟩ := exists_mem_sphere_triangularRatio_ball_eq_halfSpace huS hvS
  have heS_norm : ‖(eS : E)‖ = 1 := by
    simpa [mem_sphere_zero_iff_norm] using heS_sp
  have hhalf_eq : triangularRatio {x : S | ⟪x, eS⟫ < 1} uS vS =
      triangularRatio {x : E | ⟪x, (eS : E)⟫ < 1} u v := by
    have huH : ⟪u, (eS : E)⟫ < 1 := ball_subset_halfSpace heS_norm hu
    have hvH : ⟪v, (eS : E)⟫ < 1 := ball_subset_halfSpace heS_norm hv
    have huHS : ⟪uS, eS⟫ < 1 := huH
    have hvHS : ⟪vS, eS⟫ < 1 := hvH
    rw [triangularRatio_halfSpace (mem_sphere_zero_iff_norm.mp heS_sp) 1 huHS hvHS,
      triangularRatio_halfSpace heS_norm 1 huH hvH]
    rfl
  have hball_le :
      triangularRatio (ball (0 : E) 1) u v ≤ triangularRatio (ball (0 : S) 1) uS vS := by
    by_cases huv : u = v
    · subst huv
      simp [uS, vS]
    · rw [triangularRatio_def, triangularRatio_def]
      have hdist : dist u v = dist uS vS := rfl
      rw [hdist]
      have hfrE : frontier (ball (0 : E) 1) = sphere (0 : E) 1 := frontier_ball 0 one_ne_zero
      have hfrS : frontier (ball (0 : S) 1) = sphere (0 : S) 1 := frontier_ball 0 one_ne_zero
      have hbdE : (frontier (ball (0 : E) 1)).Nonempty := by
        rw [hfrE]
        exact ⟨e₀, he₀⟩
      have hbdS : (frontier (ball (0 : S) 1)).Nonempty := by
        rw [hfrS]
        exact ⟨eS, heS_sp⟩
      have hinfS_pos : 0 < sInf ((fun w ↦ dist uS w + dist w vS) '' frontier (ball (0 : S) 1)) :=
        (dist_pos.mpr fun h ↦ huv (congrArg Subtype.val h)).trans_le
          (dist_le_sInf_frontier hbdS uS vS)
      have hinfE_ge :
          sInf ((fun w ↦ dist uS w + dist w vS) '' frontier (ball (0 : S) 1)) ≤
            sInf ((fun w ↦ dist u w + dist w v) '' frontier (ball (0 : E) 1)) := by
        classical
        refine le_csInf (hbdE.image _) ?_
        rintro _ ⟨w, hw, rfl⟩
        have hw_norm : ‖w‖ = 1 := mem_sphere_zero_iff_norm.mp (hfrE ▸ hw)
        let wS : S := S.orthogonalProjectionOnto w
        have hwS_le : ‖(wS : E)‖ ≤ 1 := by
          calc ‖(wS : E)‖ = ‖wS‖ := rfl
            _ ≤ ‖w‖ := S.norm_orthogonalProjectionOnto_apply_le w
            _ = 1 := hw_norm
        have hproj_inner : ∀ x : S, ⟪(x : E), w⟫ = ⟪x, wS⟫ := fun x ↦ by
          have horth : ⟪w - S.starProjection w, (x : E)⟫ = 0 :=
            S.starProjection_inner_eq_zero w x.val x.property
          rw [inner_sub_left, sub_eq_zero] at horth
          have hcoe : (wS : E) = S.starProjection w := S.coe_orthogonalProjectionOnto_apply w
          change ⟪(x : E), w⟫ = ⟪(x : E), (wS : E)⟫
          rw [hcoe, real_inner_comm w (x : E), real_inner_comm (S.starProjection w) (x : E)]
          exact horth
        let e₁ : S := if (wS : E) = 0 then e₀S else ‖(wS : E)‖⁻¹ • wS
        have he₁_norm : ‖e₁‖ = 1 := by
          by_cases h0 : (wS : E) = 0
          · simp only [e₁, ite_eq_left, h0]
            simpa [e₀S, mem_sphere_zero_iff_norm] using he₀
          · have he₁_eq : e₁ = ‖(wS : E)‖⁻¹ • wS := by simp [e₁, h0]
            rw [he₁_eq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
            exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr h0)
        have he₁_mem : e₁ ∈ frontier (ball (0 : S) 1) := by
          rw [hfrS, mem_sphere_zero_iff_norm]
          exact he₁_norm
        have hne₁_mem : -e₁ ∈ frontier (ball (0 : S) 1) := by
          rw [hfrS, mem_sphere_zero_iff_norm, norm_neg]
          exact he₁_norm
        let α : ℝ := (1 + ‖(wS : E)‖) / 2
        have hα0 : 0 ≤ α := by positivity
        have hα1 : α ≤ 1 := by dsimp [α]; linarith
        have hwS_comb : (wS : E) = α • (e₁ : E) + (1 - α) • (-(e₁ : E)) := by
          have hcoeff : α - (1 - α) = ‖(wS : E)‖ := by dsimp [α]; ring
          have hcomb : α • (e₁ : E) + (1 - α) • (-(e₁ : E)) = ‖(wS : E)‖ • (e₁ : E) := by
            rw [smul_neg, ← sub_eq_add_neg, ← sub_smul, hcoeff]
          rw [hcomb]
          by_cases h0 : (wS : E) = 0
          · rw [h0, norm_zero, zero_smul]
          · have he₁_eq : e₁ = ‖(wS : E)‖⁻¹ • wS := by simp [e₁, h0]
            rw [he₁_eq, Submodule.coe_smul_of_tower, smul_smul,
              mul_inv_cancel₀ (norm_ne_zero_iff.mpr h0), one_smul]
        have hdist_conv : ∀ x : S,
            α * dist x e₁ + (1 - α) * dist x (-e₁) ≤ dist (x : E) w := fun x ↦ by
          have hx_sq : ‖(x : E) - w‖ ^ 2 = 1 + ‖(x : E)‖ ^ 2 - 2 * ⟪x, wS⟫ := by
            rw [norm_sub_sq_real, hw_norm, hproj_inner x]
            ring
          have hxp_sq : ‖(x : E) - (e₁ : E)‖ ^ 2 = 1 + ‖(x : E)‖ ^ 2 - 2 * ⟪x, e₁⟫ := by
            rw [norm_sub_sq_real, show ‖(e₁ : E)‖ = 1 from he₁_norm]
            change ‖(x : E)‖ ^ 2 - 2 * ⟪x, e₁⟫ + 1 ^ 2 = _
            ring
          have hxm_sq : ‖(x : E) - (-(e₁ : E))‖ ^ 2 = 1 + ‖(x : E)‖ ^ 2 + 2 * ⟪x, e₁⟫ := by
            rw [norm_sub_sq_real, norm_neg, show ‖(e₁ : E)‖ = 1 from he₁_norm, inner_neg_right]
            change ‖(x : E)‖ ^ 2 - 2 * -⟪x, e₁⟫ + 1 ^ 2 = _
            ring
          have hinner_comb : ⟪x, wS⟫ = α * ⟪x, e₁⟫ + (1 - α) * (-⟪x, e₁⟫) := by
            change ⟪(x : E), (wS : E)⟫ = _
            rw [hwS_comb, inner_add_right, inner_smul_right, inner_smul_right, inner_neg_right]
            rfl
          have hcomb_sq : α * ‖(x : E) - (e₁ : E)‖ ^ 2 + (1 - α) * ‖(x : E) - (-(e₁ : E))‖ ^ 2 =
              ‖(x : E) - w‖ ^ 2 := by
            rw [hx_sq, hxp_sq, hxm_sq, hinner_comb]
            ring
          have hle := convex_comb_sqrt_le hα0 hα1 (sq_nonneg ‖(x : E) - (e₁ : E)‖)
            (sq_nonneg ‖(x : E) - (-(e₁ : E))‖)
          rw [hcomb_sq, Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _),
            Real.sqrt_sq (norm_nonneg _)] at hle
          simpa [dist_eq_norm] using hle
        have h1 := hdist_conv uS
        have h2 := hdist_conv vS
        have hle_pos : sInf ((fun z ↦ dist uS z + dist z vS) '' frontier (ball (0 : S) 1)) ≤
            dist uS e₁ + dist e₁ vS :=
          csInf_le (bddBelow_dist_add_image _ uS vS) ⟨e₁, he₁_mem, rfl⟩
        have hle_neg : sInf ((fun z ↦ dist uS z + dist z vS) '' frontier (ball (0 : S) 1)) ≤
            dist uS (-e₁) + dist (-e₁) vS :=
          csInf_le (bddBelow_dist_add_image _ uS vS) ⟨-e₁, hne₁_mem, rfl⟩
        rw [dist_comm e₁ vS] at hle_pos
        rw [dist_comm (-e₁) vS] at hle_neg
        dsimp only
        rw [dist_comm w v]
        nlinarith
      exact div_le_div_of_nonneg_left dist_nonneg hinfS_pos hinfE_ge
  have hmemE : (eS : E) ∈ sphere (0 : E) 1 := by
    rw [mem_sphere_zero_iff_norm]
    exact heS_norm
  calc triangularRatio (ball (0 : E) 1) u v
      ≤ triangularRatio (ball (0 : S) 1) uS vS := hball_le
    _ = triangularRatio {x : S | ⟪x, eS⟫ < 1} uS vS := heS_eq
    _ = triangularRatio {x : E | ⟪x, (eS : E)⟫ < 1} u v := hhalf_eq
    _ ≤ ⨆ e : sphere (0 : E) 1, triangularRatio {x : E | ⟪x, (e : E)⟫ < 1} u v :=
      le_ciSup hbdd ⟨(eS : E), hmemE⟩

/-- In any nontrivial real inner product space, the triangular ratio on the open unit ball
$B(0, 1)$ equals the supremum of the triangular ratios over all supporting half-spaces
$\{x \in E \mid \langle x, e \rangle < 1\}$ ($\|e\| = 1$). -/
theorem triangularRatio_ball_zero_one_eq_iSup_halfSpace [Nontrivial E]
    {u v : E} (hu : u ∈ ball (0 : E) 1) (hv : v ∈ ball (0 : E) 1) :
    triangularRatio (ball (0 : E) 1) u v =
      ⨆ e : sphere (0 : E) 1, triangularRatio {x : E | ⟪x, (e : E)⟫ < 1} u v := by
  have : Nonempty (sphere (0 : E) 1) :=
    (NormedSpace.sphere_nonempty.mpr zero_le_one).to_subtype
  apply le_antisymm
  · exact triangularRatio_ball_le_iSup_twoDim hu hv
  · refine ciSup_le fun e ↦ ?_
    exact triangularRatio_halfSpace_le_ball (mem_sphere_zero_iff_norm.mp e.property) hu

end UnitBall

/-! ### Real-axis exact formula on the complex unit disk and concrete witnesses -/

section ComplexUnitDisk

/-- Exact formula for the triangular ratio of two real points $x, y \in (-1, 1)$ in the open
complex unit disk:
$$s_{\mathbb{D}}(x, y) = \frac{|x - y|}{2 - |x + y|}.$$ -/
theorem triangularRatio_ball_complex_ofReal {x y : ℝ} (hx : |x| < 1) (hy : |y| < 1) :
    triangularRatio (ball (0 : ℂ) 1) (x : ℂ) (y : ℂ) = |x - y| / (2 - |x + y|) := by
  rw [triangularRatio_def]
  have hdist : dist (x : ℂ) (y : ℂ) = |x - y| := by
    rw [Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  rw [hdist]
  congr 1
  have hfr : frontier (ball (0 : ℂ) 1) = sphere (0 : ℂ) 1 := frontier_ball 0 one_ne_zero
  rw [hfr]
  have hbound : ∀ w ∈ sphere (0 : ℂ) 1, 2 - |x + y| ≤ dist (x : ℂ) w + dist w (y : ℂ) := by
    intro w hw
    rw [mem_sphere_zero_iff_norm] at hw
    have hre_le : |w.re| ≤ 1 := by
      simpa [hw] using Complex.abs_re_le_norm w
    have hre_sq : w.re ^ 2 ≤ 1 := by
      nlinarith [sq_abs w.re, abs_nonneg w.re]
    have hlower : ∀ r : ℝ, |r| < 1 → 1 - r * w.re ≤ ‖(r : ℂ) - w‖ := by
      intro r hr
      have hpos : 0 ≤ 1 - r * w.re := by
        have hmul : r * w.re ≤ |r * w.re| := le_abs_self _
        rw [abs_mul] at hmul
        nlinarith [abs_nonneg r, abs_nonneg w.re]
      have hsq : (1 - r * w.re) ^ 2 ≤ ‖(r : ℂ) - w‖ ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        have hw_sq : w.re * w.re + w.im * w.im = 1 := by
          have := Complex.sq_norm w
          rw [hw, one_pow, Complex.normSq_apply] at this
          exact this.symm
        simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im,
          zero_sub, neg_mul, mul_neg, neg_neg]
        nlinarith [sq_nonneg r]
      nlinarith [norm_nonneg ((r : ℂ) - w)]
    have h1 := hlower x hx
    have h2 := hlower y hy
    rw [dist_eq_norm, dist_eq_norm, norm_sub_rev w (y : ℂ)]
    have hprod : (x + y) * w.re ≤ |x + y| := by
      calc (x + y) * w.re ≤ |(x + y) * w.re| := le_abs_self _
        _ = |x + y| * |w.re| := abs_mul _ _
        _ ≤ |x + y| * 1 := by gcongr
        _ = |x + y| := mul_one _
    linarith
  have hach : ∃ w ∈ sphere (0 : ℂ) 1, dist (x : ℂ) w + dist w (y : ℂ) = 2 - |x + y| := by
    rcases le_total 0 (x + y) with hpos | hneg
    · refine ⟨(1 : ℂ), by simp, ?_⟩
      rw [abs_of_nonneg hpos, dist_eq_norm, dist_eq_norm, norm_sub_rev (1 : ℂ) (y : ℂ)]
      have h1 : ‖(x : ℂ) - 1‖ = 1 - x := by
        rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
          abs_sub_comm, abs_of_nonneg (by linarith [(abs_lt.mp hx).2])]
      have h2 : ‖(y : ℂ) - 1‖ = 1 - y := by
        rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
          abs_sub_comm, abs_of_nonneg (by linarith [(abs_lt.mp hy).2])]
      rw [h1, h2]
      ring
    · refine ⟨(-1 : ℂ), by simp, ?_⟩
      rw [abs_of_nonpos hneg, dist_eq_norm, dist_eq_norm, norm_sub_rev (-1 : ℂ) (y : ℂ)]
      have h1 : ‖(x : ℂ) - (-1)‖ = 1 + x := by
        have : (x : ℂ) - (-1) = ((x + 1 : ℝ) : ℂ) := by push_cast; ring
        rw [this, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (by linarith [(abs_lt.mp hx).1])]
        ring
      have h2 : ‖(y : ℂ) - (-1)‖ = 1 + y := by
        have : (y : ℂ) - (-1) = ((y + 1 : ℝ) : ℂ) := by push_cast; ring
        rw [this, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (by linarith [(abs_lt.mp hy).1])]
        ring
      rw [h1, h2]
      ring
  obtain ⟨w₀, hw₀, hw₀_eq⟩ := hach
  apply le_antisymm
  · rw [← hw₀_eq]
    refine csInf_le ?_ ⟨w₀, hw₀, rfl⟩
    refine ⟨0, ?_⟩
    rintro _ ⟨w, -, rfl⟩
    positivity
  · refine le_csInf ⟨_, ⟨w₀, hw₀, rfl⟩⟩ ?_
    rintro _ ⟨w, hw, rfl⟩
    exact hbound w hw

/-- Concrete non-degenerate witness on the open complex unit disk:
$s_{\mathbb{D}}(\tfrac{1}{2}, 0) = \tfrac{1}{3}$. -/
theorem triangularRatio_ball_complex_half_zero :
    triangularRatio (ball (0 : ℂ) 1) (1 / 2 : ℂ) (0 : ℂ) = 1 / 3 := by
  have h := triangularRatio_ball_complex_ofReal (x := (1 / 2 : ℝ)) (y := (0 : ℝ))
    (by norm_num) (by norm_num)
  norm_num at h
  simpa using h

/-- Concrete non-degenerate witness on the complex upper half-plane:
$s_{\mathbb{H}}(i, 2i) = \tfrac{1}{3}$. -/
theorem triangularRatio_upperHalfPlane_I_two_I :
    triangularRatio {z : ℂ | 0 < z.im} Complex.I (2 * Complex.I) = 1 / 3 := by
  rw [triangularRatio_upperHalfPlane (by simp) (by simp)]
  have h1 : Complex.I - 2 * Complex.I = -Complex.I := by ring
  have h2 : Complex.I - conj (2 * Complex.I) = (3 : ℝ) * Complex.I := by
    simp only [map_mul, Complex.conj_ofNat, Complex.conj_I]
    push_cast
    ring
  rw [h1, h2, norm_neg, Complex.norm_I, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
    Real.norm_of_nonneg (by norm_num)]

end ComplexUnitDisk

end Metric
