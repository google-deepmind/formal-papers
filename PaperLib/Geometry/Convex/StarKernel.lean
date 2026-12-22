module

public import PaperLib.Geometry.Convex.SupportFunction
public import Mathlib.Analysis.Convex.Star
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Star Kernels, Star-Convexity, Scaling Hulls, and Hausdorff Dilation Distance

This module develops the reusable geometric theory of star kernels of subsets of real vector spaces,
radial scaling hulls of compact sets containing the origin in their interior, volume scaling of
dilated sets under additive Haar measure, and the exact Hausdorff dilation distance between a
compact convex set and its positive homothets:

- **Star kernel (`Convex.starKernel`)**: for any subset $S$ of a real vector space $E$,
  $\mathrm{ker}(S) = \{ x \in E \mid \mathrm{StarConvex}\;\mathbb{R}\;x\;S \}$. For nonempty $S$,
  $\mathrm{ker}(S) \subseteq S$; $\mathrm{ker}(S)$ is always convex (`Convex.convex_starKernel`),
  satisfies $\mathrm{ker}(S) = S$ when $S$ is convex and nonempty (`Convex.starKernel_eq_self`),
  preserves intersection and union inclusions
  $\mathrm{ker}(A) \cap \mathrm{ker}(B) \subseteq \mathrm{ker}(A \cap B)$ and
  $\mathrm{ker}(A) \cap \mathrm{ker}(B) \subseteq \mathrm{ker}(A \cup B)$
  (`Convex.starKernel_inter_subset`, `Convex.starKernel_union_subset`), is equivariant under
  translations and nonzero dilations (`Convex.starKernel_vadd`, `Convex.starKernel_smul`), and is
  closed whenever $S$ is closed (`Convex.isClosed_starKernel`).
- **Star-convexity (`Convex.IsStarConvex`)**: a subset $S$ is star-convex if its kernel is nonempty
  (`(Convex.starKernel S).Nonempty`). Closed under intersections and unions of sets with
  intersecting kernels; nontrivial witnesses show that $\mathrm{ker}(A \cap B)$ and
  $\mathrm{ker}(A \cup B)$ are incomparable in general.
- **Scaling existence and lower bounds**: for compact $X, F \subseteq E$ with $F \subseteq X$ and
  $0 \in \mathrm{int}(F)$, there exists $s \ge 1$ such that $X \subseteq s \cdot F$
  (`Convex.exists_scale_subset_smul`); conversely, if a ray leaves $X$ on $(1, s)$ and returns at
  $s x \in X$, then every $s^\star \ge 1$ with $F \subseteq X \subseteq s^\star \cdot F$ satisfies
  $s^\star \ge s$ (`Convex.le_scale_of_ray_gap`).
- **Lebesgue volume scaling**: for any $s \ge 0$ and subset $X$ of a finite-dimensional real normed
  space $E$, $\mu(s \cdot X) = \mathrm{ENNReal.ofReal}(s^{\dim E}) \cdot \mu(X)$ and
  $\mu_{\mathbb{R}}(s \cdot X) = s^{\dim E} \cdot \mu_{\mathbb{R}}(X)$
  (`Convex.addHaar_smul_eq_pow_mul`, `Convex.addHaar_real_smul_eq_pow_mul`,
  `Convex.addHaar_real_smul_div_eq_pow`).
- **Hausdorff distance under dilation**: for any nonempty compact convex set $F \subseteq E$ and
  any $s \ge 1$,
  $d_{\mathrm{H}}(s \cdot F, F) = (s - 1) \sup_{x \in F} \|x\|$
  (`Convex.hausdorffDist_smul_self`, `Convex.hausdorffDist_smul_self_convexBody`), derived from the
  dual-ball identity $\sup_{\|f\| \le 1} |h_K(f)| = \sup_{x \in K} \|x\|$
  (`Convex.sSup_abs_supportFun_closedBall_eq_sSup_norm`).

## Main declarations

- `Convex.starKernel`, `Convex.starKernel_def`, `Convex.mem_starKernel_iff`,
  `Convex.mem_starKernel_iff_segment`, `Convex.mem_starKernel_iff_forall_Icc`,
  `Convex.starKernel_subset`, `Convex.convex_starKernel`,
  `Convex.starKernel_eq_self`, `Convex.starKernel_eq_self_iff`,
  `Convex.starKernel_inter_subset`, `Convex.starKernel_union_subset`,
  `Convex.starKernel_vadd`, `Convex.starKernel_smul`, `Convex.isClosed_starKernel`.
- `Convex.IsStarConvex`, `Convex.isStarConvex_def`, `Convex.isStarConvex_iff`,
  `Convex.isStarConvex_of_convex`, `Convex.isStarConvex_inter_of_nonempty_inter`,
  `Convex.isStarConvex_union_of_nonempty_inter`.
- `Convex.exists_scale_subset_smul`, `Convex.le_scale_of_ray_gap`,
  `Convex.addHaar_smul_eq_pow_mul`, `Convex.addHaar_real_smul_eq_pow_mul`,
  `Convex.addHaar_real_smul_div_eq_pow`.
- `Convex.sSup_abs_supportFun_closedBall_eq_sSup_norm`,
  `Convex.hausdorffDist_smul_self`,
  `Convex.hausdorffDist_smul_self_convexBody`.
- Witnesses: `Convex.exists_starKernel_inter_ssubset_union`,
  `Convex.exists_starKernel_union_ssubset_inter`.

## References

* James Guthrie, *Inner and Outer Approximations of Star-Convex Semialgebraic Sets*,
  arXiv:2203.13071 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Set Metric MeasureTheory
open scoped Pointwise Topology

namespace Convex

/-! ### Star kernel and star-convexity -/

section VectorSpace

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The *star kernel* of a subset `S ⊆ E` is the set of all points `x ∈ E` from which `S` is
star-convex: `x ∈ starKernel S ↔ StarConvex ℝ x S`. -/
def starKernel (S : Set E) : Set E :=
  {x : E | StarConvex ℝ x S}

/-- Definitional unfolding of `Convex.starKernel`. -/
theorem starKernel_def (S : Set E) : starKernel S = {x : E | StarConvex ℝ x S} := rfl

/-- Membership characterization of `Convex.starKernel`. -/
@[simp, grind =]
theorem mem_starKernel_iff {S : Set E} {x : E} :
    x ∈ starKernel S ↔ StarConvex ℝ x S := Iff.rfl

/-- Segment characterization of `Convex.starKernel`: `x ∈ starKernel S` iff `[x, y] ⊆ S` for every
`y ∈ S`. -/
theorem mem_starKernel_iff_segment {S : Set E} {x : E} :
    x ∈ starKernel S ↔ ∀ y ∈ S, segment ℝ x y ⊆ S :=
  starConvex_iff_segment_subset

/-- Pointwise affine-combination characterization of `Convex.starKernel`: `x ∈ starKernel S` iff
`t • x + (1 - t) • y ∈ S` for all `t ∈ [0, 1]` and `y ∈ S`. -/
theorem mem_starKernel_iff_forall_Icc {S : Set E} {x : E} :
    x ∈ starKernel S ↔ ∀ y ∈ S, ∀ t ∈ Icc (0 : ℝ) 1, t • x + (1 - t) • y ∈ S := by
  constructor
  · intro hx y hy t ht
    exact hx hy ht.1 (sub_nonneg.mpr ht.2) (add_sub_cancel t 1)
  · intro hx y hy a b ha hb hab
    have ha1 : a ≤ 1 := by linarith
    have hb_eq : b = 1 - a := by linarith
    rw [hb_eq]
    exact hx y hy a ⟨ha, ha1⟩

/-- The star kernel of a nonempty set is a subset of the set. -/
theorem starKernel_subset {S : Set E} (hS : S.Nonempty) : starKernel S ⊆ S :=
  fun _ hx ↦ hx.mem hS

/-- The star kernel of the empty set is the whole space (vacuously every point sees `∅`). -/
@[simp]
theorem starKernel_empty : starKernel (∅ : Set E) = univ := by
  ext x
  simp [starKernel_def, starConvex_empty]

/-- The star kernel of the full space is the full space. -/
@[simp]
theorem starKernel_univ : starKernel (univ : Set E) = univ := by
  ext x
  simp [starKernel_def, starConvex_univ]

/-- The star kernel of any subset `S ⊆ E` is convex. -/
theorem convex_starKernel (S : Set E) : Convex ℝ (starKernel S) := by
  intro x₁ hx₁ x₂ hx₂ a b ha hb hab
  rw [mem_starKernel_iff] at hx₁ hx₂ ⊢
  intro y hy c d hc hd hcd
  rcases eq_or_lt_of_le (add_nonneg (mul_nonneg hc hb) hd) with hzero | hpos
  · have hcb : c * b = 0 := by nlinarith
    have hd0 : d = 0 := by nlinarith
    have hc1 : c = 1 := by linarith
    have hb0 : b = 0 := by nlinarith
    have ha1 : a = 1 := by linarith
    rw [hc1, hd0, ha1, hb0, zero_smul, add_zero, one_smul, zero_smul, add_zero, one_smul]
    exact hx₁.mem ⟨y, hy⟩
  · set w : ℝ := c * b + d
    have hw_pos : 0 < w := hpos
    have h1 : (c * b / w) • x₂ + (d / w) • y ∈ S := by
      have hcb_nn : 0 ≤ c * b / w := div_nonneg (mul_nonneg hc hb) hw_pos.le
      have hd_nn : 0 ≤ d / w := div_nonneg hd hw_pos.le
      have hsum : c * b / w + d / w = 1 := by
        rw [← add_div, div_self hw_pos.ne']
      exact hx₂ hy hcb_nn hd_nn hsum
    have hca_nn : 0 ≤ c * a := mul_nonneg hc ha
    have hsum2 : c * a + w = 1 := by
      change c * a + (c * b + d) = 1
      calc c * a + (c * b + d) = c * (a + b) + d := by ring
        _ = c * 1 + d := by rw [hab]
        _ = 1 := by linarith
    have hcomb := hx₁ h1 hca_nn hw_pos.le hsum2
    have heq : c • (a • x₁ + b • x₂) + d • y =
        (c * a) • x₁ + w • ((c * b / w) • x₂ + (d / w) • y) := by
      rw [smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul,
        mul_div_cancel₀ _ hw_pos.ne', mul_div_cancel₀ _ hw_pos.ne', add_assoc]
    rwa [heq]

/-- If `S` is nonempty and convex, then `starKernel S = S`. -/
theorem starKernel_eq_self {S : Set E} (hS_conv : Convex ℝ S) (hS_ne : S.Nonempty) :
    starKernel S = S := by
  refine Subset.antisymm (starKernel_subset hS_ne) fun x hx ↦ ?_
  exact hS_conv.starConvex hx

/-- A nonempty subset `S ⊆ E` is convex if and only if `starKernel S = S`. -/
theorem starKernel_eq_self_iff {S : Set E} (hS_ne : S.Nonempty) :
    starKernel S = S ↔ Convex ℝ S :=
  ⟨fun h ↦ h ▸ convex_starKernel S, fun h ↦ starKernel_eq_self h hS_ne⟩

/-- The intersection of star kernels is contained in the star kernel of the intersection:
`starKernel A ∩ starKernel B ⊆ starKernel (A ∩ B)`. -/
theorem starKernel_inter_subset (A B : Set E) :
    starKernel A ∩ starKernel B ⊆ starKernel (A ∩ B) :=
  fun _ ⟨hA, hB⟩ ↦ hA.inter hB

/-- The intersection of star kernels is contained in the star kernel of the union:
`starKernel A ∩ starKernel B ⊆ starKernel (A ∪ B)`. -/
theorem starKernel_union_subset (A B : Set E) :
    starKernel A ∩ starKernel B ⊆ starKernel (A ∪ B) :=
  fun _ ⟨hA, hB⟩ ↦ hA.union hB

/-- Star kernel commutes with translation: `starKernel (v +ᵥ S) = v +ᵥ starKernel S`. -/
@[simp]
theorem starKernel_vadd (v : E) (S : Set E) :
    starKernel (v +ᵥ S) = v +ᵥ starKernel S := by
  ext x
  simp only [mem_starKernel_iff, mem_vadd_set]
  constructor
  · intro hx
    refine ⟨x - v, ?_, add_sub_cancel v x⟩
    have hx' : StarConvex ℝ (v + (x - v)) (v +ᵥ S) := by rwa [add_sub_cancel]
    have hpre := hx'.preimage_add_right
    have hpre_eq : (fun y ↦ v + y) ⁻¹' (v +ᵥ S) = S := by
      ext y
      simp [mem_vadd_set]
    rwa [hpre_eq] at hpre
  · rintro ⟨x₀, hx₀, rfl⟩
    have himg : (fun y ↦ v + y) '' S = v +ᵥ S := rfl
    rw [← himg]
    exact hx₀.add_left v

/-- Star kernel commutes with nonzero real dilation: for `c ≠ 0`,
`starKernel (c • S) = c • starKernel S`. -/
theorem starKernel_smul {c : ℝ} (hc : c ≠ 0) (S : Set E) :
    starKernel (c • S) = c • starKernel S := by
  ext x
  simp only [mem_starKernel_iff, mem_smul_set]
  constructor
  · intro hx
    refine ⟨c⁻¹ • x, ?_, smul_inv_smul₀ hc x⟩
    have hpre := (show StarConvex ℝ (c • (c⁻¹ • x)) (c • S) by
      rwa [smul_inv_smul₀ hc]).preimage_smul
    have hpre_eq : (fun z ↦ c • z) ⁻¹' (c • S) = S := by
      ext z
      simp only [mem_preimage, mem_smul_set]
      exact ⟨fun ⟨w, hw, hcw⟩ ↦ (smul_right_injective E hc hcw) ▸ hw, fun hz ↦ ⟨z, hz, rfl⟩⟩
    rwa [hpre_eq] at hpre
  · rintro ⟨x₀, hx₀, rfl⟩
    exact hx₀.smul c

/-- A subset `S ⊆ E` is *star-convex* if its star kernel is nonempty (equivalently, there exists
some point `x ∈ E` at which `S` is star-convex). -/
def IsStarConvex (S : Set E) : Prop :=
  (starKernel S).Nonempty

/-- Definitional unfolding of `Convex.IsStarConvex`. -/
theorem isStarConvex_def (S : Set E) : IsStarConvex S = (starKernel S).Nonempty := rfl

/-- Characterization of `Convex.IsStarConvex`. -/
@[simp, grind =]
theorem isStarConvex_iff {S : Set E} : IsStarConvex S ↔ ∃ x : E, StarConvex ℝ x S := Iff.rfl

/-- Every convex set is star-convex (if nonempty, using any point; if empty, vacuously). -/
theorem isStarConvex_of_convex {S : Set E} (hS : Convex ℝ S) : IsStarConvex S := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · exact ⟨0, starConvex_empty 0⟩
  · exact ⟨x, hS.starConvex hx⟩

/-- If the star kernels of `A` and `B` have nonempty intersection, then `A ∩ B` is star-convex. -/
theorem isStarConvex_inter_of_nonempty_inter {A B : Set E}
    (h : (starKernel A ∩ starKernel B).Nonempty) : IsStarConvex (A ∩ B) :=
  h.mono (starKernel_inter_subset A B)

/-- If the star kernels of `A` and `B` have nonempty intersection, then `A ∪ B` is star-convex. -/
theorem isStarConvex_union_of_nonempty_inter {A B : Set E}
    (h : (starKernel A ∩ starKernel B).Nonempty) : IsStarConvex (A ∪ B) :=
  h.mono (starKernel_union_subset A B)

end VectorSpace

/-! ### Topological and metric properties of star kernels and scaling hulls -/

section TopologicalVectorSpace

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [ContinuousAdd E] [ContinuousSMul ℝ E]

/-- The star kernel of a closed set in a real topological vector space is closed. -/
theorem isClosed_starKernel {S : Set E} (hS : IsClosed S) : IsClosed (starKernel S) := by
  have heq : starKernel S =
      ⋂ (y ∈ S) (t ∈ Icc (0 : ℝ) 1), (fun x : E ↦ t • x + (1 - t) • y) ⁻¹' S := by
    ext x
    simp only [mem_starKernel_iff_forall_Icc, mem_iInter, mem_preimage]
  rw [heq]
  refine isClosed_biInter fun y _ ↦ isClosed_biInter fun t _ ↦ ?_
  exact hS.preimage ((continuous_const.smul continuous_id).add continuous_const)

end TopologicalVectorSpace

section ScalingHulls

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Scaling hull existence**: if `X, F ⊆ E` with `X` bounded (in particular compact) and
`0 ∈ interior F`, then there exists `s ≥ 1` such that `X ⊆ s • F`. (Note that `F ⊆ X` is not
even required for the conclusion, though it is the standard setting for inner approximations.) -/
theorem exists_scale_subset_smul {X F : Set E} (hX : Bornology.IsBounded X)
    (h0 : (0 : E) ∈ interior F) : ∃ s : ℝ, 1 ≤ s ∧ X ⊆ s • F := by
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h0)
  obtain ⟨R, hR⟩ := hX.subset_closedBall (0 : E)
  set s : ℝ := max 1 (2 * max R 0 / r)
  have hs1 : 1 ≤ s := le_max_left _ _
  have hs_pos : 0 < s := lt_of_lt_of_le zero_lt_one hs1
  refine ⟨s, hs1, fun x hx ↦ ?_⟩
  refine ⟨s⁻¹ • x, ?_, smul_inv_smul₀ hs_pos.ne' x⟩
  apply hr_sub
  rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs_pos.le)]
  have hxR : ‖x‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hx
  have hx_le : ‖x‖ ≤ max R 0 := hxR.trans (le_max_left R 0)
  have hs_ge : 2 * max R 0 / r ≤ s := le_max_right _ _
  rw [inv_mul_lt_iff₀ hs_pos]
  have hmul : 2 * max R 0 ≤ r * s := by
    have := mul_le_mul_of_nonneg_left hs_ge hr_pos.le
    rwa [mul_div_cancel₀ _ hr_pos.ne'] at this
  have hmax_nn : 0 ≤ max R 0 := le_max_right R 0
  rcases eq_or_lt_of_le hmax_nn with hzero | hmax_pos
  · have hx0 : ‖x‖ = 0 := le_antisymm (hzero ▸ hx_le) (norm_nonneg x)
    rw [hx0]
    exact mul_pos hs_pos hr_pos
  · nlinarith

/-- **Ray-gap lower bound on the scaling factor**: if `F ⊆ X ⊆ sStar • F` with `1 < sStar`, and
there exist `x` and `s > 1` with `s • x ∈ X` while `t • x ∉ X` for all `t ∈ (1, s)`, then
`s ≤ sStar`. -/
theorem le_scale_of_ray_gap {X F : Set E} {sStar s : ℝ} {x : E}
    (hFX : F ⊆ X) (hXsF : X ⊆ sStar • F) (hsStar_gt : 1 < sStar)
    (hs_gt : 1 < s) (hsx : s • x ∈ X) (hgap : ∀ t ∈ Ioo (1 : ℝ) s, t • x ∉ X) :
    s ≤ sStar := by
  by_contra hlt
  push Not at hlt
  have hsStar_pos : 0 < sStar := lt_trans zero_lt_one hsStar_gt
  obtain ⟨y, hyF, hy_eq⟩ := hXsF hsx
  have hy : y = (s / sStar) • x := by
    have h1 : sStar⁻¹ • (sStar • y) = sStar⁻¹ • (s • x) := congrArg (sStar⁻¹ • ·) hy_eq
    rw [inv_smul_smul₀ hsStar_pos.ne', smul_smul, mul_comm, ← div_eq_mul_inv] at h1
    exact h1
  have ht_gt : 1 < s / sStar := (one_lt_div hsStar_pos).mpr hlt
  have ht_lt : s / sStar < s := div_lt_self (lt_trans zero_lt_one hs_gt) hsStar_gt
  exact hgap (s / sStar) ⟨ht_gt, ht_lt⟩ (hFX (hy ▸ hyF))

end ScalingHulls

/-! ### Volume scaling under additive Haar measure -/

section VolumeScaling

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Volume scaling (ENNReal)**: for any additive Haar measure `μ` on a finite-dimensional real
normed space `E`, `s ≥ 0`, and `X ⊆ E`, `μ (s • X) = ENNReal.ofReal (s ^ finrank ℝ E) * μ X`. -/
theorem addHaar_smul_eq_pow_mul (μ : Measure E) [μ.IsAddHaarMeasure]
    {s : ℝ} (hs : 0 ≤ s) (X : Set E) :
    μ (s • X) = ENNReal.ofReal (s ^ Module.finrank ℝ E) * μ X :=
  μ.addHaar_smul_of_nonneg hs X

/-- **Volume scaling (real-valued measure)**: for any additive Haar measure `μ` on a
finite-dimensional real normed space `E`, `s ≥ 0`, and `X ⊆ E`,
`μ.real (s • X) = s ^ finrank ℝ E * μ.real X`. -/
theorem addHaar_real_smul_eq_pow_mul (μ : Measure E) [μ.IsAddHaarMeasure]
    {s : ℝ} (hs : 0 ≤ s) (X : Set E) :
    μ.real (s • X) = s ^ Module.finrank ℝ E * μ.real X := by
  rw [Measure.real, addHaar_smul_eq_pow_mul μ hs X, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_nonneg hs _)]
  rfl

/-- **Volume ratio of a scaled set**: if `0 < μ.real F`, then for any `s ≥ 0`,
`μ.real (s • F) / μ.real F = s ^ finrank ℝ E`. -/
theorem addHaar_real_smul_div_eq_pow (μ : Measure E) [μ.IsAddHaarMeasure]
    {s : ℝ} (hs : 0 ≤ s) {F : Set E} (hF : 0 < μ.real F) :
    μ.real (s • F) / μ.real F = s ^ Module.finrank ℝ E := by
  rw [addHaar_real_smul_eq_pow_mul μ hs F, mul_div_cancel_right₀ _ hF.ne']

end VolumeScaling

/-! ### Hausdorff distance under dilation of compact convex sets -/

section HausdorffDilation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- For any convex body `K` in a real normed space `E`, the supremum of `|h_K(f)|` over the closed
unit ball of the dual space `E*` equals `sup_{x ∈ K} ‖x‖`. -/
theorem sSup_abs_supportFun_closedBall_eq_sSup_norm (K : ConvexBody E) :
    sSup ((fun f : StrongDual ℝ E ↦ |K.supportFun f|) ''
      Metric.closedBall (0 : StrongDual ℝ E) 1) =
      sSup ((fun x : E ↦ ‖x‖) '' (K : Set E)) := by
  have hK_bdd : BddAbove ((fun x : E ↦ ‖x‖) '' (K : Set E)) :=
    (K.isCompact.image continuous_norm).bddAbove
  have hK_ne : ((fun x : E ↦ ‖x‖) '' (K : Set E)).Nonempty := K.nonempty.image _
  have hS_ne : ((fun f : StrongDual ℝ E ↦ |K.supportFun f|) ''
      Metric.closedBall (0 : StrongDual ℝ E) 1).Nonempty :=
    (Metric.nonempty_closedBall.mpr zero_le_one).image _
  have hbound : ∀ f ∈ Metric.closedBall (0 : StrongDual ℝ E) 1,
      |K.supportFun f| ≤ sSup ((fun x : E ↦ ‖x‖) '' (K : Set E)) := by
    intro f hf
    have hf1 : ‖f‖ ≤ 1 := mem_closedBall_zero_iff.mp hf
    obtain ⟨x₀, hx₀_face⟩ := K.exists_mem_supportFace f
    obtain ⟨hx₀, hfx₀⟩ := ConvexBody.mem_supportFace.mp hx₀_face
    rw [← hfx₀]
    calc |f x₀| ≤ ‖f‖ * ‖x₀‖ := f.le_opNorm x₀
      _ ≤ 1 * ‖x₀‖ := mul_le_mul_of_nonneg_right hf1 (norm_nonneg x₀)
      _ = ‖x₀‖ := one_mul _
      _ ≤ sSup ((fun x : E ↦ ‖x‖) '' (K : Set E)) := le_csSup hK_bdd ⟨x₀, hx₀, rfl⟩
  have hS_bdd : BddAbove ((fun f : StrongDual ℝ E ↦ |K.supportFun f|) ''
      Metric.closedBall (0 : StrongDual ℝ E) 1) :=
    ⟨sSup ((fun x : E ↦ ‖x‖) '' (K : Set E)), fun _ ⟨f, hf, h⟩ ↦ h ▸ hbound f hf⟩
  refine le_antisymm (csSup_le hS_ne fun _ ⟨f, hf, h⟩ ↦ h ▸ hbound f hf) (csSup_le hK_ne ?_)
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨f, hf_norm, hfx⟩ := exists_dual_vector'' ℝ x
  have hf_mem : f ∈ Metric.closedBall (0 : StrongDual ℝ E) 1 :=
    mem_closedBall_zero_iff.mpr hf_norm
  calc ‖x‖ = f x := hfx.symm
    _ ≤ K.supportFun f := K.apply_le_supportFun f hx
    _ ≤ |K.supportFun f| := le_abs_self _
    _ ≤ sSup ((fun f : StrongDual ℝ E ↦ |K.supportFun f|) ''
          Metric.closedBall (0 : StrongDual ℝ E) 1) :=
      le_csSup hS_bdd ⟨f, hf_mem, rfl⟩

/-- **Hausdorff dilation distance (bundled `ConvexBody`)**: for any convex body `K` in a real normed
space `E` and any scaling factor `s ≥ 1`,
`hausdorffDist (s • (K : Set E)) (K : Set E) = (s - 1) * sSup ((‖·‖) '' (K : Set E))`. -/
theorem hausdorffDist_smul_self_convexBody (K : ConvexBody E) {s : ℝ} (hs : 1 ≤ s) :
    Metric.hausdorffDist (s • (K : Set E)) (K : Set E) =
      (s - 1) * sSup ((fun x : E ↦ ‖x‖) '' (K : Set E)) := by
  have hs0 : 0 ≤ s := le_trans zero_le_one hs
  have hs1 : 0 ≤ s - 1 := sub_nonneg.mpr hs
  have hdist : Metric.hausdorffDist (s • (K : Set E)) (K : Set E) = dist (s • K) K := by
    rw [← ConvexBody.hausdorffDist_coe, ConvexBody.coe_smul]
  rw [hdist, ConvexBody.dist_eq_sSup_closedBall_abs_supportFun_sub (s • K) K]
  have hfun : (fun f : StrongDual ℝ E ↦ |(s • K).supportFun f - K.supportFun f|) =
      fun f : StrongDual ℝ E ↦ (s - 1) * |K.supportFun f| := by
    funext f
    rw [ConvexBody.supportFun_smul_eq_mul_of_nonneg hs0 K f]
    have hsub : s * K.supportFun f - K.supportFun f = (s - 1) * K.supportFun f := by ring
    rw [hsub, abs_mul, abs_of_nonneg hs1]
  rw [hfun]
  have hS_ne : ((fun f : StrongDual ℝ E ↦ |K.supportFun f|) ''
      Metric.closedBall (0 : StrongDual ℝ E) 1).Nonempty :=
    (Metric.nonempty_closedBall.mpr zero_le_one).image _
  have hK_bdd : BddAbove ((fun x : E ↦ ‖x‖) '' (K : Set E)) :=
    (K.isCompact.image continuous_norm).bddAbove
  have hS_bdd : BddAbove ((fun f : StrongDual ℝ E ↦ |K.supportFun f|) ''
      Metric.closedBall (0 : StrongDual ℝ E) 1) := by
    refine ⟨sSup ((fun x : E ↦ ‖x‖) '' (K : Set E)), ?_⟩
    rintro _ ⟨f, hf, rfl⟩
    have hf1 : ‖f‖ ≤ 1 := mem_closedBall_zero_iff.mp hf
    obtain ⟨x₀, hx₀_face⟩ := K.exists_mem_supportFace f
    obtain ⟨hx₀, hfx₀⟩ := ConvexBody.mem_supportFace.mp hx₀_face
    dsimp only
    rw [← hfx₀]
    calc |f x₀| ≤ ‖f‖ * ‖x₀‖ := f.le_opNorm x₀
      _ ≤ 1 * ‖x₀‖ := mul_le_mul_of_nonneg_right hf1 (norm_nonneg x₀)
      _ = ‖x₀‖ := one_mul _
      _ ≤ sSup ((fun x : E ↦ ‖x‖) '' (K : Set E)) := le_csSup hK_bdd ⟨x₀, hx₀, rfl⟩
  have hmul : sSup ((fun f : StrongDual ℝ E ↦ (s - 1) * |K.supportFun f|) ''
        Metric.closedBall (0 : StrongDual ℝ E) 1) =
      (s - 1) * sSup ((fun f : StrongDual ℝ E ↦ |K.supportFun f|) ''
        Metric.closedBall (0 : StrongDual ℝ E) 1) := by
    rcases hs1.eq_or_lt with hzero | hpos
    · have hs_eq : s = 1 := by linarith
      subst hs_eq
      simp only [sub_self, zero_mul]
      have himg : (fun _ : StrongDual ℝ E ↦ (0 : ℝ)) ''
          Metric.closedBall (0 : StrongDual ℝ E) 1 = {0} := by
        ext y
        simp only [mem_image, mem_singleton_iff]
        exact ⟨fun ⟨_, _, hy⟩ ↦ hy.symm, fun hy ↦ ⟨0, mem_closedBall_self zero_le_one, hy.symm⟩⟩
      rw [himg, csSup_singleton]
    · refine le_antisymm ?_ ?_
      · refine csSup_le ((Metric.nonempty_closedBall.mpr zero_le_one).image _) ?_
        rintro _ ⟨f, hf, rfl⟩
        exact mul_le_mul_of_nonneg_left (le_csSup hS_bdd ⟨f, hf, rfl⟩) hpos.le
      · rw [← le_inv_mul_iff₀ hpos]
        refine csSup_le hS_ne ?_
        rintro _ ⟨f, hf, rfl⟩
        rw [le_inv_mul_iff₀ hpos]
        have hbdd' : BddAbove ((fun f : StrongDual ℝ E ↦ (s - 1) * |K.supportFun f|) ''
            Metric.closedBall (0 : StrongDual ℝ E) 1) := by
          refine ⟨(s - 1) * sSup ((fun f : StrongDual ℝ E ↦ |K.supportFun f|) ''
            Metric.closedBall (0 : StrongDual ℝ E) 1), ?_⟩
          rintro _ ⟨g, hg, rfl⟩
          exact mul_le_mul_of_nonneg_left (le_csSup hS_bdd ⟨g, hg, rfl⟩) hpos.le
        exact le_csSup hbdd' ⟨f, hf, rfl⟩
  rw [hmul, sSup_abs_supportFun_closedBall_eq_sSup_norm K]

/-- **Hausdorff dilation distance (unbundled set)**: for any nonempty compact convex subset
`F ⊆ E` and any `s ≥ 1`,
`hausdorffDist (s • F) F = (s - 1) * sSup ((‖·‖) '' F)`. -/
theorem hausdorffDist_smul_self {F : Set E} (hF_conv : Convex ℝ F) (hF_cpt : IsCompact F)
    (hF_ne : F.Nonempty) {s : ℝ} (hs : 1 ≤ s) :
    Metric.hausdorffDist (s • F) F = (s - 1) * sSup ((fun x : E ↦ ‖x‖) '' F) :=
  hausdorffDist_smul_self_convexBody ⟨F, hF_conv, hF_cpt, hF_ne⟩ hs

end HausdorffDilation

/-! ### Incomparability witnesses for `starKernel (A ∩ B)` and `starKernel (A ∪ B)` -/

section Witnesses

/-- Witness showing `starKernel (A ∩ B) ⊂ starKernel (A ∪ B)` is possible: in `ℝ`, take
`A = [-1, 0]` and `B = [0, 1]`; then `A ∩ B = {0}` has kernel `{0}`, while `A ∪ B = [-1, 1]` is
convex and has kernel `[-1, 1]`. -/
theorem exists_starKernel_inter_ssubset_union :
    ∃ A B : Set ℝ, starKernel (A ∩ B) ⊂ starKernel (A ∪ B) := by
  refine ⟨Icc (-1 : ℝ) 0, Icc (0 : ℝ) 1, ?_⟩
  have hAB_inter : Icc (-1 : ℝ) 0 ∩ Icc 0 1 = {0} := by
    ext x; simp [le_antisymm_iff]
  have hAB_union : Icc (-1 : ℝ) 0 ∪ Icc 0 1 = Icc (-1 : ℝ) 1 := by
    ext x
    simp only [mem_union]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> exact ⟨by linarith, by linarith⟩
    · intro ⟨h1, h2⟩
      rcases le_total x 0 with hx | hx
      · exact Or.inl ⟨h1, hx⟩
      · exact Or.inr ⟨hx, h2⟩
  rw [hAB_inter, hAB_union,
    starKernel_eq_self (convex_singleton (0 : ℝ)) (singleton_nonempty 0),
    starKernel_eq_self (convex_Icc (-1 : ℝ) 1) ⟨0, by norm_num, by norm_num⟩]
  refine ⟨fun x hx ↦ by simp only [mem_singleton_iff] at hx; subst hx; norm_num, ?_⟩
  intro hsub
  have h1 : (1 : ℝ) ∈ ({0} : Set ℝ) := hsub (by norm_num : (1 : ℝ) ∈ Icc (-1 : ℝ) 1)
  norm_num at h1

/-- Witness showing `starKernel (A ∪ B) ⊂ starKernel (A ∩ B)` is possible: in `ℝ`, take the
disconnected compact non-star-convex set `A = [-2, -1] ∪ [1, 2]` and the convex subset
`B = [1, 2] ⊂ A`; then `starKernel (A ∪ B) = starKernel A = ∅`, while
`starKernel (A ∩ B) = starKernel B = [1, 2]`. -/
theorem exists_starKernel_union_ssubset_inter :
    ∃ A B : Set ℝ, starKernel (A ∪ B) ⊂ starKernel (A ∩ B) := by
  let A : Set ℝ := Icc (-2 : ℝ) (-1) ∪ Icc (1 : ℝ) 2
  let B : Set ℝ := Icc (1 : ℝ) 2
  refine ⟨A, B, ?_⟩
  have hBA : B ⊆ A := subset_union_right
  have hAuB : A ∪ B = A := union_eq_left.mpr hBA
  have hAnB : A ∩ B = B := inter_eq_right.mpr hBA
  have hkerA : starKernel A = ∅ := by
    ext x
    simp only [mem_starKernel_iff, mem_empty_iff_false, iff_false]
    intro hx
    have hxm : x ∈ A := hx.mem ⟨1, Or.inr ⟨le_rfl, by norm_num⟩⟩
    rcases hxm with ⟨hx1, hx2⟩ | ⟨hx1, hx2⟩
    · have hseg := hx (show (1 : ℝ) ∈ A from Or.inr ⟨le_rfl, by norm_num⟩)
      have hden : (0 : ℝ) < 1 - x := by linarith
      have ht : 0 ≤ (1 : ℝ) / (1 - x) := div_nonneg zero_le_one hden.le
      have hs : 0 ≤ (-x) / (1 - x) := div_nonneg (by linarith) hden.le
      have hsum : (1 : ℝ) / (1 - x) + (-x) / (1 - x) = 1 := by
        rw [← add_div, ← sub_eq_add_neg, div_self hden.ne']
      have h0 : (0 : ℝ) ∈ A := by
        have hcomb := hseg ht hs hsum
        have hcalc : (1 / (1 - x)) • x + (-x / (1 - x)) • (1 : ℝ) = 0 := by
          simp only [smul_eq_mul]
          field_simp [hden.ne']
          ring
        rwa [hcalc] at hcomb
      rcases h0 with ⟨_, hle⟩ | ⟨hge, _⟩ <;> linarith
    · have hseg := hx (show (-1 : ℝ) ∈ A from Or.inl ⟨by norm_num, le_rfl⟩)
      have hden : (0 : ℝ) < x + 1 := by linarith
      have ht : 0 ≤ (1 : ℝ) / (x + 1) := div_nonneg zero_le_one hden.le
      have hs : 0 ≤ x / (x + 1) := div_nonneg (by linarith) hden.le
      have hsum : (1 : ℝ) / (x + 1) + x / (x + 1) = 1 := by
        rw [← add_div, add_comm (1 : ℝ), div_self hden.ne']
      have h0 : (0 : ℝ) ∈ A := by
        have hcomb := hseg ht hs hsum
        have hcalc : (1 / (x + 1)) • x + (x / (x + 1)) • (-1 : ℝ) = 0 := by
          simp only [smul_eq_mul]
          field_simp [hden.ne']
          ring
        rwa [hcalc] at hcomb
      rcases h0 with ⟨_, hle⟩ | ⟨hge, _⟩ <;> linarith
  have hkerB : starKernel B = B :=
    starKernel_eq_self (convex_Icc (1 : ℝ) 2) ⟨1, le_rfl, by norm_num⟩
  rw [hAuB, hAnB, hkerA, hkerB]
  exact ⟨empty_subset B, fun h ↦ by
    have : (1 : ℝ) ∈ (∅ : Set ℝ) := h ⟨le_rfl, by norm_num⟩
    exact this⟩

end Witnesses

end Convex
