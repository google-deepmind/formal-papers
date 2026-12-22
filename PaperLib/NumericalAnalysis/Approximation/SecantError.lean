module

public import PaperLib.Analysis.BoundedVariation.Polygonal.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.MetricSpace.HausdorffDistance

import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Convex.Combination
import Mathlib.Tactic.FinCases

/-!
# Sharp $C^2$ Secant Error Bound and Convex-Hull Hausdorff Approximation

This module establishes the classical sharp $C^2$ error bound `(Z / 8) * h^2` for secant
interpolation on intervals of length `h`, extends it to piecewise linear interpolants
`IntervalSubdivision.piecewiseLinear` over arbitrary and uniform interval subdivisions, derives
the induced `(Z / 8) * P.mesh ^ 2` Hausdorff distance bound between the convex hull of the graph
and the convex hull of the sampled nodal graph (both in `ℝ × ℝ` and in the Euclidean plane
`EuclideanSpace ℝ (Fin 2)`), and verifies exact sharpness and non-vacuity on quadratic witnesses.

## Main declarations

* **Graph and sampled-graph sets**: `NumericalAnalysis.graphSet`,
  `NumericalAnalysis.graphSet_def`, `NumericalAnalysis.mem_graphSet_iff`,
  `NumericalAnalysis.nonempty_graphSet`, `NumericalAnalysis.sampledGraphSet`,
  `NumericalAnalysis.sampledGraphSet_def`, `NumericalAnalysis.mem_sampledGraphSet_iff`,
  `NumericalAnalysis.nonempty_sampledGraphSet`, `NumericalAnalysis.sampledGraphSet_subset_graphSet`,
  `NumericalAnalysis.convexHull_sampledGraphSet_subset`.
* **Sharp $C^2$ secant and piecewise linear error bounds**:
  `NumericalAnalysis.abs_sub_lineMap_le_of_bdd_secondDeriv`,
  `NumericalAnalysis.abs_sub_lineMap_le_of_contDiffOn`,
  `NumericalAnalysis.abs_sub_piecewiseLinear_le_of_bdd_secondDeriv`,
  `NumericalAnalysis.abs_sub_uniform_piecewiseLinear_le_of_bdd_secondDeriv`.
* **Convex hull approximation, Hausdorff distance, and Euclidean bridge**:
  `NumericalAnalysis.mem_convexHull_sampledGraphSet_piecewiseLinear`,
  `NumericalAnalysis.exists_mem_convexHull_sampledGraphSet_dist_le`,
  `NumericalAnalysis.hausdorffDist_convexHull_graph_sampled_le`,
  `NumericalAnalysis.hausdorffDist_convexHull_graph_uniform_sampled_le`,
  `NumericalAnalysis.prodToEuclid2`, `NumericalAnalysis.prodToEuclid2_def`,
  `NumericalAnalysis.prodToEuclid2_apply`, `NumericalAnalysis.euclidGraphSet`,
  `NumericalAnalysis.euclidGraphSet_def`, `NumericalAnalysis.mem_euclidGraphSet_iff`,
  `NumericalAnalysis.euclidGraphSet_eq_image`, `NumericalAnalysis.nonempty_euclidGraphSet`,
  `NumericalAnalysis.euclidSampledGraphSet`, `NumericalAnalysis.euclidSampledGraphSet_def`,
  `NumericalAnalysis.mem_euclidSampledGraphSet_iff`,
  `NumericalAnalysis.euclidSampledGraphSet_eq_image`,
  `NumericalAnalysis.euclidSampledGraphSet_subset_euclidGraphSet`,
  `NumericalAnalysis.convexHull_euclidSampledGraphSet_subset`,
  `NumericalAnalysis.nonempty_euclidSampledGraphSet`,
  `NumericalAnalysis.hausdorffDist_convexHull_euclidGraph_sampled_le`,
  `NumericalAnalysis.hausdorffDist_convexHull_euclidGraph_uniform_sampled_le`.
* **Sharpness and non-vacuity witnesses**:
  `NumericalAnalysis.secantError_quadratic_sharp_witness`,
  `NumericalAnalysis.secantError_uniform_three_nodes_witness`.

## References

* Ning Qi, Yousuf Baker, Bolun Xu, *Online Convex Optimization for Coordinated Long-Term and
  Short-Term Isolated Microgrid Dispatch*, arXiv:2507.02636 (2025) (source licensed under CC BY
  4.0).
-/

public section

open Filter Set
open scoped Topology ContDiff

namespace NumericalAnalysis

/-! ### Graph and sampled-graph sets -/

section GraphSets

/-- Graph `{(t, f t) | t ∈ s}` of a map `f : α → β` over a domain `s : Set α`. -/
def graphSet {α : Type*} {β : Type*} (f : α → β) (s : Set α) : Set (α × β) :=
  (fun t ↦ (t, f t)) '' s

/-- Definitional expansion of `NumericalAnalysis.graphSet`. -/
theorem graphSet_def {α : Type*} {β : Type*} (f : α → β) (s : Set α) :
    graphSet f s = (fun t ↦ (t, f t)) '' s := by rfl

@[simp, grind =]
theorem mem_graphSet_iff {α : Type*} {β : Type*} {f : α → β} {s : Set α} {p : α × β} :
    p ∈ graphSet f s ↔ p.1 ∈ s ∧ f p.1 = p.2 := by
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨ht, rfl⟩
  · rintro ⟨ht, hft⟩
    exact ⟨p.1, ht, Prod.ext rfl hft⟩

/-- If `s` is nonempty, then `graphSet f s` is nonempty. -/
theorem nonempty_graphSet {α : Type*} {β : Type*} (f : α → β) {s : Set α}
    (hs : s.Nonempty) : (graphSet f s).Nonempty := by
  rcases hs with ⟨t, ht⟩
  exact ⟨(t, f t), mem_graphSet_iff.mpr ⟨ht, rfl⟩⟩

/-- Finite sampled graph `{(P.pts j, f (P.pts j)) | j : Fin (P.n + 1)}` of `f` along a
subdivision `P : IntervalSubdivision a b`. -/
def sampledGraphSet {a b : ℝ} {E : Type*} (f : ℝ → E)
    (P : IntervalSubdivision a b) : Set (ℝ × E) :=
  (fun j : Fin (P.n + 1) ↦ (P.pts j, f (P.pts j))) '' Set.univ

/-- Definitional expansion of `NumericalAnalysis.sampledGraphSet`. -/
theorem sampledGraphSet_def {a b : ℝ} {E : Type*} (f : ℝ → E)
    (P : IntervalSubdivision a b) :
    sampledGraphSet f P = (fun j : Fin (P.n + 1) ↦ (P.pts j, f (P.pts j))) '' Set.univ := by rfl

@[simp, grind =]
theorem mem_sampledGraphSet_iff {a b : ℝ} {E : Type*} {f : ℝ → E}
    {P : IntervalSubdivision a b} {p : ℝ × E} :
    p ∈ sampledGraphSet f P ↔ ∃ j : Fin (P.n + 1), P.pts j = p.1 ∧ f (P.pts j) = p.2 := by
  constructor
  · rintro ⟨j, _, rfl⟩
    exact ⟨j, rfl, rfl⟩
  · rintro ⟨j, h1, h2⟩
    exact ⟨j, Set.mem_univ j, Prod.ext h1 h2⟩

/-- Every sampled graph along `P : IntervalSubdivision a b` is nonempty. -/
theorem nonempty_sampledGraphSet {a b : ℝ} {E : Type*} (f : ℝ → E)
    (P : IntervalSubdivision a b) : (sampledGraphSet f P).Nonempty :=
  ⟨(P.pts 0, f (P.pts 0)), mem_sampledGraphSet_iff.mpr ⟨0, rfl, rfl⟩⟩

/-- The sampled graph along `P : IntervalSubdivision a b` is contained in the full graph over
`Set.Icc a b`. -/
theorem sampledGraphSet_subset_graphSet {a b : ℝ} {E : Type*} (f : ℝ → E)
    (P : IntervalSubdivision a b) : sampledGraphSet f P ⊆ graphSet f (Icc a b) := by
  rintro p hp
  rcases mem_sampledGraphSet_iff.mp hp with ⟨j, h1, h2⟩
  exact mem_graphSet_iff.mpr ⟨h1 ▸ P.pts_mem_Icc j, h1 ▸ h2⟩

/-- The convex hull of the sampled graph along `P` is contained in the convex hull of the full
graph over `Set.Icc a b`. -/
theorem convexHull_sampledGraphSet_subset {a b : ℝ} {E : Type*}
    [AddCommGroup E] [Module ℝ E] (f : ℝ → E) (P : IntervalSubdivision a b) :
    convexHull ℝ (sampledGraphSet f P) ⊆ convexHull ℝ (graphSet f (Icc a b)) :=
  convexHull_mono (sampledGraphSet_subset_graphSet f P)

end GraphSets

/-! ### Sharp $C^2$ secant error bounds -/

section SecantBounds

private lemma mesh_eq_zero_of_eq {a : ℝ} (P : IntervalSubdivision a a) : P.mesh = 0 := by
  refine le_antisymm ?_ P.mesh_nonneg
  rw [IntervalSubdivision.mesh_le_iff]
  intro i
  have h1 : P.pts i.castSucc = a := le_antisymm (P.pts_mem_Icc i.castSucc).2
    (P.pts_mem_Icc i.castSucc).1
  have h2 : P.pts i.succ = a := le_antisymm (P.pts_mem_Icc i.succ).2 (P.pts_mem_Icc i.succ).1
  rw [h1, h2, sub_self]

private lemma nonneg_bound_of_bdd_secondDeriv {a b : ℝ} (P : IntervalSubdivision a b)
    {f'' : ℝ → ℝ} {Z : ℝ} (hZ : ∀ x ∈ Ioo a b, |f'' x| ≤ Z) :
    0 ≤ (Z / 8) * P.mesh ^ 2 := by
  rcases eq_or_lt_of_le P.hab with rfl | hab
  · rw [mesh_eq_zero_of_eq P]
    simp
  · have hm : (a + b) / 2 ∈ Ioo a b := ⟨by linarith, by linarith⟩
    have hZ0 : 0 ≤ Z := (abs_nonneg _).trans (hZ _ hm)
    positivity

/-- Sharp classical $C^2$ secant interpolation error bound on `[c, d]` (`c < d`): if `f` is
continuous on `Set.Icc c d` and twice differentiable on `Set.Ioo c d` with `|f'' x| ≤ Z`, then
for every `t ∈ Set.Icc c d` the distance from `f t` to the secant interpolant is at most
`(Z / 8) * (d - c) ^ 2`. -/
theorem abs_sub_lineMap_le_of_bdd_secondDeriv {c d : ℝ} (hcd : c < d)
    {f f' f'' : ℝ → ℝ} (hf : ContinuousOn f (Icc c d))
    (hf' : ∀ x ∈ Ioo c d, HasDerivAt f (f' x) x)
    (hf'' : ∀ x ∈ Ioo c d, HasDerivAt f' (f'' x) x)
    {Z : ℝ} (hZ : ∀ x ∈ Ioo c d, |f'' x| ≤ Z) {t : ℝ} (ht : t ∈ Icc c d) :
    |f t - AffineMap.lineMap (f c) (f d) ((t - c) / (d - c))| ≤ (Z / 8) * (d - c) ^ 2 := by
  have hm : (c + d) / 2 ∈ Ioo c d := ⟨by linarith, by linarith⟩
  have hZ0 : 0 ≤ Z := (abs_nonneg _).trans (hZ _ hm)
  have hdc : d - c ≠ 0 := (sub_pos.mpr hcd).ne'
  rcases eq_or_lt_of_le ht.1 with rfl | hct
  · simp only [sub_self, zero_div, AffineMap.lineMap_apply_zero, abs_zero]
    positivity
  rcases eq_or_lt_of_le ht.2 with rfl | htd
  · simp only [div_self hdc, AffineMap.lineMap_apply_one, sub_self, abs_zero]
    positivity
  let L : ℝ → ℝ := fun x ↦ AffineMap.lineMap (f c) (f d) ((x - c) / (d - c))
  let m : ℝ := (f d - f c) / (d - c)
  have hL_eq : ∀ x, L x = f c + m * (x - c) := fun x ↦ by
    dsimp only [L, m]
    rw [AffineMap.lineMap_apply_module, smul_eq_mul, smul_eq_mul]
    field_simp [hdc]
    ring
  have hLc : L c = f c := by simp [hL_eq]
  have hLd : L d = f d := by
    rw [hL_eq]
    dsimp only [m]
    field_simp [hdc]
    ring
  have hL_deriv : ∀ x, HasDerivAt L m x := fun x ↦ by
    have h1 : HasDerivAt (fun y : ℝ ↦ f c + m * (y - c)) m x := by
      simpa using (((hasDerivAt_id' x).sub_const c).const_mul m).const_add (f c)
    exact h1.congr_of_eventuallyEq (Eventually.of_forall hL_eq)
  let K : ℝ := (f t - L t) / ((t - c) * (d - t))
  have hden_pos : 0 < (t - c) * (d - t) := mul_pos (sub_pos.mpr hct) (sub_pos.mpr htd)
  let g : ℝ → ℝ := fun x ↦ f x - L x - K * ((x - c) * (d - x))
  let g' : ℝ → ℝ := fun x ↦ f' x - m - K * (c + d - 2 * x)
  have hg_cont : ContinuousOn g (Icc c d) := by
    have hL_cont : Continuous L := by
      rw [show L = fun x ↦ f c + m * (x - c) from funext hL_eq]
      fun_prop
    dsimp only [g]
    fun_prop
  have hgc : g c = 0 := by simp [g, hLc]
  have hgd : g d = 0 := by simp [g, hLd]
  have hgt : g t = 0 := by
    dsimp only [g, K]
    rw [div_mul_cancel₀ _ hden_pos.ne', sub_self]
  have hg_deriv : ∀ x ∈ Ioo c d, HasDerivAt g (g' x) x := fun x hx ↦ by
    have h1 : HasDerivAt (fun y : ℝ ↦ y - c) 1 x := (hasDerivAt_id' x).sub_const c
    have h2 : HasDerivAt (fun y : ℝ ↦ d - y) (-1) x := by
      simpa using (hasDerivAt_id' x).const_sub d
    have hquad : HasDerivAt (fun y : ℝ ↦ (y - c) * (d - y)) (c + d - 2 * x) x := by
      have hm12 := h1.mul h2
      convert hm12 using 1
      ring
    exact ((hf' x hx).sub (hL_deriv x)).sub (hquad.const_mul K)
  have hct_sub : Icc c t ⊆ Icc c d := Icc_subset_Icc_right htd.le
  have htd_sub : Icc t d ⊆ Icc c d := Icc_subset_Icc_left hct.le
  obtain ⟨u₁, hu₁, hgu₁⟩ := exists_hasDerivAt_eq_zero hct (hg_cont.mono hct_sub)
    (hgc.trans hgt.symm) (fun x hx ↦ hg_deriv x ⟨hx.1, hx.2.trans htd⟩)
  obtain ⟨u₂, hu₂, hgu₂⟩ := exists_hasDerivAt_eq_zero htd (hg_cont.mono htd_sub)
    (hgt.trans hgd.symm) (fun x hx ↦ hg_deriv x ⟨hct.trans hx.1, hx.2⟩)
  have hu₁₂ : u₁ < u₂ := hu₁.2.trans hu₂.1
  have hu_sub : Icc u₁ u₂ ⊆ Ioo c d := fun x hx ↦ ⟨hu₁.1.trans_le hx.1, hx.2.trans_lt hu₂.2⟩
  have hg'_deriv : ∀ x ∈ Icc u₁ u₂, HasDerivAt g' (f'' x + 2 * K) x := fun x hx ↦ by
    have hsub : HasDerivAt (fun y : ℝ ↦ c + d - 2 * y) (-2) x := by
      simpa using ((hasDerivAt_id' x).const_mul 2).const_sub (c + d)
    have hlin : HasDerivAt (fun y : ℝ ↦ m + K * (c + d - 2 * y)) (-(2 * K)) x := by
      convert (hsub.const_mul K).const_add m using 1
      ring
    have hdiff := (hf'' x (hu_sub hx)).sub hlin
    convert hdiff using 1
    · ext y; simp only [Pi.sub_apply]; dsimp only [g']; ring
    · ring
  have hg'_cont : ContinuousOn g' (Icc u₁ u₂) := fun x hx ↦
    (hg'_deriv x hx).continuousAt.continuousWithinAt
  obtain ⟨ξ, hξ, hξ_eq⟩ := exists_hasDerivAt_eq_zero hu₁₂ hg'_cont
    (hgu₁.trans hgu₂.symm) (fun x hx ↦ hg'_deriv x (Ioo_subset_Icc_self hx))
  have hξ_mem : ξ ∈ Ioo c d := hu_sub (Ioo_subset_Icc_self hξ)
  have hK_eq : K = -(f'' ξ / 2) := by linarith
  have hK_abs : |K| ≤ Z / 2 := by
    rw [hK_eq, abs_neg, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact div_le_div_of_nonneg_right (hZ ξ hξ_mem) (by norm_num)
  have hquad_le : (t - c) * (d - t) ≤ (d - c) ^ 2 / 4 := by
    nlinarith [sq_nonneg ((t - c) - (d - t))]
  have herr_eq : f t - L t = K * ((t - c) * (d - t)) := by
    dsimp only [K]
    rw [div_mul_cancel₀ _ hden_pos.ne']
  rw [show AffineMap.lineMap (f c) (f d) ((t - c) / (d - c)) = L t from rfl, herr_eq,
    abs_mul, abs_of_pos hden_pos]
  calc
    |K| * ((t - c) * (d - t)) ≤ (Z / 2) * ((d - c) ^ 2 / 4) :=
      mul_le_mul hK_abs hquad_le hden_pos.le (by positivity)
    _ = (Z / 8) * (d - c) ^ 2 := by ring

/-- Sharp $C^2$ secant interpolation error bound on `[c, d]` (`c < d`) for a `ContDiffOn ℝ 2 f U`
function on an open set `U` containing `Set.Icc c d`, with `|iteratedDeriv 2 f x| ≤ Z` on
`Set.Ioo c d`. -/
theorem abs_sub_lineMap_le_of_contDiffOn {c d : ℝ} (hcd : c < d)
    {f : ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U) (hsub : Icc c d ⊆ U)
    (hf : ContDiffOn ℝ 2 f U) {Z : ℝ} (hZ : ∀ x ∈ Ioo c d, |iteratedDeriv 2 f x| ≤ Z)
    {t : ℝ} (ht : t ∈ Icc c d) :
    |f t - AffineMap.lineMap (f c) (f d) ((t - c) / (d - c))| ≤ (Z / 8) * (d - c) ^ 2 := by
  have h2 : ContDiffOn ℝ ((1 : ℕ∞ω) + 1) f U := by
    rwa [show ((1 : ℕ∞ω) + 1) = 2 by norm_num]
  obtain ⟨hdiff0, -, hcd1⟩ := (contDiffOn_succ_iff_deriv_of_isOpen hU).mp h2
  have h1 : ContDiffOn ℝ ((0 : ℕ∞ω) + 1) (deriv f) U := by simpa using hcd1
  obtain ⟨hdiff1, -, -⟩ := (contDiffOn_succ_iff_deriv_of_isOpen hU).mp h1
  refine abs_sub_lineMap_le_of_bdd_secondDeriv hcd (hf.continuousOn.mono hsub)
    (fun x hx ↦ hdiff0.hasDerivAt (hU.mem_nhds (hsub (Ioo_subset_Icc_self hx))))
    (fun x hx ↦ ?_) hZ ht
  have hd := hdiff1.hasDerivAt (hU.mem_nhds (hsub (Ioo_subset_Icc_self hx)))
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  exact hd

/-- Sharp $C^2$ piecewise linear interpolation error bound over an arbitrary subdivision
`P : IntervalSubdivision a b`: if `f` is continuous on `Set.Icc a b` and twice differentiable on
`Set.Ioo a b` with `|f'' x| ≤ Z`, then `|f t - P.piecewiseLinear f t| ≤ (Z / 8) * P.mesh ^ 2`
for all `t ∈ Set.Icc a b`. -/
theorem abs_sub_piecewiseLinear_le_of_bdd_secondDeriv {a b : ℝ}
    (P : IntervalSubdivision a b) {f f' f'' : ℝ → ℝ} (hf : ContinuousOn f (Icc a b))
    (hf' : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x)
    (hf'' : ∀ x ∈ Ioo a b, HasDerivAt f' (f'' x) x)
    {Z : ℝ} (hZ : ∀ x ∈ Ioo a b, |f'' x| ≤ Z) {t : ℝ} (ht : t ∈ Icc a b) :
    |f t - P.piecewiseLinear f t| ≤ (Z / 8) * P.mesh ^ 2 := by
  have hnonneg : 0 ≤ (Z / 8) * P.mesh ^ 2 := nonneg_bound_of_bdd_secondDeriv P hZ
  obtain ⟨i, hti⟩ := P.exists_mem_Icc ht
  rcases eq_or_lt_of_le (P.pts_castSucc_le_succ i) with heq | hlt
  · have hteq : t = P.pts i.castSucc := le_antisymm (heq ▸ hti.2) hti.1
    rw [hteq, P.piecewiseLinear_pts, sub_self, abs_zero]
    exact hnonneg
  · have hcell_sub : Icc (P.pts i.castSucc) (P.pts i.succ) ⊆ Icc a b :=
      Icc_subset_Icc (P.pts_mem_Icc i.castSucc).1 (P.pts_mem_Icc i.succ).2
    have hcell_oo : ∀ x ∈ Ioo (P.pts i.castSucc) (P.pts i.succ), x ∈ Ioo a b := fun x hx ↦
      ⟨(P.pts_mem_Icc i.castSucc).1.trans_lt hx.1, hx.2.trans_le (P.pts_mem_Icc i.succ).2⟩
    have hcell := abs_sub_lineMap_le_of_bdd_secondDeriv hlt (hf.mono hcell_sub)
      (fun x hx ↦ hf' x (hcell_oo x hx)) (fun x hx ↦ hf'' x (hcell_oo x hx))
      (fun x hx ↦ hZ x (hcell_oo x hx)) hti
    rw [P.piecewiseLinear_eq_lineMap f i hti]
    rcases eq_or_lt_of_le P.hab with rfl | hab
    · exfalso
      have h1 : P.pts i.castSucc = a :=
        le_antisymm (P.pts_mem_Icc i.castSucc).2 (P.pts_mem_Icc i.castSucc).1
      have h2 : P.pts i.succ = a :=
        le_antisymm (P.pts_mem_Icc i.succ).2 (P.pts_mem_Icc i.succ).1
      linarith
    · have hm : (a + b) / 2 ∈ Ioo a b := ⟨by linarith, by linarith⟩
      have hZ0 : 0 ≤ Z := (abs_nonneg _).trans (hZ _ hm)
      have hsq : (P.pts i.succ - P.pts i.castSucc) ^ 2 ≤ P.mesh ^ 2 :=
        sq_le_sq' (by linarith [P.sub_nonneg_pts i, P.mesh_nonneg]) (P.sub_le_mesh i)
      exact hcell.trans (mul_le_mul_of_nonneg_left hsq (by positivity))

/-- Sharp $C^2$ uniform piecewise linear interpolation error bound with `M ≥ 2` grid nodes
(`M - 1` uniform subintervals of `[a, b]`). -/
theorem abs_sub_uniform_piecewiseLinear_le_of_bdd_secondDeriv {a b : ℝ} (hab : a ≤ b)
    {M : ℕ} (hM : 2 ≤ M) {f f' f'' : ℝ → ℝ} (hf : ContinuousOn f (Icc a b))
    (hf' : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x)
    (hf'' : ∀ x ∈ Ioo a b, HasDerivAt f' (f'' x) x)
    {Z : ℝ} (hZ : ∀ x ∈ Ioo a b, |f'' x| ≤ Z) {t : ℝ} (ht : t ∈ Icc a b) :
    |f t - (IntervalSubdivision.uniform hab (M - 1) (Nat.sub_pos_of_lt hM)).piecewiseLinear
        f t| ≤
      (Z / 8) * ((b - a) / ((M : ℝ) - 1)) ^ 2 := by
  have h1 : 1 ≤ M := le_trans (by decide : 1 ≤ 2) hM
  have hcast : ((M - 1 : ℕ) : ℝ) = (M : ℝ) - 1 := by
    rw [Nat.cast_sub h1, Nat.cast_one]
  simpa only [IntervalSubdivision.mesh_uniform, hcast] using
    abs_sub_piecewiseLinear_le_of_bdd_secondDeriv
      (IntervalSubdivision.uniform hab (M - 1) (Nat.sub_pos_of_lt hM)) hf hf' hf'' hZ ht

end SecantBounds

/-! ### Convex hull approximation and Hausdorff distance -/

section HausdorffBounds

/-- For any `t ∈ Set.Icc a b`, the interpolated graph point `(t, P.piecewiseLinear f t)` lies in
the convex hull of the sampled nodal graph `sampledGraphSet f P`. -/
theorem mem_convexHull_sampledGraphSet_piecewiseLinear {a b : ℝ} {E : Type*}
    [AddCommGroup E] [Module ℝ E] (f : ℝ → E) (P : IntervalSubdivision a b)
    {t : ℝ} (ht : t ∈ Icc a b) :
    (t, P.piecewiseLinear f t) ∈ convexHull ℝ (sampledGraphSet f P) := by
  obtain ⟨i, hti⟩ := P.exists_mem_Icc ht
  let s : ℝ := (t - P.pts i.castSucc) / (P.pts i.succ - P.pts i.castSucc)
  have hs : s ∈ Icc (0 : ℝ) 1 := P.subintervalRatio_mem_Icc i hti
  have ht_line : AffineMap.lineMap (P.pts i.castSucc) (P.pts i.succ) s = t := by
    rcases eq_or_lt_of_le (P.pts_castSucc_le_succ i) with heq | hlt
    · have hteq : t = P.pts i.castSucc := le_antisymm (heq ▸ hti.2) hti.1
      rw [← heq, AffineMap.lineMap_same, AffineMap.const_apply, hteq]
    · have hne : P.pts i.succ - P.pts i.castSucc ≠ 0 := (sub_pos.mpr hlt).ne'
      rw [AffineMap.lineMap_apply_module, smul_eq_mul, smul_eq_mul]
      dsimp only [s]
      field_simp [hne]
      ring
  have hp_eq :
      AffineMap.lineMap (P.pts i.castSucc, f (P.pts i.castSucc))
          (P.pts i.succ, f (P.pts i.succ)) s =
        (t, P.piecewiseLinear f t) := by
    ext
    · exact ht_line
    · exact (P.piecewiseLinear_eq_lineMap f i hti).symm
  rw [← hp_eq]
  refine (convex_convexHull ℝ (sampledGraphSet f P)).lineMap_mem ?_ ?_ hs
  · exact subset_convexHull ℝ _ (mem_sampledGraphSet_iff.mpr ⟨i.castSucc, rfl, rfl⟩)
  · exact subset_convexHull ℝ _ (mem_sampledGraphSet_iff.mpr ⟨i.succ, rfl, rfl⟩)

/-- Every point `z` in the convex hull of the graph of `f` over `Set.Icc a b` is approximated at
the same first coordinate by a point `z'` in the convex hull of the sampled graph along `P`, with
vertical and product-metric distance at most `(Z / 8) * P.mesh ^ 2`. -/
theorem exists_mem_convexHull_sampledGraphSet_dist_le {a b : ℝ}
    (P : IntervalSubdivision a b) {f f' f'' : ℝ → ℝ} (hf : ContinuousOn f (Icc a b))
    (hf' : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x)
    (hf'' : ∀ x ∈ Ioo a b, HasDerivAt f' (f'' x) x)
    {Z : ℝ} (hZ : ∀ x ∈ Ioo a b, |f'' x| ≤ Z)
    {z : ℝ × ℝ} (hz : z ∈ convexHull ℝ (graphSet f (Icc a b))) :
    ∃ z' ∈ convexHull ℝ (sampledGraphSet f P),
      z'.1 = z.1 ∧ |z'.2 - z.2| ≤ (Z / 8) * P.mesh ^ 2 ∧ dist z z' ≤ (Z / 8) * P.mesh ^ 2 := by
  rw [mem_convexHull_iff_exists_fintype] at hz
  rcases hz with ⟨ι, _, w, q, hw0, hw1, hq, hsum⟩
  have ht : ∀ i, (q i).1 ∈ Icc a b ∧ f (q i).1 = (q i).2 := fun i ↦
    mem_graphSet_iff.mp (hq i)
  let z' : ℝ × ℝ := ∑ i, w i • ((q i).1, P.piecewiseLinear f (q i).1)
  have hz'_mem : z' ∈ convexHull ℝ (sampledGraphSet f P) :=
    (convex_convexHull ℝ _).sum_mem (fun i _ ↦ hw0 i) hw1
      (fun i _ ↦ mem_convexHull_sampledGraphSet_piecewiseLinear f P (ht i).1)
  have hfst : z'.1 = z.1 := by
    rw [← hsum]
    simp [z', Prod.fst_sum]
  have hsnd : |z'.2 - z.2| ≤ (Z / 8) * P.mesh ^ 2 := by
    have hdiff : z'.2 - z.2 = ∑ i, w i * (P.piecewiseLinear f (q i).1 - f (q i).1) := by
      rw [← hsum]
      simp only [z', Prod.snd_sum, Prod.smul_snd, smul_eq_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [(ht i).2, mul_sub]
    rw [hdiff]
    calc
      |∑ i, w i * (P.piecewiseLinear f (q i).1 - f (q i).1)|
          ≤ ∑ i, |w i * (P.piecewiseLinear f (q i).1 - f (q i).1)| :=
        Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i, w i * |f (q i).1 - P.piecewiseLinear f (q i).1| := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [abs_mul, abs_of_nonneg (hw0 i), abs_sub_comm]
      _ ≤ ∑ i, w i * ((Z / 8) * P.mesh ^ 2) := by
        refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (hw0 i)
        exact abs_sub_piecewiseLinear_le_of_bdd_secondDeriv P hf hf' hf'' hZ (ht i).1
      _ = (Z / 8) * P.mesh ^ 2 := by
        rw [← Finset.sum_mul, hw1, one_mul]
  have hdist : dist z z' ≤ (Z / 8) * P.mesh ^ 2 := by
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, hfst, sub_self, abs_zero, abs_sub_comm]
    exact max_le ((abs_nonneg _).trans hsnd) hsnd
  exact ⟨z', hz'_mem, hfst, hsnd, hdist⟩

/-- Sharp $C^2$ Hausdorff distance bound between the convex hull of the graph of `f` on
`Set.Icc a b` and the convex hull of the sampled graph along `P`. -/
theorem hausdorffDist_convexHull_graph_sampled_le {a b : ℝ}
    (P : IntervalSubdivision a b) {f f' f'' : ℝ → ℝ} (hf : ContinuousOn f (Icc a b))
    (hf' : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x)
    (hf'' : ∀ x ∈ Ioo a b, HasDerivAt f' (f'' x) x)
    {Z : ℝ} (hZ : ∀ x ∈ Ioo a b, |f'' x| ≤ Z) :
    Metric.hausdorffDist (convexHull ℝ (graphSet f (Icc a b)))
      (convexHull ℝ (sampledGraphSet f P)) ≤ (Z / 8) * P.mesh ^ 2 := by
  have hnonneg : 0 ≤ (Z / 8) * P.mesh ^ 2 := nonneg_bound_of_bdd_secondDeriv P hZ
  refine Metric.hausdorffDist_le_of_mem_dist hnonneg ?_ ?_
  · intro z hz
    rcases exists_mem_convexHull_sampledGraphSet_dist_le P hf hf' hf'' hZ hz with
      ⟨z', hz', -, -, hdist⟩
    exact ⟨z', hz', hdist⟩
  · intro z hz
    exact ⟨z, convexHull_sampledGraphSet_subset f P hz, by simpa only [dist_self]⟩

/-- Uniform-grid corollary of `hausdorffDist_convexHull_graph_sampled_le` for `M ≥ 2` nodes. -/
theorem hausdorffDist_convexHull_graph_uniform_sampled_le {a b : ℝ} (hab : a ≤ b)
    {M : ℕ} (hM : 2 ≤ M) {f f' f'' : ℝ → ℝ} (hf : ContinuousOn f (Icc a b))
    (hf' : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x)
    (hf'' : ∀ x ∈ Ioo a b, HasDerivAt f' (f'' x) x)
    {Z : ℝ} (hZ : ∀ x ∈ Ioo a b, |f'' x| ≤ Z) :
    Metric.hausdorffDist (convexHull ℝ (graphSet f (Icc a b)))
      (convexHull ℝ (sampledGraphSet f
        (IntervalSubdivision.uniform hab (M - 1) (Nat.sub_pos_of_lt hM)))) ≤
      (Z / 8) * ((b - a) / ((M : ℝ) - 1)) ^ 2 := by
  have h1 : 1 ≤ M := le_trans (by decide : 1 ≤ 2) hM
  have hcast : ((M - 1 : ℕ) : ℝ) = (M : ℝ) - 1 := by
    rw [Nat.cast_sub h1, Nat.cast_one]
  simpa only [IntervalSubdivision.mesh_uniform, hcast] using
    hausdorffDist_convexHull_graph_sampled_le
      (IntervalSubdivision.uniform hab (M - 1) (Nat.sub_pos_of_lt hM)) hf hf' hf'' hZ

/-- Canonical `ℝ`-linear embedding of `ℝ × ℝ` into `EuclideanSpace ℝ (Fin 2)`. -/
def prodToEuclid2 : ℝ × ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun p := !₂[p.1, p.2]
  map_add' p q := by
    ext i
    fin_cases i <;> simp
  map_smul' c p := by
    ext i
    fin_cases i <;> simp

/-- Definitional expansion of `NumericalAnalysis.prodToEuclid2`. -/
theorem prodToEuclid2_def :
    prodToEuclid2 =
      { toFun := fun p : ℝ × ℝ ↦ !₂[p.1, p.2]
        map_add' := fun p q ↦ by ext i; fin_cases i <;> simp
        map_smul' := fun c p ↦ by ext i; fin_cases i <;> simp } := by rfl

@[simp, grind =]
theorem prodToEuclid2_apply (p : ℝ × ℝ) : prodToEuclid2 p = !₂[p.1, p.2] := by rfl

/-- Graph of `f : ℝ → ℝ` over `s : Set ℝ` embedded in `EuclideanSpace ℝ (Fin 2)`. -/
def euclidGraphSet (f : ℝ → ℝ) (s : Set ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  (fun t ↦ !₂[t, f t]) '' s

/-- Definitional expansion of `NumericalAnalysis.euclidGraphSet`. -/
theorem euclidGraphSet_def (f : ℝ → ℝ) (s : Set ℝ) :
    euclidGraphSet f s = (fun t ↦ !₂[t, f t]) '' s := by rfl

@[simp, grind =]
theorem mem_euclidGraphSet_iff {f : ℝ → ℝ} {s : Set ℝ} {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ euclidGraphSet f s ↔ p 0 ∈ s ∧ f (p 0) = p 1 := by
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨ht, rfl⟩
  · rintro ⟨ht, hft⟩
    refine ⟨p 0, ht, ?_⟩
    ext i
    fin_cases i
    · rfl
    · exact hft

/-- Image characterization of `euclidGraphSet` via `prodToEuclid2`. -/
theorem euclidGraphSet_eq_image (f : ℝ → ℝ) (s : Set ℝ) :
    euclidGraphSet f s = prodToEuclid2 '' graphSet f s := by
  ext p
  simp only [mem_euclidGraphSet_iff, mem_image, mem_graphSet_iff, prodToEuclid2_apply]
  constructor
  · rintro ⟨hp0, hp1⟩
    refine ⟨(p 0, p 1), ⟨hp0, hp1⟩, ?_⟩
    ext i
    fin_cases i <;> rfl
  · rintro ⟨q, ⟨hq1, hq2⟩, rfl⟩
    exact ⟨hq1, hq2⟩

/-- If `s` is nonempty, then `euclidGraphSet f s` is nonempty. -/
theorem nonempty_euclidGraphSet (f : ℝ → ℝ) {s : Set ℝ} (hs : s.Nonempty) :
    (euclidGraphSet f s).Nonempty := by
  rcases hs with ⟨t, ht⟩
  exact ⟨!₂[t, f t], mem_euclidGraphSet_iff.mpr ⟨ht, rfl⟩⟩

/-- Sampled nodal graph of `f : ℝ → ℝ` along `P : IntervalSubdivision a b` embedded in
`EuclideanSpace ℝ (Fin 2)`. -/
def euclidSampledGraphSet {a b : ℝ} (f : ℝ → ℝ) (P : IntervalSubdivision a b) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  (fun j : Fin (P.n + 1) ↦ !₂[P.pts j, f (P.pts j)]) '' Set.univ

/-- Definitional expansion of `NumericalAnalysis.euclidSampledGraphSet`. -/
theorem euclidSampledGraphSet_def {a b : ℝ} (f : ℝ → ℝ) (P : IntervalSubdivision a b) :
    euclidSampledGraphSet f P =
      (fun j : Fin (P.n + 1) ↦ !₂[P.pts j, f (P.pts j)]) '' Set.univ := by rfl

@[simp, grind =]
theorem mem_euclidSampledGraphSet_iff {a b : ℝ} {f : ℝ → ℝ}
    {P : IntervalSubdivision a b} {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ euclidSampledGraphSet f P ↔
      ∃ j : Fin (P.n + 1), P.pts j = p 0 ∧ f (P.pts j) = p 1 := by
  constructor
  · rintro ⟨j, _, rfl⟩
    exact ⟨j, rfl, rfl⟩
  · rintro ⟨j, h1, h2⟩
    refine ⟨j, Set.mem_univ j, ?_⟩
    ext i
    fin_cases i
    · exact h1
    · exact h2

/-- Image characterization of `euclidSampledGraphSet` via `prodToEuclid2`. -/
theorem euclidSampledGraphSet_eq_image {a b : ℝ} (f : ℝ → ℝ) (P : IntervalSubdivision a b) :
    euclidSampledGraphSet f P = prodToEuclid2 '' sampledGraphSet f P := by
  ext p
  simp only [mem_euclidSampledGraphSet_iff, mem_image, mem_sampledGraphSet_iff,
    prodToEuclid2_apply]
  constructor
  · rintro ⟨j, hj1, hj2⟩
    refine ⟨(P.pts j, f (P.pts j)), ⟨j, rfl, rfl⟩, ?_⟩
    ext i
    fin_cases i
    · exact hj1
    · exact hj2
  · rintro ⟨q, ⟨j, hj1, hj2⟩, rfl⟩
    exact ⟨j, hj1, hj2⟩

/-- Every Euclidean sampled graph is nonempty. -/
theorem nonempty_euclidSampledGraphSet {a b : ℝ} (f : ℝ → ℝ) (P : IntervalSubdivision a b) :
    (euclidSampledGraphSet f P).Nonempty :=
  ⟨!₂[P.pts 0, f (P.pts 0)], mem_euclidSampledGraphSet_iff.mpr ⟨0, rfl, rfl⟩⟩

/-- The Euclidean sampled graph along `P` is contained in `euclidGraphSet f (Set.Icc a b)`. -/
theorem euclidSampledGraphSet_subset_euclidGraphSet {a b : ℝ} (f : ℝ → ℝ)
    (P : IntervalSubdivision a b) : euclidSampledGraphSet f P ⊆ euclidGraphSet f (Icc a b) := by
  intro p hp
  rcases mem_euclidSampledGraphSet_iff.mp hp with ⟨j, h1, h2⟩
  exact mem_euclidGraphSet_iff.mpr ⟨h1 ▸ P.pts_mem_Icc j, h1 ▸ h2⟩

/-- The convex hull of `euclidSampledGraphSet f P` is contained in the convex hull of
`euclidGraphSet f (Set.Icc a b)`. -/
theorem convexHull_euclidSampledGraphSet_subset {a b : ℝ} (f : ℝ → ℝ)
    (P : IntervalSubdivision a b) :
    convexHull ℝ (euclidSampledGraphSet f P) ⊆ convexHull ℝ (euclidGraphSet f (Icc a b)) :=
  convexHull_mono (euclidSampledGraphSet_subset_euclidGraphSet f P)

/-- Sharp $C^2$ Hausdorff distance bound in the Euclidean plane `EuclideanSpace ℝ (Fin 2)`
between the convex hull of the graph of `f` on `Set.Icc a b` and the convex hull of its sampled
nodal graph along `P`. -/
theorem hausdorffDist_convexHull_euclidGraph_sampled_le {a b : ℝ}
    (P : IntervalSubdivision a b) {f f' f'' : ℝ → ℝ} (hf : ContinuousOn f (Icc a b))
    (hf' : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x)
    (hf'' : ∀ x ∈ Ioo a b, HasDerivAt f' (f'' x) x)
    {Z : ℝ} (hZ : ∀ x ∈ Ioo a b, |f'' x| ≤ Z) :
    Metric.hausdorffDist (convexHull ℝ (euclidGraphSet f (Icc a b)))
      (convexHull ℝ (euclidSampledGraphSet f P)) ≤ (Z / 8) * P.mesh ^ 2 := by
  have hnonneg : 0 ≤ (Z / 8) * P.mesh ^ 2 := nonneg_bound_of_bdd_secondDeriv P hZ
  refine Metric.hausdorffDist_le_of_mem_dist hnonneg ?_ ?_
  · intro u hu
    rw [euclidGraphSet_eq_image, ← prodToEuclid2.image_convexHull] at hu
    rcases hu with ⟨z, hz, rfl⟩
    rcases exists_mem_convexHull_sampledGraphSet_dist_le P hf hf' hf'' hZ hz with
      ⟨z', hz', hfst, hsnd, -⟩
    refine ⟨prodToEuclid2 z', ?_, ?_⟩
    · rw [euclidSampledGraphSet_eq_image, ← prodToEuclid2.image_convexHull]
      exact ⟨z', hz', rfl⟩
    · rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
      simp only [prodToEuclid2_apply, Matrix.cons_val_zero, Matrix.cons_val_one, hfst,
        dist_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add,
        Real.dist_eq, Real.sqrt_sq_eq_abs, abs_abs]
      rwa [abs_sub_comm]
  · intro u hu
    exact ⟨u, convexHull_euclidSampledGraphSet_subset f P hu, by simpa only [dist_self]⟩

/-- Uniform-grid corollary of `hausdorffDist_convexHull_euclidGraph_sampled_le` for `M ≥ 2`
nodes. -/
theorem hausdorffDist_convexHull_euclidGraph_uniform_sampled_le {a b : ℝ} (hab : a ≤ b)
    {M : ℕ} (hM : 2 ≤ M) {f f' f'' : ℝ → ℝ} (hf : ContinuousOn f (Icc a b))
    (hf' : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x)
    (hf'' : ∀ x ∈ Ioo a b, HasDerivAt f' (f'' x) x)
    {Z : ℝ} (hZ : ∀ x ∈ Ioo a b, |f'' x| ≤ Z) :
    Metric.hausdorffDist (convexHull ℝ (euclidGraphSet f (Icc a b)))
      (convexHull ℝ (euclidSampledGraphSet f
        (IntervalSubdivision.uniform hab (M - 1) (Nat.sub_pos_of_lt hM)))) ≤
      (Z / 8) * ((b - a) / ((M : ℝ) - 1)) ^ 2 := by
  have h1 : 1 ≤ M := le_trans (by decide : 1 ≤ 2) hM
  have hcast : ((M - 1 : ℕ) : ℝ) = (M : ℝ) - 1 := by
    rw [Nat.cast_sub h1, Nat.cast_one]
  simpa only [IntervalSubdivision.mesh_uniform, hcast] using
    hausdorffDist_convexHull_euclidGraph_sampled_le
      (IntervalSubdivision.uniform hab (M - 1) (Nat.sub_pos_of_lt hM)) hf hf' hf'' hZ

end HausdorffBounds

/-! ### Sharpness and non-vacuity witnesses -/

section Witnesses

/-- Exact sharpness and non-vacuity witness on `[0, 1]` with `M = 2` nodes (`n = 1` cell): for
`f t = t * (t - 1)`, the second derivative is constantly `2`, the `1`-cell uniform interpolant
vanishes identically, the midpoint error is `1 / 4 = (2 / 8) * P.mesh ^ 2`, and the Hausdorff
distance between the convex hull of the graph and the convex hull of the sampled graph attains
equality `1 / 4`. -/
theorem secantError_quadratic_sharp_witness :
    let f : ℝ → ℝ := fun t ↦ t * (t - 1)
    let P := IntervalSubdivision.uniform (by norm_num : (0 : ℝ) ≤ 1) (2 - 1)
      (Nat.sub_pos_of_lt (by decide : 2 ≤ 2))
    ContinuousOn f (Icc 0 1) ∧
      (∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt f (2 * x - 1) x) ∧
      (∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt (fun t ↦ 2 * t - 1) 2 x) ∧
      (∀ x ∈ Ioo (0 : ℝ) 1, |(2 : ℝ)| ≤ 2) ∧
      P.mesh = 1 ∧
      P.piecewiseLinear f (1 / 2) = 0 ∧
      |f (1 / 2) - P.piecewiseLinear f (1 / 2)| = 1 / 4 ∧
      (2 / 8 : ℝ) * P.mesh ^ 2 = 1 / 4 ∧
      Metric.hausdorffDist (convexHull ℝ (graphSet f (Icc 0 1)))
        (convexHull ℝ (sampledGraphSet f P)) = 1 / 4 := by
  intro f P
  have hf_cont : ContinuousOn f (Icc 0 1) := by fun_prop
  have hf' : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt f (2 * x - 1) x := fun x _ ↦ by
    have hmul := (hasDerivAt_id' x).mul ((hasDerivAt_id' x).sub_const 1)
    convert hmul using 1
    ring
  have hf'' : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt (fun t ↦ 2 * t - 1) 2 x := fun x _ ↦ by
    simpa using ((hasDerivAt_id' x).const_mul 2).sub_const 1
  have hZ : ∀ x ∈ Ioo (0 : ℝ) 1, |(2 : ℝ)| ≤ 2 := fun _ _ ↦ by norm_num
  have hmesh : P.mesh = 1 := by
    dsimp only [P]
    rw [IntervalSubdivision.mesh_uniform]
    norm_num
  have hPn : P.n = 1 := by
    dsimp only [P]
    rw [IntervalSubdivision.uniform_n]
  let i0 : Fin P.n := ⟨0, P.hn⟩
  have h0 : P.pts i0.castSucc = 0 := by
    have hi0c : i0.castSucc = 0 := Fin.ext rfl
    rw [hi0c, P.pts_zero]
  have h1 : P.pts i0.succ = 1 := by
    have hi0s : i0.succ = Fin.last P.n := Fin.ext (by simp [i0, hPn])
    rw [hi0s, P.pts_last]
  have hPL : P.piecewiseLinear f (1 / 2) = 0 := by
    have hmem : (1 / 2 : ℝ) ∈ Icc (P.pts i0.castSucc) (P.pts i0.succ) := by
      rw [h0, h1]
      constructor <;> norm_num
    rw [P.piecewiseLinear_eq_lineMap f i0 hmem, h0, h1]
    simp [f]
  have herr : |f (1 / 2) - P.piecewiseLinear f (1 / 2)| = 1 / 4 := by
    rw [hPL]
    dsimp only [f]
    norm_num
  have hrhs : (2 / 8 : ℝ) * P.mesh ^ 2 = 1 / 4 := by
    rw [hmesh]
    norm_num
  have hupper :
      Metric.hausdorffDist (convexHull ℝ (graphSet f (Icc 0 1)))
        (convexHull ℝ (sampledGraphSet f P)) ≤ 1 / 4 := by
    calc
      Metric.hausdorffDist (convexHull ℝ (graphSet f (Icc 0 1)))
          (convexHull ℝ (sampledGraphSet f P))
          ≤ (2 / 8 : ℝ) * P.mesh ^ 2 :=
        hausdorffDist_convexHull_graph_sampled_le P hf_cont hf' hf'' hZ
      _ = 1 / 4 := hrhs
  have hlower :
      1 / 4 ≤ Metric.hausdorffDist (convexHull ℝ (graphSet f (Icc 0 1)))
        (convexHull ℝ (sampledGraphSet f P)) := by
    let S : Set (ℝ × ℝ) := convexHull ℝ (graphSet f (Icc 0 1))
    let T : Set (ℝ × ℝ) := convexHull ℝ (sampledGraphSet f P)
    have hT_ne : T.Nonempty := (nonempty_sampledGraphSet f P).convexHull
    have hT_snd : ∀ y ∈ T, y.2 = 0 := by
      have hsub : sampledGraphSet f P ⊆ {y : ℝ × ℝ | y.2 = 0} := by
        intro y hy
        rcases mem_sampledGraphSet_iff.mp hy with ⟨j, -, hj⟩
        change y.2 = 0
        rw [← hj]
        rcases Nat.eq_zero_or_pos j.val with hj0 | hjpos
        · have hj' : j = 0 := Fin.ext hj0
          rw [hj', P.pts_zero]
          simp [f]
        · have hj' : j = Fin.last P.n :=
            Fin.ext (by simp only [Fin.val_last]; have := j.isLt; omega)
          rw [hj', P.pts_last]
          simp [f]
      have hconv : Convex ℝ {y : ℝ × ℝ | y.2 = 0} := fun x hx y hy a b _ _ _ ↦ by
        simp only [mem_ofPred_eq, Prod.snd_add, Prod.smul_snd, smul_eq_mul] at hx hy ⊢
        simp [hx, hy]
      exact fun y hy ↦ convexHull_min hsub hconv hy
    have hpt_mem : ((1 / 2 : ℝ), (-1 / 4 : ℝ)) ∈ S := by
      refine subset_convexHull ℝ _ (mem_graphSet_iff.mpr ⟨⟨by norm_num, by norm_num⟩, ?_⟩)
      dsimp only [f]
      norm_num
    have hinf : (1 / 4 : ℝ) ≤ Metric.infDist ((1 / 2 : ℝ), (-1 / 4 : ℝ)) T := by
      refine (Metric.le_infDist hT_ne).mpr fun y hy ↦ ?_
      rw [Prod.dist_eq, Real.dist_eq, hT_snd y hy]
      exact le_max_of_le_right (by norm_num)
    have hfin : Metric.hausdorffEDist S T ≠ ⊤ := by
      have hed : Metric.hausdorffEDist S T ≤ ENNReal.ofReal (1 / 4) := by
        refine Metric.hausdorffEDist_le_of_mem_edist ?_ ?_
        · intro z hz
          rcases exists_mem_convexHull_sampledGraphSet_dist_le P hf_cont hf' hf'' hZ hz with
            ⟨z', hz', -, -, hdist⟩
          refine ⟨z', hz', ?_⟩
          rw [edist_dist]
          exact ENNReal.ofReal_le_ofReal (hdist.trans_eq hrhs)
        · intro z hz
          exact ⟨z, convexHull_sampledGraphSet_subset f P hz, by simp⟩
      exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hed
    exact hinf.trans (Metric.infDist_le_hausdorffDist_of_mem hpt_mem hfin)
  exact ⟨hf_cont, hf', hf'', hZ, hmesh, hPL, herr, hrhs, le_antisymm hupper hlower⟩

/-- Non-vacuity and sharpness witness on `[0, 2]` with `M = 3` uniform nodes (`n = 2` cells,
mesh `1`): for `f t = t ^ 2` (`Z = 2`), the error at `t = 1 / 2` equals
`1 / 4 = (2 / 8) * ((2 - 0) / (3 - 1)) ^ 2`. -/
theorem secantError_uniform_three_nodes_witness :
    let f : ℝ → ℝ := fun t ↦ t ^ 2
    let P := IntervalSubdivision.uniform (by norm_num : (0 : ℝ) ≤ 2) (3 - 1)
      (Nat.sub_pos_of_lt (by decide : 2 ≤ 3))
    ContinuousOn f (Icc 0 2) ∧
      (∀ x ∈ Ioo (0 : ℝ) 2, HasDerivAt f (2 * x) x) ∧
      (∀ x ∈ Ioo (0 : ℝ) 2, HasDerivAt (fun t ↦ 2 * t) 2 x) ∧
      (∀ x ∈ Ioo (0 : ℝ) 2, |(2 : ℝ)| ≤ 2) ∧
      P.mesh = 1 ∧
      |f (1 / 2) - P.piecewiseLinear f (1 / 2)| = 1 / 4 ∧
      (2 / 8 : ℝ) * ((2 - 0) / ((3 : ℝ) - 1)) ^ 2 = 1 / 4 := by
  intro f P
  have hf_cont : ContinuousOn f (Icc 0 2) := by fun_prop
  have hf' : ∀ x ∈ Ioo (0 : ℝ) 2, HasDerivAt f (2 * x) x := fun x _ ↦ by
    have hmul : HasDerivAt (fun t : ℝ ↦ t * t) (1 * x + x * 1) x :=
      (hasDerivAt_id' x).mul (hasDerivAt_id' x)
    have hfun : (fun t : ℝ ↦ t * t) = f := funext fun t ↦ (sq t).symm
    rw [hfun] at hmul
    convert hmul using 1
    ring
  have hf'' : ∀ x ∈ Ioo (0 : ℝ) 2, HasDerivAt (fun t ↦ 2 * t) 2 x := fun x _ ↦ by
    simpa using (hasDerivAt_id' x).const_mul 2
  have hZ : ∀ x ∈ Ioo (0 : ℝ) 2, |(2 : ℝ)| ≤ 2 := fun _ _ ↦ by norm_num
  have hmesh : P.mesh = 1 := by
    dsimp only [P]
    rw [IntervalSubdivision.mesh_uniform]
    norm_num
  let i0 : Fin P.n := ⟨0, P.hn⟩
  have h0 : P.pts i0.castSucc = 0 := by
    have hi0c : i0.castSucc = 0 := Fin.ext rfl
    rw [hi0c, P.pts_zero]
  have h1 : P.pts i0.succ = 1 := by
    have hi : i0.succ = (1 : Fin ((3 - 1) + 1)) := by
      ext
      simp [i0]
    rw [congrArg P.pts hi]
    dsimp only [P]
    rw [IntervalSubdivision.uniform_pts]
    norm_num
  have hmem : (1 / 2 : ℝ) ∈ Icc (P.pts i0.castSucc) (P.pts i0.succ) := by
    rw [h0, h1]
    constructor <;> norm_num
  have hPL : P.piecewiseLinear f (1 / 2) = 1 / 2 := by
    rw [P.piecewiseLinear_eq_lineMap f i0 hmem, h0, h1]
    simp [f, AffineMap.lineMap_apply_module]
  have herr : |f (1 / 2) - P.piecewiseLinear f (1 / 2)| = 1 / 4 := by
    rw [hPL]
    dsimp only [f]
    norm_num
  have hrhs : (2 / 8 : ℝ) * ((2 - 0) / ((3 : ℝ) - 1)) ^ 2 = 1 / 4 := by norm_num
  exact ⟨hf_cont, hf', hf'', hZ, hmesh, herr, hrhs⟩

end Witnesses

end NumericalAnalysis

end
