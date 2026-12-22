module

public import PaperLib.Analysis.TwoEndsFurstenberg.TubeGeometry
public import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# Continuum $(s, t)$-Furstenberg Sets and Bush Dimension Bounds

This module develops the continuum theory of directional $(s, t)$-Furstenberg sets and centered
bush $(s, t)$-Furstenberg sets in real inner product spaces $E$ (`s, t: ℝ≥0∞`), establishing
parameter monotonicity, affine-isometric invariances, sharp line and sphere Hausdorff dimension
formulas, the continuum radial bush dimension lower bound $\max(s, t) \le \dim_{\mathrm{H}}(F)$
for $s > 0$ (together with sharpness at $s = 0$), and domain-authentic positive and negative
witnesses in finite-dimensional Euclidean spaces.

## Main declarations

- `MeasureTheory.IsFurstenbergSet`: subset $F \subseteq E$ admitting a nonempty direction set
  $\Omega \subseteq S(0, 1)$ with $t \le \dim_{\mathrm{H}}(\Omega)$ such that every $v \in \Omega$
  has a line $\ell(p, v)$ satisfying $s \le \dim_{\mathrm{H}}(F \cap \ell(p, v))$.
- `MeasureTheory.IsBushFurstenbergSet`: bush $(s, t)$-Furstenberg set centered at $z \in E$, where
  every line $\ell(z, v)$ ($v \in \Omega$) passes through the common center $z$.
- `MeasureTheory.IsBushFurstenbergSet.isFurstenbergSet`, `MeasureTheory.IsFurstenbergSet.mono`,
  `MeasureTheory.IsBushFurstenbergSet.mono`,
  `MeasureTheory.isFurstenbergSet_image_add_right_iff`,
  `MeasureTheory.isBushFurstenbergSet_image_add_right_iff`,
  `MeasureTheory.isFurstenbergSet_image_smul_iff`,
  `MeasureTheory.isBushFurstenbergSet_image_smul_iff`,
  `LinearIsometryEquiv.isFurstenbergSet_image_iff`,
  `LinearIsometryEquiv.isBushFurstenbergSet_image_iff`: bush-to-directional implication,
  monotonicity in $F$ and antitonicity in $(s, t)$, and invariance under translations, nonzero
  scalar dilations, and linear isometric equivalences.
- `MeasureTheory.dimH_lineThrough`, `MeasureTheory.IsFurstenbergSet.le_dimH`,
  `MeasureTheory.IsFurstenbergSet.le_one`, `MeasureTheory.dimH_unitSphere_le`,
  `MeasureTheory.dimH_sphere_eq`, `MeasureTheory.IsFurstenbergSet.one_le_finrank`,
  `MeasureTheory.IsFurstenbergSet.le_finrank_sub_one`: Hausdorff dimension of affine lines and
  Euclidean spheres, and sharp parameter range bounds $s \le \min(\dim_{\mathrm{H}}(F), 1)$ and
  $t \le \mathrm{finrank}_{\mathbb{R}} E - 1$.
- `MeasureTheory.IsBushFurstenbergSet.max_le_dimH`,
  `MeasureTheory.isBushFurstenbergSet_singleton_zero_left`,
  `MeasureTheory.isBushFurstenbergSet_singleton_and_dimH_lt`: continuum radial bush bound
  $\max(s, t) \le \dim_{\mathrm{H}}(F)$ for $s > 0$ in arbitrary real inner product spaces, and
  singleton counterexample at $s = 0$.
- `MeasureTheory.isBushFurstenbergSet_closedBall`, `MeasureTheory.isFurstenbergSet_closedBall`,
  `MeasureTheory.isBushFurstenbergSet_lineThrough`,
  `MeasureTheory.isFurstenbergSet_lineThrough_zero`,
  `MeasureTheory.not_isFurstenbergSet_lineThrough_of_pos`,
  `MeasureTheory.not_isBushFurstenbergSet_lineThrough_of_pos`,
  `MeasureTheory.exists_isBushFurstenbergSet_euclideanSpace`,
  `MeasureTheory.exists_not_isFurstenbergSet_euclideanSpace`,
  `MeasureTheory.exists_not_isBushFurstenbergSet_euclideanSpace`: closed unit ball positive
  witness, single-line negative witnesses for $s > 0, t > 0$, and nontrivial witnesses on
  `EuclideanSpace ℝ (Fin 2)`.

## Source correspondence

-
  `MeasureTheory.IsFurstenbergSet`,
  `MeasureTheory.IsBushFurstenbergSet`,
  `MeasureTheory.dimH_sphere_eq`,
  `MeasureTheory.IsBushFurstenbergSet.max_le_dimH`
-
  `MeasureTheory.IsFurstenbergSet`,
  `MeasureTheory.isFurstenbergSet_def`,
  `MeasureTheory.isFurstenbergSet_iff`,
  `MeasureTheory.IsBushFurstenbergSet`,
  `MeasureTheory.isBushFurstenbergSet_def`,
  `MeasureTheory.isBushFurstenbergSet_iff`
-
  `MeasureTheory.IsBushFurstenbergSet.isFurstenbergSet`,
  `MeasureTheory.IsFurstenbergSet.mono`,
  `MeasureTheory.IsBushFurstenbergSet.mono`,
  `MeasureTheory.IsFurstenbergSet.image_add_right`,
  `MeasureTheory.isFurstenbergSet_image_add_right_iff`,
  `MeasureTheory.IsBushFurstenbergSet.image_add_right`,
  `MeasureTheory.isBushFurstenbergSet_image_add_right_iff`,
  `MeasureTheory.IsFurstenbergSet.image_smul`,
  `MeasureTheory.isFurstenbergSet_image_smul_iff`,
  `MeasureTheory.IsBushFurstenbergSet.image_smul`,
  `MeasureTheory.isBushFurstenbergSet_image_smul_iff`,
  `MeasureTheory.IsFurstenbergSet.image_linearIsometryEquiv`,
  `MeasureTheory.IsBushFurstenbergSet.image_linearIsometryEquiv`,
  `LinearIsometryEquiv.isFurstenbergSet_image_iff`,
  `LinearIsometryEquiv.isBushFurstenbergSet_image_iff`,
  `MeasureTheory.dimH_lineThrough`,
  `MeasureTheory.IsFurstenbergSet.le_dimH`,
  `MeasureTheory.IsFurstenbergSet.le_one`,
  `MeasureTheory.dimH_unitSphere_le`,
  `MeasureTheory.dimH_sphere_eq`,
  `MeasureTheory.IsFurstenbergSet.one_le_finrank`,
  `MeasureTheory.IsFurstenbergSet.le_finrank_sub_one`
-
  `MeasureTheory.IsBushFurstenbergSet.max_le_dimH`,
  `MeasureTheory.isBushFurstenbergSet_singleton_zero_left`,
  `MeasureTheory.isBushFurstenbergSet_singleton_and_dimH_lt`
-
  `MeasureTheory.isBushFurstenbergSet_closedBall`,
  `MeasureTheory.isFurstenbergSet_closedBall`,
  `MeasureTheory.isBushFurstenbergSet_lineThrough`,
  `MeasureTheory.isFurstenbergSet_lineThrough_zero`,
  `MeasureTheory.not_isFurstenbergSet_lineThrough_of_pos`,
  `MeasureTheory.not_isBushFurstenbergSet_lineThrough_of_pos`,
  `MeasureTheory.exists_isBushFurstenbergSet_euclideanSpace`,
  `MeasureTheory.exists_not_isFurstenbergSet_euclideanSpace`,
  `MeasureTheory.exists_not_isBushFurstenbergSet_euclideanSpace`
-/

@[expose] public section

open Set
open scoped ENNReal InnerProductSpace NNReal Topology

namespace MeasureTheory

/-! ### Private affine-metric helpers -/

section NormedHelpers

private lemma image_add_right_lineThrough {E : Type*} [AddCommGroup E] [Module ℝ E]
    (a p v : E) :
    (· + a) '' Metric.lineThrough p v = Metric.lineThrough (p + a) v := by
  ext y
  simp only [mem_image, Metric.mem_lineThrough_iff]
  constructor
  · rintro ⟨_, ⟨τ, rfl⟩, rfl⟩
    exact ⟨τ, by abel⟩
  · rintro ⟨τ, rfl⟩
    exact ⟨p + τ • v, ⟨τ, rfl⟩, by abel⟩

private lemma dimH_image_add_right {E : Type*} [NormedAddCommGroup E] (a : E) (S : Set E) :
    dimH ((· + a) '' S) = dimH S :=
  (IsometryEquiv.addRight a).dimH_image S

private lemma image_smul_lineThrough {E : Type*} [AddCommGroup E] [Module ℝ E]
    {c : ℝ} (hc : c ≠ 0) (p v : E) :
    (c • ·) '' Metric.lineThrough p v = Metric.lineThrough (c • p) v := by
  ext y
  simp only [mem_image, Metric.mem_lineThrough_iff]
  constructor
  · rintro ⟨_, ⟨τ, rfl⟩, rfl⟩
    exact ⟨c * τ, by rw [smul_add, smul_smul]⟩
  · rintro ⟨τ, rfl⟩
    refine ⟨p + (c⁻¹ * τ) • v, ⟨c⁻¹ * τ, rfl⟩, ?_⟩
    rw [smul_add, smul_smul, mul_inv_cancel_left₀ hc]

private lemma dimH_image_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {c : ℝ} (hc : c ≠ 0) (S : Set E) :
    dimH ((c • ·) '' S) = dimH S := by
  have hlip : ∀ a : ℝ, LipschitzWith ⟨|a|, abs_nonneg a⟩ (fun x : E ↦ a • x) := fun a ↦
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs]
      exact le_rfl
  refine le_antisymm ((hlip c).dimH_image_le S) ?_
  have hinv : (c⁻¹ • ·) '' ((c • ·) '' S) = S := by
    ext x
    simp [inv_smul_smul₀ hc]
  simpa only [hinv] using (hlip c⁻¹).dimH_image_le ((c • ·) '' S)

private lemma isometry_add_smul_unit {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v : E} (hv : ‖v‖ = 1) (p : E) :
    Isometry (fun τ : ℝ ↦ p + τ • v) :=
  Isometry.of_dist_eq fun τ₁ τ₂ ↦ by
    rw [dist_eq_norm, add_sub_add_left_eq_sub, ← sub_smul, norm_smul, Real.norm_eq_abs, hv,
      mul_one, Real.dist_eq]

private lemma lipschitzOnWith_norm_inv_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : ℝ} (hr : 0 < r) :
    LipschitzOnWith ⟨2 / r, by positivity⟩ (fun x : E ↦ ‖x‖⁻¹ • x) {x : E | r ≤ ‖x‖} := by
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
  have hx_pos : 0 < ‖x‖ := hr.trans_le hx
  have hy_pos : 0 < ‖y‖ := hr.trans_le hy
  simp only [dist_eq_norm]
  have hdecomp : ‖x‖⁻¹ • x - ‖y‖⁻¹ • y = ‖x‖⁻¹ • (x - y) + (‖x‖⁻¹ - ‖y‖⁻¹) • y := by
    rw [smul_sub, sub_smul]; abel
  have hterm₁ : ‖‖x‖⁻¹ • (x - y)‖ = ‖x - y‖ / ‖x‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hx_pos), inv_mul_eq_div]
  have hterm₂ : ‖(‖x‖⁻¹ - ‖y‖⁻¹) • y‖ ≤ ‖x - y‖ / ‖x‖ := by
    have hcalc : |‖x‖⁻¹ - ‖y‖⁻¹| * ‖y‖ = |‖x‖ - ‖y‖| / ‖x‖ := by
      rw [inv_sub_inv hx_pos.ne' hy_pos.ne', abs_div, abs_mul,
        abs_of_pos hx_pos, abs_of_pos hy_pos, abs_sub_comm]
      have hy_ne := hy_pos.ne'
      field_simp
    rw [norm_smul, Real.norm_eq_abs, hcalc]
    exact div_le_div_of_nonneg_right (abs_norm_sub_norm_le x y) hx_pos.le
  calc ‖‖x‖⁻¹ • x - ‖y‖⁻¹ • y‖
      ≤ ‖‖x‖⁻¹ • (x - y)‖ + ‖(‖x‖⁻¹ - ‖y‖⁻¹) • y‖ :=
        hdecomp ▸ norm_add_le _ _
    _ ≤ ‖x - y‖ / ‖x‖ + ‖x - y‖ / ‖x‖ := add_le_add hterm₁.le hterm₂
    _ = (2 / ‖x‖) * ‖x - y‖ := by ring
    _ ≤ (2 / r) * ‖x - y‖ :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left zero_le_two hr hx) (norm_nonneg _)

private lemma unitSphere_nonempty {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Nontrivial E] : (Metric.sphere (0 : E) 1).Nonempty := by
  obtain ⟨x, hx⟩ := exists_ne (0 : E)
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  refine ⟨‖x‖⁻¹ • x, ?_⟩
  rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hx_pos), inv_mul_cancel₀ hx_pos.ne']

end NormedHelpers

/-! ### Directional and bush $(s, t)$-Furstenberg sets -/

section InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A subset $F$ of a real inner product space $E$ is an $(s, t)$-Furstenberg set
($s, t \in [0, \infty]$) if there exists a nonempty direction set $\Omega \subseteq S(0, 1)$ with
$t \le \dim_{\mathrm{H}}(\Omega)$ such that for every $v \in \Omega$ there exists $p \in E$ with
$s \le \dim_{\mathrm{H}}(F \cap \ell(p, v))$. -/
def IsFurstenbergSet (s t : ℝ≥0∞) (F : Set E) : Prop :=
  ∃ Ω : Set E, Ω.Nonempty ∧ Ω ⊆ Metric.sphere (0 : E) 1 ∧ t ≤ dimH Ω ∧
    ∀ v ∈ Ω, ∃ p : E, s ≤ dimH (F ∩ Metric.lineThrough p v)

/-- Definitional equality unfolding `MeasureTheory.IsFurstenbergSet`. -/
lemma isFurstenbergSet_def (s t : ℝ≥0∞) (F : Set E) :
    IsFurstenbergSet s t F =
      (∃ Ω : Set E, Ω.Nonempty ∧ Ω ⊆ Metric.sphere (0 : E) 1 ∧ t ≤ dimH Ω ∧
        ∀ v ∈ Ω, ∃ p : E, s ≤ dimH (F ∩ Metric.lineThrough p v)) :=
  rfl

/-- Logical characterization of `MeasureTheory.IsFurstenbergSet` via a nonempty unit-sphere
direction set `Ω` of Hausdorff dimension at least `t` with `s`-dimensional line intersections. -/
@[simp, grind =]
lemma isFurstenbergSet_iff {s t : ℝ≥0∞} {F : Set E} :
    IsFurstenbergSet s t F ↔
      ∃ Ω : Set E, Ω.Nonempty ∧ Ω ⊆ Metric.sphere (0 : E) 1 ∧ t ≤ dimH Ω ∧
        ∀ v ∈ Ω, ∃ p : E, s ≤ dimH (F ∩ Metric.lineThrough p v) :=
  Iff.rfl

/-- A subset $F$ of a real inner product space $E$ is a bush $(s, t)$-Furstenberg set centered at
$z \in E$ ($s, t \in [0, \infty]$) if there exists a nonempty direction set
$\Omega \subseteq S(0, 1)$ with $t \le \dim_{\mathrm{H}}(\Omega)$ such that
$s \le \dim_{\mathrm{H}}(F \cap \ell(z, v))$ for every $v \in \Omega$. -/
def IsBushFurstenbergSet (s t : ℝ≥0∞) (z : E) (F : Set E) : Prop :=
  ∃ Ω : Set E, Ω.Nonempty ∧ Ω ⊆ Metric.sphere (0 : E) 1 ∧ t ≤ dimH Ω ∧
    ∀ v ∈ Ω, s ≤ dimH (F ∩ Metric.lineThrough z v)

/-- Definitional equality unfolding `MeasureTheory.IsBushFurstenbergSet`. -/
lemma isBushFurstenbergSet_def (s t : ℝ≥0∞) (z : E) (F : Set E) :
    IsBushFurstenbergSet s t z F =
      (∃ Ω : Set E, Ω.Nonempty ∧ Ω ⊆ Metric.sphere (0 : E) 1 ∧ t ≤ dimH Ω ∧
        ∀ v ∈ Ω, s ≤ dimH (F ∩ Metric.lineThrough z v)) :=
  rfl

/-- Logical characterization of `MeasureTheory.IsBushFurstenbergSet` via a nonempty unit-sphere
direction set `Ω` of Hausdorff dimension at least `t` whose lines through `z` meet `F` in
Hausdorff dimension at least `s`. -/
@[simp, grind =]
lemma isBushFurstenbergSet_iff {s t : ℝ≥0∞} {z : E} {F : Set E} :
    IsBushFurstenbergSet s t z F ↔
      ∃ Ω : Set E, Ω.Nonempty ∧ Ω ⊆ Metric.sphere (0 : E) 1 ∧ t ≤ dimH Ω ∧
        ∀ v ∈ Ω, s ≤ dimH (F ∩ Metric.lineThrough z v) :=
  Iff.rfl

/-! ### Monotonicity and affine-isometric invariances -/

/-- Every bush $(s, t)$-Furstenberg set centered at $z \in E$ is an $(s, t)$-Furstenberg set. -/
theorem IsBushFurstenbergSet.isFurstenbergSet {s t : ℝ≥0∞} {z : E} {F : Set E}
    (hF : IsBushFurstenbergSet s t z F) : IsFurstenbergSet s t F := by
  rcases hF with ⟨Ω, hne, hsph, ht, hlines⟩
  exact ⟨Ω, hne, hsph, ht, fun v hv ↦ ⟨z, hlines v hv⟩⟩

/-- `(s, t)`-Furstenberg sets are antitone in the dimension parameters `s`, `t` and monotone under
set inclusion `F ⊆ F'`. -/
theorem IsFurstenbergSet.mono {s s' t t' : ℝ≥0∞} {F F' : Set E}
    (hF : IsFurstenbergSet s t F) (hs : s' ≤ s) (ht : t' ≤ t) (hFF' : F ⊆ F') :
    IsFurstenbergSet s' t' F' := by
  rcases hF with ⟨Ω, hne, hsph, htΩ, hlines⟩
  refine ⟨Ω, hne, hsph, ht.trans htΩ, fun v hv ↦ ?_⟩
  rcases hlines v hv with ⟨p, hp⟩
  exact ⟨p, hs.trans (hp.trans (dimH_mono (inter_subset_inter_left _ hFF')))⟩

/-- Bush `(s, t)`-Furstenberg sets centered at `z` are antitone in `s`, `t` and monotone under set
inclusion `F ⊆ F'`. -/
theorem IsBushFurstenbergSet.mono {s s' t t' : ℝ≥0∞} {z : E} {F F' : Set E}
    (hF : IsBushFurstenbergSet s t z F) (hs : s' ≤ s) (ht : t' ≤ t) (hFF' : F ⊆ F') :
    IsBushFurstenbergSet s' t' z F' := by
  rcases hF with ⟨Ω, hne, hsph, htΩ, hlines⟩
  exact ⟨Ω, hne, hsph, ht.trans htΩ,
    fun v hv ↦ hs.trans ((hlines v hv).trans (dimH_mono (inter_subset_inter_left _ hFF')))⟩

/-- Translating an `(s, t)`-Furstenberg set by `a : E` yields an `(s, t)`-Furstenberg set. -/
theorem IsFurstenbergSet.image_add_right {s t : ℝ≥0∞} {F : Set E}
    (hF : IsFurstenbergSet s t F) (a : E) : IsFurstenbergSet s t ((· + a) '' F) := by
  rcases hF with ⟨Ω, hne, hsph, htΩ, hlines⟩
  refine ⟨Ω, hne, hsph, htΩ, fun v hv ↦ ?_⟩
  rcases hlines v hv with ⟨p, hp⟩
  refine ⟨p + a, ?_⟩
  rw [← image_add_right_lineThrough a p v, ← image_inter (add_left_injective a),
    dimH_image_add_right]
  exact hp

/-- Translation invariance of `(s, t)`-Furstenberg sets under `x ↦ x + a`. -/
theorem isFurstenbergSet_image_add_right_iff {s t : ℝ≥0∞} {F : Set E} (a : E) :
    IsFurstenbergSet s t ((· + a) '' F) ↔ IsFurstenbergSet s t F := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.image_add_right a⟩
  have himg : (· + -a) '' ((· + a) '' F) = F := by
    ext x
    simp
  rw [← himg]
  exact h.image_add_right (-a)

/-- Translating a bush `(s, t)`-Furstenberg set centered at `z` by `a : E` yields a bush
`(s, t)`-Furstenberg set centered at `z + a`. -/
theorem IsBushFurstenbergSet.image_add_right {s t : ℝ≥0∞} {z : E} {F : Set E}
    (hF : IsBushFurstenbergSet s t z F) (a : E) :
    IsBushFurstenbergSet s t (z + a) ((· + a) '' F) := by
  rcases hF with ⟨Ω, hne, hsph, htΩ, hlines⟩
  refine ⟨Ω, hne, hsph, htΩ, fun v hv ↦ ?_⟩
  rw [← image_add_right_lineThrough a z v, ← image_inter (add_left_injective a),
    dimH_image_add_right]
  exact hlines v hv

/-- Translation invariance of bush `(s, t)`-Furstenberg sets, sending center `z` to `z + a`. -/
theorem isBushFurstenbergSet_image_add_right_iff {s t : ℝ≥0∞} {z : E} {F : Set E} (a : E) :
    IsBushFurstenbergSet s t (z + a) ((· + a) '' F) ↔ IsBushFurstenbergSet s t z F := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.image_add_right a⟩
  have hz : z + a + -a = z := add_neg_cancel_right z a
  have himg : (· + -a) '' ((· + a) '' F) = F := by
    ext x
    simp
  rw [← hz, ← himg]
  exact h.image_add_right (-a)

/-- Scaling an `(s, t)`-Furstenberg set by a nonzero real scalar `c ≠ 0` yields an
`(s, t)`-Furstenberg set. -/
theorem IsFurstenbergSet.image_smul {s t : ℝ≥0∞} {F : Set E}
    (hF : IsFurstenbergSet s t F) {c : ℝ} (hc : c ≠ 0) :
    IsFurstenbergSet s t ((c • ·) '' F) := by
  rcases hF with ⟨Ω, hne, hsph, htΩ, hlines⟩
  refine ⟨Ω, hne, hsph, htΩ, fun v hv ↦ ?_⟩
  rcases hlines v hv with ⟨p, hp⟩
  refine ⟨c • p, ?_⟩
  rw [← image_smul_lineThrough hc p v, ← image_inter (smul_right_injective E hc),
    dimH_image_smul hc]
  exact hp

/-- Nonzero scalar dilation invariance of `(s, t)`-Furstenberg sets (`c ≠ 0`). -/
theorem isFurstenbergSet_image_smul_iff {s t : ℝ≥0∞} {F : Set E} {c : ℝ} (hc : c ≠ 0) :
    IsFurstenbergSet s t ((c • ·) '' F) ↔ IsFurstenbergSet s t F := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.image_smul hc⟩
  have himg : (c⁻¹ • ·) '' ((c • ·) '' F) = F := by
    ext x
    simp [inv_smul_smul₀ hc]
  rw [← himg]
  exact h.image_smul (inv_ne_zero hc)

/-- Scaling a bush `(s, t)`-Furstenberg set centered at `z` by `c ≠ 0` yields a bush
`(s, t)`-Furstenberg set centered at `c • z`. -/
theorem IsBushFurstenbergSet.image_smul {s t : ℝ≥0∞} {z : E} {F : Set E}
    (hF : IsBushFurstenbergSet s t z F) {c : ℝ} (hc : c ≠ 0) :
    IsBushFurstenbergSet s t (c • z) ((c • ·) '' F) := by
  rcases hF with ⟨Ω, hne, hsph, htΩ, hlines⟩
  refine ⟨Ω, hne, hsph, htΩ, fun v hv ↦ ?_⟩
  rw [← image_smul_lineThrough hc z v, ← image_inter (smul_right_injective E hc),
    dimH_image_smul hc]
  exact hlines v hv

/-- Nonzero scalar dilation invariance of bush `(s, t)`-Furstenberg sets (`c ≠ 0`), sending center
`z` to `c • z`. -/
theorem isBushFurstenbergSet_image_smul_iff {s t : ℝ≥0∞} {z : E} {F : Set E} {c : ℝ}
    (hc : c ≠ 0) :
    IsBushFurstenbergSet s t (c • z) ((c • ·) '' F) ↔ IsBushFurstenbergSet s t z F := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.image_smul hc⟩
  have hz : c⁻¹ • (c • z) = z := inv_smul_smul₀ hc z
  have himg : (c⁻¹ • ·) '' ((c • ·) '' F) = F := by
    ext x
    simp [inv_smul_smul₀ hc]
  rw [← hz, ← himg]
  exact h.image_smul (inv_ne_zero hc)

section LinearIsometryEquiv

variable {E' : Type*} [NormedAddCommGroup E'] [InnerProductSpace ℝ E']

private lemma image_linearIsometryEquiv_lineThrough (L : E ≃ₗᵢ[ℝ] E') (p v : E) :
    L '' Metric.lineThrough p v = Metric.lineThrough (L p) (L v) := by
  ext y
  simp only [mem_image, Metric.mem_lineThrough_iff]
  constructor
  · rintro ⟨_, ⟨τ, rfl⟩, rfl⟩
    exact ⟨τ, by rw [map_add, map_smul]⟩
  · rintro ⟨τ, rfl⟩
    exact ⟨p + τ • v, ⟨τ, rfl⟩, by rw [map_add, map_smul]⟩

/-- A linear isometric equivalence `L : E ≃ₗᵢ[ℝ] E'` maps `(s, t)`-Furstenberg sets to
`(s, t)`-Furstenberg sets. -/
theorem IsFurstenbergSet.image_linearIsometryEquiv {s t : ℝ≥0∞} {F : Set E}
    (hF : IsFurstenbergSet s t F) (L : E ≃ₗᵢ[ℝ] E') :
    IsFurstenbergSet s t (L '' F) := by
  rcases hF with ⟨Ω, hne, hsph, htΩ, hlines⟩
  refine ⟨L '' Ω, hne.image L, ?_, ?_, ?_⟩
  · rintro _ ⟨v, hv, rfl⟩
    have hv_norm : ‖v‖ = 1 := by simpa using hsph hv
    simp [L.norm_map, hv_norm]
  · rwa [L.isometry.dimH_image]
  · rintro _ ⟨v, hv, rfl⟩
    rcases hlines v hv with ⟨p, hp⟩
    refine ⟨L p, ?_⟩
    rwa [← image_linearIsometryEquiv_lineThrough L p v, ← image_inter L.injective,
      L.isometry.dimH_image]

/-- A linear isometric equivalence `L : E ≃ₗᵢ[ℝ] E'` maps bush `(s, t)`-Furstenberg sets centered
at `z` to bush `(s, t)`-Furstenberg sets centered at `L z`. -/
theorem IsBushFurstenbergSet.image_linearIsometryEquiv {s t : ℝ≥0∞} {z : E} {F : Set E}
    (hF : IsBushFurstenbergSet s t z F) (L : E ≃ₗᵢ[ℝ] E') :
    IsBushFurstenbergSet s t (L z) (L '' F) := by
  rcases hF with ⟨Ω, hne, hsph, htΩ, hlines⟩
  refine ⟨L '' Ω, hne.image L, ?_, ?_, ?_⟩
  · rintro _ ⟨v, hv, rfl⟩
    have hv_norm : ‖v‖ = 1 := by simpa using hsph hv
    simp [L.norm_map, hv_norm]
  · rwa [L.isometry.dimH_image]
  · rintro _ ⟨v, hv, rfl⟩
    rw [← image_linearIsometryEquiv_lineThrough L z v, ← image_inter L.injective,
      L.isometry.dimH_image]
    exact hlines v hv

/-- Linear isometric equivalences preserve `(s, t)`-Furstenberg sets in both directions. -/
theorem _root_.LinearIsometryEquiv.isFurstenbergSet_image_iff (L : E ≃ₗᵢ[ℝ] E')
    {s t : ℝ≥0∞} {F : Set E} :
    IsFurstenbergSet s t (L '' F) ↔ IsFurstenbergSet s t F := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.image_linearIsometryEquiv L⟩
  rw [← L.symm_image_image F]
  exact h.image_linearIsometryEquiv L.symm

/-- Linear isometric equivalences preserve bush `(s, t)`-Furstenberg sets in both directions,
sending center `z` to `L z`. -/
theorem _root_.LinearIsometryEquiv.isBushFurstenbergSet_image_iff (L : E ≃ₗᵢ[ℝ] E')
    {s t : ℝ≥0∞} {z : E} {F : Set E} :
    IsBushFurstenbergSet s t (L z) (L '' F) ↔ IsBushFurstenbergSet s t z F := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.image_linearIsometryEquiv L⟩
  have hz : L.symm (L z) = z := L.symm_apply_apply z
  rw [← hz, ← L.symm_image_image F]
  exact h.image_linearIsometryEquiv L.symm

end LinearIsometryEquiv

end InnerProductSpace

/-! ### Line dimension and universal parameter bounds -/

section LineDimension

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- In a real normed space `E`, for any unit vector `v : E` (`‖v‖ = 1`) and basepoint `p : E`,
the affine line `Metric.lineThrough p v` has Hausdorff dimension `1`. -/
theorem dimH_lineThrough {p v : E} (hv : ‖v‖ = 1) : dimH (Metric.lineThrough p v) = 1 := by
  have hline : Metric.lineThrough p v = (fun τ : ℝ ↦ p + τ • v) '' univ := by
    ext x
    simp [Metric.mem_lineThrough_iff, eq_comm]
  rw [hline, (isometry_add_smul_unit hv p).dimH_image, Real.dimH_univ]

end LineDimension

section BushAndBounds

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Every `(s, t)`-Furstenberg set `F ⊆ E` satisfies `s ≤ dimH F`. -/
theorem IsFurstenbergSet.le_dimH {s t : ℝ≥0∞} {F : Set E} (hF : IsFurstenbergSet s t F) :
    s ≤ dimH F := by
  rcases hF with ⟨Ω, ⟨v₀, hv₀⟩, _, _, hlines⟩
  rcases hlines v₀ hv₀ with ⟨p₀, hp₀⟩
  exact hp₀.trans (dimH_mono inter_subset_left)

/-- Every `(s, t)`-Furstenberg set `F ⊆ E` satisfies `s ≤ 1`. -/
theorem IsFurstenbergSet.le_one {s t : ℝ≥0∞} {F : Set E} (hF : IsFurstenbergSet s t F) :
    s ≤ 1 := by
  rcases hF with ⟨Ω, ⟨v₀, hv₀⟩, hsph, _, hlines⟩
  rcases hlines v₀ hv₀ with ⟨p₀, hp₀⟩
  have hv₀_norm : ‖v₀‖ = 1 := by simpa using hsph hv₀
  exact hp₀.trans ((dimH_mono inter_subset_right).trans_eq (dimH_lineThrough hv₀_norm))

/-! ### Continuum radial bush dimension bound -/

/-- **Continuum radial bush dimension bound.** In any real inner product space $E$, every bush
$(s, t)$-Furstenberg set $F \subseteq E$ centered at $z \in E$ with $s > 0$ satisfies
$\max(s, t) \le \dim_{\mathrm{H}}(F)$. -/
theorem IsBushFurstenbergSet.max_le_dimH {s t : ℝ≥0∞} {z : E} {F : Set E}
    (hF : IsBushFurstenbergSet s t z F) (hs : 0 < s) : max s t ≤ dimH F := by
  refine max_le hF.isFurstenbergSet.le_dimH ?_
  set F₀ : Set E := (· + -z) '' F
  have hdimF₀ : dimH F₀ = dimH F := dimH_image_add_right (-z) F
  have hF₀ : IsBushFurstenbergSet s t 0 F₀ := by
    have hz : z + -z = 0 := add_neg_cancel z
    simpa only [hz] using hF.image_add_right (-z)
  rcases hF₀ with ⟨Ω, _, hsph, htΩ, hlines⟩
  let π : E → E := fun x ↦ ‖x‖⁻¹ • x
  let A : ℕ → Set E := fun n ↦ {x : E | ((n : ℝ) + 1)⁻¹ ≤ ‖x‖}
  have hcov_diff : F₀ \ {0} ⊆ ⋃ n : ℕ, F₀ ∩ A n := by
    rintro x ⟨hxF, hx0⟩
    have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    obtain ⟨n, hn⟩ := exists_nat_gt ‖x‖⁻¹
    refine mem_iUnion.mpr ⟨n, hxF, ?_⟩
    exact inv_le_of_inv_le₀ hx_pos (hn.le.trans (by linarith))
  have hπ_le : dimH (π '' (F₀ \ {0})) ≤ dimH F₀ := by
    calc dimH (π '' (F₀ \ {0}))
        ≤ dimH (⋃ n : ℕ, π '' (F₀ ∩ A n)) :=
          dimH_mono ((image_mono hcov_diff).trans (image_iUnion.le))
      _ = ⨆ n : ℕ, dimH (π '' (F₀ ∩ A n)) := dimH_iUnion _
      _ ≤ dimH F₀ := iSup_le fun n ↦ by
          have hr : 0 < ((n : ℝ) + 1)⁻¹ := by positivity
          have hsub : F₀ ∩ A n ⊆ A n := inter_subset_right
          have hlip := (lipschitzOnWith_norm_inv_smul (E := E) hr).mono hsub
          exact hlip.dimH_image_le.trans (dimH_mono inter_subset_left)
  have hΩ_sub : Ω ⊆ π '' (F₀ \ {0}) ∪ (- ·) '' (π '' (F₀ \ {0})) := by
    intro v hv
    have hv_norm : ‖v‖ = 1 := by simpa using hsph hv
    have hne_diff : ((F₀ \ {0}) ∩ Metric.lineThrough 0 v).Nonempty := by
      by_contra h_empty
      rw [not_nonempty_iff_eq_empty] at h_empty
      have hsub_zero : F₀ ∩ Metric.lineThrough 0 v ⊆ {0} := by
        intro x hx
        by_cases hx0 : x = 0
        · exact mem_singleton_iff.mpr hx0
        · exfalso
          have hmem : x ∈ (F₀ \ {0}) ∩ Metric.lineThrough 0 v := ⟨⟨hx.1, hx0⟩, hx.2⟩
          rw [h_empty] at hmem
          exact hmem
      have h0 : dimH (F₀ ∩ Metric.lineThrough 0 v) ≤ 0 :=
        (dimH_mono hsub_zero).trans_eq (dimH_singleton 0)
      exact (hs.trans_le ((hlines v hv).trans h0)).false
    rcases hne_diff with ⟨x, ⟨hxF, hx0⟩, hx_line⟩
    rcases Metric.mem_lineThrough_iff.mp hx_line with ⟨τ, hτx⟩
    rw [zero_add] at hτx
    have hτ0 : τ ≠ 0 := fun h0 ↦ hx0 (by simp [hτx, h0])
    have hπx : π x = (|τ|⁻¹ * τ) • v := by
      simp only [π, hτx, norm_smul, Real.norm_eq_abs, hv_norm, mul_one, smul_smul]
    rcases lt_or_gt_of_ne hτ0 with hneg | hpos
    · refine Or.inr ⟨π x, ⟨x, ⟨hxF, hx0⟩, rfl⟩, ?_⟩
      dsimp only
      rw [hπx, abs_of_neg hneg, inv_neg, neg_mul, inv_mul_cancel₀ hτ0, neg_one_smul, neg_neg]
    · refine Or.inl ⟨x, ⟨hxF, hx0⟩, ?_⟩
      rw [hπx, abs_of_pos hpos, inv_mul_cancel₀ hτ0, one_smul]
  have hneg_dim : dimH ((- ·) '' (π '' (F₀ \ {0}))) = dimH (π '' (F₀ \ {0})) :=
    (IsometryEquiv.neg E).dimH_image _
  rw [← hdimF₀]
  exact htΩ.trans ((dimH_mono hΩ_sub).trans
    (by rw [dimH_union, hneg_dim, max_self]; exact hπ_le))

/-! ### Single-line positive and negative Furstenberg properties -/

/-- For any unit vector `v₀ : E` and basepoint `p₀ : E`, the affine line
`Metric.lineThrough p₀ v₀` is a bush `(1, 0)`-Furstenberg set centered at `p₀`. -/
theorem isBushFurstenbergSet_lineThrough {p₀ v₀ : E} (hv₀ : ‖v₀‖ = 1) :
    IsBushFurstenbergSet 1 0 p₀ (Metric.lineThrough p₀ v₀) := by
  refine ⟨{v₀}, singleton_nonempty v₀, ?_, zero_le, ?_⟩
  · intro v hv
    rw [mem_singleton_iff.mp hv]
    simpa using hv₀
  · intro v hv
    rw [mem_singleton_iff.mp hv, inter_self, dimH_lineThrough hv₀]

/-- For any unit vector `v₀ : E`, the line `Metric.lineThrough 0 v₀` through the origin is a
`(1, 0)`-Furstenberg set. -/
theorem isFurstenbergSet_lineThrough_zero {v₀ : E} (hv₀ : ‖v₀‖ = 1) :
    IsFurstenbergSet 1 0 (Metric.lineThrough 0 v₀) :=
  (isBushFurstenbergSet_lineThrough hv₀).isFurstenbergSet

/-- A single line `Metric.lineThrough p₀ v₀` (`‖v₀‖ = 1`) fails to be an `(s, t)`-Furstenberg set
whenever `0 < s` and `0 < t`. -/
theorem not_isFurstenbergSet_lineThrough_of_pos {p₀ v₀ : E} (hv₀ : ‖v₀‖ = 1)
    {s t : ℝ≥0∞} (hs : 0 < s) (ht : 0 < t) :
    ¬ IsFurstenbergSet s t (Metric.lineThrough p₀ v₀) := by
  rintro ⟨Ω, _, hsph, htΩ, hlines⟩
  have hpair_fin : ({v₀, -v₀} : Set E).Finite := (finite_singleton (-v₀)).insert v₀
  have hnot_sub : ¬ Ω ⊆ {v₀, -v₀} := fun hsub ↦
    (ht.trans_le (htΩ.trans ((dimH_mono hsub).trans_eq hpair_fin.dimH_zero))).false
  rcases not_subset.mp hnot_sub with ⟨v, hvΩ, hv_not⟩
  have hv_ne₁ : v ≠ v₀ := fun h ↦ hv_not (by simp [h])
  have hv_ne₂ : v ≠ -v₀ := fun h ↦ hv_not (by simp [h])
  have hv_norm : ‖v‖ = 1 := by simpa using hsph hvΩ
  rcases hlines v hvΩ with ⟨p, hp⟩
  have hsubsing : (Metric.lineThrough p₀ v₀ ∩ Metric.lineThrough p v).Subsingleton := by
    rintro x₁ ⟨hx₁_0, hx₁_p⟩ x₂ ⟨hx₂_0, hx₂_p⟩
    rcases Metric.mem_lineThrough_iff.mp hx₁_0 with ⟨a₁, rfl⟩
    rcases Metric.mem_lineThrough_iff.mp hx₂_0 with ⟨a₂, rfl⟩
    rcases Metric.mem_lineThrough_iff.mp hx₁_p with ⟨b₁, hb₁⟩
    rcases Metric.mem_lineThrough_iff.mp hx₂_p with ⟨b₂, hb₂⟩
    by_cases hb : b₁ = b₂
    · rw [hb₁, hb₂, hb]
    · exfalso
      have hdiff_ne : b₁ - b₂ ≠ 0 := sub_ne_zero.mpr hb
      have heq_vec : (b₁ - b₂) • v = (a₁ - a₂) • v₀ := by
        calc (b₁ - b₂) • v = (p + b₁ • v) - (p + b₂ • v) := by rw [sub_smul]; abel
          _ = (p₀ + a₁ • v₀) - (p₀ + a₂ • v₀) := by rw [← hb₁, ← hb₂]
          _ = (a₁ - a₂) • v₀ := by rw [sub_smul]; abel
      set c : ℝ := (b₁ - b₂)⁻¹ * (a₁ - a₂)
      have hv_eq : v = c • v₀ := by
        calc v = (b₁ - b₂)⁻¹ • ((b₁ - b₂) • v) := (inv_smul_smul₀ hdiff_ne v).symm
          _ = (b₁ - b₂)⁻¹ • ((a₁ - a₂) • v₀) := by rw [heq_vec]
          _ = c • v₀ := smul_smul _ _ _
      have habs : |c| = 1 := by
        have h1 := congrArg norm hv_eq
        rwa [hv_norm, norm_smul, Real.norm_eq_abs, hv₀, mul_one, eq_comm] at h1
      rcases abs_eq (zero_le_one' ℝ) |>.mp habs with hc1 | hc_neg1
      · exact hv_ne₁ (by rw [hv_eq, hc1, one_smul])
      · exact hv_ne₂ (by rw [hv_eq, hc_neg1, neg_one_smul])
  exact (hs.trans_le (hp.trans_eq hsubsing.dimH_zero)).false

/-- A single line `Metric.lineThrough p₀ v₀` (`‖v₀‖ = 1`) fails to be a bush `(s, t)`-Furstenberg
set at any center `z : E` whenever `0 < s` and `0 < t`. -/
theorem not_isBushFurstenbergSet_lineThrough_of_pos {p₀ v₀ : E} (hv₀ : ‖v₀‖ = 1)
    {s t : ℝ≥0∞} (hs : 0 < s) (ht : 0 < t) (z : E) :
    ¬ IsBushFurstenbergSet s t z (Metric.lineThrough p₀ v₀) :=
  fun h ↦ not_isFurstenbergSet_lineThrough_of_pos hv₀ hs ht h.isFurstenbergSet

private lemma stereo_lipschitz_and_subset {u : E} (hu : ‖u‖ = 1) :
    let H : Submodule ℝ E := (ℝ ∙ u)ᗮ
    let ψ : H → E := fun w ↦
      ((1 - ‖(w : E)‖ ^ 2) / (1 + ‖(w : E)‖ ^ 2)) • u + (2 / (1 + ‖(w : E)‖ ^ 2)) • (w : E)
    LipschitzWith 2 ψ ∧ Metric.sphere (0 : E) 1 ⊆ range ψ ∪ {-u} := by
  intro H ψ
  have horth_norm : ∀ (a : ℝ) (z : E), ⟪z, u⟫_ℝ = 0 → ‖a • u + z‖ ^ 2 = a ^ 2 + ‖z‖ ^ 2 := by
    intro a z hzu
    have huz : ⟪u, z⟫_ℝ = 0 := by rwa [real_inner_comm]
    rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, hu, mul_one, sq_abs,
      real_inner_smul_left, huz, mul_zero, mul_zero, add_zero]
  have hψ_norm_sq : ∀ w : H, ‖ψ w‖ ^ 2 = 1 := by
    intro w
    have hwu : ⟪(w : E), u⟫_ℝ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_left.mp w.property
    have h1 : ⟪(2 / (1 + ‖(w : E)‖ ^ 2)) • (w : E), u⟫_ℝ = 0 := by
      rw [real_inner_smul_left, hwu, mul_zero]
    rw [horth_norm _ _ h1, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    have hpos : (0 : ℝ) < 1 + ‖(w : E)‖ ^ 2 := by positivity
    have hne : 1 + ‖(w : E)‖ ^ 2 ≠ 0 := hpos.ne'
    field_simp
    ring
  refine ⟨LipschitzWith.of_dist_le_mul fun w₁ w₂ ↦ ?_, ?_⟩
  · rw [NNReal.coe_ofNat, dist_eq_norm, Subtype.dist_eq, dist_eq_norm]
    have hw₁ : ⟪(w₁ : E), u⟫_ℝ = 0 :=
        Submodule.mem_orthogonal_singleton_iff_inner_left.mp w₁.property
    have hw₂ : ⟪(w₂ : E), u⟫_ℝ = 0 :=
        Submodule.mem_orthogonal_singleton_iff_inner_left.mp w₂.property
    have huw₂ : ⟪u, (w₂ : E)⟫_ℝ = 0 := by rw [real_inner_comm, hw₂]
    have hinner : ⟪ψ w₁, ψ w₂⟫_ℝ =
        ((1 - ‖(w₁ : E)‖ ^ 2) / (1 + ‖(w₁ : E)‖ ^ 2)) *
          ((1 - ‖(w₂ : E)‖ ^ 2) / (1 + ‖(w₂ : E)‖ ^ 2)) +
        (2 / (1 + ‖(w₁ : E)‖ ^ 2)) * (2 / (1 + ‖(w₂ : E)‖ ^ 2)) * ⟪(w₁ : E), (w₂ : E)⟫_ℝ := by
      simp only [ψ, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
        real_inner_self_eq_norm_sq, hu, hw₁, huw₂]
      ring
    have hd₁ : (0 : ℝ) < 1 + ‖(w₁ : E)‖ ^ 2 := by positivity
    have hd₂ : (0 : ℝ) < 1 + ‖(w₂ : E)‖ ^ 2 := by positivity
    have hsq_eq : ‖ψ w₁ - ψ w₂‖ ^ 2 =
        4 * ‖(w₁ : E) - (w₂ : E)‖ ^ 2 /
          ((1 + ‖(w₁ : E)‖ ^ 2) * (1 + ‖(w₂ : E)‖ ^ 2)) := by
      rw [norm_sub_sq_real, hψ_norm_sq w₁, hψ_norm_sq w₂, hinner, norm_sub_sq_real]
      have hne₁ := hd₁.ne'
      have hne₂ := hd₂.ne'
      field_simp
      ring
    have hden : 1 ≤ (1 + ‖(w₁ : E)‖ ^ 2) * (1 + ‖(w₂ : E)‖ ^ 2) := by
      nlinarith [sq_nonneg ‖(w₁ : E)‖, sq_nonneg ‖(w₂ : E)‖]
    have hsq_le : ‖ψ w₁ - ψ w₂‖ ^ 2 ≤ (2 * ‖(w₁ : E) - (w₂ : E)‖) ^ 2 := by
      rw [hsq_eq, mul_pow]
      exact (div_le_self (by positivity) hden).trans_eq (by ring)
    nlinarith [norm_nonneg (ψ w₁ - ψ w₂), norm_nonneg ((w₁ : E) - (w₂ : E))]
  · intro v hv
    have hv_norm : ‖v‖ = 1 := by simpa using hv
    by_cases hvu : v = -u
    · exact Or.inr (mem_singleton_iff.mpr hvu)
    · refine Or.inl ?_
      set t : ℝ := ⟪v, u⟫_ℝ
      set y : E := Metric.orthReject u v
      have hy_orth : ⟪y, u⟫_ℝ = 0 := Metric.inner_orthReject_self hu v
      have hv_decomp : t • u + y = v := by simp [t, y, Metric.orthReject_apply]
      have hpyth : t ^ 2 + ‖y‖ ^ 2 = 1 := by
        simpa [hv_norm, eq_comm] using Metric.norm_sq_eq_inner_sq_add_norm_orthReject_sq hu v
      have ht_pos : 0 < 1 + t := by
        have ht_ge : -1 ≤ t := by nlinarith [sq_nonneg ‖y‖]
        rcases eq_or_lt_of_le ht_ge with ht_eq | ht_lt
        · exfalso
          have hy0 : ‖y‖ ^ 2 = 0 := by nlinarith
          have hy_zero : y = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hy0)
          apply hvu
          rw [← hv_decomp, ← ht_eq, hy_zero, neg_one_smul, add_zero]
        · linarith
      let w : H := ⟨(1 + t)⁻¹ • y,
        H.smul_mem _ (Submodule.mem_orthogonal_singleton_iff_inner_left.mpr hy_orth)⟩
      refine ⟨w, ?_⟩
      have hw_sq : ‖(w : E)‖ ^ 2 = (1 - t) / (1 + t) := by
        change ‖(1 + t)⁻¹ • y‖ ^ 2 = (1 - t) / (1 + t)
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht_pos), mul_pow]
        have hne := ht_pos.ne'
        field_simp
        linarith
      have hden_w : 1 + ‖(w : E)‖ ^ 2 = 2 / (1 + t) := by
        rw [hw_sq]; have := ht_pos.ne'; field_simp; ring
      have hnum_w : 1 - ‖(w : E)‖ ^ 2 = 2 * t / (1 + t) := by
        rw [hw_sq]; have := ht_pos.ne'; field_simp; ring
      have hc₁ : (1 - ‖(w : E)‖ ^ 2) / (1 + ‖(w : E)‖ ^ 2) = t := by
        rw [hnum_w, hden_w]; have := ht_pos.ne'; field_simp
      have hc₂ : 2 / (1 + ‖(w : E)‖ ^ 2) = 1 + t := by
        rw [hden_w]; have := ht_pos.ne'; field_simp
      change ((1 - ‖(w : E)‖ ^ 2) / (1 + ‖(w : E)‖ ^ 2)) • u +
        (2 / (1 + ‖(w : E)‖ ^ 2)) • ((1 + t)⁻¹ • y) = v
      rw [hc₁, hc₂, smul_smul, mul_inv_cancel₀ ht_pos.ne', one_smul, hv_decomp]

end BushAndBounds

/-! ### Sphere Hausdorff dimension and finite-dimensional bounds -/

section FiniteDimensional

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private lemma finrank_orthogonal_unit {u : E} (hu : ‖u‖ = 1) :
    Module.finrank ℝ (ℝ ∙ u)ᗮ = Module.finrank ℝ E - 1 := by
  have hu_ne : u ≠ 0 := fun h0 ↦ by simp [h0] at hu
  have hsum : Module.finrank ℝ (ℝ ∙ u) + Module.finrank ℝ (ℝ ∙ u)ᗮ = Module.finrank ℝ E :=
    Submodule.finrank_add_finrank_orthogonal (ℝ ∙ u)
  rw [finrank_span_singleton hu_ne] at hsum
  omega

/-- In any finite-dimensional real inner product space $E$ (including the zero space), the unit
sphere $S(0, 1)$ satisfies $\dim_{\mathrm{H}}(S(0, 1)) \le \mathrm{finrank}_{\mathbb{R}} E - 1$. -/
theorem dimH_unitSphere_le :
    dimH (Metric.sphere (0 : E) 1) ≤ (Module.finrank ℝ E - 1 : ℕ) := by
  by_cases hnt : Nontrivial E
  · obtain ⟨x, hx⟩ := exists_ne (0 : E)
    have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    set u : E := ‖x‖⁻¹ • x
    have hu : ‖u‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hx_pos), inv_mul_cancel₀ hx_pos.ne']
    let H : Submodule ℝ E := (ℝ ∙ u)ᗮ
    obtain ⟨hlip, hcov⟩ := stereo_lipschitz_and_subset hu
    calc dimH (Metric.sphere (0 : E) 1)
        ≤ dimH (range _ ∪ {-u}) := dimH_mono hcov
      _ = dimH (range _) := by rw [dimH_union, dimH_singleton, max_eq_left zero_le]
      _ ≤ dimH (univ : Set H) := hlip.dimH_range_le
      _ = (Module.finrank ℝ H : ℝ≥0∞) := Real.dimH_univ_eq_finrank H
      _ = (Module.finrank ℝ E - 1 : ℕ) := by rw [finrank_orthogonal_unit hu]
  · rw [not_nontrivial_iff_subsingleton] at hnt
    have hsub : (Metric.sphere (0 : E) 1).Subsingleton := fun _ _ _ _ ↦ Subsingleton.elim _ _
    rw [hsub.dimH_zero]
    exact zero_le

/-- In any nontrivial finite-dimensional real inner product space $E$, every sphere $S(x, r)$ of
positive radius $r > 0$ has Hausdorff dimension $\mathrm{finrank}_{\mathbb{R}} E - 1$. -/
theorem dimH_sphere_eq [Nontrivial E] (x : E) {r : ℝ} (hr : 0 < r) :
    dimH (Metric.sphere x r) = (Module.finrank ℝ E - 1 : ℕ) := by
  have hsph_eq : Metric.sphere x r = (· + x) '' ((r • ·) '' Metric.sphere (0 : E) 1) := by
    ext z
    simp only [mem_image, Metric.mem_sphere, dist_eq_norm, sub_zero]
    constructor
    · intro hz
      refine ⟨r • (r⁻¹ • (z - x)), ⟨r⁻¹ • (z - x), ?_, rfl⟩, ?_⟩
      · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr), hz, inv_mul_cancel₀ hr.ne']
      · rw [smul_inv_smul₀ hr.ne', sub_add_cancel]
    · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
      rw [add_sub_cancel_right, norm_smul, Real.norm_eq_abs, abs_of_pos hr, hu, mul_one]
  rw [hsph_eq, dimH_image_add_right, dimH_image_smul hr.ne']
  refine le_antisymm dimH_unitSphere_le ?_
  obtain ⟨z₀, hz₀⟩ := exists_ne (0 : E)
  have hz₀_pos : 0 < ‖z₀‖ := norm_pos_iff.mpr hz₀
  set u : E := ‖z₀‖⁻¹ • z₀
  have hu : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hz₀_pos), inv_mul_cancel₀ hz₀_pos.ne']
  let H : Submodule ℝ E := (ℝ ∙ u)ᗮ
  let proj : E → H := fun y ↦
    ⟨Metric.orthReject u y,
      Submodule.mem_orthogonal_singleton_iff_inner_left.mpr (Metric.inner_orthReject_self hu y)⟩
  have hlip_proj : LipschitzWith 1 proj :=
    LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ by
      rw [NNReal.coe_one, one_mul, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
      change ‖Metric.orthReject u y₁ - Metric.orthReject u y₂‖ ≤ ‖y₁ - y₂‖
      rw [← Metric.orthReject_sub]
      exact Metric.norm_orthReject_le hu (y₁ - y₂)
  have hball_sub : Metric.ball (0 : H) 1 ⊆ proj '' Metric.sphere (0 : E) 1 := by
    intro w hw
    have hw_lt : ‖(w : E)‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hw
    have hw_nonneg : 0 ≤ 1 - ‖(w : E)‖ ^ 2 := by nlinarith [norm_nonneg (w : E)]
    have hw_orth : ⟪(w : E), u⟫_ℝ = 0 :=
        Submodule.mem_orthogonal_singleton_iff_inner_left.mp w.property
    have huw : ⟪u, (w : E)⟫_ℝ = 0 := by rwa [real_inner_comm]
    set v : E := √(1 - ‖(w : E)‖ ^ 2) • u + (w : E)
    refine ⟨v, ?_, ?_⟩
    · simp only [Metric.mem_sphere, dist_zero_right]
      have hv_sq : ‖v‖ ^ 2 = 1 := by
        rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, hu, mul_one, sq_abs,
          Real.sq_sqrt hw_nonneg, real_inner_smul_left, huw]
        ring
      nlinarith [norm_nonneg v]
    · ext
      change Metric.orthReject u (√(1 - ‖(w : E)‖ ^ 2) • u + (w : E)) = (w : E)
      rw [Metric.orthReject_add, Metric.orthReject_smul, Metric.orthReject_self_of_norm_eq_one hu,
        smul_zero, zero_add, Metric.orthReject_apply, hw_orth, zero_smul, sub_zero]
  calc ((Module.finrank ℝ E - 1 : ℕ) : ℝ≥0∞)
      = (Module.finrank ℝ H : ℝ≥0∞) := by rw [finrank_orthogonal_unit hu]
    _ = dimH (Metric.ball (0 : H) 1) :=
        (Real.dimH_of_mem_nhds (Metric.ball_mem_nhds (0 : H) zero_lt_one)).symm
    _ ≤ dimH (proj '' Metric.sphere (0 : E) 1) := dimH_mono hball_sub
    _ ≤ dimH (Metric.sphere (0 : E) 1) := hlip_proj.dimH_image_le _

/-- In a finite-dimensional real inner product space $E$, the existence of an $(s, t)$-Furstenberg
set forces $1 \le \mathrm{finrank}_{\mathbb{R}} E$. -/
theorem IsFurstenbergSet.one_le_finrank {s t : ℝ≥0∞} {F : Set E}
    (hF : IsFurstenbergSet s t F) : 1 ≤ Module.finrank ℝ E := by
  rcases hF with ⟨Ω, ⟨v, hv⟩, hsph, _, _⟩
  have hv_norm : ‖v‖ = 1 := by simpa using hsph hv
  have hv_ne : v ≠ 0 := fun h0 ↦ by simp [h0] at hv_norm
  have : Nontrivial E := ⟨⟨v, 0, hv_ne⟩⟩
  exact Module.finrank_pos

/-- In a finite-dimensional real inner product space $E$, every $(s, t)$-Furstenberg set satisfies
$t \le \mathrm{finrank}_{\mathbb{R}} E - 1$. -/
theorem IsFurstenbergSet.le_finrank_sub_one {s t : ℝ≥0∞} {F : Set E}
    (hF : IsFurstenbergSet s t F) : t ≤ (Module.finrank ℝ E - 1 : ℕ) := by
  rcases hF with ⟨Ω, _, hsph, htΩ, _⟩
  exact htΩ.trans ((dimH_mono hsph).trans dimH_unitSphere_le)

/-! ### Sharpness at $s = 0$ and Euclidean witnesses -/

/-- In a nontrivial finite-dimensional real inner product space $E$, any singleton $\{z\}$ is a
bush $(0, \mathrm{finrank}_{\mathbb{R}} E - 1)$-Furstenberg set centered at $z$. -/
theorem isBushFurstenbergSet_singleton_zero_left [Nontrivial E] (z : E) :
    IsBushFurstenbergSet 0 (Module.finrank ℝ E - 1 : ℕ) z ({z} : Set E) := by
  refine ⟨Metric.sphere (0 : E) 1, unitSphere_nonempty, Subset.rfl,
    (dimH_sphere_eq (0 : E) zero_lt_one).ge, fun _ _ ↦ zero_le⟩

/-- **Sharpness at $s = 0$ of the bush dimension bound.** Whenever
$2 \le \mathrm{finrank}_{\mathbb{R}} E$, the singleton $\{z\}$ is a bush
$(0, \mathrm{finrank}_{\mathbb{R}} E - 1)$-Furstenberg set centered at $z$ with
$\dim_{\mathrm{H}}(\{z\}) = 0 < \mathrm{finrank}_{\mathbb{R}} E - 1$. -/
theorem isBushFurstenbergSet_singleton_and_dimH_lt (hd : 2 ≤ Module.finrank ℝ E) (z : E) :
    IsBushFurstenbergSet 0 (Module.finrank ℝ E - 1 : ℕ) z ({z} : Set E) ∧
      dimH ({z} : Set E) = 0 ∧
      dimH ({z} : Set E) < (Module.finrank ℝ E - 1 : ℕ) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  refine ⟨isBushFurstenbergSet_singleton_zero_left z, dimH_singleton z, ?_⟩
  rw [dimH_singleton]
  exact Nat.cast_pos.mpr (by omega)

/-- In any nontrivial finite-dimensional real inner product space $E$, the closed unit ball
$\overline{B}(0, 1)$ is a bush $(1, \mathrm{finrank}_{\mathbb{R}} E - 1)$-Furstenberg set centered
at $0$. -/
theorem isBushFurstenbergSet_closedBall [Nontrivial E] :
    IsBushFurstenbergSet 1 (Module.finrank ℝ E - 1 : ℕ) (0 : E) (Metric.closedBall (0 : E) 1) := by
  refine ⟨Metric.sphere (0 : E) 1, unitSphere_nonempty, Subset.rfl,
    (dimH_sphere_eq (0 : E) zero_lt_one).ge, fun v hv ↦ ?_⟩
  have hv_norm : ‖v‖ = 1 := by simpa using hv
  have hinter : Metric.closedBall (0 : E) 1 ∩ Metric.lineThrough 0 v =
      (fun τ : ℝ ↦ 0 + τ • v) '' Icc (-1 : ℝ) 1 := by
    ext x
    simp only [mem_inter_iff, Metric.mem_closedBall, dist_zero_right, Metric.mem_lineThrough_iff,
      zero_add, mem_image, mem_Icc]
    constructor
    · rintro ⟨hx_norm, τ, rfl⟩
      rw [norm_smul, Real.norm_eq_abs, hv_norm, mul_one] at hx_norm
      exact ⟨τ, abs_le.mp hx_norm, rfl⟩
    · rintro ⟨τ, hτ, rfl⟩
      rw [norm_smul, Real.norm_eq_abs, hv_norm, mul_one]
      exact ⟨abs_le.mpr hτ, τ, rfl⟩
  have hIcc_dim : dimH (Icc (-1 : ℝ) 1) = 1 := by
    have hne : (interior (Icc (-1 : ℝ) 1)).Nonempty := by
      rw [interior_Icc]
      exact ⟨0, by norm_num⟩
    rw [Real.dimH_of_nonempty_interior hne, Module.finrank_self, Nat.cast_one]
  rw [hinter, (isometry_add_smul_unit hv_norm 0).dimH_image, hIcc_dim]

/-- In any nontrivial finite-dimensional real inner product space $E$, the closed unit ball
$\overline{B}(0, 1)$ is a $(1, \mathrm{finrank}_{\mathbb{R}} E - 1)$-Furstenberg set. -/
theorem isFurstenbergSet_closedBall [Nontrivial E] :
    IsFurstenbergSet 1 (Module.finrank ℝ E - 1 : ℕ) (Metric.closedBall (0 : E) 1) :=
  isBushFurstenbergSet_closedBall.isFurstenbergSet

end FiniteDimensional

section EuclideanWitnesses

/-- Nontrivial positive witness on `EuclideanSpace ℝ (Fin 2)`: the closed unit disk is both a bush
`(1, 1)`-Furstenberg set centered at `0` and a `(1, 1)`-Furstenberg set. -/
theorem exists_isBushFurstenbergSet_euclideanSpace :
    ∃ F : Set (EuclideanSpace ℝ (Fin 2)),
      IsBushFurstenbergSet 1 1 0 F ∧ IsFurstenbergSet 1 1 F := by
  have hbush : IsBushFurstenbergSet 1 1 (0 : EuclideanSpace ℝ (Fin 2))
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
    simpa [finrank_euclideanSpace, Fintype.card_fin] using
      (isBushFurstenbergSet_closedBall (E := EuclideanSpace ℝ (Fin 2)))
  exact ⟨Metric.closedBall 0 1, hbush, hbush.isFurstenbergSet⟩

/-- Nontrivial negative witness on `EuclideanSpace ℝ (Fin 2)`: there exists a subset $F$ of
Hausdorff dimension $1$ (a line through the origin) that is a `(1, 0)`-Furstenberg set, yet fails
to be an `(s, t)`-Furstenberg set (or a bush `(s, t)`-Furstenberg set at any center) whenever
`0 < s` and `0 < t`. -/
theorem exists_not_isFurstenbergSet_euclideanSpace :
    ∃ F : Set (EuclideanSpace ℝ (Fin 2)),
      dimH F = 1 ∧ IsFurstenbergSet 1 0 F ∧
        (∀ ⦃s t : ℝ≥0∞⦄, 0 < s → 0 < t → ¬ IsFurstenbergSet s t F) ∧
        ∀ ⦃s t : ℝ≥0∞⦄ (z : EuclideanSpace ℝ (Fin 2)),
          0 < s → 0 < t → ¬ IsBushFurstenbergSet s t z F := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have he₀ : ‖e₀‖ = 1 := (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 2)).1 0
  refine ⟨Metric.lineThrough 0 e₀, dimH_lineThrough he₀, isFurstenbergSet_lineThrough_zero he₀,
    fun _ _ hs ht ↦ not_isFurstenbergSet_lineThrough_of_pos he₀ hs ht,
    fun _ _ z hs ht ↦ not_isBushFurstenbergSet_lineThrough_of_pos he₀ hs ht z⟩

/-- Nontrivial negative bush witness on `EuclideanSpace ℝ (Fin 2)`: there exists a subset $F$ of
Hausdorff dimension $1$ (a line through the origin) that is a bush `(1, 0)`-Furstenberg set
centered at `0`, yet fails to be a bush `(s, t)`-Furstenberg set at any center whenever `0 < s` and
`0 < t`. -/
theorem exists_not_isBushFurstenbergSet_euclideanSpace :
    ∃ F : Set (EuclideanSpace ℝ (Fin 2)),
      dimH F = 1 ∧ IsBushFurstenbergSet 1 0 0 F ∧
        ∀ ⦃s t : ℝ≥0∞⦄ (z : EuclideanSpace ℝ (Fin 2)),
          0 < s → 0 < t → ¬ IsBushFurstenbergSet s t z F := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have he₀ : ‖e₀‖ = 1 := (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 2)).1 0
  exact ⟨Metric.lineThrough 0 e₀, dimH_lineThrough he₀, isBushFurstenbergSet_lineThrough he₀,
    fun _ _ z hs ht ↦ not_isBushFurstenbergSet_lineThrough_of_pos he₀ hs ht z⟩

end EuclideanWitnesses

end MeasureTheory
