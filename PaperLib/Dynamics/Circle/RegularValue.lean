module

public import PaperLib.Dynamics.Circle.VectorField

import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Hyperbolic Zero Persistence and One-Dimensional Regular-Value Perturbations

This module defines extended $(n + 1)$-node cyclic tuples (`Dynamics.extCircleNodes`) on
$[x_0, x_0 + 1]$, proves openness, finiteness, cyclic node lifting, and local $C^1$-persistence of
the cyclic sign structure for circle vector fields $f \in C^1(\mathbb{S}^1)$ with only hyperbolic
zeros (`CircleC1VectorField.HasOnlyHyperbolicZeros`), and establishes the elementary
one-dimensional Sard regular-value theorem on compact intervals together with its $C^1$-small
constant-perturbation and density corollaries on `CircleC1VectorField`.

## Main declarations

- `Dynamics.extCircleNodes`, `Dynamics.strictMono_extCircleNodes`,
  `Dynamics.extCircleNodes_step_pos`, `Dynamics.exists_subinterval_of_mem_Icc`: extended
  $(n + 1)$-node cyclic tuples $(x_0, \dots, x_{n-1}, x_0 + 1)$ (`Dynamics.extCircleNodes_def`,
  `Dynamics.extCircleNodes_zero`, `Dynamics.extCircleNodes_castSucc`,
  `Dynamics.extCircleNodes_last`), strict monotonicity, positive adjacent node gaps, and
  subinterval covering of $[x_0, x_0 + 1]$.
- `CircleC1VectorField.isOpen_setOf_hasOnlyHyperbolicZeros`,
  `CircleC1VectorField.finite_circleZeroSet_of_hasOnlyHyperbolicZeros`,
  `CircleC1VectorField.exists_circleZeroSet_eq_empty_and_same_sign_of_norm_sub_lt`,
  `CircleC1VectorField.circleZeroSet_const_eq_empty`,
  `CircleC1VectorField.nonempty_circleZeroSet_sinTwoPi`: uniform positivity of $|f| + |f'|$
  (`CircleC1VectorField.exists_pos_lower_bound_abs_add_abs_deriv`), $C^1$-openness
  (`CircleC1VectorField.exists_hasOnlyHyperbolicZeros_of_norm_sub_lt`), finiteness of real and
  circle zero sets (`CircleC1VectorField.finite_Icc_zeros_of_hasOnlyHyperbolicZeros`,
  `CircleC1VectorField.finite_Ico_zeros_of_hasOnlyHyperbolicZeros`), nowhere-vanishing sign
  persistence, and concrete empty/nonempty circle-zero witnesses.
- `CircleC1VectorField.exists_cyclic_zeros_of_hasOnlyHyperbolicZeros`,
  `CircleC1VectorField.forall_pos_or_forall_neg_on_Ioo_extCircleNodes`,
  `CircleC1VectorField.exists_cyclic_zeros_persistence_of_norm_sub_lt`,
  `CircleC1VectorField.exists_cyclic_zeros_and_persistence_of_hasOnlyHyperbolicZeros`: lifting
  nonempty hyperbolic zero sets to strictly increasing cyclic tuples and local $C^1$-persistence of
  both the cyclic zero tuple and strict signs on complementary open arcs.
- `Dynamics.exists_regular_value_Ioo_of_contDiffOn_Icc`,
  `CircleC1VectorField.exists_regular_value_Ioo_sub_const`,
  `CircleC1VectorField.exists_hasOnlyHyperbolicZeros_norm_sub_lt`,
  `CircleC1VectorField.dense_setOf_hasOnlyHyperbolicZeros`: one-dimensional Sard regular-value
  theorem on $[a, b]$ and $C^1$-density of circle vector fields with only hyperbolic zeros.
-/

section ExtendedCircleNodes

open Function Set

namespace Dynamics

/-- Extended $(n + 1)$-node tuple $(x_0, x_1, \dots, x_{n-1}, x_0 + 1)$ on $[x_0, x_0 + 1]$
associated with an $n$-tuple $x : \mathrm{Fin}\, n \to \mathbb{R}$ ($n \ge 1$). -/
@[expose] public def extCircleNodes {n : ℕ} [NeZero n] (x : Fin n → ℝ) : Fin (n + 1) → ℝ :=
  Fin.snoc x (x ⟨0, NeZero.pos n⟩ + 1)

/-- Definitional unfolding of `extCircleNodes x` as `Fin.snoc x (x 0 + 1)`. -/
public lemma extCircleNodes_def {n : ℕ} [NeZero n] (x : Fin n → ℝ) :
    extCircleNodes x = Fin.snoc x (x ⟨0, NeZero.pos n⟩ + 1) := rfl

/-- The initial entry of `extCircleNodes x` equals the first node `x 0`. -/
@[simp, grind =]
public lemma extCircleNodes_zero {n : ℕ} [NeZero n] (x : Fin n → ℝ) :
    extCircleNodes x 0 = x ⟨0, NeZero.pos n⟩ := by
  rw [show (0 : Fin (n + 1)) = (⟨0, NeZero.pos n⟩ : Fin n).castSucc from rfl,
    extCircleNodes_def, Fin.snoc_castSucc]

/-- On embedded indices `i.castSucc`, `extCircleNodes x` agrees with `x i`. -/
@[simp, grind =]
public lemma extCircleNodes_castSucc {n : ℕ} [NeZero n] (x : Fin n → ℝ) (i : Fin n) :
    extCircleNodes x i.castSucc = x i := Fin.snoc_castSucc _ _ _

/-- The final entry `Fin.last n` of `extCircleNodes x` equals `x 0 + 1`. -/
@[simp, grind =]
public lemma extCircleNodes_last {n : ℕ} [NeZero n] (x : Fin n → ℝ) :
    extCircleNodes x (Fin.last n) = x ⟨0, NeZero.pos n⟩ + 1 := Fin.snoc_last _ _

/-- If $x : \mathrm{Fin}\, n \to \mathbb{R}$ ($n \ge 1$) is strictly increasing with
$x_{n-1} < x_0 + 1$, then its extended $(n + 1)$-node tuple `extCircleNodes x` is strictly
increasing. -/
public lemma strictMono_extCircleNodes {n : ℕ} [NeZero n] {x : Fin n → ℝ} (hx : StrictMono x)
    (hx_span : x ⟨n - 1, Nat.sub_lt (NeZero.pos n) zero_lt_one⟩ < x ⟨0, NeZero.pos n⟩ + 1) :
    StrictMono (extCircleNodes x) := by
  refine Fin.strictMono_iff_lt_succ.mpr fun k ↦ ?_
  rw [extCircleNodes_castSucc]
  rcases Fin.eq_castSucc_or_eq_last k.succ with ⟨j, hj⟩ | hlast
  · rw [hj, extCircleNodes_castSucc]
    exact hx (Fin.castSucc_lt_castSucc_iff.mp (hj ▸ Fin.castSucc_lt_succ (i := k)))
  · rw [hlast, extCircleNodes_last]
    have hk : k ≤ ⟨n - 1, Nat.sub_lt (NeZero.pos n) zero_lt_one⟩ :=
      Fin.le_iff_val_le_val.mpr (Nat.le_sub_one_of_lt k.isLt)
    exact (hx.monotone hk).trans_lt hx_span

/-- Positivity of every adjacent subinterval length $\hat{x}_{k+1} - \hat{x}_k > 0$ for a strictly
increasing cyclic tuple $x$ with $x_{n-1} < x_0 + 1$. -/
public lemma extCircleNodes_step_pos {n : ℕ} [NeZero n] {x : Fin n → ℝ} (hx : StrictMono x)
    (hx_span : x ⟨n - 1, Nat.sub_lt (NeZero.pos n) zero_lt_one⟩ < x ⟨0, NeZero.pos n⟩ + 1)
    (k : Fin n) :
    0 < extCircleNodes x k.succ - extCircleNodes x k.castSucc :=
  sub_pos.mpr ((strictMono_extCircleNodes hx hx_span) (Fin.castSucc_lt_succ (i := k)))

/-- Every $w \in [x_0, x_0 + 1]$ lies in at least one closed subinterval
$[\hat{x}_k, \hat{x}_{k+1}]$ ($0 \le k < n$) of `extCircleNodes x`. -/
public lemma exists_subinterval_of_mem_Icc {n : ℕ} [NeZero n] {x : Fin n → ℝ}
    {w : ℝ} (hw : w ∈ Icc (x ⟨0, NeZero.pos n⟩) (x ⟨0, NeZero.pos n⟩ + 1)) :
    ∃ k : Fin n, w ∈ Icc (extCircleNodes x k.castSucc) (extCircleNodes x k.succ) := by
  by_contra! hnone
  have hall : ∀ m : Fin (n + 1), extCircleNodes x m ≤ w := fun m ↦ by
    induction m using Fin.induction with
    | zero => rw [extCircleNodes_zero]; exact hw.1
    | succ k ih => by_contra! hlt; exact hnone k ⟨ih, hlt.le⟩
  let kn : Fin n := ⟨n - 1, Nat.sub_lt (NeZero.pos n) zero_lt_one⟩
  have hlast_le := hall (Fin.last n)
  rw [extCircleNodes_last] at hlast_le
  have hw_eq : w = x ⟨0, NeZero.pos n⟩ + 1 := le_antisymm hw.2 hlast_le
  have hlast_succ : kn.succ = Fin.last n := Fin.ext (Nat.sub_add_cancel (NeZero.pos n))
  exact hnone kn ⟨hall kn.castSucc, by rw [hlast_succ, extCircleNodes_last, hw_eq]⟩

end Dynamics

end ExtendedCircleNodes

section HyperbolicZeroFiniteness

open Filter Function Metric Set
open scoped ContDiff Topology

private lemma forall_pos_or_forall_neg_of_isPreconnected {h : ℝ → ℝ} {s : Set ℝ}
    (hs : IsPreconnected s) (hcont : ContinuousOn h s) (hnz : ∀ u ∈ s, h u ≠ 0) :
    (∀ u ∈ s, 0 < h u) ∨ (∀ u ∈ s, h u < 0) := by
  by_contra! hboth
  obtain ⟨⟨u₁, hu₁, hle₁⟩, ⟨u₂, hu₂, hge₂⟩⟩ := hboth
  obtain ⟨c, hc, hcz⟩ := hs.intermediate_value hu₁ hu₂ hcont
    ⟨(lt_of_le_of_ne hle₁ (hnz u₁ hu₁)).le, (lt_of_le_of_ne hge₂ (hnz u₂ hu₂).symm).le⟩
  exact hnz c hc hcz

private lemma mul_sub_le_sub_of_le_deriv_on_Icc {h : CircleC1VectorField} {a b m u v : ℝ}
    (hm : ∀ z ∈ Icc a b, m ≤ deriv h z) (hu : a ≤ u) (hlt : u < v) (hv : v ≤ b) :
    m * (v - u) ≤ h v - h u := by
  obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope h hlt h.continuous_coe.continuousOn
    h.differentiable_coe.differentiableOn
  have hpos : 0 < v - u := sub_pos.mpr hlt
  rw [((eq_div_iff hpos.ne').mp hslope).symm]
  exact mul_le_mul_of_nonneg_right (hm c ⟨hu.trans hc.1.le, hc.2.le.trans hv⟩) hpos.le

private lemma eq_of_zero_of_le_deriv_on_Icc {h : CircleC1VectorField} {a b m z w : ℝ}
    (hm : 0 < m) (hderiv : ∀ u ∈ Icc a b, m ≤ deriv h u)
    (hz : z ∈ Icc a b) (hw : w ∈ Icc a b) (hhz : h z = 0) (hhw : h w = 0) :
    w = z := by
  rcases lt_trichotomy w z with hlt | heq | hgt
  · have hge := mul_sub_le_sub_of_le_deriv_on_Icc hderiv hw.1 hlt hz.2
    rw [hhz, hhw, sub_zero] at hge
    linarith [mul_pos hm (sub_pos.mpr hlt)]
  · exact heq
  · have hge := mul_sub_le_sub_of_le_deriv_on_Icc hderiv hz.1 hgt hw.2
    rw [hhz, hhw, sub_zero] at hge
    linarith [mul_pos hm (sub_pos.mpr hgt)]

namespace CircleC1VectorField

/-- If $f \in C^1(\mathbb{S}^1)$ has only hyperbolic zeros, then $|f(x)| + |f'(x)|$ is bounded
below by a strictly positive constant uniformly on $\mathbb{R}$. -/
public theorem exists_pos_lower_bound_abs_add_abs_deriv {f : CircleC1VectorField}
    (hf : f.HasOnlyHyperbolicZeros) :
    ∃ μ > (0 : ℝ), ∀ x : ℝ, μ ≤ |f x| + |deriv f x| := by
  rw [hasOnlyHyperbolicZeros_iff] at hf
  let Φ : ℝ → ℝ := fun x ↦ |f x| + |deriv f x|
  have hΦ_cont : Continuous Φ := f.continuous_coe.abs.add f.continuous_deriv.abs
  have hΦ_pos : ∀ x : ℝ, 0 < Φ x := fun x ↦ by
    by_contra! hle
    exact hf x (abs_nonpos_iff.mp (by linarith [abs_nonneg (deriv f x)]))
      (abs_nonpos_iff.mp (by linarith [abs_nonneg (f x)]))
  obtain ⟨x₀, -, hx₀⟩ :=
    isCompact_Icc.exists_isMinOn ⟨(0 : ℝ), ⟨le_rfl, zero_le_one⟩⟩ hΦ_cont.continuousOn
  refine ⟨Φ x₀, hΦ_pos x₀, fun x ↦ ?_⟩
  rw [← f.map_fract x, ← f.deriv_fract x]
  exact hx₀ ⟨Int.fract_nonneg x, (Int.fract_lt_one x).le⟩

/-- Local $C^1$-openness of `HasOnlyHyperbolicZeros`: around any $f \in C^1(\mathbb{S}^1)$ with
only hyperbolic zeros there exists $\varepsilon > 0$ such that every $g \in C^1(\mathbb{S}^1)$
with $\|g - f\|_1 < \varepsilon$ also has only hyperbolic zeros. -/
public theorem exists_hasOnlyHyperbolicZeros_of_norm_sub_lt {f : CircleC1VectorField}
    (hf : f.HasOnlyHyperbolicZeros) :
    ∃ ε > (0 : ℝ), ∀ g : CircleC1VectorField, ‖g - f‖ < ε → g.HasOnlyHyperbolicZeros := by
  obtain ⟨μ, hμ_pos, hμ⟩ := exists_pos_lower_bound_abs_add_abs_deriv hf
  refine ⟨μ / 3, by positivity, fun g hg ↦ g.hasOnlyHyperbolicZeros_iff.mpr fun x hgx hgd ↦ ?_⟩
  have hval : |f x| < μ / 3 := by
    have h1 := (g - f).abs_apply_le_norm x
    rw [sub_apply, hgx, zero_sub, abs_neg] at h1
    exact h1.trans_lt hg
  have hder : |deriv f x| < μ / 3 := by
    have h1 := (g - f).abs_deriv_le_norm x
    rw [deriv_sub_apply, hgd, zero_sub, abs_neg] at h1
    exact h1.trans_lt hg
  linarith [hμ x]

/-- The set $\{f \in C^1(\mathbb{S}^1) : f.\mathrm{HasOnlyHyperbolicZeros}\}$ is open in the
$C^1$-norm topology. -/
public theorem isOpen_setOf_hasOnlyHyperbolicZeros :
    IsOpen {f : CircleC1VectorField | f.HasOnlyHyperbolicZeros} := by
  rw [Metric.isOpen_iff]
  intro f hf
  obtain ⟨ε, hε, hball⟩ := exists_hasOnlyHyperbolicZeros_of_norm_sub_lt hf
  exact ⟨ε, hε, fun g hg ↦ hball g (dist_eq_norm g f ▸ hg)⟩

private lemma exists_isolating_radius_of_hasOnlyHyperbolicZeros {f : CircleC1VectorField}
    (hf : f.HasOnlyHyperbolicZeros) (z : ℝ) (hz : f z = 0) :
    ∃ δ > (0 : ℝ), ∀ w ∈ Icc (z - δ) (z + δ), f w = 0 → w = z := by
  have hdz : deriv f z ≠ 0 := f.hasOnlyHyperbolicZeros_iff.mp hf z hz
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp f.continuous_deriv.continuousAt
    (|deriv f z| / 2) (half_pos (abs_pos.mpr hdz))
  refine ⟨δ / 2, half_pos hδ_pos, fun w hw hfw ↦ ?_⟩
  have hsub : ∀ u ∈ Icc (z - δ / 2) (z + δ / 2), |deriv f u - deriv f z| < |deriv f z| / 2 :=
    fun u hu ↦ by
      simpa only [Real.dist_eq] using hδ (by
        rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [hu.1], by linarith [hu.2]⟩)
  have hz_mem : z ∈ Icc (z - δ / 2) (z + δ / 2) := ⟨by linarith, by linarith⟩
  rcases lt_or_gt_of_ne hdz with hneg | hpos_d
  · refine eq_of_zero_of_le_deriv_on_Icc (h := -f) (m := -deriv f z / 2) (by linarith)
      (fun u hu ↦ ?_) hz_mem hw (by simp [hz]) (by simp [hfw])
    have h1 := (abs_lt.mp (hsub u hu)).2
    rw [abs_of_neg hneg] at h1; rw [deriv_neg_apply]; linarith
  · refine eq_of_zero_of_le_deriv_on_Icc (h := f) (m := deriv f z / 2) (half_pos hpos_d)
      (fun u hu ↦ ?_) hz_mem hw hz hfw
    have h1 := (abs_lt.mp (hsub u hu)).1
    rw [abs_of_pos hpos_d] at h1; linarith

/-- If $f \in C^1(\mathbb{S}^1)$ has only hyperbolic zeros, then for any $a, b \in \mathbb{R}$
the set of zeros of $f$ in $[a, b]$ is finite. -/
public theorem finite_Icc_zeros_of_hasOnlyHyperbolicZeros {f : CircleC1VectorField}
    (hf : f.HasOnlyHyperbolicZeros) (a b : ℝ) :
    {x : ℝ | x ∈ Icc a b ∧ f x = 0}.Finite := by
  let Z : Set ℝ := {x : ℝ | x ∈ Icc a b ∧ f x = 0}
  have hZ_compact : IsCompact Z :=
    isCompact_Icc.inter_right (isClosed_eq f.continuous_coe continuous_const)
  choose δ hδ_pos hδ_uniq using
    fun z : Z ↦ exists_isolating_radius_of_hasOnlyHyperbolicZeros hf z.val z.property.2
  have hcover : Z ⊆ ⋃ z : Z, Ioo (z.val - δ z) (z.val + δ z) := fun w hw ↦
    mem_iUnion.mpr ⟨⟨w, hw⟩, by linarith [hδ_pos ⟨w, hw⟩], by linarith [hδ_pos ⟨w, hw⟩]⟩
  obtain ⟨t, ht⟩ := hZ_compact.elim_finite_subcover
    (fun z : Z ↦ Ioo (z.val - δ z) (z.val + δ z)) (fun _ ↦ isOpen_Ioo) hcover
  refine (t.finite_toSet.image Subtype.val).subset fun w hw ↦ ?_
  obtain ⟨z, hzt, hw_mem⟩ := mem_iUnion₂.mp (ht hw)
  exact ⟨z, hzt, (hδ_uniq z w (Ioo_subset_Icc_self hw_mem) hw.2).symm⟩

/-- If $f \in C^1(\mathbb{S}^1)$ has only hyperbolic zeros, then the set of zeros of $f$ in the
fundamental domain $[0, 1)$ is finite. -/
public theorem finite_Ico_zeros_of_hasOnlyHyperbolicZeros {f : CircleC1VectorField}
    (hf : f.HasOnlyHyperbolicZeros) :
    {x : ℝ | x ∈ Ico 0 1 ∧ f x = 0}.Finite :=
  (finite_Icc_zeros_of_hasOnlyHyperbolicZeros hf 0 1).subset
    fun _ hx ↦ ⟨⟨hx.1.1, hx.1.2.le⟩, hx.2⟩

private lemma exists_mem_Ico_zero_of_mem_circleZeroSet {f : CircleC1VectorField}
    {p : UnitAddCircle} (hp : p ∈ f.circleZeroSet) :
    ∃ u ∈ Ico (0 : ℝ) 1, f u = 0 ∧ (u : UnitAddCircle) = p := by
  let u : ℝ := (AddCircle.equivIco (1 : ℝ) 0 p : ℝ)
  have hu_mem : u ∈ Ico (0 : ℝ) 1 := by
    simpa only [u, zero_add] using (AddCircle.equivIco (1 : ℝ) 0 p).property
  have hcoe : (u : UnitAddCircle) = p := AddCircle.coe_equivIco
  refine ⟨u, hu_mem, ?_, hcoe⟩
  rwa [← f.toCircle_coe u, hcoe, ← mem_circleZeroSet_iff]

/-- If $f \in C^1(\mathbb{S}^1)$ has only hyperbolic zeros, then its circle zero set
`f.circleZeroSet` in `UnitAddCircle` is finite. -/
public theorem finite_circleZeroSet_of_hasOnlyHyperbolicZeros {f : CircleC1VectorField}
    (hf : f.HasOnlyHyperbolicZeros) :
    f.circleZeroSet.Finite := by
  refine ((finite_Ico_zeros_of_hasOnlyHyperbolicZeros hf).image
    ((↑) : ℝ → UnitAddCircle)).subset fun p hp ↦ ?_
  obtain ⟨u, hu, hfu, hcoe⟩ := exists_mem_Ico_zero_of_mem_circleZeroSet hp
  exact ⟨u, ⟨hu, hfu⟩, hcoe⟩

private lemma circleZeroSet_eq_empty_of_forall_ne_zero {g : CircleC1VectorField}
    (h : ∀ x : ℝ, g x ≠ 0) : g.circleZeroSet = ∅ := by
  ext p
  simp only [mem_circleZeroSet_iff, mem_empty_iff_false, iff_false]
  induction p using QuotientAddGroup.induction_on with
  | H x => rw [toCircle_coe]; exact h x

/-- Any nonzero constant circle vector field has empty `circleZeroSet`. -/
public theorem circleZeroSet_const_eq_empty {c : ℝ} (hc : c ≠ 0) :
    (const c).circleZeroSet = ∅ :=
  circleZeroSet_eq_empty_of_forall_ne_zero fun x ↦ by rw [const_apply]; exact hc

/-- The sinusoidal vector field `sinTwoPi` has nonempty `circleZeroSet` (witnessed by $0$). -/
public theorem nonempty_circleZeroSet_sinTwoPi : sinTwoPi.circleZeroSet.Nonempty :=
  ⟨(0 : ℝ), by rw [mem_circleZeroSet_iff, toCircle_coe, sinTwoPi_apply, mul_zero, Real.sin_zero]⟩

/-- Local $C^1$-persistence of nowhere-vanishing circle vector fields: if `f.circleZeroSet = ∅`,
then there exists $\varepsilon > 0$ such that every $g \in C^1(\mathbb{S}^1)$ with
$\|g - f\|_1 < \varepsilon$ satisfies `g.HasOnlyHyperbolicZeros`, `g.circleZeroSet = ∅`, and
shares the global strict sign of $f$ on $\mathbb{R}$. -/
public theorem exists_circleZeroSet_eq_empty_and_same_sign_of_norm_sub_lt
    {f : CircleC1VectorField} (hf_empty : f.circleZeroSet = ∅) :
    ∃ ε > (0 : ℝ), ∀ g : CircleC1VectorField, ‖g - f‖ < ε →
      g.HasOnlyHyperbolicZeros ∧ g.circleZeroSet = ∅ ∧
      ((∀ x : ℝ, 0 < f x ∧ 0 < g x) ∨ (∀ x : ℝ, f x < 0 ∧ g x < 0)) := by
  have hnz : ∀ x : ℝ, f x ≠ 0 := fun x hx ↦ by
    have hmem : (x : UnitAddCircle) ∈ f.circleZeroSet :=
      (f.mem_circleZeroSet_iff _).mpr (by rw [toCircle_coe]; exact hx)
    rw [hf_empty] at hmem; exact hmem
  obtain ⟨x₀, -, hx₀⟩ := isCompact_Icc.exists_isMinOn ⟨(0 : ℝ), ⟨le_rfl, zero_le_one⟩⟩
    f.continuous_coe.abs.continuousOn
  set μ : ℝ := |f x₀|
  have hμ_pos : 0 < μ := abs_pos.mpr (hnz x₀)
  have hμ_le : ∀ x : ℝ, μ ≤ |f x| := fun x ↦ by
    rw [← f.map_fract x]
    exact hx₀ ⟨Int.fract_nonneg x, (Int.fract_lt_one x).le⟩
  have hsign := forall_pos_or_forall_neg_of_isPreconnected isPreconnected_univ
    f.continuous_coe.continuousOn (fun x _ ↦ hnz x)
  refine ⟨μ / 2, half_pos hμ_pos, fun g hg ↦ ?_⟩
  have hdiff : ∀ x : ℝ, |g x - f x| < μ / 2 := fun x ↦ by
    have h1 := (g - f).abs_apply_le_norm x
    rw [sub_apply] at h1
    exact h1.trans_lt hg
  rcases hsign with hpos | hneg
  · have hg_pos : ∀ x : ℝ, 0 < g x := fun x ↦ by
      have h := hμ_le x
      rw [abs_of_pos (hpos x trivial)] at h
      linarith [(abs_lt.mp (hdiff x)).1]
    exact ⟨g.hasOnlyHyperbolicZeros_iff.mpr fun x hx ↦ absurd hx (hg_pos x).ne',
      circleZeroSet_eq_empty_of_forall_ne_zero fun x ↦ (hg_pos x).ne',
      Or.inl fun x ↦ ⟨hpos x trivial, hg_pos x⟩⟩
  · have hg_neg : ∀ x : ℝ, g x < 0 := fun x ↦ by
      have h := hμ_le x
      rw [abs_of_neg (hneg x trivial)] at h
      linarith [(abs_lt.mp (hdiff x)).2]
    exact ⟨g.hasOnlyHyperbolicZeros_iff.mpr fun x hx ↦ absurd hx (hg_neg x).ne,
      circleZeroSet_eq_empty_of_forall_ne_zero fun x ↦ (hg_neg x).ne,
      Or.inr fun x ↦ ⟨hneg x trivial, hg_neg x⟩⟩

end CircleC1VectorField

end HyperbolicZeroFiniteness

section CyclicZeroPersistence

open Dynamics Filter Function Metric Set
open scoped ContDiff Topology

namespace CircleC1VectorField

/-- If $f \in C^1(\mathbb{S}^1)$ has only hyperbolic zeros and `f.circleZeroSet` is nonempty, then
the zeros of $f$ in $[0, 1)$ form a strictly increasing cyclic tuple
$x_0 < x_1 < \dots < x_m < x_0 + 1$ whose projections exhaust `f.circleZeroSet`. -/
public theorem exists_cyclic_zeros_of_hasOnlyHyperbolicZeros {f : CircleC1VectorField}
    (hf : f.HasOnlyHyperbolicZeros) (hne : f.circleZeroSet.Nonempty) :
    ∃ (m : ℕ) (x : Fin (m + 1) → ℝ),
      StrictMono x ∧
      (∀ i : Fin (m + 1), x i ∈ Ico 0 1) ∧
      x ⟨m, Nat.lt_succ_self m⟩ < x 0 + 1 ∧
      f.circleZeroSet = range (fun i : Fin (m + 1) ↦ (x i : UnitAddCircle)) := by
  let S : Set ℝ := {u : ℝ | u ∈ Ico 0 1 ∧ f u = 0}
  have hS_fin : S.Finite := finite_Ico_zeros_of_hasOnlyHyperbolicZeros hf
  let F : Finset ℝ := hS_fin.toFinset
  obtain ⟨p₀, hp₀⟩ := hne
  obtain ⟨u₀, hu₀_Ico, hfu₀, -⟩ := exists_mem_Ico_zero_of_mem_circleZeroSet hp₀
  have hcard_pos : 0 < F.card :=
    Finset.card_pos.mpr ⟨u₀, hS_fin.mem_toFinset.mpr ⟨hu₀_Ico, hfu₀⟩⟩
  set m : ℕ := F.card - 1
  have hcard_eq : F.card = m + 1 := (Nat.sub_add_cancel hcard_pos).symm
  let x : Fin (m + 1) → ℝ := ⇑(F.orderEmbOfFin hcard_eq)
  have hx_mem : ∀ i : Fin (m + 1), x i ∈ S := fun i ↦
    hS_fin.mem_toFinset.mp (Finset.orderEmbOfFin_mem F hcard_eq i)
  have hx_Ico : ∀ i : Fin (m + 1), x i ∈ Ico 0 1 := fun i ↦ (hx_mem i).1
  refine ⟨m, x, (F.orderEmbOfFin hcard_eq).strictMono, hx_Ico,
    by linarith [(hx_Ico 0).1, (hx_Ico ⟨m, Nat.lt_succ_self m⟩).2], ?_⟩
  ext p
  constructor
  · intro hp
    obtain ⟨u, hu_Ico, hfu, hcoe⟩ := exists_mem_Ico_zero_of_mem_circleZeroSet hp
    have hu_range : u ∈ range x := by
      dsimp only [x]
      rw [Finset.range_orderEmbOfFin F hcard_eq]
      exact hS_fin.mem_toFinset.mpr ⟨hu_Ico, hfu⟩
    obtain ⟨i, hi⟩ := hu_range
    exact ⟨i, by dsimp only; rw [hi, hcoe]⟩
  · rintro ⟨i, rfl⟩
    rw [mem_circleZeroSet_iff, toCircle_coe]
    exact (hx_mem i).2

private lemma apply_extCircleNodes_eq_zero {f : CircleC1VectorField} {n : ℕ} [NeZero n]
    {x : Fin n → ℝ}
    (hf_zeros : f.circleZeroSet = range (fun i : Fin n ↦ (x i : UnitAddCircle)))
    (m : Fin (n + 1)) :
    f (extCircleNodes x m) = 0 := by
  have hx_zero : ∀ i : Fin n, f (x i) = 0 := fun i ↦ by
    have hmem : (x i : UnitAddCircle) ∈ f.circleZeroSet := hf_zeros ▸ ⟨i, rfl⟩
    rwa [mem_circleZeroSet_iff, toCircle_coe] at hmem
  rcases Fin.eq_castSucc_or_eq_last m with ⟨i, rfl⟩ | rfl
  · rw [extCircleNodes_castSucc]; exact hx_zero i
  · rw [extCircleNodes_last, f.map_add_one]; exact hx_zero ⟨0, NeZero.pos n⟩

private lemma apply_ne_zero_of_mem_Ioo_extCircleNodes {f : CircleC1VectorField} {n : ℕ} [NeZero n]
    {x : Fin n → ℝ} (hx : StrictMono x)
    (hx_span : x ⟨n - 1, Nat.sub_lt (NeZero.pos n) zero_lt_one⟩ < x ⟨0, NeZero.pos n⟩ + 1)
    (hf_zeros : f.circleZeroSet = range (fun i : Fin n ↦ (x i : UnitAddCircle)))
    (k : Fin n) {u : ℝ} (hu : u ∈ Ioo (extCircleNodes x k.castSucc) (extCircleNodes x k.succ)) :
    f u ≠ 0 := by
  intro hfu
  have hsmX := strictMono_extCircleNodes hx hx_span
  have hu_Ico : u ∈ Ico (x ⟨0, NeZero.pos n⟩) (x ⟨0, NeZero.pos n⟩ + 1) :=
    ⟨by rw [← extCircleNodes_zero x]; exact (hsmX.monotone (Fin.zero_le k.castSucc)).trans hu.1.le,
      by rw [← extCircleNodes_last x]; exact lt_of_lt_of_le hu.2 (hsmX.monotone (Fin.le_last _))⟩
  have hmem_circle : (u : UnitAddCircle) ∈ f.circleZeroSet :=
    (f.mem_circleZeroSet_iff _).mpr (by rw [toCircle_coe]; exact hfu)
  obtain ⟨i, hi⟩ := hf_zeros ▸ hmem_circle
  have hxi_Ico : x i ∈ Ico (x ⟨0, NeZero.pos n⟩) (x ⟨0, NeZero.pos n⟩ + 1) :=
    ⟨hx.monotone (Fin.zero_le i),
      (hx.monotone (Fin.le_iff_val_le_val.mpr (Nat.le_sub_one_of_lt i.isLt))).trans_lt hx_span⟩
  have hu_eq : u = extCircleNodes x i.castSucc := by
    rw [extCircleNodes_castSucc]
    exact ((AddCircle.coe_eq_coe_iff_of_mem_Ico hxi_Ico hu_Ico).mp hi).symm
  rw [hu_eq] at hu
  have hlt1 : k.val < i.val := Fin.castSucc_lt_castSucc_iff.mp (hsmX.lt_iff_lt.mp hu.1)
  have hlt2 : i.val < k.val + 1 := hsmX.lt_iff_lt.mp hu.2
  omega

/-- On each complementary open arc `(extCircleNodes x k.castSucc, extCircleNodes x k.succ)` of a
cyclic zero tuple of $f \in C^1(\mathbb{S}^1)$, $f$ is either everywhere strictly positive or
everywhere strictly negative. -/
public theorem forall_pos_or_forall_neg_on_Ioo_extCircleNodes {f : CircleC1VectorField}
    {n : ℕ} [NeZero n] {x : Fin n → ℝ} (hx : StrictMono x)
    (hx_span : x ⟨n - 1, Nat.sub_lt (NeZero.pos n) zero_lt_one⟩ < x ⟨0, NeZero.pos n⟩ + 1)
    (hf_zeros : f.circleZeroSet = range (fun i : Fin n ↦ (x i : UnitAddCircle)))
    (k : Fin n) :
    (∀ u ∈ Ioo (extCircleNodes x k.castSucc) (extCircleNodes x k.succ), 0 < f u) ∨
      (∀ u ∈ Ioo (extCircleNodes x k.castSucc) (extCircleNodes x k.succ), f u < 0) :=
  forall_pos_or_forall_neg_of_isPreconnected isPreconnected_Ioo f.continuous_coe.continuousOn
    fun _ hu ↦ apply_ne_zero_of_mem_Ioo_extCircleNodes hx hx_span hf_zeros k hu

private lemma circleZeroSet_eq_range_of_extCircleNodes_zeros {g : CircleC1VectorField}
    {n : ℕ} [NeZero n] {y : Fin n → ℝ} (hy_zero : ∀ i : Fin n, g (y i) = 0)
    (hy_nz : ∀ k : Fin n, ∀ v ∈ Ioo (extCircleNodes y k.castSucc) (extCircleNodes y k.succ),
      g v ≠ 0) :
    g.circleZeroSet = range (fun i : Fin n ↦ (y i : UnitAddCircle)) := by
  have hmem_end : ∀ m : Fin (n + 1),
      (extCircleNodes y m : UnitAddCircle) ∈ range (fun i : Fin n ↦ (y i : UnitAddCircle)) :=
    fun m ↦ (Fin.eq_castSucc_or_eq_last m).elim
      (fun ⟨i, hi⟩ ↦ ⟨i, by rw [hi, extCircleNodes_castSucc]⟩)
      fun hm ↦ ⟨⟨0, NeZero.pos n⟩, by rw [hm, extCircleNodes_last, AddCircle.coe_add_period]⟩
  ext p
  refine ⟨fun hp ↦ ?_, fun ⟨i, hi⟩ ↦ hi ▸ (g.mem_circleZeroSet_iff _).mpr
    (by rw [toCircle_coe]; exact hy_zero i)⟩
  induction p using QuotientAddGroup.induction_on with
  | H v₀ =>
    rw [mem_circleZeroSet_iff, toCircle_coe] at hp
    let y₀ : ℝ := y ⟨0, NeZero.pos n⟩
    let v : ℝ := y₀ + Int.fract (v₀ - y₀)
    have hv₀_eq : v₀ = v + ⌊v₀ - y₀⌋ := by
      dsimp only [v, y₀]; linarith [Int.fract_add_floor (v₀ - y ⟨0, NeZero.pos n⟩)]
    have hgv : g v = 0 := by have h := (g.map_add_int v ⌊v₀ - y₀⌋).symm; rwa [← hv₀_eq, hp] at h
    have hv_Icc : v ∈ Icc y₀ (y₀ + 1) :=
      ⟨by linarith [Int.fract_nonneg (v₀ - y₀)], by linarith [Int.fract_lt_one (v₀ - y₀)]⟩
    obtain ⟨k, hk⟩ := exists_subinterval_of_mem_Icc (x := y) hv_Icc
    rw [show (v₀ : UnitAddCircle) = (v : UnitAddCircle) by rw [hv₀_eq]; simp]
    rcases eq_or_lt_of_le hk.1 with heq | hgt
    · exact heq ▸ hmem_end k.castSucc
    · rcases eq_or_lt_of_le hk.2 with heq | hlt
      · exact heq.symm ▸ hmem_end k.succ
      · exact absurd hgv (hy_nz k v ⟨hgt, hlt⟩)

private abbrev LocalCrossingSigns (f g : CircleC1VectorField) (z w δ : ℝ) : Prop :=
  ((∀ u ∈ Ico (z - δ) z, f u < 0) ∧ (∀ u ∈ Ico (z - δ) w, g u < 0) ∧
    (∀ u ∈ Ioc z (z + δ), 0 < f u) ∧ (∀ u ∈ Ioc w (z + δ), 0 < g u)) ∨
  ((∀ u ∈ Ico (z - δ) z, 0 < f u) ∧ (∀ u ∈ Ico (z - δ) w, 0 < g u) ∧
    (∀ u ∈ Ioc z (z + δ), f u < 0) ∧ (∀ u ∈ Ioc w (z + δ), g u < 0))

private lemma localCrossingSigns_neg {f g : CircleC1VectorField} {z w δ : ℝ}
    (h : LocalCrossingSigns f g z w δ) : LocalCrossingSigns (-f) (-g) z w δ := by
  simpa only [LocalCrossingSigns, neg_apply, neg_lt_zero, Left.neg_pos_iff] using h.symm

private lemma exists_unique_zero_Ioo_of_le_deriv_on_Icc {f g : CircleC1VectorField} {z δ m : ℝ}
    (hδ : 0 < δ) (hm : 0 < m) (hfz : f z = 0)
    (hf_deriv : ∀ u ∈ Icc (z - δ) (z + δ), 2 * m ≤ deriv f u)
    (hgf_der : ‖g - f‖ < m) (hgf_val : ‖g - f‖ < m * δ) :
    ∃ w ∈ Ioo (z - δ) (z + δ),
      g w = 0 ∧
      (∀ u ∈ Icc (z - δ) (z + δ), g u = 0 → u = w) ∧
      (∀ u ∈ Ico (z - δ) z, f u < 0) ∧
      (∀ u ∈ Ioc z (z + δ), 0 < f u) ∧
      (∀ u ∈ Ico (z - δ) w, g u < 0) ∧
      (∀ u ∈ Ioc w (z + δ), 0 < g u) := by
  have hg_deriv : ∀ u ∈ Icc (z - δ) (z + δ), m ≤ deriv g u := fun u hu ↦ by
    have h1 := (g - f).abs_deriv_le_norm u
    rw [deriv_sub_apply] at h1
    linarith [(abs_lt.mp (h1.trans_lt hgf_der)).1, hf_deriv u hu]
  have hz_mem : z ∈ Icc (z - δ) (z + δ) := ⟨by linarith, by linarith⟩
  have hf_left : ∀ u ∈ Ico (z - δ) z, f u < 0 := fun u hu ↦ by
    have hge := mul_sub_le_sub_of_le_deriv_on_Icc hf_deriv hu.1 hu.2 hz_mem.2
    rw [hfz, zero_sub] at hge; nlinarith [hu.2]
  have hf_right : ∀ u ∈ Ioc z (z + δ), 0 < f u := fun u hu ↦ by
    have hge := mul_sub_le_sub_of_le_deriv_on_Icc hf_deriv hz_mem.1 hu.1 hu.2
    rw [hfz, sub_zero] at hge; nlinarith [hu.1]
  have hg_left_end : g (z - δ) < 0 := by
    have hge := mul_sub_le_sub_of_le_deriv_on_Icc hf_deriv (le_refl (z - δ)) (by linarith) hz_mem.2
    rw [hfz] at hge
    have h1 := (g - f).abs_apply_le_norm (z - δ)
    rw [sub_apply] at h1; nlinarith [(abs_lt.mp (h1.trans_lt hgf_val)).2]
  have hg_right_end : 0 < g (z + δ) := by
    have hge := mul_sub_le_sub_of_le_deriv_on_Icc hf_deriv hz_mem.1 (by linarith) (le_refl (z + δ))
    rw [hfz] at hge
    have h1 := (g - f).abs_apply_le_norm (z + δ)
    rw [sub_apply] at h1; nlinarith [(abs_lt.mp (h1.trans_lt hgf_val)).1]
  obtain ⟨w, hw_Icc, hgw⟩ := intermediate_value_Icc (by linarith : z - δ ≤ z + δ)
    g.continuous_coe.continuousOn ⟨hg_left_end.le, hg_right_end.le⟩
  have hw_Ioo : w ∈ Ioo (z - δ) (z + δ) :=
    ⟨lt_of_le_of_ne hw_Icc.1 fun h ↦ by rw [← h] at hgw; linarith,
      lt_of_le_of_ne hw_Icc.2 fun h ↦ by rw [h] at hgw; linarith⟩
  have hg_left : ∀ u ∈ Ico (z - δ) w, g u < 0 := fun u hu ↦ by
    have hge := mul_sub_le_sub_of_le_deriv_on_Icc hg_deriv hu.1 hu.2 hw_Ioo.2.le
    rw [hgw, zero_sub] at hge; linarith [mul_pos hm (sub_pos.mpr hu.2)]
  have hg_right : ∀ u ∈ Ioc w (z + δ), 0 < g u := fun u hu ↦ by
    have hge := mul_sub_le_sub_of_le_deriv_on_Icc hg_deriv hw_Ioo.1.le hu.1 hu.2
    rw [hgw, sub_zero] at hge; linarith [mul_pos hm (sub_pos.mpr hu.1)]
  exact ⟨w, hw_Ioo, hgw,
    fun u hu hgu ↦ eq_of_zero_of_le_deriv_on_Icc hm hg_deriv hw_Icc hu hgw hgu,
    hf_left, hf_right, hg_left, hg_right⟩

private lemma exists_unique_zero_Ioo_of_abs_deriv_ge_on_Icc {f g : CircleC1VectorField}
    {z δ m : ℝ} (hδ : 0 < δ) (hm : 0 < m) (hfz : f z = 0)
    (hf_deriv : (∀ u ∈ Icc (z - δ) (z + δ), 2 * m ≤ deriv f u) ∨
      (∀ u ∈ Icc (z - δ) (z + δ), deriv f u ≤ -(2 * m)))
    (hgf_der : ‖g - f‖ < m) (hgf_val : ‖g - f‖ < m * δ) :
    ∃ w ∈ Ioo (z - δ) (z + δ),
      g w = 0 ∧ (∀ u ∈ Icc (z - δ) (z + δ), g u = 0 → u = w) ∧
      LocalCrossingSigns f g z w δ := by
  rcases hf_deriv with hpos | hneg
  · obtain ⟨w, hw, hgw, huniq, hfl, hfr, hgl, hgr⟩ :=
      exists_unique_zero_Ioo_of_le_deriv_on_Icc hδ hm hfz hpos hgf_der hgf_val
    exact ⟨w, hw, hgw, huniq, Or.inl ⟨hfl, hgl, hfr, hgr⟩⟩
  · have hnf_deriv : ∀ u ∈ Icc (z - δ) (z + δ), 2 * m ≤ deriv (-f) u := fun u hu ↦ by
      rw [deriv_neg_apply]; linarith [hneg u hu]
    have hnorm_eq : ‖(-g) - (-f)‖ = ‖g - f‖ := by
      rw [show (-g) - (-f) = -(g - f) by abel, norm_neg]
    obtain ⟨w, hw, hngw, huniq, hfl, hfr, hgl, hgr⟩ :=
      exists_unique_zero_Ioo_of_le_deriv_on_Icc (f := -f) (g := -g) hδ hm (by simp [hfz]) hnf_deriv
        (hnorm_eq ▸ hgf_der) (hnorm_eq ▸ hgf_val)
    refine ⟨w, hw, by simpa using hngw, fun u hu hgu ↦ huniq u hu (by simp [hgu]), ?_⟩
    simpa only [LocalCrossingSigns, neg_neg] using
      localCrossingSigns_neg (Or.inl ⟨hfl, hgl, hfr, hgr⟩ : LocalCrossingSigns (-f) (-g) z w δ)

private lemma forall_pos_on_Ioo_of_local_and_mid_bounds {f g : CircleC1VectorField}
    {a b w₁ w₂ δ μ : ℝ} (hδ : 0 < δ) (hgap : a + 4 * δ ≤ b)
    (hf_pos : ∀ u ∈ Ioo a b, 0 < f u)
    (hmid : ∀ u ∈ Icc (a + δ) (b - δ), μ ≤ |f u|)
    (hgf_μ : ‖g - f‖ < μ / 2)
    (hleft : LocalCrossingSigns f g a w₁ δ) (hright : LocalCrossingSigns f g b w₂ δ) :
    ∀ v ∈ Ioo w₁ w₂, 0 < g v := by
  intro v hv
  have hu_left : a + δ / 2 ∈ Ioo a b := ⟨by linarith, by linarith⟩
  have hu_right : b - δ / 2 ∈ Ioo a b := ⟨by linarith, by linarith⟩
  by_cases hv1 : v ≤ a + δ
  · rcases hleft with ⟨_, _, _, hgr⟩ | ⟨_, _, hfr, _⟩
    · exact hgr v ⟨hv.1, hv1⟩
    · exact absurd ((hf_pos _ hu_left).trans (hfr _ ⟨by linarith, by linarith⟩)) (lt_irrefl 0)
  · by_cases hv2 : b - δ ≤ v
    · rcases hright with ⟨hfl, _, _, _⟩ | ⟨_, hgl, _, _⟩
      · exact absurd ((hf_pos _ hu_right).trans (hfl _ ⟨by linarith, by linarith⟩)) (lt_irrefl 0)
      · exact hgl v ⟨hv2, hv.2⟩
    · push Not at hv1 hv2
      have hfv : μ ≤ f v := by
        have h := hmid v ⟨hv1.le, hv2.le⟩
        rwa [abs_of_pos (hf_pos v ⟨by linarith, by linarith⟩)] at h
      have h1 := (g - f).abs_apply_le_norm v
      rw [sub_apply] at h1
      linarith [(abs_lt.mp (h1.trans_lt hgf_μ)).1, norm_nonneg (g - f)]

private lemma finset_image_min'_pos {α : Type*} [Fintype α] [Nonempty α] (φ : α → ℝ)
    (hpos : ∀ a : α, 0 < φ a) :
    0 < (Finset.univ.image φ).min' (Finset.univ_nonempty.image φ) := by
  obtain ⟨a, -, ha⟩ :=
    Finset.mem_image.mp (Finset.min'_mem (Finset.univ.image φ) (Finset.univ_nonempty.image φ))
  exact ha ▸ hpos a

private lemma finset_image_min'_le {α : Type*} [Fintype α] [Nonempty α] (φ : α → ℝ) (a : α) :
    (Finset.univ.image φ).min' (Finset.univ_nonempty.image φ) ≤ φ a :=
  Finset.min'_le _ _ (Finset.mem_image_of_mem φ (Finset.mem_univ a))

private lemma exists_uniform_isolating_bounds_of_cyclic_zeros {f : CircleC1VectorField}
    (hf : f.HasOnlyHyperbolicZeros) {n : ℕ} [NeZero n] {x : Fin n → ℝ}
    (hx : StrictMono x)
    (hx_span : x ⟨n - 1, Nat.sub_lt (NeZero.pos n) zero_lt_one⟩ < x ⟨0, NeZero.pos n⟩ + 1)
    (hf_zeros : f.circleZeroSet = range (fun i : Fin n ↦ (x i : UnitAddCircle))) :
    ∃ δ > (0 : ℝ), ∃ m > (0 : ℝ), ∃ μ > (0 : ℝ),
      (∀ k : Fin n, extCircleNodes x k.castSucc + 4 * δ ≤ extCircleNodes x k.succ) ∧
      (∀ m₀ : Fin (n + 1),
        (∀ u ∈ Icc (extCircleNodes x m₀ - δ) (extCircleNodes x m₀ + δ), 2 * m ≤ deriv f u) ∨
        (∀ u ∈ Icc (extCircleNodes x m₀ - δ) (extCircleNodes x m₀ + δ), deriv f u ≤ -(2 * m))) ∧
      (∀ k : Fin n, ∀ u ∈ Icc (extCircleNodes x k.castSucc + δ) (extCircleNodes x k.succ - δ),
        μ ≤ |f u|) := by
  have hf_all := f.hasOnlyHyperbolicZeros_iff.mp hf
  have : Nonempty (Fin n) := ⟨⟨0, NeZero.pos n⟩⟩
  let X : Fin (n + 1) → ℝ := extCircleNodes x
  have hsmX : StrictMono X := strictMono_extCircleNodes hx hx_span
  have hX_zero : ∀ m₀ : Fin (n + 1), f (X m₀) = 0 := apply_extCircleNodes_eq_zero hf_zeros
  let gapFn : Fin n → ℝ := fun k ↦ X k.succ - X k.castSucc
  let dmin : ℝ := (Finset.univ.image gapFn).min' (Finset.univ_nonempty.image gapFn)
  have hdmin_pos : 0 < dmin := finset_image_min'_pos gapFn (extCircleNodes_step_pos hx hx_span)
  have hdmin_le : ∀ k : Fin n, dmin ≤ X k.succ - X k.castSucc := finset_image_min'_le gapFn
  let slopeFn : Fin (n + 1) → ℝ := fun m₀ ↦ |deriv f (X m₀)| / 4
  let m : ℝ := (Finset.univ.image slopeFn).min' (Finset.univ_nonempty.image slopeFn)
  have hm_pos : 0 < m := finset_image_min'_pos slopeFn fun m₀ ↦
    div_pos (abs_pos.mpr (hf_all (X m₀) (hX_zero m₀))) (by norm_num)
  have hm_le : ∀ m₀ : Fin (n + 1), 4 * m ≤ |deriv f (X m₀)| := fun m₀ ↦ by
    have hle : m ≤ |deriv f (X m₀)| / 4 := finset_image_min'_le slopeFn m₀; linarith
  have hunif : UniformContinuousOn (deriv f) (Icc (X 0 - 1) (X (Fin.last n) + 1)) :=
    isCompact_Icc.uniformContinuousOn_of_continuous f.continuous_deriv.continuousOn
  obtain ⟨r, hr_pos, hr⟩ := Metric.uniformContinuousOn_iff.mp hunif (2 * m) (by positivity)
  let δ : ℝ := min (min (1 / 2) (r / 2)) (dmin / 4)
  have hδ_pos : 0 < δ := by positivity
  have hδ_lt_one : δ < 1 := lt_of_le_of_lt ((min_le_left _ _).trans (min_le_left _ _)) (by norm_num)
  have hδ_lt_r : δ < r :=
    lt_of_le_of_lt ((min_le_left _ _).trans (min_le_right _ _)) (half_lt_self hr_pos)
  have h4δ_le : 4 * δ ≤ dmin := by linarith [min_le_right (min (1 / 2) (r / 2)) (dmin / 4)]
  have hX_deriv_sign : ∀ m₀ : Fin (n + 1),
      (∀ u ∈ Icc (X m₀ - δ) (X m₀ + δ), 2 * m ≤ deriv f u) ∨
        (∀ u ∈ Icc (X m₀ - δ) (X m₀ + δ), deriv f u ≤ -(2 * m)) := fun m₀ ↦ by
    have hm₀_lo : X 0 ≤ X m₀ := hsmX.monotone (Fin.zero_le m₀)
    have hm₀_hi : X m₀ ≤ X (Fin.last n) := hsmX.monotone (Fin.le_last m₀)
    have hosc : ∀ u ∈ Icc (X m₀ - δ) (X m₀ + δ), |deriv f u - deriv f (X m₀)| < 2 * m :=
      fun u hu ↦ by
        have hu_mem : u ∈ Icc (X 0 - 1) (X (Fin.last n) + 1) :=
          ⟨by linarith [hm₀_lo, hu.1, hδ_lt_one], by linarith [hm₀_hi, hu.2, hδ_lt_one]⟩
        have hdist : dist u (X m₀) < r := by
          rw [Real.dist_eq, abs_lt]
          exact ⟨by linarith [hu.1, hδ_lt_r], by linarith [hu.2, hδ_lt_r]⟩
        simpa only [Real.dist_eq] using
          hr u hu_mem (X m₀) ⟨by linarith, by linarith⟩ hdist
    rcases lt_or_gt_of_ne (hf_all (X m₀) (hX_zero m₀)) with hneg | hpos
    · refine Or.inr fun u hu ↦ ?_
      have h4 := hm_le m₀; rw [abs_of_neg hneg] at h4; linarith [(abs_lt.mp (hosc u hu)).2]
    · refine Or.inl fun u hu ↦ ?_
      have h4 := hm_le m₀; rw [abs_of_pos hpos] at h4; linarith [(abs_lt.mp (hosc u hu)).1]
  have hmid_min : ∀ k : Fin n,
      ∃ μk > (0 : ℝ), ∀ u ∈ Icc (X k.castSucc + δ) (X k.succ - δ), μk ≤ |f u| := fun k ↦ by
    have hlt_mid : X k.castSucc + δ < X k.succ - δ := by linarith [hdmin_le k, h4δ_le, hδ_pos]
    obtain ⟨u₀, hu₀_mem, hu₀_min⟩ := isCompact_Icc.exists_isMinOn
      ⟨X k.castSucc + δ, ⟨le_rfl, hlt_mid.le⟩⟩ f.continuous_coe.abs.continuousOn
    exact ⟨|f u₀|, abs_pos.mpr (apply_ne_zero_of_mem_Ioo_extCircleNodes hx hx_span hf_zeros k
      ⟨by linarith [hu₀_mem.1, hδ_pos], by linarith [hu₀_mem.2, hδ_pos]⟩), hu₀_min⟩
  choose μk hμk_pos hμk_le using hmid_min
  let μ : ℝ := (Finset.univ.image μk).min' (Finset.univ_nonempty.image μk)
  exact ⟨δ, hδ_pos, m, hm_pos, μ, finset_image_min'_pos μk hμk_pos,
    fun k ↦ by linarith [hdmin_le k, h4δ_le], hX_deriv_sign,
    fun k u hu ↦ (finset_image_min'_le μk k).trans (hμk_le k u hu)⟩

/-- Local $C^1$-persistence of hyperbolic zeros and cyclic sign structure: given
$f \in C^1(\mathbb{S}^1)$ with `f.HasOnlyHyperbolicZeros` and a strictly increasing cyclic tuple
$x_0 < \dots < x_{n-1} < x_0 + 1$ whose projections constitute `f.circleZeroSet`, there exists
$\varepsilon > 0$ such that every $g \in C^1(\mathbb{S}^1)$ with $\|g - f\|_1 < \varepsilon$
satisfies `g.HasOnlyHyperbolicZeros` and admits a strictly increasing cyclic tuple
$y_0 < \dots < y_{n-1} < y_0 + 1$ whose projections constitute `g.circleZeroSet`, with $f$ and $g$
having identical strict sign on every corresponding pair of complementary open arcs. -/
public theorem exists_cyclic_zeros_persistence_of_norm_sub_lt {f : CircleC1VectorField}
    (hf : f.HasOnlyHyperbolicZeros) {n : ℕ} [NeZero n] {x : Fin n → ℝ}
    (hx : StrictMono x)
    (hx_span : x ⟨n - 1, Nat.sub_lt (NeZero.pos n) zero_lt_one⟩ < x ⟨0, NeZero.pos n⟩ + 1)
    (hf_zeros : f.circleZeroSet = range (fun i : Fin n ↦ (x i : UnitAddCircle))) :
    ∃ ε > (0 : ℝ), ∀ g : CircleC1VectorField, ‖g - f‖ < ε →
      g.HasOnlyHyperbolicZeros ∧
      ∃ y : Fin n → ℝ,
        StrictMono y ∧
        y ⟨n - 1, Nat.sub_lt (NeZero.pos n) zero_lt_one⟩ < y ⟨0, NeZero.pos n⟩ + 1 ∧
        g.circleZeroSet = range (fun i : Fin n ↦ (y i : UnitAddCircle)) ∧
        ∀ k : Fin n,
          ((∀ u ∈ Ioo (extCircleNodes x k.castSucc) (extCircleNodes x k.succ), 0 < f u) ∧
            ∀ v ∈ Ioo (extCircleNodes y k.castSucc) (extCircleNodes y k.succ), 0 < g v) ∨
          ((∀ u ∈ Ioo (extCircleNodes x k.castSucc) (extCircleNodes x k.succ), f u < 0) ∧
            ∀ v ∈ Ioo (extCircleNodes y k.castSucc) (extCircleNodes y k.succ), g v < 0) := by
  let X : Fin (n + 1) → ℝ := extCircleNodes x
  have hX_zero : ∀ m₀ : Fin (n + 1), f (X m₀) = 0 := apply_extCircleNodes_eq_zero hf_zeros
  obtain ⟨δ, hδ_pos, m, hm_pos, μ, hμ_pos, hgap_all, hX_deriv_sign, hμ_le⟩ :=
    exists_uniform_isolating_bounds_of_cyclic_zeros hf hx hx_span hf_zeros
  obtain ⟨ε₀, hε₀_pos, hε₀⟩ := exists_hasOnlyHyperbolicZeros_of_norm_sub_lt hf
  let ε : ℝ := min ε₀ (min m (min (m * δ) (μ / 2)))
  refine ⟨ε, by positivity, fun g hg ↦ ⟨hε₀ g (lt_of_lt_of_le hg (min_le_left _ _)), ?_⟩⟩
  have hgf_m : ‖g - f‖ < m := lt_of_lt_of_le hg ((min_le_right _ _).trans (min_le_left _ _))
  have hgf_mδ : ‖g - f‖ < m * δ :=
    lt_of_lt_of_le hg (((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _))
  have hgf_μ : ‖g - f‖ < μ / 2 :=
    lt_of_lt_of_le hg (((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _))
  choose w hw_Ioo hgw hw_uniq hw_signs using fun m₀ : Fin (n + 1) ↦
    exists_unique_zero_Ioo_of_abs_deriv_ge_on_Icc hδ_pos hm_pos (hX_zero m₀)
      (hX_deriv_sign m₀) hgf_m hgf_mδ
  let y : Fin n → ℝ := fun i ↦ w i.castSucc
  have hy_zero : ∀ i : Fin n, g (y i) = 0 := fun i ↦ hgw i.castSucc
  have hw_last_eq : w (Fin.last n) = y ⟨0, NeZero.pos n⟩ + 1 := by
    have hX_last : X (Fin.last n) = X 0 + 1 := by
      dsimp only [X]; rw [extCircleNodes_last, extCircleNodes_zero]
    have hmem : w 0 + 1 ∈ Icc (X (Fin.last n) - δ) (X (Fin.last n) + δ) :=
      ⟨by linarith [(hw_Ioo 0).1, hX_last], by linarith [(hw_Ioo 0).2, hX_last]⟩
    exact (hw_uniq (Fin.last n) (w 0 + 1) hmem (by rw [g.map_add_one, hgw 0])).symm
  have hY_eq_w : ∀ m₀ : Fin (n + 1), extCircleNodes y m₀ = w m₀ := fun m₀ ↦ by
    rcases Fin.eq_castSucc_or_eq_last m₀ with ⟨i, rfl⟩ | rfl
    · rw [extCircleNodes_castSucc]
    · rw [extCircleNodes_last, hw_last_eq]
  have hw_mono_step : ∀ k : Fin n, w k.castSucc < w k.succ := fun k ↦ by
    linarith [(hw_Ioo k.castSucc).2, (hw_Ioo k.succ).1, hgap_all k, hδ_pos]
  have hw_sm : StrictMono w := Fin.strictMono_iff_lt_succ.mpr hw_mono_step
  have hy_sm : StrictMono y := fun _ _ hij ↦ hw_sm (Fin.castSucc_lt_castSucc_iff.mpr hij)
  have hy_span : y ⟨n - 1, Nat.sub_lt (NeZero.pos n) zero_lt_one⟩ < y ⟨0, NeZero.pos n⟩ + 1 := by
    let kn : Fin n := ⟨n - 1, Nat.sub_lt (NeZero.pos n) zero_lt_one⟩
    have hlast_succ : kn.succ = Fin.last n := Fin.ext (Nat.sub_add_cancel (NeZero.pos n))
    have hlt := hw_mono_step kn
    rwa [hlast_succ, hw_last_eq] at hlt
  have hsigns : ∀ k : Fin n,
      ((∀ u ∈ Ioo (X k.castSucc) (X k.succ), 0 < f u) ∧
        ∀ v ∈ Ioo (extCircleNodes y k.castSucc) (extCircleNodes y k.succ), 0 < g v) ∨
      ((∀ u ∈ Ioo (X k.castSucc) (X k.succ), f u < 0) ∧
        ∀ v ∈ Ioo (extCircleNodes y k.castSucc) (extCircleNodes y k.succ), g v < 0) := fun k ↦ by
    rw [hY_eq_w k.castSucc, hY_eq_w k.succ]
    rcases forall_pos_or_forall_neg_on_Ioo_extCircleNodes hx hx_span hf_zeros k with hf_pos | hf_neg
    · exact Or.inl ⟨hf_pos, forall_pos_on_Ioo_of_local_and_mid_bounds hδ_pos (hgap_all k) hf_pos
        (hμ_le k) hgf_μ (hw_signs k.castSucc) (hw_signs k.succ)⟩
    · refine Or.inr ⟨hf_neg, fun v hv ↦ ?_⟩
      have hng_pos := forall_pos_on_Ioo_of_local_and_mid_bounds hδ_pos (hgap_all k)
        (f := -f) (g := -g) (fun u hu ↦ by simp [hf_neg u hu])
        (fun u hu ↦ by simpa using hμ_le k u hu)
        (by rwa [show (-g) - (-f) = -(g - f) by abel, norm_neg])
        (localCrossingSigns_neg (hw_signs k.castSucc))
        (localCrossingSigns_neg (hw_signs k.succ)) v hv
      simpa using hng_pos
  have hg_zeros : g.circleZeroSet = range (fun i : Fin n ↦ (y i : UnitAddCircle)) := by
    refine circleZeroSet_eq_range_of_extCircleNodes_zeros hy_zero fun k v hv ↦ ?_
    rcases hsigns k with ⟨_, hg_pos⟩ | ⟨_, hg_neg⟩
    · exact (hg_pos v hv).ne'
    · exact (hg_neg v hv).ne
  exact ⟨y, hy_sm, hy_span, hg_zeros, hsigns⟩

/-- Combined cyclic lifting and local $C^1$-persistence for any $f \in C^1(\mathbb{S}^1)$ with
only hyperbolic zeros and nonempty circle zero set. -/
public theorem exists_cyclic_zeros_and_persistence_of_hasOnlyHyperbolicZeros
    {f : CircleC1VectorField}
    (hf : f.HasOnlyHyperbolicZeros) (hne : f.circleZeroSet.Nonempty) :
    ∃ (m : ℕ) (x : Fin (m + 1) → ℝ),
      StrictMono x ∧ (∀ i : Fin (m + 1), x i ∈ Ico 0 1) ∧
      x ⟨m, Nat.lt_succ_self m⟩ < x 0 + 1 ∧
      f.circleZeroSet = range (fun i : Fin (m + 1) ↦ (x i : UnitAddCircle)) ∧
      ∃ ε > (0 : ℝ), ∀ g : CircleC1VectorField, ‖g - f‖ < ε →
        g.HasOnlyHyperbolicZeros ∧ ∃ y : Fin (m + 1) → ℝ,
          StrictMono y ∧ y ⟨m, Nat.lt_succ_self m⟩ < y 0 + 1 ∧
          g.circleZeroSet = range (fun i : Fin (m + 1) ↦ (y i : UnitAddCircle)) ∧
          ∀ k : Fin (m + 1),
            ((∀ u ∈ Ioo (extCircleNodes x k.castSucc) (extCircleNodes x k.succ), 0 < f u) ∧
              ∀ v ∈ Ioo (extCircleNodes y k.castSucc) (extCircleNodes y k.succ), 0 < g v) ∨
            ((∀ u ∈ Ioo (extCircleNodes x k.castSucc) (extCircleNodes x k.succ), f u < 0) ∧
              ∀ v ∈ Ioo (extCircleNodes y k.castSucc) (extCircleNodes y k.succ), g v < 0) := by
  obtain ⟨m, x, hx_sm, hx_Ico, hx_span, hf_zeros⟩ :=
    exists_cyclic_zeros_of_hasOnlyHyperbolicZeros hf hne
  exact ⟨m, x, hx_sm, hx_Ico, hx_span, hf_zeros,
    exists_cyclic_zeros_persistence_of_norm_sub_lt hf hx_sm hx_span hf_zeros⟩

end CircleC1VectorField

end CyclicZeroPersistence

section OneDimSardRegularValue

open Filter Function Metric Set
open scoped ContDiff Topology

namespace Dynamics

private lemma exists_uniform_partition_cover {a b : ℝ} (hab : a < b) {N : ℕ} (hN_pos : 0 < N) :
    let step : ℝ := (b - a) / N
    let J : Fin N → Set ℝ := fun j ↦ Icc (a + (j.val : ℝ) * step) (a + ((j.val : ℝ) + 1) * step)
    (∀ j : Fin N, J j ⊆ Icc a b) ∧ ∀ x ∈ Icc a b, ∃ j : Fin N, x ∈ J j := by
  intro step J
  have hba_pos : 0 < b - a := sub_pos.mpr hab
  have hN_real_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
  have hstep_pos : 0 < step := div_pos hba_pos hN_real_pos
  refine ⟨fun j z hz ↦ ?_, fun x hx ↦ ?_⟩
  · have hj_nonneg : (0 : ℝ) ≤ (j.val : ℝ) * step := mul_nonneg (Nat.cast_nonneg _) hstep_pos.le
    have hj_le : ((j.val : ℝ) + 1) ≤ (N : ℝ) := by exact_mod_cast Nat.succ_le_of_lt j.isLt
    have hmul_le : ((j.val : ℝ) + 1) * step ≤ b - a := by
      have h1 := mul_le_mul_of_nonneg_right hj_le hstep_pos.le
      dsimp only [step] at h1 ⊢
      rwa [mul_div_cancel₀ _ hN_real_pos.ne'] at h1
    exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
  · rcases eq_or_lt_of_le hx.2 with hx_eq | hx_lt
    · let jlast : Fin N := ⟨N - 1, Nat.sub_lt hN_pos zero_lt_one⟩
      have hcast : ((jlast.val : ℝ) + 1) = (N : ℝ) := by
        dsimp only [jlast]; exact_mod_cast Nat.sub_add_cancel hN_pos
      have hend : a + ((jlast.val : ℝ) + 1) * step = b := by
        rw [hcast]; dsimp only [step]; rw [mul_div_cancel₀ _ hN_real_pos.ne']; ring
      exact ⟨jlast, hx_eq ▸ ⟨by linarith [hend, hstep_pos], by linarith [hend]⟩⟩
    · let k : ℕ := ⌊(x - a) / step⌋₊
      have hk_le : (k : ℝ) ≤ (x - a) / step :=
        Nat.floor_le (div_nonneg (sub_nonneg.mpr hx.1) hstep_pos.le)
      have hk_lt_real : (k : ℝ) < (N : ℝ) := by
        refine hk_le.trans_lt ?_
        dsimp only [step]
        rw [div_div_eq_mul_div, div_lt_iff₀ hba_pos]
        nlinarith [hx_lt, hN_real_pos]
      refine ⟨⟨k, by exact_mod_cast hk_lt_real⟩, ?_⟩
      have hlow : (k : ℝ) * step ≤ x - a := (le_div_iff₀ hstep_pos).mp hk_le
      have hhigh : x - a < ((k : ℝ) + 1) * step :=
        (div_lt_iff₀ hstep_pos).mp (Nat.lt_floor_add_one ((x - a) / step))
      exact ⟨by linarith, by linarith⟩

/-- One-dimensional Sard regular-value theorem on a compact interval: for any
$f : \mathbb{R} \to \mathbb{R}$ of class $C^1$ on $[a, b]$ with $a < b$ and any $\eta > 0$,
there exists a regular value $c \in (0, \eta)$ such that `derivWithin f (Icc a b) x ≠ 0` at every
$x \in [a, b]$ with $f(x) = c$. -/
public theorem exists_regular_value_Ioo_of_contDiffOn_Icc {f : ℝ → ℝ} {a b η : ℝ}
    (hab : a < b) (hcd : ContDiffOn ℝ 1 f (Icc a b)) (hη : 0 < η) :
    ∃ c ∈ Ioo 0 η, ∀ x ∈ Icc a b, f x = c → derivWithin f (Icc a b) x ≠ 0 := by
  have hdiff : DifferentiableOn ℝ f (Icc a b) := hcd.differentiableOn one_ne_zero
  have hunif : UniformContinuousOn (derivWithin f (Icc a b)) (Icc a b) :=
    isCompact_Icc.uniformContinuousOn_of_continuous
      (hcd.continuousOn_derivWithin (uniqueDiffOn_Icc hab) le_rfl)
  have hba_pos : 0 < b - a := sub_pos.mpr hab
  let δ₀ : ℝ := η / (4 * (b - a))
  have hδ₀_pos : 0 < δ₀ := by positivity
  obtain ⟨r, hr_pos, hr⟩ := Metric.uniformContinuousOn_iff.mp hunif δ₀ hδ₀_pos
  let N : ℕ := ⌊(b - a) / r⌋₊ + 1
  have hN_pos : 0 < N := Nat.succ_pos _
  have hN_real_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
  have hN_ge_one : (1 : ℝ) ≤ N := by exact_mod_cast hN_pos
  let step : ℝ := (b - a) / N
  have hstep_lt_r : step < r := by
    dsimp only [step]
    rw [div_lt_iff₀ hN_real_pos, mul_comm, ← div_lt_iff₀ hr_pos]
    have hlt := Nat.lt_floor_add_one ((b - a) / r)
    dsimp only [N]; push_cast; linarith
  let J : Fin N → Set ℝ := fun j ↦ Icc (a + (j.val : ℝ) * step) (a + ((j.val : ℝ) + 1) * step)
  obtain ⟨hJ_sub, hJ_cover⟩ := exists_uniform_partition_cover hab hN_pos
  have hJ_crit_osc : ∀ (j : Fin N) {x₀ u v : ℝ},
      x₀ ∈ J j → derivWithin f (Icc a b) x₀ = 0 → u ∈ J j → v ∈ J j →
        |f v - f u| ≤ η / (4 * (N : ℝ)) := fun j x₀ u v hx₀ hx₀_der hu hv ↦ by
    have hd_on : ∀ z ∈ J j, HasDerivWithinAt f (derivWithin f (Icc a b) z) (J j) z :=
      fun z hz ↦ ((hdiff z (hJ_sub j hz)).hasDerivWithinAt).mono (hJ_sub j)
    have hd_bound : ∀ z ∈ J j, ‖derivWithin f (Icc a b) z‖ ≤ δ₀ := fun z hz ↦ by
      have hdist : dist z x₀ < r := by
        rw [Real.dist_eq, abs_lt]
        exact ⟨by linarith [hz.1, hx₀.2, hstep_lt_r], by linarith [hz.2, hx₀.1, hstep_lt_r]⟩
      have hlt := hr z (hJ_sub j hz) x₀ (hJ_sub j hx₀) hdist
      rw [hx₀_der, Real.dist_eq, sub_zero, ← Real.norm_eq_abs] at hlt
      exact hlt.le
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      hd_on hd_bound (convex_Icc _ _) hu hv
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
    have hvu : |v - u| ≤ step := abs_le.mpr ⟨by linarith [hv.1, hu.2], by linarith [hv.2, hu.1]⟩
    have hprod : δ₀ * step = η / (4 * (N : ℝ)) := by
      dsimp only [δ₀, step]; field_simp [hba_pos.ne', hN_real_pos.ne']
    exact hmvt.trans ((mul_le_mul_of_nonneg_left hvu hδ₀_pos.le).trans_eq hprod)
  let c : Fin (N + 1) → ℝ := fun k ↦ ((k.val : ℝ) + 1) * η / ((N : ℝ) + 2)
  have hc_Ioo : ∀ k : Fin (N + 1), c k ∈ Ioo 0 η := fun k ↦ by
    have hk_pos : 0 < (k.val : ℝ) + 1 := by positivity
    have hden_pos : 0 < (N : ℝ) + 2 := by positivity
    have hk_lt : (k.val : ℝ) + 1 < (N : ℝ) + 2 := by
      have h2 : (k.val : ℝ) + 1 ≤ (N : ℝ) + 1 := by exact_mod_cast k.isLt
      linarith
    refine ⟨div_pos (mul_pos hk_pos hη) hden_pos, ?_⟩
    dsimp only [c]; rw [div_lt_iff₀ hden_pos]; nlinarith
  by_contra! hall_crit
  choose xk hxk_mem hxk_val hxk_der using fun k : Fin (N + 1) ↦ hall_crit (c k) (hc_Ioo k)
  choose φ hφ using fun k : Fin (N + 1) ↦ hJ_cover (xk k) (hxk_mem k)
  obtain ⟨k₁, k₂, hkne, hφeq⟩ := Fintype.exists_ne_map_eq_of_card_lt φ
    (by simp : Fintype.card (Fin N) < Fintype.card (Fin (N + 1)))
  have hupper : |c k₂ - c k₁| ≤ η / (4 * (N : ℝ)) := by
    rw [← hxk_val k₁, ← hxk_val k₂]
    exact hJ_crit_osc (φ k₁) (hφ k₁) (hxk_der k₁) (hφ k₁) (hφeq ▸ hφ k₂)
  have hk_gap : 1 ≤ |(k₂.val : ℝ) - (k₁.val : ℝ)| := by
    have hne_int : (k₂.val : ℤ) - (k₁.val : ℤ) ≠ 0 :=
      sub_ne_zero.mpr (by exact_mod_cast Fin.val_ne_of_ne hkne.symm)
    exact_mod_cast Int.one_le_abs hne_int
  have hden_pos : 0 < (N : ℝ) + 2 := by positivity
  have hlower : η / ((N : ℝ) + 2) ≤ |c k₂ - c k₁| := by
    rw [show c k₂ - c k₁ =
        ((k₂.val : ℝ) - (k₁.val : ℝ)) * (η / ((N : ℝ) + 2)) by dsimp only [c]; ring,
      abs_mul, abs_of_pos (div_pos hη hden_pos)]
    nlinarith [div_pos hη hden_pos]
  linarith [div_lt_div_of_pos_left hη hden_pos (by linarith : (N : ℝ) + 2 < 4 * (N : ℝ))]

end Dynamics

namespace CircleC1VectorField

/-- Constant regular-value perturbation theorem on $C^1(\mathbb{S}^1)$: for every
$f \in C^1(\mathbb{S}^1)$ and $\eta > 0$, there exists $c \in (0, \eta)$ such that
`f - CircleC1VectorField.const c` has only hyperbolic zeros and satisfies
`‖(f - CircleC1VectorField.const c) - f‖ < η`. -/
public theorem exists_regular_value_Ioo_sub_const (f : CircleC1VectorField)
    {η : ℝ} (hη : 0 < η) :
    ∃ c ∈ Ioo 0 η,
      (f - const c).HasOnlyHyperbolicZeros ∧ ‖(f - const c) - f‖ < η := by
  obtain ⟨c, hc_mem, hc_reg⟩ :=
    Dynamics.exists_regular_value_Ioo_of_contDiffOn_Icc zero_lt_one f.contDiff.contDiffOn hη
  refine ⟨c, hc_mem, (f - const c).hasOnlyHyperbolicZeros_iff.mpr fun x hx ↦ ?_, ?_⟩
  · rw [sub_apply, const_apply, sub_eq_zero] at hx
    let u : ℝ := Int.fract x
    have hu_Icc : u ∈ Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg x, (Int.fract_lt_one x).le⟩
    have hfu : f u = c := by dsimp only [u]; rw [f.map_fract x]; exact hx
    have hdw : derivWithin f (Icc 0 1) u = deriv f u :=
      (f.hasDerivAt_coe u).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one u hu_Icc)
    rw [deriv_sub_apply, deriv_const_apply, sub_zero, ← f.deriv_fract x]
    exact hdw ▸ hc_reg u hu_Icc hfu
  · rw [show (f - const c) - f = -const c by abel, norm_neg, norm_const, abs_of_pos hc_mem.1]
    exact hc_mem.2

/-- Every $f \in C^1(\mathbb{S}^1)$ can be approximated within any $\eta > 0$ in the $C^1$-norm
by a circle vector field $g \in C^1(\mathbb{S}^1)$ with only hyperbolic zeros. -/
public theorem exists_hasOnlyHyperbolicZeros_norm_sub_lt (f : CircleC1VectorField)
    {η : ℝ} (hη : 0 < η) :
    ∃ g : CircleC1VectorField, g.HasOnlyHyperbolicZeros ∧ ‖g - f‖ < η := by
  obtain ⟨c, -, hg, hnorm⟩ := f.exists_regular_value_Ioo_sub_const hη
  exact ⟨f - const c, hg, hnorm⟩

/-- The set $\{g \in C^1(\mathbb{S}^1) : g.\mathrm{HasOnlyHyperbolicZeros}\}$ is dense in
`CircleC1VectorField` with respect to the $C^1$-norm topology. -/
public theorem dense_setOf_hasOnlyHyperbolicZeros :
    Dense {g : CircleC1VectorField | g.HasOnlyHyperbolicZeros} := by
  rw [Metric.dense_iff]
  intro f ε hε
  obtain ⟨g, hg, hnorm⟩ := f.exists_hasOnlyHyperbolicZeros_norm_sub_lt hε
  exact ⟨g, by rwa [Metric.mem_ball, dist_eq_norm], hg⟩

end CircleC1VectorField

end OneDimSardRegularValue
