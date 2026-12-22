module

public import PaperLib.Topology.Hyperspace.Fuzzy.NormalFuzzy
public import Mathlib.Topology.MetricSpace.Closeds

import Mathlib.Analysis.Real.Cardinality

/-!
# Supremum Metric Space on Normal Fuzzy Sets

This module equips `FuzzySet.NormalFuzzySet X` on a metric space $X$ with the supremum metric
$d_\infty(u, v) = \sup_{\alpha \in [0, 1]} d_H(u_\alpha, v_\alpha)$, packaged via the wrapper
type `FuzzySet.FuzzySupSpace X`, together with the isometric embedding of
`TopologicalSpace.NonemptyCompacts X`, continuity of Zadeh's extension $\widehat{f}$ (and its
converse via singletons), the finite level-cut $\varepsilon$-approximation partition lemma,
completeness of `FuzzySupSpace X` for complete $X$, non-separability for nontrivial $X$, and
concrete `[Nontrivial]` witnesses on $\mathbb{R}$.

## Main declarations

- `FuzzySet.FuzzySupSpace`: wrapper type over `NormalFuzzySet X` carrying the supremum metric,
  with `ofNormal`, `toNormal`, `FunLike`, `ext`, `toNormal_ofNormal`, `ofNormal_toNormal`,
  `ofNormal_injective`, `toNormal_injective`, and `equivNormalFuzzySet`.
- `FuzzySet.supDist`: supremum Hausdorff distance $\sup_{\alpha \in [0, 1]} d_H(u_\alpha, v_\alpha)$
  on `NormalFuzzySet X`, with `supDist_def`, `bddAbove_range_dist_levelCompact`,
  `dist_levelCompact_le_supDist`, `supDist_le`, `supDist_nonneg`, `supDist_self`, `supDist_comm`,
  `supDist_triangle`, and `eq_of_supDist_eq_zero`.
- `FuzzySet.FuzzySupSpace.instMetricSpace`: `MetricSpace (FuzzySupSpace X)` with `dist_eq`,
  `dist_levelCompact_le_dist`, and `dist_le_of_forall`.
- `FuzzySet.FuzzySupSpace.ofCompact`, `FuzzySet.FuzzySupSpace.isometry_ofCompact`: isometric
  embedding of `TopologicalSpace.NonemptyCompacts X` into `FuzzySupSpace X`.
- `FuzzySet.FuzzySupSpace.zadehMap`, `FuzzySet.FuzzySupSpace.continuous_zadehMap`,
  `FuzzySet.FuzzySupSpace.continuous_of_continuous_ofCompact_singleton`: Zadeh extension on
  `FuzzySupSpace X`, algebraic laws (`toNormal_zadehMap`, `zadehMap_ofCompact`, `zadehMap_id`,
  `zadehMap_comp`, `zadehMap_iterate`), and equivalence between continuity of $f$ and continuity
  of $\widehat{f}$ in $d_\infty$.
- `FuzzySet.NormalFuzzySet.exists_levelPartition_dist_lt`: finite partition
  $0 = \alpha_0 < \alpha_1 < \dots < \alpha_N = 1$ approximating level cuts within $\varepsilon$.
- `FuzzySet.FuzzySupSpace.instCompleteSpace`, `FuzzySet.FuzzySupSpace.not_separableSpace`:
  completeness of `FuzzySupSpace X` when $X$ is complete, and non-separability whenever $X$ has at
  least two distinct points.
- `FuzzySet.exists_nontrivial_supDist_pos`,
  `FuzzySet.exists_nontrivial_continuous_zadehMap_fuzzySupSpace`: `[Nontrivial]` witnesses on
  $\mathbb{R}$.

## References

* Illych Alvarez, Antoni López-Martínez, Alfred Peris, *Recurrence in collective dynamics: From
  the hyperspace to fuzzy dynamical systems*, arXiv:2406.15826 (2025) (source licensed under CC
  BY 4.0).
-/

@[expose] public section

open Set Topology TopologicalSpace Filter Metric

open scoped Topology

namespace FuzzySet

/-! ### Part 1: Wrapper Space `FuzzySupSpace` -/

/-- Wrapper type over `NormalFuzzySet X` carrying the supremum Hausdorff metric $d_\infty$. -/
structure FuzzySupSpace (X : Type*) [TopologicalSpace X] where
  /-- Construct a `FuzzySupSpace X` element from a `NormalFuzzySet X`. -/
  ofNormal ::
  /-- Underlying `NormalFuzzySet X`. -/
  toNormal : NormalFuzzySet X

namespace FuzzySupSpace

section Basic
variable {X : Type*} [TopologicalSpace X]

/-- `FunLike` instance coercing `u : FuzzySupSpace X` to its underlying membership function
`X → unitInterval`. -/
instance : FunLike (FuzzySupSpace X) X unitInterval where
  coe u := u.toNormal
  coe_injective u v h := by
    cases u; cases v
    exact congrArg ofNormal (DFunLike.coe_injective h)

/-- Extensionality for `FuzzySupSpace X`: pointwise equal fuzzy sets are equal. -/
@[ext]
lemma ext {u v : FuzzySupSpace X} (h : ∀ x, u x = v x) : u = v :=
  DFunLike.ext u v h

/-- Extracting `toNormal` from `ofNormal u` returns `u`. -/
@[simp] lemma toNormal_ofNormal (u : NormalFuzzySet X) : (ofNormal u).toNormal = u := rfl

/-- Wrapping `u.toNormal` in `ofNormal` returns `u`. -/
@[simp, grind =] lemma ofNormal_toNormal (u : FuzzySupSpace X) : ofNormal u.toNormal = u := rfl

/-- Coercion of `ofNormal u` to a function `X → unitInterval` equals `⇑u`. -/
lemma coe_ofNormal (u : NormalFuzzySet X) : ⇑(ofNormal u) = u := rfl

/-- Pointwise evaluation of `ofNormal u` equals `u x`. -/
@[simp, grind =] lemma ofNormal_apply (u : NormalFuzzySet X) (x : X) : ofNormal u x = u x := rfl

/-- `FuzzySupSpace.ofNormal` is injective. -/
lemma ofNormal_injective : Function.Injective (ofNormal : NormalFuzzySet X → FuzzySupSpace X) :=
  fun _ _ h ↦ congrArg toNormal h

/-- `FuzzySupSpace.toNormal` is injective. -/
lemma toNormal_injective : Function.Injective (toNormal : FuzzySupSpace X → NormalFuzzySet X) :=
  fun u v h ↦ by rw [← ofNormal_toNormal u, ← ofNormal_toNormal v, h]

/-- Equivalence between `FuzzySupSpace X` and `NormalFuzzySet X`. -/
def equivNormalFuzzySet : FuzzySupSpace X ≃ NormalFuzzySet X where
  toFun := toNormal
  invFun := ofNormal
  left_inv := ofNormal_toNormal
  right_inv := toNormal_ofNormal

/-- Forward evaluation of `equivNormalFuzzySet`. -/
@[simp, grind =] lemma equivNormalFuzzySet_apply (u : FuzzySupSpace X) :
    equivNormalFuzzySet u = u.toNormal := rfl

/-- Inverse evaluation of `equivNormalFuzzySet`. -/
@[simp, grind =] lemma equivNormalFuzzySet_symm_apply (u : NormalFuzzySet X) :
    equivNormalFuzzySet.symm u = ofNormal u := rfl

end Basic

section Hausdorff
variable {X : Type*} [TopologicalSpace X] [T2Space X]

/-- Characteristic normal fuzzy set $\chi_K$ embedded into `FuzzySupSpace X`. -/
noncomputable def ofCompact (K : TopologicalSpace.NonemptyCompacts X) : FuzzySupSpace X :=
  ofNormal (NormalFuzzySet.ofCompact K)

/-- Underlying normal fuzzy set of `FuzzySupSpace.ofCompact K`. -/
@[simp, grind =] lemma toNormal_ofCompact (K : TopologicalSpace.NonemptyCompacts X) :
    (ofCompact K).toNormal = NormalFuzzySet.ofCompact K := rfl

/-- The characteristic embedding `ofCompact` into `FuzzySupSpace X` is injective. -/
lemma ofCompact_injective :
    Function.Injective (ofCompact : TopologicalSpace.NonemptyCompacts X → FuzzySupSpace X) :=
  fun _ _ h ↦ NormalFuzzySet.ofCompact_injective (congrArg toNormal h)

/-- Zadeh extension of a continuous self-map `f : X → X` on `FuzzySupSpace X`. -/
noncomputable def zadehMap (f : X → X) (hf : Continuous f) (u : FuzzySupSpace X) :
    FuzzySupSpace X :=
  ofNormal (u.toNormal.zadehMap f hf)

/-- Definitional unfolding of `FuzzySupSpace.zadehMap`. -/
lemma zadehMap_def (f : X → X) (hf : Continuous f) (u : FuzzySupSpace X) :
    zadehMap f hf u = ofNormal (u.toNormal.zadehMap f hf) := rfl

/-- Pointwise evaluation of `FuzzySupSpace.zadehMap`. -/
lemma zadehMap_apply (f : X → X) (hf : Continuous f) (u : FuzzySupSpace X) (y : X) :
    zadehMap f hf u y = u.toNormal.zadehMap f hf y := rfl

/-- Underlying normal fuzzy set of `zadehMap f hf u`. -/
@[simp, grind =] lemma toNormal_zadehMap (f : X → X) (hf : Continuous f) (u : FuzzySupSpace X) :
    (zadehMap f hf u).toNormal = u.toNormal.zadehMap f hf := rfl

/-- Zadeh's extension on `FuzzySupSpace X` maps characteristic sets to image characteristic
sets. -/
@[simp, grind =] theorem zadehMap_ofCompact {f : X → X} {hf : Continuous f}
    (K : TopologicalSpace.NonemptyCompacts X) :
    zadehMap f hf (ofCompact K) = ofCompact (TopologicalSpace.NonemptyCompacts.map f hf K) :=
  toNormal_injective (NormalFuzzySet.zadehMap_ofCompact K)

/-- Identity law for Zadeh's extension on `FuzzySupSpace X`. -/
@[simp, grind =] theorem zadehMap_id (u : FuzzySupSpace X) : zadehMap id continuous_id u = u :=
  toNormal_injective (NormalFuzzySet.zadehMap_id u.toNormal)

/-- Composition law for Zadeh's extension on `FuzzySupSpace X`. -/
theorem zadehMap_comp (g f : X → X) (hg : Continuous g) (hf : Continuous f)
    (u : FuzzySupSpace X) :
    zadehMap (g ∘ f) (hg.comp hf) u = zadehMap g hg (zadehMap f hf u) :=
  toNormal_injective (NormalFuzzySet.zadehMap_comp g f hg hf u.toNormal)

/-- Iteration law for Zadeh's extension on `FuzzySupSpace X`. -/
@[simp, grind =] theorem zadehMap_iterate (f : X → X) (hf : Continuous f) (n : ℕ)
    (u : FuzzySupSpace X) :
    (zadehMap f hf)^[n] u = zadehMap (f^[n]) (hf.iterate n) u := by
  have h_it : ∀ k : ℕ, ((zadehMap f hf)^[k] u).toNormal =
      (NormalFuzzySet.zadehMap f hf)^[k] u.toNormal := by
    intro k; induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', toNormal_zadehMap, ih]
  exact toNormal_injective ((h_it n).trans (NormalFuzzySet.zadehMap_iterate f hf n u.toNormal))

end Hausdorff

end FuzzySupSpace

/-! ### Part 2: Supremum Metric on `NormalFuzzySet X` and `FuzzySupSpace X` -/

section SupDist
variable {X : Type*} [MetricSpace X]

/-- Supremum Hausdorff distance
$d_\infty(u, v) = \sup_{\alpha \in [0, 1]} d_H(u_\alpha, v_\alpha)$ between normal fuzzy sets
on a metric space `X`. -/
noncomputable def supDist (u v : NormalFuzzySet X) : ℝ :=
  sSup (Set.range fun α : unitInterval ↦ dist (u.levelCompact α) (v.levelCompact α))

/-- Definitional unfolding of `FuzzySet.supDist`. -/
lemma supDist_def (u v : NormalFuzzySet X) :
    supDist u v =
      sSup (Set.range fun α : unitInterval ↦ dist (u.levelCompact α) (v.levelCompact α)) := rfl

/-- The range of Hausdorff distances between $\alpha$-level cuts of `u` and `v` is bounded
above. -/
lemma bddAbove_range_dist_levelCompact (u v : NormalFuzzySet X) :
    BddAbove (Set.range fun α : unitInterval ↦ dist (u.levelCompact α) (v.levelCompact α)) := by
  refine ⟨Metric.diam (u.levelCut 0 ∪ v.levelCut 0), ?_⟩
  rintro _ ⟨α, rfl⟩
  dsimp only
  rw [TopologicalSpace.NonemptyCompacts.dist_eq, NormalFuzzySet.coe_levelCompact,
    NormalFuzzySet.coe_levelCompact]
  refine (Metric.hausdorffDist_le_diam (u.levelCut_nonempty α) (u.isCompact_levelCut α).isBounded
    (v.levelCut_nonempty α) (v.isCompact_levelCut α).isBounded).trans ?_
  exact Metric.diam_mono
    (union_subset_union (u.levelCut_antitone unitInterval.nonneg')
      (v.levelCut_antitone unitInterval.nonneg'))
    ((u.isCompact_levelCut 0).union (v.isCompact_levelCut 0)).isBounded

/-- Each level-cut Hausdorff distance is bounded above by `supDist u v`. -/
lemma dist_levelCompact_le_supDist (u v : NormalFuzzySet X) (α : unitInterval) :
    dist (u.levelCompact α) (v.levelCompact α) ≤ supDist u v :=
  le_csSup (bddAbove_range_dist_levelCompact u v) ⟨α, rfl⟩

/-- Upper bound criterion for `supDist u v`: if every level-cut Hausdorff distance is at most `r`,
then `supDist u v ≤ r`. -/
lemma supDist_le {u v : NormalFuzzySet X} {r : ℝ}
    (h : ∀ α : unitInterval, dist (u.levelCompact α) (v.levelCompact α) ≤ r) :
    supDist u v ≤ r :=
  csSup_le (Set.range_nonempty _) (Set.forall_mem_range.mpr h)

/-- `supDist u v` is nonnegative. -/
lemma supDist_nonneg (u v : NormalFuzzySet X) : 0 ≤ supDist u v :=
  dist_nonneg.trans (dist_levelCompact_le_supDist u v 0)

/-- The supremum distance from `u` to itself vanishes. -/
@[simp] lemma supDist_self (u : NormalFuzzySet X) : supDist u u = 0 :=
  le_antisymm (supDist_le fun _ ↦ by simp) (supDist_nonneg u u)

/-- Symmetry of `supDist`. -/
lemma supDist_comm (u v : NormalFuzzySet X) : supDist u v = supDist v u := by
  simp only [supDist_def, dist_comm]

/-- Triangle inequality for `supDist`. -/
lemma supDist_triangle (u v w : NormalFuzzySet X) :
    supDist u w ≤ supDist u v + supDist v w :=
  supDist_le fun α ↦ (dist_triangle _ (v.levelCompact α) _).trans
    (add_le_add (dist_levelCompact_le_supDist u v α) (dist_levelCompact_le_supDist v w α))

/-- If `supDist u v = 0`, then `u = v`. -/
lemma eq_of_supDist_eq_zero {u v : NormalFuzzySet X} (h : supDist u v = 0) : u = v :=
  NormalFuzzySet.ext_levelCompact_iff.mpr fun α ↦ eq_of_dist_eq_zero
    (le_antisymm (h ▸ dist_levelCompact_le_supDist u v α) dist_nonneg)

end SupDist

namespace FuzzySupSpace

section Metric
variable {X : Type*} [MetricSpace X]

/-- `MetricSpace` instance on `FuzzySupSpace X` induced by the supremum metric `supDist`. -/
noncomputable instance instMetricSpace : MetricSpace (FuzzySupSpace X) where
  dist u v := supDist u.toNormal v.toNormal
  dist_self u := supDist_self u.toNormal
  dist_comm u v := supDist_comm u.toNormal v.toNormal
  dist_triangle u v w := supDist_triangle u.toNormal v.toNormal w.toNormal
  eq_of_dist_eq_zero h := toNormal_injective (eq_of_supDist_eq_zero h)

/-- The distance on `FuzzySupSpace X` equals `supDist u.toNormal v.toNormal`. -/
@[simp, grind =] lemma dist_eq (u v : FuzzySupSpace X) :
    dist u v = supDist u.toNormal v.toNormal := rfl

/-- Each level-cut Hausdorff distance is bounded above by the distance in `FuzzySupSpace X`. -/
lemma dist_levelCompact_le_dist (u v : FuzzySupSpace X) (α : unitInterval) :
    dist (u.toNormal.levelCompact α) (v.toNormal.levelCompact α) ≤ dist u v :=
  dist_levelCompact_le_supDist u.toNormal v.toNormal α

/-- Upper bound criterion for `dist` in `FuzzySupSpace X`. -/
lemma dist_le_of_forall {u v : FuzzySupSpace X} {r : ℝ}
    (h : ∀ α : unitInterval, dist (u.toNormal.levelCompact α) (v.toNormal.levelCompact α) ≤ r) :
    dist u v ≤ r :=
  supDist_le h

/-- The characteristic embedding `FuzzySupSpace.ofCompact` is an isometry from
`TopologicalSpace.NonemptyCompacts X` into `FuzzySupSpace X`. -/
theorem isometry_ofCompact :
    Isometry (ofCompact : TopologicalSpace.NonemptyCompacts X → FuzzySupSpace X) := by
  refine Isometry.of_dist_eq fun K L ↦ le_antisymm ?_ ?_
  · refine dist_le_of_forall fun α ↦ ?_
    simp only [toNormal_ofCompact, NormalFuzzySet.levelCompact_ofCompact, le_rfl]
  · have h0 := dist_levelCompact_le_dist (ofCompact K) (ofCompact L) 0
    simpa only [toNormal_ofCompact, NormalFuzzySet.levelCompact_ofCompact] using h0

/-- Continuity of Zadeh's extension `FuzzySupSpace.zadehMap f hf` in the supremum metric on any
metric space `X`. -/
theorem continuous_zadehMap {f : X → X} (hf : Continuous f) :
    Continuous (zadehMap f hf) := by
  classical
  refine Metric.continuous_iff.mpr fun u ε hε ↦ ?_
  have hr : ∀ x : X, ∃ r > 0, ∀ y : X, dist y x < 2 * r → dist (f y) (f x) < ε / 4 := by
    intro x
    obtain ⟨η, hη, hηf⟩ := Metric.continuous_iff.mp hf x (ε / 4) (by positivity)
    exact ⟨η / 2, half_pos hη, fun y hy ↦ hηf y (by linarith)⟩
  choose r hr_pos hr_map using hr
  obtain ⟨t, _, ht_cov⟩ := u.toNormal.isCompact_zeroCut_set.elim_nhds_subcover
    (fun z ↦ Metric.ball z (r z)) (fun z _ ↦ Metric.ball_mem_nhds z (hr_pos z))
  have ht_ne : t.Nonempty := by
    obtain ⟨x₀, hx₀⟩ := u.toNormal.levelCut_nonempty 0
    rw [NormalFuzzySet.levelCut_zero] at hx₀
    exact let ⟨z, hz⟩ := mem_iUnion₂.mp (ht_cov hx₀); ⟨z, hz.1⟩
  let δ : ℝ := t.inf' ht_ne r
  refine ⟨δ, (Finset.lt_inf'_iff ht_ne).mpr fun z _ ↦ hr_pos z,
    fun v hvu ↦ lt_of_le_of_lt (dist_le_of_forall fun α ↦ ?_) (half_lt_self hε)⟩
  rw [TopologicalSpace.NonemptyCompacts.dist_eq, NormalFuzzySet.coe_levelCompact,
    NormalFuzzySet.coe_levelCompact, toNormal_zadehMap, toNormal_zadehMap,
    NormalFuzzySet.levelCut_zadehMap, NormalFuzzySet.levelCut_zadehMap]
  have h_lvl : dist (v.toNormal.levelCompact α) (u.toNormal.levelCompact α) < δ :=
    (dist_levelCompact_le_dist v u α).trans_lt hvu
  have h_near : ∀ y ∈ v.toNormal.levelCut α, ∀ x ∈ u.toNormal.levelCut α,
      dist y x < δ → dist (f y) (f x) ≤ ε / 2 := by
    intro y _ x hx hdx
    have hx0 : x ∈ u.toNormal.zeroCut := by
      rw [← NormalFuzzySet.levelCut_zero]
      exact u.toNormal.levelCut_antitone unitInterval.nonneg' hx
    obtain ⟨x₀, hx₀t, hxx₀⟩ := mem_iUnion₂.mp (ht_cov hx0)
    have hδ_le : δ ≤ r x₀ := Finset.inf'_le r hx₀t
    have hdx₀ : dist x x₀ < r x₀ := mem_ball.mp hxx₀
    have hdyx₀ : dist y x₀ < 2 * r x₀ := by
      calc dist y x₀ ≤ dist y x + dist x x₀ := dist_triangle y x x₀
        _ < δ + r x₀ := add_lt_add hdx hdx₀
        _ ≤ r x₀ + r x₀ := add_le_add hδ_le le_rfl
        _ = 2 * r x₀ := (two_mul _).symm
    calc dist (f y) (f x) ≤ dist (f y) (f x₀) + dist (f x₀) (f x) := dist_triangle _ _ _
      _ ≤ dist (f y) (f x₀) + dist (f x) (f x₀) := by rw [dist_comm (f x₀) (f x)]
      _ ≤ ε / 4 + ε / 4 :=
        add_le_add (hr_map x₀ y hdyx₀).le
          (hr_map x₀ x (hdx₀.trans (lt_two_mul_self (hr_pos x₀)))).le
      _ = ε / 2 := by ring
  refine Metric.hausdorffDist_le_of_mem_dist (by positivity) ?_ ?_
  · rintro _ ⟨y, hy, rfl⟩
    obtain ⟨x, hx, hdx⟩ := Metric.exists_dist_lt_of_hausdorffDist_lt hy h_lvl
      (edist_ne_top (v.toNormal.levelCompact α) (u.toNormal.levelCompact α))
    exact ⟨f x, mem_image_of_mem f hx, h_near y hy x hx hdx⟩
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨y, hy, hdy⟩ := Metric.exists_dist_lt_of_hausdorffDist_lt' hx h_lvl
      (edist_ne_top (v.toNormal.levelCompact α) (u.toNormal.levelCompact α))
    exact ⟨f y, mem_image_of_mem f hy, by rw [dist_comm]; exact h_near y hy x hx hdy⟩

/-- Converse continuity principle for Zadeh-like maps on `FuzzySupSpace X`: if a continuous map
`g : FuzzySupSpace X → FuzzySupSpace X` extends `f : X → X` on characteristic singletons, then
`f` is continuous. -/
theorem continuous_of_continuous_ofCompact_singleton {f : X → X}
    {g : FuzzySupSpace X → FuzzySupSpace X} (hg : Continuous g)
    (hfg : ∀ x : X, g (ofCompact {x}) = ofCompact {f x}) : Continuous f := by
  let ι : X → FuzzySupSpace X := fun x ↦ ofCompact {x}
  have h_iso : Isometry ι :=
    isometry_ofCompact.comp TopologicalSpace.NonemptyCompacts.isometry_singleton
  have h_eq : ι ∘ f = g ∘ ι := funext fun x ↦ (hfg x).symm
  exact h_iso.isUniformInducing.isInducing.continuous_iff.mpr (h_eq.symm ▸ hg.comp h_iso.continuous)

end Metric

end FuzzySupSpace

/-! ### Part 3: Level-Cut $\varepsilon$-Approximation Partition Lemma -/

private lemma le_of_forall_Ioo_lt_le {α v : unitInterval} (hα : 0 < α)
    (h : ∀ β : unitInterval, 0 < β → β < α → β ≤ v) : α ≤ v := by
  by_contra! hv
  let β : unitInterval := ⟨((v : ℝ) + (α : ℝ)) / 2,
    ⟨by linarith [unitInterval.nonneg v, unitInterval.nonneg α],
      by linarith [unitInterval.le_one v, unitInterval.le_one α]⟩⟩
  have hβ0 : 0 < β := by
    rw [← unitInterval.coe_pos]; dsimp [β]
    linarith [unitInterval.nonneg v, unitInterval.coe_pos.mpr hα]
  have hβα : β < α := by
    rw [← Subtype.coe_lt_coe]; dsimp [β]; linarith [Subtype.coe_lt_coe.mpr hv]
  have hle := Subtype.coe_le_coe.mpr (h β hβ0 hβα)
  dsimp [β] at hle; linarith [Subtype.coe_lt_coe.mpr hv]

private lemma nonempty_Ioo_zero {α : unitInterval} (hα : 0 < α) :
    (Set.Ioo (0 : unitInterval) α).Nonempty := by
  refine ⟨⟨(α : ℝ) / 2, by linarith [unitInterval.nonneg α], by linarith [unitInterval.le_one α]⟩,
    ?_, ?_⟩
  · rw [← unitInterval.coe_pos]; exact half_pos (unitInterval.coe_pos.mpr hα)
  · rw [← Subtype.coe_lt_coe]; exact half_lt_self (unitInterval.coe_pos.mpr hα)

private lemma levelCut_rightContinuous_zero {X : Type*} [MetricSpace X] (u : NormalFuzzySet X)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ α₀ : unitInterval, 0 < α₀ ∧
      ∀ β : unitInterval, β ≤ α₀ → dist (u.levelCompact 0) (u.levelCompact β) ≤ ε / 4 := by
  classical
  obtain ⟨t, ht_mem, ht_cov⟩ := u.isCompact_zeroCut_set.elim_nhds_subcover
    (fun z ↦ Metric.ball z (ε / 8)) (fun z _ ↦ Metric.ball_mem_nhds z (by positivity))
  have ht_ne : t.Nonempty := by
    obtain ⟨x₀, hx₀⟩ := u.levelCut_nonempty 0
    rw [NormalFuzzySet.levelCut_zero] at hx₀
    exact let ⟨z, hz⟩ := mem_iUnion₂.mp (ht_cov hx₀); ⟨z, hz.1⟩
  have hy_ex : ∀ z : X, z ∈ t → ∃ y : X, 0 < u y ∧ dist z y < ε / 8 := by
    intro z hz
    obtain ⟨y, hy_pos, hy_ball⟩ :=
      Metric.mem_closure_iff.mp (u.zeroCut_def ▸ ht_mem z hz) (ε / 8) (by positivity)
    exact ⟨y, mem_ofPred_eq.mp hy_pos, hy_ball⟩
  choose y hy_pos hy_dist using fun z : t ↦ hy_ex z.val z.property
  have ht_attach_ne : t.attach.Nonempty := Finset.attach_nonempty_iff.mpr ht_ne
  let α₀ : unitInterval := t.attach.inf' ht_attach_ne fun z ↦ u (y z)
  refine ⟨α₀, (Finset.lt_inf'_iff ht_attach_ne).mpr fun z _ ↦ hy_pos z, fun β hβα₀ ↦ ?_⟩
  rw [TopologicalSpace.NonemptyCompacts.dist_eq, NormalFuzzySet.coe_levelCompact,
    NormalFuzzySet.coe_levelCompact]
  refine Metric.hausdorffDist_le_of_mem_dist (by positivity) ?_ ?_
  · intro x hx
    rw [NormalFuzzySet.levelCut_zero] at hx
    obtain ⟨z, hzt, hxz⟩ := mem_iUnion₂.mp (ht_cov hx)
    have hyz_mem : y ⟨z, hzt⟩ ∈ u.levelCut β := by
      by_cases hβ : β = 0
      · subst hβ; rw [NormalFuzzySet.levelCut_zero]
        exact u.mem_zeroCut_of_pos (hy_pos ⟨z, hzt⟩)
      · rw [NormalFuzzySet.levelCut_of_pos u (unitInterval.pos_iff_ne_zero.mpr hβ)]
        exact hβα₀.trans (Finset.inf'_le (fun z ↦ u (y z)) (Finset.mem_attach t ⟨z, hzt⟩))
    refine ⟨y ⟨z, hzt⟩, hyz_mem, ?_⟩
    calc dist x (y ⟨z, hzt⟩) ≤ dist x z + dist z (y ⟨z, hzt⟩) := dist_triangle _ _ _
      _ ≤ ε / 8 + ε / 8 := add_le_add (mem_ball.mp hxz).le (hy_dist ⟨z, hzt⟩).le
      _ = ε / 4 := by ring
  · intro x hx
    exact ⟨x, u.levelCut_antitone unitInterval.nonneg' hx, by rw [dist_self]; positivity⟩

private lemma levelCut_leftContinuous {X : Type*} [MetricSpace X] (u : NormalFuzzySet X)
    {γ : unitInterval} (hγ : 0 < γ) {η : ℝ} (hη : 0 < η) :
    ∃ δ : unitInterval, δ < γ ∧
      ∀ β ∈ Set.Ioc δ γ, dist (u.levelCompact β) (u.levelCompact γ) < η := by
  classical
  let U : Set X := {x : X | Metric.infDist x (u.levelCut γ) < η / 2}
  have hU_open : IsOpen U := isOpen_lt (Metric.continuous_infDist_pt _) continuous_const
  have h_cov : u.zeroCut \ U ⊆ ⋃ β : Set.Ioo (0 : unitInterval) γ, (u.levelCut β.val)ᶜ := by
    intro x ⟨_, hxU⟩
    by_contra h_all
    simp only [mem_iUnion, mem_compl_iff, not_exists, not_not] at h_all
    have h_mem_γ : x ∈ u.levelCut γ := by
      rw [NormalFuzzySet.levelCut_of_pos u hγ]
      exact le_of_forall_Ioo_lt_le hγ fun β hβ0 hβγ ↦
        (u.mem_levelCut_of_pos hβ0).mp (h_all ⟨β, hβ0, hβγ⟩)
    exact hxU (by simp [U, Metric.infDist_zero_of_mem h_mem_γ, hη])
  obtain ⟨s, hs⟩ := (u.isCompact_zeroCut_set.diff hU_open).elim_finite_subcover
    (fun β : Set.Ioo (0 : unitInterval) γ ↦ (u.levelCut β.val)ᶜ)
    (fun β ↦ (u.isClosed_levelCut β.val).isOpen_compl) h_cov
  let δ : unitInterval := if hne : s.Nonempty then s.sup' hne (fun β ↦ β.val) else 0
  have hδ_lt : δ < γ := by
    dsimp only [δ]
    split_ifs with hne
    · exact (Finset.sup'_lt_iff hne).mpr fun β _ ↦ β.property.2
    · exact hγ
  refine ⟨δ, hδ_lt, fun β ⟨hδβ, hβγ⟩ ↦ lt_of_le_of_lt ?_ (half_lt_self hη)⟩
  rw [TopologicalSpace.NonemptyCompacts.dist_eq, NormalFuzzySet.coe_levelCompact,
    NormalFuzzySet.coe_levelCompact]
  refine Metric.hausdorffDist_le_of_mem_dist (by positivity) ?_ ?_
  · intro x hx
    have hx0 : x ∈ u.zeroCut := by
      rw [← NormalFuzzySet.levelCut_zero]; exact u.levelCut_antitone unitInterval.nonneg' hx
    have hxU : x ∈ U := by
      by_contra hxnU
      obtain ⟨β', hβ's, hx_not⟩ := mem_iUnion₂.mp (hs ⟨hx0, hxnU⟩)
      have hβ'δ : β'.val ≤ δ := by
        have hne : s.Nonempty := ⟨β', hβ's⟩
        dsimp only [δ]; split_ifs
        exact Finset.le_sup' (fun b : Set.Ioo (0 : unitInterval) γ ↦ b.val) hβ's
      exact hx_not (u.levelCut_antitone (hβ'δ.trans_lt hδβ).le hx)
    obtain ⟨y, hy, hxy⟩ := (Metric.infDist_lt_iff (u.levelCut_nonempty γ)).mp hxU
    exact ⟨y, hy, hxy.le⟩
  · intro y hy
    exact ⟨y, u.levelCut_antitone hβγ hy, by rw [dist_self]; positivity⟩

private lemma append_levelList_step {X : Type*} [MetricSpace X] (u : NormalFuzzySet X)
    {ε : ℝ} {α₀ γ' γ : unitInterval} (hα₀γ' : α₀ ≤ γ') (hγ'γ : γ' < γ)
    {L' : List unitInterval} (hL'h : L'.head? = some α₀) (hL'l : L'.getLast? = some γ')
    (hL'Icc : ∀ a ∈ L', a ∈ Set.Icc α₀ γ') (hL'pw : L'.Pairwise (· < ·))
    (hL'adj : ∀ (i : ℕ) (_ : i + 1 < L'.length), ∀ β ∈ Set.Ioc L'[i] L'[i + 1],
      dist (u.levelCompact β) (u.levelCompact L'[i + 1]) < ε)
    (hIoc : ∀ β ∈ Set.Ioc γ' γ, dist (u.levelCompact β) (u.levelCompact γ) < ε) :
    ∃ L : List unitInterval,
      L.head? = some α₀ ∧ L.getLast? = some γ ∧ (∀ a ∈ L, a ∈ Set.Icc α₀ γ) ∧
        L.Pairwise (· < ·) ∧
        (∀ (i : ℕ) (_ : i + 1 < L.length), ∀ β ∈ Set.Ioc L[i] L[i + 1],
          dist (u.levelCompact β) (u.levelCompact L[i + 1]) < ε) := by
  have hL'ne : L' ≠ [] := by intro h; rw [h] at hL'h; cases hL'h
  refine ⟨L' ++ [γ], ?_, by simp [List.getLast?_append], fun a ha ↦ ?_, ?_, fun i hi β hβ ↦ ?_⟩
  · cases L' with
    | nil => contradiction
    | cons _ _ => exact hL'h
  · simp only [List.mem_append, List.mem_singleton] at ha
    rcases ha with haL' | rfl
    · exact ⟨(hL'Icc a haL').1, (hL'Icc a haL').2.trans hγ'γ.le⟩
    · exact ⟨hα₀γ'.trans hγ'γ.le, le_rfl⟩
  · rw [List.pairwise_append]
    refine ⟨hL'pw, List.pairwise_singleton _ _, fun a ha _ hb ↦ ?_⟩
    simp only [List.mem_singleton] at hb; subst hb
    exact (hL'Icc a ha).2.trans_lt hγ'γ
  · simp only [List.length_append, List.length_singleton] at hi
    by_cases hi_lt : i + 1 < L'.length
    · rw [List.getElem_append_left (by omega)] at hβ
      rw [List.getElem_append_left hi_lt] at hβ ⊢
      exact hL'adj i hi_lt β hβ
    · have hi_eq : i + 1 = L'.length := by omega
      have hlast : L'.getLast hL'ne = γ' :=
        Option.some.inj ((List.getLast?_eq_some_getLast hL'ne).symm.trans hL'l)
      have h_prev : L'[i] = γ' := by
        have hi_idx : i = L'.length - 1 := by omega
        subst hi_idx; exact (List.getLast_eq_getElem hL'ne).symm.trans hlast
      have hL'i : (L' ++ [γ])[i] = γ' := by rw [List.getElem_append_left (by omega), h_prev]
      have hL'i1 : (L' ++ [γ])[i + 1] = γ := by
        rw [List.getElem_append_right (by omega)]; simp [hi_eq]
      rw [hL'i] at hβ; rw [hL'i1] at hβ ⊢
      exact hIoc β hβ

private lemma exists_levelList_from {X : Type*} [MetricSpace X] (u : NormalFuzzySet X)
    {ε : ℝ} (hε : 0 < ε) {α₀ : unitInterval} (hα₀ : 0 < α₀) :
    ∃ L : List unitInterval,
      L.head? = some α₀ ∧ L.getLast? = some 1 ∧ (∀ a ∈ L, a ∈ Set.Icc α₀ 1) ∧
        L.Pairwise (· < ·) ∧
        (∀ (i : ℕ) (_ : i + 1 < L.length), ∀ β ∈ Set.Ioc L[i] L[i + 1],
          dist (u.levelCompact β) (u.levelCompact L[i + 1]) < ε) := by
  classical
  obtain ⟨t, _, ht_cov⟩ := u.isCompact_zeroCut_set.elim_nhds_subcover
    (fun c ↦ Metric.ball c (ε / 3)) (fun c _ ↦ Metric.ball_mem_nhds c (by positivity))
  let S : unitInterval → Finset X := fun α ↦
    t.filter fun c ↦ (u.levelCut α ∩ Metric.ball c (ε / 3)).Nonempty
  have hS_sub : ∀ α, S α ⊆ t := fun _ ↦ Finset.filter_subset _ _
  have hS_anti : Antitone S := fun α β hαβ c hc ↦
    Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hc).1,
      (Finset.mem_filter.mp hc).2.mono (inter_subset_inter_left _ (u.levelCut_antitone hαβ))⟩
  have h_dist_S : ∀ {β γ : unitInterval}, β ≤ γ → S β = S γ →
      dist (u.levelCompact β) (u.levelCompact γ) ≤ 2 * ε / 3 := by
    intro β γ hβγ hSeq
    rw [TopologicalSpace.NonemptyCompacts.dist_eq, NormalFuzzySet.coe_levelCompact,
      NormalFuzzySet.coe_levelCompact]
    refine Metric.hausdorffDist_le_of_mem_dist (by positivity) ?_ ?_
    · intro x hx
      have hx0 : x ∈ u.zeroCut := by
        rw [← NormalFuzzySet.levelCut_zero]; exact u.levelCut_antitone unitInterval.nonneg' hx
      obtain ⟨c, hct, hxc⟩ := mem_iUnion₂.mp (ht_cov hx0)
      have hcβ : c ∈ S β := Finset.mem_filter.mpr ⟨hct, ⟨x, hx, hxc⟩⟩
      rw [hSeq, Finset.mem_filter] at hcβ
      obtain ⟨y, hyγ, hyc⟩ := hcβ.2
      refine ⟨y, hyγ, ?_⟩
      calc dist x y ≤ dist x c + dist c y := dist_triangle x c y
        _ ≤ ε / 3 + ε / 3 := add_le_add (mem_ball.mp hxc).le (mem_ball'.mp hyc).le
        _ = 2 * ε / 3 := by ring
    · intro y hy
      exact ⟨y, u.levelCut_antitone hβγ hy, by rw [dist_self]; positivity⟩
  have h_ind : ∀ k : ℕ, ∀ γ : unitInterval, α₀ ≤ γ → t.card - (S γ).card ≤ k →
      ∃ L : List unitInterval,
        L.head? = some α₀ ∧ L.getLast? = some γ ∧ (∀ a ∈ L, a ∈ Set.Icc α₀ γ) ∧
          L.Pairwise (· < ·) ∧
          (∀ (i : ℕ) (_ : i + 1 < L.length), ∀ β ∈ Set.Ioc L[i] L[i + 1],
            dist (u.levelCompact β) (u.levelCompact L[i + 1]) < ε) := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro γ hα₀γ hk
      rcases eq_or_lt_of_le hα₀γ with rfl | hlt
      · refine ⟨[α₀], rfl, rfl, fun a ha ↦ ?_, List.pairwise_singleton _ _, fun i hi ↦ ?_⟩
        · simp only [List.mem_singleton] at ha; subst ha; exact ⟨le_rfl, le_rfl⟩
        · simp at hi
      · let A : Set unitInterval := {β : unitInterval | β ∈ Set.Icc α₀ γ ∧ S β = S γ}
        have hA_ne : A.Nonempty := ⟨γ, ⟨hα₀γ, le_rfl⟩, rfl⟩
        let tStar : unitInterval := sInf A
        have htStar_mem_Icc : tStar ∈ Set.Icc α₀ γ :=
          ⟨le_csInf hA_ne fun _ hb ↦ hb.1.1, csInf_le (OrderBot.bddBelow A) ⟨⟨hα₀γ, le_rfl⟩, rfl⟩⟩
        have h_dist_above : ∀ β ∈ Set.Ioc tStar γ,
            dist (u.levelCompact β) (u.levelCompact γ) < ε := by
          intro β ⟨htβ, hβγ⟩
          obtain ⟨β', hβ'A, hβ'lt⟩ := (csInf_lt_iff (OrderBot.bddBelow A) hA_ne).mp htβ
          have hSeq : S β = S γ := le_antisymm (hβ'A.2 ▸ hS_anti hβ'lt.le) (hS_anti hβγ)
          exact (h_dist_S hβγ hSeq).trans_lt (by linarith)
        rcases eq_or_lt_of_le htStar_mem_Icc.1 with htStar_eq | hα₀_lt_tStar
        · refine ⟨[α₀, γ], rfl, rfl, fun a ha ↦ ?_, by simp [hlt], fun i hi β hβ ↦ ?_⟩
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
            rcases ha with rfl | rfl
            · exact ⟨le_rfl, hlt.le⟩
            · exact ⟨hlt.le, le_rfl⟩
          · have hi0 : i = 0 := by simp at hi; omega
            subst hi0; exact h_dist_above β ⟨htStar_eq ▸ hβ.1, hβ.2⟩
        · have htStar_pos : 0 < tStar := hα₀.trans hα₀_lt_tStar
          have h_step : ∀ γ' : unitInterval, α₀ ≤ γ' → γ' < γ → S γ' ≠ S γ →
              (∀ β ∈ Set.Ioc γ' γ, dist (u.levelCompact β) (u.levelCompact γ) < ε) →
              ∃ L : List unitInterval,
                L.head? = some α₀ ∧ L.getLast? = some γ ∧ (∀ a ∈ L, a ∈ Set.Icc α₀ γ) ∧
                  L.Pairwise (· < ·) ∧
                  (∀ (i : ℕ) (_ : i + 1 < L.length), ∀ β ∈ Set.Ioc L[i] L[i + 1],
                    dist (u.levelCompact β) (u.levelCompact L[i + 1]) < ε) := by
            intro γ' hα₀γ' hγ'γ hS_ne h_tail
            have hcard : (S γ).card < (S γ').card :=
              Finset.card_lt_card ((hS_anti hγ'γ.le).ssubset_of_ne (Ne.symm hS_ne))
            have hcard_le : (S γ').card ≤ t.card := Finset.card_le_card (hS_sub γ')
            obtain ⟨L', hL'h, hL'l, hL'Icc, hL'pw, hL'adj⟩ :=
              ih (t.card - (S γ').card) (by omega) γ' hα₀γ' le_rfl
            exact append_levelList_step u hα₀γ' hγ'γ hL'h hL'l hL'Icc hL'pw hL'adj h_tail
          by_cases htStar_in : tStar ∈ A
          · obtain ⟨δ, hδ_lt, hδ_dist⟩ :=
              levelCut_leftContinuous u htStar_pos (show 0 < ε / 4 by positivity)
            let γ' : unitInterval := max α₀ δ
            have hγ'_lt_tStar : γ' < tStar := max_lt hα₀_lt_tStar hδ_lt
            have hγ'γ : γ' < γ := hγ'_lt_tStar.trans_le htStar_mem_Icc.2
            refine h_step γ' (le_max_left α₀ δ) hγ'γ (fun hEq ↦ not_le_of_gt hγ'_lt_tStar
              (csInf_le (OrderBot.bddBelow A) ⟨⟨le_max_left α₀ δ, hγ'γ.le⟩, hEq⟩)) ?_
            intro β ⟨hγ'β, hβγ⟩
            by_cases hβt : tStar < β
            · exact h_dist_above β ⟨hβt, hβγ⟩
            · have h1 := hδ_dist β ⟨(le_max_right α₀ δ).trans_lt hγ'β, not_lt.mp hβt⟩
              have h2 := h_dist_S htStar_mem_Icc.2 htStar_in.2
              calc dist (u.levelCompact β) (u.levelCompact γ)
                  ≤ dist (u.levelCompact β) (u.levelCompact tStar) +
                      dist (u.levelCompact tStar) (u.levelCompact γ) := dist_triangle _ _ _
                _ < ε / 4 + 2 * ε / 3 := add_lt_add_of_lt_of_le h1 h2
                _ < ε := by linarith
          · have htStar_lt_γ : tStar < γ :=
              lt_of_le_of_ne htStar_mem_Icc.2 fun hEq ↦ htStar_in (hEq ▸ ⟨⟨hα₀γ, le_rfl⟩, rfl⟩)
            exact h_step tStar htStar_mem_Icc.1 htStar_lt_γ
              (fun hEq ↦ htStar_in ⟨htStar_mem_Icc, hEq⟩) h_dist_above
  exact h_ind (t.card - (S 1).card) 1 unitInterval.le_one' le_rfl

namespace NormalFuzzySet

/-- Finite $\varepsilon$-approximation partition lemma for normal fuzzy sets on a metric space `X`:
for any $u$ and $\varepsilon > 0$, there exist $N > 0$ and
$0 = \alpha_0 < \alpha_1 < \dots < \alpha_N = 1$ such that
$d_H(u_\beta, u_{\alpha_{i+1}}) < \varepsilon$ for every $\beta \in (\alpha_i, \alpha_{i+1}]$
and $d_H(u_0, u_{\alpha_1}) \le \varepsilon$. -/
theorem exists_levelPartition_dist_lt {X : Type*} [MetricSpace X] (u : NormalFuzzySet X)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : ℕ) (hN : 0 < N) (α : Fin (N + 1) → unitInterval),
      α 0 = 0 ∧ α ⟨N, Nat.lt_succ_self N⟩ = 1 ∧ StrictMono α ∧
      (∀ i : Fin N, ∀ β ∈ Set.Ioc (α i.castSucc) (α i.succ),
        dist (u.levelCompact β) (u.levelCompact (α i.succ)) < ε) ∧
      dist (u.levelCompact 0) (u.levelCompact (α ⟨1, Nat.succ_lt_succ hN⟩)) ≤ ε := by
  obtain ⟨α₀, hα₀, hα₀_dist⟩ := levelCut_rightContinuous_zero u hε
  obtain ⟨L, hLh, hLl, hLIcc, hLpw, hLadj⟩ := exists_levelList_from u hε hα₀
  have hLne : L ≠ [] := by intro h; rw [h] at hLh; cases hLh
  let N : ℕ := L.length
  have hN : 0 < N := List.length_pos_iff.mpr hLne
  let M : List unitInterval := 0 :: L
  have hM_len : M.length = N + 1 := rfl
  let α : Fin (N + 1) → unitInterval := fun i ↦ M[i.val]'(by simpa [hM_len] using i.isLt)
  have hM_pw : M.Pairwise (· < ·) :=
    List.pairwise_cons.mpr ⟨fun a ha ↦ hα₀.trans_le (hLIcc a ha).1, hLpw⟩
  have hα_1 : α ⟨1, Nat.succ_lt_succ hN⟩ = α₀ := by
    obtain ⟨_, ht⟩ := List.head?_eq_some_iff.mp hLh; simp [α, M, ht]
  have hα_N : α ⟨N, Nat.lt_succ_self N⟩ = 1 := by
    have hlast := Option.some.inj ((List.getLast?_eq_some_getLast hLne).symm.trans hLl)
    have hL_last : L[N - 1] = 1 := (List.getLast_eq_getElem hLne).symm.trans hlast
    have hM_last : M[N] = L[N - 1] := by
      cases L with | nil => contradiction | cons _ _ => simp [M, N]
    simpa [α] using hM_last.trans hL_last
  refine ⟨N, hN, α, rfl, hα_N, fun i j hij ↦ List.pairwise_iff_getElem.mp hM_pw i.val j.val
      (by simpa [M, N] using i.isLt) (by simpa [M, N] using j.isLt) hij, fun i β hβ ↦ ?_, ?_⟩
  · by_cases hi0 : i.val = 0
    · have hi_cast : i.castSucc = 0 := Fin.ext (by simp [hi0])
      have hi_succ : i.succ = ⟨1, Nat.succ_lt_succ hN⟩ := Fin.ext (by simp [hi0])
      rw [hi_cast] at hβ; rw [hi_succ, hα_1] at hβ ⊢
      have h1 : dist (u.levelCompact β) (u.levelCompact 0) ≤ ε / 4 := by
        rw [dist_comm]; exact hα₀_dist β hβ.2
      calc dist (u.levelCompact β) (u.levelCompact α₀)
          ≤ dist (u.levelCompact β) (u.levelCompact 0) +
              dist (u.levelCompact 0) (u.levelCompact α₀) := dist_triangle _ _ _
        _ ≤ ε / 4 + ε / 4 := add_le_add h1 (hα₀_dist α₀ le_rfl)
        _ < ε := by linarith
    · let k : ℕ := i.val - 1
      have hk : k + 1 < L.length := by change i.val - 1 + 1 < N; omega
      have hcast : α i.castSucc = L[k] := by
        have hik : i.val = k + 1 := by omega
        simp [α, M, Fin.val_castSucc, hik]
      have hsucc : α i.succ = L[k + 1] := by
        have hik : i.val + 1 = k + 2 := by omega
        simp [α, M, hik]
      rw [hcast] at hβ; rw [hsucc] at hβ ⊢; exact hLadj k hk β hβ
  · rw [hα_1]; exact (hα₀_dist α₀ le_rfl).trans (by linarith)

end NormalFuzzySet

/-! ### Part 4: Completeness and Non-Separability of `FuzzySupSpace X` -/

namespace FuzzySupSpace

private lemma levelLimit_antitone {X : Type*} [MetricSpace X] (u : ℕ → FuzzySupSpace X)
    (L : unitInterval → TopologicalSpace.NonemptyCompacts X)
    (h_unif : ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ α : unitInterval,
      dist ((u n).toNormal.levelCompact α) (L α) ≤ ε) : Antitone L := by
  intro α β hαβ x hx
  change x ∈ (L α : Set X)
  rw [(L α).isCompact.isClosed.mem_iff_infDist_zero (L α).nonempty]
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) Metric.infDist_nonneg
  rw [zero_add]
  obtain ⟨N, hN⟩ := h_unif (ε / 2) (half_pos hε)
  have h1 : Metric.infDist x ((u N).toNormal.levelCut β) ≤ ε / 2 := by
    have h_inf := Metric.infDist_le_hausdorffDist_of_mem hx
      (edist_ne_top (L β) ((u N).toNormal.levelCompact β))
    rw [← TopologicalSpace.NonemptyCompacts.dist_eq, dist_comm] at h_inf
    exact h_inf.trans (hN N le_rfl β)
  have h2 := Metric.infDist_le_infDist_of_subset ((u N).toNormal.levelCut_antitone hαβ)
    ((u N).toNormal.levelCut_nonempty β) (x := x)
  have h3 : Metric.infDist x (L α : Set X) ≤
      Metric.infDist x ((u N).toNormal.levelCut α) + ε / 2 := by
    have h_tri := Metric.infDist_le_infDist_add_hausdorffDist
      (edist_ne_top ((u N).toNormal.levelCompact α) (L α)) (x := x)
    rw [← TopologicalSpace.NonemptyCompacts.dist_eq] at h_tri
    exact h_tri.trans (add_le_add le_rfl (hN N le_rfl α))
  linarith

private lemma levelLimit_leftContinuous {X : Type*} [MetricSpace X] (u : ℕ → FuzzySupSpace X)
    (L : unitInterval → TopologicalSpace.NonemptyCompacts X)
    (h_unif : ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ α : unitInterval,
      dist ((u n).toNormal.levelCompact α) (L α) ≤ ε)
    {α : unitInterval} (hα : 0 < α) {x : X}
    (hx : ∀ β : unitInterval, 0 < β → β < α → x ∈ (L β : Set X)) : x ∈ (L α : Set X) := by
  rw [(L α).isCompact.isClosed.mem_iff_infDist_zero (L α).nonempty]
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) Metric.infDist_nonneg
  rw [zero_add]
  obtain ⟨N, hN⟩ := h_unif (ε / 4) (by positivity)
  let K : Set.Ioo (0 : unitInterval) α → Set X := fun β ↦
    (u N).toNormal.levelCut β.val ∩ Metric.closedBall x (ε / 3)
  have : Nonempty (Set.Ioo (0 : unitInterval) α) := (nonempty_Ioo_zero hα).coe_sort
  have hK_dir : Directed (· ⊇ ·) K := fun β₁ β₂ ↦ by
    rcases le_total β₁.val β₂.val with hle | hle
    · exact ⟨β₂, inter_subset_inter_left _ ((u N).toNormal.levelCut_antitone hle), Subset.rfl⟩
    · exact ⟨β₁, Subset.rfl, inter_subset_inter_left _ ((u N).toNormal.levelCut_antitone hle)⟩
  have hK_ne : ∀ β : Set.Ioo (0 : unitInterval) α, (K β).Nonempty := by
    intro β
    have h_lt : dist (L β.val) ((u N).toNormal.levelCompact β.val) < ε / 3 := by
      rw [dist_comm]; exact (hN N le_rfl β.val).trans_lt (by linarith)
    obtain ⟨y, hy, hxy⟩ := Metric.exists_dist_lt_of_hausdorffDist_lt
      (hx β.val β.property.1 β.property.2) h_lt (edist_ne_top (L β.val)
        ((u N).toNormal.levelCompact β.val))
    exact ⟨y, hy, mem_closedBall_comm.mp hxy.le⟩
  obtain ⟨y, hyK⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed K hK_dir
    hK_ne (fun β ↦ ((u N).toNormal.isCompact_levelCut β.val).inter_right Metric.isClosed_closedBall)
    fun β ↦ ((u N).toNormal.isClosed_levelCut β.val).inter Metric.isClosed_closedBall
  have hy_ball : dist x y ≤ ε / 3 :=
    mem_closedBall_comm.mp (mem_iInter.mp hyK (Classical.arbitrary _)).2
  have hy_α : y ∈ (u N).toNormal.levelCut α := by
    rw [NormalFuzzySet.levelCut_of_pos _ hα]
    exact le_of_forall_Ioo_lt_le hα fun β hβ0 hβα ↦
      ((u N).toNormal.mem_levelCut_of_pos hβ0).mp (mem_iInter.mp hyK ⟨β, hβ0, hβα⟩).1
  have h_lt : dist ((u N).toNormal.levelCompact α) (L α) < ε / 3 :=
    (hN N le_rfl α).trans_lt (by linarith)
  obtain ⟨z, hzL, hyz⟩ := Metric.exists_dist_lt_of_hausdorffDist_lt hy_α h_lt
    (edist_ne_top ((u N).toNormal.levelCompact α) (L α))
  calc Metric.infDist x (L α : Set X) ≤ dist x z := Metric.infDist_le_dist_of_mem hzL
    _ ≤ dist x y + dist y z := dist_triangle x y z
    _ ≤ ε / 3 + ε / 3 := add_le_add hy_ball hyz.le
    _ ≤ ε := by linarith

private lemma levelLimit_zero_eq_closure {X : Type*} [MetricSpace X] (u : ℕ → FuzzySupSpace X)
    (L : unitInterval → TopologicalSpace.NonemptyCompacts X)
    (h_unif : ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ α : unitInterval,
      dist ((u n).toNormal.levelCompact α) (L α) ≤ ε)
    (hL_anti : Antitone L) {f : X → unitInterval}
    (hf_iff : ∀ α : unitInterval, 0 < α → ∀ x : X, α ≤ f x ↔ x ∈ (L α : Set X)) :
    closure {x : X | 0 < f x} = (L 0 : Set X) := by
  have h_pos_eq : {x : X | 0 < f x} = ⋃ (α : unitInterval) (_ : 0 < α), (L α : Set X) := by
    ext x; simp only [mem_ofPred_eq, mem_iUnion, exists_prop]
    exact ⟨fun hx ↦ ⟨f x, hx, (hf_iff (f x) hx x).mp le_rfl⟩,
      fun ⟨α, hα, hx⟩ ↦ hα.trans_le ((hf_iff α hα x).mpr hx)⟩
  rw [h_pos_eq]
  refine Subset.antisymm ((L 0).isCompact.isClosed.closure_subset_iff.mpr
    (iUnion₂_subset fun _ _ ↦ hL_anti unitInterval.nonneg'))
    fun x hx ↦ Metric.mem_closure_iff.mpr fun ε hε ↦ ?_
  obtain ⟨N, hN⟩ := h_unif (ε / 4) (by positivity)
  have h0_lt : dist (L 0) ((u N).toNormal.levelCompact 0) < ε / 3 := by
    rw [dist_comm]; exact (hN N le_rfl 0).trans_lt (by linarith)
  obtain ⟨y, hy0, hxy⟩ := Metric.exists_dist_lt_of_hausdorffDist_lt hx h0_lt
    (edist_ne_top (L 0) ((u N).toNormal.levelCompact 0))
  rw [NormalFuzzySet.coe_levelCompact, NormalFuzzySet.levelCut_zero,
    NormalFuzzySet.zeroCut_def] at hy0
  obtain ⟨z, hz_pos, hyz⟩ := Metric.mem_closure_iff.mp hy0 (ε / 3) (by positivity)
  have hz_pos' : 0 < (u N).toNormal z := mem_ofPred_eq.mp hz_pos
  let α : unitInterval := (u N).toNormal z
  have hz_α : z ∈ (u N).toNormal.levelCut α :=
    ((u N).toNormal.mem_levelCut_of_pos hz_pos').mpr le_rfl
  have hα_lt : dist ((u N).toNormal.levelCompact α) (L α) < ε / 3 :=
    (hN N le_rfl α).trans_lt (by linarith)
  obtain ⟨w, hwL, hzw⟩ := Metric.exists_dist_lt_of_hausdorffDist_lt hz_α hα_lt
    (edist_ne_top ((u N).toNormal.levelCompact α) (L α))
  refine ⟨w, mem_iUnion₂.mpr ⟨α, hz_pos', hwL⟩, ?_⟩
  calc dist x w ≤ dist x y + dist y z + dist z w := by
        linarith [dist_triangle x y w, dist_triangle y z w]
    _ < ε / 3 + ε / 3 + ε / 3 := add_lt_add (add_lt_add hxy hyz) hzw
    _ = ε := by ring

section Complete
variable {X : Type*} [MetricSpace X] [CompleteSpace X]

/-- Completeness of `FuzzySupSpace X` whenever the underlying metric space `X` is complete. -/
instance instCompleteSpace : CompleteSpace (FuzzySupSpace X) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hCauchy : ∀ α : unitInterval,
      CauchySeq fun n ↦ (u n).toNormal.levelCompact α := fun α ↦
    Metric.cauchySeq_iff.mpr fun ε hε ↦
      let ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu ε hε
      ⟨N, fun m hm n hn ↦ (dist_levelCompact_le_dist (u m) (u n) α).trans_lt (hN m hm n hn)⟩
  choose L hL using fun α ↦ cauchySeq_tendsto_of_complete (hCauchy α)
  have h_unif : ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ α : unitInterval,
      dist ((u n).toNormal.levelCompact α) (L α) ≤ ε := by
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu ε hε
    refine ⟨N, fun n hn α ↦ le_of_tendsto (tendsto_const_nhds.dist (hL α)) ?_⟩
    rw [Filter.eventually_atTop]
    exact ⟨N, fun m hm ↦ (dist_levelCompact_le_dist (u n) (u m) α).trans (hN n hn m hm).le⟩
  have hL_anti := levelLimit_antitone u L h_unif
  let f : X → unitInterval := fun x ↦ sSup {α : unitInterval | 0 < α ∧ x ∈ (L α : Set X)}
  have hf_iff : ∀ (α : unitInterval), 0 < α → ∀ x : X, α ≤ f x ↔ x ∈ (L α : Set X) := by
    intro α hα x
    refine ⟨fun hle ↦ levelLimit_leftContinuous u L h_unif hα fun β hβ0 hβα ↦ ?_,
      fun hx ↦ le_sSup ⟨hα, hx⟩⟩
    obtain ⟨γ, ⟨_, hxγ⟩, hβγ⟩ := lt_sSup_iff.mp (hβα.trans_le hle)
    exact hL_anti hβγ.le hxγ
  have h_zero_eq := levelLimit_zero_eq_closure u L h_unif hL_anti hf_iff
  have hf_usc : UpperSemicontinuous f := by
    refine upperSemicontinuous_iff_isClosed_preimage.mpr fun α ↦ ?_
    by_cases hα : α = 0
    · subst hα
      exact (eq_univ_of_forall fun _ ↦ unitInterval.nonneg' :
        f ⁻¹' Ici (0 : unitInterval) = univ) ▸ isClosed_univ
    · have hαpos : 0 < α := unitInterval.pos_iff_ne_zero.mpr hα
      have hpre : f ⁻¹' Ici α = (L α : Set X) := by ext x; exact hf_iff α hαpos x
      exact hpre ▸ (L α).isCompact.isClosed
  have hf_one : {x : X | f x = 1}.Nonempty := by
    obtain ⟨x, hx⟩ := (L 1).nonempty
    exact ⟨x, le_antisymm unitInterval.le_one' ((hf_iff 1 zero_lt_one x).mpr hx)⟩
  let uLim : FuzzySupSpace X := ofNormal ⟨f, hf_usc, h_zero_eq ▸ (L 0).isCompact, hf_one⟩
  have h_lim_lvl : ∀ α : unitInterval, uLim.toNormal.levelCompact α = L α := by
    intro α
    apply TopologicalSpace.NonemptyCompacts.ext
    rw [NormalFuzzySet.coe_levelCompact]
    by_cases hα : α = 0
    · subst hα; rw [NormalFuzzySet.levelCut_zero, NormalFuzzySet.zeroCut_def]; exact h_zero_eq
    · have hαpos : 0 < α := unitInterval.pos_iff_ne_zero.mpr hα
      rw [NormalFuzzySet.levelCut_of_pos _ hαpos]; ext x; exact hf_iff α hαpos x
  refine ⟨uLim, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := h_unif (ε / 2) (half_pos hε)
  refine ⟨N, fun n hn ↦ lt_of_le_of_lt (dist_le_of_forall fun α ↦ ?_) (half_lt_self hε)⟩
  rw [h_lim_lvl α]; exact hN n hn α

end Complete

section NonSeparable
variable {X : Type*} [MetricSpace X]

/-- Non-separability of `FuzzySupSpace X` whenever `X` has at least two distinct points. -/
theorem not_separableSpace [Nontrivial X] :
    ¬ TopologicalSpace.SeparableSpace (FuzzySupSpace X) := by
  intro hsep
  obtain ⟨x₀, x₁, hne⟩ := exists_pair_ne X
  let r : ℝ := dist x₀ x₁
  have hr : 0 < r := dist_pos.mpr hne
  let α : Set.Ioo (0 : ℝ) 1 → unitInterval := fun t ↦ ⟨t.val, t.property.1.le, t.property.2.le⟩
  let v : Set.Ioo (0 : ℝ) 1 → FuzzySupSpace X := fun t ↦
    ofNormal (NormalFuzzySet.maxWeighted (by norm_num : 0 < 2) ![α t, 1]
      (fun i ↦ by
        fin_cases i
        · exact unitInterval.coe_pos.mp t.property.1
        · exact zero_lt_one)
      ⟨1, rfl⟩ ![{x₀}, {x₁}])
  have h_dist_lt : ∀ {s t : Set.Ioo (0 : ℝ) 1}, s.val < t.val → r ≤ dist (v s) (v t) := by
    intro s t hst
    have hα_st : α s < α t := Subtype.coe_lt_coe.mp hst
    have h_lvl_s : (v s).toNormal.levelCut (α t) = {x₁} := by
      simp only [v, NormalFuzzySet.levelCut_maxWeighted]
      ext x
      simp only [mem_iUnion, mem_ofPred_eq, Fin.exists_fin_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, SetLike.mem_coe,
        TopologicalSpace.NonemptyCompacts.mem_singleton]
      exact ⟨by
        rintro (⟨h, _⟩ | ⟨_, h⟩)
        · exact absurd h (not_le_of_gt hα_st)
        · exact h,
        fun h ↦ Or.inr ⟨unitInterval.le_one', h⟩⟩
    have h_mem_t : x₀ ∈ (v t).toNormal.levelCut (α t) := by
      simp only [v, NormalFuzzySet.levelCut_maxWeighted, mem_iUnion, mem_ofPred_eq,
        Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        SetLike.mem_coe, TopologicalSpace.NonemptyCompacts.mem_singleton]
      exact Or.inl ⟨le_rfl, trivial⟩
    calc r = Metric.infDist x₀ ({x₁} : Set X) := by rw [Metric.infDist_singleton]
      _ = Metric.infDist x₀ ((v s).toNormal.levelCompact (α t) : Set X) := by
          rw [NormalFuzzySet.coe_levelCompact, h_lvl_s]
      _ ≤ Metric.hausdorffDist ((v t).toNormal.levelCompact (α t) : Set X)
            ((v s).toNormal.levelCompact (α t) : Set X) :=
          Metric.infDist_le_hausdorffDist_of_mem h_mem_t
            (edist_ne_top ((v t).toNormal.levelCompact (α t)) ((v s).toNormal.levelCompact (α t)))
      _ = dist ((v s).toNormal.levelCompact (α t)) ((v t).toNormal.levelCompact (α t)) := by
          rw [TopologicalSpace.NonemptyCompacts.dist_eq, Metric.hausdorffDist_comm]
      _ ≤ dist (v s) (v t) := dist_levelCompact_le_dist (v s) (v t) (α t)
  let B : Set.Ioo (0 : ℝ) 1 → Set (FuzzySupSpace X) := fun t ↦ Metric.ball (v t) (r / 2)
  have hB_disj : Pairwise (Function.onFun Disjoint B) := by
    intro s t hst
    refine Set.disjoint_left.mpr fun z hzs hzt ↦ ?_
    have hne_val : s.val ≠ t.val := fun h ↦ hst (Subtype.ext h)
    have hr_le : r ≤ dist (v s) (v t) := by
      rcases lt_or_gt_of_ne hne_val with hlt | hgt
      · exact h_dist_lt hlt
      · rw [dist_comm]; exact h_dist_lt hgt
    have h_lt : dist (v s) (v t) < r := by
      calc dist (v s) (v t) ≤ dist (v s) z + dist z (v t) := dist_triangle _ _ _
        _ < r / 2 + r / 2 := add_lt_add (mem_ball'.mp hzs) (mem_ball.mp hzt)
        _ = r := add_halves r
    exact not_lt_of_ge hr_le h_lt
  have h_cnt : Countable (Set.Ioo (0 : ℝ) 1) :=
    hB_disj.countable_of_isOpen_disjoint (fun _ ↦ Metric.isOpen_ball)
      fun t ↦ ⟨v t, Metric.mem_ball_self (half_pos hr)⟩
  have h_set_cnt : (Set.Ioo (0 : ℝ) 1).Countable := Set.countable_coe_iff.mp h_cnt
  rw [Cardinal.Real.Ioo_countable_iff] at h_set_cnt
  norm_num at h_set_cnt

end NonSeparable

end FuzzySupSpace

/-! ### Part 5: Concrete `[Nontrivial]` Witnesses on `ℝ` -/

section Witnesses

/-- Positive non-vacuity witness on $\mathbb{R}$: distinct crisp singletons yield distinct normal
fuzzy sets at strictly positive supremum distance. -/
theorem exists_nontrivial_supDist_pos :
    ∃ (X : Type) (_ : MetricSpace X) (_ : Nontrivial X) (u v : NormalFuzzySet X),
      u ≠ v ∧ 0 < supDist u v := by
  let u : NormalFuzzySet ℝ := NormalFuzzySet.ofCompact {(0 : ℝ)}
  let v : NormalFuzzySet ℝ := NormalFuzzySet.ofCompact {(1 : ℝ)}
  refine ⟨ℝ, inferInstance, inferInstance, u, v, ?_, ?_⟩
  · intro h
    have h01 := TopologicalSpace.NonemptyCompacts.singleton_inj.mp
      (NormalFuzzySet.ofCompact_injective h)
    norm_num at h01
  · have h_eq : supDist u v = dist (FuzzySupSpace.ofCompact {(0 : ℝ)})
        (FuzzySupSpace.ofCompact {(1 : ℝ)}) := rfl
    rw [h_eq, FuzzySupSpace.isometry_ofCompact.dist_eq,
      TopologicalSpace.NonemptyCompacts.isometry_singleton.dist_eq, Real.dist_eq]
    norm_num

/-- Positive Zadeh continuity witness on $\mathbb{R}$: translation $x \mapsto x + 1$ induces a
continuous Zadeh extension on `FuzzySupSpace ℝ` separating distinct points. -/
theorem exists_nontrivial_continuous_zadehMap_fuzzySupSpace :
    ∃ (X : Type) (_ : MetricSpace X) (_ : Nontrivial X) (f : X → X) (hf : Continuous f),
      (∃ x y : X, f x ≠ f y) ∧ Continuous (FuzzySupSpace.zadehMap f hf) := by
  let f : ℝ → ℝ := fun x ↦ x + 1
  have hf : Continuous f := continuous_id.add continuous_const
  refine ⟨ℝ, inferInstance, inferInstance, f, hf, ⟨0, 1, by norm_num [f]⟩,
    FuzzySupSpace.continuous_zadehMap hf⟩

end Witnesses

end FuzzySet
