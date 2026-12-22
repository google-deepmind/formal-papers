module

public import PaperLib.Combinatorics.LocalGraphTopology.RootedBall
public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Benjamini–Schramm Local Metric, Ball Trees, and Path-Limit Closure

Local topology on isomorphism classes of rooted countable connected simple graphs:
- **Benjamini–Schramm ultrametric**: `localDist c₁ c₂ = exp(-r)` where `r` is the largest radius
  at which the closed `r`-balls of `c₁` and `c₂` coincide (and `0` if they agree at all radii),
  yielding a `PseudoMetricSpace` on `RootedCountableClass`, a `MetricSpace` on
  `LocallyFiniteRootedClass`, and clopen radius-`r` cylinder sets.
- **Ball tree `T(𝒢)`**: vertex set `ballTreeVerts 𝒢 = {(B, r) | ∃ c ∈ 𝒢, c.ballClass r = B}`
  distinguishing isomorphic balls at distinct radii, with adjacency joining `(c.ballClass r, r)`
  and `(c.ballClass (r + 1), r + 1)`; `ballTree 𝒢` is a tree for nonempty `𝒢` and countable when
  `𝒢` consists of locally finite classes.
- **Level rays, direct limits, and closure**: every level-increasing ray `p` in `ballTree 𝒢`
  yields a rooted countable direct-limit graph `pathLimit p hp` whose closed `r`-ball is
  `(p r).1.1`, characterizing `closure 𝒢` via level rays (and via `pathLimit` for locally finite
  classes).

## Main declarations

- `SimpleGraph.RootedCountableClass.rootBallClass`,
  `SimpleGraph.RootedCountableClass.ballClass_zero`,
  `SimpleGraph.RootedCountableClass.ballClass_zero_eq`,
  `SimpleGraph.RootedCountableClass.ballClass_eq_of_le`,
  `SimpleGraph.RootedCountableClass.ballClass_finite_rep`,
  `SimpleGraph.RootedCountableClass.isLocallyFinite_iff_forall_ballClass_finite`.
- `SimpleGraph.agreesUpTo`, `SimpleGraph.localDist`, `SimpleGraph.localDist_ultrametric`,
  `SimpleGraph.instPseudoMetricSpaceRootedCountableClass`, `SimpleGraph.LocallyFiniteRootedClass`,
  `SimpleGraph.instMetricSpaceLocallyFiniteRootedClass`, `SimpleGraph.localDist_le_exp_neg_iff`,
  `SimpleGraph.localDist_lt_exp_neg_iff`, `SimpleGraph.isOpen_eq_ballClass`,
  `SimpleGraph.isClosed_eq_ballClass`, `SimpleGraph.mem_closure_iff_forall_ballClass`.
- `SimpleGraph.ballTreeVerts`, `SimpleGraph.ballTree`, `SimpleGraph.ballTreeRoot`,
  `SimpleGraph.ballTreeParent`, `SimpleGraph.ballTree_isTree`,
  `SimpleGraph.ballTree_countable_of_locallyFinite`.
- `SimpleGraph.IsBallTreeRay`, `SimpleGraph.isBallTreeRay_iff_injective`,
  `SimpleGraph.pathLimitGraph`, `SimpleGraph.pathLimit`, `SimpleGraph.pathLimit_ballClass`,
  `SimpleGraph.pathLimit_isLocallyFinite`, `SimpleGraph.pathLimit_mem_closure`,
  `SimpleGraph.mem_closure_iff_exists_levelRay`, `SimpleGraph.mem_closure_iff_exists_pathLimit`.

## References

* Florian Lehner, *A note on classes of subgraphs of locally finite graphs*, arXiv:2205.12824
  (2022) (source licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

/-! ### Zero-Radius Balls and Local Finiteness via Balls -/

namespace RootedCountableClass

/-- The unique rooted isomorphism class of the one-vertex graph. -/
noncomputable def rootBallClass : RootedCountableClass :=
  mk (RootedCountableGraph.ofCountable (⊥ : SimpleGraph Unit) ⟨fun _ _ ↦ Reachable.refl _⟩ ())

private def subsingletonPointedIso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (v : V) (w : W) [Subsingleton V] [Subsingleton W] : PointedIso G v H w :=
  ⟨{ toEquiv := ⟨fun _ ↦ w, fun _ ↦ v, fun _ ↦ Subsingleton.elim _ _, fun _ ↦ Subsingleton.elim _ _⟩
     map_rel_iff' := fun {a b} ↦ by simp [Subsingleton.elim a b] }, rfl⟩

/-- Every closed `0`-ball class equals `rootBallClass`. -/
@[simp, grind =] theorem ballClass_zero (c : RootedCountableClass) :
    c.ballClass 0 = rootBallClass := by
  refine ind (p := fun c ↦ c.ballClass 0 = rootBallClass) (fun x ↦ ?_) c
  rw [ballClass_mk, rootBallClass, mk_eq_iff]
  have _ := x.graph.closedBallGraph_zero_subsingleton x.root
  exact ⟨(x.closedBallPointedIso 0).trans ((subsingletonPointedIso (x.ballRoot 0) ()).trans
    (RootedCountableGraph.ofCountablePointedIso (⊥ : SimpleGraph Unit)
      ⟨fun _ _ ↦ Reachable.refl _⟩ ()))⟩

/-- Any two rooted countable graph classes have identical closed `0`-balls. -/
theorem ballClass_zero_eq (c₁ c₂ : RootedCountableClass) :
    c₁.ballClass 0 = c₂.ballClass 0 := by rw [ballClass_zero, ballClass_zero]

/-- Agreement of closed `r`-balls implies agreement of closed `k`-balls for all `k ≤ r`. -/
theorem ballClass_eq_of_le {c₁ c₂ : RootedCountableClass} {k r : ℕ} (hkr : k ≤ r)
    (h : c₁.ballClass r = c₂.ballClass r) : c₁.ballClass k = c₂.ballClass k := by
  rw [← ballClass_ballClass c₁ hkr, ← ballClass_ballClass c₂ hkr, h]

/-- Every closed `r`-ball of a locally finite rooted class has a finite representative. -/
theorem ballClass_finite_rep {c : RootedCountableClass} (hc : c.IsLocallyFinite) (r : ℕ) :
    ∃ x : RootedCountableGraph, mk x = c.ballClass r ∧ x.verts.Finite := by
  obtain ⟨y, rfl⟩ := exists_rep c
  have hy : y.graph.IsLocallyFinite := hc
  refine ⟨y.closedBall r, rfl, ?_⟩
  have _ : Finite (y.graph.closedBallSet y.root r) := (hy.finite_closedBallSet y.root r).to_subtype
  have _ : Finite (y.closedBall r).verts :=
    Finite.of_equiv _ (y.closedBallPointedIso r).toIso.toEquiv.symm
  exact Set.toFinite _

/-- A rooted countable class is locally finite if and only if every closed `r`-ball has a finite
representative. -/
theorem isLocallyFinite_iff_forall_ballClass_finite (c : RootedCountableClass) :
    c.IsLocallyFinite ↔
      ∀ r : ℕ, ∃ x : RootedCountableGraph, mk x = c.ballClass r ∧ x.verts.Finite := by
  refine ⟨fun hc r ↦ ballClass_finite_rep hc r, fun h ↦ ?_⟩
  obtain ⟨y, rfl⟩ := exists_rep c; intro v; let r := y.graph.dist y.root v
  obtain ⟨x, hxmk, hxfin⟩ := h (r + 1)
  rw [ballClass_mk, mk_eq_iff] at hxmk; obtain ⟨e⟩ := hxmk
  have _ : Finite x.verts := hxfin.to_subtype
  have hcbFin : (y.graph.closedBallSet y.root (r + 1)).Finite := by
    have _ : Finite (y.graph.closedBallSet y.root (r + 1)) :=
      Finite.of_equiv _ (e.trans (y.closedBallPointedIso (r + 1))).toIso.toEquiv
    exact Set.toFinite _
  refine hcbFin.subset fun w hw ↦ ?_
  rw [mem_closedBallSet]
  have hrv : y.graph.edist y.root v = (r : ℕ∞) := (y.connected y.root v).coe_dist_eq_edist.symm
  calc y.graph.edist y.root w
      ≤ y.graph.edist y.root v + y.graph.edist v w := y.graph.edist_triangle
    _ ≤ (r : ℕ∞) + 1 := add_le_add hrv.le (edist_eq_one_iff_adj.mpr hw).le
    _ = ((r + 1 : ℕ) : ℕ∞) := by push_cast; rfl

end RootedCountableClass

/-! ### Benjamini–Schramm Local Metric -/

section LocalMetric

/-- Two rooted countable graph classes agree up to radius `r` if their closed `r`-balls coincide. -/
@[expose] def agreesUpTo (c₁ c₂ : RootedCountableClass) (r : ℕ) : Prop :=
  c₁.ballClass r = c₂.ballClass r

theorem agreesUpTo_def (c₁ c₂ : RootedCountableClass) (r : ℕ) :
    agreesUpTo c₁ c₂ r = (c₁.ballClass r = c₂.ballClass r) := rfl

@[simp, grind =] theorem agreesUpTo_iff {c₁ c₂ : RootedCountableClass} {r : ℕ} :
    agreesUpTo c₁ c₂ r ↔ c₁.ballClass r = c₂.ballClass r := Iff.rfl

/-- The Benjamini–Schramm local ultrametric distance on `RootedCountableClass`: `0` if the two
classes have isomorphic closed `r`-balls for all `r : ℕ`, and `exp(-r)` where `r` is the largest
radius at which their closed `r`-balls coincide otherwise. -/
noncomputable def localDist (c₁ c₂ : RootedCountableClass) : ℝ := by
  classical
  exact if h : ∀ r : ℕ, c₁.ballClass r = c₂.ballClass r then 0
    else Real.exp (-((Nat.find (not_forall.mp h) - 1 : ℕ) : ℝ))

private lemma one_le_find_ballClass_ne {c₁ c₂ : RootedCountableClass}
    [DecidablePred fun r : ℕ ↦ c₁.ballClass r ≠ c₂.ballClass r]
    (h : ∃ r : ℕ, c₁.ballClass r ≠ c₂.ballClass r) : 1 ≤ Nat.find h := by
  by_contra hlt; have h0 : Nat.find h = 0 := by omega
  exact (h0 ▸ Nat.find_spec h) (RootedCountableClass.ballClass_zero_eq c₁ c₂)

private lemma le_find_sub_one_iff_ballClass_eq {c₁ c₂ : RootedCountableClass}
    [DecidablePred fun r : ℕ ↦ c₁.ballClass r ≠ c₂.ballClass r]
    (h : ∃ r : ℕ, c₁.ballClass r ≠ c₂.ballClass r) (r : ℕ) :
    r ≤ Nat.find h - 1 ↔ c₁.ballClass r = c₂.ballClass r := by
  have h1 := one_le_find_ballClass_ne h
  exact ⟨fun hr ↦ by_contra fun hne ↦ Nat.find_min h (by omega) hne,
    fun heq ↦ by_contra fun hgt ↦
      Nat.find_spec h (RootedCountableClass.ballClass_eq_of_le (by omega) heq)⟩

/-- If two rooted countable graph classes agree on all closed `r`-balls, `localDist` is `0`. -/
theorem localDist_eq_zero_of_forall {c₁ c₂ : RootedCountableClass}
    (h : ∀ r : ℕ, c₁.ballClass r = c₂.ballClass r) : localDist c₁ c₂ = 0 := by
  classical simp [localDist, h]

/-- If `c₁` and `c₂` agree on closed `r`-balls and disagree on closed `(r + 1)`-balls, then
`localDist c₁ c₂ = exp(-r)`. -/
theorem localDist_eq_exp_neg {c₁ c₂ : RootedCountableClass} {r : ℕ}
    (heq : c₁.ballClass r = c₂.ballClass r) (hne : c₁.ballClass (r + 1) ≠ c₂.ballClass (r + 1)) :
    localDist c₁ c₂ = Real.exp (-(r : ℝ)) := by
  classical
  have hnot : ¬ ∀ k : ℕ, c₁.ballClass k = c₂.ballClass k := fun hall ↦ hne (hall (r + 1))
  unfold localDist; split_ifs
  have h1 := one_le_find_ballClass_ne (not_forall.mp hnot)
  have hle := Nat.find_min' (not_forall.mp hnot) hne
  have hge := (le_find_sub_one_iff_ballClass_eq (not_forall.mp hnot) r).mpr heq
  have hfind : Nat.find (not_forall.mp hnot) = r + 1 := by omega
  simp [hfind]

/-- `localDist` is nonnegative. -/
theorem localDist_nonneg (c₁ c₂ : RootedCountableClass) : 0 ≤ localDist c₁ c₂ := by
  classical
  unfold localDist; split_ifs; exacts [le_rfl, (Real.exp_pos _).le]

/-- `localDist` vanishes on the diagonal. -/
@[simp] theorem localDist_self (c : RootedCountableClass) : localDist c c = 0 :=
  localDist_eq_zero_of_forall fun _ ↦ rfl

/-- `localDist` is symmetric. -/
theorem localDist_comm (c₁ c₂ : RootedCountableClass) : localDist c₁ c₂ = localDist c₂ c₁ := by
  classical
  by_cases h : ∀ r : ℕ, c₁.ballClass r = c₂.ballClass r
  · rw [localDist_eq_zero_of_forall h, localDist_eq_zero_of_forall fun r ↦ (h r).symm]
  · have hex := not_forall.mp h; let n := Nat.find hex
    have h1 : 1 ≤ n := one_le_find_ballClass_ne hex
    have hne : c₁.ballClass ((n - 1) + 1) ≠ c₂.ballClass ((n - 1) + 1) := by
      rw [Nat.sub_add_cancel h1]; exact Nat.find_spec hex
    have heq := (le_find_sub_one_iff_ballClass_eq hex (n - 1)).mp le_rfl
    rw [localDist_eq_exp_neg heq hne, localDist_eq_exp_neg heq.symm hne.symm]

/-- `localDist c₁ c₂ = 0` if and only if all closed `r`-balls of `c₁` and `c₂` coincide. -/
theorem localDist_eq_zero_iff {c₁ c₂ : RootedCountableClass} :
    localDist c₁ c₂ = 0 ↔ ∀ r : ℕ, c₁.ballClass r = c₂.ballClass r := by
  classical
  unfold localDist; split_ifs with h
  · exact ⟨fun _ ↦ h, fun _ ↦ rfl⟩
  · exact ⟨fun heq ↦ absurd heq (Real.exp_pos _).ne', fun hall ↦ absurd hall h⟩

private lemma localDist_le_exp_neg_iff_aux {c₁ c₂ : RootedCountableClass} {r : ℕ} :
    localDist c₁ c₂ ≤ Real.exp (-(r : ℝ)) ↔ c₁.ballClass r = c₂.ballClass r := by
  classical
  unfold localDist; split_ifs with h
  · exact ⟨fun _ ↦ h r, fun _ ↦ (Real.exp_pos _).le⟩
  · rw [Real.exp_le_exp, neg_le_neg_iff, Nat.cast_le]
    exact le_find_sub_one_iff_ballClass_eq (not_forall.mp h) r

private lemma localDist_lt_exp_neg_iff_aux {c₁ c₂ : RootedCountableClass} {r : ℕ} :
    localDist c₁ c₂ < Real.exp (-(r : ℝ)) ↔ c₁.ballClass (r + 1) = c₂.ballClass (r + 1) := by
  classical
  unfold localDist; split_ifs with h
  · exact ⟨fun _ ↦ h (r + 1), fun _ ↦ Real.exp_pos _⟩
  · rw [Real.exp_lt_exp, neg_lt_neg_iff, Nat.cast_lt]
    have h1 := one_le_find_ballClass_ne (not_forall.mp h)
    rw [show (r < Nat.find (not_forall.mp h) - 1) ↔ r + 1 ≤ Nat.find (not_forall.mp h) - 1 by omega]
    exact le_find_sub_one_iff_ballClass_eq (not_forall.mp h) (r + 1)

/-- `localDist` satisfies the ultrametric inequality. -/
theorem localDist_ultrametric (c₁ c₂ c₃ : RootedCountableClass) :
    localDist c₁ c₃ ≤ max (localDist c₁ c₂) (localDist c₂ c₃) := by
  classical
  by_cases h : ∀ r : ℕ, c₁.ballClass r = c₃.ballClass r
  · rw [localDist_eq_zero_iff.mpr h]; exact le_max_of_le_left (localDist_nonneg c₁ c₂)
  · have hex := not_forall.mp h; let n := Nat.find hex
    have h1 : 1 ≤ n := one_le_find_ballClass_ne hex
    have hne : c₁.ballClass ((n - 1) + 1) ≠ c₃.ballClass ((n - 1) + 1) := by
      rw [Nat.sub_add_cancel h1]; exact Nat.find_spec hex
    rw [localDist_eq_exp_neg ((le_find_sub_one_iff_ballClass_eq hex (n - 1)).mp le_rfl) hne]
    by_cases h12 : c₁.ballClass ((n - 1) + 1) = c₂.ballClass ((n - 1) + 1)
    · exact le_max_of_le_right
        (not_lt.mp fun hlt ↦ hne (h12.trans (localDist_lt_exp_neg_iff_aux.mp hlt)))
    · exact le_max_of_le_left (not_lt.mp fun hlt ↦ h12 (localDist_lt_exp_neg_iff_aux.mp hlt))

/-- `localDist` satisfies the triangle inequality. -/
theorem localDist_triangle (c₁ c₂ c₃ : RootedCountableClass) :
    localDist c₁ c₃ ≤ localDist c₁ c₂ + localDist c₂ c₃ :=
  (localDist_ultrametric c₁ c₂ c₃).trans (max_le
    (le_add_of_nonneg_right (localDist_nonneg c₂ c₃))
    (le_add_of_nonneg_left (localDist_nonneg c₁ c₂)))

/-- The Benjamini–Schramm `PseudoMetricSpace` structure on `RootedCountableClass`. -/
noncomputable instance instPseudoMetricSpaceRootedCountableClass :
    PseudoMetricSpace RootedCountableClass where
  dist := localDist
  dist_self := localDist_self
  dist_comm := localDist_comm
  dist_triangle := localDist_triangle

theorem dist_eq_localDist (c₁ c₂ : RootedCountableClass) :
    Dist.dist c₁ c₂ = localDist c₁ c₂ := rfl

/-- Characterization of closed metric balls of radius `exp(-r)` in `RootedCountableClass`. -/
theorem localDist_le_exp_neg_iff {c₁ c₂ : RootedCountableClass} {r : ℕ} :
    Dist.dist c₁ c₂ ≤ Real.exp (-(r : ℝ)) ↔ c₁.ballClass r = c₂.ballClass r :=
  localDist_le_exp_neg_iff_aux

/-- Characterization of open metric balls of radius `exp(-r)` in `RootedCountableClass`. -/
theorem localDist_lt_exp_neg_iff {c₁ c₂ : RootedCountableClass} {r : ℕ} :
    Dist.dist c₁ c₂ < Real.exp (-(r : ℝ)) ↔ c₁.ballClass (r + 1) = c₂.ballClass (r + 1) :=
  localDist_lt_exp_neg_iff_aux

/-- Every two rooted countable graph classes have distance at most `1`. -/
theorem localDist_le_one (c₁ c₂ : RootedCountableClass) : Dist.dist c₁ c₂ ≤ 1 := by
  simpa using localDist_le_exp_neg_iff.mpr (RootedCountableClass.ballClass_zero_eq c₁ c₂)

/-- Two locally finite rooted countable classes with zero local distance are equal. -/
theorem eq_of_localDist_eq_zero_of_isLocallyFinite {c₁ c₂ : RootedCountableClass}
    (h₁ : c₁.IsLocallyFinite) (h₂ : c₂.IsLocallyFinite) (hdist : Dist.dist c₁ c₂ = 0) :
    c₁ = c₂ := by
  have hall := localDist_eq_zero_iff.mp hdist
  obtain ⟨x₁, rfl⟩ := RootedCountableClass.exists_rep c₁
  obtain ⟨x₂, rfl⟩ := RootedCountableClass.exists_rep c₂
  rw [RootedCountableClass.mk_eq_iff]
  refine exists_pointedIso_of_forall_closedBall_iso x₁.connected x₂.connected h₁ h₂ fun r ↦ ?_
  have hr := hall r
  rw [RootedCountableClass.ballClass_mk, RootedCountableClass.ballClass_mk,
    RootedCountableClass.mk_eq_iff] at hr
  exact hr.elim fun e ↦
    ⟨(x₁.closedBallPointedIso r).symm.trans (e.trans (x₂.closedBallPointedIso r))⟩

/-- Locally finite rooted countable isomorphism classes, forming a genuine metric space under the
Benjamini–Schramm local metric. -/
abbrev LocallyFiniteRootedClass : Type := {c : RootedCountableClass // c.IsLocallyFinite}

/-- The Benjamini–Schramm `MetricSpace` structure on `LocallyFiniteRootedClass`. -/
noncomputable instance instMetricSpaceLocallyFiniteRootedClass :
    MetricSpace LocallyFiniteRootedClass where
  toPseudoMetricSpace := Subtype.pseudoMetricSpace
  eq_of_dist_eq_zero {x y} h :=
    Subtype.ext (eq_of_localDist_eq_zero_of_isLocallyFinite x.property y.property h)

/-- Closed metric balls of radius `exp(-r)` are radius-`r` cylinder sets. -/
theorem closedBall_exp_neg_eq (c : RootedCountableClass) (r : ℕ) :
    Metric.closedBall c (Real.exp (-(r : ℝ))) =
      {c' : RootedCountableClass | c'.ballClass r = c.ballClass r} := by
  ext c'; exact Metric.mem_closedBall.trans localDist_le_exp_neg_iff

/-- Open metric balls of radius `exp(-r)` are radius-`(r + 1)` cylinder sets. -/
theorem ball_exp_neg_eq (c : RootedCountableClass) (r : ℕ) :
    Metric.ball c (Real.exp (-(r : ℝ))) =
      {c' : RootedCountableClass | c'.ballClass (r + 1) = c.ballClass (r + 1)} := by
  ext c'; exact Metric.mem_ball.trans localDist_lt_exp_neg_iff

/-- Every radius-`r` cylinder set `{c | c.ballClass r = b}` is open in `RootedCountableClass`. -/
theorem isOpen_eq_ballClass (b : RootedCountableClass) (r : ℕ) :
    IsOpen {c : RootedCountableClass | c.ballClass r = b} := by
  cases r with
  | zero =>
    by_cases hb : RootedCountableClass.rootBallClass = b
    · subst hb; simp
    · rw [show {c : RootedCountableClass | c.ballClass 0 = b} = ∅ by ext c; simp [hb]]
      exact isOpen_empty
  | succ k =>
    by_cases hne : ({c : RootedCountableClass | c.ballClass (k + 1) = b}).Nonempty
    · obtain ⟨c, hc⟩ := hne
      rw [show {c' : RootedCountableClass | c'.ballClass (k + 1) = b} =
        Metric.ball c (Real.exp (-(k : ℝ))) by rw [ball_exp_neg_eq, hc]]
      exact Metric.isOpen_ball
    · rw [Set.not_nonempty_iff_eq_empty.mp hne]; exact isOpen_empty

/-- Every radius-`r` cylinder set `{c | c.ballClass r = b}` is closed in `RootedCountableClass`. -/
theorem isClosed_eq_ballClass (b : RootedCountableClass) (r : ℕ) :
    IsClosed {c : RootedCountableClass | c.ballClass r = b} := by
  by_cases hne : ({c : RootedCountableClass | c.ballClass r = b}).Nonempty
  · obtain ⟨c, hc⟩ := hne
    rw [show {c' : RootedCountableClass | c'.ballClass r = b} =
      Metric.closedBall c (Real.exp (-(r : ℝ))) by rw [closedBall_exp_neg_eq, hc]]
    exact Metric.isClosed_closedBall
  · rw [Set.not_nonempty_iff_eq_empty.mp hne]; exact isClosed_empty

/-- A rooted class lies in the closure of `𝒢` if and only if for every radius `r`, some element of
`𝒢` shares its closed `r`-ball. -/
theorem mem_closure_iff_forall_ballClass {𝒢 : Set RootedCountableClass}
    {c : RootedCountableClass} :
    c ∈ closure 𝒢 ↔ ∀ r : ℕ, ∃ g ∈ 𝒢, g.ballClass r = c.ballClass r := by
  refine ⟨fun hc r ↦ ?_, fun hall ↦ Metric.mem_closure_iff.mpr fun ε hε ↦ ?_⟩
  · obtain ⟨g, hg1, hg2⟩ := mem_closure_iff.mp hc _ (isOpen_eq_ballClass (c.ballClass r) r) rfl
    exact ⟨g, hg2, hg1⟩
  · obtain ⟨r, hr⟩ := exists_nat_gt ε⁻¹; obtain ⟨g, hg, hball⟩ := hall r
    refine ⟨g, hg, (localDist_le_exp_neg_iff.mpr hball.symm).trans_lt ?_⟩
    rw [Real.exp_neg]
    have hexp : ε⁻¹ < Real.exp (r : ℝ) := hr.trans (by linarith [Real.add_one_le_exp (r : ℝ)])
    simpa [inv_inv] using (inv_lt_inv₀ (Real.exp_pos (r : ℝ)) (inv_pos.mpr hε)).mpr hexp

end LocalMetric

/-! ### Ball Tree `T(𝒢)` -/

section BallTree
variable {𝒢 : Set RootedCountableClass}

/-- The vertex set of the ball tree `T(𝒢)`: pairs `(B, r)` where `B` is the closed `r`-ball class
of some rooted class in `𝒢`. Distinct radii are treated as distinct vertices. -/
@[expose] def ballTreeVerts (𝒢 : Set RootedCountableClass) : Set (RootedCountableClass × ℕ) :=
  {p | ∃ c ∈ 𝒢, c.ballClass p.2 = p.1}

theorem ballTreeVerts_def (𝒢 : Set RootedCountableClass) :
    ballTreeVerts 𝒢 = {p | ∃ c ∈ 𝒢, c.ballClass p.2 = p.1} := rfl

@[simp, grind =] theorem mem_ballTreeVerts {p : RootedCountableClass × ℕ} :
    p ∈ ballTreeVerts 𝒢 ↔ ∃ c ∈ 𝒢, c.ballClass p.2 = p.1 := Iff.rfl

/-- Every vertex `(B, r)` of `ballTreeVerts 𝒢` is fixed by taking its closed `r`-ball. -/
theorem ballTreeVerts_ballClass_self (p : ballTreeVerts 𝒢) : p.val.1.ballClass p.val.2 =
    p.val.1 := by
  obtain ⟨c, _, hc⟩ := p.property; rw [← hc, RootedCountableClass.ballClass_ballClass c le_rfl]

/-- Every ancestor `(B.ballClass k, k)` (`k ≤ r`) of a vertex `(B, r)` lies in `ballTreeVerts 𝒢`. -/
theorem ballTreeVerts_ancestor_mem (p : ballTreeVerts 𝒢) {k : ℕ} (hk : k ≤ p.val.2) :
    (p.val.1.ballClass k, k) ∈ ballTreeVerts 𝒢 := by
  obtain ⟨c, hc𝒢, hc⟩ := p.property
  exact ⟨c, hc𝒢, by rw [← hc, RootedCountableClass.ballClass_ballClass c hk]⟩

/-- The ball tree `T(𝒢)` on `ballTreeVerts 𝒢`, connecting `(B, r)` and `(B', r + 1)` whenever the
closed `r`-ball of `B'` is `B`. -/
@[expose] def ballTree (𝒢 : Set RootedCountableClass) : SimpleGraph (ballTreeVerts 𝒢) where
  Adj p q :=
    (p.val.2 + 1 = q.val.2 ∧ q.val.1.ballClass p.val.2 = p.val.1) ∨
    (q.val.2 + 1 = p.val.2 ∧ p.val.1.ballClass q.val.2 = q.val.1)
  symm := ⟨by rintro p q (h | h); exacts [Or.inr h, Or.inl h]⟩
  loopless := ⟨by rintro p (⟨h, _⟩ | ⟨h, _⟩) <;> omega⟩

theorem ballTree_def (𝒢 : Set RootedCountableClass) (p q : ballTreeVerts 𝒢) :
    (ballTree 𝒢).Adj p q =
      ((p.val.2 + 1 = q.val.2 ∧ q.val.1.ballClass p.val.2 = p.val.1) ∨
       (q.val.2 + 1 = p.val.2 ∧ p.val.1.ballClass q.val.2 = q.val.1)) := rfl

@[simp, grind =] theorem ballTree_adj {p q : ballTreeVerts 𝒢} :
    (ballTree 𝒢).Adj p q ↔
      (p.val.2 + 1 = q.val.2 ∧ q.val.1.ballClass p.val.2 = p.val.1) ∨
      (q.val.2 + 1 = p.val.2 ∧ p.val.1.ballClass q.val.2 = q.val.1) := Iff.rfl

/-- The canonical root `(rootBallClass, 0)` lies in `ballTreeVerts 𝒢` whenever `𝒢` is nonempty. -/
theorem rootBallClass_mem_ballTreeVerts (hne : 𝒢.Nonempty) :
    (RootedCountableClass.rootBallClass, 0) ∈ ballTreeVerts 𝒢 :=
  hne.elim fun c hc ↦ ⟨c, hc, RootedCountableClass.ballClass_zero c⟩

/-- The canonical root vertex of `ballTree 𝒢` for a nonempty class `𝒢`. -/
@[expose] noncomputable def ballTreeRoot (hne : 𝒢.Nonempty) : ballTreeVerts 𝒢 :=
  ⟨(RootedCountableClass.rootBallClass, 0), rootBallClass_mem_ballTreeVerts hne⟩

@[simp, grind =] theorem ballTreeRoot_val (hne : 𝒢.Nonempty) :
    (ballTreeRoot hne).val = (RootedCountableClass.rootBallClass, 0) := rfl

/-- The parent vertex of `p` in `ballTree 𝒢` (with the root sent to itself). -/
@[expose] noncomputable def ballTreeParent (p : ballTreeVerts 𝒢) : ballTreeVerts 𝒢 :=
  ⟨(p.val.1.ballClass (p.val.2 - 1), p.val.2 - 1), ballTreeVerts_ancestor_mem p (Nat.sub_le _ 1)⟩

@[simp, grind =] theorem ballTreeParent_val (p : ballTreeVerts 𝒢) :
    (ballTreeParent p).val = (p.val.1.ballClass (p.val.2 - 1), p.val.2 - 1) := rfl

/-- Every vertex of positive depth in `ballTree 𝒢` is adjacent to its parent. -/
theorem ballTree_adj_parent {p : ballTreeVerts 𝒢} (hp : 0 < p.val.2) :
    (ballTree 𝒢).Adj (ballTreeParent p) p :=
  ballTree_adj.mpr (Or.inl ⟨Nat.sub_add_cancel hp, rfl⟩)

/-- Every neighbor of `p` of strictly smaller depth is `ballTreeParent p`. -/
theorem eq_ballTreeParent_of_adj_of_lt {p q : ballTreeVerts 𝒢} (hadj : (ballTree 𝒢).Adj p q)
    (hlt : q.val.2 < p.val.2) : q = ballTreeParent p := by
  rcases ballTree_adj.mp hadj with ⟨h, _⟩ | ⟨h, hball⟩
  · omega
  · refine Subtype.ext (Prod.ext ?_ (by simp only [ballTreeParent_val]; omega))
    rw [ballTreeParent_val, show p.val.2 - 1 = q.val.2 by omega, hball]

/-- Every vertex of `ballTree 𝒢` at depth `0` equals `ballTreeRoot hne`. -/
theorem eq_ballTreeRoot_of_depth_zero (hne : 𝒢.Nonempty) {p : ballTreeVerts 𝒢} (h0 : p.val.2 = 0) :
    p = ballTreeRoot hne := by
  refine Subtype.ext (Prod.ext ?_ h0)
  have hself := ballTreeVerts_ballClass_self p
  rw [h0, RootedCountableClass.ballClass_zero] at hself; exact hself.symm

/-- For any nonempty `𝒢`, the ball tree `ballTree 𝒢` is connected. -/
theorem ballTree_connected (𝒢 : Set RootedCountableClass) (hne : 𝒢.Nonempty) :
    (ballTree 𝒢).Connected := by
  have hreach : ∀ (n : ℕ) (p : ballTreeVerts 𝒢), p.val.2 = n →
      (ballTree 𝒢).Reachable (ballTreeRoot hne) p := fun n ↦ by
    induction n with
    | zero => intro p h0; rw [eq_ballTreeRoot_of_depth_zero hne h0]
    | succ n ih =>
      intro p hp
      exact (ih (ballTreeParent p) (by simp [hp])).trans (ballTree_adj_parent (by omega)).reachable
  exact { preconnected := fun p q ↦ (hreach p.val.2 p rfl).symm.trans (hreach q.val.2 q rfl)
          nonempty := ⟨ballTreeRoot hne⟩ }

/-- For any `𝒢 : Set RootedCountableClass`, `ballTree 𝒢` is acyclic. -/
theorem ballTree_isAcyclic (𝒢 : Set RootedCountableClass) : (ballTree 𝒢).IsAcyclic := by
  classical
  intro v w hw
  obtain ⟨u, huFin, hmax⟩ := w.support.toFinset.exists_max_image (fun z ↦ z.val.2)
    ⟨v, List.mem_toFinset.mpr w.start_mem_support⟩
  have hu : u ∈ w.support := List.mem_toFinset.mp huFin
  let c := w.rotate u hu; have hc : c.IsCycle := hw.rotate hu
  have hsnd_mem : c.snd ∈ w.support :=
    (w.mem_support_rotate_iff u hu).mp (List.mem_of_mem_tail (c.snd_mem_tail_support hc.not_nil))
  have hpen_mem : c.penultimate ∈ w.support :=
    (w.mem_support_rotate_iff u hu).mp
      (List.mem_of_mem_dropLast (c.penultimate_mem_dropLast_support hc.not_nil))
  have hsnd_adj := c.adj_snd hc.not_nil; have hpen_adj := (c.adj_penultimate hc.not_nil).symm
  have hsnd_lt : c.snd.val.2 < u.val.2 := by
    have := hmax c.snd (List.mem_toFinset.mpr hsnd_mem)
    rcases ballTree_adj.mp hsnd_adj with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
  have hpen_lt : c.penultimate.val.2 < u.val.2 := by
    have := hmax c.penultimate (List.mem_toFinset.mpr hpen_mem)
    rcases ballTree_adj.mp hpen_adj with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
  exact hc.snd_ne_penultimate ((eq_ballTreeParent_of_adj_of_lt hsnd_adj hsnd_lt).trans
    (eq_ballTreeParent_of_adj_of_lt hpen_adj hpen_lt).symm)

/-- For any nonempty `𝒢 : Set RootedCountableClass`, `ballTree 𝒢` is a tree. -/
theorem ballTree_isTree (𝒢 : Set RootedCountableClass) (hne : 𝒢.Nonempty) :
    (ballTree 𝒢).IsTree := ⟨ballTree_connected 𝒢 hne, ballTree_isAcyclic 𝒢⟩

/-- If every class in `𝒢` is locally finite, then `ballTreeVerts 𝒢` is countable. -/
theorem ballTree_countable_of_locallyFinite (h𝒢 : ∀ c ∈ 𝒢, c.IsLocallyFinite) :
    Countable (ballTreeVerts 𝒢) := by
  have hsub : ballTreeVerts 𝒢 ⊆
      {c : RootedCountableClass |
        ∃ x : RootedCountableGraph, RootedCountableClass.mk x = c ∧ x.verts.Finite} ×ˢ
      (Set.univ : Set ℕ) := by
    rintro ⟨B, r⟩ ⟨c, hc𝒢, hc⟩
    exact ⟨by change c.ballClass r = B at hc; rw [← hc]
              exact RootedCountableClass.ballClass_finite_rep (h𝒢 c hc𝒢) r, trivial⟩
  exact ((countable_finite_rootedCountableClass.prod Set.countable_univ).mono hsub).to_subtype

end BallTree

/-! ### Level Rays, Direct-Limit Graph, and Closure Characterization -/

section PathLimit
variable {𝒢 : Set RootedCountableClass}

/-- A level-increasing ray (infinite rooted path) in `ballTree 𝒢`: a sequence of vertices at
depths `0, 1, 2, …` with consecutive vertices adjacent in `ballTree 𝒢`. -/
@[expose] def IsBallTreeRay (p : ℕ → ballTreeVerts 𝒢) : Prop :=
  (∀ r : ℕ, (p r).val.2 = r) ∧ ∀ r : ℕ, (ballTree 𝒢).Adj (p r) (p (r + 1))

theorem isBallTreeRay_def (p : ℕ → ballTreeVerts 𝒢) :
    IsBallTreeRay p =
      ((∀ r : ℕ, (p r).val.2 = r) ∧ ∀ r : ℕ, (ballTree 𝒢).Adj (p r) (p (r + 1))) := rfl

@[simp, grind =] theorem isBallTreeRay_iff {p : ℕ → ballTreeVerts 𝒢} :
    IsBallTreeRay p ↔
      (∀ r : ℕ, (p r).val.2 = r) ∧ ∀ r : ℕ, (ballTree 𝒢).Adj (p r) (p (r + 1)) := Iff.rfl

/-- An infinite walk in `ballTree 𝒢` starting at depth `0` is a level ray if and only if it is
injective (a rooted ray in the tree). -/
theorem isBallTreeRay_iff_injective {p : ℕ → ballTreeVerts 𝒢} :
    IsBallTreeRay p ↔
      (p 0).val.2 = 0 ∧ Function.Injective p ∧ ∀ r : ℕ, (ballTree 𝒢).Adj (p r) (p (r + 1)) := by
  refine ⟨fun ⟨hdepth, hadj⟩ ↦ ⟨hdepth 0, fun i j hij ↦ by
      simpa [hdepth] using congrArg (fun x : ballTreeVerts 𝒢 ↦ x.val.2) hij, hadj⟩,
    fun ⟨h0, hinj, hadj⟩ ↦ ⟨fun r ↦ ?_, hadj⟩⟩
  induction r using Nat.twoStepInduction with
  | zero => exact h0
  | one =>
    rcases ballTree_adj.mp (hadj 0) with ⟨h, _⟩ | ⟨h, _⟩
    · simpa [h0] using h.symm
    · simp only [h0] at h; omega
  | more k ih0 ih1 =>
    rcases ballTree_adj.mp (hadj (k + 1)) with ⟨h, _⟩ | ⟨h, _⟩
    · change (p (k + 1 + 1)).val.2 = k + 1 + 1; omega
    · have heq : p (k + 1 + 1) = p k :=
        (eq_ballTreeParent_of_adj_of_lt (hadj (k + 1)) (by omega)).trans
          (eq_ballTreeParent_of_adj_of_lt (hadj k).symm (by omega)).symm
      exact absurd (hinj heq) (by omega)

/-- Along a level ray `p`, the closed `r`-ball of `(p (r + 1)).1.1` equals `(p r).1.1`. -/
theorem IsBallTreeRay.ballClass_succ {p : ℕ → ballTreeVerts 𝒢} (hp : IsBallTreeRay p) (r : ℕ) :
    (p (r + 1)).val.1.ballClass r = (p r).val.1 := by
  rcases ballTree_adj.mp (hp.2 r) with ⟨_, hball⟩ | ⟨h, _⟩
  · simpa [hp.1 r] using hball
  · have := hp.1 r; have := hp.1 (r + 1); omega

private lemma edist_map_pointedIso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {v : V} {w : W} (e : PointedIso G v H w) (x y : V) : H.edist (e x) (e y) = G.edist x y :=
  le_antisymm (e.toIso.toHom.edist_le x y) (by simpa using e.symm.toIso.toHom.edist_le (e x) (e y))

section DirLim
variable {p : ℕ → ballTreeVerts 𝒢}

private noncomputable def rayRep (p : ℕ → ballTreeVerts 𝒢) (r : ℕ) : RootedCountableGraph :=
  (RootedCountableClass.exists_rep (p r).val.1).choose

private lemma rayRep_mk (p : ℕ → ballTreeVerts 𝒢) (r : ℕ) :
    RootedCountableClass.mk (rayRep p r) = (p r).val.1 :=
  (RootedCountableClass.exists_rep (p r).val.1).choose_spec

private lemma rayRep_edist_le (hp : IsBallTreeRay p) (r : ℕ) (u : (rayRep p r).verts) :
    (rayRep p r).graph.edist (rayRep p r).root u ≤ r := by
  have hself : RootedCountableClass.mk ((rayRep p r).closedBall r) =
      RootedCountableClass.mk (rayRep p r) := by
    rw [← RootedCountableClass.ballClass_mk, rayRep_mk]
    simpa [hp.1 r] using ballTreeVerts_ballClass_self (p r)
  obtain ⟨e⟩ := RootedCountableClass.mk_eq_iff.mp hself
  let φ := ((rayRep p r).closedBallPointedIso r).symm.trans e
  have h2 := edist_map_pointedIso φ.symm (rayRep p r).root u
  rw [φ.symm.map_root] at h2; rw [← h2]
  change ((rayRep p r).graph.closedBallGraph (rayRep p r).root r).edist
    ((rayRep p r).graph.closedBallRoot (rayRep p r).root r) (φ.symm u) ≤ r
  rw [edist_closedBallGraph_root]; exact (φ.symm u).property

private noncomputable def rayStepIso (hp : IsBallTreeRay p) (r : ℕ) :
    PointedIso (rayRep p r).graph (rayRep p r).root
      ((rayRep p (r + 1)).ballGraph r) ((rayRep p (r + 1)).ballRoot r) := by
  have hmk : RootedCountableClass.mk (rayRep p r) =
      RootedCountableClass.mk ((rayRep p (r + 1)).closedBall r) := by
    rw [← RootedCountableClass.ballClass_mk, rayRep_mk, rayRep_mk, hp.ballClass_succ r]
  exact (RootedCountableClass.mk_eq_iff.mp hmk).some.trans
    ((rayRep p (r + 1)).closedBallPointedIso r)

private noncomputable def rayStep (hp : IsBallTreeRay p) (r : ℕ) :
    PointedEmbedding (rayRep p r).graph (rayRep p r).root
      (rayRep p (r + 1)).graph (rayRep p (r + 1)).root :=
  (⟨Embedding.induce _, rfl⟩ :
    PointedEmbedding ((rayRep p (r + 1)).ballGraph r) ((rayRep p (r + 1)).ballRoot r)
      (rayRep p (r + 1)).graph (rayRep p (r + 1)).root).comp (rayStepIso hp r).toPointedEmbedding

private lemma rayStep_edist (hp : IsBallTreeRay p) (r : ℕ) (u : (rayRep p r).verts) :
    (rayRep p (r + 1)).graph.edist (rayRep p (r + 1)).root (rayStep hp r u) =
      (rayRep p r).graph.edist (rayRep p r).root u := by
  change (rayRep p (r + 1)).graph.edist (rayRep p (r + 1)).root (rayStepIso hp r u).val = _
  rw [← edist_closedBallGraph_root (rayRep p (r + 1)).graph (rayRep p (r + 1)).root r
    (rayStepIso hp r u)]
  have h2 := edist_map_pointedIso (rayStepIso hp r) (rayRep p r).root u
  rw [(rayStepIso hp r).map_root] at h2; exact h2

private lemma range_rayStep (hp : IsBallTreeRay p) (r : ℕ) :
    Set.range (rayStep hp r) =
      (rayRep p (r + 1)).graph.closedBallSet (rayRep p (r + 1)).root r := by
  ext w; refine ⟨fun ⟨u, hu⟩ ↦ hu ▸ (rayStepIso hp r u).property, fun hw ↦
    ⟨(rayStepIso hp r).symm ⟨w, hw⟩, ?_⟩⟩
  change (rayStepIso hp r ((rayStepIso hp r).symm ⟨w, hw⟩)).val = w
  rw [(rayStepIso hp r).apply_symm_apply]

private noncomputable def rayTrans (hp : IsBallTreeRay p) (m : ℕ) :
    ∀ n : ℕ, m ≤ n →
      PointedEmbedding (rayRep p m).graph (rayRep p m).root
        (rayRep p n).graph (rayRep p n).root
  | 0, h => (Nat.eq_zero_of_le_zero h) ▸ PointedEmbedding.refl _ _
  | n + 1, h =>
    if heq : m = n + 1 then heq ▸ PointedEmbedding.refl _ _
    else (rayStep hp n).comp (rayTrans hp m n (Nat.le_of_lt_succ (lt_of_le_of_ne h heq)))

private lemma rayTrans_self (hp : IsBallTreeRay p) (m : ℕ) :
    rayTrans hp m m le_rfl = PointedEmbedding.refl (rayRep p m).graph (rayRep p m).root := by
  cases m with | zero => rfl | succ n => simp [rayTrans]

private lemma rayTrans_succ (hp : IsBallTreeRay p) {m n : ℕ} (h : m ≤ n) :
    rayTrans hp m (n + 1) (Nat.le_succ_of_le h) = (rayStep hp n).comp (rayTrans hp m n h) := by
  have hne : m ≠ n + 1 := by omega
  simp [rayTrans, hne]

private lemma rayTrans_comp (hp : IsBallTreeRay p) {k m n : ℕ} (hkm : k ≤ m) (hmn : m ≤ n) :
    (rayTrans hp m n hmn).comp (rayTrans hp k m hkm) = rayTrans hp k n (hkm.trans hmn) := by
  induction n with
  | zero =>
    obtain rfl := Nat.eq_zero_of_le_zero hmn; obtain rfl := Nat.eq_zero_of_le_zero hkm
    ext u; simp [rayTrans_self]
  | succ n ih =>
    rcases eq_or_lt_of_le hmn with rfl | hlt
    · ext u; simp [rayTrans_self]
    · have hmn' := Nat.le_of_lt_succ hlt
      rw [rayTrans_succ hp hmn', rayTrans_succ hp (hkm.trans hmn'), ← ih hmn']; ext u; rfl

private lemma rayTrans_push (hp : IsBallTreeRay p) {a b : Σ r : ℕ, (rayRep p r).verts}
    {N₁ N : ℕ} (ha : a.1 ≤ N₁) (hb : b.1 ≤ N₁) (hN : N₁ ≤ N)
    (heq : rayTrans hp a.1 N₁ ha a.2 = rayTrans hp b.1 N₁ hb b.2) :
    rayTrans hp a.1 N (ha.trans hN) a.2 = rayTrans hp b.1 N (hb.trans hN) b.2 := by
  rw [← rayTrans_comp hp ha hN, ← rayTrans_comp hp hb hN]
  exact congrArg (rayTrans hp N₁ N hN) heq

private lemma rayTrans_edist (hp : IsBallTreeRay p) {m n : ℕ} (h : m ≤ n)
    (u : (rayRep p m).verts) :
    (rayRep p n).graph.edist (rayRep p n).root (rayTrans hp m n h u) =
      (rayRep p m).graph.edist (rayRep p m).root u := by
  induction n with
  | zero => obtain rfl := Nat.eq_zero_of_le_zero h; simp [rayTrans_self]
  | succ n ih =>
    rcases eq_or_lt_of_le h with rfl | hlt
    · simp [rayTrans_self]
    · have hmn := Nat.le_of_lt_succ hlt
      rw [rayTrans_succ hp hmn, PointedEmbedding.comp_apply, rayStep_edist, ih hmn]

private lemma range_rayTrans (hp : IsBallTreeRay p) {m n : ℕ} (h : m ≤ n) :
    Set.range (rayTrans hp m n h) = (rayRep p n).graph.closedBallSet (rayRep p n).root m := by
  induction n with
  | zero =>
    obtain rfl := Nat.eq_zero_of_le_zero h; ext w
    simp only [rayTrans_self, PointedEmbedding.refl_apply, Set.mem_range, exists_eq,
      mem_closedBallSet, true_iff]
    exact rayRep_edist_le hp 0 w
  | succ n ih =>
    rcases eq_or_lt_of_le h with rfl | hlt
    · ext w; simpa [rayTrans_self] using rayRep_edist_le hp (n + 1) w
    · have hmn := Nat.le_of_lt_succ hlt; ext w
      refine ⟨fun ⟨u, hu⟩ ↦ by rw [← hu, mem_closedBallSet, rayTrans_edist hp h u]
                               exact rayRep_edist_le hp m u, fun hw ↦ ?_⟩
      obtain ⟨y, rfl⟩ := (range_rayStep hp n).symm ▸ closedBallSet_mono _ _ hmn hw
      have hy : y ∈ (rayRep p n).graph.closedBallSet (rayRep p n).root m := by
        rw [mem_closedBallSet, ← rayStep_edist hp n y]; exact hw
      obtain ⟨u, rfl⟩ := (ih hmn).symm ▸ hy
      exact ⟨u, by rw [rayTrans_succ hp hmn, PointedEmbedding.comp_apply]⟩

private def dirLimSetoid (hp : IsBallTreeRay p) : Setoid (Σ r : ℕ, (rayRep p r).verts) where
  r a b := ∃ (N : ℕ) (ha : a.1 ≤ N) (hb : b.1 ≤ N),
    rayTrans hp a.1 N ha a.2 = rayTrans hp b.1 N hb b.2
  iseqv :=
    { refl := fun a ↦ ⟨a.1, le_rfl, le_rfl, rfl⟩
      symm := fun ⟨N, ha, hb, hN⟩ ↦ ⟨N, hb, ha, hN.symm⟩
      trans := fun ⟨N₁, ha₁, hb₁, hN₁⟩ ⟨N₂, hb₂, hc₂, hN₂⟩ ↦
        ⟨max N₁ N₂, ha₁.trans (le_max_left _ _), hc₂.trans (le_max_right _ _),
          (rayTrans_push hp ha₁ hb₁ (le_max_left N₁ N₂) hN₁).trans
            (rayTrans_push hp hb₂ hc₂ (le_max_right N₁ N₂) hN₂)⟩ }

private abbrev DirLimVerts (hp : IsBallTreeRay p) : Type := Quotient (dirLimSetoid hp)

private lemma dirLimAdjAux_iff (hp : IsBallTreeRay p) (a b : Σ r : ℕ, (rayRep p r).verts)
    (N : ℕ) (ha : a.1 ≤ N) (hb : b.1 ≤ N) :
    (rayRep p (max a.1 b.1)).graph.Adj
        (rayTrans hp a.1 (max a.1 b.1) (le_max_left _ _) a.2)
        (rayTrans hp b.1 (max a.1 b.1) (le_max_right _ _) b.2) ↔
      (rayRep p N).graph.Adj (rayTrans hp a.1 N ha a.2) (rayTrans hp b.1 N hb b.2) := by
  have hmax : max a.1 b.1 ≤ N := max_le ha hb
  rw [← (rayTrans hp (max a.1 b.1) N hmax).map_adj_iff]
  change (rayRep p N).graph.Adj
      (((rayTrans hp (max a.1 b.1) N hmax).comp
        (rayTrans hp a.1 (max a.1 b.1) (le_max_left _ _))) a.2)
      (((rayTrans hp (max a.1 b.1) N hmax).comp
        (rayTrans hp b.1 (max a.1 b.1) (le_max_right _ _))) b.2) ↔ _
  rw [rayTrans_comp, rayTrans_comp]

private noncomputable def dirLimGraph (hp : IsBallTreeRay p) : SimpleGraph (DirLimVerts hp) where
  Adj := Quotient.lift₂
    (fun a b ↦ (rayRep p (max a.1 b.1)).graph.Adj
      (rayTrans hp a.1 (max a.1 b.1) (le_max_left _ _) a.2)
      (rayTrans hp b.1 (max a.1 b.1) (le_max_right _ _) b.2))
    (fun a₁ b₁ a₂ b₂ ⟨Na, ha₁, ha₂, hNa⟩ ⟨Nb, hb₁, hb₂, hNb⟩ ↦ by
      let N := max Na Nb
      have h1 := dirLimAdjAux_iff hp a₁ b₁ N (ha₁.trans (le_max_left _ _))
        (hb₁.trans (le_max_right _ _))
      have h2 := dirLimAdjAux_iff hp a₂ b₂ N (ha₂.trans (le_max_left _ _))
        (hb₂.trans (le_max_right _ _))
      rw [rayTrans_push hp ha₁ ha₂ (le_max_left Na Nb) hNa,
        rayTrans_push hp hb₁ hb₂ (le_max_right Na Nb) hNb] at h1
      exact propext (h1.trans h2.symm))
  symm := ⟨fun x y h ↦ by
    obtain ⟨a, rfl⟩ := Quotient.exists_rep x; obtain ⟨b, rfl⟩ := Quotient.exists_rep y
    exact (dirLimAdjAux_iff hp b a (max a.1 b.1) (le_max_right _ _) (le_max_left _ _)).mpr
      ((dirLimAdjAux_iff hp a b (max a.1 b.1) (le_max_left _ _) (le_max_right _ _)).mp h).symm⟩
  loopless := ⟨fun x h ↦ by
    obtain ⟨a, rfl⟩ := Quotient.exists_rep x
    exact (rayRep p (max a.1 a.1)).graph.loopless.irrefl _ h⟩

private noncomputable def dirLimRoot (hp : IsBallTreeRay p) : DirLimVerts hp :=
  Quotient.mk (dirLimSetoid hp) ⟨0, (rayRep p 0).root⟩

private noncomputable def dirLimIncl (hp : IsBallTreeRay p) (r : ℕ) :
    PointedEmbedding (rayRep p r).graph (rayRep p r).root (dirLimGraph hp) (dirLimRoot hp) where
  toEmbedding :=
    { toFun := fun u ↦ Quotient.mk (dirLimSetoid hp) ⟨r, u⟩
      inj' := fun _ _ h ↦ by
        obtain ⟨N, hrN, _, hN⟩ := Quotient.exact h; exact (rayTrans hp r N hrN).injective hN
      map_rel_iff' := fun {u v} ↦ by
        change (rayRep p (max r r)).graph.Adj _ _ ↔ _
        rw [dirLimAdjAux_iff hp ⟨r, u⟩ ⟨r, v⟩ r le_rfl le_rfl]; simp [rayTrans_self] }
  map_root' := Quotient.sound ⟨r, le_rfl, Nat.zero_le r, by simp [rayTrans_self]⟩

private lemma dirLimIncl_comp_rayTrans (hp : IsBallTreeRay p) {m n : ℕ} (h : m ≤ n)
    (u : (rayRep p m).verts) : dirLimIncl hp n (rayTrans hp m n h u) = dirLimIncl hp m u :=
  Quotient.sound ⟨n, le_rfl, h, by simp [rayTrans_self]⟩

private lemma dirLimGraph_connected (hp : IsBallTreeRay p) : (dirLimGraph hp).Connected := by
  have hreach : ∀ x : DirLimVerts hp, (dirLimGraph hp).Reachable (dirLimRoot hp) x := fun x ↦ by
    obtain ⟨⟨r, u⟩, rfl⟩ := Quotient.exists_rep x
    change (dirLimGraph hp).Reachable (dirLimRoot hp) (dirLimIncl hp r u)
    simpa [(dirLimIncl hp r).map_root] using
      ((rayRep p r).connected (rayRep p r).root u).map (dirLimIncl hp r).toPointedCopy.toCopy.toHom
  exact { preconnected := fun x y ↦ (hreach x).symm.trans (hreach y), nonempty := ⟨dirLimRoot hp⟩ }

private lemma dirLim_walk_edist_bound (hp : IsBallTreeRay p) {a b : DirLimVerts hp}
    (w : (dirLimGraph hp).Walk a b) :
    ∃ (N : ℕ) (a' b' : (rayRep p N).verts),
      dirLimIncl hp N a' = a ∧ dirLimIncl hp N b' = b ∧
        (rayRep p N).graph.edist a' b' ≤ w.length := by
  induction w with
  | @nil a => obtain ⟨⟨k, u⟩, rfl⟩ := Quotient.exists_rep a; exact ⟨k, u, u, rfl, rfl, by simp⟩
  | @cons a b c hadj q ih =>
    obtain ⟨N₁, b₁, c₁, hb₁, hc₁, hq⟩ := ih; obtain ⟨⟨k, a₀⟩, rfl⟩ := Quotient.exists_rep a
    let N := max k N₁
    let a' := rayTrans hp k N (le_max_left _ _) a₀
    let b' := rayTrans hp N₁ N (le_max_right _ _) b₁
    let c' := rayTrans hp N₁ N (le_max_right _ _) c₁
    have ha' : dirLimIncl hp N a' = Quotient.mk (dirLimSetoid hp) ⟨k, a₀⟩ :=
      dirLimIncl_comp_rayTrans hp (le_max_left k N₁) a₀
    have hb' : dirLimIncl hp N b' = b :=
      (dirLimIncl_comp_rayTrans hp (le_max_right k N₁) b₁).trans hb₁
    have hc' : dirLimIncl hp N c' = c :=
      (dirLimIncl_comp_rayTrans hp (le_max_right k N₁) c₁).trans hc₁
    have hadjN : (rayRep p N).graph.Adj a' b' := by
      rw [← (dirLimIncl hp N).map_adj_iff, ha', hb']; exact hadj
    refine ⟨N, a', c', ha', hc', ?_⟩
    calc (rayRep p N).graph.edist a' c'
        ≤ (rayRep p N).graph.edist a' b' + (rayRep p N).graph.edist b' c' :=
          (rayRep p N).graph.edist_triangle
      _ ≤ 1 + (q.length : ℕ∞) := add_le_add (edist_eq_one_iff_adj.mpr hadjN).le
          (((rayTrans hp N₁ N (le_max_right _ _)).toPointedCopy.toCopy.toHom.edist_le b₁ c₁).trans
            hq)
      _ = ((Walk.cons hadj q).length : ℕ∞) := by
          rw [Walk.length_cons, Nat.cast_add, Nat.cast_one, add_comm]

private lemma dirLimGraph_edist_root (hp : IsBallTreeRay p) (r : ℕ) (u : (rayRep p r).verts) :
    (dirLimGraph hp).edist (dirLimRoot hp) (dirLimIncl hp r u) =
      (rayRep p r).graph.edist (rayRep p r).root u := by
  refine le_antisymm (by simpa [(dirLimIncl hp r).map_root] using
    (dirLimIncl hp r).toPointedCopy.toCopy.toHom.edist_le (rayRep p r).root u) ?_
  have hne : (dirLimGraph hp).edist (dirLimRoot hp) (dirLimIncl hp r u) ≠ ⊤ := by
    rw [← (dirLimGraph_connected hp (dirLimRoot hp) (dirLimIncl hp r u)).coe_dist_eq_edist]
    exact ENat.natCast_ne_top _
  obtain ⟨w, hw⟩ := exists_walk_of_edist_ne_top hne
  obtain ⟨N, a', b', ha', hb', hbound⟩ := dirLim_walk_edist_bound hp w
  have ha_eq : a' = (rayRep p N).root :=
    (dirLimIncl hp N).injective (ha'.trans (dirLimIncl hp N).map_root.symm)
  let M := max r N
  have hb_eq : rayTrans hp N M (le_max_right _ _) b' = rayTrans hp r M (le_max_left _ _) u :=
    (dirLimIncl hp M).injective (by rw [dirLimIncl_comp_rayTrans, dirLimIncl_comp_rayTrans, hb'])
  rw [← hw]
  calc (rayRep p r).graph.edist (rayRep p r).root u
      = (rayRep p M).graph.edist (rayRep p M).root (rayTrans hp r M (le_max_left _ _) u) :=
        (rayTrans_edist hp (le_max_left r N) u).symm
    _ = (rayRep p M).graph.edist (rayTrans hp N M (le_max_right _ _) a')
          (rayTrans hp N M (le_max_right _ _) b') := by
        rw [ha_eq, (rayTrans hp N M (le_max_right _ _)).map_root, hb_eq]
    _ ≤ (rayRep p N).graph.edist a' b' :=
        (rayTrans hp N M (le_max_right _ _)).toPointedCopy.toCopy.toHom.edist_le a' b'
    _ ≤ w.length := hbound

private lemma range_dirLimIncl (hp : IsBallTreeRay p) (r : ℕ) :
    Set.range (dirLimIncl hp r) = (dirLimGraph hp).closedBallSet (dirLimRoot hp) r := by
  ext z
  refine ⟨fun ⟨u, hu⟩ ↦ by rw [← hu, mem_closedBallSet, dirLimGraph_edist_root]
                           exact rayRep_edist_le hp r u, fun hz ↦ ?_⟩
  obtain ⟨⟨k, v⟩, rfl⟩ := Quotient.exists_rep z
  let M := max r k; let v' := rayTrans hp k M (le_max_right _ _) v
  have hv' : dirLimIncl hp M v' = Quotient.mk (dirLimSetoid hp) ⟨k, v⟩ :=
    dirLimIncl_comp_rayTrans hp (le_max_right r k) v
  have hmem : v' ∈ (rayRep p M).graph.closedBallSet (rayRep p M).root r := by
    rw [mem_closedBallSet, ← dirLimGraph_edist_root hp M v', hv']; exact hz
  obtain ⟨u, hu⟩ := (range_rayTrans hp (le_max_left r k)).symm ▸ hmem
  exact ⟨u, by rw [← hv', ← hu, dirLimIncl_comp_rayTrans]⟩

private noncomputable def dirLimClosedBallIso (hp : IsBallTreeRay p) (r : ℕ) :
    PointedIso (rayRep p r).graph (rayRep p r).root
      ((dirLimGraph hp).closedBallGraph (dirLimRoot hp) r)
      ((dirLimGraph hp).closedBallRoot (dirLimRoot hp) r) :=
  let f : (rayRep p r).verts → (dirLimGraph hp).closedBallSet (dirLimRoot hp) r :=
    fun u ↦ ⟨dirLimIncl hp r u, (range_dirLimIncl hp r) ▸ ⟨u, rfl⟩⟩
  have hbij : Function.Bijective f :=
    ⟨fun _ _ h ↦ (dirLimIncl hp r).injective (congrArg Subtype.val h), fun y ↦ by
      have hy : y.val ∈ Set.range (dirLimIncl hp r) := (range_dirLimIncl hp r).symm ▸ y.property
      obtain ⟨u, hu⟩ := hy; exact ⟨u, Subtype.ext hu⟩⟩
  ⟨{ toEquiv := Equiv.ofBijective f hbij
     map_rel_iff' := fun {_ _} ↦ (dirLimIncl hp r).map_adj_iff },
   Subtype.ext (dirLimIncl hp r).map_root⟩

end DirLim

/-- The direct-limit rooted countable graph associated with a level ray `p` in `ballTree 𝒢`. -/
noncomputable def pathLimitGraph (p : ℕ → ballTreeVerts 𝒢) (hp : IsBallTreeRay p) :
    RootedCountableGraph :=
  have _ : Countable (DirLimVerts hp) := Quotient.countable
  RootedCountableGraph.ofCountable (dirLimGraph hp) (dirLimGraph_connected hp) (dirLimRoot hp)

/-- The rooted countable isomorphism class of the direct-limit graph of a level ray `p` in
`ballTree 𝒢`. -/
@[expose] noncomputable def pathLimit (p : ℕ → ballTreeVerts 𝒢) (hp : IsBallTreeRay p) :
    RootedCountableClass :=
  RootedCountableClass.mk (pathLimitGraph p hp)

theorem pathLimit_def (p : ℕ → ballTreeVerts 𝒢) (hp : IsBallTreeRay p) :
    pathLimit p hp = RootedCountableClass.mk (pathLimitGraph p hp) := rfl

/-- The closed `r`-ball of `pathLimit p hp` coincides with `(p r).1.1`. -/
theorem pathLimit_ballClass (p : ℕ → ballTreeVerts 𝒢) (hp : IsBallTreeRay p) (r : ℕ) :
    (pathLimit p hp).ballClass r = (p r).val.1 := by
  rw [pathLimit_def, RootedCountableClass.ballClass_mk, ← rayRep_mk p r,
    RootedCountableClass.mk_eq_iff]
  have _ : Countable (DirLimVerts hp) := Quotient.countable
  let e0 : PointedIso (dirLimGraph hp) (dirLimRoot hp)
      (pathLimitGraph p hp).graph (pathLimitGraph p hp).root :=
    RootedCountableGraph.ofCountablePointedIso (dirLimGraph hp)
      (dirLimGraph_connected hp) (dirLimRoot hp)
  exact ⟨((pathLimitGraph p hp).closedBallPointedIso r).trans
    ((e0.symm.restrictClosedBall r).trans (dirLimClosedBallIso hp r).symm)⟩

/-- If every class in `𝒢` is locally finite, then `pathLimit p hp` is locally finite. -/
theorem pathLimit_isLocallyFinite (h𝒢 : ∀ c ∈ 𝒢, c.IsLocallyFinite) (p : ℕ → ballTreeVerts 𝒢)
    (hp : IsBallTreeRay p) : (pathLimit p hp).IsLocallyFinite := by
  rw [RootedCountableClass.isLocallyFinite_iff_forall_ballClass_finite]
  intro r; rw [pathLimit_ballClass p hp r]
  obtain ⟨c, hc𝒢, hc⟩ := (p r).property; rw [hp.1 r] at hc; rw [← hc]
  exact RootedCountableClass.ballClass_finite_rep (h𝒢 c hc𝒢) r

/-- Every direct-limit class `pathLimit p hp` of a level ray in `ballTree 𝒢` lies in `closure 𝒢`. -/
theorem pathLimit_mem_closure (p : ℕ → ballTreeVerts 𝒢) (hp : IsBallTreeRay p) :
    pathLimit p hp ∈ closure 𝒢 := by
  rw [mem_closure_iff_forall_ballClass]
  intro r; rw [pathLimit_ballClass p hp r]
  obtain ⟨g, hg𝒢, hg⟩ := (p r).property; rw [hp.1 r] at hg; exact ⟨g, hg𝒢, hg⟩

/-- Closure characterization via level rays: `c ∈ closure 𝒢` if and only if there is a level ray
in `ballTree 𝒢` whose vertices are the closed `r`-balls of `c`. -/
theorem mem_closure_iff_exists_levelRay {c : RootedCountableClass} :
    c ∈ closure 𝒢 ↔
      ∃ p : ℕ → ballTreeVerts 𝒢, IsBallTreeRay p ∧ ∀ r : ℕ, c.ballClass r = (p r).val.1 := by
  rw [mem_closure_iff_forall_ballClass]
  refine ⟨fun hall ↦ ⟨fun r ↦ ⟨(c.ballClass r, r), hall r⟩,
      ⟨fun _ ↦ rfl, fun r ↦ ballTree_adj.mpr (Or.inl ⟨rfl,
        RootedCountableClass.ballClass_ballClass c (Nat.le_succ r)⟩)⟩, fun _ ↦ rfl⟩,
    fun ⟨p, hp, hball⟩ r ↦ ?_⟩
  obtain ⟨g, hg𝒢, hg⟩ := (p r).property; rw [hp.1 r] at hg; exact ⟨g, hg𝒢, hg.trans (hball r).symm⟩

/-- Closure characterization via direct-limit graphs for locally finite classes: if `𝒢` consists of
locally finite classes and `c` is locally finite, then `c ∈ closure 𝒢` if and only if `c` equals
`pathLimit p hp` for some level ray `p` in `ballTree 𝒢`. -/
theorem mem_closure_iff_exists_pathLimit (h𝒢 : ∀ g ∈ 𝒢, g.IsLocallyFinite)
    {c : RootedCountableClass} (hc : c.IsLocallyFinite) :
    c ∈ closure 𝒢 ↔ ∃ (p : ℕ → ballTreeVerts 𝒢) (hp : IsBallTreeRay p), c = pathLimit p hp := by
  refine ⟨fun hmem ↦ ?_, fun ⟨p, hp, hEq⟩ ↦ hEq ▸ pathLimit_mem_closure p hp⟩
  obtain ⟨p, hp, hball⟩ := mem_closure_iff_exists_levelRay.mp hmem
  refine ⟨p, hp, eq_of_localDist_eq_zero_of_isLocallyFinite hc
    (pathLimit_isLocallyFinite h𝒢 p hp) ?_⟩
  rw [dist_eq_localDist, localDist_eq_zero_iff]
  intro r; rw [hball r, pathLimit_ballClass p hp r]

end PathLimit

/-! ### Nontrivial Witnesses -/

section Witnesses

private def pathGraphFin (n : ℕ) : SimpleGraph (Fin n) where
  Adj a b := a.val + 1 = b.val ∨ b.val + 1 = a.val
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ by omega⟩

private lemma pathGraphFin_connected {n : ℕ} [NeZero n] : (pathGraphFin n).Connected := by
  have hstep : ∀ k (hk : k < n), (pathGraphFin n).Reachable ⟨0, NeZero.pos n⟩ ⟨k, hk⟩ := fun k ↦ by
    induction k with
    | zero => exact fun _ ↦ Reachable.refl _
    | succ k ih => exact fun hk ↦ (ih (Nat.lt_of_succ_lt hk)).trans (Adj.reachable (Or.inl rfl))
  exact { preconnected := fun a b ↦ (hstep a.val a.isLt).symm.trans (hstep b.val b.isLt)
          nonempty := ⟨⟨0, NeZero.pos n⟩⟩ }

/-- Nontrivial witness for the Benjamini–Schramm metric and ball tree: the paths `(P₄, 1)` and
`(P₃, 1)` are both locally finite, have isomorphic `1`-balls and non-isomorphic `2`-balls, so their
local distance is `exp(-1)` (strictly between `0` and `1`), and `ballTree {(P₄, 1), (P₃, 1)}` is a
countable tree. -/
theorem exists_nontrivial_localDist_and_ballTree :
    ∃ c₁ c₂ : LocallyFiniteRootedClass,
      Dist.dist c₁ c₂ = Real.exp (-1) ∧
        (ballTree ({c₁.val, c₂.val} : Set RootedCountableClass)).IsTree ∧
        Countable (ballTreeVerts ({c₁.val, c₂.val} : Set RootedCountableClass)) := by
  let x₁ := RootedCountableGraph.ofCountable (pathGraphFin 4) pathGraphFin_connected 1
  let x₂ := RootedCountableGraph.ofCountable (pathGraphFin 3) pathGraphFin_connected 1
  let e₁ := RootedCountableGraph.ofCountablePointedIso (pathGraphFin 4) pathGraphFin_connected 1
  let e₂ := RootedCountableGraph.ofCountablePointedIso (pathGraphFin 3) pathGraphFin_connected 1
  let c₁ : LocallyFiniteRootedClass :=
    ⟨RootedCountableClass.mk x₁, e₁.toIso.isLocallyFinite_iff.mp (IsLocallyFinite.of_finite _)⟩
  let c₂ : LocallyFiniteRootedClass :=
    ⟨RootedCountableClass.mk x₂, e₂.toIso.isLocallyFinite_iff.mp (IsLocallyFinite.of_finite _)⟩
  have h1m : ∀ (n : ℕ) (hn : 3 ≤ n) (k : Fin 3),
      (⟨k.val, by omega⟩ : Fin n) ∈ (pathGraphFin n).closedBallSet ⟨1, by omega⟩ 1 :=
          fun n hn k ↦ by
    fin_cases k; exacts [(edist_eq_one_iff_adj.mpr (Or.inr rfl)).le, by simp,
      (edist_eq_one_iff_adj.mpr (Or.inl rfl)).le]
  have hlt3 : ∀ z : (pathGraphFin 4).closedBallSet 1 1, z.val.val < 3 := fun z ↦ by
    have hz : z.val ∈ ⋃ u ∈ (pathGraphFin 4).closedBallSet 1 0,
        insert u ((pathGraphFin 4).neighborSet u) :=
      closedBallSet_succ_eq_biUnion (pathGraphFin 4) 1 0 ▸ z.property
    have hmem : z.val ∈ insert 1 ((pathGraphFin 4).neighborSet 1) := by simpa using hz
    rcases Set.mem_insert_iff.mp hmem with h0 | (h | h) <;> [ (rw [h0]; decide); omega; omega ]
  have hball1 : c₁.val.ballClass 1 = c₂.val.ballClass 1 := by
    rw [RootedCountableClass.ballClass_mk, RootedCountableClass.ballClass_mk,
      RootedCountableClass.mk_eq_iff]
    let φ : PointedIso ((pathGraphFin 3).closedBallGraph 1 1) ((pathGraphFin 3).closedBallRoot 1 1)
        ((pathGraphFin 4).closedBallGraph 1 1) ((pathGraphFin 4).closedBallRoot 1 1) :=
      ⟨{ toEquiv := ⟨fun k ↦ ⟨⟨k.val.val, by omega⟩, h1m 4 (by omega) k.val⟩,
           fun z ↦ ⟨⟨z.val.val, hlt3 z⟩, h1m 3 le_rfl ⟨z.val.val, hlt3 z⟩⟩,
           fun _ ↦ Subtype.ext (Fin.ext rfl), fun _ ↦ Subtype.ext (Fin.ext rfl)⟩
         map_rel_iff' := fun {_ _} ↦ Iff.rfl }, Subtype.ext (Fin.ext rfl)⟩
    exact ⟨(x₁.closedBallPointedIso 1).trans (((e₁.symm.restrictClosedBall 1).trans φ.symm).trans
      ((e₂.restrictClosedBall 1).trans (x₂.closedBallPointedIso 1).symm))⟩
  have hball2 : c₁.val.ballClass 2 ≠ c₂.val.ballClass 2 := by
    intro hEq
    rw [RootedCountableClass.ballClass_mk, RootedCountableClass.ballClass_mk,
      RootedCountableClass.mk_eq_iff] at hEq
    obtain ⟨e⟩ := hEq
    let ψ := ((e₁.restrictClosedBall 2).trans ((x₁.closedBallPointedIso 2).symm.trans e)).trans
      ((x₂.closedBallPointedIso 2).trans (e₂.symm.restrictClosedBall 2))
    have h2m4 : ∀ i : Fin 4, i ∈ (pathGraphFin 4).closedBallSet 1 2 := fun i ↦ by
      fin_cases i; exacts [(edist_eq_one_iff_adj.mpr (Or.inr rfl)).le.trans (by decide), by simp,
        (edist_eq_one_iff_adj.mpr (Or.inl rfl)).le.trans (by decide),
        ((pathGraphFin 4).edist_triangle (u := 1) (v := 2) (w := 3)).trans (add_le_add
          (edist_eq_one_iff_adj.mpr (Or.inl rfl)).le (edist_eq_one_iff_adj.mpr (Or.inl rfl)).le)]
    have hcard := Fintype.card_le_of_injective (fun i : Fin 4 ↦ (ψ ⟨i, h2m4 i⟩).val)
      fun _ _ hij ↦ congrArg Subtype.val (ψ.toIso.injective (Subtype.ext hij))
    simp at hcard
  refine ⟨c₁, c₂, by change localDist c₁.val c₂.val = Real.exp (-1)
                     simpa using localDist_eq_exp_neg hball1 hball2,
    ballTree_isTree _ ⟨c₁.val, Set.mem_insert _ _⟩,
    ballTree_countable_of_locallyFinite fun c hc ↦ hc.elim (· ▸ c₁.property) (· ▸ c₂.property)⟩
end Witnesses
end SimpleGraph
