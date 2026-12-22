module

public import PaperLib.Combinatorics.SimpleGraph.OneComplex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Topology.MetricSpace.Defs

import Mathlib.Topology.MetricSpace.Basic

/-!
# Path Metric on the Topological 1-Complex of a Simple Graph

This module equips the topological 1-complex `SimpleGraph.OneComplex G` with its exact path
metric `SimpleGraph.oneComplexDist`, induced by giving every edge of `G` unit Euclidean length:

1. **Path metric and metric space**: `SimpleGraph.oneComplexDist`, exact evaluation on vertices,
   edges, and vertex-edge pairs, triangle inequality and separation when `G.Connected`, and the
   metric-space type copy `SimpleGraph.WithOneComplexDist`.
2. **Graph isomorphism functoriality and edge segments**: `SimpleGraph.Iso.mapOneComplex` acting
   by isometries on `G.OneComplex`, plus the clamped unit-speed `SimpleGraph.edgeSegment` map.
3. **Examples and sharpness**: concrete distances on `completeGraph (Fin 2)` and a separation
   failure on `(⊥ : SimpleGraph (Fin 2))` showing connectedness is essential.

## Main declarations

- `SimpleGraph.oneComplexDist`, `SimpleGraph.oneComplexDist_self`,
  `SimpleGraph.oneComplexDist_nonneg`, `SimpleGraph.oneComplexDist_comm`,
  `SimpleGraph.oneComplexDist_vertexMap`, `SimpleGraph.oneComplexDist_edgeMap`,
  `SimpleGraph.oneComplexDist_vertexMap_edgeMap`, `SimpleGraph.oneComplexDist_triangle`,
  `SimpleGraph.oneComplexDist_eq_zero_iff`.
- `SimpleGraph.WithOneComplexDist`, `SimpleGraph.metricSpaceWithOneComplexDist`,
  `SimpleGraph.instMetricSpaceWithOneComplexDist`, `SimpleGraph.WithOneComplexDist.dist_eq`.
- `SimpleGraph.Iso.mapOneComplex`, `SimpleGraph.Iso.oneComplexDist_mapOneComplex`,
  `SimpleGraph.edgeSegment`, `SimpleGraph.edgeSegment_symm`,
  `SimpleGraph.oneComplexDist_edgeSegment_le`.

## References

* Aischa Amrhein, *Characterizing Biautomatic Groups*, arXiv:2105.07509 (2021) (source licensed
  under CC BY 4.0).
-/

public section

namespace SimpleGraph

universe u v w

section PathMetric

variable {V : Type u}

private noncomputable def leftEndpt (G : SimpleGraph V) (x : G.OneComplex) : V :=
  match G.oneComplexEquiv x with
  | Sum.inl v => v
  | Sum.inr (e, _) => G.defaultOrientation.src e

private noncomputable def rightEndpt (G : SimpleGraph V) (x : G.OneComplex) : V :=
  match G.oneComplexEquiv x with
  | Sum.inl v => v
  | Sum.inr (e, _) => G.defaultOrientation.dst e

private noncomputable def leftOffset (G : SimpleGraph V) (x : G.OneComplex) : ℝ :=
  match G.oneComplexEquiv x with
  | Sum.inl _ => 0
  | Sum.inr (_, t) => (t.val : ℝ)

private noncomputable def rightOffset (G : SimpleGraph V) (x : G.OneComplex) : ℝ :=
  match G.oneComplexEquiv x with
  | Sum.inl _ => 0
  | Sum.inr (_, t) => 1 - (t.val : ℝ)

private lemma leftOffset_nonneg (G : SimpleGraph V) (x : G.OneComplex) :
    0 ≤ leftOffset G x := by
  unfold leftOffset
  cases G.oneComplexEquiv x with
  | inl _ => exact le_rfl
  | inr p => exact unitInterval.nonneg p.2.val

private lemma rightOffset_nonneg (G : SimpleGraph V) (x : G.OneComplex) :
    0 ≤ rightOffset G x := by
  unfold rightOffset
  cases G.oneComplexEquiv x with
  | inl _ => exact le_rfl
  | inr p => exact unitInterval.one_sub_nonneg p.2.val

@[simp] private lemma leftEndpt_vertexMap (G : SimpleGraph V) (v : V) :
    leftEndpt G (G.vertexMap v) = v := by
  simp [leftEndpt]

@[simp] private lemma rightEndpt_vertexMap (G : SimpleGraph V) (v : V) :
    rightEndpt G (G.vertexMap v) = v := by
  simp [rightEndpt]

@[simp] private lemma leftOffset_vertexMap (G : SimpleGraph V) (v : V) :
    leftOffset G (G.vertexMap v) = 0 := by
  simp [leftOffset]

@[simp] private lemma rightOffset_vertexMap (G : SimpleGraph V) (v : V) :
    rightOffset G (G.vertexMap v) = 0 := by
  simp [rightOffset]

private lemma leftEndpt_edgeMap_mem {G : SimpleGraph V} {e : G.edgeSet} {t : unitInterval}
    (ht : t ∈ Set.Ioo (0 : unitInterval) 1) :
    leftEndpt G (G.edgeMap e t) = G.defaultOrientation.src e := by
  simp [leftEndpt, G.oneComplexEquiv_edgeMap_of_mem_Ioo e ht]

private lemma rightEndpt_edgeMap_mem {G : SimpleGraph V} {e : G.edgeSet} {t : unitInterval}
    (ht : t ∈ Set.Ioo (0 : unitInterval) 1) :
    rightEndpt G (G.edgeMap e t) = G.defaultOrientation.dst e := by
  simp [rightEndpt, G.oneComplexEquiv_edgeMap_of_mem_Ioo e ht]

private lemma leftOffset_edgeMap_mem {G : SimpleGraph V} {e : G.edgeSet} {t : unitInterval}
    (ht : t ∈ Set.Ioo (0 : unitInterval) 1) :
    leftOffset G (G.edgeMap e t) = (t : ℝ) := by
  simp [leftOffset, G.oneComplexEquiv_edgeMap_of_mem_Ioo e ht]

private lemma rightOffset_edgeMap_mem {G : SimpleGraph V} {e : G.edgeSet} {t : unitInterval}
    (ht : t ∈ Set.Ioo (0 : unitInterval) 1) :
    rightOffset G (G.edgeMap e t) = 1 - (t : ℝ) := by
  simp [rightOffset, G.oneComplexEquiv_edgeMap_of_mem_Ioo e ht]

private noncomputable def crossDist (G : SimpleGraph V) (x y : G.OneComplex) : ℝ :=
  min
    (min (leftOffset G x + (G.dist (leftEndpt G x) (leftEndpt G y) : ℝ) + leftOffset G y)
         (leftOffset G x + (G.dist (leftEndpt G x) (rightEndpt G y) : ℝ) + rightOffset G y))
    (min (rightOffset G x + (G.dist (rightEndpt G x) (leftEndpt G y) : ℝ) + leftOffset G y)
         (rightOffset G x + (G.dist (rightEndpt G x) (rightEndpt G y) : ℝ) + rightOffset G y))

/-- Shortest-path distance on `G.OneComplex` when every edge of `G` has length `1`
(inheriting Mathlib's convention `G.dist u v = 0` when `u` and `v` are in different connected
components). -/
noncomputable def oneComplexDist (G : SimpleGraph V) (x y : G.OneComplex) : ℝ :=
  match G.oneComplexEquiv x, G.oneComplexEquiv y with
  | Sum.inr (e₁, t₁), Sum.inr (e₂, t₂) =>
    by classical exact if e₁ = e₂ then |(t₁.val : ℝ) - (t₂.val : ℝ)| else crossDist G x y
  | _, _ => crossDist G x y

private lemma oneComplexDist_eq (G : SimpleGraph V) (x y : G.OneComplex) :
    oneComplexDist G x y =
      match G.oneComplexEquiv x, G.oneComplexEquiv y with
      | Sum.inr (e₁, t₁), Sum.inr (e₂, t₂) =>
        by classical exact if e₁ = e₂ then |(t₁.val : ℝ) - (t₂.val : ℝ)| else crossDist G x y
      | _, _ => crossDist G x y := rfl

/-- Definitional characterization of `SimpleGraph.oneComplexDist` on vertices and open edges. -/
theorem oneComplexDist_def (G : SimpleGraph V) (x y : G.OneComplex) :
    oneComplexDist G x y =
      let d (z : G.OneComplex) : V × V × ℝ × ℝ :=
        match G.oneComplexEquiv z with
        | Sum.inl v => (v, v, 0, 0)
        | Sum.inr (e, t) =>
          (G.defaultOrientation.src e, G.defaultOrientation.dst e, (t.val : ℝ), 1 - (t.val : ℝ))
      let (ux, vx, ax, bx) := d x
      let (uy, vy, ay, by') := d y
      let cross : ℝ :=
        min (min (ax + (G.dist ux uy : ℝ) + ay) (ax + (G.dist ux vy : ℝ) + by'))
            (min (bx + (G.dist vx uy : ℝ) + ay) (bx + (G.dist vx vy : ℝ) + by'))
      match G.oneComplexEquiv x, G.oneComplexEquiv y with
      | Sum.inr (e₁, t₁), Sum.inr (e₂, t₂) =>
        by classical exact if e₁ = e₂ then |(t₁.val : ℝ) - (t₂.val : ℝ)| else cross
      | _, _ => cross := by
  unfold oneComplexDist crossDist leftEndpt rightEndpt leftOffset rightOffset
  dsimp only
  cases G.oneComplexEquiv x <;> cases G.oneComplexEquiv y <;> rfl

private lemma crossDist_nonneg (G : SimpleGraph V) (x y : G.OneComplex) :
    0 ≤ crossDist G x y := by
  unfold crossDist
  have h1 := leftOffset_nonneg G x
  have h2 := rightOffset_nonneg G x
  have h3 := leftOffset_nonneg G y
  have h4 := rightOffset_nonneg G y
  have hd : ∀ a b : V, (0 : ℝ) ≤ G.dist a b := fun a b ↦ Nat.cast_nonneg _
  refine le_min (le_min ?_ ?_) (le_min ?_ ?_) <;>
    linarith [hd (leftEndpt G x) (leftEndpt G y), hd (leftEndpt G x) (rightEndpt G y),
      hd (rightEndpt G x) (leftEndpt G y), hd (rightEndpt G x) (rightEndpt G y)]

private lemma crossDist_comm (G : SimpleGraph V) (x y : G.OneComplex) :
    crossDist G x y = crossDist G y x := by
  unfold crossDist
  have hLL : leftOffset G x + (G.dist (leftEndpt G x) (leftEndpt G y) : ℝ) + leftOffset G y =
      leftOffset G y + (G.dist (leftEndpt G y) (leftEndpt G x) : ℝ) + leftOffset G x := by
    rw [dist_comm]; ring
  have hLR : leftOffset G x + (G.dist (leftEndpt G x) (rightEndpt G y) : ℝ) + rightOffset G y =
      rightOffset G y + (G.dist (rightEndpt G y) (leftEndpt G x) : ℝ) + leftOffset G x := by
    rw [dist_comm]; ring
  have hRL : rightOffset G x + (G.dist (rightEndpt G x) (leftEndpt G y) : ℝ) + leftOffset G y =
      leftOffset G y + (G.dist (leftEndpt G y) (rightEndpt G x) : ℝ) + rightOffset G x := by
    rw [dist_comm]; ring
  have hRR : rightOffset G x + (G.dist (rightEndpt G x) (rightEndpt G y) : ℝ) + rightOffset G y =
      rightOffset G y + (G.dist (rightEndpt G y) (rightEndpt G x) : ℝ) + rightOffset G x := by
    rw [dist_comm]; ring
  rw [hLL, hLR, hRL, hRR]
  grind

/-- `SimpleGraph.oneComplexDist` is nonnegative everywhere. -/
theorem oneComplexDist_nonneg (G : SimpleGraph V) (x y : G.OneComplex) :
    0 ≤ oneComplexDist G x y := by
  rw [oneComplexDist_eq]
  cases G.oneComplexEquiv x with
  | inl _ => exact crossDist_nonneg G x y
  | inr p₁ =>
    cases G.oneComplexEquiv y with
    | inl _ => exact crossDist_nonneg G x y
    | inr p₂ =>
      rcases p₁ with ⟨e₁, t₁⟩
      rcases p₂ with ⟨e₂, t₂⟩
      dsimp only
      classical
      split_ifs
      · exact abs_nonneg _
      · exact crossDist_nonneg G x y

/-- `SimpleGraph.oneComplexDist` is symmetric for any simple graph `G`. -/
theorem oneComplexDist_comm (G : SimpleGraph V) (x y : G.OneComplex) :
    oneComplexDist G x y = oneComplexDist G y x := by
  rw [oneComplexDist_eq, oneComplexDist_eq]
  cases G.oneComplexEquiv x with
  | inl _ =>
    cases G.oneComplexEquiv y with
    | inl _ => exact crossDist_comm G x y
    | inr _ => exact crossDist_comm G x y
  | inr p₁ =>
    cases G.oneComplexEquiv y with
    | inl _ => exact crossDist_comm G x y
    | inr p₂ =>
      classical
      rcases eq_or_ne p₁.1 p₂.1 with h | h
      · simp [h, abs_sub_comm]
      · simp [h, h.symm, crossDist_comm]

/-- Self-distance under `SimpleGraph.oneComplexDist` vanishes. -/
@[simp] theorem oneComplexDist_self (G : SimpleGraph V) (x : G.OneComplex) :
    oneComplexDist G x x = 0 := by
  rw [oneComplexDist_eq]
  cases h : G.oneComplexEquiv x with
  | inl v =>
    have hL : leftEndpt G x = v := by simp [leftEndpt, h]
    have hLo : leftOffset G x = 0 := by simp [leftOffset, h]
    refine le_antisymm ?_ (crossDist_nonneg G x x)
    unfold crossDist
    refine min_le_of_left_le (min_le_of_left_le ?_)
    simp [hL, hLo]
  | inr p => simp

/-- On vertices, `SimpleGraph.oneComplexDist` equals the combinatorial graph distance `G.dist`. -/
@[simp] theorem oneComplexDist_vertexMap (G : SimpleGraph V) (u v : V) :
    oneComplexDist G (G.vertexMap u) (G.vertexMap v) = (G.dist u v : ℝ) := by
  simp [oneComplexDist_eq, crossDist]

private lemma dist_src_dst_eq_one (G : SimpleGraph V) (e : G.edgeSet) :
    G.dist (G.defaultOrientation.src e) (G.defaultOrientation.dst e) = 1 :=
  SimpleGraph.dist_eq_one_iff_adj.mpr (G.defaultOrientation.adj_src_dst e)

private lemma dist_dst_src_eq_one (G : SimpleGraph V) (e : G.edgeSet) :
    G.dist (G.defaultOrientation.dst e) (G.defaultOrientation.src e) = 1 :=
  G.dist_comm.trans (dist_src_dst_eq_one G e)

private lemma crossDist_vertexMap_edgeMap_mem {G : SimpleGraph V} (v : V) (e : G.edgeSet)
    {t : unitInterval} (ht : t ∈ Set.Ioo (0 : unitInterval) 1) :
    crossDist G (G.vertexMap v) (G.edgeMap e t) =
      min ((G.dist v (G.defaultOrientation.src e) : ℝ) + (t : ℝ))
        ((G.dist v (G.defaultOrientation.dst e) : ℝ) + (1 - (t : ℝ))) := by
  unfold crossDist
  simp [leftEndpt_edgeMap_mem ht, rightEndpt_edgeMap_mem ht,
    leftOffset_edgeMap_mem ht, rightOffset_edgeMap_mem ht]

/-- Distance between a vertex and any point on an edge `e`. -/
theorem oneComplexDist_vertexMap_edgeMap (G : SimpleGraph V) (v : V) (e : G.edgeSet)
    (t : unitInterval) :
    oneComplexDist G (G.vertexMap v) (G.edgeMap e t) =
      min ((G.dist v (G.defaultOrientation.src e) : ℝ) + (t : ℝ))
        ((G.dist v (G.defaultOrientation.dst e) : ℝ) + (1 - (t : ℝ))) := by
  by_cases h0 : t = 0
  · subst h0
    rw [G.edgeMap_zero, oneComplexDist_vertexMap, Set.Icc.coe_zero, add_zero, sub_zero]
    have htri : G.dist v (G.defaultOrientation.src e) ≤
        G.dist v (G.defaultOrientation.dst e) + 1 := by
      rcases em (G.Reachable v (G.defaultOrientation.dst e)) with hr | hnr
      · simpa [dist_dst_src_eq_one G e] using
          hr.dist_triangle_left (G.defaultOrientation.src e)
      · have hnr' : ¬ G.Reachable v (G.defaultOrientation.src e) := fun h ↦
          hnr (h.trans (Adj.reachable (G.defaultOrientation.adj_src_dst e)))
        simp [dist_eq_zero_of_not_reachable hnr']
    exact (min_eq_left (by exact_mod_cast htri)).symm
  · by_cases h1 : t = 1
    · subst h1
      rw [G.edgeMap_one, oneComplexDist_vertexMap, Set.Icc.coe_one, sub_self, add_zero]
      have htri : G.dist v (G.defaultOrientation.dst e) ≤
          G.dist v (G.defaultOrientation.src e) + 1 := by
        rcases em (G.Reachable v (G.defaultOrientation.src e)) with hr | hnr
        · simpa [dist_src_dst_eq_one G e] using
            hr.dist_triangle_left (G.defaultOrientation.dst e)
        · have hnr' : ¬ G.Reachable v (G.defaultOrientation.dst e) := fun h ↦
            hnr (h.trans (Adj.reachable (G.defaultOrientation.adj_src_dst e).symm))
          simp [dist_eq_zero_of_not_reachable hnr']
      exact (min_eq_right (by exact_mod_cast htri)).symm
    · have ht : t ∈ Set.Ioo (0 : unitInterval) 1 :=
        ⟨unitInterval.pos_iff_ne_zero.mpr h0, unitInterval.lt_one_iff_ne_one.mpr h1⟩
      rw [oneComplexDist_eq, G.oneComplexEquiv_vertexMap, G.oneComplexEquiv_edgeMap_of_mem_Ioo e ht]
      exact crossDist_vertexMap_edgeMap_mem v e ht

/-- Distance between two points on the same edge `e` equals the parameter difference. -/
@[simp] theorem oneComplexDist_edgeMap (G : SimpleGraph V) (e : G.edgeSet)
    (t₁ t₂ : unitInterval) :
    oneComplexDist G (G.edgeMap e t₁) (G.edgeMap e t₂) = |(t₁ : ℝ) - (t₂ : ℝ)| := by
  by_cases h10 : t₁ = 0
  · subst h10
    rw [G.edgeMap_zero, oneComplexDist_vertexMap_edgeMap, dist_self, Nat.cast_zero, zero_add,
      dist_src_dst_eq_one, Nat.cast_one, Set.Icc.coe_zero, zero_sub, abs_neg,
      abs_of_nonneg (unitInterval.nonneg t₂)]
    exact min_eq_left (by linarith [unitInterval.le_one t₂])
  · by_cases h11 : t₁ = 1
    · subst h11
      rw [G.edgeMap_one, oneComplexDist_vertexMap_edgeMap, dist_dst_src_eq_one, dist_self,
        Nat.cast_one, Nat.cast_zero, zero_add, Set.Icc.coe_one,
        abs_of_nonneg (unitInterval.one_sub_nonneg t₂)]
      exact min_eq_right (by linarith [unitInterval.nonneg t₂])
    · have ht₁ : t₁ ∈ Set.Ioo (0 : unitInterval) 1 :=
        ⟨unitInterval.pos_iff_ne_zero.mpr h10, unitInterval.lt_one_iff_ne_one.mpr h11⟩
      by_cases h20 : t₂ = 0
      · subst h20
        rw [oneComplexDist_comm, G.edgeMap_zero, oneComplexDist_vertexMap_edgeMap, dist_self,
          Nat.cast_zero, zero_add, dist_src_dst_eq_one, Nat.cast_one, Set.Icc.coe_zero,
          sub_zero, abs_of_nonneg (unitInterval.nonneg t₁)]
        exact min_eq_left (by linarith [unitInterval.le_one t₁])
      · by_cases h21 : t₂ = 1
        · subst h21
          rw [oneComplexDist_comm, G.edgeMap_one, oneComplexDist_vertexMap_edgeMap,
            dist_dst_src_eq_one, dist_self, Nat.cast_one, Nat.cast_zero, zero_add,
            Set.Icc.coe_one, abs_sub_comm, abs_of_nonneg (unitInterval.one_sub_nonneg t₁)]
          exact min_eq_right (by linarith [unitInterval.nonneg t₁])
        · have ht₂ : t₂ ∈ Set.Ioo (0 : unitInterval) 1 :=
            ⟨unitInterval.pos_iff_ne_zero.mpr h20, unitInterval.lt_one_iff_ne_one.mpr h21⟩
          rw [oneComplexDist_eq, G.oneComplexEquiv_edgeMap_of_mem_Ioo e ht₁,
            G.oneComplexEquiv_edgeMap_of_mem_Ioo e ht₂]
          simp

private lemma oneComplexDist_le_crossDist (G : SimpleGraph V) (x y : G.OneComplex) :
    oneComplexDist G x y ≤ crossDist G x y := by
  rw [oneComplexDist_eq]
  cases hx : G.oneComplexEquiv x with
  | inl _ => exact le_rfl
  | inr p₁ =>
    cases hy : G.oneComplexEquiv y with
    | inl _ => exact le_rfl
    | inr p₂ =>
      rcases p₁ with ⟨e₁, t₁⟩
      rcases p₂ with ⟨e₂, t₂⟩
      dsimp only
      classical
      split_ifs with he
      · subst he
        have hL : leftEndpt G x = G.defaultOrientation.src e₁ := by simp [leftEndpt, hx]
        have hR : rightEndpt G x = G.defaultOrientation.dst e₁ := by simp [rightEndpt, hx]
        have hLy : leftEndpt G y = G.defaultOrientation.src e₁ := by simp [leftEndpt, hy]
        have hRy : rightEndpt G y = G.defaultOrientation.dst e₁ := by simp [rightEndpt, hy]
        have hLo : leftOffset G x = (t₁.val : ℝ) := by simp [leftOffset, hx]
        have hRo : rightOffset G x = 1 - (t₁.val : ℝ) := by simp [rightOffset, hx]
        have hLoy : leftOffset G y = (t₂.val : ℝ) := by simp [leftOffset, hy]
        have hRoy : rightOffset G y = 1 - (t₂.val : ℝ) := by simp [rightOffset, hy]
        have ht10 : 0 ≤ (t₁.val : ℝ) := unitInterval.nonneg t₁.val
        have ht11 : (t₁.val : ℝ) ≤ 1 := unitInterval.le_one t₁.val
        have ht20 : 0 ≤ (t₂.val : ℝ) := unitInterval.nonneg t₂.val
        have ht21 : (t₂.val : ℝ) ≤ 1 := unitInterval.le_one t₂.val
        unfold crossDist
        rw [hL, hR, hLy, hRy, hLo, hRo, hLoy, hRoy, dist_self, dist_src_dst_eq_one,
          dist_dst_src_eq_one]
        simp only [Nat.cast_zero, Nat.cast_one, add_zero]
        refine le_min (le_min ?_ ?_) (le_min ?_ ?_) <;> rw [abs_le] <;> constructor <;> linarith
      · exact le_rfl

private lemma dist_left_right_le_offsets (G : SimpleGraph V) (y : G.OneComplex) :
    (G.dist (leftEndpt G y) (rightEndpt G y) : ℝ) ≤ leftOffset G y + rightOffset G y := by
  cases hy : G.oneComplexEquiv y with
  | inl v => simp [leftEndpt, rightEndpt, leftOffset, rightOffset, hy]
  | inr p =>
    simp [leftEndpt, rightEndpt, leftOffset, rightOffset, hy, dist_src_dst_eq_one]

private lemma dist_right_left_le_offsets (G : SimpleGraph V) (y : G.OneComplex) :
    (G.dist (rightEndpt G y) (leftEndpt G y) : ℝ) ≤ rightOffset G y + leftOffset G y := by
  rw [dist_comm, add_comm]
  exact dist_left_right_le_offsets G y

private lemma crossDist_le_add_four (G : SimpleGraph V) (hG : G.Connected) (x y z : G.OneComplex)
    (dx dz : ℝ) (ex ez : V)
    (hx : (dx = leftOffset G x ∧ ex = leftEndpt G x) ∨
          (dx = rightOffset G x ∧ ex = rightEndpt G x))
    (hz : (dz = leftOffset G z ∧ ez = leftEndpt G z) ∨
          (dz = rightOffset G z ∧ ez = rightEndpt G z))
    (dy₁ dy₂ : ℝ) (ey₁ ey₂ : V)
    (hy₁ : (dy₁ = leftOffset G y ∧ ey₁ = leftEndpt G y) ∨
           (dy₁ = rightOffset G y ∧ ey₁ = rightEndpt G y))
    (hy₂ : (dy₂ = leftOffset G y ∧ ey₂ = leftEndpt G y) ∨
           (dy₂ = rightOffset G y ∧ ey₂ = rightEndpt G y)) :
    crossDist G x z ≤
      (dx + (G.dist ex ey₁ : ℝ) + dy₁) + (dy₂ + (G.dist ey₂ ez : ℝ) + dz) := by
  have hxz : crossDist G x z ≤ dx + (G.dist ex ez : ℝ) + dz := by
    unfold crossDist
    rcases hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hz with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact min_le_of_left_le (min_le_left _ _)
    · exact min_le_of_left_le (min_le_right _ _)
    · exact min_le_of_right_le (min_le_left _ _)
    · exact min_le_of_right_le (min_le_right _ _)
  have hy_bridge : (G.dist ey₁ ey₂ : ℝ) ≤ dy₁ + dy₂ := by
    rcases hy₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hy₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [dist_self, Nat.cast_zero]; linarith [leftOffset_nonneg G y]
    · exact dist_left_right_le_offsets G y
    · exact dist_right_left_le_offsets G y
    · rw [dist_self, Nat.cast_zero]; linarith [rightOffset_nonneg G y]
  have htri1 : (G.dist ex ez : ℝ) ≤ (G.dist ex ey₁ : ℝ) + (G.dist ey₁ ez : ℝ) := by
    exact_mod_cast hG.dist_triangle (u := ex) (v := ey₁) (w := ez)
  have htri2 : (G.dist ey₁ ez : ℝ) ≤ (G.dist ey₁ ey₂ : ℝ) + (G.dist ey₂ ez : ℝ) := by
    exact_mod_cast hG.dist_triangle (u := ey₁) (v := ey₂) (w := ez)
  linarith

private lemma crossDist_triangle (G : SimpleGraph V) (hG : G.Connected) (x y z : G.OneComplex) :
    crossDist G x z ≤ crossDist G x y + crossDist G y z := by
  have step_yz : ∀ (dx : ℝ) (ex : V),
      ((dx = leftOffset G x ∧ ex = leftEndpt G x) ∨
       (dx = rightOffset G x ∧ ex = rightEndpt G x)) →
      ∀ (dy₁ : ℝ) (ey₁ : V),
      ((dy₁ = leftOffset G y ∧ ey₁ = leftEndpt G y) ∨
       (dy₁ = rightOffset G y ∧ ey₁ = rightEndpt G y)) →
      crossDist G x z ≤ (dx + (G.dist ex ey₁ : ℝ) + dy₁) + crossDist G y z := by
    intro dx ex hx dy₁ ey₁ hy₁
    have h1 : ∀ (dy₂ : ℝ) (ey₂ : V),
        ((dy₂ = leftOffset G y ∧ ey₂ = leftEndpt G y) ∨
         (dy₂ = rightOffset G y ∧ ey₂ = rightEndpt G y)) →
        ∀ (dz : ℝ) (ez : V),
        ((dz = leftOffset G z ∧ ez = leftEndpt G z) ∨
         (dz = rightOffset G z ∧ ez = rightEndpt G z)) →
        crossDist G x z ≤ (dx + (G.dist ex ey₁ : ℝ) + dy₁) + (dy₂ + (G.dist ey₂ ez : ℝ) + dz) :=
      fun dy₂ ey₂ hy₂ dz ez hz ↦
        crossDist_le_add_four G hG x y z dx dz ex ez hx hz dy₁ dy₂ ey₁ ey₂ hy₁ hy₂
    unfold crossDist
    refine le_add_of_sub_left_le (le_min (le_min ?_ ?_) (le_min ?_ ?_)) <;>
      simp only [sub_le_iff_le_add']
    · exact h1 _ _ (Or.inl ⟨rfl, rfl⟩) _ _ (Or.inl ⟨rfl, rfl⟩)
    · exact h1 _ _ (Or.inl ⟨rfl, rfl⟩) _ _ (Or.inr ⟨rfl, rfl⟩)
    · exact h1 _ _ (Or.inr ⟨rfl, rfl⟩) _ _ (Or.inl ⟨rfl, rfl⟩)
    · exact h1 _ _ (Or.inr ⟨rfl, rfl⟩) _ _ (Or.inr ⟨rfl, rfl⟩)
  rw [← sub_le_iff_le_add]
  unfold crossDist
  refine le_min (le_min ?_ ?_) (le_min ?_ ?_) <;> simp only [sub_le_iff_le_add]
  · simpa [crossDist] using step_yz _ _ (Or.inl ⟨rfl, rfl⟩) _ _ (Or.inl ⟨rfl, rfl⟩)
  · simpa [crossDist] using step_yz _ _ (Or.inl ⟨rfl, rfl⟩) _ _ (Or.inr ⟨rfl, rfl⟩)
  · simpa [crossDist] using step_yz _ _ (Or.inr ⟨rfl, rfl⟩) _ _ (Or.inl ⟨rfl, rfl⟩)
  · simpa [crossDist] using step_yz _ _ (Or.inr ⟨rfl, rfl⟩) _ _ (Or.inr ⟨rfl, rfl⟩)

private lemma crossDist_le_abs_add_crossDist {G : SimpleGraph V} {x y : G.OneComplex}
    {e : G.edgeSet} {t₁ t₂ : Set.Ioo (0 : unitInterval) 1}
    (hx : G.oneComplexEquiv x = Sum.inr (e, t₁))
    (hy : G.oneComplexEquiv y = Sum.inr (e, t₂)) (z : G.OneComplex) :
    crossDist G x z ≤ |(t₁.val : ℝ) - (t₂.val : ℝ)| + crossDist G y z := by
  have hLx : leftEndpt G x = leftEndpt G y := by simp [leftEndpt, hx, hy]
  have hRx : rightEndpt G x = rightEndpt G y := by simp [rightEndpt, hx, hy]
  have hLo : leftOffset G x ≤ |(t₁.val : ℝ) - (t₂.val : ℝ)| + leftOffset G y := by
    simp only [leftOffset, hx, hy]
    linarith [le_abs_self ((t₁.val : ℝ) - (t₂.val : ℝ))]
  have hRo : rightOffset G x ≤ |(t₁.val : ℝ) - (t₂.val : ℝ)| + rightOffset G y := by
    simp only [rightOffset, hx, hy]
    linarith [neg_le_abs ((t₁.val : ℝ) - (t₂.val : ℝ))]
  unfold crossDist
  rw [hLx, hRx]
  refine le_add_of_sub_left_le (le_min (le_min ?_ ?_) (le_min ?_ ?_))
  · calc min (min (leftOffset G x + ↑(G.dist (leftEndpt G y) (leftEndpt G z)) +
            leftOffset G z) _) _ - |(t₁.val : ℝ) - (t₂.val : ℝ)|
      _ ≤ (leftOffset G x + ↑(G.dist (leftEndpt G y) (leftEndpt G z)) + leftOffset G z) -
          |(t₁.val : ℝ) - (t₂.val : ℝ)| := sub_le_sub_right (min_le_of_left_le (min_le_left _ _)) _
      _ ≤ leftOffset G y + ↑(G.dist (leftEndpt G y) (leftEndpt G z)) + leftOffset G z := by
          linarith
  · calc min (min _ (leftOffset G x + ↑(G.dist (leftEndpt G y) (rightEndpt G z)) +
            rightOffset G z)) _ - |(t₁.val : ℝ) - (t₂.val : ℝ)|
      _ ≤ (leftOffset G x + ↑(G.dist (leftEndpt G y) (rightEndpt G z)) + rightOffset G z) -
          |(t₁.val : ℝ) - (t₂.val : ℝ)| := sub_le_sub_right (min_le_of_left_le (min_le_right _ _)) _
      _ ≤ leftOffset G y + ↑(G.dist (leftEndpt G y) (rightEndpt G z)) + rightOffset G z := by
          linarith
  · calc min _ (min (rightOffset G x + ↑(G.dist (rightEndpt G y) (leftEndpt G z)) +
            leftOffset G z) _) - |(t₁.val : ℝ) - (t₂.val : ℝ)|
      _ ≤ (rightOffset G x + ↑(G.dist (rightEndpt G y) (leftEndpt G z)) + leftOffset G z) -
          |(t₁.val : ℝ) - (t₂.val : ℝ)| := sub_le_sub_right (min_le_of_right_le (min_le_left _ _)) _
      _ ≤ rightOffset G y + ↑(G.dist (rightEndpt G y) (leftEndpt G z)) + leftOffset G z := by
          linarith
  · calc min _ (min _ (rightOffset G x + ↑(G.dist (rightEndpt G y) (rightEndpt G z)) +
            rightOffset G z)) - |(t₁.val : ℝ) - (t₂.val : ℝ)|
      _ ≤ (rightOffset G x + ↑(G.dist (rightEndpt G y) (rightEndpt G z)) + rightOffset G z) -
          |(t₁.val : ℝ) - (t₂.val : ℝ)| :=
              sub_le_sub_right (min_le_of_right_le (min_le_right _ _)) _
      _ ≤ rightOffset G y + ↑(G.dist (rightEndpt G y) (rightEndpt G z)) + rightOffset G z := by
          linarith

/-- Triangle inequality for `SimpleGraph.oneComplexDist` on any connected simple graph `G`. -/
theorem oneComplexDist_triangle (G : SimpleGraph V) (hG : G.Connected) (x y z : G.OneComplex) :
    oneComplexDist G x z ≤ oneComplexDist G x y + oneComplexDist G y z := by
  by_cases hxy : ∃ e t₁ t₂,
      G.oneComplexEquiv x = Sum.inr (e, t₁) ∧ G.oneComplexEquiv y = Sum.inr (e, t₂)
  · rcases hxy with ⟨e, t₁, t₂, hx, hy⟩
    have hxy_eq : oneComplexDist G x y = |(t₁.val : ℝ) - (t₂.val : ℝ)| := by
      simp [oneComplexDist_eq, hx, hy]
    by_cases hyz : ∃ e' t₂' t₃,
        G.oneComplexEquiv y = Sum.inr (e', t₂') ∧ G.oneComplexEquiv z = Sum.inr (e', t₃)
    · rcases hyz with ⟨e', t₂', t₃, hy', hz⟩
      rw [hy] at hy'
      injection hy' with heq
      injection heq with he he_t
      subst he he_t
      have hyz_eq : oneComplexDist G y z = |(t₂.val : ℝ) - (t₃.val : ℝ)| := by
        simp [oneComplexDist_eq, hy, hz]
      have hxz_eq : oneComplexDist G x z = |(t₁.val : ℝ) - (t₃.val : ℝ)| := by
        simp [oneComplexDist_eq, hx, hz]
      rw [hxy_eq, hyz_eq, hxz_eq]
      exact abs_sub_le (t₁.val : ℝ) (t₂.val : ℝ) (t₃.val : ℝ)
    · have hyz_eq : oneComplexDist G y z = crossDist G y z := by
        rw [oneComplexDist_eq, hy]
        cases hz : G.oneComplexEquiv z with
        | inl _ => rfl
        | inr p₃ =>
          rcases p₃ with ⟨e₃, t₃⟩
          dsimp only
          classical
          split_ifs with he
          · exact absurd ⟨e, t₂, t₃, hy, he ▸ hz⟩ hyz
          · rfl
      rw [hxy_eq, hyz_eq]
      exact (oneComplexDist_le_crossDist G x z).trans (crossDist_le_abs_add_crossDist hx hy z)
  · have hxy_eq : oneComplexDist G x y = crossDist G x y := by
      rw [oneComplexDist_eq]
      cases hx : G.oneComplexEquiv x with
      | inl _ => rfl
      | inr p₁ =>
        cases hy : G.oneComplexEquiv y with
        | inl _ => rfl
        | inr p₂ =>
          rcases p₁ with ⟨e₁, t₁⟩
          rcases p₂ with ⟨e₂, t₂⟩
          dsimp only
          classical
          split_ifs with he
          · exact absurd ⟨e₁, t₁, t₂, hx, he ▸ hy⟩ hxy
          · rfl
    by_cases hyz : ∃ e t₂ t₃,
        G.oneComplexEquiv y = Sum.inr (e, t₂) ∧ G.oneComplexEquiv z = Sum.inr (e, t₃)
    · rcases hyz with ⟨e, t₂, t₃, hy, hz⟩
      have hyz_eq : oneComplexDist G y z = |(t₂.val : ℝ) - (t₃.val : ℝ)| := by
        simp [oneComplexDist_eq, hy, hz]
      rw [hxy_eq, hyz_eq, crossDist_comm G x y, add_comm, abs_sub_comm]
      calc oneComplexDist G x z ≤ crossDist G x z := oneComplexDist_le_crossDist G x z
        _ = crossDist G z x := crossDist_comm G x z
        _ ≤ |(t₃.val : ℝ) - (t₂.val : ℝ)| + crossDist G y x :=
            crossDist_le_abs_add_crossDist hz hy x
    · have hyz_eq : oneComplexDist G y z = crossDist G y z := by
        rw [oneComplexDist_eq]
        cases hy : G.oneComplexEquiv y with
        | inl _ => rfl
        | inr p₂ =>
          cases hz : G.oneComplexEquiv z with
          | inl _ => rfl
          | inr p₃ =>
            rcases p₂ with ⟨e₂, t₂⟩
            rcases p₃ with ⟨e₃, t₃⟩
            dsimp only
            classical
            split_ifs with he
            · exact absurd ⟨e₂, t₂, t₃, hy, he ▸ hz⟩ hyz
            · rfl
      rw [hxy_eq, hyz_eq]
      exact (oneComplexDist_le_crossDist G x z).trans (crossDist_triangle G hG x y z)

private lemma eq_vertexMap_of_leftOffset_eq_zero {G : SimpleGraph V} {x : G.OneComplex}
    (hx : leftOffset G x = 0) : x = G.vertexMap (leftEndpt G x) := by
  unfold leftOffset leftEndpt at *
  cases heq : G.oneComplexEquiv x with
  | inl v => exact G.oneComplexEquiv.injective (by simp [heq])
  | inr p =>
    simp only [heq] at hx
    exact absurd hx (ne_of_gt (unitInterval.coe_pos.mpr p.2.property.1))

private lemma eq_vertexMap_of_rightOffset_eq_zero {G : SimpleGraph V} {x : G.OneComplex}
    (hx : rightOffset G x = 0) : x = G.vertexMap (rightEndpt G x) := by
  unfold rightOffset rightEndpt at *
  cases heq : G.oneComplexEquiv x with
  | inl v => exact G.oneComplexEquiv.injective (by simp [heq])
  | inr p =>
    simp only [heq] at hx
    have h1 : (p.2.val : ℝ) = 1 := by linarith
    exact absurd h1 (unitInterval.coe_lt_one.mpr p.2.property.2).ne

private lemma eq_of_crossDist_eq_zero {G : SimpleGraph V} (hG : G.Connected) {x y : G.OneComplex}
    (h : crossDist G x y = 0) : x = y := by
  have hd_nonneg : ∀ a b : V, (0 : ℝ) ≤ G.dist a b := fun a b ↦ Nat.cast_nonneg _
  have h0 : ∀ (dx dy : ℝ) (ex ey : V),
      0 ≤ dx → 0 ≤ dy → dx + (G.dist ex ey : ℝ) + dy = 0 →
      dx = 0 ∧ ex = ey ∧ dy = 0 := fun dx dy ex ey hdx hdy hsum ↦ by
    have hdist0 : (G.dist ex ey : ℝ) = 0 := by linarith [hd_nonneg ex ey]
    have hdx0 : dx = 0 := by linarith [hd_nonneg ex ey]
    have hdy0 : dy = 0 := by linarith [hd_nonneg ex ey]
    exact ⟨hdx0, hG.dist_eq_zero_iff.mp (Nat.cast_eq_zero.mp hdist0), hdy0⟩
  unfold crossDist at h
  rcases min_eq_iff.mp h with ⟨hL, _⟩ | ⟨hR, _⟩
  · rcases min_eq_iff.mp hL with ⟨hLL, _⟩ | ⟨hLR, _⟩
    · obtain ⟨hx0, heq, hy0⟩ := h0 _ _ _ _ (leftOffset_nonneg G x) (leftOffset_nonneg G y) hLL
      rw [eq_vertexMap_of_leftOffset_eq_zero hx0, eq_vertexMap_of_leftOffset_eq_zero hy0, heq]
    · obtain ⟨hx0, heq, hy0⟩ := h0 _ _ _ _ (leftOffset_nonneg G x) (rightOffset_nonneg G y) hLR
      rw [eq_vertexMap_of_leftOffset_eq_zero hx0, eq_vertexMap_of_rightOffset_eq_zero hy0, heq]
  · rcases min_eq_iff.mp hR with ⟨hRL, _⟩ | ⟨hRR, _⟩
    · obtain ⟨hx0, heq, hy0⟩ := h0 _ _ _ _ (rightOffset_nonneg G x) (leftOffset_nonneg G y) hRL
      rw [eq_vertexMap_of_rightOffset_eq_zero hx0, eq_vertexMap_of_leftOffset_eq_zero hy0, heq]
    · obtain ⟨hx0, heq, hy0⟩ := h0 _ _ _ _ (rightOffset_nonneg G x) (rightOffset_nonneg G y) hRR
      rw [eq_vertexMap_of_rightOffset_eq_zero hx0, eq_vertexMap_of_rightOffset_eq_zero hy0, heq]

/-- Separation of points under `SimpleGraph.oneComplexDist` when `G` is connected. -/
theorem oneComplexDist_eq_zero_iff {G : SimpleGraph V} (hG : G.Connected) {x y : G.OneComplex} :
    oneComplexDist G x y = 0 ↔ x = y := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ oneComplexDist_self G x⟩
  rw [oneComplexDist_eq] at h
  cases hx : G.oneComplexEquiv x with
  | inl _ => exact eq_of_crossDist_eq_zero hG (by simpa [hx] using h)
  | inr p₁ =>
    cases hy : G.oneComplexEquiv y with
    | inl _ => exact eq_of_crossDist_eq_zero hG (by simpa [hx, hy] using h)
    | inr p₂ =>
      rcases p₁ with ⟨e₁, t₁⟩
      rcases p₂ with ⟨e₂, t₂⟩
      rw [hx, hy] at h
      dsimp only at h
      classical
      split_ifs at h with he
      · subst he
        have ht : t₁ = t₂ := Subtype.ext (Subtype.ext (sub_eq_zero.mp (abs_eq_zero.mp h)))
        exact G.oneComplexEquiv.injective (by rw [hx, hy, ht])
      · exact eq_of_crossDist_eq_zero hG h

end PathMetric

section MetricWrapper

variable {V : Type u}

/-- Type copy of `G.OneComplex` endowed with the path metric `SimpleGraph.oneComplexDist G`. -/
@[ext] structure WithOneComplexDist (G : SimpleGraph V) where
  /-- Wraps a point of `G.OneComplex` in `SimpleGraph.WithOneComplexDist G`. -/
  ofOneComplex ::
  /-- Extracts the underlying point of `G.OneComplex`. -/
  toOneComplex : G.OneComplex

/-- Unwrapping `ofOneComplex x` recovers `x`. -/
@[simp] lemma WithOneComplexDist.toOneComplex_ofOneComplex {G : SimpleGraph V} (x : G.OneComplex) :
    (WithOneComplexDist.ofOneComplex (G := G) x).toOneComplex = x := rfl

/-- Re-wrapping `x.toOneComplex` recovers `x`. -/
@[simp] lemma WithOneComplexDist.ofOneComplex_toOneComplex {G : SimpleGraph V}
    (x : WithOneComplexDist G) : WithOneComplexDist.ofOneComplex x.toOneComplex = x := rfl

/-- Inhabited instance on `SimpleGraph.WithOneComplexDist G` inherited from `[Inhabited V]`. -/
noncomputable instance instInhabitedWithOneComplexDist (G : SimpleGraph V) [Inhabited V] :
    Inhabited (WithOneComplexDist G) :=
  ⟨.ofOneComplex (G.vertexMap default)⟩

/-- Explicit `MetricSpace` structure on `SimpleGraph.WithOneComplexDist G` for connected `G`. -/
@[expose, instance_reducible]
noncomputable def metricSpaceWithOneComplexDist {G : SimpleGraph V} (hG : G.Connected) :
    MetricSpace (WithOneComplexDist G) where
  dist x y := oneComplexDist G x.toOneComplex y.toOneComplex
  dist_self x := oneComplexDist_self G x.toOneComplex
  dist_comm x y := oneComplexDist_comm G x.toOneComplex y.toOneComplex
  dist_triangle x y z := oneComplexDist_triangle G hG x.toOneComplex y.toOneComplex z.toOneComplex
  eq_of_dist_eq_zero {x y} h :=
    WithOneComplexDist.ext ((oneComplexDist_eq_zero_iff hG).mp h)

/-- `MetricSpace` instance on `SimpleGraph.WithOneComplexDist G` under `[Fact G.Connected]`. -/
noncomputable instance instMetricSpaceWithOneComplexDist (G : SimpleGraph V)
    [hG : Fact G.Connected] : MetricSpace (WithOneComplexDist G) :=
  metricSpaceWithOneComplexDist hG.out

/-- Distance in `SimpleGraph.WithOneComplexDist G` equals `SimpleGraph.oneComplexDist G`. -/
@[simp] theorem WithOneComplexDist.dist_eq {G : SimpleGraph V}
    (x y : WithOneComplexDist G) [hG : Fact G.Connected] :
    Dist.dist x y = oneComplexDist G x.toOneComplex y.toOneComplex := rfl

end MetricWrapper

section IsoAndSegment

variable {V : Type u} {W : Type v} {Z : Type w}

private noncomputable def isoEdgeParam {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) (e : G.edgeSet) (t : unitInterval) : unitInterval := by
  classical
  exact if H.defaultOrientation.src (φ.mapEdgeSet e) = φ (G.defaultOrientation.src e)
    then t else unitInterval.symm t

private lemma isoEdgeParam_zero {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) (e : G.edgeSet) :
    H.edgeMap (φ.mapEdgeSet e) (isoEdgeParam φ e 0) =
      H.vertexMap (φ (G.defaultOrientation.src e)) := by
  classical
  unfold isoEdgeParam
  split_ifs with h
  · rw [H.edgeMap_zero, h]
  · rw [unitInterval.symm_zero, H.edgeMap_one]
    have hmem : φ (G.defaultOrientation.src e) ∈ (φ.mapEdgeSet e).val := by
      change φ (G.defaultOrientation.src e) ∈ Sym2.map φ e.val
      exact Sym2.mem_map.mpr ⟨G.defaultOrientation.src e, G.defaultOrientation.src_mem e, rfl⟩
    rw [(H.defaultOrientation.mem_iff.mp hmem).resolve_left (Ne.symm h)]

private lemma isoEdgeParam_one {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) (e : G.edgeSet) :
    H.edgeMap (φ.mapEdgeSet e) (isoEdgeParam φ e 1) =
      H.vertexMap (φ (G.defaultOrientation.dst e)) := by
  classical
  unfold isoEdgeParam
  split_ifs with h
  · rw [H.edgeMap_one]
    have hmem : φ (G.defaultOrientation.dst e) ∈ (φ.mapEdgeSet e).val := by
      change φ (G.defaultOrientation.dst e) ∈ Sym2.map φ e.val
      exact Sym2.mem_map.mpr ⟨G.defaultOrientation.dst e, G.defaultOrientation.dst_mem e, rfl⟩
    have hne : φ (G.defaultOrientation.dst e) ≠ H.defaultOrientation.src (φ.mapEdgeSet e) := by
      rw [h]; exact φ.injective.ne (G.defaultOrientation.src_ne_dst e).symm
    rw [(H.defaultOrientation.mem_iff.mp hmem).resolve_left hne]
  · rw [unitInterval.symm_one, H.edgeMap_zero]
    have hmem : φ (G.defaultOrientation.dst e) ∈ (φ.mapEdgeSet e).val := by
      change φ (G.defaultOrientation.dst e) ∈ Sym2.map φ e.val
      exact Sym2.mem_map.mpr ⟨G.defaultOrientation.dst e, G.defaultOrientation.dst_mem e, rfl⟩
    have hsrc : φ (G.defaultOrientation.src e) = H.defaultOrientation.dst (φ.mapEdgeSet e) := by
      have hm : φ (G.defaultOrientation.src e) ∈ (φ.mapEdgeSet e).val := by
        change φ (G.defaultOrientation.src e) ∈ Sym2.map φ e.val
        exact Sym2.mem_map.mpr ⟨G.defaultOrientation.src e, G.defaultOrientation.src_mem e, rfl⟩
      exact (H.defaultOrientation.mem_iff.mp hm).resolve_left (Ne.symm h)
    have hne : φ (G.defaultOrientation.dst e) ≠ H.defaultOrientation.dst (φ.mapEdgeSet e) := by
      rw [← hsrc]; exact φ.injective.ne (G.defaultOrientation.src_ne_dst e).symm
    rw [(H.defaultOrientation.mem_iff.mp hmem).resolve_right hne]

/-- Bijection between topological 1-complexes induced by a graph isomorphism `φ : G ≃g H`. -/
noncomputable def Iso.mapOneComplex {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H) :
    G.OneComplex → H.OneComplex :=
  G.descend (fun v ↦ H.vertexMap (φ v))
    (fun e t ↦ H.edgeMap (φ.mapEdgeSet e) (isoEdgeParam φ e t))
    (isoEdgeParam_zero φ) (isoEdgeParam_one φ)

/-- Image of a vertex under `SimpleGraph.Iso.mapOneComplex`. -/
@[simp] theorem Iso.mapOneComplex_vertexMap {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) (v : V) :
    φ.mapOneComplex (G.vertexMap v) = H.vertexMap (φ v) :=
  G.descend_vertexMap _ _ _ _ v

/-- Image of an edge point under `SimpleGraph.Iso.mapOneComplex`. -/
theorem Iso.mapOneComplex_edgeMap {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) (e : G.edgeSet) (t : unitInterval) :
    φ.mapOneComplex (G.edgeMap e t) =
      H.edgeMap (φ.mapEdgeSet e)
        (by
          classical
          exact if H.defaultOrientation.src (φ.mapEdgeSet e) =
              φ (G.defaultOrientation.src e)
            then t else unitInterval.symm t) :=
  G.descend_edgeMap _ _ _ _ e t

/-- Functoriality on the identity graph isomorphism. -/
@[simp] theorem Iso.mapOneComplex_refl (G : SimpleGraph V) (x : G.OneComplex) :
    (Iso.refl : G ≃g G).mapOneComplex x = x := by
  induction x using G.oneComplex_ind with
  | hv v => simp
  | he e t _ =>
    rw [Iso.mapOneComplex_edgeMap]
    have hmap : (Iso.refl : G ≃g G).mapEdgeSet e = e := by
      ext1; change Sym2.map id e.val = e.val; simp
    have hrefl : (Iso.refl : G ≃g G) (G.defaultOrientation.src e) = G.defaultOrientation.src e :=
      rfl
    simp only [hmap, hrefl, ↓reduceIte]

private lemma mapEdgeSet_comp {G : SimpleGraph V} {H : SimpleGraph W} {K : SimpleGraph Z}
    (ψ : H ≃g K) (φ : G ≃g H) (e : G.edgeSet) :
    (ψ.comp φ).mapEdgeSet e = ψ.mapEdgeSet (φ.mapEdgeSet e) := by
  ext1
  change Sym2.map (ψ ∘ φ) e.val = Sym2.map ψ (Sym2.map φ e.val)
  rw [Sym2.map_map]

/-- Functoriality of `SimpleGraph.Iso.mapOneComplex` under isomorphism composition. -/
@[simp] theorem Iso.mapOneComplex_comp {G : SimpleGraph V} {H : SimpleGraph W} {K : SimpleGraph Z}
    (ψ : H ≃g K) (φ : G ≃g H) (x : G.OneComplex) :
    (ψ.comp φ).mapOneComplex x = ψ.mapOneComplex (φ.mapOneComplex x) := by
  induction x using G.oneComplex_ind with
  | hv v => simp
  | he e t _ =>
    rw [Iso.mapOneComplex_edgeMap, Iso.mapOneComplex_edgeMap, Iso.mapOneComplex_edgeMap,
      mapEdgeSet_comp]
    classical
    have hcomp (v : V) : (ψ.comp φ) v = ψ (φ v) := rfl
    by_cases h1 : H.defaultOrientation.src (φ.mapEdgeSet e) = φ (G.defaultOrientation.src e)
    · by_cases h2 : K.defaultOrientation.src (ψ.mapEdgeSet (φ.mapEdgeSet e)) =
          ψ (H.defaultOrientation.src (φ.mapEdgeSet e))
      · have h3 : K.defaultOrientation.src (ψ.mapEdgeSet (φ.mapEdgeSet e)) =
            (ψ.comp φ) (G.defaultOrientation.src e) := by
          rw [h2, h1, hcomp]
        split_ifs
        rfl
      · have h3 : K.defaultOrientation.src (ψ.mapEdgeSet (φ.mapEdgeSet e)) ≠
            (ψ.comp φ) (G.defaultOrientation.src e) := by
          rw [hcomp, ← h1]; exact h2
        split_ifs <;> first | contradiction | rfl
    · have hsrc_H : φ (G.defaultOrientation.src e) = H.defaultOrientation.dst (φ.mapEdgeSet e) := by
        have hm : φ (G.defaultOrientation.src e) ∈ (φ.mapEdgeSet e).val := by
          change φ (G.defaultOrientation.src e) ∈ Sym2.map φ e.val
          exact Sym2.mem_map.mpr ⟨G.defaultOrientation.src e, G.defaultOrientation.src_mem e, rfl⟩
        exact (H.defaultOrientation.mem_iff.mp hm).resolve_left (Ne.symm h1)
      have hdst_K : ∀ a, a ∈ (ψ.mapEdgeSet (φ.mapEdgeSet e)).val →
          a = K.defaultOrientation.src (ψ.mapEdgeSet (φ.mapEdgeSet e)) ∨
          a = K.defaultOrientation.dst (ψ.mapEdgeSet (φ.mapEdgeSet e)) := fun a ha ↦
        K.defaultOrientation.mem_iff.mp ha
      by_cases h2 : K.defaultOrientation.src (ψ.mapEdgeSet (φ.mapEdgeSet e)) =
          ψ (H.defaultOrientation.src (φ.mapEdgeSet e))
      · have h3 : K.defaultOrientation.src (ψ.mapEdgeSet (φ.mapEdgeSet e)) ≠
            (ψ.comp φ) (G.defaultOrientation.src e) := by
          rw [h2, hcomp]; exact ψ.injective.ne h1
        split_ifs <;> first | contradiction | rfl
      · have hmem1 : ψ (H.defaultOrientation.src (φ.mapEdgeSet e)) ∈
            (ψ.mapEdgeSet (φ.mapEdgeSet e)).val := by
          change ψ (H.defaultOrientation.src (φ.mapEdgeSet e)) ∈
            Sym2.map ψ (φ.mapEdgeSet e).val
          exact Sym2.mem_map.mpr
            ⟨H.defaultOrientation.src (φ.mapEdgeSet e), H.defaultOrientation.src_mem _, rfl⟩
        have hmem2 : ψ (H.defaultOrientation.dst (φ.mapEdgeSet e)) ∈
            (ψ.mapEdgeSet (φ.mapEdgeSet e)).val := by
          change ψ (H.defaultOrientation.dst (φ.mapEdgeSet e)) ∈
            Sym2.map ψ (φ.mapEdgeSet e).val
          exact Sym2.mem_map.mpr
            ⟨H.defaultOrientation.dst (φ.mapEdgeSet e), H.defaultOrientation.dst_mem _, rfl⟩
        have hKdst : K.defaultOrientation.dst (ψ.mapEdgeSet (φ.mapEdgeSet e)) =
            ψ (H.defaultOrientation.src (φ.mapEdgeSet e)) :=
          ((hdst_K _ hmem1).resolve_left (Ne.symm h2)).symm
        have hKsrc : K.defaultOrientation.src (ψ.mapEdgeSet (φ.mapEdgeSet e)) =
            ψ (H.defaultOrientation.dst (φ.mapEdgeSet e)) := by
          refine ((hdst_K _ hmem2).resolve_right ?_).symm
          rw [hKdst]
          exact ψ.injective.ne (H.defaultOrientation.src_ne_dst _).symm
        have h3 : K.defaultOrientation.src (ψ.mapEdgeSet (φ.mapEdgeSet e)) =
            (ψ.comp φ) (G.defaultOrientation.src e) := by
          rw [hKsrc, hcomp, hsrc_H]
        split_ifs
        rw [unitInterval.symm_symm]

/-- Inverse of `SimpleGraph.Iso.mapOneComplex φ` is `φ.symm.mapOneComplex`. -/
@[simp] theorem Iso.mapOneComplex_symm {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) (y : H.OneComplex) :
    φ.mapOneComplex (φ.symm.mapOneComplex y) = y := by
  rw [← Iso.mapOneComplex_comp]
  have hcomp : φ.comp φ.symm = Iso.refl := by ext x; simp
  rw [hcomp, Iso.mapOneComplex_refl]

private lemma isoEdgeParam_mem_Ioo {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) (e : G.edgeSet) {t : unitInterval} (ht : t ∈ Set.Ioo (0 : unitInterval) 1) :
    isoEdgeParam φ e t ∈ Set.Ioo (0 : unitInterval) 1 := by
  classical
  unfold isoEdgeParam
  split_ifs
  · exact ht
  · exact ⟨unitInterval.symm_one ▸ unitInterval.symm_lt_symm.mpr ht.2,
      unitInterval.symm_zero ▸ unitInterval.symm_lt_symm.mpr ht.1⟩

private lemma oneComplexEquiv_mapOneComplex_inr {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) {x : G.OneComplex} {e : G.edgeSet} {t : Set.Ioo (0 : unitInterval) 1}
    (hx : G.oneComplexEquiv x = Sum.inr (e, t)) :
    H.oneComplexEquiv (φ.mapOneComplex x) =
      Sum.inr (φ.mapEdgeSet e, ⟨isoEdgeParam φ e t.val, isoEdgeParam_mem_Ioo φ e t.property⟩) := by
  have hx' : x = G.edgeMap e t.val := G.oneComplexEquiv.injective (by simpa using hx)
  subst hx'
  change H.oneComplexEquiv (H.edgeMap (φ.mapEdgeSet e) (isoEdgeParam φ e t.val)) = _
  exact H.oneComplexEquiv_edgeMap_of_mem_Ioo _ (isoEdgeParam_mem_Ioo φ e t.property)

private lemma crossDist_mapOneComplex {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) (x y : G.OneComplex) :
    crossDist H (φ.mapOneComplex x) (φ.mapOneComplex y) = crossDist G x y := by
  have hpair : ∀ z : G.OneComplex,
      ((leftEndpt H (φ.mapOneComplex z) = φ (leftEndpt G z) ∧
        leftOffset H (φ.mapOneComplex z) = leftOffset G z ∧
        rightEndpt H (φ.mapOneComplex z) = φ (rightEndpt G z) ∧
        rightOffset H (φ.mapOneComplex z) = rightOffset G z) ∨
       (leftEndpt H (φ.mapOneComplex z) = φ (rightEndpt G z) ∧
        leftOffset H (φ.mapOneComplex z) = rightOffset G z ∧
        rightEndpt H (φ.mapOneComplex z) = φ (leftEndpt G z) ∧
        rightOffset H (φ.mapOneComplex z) = leftOffset G z)) := by
    intro z
    cases hz : G.oneComplexEquiv z with
    | inl v =>
      have hz' : z = G.vertexMap v := G.oneComplexEquiv.injective (by simpa using hz)
      subst hz'
      left
      simp [leftEndpt, rightEndpt, leftOffset, rightOffset]
    | inr p =>
      have hmap := oneComplexEquiv_mapOneComplex_inr φ hz
      classical
      by_cases hdir : H.defaultOrientation.src (φ.mapEdgeSet p.1) =
          φ (G.defaultOrientation.src p.1)
      · left
        have hdst : H.defaultOrientation.dst (φ.mapEdgeSet p.1) =
            φ (G.defaultOrientation.dst p.1) := by
          have hm : φ (G.defaultOrientation.dst p.1) ∈ (φ.mapEdgeSet p.1).val := by
            change φ (G.defaultOrientation.dst p.1) ∈ Sym2.map φ p.1.val
            exact Sym2.mem_map.mpr
              ⟨G.defaultOrientation.dst p.1, G.defaultOrientation.dst_mem _, rfl⟩
          have hne : φ (G.defaultOrientation.dst p.1) ≠
              H.defaultOrientation.src (φ.mapEdgeSet p.1) := by
            rw [hdir]; exact φ.injective.ne (G.defaultOrientation.src_ne_dst _).symm
          exact ((H.defaultOrientation.mem_iff.mp hm).resolve_left hne).symm
        refine ⟨?_, ?_, ?_, ?_⟩
        · simp only [leftEndpt, hz, hmap, hdir]
        · simp only [leftOffset, hz, hmap, isoEdgeParam, hdir, ↓reduceIte]
        · simp only [rightEndpt, hz, hmap, hdst]
        · simp only [rightOffset, hz, hmap, isoEdgeParam, hdir, ↓reduceIte]
      · right
        have hdst : H.defaultOrientation.dst (φ.mapEdgeSet p.1) =
            φ (G.defaultOrientation.src p.1) := by
          have hm : φ (G.defaultOrientation.src p.1) ∈ (φ.mapEdgeSet p.1).val := by
            change φ (G.defaultOrientation.src p.1) ∈ Sym2.map φ p.1.val
            exact Sym2.mem_map.mpr
              ⟨G.defaultOrientation.src p.1, G.defaultOrientation.src_mem _, rfl⟩
          exact ((H.defaultOrientation.mem_iff.mp hm).resolve_left (Ne.symm hdir)).symm
        have hsrc : H.defaultOrientation.src (φ.mapEdgeSet p.1) =
            φ (G.defaultOrientation.dst p.1) := by
          have hm : φ (G.defaultOrientation.dst p.1) ∈ (φ.mapEdgeSet p.1).val := by
            change φ (G.defaultOrientation.dst p.1) ∈ Sym2.map φ p.1.val
            exact Sym2.mem_map.mpr
              ⟨G.defaultOrientation.dst p.1, G.defaultOrientation.dst_mem _, rfl⟩
          have hne : φ (G.defaultOrientation.dst p.1) ≠
              H.defaultOrientation.dst (φ.mapEdgeSet p.1) := by
            rw [hdst]; exact φ.injective.ne (G.defaultOrientation.src_ne_dst _).symm
          exact ((H.defaultOrientation.mem_iff.mp hm).resolve_right hne).symm
        refine ⟨?_, ?_, ?_, ?_⟩
        · simp only [leftEndpt, rightEndpt, hz, hmap, hsrc]
        · simp only [leftOffset, rightOffset, hz, hmap, isoEdgeParam, hdir, ↓reduceIte,
            unitInterval.coe_symm_eq]
        · simp only [rightEndpt, leftEndpt, hz, hmap, hdst]
        · simp only [rightOffset, leftOffset, hz, hmap, isoEdgeParam, hdir, ↓reduceIte,
            unitInterval.coe_symm_eq, sub_sub_cancel]
  unfold crossDist
  rcases hpair x with ⟨hx1, hx2, hx3, hx4⟩ | ⟨hx1, hx2, hx3, hx4⟩ <;>
    rcases hpair y with ⟨hy1, hy2, hy3, hy4⟩ | ⟨hy1, hy2, hy3, hy4⟩ <;>
    simp only [hx1, hx2, hx3, hx4, hy1, hy2, hy3, hy4, φ.dist_eq]
  all_goals grind

/-- Every graph isomorphism `φ : G ≃g H` induces an isometry on `oneComplexDist`. -/
theorem Iso.oneComplexDist_mapOneComplex {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) (x y : G.OneComplex) :
    oneComplexDist H (φ.mapOneComplex x) (φ.mapOneComplex y) = oneComplexDist G x y := by
  rw [oneComplexDist_eq, oneComplexDist_eq]
  cases hx : G.oneComplexEquiv x with
  | inl u =>
    have hx' : x = G.vertexMap u := G.oneComplexEquiv.injective (by simpa using hx)
    have hmx : H.oneComplexEquiv (φ.mapOneComplex x) = Sum.inl (φ u) := by simp [hx']
    simpa [hx, hmx] using crossDist_mapOneComplex φ x y
  | inr p₁ =>
    have hmx := oneComplexEquiv_mapOneComplex_inr φ hx
    cases hy : G.oneComplexEquiv y with
    | inl v =>
      have hy' : y = G.vertexMap v := G.oneComplexEquiv.injective (by simpa using hy)
      have hmy : H.oneComplexEquiv (φ.mapOneComplex y) = Sum.inl (φ v) := by simp [hy']
      simpa [hx, hy, hmx, hmy] using crossDist_mapOneComplex φ x y
    | inr p₂ =>
      have hmy := oneComplexEquiv_mapOneComplex_inr φ hy
      rw [hmx, hmy]
      rcases p₁ with ⟨e₁, t₁⟩
      rcases p₂ with ⟨e₂, t₂⟩
      dsimp only
      classical
      have he_iff : φ.mapEdgeSet e₁ = φ.mapEdgeSet e₂ ↔ e₁ = e₂ :=
        φ.mapEdgeSet.injective.eq_iff
      simp only [he_iff]
      split_ifs with he
      · subst he
        unfold isoEdgeParam
        split_ifs
        · rfl
        · simp only [unitInterval.coe_symm_eq]
          rw [show (1 - (t₁.val : ℝ)) - (1 - (t₂.val : ℝ)) = -((t₁.val : ℝ) - (t₂.val : ℝ)) by ring,
            abs_neg]
      · exact crossDist_mapOneComplex φ x y

/-- Clamped unit-speed segment from `u` to `v` in `G.OneComplex` (staying at `u` when
`¬ G.Adj u v`). -/
noncomputable def edgeSegment (G : SimpleGraph V) (u v : V) (r : ℝ) : G.OneComplex := by
  classical
  exact if h : G.Adj u v then
    G.edgeMap ⟨s(u, v), G.mem_edgeSet.mpr h⟩
      (if G.defaultOrientation.src ⟨s(u, v), G.mem_edgeSet.mpr h⟩ = u
        then Set.projIcc 0 1 zero_le_one r
        else unitInterval.symm (Set.projIcc 0 1 zero_le_one r))
  else G.vertexMap u

/-- Value of `SimpleGraph.edgeSegment` when `r ≤ 0`. -/
theorem edgeSegment_le_zero (G : SimpleGraph V) (u v : V) {r : ℝ} (hr : r ≤ 0) :
    edgeSegment G u v r = G.vertexMap u := by
  classical
  unfold edgeSegment
  split_ifs with h hsrc
  · have ht : Set.projIcc (0 : ℝ) 1 zero_le_one r = 0 := projIcc_eq_zero.mpr hr
    rw [ht, G.edgeMap_zero, hsrc]
  · have ht : Set.projIcc (0 : ℝ) 1 zero_le_one r = 0 := projIcc_eq_zero.mpr hr
    rw [ht, unitInterval.symm_zero, G.edgeMap_one]
    have hmem : u ∈ (⟨s(u, v), G.mem_edgeSet.mpr h⟩ : G.edgeSet).val := Sym2.mem_mk_left u v
    congr 1
    exact ((G.defaultOrientation.mem_iff.mp hmem).resolve_left (Ne.symm hsrc)).symm
  · rfl

/-- Value of `SimpleGraph.edgeSegment` at `0`. -/
@[simp] theorem edgeSegment_zero (G : SimpleGraph V) (u v : V) :
    edgeSegment G u v 0 = G.vertexMap u :=
  edgeSegment_le_zero G u v le_rfl

/-- Value of `SimpleGraph.edgeSegment` when `1 ≤ r` and `G.Adj u v ∨ u = v`. -/
theorem edgeSegment_one_le (G : SimpleGraph V) {u v : V} (huv : G.Adj u v ∨ u = v) {r : ℝ}
    (hr : 1 ≤ r) : edgeSegment G u v r = G.vertexMap v := by
  classical
  rcases huv with h | rfl
  · simp only [edgeSegment, h, ↓reduceDIte]
    have ht : Set.projIcc (0 : ℝ) 1 zero_le_one r = 1 := projIcc_eq_one.mpr hr
    have hmem : v ∈ (⟨s(u, v), G.mem_edgeSet.mpr h⟩ : G.edgeSet).val := Sym2.mem_mk_right u v
    split_ifs with hsrc
    · rw [ht, G.edgeMap_one]
      have hne : v ≠ G.defaultOrientation.src ⟨s(u, v), G.mem_edgeSet.mpr h⟩ := by
        rw [hsrc]; exact h.ne.symm
      congr 1
      exact ((G.defaultOrientation.mem_iff.mp hmem).resolve_left hne).symm
    · rw [ht, unitInterval.symm_one, G.edgeMap_zero]
      have hdst : u = G.defaultOrientation.dst ⟨s(u, v), G.mem_edgeSet.mpr h⟩ :=
        (G.defaultOrientation.mem_iff.mp (Sym2.mem_mk_left u v)).resolve_left (Ne.symm hsrc)
      have hne : v ≠ G.defaultOrientation.dst ⟨s(u, v), G.mem_edgeSet.mpr h⟩ := by
        rw [← hdst]; exact h.ne.symm
      congr 1
      exact ((G.defaultOrientation.mem_iff.mp hmem).resolve_right hne).symm
  · simp only [edgeSegment, G.loopless.irrefl u, ↓reduceDIte]

/-- Value of `SimpleGraph.edgeSegment` at `1` when `G.Adj u v ∨ u = v`. -/
@[simp] theorem edgeSegment_one (G : SimpleGraph V) {u v : V} (huv : G.Adj u v ∨ u = v) :
    edgeSegment G u v 1 = G.vertexMap v :=
  edgeSegment_one_le G huv le_rfl

/-- Reversal symmetry of `SimpleGraph.edgeSegment` along an edge. -/
theorem edgeSegment_symm (G : SimpleGraph V) {u v : V} (h : G.Adj u v) (r : ℝ) :
    edgeSegment G v u (1 - r) = edgeSegment G u v r := by
  classical
  simp only [edgeSegment, h.symm, h, ↓reduceDIte]
  have he : (⟨s(v, u), G.mem_edgeSet.mpr h.symm⟩ : G.edgeSet) =
      ⟨s(u, v), G.mem_edgeSet.mpr h⟩ := Subtype.ext (Sym2.eq_swap)
  have hmem_u : u ∈ (⟨s(u, v), G.mem_edgeSet.mpr h⟩ : G.edgeSet).val := Sym2.mem_mk_left u v
  have hmem_v : v ∈ (⟨s(u, v), G.mem_edgeSet.mpr h⟩ : G.edgeSet).val := Sym2.mem_mk_right u v
  rw [he]
  by_cases hsrc : G.defaultOrientation.src ⟨s(u, v), G.mem_edgeSet.mpr h⟩ = u
  · have hsrc' : G.defaultOrientation.src ⟨s(u, v), G.mem_edgeSet.mpr h⟩ ≠ v := by
      rw [hsrc]; exact h.ne
    split_ifs <;> first | contradiction | rw [unitInterval.symm_projIcc, sub_sub_cancel]
  · have hdst : u = G.defaultOrientation.dst ⟨s(u, v), G.mem_edgeSet.mpr h⟩ :=
      (G.defaultOrientation.mem_iff.mp hmem_u).resolve_left (Ne.symm hsrc)
    have hsrc' : G.defaultOrientation.src ⟨s(u, v), G.mem_edgeSet.mpr h⟩ = v := by
      refine ((G.defaultOrientation.mem_iff.mp hmem_v).resolve_right ?_).symm
      rw [← hdst]; exact h.ne.symm
    split_ifs
    rw [unitInterval.symm_projIcc]

/-- `SimpleGraph.edgeSegment` is 1-Lipschitz on adjacent or equal vertices. -/
theorem oneComplexDist_edgeSegment_le (G : SimpleGraph V) {u v : V} (huv : G.Adj u v ∨ u = v)
    (r₁ r₂ : ℝ) :
    oneComplexDist G (edgeSegment G u v r₁) (edgeSegment G u v r₂) ≤ |r₁ - r₂| := by
  classical
  rcases huv with h | rfl
  · simp only [edgeSegment, h, ↓reduceDIte]
    rw [oneComplexDist_edgeMap]
    split_ifs
    · exact Set.abs_projIcc_sub_projIcc zero_le_one
    · simp only [unitInterval.coe_symm_eq]
      rw [show (1 - (Set.projIcc 0 1 zero_le_one r₁ : ℝ)) -
            (1 - (Set.projIcc 0 1 zero_le_one r₂ : ℝ)) =
            -((Set.projIcc 0 1 zero_le_one r₁ : ℝ) - (Set.projIcc 0 1 zero_le_one r₂ : ℝ)) by ring,
        abs_neg]
      exact Set.abs_projIcc_sub_projIcc zero_le_one
  · simp only [edgeSegment, G.loopless.irrefl u, ↓reduceDIte, oneComplexDist_self, abs_nonneg]

/-- Equivariance of `SimpleGraph.edgeSegment` under graph isomorphisms. -/
theorem Iso.mapOneComplex_edgeSegment {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) (u v : V) (r : ℝ) :
    φ.mapOneComplex (edgeSegment G u v r) = edgeSegment H (φ u) (φ v) r := by
  classical
  by_cases hadj : G.Adj u v
  · have hadj' : H.Adj (φ u) (φ v) := φ.map_adj_iff.mpr hadj
    simp only [edgeSegment, hadj, hadj', ↓reduceDIte, Iso.mapOneComplex_edgeMap]
    set eG : G.edgeSet := ⟨s(u, v), G.mem_edgeSet.mpr hadj⟩
    set eH : H.edgeSet := ⟨s(φ u, φ v), H.mem_edgeSet.mpr hadj'⟩
    have heq : φ.mapEdgeSet eG = eH := by
      ext1; change Sym2.map φ s(u, v) = s(φ u, φ v); rfl
    rw [heq]
    by_cases hG : G.defaultOrientation.src eG = u <;>
      by_cases hH : H.defaultOrientation.src eH = φ u
    · have hc : H.defaultOrientation.src eH = φ (G.defaultOrientation.src eG) := by rw [hG, hH]
      split_ifs
      rfl
    · have hc : H.defaultOrientation.src eH ≠ φ (G.defaultOrientation.src eG) := by
        rw [hG]; exact hH
      split_ifs <;> first | contradiction | rfl
    · have hGdst : G.defaultOrientation.dst eG = u :=
        ((G.defaultOrientation.mem_iff.mp (Sym2.mem_mk_left u v)).resolve_left (Ne.symm hG)).symm
      have hGsrc : G.defaultOrientation.src eG = v :=
        ((G.defaultOrientation.mem_iff.mp (Sym2.mem_mk_right u v)).resolve_right
          (by rw [hGdst]; exact hadj.ne.symm)).symm
      have hc : H.defaultOrientation.src eH ≠ φ (G.defaultOrientation.src eG) := by
        rw [hH, hGsrc]; exact φ.injective.ne hadj.ne
      split_ifs <;> first | contradiction | rw [unitInterval.symm_symm]
    · have hGdst : G.defaultOrientation.dst eG = u :=
        ((G.defaultOrientation.mem_iff.mp (Sym2.mem_mk_left u v)).resolve_left (Ne.symm hG)).symm
      have hGsrc : G.defaultOrientation.src eG = v :=
        ((G.defaultOrientation.mem_iff.mp (Sym2.mem_mk_right u v)).resolve_right
          (by rw [hGdst]; exact hadj.ne.symm)).symm
      have hHdst : H.defaultOrientation.dst eH = φ u :=
        ((H.defaultOrientation.mem_iff.mp (Sym2.mem_mk_left (φ u) (φ v))).resolve_left
          (Ne.symm hH)).symm
      have hHsrc : H.defaultOrientation.src eH = φ v :=
        ((H.defaultOrientation.mem_iff.mp (Sym2.mem_mk_right (φ u) (φ v))).resolve_right
          (by rw [hHdst]; exact hadj'.ne.symm)).symm
      have hc : H.defaultOrientation.src eH = φ (G.defaultOrientation.src eG) := by
        rw [hHsrc, hGsrc]
      split_ifs
      rfl
  · have hadj' : ¬ H.Adj (φ u) (φ v) := fun h ↦ hadj (φ.map_adj_iff.mp h)
    simp only [edgeSegment, hadj, hadj', ↓reduceDIte, Iso.mapOneComplex_vertexMap]

/-- Value of `SimpleGraph.edgeSegment` when `u` and `v` are not adjacent. -/
theorem edgeSegment_of_not_adj (G : SimpleGraph V) {u v : V} (h : ¬ G.Adj u v) (r : ℝ) :
    edgeSegment G u v r = G.vertexMap u := by
  classical
  simp [edgeSegment, h]

/-- Upper bound on the distance from a clamped edge segment to any vertex. -/
theorem oneComplexDist_edgeSegment_vertexMap_le (G : SimpleGraph V) {u v : V}
    (huv : G.Adj u v ∨ u = v) (w : V) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    oneComplexDist G (edgeSegment G u v r) (G.vertexMap w) ≤
      min ((G.dist u w : ℝ) + r) ((G.dist v w : ℝ) + (1 - r)) := by
  classical
  rcases huv with hadj | rfl
  · simp only [edgeSegment, hadj, ↓reduceDIte]
    rw [oneComplexDist_comm, oneComplexDist_vertexMap_edgeMap]
    let e : G.edgeSet := ⟨s(u, v), G.mem_edgeSet.mpr hadj⟩
    have hproj : (Set.projIcc (0 : ℝ) 1 zero_le_one r : ℝ) = r := by
      rw [Set.coe_projIcc, min_eq_right hr1, max_eq_right hr0]
    have hmem_u : u ∈ e.val := Sym2.mem_mk_left u v
    have hmem_v : v ∈ e.val := Sym2.mem_mk_right u v
    split_ifs with hsrc
    · have hdst : G.defaultOrientation.dst e = v := by
        have hne : v ≠ G.defaultOrientation.src e := by rw [hsrc]; exact hadj.ne.symm
        exact ((G.defaultOrientation.mem_iff.mp hmem_v).resolve_left hne).symm
      rw [hsrc, hdst, hproj, G.dist_comm (u := w) (v := u), G.dist_comm (u := w) (v := v)]
    · have hdst : G.defaultOrientation.dst e = u :=
        ((G.defaultOrientation.mem_iff.mp hmem_u).resolve_left (Ne.symm hsrc)).symm
      have hsrcv : G.defaultOrientation.src e = v := by
        have hne : v ≠ G.defaultOrientation.dst e := by rw [hdst]; exact hadj.ne.symm
        exact ((G.defaultOrientation.mem_iff.mp hmem_v).resolve_right hne).symm
      rw [hsrcv, hdst, unitInterval.coe_symm_eq, hproj, sub_sub_cancel,
        G.dist_comm (u := w) (v := v), G.dist_comm (u := w) (v := u), min_comm]
  · simp only [edgeSegment_of_not_adj G (G.loopless.irrefl u), oneComplexDist_vertexMap]
    exact le_min (by linarith) (by linarith)

private lemma edgeSegment_endpoints_cases (G : SimpleGraph V) {u v : V} (huv : G.Adj u v ∨ u = v)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    (leftEndpt G (edgeSegment G u v r) = u ∧ leftOffset G (edgeSegment G u v r) = r ∧
      rightEndpt G (edgeSegment G u v r) = v ∧ rightOffset G (edgeSegment G u v r) = 1 - r) ∨
    (leftEndpt G (edgeSegment G u v r) = v ∧ leftOffset G (edgeSegment G u v r) = 1 - r ∧
      rightEndpt G (edgeSegment G u v r) = u ∧ rightOffset G (edgeSegment G u v r) = r) ∨
    (edgeSegment G u v r = G.vertexMap u ∧ r = 0) ∨
    (edgeSegment G u v r = G.vertexMap v ∧ r = 1) ∨
    (u = v ∧ edgeSegment G u v r = G.vertexMap u) := by
  classical
  rcases huv with hadj | rfl
  · rcases eq_or_lt_of_le hr0 with rfl | hr0'
    · right; right; left; exact ⟨edgeSegment_zero G u v, rfl⟩
    · rcases eq_or_lt_of_le hr1 with rfl | hr1'
      · right; right; right; left; exact ⟨edgeSegment_one G (Or.inl hadj), rfl⟩
      · let e : G.edgeSet := ⟨s(u, v), G.mem_edgeSet.mpr hadj⟩
        let r₀ : unitInterval := Set.projIcc 0 1 zero_le_one r
        have hr₀_coe : (r₀ : ℝ) = r := by
          rw [Set.coe_projIcc, min_eq_right hr1, max_eq_right hr0]
        have hr₀_mem : r₀ ∈ Set.Ioo (0 : unitInterval) 1 := by
          change (0 : ℝ) < (r₀ : ℝ) ∧ (r₀ : ℝ) < 1
          rw [hr₀_coe]
          exact ⟨hr0', hr1'⟩
        have hs_mem : unitInterval.symm r₀ ∈ Set.Ioo (0 : unitInterval) 1 :=
          ⟨unitInterval.symm_one ▸ unitInterval.symm_lt_symm.mpr hr₀_mem.2,
            unitInterval.symm_zero ▸ unitInterval.symm_lt_symm.mpr hr₀_mem.1⟩
        have hmem_u : u ∈ e.val := Sym2.mem_mk_left u v
        have hmem_v : v ∈ e.val := Sym2.mem_mk_right u v
        by_cases hsrc : G.defaultOrientation.src e = u
        · left
          have hdst : G.defaultOrientation.dst e = v := by
            have hne : v ≠ G.defaultOrientation.src e := by rw [hsrc]; exact hadj.ne.symm
            exact ((G.defaultOrientation.mem_iff.mp hmem_v).resolve_left hne).symm
          have hseg : edgeSegment G u v r = G.edgeMap e r₀ := by
            simp [edgeSegment, hadj, hsrc, e, r₀]
          rw [hseg, leftEndpt_edgeMap_mem hr₀_mem, rightEndpt_edgeMap_mem hr₀_mem,
            leftOffset_edgeMap_mem hr₀_mem, rightOffset_edgeMap_mem hr₀_mem,
            hsrc, hdst, hr₀_coe]
          exact ⟨rfl, rfl, rfl, rfl⟩
        · right; left
          have hdst : G.defaultOrientation.dst e = u :=
            ((G.defaultOrientation.mem_iff.mp hmem_u).resolve_left (Ne.symm hsrc)).symm
          have hsrcv : G.defaultOrientation.src e = v := by
            have hne : v ≠ G.defaultOrientation.dst e := by rw [hdst]; exact hadj.ne.symm
            exact ((G.defaultOrientation.mem_iff.mp hmem_v).resolve_right hne).symm
          have hseg : edgeSegment G u v r = G.edgeMap e (unitInterval.symm r₀) := by
            simp [edgeSegment, hadj, hsrc, e, r₀]
          rw [hseg, leftEndpt_edgeMap_mem hs_mem, rightEndpt_edgeMap_mem hs_mem,
            leftOffset_edgeMap_mem hs_mem, rightOffset_edgeMap_mem hs_mem,
            hsrcv, hdst, unitInterval.coe_symm_eq, hr₀_coe, sub_sub_cancel]
          exact ⟨rfl, rfl, rfl, rfl⟩
  · right; right; right; right
    exact ⟨rfl, edgeSegment_of_not_adj G (G.loopless.irrefl u) r⟩

private lemma dist_le_one_add_of_adj_or_eq (G : SimpleGraph V) {u v : V}
    (huv : G.Adj u v ∨ u = v) (w : V) :
    G.dist u w ≤ 1 + G.dist v w := by
  rcases huv with hadj | rfl
  · by_cases hvw : G.Reachable v w
    · have htri := hvw.symm.dist_triangle_left u
      rw [G.dist_comm (u := w) (v := u), G.dist_comm (u := w) (v := v),
        SimpleGraph.dist_eq_one_iff_adj.mpr hadj.symm] at htri
      omega
    · have huw : ¬ G.Reachable u w := fun h ↦ hvw (hadj.symm.reachable.trans h)
      simp [dist_eq_zero_of_not_reachable huw, dist_eq_zero_of_not_reachable hvw]
  · omega

/-- Upper bound on the distance between two clamped edge segments in `G.OneComplex`. -/
theorem oneComplexDist_edgeSegment_edgeSegment_le (G : SimpleGraph V) {u₁ v₁ u₂ v₂ : V}
    (h₁ : G.Adj u₁ v₁ ∨ u₁ = v₁) (h₂ : G.Adj u₂ v₂ ∨ u₂ = v₂)
    {r₁ r₂ : ℝ} (h10 : 0 ≤ r₁) (h11 : r₁ ≤ 1) (h20 : 0 ≤ r₂) (h21 : r₂ ≤ 1) :
    oneComplexDist G (edgeSegment G u₁ v₁ r₁) (edgeSegment G u₂ v₂ r₂) ≤
      min
        (min (r₁ + (G.dist u₁ u₂ : ℝ) + r₂) (r₁ + (G.dist u₁ v₂ : ℝ) + (1 - r₂)))
        (min ((1 - r₁) + (G.dist v₁ u₂ : ℝ) + r₂)
             ((1 - r₁) + (G.dist v₁ v₂ : ℝ) + (1 - r₂))) := by
  have h₁' : G.Adj v₁ u₁ ∨ v₁ = u₁ := h₁.imp Adj.symm Eq.symm
  have h₂' : G.Adj v₂ u₂ ∨ v₂ = u₂ := h₂.imp Adj.symm Eq.symm
  have hd₁ : (G.dist u₁ u₂ : ℝ) ≤ 1 + (G.dist v₁ u₂ : ℝ) := by
    exact_mod_cast dist_le_one_add_of_adj_or_eq G h₁ u₂
  have hd₂ : (G.dist u₁ v₂ : ℝ) ≤ 1 + (G.dist v₁ v₂ : ℝ) := by
    exact_mod_cast dist_le_one_add_of_adj_or_eq G h₁ v₂
  have hd₃ : (G.dist v₁ u₂ : ℝ) ≤ 1 + (G.dist u₁ u₂ : ℝ) := by
    exact_mod_cast dist_le_one_add_of_adj_or_eq G h₁' u₂
  have hd₄ : (G.dist v₁ v₂ : ℝ) ≤ 1 + (G.dist u₁ v₂ : ℝ) := by
    exact_mod_cast dist_le_one_add_of_adj_or_eq G h₁' v₂
  have hd₅ : (G.dist u₁ u₂ : ℝ) ≤ 1 + (G.dist u₁ v₂ : ℝ) := by
    rw [G.dist_comm (u := u₁) (v := u₂), G.dist_comm (u := u₁) (v := v₂)]
    exact_mod_cast dist_le_one_add_of_adj_or_eq G h₂ u₁
  have hd₆ : (G.dist v₁ u₂ : ℝ) ≤ 1 + (G.dist v₁ v₂ : ℝ) := by
    rw [G.dist_comm (u := v₁) (v := u₂), G.dist_comm (u := v₁) (v := v₂)]
    exact_mod_cast dist_le_one_add_of_adj_or_eq G h₂ v₁
  have hd₇ : (G.dist u₁ v₂ : ℝ) ≤ 1 + (G.dist u₁ u₂ : ℝ) := by
    rw [G.dist_comm (u := u₁) (v := v₂), G.dist_comm (u := u₁) (v := u₂)]
    exact_mod_cast dist_le_one_add_of_adj_or_eq G h₂' u₁
  have hd₈ : (G.dist v₁ v₂ : ℝ) ≤ 1 + (G.dist v₁ u₂ : ℝ) := by
    rw [G.dist_comm (u := v₁) (v := v₂), G.dist_comm (u := v₁) (v := u₂)]
    exact_mod_cast dist_le_one_add_of_adj_or_eq G h₂' v₁
  rcases edgeSegment_endpoints_cases G h₁ h10 h11 with
    ⟨hxL, hxLo, hxR, hxRo⟩ | ⟨hxL, hxLo, hxR, hxRo⟩ | ⟨hx0, rfl⟩ | ⟨hx1, rfl⟩ | ⟨rfl, hxuv⟩
  · rcases edgeSegment_endpoints_cases G h₂ h20 h21 with
      ⟨hyL, hyLo, hyR, hyRo⟩ | ⟨hyL, hyLo, hyR, hyRo⟩ | ⟨hy0, rfl⟩ | ⟨hy1, rfl⟩ | ⟨rfl, hyuv⟩
    · refine (oneComplexDist_le_crossDist G _ _).trans ?_
      unfold crossDist
      rw [hxL, hxLo, hxR, hxRo, hyL, hyLo, hyR, hyRo]
    · refine (oneComplexDist_le_crossDist G _ _).trans ?_
      unfold crossDist
      rw [hxL, hxLo, hxR, hxRo, hyL, hyLo, hyR, hyRo]
      grind
    · rw [hy0]
      have hle := oneComplexDist_edgeSegment_vertexMap_le G h₁ u₂ h10 h11
      refine hle.trans (le_min (le_min ?_ ?_) (le_min ?_ ?_)) <;>
        linarith [min_le_left ((G.dist u₁ u₂ : ℝ) + r₁) ((G.dist v₁ u₂ : ℝ) + (1 - r₁)),
          min_le_right ((G.dist u₁ u₂ : ℝ) + r₁) ((G.dist v₁ u₂ : ℝ) + (1 - r₁))]
    · rw [hy1]
      have hle := oneComplexDist_edgeSegment_vertexMap_le G h₁ v₂ h10 h11
      refine hle.trans (le_min (le_min ?_ ?_) (le_min ?_ ?_)) <;>
        linarith [min_le_left ((G.dist u₁ v₂ : ℝ) + r₁) ((G.dist v₁ v₂ : ℝ) + (1 - r₁)),
          min_le_right ((G.dist u₁ v₂ : ℝ) + r₁) ((G.dist v₁ v₂ : ℝ) + (1 - r₁))]
    · rw [hyuv]
      have hle := oneComplexDist_edgeSegment_vertexMap_le G h₁ u₂ h10 h11
      refine hle.trans (le_min (le_min ?_ ?_) (le_min ?_ ?_)) <;>
        linarith [min_le_left ((G.dist u₁ u₂ : ℝ) + r₁) ((G.dist v₁ u₂ : ℝ) + (1 - r₁)),
          min_le_right ((G.dist u₁ u₂ : ℝ) + r₁) ((G.dist v₁ u₂ : ℝ) + (1 - r₁))]
  · rcases edgeSegment_endpoints_cases G h₂ h20 h21 with
      ⟨hyL, hyLo, hyR, hyRo⟩ | ⟨hyL, hyLo, hyR, hyRo⟩ | ⟨hy0, rfl⟩ | ⟨hy1, rfl⟩ | ⟨rfl, hyuv⟩
    · refine (oneComplexDist_le_crossDist G _ _).trans ?_
      unfold crossDist
      rw [hxL, hxLo, hxR, hxRo, hyL, hyLo, hyR, hyRo]
      grind
    · refine (oneComplexDist_le_crossDist G _ _).trans ?_
      unfold crossDist
      rw [hxL, hxLo, hxR, hxRo, hyL, hyLo, hyR, hyRo]
      grind
    · rw [hy0]
      have hle := oneComplexDist_edgeSegment_vertexMap_le G h₁ u₂ h10 h11
      refine hle.trans (le_min (le_min ?_ ?_) (le_min ?_ ?_)) <;>
        linarith [min_le_left ((G.dist u₁ u₂ : ℝ) + r₁) ((G.dist v₁ u₂ : ℝ) + (1 - r₁)),
          min_le_right ((G.dist u₁ u₂ : ℝ) + r₁) ((G.dist v₁ u₂ : ℝ) + (1 - r₁))]
    · rw [hy1]
      have hle := oneComplexDist_edgeSegment_vertexMap_le G h₁ v₂ h10 h11
      refine hle.trans (le_min (le_min ?_ ?_) (le_min ?_ ?_)) <;>
        linarith [min_le_left ((G.dist u₁ v₂ : ℝ) + r₁) ((G.dist v₁ v₂ : ℝ) + (1 - r₁)),
          min_le_right ((G.dist u₁ v₂ : ℝ) + r₁) ((G.dist v₁ v₂ : ℝ) + (1 - r₁))]
    · rw [hyuv]
      have hle := oneComplexDist_edgeSegment_vertexMap_le G h₁ u₂ h10 h11
      refine hle.trans (le_min (le_min ?_ ?_) (le_min ?_ ?_)) <;>
        linarith [min_le_left ((G.dist u₁ u₂ : ℝ) + r₁) ((G.dist v₁ u₂ : ℝ) + (1 - r₁)),
          min_le_right ((G.dist u₁ u₂ : ℝ) + r₁) ((G.dist v₁ u₂ : ℝ) + (1 - r₁))]
  · rw [hx0, oneComplexDist_comm]
    have hle := oneComplexDist_edgeSegment_vertexMap_le G h₂ u₁ h20 h21
    rw [G.dist_comm (u := u₂) (v := u₁), G.dist_comm (u := v₂) (v := u₁)] at hle
    refine hle.trans (le_min (le_min ?_ ?_) (le_min ?_ ?_)) <;>
      linarith [min_le_left ((G.dist u₁ u₂ : ℝ) + r₂) ((G.dist u₁ v₂ : ℝ) + (1 - r₂)),
        min_le_right ((G.dist u₁ u₂ : ℝ) + r₂) ((G.dist u₁ v₂ : ℝ) + (1 - r₂))]
  · rw [hx1, oneComplexDist_comm]
    have hle := oneComplexDist_edgeSegment_vertexMap_le G h₂ v₁ h20 h21
    rw [G.dist_comm (u := u₂) (v := v₁), G.dist_comm (u := v₂) (v := v₁)] at hle
    refine hle.trans (le_min (le_min ?_ ?_) (le_min ?_ ?_)) <;>
      linarith [min_le_left ((G.dist v₁ u₂ : ℝ) + r₂) ((G.dist v₁ v₂ : ℝ) + (1 - r₂)),
        min_le_right ((G.dist v₁ u₂ : ℝ) + r₂) ((G.dist v₁ v₂ : ℝ) + (1 - r₂))]
  · rw [hxuv, oneComplexDist_comm]
    have hle := oneComplexDist_edgeSegment_vertexMap_le G h₂ u₁ h20 h21
    rw [G.dist_comm (u := u₂) (v := u₁), G.dist_comm (u := v₂) (v := u₁)] at hle
    refine hle.trans (le_min (le_min ?_ ?_) (le_min ?_ ?_)) <;>
      linarith [min_le_left ((G.dist u₁ u₂ : ℝ) + r₂) ((G.dist u₁ v₂ : ℝ) + (1 - r₂)),
        min_le_right ((G.dist u₁ u₂ : ℝ) + r₂) ((G.dist u₁ v₂ : ℝ) + (1 - r₂))]

end IsoAndSegment

section Witnesses

/-- In `completeGraph (Fin 2)`, the vertices `0` and `1` are at distance `1`. -/
theorem oneComplexDist_completeTwo_zero_one :
    oneComplexDist (completeGraph (Fin 2))
      ((completeGraph (Fin 2)).vertexMap 0) ((completeGraph (Fin 2)).vertexMap 1) = 1 := by
  rw [oneComplexDist_vertexMap, SimpleGraph.dist_eq_one_iff_adj.mpr (by decide)]
  norm_num

/-- In `completeGraph (Fin 2)`, the edge midpoint between `0` and `1` lies at distance `1/2`
from vertex `0`. -/
theorem oneComplexDist_completeTwo_midpoint :
    oneComplexDist (completeGraph (Fin 2))
      ((completeGraph (Fin 2)).vertexMap 0) (edgeSegment (completeGraph (Fin 2)) 0 1 (1 / 2)) =
      1 / 2 := by
  have hadj : (completeGraph (Fin 2)).Adj 0 1 := by decide
  have hmid : edgeSegment (completeGraph (Fin 2)) 0 1 (1 / 2) =
      (completeGraph (Fin 2)).edgeMap ⟨s(0, 1), (completeGraph (Fin 2)).mem_edgeSet.mpr hadj⟩
        (if (completeGraph (Fin 2)).defaultOrientation.src
            ⟨s(0, 1), (completeGraph (Fin 2)).mem_edgeSet.mpr hadj⟩ = 0
          then ⟨1 / 2, by norm_num, by norm_num⟩
          else unitInterval.symm ⟨1 / 2, by norm_num, by norm_num⟩) := by
    classical
    simp only [edgeSegment, hadj, ↓reduceDIte]
    have hproj : Set.projIcc (0 : ℝ) 1 zero_le_one (1 / 2) =
        ⟨1 / 2, by norm_num, by norm_num⟩ :=
      Set.projIcc_of_mem zero_le_one (by norm_num : (1 / 2 : ℝ) ∈ Set.Icc 0 1)
    rw [hproj]
    split_ifs <;> rfl
  rw [hmid, oneComplexDist_vertexMap_edgeMap]
  split_ifs with hsrc
  · rw [hsrc, dist_self, Nat.cast_zero, zero_add]
    have hdst : (completeGraph (Fin 2)).defaultOrientation.dst
        ⟨s(0, 1), (completeGraph (Fin 2)).mem_edgeSet.mpr hadj⟩ = 1 := by
      have hm : (1 : Fin 2) ∈
          (⟨s(0, 1), (completeGraph (Fin 2)).mem_edgeSet.mpr hadj⟩ :
            (completeGraph (Fin 2)).edgeSet).val := Sym2.mem_mk_right 0 1
      exact (((completeGraph (Fin 2)).defaultOrientation.mem_iff.mp hm).resolve_left
        (by rw [hsrc]; decide)).symm
    rw [hdst, dist_eq_one_iff_adj.mpr hadj]
    norm_num
  · have hdst : (completeGraph (Fin 2)).defaultOrientation.dst
        ⟨s(0, 1), (completeGraph (Fin 2)).mem_edgeSet.mpr hadj⟩ = 0 :=
      (((completeGraph (Fin 2)).defaultOrientation.mem_iff.mp (Sym2.mem_mk_left 0 1)).resolve_left
        (Ne.symm hsrc)).symm
    have hsrc1 : (completeGraph (Fin 2)).defaultOrientation.src
        ⟨s(0, 1), (completeGraph (Fin 2)).mem_edgeSet.mpr hadj⟩ = 1 := by
      have hm : (1 : Fin 2) ∈
          (⟨s(0, 1), (completeGraph (Fin 2)).mem_edgeSet.mpr hadj⟩ :
            (completeGraph (Fin 2)).edgeSet).val := Sym2.mem_mk_right 0 1
      exact ((completeGraph (Fin 2)).defaultOrientation.mem_iff.mp hm).resolve_right
        (by rw [hdst]; decide) |>.symm
    rw [hsrc1, hdst, dist_self, dist_eq_one_iff_adj.mpr hadj]
    norm_num [unitInterval.coe_symm_eq]

/-- Sharpness witness: on the disconnected edgeless graph `(⊥ : SimpleGraph (Fin 2))`,
`vertexMap 0 ≠ vertexMap 1` yet `oneComplexDist (⊥ : SimpleGraph (Fin 2))` vanishes on them. -/
theorem oneComplexDist_bot_zero_one_eq_zero :
    (⊥ : SimpleGraph (Fin 2)).vertexMap 0 ≠ (⊥ : SimpleGraph (Fin 2)).vertexMap 1 ∧
      oneComplexDist (⊥ : SimpleGraph (Fin 2))
        ((⊥ : SimpleGraph (Fin 2)).vertexMap 0) ((⊥ : SimpleGraph (Fin 2)).vertexMap 1) = 0 := by
  refine ⟨fun h ↦ absurd ((⊥ : SimpleGraph (Fin 2)).vertexMap_inj.mp h) (by decide), ?_⟩
  simp

end Witnesses

end SimpleGraph
