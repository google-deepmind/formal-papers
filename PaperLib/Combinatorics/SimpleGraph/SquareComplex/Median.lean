module

public import PaperLib.Combinatorics.SimpleGraph.SquareComplex.Homotopy
public import PaperLib.Combinatorics.CubicalComplex.VertexLink.Median

/-!
# Median Graphs, Hyperplanes, and Hamming Isometry of Square Complexes

This module develops the canonical API for median graphs (`PaperLib.SimpleGraph.IsMedian` and
`PaperLib.SimpleGraph.IsMedianGraph`) and proves the combinatorial Chepoi–Roller–Genevois
characterization for simply connected square complexes satisfying local nonpositive curvature
(`IsEmbeddedSquares`, `NoSharedConsecutiveEdges`, `ThreeSquareCyclesSpanCube`):
1. Every geodesic crosses each hyperplane (parallelism class of edges) at most once.
2. For any basepoint `v₀`, the hyperplane-crossing parity map
   `hyperplaneEmbed v₀ : V → (X.Hyperplane → Bool)` is an exact Hamming isometry whose image is
   median-closed (`Subcube.IsMedianClosed`) and whose hyperplane halfspaces are geodesically convex.
3. The $1$-skeleton `X.oneSkeleton` is a median graph (`SimpleGraph.IsMedianGraph X.oneSkeleton`),
   and every simple $4$-cycle in `X.oneSkeleton` bounds a square in `X`.

## Main declarations

- **Canonical median graph API** (`PaperLib.SimpleGraph`):
  `PaperLib.SimpleGraph.IsMedian`, `PaperLib.SimpleGraph.isMedian_def`,
  `PaperLib.SimpleGraph.isMedian_iff`, `PaperLib.SimpleGraph.IsMedianGraph`,
  `PaperLib.SimpleGraph.isMedianGraph_def`, `PaperLib.SimpleGraph.isMedianGraph_iff`,
  `PaperLib.SimpleGraph.IsMedianGraph.median`,
  `PaperLib.SimpleGraph.IsMedianGraph.isMedian_median`,
  `PaperLib.SimpleGraph.IsMedianGraph.median_eq_of_isMedian`,
  `PaperLib.SimpleGraph.IsMedianGraph.triangle_free`,
  `PaperLib.SimpleGraph.IsMedianGraph.no_k23`,
  `PaperLib.SimpleGraph.IsMedianGraph.quadrangle_condition`,
  `PaperLib.SimpleGraph.IsMedianGraph.isBipartite`.
- **Hyperplanes and crossing parity** (`PaperLib.SquareComplex`):
  `PaperLib.SquareComplex.ParallelEdgeRel`, `PaperLib.SquareComplex.Hyperplane`,
  `PaperLib.SquareComplex.hyperplaneOf`, `PaperLib.SquareComplex.hyperplaneOf_opp`,
  `PaperLib.SquareComplex.hyperplaneOf_opposite_of_isSquare`,
  `PaperLib.SquareComplex.crossingCount`, `PaperLib.SquareComplex.crossingParity`,
  `PaperLib.SquareComplex.crossingParity_homotopic`,
  `PaperLib.SquareComplex.crossingCount_le_one_of_isReduced`,
  `PaperLib.SquareComplex.hyperplaneEmbed`, `PaperLib.SquareComplex.hyperplaneDiff`,
  `PaperLib.SquareComplex.finite_hyperplaneDiff`,
  `PaperLib.SquareComplex.dist_eq_ncard_hyperplaneDiff`,
  `PaperLib.SquareComplex.hyperplaneEmbed_injective`.
- **Median graph theorem, median-closed embedding, and halfspace convexity**:
  `PaperLib.SquareComplex.isMedianGraph_oneSkeleton`,
  `PaperLib.SquareComplex.isMedianGraph_and_boundsSquare_of_fourCycle`,
  `PaperLib.SquareComplex.hyperplaneEmbed_median`,
  `PaperLib.SquareComplex.isMedianClosed_range_hyperplaneEmbed`,
  `PaperLib.SquareComplex.isConvex_hyperplaneHalfspace`.
- **`[Nontrivial]` and counterexample witnesses**:
  `PaperLib.SquareComplex.isMedianGraph_cubeSquareComplex`,
  `PaperLib.SquareComplex.not_isMedianGraph_completeGraph_three`,
  `PaperLib.SquareComplex.not_isMedianGraph_cycleSixComplex`,
  `PaperLib.SquareComplex.not_isMedianGraph_k23SquareComplex`,
  `PaperLib.SquareComplex.not_isMedianGraph_cornerCubeThree`.

## References

- H. M. Mulder, *The structure of median graphs*, Discrete Math. **24** (1978), 197–204.
- H. M. Mulder, *n-cubes and median graphs*, J. Graph Theory **4** (1980), 107–110.
- S. Klavžar, H. M. Mulder, and R. Škrekovski, *An Euler-type formula for median graphs*,
  Discrete Math. **187** (1998), 255–258.
- D. T. Wise, *Complete square complexes*, Comment. Math. Helv. **82** (2007), 683–724.
- M. R. Bridson and A. Haefliger, *Metric Spaces of Non-Positive Curvature*, Springer, 1999.
- R. Hammack, W. Imrich, and S. Klavžar, *Handbook of Product Graphs*, 2nd ed., CRC Press, 2011.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace PaperLib

/-! ### 1. Canonical Median Graph API (`PaperLib.SimpleGraph`) -/

namespace SimpleGraph

open _root_.SimpleGraph

section MedianGraph
variable {V : Type*} (G : _root_.SimpleGraph V)

/-- A vertex `m` is a *metric median* of vertices `x, y, z` in a graph `G` if `m` lies on a
shortest path between every pair among `{x, y, z}`. -/
@[expose] def IsMedian (x y z m : V) : Prop :=
  G.dist x y = G.dist x m + G.dist m y ∧
  G.dist y z = G.dist y m + G.dist m z ∧
  G.dist z x = G.dist z m + G.dist m x

lemma isMedian_def (x y z m : V) :
    IsMedian G x y z m =
      (G.dist x y = G.dist x m + G.dist m y ∧
       G.dist y z = G.dist y m + G.dist m z ∧
       G.dist z x = G.dist z m + G.dist m x) := rfl

@[grind =] lemma isMedian_iff {x y z m : V} :
    IsMedian G x y z m ↔
      G.dist x y = G.dist x m + G.dist m y ∧
      G.dist y z = G.dist y m + G.dist m z ∧
      G.dist z x = G.dist z m + G.dist m x := Iff.rfl

/-- A graph `G` is a *median graph* if it is connected and every triple of vertices `(x, y, z)`
admits a unique metric median `m`. -/
@[expose] def IsMedianGraph : Prop :=
  G.Connected ∧ ∀ x y z : V, ∃! m : V, IsMedian G x y z m

lemma isMedianGraph_def :
    IsMedianGraph G = (G.Connected ∧ ∀ x y z : V, ∃! m : V, IsMedian G x y z m) := rfl

@[grind =] lemma isMedianGraph_iff :
    IsMedianGraph G ↔ G.Connected ∧ ∀ x y z : V, ∃! m : V, IsMedian G x y z m := Iff.rfl

variable {G} {x y z m : V}

lemma IsMedian.comm_left (h : IsMedian G x y z m) : IsMedian G y x z m := by
  refine ⟨?_, ?_, ?_⟩
  · rw [G.dist_comm (u := y) (v := x), G.dist_comm (u := y) (v := m),
      G.dist_comm (u := m) (v := x), add_comm]; exact h.1
  · rw [G.dist_comm (u := x) (v := z), G.dist_comm (u := x) (v := m),
      G.dist_comm (u := m) (v := z), add_comm]; exact h.2.2
  · rw [G.dist_comm (u := z) (v := y), G.dist_comm (u := z) (v := m),
      G.dist_comm (u := m) (v := y), add_comm]; exact h.2.1

lemma IsMedian.comm_right (h : IsMedian G x y z m) : IsMedian G x z y m := by
  refine ⟨?_, ?_, ?_⟩
  · rw [G.dist_comm (u := x) (v := z), G.dist_comm (u := x) (v := m),
      G.dist_comm (u := m) (v := z), add_comm]; exact h.2.2
  · rw [G.dist_comm (u := z) (v := y), G.dist_comm (u := z) (v := m),
      G.dist_comm (u := m) (v := y), add_comm]; exact h.2.1
  · rw [G.dist_comm (u := y) (v := x), G.dist_comm (u := y) (v := m),
      G.dist_comm (u := m) (v := x), add_comm]; exact h.1

lemma IsMedian.rotate (h : IsMedian G x y z m) : IsMedian G y z x m := ⟨h.2.1, h.2.2, h.1⟩

@[simp] lemma isMedian_self_left (x y : V) : IsMedian G x x y x := by
  simp [isMedian_iff, G.dist_comm]

@[simp] lemma isMedian_self_right (x y : V) : IsMedian G x y y y := by
  simp [isMedian_iff, G.dist_comm]

@[simp] lemma isMedian_self_mid (x y : V) : IsMedian G x y x x := by
  simp [isMedian_iff, G.dist_comm]

lemma IsMedianGraph.connected (hG : IsMedianGraph G) : G.Connected := hG.1

lemma IsMedianGraph.existsUnique_median (hG : IsMedianGraph G) (x y z : V) :
    ∃! m : V, IsMedian G x y z m := hG.2 x y z

/-- The canonical ternary median operation on a median graph. -/
noncomputable def IsMedianGraph.median (hG : IsMedianGraph G) (x y z : V) : V :=
  (hG.existsUnique_median x y z).choose

lemma IsMedianGraph.isMedian_median (hG : IsMedianGraph G) (x y z : V) :
    IsMedian G x y z (hG.median x y z) := (hG.existsUnique_median x y z).choose_spec.1

lemma IsMedianGraph.median_eq_of_isMedian (hG : IsMedianGraph G) (hm : IsMedian G x y z m) :
    hG.median x y z = m := ((hG.existsUnique_median x y z).choose_spec.2 m hm).symm

lemma IsMedianGraph.median_comm_left (hG : IsMedianGraph G) (x y z : V) :
    hG.median x y z = hG.median y x z :=
  (hG.median_eq_of_isMedian (hG.isMedian_median x y z).comm_left).symm

lemma IsMedianGraph.median_comm_right (hG : IsMedianGraph G) (x y z : V) :
    hG.median x y z = hG.median x z y :=
  (hG.median_eq_of_isMedian (hG.isMedian_median x y z).comm_right).symm

@[simp] lemma IsMedianGraph.median_self_left (hG : IsMedianGraph G) (x y : V) :
    hG.median x x y = x := hG.median_eq_of_isMedian (isMedian_self_left x y)

@[simp] lemma IsMedianGraph.median_self_right (hG : IsMedianGraph G) (x y : V) :
    hG.median x y y = y := hG.median_eq_of_isMedian (isMedian_self_right x y)

@[simp] lemma IsMedianGraph.median_self_mid (hG : IsMedianGraph G) (x y : V) :
    hG.median x y x = x := hG.median_eq_of_isMedian (isMedian_self_mid x y)

/-- Every median graph is triangle-free. -/
theorem IsMedianGraph.triangle_free (hG : IsMedianGraph G) {x y z : V}
    (hxy : G.Adj x y) (hyz : G.Adj y z) (hzx : G.Adj z x) : False := by
  obtain ⟨m, ⟨h1, h2, h3⟩, _⟩ := hG.existsUnique_median x y z
  rw [G.dist_eq_one_iff_adj.mpr hxy, G.dist_comm (u := m) (v := y)] at h1
  rw [G.dist_eq_one_iff_adj.mpr hyz, G.dist_comm (u := m) (v := z)] at h2
  rw [G.dist_eq_one_iff_adj.mpr hzx, G.dist_comm (u := m) (v := x)] at h3
  omega

/-- Every median graph contains no $K_{2,3}$ subgraph. -/
theorem IsMedianGraph.no_k23 (hG : IsMedianGraph G) {u₁ u₂ v₁ v₂ v₃ : V}
    (hu : u₁ ≠ u₂) (h12 : v₁ ≠ v₂) (h23 : v₂ ≠ v₃) (h31 : v₃ ≠ v₁)
    (ha₁ : G.Adj u₁ v₁) (ha₂ : G.Adj u₁ v₂) (ha₃ : G.Adj u₁ v₃)
    (hb₁ : G.Adj u₂ v₁) (hb₂ : G.Adj u₂ v₂) (hb₃ : G.Adj u₂ v₃) : False := by
  have dist_two : ∀ {a b : V}, a ≠ b → G.Adj u₁ a → G.Adj u₁ b → G.dist a b = 2 := by
    intro a b hab ha hb
    have hle : G.dist a b ≤ 2 := by
      have htri := hG.1.dist_triangle (u := a) (v := u₁) (w := b)
      rw [G.dist_eq_one_iff_adj.mpr ha.symm, G.dist_eq_one_iff_adj.mpr hb] at htri; exact htri
    have hne0 : G.dist a b ≠ 0 := fun h0 ↦ hab (hG.1.dist_eq_zero_iff.mp h0)
    have hne1 : G.dist a b ≠ 1 := fun h1 ↦
      hG.triangle_free ha (G.dist_eq_one_iff_adj.mp h1) hb.symm
    omega
  have mkMed : ∀ {u : V}, G.Adj u v₁ → G.Adj u v₂ → G.Adj u v₃ → IsMedian G v₁ v₂ v₃ u :=
    fun h₁ h₂ h₃ ↦ ⟨by rw [dist_two h12 ha₁ ha₂, G.dist_eq_one_iff_adj.mpr h₁.symm,
        G.dist_eq_one_iff_adj.mpr h₂],
      by rw [dist_two h23 ha₂ ha₃, G.dist_eq_one_iff_adj.mpr h₂.symm,
        G.dist_eq_one_iff_adj.mpr h₃],
      by rw [dist_two h31 ha₃ ha₁, G.dist_eq_one_iff_adj.mpr h₃.symm,
        G.dist_eq_one_iff_adj.mpr h₁]⟩
  exact hu ((hG.median_eq_of_isMedian (mkMed ha₁ ha₂ ha₃)).symm.trans
    (hG.median_eq_of_isMedian (mkMed hb₁ hb₂ hb₃)))

/-- **Quadrangle Condition**: in a median graph, if `w` is adjacent to distinct vertices `y, z`
with `dist x y = dist x z = k` and `dist x w = k + 1`, then `m = median x y z` is adjacent to both
`y` and `z` and satisfies `dist x m + 1 = k`. -/
theorem IsMedianGraph.quadrangle_condition (hG : IsMedianGraph G) {x y z w : V} {k : ℕ}
    (hyz : y ≠ z) (hwy : G.Adj w y) (hwz : G.Adj w z)
    (hxy : G.dist x y = k) (hxz : G.dist x z = k) :
    ∃ m : V, G.Adj m y ∧ G.Adj m z ∧ G.dist x m + 1 = k := by
  have hyz_dist : G.dist y z = 2 := by
    have hle : G.dist y z ≤ 2 := by
      have ht := hG.1.dist_triangle (u := y) (v := w) (w := z)
      rw [G.dist_eq_one_iff_adj.mpr hwy.symm, G.dist_eq_one_iff_adj.mpr hwz] at ht; exact ht
    have hne0 : G.dist y z ≠ 0 := fun h0 ↦ hyz (hG.1.dist_eq_zero_iff.mp h0)
    have hne1 : G.dist y z ≠ 1 := fun h1 ↦
      hG.triangle_free hwy (G.dist_eq_one_iff_adj.mp h1) hwz.symm
    omega
  have hm := hG.isMedian_median x y z
  have h1 := hm.1; have h2 := hm.2.1; have h3 := hm.2.2
  rw [hxy] at h1; rw [hyz_dist, G.dist_comm (u := y) (v := hG.median x y z)] at h2
  rw [G.dist_comm (u := z) (v := x), hxz, G.dist_comm (u := z) (v := hG.median x y z),
    G.dist_comm (u := hG.median x y z) (v := x)] at h3
  have hne0 : k ≠ 0 := by
    rintro rfl
    exact hyz ((hG.1.dist_eq_zero_iff.mp hxy).symm.trans (hG.1.dist_eq_zero_iff.mp hxz))
  rcases k with _ | k'
  · exact absurd rfl hne0
  · exact ⟨hG.median x y z, G.dist_eq_one_iff_adj.mp (by omega),
      G.dist_eq_one_iff_adj.mp (by omega), by omega⟩

/-- Every median graph is $2$-colorable (bipartite): for any basepoint `v₀`, the parity
`fun v ↦ decide (G.dist v₀ v % 2 = 1)` assigns opposite colors to adjacent vertices. -/
theorem IsMedianGraph.isBipartite (hG : IsMedianGraph G) :
    ∃ c : V → Bool, ∀ ⦃u v : V⦄, G.Adj u v → c u ≠ c v := by
  obtain ⟨v₀⟩ := hG.1.nonempty
  refine ⟨fun v ↦ decide (G.dist v₀ v % 2 = 1), fun u v huv hcol ↦ ?_⟩
  have hpar : G.dist v₀ u % 2 = G.dist v₀ v % 2 := by
    by_cases hu : G.dist v₀ u % 2 = 1 <;> by_cases hv : G.dist v₀ v % 2 = 1 <;> simp_all
  have hle₁ : G.dist v₀ u ≤ G.dist v₀ v + 1 := by
    have ht := hG.1.dist_triangle (u := v₀) (v := v) (w := u)
    rw [G.dist_eq_one_iff_adj.mpr huv.symm] at ht; exact ht
  have hle₂ : G.dist v₀ v ≤ G.dist v₀ u + 1 := by
    have ht := hG.1.dist_triangle (u := v₀) (v := u) (w := v)
    rw [G.dist_eq_one_iff_adj.mpr huv] at ht; exact ht
  have heq : G.dist v₀ u = G.dist v₀ v := by omega
  obtain ⟨m, ⟨h1, h2, h3⟩, _⟩ := hG.existsUnique_median v₀ u v
  rw [G.dist_eq_one_iff_adj.mpr huv, G.dist_comm (u := u) (v := m)] at h2
  rw [G.dist_comm (u := v) (v := v₀), G.dist_comm (u := v) (v := m),
    G.dist_comm (u := m) (v := v₀), ← heq] at h3
  omega

end MedianGraph
end SimpleGraph

/-! ### 2. Hyperplanes, Crossing Parity, and Exact Hamming Isometry -/

namespace SquareComplex

section Hyperplanes
variable {V E : Type*} (X : SquareComplex V E)

/-- Elementary parallelism relation on oriented edges: an edge is parallel to its opposite and to
the opposite side of any square containing it. -/
@[expose] def ParallelEdgeRel (e f : E) : Prop :=
  f = X.opp e ∨ ∃ e₂ e₄, X.isSquare e e₂ (X.opp f) e₄

/-- A *hyperplane* (parallelism class of edges) of a square complex `X`. -/
@[expose] def Hyperplane : Type _ := Quot X.ParallelEdgeRel

/-- The hyperplane determined by an oriented edge `e`. -/
@[expose] def hyperplaneOf (e : E) : X.Hyperplane := Quot.mk X.ParallelEdgeRel e

@[simp] lemma hyperplaneOf_opp (e : E) : X.hyperplaneOf (X.opp e) = X.hyperplaneOf e :=
  (Quot.sound (r := X.ParallelEdgeRel) (Or.inl rfl)).symm

lemma hyperplaneOf_opposite_of_isSquare {e₁ e₂ e₃ e₄ : E} (h : X.isSquare e₁ e₂ e₃ e₄) :
    X.hyperplaneOf e₁ = X.hyperplaneOf e₃ := by
  have hrel : X.ParallelEdgeRel e₁ (X.opp e₃) := Or.inr ⟨e₂, e₄, by simpa only [X.opp_opp] using h⟩
  exact (Quot.sound (r := X.ParallelEdgeRel) hrel).trans (X.hyperplaneOf_opp e₃)

/-- Number of edges in `w` belonging to hyperplane `H`. -/
noncomputable def crossingCount (w : List E) (H : X.Hyperplane) : ℕ :=
  (w.filter fun e ↦ @decide (X.hyperplaneOf e = H) (Classical.propDecidable _)).length

/-- Parity (`true` iff odd) of the number of crossings of hyperplane `H` along `w`. -/
noncomputable def crossingParity (w : List E) (H : X.Hyperplane) : Bool :=
  w.foldr (fun e b ↦ @ite _ (X.hyperplaneOf e = H) (Classical.propDecidable _) (!b) b) false

@[simp] lemma crossingCount_nil (H : X.Hyperplane) : X.crossingCount [] H = 0 := by
  rw [crossingCount]; rfl

@[simp] lemma crossingCount_cons (e : E) (w : List E) (H : X.Hyperplane) :
    X.crossingCount (e :: w) H =
      (@ite _ (X.hyperplaneOf e = H) (Classical.propDecidable _) 1 0) + X.crossingCount w H := by
  classical
  by_cases h : X.hyperplaneOf e = H <;> simp [crossingCount, h, add_comm]

@[simp] lemma crossingCount_append (w₁ w₂ : List E) (H : X.Hyperplane) :
    X.crossingCount (w₁ ++ w₂) H = X.crossingCount w₁ H + X.crossingCount w₂ H := by
  classical
  simp [crossingCount, List.filter_append]

@[simp] lemma crossingParity_nil (H : X.Hyperplane) : X.crossingParity [] H = false := by
  rw [crossingParity]; rfl

@[simp] lemma crossingParity_cons (e : E) (w : List E) (H : X.Hyperplane) :
    X.crossingParity (e :: w) H =
      @ite _ (X.hyperplaneOf e = H) (Classical.propDecidable _)
        (!X.crossingParity w H) (X.crossingParity w H) := by
  rw [crossingParity, List.foldr_cons]; rfl

lemma crossingParity_append (w₁ w₂ : List E) (H : X.Hyperplane) :
    X.crossingParity (w₁ ++ w₂) H = xor (X.crossingParity w₁ H) (X.crossingParity w₂ H) := by
  classical
  induction w₁ with
  | nil => simp
  | cons e w ih =>
    simp only [List.cons_append, crossingParity_cons, ih]
    by_cases h : X.hyperplaneOf e = H <;> cases X.crossingParity w H <;>
      cases X.crossingParity w₂ H <;> simp [h]

lemma crossingParity_eq_decide_odd (w : List E) (H : X.Hyperplane) :
    X.crossingParity w H = decide (X.crossingCount w H % 2 = 1) := by
  classical
  induction w with
  | nil => simp
  | cons e w ih =>
    simp only [crossingParity_cons, crossingCount_cons, ih]
    by_cases h : X.hyperplaneOf e = H
    · simp only [h, ↓reduceIte]
      rcases Nat.mod_two_eq_zero_or_one (X.crossingCount w H) with h0 | h1
      · simp [h0, Nat.add_mod]
      · simp [h1, Nat.add_mod]
    · simp [h]

variable {X}

lemma crossingCount_squareFlipStep {w₁ w₂ : List E} (h : X.SquareFlipStep w₁ w₂)
    (H : X.Hyperplane) : X.crossingCount w₁ H = X.crossingCount w₂ H := by
  classical
  cases h with
  | @flip _ _ e₁ e₂ e₃ e₄ hsq =>
    have h13 := X.hyperplaneOf_opposite_of_isSquare hsq
    have h24 := X.hyperplaneOf_opposite_of_isSquare (X.isSquare_rot hsq)
    simp only [crossingCount_append, crossingCount_cons, X.hyperplaneOf_opp, h13, h24]; omega

lemma crossingCount_squareSwapEquiv {w₁ w₂ : List E} (h : X.SquareSwapEquiv w₁ w₂)
    (H : X.Hyperplane) : X.crossingCount w₁ H = X.crossingCount w₂ H := by
  induction h with
  | refl => rfl
  | tail _ hs ih => exact ih.trans (crossingCount_squareFlipStep hs H)

lemma crossingParity_backtrackStep {u v : V} {w₁ w₂ : List E} (h : X.BacktrackStep u v w₁ w₂)
    (H : X.Hyperplane) : X.crossingParity w₁ H = X.crossingParity w₂ H := by
  have hpair : ∀ (p s : List E) (e : E),
      X.crossingParity (p ++ e :: X.opp e :: s) H = X.crossingParity (p ++ s) H := fun p s e ↦ by
    simp only [crossingParity_append, crossingParity_cons, X.hyperplaneOf_opp]
    by_cases he : X.hyperplaneOf e = H <;> simp [he]
  cases h with | delete _ _ _ => exact hpair _ _ _ | insert _ _ _ => exact (hpair _ _ _).symm

/-- Combinatorially homotopic paths cross every hyperplane with identical parity. -/
theorem crossingParity_homotopic {u v : V} {w₁ w₂ : List E} (h : X.Homotopic u v w₁ w₂)
    (H : X.Hyperplane) : X.crossingParity w₁ H = X.crossingParity w₂ H := by
  induction h with
  | refl => rfl
  | tail _ hs ih =>
    rw [ih]
    cases hs with
    | squareFlip _ hf =>
      rw [X.crossingParity_eq_decide_odd, X.crossingParity_eq_decide_odd,
        crossingCount_squareFlipStep hf H]
    | backtrack hb => exact crossingParity_backtrackStep hb H

/-- Every pair of edges in the same hyperplane is connected by a combinatorial corridor
`X.ParallelPush` (possibly reversing the terminal edge). -/
lemma exists_parallelPush_of_hyperplaneOf_eq {e₁ e₂ : E}
    (heq : X.hyperplaneOf e₁ = X.hyperplaneOf e₂) :
    ∃ u v, X.ParallelPush e₁ u v e₂ ∨ X.ParallelPush e₁ u v (X.opp e₂) := by
  have hgo : ∀ {a b : E}, Relation.EqvGen X.ParallelEdgeRel a b →
      ∃ u v, X.ParallelPush a u v b ∨ X.ParallelPush a u v (X.opp b) := by
    intro a b hgen
    induction hgen with
    | rel x y hrel =>
      rcases hrel with rfl | ⟨e₂', e₄', hsq⟩
      · exact ⟨[], [], Or.inr (by simpa only [X.opp_opp] using ParallelPush.nil x)⟩
      · exact ⟨[e₂'], [X.opp e₄'], Or.inl (.cons (by simpa only [X.opp_opp] using hsq) (.nil y))⟩
    | refl x => exact ⟨[], [], Or.inl (.nil x)⟩
    | symm _ _ _ ih =>
      obtain ⟨u, v, h | h⟩ := ih
      · exact ⟨X.reversePath u, X.reversePath v, Or.inl h.reverse⟩
      · exact ⟨X.reversePath v, X.reversePath u, Or.inr (by
          simpa only [X.opp_opp] using h.symm_opp.reverse)⟩
    | trans _ _ _ _ _ ih₁ ih₂ =>
      obtain ⟨u₁, v₁, h₁ | h₁⟩ := ih₁
      · obtain ⟨u₂, v₂, h₂ | h₂⟩ := ih₂
        · exact ⟨u₁ ++ u₂, v₁ ++ v₂, Or.inl (h₁.append h₂)⟩
        · exact ⟨u₁ ++ u₂, v₁ ++ v₂, Or.inr (h₁.append h₂)⟩
      · obtain ⟨u₂, v₂, h₂ | h₂⟩ := ih₂
        · exact ⟨u₁ ++ v₂, v₁ ++ u₂, Or.inr (h₁.append h₂.symm_opp)⟩
        · exact ⟨u₁ ++ v₂, v₁ ++ u₂, Or.inl (by
            simpa only [X.opp_opp] using h₁.append h₂.symm_opp)⟩
  exact hgo (Quot.eq.mp heq)

/-- **Geodesics Cross Each Hyperplane At Most Once**: under `IsSimplyConnected`,
`IsEmbeddedSquares`, `NoSharedConsecutiveEdges`, and `ThreeSquareCyclesSpanCube`, every reduced
(equivalently geodesic) path crosses each hyperplane at most once. -/
theorem crossingCount_le_one_of_isReduced (hSC : X.IsSimplyConnected) (hEmb : X.IsEmbeddedSquares)
    (hNoSh : X.NoSharedConsecutiveEdges) (hCube : X.ThreeSquareCyclesSpanCube)
    {u v : V} {w : List E} (hp : X.IsPath u w v) (hred : X.IsReduced w) (H : X.Hyperplane) :
    X.crossingCount w H ≤ 1 := by
  classical
  by_contra hgt; push Not at hgt
  have hsplit : ∀ {l : List E}, 2 ≤ X.crossingCount l H →
      ∃ p e₁ mid e₂ s, l = p ++ e₁ :: mid ++ e₂ :: s ∧
        X.hyperplaneOf e₁ = H ∧ X.hyperplaneOf e₂ = H := by
    intro l; induction l with
    | nil => simp
    | cons a t ih =>
      intro hc
      by_cases ha : X.hyperplaneOf a = H
      · simp only [crossingCount_cons, ha, ↓reduceIte] at hc
        have hpos : 0 < (t.filter fun e ↦ decide (X.hyperplaneOf e = H)).length := by
          change 0 < X.crossingCount t H; omega
        obtain ⟨e₂, he₂⟩ := List.exists_mem_of_ne_nil _ (List.ne_nil_of_length_pos hpos)
        rw [List.mem_filter] at he₂
        obtain ⟨mid, s, rfl⟩ := List.append_of_mem he₂.1
        exact ⟨[], a, mid, e₂, s, rfl, ha, of_decide_eq_true he₂.2⟩
      · simp only [crossingCount_cons, ha, ↓reduceIte, zero_add] at hc
        obtain ⟨p, e₁, mid, e₂, s, rfl, h1, h2⟩ := ih hc
        exact ⟨a :: p, e₁, mid, e₂, s, rfl, h1, h2⟩
  obtain ⟨p, e₁, mid, e₂, s, rfl, h1H, h2H⟩ := hsplit hgt
  have hp_ps : X.IsPath u ((p ++ (e₁ :: mid ++ [e₂])) ++ s) v := by
    simpa only [List.append_assoc, List.cons_append, List.singleton_append,
      List.nil_append] using hp
  obtain ⟨m₁, hm₁, _⟩ := isPath_append.mp hp_ps
  obtain ⟨m₂, _, hp_mid_raw⟩ := isPath_append.mp hm₁
  obtain ⟨_, hp_m2_raw⟩ := isPath_cons.mp hp_mid_raw
  obtain ⟨m₃, hpm, hpe₂⟩ := isPath_append.mp hp_m2_raw
  obtain ⟨hsrc₂, htgt₂⟩ := isPath_singleton.mp hpe₂
  have hp_mid : X.IsPath (X.tgt e₁) mid (X.src e₂) := hsrc₂ ▸ hpm
  have hp_m2 : X.IsPath (X.tgt e₁) (mid ++ [e₂]) (X.tgt e₂) := htgt₂ ▸ hp_m2_raw
  have hred_sub : X.IsReduced (e₁ :: mid ++ [e₂]) := by
    have h1 : X.IsReduced ((p ++ (e₁ :: mid ++ [e₂])) ++ s) := by
      simpa only [List.append_assoc, List.cons_append, List.singleton_append,
        List.nil_append] using hred
    exact h1.of_append_left.of_append_right
  have hred_m2 : X.IsReduced (mid ++ [e₂]) := by
    simpa using hred_sub.of_append_right (w₁ := [e₁]) (w₂ := mid ++ [e₂])
  have hred_mid : X.IsReduced mid := hred_m2.of_append_left
  obtain ⟨q, q', hcor | hcor⟩ := exists_parallelPush_of_hyperplaneOf_eq (h1H.trans h2H.symm)
  · have hred_q := reducesTo_of_homotopic hEmb hNoSh hCube hcor.isPath_left
      (hSC.homotopic_of_isPath hcor.isPath_left hp_m2) hred_m2
    obtain ⟨v', hcor'⟩ := hcor.push_reducesTo hNoSh hCube hred_q
    obtain ⟨_, _, _, _, _, hlast⟩ := hcor'.split_append
    cases hlast with
    | @cons _ _ _ _ _ _ _ hsq_last hp_nil =>
      cases hp_nil
      exact (isEmbeddedSquares_iff_diag_ne X).mp hEmb (X.isSquare_rot hsq_last)
        (by rw [← X.isSquare_tgt_two (X.isSquare_rot hsq_last), X.tgt_opp])
  · have hq_path : X.IsPath (X.tgt e₁) q (X.src e₂) := by
      simpa only [X.tgt_opp] using hcor.isPath_left
    have hred_q := reducesTo_of_homotopic hEmb hNoSh hCube hq_path
      (hSC.homotopic_of_isPath hq_path hp_mid) hred_mid
    obtain ⟨v', hcor'⟩ := hcor.push_reducesTo hNoSh hCube hred_q
    have hsw : X.SquareSwapEquiv (e₁ :: mid ++ [e₂]) (v' ++ X.opp e₂ :: e₂ :: []) := by
      simpa only [List.cons_append, List.append_assoc, List.singleton_append, List.nil_append] using
        hcor'.squareSwapEquiv_cons.append_right [e₂]
    exact hred_sub v' [] (X.opp e₂) (by simpa only [X.opp_opp] using hsw)

lemma crossingParity_eq_true_iff_mem_of_isReduced (hSC : X.IsSimplyConnected)
    (hEmb : X.IsEmbeddedSquares) (hNoSh : X.NoSharedConsecutiveEdges)
    (hCube : X.ThreeSquareCyclesSpanCube) {u v : V} {w : List E}
    (hp : X.IsPath u w v) (hred : X.IsReduced w) (H : X.Hyperplane) :
    X.crossingParity w H = true ↔ H ∈ w.map X.hyperplaneOf := by
  classical
  rw [X.crossingParity_eq_decide_odd, decide_eq_true_eq]
  have hle := crossingCount_le_one_of_isReduced hSC hEmb hNoSh hCube hp hred H
  constructor
  · intro hodd
    have hpos : 0 < (w.filter fun e ↦ decide (X.hyperplaneOf e = H)).length := by
      change 0 < X.crossingCount w H; omega
    obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil _ (List.ne_nil_of_length_pos hpos)
    rw [List.mem_filter] at he; exact List.mem_map.mpr ⟨e, he.1, of_decide_eq_true he.2⟩
  · intro hmem
    obtain ⟨e, he_w, rfl⟩ := List.mem_map.mp hmem
    have hpos : 0 < X.crossingCount w (X.hyperplaneOf e) :=
      List.length_pos_of_mem (List.mem_filter.mpr ⟨he_w, decide_eq_true rfl⟩)
    omega

lemma nodup_map_hyperplaneOf_of_isReduced (hSC : X.IsSimplyConnected)
    (hEmb : X.IsEmbeddedSquares) (hNoSh : X.NoSharedConsecutiveEdges)
    (hCube : X.ThreeSquareCyclesSpanCube) {u v : V} {w : List E}
    (hp : X.IsPath u w v) (hred : X.IsReduced w) :
    (w.map X.hyperplaneOf).Nodup := by
  classical
  induction w generalizing u with
  | nil => exact List.nodup_nil
  | cons e t ih =>
    obtain ⟨_, hpt⟩ := isPath_cons.mp hp
    have hred_t : X.IsReduced t := by simpa using hred.of_append_right (w₁ := [e]) (w₂ := t)
    rw [List.map_cons, List.nodup_cons]
    refine ⟨fun hmem ↦ ?_, ih hpt hred_t⟩
    obtain ⟨e', he'_t, heq⟩ := List.mem_map.mp hmem
    have hpos : 0 < X.crossingCount t (X.hyperplaneOf e) :=
      List.length_pos_of_mem (List.mem_filter.mpr ⟨he'_t, decide_eq_true heq⟩)
    have hle := crossingCount_le_one_of_isReduced hSC hEmb hNoSh hCube hp hred (X.hyperplaneOf e)
    simp only [crossingCount_cons, ↓reduceIte] at hle; omega

variable (X)

/-- The canonical hyperplane-crossing parity embedding `V → (X.Hyperplane → Bool)` based at
`v₀ : V`: the `H`-th bit of `hyperplaneEmbed v₀ v` is `true` iff every path from `v₀` to `v`
crosses `H` an odd number of times. -/
noncomputable def hyperplaneEmbed (v₀ v : V) (H : X.Hyperplane) : Bool :=
  @dite _ (∃ w, X.IsPath v₀ w v) (Classical.propDecidable _)
    (fun h ↦ X.crossingParity h.choose H) (fun _ ↦ false)

/-- The set of hyperplanes separating `u` and `v` in the hyperplane parity embedding based at
`v₀`. -/
@[expose] def hyperplaneDiff (v₀ u v : V) : Set X.Hyperplane :=
  { H | X.hyperplaneEmbed v₀ u H ≠ X.hyperplaneEmbed v₀ v H }

variable {X}

lemma hyperplaneEmbed_eq_crossingParity (hSC : X.IsSimplyConnected) {v₀ v : V} {w : List E}
    (hp : X.IsPath v₀ w v) (H : X.Hyperplane) :
    X.hyperplaneEmbed v₀ v H = X.crossingParity w H := by
  have hex : ∃ w', X.IsPath v₀ w' v := ⟨w, hp⟩
  simp only [hyperplaneEmbed, hex, ↓reduceDIte]
  exact crossingParity_homotopic (hSC.homotopic_of_isPath hex.choose_spec hp) H

@[simp] lemma hyperplaneEmbed_self (hSC : X.IsSimplyConnected) (v₀ : V) (H : X.Hyperplane) :
    X.hyperplaneEmbed v₀ v₀ H = false := by
  rw [hyperplaneEmbed_eq_crossingParity hSC (isPath_nil.mpr rfl), crossingParity_nil]

lemma hyperplaneEmbed_xor (hSC : X.IsSimplyConnected) (v₀ : V) {u v : V} {w : List E}
    (hp : X.IsPath u w v) (H : X.Hyperplane) :
    xor (X.hyperplaneEmbed v₀ u H) (X.hyperplaneEmbed v₀ v H) = X.crossingParity w H := by
  obtain ⟨p, hpp, _⟩ := X.exists_isPath_length_eq_dist (hSC.1 v₀ u)
  rw [hyperplaneEmbed_eq_crossingParity hSC hpp,
    hyperplaneEmbed_eq_crossingParity hSC (hpp.append hp), crossingParity_append]
  cases X.crossingParity p H <;> cases X.crossingParity w H <;> rfl

lemma hyperplaneDiff_eq_setOf_mem_geodesic (hSC : X.IsSimplyConnected) (hEmb : X.IsEmbeddedSquares)
    (hNoSh : X.NoSharedConsecutiveEdges) (hCube : X.ThreeSquareCyclesSpanCube)
    (v₀ : V) {u v : V} {g : List E} (hpg : X.IsPath u g v)
    (hgeo : g.length = X.oneSkeleton.dist u v) :
    X.hyperplaneDiff v₀ u v = { H | H ∈ g.map X.hyperplaneOf } := by
  ext H
  simp only [hyperplaneDiff, Set.mem_ofPred_eq]
  have hxor := hyperplaneEmbed_xor hSC v₀ hpg H
  have hiff := crossingParity_eq_true_iff_mem_of_isReduced hSC hEmb hNoSh hCube hpg
    (isReduced_of_length_eq_dist hpg hgeo) H
  rw [← hiff, ← hxor]
  cases X.hyperplaneEmbed v₀ u H <;> cases X.hyperplaneEmbed v₀ v H <;> simp

/-- For any two vertices `u, v`, the set of hyperplanes separating `u` and `v` is finite. -/
theorem finite_hyperplaneDiff (hSC : X.IsSimplyConnected) (hEmb : X.IsEmbeddedSquares)
    (hNoSh : X.NoSharedConsecutiveEdges) (hCube : X.ThreeSquareCyclesSpanCube)
    (v₀ u v : V) : (X.hyperplaneDiff v₀ u v).Finite := by
  obtain ⟨g, hpg, hgeo⟩ := X.exists_isPath_length_eq_dist (hSC.1 u v)
  rw [hyperplaneDiff_eq_setOf_mem_geodesic hSC hEmb hNoSh hCube v₀ hpg hgeo]
  exact (g.map X.hyperplaneOf).finite_toSet

/-- **Exact Hamming Distance Isometry**: under `IsSimplyConnected`, `IsEmbeddedSquares`,
`NoSharedConsecutiveEdges`, and `ThreeSquareCyclesSpanCube`, graph distance in `X.oneSkeleton`
equals the cardinality of the set of hyperplanes separating `u` and `v`. -/
theorem dist_eq_ncard_hyperplaneDiff (hSC : X.IsSimplyConnected) (hEmb : X.IsEmbeddedSquares)
    (hNoSh : X.NoSharedConsecutiveEdges) (hCube : X.ThreeSquareCyclesSpanCube)
    (v₀ u v : V) :
    X.oneSkeleton.dist u v = (X.hyperplaneDiff v₀ u v).ncard := by
  classical
  obtain ⟨g, hpg, hgeo⟩ := X.exists_isPath_length_eq_dist (hSC.1 u v)
  rw [hyperplaneDiff_eq_setOf_mem_geodesic hSC hEmb hNoSh hCube v₀ hpg hgeo, ← hgeo]
  have hnd := nodup_map_hyperplaneOf_of_isReduced hSC hEmb hNoSh hCube hpg
    (isReduced_of_length_eq_dist hpg hgeo)
  have hset : { H | H ∈ g.map X.hyperplaneOf } = ((g.map X.hyperplaneOf).toFinset : Set _) := by
    ext H; simp
  rw [hset, Set.ncard_coe_finset, List.toFinset_card_of_nodup hnd, List.length_map]

/-- The hyperplane parity map `X.hyperplaneEmbed v₀ : V → (X.Hyperplane → Bool)` is injective. -/
theorem hyperplaneEmbed_injective (hSC : X.IsSimplyConnected) (hEmb : X.IsEmbeddedSquares)
    (hNoSh : X.NoSharedConsecutiveEdges) (hCube : X.ThreeSquareCyclesSpanCube) (v₀ : V) :
    Function.Injective (X.hyperplaneEmbed v₀) := by
  intro u v huv
  have hdiff : X.hyperplaneDiff v₀ u v = ∅ := by ext H; simp [hyperplaneDiff, huv]
  have hdist : X.oneSkeleton.dist u v = 0 := by
    rw [dist_eq_ncard_hyperplaneDiff hSC hEmb hNoSh hCube v₀ u v, hdiff, Set.ncard_empty]
  exact hSC.1.dist_eq_zero_iff.mp hdist

end Hyperplanes

/-! ### 3. Median Graph Theorem, Median-Closed Image, and Halfspace Convexity -/

section MedianTheorem
variable {V E : Type*} {X : SquareComplex V E}

/-- If `g₁` and `g₂` are both reduced paths whose concatenation `g₁ ++ g₂` is not reduced, then
some boundary edge `e` can be square-swapped to the end of `g₁` and `X.opp e` to the start of
`g₂`. -/
private lemma exists_boundary_cancel_of_not_isReduced (hEmb : X.IsEmbeddedSquares)
    (hNoSh : X.NoSharedConsecutiveEdges) (hCube : X.ThreeSquareCyclesSpanCube)
    {g₁ g₂ : List E} (hred₁ : X.IsReduced g₁) (hred₂ : X.IsReduced g₂)
    (hnot : ¬ X.IsReduced (g₁ ++ g₂)) :
    ∃ (e : E) (g₁' g₂' : List E),
      X.SquareSwapEquiv g₁ (g₁' ++ [e]) ∧ X.SquareSwapEquiv g₂ (X.opp e :: g₂') := by
  induction g₁ generalizing g₂ with
  | nil => exact absurd hred₂ (by simpa using hnot)
  | cons a t ih =>
    have hred_t : X.IsReduced t := by simpa using hred₁.of_append_right (w₁ := [a]) (w₂ := t)
    by_cases ht : X.IsReduced (t ++ g₂)
    · rw [List.cons_append, isReduced_iff] at hnot; push Not at hnot
      obtain ⟨p, s, f, hswap⟩ := hnot
      have hex := prefix_exchange_of_isReduced hEmb hNoSh hCube ht hswap
      obtain ⟨q, u, v, g, heq, hcor, _⟩ :=
        ParallelPush.track_squareSwapEquiv hNoSh hCube hex.symm
      have hlen_u : t.length ≤ u.length := by
        by_contra hlt; push Not at hlt
        let k := t.length - u.length - 1
        have ht_eq : t = (u ++ g :: v).take t.length := by
          simpa only [List.take_left] using congrArg (List.take t.length) heq
        have ht_split : t = u ++ g :: v.take k := by
          rw [ht_eq, List.take_append, List.take_of_length_le (by omega),
            show t.length - u.length = k + 1 by omega, List.take_succ_cons]
        have hc : X.SquareSwapEquiv (X.opp a :: (q ++ v.take k)) (u ++ g :: v.take k) := by
          simpa only [List.cons_append, List.append_assoc, List.singleton_append,
            List.nil_append] using hcor.squareSwapEquiv_cons.append_right (v.take k)
        have hback : X.SquareSwapEquiv (a :: t) ([] ++ a :: X.opp a :: (q ++ v.take k)) := by
          simpa only [List.nil_append, List.singleton_append, ← ht_split] using
            hc.symm.append_left [a]
        exact hred₁ [] (q ++ v.take k) a hback
      have htake : u.take t.length = t := by
        have h1 := congrArg (List.take t.length) heq
        rw [List.take_left, List.take_append_of_le_length hlen_u] at h1; exact h1.symm
      have hu_split : u = t ++ u.drop t.length := by
        have hcat := (List.take_append_drop t.length u).symm
        rwa [htake] at hcat
      have hg₂_eq : g₂ = u.drop t.length ++ g :: v := by
        have h1 := congrArg (List.drop t.length) heq
        rw [List.drop_left, List.drop_append_of_le_length hlen_u] at h1; exact h1
      have hcor_split := hcor.symm_opp
      rw [hu_split] at hcor_split
      obtain ⟨q₁, q₂, e_mid, _, hp₁, hp₂⟩ := hcor_split.split_append
      refine ⟨e_mid, q₁, q₂ ++ v, by simpa only [X.opp_opp] using hp₁.squareSwapEquiv_cons, ?_⟩
      rw [hg₂_eq]
      simpa only [List.cons_append, List.append_assoc, List.singleton_append, List.nil_append,
        X.opp_opp] using (hp₂.symm_opp.squareSwapEquiv_cons.append_right v).symm
    · obtain ⟨e, t', g₂', ht_sw, hg₂_sw⟩ := ih hred_t hred₂ ht
      exact ⟨e, a :: t', g₂', by
        simpa only [List.cons_append, List.singleton_append, List.nil_append] using
          ht_sw.append_left [a], hg₂_sw⟩

/-- Coordinatewise characterization of any metric median under `hyperplaneEmbed`: if `m` is a
median of `(x, y, z)` in `X.oneSkeleton`, then `Φ m H = Bool.median3 (Φ x H) (Φ y H) (Φ z H)`
for every hyperplane `H`. -/
theorem hyperplaneEmbed_eq_median3_of_isMedian (hSC : X.IsSimplyConnected)
    (hEmb : X.IsEmbeddedSquares) (hNoSh : X.NoSharedConsecutiveEdges)
    (hCube : X.ThreeSquareCyclesSpanCube) (v₀ : V) {x y z m : V}
    (hm : SimpleGraph.IsMedian X.oneSkeleton x y z m) (H : X.Hyperplane) :
    X.hyperplaneEmbed v₀ m H =
      Bool.median3 (X.hyperplaneEmbed v₀ x H) (X.hyperplaneEmbed v₀ y H)
        (X.hyperplaneEmbed v₀ z H) := by
  have hbetween : ∀ {a b c : V},
      X.oneSkeleton.dist a b = X.oneSkeleton.dist a c + X.oneSkeleton.dist c b →
      X.hyperplaneEmbed v₀ a H = X.hyperplaneEmbed v₀ b H →
      X.hyperplaneEmbed v₀ c H = X.hyperplaneEmbed v₀ a H := by
    intro a b c hdist hab
    have hsub : X.hyperplaneDiff v₀ a b ⊆ X.hyperplaneDiff v₀ a c ∪ X.hyperplaneDiff v₀ c b := by
      intro H' hne
      by_contra hnot; simp only [Set.mem_union, hyperplaneDiff, Set.mem_ofPred_eq, not_or,
        not_not] at hnot
      exact hne (hnot.1.trans hnot.2)
    have hdisj : X.hyperplaneDiff v₀ a c ∩ X.hyperplaneDiff v₀ c b = ∅ := by
      have hfin₁ := finite_hyperplaneDiff hSC hEmb hNoSh hCube v₀ a c
      have hfin₂ := finite_hyperplaneDiff hSC hEmb hNoSh hCube v₀ c b
      have hnc : (X.hyperplaneDiff v₀ a b).ncard =
          (X.hyperplaneDiff v₀ a c).ncard + (X.hyperplaneDiff v₀ c b).ncard := by
        rw [← dist_eq_ncard_hyperplaneDiff hSC hEmb hNoSh hCube v₀ a b,
          ← dist_eq_ncard_hyperplaneDiff hSC hEmb hNoSh hCube v₀ a c,
          ← dist_eq_ncard_hyperplaneDiff hSC hEmb hNoSh hCube v₀ c b]; exact hdist
      have hle_u := Set.ncard_le_ncard hsub (hfin₁.union hfin₂)
      have hun := Set.ncard_union_add_ncard_inter (X.hyperplaneDiff v₀ a c)
        (X.hyperplaneDiff v₀ c b) hfin₁ hfin₂
      have hzero : (X.hyperplaneDiff v₀ a c ∩ X.hyperplaneDiff v₀ c b).ncard = 0 := by omega
      exact (Set.ncard_eq_zero (hfin₁.subset Set.inter_subset_left)).mp hzero
    by_contra hne
    have hmem : H ∈ X.hyperplaneDiff v₀ a c ∩ X.hyperplaneDiff v₀ c b :=
      ⟨Ne.symm hne, fun hcb ↦ hne (hcb.trans hab.symm)⟩
    rw [hdisj] at hmem; exact hmem
  cases hx : X.hyperplaneEmbed v₀ x H <;> cases hy : X.hyperplaneEmbed v₀ y H <;>
    cases hz : X.hyperplaneEmbed v₀ z H
  · exact (hbetween hm.1 (hx.trans hy.symm)).trans hx
  · exact (hbetween hm.1 (hx.trans hy.symm)).trans hx
  · exact (hbetween hm.2.2 (hz.trans hx.symm)).trans hz
  · exact (hbetween hm.2.1 (hy.trans hz.symm)).trans hy
  · exact (hbetween hm.2.1 (hy.trans hz.symm)).trans hy
  · exact (hbetween hm.2.2 (hz.trans hx.symm)).trans hz
  · exact (hbetween hm.1 (hx.trans hy.symm)).trans hx
  · exact (hbetween hm.1 (hx.trans hy.symm)).trans hx

/-- **Median Graph Theorem (Chepoi–Roller–Genevois)**: if a square complex `X` is simply connected
and satisfies `IsEmbeddedSquares`, `NoSharedConsecutiveEdges`, and `ThreeSquareCyclesSpanCube`,
then its $1$-skeleton `X.oneSkeleton` is a median graph (`SimpleGraph.IsMedianGraph X.oneSkeleton`).
-/
theorem isMedianGraph_oneSkeleton (hSC : X.IsSimplyConnected) (hEmb : X.IsEmbeddedSquares)
    (hNoSh : X.NoSharedConsecutiveEdges) (hCube : X.ThreeSquareCyclesSpanCube) :
    SimpleGraph.IsMedianGraph X.oneSkeleton := by
  classical
  refine ⟨hSC.1, fun x y z ↦ ?_⟩
  have hex_dist : ∃ d : ℕ, ∃ m : V,
      X.oneSkeleton.dist x y = X.oneSkeleton.dist x m + X.oneSkeleton.dist m y ∧
      X.oneSkeleton.dist m z = d := ⟨X.oneSkeleton.dist x z, x, by simp, rfl⟩
  let d₀ := Nat.find hex_dist
  obtain ⟨m, hm_xy, hm_z⟩ := Nat.find_spec hex_dist
  have hmin : ∀ m' : V,
      X.oneSkeleton.dist x y = X.oneSkeleton.dist x m' + X.oneSkeleton.dist m' y →
      d₀ ≤ X.oneSkeleton.dist m' z := fun m' hm' ↦ Nat.find_min' hex_dist ⟨m', hm', rfl⟩
  have h_between_z : ∀ {a b : V},
      X.oneSkeleton.dist a b = X.oneSkeleton.dist a m + X.oneSkeleton.dist m b →
      (∀ m', X.oneSkeleton.dist a b = X.oneSkeleton.dist a m' + X.oneSkeleton.dist m' b →
        d₀ ≤ X.oneSkeleton.dist m' z) →
      X.oneSkeleton.dist a z = X.oneSkeleton.dist a m + X.oneSkeleton.dist m z := by
    intro a b hab hmin'
    by_contra hne
    have hlt : X.oneSkeleton.dist a z < X.oneSkeleton.dist a m + X.oneSkeleton.dist m z :=
      lt_of_le_of_ne (hSC.1.dist_triangle (u := a) (v := m) (w := z)) hne
    obtain ⟨g₁, hpg₁, hlen₁⟩ := X.exists_isPath_length_eq_dist (hSC.1 a m)
    obtain ⟨g₂, hpg₂, hlen₂⟩ := X.exists_isPath_length_eq_dist (hSC.1 m z)
    have hnot : ¬ X.IsReduced (g₁ ++ g₂) := fun hred ↦ by
      have heq := (isReduced_iff_geodesic hSC hEmb hNoSh hCube (hpg₁.append hpg₂)).mp hred
      rw [List.length_append, hlen₁, hlen₂] at heq
      exact hlt.ne heq.symm
    obtain ⟨e, g₁', g₂', hsw₁, hsw₂⟩ := exists_boundary_cancel_of_not_isReduced hEmb hNoSh hCube
      (isReduced_of_length_eq_dist hpg₁ hlen₁) (isReduced_of_length_eq_dist hpg₂ hlen₂) hnot
    obtain ⟨m', hpg₁', hpe⟩ := isPath_append.mp ((SquareSwapEquiv.isPath_iff hsw₁).mp hpg₁)
    obtain ⟨he_src, he_tgt⟩ := isPath_singleton.mp hpe
    obtain ⟨_, hpg₂'⟩ := isPath_cons.mp ((SquareSwapEquiv.isPath_iff hsw₂).mp hpg₂)
    rw [X.tgt_opp, he_src] at hpg₂'
    have hdist_am' : X.oneSkeleton.dist a m' + 1 ≤ X.oneSkeleton.dist a m := by
      have h1 := X.dist_le_length_of_isPath hpg₁'
      have h2 := hsw₁.length_eq; rw [hlen₁, List.length_append, List.length_singleton] at h2; omega
    have hdist_m'z : X.oneSkeleton.dist m' z + 1 ≤ X.oneSkeleton.dist m z := by
      have h1 := X.dist_le_length_of_isPath hpg₂'
      have h2 := hsw₂.length_eq; rw [hlen₂, List.length_cons] at h2; omega
    have hadj : X.oneSkeleton.Adj m' m := ⟨e, he_src, he_tgt⟩
    have hdist_m'b : X.oneSkeleton.dist m' b ≤ 1 + X.oneSkeleton.dist m b := by
      have ht := hSC.1.dist_triangle (u := m') (v := m) (w := b)
      rw [X.oneSkeleton.dist_eq_one_iff_adj.mpr hadj] at ht; exact ht
    have htri_ab := hSC.1.dist_triangle (u := a) (v := m') (w := b)
    have hmin_m' := hmin' m' (by omega)
    omega
  have hm_xz := h_between_z hm_xy hmin
  have hm_yz : X.oneSkeleton.dist y z = X.oneSkeleton.dist y m + X.oneSkeleton.dist m z :=
    h_between_z (b := x)
      (by rw [X.oneSkeleton.dist_comm (u := y) (v := x), X.oneSkeleton.dist_comm (u := y) (v := m),
        X.oneSkeleton.dist_comm (u := m) (v := x), add_comm]; exact hm_xy)
      (fun m' hm' ↦ hmin m' (by
        rw [X.oneSkeleton.dist_comm (u := x) (v := y),
          X.oneSkeleton.dist_comm (u := x) (v := m'),
          X.oneSkeleton.dist_comm (u := m') (v := y), add_comm]; exact hm'))
  have hm_med : SimpleGraph.IsMedian X.oneSkeleton x y z m := by
    refine ⟨hm_xy, hm_yz, ?_⟩
    rw [X.oneSkeleton.dist_comm (u := z) (v := x),
      X.oneSkeleton.dist_comm (u := z) (v := m), X.oneSkeleton.dist_comm (u := m) (v := x),
      add_comm]
    exact hm_xz
  refine ⟨m, hm_med, fun m' hm' ↦ ?_⟩
  apply hyperplaneEmbed_injective hSC hEmb hNoSh hCube x
  ext H
  rw [hyperplaneEmbed_eq_median3_of_isMedian hSC hEmb hNoSh hCube x hm' H,
    hyperplaneEmbed_eq_median3_of_isMedian hSC hEmb hNoSh hCube x hm_med H]

/-- Under `IsSimplyConnected`, `IsEmbeddedSquares`, `NoSharedConsecutiveEdges`, and
`ThreeSquareCyclesSpanCube`, `X.oneSkeleton` is a median graph and every simple $4$-cycle in
`X.oneSkeleton` bounds a square in `X`. -/
theorem isMedianGraph_and_boundsSquare_of_fourCycle (hSC : X.IsSimplyConnected)
    (hEmb : X.IsEmbeddedSquares) (hNoSh : X.NoSharedConsecutiveEdges)
    (hCube : X.ThreeSquareCyclesSpanCube) :
    SimpleGraph.IsMedianGraph X.oneSkeleton ∧
    ∀ {u₁ u₂ u₃ u₄ : V}, X.oneSkeleton.Adj u₁ u₂ → X.oneSkeleton.Adj u₂ u₃ →
      X.oneSkeleton.Adj u₃ u₄ → X.oneSkeleton.Adj u₄ u₁ → u₁ ≠ u₃ → u₂ ≠ u₄ →
      X.BoundsSquare u₁ u₂ u₃ u₄ :=
  ⟨isMedianGraph_oneSkeleton hSC hEmb hNoSh hCube,
    fun h12 h23 h34 h41 h13 h24 ↦ boundsSquare_of_fourCycle hSC hEmb hNoSh hCube
      h12 h23 h34 h41 h13 h24⟩

/-- The hyperplane parity embedding intertwines the graph median with `Subcube.median`. -/
theorem hyperplaneEmbed_median (hSC : X.IsSimplyConnected) (hEmb : X.IsEmbeddedSquares)
    (hNoSh : X.NoSharedConsecutiveEdges) (hCube : X.ThreeSquareCyclesSpanCube)
    (v₀ x y z : V) :
    X.hyperplaneEmbed v₀ ((isMedianGraph_oneSkeleton hSC hEmb hNoSh hCube).median x y z) =
      Subcube.median (X.hyperplaneEmbed v₀ x) (X.hyperplaneEmbed v₀ y)
        (X.hyperplaneEmbed v₀ z) := by
  ext H
  exact hyperplaneEmbed_eq_median3_of_isMedian hSC hEmb hNoSh hCube v₀
    ((isMedianGraph_oneSkeleton hSC hEmb hNoSh hCube).isMedian_median x y z) H

/-- The image of `X.hyperplaneEmbed v₀` inside `X.Hyperplane → Bool` is `Subcube.IsMedianClosed`. -/
theorem isMedianClosed_range_hyperplaneEmbed (hSC : X.IsSimplyConnected)
    (hEmb : X.IsEmbeddedSquares) (hNoSh : X.NoSharedConsecutiveEdges)
    (hCube : X.ThreeSquareCyclesSpanCube) (v₀ : V) :
    Subcube.IsMedianClosed (Set.range (X.hyperplaneEmbed v₀)) := by
  rintro _ _ _ ⟨x, rfl⟩ ⟨y, rfl⟩ ⟨z, rfl⟩
  exact ⟨(isMedianGraph_oneSkeleton hSC hEmb hNoSh hCube).median x y z,
    hyperplaneEmbed_median hSC hEmb hNoSh hCube v₀ x y z⟩

/-- **Hyperplane Halfspace Convexity**: for any hyperplane `H` and side `b : Bool`, the halfspace
`{ v | X.hyperplaneEmbed v₀ v H = b }` is geodesically convex in `X.oneSkeleton`. -/
theorem isConvex_hyperplaneHalfspace (hSC : X.IsSimplyConnected) (hEmb : X.IsEmbeddedSquares)
    (hNoSh : X.NoSharedConsecutiveEdges) (hCube : X.ThreeSquareCyclesSpanCube)
    (v₀ : V) (H : X.Hyperplane) (b : Bool) {u v w : V}
    (hu : X.hyperplaneEmbed v₀ u H = b) (hv : X.hyperplaneEmbed v₀ v H = b)
    (hbet : X.oneSkeleton.dist u v = X.oneSkeleton.dist u w + X.oneSkeleton.dist w v) :
    X.hyperplaneEmbed v₀ w H = b := by
  have hmed : SimpleGraph.IsMedian X.oneSkeleton u v w w :=
    ⟨hbet, by simp, by simp [X.oneSkeleton.dist_comm]⟩
  have h := hyperplaneEmbed_eq_median3_of_isMedian hSC hEmb hNoSh hCube v₀ hmed H
  rw [hu, hv, Bool.median3_self_left] at h; exact h

end MedianTheorem

/-! ### 4. `[Nontrivial]` Positive and Counterexample Witnesses -/

section Witnesses

/-- Every unit $n$-cube square complex `cubeSquareComplex n` has a median $1$-skeleton. -/
theorem isMedianGraph_cubeSquareComplex (n : ℕ) :
    SimpleGraph.IsMedianGraph (cubeSquareComplex n).oneSkeleton := by
  obtain ⟨hSC, hEmb, hNoSh, hCube⟩ := isCATZero_cubeSquareComplex n
  exact isMedianGraph_oneSkeleton hSC hEmb hNoSh hCube

/-- The triangle $K_3$ is not a median graph. -/
theorem not_isMedianGraph_completeGraph_three :
    ¬ SimpleGraph.IsMedianGraph (_root_.SimpleGraph.completeGraph (Fin 3)) := fun h ↦
  h.triangle_free (x := 0) (y := 1) (z := 2) (by decide) (by decide) (by decide)

/-- The $6$-cycle `cycleSixComplex.oneSkeleton` is not a median graph: the three vertices `0, 2, 4`
have pairwise distance $2$, so no vertex lies at distance $1$ from all three. -/
theorem not_isMedianGraph_cycleSixComplex :
    ¬ SimpleGraph.IsMedianGraph cycleSixComplex.oneSkeleton := by
  intro hG
  have hadj : ∀ a : ZMod 6, cycleSixComplex.oneSkeleton.Adj a (a + 1) :=
    fun a ↦ ⟨(a, true), rfl, rfl⟩
  have hdist2 : ∀ a : ZMod 6, cycleSixComplex.oneSkeleton.dist a (a + 2) = 2 := by
    intro a
    have hle : cycleSixComplex.oneSkeleton.dist a (a + 2) ≤ 2 := by
      have ht := hG.1.dist_triangle (u := a) (v := a + 1) (w := a + 1 + 1)
      rw [_root_.SimpleGraph.dist_eq_one_iff_adj.mpr (hadj a),
        _root_.SimpleGraph.dist_eq_one_iff_adj.mpr (hadj (a + 1))] at ht
      simpa only [add_assoc, show (1 : ZMod 6) + 1 = 2 by decide] using ht
    have hne0 : cycleSixComplex.oneSkeleton.dist a (a + 2) ≠ 0 := fun h0 ↦ by
      have heq := hG.1.dist_eq_zero_iff.mp h0
      have h2 : (2 : ZMod 6) = 0 := by rw [← add_left_cancel_iff (a := a), add_zero]; exact heq.symm
      exact (by decide : (2 : ZMod 6) ≠ 0) h2
    have hne1 : cycleSixComplex.oneSkeleton.dist a (a + 2) ≠ 1 := fun h1 ↦ by
      obtain ⟨⟨x, b⟩, hs, ht⟩ := _root_.SimpleGraph.dist_eq_one_iff_adj.mp h1
      change x = a at hs; subst hs
      change (if b then x + 1 else x - 1) = x + 2 at ht
      fin_cases x <;> cases b <;> exact absurd ht (by decide)
    omega
  obtain ⟨m, ⟨h1, h2, h3⟩, _⟩ := hG.existsUnique_median (0 : ZMod 6) 2 4
  have hd02 : cycleSixComplex.oneSkeleton.dist (0 : ZMod 6) 2 = 2 := by simpa using hdist2 0
  have hd24 : cycleSixComplex.oneSkeleton.dist (2 : ZMod 6) 4 = 2 := by
    simpa [show (2 : ZMod 6) + 2 = 4 by decide] using hdist2 2
  have hd40 : cycleSixComplex.oneSkeleton.dist (4 : ZMod 6) 0 = 2 := by
    simpa [show (4 : ZMod 6) + 2 = 0 by decide] using hdist2 4
  rw [hd02, cycleSixComplex.oneSkeleton.dist_comm (u := m) (v := 2)] at h1
  rw [hd24, cycleSixComplex.oneSkeleton.dist_comm (u := m) (v := 4)] at h2
  rw [hd40, cycleSixComplex.oneSkeleton.dist_comm (u := m) (v := 0)] at h3
  obtain ⟨⟨x₀, b₀⟩, hx₀, ht₀⟩ := _root_.SimpleGraph.dist_eq_one_iff_adj.mp
    (show cycleSixComplex.oneSkeleton.dist (0 : ZMod 6) m = 1 by omega)
  obtain ⟨⟨x₂, b₂⟩, hx₂, ht₂⟩ := _root_.SimpleGraph.dist_eq_one_iff_adj.mp
    (show cycleSixComplex.oneSkeleton.dist (2 : ZMod 6) m = 1 by omega)
  obtain ⟨⟨x₄, b₄⟩, hx₄, ht₄⟩ := _root_.SimpleGraph.dist_eq_one_iff_adj.mp
    (show cycleSixComplex.oneSkeleton.dist (4 : ZMod 6) m = 1 by omega)
  change x₀ = 0 at hx₀; subst hx₀; change x₂ = 2 at hx₂; subst hx₂; change x₄ = 4 at hx₄; subst hx₄
  change (if b₀ then (0 : ZMod 6) + 1 else 0 - 1) = m at ht₀
  change (if b₂ then (2 : ZMod 6) + 1 else 2 - 1) = m at ht₂
  change (if b₄ then (4 : ZMod 6) + 1 else 4 - 1) = m at ht₄
  rw [← ht₀] at ht₂ ht₄
  cases b₀ <;> cases b₂ <;> cases b₄ <;>
    first | exact absurd ht₂ (by decide) | exact absurd ht₄ (by decide)

/-- The complete bipartite graph $K_{2,3}$ (`k23SquareComplex.oneSkeleton`) is not a median
graph. -/
theorem not_isMedianGraph_k23SquareComplex :
    ¬ SimpleGraph.IsMedianGraph k23SquareComplex.oneSkeleton := fun h ↦
  h.no_k23 (u₁ := 0) (u₂ := 2) (v₁ := 1) (v₂ := 3) (v₃ := 4)
    (by decide) (by decide) (by decide) (by decide)
    ⟨⟨0, 1, Or.inl ⟨Or.inl rfl, Or.inl rfl⟩⟩, rfl, rfl⟩
    ⟨⟨0, 3, Or.inl ⟨Or.inl rfl, Or.inr (Or.inl rfl)⟩⟩, rfl, rfl⟩
    ⟨⟨0, 4, Or.inl ⟨Or.inl rfl, Or.inr (Or.inr rfl)⟩⟩, rfl, rfl⟩
    ⟨⟨2, 1, Or.inl ⟨Or.inr rfl, Or.inl rfl⟩⟩, rfl, rfl⟩
    ⟨⟨2, 3, Or.inl ⟨Or.inr rfl, Or.inr (Or.inl rfl)⟩⟩, rfl, rfl⟩
    ⟨⟨2, 4, Or.inl ⟨Or.inr rfl, Or.inr (Or.inr rfl)⟩⟩, rfl, rfl⟩

/-- The punctured $3$-cube `cornerCubeThree.oneSkeleton` (missing vertex `(1, 1, 1)`) is not a
median graph: the three weight-$2$ vertices have pairwise distance $2$, while their only common
neighbor in $Q_3$ is the missing apex `(1, 1, 1)`. -/
theorem not_isMedianGraph_cornerCubeThree :
    ¬ SimpleGraph.IsMedianGraph cornerCubeThree.oneSkeleton := by
  intro hG
  let v011 : { x : Fin 3 → Bool // x ≠ fun _ ↦ true } :=
    ⟨fun i ↦ decide (i ≠ 0), fun h ↦ Bool.false_ne_true (congrFun h 0)⟩
  let v101 : { x : Fin 3 → Bool // x ≠ fun _ ↦ true } :=
    ⟨fun i ↦ decide (i ≠ 1), fun h ↦ Bool.false_ne_true (congrFun h 1)⟩
  let v110 : { x : Fin 3 → Bool // x ≠ fun _ ↦ true } :=
    ⟨fun i ↦ decide (i ≠ 2), fun h ↦ Bool.false_ne_true (congrFun h 2)⟩
  let v001 : { x : Fin 3 → Bool // x ≠ fun _ ↦ true } :=
    ⟨fun i ↦ decide (i = 2), fun h ↦ Bool.false_ne_true (congrFun h 0)⟩
  let v100 : { x : Fin 3 → Bool // x ≠ fun _ ↦ true } :=
    ⟨fun i ↦ decide (i = 0), fun h ↦ Bool.false_ne_true (congrFun h 1)⟩
  let v010 : { x : Fin 3 → Bool // x ≠ fun _ ↦ true } :=
    ⟨fun i ↦ decide (i = 1), fun h ↦ Bool.false_ne_true (congrFun h 0)⟩
  have mkAdj : ∀ (a b : { x : Fin 3 → Bool // x ≠ fun _ ↦ true }) (k : Fin 3),
      flipBit a.val k = b.val → cornerCubeThree.oneSkeleton.Adj a b := fun a b k hk ↦
    ⟨⟨a.val, k, a.property, hk.symm ▸ b.property⟩, rfl, Subtype.ext hk⟩
  have dist2 : ∀ (a b c : { x : Fin 3 → Bool // x ≠ fun _ ↦ true }),
      cornerCubeThree.oneSkeleton.Adj a c → cornerCubeThree.oneSkeleton.Adj c b →
      a ≠ b → ¬ cornerCubeThree.oneSkeleton.Adj a b →
      cornerCubeThree.oneSkeleton.dist a b = 2 := by
    intro a b c hac hcb hab hna
    have hle : cornerCubeThree.oneSkeleton.dist a b ≤ 2 := by
      have ht := hG.1.dist_triangle (u := a) (v := c) (w := b)
      rw [_root_.SimpleGraph.dist_eq_one_iff_adj.mpr hac,
        _root_.SimpleGraph.dist_eq_one_iff_adj.mpr hcb] at ht
      exact ht
    have hne0 : cornerCubeThree.oneSkeleton.dist a b ≠ 0 := fun h0 ↦
      hab (hG.1.dist_eq_zero_iff.mp h0)
    have hne1 : cornerCubeThree.oneSkeleton.dist a b ≠ 1 := fun h1 ↦
      hna (_root_.SimpleGraph.dist_eq_one_iff_adj.mp h1)
    omega
  have noAdj : ∀ (a b : { x : Fin 3 → Bool // x ≠ fun _ ↦ true }) (i j : Fin 3),
      i ≠ j → a.val i ≠ b.val i → a.val j ≠ b.val j → ¬ cornerCubeThree.oneSkeleton.Adj a b := by
    rintro a b i j hij hi hj ⟨⟨x, k, _, _⟩, hs, ht⟩
    have hx : x = a.val := congrArg Subtype.val hs
    have hfb : flipBit a.val k = b.val := hx ▸ congrArg Subtype.val ht
    by_cases hki : k = i
    · subst hki; exact hj (by rw [← hfb]; exact (Function.update_of_ne hij.symm _ _).symm)
    · exact hi (by rw [← hfb]; exact (Function.update_of_ne (Ne.symm hki) _ _).symm)
  have hd12 : cornerCubeThree.oneSkeleton.dist v011 v101 = 2 :=
    dist2 v011 v101 v001 (mkAdj v011 v001 1 (by ext i; fin_cases i <;> decide))
      (mkAdj v001 v101 0 (by ext i; fin_cases i <;> decide))
      (fun h ↦ Bool.false_ne_true (congrFun (congrArg Subtype.val h) 0))
      (noAdj v011 v101 0 1 (by decide) (by decide) (by decide))
  have hd23 : cornerCubeThree.oneSkeleton.dist v101 v110 = 2 :=
    dist2 v101 v110 v100 (mkAdj v101 v100 2 (by ext i; fin_cases i <;> decide))
      (mkAdj v100 v110 1 (by ext i; fin_cases i <;> decide))
      (fun h ↦ Bool.false_ne_true (congrFun (congrArg Subtype.val h) 1))
      (noAdj v101 v110 1 2 (by decide) (by decide) (by decide))
  have hd31 : cornerCubeThree.oneSkeleton.dist v110 v011 = 2 :=
    dist2 v110 v011 v010 (mkAdj v110 v010 0 (by ext i; fin_cases i <;> decide))
      (mkAdj v010 v011 2 (by ext i; fin_cases i <;> decide))
      (fun h ↦ Bool.false_ne_true (congrFun (congrArg Subtype.val h) 2))
      (noAdj v110 v011 2 0 (by decide) (by decide) (by decide))
  obtain ⟨m, ⟨h1, h2, h3⟩, _⟩ := hG.existsUnique_median v011 v101 v110
  rw [hd12, cornerCubeThree.oneSkeleton.dist_comm (u := m) (v := v101)] at h1
  rw [hd23, cornerCubeThree.oneSkeleton.dist_comm (u := m) (v := v110)] at h2
  rw [hd31, cornerCubeThree.oneSkeleton.dist_comm (u := m) (v := v011)] at h3
  obtain ⟨⟨x₁, k₁, _, _⟩, hs₁, ht₁⟩ := _root_.SimpleGraph.dist_eq_one_iff_adj.mp
    (show cornerCubeThree.oneSkeleton.dist v011 m = 1 by omega)
  obtain ⟨⟨x₂, k₂, _, _⟩, hs₂, ht₂⟩ := _root_.SimpleGraph.dist_eq_one_iff_adj.mp
    (show cornerCubeThree.oneSkeleton.dist v101 m = 1 by omega)
  obtain ⟨⟨x₃, k₃, _, _⟩, hs₃, ht₃⟩ := _root_.SimpleGraph.dist_eq_one_iff_adj.mp
    (show cornerCubeThree.oneSkeleton.dist v110 m = 1 by omega)
  have hm₁ : flipBit v011.val k₁ = m.val := (congrArg Subtype.val hs₁) ▸ (congrArg Subtype.val ht₁)
  have hm₂ : flipBit v101.val k₂ = m.val := (congrArg Subtype.val hs₂) ▸ (congrArg Subtype.val ht₂)
  have hm₃ : flipBit v110.val k₃ = m.val := (congrArg Subtype.val hs₃) ▸ (congrArg Subtype.val ht₃)
  have hm_all : m.val = fun _ ↦ true := by
    have h0 := congrFun (hm₁.trans hm₂.symm)
    have h1 := congrFun (hm₁.trans hm₃.symm)
    have hk₁ : k₁ = 0 := by
      fin_cases k₁
      · rfl
      · exfalso
        fin_cases k₃
        · exact absurd (h1 1) (by decide)
        · exact absurd (h1 0) (by decide)
        · exact absurd (h1 0) (by decide)
      · exfalso
        fin_cases k₂
        · exact absurd (h0 2) (by decide)
        · exact absurd (h0 0) (by decide)
        · exact absurd (h0 0) (by decide)
    subst hk₁
    ext i; rw [← hm₁]; fin_cases i <;> decide
  exact m.property hm_all

end Witnesses
end SquareComplex
end PaperLib
