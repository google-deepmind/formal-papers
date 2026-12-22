module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Data.Fintype.Card
public import Mathlib.Topology.MetricSpace.Defs
public import Mathlib.Topology.MetricSpace.Isometry

import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Geometry.Euclidean.Inversion.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Ptolemaic Metric Spaces, Metric Inversion, and Complete Split Metrics

This module develops Ptolemaic pseudo-metric and metric spaces (`Metric.IsPtolemaic`), structural
permanence properties, equidistant finite extensions, the Schoenberg--Kay--Chartrand theorem for
real inner-product spaces, metric inversion at a basepoint, complete split graph metrics
$CS(p, r)$, and the $4$-cycle counterexample.

## Main declarations

- `Metric.IsPtolemaic`, `Metric.ptolemy_ineq`, `Metric.isPtolemaic_iff`: Ptolemy's four-point
  inequality on pseudo-metric spaces.
- `Metric.degenerate_ptolemy`, `Metric.IsPtolemaic.of_subsingleton`,
  `Metric.IsPtolemaic.of_card_le_three`, `Metric.Isometry.isPtolemaic`,
  `Metric.Subtype.instIsPtolemaic`, `Metric.IsPtolemaic.of_isometryEquiv`,
  `Metric.IsPtolemaic.isometryEquiv_iff`, `Metric.IsPtolemaic.exists_isometry_card_eq`:
  degenerate quadruples, inheritance under subspaces and isometries, and equidistant extensions.
- `Metric.IsPtolemaic.of_innerProductSpace`, `Metric.isPtolemaic_real`: every real inner-product
  space (and in particular $\mathbb{R}$) is Ptolemaic via Kelvin inversion.
- `Metric.ptolemyInversionDist`, `Metric.PtolemyInversion`, `Metric.ptolemyInversionEquiv`,
  `Metric.ptolemyInversionDist_involutive`, `Metric.ptolemyInversionDist_dist_involutive`,
  `Metric.ptolemyInversionDist_triangle`, `Metric.ptolemyInversionDist_ptolemy`,
  `Metric.instMetricSpacePtolemyInversion`, `Metric.instIsPtolemaicPtolemyInversion`: metric
  inversion at a basepoint preserves the triangle and Ptolemaic inequalities and is involutive on
  off-diagonal-positive symmetric kernels.
- `Metric.completeSplitDist`, `Metric.CompleteSplit`, `Metric.completeSplitEquiv`,
  `Metric.card_completeSplit`, `Metric.instMetricSpaceCompleteSplit`,
  `Metric.instIsPtolemaicCompleteSplit`, `Metric.completeSplitGraph`,
  `Metric.completeSplitGraph_adj`, `Metric.completeSplitGraph_connected`,
  `Metric.completeSplitDist_eq_graph_dist`: complete split graph metrics $CS(p, r)$ are
  Ptolemaic for all $p, r \in \mathbb{N}$ and match the shortest-path graph metric when $1 \le p$.
- `Metric.cycleFourMetricSpace`, `Metric.cycleFourMetricSpace_dist_eq`,
  `Metric.not_isPtolemaic_cycleFour`: the $4$-cycle shortest-path metric is a non-Ptolemaic
  metric space.

## References

* Eren Ercan, *Ptolemaic negative type and the values q(6) and q(7)*, arXiv:2608.20606 (2026)
  (source licensed under CC BY 4.0).
-/

public section

namespace Metric

open scoped ENNReal

/-! ### Definition and basic API -/

/-- A pseudo-metric space $X$ is *Ptolemaic* if every quadruple $x, y, z, w \in X$ satisfies
Ptolemy's four-point inequality $d(x, y) d(z, w) \le d(x, z) d(y, w) + d(x, w) d(y, z)$. -/
class IsPtolemaic (X : Type*) [PseudoMetricSpace X] : Prop where
  /-- Ptolemy's four-point inequality for all quadruples in $X$. -/
  ptolemy : ∀ x y z w : X,
    dist x y * dist z w ≤ dist x z * dist y w + dist x w * dist y z

/-- Ptolemy's four-point inequality in a Ptolemaic pseudo-metric space. -/
theorem ptolemy_ineq {X : Type*} [PseudoMetricSpace X] [IsPtolemaic X] (x y z w : X) :
    dist x y * dist z w ≤ dist x z * dist y w + dist x w * dist y z :=
  IsPtolemaic.ptolemy x y z w

/-- Characterization of `Metric.IsPtolemaic` as the universal four-point inequality. -/
theorem isPtolemaic_iff {X : Type*} [PseudoMetricSpace X] :
    IsPtolemaic X ↔
      ∀ x y z w : X, dist x y * dist z w ≤ dist x z * dist y w + dist x w * dist y z :=
  ⟨fun h ↦ h.ptolemy, fun h ↦ ⟨h⟩⟩

/-! ### Degenerate quadruples, inheritance, and equidistant extensions -/

private lemma degenerate_ptolemy_raw {X : Type*} (d : X → X → ℝ)
    (h0 : ∀ x, d x x = 0) (hsym : ∀ x y, d x y = d y x) (hnn : ∀ x y, 0 ≤ d x y)
    {x y z w : X} (hdeg : ¬ (x ≠ y ∧ x ≠ z ∧ x ≠ w ∧ y ≠ z ∧ y ≠ w ∧ z ≠ w)) :
    d x y * d z w ≤ d x z * d y w + d x w * d y z := by
  by_cases hxy : x = y
  · subst hxy; simp only [h0, zero_mul]
    exact add_nonneg (mul_nonneg (hnn _ _) (hnn _ _)) (mul_nonneg (hnn _ _) (hnn _ _))
  by_cases hxz : x = z
  · subst hxz; simp only [h0, zero_mul, zero_add, hsym y x, mul_comm (d x w), le_refl]
  by_cases hxw : x = w
  · subst hxw; simp only [h0, zero_mul, add_zero, hsym y x, mul_comm (d x z), hsym z x, le_refl]
  by_cases hyz : y = z
  · subst hyz; simp only [h0, mul_zero, add_zero, le_refl]
  by_cases hyw : y = w
  · subst hyw; simp only [h0, mul_zero, zero_add, hsym z y, le_refl]
  by_cases hzw : z = w
  · subst hzw; simp only [h0, mul_zero]
    exact add_nonneg (mul_nonneg (hnn _ _) (hnn _ _)) (mul_nonneg (hnn _ _) (hnn _ _))
  exact False.elim (hdeg ⟨hxy, hxz, hxw, hyz, hyw, hzw⟩)

/-- If at least two points of a quadruple in a pseudo-metric space coincide, Ptolemy's inequality
holds automatically without assuming `Metric.IsPtolemaic`. -/
theorem degenerate_ptolemy {X : Type*} [PseudoMetricSpace X] {x y z w : X}
    (hdeg : ¬ (x ≠ y ∧ x ≠ z ∧ x ≠ w ∧ y ≠ z ∧ y ≠ w ∧ z ≠ w)) :
    dist x y * dist z w ≤ dist x z * dist y w + dist x w * dist y z :=
  degenerate_ptolemy_raw dist dist_self dist_comm (fun _ _ ↦ dist_nonneg) hdeg

/-- Every subsingleton pseudo-metric space is Ptolemaic. -/
theorem IsPtolemaic.of_subsingleton {X : Type*} [PseudoMetricSpace X] [Subsingleton X] :
    IsPtolemaic X :=
  ⟨fun x y _ _ ↦ degenerate_ptolemy fun h ↦ h.1 (Subsingleton.elim x y)⟩

/-- Every finite pseudo-metric space of cardinality at most $3$ is Ptolemaic. -/
theorem IsPtolemaic.of_card_le_three {X : Type*} [PseudoMetricSpace X] [Fintype X]
    (hcard : Fintype.card X ≤ 3) : IsPtolemaic X := by
  classical
  refine ⟨fun x y z w ↦ degenerate_ptolemy fun ⟨hxy, hxz, hxw, hyz, hyw, hzw⟩ ↦ ?_⟩
  let S : Finset X := {x, y, z, w}
  have hx_mem : x ∉ ({y, z, w} : Finset X) := by simp [hxy, hxz, hxw]
  have hy_mem : y ∉ ({z, w} : Finset X) := by simp [hyz, hyw]
  have hz_mem : z ∉ ({w} : Finset X) := by simp [hzw]
  have hS_card : S.card = 4 := by
    simp only [S]
    rw [Finset.card_insert_of_notMem hx_mem, Finset.card_insert_of_notMem hy_mem,
      Finset.card_insert_of_notMem hz_mem, Finset.card_singleton]
  have hle : S.card ≤ Fintype.card X := Finset.card_le_univ S
  omega

/-- An isometry into a Ptolemaic pseudo-metric space pulls back the Ptolemaic property. -/
theorem Isometry.isPtolemaic {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {f : X → Y} (hf : Isometry f) [IsPtolemaic Y] : IsPtolemaic X :=
  ⟨fun x y z w ↦ by simpa only [hf.dist_eq] using IsPtolemaic.ptolemy (f x) (f y) (f z) (f w)⟩

/-- Every subtype of a Ptolemaic pseudo-metric space inherits the Ptolemaic property. -/
instance Subtype.instIsPtolemaic {X : Type*} [PseudoMetricSpace X] [IsPtolemaic X]
    (p : X → Prop) : IsPtolemaic (Subtype p) :=
  Isometry.isPtolemaic (isometry_subtypeVal (s := Set.ofPred p))

/-- An isometric equivalence transfers `Metric.IsPtolemaic` forward. -/
theorem IsPtolemaic.of_isometryEquiv {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (e : X ≃ᵢ Y) [IsPtolemaic X] : IsPtolemaic Y :=
  Isometry.isPtolemaic e.symm.isometry

/-- `Metric.IsPtolemaic` is invariant under isometric equivalences. -/
theorem IsPtolemaic.isometryEquiv_iff {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (e : X ≃ᵢ Y) : IsPtolemaic X ↔ IsPtolemaic Y :=
  ⟨fun _ ↦ IsPtolemaic.of_isometryEquiv e, fun _ ↦ IsPtolemaic.of_isometryEquiv e.symm⟩

private def extDist {X : Type*} [MetricSpace X] {n : ℕ} (e : X ≃ Fin n)
    (R : ℝ) {m : ℕ} (u v : Fin m) : ℝ :=
  if hu : u.val < n then
    if hv : v.val < n then
      dist (e.symm ⟨u.val, hu⟩) (e.symm ⟨v.val, hv⟩)
    else R
  else if u = v then 0 else R

private lemma extDist_self {X : Type*} [MetricSpace X] {n : ℕ} (e : X ≃ Fin n)
    (R : ℝ) {m : ℕ} (u : Fin m) : extDist e R u u = 0 := by
  by_cases hu : u.val < n <;> simp [extDist, hu]

private lemma extDist_comm {X : Type*} [MetricSpace X] {n : ℕ} (e : X ≃ Fin n)
    (R : ℝ) {m : ℕ} (u v : Fin m) : extDist e R u v = extDist e R v u := by
  by_cases hu : u.val < n <;> by_cases hv : v.val < n
  · simp [extDist, hu, hv, dist_comm]
  · have hvu : v ≠ u := fun h ↦ hv (h ▸ hu)
    simp [extDist, hu, hv, hvu]
  · have huv : u ≠ v := fun h ↦ hu (h ▸ hv)
    simp [extDist, hu, hv, huv]
  · simp [extDist, hu, hv, eq_comm]

private lemma extDist_nonneg {X : Type*} [MetricSpace X] {n : ℕ} (e : X ≃ Fin n)
    {R : ℝ} (hR : 0 ≤ R) {m : ℕ} (u v : Fin m) : 0 ≤ extDist e R u v := by
  by_cases hu : u.val < n <;> by_cases hv : v.val < n
  · simp [extDist, hu, hv, dist_nonneg]
  · simp [extDist, hu, hv, hR]
  · simp only [extDist, hu, ↓reduceDIte]; split_ifs <;> linarith
  · simp only [extDist, hu, ↓reduceDIte]; split_ifs <;> linarith

private lemma extDist_eq_R_of_not_lt_left {X : Type*} [MetricSpace X] {n : ℕ} (e : X ≃ Fin n)
    (R : ℝ) {m : ℕ} {u v : Fin m} (hu : ¬ u.val < n) (huv : u ≠ v) :
    extDist e R u v = R := by
  simp [extDist, hu, huv]

private lemma extDist_eq_R_of_not_lt_right {X : Type*} [MetricSpace X] {n : ℕ} (e : X ≃ Fin n)
    (R : ℝ) {m : ℕ} {u v : Fin m} (hv : ¬ v.val < n) (huv : u ≠ v) :
    extDist e R u v = R := by
  rw [extDist_comm, extDist_eq_R_of_not_lt_left e R hv huv.symm]

private lemma extDist_eq_zero {X : Type*} [MetricSpace X] {n : ℕ} (e : X ≃ Fin n)
    {R : ℝ} (hR : 0 < R) {m : ℕ} {u v : Fin m} (h : extDist e R u v = 0) : u = v := by
  by_cases hu : u.val < n <;> by_cases hv : v.val < n
  · simp only [extDist, hu, hv, ↓reduceDIte, dist_eq_zero, EmbeddingLike.apply_eq_iff_eq,
      Fin.mk.injEq] at h
    exact Fin.ext h
  · simp only [extDist, hu, hv, ↓reduceDIte] at h; linarith
  · have huv : u ≠ v := fun h' ↦ hu (h' ▸ hv)
    simp only [extDist, hu, ↓reduceDIte, ite_eq_right_iff.mpr (fun heq ↦ absurd heq huv)] at h
    linarith
  · simp only [extDist, hu, ↓reduceDIte] at h
    by_contra huv
    simp only [ite_eq_right_iff.mpr (fun heq ↦ absurd heq huv)] at h
    linarith

private lemma extDist_triangle {X : Type*} [MetricSpace X] {n : ℕ} (e : X ≃ Fin n)
    {R : ℝ} (hR : 0 < R) (hbound : ∀ x y : X, dist x y ≤ R) {m : ℕ} (u v w : Fin m) :
    extDist e R u w ≤ extDist e R u v + extDist e R v w := by
  by_cases huv : u = v
  · subst huv; simp [extDist_self]
  by_cases hvw : v = w
  · subst hvw; simp [extDist_self]
  by_cases huw : u = w
  · subst huw; simp only [extDist_self]
    exact add_nonneg (extDist_nonneg e hR.le u v) (extDist_nonneg e hR.le v u)
  by_cases hu : ¬ u.val < n
  · rw [extDist_eq_R_of_not_lt_left e R hu huw, extDist_eq_R_of_not_lt_left e R hu huv]
    linarith [extDist_nonneg e hR.le v w]
  by_cases hw : ¬ w.val < n
  · rw [extDist_eq_R_of_not_lt_right e R hw huw, extDist_eq_R_of_not_lt_right e R hw hvw]
    linarith [extDist_nonneg e hR.le u v]
  by_cases hv : ¬ v.val < n
  · rw [extDist_eq_R_of_not_lt_right e R hv huv, extDist_eq_R_of_not_lt_left e R hv hvw]
    push Not at hu hw
    simp only [extDist, hu, hw, ↓reduceDIte]
    linarith [hbound (e.symm ⟨u.val, hu⟩) (e.symm ⟨w.val, hw⟩)]
  push Not at hu hv hw
  simp only [extDist, hu, hv, hw, ↓reduceDIte]
  exact dist_triangle _ _ _

private lemma extDist_ptolemy {X : Type*} [MetricSpace X] [IsPtolemaic X] {n : ℕ}
    (e : X ≃ Fin n) {R : ℝ} (hR : 0 < R) (hbound : ∀ x y : X, dist x y ≤ R)
    {m : ℕ} (a b c d : Fin m) :
    extDist e R a b * extDist e R c d ≤
      extDist e R a c * extDist e R b d + extDist e R a d * extDist e R b c := by
  by_cases hdeg : ¬ (a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d)
  · exact degenerate_ptolemy_raw (extDist e R) (extDist_self e R) (extDist_comm e R)
      (extDist_nonneg e hR.le) hdeg
  push Not at hdeg
  obtain ⟨hab, hac, had, hbc, hbd, hcd⟩ := hdeg
  by_cases ha : ¬ a.val < n
  · rw [extDist_eq_R_of_not_lt_left e R ha hab, extDist_eq_R_of_not_lt_left e R ha hac,
      extDist_eq_R_of_not_lt_left e R ha had]
    have htri := extDist_triangle e hR hbound c b d
    rw [extDist_comm e R c b] at htri
    nlinarith [hR]
  by_cases hb : ¬ b.val < n
  · rw [extDist_eq_R_of_not_lt_right e R hb hab, extDist_eq_R_of_not_lt_left e R hb hbd,
      extDist_eq_R_of_not_lt_left e R hb hbc]
    have htri := extDist_triangle e hR hbound c a d
    rw [extDist_comm e R c a] at htri
    nlinarith [hR]
  by_cases hc : ¬ c.val < n
  · rw [extDist_eq_R_of_not_lt_left e R hc hcd, extDist_eq_R_of_not_lt_right e R hc hac,
      extDist_eq_R_of_not_lt_right e R hc hbc]
    have htri := extDist_triangle e hR hbound a d b
    rw [extDist_comm e R d b] at htri
    nlinarith [hR]
  by_cases hd : ¬ d.val < n
  · rw [extDist_eq_R_of_not_lt_right e R hd hcd, extDist_eq_R_of_not_lt_right e R hd hbd,
      extDist_eq_R_of_not_lt_right e R hd had]
    have htri := extDist_triangle e hR hbound a c b
    rw [extDist_comm e R c b] at htri
    nlinarith [hR]
  push Not at ha hb hc hd
  simp only [extDist, ha, hb, hc, hd, ↓reduceDIte]
  exact IsPtolemaic.ptolemy _ _ _ _

/-- Every nonempty finite Ptolemaic metric space embeds isometrically into a Ptolemaic metric
space on `Fin m` for any $m \ge |X|$ via an equidistant off-diagonal extension. -/
theorem IsPtolemaic.exists_isometry_card_eq {X : Type*} [MetricSpace X] [IsPtolemaic X]
    [Fintype X] {m : ℕ} (h1 : 1 ≤ Fintype.card X) (hm : Fintype.card X ≤ m) :
    ∃ (inst : MetricSpace (Fin m)), @IsPtolemaic (Fin m) inst.toPseudoMetricSpace ∧
      ∃ f : X → Fin m, @Isometry X (Fin m) inferInstance inst.toPseudoEMetricSpace f := by
  classical
  obtain ⟨x₀⟩ := Fintype.card_pos_iff.mp h1
  let supDist : ℝ :=
    (Finset.univ : Finset (X × X)).sup' ⟨(x₀, x₀), Finset.mem_univ _⟩ (fun p ↦ dist p.1 p.2)
  let R : ℝ := 1 + supDist
  have hsup_nonneg : 0 ≤ supDist := by
    simpa [supDist] using Finset.le_sup' (fun p : X × X ↦ dist p.1 p.2) (Finset.mem_univ (x₀, x₀))
  have hR : 0 < R := by linarith
  have hbound : ∀ x y : X, dist x y ≤ R := fun x y ↦ by
    have hle : dist x y ≤ supDist :=
      Finset.le_sup' (fun p : X × X ↦ dist p.1 p.2) (Finset.mem_univ (x, y))
    linarith
  let e : X ≃ Fin (Fintype.card X) := Fintype.equivFin X
  let inst : MetricSpace (Fin m) :=
    { dist := extDist e R
      dist_self := extDist_self e R
      dist_comm := extDist_comm e R
      dist_triangle := extDist_triangle e hR hbound
      eq_of_dist_eq_zero := extDist_eq_zero e hR }
  refine ⟨inst, ⟨extDist_ptolemy e hR hbound⟩, fun x ↦ Fin.castLE hm (e x), ?_⟩
  intro x y
  have hdist : @dist (Fin m) inst.toDist (Fin.castLE hm (e x)) (Fin.castLE hm (e y)) =
      dist x y := by
    change extDist e R (Fin.castLE hm (e x)) (Fin.castLE hm (e y)) = dist x y
    simp [extDist, Fin.eta]
  rw [@edist_dist (Fin m) inst.toPseudoMetricSpace, edist_dist, hdist]

/-! ### Inner-product spaces are Ptolemaic -/

/-- Schoenberg--Kay--Chartrand theorem: every real inner-product space is Ptolemaic. -/
theorem IsPtolemaic.of_innerProductSpace {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] : IsPtolemaic E :=
  ⟨fun x y z w ↦ by
    simpa only [dist_comm z y, mul_comm (dist y z) (dist x w)] using
      EuclideanGeometry.mul_dist_le_mul_dist_add_mul_dist x z y w⟩

/-- The real line $\mathbb{R}$ is a Ptolemaic metric space. -/
theorem isPtolemaic_real : IsPtolemaic ℝ :=
  IsPtolemaic.of_innerProductSpace

/-! ### Metric inversion at a basepoint -/

/-- Metric inversion of a distance kernel `d` at basepoint `p`:
$d_p(x, y) = d(x, y) / (d(x, p) d(y, p))$ for $x, y \ne p$ distinct, $d_p(p, y) = 1 / d(p, y)$,
and $d_p(x, x) = 0$. -/
noncomputable def ptolemyInversionDist {X : Type*} (d : X → X → ℝ) (p x y : X) : ℝ := by
  classical
  exact if x = y then 0
    else if x = p then 1 / d p y
    else if y = p then 1 / d x p
    else d x y / (d x p * d y p)

/-- The inverted distance from any point to itself is $0$. -/
@[simp, grind =]
theorem ptolemyInversionDist_self {X : Type*} (d : X → X → ℝ) (p x : X) :
    ptolemyInversionDist d p x x = 0 := by
  classical
  simp [ptolemyInversionDist]

/-- The inverted distance from the basepoint `p` to a distinct point `y` is `1 / d p y`. -/
@[simp]
theorem ptolemyInversionDist_base_left {X : Type*} (d : X → X → ℝ) {p y : X} (hy : y ≠ p) :
    ptolemyInversionDist d p p y = 1 / d p y := by
  classical
  simp [ptolemyInversionDist, hy.symm]

/-- The inverted distance from a point `x ≠ p` to the basepoint `p` is `1 / d x p`. -/
@[simp]
theorem ptolemyInversionDist_base_right {X : Type*} (d : X → X → ℝ) {p x : X} (hx : x ≠ p) :
    ptolemyInversionDist d p x p = 1 / d x p := by
  classical
  simp [ptolemyInversionDist, hx]

/-- The inverted distance between distinct points `x, y ≠ p` is `d x y / (d x p * d y p)`. -/
@[simp]
theorem ptolemyInversionDist_of_ne {X : Type*} (d : X → X → ℝ) {p x y : X}
    (hxy : x ≠ y) (hx : x ≠ p) (hy : y ≠ p) :
    ptolemyInversionDist d p x y = d x y / (d x p * d y p) := by
  classical
  simp [ptolemyInversionDist, hxy, hx, hy]

/-- Definitional unfolding of `Metric.ptolemyInversionDist` with decidable equality. -/
theorem ptolemyInversionDist_def {X : Type*} [DecidableEq X] (d : X → X → ℝ) (p x y : X) :
    ptolemyInversionDist d p x y =
      if x = y then 0
      else if x = p then 1 / d p y
      else if y = p then 1 / d x p
      else d x y / (d x p * d y p) := by
  by_cases hxy : x = y
  · subst hxy; simp
  by_cases hx : x = p
  · subst hx; simp [hxy, Ne.symm hxy]
  by_cases hy : y = p
  · subst hy; simp [hxy]
  simp [hxy, hx, hy]

/-- Symmetry of metric inversion for symmetric kernels. -/
theorem ptolemyInversionDist_symm {X : Type*} {d : X → X → ℝ}
    (hsym : ∀ a b, d a b = d b a) (p x y : X) :
    ptolemyInversionDist d p x y = ptolemyInversionDist d p y x := by
  by_cases hxy : x = y
  · subst hxy; simp
  by_cases hx : x = p
  · subst hx; simp [Ne.symm hxy, hsym]
  by_cases hy : y = p
  · subst hy; simp [hx, hsym]
  simp [hxy, Ne.symm hxy, hx, hy, hsym x y, mul_comm]

/-- Nonnegativity of metric inversion for nonnegative kernels. -/
theorem ptolemyInversionDist_nonneg {X : Type*} {d : X → X → ℝ}
    (hnn : ∀ a b, 0 ≤ d a b) (p x y : X) :
    0 ≤ ptolemyInversionDist d p x y := by
  by_cases hxy : x = y
  · subst hxy; simp
  by_cases hx : x = p
  · subst hx
    rw [ptolemyInversionDist_base_left d (Ne.symm hxy)]
    exact div_nonneg zero_le_one (hnn _ _)
  by_cases hy : y = p
  · subst hy
    rw [ptolemyInversionDist_base_right d hx]
    exact div_nonneg zero_le_one (hnn _ _)
  rw [ptolemyInversionDist_of_ne d hxy hx hy]
  exact div_nonneg (hnn _ _) (mul_nonneg (hnn _ _) (hnn _ _))

/-- Positivity of metric inversion on distinct points for off-diagonal positive kernels. -/
theorem ptolemyInversionDist_pos {X : Type*} {d : X → X → ℝ}
    (hpos : ∀ a b, a ≠ b → 0 < d a b) {p x y : X} (hxy : x ≠ y) :
    0 < ptolemyInversionDist d p x y := by
  by_cases hx : x = p
  · subst hx
    rw [ptolemyInversionDist_base_left d (Ne.symm hxy)]
    exact div_pos zero_lt_one (hpos _ _ hxy)
  by_cases hy : y = p
  · subst hy
    rw [ptolemyInversionDist_base_right d hx]
    exact div_pos zero_lt_one (hpos _ _ hx)
  rw [ptolemyInversionDist_of_ne d hxy hx hy]
  exact div_pos (hpos x y hxy) (mul_pos (hpos x p hx) (hpos y p hy))

/-- Equality to zero for metric inversion of an off-diagonal positive kernel. -/
theorem ptolemyInversionDist_eq_zero_iff {X : Type*} {d : X → X → ℝ}
    (hpos : ∀ a b, a ≠ b → 0 < d a b) {p x y : X} :
    ptolemyInversionDist d p x y = 0 ↔ x = y :=
  ⟨fun h ↦ by_contra fun hxy ↦ (ptolemyInversionDist_pos hpos hxy).ne' h,
    fun h ↦ h ▸ ptolemyInversionDist_self d p x⟩

/-- Metric inversion at a basepoint is an involution on kernels vanishing on the diagonal and
nonzero off the diagonal from `p`. -/
theorem ptolemyInversionDist_involutive {X : Type*} {d : X → X → ℝ} {p : X}
    (h0 : ∀ x, d x x = 0) (hne : ∀ x, x ≠ p → d x p ≠ 0) (x y : X) :
    ptolemyInversionDist (ptolemyInversionDist d p) p x y = d x y := by
  by_cases hxy : x = y
  · subst hxy; simp [h0]
  by_cases hx : x = p
  · subst hx; simp [Ne.symm hxy]
  by_cases hy : y = p
  · subst hy; simp [hx]
  have hdx : d x p ≠ 0 := hne x hx
  have hdy : d y p ≠ 0 := hne y hy
  simp only [ptolemyInversionDist_of_ne _ hxy hx hy, ptolemyInversionDist_base_right _ hx,
    ptolemyInversionDist_base_right _ hy]
  field_simp [hdx, hdy]

private lemma ptolemyInversionDist_triangle_base_left {X : Type*} {d : X → X → ℝ} {p y z : X}
    (hsym : ∀ u v, d u v = d v u) (hpos : ∀ u v, u ≠ v → 0 < d u v)
    (htri : ∀ u v w, d u w ≤ d u v + d v w)
    (hpy : p ≠ y) (hpz : p ≠ z) (hyz : y ≠ z) :
    ptolemyInversionDist d p p z ≤
      ptolemyInversionDist d p p y + ptolemyInversionDist d p y z := by
  have h1 : 0 < d p y := hpos p y hpy
  have h2 : 0 < d p z := hpos p z hpz
  rw [ptolemyInversionDist_base_left _ (Ne.symm hpz),
    ptolemyInversionDist_base_left _ (Ne.symm hpy),
    ptolemyInversionDist_of_ne _ hyz (Ne.symm hpy) (Ne.symm hpz),
    hsym y p, hsym z p]
  have hle : d p y ≤ d p z + d y z := by rw [hsym y z]; exact htri p z y
  calc 1 / d p z
      = d p y / (d p y * d p z) := by field_simp [h1.ne', h2.ne']
    _ ≤ (d p z + d y z) / (d p y * d p z) :=
        div_le_div_of_nonneg_right hle (mul_pos h1 h2).le
    _ = 1 / d p y + d y z / (d p y * d p z) := by field_simp [h1.ne', h2.ne']

/-- The triangle inequality for `Metric.ptolemyInversionDist` holds whenever the underlying kernel
`d` satisfies the triangle and Ptolemaic inequalities. -/
theorem ptolemyInversionDist_triangle {X : Type*} {d : X → X → ℝ} {p : X}
    (h0 : ∀ x, d x x = 0) (hsym : ∀ x y, d x y = d y x)
    (hpos : ∀ x y, x ≠ y → 0 < d x y)
    (htri : ∀ x y z, d x z ≤ d x y + d y z)
    (hptol : ∀ a b c e, d a b * d c e ≤ d a c * d b e + d a e * d b c)
    (x y z : X) :
    ptolemyInversionDist d p x z ≤
      ptolemyInversionDist d p x y + ptolemyInversionDist d p y z := by
  have hnn : ∀ a b, 0 ≤ d a b := fun a b ↦ by
    by_cases hab : a = b
    · subst hab; rw [h0]
    · exact (hpos a b hab).le
  by_cases hxz : x = z
  · subst hxz; simp only [ptolemyInversionDist_self]
    exact add_nonneg (ptolemyInversionDist_nonneg hnn p x y)
      (ptolemyInversionDist_nonneg hnn p y x)
  by_cases hxy : x = y
  · subst hxy; simp
  by_cases hyz : y = z
  · subst hyz; simp
  by_cases hx : x = p
  · subst hx; exact ptolemyInversionDist_triangle_base_left hsym hpos htri hxy hxz hyz
  by_cases hz : z = p
  · subst hz
    rw [ptolemyInversionDist_symm hsym z x z, ptolemyInversionDist_symm hsym z x y,
      ptolemyInversionDist_symm hsym z y z, add_comm]
    exact ptolemyInversionDist_triangle_base_left hsym hpos htri (Ne.symm hyz) (Ne.symm hx)
      (Ne.symm hxy)
  by_cases hy : y = p
  · subst hy
    have hxp : 0 < d x y := hpos x y hxy
    have hzp : 0 < d z y := hpos z y (Ne.symm hyz)
    rw [ptolemyInversionDist_of_ne _ hxz hx hz, ptolemyInversionDist_base_right _ hx,
      ptolemyInversionDist_base_left _ hz, hsym y z]
    have h1 : d x z ≤ d z y + d x y := by rw [hsym z y, add_comm]; exact htri x y z
    calc d x z / (d x y * d z y)
        ≤ (d z y + d x y) / (d x y * d z y) :=
          div_le_div_of_nonneg_right h1 (mul_pos hxp hzp).le
      _ = 1 / d x y + 1 / d z y := by field_simp [hxp.ne', hzp.ne']
  have hxp : 0 < d x p := hpos x p hx
  have hyp : 0 < d y p := hpos y p hy
  have hzp : 0 < d z p := hpos z p hz
  rw [ptolemyInversionDist_of_ne _ hxz hx hz, ptolemyInversionDist_of_ne _ hxy hx hy,
    ptolemyInversionDist_of_ne _ hyz hy hz]
  have hp : d x z * d y p ≤ d x y * d z p + d x p * d y z := by
    rw [hsym y z]; exact hptol x z y p
  have hden : 0 < d x p * d y p * d z p := mul_pos (mul_pos hxp hyp) hzp
  calc d x z / (d x p * d z p)
      = (d x z * d y p) / (d x p * d y p * d z p) := by field_simp [hxp.ne', hyp.ne', hzp.ne']
    _ ≤ (d x y * d z p + d x p * d y z) / (d x p * d y p * d z p) :=
        div_le_div_of_nonneg_right hp hden.le
    _ = d x y / (d x p * d y p) + d y z / (d y p * d z p) := by
        field_simp [hxp.ne', hyp.ne', hzp.ne']

private lemma ptolemyInversionDist_ptolemy_base {X : Type*} {d : X → X → ℝ} {p b c e : X}
    (hsym : ∀ u v, d u v = d v u) (hpos : ∀ u v, u ≠ v → 0 < d u v)
    (htri : ∀ u v w, d u w ≤ d u v + d v w)
    (hpb : p ≠ b) (hpc : p ≠ c) (hpe : p ≠ e) (hbc : b ≠ c) (hbe : b ≠ e) (hce : c ≠ e) :
    ptolemyInversionDist d p p b * ptolemyInversionDist d p c e ≤
      ptolemyInversionDist d p p c * ptolemyInversionDist d p b e +
        ptolemyInversionDist d p p e * ptolemyInversionDist d p b c := by
  have h1 : 0 < d p b := hpos p b hpb
  have h2 : 0 < d p c := hpos p c hpc
  have h3 : 0 < d p e := hpos p e hpe
  rw [ptolemyInversionDist_base_left _ (Ne.symm hpb),
    ptolemyInversionDist_of_ne _ hce (Ne.symm hpc) (Ne.symm hpe),
    ptolemyInversionDist_base_left _ (Ne.symm hpc),
    ptolemyInversionDist_of_ne _ hbe (Ne.symm hpb) (Ne.symm hpe),
    ptolemyInversionDist_base_left _ (Ne.symm hpe),
    ptolemyInversionDist_of_ne _ hbc (Ne.symm hpb) (Ne.symm hpc),
    hsym b p, hsym c p, hsym e p]
  have htri' : d c e ≤ d b e + d b c := by rw [hsym b c, add_comm]; exact htri c b e
  have hden : 0 < d p b * d p c * d p e := mul_pos (mul_pos h1 h2) h3
  calc (1 / d p b) * (d c e / (d p c * d p e))
      = d c e / (d p b * d p c * d p e) := by ring
    _ ≤ (d b e + d b c) / (d p b * d p c * d p e) :=
        div_le_div_of_nonneg_right htri' hden.le
    _ = (1 / d p c) * (d b e / (d p b * d p e)) +
          (1 / d p e) * (d b c / (d p b * d p c)) := by field_simp [h1.ne', h2.ne', h3.ne']

/-- Metric inversion preserves Ptolemy's four-point inequality on kernels satisfying the metric
and Ptolemaic axioms. -/
theorem ptolemyInversionDist_ptolemy {X : Type*} {d : X → X → ℝ} {p : X}
    (h0 : ∀ x, d x x = 0) (hsym : ∀ x y, d x y = d y x)
    (hpos : ∀ x y, x ≠ y → 0 < d x y)
    (htri : ∀ x y z, d x z ≤ d x y + d y z)
    (hptol : ∀ a b c e, d a b * d c e ≤ d a c * d b e + d a e * d b c)
    (a b c e : X) :
    ptolemyInversionDist d p a b * ptolemyInversionDist d p c e ≤
      ptolemyInversionDist d p a c * ptolemyInversionDist d p b e +
        ptolemyInversionDist d p a e * ptolemyInversionDist d p b c := by
  have hnn : ∀ u v, 0 ≤ d u v := fun u v ↦ by
    by_cases huv : u = v
    · subst huv; rw [h0]
    · exact (hpos u v huv).le
  by_cases hdeg : ¬ (a ≠ b ∧ a ≠ c ∧ a ≠ e ∧ b ≠ c ∧ b ≠ e ∧ c ≠ e)
  · exact degenerate_ptolemy_raw (ptolemyInversionDist d p) (ptolemyInversionDist_self d p)
      (ptolemyInversionDist_symm hsym p) (ptolemyInversionDist_nonneg hnn p) hdeg
  push Not at hdeg
  obtain ⟨hab, hac, hae, hbc, hbe, hce⟩ := hdeg
  by_cases ha : a = p
  · subst ha; exact ptolemyInversionDist_ptolemy_base hsym hpos htri hab hac hae hbc hbe hce
  by_cases hb : b = p
  · subst hb
    have h := ptolemyInversionDist_ptolemy_base hsym hpos htri (Ne.symm ha) hbc hbe hac hae hce
    rw [ptolemyInversionDist_symm hsym b a b]
    linarith
  by_cases hc : c = p
  · subst hc
    have h := ptolemyInversionDist_ptolemy_base hsym hpos htri hce (Ne.symm ha) (Ne.symm hb)
      (Ne.symm hae) (Ne.symm hbe) hab
    rw [ptolemyInversionDist_symm hsym c a c, ptolemyInversionDist_symm hsym c b c,
      ptolemyInversionDist_symm hsym c b e, ptolemyInversionDist_symm hsym c a e]
    linarith
  by_cases he : e = p
  · subst he
    have h := ptolemyInversionDist_ptolemy_base hsym hpos htri (Ne.symm hc) (Ne.symm ha)
      (Ne.symm hb) (Ne.symm hac) (Ne.symm hbc) hab
    rw [ptolemyInversionDist_symm hsym e c e, ptolemyInversionDist_symm hsym e a e,
      ptolemyInversionDist_symm hsym e b e, ptolemyInversionDist_symm hsym e a c,
      ptolemyInversionDist_symm hsym e b c]
    linarith
  have hpa : 0 < d a p := hpos a p ha
  have hpb : 0 < d b p := hpos b p hb
  have hpc : 0 < d c p := hpos c p hc
  have hpe : 0 < d e p := hpos e p he
  rw [ptolemyInversionDist_of_ne _ hab ha hb, ptolemyInversionDist_of_ne _ hce hc he,
    ptolemyInversionDist_of_ne _ hac ha hc, ptolemyInversionDist_of_ne _ hbe hb he,
    ptolemyInversionDist_of_ne _ hae ha he, ptolemyInversionDist_of_ne _ hbc hb hc]
  have hden : 0 < d a p * d b p * d c p * d e p :=
    mul_pos (mul_pos (mul_pos hpa hpb) hpc) hpe
  calc (d a b / (d a p * d b p)) * (d c e / (d c p * d e p))
      = (d a b * d c e) / (d a p * d b p * d c p * d e p) := by ring
    _ ≤ (d a c * d b e + d a e * d b c) / (d a p * d b p * d c p * d e p) :=
        div_le_div_of_nonneg_right (hptol a b c e) hden.le
    _ = (d a c / (d a p * d c p)) * (d b e / (d b p * d e p)) +
          (d a e / (d a p * d e p)) * (d b c / (d b p * d c p)) := by
        field_simp [hpa.ne', hpb.ne', hpc.ne', hpe.ne']

/-- Metric inversion of `X` at basepoint `p : X`, equipping the underlying type `X` with the
inverted metric `Metric.ptolemyInversionDist dist p`. -/
@[ext]
structure PtolemyInversion (X : Type*) (p : X) where of ::
  /-- Underlying point in `X`. -/
  val : X

/-- Canonical bijection between `Metric.PtolemyInversion X p` and `X`. -/
def ptolemyInversionEquiv (X : Type*) (p : X) : PtolemyInversion X p ≃ X where
  toFun := PtolemyInversion.val
  invFun := PtolemyInversion.of
  left_inv _ := rfl
  right_inv _ := rfl

/-- Applying `Metric.ptolemyInversionEquiv` extracts the underlying point in `X`. -/
@[simp, grind =]
theorem ptolemyInversionEquiv_apply (X : Type*) (p : X) (x : PtolemyInversion X p) :
    ptolemyInversionEquiv X p x = x.val := by
  rfl

/-- Applying the inverse of `Metric.ptolemyInversionEquiv` wraps a point in `X`. -/
@[simp, grind =]
theorem ptolemyInversionEquiv_symm_apply (X : Type*) (p : X) (x : X) :
    (ptolemyInversionEquiv X p).symm x = PtolemyInversion.of x := by
  rfl

/-- The inverted metric space structure on `Metric.PtolemyInversion X p` when `X` is a Ptolemaic
metric space. -/
noncomputable instance instMetricSpacePtolemyInversion {X : Type*} [MetricSpace X] [IsPtolemaic X]
    (p : X) : MetricSpace (PtolemyInversion X p) where
  dist x y := ptolemyInversionDist dist p x.val y.val
  dist_self x := ptolemyInversionDist_self dist p x.val
  dist_comm x y := ptolemyInversionDist_symm dist_comm p x.val y.val
  dist_triangle x y z :=
    ptolemyInversionDist_triangle dist_self dist_comm (fun _ _ h ↦ dist_pos.mpr h)
      dist_triangle IsPtolemaic.ptolemy x.val y.val z.val
  eq_of_dist_eq_zero {x y} h := by
    have hxy := (ptolemyInversionDist_eq_zero_iff (fun _ _ h' ↦ dist_pos.mpr h')).mp h
    exact PtolemyInversion.ext hxy

/-- Distance formula in `Metric.PtolemyInversion X p`. -/
@[simp, grind =]
theorem dist_ptolemyInversion {X : Type*} [MetricSpace X] [IsPtolemaic X]
    (p : X) (x y : PtolemyInversion X p) :
    dist x y = ptolemyInversionDist dist p x.val y.val := by
  rfl

/-- Metric inversion of a metric space distance at any basepoint is involutive. -/
theorem ptolemyInversionDist_dist_involutive {X : Type*} [MetricSpace X] (p x y : X) :
    ptolemyInversionDist (ptolemyInversionDist dist p) p x y = dist x y :=
  ptolemyInversionDist_involutive dist_self (fun _ h ↦ dist_ne_zero.mpr h) x y

/-- Metric inversion of a Ptolemaic metric space at any basepoint is again Ptolemaic. -/
instance instIsPtolemaicPtolemyInversion {X : Type*} [MetricSpace X] [IsPtolemaic X] (p : X) :
    IsPtolemaic (PtolemyInversion X p) :=
  ⟨fun x y z w ↦ ptolemyInversionDist_ptolemy dist_self dist_comm (fun _ _ h ↦ dist_pos.mpr h)
    dist_triangle IsPtolemaic.ptolemy x.val y.val z.val w.val⟩

/-! ### Complete split graph metrics and the $4$-cycle counterexample -/

/-- Distance kernel of the complete split graph metric $CS(p, r)$ on `Fin p ⊕ Fin r`: $0$ on the
diagonal, $1$ when distinct with at least one vertex in the clique `Fin p`, and $2$ when distinct
with both vertices in the independent set `Fin r`. -/
def completeSplitDist (p r : ℕ) (u v : Fin p ⊕ Fin r) : ℝ :=
  if u = v then 0
  else match u, v with
  | Sum.inr _, Sum.inr _ => 2
  | _, _ => 1

/-- Definitional unfolding of `Metric.completeSplitDist`. -/
theorem completeSplitDist_def (p r : ℕ) (u v : Fin p ⊕ Fin r) :
    completeSplitDist p r u v =
      if u = v then 0 else match u, v with | Sum.inr _, Sum.inr _ => 2 | _, _ => 1 := by
  rfl

/-- Diagonal distance in `Metric.completeSplitDist` is $0$. -/
@[simp, grind =]
theorem completeSplitDist_self (p r : ℕ) (u : Fin p ⊕ Fin r) :
    completeSplitDist p r u u = 0 := by
  simp [completeSplitDist]

/-- Symmetry of `Metric.completeSplitDist`. -/
theorem completeSplitDist_comm (p r : ℕ) (u v : Fin p ⊕ Fin r) :
    completeSplitDist p r u v = completeSplitDist p r v u := by
  cases u <;> cases v <;> simp [completeSplitDist, eq_comm]

/-- Distance between two clique vertices in `Metric.completeSplitDist` is $0$ or $1$. -/
@[simp, grind =]
theorem completeSplitDist_inl_inl (p r : ℕ) (i j : Fin p) :
    completeSplitDist p r (Sum.inl i) (Sum.inl j) = if i = j then 0 else 1 := by
  simp [completeSplitDist]

/-- Distance between a clique vertex and an independent-set vertex in `Metric.completeSplitDist`
is $1$. -/
@[simp, grind =]
theorem completeSplitDist_inl_inr (p r : ℕ) (i : Fin p) (j : Fin r) :
    completeSplitDist p r (Sum.inl i) (Sum.inr j) = 1 := by
  simp [completeSplitDist]

/-- Distance between an independent-set vertex and a clique vertex in `Metric.completeSplitDist`
is $1$. -/
@[simp, grind =]
theorem completeSplitDist_inr_inl (p r : ℕ) (i : Fin r) (j : Fin p) :
    completeSplitDist p r (Sum.inr i) (Sum.inl j) = 1 := by
  simp [completeSplitDist]

/-- Distance between two independent-set vertices in `Metric.completeSplitDist` is $0$ or $2$. -/
@[simp, grind =]
theorem completeSplitDist_inr_inr (p r : ℕ) (i j : Fin r) :
    completeSplitDist p r (Sum.inr i) (Sum.inr j) = if i = j then 0 else 2 := by
  simp [completeSplitDist]

/-- Nonnegativity of `Metric.completeSplitDist`. -/
theorem completeSplitDist_nonneg (p r : ℕ) (u v : Fin p ⊕ Fin r) :
    0 ≤ completeSplitDist p r u v := by
  cases u <;> cases v <;> simp only [completeSplitDist_inl_inl, completeSplitDist_inl_inr,
    completeSplitDist_inr_inl, completeSplitDist_inr_inr] <;> (try split_ifs) <;> norm_num

private lemma one_le_completeSplitDist_of_ne {p r : ℕ} {u v : Fin p ⊕ Fin r} (huv : u ≠ v) :
    1 ≤ completeSplitDist p r u v := by
  cases u with
  | inl i =>
    cases v with
    | inl j =>
      have hij : i ≠ j := fun h ↦ huv (congrArg Sum.inl h)
      simp [hij]
    | inr j => simp
  | inr i =>
    cases v with
    | inl j => simp
    | inr j =>
      have hij : i ≠ j := fun h ↦ huv (congrArg Sum.inr h)
      simp [hij]

private lemma completeSplitDist_le_two (p r : ℕ) (u v : Fin p ⊕ Fin r) :
    completeSplitDist p r u v ≤ 2 := by
  cases u <;> cases v <;> simp only [completeSplitDist_inl_inl, completeSplitDist_inl_inr,
    completeSplitDist_inr_inl, completeSplitDist_inr_inr] <;> (try split_ifs) <;> norm_num

/-- Triangle inequality for `Metric.completeSplitDist`. -/
theorem completeSplitDist_triangle (p r : ℕ) (u v w : Fin p ⊕ Fin r) :
    completeSplitDist p r u w ≤ completeSplitDist p r u v + completeSplitDist p r v w := by
  by_cases huw : u = w
  · subst huw; simp only [completeSplitDist_self]
    exact add_nonneg (completeSplitDist_nonneg p r u v) (completeSplitDist_nonneg p r v u)
  by_cases huv : u = v
  · subst huv; simp
  by_cases hvw : v = w
  · subst hvw; simp
  have h1 := one_le_completeSplitDist_of_ne huv
  have h2 := one_le_completeSplitDist_of_ne hvw
  have h3 := completeSplitDist_le_two p r u w
  linarith

/-- Ptolemy's four-point inequality for `Metric.completeSplitDist`. -/
theorem completeSplitDist_ptolemy (p r : ℕ) (a b c d : Fin p ⊕ Fin r) :
    completeSplitDist p r a b * completeSplitDist p r c d ≤
      completeSplitDist p r a c * completeSplitDist p r b d +
        completeSplitDist p r a d * completeSplitDist p r b c := by
  by_cases hdeg : ¬ (a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d)
  · exact degenerate_ptolemy_raw (completeSplitDist p r) (completeSplitDist_self p r)
      (completeSplitDist_comm p r) (completeSplitDist_nonneg p r) hdeg
  push Not at hdeg
  obtain ⟨hab, hac, had, hbc, hbd, hcd⟩ := hdeg
  have hac1 := one_le_completeSplitDist_of_ne hac
  have hbd1 := one_le_completeSplitDist_of_ne hbd
  have had1 := one_le_completeSplitDist_of_ne had
  have hbc1 := one_le_completeSplitDist_of_ne hbc
  have hrhs : 2 ≤ completeSplitDist p r a c * completeSplitDist p r b d +
      completeSplitDist p r a d * completeSplitDist p r b c := by nlinarith
  cases a with
  | inl ia =>
    have hab1 : completeSplitDist p r (Sum.inl ia) b = 1 := by
      cases b with
      | inl ib => simp [show ia ≠ ib from fun h ↦ hab (congrArg Sum.inl h)]
      | inr jb => simp
    have hcd2 := completeSplitDist_le_two p r c d
    rw [hab1, one_mul]; linarith
  | inr ja =>
    cases b with
    | inl ib =>
      have hab1 : completeSplitDist p r (Sum.inr ja) (Sum.inl ib) = 1 := by simp
      have hcd2 := completeSplitDist_le_two p r c d
      rw [hab1, one_mul]; linarith
    | inr jb =>
      cases c with
      | inl ic =>
        have hcd1 : completeSplitDist p r (Sum.inl ic) d = 1 := by
          cases d with
          | inl id' => simp [show ic ≠ id' from fun h ↦ hcd (congrArg Sum.inl h)]
          | inr jd => simp
        have hab2 := completeSplitDist_le_two p r (Sum.inr ja) (Sum.inr jb)
        rw [hcd1, mul_one]; linarith
      | inr jc =>
        cases d with
        | inl id' =>
          have hcd1 : completeSplitDist p r (Sum.inr jc) (Sum.inl id') = 1 := by simp
          have hab2 := completeSplitDist_le_two p r (Sum.inr ja) (Sum.inr jb)
          rw [hcd1, mul_one]; linarith
        | inr jd =>
          have hjab : ja ≠ jb := fun h ↦ hab (congrArg Sum.inr h)
          have hjac : ja ≠ jc := fun h ↦ hac (congrArg Sum.inr h)
          have hjad : ja ≠ jd := fun h ↦ had (congrArg Sum.inr h)
          have hjbc : jb ≠ jc := fun h ↦ hbc (congrArg Sum.inr h)
          have hjbd : jb ≠ jd := fun h ↦ hbd (congrArg Sum.inr h)
          have hjcd : jc ≠ jd := fun h ↦ hcd (congrArg Sum.inr h)
          simp [hjab, hjac, hjad, hjbc, hjbd, hjcd]

/-- The complete split metric space $CS(p, r)$ on `Fin p ⊕ Fin r`. -/
@[ext]
structure CompleteSplit (p r : ℕ) where
  /-- Underlying vertex in `Fin p ⊕ Fin r`. -/
  toSum : Fin p ⊕ Fin r
  deriving DecidableEq

/-- Canonical bijection between `Metric.CompleteSplit p r` and `Fin p ⊕ Fin r`. -/
def completeSplitEquiv (p r : ℕ) : CompleteSplit p r ≃ Fin p ⊕ Fin r where
  toFun := CompleteSplit.toSum
  invFun := CompleteSplit.mk
  left_inv _ := rfl
  right_inv _ := rfl

/-- Applying `Metric.completeSplitEquiv` extracts the underlying vertex in `Fin p ⊕ Fin r`. -/
@[simp, grind =]
theorem completeSplitEquiv_apply (p r : ℕ) (x : CompleteSplit p r) :
    completeSplitEquiv p r x = x.toSum := by
  rfl

/-- Applying the inverse of `Metric.completeSplitEquiv` constructs a vertex of
`Metric.CompleteSplit p r`. -/
@[simp, grind =]
theorem completeSplitEquiv_symm_apply (p r : ℕ) (x : Fin p ⊕ Fin r) :
    (completeSplitEquiv p r).symm x = CompleteSplit.mk x := by
  rfl

/-- `Fintype` instance on `Metric.CompleteSplit p r` inherited from `Fin p ⊕ Fin r`. -/
instance instFintypeCompleteSplit (p r : ℕ) : Fintype (CompleteSplit p r) :=
  Fintype.ofEquiv (Fin p ⊕ Fin r) (completeSplitEquiv p r).symm

/-- Cardinality of `Metric.CompleteSplit p r` is `p + r`. -/
@[simp]
theorem card_completeSplit (p r : ℕ) : Fintype.card (CompleteSplit p r) = p + r := by
  rw [Fintype.card_congr (completeSplitEquiv p r), Fintype.card_sum, Fintype.card_fin,
    Fintype.card_fin]

/-- Metric space structure on `Metric.CompleteSplit p r`. -/
instance instMetricSpaceCompleteSplit (p r : ℕ) : MetricSpace (CompleteSplit p r) where
  dist x y := completeSplitDist p r x.toSum y.toSum
  dist_self x := completeSplitDist_self p r x.toSum
  dist_comm x y := completeSplitDist_comm p r x.toSum y.toSum
  dist_triangle x y z := completeSplitDist_triangle p r x.toSum y.toSum z.toSum
  eq_of_dist_eq_zero {x y} h := by
    by_contra hxy
    have hne : x.toSum ≠ y.toSum := fun h' ↦ hxy (CompleteSplit.ext h')
    have h1 := one_le_completeSplitDist_of_ne hne
    change completeSplitDist p r x.toSum y.toSum = 0 at h
    linarith

/-- Distance formula in `Metric.CompleteSplit p r`. -/
@[simp, grind =]
theorem dist_completeSplit (p r : ℕ) (x y : CompleteSplit p r) :
    dist x y = completeSplitDist p r x.toSum y.toSum := by
  rfl

/-- Every complete split metric space $CS(p, r)$ is Ptolemaic. -/
instance instIsPtolemaicCompleteSplit (p r : ℕ) : IsPtolemaic (CompleteSplit p r) :=
  ⟨fun a b c d ↦ completeSplitDist_ptolemy p r a.toSum b.toSum c.toSum d.toSum⟩

/-- The complete split simple graph $K_p + \overline{K_r}$ on `Fin p ⊕ Fin r`. -/
def completeSplitGraph (p r : ℕ) : SimpleGraph (Fin p ⊕ Fin r) where
  Adj u v := u ≠ v ∧ match u, v with | Sum.inr _, Sum.inr _ => False | _, _ => True
  symm := ⟨fun u v h ↦ by
    refine ⟨h.1.symm, ?_⟩
    cases u <;> cases v <;> simp_all⟩
  loopless := ⟨fun u h ↦ h.1 rfl⟩

/-- Characterization of adjacency in `Metric.completeSplitGraph`. -/
@[simp]
theorem completeSplitGraph_adj (p r : ℕ) (u v : Fin p ⊕ Fin r) :
    (completeSplitGraph p r).Adj u v ↔
      u ≠ v ∧ match u, v with | Sum.inr _, Sum.inr _ => False | _, _ => True := by
  rfl

/-- When $1 \le p$, the complete split graph `Metric.completeSplitGraph p r` is connected. -/
theorem completeSplitGraph_connected {p r : ℕ} (hp : 1 ≤ p) :
    (completeSplitGraph p r).Connected := by
  let c₀ : Fin p ⊕ Fin r := Sum.inl ⟨0, hp⟩
  have hne : Nonempty (Fin p ⊕ Fin r) := ⟨c₀⟩
  have hc : ∀ v : Fin p ⊕ Fin r, (completeSplitGraph p r).Reachable c₀ v := fun v ↦ by
    by_cases hv : c₀ = v
    · subst hv; exact SimpleGraph.Reachable.refl _
    · refine SimpleGraph.Adj.reachable ?_
      rw [completeSplitGraph_adj]
      exact ⟨hv, by cases v <;> simp [c₀]⟩
  exact ⟨fun u v ↦ (hc u).symm.trans (hc v)⟩

/-- When $1 \le p$, `Metric.completeSplitDist p r` equals the shortest-path graph distance of
`Metric.completeSplitGraph p r`. -/
theorem completeSplitDist_eq_graph_dist {p r : ℕ} (hp : 1 ≤ p) (u v : Fin p ⊕ Fin r) :
    completeSplitDist p r u v = ((completeSplitGraph p r).dist u v : ℝ) := by
  by_cases huv : u = v
  · subst huv; simp
  have hconn := completeSplitGraph_connected hp (r := r)
  by_cases hadj : (completeSplitGraph p r).Adj u v
  · have hd1 : (completeSplitGraph p r).dist u v = 1 :=
      SimpleGraph.dist_eq_one_iff_adj.mpr hadj
    rw [hd1, Nat.cast_one]
    cases u with
    | inl iu =>
      cases v with
      | inl iv => simp [show iu ≠ iv from fun h ↦ huv (congrArg Sum.inl h)]
      | inr jv => simp
    | inr ju =>
      cases v with
      | inl iv => simp
      | inr jv => simp at hadj
  · cases u with
    | inl iu => exact False.elim (hadj ((completeSplitGraph_adj p r _ _).mpr ⟨huv, trivial⟩))
    | inr ju =>
      cases v with
      | inl iv => exact False.elim (hadj ((completeSplitGraph_adj p r _ _).mpr ⟨huv, trivial⟩))
      | inr jv =>
        let c₀ : Fin p ⊕ Fin r := Sum.inl ⟨0, hp⟩
        have hc1 : (completeSplitGraph p r).Adj (Sum.inr ju) c₀ := by simp [c₀]
        have hc2 : (completeSplitGraph p r).Adj c₀ (Sum.inr jv) := by simp [c₀]
        let w : (completeSplitGraph p r).Walk (Sum.inr ju) (Sum.inr jv) :=
          SimpleGraph.Walk.cons hc1 (SimpleGraph.Walk.cons hc2 SimpleGraph.Walk.nil)
        have hlen : w.length = 2 := rfl
        have hle : (completeSplitGraph p r).dist (Sum.inr ju) (Sum.inr jv) ≤ 2 :=
          (SimpleGraph.dist_le w).trans_eq hlen
        have hgt : 1 < (completeSplitGraph p r).dist (Sum.inr ju) (Sum.inr jv) :=
          (hconn (Sum.inr ju) (Sum.inr jv)).one_lt_dist_of_ne_of_not_adj huv hadj
        have hd2 : (completeSplitGraph p r).dist (Sum.inr ju) (Sum.inr jv) = 2 := by omega
        have hne : ju ≠ jv := fun h ↦ huv (congrArg Sum.inr h)
        simp [hd2, hne]

/-- Shortest-path metric space on the $4$-cycle `SimpleGraph.cycleGraph 4` over `Fin 4`. -/
@[instance_reducible]
noncomputable def cycleFourMetricSpace : MetricSpace (Fin 4) where
  dist u v := ((SimpleGraph.cycleGraph 4).dist u v : ℝ)
  dist_self u := by simp
  dist_comm u v := by simp [SimpleGraph.dist_comm]
  dist_triangle u v w := by
    exact_mod_cast (SimpleGraph.connected_cycleGraph_add_one (n := 3)).dist_triangle
      (u := u) (v := v) (w := w)
  edist u v := ((SimpleGraph.cycleGraph 4).dist u v : ℝ≥0∞)
  edist_dist u v := by simp
  eq_of_dist_eq_zero {u v} h :=
    (SimpleGraph.connected_cycleGraph_add_one (n := 3)).dist_eq_zero_iff.mp
      (by exact_mod_cast h)

/-- Distance formula for `Metric.cycleFourMetricSpace`. -/
@[simp]
theorem cycleFourMetricSpace_dist_eq (u v : Fin 4) :
    @dist (Fin 4) cycleFourMetricSpace.toDist u v =
      ((SimpleGraph.cycleGraph 4).dist u v : ℝ) := by
  rfl

/-- The shortest-path metric on the $4$-cycle $C_4$ is not Ptolemaic. -/
theorem not_isPtolemaic_cycleFour :
    ¬ @IsPtolemaic (Fin 4) cycleFourMetricSpace.toPseudoMetricSpace := by
  intro hptol
  have hconn : (SimpleGraph.cycleGraph 4).Connected :=
    SimpleGraph.connected_cycleGraph_add_one (n := 3)
  have hd01 : (SimpleGraph.cycleGraph 4).dist 0 1 = 1 :=
    SimpleGraph.dist_eq_one_iff_adj.mpr (by decide)
  have hd23 : (SimpleGraph.cycleGraph 4).dist 2 3 = 1 :=
    SimpleGraph.dist_eq_one_iff_adj.mpr (by decide)
  have hd03 : (SimpleGraph.cycleGraph 4).dist 0 3 = 1 :=
    SimpleGraph.dist_eq_one_iff_adj.mpr (by decide)
  have hd21 : (SimpleGraph.cycleGraph 4).dist 2 1 = 1 :=
    SimpleGraph.dist_eq_one_iff_adj.mpr (by decide)
  have hadj02 : ¬ (SimpleGraph.cycleGraph 4).Adj 0 2 := by decide
  have hadj13 : ¬ (SimpleGraph.cycleGraph 4).Adj 1 3 := by decide
  let hw02 : (SimpleGraph.cycleGraph 4).Walk 0 2 :=
    SimpleGraph.Walk.cons (by decide : (SimpleGraph.cycleGraph 4).Adj 0 1)
      (SimpleGraph.Walk.cons (by decide : (SimpleGraph.cycleGraph 4).Adj 1 2)
        SimpleGraph.Walk.nil)
  let hw13 : (SimpleGraph.cycleGraph 4).Walk 1 3 :=
    SimpleGraph.Walk.cons (by decide : (SimpleGraph.cycleGraph 4).Adj 1 2)
      (SimpleGraph.Walk.cons (by decide : (SimpleGraph.cycleGraph 4).Adj 2 3)
        SimpleGraph.Walk.nil)
  have hlen02 : hw02.length = 2 := rfl
  have hlen13 : hw13.length = 2 := rfl
  have hgt02 : 1 < (SimpleGraph.cycleGraph 4).dist 0 2 :=
    (hconn 0 2).one_lt_dist_of_ne_of_not_adj (by decide) hadj02
  have hle02 : (SimpleGraph.cycleGraph 4).dist 0 2 ≤ 2 :=
    (SimpleGraph.dist_le hw02).trans_eq hlen02
  have hd02 : (SimpleGraph.cycleGraph 4).dist 0 2 = 2 := by omega
  have hgt13 : 1 < (SimpleGraph.cycleGraph 4).dist 1 3 :=
    (hconn 1 3).one_lt_dist_of_ne_of_not_adj (by decide) hadj13
  have hle13 : (SimpleGraph.cycleGraph 4).dist 1 3 ≤ 2 :=
    (SimpleGraph.dist_le hw13).trans_eq hlen13
  have hd13 : (SimpleGraph.cycleGraph 4).dist 1 3 = 2 := by omega
  have h := @IsPtolemaic.ptolemy (Fin 4) cycleFourMetricSpace.toPseudoMetricSpace hptol 0 2 1 3
  simp only [cycleFourMetricSpace_dist_eq, hd02, hd13, hd01, hd23, hd03, hd21] at h
  norm_num at h

end Metric
