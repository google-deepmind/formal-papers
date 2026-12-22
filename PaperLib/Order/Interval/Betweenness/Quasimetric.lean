module

public import PaperLib.Combinatorics.Digraph.Metric
public import PaperLib.Order.Interval.Betweenness.Defs
public import Mathlib.Topology.MetricSpace.Defs

import PaperLib.Combinatorics.SimpleGraph.GraphBurning

/-!
# Quasimetric Betweenness, Menger's Postulates, and Graph Realizations

Theory of Menger's strict ternary betweenness relation $\mathcal{B}_d$ induced by real-valued
quasimetrics and symmetric metrics $d : V \to V \to \mathbb{R}$, together with shortest-path
realizations on preconnected undirected simple graphs (`SimpleGraph`) and strongly connected
directed graphs (`Digraph`), and explicit descriptions of the path-graph betweenness
`(pathGraph n).metricBetweenness` and the $4$-cycle pre-betweenness
`(cycleGraph 4).metricBetweenness`.

## Main declarations

- `Order.Betweenness.IsQuasimetric`, `Order.Betweenness.IsSymmetricMetric`,
  `Order.Betweenness.isSymmetricMetric_dist`: real-valued quasimetric and symmetric metric
  predicates and `MetricSpace` realization.
- `Order.Betweenness.quasimetricBetweenness`, `Order.Betweenness.relIsoQuasimetricBetweenness`:
  Menger's strict quasimetric betweenness $\mathcal{B}_d$ and ternary relation isomorphism across
  isometric bijections.
- `Order.Betweenness.IsQuasimetric.isStrictTriple_quasimetricBetweenness`,
  `Order.Betweenness.IsQuasimetric.isRightAsymm_quasimetricBetweenness`,
  `Order.Betweenness.IsQuasimetric.isLeftAsymm_quasimetricBetweenness`,
  `Order.Betweenness.IsQuasimetric.isInnerRightTrans_quasimetricBetweenness`,
  `Order.Betweenness.IsQuasimetric.isInnerMidTrans_quasimetricBetweenness`,
  `Order.Betweenness.IsQuasimetric.isInnerLeftTrans_quasimetricBetweenness`,
  `Order.Betweenness.IsQuasimetric.isInnerShiftTrans_quasimetricBetweenness`,
  `Order.Betweenness.IsSymmetricMetric.isSymmetricEnds_quasimetricBetweenness`,
  `Order.Betweenness.IsSymmetricMetric.isPseudometricBetweenness_quasimetricBetweenness`: Menger's
  universal quasimetric and symmetric-metric betweenness postulates.
- `SimpleGraph.metricBetweenness`, `SimpleGraph.Iso.relIsoMetricBetweenness`,
  `SimpleGraph.Preconnected.isSymmetricMetric_dist`,
  `SimpleGraph.Preconnected.isPseudometricBetweenness`: undirected shortest-path metric
  betweenness.
- `Digraph.quasimetricBetweenness`, `Digraph.Iso.relIsoQuasimetricBetweenness`,
  `Digraph.IsStronglyConnected.isQuasimetric_dist`: directed shortest-path quasimetric betweenness
  and Menger postulate corollaries.
- `SimpleGraph.metricBetweenness_pathGraph_iff`,
  `SimpleGraph.isBetweenness_metricBetweenness_pathGraph`, `SimpleGraph.dist_cycleGraph_four`,
  `SimpleGraph.metricBetweenness_cycleGraph_four_iff_add_two`,
  `SimpleGraph.metricBetweenness_cycleGraph_four_iff`,
  `SimpleGraph.isPreBetweenness_metricBetweenness_cycleGraph_four`,
  `SimpleGraph.not_isOuterTrans_metricBetweenness_cycleGraph_four`,
  `SimpleGraph.not_isPointSplit_metricBetweenness_cycleGraph_four`: explicit realizations on $P_n$
  and $C_4$.

## References

* Guillermo Gamboa Quintero, Martín Matamala, Juan Pablo Peña, *A characterization of locally
  ordered ternary relations in terms of digraphs*, arXiv:2509.11956 (2025) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

namespace Order.Betweenness

section QuasimetricDefs

variable {V W : Type*}

/-- A real-valued function $d : V \to V \to \mathbb{R}$ is a quasimetric (asymmetric metric) if it
is nonnegative, satisfies the identity of indiscernibles ($d(x, y) = 0 \leftrightarrow x = y$), and
satisfies the directed triangle inequality $d(x, z) \le d(x, y) + d(y, z)$. -/
def IsQuasimetric (d : V → V → ℝ) : Prop :=
  (∀ x y, 0 ≤ d x y) ∧ (∀ x y, d x y = 0 ↔ x = y) ∧ (∀ x y z, d x z ≤ d x y + d y z)

lemma isQuasimetric_def (d : V → V → ℝ) :
    IsQuasimetric d =
      ((∀ x y, 0 ≤ d x y) ∧ (∀ x y, d x y = 0 ↔ x = y) ∧ (∀ x y z, d x z ≤ d x y + d y z)) := rfl

@[simp, grind =] lemma isQuasimetric_iff {d : V → V → ℝ} :
    IsQuasimetric d ↔
      (∀ x y, 0 ≤ d x y) ∧ (∀ x y, d x y = 0 ↔ x = y) ∧ (∀ x y z, d x z ≤ d x y + d y z) :=
  Iff.rfl

lemma IsQuasimetric.nonneg {d : V → V → ℝ} (hd : IsQuasimetric d) (x y : V) : 0 ≤ d x y :=
  hd.1 x y

lemma IsQuasimetric.eq_zero_iff {d : V → V → ℝ} (hd : IsQuasimetric d) {x y : V} :
    d x y = 0 ↔ x = y :=
  hd.2.1 x y

lemma IsQuasimetric.self {d : V → V → ℝ} (hd : IsQuasimetric d) (x : V) : d x x = 0 :=
  hd.eq_zero_iff.mpr rfl

lemma IsQuasimetric.pos_of_ne {d : V → V → ℝ} (hd : IsQuasimetric d) {x y : V} (hxy : x ≠ y) :
    0 < d x y :=
  lt_of_le_of_ne (hd.nonneg x y) (Ne.symm (hd.eq_zero_iff.not.mpr hxy))

lemma IsQuasimetric.triangle {d : V → V → ℝ} (hd : IsQuasimetric d) (x y z : V) :
    d x z ≤ d x y + d y z :=
  hd.2.2 x y z

/-- A real-valued function $d : V \to V \to \mathbb{R}$ is a symmetric metric if it is a
quasimetric satisfying $d(x, y) = d(y, x)$ for all $x, y \in V$. -/
def IsSymmetricMetric (d : V → V → ℝ) : Prop :=
  IsQuasimetric d ∧ ∀ x y, d x y = d y x

lemma isSymmetricMetric_def (d : V → V → ℝ) :
    IsSymmetricMetric d = (IsQuasimetric d ∧ ∀ x y, d x y = d y x) := rfl

@[simp, grind =] lemma isSymmetricMetric_iff {d : V → V → ℝ} :
    IsSymmetricMetric d ↔ IsQuasimetric d ∧ ∀ x y, d x y = d y x := Iff.rfl

lemma IsSymmetricMetric.isQuasimetric {d : V → V → ℝ} (hd : IsSymmetricMetric d) :
    IsQuasimetric d :=
  hd.1

lemma IsSymmetricMetric.comm {d : V → V → ℝ} (hd : IsSymmetricMetric d) (x y : V) :
    d x y = d y x :=
  hd.2 x y

/-- The distance function `dist` on any `MetricSpace` is a symmetric metric. -/
theorem isSymmetricMetric_dist (V : Type*) [MetricSpace V] :
    IsSymmetricMetric (dist : V → V → ℝ) :=
  ⟨⟨fun _ _ ↦ dist_nonneg, fun _ _ ↦ dist_eq_zero, dist_triangle⟩, dist_comm⟩

/-- Menger's quasimetric betweenness relation $\mathcal{B}_d$ associated to $d : V \to V \to
\mathbb{R}$: a point $b$ lies strictly between $a$ and $c$ when $a \neq b$, $b \neq c$, and
$d(a, c) = d(a, b) + d(b, c)$. -/
def quasimetricBetweenness (d : V → V → ℝ) (a b c : V) : Prop :=
  a ≠ b ∧ b ≠ c ∧ d a c = d a b + d b c

lemma quasimetricBetweenness_def (d : V → V → ℝ) :
    quasimetricBetweenness d = fun a b c ↦ a ≠ b ∧ b ≠ c ∧ d a c = d a b + d b c := rfl

@[simp, grind =] lemma quasimetricBetweenness_iff {d : V → V → ℝ} {a b c : V} :
    quasimetricBetweenness d a b c ↔ a ≠ b ∧ b ≠ c ∧ d a c = d a b + d b c := Iff.rfl

/-- An isometric bijection $e : V \simeq W$ satisfying $d_2(e(x), e(y)) = d_1(x, y)$ induces a
ternary relation isomorphism between `quasimetricBetweenness d₁` and `quasimetricBetweenness d₂`. -/
def relIsoQuasimetricBetweenness {d₁ : V → V → ℝ} {d₂ : W → W → ℝ} (e : V ≃ W)
    (h : ∀ x y, d₂ (e x) (e y) = d₁ x y) :
    RelIso (quasimetricBetweenness d₁) (quasimetricBetweenness d₂) where
  toEquiv := e
  map_rel_iff' := by
    simp only [quasimetricBetweenness_iff, ne_eq, e.apply_eq_iff_eq, h, implies_true]

lemma relIsoQuasimetricBetweenness_def {d₁ : V → V → ℝ} {d₂ : W → W → ℝ} (e : V ≃ W)
    (h : ∀ x y, d₂ (e x) (e y) = d₁ x y) :
    (relIsoQuasimetricBetweenness e h).toEquiv = e := rfl

@[simp, grind =] lemma relIsoQuasimetricBetweenness_apply {d₁ : V → V → ℝ} {d₂ : W → W → ℝ}
    (e : V ≃ W) (h : ∀ x y, d₂ (e x) (e y) = d₁ x y) (x : V) :
    relIsoQuasimetricBetweenness e h x = e x := rfl

end QuasimetricDefs

section MengerPostulates

variable {V : Type*} {d : V → V → ℝ}

/-- Menger's theorem, Postulate **D**: for any quasimetric $d$, `quasimetricBetweenness d` forces
pairwise distinctness (`IsStrictTriple`). -/
theorem IsQuasimetric.isStrictTriple_quasimetricBetweenness (hd : IsQuasimetric d) :
    IsStrictTriple (quasimetricBetweenness d) := by
  rw [isStrictTriple_iff]
  rintro a b c ⟨hab, hbc, hdac⟩
  refine ⟨hab, hbc, ?_⟩
  rintro rfl
  have hab_pos : 0 < d a b := hd.pos_of_ne hab
  have hbc_pos : 0 < d b a := hd.pos_of_ne hbc
  have haa : d a a = 0 := hd.self a
  linarith

/-- Menger's theorem, Postulate **C**: for any quasimetric $d$, `quasimetricBetweenness d` satisfies
right asymmetry (`IsRightAsymm`). -/
theorem IsQuasimetric.isRightAsymm_quasimetricBetweenness (hd : IsQuasimetric d) :
    IsRightAsymm (quasimetricBetweenness d) := by
  rw [isRightAsymm_iff]
  rintro a b c ⟨_, hbc, hdac⟩ ⟨_, _, hdab⟩
  have hbc_pos : 0 < d b c := hd.pos_of_ne hbc
  have hcb_nonneg : 0 ≤ d c b := hd.nonneg c b
  linarith

/-- Menger's theorem, Postulate **C'**: for any quasimetric $d$, `quasimetricBetweenness d`
satisfies left asymmetry (`IsLeftAsymm`). -/
theorem IsQuasimetric.isLeftAsymm_quasimetricBetweenness (hd : IsQuasimetric d) :
    IsLeftAsymm (quasimetricBetweenness d) := by
  rw [isLeftAsymm_iff]
  rintro a b c ⟨hab, _, hdac⟩ ⟨_, _, hdbc⟩
  have hab_pos : 0 < d a b := hd.pos_of_ne hab
  have hba_nonneg : 0 ≤ d b a := hd.nonneg b a
  linarith

/-- Menger's theorem, Postulate **2**: for any quasimetric $d$, `quasimetricBetweenness d` satisfies
inner-right transitivity (`IsInnerRightTrans`). -/
theorem IsQuasimetric.isInnerRightTrans_quasimetricBetweenness (hd : IsQuasimetric d) :
    IsInnerRightTrans (quasimetricBetweenness d) := by
  rw [isInnerRightTrans_iff]
  rintro a b c x ⟨hab, _, hdac⟩ ⟨hbx, _, hdbc⟩
  refine ⟨hab, hbx, ?_⟩
  have h1 : d a c ≤ d a x + d x c := hd.triangle a x c
  have h2 : d a x ≤ d a b + d b x := hd.triangle a b x
  linarith

/-- Menger's theorem, Postulate **3**: for any quasimetric $d$, `quasimetricBetweenness d` satisfies
inner-middle transitivity (`IsInnerMidTrans`). -/
theorem IsQuasimetric.isInnerMidTrans_quasimetricBetweenness (hd : IsQuasimetric d) :
    IsInnerMidTrans (quasimetricBetweenness d) := by
  rw [isInnerMidTrans_iff]
  intro a b c x habc hbxc
  have habx : quasimetricBetweenness d a b x :=
    hd.isInnerRightTrans_quasimetricBetweenness habc hbxc
  have hax : a ≠ x := (hd.isStrictTriple_quasimetricBetweenness habx).2.2
  rcases habc with ⟨_, _, hdac⟩
  rcases hbxc with ⟨_, hxc, hdbc⟩
  refine ⟨hax, hxc, ?_⟩
  have h1 : d a c ≤ d a x + d x c := hd.triangle a x c
  have h2 : d a x ≤ d a b + d b x := hd.triangle a b x
  linarith

/-- Menger's theorem, Postulate **3'**: for any quasimetric $d$, `quasimetricBetweenness d`
satisfies inner-shift transitivity (`IsInnerShiftTrans`). -/
theorem IsQuasimetric.isInnerShiftTrans_quasimetricBetweenness (hd : IsQuasimetric d) :
    IsInnerShiftTrans (quasimetricBetweenness d) := by
  rw [isInnerShiftTrans_iff]
  rintro a b c x ⟨_, hbc, hdac⟩ ⟨_, hxb, hdab⟩
  refine ⟨hxb, hbc, ?_⟩
  have h1 : d a c ≤ d a x + d x c := hd.triangle a x c
  have h2 : d x c ≤ d x b + d b c := hd.triangle x b c
  linarith

/-- Menger's theorem, Postulate **2'**: for any quasimetric $d$, `quasimetricBetweenness d`
satisfies inner-left transitivity (`IsInnerLeftTrans`). -/
theorem IsQuasimetric.isInnerLeftTrans_quasimetricBetweenness (hd : IsQuasimetric d) :
    IsInnerLeftTrans (quasimetricBetweenness d) := by
  rw [isInnerLeftTrans_iff]
  intro a b c x habc haxb
  have hxbc : quasimetricBetweenness d x b c :=
    hd.isInnerShiftTrans_quasimetricBetweenness habc haxb
  have hxc : x ≠ c := (hd.isStrictTriple_quasimetricBetweenness hxbc).2.2
  rcases habc with ⟨_, _, hdac⟩
  rcases haxb with ⟨hax, _, hdab⟩
  refine ⟨hax, hxc, ?_⟩
  have h1 : d a c ≤ d a x + d x c := hd.triangle a x c
  have h2 : d x c ≤ d x b + d b c := hd.triangle x b c
  linarith

/-- For any symmetric metric $d$, `quasimetricBetweenness d` satisfies endpoint symmetry **A**
(`IsSymmetricEnds`). -/
theorem IsSymmetricMetric.isSymmetricEnds_quasimetricBetweenness (hd : IsSymmetricMetric d) :
    IsSymmetricEnds (quasimetricBetweenness d) := by
  rw [isSymmetricEnds_iff]
  rintro a b c ⟨hab, hbc, hdac⟩
  refine ⟨hbc.symm, hab.symm, ?_⟩
  rw [hd.comm c a, hd.comm c b, hd.comm b a, add_comm]
  exact hdac

/-- Menger's theorem for symmetric metrics: for any symmetric metric $d$,
`quasimetricBetweenness d` is a pseudometric betweenness (`IsPseudometricBetweenness`). -/
theorem IsSymmetricMetric.isPseudometricBetweenness_quasimetricBetweenness
    (hd : IsSymmetricMetric d) : IsPseudometricBetweenness (quasimetricBetweenness d) :=
  isPseudometricBetweenness_iff.mpr
    ⟨hd.isSymmetricEnds_quasimetricBetweenness,
      hd.isQuasimetric.isRightAsymm_quasimetricBetweenness,
      hd.isQuasimetric.isStrictTriple_quasimetricBetweenness,
      hd.isQuasimetric.isInnerRightTrans_quasimetricBetweenness,
      hd.isQuasimetric.isInnerMidTrans_quasimetricBetweenness⟩

end MengerPostulates

end Order.Betweenness

namespace SimpleGraph

section ShortestPathRealization

variable {V W : Type*}

/-- Shortest-path metric betweenness $\mathcal{B}_G$ of an undirected simple graph $G$: a vertex $b$
lies strictly between $a$ and $c$ when $a \neq b$, $b \neq c$, and
$\mathrm{dist}_G(a, c) = \mathrm{dist}_G(a, b) + \mathrm{dist}_G(b, c)$. -/
noncomputable def metricBetweenness (G : SimpleGraph V) : V → V → V → Prop :=
  Order.Betweenness.quasimetricBetweenness (fun u v ↦ (G.dist u v : ℝ))

lemma metricBetweenness_def (G : SimpleGraph V) :
    G.metricBetweenness = Order.Betweenness.quasimetricBetweenness (fun u v ↦ (G.dist u v : ℝ)) :=
  rfl

@[simp, grind =] theorem metricBetweenness_iff {G : SimpleGraph V} {a b c : V} :
    G.metricBetweenness a b c ↔ a ≠ b ∧ b ≠ c ∧ G.dist a c = G.dist a b + G.dist b c := by
  rw [metricBetweenness_def, Order.Betweenness.quasimetricBetweenness_iff]
  exact and_congr_right fun _ ↦ and_congr_right fun _ ↦ by norm_cast

/-- A simple graph isomorphism $e : G \simeq_g H$ induces a ternary relation isomorphism between
`G.metricBetweenness` and `H.metricBetweenness`. -/
noncomputable def Iso.relIsoMetricBetweenness {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : Order.Betweenness.RelIso G.metricBetweenness H.metricBetweenness :=
  Order.Betweenness.relIsoQuasimetricBetweenness e.toEquiv fun u v ↦ by
    change (H.dist (e u) (e v) : ℝ) = (G.dist u v : ℝ)
    exact congrArg Nat.cast (e.dist_eq u v)

lemma Iso.relIsoMetricBetweenness_def {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    e.relIsoMetricBetweenness.toEquiv = e.toEquiv := rfl

@[simp, grind =] lemma Iso.relIsoMetricBetweenness_apply {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (v : V) : e.relIsoMetricBetweenness v = e v := rfl

/-- On a preconnected undirected simple graph $G$, the real-valued shortest-path distance
`(u, v) ↦ (G.dist u v : ℝ)` is a symmetric metric. -/
theorem Preconnected.isSymmetricMetric_dist {G : SimpleGraph V} (hG : G.Preconnected) :
    Order.Betweenness.IsSymmetricMetric (fun u v ↦ (G.dist u v : ℝ)) := by
  rw [Order.Betweenness.isSymmetricMetric_iff, Order.Betweenness.isQuasimetric_iff]
  refine ⟨⟨fun _ _ ↦ Nat.cast_nonneg _, fun x y ↦ ?_, fun x y z ↦ ?_⟩,
    fun _ _ ↦ congrArg Nat.cast dist_comm⟩
  · exact (Nat.cast_eq_zero (R := ℝ)).trans (hG x y).dist_eq_zero_iff
  · exact_mod_cast (hG x y).dist_triangle_left z

/-- On a preconnected undirected simple graph $G$, `G.metricBetweenness` is a pseudometric
betweenness (`Order.Betweenness.IsPseudometricBetweenness`). -/
theorem Preconnected.isPseudometricBetweenness {G : SimpleGraph V} (hG : G.Preconnected) :
    Order.Betweenness.IsPseudometricBetweenness G.metricBetweenness :=
  hG.isSymmetricMetric_dist.isPseudometricBetweenness_quasimetricBetweenness

end ShortestPathRealization

end SimpleGraph

namespace Digraph

section ShortestPathRealization

variable {V W : Type*}

/-- Directed shortest-path quasimetric betweenness $\mathcal{B}_D$ of a directed graph $D$: a vertex
$b$ lies strictly between $a$ and $c$ when $a \neq b$, $b \neq c$, and
$\mathrm{dist}_D(a, c) = \mathrm{dist}_D(a, b) + \mathrm{dist}_D(b, c)$. -/
noncomputable def quasimetricBetweenness (D : Digraph V) : V → V → V → Prop :=
  Order.Betweenness.quasimetricBetweenness (fun u v ↦ (D.dist u v : ℝ))

lemma quasimetricBetweenness_def (D : Digraph V) :
    D.quasimetricBetweenness =
      Order.Betweenness.quasimetricBetweenness (fun u v ↦ (D.dist u v : ℝ)) := rfl

@[simp, grind =] theorem quasimetricBetweenness_iff {D : Digraph V} {a b c : V} :
    D.quasimetricBetweenness a b c ↔ a ≠ b ∧ b ≠ c ∧ D.dist a c = D.dist a b + D.dist b c := by
  rw [quasimetricBetweenness_def, Order.Betweenness.quasimetricBetweenness_iff]
  exact and_congr_right fun _ ↦ and_congr_right fun _ ↦ by norm_cast

/-- A digraph isomorphism $e : D.\mathrm{Iso}\ H$ induces a ternary relation isomorphism between
`D.quasimetricBetweenness` and `H.quasimetricBetweenness`. -/
noncomputable def Iso.relIsoQuasimetricBetweenness {D : Digraph V} {H : Digraph W}
    (e : D.Iso H) : Order.Betweenness.RelIso D.quasimetricBetweenness H.quasimetricBetweenness :=
  Order.Betweenness.relIsoQuasimetricBetweenness e.toEquiv fun u v ↦ by
    change (H.dist (e u) (e v) : ℝ) = (D.dist u v : ℝ)
    exact congrArg Nat.cast (e.dist_eq u v)

lemma Iso.relIsoQuasimetricBetweenness_def {D : Digraph V} {H : Digraph W} (e : D.Iso H) :
    e.relIsoQuasimetricBetweenness.toEquiv = e.toEquiv := rfl

@[simp, grind =] lemma Iso.relIsoQuasimetricBetweenness_apply {D : Digraph V} {H : Digraph W}
    (e : D.Iso H) (v : V) : e.relIsoQuasimetricBetweenness v = e v := rfl

/-- On a strongly connected digraph $D$, the real-valued directed shortest-path distance
`(u, v) ↦ (D.dist u v : ℝ)` is a quasimetric. -/
theorem IsStronglyConnected.isQuasimetric_dist {D : Digraph V} (hD : D.IsStronglyConnected) :
    Order.Betweenness.IsQuasimetric (fun u v ↦ (D.dist u v : ℝ)) := by
  rw [Order.Betweenness.isQuasimetric_iff]
  refine ⟨fun _ _ ↦ Nat.cast_nonneg _, fun _ _ ↦ ?_, fun x y z ↦ ?_⟩
  · exact (Nat.cast_eq_zero (R := ℝ)).trans hD.dist_eq_zero_iff
  · exact_mod_cast hD.dist_triangle x y z

/-- On a strongly connected digraph $D$, `D.quasimetricBetweenness` satisfies Postulate **D**
(`Order.Betweenness.IsStrictTriple`). -/
theorem IsStronglyConnected.isStrictTriple_quasimetricBetweenness {D : Digraph V}
    (hD : D.IsStronglyConnected) : Order.Betweenness.IsStrictTriple D.quasimetricBetweenness :=
  hD.isQuasimetric_dist.isStrictTriple_quasimetricBetweenness

/-- On a strongly connected digraph $D$, `D.quasimetricBetweenness` satisfies Postulate **C**
(`Order.Betweenness.IsRightAsymm`). -/
theorem IsStronglyConnected.isRightAsymm_quasimetricBetweenness {D : Digraph V}
    (hD : D.IsStronglyConnected) : Order.Betweenness.IsRightAsymm D.quasimetricBetweenness :=
  hD.isQuasimetric_dist.isRightAsymm_quasimetricBetweenness

/-- On a strongly connected digraph $D$, `D.quasimetricBetweenness` satisfies Postulate **C'**
(`Order.Betweenness.IsLeftAsymm`). -/
theorem IsStronglyConnected.isLeftAsymm_quasimetricBetweenness {D : Digraph V}
    (hD : D.IsStronglyConnected) : Order.Betweenness.IsLeftAsymm D.quasimetricBetweenness :=
  hD.isQuasimetric_dist.isLeftAsymm_quasimetricBetweenness

/-- On a strongly connected digraph $D$, `D.quasimetricBetweenness` satisfies Postulate **2**
(`Order.Betweenness.IsInnerRightTrans`). -/
theorem IsStronglyConnected.isInnerRightTrans_quasimetricBetweenness {D : Digraph V}
    (hD : D.IsStronglyConnected) : Order.Betweenness.IsInnerRightTrans D.quasimetricBetweenness :=
  hD.isQuasimetric_dist.isInnerRightTrans_quasimetricBetweenness

/-- On a strongly connected digraph $D$, `D.quasimetricBetweenness` satisfies Postulate **3**
(`Order.Betweenness.IsInnerMidTrans`). -/
theorem IsStronglyConnected.isInnerMidTrans_quasimetricBetweenness {D : Digraph V}
    (hD : D.IsStronglyConnected) : Order.Betweenness.IsInnerMidTrans D.quasimetricBetweenness :=
  hD.isQuasimetric_dist.isInnerMidTrans_quasimetricBetweenness

/-- On a strongly connected digraph $D$, `D.quasimetricBetweenness` satisfies Postulate **2'**
(`Order.Betweenness.IsInnerLeftTrans`). -/
theorem IsStronglyConnected.isInnerLeftTrans_quasimetricBetweenness {D : Digraph V}
    (hD : D.IsStronglyConnected) : Order.Betweenness.IsInnerLeftTrans D.quasimetricBetweenness :=
  hD.isQuasimetric_dist.isInnerLeftTrans_quasimetricBetweenness

/-- On a strongly connected digraph $D$, `D.quasimetricBetweenness` satisfies Postulate **3'**
(`Order.Betweenness.IsInnerShiftTrans`). -/
theorem IsStronglyConnected.isInnerShiftTrans_quasimetricBetweenness {D : Digraph V}
    (hD : D.IsStronglyConnected) : Order.Betweenness.IsInnerShiftTrans D.quasimetricBetweenness :=
  hD.isQuasimetric_dist.isInnerShiftTrans_quasimetricBetweenness

end ShortestPathRealization

end Digraph

namespace SimpleGraph

section PathAndCycleFour

/-- On `SimpleGraph.pathGraph n`, shortest-path metric betweenness coincides with unoriented strict
linear betweenness on `Fin n`: `(pathGraph n).metricBetweenness i j k` holds if and only if
`(i < j ∧ j < k) ∨ (k < j ∧ j < i)`. -/
theorem metricBetweenness_pathGraph_iff {n : ℕ} {i j k : Fin n} :
    (pathGraph n).metricBetweenness i j k ↔ (i < j ∧ j < k) ∨ (k < j ∧ j < i) := by
  rw [metricBetweenness_iff, dist_pathGraph, dist_pathGraph, dist_pathGraph]
  simp only [ne_eq, Fin.ext_iff, Fin.lt_def]
  omega

/-- For every `n : ℕ`, `(pathGraph n).metricBetweenness` is a full Huntington--Kline betweenness
(`Order.Betweenness.IsBetweenness`). -/
theorem isBetweenness_metricBetweenness_pathGraph (n : ℕ) :
    Order.Betweenness.IsBetweenness (pathGraph n).metricBetweenness := by
  rw [Order.Betweenness.isBetweenness_iff, Order.Betweenness.isSymmetricEnds_iff,
    Order.Betweenness.isTripleTotal_iff, Order.Betweenness.isRightAsymm_iff,
    Order.Betweenness.isStrictTriple_iff, Order.Betweenness.isOuterTrans_iff,
    Order.Betweenness.isInnerRightTrans_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b c; simp only [metricBetweenness_pathGraph_iff, Fin.lt_def]; omega
  · intro a b c; simp only [metricBetweenness_pathGraph_iff, ne_eq, Fin.ext_iff, Fin.lt_def]; omega
  · intro a b c; simp only [metricBetweenness_pathGraph_iff, Fin.lt_def]; omega
  · intro a b c; simp only [metricBetweenness_pathGraph_iff, ne_eq, Fin.ext_iff, Fin.lt_def]; omega
  · intro a b c x; simp only [metricBetweenness_pathGraph_iff, Fin.lt_def]; omega
  · intro a b c x; simp only [metricBetweenness_pathGraph_iff, Fin.lt_def]; omega

private lemma edist_cycleGraph_four_ite (u v : Fin 4) :
    (cycleGraph 4).edist u v =
      if u = v then 0 else if (cycleGraph 4).Adj u v then 1 else 2 := by
  by_cases huv : u = v
  · subst huv; simp
  · by_cases hadj : (cycleGraph 4).Adj u v
    · simp [huv, hadj]
    · simp only [huv, ↓reduceIte, hadj]
      refine le_antisymm ?_ ?_
      · have h1 : (cycleGraph 4).Adj u (u + 1) := by fin_cases u <;> decide
        have h2 : (cycleGraph 4).Adj (u + 1) (u + 2) := by fin_cases u <;> decide
        have hv : v = u + 2 := by fin_cases u <;> fin_cases v <;> revert huv hadj <;> decide
        rw [hv]
        exact_mod_cast (Walk.cons h1 (Walk.cons h2 Walk.nil)).edist_le
      · by_contra! hlt
        rcases edist_le_one_iff_adj_or_eq.mp (Order.le_of_lt_add_one hlt) with h | h
        · exact hadj h
        · exact huv h

/-- Exact shortest-path distance on the undirected $4$-cycle `SimpleGraph.cycleGraph 4`:
`d(u, v) = min(|u - v|, 4 - |u - v|)` for all `u, v : Fin 4`. -/
theorem dist_cycleGraph_four (u v : Fin 4) :
    (cycleGraph 4).dist u v =
      min (Int.natAbs ((u : ℤ) - (v : ℤ))) (4 - Int.natAbs ((u : ℤ) - (v : ℤ))) := by
  have h : (cycleGraph 4).dist u v =
      if u = v then 0 else if (cycleGraph 4).Adj u v then 1 else 2 := by
    rw [dist, edist_cycleGraph_four_ite]
    split_ifs <;> rfl
  rw [h]
  fin_cases u <;> fin_cases v <;> decide

/-- Antipodal characterization of shortest-path metric betweenness on `SimpleGraph.cycleGraph 4`:
`(cycleGraph 4).metricBetweenness a b c` holds if and only if $b \notin \{a, c\}$ and $a + 2 = c$ in
`Fin 4`. -/
theorem metricBetweenness_cycleGraph_four_iff_add_two {a b c : Fin 4} :
    (cycleGraph 4).metricBetweenness a b c ↔ b ≠ a ∧ b ≠ c ∧ a + 2 = c := by
  rw [metricBetweenness_iff, dist_cycleGraph_four, dist_cycleGraph_four, dist_cycleGraph_four]
  fin_cases a <;> fin_cases b <;> fin_cases c <;> decide

/-- Explicit eight-triple enumeration of `(cycleGraph 4).metricBetweenness` on `Fin 4`:
$\mathcal{B}_{C_4} = \{012, 210, 032, 230, 103, 301, 123, 321\}$. -/
theorem metricBetweenness_cycleGraph_four_iff {a b c : Fin 4} :
    (cycleGraph 4).metricBetweenness a b c ↔
      (a, b, c) ∈ ({(0, 1, 2), (2, 1, 0), (0, 3, 2), (2, 3, 0),
        (1, 0, 3), (3, 0, 1), (1, 2, 3), (3, 2, 1)} : Set (Fin 4 × Fin 4 × Fin 4)) := by
  rw [metricBetweenness_cycleGraph_four_iff_add_two]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  fin_cases a <;> fin_cases b <;> fin_cases c <;> decide

/-- Shortest-path metric betweenness `(cycleGraph 4).metricBetweenness` on $C_4$ is a
pre-betweenness (`Order.Betweenness.IsPreBetweenness`). -/
theorem isPreBetweenness_metricBetweenness_cycleGraph_four :
    Order.Betweenness.IsPreBetweenness (cycleGraph 4).metricBetweenness := by
  have hp : Order.Betweenness.IsPseudometricBetweenness (cycleGraph 4).metricBetweenness :=
    preconnected_cycleGraph.isPseudometricBetweenness
  have hB : Order.Betweenness.IsTripleTotal (cycleGraph 4).metricBetweenness := by
    rw [Order.Betweenness.isTripleTotal_iff]
    intro a b c
    simp only [metricBetweenness_cycleGraph_four_iff_add_two]
    fin_cases a <;> fin_cases b <;> fin_cases c <;> decide
  exact Order.Betweenness.isPreBetweenness_iff.mpr
    ⟨hp.isSymmetricEnds, hB, hp.isRightAsymm, hp.isStrictTriple, hp.isInnerRightTrans⟩

/-- `(cycleGraph 4).metricBetweenness` violates outer transitivity **1**
(`¬ Order.Betweenness.IsOuterTrans`): $012 \in \mathcal{B}_{C_4}$ and $123 \in \mathcal{B}_{C_4}$,
whereas $013 \notin \mathcal{B}_{C_4}$. -/
theorem not_isOuterTrans_metricBetweenness_cycleGraph_four :
    ¬ Order.Betweenness.IsOuterTrans (cycleGraph 4).metricBetweenness := by
  intro h
  have h012 : (cycleGraph 4).metricBetweenness 0 1 2 :=
    metricBetweenness_cycleGraph_four_iff_add_two.mpr (by decide)
  have h123 : (cycleGraph 4).metricBetweenness 1 2 3 :=
    metricBetweenness_cycleGraph_four_iff_add_two.mpr (by decide)
  have hnot013 : ¬ (cycleGraph 4).metricBetweenness 0 1 3 := by
    rw [metricBetweenness_cycleGraph_four_iff_add_two]; decide
  exact hnot013 (h.outer_trans h012 h123)

/-- `(cycleGraph 4).metricBetweenness` violates four-point splitting **9**
(`¬ Order.Betweenness.IsPointSplit`): $012 \in \mathcal{B}_{C_4}$ and $3 \neq 1$, whereas neither
$013$ nor $312$ lies in $\mathcal{B}_{C_4}$. -/
theorem not_isPointSplit_metricBetweenness_cycleGraph_four :
    ¬ Order.Betweenness.IsPointSplit (cycleGraph 4).metricBetweenness := by
  intro h
  have h012 : (cycleGraph 4).metricBetweenness 0 1 2 :=
    metricBetweenness_cycleGraph_four_iff_add_two.mpr (by decide)
  have hnot013 : ¬ (cycleGraph 4).metricBetweenness 0 1 3 := by
    rw [metricBetweenness_cycleGraph_four_iff_add_two]; decide
  have hnot312 : ¬ (cycleGraph 4).metricBetweenness 3 1 2 := by
    rw [metricBetweenness_cycleGraph_four_iff_add_two]; decide
  rcases h.point_split (by decide : (3 : Fin 4) ≠ 1) h012 with h013 | h312
  · exact hnot013 h013
  · exact hnot312 h312

end PathAndCycleFour

end SimpleGraph
