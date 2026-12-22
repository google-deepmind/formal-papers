module

public import PaperLib.Topology.MetricSpace.GromovHyperbolic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Cayley

/-!
# Geodesic Walks, Connected Graph Metrics, and Combinatorial Rips Hyperbolicity

This module develops geodesic walks and shortest-walk vertex metric spaces on connected simple
graphs, computes the shortest-walk distance and tree structure of the integer line Cayley graph,
and proves the quantitative equivalence between combinatorial Rips slimness and Gromov four-point
hyperbolicity.

## Main declarations

- `SimpleGraph.Walk.IsGeodesic`, `SimpleGraph.Connected.geodesicWalk`,
  `SimpleGraph.Connected.metricSpace`, `SimpleGraph.Iso.isometryEquiv`,
  `SimpleGraph.addCayley_int_singleton_one_dist`, `SimpleGraph.isTree_addCayley_int_singleton_one`
- `SimpleGraph.IsRipsHyperbolicWith`, `SimpleGraph.IsRipsHyperbolic`,
  `SimpleGraph.IsRipsHyperbolicWith.isGromovHyperbolicWith`,
  `SimpleGraph.Connected.isRipsHyperbolicWith_of_isGromovHyperbolicWith`,
  `SimpleGraph.Connected.isRipsHyperbolic_iff_isGromovHyperbolic`,
  `SimpleGraph.isRipsHyperbolicWith_zero_addCayley_int_singleton_one`,
  `SimpleGraph.isRipsHyperbolic_addCayley_int_singleton_one`

## References

* Vašek Chvátal, Ida Kantor, *Metric spaces in which many triangles are degenerate*,
  arXiv:2209.14361 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped ENNReal

namespace SimpleGraph

/-! ### 1. Geodesic Walks, Connected Graph Metric, and the Integer Line Tree -/

section GeodesicWalks

namespace Walk

variable {V : Type*} {G : SimpleGraph V} {u v : V}

/-- A walk `p : G.Walk u v` in a simple graph `G` is a geodesic walk if its length equals the
shortest-walk distance `G.dist u v`. -/
def IsGeodesic (p : G.Walk u v) : Prop := p.length = G.dist u v

/-- Definitional unfolding of `SimpleGraph.Walk.IsGeodesic`. -/
theorem isGeodesic_def (p : G.Walk u v) : p.IsGeodesic = (p.length = G.dist u v) := rfl

/-- Characterization of `SimpleGraph.Walk.IsGeodesic`. -/
@[simp, grind =]
theorem isGeodesic_iff {p : G.Walk u v} : p.IsGeodesic ↔ p.length = G.dist u v := Iff.rfl

/-- Every geodesic walk in a simple graph is a simple path. -/
theorem IsGeodesic.isPath {p : G.Walk u v} (hp : p.IsGeodesic) : p.IsPath :=
  p.isPath_of_length_eq_dist hp

/-- Reversing a geodesic walk produces a geodesic walk. -/
theorem IsGeodesic.reverse {p : G.Walk u v} (hp : p.IsGeodesic) : p.reverse.IsGeodesic := by
  rw [isGeodesic_iff, length_reverse, hp, dist_comm]

/-- Every contiguous subwalk of a geodesic walk is a geodesic walk. -/
theorem IsGeodesic.subwalk {u₁ v₁ : V} {p : G.Walk u v} {q : G.Walk u₁ v₁}
    (hp : p.IsGeodesic) (hq : q.IsSubwalk p) : q.IsGeodesic :=
  length_eq_dist_of_subwalk hp hq

/-- Along a geodesic walk `p`, the graph distance between `p.getVert i` and `p.getVert j`
(`i ≤ j ≤ p.length`) equals `j - i`. -/
theorem IsGeodesic.dist_getVert {p : G.Walk u v} (hp : p.IsGeodesic) {i j : ℕ}
    (hij : i ≤ j) (hj : j ≤ p.length) :
    G.dist (p.getVert i) (p.getVert j) = j - i := by
  have heq : (p.drop i).getVert (j - i) = p.getVert j := by
    rw [drop_getVert, Nat.add_sub_of_le hij]
  refine (hp.subwalk ((((p.drop i).isSubwalk_take (j - i)).trans
    (p.isSubwalk_drop i)).copy rfl heq rfl rfl)).symm.trans ?_
  rw [length_copy, take_length, drop_length, min_eq_left (by omega)]

/-- A walk `p` is geodesic if and only if `G.dist (p.getVert i) (p.getVert j) = j - i` for all
`0 ≤ i ≤ j ≤ p.length`. -/
theorem isGeodesic_iff_forall_dist_getVert {p : G.Walk u v} :
    p.IsGeodesic ↔
      ∀ i j : ℕ, i ≤ j → j ≤ p.length → G.dist (p.getVert i) (p.getVert j) = j - i :=
  ⟨fun hp _ _ hij hj ↦ hp.dist_getVert hij hj,
    fun h ↦ by simpa using (h 0 p.length (Nat.zero_le _) le_rfl).symm⟩

end Walk

namespace Connected

variable {V : Type*} {G : SimpleGraph V}

/-- In a connected simple graph, every pair of vertices is joined by a geodesic walk. -/
theorem exists_isGeodesic (hconn : G.Connected) (u v : V) : ∃ p : G.Walk u v, p.IsGeodesic :=
  hconn.exists_walk_length_eq_dist u v

/-- Chosen geodesic walk between `u` and `v` in a connected simple graph. -/
noncomputable def geodesicWalk (hconn : G.Connected) (u v : V) : G.Walk u v :=
  (hconn.exists_isGeodesic u v).choose

/-- The chosen walk `hconn.geodesicWalk u v` is a geodesic walk. -/
theorem isGeodesic_geodesicWalk (hconn : G.Connected) (u v : V) :
    (hconn.geodesicWalk u v).IsGeodesic :=
  (hconn.exists_isGeodesic u v).choose_spec

/-- The length of `hconn.geodesicWalk u v` equals `G.dist u v`. -/
@[simp, grind =]
theorem geodesicWalk_length (hconn : G.Connected) (u v : V) :
    (hconn.geodesicWalk u v).length = G.dist u v :=
  hconn.isGeodesic_geodesicWalk u v

/-- Shortest-walk `MetricSpace` structure on the vertex type `V` of a connected simple graph `G`,
with `dist u v = (G.dist u v : ℝ)`. -/
@[instance_reducible]
noncomputable def metricSpace (hconn : G.Connected) : MetricSpace V where
  dist u v := (G.dist u v : ℝ)
  dist_self u := by simp
  dist_comm u v := by simp [SimpleGraph.dist_comm]
  dist_triangle u v w := by exact_mod_cast hconn.dist_triangle (u := u) (v := v) (w := w)
  edist u v := (G.dist u v : ℝ≥0∞)
  edist_dist u v := by simp
  eq_of_dist_eq_zero {u v} h := hconn.dist_eq_zero_iff.mp (by exact_mod_cast h)

/-- Definitional unfolding of `SimpleGraph.Connected.metricSpace`. -/
theorem metricSpace_def (hconn : G.Connected) :
    hconn.metricSpace =
      { dist := fun u v ↦ (G.dist u v : ℝ)
        dist_self := hconn.metricSpace.dist_self
        dist_comm := hconn.metricSpace.dist_comm
        dist_triangle := hconn.metricSpace.dist_triangle
        edist := fun u v ↦ (G.dist u v : ℝ≥0∞)
        edist_dist := hconn.metricSpace.edist_dist
        eq_of_dist_eq_zero := hconn.metricSpace.eq_of_dist_eq_zero } := rfl

/-- Distance in `hconn.metricSpace` equals `(G.dist u v : ℝ)`. -/
@[simp]
theorem metricSpace_dist_eq (hconn : G.Connected) (u v : V) :
    @Dist.dist V hconn.metricSpace.toDist u v = (G.dist u v : ℝ) := rfl

end Connected

namespace Iso

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- A graph isomorphism between connected simple graphs induces an isometric equivalence between
their shortest-walk vertex metric spaces. -/
noncomputable def isometryEquiv (e : G ≃g H) (hconnV : G.Connected) (hconnW : H.Connected) :
    @IsometryEquiv V W hconnV.metricSpace.toPseudoEMetricSpace
      hconnW.metricSpace.toPseudoEMetricSpace := by
  let _ : MetricSpace V := hconnV.metricSpace
  let _ : MetricSpace W := hconnW.metricSpace
  exact { toEquiv := e.toEquiv, isometry_toFun := Isometry.of_dist_eq fun u v ↦ by simp }

/-- Definitional unfolding of the underlying function of `SimpleGraph.Iso.isometryEquiv`. -/
theorem isometryEquiv_def (e : G ≃g H) (hconnV : G.Connected) (hconnW : H.Connected) :
    (@DFunLike.coe _ _ _ _ (e.isometryEquiv hconnV hconnW)) = (e : V → W) := rfl

/-- Evaluation of `e.isometryEquiv hconnV hconnW` agrees with `e`. -/
@[simp, grind =]
theorem isometryEquiv_apply (e : G ≃g H) (hconnV : G.Connected) (hconnW : H.Connected) (u : V) :
    e.isometryEquiv hconnV hconnW u = e u := rfl

/-- Evaluation of the inverse of `e.isometryEquiv hconnV hconnW` agrees with `e.symm`. -/
@[simp]
theorem isometryEquiv_symm_apply (e : G ≃g H) (hconnV : G.Connected) (hconnW : H.Connected)
    (w : W) :
    @IsometryEquiv.symm V W hconnV.metricSpace.toPseudoEMetricSpace
      hconnW.metricSpace.toPseudoEMetricSpace (e.isometryEquiv hconnV hconnW) w = e.symm w := rfl

end Iso

private lemma addCayley_step_walk {A : Type*} [AddCommGroup A] {S : Set A} {g : A} (hg : g ∈ S)
    (hg0 : g ≠ 0) (a : A) :
    ∀ n : ℕ, ∃ p : (addCayley S).Walk a (a + n • g), p.length = n
  | 0 => ⟨Walk.nil.copy rfl (by simp), by simp⟩
  | n + 1 => by
    obtain ⟨q, hq⟩ := addCayley_step_walk hg hg0 (a + g) n
    have hadj := (addCayley_adj S a (a + g)).mpr
      ⟨by simpa [eq_comm] using hg0, Or.inl (by simpa using hg)⟩
    exact ⟨(Walk.cons hadj q).copy rfl (by rw [add_nsmul, one_nsmul]; abel), by simp [hq]⟩

private lemma addCayley_zsmul_walk {A : Type*} [AddCommGroup A] {S : Set A} {g : A} (hg : g ∈ S)
    (hg0 : g ≠ 0) (a : A) (k : ℤ) :
    ∃ p : (addCayley S).Walk a (a + k • g), p.length = k.natAbs := by
  rcases Int.natAbs_eq k with hk | hk
  · obtain ⟨p, hp⟩ := addCayley_step_walk hg hg0 a k.natAbs
    exact ⟨p.copy rfl (by rw [← natCast_zsmul, ← hk]), by simp [hp]⟩
  · obtain ⟨p, hp⟩ := addCayley_step_walk hg hg0 (a + k • g) k.natAbs
    have heq : a + k • g + k.natAbs • g = a := by
      rw [← natCast_zsmul, show (k.natAbs : ℤ) = -k by omega, neg_zsmul]; abel
    exact ⟨(p.copy rfl heq).reverse, by simp [hp]⟩

private lemma addCayley_int_singleton_one_adj_iff (a b : ℤ) :
    (addCayley {(1 : ℤ)}).Adj a b ↔ b = a + 1 ∨ a = b + 1 := by
  rw [addCayley_adj]; simp only [Set.mem_singleton_iff]; omega

private lemma natAbs_sub_le_walk_length_int :
    ∀ {a b : ℤ} (p : (addCayley {(1 : ℤ)}).Walk a b), (a - b).natAbs ≤ p.length
  | _, _, .nil => by simp
  | _, _, .cons hadj q => by
    have := (addCayley_int_singleton_one_adj_iff _ _).mp hadj
    have := natAbs_sub_le_walk_length_int q; simp only [Walk.length_cons]; omega

private lemma exists_walk_length_natAbs_int (a b : ℤ) :
    ∃ p : (addCayley {(1 : ℤ)}).Walk a b, p.length = (a - b).natAbs := by
  obtain ⟨p, hp⟩ := addCayley_zsmul_walk (Set.mem_singleton (1 : ℤ)) one_ne_zero a (b - a)
  exact ⟨p.copy rfl (by simp), by rw [Walk.length_copy, hp]; omega⟩

private lemma step_dir_of_isPath_int {a m b : ℤ} (hadj : (addCayley {(1 : ℤ)}).Adj a m)
    (q : (addCayley {(1 : ℤ)}).Walk m b) (hp : (Walk.cons hadj q).IsPath) :
    (m = a + 1 → b = a + (q.length + 1 : ℤ)) ∧ (a = m + 1 → a = b + (q.length + 1 : ℤ)) := by
  induction q generalizing a with
  | nil => simp only [Walk.length_nil, Nat.cast_zero, zero_add]; exact ⟨id, id⟩
  | @cons m k b hadj₂ r ih =>
    obtain ⟨hp_tail, ha_notMem⟩ := (Walk.cons_isPath_iff hadj (.cons hadj₂ r)).mp hp
    have hak : a ≠ k := by rintro rfl; exact ha_notMem (by simp)
    have := (addCayley_int_singleton_one_adj_iff a m).mp hadj
    have := (addCayley_int_singleton_one_adj_iff m k).mp hadj₂
    obtain ⟨ih₁, ih₂⟩ := ih hadj₂ hp_tail
    simp only [Walk.length_cons, Nat.cast_add, Nat.cast_one]
    exact ⟨fun hm ↦ by have := ih₁ (by omega); omega, fun hm ↦ by have := ih₂ (by omega); omega⟩

/-- Shortest-walk distance in the integer line Cayley graph `SimpleGraph.addCayley {(1 : ℤ)}`
equals `|a - b|`. -/
@[simp, grind =]
theorem addCayley_int_singleton_one_dist (a b : ℤ) :
    (addCayley {(1 : ℤ)}).dist a b = (a - b).natAbs := by
  obtain ⟨p, hp⟩ := exists_walk_length_natAbs_int a b
  obtain ⟨q, hq⟩ := p.reachable.exists_walk_length_eq_dist
  exact le_antisymm (hp ▸ dist_le p) (hq ▸ natAbs_sub_le_walk_length_int q)

/-- The Cayley graph `SimpleGraph.addCayley {(1 : ℤ)}` on `ℤ` is a combinatorial tree. -/
theorem isTree_addCayley_int_singleton_one : (addCayley {(1 : ℤ)}).IsTree where
  connected := { preconnected := fun a b ↦ (exists_walk_length_natAbs_int a b).choose.reachable
                 nonempty := ⟨0⟩ }
  isAcyclic v c hc := by
    cases c with
    | nil => exact hc.not_nil Walk.Nil.nil
    | @cons _ m _ hadj q =>
      have hq_path : q.IsPath := by simpa using hc.isPath_tail
      have hlen_ge : 3 ≤ (Walk.cons hadj q).length := hc.three_le_length
      cases q with
      | nil => simp at hlen_ge
      | @cons _ k _ hadj₂ r =>
        obtain ⟨h₁, h₂⟩ := step_dir_of_isPath_int hadj₂ r hq_path
        have := (addCayley_int_singleton_one_adj_iff v m).mp hadj
        have hadj_mk := (addCayley_int_singleton_one_adj_iff m k).mp hadj₂
        have : 1 ≤ r.length := by simpa using hlen_ge
        rcases hadj_mk with hmk | hmk
        · have := h₁ hmk; omega
        · have := h₂ hmk; omega

end GeodesicWalks

/-! ### 2. Combinatorial Rips Hyperbolicity and Equivalence with Gromov Hyperbolicity -/

section RipsHyperbolic

/-- A simple graph `G` is `δ`-Rips hyperbolic (`δ : ℕ`) if `G` is connected and every triangle of
geodesic walks in `G` is `δ`-slim. -/
def IsRipsHyperbolicWith {V : Type*} (δ : ℕ) (G : SimpleGraph V) : Prop :=
  G.Connected ∧
    ∀ ⦃x y z : V⦄ ⦃p₁ : G.Walk x y⦄ ⦃p₂ : G.Walk x z⦄ ⦃p₃ : G.Walk z y⦄,
      p₁.IsGeodesic → p₂.IsGeodesic → p₃.IsGeodesic →
      ∀ w ∈ p₁.support, ∃ u : V, (u ∈ p₂.support ∨ u ∈ p₃.support) ∧ G.dist w u ≤ δ

/-- A simple graph `G` is Rips hyperbolic if it is `δ`-Rips hyperbolic for some `δ : ℕ`. -/
def IsRipsHyperbolic {V : Type*} (G : SimpleGraph V) : Prop := ∃ δ : ℕ, G.IsRipsHyperbolicWith δ

/-- Definitional unfolding of `SimpleGraph.IsRipsHyperbolicWith`. -/
theorem isRipsHyperbolicWith_def {V : Type*} (δ : ℕ) (G : SimpleGraph V) :
    G.IsRipsHyperbolicWith δ =
      (G.Connected ∧ ∀ ⦃x y z : V⦄ ⦃p₁ : G.Walk x y⦄ ⦃p₂ : G.Walk x z⦄ ⦃p₃ : G.Walk z y⦄,
        p₁.IsGeodesic → p₂.IsGeodesic → p₃.IsGeodesic →
        ∀ w ∈ p₁.support, ∃ u : V, (u ∈ p₂.support ∨ u ∈ p₃.support) ∧ G.dist w u ≤ δ) := rfl

/-- Characterization of `SimpleGraph.IsRipsHyperbolicWith`. -/
@[simp, grind =]
theorem isRipsHyperbolicWith_iff {V : Type*} {δ : ℕ} {G : SimpleGraph V} :
    G.IsRipsHyperbolicWith δ ↔
      G.Connected ∧ ∀ ⦃x y z : V⦄ ⦃p₁ : G.Walk x y⦄ ⦃p₂ : G.Walk x z⦄ ⦃p₃ : G.Walk z y⦄,
        p₁.IsGeodesic → p₂.IsGeodesic → p₃.IsGeodesic →
        ∀ w ∈ p₁.support, ∃ u : V, (u ∈ p₂.support ∨ u ∈ p₃.support) ∧ G.dist w u ≤ δ := Iff.rfl

/-- Definitional unfolding of `SimpleGraph.IsRipsHyperbolic`. -/
theorem isRipsHyperbolic_def {V : Type*} (G : SimpleGraph V) :
    G.IsRipsHyperbolic = ∃ δ : ℕ, G.IsRipsHyperbolicWith δ := rfl

/-- Characterization of `SimpleGraph.IsRipsHyperbolic`. -/
@[simp, grind =]
theorem isRipsHyperbolic_iff {V : Type*} {G : SimpleGraph V} :
    G.IsRipsHyperbolic ↔ ∃ δ : ℕ, G.IsRipsHyperbolicWith δ := Iff.rfl

/-- Every `δ`-Rips hyperbolic simple graph is connected. -/
theorem IsRipsHyperbolicWith.connected {V : Type*} {δ : ℕ} {G : SimpleGraph V}
    (h : G.IsRipsHyperbolicWith δ) : G.Connected := h.1

/-- Every `δ`-Rips hyperbolic simple graph is qualitatively Rips hyperbolic. -/
theorem IsRipsHyperbolicWith.isRipsHyperbolic {V : Type*} {δ : ℕ} {G : SimpleGraph V}
    (h : G.IsRipsHyperbolicWith δ) : G.IsRipsHyperbolic := ⟨δ, h⟩

/-- Monotonicity of `SimpleGraph.IsRipsHyperbolicWith` in the slimness constant `δ`. -/
theorem IsRipsHyperbolicWith.mono {V : Type*} {δ δ₁ : ℕ} {G : SimpleGraph V}
    (h : G.IsRipsHyperbolicWith δ) (hδ : δ ≤ δ₁) : G.IsRipsHyperbolicWith δ₁ :=
  ⟨h.1, fun _ _ _ _ _ _ hp₁ hp₂ hp₃ w hw ↦
    let ⟨u, hu, hd⟩ := h.2 hp₁ hp₂ hp₃ w hw; ⟨u, hu, hd.trans hδ⟩⟩

/-- Every Rips hyperbolic simple graph is connected. -/
theorem IsRipsHyperbolic.connected {V : Type*} {G : SimpleGraph V} (h : G.IsRipsHyperbolic) :
    G.Connected := h.choose_spec.connected

private lemma isRipsHyperbolicWith_of_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {δ : ℕ} (e : G ≃g H) (hG : G.IsRipsHyperbolicWith δ) : H.IsRipsHyperbolicWith δ := by
  refine ⟨e.connected_iff.mp hG.connected, fun x y z p₁ p₂ p₃ hp₁ hp₂ hp₃ w hw ↦ ?_⟩
  obtain ⟨u, hu, hdu⟩ := hG.2 (p₁ := p₁.map e.symm.toHom) (p₂ := p₂.map e.symm.toHom)
    (p₃ := p₃.map e.symm.toHom) (by simpa [Walk.isGeodesic_iff] using hp₁)
    (by simpa [Walk.isGeodesic_iff] using hp₂) (by simpa [Walk.isGeodesic_iff] using hp₃)
    (e.symm w) (by rw [Walk.support_map]; exact List.mem_map_of_mem hw)
  refine ⟨e u, ?_, by simpa [← e.dist_eq (e.symm w) u] using hdu⟩
  rcases hu with hu₂ | hu₃ <;> rw [Walk.support_map] at *
  · obtain ⟨u₁, hu₁, heq⟩ := List.mem_map.mp hu₂; exact Or.inl (by simpa [← heq] using hu₁)
  · obtain ⟨u₁, hu₁, heq⟩ := List.mem_map.mp hu₃; exact Or.inr (by simpa [← heq] using hu₁)

/-- Graph isomorphisms preserve `δ`-Rips hyperbolicity with the exact same constant `δ`. -/
theorem Iso.isRipsHyperbolicWith_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {δ : ℕ} : G.IsRipsHyperbolicWith δ ↔ H.IsRipsHyperbolicWith δ :=
  ⟨isRipsHyperbolicWith_of_iso e, isRipsHyperbolicWith_of_iso e.symm⟩

/-- Graph isomorphisms preserve qualitative Rips hyperbolicity. -/
theorem Iso.isRipsHyperbolic_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : G.IsRipsHyperbolic ↔ H.IsRipsHyperbolic :=
  exists_congr fun _ ↦ e.isRipsHyperbolicWith_iff

private lemma dist_add_dist_eq_of_mem_support_isGeodesic {V : Type*} {G : SimpleGraph V}
    {x y : V} {p : G.Walk x y} (hp : p.IsGeodesic) {w : V} (hw : w ∈ p.support) :
    G.dist x w + G.dist w y = G.dist x y := by
  obtain ⟨i, hi_lt, rfl⟩ := List.mem_iff_getElem.mp hw
  have hi_le : i ≤ p.length := by rw [Walk.length_support] at hi_lt; omega
  rw [← p.getVert_eq_support_getElem hi_le]
  have h₁ := hp.dist_getVert (Nat.zero_le i) hi_le
  have h₂ := hp.dist_getVert hi_le le_rfl
  simp only [Walk.getVert_zero, Walk.getVert_length, Nat.sub_zero] at h₁ h₂
  have hlen : p.length = G.dist x y := hp; omega

private lemma dist_geodesicWalk_getVert_le_two_mul {V : Type*} {G : SimpleGraph V} {δ : ℕ}
    (h : G.IsRipsHyperbolicWith δ) (o x y : V) {t : ℕ}
    (ht : 2 * t + 2 * δ + 1 + G.dist x y ≤ G.dist o x + G.dist o y) :
    G.dist ((h.connected.geodesicWalk o x).getVert t)
      ((h.connected.geodesicWalk o y).getVert t) ≤ 2 * δ := by
  set γx := h.connected.geodesicWalk o x; set γy := h.connected.geodesicWalk o y
  have hlen_x : γx.length = G.dist o x := h.connected.geodesicWalk_length o x
  have hlen_y : γy.length = G.dist o y := h.connected.geodesicWalk_length o y
  have htx : t ≤ γx.length := by have := h.connected.dist_triangle (u := o) (v := x) (w := y); omega
  have hty : t ≤ γy.length := by
    have htri := h.connected.dist_triangle (u := o) (v := y) (w := x)
    rw [SimpleGraph.dist_comm (u := y) (v := x)] at htri; omega
  set p₀ := γx.getVert t
  have hd_ox : G.dist o p₀ = t := by
    simpa using (h.connected.isGeodesic_geodesicWalk o x).dist_getVert (Nat.zero_le t) htx
  have hd_px : G.dist p₀ x = G.dist o x - t := by
    have h1 := (h.connected.isGeodesic_geodesicWalk o x).dist_getVert htx le_rfl
    rwa [Walk.getVert_length, hlen_x] at h1
  obtain ⟨u, hu, hdu⟩ := h.2 (h.connected.isGeodesic_geodesicWalk o x)
    (h.connected.isGeodesic_geodesicWalk o y) (h.connected.isGeodesic_geodesicWalk y x)
    p₀ (γx.getVert_mem_support t)
  rcases hu with huy | huxy
  · change u ∈ γy.support at huy
    obtain ⟨r, hr_lt, rfl⟩ := List.mem_iff_getElem.mp huy
    have hr_le : r ≤ γy.length := by have := Walk.length_support γy; omega
    rw [← γy.getVert_eq_support_getElem hr_le] at hdu
    have hd_or : G.dist o (γy.getVert r) = r := by
      simpa using (h.connected.isGeodesic_geodesicWalk o y).dist_getVert (Nat.zero_le r) hr_le
    have htri₁ : G.dist o (γy.getVert r) ≤ G.dist o p₀ + G.dist p₀ (γy.getVert r) :=
      h.connected.dist_triangle
    have htri₂ : G.dist o p₀ ≤ G.dist o (γy.getVert r) + G.dist p₀ (γy.getVert r) := by
      simpa [SimpleGraph.dist_comm (u := γy.getVert r) (v := p₀)] using
        h.connected.dist_triangle (u := o) (v := γy.getVert r) (w := p₀)
    have hrt : G.dist (γy.getVert r) (γy.getVert t) ≤ δ := by
      rcases le_total r t with hle | hle
      · have : G.dist (γy.getVert r) (γy.getVert t) = t - r :=
          (h.connected.isGeodesic_geodesicWalk o y).dist_getVert hle hty
        omega
      · have hd : G.dist (γy.getVert t) (γy.getVert r) = r - t :=
          (h.connected.isGeodesic_geodesicWalk o y).dist_getVert hle hr_le
        rw [SimpleGraph.dist_comm] at hd; omega
    have htri₃ : G.dist p₀ (γy.getVert t) ≤
        G.dist p₀ (γy.getVert r) + G.dist (γy.getVert r) (γy.getVert t) :=
      h.connected.dist_triangle
    change G.dist p₀ (γy.getVert t) ≤ 2 * δ; omega
  · have hsum := dist_add_dist_eq_of_mem_support_isGeodesic
      (h.connected.isGeodesic_geodesicWalk y x) huxy
    rw [SimpleGraph.dist_comm (u := y) (v := x), SimpleGraph.dist_comm (u := y) (v := u)] at hsum
    have := h.connected.dist_triangle (u := p₀) (v := u) (w := x)
    have := h.connected.dist_triangle (u := o) (v := p₀) (w := y)
    have := h.connected.dist_triangle (u := p₀) (v := u) (w := y); omega

/-- Every `δ`-Rips hyperbolic simple graph is `(3 * δ + 1)`-Gromov hyperbolic with respect to its
shortest-walk metric. -/
theorem IsRipsHyperbolicWith.isGromovHyperbolicWith {V : Type*} {G : SimpleGraph V} {δ : ℕ}
    (h : G.IsRipsHyperbolicWith δ) :
    @Metric.IsGromovHyperbolicWith (3 * δ + 1) V h.connected.metricSpace.toPseudoMetricSpace := by
  let _ : MetricSpace V := h.connected.metricSpace
  refine Metric.isGromovHyperbolicWith_iff.mpr ⟨by positivity, fun o x y z ↦ ?_⟩
  set M := min (Metric.gromovProduct o x y) (Metric.gromovProduct o y z)
  by_cases hM : M ≤ 3 * (δ : ℝ) + 1
  · linarith [Metric.gromovProduct_nonneg o x z]
  · push Not at hM
    have htri_xy : G.dist x y ≤ G.dist o x + G.dist o y := by
      simpa [SimpleGraph.dist_comm (u := x) (v := o)] using
        h.connected.dist_triangle (u := x) (v := o) (w := y)
    have htri_yz : G.dist y z ≤ G.dist o y + G.dist o z := by
      simpa [SimpleGraph.dist_comm (u := y) (v := o)] using
        h.connected.dist_triangle (u := y) (v := o) (w := z)
    set K : ℕ := min (G.dist o x + G.dist o y - G.dist x y)
      (G.dist o y + G.dist o z - G.dist y z)
    have hK_eq : (K : ℝ) = 2 * M := by
      have hc₁ : ((G.dist o x + G.dist o y - G.dist x y : ℕ) : ℝ) =
          2 * Metric.gromovProduct o x y := by
        rw [Nat.cast_sub htri_xy, Nat.cast_add, Metric.gromovProduct_eq,
          Connected.metricSpace_dist_eq, Connected.metricSpace_dist_eq,
          Connected.metricSpace_dist_eq]; ring
      have hc₂ : ((G.dist o y + G.dist o z - G.dist y z : ℕ) : ℝ) =
          2 * Metric.gromovProduct o y z := by
        rw [Nat.cast_sub htri_yz, Nat.cast_add, Metric.gromovProduct_eq,
          Connected.metricSpace_dist_eq, Connected.metricSpace_dist_eq,
          Connected.metricSpace_dist_eq]; ring
      rw [Nat.cast_min, hc₁, hc₂, mul_min_of_nonneg _ _ zero_le_two]
    have hK_ge : 6 * δ + 3 ≤ K := by
      have hnat : 6 * δ + 2 < K := by exact_mod_cast (show (6 * δ + 2 : ℝ) < K by linarith)
      omega
    set t : ℕ := (K - 1) / 2 - δ
    have hd₁ := dist_geodesicWalk_getVert_le_two_mul h o x y (t := t)
      (by have := Nat.min_le_left (G.dist o x + G.dist o y - G.dist x y)
            (G.dist o y + G.dist o z - G.dist y z); omega)
    have hd₂ := dist_geodesicWalk_getVert_le_two_mul h o y z (t := t)
      (by have := Nat.min_le_right (G.dist o x + G.dist o y - G.dist x y)
            (G.dist o y + G.dist o z - G.dist y z); omega)
    set px := (h.connected.geodesicWalk o x).getVert t
    set pz := (h.connected.geodesicWalk o z).getVert t
    have hdpz : G.dist px pz ≤ 4 * δ := by
      have := h.connected.dist_triangle
        (u := px) (v := (h.connected.geodesicWalk o y).getVert t) (w := pz); omega
    have htx : t ≤ G.dist o x := by
      have := Nat.min_le_left (G.dist o x + G.dist o y - G.dist x y)
        (G.dist o y + G.dist o z - G.dist y z)
      have := h.connected.dist_triangle (u := o) (v := x) (w := y); omega
    have htz : t ≤ G.dist o z := by
      have := Nat.min_le_right (G.dist o x + G.dist o y - G.dist x y)
        (G.dist o y + G.dist o z - G.dist y z)
      have htri := h.connected.dist_triangle (u := o) (v := z) (w := y)
      rw [SimpleGraph.dist_comm (u := z) (v := y)] at htri; omega
    have hd_xp : G.dist x px = G.dist o x - t := by
      rw [SimpleGraph.dist_comm]
      have hlen : t ≤ (h.connected.geodesicWalk o x).length := by
        rwa [h.connected.geodesicWalk_length]
      have h1 := (h.connected.isGeodesic_geodesicWalk o x).dist_getVert hlen le_rfl
      rwa [Walk.getVert_length, h.connected.geodesicWalk_length] at h1
    have hd_pz : G.dist pz z = G.dist o z - t := by
      have hlen : t ≤ (h.connected.geodesicWalk o z).length := by
        rwa [h.connected.geodesicWalk_length]
      have h1 := (h.connected.isGeodesic_geodesicWalk o z).dist_getVert hlen le_rfl
      rwa [Walk.getVert_length, h.connected.geodesicWalk_length] at h1
    have := h.connected.dist_triangle (u := x) (v := px) (w := z)
    have := h.connected.dist_triangle (u := px) (v := pz) (w := z)
    have hxz_real : (G.dist x z : ℝ) + (K : ℝ) ≤
        (G.dist o x : ℝ) + (G.dist o z : ℝ) + (6 * (δ : ℝ) + 2) := by exact_mod_cast (by omega)
    have hgp_xz : Metric.gromovProduct o x z =
        ((G.dist o x : ℝ) + (G.dist o z : ℝ) - (G.dist x z : ℝ)) / 2 :=
      Metric.gromovProduct_eq o x z
    linarith

private lemma exists_mem_support_dist_le_of_gromovProduct_le {V : Type*} {G : SimpleGraph V}
    (hconn : G.Connected) {δ : ℝ}
    (hGrom : @Metric.IsGromovHyperbolicWith δ V hconn.metricSpace.toPseudoMetricSpace)
    {a b : V} {q : G.Walk a b} (hq : q.IsGeodesic) (w : V)
    (hgp : @Metric.gromovProduct V hconn.metricSpace.toPseudoMetricSpace w a b ≤ δ) :
    ∃ u ∈ q.support, G.dist w u ≤ ⌊4 * δ⌋₊ := by
  let _ : MetricSpace V := hconn.metricSpace
  have hδ0 : 0 ≤ δ := hGrom.nonneg
  have hgp_ab : Metric.gromovProduct w a b =
      ((G.dist w a : ℝ) + (G.dist w b : ℝ) - (G.dist a b : ℝ)) / 2 :=
    Metric.gromovProduct_eq w a b
  by_cases hlt : G.dist a b < G.dist w a
  · refine ⟨b, q.end_mem_support, Nat.le_floor ?_⟩
    have : (G.dist a b : ℝ) < (G.dist w a : ℝ) := by exact_mod_cast hlt
    linarith
  · push Not at hlt
    let s : ℕ := G.dist w a
    have hs_len : s ≤ q.length := by rwa [hq]
    let u := q.getVert s
    refine ⟨u, q.getVert_mem_support s, Nat.le_floor ?_⟩
    have hd_au : G.dist a u = s := by simpa using hq.dist_getVert (Nat.zero_le s) hs_len
    have hd_ub : G.dist u b = G.dist a b - s := by
      have h1 := hq.dist_getVert hs_len le_rfl
      have hlen : q.length = G.dist a b := hq; rwa [Walk.getVert_length, hlen] at h1
    have hgp_aub : Metric.gromovProduct a u b = (s : ℝ) := by
      rw [Metric.gromovProduct_eq, Connected.metricSpace_dist_eq, Connected.metricSpace_dist_eq,
        Connected.metricSpace_dist_eq, hd_au, hd_ub, Nat.cast_sub hlt]; ring
    have hgp_awb : (s : ℝ) - δ ≤ Metric.gromovProduct a w b := by
      have heq := Metric.gromovProduct_eq a w b
      rw [Connected.metricSpace_dist_eq, Connected.metricSpace_dist_eq,
        Connected.metricSpace_dist_eq,
        show G.dist a w = s from SimpleGraph.dist_comm (u := a) (v := w)] at heq; linarith
    have hstep := hGrom.le_gromovProduct a w b u
    have hmin : (s : ℝ) - δ ≤ min (Metric.gromovProduct a w b) (Metric.gromovProduct a b u) := by
      rw [Metric.gromovProduct_comm a b u, hgp_aub]; exact le_min hgp_awb (by linarith)
    have hgp_awu := Metric.gromovProduct_eq a w u
    rw [Connected.metricSpace_dist_eq, Connected.metricSpace_dist_eq,
      Connected.metricSpace_dist_eq,
      show G.dist a w = s from SimpleGraph.dist_comm (u := a) (v := w), hd_au] at hgp_awu
    linarith

/-- Conversely, every connected simple graph whose shortest-walk metric is `δ`-Gromov hyperbolic
is `⌊4 * δ⌋₊`-Rips hyperbolic. -/
theorem Connected.isRipsHyperbolicWith_of_isGromovHyperbolicWith {V : Type*} {G : SimpleGraph V}
    (hconn : G.Connected) {δ : ℝ}
    (h : @Metric.IsGromovHyperbolicWith δ V hconn.metricSpace.toPseudoMetricSpace) :
    G.IsRipsHyperbolicWith ⌊4 * δ⌋₊ := by
  let _ : MetricSpace V := hconn.metricSpace
  refine ⟨hconn, fun x y z p₁ p₂ p₃ hp₁ hp₂ hp₃ w hw ↦ ?_⟩
  have hsum := dist_add_dist_eq_of_mem_support_isGeodesic hp₁ hw
  have hgp_wxy : Metric.gromovProduct w x y = 0 := by
    have heq := Metric.gromovProduct_eq w x y
    rw [Connected.metricSpace_dist_eq, Connected.metricSpace_dist_eq,
      Connected.metricSpace_dist_eq, SimpleGraph.dist_comm (u := w) (v := x)] at heq
    have : (G.dist x w : ℝ) + (G.dist w y : ℝ) = (G.dist x y : ℝ) := by exact_mod_cast hsum
    linarith
  have hmin := h.le_gromovProduct w x z y
  rw [hgp_wxy, sub_le_iff_le_add, zero_add, min_le_iff] at hmin
  rcases hmin with hxz | hzy
  · obtain ⟨u, hu, hdu⟩ := exists_mem_support_dist_le_of_gromovProduct_le hconn h hp₂ w hxz
    exact ⟨u, Or.inl hu, hdu⟩
  · rw [Metric.gromovProduct_comm w z y] at hzy
    obtain ⟨u, hu, hdu⟩ :=
      exists_mem_support_dist_le_of_gromovProduct_le hconn h hp₃.reverse w hzy
    rw [Walk.support_reverse, List.mem_reverse] at hu; exact ⟨u, Or.inr hu, hdu⟩

/-- Exact equivalence between combinatorial Rips hyperbolicity and Gromov hyperbolicity of the
shortest-walk vertex metric space of a connected simple graph. -/
theorem Connected.isRipsHyperbolic_iff_isGromovHyperbolic {V : Type*} {G : SimpleGraph V}
    (hconn : G.Connected) :
    G.IsRipsHyperbolic ↔
      @Metric.IsGromovHyperbolic V hconn.metricSpace.toPseudoMetricSpace := by
  let _ : MetricSpace V := hconn.metricSpace
  refine ⟨fun ⟨δ, hδ⟩ ↦ hδ.isGromovHyperbolicWith.isGromovHyperbolic, fun hGrom ↦ ?_⟩
  obtain ⟨δ, hδ⟩ := (Metric.isGromovHyperbolic_iff V).mp hGrom
  exact (hconn.isRipsHyperbolicWith_of_isGromovHyperbolicWith hδ).isRipsHyperbolic

/-- Positive `[Nontrivial]` witness for `SimpleGraph.IsRipsHyperbolicWith` and
`SimpleGraph.IsRipsHyperbolic`: the integer line tree is `0`-Rips hyperbolic. -/
theorem isRipsHyperbolicWith_zero_addCayley_int_singleton_one :
    (addCayley {(1 : ℤ)}).IsRipsHyperbolicWith 0 := by
  refine ⟨isTree_addCayley_int_singleton_one.connected, fun x y z p₁ p₂ p₃ hp₁ _ _ w hw ↦ ?_⟩
  have hp₁_eq : p₁ = (p₂.append p₃).toPath.val := congrArg Subtype.val
    ((isTree_addCayley_int_singleton_one.isAcyclic.subsingleton_path x y).elim
      ⟨p₁, hp₁.isPath⟩ (p₂.append p₃).toPath)
  have hw_app := Walk.support_toPath_subset_support _ (hp₁_eq ▸ hw)
  rw [Walk.support_append] at hw_app
  rcases List.mem_append.mp hw_app with hw₂ | hw₃
  · exact ⟨w, Or.inl hw₂, by simp⟩
  · exact ⟨w, Or.inr (List.tail_subset _ hw₃), by simp⟩

/-- The integer line Cayley graph `SimpleGraph.addCayley {(1 : ℤ)}` is Rips hyperbolic. -/
theorem isRipsHyperbolic_addCayley_int_singleton_one :
    (addCayley {(1 : ℤ)}).IsRipsHyperbolic :=
  isRipsHyperbolicWith_zero_addCayley_int_singleton_one.isRipsHyperbolic

end RipsHyperbolic

end SimpleGraph
