module

public import PaperLib.Combinatorics.SimpleGraph.PendantPruning
public import PaperLib.Combinatorics.VertexSpan.BridgeMetric
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Diam

import PaperLib.Combinatorics.SimpleGraph.BoxProductMetric
import PaperLib.Combinatorics.SimpleGraph.TreeCenter
import PaperLib.Combinatorics.SimpleGraph.TreeSplitting
import PaperLib.Combinatorics.VertexSpan.Metric
import Mathlib.Tactic.FinCases

/-!
# Jordan's Tree Center Theorem and Diameter–Radius–Layer Structure

This module develops Jordan's classical center theorem and the exact diameter–radius–eccentricity
and layer structure of finite trees (`SimpleGraph.IsTree`) on `Mathlib`'s `SimpleGraph.center`,
`SimpleGraph.radius`, `SimpleGraph.eccent`, and `SimpleGraph.diam`, building on the core center
dichotomy and eccentricity profiles in `PaperLib.Combinatorics.SimpleGraph.TreeCenter`:

1. **Bridge-branch distance characterizations**: for any edge `T.Adj c₁ c₂` in an arbitrary tree
   `T`, `T.bridgeReachSet c₁ c₂` and `T.bridgeReachSet c₂ c₁` partition `V` and satisfy
   `v ∈ T.bridgeReachSet c₁ c₂ → T.dist v c₂ = T.dist v c₁ + 1` and
   `T.dist v c₁ < T.dist v c₂ ↔ v ∈ T.bridgeReachSet c₁ c₂`.
2. **Pendant endpoints of diametral paths**: in any finite tree of positive diameter, both
   endpoints of every diametral pair `T.dist a b = T.diam` are pendant vertices (`T.IsPendant`).
3. **Even diameter (`T.diam = 2 * k`)**: `T.radius = k`, `T.center` is a unique singleton `{c}`,
   every vertex `v` satisfies `T.eccent v = ↑(k + T.dist c v)` and `T.dist c v ≤ k`, when `0 < k`
   there exist two distinct pendant vertices at distance `k` from `c`, and every distance layer
   `1 ≤ i ≤ k` around `c` contains at least `2` vertices.
4. **Odd diameter (`T.diam = 2 * k + 1`)**: `T.radius = ↑(k + 1)`, `T.center` consists of two
   adjacent vertices `{c₁, c₂}`, every vertex `v` satisfies
   `T.eccent v = ↑(k + 1 + min (T.dist v c₁) (T.dist v c₂))` and
   `min (T.dist v c₁) (T.dist v c₂) ≤ k`, each bridge branch `T.bridgeReachSet c₁ c₂` contains a
   pendant vertex at distance `k` from `c₁`, and every layer `i ≤ k` around `{c₁, c₂}` contains
   at least `2` vertices.
5. **Unified Jordan Tree Center Theorem and concrete examples**: every finite tree has either a
   singleton center (`T.center = {c}`, iff `Even T.diam`) or an adjacent pair center
   (`T.center = {c₁, c₂}` with `T.Adj c₁ c₂`, iff `Odd T.diam`), satisfying
   `T.diam = 2 * T.radius.toNat ∨ T.diam + 1 = 2 * T.radius.toNat`, verified positively on
   `pathGraph 1`, `pathGraph 3`, and `pathGraph 4`, and sharpened negatively on `pathGraph 1`
   (positivity of `T.diam` for pendant endpoints) and `cycleGraph 4` (acyclicity in Jordan's
   theorem).

## Main declarations

- `SimpleGraph.IsTree.dist_right_eq_dist_left_add_one_of_mem_bridgeReachSet`,
  `SimpleGraph.IsTree.dist_lt_iff_mem_bridgeReachSet`,
  `SimpleGraph.IsTree.disjoint_bridgeReachSet_of_adj`,
  `SimpleGraph.IsTree.bridgeReachSet_union_swap`
- `SimpleGraph.IsTree.isPendant_of_dist_eq_diam_left`,
  `SimpleGraph.IsTree.isPendant_of_dist_eq_diam_right`,
  `SimpleGraph.IsTree.exists_pair_ne_isPendant`
- `SimpleGraph.IsTree.radius_eq_of_diam_eq_two_mul`,
  `SimpleGraph.IsTree.toNat_radius_eq_of_diam_eq_two_mul`,
  `SimpleGraph.IsTree.existsUnique_mem_center_of_diam_eq_two_mul`,
  `SimpleGraph.IsTree.center_eq_singleton_of_diam_eq_two_mul`,
  `SimpleGraph.IsTree.eccent_eq_add_dist_of_mem_center_of_diam_eq_two_mul`,
  `SimpleGraph.IsTree.toNat_eccent_eq_add_dist_of_mem_center_of_diam_eq_two_mul`,
  `SimpleGraph.IsTree.dist_le_of_mem_center_of_diam_eq_two_mul`,
  `SimpleGraph.IsTree.exists_pair_ne_isPendant_dist_eq_of_diam_eq_two_mul`,
  `SimpleGraph.IsTree.two_le_ncard_dist_eq_of_diam_eq_two_mul`,
  `SimpleGraph.IsTree.two_le_card_filter_dist_eq_of_diam_eq_two_mul`
- `SimpleGraph.IsTree.radius_eq_of_diam_eq_two_mul_add_one`,
  `SimpleGraph.IsTree.toNat_radius_eq_of_diam_eq_two_mul_add_one`,
  `SimpleGraph.IsTree.exists_adj_center_eq_pair_of_diam_eq_two_mul_add_one`,
  `SimpleGraph.IsTree.adj_of_mem_center_ne_of_diam_eq_two_mul_add_one`,
  `SimpleGraph.IsTree.center_eq_pair_of_mem_center_ne_of_diam_eq_two_mul_add_one`,
  `SimpleGraph.IsTree.eccent_eq_add_min_dist_of_diam_eq_two_mul_add_one`,
  `SimpleGraph.IsTree.toNat_eccent_eq_add_min_dist_of_diam_eq_two_mul_add_one`,
  `SimpleGraph.IsTree.min_dist_le_of_diam_eq_two_mul_add_one`,
  `SimpleGraph.IsTree.exists_isPendant_mem_bridgeReachSet_dist_eq_of_diam_eq_two_mul_add_one`,
  `SimpleGraph.IsTree.two_le_ncard_min_dist_eq_of_diam_eq_two_mul_add_one`,
  `SimpleGraph.IsTree.two_le_card_filter_min_dist_eq_of_diam_eq_two_mul_add_one`
- `SimpleGraph.IsTree.center_eq_singleton_or_pair_adj`,
  `SimpleGraph.IsTree.ncard_center_eq_one_iff_even_diam`,
  `SimpleGraph.IsTree.ncard_center_eq_two_iff_odd_diam`,
  `SimpleGraph.IsTree.diam_eq_two_mul_toNat_radius_or_sub_one`
- `SimpleGraph.pathGraph_one_diam_radius_center`,
  `SimpleGraph.pathGraph_three_diam_radius_center`,
  `SimpleGraph.pathGraph_four_diam_radius_center`,
  `SimpleGraph.not_isPendant_pathGraph_one_zero`,
  `SimpleGraph.center_cycleGraph_four_ncard`

## References

* Alvaro Carbonero, Dylan Obata, *The Inter-magic Spectra of Trees*, arXiv:2202.09477 (2022)
  (source licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

/-! ### 1. Bridge-Branch Distance Characterizations -/

section BridgeBranchMetric

variable {V : Type*} {T : SimpleGraph V}

private lemma dist_getVert_le_sub (hT : T.IsTree) {u v : V} (p : T.Walk u v) {a b : ℕ}
    (hab : a ≤ b) (hb : b ≤ p.length) :
    T.dist (p.getVert a) (p.getVert b) ≤ b - a := by
  induction b with
  | zero =>
    have ha : a = 0 := by omega
    subst ha
    simp
  | succ b ih =>
    by_cases hba : a = b + 1
    · subst hba
      simp
    · have hab' : a ≤ b := by omega
      have h1 := ih hab' (by omega)
      have h2 : T.dist (p.getVert b) (p.getVert (b + 1)) = 1 :=
        dist_eq_one_iff_adj.mpr (p.adj_getVert_succ (by omega))
      have htri : T.dist (p.getVert a) (p.getVert (b + 1)) ≤
          T.dist (p.getVert a) (p.getVert b) + T.dist (p.getVert b) (p.getVert (b + 1)) :=
        hT.connected.dist_triangle
      omega

private lemma dist_uniquePath_getVert_left (hT : T.IsTree) {u v : V} {i : ℕ}
    (hi : i ≤ T.dist u v) :
    T.dist u ((hT.uniquePath u v).getVert i) = i := by
  let p := hT.uniquePath u v
  have hlen : p.length = T.dist u v := hT.uniquePath_length_eq_dist u v
  have h1 : T.dist u (p.getVert i) ≤ i := by
    simpa using dist_getVert_le_sub hT p (Nat.zero_le i) (hlen ▸ hi)
  have h2 : T.dist (p.getVert i) v ≤ p.length - i := by
    simpa [Walk.getVert_length] using dist_getVert_le_sub hT p (hlen ▸ hi) le_rfl
  have htri : T.dist u v ≤ T.dist u (p.getVert i) + T.dist (p.getVert i) v :=
    hT.connected.dist_triangle
  change T.dist u (p.getVert i) = i
  omega

/-- For an edge `T.Adj c₁ c₂` in a tree, any vertex in `T.bridgeReachSet c₁ c₂` is one step
further from `c₂` than from `c₁`. -/
theorem IsTree.dist_right_eq_dist_left_add_one_of_mem_bridgeReachSet (hT : T.IsTree)
    {c₁ c₂ v : V} (hadj : T.Adj c₁ c₂) (hv : v ∈ T.bridgeReachSet c₁ c₂) :
    T.dist v c₂ = T.dist v c₁ + 1 := by
  have hbr := hT.isBridge_of_adj hadj
  have h := hbr.dist_eq_add_one_add_of_adj hadj hv (T.self_mem_bridgeReachSet c₂ c₁)
  simpa using h

/-- For an edge `T.Adj c₁ c₂` in a tree, `v` belongs to `T.bridgeReachSet c₁ c₂` iff `v` is
strictly closer to `c₁` than to `c₂`. -/
theorem IsTree.dist_lt_iff_mem_bridgeReachSet (hT : T.IsTree) {c₁ c₂ v : V}
    (hadj : T.Adj c₁ c₂) :
    T.dist v c₁ < T.dist v c₂ ↔ v ∈ T.bridgeReachSet c₁ c₂ := by
  constructor
  · intro hlt
    rcases hT.connected.preconnected.mem_bridgeReachSet_or_swap c₁ c₂ v with h1 | h2
    · exact h1
    · have heq := hT.dist_right_eq_dist_left_add_one_of_mem_bridgeReachSet hadj.symm h2
      omega
  · intro hv
    have heq := hT.dist_right_eq_dist_left_add_one_of_mem_bridgeReachSet hadj hv
    omega

/-- For an edge `T.Adj c₁ c₂` in a tree, the two bridge branches `T.bridgeReachSet c₁ c₂` and
`T.bridgeReachSet c₂ c₁` are disjoint. -/
theorem IsTree.disjoint_bridgeReachSet_of_adj (hT : T.IsTree) {c₁ c₂ : V}
    (hadj : T.Adj c₁ c₂) :
    Disjoint (T.bridgeReachSet c₁ c₂) (T.bridgeReachSet c₂ c₁) :=
  (hT.isBridge_of_adj hadj).disjoint_bridgeReachSet

/-- In a tree, the union of `T.bridgeReachSet c₁ c₂` and `T.bridgeReachSet c₂ c₁` covers all
vertices. -/
theorem IsTree.bridgeReachSet_union_swap (hT : T.IsTree) (c₁ c₂ : V) :
    T.bridgeReachSet c₁ c₂ ∪ T.bridgeReachSet c₂ c₁ = Set.univ :=
  hT.connected.preconnected.bridgeReachSet_union_swap c₁ c₂

end BridgeBranchMetric

/-! ### 2. Pendant Endpoints of Diametral Paths -/

section DiametralPendants

variable {V : Type*} {T : SimpleGraph V}

/-- In a finite tree of positive diameter, the left endpoint of any diametral pair
`T.dist a b = T.diam` is a pendant vertex (`T.degree a = 1`). -/
theorem IsTree.isPendant_of_dist_eq_diam_left [Fintype V] [DecidableRel T.Adj]
    (hT : T.IsTree) {a b : V} (hd : 0 < T.diam) (hab : T.dist a b = T.diam) :
    T.IsPendant a := by
  have hne : a ≠ b := by
    rintro rfl
    rw [dist_self] at hab
    omega
  let p := hT.uniquePath a b
  let u := p.snd
  have hau : T.Adj a u := p.adj_snd (Walk.not_nil_of_ne hne)
  have hu_supp : u ∈ p.support := p.getVert_mem_support 1
  have hadd : T.dist a u + T.dist u b = T.dist a b :=
    hT.dist_add_dist_eq_of_mem_uniquePath_support hu_supp
  have hau_dist : T.dist a u = 1 := dist_eq_one_iff_adj.mpr hau
  have hb_br : b ∈ T.bridgeReachSet u a := by
    rw [hT.bridgeReachSet_eq_sector hau, IsTree.mem_sector_iff, IsTree.isAncestor_def]
    exact hu_supp
  have hnbr : T.neighborFinset a = {u} := by
    ext w
    rw [mem_neighborFinset, Finset.mem_singleton]
    refine ⟨fun haw ↦ by_contra fun hwu ↦ ?_, fun hwu ↦ hwu ▸ hau⟩
    have hwb := hT.dist_eq_add_two_add_of_mem_bridgeReachSet_neighbor haw hau hwu
      (T.self_mem_bridgeReachSet w a) hb_br
    rw [dist_self, zero_add] at hwb
    have hle : T.dist w b ≤ T.diam := dist_le_diam hT.connected.ediam_ne_top
    omega
  rw [isPendant_iff, ← card_neighborFinset_eq_degree, hnbr, Finset.card_singleton]

/-- In a finite tree of positive diameter, the right endpoint of any diametral pair
`T.dist a b = T.diam` is a pendant vertex (`T.degree b = 1`). -/
theorem IsTree.isPendant_of_dist_eq_diam_right [Fintype V] [DecidableRel T.Adj]
    (hT : T.IsTree) {a b : V} (hd : 0 < T.diam) (hab : T.dist a b = T.diam) :
    T.IsPendant b :=
  hT.isPendant_of_dist_eq_diam_left hd (dist_comm.trans hab)

/-- Every nontrivial finite tree possesses at least two distinct pendant vertices. -/
theorem IsTree.exists_pair_ne_isPendant [Fintype V] [DecidableRel T.Adj] [Nontrivial V]
    (hT : T.IsTree) :
    ∃ a b : V, a ≠ b ∧ T.IsPendant a ∧ T.IsPendant b := by
  have hd : 0 < T.diam :=
    Nat.pos_of_ne_zero (connected_iff_diam_ne_zero.mp hT.connected)
  obtain ⟨a, b, hab⟩ := T.exists_dist_eq_diam
  have hne : a ≠ b := by
    rintro rfl
    rw [dist_self] at hab
    omega
  exact ⟨a, b, hne, hT.isPendant_of_dist_eq_diam_left hd hab,
    hT.isPendant_of_dist_eq_diam_right hd hab⟩

end DiametralPendants

/-! ### 3. Even-Diameter Tree Centers and Layer Structure -/

section EvenDiameter

variable {V : Type*} {T : SimpleGraph V}

private lemma diam_eq_two_mul_and_endpoints_of_center_eq_singleton [Finite V]
    (hT : T.IsTree) {c : V} (hc : T.center = {c}) :
    T.diam = 2 * T.radius.toNat ∧
      ∃ a b : V, T.dist a b = T.diam ∧ T.dist c a = T.radius.toNat ∧
        T.dist c b = T.radius.toNat := by
  have : Nonempty V := hT.connected.nonempty
  let r : ℕ := T.radius.toNat
  have hc_mem : c ∈ T.center := by simp [hc]
  have hcr : (T.eccent c).toNat = r := congrArg ENat.toNat hc_mem
  have hc_le : ∀ w : V, T.dist c w ≤ r := fun w ↦ hcr ▸ hT.connected.dist_le_toNat_eccent c w
  obtain ⟨u, v, huv⟩ := T.exists_dist_eq_diam
  have hdiam_le : T.diam ≤ 2 * r := by
    have htri : T.dist u v ≤ T.dist u c + T.dist c v := hT.connected.dist_triangle
    have huc : T.dist u c = T.dist c u := dist_comm
    have hcu := hc_le u
    have hcv := hc_le v
    omega
  rcases Nat.eq_zero_or_pos r with hr0 | hr_pos
  · have hdiam0 : T.diam = 0 := by omega
    exact ⟨by change T.diam = 2 * r; omega, c, c, by simp [hdiam0], by simp [r, hr0],
      by simp [r, hr0]⟩
  · obtain ⟨a, hca⟩ := hT.connected.exists_dist_eq_toNat_eccent c
    rw [hcr] at hca
    have hne : c ≠ a := by
      rintro rfl
      rw [dist_self] at hca
      omega
    let p := hT.uniquePath c a
    let u := p.snd
    have hcu : T.Adj c u := p.adj_snd (Walk.not_nil_of_ne hne)
    have hu_supp : u ∈ p.support := p.getVert_mem_support 1
    have hadd : T.dist c u + T.dist u a = T.dist c a :=
      hT.dist_add_dist_eq_of_mem_uniquePath_support hu_supp
    have hcu_dist : T.dist c u = 1 := dist_eq_one_iff_adj.mpr hcu
    have ha_br : a ∈ T.bridgeReachSet u c := by
      rw [hT.bridgeReachSet_eq_sector hcu, IsTree.mem_sector_iff, IsTree.isAncestor_def]
      exact hu_supp
    have hecc_u : (T.eccent u).toNat = r + 1 := by
      rw [hT.toNat_eccent_eq_of_center_eq_singleton hc u, dist_comm, hcu_dist]
    obtain ⟨b, hub⟩ := hT.connected.exists_dist_eq_toNat_eccent u
    rw [hecc_u] at hub
    have hb_br : b ∈ T.bridgeReachSet c u := by
      rcases hT.connected.preconnected.mem_bridgeReachSet_or_swap c u b with hb1 | hb2
      · exact hb1
      · have hbc := hT.dist_right_eq_dist_left_add_one_of_mem_bridgeReachSet hcu.symm hb2
        have hcb_le := hc_le b
        have h1 : T.dist b c = T.dist c b := dist_comm
        have h2 : T.dist b u = T.dist u b := dist_comm
        omega
    have hbu := hT.dist_right_eq_dist_left_add_one_of_mem_bridgeReachSet hcu hb_br
    have hcb : T.dist c b = r := by
      have h1 : T.dist b u = T.dist u b := dist_comm
      have h2 : T.dist b c = T.dist c b := dist_comm
      omega
    have hab : T.dist a b = T.dist a u + 1 + T.dist c b :=
      (hT.isBridge_of_adj hcu.symm).dist_eq_add_one_add_of_adj hcu.symm ha_br hb_br
    have hab_le : T.dist a b ≤ T.diam := dist_le_diam hT.connected.ediam_ne_top
    have hau_comm : T.dist a u = T.dist u a := dist_comm
    have hdiam_eq : T.diam = 2 * r := by omega
    exact ⟨hdiam_eq, a, b, by omega, hca, hcb⟩

private lemma diam_add_one_eq_two_mul_and_endpoints_of_center_eq_pair [Finite V]
    (hT : T.IsTree) {c₁ c₂ : V} (hadj : T.Adj c₁ c₂) (hc : T.center = {c₁, c₂}) :
    T.diam + 1 = 2 * T.radius.toNat ∧
      ∃ a b : V, T.dist a b = T.diam ∧ a ∈ T.bridgeReachSet c₁ c₂ ∧
        b ∈ T.bridgeReachSet c₂ c₁ ∧ T.dist c₁ a = T.radius.toNat - 1 ∧
        T.dist c₂ b = T.radius.toNat - 1 := by
  have : Nonempty V := hT.connected.nonempty
  let r : ℕ := T.radius.toNat
  have hc₁ : c₁ ∈ T.center := by simp [hc]
  have hc₂ : c₂ ∈ T.center := by simp [hc]
  have hr₁ : (T.eccent c₁).toNat = r := congrArg ENat.toNat hc₁
  have hr₂ : (T.eccent c₂).toNat = r := congrArg ENat.toNat hc₂
  have hle₁ : ∀ w : V, T.dist c₁ w ≤ r := fun w ↦ hr₁ ▸ hT.connected.dist_le_toNat_eccent c₁ w
  have hle₂ : ∀ w : V, T.dist c₂ w ≤ r := fun w ↦ hr₂ ▸ hT.connected.dist_le_toNat_eccent c₂ w
  have hr_pos : 1 ≤ r := by
    have h12 : T.dist c₁ c₂ = 1 := dist_eq_one_iff_adj.mpr hadj
    have hle := hle₁ c₂
    omega
  have hside₁ : ∀ w ∈ T.bridgeReachSet c₁ c₂, T.dist w c₁ ≤ r - 1 := by
    intro w hw
    have hstep := hT.dist_right_eq_dist_left_add_one_of_mem_bridgeReachSet hadj hw
    have hle := hle₂ w
    have hcomm : T.dist w c₂ = T.dist c₂ w := dist_comm
    omega
  have hside₂ : ∀ w ∈ T.bridgeReachSet c₂ c₁, T.dist w c₂ ≤ r - 1 := by
    intro w hw
    have hstep := hT.dist_right_eq_dist_left_add_one_of_mem_bridgeReachSet hadj.symm hw
    have hle := hle₁ w
    have hcomm : T.dist w c₁ = T.dist c₁ w := dist_comm
    omega
  obtain ⟨u, v, huv⟩ := T.exists_dist_eq_diam
  have hdiam_le : T.diam + 1 ≤ 2 * r := by
    rcases hT.connected.preconnected.mem_bridgeReachSet_or_swap c₁ c₂ u with hu1 | hu2 <;>
      rcases hT.connected.preconnected.mem_bridgeReachSet_or_swap c₁ c₂ v with hv1 | hv2
    · have hu_le := hside₁ u hu1
      have hv_le := hside₁ v hv1
      have htri : T.dist u v ≤ T.dist u c₁ + T.dist c₁ v := hT.connected.dist_triangle
      have hcomm : T.dist c₁ v = T.dist v c₁ := dist_comm
      omega
    · have hu_le := hside₁ u hu1
      have hv_le := hside₂ v hv2
      have hbridge := (hT.isBridge_of_adj hadj).dist_eq_add_one_add_of_adj hadj hu1 hv2
      have hcomm : T.dist c₂ v = T.dist v c₂ := dist_comm
      omega
    · have hu_le := hside₂ u hu2
      have hv_le := hside₁ v hv1
      have hbridge :=
        (hT.isBridge_of_adj hadj.symm).dist_eq_add_one_add_of_adj hadj.symm hu2 hv1
      have hcomm : T.dist c₁ v = T.dist v c₁ := dist_comm
      omega
    · have hu_le := hside₂ u hu2
      have hv_le := hside₂ v hv2
      have htri : T.dist u v ≤ T.dist u c₂ + T.dist c₂ v := hT.connected.dist_triangle
      have hcomm : T.dist c₂ v = T.dist v c₂ := dist_comm
      omega
  obtain ⟨a, hca⟩ := hT.connected.exists_dist_eq_toNat_eccent c₂
  rw [hr₂] at hca
  have ha_br : a ∈ T.bridgeReachSet c₁ c₂ := by
    rcases hT.connected.preconnected.mem_bridgeReachSet_or_swap c₁ c₂ a with h1 | h2
    · exact h1
    · have ha₁ := hT.dist_right_eq_dist_left_add_one_of_mem_bridgeReachSet hadj.symm h2
      have hle := hle₁ a
      have hcomm1 : T.dist a c₁ = T.dist c₁ a := dist_comm
      have hcomm2 : T.dist a c₂ = T.dist c₂ a := dist_comm
      omega
  have ha_dist : T.dist c₁ a = r - 1 := by
    have ha₂ := hT.dist_right_eq_dist_left_add_one_of_mem_bridgeReachSet hadj ha_br
    have hcomm1 : T.dist a c₁ = T.dist c₁ a := dist_comm
    have hcomm2 : T.dist a c₂ = T.dist c₂ a := dist_comm
    omega
  obtain ⟨b, hcb⟩ := hT.connected.exists_dist_eq_toNat_eccent c₁
  rw [hr₁] at hcb
  have hb_br : b ∈ T.bridgeReachSet c₂ c₁ := by
    rcases hT.connected.preconnected.mem_bridgeReachSet_or_swap c₁ c₂ b with h1 | h2
    · have hb₂ := hT.dist_right_eq_dist_left_add_one_of_mem_bridgeReachSet hadj h1
      have hle := hle₂ b
      have hcomm1 : T.dist b c₁ = T.dist c₁ b := dist_comm
      have hcomm2 : T.dist b c₂ = T.dist c₂ b := dist_comm
      omega
    · exact h2
  have hb_dist : T.dist c₂ b = r - 1 := by
    have hb₁ := hT.dist_right_eq_dist_left_add_one_of_mem_bridgeReachSet hadj.symm hb_br
    have hcomm1 : T.dist b c₁ = T.dist c₁ b := dist_comm
    have hcomm2 : T.dist b c₂ = T.dist c₂ b := dist_comm
    omega
  have hab : T.dist a b = T.dist a c₁ + 1 + T.dist c₂ b :=
    (hT.isBridge_of_adj hadj).dist_eq_add_one_add_of_adj hadj ha_br hb_br
  have hab_le : T.dist a b ≤ T.diam := dist_le_diam hT.connected.ediam_ne_top
  have hcomm_ac : T.dist a c₁ = T.dist c₁ a := dist_comm
  have hdiam_eq : T.diam + 1 = 2 * r := by omega
  exact ⟨hdiam_eq, a, b, by omega, ha_br, hb_br, ha_dist, hb_dist⟩

/-- In a finite tree of even diameter `2 * k`, the extended radius equals `(k : ℕ∞)`. -/
theorem IsTree.radius_eq_of_diam_eq_two_mul [Finite V] (hT : T.IsTree) {k : ℕ}
    (hdiam : T.diam = 2 * k) :
    T.radius = k := by
  rcases hT.exists_center_singleton_or_adj_pair with ⟨c, hc⟩ | ⟨c₁, c₂, hadj, hc⟩
  · have ⟨hd, _⟩ := diam_eq_two_mul_and_endpoints_of_center_eq_singleton hT hc
    rw [← hT.connected.coe_toNat_radius, Nat.cast_inj]
    omega
  · have ⟨hd, _⟩ := diam_add_one_eq_two_mul_and_endpoints_of_center_eq_pair hT hadj hc
    omega

/-- In a finite tree of even diameter `2 * k`, the natural-number radius equals `k`. -/
theorem IsTree.toNat_radius_eq_of_diam_eq_two_mul [Finite V] (hT : T.IsTree) {k : ℕ}
    (hdiam : T.diam = 2 * k) :
    T.radius.toNat = k := by
  rw [hT.radius_eq_of_diam_eq_two_mul hdiam, ENat.toNat_natCast]

/-- Every finite tree of even diameter `2 * k` has a unique center vertex. -/
theorem IsTree.existsUnique_mem_center_of_diam_eq_two_mul [Finite V] (hT : T.IsTree) {k : ℕ}
    (hdiam : T.diam = 2 * k) :
    ∃! c : V, c ∈ T.center := by
  rcases hT.exists_center_singleton_or_adj_pair with ⟨c, hc⟩ | ⟨c₁, c₂, hadj, hc⟩
  · refine ⟨c, by simp [hc], fun v hv ↦ ?_⟩
    simpa [hc] using hv
  · have ⟨hd, _⟩ := diam_add_one_eq_two_mul_and_endpoints_of_center_eq_pair hT hadj hc
    omega

/-- In a finite tree of even diameter `2 * k`, any center vertex `c ∈ T.center` satisfies
`T.center = {c}`. -/
theorem IsTree.center_eq_singleton_of_diam_eq_two_mul [Finite V] (hT : T.IsTree) {k : ℕ}
    (hdiam : T.diam = 2 * k) {c : V} (hc : c ∈ T.center) :
    T.center = {c} := by
  ext v
  have huniq := hT.existsUnique_mem_center_of_diam_eq_two_mul hdiam
  exact ⟨fun hv ↦ huniq.unique hv hc, fun hv ↦ hv ▸ hc⟩

/-- In a finite tree of even diameter `2 * k` with center `c`, every vertex `v` has extended
eccentricity `↑(k + T.dist c v)`. -/
theorem IsTree.eccent_eq_add_dist_of_mem_center_of_diam_eq_two_mul [Finite V] (hT : T.IsTree)
    {k : ℕ} (hdiam : T.diam = 2 * k) {c : V} (hc : c ∈ T.center) (v : V) :
    T.eccent v = ↑(k + T.dist c v) := by
  rw [← hT.connected.coe_toNat_eccent v,
    hT.toNat_eccent_eq_of_center_eq_singleton
      (hT.center_eq_singleton_of_diam_eq_two_mul hdiam hc) v,
    hT.toNat_radius_eq_of_diam_eq_two_mul hdiam, dist_comm]

/-- In a finite tree of even diameter `2 * k` with center `c`, every vertex `v` has
natural-number eccentricity `k + T.dist c v`. -/
theorem IsTree.toNat_eccent_eq_add_dist_of_mem_center_of_diam_eq_two_mul [Finite V]
    (hT : T.IsTree) {k : ℕ} (hdiam : T.diam = 2 * k) {c : V} (hc : c ∈ T.center) (v : V) :
    (T.eccent v).toNat = k + T.dist c v := by
  rw [hT.eccent_eq_add_dist_of_mem_center_of_diam_eq_two_mul hdiam hc v, ENat.toNat_natCast]

/-- In a finite tree of even diameter `2 * k` with center `c`, every vertex lies at distance at
most `k` from `c`. -/
theorem IsTree.dist_le_of_mem_center_of_diam_eq_two_mul [Finite V] (hT : T.IsTree) {k : ℕ}
    (hdiam : T.diam = 2 * k) {c : V} (hc : c ∈ T.center) (v : V) :
    T.dist c v ≤ k := by
  have hle := hT.connected.dist_le_toNat_eccent c v
  rw [hT.toNat_eccent_eq_add_dist_of_mem_center_of_diam_eq_two_mul hdiam hc c, dist_self,
    add_zero] at hle
  exact hle

/-- In a finite tree of positive even diameter `2 * k` (`0 < k`) with center `c`, there exist
two distinct pendant vertices at distance `k` from `c`. -/
theorem IsTree.exists_pair_ne_isPendant_dist_eq_of_diam_eq_two_mul [Fintype V]
    [DecidableRel T.Adj] (hT : T.IsTree) {k : ℕ} (hk : 0 < k) (hdiam : T.diam = 2 * k)
    {c : V} (hc : c ∈ T.center) :
    ∃ a b : V, a ≠ b ∧ T.IsPendant a ∧ T.IsPendant b ∧ T.dist c a = k ∧ T.dist c b = k := by
  obtain ⟨_, a, b, hab, hca, hcb⟩ := diam_eq_two_mul_and_endpoints_of_center_eq_singleton hT
    (hT.center_eq_singleton_of_diam_eq_two_mul hdiam hc)
  have hrad : T.radius.toNat = k := hT.toNat_radius_eq_of_diam_eq_two_mul hdiam
  have hd : 0 < T.diam := by omega
  have hne : a ≠ b := by
    rintro rfl
    rw [dist_self] at hab
    omega
  exact ⟨a, b, hne, hT.isPendant_of_dist_eq_diam_left hd hab,
    hT.isPendant_of_dist_eq_diam_right hd hab, hrad ▸ hca, hrad ▸ hcb⟩

/-- In a finite tree of even diameter `2 * k` with center `c`, every positive distance layer
`1 ≤ i ≤ k` around `c` has at least `2` vertices (set `ncard` form). -/
theorem IsTree.two_le_ncard_dist_eq_of_diam_eq_two_mul [Finite V] (hT : T.IsTree) {k i : ℕ}
    (hi1 : 1 ≤ i) (hik : i ≤ k) (hdiam : T.diam = 2 * k) {c : V} (hc : c ∈ T.center) :
    2 ≤ {v : V | T.dist c v = i}.ncard := by
  obtain ⟨_, a, b, hab, hca, hcb⟩ := diam_eq_two_mul_and_endpoints_of_center_eq_singleton hT
    (hT.center_eq_singleton_of_diam_eq_two_mul hdiam hc)
  have hrad : T.radius.toNat = k := hT.toNat_radius_eq_of_diam_eq_two_mul hdiam
  rw [hrad] at hca hcb
  let u := (hT.uniquePath c a).getVert i
  let w := (hT.uniquePath c b).getVert i
  have hcu : T.dist c u = i := dist_uniquePath_getVert_left hT (by omega)
  have hcw : T.dist c w = i := dist_uniquePath_getVert_left hT (by omega)
  have hua : T.dist u a = k - i := by
    have hadd := hT.dist_add_dist_eq_of_mem_uniquePath_support
      ((hT.uniquePath c a).getVert_mem_support i)
    change T.dist c u + T.dist u a = T.dist c a at hadd
    omega
  have hwb : T.dist w b = k - i := by
    have hadd := hT.dist_add_dist_eq_of_mem_uniquePath_support
      ((hT.uniquePath c b).getVert_mem_support i)
    change T.dist c w + T.dist w b = T.dist c b at hadd
    omega
  have huw : u ≠ w := by
    intro heq
    have htri : T.dist a b ≤ T.dist a u + T.dist u b := hT.connected.dist_triangle
    have hcomm : T.dist a u = T.dist u a := dist_comm
    have hcomm' : T.dist u b = T.dist w b := by rw [heq]
    omega
  have hsub : ({u, w} : Set V) ⊆ {v : V | T.dist c v = i} := by
    intro v hv
    rcases hv with rfl | rfl <;> assumption
  calc
    2 = ({u, w} : Set V).ncard := (Set.ncard_pair huw).symm
    _ ≤ {v : V | T.dist c v = i}.ncard := Set.ncard_le_ncard hsub (Set.toFinite _)

/-- In a finite tree of even diameter `2 * k` with center `c`, every positive distance layer
`1 ≤ i ≤ k` around `c` has at least `2` vertices (`Finset.card` form). -/
theorem IsTree.two_le_card_filter_dist_eq_of_diam_eq_two_mul [Fintype V] (hT : T.IsTree)
    {k i : ℕ} (hi1 : 1 ≤ i) (hik : i ≤ k) (hdiam : T.diam = 2 * k) {c : V}
    (hc : c ∈ T.center) :
    2 ≤ (Finset.univ.filter fun v : V ↦ T.dist c v = i).card := by
  rw [← Set.ncard_coe_finset, Finset.coe_filter]
  simpa using hT.two_le_ncard_dist_eq_of_diam_eq_two_mul hi1 hik hdiam hc

end EvenDiameter

/-! ### 4. Odd-Diameter Tree Centers and Layer Structure -/

section OddDiameter

variable {V : Type*} {T : SimpleGraph V}

/-- In a finite tree of odd diameter `2 * k + 1`, the extended radius equals `↑(k + 1)`. -/
theorem IsTree.radius_eq_of_diam_eq_two_mul_add_one [Finite V] (hT : T.IsTree) {k : ℕ}
    (hdiam : T.diam = 2 * k + 1) :
    T.radius = ↑(k + 1) := by
  rcases hT.exists_center_singleton_or_adj_pair with ⟨c, hc⟩ | ⟨c₁, c₂, hadj, hc⟩
  · have ⟨hd, _⟩ := diam_eq_two_mul_and_endpoints_of_center_eq_singleton hT hc
    omega
  · have ⟨hd, _⟩ := diam_add_one_eq_two_mul_and_endpoints_of_center_eq_pair hT hadj hc
    rw [← hT.connected.coe_toNat_radius, Nat.cast_inj]
    omega

/-- In a finite tree of odd diameter `2 * k + 1`, the natural-number radius equals `k + 1`. -/
theorem IsTree.toNat_radius_eq_of_diam_eq_two_mul_add_one [Finite V] (hT : T.IsTree) {k : ℕ}
    (hdiam : T.diam = 2 * k + 1) :
    T.radius.toNat = k + 1 := by
  rw [hT.radius_eq_of_diam_eq_two_mul_add_one hdiam, ENat.toNat_natCast]

/-- Every finite tree of odd diameter `2 * k + 1` has center `{c₁, c₂}` for a pair of adjacent
vertices `c₁` and `c₂`. -/
theorem IsTree.exists_adj_center_eq_pair_of_diam_eq_two_mul_add_one [Finite V] (hT : T.IsTree)
    {k : ℕ} (hdiam : T.diam = 2 * k + 1) :
    ∃ c₁ c₂ : V, T.Adj c₁ c₂ ∧ T.center = {c₁, c₂} := by
  rcases hT.exists_center_singleton_or_adj_pair with ⟨c, hc⟩ | ⟨c₁, c₂, hadj, hc⟩
  · have ⟨hd, _⟩ := diam_eq_two_mul_and_endpoints_of_center_eq_singleton hT hc
    omega
  · exact ⟨c₁, c₂, hadj, hc⟩

private lemma center_pair_eq_of_mem_ne {c₁ c₂ c₁₀ c₂₀ : V}
    (hcenter : T.center = {c₁₀, c₂₀}) (hc₁ : c₁ ∈ T.center) (hc₂ : c₂ ∈ T.center)
    (hne : c₁ ≠ c₂) :
    (c₁ = c₁₀ ∧ c₂ = c₂₀) ∨ (c₁ = c₂₀ ∧ c₂ = c₁₀) := by
  have h1 : c₁ = c₁₀ ∨ c₁ = c₂₀ := by simpa [hcenter] using hc₁
  have h2 : c₂ = c₁₀ ∨ c₂ = c₂₀ := by simpa [hcenter] using hc₂
  rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
  · exact (hne rfl).elim
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩
  · exact (hne rfl).elim

/-- In a finite tree of odd diameter `2 * k + 1`, any two distinct center vertices `c₁ ≠ c₂` are
adjacent. -/
theorem IsTree.adj_of_mem_center_ne_of_diam_eq_two_mul_add_one [Finite V] (hT : T.IsTree)
    {k : ℕ} (hdiam : T.diam = 2 * k + 1) {c₁ c₂ : V} (hc₁ : c₁ ∈ T.center)
    (hc₂ : c₂ ∈ T.center) (hne : c₁ ≠ c₂) :
    T.Adj c₁ c₂ := by
  obtain ⟨c₁₀, c₂₀, hadj, hcenter⟩ :=
    hT.exists_adj_center_eq_pair_of_diam_eq_two_mul_add_one hdiam
  rcases center_pair_eq_of_mem_ne hcenter hc₁ hc₂ hne with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hadj
  · exact hadj.symm

/-- In a finite tree of odd diameter `2 * k + 1`, any two distinct center vertices `c₁ ≠ c₂`
satisfy `T.center = {c₁, c₂}`. -/
theorem IsTree.center_eq_pair_of_mem_center_ne_of_diam_eq_two_mul_add_one [Finite V]
    (hT : T.IsTree) {k : ℕ} (hdiam : T.diam = 2 * k + 1) {c₁ c₂ : V}
    (hc₁ : c₁ ∈ T.center) (hc₂ : c₂ ∈ T.center) (hne : c₁ ≠ c₂) :
    T.center = {c₁, c₂} := by
  obtain ⟨c₁₀, c₂₀, _, hcenter⟩ :=
    hT.exists_adj_center_eq_pair_of_diam_eq_two_mul_add_one hdiam
  rcases center_pair_eq_of_mem_ne hcenter hc₁ hc₂ hne with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hcenter
  · rw [hcenter, Set.pair_comm]

/-- In a finite tree of odd diameter `2 * k + 1` with distinct center vertices `c₁, c₂`, every
vertex `v` has extended eccentricity `↑(k + 1 + min (T.dist v c₁) (T.dist v c₂))`. -/
theorem IsTree.eccent_eq_add_min_dist_of_diam_eq_two_mul_add_one [Finite V] (hT : T.IsTree)
    {k : ℕ} (hdiam : T.diam = 2 * k + 1) {c₁ c₂ : V} (hc₁ : c₁ ∈ T.center)
    (hc₂ : c₂ ∈ T.center) (hne : c₁ ≠ c₂) (v : V) :
    T.eccent v = ↑(k + 1 + min (T.dist v c₁) (T.dist v c₂)) := by
  rw [← hT.connected.coe_toNat_eccent v,
    hT.toNat_eccent_eq_of_center_eq_pair
      (hT.center_eq_pair_of_mem_center_ne_of_diam_eq_two_mul_add_one hdiam hc₁ hc₂ hne) v,
    hT.toNat_radius_eq_of_diam_eq_two_mul_add_one hdiam]

/-- In a finite tree of odd diameter `2 * k + 1` with distinct center vertices `c₁, c₂`, every
vertex `v` has natural-number eccentricity `k + 1 + min (T.dist v c₁) (T.dist v c₂)`. -/
theorem IsTree.toNat_eccent_eq_add_min_dist_of_diam_eq_two_mul_add_one [Finite V]
    (hT : T.IsTree) {k : ℕ} (hdiam : T.diam = 2 * k + 1) {c₁ c₂ : V} (hc₁ : c₁ ∈ T.center)
    (hc₂ : c₂ ∈ T.center) (hne : c₁ ≠ c₂) (v : V) :
    (T.eccent v).toNat = k + 1 + min (T.dist v c₁) (T.dist v c₂) := by
  rw [hT.eccent_eq_add_min_dist_of_diam_eq_two_mul_add_one hdiam hc₁ hc₂ hne v,
    ENat.toNat_natCast]

/-- In a finite tree of odd diameter `2 * k + 1` with distinct center vertices `c₁, c₂`, every
vertex lies at distance at most `k` from `{c₁, c₂}`. -/
theorem IsTree.min_dist_le_of_diam_eq_two_mul_add_one [Finite V] (hT : T.IsTree) {k : ℕ}
    (hdiam : T.diam = 2 * k + 1) {c₁ c₂ : V} (hc₁ : c₁ ∈ T.center) (hc₂ : c₂ ∈ T.center)
    (hne : c₁ ≠ c₂) (v : V) :
    min (T.dist v c₁) (T.dist v c₂) ≤ k := by
  obtain ⟨w, hw⟩ := hT.connected.exists_dist_eq_toNat_eccent v
  have hle : T.dist v w ≤ T.diam := dist_le_diam hT.connected.ediam_ne_top
  rw [hw, hT.toNat_eccent_eq_add_min_dist_of_diam_eq_two_mul_add_one hdiam hc₁ hc₂ hne v,
    hdiam] at hle
  omega

/-- In a finite tree of odd diameter `2 * k + 1` with distinct center vertices `c₁, c₂`, the
bridge branch `T.bridgeReachSet c₁ c₂` contains a pendant vertex at distance `k` from `c₁`. -/
theorem IsTree.exists_isPendant_mem_bridgeReachSet_dist_eq_of_diam_eq_two_mul_add_one
    [Fintype V] [DecidableRel T.Adj] (hT : T.IsTree) {k : ℕ} (hdiam : T.diam = 2 * k + 1)
    {c₁ c₂ : V} (hc₁ : c₁ ∈ T.center) (hc₂ : c₂ ∈ T.center) (hne : c₁ ≠ c₂) :
    ∃ a ∈ T.bridgeReachSet c₁ c₂, T.IsPendant a ∧ T.dist a c₁ = k := by
  have hadj := hT.adj_of_mem_center_ne_of_diam_eq_two_mul_add_one hdiam hc₁ hc₂ hne
  have hcenter := hT.center_eq_pair_of_mem_center_ne_of_diam_eq_two_mul_add_one hdiam hc₁ hc₂ hne
  obtain ⟨_, a, _, hab, ha_br, _, hc₁a, _⟩ :=
    diam_add_one_eq_two_mul_and_endpoints_of_center_eq_pair hT hadj hcenter
  have hrad : T.radius.toNat = k + 1 := hT.toNat_radius_eq_of_diam_eq_two_mul_add_one hdiam
  have hd : 0 < T.diam := by omega
  exact ⟨a, ha_br, hT.isPendant_of_dist_eq_diam_left hd hab, dist_comm.trans (by omega)⟩

/-- In a finite tree of odd diameter `2 * k + 1` with distinct center vertices `c₁, c₂`, every
distance layer `i ≤ k` around `{c₁, c₂}` has at least `2` vertices (set `ncard` form). -/
theorem IsTree.two_le_ncard_min_dist_eq_of_diam_eq_two_mul_add_one [Finite V] (hT : T.IsTree)
    {k i : ℕ} (hik : i ≤ k) (hdiam : T.diam = 2 * k + 1) {c₁ c₂ : V} (hc₁ : c₁ ∈ T.center)
    (hc₂ : c₂ ∈ T.center) (hne : c₁ ≠ c₂) :
    2 ≤ {v : V | min (T.dist v c₁) (T.dist v c₂) = i}.ncard := by
  have hadj := hT.adj_of_mem_center_ne_of_diam_eq_two_mul_add_one hdiam hc₁ hc₂ hne
  have hcenter := hT.center_eq_pair_of_mem_center_ne_of_diam_eq_two_mul_add_one hdiam hc₁ hc₂ hne
  obtain ⟨_, a, b, _, ha_br, hb_br, hc₁a, hc₂b⟩ :=
    diam_add_one_eq_two_mul_and_endpoints_of_center_eq_pair hT hadj hcenter
  have hrad : T.radius.toNat = k + 1 := hT.toNat_radius_eq_of_diam_eq_two_mul_add_one hdiam
  rw [hrad] at hc₁a hc₂b
  let u := (hT.uniquePath c₁ a).getVert i
  let w := (hT.uniquePath c₂ b).getVert i
  have hu_br : u ∈ T.bridgeReachSet c₁ c₂ :=
    (hT.isBridge_of_adj hadj).mem_bridgeReachSet_of_mem_support_of_isPath
      (hT.uniquePath_isPath c₁ a) (T.self_mem_bridgeReachSet c₁ c₂) ha_br
      ((hT.uniquePath c₁ a).getVert_mem_support i)
  have hw_br : w ∈ T.bridgeReachSet c₂ c₁ :=
    (hT.isBridge_of_adj hadj.symm).mem_bridgeReachSet_of_mem_support_of_isPath
      (hT.uniquePath_isPath c₂ b) (T.self_mem_bridgeReachSet c₂ c₁) hb_br
      ((hT.uniquePath c₂ b).getVert_mem_support i)
  have huw : u ≠ w := fun heq ↦
    Set.disjoint_left.mp (hT.disjoint_bridgeReachSet_of_adj hadj) hu_br (heq ▸ hw_br)
  have hu_min : min (T.dist u c₁) (T.dist u c₂) = i := by
    rw [hT.dist_right_eq_dist_left_add_one_of_mem_bridgeReachSet hadj hu_br]
    have hcu : T.dist c₁ u = i := dist_uniquePath_getVert_left hT (by omega)
    rw [dist_comm] at hcu
    omega
  have hw_min : min (T.dist w c₁) (T.dist w c₂) = i := by
    rw [hT.dist_right_eq_dist_left_add_one_of_mem_bridgeReachSet hadj.symm hw_br]
    have hcw : T.dist c₂ w = i := dist_uniquePath_getVert_left hT (by omega)
    rw [dist_comm] at hcw
    omega
  have hsub : ({u, w} : Set V) ⊆ {v : V | min (T.dist v c₁) (T.dist v c₂) = i} := by
    intro v hv
    rcases hv with rfl | rfl <;> assumption
  calc
    2 = ({u, w} : Set V).ncard := (Set.ncard_pair huw).symm
    _ ≤ {v : V | min (T.dist v c₁) (T.dist v c₂) = i}.ncard :=
        Set.ncard_le_ncard hsub (Set.toFinite _)

/-- In a finite tree of odd diameter `2 * k + 1` with distinct center vertices `c₁, c₂`, every
distance layer `i ≤ k` around `{c₁, c₂}` has at least `2` vertices (`Finset.card` form). -/
theorem IsTree.two_le_card_filter_min_dist_eq_of_diam_eq_two_mul_add_one [Fintype V]
    (hT : T.IsTree) {k i : ℕ} (hik : i ≤ k) (hdiam : T.diam = 2 * k + 1) {c₁ c₂ : V}
    (hc₁ : c₁ ∈ T.center) (hc₂ : c₂ ∈ T.center) (hne : c₁ ≠ c₂) :
    2 ≤ (Finset.univ.filter fun v : V ↦ min (T.dist v c₁) (T.dist v c₂) = i).card := by
  rw [← Set.ncard_coe_finset, Finset.coe_filter]
  simpa using hT.two_le_ncard_min_dist_eq_of_diam_eq_two_mul_add_one hik hdiam hc₁ hc₂ hne

end OddDiameter

/-! ### 5. Unified Jordan Tree Center Theorem -/

section JordanTreeCenter

variable {V : Type*} {T : SimpleGraph V}

/-- **Jordan's Tree Center Theorem**: the center of any finite tree consists either of a single
vertex or of two adjacent vertices. -/
theorem IsTree.center_eq_singleton_or_pair_adj [Finite V] (hT : T.IsTree) :
    (∃ c : V, T.center = {c}) ∨ (∃ c₁ c₂ : V, T.Adj c₁ c₂ ∧ T.center = {c₁, c₂}) :=
  hT.exists_center_singleton_or_adj_pair

/-- A finite tree has a unique center vertex (`T.center.ncard = 1`) if and only if its diameter is
even. -/
theorem IsTree.ncard_center_eq_one_iff_even_diam [Finite V] (hT : T.IsTree) :
    T.center.ncard = 1 ↔ Even T.diam := by
  constructor
  · intro h1
    rcases Nat.even_or_odd T.diam with he | ⟨k, hk⟩
    · exact he
    · obtain ⟨c₁, c₂, hadj, hcenter⟩ :=
        hT.exists_adj_center_eq_pair_of_diam_eq_two_mul_add_one hk
      rw [hcenter, Set.ncard_pair hadj.ne] at h1
      omega
  · rintro ⟨k, hk⟩
    have hdiam : T.diam = 2 * k := by omega
    obtain ⟨c, hc, -⟩ := hT.existsUnique_mem_center_of_diam_eq_two_mul hdiam
    rw [hT.center_eq_singleton_of_diam_eq_two_mul hdiam hc, Set.ncard_singleton]

/-- A finite tree has a two-vertex center (`T.center.ncard = 2`) if and only if its diameter is
odd. -/
theorem IsTree.ncard_center_eq_two_iff_odd_diam [Finite V] (hT : T.IsTree) :
    T.center.ncard = 2 ↔ Odd T.diam := by
  constructor
  · intro h2
    rcases Nat.even_or_odd T.diam with ⟨k, hk⟩ | ho
    · have hdiam : T.diam = 2 * k := by omega
      obtain ⟨c, hc, -⟩ := hT.existsUnique_mem_center_of_diam_eq_two_mul hdiam
      rw [hT.center_eq_singleton_of_diam_eq_two_mul hdiam hc, Set.ncard_singleton] at h2
      omega
    · exact ho
  · rintro ⟨k, hk⟩
    obtain ⟨c₁, c₂, hadj, hcenter⟩ :=
      hT.exists_adj_center_eq_pair_of_diam_eq_two_mul_add_one hk
    rw [hcenter, Set.ncard_pair hadj.ne]

/-- In any finite tree, `T.diam = 2 * T.radius.toNat` (when `Even T.diam`) or
`T.diam + 1 = 2 * T.radius.toNat` (when `Odd T.diam`). -/
theorem IsTree.diam_eq_two_mul_toNat_radius_or_sub_one [Finite V] (hT : T.IsTree) :
    T.diam = 2 * T.radius.toNat ∨ T.diam + 1 = 2 * T.radius.toNat := by
  rcases Nat.even_or_odd T.diam with ⟨k, hk⟩ | ⟨k, hk⟩
  · have hrad := hT.toNat_radius_eq_of_diam_eq_two_mul (by omega : T.diam = 2 * k)
    exact Or.inl (by omega)
  · have hrad := hT.toNat_radius_eq_of_diam_eq_two_mul_add_one hk
    exact Or.inr (by omega)

end JordanTreeCenter

/-! ### 6. Concrete Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Concrete diameter-`0` witness: `pathGraph 1` has diameter `0`, radius `0`, and center
`{0}`. -/
theorem pathGraph_one_diam_radius_center :
    (pathGraph 1).diam = 0 ∧ (pathGraph 1).radius = 0 ∧
      (pathGraph 1).center = ({0} : Set (Fin 1)) := by
  have htree : (pathGraph 1).IsTree := isTree_pathGraph.mpr (by decide)
  have hdiam : (pathGraph 1).diam = 0 := by simp
  have hrad : (pathGraph 1).radius = 0 := htree.radius_eq_of_diam_eq_two_mul (k := 0) hdiam
  have hc0 : (0 : Fin 1) ∈ (pathGraph 1).center := by
    rw [mem_center_iff, hrad, eccent_pathGraph]
    simp
  exact ⟨hdiam, hrad, htree.center_eq_singleton_of_diam_eq_two_mul (k := 0) hdiam hc0⟩

/-- Concrete even-diameter witness: `pathGraph 3` has diameter `2`, radius `1`, and center
`{1}`. -/
theorem pathGraph_three_diam_radius_center :
    (pathGraph 3).diam = 2 ∧ (pathGraph 3).radius = 1 ∧
      (pathGraph 3).center = ({1} : Set (Fin 3)) := by
  have htree : (pathGraph 3).IsTree := isTree_pathGraph.mpr (by decide)
  have hdiam : (pathGraph 3).diam = 2 := by simp
  have hrad : (pathGraph 3).radius = 1 := htree.radius_eq_of_diam_eq_two_mul (k := 1) hdiam
  have hc1 : (1 : Fin 3) ∈ (pathGraph 3).center := by
    rw [mem_center_iff, hrad, eccent_pathGraph]
    simp
  exact ⟨hdiam, hrad, htree.center_eq_singleton_of_diam_eq_two_mul (k := 1) hdiam hc1⟩

/- Concrete pendant and distance-layer witness on `pathGraph 3`: `0` and `2` are pendant vertices
at distance `1` from the unique center `1`, and the distance-`1` layer around `1` has cardinality
`2`. -/
example :
    (pathGraph 3).IsPendant (0 : Fin 3) ∧ (pathGraph 3).IsPendant (2 : Fin 3) ∧
      (pathGraph 3).dist 1 0 = 1 ∧ (pathGraph 3).dist 1 2 = 1 ∧
      ({v : Fin 3 | (pathGraph 3).dist 1 v = 1}).ncard = 2 := by
  have hp0 : (pathGraph 3).IsPendant (0 : Fin 3) := by
    rw [isPendant_iff]; decide
  have hp2 : (pathGraph 3).IsPendant (2 : Fin 3) := by
    rw [isPendant_iff]; decide
  have hd0 : (pathGraph 3).dist 1 0 = 1 := by simp [dist_pathGraph_eq_natDist, Nat.dist]
  have hd2 : (pathGraph 3).dist 1 2 = 1 := by simp [dist_pathGraph_eq_natDist, Nat.dist]
  have hset : ({v : Fin 3 | (pathGraph 3).dist 1 v = 1} : Set (Fin 3)) = {0, 2} := by
    ext v
    fin_cases v <;> simp [dist_pathGraph_eq_natDist, Nat.dist]
  rw [hset, Set.ncard_pair (by decide)]
  exact ⟨hp0, hp2, hd0, hd2, rfl⟩

/-- Concrete odd-diameter witness: `pathGraph 4` has diameter `3`, radius `2`, and adjacent
bicenter `{1, 2}`. -/
theorem pathGraph_four_diam_radius_center :
    (pathGraph 4).diam = 3 ∧ (pathGraph 4).radius = 2 ∧
      (pathGraph 4).center = ({1, 2} : Set (Fin 4)) ∧ (pathGraph 4).Adj 1 2 := by
  have htree : (pathGraph 4).IsTree := isTree_pathGraph.mpr (by decide)
  have hdiam : (pathGraph 4).diam = 3 := by simp
  have hrad : (pathGraph 4).radius = 2 :=
    htree.radius_eq_of_diam_eq_two_mul_add_one (k := 1) hdiam
  have hc1 : (1 : Fin 4) ∈ (pathGraph 4).center := by
    rw [mem_center_iff, hrad, eccent_pathGraph]
    simp
  have hc2 : (2 : Fin 4) ∈ (pathGraph 4).center := by
    rw [mem_center_iff, hrad, eccent_pathGraph]
    simp
  exact ⟨hdiam, hrad,
    htree.center_eq_pair_of_mem_center_ne_of_diam_eq_two_mul_add_one
      (k := 1) hdiam hc1 hc2 (by decide),
    htree.adj_of_mem_center_ne_of_diam_eq_two_mul_add_one (k := 1) hdiam hc1 hc2 (by decide)⟩

/- Concrete bridge-branch and pendant witness on `pathGraph 4`: the central edge `s(1, 2)`
splits `Fin 4` into `bridgeReachSet 1 2 = {0, 1}` and `bridgeReachSet 2 1 = {2, 3}`, with
pendant vertices `0` and `3` at distance `1` from `1` and `2` respectively. -/
example :
    (pathGraph 4).bridgeReachSet 1 2 = ({0, 1} : Set (Fin 4)) ∧
      (pathGraph 4).bridgeReachSet 2 1 = ({2, 3} : Set (Fin 4)) ∧
      (pathGraph 4).IsPendant (0 : Fin 4) ∧ (pathGraph 4).IsPendant (3 : Fin 4) ∧
      (pathGraph 4).dist 0 1 = 1 ∧ (pathGraph 4).dist 3 2 = 1 := by
  have htree : (pathGraph 4).IsTree := isTree_pathGraph.mpr (by decide)
  have hadj : (pathGraph 4).Adj 1 2 := by decide
  have h12 : (pathGraph 4).bridgeReachSet 1 2 = ({0, 1} : Set (Fin 4)) := by
    ext v
    rw [← htree.dist_lt_iff_mem_bridgeReachSet hadj]
    fin_cases v <;> simp [dist_pathGraph_eq_natDist, Nat.dist]
  have h21 : (pathGraph 4).bridgeReachSet 2 1 = ({2, 3} : Set (Fin 4)) := by
    ext v
    rw [← htree.dist_lt_iff_mem_bridgeReachSet hadj.symm]
    fin_cases v <;> simp [dist_pathGraph_eq_natDist, Nat.dist]
  refine ⟨h12, h21, ?_, ?_, ?_, ?_⟩
  · rw [isPendant_iff]; decide
  · rw [isPendant_iff]; decide
  · simp [dist_pathGraph_eq_natDist, Nat.dist]
  · simp [dist_pathGraph_eq_natDist, Nat.dist]

/-- Sharpness witness for `0 < T.diam` in `IsTree.isPendant_of_dist_eq_diam_left`: in
`pathGraph 1`, `(0, 0)` realizes `dist = diam = 0`, yet `0` is not a pendant vertex. -/
theorem not_isPendant_pathGraph_one_zero :
    (pathGraph 1).dist 0 0 = (pathGraph 1).diam ∧ ¬ (pathGraph 1).IsPendant (0 : Fin 1) := by
  refine ⟨by simp, ?_⟩
  rw [isPendant_iff]
  decide

/-- Acyclicity-sharpness witness for Jordan's tree center theorem: `cycleGraph 4` has diameter `2`
yet radius `2` and center `Set.univ` of cardinality `4`. -/
theorem center_cycleGraph_four_ncard :
    (cycleGraph 4).diam = 2 ∧ (cycleGraph 4).radius = 2 ∧
      (cycleGraph 4).center = Set.univ ∧ (cycleGraph 4).center.ncard = 4 := by
  have hrad : (cycleGraph 4).radius = 2 := by
    simpa using radius_cycleGraph (n := 4) (by decide)
  have hecc : ∀ v : Fin 4, (cycleGraph 4).eccent v = 2 := fun v ↦ by
    simpa using eccent_cycleGraph v
  have hcenter : (cycleGraph 4).center = Set.univ := by
    ext v
    simp [mem_center_iff, hecc v, hrad]
  have hdiam : (cycleGraph 4).diam = 2 := by
    have hed : (cycleGraph 4).ediam = 2 :=
      le_antisymm (iSup_le fun v ↦ (hecc v).le) ((hecc 0) ▸ eccent_le_ediam)
    rw [diam, hed]
    rfl
  refine ⟨hdiam, hrad, hcenter, ?_⟩
  rw [hcenter, Set.ncard_univ, Nat.card_fin]

end Witnesses

end SimpleGraph
