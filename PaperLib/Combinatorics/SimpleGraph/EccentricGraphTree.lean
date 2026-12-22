module

public import PaperLib.Combinatorics.SimpleGraph.EccentricGraph
public import PaperLib.Combinatorics.SimpleGraph.OddGirth

import TauCeti.Combinatorics.SimpleGraph.Acyclic
import TauCeti.Combinatorics.SimpleGraph.Bipartite.Basic
import TauCeti.Combinatorics.SimpleGraph.Bipartite.Components
import TauCeti.Combinatorics.SimpleGraph.Bipartite.MooreBound
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Eccentric Graphs of Trees, Monotone Chains, Girth, and Bipartiteness

This module develops the tree, girth, bipartiteness, and sharpness theory for
`SimpleGraph.eccentricGraph`, building on `PaperLib.Combinatorics.SimpleGraph.EccentricGraph`:

1. **Tree peripheral-leaf theorem and connectivity**:
   every vertex eccentric to another vertex in an arbitrary tree is a leaf
   (`IsTree.isLeaf_of_isEccentricTo`), every eccentric target in a bounded-diameter tree is
   peripheral (`IsTree.eccent_eq_ediam_of_isEccentricTo`,
   `IsTree.natEccent_eq_diam_of_isEccentricTo`), every vertex's eccentricity in a finite tree is
   realized by one of the two ends of a diametral pair
   (`IsTree.natEccent_eq_max_dist_of_dist_eq_diam`), and every finite tree has connected eccentric
   graph (`IsTree.connected_eccentricGraph`).
2. **Strictly increasing eccentricity chains**:
   any strictly increasing eccentricity walk of length `k` in a finite connected graph satisfies
   `natEccent c₀ + k ≤ natEccent cₖ ≤ diam ≤ 2 * natEccent c₀` and `k ≤ natEccent c₀`, whereas
   bounded-diameter trees admit no `2`-step strictly increasing eccentricity walk.
3. **Girth `{0, 3, 4}` and bipartiteness dichotomy for trees**:
   every finite tree satisfies `T.eccentricGraph.girth ∈ ({0, 3, 4} : Set ℕ)`, with
   `T.eccentricGraph.girth = 3` and `¬ T.eccentricGraph.IsBipartite` when `Even T.diam`
   (`Nontrivial V`), and `T.eccentricGraph.IsBipartite` and
   `T.eccentricGraph.girth ∈ ({0, 4} : Set ℕ)` when `Odd T.diam` (in particular
   `T.eccentricGraph.IsBipartite ↔ Odd T.diam` on nontrivial finite trees).
4. **Bipartite parity criterion**:
   if `G.IsBipartiteWith A B` and `Odd (G.natEccent v)` for all `v`, then
   `G.eccentricGraph.IsBipartiteWith A B` (and `G.eccentricGraph.IsBipartite`), with a converse on
   nontrivial finite connected graphs.
5. **Concrete non-vacuity and sharpness witnesses**:
   tree girths `0` (`pathGraph 4`), `3` (`pathGraph 5`), and `4` (`doubleStar 2 2`),
   disconnectedness on `cycleGraph 4`, girth `5` on `cycleGraph 5`, non-bipartiteness and
   disconnectedness on `completeBipartiteGraph`, and failure of the box-to-tensor identity on
   `pathGraph 3 □ pathGraph 3`.

## Main declarations

- `SimpleGraph.IsTree.isLeaf_of_isEccentricTo`,
  `SimpleGraph.IsTree.eccent_eq_ediam_of_isEccentricTo`,
  `SimpleGraph.IsTree.natEccent_eq_diam_of_isEccentricTo`,
  `SimpleGraph.IsTree.natEccent_eq_max_dist_of_dist_eq_diam`,
  `SimpleGraph.IsTree.connected_eccentricGraph`
- `SimpleGraph.Connected.natEccent_add_length_le_of_strictMono`,
  `SimpleGraph.Connected.length_le_natEccent_of_strictMono`,
  `SimpleGraph.IsTree.not_strictMono_eccentricGraph_two`
- `SimpleGraph.IsTree.girth_eccentricGraph_eq_three_of_even_diam`,
  `SimpleGraph.IsTree.not_isBipartite_eccentricGraph_of_even_diam`,
  `SimpleGraph.IsTree.isBipartite_eccentricGraph_of_odd_diam`,
  `SimpleGraph.IsTree.girth_eccentricGraph_mem_of_odd_diam`,
  `SimpleGraph.IsTree.isBipartite_eccentricGraph_iff_odd_diam`,
  `SimpleGraph.IsTree.girth_eccentricGraph_mem`
- `SimpleGraph.IsBipartiteWith.eccentricGraph`,
  `SimpleGraph.IsBipartite.eccentricGraph_of_odd_natEccent`,
  `SimpleGraph.Connected.isBipartiteWith_eccentricGraph_iff`
- `SimpleGraph.girth_eccentricGraph_pathGraph_four`,
  `SimpleGraph.girth_eccentricGraph_pathGraph_five`,
  `SimpleGraph.girth_eccentricGraph_doubleStar_two_two`,
  `SimpleGraph.not_connected_eccentricGraph_cycleGraph_four`,
  `SimpleGraph.girth_eccentricGraph_cycleGraph_five`,
  `SimpleGraph.not_connected_not_isBipartite_eccentricGraph_completeBipartite`,
  `SimpleGraph.eccentricGraph_boxProd_pathGraph_three_ne_tensorProd`

## References

* Anita Arora, Rajiv Mishra, *Eccentric graph of trees and their Cartesian products*,
  arXiv:2309.06338 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace SimpleGraph

/-! ### 1. Tree Peripheral-Leaf Theorem and Connectivity -/

section TreePeripheral

variable {V : Type*} {T : SimpleGraph V}

/-- **Peripheral-leaf theorem (leaf part)**: in any (possibly infinite) tree `T`, if `u` is
eccentric to `v`, then `u` is a leaf of `T`. -/
theorem IsTree.isLeaf_of_isEccentricTo (hT : T.IsTree) {u v : V} (h : T.IsEccentricTo u v) :
    T.IsLeaf u := by
  let q : T.Walk u v := hT.uniquePath u v
  have hq_path : q.IsPath := hT.uniquePath_isPath u v
  have hq_len : q.length = T.dist u v := hT.uniquePath_length_eq_dist u v
  have hnil : ¬ q.Nil := Walk.not_nil_of_ne h.ne
  refine ⟨q.snd, q.adj_snd hnil, fun w huw ↦ ?_⟩
  have hmem : w ∈ q.support := by
    by_contra hnotin
    have hpath' : (Walk.cons huw.symm q).IsPath := hq_path.cons hnotin
    have hq'_eq : Walk.cons huw.symm q = hT.uniquePath w v := hT.uniquePath_eq_of_isPath hpath'
    have hdwv : T.dist w v = T.dist u v + 1 := by
      calc T.dist w v = (hT.uniquePath w v).length := (hT.uniquePath_length_eq_dist w v).symm
        _ = (Walk.cons huw.symm q).length := congrArg Walk.length hq'_eq.symm
        _ = T.dist u v + 1 := by rw [Walk.length_cons, hq_len]
    have hle : T.edist w v ≤ T.eccent v := by rw [edist_comm]; exact T.edist_le_eccent
    rw [← (hT.connected w v).coe_dist_eq_edist, hdwv, ← h.edist_eq,
      ← (hT.connected u v).coe_dist_eq_edist, Nat.cast_le] at hle
    omega
  exact hT.isAcyclic.eq_snd_of_adj_start hq_path huw hmem

/-- **Peripheral-leaf theorem (peripheral part)**: in any tree `T` of finite extended diameter,
every vertex `u` eccentric to some vertex `v` is peripheral (`T.eccent u = T.ediam`). -/
theorem IsTree.eccent_eq_ediam_of_isEccentricTo (hT : T.IsTree) (hed : T.ediam ≠ ⊤) {u v : V}
    (h : T.IsEccentricTo u v) : T.eccent u = T.ediam := by
  have : Nonempty V := ⟨u⟩
  have ha : ∀ w, T.dist v w ≤ T.dist v u := fun w ↦ by
    have hle : T.edist v w ≤ T.edist v u :=
      T.edist_le_eccent.trans_eq (by rw [edist_comm, h.edist_eq])
    rwa [← (hT.connected v w).coe_dist_eq_edist, ← (hT.connected v u).coe_dist_eq_edist,
      Nat.cast_le] at hle
  obtain ⟨w, hw⟩ := ENat.exists_eq_iSup_of_lt_top (f := T.edist u)
    (eccent_le_ediam.trans_lt hed.lt_top)
  have hew : T.eccent u = T.edist u w := hw.symm
  have hb : ∀ z, T.dist u z ≤ T.dist u w := fun z ↦ by
    have hle : T.edist u z ≤ T.edist u w := T.edist_le_eccent.trans_eq hew
    rwa [← (hT.connected u z).coe_dist_eq_edist, ← (hT.connected u w).coe_dist_eq_edist,
      Nat.cast_le] at hle
  have h2 := hT.twoSweep_dist_eq_diam_of_ediam_ne_top hed ha hb
  calc T.eccent u = T.edist u w := hew
    _ = (T.dist u w : ℕ∞) := ((hT.connected u w).coe_dist_eq_edist).symm
    _ = (T.diam : ℕ∞) := by rw [h2]
    _ = T.ediam := natCast_diam_eq_ediam_iff.mpr hed

/-- Finite-diameter variant of `IsTree.eccent_eq_ediam_of_isEccentricTo`: in a bounded-diameter
tree `T`, if `T.IsEccentricTo u v` then `T.natEccent u = T.diam`. -/
theorem IsTree.natEccent_eq_diam_of_isEccentricTo (hT : T.IsTree) (hed : T.ediam ≠ ⊤) {u v : V}
    (h : T.IsEccentricTo u v) : T.natEccent u = T.diam := by
  rw [natEccent_def, diam, hT.eccent_eq_ediam_of_isEccentricTo hed h]

/-- In a finite tree `T`, if `T.dist a b = T.diam`, then every vertex `v` has
`T.natEccent v = max (T.dist v a) (T.dist v b)`. -/
theorem IsTree.natEccent_eq_max_dist_of_dist_eq_diam [Finite V] (hT : T.IsTree) {a b : V}
    (hab : T.dist a b = T.diam) (v : V) :
    T.natEccent v = max (T.dist v a) (T.dist v b) := by
  have : Nonempty V := hT.connected.nonempty
  refine le_antisymm ?_ ?_
  · obtain ⟨u, hu⟩ := hT.connected.exists_dist_eq_natEccent v
    have hed : T.ediam ≠ ⊤ := connected_iff_ediam_ne_top.mp hT.connected
    have h4 := hT.dist_add_dist_le_max v u a b
    have hvu : T.dist v u = T.dist u v := dist_comm
    have hub : T.dist u b ≤ T.diam := dist_le_diam hed
    have hua : T.dist u a ≤ T.diam := dist_le_diam hed
    rw [hvu, hu, hab] at h4
    omega
  · exact max_le (hT.connected.dist_le_natEccent v a) (hT.connected.dist_le_natEccent v b)

/-- In a nontrivial finite tree `T` with `T.dist a b = T.diam`, every vertex `v` satisfies
`T.IsEccentricTo a v ∨ T.IsEccentricTo b v`. -/
theorem IsTree.isEccentricTo_or_isEccentricTo_of_dist_eq_diam [Finite V] [Nontrivial V]
    (hT : T.IsTree) {a b : V} (hab : T.dist a b = T.diam) (v : V) :
    T.IsEccentricTo a v ∨ T.IsEccentricTo b v := by
  have hecc := hT.natEccent_eq_max_dist_of_dist_eq_diam hab v
  have h1 : T.dist a v = T.dist v a := dist_comm
  have h2 : T.dist b v = T.dist v b := dist_comm
  rw [hT.connected.isEccentricTo_iff_dist_eq_natEccent,
    hT.connected.isEccentricTo_iff_dist_eq_natEccent, h1, h2]
  rcases le_total (T.dist v a) (T.dist v b) with hle | hle
  · right; exact (max_eq_right hle).symm.trans hecc.symm
  · left; exact (max_eq_left hle).symm.trans hecc.symm

/-- For every finite tree `T`, the eccentric graph `T.eccentricGraph` is connected. -/
theorem IsTree.connected_eccentricGraph [Finite V] (hT : T.IsTree) :
    T.eccentricGraph.Connected := by
  have : Nonempty V := hT.connected.nonempty
  rcases subsingleton_or_nontrivial V with hsub | hnt
  · refine ⟨fun u v ↦ by rw [Subsingleton.elim u v]⟩
  · obtain ⟨a, b, hab⟩ := T.exists_dist_eq_diam
    have hed : T.ediam ≠ ⊤ := connected_iff_ediam_ne_top.mp hT.connected
    have ha_ecc : T.natEccent a = T.diam :=
      le_antisymm (ENat.toNat_le_toNat eccent_le_ediam hed)
        (hab ▸ hT.connected.dist_le_natEccent a b)
    have hba : T.eccentricGraph.Adj b a :=
      (hT.connected.isEccentricTo_iff_dist_eq_natEccent.mpr
        (by rw [dist_comm, hab, ha_ecc])).eccentricGraph_adj_left
    have hreach : ∀ v : V, T.eccentricGraph.Reachable a v := fun v ↦ by
      rcases hT.isEccentricTo_or_isEccentricTo_of_dist_eq_diam hab v with hav | hbv
      · exact hav.eccentricGraph_adj_left.reachable
      · exact hba.symm.reachable.trans hbv.eccentricGraph_adj_left.reachable
    exact ⟨fun u v ↦ (hreach u).symm.trans (hreach v)⟩

end TreePeripheral

/-! ### 2. Strictly Increasing Eccentricity Chains -/

section MonotoneChains

variable {V : Type*} {G T : SimpleGraph V}

/-- Along any walk `c` in `G.eccentricGraph` with strictly increasing natural eccentricities,
`G.natEccent u + c.length ≤ G.natEccent v ≤ G.diam ≤ 2 * G.natEccent u`. -/
theorem Connected.natEccent_add_length_le_of_strictMono [Finite V] {G : SimpleGraph V}
    (hG : G.Connected) {u v : V} (c : G.eccentricGraph.Walk u v)
    (hinc : ∀ i, i < c.length → G.natEccent (c.getVert i) < G.natEccent (c.getVert (i + 1))) :
    G.natEccent u + c.length ≤ G.natEccent v ∧
      G.natEccent v ≤ G.diam ∧ G.diam ≤ 2 * G.natEccent u := by
  have : Nonempty V := hG.nonempty
  have h1 : G.natEccent u + c.length ≤ G.natEccent v := by
    induction c with
    | nil => simp
    | @cons a b d hab c' ih =>
      rw [Walk.length_cons]
      have h0 : G.natEccent a < G.natEccent b := by
        simpa using hinc 0 (by simp)
      have hinc' : ∀ i, i < c'.length →
          G.natEccent (c'.getVert i) < G.natEccent (c'.getVert (i + 1)) := fun i hi ↦ by
        simpa [Walk.getVert_cons] using hinc (i + 1) (Nat.succ_lt_succ hi)
      have hrec := ih hinc'
      omega
  have hed : G.ediam ≠ ⊤ := connected_iff_ediam_ne_top.mp hG
  have h2 : G.natEccent v ≤ G.diam := ENat.toNat_le_toNat eccent_le_ediam hed
  have h3 : G.diam ≤ 2 * G.natEccent u := by
    have hle := G.ediam_le_two_mul_eccent u
    have hne : (2 : ℕ∞) * G.eccent u ≠ ⊤ :=
      WithTop.mul_ne_top (ENat.natCast_ne_top 2) (hG.coe_natEccent u ▸ ENat.natCast_ne_top _)
    have hto := ENat.toNat_le_toNat hle hne
    rw [← diam, ENat.toNat_mul, ENat.toNat_ofNat] at hto
    exact hto
  exact ⟨h1, h2, h3⟩

/-- Along any walk `c` in `G.eccentricGraph` with strictly increasing natural eccentricities,
`c.length ≤ G.natEccent u`. -/
theorem Connected.length_le_natEccent_of_strictMono [Finite V] {G : SimpleGraph V}
    (hG : G.Connected) {u v : V} (c : G.eccentricGraph.Walk u v)
    (hinc : ∀ i, i < c.length → G.natEccent (c.getVert i) < G.natEccent (c.getVert (i + 1))) :
    c.length ≤ G.natEccent u := by
  obtain ⟨h1, h2, h3⟩ := hG.natEccent_add_length_le_of_strictMono c hinc
  omega

/-- In any tree `T` with `T.ediam ≠ ⊤`, `T.eccentricGraph` admits *no* `2`-step strictly
increasing eccentricity walk `v₀ - v₁ - v₂`. -/
theorem IsTree.not_strictMono_eccentricGraph_two (hT : T.IsTree) (hed : T.ediam ≠ ⊤)
    {v₀ v₁ v₂ : V} (h01 : T.eccentricGraph.Adj v₀ v₁) (_h12 : T.eccentricGraph.Adj v₁ v₂)
    (hlt01 : T.eccent v₀ < T.eccent v₁) (hlt12 : T.eccent v₁ < T.eccent v₂) : False := by
  have hecc : T.IsEccentricTo v₁ v₀ :=
    IsEccentricTo.of_eccentricGraph_adj_of_eccent_le h01.symm hlt01.le
  have hv₁ : T.eccent v₁ = T.ediam := hT.eccent_eq_ediam_of_isEccentricTo hed hecc
  exact not_lt_of_ge (hv₁ ▸ eccent_le_ediam (u := v₂)) hlt12

end MonotoneChains

/-! ### 3. Girth `{0, 3, 4}` and Bipartiteness Dichotomy for Trees -/

section TreeGirthAndBipartite

variable {V : Type*} {T : SimpleGraph V}

private lemma walk_getVert_dist_add {u v : V} (hconn : T.Connected) {p : T.Walk u v}
    (hp : p.length = T.dist u v) {k : ℕ} (hk : k ≤ p.length) :
    T.dist u (p.getVert k) = k ∧ T.dist (p.getVert k) v = p.length - k := by
  have h1 : T.dist u (p.getVert k) ≤ k := by
    have ht := dist_le (p.take k); rwa [Walk.take_length, min_eq_left hk] at ht
  have h2 : T.dist (p.getVert k) v ≤ p.length - k := by
    have hd := dist_le (p.drop k); rwa [Walk.drop_length] at hd
  have htri := hconn.dist_triangle (u := u) (v := p.getVert k) (w := v)
  omega

private lemma cycle_triangle_of_adj {G : SimpleGraph V} {a b c : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hca : G.Adj c a) : G.girth = 3 := by
  let w : G.Walk a a := Walk.cons hab (Walk.cons hbc (Walk.cons hca .nil))
  have hcyc : w.IsCycle := by
    rw [Walk.isCycle_iff_isPath_tail_and_le_length]
    refine ⟨?_, by simp [w]⟩
    rw [Walk.isPath_def]
    simp [w, hab.ne.symm, hbc.ne, hca.ne]
  have hle : G.girth ≤ 3 := hcyc.girth_le_length
  have hna : ¬ G.IsAcyclic := fun ha ↦ ha w hcyc
  have hge := three_le_girth hna
  omega

/-- If a nontrivial finite tree `T` has even diameter, then `T.eccentricGraph` contains a
triangle and hence `T.eccentricGraph.girth = 3`. -/
theorem IsTree.girth_eccentricGraph_eq_three_of_even_diam [Finite V] [Nontrivial V]
    (hT : T.IsTree) (heven : Even T.diam) : T.eccentricGraph.girth = 3 := by
  obtain ⟨a, b, hab⟩ := T.exists_dist_eq_diam
  have hed : T.ediam ≠ ⊤ := connected_iff_ediam_ne_top.mp hT.connected
  have hpos : 0 < T.diam := Nat.pos_of_ne_zero (diam_ne_zero_of_ediam_ne_top hed)
  obtain ⟨r, hr⟩ := heven
  have hrpos : 1 ≤ r := by omega
  let p : T.Walk a b := hT.uniquePath a b
  have hp : p.length = T.dist a b := hT.uniquePath_length_eq_dist a b
  let m : V := p.getVert r
  have hr_le : r ≤ p.length := by rw [hp, hab, hr]; omega
  have hdist := walk_getVert_dist_add hT.connected hp hr_le
  have hma : T.dist m a = r := by rw [dist_comm]; exact hdist.1
  have hmb : T.dist m b = r := by rw [hdist.2, hp, hab]; omega
  have hm_ecc : T.natEccent m = r := by
    rw [hT.natEccent_eq_max_dist_of_dist_eq_diam hab m, hma, hmb, max_self]
  have ha_ecc : T.natEccent a = T.diam :=
    le_antisymm (ENat.toNat_le_toNat eccent_le_ediam hed)
      (hab ▸ hT.connected.dist_le_natEccent a b)
  have ham : T.eccentricGraph.Adj a m :=
    (hT.connected.isEccentricTo_iff_dist_eq_natEccent.mpr
      (by rw [dist_comm, hma, hm_ecc])).eccentricGraph_adj_left
  have hmb_adj : T.eccentricGraph.Adj m b :=
    (hT.connected.isEccentricTo_iff_dist_eq_natEccent.mpr
      (by rw [dist_comm, hmb, hm_ecc])).eccentricGraph_adj_right
  have hba : T.eccentricGraph.Adj b a :=
    (hT.connected.isEccentricTo_iff_dist_eq_natEccent.mpr
      (by rw [dist_comm, hab, ha_ecc])).eccentricGraph_adj_left
  exact cycle_triangle_of_adj ham hmb_adj hba

/-- If a nontrivial finite tree `T` has even diameter, then `T.eccentricGraph` is not bipartite. -/
theorem IsTree.not_isBipartite_eccentricGraph_of_even_diam [Finite V] [Nontrivial V]
    (hT : T.IsTree) (heven : Even T.diam) : ¬ T.eccentricGraph.IsBipartite := by
  have hg : T.eccentricGraph.girth = 3 := hT.girth_eccentricGraph_eq_three_of_even_diam heven
  have hna : ¬ T.eccentricGraph.IsAcyclic := girth_eq_zero.not.mp (by omega)
  obtain ⟨u, c, hc, hlen⟩ := exists_girth_eq_length.mpr hna
  rw [hg] at hlen
  intro hbip
  exact (isBipartite_iff_not_exists_odd_isCycle.mp hbip)
    ⟨u, c, hc, by rw [← hlen]; decide⟩

private structure OddDiamBicenter {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    (hodd : Odd T.diam) (a b : V) (hab : T.dist a b = T.diam) where
  r : ℕ
  hr : T.diam = 2 * r + 1
  c₁ : V
  c₂ : V
  hc₁₂ : T.Adj c₁ c₂
  hac₁ : T.dist a c₁ = r
  hac₂ : T.dist a c₂ = r + 1
  hbc₁ : T.dist b c₁ = r + 1
  hbc₂ : T.dist b c₂ = r

private noncomputable def mkOddDiamBicenter (hT : T.IsTree) (hodd : Odd T.diam)
    {a b : V} (hab : T.dist a b = T.diam) : OddDiamBicenter hT hodd a b hab :=
  let r : ℕ := T.diam / 2
  let hr : T.diam = 2 * r + 1 := by obtain ⟨k, hk⟩ := hodd; dsimp [r]; omega
  let p : T.Walk a b := hT.uniquePath a b
  have hp : p.length = T.dist a b := hT.uniquePath_length_eq_dist a b
  have hd1 := walk_getVert_dist_add hT.connected hp (k := r) (by omega)
  have hd2 := walk_getVert_dist_add hT.connected hp (k := r + 1) (by omega)
  { r := r
    hr := hr
    c₁ := p.getVert r
    c₂ := p.getVert (r + 1)
    hc₁₂ := p.adj_getVert_succ (by omega)
    hac₁ := hd1.1
    hac₂ := hd2.1
    hbc₁ := by rw [dist_comm, hd1.2, hp, hab]; omega
    hbc₂ := by rw [dist_comm, hd2.2, hp, hab]; omega }

private lemma oddDiam_dist_dichotomy {hT : T.IsTree} {hodd : Odd T.diam}
    {a b : V} {hab : T.dist a b = T.diam} (D : OddDiamBicenter hT hodd a b hab) (v : V) :
    (T.dist v D.c₁ < T.dist v D.c₂ ∧ T.dist v D.c₂ = T.dist v D.c₁ + 1) ∨
      (T.dist v D.c₂ < T.dist v D.c₁ ∧ T.dist v D.c₁ = T.dist v D.c₂ + 1) := by
  have hne := hT.dist_eq_dist_add_one_of_adj v D.hc₁₂
  rcases hne with h1 | h2
  · right; exact ⟨by omega, h1⟩
  · left; exact ⟨by omega, h2⟩

private lemma oddDiam_cross_dist {hT : T.IsTree} {hodd : Odd T.diam}
    {a b : V} {hab : T.dist a b = T.diam} (D : OddDiamBicenter hT hodd a b hab)
    {u w : V} (hu : T.dist u D.c₁ < T.dist u D.c₂) (hw : T.dist w D.c₂ < T.dist w D.c₁) :
    T.dist u w = T.dist u D.c₁ + 1 + T.dist w D.c₂ := by
  have hu' : T.dist u D.c₂ = T.dist u D.c₁ + 1 := by
    rcases oddDiam_dist_dichotomy D u with ⟨_, h⟩ | ⟨hlt, _⟩ <;> [exact h; omega]
  have hw' : T.dist w D.c₁ = T.dist w D.c₂ + 1 := by
    rcases oddDiam_dist_dichotomy D w with ⟨hlt, _⟩ | ⟨_, h⟩ <;> [omega; exact h]
  have h12 : T.dist D.c₁ D.c₂ = 1 := dist_eq_one_iff_adj.mpr D.hc₁₂
  have h4 := hT.dist_add_dist_le_max u D.c₂ D.c₁ w
  have hc1w : T.dist D.c₁ w = T.dist w D.c₁ := dist_comm
  have hc2w : T.dist D.c₂ w = T.dist w D.c₂ := dist_comm
  have hc21 : T.dist D.c₂ D.c₁ = 1 := by rw [dist_comm]; exact h12
  have htri1 : T.dist u w ≤ T.dist u D.c₁ + T.dist D.c₁ w := hT.connected.dist_triangle
  omega

private lemma oddDiam_eccent_left [Finite V] {hT : T.IsTree} {hodd : Odd T.diam}
    {a b : V} {hab : T.dist a b = T.diam} (D : OddDiamBicenter hT hodd a b hab)
    {u : V} (hu : T.dist u D.c₁ < T.dist u D.c₂) :
    T.dist u D.c₁ ≤ D.r ∧ T.natEccent u = T.dist u D.c₁ + D.r + 1 := by
  have : Nonempty V := ⟨u⟩
  have hed : T.ediam ≠ ⊤ := connected_iff_ediam_ne_top.mp hT.connected
  have hbw : T.dist b D.c₂ < T.dist b D.c₁ := by rw [D.hbc₁, D.hbc₂]; omega
  have hub : T.dist u b = T.dist u D.c₁ + 1 + T.dist b D.c₂ := oddDiam_cross_dist D hu hbw
  rw [D.hbc₂] at hub
  have hle_diam : T.dist u b ≤ T.diam := dist_le_diam hed
  have hua : T.dist u a ≤ T.dist u D.c₁ + D.r := by
    have ht := hT.connected.dist_triangle (u := u) (v := D.c₁) (w := a)
    have hca : T.dist D.c₁ a = D.r := by rw [dist_comm]; exact D.hac₁
    omega
  have hr := D.hr
  have hecc := hT.natEccent_eq_max_dist_of_dist_eq_diam hab u
  omega

private lemma oddDiam_eccent_right [Finite V] {hT : T.IsTree} {hodd : Odd T.diam}
    {a b : V} {hab : T.dist a b = T.diam} (D : OddDiamBicenter hT hodd a b hab)
    {w : V} (hw : T.dist w D.c₂ < T.dist w D.c₁) :
    T.dist w D.c₂ ≤ D.r ∧ T.natEccent w = T.dist w D.c₂ + D.r + 1 := by
  have : Nonempty V := ⟨w⟩
  have hed : T.ediam ≠ ⊤ := connected_iff_ediam_ne_top.mp hT.connected
  have hau : T.dist a D.c₁ < T.dist a D.c₂ := by rw [D.hac₁, D.hac₂]; omega
  have hwa : T.dist w a = T.dist a w := dist_comm
  have haw : T.dist a w = T.dist a D.c₁ + 1 + T.dist w D.c₂ := oddDiam_cross_dist D hau hw
  rw [D.hac₁] at haw
  have hle_diam : T.dist w a ≤ T.diam := dist_le_diam hed
  have hwb : T.dist w b ≤ T.dist w D.c₂ + D.r := by
    have ht := hT.connected.dist_triangle (u := w) (v := D.c₂) (w := b)
    have hcb : T.dist D.c₂ b = D.r := by rw [dist_comm]; exact D.hbc₂
    omega
  have hr := D.hr
  have hecc := hT.natEccent_eq_max_dist_of_dist_eq_diam hab w
  omega

private lemma oddDiam_bipartition [Finite V] [Nontrivial V] {hT : T.IsTree} {hodd : Odd T.diam}
    {a b : V} {hab : T.dist a b = T.diam} (D : OddDiamBicenter hT hodd a b hab) :
    T.eccentricGraph.IsBipartiteWith
      {u : V | T.dist u D.c₁ < T.dist u D.c₂} {w : V | T.dist w D.c₂ < T.dist w D.c₁} := by
  refine ⟨Set.disjoint_left.mpr fun _ (h1 : T.dist _ D.c₁ < T.dist _ D.c₂)
    (h2 : T.dist _ D.c₂ < T.dist _ D.c₁) ↦ lt_asymm h1 h2, fun u v huv ↦ ?_⟩
  rw [hT.connected.eccentricGraph_adj_iff_dist_eq_min] at huv
  rcases oddDiam_dist_dichotomy D u with ⟨hu1, _⟩ | ⟨hu2, _⟩ <;>
    rcases oddDiam_dist_dichotomy D v with ⟨hv1, _⟩ | ⟨hv2, _⟩
  · exfalso
    obtain ⟨hur, hue⟩ := oddDiam_eccent_left D hu1
    obtain ⟨hvr, hve⟩ := oddDiam_eccent_left D hv1
    have htri := hT.connected.dist_triangle (u := u) (v := D.c₁) (w := v)
    have hcv : T.dist D.c₁ v = T.dist v D.c₁ := dist_comm
    omega
  · exact Or.inl ⟨hu1, hv2⟩
  · exact Or.inr ⟨hu2, hv1⟩
  · exfalso
    obtain ⟨hur, hue⟩ := oddDiam_eccent_right D hu2
    obtain ⟨hvr, hve⟩ := oddDiam_eccent_right D hv2
    have htri := hT.connected.dist_triangle (u := u) (v := D.c₂) (w := v)
    have hcv : T.dist D.c₂ v = T.dist v D.c₂ := dist_comm
    omega

/-- If a nontrivial finite tree `T` has odd diameter, then `T.eccentricGraph` is bipartite. -/
theorem IsTree.isBipartite_eccentricGraph_of_odd_diam [Finite V] [Nontrivial V]
    (hT : T.IsTree) (hodd : Odd T.diam) : T.eccentricGraph.IsBipartite := by
  obtain ⟨a, b, hab⟩ := T.exists_dist_eq_diam
  exact (oddDiam_bipartition (mkOddDiamBicenter hT hodd hab)).isBipartite

/-- On any nontrivial finite tree `T`, `T.eccentricGraph` is bipartite iff `T.diam` is odd. -/
theorem IsTree.isBipartite_eccentricGraph_iff_odd_diam [Finite V] [Nontrivial V]
    (hT : T.IsTree) : T.eccentricGraph.IsBipartite ↔ Odd T.diam :=
  ⟨fun hbip ↦ by_contra fun hnodd ↦
      hT.not_isBipartite_eccentricGraph_of_even_diam (Nat.not_odd_iff_even.mp hnodd) hbip,
    hT.isBipartite_eccentricGraph_of_odd_diam⟩

private lemma cycle_four_isCycle {G : SimpleGraph V} {u₁ v₁ u₂ v₂ : V}
    (h1 : G.Adj u₁ v₁) (h2 : G.Adj v₁ u₂) (h3 : G.Adj u₂ v₂) (h4 : G.Adj v₂ u₁)
    (hu : u₁ ≠ u₂) (hv : v₁ ≠ v₂) :
    (Walk.cons h1 (Walk.cons h2 (Walk.cons h3 (Walk.cons h4 .nil)))).IsCycle := by
  rw [Walk.isCycle_iff_isPath_tail_and_le_length]
  refine ⟨?_, by simp⟩
  rw [Walk.isPath_def]
  simp [h1.ne.symm, h2.ne, h3.ne, h4.ne, hv, hu.symm]

private lemma cycle_four_girth_le_four {G : SimpleGraph V} {u₁ v₁ u₂ v₂ : V}
    (h1 : G.Adj u₁ v₁) (h2 : G.Adj v₁ u₂) (h3 : G.Adj u₂ v₂) (h4 : G.Adj v₂ u₁)
    (hu : u₁ ≠ u₂) (hv : v₁ ≠ v₂) : G.girth ≤ 4 :=
  (cycle_four_isCycle h1 h2 h3 h4 hu hv).girth_le_length

private lemma oddDiam_acyclic_of_unique_peripheral [Finite V] [Nontrivial V] {hT : T.IsTree}
    {hodd : Odd T.diam} {a b : V} {hab : T.dist a b = T.diam}
    (D : OddDiamBicenter hT hodd a b hab)
    (hadj_cross : ∀ {u w : V}, T.dist u D.c₁ < T.dist u D.c₂ →
      T.dist w D.c₂ < T.dist w D.c₁ →
      (T.eccentricGraph.Adj u w ↔ T.dist u D.c₁ = D.r ∨ T.dist w D.c₂ = D.r))
    (hP1 : ∀ u : V, T.dist u D.c₁ < T.dist u D.c₂ → T.dist u D.c₁ = D.r → u = a)
    (hP2 : ∀ w : V, T.dist w D.c₂ < T.dist w D.c₁ → T.dist w D.c₂ = D.r → w = b) :
    T.eccentricGraph.IsAcyclic := by
  classical
  have hau1 : T.dist a D.c₁ < T.dist a D.c₂ := by rw [D.hac₁, D.hac₂]; omega
  have hbv2 : T.dist b D.c₂ < T.dist b D.c₁ := by rw [D.hbc₁, D.hbc₂]; omega
  have hbip := oddDiam_bipartition D
  have hadj_a_or_b : ∀ {v z : V}, T.eccentricGraph.Adj v z →
      (v = a → T.dist z D.c₂ < T.dist z D.c₁) ∧
      (v = b → T.dist z D.c₁ < T.dist z D.c₂) ∧
      (v ≠ a → v ≠ b → z = a ∨ z = b) := fun {v z} hvz ↦ by
    refine ⟨fun hva ↦ hbip.mem_of_mem_adj hau1 (hva ▸ hvz),
      fun hvb ↦ hbip.mem_of_mem_adj' hbv2 (hvb ▸ hvz).symm, fun hna hnb ↦ ?_⟩
    rcases hbip.mem_of_adj hvz with ⟨hvc, hzc⟩ | ⟨hvc, hzc⟩
    · rcases (hadj_cross hvc hzc).mp hvz with hvr | hzr
      · exact False.elim (hna (hP1 v hvc hvr))
      · exact Or.inr (hP2 z hzc hzr)
    · rcases (hadj_cross hzc hvc).mp hvz.symm with hzr | hvr
      · exact Or.inl (hP1 z hzc hzr)
      · exact False.elim (hnb (hP2 v hvc hvr))
  refine isAcyclic_of_forall_adj_le_eq (fun x ↦ if x = a ∨ x = b then (0 : ℕ) else 1) ?_
  intro v u w hvu hvw hle1 hle2
  by_cases hva : v = a
  · have hu2 := (hadj_a_or_b hvu).1 hva
    have hw2 := (hadj_a_or_b hvw).1 hva
    have hu0 : u = a ∨ u = b := by by_contra h; simp [hva, h] at hle1
    have hw0 : w = a ∨ w = b := by by_contra h; simp [hva, h] at hle2
    have hub : u = b := hu0.elim (fun ha ↦ absurd (ha ▸ hau1) (lt_asymm hu2)) id
    have hwb : w = b := hw0.elim (fun ha ↦ absurd (ha ▸ hau1) (lt_asymm hw2)) id
    exact hub.trans hwb.symm
  · by_cases hvb : v = b
    · have hu1 := (hadj_a_or_b hvu).2.1 hvb
      have hw1 := (hadj_a_or_b hvw).2.1 hvb
      have hu0 : u = a ∨ u = b := by by_contra h; simp [hvb, h] at hle1
      have hw0 : w = a ∨ w = b := by by_contra h; simp [hvb, h] at hle2
      have hua : u = a := hu0.elim id (fun hb ↦ absurd (hb ▸ hbv2) (lt_asymm hu1))
      have hwa : w = a := hw0.elim id (fun hb ↦ absurd (hb ▸ hbv2) (lt_asymm hw1))
      exact hua.trans hwa.symm
    · have hu_ab := (hadj_a_or_b hvu).2.2 hva hvb
      have hw_ab := (hadj_a_or_b hvw).2.2 hva hvb
      rcases oddDiam_dist_dichotomy D v with ⟨hv1, _⟩ | ⟨hv2, _⟩
      · have hua : u ≠ a := fun h ↦ by
          have hva' : T.eccentricGraph.Adj a v := h ▸ hvu.symm
          exact lt_asymm hv1 (hbip.mem_of_mem_adj hau1 hva')
        have hwa : w ≠ a := fun h ↦ by
          have hwa' : T.eccentricGraph.Adj a v := h ▸ hvw.symm
          exact lt_asymm hv1 (hbip.mem_of_mem_adj hau1 hwa')
        have hub : u = b := hu_ab.resolve_left hua
        have hwb : w = b := hw_ab.resolve_left hwa
        exact hub.trans hwb.symm
      · have hub : u ≠ b := fun h ↦ by
          have hbv' : T.eccentricGraph.Adj v b := h ▸ hvu
          exact lt_asymm (hbip.mem_of_mem_adj' hbv2 hbv') hv2
        have hwb : w ≠ b := fun h ↦ by
          have hbw' : T.eccentricGraph.Adj v b := h ▸ hvw
          exact lt_asymm (hbip.mem_of_mem_adj' hbv2 hbw') hv2
        have hua : u = a := hu_ab.resolve_right hub
        have hwa : w = a := hw_ab.resolve_right hwb
        exact hua.trans hwa.symm

private lemma oddDiam_acyclic_of_singleton_side [Finite V] [Nontrivial V] {hT : T.IsTree}
    {hodd : Odd T.diam} {a b : V} {hab : T.dist a b = T.diam}
    (D : OddDiamBicenter hT hodd a b hab) (c : V)
    (hc : ∀ v : V, (c = b → T.dist v D.c₂ < T.dist v D.c₁ → v = b) ∧
      (c = a → T.dist v D.c₁ < T.dist v D.c₂ → v = a))
    (hca : c = a ∨ c = b) : T.eccentricGraph.IsAcyclic := by
  classical
  have hau1 : T.dist a D.c₁ < T.dist a D.c₂ := by rw [D.hac₁, D.hac₂]; omega
  have hbv2 : T.dist b D.c₂ < T.dist b D.c₁ := by rw [D.hbc₁, D.hbc₂]; omega
  have hbip := oddDiam_bipartition D
  refine isAcyclic_of_forall_adj_le_eq (fun x ↦ if x = c then (0 : ℕ) else 1) ?_
  intro v u w hvu hvw hle1 hle2
  by_cases hvc : v = c
  · exfalso
    rcases hca with hca | hca
    · have hau : T.eccentricGraph.Adj a u := (hvc.trans hca) ▸ hvu
      have hu2 : T.dist u D.c₂ < T.dist u D.c₁ := hbip.mem_of_mem_adj hau1 hau
      have huc : u ≠ c := fun h ↦ lt_asymm (h ▸ hca ▸ hau1) hu2
      simp only [hvc, ↓reduceIte, huc] at hle1
      omega
    · have hub : T.eccentricGraph.Adj u b := (hvc.trans hca) ▸ hvu.symm
      have hu1 : T.dist u D.c₁ < T.dist u D.c₂ := hbip.mem_of_mem_adj' hbv2 hub
      have huc : u ≠ c := fun h ↦ lt_asymm hu1 (h ▸ hca ▸ hbv2)
      simp only [hvc, ↓reduceIte, huc] at hle1
      omega
  · have hu_c : u = c := by
      by_contra huc
      rcases hca with rfl | rfl
      · rcases hbip.mem_of_adj hvu with ⟨hv1, _⟩ | ⟨_, hu1⟩
        · exact hvc ((hc v).2 rfl hv1)
        · exact huc ((hc u).2 rfl hu1)
      · rcases hbip.mem_of_adj hvu with ⟨_, hu2⟩ | ⟨hv2, _⟩
        · exact huc ((hc u).1 rfl hu2)
        · exact hvc ((hc v).1 rfl hv2)
    have hw_c : w = c := by
      by_contra hwc
      rcases hca with rfl | rfl
      · rcases hbip.mem_of_adj hvw with ⟨hv1, _⟩ | ⟨_, hw1⟩
        · exact hvc ((hc v).2 rfl hv1)
        · exact hwc ((hc w).2 rfl hw1)
      · rcases hbip.mem_of_adj hvw with ⟨_, hw2⟩ | ⟨hv2, _⟩
        · exact hwc ((hc w).1 rfl hw2)
        · exact hvc ((hc v).1 rfl hv2)
    exact hu_c.trans hw_c.symm

/-- If a nontrivial finite tree `T` has odd diameter, then
`T.eccentricGraph.girth ∈ ({0, 4} : Set ℕ)`. -/
theorem IsTree.girth_eccentricGraph_mem_of_odd_diam [Finite V] [Nontrivial V]
    (hT : T.IsTree) (hodd : Odd T.diam) :
    T.eccentricGraph.girth ∈ ({0, 4} : Set ℕ) := by
  by_cases hacyc : T.eccentricGraph.IsAcyclic
  · exact Or.inl hacyc.girth_eq_zero
  · right
    obtain ⟨a, b, hab⟩ := T.exists_dist_eq_diam
    let D := mkOddDiamBicenter hT hodd hab
    have hbip := oddDiam_bipartition D
    have hge4 : 4 ≤ T.eccentricGraph.girth := by
      have hge3 := three_le_girth hacyc
      have hne3 : T.eccentricGraph.girth ≠ 3 := fun h3 ↦ by
        obtain ⟨x, c, hc, hlen⟩ := exists_girth_eq_length.mpr hacyc
        have hodd_c : Odd c.length := by rw [← hlen, h3]; decide
        exact (isBipartite_iff_not_exists_odd_isCycle.mp hbip.isBipartite) ⟨x, c, hc, hodd_c⟩
      omega
    have hau1 : T.dist a D.c₁ < T.dist a D.c₂ := by rw [D.hac₁, D.hac₂]; omega
    have hbv2 : T.dist b D.c₂ < T.dist b D.c₁ := by rw [D.hbc₁, D.hbc₂]; omega
    have hadj_cross : ∀ {u w : V}, T.dist u D.c₁ < T.dist u D.c₂ →
        T.dist w D.c₂ < T.dist w D.c₁ →
        (T.eccentricGraph.Adj u w ↔ T.dist u D.c₁ = D.r ∨ T.dist w D.c₂ = D.r) := by
      intro u w hu hw
      rw [hT.connected.eccentricGraph_adj_iff_dist_eq_min, oddDiam_cross_dist D hu hw]
      obtain ⟨hur, hue⟩ := oddDiam_eccent_left D hu
      obtain ⟨hwr, hwe⟩ := oddDiam_eccent_right D hw
      omega
    have hcase : (∃ u : V, u ≠ a ∧ T.dist u D.c₁ < T.dist u D.c₂ ∧ T.dist u D.c₁ = D.r) ∨
        (∃ w : V, w ≠ b ∧ T.dist w D.c₂ < T.dist w D.c₁ ∧ T.dist w D.c₂ = D.r) := by
      by_contra hnone; push Not at hnone
      exact hacyc (oddDiam_acyclic_of_unique_peripheral D hadj_cross
        (fun u hu1 hur ↦ by_contra fun hne ↦ hnone.1 u hne hu1 hur)
        (fun w hw2 hwr ↦ by_contra fun hne ↦ hnone.2 w hne hw2 hwr))
    have hle4 : T.eccentricGraph.girth ≤ 4 := by
      rcases hcase with ⟨u, hua, hu1, hur⟩ | ⟨w, hwb, hw2, hwr⟩
      · have hex_w : ∃ w : V, w ≠ b ∧ T.dist w D.c₂ < T.dist w D.c₁ := by
          by_contra hnone; push Not at hnone
          exact hacyc (oddDiam_acyclic_of_singleton_side D b
            (fun v ↦ ⟨fun _ hv2 ↦ by_contra fun hne ↦ (hnone v hne).not_gt hv2,
              fun h _ ↦ absurd h (fun hba ↦ by subst hba; exact lt_asymm hau1 hbv2)⟩)
            (Or.inr rfl))
        obtain ⟨w, hwb, hw2⟩ := hex_w
        exact cycle_four_girth_le_four
          ((hadj_cross hau1 hbv2).mpr (Or.inl D.hac₁))
          ((hadj_cross hu1 hbv2).mpr (Or.inl hur)).symm
          ((hadj_cross hu1 hw2).mpr (Or.inl hur))
          ((hadj_cross hau1 hw2).mpr (Or.inl D.hac₁)).symm hua.symm hwb.symm
      · have hex_u : ∃ u : V, u ≠ a ∧ T.dist u D.c₁ < T.dist u D.c₂ := by
          by_contra hnone; push Not at hnone
          exact hacyc (oddDiam_acyclic_of_singleton_side D a
            (fun v ↦ ⟨fun h _ ↦ absurd h (fun hab_eq ↦ by subst hab_eq; exact lt_asymm hau1 hbv2),
              fun _ hv1 ↦ by_contra fun hne ↦ (hnone v hne).not_gt hv1⟩)
            (Or.inl rfl))
        obtain ⟨u, hua, hu1⟩ := hex_u
        exact cycle_four_girth_le_four
          ((hadj_cross hau1 hbv2).mpr (Or.inr D.hbc₂))
          ((hadj_cross hu1 hbv2).mpr (Or.inr D.hbc₂)).symm
          ((hadj_cross hu1 hw2).mpr (Or.inr hwr))
          ((hadj_cross hau1 hw2).mpr (Or.inr hwr)).symm hua.symm hwb.symm
    exact le_antisymm hle4 hge4

/-- **Tree eccentric-graph girth classification**: for every finite tree `T`,
`T.eccentricGraph.girth ∈ {0, 3, 4}`. -/
theorem IsTree.girth_eccentricGraph_mem [Finite V] (hT : T.IsTree) :
    T.eccentricGraph.girth ∈ ({0, 3, 4} : Set ℕ) := by
  rcases subsingleton_or_nontrivial V with hsub | hnt
  · rw [eccentricGraph_of_subsingleton]
    exact Or.inl isAcyclic_bot.girth_eq_zero
  · rcases Nat.even_or_odd T.diam with heven | hodd
    · exact Or.inr (Or.inl (hT.girth_eccentricGraph_eq_three_of_even_diam heven))
    · rcases hT.girth_eccentricGraph_mem_of_odd_diam hodd with h0 | h4
      · exact Or.inl h0
      · exact Or.inr (Or.inr h4)

end TreeGirthAndBipartite

/-! ### 4. Bipartite Parity Criterion -/

section BipartiteParity

variable {V : Type*} {G : SimpleGraph V}

private lemma walk_mem_opposite_of_isBipartiteWith {A B : Set V}
    (hAB : G.IsBipartiteWith A B) {u v : V} (w : G.Walk u v) :
    (u ∈ A → (Even w.length → v ∈ A) ∧ (Odd w.length → v ∈ B)) ∧
      (u ∈ B → (Even w.length → v ∈ B) ∧ (Odd w.length → v ∈ A)) := by
  induction w with
  | nil =>
    refine ⟨fun hu ↦ ⟨fun _ ↦ hu, fun h ↦ absurd h Nat.not_odd_zero⟩,
      fun hu ↦ ⟨fun _ ↦ hu, fun h ↦ absurd h Nat.not_odd_zero⟩⟩
  | @cons a b c hadj q ih =>
    rw [Walk.length_cons]
    refine ⟨fun ha ↦ ?_, fun ha ↦ ?_⟩
    · have hb : b ∈ B := hAB.mem_of_mem_adj ha hadj
      have ihb := ih.2 hb
      refine ⟨fun hev ↦ ihb.2 (Nat.even_add_one.mp hev |> Nat.not_even_iff_odd.mp),
        fun hodd ↦ ihb.1 (Nat.odd_add_one.mp hodd |> Nat.not_odd_iff_even.mp)⟩
    · have hb : b ∈ A := hAB.mem_of_mem_adj' ha hadj.symm
      have iha := ih.1 hb
      refine ⟨fun hev ↦ iha.2 (Nat.even_add_one.mp hev |> Nat.not_even_iff_odd.mp),
        fun hodd ↦ iha.1 (Nat.odd_add_one.mp hodd |> Nat.not_odd_iff_even.mp)⟩

private lemma isEccentricTo_mem_opposite {A B : Set V} (hAB : G.IsBipartiteWith A B)
    {u v : V} (huv : G.IsEccentricTo u v) (hodd : Odd (G.natEccent v)) :
    u ∈ A ∧ v ∈ B ∨ u ∈ B ∧ v ∈ A := by
  obtain ⟨w, hw⟩ := huv.reachable.exists_walk_length_eq_dist
  have hodd_w : Odd w.length := by rwa [hw, huv.dist_eq_natEccent]
  have hadj0 : 0 < w.length := by rw [hw]; exact huv.dist_pos
  cases w with
  | nil => simp at hadj0
  | @cons _ x _ hux q =>
    rcases hAB.mem_of_adj hux with ⟨huA, _⟩ | ⟨huB, _⟩
    · exact Or.inl ⟨huA, (walk_mem_opposite_of_isBipartiteWith hAB (.cons hux q)).1 huA |>.2 hodd_w⟩
    · exact Or.inr ⟨huB, (walk_mem_opposite_of_isBipartiteWith hAB (.cons hux q)).2 huB |>.2 hodd_w⟩

/-- If `G.IsBipartiteWith A B` and `Odd (G.natEccent v)` for all `v`, then
`G.eccentricGraph.IsBipartiteWith A B`. -/
theorem IsBipartiteWith.eccentricGraph {A B : Set V} (hAB : G.IsBipartiteWith A B)
    (hodd : ∀ v : V, Odd (G.natEccent v)) : G.eccentricGraph.IsBipartiteWith A B := by
  refine ⟨hAB.disjoint, fun u v huv ↦ ?_⟩
  rw [eccentricGraph_adj] at huv
  rcases huv with huv | hvu
  · exact isEccentricTo_mem_opposite hAB huv (hodd v)
  · exact (isEccentricTo_mem_opposite hAB hvu (hodd u)).elim (fun h ↦ Or.inr ⟨h.2, h.1⟩)
      (fun h ↦ Or.inl ⟨h.2, h.1⟩)

/-- If `G` is bipartite and every vertex has odd natural eccentricity, then `G.eccentricGraph` is
bipartite. -/
theorem IsBipartite.eccentricGraph_of_odd_natEccent (hG : G.IsBipartite)
    (hodd : ∀ v : V, Odd (G.natEccent v)) : G.eccentricGraph.IsBipartite := by
  obtain ⟨A, B, hAB⟩ := hG.exists_isBipartiteWith
  exact (hAB.eccentricGraph hodd).isBipartite

/-- On a nontrivial finite connected graph `G` with bipartition `(A, B)`, `G.eccentricGraph`
admits the *same* bipartition `(A, B)` iff `Odd (G.natEccent v)` for every `v`. -/
theorem Connected.isBipartiteWith_eccentricGraph_iff [Finite V] [Nontrivial V]
    {G : SimpleGraph V} (hG : G.Connected) {A B : Set V} (hAB : G.IsBipartiteWith A B) :
    G.eccentricGraph.IsBipartiteWith A B ↔ ∀ v : V, Odd (G.natEccent v) := by
  refine ⟨fun hEcc v ↦ ?_, hAB.eccentricGraph⟩
  obtain ⟨u, huv⟩ := hG.exists_isEccentricTo v
  have hadj : G.eccentricGraph.Adj u v := huv.eccentricGraph_adj_left
  obtain ⟨w, hw⟩ := (hG u v).exists_walk_length_eq_dist
  have hodd_step : w.length = G.natEccent v := by rw [hw, huv.dist_eq_natEccent]
  rw [← hodd_step]
  by_contra hnodd
  have hev : Even w.length := Nat.not_odd_iff_even.mp hnodd
  rcases hEcc.mem_of_adj hadj with ⟨huA, hvB⟩ | ⟨huB, hvA⟩
  · have hvA : v ∈ A := (walk_mem_opposite_of_isBipartiteWith hAB w).1 huA |>.1 hev
    exact Set.disjoint_left.mp hAB.disjoint hvA hvB
  · have hvB : v ∈ B := (walk_mem_opposite_of_isBipartiteWith hAB w).2 huB |>.1 hev
    exact Set.disjoint_left.mp hAB.disjoint hvA hvB

end BipartiteParity

/-! ### 5. Concrete Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Tree girth `0` witness (and odd-diameter bipartiteness with an even-eccentricity vertex):
`(pathGraph 4).eccentricGraph` has girth `0` and is bipartite, while `(pathGraph 4).natEccent 1`
is `2`. -/
theorem girth_eccentricGraph_pathGraph_four :
    (pathGraph 4).eccentricGraph.girth = 0 ∧ (pathGraph 4).eccentricGraph.IsBipartite ∧
      (pathGraph 4).natEccent 1 = 2 := by
  have hiso : (pathGraph 4).eccentricGraph ≃g doubleStar 1 1 :=
    eccentricGraphPathGraphEvenIso (k := 2) (by decide)
  have hacyc : (pathGraph 4).eccentricGraph.IsAcyclic :=
    hiso.isAcyclic_iff.mpr (isTree_doubleStar 1 1).isAcyclic
  refine ⟨hacyc.girth_eq_zero, hacyc.isBipartite, ?_⟩
  simp [natEccent_pathGraph]

/-- Tree girth `3` witness: `(pathGraph 5).eccentricGraph` has girth `3` and is not bipartite. -/
theorem girth_eccentricGraph_pathGraph_five :
    (pathGraph 5).eccentricGraph.girth = 3 ∧ ¬ (pathGraph 5).eccentricGraph.IsBipartite := by
  have htree : (pathGraph 5).IsTree := isTree_pathGraph_add_one 4
  have heven : Even (pathGraph 5).diam := by rw [diam_pathGraph]; decide
  exact ⟨htree.girth_eccentricGraph_eq_three_of_even_diam heven,
    htree.not_isBipartite_eccentricGraph_of_even_diam heven⟩

/-- Tree girth `4` witness: `(doubleStar 2 2).eccentricGraph` has girth `4` and is bipartite. -/
theorem girth_eccentricGraph_doubleStar_two_two :
    (doubleStar 2 2).eccentricGraph.girth = 4 ∧ (doubleStar 2 2).eccentricGraph.IsBipartite := by
  have htree : (doubleStar 2 2).IsTree := isTree_doubleStar 2 2
  have hdiam : (doubleStar 2 2).diam = 3 := by
    have hed : (doubleStar 2 2).ediam ≠ ⊤ := connected_iff_ediam_ne_top.mp htree.connected
    have hle : (doubleStar 2 2).diam ≤ 3 := by
      rw [← ENat.natCast_le_natCast (n := (doubleStar 2 2).diam) (m := 3),
        natCast_diam_eq_ediam_iff.mpr hed]
      refine ediam_le_of_edist_le fun x y ↦ ?_
      have htri1 : ∀ a : Option (Fin 2) ⊕ Option (Fin 2),
          (doubleStar 2 2).edist a (.inl none) ≤ 1 ∨
            (doubleStar 2 2).edist a (.inr none) ≤ 1 := fun a ↦ by
        rcases a with (_ | i) | (_ | j)
        · left; simp
        · left; exact (edist_eq_one_iff_adj.mpr (by simp)).le
        · right; simp
        · right; exact (edist_eq_one_iff_adj.mpr (by simp)).le
      have hmid : (doubleStar 2 2).edist (.inl none) (.inr none) = 1 :=
        edist_eq_one_iff_adj.mpr (by simp)
      rcases htri1 x with hx | hx <;> rcases htri1 y with hy | hy
      · calc (doubleStar 2 2).edist x y ≤ (doubleStar 2 2).edist x (.inl none) +
            (doubleStar 2 2).edist (.inl none) y := SimpleGraph.edist_triangle
          _ ≤ 1 + 1 := add_le_add hx (by rw [edist_comm]; exact hy)
          _ ≤ 3 := by decide
      · calc (doubleStar 2 2).edist x y ≤ (doubleStar 2 2).edist x (.inl none) +
            (doubleStar 2 2).edist (.inl none) y := SimpleGraph.edist_triangle
          _ ≤ (doubleStar 2 2).edist x (.inl none) +
              ((doubleStar 2 2).edist (.inl none) (.inr none) +
                (doubleStar 2 2).edist (.inr none) y) :=
            add_le_add_right SimpleGraph.edist_triangle _
          _ ≤ 1 + (1 + 1) := add_le_add hx (add_le_add hmid.le (by rw [edist_comm]; exact hy))
          _ = 3 := rfl
      · calc (doubleStar 2 2).edist x y ≤ (doubleStar 2 2).edist x (.inr none) +
            (doubleStar 2 2).edist (.inr none) y := SimpleGraph.edist_triangle
          _ ≤ (doubleStar 2 2).edist x (.inr none) +
              ((doubleStar 2 2).edist (.inr none) (.inl none) +
                (doubleStar 2 2).edist (.inl none) y) :=
            add_le_add_right SimpleGraph.edist_triangle _
          _ ≤ 1 + (1 + 1) :=
            add_le_add hx (add_le_add (by rw [edist_comm, hmid]) (by rw [edist_comm]; exact hy))
          _ = 3 := rfl
      · calc (doubleStar 2 2).edist x y ≤ (doubleStar 2 2).edist x (.inr none) +
            (doubleStar 2 2).edist (.inr none) y := SimpleGraph.edist_triangle
          _ ≤ 1 + 1 := add_le_add hx (by rw [edist_comm]; exact hy)
          _ ≤ 3 := by decide
    have hge : 3 ≤ (doubleStar 2 2).diam := by
      have hne : (doubleStar 2 2).dist (.inl (some 0)) (.inr (some 0)) = 3 := by
        have hp : (Walk.cons (by simp : (doubleStar 2 2).Adj (.inl (some 0)) (.inl none))
            (Walk.cons (by simp : (doubleStar 2 2).Adj (.inl none) (.inr none))
              (Walk.cons (by simp : (doubleStar 2 2).Adj (.inr none) (.inr (some 0)))
                .nil))).IsPath := by
          rw [Walk.isPath_def]; simp
        rw [← htree.uniquePath_length_eq_dist _ _, ← htree.uniquePath_eq_of_isPath hp]; rfl
      rw [← hne]; exact dist_le_diam hed
    omega
  have hodd : Odd (doubleStar 2 2).diam := by rw [hdiam]; decide
  have hmem := htree.girth_eccentricGraph_mem_of_odd_diam hodd
  have hbip := htree.isBipartite_eccentricGraph_of_odd_diam hodd
  have hcyc4 : ¬ (doubleStar 2 2).eccentricGraph.IsAcyclic := by
    have h3 : ∀ (a b : Fin 2),
        (doubleStar 2 2).dist (.inl (some a)) (.inr (some b)) = 3 := fun a b ↦ by
      have hp : (Walk.cons (by simp : (doubleStar 2 2).Adj (.inl (some a)) (.inl none))
          (Walk.cons (by simp : (doubleStar 2 2).Adj (.inl none) (.inr none))
            (Walk.cons (by simp : (doubleStar 2 2).Adj (.inr none) (.inr (some b)))
              .nil))).IsPath := by
        rw [Walk.isPath_def]; simp
      rw [← htree.uniquePath_length_eq_dist _ _, ← htree.uniquePath_eq_of_isPath hp]; rfl
    have hecc : ∀ x : Option (Fin 2) ⊕ Option (Fin 2),
        (doubleStar 2 2).natEccent x ≤ 3 := fun x ↦ by
      rw [← hdiam, natEccent_def, diam]
      exact ENat.toNat_le_toNat eccent_le_ediam (connected_iff_ediam_ne_top.mp htree.connected)
    have hadj : ∀ (a b : Fin 2),
        (doubleStar 2 2).eccentricGraph.Adj (.inl (some a)) (.inr (some b)) := fun a b ↦ by
      rw [htree.connected.eccentricGraph_adj_iff_dist_eq_min, h3 a b]
      have ha : (doubleStar 2 2).natEccent (.inl (some a)) = 3 :=
        le_antisymm (hecc _) (h3 a 0 ▸ htree.connected.dist_le_natEccent _ _)
      have hb : (doubleStar 2 2).natEccent (.inr (some b)) = 3 :=
        le_antisymm (hecc _)
          (by rw [← h3 0 b, dist_comm]; exact htree.connected.dist_le_natEccent _ _)
      simp [ha, hb]
    exact fun hacy ↦ hacy _ (cycle_four_isCycle (hadj 0 0) (hadj 1 0).symm (hadj 1 1)
      (hadj 0 1).symm (by decide) (by decide))
  rcases hmem with h0 | h4
  · exact False.elim (hcyc4 (girth_eq_zero.mp h0))
  · exact ⟨h4, hbip⟩

/-- Sharpness of tree connectivity: `(cycleGraph 4).eccentricGraph` is disconnected. -/
theorem not_connected_eccentricGraph_cycleGraph_four :
    ¬ (cycleGraph 4).eccentricGraph.Connected := by
  intro hconn
  obtain ⟨w⟩ := hconn 0 1
  have hparity : ∀ {x y : Fin 4} (q : (cycleGraph 4).eccentricGraph.Walk x y),
      (x.val + y.val) % 2 = 0 := fun q ↦ by
    induction q with
    | nil => omega
    | @cons a b c hab _ ih =>
      have hev := (eccentricGraph_cycleGraph_even_adj (k := 2) (by decide) a b).mp hab
      have hba : (b.val + c.val) % 2 = 0 := ih
      have ha : a.val < 4 := a.isLt
      have hb : b.val = (a.val + 2) % 4 := by
        rw [hev]; simp [Fin.val_add]
      omega
  have hp := hparity w
  revert hp; decide

/-- Sharpness of tree girth `{0, 3, 4}`: `(cycleGraph 5).eccentricGraph` has girth `5`. -/
theorem girth_eccentricGraph_cycleGraph_five : (cycleGraph 5).eccentricGraph.girth = 5 := by
  have hiso := eccentricGraphCycleGraphOddIso (k := 2) (by decide)
  rw [hiso.girth_eq]
  have hle : (cycleGraph 5).girth ≤ 5 := by
    have hc : (cycleGraph.cycle 2).IsCycle := cycleGraph.isCycle_cycle
    simpa [cycleGraph.length_cycle] using hc.girth_le_length
  have hna : ¬ (cycleGraph 5).IsAcyclic := fun ha ↦ ha _ (cycleGraph.isCycle_cycle (n := 2))
  have hge3 := three_le_girth hna
  have h5e := eoddGirth_cycleGraph_five
  obtain ⟨u, c, hc, hlen⟩ := exists_girth_eq_length.mpr hna
  have hne3 : c.length ≠ 3 := fun h3 ↦ by
    have ho : (cycleGraph 5).eoddGirth ≤ 3 := by
      simpa [h3] using hc.eoddGirth_le_length (h3 ▸ by decide : Odd c.length)
    rw [h5e] at ho; exact absurd (ENat.natCast_le_natCast.mp ho) (by decide)
  have hne4 : c.length ≠ 4 := fun h4 ↦ by
    cases c with
    | nil => simp at h4
    | @cons _ a _ h1 c1 =>
      cases c1 with
      | nil => simp at h4
      | @cons _ b _ h2 c2 =>
        cases c2 with
        | nil => simp at h4
        | @cons _ d _ h3 c3 =>
          cases c3 with
          | nil => simp at h4
          | @cons _ e _ h4' c4 =>
            cases c4 with
            | nil =>
              have hnd := hc.support_nodup
              simp only [Walk.support_cons, Walk.support_nil, List.tail_cons, List.nodup_cons,
                List.mem_cons, not_or] at hnd
              have had_ne : a ≠ d := hnd.1.2.1
              have hbu_ne : b ≠ u := hnd.2.1.2.1
              have hpm : ∀ {x y : Fin 5},
                  (cycleGraph 5).Adj x y → y = x + 1 ∨ y = x - 1 := fun h ↦ by
                rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj h with h' | h'
                · exact Or.inl h'
                · exact Or.inr (eq_sub_of_add_eq h'.symm)
              have hcommon : ∀ x y : Fin 5,
                  (cycleGraph 5).Adj (x + 1) y → (cycleGraph 5).Adj (x - 1) y → y = x := by
                decide
              rcases hpm h1 with rfl | rfl <;> rcases hpm h4'.symm with rfl | rfl
              · exact had_ne rfl
              · exact hbu_ne (hcommon u b h2 h3.symm)
              · exact hbu_ne (hcommon u b h3.symm h2)
              · exact had_ne rfl
            | cons _ _ => simp at h4
  change (cycleGraph 5).girth = 5
  omega

/-- Sharpness of tree connectivity and bipartiteness on `completeBipartiteGraph (Fin 2) (Fin 3)`:
`(completeBipartiteGraph (Fin 2) (Fin 3)).eccentricGraph` is neither connected nor bipartite. -/
theorem not_connected_not_isBipartite_eccentricGraph_completeBipartite :
    ¬ (completeBipartiteGraph (Fin 2) (Fin 3)).eccentricGraph.Connected ∧
      ¬ (completeBipartiteGraph (Fin 2) (Fin 3)).eccentricGraph.IsBipartite := by
  have heq : (completeBipartiteGraph (Fin 2) (Fin 3)).eccentricGraph =
      (completeBipartiteGraph (Fin 2) (Fin 3))ᶜ :=
    eccentricGraph_completeBipartiteGraph_eq_compl
  refine ⟨fun hconn ↦ ?_, fun hbip ↦ ?_⟩
  · obtain ⟨w⟩ := hconn (.inl 0) (.inr 0)
    have hside : ∀ {x y : Fin 2 ⊕ Fin 3},
        (completeBipartiteGraph (Fin 2) (Fin 3)).eccentricGraph.Walk x y →
        (∃ i, x = .inl i) → ∃ j, y = .inl j := by
      intro x y q hx
      induction q with
      | nil => exact hx
      | @cons a b c hab _ ih =>
        rw [heq] at hab
        rcases hx with ⟨i, rfl⟩
        rcases b with i' | j'
        · exact ih ⟨i', rfl⟩
        · exact False.elim (hab.2 (by simp))
    rcases hside w ⟨0, rfl⟩ with ⟨_, h⟩
    cases h
  · rw [heq, isBipartite_iff_not_exists_odd_isCycle] at hbip
    have h01 : (completeBipartiteGraph (Fin 2) (Fin 3))ᶜ.Adj (.inr 0) (.inr 1) := by simp
    have h12 : (completeBipartiteGraph (Fin 2) (Fin 3))ᶜ.Adj (.inr 1) (.inr 2) := by simp
    have h20 : (completeBipartiteGraph (Fin 2) (Fin 3))ᶜ.Adj (.inr 2) (.inr 0) := by simp
    let w : (completeBipartiteGraph (Fin 2) (Fin 3))ᶜ.Walk (.inr 0) (.inr 0) :=
      Walk.cons h01 (Walk.cons h12 (Walk.cons h20 .nil))
    have hcyc : w.IsCycle := by
      rw [Walk.isCycle_iff_isPath_tail_and_le_length]
      refine ⟨?_, by simp [w]⟩
      rw [Walk.isPath_def]
      simp [w]
    exact hbip ⟨.inr 0, w, hcyc, by simp only [w, Walk.length_cons, Walk.length_nil]; decide⟩

/-- Sharpness of constant eccentricity in Akiyama–Ando–Avis: on `pathGraph 3 □ pathGraph 3`,
`(pathGraph 3 □ pathGraph 3).eccentricGraph` differs from
`(pathGraph 3).eccentricGraph.tensorProd (pathGraph 3).eccentricGraph`. -/
theorem eccentricGraph_boxProd_pathGraph_three_ne_tensorProd :
    (pathGraph 3 □ pathGraph 3).eccentricGraph ≠
      (pathGraph 3).eccentricGraph.tensorProd (pathGraph 3).eccentricGraph := by
  intro heq
  have hadj_r : ((pathGraph 3).eccentricGraph.tensorProd (pathGraph 3).eccentricGraph).Adj
      (0, 1) (1, 0) := by
    rw [tensorProd_adj, eccentricGraph_adj, eccentricGraph_adj,
      isEccentricTo_pathGraph_iff (by decide), isEccentricTo_pathGraph_iff (by decide)]
    decide
  have hadj_l : (pathGraph 3 □ pathGraph 3).eccentricGraph.Adj (0, 1) (1, 0) := heq ▸ hadj_r
  rw [eccentricGraph_adj, isEccentricTo_boxProd_iff, isEccentricTo_boxProd_iff,
    isEccentricTo_pathGraph_iff (by decide), isEccentricTo_pathGraph_iff (by decide)] at hadj_l
  revert hadj_l
  decide

end Witnesses

end SimpleGraph
