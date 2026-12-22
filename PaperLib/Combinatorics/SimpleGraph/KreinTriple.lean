/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SimpleGraph.IntersectionNumber

/-!
# Triple Intersection Numbers and Krein Parameters of Distance-Regular Graphs

This module develops the theory of triple intersection numbers and Krein vanishing conditions
for finite distance-regular simple graphs:

- `SimpleGraph.tripleIntersectionCount`: the count
  $\begin{bmatrix} u & v & w \\ i & j & h \end{bmatrix}$
  $= |\Gamma_i(u) \cap \Gamma_j(v) \cap \Gamma_h(w)|$
  of vertices at prescribed distances $i, j, h$ from three vertices $u, v, w$.
- Permutation symmetries, boundary evaluations at distance $0$, triangle-inequality vanishing,
  bipartite parity vanishing, and linear Diophantine line-sum identities over intersection
  numbers $p^l_{ab}$.
- `SimpleGraph.kreinParam` ($q^h_{ij}$), `SimpleGraph.kreinTripleSum`, and the Coolsaet–Jurišić
  characterization (`SimpleGraph.IsBoseMesnerBasis.kreinParam_eq_zero_iff`):
  $q^h_{ij} = 0$ iff $\sum_{r,s,t=0}^{\rho} Q_{ri} Q_{sj} Q_{th}
  \begin{bmatrix} u & v & w \\ r & s & t \end{bmatrix} = 0$
  for all $u, v, w \in V$.

## References

- A. E. Brouwer, A. M. Cohen, A. Neumaier, *Distance-Regular Graphs*, Springer-Verlag, 1989,
  Theorem 2.3.2.
- K. Coolsaet, A. Jurišić, *Using equality in the Krein conditions to prove nonexistence of
  certain distance-regular graphs*, J. Combin. Theory Ser. A 115 (2008), 1086–1095, Theorem 3.
* Janoš Vidali, *Using symbolic computation to prove nonexistence of distance-regular graphs*,
  arXiv:1803.10797 (2018) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace SimpleGraph

variable {V : Type*}

/-! ### 1. Triple Intersection Numbers and Combinatorial Identities -/

/-- The triple intersection number $\begin{bmatrix} u & v & w \\ i & j & h \end{bmatrix}$ of a
simple graph $G$, defined as the number of vertices $z$ at extended distances $i, j, h$ from
$u, v, w$ respectively. -/
noncomputable def tripleIntersectionCount (G : SimpleGraph V) (u v w : V) (i j h : ℕ) : ℕ :=
  ((G.distSphere u i ∩ G.distSphere v j) ∩ G.distSphere w h).ncard

@[simp]
theorem tripleIntersectionCount_def (G : SimpleGraph V) (u v w : V) (i j h : ℕ) :
    G.tripleIntersectionCount u v w i j h =
      ((G.distSphere u i ∩ G.distSphere v j) ∩ G.distSphere w h).ncard :=
  rfl

/-- Finite-type cardinality formula for `tripleIntersectionCount`. -/
theorem tripleIntersectionCount_eq_card [Fintype V] (G : SimpleGraph V) (u v w : V) (i j h : ℕ) :
    G.tripleIntersectionCount u v w i j h =
      (Finset.univ.filter fun z : V ↦
        G.edist u z = (i : ℕ∞) ∧ G.edist v z = (j : ℕ∞) ∧ G.edist w z = (h : ℕ∞)).card := by
  classical
  rw [tripleIntersectionCount_def, ← Set.ncard_coe_finset]
  congr 1
  ext z
  simp [mem_distSphere, and_assoc]

/-- Swapping the first two vertices and distance indices preserves `tripleIntersectionCount`. -/
theorem tripleIntersectionCount_swap_left (G : SimpleGraph V) (u v w : V) (i j h : ℕ) :
    G.tripleIntersectionCount u v w i j h = G.tripleIntersectionCount v u w j i h := by
  simp only [tripleIntersectionCount_def]
  congr 1
  ext z
  simp only [Set.mem_inter_iff]
  tauto

/-- Swapping the last two vertices and distance indices preserves `tripleIntersectionCount`. -/
theorem tripleIntersectionCount_swap_right (G : SimpleGraph V) (u v w : V) (i j h : ℕ) :
    G.tripleIntersectionCount u v w i j h = G.tripleIntersectionCount u w v i h j := by
  simp only [tripleIntersectionCount_def]
  congr 1
  ext z
  simp only [Set.mem_inter_iff]
  tauto

/-- In a connected graph, $\begin{bmatrix} u & v & w \\ 0 & j & h \end{bmatrix}$ equals $1$ if
$\mathrm{dist}(u, v) = j$ and $\mathrm{dist}(u, w) = h$, and $0$ otherwise. -/
theorem Connected.tripleIntersectionCount_zero_left {G : SimpleGraph V} (hG : G.Connected)
    (u v w : V) (j h : ℕ) :
    G.tripleIntersectionCount u v w 0 j h =
      if G.dist u v = j ∧ G.dist u w = h then 1 else 0 := by
  rw [tripleIntersectionCount_def]
  have h0 : G.distSphere u 0 = {u} := by
    ext z
    simp [eq_comm]
  rw [h0]
  by_cases hcond : G.dist u v = j ∧ G.dist u w = h
  · rw [ite_eq_left hcond]
    have hset : (({u} ∩ G.distSphere v j) ∩ G.distSphere w h) = {u} := by
      ext z
      simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
      constructor
      · exact fun hz ↦ hz.1.1
      · rintro rfl
        refine ⟨⟨rfl, ?_⟩, ?_⟩
        · rw [hG.mem_distSphere_iff, dist_comm]; exact hcond.1
        · rw [hG.mem_distSphere_iff, dist_comm]; exact hcond.2
    rw [hset, Set.ncard_singleton]
  · rw [ite_eq_right hcond]
    have hemp : (({u} ∩ G.distSphere v j) ∩ G.distSphere w h) = ∅ := by
      ext z
      simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
      rintro ⟨⟨rfl, hv⟩, hw⟩
      rw [hG.mem_distSphere_iff, dist_comm] at hv hw
      exact hcond ⟨hv, hw⟩
    rw [hemp, Set.ncard_empty]

/-- In a connected graph, $\begin{bmatrix} u & v & w \\ i & 0 & h \end{bmatrix}$ equals $1$ if
$\mathrm{dist}(v, u) = i$ and $\mathrm{dist}(v, w) = h$, and $0$ otherwise. -/
theorem Connected.tripleIntersectionCount_zero_mid {G : SimpleGraph V} (hG : G.Connected)
    (u v w : V) (i h : ℕ) :
    G.tripleIntersectionCount u v w i 0 h =
      if G.dist v u = i ∧ G.dist v w = h then 1 else 0 := by
  rw [tripleIntersectionCount_swap_left, hG.tripleIntersectionCount_zero_left]

/-- In a connected graph, $\begin{bmatrix} u & v & w \\ i & j & 0 \end{bmatrix}$ equals $1$ if
$\mathrm{dist}(w, u) = i$ and $\mathrm{dist}(w, v) = j$, and $0$ otherwise. -/
theorem Connected.tripleIntersectionCount_zero_right {G : SimpleGraph V} (hG : G.Connected)
    (u v w : V) (i j : ℕ) :
    G.tripleIntersectionCount u v w i j 0 =
      if G.dist w u = i ∧ G.dist w v = j then 1 else 0 := by
  rw [tripleIntersectionCount_swap_right, hG.tripleIntersectionCount_zero_mid]

/-- Triangle-inequality vanishing for `tripleIntersectionCount` on the `(u, v)` pair: if
`i + j < G.dist u v`, `G.dist u v + j < i`, or `G.dist u v + i < j`, then
$\begin{bmatrix} u & v & w \\ i & j & h \end{bmatrix} = 0$. -/
theorem Connected.tripleIntersectionCount_eq_zero_of_not_triangle {G : SimpleGraph V}
    (hG : G.Connected) (u v w : V) {i j : ℕ} (h : ℕ)
    (htri : i + j < G.dist u v ∨ G.dist u v + j < i ∨ G.dist u v + i < j) :
    G.tripleIntersectionCount u v w i j h = 0 := by
  have hemp : ((G.distSphere u i ∩ G.distSphere v j) ∩ G.distSphere w h) = ∅ := by
    ext z
    simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
    rintro ⟨⟨hu, hv⟩, _⟩
    rw [hG.mem_distSphere_iff] at hu hv
    have h1 := hG.dist_triangle (u := u) (v := z) (w := v)
    have h2 := hG.dist_triangle (u := u) (v := v) (w := z)
    have h3 := hG.dist_triangle (u := v) (v := u) (w := z)
    rw [dist_comm (u := z) (v := v)] at h1
    rw [dist_comm (u := v) (v := u)] at h3
    omega
  rw [tripleIntersectionCount_def, hemp, Set.ncard_empty]

/-- Bipartite distance-parity additivity: in a distance-regular graph with $a_l = 0$ for all $l$,
$\mathrm{dist}(x, z) \equiv \mathrm{dist}(x, y) + \mathrm{dist}(y, z) \pmod 2$. -/
theorem IsDistanceRegular.dist_parity_of_bipartite [Fintype V] {G : SimpleGraph V} {k ρ : ℕ}
    {arr : IntersectionArray ρ} (hG : G.IsDistanceRegular k ρ arr)
    (hbip : ∀ l, arr.aVal k l = 0) (x y z : V) :
    G.dist x z % 2 = (G.dist x y + G.dist y z) % 2 := by
  obtain ⟨p, hp⟩ := (hG.connected y z).exists_walk_length_eq_dist
  revert hp
  induction p with
  | nil => intro _; simp
  | @cons y y' z' hadj q ih =>
    intro hp
    have hd_succ : G.dist y z' = G.dist y' z' + 1 := by
      have hle : G.dist y z' ≤ G.dist y' z' + 1 := by
        calc G.dist y z' ≤ G.dist y y' + G.dist y' z' :=
              hG.connected.dist_triangle (u := y) (v := y') (w := z')
          _ = 1 + G.dist y' z' := by rw [G.dist_eq_one_iff_adj.mpr hadj]
          _ = G.dist y' z' + 1 := Nat.add_comm 1 _
      have hlen : (Walk.cons hadj q).length = q.length + 1 := rfl
      have hq_le : G.dist y' z' ≤ q.length := dist_le q
      omega
    have hstep : G.dist x y' % 2 = (G.dist x y + 1) % 2 := by
      have hle1 : G.dist x y' ≤ G.dist x y + 1 := by
        calc G.dist x y' ≤ G.dist x y + G.dist y y' :=
              hG.connected.dist_triangle (u := x) (v := y) (w := y')
          _ = G.dist x y + 1 := by rw [G.dist_eq_one_iff_adj.mpr hadj]
      have hle2 : G.dist x y ≤ G.dist x y' + 1 := by
        calc G.dist x y ≤ G.dist x y' + G.dist y' y :=
              hG.connected.dist_triangle (u := x) (v := y') (w := y)
          _ = G.dist x y' + 1 := by rw [G.dist_eq_one_iff_adj.mpr hadj.symm]
      have hne : G.dist x y' ≠ G.dist x y := by
        intro heq
        have hmem : y' ∈ G.neighborSet y ∩ G.distSphere x (G.dist x y) := by
          refine ⟨hadj, ?_⟩
          rw [hG.connected.mem_distSphere_iff]
          exact heq
        have hpos : 0 < G.neighborSphereCount x y (G.dist x y) := by
          rw [neighborSphereCount_def]
          exact (Set.ncard_pos (Set.toFinite _)).mpr ⟨y', hmem⟩
        have ha := hG.aVal_spec (u := x) (v := y) (l := G.dist x y) rfl
        rw [hbip] at ha
        omega
      omega
    have hp_q : q.length = G.dist y' z' := by
      rw [Walk.length_cons, hd_succ] at hp
      exact Nat.succ.inj hp
    have hrec := ih hp_q
    omega

/-- In a bipartite distance-regular graph ($\forall l,\; a_l = 0$), $\begin{bmatrix} u & v & w \\
i & j & h \end{bmatrix} = 0$ unless $(i + j) \equiv \mathrm{dist}(u, v)$,
$(i + h) \equiv \mathrm{dist}(u, w)$, and $(j + h) \equiv \mathrm{dist}(v, w) \pmod 2$. -/
theorem IsDistanceRegular.tripleIntersectionCount_eq_zero_of_bipartite [Fintype V]
    {G : SimpleGraph V} {k ρ : ℕ} {arr : IntersectionArray ρ} (hG : G.IsDistanceRegular k ρ arr)
    (hbip : ∀ l, arr.aVal k l = 0) (u v w : V) (i j h : ℕ)
    (hpar : (i + j) % 2 ≠ G.dist u v % 2 ∨
            (i + h) % 2 ≠ G.dist u w % 2 ∨
            (j + h) % 2 ≠ G.dist v w % 2) :
    G.tripleIntersectionCount u v w i j h = 0 := by
  have hemp : ((G.distSphere u i ∩ G.distSphere v j) ∩ G.distSphere w h) = ∅ := by
    ext z
    simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
    rintro ⟨⟨hu, hv⟩, hw⟩
    rw [hG.connected.mem_distSphere_iff] at hu hv hw
    have puv := hG.dist_parity_of_bipartite hbip u z v
    have puw := hG.dist_parity_of_bipartite hbip u z w
    have pvw := hG.dist_parity_of_bipartite hbip v z w
    rw [dist_comm (u := z) (v := v), hu, hv] at puv
    rw [dist_comm (u := z) (v := w), hu, hw] at puw
    rw [dist_comm (u := z) (v := w), hv, hw] at pvw
    omega
  rw [tripleIntersectionCount_def, hemp, Set.ncard_empty]

private lemma card_inter_distSphere_eq_sum [Fintype V] {G : SimpleGraph V} {k ρ : ℕ}
    {arr : IntersectionArray ρ} (hG : G.IsDistanceRegular k ρ arr)
    (u v w : V) (j h : ℕ) :
    G.commonSphereCount v w j h =
      ∑ i ∈ Finset.range (ρ + 1), G.tripleIntersectionCount u v w i j h := by
  classical
  have hcoe : ((G.distSphere v j ∩ G.distSphere w h).toFinset : Set V) =
      G.distSphere v j ∩ G.distSphere w h := Set.coe_toFinset _
  rw [commonSphereCount_def, ← hcoe, Set.ncard_coe_finset]
  simp_rw [tripleIntersectionCount_eq_card]
  have hpart : (G.distSphere v j ∩ G.distSphere w h).toFinset =
      (Finset.range (ρ + 1)).biUnion fun i ↦
        Finset.univ.filter fun z : V ↦
          G.edist u z = (i : ℕ∞) ∧ G.edist v z = (j : ℕ∞) ∧ G.edist w z = (h : ℕ∞) := by
    ext z
    simp only [Set.mem_toFinset, Set.mem_inter_iff, mem_distSphere, Finset.mem_biUnion,
      Finset.mem_range, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hv, hw⟩
      have hle : G.dist u z ≤ ρ := by
        have h1 := hG.connected.dist_le_diam_of_finite u z
        rwa [hG.diam_eq] at h1
      refine ⟨G.dist u z, Nat.lt_succ_of_le hle, ?_, hv, hw⟩
      exact mem_distSphere.mp (hG.connected.mem_distSphere_iff.mpr rfl)
    · rintro ⟨i, _, _, hv, hw⟩
      exact ⟨hv, hw⟩
  rw [hpart, Finset.card_biUnion]
  intro i₁ _ i₂ _ hne
  rw [Function.onFun, Finset.disjoint_left]
  intro z hz1 hz2
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz1 hz2
  have heq : (i₁ : ℕ∞) = (i₂ : ℕ∞) := hz1.1.symm.trans hz2.1
  exact hne (Nat.cast_injective heq)

/-- First line-sum identity: summing $\begin{bmatrix} u & v & w \\ i & j & h \end{bmatrix}$ over
$0 \le i \le \rho$ gives $p^{\mathrm{dist}(v, w)}_{j, h}$. -/
theorem IsDistanceRegular.sum_tripleIntersectionCount_left [Fintype V] {G : SimpleGraph V}
    {k ρ : ℕ} {arr : IntersectionArray ρ} (hG : G.IsDistanceRegular k ρ arr)
    (u v w : V) {j h : ℕ} (hj : j ≤ ρ) (hh : h ≤ ρ) :
    ∑ i ∈ Finset.range (ρ + 1), G.tripleIntersectionCount u v w i j h =
      arr.intersectionNumber k (G.dist v w) j h := by
  rw [← card_inter_distSphere_eq_sum hG u v w j h]
  exact hG.commonSphereCount_eq (u := v) (v := w) (h := G.dist v w) rfl hj hh

/-- Rational version of `sum_tripleIntersectionCount_left`. -/
theorem IsDistanceRegular.sum_tripleIntersectionCount_left_rat [Fintype V] {G : SimpleGraph V}
    {k ρ : ℕ} {arr : IntersectionArray ρ} (hG : G.IsDistanceRegular k ρ arr)
    (u v w : V) {j h : ℕ} (hj : j ≤ ρ) (hh : h ≤ ρ) :
    ∑ i ∈ Finset.range (ρ + 1), (G.tripleIntersectionCount u v w i j h : ℚ) =
      arr.intersectionNumberQ k (G.dist v w) j h := by
  have hcast : ((∑ i ∈ Finset.range (ρ + 1), G.tripleIntersectionCount u v w i j h : ℕ) : ℚ) =
      (G.commonSphereCount v w j h : ℚ) := by
    exact_mod_cast (card_inter_distSphere_eq_sum hG u v w j h).symm
  rw [Nat.cast_sum] at hcast
  exact hcast.trans (hG.commonSphereCount_cast_eq (u := v) (v := w) (h := G.dist v w) rfl hj hh)

/-- Second line-sum identity: summing $\begin{bmatrix} u & v & w \\ i & j & h \end{bmatrix}$ over
$0 \le j \le \rho$ gives $p^{\mathrm{dist}(u, w)}_{i, h}$. -/
theorem IsDistanceRegular.sum_tripleIntersectionCount_mid [Fintype V] {G : SimpleGraph V}
    {k ρ : ℕ} {arr : IntersectionArray ρ} (hG : G.IsDistanceRegular k ρ arr)
    (u v w : V) {i h : ℕ} (hi : i ≤ ρ) (hh : h ≤ ρ) :
    ∑ j ∈ Finset.range (ρ + 1), (G.tripleIntersectionCount u v w i j h : ℚ) =
      arr.intersectionNumberQ k (G.dist u w) i h := by
  simp_rw [tripleIntersectionCount_swap_left G u v w i _ h]
  exact hG.sum_tripleIntersectionCount_left_rat v u w hi hh

/-- Third line-sum identity: summing $\begin{bmatrix} u & v & w \\ i & j & h \end{bmatrix}$ over
$0 \le h \le \rho$ gives $p^{\mathrm{dist}(u, v)}_{i, j}$. -/
theorem IsDistanceRegular.sum_tripleIntersectionCount_right [Fintype V] {G : SimpleGraph V}
    {k ρ : ℕ} {arr : IntersectionArray ρ} (hG : G.IsDistanceRegular k ρ arr)
    (u v w : V) {i j : ℕ} (hi : i ≤ ρ) (hj : j ≤ ρ) :
    ∑ h ∈ Finset.range (ρ + 1), (G.tripleIntersectionCount u v w i j h : ℚ) =
      arr.intersectionNumberQ k (G.dist u v) i j := by
  simp_rw [tripleIntersectionCount_swap_right G u v w i j _]
  exact hG.sum_tripleIntersectionCount_mid u w v hi hj

/-! ### 2. Krein Parameters and the Coolsaet–Jurišić Vanishing Theorem -/

/-- The Krein parameter $q^h_{ij}$ of a Bose–Mesner basis $(E, P, Q)$, defined by
$q^h_{ij} = \frac{|V|}{Q_{0, h}} \sum_{u, v \in V} (E_i)_{uv} (E_j)_{uv} (E_h)_{uv}$,
so that the Hadamard product satisfies $E_i \circ E_j = |V|^{-1} \sum_{h=0}^{\rho} q^h_{ij} E_h$. -/
noncomputable def kreinParam [Fintype V] (_G : SimpleGraph V) (ρ : ℕ)
    (E : Fin (ρ + 1) → Matrix V V ℝ) (Q : Fin (ρ + 1) → Fin (ρ + 1) → ℝ)
    (i j h : Fin (ρ + 1)) : ℝ :=
  ((Fintype.card V : ℝ) / Q ⟨0, Nat.zero_lt_succ ρ⟩ h) *
    ∑ u : V, ∑ v : V, E i u v * E j u v * E h u v

@[simp]
theorem kreinParam_def [Fintype V] (G : SimpleGraph V) (ρ : ℕ)
    (E : Fin (ρ + 1) → Matrix V V ℝ) (Q : Fin (ρ + 1) → Fin (ρ + 1) → ℝ)
    (i j h : Fin (ρ + 1)) :
    G.kreinParam ρ E Q i j h =
      ((Fintype.card V : ℝ) / Q ⟨0, Nat.zero_lt_succ ρ⟩ h) *
        ∑ u : V, ∑ v : V, E i u v * E j u v * E h u v :=
  rfl

/-- The Coolsaet–Jurišić triple sum
$\sum_{r, s, t = 0}^{\rho} Q_{ri} Q_{sj} Q_{th}
\begin{bmatrix} u & v & w \\ r & s & t \end{bmatrix}$. -/
noncomputable def kreinTripleSum (G : SimpleGraph V) (ρ : ℕ)
    (Q : Fin (ρ + 1) → Fin (ρ + 1) → ℝ) (u v w : V) (i j h : Fin (ρ + 1)) : ℝ :=
  ∑ r : Fin (ρ + 1), ∑ s : Fin (ρ + 1), ∑ t : Fin (ρ + 1),
    Q r i * Q s j * Q t h * (G.tripleIntersectionCount u v w r.val s.val t.val : ℝ)

@[simp]
theorem kreinTripleSum_def (G : SimpleGraph V) (ρ : ℕ)
    (Q : Fin (ρ + 1) → Fin (ρ + 1) → ℝ) (u v w : V) (i j h : Fin (ρ + 1)) :
    G.kreinTripleSum ρ Q u v w i j h =
      ∑ r : Fin (ρ + 1), ∑ s : Fin (ρ + 1), ∑ t : Fin (ρ + 1),
        Q r i * Q s j * Q t h * (G.tripleIntersectionCount u v w r.val s.val t.val : ℝ) :=
  rfl

namespace IsBoseMesnerBasis

/-- Explicit eigenmatrix formula for Krein parameters of a distance-regular graph:
$q^l_{ij} = |V|^{-1} \sum_{r = 0}^{\rho} Q_{ri} Q_{rj} P_{lr}$. -/
theorem kreinParam_eq_sum_Q_mul_P [Fintype V] {G : SimpleGraph V} {k ρ : ℕ}
    {arr : IntersectionArray ρ} (hG : G.IsDistanceRegular k ρ arr)
    {E : Fin (ρ + 1) → Matrix V V ℝ} {P Q : Fin (ρ + 1) → Fin (ρ + 1) → ℝ}
    (h : G.IsBoseMesnerBasis ρ E P Q) (i j l : Fin (ρ + 1)) :
    G.kreinParam ρ E Q i j l =
      ((Fintype.card V : ℝ)⁻¹) * ∑ r : Fin (ρ + 1), Q r i * Q r j * P l r := by
  have _ : Nonempty V := h.connected.nonempty
  have hcard_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hcard_ne : (Fintype.card V : ℝ) ≠ 0 := hcard_pos.ne'
  obtain ⟨u₀⟩ := (inferInstance : Nonempty V)
  have hm_pos : 0 < Q ⟨0, Nat.zero_lt_succ ρ⟩ l := h.Q_zero_row_pos l
  have hm_ne : Q ⟨0, Nat.zero_lt_succ ρ⟩ l ≠ 0 := hm_pos.ne'
  have hsum3 : (Fintype.card V : ℝ) ^ 3 * ∑ x : V, ∑ y : V, E i x y * E j x y * E l x y =
      (Fintype.card V : ℝ) * Q ⟨0, Nat.zero_lt_succ ρ⟩ l *
        ∑ r : Fin (ρ + 1), Q r i * Q r j * P l r := by
    have hexp : ∀ x y : V,
        ((Fintype.card V : ℝ) * E i x y) * ((Fintype.card V : ℝ) * E j x y) *
          ((Fintype.card V : ℝ) * E l x y) =
          ∑ r : Fin (ρ + 1), (Q r i * Q r j * Q r l) * G.distMatrix r.val x y := by
      intro x y
      have hi := congrFun (congrFun (h.card_smul_idemp_eq_sum i) x) y
      have hj := congrFun (congrFun (h.card_smul_idemp_eq_sum j) x) y
      have hl := congrFun (congrFun (h.card_smul_idemp_eq_sum l) x) y
      simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul] at hi hj hl
      rw [hi, hj, hl, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Finset.mul_sum, Finset.sum_eq_single r]
      · rw [Finset.mul_sum, Finset.sum_eq_single r]
        · dsimp only [distMatrix_apply]; split_ifs <;> ring
        · intro t _ htr
          dsimp only [distMatrix_apply]
          by_cases hxr : G.edist x y = (r.val : ℕ∞)
          · have hxt : G.edist x y ≠ (t.val : ℕ∞) := by
              rw [hxr]; exact fun hc ↦ htr (Fin.ext (Nat.cast_injective hc.symm))
            rw [ite_eq_left hxr, ite_eq_right hxt]; ring
          · rw [ite_eq_right hxr]; ring
        · intro hm; exact (hm (Finset.mem_univ r)).elim
      · intro s _ hsr
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_eq_zero fun t _ ↦ ?_
        dsimp only [distMatrix_apply]
        by_cases hxr : G.edist x y = (r.val : ℕ∞)
        · have hxs : G.edist x y ≠ (s.val : ℕ∞) := by
            rw [hxr]; exact fun hc ↦ hsr (Fin.ext (Nat.cast_injective hc.symm))
          rw [ite_eq_left hxr, ite_eq_right hxs]; ring
        · rw [ite_eq_right hxr]; ring
      · intro hm; exact (hm (Finset.mem_univ r)).elim
    calc (Fintype.card V : ℝ) ^ 3 * ∑ x : V, ∑ y : V, E i x y * E j x y * E l x y
        = ∑ x : V, ∑ y : V,
            ((Fintype.card V : ℝ) * E i x y) * ((Fintype.card V : ℝ) * E j x y) *
              ((Fintype.card V : ℝ) * E l x y) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ ↦ by ring
      _ = ∑ x : V, ∑ y : V,
            ∑ r : Fin (ρ + 1), (Q r i * Q r j * Q r l) * G.distMatrix r.val x y := by
          simp_rw [hexp]
      _ = ∑ x : V, ∑ r : Fin (ρ + 1), ∑ y : V,
            (Q r i * Q r j * Q r l) * G.distMatrix r.val x y := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [Finset.sum_comm]
      _ = ∑ r : Fin (ρ + 1), ∑ x : V, ∑ y : V,
            (Q r i * Q r j * Q r l) * G.distMatrix r.val x y := by
          rw [Finset.sum_comm]
      _ = ∑ r : Fin (ρ + 1), (Q r i * Q r j * Q r l) *
            ∑ x : V, ∑ y : V, G.distMatrix r.val x y := by
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [Finset.mul_sum]
      _ = ∑ r : Fin (ρ + 1), (Q r i * Q r j * Q r l) *
            ((Fintype.card V : ℝ) * ((G.distSphereFinset u₀ r.val).card : ℝ)) := by
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          congr 1
          have hrow : ∀ x : V, (∑ y : V, G.distMatrix r.val x y) =
              ((G.distSphereFinset u₀ r.val).card : ℝ) := by
            intro x
            have hf : ∑ y : V, G.distMatrix r.val x y =
                ((G.distSphereFinset x r.val).card : ℝ) := by
              classical
              rw [Finset.card_eq_sum_ones, Nat.cast_sum]
              simp only [Nat.cast_one]
              have hsum : (∑ y ∈ G.distSphereFinset x r.val, (1 : ℝ)) =
                  ∑ y : V, if y ∈ G.distSphereFinset x r.val then (1 : ℝ) else 0 := by
                rw [Finset.sum_ite_mem, Finset.univ_inter]
              rw [hsum]
              refine Finset.sum_congr rfl fun y _ ↦ ?_
              simp [distMatrix_apply, mem_distSphereFinset]
            rw [hf, hG.card_distSphereFinset_eq_of_le_diam x (Nat.lt_succ_iff.mp r.isLt),
              ← hG.card_distSphereFinset_eq_of_le_diam u₀ (Nat.lt_succ_iff.mp r.isLt)]
          simp_rw [hrow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = (Fintype.card V : ℝ) * Q ⟨0, Nat.zero_lt_succ ρ⟩ l *
            ∑ r : Fin (ρ + 1), Q r i * Q r j * P l r := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          have hQ := h.Q_mul_sphere_card hG u₀ l r
          calc (Q r i * Q r j * Q r l) *
                ((Fintype.card V : ℝ) * ((G.distSphereFinset u₀ r.val).card : ℝ))
              = (Fintype.card V : ℝ) * (Q r i * Q r j) *
                  (Q r l * ((G.distSphereFinset u₀ r.val).card : ℝ)) := by ring
            _ = (Fintype.card V : ℝ) * (Q r i * Q r j) *
                  (Q ⟨0, Nat.zero_lt_succ ρ⟩ l * P l r) := by rw [hQ]
            _ = (Fintype.card V : ℝ) * Q ⟨0, Nat.zero_lt_succ ρ⟩ l *
                  (Q r i * Q r j * P l r) := by ring
  dsimp only [kreinParam]
  have hmul_eq : ((Fintype.card V : ℝ) ^ 2 * Q ⟨0, Nat.zero_lt_succ ρ⟩ l) *
      (((Fintype.card V : ℝ) / Q ⟨0, Nat.zero_lt_succ ρ⟩ l) *
        ∑ x : V, ∑ y : V, E i x y * E j x y * E l x y) =
      ((Fintype.card V : ℝ) ^ 2 * Q ⟨0, Nat.zero_lt_succ ρ⟩ l) *
      (((Fintype.card V : ℝ)⁻¹) * ∑ r : Fin (ρ + 1), Q r i * Q r j * P l r) := by
    calc ((Fintype.card V : ℝ) ^ 2 * Q ⟨0, Nat.zero_lt_succ ρ⟩ l) *
          (((Fintype.card V : ℝ) / Q ⟨0, Nat.zero_lt_succ ρ⟩ l) *
            ∑ x : V, ∑ y : V, E i x y * E j x y * E l x y)
        = (Q ⟨0, Nat.zero_lt_succ ρ⟩ l / Q ⟨0, Nat.zero_lt_succ ρ⟩ l) *
            ((Fintype.card V : ℝ) ^ 3 * ∑ x : V, ∑ y : V, E i x y * E j x y * E l x y) := by
          ring
      _ = 1 * ((Fintype.card V : ℝ) * Q ⟨0, Nat.zero_lt_succ ρ⟩ l *
            ∑ r : Fin (ρ + 1), Q r i * Q r j * P l r) := by
          rw [div_self hm_ne, hsum3]
      _ = ((Fintype.card V : ℝ) ^ 2 * Q ⟨0, Nat.zero_lt_succ ρ⟩ l) *
            (((Fintype.card V : ℝ)⁻¹) * ∑ r : Fin (ρ + 1), Q r i * Q r j * P l r) := by
          have hinv : (Fintype.card V : ℝ) ^ 2 * ((Fintype.card V : ℝ)⁻¹) =
              (Fintype.card V : ℝ) := by
            rw [sq, mul_assoc, mul_inv_cancel₀ hcard_ne, mul_one]
          calc 1 * ((Fintype.card V : ℝ) * Q ⟨0, Nat.zero_lt_succ ρ⟩ l *
                ∑ r : Fin (ρ + 1), Q r i * Q r j * P l r)
              = ((Fintype.card V : ℝ) ^ 2 * ((Fintype.card V : ℝ)⁻¹)) *
                  Q ⟨0, Nat.zero_lt_succ ρ⟩ l *
                  ∑ r : Fin (ρ + 1), Q r i * Q r j * P l r := by rw [one_mul, hinv]
            _ = ((Fintype.card V : ℝ) ^ 2 * Q ⟨0, Nat.zero_lt_succ ρ⟩ l) *
                  (((Fintype.card V : ℝ)⁻¹) * ∑ r : Fin (ρ + 1), Q r i * Q r j * P l r) := by
                ring
  exact mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 hcard_ne) hm_ne) hmul_eq

/-- Hadamard (entrywise) product expansion of primitive idempotents:
$(E_i)_{uv} (E_j)_{uv} = |V|^{-1} \sum_{h = 0}^{\rho} q^h_{ij} (E_h)_{uv}$. -/
theorem hadamard_idemp [Fintype V] {G : SimpleGraph V} {k ρ : ℕ}
    {arr : IntersectionArray ρ} (hG : G.IsDistanceRegular k ρ arr)
    {E : Fin (ρ + 1) → Matrix V V ℝ} {P Q : Fin (ρ + 1) → Fin (ρ + 1) → ℝ}
    (h : G.IsBoseMesnerBasis ρ E P Q) (i j : Fin (ρ + 1)) (u v : V) :
    E i u v * E j u v =
      ((Fintype.card V : ℝ)⁻¹) * ∑ l : Fin (ρ + 1), G.kreinParam ρ E Q i j l * E l u v := by
  have _ : Nonempty V := h.connected.nonempty
  have hcard_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hcard_ne : (Fintype.card V : ℝ) ≠ 0 := hcard_pos.ne'
  obtain ⟨u₀⟩ := (inferInstance : Nonempty V)
  have hkrein_formula : ∀ l : Fin (ρ + 1),
      G.kreinParam ρ E Q i j l =
        ((Fintype.card V : ℝ)⁻¹) * ∑ r : Fin (ρ + 1), Q r i * Q r j * P l r := by
    intro l
    have hm_pos : 0 < Q ⟨0, Nat.zero_lt_succ ρ⟩ l := h.Q_zero_row_pos l
    have hm_ne : Q ⟨0, Nat.zero_lt_succ ρ⟩ l ≠ 0 := hm_pos.ne'
    have hsum3 : (Fintype.card V : ℝ) ^ 3 * ∑ x : V, ∑ y : V, E i x y * E j x y * E l x y =
        (Fintype.card V : ℝ) * Q ⟨0, Nat.zero_lt_succ ρ⟩ l *
          ∑ r : Fin (ρ + 1), Q r i * Q r j * P l r := by
      have hexp : ∀ x y : V,
          ((Fintype.card V : ℝ) * E i x y) * ((Fintype.card V : ℝ) * E j x y) *
            ((Fintype.card V : ℝ) * E l x y) =
            ∑ r : Fin (ρ + 1), (Q r i * Q r j * Q r l) * G.distMatrix r.val x y := by
        intro x y
        have hi := congrFun (congrFun (h.card_smul_idemp_eq_sum i) x) y
        have hj := congrFun (congrFun (h.card_smul_idemp_eq_sum j) x) y
        have hl := congrFun (congrFun (h.card_smul_idemp_eq_sum l) x) y
        simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul] at hi hj hl
        rw [hi, hj, hl, Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [Finset.mul_sum, Finset.sum_eq_single r]
        · rw [Finset.mul_sum, Finset.sum_eq_single r]
          · dsimp only [distMatrix_apply]; split_ifs <;> ring
          · intro t _ htr
            dsimp only [distMatrix_apply]
            by_cases hxr : G.edist x y = (r.val : ℕ∞)
            · have hxt : G.edist x y ≠ (t.val : ℕ∞) := by
                rw [hxr]; exact fun hc ↦ htr (Fin.ext (Nat.cast_injective hc.symm))
              rw [ite_eq_left hxr, ite_eq_right hxt]; ring
            · rw [ite_eq_right hxr]; ring
          · intro hm; exact (hm (Finset.mem_univ r)).elim
        · intro s _ hsr
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_eq_zero fun t _ ↦ ?_
          dsimp only [distMatrix_apply]
          by_cases hxr : G.edist x y = (r.val : ℕ∞)
          · have hxs : G.edist x y ≠ (s.val : ℕ∞) := by
              rw [hxr]; exact fun hc ↦ hsr (Fin.ext (Nat.cast_injective hc.symm))
            rw [ite_eq_left hxr, ite_eq_right hxs]; ring
          · rw [ite_eq_right hxr]; ring
        · intro hm; exact (hm (Finset.mem_univ r)).elim
      calc (Fintype.card V : ℝ) ^ 3 * ∑ x : V, ∑ y : V, E i x y * E j x y * E l x y
          = ∑ x : V, ∑ y : V,
              ((Fintype.card V : ℝ) * E i x y) * ((Fintype.card V : ℝ) * E j x y) *
                ((Fintype.card V : ℝ) * E l x y) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun y _ ↦ by ring
        _ = ∑ x : V, ∑ y : V,
              ∑ r : Fin (ρ + 1), (Q r i * Q r j * Q r l) * G.distMatrix r.val x y := by
            simp_rw [hexp]
        _ = ∑ x : V, ∑ r : Fin (ρ + 1), ∑ y : V,
              (Q r i * Q r j * Q r l) * G.distMatrix r.val x y := by
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            rw [Finset.sum_comm]
        _ = ∑ r : Fin (ρ + 1), ∑ x : V, ∑ y : V,
              (Q r i * Q r j * Q r l) * G.distMatrix r.val x y := by
            rw [Finset.sum_comm]
        _ = ∑ r : Fin (ρ + 1), (Q r i * Q r j * Q r l) *
              ∑ x : V, ∑ y : V, G.distMatrix r.val x y := by
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            rw [Finset.mul_sum]
        _ = ∑ r : Fin (ρ + 1), (Q r i * Q r j * Q r l) *
              ((Fintype.card V : ℝ) * ((G.distSphereFinset u₀ r.val).card : ℝ)) := by
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            congr 1
            have hrow : ∀ x : V, (∑ y : V, G.distMatrix r.val x y) =
                ((G.distSphereFinset u₀ r.val).card : ℝ) := by
              intro x
              have hf : ∑ y : V, G.distMatrix r.val x y =
                  ((G.distSphereFinset x r.val).card : ℝ) := by
                classical
                rw [Finset.card_eq_sum_ones, Nat.cast_sum]
                simp only [Nat.cast_one]
                have hsum : (∑ y ∈ G.distSphereFinset x r.val, (1 : ℝ)) =
                    ∑ y : V, if y ∈ G.distSphereFinset x r.val then (1 : ℝ) else 0 := by
                  rw [Finset.sum_ite_mem, Finset.univ_inter]
                rw [hsum]
                refine Finset.sum_congr rfl fun y _ ↦ ?_
                simp [distMatrix_apply, mem_distSphereFinset]
              rw [hf, hG.card_distSphereFinset_eq_of_le_diam x (Nat.lt_succ_iff.mp r.isLt),
                ← hG.card_distSphereFinset_eq_of_le_diam u₀ (Nat.lt_succ_iff.mp r.isLt)]
            simp_rw [hrow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ = (Fintype.card V : ℝ) * Q ⟨0, Nat.zero_lt_succ ρ⟩ l *
              ∑ r : Fin (ρ + 1), Q r i * Q r j * P l r := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            have hQ := h.Q_mul_sphere_card hG u₀ l r
            calc (Q r i * Q r j * Q r l) *
                  ((Fintype.card V : ℝ) * ((G.distSphereFinset u₀ r.val).card : ℝ))
                = (Fintype.card V : ℝ) * (Q r i * Q r j) *
                    (Q r l * ((G.distSphereFinset u₀ r.val).card : ℝ)) := by ring
              _ = (Fintype.card V : ℝ) * (Q r i * Q r j) *
                    (Q ⟨0, Nat.zero_lt_succ ρ⟩ l * P l r) := by rw [hQ]
              _ = (Fintype.card V : ℝ) * Q ⟨0, Nat.zero_lt_succ ρ⟩ l *
                    (Q r i * Q r j * P l r) := by ring
    dsimp only [kreinParam]
    have hmul_eq : ((Fintype.card V : ℝ) ^ 2 * Q ⟨0, Nat.zero_lt_succ ρ⟩ l) *
        (((Fintype.card V : ℝ) / Q ⟨0, Nat.zero_lt_succ ρ⟩ l) *
          ∑ x : V, ∑ y : V, E i x y * E j x y * E l x y) =
        ((Fintype.card V : ℝ) ^ 2 * Q ⟨0, Nat.zero_lt_succ ρ⟩ l) *
        (((Fintype.card V : ℝ)⁻¹) * ∑ r : Fin (ρ + 1), Q r i * Q r j * P l r) := by
      calc ((Fintype.card V : ℝ) ^ 2 * Q ⟨0, Nat.zero_lt_succ ρ⟩ l) *
            (((Fintype.card V : ℝ) / Q ⟨0, Nat.zero_lt_succ ρ⟩ l) *
              ∑ x : V, ∑ y : V, E i x y * E j x y * E l x y)
          = (Q ⟨0, Nat.zero_lt_succ ρ⟩ l / Q ⟨0, Nat.zero_lt_succ ρ⟩ l) *
              ((Fintype.card V : ℝ) ^ 3 * ∑ x : V, ∑ y : V, E i x y * E j x y * E l x y) := by
            ring
        _ = 1 * ((Fintype.card V : ℝ) * Q ⟨0, Nat.zero_lt_succ ρ⟩ l *
              ∑ r : Fin (ρ + 1), Q r i * Q r j * P l r) := by
            rw [div_self hm_ne, hsum3]
        _ = ((Fintype.card V : ℝ) ^ 2 * Q ⟨0, Nat.zero_lt_succ ρ⟩ l) *
              (((Fintype.card V : ℝ)⁻¹) * ∑ r : Fin (ρ + 1), Q r i * Q r j * P l r) := by
            have hinv : (Fintype.card V : ℝ) ^ 2 * ((Fintype.card V : ℝ)⁻¹) =
                (Fintype.card V : ℝ) := by
              rw [sq, mul_assoc, mul_inv_cancel₀ hcard_ne, mul_one]
            calc 1 * ((Fintype.card V : ℝ) * Q ⟨0, Nat.zero_lt_succ ρ⟩ l *
                  ∑ r : Fin (ρ + 1), Q r i * Q r j * P l r)
                = ((Fintype.card V : ℝ) ^ 2 * ((Fintype.card V : ℝ)⁻¹)) *
                    Q ⟨0, Nat.zero_lt_succ ρ⟩ l *
                    ∑ r : Fin (ρ + 1), Q r i * Q r j * P l r := by rw [one_mul, hinv]
              _ = ((Fintype.card V : ℝ) ^ 2 * Q ⟨0, Nat.zero_lt_succ ρ⟩ l) *
                    (((Fintype.card V : ℝ)⁻¹) * ∑ r : Fin (ρ + 1), Q r i * Q r j * P l r) := by
                  ring
    exact mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 hcard_ne) hm_ne) hmul_eq
  have hi := congrFun (congrFun (h.card_smul_idemp_eq_sum i) u) v
  have hj := congrFun (congrFun (h.card_smul_idemp_eq_sum j) u) v
  simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul] at hi hj
  have hprod : ((Fintype.card V : ℝ) ^ 2) * (E i u v * E j u v) =
      ∑ r : Fin (ρ + 1), (Q r i * Q r j) * G.distMatrix r.val u v := by
    calc ((Fintype.card V : ℝ) ^ 2) * (E i u v * E j u v)
        = ((Fintype.card V : ℝ) * E i u v) * ((Fintype.card V : ℝ) * E j u v) := by ring
      _ = (∑ r : Fin (ρ + 1), Q r i * G.distMatrix r.val u v) *
            (∑ s : Fin (ρ + 1), Q s j * G.distMatrix s.val u v) := by rw [hi, hj]
      _ = ∑ r : Fin (ρ + 1), (Q r i * Q r j) * G.distMatrix r.val u v := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [Finset.mul_sum, Finset.sum_eq_single r]
          · dsimp only [distMatrix_apply]; split_ifs <;> ring
          · intro s _ hsr
            dsimp only [distMatrix_apply]
            by_cases hur : G.edist u v = (r.val : ℕ∞)
            · have hus : G.edist u v ≠ (s.val : ℕ∞) := by
                rw [hur]; exact fun hc ↦ hsr (Fin.ext (Nat.cast_injective hc.symm))
              rw [ite_eq_left hur, ite_eq_right hus]; ring
            · rw [ite_eq_right hur]; ring
          · intro hm; exact (hm (Finset.mem_univ r)).elim
  have hsumA : ∑ r : Fin (ρ + 1), (Q r i * Q r j) * G.distMatrix r.val u v =
      ∑ l : Fin (ρ + 1), (∑ r : Fin (ρ + 1), Q r i * Q r j * P l r) * E l u v := by
    have hAr : ∀ r : Fin (ρ + 1),
        G.distMatrix r.val u v = ∑ l : Fin (ρ + 1), P l r * E l u v := by
      intro r
      have hmat := congrFun (congrFun (h.distMatrix_eq_sum r) u) v
      simpa [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] using hmat
    simp_rw [hAr, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ ↦ by ring
  have hscale : ((Fintype.card V : ℝ) ^ 2) * (E i u v * E j u v) =
      ((Fintype.card V : ℝ) ^ 2) *
        (((Fintype.card V : ℝ)⁻¹) * ∑ l : Fin (ρ + 1), G.kreinParam ρ E Q i j l * E l u v) := by
    rw [hprod, hsumA]
    simp_rw [hkrein_formula]
    have hinv : (Fintype.card V : ℝ) ^ 2 * ((Fintype.card V : ℝ)⁻¹) = (Fintype.card V : ℝ) := by
      rw [sq, mul_assoc, mul_inv_cancel₀ hcard_ne, mul_one]
    calc ∑ l : Fin (ρ + 1), (∑ r : Fin (ρ + 1), Q r i * Q r j * P l r) * E l u v
        = (Fintype.card V : ℝ) * ∑ l : Fin (ρ + 1),
            (((Fintype.card V : ℝ)⁻¹) * ∑ r : Fin (ρ + 1), Q r i * Q r j * P l r) * E l u v := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          calc (∑ r : Fin (ρ + 1), Q r i * Q r j * P l r) * E l u v
              = ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ)⁻¹)) *
                  (∑ r : Fin (ρ + 1), Q r i * Q r j * P l r) * E l u v := by
                rw [mul_inv_cancel₀ hcard_ne, one_mul]
            _ = (Fintype.card V : ℝ) *
                  ((((Fintype.card V : ℝ)⁻¹) * ∑ r : Fin (ρ + 1), Q r i * Q r j * P l r) *
                    E l u v) := by ring
      _ = ((Fintype.card V : ℝ) ^ 2) *
            (((Fintype.card V : ℝ)⁻¹) *
              ∑ l : Fin (ρ + 1),
                (((Fintype.card V : ℝ)⁻¹) * ∑ r : Fin (ρ + 1), Q r i * Q r j * P l r) *
                  E l u v) := by
          rw [← mul_assoc, hinv]
  exact mul_left_cancel₀ (pow_ne_zero 2 hcard_ne) hscale

/-- Identity relating `kreinTripleSum` to the primitive idempotents $E_i, E_j, E_h$:
$\sum_{r, s, t} Q_{ri} Q_{sj} Q_{th} \begin{bmatrix} u & v & w \\ r & s & t \end{bmatrix}
= |V|^3 \sum_{z \in V} (E_i)_{uz} (E_j)_{vz} (E_h)_{wz}$. -/
theorem kreinTripleSum_eq [Fintype V] {G : SimpleGraph V} {ρ : ℕ}
    {E : Fin (ρ + 1) → Matrix V V ℝ} {P Q : Fin (ρ + 1) → Fin (ρ + 1) → ℝ}
    (hBM : G.IsBoseMesnerBasis ρ E P Q) (u v w : V) (i j h : Fin (ρ + 1)) :
    G.kreinTripleSum ρ Q u v w i j h =
      (Fintype.card V : ℝ) ^ 3 * ∑ z : V, E i u z * E j v z * E h w z := by
  classical
  have hexp : ∀ z : V,
      ((Fintype.card V : ℝ) * E i u z) * ((Fintype.card V : ℝ) * E j v z) *
        ((Fintype.card V : ℝ) * E h w z) =
        ∑ r : Fin (ρ + 1), ∑ s : Fin (ρ + 1), ∑ t : Fin (ρ + 1),
          (Q r i * Q s j * Q t h) *
            (G.distMatrix r.val u z * G.distMatrix s.val v z * G.distMatrix t.val w z) := by
    intro z
    have hi := congrFun (congrFun (hBM.card_smul_idemp_eq_sum i) u) z
    have hj := congrFun (congrFun (hBM.card_smul_idemp_eq_sum j) v) z
    have hh := congrFun (congrFun (hBM.card_smul_idemp_eq_sum h) w) z
    simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul] at hi hj hh
    rw [hi, hj, hh]
    calc ((∑ r : Fin (ρ + 1), Q r i * G.distMatrix r.val u z) *
            (∑ s : Fin (ρ + 1), Q s j * G.distMatrix s.val v z)) *
          (∑ t : Fin (ρ + 1), Q t h * G.distMatrix t.val w z)
        = ∑ r : Fin (ρ + 1),
            ((Q r i * G.distMatrix r.val u z) *
              (∑ s : Fin (ρ + 1), Q s j * G.distMatrix s.val v z)) *
            (∑ t : Fin (ρ + 1), Q t h * G.distMatrix t.val w z) := by
          rw [Finset.sum_mul, Finset.sum_mul]
      _ = ∑ r : Fin (ρ + 1), ∑ s : Fin (ρ + 1), ∑ t : Fin (ρ + 1),
            (Q r i * Q s j * Q t h) *
              (G.distMatrix r.val u z * G.distMatrix s.val v z * G.distMatrix t.val w z) := by
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          simp_rw [Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun t _ ↦ by ring
  calc G.kreinTripleSum ρ Q u v w i j h
      = ∑ r : Fin (ρ + 1), ∑ s : Fin (ρ + 1), ∑ t : Fin (ρ + 1),
          (Q r i * Q s j * Q t h) *
            ∑ z : V, G.distMatrix r.val u z * G.distMatrix s.val v z * G.distMatrix t.val w z := by
        dsimp only [kreinTripleSum]
        refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦
          Finset.sum_congr rfl fun t _ ↦ ?_
        congr 1
        rw [tripleIntersectionCount_eq_card, Finset.card_eq_sum_ones, Nat.cast_sum]
        simp only [Nat.cast_one]
        have hsum : (∑ z ∈ Finset.univ.filter (fun z : V ↦
            G.edist u z = (r.val : ℕ∞) ∧ G.edist v z = (s.val : ℕ∞) ∧
              G.edist w z = (t.val : ℕ∞)), (1 : ℝ)) =
            ∑ z : V, if (G.edist u z = (r.val : ℕ∞) ∧ G.edist v z = (s.val : ℕ∞) ∧
              G.edist w z = (t.val : ℕ∞)) then (1 : ℝ) else 0 := by
          rw [Finset.sum_filter]
        rw [hsum]
        refine Finset.sum_congr rfl fun z _ ↦ ?_
        dsimp only [distMatrix_apply]
        split_ifs <;> simp_all
    _ = ∑ r : Fin (ρ + 1), ∑ s : Fin (ρ + 1), ∑ z : V, ∑ t : Fin (ρ + 1),
          (Q r i * Q s j * Q t h) *
            (G.distMatrix r.val u z * G.distMatrix s.val v z * G.distMatrix t.val w z) := by
        refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
    _ = ∑ r : Fin (ρ + 1), ∑ z : V, ∑ s : Fin (ρ + 1), ∑ t : Fin (ρ + 1),
          (Q r i * Q s j * Q t h) *
            (G.distMatrix r.val u z * G.distMatrix s.val v z * G.distMatrix t.val w z) := by
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [Finset.sum_comm]
    _ = ∑ z : V, ∑ r : Fin (ρ + 1), ∑ s : Fin (ρ + 1), ∑ t : Fin (ρ + 1),
          (Q r i * Q s j * Q t h) *
            (G.distMatrix r.val u z * G.distMatrix s.val v z * G.distMatrix t.val w z) := by
        rw [Finset.sum_comm]
    _ = ∑ z : V,
          ((Fintype.card V : ℝ) * E i u z) * ((Fintype.card V : ℝ) * E j v z) *
            ((Fintype.card V : ℝ) * E h w z) := by
        refine Finset.sum_congr rfl fun z _ ↦ (hexp z).symm
    _ = (Fintype.card V : ℝ) ^ 3 * ∑ z : V, E i u z * E j v z * E h w z := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun z _ ↦ by ring

/-- Sum-of-squares identity of Coolsaet and Jurišić:
$\sum_{u, v, w \in V} \left(\sum_{r,s,t} Q_{ri} Q_{sj} Q_{th}
\begin{bmatrix} u & v & w \\ r & s & t \end{bmatrix}\right)^2 = |V|^5 Q_{0, h} q^h_{ij}$. -/
theorem sum_kreinTripleSum_sq [Fintype V] {G : SimpleGraph V} {ρ : ℕ}
    {E : Fin (ρ + 1) → Matrix V V ℝ} {P Q : Fin (ρ + 1) → Fin (ρ + 1) → ℝ}
    (hBM : G.IsBoseMesnerBasis ρ E P Q) (i j h : Fin (ρ + 1)) :
    ∑ u : V, ∑ v : V, ∑ w : V, (G.kreinTripleSum ρ Q u v w i j h) ^ 2 =
      (Fintype.card V : ℝ) ^ 5 * Q ⟨0, Nat.zero_lt_succ ρ⟩ h * G.kreinParam ρ E Q i j h := by
  have hgram : ∀ (l : Fin (ρ + 1)) (z z' : V),
      ∑ x : V, E l x z * E l x z' = E l z z' := by
    intro l z z'
    have htr : ∀ x : V, E l x z = E l z x := fun x ↦
      congrFun (congrFun (hBM.idemp_transpose l) z) x
    have hidem := congrFun (congrFun (hBM.idemp_mul l l) z) z'
    rw [ite_eq_left rfl, Matrix.mul_apply] at hidem
    simpa [htr] using hidem
  have hsum3 : ∑ u : V, ∑ v : V, ∑ w : V, (∑ z : V, E i u z * E j v z * E h w z) ^ 2 =
      ∑ z : V, ∑ z' : V, E i z z' * E j z z' * E h z z' := by
    have hsq : ∀ u v w : V, (∑ z : V, E i u z * E j v z * E h w z) ^ 2 =
        ∑ z : V, ∑ z' : V,
          (E i u z * E i u z') * (E j v z * E j v z') * (E h w z * E h w z') := by
      intro u v w
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun z' _ ↦ by ring
    simp_rw [hsq]
    have hswap1 :
        (∑ u : V, ∑ v : V, ∑ w : V, ∑ z : V, ∑ z' : V,
          (E i u z * E i u z') * (E j v z * E j v z') * (E h w z * E h w z')) =
        ∑ z : V, ∑ u : V, ∑ v : V, ∑ w : V, ∑ z' : V,
          (E i u z * E i u z') * (E j v z * E j v z') * (E h w z * E h w z') := by
      calc ∑ u : V, ∑ v : V, ∑ w : V, ∑ z : V, ∑ z' : V,
            (E i u z * E i u z') * (E j v z * E j v z') * (E h w z * E h w z')
          = ∑ u : V, ∑ v : V, ∑ z : V, ∑ w : V, ∑ z' : V,
              (E i u z * E i u z') * (E j v z * E j v z') * (E h w z * E h w z') := by
            refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
            rw [Finset.sum_comm]
        _ = ∑ u : V, ∑ z : V, ∑ v : V, ∑ w : V, ∑ z' : V,
              (E i u z * E i u z') * (E j v z * E j v z') * (E h w z * E h w z') := by
            refine Finset.sum_congr rfl fun u _ ↦ ?_
            rw [Finset.sum_comm]
        _ = ∑ z : V, ∑ u : V, ∑ v : V, ∑ w : V, ∑ z' : V,
              (E i u z * E i u z') * (E j v z * E j v z') * (E h w z * E h w z') := by
            rw [Finset.sum_comm]
    have hswap2 :
        (∑ z : V, ∑ u : V, ∑ v : V, ∑ w : V, ∑ z' : V,
          (E i u z * E i u z') * (E j v z * E j v z') * (E h w z * E h w z')) =
        ∑ z : V, ∑ z' : V, ∑ u : V, ∑ v : V, ∑ w : V,
          (E i u z * E i u z') * (E j v z * E j v z') * (E h w z * E h w z') := by
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      calc ∑ u : V, ∑ v : V, ∑ w : V, ∑ z' : V,
            (E i u z * E i u z') * (E j v z * E j v z') * (E h w z * E h w z')
          = ∑ u : V, ∑ v : V, ∑ z' : V, ∑ w : V,
              (E i u z * E i u z') * (E j v z * E j v z') * (E h w z * E h w z') := by
            refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
            rw [Finset.sum_comm]
        _ = ∑ u : V, ∑ z' : V, ∑ v : V, ∑ w : V,
              (E i u z * E i u z') * (E j v z * E j v z') * (E h w z * E h w z') := by
            refine Finset.sum_congr rfl fun u _ ↦ ?_
            rw [Finset.sum_comm]
        _ = ∑ z' : V, ∑ u : V, ∑ v : V, ∑ w : V,
              (E i u z * E i u z') * (E j v z * E j v z') * (E h w z * E h w z') := by
            rw [Finset.sum_comm]
    rw [hswap1, hswap2]
    refine Finset.sum_congr rfl fun z _ ↦ Finset.sum_congr rfl fun z' _ ↦ ?_
    calc ∑ u : V, ∑ v : V, ∑ w : V,
          (E i u z * E i u z') * (E j v z * E j v z') * (E h w z * E h w z')
        = ∑ u : V, ∑ v : V,
            (E i u z * E i u z') * (E j v z * E j v z') * ∑ w : V, (E h w z * E h w z') := by
          refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
          rw [← Finset.mul_sum]
      _ = ∑ u : V, (E i u z * E i u z') *
            ((∑ v : V, E j v z * E j v z') * ∑ w : V, E h w z * E h w z') := by
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          simp_rw [mul_assoc]
          rw [← Finset.mul_sum, ← Finset.mul_sum]
          congr 2
          simp_rw [← mul_assoc]
          rw [← Finset.sum_mul]
      _ = (∑ u : V, E i u z * E i u z') * (∑ v : V, E j v z * E j v z') *
            (∑ w : V, E h w z * E h w z') := by
          rw [← Finset.sum_mul, mul_assoc]
      _ = E i z z' * E j z z' * E h z z' := by
          rw [hgram i z z', hgram j z z', hgram h z z']
  have _ : Nonempty V := hBM.connected.nonempty
  have hcard_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hcard_ne : (Fintype.card V : ℝ) ≠ 0 := hcard_pos.ne'
  have hm_ne : Q ⟨0, Nat.zero_lt_succ ρ⟩ h ≠ 0 := (hBM.Q_zero_row_pos h).ne'
  simp_rw [hBM.kreinTripleSum_eq, mul_pow, ← Finset.mul_sum]
  rw [hsum3]
  dsimp only [kreinParam]
  calc ((Fintype.card V : ℝ) ^ 3) ^ 2 * ∑ z : V, ∑ z' : V, E i z z' * E j z z' * E h z z'
      = (Fintype.card V : ℝ) ^ 6 * ∑ z : V, ∑ z' : V, E i z z' * E j z z' * E h z z' := by ring
    _ = (Fintype.card V : ℝ) ^ 5 * Q ⟨0, Nat.zero_lt_succ ρ⟩ h *
          (((Fintype.card V : ℝ) / Q ⟨0, Nat.zero_lt_succ ρ⟩ h) *
            ∑ z : V, ∑ z' : V, E i z z' * E j z z' * E h z z') := by
        field_simp [hcard_ne, hm_ne]

/-- Nonnegativity of Krein parameters: $q^h_{ij} \ge 0$ for every Bose–Mesner basis. -/
theorem kreinParam_nonneg [Fintype V] {G : SimpleGraph V} {ρ : ℕ}
    {E : Fin (ρ + 1) → Matrix V V ℝ} {P Q : Fin (ρ + 1) → Fin (ρ + 1) → ℝ}
    (hBM : G.IsBoseMesnerBasis ρ E P Q) (i j h : Fin (ρ + 1)) :
    0 ≤ G.kreinParam ρ E Q i j h := by
  have _ : Nonempty V := hBM.connected.nonempty
  have hcard_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hcoeff_pos : 0 < (Fintype.card V : ℝ) ^ 5 * Q ⟨0, Nat.zero_lt_succ ρ⟩ h :=
    mul_pos (pow_pos hcard_pos 5) (hBM.Q_zero_row_pos h)
  have hsq_nonneg :
      0 ≤ ∑ u : V, ∑ v : V, ∑ w : V, (G.kreinTripleSum ρ Q u v w i j h) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rw [hBM.sum_kreinTripleSum_sq i j h] at hsq_nonneg
  exact nonneg_of_mul_nonneg_right hsq_nonneg hcoeff_pos

/-- Coolsaet–Jurišić Theorem (2008, Theorem 3; Brouwer–Cohen–Neumaier, Theorem 2.3.2):
for any Bose–Mesner basis $(E, P, Q)$, the Krein parameter $q^h_{ij}$ vanishes if and only if
$\sum_{r,s,t=0}^{\rho} Q_{ri} Q_{sj} Q_{th}
\begin{bmatrix} u & v & w \\ r & s & t \end{bmatrix} = 0$
for all vertices $u, v, w \in V$. -/
theorem kreinParam_eq_zero_iff [Fintype V] {G : SimpleGraph V} {ρ : ℕ}
    {E : Fin (ρ + 1) → Matrix V V ℝ} {P Q : Fin (ρ + 1) → Fin (ρ + 1) → ℝ}
    (hBM : G.IsBoseMesnerBasis ρ E P Q) (i j h : Fin (ρ + 1)) :
    G.kreinParam ρ E Q i j h = 0 ↔
      ∀ u v w : V, G.kreinTripleSum ρ Q u v w i j h = 0 := by
  have _ : Nonempty V := hBM.connected.nonempty
  have hcard_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hcoeff_ne : (Fintype.card V : ℝ) ^ 5 * Q ⟨0, Nat.zero_lt_succ ρ⟩ h ≠ 0 :=
    (mul_pos (pow_pos hcard_pos 5) (hBM.Q_zero_row_pos h)).ne'
  rw [← mul_eq_zero_iff_left hcoeff_ne, ← hBM.sum_kreinTripleSum_sq i j h]
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  simp only [Finset.mem_univ, forall_true_left]
  constructor
  · intro hsum u v w
    have hv := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      sq_nonneg _)).mp (hsum u) v (Finset.mem_univ v)
    have hw := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp hv w
      (Finset.mem_univ w)
    exact sq_eq_zero_iff.mp hw
  · intro hall u
    refine Finset.sum_eq_zero fun v _ ↦ Finset.sum_eq_zero fun w _ ↦ ?_
    rw [hall u v w, sq, mul_zero]

end IsBoseMesnerBasis

/-! ### 3. Non-Vacuity Witnesses (`[Nontrivial]` Carriers) -/

section Witnesses

/-- Positive `[Nontrivial]` witness: Coolsaet–Jurišić equivalence instantiated on $K_3 = \top$
over `Fin 3`. -/
theorem kreinParam_eq_zero_iff_top_fin_three :
    ∃ (E : Fin 2 → Matrix (Fin 3) (Fin 3) ℝ) (P Q : Fin 2 → Fin 2 → ℝ),
      (⊤ : SimpleGraph (Fin 3)).IsBoseMesnerBasis 1 E P Q ∧
      ∀ (i j h : Fin 2),
        (⊤ : SimpleGraph (Fin 3)).kreinParam 1 E Q i j h = 0 ↔
          ∀ u v w : Fin 3, (⊤ : SimpleGraph (Fin 3)).kreinTripleSum 1 Q u v w i j h = 0 := by
  obtain ⟨E, P, Q, hBM, _⟩ := isDistanceRegular_top_fin_three.exists_isBoseMesnerBasis
  exact ⟨E, P, Q, hBM, fun i j h ↦ hBM.kreinParam_eq_zero_iff i j h⟩

/-- Positive `[Nontrivial]` witness: Coolsaet–Jurišić equivalence instantiated on $C_4$
(`cycleGraph 4`). -/
theorem kreinParam_eq_zero_iff_cycleGraph_four :
    ∃ (E : Fin 3 → Matrix (Fin 4) (Fin 4) ℝ) (P Q : Fin 3 → Fin 3 → ℝ),
      (cycleGraph 4).IsBoseMesnerBasis 2 E P Q ∧
      ∀ (i j h : Fin 3),
        (cycleGraph 4).kreinParam 2 E Q i j h = 0 ↔
          ∀ u v w : Fin 4, (cycleGraph 4).kreinTripleSum 2 Q u v w i j h = 0 := by
  obtain ⟨E, P, Q, hBM, _⟩ := isDistanceRegular_cycleGraph_four.exists_isBoseMesnerBasis
  exact ⟨E, P, Q, hBM, fun i j h ↦ hBM.kreinParam_eq_zero_iff i j h⟩

end Witnesses

end SimpleGraph
