/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SpectralGraph.BoxProduct
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.VertexConnectivity

/-!
# Algebraic Connectivity of Complete Graphs and Vertex-Deletion Bounds

This module computes the exact algebraic connectivity of the complete graph $K_n$ and develops
Fiedler's vertex-deletion upper bounds relating `SimpleGraph.algebraicConnectivity` to vertex
deletion `G.induce (Uᶜ : Set V)` and vertex connectivity `SimpleGraph.IsVertexConnected`. All
results are proved unconditionally under standard Lean axioms:

1. **Complete graph algebraic connectivity (`PaperLib.SimpleGraph.algebraicConnectivity_top`)**:
   for any finite nontrivial vertex type $V$, $a(K_V) = |V|$.
2. **Vertex-deletion upper bounds**: deleting a subset $U \subseteq V$ of vertices increases
   algebraic connectivity by at most $|U|$, i.e. $a(G) \le a(G[V \setminus U]) + |U|$, both under
   `[Nontrivial ↑(Uᶜ : Set V)]` and under the cardinality condition `U.card + 2 ≤ Fintype.card V`,
   as well as the single-vertex specialization `U = {v}` when `3 ≤ Fintype.card V`.
3. **Vertex-connectivity bound**: building on the vertex-deletion bound (while the general
   vertex-cut bound $a(G) \le |U|$ is superseded upstream by
   `SimpleGraph.algebraicConnectivity_le_card` in
   `TauCeti.Combinatorics.SimpleGraph.LapMatrix.AlgebraicConnectivity`), if
   `4 ≤ Fintype.card V` and `¬ G.IsVertexConnected 3`, then $a(G) \le 2$.
4. **Concrete witnesses**: $a(K_3) = 3$, the sharpness counterexample on $K_2$ showing that
   deleting a vertex when `U.card + 2 > Fintype.card V` can fail the vertex-deletion bound, and
   $a(C_4) \le 2$ via the vertex cut `{0, 2}`.

## Main results

- `PaperLib.SimpleGraph.algebraicConnectivity_top`
- `PaperLib.SimpleGraph.algebraicConnectivity_le_induce_compl_add_card_of_nontrivial`
- `PaperLib.SimpleGraph.algebraicConnectivity_le_induce_compl_add_card`
- `PaperLib.SimpleGraph.algebraicConnectivity_le_induce_compl_singleton_add_one`
- `PaperLib.SimpleGraph.algebraicConnectivity_le_two_of_not_isVertexConnected_three`
- `PaperLib.SimpleGraph.algebraicConnectivity_top_fin_three`
- `PaperLib.SimpleGraph.not_algebraicConnectivity_le_induce_compl_singleton_fin_two`
- `PaperLib.SimpleGraph.algebraicConnectivity_cycleGraph_four_le_two`

## References

* M. Fiedler, *Algebraic connectivity of graphs*, Czechoslovak Mathematical Journal **23** (1973),
  no. 2, 298–305, doi:10.21136/cmj.1973.101168.
* M. Fiedler, *Laplacian of graphs and algebraic connectivity*, Banach Center Publications **25**
  (1989), 57–70, doi:10.4064/%2D25-1-57-70.
* N. M. M. de Abreu, *Old and new results on algebraic connectivity of graphs*, Linear Algebra and
  its Applications **423** (2006), no. 1, 53–73, doi:10.1016/j.laa.2006.08.017.
* B. Bollobás, *Modern Graph Theory*, Graduate Texts in Mathematics **184**, Springer, 1998,
  doi:10.1007/978-1-4612-0619-4.
* R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press, 2012,
  doi:10.1017/cbo9781139020411.
* Cheng Chi, Junjie Wang, Jiaxin Zheng, *On a conjecture of Kolokolnikov on algebraic
  connectivity*, arXiv:2608.09822 (2026) (source licensed under CC BY 4.0).

## Tags

spectral graph theory, algebraic connectivity, vertex deletion, vertex connectivity
-/

public section

open _root_.SimpleGraph

namespace PaperLib.SimpleGraph

section CompleteGraph

private lemma sum_sum_sq_sub_eq {V : Type*} [Fintype V] (u : V → ℝ) :
    ∑ x : V, ∑ y : V, (u x - u y) ^ 2 =
      2 * (Fintype.card V : ℝ) * ∑ x : V, u x ^ 2 - 2 * (∑ x : V, u x) ^ 2 := by
  simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have h1 : ∑ x : V, ∑ _y : V, u x ^ 2 = (Fintype.card V : ℝ) * ∑ x : V, u x ^ 2 := by
    simp [Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
  have h2 : ∑ x : V, ∑ y : V, 2 * u x * u y = 2 * (∑ x : V, u x) ^ 2 := by
    calc
      ∑ x : V, ∑ y : V, 2 * u x * u y
          = ∑ x : V, (2 * u x) * ∑ y : V, u y := by
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            rw [Finset.mul_sum]
      _ = (∑ x : V, 2 * u x) * ∑ y : V, u y := (Finset.sum_mul _ _ _).symm
      _ = 2 * (∑ x : V, u x) ^ 2 := by
            rw [← Finset.mul_sum]
            ring
  have h3 : ∑ _x : V, ∑ y : V, u y ^ 2 = (Fintype.card V : ℝ) * ∑ y : V, u y ^ 2 := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [h1, h2, h3]
  ring

/-- The algebraic connectivity of the complete graph on a finite nontrivial vertex type `V` equals
`Fintype.card V`. -/
theorem algebraicConnectivity_top {V : Type*} [Fintype V] [Nontrivial V] [DecidableEq V] :
    (⊤ : SimpleGraph V).algebraicConnectivity = (Fintype.card V : ℝ) := by
  obtain ⟨u, hu1, hu0, heq⟩ := (isLeast_algebraicConnectivity (⊤ : SimpleGraph V)).1
  rw [heq]
  have htop :
      (∑ x : V, ∑ y : V, if (⊤ : SimpleGraph V).Adj x y then (u x - u y) ^ 2 else 0) =
        ∑ x : V, ∑ y : V, (u x - u y) ^ 2 := by
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
    by_cases hxy : x = y
    · subst hxy; simp
    · simp [top_adj, hxy]
  rw [htop, sum_sum_sq_sub_eq, hu1, hu0]
  ring

end CompleteGraph

section VertexDeletion

private lemma card_coe_compl_finset {V : Type*} [Fintype V] [DecidableEq V] (U : Finset V) :
    Fintype.card ↑(Uᶜ : Set V) = Fintype.card V - U.card := by
  have heq : Fintype.card ↑(Uᶜ : Set V) = Fintype.card {x : V // x ∉ U} :=
    Fintype.card_congr (Equiv.refl _)
  rw [heq, Fintype.card_subtype_compl]
  simp

private lemma algebraicConnectivity_induce_congr {V : Type*} (G : SimpleGraph V)
    {S T : Set V} [Fintype S] [Fintype T] [DecidableEq S] [DecidableEq T]
    [DecidableRel (G.induce S).Adj] [DecidableRel (G.induce T).Adj] (h : S = T) :
    (G.induce S).algebraicConnectivity = (G.induce T).algebraicConnectivity := by
  subst h
  congr!

/-- Deleting a vertex subset `U` whose complement is nontrivial decreases algebraic connectivity by
at most `U.card`:
`G.algebraicConnectivity ≤ (G.induce (Uᶜ : Set V)).algebraicConnectivity + U.card`. -/
theorem algebraicConnectivity_le_induce_compl_add_card_of_nontrivial
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (U : Finset V) [Nontrivial ↑(Uᶜ : Set V)] :
    G.algebraicConnectivity ≤
      (G.induce (Uᶜ : Set V)).algebraicConnectivity + (U.card : ℝ) := by
  let S : Set V := (Uᶜ : Set V)
  obtain ⟨y, hy1, hy0, heig⟩ := (isLeast_algebraicConnectivity (G.induce S)).1
  let x : V → ℝ := fun v ↦ if hv : v ∈ S then y ⟨v, hv⟩ else 0
  have hv_mem : ∀ {v : V}, v ∈ (Uᶜ : Finset V) ↔ v ∈ S := fun {v} ↦ by simp [S]
  have hx_mem : ∀ (v : V) (hv : v ∈ S), x v = y ⟨v, hv⟩ := fun v hv ↦ by simp [x, hv]
  have hx_notMem : ∀ v ∈ U, x v = 0 := fun v hv ↦ by
    have hns : v ∉ S := by simp [S, hv]
    simp [x, hns]
  have hsum_compl : ∀ f : S → ℝ,
      ∑ v ∈ (Uᶜ : Finset V), (if hv : v ∈ S then f ⟨v, hv⟩ else 0) = ∑ z : S, f z := by
    intro f
    refine Finset.sum_bij (fun (v : V) hv ↦ ⟨v, hv_mem.mp hv⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ congrArg Subtype.val h)
      (fun z _ ↦ ⟨z.val, hv_mem.mpr z.property, Subtype.ext rfl⟩)
      (fun v hv ↦ by
        have hvs : v ∈ S := hv_mem.mp hv
        simp [hvs])
  have hx0 : ∑ v : V, x v = 0 := by
    rw [← Finset.sum_add_sum_compl U x]
    have hU0 : ∑ v ∈ U, x v = 0 := Finset.sum_eq_zero hx_notMem
    have hUc0 : ∑ v ∈ (Uᶜ : Finset V), x v = ∑ z : S, y z := by
      simpa [x] using hsum_compl y
    rw [hU0, hUc0, hy0, zero_add]
  have hx1 : ∑ v : V, x v ^ 2 = 1 := by
    rw [← Finset.sum_add_sum_compl U (fun v ↦ x v ^ 2)]
    have hU0 : ∑ v ∈ U, x v ^ 2 = 0 :=
      Finset.sum_eq_zero fun v hv ↦ by simp [hx_notMem v hv]
    have hUc1 : ∑ v ∈ (Uᶜ : Finset V), x v ^ 2 = ∑ z : S, y z ^ 2 := by
      have hcongr : ∑ v ∈ (Uᶜ : Finset V), x v ^ 2 =
          ∑ v ∈ (Uᶜ : Finset V), (if hv : v ∈ S then y ⟨v, hv⟩ ^ 2 else 0) := by
        refine Finset.sum_congr rfl fun v hv ↦ ?_
        have hvs : v ∈ S := hv_mem.mp hv
        rw [hx_mem v hvs]
        simp [hvs]
      rw [hcongr, hsum_compl (fun z ↦ y z ^ 2)]
    rw [hU0, hUc1, hy1, zero_add]
  have hG := algebraicConnectivity_mul_sum_sq_le G hx0
  rw [hx1, mul_one] at hG
  let F : V → V → ℝ := fun u v ↦ if G.Adj u v then (x u - x v) ^ 2 else 0
  have hsplit :
      ∑ u : V, ∑ v : V, F u v =
        (∑ u ∈ (Uᶜ : Finset V), ∑ v ∈ (Uᶜ : Finset V), F u v) +
          ((∑ u ∈ (Uᶜ : Finset V), ∑ v ∈ U, F u v) +
            (∑ u ∈ U, ∑ v ∈ (Uᶜ : Finset V), F u v)) := by
    have hinner : ∀ u : V,
        ∑ v : V, F u v = (∑ v ∈ U, F u v) + (∑ v ∈ (Uᶜ : Finset V), F u v) :=
      fun u ↦ (Finset.sum_add_sum_compl U (F u)).symm
    simp_rw [hinner]
    rw [← Finset.sum_add_sum_compl U
      (fun u ↦ (∑ v ∈ U, F u v) + (∑ v ∈ (Uᶜ : Finset V), F u v))]
    simp_rw [Finset.sum_add_distrib]
    have hUU : ∑ u ∈ U, ∑ v ∈ U, F u v = 0 :=
      Finset.sum_eq_zero fun u hu ↦ Finset.sum_eq_zero fun v hv ↦ by
        simp [F, hx_notMem u hu, hx_notMem v hv]
    rw [hUU, zero_add]
    ring
  have hSS :
      ∑ u ∈ (Uᶜ : Finset V), ∑ v ∈ (Uᶜ : Finset V), F u v =
        ∑ z₁ : S, ∑ z₂ : S, if (G.induce S).Adj z₁ z₂ then (y z₁ - y z₂) ^ 2 else 0 := by
    refine Finset.sum_bij (fun (u : V) hu ↦ ⟨u, hv_mem.mp hu⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ congrArg Subtype.val h)
      (fun z₁ _ ↦ ⟨z₁.val, hv_mem.mpr z₁.property, Subtype.ext rfl⟩)
      (fun u hu ↦ ?_)
    have hus : u ∈ S := hv_mem.mp hu
    refine Finset.sum_bij (fun (v : V) hv ↦ ⟨v, hv_mem.mp hv⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ congrArg Subtype.val h)
      (fun z₂ _ ↦ ⟨z₂.val, hv_mem.mpr z₂.property, Subtype.ext rfl⟩)
      (fun v hv ↦ ?_)
    have hvs : v ∈ S := hv_mem.mp hv
    simp [F, hx_mem u hus, hx_mem v hvs]
  have hUc_sq : ∑ u ∈ (Uᶜ : Finset V), x u ^ 2 = 1 := by
    have hU0 : ∑ v ∈ U, x v ^ 2 = 0 :=
      Finset.sum_eq_zero fun v hv ↦ by simp [hx_notMem v hv]
    linarith [Finset.sum_add_sum_compl U (fun v ↦ x v ^ 2), hx1]
  have hcross1 : ∑ u ∈ (Uᶜ : Finset V), ∑ v ∈ U, F u v ≤ (U.card : ℝ) := by
    calc
      ∑ u ∈ (Uᶜ : Finset V), ∑ v ∈ U, F u v
          ≤ ∑ u ∈ (Uᶜ : Finset V), ∑ _v ∈ U, x u ^ 2 := by
            refine Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v hv ↦ ?_
            simp only [F, hx_notMem v hv, sub_zero]
            split_ifs
            · exact le_rfl
            · exact sq_nonneg _
      _ = ∑ u ∈ (Uᶜ : Finset V), (U.card : ℝ) * x u ^ 2 := by
            refine Finset.sum_congr rfl fun u _ ↦ ?_
            rw [Finset.sum_const, nsmul_eq_mul]
      _ = (U.card : ℝ) * ∑ u ∈ (Uᶜ : Finset V), x u ^ 2 := (Finset.mul_sum _ _ _).symm
      _ = (U.card : ℝ) := by rw [hUc_sq, mul_one]
  have hcross2 : ∑ u ∈ U, ∑ v ∈ (Uᶜ : Finset V), F u v ≤ (U.card : ℝ) := by
    rw [Finset.sum_comm]
    calc
      ∑ v ∈ (Uᶜ : Finset V), ∑ u ∈ U, F u v
          ≤ ∑ v ∈ (Uᶜ : Finset V), ∑ _u ∈ U, x v ^ 2 := by
            refine Finset.sum_le_sum fun v _ ↦ Finset.sum_le_sum fun u hu ↦ ?_
            simp only [F, hx_notMem u hu, zero_sub, neg_sq]
            split_ifs
            · exact le_rfl
            · exact sq_nonneg _
      _ = ∑ v ∈ (Uᶜ : Finset V), (U.card : ℝ) * x v ^ 2 := by
            refine Finset.sum_congr rfl fun v _ ↦ ?_
            rw [Finset.sum_const, nsmul_eq_mul]
      _ = (U.card : ℝ) * ∑ v ∈ (Uᶜ : Finset V), x v ^ 2 := (Finset.mul_sum _ _ _).symm
      _ = (U.card : ℝ) := by rw [hUc_sq, mul_one]
  calc
    G.algebraicConnectivity ≤ (1 / 2 : ℝ) * ∑ u : V, ∑ v : V, F u v := hG
    _ = (1 / 2 : ℝ) * (∑ u ∈ (Uᶜ : Finset V), ∑ v ∈ (Uᶜ : Finset V), F u v) +
          (1 / 2 : ℝ) * ((∑ u ∈ (Uᶜ : Finset V), ∑ v ∈ U, F u v) +
            (∑ u ∈ U, ∑ v ∈ (Uᶜ : Finset V), F u v)) := by
          rw [hsplit]; ring
    _ = (G.induce S).algebraicConnectivity +
          (1 / 2 : ℝ) * ((∑ u ∈ (Uᶜ : Finset V), ∑ v ∈ U, F u v) +
            (∑ u ∈ U, ∑ v ∈ (Uᶜ : Finset V), F u v)) := by
          rw [hSS, ← heig]
    _ ≤ (G.induce S).algebraicConnectivity + (U.card : ℝ) := by linarith

/-- Deleting a vertex subset `U` with `U.card + 2 ≤ Fintype.card V` decreases algebraic
connectivity by at most `U.card`:
`G.algebraicConnectivity ≤ (G.induce (Uᶜ : Set V)).algebraicConnectivity + U.card`. -/
theorem algebraicConnectivity_le_induce_compl_add_card
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (U : Finset V) (hU : U.card + 2 ≤ Fintype.card V) :
    G.algebraicConnectivity ≤
      (G.induce (Uᶜ : Set V)).algebraicConnectivity + (U.card : ℝ) := by
  have hcard : Fintype.card ↑(Uᶜ : Set V) = Fintype.card V - U.card :=
    card_coe_compl_finset U
  have hnontriv : Nontrivial ↑(Uᶜ : Set V) :=
    Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  exact algebraicConnectivity_le_induce_compl_add_card_of_nontrivial G U

/-- Deleting a single vertex `v` from a graph on at least `3` vertices decreases algebraic
connectivity by at most `1`. -/
theorem algebraicConnectivity_le_induce_compl_singleton_add_one
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (v : V) (hn : 3 ≤ Fintype.card V) :
    G.algebraicConnectivity ≤ (G.induce ({v}ᶜ : Set V)).algebraicConnectivity + 1 := by
  have h := algebraicConnectivity_le_induce_compl_add_card G {v} (by simpa using hn)
  have hcongr :
      (G.induce (({v} : Finset V)ᶜ : Set V)).algebraicConnectivity =
        (G.induce ({v}ᶜ : Set V)).algebraicConnectivity :=
    algebraicConnectivity_induce_congr G (by simp)
  rw [hcongr] at h
  simpa using h

/-- Private helper for the vertex-cut bound (superseded publicly by
`SimpleGraph.algebraicConnectivity_le_card` in
`TauCeti.Combinatorics.SimpleGraph.LapMatrix.AlgebraicConnectivity`). -/
private lemma algebraicConnectivity_le_card_of_not_connected_induce_compl
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (U : Finset V) (hU : U.card + 2 ≤ Fintype.card V)
    (hdisc : ¬ (G.induce (Uᶜ : Set V)).Connected) :
    G.algebraicConnectivity ≤ (U.card : ℝ) := by
  have hcard : Fintype.card ↑(Uᶜ : Set V) = Fintype.card V - U.card :=
    card_coe_compl_finset U
  have hzero : (G.induce (Uᶜ : Set V)).algebraicConnectivity = 0 := by
    have hnpos : ¬ 0 < (G.induce (Uᶜ : Set V)).algebraicConnectivity := by
      rwa [algebraicConnectivity_pos_iff_connected _ (by omega)]
    exact le_antisymm (not_lt.mp hnpos) (algebraicConnectivity_nonneg _)
  have hle := algebraicConnectivity_le_induce_compl_add_card G U hU
  rwa [hzero, zero_add] at hle

/-- Every finite graph on at least `4` vertices that is not `3`-vertex-connected satisfies
`G.algebraicConnectivity ≤ 2`. -/
theorem algebraicConnectivity_le_two_of_not_isVertexConnected_three
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hn : 4 ≤ Fintype.card V) (hnc : ¬ G.IsVertexConnected 3) :
    G.algebraicConnectivity ≤ 2 := by
  rw [isVertexConnected_iff] at hnc
  have hcard : (3 : ℕ∞) + 1 ≤ ENat.card V := by
    rw [ENat.card_eq_coe_fintype_card]
    exact_mod_cast hn
  push Not at hnc
  obtain ⟨s, hs, hpre⟩ := hnc hcard
  lift s to Finset V using Set.encard_lt_top_iff.1 (hs.trans (ENat.natCast_lt_top 3))
  rw [Set.encard_coe_eq_coe_finsetCard] at hs
  have hs_nat : s.card < 3 := by exact_mod_cast hs
  have hU : s.card + 2 ≤ Fintype.card V := by omega
  have hdisc : ¬ (G.induce (sᶜ : Set V)).Connected := fun hconn ↦ hpre hconn.preconnected
  have hle := algebraicConnectivity_le_card_of_not_connected_induce_compl G s hU hdisc
  have hcard_le : (s.card : ℝ) ≤ 2 := by exact_mod_cast (by omega : s.card ≤ 2)
  exact hle.trans hcard_le

end VertexDeletion

section Witnesses

/-- Concrete witness: the complete graph on `Fin 3` has algebraic connectivity `3`. -/
theorem algebraicConnectivity_top_fin_three :
    (⊤ : SimpleGraph (Fin 3)).algebraicConnectivity = 3 := by
  simpa using algebraicConnectivity_top (V := Fin 3)

/-- Sharpness witness for `U.card + 2 ≤ Fintype.card V`: deleting vertex `0` from `K₂` drops the
algebraic connectivity from `2` to `0`, violating `a(K₂) ≤ a(K₂ - 0) + 1`. -/
theorem not_algebraicConnectivity_le_induce_compl_singleton_fin_two :
    ¬ ((⊤ : SimpleGraph (Fin 2)).algebraicConnectivity ≤
      ((⊤ : SimpleGraph (Fin 2)).induce
        ({(0 : Fin 2)}ᶜ : Set (Fin 2))).algebraicConnectivity + 1) := by
  have hsub : Subsingleton ↑({(0 : Fin 2)}ᶜ : Set (Fin 2)) := by
    refine ⟨fun x y ↦ Subtype.ext ?_⟩
    have hx : x.val ≠ 0 := x.property
    have hy : y.val ≠ 0 := y.property
    ext
    omega
  rw [algebraicConnectivity_top_fin_two, algebraicConnectivity_of_subsingleton]
  norm_num

/-- Concrete witness: the `4`-cycle `cycleGraph 4` has algebraic connectivity at most `2` via the
vertex cut `{0, 2}`. -/
theorem algebraicConnectivity_cycleGraph_four_le_two :
    (cycleGraph 4).algebraicConnectivity ≤ 2 := by
  let U : Finset (Fin 4) := {0, 2}
  have hU : U.card + 2 ≤ Fintype.card (Fin 4) := by decide
  have hdisc : ¬ ((cycleGraph 4).induce (Uᶜ : Set (Fin 4))).Connected := by
    intro hconn
    have h1 : (1 : Fin 4) ∈ (Uᶜ : Set (Fin 4)) := by simp [U]
    have h3 : (3 : Fin 4) ∈ (Uᶜ : Set (Fin 4)) := by simp [U]
    obtain ⟨w⟩ := hconn ⟨1, h1⟩ ⟨3, h3⟩
    cases w with
    | @cons _ y _ hadj _ =>
      rcases y with ⟨y, hy⟩
      have hbad : (cycleGraph 4).Adj 1 y := hadj
      fin_cases y
      · simp [U] at hy
      · exact (cycleGraph 4).loopless.irrefl 1 hbad
      · simp [U] at hy
      · exact absurd hbad (by decide)
  have hle := algebraicConnectivity_le_card_of_not_connected_induce_compl (cycleGraph 4) U hU hdisc
  have hcard : (U.card : ℝ) = 2 := by norm_num [U]
  rwa [hcard] at hle

end Witnesses

end PaperLib.SimpleGraph
