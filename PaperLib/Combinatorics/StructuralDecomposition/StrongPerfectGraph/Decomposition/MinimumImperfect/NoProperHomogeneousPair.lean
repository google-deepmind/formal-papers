/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Decomposition.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Adjacency
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Perfect.CliqueNumber
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Perfect.MinimumImperfect.IsoInvariance
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Perfect.MinimumImperfect.NotColourable
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Perfect.MinimumImperfect.SmallerPerfect
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Perfect.WeightedColouring
import Mathlib.Tactic.TypeStar

/-!
# Minimum imperfect graphs have no proper homogeneous pair

Chvátal and Sbihi showed that a minimum imperfect graph admits no proper homogeneous pair. This is
one of the facts that turn the decomposition theorem for Berge graphs into the strong perfect graph
theorem.

Let `(A, B)` be a proper homogeneous pair of a minimum imperfect graph `G`. We split `V(G)` into two
sets whose clique numbers have sum at most `ω(G)`. This is impossible, because the two sets induce
perfect graphs (`MinimumImperfect.cliqueNum_lt_add`). First we colour the vertices outside `A ∪ B`.
In this step a vertex of `A` and two vertices of `B`, given suitable weights, stand for the pair.
Then we split `B`, using a colouring of `A ∪ B` together with two outside vertices that have
weights. One of the two parts of `V(G)` consists of `A`, a part of `B`, and the outside vertices
with a colour in the set used by `A`.

## Main results

* `MinimumImperfect.not_admitsProperHomogeneousPair`: no proper homogeneous pair

## References

* V. Chvátal, N. Sbihi, *Bull-free Berge graphs are perfect*, Graphs Combin. 3 (1987) 127–139,
  doi:10.1007/BF01788536
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} {G : SimpleGraph V} {A B : Set V}

/-- Three distinct vertices `x`, `y` and `z` can be given any weights, and the total weight of a set
`L ⊆ {x, y, z}` is the sum of the weights of those of the three vertices that are in `L`. -/
private theorem exists_weights [DecidableEq V] {x y z : V} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (p q r : ℕ) : ∃ w : V → ℕ, w x = p ∧ w y = q ∧ w z = r ∧ ∀ L : Finset V,
      (∀ v ∈ L, v = x ∨ v = y ∨ v = z) → ∑ v ∈ L, w v =
        (if x ∈ L then p else 0) + ((if y ∈ L then q else 0) + if z ∈ L then r else 0) := by
  refine ⟨fun v => if v = x then p else if v = y then q else r, by simp, by simp [hxy.symm],
    by simp [hxz.symm, hyz.symm], fun L hL => ?_⟩
  have hsub : L ⊆ {x, y, z} := fun v hv => by simpa using hL v hv
  rw [← Finset.inter_eq_right.mpr hsub, ← Finset.sum_ite_mem,
    Finset.sum_insert (by simp [hxy, hxz]), Finset.sum_pair hyz]
  simp [hxy, hxz, hyz, hxy.symm, hxz.symm, hyz.symm]

/-- A vertex outside a proper homogeneous pair `(A, B)` with a neighbour in `A` is complete to
`A`. -/
private theorem IsProperHomogeneousPair.vertexComplete_left (h : IsProperHomogeneousPair G A B)
    {v a : V} (hv : v ∉ A ∪ B) (ha : a ∈ A) (hva : G.Adj v a) : VertexComplete G v A :=
  ((h.notMem_iff_left v).mp hv).resolve_right fun h' => h'.2 a ha hva

/-- A vertex outside a proper homogeneous pair `(A, B)` with a neighbour in `B` is complete to
`B`. -/
private theorem IsProperHomogeneousPair.vertexComplete_right (h : IsProperHomogeneousPair G A B)
    {v b : V} (hv : v ∉ A ∪ B) (hb : b ∈ B) (hvb : G.Adj v b) : VertexComplete G v B :=
  h.symm.vertexComplete_left (Set.union_comm A B ▸ hv) hb hvb

/-- In a proper homogeneous pair `(A, B)`, every vertex of `A` has a neighbour in `B` and a
nonneighbour in `B`. -/
private theorem IsProperHomogeneousPair.exists_adj_and_not_adj (h : IsProperHomogeneousPair G A B)
    {a : V} (ha : a ∈ A) : (∃ b ∈ B, G.Adj a b) ∧ ∃ b ∈ B, ¬ G.Adj a b := by
  have hB := mt (h.notMem_iff_right a).mpr (not_not.mpr (Or.inl ha))
  refine ⟨?_, not_vertexComplete_iff.mp fun h' => hB (Or.inl h')⟩
  by_contra! h'
  exact hB (Or.inr ⟨Set.disjoint_left.mp h.disjoint ha, h'⟩)

/-- Let `(A, B)` be a proper homogeneous pair, and let `a₀ ∈ A` be adjacent to `b₁ ∈ B` and not to
`b₂ ∈ B`. Then the vertices outside `A ∪ B` have a colouring with `ω(G)` colours, and there are sets
`S` and `T` of colours with `|S| = ω(A)`, `|T| ≥ ω(B)` and `|S ∪ T| ≥ ω(A ∪ B)`, such that the
vertices complete to `A` have no colour in `S`, and the vertices complete to `B` have no colour in
`T`. Here `S` is the set of colours of `a₀`, and `T` consists of the colours of `b₁` and `b₂`. -/
private theorem exists_colouring_compl [Finite V] (hG : MinimumImperfect G)
    (h : IsProperHomogeneousPair G A B) {a₀ b₁ b₂ : V} (ha₀ : a₀ ∈ A) (hb₁ : b₁ ∈ B) (hb₂ : b₂ ∈ B)
    (h₁ : G.Adj a₀ b₁) (h₂ : ¬ G.Adj a₀ b₂) :
    ∃ (c : (G.induce (A ∪ B)ᶜ).Coloring (Fin G.cliqueNum)) (S T : Set (Fin G.cliqueNum)),
      S.ncard = (G.induce A).cliqueNum ∧ (G.induce B).cliqueNum ≤ T.ncard ∧
      (G.induce (A ∪ B)).cliqueNum ≤ (S ∪ T).ncard ∧
      (∀ (x : V) (hx : x ∉ A ∪ B), VertexComplete G x A → c ⟨x, hx⟩ ∉ S) ∧
      ∀ (x : V) (hx : x ∉ A ∪ B), VertexComplete G x B → c ⟨x, hx⟩ ∉ T := by
  classical
  -- the clique numbers of two sets that are complete to each other add up to at most `ω(G)`
  have hle : ∀ {X Y : Set V}, G.IsCompleteBetween X Y →
      (G.induce X).cliqueNum + (G.induce Y).cliqueNum ≤ G.cliqueNum := fun h =>
    (add_cliqueNum_induce_le_of_complete h).trans (G.cliqueNum_induce_le _)
  have hC := hle (X := {x | VertexComplete G x A} ∩ {x | VertexComplete G x B}) (Y := A ∪ B)
    fun x hx y hy => hy.elim (hx.1 y) (hx.2 y)
  have hCA := hle (X := {x | VertexComplete G x A}) (Y := A) fun x hx y hy => hx y hy
  have hCB := hle (X := {x | VertexComplete G x B}) (Y := B) fun x hx y hy => hx y hy
  have hm := cliqueNum_induce_union_le G A B
  have hAm := cliqueNum_induce_mono G (Set.subset_union_left : A ⊆ A ∪ B)
  have hO := G.cliqueNum_induce_le (A ∪ B)ᶜ
  have hSO : ∀ z ∈ ({a₀, b₁, b₂} : Set V), z ∈ A ∪ B := by
    rintro _ (rfl | rfl | rfl)
    exacts [Or.inl ha₀, Or.inr hb₁, Or.inr hb₂]
  have hAB := Set.disjoint_left.mp h.disjoint
  have hAB' : ∀ {b}, b ∈ B → a₀ ≠ b := fun hb h => hAB ha₀ (h ▸ hb)
  -- `A` has another vertex, since `b₁` has a nonneighbour in `A`
  obtain ⟨a₁, ha₁, hba₁⟩ := (h.symm.exists_adj_and_not_adj hb₁).2
  have hb₁₂ : b₁ ≠ b₂ := fun h => h₂ (h ▸ h₁)
  -- the weights of `a₀`, `b₁` and `b₂`
  obtain ⟨w, hwa, hwb₁, hwb₂, hsum⟩ := exists_weights (hAB' hb₁) (hAB' hb₂) hb₁₂
    (G.induce A).cliqueNum ((G.induce (A ∪ B)).cliqueNum - (G.induce A).cliqueNum)
    (if G.Adj b₁ b₂ then (G.induce A).cliqueNum + (G.induce B).cliqueNum -
      (G.induce (A ∪ B)).cliqueNum else (G.induce B).cliqueNum)
  -- colour the other vertices, where `a₀`, `b₁` and `b₂` get sets of colours of these sizes
  obtain ⟨c, φ, hφw, hφ, hcφ⟩ := exists_colouring_and_sets (n := G.cliqueNum)
    (X := (A ∪ B)ᶜ) (S := {a₀, b₁, b₂}) (Set.disjoint_left.mpr fun x hx hxS => hx (hSO x hxS))
    (hG.isPerfect_induce_of_ne_univ fun h => by
      rcases (h ▸ Set.mem_univ a₁ : a₁ ∈ (A ∪ B)ᶜ ∪ {a₀, b₁, b₂}) with h | h | rfl | rfl
      exacts [h (Or.inl ha₁), hba₁ (h ▸ h₁.symm), hAB ha₁ hb₁, hAB ha₁ hb₂]) w
    fun L hLS hL N hNO hNadj => by
      -- the weight of a clique `L` of these vertices and the clique number of its common neighbours
      -- add up to at most `ω(G)`
      rw [hsum L hLS]
      have hNA : a₀ ∈ L → N ⊆ {x | VertexComplete G x A} := fun h' x hx =>
        h.vertexComplete_left (hNO hx) ha₀ (hNadj x hx a₀ h')
      have hNB : ∀ b ∈ B, b ∈ L → N ⊆ {x | VertexComplete G x B} := fun b hb h' x hx =>
        h.vertexComplete_right (hNO hx) hb (hNadj x hx b h')
      by_cases ha₀L : a₀ ∈ L <;> by_cases hb₁L : b₁ ∈ L <;> by_cases hb₂L : b₂ ∈ L <;>
        simp only [ha₀L, hb₁L, hb₂L, ite_true, ite_false]
      · exact absurd (hL ha₀L hb₂L (hAB' hb₂)) h₂
      · have := cliqueNum_induce_mono G (Set.subset_inter (hNA ha₀L) (hNB b₁ hb₁ hb₁L))
        omega
      · exact absurd (hL ha₀L hb₂L (hAB' hb₂)) h₂
      · have := cliqueNum_induce_mono G (hNA ha₀L)
        omega
      · have := cliqueNum_induce_mono G (hNB b₁ hb₁ hb₁L)
        rw [ite_eq_left (hL hb₁L hb₂L hb₁₂)]
        omega
      · have := cliqueNum_induce_mono G (hNB b₁ hb₁ hb₁L)
        omega
      · have := cliqueNum_induce_mono G (hNB b₂ hb₂ hb₂L)
        split_ifs <;> omega
      · have := cliqueNum_induce_mono G hNO
        omega
  have ha₀S : a₀ ∈ ({a₀, b₁, b₂} : Set V) := Or.inl rfl
  have hb₁S : b₁ ∈ ({a₀, b₁, b₂} : Set V) := Or.inr (Or.inl rfl)
  have hb₂S : b₂ ∈ ({a₀, b₁, b₂} : Set V) := Or.inr (Or.inr rfl)
  have hφa := (hφw a₀ ha₀S).trans hwa
  have hφb₁ := (hφw b₁ hb₁S).trans hwb₁
  have hφb₂ := (hφw b₂ hb₂S).trans hwb₂
  refine ⟨c, φ a₀, φ b₁ ∪ φ b₂, hφa, ?_, ?_, fun x hx hxA => hcφ x hx a₀ ha₀S (hxA a₀ ha₀),
    fun x hx hxB h => h.elim (hcφ x hx b₁ hb₁S (hxB b₁ hb₁)) (hcφ x hx b₂ hb₂S (hxB b₂ hb₂))⟩
  · -- the vertices `b₁` and `b₂` have at least `ω(B)` colours
    by_cases hbb : G.Adj b₁ b₂
    · rw [ite_eq_left hbb] at hφb₂
      rw [Set.ncard_union_eq (hφ b₁ hb₁S b₂ hb₂S hbb)]
      omega
    · rw [ite_eq_right hbb] at hφb₂
      exact hφb₂.ge.trans (Set.ncard_le_ncard Set.subset_union_right)
  · -- the vertices `a₀` and `b₁` have at least `ω(A ∪ B)` colours
    refine le_trans ?_ (Set.ncard_le_ncard
      (Set.union_subset_union_right (φ a₀) (Set.subset_union_left (s := φ b₁) (t := φ b₂))))
    rw [Set.ncard_union_eq (hφ a₀ ha₀S b₁ hb₁S h₁)]
    omega

/-- Let `c` be complete to `A` and `B`, let `d` be complete to `A`, let `e` be complete to `B` and
anticomplete to `A`, and let `d` and `e` be adjacent. Let `i ≤ ω(A)` and `j` be numbers with
`ω(B) ≤ i + j` and `ω(A ∪ B) ≤ ω(A) + j`. Then `B` has a subset `B'` with `ω(A ∪ B') ≤ ω(A)`,
`ω(B') ≤ i` and `ω(B \ B') ≤ j`. To see this, colour `A ∪ B` with `ω(A) + j` colours such that `A`
misses a set of `j` colours, and `B` misses a set of `ω(A) - i` other colours. The vertices `d` and
`e` with these weights give such a colouring. -/
private theorem exists_subset_right [Finite V] (hG : MinimumImperfect G) {c d e : V}
    (hcA : VertexComplete G c A) (hcB : VertexComplete G c B) (hcd : c ≠ d) (hce : c ≠ e)
    (hd : d ∉ A ∪ B) (he : e ∉ A ∪ B) (hdA : VertexComplete G d A) (hdB : VertexAnticomplete G d B)
    (heB : VertexComplete G e B) (heA : VertexAnticomplete G e A) (hde : G.Adj d e) {i j : ℕ}
    (hi : i ≤ (G.induce A).cliqueNum) (hB : (G.induce B).cliqueNum ≤ i + j)
    (hm : (G.induce (A ∪ B)).cliqueNum ≤ (G.induce A).cliqueNum + j) :
    ∃ B' ⊆ B, (G.induce (A ∪ B')).cliqueNum ≤ (G.induce A).cliqueNum ∧
      (G.induce B').cliqueNum ≤ i ∧ (G.induce (B \ B')).cliqueNum ≤ j := by
  classical
  -- give `d` the weight `j` and `e` the weight `ω(A) - i`
  obtain ⟨w, hwd, hwe, -, hsum⟩ := exists_weights hde.ne hcd.symm hce.symm j
    ((G.induce A).cliqueNum - i) 0
  -- colour `A ∪ B` with `ω(A) + j` colours, where `d` and `e` get sets of colours of these sizes
  obtain ⟨col, φ, hφw, hφ, hcφ⟩ := exists_colouring_and_sets (n := (G.induce A).cliqueNum + j)
    (X := A ∪ B) (S := {d, e})
    (Set.disjoint_left.mpr fun x hx hxS => by rcases hxS with rfl | rfl <;> contradiction)
    (hG.isPerfect_induce_of_ne_univ fun h => by
      rcases (h ▸ Set.mem_univ c : c ∈ A ∪ B ∪ {d, e}) with (h | h) | h | h
      exacts [G.irrefl (hcA c h), G.irrefl (hcB c h), hcd h, hce h]) w
    fun L hLS hL N hNAB hNadj => by
      rw [hsum L fun v hv => (hLS hv).imp_right Or.inl]
      -- the neighbours of `d` lie in `A`, and those of `e` in `B`
      have hNd : d ∈ L → N ⊆ A := fun h x hx =>
        (hNAB hx).resolve_right fun hxB => hdB x hxB (hNadj x hx d h).symm
      have hNe : e ∈ L → N ⊆ B := fun h x hx =>
        (hNAB hx).resolve_left fun hxA => heA x hxA (hNadj x hx e h).symm
      by_cases hdL : d ∈ L <;> by_cases heL : e ∈ L <;>
        simp only [hdL, heL, ite_true, ite_false, ite_self]
      · rw [Set.eq_empty_of_forall_notMem fun x hx =>
          hdB x (hNe heL hx) (hdA x (hNd hdL hx)), SimpleGraph.cliqueNum_of_isEmpty]
        omega
      · have := cliqueNum_induce_mono G (hNd hdL)
        omega
      · have := cliqueNum_induce_mono G (hNe heL)
        omega
      · have := cliqueNum_induce_mono G hNAB
        omega
  have hdS : d ∈ ({d, e} : Set V) := Or.inl rfl
  have heS : e ∈ ({d, e} : Set V) := Or.inr rfl
  have hφd := (hφw d hdS).trans hwd
  have hφe := (hφw e heS).trans hwe
  -- let `B'` be the set of vertices of `B` whose colours are not among those of `d`
  refine ⟨{x ∈ B | ∀ hx : x ∈ A ∪ B, col ⟨x, hx⟩ ∉ φ d}, Set.sep_subset _ _, ?_, ?_, ?_⟩
  · refine le_trans (cliqueNum_le_ncard_of_colouring col (T := (φ d)ᶜ) fun x hx => ?_) ?_
    · rcases hx with hx | hx
      exacts [⟨Or.inl hx, hcφ x _ d hdS (hdA x hx).symm⟩, ⟨Or.inr hx.1, hx.2 _⟩]
    · have := (Set.ncard_add_ncard_compl (φ d)).trans (Nat.card_fin _)
      omega
  · refine le_trans (cliqueNum_le_ncard_of_colouring col (T := (φ d ∪ φ e)ᶜ) fun x hx =>
      ⟨Or.inr hx.1, fun h => h.elim (hx.2 _) (hcφ x _ e heS (heB x hx.1).symm)⟩) ?_
    have := (Set.ncard_add_ncard_compl (φ d ∪ φ e)).trans (Nat.card_fin _)
    rw [Set.ncard_union_eq (hφ d hdS e heS hde)] at this
    omega
  · refine le_trans (cliqueNum_le_ncard_of_colouring col (T := φ d) fun x hx =>
      ⟨Or.inr hx.1, by_contra fun h => hx.2 ⟨hx.1, fun _ => h⟩⟩) hφd.le

/-- Let `(A, B)` be a proper homogeneous pair of a minimum imperfect graph. Then there are no
adjacent vertices `d` and `e` such that `d` is complete to `A` and anticomplete to `B`, and `e` is
anticomplete to `A` and complete to `B`. -/
private theorem false_of_adj [Finite V] (hG : MinimumImperfect G)
    (h : IsProperHomogeneousPair G A B) {d e : V} (hdA : VertexComplete G d A)
    (hdB : VertexAnticomplete G d B) (heB : VertexComplete G e B) (heA : VertexAnticomplete G e A)
    (hde : G.Adj d e) : False := by
  have hd : d ∉ A ∪ B := (h.notMem_iff_left d).mpr (Or.inl hdA)
  have he : e ∉ A ∪ B := (h.notMem_iff_right e).mpr (Or.inl heB)
  obtain ⟨c, hcA, hcB⟩ := h.exists_complete_complete
  obtain ⟨a₀, ha₀⟩ := h.left_nonempty
  obtain ⟨⟨b₁, hb₁, h₁⟩, b₂, hb₂, h₂⟩ := h.exists_adj_and_not_adj ha₀
  obtain ⟨col, S, T, hS, hT, hST, hcolS, hcolT⟩ :=
    exists_colouring_compl hG h ha₀ hb₁ hb₂ h₁ h₂
  have hSc := (Set.ncard_add_ncard_compl S).trans (Nat.card_fin _)
  have hSTc := (Set.ncard_add_ncard_compl (S ∪ T)).trans (Nat.card_fin _)
  have hSsplit := Set.ncard_inter_add_ncard_sdiff_eq_ncard S T
  have hTsplit := Set.ncard_inter_add_ncard_sdiff_eq_ncard T S
  rw [Set.inter_comm] at hTsplit
  have hUnion := Set.ncard_sdiff_add_ncard T S
  rw [Set.union_comm] at hUnion
  have hcd : c ≠ d := fun h => hdB b₁ hb₁ (h ▸ hcB b₁ hb₁)
  have hce : c ≠ e := fun h => heA a₀ ha₀ (h ▸ hcA a₀ ha₀)
  obtain ⟨B', hB', hAB', hi, hj⟩ := exists_subset_right hG hcA hcB hcd hce hd he hdA hdB
    heB heA hde (i := (S ∩ T).ncard) (j := (T \ S).ncard) (by omega) (by omega) (by omega)
  -- the two parts of `V(G)`
  let O : Set V := {x | ∃ hx : x ∉ A ∪ B, col ⟨x, hx⟩ ∈ S}
  let P : Set V := {x | ∃ hx : x ∉ A ∪ B, col ⟨x, hx⟩ ∉ S}
  have hcompl : (A ∪ B' ∪ O)ᶜ = B \ B' ∪ P := by
    ext x
    by_cases hx : x ∈ A ∪ B
    · have hxO : x ∉ O := fun h => h.1 hx
      have hxP : x ∉ P := fun h => h.1 hx
      have := hx.resolve_left
      simp only [Set.mem_compl_iff, Set.mem_union, hxO, hxP, or_false, Set.mem_sdiff]
      tauto
    · have hxA : x ∉ A := fun h => hx (Or.inl h)
      have hxB : x ∉ B := fun h => hx (Or.inr h)
      have hxB' : x ∉ B' := fun h => hxB (hB' h)
      have hxP : x ∈ P ↔ x ∉ O := ⟨fun h h' => h.2 h'.2, fun h => ⟨hx, fun h' => h ⟨hx, h'⟩⟩⟩
      simp [hxA, hxB, hxB', hxP]
  have hlt := hG.cliqueNum_lt_add (X := A ∪ B' ∪ O) ⟨a₀, Or.inl (Or.inl ha₀)⟩
    ⟨d, hcompl ▸ Or.inr ⟨hd, hcolS d hd hdA⟩⟩
  rw [hcompl] at hlt
  have h₁ : (G.induce (A ∪ B' ∪ O)).cliqueNum ≤ (G.induce A).cliqueNum := by
    refine cliqueNum_induce_union_le_of_adj hAB' (le_trans (cliqueNum_le_ncard_of_colouring col
      fun x hx => hx) hS.le) (X' := B') (Y' := {x ∈ O | VertexComplete G x B}) ?_ ?_
    · rintro x (hx | hx) y hy hxy
      · exact absurd hy.2 (hcolS y hy.1 (h.vertexComplete_left hy.1 hx hxy.symm))
      · exact ⟨hx, hy, h.vertexComplete_right hy.1 (hB' hx) hxy.symm⟩
    · have := cliqueNum_le_ncard_of_colouring col (T := S \ T)
        (Y := {x ∈ O | VertexComplete G x B}) fun x hx =>
          ⟨hx.1.1, hx.1.2, hcolT x hx.1.1 hx.2⟩
      omega
  have h₂ : (G.induce (B \ B' ∪ P)).cliqueNum ≤ G.cliqueNum - (G.induce A).cliqueNum := by
    refine cliqueNum_induce_union_le_of_adj (by omega) (le_trans (cliqueNum_le_ncard_of_colouring
      col (T := Sᶜ) fun x hx => hx) (by omega)) (X' := B \ B')
      (Y' := {x ∈ P | VertexComplete G x B}) ?_ ?_
    · exact fun x hx y hy hxy => ⟨hx, hy, h.vertexComplete_right hy.1 hx.1 hxy.symm⟩
    · have := cliqueNum_le_ncard_of_colouring col (T := (S ∪ T)ᶜ)
        (Y := {x ∈ P | VertexComplete G x B}) fun x hx =>
          ⟨hx.1.1, fun h => h.elim hx.1.2 (hcolT x hx.1.1 hx.2)⟩
      omega
  omega

/-- A minimum imperfect graph admits no proper homogeneous pair. This is a result of Chvátal and
Sbihi. -/
theorem MinimumImperfect.not_admitsProperHomogeneousPair [Finite V] {G : SimpleGraph V}
    (hG : MinimumImperfect G) : ¬ AdmitsProperHomogeneousPair G := by
  rintro ⟨A, B, h⟩
  obtain ⟨d, hdA, hdB⟩ := h.exists_complete_anticomplete
  obtain ⟨e, heA, heB⟩ := h.exists_anticomplete_complete
  by_cases hde : G.Adj d e
  · exact false_of_adj hG h hdA hdB heB heA hde
  · -- in the complement `d` and `e` change places
    have hd : d ∉ A ∪ B := (h.notMem_iff_left d).mpr (Or.inl hdA)
    have he : e ∉ A ∪ B := (h.notMem_iff_right e).mpr (Or.inl heB)
    obtain ⟨a, ha⟩ := h.left_nonempty
    exact false_of_adj hG.compl h.compl
      (vertexComplete_compl_iff.mpr fun x hx =>
        ⟨(ne_of_mem_of_not_mem hx fun h => he (Or.inl h)).symm, heA x hx⟩)
      (fun b hb h => h.2 (heB b hb))
      (vertexComplete_compl_iff.mpr fun x hx =>
        ⟨(ne_of_mem_of_not_mem hx fun h => hd (Or.inr h)).symm, hdB x hx⟩)
      (fun a ha h => h.2 (hdA a ha)) ⟨fun h => heA a ha (h ▸ hdA a ha), fun h => hde h.symm⟩

end PaperLib.PerfectGraph
