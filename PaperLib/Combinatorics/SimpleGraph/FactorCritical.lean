module

public import PaperLib.NumberTheory.PseudoCographsPolar.PseudoCograph
public import Mathlib.Combinatorics.SimpleGraph.Matching

import Mathlib.Combinatorics.SimpleGraph.Tutte
import Mathlib.Tactic.Linarith

/-!
# Mader's Edge-Connectivity Theorem and Factor-Criticality of Vertex-Transitive Graphs

This module develops edge-cut submodularity, Mader's edge-connectivity theorem for finite
connected vertex-transitive graphs, factor-critical graphs (`SimpleGraph.IsFactorCritical`),
the Little–Grant–Holton / Lovász factor-criticality theorem for odd-order connected
vertex-transitive graphs, and its specialization to connected additive Cayley graphs on finite
abelian groups of odd order.

## Main declarations

* **Edge-cut cardinality and submodularity**:
  `SimpleGraph.directedCutCard`, `SimpleGraph.directedCutCard_def`,
  `SimpleGraph.directedCutCard_eq_sum_sdiff`, `SimpleGraph.directedCutCard_empty`,
  `SimpleGraph.directedCutCard_univ`, `SimpleGraph.directedCutCard_compl`,
  `SimpleGraph.directedCutCard_singleton`, `SimpleGraph.directedCutCard_map_iso`,
  `SimpleGraph.directedCutCard_submodular`, `SimpleGraph.directedCutCard_pos_of_connected`.
* **Mader's edge-connectivity theorem**:
  `SimpleGraph.IsVertexTransitive.degree_eq`,
  `SimpleGraph.IsVertexTransitive.degree_le_directedCutCard`.
* **Factor-critical graphs and odd-order vertex-transitive theorem**:
  `SimpleGraph.IsFactorCritical`, `SimpleGraph.isFactorCritical_def`,
  `SimpleGraph.isFactorCritical_iff`, `SimpleGraph.Iso.isFactorCritical_iff`,
  `SimpleGraph.IsFactorCritical.exists_involution_adj`,
  `SimpleGraph.IsVertexTransitive.isFactorCritical_of_odd_card`,
  `SimpleGraph.IsVertexTransitive.exists_involution_adj_of_odd_card`.
* **Additive Cayley connectedness and involution pairing**:
  `SimpleGraph.addCayley_connected_of_closure_eq_top`,
  `SimpleGraph.exists_addCayley_involution_of_odd_card`.
* **Concrete `[Nontrivial]` witnesses**:
  `SimpleGraph.isFactorCritical_top_fin_three`,
  `SimpleGraph.not_isFactorCritical_top_fin_two`,
  `SimpleGraph.exists_isFactorCritical_fin_three`,
  `SimpleGraph.exists_not_isFactorCritical_fin_two`.

## References

* Noga Alon, *Connectivity Graph-Codes*, arXiv:2308.07653 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace SimpleGraph

/-! ### 1. Edge-Cut Cardinality and Submodularity -/

section DirectedCut

variable {V W : Type*} [Fintype V] [DecidableEq V]

/-- The number of edges of `G` with one endpoint in `S` and the other in `Sᶜ`, counted as ordered
pairs `(u, v) ∈ S ×ˢ Sᶜ` with `G.Adj u v`. -/
def directedCutCard (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) : ℕ :=
  ((S ×ˢ Sᶜ).filter fun p ↦ G.Adj p.1 p.2).card

/-- Definitional equality for `SimpleGraph.directedCutCard`. -/
theorem directedCutCard_def (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    directedCutCard G S = ((S ×ˢ Sᶜ).filter fun p ↦ G.Adj p.1 p.2).card := rfl

private lemma directedCutCard_eq_sum_indicator (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) :
    directedCutCard G S =
      ∑ p : V × V, if p.1 ∈ S ∧ p.2 ∉ S ∧ G.Adj p.1 p.2 then 1 else 0 := by
  rw [directedCutCard, Finset.sum_boole, Nat.cast_id]
  congr 1
  ext ⟨u, v⟩
  simp [and_assoc]

/-- The edge-cut cardinality `directedCutCard G S` equals the sum over `x ∈ S` of the number of
neighbors of `x` lying outside `S`. -/
theorem directedCutCard_eq_sum_sdiff (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    directedCutCard G S = ∑ x ∈ S, (G.neighborFinset x \ S).card := by
  rw [directedCutCard, Finset.card_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [← Finset.card_filter]
  congr 1
  ext y
  simp [and_comm]

@[simp, grind =]
theorem directedCutCard_empty (G : SimpleGraph V) [DecidableRel G.Adj] :
    directedCutCard G ∅ = 0 := by
  simp [directedCutCard_eq_sum_sdiff]

@[simp, grind =]
theorem directedCutCard_univ (G : SimpleGraph V) [DecidableRel G.Adj] :
    directedCutCard G Finset.univ = 0 := by
  simp [directedCutCard]

/-- Complement symmetry of edge-cut cardinality: `directedCutCard G Sᶜ = directedCutCard G S`. -/
@[simp, grind =]
theorem directedCutCard_compl (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    directedCutCard G Sᶜ = directedCutCard G S := by
  rw [directedCutCard, directedCutCard, compl_compl]
  refine Finset.card_bij (fun p _ ↦ p.swap) ?_ ?_ ?_
  · intro ⟨u, v⟩ hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_compl, Prod.fst_swap,
      Prod.snd_swap] at hp ⊢
    exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2.symm⟩
  · intro p₁ _ p₂ _ h
    exact Prod.swap_injective h
  · intro ⟨u, v⟩ hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_compl] at hp
    exact ⟨(v, u), by simp [hp.1.1, hp.1.2, hp.2.symm], rfl⟩

/-- The edge-cut cardinality of a singleton `{v}` equals `G.degree v`. -/
@[simp, grind =]
theorem directedCutCard_singleton (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    directedCutCard G {v} = G.degree v := by
  rw [directedCutCard_eq_sum_sdiff, Finset.sum_singleton, ← G.card_neighborFinset_eq_degree]
  congr 1
  ext w
  simp only [Finset.mem_sdiff, mem_neighborFinset, Finset.mem_singleton, and_iff_left_iff_imp]
  intro h hw
  exact G.ne_of_adj h hw.symm

/-- Graph isomorphisms preserve `directedCutCard`. -/
theorem directedCutCard_map_iso [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (φ : G ≃g H) (S : Finset V) :
    directedCutCard H (S.map φ.toEquiv.toEmbedding) = directedCutCard G S := by
  rw [directedCutCard, directedCutCard]
  refine Finset.card_bij (fun p _ ↦ (φ.symm p.1, φ.symm p.2)) ?_ ?_ ?_
  · intro ⟨u, v⟩ hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_compl, Finset.mem_map,
      Equiv.coe_toEmbedding] at hp ⊢
    obtain ⟨⟨⟨u', hu', rfl⟩, hv⟩, hadj⟩ := hp
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · simpa using hu'
    · intro h
      exact hv ⟨φ.symm v, h, φ.apply_symm_apply v⟩
    · simpa using φ.symm.map_adj_iff.mpr hadj
  · intro ⟨u₁, v₁⟩ _ ⟨u₂, v₂⟩ _ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (φ.symm.injective h.1) (φ.symm.injective h.2)
  · intro ⟨u, v⟩ hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_compl] at hp
    refine ⟨(φ u, φ v), ?_, by simp⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_compl, Finset.mem_map,
      Equiv.coe_toEmbedding]
    refine ⟨⟨⟨u, hp.1.1, rfl⟩, ?_⟩, φ.map_adj_iff.mpr hp.2⟩
    rintro ⟨w, hw, hwu⟩
    exact hp.1.2 (φ.injective hwu ▸ hw)

/-- **Submodularity of edge cuts**: for any `A B : Finset V`,
`directedCutCard G (A ∩ B) + directedCutCard G (A ∪ B) ≤ directedCutCard G A + directedCutCard G B`.
-/
theorem directedCutCard_submodular (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) :
    directedCutCard G (A ∩ B) + directedCutCard G (A ∪ B) ≤
      directedCutCard G A + directedCutCard G B := by
  simp only [directedCutCard_eq_sum_indicator, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun p _ ↦ ?_
  by_cases ha1 : p.1 ∈ A <;> by_cases hb1 : p.1 ∈ B <;>
    by_cases ha2 : p.2 ∈ A <;> by_cases hb2 : p.2 ∈ B <;>
    by_cases hadj : G.Adj p.1 p.2 <;>
    simp [ha1, hb1, ha2, hb2, hadj]

/-- In a finite connected graph, every proper nonempty vertex cut has strictly positive edge-cut
cardinality. -/
theorem directedCutCard_pos_of_connected {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) {S : Finset V} (hS : S.Nonempty) (hSc : Sᶜ.Nonempty) :
    0 < directedCutCard G S := by
  obtain ⟨u, hu⟩ := hS
  obtain ⟨v, hv⟩ := hSc
  rw [Finset.mem_compl] at hv
  obtain ⟨p⟩ := hconn u v
  suffices ∃ x ∈ S, ∃ y ∉ S, G.Adj x y by
    obtain ⟨x, hx, y, hy, hxy⟩ := this
    rw [directedCutCard, Finset.card_pos]
    exact ⟨(x, y), by simp [hx, hy, hxy]⟩
  induction p with
  | nil => exact (hv hu).elim
  | @cons a b c hab q ih =>
    by_cases hb : b ∈ S
    · exact ih hb hv
    · exact ⟨a, hu, b, hb, hab⟩

end DirectedCut

/-! ### 2. Mader's Edge-Connectivity Theorem -/

section Mader

variable {V : Type*} {G : SimpleGraph V}

/-- Every locally finite vertex-transitive graph has constant vertex degree. -/
theorem IsVertexTransitive.degree_eq [G.LocallyFinite]
    (hvt : G.IsVertexTransitive) (u v : V) : G.degree u = G.degree v := by
  obtain ⟨φ, hφ⟩ := isVertexTransitive_iff.mp hvt u v
  rw [← hφ, φ.degree_eq u]

private lemma mader_atomic_cut_block [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    {lam : ℕ} (hlam_min : ∀ T : Finset V, T.Nonempty → Tᶜ.Nonempty → lam ≤ directedCutCard G T)
    {A : Finset V} (hA_ne : A.Nonempty) (hA_half : 2 * A.card ≤ Fintype.card V)
    (hA_lam : directedCutCard G A = lam)
    (hA_min : ∀ B : Finset V, B.Nonempty → 2 * B.card ≤ Fintype.card V →
      directedCutCard G B = lam → A.card ≤ B.card)
    (φ : G ≃g G) :
    A.map φ.toEquiv.toEmbedding = A ∨ Disjoint A (A.map φ.toEquiv.toEmbedding) := by
  set B := A.map φ.toEquiv.toEmbedding
  by_cases hdisj : Disjoint A B
  · exact Or.inr hdisj
  · left
    by_contra hne
    have hB_card : B.card = A.card := Finset.card_map _
    have hB_lam : directedCutCard G B = lam := by
      simpa [B] using (directedCutCard_map_iso φ A).trans hA_lam
    have hAB_ne : (A ∩ B).Nonempty := Finset.not_disjoint_iff_nonempty_inter.mp hdisj
    have hAB_lt : (A ∩ B).card < A.card := by
      apply Finset.card_lt_card
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨Finset.inter_subset_left, fun heq ↦ hne ?_⟩
      exact (Finset.eq_of_subset_of_card_le (Finset.inter_eq_left.mp heq) hB_card.le).symm
    have hAB_half : 2 * (A ∩ B).card ≤ Fintype.card V := by omega
    have hAB_compl_ne : (A ∩ B)ᶜ.Nonempty := by
      rw [← Finset.card_pos, Finset.card_compl]
      have : 0 < (A ∩ B).card := Finset.card_pos.mpr hAB_ne
      omega
    have hAB_ge : lam ≤ directedCutCard G (A ∩ B) := hlam_min (A ∩ B) hAB_ne hAB_compl_ne
    have hU_ne : (A ∪ B).Nonempty := hA_ne.mono Finset.subset_union_left
    have hU_lt : (A ∪ B).card < Fintype.card V := by
      have hcard_u : (A ∪ B).card + (A ∩ B).card = A.card + B.card :=
        Finset.card_union_add_card_inter A B
      have hpos : 0 < (A ∩ B).card := Finset.card_pos.mpr hAB_ne
      omega
    have hU_compl_ne : (A ∪ B)ᶜ.Nonempty := by
      rw [← Finset.card_pos, Finset.card_compl]
      omega
    have hU_ge : lam ≤ directedCutCard G (A ∪ B) := hlam_min (A ∪ B) hU_ne hU_compl_ne
    have hsubm := directedCutCard_submodular G A B
    have hAB_eq : directedCutCard G (A ∩ B) = lam := by omega
    have := hA_min (A ∩ B) hAB_ne hAB_half hAB_eq
    omega

/-- **Mader's edge-connectivity theorem**: in a finite connected vertex-transitive simple graph `G`,
every proper nonempty vertex cut `S` has edge-cut cardinality at least the common vertex degree
`G.degree v₀`. -/
theorem IsVertexTransitive.degree_le_directedCutCard [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (hconn : G.Connected) (hvt : G.IsVertexTransitive) (v₀ : V)
    {S : Finset V} (hS : S.Nonempty) (hSc : Sᶜ.Nonempty) :
    G.degree v₀ ≤ directedCutCard G S := by
  have hExCut : ∃ k : ℕ, ∃ T : Finset V, T.Nonempty ∧ Tᶜ.Nonempty ∧ directedCutCard G T = k :=
    ⟨directedCutCard G S, S, hS, hSc, rfl⟩
  let lam := Nat.find hExCut
  have hlam_spec : ∃ T : Finset V, T.Nonempty ∧ Tᶜ.Nonempty ∧ directedCutCard G T = lam :=
    Nat.find_spec hExCut
  have hlam_min : ∀ T : Finset V, T.Nonempty → Tᶜ.Nonempty → lam ≤ directedCutCard G T :=
    fun T hT hTc ↦ Nat.find_min' hExCut ⟨T, hT, hTc, rfl⟩
  suffices hdeg_le_lam : G.degree v₀ ≤ lam from hdeg_le_lam.trans (hlam_min S hS hSc)
  have hExHalf : ∃ m : ℕ, ∃ A : Finset V,
      A.card = m ∧ A.Nonempty ∧ 2 * A.card ≤ Fintype.card V ∧ directedCutCard G A = lam := by
    obtain ⟨T, hT, hTc, hTlam⟩ := hlam_spec
    by_cases hle : 2 * T.card ≤ Fintype.card V
    · exact ⟨T.card, T, rfl, hT, hle, hTlam⟩
    · refine ⟨Tᶜ.card, Tᶜ, rfl, hTc, ?_, by rw [directedCutCard_compl, hTlam]⟩
      have hsum : T.card + Tᶜ.card = Fintype.card V := Finset.card_add_card_compl T
      omega
  obtain ⟨A, hA_card, hA_ne, hA_half, hA_lam⟩ := Nat.find_spec hExHalf
  have hA_min : ∀ B : Finset V, B.Nonempty → 2 * B.card ≤ Fintype.card V →
      directedCutCard G B = lam → A.card ≤ B.card := fun B hB hBhalf hBlam ↦
    hA_card ▸ Nat.find_min' hExHalf ⟨B, rfl, hB, hBhalf, hBlam⟩
  obtain ⟨x₀, hx₀⟩ := hA_ne
  set kOut := (G.neighborFinset x₀ \ A).card
  have hOut_const : ∀ x ∈ A, (G.neighborFinset x \ A).card = kOut := by
    intro x hx
    obtain ⟨φ, hφ⟩ := isVertexTransitive_iff.mp hvt x₀ x
    have hfix : A.map φ.toEquiv.toEmbedding = A := by
      rcases mader_atomic_cut_block hlam_min ⟨x₀, hx₀⟩ hA_half hA_lam hA_min φ with hfix | hdisj
      · exact hfix
      · exfalso
        have hx_map : x ∈ A.map φ.toEquiv.toEmbedding :=
          Finset.mem_map.mpr ⟨x₀, hx₀, hφ⟩
        exact Finset.disjoint_left.mp hdisj hx hx_map
    have hmap_nb :
        (G.neighborFinset x₀ \ A).map φ.toEquiv.toEmbedding = G.neighborFinset x \ A := by
      ext y
      simp only [Finset.mem_map, Finset.mem_sdiff, mem_neighborFinset, Equiv.coe_toEmbedding]
      constructor
      · rintro ⟨z, ⟨hz_adj, hz_notA⟩, rfl⟩
        refine ⟨hφ ▸ φ.map_adj_iff.mpr hz_adj, fun hmem ↦ hz_notA ?_⟩
        rw [← hfix, Finset.mem_map] at hmem
        obtain ⟨w, hw, hwf⟩ := hmem
        exact φ.injective hwf ▸ hw
      · rintro ⟨hy_adj, hy_notA⟩
        refine ⟨φ.symm y, ⟨?_, ?_⟩, φ.apply_symm_apply y⟩
        · have : G.Adj (φ.symm x) (φ.symm y) := φ.symm.map_adj_iff.mpr hy_adj
          simpa [← hφ] using this
        · intro hmem
          apply hy_notA
          rw [← hfix, Finset.mem_map]
          exact ⟨φ.symm y, hmem, φ.apply_symm_apply y⟩
    rw [← hmap_nb, Finset.card_map]
  have hlam_eq : lam = A.card * kOut := by
    rw [← hA_lam, directedCutCard_eq_sum_sdiff, Finset.sum_congr rfl hOut_const,
      Finset.sum_const, smul_eq_mul]
  have hAc_ne : Aᶜ.Nonempty := by
    rw [← Finset.card_pos, Finset.card_compl]
    have : 0 < A.card := Finset.card_pos.mpr ⟨x₀, hx₀⟩
    omega
  have hlam_pos : 0 < lam := hA_lam ▸ directedCutCard_pos_of_connected hconn ⟨x₀, hx₀⟩ hAc_ne
  have hkOut_pos : 1 ≤ kOut := by
    by_contra h0
    have : kOut = 0 := by omega
    rw [this, mul_zero] at hlam_eq
    omega
  have hA_pos : 1 ≤ A.card := Finset.card_pos.mpr ⟨x₀, hx₀⟩
  have hin_le : (G.neighborFinset x₀ ∩ A).card ≤ A.card - 1 := by
    have hsub : G.neighborFinset x₀ ∩ A ⊆ A.erase x₀ := by
      intro y hy
      rw [Finset.mem_inter, mem_neighborFinset] at hy
      exact Finset.mem_erase.mpr ⟨(G.ne_of_adj hy.1).symm, hy.2⟩
    exact (Finset.card_le_card hsub).trans (by rw [Finset.card_erase_of_mem hx₀])
  have hdeg_split : G.degree v₀ = (G.neighborFinset x₀ ∩ A).card + kOut := by
    rw [hvt.degree_eq v₀ x₀, ← G.card_neighborFinset_eq_degree,
      ← Finset.card_inter_add_card_sdiff (G.neighborFinset x₀) A]
  by_cases hcase : G.degree v₀ ≤ A.card
  · have : A.card ≤ A.card * kOut := Nat.le_mul_of_pos_right A.card hkOut_pos
    omega
  · have h1 : G.degree v₀ + 1 ≤ A.card + kOut := by omega
    have h2 : A.card * (G.degree v₀ + 1 - A.card) ≤ A.card * kOut :=
      Nat.mul_le_mul_left A.card (by omega)
    have hquad : G.degree v₀ ≤ A.card * (G.degree v₀ + 1 - A.card) := by
      have hle : A.card ≤ G.degree v₀ + 1 := by omega
      have hdiff : A.card ≤ G.degree v₀ := by omega
      zify [hle]
      have ha1 : (1 : ℤ) ≤ (A.card : ℤ) := by omega
      have hd : (A.card : ℤ) ≤ (G.degree v₀ : ℤ) := by omega
      nlinarith
    omega

end Mader

/-! ### 3. Factor-Critical Graphs and Odd-Order Vertex-Transitive Theorem -/

section FactorCritical

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- A simple graph `G` on `V` is *factor-critical* (also called *hypomatchable*) if for every
vertex `v : V`, the induced subgraph `G.induce ({v}ᶜ : Set V)` obtained by deleting `v` admits a
perfect matching. -/
def IsFactorCritical (G : SimpleGraph V) : Prop :=
  ∀ v : V, ∃ M : (G.induce ({v}ᶜ : Set V)).Subgraph, M.IsPerfectMatching

/-- Definitional equality for `SimpleGraph.IsFactorCritical`. -/
theorem isFactorCritical_def (G : SimpleGraph V) :
    G.IsFactorCritical =
      ∀ v : V, ∃ M : (G.induce ({v}ᶜ : Set V)).Subgraph, M.IsPerfectMatching := rfl

/-- Logical characterization of `SimpleGraph.IsFactorCritical`. -/
@[simp, grind =]
theorem isFactorCritical_iff :
    G.IsFactorCritical ↔
      ∀ v : V, ∃ M : (G.induce ({v}ᶜ : Set V)).Subgraph, M.IsPerfectMatching := Iff.rfl

private def induceComplSingletonIso (e : G ≃g H) (v : V) :
    G.induce ({v}ᶜ : Set V) ≃g H.induce ({e v}ᶜ : Set W) where
  toEquiv :=
    { toFun := fun x ↦ ⟨e x.val, fun h ↦ x.property (e.injective h)⟩
      invFun := fun y ↦ ⟨e.symm y.val, fun h ↦ y.property (by simpa using congrArg e h)⟩
      left_inv := fun ⟨x, _⟩ ↦ Subtype.ext (e.symm_apply_apply x)
      right_inv := fun ⟨y, _⟩ ↦ Subtype.ext (e.apply_symm_apply y) }
  map_rel_iff' := e.map_rel_iff

private lemma exists_isPerfectMatching_of_iso (e : G ≃g H)
    (h : ∃ M : G.Subgraph, M.IsPerfectMatching) :
    ∃ M : H.Subgraph, M.IsPerfectMatching := by
  obtain ⟨M, hM⟩ := h
  refine ⟨M.map e.toHom, (Subgraph.Iso.isMatching_map e).mpr hM.1, ?_⟩
  intro w
  exact ⟨e.symm w, hM.2 (e.symm w), e.apply_symm_apply w⟩

/-- Graph isomorphisms preserve factor-criticality. -/
theorem Iso.isFactorCritical_iff (e : G ≃g H) :
    G.IsFactorCritical ↔ H.IsFactorCritical := by
  constructor
  · intro hG w
    exact exists_isPerfectMatching_of_iso (induceComplSingletonIso e.symm w).symm (hG (e.symm w))
  · intro hH v
    exact exists_isPerfectMatching_of_iso (induceComplSingletonIso e v).symm (hH (e v))

/-- Deleting any vertex `v` from a factor-critical graph yields a fixed-point-free involution on
`{x : V // x ≠ v}` pairing adjacent vertices in `G`. -/
theorem IsFactorCritical.exists_involution_adj (hfc : G.IsFactorCritical) (v : V) :
    ∃ τ : {x : V // x ≠ v} → {x : V // x ≠ v},
      (∀ x, τ (τ x) = x) ∧ (∀ x, τ x ≠ x) ∧ (∀ x, G.Adj x.val (τ x).val) := by
  classical
  obtain ⟨M, hM⟩ := hfc v
  have huniq : ∀ x : ({v}ᶜ : Set V), ∃! y : ({v}ᶜ : Set V), M.Adj x y :=
    Subgraph.isPerfectMatching_iff.mp hM
  let τ : {x : V // x ≠ v} → {x : V // x ≠ v} := fun x ↦
    let x' : ({v}ᶜ : Set V) := ⟨x.val, x.property⟩
    let y' := (huniq x').choose
    ⟨y'.val, y'.property⟩
  have hMadj : ∀ x : {x : V // x ≠ v}, M.Adj ⟨x.val, x.property⟩ ⟨(τ x).val, (τ x).property⟩ :=
    fun x ↦ (huniq ⟨x.val, x.property⟩).choose_spec.1
  refine ⟨τ, fun x ↦ ?_, fun x h ↦ ?_, fun x ↦ (hMadj x).adj_sub⟩
  · have h1 : M.Adj ⟨(τ x).val, (τ x).property⟩ ⟨(τ (τ x)).val, (τ (τ x)).property⟩ := hMadj (τ x)
    have h2 : M.Adj ⟨(τ x).val, (τ x).property⟩ ⟨x.val, x.property⟩ := (hMadj x).symm
    have heq := (huniq ⟨(τ x).val, (τ x).property⟩).unique h1 h2
    exact Subtype.ext (congrArg Subtype.val heq)
  · have hadj : G.Adj x.val (τ x).val := (hMadj x).adj_sub
    rw [h] at hadj
    exact G.loopless.irrefl x.val hadj

private lemma directedCutCard_eq_sum_inter_of_subset [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] {C S : Finset V} (hdisj : Disjoint C S)
    (hnb : ∀ x ∈ C, G.neighborFinset x \ C ⊆ S) :
    directedCutCard G C = ∑ y ∈ S, (G.neighborFinset y ∩ C).card := by
  rw [directedCutCard_eq_sum_sdiff]
  have h1 :
      ∑ x ∈ C, (G.neighborFinset x \ C).card =
        ((C ×ˢ S).filter fun p ↦ G.Adj p.1 p.2).card := by
    rw [Finset.card_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    rw [← Finset.card_filter]
    congr 1
    ext y
    simp only [Finset.mem_sdiff, mem_neighborFinset, Finset.mem_filter]
    refine ⟨fun ⟨hadj, hyC⟩ ↦ ⟨hnb x hx (Finset.mem_sdiff.mpr
      ⟨(mem_neighborFinset G x y).mpr hadj, hyC⟩), hadj⟩,
      fun ⟨hyS, hadj⟩ ↦ ⟨hadj, fun hyC ↦ Finset.disjoint_left.mp hdisj hyC hyS⟩⟩
  have h2 :
      ∑ y ∈ S, (G.neighborFinset y ∩ C).card =
        ((C ×ˢ S).filter fun p ↦ G.Adj p.1 p.2).card := by
    rw [Finset.card_filter, Finset.sum_product_right]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [← Finset.card_filter]
    congr 1
    ext x
    simp only [Finset.mem_inter, mem_neighborFinset, Finset.mem_filter, adj_comm, and_comm]
  rw [h1, ← h2]

private lemma oddComponents_ge_add_two_of_isTutteViolator_even [Finite V]
    {G : SimpleGraph V} (heven : Even (Nat.card V)) {U : Set V}
    (hviol : G.IsTutteViolator U) :
    U.ncard + 2 ≤ ((⊤ : G.Subgraph).deleteVerts U).coe.oddComponents.ncard := by
  set k := ((⊤ : G.Subgraph).deleteVerts U).coe.oddComponents.ncard
  have hk_gt : U.ncard < k := hviol
  have hK_card : Nat.card ((⊤ : G.Subgraph).deleteVerts U).verts + U.ncard = Nat.card V := by
    rw [Subgraph.deleteVerts_verts, Subgraph.verts_top, Set.sdiff_eq, Set.univ_inter,
      Nat.card_coe_set_eq]
    exact Set.ncard_compl_add_ncard U
  have hk_odd_iff : Odd k ↔ Odd U.ncard := by
    rw [odd_ncard_oddComponents]
    obtain ⟨r, hr⟩ := heven
    constructor <;> intro h <;> obtain ⟨s, hs⟩ := h <;> exact ⟨r - s - 1, by omega⟩
  by_contra hlt
  have heq : k = U.ncard + 1 := by omega
  rw [heq] at hk_odd_iff
  by_cases hUodd : Odd U.ncard
  · have hkodd : Odd (U.ncard + 1) := hk_odd_iff.mpr hUodd
    obtain ⟨a, ha⟩ := hUodd
    obtain ⟨b, hb⟩ := hkodd
    omega
  · exact hUodd (hk_odd_iff.mp (Nat.not_odd_iff_even.mp hUodd).add_one)

/-- **Little–Grant–Holton / Lovász factor-criticality theorem**: every finite connected
vertex-transitive simple graph of odd order is factor-critical. -/
theorem IsVertexTransitive.isFactorCritical_of_odd_card [Finite V]
    (hconn : G.Connected) (hvt : G.IsVertexTransitive) (hodd : Odd (Nat.card V)) :
    G.IsFactorCritical := by
  classical
  have : Fintype V := Fintype.ofFinite V
  intro v₀
  set H := G.induce ({v₀}ᶜ : Set V)
  rw [SimpleGraph.tutte]
  intro U hviol
  set K := ((⊤ : H.Subgraph).deleteVerts U).coe
  set k := K.oddComponents.ncard
  have hH_card : Nat.card ({v₀}ᶜ : Set V) = Fintype.card V - 1 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_compl_set, @Fintype.card_unique ({v₀} : Set V) _]
  have hV_odd : Odd (Fintype.card V) := by rwa [← Nat.card_eq_fintype_card]
  have hH_even : Even (Nat.card ({v₀}ᶜ : Set V)) := by
    rw [hH_card]
    obtain ⟨m, hm⟩ := hV_odd
    exact ⟨m, by omega⟩
  have hk_ge : U.ncard + 2 ≤ k := oddComponents_ge_add_two_of_isTutteViolator_even hH_even hviol
  let S : Finset V := insert v₀ (U.toFinset.map ⟨Subtype.val, Subtype.val_injective⟩)
  have hS_card : S.card = U.ncard + 1 := by
    have hv₀_not : v₀ ∉ U.toFinset.map ⟨Subtype.val, Subtype.val_injective⟩ := by
      simp only [Finset.mem_map, Set.mem_toFinset, Function.Embedding.coeFn_mk]
      rintro ⟨⟨x, hx⟩, _, hxv⟩
      exact hx hxv
    rw [Finset.card_insert_of_notMem hv₀_not, Finset.card_map, ← Set.ncard_eq_toFinset_card']
  have hV_gt1 : 1 < Fintype.card V := by
    have hK_ne : ((⊤ : H.Subgraph).deleteVerts U).verts.Nonempty := by
      by_contra hem
      rw [Set.not_nonempty_iff_eq_empty] at hem
      have h0 : k = 0 := by
        by_contra hne
        obtain ⟨c, _⟩ := Set.nonempty_of_ncard_ne_zero hne
        obtain ⟨x, _⟩ := c.nonempty_supp
        exact Set.notMem_empty x.val (hem ▸ x.property)
      omega
    have hK_card_pos : 0 < Nat.card ((⊤ : H.Subgraph).deleteVerts U).verts :=
      Nat.card_pos_iff.mpr ⟨Set.nonempty_coe_sort.mpr hK_ne, inferInstance⟩
    have hK_card : Nat.card ((⊤ : H.Subgraph).deleteVerts U).verts + U.ncard =
        Nat.card ({v₀}ᶜ : Set V) := by
      rw [Subgraph.deleteVerts_verts, Subgraph.verts_top, Set.sdiff_eq, Set.univ_inter,
        Nat.card_coe_set_eq]
      exact Set.ncard_compl_add_ncard U
    omega
  set d := G.degree v₀
  let valEmb : ((⊤ : H.Subgraph).deleteVerts U).verts ↪ V :=
    ⟨fun x ↦ x.val.val, fun _ _ h ↦ Subtype.ext (Subtype.ext h)⟩
  let compFinset (c : K.ConnectedComponent) : Finset V := c.supp.toFinset.map valEmb
  have hcomp_disj_S : ∀ c : K.ConnectedComponent, Disjoint (compFinset c) S := by
    intro c
    rw [Finset.disjoint_left]
    intro x hx hxS
    simp only [compFinset, Finset.mem_map, Set.mem_toFinset] at hx
    obtain ⟨⟨⟨y, hy_ne⟩, hy_del⟩, _, hxy⟩ := hx
    have hyeq : y = x := hxy
    subst hyeq
    simp only [S, Finset.mem_insert, Finset.mem_map, Set.mem_toFinset,
      Function.Embedding.coeFn_mk] at hxS
    rcases hxS with hxv | ⟨z, hzU, hzy⟩
    · exact hy_ne hxv
    · have hz_eq : z = ⟨y, hy_ne⟩ := Subtype.ext hzy
      rw [Subgraph.deleteVerts_verts] at hy_del
      exact hy_del.2 (hz_eq ▸ hzU)
  have hcomp_pairwise :
      ∀ c₁ c₂ : K.ConnectedComponent, c₁ ≠ c₂ → Disjoint (compFinset c₁) (compFinset c₂) := by
    intro c₁ c₂ hne
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    simp only [compFinset, Finset.mem_map, Set.mem_toFinset] at hx₁ hx₂
    obtain ⟨a, ha, rfl⟩ := hx₁
    obtain ⟨b, hb, hba⟩ := hx₂
    have hab : a = b := valEmb.injective hba.symm
    subst hab
    exact Set.disjoint_left.mp (SimpleGraph.pairwise_disjoint_supp_connectedComponent K hne) ha hb
  have hcomp_nb_sub : ∀ c : K.ConnectedComponent, ∀ x ∈ compFinset c,
      G.neighborFinset x \ compFinset c ⊆ S := by
    intro c x hx y hy
    rw [Finset.mem_sdiff, mem_neighborFinset] at hy
    by_contra hyS
    simp only [compFinset, Finset.mem_map, Set.mem_toFinset] at hx
    obtain ⟨a, ha, rfl⟩ := hx
    have hy_ne : y ≠ v₀ := fun h ↦ hyS (h ▸ Finset.mem_insert_self v₀ _)
    have hy_notU : (⟨y, hy_ne⟩ : ({v₀}ᶜ : Set V)) ∉ U := fun h ↦ by
      apply hyS
      refine Finset.mem_insert_of_mem ?_
      rw [Finset.mem_map]
      exact ⟨⟨y, hy_ne⟩, Set.mem_toFinset.mpr h, rfl⟩
    let b : ((⊤ : H.Subgraph).deleteVerts U).verts := ⟨⟨y, hy_ne⟩, ⟨trivial, hy_notU⟩⟩
    have hKadj : K.Adj a b :=
        Subgraph.deleteVerts_adj.mpr ⟨trivial, a.property.2, trivial, hy_notU, hy.1⟩
    have hb_supp : b ∈ c.supp := (c.mem_supp_congr_adj hKadj).mp ha
    apply hy.2
    simp only [compFinset, Finset.mem_map, Set.mem_toFinset]
    exact ⟨b, hb_supp, rfl⟩
  have hcomp_cut_ge : ∀ c : K.ConnectedComponent, d ≤ directedCutCard G (compFinset c) := by
    intro c
    have hc_ne : (compFinset c).Nonempty := by
      obtain ⟨a, ha⟩ := c.nonempty_supp
      exact ⟨valEmb a, Finset.mem_map.mpr ⟨a, Set.mem_toFinset.mpr ha, rfl⟩⟩
    have hc_compl_ne : (compFinset c)ᶜ.Nonempty :=
      ⟨v₀, Finset.mem_compl.mpr (Finset.disjoint_right.mp (hcomp_disj_S c)
        (Finset.mem_insert_self v₀ _))⟩
    exact hvt.degree_le_directedCutCard hconn v₀ hc_ne hc_compl_ne
  have hsum_le :
      ∑ c ∈ K.oddComponents.toFinset, directedCutCard G (compFinset c) ≤ S.card * d := by
    calc
      ∑ c ∈ K.oddComponents.toFinset, directedCutCard G (compFinset c)
          = ∑ c ∈ K.oddComponents.toFinset,
              ∑ y ∈ S, (G.neighborFinset y ∩ compFinset c).card :=
        Finset.sum_congr rfl fun c _ ↦
          directedCutCard_eq_sum_inter_of_subset (hcomp_disj_S c) (hcomp_nb_sub c)
      _ = ∑ y ∈ S, ∑ c ∈ K.oddComponents.toFinset, (G.neighborFinset y ∩ compFinset c).card :=
        Finset.sum_comm
      _ ≤ ∑ y ∈ S, d := by
        refine Finset.sum_le_sum fun y _ ↦ ?_
        rw [← Finset.card_biUnion (fun c₁ _ c₂ _ hne ↦
          Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right
            (hcomp_pairwise c₁ c₂ hne))]
        have hsub :
            (K.oddComponents.toFinset.biUnion fun c ↦ G.neighborFinset y ∩ compFinset c) ⊆
              G.neighborFinset y := by
          intro x hx
          rw [Finset.mem_biUnion] at hx
          obtain ⟨_, _, hx⟩ := hx
          exact (Finset.mem_inter.mp hx).1
        exact (Finset.card_le_card hsub).trans (by
          rw [G.card_neighborFinset_eq_degree, hvt.degree_eq y v₀])
      _ = S.card * d := by rw [Finset.sum_const, smul_eq_mul]
  have hsum_ge : k * d ≤ ∑ c ∈ K.oddComponents.toFinset, directedCutCard G (compFinset c) := by
    have hk_eq : K.oddComponents.toFinset.card = k := (Set.ncard_eq_toFinset_card' _).symm
    calc
      k * d = ∑ _c ∈ K.oddComponents.toFinset, d := by
        rw [Finset.sum_const, smul_eq_mul, hk_eq]
      _ ≤ ∑ c ∈ K.oddComponents.toFinset, directedCutCard G (compFinset c) :=
        Finset.sum_le_sum fun c _ ↦ hcomp_cut_ge c
  have hd_pos : 0 < d := by
    have hS_ne : ({v₀} : Finset V).Nonempty := Finset.singleton_nonempty v₀
    have hSc_ne : ({v₀} : Finset V)ᶜ.Nonempty := by
      rw [← Finset.card_pos, Finset.card_compl, Finset.card_singleton]
      omega
    have := directedCutCard_pos_of_connected hconn hS_ne hSc_ne
    rwa [directedCutCard_singleton] at this
  have hk_le_S : k ≤ S.card := Nat.le_of_mul_le_mul_right (hsum_ge.trans hsum_le) hd_pos
  omega

/-- Every finite connected vertex-transitive simple graph of odd order admits, after deleting any
vertex `v`, a fixed-point-free involution pairing adjacent vertices. -/
theorem IsVertexTransitive.exists_involution_adj_of_odd_card [Finite V]
    (hconn : G.Connected) (hvt : G.IsVertexTransitive) (hodd : Odd (Nat.card V)) (v : V) :
    ∃ τ : {x : V // x ≠ v} → {x : V // x ≠ v},
      (∀ x, τ (τ x) = x) ∧ (∀ x, τ x ≠ x) ∧ (∀ x, G.Adj x.val (τ x).val) :=
  (hvt.isFactorCritical_of_odd_card hconn hodd).exists_involution_adj v

end FactorCritical

/-! ### 4. Connectedness and Involution Pairing for Additive Cayley Graphs -/

section AddCayley

variable {A : Type*}

/-- If `S : Set A` generates an additive group `A` (`AddSubgroup.closure S = ⊤`), then the
additive Cayley graph `SimpleGraph.addCayley S` is connected. -/
theorem addCayley_connected_of_closure_eq_top [AddGroup A] {S : Set A}
    (hgen : AddSubgroup.closure S = ⊤) : (addCayley S).Connected := by
  refine ⟨fun u v ↦ ?_⟩
  have hreach_zero : ∀ w : A, (addCayley S).Reachable 0 w := by
    intro w
    have hw : w ∈ AddSubgroup.closure S := hgen ▸ trivial
    refine AddSubgroup.closure_induction ?_ ?_ ?_ ?_ hw
    · intro s hs
      by_cases hs0 : s = 0
      · subst hs0; exact Reachable.refl 0
      · exact ((addCayley_adj S 0 s).mpr ⟨Ne.symm hs0, Or.inl (by simpa using hs)⟩).reachable
    · exact Reachable.refl 0
    · intro x y _ _ hx hy
      have hshift : (addCayley S).Reachable x (x + y) := by
        obtain ⟨p⟩ := hy
        let f : addCayley S →g addCayley S :=
          { toFun := fun z ↦ x + z
            map_rel' := fun hadj ↦ addCayley_adj_add_iff_right.mpr hadj }
        exact ⟨by simpa [f] using p.map f⟩
      exact hx.trans hshift
    · intro x _ hx
      obtain ⟨p⟩ := hx
      let f : addCayley S →g addCayley S :=
        { toFun := fun z ↦ -x + z
          map_rel' := fun hadj ↦ addCayley_adj_add_iff_right.mpr hadj }
      have hshift : (addCayley S).Reachable (-x) 0 := ⟨by simpa [f] using p.map f⟩
      exact hshift.symm
  exact (hreach_zero u).symm.trans (hreach_zero v)

/-- On a finite abelian group `A` of odd order, if `S : Set A` is symmetric (`∀ s ∈ S, -s ∈ S`)
and generates `A` (`AddSubgroup.closure S = ⊤`), then `A \ {0}` admits a fixed-point-free
involution `τ` with `x - τ(x) ∈ S` for every nonzero `x`. -/
theorem exists_addCayley_involution_of_odd_card [AddCommGroup A] [Finite A]
    (hodd : Odd (Nat.card A)) {S : Set A}
    (hsym : ∀ s ∈ S, -s ∈ S) (hgen : AddSubgroup.closure S = ⊤) :
    ∃ τ : {x : A // x ≠ 0} → {x : A // x ≠ 0},
      (∀ x, τ (τ x) = x) ∧ (∀ x, τ x ≠ x) ∧ (∀ x, x.val - (τ x).val ∈ S) := by
  have hconn : (addCayley S).Connected := addCayley_connected_of_closure_eq_top hgen
  have hvt : (addCayley S).IsVertexTransitive := addCayley_isVertexTransitive S
  obtain ⟨τ, hinv, hfp, hadj⟩ := hvt.exists_involution_adj_of_odd_card hconn hodd 0
  refine ⟨τ, hinv, hfp, fun x ↦ ?_⟩
  have h1 := (addCayley_adj S x.val (τ x).val).mp (hadj x)
  rcases h1.2 with hpos | hneg
  · have hmem := hsym _ hpos
    simpa [sub_eq_add_neg, add_comm] using hmem
  · simpa [sub_eq_add_neg, add_comm] using hneg

end AddCayley

/-! ### 5. Concrete `[Nontrivial]` Witnesses -/

section Witnesses

/-- Positive `[Nontrivial]` witness: the complete graph on `Fin 3` is factor-critical. -/
theorem isFactorCritical_top_fin_three : (⊤ : SimpleGraph (Fin 3)).IsFactorCritical := by
  have hconn : (⊤ : SimpleGraph (Fin 3)).Connected := connected_top
  have hvt : (⊤ : SimpleGraph (Fin 3)).IsVertexTransitive :=
    isVertexTransitive_iff.mpr fun u v ↦
      ⟨{ toEquiv := Equiv.swap u v
         map_rel_iff' := by simp }, Equiv.swap_apply_left u v⟩
  have hodd : Odd (Nat.card (Fin 3)) := ⟨1, by simp⟩
  exact hvt.isFactorCritical_of_odd_card hconn hodd

/-- Negative `[Nontrivial]` witness: the complete graph on `Fin 2` is not factor-critical, because
deleting one vertex leaves an odd (`1`-vertex) graph admitting no perfect matching. -/
theorem not_isFactorCritical_top_fin_two : ¬ (⊤ : SimpleGraph (Fin 2)).IsFactorCritical := by
  intro hfc
  obtain ⟨M, hM⟩ := hfc 0
  have heven : Even (Fintype.card ({(0 : Fin 2)}ᶜ : Set (Fin 2))) := hM.even_card
  have hcard : Fintype.card ({(0 : Fin 2)}ᶜ : Set (Fin 2)) = 1 := by
    rw [Fintype.card_compl_set, @Fintype.card_unique ({(0 : Fin 2)} : Set (Fin 2)) _]
    simp
  rw [hcard] at heven
  exact Nat.not_even_one heven

/-- Existential positive witness on `Fin 3` for `SimpleGraph.IsFactorCritical`. -/
theorem exists_isFactorCritical_fin_three :
    ∃ G : SimpleGraph (Fin 3), G.IsFactorCritical :=
  ⟨⊤, isFactorCritical_top_fin_three⟩

/-- Existential negative witness on `Fin 2` for `SimpleGraph.IsFactorCritical`. -/
theorem exists_not_isFactorCritical_fin_two :
    ∃ G : SimpleGraph (Fin 2), ¬ G.IsFactorCritical :=
  ⟨⊤, not_isFactorCritical_top_fin_two⟩

end Witnesses

end SimpleGraph

