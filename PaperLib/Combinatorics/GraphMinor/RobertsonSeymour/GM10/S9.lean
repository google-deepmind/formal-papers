/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM10.S9Part1
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM10.Defs2
public import Mathlib.Order.Prod.Lex.Basic
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM10.TangleLemmas
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM10.S8
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Walk.Maps

/-!
Part 2 of the 2 files that make up the module
`PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM10.S9`,
which is split to keep each file short. It continues
`PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM10.S9Part1`.
-/

public section
namespace PaperLib.GraphMinor.GM10
open SimpleGraph Hypergraph
variable {α β ι : Type*}

/-- Second part of **Graph Minors X, (9.1)** (page 177):
"Conversely, if $\{(A_i, B_i) : 1 \le i \le k\}$ is a laminar set of separations of $G$,
there is a tree-decomposition $(T, \tau)$ of $G$ such that* (i) *for $1 \le i \le k$, $(A_i,
B_i)$ is made by a unique edge of $T$* (ii) *for each edge $e$ of $T$, at least one of the
two separations made by $e$ equals $(A_i, B_i)$ for some $i$ ($1 \le i \le k$)." -/
theorem theorem_9_1_exists_treeDecomposition {G : Hypergraph α β}
    {𝒮 : Set (Hypergraph α β × Hypergraph α β)}
    (hsep : ∀ p ∈ 𝒮, G.IsSeparation p.1 p.2)
    (hlam : IsLaminar 𝒮) :
    ∃ (ι : Type) (_ : Fintype ι) (T : SimpleGraph ι) (τ : ι → Hypergraph α β),
      IsTreeDecomposition G T τ ∧
      (∀ p ∈ 𝒮, ∃! e : Sym2 ι, e ∈ T.edgeSet ∧ MakesSeparation T τ e p.1 p.2) ∧
      (∀ e ∈ T.edgeSet, ∃ p ∈ 𝒮, MakesSeparation T τ e p.1 p.2) ∧
      separationsMadeBy T τ = 𝒮 ∪ Prod.swap '' 𝒮 := by
  classical
  let 𝒮_symm : Set (Hypergraph α β × Hypergraph α β) := 𝒮 ∪ Prod.swap '' 𝒮
  have hsep_symm : ∀ p ∈ 𝒮_symm, G.IsSeparation p.1 p.2 := by
    rintro ⟨A, B⟩ (hp | ⟨⟨C, D⟩, hCD, heq⟩)
    · exact hsep (A, B) hp
    · simp only [Prod.swap_prod_mk, Prod.mk.injEq] at heq
      rcases heq with ⟨rfl, rfl⟩
      exact (hsep (C, D) hCD).symm
  have hlam_symm : IsLaminar 𝒮_symm := by
    rintro ⟨A₁, B₁⟩ (h1 | ⟨⟨C₁, D₁⟩, h1, heq1⟩) ⟨A₂, B₂⟩ (h2 | ⟨⟨C₂, D₂⟩, h2, heq2⟩)
    · exact hlam h1 h2
    · simp only [Prod.swap_prod_mk, Prod.mk.injEq] at heq2
      rcases heq2 with ⟨rfl, rfl⟩
      rw [separationsCross_swap_right]
      exact hlam h1 h2
    · simp only [Prod.swap_prod_mk, Prod.mk.injEq] at heq1
      rcases heq1 with ⟨rfl, rfl⟩
      rw [separationsCross_swap_left]
      exact hlam h1 h2
    · simp only [Prod.swap_prod_mk, Prod.mk.injEq] at heq1 heq2
      rcases heq1 with ⟨rfl, rfl⟩
      rcases heq2 with ⟨rfl, rfl⟩
      rw [separationsCross_swap_left, separationsCross_swap_right]
      exact hlam h1 h2
  have hfin : 𝒮_symm.Finite := finite_of_forall_isSeparation hsep_symm
  let F := hfin.toFinset
  have hF_sep : ∀ p ∈ F, G.IsSeparation p.1 p.2 :=
    fun p hp ↦ hsep_symm p (hfin.mem_toFinset.1 hp)
  have hF_sym : ∀ p ∈ F, p.swap ∈ F := by
    intro p hp
    rw [Set.Finite.mem_toFinset] at hp ⊢
    rcases hp with hp | ⟨q, hq, rfl⟩
    · exact Or.inr ⟨p, hp, rfl⟩
    · rw [Prod.swap_swap]
      exact Or.inl hq
  have hF_lam : IsLaminar (F : Set (Hypergraph α β × Hypergraph α β)) := by
    intro p₁ hp₁ p₂ hp₂
    rw [Set.Finite.coe_toFinset] at hp₁ hp₂
    exact hlam_symm hp₁ hp₂
  obtain ⟨ι, hfin_ι, T, τ, hTD, huniq, hmade⟩ :=
    exists_treeDecomposition_of_symm_laminar G F.card F rfl hF_sep hF_sym hF_lam
  rw [Set.Finite.coe_toFinset] at hmade
  refine ⟨ι, hfin_ι, T, τ, hTD, ?_, ?_, hmade⟩
  · intro p hp
    exact huniq p (hfin.mem_toFinset.2 (Or.inl hp))
  · intro e he
    induction e using Sym2.ind with | _ u v =>
    have hadj : T.Adj u v := he
    have hmem : (treeDecompSide T τ s(u, v) u, treeDecompSide T τ s(u, v) v) ∈
        separationsMadeBy T τ :=
      ⟨s(u, v), he, u, v, hadj, rfl, rfl, rfl⟩
    rw [hmade] at hmem
    rcases hmem with h1 | ⟨⟨A, B⟩, hAB, heq⟩
    · exact ⟨(treeDecompSide T τ s(u, v) u, treeDecompSide T τ s(u, v) v), h1,
        u, v, hadj, rfl, rfl, rfl⟩
    · simp only [Prod.swap_prod_mk, Prod.mk.injEq] at heq
      refine ⟨(A, B), hAB, (makesSeparation_symm).2 ?_⟩
      exact ⟨u, v, hadj, rfl, heq.1, heq.2⟩

/-- **Graph Minors X, (9.1)** (page 177):
Characterization of laminar sets of separations of a hypergraph `G` as those made by edges of a
tree-decomposition of `G`. -/
theorem theorem_9_1_proof {G : Hypergraph α β}
    {𝒮 : Set (Hypergraph α β × Hypergraph α β)}
    (hsep : ∀ p ∈ 𝒮, G.IsSeparation p.1 p.2) :
    IsLaminar 𝒮 ↔
      ∃ (ι : Type) (_ : Fintype ι) (T : SimpleGraph ι) (τ : ι → Hypergraph α β),
        IsTreeDecomposition G T τ ∧
        (∀ p ∈ 𝒮, ∃! e : Sym2 ι, e ∈ T.edgeSet ∧ MakesSeparation T τ e p.1 p.2) ∧
        (∀ e ∈ T.edgeSet, ∃ p ∈ 𝒮, MakesSeparation T τ e p.1 p.2) ∧
        separationsMadeBy T τ = 𝒮 ∪ Prod.swap '' 𝒮 := by
  constructor
  · exact theorem_9_1_exists_treeDecomposition hsep
  · rintro ⟨ι, _, T, τ, hTD, _, _, hmade⟩ p₁ hp₁ p₂ hp₂
    have hlam := theorem_9_1_laminar hTD
    rw [hmade] at hlam
    exact hlam (Or.inl hp₁) (Or.inl hp₂)

open Classical in
/-- An enumeration of unordered pairs in `L(G)`. -/
private noncomputable def sym2EquivFin (G : Hypergraph α β) :
    Sym2 (LType G) ≃ Fin (Fintype.card (Sym2 (LType G))) :=
  Fintype.equivFin (Sym2 (LType G))

open Classical in
/-- The weight function `μ(x, y) = 2 ^ enc({x, y})` on `L(G) × L(G)` in the proof of (9.2)
(page 178). -/
noncomputable def tieBreakerMu (G : Hypergraph α β) (x y : LType G) : ℕ :=
  2 ^ (sym2EquivFin G s(x, y)).val

private theorem tieBreakerMu_symm (G : Hypergraph α β) (x y : LType G) :
    tieBreakerMu G x y = tieBreakerMu G y x := by
  simp [tieBreakerMu, Sym2.eq_swap]

open Classical in
/-- Second component `N₂(A, B) = ∑_{x ∈ V(A ∩ B)} μ(x, x)` in the proof of (9.2) (page 178). -/
noncomputable def tieBreakerN2 (G A B : Hypergraph α β) : ℕ :=
  ∑ x ∈ LFinset G A ∩ LFinset G B, tieBreakerMu G x x

open Classical in
/-- Third component `N₃(A, B) = ∑_{x ∈ L(A) \ L(B), y ∈ L(B) \ L(A)} μ(x, y)` in the proof of (9.2)
(page 178). -/
noncomputable def tieBreakerN3 (G A B : Hypergraph α β) : ℕ :=
  ∑ x ∈ LFinset G A \ LFinset G B,
    ∑ y ∈ LFinset G B \ LFinset G A, tieBreakerMu G x y

/-- The concrete tie-breaker `λ(A, B) = (N₁, N₂, N₃)` in `ℕ ×ₗ (ℕ ×ₗ ℕ)` constructed in the
proof of (9.2) (page 178). -/
noncomputable def canonicalTieBreaker (G : Hypergraph α β)
    (p : Hypergraph α β × Hypergraph α β) : Lex (ℕ × Lex (ℕ × ℕ)) :=
  toLex (separationOrder p.1 p.2, toLex (tieBreakerN2 G p.1 p.2, tieBreakerN3 G p.1 p.2))

private theorem bipartite_sym2_Determine {γ : Type*} [DecidableEq γ]
    {X Y X' Y' : Finset γ} (hdisj : Disjoint X Y) (hdisj' : Disjoint X' Y')
    (hunion : X ∪ Y = X' ∪ Y')
    (hpairs : ∀ a b : γ, ((a ∈ X ∧ b ∈ Y) ∨ (b ∈ X ∧ a ∈ Y)) ↔
      ((a ∈ X' ∧ b ∈ Y') ∨ (b ∈ X' ∧ a ∈ Y'))) :
    (X' = X ∧ Y' = Y) ∨ (X' = Y ∧ Y' = X) := by
  rcases X.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · simp only [Finset.empty_union] at hunion
    rcases X'.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
    · simp only [Finset.empty_union] at hunion
      exact Or.inl ⟨rfl, hunion.symm⟩
    · have hY' : Y' = ∅ := by
        refine Finset.eq_empty_iff_forall_notMem.2 fun b hb ↦ ?_
        have := (hpairs a b).2 (Or.inl ⟨ha, hb⟩)
        simp at this
      subst hY'
      simp only [Finset.union_empty] at hunion
      exact Or.inr ⟨hunion.symm, rfl⟩
  · rcases Y.eq_empty_or_nonempty with rfl | ⟨y₀, hy₀⟩
    · simp only [Finset.union_empty] at hunion
      rcases Y'.eq_empty_or_nonempty with rfl | ⟨b, hb⟩
      · simp only [Finset.union_empty] at hunion
        exact Or.inl ⟨hunion.symm, rfl⟩
      · have hX' : X' = ∅ := by
          refine Finset.eq_empty_iff_forall_notMem.2 fun a ha ↦ ?_
          have := (hpairs a b).2 (Or.inl ⟨ha, hb⟩)
          simp at this
        subst hX'
        simp only [Finset.empty_union] at hunion
        exact Or.inr ⟨rfl, hunion.symm⟩
    · have hx₀_mem : x₀ ∈ X' ∪ Y' := hunion ▸ Finset.mem_union_left Y hx₀
      rcases Finset.mem_union.1 hx₀_mem with hx₀X' | hx₀Y'
      · left
        have hY_sub : Y ⊆ Y' := by
          intro y hy
          rcases (hpairs x₀ y).1 (Or.inl ⟨hx₀, hy⟩) with ⟨_, hyY'⟩ | ⟨_, hx₀Y'⟩
          · exact hyY'
          · exfalso; exact Finset.disjoint_left.1 hdisj' hx₀X' hx₀Y'
        have hy₀Y' : y₀ ∈ Y' := hY_sub hy₀
        have hX_sub : X ⊆ X' := by
          intro x hx
          rcases (hpairs x y₀).1 (Or.inl ⟨hx, hy₀⟩) with ⟨hxX', _⟩ | ⟨hy₀X', _⟩
          · exact hxX'
          · exfalso; exact Finset.disjoint_left.1 hdisj' hy₀X' hy₀Y'
        refine ⟨Finset.Subset.antisymm ?_ hX_sub, Finset.Subset.antisymm ?_ hY_sub⟩
        · intro x hx
          have hx_uy : x ∈ X ∪ Y := hunion.symm ▸ Finset.mem_union_left Y' hx
          rcases Finset.mem_union.1 hx_uy with hxX | hxY
          · exact hxX
          · exfalso; exact Finset.disjoint_left.1 hdisj' hx (hY_sub hxY)
        · intro y hy
          have hy_uy : y ∈ X ∪ Y := hunion.symm ▸ Finset.mem_union_right X' hy
          rcases Finset.mem_union.1 hy_uy with hyX | hyY
          · exfalso; exact Finset.disjoint_left.1 hdisj' (hX_sub hyX) hy
          · exact hyY
      · right
        have hY_sub : Y ⊆ X' := by
          intro y hy
          rcases (hpairs x₀ y).1 (Or.inl ⟨hx₀, hy⟩) with ⟨hx₀X', _⟩ | ⟨hyX', _⟩
          · exfalso; exact Finset.disjoint_left.1 hdisj' hx₀X' hx₀Y'
          · exact hyX'
        have hy₀X' : y₀ ∈ X' := hY_sub hy₀
        have hX_sub : X ⊆ Y' := by
          intro x hx
          rcases (hpairs x y₀).1 (Or.inl ⟨hx, hy₀⟩) with ⟨_, hy₀Y'⟩ | ⟨_, hxY'⟩
          · exfalso; exact Finset.disjoint_left.1 hdisj' hy₀X' hy₀Y'
          · exact hxY'
        refine ⟨Finset.Subset.antisymm ?_ hY_sub, Finset.Subset.antisymm ?_ hX_sub⟩
        · intro x hx
          have hx_uy : x ∈ X ∪ Y := hunion.symm ▸ Finset.mem_union_left Y' hx
          rcases Finset.mem_union.1 hx_uy with hxX | hxY
          · exfalso; exact Finset.disjoint_left.1 hdisj' hx (hX_sub hxX)
          · exact hxY
        · intro y hy
          have hy_uy : y ∈ X ∪ Y := hunion.symm ▸ Finset.mem_union_right X' hy
          rcases Finset.mem_union.1 hy_uy with hyX | hyY
          · exact hyX
          · exfalso; exact Finset.disjoint_left.1 hdisj' (hY_sub hyY) hy

/-- Claim (1) in the proof of **Graph Minors X, (9.2)** (page 178):
"If $(A, B)$ and $(A', B')$ are separations of $G$ with the same $\lambda$-order then $(A',
B') = (A, B)$ or $(B, A)$." -/
theorem theorem_9_2_claim_1 {G A B A' B' : Hypergraph α β}
    (hAB : G.IsSeparation A B) (hA'B' : G.IsSeparation A' B')
    (hlam : canonicalTieBreaker G (A, B) = canonicalTieBreaker G (A', B')) :
    (A' = A ∧ B' = B) ∨ (A' = B ∧ B' = A) := by
  classical
  have hN2 : tieBreakerN2 G A B = tieBreakerN2 G A' B' := by
    simpa [canonicalTieBreaker] using congrArg (fun x ↦ (ofLex (ofLex x).2).1) hlam
  have hN3 : tieBreakerN3 G A B = tieBreakerN3 G A' B' := by
    simpa [canonicalTieBreaker] using congrArg (fun x ↦ (ofLex (ofLex x).2).2) hlam
  let Z := LFinset G A ∩ LFinset G B
  let Z' := LFinset G A' ∩ LFinset G B'
  have hZ_eq : Z = Z' := by
    let diag : LType G ↪ Sym2 (LType G) :=
      ⟨fun x ↦ s(x, x), fun x y h ↦ by
        rcases Sym2.eq_iff.1 h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> rfl⟩
    have hsum1 : ∀ S : Finset (LType G),
        ∑ s ∈ S.map diag, 2 ^ (sym2EquivFin G s).val = ∑ x ∈ S, tieBreakerMu G x x :=
      fun S ↦ Finset.sum_map S diag (fun s ↦ 2 ^ (sym2EquivFin G s).val)
    have hmap : Z.map diag = Z'.map diag :=
      eq_of_sum_two_pow_equiv (sym2EquivFin G) (by rw [hsum1 Z, hsum1 Z']; exact hN2)
    exact Finset.map_injective diag hmap
  let X := LFinset G A \ LFinset G B
  let Y := LFinset G B \ LFinset G A
  let X' := LFinset G A' \ LFinset G B'
  let Y' := LFinset G B' \ LFinset G A'
  have hdisj : Disjoint X Y := disjoint_sdiff_sdiff
  have hdisj' : Disjoint X' Y' := disjoint_sdiff_sdiff
  have hN3_image : ∀ (P Q : Finset (LType G)), Disjoint P Q →
      ∑ x ∈ P, ∑ y ∈ Q, tieBreakerMu G x y =
        ∑ s ∈ (P ×ˢ Q).image (fun p ↦ s(p.1, p.2)), 2 ^ (sym2EquivFin G s).val := by
    intro P Q hPQ
    rw [← Finset.sum_product', Finset.sum_image]
    · rfl
    · intro ⟨x₁, y₁⟩ h1 ⟨x₂, y₂⟩ h2 heq
      simp only [Finset.mem_coe, Finset.mem_product] at h1 h2
      rcases Sym2.eq_iff.1 heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exfalso; exact Finset.disjoint_left.1 hPQ h1.1 h2.2
  have himg_eq : (X ×ˢ Y).image (fun p ↦ s(p.1, p.2)) =
      (X' ×ˢ Y').image (fun p ↦ s(p.1, p.2)) := by
    apply eq_of_sum_two_pow_equiv (sym2EquivFin G)
    rw [← hN3_image X Y hdisj, ← hN3_image X' Y' hdisj']
    exact hN3
  have hpairs : ∀ a b : LType G, ((a ∈ X ∧ b ∈ Y) ∨ (b ∈ X ∧ a ∈ Y)) ↔
      ((a ∈ X' ∧ b ∈ Y') ∨ (b ∈ X' ∧ a ∈ Y')) := by
    intro a b
    have hmem : ∀ (P Q : Finset (LType G)),
        s(a, b) ∈ (P ×ˢ Q).image (fun p ↦ s(p.1, p.2)) ↔
          ((a ∈ P ∧ b ∈ Q) ∨ (b ∈ P ∧ a ∈ Q)) := by
      intro P Q
      simp only [Finset.mem_image, Finset.mem_product, Prod.exists, Sym2.eq_iff]
      constructor
      · rintro ⟨x, y, ⟨hx, hy⟩, ⟨rfl, rfl⟩ | ⟨h1, h2⟩⟩
        · exact Or.inl ⟨hx, hy⟩
        · subst h1 h2; exact Or.inr ⟨hx, hy⟩
      · rintro (⟨ha, hb⟩ | ⟨hb, ha⟩)
        · exact ⟨a, b, ⟨ha, hb⟩, Or.inl ⟨rfl, rfl⟩⟩
        · exact ⟨b, a, ⟨hb, ha⟩, Or.inr ⟨rfl, rfl⟩⟩
    rw [← hmem X Y, ← hmem X' Y', himg_eq]
  have hunion_Z : ∀ {P Q : Hypergraph α β}, G.IsSeparation P Q →
      (LFinset G P \ LFinset G Q) ∪ (LFinset G Q \ LFinset G P) =
        Finset.univ \ (LFinset G P ∩ LFinset G Q) := by
    intro P Q hPQ
    have hPQ_univ : LFinset G P ∪ LFinset G Q = Finset.univ := by
      rw [← LFinset_union, hPQ.union_eq, LFinset_self]
    ext x
    have hx_u : x ∈ LFinset G P ∪ LFinset G Q := hPQ_univ.symm ▸ Finset.mem_univ x
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter, Finset.mem_univ, true_and]
        at hx_u ⊢
    rcases hx_u with hxP | hxQ <;> tauto
  have hunion : X ∪ Y = X' ∪ Y' := by
    change (LFinset G A \ LFinset G B) ∪ (LFinset G B \ LFinset G A) =
      (LFinset G A' \ LFinset G B') ∪ (LFinset G B' \ LFinset G A')
    rw [hunion_Z hAB, hunion_Z hA'B']
    exact congrArg (Finset.univ \ ·) hZ_eq
  rcases bipartite_sym2_Determine hdisj hdisj' hunion hpairs with ⟨hX, hY⟩ | ⟨hX, hY⟩
  · left
    have hLA : LFinset G A' = LFinset G A := by
      rw [← Finset.sdiff_union_inter (LFinset G A') (LFinset G B'),
        ← Finset.sdiff_union_inter (LFinset G A) (LFinset G B)]
      exact congrArg₂ (· ∪ ·) hX hZ_eq.symm
    have hLB : LFinset G B' = LFinset G B := by
      rw [← Finset.sdiff_union_inter (LFinset G B') (LFinset G A'),
          Finset.inter_comm (LFinset G B'),
        ← Finset.sdiff_union_inter (LFinset G B) (LFinset G A), Finset.inter_comm (LFinset G B)]
      exact congrArg₂ (· ∪ ·) hY hZ_eq.symm
    exact ⟨eq_of_LFinset_eq hA'B'.left_le hAB.left_le hLA,
      eq_of_LFinset_eq hA'B'.right_le hAB.right_le hLB⟩
  · right
    have hLA : LFinset G A' = LFinset G B := by
      rw [← Finset.sdiff_union_inter (LFinset G A') (LFinset G B'),
        ← Finset.sdiff_union_inter (LFinset G B) (LFinset G A), Finset.inter_comm (LFinset G B)]
      exact congrArg₂ (· ∪ ·) hX hZ_eq.symm
    have hLB : LFinset G B' = LFinset G A := by
      rw [← Finset.sdiff_union_inter (LFinset G B') (LFinset G A'),
          Finset.inter_comm (LFinset G B'),
        ← Finset.sdiff_union_inter (LFinset G A) (LFinset G B)]
      exact congrArg₂ (· ∪ ·) hY hZ_eq.symm
    exact ⟨eq_of_LFinset_eq hA'B'.left_le hAB.right_le hLA,
      eq_of_LFinset_eq hA'B'.right_le hAB.left_le hLB⟩

private theorem sum_finset_eq_sum_univ {γ : Type*} [Fintype γ] [DecidableEq γ]
    (S : Finset γ) (f : γ → ℕ) :
    ∑ x ∈ S, f x = ∑ x : γ, if x ∈ S then f x else 0 := by
  rw [← Finset.sum_filter]
  congr 1
  ext x
  simp

private theorem indicator_add_eq {m : ℕ} {pa pb pc pd : Prop}
    [Decidable pa] [Decidable pb] [Decidable pc] [Decidable pd]
    (hxAB : pa ∨ pb) (hxCD : pc ∨ pd) :
    (if (pa ∨ pc) ∧ (pb ∧ pd) then m else 0) +
      (if (pa ∧ pc) ∧ (pb ∨ pd) then m else 0) =
    (if pa ∧ pb then m else 0) + (if pc ∧ pd then m else 0) := by
  rcases hxAB with hpa | hpb <;> rcases hxCD with hpc | hpd <;>
    by_cases hpa' : pa <;> by_cases hpb' : pb <;>
    by_cases hpc' : pc <;> by_cases hpd' : pd <;>
    simp_all

private theorem indicator_add_le {m : ℕ} {pa pb pc pd qa qb qc qd : Prop}
    [Decidable pa] [Decidable pb] [Decidable pc] [Decidable pd]
    [Decidable qa] [Decidable qb] [Decidable qc] [Decidable qd]
    (hxAB : pa ∨ pb) (hxCD : pc ∨ pd) (hyAB : qa ∨ qb) (hyCD : qc ∨ qd) :
    (if ((pa ∨ pc) ∧ ¬ (pb ∧ pd)) ∧ ((qb ∧ qd) ∧ ¬ (qa ∨ qc)) then m else 0) +
      (if ((pa ∧ pc) ∧ ¬ (pb ∨ pd)) ∧ ((qb ∨ qd) ∧ ¬ (qa ∧ qc)) then m else 0) ≤
    (if (pa ∧ ¬ pb) ∧ (qb ∧ ¬ qa) then m else 0) +
      (if (pc ∧ ¬ pd) ∧ (qd ∧ ¬ qc) then m else 0) := by
  by_cases h1 : ((pa ∨ pc) ∧ ¬ (pb ∧ pd)) ∧ ((qb ∧ qd) ∧ ¬ (qa ∨ qc)) <;>
    by_cases h2 : ((pa ∧ pc) ∧ ¬ (pb ∨ pd)) ∧ ((qb ∨ qd) ∧ ¬ (qa ∧ qc))
  · have hr1 : (pa ∧ ¬ pb) ∧ (qb ∧ ¬ qa) :=
      ⟨⟨h2.1.1.1, fun h ↦ h2.1.2 (Or.inl h)⟩, ⟨h1.2.1.1, fun h ↦ h1.2.2 (Or.inl h)⟩⟩
    have hr2 : (pc ∧ ¬ pd) ∧ (qd ∧ ¬ qc) :=
      ⟨⟨h2.1.1.2, fun h ↦ h2.1.2 (Or.inr h)⟩, ⟨h1.2.1.2, fun h ↦ h1.2.2 (Or.inr h)⟩⟩
    rw [ite_eq_left_iff.2 fun h ↦ (h h1).elim, ite_eq_left_iff.2 fun h ↦ (h h2).elim,
      ite_eq_left_iff.2 fun h ↦ (h hr1).elim, ite_eq_left_iff.2 fun h ↦ (h hr2).elim]
  · rw [ite_eq_left_iff.2 fun h ↦ (h h1).elim, ite_eq_right_iff.2 fun h ↦ (h2 h).elim, add_zero]
    by_cases hpb : pb
    · have hpd : ¬ pd := fun h ↦ h1.1.2 ⟨hpb, h⟩
      have hpc : pc := hxCD.resolve_right hpd
      have hr2 : (pc ∧ ¬ pd) ∧ (qd ∧ ¬ qc) :=
        ⟨⟨hpc, hpd⟩, ⟨h1.2.1.2, fun h ↦ h1.2.2 (Or.inr h)⟩⟩
      rw [ite_eq_left_iff.2 fun h ↦ (h hr2).elim]
      exact Nat.le_add_left _ _
    · have hpa : pa := hxAB.resolve_right hpb
      have hr1 : (pa ∧ ¬ pb) ∧ (qb ∧ ¬ qa) :=
        ⟨⟨hpa, hpb⟩, ⟨h1.2.1.1, fun h ↦ h1.2.2 (Or.inl h)⟩⟩
      rw [ite_eq_left_iff.2 fun h ↦ (h hr1).elim]
      exact Nat.le_add_right _ _
  · rw [ite_eq_right_iff.2 fun h ↦ (h1 h).elim, ite_eq_left_iff.2 fun h ↦ (h h2).elim, zero_add]
    by_cases hqa : qa
    · have hqc : ¬ qc := fun h ↦ h2.2.2 ⟨hqa, h⟩
      have hqd : qd := hyCD.resolve_left hqc
      have hr2 : (pc ∧ ¬ pd) ∧ (qd ∧ ¬ qc) :=
        ⟨⟨h2.1.1.2, fun h ↦ h2.1.2 (Or.inr h)⟩, ⟨hqd, hqc⟩⟩
      rw [ite_eq_left_iff.2 fun h ↦ (h hr2).elim]
      exact Nat.le_add_left _ _
    · have hqb : qb := hyAB.resolve_left hqa
      have hr1 : (pa ∧ ¬ pb) ∧ (qb ∧ ¬ qa) :=
        ⟨⟨h2.1.1.1, fun h ↦ h2.1.2 (Or.inl h)⟩, ⟨hqb, hqa⟩⟩
      rw [ite_eq_left_iff.2 fun h ↦ (h hr1).elim]
      exact Nat.le_add_right _ _
  · rw [ite_eq_right_iff.2 fun h ↦ (h1 h).elim, ite_eq_right_iff.2 fun h ↦ (h2 h).elim, add_zero]
    exact Nat.zero_le _

/-- Claim (2) in the proof of **Graph Minors X, (9.2)** (page 179):
"Let $(A, B)$, $(C, D)$ be separations of $G$. Then so are $(A \cup C, B \cap D)$, $(A \cap
C, B \cup D)$, and the sum of their $\lambda$-orders is at most the sum of the
$\lambda$-orders of $(A, B)$, $(C, D)$." -/
theorem theorem_9_2_claim_2 {G A B C D : Hypergraph α β}
    (hAB : G.IsSeparation A B) (hCD : G.IsSeparation C D) :
    separationOrder (A ∪ C) (B ∩ D) + separationOrder (A ∩ C) (B ∪ D) =
        separationOrder A B + separationOrder C D ∧
      tieBreakerN2 G (A ∪ C) (B ∩ D) + tieBreakerN2 G (A ∩ C) (B ∪ D) =
        tieBreakerN2 G A B + tieBreakerN2 G C D ∧
      tieBreakerN3 G (A ∪ C) (B ∩ D) + tieBreakerN3 G (A ∩ C) (B ∪ D) ≤
        tieBreakerN3 G A B + tieBreakerN3 G C D := by
  classical
  have hAB_univ : ∀ x : LType G, x ∈ LFinset G A ∨ x ∈ LFinset G B := by
    intro x
    have : x ∈ LFinset G A ∪ LFinset G B := by
      rw [← LFinset_union, hAB.union_eq, LFinset_self]
      exact Finset.mem_univ x
    exact Finset.mem_union.1 this
  have hCD_univ : ∀ x : LType G, x ∈ LFinset G C ∨ x ∈ LFinset G D := by
    intro x
    have : x ∈ LFinset G C ∪ LFinset G D := by
      rw [← LFinset_union, hCD.union_eq, LFinset_self]
      exact Finset.mem_univ x
    exact Finset.mem_union.1 this
  refine ⟨(add_comm _ _).trans (separationOrder_add_separationOrder hAB hCD).symm, ?_, ?_⟩
  · have hN2_rew : ∀ P Q : Hypergraph α β,
        tieBreakerN2 G P Q =
          ∑ x : LType G,
            if x ∈ LFinset G P ∩ LFinset G Q then tieBreakerMu G x x else 0 :=
      fun P Q ↦ sum_finset_eq_sum_univ (LFinset G P ∩ LFinset G Q) (fun x ↦ tieBreakerMu G x x)
    rw [hN2_rew, hN2_rew, hN2_rew, hN2_rew, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp only [LFinset_union, LFinset_inter, Finset.mem_union, Finset.mem_inter]
    exact indicator_add_eq (hAB_univ x) (hCD_univ x)
  · have hN3_rew : ∀ P Q : Hypergraph α β,
        tieBreakerN3 G P Q =
          ∑ x : LType G, ∑ y : LType G,
            if (x ∈ LFinset G P \ LFinset G Q ∧ y ∈ LFinset G Q \ LFinset G P) then
              tieBreakerMu G x y
            else 0 := by
      intro P Q
      unfold tieBreakerN3
      rw [sum_finset_eq_sum_univ]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [sum_finset_eq_sum_univ]
      by_cases hx : x ∈ LFinset G P \ LFinset G Q <;> simp [hx]
    rw [hN3_rew, hN3_rew, hN3_rew, hN3_rew, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun x _ ↦ ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun y _ ↦ ?_
    simp only [LFinset_union, LFinset_inter, Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter]
    exact indicator_add_le (hAB_univ x) (hCD_univ x) (hAB_univ y) (hCD_univ y)

/-- `canonicalTieBreaker G` is a tie-breaker in `G`. -/
theorem isTieBreaker_canonicalTieBreaker (G : Hypergraph α β) :
    IsTieBreaker G (canonicalTieBreaker G) where
  axiom1 {A B C D} hAB hCD := by
    constructor
    · intro hlam
      rcases theorem_9_2_claim_1 hCD hAB hlam.symm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · rfl
      · classical
        have h1 : separationOrder B A = separationOrder A B := by
          simp [separationOrder, inter_comm]
        have h2 : tieBreakerN2 G B A = tieBreakerN2 G A B := by
          simp [tieBreakerN2, Finset.inter_comm]
        have h3 : tieBreakerN3 G B A = tieBreakerN3 G A B := by
          unfold tieBreakerN3
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
          exact tieBreakerMu_symm G y x
        simp [canonicalTieBreaker, h1, h2, h3]
  axiom2 {A B C D} hAB hCD := by
    obtain ⟨h1, h2, h3⟩ := theorem_9_2_claim_2 hAB hCD
    by_contra! h
    rcases h with ⟨hlt1, hle2⟩
    rw [Prod.Lex.lt_iff] at hlt1
    rw [Prod.Lex.le_iff] at hle2
    simp only [canonicalTieBreaker, ofLex_toLex] at hlt1 hle2
    rcases hlt1 with h1_lt | ⟨h1_eq, hlt1'⟩
    · rcases hle2 with h2_lt | ⟨h2_eq, _⟩ <;> omega
    · rcases hle2 with h2_lt | ⟨_, hle2'⟩
      · omega
      · rw [Prod.Lex.lt_iff] at hlt1'
        rw [Prod.Lex.le_iff] at hle2'
        simp only [ofLex_toLex] at hlt1' hle2'
        rcases hlt1' with h2_lt | ⟨h2_eq', h3_lt⟩
        · rcases hle2' with h2_lt' | ⟨h2_eq'', _⟩ <;> omega
        · rcases hle2' with h2_lt' | ⟨_, h3_le⟩ <;> omega
  axiom3 {_ _ _ _} _ _ hord := Prod.Lex.left _ _ hord

/-- **Graph Minors X, (9.2)** (page 178):
"In every hypergraph there is a tie-breaker." -/
theorem theorem_9_2_proof (G : Hypergraph α β) :
    ∃ (lam : Hypergraph α β × Hypergraph α β → Lex (ℕ × Lex (ℕ × ℕ))),
      IsTieBreaker G lam :=
  ⟨canonicalTieBreaker G, isTieBreaker_canonicalTieBreaker G⟩

/-! ## Proof of (9.3) and (9.4) -/

/-- A tie-breaker assigns the same `λ`-order to `(A, B)` and `(B, A)`. -/
theorem IsTieBreaker.lam_swap {Λ : Type*} [LinearOrder Λ] {G : Hypergraph α β}
    {lam : Hypergraph α β × Hypergraph α β → Λ} (hTB : IsTieBreaker G lam)
    {A B : Hypergraph α β} (hAB : G.IsSeparation A B) :
    lam (B, A) = lam (A, B) :=
  (hTB.axiom1 hAB.symm hAB).2 (Or.inr ⟨rfl, rfl⟩)

/-- **Graph Minors X, (9.3)** (page 179):
"Let $\lambda$ be a tie-breaker in a hypergraph $G$, and let $(A, B)$, $(C, D)$ be
separations of $G$. Then either* (i) *$(A \cup C, B \cap D)$ has smaller $\lambda$-order
than $(A, B)$, or* (ii) *$(A \cap C, B \cup D)$ has smaller $\lambda$-order than $(C, D)$,
or* (iii) *$C \subseteq A$ and $B \subseteq D$, or* (iv) *$B = C = G$ and $A = D$ and $E(A)
= \emptyset$." -/
theorem theorem_9_3_proof {Λ : Type*} [LinearOrder Λ] {G : Hypergraph α β}
    {lam : Hypergraph α β × Hypergraph α β → Λ} (hTB : IsTieBreaker G lam)
    {A B C D : Hypergraph α β} (hAB : G.IsSeparation A B) (hCD : G.IsSeparation C D) :
    HasSmallerLambdaOrder lam (A ∪ C) (B ∩ D) A B ∨
      HasSmallerLambdaOrder lam (A ∩ C) (B ∪ D) C D ∨
      (C ≤ A ∧ B ≤ D) ∨
      (B = G ∧ C = G ∧ A = D ∧ A.edgeSet = ∅) := by
  unfold HasSmallerLambdaOrder
  rcases hTB.axiom2 hAB hCD with hle1 | hlt2
  · rcases lt_or_eq_of_le hle1 with hlt1 | heq1
    · exact Or.inl hlt1
    · have hsep_union : G.IsSeparation (A ∪ C) (B ∩ D) := hAB.union_inter hCD
      rcases (hTB.axiom1 hsep_union hAB).1 heq1 with ⟨hAC_A, hBD_B⟩ | ⟨hAC_B, hBD_A⟩
      · right; right; left
        exact ⟨hAC_A ▸ le_union_right hAB.left_le hCD.left_le,
          hBD_B ▸ inter_le_right hAB.right_le hCD.right_le⟩
      · have hA_le_B : A ≤ B := hBD_A ▸ inter_le_left hAB.right_le hCD.right_le
        have hB_eq_G : B = G := by
          rw [← hAB.union_eq]
          exact eq_of_le_of_vertexSet_eq_of_edgeSet_eq
            hAB.right_le (union_le hAB.left_le hAB.right_le)
            (Set.union_eq_right.2 hA_le_B.vertexSet_subset).symm
            (Set.union_eq_right.2 hA_le_B.edgeSet_subset).symm
        have hA_eq_D : A = D := by
          rw [← hBD_A, hB_eq_G]
          exact eq_of_le_of_vertexSet_eq_of_edgeSet_eq
            (inter_le le_rfl hCD.right_le) hCD.right_le
            (Set.inter_eq_right.2 hCD.right_le.vertexSet_subset)
            (Set.inter_eq_right.2 hCD.right_le.edgeSet_subset)
        have hsep_inter : G.IsSeparation (A ∩ C) (B ∪ D) :=
          (hAB.symm.union_inter hCD.symm).symm
        have hlam_DB_CA : lam (D ∪ B, C ∩ A) = lam (A ∩ C, B ∪ D) := by
          rw [union_comm D B, inter_comm C A]
          exact hTB.lam_swap hsep_inter
        have hlam_DC : lam (D, C) = lam (C, D) := hTB.lam_swap hCD
        have hlam_DB_CA_2 : lam (D ∩ B, C ∪ A) = lam (A ∪ C, B ∩ D) := by
          rw [inter_comm D B, union_comm C A]
          exact hTB.lam_swap hsep_union
        have hlam_BA : lam (B, A) = lam (A, B) := hTB.lam_swap hAB
        rcases hTB.axiom2 hCD.symm hAB.symm with hle2 | hlt1'
        · rw [hlam_DB_CA, hlam_DC] at hle2
          rcases lt_or_eq_of_le hle2 with hlt2 | heq2
          · exact Or.inr (Or.inl hlt2)
          · rcases (hTB.axiom1 hsep_inter hCD).1 heq2 with ⟨hAC_C, hBD_D⟩ | ⟨hAC_D, hBD_C⟩
            · right; right; left
              exact ⟨hAC_C ▸ inter_le_left hAB.left_le hCD.left_le,
                hBD_D ▸ le_union_left hAB.right_le hCD.right_le⟩
            · right; right; right
              have hC_eq_G : C = G := by
                rw [← hBD_C, hB_eq_G]
                exact eq_of_le_of_vertexSet_eq_of_edgeSet_eq
                  (union_le le_rfl hCD.right_le) le_rfl
                  (Set.union_eq_left.2 hCD.right_le.vertexSet_subset)
                  (Set.union_eq_left.2 hCD.right_le.edgeSet_subset)
              have hEA_empty : A.edgeSet = ∅ := by
                have := hAB.edgeSet_inter_eq
                rwa [inter_edgeSet, hB_eq_G,
                  Set.inter_eq_left.2 hAB.left_le.edgeSet_subset] at this
              exact ⟨hB_eq_G, hC_eq_G, hA_eq_D, hEA_empty⟩
        · rw [hlam_DB_CA_2, hlam_BA] at hlt1'
          exact Or.inl hlt1'
  · exact Or.inr (Or.inl hlt2)

/-- Helper for (9.4) when `(A ∩ C, B ∪ D)` has `λ`-order at most those of `(A ∩ D, B ∪ C)` and
`(B ∩ C, A ∪ D)`. -/
private theorem theorem_9_4_wlog {Λ : Type*} [LinearOrder Λ] {G : Hypergraph α β}
    {lam : Hypergraph α β × Hypergraph α β → Λ} (hTB : IsTieBreaker G lam)
    {A B C D : Hypergraph α β}
    (hAB : IsLambdaRobust G lam A B) (hCD : IsLambdaRobust G lam C D)
    (h12 : lam (A ∩ C, B ∪ D) ≤ lam (A ∩ D, B ∪ C))
    (h13 : lam (A ∩ C, B ∪ D) ≤ lam (B ∩ C, A ∪ D)) :
    ¬ SeparationsCross A B C D := by
  have hsepA : A.IsSeparation (A ∩ C) (A ∩ D) :=
    hCD.1.inter_left hAB.1.left_le
  have hB_AD : B ∪ (A ∩ D) = B ∪ D := by
    refine eq_of_le_of_vertexSet_eq_of_edgeSet_eq
      (union_le hAB.1.right_le (inter_le hAB.1.left_le hCD.1.right_le))
      (union_le hAB.1.right_le hCD.1.right_le) ?_ ?_
    · ext v
      simp only [union_vertexSet, inter_vertexSet, Set.mem_union, Set.mem_inter_iff]
      refine ⟨by tauto, fun h ↦ h.elim Or.inl fun hvD ↦ ?_⟩
      have hvAB : v ∈ A.vertexSet ∪ B.vertexSet :=
        hAB.1.vertexSet_union.symm ▸ hCD.1.right_le.vertexSet_subset hvD
      rcases hvAB with hvA | hvB
      · exact Or.inr ⟨hvA, hvD⟩
      · exact Or.inl hvB
    · ext e
      simp only [union_edgeSet, inter_edgeSet, Set.mem_union, Set.mem_inter_iff]
      refine ⟨by tauto, fun h ↦ h.elim Or.inl fun heD ↦ ?_⟩
      have heAB : e ∈ A.edgeSet ∪ B.edgeSet :=
        hAB.1.edgeSet_union.symm ▸ hCD.1.right_le.edgeSet_subset heD
      rcases heAB with heA | heB
      · exact Or.inr ⟨heA, heD⟩
      · exact Or.inl heB
  have hB_AC : B ∪ (A ∩ C) = B ∪ C := by
    refine eq_of_le_of_vertexSet_eq_of_edgeSet_eq
      (union_le hAB.1.right_le (inter_le hAB.1.left_le hCD.1.left_le))
      (union_le hAB.1.right_le hCD.1.left_le) ?_ ?_
    · ext v
      simp only [union_vertexSet, inter_vertexSet, Set.mem_union, Set.mem_inter_iff]
      refine ⟨by tauto, fun h ↦ h.elim Or.inl fun hvC ↦ ?_⟩
      have hvAB : v ∈ A.vertexSet ∪ B.vertexSet :=
        hAB.1.vertexSet_union.symm ▸ hCD.1.left_le.vertexSet_subset hvC
      rcases hvAB with hvA | hvB
      · exact Or.inr ⟨hvA, hvC⟩
      · exact Or.inl hvB
    · ext e
      simp only [union_edgeSet, inter_edgeSet, Set.mem_union, Set.mem_inter_iff]
      refine ⟨by tauto, fun h ↦ h.elim Or.inl fun heC ↦ ?_⟩
      have heAB : e ∈ A.edgeSet ∪ B.edgeSet :=
        hAB.1.edgeSet_union.symm ▸ hCD.1.left_le.edgeSet_subset heC
      rcases heAB with heA | heB
      · exact Or.inr ⟨heA, heC⟩
      · exact Or.inl heB
  have hrobA : lam (A, B) ≤ lam (A ∩ D, B ∪ C) := by
    rcases hAB.2 hsepA with h | h
    · rw [hB_AD] at h
      exact h.trans h12
    · rwa [hB_AC] at h
  have hsepC : C.IsSeparation (C ∩ A) (C ∩ B) :=
    hAB.1.inter_left hCD.1.left_le
  have hD_CB : D ∪ (C ∩ B) = B ∪ D := by
    rw [union_comm B D, inter_comm C B]
    refine eq_of_le_of_vertexSet_eq_of_edgeSet_eq
      (union_le hCD.1.right_le (inter_le hAB.1.right_le hCD.1.left_le))
      (union_le hCD.1.right_le hAB.1.right_le) ?_ ?_
    · ext v
      simp only [union_vertexSet, inter_vertexSet, Set.mem_union, Set.mem_inter_iff]
      refine ⟨by tauto, fun h ↦ h.elim Or.inl fun hvB ↦ ?_⟩
      have hvCD : v ∈ C.vertexSet ∪ D.vertexSet :=
        hCD.1.vertexSet_union.symm ▸ hAB.1.right_le.vertexSet_subset hvB
      rcases hvCD with hvC | hvD
      · exact Or.inr ⟨hvB, hvC⟩
      · exact Or.inl hvD
    · ext e
      simp only [union_edgeSet, inter_edgeSet, Set.mem_union, Set.mem_inter_iff]
      refine ⟨by tauto, fun h ↦ h.elim Or.inl fun heB ↦ ?_⟩
      have heCD : e ∈ C.edgeSet ∪ D.edgeSet :=
        hCD.1.edgeSet_union.symm ▸ hAB.1.right_le.edgeSet_subset heB
      rcases heCD with heC | heD
      · exact Or.inr ⟨heB, heC⟩
      · exact Or.inl heD
  have hD_CA : D ∪ (C ∩ A) = A ∪ D := by
    rw [union_comm A D, inter_comm C A]
    refine eq_of_le_of_vertexSet_eq_of_edgeSet_eq
      (union_le hCD.1.right_le (inter_le hAB.1.left_le hCD.1.left_le))
      (union_le hCD.1.right_le hAB.1.left_le) ?_ ?_
    · ext v
      simp only [union_vertexSet, inter_vertexSet, Set.mem_union, Set.mem_inter_iff]
      refine ⟨by tauto, fun h ↦ h.elim Or.inl fun hvA ↦ ?_⟩
      have hvCD : v ∈ C.vertexSet ∪ D.vertexSet :=
        hCD.1.vertexSet_union.symm ▸ hAB.1.left_le.vertexSet_subset hvA
      rcases hvCD with hvC | hvD
      · exact Or.inr ⟨hvA, hvC⟩
      · exact Or.inl hvD
    · ext e
      simp only [union_edgeSet, inter_edgeSet, Set.mem_union, Set.mem_inter_iff]
      refine ⟨by tauto, fun h ↦ h.elim Or.inl fun heA ↦ ?_⟩
      have heCD : e ∈ C.edgeSet ∪ D.edgeSet :=
        hCD.1.edgeSet_union.symm ▸ hAB.1.left_le.edgeSet_subset heA
      rcases heCD with heC | heD
      · exact Or.inr ⟨heA, heC⟩
      · exact Or.inl heD
  have hrobC : lam (C, D) ≤ lam (B ∩ C, A ∪ D) := by
    rcases hCD.2 hsepC with h | h
    · rw [inter_comm C A, hD_CB] at h
      exact h.trans h13
    · rwa [inter_comm C B, hD_CA] at h
  rcases theorem_9_3_proof hTB hAB.1.symm hCD.1 with h1 | h2 | ⟨hCB, hAD⟩ | ⟨hAG, hCG, hBD, _⟩
  · exfalso
    unfold HasSmallerLambdaOrder at h1
    have hsep_BC_AD : G.IsSeparation (B ∪ C) (A ∩ D) := hAB.1.symm.union_inter hCD.1
    rw [← hTB.lam_swap hsep_BC_AD, hTB.lam_swap hAB.1] at h1
    exact not_lt_of_ge hrobA h1
  · exfalso
    unfold HasSmallerLambdaOrder at h2
    exact not_lt_of_ge hrobC h2
  · unfold SeparationsCross
    rw [not_not]
    exact Or.inr (Or.inl ⟨hAD, hCB⟩)
  · unfold SeparationsCross
    rw [not_not]
    refine Or.inl ⟨?_, ?_⟩
    · rw [hAG, hCG]
    · rw [hBD]

/-- **Graph Minors X, (9.4)** (page 180):
"Let $(A, B)$, $(C, D)$ be doubly $\lambda$-robust separations of $G$. Then $(A, B)$ and $(C,
D)$ do not cross." -/
theorem theorem_9_4_proof {Λ : Type*} [LinearOrder Λ] {G : Hypergraph α β}
    {lam : Hypergraph α β × Hypergraph α β → Λ} (hTB : IsTieBreaker G lam)
    {A B C D : Hypergraph α β}
    (hAB : IsDoublyLambdaRobust G lam A B) (hCD : IsDoublyLambdaRobust G lam C D) :
    ¬ SeparationsCross A B C D := by
  let vAC := lam (A ∩ C, B ∪ D)
  let vAD := lam (A ∩ D, B ∪ C)
  let vBC := lam (B ∩ C, A ∪ D)
  let vBD := lam (B ∩ D, A ∪ C)
  rcases le_total (min vAC vAD) (min vBC vBD) with h1 | h2
  · rcases le_total vAC vAD with hAC | hAD
    · have hmin : min vAC vAD = vAC := min_eq_left hAC
      have hBC : vAC ≤ vBC := by
        rw [← hmin]
        exact h1.trans (min_le_left _ _)
      exact theorem_9_4_wlog hTB hAB.1 hCD.1 hAC hBC
    · have hmin : min vAC vAD = vAD := min_eq_right hAD
      have hBD : vAD ≤ vBD := by
        rw [← hmin]
        exact h1.trans (min_le_right _ _)
      rw [← separationsCross_swap_right]
      exact theorem_9_4_wlog hTB hAB.1 hCD.2 hAD (by simpa [union_comm] using hBD)
  · rcases le_total vBC vBD with hBC | hBD
    · have hmin : min vBC vBD = vBC := min_eq_left hBC
      have hAC : vBC ≤ vAC := by
        rw [← hmin]
        exact h2.trans (min_le_left _ _)
      rw [← separationsCross_swap_left]
      exact theorem_9_4_wlog hTB hAB.2 hCD.1 hBC (by simpa [union_comm] using hAC)
    · have hmin : min vBC vBD = vBD := min_eq_right hBD
      have hAD : vBD ≤ vAD := by
        rw [← hmin]
        exact h2.trans (min_le_right _ _)
      rw [← separationsCross_swap_left, ← separationsCross_swap_right]
      exact theorem_9_4_wlog hTB hAB.2 hCD.2 hBD (by simpa [union_comm] using hAD)

end PaperLib.GraphMinor.GM10
