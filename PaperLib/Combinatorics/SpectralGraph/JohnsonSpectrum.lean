/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SetFamily.JohnsonIncidence
public import PaperLib.Combinatorics.SimpleGraph.Kneser
public import PaperLib.Combinatorics.SpectralGraph.StronglyRegular
public import TauCeti.Combinatorics.SimpleGraph.Spectrum

/-!
# Adjacency Spectrum, Harmonic Eigenspaces, and Spectral Projections of Johnson Graphs

Adjacency spectrum, harmonic eigenspaces, exact multiplicities, and orthogonal spectral
projections of `SimpleGraph.johnsonGraph V k` on a finite ground type `V`: regularity and strong
regularity of `johnsonGraph V 2`, the eigenvalue and multiplicity sequences `johnsonEigenvalue`
and `johnsonMultiplicity`, the Gram-inclusion identity `A + k I = W_{k - 1, k}ᵀ W_{k - 1, k}` and
identification of `adjEuclideanEigenspace` / `spectralProj` with `Johnson.harmonicSubspace` /
`Johnson.harmonicProj`, vertex-transitivity and closed-form projection diagonals, and concrete
spectral and truncation-sharpness witnesses on `Fin 4`, `Fin 3`, and `Fin 2`.

## Main declarations

- **Regularity & sequences**: `SimpleGraph.isRegularOfDegree_johnsonGraph`,
  `SimpleGraph.isSRGWith_johnsonGraph_two`,
  `SimpleGraph.johnsonEigenvalue`, `SimpleGraph.johnsonEigenvalue_eq_of_le`,
  `SimpleGraph.johnsonEigenvalue_zero`, `SimpleGraph.johnsonEigenvalue_zero_of_le`,
  `SimpleGraph.johnsonEigenvalue_self`, `SimpleGraph.johnsonEigenvalue_sub_succ`,
  `SimpleGraph.johnsonEigenvalue_succ_lt`, `SimpleGraph.johnsonEigenvalue_zero_sub`,
  `SimpleGraph.strictAntiOn_johnsonEigenvalue`, `SimpleGraph.johnsonEigenvalue_injective_of_le`,
  `SimpleGraph.johnsonMultiplicity`, `SimpleGraph.johnsonMultiplicity_zero`,
  `SimpleGraph.johnsonMultiplicity_succ`, `SimpleGraph.johnsonMultiplicity_pos`,
  `SimpleGraph.sum_johnsonMultiplicity`, `SimpleGraph.johnsonMultiplicity_cast_eq_div`.
- **Harmonic eigenspaces & spectrum**: `SimpleGraph.inclOpAdj_inclOp_sub_one_apply`,
  `SimpleGraph.toEuclideanLin_adjMatrix_johnsonGraph_add_smul_id`,
  `SimpleGraph.adjMatrix_johnsonGraph_mulVec_of_mem_harmonicSubspace`,
  `SimpleGraph.adjEuclideanEigenspace_johnsonGraph_eq_harmonicSubspace`,
  `SimpleGraph.toEuclideanLin_spectralProj_johnsonGraph_eq_harmonicProj`,
  `SimpleGraph.injective_inclOpAdj_of_two_mul_le`, `SimpleGraph.finrank_inclSubspace_eq_choose`,
  `SimpleGraph.finrank_harmonicSubspace_eq_johnsonMultiplicity`,
  `SimpleGraph.finrank_harmonicSubspace_pos`,
  `SimpleGraph.finrank_adjEuclideanEigenspace_johnsonGraph_eq`,
  `SimpleGraph.finrank_adjEuclideanEigenspace_johnsonGraph_pos`,
  `SimpleGraph.count_adjSpectrum_johnsonGraph_eq`,
  `SimpleGraph.count_adjSpectrum_johnsonGraph_pos`,
  `SimpleGraph.count_roots_charpoly_johnsonGraph_eq`,
  `SimpleGraph.adjEuclideanEigenspace_johnsonGraph_ne_bot_iff`,
  `SimpleGraph.mem_adjSpectrum_johnsonGraph_iff`.
- **Projections & witnesses**: `SimpleGraph.exists_perm_johnsonGraphIso_apply`,
  `SimpleGraph.norm_sq_spectralProj_johnsonGraph_single`,
  `SimpleGraph.spectralProj_johnsonGraph_diag_eq_div`,
  `SimpleGraph.spectralProj_johnsonGraph_diag_eq_factorial`,
  `SimpleGraph.spectralProj_johnsonGraph_diag_eq_factorial_real`,
  `SimpleGraph.spectralProj_johnsonGraph_diag_pos`,
  `SimpleGraph.spectralProj_johnsonGraph_zero_apply`, `SimpleGraph.johnsonEigenvalue_four_two_zero`,
  `SimpleGraph.johnsonEigenvalue_four_two_one`, `SimpleGraph.johnsonEigenvalue_four_two_two`,
  `SimpleGraph.count_adjSpectrum_johnsonGraph_fin_four_two`,
  `SimpleGraph.mem_adjSpectrum_johnsonGraph_fin_four_two_iff`,
  `SimpleGraph.spectralProj_johnsonGraph_fin_four_two_diag`,
  `SimpleGraph.finrank_harmonicSubspace_fin_three_two_two`,
  `SimpleGraph.johnsonMultiplicity_three_two`,
  `SimpleGraph.johnsonEigenvalue_zero_sub_counterexample`,
  `SimpleGraph.sum_johnsonMultiplicity_counterexample`.

## References

* Hajime Tanaka, Mohamed Sabri, Renato Portugal, *Spatial Search on Johnson Graphs by
  Continuous-Time Quantum Walk*, arXiv:2108.01992 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Finset Function
open scoped Matrix InnerProductSpace

namespace SimpleGraph

/-! ### 1. Regularity, Connectivity, and Strong Regularity of Johnson Graphs -/

private def swapSlice {V : Type*} [DecidableEq V] {k : ℕ} (S : {s : Finset V // s.card = k})
    {a b : V} (ha : a ∈ S.val) (hb : b ∉ S.val) : {s : Finset V // s.card = k} :=
  ⟨insert b (S.val.erase a), by
    have hb' : b ∉ S.val.erase a := fun h ↦ hb (mem_of_mem_erase h)
    have hpos : 1 ≤ k := S.property ▸ card_pos.mpr ⟨a, ha⟩
    rw [card_insert_of_notMem hb', card_erase_of_mem ha, S.property]; omega⟩

private lemma adj_swapSlice {V : Type*} [DecidableEq V] {k : ℕ}
    (S : {s : Finset V // s.card = k}) {a b : V} (ha : a ∈ S.val) (hb : b ∉ S.val) :
    (johnsonGraph V k).Adj S (swapSlice S ha hb) := by
  rw [johnsonGraph_adj]; have hpos : 1 ≤ k := S.property ▸ card_pos.mpr ⟨a, ha⟩
  have hinter : S.val ∩ insert b (S.val.erase a) = S.val.erase a := by
    ext x; simp only [mem_inter, mem_insert, mem_erase]
    exact ⟨fun ⟨hxS, hx⟩ ↦ ⟨hx.elim (fun hxb ↦ absurd (hxb ▸ hxS) hb) And.left, hxS⟩,
      fun ⟨hne, hxS⟩ ↦ ⟨hxS, Or.inr ⟨hne, hxS⟩⟩⟩
  change #(S.val ∩ insert b (S.val.erase a)) + 1 =
      k; rw [hinter, card_erase_of_mem ha, S.property]; omega

private lemma reachable_johnsonGraph {V : Type*} [DecidableEq V] {k : ℕ}
    (S T : {s : Finset V // s.card = k}) : (johnsonGraph V k).Reachable S T := by
  suffices ∀ m : ℕ, ∀ S : {s : Finset V // s.card = k},
      #(S.val \ T.val) = m → (johnsonGraph V k).Reachable S T from this #(S.val \ T.val) S rfl
  intro m; induction m with
  | zero =>
    intro S h0; exact Subtype.ext (eq_of_subset_of_card_le
      (sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp h0))
          (by rw [S.property, T.property])) ▸ Reachable.refl S
  | succ m ih =>
    intro S hm; obtain ⟨a, ha⟩ := card_pos.mp (by omega : 0 < #(S.val \ T.val))
    have hTS : #(T.val \ S.val) = m + 1 := by
      have h1 := card_sdiff_add_card_inter S.val T.val; have h2 :=
          card_sdiff_add_card_inter T.val S.val
      rw [S.property] at h1; rw [T.property, inter_comm] at h2; omega
    obtain ⟨b, hb⟩ := card_pos.mp (by omega : 0 < #(T.val \ S.val))
    obtain ⟨haS, _⟩ := mem_sdiff.mp ha; obtain ⟨hbT, hbS⟩ := mem_sdiff.mp hb
    have hsdiff : (swapSlice S haS hbS).val \ T.val = (S.val \ T.val).erase a := by
      ext x; simp only [swapSlice, mem_sdiff, mem_insert, mem_erase]
      exact ⟨fun ⟨hx, hxT⟩ ↦ ⟨hx.elim (fun hxb ↦ absurd (hxb ▸ hbT) hxT) And.left,
          ⟨hx.elim (fun hxb ↦ absurd (hxb ▸ hbT) hxT) And.right, hxT⟩⟩,
        fun ⟨hne, hxS, hxT⟩ ↦ ⟨Or.inr ⟨hne, hxS⟩, hxT⟩⟩
    exact (adj_swapSlice S haS hbS).reachable.trans
      (ih _ (by rw [hsdiff, card_erase_of_mem ha, hm]; rfl))

private lemma card_commonNeighbors_eq {W : Type*} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) [DecidableRel G.Adj] (x y : W) :
    Fintype.card (G.commonNeighbors x y) = #(G.neighborFinset x ∩ G.neighborFinset y) := by
  rw [← Set.toFinset_card]; congr 1; ext z; simp [mem_commonNeighbors]

section RegularityAndSRG

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- For every `k : ℕ`, `johnsonGraph V k` is regular of degree `k * (Fintype.card V - k)`. -/
theorem isRegularOfDegree_johnsonGraph (k : ℕ) :
    (johnsonGraph V k).IsRegularOfDegree (k * (Fintype.card V - k)) := by
  intro S; rw [← (johnsonGraph V k).card_neighborFinset_eq_degree]
  have hcard : #(S.val ×ˢ (Finset.univ \ S.val)) = k * (Fintype.card V - k) := by
    rw [card_product, card_sdiff_of_subset (subset_univ S.val), card_univ, S.property]
  rw [← hcard]
  refine (Finset.card_bij
    (fun p hp ↦ swapSlice S (mem_product.mp hp).1 (mem_sdiff.mp (mem_product.mp hp).2).2)
    (fun p hp ↦ (mem_neighborFinset _ _ _).mpr
      (adj_swapSlice S (mem_product.mp hp).1 (mem_sdiff.mp (mem_product.mp hp).2).2))
    ?_ ?_).symm
  · intro p₁ hp₁ p₂ _ heq
    obtain ⟨ha₁, hb₁⟩ := mem_product.mp hp₁
    have hbS₁ : p₁.2 ∉ S.val := (mem_sdiff.mp hb₁).2
    have hval : insert p₁.2 (S.val.erase p₁.1) = insert p₂.2 (S.val.erase p₂.1) :=
      congrArg Subtype.val heq
    have ha_eq : p₁.1 = p₂.1 := by
      by_contra hne
      have hmem : p₁.1 ∈ insert p₂.2 (S.val.erase p₂.1) :=
        mem_insert_of_mem (mem_erase.mpr ⟨hne, ha₁⟩)
      rw [← hval, mem_insert, mem_erase] at hmem
      exact hmem.elim (fun h ↦ hbS₁ (h ▸ ha₁)) fun h ↦ h.1 rfl
    have hb_eq : p₁.2 = p₂.2 := by
      have hmem : p₁.2 ∈ insert p₂.2 (S.val.erase p₂.1) := hval ▸ mem_insert_self _ _
      rw [mem_insert, mem_erase] at hmem
      exact hmem.elim id fun h ↦ absurd h.2 hbS₁
    exact Prod.ext ha_eq hb_eq
  · intro T hT; rw [mem_neighborFinset, johnsonGraph_adj] at hT
    obtain ⟨a, ha⟩ := card_eq_one.mp (by
      have h := card_sdiff_add_card_inter S.val T.val; rw [S.property] at h; omega : #(S.val \
          T.val) = 1)
    obtain ⟨b, hb⟩ := card_eq_one.mp (by
      have h := card_sdiff_add_card_inter T.val S.val
      rw [T.property, inter_comm] at h; omega : #(T.val \ S.val) = 1)
    have ha' : a ∈ S.val \ T.val := ha ▸ mem_singleton_self a
    have hb' : b ∈ T.val \ S.val := hb ▸ mem_singleton_self b
    refine ⟨(a, b), mem_product.mpr ⟨(mem_sdiff.mp ha').1,
        mem_sdiff.mpr ⟨mem_univ b, (mem_sdiff.mp hb').2⟩⟩, Subtype.ext ?_⟩
    ext x; simp only [swapSlice, mem_insert, mem_erase]
    refine ⟨?_, fun hxT ↦ ?_⟩
    · rintro (rfl | ⟨hne, hxS⟩)
      · exact (mem_sdiff.mp hb').1
      · by_contra hxT; exact hne (mem_singleton.mp (ha ▸ mem_sdiff.mpr ⟨hxS, hxT⟩))
    · by_cases hxS : x ∈ S.val
      · exact Or.inr ⟨fun hxa ↦ (mem_sdiff.mp ha').2 (hxa ▸ hxT), hxS⟩
      · exact Or.inl (mem_singleton.mp (hb ▸ mem_sdiff.mpr ⟨hxT, hxS⟩))

private lemma connected_johnsonGraph_aux {k : ℕ} (hkn : k ≤ Fintype.card V) :
    (johnsonGraph V k).Connected := by
  have : Nonempty {s : Finset V // s.card = k} :=
    Fintype.card_pos_iff.mp (card_finset_card_eq (V := V) k ▸ Nat.choose_pos hkn)
  exact ⟨reachable_johnsonGraph⟩

/-- When `2 ≤ Fintype.card V`, the triangular graph `johnsonGraph V 2` is strongly regular with
parameters `((Fintype.card V).choose 2, 2 * (Fintype.card V - 2), Fintype.card V - 2, 4)`. -/
theorem isSRGWith_johnsonGraph_two (h2 : 2 ≤ Fintype.card V) :
    (johnsonGraph V 2).IsSRGWith ((Fintype.card V).choose 2) (2 * (Fintype.card V - 2))
      (Fintype.card V - 2) 4 where
  card := card_finset_card_eq 2
  regular := isRegularOfDegree_johnsonGraph 2
  of_adj S T hadj := by
    rw [card_commonNeighbors_eq]; rw [johnsonGraph_adj] at hadj
    obtain ⟨a, ha⟩ := card_eq_one.mp (by omega : #(S.val ∩ T.val) = 1)
    obtain ⟨haS, haT⟩ := mem_inter.mp (ha ▸ mem_singleton_self a)
    obtain ⟨b, hb⟩ := card_eq_one.mp (by
      have h := card_sdiff_add_card_inter S.val T.val; rw [S.property] at h; omega : #(S.val \
          T.val) = 1)
    obtain ⟨c, hc⟩ := card_eq_one.mp (by
      have h := card_sdiff_add_card_inter T.val S.val
      rw [T.property, inter_comm] at h; omega : #(T.val \ S.val) = 1)
    obtain ⟨_, hbT⟩ := mem_sdiff.mp (hb ▸ mem_singleton_self b)
    obtain ⟨hcT, hcS⟩ := mem_sdiff.mp (hc ▸ mem_singleton_self c)
    have hab : a ≠ b := fun h ↦ hbT (h ▸ haT)
    have hac : a ≠ c := fun h ↦ hcS (h ▸ haS)
    have hbc : b ≠ c := fun h ↦ hbT (h ▸ hcT)
    have hS_eq : S.val = {a, b} := by
        rw [← sdiff_union_inter S.val T.val, hb, ha]; ext x; simp [or_comm]
    have hT_eq : T.val = {a, c} := by
      rw [← sdiff_union_inter T.val S.val, hc, inter_comm, ha]; ext x; simp [or_comm]
    have hsdiff_card : #(Finset.univ \ T.val) = Fintype.card V - 2 := by
      have hV : Fintype.card V = Fintype.card V - 2 + 2 := (Nat.sub_add_cancel h2).symm
      rw [card_sdiff_of_subset (subset_univ T.val), card_univ, T.property, hV]
    rw [← hsdiff_card]
    refine (Finset.card_bij
      (fun x hx ↦ ⟨if x = b then {b, c} else {a, x}, by
        split_ifs with hxb
        · exact card_pair hbc
        · exact card_pair fun hax ↦ (mem_sdiff.mp hx).2 (hax ▸ haT)⟩)
      ?_ ?_ ?_).symm
    · intro x hx
      have hxT : x ∉ T.val := (mem_sdiff.mp hx).2
      have hxa : x ≠ a := fun h ↦ hxT (h ▸ haT)
      have hxc : x ≠ c := fun h ↦ hxT (h ▸ hcT)
      rw [mem_inter, mem_neighborFinset, mem_neighborFinset, johnsonGraph_adj, johnsonGraph_adj]
      change #(S.val ∩ if x = b then {b, c} else {a, x}) + 1 = 2 ∧
        #(T.val ∩ if x = b then {b, c} else {a, x}) + 1 = 2
      split_ifs with hxb
      · have h1 : S.val ∩ {b, c} = {b} := by ext z; simp only [hS_eq, mem_inter]; grind
        have h2' : T.val ∩ {b, c} = {c} := by ext z; simp only [hT_eq, mem_inter]; grind
        rw [h1, h2', card_singleton, card_singleton]; exact ⟨rfl, rfl⟩
      · have h1 : S.val ∩ {a, x} = {a} := by ext z; simp only [hS_eq, mem_inter]; grind
        have h2' : T.val ∩ {a, x} = {a} := by ext z; simp only [hT_eq, mem_inter]; grind
        rw [h1, h2', card_singleton]; exact ⟨rfl, rfl⟩
    · intro x₁ hx₁ x₂ _ heq
      have hval : (if x₁ = b then ({b, c} : Finset V) else {a, x₁}) =
          if x₂ = b then {b, c} else {a, x₂} := congrArg Subtype.val heq
      by_cases hx₁b : x₁ = b <;> by_cases hx₂b : x₂ = b
      · exact hx₁b.trans hx₂b.symm
      · simp only [hx₁b, hx₂b, ↓reduceIte] at hval
        have hm : a ∈ ({b, c} : Finset V) := hval ▸ mem_insert_self a {x₂}; simp [hab, hac] at hm
      · simp only [hx₁b, hx₂b, ↓reduceIte] at hval
        have hm : a ∈ ({b, c} : Finset V) := hval.symm ▸ mem_insert_self a {x₁}
        simp [hab, hac] at hm
      · simp only [hx₁b, hx₂b, ↓reduceIte] at hval
        have hx₁a : x₁ ≠ a := fun h ↦ (mem_sdiff.mp hx₁).2 (h ▸ haT)
        have hm : x₁ ∈ ({a, x₂} : Finset V) := hval ▸ mem_insert_of_mem (mem_singleton_self x₁)
        exact (mem_insert.mp hm).elim (fun h ↦ absurd h hx₁a) mem_singleton.mp
    · intro U hU
      rw [mem_inter, mem_neighborFinset, mem_neighborFinset,
        johnsonGraph_adj, johnsonGraph_adj] at hU
      obtain ⟨hUS, hUT⟩ := hU
      by_cases haU : a ∈ U.val
      · obtain ⟨d, hd⟩ :=
          card_eq_one.mp (by rw [card_erase_of_mem haU, U.property] : #(U.val.erase a) = 1)
        obtain ⟨hda, _⟩ := mem_erase.mp (hd ▸ mem_singleton_self d)
        have hU_eq : U.val = {a, d} := by rw [← insert_erase haU, hd]
        have hdb : d ≠ b := by
          rintro rfl; rw [hS_eq, hU_eq, inter_self, card_pair hab] at hUS; omega
        have hdc : d ≠ c := by
          rintro rfl; rw [hT_eq, hU_eq, inter_self, card_pair hac] at hUT; omega
        refine ⟨d, mem_sdiff.mpr ⟨mem_univ d, by simp [hT_eq, hda, hdc]⟩, Subtype.ext ?_⟩
        simp [hdb, hU_eq]
      · have hmem_of : ∀ {x : V} {X : Finset V}, X = {a, x} → #(X ∩ U.val) + 1 = 2 → x ∈ U.val := by
          intro x X hX hXU; obtain ⟨z, hz⟩ := card_pos.mp (by omega : 0 < #(X ∩ U.val))
          obtain ⟨hzX, hzU⟩ := mem_inter.mp hz; rw [hX, mem_insert, mem_singleton] at hzX
          exact (hzX.resolve_left fun hza ↦ haU (hza ▸ hzU)) ▸ hzU
        have hsub : ({b, c} : Finset V) ⊆ U.val :=
          insert_subset_iff.mpr ⟨hmem_of hS_eq hUS, singleton_subset_iff.mpr (hmem_of hT_eq hUT)⟩
        refine ⟨b, mem_sdiff.mpr ⟨mem_univ b, hbT⟩, Subtype.ext ?_⟩
        simp [eq_of_subset_of_card_le hsub (by rw [U.property, card_pair hbc])]
  of_not_adj S T hne hnadj := by
    rw [card_commonNeighbors_eq]; rw [johnsonGraph_adj] at hnadj
    have hinter_le : #(S.val ∩ T.val) ≤ 2 := (card_le_card inter_subset_left).trans_eq S.property
    have hinter_ne_two : #(S.val ∩ T.val) ≠ 2 := fun h2' ↦ hne <| Subtype.ext <|
      (eq_of_subset_of_card_le inter_subset_left (by rw [S.property, h2'])).symm.trans
        (eq_of_subset_of_card_le inter_subset_right (by rw [T.property, h2']))
    have hdisj : Disjoint S.val T.val :=
      disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (by omega))
    have hprod_card : #(S.val ×ˢ T.val) = 4 := by rw [card_product, S.property, T.property]
    rw [← hprod_card]
    refine (Finset.card_bij
      (fun p hp ↦ ⟨{p.1, p.2}, card_pair fun h ↦
        Finset.disjoint_left.mp hdisj (mem_product.mp hp).1 (h ▸ (mem_product.mp hp).2)⟩)
      ?_ ?_ ?_).symm
    · intro p hp; obtain ⟨hxS, hyT⟩ := mem_product.mp hp
      have hxT : p.1 ∉ T.val := Finset.disjoint_left.mp hdisj hxS
      have hyS : p.2 ∉ S.val := Finset.disjoint_right.mp hdisj hyT
      rw [mem_inter, mem_neighborFinset, mem_neighborFinset, johnsonGraph_adj, johnsonGraph_adj]
      have h1 : S.val ∩ {p.1, p.2} = {p.1} := by ext z; simp only [mem_inter]; grind
      have h2' : T.val ∩ {p.1, p.2} = {p.2} := by ext z; simp only [mem_inter]; grind
      change (#(S.val ∩ {p.1, p.2}) + 1 = 2) ∧ (#(T.val ∩ {p.1, p.2}) + 1 = 2)
      rw [h1, h2', card_singleton, card_singleton]; exact ⟨rfl, rfl⟩
    · intro p₁ hp₁ p₂ hp₂ heq
      obtain ⟨hx₁, hy₁⟩ := mem_product.mp hp₁; obtain ⟨hx₂, hy₂⟩ := mem_product.mp hp₂
      have hval : ({p₁.1, p₁.2} : Finset V) = {p₂.1, p₂.2} := congrArg Subtype.val heq
      have hx_eq : p₁.1 = p₂.1 := by
        have hm : p₁.1 ∈ ({p₂.1, p₂.2} : Finset V) := hval ▸ mem_insert_self _ _
        exact (mem_insert.mp hm).elim id fun h ↦
          absurd (mem_singleton.mp h ▸ hx₁) (Finset.disjoint_right.mp hdisj hy₂)
      have hy_eq : p₁.2 = p₂.2 := by
        have hm : p₁.2 ∈ ({p₂.1, p₂.2} : Finset V) :=
          hval ▸ mem_insert_of_mem (mem_singleton_self _)
        exact (mem_insert.mp hm).elim
          (fun h ↦ absurd (h ▸ hy₁) (Finset.disjoint_left.mp hdisj hx₂)) mem_singleton.mp
      exact Prod.ext hx_eq hy_eq
    · intro U hU
      rw [mem_inter, mem_neighborFinset, mem_neighborFinset,
        johnsonGraph_adj, johnsonGraph_adj] at hU
      obtain ⟨x, hx⟩ := card_eq_one.mp (by omega : #(S.val ∩ U.val) = 1)
      obtain ⟨y, hy⟩ := card_eq_one.mp (by omega : #(T.val ∩ U.val) = 1)
      obtain ⟨hxS, hxU⟩ := mem_inter.mp (hx ▸ mem_singleton_self x)
      obtain ⟨hyT, hyU⟩ := mem_inter.mp (hy ▸ mem_singleton_self y)
      have hxy : x ≠ y := fun h ↦ Finset.disjoint_left.mp hdisj hxS (h ▸ hyT)
      have hsub : ({x, y} : Finset V) ⊆ U.val :=
        insert_subset_iff.mpr ⟨hxU, singleton_subset_iff.mpr hyU⟩
      exact ⟨(x, y), mem_product.mpr ⟨hxS, hyT⟩,
        Subtype.ext (eq_of_subset_of_card_le hsub (by rw [U.property, card_pair hxy]))⟩

end RegularityAndSRG

/-! ### 2. Johnson Eigenvalue and Multiplicity Sequences -/

/-- The Johnson eigenvalue sequence `λ_ℓ(n, k) = (k - ℓ)_+ * (n - k - ℓ)_+ - ℓ` in `ℝ`. -/
def johnsonEigenvalue (n k ℓ : ℕ) : ℝ := ((k - ℓ : ℕ) : ℝ) * ((n - k - ℓ : ℕ) : ℝ) - (ℓ : ℝ)

theorem johnsonEigenvalue_def (n k ℓ : ℕ) :
    johnsonEigenvalue n k ℓ = ((k - ℓ : ℕ) : ℝ) * ((n - k - ℓ : ℕ) : ℝ) - (ℓ : ℝ) := rfl

/-- Untruncated polynomial form of `johnsonEigenvalue n k ℓ` when `ℓ ≤ k` and `2 * k ≤ n`. -/
theorem johnsonEigenvalue_eq_of_le {n k ℓ : ℕ} (hℓk : ℓ ≤ k) (h2k : 2 * k ≤ n) :
    johnsonEigenvalue n k ℓ = ((k : ℝ) - (ℓ : ℝ)) * ((n : ℝ) - (k : ℝ) - (ℓ : ℝ)) - (ℓ : ℝ) := by
  rw [johnsonEigenvalue_def, Nat.cast_sub hℓk, Nat.cast_sub (by omega : ℓ ≤ n - k),
    Nat.cast_sub (by omega : k ≤ n)]

@[simp, grind =] theorem johnsonEigenvalue_zero (n k : ℕ) :
    johnsonEigenvalue n k 0 = (k : ℝ) * ((n - k : ℕ) : ℝ) := by simp [johnsonEigenvalue_def]

/-- Real-cast form `johnsonEigenvalue n k 0 = k * (n - k)` when `k ≤ n`. -/
theorem johnsonEigenvalue_zero_of_le {n k : ℕ} (hkn : k ≤ n) :
    johnsonEigenvalue n k 0 = (k : ℝ) * ((n : ℝ) - (k : ℝ)) := by
  rw [johnsonEigenvalue_zero, Nat.cast_sub hkn]

@[simp, grind =] theorem johnsonEigenvalue_self (n k : ℕ) :
    johnsonEigenvalue n k k = -(k : ℝ) := by simp [johnsonEigenvalue_def]

/-- Step difference `johnsonEigenvalue n k ℓ - johnsonEigenvalue n k (ℓ + 1) = n - 2 * ℓ`
(`ℓ < k`, `2 * k ≤ n`). -/
theorem johnsonEigenvalue_sub_succ {n k ℓ : ℕ} (hℓk : ℓ < k) (h2k : 2 * k ≤ n) :
    johnsonEigenvalue n k ℓ - johnsonEigenvalue n k (ℓ + 1) = (n : ℝ) - 2 * (ℓ : ℝ) := by
  rw [johnsonEigenvalue_eq_of_le hℓk.le h2k, johnsonEigenvalue_eq_of_le (by omega) h2k]
  push_cast; ring

/-- Strict step decrease `λ_{ℓ + 1}(n, k) < λ_ℓ(n, k)` for `ℓ < k` and `2 * k ≤ n`. -/
theorem johnsonEigenvalue_succ_lt {n k ℓ : ℕ} (hℓk : ℓ < k) (h2k : 2 * k ≤ n) :
    johnsonEigenvalue n k (ℓ + 1) < johnsonEigenvalue n k ℓ := by
  have hlt : (2 : ℝ) * (ℓ : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 2 * ℓ < n)
  linarith [johnsonEigenvalue_sub_succ hℓk h2k]

/-- Difference from the principal eigenvalue: `λ_0(n, k) - λ_ℓ(n, k) = ℓ * (n - ℓ + 1)`
(`ℓ ≤ k`, `k + ℓ ≤ n`). -/
theorem johnsonEigenvalue_zero_sub {n k ℓ : ℕ} (hℓk : ℓ ≤ k) (hkl : k + ℓ ≤ n) :
    johnsonEigenvalue n k 0 - johnsonEigenvalue n k ℓ = (ℓ : ℝ) * ((n : ℝ) - (ℓ : ℝ) + 1) := by
  rw [johnsonEigenvalue_zero_of_le (by omega), johnsonEigenvalue_def, Nat.cast_sub hℓk,
    Nat.cast_sub (by omega : ℓ ≤ n - k), Nat.cast_sub (by omega : k ≤ n)]; ring

/-- When `2 * k ≤ n`, `johnsonEigenvalue n k` is strictly antitone on `Set.Iic k`. -/
theorem strictAntiOn_johnsonEigenvalue {n k : ℕ} (h2k : 2 * k ≤ n) :
    StrictAntiOn (johnsonEigenvalue n k) (Set.Iic k) := by
  intro a ha b hb hab; rw [Set.mem_Iic] at ha hb
  rw [johnsonEigenvalue_eq_of_le ha h2k, johnsonEigenvalue_eq_of_le hb h2k]
  have hab' : (a : ℝ) < (b : ℝ) := Nat.cast_lt.mpr hab
  have hsum : (a : ℝ) + (b : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : a + b < n)
  nlinarith

/-- When `2 * k ≤ n`, `johnsonEigenvalue n k` is injective on `{0, ..., k}`. -/
theorem johnsonEigenvalue_injective_of_le {n k a b : ℕ} (h2k : 2 * k ≤ n) (ha : a ≤ k)
    (hb : b ≤ k) (heq : johnsonEigenvalue n k a = johnsonEigenvalue n k b) : a = b :=
  (strictAntiOn_johnsonEigenvalue h2k).injOn ha hb heq

/-- The Johnson multiplicity sequence `m_0(n) = 1` and `m_ℓ(n) = C(n, ℓ) - C(n, ℓ - 1)` (`1 ≤ ℓ`).
-/
def johnsonMultiplicity (n ℓ : ℕ) : ℕ := if ℓ = 0 then 1 else n.choose ℓ - n.choose (ℓ - 1)

theorem johnsonMultiplicity_def (n ℓ : ℕ) :
    johnsonMultiplicity n ℓ = if ℓ = 0 then 1 else n.choose ℓ - n.choose (ℓ - 1) := rfl

@[simp, grind =] theorem johnsonMultiplicity_zero (n : ℕ) : johnsonMultiplicity n 0 = 1 := rfl

@[simp, grind =] theorem johnsonMultiplicity_succ (n ℓ : ℕ) :
    johnsonMultiplicity n (ℓ + 1) = n.choose (ℓ + 1) - n.choose ℓ := rfl

private lemma choose_le_choose_succ {n m : ℕ} (h : 2 * (m + 1) ≤ n + 1) :
    n.choose m ≤ n.choose (m + 1) :=
  Nat.le_of_mul_le_mul_right
    (Nat.choose_succ_right_eq n m ▸ Nat.mul_le_mul_left _ (by omega)) (Nat.succ_pos m)

private lemma choose_lt_choose_succ {n m : ℕ} (h : 2 * (m + 1) ≤ n) :
    n.choose m < n.choose (m + 1) := (Nat.mul_lt_mul_right (Nat.succ_pos m)).mp <|
  Nat.choose_succ_right_eq n m ▸ Nat.mul_lt_mul_of_pos_left (by omega) (Nat.choose_pos (by omega))

/-- Whenever `2 * ℓ ≤ n`, `johnsonMultiplicity n ℓ` is strictly positive. -/
theorem johnsonMultiplicity_pos {n ℓ : ℕ} (h2ℓ : 2 * ℓ ≤ n) : 0 < johnsonMultiplicity n ℓ := by
  cases ℓ with | zero => simp | succ m => exact Nat.sub_pos_of_lt (choose_lt_choose_succ h2ℓ)

/-- Telescoping sum `∑ ℓ ∈ range (k + 1), johnsonMultiplicity n ℓ = n.choose k` (`2 * k ≤ n + 1`).
-/
theorem sum_johnsonMultiplicity {n k : ℕ} (h : 2 * k ≤ n + 1) :
    ∑ ℓ ∈ Finset.range (k + 1), johnsonMultiplicity n ℓ = n.choose k := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih (by omega), johnsonMultiplicity_succ]
    exact Nat.add_sub_of_le (choose_le_choose_succ h)

/-- Closed-form factorial ratio for `(johnsonMultiplicity n ℓ : ℝ)` when `2 * ℓ ≤ n`. -/
theorem johnsonMultiplicity_cast_eq_div {n ℓ : ℕ} (h2ℓ : 2 * ℓ ≤ n) :
    (johnsonMultiplicity n ℓ : ℝ) =
      ((n.factorial : ℝ) * ((n : ℝ) - 2 * (ℓ : ℝ) + 1)) /
        ((ℓ.factorial : ℝ) * ((n - ℓ + 1).factorial : ℝ)) := by
  cases ℓ with
  | zero =>
    simp only [johnsonMultiplicity_zero, Nat.cast_one, Nat.sub_zero, Nat.cast_zero, mul_zero,
      sub_zero, Nat.factorial_zero, one_mul, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add]
    have hpos : (0 : ℝ) < ((n : ℝ) + 1) * (n.factorial : ℝ) := by positivity
    field_simp [hpos.ne']
  | succ m =>
    rw [johnsonMultiplicity_succ, Nat.cast_sub (choose_le_choose_succ (by omega)),
      Johnson.choose_cast_eq_div (by omega : m + 1 ≤ n),
      Johnson.choose_cast_eq_div (by omega : m ≤ n),
      show n - m = (n - (m + 1)) + 1 by omega, show n - (m + 1) + 1 = (n - (m + 1)) + 1 by rfl]
    simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have hmfac : (m.factorial : ℝ) ≠ 0 := by positivity
    have hrfac : ((n - (m + 1)).factorial : ℝ) ≠ 0 := by positivity
    have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
    have hr1 : ((n - (m + 1) : ℕ) : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hmfac, hrfac, hm1, hr1]; rw [Nat.cast_sub (by omega : m + 1 ≤ n)]; push_cast; ring

/-! ### 3. Harmonic Eigenspaces and Exact Multiplicity Spectrum -/

section HarmonicSpectrum

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Pointwise Gram-inclusion identity on `Johnson.Space V k` (`1 ≤ k`):
`W_{k - 1, k}ᵀ (W_{k - 1, k} v) = A(J(V, k)) v + k • v`. -/
theorem inclOpAdj_inclOp_sub_one_apply {k : ℕ} (hk : 1 ≤ k) (v : Johnson.Space V k) :
    Johnson.inclOpAdj (k - 1) k (Johnson.inclOp (k - 1) k v) =
      WithLp.toLp 2 ((johnsonGraph V k).adjMatrix ℝ *ᵥ v.ofLp) + (k : ℝ) • v := by
  ext S; rw [Johnson.inclOpAdj_apply]
  have hinner : ∀ R : Johnson.Slice V (k - 1),
      (if R.val ⊆ S.val then Johnson.inclOp (k - 1) k v R else 0) =
        ∑ T : Johnson.Slice V k, if R.val ⊆ S.val ∧ R.val ⊆ T.val then v T else 0 := fun R ↦ by
    rw [Johnson.inclOp_apply]; by_cases hRS : R.val ⊆ S.val <;> simp [hRS]
  simp_rw [hinner]; rw [Finset.sum_comm]
  have hcount : ∀ T : Johnson.Slice V k,
      (∑ R : Johnson.Slice V (k - 1), if R.val ⊆ S.val ∧ R.val ⊆ T.val then v T else 0) =
        ((#(S.val ∩ T.val)).choose (k - 1) : ℝ) * v T := fun T ↦ by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hcard := Johnson.card_slice_filter_subset (Finset.empty_subset (S.val ∩ T.val)) (k - 1)
    simp only [card_empty, Nat.zero_le, ↓reduceIte, Nat.sub_zero, empty_subset, true_and] at hcard
    rw [show (Finset.univ.filter fun R : Johnson.Slice V (k - 1) ↦ R.val ⊆ S.val ∧ R.val ⊆ T.val) =
        Finset.univ.filter fun R : Johnson.Slice V (k - 1) ↦ R.val ⊆ S.val ∩ T.val by
        ext R; simp [subset_inter_iff], hcard]
  simp_rw [hcount]
  simp only [WithLp.ofLp_add, Pi.add_apply, Matrix.mulVec, dotProduct, adjMatrix_apply,
    WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
  have hsplit : ∀ T : Johnson.Slice V k,
      ((#(S.val ∩ T.val)).choose (k - 1) : ℝ) * v T =
        (if (johnsonGraph V k).Adj S T then 1 else 0) * v T +
          if T = S then (k : ℝ) * v S else 0 := fun T ↦ by
    by_cases hTS : T = S
    · subst hTS
      have hchoose : k.choose (k - 1) = k := by
        rw [← Nat.choose_symm (by omega : k - 1 ≤ k), show k - (k - 1) = 1 by omega,
          Nat.choose_one_right]
      simp [T.property, hchoose, SimpleGraph.irrefl]
    · have hss : S.val ∩ T.val ⊂ S.val :=
        Finset.ssubset_iff_subset_ne.mpr ⟨inter_subset_left, fun heq ↦
        hTS (Subtype.ext
          (eq_of_subset_of_card_le (heq ▸ inter_subset_right)
              (by rw [S.property, T.property])).symm)⟩
      have hlt_k : #(S.val ∩ T.val) < k := (card_lt_card hss).trans_eq S.property
      by_cases hadj : (johnsonGraph V k).Adj S T
      · have hc : #(S.val ∩ T.val) = k - 1 := by rw [johnsonGraph_adj] at hadj; omega
        simp only [hadj, hTS, ↓reduceIte, hc, Nat.choose_self, Nat.cast_one, one_mul, add_zero]
      · have hlt : #(S.val ∩ T.val) < k - 1 := by rw [johnsonGraph_adj] at hadj; omega
        simp only [hadj, hTS, ↓reduceIte, Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero, zero_mul,
          add_zero]
  simp_rw [hsplit, Finset.sum_add_distrib]; simp

/-- Operator Gram-inclusion identity (`1 ≤ k`):
`toEuclideanLin (adjMatrix ℝ) + k • id = Johnson.inclOpAdj (k - 1) k ∘ₗ Johnson.inclOp (k - 1) k`.
-/
theorem toEuclideanLin_adjMatrix_johnsonGraph_add_smul_id {k : ℕ} (hk : 1 ≤ k) :
    Matrix.toEuclideanLin ((johnsonGraph V k).adjMatrix ℝ) + (k : ℝ) • LinearMap.id =
      (Johnson.inclOpAdj (α := V) (k - 1) k).comp (Johnson.inclOp (α := V) (k - 1) k) := by
  ext v S
  have h := congrArg (fun x : Johnson.Space V k ↦ x S) (inclOpAdj_inclOp_sub_one_apply hk v)
  simpa [Matrix.toLpLin_apply] using h.symm

/-- Every `v ∈ Johnson.harmonicSubspace V k ℓ` (`2 * k ≤ Fintype.card V`, `ℓ ≤ k`) is an
eigenvector of `(johnsonGraph V k).adjMatrix ℝ` with eigenvalue `johnsonEigenvalue |V| k ℓ`. -/
theorem adjMatrix_johnsonGraph_mulVec_of_mem_harmonicSubspace {k ℓ : ℕ}
    (h2k : 2 * k ≤ Fintype.card V) (hℓk : ℓ ≤ k) {v : Johnson.Space V k}
    (hv : v ∈ Johnson.harmonicSubspace V k ℓ) :
    (johnsonGraph V k).adjMatrix ℝ *ᵥ v.ofLp =
      johnsonEigenvalue (Fintype.card V) k ℓ • v.ofLp := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · obtain rfl : ℓ = 0 := by omega
    ext S; simp [Matrix.mulVec, dotProduct, adjMatrix_apply]
  · have hgram := inclOpAdj_inclOp_sub_one_apply hk v
    rcases eq_or_lt_of_le hℓk with hℓ_eq | hlt
    · rw [hℓ_eq] at hv ⊢
      rw [Johnson.inclOpAdj_comp_inclOp_eq_zero_of_lt le_rfl (by omega) hv] at hgram
      ext S; have hS := congrArg (fun x : Johnson.Space V k ↦ x S) hgram
      simp only [WithLp.ofLp_zero, Pi.zero_apply, WithLp.ofLp_add, Pi.add_apply,
        WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, johnsonEigenvalue_self] at hS ⊢
      linarith
    · rw [Johnson.inclOpAdj_comp_inclOp_apply_of_mem_harmonicSubspace h2k
          (by omega : ℓ ≤ k - 1) (by omega : k - 1 ≤ k) hv,
        show k - (k - 1) = 1 by omega, Nat.choose_one_right, Nat.choose_one_right,
        Nat.cast_sub hℓk,
        show Fintype.card V - (k - 1) - ℓ = Fintype.card V - k - ℓ + 1 by omega,
        Nat.cast_add, Nat.cast_one, Nat.cast_sub (by omega : ℓ ≤ Fintype.card V - k),
        Nat.cast_sub (by omega : k ≤ Fintype.card V)] at hgram
      ext S; have hS := congrArg (fun x : Johnson.Space V k ↦ x S) hgram
      simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, WithLp.ofLp_add, Pi.add_apply,
        johnsonEigenvalue_eq_of_le hℓk h2k] at hS ⊢
      linarith

private lemma smul_harmonicProj_eq_zero_of_mem_adjEuclideanEigenspace {k : ℕ}
    (h2k : 2 * k ≤ Fintype.card V) {θ : ℝ} {v : Johnson.Space V k}
    (hv : v ∈ (johnsonGraph V k).adjEuclideanEigenspace θ) {j : ℕ} (hjk : j ≤ k) :
    (johnsonEigenvalue (Fintype.card V) k j - θ) • Johnson.harmonicProj k j v = 0 := by
  have heig : Matrix.toEuclideanLin ((johnsonGraph V k).adjMatrix ℝ) v = θ • v := by
    ext S; simpa [Matrix.toLpLin_apply] using
      congrFun (((johnsonGraph V k).mem_adjEuclideanEigenspace_iff θ v).mp hv) S
  have hsum_v := Johnson.sum_harmonicProj_eq k v
  have hA_sum : Matrix.toEuclideanLin ((johnsonGraph V k).adjMatrix ℝ) v =
      ∑ i ∈ Finset.range (k + 1),
        johnsonEigenvalue (Fintype.card V) k i • Johnson.harmonicProj k i v := by
    conv_lhs => rw [← hsum_v]
    rw [map_sum]; refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hi_eig := adjMatrix_johnsonGraph_mulVec_of_mem_harmonicSubspace h2k hik
      (Johnson.harmonicProj_mem k i v)
    ext S; simpa [Matrix.toLpLin_apply] using congrFun hi_eig S
  let f : ℕ → Johnson.Space V k := fun i ↦
    (johnsonEigenvalue (Fintype.card V) k i - θ) • Johnson.harmonicProj k i v
  have hf_mem : ∀ i ≤ k, f i ∈ Johnson.harmonicSubspace V k i := fun i _ ↦
    Submodule.smul_mem _ _ (Johnson.harmonicProj_mem k i v)
  have hf_sum : (0 : Johnson.Space V k) = ∑ i ∈ Finset.range (k + 1), f i := by
    have hdiff : ∑ i ∈ Finset.range (k + 1), f i =
        (∑ i ∈ Finset.range (k + 1),
          johnsonEigenvalue (Fintype.card V) k i • Johnson.harmonicProj k i v) -
        ∑ i ∈ Finset.range (k + 1), θ • Johnson.harmonicProj k i v := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ ↦ sub_smul _ _ _
    rw [hdiff, ← hA_sum, ← Finset.smul_sum, hsum_v, heig, sub_self]
  have hnorm := Johnson.norm_sq_eq_sum_of_decomp le_rfl hf_mem hf_sum
  simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at hnorm
  have hj0 : ‖f j‖ ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp hnorm.symm j
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hjk))
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hj0)

/-- When `2 * k ≤ Fintype.card V` and `ℓ ≤ k`, the Euclidean `λ_ℓ(n, k)`-eigenspace of
`johnsonGraph V k` coincides with `Johnson.harmonicSubspace V k ℓ`. -/
theorem adjEuclideanEigenspace_johnsonGraph_eq_harmonicSubspace {k ℓ : ℕ}
    (h2k : 2 * k ≤ Fintype.card V) (hℓk : ℓ ≤ k) :
    (johnsonGraph V k).adjEuclideanEigenspace (johnsonEigenvalue (Fintype.card V) k ℓ) =
      Johnson.harmonicSubspace V k ℓ := by
  refine le_antisymm (fun v hv ↦ ?_) fun v hv ↦
    ((johnsonGraph V k).mem_adjEuclideanEigenspace_iff _ v).mpr
      (adjMatrix_johnsonGraph_mulVec_of_mem_harmonicSubspace h2k hℓk hv)
  rw [← Johnson.sum_harmonicProj_eq k v, Finset.sum_eq_single ℓ]
  · exact Johnson.harmonicProj_mem k ℓ v
  · intro j hj hjℓ
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hsmul := smul_harmonicProj_eq_zero_of_mem_adjEuclideanEigenspace h2k hv hjk
    have hne : johnsonEigenvalue (Fintype.card V) k j -
        johnsonEigenvalue (Fintype.card V) k ℓ ≠ 0 :=
      sub_ne_zero.mpr fun heq ↦ hjℓ (johnsonEigenvalue_injective_of_le h2k hjk hℓk heq)
    exact (smul_eq_zero.mp hsmul).resolve_left hne
  · exact fun hnot ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hℓk)) hnot

/-- When `2 * k ≤ Fintype.card V` and `ℓ ≤ k`, `toEuclideanLin` of the `ℓ`-th spectral projection
of `johnsonGraph V k` equals `Johnson.harmonicProj k ℓ`. -/
theorem toEuclideanLin_spectralProj_johnsonGraph_eq_harmonicProj {k ℓ : ℕ}
    (h2k : 2 * k ≤ Fintype.card V) (hℓk : ℓ ≤ k) :
    Matrix.toEuclideanLin
        ((johnsonGraph V k).spectralProj (johnsonEigenvalue (Fintype.card V) k ℓ)) =
      Johnson.harmonicProj (α := V) k ℓ := by
  rw [toEuclideanLin_spectralProj, adjEuclideanEigenspace_johnsonGraph_eq_harmonicSubspace h2k hℓk,
    Johnson.harmonicProj_def]

private lemma eq_zero_of_inclOpAdj_eq_zero_of_ker {k j : ℕ} (h2k : 2 * k ≤ Fintype.card V)
    (hjk : j ≤ k) {z : Johnson.Space V j} (hz : ∀ m < j, Johnson.inclOp m j z = 0)
    (h0 : Johnson.inclOpAdj j k z = 0) : z = 0 := by
  have hdisj_self : Johnson.disjOp j j z = (-1 : ℝ) ^ j • z := by
    rw [Johnson.disjOp_self_eq_sum_inclOpAdj_comp_inclOp, Finset.sum_eq_single j]
    · rw [Johnson.inclOp_self_eq_id, Johnson.inclOpAdj_self_eq_id]
    · intro m hm _; rw [hz m (by have := Finset.mem_range.mp hm; omega), map_zero, smul_zero]
    · exact fun hnot ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_self j)) hnot
  have hstep : Johnson.disjOp j k (Johnson.inclOpAdj j k z) =
      ((Fintype.card V - j - j).choose (k - j) : ℝ) • Johnson.disjOp j j z := by
    ext S; rw [Johnson.disjOp_comp_inclOpAdj_eq hjk z S, ← Johnson.disjOp_apply]; rfl
  rw [h0, map_zero, hdisj_self, smul_smul] at hstep
  have hpos : (0 : ℝ) < ((Fintype.card V - j - j).choose (k - j) : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega)
  exact (smul_eq_zero.mp hstep.symm).resolve_left
    (mul_ne_zero hpos.ne' (pow_ne_zero j (by norm_num)))

/-- When `2 * k ≤ Fintype.card V` and `ℓ ≤ k`, `Johnson.inclOpAdj ℓ k` is injective. -/
theorem injective_inclOpAdj_of_two_mul_le {k ℓ : ℕ} (h2k : 2 * k ≤ Fintype.card V)
    (hℓk : ℓ ≤ k) : Function.Injective (Johnson.inclOpAdj (α := V) ℓ k) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro y hy; rw [LinearMap.mem_ker] at hy
  obtain ⟨f, hf, hfy⟩ := Johnson.exists_decomp_space ℓ y
  have hg_mem : ∀ j ≤ ℓ, Johnson.inclOpAdj ℓ k (f j) ∈ Johnson.harmonicSubspace V k j := by
    intro j hjℓ; cases j with
    | zero =>
      rcases hf 0 (Nat.zero_le ℓ) with ⟨z, hz⟩
      rw [← hz, Johnson.inclOpAdj_comp_inclOpAdj (Nat.zero_le ℓ)]
      exact Submodule.smul_mem _ _ ⟨z, rfl⟩
    | succ m =>
      obtain ⟨z, hz_ker, hzf⟩ :=
        Johnson.mem_harmonicSubspace_succ_exists_ker (Nat.succ_pos m) (hf (m + 1) hjℓ)
      rw [hzf, Johnson.inclOpAdj_comp_inclOpAdj hjℓ]
      exact Submodule.smul_mem _ _
        (Johnson.inclOpAdj_mem_harmonicSubspace_of_ker (Nat.succ_pos m) hz_ker)
  have hg_sum : (0 : Johnson.Space V k) =
      ∑ j ∈ Finset.range (ℓ + 1), Johnson.inclOpAdj ℓ k (f j) := by rw [← map_sum, ← hfy, hy]
  have hnorm := Johnson.norm_sq_eq_sum_of_decomp hℓk hg_mem hg_sum
  simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at hnorm
  have hfj_zero : ∀ j ∈ Finset.range (ℓ + 1), f j = 0 := fun j hj ↦ by
    have hjℓ : j ≤ ℓ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hj0 : ‖Johnson.inclOpAdj ℓ k (f j)‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp hnorm.symm j hj
    have hWT_fj : Johnson.inclOpAdj ℓ k (f j) = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hj0)
    have hpos : (0 : ℝ) < ((k - j).choose (ℓ - j) : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    cases j with
    | zero =>
      rcases hf 0 (Nat.zero_le ℓ) with ⟨z, hz⟩
      rw [← hz, Johnson.inclOpAdj_comp_inclOpAdj (Nat.zero_le ℓ)] at hWT_fj
      have hz0 := eq_zero_of_inclOpAdj_eq_zero_of_ker h2k (Nat.zero_le k) (fun _ hm ↦ by omega)
        ((smul_eq_zero.mp hWT_fj).resolve_left hpos.ne')
      rw [← hz, hz0, map_zero]
    | succ m =>
      obtain ⟨z, hz_ker, hzf⟩ :=
        Johnson.mem_harmonicSubspace_succ_exists_ker (Nat.succ_pos m) (hf (m + 1) hjℓ)
      rw [hzf, Johnson.inclOpAdj_comp_inclOpAdj hjℓ] at hWT_fj
      have hz0 := eq_zero_of_inclOpAdj_eq_zero_of_ker h2k (by omega)
        (fun _ hr ↦ Johnson.ker_inclOp_mono (by omega) (by omega) hz_ker)
        ((smul_eq_zero.mp hWT_fj).resolve_left hpos.ne')
      rw [hzf, hz0, map_zero]
  rw [hfy, Finset.sum_eq_zero hfj_zero]

/-- Dimension `finrank ℝ (Johnson.inclSubspace V k ℓ) = C(|V|, ℓ)` (`2 * k ≤ |V|`, `ℓ ≤ k`). -/
theorem finrank_inclSubspace_eq_choose {k ℓ : ℕ} (h2k : 2 * k ≤ Fintype.card V) (hℓk : ℓ ≤ k) :
    Module.finrank ℝ (Johnson.inclSubspace V k ℓ) = (Fintype.card V).choose ℓ := by
  rw [Johnson.inclSubspace_def,
    LinearMap.finrank_range_of_inj (injective_inclOpAdj_of_two_mul_le h2k hℓk),
    finrank_euclideanSpace, Johnson.card_slice]

/-- Dimension of `Johnson.harmonicSubspace V k ℓ` equals `johnsonMultiplicity |V| ℓ` (`2 * k ≤ |V|`,
`ℓ ≤ k`). -/
theorem finrank_harmonicSubspace_eq_johnsonMultiplicity {k ℓ : ℕ}
    (h2k : 2 * k ≤ Fintype.card V) (hℓk : ℓ ≤ k) :
    Module.finrank ℝ (Johnson.harmonicSubspace V k ℓ) = johnsonMultiplicity (Fintype.card V) ℓ := by
  cases ℓ with
  | zero =>
    rw [Johnson.harmonicSubspace_zero, finrank_inclSubspace_eq_choose h2k (Nat.zero_le k),
      Nat.choose_zero_right, johnsonMultiplicity_zero]
  | succ m =>
    have hinf : Johnson.inclSubspace V k m ⊓ Johnson.harmonicSubspace V k (m + 1) = ⊥ := by
      rw [Johnson.harmonicSubspace_succ]
      exact eq_bot_iff.mpr
        ((inf_le_inf_left _ inf_le_right).trans_eq (Submodule.inf_orthogonal_eq_bot _))
    have hsup : Johnson.inclSubspace V k m ⊔ Johnson.harmonicSubspace V k (m + 1) =
        Johnson.inclSubspace V k (m + 1) := by
      refine le_antisymm (sup_le (Johnson.inclSubspace_mono (Nat.le_succ m) hℓk)
        (Johnson.harmonicSubspace_le_inclSubspace k (m + 1))) fun v hv ↦ ?_
      let v₁ : Johnson.Space V k := (Johnson.inclSubspace V k m).starProjection v
      have hv₁ : v₁ ∈ Johnson.inclSubspace V k m := Submodule.starProjection_apply_mem _ v
      have hv₂ : v - v₁ ∈ Johnson.harmonicSubspace V k (m + 1) := by
        rw [Johnson.harmonicSubspace_succ]
        exact ⟨Submodule.sub_mem _ hv (Johnson.inclSubspace_mono (Nat.le_succ m) hℓk hv₁),
          Submodule.sub_starProjection_mem_orthogonal v⟩
      rw [show v = v₁ + (v - v₁) by abel]; exact Submodule.add_mem_sup hv₁ hv₂
    have hdim := Submodule.finrank_sup_add_finrank_inf_eq
      (Johnson.inclSubspace V k m) (Johnson.harmonicSubspace V k (m + 1))
    rw [hsup, hinf, finrank_bot, add_zero, finrank_inclSubspace_eq_choose h2k hℓk,
      finrank_inclSubspace_eq_choose h2k (by omega)] at hdim
    rw [johnsonMultiplicity_succ]; omega

/-- Strict positivity of `finrank ℝ (Johnson.harmonicSubspace V k ℓ)` (`2 * k ≤ |V|`, `ℓ ≤ k`). -/
theorem finrank_harmonicSubspace_pos {k ℓ : ℕ} (h2k : 2 * k ≤ Fintype.card V) (hℓk : ℓ ≤ k) :
    0 < Module.finrank ℝ (Johnson.harmonicSubspace V k ℓ) :=
  finrank_harmonicSubspace_eq_johnsonMultiplicity h2k hℓk ▸ johnsonMultiplicity_pos (by omega)

/-- Geometric multiplicity of `johnsonEigenvalue |V| k ℓ` (`2 * k ≤ Fintype.card V`, `ℓ ≤ k`). -/
theorem finrank_adjEuclideanEigenspace_johnsonGraph_eq {k ℓ : ℕ}
    (h2k : 2 * k ≤ Fintype.card V) (hℓk : ℓ ≤ k) :
    Module.finrank ℝ
        ((johnsonGraph V k).adjEuclideanEigenspace (johnsonEigenvalue (Fintype.card V) k ℓ)) =
      johnsonMultiplicity (Fintype.card V) ℓ := by
  rw [adjEuclideanEigenspace_johnsonGraph_eq_harmonicSubspace h2k hℓk,
    finrank_harmonicSubspace_eq_johnsonMultiplicity h2k hℓk]

/-- Positivity of geometric multiplicity of `johnsonEigenvalue |V| k ℓ` (`2 * k ≤ |V|`, `ℓ ≤ k`). -/
theorem finrank_adjEuclideanEigenspace_johnsonGraph_pos {k ℓ : ℕ}
    (h2k : 2 * k ≤ Fintype.card V) (hℓk : ℓ ≤ k) :
    0 < Module.finrank ℝ
      ((johnsonGraph V k).adjEuclideanEigenspace (johnsonEigenvalue (Fintype.card V) k ℓ)) :=
  finrank_adjEuclideanEigenspace_johnsonGraph_eq h2k hℓk ▸ johnsonMultiplicity_pos (by omega)

/-- Algebraic multiplicity of `johnsonEigenvalue |V| k ℓ` (`2 * k ≤ Fintype.card V`, `ℓ ≤ k`). -/
theorem count_adjSpectrum_johnsonGraph_eq {k ℓ : ℕ}
    (h2k : 2 * k ≤ Fintype.card V) (hℓk : ℓ ≤ k) :
    (johnsonGraph V k).adjSpectrum.count (johnsonEigenvalue (Fintype.card V) k ℓ) =
      johnsonMultiplicity (Fintype.card V) ℓ := by
  rw [← (johnsonGraph V k).finrank_adjEuclideanEigenspace_eq_count_adjSpectrum,
    finrank_adjEuclideanEigenspace_johnsonGraph_eq h2k hℓk]

/-- Positivity of algebraic multiplicity of `johnsonEigenvalue |V| k ℓ` (`2 * k ≤ |V|`, `ℓ ≤ k`). -/
theorem count_adjSpectrum_johnsonGraph_pos {k ℓ : ℕ}
    (h2k : 2 * k ≤ Fintype.card V) (hℓk : ℓ ≤ k) :
    0 < (johnsonGraph V k).adjSpectrum.count (johnsonEigenvalue (Fintype.card V) k ℓ) :=
  count_adjSpectrum_johnsonGraph_eq h2k hℓk ▸ johnsonMultiplicity_pos (by omega)

/-- Root count of `johnsonEigenvalue |V| k ℓ` in `charpoly` (`2 * k ≤ |V|`, `ℓ ≤ k`). -/
theorem count_roots_charpoly_johnsonGraph_eq {k ℓ : ℕ}
    (h2k : 2 * k ≤ Fintype.card V) (hℓk : ℓ ≤ k) :
    (((johnsonGraph V k).adjMatrix ℝ).charpoly).roots.count
        (johnsonEigenvalue (Fintype.card V) k ℓ) =
      johnsonMultiplicity (Fintype.card V) ℓ := by
  rw [← (johnsonGraph V k).finrank_adjEuclideanEigenspace_eq_count_roots,
    finrank_adjEuclideanEigenspace_johnsonGraph_eq h2k hℓk]

/-- When `2 * k ≤ Fintype.card V`, `(johnsonGraph V k).adjEuclideanEigenspace θ` is nontrivial iff
`θ = johnsonEigenvalue (Fintype.card V) k ℓ` for some `ℓ ≤ k`. -/
theorem adjEuclideanEigenspace_johnsonGraph_ne_bot_iff {k : ℕ} (h2k : 2 * k ≤ Fintype.card V)
    (θ : ℝ) :
    (johnsonGraph V k).adjEuclideanEigenspace θ ≠ ⊥ ↔
      ∃ ℓ ≤ k, θ = johnsonEigenvalue (Fintype.card V) k ℓ := by
  refine ⟨fun hne ↦ ?_, fun ⟨ℓ, hℓk, hθ⟩ hbot ↦ ?_⟩
  · by_contra hnot; push Not at hnot; refine hne (eq_bot_iff.mpr fun v hv ↦ ?_)
    rw [Submodule.mem_bot, ← Johnson.sum_harmonicProj_eq k v]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hsmul := smul_harmonicProj_eq_zero_of_mem_adjEuclideanEigenspace h2k hv hjk
    exact (smul_eq_zero.mp hsmul).resolve_left (sub_ne_zero.mpr (hnot j hjk).symm)
  · have hpos := hθ ▸ finrank_adjEuclideanEigenspace_johnsonGraph_pos h2k hℓk
    rw [hbot, finrank_bot] at hpos; exact lt_irrefl 0 hpos

/-- Characterization of `(johnsonGraph V k).adjSpectrum` when `2 * k ≤ Fintype.card V`. -/
theorem mem_adjSpectrum_johnsonGraph_iff {k : ℕ} (h2k : 2 * k ≤ Fintype.card V) (θ : ℝ) :
    θ ∈ (johnsonGraph V k).adjSpectrum ↔
      ∃ ℓ ≤ k, θ = johnsonEigenvalue (Fintype.card V) k ℓ := by
  rw [← Multiset.count_pos,
    ← (johnsonGraph V k).finrank_adjEuclideanEigenspace_eq_count_adjSpectrum,
    ← adjEuclideanEigenspace_johnsonGraph_ne_bot_iff h2k]
  exact ⟨fun hpos hbot ↦ by rw [hbot, finrank_bot] at hpos; exact lt_irrefl 0 hpos,
    fun hne ↦ Nat.pos_of_ne_zero fun h0 ↦ hne (Submodule.finrank_eq_zero.mp h0)⟩

end HarmonicSpectrum

/-! ### 4. Vertex-Transitivity and Exact Spectral-Projection Diagonal -/

/-- Vertex-transitivity of `johnsonGraph V k` via `Equiv.Perm V`. -/
theorem exists_perm_johnsonGraphIso_apply {V : Type*} [Finite V] [DecidableEq V] {k : ℕ}
    (S T : {s : Finset V // s.card = k}) : ∃ σ : Equiv.Perm V, johnsonGraphIso σ k S = T := by
  have : Fintype V := Fintype.ofFinite V
  have hcard₁ : Fintype.card {x : V // x ∈ S.val} = Fintype.card {x : V // x ∈ T.val} := by
    rw [Fintype.card_coe, Fintype.card_coe, S.property, T.property]
  have hcard₂ : Fintype.card {x : V // x ∉ S.val} = Fintype.card {x : V // x ∉ T.val} := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl]
    exact congrArg (Fintype.card V - ·) hcard₁
  let e₁ : {x : V // x ∈ S.val} ≃ {x : V // x ∈ T.val} := Fintype.equivOfCardEq hcard₁
  let e₂ : {x : V // x ∉ S.val} ≃ {x : V // x ∉ T.val} := Fintype.equivOfCardEq hcard₂
  let σ : Equiv.Perm V := (Equiv.sumCompl (· ∈ S.val)).symm.trans
    ((Equiv.sumCongr e₁ e₂).trans (Equiv.sumCompl (· ∈ T.val)))
  refine ⟨σ, Subtype.ext ?_⟩
  rw [johnsonGraphIso_apply_val]; ext y; simp only [mem_map, Equiv.coe_toEmbedding]
  refine ⟨fun ⟨x, hx, hxy⟩ ↦ ?_, fun hy ↦ ?_⟩
  · subst hxy
    have hσ : σ x = (e₁ ⟨x, hx⟩).val := by simp [σ, Equiv.sumCompl_symm_apply_of_pos hx]
    exact hσ ▸ (e₁ ⟨x, hx⟩).property
  · let x := e₁.symm ⟨y, hy⟩; refine ⟨x.val, x.property, ?_⟩
    have hσ : σ x.val = (e₁ ⟨x.val, x.property⟩).val := by
        simp [σ, Equiv.sumCompl_symm_apply_of_pos x.property]
    rw [hσ, Subtype.eta, e₁.apply_symm_apply]

section SpectralProjectionDiagonal

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Squared Euclidean norm of `E_ℓ e_w` equals `(E_ℓ)_{w, w}`. -/
theorem norm_sq_spectralProj_johnsonGraph_single (k ℓ : ℕ) (w : {s : Finset V // s.card = k}) :
    ‖WithLp.toLp 2 ((johnsonGraph V k).spectralProj
        (johnsonEigenvalue (Fintype.card V) k ℓ) *ᵥ Pi.single w 1)‖ ^ 2 =
      (johnsonGraph V k).spectralProj (johnsonEigenvalue (Fintype.card V) k ℓ) w w := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply,
    (johnsonGraph V k).spectralProj_diag_eq_dotProduct]; rfl

/-- When `2 * k ≤ Fintype.card V` and `ℓ ≤ k`, `(E_ℓ)_{w, w} = m_ℓ(|V|) / C(|V|, k)`. -/
theorem spectralProj_johnsonGraph_diag_eq_div {k ℓ : ℕ} (h2k : 2 * k ≤ Fintype.card V)
    (hℓk : ℓ ≤ k) (w : {s : Finset V // s.card = k}) :
    (johnsonGraph V k).spectralProj (johnsonEigenvalue (Fintype.card V) k ℓ) w w =
      (johnsonMultiplicity (Fintype.card V) ℓ : ℝ) / ((Fintype.card V).choose k : ℝ) := by
  set θ := johnsonEigenvalue (Fintype.card V) k ℓ
  have hconst : ∀ u : {s : Finset V // s.card = k},
      (johnsonGraph V k).spectralProj θ u u = (johnsonGraph V k).spectralProj θ w w := fun u ↦ by
    obtain ⟨σ, rfl⟩ := exists_perm_johnsonGraphIso_apply w u
    exact (johnsonGraphIso σ k).spectralProj_apply θ w w
  have htr := (johnsonGraph V k).trace_spectralProj_eq_finrank θ
  rw [finrank_adjEuclideanEigenspace_johnsonGraph_eq h2k hℓk, Matrix.trace] at htr
  simp only [Matrix.diag_apply, hconst, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    card_finset_card_eq] at htr
  have hpos : (0 : ℝ) < ((Fintype.card V).choose k : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega)
  rw [eq_div_iff hpos.ne', mul_comm, htr]

/-- Closed-form factorial formula (real-cast numerator) for `(E_ℓ)_{w, w}` (`2 * k ≤ |V|`, `ℓ ≤ k`).
-/
theorem spectralProj_johnsonGraph_diag_eq_factorial_real {k ℓ : ℕ}
    (h2k : 2 * k ≤ Fintype.card V) (hℓk : ℓ ≤ k) (w : {s : Finset V // s.card = k}) :
    (johnsonGraph V k).spectralProj (johnsonEigenvalue (Fintype.card V) k ℓ) w w =
      ((k.factorial : ℝ) * ((Fintype.card V - k).factorial : ℝ) *
          ((Fintype.card V : ℝ) - 2 * (ℓ : ℝ) + 1)) /
        ((ℓ.factorial : ℝ) * ((Fintype.card V - ℓ + 1).factorial : ℝ)) := by
  rw [spectralProj_johnsonGraph_diag_eq_div h2k hℓk w,
    johnsonMultiplicity_cast_eq_div (by omega : 2 * ℓ ≤ Fintype.card V),
    Johnson.choose_cast_eq_div (by omega : k ≤ Fintype.card V)]
  have hn : ((Fintype.card V).factorial : ℝ) ≠ 0 := by positivity
  have hk : (k.factorial : ℝ) ≠ 0 := by positivity
  have hnk : ((Fintype.card V - k).factorial : ℝ) ≠ 0 := by positivity
  have hℓ : (ℓ.factorial : ℝ) ≠ 0 := by positivity
  have hnℓ : ((Fintype.card V - ℓ + 1).factorial : ℝ) ≠ 0 := by positivity
  field_simp [hn, hk, hnk, hℓ, hnℓ]

/-- Closed-form factorial formula (`ℕ`-cast numerator) for `(E_ℓ)_{w, w}` (`2 * k ≤ |V|`, `ℓ ≤ k`).
-/
theorem spectralProj_johnsonGraph_diag_eq_factorial {k ℓ : ℕ}
    (h2k : 2 * k ≤ Fintype.card V) (hℓk : ℓ ≤ k) (w : {s : Finset V // s.card = k}) :
    (johnsonGraph V k).spectralProj (johnsonEigenvalue (Fintype.card V) k ℓ) w w =
      ((k.factorial : ℝ) * ((Fintype.card V - k).factorial : ℝ) *
          ((Fintype.card V - 2 * ℓ + 1 : ℕ) : ℝ)) /
        ((ℓ.factorial : ℝ) * ((Fintype.card V - ℓ + 1).factorial : ℝ)) := by
  rw [spectralProj_johnsonGraph_diag_eq_factorial_real h2k hℓk w, Nat.cast_add, Nat.cast_one,
    Nat.cast_sub (by omega : 2 * ℓ ≤ Fintype.card V), Nat.cast_mul, Nat.cast_ofNat]

/-- Strict positivity of `(E_ℓ)_{w, w}` when `2 * k ≤ Fintype.card V` and `ℓ ≤ k`. -/
theorem spectralProj_johnsonGraph_diag_pos {k ℓ : ℕ} (h2k : 2 * k ≤ Fintype.card V)
    (hℓk : ℓ ≤ k) (w : {s : Finset V // s.card = k}) :
    0 < (johnsonGraph V k).spectralProj (johnsonEigenvalue (Fintype.card V) k ℓ) w w :=
  spectralProj_johnsonGraph_diag_eq_div h2k hℓk w ▸
    div_pos (Nat.cast_pos.mpr (johnsonMultiplicity_pos (by omega)))
      (Nat.cast_pos.mpr (Nat.choose_pos (by omega)))

/-- At level `ℓ = 0`, every entry `(E_0)_{u, v}` equals `((Fintype.card V).choose k)⁻¹`. -/
theorem spectralProj_johnsonGraph_zero_apply {k : ℕ} (u v : {s : Finset V // s.card = k}) :
    (johnsonGraph V k).spectralProj (johnsonEigenvalue (Fintype.card V) k 0) u v =
      (((Fintype.card V).choose k : ℝ))⁻¹ := by
  have hconn := connected_johnsonGraph_aux (show k ≤
      Fintype.card V from u.property ▸ u.val.card_le_univ)
  let ones : {s : Finset V // s.card = k} → ℝ := fun _ ↦ 1
  have hones_ne : ones ≠ 0 := fun h0 ↦ one_ne_zero (congrFun h0 u)
  have hones_eig : (johnsonGraph V k).adjMatrix ℝ *ᵥ ones =
      johnsonEigenvalue (Fintype.card V) k 0 • ones := by
    ext x; rw [Matrix.mulVec, dotProduct]
    simp only [ones, mul_one, adjMatrix_apply, Finset.sum_boole, Pi.smul_apply, smul_eq_mul,
      johnsonEigenvalue_zero]
    have hdeg : #(Finset.univ.filter fun y ↦ (johnsonGraph V k).Adj x y) =
        k * (Fintype.card V - k) := by
      simpa [← (johnsonGraph V k).card_neighborFinset_eq_degree, neighborFinset_def] using
        isRegularOfDegree_johnsonGraph (V := V) k x
    rw [hdeg, Nat.cast_mul]
  have hfin : Module.finrank ℝ
      ((johnsonGraph V k).adjEuclideanEigenspace (johnsonEigenvalue (Fintype.card V) k 0)) = 1 := by
    let d : ℕ := k * (Fintype.card V - k)
    have hdeg_cast : johnsonEigenvalue (Fintype.card V) k 0 = (d : ℝ) := by
      rw [johnsonEigenvalue_zero, Nat.cast_mul]
    rw [hdeg_cast, finrank_adjEuclideanEigenspace_eq_count_adjSpectrum, adjSpectrum_def,
      Multiset.count_map]
    have hcard :
        (Multiset.filter (fun i ↦ (d : ℝ) = (johnsonGraph V k).adjEigenvalues i)
            Finset.univ.val).card =
          (Finset.univ.filter fun i ↦ (johnsonGraph V k).adjEigenvalues i = (d : ℝ)).card := by
      change (Finset.univ.filter fun i ↦ (d : ℝ) = (johnsonGraph V k).adjEigenvalues i).card = _
      congr 1; ext i; simp [eq_comm]
    rw [hcard, (johnsonGraph V k).card_adjEigenvalues_eq_degree (isRegularOfDegree_johnsonGraph k),
      Nat.card_eq_one_iff_unique]
    refine ⟨⟨fun c₁ c₂ ↦ ?_⟩, ⟨(johnsonGraph V k).connectedComponentMk u⟩⟩
    exact c₁.ind fun x ↦ c₂.ind fun y ↦ SimpleGraph.ConnectedComponent.eq.mpr (hconn x y)
  rw [(johnsonGraph V k).spectralProj_apply_of_finrank_eq_one hfin hones_ne hones_eig u v]
  have hdot : ones ⬝ᵥ ones = ((Fintype.card V).choose k : ℝ) := by
    simp only [ones, dotProduct, mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      card_finset_card_eq]
  rw [hdot]; simp [ones, one_div]

end SpectralProjectionDiagonal

/-! ### 5. Concrete Spectral and Boundary Witnesses -/

section ConcreteWitnesses

/-- Principal eigenvalue `λ_0(4, 2) = 4` of `johnsonGraph (Fin 4) 2`. -/
theorem johnsonEigenvalue_four_two_zero : johnsonEigenvalue 4 2 0 = 4 := by
  norm_num [johnsonEigenvalue_def]

/-- Middle eigenvalue `λ_1(4, 2) = 0` of `johnsonGraph (Fin 4) 2`. -/
theorem johnsonEigenvalue_four_two_one : johnsonEigenvalue 4 2 1 = 0 := by
  norm_num [johnsonEigenvalue_def]

/-- Smallest eigenvalue `λ_2(4, 2) = -2` of `johnsonGraph (Fin 4) 2`. -/
theorem johnsonEigenvalue_four_two_two : johnsonEigenvalue 4 2 2 = -2 := by
  norm_num [johnsonEigenvalue_def]

/-- Exact multiplicities `(1, 3, 2)` of `(4, 0, -2)` on `johnsonGraph (Fin 4) 2`. -/
theorem count_adjSpectrum_johnsonGraph_fin_four_two :
    (johnsonGraph (Fin 4) 2).adjSpectrum.count 4 = 1 ∧
      (johnsonGraph (Fin 4) 2).adjSpectrum.count 0 = 3 ∧
      (johnsonGraph (Fin 4) 2).adjSpectrum.count (-2) = 2 := by
  have h (ℓ : ℕ) (hℓ : ℓ ≤ 2) :=
    count_adjSpectrum_johnsonGraph_eq (V := Fin 4) (k := 2) (by simp) hℓ
  have h0 := h 0 (by decide); have h1 := h 1 (by decide); have h2 := h 2 (by decide)
  rw [Fintype.card_fin, johnsonEigenvalue_four_two_zero] at h0
  rw [Fintype.card_fin, johnsonEigenvalue_four_two_one] at h1
  rw [Fintype.card_fin, johnsonEigenvalue_four_two_two] at h2
  exact ⟨h0.trans (by decide), h1.trans (by decide), h2.trans (by decide)⟩

/-- Exact spectrum set `{4, 0, -2}` of `johnsonGraph (Fin 4) 2`. -/
theorem mem_adjSpectrum_johnsonGraph_fin_four_two_iff (θ : ℝ) :
    θ ∈ (johnsonGraph (Fin 4) 2).adjSpectrum ↔ θ = 4 ∨ θ = 0 ∨ θ = -2 := by
  rw [mem_adjSpectrum_johnsonGraph_iff (by simp), Fintype.card_fin]
  refine ⟨fun ⟨ℓ, hℓ, hθ⟩ ↦ ?_, ?_⟩
  · subst hθ; interval_cases ℓ
    · exact Or.inl johnsonEigenvalue_four_two_zero
    · exact Or.inr (Or.inl johnsonEigenvalue_four_two_one)
    · exact Or.inr (Or.inr johnsonEigenvalue_four_two_two)
  · rintro (rfl | rfl | rfl)
    · exact ⟨0, by decide, johnsonEigenvalue_four_two_zero.symm⟩
    · exact ⟨1, by decide, johnsonEigenvalue_four_two_one.symm⟩
    · exact ⟨2, by decide, johnsonEigenvalue_four_two_two.symm⟩

/-- Exact diagonal spectral-projection weights `(1/6, 1/2, 1/3)` on `johnsonGraph (Fin 4) 2`. -/
theorem spectralProj_johnsonGraph_fin_four_two_diag (w : {s : Finset (Fin 4) // s.card = 2}) :
    (johnsonGraph (Fin 4) 2).spectralProj 4 w w = 1 / 6 ∧
      (johnsonGraph (Fin 4) 2).spectralProj 0 w w = 1 / 2 ∧
      (johnsonGraph (Fin 4) 2).spectralProj (-2) w w = 1 / 3 := by
  have h (ℓ : ℕ) (hℓ : ℓ ≤ 2) :=
    spectralProj_johnsonGraph_diag_eq_div (V := Fin 4) (k := 2) (by simp) hℓ w
  have h0 := h 0 (by decide); have h1 := h 1 (by decide); have h2 := h 2 (by decide)
  have hc2 : Nat.choose 4 2 = 6 := by decide
  have hc1 : Nat.choose 4 1 = 4 := by decide
  have hc0 : Nat.choose 4 0 = 1 := by decide
  rw [Fintype.card_fin, johnsonEigenvalue_four_two_zero] at h0
  rw [Fintype.card_fin, johnsonEigenvalue_four_two_one] at h1
  rw [Fintype.card_fin, johnsonEigenvalue_four_two_two] at h2
  refine ⟨h0.trans ?_, h1.trans ?_, h2.trans ?_⟩ <;>
    norm_num [johnsonMultiplicity_def, hc2, hc1, hc0]

/-- Sharpness of `2 * k ≤ Fintype.card V` in `finrank_harmonicSubspace_pos`: on `Fin 3` with
`k = 2`, `Johnson.harmonicSubspace (Fin 3) 2 2` is zero-dimensional. -/
theorem finrank_harmonicSubspace_fin_three_two_two :
    Module.finrank ℝ (Johnson.harmonicSubspace (Fin 3) 2 2) = 0 := by
  have htop : Johnson.inclSubspace (Fin 3) 2 1 = ⊤ := eq_top_iff.mpr fun v _ ↦ by
    rw [Johnson.mem_inclSubspace_one_iff]
    let s01 : Johnson.Slice (Fin 3) 2 := ⟨{0, 1}, by decide⟩
    let s02 : Johnson.Slice (Fin 3) 2 := ⟨{0, 2}, by decide⟩
    let s12 : Johnson.Slice (Fin 3) 2 := ⟨{1, 2}, by decide⟩
    let c : Fin 3 → ℝ := fun
      | 0 => (v s01 + v s02 - v s12) / 2 | 1 => (v s01 + v s12 - v s02) / 2
      | 2 => (v s02 + v s12 - v s01) / 2
    refine ⟨c, fun A ↦ ?_⟩
    obtain ⟨x, hx⟩ := card_eq_one.mp (show #(Finset.univ \ A.val) = 1 by
      rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, A.property])
    have hA_eq : A.val = Finset.univ \ {x} := by
        rw [← hx, Finset.sdiff_sdiff_eq_self (subset_univ _)]
    fin_cases x
    · obtain rfl : A = s12 := Subtype.ext (by ext y; fin_cases y <;> simp [hA_eq, s12])
      change v s12 = ∑ y ∈ ({1, 2} : Finset (Fin 3)), c y; rw [sum_pair (by decide)]; ring
    · obtain rfl : A = s02 := Subtype.ext (by ext y; fin_cases y <;> simp [hA_eq, s02])
      change v s02 = ∑ y ∈ ({0, 2} : Finset (Fin 3)), c y; rw [sum_pair (by decide)]; ring
    · obtain rfl : A = s01 := Subtype.ext (by ext y; fin_cases y <;> simp [hA_eq, s01])
      change v s01 = ∑ y ∈ ({0, 1} : Finset (Fin 3)), c y; rw [sum_pair (by decide)]; ring
  have hbot : Johnson.harmonicSubspace (Fin 3) 2 2 = ⊥ := by
    rw [Johnson.harmonicSubspace_succ, htop, Submodule.top_orthogonal_eq_bot, inf_bot_eq]
  rw [hbot, finrank_bot]

/-- Boundary multiplicity witness: `johnsonMultiplicity 3 2 = 0`. -/
theorem johnsonMultiplicity_three_two : johnsonMultiplicity 3 2 = 0 := by decide

/-- Truncation boundary witness for `johnsonEigenvalue_zero_sub` at `(n, k, ℓ) = (4, 3, 2)`. -/
theorem johnsonEigenvalue_zero_sub_counterexample :
    johnsonEigenvalue 4 3 0 - johnsonEigenvalue 4 3 2 = 5 ∧
      (2 : ℝ) * ((4 : ℝ) - (2 : ℝ) + 1) = 6 := by norm_num [johnsonEigenvalue_def]

/-- Truncation boundary witness for `sum_johnsonMultiplicity` at `(n, k) = (2, 2)`. -/
theorem sum_johnsonMultiplicity_counterexample :
    ∑ ℓ ∈ Finset.range 3, johnsonMultiplicity 2 ℓ = 2 ∧ Nat.choose 2 2 = 1 := by decide

end ConcreteWitnesses

end SimpleGraph
