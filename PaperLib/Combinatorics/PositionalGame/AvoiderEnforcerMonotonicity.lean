module

public import PaperLib.Combinatorics.PositionalGame.AvoiderEnforcer

import Mathlib.Logic.Equiv.Basic

/-!
# Monotonicity and Precedence Restriction for Subset Avoider–Enforcer Games

Hypergraph dominance monotonicity, one-step vertex dominance preferences, and strategy-restriction
equivalence for precedence-restricted alternating Subset Avoider–Enforcer games on a finite board.

## Main declarations

- `Combinatorics.SubsetGameDominates`, `Combinatorics.subsetGameDominates_def`,
  `Combinatorics.subsetGameDominates_iff`,
  `Combinatorics.subsetAvoiderLoses_of_subsetGameDominates`,
  `Combinatorics.avoiderWinsFrom_of_subsetGameDominates`,
  `Combinatorics.avoiderWins_of_subsetGameDominates`
- `Combinatorics.vertexLosingPairs`, `Combinatorics.vertexLosingPairs_def`,
  `Combinatorics.mem_vertexLosingPairs_iff`, `Combinatorics.SubsetVertexDominates`,
  `Combinatorics.subsetVertexDominates_def`, `Combinatorics.subsetVertexDominates_iff`,
  `Combinatorics.subsetVertexDominates_inducedSubsetFamilyRaw`,
  `Combinatorics.avoiderWinsFrom_of_subsetVertexDominates`,
  `Combinatorics.enforcerWinsFrom_of_subsetVertexDominates`
- `Combinatorics.legalMoves`, `Combinatorics.legalMoves_def`, `Combinatorics.mem_legalMoves_iff`,
  `Combinatorics.legalMoves_subset`, `Combinatorics.nonempty_legalMoves_of_nonempty`,
  `Combinatorics.RestrictedAvoiderWinsFrom`, `Combinatorics.RestrictedEnforcerWinsFrom`,
  `Combinatorics.RestrictedAvoiderWins`, `Combinatorics.RestrictedEnforcerWins`,
  `Combinatorics.restrictedAvoiderWins_def`, `Combinatorics.restrictedEnforcerWins_def`,
  `Combinatorics.restrictedAvoiderWinsFrom_terminal_iff`,
  `Combinatorics.restrictedAvoiderWinsFrom_true_iff`,
  `Combinatorics.restrictedAvoiderWinsFrom_false_iff`,
  `Combinatorics.restrictedEnforcerWinsFrom_terminal_iff`,
  `Combinatorics.restrictedEnforcerWinsFrom_true_iff`,
  `Combinatorics.restrictedEnforcerWinsFrom_false_iff`,
  `Combinatorics.restrictedEnforcerWinsFrom_iff_not_restrictedAvoiderWinsFrom`,
  `Combinatorics.restrictedAvoiderWinsFrom_iff_not_restrictedEnforcerWinsFrom`,
  `Combinatorics.restrictedAvoiderWinsFrom_iff_avoiderWinsFrom`,
  `Combinatorics.restrictedAvoiderWins_iff_avoiderWins`
- `Combinatorics.exists_not_avoiderWins_of_reversed_subsetGameDominates`,
  `Combinatorics.exists_not_avoiderWins_of_reversed_subsetVertexDominates`

## References

* Tillmann Miltzow, Miloš Stojaković, *Avoider-Enforcer Game is NP-hard*, arXiv:2208.06687
  (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Combinatorics

/-! ### Hypergraph Dominance Monotonicity -/

section HypergraphDominance

/-- Hypergraph dominance between Subset Avoider–Enforcer families: every `(F, k) ∈ ℱ` has a
partner `(G, l) ∈ 𝒢` with `F ⊆ G` and `l ≤ k`. -/
def SubsetGameDominates {X : Type*} (ℱ 𝒢 : Finset (Finset X × ℕ)) : Prop :=
  ∀ p ∈ ℱ, ∃ q ∈ 𝒢, p.1 ⊆ q.1 ∧ q.2 ≤ p.2

/-- Definitional unfolding of `Combinatorics.SubsetGameDominates`. -/
lemma subsetGameDominates_def {X : Type*} (ℱ 𝒢 : Finset (Finset X × ℕ)) :
    SubsetGameDominates ℱ 𝒢 ↔ ∀ p ∈ ℱ, ∃ q ∈ 𝒢, p.1 ⊆ q.1 ∧ q.2 ≤ p.2 := Iff.rfl

/-- Simplification rule for `Combinatorics.SubsetGameDominates`. -/
@[simp, grind =]
lemma subsetGameDominates_iff {X : Type*} (ℱ 𝒢 : Finset (Finset X × ℕ)) :
    SubsetGameDominates ℱ 𝒢 ↔ ∀ p ∈ ℱ, ∃ q ∈ 𝒢, p.1 ⊆ q.1 ∧ q.2 ≤ p.2 := Iff.rfl

/-- If `SubsetGameDominates ℱ 𝒢`, then any stone set losing for `ℱ` is also losing for `𝒢`. -/
lemma subsetAvoiderLoses_of_subsetGameDominates {X : Type*} [DecidableEq X]
    {ℱ 𝒢 : Finset (Finset X × ℕ)} (hDom : SubsetGameDominates ℱ 𝒢) {A : Finset X} :
    SubsetAvoiderLoses ℱ A → SubsetAvoiderLoses 𝒢 A := by
  rintro ⟨p, hp, hpCard⟩; obtain ⟨q, hq, hpq, hle⟩ := hDom p hp
  exact ⟨q, hq, le_trans hle (le_trans hpCard
    (Finset.card_le_card (Finset.inter_subset_inter_left hpq)))⟩

/-- **Hypergraph Dominance Monotonicity** from `(turn, A, E)`: if `SubsetGameDominates ℱ 𝒢`, then
any Avoider winning strategy for `𝒢` is also winning for `ℱ`. -/
theorem avoiderWinsFrom_of_subsetGameDominates {X : Type*} [DecidableEq X] (B : Finset X)
    {ℱ 𝒢 : Finset (Finset X × ℕ)} (hDom : SubsetGameDominates ℱ 𝒢) (turn : Bool) (A E : Finset X) :
    AvoiderWinsFrom B (SubsetAvoiderLoses 𝒢) turn A E →
      AvoiderWinsFrom B (SubsetAvoiderLoses ℱ) turn A E :=
  AvoiderWinsFrom.anti_loses fun _ ↦ subsetAvoiderLoses_of_subsetGameDominates hDom

/-- **Hypergraph Dominance Monotonicity** from `(∅, ∅)`: if `SubsetGameDominates ℱ 𝒢`, then an
Avoider win for `𝒢` implies an Avoider win for `ℱ`. -/
theorem avoiderWins_of_subsetGameDominates {X : Type*} [DecidableEq X] (B : Finset X)
    {ℱ 𝒢 : Finset (Finset X × ℕ)} (hDom : SubsetGameDominates ℱ 𝒢) (avoiderFirst : Bool) :
    AvoiderWins B (SubsetAvoiderLoses 𝒢) avoiderFirst →
      AvoiderWins B (SubsetAvoiderLoses ℱ) avoiderFirst :=
  avoiderWinsFrom_of_subsetGameDominates B hDom avoiderFirst ∅ ∅

end HypergraphDominance

/-! ### Vertex Losing-Pair Families and One-Step Vertex Dominance -/

section VertexDominance

/-- Subfamily of pairs `(F, k) ∈ ℱ` whose ground set contains `v`. -/
def vertexLosingPairs {X : Type*} [DecidableEq X] (ℱ : Finset (Finset X × ℕ)) (v : X) :
    Finset (Finset X × ℕ) :=
  ℱ.filter fun p ↦ v ∈ p.1

/-- Definitional unfolding of `Combinatorics.vertexLosingPairs`. -/
lemma vertexLosingPairs_def {X : Type*} [DecidableEq X] (ℱ : Finset (Finset X × ℕ)) (v : X) :
    vertexLosingPairs ℱ v = ℱ.filter fun p ↦ v ∈ p.1 := rfl

/-- Membership characterization for `Combinatorics.vertexLosingPairs`. -/
@[simp, grind =]
lemma mem_vertexLosingPairs_iff {X : Type*} [DecidableEq X] (ℱ : Finset (Finset X × ℕ))
    (v : X) (p : Finset X × ℕ) : p ∈ vertexLosingPairs ℱ v ↔ p ∈ ℱ ∧ v ∈ p.1 := by
  rw [vertexLosingPairs_def, Finset.mem_filter]

/-- Vertex dominance between `a` and `b` in `ℱ`: every losing pair containing `a` has a partner
containing `b` with `F \ {a, b} ⊆ G \ {a, b}` and `l ≤ k`. -/
def SubsetVertexDominates {X : Type*} [DecidableEq X] (ℱ : Finset (Finset X × ℕ))
    (a b : X) : Prop :=
  ∀ p ∈ vertexLosingPairs ℱ a,
    ∃ q ∈ vertexLosingPairs ℱ b, p.1 \ {a, b} ⊆ q.1 \ {a, b} ∧ q.2 ≤ p.2

/-- Definitional unfolding of `Combinatorics.SubsetVertexDominates`. -/
lemma subsetVertexDominates_def {X : Type*} [DecidableEq X] (ℱ : Finset (Finset X × ℕ)) (a b : X) :
    SubsetVertexDominates ℱ a b ↔ ∀ p ∈ vertexLosingPairs ℱ a,
      ∃ q ∈ vertexLosingPairs ℱ b, p.1 \ {a, b} ⊆ q.1 \ {a, b} ∧ q.2 ≤ p.2 := Iff.rfl

/-- Simplification rule for `Combinatorics.SubsetVertexDominates`. -/
@[simp, grind =]
lemma subsetVertexDominates_iff {X : Type*} [DecidableEq X] (ℱ : Finset (Finset X × ℕ)) (a b : X) :
    SubsetVertexDominates ℱ a b ↔ ∀ p ∈ vertexLosingPairs ℱ a,
      ∃ q ∈ vertexLosingPairs ℱ b, p.1 \ {a, b} ⊆ q.1 \ {a, b} ∧ q.2 ≤ p.2 := Iff.rfl

/-- Preservation of `Combinatorics.SubsetVertexDominates` under restriction to
`inducedSubsetFamilyRaw B A E ℱ` when `b` remains unclaimed (`b ∈ B \ (A ∪ E)`). -/
lemma subsetVertexDominates_inducedSubsetFamilyRaw {X : Type*} [DecidableEq X]
    {B A E : Finset X} {ℱ : Finset (Finset X × ℕ)} {a b : X}
    (hb : b ∈ B \ (A ∪ E)) (hDom : SubsetVertexDominates ℱ a b) :
    SubsetVertexDominates (inducedSubsetFamilyRaw B A E ℱ) a b := by
  have hRawDef : inducedSubsetFamilyRaw B A E ℱ =
      ℱ.image fun p ↦ (p.1 ∩ (B \ (A ∪ E)), p.2 - (p.1 ∩ A).card) := rfl
  intro p' hp'
  rw [mem_vertexLosingPairs_iff, hRawDef, Finset.mem_image] at hp'
  obtain ⟨⟨p, hpℱ, rfl⟩, hap'⟩ := hp'
  obtain ⟨hap, haU⟩ := Finset.mem_inter.mp hap'
  have haA : a ∉ A := fun h ↦ (Finset.mem_sdiff.mp haU).2 (Finset.mem_union_left E h)
  have hbA : b ∉ A := fun h ↦ (Finset.mem_sdiff.mp hb).2 (Finset.mem_union_left E h)
  obtain ⟨q, hq, hSub, hle⟩ := hDom p ((mem_vertexLosingPairs_iff ℱ a p).mpr ⟨hpℱ, hap⟩)
  obtain ⟨hqℱ, hbq⟩ := (mem_vertexLosingPairs_iff ℱ b q).mp hq
  refine ⟨(q.1 ∩ (B \ (A ∪ E)), q.2 - (q.1 ∩ A).card), ?_, ?_, ?_⟩
  · rw [mem_vertexLosingPairs_iff, hRawDef]
    exact ⟨Finset.mem_image_of_mem _ hqℱ, Finset.mem_inter.mpr ⟨hbq, hb⟩⟩
  · intro x hx
    rw [Finset.mem_sdiff, Finset.mem_inter] at hx ⊢
    exact ⟨⟨(Finset.mem_sdiff.mp (hSub (Finset.mem_sdiff.mpr ⟨hx.1.1, hx.2⟩))).1, hx.1.2⟩, hx.2⟩
  · have hCard : (p.1 ∩ A).card ≤ (q.1 ∩ A).card := by
      refine Finset.card_le_card fun x hx ↦ ?_
      rw [Finset.mem_inter] at hx ⊢
      have hxNot : x ∉ ({a, b} : Finset X) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨ne_of_mem_of_not_mem hx.2 haA, ne_of_mem_of_not_mem hx.2 hbA⟩
      exact ⟨(Finset.mem_sdiff.mp (hSub (Finset.mem_sdiff.mpr ⟨hx.1, hxNot⟩))).1, hx.2⟩
    omega

private lemma map_swap_eq_self {X : Type*} [DecidableEq X] {S : Finset X} {a b : X}
    (ha : a ∈ S) (hb : b ∈ S) : S.map (Equiv.swap a b).toEmbedding = S := by
  ext x; rw [Finset.mem_map]
  refine ⟨fun ⟨y, hy, hEq⟩ ↦ ?_, fun hx ↦ ⟨Equiv.swap a b x, ?_, Equiv.swap_apply_self a b x⟩⟩
  · subst hEq
    rcases eq_or_ne y a with rfl | hya; · simpa using hb
    rcases eq_or_ne y b with rfl | hyb; · simpa using ha
    simpa [Equiv.swap_apply_of_ne_of_ne hya hyb] using hy
  · rcases eq_or_ne x a with rfl | hxa; · simpa using hb
    rcases eq_or_ne x b with rfl | hxb; · simpa using ha
    simpa [Equiv.swap_apply_of_ne_of_ne hxa hxb] using hx

private lemma subsetAvoiderLoses_of_map_swap {X : Type*} [DecidableEq X]
    {ℱ : Finset (Finset X × ℕ)} {a b : X} (hDom : SubsetVertexDominates ℱ a b)
    {S : Finset X} (ha : a ∉ S)
    (hLose : SubsetAvoiderLoses ℱ (S.map (Equiv.swap a b).toEmbedding)) :
    SubsetAvoiderLoses ℱ S := by
  by_cases hbS : b ∈ S
  · obtain ⟨p, hpℱ, hpCard⟩ := hLose
    by_cases hap : a ∈ p.1
    · obtain ⟨q, hq, hSub, hle⟩ := hDom p ((mem_vertexLosingPairs_iff ℱ a p).mpr ⟨hpℱ, hap⟩)
      obtain ⟨hqℱ, hbq⟩ := (mem_vertexLosingPairs_iff ℱ b q).mp hq
      refine ⟨q, hqℱ, le_trans hle (le_trans hpCard ?_)⟩
      have haMem : a ∈ S.map (Equiv.swap a b).toEmbedding ∩ p.1 :=
        Finset.mem_inter.mpr ⟨Finset.mem_map.mpr ⟨b, hbS, Equiv.swap_apply_right a b⟩, hap⟩
      have hbMem : b ∈ S ∩ q.1 := Finset.mem_inter.mpr ⟨hbS, hbq⟩
      have hEraseSub : (S.map (Equiv.swap a b).toEmbedding ∩ p.1).erase a ⊆
          (S ∩ q.1).erase b := by
        intro x hx
        obtain ⟨hxa, hxInter⟩ := Finset.mem_erase.mp hx
        obtain ⟨hxMap, hxp⟩ := Finset.mem_inter.mp hxInter
        obtain ⟨y, hyS, rfl⟩ := Finset.mem_map.mp hxMap
        have hya : y ≠ a := fun hEq ↦ ha (hEq ▸ hyS)
        have hyb : y ≠ b := fun hEq ↦ hxa (hEq ▸ Equiv.swap_apply_right a b)
        simp only [Equiv.coe_toEmbedding, Equiv.swap_apply_of_ne_of_ne hya hyb] at hxp ⊢
        exact Finset.mem_erase.mpr ⟨hyb, Finset.mem_inter.mpr ⟨hyS, (Finset.mem_sdiff.mp
          (hSub (Finset.mem_sdiff.mpr ⟨hxp, by simp [hya, hyb]⟩))).1⟩⟩
      rw [← Finset.card_erase_add_one haMem, ← Finset.card_erase_add_one hbMem]
      exact Nat.succ_le_succ (Finset.card_le_card hEraseSub)
    · refine ⟨p, hpℱ, le_trans hpCard (Finset.card_le_card fun x hx ↦ ?_)⟩
      obtain ⟨hxMap, hxp⟩ := Finset.mem_inter.mp hx
      obtain ⟨y, hyS, rfl⟩ := Finset.mem_map.mp hxMap
      have hya : y ≠ a := fun hEq ↦ ha (hEq ▸ hyS)
      have hyb : y ≠ b := by rintro rfl; exact hap (by simpa using hxp)
      simp only [Equiv.coe_toEmbedding, Equiv.swap_apply_of_ne_of_ne hya hyb] at hxp ⊢
      exact Finset.mem_inter.mpr ⟨hyS, hxp⟩
  · have hMapS : S.map (Equiv.swap a b).toEmbedding = S := by
      ext x; simp only [Finset.mem_map, Equiv.coe_toEmbedding]
      refine ⟨fun ⟨y, hyS, hEq⟩ ↦ ?_, fun hxS ↦ ⟨x, hxS, Equiv.swap_apply_of_ne_of_ne
        (ne_of_mem_of_not_mem hxS ha) (ne_of_mem_of_not_mem hxS hbS)⟩⟩
      subst hEq
      rwa [Equiv.swap_apply_of_ne_of_ne (ne_of_mem_of_not_mem hyS ha)
        (ne_of_mem_of_not_mem hyS hbS)]
    rwa [hMapS] at hLose

private lemma sdiff_map_union {X : Type*} [DecidableEq X] (σ : X ≃ X)
    {Y : Finset X} (hY : Y.map σ.toEmbedding = Y) (A E : Finset X) :
    Y \ (A.map σ.toEmbedding ∪ E.map σ.toEmbedding) = (Y \ (A ∪ E)).map σ.toEmbedding := by
  ext y
  have hyY : y ∈ Y ↔ σ.symm y ∈ Y := by conv_lhs => rw [← hY]; simp
  simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_map, Equiv.coe_toEmbedding]
  rw [hyY]
  refine ⟨fun ⟨hy, hNot⟩ ↦ ⟨σ.symm y, ⟨hy, fun h ↦ hNot (h.elim
    (fun hA ↦ Or.inl ⟨σ.symm y, hA, Equiv.apply_symm_apply σ y⟩)
    (fun hE ↦ Or.inr ⟨σ.symm y, hE, Equiv.apply_symm_apply σ y⟩))⟩,
    Equiv.apply_symm_apply σ y⟩,
    fun ⟨z, ⟨hz, hNot⟩, hEq⟩ ↦ hEq ▸ ⟨by simpa using hz, ?_⟩⟩
  rintro (⟨w, hw, hEq'⟩ | ⟨w, hw, hEq'⟩)
  · exact hNot (Or.inl (σ.injective hEq' ▸ hw))
  · exact hNot (Or.inr (σ.injective hEq' ▸ hw))

private lemma avoiderWinsFrom_of_sim_notMem {X : Type*} [DecidableEq X] (σ : X ≃ X)
    {Y : Finset X} {Loses : Finset X → Prop} (hY : Y.map σ.toEmbedding = Y)
    {a : X} (hLoses : ∀ S, a ∉ S → Loses (S.map σ.toEmbedding) → Loses S) :
    ∀ {turn : Bool} {A E : Finset X}, a ∉ A → a ∈ E →
      AvoiderWinsFrom Y Loses turn A E →
      AvoiderWinsFrom Y Loses turn (A.map σ.toEmbedding) (E.map σ.toEmbedding) := by
  intro turn A E haA haE h
  induction h with
  | terminal hEmpty hSafe =>
    refine AvoiderWinsFrom.terminal ?_ fun hLose ↦ hSafe (hLoses _ haA hLose)
    rw [sdiff_map_union σ hY, hEmpty, Finset.map_empty]
  | avoiderStep m hm _ ih =>
    have hma : m ≠ a := fun hEq ↦
      (Finset.mem_sdiff.mp hm).2 (Finset.mem_union_right _ (hEq ▸ haE))
    refine AvoiderWinsFrom.avoiderStep (σ.toEmbedding m)
      (by rw [sdiff_map_union σ hY]; exact Finset.mem_map_of_mem _ hm) ?_
    have hIns : ∀ S : Finset X, insert (σ.toEmbedding m) (S.map σ.toEmbedding) =
        (insert m S).map σ.toEmbedding := fun S ↦ by ext z; simp
    rw [hIns]
    exact ih (fun hMem ↦ (Finset.mem_insert.mp hMem).elim hma.symm haA) haE
  | enforcerStep hne _ ih =>
    refine AvoiderWinsFrom.enforcerStep
      (by rw [sdiff_map_union σ hY]; exact hne.map) fun y hy ↦ ?_
    rw [sdiff_map_union σ hY] at hy
    obtain ⟨e, he, rfl⟩ := Finset.mem_map.mp hy
    have hIns : ∀ S : Finset X, insert (σ.toEmbedding e) (S.map σ.toEmbedding) =
        (insert e S).map σ.toEmbedding := fun S ↦ by ext z; simp
    rw [hIns]
    exact ih e he haA (Finset.mem_insert_of_mem haE)

private lemma sdiff_sdiff_union {X : Type*} [DecidableEq X] (B₀ A₀ E₀ A E : Finset X) :
    (B₀ \ (A₀ ∪ E₀)) \ (A ∪ E) = B₀ \ ((A₀ ∪ A) ∪ (E₀ ∪ E)) := by
  ext x; simp only [Finset.mem_sdiff, Finset.mem_union]; tauto

private lemma avoiderWinsFrom_sdiff_mp {X : Type*} [DecidableEq X]
    {B₀ A₀ E₀ : Finset X} {Loses₀ Loses : Finset X → Prop}
    (hLoses : ∀ A' ⊆ B₀ \ (A₀ ∪ E₀), Loses A' ↔ Loses₀ (A₀ ∪ A'))
    {turn : Bool} {A'' E'' : Finset X} (h : AvoiderWinsFrom B₀ Loses₀ turn A'' E'') :
    ∀ A E, A ⊆ B₀ \ (A₀ ∪ E₀) → A'' = A₀ ∪ A → E'' = E₀ ∪ E →
      AvoiderWinsFrom (B₀ \ (A₀ ∪ E₀)) Loses turn A E := by
  induction h with
  | terminal hEmpty hSafe =>
    rintro A E hA rfl rfl
    exact AvoiderWinsFrom.terminal (by rwa [sdiff_sdiff_union]) (by rwa [hLoses _ hA])
  | avoiderStep m hm _ ih =>
    rintro A E hA rfl rfl
    rw [← sdiff_sdiff_union] at hm
    exact AvoiderWinsFrom.avoiderStep m hm (ih (insert m A) E
      (Finset.insert_subset_iff.mpr ⟨(Finset.mem_sdiff.mp hm).1, hA⟩)
      (Finset.union_insert m A₀ A).symm rfl)
  | enforcerStep hne _ ih =>
    rintro A E hA rfl rfl
    exact AvoiderWinsFrom.enforcerStep (by rwa [sdiff_sdiff_union]) fun e he ↦
      ih e (by rwa [← sdiff_sdiff_union]) A (insert e E) hA rfl
        (Finset.union_insert e E₀ E).symm

private lemma avoiderWinsFrom_sdiff_mpr {X : Type*} [DecidableEq X]
    {B₀ A₀ E₀ : Finset X} {Loses₀ Loses : Finset X → Prop}
    (hLoses : ∀ A' ⊆ B₀ \ (A₀ ∪ E₀), Loses A' ↔ Loses₀ (A₀ ∪ A'))
    {turn : Bool} {A E : Finset X} (h : AvoiderWinsFrom (B₀ \ (A₀ ∪ E₀)) Loses turn A E) :
    A ⊆ B₀ \ (A₀ ∪ E₀) → AvoiderWinsFrom B₀ Loses₀ turn (A₀ ∪ A) (E₀ ∪ E) := by
  induction h with
  | terminal hEmpty hSafe =>
    intro hA
    exact AvoiderWinsFrom.terminal (by rwa [← sdiff_sdiff_union]) (by rwa [← hLoses _ hA])
  | avoiderStep m hm _ ih =>
    intro hA
    have ih' := ih (Finset.insert_subset_iff.mpr ⟨(Finset.mem_sdiff.mp hm).1, hA⟩)
    rw [Finset.union_insert] at ih'
    exact AvoiderWinsFrom.avoiderStep m (by rwa [← sdiff_sdiff_union]) ih'
  | enforcerStep hne _ ih =>
    intro hA
    refine AvoiderWinsFrom.enforcerStep (by rwa [← sdiff_sdiff_union]) fun e he ↦ ?_
    have ih' := ih e (by rwa [sdiff_sdiff_union]) hA
    rwa [Finset.union_insert] at ih'

private lemma avoiderWinsFrom_inducedRaw_iff {X : Type*} [DecidableEq X]
    (B A E : Finset X) (ℱ : Finset (Finset X × ℕ)) (turn : Bool) (A' E' : Finset X)
    (hA' : A' ⊆ B \ (A ∪ E)) :
    AvoiderWinsFrom (B \ (A ∪ E))
      (SubsetAvoiderLoses (inducedSubsetFamilyRaw B A E ℱ)) turn A' E' ↔
    AvoiderWinsFrom B (SubsetAvoiderLoses ℱ) turn (A ∪ A') (E ∪ E') :=
  ⟨fun h ↦ avoiderWinsFrom_sdiff_mpr
      (fun _ hSub ↦ subsetAvoiderLoses_inducedSubsetFamilyRaw_iff hSub ℱ) h hA',
    fun h ↦ avoiderWinsFrom_sdiff_mp
      (fun _ hSub ↦ subsetAvoiderLoses_inducedSubsetFamilyRaw_iff hSub ℱ) h A' E' hA' rfl rfl⟩

/-- **One-Step Vertex Dominance** for Avoider: if `SubsetVertexDominates ℱ a b` with
`a, b ∈ B \ (A ∪ E)` and Avoider wins after playing `b`, then Avoider wins after playing `a`. -/
theorem avoiderWinsFrom_of_subsetVertexDominates {X : Type*} [DecidableEq X]
    {B : Finset X} {ℱ : Finset (Finset X × ℕ)} {a b : X}
    (hDom : SubsetVertexDominates ℱ a b) {A E : Finset X}
    (ha : a ∈ B \ (A ∪ E)) (hb : b ∈ B \ (A ∪ E)) :
    AvoiderWinsFrom B (SubsetAvoiderLoses ℱ) false (insert b A) E →
      AvoiderWinsFrom B (SubsetAvoiderLoses ℱ) false (insert a A) E := by
  rcases eq_or_ne a b with rfl | hab
  · exact id
  · intro h
    rw [← Finset.union_singleton b A, ← Finset.union_empty E, ← avoiderWinsFrom_inducedRaw_iff
      B A E ℱ false {b} ∅ (Finset.singleton_subset_iff.mpr hb)] at h
    rw [← Finset.union_singleton a A, ← Finset.union_empty E, ← avoiderWinsFrom_inducedRaw_iff
      B A E ℱ false {a} ∅ (Finset.singleton_subset_iff.mpr ha)]
    have hDomRaw := subsetVertexDominates_inducedSubsetFamilyRaw hb hDom
    have hSim := avoiderWinsFrom_of_sim (Equiv.swap a b) (map_swap_eq_self ha hb)
      (fun S hSub hLose ↦ ?_) h
    · simpa only [Finset.map_singleton, Equiv.coe_toEmbedding, Equiv.swap_apply_right,
        Finset.map_empty] using hSim
    · by_cases haS : a ∈ S
      · rwa [map_swap_eq_self haS (hSub (Finset.mem_singleton_self b))] at hLose
      · exact subsetAvoiderLoses_of_map_swap hDomRaw haS hLose

/-- **One-Step Vertex Dominance** for Enforcer: if `SubsetVertexDominates ℱ a b` with
`a, b ∈ B \ (A ∪ E)` and Enforcer wins after claiming `b`, then Enforcer wins after claiming
`a`. -/
theorem enforcerWinsFrom_of_subsetVertexDominates {X : Type*} [DecidableEq X]
    {B : Finset X} {ℱ : Finset (Finset X × ℕ)} {a b : X}
    (hDom : SubsetVertexDominates ℱ a b) {A E : Finset X}
    (ha : a ∈ B \ (A ∪ E)) (hb : b ∈ B \ (A ∪ E)) :
    EnforcerWinsFrom B (SubsetAvoiderLoses ℱ) true A (insert b E) →
      EnforcerWinsFrom B (SubsetAvoiderLoses ℱ) true A (insert a E) := by
  rw [enforcerWinsFrom_iff_not_avoiderWinsFrom, enforcerWinsFrom_iff_not_avoiderWinsFrom]
  refine mt fun h ↦ ?_
  rw [← Finset.union_singleton a E, ← Finset.union_empty A,
    ← avoiderWinsFrom_inducedRaw_iff B A E ℱ true ∅ {a} (Finset.empty_subset _)] at h
  rw [← Finset.union_singleton b E, ← Finset.union_empty A,
    ← avoiderWinsFrom_inducedRaw_iff B A E ℱ true ∅ {b} (Finset.empty_subset _)]
  have hDomRaw := subsetVertexDominates_inducedSubsetFamilyRaw hb hDom
  have hSim := avoiderWinsFrom_of_sim_notMem (Equiv.swap a b) (map_swap_eq_self ha hb)
    (fun S haS hLose ↦ subsetAvoiderLoses_of_map_swap hDomRaw haS hLose)
    (Finset.notMem_empty a) (Finset.mem_singleton_self a) h
  simpa only [Finset.map_singleton, Equiv.coe_toEmbedding, Equiv.swap_apply_left,
    Finset.map_empty] using hSim

end VertexDominance

/-! ### Precedence-Restricted Alternating Games and Strategy Restriction -/

section PrecedenceRestriction

/-- Minimal elements of `U` with respect to precedence relation `r`. -/
def legalMoves {X : Type*} (r : X → X → Prop) [DecidableRel r]
    (U : Finset X) : Finset X :=
  U.filter fun v ↦ ∀ u ∈ U, ¬ r u v

/-- Definitional unfolding of `Combinatorics.legalMoves`. -/
lemma legalMoves_def {X : Type*} (r : X → X → Prop) [DecidableRel r]
    (U : Finset X) : legalMoves r U = U.filter fun v ↦ ∀ u ∈ U, ¬ r u v := rfl

/-- Membership characterization for `Combinatorics.legalMoves`. -/
@[simp, grind =]
lemma mem_legalMoves_iff {X : Type*} (r : X → X → Prop) [DecidableRel r]
    (U : Finset X) (v : X) : v ∈ legalMoves r U ↔ v ∈ U ∧ ∀ u ∈ U, ¬ r u v := by
  rw [legalMoves_def, Finset.mem_filter]

/-- Every legal move in `legalMoves r U` belongs to `U`. -/
lemma legalMoves_subset {X : Type*} (r : X → X → Prop) [DecidableRel r]
    (U : Finset X) : legalMoves r U ⊆ U := Finset.filter_subset _ U

private lemma exists_legalMove_eq_or_rel {X : Type*}
    (r : X → X → Prop) [DecidableRel r] (hIrrefl : Std.Irrefl r) (hTrans : IsTrans X r) :
    ∀ k : ℕ, ∀ U : Finset X, U.card = k → ∀ m ∈ U,
      ∃ m₀ ∈ legalMoves r U, m₀ = m ∨ r m₀ m := by
  classical
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro U hk m hm
    by_cases hMin : ∀ u ∈ U, ¬ r u m
    · exact ⟨m, (mem_legalMoves_iff r U m).mpr ⟨hm, hMin⟩, Or.inl rfl⟩
    · push Not at hMin
      obtain ⟨u, hu, hum⟩ := hMin
      have hum_ne : u ≠ m := fun hEq ↦ hIrrefl.irrefl m (hEq ▸ hum)
      obtain ⟨m₀, hm₀, hRel⟩ := ih _ (hk ▸ Finset.card_erase_lt_of_mem hm)
        (U.erase m) rfl u (Finset.mem_erase.mpr ⟨hum_ne, hu⟩)
      rw [mem_legalMoves_iff, Finset.mem_erase] at hm₀
      have hm₀m : r m₀ m := hRel.elim (fun hEq ↦ hEq ▸ hum) (fun h ↦ hTrans.trans m₀ u m h hum)
      refine ⟨m₀, (mem_legalMoves_iff r U m₀).mpr ⟨hm₀.1.2, fun w hw hwm₀ ↦ ?_⟩, Or.inr hm₀m⟩
      by_cases hwm : w = m
      · rw [hwm] at hwm₀; exact hIrrefl.irrefl m₀ (hTrans.trans m₀ m m₀ hm₀m hwm₀)
      · exact hm₀.2 w (Finset.mem_erase.mpr ⟨hwm, hw⟩) hwm₀

/-- When `r` is irreflexive and transitive, every nonempty finite set has an `r`-minimal legal
move. -/
lemma nonempty_legalMoves_of_nonempty {X : Type*}
    (r : X → X → Prop) [DecidableRel r] (hIrrefl : Std.Irrefl r) (hTrans : IsTrans X r)
    {U : Finset X} (hne : U.Nonempty) : (legalMoves r U).Nonempty := by
  obtain ⟨m, hm⟩ := hne
  obtain ⟨m₀, hm₀, _⟩ := exists_legalMove_eq_or_rel r hIrrefl hTrans U.card U rfl m hm
  exact ⟨m₀, hm₀⟩

/-- Avoider has a winning strategy from `(turn, A, E)` in the precedence-restricted alternating
game on `B` where moves at each step are restricted to `legalMoves r (B \ (A ∪ E))`. -/
inductive RestrictedAvoiderWinsFrom {X : Type*} [DecidableEq X] (B : Finset X)
    (r : X → X → Prop) [DecidableRel r] (Loses : Finset X → Prop) :
    Bool → Finset X → Finset X → Prop where
  | terminal {turn : Bool} {A E : Finset X} (hEmpty : B \ (A ∪ E) = ∅) (hSafe : ¬ Loses A) :
      RestrictedAvoiderWinsFrom B r Loses turn A E
  | avoiderStep {A E : Finset X} (m : X) (hm : m ∈ legalMoves r (B \ (A ∪ E)))
      (hNext : RestrictedAvoiderWinsFrom B r Loses false (insert m A) E) :
      RestrictedAvoiderWinsFrom B r Loses true A E
  | enforcerStep {A E : Finset X} (hne : (B \ (A ∪ E)).Nonempty)
      (hNext : ∀ e ∈ legalMoves r (B \ (A ∪ E)),
        RestrictedAvoiderWinsFrom B r Loses true A (insert e E)) :
      RestrictedAvoiderWinsFrom B r Loses false A E

/-- Enforcer has a winning strategy from `(turn, A, E)` in the precedence-restricted alternating
game on `B` where moves at each step are restricted to `legalMoves r (B \ (A ∪ E))`. -/
inductive RestrictedEnforcerWinsFrom {X : Type*} [DecidableEq X] (B : Finset X)
    (r : X → X → Prop) [DecidableRel r] (Loses : Finset X → Prop) :
    Bool → Finset X → Finset X → Prop where
  | terminal {turn : Bool} {A E : Finset X} (hEmpty : B \ (A ∪ E) = ∅) (hLose : Loses A) :
      RestrictedEnforcerWinsFrom B r Loses turn A E
  | avoiderStep {A E : Finset X} (hne : (B \ (A ∪ E)).Nonempty)
      (hNext : ∀ m ∈ legalMoves r (B \ (A ∪ E)),
        RestrictedEnforcerWinsFrom B r Loses false (insert m A) E) :
      RestrictedEnforcerWinsFrom B r Loses true A E
  | enforcerStep {A E : Finset X} (e : X) (he : e ∈ legalMoves r (B \ (A ∪ E)))
      (hNext : RestrictedEnforcerWinsFrom B r Loses true A (insert e E)) :
      RestrictedEnforcerWinsFrom B r Loses false A E

/-- Avoider has a winning strategy from `(∅, ∅)` in the precedence-restricted game on `B`. -/
def RestrictedAvoiderWins {X : Type*} [DecidableEq X] (B : Finset X) (r : X → X → Prop)
    [DecidableRel r] (Loses : Finset X → Prop) (avoiderFirst : Bool) : Prop :=
  RestrictedAvoiderWinsFrom B r Loses avoiderFirst ∅ ∅

/-- Enforcer has a winning strategy from `(∅, ∅)` in the precedence-restricted game on `B`. -/
def RestrictedEnforcerWins {X : Type*} [DecidableEq X] (B : Finset X) (r : X → X → Prop)
    [DecidableRel r] (Loses : Finset X → Prop) (avoiderFirst : Bool) : Prop :=
  RestrictedEnforcerWinsFrom B r Loses avoiderFirst ∅ ∅

variable {X : Type*} [DecidableEq X]

private lemma card_sdiff_insert_left_lt {B A E : Finset X} {m : X} (hm : m ∈ B \ (A ∪ E)) :
    (B \ (insert m A ∪ E)).card < (B \ (A ∪ E)).card := by
  refine Finset.card_lt_card ⟨fun x hx ↦ ?_, fun hSub ↦ ?_⟩
  · simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert] at hx ⊢; tauto
  · exact (Finset.mem_sdiff.mp (hSub hm)).2 (Finset.mem_union_left E (Finset.mem_insert_self m A))

private lemma card_sdiff_insert_right_lt {B A E : Finset X} {e : X} (he : e ∈ B \ (A ∪ E)) :
    (B \ (A ∪ insert e E)).card < (B \ (A ∪ E)).card := by
  rw [Finset.union_comm A (insert e E), Finset.union_comm A E]
  exact card_sdiff_insert_left_lt (by rwa [Finset.union_comm])

/-- Definitional unfolding of `Combinatorics.RestrictedAvoiderWins`. -/
lemma restrictedAvoiderWins_def (B : Finset X) (r : X → X → Prop) [DecidableRel r]
    (Loses : Finset X → Prop) (avoiderFirst : Bool) :
    RestrictedAvoiderWins B r Loses avoiderFirst ↔
      RestrictedAvoiderWinsFrom B r Loses avoiderFirst ∅ ∅ := Iff.rfl

/-- Definitional unfolding of `Combinatorics.RestrictedEnforcerWins`. -/
lemma restrictedEnforcerWins_def (B : Finset X) (r : X → X → Prop) [DecidableRel r]
    (Loses : Finset X → Prop) (avoiderFirst : Bool) :
    RestrictedEnforcerWins B r Loses avoiderFirst ↔
      RestrictedEnforcerWinsFrom B r Loses avoiderFirst ∅ ∅ := Iff.rfl

/-- At a terminal position (`B \ (A ∪ E) = ∅`), Avoider wins the restricted game iff `¬ Loses A`. -/
lemma restrictedAvoiderWinsFrom_terminal_iff {B : Finset X} {r : X → X → Prop} [DecidableRel r]
    {Loses : Finset X → Prop} {turn : Bool} {A E : Finset X} (hEmpty : B \ (A ∪ E) = ∅) :
    RestrictedAvoiderWinsFrom B r Loses turn A E ↔ ¬ Loses A := by
  refine ⟨fun h ↦ ?_, RestrictedAvoiderWinsFrom.terminal hEmpty⟩
  cases h with
  | terminal _ hSafe => exact hSafe
  | avoiderStep m hm _ => exact absurd (hEmpty ▸ legalMoves_subset r _ hm) (Finset.notMem_empty m)
  | enforcerStep hne _ => exact absurd hEmpty hne.ne_empty

/-- At a non-terminal position on Avoider's turn (`true`), Avoider wins the restricted game iff
some legal move leads to a restricted Avoider-winning position. -/
lemma restrictedAvoiderWinsFrom_true_iff {B : Finset X} {r : X → X → Prop} [DecidableRel r]
    {Loses : Finset X → Prop} {A E : Finset X} (hne : (B \ (A ∪ E)).Nonempty) :
    RestrictedAvoiderWinsFrom B r Loses true A E ↔
      ∃ m ∈ legalMoves r (B \ (A ∪ E)),
        RestrictedAvoiderWinsFrom B r Loses false (insert m A) E := by
  refine ⟨fun h ↦ ?_, fun ⟨m, hm, hNext⟩ ↦ RestrictedAvoiderWinsFrom.avoiderStep m hm hNext⟩
  cases h with
  | terminal hEmpty _ => exact absurd hEmpty hne.ne_empty
  | avoiderStep m hm hNext => exact ⟨m, hm, hNext⟩

/-- At a non-terminal position on Enforcer's turn (`false`), Avoider wins the restricted game iff
every legal Enforcer move leaves a restricted Avoider-winning position. -/
lemma restrictedAvoiderWinsFrom_false_iff {B : Finset X} {r : X → X → Prop} [DecidableRel r]
    {Loses : Finset X → Prop} {A E : Finset X} (hne : (B \ (A ∪ E)).Nonempty) :
    RestrictedAvoiderWinsFrom B r Loses false A E ↔
      ∀ e ∈ legalMoves r (B \ (A ∪ E)),
        RestrictedAvoiderWinsFrom B r Loses true A (insert e E) := by
  refine ⟨fun h ↦ ?_, RestrictedAvoiderWinsFrom.enforcerStep hne⟩
  cases h with
  | terminal hEmpty _ => exact absurd hEmpty hne.ne_empty
  | enforcerStep _ hNext => exact hNext

/-- At a terminal position (`B \ (A ∪ E) = ∅`), Enforcer wins the restricted game iff
`Loses A`. -/
lemma restrictedEnforcerWinsFrom_terminal_iff {B : Finset X} {r : X → X → Prop} [DecidableRel r]
    {Loses : Finset X → Prop} {turn : Bool} {A E : Finset X} (hEmpty : B \ (A ∪ E) = ∅) :
    RestrictedEnforcerWinsFrom B r Loses turn A E ↔ Loses A := by
  refine ⟨fun h ↦ ?_, RestrictedEnforcerWinsFrom.terminal hEmpty⟩
  cases h with
  | terminal _ hLose => exact hLose
  | avoiderStep hne _ => exact absurd hEmpty hne.ne_empty
  | enforcerStep e he _ => exact absurd (hEmpty ▸ legalMoves_subset r _ he) (Finset.notMem_empty e)

/-- At a non-terminal position on Avoider's turn (`true`), Enforcer wins the restricted game iff
every legal Avoider move leaves a restricted Enforcer-winning position. -/
lemma restrictedEnforcerWinsFrom_true_iff {B : Finset X} {r : X → X → Prop} [DecidableRel r]
    {Loses : Finset X → Prop} {A E : Finset X} (hne : (B \ (A ∪ E)).Nonempty) :
    RestrictedEnforcerWinsFrom B r Loses true A E ↔
      ∀ m ∈ legalMoves r (B \ (A ∪ E)),
        RestrictedEnforcerWinsFrom B r Loses false (insert m A) E := by
  refine ⟨fun h ↦ ?_, RestrictedEnforcerWinsFrom.avoiderStep hne⟩
  cases h with
  | terminal hEmpty _ => exact absurd hEmpty hne.ne_empty
  | avoiderStep _ hNext => exact hNext

/-- At a non-terminal position on Enforcer's turn (`false`), Enforcer wins the restricted game iff
some legal move leads to a restricted Enforcer-winning position. -/
lemma restrictedEnforcerWinsFrom_false_iff {B : Finset X} {r : X → X → Prop} [DecidableRel r]
    {Loses : Finset X → Prop} {A E : Finset X} (hne : (B \ (A ∪ E)).Nonempty) :
    RestrictedEnforcerWinsFrom B r Loses false A E ↔
      ∃ e ∈ legalMoves r (B \ (A ∪ E)),
        RestrictedEnforcerWinsFrom B r Loses true A (insert e E) := by
  refine ⟨fun h ↦ ?_, fun ⟨e, he, hNext⟩ ↦ RestrictedEnforcerWinsFrom.enforcerStep e he hNext⟩
  cases h with
  | terminal hEmpty _ => exact absurd hEmpty hne.ne_empty
  | enforcerStep e he hNext => exact ⟨e, he, hNext⟩

private lemma restrictedEnforcerWinsFrom_iff_not_restrictedAvoiderWinsFrom_aux {B : Finset X}
    (r : X → X → Prop) [DecidableRel r] (hIrrefl : Std.Irrefl r) (hTrans : IsTrans X r)
    {Loses : Finset X → Prop} :
    ∀ k : ℕ, ∀ (turn : Bool) (A E : Finset X), (B \ (A ∪ E)).card = k →
      (RestrictedEnforcerWinsFrom B r Loses turn A E ↔
        ¬ RestrictedAvoiderWinsFrom B r Loses turn A E) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro turn A E hk
    by_cases hEmpty : B \ (A ∪ E) = ∅
    · rw [restrictedEnforcerWinsFrom_terminal_iff hEmpty,
        restrictedAvoiderWinsFrom_terminal_iff hEmpty, not_not]
    · have hne : (B \ (A ∪ E)).Nonempty := Finset.ne_empty_iff_nonempty.mp hEmpty
      have _ := nonempty_legalMoves_of_nonempty r hIrrefl hTrans hne
      cases turn
      · rw [restrictedEnforcerWinsFrom_false_iff hne, restrictedAvoiderWinsFrom_false_iff hne]
        push Not
        exact exists_congr fun e ↦ and_congr_right fun he ↦
          ih _ (hk ▸ card_sdiff_insert_right_lt (legalMoves_subset r _ he)) true A (insert e E) rfl
      · rw [restrictedEnforcerWinsFrom_true_iff hne, restrictedAvoiderWinsFrom_true_iff hne]
        push Not
        exact forall₂_congr fun m hm ↦
          ih _ (hk ▸ card_sdiff_insert_left_lt (legalMoves_subset r _ hm)) false (insert m A) E rfl

/-- **Finite Determinacy** for precedence-restricted games when `r` is irreflexive and
transitive: Enforcer wins from `(turn, A, E)` iff Avoider does not win. -/
theorem restrictedEnforcerWinsFrom_iff_not_restrictedAvoiderWinsFrom (B : Finset X)
    (r : X → X → Prop) [DecidableRel r] (hIrrefl : Std.Irrefl r) (hTrans : IsTrans X r)
    (Loses : Finset X → Prop) (turn : Bool) (A E : Finset X) :
    RestrictedEnforcerWinsFrom B r Loses turn A E ↔
      ¬ RestrictedAvoiderWinsFrom B r Loses turn A E :=
  restrictedEnforcerWinsFrom_iff_not_restrictedAvoiderWinsFrom_aux r hIrrefl hTrans _ turn A E rfl

/-- **Finite Determinacy** for precedence-restricted games: Avoider wins from `(turn, A, E)` iff
Enforcer does not win. -/
theorem restrictedAvoiderWinsFrom_iff_not_restrictedEnforcerWinsFrom (B : Finset X)
    (r : X → X → Prop) [DecidableRel r] (hIrrefl : Std.Irrefl r) (hTrans : IsTrans X r)
    (Loses : Finset X → Prop) (turn : Bool) (A E : Finset X) :
    RestrictedAvoiderWinsFrom B r Loses turn A E ↔
      ¬ RestrictedEnforcerWinsFrom B r Loses turn A E := by
  rw [restrictedEnforcerWinsFrom_iff_not_restrictedAvoiderWinsFrom B r hIrrefl hTrans, not_not]

private lemma avoiderWinsFrom_imp_restrictedAvoiderWinsFrom {B : Finset X}
    (r : X → X → Prop) [DecidableRel r] (hIrrefl : Std.Irrefl r) (hTrans : IsTrans X r)
    {ℱ : Finset (Finset X × ℕ)} (hDom : ∀ u v, r u v → SubsetVertexDominates ℱ u v) :
    ∀ k : ℕ, ∀ (turn : Bool) (A E : Finset X), (B \ (A ∪ E)).card = k →
      AvoiderWinsFrom B (SubsetAvoiderLoses ℱ) turn A E →
      RestrictedAvoiderWinsFrom B r (SubsetAvoiderLoses ℱ) turn A E := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro turn A E hk h
    by_cases hEmpty : B \ (A ∪ E) = ∅
    · exact RestrictedAvoiderWinsFrom.terminal hEmpty ((avoiderWinsFrom_terminal_iff hEmpty).mp h)
    · have hne : (B \ (A ∪ E)).Nonempty := Finset.ne_empty_iff_nonempty.mp hEmpty
      cases turn
      · rw [avoiderWinsFrom_false_iff hne] at h
        exact RestrictedAvoiderWinsFrom.enforcerStep hne fun e he ↦
          ih _ (hk ▸ card_sdiff_insert_right_lt (legalMoves_subset r _ he))
            true A (insert e E) rfl (h e (legalMoves_subset r _ he))
      · rw [avoiderWinsFrom_true_iff hne] at h
        obtain ⟨m, hm, hmNext⟩ := h
        obtain ⟨m₀, hm₀, hRel⟩ :=
          exists_legalMove_eq_or_rel r hIrrefl hTrans _ (B \ (A ∪ E)) rfl m hm
        have hm₀U := legalMoves_subset r _ hm₀
        exact RestrictedAvoiderWinsFrom.avoiderStep m₀ hm₀
          (ih _ (hk ▸ card_sdiff_insert_left_lt hm₀U) false (insert m₀ A) E rfl
            (hRel.elim (fun hEq ↦ hEq ▸ hmNext)
              fun hrm ↦ avoiderWinsFrom_of_subsetVertexDominates (hDom m₀ m hrm) hm₀U hm hmNext))

private lemma enforcerWinsFrom_imp_restrictedEnforcerWinsFrom {B : Finset X}
    (r : X → X → Prop) [DecidableRel r] (hIrrefl : Std.Irrefl r) (hTrans : IsTrans X r)
    {ℱ : Finset (Finset X × ℕ)} (hDom : ∀ u v, r u v → SubsetVertexDominates ℱ u v) :
    ∀ k : ℕ, ∀ (turn : Bool) (A E : Finset X), (B \ (A ∪ E)).card = k →
      EnforcerWinsFrom B (SubsetAvoiderLoses ℱ) turn A E →
      RestrictedEnforcerWinsFrom B r (SubsetAvoiderLoses ℱ) turn A E := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro turn A E hk h
    by_cases hEmpty : B \ (A ∪ E) = ∅
    · exact RestrictedEnforcerWinsFrom.terminal hEmpty ((enforcerWinsFrom_terminal_iff hEmpty).mp h)
    · have hne : (B \ (A ∪ E)).Nonempty := Finset.ne_empty_iff_nonempty.mp hEmpty
      cases turn
      · rw [enforcerWinsFrom_false_iff hne] at h
        obtain ⟨e, he, heNext⟩ := h
        obtain ⟨e₀, he₀, hRel⟩ :=
          exists_legalMove_eq_or_rel r hIrrefl hTrans _ (B \ (A ∪ E)) rfl e he
        have he₀U := legalMoves_subset r _ he₀
        exact RestrictedEnforcerWinsFrom.enforcerStep e₀ he₀
          (ih _ (hk ▸ card_sdiff_insert_right_lt he₀U) true A (insert e₀ E) rfl
            (hRel.elim (fun hEq ↦ hEq ▸ heNext)
              fun hre ↦ enforcerWinsFrom_of_subsetVertexDominates (hDom e₀ e hre) he₀U he heNext))
      · rw [enforcerWinsFrom_true_iff hne] at h
        exact RestrictedEnforcerWinsFrom.avoiderStep hne fun m hm ↦
          ih _ (hk ▸ card_sdiff_insert_left_lt (legalMoves_subset r _ hm))
            false (insert m A) E rfl (h m (legalMoves_subset r _ hm))

/-- **Strategy-Restriction Equivalence** from `(turn, A, E)`: when `r` is an irreflexive,
transitive precedence relation compatible with `SubsetVertexDominates ℱ`, Avoider wins the
`r`-restricted Subset Avoider–Enforcer game iff Avoider wins the unrestricted game. -/
theorem restrictedAvoiderWinsFrom_iff_avoiderWinsFrom (B : Finset X) (r : X → X → Prop)
    [DecidableRel r] (hIrrefl : Std.Irrefl r) (hTrans : IsTrans X r)
    {ℱ : Finset (Finset X × ℕ)} (hDom : ∀ u v, r u v → SubsetVertexDominates ℱ u v)
    (turn : Bool) (A E : Finset X) :
    RestrictedAvoiderWinsFrom B r (SubsetAvoiderLoses ℱ) turn A E ↔
      AvoiderWinsFrom B (SubsetAvoiderLoses ℱ) turn A E := by
  refine ⟨fun hR ↦ ?_,
    avoiderWinsFrom_imp_restrictedAvoiderWinsFrom r hIrrefl hTrans hDom _ turn A E rfl⟩
  rw [avoiderWinsFrom_iff_not_enforcerWinsFrom]
  rw [restrictedAvoiderWinsFrom_iff_not_restrictedEnforcerWinsFrom B r hIrrefl hTrans] at hR
  exact mt (enforcerWinsFrom_imp_restrictedEnforcerWinsFrom r hIrrefl hTrans hDom _ turn A E rfl) hR

/-- **Strategy-Restriction Equivalence** from `(∅, ∅)`: when `r` is an irreflexive, transitive
precedence relation compatible with `SubsetVertexDominates ℱ`, Avoider wins the `r`-restricted
Subset Avoider–Enforcer game iff Avoider wins the unrestricted game. -/
theorem restrictedAvoiderWins_iff_avoiderWins (B : Finset X) (r : X → X → Prop)
    [DecidableRel r] (hIrrefl : Std.Irrefl r) (hTrans : IsTrans X r)
    {ℱ : Finset (Finset X × ℕ)} (hDom : ∀ u v, r u v → SubsetVertexDominates ℱ u v)
    (avoiderFirst : Bool) :
    RestrictedAvoiderWins B r (SubsetAvoiderLoses ℱ) avoiderFirst ↔
      AvoiderWins B (SubsetAvoiderLoses ℱ) avoiderFirst :=
  restrictedAvoiderWinsFrom_iff_avoiderWinsFrom B r hIrrefl hTrans hDom avoiderFirst ∅ ∅

end PrecedenceRestriction

/-! ### Sharpness Counterexamples -/

section Sharpness

/-- Sharpness counterexample for `Combinatorics.avoiderWins_of_subsetGameDominates`: reversing
the subset inclusion (`q.1 ⊆ p.1` instead of `p.1 ⊆ q.1`) does not preserve Avoider's win. -/
theorem exists_not_avoiderWins_of_reversed_subsetGameDominates :
    ∃ (B : Finset (Fin 2)) (ℱ 𝒢 : Finset (Finset (Fin 2) × ℕ)),
      (∀ p ∈ ℱ, ∃ q ∈ 𝒢, q.1 ⊆ p.1 ∧ q.2 ≤ p.2) ∧
        AvoiderWins B (SubsetAvoiderLoses 𝒢) true ∧
        ¬ AvoiderWins B (SubsetAvoiderLoses ℱ) true := by
  refine ⟨Finset.univ, {(Finset.univ, 1)}, {({0}, 1)}, by decide, ?_, ?_⟩
  · rw [avoiderWins_def]
    refine AvoiderWinsFrom.avoiderStep 1 (by decide)
      (AvoiderWinsFrom.enforcerStep ⟨0, by decide⟩ fun e he ↦ ?_)
    have he0 : e = 0 := by revert e he; decide
    subst he0; refine AvoiderWinsFrom.terminal (by decide) ?_; rw [subsetAvoiderLoses_iff]; decide
  · rw [avoiderWins_def, avoiderWinsFrom_true_iff ⟨0, by decide⟩]
    rintro ⟨m, _, hmNext⟩
    rcases Fin.exists_fin_two.mp ⟨m, rfl⟩ with rfl | rfl
    · have hStep := (avoiderWinsFrom_false_iff ⟨1, by decide⟩).mp hmNext 1 (by decide)
      rw [avoiderWinsFrom_terminal_iff (by decide), subsetAvoiderLoses_iff] at hStep
      exact hStep (by decide)
    · have hStep := (avoiderWinsFrom_false_iff ⟨0, by decide⟩).mp hmNext 0 (by decide)
      rw [avoiderWinsFrom_terminal_iff (by decide), subsetAvoiderLoses_iff] at hStep
      exact hStep (by decide)

/-- Sharpness counterexample for `Combinatorics.avoiderWinsFrom_of_subsetVertexDominates`:
reversing the subset inclusion in `Combinatorics.SubsetVertexDominates` (`q.1 \ {a, b} ⊆
p.1 \ {a, b}` instead of `p.1 \ {a, b} ⊆ q.1 \ {a, b}`) does not preserve Avoider's win. -/
theorem exists_not_avoiderWins_of_reversed_subsetVertexDominates :
    ∃ (B : Finset (Fin 3)) (ℱ : Finset (Finset (Fin 3) × ℕ)) (a b : Fin 3),
      a ∈ B ∧ b ∈ B ∧ a ≠ b ∧
      (∀ p ∈ vertexLosingPairs ℱ a,
        ∃ q ∈ vertexLosingPairs ℱ b, q.1 \ {a, b} ⊆ p.1 \ {a, b} ∧ q.2 ≤ p.2) ∧
      AvoiderWinsFrom B (SubsetAvoiderLoses ℱ) false {b} ∅ ∧
      ¬ AvoiderWinsFrom B (SubsetAvoiderLoses ℱ) false {a} ∅ := by
  refine ⟨Finset.univ, {({0, 2}, 2), ({1}, 2)}, 0, 1,
    by decide, by decide, by decide, by decide, ?_, ?_⟩
  · refine AvoiderWinsFrom.enforcerStep ⟨0, by decide⟩ fun e he ↦ ?_
    have he02 : e = 0 ∨ e = 2 := by revert e he; decide
    rcases he02 with rfl | rfl
    · refine AvoiderWinsFrom.avoiderStep 2 (by decide) (AvoiderWinsFrom.terminal (by decide) ?_)
      rw [subsetAvoiderLoses_iff]; decide
    · refine AvoiderWinsFrom.avoiderStep 0 (by decide) (AvoiderWinsFrom.terminal (by decide) ?_)
      rw [subsetAvoiderLoses_iff]; decide
  · intro h
    have h1 := (avoiderWinsFrom_false_iff ⟨1, by decide⟩).mp h 1 (by decide)
    obtain ⟨m, hm, hmNext⟩ := (avoiderWinsFrom_true_iff ⟨2, by decide⟩).mp h1
    have hm2 : m = 2 := by clear hmNext; revert m hm; decide
    subst hm2; rw [avoiderWinsFrom_terminal_iff (by decide), subsetAvoiderLoses_iff] at hmNext
    exact hmNext (by decide)

end Sharpness

end Combinatorics
