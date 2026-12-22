module

public import PaperLib.Combinatorics.Hypergraph.Defs
public import PaperLib.Combinatorics.PositionalGame.MakerBreaker

/-!
# Biased Maker–Breaker Positional Games

General theory of `(p, q)`-biased Maker–Breaker positional games played on a finite board
`B ⊆ X` with winning family $\mathcal{F} \subseteq \mathcal{P}(X)$. On each round, Maker
claims `p` unclaimed elements of `B` (or all remaining unclaimed elements if fewer than `p` remain)
and wins immediately if Maker's claimed set belongs to $\mathcal{F}$; otherwise Breaker claims `q`
unclaimed elements (or all remaining unclaimed elements if fewer than `q` remain). Breaker wins if
the entire board is exhausted without Maker ever claiming a set in $\mathcal{F}$.

## Main declarations

- **Biased game predicates & threshold bias**:
  `Combinatorics.BiasedMakerWins`, `Combinatorics.BiasedMakerWinsAfterBreaker`,
  `Combinatorics.MakerWinsBiased`, `Combinatorics.BreakerWinsBiased`,
  `Combinatorics.thresholdBias`, `Combinatorics.biasedMakerWins_zero_iff`,
  `Combinatorics.biasedMakerWins_succ_iff`, `Combinatorics.biasedMakerWinsAfterBreaker_iff`,
  `Combinatorics.biasedMakerWinsAfterBreaker_zero_iff`,
  `Combinatorics.BiasedMakerWins.mono_k`, `Combinatorics.BiasedMakerWinsAfterBreaker.mono_k`,
  `Combinatorics.BiasedMakerWins.mono_family`,
  `Combinatorics.BiasedMakerWinsAfterBreaker.mono_family`,
  `Combinatorics.BiasedMakerWins.mono_state`,
  `Combinatorics.BiasedMakerWinsAfterBreaker.mono_state`,
  `Combinatorics.BiasedMakerWinsAfterBreaker.to_biasedMakerWins`,
  `Combinatorics.BiasedMakerWins.anti_q`, `Combinatorics.BreakerWinsBiased.mono_q`,
  `Combinatorics.thresholdBias_le_iff`, `Combinatorics.lt_thresholdBias_iff`,
  `Combinatorics.breakerWinsBiased_of_thresholdBias_le`,
  `Combinatorics.thresholdBias_lt_top_of_two_le_card`.
- **Bridges to unbiased games, hypergraphs, & embeddings**:
  `Combinatorics.biasedMakerWins_one_one_iff_makerWins`,
  `Combinatorics.biasedMakerWinsAfterBreaker_one_one_iff`,
  `Hypergraph.makerFamily`, `Hypergraph.isUpperSet_makerFamily`,
  `Combinatorics.MakerWinsBiased.map`, `Combinatorics.BreakerWinsBiased.anti_map`,
  `Combinatorics.thresholdBias_le_of_map`.
- **Strategy invariant principles & finite witnesses**:
  `Combinatorics.not_biasedMakerWins_of_invariant`, `Combinatorics.biasedMakerWins_of_invariant`,
  `Combinatorics.thresholdBias_fin_three_witness`,
  `Combinatorics.exists_makerWinsBiased_fin_three_witness`.

## References

* Albert Cao, Felix Christian Clemen, Sean English, Xiaojian Li, Tatum Schmidt, et al., *Chasing
  the Threshold Bias of the 3-AP Game*, arXiv:2109.03083 (2021) (source licensed under CC BY
  4.0).
-/

public section

namespace Combinatorics

/-! ### 1. Biased Game Predicates and Basic API -/

section GamePredicates

variable {X : Type*} [DecidableEq X]

mutual
/-- Maker (holding `D` against Breaker's `S` on board `B` in the `(p, q)`-biased Maker–Breaker
game) can force a winning set in `ℱ` in at most `k` additional Maker turns on **Maker's turn**. -/
inductive BiasedMakerWins (p q : ℕ) (B : Finset X) (ℱ : Set (Finset X)) :
    ℕ → Finset X → Finset X → Prop where
  | done {k : ℕ} {D S : Finset X} (h : D ∈ ℱ) : BiasedMakerWins p q B ℱ k D S
  | step {k : ℕ} {D S : Finset X} (P : Finset X) (hP : P ⊆ B \ (D ∪ S))
      (hPcard : P.card = min p (B \ (D ∪ S)).card) (hne : (B \ (D ∪ S)).Nonempty)
      (hNext : BiasedMakerWinsAfterBreaker p q B ℱ k (D ∪ P) S) :
      BiasedMakerWins p q B ℱ (k + 1) D S

/-- Maker (holding `D` against Breaker's `S` on board `B` in the `(p, q)`-biased Maker–Breaker
game) can force a winning set in `ℱ` in at most `k` additional Maker turns on **Breaker's
turn**. -/
inductive BiasedMakerWinsAfterBreaker (p q : ℕ) (B : Finset X) (ℱ : Set (Finset X)) :
    ℕ → Finset X → Finset X → Prop where
  | done {k : ℕ} {D S : Finset X} (h : D ∈ ℱ) :
      BiasedMakerWinsAfterBreaker p q B ℱ k D S
  | step {k : ℕ} {D S : Finset X} (hne : (B \ (D ∪ S)).Nonempty)
      (hNext : ∀ Q ⊆ B \ (D ∪ S), Q.card = min q (B \ (D ∪ S)).card →
        BiasedMakerWins p q B ℱ k D (S ∪ Q)) :
      BiasedMakerWinsAfterBreaker p q B ℱ k D S
end

@[simp]
theorem biasedMakerWins_zero_iff {p q : ℕ} {B : Finset X} {ℱ : Set (Finset X)}
    {D S : Finset X} : BiasedMakerWins p q B ℱ 0 D S ↔ D ∈ ℱ := by
  constructor
  · intro h; cases h with
    | done hd => exact hd
  · exact BiasedMakerWins.done

theorem biasedMakerWins_succ_iff {p q : ℕ} {B : Finset X} {ℱ : Set (Finset X)} {k : ℕ}
    {D S : Finset X} :
    BiasedMakerWins p q B ℱ (k + 1) D S ↔
      D ∈ ℱ ∨ ∃ P ⊆ B \ (D ∪ S), P.card = min p (B \ (D ∪ S)).card ∧
        (B \ (D ∪ S)).Nonempty ∧ BiasedMakerWinsAfterBreaker p q B ℱ k (D ∪ P) S := by
  constructor
  · intro h; cases h with
    | done hd => exact Or.inl hd
    | step P hP hPcard hne hNext => exact Or.inr ⟨P, hP, hPcard, hne, hNext⟩
  · rintro (hd | ⟨P, hP, hPcard, hne, hNext⟩)
    · exact BiasedMakerWins.done hd
    · exact BiasedMakerWins.step P hP hPcard hne hNext

theorem biasedMakerWinsAfterBreaker_iff {p q : ℕ} {B : Finset X} {ℱ : Set (Finset X)} {k : ℕ}
    {D S : Finset X} :
    BiasedMakerWinsAfterBreaker p q B ℱ k D S ↔
      D ∈ ℱ ∨ ((B \ (D ∪ S)).Nonempty ∧ ∀ Q ⊆ B \ (D ∪ S), Q.card = min q (B \ (D ∪ S)).card →
        BiasedMakerWins p q B ℱ k D (S ∪ Q)) := by
  constructor
  · intro h; cases h with
    | done hd => exact Or.inl hd
    | step hne hNext => exact Or.inr ⟨hne, hNext⟩
  · rintro (hd | ⟨hne, hNext⟩)
    · exact BiasedMakerWinsAfterBreaker.done hd
    · exact BiasedMakerWinsAfterBreaker.step hne hNext

@[simp]
theorem biasedMakerWinsAfterBreaker_zero_iff {p q : ℕ} {B : Finset X} {ℱ : Set (Finset X)}
    {D S : Finset X} : BiasedMakerWinsAfterBreaker p q B ℱ 0 D S ↔ D ∈ ℱ := by
  rw [biasedMakerWinsAfterBreaker_iff]
  refine ⟨fun h ↦ h.elim id fun ⟨_, hNext⟩ ↦ ?_, Or.inl⟩
  obtain ⟨Q, hQsub, hQcard⟩ := Finset.exists_subset_card_eq (Nat.min_le_right q (B \ (D ∪ S)).card)
  exact biasedMakerWins_zero_iff.mp (hNext Q hQsub hQcard)

private lemma biasedMakerWins_mono_succ_aux {p q : ℕ} {B : Finset X} {ℱ : Set (Finset X)} :
    ∀ k : ℕ,
      (∀ {D S : Finset X}, BiasedMakerWins p q B ℱ k D S →
        BiasedMakerWins p q B ℱ (k + 1) D S) ∧
      (∀ {D S : Finset X}, BiasedMakerWinsAfterBreaker p q B ℱ k D S →
        BiasedMakerWinsAfterBreaker p q B ℱ (k + 1) D S) := by
  intro k
  induction k with
  | zero =>
    exact ⟨fun h ↦ BiasedMakerWins.done (biasedMakerWins_zero_iff.mp h),
      fun h ↦ BiasedMakerWinsAfterBreaker.done (biasedMakerWinsAfterBreaker_zero_iff.mp h)⟩
  | succ k ih =>
    have hM : ∀ {D S : Finset X}, BiasedMakerWins p q B ℱ (k + 1) D S →
        BiasedMakerWins p q B ℱ (k + 2) D S := by
      intro D S hW
      rcases biasedMakerWins_succ_iff.mp hW with hD | ⟨P, hP, hPcard, hne, hNext⟩
      · exact BiasedMakerWins.done hD
      · exact BiasedMakerWins.step P hP hPcard hne (ih.2 hNext)
    have hB : ∀ {D S : Finset X}, BiasedMakerWinsAfterBreaker p q B ℱ (k + 1) D S →
        BiasedMakerWinsAfterBreaker p q B ℱ (k + 2) D S := by
      intro D S hW
      rcases biasedMakerWinsAfterBreaker_iff.mp hW with hD | ⟨hne, hNext⟩
      · exact BiasedMakerWinsAfterBreaker.done hD
      · exact BiasedMakerWinsAfterBreaker.step hne fun Q hQ hQcard ↦ hM (hNext Q hQ hQcard)
    exact ⟨hM, hB⟩

/-- Weakening the move budget preserves `Combinatorics.BiasedMakerWins`. -/
theorem BiasedMakerWins.mono_k {p q : ℕ} {B : Finset X} {ℱ : Set (Finset X)} {k m : ℕ}
    {D S : Finset X} (hkm : k ≤ m) (h : BiasedMakerWins p q B ℱ k D S) :
    BiasedMakerWins p q B ℱ m D S := by
  induction hkm with
  | refl => exact h
  | @step m _ ih => exact (biasedMakerWins_mono_succ_aux m).1 ih

/-- Weakening the move budget preserves `Combinatorics.BiasedMakerWinsAfterBreaker`. -/
theorem BiasedMakerWinsAfterBreaker.mono_k {p q : ℕ} {B : Finset X} {ℱ : Set (Finset X)}
    {k m : ℕ} {D S : Finset X} (hkm : k ≤ m) (h : BiasedMakerWinsAfterBreaker p q B ℱ k D S) :
    BiasedMakerWinsAfterBreaker p q B ℱ m D S := by
  induction hkm with
  | refl => exact h
  | @step m _ ih => exact (biasedMakerWins_mono_succ_aux m).2 ih

private lemma biasedMakerWins_mono_family_aux {p q : ℕ} {B : Finset X}
    {ℱ₁ ℱ₂ : Set (Finset X)} (hSub : ℱ₁ ⊆ ℱ₂) :
    ∀ k : ℕ,
      (∀ {D S : Finset X}, BiasedMakerWins p q B ℱ₁ k D S →
        BiasedMakerWins p q B ℱ₂ k D S) ∧
      (∀ {D S : Finset X}, BiasedMakerWinsAfterBreaker p q B ℱ₁ k D S →
        BiasedMakerWinsAfterBreaker p q B ℱ₂ k D S) := by
  intro k
  induction k with
  | zero =>
    exact ⟨fun h ↦ BiasedMakerWins.done (hSub (biasedMakerWins_zero_iff.mp h)),
      fun h ↦ BiasedMakerWinsAfterBreaker.done
        (hSub (biasedMakerWinsAfterBreaker_zero_iff.mp h))⟩
  | succ k ih =>
    have hM : ∀ {D S : Finset X}, BiasedMakerWins p q B ℱ₁ (k + 1) D S →
        BiasedMakerWins p q B ℱ₂ (k + 1) D S := by
      intro D S h
      rcases biasedMakerWins_succ_iff.mp h with hD | ⟨P, hP, hPcard, hne, hNext⟩
      · exact BiasedMakerWins.done (hSub hD)
      · exact BiasedMakerWins.step P hP hPcard hne (ih.2 hNext)
    have hB : ∀ {D S : Finset X}, BiasedMakerWinsAfterBreaker p q B ℱ₁ (k + 1) D S →
        BiasedMakerWinsAfterBreaker p q B ℱ₂ (k + 1) D S := by
      intro D S h
      rcases biasedMakerWinsAfterBreaker_iff.mp h with hD | ⟨hne, hNext⟩
      · exact BiasedMakerWinsAfterBreaker.done (hSub hD)
      · exact BiasedMakerWinsAfterBreaker.step hne fun Q hQ hQcard ↦ hM (hNext Q hQ hQcard)
    exact ⟨hM, hB⟩

/-- Enlarging the winning family preserves `Combinatorics.BiasedMakerWins`. -/
theorem BiasedMakerWins.mono_family {p q : ℕ} {B : Finset X} {ℱ₁ ℱ₂ : Set (Finset X)}
    (hSub : ℱ₁ ⊆ ℱ₂) {k : ℕ} {D S : Finset X} (h : BiasedMakerWins p q B ℱ₁ k D S) :
    BiasedMakerWins p q B ℱ₂ k D S :=
  (biasedMakerWins_mono_family_aux hSub k).1 h

/-- Enlarging the winning family preserves `Combinatorics.BiasedMakerWinsAfterBreaker`. -/
theorem BiasedMakerWinsAfterBreaker.mono_family {p q : ℕ} {B : Finset X}
    {ℱ₁ ℱ₂ : Set (Finset X)} (hSub : ℱ₁ ⊆ ℱ₂) {k : ℕ} {D S : Finset X}
    (h : BiasedMakerWinsAfterBreaker p q B ℱ₁ k D S) :
    BiasedMakerWinsAfterBreaker p q B ℱ₂ k D S :=
  (biasedMakerWins_mono_family_aux hSub k).2 h

/-- On an empty board, Maker wins the `(p, q)`-game iff `D ∈ ℱ`. -/
@[simp]
theorem biasedMakerWins_empty_board_iff (p q : ℕ) (ℱ : Set (Finset X)) (k : ℕ)
    (D S : Finset X) : BiasedMakerWins p q (∅ : Finset X) ℱ k D S ↔ D ∈ ℱ := by
  constructor
  · intro h
    cases h with
    | done hd => exact hd
    | step _ _ _ hne _ => simp at hne
  · exact BiasedMakerWins.done

/-- On an empty board, Maker wins after Breaker's turn iff `D ∈ ℱ`. -/
@[simp]
theorem biasedMakerWinsAfterBreaker_empty_board_iff (p q : ℕ) (ℱ : Set (Finset X)) (k : ℕ)
    (D S : Finset X) : BiasedMakerWinsAfterBreaker p q (∅ : Finset X) ℱ k D S ↔ D ∈ ℱ := by
  constructor
  · intro h
    cases h with
    | done hd => exact hd
    | step hne _ => simp at hne
  · exact BiasedMakerWinsAfterBreaker.done

end GamePredicates

/-! ### 2. Continuation Principle, No-Skip Lemma, and Bias Monotonicity -/

section ContinuationAndBias

variable {X : Type*} [DecidableEq X]

omit [DecidableEq X] in
private lemma exists_superset_subset_card_eq {A U : Finset X} (hAU : A ⊆ U) {m : ℕ}
    (hAm : A.card ≤ m) (hmU : m ≤ U.card) :
    ∃ R : Finset X, A ⊆ R ∧ R ⊆ U ∧ R.card = m := by
  classical
  have hDiff : m - A.card ≤ (U \ A).card := by
    rw [Finset.card_sdiff_of_subset hAU]; omega
  obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hDiff
  refine ⟨A ∪ T, Finset.subset_union_left,
    Finset.union_subset hAU (hTsub.trans Finset.sdiff_subset), ?_⟩
  have hDisj : Disjoint A T := Finset.disjoint_left.mpr fun x hxA hxT ↦
    (Finset.mem_sdiff.mp (hTsub hxT)).2 hxA
  rw [Finset.card_union_of_disjoint hDisj, hTcard]
  omega

private lemma biased_continuation_noSkip_aux {p q : ℕ} {B : Finset X} {ℱ : Set (Finset X)}
    (hℱ : IsUpperSet ℱ) :
    ∀ k : ℕ,
      (∀ {D₁ S₁ D₂ S₂ : Finset X}, D₁ ⊆ D₂ → S₂ ⊆ S₁ → D₁ ⊆ B \ S₁ → D₂ ⊆ B \ S₂ →
        BiasedMakerWins p q B ℱ k D₁ S₁ → BiasedMakerWins p q B ℱ k D₂ S₂) ∧
      (∀ {D S : Finset X}, D ⊆ B \ S →
        BiasedMakerWinsAfterBreaker p q B ℱ k D S → BiasedMakerWins p q B ℱ k D S) ∧
      (∀ {D₁ S₁ D₂ S₂ : Finset X}, D₁ ⊆ D₂ → S₂ ⊆ S₁ → D₁ ⊆ B \ S₁ → D₂ ⊆ B \ S₂ →
        BiasedMakerWinsAfterBreaker p q B ℱ k D₁ S₁ →
        BiasedMakerWinsAfterBreaker p q B ℱ k D₂ S₂) := by
  intro k
  induction k with
  | zero =>
    refine ⟨fun hD _ _ _ hW ↦ BiasedMakerWins.done (hℱ hD (biasedMakerWins_zero_iff.mp hW)),
      fun _ hW ↦ BiasedMakerWins.done (biasedMakerWinsAfterBreaker_zero_iff.mp hW),
      fun hD _ _ _ hW ↦
        BiasedMakerWinsAfterBreaker.done (hℱ hD (biasedMakerWinsAfterBreaker_zero_iff.mp hW))⟩
  | succ k ih =>
    have hM : ∀ {D₁ S₁ D₂ S₂ : Finset X}, D₁ ⊆ D₂ → S₂ ⊆ S₁ → D₁ ⊆ B \ S₁ → D₂ ⊆ B \ S₂ →
        BiasedMakerWins p q B ℱ (k + 1) D₁ S₁ → BiasedMakerWins p q B ℱ (k + 1) D₂ S₂ := by
      intro D₁ S₁ D₂ S₂ hD hS hDS₁ hDS₂ hW
      rcases biasedMakerWins_succ_iff.mp hW with hDone | ⟨P₁, hP₁, hP₁card, _, hNext⟩
      · exact BiasedMakerWins.done (hℱ hD hDone)
      · have hP₁B : D₁ ∪ P₁ ⊆ B \ S₁ := Finset.union_subset hDS₁ fun x hx ↦
          let hx' := Finset.mem_sdiff.mp (hP₁ hx)
          Finset.mem_sdiff.mpr ⟨hx'.1, fun hxS ↦ hx'.2 (Finset.mem_union_right _ hxS)⟩
        by_cases hU₂ : (B \ (D₂ ∪ S₂)).Nonempty
        · have hSubU₂ : P₁ \ D₂ ⊆ B \ (D₂ ∪ S₂) := fun x hx ↦ by
            obtain ⟨hxP₁, hxD₂⟩ := Finset.mem_sdiff.mp hx
            have hx' := Finset.mem_sdiff.mp (hP₁ hxP₁)
            refine Finset.mem_sdiff.mpr ⟨hx'.1, fun hU ↦ ?_⟩
            rcases Finset.mem_union.mp hU with hxD₂' | hxS₂
            · exact hxD₂ hxD₂'
            · exact hx'.2 (Finset.mem_union_right _ (hS hxS₂))
          have hCardLe : (P₁ \ D₂).card ≤ min p (B \ (D₂ ∪ S₂)).card := by
            rw [le_min_iff]
            exact ⟨(Finset.card_le_card Finset.sdiff_subset).trans (hP₁card ▸ min_le_left _ _),
              Finset.card_le_card hSubU₂⟩
          obtain ⟨P₂, hP₁P₂, hP₂sub, hP₂card⟩ :=
            exists_superset_subset_card_eq hSubU₂ hCardLe (min_le_right _ _)
          have hDP : D₁ ∪ P₁ ⊆ D₂ ∪ P₂ := fun x hx ↦ by
            rcases Finset.mem_union.mp hx with hxD₁ | hxP₁
            · exact Finset.mem_union_left _ (hD hxD₁)
            · by_cases hxD₂ : x ∈ D₂
              · exact Finset.mem_union_left _ hxD₂
              · exact Finset.mem_union_right _ (hP₁P₂ (Finset.mem_sdiff.mpr ⟨hxP₁, hxD₂⟩))
          have hDP₂ : D₂ ∪ P₂ ⊆ B \ S₂ := Finset.union_subset hDS₂ fun x hx ↦
            let hx' := Finset.mem_sdiff.mp (hP₂sub hx)
            Finset.mem_sdiff.mpr ⟨hx'.1, fun hxS ↦ hx'.2 (Finset.mem_union_right _ hxS)⟩
          exact BiasedMakerWins.step P₂ hP₂sub hP₂card hU₂ (ih.2.2 hDP hS hP₁B hDP₂ hNext)
        · rw [Finset.not_nonempty_iff_eq_empty] at hU₂
          have hDP : D₁ ∪ P₁ ⊆ D₂ := Finset.union_subset hD fun x hx ↦ by
            have hx' := Finset.mem_sdiff.mp (hP₁ hx)
            by_contra hxD₂
            have hxMem : x ∈ B \ (D₂ ∪ S₂) := Finset.mem_sdiff.mpr
              ⟨hx'.1, fun hU ↦ (Finset.mem_union.mp hU).elim hxD₂ fun hxS₂ ↦
                hx'.2 (Finset.mem_union_right _ (hS hxS₂))⟩
            exact Finset.notMem_empty x (hU₂ ▸ hxMem)
          exact (ih.1 hDP hS hP₁B hDS₂ (ih.2.1 hP₁B hNext)).mono_k (Nat.le_succ k)
    have hNS : ∀ {D S : Finset X}, D ⊆ B \ S →
        BiasedMakerWinsAfterBreaker p q B ℱ (k + 1) D S →
        BiasedMakerWins p q B ℱ (k + 1) D S := by
      intro D S hDS hW
      rcases biasedMakerWinsAfterBreaker_iff.mp hW with hDone | ⟨hne, hNext⟩
      · exact BiasedMakerWins.done hDone
      · obtain ⟨Q, hQsub, hQcard⟩ :=
          Finset.exists_subset_card_eq (Nat.min_le_right q (B \ (D ∪ S)).card)
        have hDS' : D ⊆ B \ (S ∪ Q) := fun x hx ↦ by
          have hx' := Finset.mem_sdiff.mp (hDS hx)
          refine Finset.mem_sdiff.mpr ⟨hx'.1, fun hU ↦ ?_⟩
          rcases Finset.mem_union.mp hU with hxS | hxQ
          · exact hx'.2 hxS
          · exact (Finset.mem_sdiff.mp (hQsub hxQ)).2 (Finset.mem_union_left _ hx)
        exact hM subset_rfl Finset.subset_union_left hDS' hDS (hNext Q hQsub hQcard)
    have hB : ∀ {D₁ S₁ D₂ S₂ : Finset X}, D₁ ⊆ D₂ → S₂ ⊆ S₁ → D₁ ⊆ B \ S₁ → D₂ ⊆ B \ S₂ →
        BiasedMakerWinsAfterBreaker p q B ℱ (k + 1) D₁ S₁ →
        BiasedMakerWinsAfterBreaker p q B ℱ (k + 1) D₂ S₂ := by
      intro D₁ S₁ D₂ S₂ hD hS hDS₁ hDS₂ hW
      rcases biasedMakerWinsAfterBreaker_iff.mp hW with hDone | ⟨hne₁, hNext₁⟩
      · exact BiasedMakerWinsAfterBreaker.done (hℱ hD hDone)
      · by_cases hD₂ : D₂ ∈ ℱ
        · exact BiasedMakerWinsAfterBreaker.done hD₂
        · by_cases hU₂ : (B \ (D₂ ∪ S₂)).Nonempty
          · refine BiasedMakerWinsAfterBreaker.step hU₂ fun Q₂ hQ₂sub hQ₂card ↦ ?_
            have hQ₁₀sub : Q₂ ∩ (B \ (D₁ ∪ S₁)) ⊆ B \ (D₁ ∪ S₁) := Finset.inter_subset_right
            have hQ₁₀card : (Q₂ ∩ (B \ (D₁ ∪ S₁))).card ≤ min q (B \ (D₁ ∪ S₁)).card := by
              rw [le_min_iff]
              exact ⟨(Finset.card_le_card Finset.inter_subset_left).trans
                (hQ₂card ▸ min_le_left _ _), Finset.card_le_card hQ₁₀sub⟩
            obtain ⟨Q₁, hQ₁₀Q₁, hQ₁sub, hQ₁card⟩ :=
              exists_superset_subset_card_eq hQ₁₀sub hQ₁₀card (min_le_right _ _)
            have hSQ : S₂ ∪ Q₂ ⊆ S₁ ∪ Q₁ := fun x hx ↦ by
              rcases Finset.mem_union.mp hx with hxS₂ | hxQ₂
              · exact Finset.mem_union_left _ (hS hxS₂)
              · by_cases hxU₁ : x ∈ B \ (D₁ ∪ S₁)
                · exact Finset.mem_union_right _
                    (hQ₁₀Q₁ (Finset.mem_inter.mpr ⟨hxQ₂, hxU₁⟩))
                · have hx' := Finset.mem_sdiff.mp (hQ₂sub hxQ₂)
                  have hxD₁ : x ∉ D₁ := fun h1 ↦ hx'.2 (Finset.mem_union_left _ (hD h1))
                  by_contra hxNot
                  have hxNotS₁ : x ∉ S₁ := fun h1 ↦ hxNot (Finset.mem_union_left _ h1)
                  exact hxU₁ (Finset.mem_sdiff.mpr
                    ⟨hx'.1, fun hU ↦ (Finset.mem_union.mp hU).elim hxD₁ hxNotS₁⟩)
            have hDS₁' : D₁ ⊆ B \ (S₁ ∪ Q₁) := fun x hx ↦ by
              have hx' := Finset.mem_sdiff.mp (hDS₁ hx)
              refine Finset.mem_sdiff.mpr ⟨hx'.1, fun hU ↦ ?_⟩
              rcases Finset.mem_union.mp hU with hxS | hxQ
              · exact hx'.2 hxS
              · exact (Finset.mem_sdiff.mp (hQ₁sub hxQ)).2 (Finset.mem_union_left _ hx)
            have hDS₂' : D₂ ⊆ B \ (S₂ ∪ Q₂) := fun x hx ↦ by
              have hx' := Finset.mem_sdiff.mp (hDS₂ hx)
              refine Finset.mem_sdiff.mpr ⟨hx'.1, fun hU ↦ ?_⟩
              rcases Finset.mem_union.mp hU with hxS | hxQ
              · exact hx'.2 hxS
              · exact (Finset.mem_sdiff.mp (hQ₂sub hxQ)).2 (Finset.mem_union_left _ hx)
            exact hM hD hSQ hDS₁' hDS₂' (hNext₁ Q₁ hQ₁sub hQ₁card)
          · rw [Finset.not_nonempty_iff_eq_empty] at hU₂
            obtain ⟨Q₁, hQ₁sub', hQ₁card⟩ :=
              Finset.exists_subset_card_eq (Nat.min_le_right q (B \ (D₁ ∪ S₁)).card)
            exfalso
            have hSubD₂ : ∀ x ∈ B \ S₁, x ∈ D₂ := fun x hx ↦ by
              have hx' := Finset.mem_sdiff.mp hx
              by_contra hxD₂
              have hxMem : x ∈ B \ (D₂ ∪ S₂) := Finset.mem_sdiff.mpr
                ⟨hx'.1, fun hU ↦ (Finset.mem_union.mp hU).elim hxD₂ fun hxS₂ ↦
                  hx'.2 (hS hxS₂)⟩
              exact Finset.notMem_empty x (hU₂ ▸ hxMem)
            have hW' : BiasedMakerWins p q B ℱ (k + 1) D₁ (S₁ ∪ Q₁) := hNext₁ Q₁ hQ₁sub' hQ₁card
            have hWinD₂ : ∀ j : ℕ, ∀ D S : Finset X, D ⊆ D₂ → S₁ ⊆ S →
                BiasedMakerWins p q B ℱ j D S → D₂ ∈ ℱ := by
              intro j
              induction j using Nat.strong_induction_on with
              | ind j ihj =>
                intro D S hDD₂ hS₁S hWj
                rcases (Nat.eq_zero_or_pos j) with rfl | hj
                · exact hℱ hDD₂ (biasedMakerWins_zero_iff.mp hWj)
                · obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
                  rcases biasedMakerWins_succ_iff.mp hWj with hDj | ⟨P, hP, _, _, hNextj⟩
                  · exact hℱ hDD₂ hDj
                  · have hDPD₂ : D ∪ P ⊆ D₂ := Finset.union_subset hDD₂ fun x hx ↦ by
                      have hx' := Finset.mem_sdiff.mp (hP hx)
                      exact hSubD₂ x (Finset.mem_sdiff.mpr
                        ⟨hx'.1, fun h1 ↦ hx'.2 (Finset.mem_union_right _ (hS₁S h1))⟩)
                    rcases biasedMakerWinsAfterBreaker_iff.mp hNextj with hDj' | ⟨_, hNextj'⟩
                    · exact hℱ hDPD₂ hDj'
                    · obtain ⟨Q, hQsub, hQcard⟩ := Finset.exists_subset_card_eq
                        (Nat.min_le_right q (B \ (D ∪ P ∪ S)).card)
                      exact ihj j' (Nat.lt_succ_self _) (D ∪ P) (S ∪ Q) hDPD₂
                        (hS₁S.trans Finset.subset_union_left) (hNextj' Q hQsub hQcard)
            exact hD₂ (hWinD₂ (k + 1) D₁ (S₁ ∪ Q₁) hD Finset.subset_union_left hW')
    exact ⟨hM, hNS, hB⟩

/-- **Continuation Principle** on Maker's turn for biased Maker–Breaker games. -/
theorem BiasedMakerWins.mono_state {p q : ℕ} {B : Finset X} {ℱ : Set (Finset X)}
    (hℱ : IsUpperSet ℱ) {k : ℕ} {D₁ S₁ D₂ S₂ : Finset X} (hD : D₁ ⊆ D₂) (hS : S₂ ⊆ S₁)
    (hDS₁ : D₁ ⊆ B \ S₁) (hDS₂ : D₂ ⊆ B \ S₂) (h : BiasedMakerWins p q B ℱ k D₁ S₁) :
    BiasedMakerWins p q B ℱ k D₂ S₂ :=
  (biased_continuation_noSkip_aux hℱ k).1 hD hS hDS₁ hDS₂ h

/-- **Continuation Principle** on Breaker's turn for biased Maker–Breaker games. -/
theorem BiasedMakerWinsAfterBreaker.mono_state {p q : ℕ} {B : Finset X} {ℱ : Set (Finset X)}
    (hℱ : IsUpperSet ℱ) {k : ℕ} {D₁ S₁ D₂ S₂ : Finset X} (hD : D₁ ⊆ D₂) (hS : S₂ ⊆ S₁)
    (hDS₁ : D₁ ⊆ B \ S₁) (hDS₂ : D₂ ⊆ B \ S₂)
    (h : BiasedMakerWinsAfterBreaker p q B ℱ k D₁ S₁) :
    BiasedMakerWinsAfterBreaker p q B ℱ k D₂ S₂ :=
  (biased_continuation_noSkip_aux hℱ k).2.2 hD hS hDS₁ hDS₂ h

/-- **No-Skip Lemma** for biased Maker–Breaker games on an upward-closed family. -/
theorem BiasedMakerWinsAfterBreaker.to_biasedMakerWins {p q : ℕ} {B : Finset X}
    {ℱ : Set (Finset X)} (hℱ : IsUpperSet ℱ) {k : ℕ} {D S : Finset X} (hDS : D ⊆ B \ S)
    (h : BiasedMakerWinsAfterBreaker p q B ℱ k D S) : BiasedMakerWins p q B ℱ k D S :=
  (biased_continuation_noSkip_aux hℱ k).2.1 hDS h

private lemma biasedMakerWins_anti_q_aux {p q₁ q₂ : ℕ} (hq : q₁ ≤ q₂) {B : Finset X}
    {ℱ : Set (Finset X)} (hℱ : IsUpperSet ℱ) :
    ∀ k : ℕ,
      (∀ {D S : Finset X}, D ⊆ B \ S → BiasedMakerWins p q₂ B ℱ k D S →
        BiasedMakerWins p q₁ B ℱ k D S) ∧
      (∀ {D S : Finset X}, D ⊆ B \ S → BiasedMakerWinsAfterBreaker p q₂ B ℱ k D S →
        BiasedMakerWinsAfterBreaker p q₁ B ℱ k D S) := by
  intro k
  induction k with
  | zero =>
    exact ⟨fun _ hW ↦ BiasedMakerWins.done (biasedMakerWins_zero_iff.mp hW),
      fun _ hW ↦ BiasedMakerWinsAfterBreaker.done (biasedMakerWinsAfterBreaker_zero_iff.mp hW)⟩
  | succ k ih =>
    have hM : ∀ {D S : Finset X}, D ⊆ B \ S → BiasedMakerWins p q₂ B ℱ (k + 1) D S →
        BiasedMakerWins p q₁ B ℱ (k + 1) D S := by
      intro D S hDS hW
      rcases biasedMakerWins_succ_iff.mp hW with hD | ⟨P, hP, hPcard, hne, hNext⟩
      · exact BiasedMakerWins.done hD
      · have hDP : D ∪ P ⊆ B \ S := Finset.union_subset hDS fun x hx ↦
          let hx' := Finset.mem_sdiff.mp (hP hx)
          Finset.mem_sdiff.mpr ⟨hx'.1, fun hxS ↦ hx'.2 (Finset.mem_union_right _ hxS)⟩
        exact BiasedMakerWins.step P hP hPcard hne (ih.2 hDP hNext)
    have hB : ∀ {D S : Finset X}, D ⊆ B \ S →
        BiasedMakerWinsAfterBreaker p q₂ B ℱ (k + 1) D S →
        BiasedMakerWinsAfterBreaker p q₁ B ℱ (k + 1) D S := by
      intro D S hDS hW
      rcases biasedMakerWinsAfterBreaker_iff.mp hW with hD | ⟨hne, hNext⟩
      · exact BiasedMakerWinsAfterBreaker.done hD
      · refine BiasedMakerWinsAfterBreaker.step hne fun Q₁ hQ₁sub hQ₁card ↦ ?_
        have hCardLe : Q₁.card ≤ min q₂ (B \ (D ∪ S)).card := by
          rw [hQ₁card]; exact min_le_min_right _ hq
        obtain ⟨Q₂, hQ₁Q₂, hQ₂sub, hQ₂card⟩ :=
          exists_superset_subset_card_eq hQ₁sub hCardLe (min_le_right _ _)
        have hDS₁ : D ⊆ B \ (S ∪ Q₁) := fun x hx ↦ by
          have hx' := Finset.mem_sdiff.mp (hDS hx)
          refine Finset.mem_sdiff.mpr ⟨hx'.1, fun hU ↦ ?_⟩
          rcases Finset.mem_union.mp hU with hxS | hxQ
          · exact hx'.2 hxS
          · exact (Finset.mem_sdiff.mp (hQ₁sub hxQ)).2 (Finset.mem_union_left _ hx)
        have hDS₂ : D ⊆ B \ (S ∪ Q₂) := fun x hx ↦ by
          have hx' := Finset.mem_sdiff.mp (hDS hx)
          refine Finset.mem_sdiff.mpr ⟨hx'.1, fun hU ↦ ?_⟩
          rcases Finset.mem_union.mp hU with hxS | hxQ
          · exact hx'.2 hxS
          · exact (Finset.mem_sdiff.mp (hQ₂sub hxQ)).2 (Finset.mem_union_left _ hx)
        have hW₂ := hNext Q₂ hQ₂sub hQ₂card
        have hW₂' := hW₂.mono_state hℱ subset_rfl (Finset.union_subset_union subset_rfl hQ₁Q₂)
          hDS₂ hDS₁
        exact hM hDS₁ hW₂'
    exact ⟨hM, hB⟩

/-- Decreasing Breaker's bias `q` helps Maker on upward-closed winning families. -/
theorem BiasedMakerWins.anti_q {p q₁ q₂ : ℕ} (hq : q₁ ≤ q₂) {B : Finset X}
    {ℱ : Set (Finset X)} (hℱ : IsUpperSet ℱ) {k : ℕ} {D S : Finset X} (hDS : D ⊆ B \ S)
    (h : BiasedMakerWins p q₂ B ℱ k D S) : BiasedMakerWins p q₁ B ℱ k D S :=
  (biasedMakerWins_anti_q_aux hq hℱ k).1 hDS h

end ContinuationAndBias

/-! ### 3. Winning Predicates and Threshold Bias -/

section ThresholdBias

variable {X : Type*}

/-- Maker has a winning strategy in the `(p, q)`-biased Maker–Breaker game on `B` with winning
family `ℱ`. -/
@[expose] def MakerWinsBiased [DecidableEq X] (p q : ℕ) (B : Finset X) (ℱ : Set (Finset X)) :
    Prop :=
  ∃ k : ℕ, BiasedMakerWins p q B ℱ k ∅ ∅

/-- Definitional unfolding of `Combinatorics.MakerWinsBiased`. -/
theorem makerWinsBiased_def [DecidableEq X] (p q : ℕ) (B : Finset X) (ℱ : Set (Finset X)) :
    MakerWinsBiased p q B ℱ = ∃ k : ℕ, BiasedMakerWins p q B ℱ k ∅ ∅ := rfl

/-- Logical equivalence for `Combinatorics.MakerWinsBiased`. -/
theorem makerWinsBiased_iff [DecidableEq X] {p q : ℕ} {B : Finset X} {ℱ : Set (Finset X)} :
    MakerWinsBiased p q B ℱ ↔ ∃ k : ℕ, BiasedMakerWins p q B ℱ k ∅ ∅ := Iff.rfl

/-- Breaker has a winning strategy in the `(p, q)`-biased Maker–Breaker game on `B` with winning
family `ℱ`. -/
@[expose] def BreakerWinsBiased [DecidableEq X] (p q : ℕ) (B : Finset X) (ℱ : Set (Finset X)) :
    Prop :=
  ∀ k : ℕ, ¬ BiasedMakerWins p q B ℱ k ∅ ∅

/-- Definitional unfolding of `Combinatorics.BreakerWinsBiased`. -/
theorem breakerWinsBiased_def [DecidableEq X] (p q : ℕ) (B : Finset X) (ℱ : Set (Finset X)) :
    BreakerWinsBiased p q B ℱ = ∀ k : ℕ, ¬ BiasedMakerWins p q B ℱ k ∅ ∅ := rfl

/-- Breaker wins iff Maker does not have a winning strategy. -/
theorem breakerWinsBiased_iff_not_makerWinsBiased [DecidableEq X] {p q : ℕ} {B : Finset X}
    {ℱ : Set (Finset X)} : BreakerWinsBiased p q B ℱ ↔ ¬ MakerWinsBiased p q B ℱ := by
  simp [breakerWinsBiased_def, makerWinsBiased_iff]

/-- Increasing Breaker's bias `q` preserves Breaker's winning guarantee for upper-closed
families. -/
theorem BreakerWinsBiased.mono_q [DecidableEq X] {p q₁ q₂ : ℕ} (hq : q₁ ≤ q₂)
    {B : Finset X} {ℱ : Set (Finset X)} (hℱ : IsUpperSet ℱ)
    (h : BreakerWinsBiased p q₁ B ℱ) : BreakerWinsBiased p q₂ B ℱ :=
  fun k hk ↦ h k (hk.anti_q hq hℱ (Finset.empty_subset _))

/-- Enlarging the winning family preserves `Combinatorics.MakerWinsBiased`. -/
theorem MakerWinsBiased.mono_family [DecidableEq X] {p q : ℕ} {B : Finset X}
    {ℱ₁ ℱ₂ : Set (Finset X)} (hSub : ℱ₁ ⊆ ℱ₂) (h : MakerWinsBiased p q B ℱ₁) :
    MakerWinsBiased p q B ℱ₂ :=
  let ⟨k, hk⟩ := h; ⟨k, hk.mono_family hSub⟩

/-- Shrinking the winning family preserves `Combinatorics.BreakerWinsBiased`. -/
theorem BreakerWinsBiased.anti_family [DecidableEq X] {p q : ℕ} {B : Finset X}
    {ℱ₁ ℱ₂ : Set (Finset X)} (hSub : ℱ₁ ⊆ ℱ₂) (h : BreakerWinsBiased p q B ℱ₂) :
    BreakerWinsBiased p q B ℱ₁ :=
  fun k hk ↦ h k (hk.mono_family hSub)

/-- The **threshold bias** `q*(B, ℱ) : ℕ∞` for the `(1, q)`-Maker–Breaker game on `B` with
winning family `ℱ`: the infimum of all positive integer biases `q ≥ 1` for which Breaker has a
winning strategy (equal to `⊤` if Maker wins for every `q ≥ 1`, e.g. when `∅ ∈ ℱ` or a singleton
belongs to `ℱ`). -/
@[expose] noncomputable def thresholdBias [DecidableEq X] (B : Finset X) (ℱ : Set (Finset X)) :
    ℕ∞ :=
  sInf ((Nat.cast : ℕ → ℕ∞) '' {q : ℕ | 1 ≤ q ∧ BreakerWinsBiased 1 q B ℱ})

/-- Definitional unfolding of `Combinatorics.thresholdBias`. -/
theorem thresholdBias_def [DecidableEq X] (B : Finset X) (ℱ : Set (Finset X)) :
    thresholdBias B ℱ =
      sInf ((Nat.cast : ℕ → ℕ∞) '' {q : ℕ | 1 ≤ q ∧ BreakerWinsBiased 1 q B ℱ}) := rfl

/-- If Breaker wins at `1 ≤ q`, then `thresholdBias B ℱ ≤ q`. -/
theorem thresholdBias_le_of_breakerWinsBiased [DecidableEq X] {B : Finset X}
    {ℱ : Set (Finset X)} {q : ℕ} (hq : 1 ≤ q) (h : BreakerWinsBiased 1 q B ℱ) :
    thresholdBias B ℱ ≤ q :=
  sInf_le ⟨q, ⟨hq, h⟩, rfl⟩

/-- If Maker wins at every positive bias below `n`, then `n ≤ thresholdBias B ℱ`. -/
theorem coe_le_thresholdBias_of_forall_lt [DecidableEq X] {B : Finset X} {ℱ : Set (Finset X)}
    {n : ℕ} (h : ∀ q : ℕ, 1 ≤ q → q < n → MakerWinsBiased 1 q B ℱ) :
    (n : ℕ∞) ≤ thresholdBias B ℱ := by
  refine le_sInf ?_
  rintro _ ⟨q, ⟨hq, hB⟩, rfl⟩
  rw [Nat.cast_le]
  by_contra hlt
  push Not at hlt
  exact (breakerWinsBiased_iff_not_makerWinsBiased.mp hB) (h q hq hlt)

/-- On an upward-closed family, Breaker wins at bias `q ≥ 1` iff `thresholdBias B ℱ ≤ q`. -/
theorem thresholdBias_le_iff [DecidableEq X] {B : Finset X} {ℱ : Set (Finset X)}
    (hℱ : IsUpperSet ℱ) {q : ℕ} (hq : 1 ≤ q) :
    thresholdBias B ℱ ≤ q ↔ BreakerWinsBiased 1 q B ℱ := by
  constructor
  · intro hle
    have hne : ((Nat.cast : ℕ → ℕ∞) '' {m : ℕ | 1 ≤ m ∧ BreakerWinsBiased 1 m B ℱ}).Nonempty :=
      Set.ne_empty_iff_nonempty.mp fun h ↦
        (ENat.natCast_lt_top q).not_ge (by simp [thresholdBias_def, h] at hle)
    obtain ⟨m, ⟨_, hm⟩, hmEq⟩ := csInf_mem hne
    exact hm.mono_q (ENat.natCast_le_natCast.mp (hmEq ▸ hle)) hℱ
  · exact thresholdBias_le_of_breakerWinsBiased hq

/-- On an upward-closed family, `thresholdBias B ℱ ≤ q` (`1 ≤ q`) implies Breaker wins at bias
`q`. -/
theorem breakerWinsBiased_of_thresholdBias_le [DecidableEq X] {B : Finset X}
    {ℱ : Set (Finset X)} (hℱ : IsUpperSet ℱ) {q : ℕ} (hq : 1 ≤ q)
    (h : thresholdBias B ℱ ≤ q) : BreakerWinsBiased 1 q B ℱ :=
  (thresholdBias_le_iff hℱ hq).mp h

/-- On an upward-closed family, Maker wins at bias `q ≥ 1` iff `q < thresholdBias B ℱ`. -/
theorem lt_thresholdBias_iff [DecidableEq X] {B : Finset X} {ℱ : Set (Finset X)}
    (hℱ : IsUpperSet ℱ) {q : ℕ} (hq : 1 ≤ q) :
    (q : ℕ∞) < thresholdBias B ℱ ↔ MakerWinsBiased 1 q B ℱ := by
  rw [← not_le, thresholdBias_le_iff hℱ hq, breakerWinsBiased_iff_not_makerWinsBiased, not_not]

/-- The threshold bias is always at least `1`, because the defining infimum ranges only over
positive integers `q ≥ 1`. -/
theorem one_le_thresholdBias [DecidableEq X] (B : Finset X) (ℱ : Set (Finset X)) :
    1 ≤ thresholdBias B ℱ := by
  refine le_sInf ?_
  rintro _ ⟨q, ⟨hq, _⟩, rfl⟩
  exact_mod_cast hq

/-- Monotonicity of `Combinatorics.thresholdBias` in the winning family. -/
theorem thresholdBias_mono_family [DecidableEq X] {B : Finset X} {ℱ₁ ℱ₂ : Set (Finset X)}
    (hSub : ℱ₁ ⊆ ℱ₂) : thresholdBias B ℱ₁ ≤ thresholdBias B ℱ₂ := by
  refine le_sInf ?_
  rintro _ ⟨q, ⟨hq, hB₂⟩, rfl⟩
  exact thresholdBias_le_of_breakerWinsBiased hq (hB₂.anti_family hSub)

/-- If every winning set has cardinality at least `2`, then Breaker wins at any bias `q ≥ B.card`,
so `thresholdBias B ℱ ≤ max 1 B.card < ⊤`. -/
theorem breakerWinsBiased_of_card_le [DecidableEq X] {B : Finset X} {ℱ : Set (Finset X)}
    (hTwo : ∀ W ∈ ℱ, 2 ≤ W.card) {q : ℕ} (hqB : B.card ≤ q) :
    BreakerWinsBiased 1 q B ℱ := by
  intro k hk
  cases k with
  | zero =>
    have h0 := biasedMakerWins_zero_iff.mp hk
    have := hTwo ∅ h0
    simp at this
  | succ k =>
    rcases biasedMakerWins_succ_iff.mp hk with hD | ⟨P, hP, hPcard, hne, hNext⟩
    · have := hTwo ∅ hD; simp at this
    · have hUle : (B \ (∅ ∪ P ∪ ∅)).card ≤ q := by
        calc (B \ (∅ ∪ P ∪ ∅)).card ≤ B.card := Finset.card_le_card Finset.sdiff_subset
          _ ≤ q := hqB
      have hMin : min q (B \ (∅ ∪ P ∪ ∅)).card = (B \ (∅ ∪ P ∪ ∅)).card := min_eq_right hUle
      have hP1 : P.card = 1 := by
        rw [hPcard]
        simp only [Finset.empty_union]
        exact min_eq_left (Finset.card_pos.mpr hne)
      have hDPnot : ∅ ∪ P ∉ ℱ := fun hMem ↦ by
        have := hTwo (∅ ∪ P) hMem
        rw [Finset.empty_union, hP1] at this
        omega
      rcases biasedMakerWinsAfterBreaker_iff.mp hNext with hDone | ⟨hne', hNext'⟩
      · exact hDPnot hDone
      · have hAll := hNext' (B \ (∅ ∪ P ∪ ∅)) Finset.Subset.rfl hMin.symm
        have hEnd : B \ (∅ ∪ P ∪ (∅ ∪ B \ (∅ ∪ P ∪ ∅))) = ∅ := by
          ext x; simp only [Finset.mem_sdiff, Finset.mem_union, Finset.notMem_empty,
            iff_false, not_and, not_or]; tauto
        cases k with
        | zero => exact hDPnot (biasedMakerWins_zero_iff.mp hAll)
        | succ k' =>
          rcases biasedMakerWins_succ_iff.mp hAll with hDone2 | ⟨_, _, _, hne2, _⟩
          · exact hDPnot hDone2
          · rw [hEnd] at hne2; simp at hne2

/-- If every winning set has cardinality at least `2`, the threshold bias is finite and bounded by
`max 1 B.card`. -/
theorem thresholdBias_le_max_one_card [DecidableEq X] {B : Finset X} {ℱ : Set (Finset X)}
    (hTwo : ∀ W ∈ ℱ, 2 ≤ W.card) : thresholdBias B ℱ ≤ (max 1 B.card : ℕ) :=
  thresholdBias_le_of_breakerWinsBiased (le_max_left 1 B.card)
    (breakerWinsBiased_of_card_le hTwo (le_max_right 1 B.card))

/-- If every winning set has cardinality at least `2`, then `thresholdBias B ℱ < ⊤`. -/
theorem thresholdBias_lt_top_of_two_le_card [DecidableEq X] {B : Finset X} {ℱ : Set (Finset X)}
    (hTwo : ∀ W ∈ ℱ, 2 ≤ W.card) : thresholdBias B ℱ < ⊤ :=
  (thresholdBias_le_max_one_card hTwo).trans_lt (ENat.natCast_lt_top _)

end ThresholdBias

/-! ### 4. Bridges to Unbiased `MakerWins`, `Hypergraph`, and Board Embeddings -/

section Bridges

variable {X : Type*} [DecidableEq X]

private lemma biasedMakerWins_one_one_aux {B : Finset X} {ℱ : Set (Finset X)} :
    ∀ k : ℕ,
      (∀ D S : Finset X, BiasedMakerWins 1 1 B ℱ k D S ↔ MakerWins B ℱ k D S) ∧
      (∀ D S : Finset X,
        BiasedMakerWinsAfterBreaker 1 1 B ℱ k D S ↔ MakerWinsAfterBreaker B ℱ k D S) := by
  intro k
  induction k with
  | zero =>
    constructor
    · intro D S; simp [biasedMakerWins_zero_iff, makerWins_zero_iff]
    · intro D S; simp [biasedMakerWinsAfterBreaker_zero_iff, makerWinsAfterBreaker_zero_iff]
  | succ k ih =>
    have hM : ∀ D S : Finset X,
        BiasedMakerWins 1 1 B ℱ (k + 1) D S ↔ MakerWins B ℱ (k + 1) D S := by
      intro D S
      rw [biasedMakerWins_succ_iff, makerWins_succ_iff]
      constructor
      · rintro (hD | ⟨P, hPsub, hPcard, hne, hNext⟩)
        · exact Or.inl hD
        · have hP1 : P.card = 1 := by rw [hPcard]; exact min_eq_left (Finset.card_pos.mpr hne)
          obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hP1
          refine Or.inr ⟨v, hPsub (Finset.mem_singleton_self v), ?_⟩
          have hIns : D ∪ ({v} : Finset X) = insert v D := by ext x; simp
          rw [hIns] at hNext
          exact (ih.2 (insert v D) S).mp hNext
      · rintro (hD | ⟨v, hv, hNext⟩)
        · exact Or.inl hD
        · refine Or.inr ⟨{v}, Finset.singleton_subset_iff.mpr hv, ?_, ⟨v, hv⟩, ?_⟩
          · rw [Finset.card_singleton]; exact (min_eq_left (Finset.card_pos.mpr ⟨v, hv⟩)).symm
          · have hIns : D ∪ ({v} : Finset X) = insert v D := by ext x; simp
            rw [hIns]
            exact (ih.2 (insert v D) S).mpr hNext
    have hB : ∀ D S : Finset X,
        BiasedMakerWinsAfterBreaker 1 1 B ℱ (k + 1) D S ↔
          MakerWinsAfterBreaker B ℱ (k + 1) D S := by
      intro D S
      rw [biasedMakerWinsAfterBreaker_iff, makerWinsAfterBreaker_iff]
      constructor
      · rintro (hD | ⟨hne, hNext⟩)
        · exact Or.inl hD
        · refine Or.inr ⟨hne, fun s hs ↦ ?_⟩
          have hIns : S ∪ ({s} : Finset X) = insert s S := by ext x; simp
          have hCard1 : ({s} : Finset X).card = min 1 (B \ (D ∪ S)).card := by
            rw [Finset.card_singleton]; exact (min_eq_left (Finset.card_pos.mpr ⟨s, hs⟩)).symm
          exact (hM D (insert s S)).mp
            (hIns ▸ hNext {s} (Finset.singleton_subset_iff.mpr hs) hCard1)
      · rintro (hD | ⟨hne, hNext⟩)
        · exact Or.inl hD
        · refine Or.inr ⟨hne, fun Q hQsub hQcard ↦ ?_⟩
          have hQ1 : Q.card = 1 := by rw [hQcard]; exact min_eq_left (Finset.card_pos.mpr hne)
          obtain ⟨s, rfl⟩ := Finset.card_eq_one.mp hQ1
          have hIns : S ∪ ({s} : Finset X) = insert s S := by ext x; simp
          rw [hIns]
          exact (hM D (insert s S)).mpr (hNext s (hQsub (Finset.mem_singleton_self s)))
    exact ⟨hM, hB⟩

/-- In the `(1, 1)` case, `Combinatorics.BiasedMakerWins` agrees with `Combinatorics.MakerWins`.
-/
theorem biasedMakerWins_one_one_iff_makerWins {B : Finset X} {ℱ : Set (Finset X)} {k : ℕ}
    {D S : Finset X} : BiasedMakerWins 1 1 B ℱ k D S ↔ MakerWins B ℱ k D S :=
  (biasedMakerWins_one_one_aux k).1 D S

/-- In the `(1, 1)` case, `Combinatorics.BiasedMakerWinsAfterBreaker` agrees with
`Combinatorics.MakerWinsAfterBreaker`. -/
theorem biasedMakerWinsAfterBreaker_one_one_iff {B : Finset X} {ℱ : Set (Finset X)} {k : ℕ}
    {D S : Finset X} :
    BiasedMakerWinsAfterBreaker 1 1 B ℱ k D S ↔ MakerWinsAfterBreaker B ℱ k D S :=
  (biasedMakerWins_one_one_aux k).2 D S

end Bridges

section MapEmbedding

variable {X Y : Type*} [DecidableEq X] [DecidableEq Y]

omit [DecidableEq Y] in
private lemma biasedMakerWins_empty_finish_map (f : X ↪ Y) {p q : ℕ} {B₁ : Finset X}
    {ℱ₁ : Set (Finset X)} {ℱ₂ : Set (Finset Y)} (hℱ₂ : IsUpperSet ℱ₂)
    (hMap : ∀ D : Finset X, D ∈ ℱ₁ → D.map f ∈ ℱ₂) (D' : Finset Y) (S₁ : Finset X)
    (hFull : ∀ x ∈ B₁ \ S₁, f x ∈ D') :
    ∀ j : ℕ, ∀ D S : Finset X, D ⊆ B₁ \ S → S₁ ⊆ S →
      BiasedMakerWins p q B₁ ℱ₁ j D S → D' ∈ ℱ₂ := by
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro D S hDS hS₁S hW
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · have hWin := hMap D (biasedMakerWins_zero_iff.mp hW)
      refine hℱ₂ (fun y hy ↦ ?_) hWin
      obtain ⟨x, hxD, rfl⟩ := Finset.mem_map.mp hy
      have hx' := Finset.mem_sdiff.mp (hDS hxD)
      exact hFull x (Finset.mem_sdiff.mpr ⟨hx'.1, fun h1 ↦ hx'.2 (hS₁S h1)⟩)
    · obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
      rcases biasedMakerWins_succ_iff.mp hW with hDone | ⟨P, hP, _, _, hNext⟩
      · have hWin := hMap D hDone
        refine hℱ₂ (fun y hy ↦ ?_) hWin
        obtain ⟨x, hxD, rfl⟩ := Finset.mem_map.mp hy
        have hx' := Finset.mem_sdiff.mp (hDS hxD)
        exact hFull x (Finset.mem_sdiff.mpr ⟨hx'.1, fun h1 ↦ hx'.2 (hS₁S h1)⟩)
      · have hDP : D ∪ P ⊆ B₁ \ S := Finset.union_subset hDS fun x hx ↦
          let hx' := Finset.mem_sdiff.mp (hP hx)
          Finset.mem_sdiff.mpr ⟨hx'.1, fun hxS ↦ hx'.2 (Finset.mem_union_right _ hxS)⟩
        rcases biasedMakerWinsAfterBreaker_iff.mp hNext with hDone' | ⟨_, hNext'⟩
        · have hWin := hMap (D ∪ P) hDone'
          refine hℱ₂ (fun y hy ↦ ?_) hWin
          obtain ⟨x, hxDP, rfl⟩ := Finset.mem_map.mp hy
          have hx' := Finset.mem_sdiff.mp (hDP hxDP)
          exact hFull x (Finset.mem_sdiff.mpr ⟨hx'.1, fun h1 ↦ hx'.2 (hS₁S h1)⟩)
        · obtain ⟨Q, hQsub, hQcard⟩ :=
            Finset.exists_subset_card_eq (Nat.min_le_right q (B₁ \ (D ∪ P ∪ S)).card)
          have hDPQ : D ∪ P ⊆ B₁ \ (S ∪ Q) := fun x hx ↦ by
            have hx' := Finset.mem_sdiff.mp (hDP hx)
            refine Finset.mem_sdiff.mpr ⟨hx'.1, fun hU ↦ ?_⟩
            rcases Finset.mem_union.mp hU with hxS | hxQ
            · exact hx'.2 hxS
            · exact (Finset.mem_sdiff.mp (hQsub hxQ)).2 (Finset.mem_union_left _ hx)
          exact ih j' (Nat.lt_succ_self _) (D ∪ P) (S ∪ Q) hDPQ
            (hS₁S.trans Finset.subset_union_left) (hNext' Q hQsub hQcard)

private lemma biasedMakerWins_map_aux (f : X ↪ Y) {p q : ℕ} {B₁ : Finset X} {B₂ : Finset Y}
    {ℱ₁ : Set (Finset X)} {ℱ₂ : Set (Finset Y)} (hB : B₁.map f ⊆ B₂)
    (hℱ₂ : IsUpperSet ℱ₂) (hMap : ∀ D : Finset X, D ∈ ℱ₁ → D.map f ∈ ℱ₂) :
    ∀ k : ℕ,
      (∀ {D S : Finset X} {D' S' : Finset Y},
        D ⊆ B₁ \ S → D' ⊆ B₂ \ S' → D.map f ⊆ D' → S' ∩ B₁.map f ⊆ S.map f →
        BiasedMakerWins p q B₁ ℱ₁ k D S → BiasedMakerWins p q B₂ ℱ₂ k D' S') ∧
      (∀ {D S : Finset X} {D' S' : Finset Y},
        D ⊆ B₁ \ S → D' ⊆ B₂ \ S' → D.map f ⊆ D' → S' ∩ B₁.map f ⊆ S.map f →
        BiasedMakerWinsAfterBreaker p q B₁ ℱ₁ k D S →
        BiasedMakerWinsAfterBreaker p q B₂ ℱ₂ k D' S') := by
  intro k
  induction k with
  | zero =>
    exact ⟨fun _ _ hD _ hW ↦
        BiasedMakerWins.done (hℱ₂ hD (hMap _ (biasedMakerWins_zero_iff.mp hW))),
      fun _ _ hD _ hW ↦
        BiasedMakerWinsAfterBreaker.done
          (hℱ₂ hD (hMap _ (biasedMakerWinsAfterBreaker_zero_iff.mp hW)))⟩
  | succ k ih =>
    have hM : ∀ {D S : Finset X} {D' S' : Finset Y},
        D ⊆ B₁ \ S → D' ⊆ B₂ \ S' → D.map f ⊆ D' → S' ∩ B₁.map f ⊆ S.map f →
        BiasedMakerWins p q B₁ ℱ₁ (k + 1) D S → BiasedMakerWins p q B₂ ℱ₂ (k + 1) D' S' := by
      intro D S D' S' hDS hDS' hD hS hW
      rcases biasedMakerWins_succ_iff.mp hW with hDone | ⟨P, hPsub, hPcard, _, hNext⟩
      · exact BiasedMakerWins.done (hℱ₂ hD (hMap _ hDone))
      · have hDP : D ∪ P ⊆ B₁ \ S := Finset.union_subset hDS fun x hx ↦
          let hx' := Finset.mem_sdiff.mp (hPsub hx)
          Finset.mem_sdiff.mpr ⟨hx'.1, fun hxS ↦ hx'.2 (Finset.mem_union_right _ hxS)⟩
        by_cases hU' : (B₂ \ (D' ∪ S')).Nonempty
        · have hAsub : P.map f \ D' ⊆ B₂ \ (D' ∪ S') := fun y hy ↦ by
            obtain ⟨hyMap, hyD'⟩ := Finset.mem_sdiff.mp hy
            obtain ⟨x, hxP, rfl⟩ := Finset.mem_map.mp hyMap
            have hxU := Finset.mem_sdiff.mp (hPsub hxP)
            refine Finset.mem_sdiff.mpr ⟨hB (Finset.mem_map_of_mem f hxU.1), fun hU ↦ ?_⟩
            rcases Finset.mem_union.mp hU with hyD'' | hyS'
            · exact hyD' hyD''
            · have hyInter : f x ∈ S' ∩ B₁.map f :=
                Finset.mem_inter.mpr ⟨hyS', Finset.mem_map_of_mem f hxU.1⟩
              obtain ⟨x', hx'S, hx'eq⟩ := Finset.mem_map.mp (hS hyInter)
              exact hxU.2 (Finset.mem_union_right _ (f.injective hx'eq ▸ hx'S))
          have hAcard : (P.map f \ D').card ≤ min p (B₂ \ (D' ∪ S')).card := by
            rw [le_min_iff]
            refine ⟨?_, Finset.card_le_card hAsub⟩
            calc (P.map f \ D').card ≤ (P.map f).card := Finset.card_le_card Finset.sdiff_subset
              _ = P.card := Finset.card_map f
              _ ≤ p := hPcard ▸ min_le_left _ _
          obtain ⟨P', hAP', hP'sub, hP'card⟩ :=
            exists_superset_subset_card_eq hAsub hAcard (min_le_right _ _)
          have hDPmap : (D ∪ P).map f ⊆ D' ∪ P' := fun y hy ↦ by
            obtain ⟨x, hxDP, rfl⟩ := Finset.mem_map.mp hy
            rcases Finset.mem_union.mp hxDP with hxD | hxP
            · exact Finset.mem_union_left _ (hD (Finset.mem_map_of_mem f hxD))
            · by_cases hyD' : f x ∈ D'
              · exact Finset.mem_union_left _ hyD'
              · exact Finset.mem_union_right _
                  (hAP' (Finset.mem_sdiff.mpr ⟨Finset.mem_map_of_mem f hxP, hyD'⟩))
          have hDP' : D' ∪ P' ⊆ B₂ \ S' := Finset.union_subset hDS' fun y hy ↦
            let hy' := Finset.mem_sdiff.mp (hP'sub hy)
            Finset.mem_sdiff.mpr ⟨hy'.1, fun hyS ↦ hy'.2 (Finset.mem_union_right _ hyS)⟩
          exact BiasedMakerWins.step P' hP'sub hP'card hU' (ih.2 hDP hDP' hDPmap hS hNext)
        · rw [Finset.not_nonempty_iff_eq_empty] at hU'
          have hFull : ∀ x ∈ B₁ \ S, f x ∈ D' := fun x hx ↦ by
            have hx' := Finset.mem_sdiff.mp hx
            have hfxB₂ : f x ∈ B₂ := hB (Finset.mem_map_of_mem f hx'.1)
            have hfxNotS' : f x ∉ S' := fun hyS' ↦ by
              obtain ⟨x', hx'S, hx'eq⟩ :=
                Finset.mem_map.mp (hS (Finset.mem_inter.mpr ⟨hyS', Finset.mem_map_of_mem f hx'.1⟩))
              exact hx'.2 (f.injective hx'eq ▸ hx'S)
            by_contra hyD'
            have hyMem : f x ∈ B₂ \ (D' ∪ S') := Finset.mem_sdiff.mpr
              ⟨hfxB₂, fun hU ↦ (Finset.mem_union.mp hU).elim hyD' hfxNotS'⟩
            exact Finset.notMem_empty _ (hU' ▸ hyMem)
          rcases biasedMakerWinsAfterBreaker_iff.mp hNext with hDone' | ⟨_, hNext'⟩
          · have hWin := hMap (D ∪ P) hDone'
            refine BiasedMakerWins.done (hℱ₂ (fun y hy ↦ ?_) hWin)
            obtain ⟨x, hxDP, rfl⟩ := Finset.mem_map.mp hy
            exact hFull x (hDP hxDP)
          · obtain ⟨Q, hQsub, hQcard⟩ :=
              Finset.exists_subset_card_eq (Nat.min_le_right q (B₁ \ (D ∪ P ∪ S)).card)
            have hD'win : D' ∈ ℱ₂ := biasedMakerWins_empty_finish_map f hℱ₂ hMap
              D' S hFull k (D ∪ P) (S ∪ Q)
              (fun x hx ↦ by
                have hx' := Finset.mem_sdiff.mp (hDP hx)
                refine Finset.mem_sdiff.mpr ⟨hx'.1, fun hU ↦ ?_⟩
                rcases Finset.mem_union.mp hU with hxS | hxQ
                · exact hx'.2 hxS
                · exact (Finset.mem_sdiff.mp (hQsub hxQ)).2 (Finset.mem_union_left _ hx))
              Finset.subset_union_left (hNext' Q hQsub hQcard)
            exact BiasedMakerWins.done hD'win
    have hB' : ∀ {D S : Finset X} {D' S' : Finset Y},
        D ⊆ B₁ \ S → D' ⊆ B₂ \ S' → D.map f ⊆ D' → S' ∩ B₁.map f ⊆ S.map f →
        BiasedMakerWinsAfterBreaker p q B₁ ℱ₁ (k + 1) D S →
        BiasedMakerWinsAfterBreaker p q B₂ ℱ₂ (k + 1) D' S' := by
      intro D S D' S' hDS hDS' hD hS hW
      rcases biasedMakerWinsAfterBreaker_iff.mp hW with hDone | ⟨_, hNext⟩
      · exact BiasedMakerWinsAfterBreaker.done (hℱ₂ hD (hMap _ hDone))
      · by_cases hD'win : D' ∈ ℱ₂
        · exact BiasedMakerWinsAfterBreaker.done hD'win
        · by_cases hU' : (B₂ \ (D' ∪ S')).Nonempty
          · refine BiasedMakerWinsAfterBreaker.step hU' fun Q' hQ'sub hQ'card ↦ ?_
            let Q₀ : Finset X := (B₁ \ (D ∪ S)).filter (fun x ↦ f x ∈ Q')
            have hQ₀sub : Q₀ ⊆ B₁ \ (D ∪ S) := Finset.filter_subset _ _
            have hQ₀le : Q₀.card ≤ q := by
              calc Q₀.card = (Q₀.map f).card := (Finset.card_map f).symm
                _ ≤ Q'.card := Finset.card_le_card fun y hy ↦ by
                  obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hy
                  exact (Finset.mem_filter.mp hx).2
                _ ≤ q := hQ'card ▸ min_le_left _ _
            have hQ₀card : Q₀.card ≤ min q (B₁ \ (D ∪ S)).card :=
              le_min hQ₀le (Finset.card_le_card hQ₀sub)
            obtain ⟨Q, hQ₀Q, hQsub, hQcard⟩ :=
              exists_superset_subset_card_eq hQ₀sub hQ₀card (min_le_right _ _)
            have hDS_new : D ⊆ B₁ \ (S ∪ Q) := fun x hx ↦ by
              have hx' := Finset.mem_sdiff.mp (hDS hx)
              refine Finset.mem_sdiff.mpr ⟨hx'.1, fun hU ↦ ?_⟩
              rcases Finset.mem_union.mp hU with hxS | hxQ
              · exact hx'.2 hxS
              · exact (Finset.mem_sdiff.mp (hQsub hxQ)).2 (Finset.mem_union_left _ hx)
            have hDS'_new : D' ⊆ B₂ \ (S' ∪ Q') := fun y hy ↦ by
              have hy' := Finset.mem_sdiff.mp (hDS' hy)
              refine Finset.mem_sdiff.mpr ⟨hy'.1, fun hU ↦ ?_⟩
              rcases Finset.mem_union.mp hU with hyS | hyQ
              · exact hy'.2 hyS
              · exact (Finset.mem_sdiff.mp (hQ'sub hyQ)).2 (Finset.mem_union_left _ hy)
            have hS_new : (S' ∪ Q') ∩ B₁.map f ⊆ (S ∪ Q).map f := fun y hy ↦ by
              obtain ⟨hySQ, hyB₁⟩ := Finset.mem_inter.mp hy
              obtain ⟨x, hxB₁, rfl⟩ := Finset.mem_map.mp hyB₁
              rcases Finset.mem_union.mp hySQ with hyS' | hyQ'
              · have hyInter : f x ∈ S' ∩ B₁.map f :=
                  Finset.mem_inter.mpr ⟨hyS', Finset.mem_map_of_mem f hxB₁⟩
                obtain ⟨x', hx'S, hx'eq⟩ := Finset.mem_map.mp (hS hyInter)
                exact Finset.mem_map_of_mem f (Finset.mem_union_left _ (f.injective hx'eq ▸ hx'S))
              · have hyNotD' : f x ∉ D' := fun hMem ↦
                  (Finset.mem_sdiff.mp (hQ'sub hyQ')).2 (Finset.mem_union_left _ hMem)
                have hxNotD : x ∉ D := fun hxD ↦
                  hyNotD' (hD (Finset.mem_map_of_mem f hxD))
                by_cases hxS : x ∈ S
                · exact Finset.mem_map_of_mem f (Finset.mem_union_left _ hxS)
                · have hxU₁ : x ∈ B₁ \ (D ∪ S) := Finset.mem_sdiff.mpr
                    ⟨hxB₁, fun hU ↦ (Finset.mem_union.mp hU).elim hxNotD hxS⟩
                  exact Finset.mem_map_of_mem f
                    (Finset.mem_union_right _ (hQ₀Q (Finset.mem_filter.mpr ⟨hxU₁, hyQ'⟩)))
            exact hM hDS_new hDS'_new hD hS_new (hNext Q hQsub hQcard)
          · rw [Finset.not_nonempty_iff_eq_empty] at hU'
            exfalso
            have hFull : ∀ x ∈ B₁ \ S, f x ∈ D' := fun x hx ↦ by
              have hx' := Finset.mem_sdiff.mp hx
              have hfxB₂ : f x ∈ B₂ := hB (Finset.mem_map_of_mem f hx'.1)
              have hfxNotS' : f x ∉ S' := fun hyS' ↦ by
                obtain ⟨x', hx'S, hx'eq⟩ :=
                  Finset.mem_map.mp
                    (hS (Finset.mem_inter.mpr ⟨hyS', Finset.mem_map_of_mem f hx'.1⟩))
                exact hx'.2 (f.injective hx'eq ▸ hx'S)
              by_contra hyD'
              have hyMem : f x ∈ B₂ \ (D' ∪ S') := Finset.mem_sdiff.mpr
                ⟨hfxB₂, fun hU ↦ (Finset.mem_union.mp hU).elim hyD' hfxNotS'⟩
              exact Finset.notMem_empty _ (hU' ▸ hyMem)
            obtain ⟨Q, hQsub, hQcard⟩ :=
              Finset.exists_subset_card_eq (Nat.min_le_right q (B₁ \ (D ∪ S)).card)
            have hDS_new : D ⊆ B₁ \ (S ∪ Q) := fun x hx ↦ by
              have hx' := Finset.mem_sdiff.mp (hDS hx)
              refine Finset.mem_sdiff.mpr ⟨hx'.1, fun hU ↦ ?_⟩
              rcases Finset.mem_union.mp hU with hxS | hxQ
              · exact hx'.2 hxS
              · exact (Finset.mem_sdiff.mp (hQsub hxQ)).2 (Finset.mem_union_left _ hx)
            exact hD'win (biasedMakerWins_empty_finish_map f hℱ₂ hMap
              D' S hFull (k + 1) D (S ∪ Q) hDS_new
              Finset.subset_union_left (hNext Q hQsub hQcard))
    exact ⟨hM, hB'⟩

/-- Pushing a Maker winning strategy along an embedding `f : X ↪ Y` into a larger board `B₂`
and upward-closed family `ℱ₂` preserves `Combinatorics.MakerWinsBiased`. -/
theorem MakerWinsBiased.map (f : X ↪ Y) {p q : ℕ} {B₁ : Finset X} {B₂ : Finset Y}
    {ℱ₁ : Set (Finset X)} {ℱ₂ : Set (Finset Y)} (hB : B₁.map f ⊆ B₂) (hℱ₂ : IsUpperSet ℱ₂)
    (hMap : ∀ D : Finset X, D ∈ ℱ₁ → D.map f ∈ ℱ₂) (hWin : MakerWinsBiased p q B₁ ℱ₁) :
    MakerWinsBiased p q B₂ ℱ₂ :=
  let ⟨k, hk⟩ := hWin
  ⟨k, (biasedMakerWins_map_aux f hB hℱ₂ hMap k).1
    (Finset.empty_subset _) (Finset.empty_subset _) (by simp) (by simp) hk⟩

/-- Pulling back a Breaker winning strategy along an embedding `f : X ↪ Y` preserves
`Combinatorics.BreakerWinsBiased`. -/
theorem BreakerWinsBiased.anti_map (f : X ↪ Y) {p q : ℕ} {B₁ : Finset X} {B₂ : Finset Y}
    {ℱ₁ : Set (Finset X)} {ℱ₂ : Set (Finset Y)} (hB : B₁.map f ⊆ B₂) (hℱ₂ : IsUpperSet ℱ₂)
    (hMap : ∀ D : Finset X, D ∈ ℱ₁ → D.map f ∈ ℱ₂) (hWin : BreakerWinsBiased p q B₂ ℱ₂) :
    BreakerWinsBiased p q B₁ ℱ₁ := by
  rw [breakerWinsBiased_iff_not_makerWinsBiased] at hWin ⊢
  exact fun hM ↦ hWin (hM.map f hB hℱ₂ hMap)

/-- Threshold bias is monotone under embeddings `f : X ↪ Y` mapping `B₁` into `B₂` and winning
sets in `ℱ₁` into an upward-closed family `ℱ₂`. -/
theorem thresholdBias_le_of_map (f : X ↪ Y) {B₁ : Finset X} {B₂ : Finset Y}
    {ℱ₁ : Set (Finset X)} {ℱ₂ : Set (Finset Y)} (hB : B₁.map f ⊆ B₂) (hℱ₂ : IsUpperSet ℱ₂)
    (hMap : ∀ D : Finset X, D ∈ ℱ₁ → D.map f ∈ ℱ₂) :
    thresholdBias B₁ ℱ₁ ≤ thresholdBias B₂ ℱ₂ := by
  refine le_sInf ?_
  rintro _ ⟨q, ⟨hq, hB₂⟩, rfl⟩
  exact thresholdBias_le_of_breakerWinsBiased hq (hB₂.anti_map f hB hℱ₂ hMap)

end MapEmbedding

end Combinatorics

namespace Hypergraph

/-- The Maker winning family associated to a hypergraph `H`: all finite subsets `D : Finset V`
containing at least one finite hyperedge `e ∈ E(H)`. -/
@[expose] def makerFamily {V : Type*} (H : Hypergraph V) : Set (Finset V) :=
  {D : Finset V | ∃ e ∈ E(H), e.Finite ∧ e ⊆ (D : Set V)}

/-- Definitional unfolding of `Hypergraph.makerFamily`. -/
theorem makerFamily_def {V : Type*} (H : Hypergraph V) :
    H.makerFamily = {D : Finset V | ∃ e ∈ E(H), e.Finite ∧ e ⊆ (D : Set V)} := rfl

/-- Membership characterization for `Hypergraph.makerFamily`. -/
@[simp, grind =]
theorem mem_makerFamily_iff {V : Type*} {H : Hypergraph V} {D : Finset V} :
    D ∈ H.makerFamily ↔ ∃ e ∈ E(H), e.Finite ∧ e ⊆ (D : Set V) := Iff.rfl

/-- `Hypergraph.makerFamily` is upward closed under finset inclusion. -/
theorem isUpperSet_makerFamily {V : Type*} (H : Hypergraph V) : IsUpperSet H.makerFamily :=
  fun _ _ hSub ⟨e, he, hfin, heD⟩ ↦ ⟨e, he, hfin, heD.trans (Finset.coe_subset.mpr hSub)⟩

end Hypergraph

namespace Combinatorics

/-! ### 5. Strategy Invariant Principles -/

section StrategyInvariants

variable {X : Type*} [DecidableEq X]

/-- **Breaker strategy invariant principle**: if `Inv` holds initially, forbids `D ∈ ℱ`, and
whenever `Inv D S` and Maker makes a legal move `P`, `D ∪ P ∉ ℱ` and Breaker can choose a legal
reply `Q` preserving `Inv`, then Maker cannot win in any number of rounds. -/
theorem not_biasedMakerWins_of_invariant {p q : ℕ} {B : Finset X} {ℱ : Set (Finset X)}
    (Inv : Finset X → Finset X → Prop) {D₀ S₀ : Finset X} (hInv₀ : Inv D₀ S₀)
    (hSafe : ∀ D S : Finset X, Inv D S → D ∉ ℱ)
    (hStep : ∀ D S P : Finset X, Inv D S → P ⊆ B \ (D ∪ S) →
      P.card = min p (B \ (D ∪ S)).card → (B \ (D ∪ S)).Nonempty →
        D ∪ P ∉ ℱ ∧ ((B \ (D ∪ P ∪ S)).Nonempty →
          ∃ Q ⊆ B \ (D ∪ P ∪ S), Q.card = min q (B \ (D ∪ P ∪ S)).card ∧
            Inv (D ∪ P) (S ∪ Q))) :
    ∀ k : ℕ, ¬ BiasedMakerWins p q B ℱ k D₀ S₀ := by
  intro k
  induction k generalizing D₀ S₀ with
  | zero =>
    intro hW
    exact hSafe D₀ S₀ hInv₀ (biasedMakerWins_zero_iff.mp hW)
  | succ k ih =>
    intro hW
    rcases biasedMakerWins_succ_iff.mp hW with hD | ⟨P, hP, hPcard, hne, hNext⟩
    · exact hSafe D₀ S₀ hInv₀ hD
    · obtain ⟨hNotWin, hReply⟩ := hStep D₀ S₀ P hInv₀ hP hPcard hne
      rcases biasedMakerWinsAfterBreaker_iff.mp hNext with hDone | ⟨hne', hNext'⟩
      · exact hNotWin hDone
      · obtain ⟨Q, hQsub, hQcard, hInv'⟩ := hReply hne'
        exact ih hInv' (hNext' Q hQsub hQcard)

private lemma biasedMakerWins_of_invariant_aux {p q : ℕ} (hp : 1 ≤ p) {B : Finset X}
    {ℱ : Set (Finset X)} (Inv : Finset X → Finset X → Prop)
    (hStep : ∀ D S : Finset X, Inv D S → D ∉ ℱ →
      ∃ P ⊆ B \ (D ∪ S), P.card = min p (B \ (D ∪ S)).card ∧ (B \ (D ∪ S)).Nonempty ∧
        (D ∪ P ∈ ℱ ∨ ((B \ (D ∪ P ∪ S)).Nonempty ∧
          ∀ Q ⊆ B \ (D ∪ P ∪ S), Q.card = min q (B \ (D ∪ P ∪ S)).card →
            Inv (D ∪ P) (S ∪ Q)))) :
    ∀ n : ℕ, ∀ D S : Finset X, (B \ (D ∪ S)).card = n → Inv D S →
      BiasedMakerWins p q B ℱ n D S := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro D S hn hInv
    by_cases hD : D ∈ ℱ
    · exact BiasedMakerWins.done hD
    · obtain ⟨P, hPsub, hPcard, hne, hCase⟩ := hStep D S hInv hD
      have hPpos : 0 < P.card := by
        rw [hPcard]
        exact lt_min (by omega) (Finset.card_pos.mpr hne)
      have hnPos : 0 < n := hn ▸ Finset.card_pos.mpr hne
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hnPos.ne'
      refine BiasedMakerWins.step P hPsub hPcard hne ?_
      rcases hCase with hWin | ⟨hne', hNextInv⟩
      · exact BiasedMakerWinsAfterBreaker.done hWin
      · refine BiasedMakerWinsAfterBreaker.step hne' fun Q hQsub hQcard ↦ ?_
        have hCardLt : (B \ (D ∪ P ∪ (S ∪ Q))).card < m.succ := by
          rw [← hn]
          refine Finset.card_lt_card ⟨Finset.sdiff_subset_sdiff subset_rfl ?_, fun hSub ↦ ?_⟩
          · intro x hx
            simp only [Finset.mem_union] at hx ⊢
            tauto
          · obtain ⟨v, hvP⟩ := Finset.card_pos.mp hPpos
            have hvU : v ∈ B \ (D ∪ S) := hPsub hvP
            have hvNot : v ∉ B \ (D ∪ P ∪ (S ∪ Q)) := fun hMem ↦
              (Finset.mem_sdiff.mp hMem).2 (Finset.mem_union_left _ (Finset.mem_union_right _ hvP))
            exact hvNot (hSub hvU)
        have hW' := ih _ hCardLt (D ∪ P) (S ∪ Q) rfl (hNextInv Q hQsub hQcard)
        exact hW'.mono_k (Nat.le_of_lt_succ hCardLt)

/-- **Maker strategy invariant principle**: if `1 ≤ p` and `Inv` allows Maker to select a legal
move `P` that either wins immediately or preserves `Inv` against every legal Breaker reply `Q`,
then Maker wins from `(D₀, S₀)` in at most `|(B \ (D₀ ∪ S₀))|` rounds. -/
theorem biasedMakerWins_of_invariant {p q : ℕ} (hp : 1 ≤ p) {B : Finset X}
    {ℱ : Set (Finset X)} (Inv : Finset X → Finset X → Prop) {D₀ S₀ : Finset X}
    (hInv₀ : Inv D₀ S₀)
    (hStep : ∀ D S : Finset X, Inv D S → D ∉ ℱ →
      ∃ P ⊆ B \ (D ∪ S), P.card = min p (B \ (D ∪ S)).card ∧ (B \ (D ∪ S)).Nonempty ∧
        (D ∪ P ∈ ℱ ∨ ((B \ (D ∪ P ∪ S)).Nonempty ∧
          ∀ Q ⊆ B \ (D ∪ P ∪ S), Q.card = min q (B \ (D ∪ P ∪ S)).card →
            Inv (D ∪ P) (S ∪ Q)))) :
    BiasedMakerWins p q B ℱ (B \ (D₀ ∪ S₀)).card D₀ S₀ :=
  biasedMakerWins_of_invariant_aux hp Inv hStep _ D₀ S₀ rfl hInv₀

end StrategyInvariants

/-! ### 6. Nontrivial Finite Witnesses on `Fin 3` -/

section Witnesses

private def finThreeForkFamily : Set (Finset (Fin 3)) :=
  {D : Finset (Fin 3) | ({0, 1} : Finset (Fin 3)) ⊆ D ∨ ({0, 2} : Finset (Fin 3)) ⊆ D}

private lemma isUpperSet_finThreeForkFamily : IsUpperSet finThreeForkFamily := by
  rintro D D' hSub (h | h)
  · exact Or.inl (h.trans hSub)
  · exact Or.inr (h.trans hSub)

private lemma makerWinsBiased_one_one_finThreeFork :
    MakerWinsBiased 1 1 Finset.univ finThreeForkFamily := by
  refine ⟨2, ?_⟩
  refine BiasedMakerWins.step {0} (by simp) (by decide) (by decide) ?_
  refine BiasedMakerWinsAfterBreaker.step (by decide) fun Q hQsub hQcard ↦ ?_
  have hQcard' : (Finset.univ \ (∅ ∪ ({0} : Finset (Fin 3)) ∪ ∅)).card = 2 := by decide
  have hQ1 : Q.card = 1 := by rw [hQcard, hQcard']; decide
  obtain ⟨s, rfl⟩ := Finset.card_eq_one.mp hQ1
  have hs : s ∈ (Finset.univ : Finset (Fin 3)) \ (∅ ∪ {0} ∪ ∅) :=
    hQsub (Finset.mem_singleton_self s)
  fin_cases s
  · simp at hs
  · refine BiasedMakerWins.step {2} ?_ (by decide) ?_ (BiasedMakerWinsAfterBreaker.done ?_)
    · intro x hx; obtain rfl := Finset.mem_singleton.mp hx; decide
    · exact ⟨2, by decide⟩
    · exact Or.inr (by decide)
  · refine BiasedMakerWins.step {1} ?_ (by decide) ?_ (BiasedMakerWinsAfterBreaker.done ?_)
    · intro x hx; obtain rfl := Finset.mem_singleton.mp hx; decide
    · exact ⟨1, by decide⟩
    · exact Or.inl (by decide)

private lemma breakerWinsBiased_one_two_finThreeFork :
    BreakerWinsBiased 1 2 Finset.univ finThreeForkFamily := by
  intro k hk
  cases k with
  | zero =>
    have h0 := biasedMakerWins_zero_iff.mp hk
    simp [finThreeForkFamily] at h0
  | succ k =>
    rcases biasedMakerWins_succ_iff.mp hk with hDone | ⟨P, _, hPcard, _, hNext⟩
    · simp [finThreeForkFamily] at hDone
    · have hP1 : P.card = 1 := by
        rw [hPcard]; simp only [Finset.empty_union]; decide
      obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hP1
      have hNotWin : ∅ ∪ ({v} : Finset (Fin 3)) ∉ finThreeForkFamily := by
        simp only [finThreeForkFamily, Set.mem_ofPred_eq, Finset.empty_union]
        fin_cases v <;> decide
      rcases biasedMakerWinsAfterBreaker_iff.mp hNext with hD | ⟨_, hNext'⟩
      · exact hNotWin hD
      · let Q := (Finset.univ : Finset (Fin 3)) \ (∅ ∪ {v} ∪ ∅)
        have hQcard : Q.card = min 2 (Finset.univ \ (∅ ∪ {v} ∪ ∅)).card := by
          fin_cases v <;> decide
        have hAll := hNext' Q Finset.Subset.rfl hQcard
        have hEnd : (Finset.univ : Finset (Fin 3)) \ (∅ ∪ {v} ∪ (∅ ∪ Q)) = ∅ := by
          ext x; simp [Q]
        cases k with
        | zero => exact hNotWin (biasedMakerWins_zero_iff.mp hAll)
        | succ k' =>
          rcases biasedMakerWins_succ_iff.mp hAll with hDone2 | ⟨_, _, _, hne2, _⟩
          · exact hNotWin hDone2
          · rw [hEnd] at hne2; simp at hne2

/-- Positive threshold bias witness on `Fin 3`: for the fork family
`{D | {0, 1} ⊆ D ∨ {0, 2} ⊆ D}`, Maker wins at bias `q = 1` and Breaker wins at bias `q = 2`,
giving `thresholdBias = 2`. -/
theorem thresholdBias_fin_three_witness :
    thresholdBias (Finset.univ : Finset (Fin 3))
      {D : Finset (Fin 3) | ({0, 1} : Finset (Fin 3)) ⊆ D ∨ ({0, 2} : Finset (Fin 3)) ⊆ D} = 2 := by
  change thresholdBias Finset.univ finThreeForkFamily = (2 : ℕ)
  refine le_antisymm ?_ ?_
  · exact thresholdBias_le_of_breakerWinsBiased (by decide) breakerWinsBiased_one_two_finThreeFork
  · refine coe_le_thresholdBias_of_forall_lt fun q hq1 hq2 ↦ ?_
    obtain rfl : q = 1 := by omega
    exact makerWinsBiased_one_one_finThreeFork

/-- Existence of a nontrivial upward-closed family on `Fin 3` witnessing both positive
(`MakerWinsBiased 1 1`) and negative (`BreakerWinsBiased 1 2`) biased game outcomes with finite
threshold `2`. -/
theorem exists_makerWinsBiased_fin_three_witness :
    ∃ ℱ : Set (Finset (Fin 3)), IsUpperSet ℱ ∧
      thresholdBias Finset.univ ℱ = 2 ∧
      MakerWinsBiased 1 1 Finset.univ ℱ ∧
      BreakerWinsBiased 1 2 Finset.univ ℱ :=
  ⟨finThreeForkFamily, isUpperSet_finThreeForkFamily,
    thresholdBias_fin_three_witness, makerWinsBiased_one_one_finThreeFork,
    breakerWinsBiased_one_two_finThreeFork⟩

end Witnesses

end Combinatorics
