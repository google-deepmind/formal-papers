/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.BlockDesign.SteinerTriple

/-!
# Steiner Systems, Supplementary Designs, and Complementary Block Designs

General combinatorial Steiner systems `S(t, k, v)` (`Finset.IsSteinerDesign`) of strength `2 ≤ t`,
supplementary `(v - k)`-uniform block families `Finset.supplementaryBlocks` obtained by point
complementation `β ↦ Finset.univ \ β`, and complementary `k`-uniform block families
`Finset.complementaryBlocks` obtained via `(Finset.univ : Finset V).powersetCard k \ B`.
We establish the strict block-intersection bound `|β₁ ∩ β₂| < t` for `l = 1` designs and Steiner
systems, the bidirectional bridge between `S(2, 3, v)` and `IsSteinerTriple`, involution and block
containment identities yielding supplementary `t`-`(v, v - k, λ')`-designs when `t + k ≤ v` and
complementary `t`-`(v, k, (v - t).choose (k - t) - l)`-designs when `l < (v - t).choose (k - t)`,
functorial transport across `SteinerTriple.Iso`, and concrete `[Nontrivial]` positive and negative
witnesses on `SteinerTriple.fanoBlocks` (`Fin 7`) and `Fin 4`.

All results are proved under standard Lean axioms.

## Main definitions

* `Finset.IsSteinerDesign`: Steiner systems `S(t, k, v)` on finite point types without requiring
  `[DecidableEq V]`.
* `Finset.supplementaryBlocks`: point-complement block family `β ↦ Finset.univ \ β`.
* `Finset.complementaryBlocks`: complementary `k`-uniform block family
  `(Finset.univ : Finset V).powersetCard k \ B`.
* `SteinerTriple.Iso.supplementary`, `SteinerTriple.Iso.complementary`: functorial block-family
  isomorphisms induced on supplementary and complementary block families.

## Main results

* `Finset.IsTDesign.card_inter_lt_of_one`, `Finset.IsSteinerDesign.card_inter_lt`,
  `Finset.isSteinerDesign_two_three_iff_isSteinerTriple`: strict block-intersection bound
  `|β₁ ∩ β₂| < t` and equivalence between `S(2, 3, v)` and `IsSteinerTriple`.
* `Finset.IsTDesign.card_filter_supplementaryBlocks_mul_choose_eq`,
  `Finset.IsTDesign.choose_sub_dvd_mul_choose`, `Finset.IsTDesign.supplementaryBlocks`:
  inclusion-exclusion containment identity, binomial divisibility, and supplementary
  `t`-`(v, v - k, λ')`-design theorem for `t + k ≤ v`.
* `Finset.IsTDesign.card_filter_complementaryBlocks_eq`,
  `Finset.IsTDesign.lt_choose_sub_iff_ne_powersetCard`, `Finset.IsTDesign.complementaryBlocks`:
  non-completeness characterization and complementary `t`-`(v, k, (v - t).choose (k - t) - l)`-
  design theorem.
* `SteinerTriple.Iso.isTDesign_iff`, `SteinerTriple.Iso.isSteinerDesign_iff`: transport of
  `t`-designs and Steiner systems under `SteinerTriple.Iso`.
* `Finset.isSteinerDesign_fanoBlocks`, `Finset.isTDesign_supplementaryBlocks_fanoBlocks`,
  `Finset.isTDesign_complementaryBlocks_fanoBlocks`,
  `Finset.complementaryBlocks_powersetCard_three_fin_four`,
  `Finset.not_isTDesign_complementary_fin_four`, `Finset.not_isTDesign_supplementary_fin_four`,
  `Finset.exists_nontrivial_isSteinerDesign`, `Finset.exists_nontrivial_not_isSteinerDesign`:
  Fano plane (`Fin 7`) positive witnesses and `Fin 4` parameter-sharpness negative witnesses.

## References

* T. Beth, D. Jungnickel, and H. Lenz, *Design Theory*, 2nd ed., Vol. I, Cambridge University
  Press, 1999.
* C. J. Colbourn and J. H. Dinitz (eds.), *Handbook of Combinatorial Designs*, 2nd ed.,
  Chapman & Hall/CRC, 2007.
* D. R. Stinson, *Combinatorial Designs: Constructions and Analysis*, Springer, 2004.
* Qianqian Yan, Junling Zhou, *Infinite Families of Linear Codes Supporting More t-Designs*,
  arXiv:2106.10903 (2021) (source licensed under CC BY 4.0).

## Tags

Steiner system, t-design, supplementary design, complementary design, Fano plane
-/

public section

namespace Finset

section SteinerSystem

variable {V : Type*} [Fintype V]

/-- A finite block family `B : Finset (Finset V)` is a *Steiner system* `S(t, k, v)`
(`Finset.IsSteinerDesign`) if `2 ≤ t` and `B` is a `t`-`(v, k, 1)`-design on `V`. -/
@[expose] def IsSteinerDesign (t k v : ℕ) (B : Finset (Finset V)) : Prop :=
  2 ≤ t ∧ B.IsTDesign t v k 1

/-- Definitional unfolding of `Finset.IsSteinerDesign` without requiring `[DecidableEq V]`. -/
lemma isSteinerDesign_def (t k v : ℕ) (B : Finset (Finset V)) :
    B.IsSteinerDesign t k v ↔ 2 ≤ t ∧ B.IsTDesign t v k 1 := Iff.rfl

/-- Explicit characterization of `Finset.IsSteinerDesign` using `[DecidableEq V]`. -/
lemma isSteinerDesign_iff [DecidableEq V] {t k v : ℕ} {B : Finset (Finset V)} :
    B.IsSteinerDesign t k v ↔
      2 ≤ t ∧ Fintype.card V = v ∧ (∀ β ∈ B, #β = k) ∧
        ∀ T : Finset V, #T = t → #(B.filter (T ⊆ ·)) = 1 := by
  rw [isSteinerDesign_def, isTDesign_iff]
  simp only [Nat.zero_lt_one, true_and]

/-- The strength `t` of a Steiner system `S(t, k, v)` satisfies `2 ≤ t`. -/
lemma IsSteinerDesign.two_le {t k v : ℕ} {B : Finset (Finset V)} (hB : B.IsSteinerDesign t k v) :
    2 ≤ t := hB.1

/-- Every Steiner system `S(t, k, v)` is a `t`-`(v, k, 1)`-design. -/
lemma IsSteinerDesign.isTDesign {t k v : ℕ} {B : Finset (Finset V)}
    (hB : B.IsSteinerDesign t k v) : B.IsTDesign t v k 1 := hB.2

/-- The point carrier `V` of a Steiner system `S(t, k, v)` has cardinality `v`. -/
lemma IsSteinerDesign.card_ground {t k v : ℕ} {B : Finset (Finset V)}
    (hB : B.IsSteinerDesign t k v) : Fintype.card V = v := hB.isTDesign.card_ground

/-- Every block `β ∈ B` of a Steiner system `S(t, k, v)` has cardinality `k`. -/
lemma IsSteinerDesign.card_block {t k v : ℕ} {B : Finset (Finset V)} (hB : B.IsSteinerDesign t k v)
    {β : Finset V} (hβ : β ∈ B) : #β = k := hB.isTDesign.card_block hβ

/-- Every `t`-element subset `T ⊆ V` lies in a unique block of a Steiner system `S(t, k, v)`. -/
lemma IsSteinerDesign.card_filter_subset_eq [DecidableEq V] {t k v : ℕ} {B : Finset (Finset V)}
    (hB : B.IsSteinerDesign t k v) {T : Finset V} (hT : #T = t) : #(B.filter (T ⊆ ·)) = 1 :=
  hB.isTDesign.card_filter_subset_eq hT

/-- In any `t`-`(v, k, 1)`-design, distinct blocks `β₁ ≠ β₂` satisfy `#(β₁ ∩ β₂) < t`. -/
theorem IsTDesign.card_inter_lt_of_one [DecidableEq V] {t v k : ℕ} {B : Finset (Finset V)}
    (hB : B.IsTDesign t v k 1) {β₁ β₂ : Finset V} (h₁ : β₁ ∈ B) (h₂ : β₂ ∈ B)
    (hne : β₁ ≠ β₂) : #(β₁ ∩ β₂) < t := by
  by_contra hle
  obtain ⟨T, hTsub, hTcard⟩ := exists_subset_card_eq (not_lt.mp hle)
  have hsub : {β₁, β₂} ⊆ B.filter (T ⊆ ·) := insert_subset_iff.mpr
    ⟨mem_filter.mpr ⟨h₁, hTsub.trans inter_subset_left⟩,
      singleton_subset_iff.mpr (mem_filter.mpr ⟨h₂, hTsub.trans inter_subset_right⟩)⟩
  have hle_card := card_le_card hsub
  rw [card_pair hne, hB.card_filter_subset_eq hTcard] at hle_card; omega

/-- Distinct blocks `β₁ ≠ β₂` of a Steiner system `S(t, k, v)` intersect in fewer than `t`
points. -/
theorem IsSteinerDesign.card_inter_lt [DecidableEq V] {t k v : ℕ} {B : Finset (Finset V)}
    (hB : B.IsSteinerDesign t k v) {β₁ β₂ : Finset V} (h₁ : β₁ ∈ B) (h₂ : β₂ ∈ B)
    (hne : β₁ ≠ β₂) : #(β₁ ∩ β₂) < t := hB.isTDesign.card_inter_lt_of_one h₁ h₂ hne

/-- A block family `B` is a Steiner system `S(2, 3, v)` iff `Fintype.card V = v` and `B` is a
Steiner triple design. -/
theorem isSteinerDesign_two_three_iff_isSteinerTriple {v : ℕ} {B : Finset (Finset V)} :
    B.IsSteinerDesign 2 3 v ↔ Fintype.card V = v ∧ IsSteinerTriple B := by
  rw [isSteinerDesign_def, ← isBIBD_def, ← SteinerTriple.isSteinerTriple_and_card_eq_iff_isBIBD]
  exact ⟨fun ⟨_, hS, hv⟩ ↦ ⟨hv, hS⟩, fun ⟨hv, hS⟩ ↦ ⟨le_rfl, hS, hv⟩⟩

end SteinerSystem

end Finset

namespace Equiv

variable {V W : Type*} [Fintype V] [Fintype W]

/-- Transporting a Steiner system `S(t, k, v)` along `e : V ≃ W` via `Finset.mapEmbedding` yields
a Steiner system `S(t, k, v)` on `W`. -/
lemma isSteinerDesign_map (e : V ≃ W) {t k v : ℕ} {B : Finset (Finset V)}
    (h : B.IsSteinerDesign t k v) :
    (B.map (Finset.mapEmbedding e.toEmbedding).toEmbedding).IsSteinerDesign t k v :=
  ⟨h.two_le, e.isTDesign_map h.isTDesign⟩

/-- Transporting a block family along `e : V ≃ W` via `Finset.mapEmbedding` preserves and reflects
`Finset.IsSteinerDesign`. -/
@[simp, grind =]
theorem isSteinerDesign_map_iff (e : V ≃ W) {t k v : ℕ} {B : Finset (Finset V)} :
    (B.map (Finset.mapEmbedding e.toEmbedding).toEmbedding).IsSteinerDesign t k v ↔
      B.IsSteinerDesign t k v := by
  rw [Finset.isSteinerDesign_def, Finset.isSteinerDesign_def, e.isTDesign_map_iff]

/-- Transporting a block family along `e : V ≃ W` via `Finset.image` preserves and reflects
`Finset.IsSteinerDesign`. -/
theorem isSteinerDesign_image_iff [DecidableEq W] (e : V ≃ W) {t k v : ℕ}
    {B : Finset (Finset V)} :
    (B.image (fun β ↦ β.map e.toEmbedding)).IsSteinerDesign t k v ↔ B.IsSteinerDesign t k v := by
  rw [Finset.isSteinerDesign_def, Finset.isSteinerDesign_def, e.isTDesign_image_iff]

end Equiv

namespace Finset

section SupplementaryBlocks

variable {V : Type*} [Fintype V]

/-- The *supplementary block family* `B.supplementaryBlocks` of `B : Finset (Finset V)`, formed by
replacing each block `β ∈ B` with its complement `Finset.univ \ β`. -/
@[expose] noncomputable def supplementaryBlocks (B : Finset (Finset V)) : Finset (Finset V) :=
  by classical exact B.image fun β ↦ Finset.univ \ β

/-- Definitional unfolding of `Finset.supplementaryBlocks` using `[DecidableEq V]`. -/
lemma supplementaryBlocks_def [DecidableEq V] (B : Finset (Finset V)) :
    B.supplementaryBlocks = B.image fun β ↦ Finset.univ \ β := by
  classical unfold supplementaryBlocks; congr!

/-- A subset `γ : Finset V` belongs to `B.supplementaryBlocks` iff `Finset.univ \ γ ∈ B`. -/
@[simp, grind =]
lemma mem_supplementaryBlocks [DecidableEq V] {B : Finset (Finset V)} {γ : Finset V} :
    γ ∈ B.supplementaryBlocks ↔ Finset.univ \ γ ∈ B := by
  rw [supplementaryBlocks_def, mem_image]
  refine ⟨?_, fun h ↦ ⟨Finset.univ \ γ, h, sdiff_sdiff_eq_self (subset_univ γ)⟩⟩
  rintro ⟨β, hβ, rfl⟩
  rwa [sdiff_sdiff_eq_self (subset_univ β)]

/-- Existential characterization of membership in `B.supplementaryBlocks`. -/
lemma mem_supplementaryBlocks_iff_exists [DecidableEq V] {B : Finset (Finset V)}
    {γ : Finset V} : γ ∈ B.supplementaryBlocks ↔ ∃ β ∈ B, Finset.univ \ β = γ := by
  rw [supplementaryBlocks_def, mem_image]

/-- Point complementation preserves block-family cardinality: `#B.supplementaryBlocks = #B`. -/
@[simp, grind =]
lemma card_supplementaryBlocks (B : Finset (Finset V)) : #B.supplementaryBlocks = #B := by
  classical
  rw [supplementaryBlocks_def, card_image_of_injOn]
  intro β₁ _ β₂ _ heq
  simpa only [sdiff_sdiff_eq_self (subset_univ β₁), sdiff_sdiff_eq_self (subset_univ β₂)] using
    congrArg (Finset.univ \ ·) heq

/-- Supplementary complementation is an involution:
`B.supplementaryBlocks.supplementaryBlocks = B`. -/
@[simp, grind =]
lemma supplementaryBlocks_supplementaryBlocks (B : Finset (Finset V)) :
    B.supplementaryBlocks.supplementaryBlocks = B := by
  classical ext β; simp [sdiff_sdiff_eq_self (subset_univ β)]

/-- The supplementary block family of `∅` is `∅`. -/
@[simp, grind =]
lemma supplementaryBlocks_empty : (∅ : Finset (Finset V)).supplementaryBlocks = ∅ := by
  classical rw [supplementaryBlocks_def, image_empty]

/-- If `B` is nonempty, then `B.supplementaryBlocks` is nonempty. -/
lemma supplementaryBlocks_nonempty {B : Finset (Finset V)} (hB : B.Nonempty) :
    B.supplementaryBlocks.Nonempty := by rwa [← card_pos, card_supplementaryBlocks, card_pos]

/-- `B.supplementaryBlocks` is nonempty iff `B` is nonempty. -/
@[simp, grind =]
lemma supplementaryBlocks_nonempty_iff (B : Finset (Finset V)) :
    B.supplementaryBlocks.Nonempty ↔ B.Nonempty := by
  simp only [← card_pos, card_supplementaryBlocks]

/-- If `Fintype.card V = v` and every block in `B` has size `k`, then every block in
`B.supplementaryBlocks` has size `v - k`. -/
theorem card_mem_supplementaryBlocks {B : Finset (Finset V)} {v k : ℕ}
    (hV : Fintype.card V = v) (hk : ∀ β ∈ B, #β = k) {γ : Finset V}
    (hγ : γ ∈ B.supplementaryBlocks) : #γ = v - k := by
  classical
  have hmem : Finset.univ \ γ ∈ B := mem_supplementaryBlocks.mp hγ
  calc
    #γ = #(Finset.univ \ (Finset.univ \ γ)) := by rw [sdiff_sdiff_eq_self (subset_univ γ)]
    _ = #(Finset.univ : Finset V) - #(Finset.univ \ γ) := card_sdiff_of_subset (subset_univ _)
    _ = v - k := by rw [card_univ, hV, hk _ hmem]

private lemma sum_neg_one_pow_mul_choose_sub (t v k : ℕ) (htk : t ≤ k) (htv : t ≤ v) :
    ∑ s ∈ range (t + 1), (-1 : ℤ) ^ s * (t.choose s : ℤ) * ((v - s).choose (k - s) : ℤ) =
      ((v - t).choose k : ℤ) := by
  let g : ℕ → ℕ → ℕ → ℤ := fun v' k' s ↦ (-1 : ℤ) ^ s * ((v' - s).choose (k' - s) : ℤ)
  have hg_succ : ∀ v' k' s : ℕ, g v' k' (s + 1) = -g (v' - 1) (k' - 1) s := fun v' k' s ↦ by
    simp only [g, pow_succ', neg_mul, one_mul, Nat.sub_sub, Nat.add_comm 1 s]
  have hstep : ∀ n v' k' : ℕ,
      ∑ s ∈ range (n + 2), ((n + 1).choose s : ℤ) * g v' k' s =
        (∑ s ∈ range (n + 1), (n.choose s : ℤ) * g v' k' s) -
          ∑ s ∈ range (n + 1), (n.choose s : ℤ) * g (v' - 1) (k' - 1) s := by
    intro n v' k'
    rw [sum_range_succ' (fun s ↦ ((n + 1).choose s : ℤ) * g v' k' s)]
    simp only [Nat.choose_zero_right, Nat.cast_one, one_mul]
    have hsplit : ∑ s ∈ range (n + 1), ((n + 1).choose (s + 1) : ℤ) * g v' k' (s + 1) =
        (∑ s ∈ range (n + 1), (n.choose (s + 1) : ℤ) * g v' k' (s + 1)) -
          ∑ s ∈ range (n + 1), (n.choose s : ℤ) * g (v' - 1) (k' - 1) s := by
      rw [sub_eq_add_neg, ← sum_neg_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun s _ ↦ ?_
      rw [Nat.choose_succ_succ n s, Nat.cast_add, add_mul, hg_succ]; ring
    have hcomb : g v' k' 0 + ∑ s ∈ range (n + 1), (n.choose (s + 1) : ℤ) * g v' k' (s + 1) =
        ∑ s ∈ range (n + 1), (n.choose s : ℤ) * g v' k' s := by
      have h0 : g v' k' 0 = (n.choose 0 : ℤ) * g v' k' 0 := by simp
      rw [add_comm, h0, ← sum_range_succ' (fun s ↦ (n.choose s : ℤ) * g v' k' s),
        sum_range_succ (fun s ↦ (n.choose s : ℤ) * g v' k' s)]
      simp [Nat.choose_succ_self]
    rw [hsplit, sub_add_eq_add_sub, add_comm _ (g v' k' 0), hcomb]
  have hmain : ∀ n v' k' : ℕ, n ≤ k' → n ≤ v' →
      ∑ s ∈ range (n + 1), (n.choose s : ℤ) * g v' k' s = ((v' - n).choose k' : ℤ) := by
    intro n
    induction n with
    | zero => intro v' k' _ _; simp [g]
    | succ n ih =>
      intro v' k' hnk hnv
      rw [hstep, ih (v' := v') (k' := k') (by omega) (by omega),
        ih (v' := v' - 1) (k' := k' - 1) (by omega) (by omega)]
      have hpascal := Nat.choose_succ_succ' (v' - (n + 1)) (k' - 1)
      rw [show (v' - (n + 1)) + 1 = v' - n by omega, show (k' - 1) + 1 = k' by omega] at hpascal
      rw [show v' - 1 - n = v' - (n + 1) by omega, hpascal, Nat.cast_add]; ring
  rw [← hmain t v k htk htv]
  refine sum_congr rfl fun s _ ↦ by simp only [g]; ring

private lemma card_filter_supplementaryBlocks_eq_card_filter_disjoint [DecidableEq V]
    (B : Finset (Finset V)) (T : Finset V) :
    #(B.supplementaryBlocks.filter (T ⊆ ·)) = #(B.filter (Disjoint T ·)) := by
  refine Finset.card_bij (fun γ _ ↦ Finset.univ \ γ) ?_ ?_ ?_
  · intro γ hγ
    rw [mem_filter] at hγ ⊢
    exact ⟨mem_supplementaryBlocks.mp hγ.1,
      disjoint_left.mpr fun x hxT hx ↦ (mem_sdiff.mp hx).2 (hγ.2 hxT)⟩
  · intro γ₁ _ γ₂ _ heq
    simpa only [sdiff_sdiff_eq_self (subset_univ γ₁), sdiff_sdiff_eq_self (subset_univ γ₂)] using
      congrArg (Finset.univ \ ·) heq
  · intro β hβ
    rw [mem_filter] at hβ
    refine ⟨Finset.univ \ β, mem_filter.mpr ⟨?_, fun x hxT ↦ ?_⟩,
      sdiff_sdiff_eq_self (subset_univ β)⟩
    · rw [mem_supplementaryBlocks, sdiff_sdiff_eq_self (subset_univ β)]; exact hβ.1
    · exact mem_sdiff.mpr ⟨mem_univ x, disjoint_left.mp hβ.2 hxT⟩

/-- Exact block-containment identity for `B.supplementaryBlocks`: in a `t`-`(v, k, l)`-design,
every `t`-element subset `T ⊆ V` satisfies
`#(B.supplementaryBlocks.filter (T ⊆ ·)) * (v - t).choose (k - t) = l * (v - t).choose k`. -/
theorem IsTDesign.card_filter_supplementaryBlocks_mul_choose_eq [DecidableEq V] {t v k l : ℕ}
    {B : Finset (Finset V)} (hB : B.IsTDesign t v k l) {T : Finset V} (hT : #T = t) :
    #(B.supplementaryBlocks.filter (T ⊆ ·)) * (v - t).choose (k - t) = l * (v - t).choose k := by
  have htv : t ≤ v := by
    rw [← hT, ← hB.card_ground, ← card_univ]; exact card_le_card (subset_univ T)
  have htk : t ≤ k := (hB.le_of_isTDesign htv).1
  rw [card_filter_supplementaryBlocks_eq_card_filter_disjoint]
  have hie : (#(B.filter (Disjoint T ·)) : ℤ) =
      ∑ S ∈ T.powerset, (-1 : ℤ) ^ #S * (#(B.filter (S ⊆ ·)) : ℤ) := by
    calc
      (#(B.filter (Disjoint T ·)) : ℤ)
        = ∑ β ∈ B, if Disjoint T β then (1 : ℤ) else 0 := by rw [card_filter, Nat.cast_sum]; simp
      _ = ∑ β ∈ B, ∑ S ∈ (T ∩ β).powerset, (-1 : ℤ) ^ #S := by
            refine sum_congr rfl fun β _ ↦ ?_
            simp only [sum_powerset_neg_one_pow_card, disjoint_iff_inter_eq_empty]
      _ = ∑ β ∈ B, ∑ S ∈ T.powerset, if S ⊆ β then (-1 : ℤ) ^ #S else 0 := by
            refine sum_congr rfl fun β _ ↦ ?_
            have hpow : (T ∩ β).powerset = T.powerset.filter (· ⊆ β) := by
              ext S; simp only [mem_powerset, mem_filter, subset_inter_iff]
            rw [hpow, sum_filter]
      _ = ∑ S ∈ T.powerset, ∑ β ∈ B, if S ⊆ β then (-1 : ℤ) ^ #S else 0 := sum_comm
      _ = ∑ S ∈ T.powerset, (-1 : ℤ) ^ #S * (#(B.filter (S ⊆ ·)) : ℤ) := by
            refine sum_congr rfl fun S _ ↦ ?_
            rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul, card_filter]
            simp [mul_comm]
  have hmul_nat : ∀ S ∈ T.powerset,
      #(B.filter (S ⊆ ·)) * (v - t).choose (k - t) = l * (v - #S).choose (k - #S) := by
    intro S hS
    set s := #S
    have hst : s ≤ t := hT ▸ card_le_card (mem_powerset.mp hS)
    have hts : t - s ≤ k - s := Nat.sub_le_sub_right htk s
    have hcm := Nat.choose_mul (n := v - s) hts
    rw [show v - s - (t - s) = v - t by omega, show k - s - (t - s) = k - t by omega] at hcm
    have hsub := hB.card_filter_subset_mul_choose_eq (S := S) rfl hst
    refine Nat.eq_of_mul_eq_mul_right (Nat.choose_pos hts) ?_
    calc
      #(B.filter (S ⊆ ·)) * (v - t).choose (k - t) * (k - s).choose (t - s)
        = #(B.filter (S ⊆ ·)) * (k - s).choose (t - s) * (v - t).choose (k - t) := by ring
      _ = l * ((v - s).choose (t - s) * (v - t).choose (k - t)) := by rw [hsub]; ring
      _ = l * (v - s).choose (k - s) * (k - s).choose (t - s) := by rw [← hcm]; ring
  refine Int.ofNat.inj ?_
  calc
    ((#(B.filter (Disjoint T ·)) * (v - t).choose (k - t) : ℕ) : ℤ)
      = (∑ S ∈ T.powerset, (-1 : ℤ) ^ #S * (#(B.filter (S ⊆ ·)) : ℤ)) *
          ((v - t).choose (k - t) : ℤ) := by rw [← hie]; push_cast; rfl
    _ = ∑ S ∈ T.powerset,
          (-1 : ℤ) ^ #S * ((#(B.filter (S ⊆ ·)) * (v - t).choose (k - t) : ℕ) : ℤ) := by
          rw [sum_mul]; refine sum_congr rfl fun S _ ↦ by push_cast; ring
    _ = (l : ℤ) * ∑ S ∈ T.powerset, (-1 : ℤ) ^ #S * ((v - #S).choose (k - #S) : ℤ) := by
          rw [mul_sum]
          refine sum_congr rfl fun S hS ↦ by rw [hmul_nat S hS]; push_cast; ring
    _ = (l : ℤ) * ∑ s ∈ range (t + 1),
          (-1 : ℤ) ^ s * (t.choose s : ℤ) * ((v - s).choose (k - s) : ℤ) := by
          congr 1
          rw [sum_powerset_apply_card (fun s ↦ (-1 : ℤ) ^ s * ((v - s).choose (k - s) : ℤ)), hT]
          refine sum_congr rfl fun s _ ↦ by rw [nsmul_eq_mul]; ring
    _ = ((l * (v - t).choose k : ℕ) : ℤ) := by
          rw [sum_neg_one_pow_mul_choose_sub t v k htk htv]; push_cast; rfl

/-- In any `t`-`(v, k, l)`-design, `(v - t).choose (k - t) ∣ l * (v - t).choose k`. -/
theorem IsTDesign.choose_sub_dvd_mul_choose {t v k l : ℕ} {B : Finset (Finset V)}
    (hB : B.IsTDesign t v k l) : (v - t).choose (k - t) ∣ l * (v - t).choose k := by
  classical
  by_cases htv : t ≤ v
  · have hcard : #(univ : Finset V) = v := by simp [hB.card_ground]
    obtain ⟨T, -, hT⟩ := exists_subset_card_eq (s := (univ : Finset V)) (hcard ▸ htv)
    exact ⟨#(B.supplementaryBlocks.filter (T ⊆ ·)),
      (hB.card_filter_supplementaryBlocks_mul_choose_eq hT).symm.trans (mul_comm _ _)⟩
  · have hvt : v - t = 0 := Nat.sub_eq_zero_of_le (Nat.le_of_not_ge htv)
    by_cases hkt : k ≤ t
    · simp [hvt, Nat.sub_eq_zero_of_le hkt]
    · simp [hvt, Nat.choose_eq_zero_of_lt (show 0 < k by omega)]

/-- In a `t`-`(v, k, l)`-design with `k ≤ v`, every `t`-element subset `T ⊆ V` lies in
`l * (v - t).choose k / (v - t).choose (k - t)` blocks of `B.supplementaryBlocks`. -/
theorem IsTDesign.card_filter_supplementaryBlocks_eq [DecidableEq V] {t v k l : ℕ}
    {B : Finset (Finset V)} (hB : B.IsTDesign t v k l) (hk : k ≤ v) {T : Finset V} (hT : #T = t) :
    #(B.supplementaryBlocks.filter (T ⊆ ·)) =
      l * (v - t).choose k / (v - t).choose (k - t) := by
  have hpos : 0 < (v - t).choose (k - t) := Nat.choose_pos (Nat.sub_le_sub_right hk t)
  rw [← hB.card_filter_supplementaryBlocks_mul_choose_eq hT, Nat.mul_div_cancel _ hpos]

/-- When `t + k ≤ v` in a `t`-`(v, k, l)`-design, the supplementary replication index
`l * (v - t).choose k / (v - t).choose (k - t)` is strictly positive. -/
theorem IsTDesign.supplementaryBlocks_lambda_pos {t v k l : ℕ} {B : Finset (Finset V)}
    (hB : B.IsTDesign t v k l) (htk : t + k ≤ v) :
    0 < l * (v - t).choose k / (v - t).choose (k - t) :=
  Nat.div_pos
    (Nat.le_of_dvd (Nat.mul_pos hB.pos (Nat.choose_pos (by omega))) hB.choose_sub_dvd_mul_choose)
    (Nat.choose_pos (by omega))

/-- **Supplementary `t`-design theorem**: if `B` is a `t`-`(v, k, l)`-design and `t + k ≤ v`, then
`B.supplementaryBlocks` is a
`t`-`(v, v - k, l * (v - t).choose k / (v - t).choose (k - t))`-design. -/
theorem IsTDesign.supplementaryBlocks {t v k l : ℕ} {B : Finset (Finset V)}
    (hB : B.IsTDesign t v k l) (htk : t + k ≤ v) :
    B.supplementaryBlocks.IsTDesign t v (v - k)
      (l * (v - t).choose k / (v - t).choose (k - t)) := by
  classical
  rw [isTDesign_iff]
  refine ⟨hB.card_ground, hB.supplementaryBlocks_lambda_pos htk,
    fun γ hγ ↦ card_mem_supplementaryBlocks hB.card_ground (fun β hβ ↦ hB.card_block hβ) hγ,
    fun T hT ↦ hB.card_filter_supplementaryBlocks_eq (by omega) hT⟩

end SupplementaryBlocks

section ComplementaryBlocks

variable {V : Type*} [Fintype V]

/-- The *complementary `k`-uniform block family* `B.complementaryBlocks k` of
`B : Finset (Finset V)`, formed by removing `B` from `(Finset.univ : Finset V).powersetCard k`. -/
@[expose] noncomputable def complementaryBlocks
    (k : ℕ) (B : Finset (Finset V)) : Finset (Finset V) :=
  by classical exact (Finset.univ : Finset V).powersetCard k \ B

/-- Definitional unfolding of `Finset.complementaryBlocks` using `[DecidableEq V]`. -/
lemma complementaryBlocks_def [DecidableEq V] (k : ℕ) (B : Finset (Finset V)) :
    B.complementaryBlocks k = (Finset.univ : Finset V).powersetCard k \ B := by
  classical unfold complementaryBlocks; congr!

/-- A subset `γ : Finset V` lies in `B.complementaryBlocks k` iff `#γ = k` and `γ ∉ B`. -/
@[simp, grind =]
lemma mem_complementaryBlocks {k : ℕ} {B : Finset (Finset V)} {γ : Finset V} :
    γ ∈ B.complementaryBlocks k ↔ #γ = k ∧ γ ∉ B := by
  classical simp [complementaryBlocks_def, mem_sdiff, mem_powersetCard]

/-- Taking the complementary `k`-uniform family twice on a `k`-uniform block family `B` recovers
`B`. -/
lemma complementaryBlocks_complementaryBlocks {k : ℕ} {B : Finset (Finset V)}
    (hk : ∀ β ∈ B, #β = k) : (B.complementaryBlocks k).complementaryBlocks k = B := by
  classical
  have hsub : B ⊆ (Finset.univ : Finset V).powersetCard k :=
    fun β hβ ↦ mem_powersetCard.mpr ⟨subset_univ β, hk β hβ⟩
  rw [complementaryBlocks_def, complementaryBlocks_def, sdiff_sdiff_eq_self hsub]

/-- For any `k`-uniform block family `B`, `#(B.complementaryBlocks k) = (Fintype.card V).choose k -
#B`. -/
lemma card_complementaryBlocks {k : ℕ} {B : Finset (Finset V)} (hk : ∀ β ∈ B, #β = k) :
    #(B.complementaryBlocks k) = (Fintype.card V).choose k - #B := by
  classical
  have hsub : B ⊆ (Finset.univ : Finset V).powersetCard k :=
    fun β hβ ↦ mem_powersetCard.mpr ⟨subset_univ β, hk β hβ⟩
  rw [complementaryBlocks_def, card_sdiff_of_subset hsub, card_powersetCard, card_univ]

/-- In a `t`-`(v, k, l)`-design `B`, every `t`-element subset `T ⊆ V` lies in
`(v - t).choose (k - t) - l` blocks of `B.complementaryBlocks k`. -/
theorem IsTDesign.card_filter_complementaryBlocks_eq [DecidableEq V] {t v k l : ℕ}
    {B : Finset (Finset V)} (hB : B.IsTDesign t v k l) {T : Finset V} (hT : #T = t) :
    #((B.complementaryBlocks k).filter (T ⊆ ·)) = (v - t).choose (k - t) - l := by
  have htv : t ≤ v := by
    rw [← hT, ← hB.card_ground, ← card_univ]; exact card_le_card (subset_univ T)
  have htk : t ≤ k := (hB.le_of_isTDesign htv).1
  have hBU : B ⊆ (Finset.univ : Finset V).powersetCard k :=
    fun β hβ ↦ mem_powersetCard.mpr ⟨subset_univ β, hB.card_block hβ⟩
  have hfilt : (B.complementaryBlocks k).filter (T ⊆ ·) =
      ((Finset.univ : Finset V).powersetCard k).filter (T ⊆ ·) \ B.filter (T ⊆ ·) := by
    ext γ
    simp only [mem_filter, mem_complementaryBlocks, mem_sdiff, mem_powersetCard, subset_univ,
      true_and]
    tauto
  rw [hfilt, card_sdiff_of_subset (filter_subset_filter _ hBU),
    card_filter_powersetCard_subset T univ k (subset_univ T) (hT ▸ htk), card_univ,
    hB.card_ground, hT, hB.card_filter_subset_eq hT]

/-- In any `t`-`(v, k, l)`-design with `t ≤ v`, `l ≤ (v - t).choose (k - t)`. -/
theorem IsTDesign.le_choose_sub {t v k l : ℕ} {B : Finset (Finset V)}
    (hB : B.IsTDesign t v k l) (htv : t ≤ v) : l ≤ (v - t).choose (k - t) := by
  classical
  have hcard : #(univ : Finset V) = v := by simp [hB.card_ground]
  obtain ⟨T, -, hT⟩ := exists_subset_card_eq (s := (univ : Finset V)) (hcard ▸ htv)
  have htk : t ≤ k := (hB.le_of_isTDesign htv).1
  have hBU : B ⊆ (Finset.univ : Finset V).powersetCard k :=
    fun β hβ ↦ mem_powersetCard.mpr ⟨subset_univ β, hB.card_block hβ⟩
  have hle := card_le_card (filter_subset_filter (T ⊆ ·) hBU)
  rw [hB.card_filter_subset_eq hT,
    card_filter_powersetCard_subset T univ k (subset_univ T) (hT ▸ htk), card_univ,
    hB.card_ground, hT] at hle
  exact hle

/-- In a `t`-`(v, k, l)`-design with `t ≤ v`, the strict bound `l < (v - t).choose (k - t)` holds
iff `B` is not the complete `k`-uniform family `(Finset.univ : Finset V).powersetCard k`. -/
theorem IsTDesign.lt_choose_sub_iff_ne_powersetCard {t v k l : ℕ} {B : Finset (Finset V)}
    (hB : B.IsTDesign t v k l) (htv : t ≤ v) :
    l < (v - t).choose (k - t) ↔ B ≠ (Finset.univ : Finset V).powersetCard k := by
  classical
  have hle := hB.le_choose_sub htv
  have htk : t ≤ k := (hB.le_of_isTDesign htv).1
  have hBU : B ⊆ (Finset.univ : Finset V).powersetCard k :=
    fun β hβ ↦ mem_powersetCard.mpr ⟨subset_univ β, hB.card_block hβ⟩
  have hB_eq : B = (Finset.univ : Finset V).powersetCard k ↔ #B = v.choose k :=
    ⟨fun h ↦ by rw [h, card_powersetCard, card_univ, hB.card_ground],
      fun h ↦ eq_of_subset_of_card_le hBU (by rw [card_powersetCard, card_univ, hB.card_ground, h])⟩
  have hmul : v.choose k * k.choose t = (v - t).choose (k - t) * v.choose t := by
    rw [Nat.choose_mul htk, mul_comm]
  have hcard_eq : #B = v.choose k ↔ l = (v - t).choose (k - t) :=
    calc
      #B = v.choose k ↔ #B * k.choose t = v.choose k * k.choose t :=
        ⟨fun h ↦ by rw [h], fun h ↦ Nat.eq_of_mul_eq_mul_right (Nat.choose_pos htk) h⟩
      _ ↔ l * v.choose t = (v - t).choose (k - t) * v.choose t := by
        rw [hB.card_mul_choose_eq, hmul]
      _ ↔ l = (v - t).choose (k - t) :=
        ⟨fun h ↦ Nat.eq_of_mul_eq_mul_right (Nat.choose_pos htv) h, fun h ↦ by rw [h]⟩
  rw [ne_eq, hB_eq, hcard_eq]; omega

/-- **Complementary `t`-design theorem**: if `B` is a `t`-`(v, k, l)`-design and
`l < (v - t).choose (k - t)`, then `B.complementaryBlocks k` is a
`t`-`(v, k, (v - t).choose (k - t) - l)`-design. -/
theorem IsTDesign.complementaryBlocks {t v k l : ℕ} {B : Finset (Finset V)}
    (hB : B.IsTDesign t v k l) (hl : l < (v - t).choose (k - t)) :
    (B.complementaryBlocks k).IsTDesign t v k ((v - t).choose (k - t) - l) := by
  classical
  rw [isTDesign_iff]
  refine ⟨hB.card_ground, Nat.sub_pos_of_lt hl,
    fun γ hγ ↦ (mem_complementaryBlocks.mp hγ).1,
    fun T hT ↦ hB.card_filter_complementaryBlocks_eq hT⟩

end ComplementaryBlocks

end Finset

namespace SteinerTriple.Iso

open Finset

variable {X Y : Type*} [Fintype X] [Fintype Y]

private lemma map_univ_sdiff [DecidableEq X] [DecidableEq Y] (e : X ≃ Y) (B : Finset X) :
    (Finset.univ \ B).map e.toEmbedding = Finset.univ \ B.map e.toEmbedding := by
  ext y
  simp only [mem_sdiff, mem_univ, mem_map, Equiv.coe_toEmbedding, true_and]
  refine ⟨?_, fun h ↦ ⟨e.symm y, fun hx ↦ h ⟨e.symm y, hx, e.apply_symm_apply y⟩,
    e.apply_symm_apply y⟩⟩
  rintro ⟨x, hx, rfl⟩ ⟨x', hx', hxx'⟩
  exact hx (e.injective hxx' ▸ hx')

/-- A block-family isomorphism `f : SteinerTriple.Iso B₁ B₂` induces a canonical isomorphism
between the supplementary block families `B₁.supplementaryBlocks` and `B₂.supplementaryBlocks`. -/
@[expose] def supplementary {B₁ : Finset (Finset X)} {B₂ : Finset (Finset Y)} (f : Iso B₁ B₂) :
    Iso B₁.supplementaryBlocks B₂.supplementaryBlocks where
  toEquiv := f.toEquiv
  map_mem_iff {B} := by
    classical rw [mem_supplementaryBlocks, mem_supplementaryBlocks, ← map_univ_sdiff, f.map_mem_iff]

/-- The underlying point equivalence of `f.supplementary` is `f.toEquiv`. -/
@[simp] lemma supplementary_toEquiv {B₁ : Finset (Finset X)} {B₂ : Finset (Finset Y)}
    (f : Iso B₁ B₂) : f.supplementary.toEquiv = f.toEquiv := rfl

/-- A block-family isomorphism `f : SteinerTriple.Iso B₁ B₂` induces a canonical isomorphism
between the complementary `k`-uniform block families `B₁.complementaryBlocks k` and
`B₂.complementaryBlocks k`. -/
@[expose] def complementary (k : ℕ) {B₁ : Finset (Finset X)} {B₂ : Finset (Finset Y)}
    (f : Iso B₁ B₂) : Iso (B₁.complementaryBlocks k) (B₂.complementaryBlocks k) where
  toEquiv := f.toEquiv
  map_mem_iff {B} := by
    rw [mem_complementaryBlocks, mem_complementaryBlocks, Finset.card_map, f.map_mem_iff]

/-- The underlying point equivalence of `f.complementary k` is `f.toEquiv`. -/
@[simp] lemma complementary_toEquiv (k : ℕ) {B₁ : Finset (Finset X)} {B₂ : Finset (Finset Y)}
    (f : Iso B₁ B₂) : (f.complementary k).toEquiv = f.toEquiv := rfl

/-- An isomorphism `f : SteinerTriple.Iso B₁ B₂` preserves and reflects `Finset.IsTDesign`. -/
theorem isTDesign_iff {B₁ : Finset (Finset X)} {B₂ : Finset (Finset Y)} (f : Iso B₁ B₂)
    {t v k l : ℕ} : B₁.IsTDesign t v k l ↔ B₂.IsTDesign t v k l := by
  have hmap : B₂ = SteinerTriple.map f.toEquiv B₁ := by
    ext B; rw [SteinerTriple.mem_map_iff, f.symm_map_mem]
  rw [hmap, SteinerTriple.map_def, f.toEquiv.isTDesign_map_iff]

/-- An isomorphism `f : SteinerTriple.Iso B₁ B₂` preserves and reflects `Finset.IsSteinerDesign`. -/
theorem isSteinerDesign_iff {B₁ : Finset (Finset X)} {B₂ : Finset (Finset Y)} (f : Iso B₁ B₂)
    {t k v : ℕ} : B₁.IsSteinerDesign t k v ↔ B₂.IsSteinerDesign t k v := by
  rw [isSteinerDesign_def, isSteinerDesign_def, f.isTDesign_iff]

end SteinerTriple.Iso

namespace Finset

/-- The cyclic Fano plane `SteinerTriple.fanoBlocks` on `Fin 7` is a Steiner system `S(2, 3, 7)`. -/
theorem isSteinerDesign_fanoBlocks : SteinerTriple.fanoBlocks.IsSteinerDesign 2 3 7 :=
  isSteinerDesign_two_three_iff_isSteinerTriple.mpr
    ⟨Fintype.card_fin 7, SteinerTriple.instIsSteinerTripleFanoBlocks⟩

/-- The supplementary block family of `SteinerTriple.fanoBlocks` is a `2`-`(7, 4, 2)`-design. -/
theorem isTDesign_supplementaryBlocks_fanoBlocks :
    SteinerTriple.fanoBlocks.supplementaryBlocks.IsTDesign 2 7 4 2 := by
  convert isSteinerDesign_fanoBlocks.isTDesign.supplementaryBlocks (by decide); decide

/-- The complementary `3`-blocks of `SteinerTriple.fanoBlocks` form a `2`-`(7, 3, 4)`-design. -/
theorem isTDesign_complementaryBlocks_fanoBlocks :
    (SteinerTriple.fanoBlocks.complementaryBlocks 3).IsTDesign 2 7 3 4 := by
  convert isSteinerDesign_fanoBlocks.isTDesign.complementaryBlocks (by decide); decide

/-- The complementary `3`-uniform family of the complete `3`-subset design on `Fin 4` is `∅`. -/
theorem complementaryBlocks_powersetCard_three_fin_four :
    ((univ : Finset (Fin 4)).powersetCard 3).complementaryBlocks 3 = ∅ := by
  rw [complementaryBlocks_def, sdiff_self, bot_eq_empty]

/-- Negative sharpness witness: the complementary `3`-uniform family of the complete `3`-subset
design on `Fin 4` (where `l = 2 = (4 - 2).choose (3 - 2)`) is not a `2`-`(4, 3, l)`-design. -/
theorem not_isTDesign_complementary_fin_four {l : ℕ} :
    ¬ (((univ : Finset (Fin 4)).powersetCard 3).complementaryBlocks 3).IsTDesign 2 4 3 l := by
  rw [complementaryBlocks_powersetCard_three_fin_four]
  exact not_isTDesign_empty_fin_four (by decide)

/-- Negative sharpness witness: the supplementary block family of the complete `3`-subset design on
`Fin 4` (where `t + k = 5 > 4 = v`) is not a `2`-`(4, 1, l)`-design. -/
theorem not_isTDesign_supplementary_fin_four {l : ℕ} :
    ¬ ((univ : Finset (Fin 4)).powersetCard 3).supplementaryBlocks.IsTDesign 2 4 1 l := fun h ↦ by
  have hle := (h.le_of_isTDesign (by decide)).1; omega

/-- Negative `[Nontrivial]` witness separating `Finset.IsSteinerDesign` (`l = 1`) from `2`-designs
with `l = 2`: `(univ : Finset (Fin 4)).powersetCard 3` is not a Steiner system `S(2, 3, 4)`. -/
theorem not_isSteinerDesign_powersetCard_three_fin_four :
    ¬ ((univ : Finset (Fin 4)).powersetCard 3).IsSteinerDesign 2 3 4 := by
  intro h
  have h1 := h.card_filter_subset_eq (T := {0, 1}) (by decide)
  have h2 := isTDesign_powersetCard_three_fin_four.card_filter_subset_eq (T := {0, 1}) (by decide)
  omega

/-- Positive `[Nontrivial]` non-vacuity witness for `Finset.IsSteinerDesign` on `Fin 7`. -/
theorem exists_nontrivial_isSteinerDesign :
    ∃ (V : Type) (_ : Nontrivial V) (_ : Fintype V) (B : Finset (Finset V)),
      B.IsSteinerDesign 2 3 7 :=
  ⟨Fin 7, inferInstance, inferInstance, SteinerTriple.fanoBlocks, isSteinerDesign_fanoBlocks⟩

/-- Negative `[Nontrivial]` non-tautology witness for `Finset.IsSteinerDesign` on `Fin 4`. -/
theorem exists_nontrivial_not_isSteinerDesign :
    ∃ (V : Type) (_ : Nontrivial V) (_ : Fintype V) (B : Finset (Finset V)),
      ¬ B.IsSteinerDesign 2 3 4 :=
  ⟨Fin 4, inferInstance, inferInstance, (univ : Finset (Fin 4)).powersetCard 3,
    not_isSteinerDesign_powersetCard_three_fin_four⟩

end Finset
