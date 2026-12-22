module

public import PaperLib.Order.CompleteBooleanAlgebra.SikorskiInjectiveCCC.SikorskiCellularityMeasures
public import Mathlib.Order.BooleanSubalgebra

/-!
# Sigma-n-Linked Boolean Algebras

This module develops the basic order-theoretic API for `n`-linked subsets and
`σ`-`n`-linked Boolean algebras, under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

A subset `L` of a Boolean algebra `B` is **`n`-linked** (`BooleanAlgebra.IsNLinked n L`) if every
nonempty finite subset `F ⊆ L` of cardinality at most `n` has nonzero infimum. A Boolean algebra
`B` is **`σ`-`n`-linked** (`BooleanAlgebra.IsSigmaLinked n B`) if its nonzero elements can be
covered by countably many `n`-linked subsets.

## Main Definitions

* `BooleanAlgebra.IsNLinked`: `n`-linkedness of a subset of a Boolean algebra.
* `BooleanAlgebra.IsSigmaLinked`: `σ`-`n`-linkedness of a Boolean algebra.

## Main Results

* `BooleanAlgebra.isNLinked_one_iff`, `BooleanAlgebra.isNLinked_two_iff`: explicit
  characterizations of `1`-linked and `2`-linked subsets.
* `BooleanAlgebra.isNLinked_of_exact_card`: exact-cardinality criterion for `n`-linkedness.
* `BooleanAlgebra.isSigmaLinked_iff_univ_cover_eq_card` and
  `BooleanAlgebra.isSigmaLinked_iff_sdiff_bot_cover_eq_card`: equivalent characterizations of
  `σ`-`n`-linkedness via countable covers with nonvanishing `n`-fold infima.
* `BooleanAlgebra.isSigmaLinked_of_injective_hom`, `BooleanAlgebra.IsSigmaLinked.booleanSubalgebra`,
  and `OrderIso.isSigmaLinked_iff`: heredity under injective bounded lattice homomorphisms,
  Boolean subalgebras, and order isomorphisms.
* `BooleanAlgebra.IsSigmaLinked.to_isBooleanCCC`: every `σ`-`n`-linked Boolean algebra (`2 ≤ n`)
  satisfies the countable chain condition.
* `BooleanAlgebra.isSigmaLinked_of_countable`, `BooleanAlgebra.isSigmaLinked_bool`,
  `BooleanAlgebra.isSigmaLinked_set_nat`, and `BooleanAlgebra.not_isSigmaLinked_set_set_nat`:
  canonical positive and negative witnesses.

## References

* Murray Bell, *Two Boolean algebras with extreme cellular and compactness properties*,
  Canad. J. Math. 35 (1983), no. 5, 824–838 (`MR0735899`).
* Klaas Pieter Hart, *Many subalgebras of $\mathcal{P}(ω)/\mathit{fin}$*, arXiv:2303.08491
  (2023) (source licensed under CC BY 4.0).
-/

public section

universe u v

open scoped Cardinal

namespace BooleanAlgebra

/-! ### 1. `n`-Linked Subsets -/

/-- A subset `L` of a Boolean algebra `B` is **`n`-linked** if every nonempty finite subset
`F ⊆ L` of cardinality at most `n` has nonzero infimum. -/
@[expose]
def IsNLinked (n : ℕ) {B : Type*} [BooleanAlgebra B] (L : Set B) : Prop :=
  ∀ F : Finset B, (F : Set B) ⊆ L → F.Nonempty → F.card ≤ n → F.inf id ≠ ⊥

/-- Unfolding equation for `IsNLinked`. -/
theorem isNLinked_def (n : ℕ) {B : Type*} [BooleanAlgebra B] (L : Set B) :
    IsNLinked n L =
      (∀ F : Finset B, (F : Set B) ⊆ L → F.Nonempty → F.card ≤ n → F.inf id ≠ ⊥) :=
  rfl

/-- Characterization of `IsNLinked`. -/
@[grind =]
theorem isNLinked_iff (n : ℕ) {B : Type*} [BooleanAlgebra B] (L : Set B) :
    IsNLinked n L ↔
      ∀ F : Finset B, (F : Set B) ⊆ L → F.Nonempty → F.card ≤ n → F.inf id ≠ ⊥ :=
  Iff.rfl

/-- Monotonicity of `IsNLinked` in the arity parameter: stronger linkedness implies weaker
linkedness. -/
theorem IsNLinked.mono {m n : ℕ} {B : Type*} [BooleanAlgebra B] {L : Set B}
    (hmn : m ≤ n) (hL : IsNLinked n L) : IsNLinked m L :=
  fun F hFL hne hcard ↦ hL F hFL hne (hcard.trans hmn)

/-- Any subset of an `n`-linked set is `n`-linked. -/
theorem IsNLinked.subset {n : ℕ} {B : Type*} [BooleanAlgebra B] {L₁ L₂ : Set B}
    (hsub : L₁ ⊆ L₂) (hL₂ : IsNLinked n L₂) : IsNLinked n L₁ :=
  fun F hFL₁ hne hcard ↦ hL₂ F (hFL₁.trans hsub) hne hcard

/-- The empty set is `n`-linked for every `n`. -/
theorem isNLinked_empty {n : ℕ} {B : Type*} [BooleanAlgebra B] :
    IsNLinked n (∅ : Set B) := fun F hF hne _ ↦ by
  obtain ⟨x, hx⟩ := hne
  exact False.elim (hF hx)

/-- For `1 ≤ n`, an `n`-linked subset cannot contain `⊥`. -/
theorem IsNLinked.bot_notMem {n : ℕ} {B : Type*} [BooleanAlgebra B] {L : Set B}
    (hn : 1 ≤ n) (hL : IsNLinked n L) : (⊥ : B) ∉ L := fun hbot ↦ by
  have h := hL {⊥} (by simpa using hbot) (Finset.singleton_nonempty ⊥) (by simpa using hn)
  exact h (by simp)

/-- Every singleton of a nonzero element is `n`-linked for every `n`. -/
theorem isNLinked_singleton {n : ℕ} {B : Type*} [BooleanAlgebra B] {x : B} (hx : x ≠ ⊥) :
    IsNLinked n {x} := fun F hF hne _ ↦ by
  have hFx : F = {x} := Finset.eq_singleton_iff_nonempty_unique_mem.mpr
    ⟨hne, fun y hy ↦ by simpa using hF hy⟩
  simpa [hFx] using hx

/-- A subset is `1`-linked if and only if it does not contain `⊥`. -/
theorem isNLinked_one_iff {B : Type*} [BooleanAlgebra B] (L : Set B) :
    IsNLinked 1 L ↔ (⊥ : B) ∉ L := by
  refine ⟨fun hL ↦ hL.bot_notMem le_rfl, fun hbot F hFL hne hcard ↦ ?_⟩
  obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp (le_antisymm hcard (Finset.card_pos.mpr hne))
  have hxL : x ∈ L := hFL (Finset.mem_singleton_self x)
  simpa using fun h : x = ⊥ ↦ hbot (h ▸ hxL)

/-- A subset is `2`-linked if and only if every pair of its elements has nonzero infimum. -/
theorem isNLinked_two_iff {B : Type*} [BooleanAlgebra B] (L : Set B) :
    IsNLinked 2 L ↔ ∀ x ∈ L, ∀ y ∈ L, x ⊓ y ≠ ⊥ := by
  classical
  constructor
  · intro hL x hx y hy
    have hsub : (({x, y} : Finset B) : Set B) ⊆ L := by
      intro z hz
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption
    have hcard : ({x, y} : Finset B).card ≤ 2 := by
      calc ({x, y} : Finset B).card ≤ ({y} : Finset B).card + 1 := Finset.card_insert_le x {y}
        _ = 2 := by simp
    have h := hL {x, y} hsub (Finset.insert_nonempty x {y}) hcard
    simpa [Finset.inf_insert] using h
  · intro hpair F hFL hne hcard
    have hpos : 1 ≤ F.card := Finset.card_pos.mpr hne
    have hcases : F.card = 1 ∨ F.card = 2 := by omega
    rcases hcases with h1 | h2
    · obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp h1
      have hxL : x ∈ L := hFL (Finset.mem_singleton_self x)
      simpa using hpair x hxL x hxL
    · obtain ⟨x, y, -, rfl⟩ := Finset.card_eq_two.mp h2
      have hxL : x ∈ L := hFL (by simp)
      have hyL : y ∈ L := hFL (by simp)
      simpa [Finset.inf_insert] using hpair x hxL y hyL

private theorem exists_finset_supset_card_eq {n : ℕ} {α : Type u} {L : Set α}
    (hcard : (n : Cardinal.{u}) ≤ #L) {F : Finset α} (hFL : (F : Set α) ⊆ L) (hFn : F.card ≤ n) :
    ∃ G : Finset α, F ⊆ G ∧ (G : Set α) ⊆ L ∧ G.card = n := by
  classical
  by_cases hfin : L.Finite
  · let Lfin : Finset α := hfin.toFinset
    have hFLfin : F ⊆ Lfin := fun x hx ↦ hfin.mem_toFinset.mpr (hFL hx)
    have hnL : n ≤ Lfin.card := by
      have hmk : #L = (Lfin.card : Cardinal.{u}) := by
        simpa [Lfin] using Cardinal.mk_coe_finset (s := Lfin)
      have hle : (n : Cardinal.{u}) ≤ (Lfin.card : Cardinal.{u}) := by
        simpa [hmk] using hcard
      exact Nat.cast_le.mp hle
    have hdiff : n - F.card ≤ (Lfin \ F).card := by
      rw [Finset.card_sdiff_of_subset hFLfin]
      exact Nat.sub_le_sub_right hnL F.card
    obtain ⟨H, hHsub, hHcard⟩ := Finset.exists_subset_card_eq hdiff
    refine ⟨F ∪ H, Finset.subset_union_left, ?_, ?_⟩
    · intro x hx
      rcases Finset.mem_union.mp hx with hxF | hxH
      · exact hFL hxF
      · exact hfin.mem_toFinset.mp (Finset.sdiff_subset (hHsub hxH))
    · have hdisj : Disjoint F H :=
        Finset.disjoint_left.mpr fun x hxF hxH ↦ (Finset.mem_sdiff.mp (hHsub hxH)).2 hxF
      rw [Finset.card_union_of_disjoint hdisj, hHcard]
      omega
  · have hinf : (L \ (F : Set α)).Infinite := (Set.not_finite.mp hfin).sdiff F.finite_toSet
    obtain ⟨H, hHsub, hHcard⟩ := hinf.exists_subset_card_eq (n - F.card)
    refine ⟨F ∪ H, Finset.subset_union_left, ?_, ?_⟩
    · intro x hx
      rcases Finset.mem_union.mp hx with hxF | hxH
      · exact hFL hxF
      · exact (hHsub hxH).1
    · have hdisj : Disjoint F H :=
        Finset.disjoint_left.mpr fun x hxF hxH ↦ (hHsub hxH).2 hxF
      rw [Finset.card_union_of_disjoint hdisj, hHcard]
      omega

/-- Exact-cardinality criterion for `n`-linkedness: if `L` has at least `n` elements and every
`n`-element subset of `L` has nonzero infimum, then `L` is `n`-linked. -/
theorem isNLinked_of_exact_card {n : ℕ} {B : Type u} [BooleanAlgebra B] {L : Set B}
    (hcard : (n : Cardinal.{u}) ≤ #L)
    (hexact : ∀ F : Finset B, (F : Set B) ⊆ L → F.card = n → F.inf id ≠ ⊥) :
    IsNLinked n L := by
  intro F hFL _ hFn
  obtain ⟨G, hFG, hGL, hGcard⟩ := exists_finset_supset_card_eq hcard hFL hFn
  have hle : G.inf id ≤ F.inf id := Finset.inf_mono hFG
  intro hbot
  exact hexact G hGL hGcard (le_bot_iff.mp (hbot ▸ hle))

/-! ### 2. `σ`-`n`-Linked Boolean Algebras -/

/-- A Boolean algebra `B` is **`σ`-`n`-linked** if its set of nonzero elements can be covered by
countably many `n`-linked subsets. -/
@[expose]
def IsSigmaLinked (n : ℕ) (B : Type*) [BooleanAlgebra B] : Prop :=
  ∃ L : ℕ → Set B, ({b : B | b ≠ ⊥} ⊆ ⋃ k, L k) ∧ ∀ k : ℕ, IsNLinked n (L k)

/-- Unfolding equation for `IsSigmaLinked`. -/
theorem isSigmaLinked_def (n : ℕ) (B : Type*) [BooleanAlgebra B] :
    IsSigmaLinked n B =
      (∃ L : ℕ → Set B, ({b : B | b ≠ ⊥} ⊆ ⋃ k, L k) ∧ ∀ k : ℕ, IsNLinked n (L k)) :=
  rfl

/-- Characterization of `IsSigmaLinked`. -/
@[grind =]
theorem isSigmaLinked_iff (n : ℕ) (B : Type*) [BooleanAlgebra B] :
    IsSigmaLinked n B ↔
      ∃ L : ℕ → Set B, ({b : B | b ≠ ⊥} ⊆ ⋃ k, L k) ∧ ∀ k : ℕ, IsNLinked n (L k) :=
  Iff.rfl

private theorem isSigmaLinked_of_cover_eq_card {n : ℕ} {B : Type u} [BooleanAlgebra B]
    (M : ℕ → Set B) (hcov : {b : B | b ≠ ⊥} ⊆ ⋃ k, M k)
    (hexact : ∀ k, ∀ F : Finset B, (F : Set B) ⊆ M k → F.card = n → F.inf id ≠ ⊥) :
    IsSigmaLinked n B := by
  classical
  let Lbig : ℕ → Set B := fun k ↦ if (n : Cardinal.{u}) ≤ #(M k) then M k else ∅
  have hLbig : ∀ k, IsNLinked n (Lbig k) := fun k ↦ by
    dsimp only [Lbig]
    split_ifs with h
    · exact isNLinked_of_exact_card h (hexact k)
    · exact isNLinked_empty
  let C : Set B := {b : B | b ≠ ⊥} ∩ ⋃ k ∈ {k : ℕ | #(M k) < (n : Cardinal.{u})}, M k
  have hC_count : C.Countable := by
    refine Set.Countable.mono Set.inter_subset_right ?_
    refine (Set.to_countable _).biUnion fun k hk ↦ ?_
    have hlt : #(M k) < Cardinal.aleph0 := lt_of_lt_of_le hk (Cardinal.natCast_lt_aleph0 (n :=
      n)).le
    exact (Cardinal.mk_set_lt_aleph0_iff.mp hlt).countable
  have hsmall : ∃ Lsmall : ℕ → Set B, (C ⊆ ⋃ k, Lsmall k) ∧ ∀ k, IsNLinked n (Lsmall k) := by
    by_cases hCne : C.Nonempty
    · have : Nonempty C := hCne.to_subtype
      have : Countable C := Set.countable_coe_iff.mp hC_count
      obtain ⟨f, hf⟩ := exists_surjective_nat C
      refine ⟨fun k ↦ {(f k).val}, ?_, fun k ↦ isNLinked_singleton (f k).property.1⟩
      intro x hx
      obtain ⟨k, hk⟩ := hf ⟨x, hx⟩
      exact Set.mem_iUnion.mpr ⟨k, by simp [hk]⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hCne
      exact ⟨fun _ ↦ ∅, by simp [hCne], fun _ ↦ isNLinked_empty⟩
  obtain ⟨Lsmall, hCcov, hLsmall⟩ := hsmall
  let L : ℕ → Set B := fun m ↦ if m % 2 = 0 then Lbig (m / 2) else Lsmall (m / 2)
  refine ⟨L, ?_, fun m ↦ by dsimp only [L]; split_ifs <;> [exact hLbig _; exact hLsmall _]⟩
  intro b hb
  obtain ⟨k, hbk⟩ := Set.mem_iUnion.mp (hcov hb)
  by_cases hcard : (n : Cardinal.{u}) ≤ #(M k)
  · refine Set.mem_iUnion.mpr ⟨2 * k, ?_⟩
    simp [L, Lbig, hcard, hbk]
  · have hbC : b ∈ C := ⟨hb, Set.mem_biUnion (not_le.mp hcard) hbk⟩
    obtain ⟨j, hbj⟩ := Set.mem_iUnion.mp (hCcov hbC)
    refine Set.mem_iUnion.mpr ⟨2 * j + 1, ?_⟩
    have hmod : (2 * j + 1) % 2 ≠ 0 := by omega
    have hdiv : (2 * j + 1) / 2 = j := by omega
    simpa [L, hmod, hdiv] using hbj

/-- For `2 ≤ n`, a Boolean algebra is `σ`-`n`-linked if and only if the whole algebra can be covered
by countably many sets in which every `n`-element subset has nonzero infimum. -/
theorem isSigmaLinked_iff_univ_cover_eq_card {n : ℕ} {B : Type u} [BooleanAlgebra B]
    (hn : 2 ≤ n) :
    IsSigmaLinked n B ↔
      ∃ M : ℕ → Set B, (⋃ k, M k = Set.univ) ∧
        ∀ k, ∀ F : Finset B, (F : Set B) ⊆ M k → F.card = n → F.inf id ≠ ⊥ := by
  constructor
  · rintro ⟨L, hcov, hL⟩
    refine ⟨fun k ↦ match k with | 0 => {⊥} | k + 1 => L k, ?_, ?_⟩
    · refine Set.eq_univ_iff_forall.mpr fun b ↦ ?_
      by_cases hb : b = ⊥
      · exact Set.mem_iUnion.mpr ⟨0, by simp [hb]⟩
      · obtain ⟨k, hbk⟩ := Set.mem_iUnion.mp (hcov hb)
        exact Set.mem_iUnion.mpr ⟨k + 1, hbk⟩
    · rintro (_ | k) F hFM hFcard
      · have hle : F.card ≤ 1 := by
          have hsub : F ⊆ {⊥} := fun x hx ↦ Finset.mem_singleton.mpr (by simpa using hFM hx)
          exact (Finset.card_le_card hsub).trans (by simp)
        omega
      · exact hL k F hFM (Finset.card_pos.mp (by omega)) hFcard.le
  · rintro ⟨M, hcov, hexact⟩
    exact isSigmaLinked_of_cover_eq_card M (hcov ▸ Set.subset_univ _) hexact

/-- For `1 ≤ n`, a Boolean algebra is `σ`-`n`-linked if and only if `{b : B | b ≠ ⊥}` is the
countable union of sets in which every `n`-element subset has nonzero infimum. -/
theorem isSigmaLinked_iff_sdiff_bot_cover_eq_card {n : ℕ} {B : Type u} [BooleanAlgebra B]
    (hn : 1 ≤ n) :
    IsSigmaLinked n B ↔
      ∃ M : ℕ → Set B, (⋃ k, M k = {b : B | b ≠ ⊥}) ∧
        ∀ k, ∀ F : Finset B, (F : Set B) ⊆ M k → F.card = n → F.inf id ≠ ⊥ := by
  constructor
  · rintro ⟨L, hcov, hL⟩
    refine ⟨L, Set.Subset.antisymm ?_ hcov, ?_⟩
    · refine Set.iUnion_subset fun k b hb ↦ ?_
      exact fun hbot ↦ (hL k).bot_notMem hn (hbot ▸ hb)
    · intro k F hFL hFcard
      exact hL k F hFL (Finset.card_pos.mp (by omega)) hFcard.le
  · rintro ⟨M, hcov, hexact⟩
    exact isSigmaLinked_of_cover_eq_card M hcov.symm.subset hexact

/-- Monotonicity of `IsSigmaLinked` in the arity parameter. -/
theorem IsSigmaLinked.mono {m n : ℕ} {B : Type*} [BooleanAlgebra B]
    (hmn : m ≤ n) (hB : IsSigmaLinked n B) : IsSigmaLinked m B := by
  obtain ⟨L, hcov, hL⟩ := hB
  exact ⟨L, hcov, fun k ↦ (hL k).mono hmn⟩

/-- Pullback of `IsSigmaLinked` along an injective bounded lattice homomorphism. -/
theorem isSigmaLinked_of_injective_hom {n : ℕ} {A : Type*} {B : Type*}
    [BooleanAlgebra A] [BooleanAlgebra B] (f : BoundedLatticeHom A B)
    (hf : Function.Injective f) (hB : IsSigmaLinked n B) : IsSigmaLinked n A := by
  classical
  obtain ⟨L, hcov, hL⟩ := hB
  refine ⟨fun k ↦ f ⁻¹' L k, ?_, ?_⟩
  · intro a ha
    have hfa : f a ≠ ⊥ := fun h ↦ ha (hf (h.trans (map_bot f).symm))
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp (hcov hfa)
    exact Set.mem_iUnion.mpr ⟨k, hk⟩
  · intro k F hFL hne hcard
    have hsub : ((F.image f : Finset B) : Set B) ⊆ L k := by
      intro y hy
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hy) with ⟨a, haF, rfl⟩
      exact hFL haF
    have hinf_ne : (F.image f).inf id ≠ ⊥ :=
      hL k (F.image f) hsub (hne.image f) (Finset.card_image_le.trans hcard)
    have hmap : f (F.inf id) = (F.image f).inf id := by
      rw [Finset.inf_image, map_finset_inf]
      rfl
    intro hbot
    exact hinf_ne (by rw [← hmap, hbot, map_bot])

/-- Every Boolean subalgebra of a `σ`-`n`-linked Boolean algebra is `σ`-`n`-linked. -/
theorem IsSigmaLinked.booleanSubalgebra {n : ℕ} {B : Type*} [BooleanAlgebra B]
    (hB : IsSigmaLinked n B) (S : BooleanSubalgebra B) : IsSigmaLinked n S :=
  isSigmaLinked_of_injective_hom S.subtype Subtype.val_injective hB

/-- For `2 ≤ n`, every `σ`-`n`-linked Boolean algebra satisfies the countable chain condition. -/
theorem IsSigmaLinked.to_isBooleanCCC {n : ℕ} {B : Type*} [BooleanAlgebra B]
    (hn : 2 ≤ n) (hB : IsSigmaLinked n B) :
    Order.PataraiaAntimatroidSikorski.IsBooleanCCC B := by
  obtain ⟨L, hcov, hL⟩ := hB.mono hn
  intro D hD
  have hmem : ∀ d : D, ∃ k : ℕ, d.val ∈ L k := fun d ↦
    Set.mem_iUnion.mp (hcov fun hbot ↦ hD.1 (hbot ▸ d.property))
  let φ : D → ℕ := fun d ↦ Classical.choose (hmem d)
  have hφ_inj : Function.Injective φ := fun d₁ d₂ hEq ↦ by
    by_contra hne
    have h1 : d₁.val ∈ L (φ d₁) := Classical.choose_spec (hmem d₁)
    have h2 : d₂.val ∈ L (φ d₁) := hEq ▸ Classical.choose_spec (hmem d₂)
    have hinf : d₁.val ⊓ d₂.val ≠ ⊥ := (isNLinked_two_iff (L (φ d₁))).mp (hL (φ d₁)) _ h1 _ h2
    have hdisj : Disjoint d₁.val d₂.val :=
      hD.2 d₁.property d₂.property fun h ↦ hne (Subtype.ext h)
    exact hinf (disjoint_iff.mp hdisj)
  exact Set.countable_coe_iff.mp hφ_inj.countable

/-! ### 3. Countable Algebras and Canonical Witnesses -/

/-- Every countable Boolean algebra is `σ`-`n`-linked for every `n`. -/
theorem isSigmaLinked_of_countable {n : ℕ} {B : Type*} [BooleanAlgebra B] [Countable B] :
    IsSigmaLinked n B := by
  let S : Set B := {b : B | b ≠ ⊥}
  by_cases hne : S.Nonempty
  · have : Nonempty S := hne.to_subtype
    have : Countable S := inferInstance
    obtain ⟨f, hf⟩ := exists_surjective_nat S
    refine ⟨fun k ↦ {(f k).val}, ?_, fun k ↦ isNLinked_singleton (f k).property⟩
    intro b hb
    obtain ⟨k, hk⟩ := hf ⟨b, hb⟩
    exact Set.mem_iUnion.mpr ⟨k, by simp [hk]⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    exact ⟨fun _ ↦ ∅, by simp [S] at hne; simp [hne], fun _ ↦ isNLinked_empty⟩

/-- Any Boolean algebra that fails to be `σ`-`n`-linked must be infinite. -/
theorem infinite_of_not_isSigmaLinked {n : ℕ} {B : Type*} [BooleanAlgebra B]
    (h : ¬ IsSigmaLinked n B) : Infinite B := by
  by_contra hfin
  rw [not_infinite_iff_finite] at hfin
  exact h isSigmaLinked_of_countable

/-- The two-element Boolean algebra `Bool` is `σ`-`n`-linked for every `n`. -/
theorem isSigmaLinked_bool (n : ℕ) : IsSigmaLinked n Bool :=
  isSigmaLinked_of_countable

/-- The powerset algebra `Set ℕ` is `σ`-`n`-linked for every `n` (via the countable family of
principal ultrafilters `{S : Set ℕ | k ∈ S}`). -/
theorem isSigmaLinked_set_nat (n : ℕ) : IsSigmaLinked n (Set ℕ) := by
  refine ⟨fun k ↦ {S : Set ℕ | k ∈ S}, ?_, ?_⟩
  · intro S hS
    obtain ⟨k, hk⟩ := Set.ne_empty_iff_nonempty.mp hS
    exact Set.mem_iUnion.mpr ⟨k, hk⟩
  · intro k F hFL _ _
    have hle : ({k} : Set ℕ) ≤ F.inf id :=
      Finset.le_inf fun S hS ↦ Set.singleton_subset_iff.mpr (hFL hS)
    intro hbot
    exact (Set.singleton_nonempty k).ne_empty (le_bot_iff.mp (hbot ▸ hle))

/-- For `2 ≤ n`, the double powerset algebra `Set (Set ℕ)` is not `σ`-`n`-linked, witnessed by
the uncountable pairwise disjoint family of singletons `{({x} : Set (Set ℕ)) | x : Set ℕ}`. -/
theorem not_isSigmaLinked_set_set_nat {n : ℕ} (hn : 2 ≤ n) :
    ¬ IsSigmaLinked n (Set (Set ℕ)) := fun h ↦ by
  have hccc : Order.PataraiaAntimatroidSikorski.IsBooleanCCC (Set (Set ℕ)) :=
    h.to_isBooleanCCC hn
  have hcount : Countable (Set ℕ) :=
    hccc.countable_index (fun x : Set ℕ ↦ ({x} : Set (Set ℕ)))
      (fun x ↦ (Set.singleton_nonempty x).ne_empty)
      (fun _ _ hxy ↦ Set.disjoint_singleton.mpr hxy)
  obtain ⟨f, hf⟩ := exists_surjective_nat (Set ℕ)
  exact Function.cantor_surjective f hf

end BooleanAlgebra

namespace OrderIso

/-- Order-isomorphism invariance of `BooleanAlgebra.IsSigmaLinked`. -/
theorem isSigmaLinked_iff {n : ℕ} {A : Type*} {B : Type*}
    [BooleanAlgebra A] [BooleanAlgebra B] (e : A ≃o B) :
    BooleanAlgebra.IsSigmaLinked n A ↔ BooleanAlgebra.IsSigmaLinked n B :=
  ⟨fun hA ↦ BooleanAlgebra.isSigmaLinked_of_injective_hom
      e.symm.toBoundedLatticeHom e.symm.injective hA,
   fun hB ↦ BooleanAlgebra.isSigmaLinked_of_injective_hom
      e.toBoundedLatticeHom e.injective hB⟩

end OrderIso
