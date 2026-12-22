module

public import PaperLib.Order.Lattice.ResiduatedSpectrum.PrimeSpectrum
public import Mathlib.Order.WellFounded

/-!
# Descending Chain Condition, Minimal Prime Filters, and Birkhoff Unique Decomposition

This module develops the descending chain condition, the minimal condition, the filter-system
minimum characterization on meet-semilattices and residuated-lattice filter lattices, existence and
characterization of minimal prime filters over proper filters, and Birkhoff's unique irredundant
join-irreducible decomposition in distributive lattices with bottom and filter lattices.

## Main declarations

- `Order.HasNoInfiniteDescendingChain`, `Order.HasMinimalCondition`,
  `Order.hasNoInfiniteDescendingChain_iff_wellFoundedLT`,
  `Order.hasNoInfiniteDescendingChain_iff_hasMinimalCondition`: equivalence of the descending chain
  condition (absence of infinite strictly descending sequences), `WellFoundedLT`, and the minimal
  condition on preorders and posets.
- `Order.IsMeetFilter`, `Order.tfae_dcc_meetSemilattice`,
  `ResiduatedLattice.RLFilter.wellFoundedLT_iff_filterSystem_hasMinimum`: minimum-element
  characterizations of `WellFoundedLT` via lattice filters and downward-directed subsets on
  meet-semilattices, specialized to filter-systems in `RLFilter L`.
- `ResiduatedLattice.RLFilter.IsMinimalPrimeOver`,
  `ResiduatedLattice.RLFilter.exists_isMinimalPrimeOver_le`,
  `ResiduatedLattice.RLFilter.exists_isMinimalPrimeOver`,
  `ResiduatedLattice.RLFilter.isMinimalPrimeOver_iff`: existence of minimal prime filters below any
  prime filter (and over any proper filter), and their power-join characterization
  `∀ a ∈ P, ∃ d ∉ P, ∃ n ≥ 1, a ^ n ⊔ d ∈ F`.
- `Order.IsIrredundantSupIrredDecomp`, `Order.exists_irredundantSupIrredDecomp`,
  `Order.irredundantSupIrredDecomp_unique`, `Order.existsUnique_irredundantSupIrredDecomp`,
  `ResiduatedLattice.RLFilter.existsUnique_irredundantSupIrredDecomp`: Birkhoff's unique finite
  irredundant join-irreducible decomposition in distributive lattices with `⊥` satisfying
  `WellFoundedLT`, specialized to `RLFilter L`.

## References

* Jiang Yang, Pengfei He, Juntao Wang, *On profiniteness and Hausdorffness of topological
  residuated lattices*, arXiv:2302.11333 (2023) (source licensed under CC BY 4.0).
-/

section DescendingChainAndMinimalCondition

namespace Order

/-- A preorder `P` has no infinite strictly descending chain if there is no sequence `f : ℕ → P`
satisfying `∀ n, f (n + 1) < f n`. -/
@[expose] public def HasNoInfiniteDescendingChain (P : Type*) [Preorder P] : Prop :=
  ¬ ∃ f : ℕ → P, ∀ n : ℕ, f (n + 1) < f n

public lemma hasNoInfiniteDescendingChain_iff (P : Type*) [Preorder P] :
    HasNoInfiniteDescendingChain P ↔ ¬ ∃ f : ℕ → P, ∀ n : ℕ, f (n + 1) < f n := Iff.rfl

/-- A preorder `P` satisfies the minimal condition if every nonempty subset `S ⊆ P` contains a
minimal element (`Minimal (· ∈ S) m`). -/
@[expose] public def HasMinimalCondition (P : Type*) [Preorder P] : Prop :=
  ∀ S : Set P, S.Nonempty → ∃ m : P, Minimal (· ∈ S) m

public lemma hasMinimalCondition_iff (P : Type*) [Preorder P] :
    HasMinimalCondition P ↔ ∀ S : Set P, S.Nonempty → ∃ m : P, Minimal (· ∈ S) m := Iff.rfl

/-- Equivalence between `WellFoundedLT P` and `HasMinimalCondition P`. -/
public theorem wellFoundedLT_iff_hasMinimalCondition (P : Type*) [Preorder P] :
    WellFoundedLT P ↔ HasMinimalCondition P :=
  WellFounded.wellFoundedLT_iff_exists_minimal

/-- Equivalence between `HasNoInfiniteDescendingChain P` and `WellFoundedLT P`. -/
public theorem hasNoInfiniteDescendingChain_iff_wellFoundedLT (P : Type*) [Preorder P] :
    HasNoInfiniteDescendingChain P ↔ WellFoundedLT P := by
  change (¬ ∃ f : ℕ → P, ∀ n : ℕ, f (n + 1) < f n) ↔ WellFounded ((· < ·) : P → P → Prop)
  rw [wellFounded_iff_isEmpty_descending_chain, isEmpty_subtype]
  push Not
  rfl

/-- Equivalence of the descending chain condition and the minimal condition on any preorder. -/
public theorem hasNoInfiniteDescendingChain_iff_hasMinimalCondition (P : Type*) [Preorder P] :
    HasNoInfiniteDescendingChain P ↔ HasMinimalCondition P :=
  (hasNoInfiniteDescendingChain_iff_wellFoundedLT P).trans
    (wellFoundedLT_iff_hasMinimalCondition P)

/-- A subset `F ⊆ M` of a meet-semilattice is a lattice filter if it is nonempty, upward-closed,
and closed under binary meets `⊓`. -/
@[expose] public def IsMeetFilter {M : Type*} [SemilatticeInf M] (F : Set M) : Prop :=
  F.Nonempty ∧ IsUpperSet F ∧ ∀ ⦃x y : M⦄, x ∈ F → y ∈ F → x ⊓ y ∈ F

public lemma isMeetFilter_iff {M : Type*} [SemilatticeInf M] {F : Set M} :
    IsMeetFilter F ↔ F.Nonempty ∧ IsUpperSet F ∧ ∀ ⦃x y : M⦄, x ∈ F → y ∈ F → x ⊓ y ∈ F :=
  Iff.rfl

/-- Four-way equivalence of DCC, minimal condition, minimum elements in lattice filters, and
minimum elements in nonempty downward-directed subsets on any meet-semilattice `M`. -/
public theorem tfae_dcc_meetSemilattice (M : Type*) [SemilatticeInf M] :
    List.TFAE [
      HasNoInfiniteDescendingChain M,
      HasMinimalCondition M,
      ∀ F : Set M, IsMeetFilter F → ∃ m : M, IsLeast F m,
      ∀ D : Set M, D.Nonempty → DirectedOn (· ≥ ·) D → ∃ m : M, IsLeast D m] := by
  tfae_have 1 ↔ 2 := hasNoInfiniteDescendingChain_iff_hasMinimalCondition M
  tfae_have 2 → 4 := fun hmin D hne hdir ↦ by
    obtain ⟨m, hmD, hm_min⟩ := hmin D hne
    refine ⟨m, hmD, fun x hxD ↦ ?_⟩
    obtain ⟨z, hzD, hzm, hzx⟩ := hdir m hmD x hxD
    have hmz : m = z := le_antisymm (hm_min hzD hzm) hzm
    exact hmz.symm ▸ hzx
  tfae_have 4 → 3 := fun hdir F ⟨hne, _, hinf⟩ ↦
    hdir F hne fun x hx y hy ↦ ⟨x ⊓ y, hinf hx hy, inf_le_left, inf_le_right⟩
  tfae_have 3 → 1 := by
    intro hfil ⟨f, hf⟩
    have hanti : Antitone f := (strictAnti_nat_of_succ_lt hf).antitone
    let U : Set M := {y : M | ∃ n : ℕ, f n ≤ y}
    have hU : IsMeetFilter U :=
      ⟨⟨f 0, 0, le_rfl⟩, fun _ _ hxy ⟨n, hn⟩ ↦ ⟨n, hn.trans hxy⟩,
       fun _ _ ⟨m, hm⟩ ⟨n, hn⟩ ↦ ⟨max m n, le_inf
         ((hanti (le_max_left m n)).trans hm) ((hanti (le_max_right m n)).trans hn)⟩⟩
    obtain ⟨m, ⟨n, hfnm⟩, hleast⟩ := hfil U hU
    exact not_lt_of_ge (hfnm.trans (hleast ⟨n + 1, le_rfl⟩)) (hf n)
  tfae_finish

end Order

namespace ResiduatedLattice.RLFilter

/-- A family `ℱ : Set (RLFilter L)` is a filter-system if it is nonempty, upward-closed under
filter inclusion, and closed under binary intersections `⊓`. -/
@[expose] public def IsFilterSystem {L : Type*} [CommResiduatedLattice L]
    (ℱ : Set (RLFilter L)) : Prop :=
  Order.IsMeetFilter ℱ

public lemma isFilterSystem_iff {L : Type*} [CommResiduatedLattice L]
    {ℱ : Set (RLFilter L)} :
    IsFilterSystem ℱ ↔
      ℱ.Nonempty ∧ IsUpperSet ℱ ∧ ∀ ⦃F G : RLFilter L⦄, F ∈ ℱ → G ∈ ℱ → F ⊓ G ∈ ℱ :=
  Iff.rfl

/-- `RLFilter L` satisfies `WellFoundedLT` (DCC) if and only if every filter-system in `RLFilter L`
possesses a minimum filter. -/
public theorem wellFoundedLT_iff_filterSystem_hasMinimum (L : Type*) [CommResiduatedLattice L] :
    WellFoundedLT (RLFilter L) ↔ ∀ ℱ : Set (RLFilter L), IsFilterSystem ℱ → ∃ M, IsLeast ℱ M := by
  rw [← Order.hasNoInfiniteDescendingChain_iff_wellFoundedLT]
  have heqv : Order.HasNoInfiniteDescendingChain (RLFilter L) ↔
      ∀ F : Set (RLFilter L), Order.IsMeetFilter F → ∃ m : RLFilter L, IsLeast F m :=
    (Order.tfae_dcc_meetSemilattice (RLFilter L)).out 1 3 rfl rfl
  exact heqv

end ResiduatedLattice.RLFilter

end DescendingChainAndMinimalCondition

section MinimalPrimeFilters

namespace ResiduatedLattice.RLFilter

section PrimeChainAndMinimal
variable {L : Type*} [CommResiduatedLattice L]

/-- A filter `P : RLFilter L` is a minimal prime filter over `F` if `P` is minimal among prime
filters containing `F`. -/
@[expose] public def IsMinimalPrimeOver (F P : RLFilter L) : Prop :=
  Minimal (fun Q : RLFilter L ↦ Q.IsPrime ∧ F ≤ Q) P

public lemma isMinimalPrimeOver_iff_def {F P : RLFilter L} :
    IsMinimalPrimeOver F P ↔ Minimal (fun Q : RLFilter L ↦ Q.IsPrime ∧ F ≤ Q) P := Iff.rfl

public lemma IsMinimalPrimeOver.isPrime {F P : RLFilter L}
    (h : IsMinimalPrimeOver F P) : P.IsPrime :=
  h.prop.1

public lemma IsMinimalPrimeOver.le {F P : RLFilter L}
    (h : IsMinimalPrimeOver F P) : F ≤ P := h.prop.2

end PrimeChainAndMinimal

section IntegralPowHelper
variable {L : Type*} [CommResiduatedLattice L] [IsIntegralResiduated L]

private lemma pow_le_pow_of_ge {a : L} {k m : ℕ} (h : k ≤ m) : a ^ m ≤ a ^ k := by
  have heq : m = k + (m - k) := (Nat.add_sub_of_le h).symm
  rw [heq, pow_add]
  exact CommResiduatedLattice.mul_le_left _ _

end IntegralPowHelper

section BoundedOnlyMinimalPrime
variable {L : Type*} [CommResiduatedLattice L] [BoundedOrder L]

/-- Intersection of a nonempty chain of prime filters is a prime filter. -/
public theorem isPrime_sInf_of_isChain {𝒞 : Set (RLFilter L)} (hchain : IsChain (· ≤ ·) 𝒞)
    (hne : 𝒞.Nonempty) (hprime : ∀ Q ∈ 𝒞, Q.IsPrime) : (sInf 𝒞).IsPrime := by
  obtain ⟨Q₀, hQ₀⟩ := hne
  refine ⟨isProper_iff_bot_notMem.mpr fun hbot ↦
    (hprime Q₀ hQ₀).bot_notMem (mem_sInf_iff.mp hbot Q₀ hQ₀), fun x y hxy ↦ ?_⟩
  by_contra! hnot
  obtain ⟨Q₁, hQ₁, hx₁⟩ : ∃ Q₁ ∈ 𝒞, x ∉ Q₁ := by
    by_contra! h; exact hnot.1 (mem_sInf_iff.mpr h)
  obtain ⟨Q₂, hQ₂, hy₂⟩ : ∃ Q₂ ∈ 𝒞, y ∉ Q₂ := by
    by_contra! h; exact hnot.2 (mem_sInf_iff.mpr h)
  rcases hchain.total hQ₁ hQ₂ with h₁₂ | h₂₁
  · exact ((hprime Q₁ hQ₁).mem_or_mem (mem_sInf_iff.mp hxy Q₁ hQ₁)).elim
      hx₁ (fun hy₁ ↦ hy₂ (h₁₂ hy₁))
  · exact ((hprime Q₂ hQ₂).mem_or_mem (mem_sInf_iff.mp hxy Q₂ hQ₂)).elim
      (fun hx₂ ↦ hx₁ (h₂₁ hx₂)) hy₂

/-- Every prime filter `Q` containing `F` contains a minimal prime filter `P` over `F`. -/
public theorem exists_isMinimalPrimeOver_le {F Q : RLFilter L} (hQ : Q.IsPrime) (hFQ : F ≤ Q) :
    ∃ P : RLFilter L, IsMinimalPrimeOver F P ∧ P ≤ Q := by
  let 𝒮 : Set (RLFilter L) := {P | P.IsPrime ∧ F ≤ P}
  have hchain_lb : ∀ c ⊆ 𝒮, IsChain (· ≤ ·) c → ∀ y ∈ c, ∃ lb ∈ 𝒮, ∀ z ∈ c, lb ≤ z := by
    intro c hc hchain Q₀ hQ₀
    refine ⟨sInf c, ⟨isPrime_sInf_of_isChain hchain ⟨Q₀, hQ₀⟩ (fun P hP ↦ (hc hP).1),
      le_sInf fun P hP ↦ (hc hP).2⟩, fun P hP ↦ sInf_le hP⟩
  obtain ⟨P, hPQ, hmin⟩ := zorn_le_nonempty₀ (α := (RLFilter L)ᵒᵈ) 𝒮
    (fun c hc hch y hy ↦ hchain_lb c hc hch.symm y hy) Q ⟨hQ, hFQ⟩
  exact ⟨P, ⟨hmin.prop, fun R hR hRP ↦ hmin.le_of_ge hR hRP⟩, hPQ⟩

end BoundedOnlyMinimalPrime

section BoundedIntegralMinimalPrime
variable {L : Type*} [CommResiduatedLattice L] [BoundedOrder L] [IsIntegralResiduated L]

/-- Over any proper filter `F`, there exists at least one minimal prime filter over `F`. -/
public theorem exists_isMinimalPrimeOver {F : RLFilter L} (hF : F.IsProper) :
    ∃ P : RLFilter L, IsMinimalPrimeOver F P := by
  obtain ⟨Q, hQ, hFQ⟩ := hF.exists_isPrime_ge
  obtain ⟨P, hP, -⟩ := exists_isMinimalPrimeOver_le hQ hFQ
  exact ⟨P, hP⟩

/-- Power-join characterization of minimal prime filters over `F`: a prime filter `P ≥ F` is
minimal over `F` iff `∀ a ∈ P, ∃ d ∉ P, ∃ n : ℕ, 1 ≤ n ∧ a ^ n ⊔ d ∈ F`. -/
public theorem isMinimalPrimeOver_iff {F P : RLFilter L} (hP : P.IsPrime) (hFP : F ≤ P) :
    IsMinimalPrimeOver F P ↔ ∀ a ∈ P, ∃ d ∉ P, ∃ n : ℕ, 1 ≤ n ∧ a ^ n ⊔ d ∈ F := by
  constructor
  · intro hmin a haP
    let I : Set L := {x : L | ∃ d ∉ P, ∃ n : ℕ, 1 ≤ n ∧ x ≤ a ^ n ⊔ d}
    have hne : I.Nonempty := ⟨⊥, ⊥, hP.bot_notMem, 1, le_rfl, bot_le⟩
    have hsup : ∀ ⦃u v : L⦄, u ∈ I → v ∈ I → u ⊔ v ∈ I := by
      rintro u v ⟨d₁, hd₁, m, hm, hu⟩ ⟨d₂, hd₂, n, hn, hv⟩
      have hd₁₂ : d₁ ⊔ d₂ ∉ P := fun h ↦ (hP.mem_or_mem h).elim hd₁ hd₂
      refine ⟨d₁ ⊔ d₂, hd₁₂, min m n, le_min hm hn, sup_le ?_ ?_⟩
      · exact hu.trans (sup_le_sup (pow_le_pow_of_ge (min_le_left m n)) le_sup_left)
      · exact hv.trans (sup_le_sup (pow_le_pow_of_ge (min_le_right m n)) le_sup_right)
    have hnot_disj : ¬ Disjoint (F : Set L) I := by
      intro hdisj
      obtain ⟨P', hP', hFP', hdisj'⟩ := exists_isPrime_disjoint_of_supClosed hne hsup hdisj
      have hP'P : P' ≤ P := by
        intro x hxP'
        by_contra hxP
        exact Set.disjoint_left.mp hdisj' hxP' ⟨x, hxP, 1, le_rfl, le_sup_right⟩
      have hPP' : P ≤ P' := hmin.2 ⟨hP', hFP'⟩ hP'P
      exact Set.disjoint_left.mp hdisj' (hPP' haP) ⟨⊥, hP.bot_notMem, 1, le_rfl, by simp⟩
    rw [Set.not_disjoint_iff] at hnot_disj
    obtain ⟨x, hxF, d, hdP, n, hn, hle⟩ := hnot_disj
    exact ⟨d, hdP, n, hn, F.mem_of_le hxF hle⟩
  · intro hcond
    refine ⟨⟨hP, hFP⟩, fun Q ⟨hQ, hFQ⟩ hQP a haP ↦ ?_⟩
    obtain ⟨d, hdP, n, hn, hmem⟩ := hcond a haP
    have hdQ : d ∉ Q := fun hdQ ↦ hdP (hQP hdQ)
    have hanQ : a ^ n ∈ Q := (hQ.mem_or_mem (hFQ hmem)).resolve_right hdQ
    have hle : a ^ n ≤ a := (pow_le_pow_of_ge hn).trans_eq (pow_one a)
    exact Q.mem_of_le hanQ hle

end BoundedIntegralMinimalPrime

end ResiduatedLattice.RLFilter

end MinimalPrimeFilters

section BirkhoffUniqueDecomposition

namespace Order

section DistributiveDecomposition
variable {D : Type*} [DistribLattice D] [OrderBot D]

/-- A finite set `S : Finset D` is an irredundant join-irreducible decomposition of `x : D` if
every `j ∈ S` is join-irreducible (`SupIrred`), `S.sup id = x`, and no `j ∈ S` is bounded above by
the supremum of the remaining elements (`∀ j ∈ S, ∀ T : Finset D, (∀ y ∈ T, y ∈ S ∧ y ≠ j) →
¬ j ≤ T.sup id`). -/
@[expose] public def IsIrredundantSupIrredDecomp (x : D) (S : Finset D) : Prop :=
  (∀ j ∈ S, SupIrred j) ∧ S.sup id = x ∧
    ∀ j ∈ S, ∀ T : Finset D, (∀ y ∈ T, y ∈ S ∧ y ≠ j) → ¬ j ≤ T.sup id

public lemma isIrredundantSupIrredDecomp_iff {x : D} {S : Finset D} :
    IsIrredundantSupIrredDecomp x S ↔
      (∀ j ∈ S, SupIrred j) ∧ S.sup id = x ∧
        ∀ j ∈ S, ∀ T : Finset D, (∀ y ∈ T, y ∈ S ∧ y ≠ j) → ¬ j ≤ T.sup id := Iff.rfl

/-- Erase characterization when `[DecidableEq D]`: `¬ j ≤ (S.erase j).sup id`. -/
public theorem isIrredundantSupIrredDecomp_iff_erase [DecidableEq D] {x : D} {S : Finset D} :
    IsIrredundantSupIrredDecomp x S ↔
      (∀ j ∈ S, SupIrred j) ∧ S.sup id = x ∧ ∀ j ∈ S, ¬ j ≤ (S.erase j).sup id := by
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall₂_congr fun j _ ↦ ?_
  constructor
  · intro h
    exact h (S.erase j) fun y hy ↦ ⟨Finset.erase_subset j S hy, Finset.ne_of_mem_erase hy⟩
  · intro h T hT hjle
    have hsub : T ⊆ S.erase j := fun y hy ↦ Finset.mem_erase.mpr ⟨(hT y hy).2, (hT y hy).1⟩
    exact h (hjle.trans (Finset.sup_mono hsub))

/-- Equivalent characterization via strict inequality `(S.erase j).sup id < x`. -/
public theorem isIrredundantSupIrredDecomp_iff_erase_lt [DecidableEq D] {x : D} {S : Finset D} :
    IsIrredundantSupIrredDecomp x S ↔
      (∀ j ∈ S, SupIrred j) ∧ S.sup id = x ∧ ∀ j ∈ S, (S.erase j).sup id < x := by
  rw [isIrredundantSupIrredDecomp_iff_erase]
  refine and_congr_right fun _ ↦ and_congr_right fun hsup ↦ forall₂_congr fun j hj ↦ ?_
  have hle : (S.erase j).sup id ≤ x := hsup ▸ Finset.sup_mono (Finset.erase_subset j S)
  rw [lt_iff_le_and_ne, and_iff_right hle, ne_eq]
  refine not_congr ⟨fun hjle ↦ le_antisymm hle ?_, fun heq ↦ ?_⟩
  · calc x = S.sup id := hsup.symm
      _ = (insert j (S.erase j)).sup id := by rw [Finset.insert_erase hj]
      _ = id j ⊔ (S.erase j).sup id := Finset.sup_insert
      _ ≤ (S.erase j).sup id := sup_le hjle le_rfl
  · rw [heq, ← hsup]
    exact Finset.le_sup (f := id) hj

/-- Every irredundant join-irreducible decomposition is an antichain. -/
public theorem IsIrredundantSupIrredDecomp.isAntichain {x : D} {S : Finset D}
    (hS : IsIrredundantSupIrredDecomp x S) : IsAntichain (· ≤ ·) (S : Set D) := by
  classical
  rw [isIrredundantSupIrredDecomp_iff_erase] at hS
  intro a ha b hb hab hle
  have hb' : b ∈ S.erase a := Finset.mem_erase.mpr ⟨Ne.symm hab, hb⟩
  exact hS.2.2 a ha (hle.trans (Finset.le_sup (f := id) hb'))

/-- Uniqueness of irredundant join-irreducible decompositions in any distributive lattice with
`⊥` (requiring no chain condition for uniqueness). -/
public theorem irredundantSupIrredDecomp_unique {x : D} {S T : Finset D}
    (hS : IsIrredundantSupIrredDecomp x S) (hT : IsIrredundantSupIrredDecomp x T) :
    S = T := by
  classical
  have hsub : ∀ {U V : Finset D}, IsIrredundantSupIrredDecomp x U →
      IsIrredundantSupIrredDecomp x V → U ⊆ V := by
    intro U V hU hV u hu
    rw [isIrredundantSupIrredDecomp_iff_erase] at hU hV
    have hu_le : u ≤ V.sup id := by
      rw [hV.2.1, ← hU.2.1]; exact Finset.le_sup (f := id) hu
    obtain ⟨v, hv, huv⟩ := (hU.1 u hu).supPrime.le_finset_sup.mp hu_le
    have hv_le : v ≤ U.sup id := by
      rw [hU.2.1, ← hV.2.1]; exact Finset.le_sup (f := id) hv
    obtain ⟨u', hu', hvu'⟩ := (hV.1 v hv).supPrime.le_finset_sup.mp hv_le
    have heq : u = u' := by
      by_contra hne
      have hu'_er : u' ∈ U.erase u := Finset.mem_erase.mpr ⟨Ne.symm hne, hu'⟩
      exact hU.2.2 u hu ((huv.trans hvu').trans (Finset.le_sup (f := id) hu'_er))
    have huv_eq : u = v := le_antisymm huv (heq ▸ hvu')
    exact huv_eq ▸ hv
  exact Finset.Subset.antisymm (hsub hS hT) (hsub hT hS)

private lemma exists_irred_subset [DecidableEq D] :
    ∀ S : Finset D, (∀ j ∈ S, SupIrred j) →
      ∃ S' ⊆ S, S'.sup id = S.sup id ∧ ∀ j ∈ S', ¬ j ≤ (S'.erase j).sup id := by
  intro S hS
  induction hcard : S.card generalizing S with
  | zero =>
    obtain rfl := Finset.card_eq_zero.mp hcard
    exact ⟨∅, Finset.Subset.refl _, rfl, by simp⟩
  | succ n ih =>
    by_cases hirr : ∀ j ∈ S, ¬ j ≤ (S.erase j).sup id
    · exact ⟨S, Finset.Subset.refl _, rfl, hirr⟩
    · push Not at hirr
      obtain ⟨j, hj, hjle⟩ := hirr
      have hsup_eq : (S.erase j).sup id = S.sup id := by
        refine le_antisymm (Finset.sup_mono (Finset.erase_subset j S)) ?_
        calc S.sup id = (insert j (S.erase j)).sup id := by rw [Finset.insert_erase hj]
          _ = id j ⊔ (S.erase j).sup id := Finset.sup_insert
          _ ≤ (S.erase j).sup id := sup_le hjle le_rfl
      obtain ⟨S', hS'sub, hS'sup, hS'irr⟩ := ih (S.erase j)
        (fun k hk ↦ hS k (Finset.erase_subset j S hk))
        (by rw [Finset.card_erase_of_mem hj, hcard]; rfl)
      exact ⟨S', hS'sub.trans (Finset.erase_subset j S), hS'sup.trans hsup_eq, hS'irr⟩

/-- Existence of an irredundant join-irreducible decomposition in a distributive lattice with `⊥`
satisfying `WellFoundedLT`. -/
theorem exists_irredundantSupIrredDecomp [WellFoundedLT D] (x : D) :
    ∃ S : Finset D, IsIrredundantSupIrredDecomp x S := by
  classical
  obtain ⟨S₀, hsup₀, hirr₀⟩ := exists_supIrred_decomposition x
  obtain ⟨S, hsub, hsup, hirr⟩ := exists_irred_subset S₀ hirr₀
  exact ⟨S, (isIrredundantSupIrredDecomp_iff_erase).mpr
    ⟨fun j hj ↦ hirr₀ (hsub hj), hsup.trans hsup₀, hirr⟩⟩

/-- Birkhoff's unique irredundant join-irreducible decomposition theorem: in a distributive lattice
with `⊥` satisfying `WellFoundedLT`, every element admits a unique finite irredundant
join-irreducible decomposition. -/
theorem existsUnique_irredundantSupIrredDecomp [WellFoundedLT D] (x : D) :
    ∃! S : Finset D, IsIrredundantSupIrredDecomp x S := by
  obtain ⟨S, hS⟩ := exists_irredundantSupIrredDecomp x
  exact ⟨S, hS, fun T hT ↦ irredundantSupIrredDecomp_unique hT hS⟩

end DistributiveDecomposition

end Order

namespace ResiduatedLattice.RLFilter

/-- Birkhoff unique irredundant join-irreducible decomposition for filters: when `RLFilter L`
satisfies `WellFoundedLT`, every filter `F : RLFilter L` decomposes uniquely as an irredundant
finite join of join-irreducible filters. -/
theorem existsUnique_irredundantSupIrredDecomp {L : Type*} [CommResiduatedLattice L]
    [WellFoundedLT (RLFilter L)] (F : RLFilter L) :
    ∃! S : Finset (RLFilter L), Order.IsIrredundantSupIrredDecomp F S :=
  Order.existsUnique_irredundantSupIrredDecomp F

end ResiduatedLattice.RLFilter

section Witnesses

/-- Positive witness: `Bool × Bool` satisfies `WellFoundedLT` and `(true, true)` has unique
irredundant join-irreducible decomposition `{(true, false), (false, true)}`. -/
theorem isIrredundantSupIrredDecomp_bool_prod_top :
    Order.IsIrredundantSupIrredDecomp ((true, true) : Bool × Bool)
      {(true, false), (false, true)} := by
  rw [Order.isIrredundantSupIrredDecomp_iff_erase]
  refine ⟨?_, by decide, ?_⟩
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    · refine ⟨by rw [isMin_iff_eq_bot]; decide, fun a b hab ↦ ?_⟩
      rcases a with ⟨(_ | _), (_ | _)⟩ <;> rcases b with ⟨(_ | _), (_ | _)⟩ <;> simp_all
    · refine ⟨by rw [isMin_iff_eq_bot]; decide, fun a b hab ↦ ?_⟩
      rcases a with ⟨(_ | _), (_ | _)⟩ <;> rcases b with ⟨(_ | _), (_ | _)⟩ <;> simp_all
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl <;> decide

/-- Negative sharpness witness: `ℤ` fails `HasNoInfiniteDescendingChain` (and `WellFoundedLT`). -/
theorem not_hasNoInfiniteDescendingChain_int : ¬ Order.HasNoInfiniteDescendingChain ℤ := by
  rw [Order.hasNoInfiniteDescendingChain_iff, not_not]
  exact ⟨fun n : ℕ ↦ -(n : ℤ), fun n ↦ by dsimp; omega⟩

/-- Negative sharpness witness: on `Set ℕ` (a bounded distributive lattice failing DCC),
`Set.univ` admits no finite join-irreducible decomposition (`SupIrred` elements of `Set ℕ` are
singletons, whose finite unions are finite). -/
theorem not_exists_irredundantSupIrredDecomp_set_nat_univ :
    ¬ ∃ S : Finset (Set ℕ), Order.IsIrredundantSupIrredDecomp (Set.univ : Set ℕ) S := by
  rintro ⟨S, hS_irred, hS_sup, -⟩
  have hfinite_mem : ∀ s ∈ S, s.Finite := fun s hs ↦ by
    have hs_irred := hS_irred s hs
    have hne : s.Nonempty := Set.ne_empty_iff_nonempty.mp hs_irred.ne_bot
    obtain ⟨n, hn⟩ := hne
    have heq : {n} ∪ (s \ {n}) = s := by
      ext m; simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_sdiff]
      exact ⟨fun h ↦ h.elim (fun hm ↦ hm ▸ hn) And.left,
        fun hms ↦ if hmn : m = n then Or.inl hmn else Or.inr ⟨hms, hmn⟩⟩
    rcases hs_irred.2 heq with h1 | h2
    · rw [← h1]; exact Set.finite_singleton n
    · exfalso
      have hmem : n ∈ s \ {n} := by rw [h2]; exact hn
      exact hmem.2 rfl
  have huniv_fin : (Set.univ : Set ℕ).Finite := by
    rw [← hS_sup, Finset.sup_id_set_eq_sUnion]
    exact Set.Finite.sUnion (Finset.finite_toSet S) fun s hs ↦ hfinite_mem s hs
  exact Set.infinite_univ huniv_fin

end Witnesses

end BirkhoffUniqueDecomposition
