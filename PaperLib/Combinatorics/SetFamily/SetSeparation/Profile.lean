/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SetFamily.SetSeparation.Basic
public import Mathlib.Algebra.BigOperators.Finprod

/-!
# Separation Profiles, Cross-Counting, Tangle Bridges, and Majority-Vote Deciders

Under standard Lean axioms, this module develops abstract `k`-profiles and regular `k`-profiles in
universes of set separations (Diestel, Hundertmark, and Lemanczyk, *Combinatorica* 39 (2019),
37--75), proves the general profile cross-counting inequality for distinct maximal separations,
establishes tangle-to-regular-profile bridges for simple graphs and undirected hypergraphs,
formalizes Diestel's Majority-Vote Open Question along with finite-carrier transport and
unconditional complete-graph solvability, and constructs both positive (`K₄`) and negative
(non-regular `Fin 2`) profile benchmark witnesses (Elbracht, Kneip, and Teegen, *Advances in
Combinatorics* 2020:9 (2020)).

## Main definitions

* `PaperLib.SetSeparation.IsProfile`, `PaperLib.SetSeparation.IsRegularProfile`: abstract
  `k`-profiles and regular `k`-profiles in a universe `U` of set separations.
* `PaperLib.Hypergraph.IsTangle`, `PaperLib.Hypergraph.toVertexSepSet`: hypergraph `k`-tangles and
  restriction to the intrinsic vertex subtype `H.vertexSet`.
* `PaperLib.SimpleGraph.DecidesByMajority`, `PaperLib.SimpleGraph.DiestelMajorityVoteQuestion`:
  majority-vote tangle deciders and Diestel's open question.
* `PaperLib.SimpleGraph.completeGraphFin4Tangle`, `PaperLib.SetSeparation.nonRegularProfileFin2`:
  concrete positive (`K₄`, `k = 3`) and negative (non-regular `Fin 2`, `k = 2`) profile witnesses.

## Main results

* `PaperLib.SetSeparation.IsProfile.swap_notMem`,
  `PaperLib.SetSeparation.IsProfile.mem_of_tsepLe_of_ne_swap`,
  `PaperLib.SetSeparation.IsProfile.ncard_inter_sep_lt`: orientation anti-symmetry, downward
  closure away from `q.swap`, and the general profile cross-counting lemma for distinct
  `TSepLe`-maximal elements.
* `PaperLib.SetSeparation.isRegularProfile_iff_isSmall_mem`,
  `PaperLib.SetSeparation.IsRegularProfile.mem_of_tsepLe`,
  `PaperLib.SetSeparation.IsRegularProfile.right_sdiff_nonempty`: small-side characterization of
  regularity, unrestricted downward closure under `SimpleGraph.TSepLe`, and nonempty strict right
  sides.
* `PaperLib.SimpleGraph.IsTangle.isRegularProfile`,
  `PaperLib.SimpleGraph.IsTangle.ncard_inter_sep_lt`,
  `PaperLib.Hypergraph.IsTangle.not_swap_mem`,
  `PaperLib.Hypergraph.IsTangle.right_sdiff_nonempty`,
  `PaperLib.Hypergraph.IsTangle.isRegularProfile_vertexSepUniverse`,
  `PaperLib.Hypergraph.IsTangle.isRegularProfile`,
  `PaperLib.Hypergraph.IsTangle.ncard_inter_sep_lt`: graph and hypergraph tangle-to-profile bridges
  and maximal cross-counting corollaries.
* `PaperLib.SimpleGraph.DiestelMajorityVoteQuestion.exists_decidesByMajority`,
  `PaperLib.SimpleGraph.IsTangle.exists_decidesByMajority_of_completeGraph`: finite-type
  isomorphism transfer and unconditional complete-graph majority-vote solvability on arbitrary
  vertex types.
* `PaperLib.SimpleGraph.isTangle_completeGraphFin4Tangle`,
  `PaperLib.SimpleGraph.isRegularProfile_completeGraphFin4Tangle`,
  `PaperLib.SetSeparation.isProfile_nonRegularProfileFin2`,
  `PaperLib.SetSeparation.not_isRegularProfile_nonRegularProfileFin2`,
  `PaperLib.SetSeparation.not_exists_weight_decider_nonRegularProfileFin2`: verification of the
  positive `K₄` tangle witness and the non-regular `Fin 2` profile counterexample without vertex
  weight deciders.

## References

* R. Diestel, F. Hundertmark, and S. Lemanczyk, *Profiles of separations: in graphs, matroids, and
  beyond*, Combinatorica 39 (2019), 37--75, doi:10.1007/s00493-017-3595-y.
* C. Elbracht, J. Kneip, and M. Teegen, *Tangles are decided by weighted vertex sets*,
  Advances in Combinatorics 2020:9 (2020).
-/

public section

namespace PaperLib

namespace SetSeparation

section Profiles

variable {V : Type*}

/-- A subset `P` of a universe `U` is a *`k`-profile* in `U` (Diestel--Hundertmark--Lemanczyk 2019)
if every member of `P` belongs to `U` and has separator cardinality `< k`, `P` orients every
separation in `U` of order `< k`, `P` is consistent under `SimpleGraph.TSepLe` away from `q.swap`,
and `(SimpleGraph.sepSup p q).swap ∉ P` for all `p, q ∈ P`. -/
def IsProfile (U : Set (Set V × Set V)) (k : ℕ) (P : Set (Set V × Set V)) : Prop :=
  (∀ ⦃p : Set V × Set V⦄, p ∈ P → p ∈ U ∧ (p.1 ∩ p.2).encard < k) ∧
  (∀ A B : Set V, (A, B) ∈ U → (A ∩ B).encard < k → (A, B) ∈ P ∨ (B, A) ∈ P) ∧
  (∀ ⦃p : Set V × Set V⦄, p ∈ U → (p.1 ∩ p.2).encard < k →
    ∀ ⦃q : Set V × Set V⦄, q ∈ P → p ≠ q.swap → _root_.SimpleGraph.TSepLe p q → p.swap ∉ P) ∧
  (∀ ⦃p q : Set V × Set V⦄, p ∈ P → q ∈ P → (_root_.SimpleGraph.sepSup p q).swap ∉ P)

/-- Definitional unfolding of `PaperLib.SetSeparation.IsProfile`. -/
lemma isProfile_def (U : Set (Set V × Set V)) (k : ℕ) (P : Set (Set V × Set V)) :
    IsProfile U k P ↔
      (∀ ⦃p : Set V × Set V⦄, p ∈ P → p ∈ U ∧ (p.1 ∩ p.2).encard < k) ∧
      (∀ A B : Set V, (A, B) ∈ U → (A ∩ B).encard < k → (A, B) ∈ P ∨ (B, A) ∈ P) ∧
      (∀ ⦃p : Set V × Set V⦄, p ∈ U → (p.1 ∩ p.2).encard < k →
        ∀ ⦃q : Set V × Set V⦄, q ∈ P → p ≠ q.swap → _root_.SimpleGraph.TSepLe p q → p.swap ∉ P) ∧
      (∀ ⦃p q : Set V × Set V⦄, p ∈ P → q ∈ P → (_root_.SimpleGraph.sepSup p q).swap ∉ P) :=
  Iff.rfl

/-- Characterization of `PaperLib.SetSeparation.IsProfile`. -/
@[grind =]
lemma isProfile_iff {U : Set (Set V × Set V)} {k : ℕ} {P : Set (Set V × Set V)} :
    IsProfile U k P ↔
      (∀ ⦃p : Set V × Set V⦄, p ∈ P → p ∈ U ∧ (p.1 ∩ p.2).encard < k) ∧
      (∀ A B : Set V, (A, B) ∈ U → (A ∩ B).encard < k → (A, B) ∈ P ∨ (B, A) ∈ P) ∧
      (∀ ⦃p : Set V × Set V⦄, p ∈ U → (p.1 ∩ p.2).encard < k →
        ∀ ⦃q : Set V × Set V⦄, q ∈ P → p ≠ q.swap → _root_.SimpleGraph.TSepLe p q → p.swap ∉ P) ∧
      (∀ ⦃p q : Set V × Set V⦄, p ∈ P → q ∈ P → (_root_.SimpleGraph.sepSup p q).swap ∉ P) :=
  Iff.rfl

/-- Every element of a `k`-profile in `U` belongs to `U`. -/
theorem IsProfile.mem_universe {U P : Set (Set V × Set V)} {k : ℕ}
    (hP : IsProfile U k P) {p : Set V × Set V} (hp : p ∈ P) : p ∈ U :=
  (hP.1 hp).1

/-- Every element of a `k`-profile has separator cardinality strictly less than `k`. -/
theorem IsProfile.encard_lt {U P : Set (Set V × Set V)} {k : ℕ}
    (hP : IsProfile U k P) {p : Set V × Set V} (hp : p ∈ P) : (p.1 ∩ p.2).encard < k :=
  (hP.1 hp).2

/-- Every element of a `k`-profile has a finite separator `p.1 ∩ p.2`. -/
theorem IsProfile.finite_inter {U P : Set (Set V × Set V)} {k : ℕ}
    (hP : IsProfile U k P) {p : Set V × Set V} (hp : p ∈ P) : (p.1 ∩ p.2).Finite :=
  Set.encard_lt_top_iff.mp ((hP.encard_lt hp).trans_le le_top)

/-- Every element of a `k`-profile has natural separator cardinality strictly less than `k`. -/
theorem IsProfile.ncard_lt {U P : Set (Set V × Set V)} {k : ℕ}
    (hP : IsProfile U k P) {p : Set V × Set V} (hp : p ∈ P) : (p.1 ∩ p.2).ncard < k := by
  have hlt := hP.encard_lt hp
  rw [← (hP.finite_inter hp).cast_ncard_eq] at hlt
  exact Nat.cast_lt.mp hlt

/-- A `k`-profile orients every separation in `U` of order `< k`. -/
theorem IsProfile.mem_or_swap_mem {U P : Set (Set V × Set V)} {k : ℕ}
    (hP : IsProfile U k P) {A B : Set V} (hAB : (A, B) ∈ U) (hord : (A ∩ B).encard < k) :
    (A, B) ∈ P ∨ (B, A) ∈ P :=
  hP.2.1 A B hAB hord

/-- Consistency exclusion of `p.swap` below `q ∈ P` when `p ≠ q.swap`. -/
theorem IsProfile.swap_notMem_of_tsepLe {U P : Set (Set V × Set V)} {k : ℕ}
    (hP : IsProfile U k P) {p q : Set V × Set V} (hp : p ∈ U) (hord : (p.1 ∩ p.2).encard < k)
    (hq : q ∈ P) (hne : p ≠ q.swap) (hle : _root_.SimpleGraph.TSepLe p q) : p.swap ∉ P :=
  hP.2.2.1 hp hord hq hne hle

/-- Downward closure of a `k`-profile under `SimpleGraph.TSepLe` when `p ≠ q.swap`. -/
theorem IsProfile.mem_of_tsepLe_of_ne_swap {U P : Set (Set V × Set V)} {k : ℕ}
    (hP : IsProfile U k P) {p q : Set V × Set V} (hp : p ∈ U) (hord : (p.1 ∩ p.2).encard < k)
    (hq : q ∈ P) (hne : p ≠ q.swap) (hle : _root_.SimpleGraph.TSepLe p q) : p ∈ P :=
  (hP.2.1 p.1 p.2 hp hord).resolve_right (hP.2.2.1 hp hord hq hne hle)

/-- Profile axiom `(P2)`: the reverse of `SimpleGraph.sepSup p q` never belongs to `P` for
`p, q ∈ P`. -/
theorem IsProfile.sepSup_swap_notMem {U P : Set (Set V × Set V)} {k : ℕ}
    (hP : IsProfile U k P) {p q : Set V × Set V} (hp : p ∈ P) (hq : q ∈ P) :
    (_root_.SimpleGraph.sepSup p q).swap ∉ P :=
  hP.2.2.2 hp hq

/-- Orientation anti-symmetry: no `k`-profile contains both `p` and `p.swap`. -/
theorem IsProfile.swap_notMem {U P : Set (Set V × Set V)} {k : ℕ}
    (hP : IsProfile U k P) {p : Set V × Set V} (hp : p ∈ P) : p.swap ∉ P := by
  have hself : _root_.SimpleGraph.sepSup p p = p :=
    Prod.ext (by rw [_root_.SimpleGraph.sepSup_fst, Set.union_self])
      (by rw [_root_.SimpleGraph.sepSup_snd, Set.inter_self])
  simpa only [hself] using hP.sepSup_swap_notMem hp hp

/-- **General Profile Cross-Counting Lemma**: for any distinct `TSepLe`-maximal elements `(A, B)`
and `(C, D)` of a `k`-profile `P` in a separation universe `U`, their separators cross strictly
more into the right sides `B, D` than into the left sides `A, C`. -/
theorem IsProfile.ncard_inter_sep_lt {U P : Set (Set V × Set V)} {k : ℕ}
    (hU : IsUniverse U) (hP : IsProfile U k P) {A B C D : Set V}
    (hAB : IsMaximalSep P (A, B)) (hCD : IsMaximalSep P (C, D)) (hne : (A, B) ≠ (C, D)) :
    (A ∩ (C ∩ D)).ncard + (C ∩ (A ∩ B)).ncard < (B ∩ (C ∩ D)).ncard + (D ∩ (A ∩ B)).ncard := by
  have hAB_U : (A, B) ∈ U := hP.mem_universe hAB.mem
  have hCD_U : (C, D) ∈ U := hP.mem_universe hCD.mem
  have hfinAB : (A ∩ B).Finite := hP.finite_inter hAB.mem
  have hfinCD : (C ∩ D).Finite := hP.finite_inter hCD.mem
  have hltAB : (A ∩ B).ncard < k := hP.ncard_lt hAB.mem
  have hltCD : (C ∩ D).ncard < k := hP.ncard_lt hCD.mem
  have hsup_U : _root_.SimpleGraph.sepSup (A, B) (C, D) ∈ U := hU.sepSup_mem hAB_U hCD_U
  have hsup_notMem : _root_.SimpleGraph.sepSup (A, B) (C, D) ∉ P := fun hmem ↦
    hne ((hAB.eq_of_tsepLe hmem (_root_.SimpleGraph.le_sepSup_left (A, B) (C, D))).trans
      (hCD.eq_of_tsepLe hmem (_root_.SimpleGraph.le_sepSup_right (A, B) (C, D))).symm)
  have hsup_swap_notMem : (_root_.SimpleGraph.sepSup (A, B) (C, D)).swap ∉ P :=
    hP.sepSup_swap_notMem hAB.mem hCD.mem
  have hk_le_enc : (k : ℕ∞) ≤
      ((_root_.SimpleGraph.sepSup (A, B) (C, D)).1 ∩
        (_root_.SimpleGraph.sepSup (A, B) (C, D)).2).encard := by
    by_contra! hlt
    exact (hP.mem_or_swap_mem hsup_U hlt).elim hsup_notMem hsup_swap_notMem
  have hfinSup : ((A ∪ C) ∩ (B ∩ D)).Finite := finite_sepSup_inter hfinAB hfinCD
  rw [_root_.SimpleGraph.sepSup_fst, _root_.SimpleGraph.sepSup_snd,
    ← hfinSup.cast_ncard_eq] at hk_le_enc
  have hk_le : k ≤ ((A ∪ C) ∩ (B ∩ D)).ncard := Nat.cast_le.mp hk_le_enc
  have hsubmod :=
    (hU.isSetSeparation hAB_U).ncard_sepSup_add_ncard_sepInf (hU.isSetSeparation hCD_U)
      hfinAB hfinCD
  rw [_root_.SimpleGraph.sepSup_fst, _root_.SimpleGraph.sepSup_snd,
    _root_.SimpleGraph.sepInf_fst, _root_.SimpleGraph.sepInf_snd] at hsubmod
  dsimp only at hltAB hltCD hsubmod
  have hfour_sup := ncard_sepSup_inter_add_four hfinAB hfinCD
  have hfour_inf := ncard_sepInf_inter_add_four hfinAB hfinCD
  omega

/-- A `k`-profile `P` in `U` is *regular* (Diestel--Hundertmark--Lemanczyk 2019) if `P` contains no
co-small separation (`p.2 ⊆ p.1`). -/
def IsRegularProfile (U : Set (Set V × Set V)) (k : ℕ) (P : Set (Set V × Set V)) : Prop :=
  IsProfile U k P ∧ ∀ ⦃p : Set V × Set V⦄, p ∈ P → ¬ IsCoSmall p

/-- Definitional unfolding of `PaperLib.SetSeparation.IsRegularProfile`. -/
lemma isRegularProfile_def (U : Set (Set V × Set V)) (k : ℕ) (P : Set (Set V × Set V)) :
    IsRegularProfile U k P ↔ IsProfile U k P ∧ ∀ ⦃p : Set V × Set V⦄, p ∈ P → ¬ IsCoSmall p :=
  Iff.rfl

/-- Characterization of `PaperLib.SetSeparation.IsRegularProfile`. -/
@[grind =]
lemma isRegularProfile_iff {U : Set (Set V × Set V)} {k : ℕ} {P : Set (Set V × Set V)} :
    IsRegularProfile U k P ↔ IsProfile U k P ∧ ∀ ⦃p : Set V × Set V⦄, p ∈ P → ¬ IsCoSmall p :=
  Iff.rfl

/-- Every regular `k`-profile is a `k`-profile. -/
theorem IsRegularProfile.isProfile {U P : Set (Set V × Set V)} {k : ℕ}
    (hP : IsRegularProfile U k P) : IsProfile U k P :=
  hP.1

/-- No member of a regular `k`-profile is co-small. -/
theorem IsRegularProfile.not_isCoSmall {U P : Set (Set V × Set V)} {k : ℕ}
    (hP : IsRegularProfile U k P) {p : Set V × Set V} (hp : p ∈ P) : ¬ IsCoSmall p :=
  hP.2 hp

/-- In a separation universe `U`, a `k`-profile `P` is regular if and only if `P` contains every
small separation in `U` of order `< k`. -/
theorem isRegularProfile_iff_isSmall_mem {U P : Set (Set V × Set V)} {k : ℕ}
    (hU : IsUniverse U) :
    IsRegularProfile U k P ↔ IsProfile U k P ∧
      ∀ ⦃p : Set V × Set V⦄, p ∈ U → (p.1 ∩ p.2).encard < k → IsSmall p → p ∈ P := by
  refine ⟨fun ⟨hP, hnco⟩ ↦ ⟨hP, fun p hp hord hsm ↦ ?_⟩,
    fun ⟨hP, hsm_mem⟩ ↦ ⟨hP, fun p hp hco ↦ ?_⟩⟩
  · exact (hP.mem_or_swap_mem hp hord).resolve_right fun hswap ↦
      hnco hswap (isCoSmall_swap_iff.mpr hsm)
  · have hswap_U : p.swap ∈ U := hU.swap_mem (hP.mem_universe hp)
    have hswap_ord : (p.swap.1 ∩ p.swap.2).encard < k := by
      simpa only [Prod.fst_swap, Prod.snd_swap, Set.inter_comm] using hP.encard_lt hp
    exact hP.swap_notMem hp (hsm_mem hswap_U hswap_ord (isSmall_swap_iff.mpr hco))

/-- Unrestricted downward closure of a regular `k`-profile under `SimpleGraph.TSepLe`: if `p ∈ U`
has order `< k` and `p ≤ q` for some `q ∈ P`, then `p ∈ P`. -/
theorem IsRegularProfile.mem_of_tsepLe {U P : Set (Set V × Set V)} {k : ℕ}
    (hP : IsRegularProfile U k P) {p q : Set V × Set V} (hp : p ∈ U)
    (hord : (p.1 ∩ p.2).encard < k) (hq : q ∈ P) (hle : _root_.SimpleGraph.TSepLe p q) :
    p ∈ P := by
  by_cases hne : p = q.swap
  · subst hne
    exact (hP.not_isCoSmall hq (isCoSmall_def q |>.mpr hle)).elim
  · exact hP.isProfile.mem_of_tsepLe_of_ne_swap hp hord hq hne hle

/-- Every member `(A, B)` of a regular `k`-profile has nonempty strict right side `B \ A`. -/
theorem IsRegularProfile.right_sdiff_nonempty {U P : Set (Set V × Set V)} {k : ℕ}
    (hP : IsRegularProfile U k P) {p : Set V × Set V} (hp : p ∈ P) : (p.2 \ p.1).Nonempty :=
  not_isCoSmall_iff_sdiff_nonempty.mp (hP.not_isCoSmall hp)

end Profiles

section NonRegularCounterexample

/-- Explicit non-regular `2`-profile on `Fin 2` inside `fullUniverse (Fin 2)`: the 4-element chain
`{(∅, univ), ({1}, univ), ({1}, {0}), (univ, {0})}`. -/
def nonRegularProfileFin2 : Set (Set (Fin 2) × Set (Fin 2)) :=
  {(∅, Set.univ), ({1}, Set.univ), ({1}, {0}), (Set.univ, {0})}

/-- Definitional unfolding of `PaperLib.SetSeparation.nonRegularProfileFin2`. -/
lemma nonRegularProfileFin2_def :
    nonRegularProfileFin2 =
      ({(∅, Set.univ), ({1}, Set.univ), ({1}, {0}), (Set.univ, {0})} :
        Set (Set (Fin 2) × Set (Fin 2))) := by rfl

@[simp, grind =]
lemma mem_nonRegularProfileFin2_iff {p : Set (Fin 2) × Set (Fin 2)} :
    p ∈ nonRegularProfileFin2 ↔
      p = (∅, Set.univ) ∨ p = ({1}, Set.univ) ∨ p = ({1}, {0}) ∨ p = (Set.univ, {0}) := by
  simp only [nonRegularProfileFin2_def, Set.mem_insert_iff, Set.mem_singleton_iff]

private lemma eq_of_set_fin2 (S : Set (Fin 2)) :
    S = ∅ ∨ S = {0} ∨ S = {1} ∨ S = Set.univ := by
  by_cases h0 : (0 : Fin 2) ∈ S <;> by_cases h1 : (1 : Fin 2) ∈ S
  · exact .inr (.inr (.inr (by ext x; fin_cases x <;> simp [h0, h1])))
  · exact .inr (.inl (by ext x; fin_cases x <;> simp [h0, h1]))
  · exact .inr (.inr (.inl (by ext x; fin_cases x <;> simp [h0, h1])))
  · exact .inl (by ext x; fin_cases x <;> simp [h0, h1])

private lemma zero_mem_snd_of_mem_nonRegularProfileFin2 {p : Set (Fin 2) × Set (Fin 2)}
    (hp : p ∈ nonRegularProfileFin2) : (0 : Fin 2) ∈ p.2 := by
  rcases mem_nonRegularProfileFin2_iff.mp hp with rfl | rfl | rfl | rfl <;> simp

private lemma swap_notMem_nonRegularProfileFin2 {p : Set (Fin 2) × Set (Fin 2)}
    (hp : p ∈ nonRegularProfileFin2) : p.swap ∉ nonRegularProfileFin2 := by
  rcases mem_nonRegularProfileFin2_iff.mp hp with rfl | rfl | rfl | rfl
  · intro h; exact Set.notMem_empty 0 (zero_mem_snd_of_mem_nonRegularProfileFin2 h)
  · intro h
    have h0 := zero_mem_snd_of_mem_nonRegularProfileFin2 h
    simp at h0
  · intro h
    have h0 := zero_mem_snd_of_mem_nonRegularProfileFin2 h
    simp at h0
  · rintro (h | h | h | h)
    · have h1 := (Prod.mk.inj h).1; dsimp only [Prod.swap] at h1
      exact Set.notMem_empty 0 (h1 ▸ Set.mem_singleton 0)
    · have h1 := (Prod.mk.inj h).1; dsimp only [Prod.swap] at h1
      have h0 : (0 : Fin 2) ∈ ({1} : Set (Fin 2)) := h1 ▸ Set.mem_singleton 0
      simp at h0
    · have h1 := (Prod.mk.inj h).1; dsimp only [Prod.swap] at h1
      have h0 : (0 : Fin 2) ∈ ({1} : Set (Fin 2)) := h1 ▸ Set.mem_singleton 0
      simp at h0
    · have h2 := (Prod.mk.inj h).2; dsimp only [Prod.swap] at h2
      have h1 : (1 : Fin 2) ∈ ({0} : Set (Fin 2)) := h2.symm ▸ Set.mem_univ 1
      simp at h1

private lemma tsepLe_total_nonRegularProfileFin2 {p q : Set (Fin 2) × Set (Fin 2)}
    (hp : p ∈ nonRegularProfileFin2) (hq : q ∈ nonRegularProfileFin2) :
    _root_.SimpleGraph.TSepLe p q ∨ _root_.SimpleGraph.TSepLe q p := by
  rcases mem_nonRegularProfileFin2_iff.mp hp with rfl | rfl | rfl | rfl <;>
    rcases mem_nonRegularProfileFin2_iff.mp hq with rfl | rfl | rfl | rfl <;>
    simp [_root_.SimpleGraph.tsepLe_iff]

/-- `PaperLib.SetSeparation.nonRegularProfileFin2` satisfies all axioms of a `2`-profile in
`fullUniverse (Fin 2)`. -/
theorem isProfile_nonRegularProfileFin2 :
    IsProfile (fullUniverse (Fin 2)) 2 nonRegularProfileFin2 := by
  refine ⟨fun p hp ↦ ?_, fun A B hAB hord ↦ ?_, fun p _ _ q hq hne hle hswap ↦ ?_,
    fun p q hp hq ↦ ?_⟩
  · rcases mem_nonRegularProfileFin2_iff.mp hp with rfl | rfl | rfl | rfl
    · exact ⟨by simp, by simp⟩
    · exact ⟨by simp, by simp⟩
    · refine ⟨?_, ?_⟩
      · rw [mem_fullUniverse_iff, isSetSeparation_iff]
        ext x; fin_cases x <;> simp
      · have hinter : ({1} : Set (Fin 2)) ∩ {0} = ∅ := by ext x; fin_cases x <;> simp
        simp [hinter]
    · exact ⟨by simp, by simp⟩
  · rw [mem_fullUniverse_iff, isSetSeparation_iff] at hAB
    dsimp only at hAB
    rcases eq_of_set_fin2 A with rfl | rfl | rfl | rfl <;>
      rcases eq_of_set_fin2 B with rfl | rfl | rfl | rfl
    · exfalso
      have h0 : (0 : Fin 2) ∈ (∅ : Set (Fin 2)) ∪ ∅ := hAB.symm ▸ Set.mem_univ 0
      simp at h0
    · exfalso
      have h1 : (1 : Fin 2) ∈ (∅ : Set (Fin 2)) ∪ {0} := hAB.symm ▸ Set.mem_univ 1
      simp at h1
    · exfalso
      have h0 : (0 : Fin 2) ∈ (∅ : Set (Fin 2)) ∪ {1} := hAB.symm ▸ Set.mem_univ 0
      simp at h0
    · exact .inl (mem_nonRegularProfileFin2_iff.mpr (.inl rfl))
    · exfalso
      have h1 : (1 : Fin 2) ∈ ({0} : Set (Fin 2)) ∪ ∅ := hAB.symm ▸ Set.mem_univ 1
      simp at h1
    · exfalso
      have h1 : (1 : Fin 2) ∈ ({0} : Set (Fin 2)) ∪ {0} := hAB.symm ▸ Set.mem_univ 1
      simp at h1
    · exact .inr (mem_nonRegularProfileFin2_iff.mpr (.inr (.inr (.inl rfl))))
    · exact .inr (mem_nonRegularProfileFin2_iff.mpr (.inr (.inr (.inr rfl))))
    · exfalso
      have h0 : (0 : Fin 2) ∈ ({1} : Set (Fin 2)) ∪ ∅ := hAB.symm ▸ Set.mem_univ 0
      simp at h0
    · exact .inl (mem_nonRegularProfileFin2_iff.mpr (.inr (.inr (.inl rfl))))
    · exfalso
      have h0 : (0 : Fin 2) ∈ ({1} : Set (Fin 2)) ∪ {1} := hAB.symm ▸ Set.mem_univ 0
      simp at h0
    · exact .inl (mem_nonRegularProfileFin2_iff.mpr (.inr (.inl rfl)))
    · exact .inr (mem_nonRegularProfileFin2_iff.mpr (.inl rfl))
    · exact .inl (mem_nonRegularProfileFin2_iff.mpr (.inr (.inr (.inr rfl))))
    · exact .inr (mem_nonRegularProfileFin2_iff.mpr (.inr (.inl rfl)))
    · exfalso
      have hcard : ((Set.univ : Set (Fin 2)) ∩ Set.univ).encard = 2 := by
        rw [Set.inter_self, Set.encard_univ, ENat.card_eq_coe_fintype_card, Fintype.card_fin]
        rfl
      rw [hcard] at hord
      exact absurd hord (by decide)
  · rw [_root_.SimpleGraph.tsepLe_iff] at hle
    have h0q2 : (0 : Fin 2) ∈ q.2 := zero_mem_snd_of_mem_nonRegularProfileFin2 hq
    rcases mem_nonRegularProfileFin2_iff.mp hswap with h | h | h | h
    · have hp2 : p.2 = ∅ := congrArg Prod.fst h
      exact Set.notMem_empty 0 (hp2 ▸ hle.2 h0q2)
    · have hp2 : p.2 = {1} := congrArg Prod.fst h
      have h01 : (0 : Fin 2) ∈ ({1} : Set (Fin 2)) := hp2 ▸ hle.2 h0q2
      simp at h01
    · have hp2 : p.2 = {1} := congrArg Prod.fst h
      have h01 : (0 : Fin 2) ∈ ({1} : Set (Fin 2)) := hp2 ▸ hle.2 h0q2
      simp at h01
    · have hp1 : p.1 = {0} := congrArg Prod.snd h
      have h0q1 : (0 : Fin 2) ∈ q.1 := hle.1 (hp1 ▸ rfl)
      rcases mem_nonRegularProfileFin2_iff.mp hq with rfl | rfl | rfl | rfl
      · exact Set.notMem_empty 0 h0q1
      · simp at h0q1
      · simp at h0q1
      · exact hne (Prod.ext hp1 (congrArg Prod.fst h))
  · rcases tsepLe_total_nonRegularProfileFin2 hp hq with hle | hle
    · have hsup : _root_.SimpleGraph.sepSup p q = q :=
        _root_.SimpleGraph.TSepLe.antisymm
          (_root_.SimpleGraph.sepSup_le hle (_root_.SimpleGraph.TSepLe.refl q))
          (_root_.SimpleGraph.le_sepSup_right p q)
      rw [hsup]
      exact swap_notMem_nonRegularProfileFin2 hq
    · have hsup : _root_.SimpleGraph.sepSup p q = p :=
        _root_.SimpleGraph.TSepLe.antisymm
          (_root_.SimpleGraph.sepSup_le (_root_.SimpleGraph.TSepLe.refl p) hle)
          (_root_.SimpleGraph.le_sepSup_left p q)
      rw [hsup]
      exact swap_notMem_nonRegularProfileFin2 hp

/-- `PaperLib.SetSeparation.nonRegularProfileFin2` is not regular because `(Set.univ, {0})` is
co-small. -/
theorem not_isRegularProfile_nonRegularProfileFin2 :
    ¬ IsRegularProfile (fullUniverse (Fin 2)) 2 nonRegularProfileFin2 := by
  intro hreg
  have hmem : ((Set.univ : Set (Fin 2)), ({0} : Set (Fin 2))) ∈ nonRegularProfileFin2 :=
    mem_nonRegularProfileFin2_iff.mpr (.inr (.inr (.inr rfl)))
  exact hreg.not_isCoSmall hmem (isCoSmall_iff.mpr (Set.subset_univ _))

/-- No nonnegative integer vertex weight `w : Fin 2 → ℕ` can decide the non-regular `2`-profile
`PaperLib.SetSeparation.nonRegularProfileFin2`, showing that regularity is indispensable in the
Elbracht--Kneip--Teegen weighted profile decider theorem. -/
theorem not_exists_weight_decider_nonRegularProfileFin2 :
    ¬ ∃ w : Fin 2 → ℕ, ∀ A B : Set (Fin 2),
      (A, B) ∈ fullUniverse (Fin 2) → (A ∩ B).encard < 2 →
        ((A, B) ∈ nonRegularProfileFin2 ↔ ∑ᶠ u ∈ A, w u < ∑ᶠ u ∈ B, w u) := by
  rintro ⟨w, hw⟩
  have hU : ((Set.univ : Set (Fin 2)), ({0} : Set (Fin 2))) ∈ fullUniverse (Fin 2) := by simp
  have hord : ((Set.univ : Set (Fin 2)) ∩ {0}).encard < 2 := by simp
  have hmem : ((Set.univ : Set (Fin 2)), ({0} : Set (Fin 2))) ∈ nonRegularProfileFin2 :=
    mem_nonRegularProfileFin2_iff.mpr (.inr (.inr (.inr rfl)))
  have hlt := (hw Set.univ {0} hU hord).mp hmem
  rw [finsum_mem_univ, finsum_eq_sum_of_fintype, Fin.sum_univ_two, finsum_mem_singleton] at hlt
  omega

end NonRegularCounterexample

end SetSeparation

namespace SimpleGraph

section GraphTanglesAndMajority

variable {V : Type*}

private lemma mem_and_mem_or_mem_and_mem_of_isSeparation {G : _root_.SimpleGraph V} {A B : Set V}
    (hsep : G.IsSeparation A B) {u v : V} (hadj : G.Adj u v) :
    (u ∈ A ∧ v ∈ A) ∨ (u ∈ B ∧ v ∈ B) := by
  by_contra! hnot
  rcases hsep.mem_left_or_right u with huA | huB
  · have hvA : v ∉ A := hnot.1 huA
    have hvB : v ∈ B := (hsep.mem_left_or_right v).resolve_left hvA
    have huB : u ∉ B := fun huB ↦ hnot.2 huB hvB
    exact hsep.2 ⟨huA, huB⟩ ⟨hvB, hvA⟩ hadj
  · have hvB : v ∉ B := hnot.2 huB
    have hvA : v ∈ A := (hsep.mem_left_or_right v).resolve_right hvB
    have huA : u ∉ A := fun huA ↦ hnot.1 huA hvA
    exact hsep.2 ⟨hvA, hvB⟩ ⟨huB, huA⟩ hadj.symm

/-- Every `k`-tangle `τ` of a simple graph `G` is a regular `k`-profile in `sepUniverse G`. -/
theorem IsTangle.isRegularProfile {G : _root_.SimpleGraph V} {k : ℕ} {τ : Set (Set V × Set V)}
    (hτ : G.IsTangle k τ) : SetSeparation.IsRegularProfile (sepUniverse G) k τ := by
  rw [_root_.SimpleGraph.isTangle_iff] at hτ
  refine ⟨⟨fun p hp ↦ ⟨mem_sepUniverse_iff.mpr (hτ.1 p hp).1, (hτ.1 p hp).2⟩,
    fun A B hAB hord ↦ hτ.2.1 A B (mem_sepUniverse_iff.mp hAB) hord,
    fun p hp _ q hq _ hle hswap ↦ ?_,
    fun p q hp hq hswap ↦ ?_⟩,
    fun p hp ↦ SetSeparation.not_isCoSmall_iff_sdiff_nonempty.mpr
      (_root_.SimpleGraph.IsTangle.right_nonempty (_root_.SimpleGraph.isTangle_iff.mpr hτ) hp)⟩
  · rw [_root_.SimpleGraph.tsepLe_iff] at hle
    have hp_sep : G.IsSeparation p.1 p.2 := mem_sepUniverse_iff.mp hp
    refine hτ.2.2 p.swap hswap q hq q hq ⟨?_, fun u v hadj ↦ ?_⟩
    · ext x
      simp only [Prod.fst_swap, Set.mem_union, Set.mem_univ, iff_true]
      exact (hp_sep.mem_left_or_right x).elim (fun hx ↦ .inl (.inr (hle.1 hx)))
        (fun hx ↦ .inl (.inl hx))
    · exact (mem_and_mem_or_mem_and_mem_of_isSeparation hp_sep hadj).elim
        (fun ⟨hu, hv⟩ ↦ .inr (.inl ⟨hle.1 hu, hle.1 hv⟩))
        (fun ⟨hu, hv⟩ ↦ .inl ⟨hu, hv⟩)
  · have hp_sep : G.IsSeparation p.1 p.2 := (hτ.1 p hp).1
    have hq_sep : G.IsSeparation q.1 q.2 := (hτ.1 q hq).1
    refine hτ.2.2 p hp q hq (_root_.SimpleGraph.sepSup p q).swap hswap ⟨?_, fun u v hadj ↦ ?_⟩
    · ext x
      simp only [Prod.fst_swap, _root_.SimpleGraph.sepSup_snd, Set.mem_union, Set.mem_inter_iff,
        Set.mem_univ, iff_true]
      rcases hp_sep.mem_left_or_right x with hxp1 | hxp2
      · exact .inl (.inl hxp1)
      · exact (hq_sep.mem_left_or_right x).elim (fun hxq1 ↦ .inl (.inr hxq1))
          (fun hxq2 ↦ .inr ⟨hxp2, hxq2⟩)
    · rcases mem_and_mem_or_mem_and_mem_of_isSeparation hp_sep hadj with hp_in | hp_in
      · exact .inl hp_in
      · exact (mem_and_mem_or_mem_and_mem_of_isSeparation hq_sep hadj).elim
          (fun hq_in ↦ .inr (.inl hq_in))
          (fun hq_in ↦ .inr (.inr ⟨⟨hp_in.1, hq_in.1⟩, ⟨hp_in.2, hq_in.2⟩⟩))

/-- Direct tangle specialization of the profile cross-counting inequality for distinct maximal
elements of a graph `k`-tangle. -/
theorem IsTangle.ncard_inter_sep_lt {G : _root_.SimpleGraph V} {k : ℕ} {τ : Set (Set V × Set V)}
    (hτ : G.IsTangle k τ) {A B C D : Set V}
    (hAB : SetSeparation.IsMaximalSep τ (A, B)) (hCD : SetSeparation.IsMaximalSep τ (C, D))
    (hne : (A, B) ≠ (C, D)) :
    (A ∩ (C ∩ D)).ncard + (C ∩ (A ∩ B)).ncard < (B ∩ (C ∩ D)).ncard + (D ∩ (A ∩ B)).ncard :=
  (IsTangle.isRegularProfile hτ).isProfile.ncard_inter_sep_lt (isUniverse_sepUniverse G) hAB hCD hne

/-- A finite vertex subset `X ⊆ V` *decides* a `k`-tangle `τ` of `G` *by majority vote* if every
separation `(A, B)` of `G` of order `< k` belongs to `τ` if and only if
`(A ∩ X).ncard < (B ∩ X).ncard`. -/
def DecidesByMajority (G : _root_.SimpleGraph V) (k : ℕ) (τ : Set (Set V × Set V)) (X : Set V) :
    Prop :=
  X.Finite ∧ ∀ A B : Set V, G.IsSeparation A B → (A ∩ B).encard < k →
    ((A, B) ∈ τ ↔ (A ∩ X).ncard < (B ∩ X).ncard)

/-- Definitional unfolding of `PaperLib.SimpleGraph.DecidesByMajority`. -/
lemma decidesByMajority_def (G : _root_.SimpleGraph V) (k : ℕ) (τ : Set (Set V × Set V))
    (X : Set V) :
    DecidesByMajority G k τ X ↔
      X.Finite ∧ ∀ A B : Set V, G.IsSeparation A B → (A ∩ B).encard < k →
        ((A, B) ∈ τ ↔ (A ∩ X).ncard < (B ∩ X).ncard) := Iff.rfl

/-- Characterization of `PaperLib.SimpleGraph.DecidesByMajority`. -/
@[grind =]
lemma decidesByMajority_iff {G : _root_.SimpleGraph V} {k : ℕ} {τ : Set (Set V × Set V)}
    {X : Set V} :
    DecidesByMajority G k τ X ↔
      X.Finite ∧ ∀ A B : Set V, G.IsSeparation A B → (A ∩ B).encard < k →
        ((A, B) ∈ τ ↔ (A ∩ X).ncard < (B ∩ X).ncard) := Iff.rfl

/-- **Diestel's Majority-Vote Open Question**: whether every `k`-tangle `τ` in a finite simple
graph `G` is decided by majority vote by some vertex subset `X`.

Formulated in R. Diestel, F. Hundertmark, and S. Lemanczyk, "Profiles of separations: in graphs,
matroids, and beyond", *Combinatorica* 39 (2019), 37--75, and highlighted as Problem 1 in
C. Elbracht, J. Kneip, and M. Teegen, "Tangles are decided by weighted vertex sets",
*Advances in Combinatorics* 2020:9 (2020). -/
def DiestelMajorityVoteQuestion : Prop :=
  ∀ (n k : ℕ) (G : _root_.SimpleGraph (Fin n)) (τ : Set (Set (Fin n) × Set (Fin n))),
    G.IsTangle k τ → ∃ X : Set (Fin n), DecidesByMajority G k τ X

/-- Definitional unfolding of `PaperLib.SimpleGraph.DiestelMajorityVoteQuestion`. -/
lemma diestelMajorityVoteQuestion_def :
    DiestelMajorityVoteQuestion ↔
      ∀ (n k : ℕ) (G : _root_.SimpleGraph (Fin n)) (τ : Set (Set (Fin n) × Set (Fin n))),
        G.IsTangle k τ → ∃ X : Set (Fin n), DecidesByMajority G k τ X := Iff.rfl

/-- Equivalence characterization of `PaperLib.SimpleGraph.DiestelMajorityVoteQuestion`. -/
lemma diestelMajorityVoteQuestion_iff :
    DiestelMajorityVoteQuestion ↔
      ∀ (n k : ℕ) (G : _root_.SimpleGraph (Fin n)) (τ : Set (Set (Fin n) × Set (Fin n))),
        G.IsTangle k τ → ∃ X : Set (Fin n), DecidesByMajority G k τ X := Iff.rfl

private lemma isTangle_map_iso {W : Type*} {G : _root_.SimpleGraph V} {H : _root_.SimpleGraph W}
    (e : G ≃g H) {k : ℕ} {τ : Set (Set V × Set V)} (hτ : G.IsTangle k τ) :
    H.IsTangle k {q | _root_.SimpleGraph.sepMap e.symm q ∈ τ} := by
  rw [_root_.SimpleGraph.isTangle_iff] at hτ ⊢
  refine ⟨fun q hq ↦ ?_, fun A B hAB hord ↦ ?_, fun q₁ hq₁ q₂ hq₂ q₃ hq₃ ⟨huniv, hedge⟩ ↦ ?_⟩
  · obtain ⟨hsep, hord⟩ := hτ.1 (_root_.SimpleGraph.sepMap e.symm q) hq
    refine ⟨?_, ?_⟩
    · simpa only [_root_.SimpleGraph.sepMap_apply_symm] using hsep.sepMap e
    · simpa only [_root_.SimpleGraph.sepMap_encard_inter] using hord
  · have hsep' : G.IsSeparation (_root_.SimpleGraph.sepMap e.symm (A, B)).1
        (_root_.SimpleGraph.sepMap e.symm (A, B)).2 :=
      hAB.sepMap e.symm
    have hord' : ((_root_.SimpleGraph.sepMap e.symm (A, B)).1 ∩
        (_root_.SimpleGraph.sepMap e.symm (A, B)).2).encard < k := by
      simpa only [_root_.SimpleGraph.sepMap_encard_inter] using hord
    exact hτ.2.1 _ _ hsep' hord'
  · refine hτ.2.2 _ hq₁ _ hq₂ _ hq₃ ⟨?_, fun u v hadj ↦ ?_⟩
    · ext v
      simp only [_root_.SimpleGraph.sepMap_fst, Set.mem_union, Set.mem_image, Set.mem_univ,
        iff_true]
      have hv : e v ∈ q₁.1 ∪ q₂.1 ∪ q₃.1 := huniv.symm ▸ Set.mem_univ (e v)
      rcases hv with (hv₁ | hv₂) | hv₃
      · exact .inl (.inl ⟨e v, hv₁, e.symm_apply_apply v⟩)
      · exact .inl (.inr ⟨e v, hv₂, e.symm_apply_apply v⟩)
      · exact .inr ⟨e v, hv₃, e.symm_apply_apply v⟩
    · have hadj' : H.Adj (e u) (e v) := e.map_rel_iff.mpr hadj
      rcases hedge hadj' with ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩
      · exact .inl ⟨⟨e u, hu, e.symm_apply_apply u⟩, ⟨e v, hv, e.symm_apply_apply v⟩⟩
      · exact .inr (.inl ⟨⟨e u, hu, e.symm_apply_apply u⟩, ⟨e v, hv, e.symm_apply_apply v⟩⟩)
      · exact .inr (.inr ⟨⟨e u, hu, e.symm_apply_apply u⟩, ⟨e v, hv, e.symm_apply_apply v⟩⟩)

/-- Conditional isomorphism transfer: under `DiestelMajorityVoteQuestion`, every `k`-tangle in a
simple graph on an arbitrary `[Finite V]` vertex type admits a majority-vote decider set. -/
theorem DiestelMajorityVoteQuestion.exists_decidesByMajority
    (hQ : DiestelMajorityVoteQuestion) [Finite V] {G : _root_.SimpleGraph V} {k : ℕ}
    {τ : Set (Set V × Set V)} (hτ : G.IsTangle k τ) :
    ∃ X : Set V, DecidesByMajority G k τ X := by
  obtain ⟨n, ⟨eV⟩⟩ := Finite.exists_equiv_fin V
  let H : _root_.SimpleGraph (Fin n) := G.comap eV.symm
  let iso : G ≃g H := { toEquiv := eV, map_rel_iff' := by simp [H] }
  obtain ⟨X', hX'fin, hX'dec⟩ :=
    hQ n k H {q | _root_.SimpleGraph.sepMap iso.symm q ∈ τ} (isTangle_map_iso iso hτ)
  refine ⟨eV ⁻¹' X', hX'fin.preimage eV.injective.injOn, fun A B hsep hord ↦ ?_⟩
  have hsepH : H.IsSeparation (eV '' A) (eV '' B) :=
    _root_.SimpleGraph.IsSeparation.sepMap iso (s := (A, B)) hsep
  have hordH : ((eV '' A) ∩ (eV '' B)).encard < k := by
    rw [← Set.image_inter eV.injective, eV.injective.encard_image]
    exact hord
  have hiff := hX'dec (eV '' A) (eV '' B) hsepH hordH
  have hmem_eq : _root_.SimpleGraph.sepMap iso.symm (eV '' A, eV '' B) = (A, B) :=
    _root_.SimpleGraph.sepMap_symm_apply iso (A, B)
  have hcard_pre (S : Set V) : ((eV '' S) ∩ X').ncard = (S ∩ (eV ⁻¹' X')).ncard := by
    have himg : eV '' (S ∩ (eV ⁻¹' X')) = (eV '' S) ∩ X' := by
      ext y
      constructor
      · rintro ⟨x, ⟨hxS, hxX⟩, rfl⟩
        exact ⟨⟨x, hxS, rfl⟩, hxX⟩
      · rintro ⟨⟨x, hxS, rfl⟩, hxX⟩
        exact ⟨x, ⟨hxS, hxX⟩, rfl⟩
    rw [← himg, Set.ncard_image_of_injective _ eV.injective]
  simpa only [Set.mem_ofPred_eq, hmem_eq, hcard_pre A, hcard_pre B] using hiff

private lemma snd_eq_univ_of_mem_isTangle_completeGraph {k : ℕ} {τ : Set (Set V × Set V)}
    (hτ : (_root_.SimpleGraph.completeGraph V).IsTangle k τ) {A B : Set V} (hAB : (A, B) ∈ τ) :
    B = Set.univ ∧ A.Finite ∧ A.ncard < k := by
  have hsep : (_root_.SimpleGraph.completeGraph V).IsSeparation A B :=
    ((_root_.SimpleGraph.isTangle_iff.mp hτ).1 (A, B) hAB).1
  have hBA_ne : (B \ A).Nonempty := hτ.right_nonempty hAB
  have hAB_empty : A \ B = ∅ := by
    by_contra! hAB_ne
    obtain ⟨u, hu⟩ := hAB_ne
    obtain ⟨v, hv⟩ := hBA_ne
    exact (_root_.SimpleGraph.isSeparation_iff.mp hsep).2 hu hv (fun heq ↦ hu.2 (heq ▸ hv.1))
  have hsub : A ⊆ B := Set.sdiff_eq_empty.mp hAB_empty
  have hB : B = Set.univ := by
    rw [← Set.union_eq_self_of_subset_left hsub]
    exact (_root_.SimpleGraph.isSeparation_iff.mp hsep).1
  have hord : A.encard < k := by
    simpa only [hB, Set.inter_univ] using hτ.encard_lt hAB
  have hfinA : A.Finite := Set.encard_lt_top_iff.mp (hord.trans_le le_top)
  rw [← hfinA.cast_ncard_eq] at hord
  exact ⟨hB, hfinA, Nat.cast_lt.mp hord⟩

/-- Unconditional majority-vote solvability for complete graphs on any vertex type `V` (finite or
infinite): every `k`-tangle `τ` of `completeGraph V` admits a finite majority-vote decider set `X`.
-/
theorem IsTangle.exists_decidesByMajority_of_completeGraph {k : ℕ} {τ : Set (Set V × Set V)}
    (hτ : (_root_.SimpleGraph.completeGraph V).IsTangle k τ) :
    ∃ X : Set V, DecidesByMajority (_root_.SimpleGraph.completeGraph V) k τ X := by
  rcases Nat.eq_zero_or_pos k with rfl | _hk
  · exact ⟨∅, Set.finite_empty, fun _ _ _ hord ↦ (not_lt_zero hord).elim⟩
  · by_cases hfinV : Finite V
    · refine ⟨Set.univ, Set.toFinite Set.univ, fun A B hsep hord ↦ ?_⟩
      simp only [Set.inter_univ]
      refine ⟨fun hAB ↦ ?_, fun hlt ↦ ?_⟩
      · obtain ⟨rfl, -, -⟩ := snd_eq_univ_of_mem_isTangle_completeGraph hτ hAB
        have hssub : A ⊂ Set.univ :=
          Set.ssubset_univ_iff.mpr fun hA ↦
            (hτ.right_nonempty hAB).ne_empty (by simp [hA])
        exact Set.ncard_lt_ncard hssub (Set.toFinite Set.univ)
      · refine ((_root_.SimpleGraph.isTangle_iff.mp hτ).2.1 A B hsep hord).resolve_right
          fun hBA ↦ ?_
        obtain ⟨rfl, -, -⟩ := snd_eq_univ_of_mem_isTangle_completeGraph hτ hBA
        have hle : (B ∩ Set.univ).ncard ≤ (Set.univ : Set V).ncard :=
          Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite Set.univ)
        rw [Set.inter_univ] at hle
        omega
    · have : Infinite V := not_finite_iff_infinite.mp hfinV
      obtain ⟨s, hs⟩ := Infinite.exists_subset_card_eq V (2 * k)
      refine ⟨(s : Set V), s.finite_toSet, fun A B hsep hord ↦ ?_⟩
      have hs_ncard : (s : Set V).ncard = 2 * k := by rw [Set.ncard_coe_finset, hs]
      refine ⟨fun hAB ↦ ?_, fun hlt ↦ ?_⟩
      · obtain ⟨rfl, hfinA, hA_lt⟩ := snd_eq_univ_of_mem_isTangle_completeGraph hτ hAB
        have hle : (A ∩ (s : Set V)).ncard ≤ A.ncard :=
          Set.ncard_le_ncard Set.inter_subset_left hfinA
        rw [Set.univ_inter, hs_ncard]
        omega
      · refine ((_root_.SimpleGraph.isTangle_iff.mp hτ).2.1 A B hsep hord).resolve_right
          fun hBA ↦ ?_
        obtain ⟨rfl, hfinB, hB_lt⟩ := snd_eq_univ_of_mem_isTangle_completeGraph hτ hBA
        have hle : (B ∩ (s : Set V)).ncard ≤ B.ncard :=
          Set.ncard_le_ncard Set.inter_subset_left hfinB
        rw [Set.univ_inter, hs_ncard] at hlt
        omega

/-- Explicit `3`-tangle on `completeGraph (Fin 4)`: all pairs `(A, Set.univ)` with `|A| < 3`. -/
def completeGraphFin4Tangle : Set (Set (Fin 4) × Set (Fin 4)) :=
  {p | p.2 = Set.univ ∧ p.1.encard < (3 : ℕ)}

/-- Definitional unfolding of `PaperLib.SimpleGraph.completeGraphFin4Tangle`. -/
lemma completeGraphFin4Tangle_def :
    completeGraphFin4Tangle =
      {p : Set (Fin 4) × Set (Fin 4) | p.2 = Set.univ ∧ p.1.encard < (3 : ℕ)} := by
  rfl

@[simp, grind =]
lemma mem_completeGraphFin4Tangle_iff {p : Set (Fin 4) × Set (Fin 4)} :
    p ∈ completeGraphFin4Tangle ↔ p.2 = Set.univ ∧ p.1.encard < (3 : ℕ) := Iff.rfl

private lemma not_three_mem_of_encard_lt_three {A : Set (Fin 4)} (hA : A.encard < (3 : ℕ))
    {a b c : Fin 4} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ¬ (a ∈ A ∧ b ∈ A ∧ c ∈ A) := by
  rintro ⟨ha, hb, hc⟩
  have hsub : ({a, b, c} : Set (Fin 4)) ⊆ A := by
    rintro x (rfl | rfl | rfl) <;> assumption
  have hle : ({a, b, c} : Set (Fin 4)).encard ≤ A.encard := Set.encard_le_encard hsub
  have hc3 : ({a, b, c} : Set (Fin 4)).encard = (3 : ℕ) := by
    rw [Set.encard_insert_of_notMem (by simp [hab, hac]),
      Set.encard_insert_of_notMem (by simp [hbc]), Set.encard_singleton]
    rfl
  rw [hc3] at hle
  exact not_lt_of_ge hle hA

private lemma not_two_edges_of_encard_lt_three {A : Set (Fin 4)} (hA : A.encard < (3 : ℕ)) :
    ¬ ((0 ∈ A ∧ 1 ∈ A) ∧ (0 ∈ A ∧ 2 ∈ A)) ∧
    ¬ ((0 ∈ A ∧ 1 ∈ A) ∧ (0 ∈ A ∧ 3 ∈ A)) ∧
    ¬ ((0 ∈ A ∧ 1 ∈ A) ∧ (1 ∈ A ∧ 2 ∈ A)) ∧
    ¬ ((0 ∈ A ∧ 2 ∈ A) ∧ (0 ∈ A ∧ 3 ∈ A)) ∧
    ¬ ((0 ∈ A ∧ 2 ∈ A) ∧ (1 ∈ A ∧ 2 ∈ A)) ∧
    ¬ ((0 ∈ A ∧ 3 ∈ A) ∧ (1 ∈ A ∧ 2 ∈ A)) :=
  ⟨fun ⟨⟨h0, h1⟩, ⟨_, h2⟩⟩ ↦ not_three_mem_of_encard_lt_three hA
      (by decide) (by decide) (by decide) ⟨h0, h1, h2⟩,
   fun ⟨⟨h0, h1⟩, ⟨_, h3⟩⟩ ↦ not_three_mem_of_encard_lt_three hA
      (by decide) (by decide) (by decide) ⟨h0, h1, h3⟩,
   fun ⟨⟨h0, h1⟩, ⟨_, h2⟩⟩ ↦ not_three_mem_of_encard_lt_three hA
      (by decide) (by decide) (by decide) ⟨h0, h1, h2⟩,
   fun ⟨⟨h0, h2⟩, ⟨_, h3⟩⟩ ↦ not_three_mem_of_encard_lt_three hA
      (by decide) (by decide) (by decide) ⟨h0, h2, h3⟩,
   fun ⟨⟨h0, h2⟩, ⟨h1, _⟩⟩ ↦ not_three_mem_of_encard_lt_three hA
      (by decide) (by decide) (by decide) ⟨h0, h1, h2⟩,
   fun ⟨⟨h0, _⟩, ⟨h1, h2⟩⟩ ↦ not_three_mem_of_encard_lt_three hA
      (by decide) (by decide) (by decide) ⟨h0, h1, h2⟩⟩

private lemma pigeonhole_four_in_three
    {a0 a1 a2 a3 b0 b1 b2 b3 c0 c1 c2 c3 : Prop}
    (hc0 : a0 ∨ b0 ∨ c0) (hc1 : a1 ∨ b1 ∨ c1) (hc2 : a2 ∨ b2 ∨ c2) (hc3 : a3 ∨ b3 ∨ c3)
    (ha : ¬ (a0 ∧ a1) ∧ ¬ (a0 ∧ a2) ∧ ¬ (a0 ∧ a3) ∧ ¬ (a1 ∧ a2) ∧ ¬ (a1 ∧ a3) ∧ ¬ (a2 ∧ a3))
    (hb : ¬ (b0 ∧ b1) ∧ ¬ (b0 ∧ b2) ∧ ¬ (b0 ∧ b3) ∧ ¬ (b1 ∧ b2) ∧ ¬ (b1 ∧ b3) ∧ ¬ (b2 ∧ b3))
    (hc : ¬ (c0 ∧ c1) ∧ ¬ (c0 ∧ c2) ∧ ¬ (c0 ∧ c3) ∧ ¬ (c1 ∧ c2) ∧ ¬ (c1 ∧ c3) ∧ ¬ (c2 ∧ c3)) :
    False := by
  have step {x0 x2 x3 y1 y2 y3 z2 z3 : Prop}
      (hx2 : ¬ (x0 ∧ x2)) (hx3 : ¬ (x0 ∧ x3))
      (hy2 : ¬ (y1 ∧ y2)) (hy3 : ¬ (y1 ∧ y3)) (hz : ¬ (z2 ∧ z3))
      (hx0 : x0) (hy1 : y1) (h2 : x2 ∨ y2 ∨ z2) (h3 : x3 ∨ y3 ∨ z3) : False :=
    h2.elim (fun h ↦ hx2 ⟨hx0, h⟩) fun h2' ↦
      h2'.elim (fun h ↦ hy2 ⟨hy1, h⟩) fun hz2 ↦
        h3.elim (fun h ↦ hx3 ⟨hx0, h⟩) fun h3' ↦
          h3'.elim (fun h ↦ hy3 ⟨hy1, h⟩) fun hz3 ↦ hz ⟨hz2, hz3⟩
  rcases hc0 with h0 | h0 | h0 <;> rcases hc1 with h1 | h1 | h1
  · exact ha.1 ⟨h0, h1⟩
  · exact step ha.2.1 ha.2.2.1 hb.2.2.2.1 hb.2.2.2.2.1 hc.2.2.2.2.2 h0 h1 hc2 hc3
  · exact step ha.2.1 ha.2.2.1 hc.2.2.2.1 hc.2.2.2.2.1 hb.2.2.2.2.2 h0 h1
      (hc2.elim .inl fun h ↦ h.elim (.inr ∘ .inr) (.inr ∘ .inl))
      (hc3.elim .inl fun h ↦ h.elim (.inr ∘ .inr) (.inr ∘ .inl))
  · exact step hb.2.1 hb.2.2.1 ha.2.2.2.1 ha.2.2.2.2.1 hc.2.2.2.2.2 h0 h1
      (hc2.elim (.inr ∘ .inl) fun h ↦ h.elim .inl (.inr ∘ .inr))
      (hc3.elim (.inr ∘ .inl) fun h ↦ h.elim .inl (.inr ∘ .inr))
  · exact hb.1 ⟨h0, h1⟩
  · exact step hb.2.1 hb.2.2.1 hc.2.2.2.1 hc.2.2.2.2.1 ha.2.2.2.2.2 h0 h1
      (hc2.elim (.inr ∘ .inr) fun h ↦ h.elim .inl (.inr ∘ .inl))
      (hc3.elim (.inr ∘ .inr) fun h ↦ h.elim .inl (.inr ∘ .inl))
  · exact step hc.2.1 hc.2.2.1 ha.2.2.2.1 ha.2.2.2.2.1 hb.2.2.2.2.2 h0 h1
      (hc2.elim (.inr ∘ .inl) fun h ↦ h.elim (.inr ∘ .inr) .inl)
      (hc3.elim (.inr ∘ .inl) fun h ↦ h.elim (.inr ∘ .inr) .inl)
  · exact step hc.2.1 hc.2.2.1 hb.2.2.2.1 hb.2.2.2.2.1 ha.2.2.2.2.2 h0 h1
      (hc2.elim (.inr ∘ .inr) fun h ↦ h.elim (.inr ∘ .inl) .inl)
      (hc3.elim (.inr ∘ .inr) fun h ↦ h.elim (.inr ∘ .inl) .inl)
  · exact hc.1 ⟨h0, h1⟩

/-- `PaperLib.SimpleGraph.completeGraphFin4Tangle` is a `3`-tangle of `completeGraph (Fin 4)`. -/
theorem isTangle_completeGraphFin4Tangle :
    (_root_.SimpleGraph.completeGraph (Fin 4)).IsTangle 3 completeGraphFin4Tangle := by
  rw [_root_.SimpleGraph.isTangle_iff]
  refine ⟨fun p ⟨hp2, hlt⟩ ↦ ?_, fun A B hsep hord ↦ ?_,
    fun p₁ ⟨_, h₁⟩ p₂ ⟨_, h₂⟩ p₃ ⟨_, h₃⟩ ⟨_, hedge⟩ ↦ ?_⟩
  · refine ⟨_root_.SimpleGraph.isSeparation_iff.mpr
      ⟨by simp [hp2], fun _ hu _ _ _ ↦ by simp [hp2] at hu⟩, ?_⟩
    simpa only [hp2, Set.inter_univ] using hlt
  · by_cases hAB_empty : A \ B = ∅
    · have hB : B = Set.univ := by
        rw [← Set.union_eq_self_of_subset_left (Set.sdiff_eq_empty.mp hAB_empty)]
        exact (_root_.SimpleGraph.isSeparation_iff.mp hsep).1
      exact .inl ⟨hB, by simpa only [hB, Set.inter_univ] using hord⟩
    · obtain ⟨u, hu⟩ := Set.ne_empty_iff_nonempty.mp hAB_empty
      have hBA_empty : B \ A = ∅ := by
        by_contra! hBA_ne
        obtain ⟨v, hv⟩ := hBA_ne
        exact (_root_.SimpleGraph.isSeparation_iff.mp hsep).2 hu hv
          (fun heq ↦ hu.2 (heq ▸ hv.1))
      have hA : A = Set.univ := by
        rw [← Set.union_eq_self_of_subset_right (Set.sdiff_eq_empty.mp hBA_empty)]
        exact (_root_.SimpleGraph.isSeparation_iff.mp hsep).1
      exact .inr ⟨hA, by simpa only [hA, Set.univ_inter] using hord⟩
  · exact pigeonhole_four_in_three
      (hedge (by decide : (_root_.SimpleGraph.completeGraph (Fin 4)).Adj 0 1))
      (hedge (by decide : (_root_.SimpleGraph.completeGraph (Fin 4)).Adj 0 2))
      (hedge (by decide : (_root_.SimpleGraph.completeGraph (Fin 4)).Adj 0 3))
      (hedge (by decide : (_root_.SimpleGraph.completeGraph (Fin 4)).Adj 1 2))
      (not_two_edges_of_encard_lt_three h₁)
      (not_two_edges_of_encard_lt_three h₂)
      (not_two_edges_of_encard_lt_three h₃)

/-- Positive regular-profile witness: `PaperLib.SimpleGraph.completeGraphFin4Tangle` is a regular
`3`-profile in `sepUniverse (completeGraph (Fin 4))`. -/
theorem isRegularProfile_completeGraphFin4Tangle :
    SetSeparation.IsRegularProfile (sepUniverse (_root_.SimpleGraph.completeGraph (Fin 4))) 3
      completeGraphFin4Tangle :=
  IsTangle.isRegularProfile isTangle_completeGraphFin4Tangle

end GraphTanglesAndMajority

end SimpleGraph

namespace Hypergraph

section HypergraphTangles

variable {V : Type*}

/-- A family `τ` of oriented separations of a hypergraph `H` is a *`k`-tangle* if every member of
`τ` is a separation of `H` of order `< k`, `τ` orients every separation of `H` of order `< k`, and
no three left sides of separations in `τ` cover both `H.vertexSet` and every hyperedge in
`H.edgeSet`. -/
def IsTangle (H : _root_.Hypergraph V) (k : ℕ) (τ : Set (Set V × Set V)) : Prop :=
  (∀ p ∈ τ, IsSeparation H p.1 p.2 ∧ (p.1 ∩ p.2).encard < k) ∧
  (∀ A B : Set V, IsSeparation H A B → (A ∩ B).encard < k → (A, B) ∈ τ ∨ (B, A) ∈ τ) ∧
  ∀ p₁ ∈ τ, ∀ p₂ ∈ τ, ∀ p₃ ∈ τ,
    ¬ (p₁.1 ∪ p₂.1 ∪ p₃.1 = H.vertexSet ∧
      ∀ ⦃e : Set V⦄, e ∈ H.edgeSet → e ⊆ p₁.1 ∨ e ⊆ p₂.1 ∨ e ⊆ p₃.1)

/-- Definitional unfolding of `PaperLib.Hypergraph.IsTangle`. -/
lemma isTangle_def (H : _root_.Hypergraph V) (k : ℕ) (τ : Set (Set V × Set V)) :
    IsTangle H k τ ↔
      (∀ p ∈ τ, IsSeparation H p.1 p.2 ∧ (p.1 ∩ p.2).encard < k) ∧
      (∀ A B : Set V, IsSeparation H A B → (A ∩ B).encard < k → (A, B) ∈ τ ∨ (B, A) ∈ τ) ∧
      ∀ p₁ ∈ τ, ∀ p₂ ∈ τ, ∀ p₃ ∈ τ,
        ¬ (p₁.1 ∪ p₂.1 ∪ p₃.1 = H.vertexSet ∧
          ∀ ⦃e : Set V⦄, e ∈ H.edgeSet → e ⊆ p₁.1 ∨ e ⊆ p₂.1 ∨ e ⊆ p₃.1) := Iff.rfl

/-- Characterization of `PaperLib.Hypergraph.IsTangle`. -/
@[grind =]
lemma isTangle_iff {H : _root_.Hypergraph V} {k : ℕ} {τ : Set (Set V × Set V)} :
    IsTangle H k τ ↔
      (∀ p ∈ τ, IsSeparation H p.1 p.2 ∧ (p.1 ∩ p.2).encard < k) ∧
      (∀ A B : Set V, IsSeparation H A B → (A ∩ B).encard < k → (A, B) ∈ τ ∨ (B, A) ∈ τ) ∧
      ∀ p₁ ∈ τ, ∀ p₂ ∈ τ, ∀ p₃ ∈ τ,
        ¬ (p₁.1 ∪ p₂.1 ∪ p₃.1 = H.vertexSet ∧
          ∀ ⦃e : Set V⦄, e ∈ H.edgeSet → e ⊆ p₁.1 ∨ e ⊆ p₂.1 ∨ e ⊆ p₃.1) := Iff.rfl

/-- Every member of a hypergraph `k`-tangle is a separation of `H`. -/
theorem IsTangle.isSeparation {H : _root_.Hypergraph V} {k : ℕ} {τ : Set (Set V × Set V)}
    (hτ : IsTangle H k τ) {p : Set V × Set V} (hp : p ∈ τ) : IsSeparation H p.1 p.2 :=
  (hτ.1 p hp).1

/-- Every member of a hypergraph `k`-tangle has separator cardinality strictly less than `k`. -/
theorem IsTangle.encard_lt {H : _root_.Hypergraph V} {k : ℕ} {τ : Set (Set V × Set V)}
    (hτ : IsTangle H k τ) {p : Set V × Set V} (hp : p ∈ τ) : (p.1 ∩ p.2).encard < k :=
  (hτ.1 p hp).2

/-- A hypergraph `k`-tangle never contains both orientations `(A, B)` and `(B, A)`. -/
theorem IsTangle.not_swap_mem {H : _root_.Hypergraph V} {k : ℕ} {τ : Set (Set V × Set V)}
    (hτ : IsTangle H k τ) {A B : Set V} (hAB : (A, B) ∈ τ) (hBA : (B, A) ∈ τ) : False := by
  have hsep := isSeparation_iff.mp (hτ.isSeparation hAB)
  refine hτ.2.2 (A, B) hAB (B, A) hBA (A, B) hAB ⟨?_, fun e he ↦ ?_⟩
  · rw [hsep.2.2.1, Set.union_eq_self_of_subset_right hsep.1]
  · exact (hsep.2.2.2 he).elim .inl (.inr ∘ .inl)

/-- Every separation `(A, B)` in a hypergraph `k`-tangle has nonempty strict right side `B \ A`. -/
theorem IsTangle.right_sdiff_nonempty {H : _root_.Hypergraph V} {k : ℕ} {τ : Set (Set V × Set V)}
    (hτ : IsTangle H k τ) {A B : Set V} (hAB : (A, B) ∈ τ) : (B \ A).Nonempty := by
  by_contra hemp
  have hsep := isSeparation_iff.mp (hτ.isSeparation hAB)
  have hsub : B ⊆ A := Set.sdiff_eq_empty.mp (Set.not_nonempty_iff_eq_empty.mp hemp)
  have hA : A = H.vertexSet := by
    rw [← Set.union_eq_self_of_subset_right hsub]
    exact hsep.2.2.1
  exact hτ.2.2 (A, B) hAB (A, B) hAB (A, B) hAB
    ⟨by simp [hA], fun _ he ↦ .inl (hA ▸ H.subset_vertexSet_of_mem_edgeSet he)⟩

/-- Every hypergraph `k`-tangle `τ` is a regular `k`-profile in `sepUniverse H`. -/
theorem IsTangle.isRegularProfile {H : _root_.Hypergraph V} {k : ℕ} {τ : Set (Set V × Set V)}
    (hτ : IsTangle H k τ) : SetSeparation.IsRegularProfile (sepUniverse H) k τ := by
  refine ⟨⟨fun p hp ↦ ⟨mem_sepUniverse_iff.mpr (hτ.isSeparation hp), hτ.encard_lt hp⟩,
    fun A B hAB hord ↦ hτ.2.1 A B (mem_sepUniverse_iff.mp hAB) hord,
    fun p hp _ q hq _ hle hswap ↦ ?_,
    fun p q hp hq hswap ↦ ?_⟩,
    fun p hp ↦ SetSeparation.not_isCoSmall_iff_sdiff_nonempty.mpr (hτ.right_sdiff_nonempty hp)⟩
  · rw [_root_.SimpleGraph.tsepLe_iff] at hle
    have hp_sep := isSeparation_iff.mp (mem_sepUniverse_iff.mp hp)
    have hq_sep := isSeparation_iff.mp (hτ.isSeparation hq)
    refine hτ.2.2 p.swap hswap q hq q hq ⟨?_, fun e he ↦ ?_⟩
    · refine Set.Subset.antisymm
        (Set.union_subset (Set.union_subset hp_sep.2.1 hq_sep.1) hq_sep.1)
        fun v hv ↦ ?_
      have hvp : v ∈ p.1 ∪ p.2 := hp_sep.2.2.1.symm ▸ hv
      exact hvp.elim (fun h1 ↦ .inl (.inr (hle.1 h1))) (fun h2 ↦ .inl (.inl h2))
    · exact (hp_sep.2.2.2 he).elim (fun h1 ↦ .inr (.inl (h1.trans hle.1))) .inl
  · have hp_sep := isSeparation_iff.mp (hτ.isSeparation hp)
    have hq_sep := isSeparation_iff.mp (hτ.isSeparation hq)
    refine hτ.2.2 p hp q hq (_root_.SimpleGraph.sepSup p q).swap hswap ⟨?_, fun e he ↦ ?_⟩
    · refine Set.Subset.antisymm
        (Set.union_subset (Set.union_subset hp_sep.1 hq_sep.1)
          (Set.inter_subset_left.trans hp_sep.2.1))
        fun v hv ↦ ?_
      have hvp : v ∈ p.1 ∪ p.2 := hp_sep.2.2.1.symm ▸ hv
      have hvq : v ∈ q.1 ∪ q.2 := hq_sep.2.2.1.symm ▸ hv
      exact hvp.elim (fun h1 ↦ .inl (.inl h1)) fun h2 ↦
        hvq.elim (fun hq1 ↦ .inl (.inr hq1)) (fun hq2 ↦ .inr ⟨h2, hq2⟩)
    · exact (hp_sep.2.2.2 he).elim .inl fun hp2 ↦
        (hq_sep.2.2.2 he).elim (.inr ∘ .inl) fun hq2 ↦ .inr (.inr (Set.subset_inter hp2 hq2))

/-- Restriction of an ambient separation family `τ` to the intrinsic vertex subtype
`H.vertexSet`. -/
def toVertexSepSet (H : _root_.Hypergraph V) (τ : Set (Set V × Set V)) :
    Set (Set H.vertexSet × Set H.vertexSet) :=
  {p | (Subtype.val '' p.1, Subtype.val '' p.2) ∈ τ}

/-- Definitional unfolding of `PaperLib.Hypergraph.toVertexSepSet`. -/
lemma toVertexSepSet_def (H : _root_.Hypergraph V) (τ : Set (Set V × Set V)) :
    toVertexSepSet H τ = {p | (Subtype.val '' p.1, Subtype.val '' p.2) ∈ τ} := by rfl

@[simp, grind =]
lemma mem_toVertexSepSet_iff {H : _root_.Hypergraph V} {τ : Set (Set V × Set V)}
    {p : Set H.vertexSet × Set H.vertexSet} :
    p ∈ toVertexSepSet H τ ↔ (Subtype.val '' p.1, Subtype.val '' p.2) ∈ τ := Iff.rfl

/-- Every hypergraph `k`-tangle `τ` induces a regular `k`-profile `toVertexSepSet H τ` in the
intrinsic vertex-set separation universe `vertexSepUniverse H`. -/
theorem IsTangle.isRegularProfile_vertexSepUniverse {H : _root_.Hypergraph V} {k : ℕ}
    {τ : Set (Set V × Set V)} (hτ : IsTangle H k τ) :
    SetSeparation.IsRegularProfile (vertexSepUniverse H) k (toVertexSepSet H τ) := by
  have hreg := hτ.isRegularProfile
  have henc : ∀ A B : Set H.vertexSet,
      ((Subtype.val '' A) ∩ (Subtype.val '' B)).encard = (A ∩ B).encard := fun A B ↦ by
    rw [← Set.image_inter Subtype.val_injective, Subtype.val_injective.encard_image]
  refine ⟨⟨fun p hp ↦ ?_, fun A B hAB hord ↦ ?_, fun p hp hord q hq hne hle hswap ↦ ?_,
    fun p q hp hq hswap ↦ ?_⟩, fun p hp hco ↦ ?_⟩
  · refine ⟨mem_vertexSepUniverse_iff_isSeparation_image.mpr (hτ.isSeparation hp), ?_⟩
    simpa only [henc] using hτ.encard_lt hp
  · exact hτ.2.1 _ _ (mem_vertexSepUniverse_iff_isSeparation_image.mp hAB)
      (by simpa only [henc] using hord)
  · have hp_img : IsSeparation H (Subtype.val '' p.1) (Subtype.val '' p.2) :=
      mem_vertexSepUniverse_iff_isSeparation_image.mp hp
    have hord_img : ((Subtype.val '' p.1) ∩ (Subtype.val '' p.2)).encard < k := by
      simpa only [henc] using hord
    have hne_img : (Subtype.val '' p.1, Subtype.val '' p.2) ≠
        (Subtype.val '' q.1, Subtype.val '' q.2).swap := fun heq ↦
      hne (Prod.ext
        (Set.image_injective.mpr Subtype.val_injective (congrArg Prod.fst heq))
        (Set.image_injective.mpr Subtype.val_injective (congrArg Prod.snd heq)))
    have hle_img : _root_.SimpleGraph.TSepLe (Subtype.val '' p.1, Subtype.val '' p.2)
        (Subtype.val '' q.1, Subtype.val '' q.2) := by
      rw [_root_.SimpleGraph.tsepLe_iff] at hle ⊢
      exact ⟨Set.image_mono hle.1, Set.image_mono hle.2⟩
    exact hreg.isProfile.swap_notMem_of_tsepLe (mem_sepUniverse_iff.mpr hp_img) hord_img hq hne_img
      hle_img hswap
  · have hsup_eq : (Subtype.val '' (_root_.SimpleGraph.sepSup p q).swap.1,
        Subtype.val '' (_root_.SimpleGraph.sepSup p q).swap.2) =
        (_root_.SimpleGraph.sepSup (Subtype.val '' p.1, Subtype.val '' p.2)
          (Subtype.val '' q.1, Subtype.val '' q.2)).swap :=
      Prod.ext (Set.image_inter Subtype.val_injective) (Set.image_union _ _ _)
    exact hreg.isProfile.sepSup_swap_notMem hp hq (hsup_eq ▸ hswap)
  · rw [SetSeparation.isCoSmall_iff] at hco
    exact hreg.not_isCoSmall hp (SetSeparation.isCoSmall_iff.mpr (Set.image_mono hco))

/-- Direct hypergraph tangle specialization of the profile cross-counting inequality for distinct
maximal elements of a `k`-tangle `τ` on an arbitrary hypergraph `H`. -/
theorem IsTangle.ncard_inter_sep_lt {H : _root_.Hypergraph V} {k : ℕ} {τ : Set (Set V × Set V)}
    (hτ : IsTangle H k τ) {A B C D : Set V}
    (hAB : SetSeparation.IsMaximalSep τ (A, B)) (hCD : SetSeparation.IsMaximalSep τ (C, D))
    (hne : (A, B) ≠ (C, D)) :
    (A ∩ (C ∩ D)).ncard + (C ∩ (A ∩ B)).ncard < (B ∩ (C ∩ D)).ncard + (D ∩ (A ∩ B)).ncard := by
  have hsepAB_raw : IsSeparation H A B := hτ.isSeparation hAB.mem
  have hsepCD_raw : IsSeparation H C D := hτ.isSeparation hCD.mem
  have hsepAB := isSeparation_iff.mp hsepAB_raw
  have hsepCD := isSeparation_iff.mp hsepCD_raw
  let pAB : Set H.vertexSet × Set H.vertexSet := (Subtype.val ⁻¹' A, Subtype.val ⁻¹' B)
  let pCD : Set H.vertexSet × Set H.vertexSet := (Subtype.val ⁻¹' C, Subtype.val ⁻¹' D)
  have himg {S : Set V} (hS : S ⊆ H.vertexSet) :
      Subtype.val '' (Subtype.val ⁻¹' S : Set H.vertexSet) = S :=
    Set.image_preimage_eq_iff.mpr (by simpa only [Subtype.range_coe_subtype, Set.ofPred_mem_eq])
  have hmax_pre {X Y : Set V} (hsep : IsSeparation H X Y)
      (hmax : SetSeparation.IsMaximalSep τ (X, Y)) :
      SetSeparation.IsMaximalSep (toVertexSepSet H τ) (Subtype.val ⁻¹' X, Subtype.val ⁻¹' Y) := by
    have hsep' := isSeparation_iff.mp hsep
    rw [SetSeparation.isMaximalSep_iff]
    refine ⟨?_, fun t ht hle ↦ ?_⟩
    · rw [mem_toVertexSepSet_iff]
      dsimp only
      rw [himg hsep'.1, himg hsep'.2.1]
      exact hmax.mem
    · rw [_root_.SimpleGraph.tsepLe_iff] at hle
      have hle' : _root_.SimpleGraph.TSepLe (X, Y) (Subtype.val '' t.1, Subtype.val '' t.2) := by
        rw [_root_.SimpleGraph.tsepLe_iff]
        refine ⟨?_, ?_⟩
        · rw [← himg hsep'.1]; exact Set.image_mono hle.1
        · rw [← himg hsep'.2.1]; exact Set.image_mono hle.2
      have heq := Prod.mk.inj (hmax.eq_of_tsepLe ht hle')
      exact Prod.ext
        (by dsimp only; rw [heq.1, Set.preimage_image_eq _ Subtype.val_injective])
        (by dsimp only; rw [heq.2, Set.preimage_image_eq _ Subtype.val_injective])
  have hne_pre : pAB ≠ pCD := fun heq ↦ by
    have hinj := Prod.mk.inj heq
    exact hne (Prod.ext
      (by dsimp only; rw [← himg hsepAB.1, ← himg hsepCD.1, hinj.1])
      (by dsimp only; rw [← himg hsepAB.2.1, ← himg hsepCD.2.1, hinj.2]))
  have hlt := hτ.isRegularProfile_vertexSepUniverse.isProfile.ncard_inter_sep_lt
    (isUniverse_vertexSepUniverse H)
    (hmax_pre (hτ.isSeparation hAB.mem) hAB) (hmax_pre (hτ.isSeparation hCD.mem) hCD) hne_pre
  have hncard_pre (X Y Z : Set V) (hX : X ⊆ H.vertexSet) :
      ((Subtype.val ⁻¹' X : Set H.vertexSet) ∩ (Subtype.val ⁻¹' Y ∩ Subtype.val ⁻¹' Z)).ncard =
        (X ∩ (Y ∩ Z)).ncard := by
    have heq : Subtype.val '' ((Subtype.val ⁻¹' X : Set H.vertexSet) ∩
        (Subtype.val ⁻¹' Y ∩ Subtype.val ⁻¹' Z)) = X ∩ (Y ∩ Z) := by
      change Subtype.val '' (Subtype.val ⁻¹' (X ∩ (Y ∩ Z))) = X ∩ (Y ∩ Z)
      exact himg (Set.inter_subset_left.trans hX)
    rw [← heq, Set.ncard_image_of_injective _ Subtype.val_injective]
  rwa [hncard_pre A C D hsepAB.1,
    hncard_pre C A B hsepCD.1,
    hncard_pre B C D hsepAB.2.1,
    hncard_pre D A B hsepCD.2.1] at hlt

end HypergraphTangles

end Hypergraph

end PaperLib
