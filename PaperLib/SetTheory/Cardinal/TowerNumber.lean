module

public import PaperLib.SetTheory.BanachBiorthogonalConsistency.MartinsAxiom
public import PaperLib.SetTheory.Cardinal.ContinuumInvariants
public import Mathlib.SetTheory.Cardinal.Ordinal

import PaperLib.Topology.SelectionPrinciples.GammaSets
import Mathlib.Data.Nat.Nth

/-!
# The Tower Number and Monotone-Sequence Sandwiching

This module formalizes the tower number $\mathfrak{t}$ on $\mathcal{P}(\mathbb{N})$, its
$\mathrm{ZFC}$ inequality chain $\aleph_1 \le \mathfrak{t} \le \mathfrak{b} \le \mathfrak{c}$
against `Cardinal.boundingNumber` (`PaperLib.SetTheory.Cardinal.ContinuumInvariants`), Booth's
lemma under Martin's Axiom, and the monotone-sequence sandwiching lemma under $\mathfrak{b} >
\aleph_1$:

1. **Almost containment, pseudo-intersections, $\lambda$-towers, and $\mathfrak{t}$**:
   `Set.AlmostContained` ($A \subseteq^* B \iff (A \setminus B).\mathrm{Finite}$),
   `Set.IsPseudoIntersection`, `Set.IsTower`, `Cardinal.towerNumber`, unconditional existence of a
   tower of cardinality at most $\mathfrak{c}$ (`Cardinal.exists_tower_le_continuum`), countable
   diagonalization (`Cardinal.exists_pseudoIntersection_of_countable_chain`), the $\mathrm{ZFC}$
   bounds $\aleph_1 \le \mathfrak{t} \le \mathfrak{c}$, Booth's lemma under Martin's Axiom
   (`Cardinal.lt_towerNumber_of_martinsAxiom`,
   `Cardinal.towerNumber_eq_continuum_of_martinsAxiomFull`), and $\omega_1$-chain
   pseudo-intersection under $\mathrm{MA} + \neg\mathrm{CH}$
   (`Cardinal.exists_pseudoIntersection_omega_one_of_martinsAxiom`).
2. **Comparison with the bounding number $\mathfrak{b}$**:
   the classical inequality `Cardinal.towerNumber_le_boundingNumber`
   ($\mathfrak{t} \le \mathfrak{b}$), yielding the full $\mathrm{ZFC}$ chain
   $\aleph_1 \le \mathfrak{t} \le \mathfrak{b} \le \mathfrak{c}$, together with
   `Cardinal.boundingNumber_eq_continuum_of_martinsAxiomFull` and
   `Cardinal.aleph_one_lt_boundingNumber_of_martinsAxiomFull_not_ch`.
3. **Monotone-sequence sandwiching under $\mathfrak{b} > \aleph_1$**:
   `Cardinal.exists_uncountable_monotone_sandwiched` (and positive-valued variant
   `Cardinal.exists_uncountable_monotone_sandwiched_pos`), extracting an uncountable subfamily
   $J \subseteq I$ uniformly sandwiched between monotone divergent sequences
   $G \le g_i$ and $f_i \le F$.
4. **Concrete witnesses**: positive and negative witnesses on $\mathcal{P}(\mathbb{N})$
   (`Set.almostContained_even_univ`, `Set.not_almostContained_univ_even`,
   `Set.isPseudoIntersection_univ_empty`, `Set.not_isTower_zero`).

## Main declarations

- `Set.AlmostContained`, `Set.almostContained_def`, `Set.almostContained_iff`,
  `Set.AlmostContained.refl`, `Set.AlmostContained.trans`, `Set.AlmostContained.of_subset`,
  `Set.AlmostContained.mono_left`, `Set.AlmostContained.mono_right`,
  `Set.infinite_of_almostContained`
- `Set.IsPseudoIntersection`, `Set.isPseudoIntersection_def`, `Set.isPseudoIntersection_iff`,
  `Set.IsPseudoIntersection.mono`
- `Set.IsTower`, `Set.isTower_def`, `Set.isTower_iff`
- `Cardinal.towerNumber`, `Cardinal.towerNumber_def`, `Cardinal.exists_tower_le_continuum`,
  `Cardinal.towerNumber_le_continuum`, `Cardinal.exists_pseudoIntersection_of_countable_chain`,
  `Cardinal.aleph_one_le_towerNumber`, `Cardinal.exists_pseudoIntersection_of_lt_towerNumber`,
  `Cardinal.lt_towerNumber_of_martinsAxiom`,
  `Cardinal.towerNumber_eq_continuum_of_martinsAxiomFull`,
  `Cardinal.exists_pseudoIntersection_omega_one_of_martinsAxiom`
- `Cardinal.towerNumber_le_boundingNumber`,
  `Cardinal.boundingNumber_eq_continuum_of_martinsAxiomFull`,
  `Cardinal.aleph_one_lt_boundingNumber_of_martinsAxiomFull_not_ch`
- `Cardinal.exists_uncountable_monotone_sandwiched`,
  `Cardinal.exists_uncountable_monotone_sandwiched_pos`
- `Set.almostContained_even_univ`, `Set.not_almostContained_univ_even`,
  `Set.isPseudoIntersection_univ_empty`, `Set.not_isTower_zero`

## References

* Florent P. Baudier, Christian Rosendal, *Abstract embeddability ranks*, arXiv:2305.13505
  (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Set
open scoped Cardinal Ordinal

/-! ### Almost containment, pseudo-intersections, and towers on `ℕ` -/

namespace Set

/-- A subset `A : Set ℕ` is *almost contained* in `B : Set ℕ` (`AlmostContained A B`, written
$A \subseteq^* B$) if the difference `A \ B` is finite. -/
def AlmostContained (A B : Set ℕ) : Prop :=
  (A \ B).Finite

/-- Definitional equality unfolding `Set.AlmostContained`. -/
theorem almostContained_def (A B : Set ℕ) :
    AlmostContained A B = (A \ B).Finite := rfl

/-- Defining equivalence for `Set.AlmostContained`. -/
@[simp, grind =]
theorem almostContained_iff {A B : Set ℕ} :
    AlmostContained A B ↔ (A \ B).Finite := Iff.rfl

/-- Almost containment is reflexive. -/
theorem AlmostContained.refl (A : Set ℕ) : AlmostContained A A := by
  simp

/-- Almost containment is transitive. -/
theorem AlmostContained.trans {A B C : Set ℕ} (hAB : AlmostContained A B)
    (hBC : AlmostContained B C) : AlmostContained A C := by
  rw [almostContained_iff] at hAB hBC ⊢
  refine (hAB.union hBC).subset fun x ⟨hxA, hxC⟩ ↦ ?_
  by_cases hxB : x ∈ B
  · exact Or.inr ⟨hxB, hxC⟩
  · exact Or.inl ⟨hxA, hxB⟩

/-- Ordinary subset inclusion implies almost containment. -/
theorem AlmostContained.of_subset {A B : Set ℕ} (hAB : A ⊆ B) : AlmostContained A B := by
  rw [almostContained_iff, sdiff_eq_empty.mpr hAB]
  exact finite_empty

/-- Almost containment is antitone in the left argument under set inclusion. -/
theorem AlmostContained.mono_left {A₁ A₂ B : Set ℕ} (hsub : A₁ ⊆ A₂)
    (h : AlmostContained A₂ B) : AlmostContained A₁ B :=
  (AlmostContained.of_subset hsub).trans h

/-- Almost containment is monotone in the right argument under set inclusion. -/
theorem AlmostContained.mono_right {A B₁ B₂ : Set ℕ} (h : AlmostContained A B₁)
    (hsub : B₁ ⊆ B₂) : AlmostContained A B₂ :=
  h.trans (AlmostContained.of_subset hsub)

/-- If `A` is infinite and `A ⊆* B`, then `B` is infinite. -/
theorem infinite_of_almostContained {A B : Set ℕ} (hA : A.Infinite) (hAB : AlmostContained A B) :
    B.Infinite := by
  refine (hA.sdiff (almostContained_iff.mp hAB)).mono fun x hx ↦ ?_
  by_contra hxB
  exact hx.2 ⟨hx.1, hxB⟩

/-- An infinite set `D : Set ℕ` is a *pseudo-intersection* of a family `C : Set (Set ℕ)` if
`D ⊆* A` for every `A ∈ C`. -/
def IsPseudoIntersection (D : Set ℕ) (C : Set (Set ℕ)) : Prop :=
  D.Infinite ∧ ∀ A ∈ C, AlmostContained D A

/-- Definitional equality unfolding `Set.IsPseudoIntersection`. -/
theorem isPseudoIntersection_def (D : Set ℕ) (C : Set (Set ℕ)) :
    IsPseudoIntersection D C = (D.Infinite ∧ ∀ A ∈ C, AlmostContained D A) := rfl

/-- Defining equivalence for `Set.IsPseudoIntersection`. -/
@[simp, grind =]
theorem isPseudoIntersection_iff {D : Set ℕ} {C : Set (Set ℕ)} :
    IsPseudoIntersection D C ↔ D.Infinite ∧ ∀ A ∈ C, AlmostContained D A := Iff.rfl

/-- Passing to a subfamily preserves pseudo-intersections. -/
theorem IsPseudoIntersection.mono {D : Set ℕ} {C₁ C₂ : Set (Set ℕ)}
    (h : IsPseudoIntersection D C₂) (hsub : C₁ ⊆ C₂) : IsPseudoIntersection D C₁ :=
  ⟨h.1, fun A hA ↦ h.2 A (hsub hA)⟩

/-- An `α`-indexed family `A : Set.Iio α → Set ℕ` is an *`α`-tower* (`IsTower α A`) if each `A i`
is infinite, `A j ⊆* A i` whenever `i < j`, and `Set.range A` admits no infinite
pseudo-intersection. -/
def IsTower (α : Ordinal.{0}) (A : Set.Iio α → Set ℕ) : Prop :=
  (∀ i, (A i).Infinite) ∧ (∀ i j, i < j → AlmostContained (A j) (A i)) ∧
    ¬ ∃ D : Set ℕ, IsPseudoIntersection D (Set.range A)

/-- Definitional equality unfolding `Set.IsTower`. -/
theorem isTower_def (α : Ordinal.{0}) (A : Set.Iio α → Set ℕ) :
    IsTower α A =
      ((∀ i, (A i).Infinite) ∧ (∀ i j, i < j → AlmostContained (A j) (A i)) ∧
        ¬ ∃ D : Set ℕ, IsPseudoIntersection D (Set.range A)) := rfl

/-- Defining equivalence for `Set.IsTower`. -/
@[simp, grind =]
theorem isTower_iff {α : Ordinal.{0}} {A : Set.Iio α → Set ℕ} :
    IsTower α A ↔
      (∀ i, (A i).Infinite) ∧ (∀ i j, i < j → AlmostContained (A j) (A i)) ∧
        ¬ ∃ D : Set ℕ, IsPseudoIntersection D (Set.range A) := Iff.rfl

/-! ### Concrete almost-subset and tower witnesses -/

/-- Positive witness on `ℕ`: the set of even natural numbers is almost contained in `Set.univ`. -/
theorem almostContained_even_univ : AlmostContained {n : ℕ | Even n} Set.univ :=
  AlmostContained.of_subset (Set.subset_univ _)

/-- Negative witness on `ℕ`: `Set.univ` is not almost contained in the even natural numbers. -/
theorem not_almostContained_univ_even : ¬ AlmostContained Set.univ {n : ℕ | Even n} := by
  rw [almostContained_iff]
  intro hfin
  have hsub : Set.range (fun k : ℕ ↦ 2 * k + 1) ⊆ Set.univ \ {n : ℕ | Even n} := by
    rintro _ ⟨k, rfl⟩
    refine ⟨Set.mem_univ _, ?_⟩
    rw [Set.mem_ofPred_eq, Nat.not_even_iff_odd]
    exact ⟨k, rfl⟩
  have hinf : (Set.range (fun k : ℕ ↦ 2 * k + 1)).Infinite :=
    Set.infinite_range_of_injective fun a b hab ↦ by omega
  exact hinf (hfin.subset hsub)

/-- Positive witness for `Set.IsPseudoIntersection`: `Set.univ` is a pseudo-intersection of `∅`. -/
theorem isPseudoIntersection_univ_empty : IsPseudoIntersection Set.univ (∅ : Set (Set ℕ)) :=
  ⟨Set.infinite_univ, fun _ h ↦ False.elim h⟩

/-- No `0`-indexed family of subsets of `ℕ` is a tower, since `Set.univ` pseudo-intersects `∅`. -/
theorem not_isTower_zero (A : Set.Iio (0 : Ordinal.{0}) → Set ℕ) : ¬ IsTower 0 A := by
  intro h
  apply h.2.2
  refine ⟨Set.univ, Set.infinite_univ, ?_⟩
  rintro _ ⟨⟨i, hi⟩, rfl⟩
  exact False.elim (by simp at hi)

end Set

/-! ### The tower number `𝔱` and Martin's Axiom -/

namespace Cardinal

/-- The **tower number** $\mathfrak{t}$ is the least cardinality $|\alpha|$ of a $\lambda$-tower
in $\mathcal{P}(\mathbb{N})$. -/
noncomputable def towerNumber : Cardinal.{0} :=
  sInf {κ : Cardinal.{0} | ∃ (α : Ordinal.{0}) (A : Set.Iio α → Set ℕ),
    α.card = κ ∧ Set.IsTower α A}

/-- Definitional equality unfolding `Cardinal.towerNumber`. -/
theorem towerNumber_def :
    towerNumber =
      sInf {κ : Cardinal.{0} | ∃ (α : Ordinal.{0}) (A : Set.Iio α → Set ℕ),
        α.card = κ ∧ Set.IsTower α A} := rfl

private noncomputable def towerBuildStep (α : Ordinal.{0})
    (rec : ∀ β : Ordinal.{0}, β < α → Option (Set ℕ)) : Option (Set ℕ) := by
  classical
  exact if h : (∀ (β : Ordinal.{0}) (hβ : β < α), (rec β hβ).isSome) ∧
      ∃ D : Set ℕ, Set.IsPseudoIntersection D
        {S : Set ℕ | ∃ (β : Ordinal.{0}) (hβ : β < α), rec β hβ = some S} then
    some (Set.range fun n : ℕ ↦ Nat.nth (· ∈ h.2.choose) (2 * n))
  else none

private noncomputable def towerBuild : Ordinal.{0} → Option (Set ℕ) :=
  Ordinal.lt_wf.fix towerBuildStep

private lemma towerBuild_eq (α : Ordinal.{0}) :
    towerBuild α = towerBuildStep α (fun β _ ↦ towerBuild β) :=
  WellFounded.fix_eq Ordinal.lt_wf towerBuildStep α

private lemma towerBuild_spec {α : Ordinal.{0}} {S : Set ℕ} (hS : towerBuild α = some S) :
    ∃ D : Set ℕ, Set.IsPseudoIntersection D
        {T : Set ℕ | ∃ β < α, towerBuild β = some T} ∧
      S.Infinite ∧ S ⊆ D ∧ (D \ S).Infinite := by
  rw [towerBuild_eq] at hS
  dsimp only [towerBuildStep] at hS
  split_ifs at hS with h
  · obtain rfl := Option.some.inj hS
    let D := h.2.choose
    have hD : Set.IsPseudoIntersection D
        {T : Set ℕ | ∃ β < α, towerBuild β = some T} :=
      ⟨h.2.choose_spec.1, fun T ⟨β, hβ, hT⟩ ↦ h.2.choose_spec.2 T ⟨β, hβ, hT⟩⟩
    let e : ℕ → ℕ := Nat.nth (· ∈ D)
    have he_mono : StrictMono e := Nat.nth_strictMono hD.1
    have he_mem : ∀ k, e k ∈ D := Nat.nth_mem_of_infinite hD.1
    refine ⟨D, hD, ?_, ?_, ?_⟩
    · exact Set.infinite_range_of_injective fun a b hab ↦ by
        have h' : 2 * a = 2 * b := he_mono.injective hab
        omega
    · rintro _ ⟨n, rfl⟩
      exact he_mem (2 * n)
    · have hsub : Set.range (fun n : ℕ ↦ e (2 * n + 1)) ⊆
          D \ Set.range (fun n : ℕ ↦ e (2 * n)) := by
        rintro _ ⟨n, rfl⟩
        refine ⟨he_mem (2 * n + 1), ?_⟩
        rintro ⟨m, hm⟩
        have h' : 2 * m = 2 * n + 1 := he_mono.injective hm
        omega
      have hinf : (Set.range (fun n : ℕ ↦ e (2 * n + 1))).Infinite :=
        Set.infinite_range_of_injective fun a b hab ↦ by
          have h' : 2 * a + 1 = 2 * b + 1 := he_mono.injective hab
          omega
      exact hinf.mono hsub

/-- Unconditional existence of a tower of cardinality at most $\mathfrak{c}$, constructed by
transfinite recursion splitting pseudo-intersections into infinite disjoint halves. -/
theorem exists_tower_le_continuum :
    ∃ (α : Ordinal.{0}) (A : Set.Iio α → Set ℕ), α.card ≤ 𝔠 ∧ Set.IsTower α A := by
  let κ : Cardinal.{0} := Order.succ 𝔠
  let μ : Ordinal.{0} := κ.ord
  have hstop : ∃ α : Ordinal.{0}, α < μ ∧ towerBuild α = none := by
    by_contra! hsome
    have hget : ∀ x : μ.ToType, ∃ S : Set ℕ, towerBuild x.toOrd.val = some S := fun x ↦
      Option.ne_none_iff_exists'.mp (hsome x.toOrd.val x.toOrd.property)
    choose g hg using hget
    have hg_inj : Function.Injective g := fun x y hxy ↦ by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · obtain ⟨D, hD, _, hsub, hdiff⟩ := towerBuild_spec (hg y)
        have hmem : g x ∈ {T : Set ℕ | ∃ β < y.toOrd.val, towerBuild β = some T} :=
          ⟨x.toOrd.val, Ordinal.ToType.mk.symm.strictMono hlt, hg x⟩
        have hDA : Set.AlmostContained D (g y) :=
          (hD.2 (g x) hmem).mono_right (by rw [hxy])
        exact hdiff (Set.almostContained_iff.mp hDA)
      · obtain ⟨D, hD, _, hsub, hdiff⟩ := towerBuild_spec (hg x)
        have hmem : g y ∈ {T : Set ℕ | ∃ β < x.toOrd.val, towerBuild β = some T} :=
          ⟨y.toOrd.val, Ordinal.ToType.mk.symm.strictMono hgt, hg y⟩
        have hDA : Set.AlmostContained D (g x) :=
          (hD.2 (g y) hmem).mono_right (by rw [← hxy])
        exact hdiff (Set.almostContained_iff.mp hDA)
    have hle : κ ≤ 𝔠 := by
      calc
        κ = #μ.ToType := by simp [μ]
        _ ≤ #(Set ℕ) := Cardinal.mk_le_of_injective hg_inj
        _ = 𝔠 := Cardinal.mk_set_nat
    exact (Order.lt_succ 𝔠).not_ge hle
  obtain ⟨α₁, hα₁_lt, hα₁_none⟩ := hstop
  obtain ⟨α₀, hα₀_none, hα₀_min⟩ :=
    Ordinal.lt_wf.has_min {α | towerBuild α = none} ⟨α₁, hα₁_none⟩
  have hα₀_le : α₀ ≤ α₁ := not_lt.mp fun hlt ↦ hα₀_min α₁ hα₁_none hlt
  have hα₀_lt : α₀ < μ := lt_of_le_of_lt hα₀_le hα₁_lt
  have hα₀_card : α₀.card ≤ 𝔠 := by
    rw [← Order.lt_succ_iff]
    exact lt_ord.mp hα₀_lt
  have hprev_some : ∀ i : Set.Iio α₀, ∃ S : Set ℕ, towerBuild i.val = some S := fun i ↦
    Option.ne_none_iff_exists'.mp fun hnone ↦ hα₀_min i.val hnone i.property
  choose A hA using hprev_some
  refine ⟨α₀, A, hα₀_card, fun i ↦ ?_, fun i j hij ↦ ?_, ?_⟩
  · obtain ⟨_, -, hinf, -, -⟩ := towerBuild_spec (hA i)
    exact hinf
  · obtain ⟨D, hD, _, hsub, _⟩ := towerBuild_spec (hA j)
    have hmem : A i ∈ {T : Set ℕ | ∃ β < j.val, towerBuild β = some T} := ⟨i.val, hij, hA i⟩
    exact (hD.2 (A i) hmem).mono_left hsub
  · rintro ⟨D, hD⟩
    have hEq : towerBuild α₀ = none := hα₀_none
    rw [towerBuild_eq] at hEq
    dsimp only [towerBuildStep] at hEq
    have hcond : (∀ (β : Ordinal.{0}) (hβ : β < α₀), (towerBuild β).isSome) ∧
        ∃ D' : Set ℕ, Set.IsPseudoIntersection D'
          {S : Set ℕ | ∃ (β : Ordinal.{0}) (hβ : β < α₀), towerBuild β = some S} := by
      refine ⟨fun β hβ ↦ ?_, D, hD.mono ?_⟩
      · rw [hA ⟨β, hβ⟩]; rfl
      · rintro S ⟨β, hβ, hS⟩
        refine ⟨⟨β, hβ⟩, ?_⟩
        exact Option.some.inj ((hA ⟨β, hβ⟩).symm.trans hS)
    split_ifs at hEq

/-- In $\mathrm{ZFC}$, the tower number satisfies $\mathfrak{t} \le \mathfrak{c}$. -/
theorem towerNumber_le_continuum : towerNumber ≤ 𝔠 := by
  obtain ⟨α, A, hcard, htower⟩ := exists_tower_le_continuum
  exact (csInf_le' (s := {κ : Cardinal.{0} | ∃ (α : Ordinal.{0}) (A : Set.Iio α → Set ℕ),
    α.card = κ ∧ Set.IsTower α A}) ⟨α, A, rfl, htower⟩).trans hcard

private lemma towerNumber_mem :
    ∃ (α : Ordinal.{0}) (A : Set.Iio α → Set ℕ), α.card = towerNumber ∧ Set.IsTower α A := by
  obtain ⟨α, A, _, htower⟩ := exists_tower_le_continuum
  exact csInf_mem (s := {κ : Cardinal.{0} | ∃ (α : Ordinal.{0}) (A : Set.Iio α → Set ℕ),
    α.card = κ ∧ Set.IsTower α A}) ⟨α.card, α, A, rfl, htower⟩

/-- Any countable $\subseteq^*$-decreasing family of infinite subsets of $\mathbb{N}$ indexed by
a countable linear order has an infinite pseudo-intersection. -/
theorem exists_pseudoIntersection_of_countable_chain {I : Type*} [LinearOrder I] [Countable I]
    (A : I → Set ℕ) (hinf : ∀ i, (A i).Infinite)
    (hdec : ∀ i j, i < j → Set.AlmostContained (A j) (A i)) :
    ∃ D : Set ℕ, Set.IsPseudoIntersection D (Set.range A) := by
  rcases isEmpty_or_nonempty I with hEmpty | hNe
  · refine ⟨Set.univ, Set.infinite_univ, ?_⟩
    rintro _ ⟨i, rfl⟩
    exact False.elim (hEmpty.false i)
  · obtain ⟨e, he⟩ := exists_surjective_nat I
    have hS_inf : ∀ n : ℕ, (⋂ k ≤ n, A (e k)).Infinite := fun n ↦ by
      let F : Finset I := (Finset.range (n + 1)).image e
      have hF : F.Nonempty :=
        ⟨e 0, Finset.mem_image_of_mem e (Finset.mem_range.mpr (Nat.zero_lt_succ n))⟩
      let m : I := F.max' hF
      have hfin : (A m \ ⋂ k ≤ n, A (e k)).Finite := by
        have heq : (A m \ ⋂ k ≤ n, A (e k)) = ⋃ k ≤ n, (A m \ A (e k)) := by
          ext x
          simp only [Set.mem_sdiff, Set.mem_iInter, Set.mem_iUnion, exists_prop, not_forall]
          exact ⟨fun ⟨hx, k, hk, hxk⟩ ↦ ⟨k, hk, hx, hxk⟩,
            fun ⟨k, hk, hx, hxk⟩ ↦ ⟨hx, k, hk, hxk⟩⟩
        rw [heq]
        refine (Set.finite_le_nat n).biUnion fun k hk ↦ ?_
        have hkm : e k ≤ m := F.le_max' (e k)
          (Finset.mem_image_of_mem e (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)))
        rcases eq_or_lt_of_le hkm with hEq | hlt
        · rw [hEq]; exact Set.AlmostContained.refl (A m)
        · exact hdec (e k) m hlt
      exact Set.infinite_of_almostContained (hinf m) (Set.almostContained_iff.mpr hfin)
    have hstep : ∀ n m : ℕ, ∃ y : ℕ, y ∈ (⋂ k ≤ n, A (e k)) ∧ m < y :=
      fun n m ↦ (hS_inf n).exists_gt m
    let x : ℕ → ℕ := Nat.rec ((hstep 0 0).choose) fun n prev ↦ (hstep (n + 1) prev).choose
    have hx_mem : ∀ n, x n ∈ ⋂ k ≤ n, A (e k) := fun n ↦ by
      cases n with
      | zero => exact (hstep 0 0).choose_spec.1
      | succ n => exact (hstep (n + 1) (x n)).choose_spec.1
    have hx_mono : StrictMono x := strictMono_nat_of_lt_succ fun n ↦
      (hstep (n + 1) (x n)).choose_spec.2
    refine ⟨Set.range x, Set.infinite_range_of_injective hx_mono.injective, ?_⟩
    rintro _ ⟨i, rfl⟩
    obtain ⟨k, rfl⟩ := he i
    rw [Set.almostContained_iff]
    refine ((Set.finite_lt_nat k).image x).subset ?_
    rintro y ⟨⟨n, rfl⟩, hn⟩
    refine ⟨n, ?_, rfl⟩
    by_contra hkn
    exact hn (Set.mem_iInter₂.mp (hx_mem n) k (not_lt.mp hkn))

/-- In $\mathrm{ZFC}$, the tower number satisfies $\aleph_1 \le \mathfrak{t}$. -/
theorem aleph_one_le_towerNumber : ℵ₁ ≤ towerNumber := by
  obtain ⟨α, A, _, htower⟩ := exists_tower_le_continuum
  refine le_csInf ⟨α.card, α, A, rfl, htower⟩ ?_
  rintro _ ⟨β, B, rfl, hB⟩
  rw [Cardinal.aleph_one_le_iff]
  by_contra! hle
  have hcnt_toType : Countable β.ToType := by
    rw [← Cardinal.mk_le_aleph0_iff, Cardinal.mk_toType]
    exact hle
  have hcnt : Countable (Set.Iio β) := Ordinal.ToType.mk.injective.countable
  exact hB.2.2 (exists_pseudoIntersection_of_countable_chain B hB.1 hB.2.1)

/-- Every $\subseteq^*$-decreasing family of infinite subsets of $\mathbb{N}$ of length below
$\mathfrak{t}$ admits an infinite pseudo-intersection. -/
theorem exists_pseudoIntersection_of_lt_towerNumber {α : Ordinal.{0}}
    (hα : α.card < towerNumber) (A : Set.Iio α → Set ℕ) (hinf : ∀ i, (A i).Infinite)
    (hdec : ∀ i j, i < j → Set.AlmostContained (A j) (A i)) :
    ∃ D : Set ℕ, Set.IsPseudoIntersection D (Set.range A) := by
  by_contra hnone
  have hle : towerNumber ≤ α.card := csInf_le' ⟨α, A, rfl, hinf, hdec, hnone⟩
  exact hα.not_ge hle

/-- **Booth's Lemma**: Martin's Axiom $\mathrm{MA}(\kappa)$ implies $\kappa < \mathfrak{t}$. -/
theorem lt_towerNumber_of_martinsAxiom {κ : Cardinal.{0}} (hma : MartinsAxiom.{0} κ) :
    κ < towerNumber := by
  by_contra! hle
  obtain ⟨α, A, hα, htower⟩ := towerNumber_mem
  let A' : α.ToType → Set ℕ := fun x ↦ A x.toOrd
  have hsfip : Forcing.HasStrongFinInter A' := by
    intro F
    rcases F.eq_empty_or_nonempty with rfl | hF
    · simpa using Set.infinite_univ
    · let m : α.ToType := F.max' hF
      have hfin : (A' m \ ⋂ i ∈ F, A' i).Finite := by
        have heq : (A' m \ ⋂ i ∈ F, A' i) = ⋃ i ∈ F, (A' m \ A' i) := by
          ext x
          simp only [Set.mem_sdiff, Set.mem_iInter, Set.mem_iUnion, exists_prop, not_forall]
          exact ⟨fun ⟨hx, i, hi, hxi⟩ ↦ ⟨i, hi, hx, hxi⟩,
            fun ⟨i, hi, hx, hxi⟩ ↦ ⟨hx, i, hi, hxi⟩⟩
        rw [heq]
        refine F.finite_toSet.biUnion fun i hi ↦ ?_
        have him : i ≤ m := F.le_max' i hi
        rcases eq_or_lt_of_le him with hEq | hlt
        · rw [hEq]; exact Set.AlmostContained.refl (A' m)
        · exact htower.2.1 i.toOrd m.toOrd (Ordinal.ToType.mk.symm.strictMono hlt)
      exact Set.infinite_of_almostContained (htower.1 m.toOrd) (Set.almostContained_iff.mpr hfin)
  have hmk : #α.ToType ≤ κ := by
    rw [Cardinal.mk_toType, hα]
    exact hle
  obtain ⟨P, hP_inf, hP_pseudo⟩ :=
    Forcing.exists_pseudoIntersection_of_martinsAxiom hma hmk hsfip
  apply htower.2.2
  refine ⟨P, hP_inf, ?_⟩
  rintro _ ⟨i, rfl⟩
  rw [Set.almostContained_iff]
  simpa [A'] using hP_pseudo (Ordinal.ToType.mk i)

/-- Under full Martin's Axiom ($\mathrm{MA}$), $\mathfrak{t} = \mathfrak{c}$. -/
theorem towerNumber_eq_continuum_of_martinsAxiomFull (hma : MartinsAxiomFull.{0}) :
    towerNumber = 𝔠 := by
  refine le_antisymm towerNumber_le_continuum ?_
  by_contra! hlt
  exact (lt_towerNumber_of_martinsAxiom (martinsAxiomFull_iff.mp hma towerNumber hlt)).false

/-- Under $\mathrm{MA} + \neg\mathrm{CH}$, $\omega_1$-indexed $\subseteq^*$-decreasing
families of infinite subsets of $\mathbb{N}$ admit an infinite pseudo-intersection. -/
theorem exists_pseudoIntersection_omega_one_of_martinsAxiom
    (hma : MartinsAxiomFull.{0}) (hnc : ¬ ContinuumHypothesis)
    (A : Set.Iio (Ordinal.omega 1 : Ordinal.{0}) → Set ℕ) (hinf : ∀ i, (A i).Infinite)
    (hdec : ∀ i j, i < j → Set.AlmostContained (A j) (A i)) :
    ∃ D : Set ℕ, Set.IsPseudoIntersection D (Set.range A) := by
  have hma1 : MartinsAxiom.{0} (ℵ₁ : Cardinal.{0}) :=
    hma.martinsAxiom_aleph_one_of_not_continuumHypothesis hnc
  have hlt : (Ordinal.omega 1 : Ordinal.{0}).card < towerNumber := by
    rw [← Cardinal.ord_aleph 1, card_ord]
    exact lt_towerNumber_of_martinsAxiom hma1
  exact exists_pseudoIntersection_of_lt_towerNumber hlt A hinf hdec

/-! ### Comparison with the bounding number `𝔟` -/

/-- In $\mathrm{ZFC}$, the tower number does not exceed the bounding number
($\mathfrak{t} \le \mathfrak{b}$). -/
theorem towerNumber_le_boundingNumber : towerNumber ≤ boundingNumber := by
  rw [le_boundingNumber_iff]
  intro F hF_unb
  by_contra! hlt
  apply hF_unb
  rw [Topology.isEventuallyBoundedSeq_iff_lt]
  let α : Ordinal.{0} := (#F).ord
  have hα_card : α.card < towerNumber := by simpa [α] using hlt
  have hmk : #α.ToType = #F := by simp [α]
  obtain ⟨e₀⟩ := Cardinal.eq.mp hmk
  let f : Set.Iio α → ℕ → ℕ := fun ξ ↦ (e₀ (Ordinal.ToType.mk ξ)).val
  have hf_surj : ∀ h ∈ F, ∃ ξ : Set.Iio α, f ξ = h := fun h hh ↦ by
    refine ⟨Ordinal.ToType.mk.symm (e₀.symm ⟨h, hh⟩), ?_⟩
    simp [f]
  let f' : Set.Iio α → ℕ → ℕ := fun ξ ↦ Nat.rec (f ξ 0) fun n acc ↦ max acc (f ξ (n + 1))
  have hf'_le : ∀ ξ n, f ξ n ≤ f' ξ n := fun ξ n ↦ by
    cases n with
    | zero => exact le_rfl
    | succ n => exact le_max_right _ _
  have hf'_mono : ∀ ξ, Monotone (f' ξ) := fun ξ ↦
    monotone_nat_of_le_succ fun n ↦ le_max_left _ _
  classical
  let step : ∀ ξ : Set.Iio α, (∀ η : Set.Iio α, η < ξ → Set ℕ) → Set ℕ := fun ξ rec ↦
    let A_prev : Set.Iio ξ.val → Set ℕ := fun η ↦
      rec ⟨η.val, Set.mem_Iio.mpr (η.property.trans ξ.property)⟩ (Subtype.mk_lt_mk.mpr η.property)
    if h : (∀ η, (A_prev η).Infinite) ∧
        (∀ η₁ η₂, η₁ < η₂ → Set.AlmostContained (A_prev η₂) (A_prev η₁)) then
      let B : Set ℕ :=
        (exists_pseudoIntersection_of_lt_towerNumber
          ((Ordinal.card_le_card ξ.property.le).trans_lt hα_card) A_prev h.1 h.2).choose
      have hB : Set.IsPseudoIntersection B (Set.range A_prev) :=
        (exists_pseudoIntersection_of_lt_towerNumber
          ((Ordinal.card_le_card ξ.property.le).trans_lt hα_card) A_prev h.1 h.2).choose_spec
      let a : ℕ → ℕ := Nat.rec (hB.1.exists_gt 0).choose fun _ prev ↦
        (hB.1.exists_gt (max prev (f' ξ prev))).choose
      Set.range a
    else Set.univ
  have hw : WellFounded (fun η ξ : Set.Iio α ↦ η < ξ) :=
    InvImage.wf Subtype.val Ordinal.lt_wf
  let A : Set.Iio α → Set ℕ := hw.fix step
  have hA_prop : ∀ ξ : Set.Iio α,
      (A ξ).Infinite ∧ (∀ η < ξ, Set.AlmostContained (A ξ) (A η)) ∧
        (∀ x ∈ A ξ, ∀ y ∈ A ξ, x < y → f' ξ x < y) := fun ξ ↦ by
    induction ξ using hw.induction with
    | h ξ ih =>
      have hA_eq : A ξ = step ξ (fun η _ ↦ A η) := hw.fix_eq step ξ
      dsimp only [step] at hA_eq
      let A_prev : Set.Iio ξ.val → Set ℕ := fun η ↦
        A ⟨η.val, Set.mem_Iio.mpr (η.property.trans ξ.property)⟩
      have hcond : (∀ η, (A_prev η).Infinite) ∧
          (∀ η₁ η₂, η₁ < η₂ → Set.AlmostContained (A_prev η₂) (A_prev η₁)) :=
        ⟨fun η ↦ (ih ⟨η.val, Set.mem_Iio.mpr (η.property.trans ξ.property)⟩
            (Subtype.mk_lt_mk.mpr η.property)).1,
         fun η₁ η₂ hη ↦ (ih ⟨η₂.val, Set.mem_Iio.mpr (η₂.property.trans ξ.property)⟩
           (Subtype.mk_lt_mk.mpr η₂.property)).2.1
             ⟨η₁.val, Set.mem_Iio.mpr (η₁.property.trans ξ.property)⟩ (Subtype.mk_lt_mk.mpr hη)⟩
      split_ifs at hA_eq with hnot
      swap
      · exact absurd hcond hnot
      let hex := exists_pseudoIntersection_of_lt_towerNumber
        ((Ordinal.card_le_card ξ.property.le).trans_lt hα_card) A_prev hcond.1 hcond.2
      let B : Set ℕ := hex.choose
      have hB : Set.IsPseudoIntersection B (Set.range A_prev) := hex.choose_spec
      let a : ℕ → ℕ := Nat.rec (hB.1.exists_gt 0).choose fun _ prev ↦
        (hB.1.exists_gt (max prev (f' ξ prev))).choose
      have ha_mem : ∀ n, a n ∈ B := fun n ↦ by
        cases n with
        | zero => exact (hB.1.exists_gt 0).choose_spec.1
        | succ n => exact (hB.1.exists_gt (max (a n) (f' ξ (a n)))).choose_spec.1
      have ha_step : ∀ n, a n < a (n + 1) ∧ f' ξ (a n) < a (n + 1) := fun n ↦ by
        have hs := (hB.1.exists_gt (max (a n) (f' ξ (a n)))).choose_spec.2
        exact ⟨(le_max_left _ _).trans_lt hs, (le_max_right _ _).trans_lt hs⟩
      have ha_mono : StrictMono a := strictMono_nat_of_lt_succ fun n ↦ (ha_step n).1
      rw [hA_eq]
      refine ⟨Set.infinite_range_of_injective ha_mono.injective, fun η hη ↦ ?_, ?_⟩
      · refine (hB.2 (A_prev ⟨η.val, hη⟩) ⟨⟨η.val, hη⟩, rfl⟩).mono_left ?_
        rintro _ ⟨n, rfl⟩
        exact ha_mem n
      · rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩ hmn
        have hlt_mn : m < n := ha_mono.lt_iff_lt.mp hmn
        obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 :=
          ⟨n - 1, (Nat.sub_add_cancel (Nat.one_le_of_lt hlt_mn)).symm⟩
        have hmk : m ≤ k := Nat.lt_succ_iff.mp hlt_mn
        exact (hf'_mono ξ (ha_mono.monotone hmk)).trans_lt (ha_step k).2
  obtain ⟨D, hD⟩ := exists_pseudoIntersection_of_lt_towerNumber hα_card A
    (fun ξ ↦ (hA_prop ξ).1) (fun ξ₁ ξ₂ hξ ↦ (hA_prop ξ₂).2.1 ξ₁ hξ)
  let d : ℕ → ℕ := Nat.nth (· ∈ D)
  have hd_mono : StrictMono d := Nat.nth_strictMono hD.1
  have hd_mem : ∀ n, d n ∈ D := Nat.nth_mem_of_infinite hD.1
  refine ⟨fun n ↦ d (n + 1), fun h hh ↦ Filter.eventually_atTop.mpr ?_⟩
  obtain ⟨ξ, rfl⟩ := hf_surj h hh
  have hfin : (d ⁻¹' (D \ A ξ)).Finite :=
    (Set.almostContained_iff.mp (hD.2 (A ξ) ⟨ξ, rfl⟩)).preimage hd_mono.injective.injOn
  obtain ⟨M, hM⟩ := hfin.bddAbove
  refine ⟨M + 1, fun n hn ↦ ?_⟩
  have hdn : d n ∈ A ξ := by
    by_contra hnot
    have hleM : n ≤ M := hM ⟨hd_mem n, hnot⟩
    omega
  have hdnp : d (n + 1) ∈ A ξ := by
    by_contra hnot
    have hleM : n + 1 ≤ M := hM ⟨hd_mem (n + 1), hnot⟩
    omega
  calc
    f ξ n ≤ f' ξ n := hf'_le ξ n
    _ ≤ f' ξ (d n) := hf'_mono ξ (hd_mono.id_le n)
    _ < d (n + 1) := (hA_prop ξ).2.2 (d n) hdn (d (n + 1)) hdnp (hd_mono (Nat.lt_succ_self n))

/-- Under full Martin's Axiom ($\mathrm{MA}$), $\mathfrak{b} = \mathfrak{c}$. -/
theorem boundingNumber_eq_continuum_of_martinsAxiomFull (hma : MartinsAxiomFull.{0}) :
    boundingNumber = 𝔠 :=
  le_antisymm boundingNumber_le_continuum
    ((towerNumber_eq_continuum_of_martinsAxiomFull hma) ▸ towerNumber_le_boundingNumber)

/-- Under $\mathrm{MA} + \neg\mathrm{CH}$, $\aleph_1 < \mathfrak{b}$. -/
theorem aleph_one_lt_boundingNumber_of_martinsAxiomFull_not_ch
    (hma : MartinsAxiomFull.{0}) (hnc : ¬ ContinuumHypothesis) : ℵ₁ < boundingNumber := by
  rw [boundingNumber_eq_continuum_of_martinsAxiomFull hma]
  exact (hma.martinsAxiom_aleph_one_of_not_continuumHypothesis hnc).aleph_one_lt_continuum

/-! ### Monotone-sequence sandwiching under `𝔟 > ℵ₁` -/

private def natLeastGt (f : ℕ → ℕ) (hf : ∀ k, ∃ n, k < f n) (k : ℕ) : ℕ :=
  @Nat.find (fun n ↦ k < f n) (fun n ↦ Nat.decLt k (f n)) (hf k)

private lemma lt_natLeastGt {f : ℕ → ℕ} (hf : ∀ k, ∃ n, k < f n) (k : ℕ) :
    k < f (natLeastGt f hf k) :=
  @Nat.find_spec (fun n ↦ k < f n) (fun n ↦ Nat.decLt k (f n)) (hf k)

private lemma natLeastGt_mono {f : ℕ → ℕ} (hf : ∀ k, ∃ n, k < f n) :
    Monotone (natLeastGt f hf) := fun _ _ hk ↦
  @Nat.find_min' _ (fun n ↦ Nat.decLt _ (f n)) (hf _) _ (hk.trans_lt (lt_natLeastGt hf _))

private lemma apply_natLeastGt_sub_one_le {f : ℕ → ℕ} (hf : ∀ k, ∃ n, k < f n)
    {k : ℕ} (hk : f 0 ≤ k) : f (natLeastGt f hf k - 1) ≤ k := by
  have hpos : 0 < natLeastGt f hf k := Nat.pos_of_ne_zero fun h0 ↦
    (not_lt.mpr hk) (h0 ▸ lt_natLeastGt hf k)
  exact not_lt.mp (@Nat.find_min (fun n ↦ k < f n) (fun n ↦ Nat.decLt k (f n)) (hf k)
    (natLeastGt f hf k - 1) (Nat.sub_lt hpos Nat.one_pos))

universe u

/-- **Monotone-sequence sandwiching lemma**: assuming $\mathfrak{b} > \aleph_1$, any uncountable
pair of families $(g_i)_{i \in I}$ and $(f_i)_{i \in I}$ of monotone divergent sequences
$\mathbb{N} \to \mathbb{N}$ admits monotone divergent sequences $G, F : \mathbb{N} \to \mathbb{N}$
and an uncountable subset $J \subseteq I$ such that $G \le g_i$ and $f_i \le F$ everywhere for all
$i \in J$. -/
theorem exists_uncountable_monotone_sandwiched (hb : ℵ₁ < boundingNumber)
    {I : Type u} (hI : ¬ Countable I) (g f : I → ℕ → ℕ)
    (hg_mono : ∀ i, Monotone (g i)) (hf_mono : ∀ i, Monotone (f i))
    (hg_top : ∀ i, Filter.Tendsto (g i) Filter.atTop Filter.atTop)
    (hf_top : ∀ i, Filter.Tendsto (f i) Filter.atTop Filter.atTop) :
    ∃ (G F : ℕ → ℕ) (J : Set I), Monotone G ∧ Monotone F ∧
      Filter.Tendsto G Filter.atTop Filter.atTop ∧
      Filter.Tendsto F Filter.atTop Filter.atTop ∧
      ¬ J.Countable ∧ ∀ i ∈ J, (∀ n, G n ≤ g i n) ∧ (∀ n, f i n ≤ F n) := by
  classical
  let I₀ : Type 0 := (ℵ₁ : Cardinal.{0}).ord.ToType
  have hI₀_card : #I₀ = ℵ₁ := by simp [I₀]
  have hI₀_unc : ¬ Countable I₀ := by
    rw [not_countable_iff, ← Cardinal.aleph0_lt_mk_iff, hI₀_card]
    exact Cardinal.aleph0_lt_aleph_one
  have hI₀_ne : Nonempty I₀ := by
    by_contra hne
    rw [not_nonempty_iff] at hne
    exact hI₀_unc inferInstance
  have hle_I : Cardinal.lift.{u, 0} #I₀ ≤ Cardinal.lift.{0, u} #I := by
    simp only [hI₀_card, Cardinal.lift_aleph, Ordinal.lift_one, Cardinal.lift_uzero]
    rw [Cardinal.aleph_one_le_iff, Cardinal.aleph0_lt_mk_iff]
    exact not_countable_iff.mp hI
  obtain ⟨ι⟩ := Cardinal.lift_mk_le'.mp hle_I
  let g₀ : I₀ → ℕ → ℕ := fun i ↦ g (ι i)
  let f₀ : I₀ → ℕ → ℕ := fun i ↦ f (ι i)
  have hex_g : ∀ (i : I₀) (k : ℕ), ∃ n : ℕ, k < g₀ i n := fun i k ↦
    ((hg_top (ι i)).eventually (Filter.eventually_gt_atTop k)).exists
  let g_vee : I₀ → ℕ → ℕ := fun i ↦ natLeastGt (g₀ i) (hex_g i)
  have hg_vee_spec : ∀ (i : I₀) (k : ℕ), k < g₀ i (g_vee i k) :=
    fun i k ↦ lt_natLeastGt (hex_g i) k
  let 𝒮 : Set (ℕ → ℕ) := Set.range f₀ ∪ Set.range g_vee
  have h𝒮_card : #𝒮 < boundingNumber := by
    have hle : #𝒮 ≤ ℵ₁ := calc
      #𝒮 ≤ #(Set.range f₀) + #(Set.range g_vee) := Cardinal.mk_union_le _ _
      _ ≤ #I₀ + #I₀ := add_le_add Cardinal.mk_range_le Cardinal.mk_range_le
      _ = ℵ₁ + ℵ₁ := by rw [hI₀_card]
      _ = ℵ₁ := Cardinal.add_eq_self (Cardinal.aleph0_le_aleph 1)
    exact hle.trans_lt hb
  obtain ⟨h₀, hh₀⟩ := Topology.isEventuallyBoundedSeq_iff_lt.mp
    (isEventuallyBoundedSeq_of_card_lt_boundingNumber h𝒮_card)
  let h : ℕ → ℕ := Nat.rec (h₀ 0) fun n prev ↦ max prev (h₀ (n + 1))
  have hh_mono : Monotone h := monotone_nat_of_le_succ fun _ ↦ le_max_left _ _
  have hh₀_le : ∀ n, h₀ n ≤ h n := fun n ↦ by
    cases n with
    | zero => exact le_rfl
    | succ n => exact le_max_right _ _
  have hh_top : Filter.Tendsto h Filter.atTop Filter.atTop := by
    obtain ⟨i₀⟩ := hI₀_ne
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hh₀ (f₀ i₀) (Or.inl ⟨i₀, rfl⟩))
    refine Filter.tendsto_atTop_atTop.mpr fun b ↦ ?_
    obtain ⟨K, hK⟩ := Filter.tendsto_atTop_atTop.mp (hf_top (ι i₀)) b
    refine ⟨max N K, fun n hn ↦ ?_⟩
    have hb_le : b ≤ f₀ i₀ n := hK n ((le_max_right N K).trans hn)
    have hlt : f₀ i₀ n < h₀ n := hN n ((le_max_left N K).trans hn)
    exact hb_le.trans (hlt.le.trans (hh₀_le n))
  have hex_h : ∀ k : ℕ, ∃ n : ℕ, k < h n := fun k ↦
    (hh_top.eventually (Filter.eventually_gt_atTop k)).exists
  let h_vee : ℕ → ℕ := natLeastGt h hex_h
  have hh_vee_spec : ∀ k : ℕ, k < h (h_vee k) := lt_natLeastGt hex_h
  have hh_vee_mono : Monotone h_vee := natLeastGt_mono hex_h
  have hh_vee_prev : ∀ k ≥ h 0, h (h_vee k - 1) ≤ k := fun _ hk ↦
    apply_natLeastGt_sub_one_le hex_h hk
  let G₀ : ℕ → ℕ := fun n ↦ h_vee n - 1
  have hG₀_mono : Monotone G₀ := fun n₁ n₂ hn ↦ Nat.sub_le_sub_right (hh_vee_mono hn) 1
  have hG₀_top : Filter.Tendsto G₀ Filter.atTop Filter.atTop := by
    refine Filter.tendsto_atTop_atTop.mpr fun M ↦ ⟨h (M + 1), fun n hn ↦ ?_⟩
    have hle : M + 1 ≤ h_vee n := by
      by_contra! hlt
      exact (not_lt.mpr hn) ((hh_vee_spec n).trans_le (hh_mono hlt.le))
    exact Nat.le_sub_one_of_lt hle
  have h_evt_both : ∀ i : I₀, ∃ N : ℕ, ∀ n ≥ N, G₀ n < g₀ i n ∧ f₀ i n < h n := fun i ↦ by
    obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp (hh₀ (g_vee i) (Or.inr ⟨i, rfl⟩))
    obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp (hh₀ (f₀ i) (Or.inl ⟨i, rfl⟩))
    obtain ⟨N₃, hN₃⟩ := Filter.tendsto_atTop_atTop.mp hG₀_top (max N₁ (h 0))
    refine ⟨max (max N₂ N₃) (h 0), fun n hn ↦ ⟨?_, ?_⟩⟩
    · have hn0 : h 0 ≤ n := (le_max_right _ _).trans hn
      have hn3 : N₃ ≤ n := (le_max_right N₂ N₃).trans ((le_max_left _ _).trans hn)
      have hG_ge : max N₁ (h 0) ≤ G₀ n := hN₃ n hn3
      have hg_vee_lt : g_vee i (G₀ n) < h (G₀ n) :=
        (hN₁ (G₀ n) ((le_max_left N₁ (h 0)).trans hG_ge)).trans_le (hh₀_le (G₀ n))
      have hhG_le : h (G₀ n) ≤ n := hh_vee_prev n hn0
      exact (hg_vee_spec i (G₀ n)).trans_le (hg_mono (ι i) (hg_vee_lt.trans_le hhG_le).le)
    · have hn2 : N₂ ≤ n := (le_max_left N₂ N₃).trans ((le_max_left _ _).trans hn)
      exact (hN₂ n hn2).trans_le (hh₀_le n)
  choose N hN using h_evt_both
  obtain ⟨m, hm_unc⟩ := Set.exists_uncountable_fiber_of_countable
    (Set.not_countable_univ_iff.mpr (not_countable_iff.mp hI₀_unc)) N
  let J₀ : Set I₀ := {i ∈ (Set.univ : Set I₀) | N i = m}
  let G : ℕ → ℕ := fun n ↦ if n < m then 0 else G₀ n
  let F : ℕ → ℕ := fun n ↦ max (h n) (h m)
  refine ⟨G, F, ι '' J₀, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n₁ n₂ hn
    dsimp only [G]
    split_ifs with h1 h2 h2
    · exact le_rfl
    · exact Nat.zero_le _
    · omega
    · exact hG₀_mono hn
  · intro n₁ n₂ hn
    exact max_le_max (hh_mono hn) le_rfl
  · refine Filter.tendsto_atTop_atTop.mpr fun b ↦ ?_
    obtain ⟨K, hK⟩ := Filter.tendsto_atTop_atTop.mp hG₀_top b
    refine ⟨max m K, fun n hn ↦ ?_⟩
    have hnm : ¬ n < m := not_lt.mpr ((le_max_left m K).trans hn)
    dsimp only [G]
    rw [ite_eq_right_iff.mpr fun hlt ↦ absurd hlt hnm]
    exact hK n ((le_max_right m K).trans hn)
  · refine Filter.tendsto_atTop_atTop.mpr fun b ↦ ?_
    obtain ⟨K, hK⟩ := Filter.tendsto_atTop_atTop.mp hh_top b
    exact ⟨K, fun n hn ↦ (hK n hn).trans (le_max_left _ _)⟩
  · exact fun hcnt ↦ hm_unc (Set.countable_of_injective_of_countable_image ι.injective.injOn hcnt)
  · rintro _ ⟨i, hi, rfl⟩
    have hi_eq : N i = m := hi.2
    refine ⟨fun n ↦ ?_, fun n ↦ ?_⟩
    · dsimp only [G]
      split_ifs with hnm
      · exact Nat.zero_le _
      · exact (hN i n (hi_eq.symm ▸ not_lt.mp hnm)).1.le
    · by_cases hnm : n < m
      · exact (hf_mono (ι i) hnm.le).trans
          ((hN i m (hi_eq.symm ▸ le_rfl)).2.le.trans (le_max_right _ _))
      · exact (hN i n (hi_eq.symm ▸ not_lt.mp hnm)).2.le.trans (le_max_left _ _)

/-- Positive-valued variant of `Cardinal.exists_uncountable_monotone_sandwiched`: when
$1 \le g_i(n)$ for all $i$ and $n$, the uniform monotone bounding sequences $G$ and $F$ can also be
chosen to satisfy $1 \le G(n)$ and $1 \le F(n)$ for all $n$. -/
theorem exists_uncountable_monotone_sandwiched_pos (hb : ℵ₁ < boundingNumber)
    {I : Type u} (hI : ¬ Countable I) (g f : I → ℕ → ℕ)
    (hg_mono : ∀ i, Monotone (g i)) (hf_mono : ∀ i, Monotone (f i))
    (hg_top : ∀ i, Filter.Tendsto (g i) Filter.atTop Filter.atTop)
    (hf_top : ∀ i, Filter.Tendsto (f i) Filter.atTop Filter.atTop)
    (hg_pos : ∀ i n, 1 ≤ g i n) :
    ∃ (G F : ℕ → ℕ) (J : Set I), Monotone G ∧ Monotone F ∧
      Filter.Tendsto G Filter.atTop Filter.atTop ∧
      Filter.Tendsto F Filter.atTop Filter.atTop ∧
      (∀ n, 1 ≤ G n) ∧ (∀ n, 1 ≤ F n) ∧
      ¬ J.Countable ∧ ∀ i ∈ J, (∀ n, G n ≤ g i n) ∧ (∀ n, f i n ≤ F n) := by
  obtain ⟨G₀, F₀, J, hG₀_mono, hF₀_mono, hG₀_top, hF₀_top, hJ_unc, hbd⟩ :=
    exists_uncountable_monotone_sandwiched hb hI g f hg_mono hf_mono hg_top hf_top
  refine ⟨fun n ↦ max 1 (G₀ n), fun n ↦ max 1 (F₀ n), J,
    (fun _ _ h ↦ max_le_max le_rfl (hG₀_mono h)),
    (fun _ _ h ↦ max_le_max le_rfl (hF₀_mono h)), ?_, ?_,
    (fun _ ↦ le_max_left _ _), (fun _ ↦ le_max_left _ _), hJ_unc, ?_⟩
  · refine Filter.tendsto_atTop_atTop.mpr fun b ↦ ?_
    obtain ⟨K, hK⟩ := Filter.tendsto_atTop_atTop.mp hG₀_top b
    exact ⟨K, fun n hn ↦ (hK n hn).trans (le_max_right _ _)⟩
  · refine Filter.tendsto_atTop_atTop.mpr fun b ↦ ?_
    obtain ⟨K, hK⟩ := Filter.tendsto_atTop_atTop.mp hF₀_top b
    exact ⟨K, fun n hn ↦ (hK n hn).trans (le_max_right _ _)⟩
  · intro i hi
    exact ⟨fun n ↦ max_le (hg_pos i n) ((hbd i hi).1 n),
      fun n ↦ ((hbd i hi).2 n).trans (le_max_right _ _)⟩

end Cardinal

end
