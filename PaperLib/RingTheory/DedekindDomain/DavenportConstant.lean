module

public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.ZMod.Basic

/-!
# Zero-Sum Sequences and the Davenport Constant

This module develops the additive-combinatorial theory of zero-sum sequences, minimal (unsplittable)
zero-sum sequences, and the Davenport constant of additive commutative monoids and finite additive
abelian groups:

1. **Zero-sum and minimal zero-sum sequences** (`IsZeroSumSeq`, `SplitsIntoTwoZeroSumSubseqs`,
   `IsMinimalZeroSumSeq`) for finite tuples `Fin n → G` over any additive commutative monoid `G`,
   together with invariance under additive equivalences (`AddEquiv.isZeroSumSeq_comp_iff`,
   `AddEquiv.splitsIntoTwoZeroSumSubseqs_comp_iff`, `AddEquiv.isMinimalZeroSumSeq_comp_iff`) and
   subset/sign characterizations over additive abelian groups (`IsMinimalZeroSumSeq.ne_zero`,
   `isMinimalZeroSumSeq_pair_neg`).
2. **Extended and finite Davenport constants** (`enatDavenportConst`, `davenportConst`):
   $D_\infty(G) \in \mathbb{N} \cup \{\infty\}$ for arbitrary additive commutative monoids and
   $D(G) \in \mathbb{N}$ for finite additive commutative monoids, avoiding unbounded `ℕ`-`sSup`
   defaults while agreeing via `(davenportConst G : ℕ∞) = enatDavenportConst G` on every finite
   additive abelian group (`coe_davenportConst_eq_enatDavenportConst`).
3. **Pigeonhole bound, attainment, subsequence extraction, and small-order characterizations**:
   prefix-sum pigeonhole bound `IsMinimalZeroSumSeq.le_card` ($\ell \le |G|$), positivity and upper
   bound $1 \le D(G) \le |G|$ (`davenportConst_pos`, `davenportConst_le_card`), attainment by a
   minimal zero-sum sequence of length $D(G)$ (`exists_isMinimalZeroSumSeq_davenportConst`),
   existence of nonempty zero-sum subsequences for $\ell \ge D(G)$
   (`hasZeroSumSubseq_of_davenportConst_le`), characterizations $D(G) = 1 \iff |G| = 1$ and
   $D(G) \le 2 \iff |G| \le 2$ (`davenportConst_eq_one_iff`,
   `davenportConst_eq_one_iff_card_eq_one`, `davenportConst_le_two_iff_card_le_two`), and concrete
   evaluations $D(\mathbb{Z}/2\mathbb{Z}) = 2$, $D(\mathbb{Z}/3\mathbb{Z}) = 3$, and
   $D_\infty(\mathbb{Z}) = \infty$.

## Main declarations

- `IsZeroSumSeq`, `SplitsIntoTwoZeroSumSubseqs`, `IsMinimalZeroSumSeq`: zero-sum, splittable, and
  minimal zero-sum predicates on `Fin n → G`.
- `enatDavenportConst`, `davenportConst`: extended ($\mathbb{N}_\infty$-valued) and finite
  ($\mathbb{N}$-valued) Davenport constants.
- `IsMinimalZeroSumSeq.le_card`, `davenportConst_pos`, `davenportConst_le_card`,
  `coe_davenportConst_eq_enatDavenportConst`, `exists_isMinimalZeroSumSeq_davenportConst`:
  pigeonhole bound, positivity, extended-value agreement, and extremal attainment.
- `hasZeroSumSubseq_of_davenportConst_le`: nonempty zero-sum subsequence existence for sequences of
  length at least `davenportConst G`.
- `davenportConst_eq_one_iff`, `davenportConst_eq_one_iff_card_eq_one`,
  `davenportConst_le_two_iff_card_le_two`: characterizations of groups with $D(G) = 1$ and
  $D(G) \le 2$.
-/

@[expose] public section

section ZeroSumMonoid

variable {G : Type*} [AddCommMonoid G]

/-- A finite sequence `a : Fin n → G` in an additive commutative monoid is a *zero-sum sequence* if
$\sum_{i=0}^{n-1} a_i = 0$. -/
def IsZeroSumSeq {n : ℕ} (a : Fin n → G) : Prop :=
  ∑ i, a i = 0

/-- Unfolding characterization of `IsZeroSumSeq`: `a : Fin n → G` is a zero-sum sequence if and
only if $\sum_i a_i = 0$. -/
@[simp, grind =]
theorem isZeroSumSeq_iff {n : ℕ} {a : Fin n → G} :
    IsZeroSumSeq a ↔ ∑ i, a i = 0 :=
  Iff.rfl

/-- The constant zero sequence of any finite length is a zero-sum sequence. -/
theorem isZeroSumSeq_zero (n : ℕ) : IsZeroSumSeq (fun _ : Fin n ↦ (0 : G)) := by
  simp

/-- A finite sequence `a : Fin n → G` in an additive commutative monoid *splits into two disjoint
nonempty zero-sum subsequences* if there exist disjoint nonempty index sets `I₁, I₂ ⊆ Fin n` with
$\sum_{i \in I_1} a_i = 0$ and $\sum_{i \in I_2} a_i = 0$. -/
def SplitsIntoTwoZeroSumSubseqs {n : ℕ} (a : Fin n → G) : Prop :=
  ∃ I₁ I₂ : Finset (Fin n), Disjoint I₁ I₂ ∧
    (I₁.Nonempty ∧ ∑ i ∈ I₁, a i = 0) ∧ (I₂.Nonempty ∧ ∑ i ∈ I₂, a i = 0)

/-- Unfolding characterization of `SplitsIntoTwoZeroSumSubseqs`: existence of disjoint nonempty
index sets `I₁, I₂ : Finset (Fin n)` both summing to $0$. -/
@[grind =]
theorem splitsIntoTwoZeroSumSubseqs_iff {n : ℕ} {a : Fin n → G} :
    SplitsIntoTwoZeroSumSubseqs a ↔
      ∃ I₁ I₂ : Finset (Fin n), Disjoint I₁ I₂ ∧
        (I₁.Nonempty ∧ ∑ i ∈ I₁, a i = 0) ∧ (I₂.Nonempty ∧ ∑ i ∈ I₂, a i = 0) :=
  Iff.rfl

/-- Any sequence that splits into two disjoint nonempty zero-sum subsequences has length at least
$2$. -/
theorem SplitsIntoTwoZeroSumSubseqs.two_le {n : ℕ} {a : Fin n → G}
    (h : SplitsIntoTwoZeroSumSubseqs a) : 2 ≤ n := by
  rcases h with ⟨I₁, I₂, hdisj, ⟨hne₁, _⟩, ⟨hne₂, _⟩⟩
  have h1 : 1 ≤ I₁.card := Finset.card_pos.mpr hne₁
  have h2 : 1 ≤ I₂.card := Finset.card_pos.mpr hne₂
  have hunion : I₁.card + I₂.card ≤ n := by
    classical
    rw [← Finset.card_union_of_disjoint hdisj]
    exact (Finset.card_le_univ _).trans (by simp)
  omega

/-- No sequence of length $n \le 1$ can split into two disjoint nonempty zero-sum subsequences. -/
theorem not_splitsIntoTwoZeroSumSubseqs_of_le_one {n : ℕ} (hn : n ≤ 1) (a : Fin n → G) :
    ¬ SplitsIntoTwoZeroSumSubseqs a :=
  fun h ↦ by have := h.two_le; omega

/-- A finite sequence `a : Fin n → G` in an additive commutative monoid is a *minimal zero-sum
sequence* (or *unsplittable zero-sum sequence*) if it has sum $0$ and does not split into two
disjoint nonempty zero-sum subsequences. -/
def IsMinimalZeroSumSeq {n : ℕ} (a : Fin n → G) : Prop :=
  IsZeroSumSeq a ∧ ¬ SplitsIntoTwoZeroSumSubseqs a

/-- Unfolding characterization of `IsMinimalZeroSumSeq`: `a` is a zero-sum sequence that does not
split into two disjoint nonempty zero-sum subsequences. -/
@[grind =]
theorem isMinimalZeroSumSeq_iff {n : ℕ} {a : Fin n → G} :
    IsMinimalZeroSumSeq a ↔ IsZeroSumSeq a ∧ ¬ SplitsIntoTwoZeroSumSubseqs a :=
  Iff.rfl

/-- Projection to `IsZeroSumSeq` from `IsMinimalZeroSumSeq`. -/
theorem IsMinimalZeroSumSeq.isZeroSumSeq {n : ℕ} {a : Fin n → G}
    (h : IsMinimalZeroSumSeq a) : IsZeroSumSeq a :=
  h.1

/-- Projection to unsplittability (`¬ SplitsIntoTwoZeroSumSubseqs`) from `IsMinimalZeroSumSeq`. -/
theorem IsMinimalZeroSumSeq.not_splitsIntoTwoZeroSumSubseqs {n : ℕ} {a : Fin n → G}
    (h : IsMinimalZeroSumSeq a) : ¬ SplitsIntoTwoZeroSumSubseqs a :=
  h.2

/-- Additive equivalences preserve and reflect zero-sum sequences. -/
theorem AddEquiv.isZeroSumSeq_comp_iff {H : Type*} [AddCommMonoid H] (e : G ≃+ H)
    {n : ℕ} {a : Fin n → G} :
    IsZeroSumSeq (e ∘ a) ↔ IsZeroSumSeq a := by
  simp only [isZeroSumSeq_iff, Function.comp_apply, ← map_sum, map_eq_zero_iff e e.injective]

/-- Additive equivalences preserve and reflect splitting into two disjoint nonempty zero-sum
subsequences. -/
theorem AddEquiv.splitsIntoTwoZeroSumSubseqs_comp_iff {H : Type*} [AddCommMonoid H] (e : G ≃+ H)
    {n : ℕ} {a : Fin n → G} :
    SplitsIntoTwoZeroSumSubseqs (e ∘ a) ↔ SplitsIntoTwoZeroSumSubseqs a := by
  simp only [splitsIntoTwoZeroSumSubseqs_iff, Function.comp_apply, ← map_sum,
    map_eq_zero_iff e e.injective]

/-- Additive equivalences preserve and reflect minimal zero-sum sequences. -/
theorem AddEquiv.isMinimalZeroSumSeq_comp_iff {H : Type*} [AddCommMonoid H] (e : G ≃+ H)
    {n : ℕ} {a : Fin n → G} :
    IsMinimalZeroSumSeq (e ∘ a) ↔ IsMinimalZeroSumSeq a := by
  rw [isMinimalZeroSumSeq_iff, isMinimalZeroSumSeq_iff, e.isZeroSumSeq_comp_iff,
    e.splitsIntoTwoZeroSumSubseqs_comp_iff]

end ZeroSumMonoid

section DavenportConstDefs

/-- The single-term zero sequence `fun _ : Fin 1 ↦ 0` is a minimal zero-sum sequence in any
additive commutative monoid. -/
theorem isMinimalZeroSumSeq_zero_fin_one (G : Type*) [AddCommMonoid G] :
    IsMinimalZeroSumSeq (fun _ : Fin 1 ↦ (0 : G)) :=
  ⟨isZeroSumSeq_zero 1, not_splitsIntoTwoZeroSumSubseqs_of_le_one le_rfl _⟩

/-- For any additive commutative monoid `G`, the set of positive lengths of minimal zero-sum
sequences in `G` is nonempty (containing $1$). -/
theorem nonempty_isMinimalZeroSumSeq_lengths (G : Type*) [AddCommMonoid G] :
    {ℓ : ℕ | 1 ≤ ℓ ∧ ∃ a : Fin ℓ → G, IsMinimalZeroSumSeq a}.Nonempty :=
  ⟨1, le_rfl, fun _ ↦ 0, isMinimalZeroSumSeq_zero_fin_one G⟩

/-- The *extended Davenport constant* $D_\infty(G) \in \mathbb{N} \cup \{\infty\}$ of an additive
commutative monoid `G`, defined as the supremum in `ℕ∞` of positive lengths of minimal zero-sum
sequences in `G`. -/
noncomputable def enatDavenportConst (G : Type*) [AddCommMonoid G] : ℕ∞ :=
  sSup ((Nat.cast : ℕ → ℕ∞) '' {ℓ : ℕ | 1 ≤ ℓ ∧ ∃ a : Fin ℓ → G, IsMinimalZeroSumSeq a})

/-- Explicit definition of `enatDavenportConst`. -/
theorem enatDavenportConst_def (G : Type*) [AddCommMonoid G] :
    enatDavenportConst G =
      sSup ((Nat.cast : ℕ → ℕ∞) '' {ℓ : ℕ | 1 ≤ ℓ ∧ ∃ a : Fin ℓ → G, IsMinimalZeroSumSeq a}) :=
  rfl

/-- Every additive commutative monoid `G` satisfies $1 \le D_\infty(G)$. -/
theorem one_le_enatDavenportConst (G : Type*) [AddCommMonoid G] :
    1 ≤ enatDavenportConst G := by
  rw [enatDavenportConst_def]
  exact le_sSup ⟨1, ⟨le_rfl, fun _ ↦ 0, isMinimalZeroSumSeq_zero_fin_one G⟩, Nat.cast_one⟩

private lemma addEquiv_isMinimalZeroSumSeq_lengths_eq {G H : Type*} [AddCommMonoid G]
    [AddCommMonoid H] (e : G ≃+ H) :
    {ℓ : ℕ | 1 ≤ ℓ ∧ ∃ a : Fin ℓ → G, IsMinimalZeroSumSeq a} =
      {ℓ : ℕ | 1 ≤ ℓ ∧ ∃ b : Fin ℓ → H, IsMinimalZeroSumSeq b} := by
  ext ℓ
  simp only [Set.mem_ofPred_eq, and_congr_right_iff]
  intro _
  refine ⟨fun ⟨a, ha⟩ ↦ ⟨e ∘ a, e.isMinimalZeroSumSeq_comp_iff.mpr ha⟩,
    fun ⟨b, hb⟩ ↦ ⟨e.symm ∘ b, e.symm.isMinimalZeroSumSeq_comp_iff.mpr hb⟩⟩

/-- Additive equivalences preserve the extended Davenport constant `enatDavenportConst`. -/
theorem AddEquiv.enatDavenportConst_congr {G H : Type*} [AddCommMonoid G] [AddCommMonoid H]
    (e : G ≃+ H) :
    enatDavenportConst G = enatDavenportConst H := by
  rw [enatDavenportConst_def, enatDavenportConst_def, addEquiv_isMinimalZeroSumSeq_lengths_eq e]

/-- The *Davenport constant* $D(G) \in \mathbb{N}$ of a finite additive commutative monoid `G`,
defined as the supremum of positive lengths of minimal zero-sum sequences in `G`. -/
@[nolint unusedArguments]
noncomputable def davenportConst (G : Type*) [AddCommMonoid G] [Finite G] : ℕ :=
  sSup {ℓ : ℕ | 1 ≤ ℓ ∧ ∃ a : Fin ℓ → G, IsMinimalZeroSumSeq a}

/-- Explicit definition of `davenportConst`. -/
theorem davenportConst_def (G : Type*) [AddCommMonoid G] [Finite G] :
    davenportConst G = sSup {ℓ : ℕ | 1 ≤ ℓ ∧ ∃ a : Fin ℓ → G, IsMinimalZeroSumSeq a} :=
  rfl

/-- Additive equivalences between finite additive commutative monoids preserve `davenportConst`. -/
theorem AddEquiv.davenportConst_congr {G H : Type*} [AddCommMonoid G] [AddCommMonoid H]
    [Finite G] [Finite H] (e : G ≃+ H) :
    davenportConst G = davenportConst H := by
  rw [davenportConst_def, davenportConst_def, addEquiv_isMinimalZeroSumSeq_lengths_eq e]

end DavenportConstDefs

section ZeroSumGroup

variable {G : Type*} [AddCommGroup G]

/-- In an additive abelian group, a zero-sum sequence `a : Fin n → G` splits into two disjoint
nonempty zero-sum subsequences if and only if it admits a nonempty proper zero-sum subset
`I ≠ Finset.univ`. -/
theorem IsZeroSumSeq.splitsIntoTwoZeroSumSubseqs_iff_exists_ne_univ {n : ℕ} {a : Fin n → G}
    (hzero : IsZeroSumSeq a) :
    SplitsIntoTwoZeroSumSubseqs a ↔
      ∃ I : Finset (Fin n), I.Nonempty ∧ I ≠ Finset.univ ∧ ∑ i ∈ I, a i = 0 := by
  classical
  refine ⟨?_, ?_⟩
  · rintro ⟨I₁, I₂, hdisj, ⟨hne₁, hsum₁⟩, ⟨⟨j, hj⟩, _⟩⟩
    refine ⟨I₁, hne₁, fun huniv ↦ ?_, hsum₁⟩
    exact Finset.disjoint_right.mp hdisj hj (huniv ▸ Finset.mem_univ j)
  · rintro ⟨I, hne, hne_univ, hsum⟩
    let I₂ : Finset (Fin n) := Finset.univ \ I
    have hdisj : Disjoint I I₂ := disjoint_sdiff_self_right
    have hunion : I ∪ I₂ = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ I)
    have hne₂ : I₂.Nonempty := by
      rw [← Finset.ne_empty_iff_nonempty, ne_eq, Finset.sdiff_eq_empty_iff_subset]
      exact fun hsub ↦ hne_univ (Finset.eq_univ_of_forall fun i ↦ hsub (Finset.mem_univ i))
    have hsum₂ : ∑ i ∈ I₂, a i = 0 := by
      have htot : ∑ i ∈ I, a i + ∑ i ∈ I₂, a i = ∑ i, a i := by
        rw [← Finset.sum_union hdisj, hunion]
      rw [hsum, zero_add, isZeroSumSeq_iff.mp hzero] at htot
      exact htot
    exact ⟨I, I₂, hdisj, ⟨hne, hsum⟩, ⟨hne₂, hsum₂⟩⟩

/-- In an additive abelian group, `a : Fin n → G` is a minimal zero-sum sequence if and only if
`a` has sum $0$ and the only nonempty zero-sum index subset of `Fin n` is `Finset.univ`. -/
theorem isMinimalZeroSumSeq_iff_forall_nonempty_sum_eq_zero {n : ℕ} {a : Fin n → G} :
    IsMinimalZeroSumSeq a ↔
      IsZeroSumSeq a ∧ ∀ I : Finset (Fin n), I.Nonempty → ∑ i ∈ I, a i = 0 → I = Finset.univ := by
  refine ⟨fun ⟨hzero, hns⟩ ↦ ⟨hzero, fun I hne hsum ↦ ?_⟩, fun ⟨hzero, hall⟩ ↦ ⟨hzero, ?_⟩⟩
  · by_contra hne_univ
    exact hns ((hzero.splitsIntoTwoZeroSumSubseqs_iff_exists_ne_univ).mpr ⟨I, hne, hne_univ, hsum⟩)
  · rw [hzero.splitsIntoTwoZeroSumSubseqs_iff_exists_ne_univ]
    rintro ⟨I, hne, hne_univ, hsum⟩
    exact hne_univ (hall I hne hsum)

/-- Every entry of a minimal zero-sum sequence of length $n \ge 2$ in an additive abelian group is
nonzero. -/
theorem IsMinimalZeroSumSeq.ne_zero {n : ℕ} {a : Fin n → G} (h : IsMinimalZeroSumSeq a)
    (hn : 2 ≤ n) (i : Fin n) : a i ≠ 0 := by
  intro hi
  have huniv : ({i} : Finset (Fin n)) = Finset.univ :=
    (isMinimalZeroSumSeq_iff_forall_nonempty_sum_eq_zero.mp h).2 {i}
      (Finset.singleton_nonempty i) (by simp [hi])
  have hcard := congrArg Finset.card huniv
  simp only [Finset.card_singleton, Finset.card_univ, Fintype.card_fin] at hcard
  omega

/-- For any nonzero element $x \ne 0$ of an additive abelian group, the two-term sequence
`![x, -x]` is a minimal zero-sum sequence. -/
theorem isMinimalZeroSumSeq_pair_neg {x : G} (hx : x ≠ 0) :
    IsMinimalZeroSumSeq ![x, -x] := by
  rw [isMinimalZeroSumSeq_iff_forall_nonempty_sum_eq_zero]
  refine ⟨by rw [isZeroSumSeq_iff, Fin.sum_univ_two]; simp, fun I hne hsum ↦ ?_⟩
  by_contra hne_univ
  have hlt : I.card < 2 := by
    have hle : I.card ≤ (Finset.univ : Finset (Fin 2)).card := Finset.card_le_univ I
    have hne_card : I.card ≠ (Finset.univ : Finset (Fin 2)).card :=
      fun heq ↦ hne_univ (Finset.eq_univ_of_card I heq)
    simp only [Finset.card_univ, Fintype.card_fin] at hle hne_card
    omega
  have hpos : 1 ≤ I.card := Finset.card_pos.mpr hne
  obtain ⟨j, rfl⟩ := Finset.card_eq_one.mp (by omega : I.card = 1)
  fin_cases j <;> simp [hx] at hsum

/-- Any length-$3$ sequence `a : Fin 3 → G` in an additive abelian group whose three terms are
nonzero and satisfy $a_0 + a_1 + a_2 = 0$ is a minimal zero-sum sequence. -/
theorem isMinimalZeroSumSeq_of_sum_eq_zero_of_ne_zero_fin_three {a : Fin 3 → G}
    (hsum : a 0 + a 1 + a 2 = 0) (hne : ∀ i : Fin 3, a i ≠ 0) :
    IsMinimalZeroSumSeq a := by
  refine ⟨by rwa [isZeroSumSeq_iff, Fin.sum_univ_three], ?_⟩
  rintro ⟨I₁, I₂, hdisj, ⟨hne₁, hsum₁⟩, ⟨hne₂, hsum₂⟩⟩
  have h1 : 1 ≤ I₁.card := Finset.card_pos.mpr hne₁
  have h2 : 1 ≤ I₂.card := Finset.card_pos.mpr hne₂
  have h12 : I₁.card + I₂.card ≤ 3 := by
    rw [← Finset.card_union_of_disjoint hdisj]
    exact (Finset.card_le_univ _).trans (by simp)
  rcases (by omega : I₁.card = 1 ∨ I₂.card = 1) with hc1 | hc2
  · obtain ⟨j, rfl⟩ := Finset.card_eq_one.mp hc1
    exact hne j (by simpa using hsum₁)
  · obtain ⟨j, rfl⟩ := Finset.card_eq_one.mp hc2
    exact hne j (by simpa using hsum₂)

private lemma exists_zero_sum_interval_of_prefix_eq {ℓ m : ℕ} {a : Fin ℓ → G}
    {j k : Fin (m + 1)} (hjk : j < k) (hm : m < ℓ)
    (hp : ∑ i ∈ Finset.univ.filter (fun i : Fin ℓ ↦ i.val < j.val), a i =
      ∑ i ∈ Finset.univ.filter (fun i : Fin ℓ ↦ i.val < k.val), a i) :
    ∃ I : Finset (Fin ℓ), I.Nonempty ∧ I ≠ Finset.univ ∧ ∑ i ∈ I, a i = 0 := by
  let J : Finset (Fin ℓ) := Finset.univ.filter (fun i : Fin ℓ ↦ i.val < j.val)
  let I : Finset (Fin ℓ) := Finset.univ.filter (fun i : Fin ℓ ↦ j.val ≤ i.val ∧ i.val < k.val)
  have hdisj : Disjoint J I := by
    rw [Finset.disjoint_left]
    intro i hiJ hiI
    simp only [J, I, Finset.mem_filter, Finset.mem_univ, true_and] at hiJ hiI
    omega
  have hunion : J ∪ I = Finset.univ.filter (fun i : Fin ℓ ↦ i.val < k.val) := by
    ext i
    simp only [J, I, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    have : j.val < k.val := hjk
    omega
  have hsum : ∑ i ∈ I, a i = 0 := by
    have htot : ∑ i ∈ J, a i + ∑ i ∈ I, a i =
        ∑ i ∈ Finset.univ.filter (fun i : Fin ℓ ↦ i.val < k.val), a i := by
      rw [← Finset.sum_union hdisj, hunion]
    have hJeq : ∑ i ∈ J, a i = ∑ i ∈ Finset.univ.filter (fun i : Fin ℓ ↦ i.val < k.val), a i := hp
    exact add_left_cancel (htot.trans (hJeq.symm.trans (add_zero _).symm))
  have hjk_val : j.val < k.val := hjk
  have hk_lt : k.val < ℓ := by have := k.isLt; omega
  refine ⟨I, ⟨⟨j.val, by omega⟩, ?_⟩, fun huniv ↦ ?_, hsum⟩
  · simp only [I, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨le_rfl, hjk_val⟩
  · have hmem : (⟨k.val, hk_lt⟩ : Fin ℓ) ∈ I := huniv ▸ Finset.mem_univ _
    simp only [I, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    exact lt_irrefl k.val hmem.2

private lemma exists_nonempty_subseq_of_last_notMem {ℓ : ℕ} (a : Fin ℓ → G)
    {J : Finset (Fin (ℓ + 1))} (hne : J.Nonempty) (hlast : Fin.last ℓ ∉ J)
    (hsum : ∑ j ∈ J, Fin.snoc a (-∑ i, a i) j = 0) :
    ∃ I : Finset (Fin ℓ), I.Nonempty ∧ ∑ i ∈ I, a i = 0 := by
  let I : Finset (Fin ℓ) := Finset.univ.filter (fun i : Fin ℓ ↦ i.castSucc ∈ J)
  have hmap : I.map ⟨Fin.castSucc, Fin.castSucc_injective ℓ⟩ = J := by
    ext x
    simp only [I, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Function.Embedding.coeFn_mk]
    refine ⟨by rintro ⟨i, hi, rfl⟩; exact hi, fun hx ↦ ?_⟩
    have hx_ne : x ≠ Fin.last ℓ := fun heq ↦ hlast (heq ▸ hx)
    refine ⟨x.castPred hx_ne, ?_, Fin.castSucc_castPred x hx_ne⟩
    rwa [Fin.castSucc_castPred x hx_ne]
  have hneI : I.Nonempty := by
    rcases hne with ⟨x, hx⟩
    rw [← hmap, Finset.mem_map] at hx
    rcases hx with ⟨i, hi, _⟩
    exact ⟨i, hi⟩
  refine ⟨I, hneI, ?_⟩
  rw [← hsum, ← hmap, Finset.sum_map]
  exact Finset.sum_congr rfl fun i _ ↦ by simp

end ZeroSumGroup

section FiniteGroupImplicit

variable {G : Type*} [AddCommGroup G] [Finite G]

/-- Prefix-sum pigeonhole bound: every minimal zero-sum sequence in a finite additive abelian group
`G` has length at most `Nat.card G`. -/
theorem IsMinimalZeroSumSeq.le_card {ℓ : ℕ} {a : Fin ℓ → G} (h : IsMinimalZeroSumSeq a) :
    ℓ ≤ Nat.card G := by
  by_contra! hlt
  cases nonempty_fintype G
  rw [Nat.card_eq_fintype_card] at hlt
  let p : Fin (Fintype.card G + 1) → G :=
    fun k ↦ ∑ i ∈ Finset.univ.filter (fun i : Fin ℓ ↦ i.val < k.val), a i
  have hcard_lt : Fintype.card G < Fintype.card (Fin (Fintype.card G + 1)) := by simp
  obtain ⟨j, k, hne, hpjk⟩ := Fintype.exists_ne_map_eq_of_card_lt p hcard_lt
  obtain ⟨I, hneI, hne_univ, hsumI⟩ :
      ∃ I : Finset (Fin ℓ), I.Nonempty ∧ I ≠ Finset.univ ∧ ∑ i ∈ I, a i = 0 := by
    rcases lt_trichotomy j k with hjk | rfl | hkj
    · exact exists_zero_sum_interval_of_prefix_eq hjk hlt hpjk
    · exact (hne rfl).elim
    · exact exists_zero_sum_interval_of_prefix_eq hkj hlt hpjk.symm
  exact hne_univ ((isMinimalZeroSumSeq_iff_forall_nonempty_sum_eq_zero.mp h).2 I hneI hsumI)

end FiniteGroupImplicit

section FiniteGroupExplicit

variable (G : Type*) [AddCommGroup G] [Finite G]

/-- In a finite additive abelian group `G`, the set of positive lengths of minimal zero-sum
sequences is bounded above (by `Nat.card G`). -/
theorem bddAbove_isMinimalZeroSumSeq_lengths :
    BddAbove {ℓ : ℕ | 1 ≤ ℓ ∧ ∃ a : Fin ℓ → G, IsMinimalZeroSumSeq a} :=
  ⟨Nat.card G, fun _ ⟨_, _, ha⟩ ↦ ha.le_card⟩

private lemma davenportConst_mem_lengths :
    davenportConst G ∈ {ℓ : ℕ | 1 ≤ ℓ ∧ ∃ a : Fin ℓ → G, IsMinimalZeroSumSeq a} :=
  Nat.sSup_mem (nonempty_isMinimalZeroSumSeq_lengths G) (bddAbove_isMinimalZeroSumSeq_lengths G)

/-- For every finite additive abelian group `G`, the natural-valued Davenport constant
`davenportConst G` agrees with `enatDavenportConst G` in `ℕ∞`. -/
theorem coe_davenportConst_eq_enatDavenportConst :
    (davenportConst G : ℕ∞) = enatDavenportConst G := by
  rw [enatDavenportConst_def]
  refine le_antisymm ?_ (sSup_le ?_)
  · exact le_sSup ⟨davenportConst G, davenportConst_mem_lengths G, rfl⟩
  · rintro _ ⟨ℓ, hmem, rfl⟩
    exact Nat.cast_le.mpr (le_csSup (bddAbove_isMinimalZeroSumSeq_lengths G) hmem)

/-- For every finite additive abelian group `G`, $1 \le D(G)$. -/
theorem davenportConst_pos : 1 ≤ davenportConst G :=
  (davenportConst_mem_lengths G).1

/-- For every finite additive abelian group `G`, $D(G) \le |G|$. -/
theorem davenportConst_le_card : davenportConst G ≤ Nat.card G :=
  let ⟨_, ha⟩ := (davenportConst_mem_lengths G).2
  ha.le_card

/-- For every finite additive abelian group `G`, there exists a minimal zero-sum sequence in `G`
of length `davenportConst G`. -/
theorem exists_isMinimalZeroSumSeq_davenportConst :
    ∃ a : Fin (davenportConst G) → G, IsMinimalZeroSumSeq a :=
  (davenportConst_mem_lengths G).2

end FiniteGroupExplicit

section SubseqAndSmallOrder

variable {G : Type*} [AddCommGroup G] [Finite G]

/-- Every positive minimal zero-sum sequence length in a finite additive abelian group `G` is
at most `davenportConst G`. -/
theorem IsMinimalZeroSumSeq.le_davenportConst {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {a : Fin ℓ → G}
    (h : IsMinimalZeroSumSeq a) :
    ℓ ≤ davenportConst G :=
  le_csSup (bddAbove_isMinimalZeroSumSeq_lengths G) ⟨hℓ, a, h⟩

/-- Every sequence `a : Fin ℓ → G` in a finite additive abelian group `G` of length
`ℓ ≥ davenportConst G` admits a nonempty zero-sum subsequence. -/
theorem hasZeroSumSubseq_of_davenportConst_le {ℓ : ℕ} (hℓ : davenportConst G ≤ ℓ)
    (a : Fin ℓ → G) :
    ∃ I : Finset (Fin ℓ), I.Nonempty ∧ ∑ i ∈ I, a i = 0 := by
  classical
  let b : Fin (ℓ + 1) → G := Fin.snoc a (-∑ i, a i)
  have hb_zero : ∑ j, b j = 0 := by
    rw [Fin.sum_univ_castSucc]
    simp [b]
  have hex : ∃ k : ℕ, ∃ J : Finset (Fin (ℓ + 1)),
      J.card = k ∧ J.Nonempty ∧ ∑ j ∈ J, b j = 0 :=
    ⟨ℓ + 1, Finset.univ, by simp, ⟨0, Finset.mem_univ 0⟩, hb_zero⟩
  obtain ⟨J, hJcard, hJne, hJsum⟩ := Nat.find_spec hex
  set m : ℕ := Nat.find hex
  have hm_min : ∀ J' : Finset (Fin (ℓ + 1)), J'.Nonempty → ∑ j ∈ J', b j = 0 → m ≤ J'.card :=
    fun J' hne' hsum' ↦ Nat.find_min' hex ⟨J', rfl, hne', hsum'⟩
  have hm_pos : 1 ≤ m := hJcard ▸ Finset.card_pos.mpr hJne
  let e : Fin m ≃ J := (Fintype.equivFinOfCardEq (by simp [hJcard])).symm
  let c : Fin m → G := fun r ↦ b (e r)
  have hc_zero : IsZeroSumSeq c := by
    rw [isZeroSumSeq_iff]
    have h1 : ∑ r : Fin m, b (e r) = ∑ x : J, b x.val :=
      Fintype.sum_equiv e _ (fun x ↦ b x.val) (fun _ ↦ rfl)
    rw [h1, Finset.univ_eq_attach, Finset.sum_attach J b]
    exact hJsum
  have hc_min : IsMinimalZeroSumSeq c := by
    rw [isMinimalZeroSumSeq_iff_forall_nonempty_sum_eq_zero]
    refine ⟨hc_zero, fun K hKne hKsum ↦ ?_⟩
    let emb : Fin m ↪ Fin (ℓ + 1) :=
      ⟨fun r ↦ (e r).val, fun r₁ r₂ hr ↦ e.injective (Subtype.ext hr)⟩
    have hmap_ne : (K.map emb).Nonempty := hKne.map
    have hmap_sum : ∑ j ∈ K.map emb, b j = 0 := by
      rw [Finset.sum_map]
      exact hKsum
    have hm_le : m ≤ K.card := by simpa using hm_min (K.map emb) hmap_ne hmap_sum
    have hK_le : K.card ≤ m := (Finset.card_le_univ K).trans (by simp)
    exact Finset.eq_univ_of_card K (by simp [le_antisymm hK_le hm_le])
  have hm_le_ell : J.card ≤ ℓ := hJcard.trans_le ((hc_min.le_davenportConst hm_pos).trans hℓ)
  by_cases hlast : Fin.last ℓ ∈ J
  · let J' : Finset (Fin (ℓ + 1)) := Finset.univ \ J
    have hdisj : Disjoint J J' := disjoint_sdiff_self_right
    have hunion : J ∪ J' = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ J)
    have hJ'_ne : J'.Nonempty := by
      rw [← Finset.ne_empty_iff_nonempty, ne_eq, Finset.sdiff_eq_empty_iff_subset]
      intro hsub
      have heq : J = Finset.univ := Finset.eq_univ_of_forall fun x ↦ hsub (Finset.mem_univ x)
      have hcard_eq : J.card = ℓ + 1 := by simp [heq]
      omega
    have hJ'_sum : ∑ j ∈ J', b j = 0 := by
      have htot : ∑ j ∈ J, b j + ∑ j ∈ J', b j = ∑ j, b j := by
        rw [← Finset.sum_union hdisj, hunion]
      rw [hJsum, zero_add, hb_zero] at htot
      exact htot
    have hlast' : Fin.last ℓ ∉ J' := fun h ↦ (Finset.mem_sdiff.mp h).2 hlast
    exact exists_nonempty_subseq_of_last_notMem a hJ'_ne hlast' hJ'_sum
  · exact exists_nonempty_subseq_of_last_notMem a hJne hlast hJsum

/-- A finite additive abelian group `G` satisfies $D(G) = 1$ if and only if `G` is a
subsingleton. -/
theorem davenportConst_eq_one_iff :
    davenportConst G = 1 ↔ Subsingleton G := by
  refine ⟨fun h1 ↦ ?_, fun hsub ↦ ?_⟩
  · by_contra hnsub
    have : Nontrivial G := not_subsingleton_iff_nontrivial.mp hnsub
    obtain ⟨x, hx⟩ := exists_ne (0 : G)
    have h2 : 2 ≤ davenportConst G :=
      (isMinimalZeroSumSeq_pair_neg hx).le_davenportConst (by decide)
    omega
  · have hle : davenportConst G ≤ 1 :=
      (davenportConst_le_card G).trans (Finite.card_le_one_iff_subsingleton.mpr hsub)
    have hpos : 1 ≤ davenportConst G := davenportConst_pos G
    omega

/-- A finite additive abelian group `G` satisfies $D(G) = 1$ if and only if $|G| = 1$. -/
theorem davenportConst_eq_one_iff_card_eq_one :
    davenportConst G = 1 ↔ Nat.card G = 1 := by
  rw [davenportConst_eq_one_iff, ← Finite.card_le_one_iff_subsingleton]
  have hpos : 1 ≤ Nat.card G := Nat.card_pos
  omega

/-- A finite additive abelian group `G` satisfies $D(G) \le 2$ if and only if $|G| \le 2$. -/
theorem davenportConst_le_two_iff_card_le_two :
    davenportConst G ≤ 2 ↔ Nat.card G ≤ 2 := by
  refine ⟨fun hle ↦ ?_, fun hcard ↦ (davenportConst_le_card G).trans hcard⟩
  by_contra! hgt
  by_cases hex : ∃ g : G, g ≠ 0 ∧ g + g ≠ 0
  · obtain ⟨g, hg0, h2g⟩ := hex
    have hmin : IsMinimalZeroSumSeq ![g, g, -(g + g)] := by
      refine isMinimalZeroSumSeq_of_sum_eq_zero_of_ne_zero_fin_three (by simp) fun i ↦ ?_
      fin_cases i
      · exact hg0
      · exact hg0
      · exact neg_ne_zero.mpr h2g
    have h3 : 3 ≤ davenportConst G := hmin.le_davenportConst (by decide)
    omega
  · push Not at hex
    have h2zero : ∀ g : G, g + g = 0 := fun g ↦ by
      by_cases hg : g = 0
      · simp [hg]
      · exact hex g hg
    classical
    cases nonempty_fintype G
    rw [Nat.card_eq_fintype_card] at hgt
    have herase : 1 < ((Finset.univ : Finset G).erase 0).card := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ (0 : G)), Finset.card_univ]
      omega
    obtain ⟨g₁, hg₁, g₂, hg₂, hne12⟩ := Finset.one_lt_card.mp herase
    have hg₁0 : g₁ ≠ 0 := (Finset.mem_erase.mp hg₁).1
    have hg₂0 : g₂ ≠ 0 := (Finset.mem_erase.mp hg₂).1
    have hsum12_ne : g₁ + g₂ ≠ 0 := fun h0 ↦ hne12 <| by
      calc
        g₁ = g₁ + (g₂ + g₂) := by rw [h2zero g₂, add_zero]
        _ = (g₁ + g₂) + g₂ := (add_assoc g₁ g₂ g₂).symm
        _ = g₂ := by rw [h0, zero_add]
    have hsum3 : g₁ + g₂ + (g₁ + g₂) = 0 := by
      calc
        g₁ + g₂ + (g₁ + g₂) = (g₁ + g₁) + (g₂ + g₂) := add_add_add_comm g₁ g₂ g₁ g₂
        _ = 0 := by rw [h2zero g₁, h2zero g₂, add_zero]
    have hmin : IsMinimalZeroSumSeq ![g₁, g₂, g₁ + g₂] := by
      refine isMinimalZeroSumSeq_of_sum_eq_zero_of_ne_zero_fin_three (by simpa using hsum3)
        fun i ↦ ?_
      fin_cases i
      · exact hg₁0
      · exact hg₂0
      · exact hsum12_ne
    have h3 : 3 ≤ davenportConst G := hmin.le_davenportConst (by decide)
    omega

end SubseqAndSmallOrder

section ConcreteAndWitnesses

/-- The Davenport constant of $\mathbb{Z}/2\mathbb{Z}$ is $2$. -/
theorem davenportConst_zmod_two : davenportConst (ZMod 2) = 2 := by
  have hle : davenportConst (ZMod 2) ≤ 2 := by
    simpa [Nat.card_zmod] using davenportConst_le_card (ZMod 2)
  have hge : 2 ≤ davenportConst (ZMod 2) :=
    (isMinimalZeroSumSeq_pair_neg (by decide : (1 : ZMod 2) ≠ 0)).le_davenportConst (by decide)
  omega

/-- The Davenport constant of $\mathbb{Z}/3\mathbb{Z}$ is $3$. -/
theorem davenportConst_zmod_three : davenportConst (ZMod 3) = 3 := by
  have hle : davenportConst (ZMod 3) ≤ 3 := by
    simpa [Nat.card_zmod] using davenportConst_le_card (ZMod 3)
  have hmin : IsMinimalZeroSumSeq ![(1 : ZMod 3), 1, 1] := by
    refine isMinimalZeroSumSeq_of_sum_eq_zero_of_ne_zero_fin_three (by decide) fun i ↦ ?_
    fin_cases i <;> decide
  have hge : 3 ≤ davenportConst (ZMod 3) := hmin.le_davenportConst (by decide)
  omega

private lemma isMinimalZeroSumSeq_ones_snoc_neg_int (m : ℕ) :
    IsMinimalZeroSumSeq (Fin.snoc (fun _ : Fin m ↦ (1 : ℤ)) (-(m : ℤ))) := by
  set a : Fin (m + 1) → ℤ := Fin.snoc (fun _ : Fin m ↦ (1 : ℤ)) (-(m : ℤ))
  have ha_ne_last : ∀ x : Fin (m + 1), x ≠ Fin.last m → a x = 1 := fun x hx ↦ by
    obtain ⟨i, rfl⟩ := Fin.eq_castSucc_of_ne_last hx
    simp [a]
  rw [isMinimalZeroSumSeq_iff_forall_nonempty_sum_eq_zero]
  refine ⟨by rw [isZeroSumSeq_iff, Fin.sum_univ_castSucc]; simp [a], fun I hne hsum ↦ ?_⟩
  by_cases hlast : Fin.last m ∈ I
  · have herase_sum : ∑ x ∈ I.erase (Fin.last m), a x = ((I.erase (Fin.last m)).card : ℤ) := by
      rw [Finset.sum_congr rfl fun x hx ↦ ha_ne_last x (Finset.mem_erase.mp hx).1]
      simp
    have htot := Finset.add_sum_erase I a hlast
    rw [herase_sum, hsum] at htot
    simp only [a, Fin.snoc_last] at htot
    have hcard_erase : (I.erase (Fin.last m)).card = m := by omega
    have hcard_I : I.card = m + 1 := by
      have := Finset.card_erase_add_one hlast
      omega
    exact Finset.eq_univ_of_card I (by simp [hcard_I])
  · have hI_sum : ∑ x ∈ I, a x = (I.card : ℤ) := by
      rw [Finset.sum_congr rfl fun x hx ↦ ha_ne_last x fun heq ↦ hlast (heq ▸ hx)]
      simp
    rw [hsum] at hI_sum
    have hpos : 1 ≤ I.card := Finset.card_pos.mpr hne
    omega

/-- The extended Davenport constant of the infinite cyclic group $\mathbb{Z}$ is $\infty$. -/
theorem enatDavenportConst_int_eq_top : enatDavenportConst ℤ = ⊤ := by
  cases h : enatDavenportConst ℤ with
  | top => rfl
  | coe n =>
    have hle : ((n + 1 : ℕ) : ℕ∞) ≤ enatDavenportConst ℤ := by
      rw [enatDavenportConst_def]
      exact le_sSup ⟨n + 1, ⟨Nat.succ_pos n, _, isMinimalZeroSumSeq_ones_snoc_neg_int n⟩, rfl⟩
    rw [h, Nat.cast_le] at hle
    omega

/-- Non-vacuity witness: there exists a nontrivial additive abelian group with a length-$2$
zero-sum sequence. -/
theorem exists_nontrivial_isZeroSumSeq :
    ∃ (G : Type) (_ : AddCommGroup G) (_ : Nontrivial G),
      ∃ a : Fin 2 → G, IsZeroSumSeq a :=
  ⟨ℤ, inferInstance, inferInstance, ![(1 : ℤ), -1],
    (isMinimalZeroSumSeq_pair_neg Int.one_ne_zero).isZeroSumSeq⟩

/-- Non-tautology witness: there exists a nontrivial additive abelian group with a length-$2$
sequence that is not zero-sum. -/
theorem exists_nontrivial_not_isZeroSumSeq :
    ∃ (G : Type) (_ : AddCommGroup G) (_ : Nontrivial G),
      ∃ a : Fin 2 → G, ¬ IsZeroSumSeq a :=
  ⟨ℤ, inferInstance, inferInstance, ![(1 : ℤ), 1], by
    rw [isZeroSumSeq_iff, Fin.sum_univ_two]
    decide⟩

/-- Non-vacuity witness: there exists a nontrivial additive abelian group with a length-$4$
sequence that splits into two disjoint nonempty zero-sum subsequences. -/
theorem exists_nontrivial_splitsIntoTwoZeroSumSubseqs :
    ∃ (G : Type) (_ : AddCommGroup G) (_ : Nontrivial G),
      ∃ a : Fin 4 → G, SplitsIntoTwoZeroSumSubseqs a :=
  ⟨ℤ, inferInstance, inferInstance, ![(1 : ℤ), -1, 1, -1],
    ⟨{0, 1}, {2, 3}, by decide,
      ⟨⟨0, by decide⟩, by decide⟩,
      ⟨⟨2, by decide⟩, by decide⟩⟩⟩

/-- Non-tautology witness: there exists a nontrivial additive abelian group with a length-$2$
zero-sum sequence that does not split into two disjoint nonempty zero-sum subsequences. -/
theorem exists_nontrivial_not_splitsIntoTwoZeroSumSubseqs :
    ∃ (G : Type) (_ : AddCommGroup G) (_ : Nontrivial G),
      ∃ a : Fin 2 → G, ¬ SplitsIntoTwoZeroSumSubseqs a :=
  ⟨ℤ, inferInstance, inferInstance, ![(1 : ℤ), -1],
    (isMinimalZeroSumSeq_pair_neg Int.one_ne_zero).not_splitsIntoTwoZeroSumSubseqs⟩

/-- Non-vacuity witness: there exists a nontrivial additive abelian group with a length-$2$
minimal zero-sum sequence. -/
theorem exists_nontrivial_isMinimalZeroSumSeq :
    ∃ (G : Type) (_ : AddCommGroup G) (_ : Nontrivial G),
      ∃ a : Fin 2 → G, IsMinimalZeroSumSeq a :=
  ⟨ℤ, inferInstance, inferInstance, ![(1 : ℤ), -1],
    isMinimalZeroSumSeq_pair_neg Int.one_ne_zero⟩

/-- Non-tautology witness: there exists a nontrivial additive abelian group with a length-$4$
zero-sum sequence that is not a minimal zero-sum sequence. -/
theorem exists_nontrivial_not_isMinimalZeroSumSeq :
    ∃ (G : Type) (_ : AddCommGroup G) (_ : Nontrivial G),
      ∃ a : Fin 4 → G, IsZeroSumSeq a ∧ ¬ IsMinimalZeroSumSeq a := by
  refine ⟨ℤ, inferInstance, inferInstance, ![(1 : ℤ), -1, 1, -1], ?_, ?_⟩
  · rw [isZeroSumSeq_iff]
    decide
  · rw [isMinimalZeroSumSeq_iff, not_and]
    intro _
    rw [not_not]
    exact ⟨{0, 1}, {2, 3}, by decide, ⟨⟨0, by decide⟩, by decide⟩, ⟨⟨2, by decide⟩, by decide⟩⟩

end ConcreteAndWitnesses
