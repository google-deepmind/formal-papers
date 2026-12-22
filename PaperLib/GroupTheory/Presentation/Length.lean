module

public import Mathlib.Data.ENat.Lattice
public import Mathlib.GroupTheory.Abelianization.Defs
public import Mathlib.GroupTheory.FinitelyPresentedGroup
public import Mathlib.GroupTheory.FreeGroup.Reduce

import PaperLib.GroupTheory.Presentation.Basic
import PaperLib.GroupTheory.Presentation.Tietze.Abelianization

/-!
# Presentation Length of Finitely Presented Groups

This module defines the reduced word length and relator excess on free groups, the presentation
length of a finite relator list, and the intrinsic presentation length
$\ell(G) \in \mathbb{N}_\infty$ of an arbitrary group $G$ (following Cooper, Agol--Groves--Manning,
and Liu):
$$
  \ell(G) = \inf \Bigl\{ \sum_{r \in R} \max(|r|_{\mathrm{red}} - 2,\, 0) \;\Big|\;
  n \in \mathbb{N},\; R \in \mathrm{List}(F(\mathrm{Fin}\, n)),\;
  \langle \mathrm{Fin}\, n \mid R \rangle \simeq G \Bigr\},
$$
where non-finitely-presented groups cleanly receive $\ell(G) = \top$.

We establish invariance of $\ell(G)$ under group isomorphism, attainment of the infimum whenever
$\ell(G) \neq \top$, exact zero-length evaluations for trivial groups, $\mathbb{Z}$, finite-rank
free groups $F_n$, and $\mathbb{Z}/2\mathbb{Z}$, a structural theorem proving that the
abelianization of any group presented by relators of reduced length at most $2$ has no odd-order
torsion, and consequently the lower bound $1 \le \ell(\mathbb{Z}/m\mathbb{Z})$ for every odd
$m \ge 3$ and exact evaluation $\ell(\mathbb{Z}/3\mathbb{Z}) = 1$.

## Main declarations

* `FreeGroup.wordLength`, `FreeGroup.wordLength_def`, `FreeGroup.wordLength_one`,
  `FreeGroup.wordLength_of`, `FreeGroup.wordLength_inv`, `FreeGroup.wordLength_mul_le`,
  `FreeGroup.wordLength_eq_zero_iff`, `FreeGroup.wordLength_of_pow`,
  `FreeGroup.wordLength_of_zpow`, `FreeGroup.wordLength_le_two_cases`: reduced word length on
  `FreeGroup α` and explicit classification of reduced words of length at most $2$.
* `FreeGroup.relatorExcess`, `FreeGroup.relatorExcess_def`,
  `FreeGroup.relatorExcess_eq_zero_iff`, `FreeGroup.relatorExcess_of_three_le`,
  `FreeGroup.relatorExcess_inv`: relator excess $\max(|w|_{\mathrm{red}} - 2, 0)$.
* `Group.presentationLengthOfList`, `Group.presentationLengthOfList_def`,
  `Group.presentationLengthOfList_nil`, `Group.presentationLengthOfList_cons`,
  `Group.presentationLengthOfList_append`: total relator excess of a finite relator list.
* `Group.presentationLength`, `Group.presentationLength_def`,
  `Group.presentationLength_le_of_mulEquiv`, `Group.presentationLength_congr`,
  `Group.exists_presentation_of_presentationLength_ne_top`,
  `Group.presentationLength_ne_top_iff_isFinitelyPresented`,
  `Group.presentationLength_eq_top_iff_not_isFinitelyPresented`: intrinsic presentation length
  $\ell(G) \in \mathbb{N}_\infty$, isomorphism invariance, attainment, and finiteness equivalence.
* `PresentedGroup.eq_zero_of_nsmul_eq_zero_of_wordLength_le_two`: absence of nontrivial odd
  torsion in the abelianization of any presentation whose relators have reduced length $\le 2$.
* `Group.presentationLength_subsingleton`, `Group.presentationLength_int`,
  `Group.presentationLength_freeGroup_fin`, `Group.presentationLength_zmod_two`,
  `Group.presentationLength_zmod_le`, `Group.presentationLength_zmod_of_odd_gt_one`,
  `Group.presentationLength_zmod_three`: exact presentation lengths and upper/lower bounds.

## References

* Yi Liu, *Entropy versus volume via Heegaard diagrams*, arXiv:2312.14255 (2023) (source
  licensed under CC BY 4.0).
-/

public section

/-! ### 1. Reduced Word Length and Relator Excess -/

namespace FreeGroup

/-- The **reduced word length** $|w|_{\mathrm{red}}$ of a free-group element `w : FreeGroup α`,
defined as the length of its freely reduced word `(FreeGroup.toWord w).length`. -/
noncomputable def wordLength {α : Type*} (w : FreeGroup α) : ℕ := by
  classical
  exact (FreeGroup.toWord w).length

/-- Unfolding lemma for `FreeGroup.wordLength` in terms of `FreeGroup.toWord` for any
`[DecidableEq α]` instance. -/
theorem wordLength_def {α : Type*} [DecidableEq α] (w : FreeGroup α) :
    wordLength w = (FreeGroup.toWord w).length := by
  rw [wordLength]
  congr 2
  exact Subsingleton.elim _ _

/-- The identity element of `FreeGroup α` has reduced word length `0`. -/
@[simp, grind =]
theorem wordLength_one {α : Type*} : wordLength (1 : FreeGroup α) = 0 := by
  classical
  rw [wordLength_def, toWord_one, List.length_nil]

/-- Every free generator `FreeGroup.of a` has reduced word length `1`. -/
@[simp, grind =]
theorem wordLength_of {α : Type*} (a : α) : wordLength (of a) = 1 := by
  classical
  rw [wordLength_def, toWord_of, List.length_singleton]

/-- Inversion preserves reduced word length in `FreeGroup α`. -/
@[simp, grind =]
theorem wordLength_inv {α : Type*} (w : FreeGroup α) : wordLength w⁻¹ = wordLength w := by
  classical
  rw [wordLength_def, wordLength_def, toWord_inv, invRev_length]

/-- Triangle inequality for reduced word length in `FreeGroup α`. -/
theorem wordLength_mul_le {α : Type*} (x y : FreeGroup α) :
    wordLength (x * y) ≤ wordLength x + wordLength y := by
  classical
  rw [wordLength_def, wordLength_def, wordLength_def]
  exact FreeGroup.norm_mul_le x y

/-- An element of `FreeGroup α` has reduced word length `0` if and only if it is `1`. -/
@[simp, grind =]
theorem wordLength_eq_zero_iff {α : Type*} {w : FreeGroup α} : wordLength w = 0 ↔ w = 1 := by
  classical
  rw [wordLength_def, List.length_eq_zero_iff, toWord_eq_nil_iff]

/-- The `n`-th power of a generator `FreeGroup.of a` has reduced word length `n`. -/
@[simp, grind =]
theorem wordLength_of_pow {α : Type*} (a : α) (n : ℕ) : wordLength (of a ^ n) = n := by
  classical
  rw [wordLength_def, toWord_of_pow, List.length_replicate]

/-- The integer `n`-th power of a generator `FreeGroup.of a` has reduced word length `n.natAbs`. -/
@[simp, grind =]
theorem wordLength_of_zpow {α : Type*} (a : α) (n : ℤ) :
    wordLength (of a ^ n) = n.natAbs := by
  classical
  rw [wordLength_def, toWord_of_zpow, List.length_replicate]

/-- Explicit classification of elements of `FreeGroup α` with reduced word length at most `2`. -/
theorem wordLength_le_two_cases {α : Type*} {w : FreeGroup α} (hw : wordLength w ≤ 2) :
    w = 1 ∨
      (∃ a : α, w = of a ∨ w = (of a)⁻¹) ∨
      (∃ a b : α,
        w = of a * of b ∨
        w = (of a)⁻¹ * (of b)⁻¹ ∨
        (a ≠ b ∧ (w = of a * (of b)⁻¹ ∨ w = (of a)⁻¹ * of b))) := by
  classical
  rw [wordLength_def] at hw
  have hred : IsReduced w.toWord := isReduced_toWord
  have hmk : mk w.toWord = w := mk_toWord
  cases hL : w.toWord with
  | nil =>
    left
    rw [← hmk, hL, one_eq_mk]
  | cons p₁ t₁ =>
    cases t₁ with
    | nil =>
      right; left
      rcases p₁ with ⟨a, b⟩
      refine ⟨a, ?_⟩
      cases b
      · right; rw [← hmk, hL]; rfl
      · left; rw [← hmk, hL]; rfl
    | cons p₂ t₂ =>
      cases t₂ with
      | nil =>
        right; right
        rw [hL, isReduced_cons_cons] at hred
        rcases p₁ with ⟨a, b₁⟩
        rcases p₂ with ⟨c, b₂⟩
        have hne : a = c → b₁ = b₂ := hred.1
        refine ⟨a, c, ?_⟩
        cases b₁ <;> (cases b₂ <;> [skip; skip])
        · right; left
          rw [← hmk, hL]
          simp only [of, inv_mk, mul_mk]; rfl
        · right; right
          refine ⟨fun hac ↦ Bool.noConfusion (hne hac), Or.inr ?_⟩
          rw [← hmk, hL]
          simp only [of, inv_mk, mul_mk]; rfl
        · right; right
          refine ⟨fun hac ↦ Bool.noConfusion (hne hac), Or.inl ?_⟩
          rw [← hmk, hL]
          simp only [of, inv_mk, mul_mk]; rfl
        · left
          rw [← hmk, hL]
          simp only [of, mul_mk]; rfl
      | cons p₃ t₃ =>
        rw [hL] at hw
        simp only [List.length_cons] at hw
        omega

/-- The **relator excess** of a free-group element `w : FreeGroup α`, defined as
`wordLength w - 2` (truncated at `0`). -/
noncomputable def relatorExcess {α : Type*} (w : FreeGroup α) : ℕ :=
  wordLength w - 2

/-- Unfolding lemma for `FreeGroup.relatorExcess`. -/
theorem relatorExcess_def {α : Type*} (w : FreeGroup α) :
    relatorExcess w = wordLength w - 2 := by
  rw [relatorExcess]

/-- The relator excess of `w` vanishes if and only if `wordLength w ≤ 2`. -/
@[simp, grind =]
theorem relatorExcess_eq_zero_iff {α : Type*} (w : FreeGroup α) :
    relatorExcess w = 0 ↔ wordLength w ≤ 2 := by
  rw [relatorExcess_def]
  exact Nat.sub_eq_zero_iff_le

/-- A relator of reduced word length at least `3` contributes strictly positive excess (`≥ 1`). -/
theorem relatorExcess_of_three_le {α : Type*} {w : FreeGroup α} (hw : 3 ≤ wordLength w) :
    1 ≤ relatorExcess w := by
  rw [relatorExcess_def]
  omega

/-- Inversion preserves relator excess. -/
@[simp, grind =]
theorem relatorExcess_inv {α : Type*} (w : FreeGroup α) :
    relatorExcess w⁻¹ = relatorExcess w := by
  rw [relatorExcess_def, relatorExcess_def, wordLength_inv]

/-- The identity relator has excess `0`. -/
@[simp, grind =]
theorem relatorExcess_one {α : Type*} : relatorExcess (1 : FreeGroup α) = 0 := by
  rw [relatorExcess_eq_zero_iff, wordLength_one]
  omega

/-- A single-letter relator `FreeGroup.of a` has excess `0`. -/
@[simp, grind =]
theorem relatorExcess_of {α : Type*} (a : α) : relatorExcess (of a) = 0 := by
  rw [relatorExcess_eq_zero_iff, wordLength_of]
  omega

/-- The relator `FreeGroup.of a ^ n` has excess `n - 2`. -/
@[simp, grind =]
theorem relatorExcess_of_pow {α : Type*} (a : α) (n : ℕ) :
    relatorExcess (of a ^ n) = n - 2 := by
  rw [relatorExcess_def, wordLength_of_pow]

end FreeGroup

/-! ### 2. Intrinsic Presentation Length of a Group -/

namespace Group

/-- The **presentation length** of a finite list of relators `R : List (FreeGroup α)`, defined as
the sum $\sum_{r \in R} \max(|r|_{\mathrm{red}} - 2,\, 0)$ of relator excesses. -/
noncomputable def presentationLengthOfList {α : Type*} (R : List (FreeGroup α)) : ℕ :=
  (R.map FreeGroup.relatorExcess).sum

/-- Unfolding lemma for `Group.presentationLengthOfList`. -/
theorem presentationLengthOfList_def {α : Type*} (R : List (FreeGroup α)) :
    presentationLengthOfList R = (R.map FreeGroup.relatorExcess).sum := by
  rw [presentationLengthOfList]

/-- The empty relator list has presentation length `0`. -/
@[simp, grind =]
theorem presentationLengthOfList_nil {α : Type*} :
    presentationLengthOfList ([] : List (FreeGroup α)) = 0 := by
  rw [presentationLengthOfList_def, List.map_nil, List.sum_nil]

/-- Prepending a relator `r` adds `FreeGroup.relatorExcess r` to the presentation length. -/
@[simp, grind =]
theorem presentationLengthOfList_cons {α : Type*} (r : FreeGroup α)
    (R : List (FreeGroup α)) :
    presentationLengthOfList (r :: R) =
      FreeGroup.relatorExcess r + presentationLengthOfList R := by
  rw [presentationLengthOfList_def, presentationLengthOfList_def, List.map_cons, List.sum_cons]

/-- Presentation length of relator lists is additive under concatenation. -/
@[simp, grind =]
theorem presentationLengthOfList_append {α : Type*} (R₁ R₂ : List (FreeGroup α)) :
    presentationLengthOfList (R₁ ++ R₂) =
      presentationLengthOfList R₁ + presentationLengthOfList R₂ := by
  rw [presentationLengthOfList_def, presentationLengthOfList_def, presentationLengthOfList_def,
    List.map_append, List.sum_append]

/-- A relator list has presentation length `0` if and only if every relator in the list has
reduced word length at most `2`. -/
@[simp, grind =]
theorem presentationLengthOfList_eq_zero_iff {α : Type*} (R : List (FreeGroup α)) :
    presentationLengthOfList R = 0 ↔ ∀ r ∈ R, FreeGroup.wordLength r ≤ 2 := by
  induction R with
  | nil => simp
  | cons r R ih =>
    simp [presentationLengthOfList_cons, ih, FreeGroup.relatorExcess_eq_zero_iff]

/-- The **intrinsic presentation length** $\ell(G) \in \mathbb{N}_\infty$ of a group `G`: the
infimum of `presentationLengthOfList R` over all finite presentations
`PresentedGroup R.toFinset ≃* G` on `Fin n`, taking the value `⊤` when `G` is not finitely
presented. -/
noncomputable def presentationLength (G : Type*) [Group G] : ℕ∞ :=
  sInf {k : ℕ∞ | ∃ (n : ℕ) (R : List (FreeGroup (Fin n))),
    Nonempty (PresentedGroup (R.toFinset : Set (FreeGroup (Fin n))) ≃* G) ∧
      (presentationLengthOfList R : ℕ∞) = k}

/-- Unfolding lemma for `Group.presentationLength`. -/
theorem presentationLength_def (G : Type*) [Group G] :
    presentationLength G = sInf {k : ℕ∞ | ∃ (n : ℕ) (R : List (FreeGroup (Fin n))),
      Nonempty (PresentedGroup (R.toFinset : Set (FreeGroup (Fin n))) ≃* G) ∧
        (presentationLengthOfList R : ℕ∞) = k} := by
  rw [presentationLength]

/-- Any finite presentation `PresentedGroup R.toFinset ≃* G` gives an upper bound
`presentationLength G ≤ presentationLengthOfList R`. -/
theorem presentationLength_le_of_mulEquiv {G : Type*} [Group G] {n : ℕ}
    (R : List (FreeGroup (Fin n)))
    (e : PresentedGroup (R.toFinset : Set (FreeGroup (Fin n))) ≃* G) :
    presentationLength G ≤ presentationLengthOfList R := by
  rw [presentationLength_def]
  exact sInf_le ⟨n, R, ⟨e⟩, rfl⟩

/-- Presentation length is an isomorphism invariant of groups. -/
theorem presentationLength_congr {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    presentationLength G = presentationLength H := by
  rw [presentationLength_def, presentationLength_def]
  refine congrArg sInf (Set.ext fun k ↦ ?_)
  constructor
  · rintro ⟨n, R, ⟨eG⟩, hk⟩
    exact ⟨n, R, ⟨eG.trans e⟩, hk⟩
  · rintro ⟨n, R, ⟨eH⟩, hk⟩
    exact ⟨n, R, ⟨eH.trans e.symm⟩, hk⟩

/-- If `presentationLength G ≠ ⊤`, then the infimum is attained by an explicit finite
presentation `(n, R)` with `PresentedGroup R.toFinset ≃* G` and
`(presentationLengthOfList R : ℕ∞) = presentationLength G`. -/
theorem exists_presentation_of_presentationLength_ne_top {G : Type*} [Group G]
    (hG : presentationLength G ≠ ⊤) :
    ∃ (n : ℕ) (R : List (FreeGroup (Fin n))),
      Nonempty (PresentedGroup (R.toFinset : Set (FreeGroup (Fin n))) ≃* G) ∧
        (presentationLengthOfList R : ℕ∞) = presentationLength G := by
  let S : Set ℕ∞ := {k : ℕ∞ | ∃ (n : ℕ) (R : List (FreeGroup (Fin n))),
    Nonempty (PresentedGroup (R.toFinset : Set (FreeGroup (Fin n))) ≃* G) ∧
      (presentationLengthOfList R : ℕ∞) = k}
  have hS_ne : S.Nonempty := by
    by_contra hEmpty
    rw [Set.not_nonempty_iff_eq_empty] at hEmpty
    apply hG
    rw [presentationLength_def]
    change sInf S = ⊤
    rw [hEmpty, sInf_empty]
  have hmem : sInf S ∈ S := csInf_mem hS_ne
  rw [← presentationLength_def] at hmem
  exact hmem

/-- A group has finite presentation length (`presentationLength G ≠ ⊤`) if and only if it is
finitely presented (`Group.IsFinitelyPresented G`). -/
theorem presentationLength_ne_top_iff_isFinitelyPresented (G : Type*) [Group G] :
    presentationLength G ≠ ⊤ ↔ Group.IsFinitelyPresented G := by
  classical
  constructor
  · intro hne
    obtain ⟨n, R, ⟨e⟩, -⟩ := exists_presentation_of_presentationLength_ne_top hne
    have hP : Group.IsFinitelyPresented
        (PresentedGroup (R.toFinset : Set (FreeGroup (Fin n)))) :=
      ⟨n, PresentedGroup.mk _, PresentedGroup.mk_surjective _,
        ⟨(R.toFinset : Set (FreeGroup (Fin n))), R.toFinset.finite_toSet, by
          ext w
          rw [MonoidHom.mem_ker, PresentedGroup.mk_eq_one_iff]⟩⟩
    exact Group.IsFinitelyPresented.equiv e
  · rintro ⟨n, φ, hφ, S, hSfin, hS⟩
    let R : List (FreeGroup (Fin n)) := hSfin.toFinset.toList
    have hRset : (R.toFinset : Set (FreeGroup (Fin n))) = S := by
      ext x
      simp [R]
    let e : PresentedGroup (R.toFinset : Set (FreeGroup (Fin n))) ≃* G :=
      (QuotientGroup.quotientMulEquivOfEq (by rw [hRset, hS])).trans
        (QuotientGroup.quotientKerEquivOfSurjective φ hφ)
    have hle := presentationLength_le_of_mulEquiv R e
    exact ne_top_of_le_ne_top (ENat.natCast_ne_top _) hle

/-- A group has presentation length `⊤` if and only if it is not finitely presented. -/
theorem presentationLength_eq_top_iff_not_isFinitelyPresented (G : Type*) [Group G] :
    presentationLength G = ⊤ ↔ ¬ Group.IsFinitelyPresented G := by
  rw [← not_iff_not, not_not]
  exact presentationLength_ne_top_iff_isFinitelyPresented G

end Group

/-! ### 3. Structural Theorem: No Odd Torsion in Length-Zero Abelianizations -/

section LengthZeroAbelianization

private def relOfSubgroup {α : Type*} (K : AddSubgroup (α →₀ ℤ)) (a b : α) : Prop :=
  (Finsupp.single a (1 : ℤ) - Finsupp.single b 1 ∈ K) ∨
    (Finsupp.single a (1 : ℤ) + Finsupp.single b 1 ∈ K)

private lemma relOfSubgroup_equivalence {α : Type*} (K : AddSubgroup (α →₀ ℤ)) :
    Equivalence (relOfSubgroup K) where
  refl a := Or.inl (by rw [sub_self]; exact K.zero_mem)
  symm {a b} h := by
    rcases h with hab | hab
    · refine Or.inl ?_
      have heq : Finsupp.single b (1 : ℤ) - Finsupp.single a 1 =
          -(Finsupp.single a 1 - Finsupp.single b 1) := by abel
      rw [heq]
      exact K.neg_mem hab
    · refine Or.inr ?_
      rwa [add_comm]
  trans {a b c} h₁ h₂ := by
    rcases h₁ with hab | hab <;> rcases h₂ with hbc | hbc
    · refine Or.inl ?_
      have heq : Finsupp.single a (1 : ℤ) - Finsupp.single c 1 =
          (Finsupp.single a 1 - Finsupp.single b 1) +
            (Finsupp.single b 1 - Finsupp.single c 1) := by abel
      rw [heq]
      exact K.add_mem hab hbc
    · refine Or.inr ?_
      have heq : Finsupp.single a (1 : ℤ) + Finsupp.single c 1 =
          (Finsupp.single a 1 - Finsupp.single b 1) +
            (Finsupp.single b 1 + Finsupp.single c 1) := by abel
      rw [heq]
      exact K.add_mem hab hbc
    · refine Or.inr ?_
      have heq : Finsupp.single a (1 : ℤ) + Finsupp.single c 1 =
          (Finsupp.single a 1 + Finsupp.single b 1) -
            (Finsupp.single b 1 - Finsupp.single c 1) := by abel
      rw [heq]
      exact K.sub_mem hab hbc
    · refine Or.inl ?_
      have heq : Finsupp.single a (1 : ℤ) - Finsupp.single c 1 =
          (Finsupp.single a 1 + Finsupp.single b 1) -
            (Finsupp.single b 1 + Finsupp.single c 1) := by abel
      rw [heq]
      exact K.sub_mem hab hbc

private lemma odd_dvd_int_cancel {p : ℕ} (hp : Odd p) {z : ℤ}
    (h : (2 : ℤ) ∣ (p : ℤ) * z) : (2 : ℤ) ∣ z := by
  rcases hp with ⟨k, rfl⟩
  have heq : z = ((2 * k + 1 : ℕ) : ℤ) * z - 2 * ((k : ℤ) * z) := by
    push_cast
    ring
  rw [heq]
  exact dvd_sub h (dvd_mul_right 2 _)

private lemma odd_nsmul_mem_closure_int_le_two {S : Set ℤ}
    (hS : ∀ c ∈ S, c = 0 ∨ c = 1 ∨ c = -1 ∨ c = 2 ∨ c = -2)
    {p : ℕ} (hp : Odd p) {z : ℤ} (hz : (p : ℕ) • z ∈ AddSubgroup.closure S) :
    z ∈ AddSubgroup.closure S := by
  classical
  by_cases h1 : (1 : ℤ) ∈ S ∨ (-1 : ℤ) ∈ S
  · have h1mem : (1 : ℤ) ∈ AddSubgroup.closure S := by
      rcases h1 with hpos | hneg
      · exact AddSubgroup.subset_closure hpos
      · simpa using (AddSubgroup.closure S).neg_mem (AddSubgroup.subset_closure hneg)
    have hsmul : z • (1 : ℤ) ∈ AddSubgroup.closure S :=
      (AddSubgroup.closure S).zsmul_mem h1mem z
    simpa using hsmul
  · push Not at h1
    have hS2 : ∀ c ∈ S, (2 : ℤ) ∣ c := by
      intro c hc
      rcases hS c hc with rfl | rfl | rfl | rfl | rfl
      · exact dvd_zero 2
      · exact absurd hc h1.1
      · exact absurd hc h1.2
      · exact dvd_refl 2
      · exact ⟨-1, by norm_num⟩
    have hdvd_closure : ∀ y ∈ AddSubgroup.closure S, (2 : ℤ) ∣ y := by
      intro y hy
      let D : AddSubgroup ℤ :=
        { carrier := {y : ℤ | (2 : ℤ) ∣ y}
          zero_mem' := dvd_zero 2
          add_mem' := fun hx hy' ↦ dvd_add hx hy'
          neg_mem' := fun hx ↦ dvd_neg.mpr hx }
      exact ((AddSubgroup.closure_le (K := D)).mpr hS2) hy
    by_cases h2 : (2 : ℤ) ∈ S ∨ (-2 : ℤ) ∈ S
    · have h2mem : (2 : ℤ) ∈ AddSubgroup.closure S := by
        rcases h2 with hpos | hneg
        · exact AddSubgroup.subset_closure hpos
        · simpa using (AddSubgroup.closure S).neg_mem (AddSubgroup.subset_closure hneg)
      have hmul : (2 : ℤ) ∣ (p : ℤ) * z := by
        have := hdvd_closure ((p : ℕ) • z) hz
        simpa [nsmul_eq_mul] using this
      rcases odd_dvd_int_cancel hp hmul with ⟨k, rfl⟩
      have hsmul : k • (2 : ℤ) ∈ AddSubgroup.closure S :=
        (AddSubgroup.closure S).zsmul_mem h2mem k
      simpa [zsmul_eq_mul, mul_comm] using hsmul
    · push Not at h2
      have hS0 : S ⊆ {(0 : ℤ)} := by
        intro c hc
        rcases hS c hc with rfl | rfl | rfl | rfl | rfl
        · exact Set.mem_singleton 0
        · exact absurd hc h1.1
        · exact absurd hc h1.2
        · exact absurd hc h2.1
        · exact absurd hc h2.2
      have hle_bot : AddSubgroup.closure S ≤ ⊥ :=
        (AddSubgroup.closure_le (K := (⊥ : AddSubgroup ℤ))).mpr
          (by intro c hc; rw [Set.mem_singleton_iff.mp (hS0 hc)]; rfl)
      have hpz0 : (p : ℤ) * z = 0 := by
        have := hle_bot hz
        rw [AddSubgroup.mem_bot, nsmul_eq_mul] at this
        exact this
      have hp0 : (p : ℤ) ≠ 0 := by
        rcases hp with ⟨k, rfl⟩
        omega
      have hz0 : z = 0 := (mul_eq_zero.mp hpz0).resolve_left hp0
      rw [hz0]
      exact (AddSubgroup.closure S).zero_mem

private lemma odd_nsmul_mem_closure_finsupp_single_le_two {Q : Type*} {T : Set (Q →₀ ℤ)}
    (hT : ∀ t ∈ T, t = 0 ∨
      ∃ C c, (c = 0 ∨ c = 1 ∨ c = -1 ∨ c = 2 ∨ c = -2) ∧ t = Finsupp.single C c)
    {p : ℕ} (hp : Odd p) {w : Q →₀ ℤ} (hw : (p : ℕ) • w ∈ AddSubgroup.closure T) :
    w ∈ AddSubgroup.closure T := by
  classical
  let L : AddSubgroup (Q →₀ ℤ) := AddSubgroup.closure T
  let S_coord (C : Q) : Set ℤ := {c : ℤ | Finsupp.single C c ∈ T}
  let K_coord (C : Q) : AddSubgroup ℤ := AddSubgroup.closure (S_coord C)
  let M : AddSubgroup (Q →₀ ℤ) :=
    { carrier := {v : Q →₀ ℤ | ∀ C : Q, v C ∈ K_coord C}
      zero_mem' := fun C ↦ (K_coord C).zero_mem
      add_mem' := fun hv₁ hv₂ C ↦ (K_coord C).add_mem (hv₁ C) (hv₂ C)
      neg_mem' := fun hv C ↦ (K_coord C).neg_mem (hv C) }
  have hLM : L ≤ M := by
    refine (AddSubgroup.closure_le (K := M)).mpr ?_
    intro t ht C
    rcases hT t ht with rfl | ⟨C₀, c, -, rfl⟩
    · exact (K_coord C).zero_mem
    · by_cases hCC₀ : C = C₀
      · subst hCC₀
        rw [Finsupp.single_eq_same]
        exact AddSubgroup.subset_closure ht
      · rw [Finsupp.single_eq_of_ne hCC₀]
        exact (K_coord C).zero_mem
  have hsingle_mem : ∀ (C : Q) (z : ℤ), z ∈ K_coord C → Finsupp.single C z ∈ L := by
    intro C z hz
    let P : AddSubgroup ℤ :=
      { carrier := {x : ℤ | Finsupp.single C x ∈ L}
        zero_mem' := show Finsupp.single C (0 : ℤ) ∈ L by
          rw [Finsupp.single_zero]; exact L.zero_mem
        add_mem' := fun {a b} hx hy ↦ show Finsupp.single C (a + b) ∈ L by
          rw [Finsupp.single_add]; exact L.add_mem hx hy
        neg_mem' := fun {a} hx ↦ show Finsupp.single C (-a) ∈ L by
          rw [Finsupp.single_neg]; exact L.neg_mem hx }
    have hSP : S_coord C ⊆ P := fun c hc ↦ AddSubgroup.subset_closure hc
    exact ((AddSubgroup.closure_le (K := P)).mpr hSP) hz
  have hML : M ≤ L := by
    intro v hv
    rw [← Finsupp.sum_single v, Finsupp.sum]
    exact L.sum_mem fun C _ ↦ hsingle_mem C (v C) (hv C)
  have hwM : (p : ℕ) • w ∈ M := hLM hw
  refine hML fun C ↦ ?_
  have hSC : ∀ c ∈ S_coord C, c = 0 ∨ c = 1 ∨ c = -1 ∨ c = 2 ∨ c = -2 := by
    intro c hc
    by_cases hc_zero : c = 0
    · exact Or.inl hc_zero
    · rcases hT (Finsupp.single C c) hc with hzero | ⟨C₀, c₀, hc₀, heq⟩
      · exfalso
        have hval := congrArg (fun f : Q →₀ ℤ ↦ f C) hzero
        rw [Finsupp.single_eq_same, FunLike.coe_zero, Pi.zero_apply] at hval
        exact hc_zero hval
      · have hCeq : C = C₀ := by
          by_contra hne
          have hval := congrArg (fun f : Q →₀ ℤ ↦ f C) heq
          rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hne] at hval
          exact hc_zero hval
        subst hCeq
        have hval := congrArg (fun f : Q →₀ ℤ ↦ f C) heq
        rw [Finsupp.single_eq_same, Finsupp.single_eq_same] at hval
        rwa [hval]
  have hpwC : (p : ℕ) • w C ∈ K_coord C := by
    simpa [M] using hwM C
  exact odd_nsmul_mem_closure_int_le_two hSC hp hpwC

end LengthZeroAbelianization

namespace PresentedGroup

/-- **No Odd Torsion in Abelianizations of Length-Zero Presentations**: if every relator in
`R : Set (FreeGroup α)` has reduced word length at most `2`, then `Additive (Abelianization
(PresentedGroup R))` has no nontrivial odd-order torsion. -/
theorem eq_zero_of_nsmul_eq_zero_of_wordLength_le_two {α : Type*} {R : Set (FreeGroup α)}
    (hR : ∀ r ∈ R, FreeGroup.wordLength r ≤ 2) {p : ℕ} (hp : Odd p)
    {x : Additive (Group.Abelianization (PresentedGroup R))} (hx : p • x = 0) : x = 0 := by
  classical
  let K : AddSubgroup (α →₀ ℤ) :=
    AddSubgroup.closure ((fun r ↦ Multiplicative.toAdd (FreeGroup.exponentSum r)) '' R)
  let e : Additive (Group.Abelianization (PresentedGroup R)) ≃+ (α →₀ ℤ) ⧸ K :=
    PresentedGroup.abelianizationFinsuppAddEquiv R
  obtain ⟨v, hv⟩ := QuotientAddGroup.mk_surjective (e x)
  have hpv : (p : ℕ) • v ∈ K := by
    have hpx : (p : ℕ) • (e x) = 0 := by rw [← map_nsmul, hx, map_zero]
    rw [← hv, ← QuotientAddGroup.mk_nsmul] at hpx
    exact (QuotientAddGroup.eq_zero_iff _).mp hpx
  suffices hvK : v ∈ K by
    have hex0 : e x = 0 := by
      rw [← hv]
      exact (QuotientAddGroup.eq_zero_iff _).mpr hvK
    exact e.injective (hex0.trans (map_zero e).symm)
  let s : Setoid α := ⟨relOfSubgroup K, relOfSubgroup_equivalence K⟩
  let Q := Quotient s
  let rep : Q → α := Quotient.out
  let sgn : α → ℤ := fun a ↦
    if Finsupp.single a (1 : ℤ) - Finsupp.single (rep (Quotient.mk s a)) 1 ∈ K then 1 else -1
  have hsgn_cases : ∀ a : α, sgn a = 1 ∨ sgn a = -1 := fun a ↦ by
    dsimp [sgn]
    split_ifs <;> simp
  have hsgn_mem : ∀ a : α,
      Finsupp.single a (1 : ℤ) - sgn a • Finsupp.single (rep (Quotient.mk s a)) 1 ∈ K := by
    intro a
    have hrel : relOfSubgroup K a (rep (Quotient.mk s a)) :=
      (relOfSubgroup_equivalence K).symm
        (Quotient.exact (Quotient.out_eq (Quotient.mk s a)))
    dsimp [sgn]
    split_ifs with hsub
    · simpa using hsub
    · rcases hrel with hsub' | hadd
      · exact absurd hsub' hsub
      · simpa [sub_eq_add_neg] using hadd
  let Φ : (α →₀ ℤ) →+ (Q →₀ ℤ) :=
    Finsupp.liftAddHom fun a ↦
      zmultiplesHom (Q →₀ ℤ) (Finsupp.single (Quotient.mk s a) (sgn a))
  let Ψ : (Q →₀ ℤ) →+ (α →₀ ℤ) :=
    Finsupp.liftAddHom fun C ↦ Finsupp.singleAddHom (rep C)
  have hΦ_single :
      ∀ a : α, Φ (Finsupp.single a 1) = Finsupp.single (Quotient.mk s a) (sgn a) := by
    intro a
    simp [Φ]
  have hΨ_single :
      ∀ C : Q, ∀ c : ℤ, Ψ (Finsupp.single C c) = c • Finsupp.single (rep C) 1 := by
    intro C c
    simp [Ψ, Finsupp.smul_single]
  have hsub_mem : ∀ u : α →₀ ℤ, u - Ψ (Φ u) ∈ K := by
    intro u
    rw [← QuotientAddGroup.eq_zero_iff]
    change ((QuotientAddGroup.mk' K).comp (AddMonoidHom.id (α →₀ ℤ) - Ψ.comp Φ)) u = 0
    have hhom :
        (QuotientAddGroup.mk' K).comp (AddMonoidHom.id (α →₀ ℤ) - Ψ.comp Φ) = 0 := by
      refine Finsupp.addHom_ext fun a n ↦ ?_
      have h1 : Finsupp.single a n = n • Finsupp.single a (1 : ℤ) := by
        rw [Finsupp.smul_single, smul_eq_mul, mul_one]
      rw [h1, map_zsmul]
      change
        n • QuotientAddGroup.mk (Finsupp.single a (1 : ℤ) - Ψ (Φ (Finsupp.single a 1))) = 0
      rw [hΦ_single, hΨ_single, (QuotientAddGroup.eq_zero_iff _).mpr (hsgn_mem a), smul_zero]
    rw [hhom, AddMonoidHom.zero_apply]
  let T : Set (Q →₀ ℤ) :=
    Φ '' ((fun r ↦ Multiplicative.toAdd (FreeGroup.exponentSum r)) '' R)
  have hT_form : ∀ t ∈ T, t = 0 ∨
      ∃ C c, (c = 0 ∨ c = 1 ∨ c = -1 ∨ c = 2 ∨ c = -2) ∧ t = Finsupp.single C c := by
    rintro _ ⟨_, ⟨r, hr, rfl⟩, rfl⟩
    have hexp_of : ∀ x : α,
        Multiplicative.toAdd (FreeGroup.exponentSum (FreeGroup.of x)) = Finsupp.single x 1 :=
      FreeGroup.toAdd_exponentSum_of
    have hexp_inv : ∀ w : FreeGroup α,
        Multiplicative.toAdd (FreeGroup.exponentSum w⁻¹) =
          -Multiplicative.toAdd (FreeGroup.exponentSum w) := fun w ↦ by
      rw [map_inv, toAdd_inv]
    have hexp_mul : ∀ w₁ w₂ : FreeGroup α,
        Multiplicative.toAdd (FreeGroup.exponentSum (w₁ * w₂)) =
          Multiplicative.toAdd (FreeGroup.exponentSum w₁) +
            Multiplicative.toAdd (FreeGroup.exponentSum w₂) := fun w₁ w₂ ↦ by
      rw [map_mul, toAdd_mul]
    rcases FreeGroup.wordLength_le_two_cases (hR r hr) with
      rfl | ⟨a, rfl | rfl⟩ | ⟨a, b, rfl | rfl | ⟨_, rfl | rfl⟩⟩
    · left
      simp
    · right
      refine ⟨Quotient.mk s a, sgn a, ?_, ?_⟩
      · rcases hsgn_cases a with h | h <;> simp [h]
      · dsimp only; rw [hexp_of, hΦ_single]
    · right
      refine ⟨Quotient.mk s a, -sgn a, ?_, ?_⟩
      · rcases hsgn_cases a with h | h <;> simp [h]
      · dsimp only; rw [hexp_inv, hexp_of, map_neg, hΦ_single, Finsupp.single_neg]
    · right
      have hmemK : Finsupp.single a (1 : ℤ) + Finsupp.single b 1 ∈ K := by
        have hmem : Multiplicative.toAdd
            (FreeGroup.exponentSum (FreeGroup.of a * FreeGroup.of b)) ∈ K :=
          AddSubgroup.subset_closure ⟨_, hr, rfl⟩
        rwa [hexp_mul, hexp_of, hexp_of] at hmem
      have hq : Quotient.mk s a = Quotient.mk s b := Quotient.sound (Or.inr hmemK)
      refine ⟨Quotient.mk s a, sgn a + sgn b, ?_, ?_⟩
      · rcases hsgn_cases a with ha | ha <;> rcases hsgn_cases b with hb | hb <;>
          simp [ha, hb]
      · dsimp only
        rw [hexp_mul, hexp_of, hexp_of, map_add, hΦ_single, hΦ_single, hq, Finsupp.single_add]
    · right
      have hmemK : Finsupp.single a (1 : ℤ) + Finsupp.single b 1 ∈ K := by
        have hmem : Multiplicative.toAdd
            (FreeGroup.exponentSum ((FreeGroup.of a)⁻¹ * (FreeGroup.of b)⁻¹)) ∈ K :=
          AddSubgroup.subset_closure ⟨_, hr, rfl⟩
        rw [hexp_mul, hexp_inv, hexp_inv, hexp_of, hexp_of] at hmem
        have hneg := K.neg_mem hmem
        simpa [sub_eq_add_neg, add_comm] using hneg
      have hq : Quotient.mk s a = Quotient.mk s b := Quotient.sound (Or.inr hmemK)
      refine ⟨Quotient.mk s a, -(sgn a + sgn b), ?_, ?_⟩
      · rcases hsgn_cases a with ha | ha <;> rcases hsgn_cases b with hb | hb <;>
          simp [ha, hb]
      · dsimp only
        rw [hexp_mul, hexp_inv, hexp_inv, hexp_of, hexp_of, map_add, map_neg, map_neg,
          hΦ_single, hΦ_single, hq, ← neg_add, ← Finsupp.single_add, Finsupp.single_neg]
    · right
      have hmemK : Finsupp.single a (1 : ℤ) - Finsupp.single b 1 ∈ K := by
        have hmem : Multiplicative.toAdd
            (FreeGroup.exponentSum (FreeGroup.of a * (FreeGroup.of b)⁻¹)) ∈ K :=
          AddSubgroup.subset_closure ⟨_, hr, rfl⟩
        rwa [hexp_mul, hexp_inv, hexp_of, hexp_of, ← sub_eq_add_neg] at hmem
      have hq : Quotient.mk s a = Quotient.mk s b := Quotient.sound (Or.inl hmemK)
      refine ⟨Quotient.mk s a, sgn a - sgn b, ?_, ?_⟩
      · rcases hsgn_cases a with ha | ha <;> rcases hsgn_cases b with hb | hb <;>
          simp [ha, hb]
      · dsimp only
        rw [hexp_mul, hexp_inv, hexp_of, hexp_of, map_add, map_neg, hΦ_single, hΦ_single, hq,
          ← sub_eq_add_neg, Finsupp.single_sub]
    · right
      have hmemK : Finsupp.single a (1 : ℤ) - Finsupp.single b 1 ∈ K := by
        have hmem : Multiplicative.toAdd
            (FreeGroup.exponentSum ((FreeGroup.of a)⁻¹ * FreeGroup.of b)) ∈ K :=
          AddSubgroup.subset_closure ⟨_, hr, rfl⟩
        rw [hexp_mul, hexp_inv, hexp_of, hexp_of] at hmem
        have hneg := K.neg_mem hmem
        simpa [sub_eq_add_neg, add_comm] using hneg
      have hq : Quotient.mk s a = Quotient.mk s b := Quotient.sound (Or.inl hmemK)
      refine ⟨Quotient.mk s a, -sgn a + sgn b, ?_, ?_⟩
      · rcases hsgn_cases a with ha | ha <;> rcases hsgn_cases b with hb | hb <;>
          simp [ha, hb]
      · dsimp only
        rw [hexp_mul, hexp_inv, hexp_of, hexp_of, map_add, map_neg, hΦ_single, hΦ_single, hq,
          ← Finsupp.single_neg, ← Finsupp.single_add]
  have hKmap : K.map Φ = AddSubgroup.closure T := by
    rw [← AddMonoidHom.map_closure]
  have hΦv_mem : Φ v ∈ K.map Φ := by
    rw [hKmap]
    refine odd_nsmul_mem_closure_finsupp_single_le_two hT_form hp ?_
    rw [← hKmap, ← map_nsmul]
    exact AddSubgroup.mem_map_of_mem Φ hpv
  rcases AddSubgroup.mem_map.mp hΦv_mem with ⟨k, hk, hΦk⟩
  have hΨ_eq : Ψ (Φ v) = k - (k - Ψ (Φ k)) := by rw [hΦk]; abel
  have hΨ_mem : Ψ (Φ v) ∈ K := by
    rw [hΨ_eq]
    exact K.sub_mem hk (hsub_mem k)
  have hv_eq : v = (v - Ψ (Φ v)) + Ψ (Φ v) := by abel
  rw [hv_eq]
  exact K.add_mem (hsub_mem v) hΨ_mem

end PresentedGroup

/-! ### 4. Exact Evaluations and Lower/Upper Bounds -/

namespace Group

/-- Every subsingleton (trivial) group has presentation length `0`. -/
theorem presentationLength_subsingleton {G : Type*} [Group G] [Subsingleton G] :
    presentationLength G = 0 := by
  have hle : presentationLength G ≤
      (presentationLengthOfList ([] : List (FreeGroup (Fin 0))) : ℕ∞) := by
    refine presentationLength_le_of_mulEquiv [] ?_
    have hsub : Subsingleton (PresentedGroup (([] : List (FreeGroup (Fin 0))).toFinset :
        Set (FreeGroup (Fin 0)))) :=
      ⟨fun a b ↦ Quotient.inductionOn₂ a b fun x y ↦ congrArg _ (Subsingleton.elim x y)⟩
    exact
      { toFun := fun _ ↦ 1
        invFun := fun _ ↦ 1
        left_inv := fun _ ↦ Subsingleton.elim _ _
        right_inv := fun _ ↦ Subsingleton.elim _ _
        map_mul' := fun _ _ ↦ (mul_one 1).symm }
  rw [presentationLengthOfList_nil, Nat.cast_zero, nonpos_iff_eq_zero] at hle
  exact hle

/-- The infinite cyclic group `Multiplicative ℤ` has presentation length `0`. -/
theorem presentationLength_int : presentationLength (Multiplicative ℤ) = 0 := by
  have e : PresentedGroup (([] : List (FreeGroup (Fin 1))).toFinset :
      Set (FreeGroup (Fin 1))) ≃* Multiplicative ℤ := by
    rw [List.toFinset_nil, Finset.coe_empty]
    exact (PresentedGroup.emptyRelatorsEquiv (Fin 1)).trans FreeGroup.mulEquivIntOfUnique
  have hle := presentationLength_le_of_mulEquiv ([] : List (FreeGroup (Fin 1))) e
  rw [presentationLengthOfList_nil, Nat.cast_zero, nonpos_iff_eq_zero] at hle
  exact hle

/-- Every finitely generated free group `FreeGroup (Fin n)` has presentation length `0`. -/
theorem presentationLength_freeGroup_fin (n : ℕ) :
    presentationLength (FreeGroup (Fin n)) = 0 := by
  have e : PresentedGroup (([] : List (FreeGroup (Fin n))).toFinset :
      Set (FreeGroup (Fin n))) ≃* FreeGroup (Fin n) := by
    rw [List.toFinset_nil, Finset.coe_empty]
    exact PresentedGroup.emptyRelatorsEquiv (Fin n)
  have hle := presentationLength_le_of_mulEquiv ([] : List (FreeGroup (Fin n))) e
  rw [presentationLengthOfList_nil, Nat.cast_zero, nonpos_iff_eq_zero] at hle
  exact hle

private def presentedGroupZModEquiv (m : ℕ) :
    PresentedGroup ({FreeGroup.of (0 : Fin 1) ^ m} : Set (FreeGroup (Fin 1))) ≃*
      Multiplicative (ZMod m) := by
  let R : Set (FreeGroup (Fin 1)) := {FreeGroup.of (0 : Fin 1) ^ m}
  let fwd : PresentedGroup R →* Multiplicative (ZMod m) :=
    PresentedGroup.toGroup (f := fun _ ↦ Multiplicative.ofAdd (1 : ZMod m)) <| by
      rintro r rfl
      rw [map_pow, FreeGroup.lift_apply_of]
      change Multiplicative.ofAdd ((m : ℕ) • (1 : ZMod m)) = 1
      rw [nsmul_one, ZMod.natCast_self, ofAdd_zero]
  let zhom : ℤ →+ Additive (PresentedGroup R) :=
    zmultiplesHom (Additive (PresentedGroup R)) (Additive.ofMul (PresentedGroup.of (0 : Fin 1)))
  have hzm : zhom (m : ℤ) = 0 := by
    rw [zmultiplesHom_apply, natCast_zsmul]
    change Additive.ofMul (PresentedGroup.of (0 : Fin 1) ^ m) = 0
    have hpow : PresentedGroup.of (rels := R) (0 : Fin 1) ^ m = 1 := by
      rw [PresentedGroup.of, ← map_pow]
      exact PresentedGroup.one_of_mem (Set.mem_singleton _)
    rw [hpow, ofMul_one]
  let invAdd : ZMod m →+ Additive (PresentedGroup R) := ZMod.lift m ⟨zhom, hzm⟩
  let inv : Multiplicative (ZMod m) →* PresentedGroup R :=
    { toFun := fun x ↦ Additive.toMul (invAdd (Multiplicative.toAdd x))
      map_one' := by simp
      map_mul' := fun x y ↦ by simp [invAdd] }
  refine MonoidHom.toMulEquiv fwd inv ?_ ?_
  · refine PresentedGroup.ext fun i ↦ ?_
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    change inv (fwd (PresentedGroup.of 0)) = PresentedGroup.of 0
    have hfwd : fwd (PresentedGroup.of 0) = Multiplicative.ofAdd (1 : ZMod m) :=
      PresentedGroup.toGroup.of _
    rw [hfwd]
    change Additive.toMul (invAdd (1 : ZMod m)) = PresentedGroup.of 0
    have h1 : (1 : ZMod m) = ((1 : ℤ) : ZMod m) := Int.cast_one.symm
    rw [h1]
    dsimp only [invAdd]
    rw [ZMod.lift_coe]
    simp [zhom]
  · refine MonoidHom.ext fun x ↦ ?_
    obtain ⟨k, hk⟩ := ZMod.intCast_surjective (Multiplicative.toAdd x)
    have hx : x = Multiplicative.ofAdd ((k : ℤ) : ZMod m) := by
      rw [hk, ofAdd_toAdd]
    rw [hx]
    change fwd (Additive.toMul (invAdd (k : ZMod m))) = Multiplicative.ofAdd ((k : ℤ) : ZMod m)
    have hinv : Additive.toMul (invAdd (k : ZMod m)) =
        PresentedGroup.of (rels := R) 0 ^ k := by
      simp [invAdd, zhom]
    rw [hinv, map_zpow, PresentedGroup.toGroup.of]
    change Multiplicative.ofAdd (k • (1 : ZMod m)) = Multiplicative.ofAdd ((k : ℤ) : ZMod m)
    rw [zsmul_one]

/-- For every `m ≥ 2`, the cyclic group `Multiplicative (ZMod m)` satisfies the upper bound
`presentationLength (Multiplicative (ZMod m)) ≤ m - 2` via the presentation `⟨x | x^m⟩`. -/
theorem presentationLength_zmod_le {m : ℕ} (hm : 2 ≤ m) :
    presentationLength (Multiplicative (ZMod m)) ≤ m - 2 := by
  let R : List (FreeGroup (Fin 1)) := [FreeGroup.of (0 : Fin 1) ^ m]
  have heq : (R.toFinset : Set (FreeGroup (Fin 1))) = {FreeGroup.of (0 : Fin 1) ^ m} := by
    simp [R]
  have e : PresentedGroup (R.toFinset : Set (FreeGroup (Fin 1))) ≃* Multiplicative (ZMod m) := by
    rw [heq]
    exact presentedGroupZModEquiv m
  have hle := presentationLength_le_of_mulEquiv R e
  have hlen : presentationLengthOfList R + 2 = m := by
    simp [R, Nat.sub_add_cancel hm]
  rw [Nat.eq_sub_of_add_eq hlen] at hle
  exact hle

/-- The cyclic group of order `2` has presentation length `0`. -/
theorem presentationLength_zmod_two : presentationLength (Multiplicative (ZMod 2)) = 0 := by
  have hle := presentationLength_zmod_le (m := 2) (le_refl 2)
  simpa using hle

/-- Every odd cyclic group `Multiplicative (ZMod m)` with `m ≥ 3` has presentation length at
least `1`, since length-zero presentations have no odd torsion in their abelianization. -/
theorem presentationLength_zmod_of_odd_gt_one {m : ℕ} (hm_odd : Odd m) (hm3 : 3 ≤ m) :
    1 ≤ presentationLength (Multiplicative (ZMod m)) := by
  by_contra hlt
  rw [not_le] at hlt
  have h0 : presentationLength (Multiplicative (ZMod m)) = 0 :=
    Order.lt_one_iff.mp hlt
  have hne_top : presentationLength (Multiplicative (ZMod m)) ≠ ⊤ := by
    rw [h0]; exact ENat.zero_ne_top
  obtain ⟨n, R, ⟨e⟩, hlen⟩ := exists_presentation_of_presentationLength_ne_top hne_top
  rw [h0, Nat.cast_eq_zero, Group.presentationLengthOfList_eq_zero_iff] at hlen
  have hR_le2 : ∀ r ∈ (R.toFinset : Set (FreeGroup (Fin n))), FreeGroup.wordLength r ≤ 2 := by
    intro r hr
    exact hlen r (List.mem_toFinset.mp hr)
  let e_ab : Group.Abelianization (PresentedGroup (R.toFinset : Set (FreeGroup (Fin n)))) ≃*
      Multiplicative (ZMod m) :=
    e.abelianizationCongr.trans Group.Abelianization.equivOfComm.symm
  let x : Additive (Group.Abelianization (PresentedGroup (R.toFinset : Set (FreeGroup (Fin n))))) :=
    Additive.ofMul (e_ab.symm (Multiplicative.ofAdd (1 : ZMod m)))
  have hx_torsion : m • x = 0 := by
    have hm1 : m • (1 : ZMod m) = 0 := by rw [nsmul_one, ZMod.natCast_self]
    have hpow : (Multiplicative.ofAdd (1 : ZMod m)) ^ m = 1 := by
      change Multiplicative.ofAdd (m • (1 : ZMod m)) = 1
      rw [hm1, ofAdd_zero]
    change Additive.ofMul ((e_ab.symm (Multiplicative.ofAdd (1 : ZMod m))) ^ m) = 0
    rw [← map_pow, hpow, map_one, ofMul_one]
  have hx0 := PresentedGroup.eq_zero_of_nsmul_eq_zero_of_wordLength_le_two hR_le2 hm_odd hx_torsion
  have h10 : (1 : ZMod m) = 0 := by
    have hmul1 : e_ab.symm (Multiplicative.ofAdd (1 : ZMod m)) = 1 :=
      Additive.ofMul.injective (hx0.trans ofMul_one.symm)
    have hmul2 : Multiplicative.ofAdd (1 : ZMod m) = 1 :=
      e_ab.symm.injective (hmul1.trans (map_one _).symm)
    exact Multiplicative.ofAdd.injective (hmul2.trans ofAdd_zero.symm)
  have hfact : Fact (1 < m) := ⟨by omega⟩
  exact one_ne_zero h10

/-- The cyclic group of order `3` has presentation length exactly `1`. -/
theorem presentationLength_zmod_three : presentationLength (Multiplicative (ZMod 3)) = 1 := by
  have hle : presentationLength (Multiplicative (ZMod 3)) ≤ 1 := by
    have hle' := presentationLength_zmod_le (m := 3) (by omega)
    exact hle'.trans_eq (by rfl)
  have hge : 1 ≤ presentationLength (Multiplicative (ZMod 3)) :=
    presentationLength_zmod_of_odd_gt_one (by decide : Odd 3) (by omega)
  exact le_antisymm hle hge

end Group

end
