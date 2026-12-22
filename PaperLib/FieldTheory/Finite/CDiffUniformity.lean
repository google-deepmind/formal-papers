/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.FieldTheory.Finite.PermutationPolynomial

/-!
# Multiplicative $c$-Differential Uniformity over Rings and Finite Fields

This module develops multiplicative $c$-derivatives, $c$-Difference Distribution Table ($c$-DDT)
entries, $c$-differential uniformity, and perfect / almost perfect $c$-nonlinear
($\mathrm{P}c\mathrm{N}$ / $\mathrm{AP}c\mathrm{N}$) functions over rings and finite fields,
following P. Ellingsen, P. Felke, C. Riera, P. Stănică, and A. Tkachenko (2020). All results are
proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Multiplicative $c$-derivatives and $c$-DDT entries**: defines
   `FiniteField.cDerivative` (${}_c\Delta_F(x, a) = F(x + a) - c F(x)$), `FiniteField.cDDTEntry`,
   admissible pairs `FiniteField.cDDTAdmissible`, uniformity `FiniteField.cDifferentialUniformity`,
   and the predicates `FiniteField.IsPcN` and `FiniteField.IsAPcN`.
2. **Uniformity bounds and bijectivity characterizations**: establishes extremal characterizations
   of `FiniteField.cDifferentialUniformity` over nontrivial finite rings, proves that $F$ is
   $\mathrm{P}c\mathrm{N}$ iff every admissible $c$-derivative is injective (equivalently
   bijective), and identifies $\mathrm{P}0\mathrm{N}$ maps with bijections and permutation
   polynomials.
3. **Characteristic-$2$ parity obstruction and $\mathbb{F}_2$ examples**: shows that every
   $1$-DDT entry with $a \neq 0$ over a finite ring of characteristic $2$ is even via the
   fixed-point-free involution $x \mapsto x + a$, ruling out $\mathrm{P}1\mathrm{N}$ functions, and
   verifies that `id : ZMod 2 → ZMod 2` is $\mathrm{P}0\mathrm{N}$, $\mathrm{AP}1\mathrm{N}$, and
   not $\mathrm{P}1\mathrm{N}$.

## Main definitions

* `FiniteField.cDerivative`: multiplicative $c$-derivative `x ↦ F (x + a) - c * F x`.
* `FiniteField.cDDTEntry`: $c$-Difference Distribution Table entry counting solutions to
  `cDerivative F c a x = b`.
* `FiniteField.cDDTAdmissible`: set of admissible pairs `(a, b) ∈ R × R` satisfying
  `c = 1 → a ≠ 0`.
* `FiniteField.cDifferentialUniformity`: supremum of `cDDTEntry F c a b` over admissible pairs.
* `FiniteField.IsPcN`, `FiniteField.IsAPcN`: perfect $c$-nonlinear
  (`cDifferentialUniformity F c = 1`) and almost perfect $c$-nonlinear
  (`cDifferentialUniformity F c = 2`) predicates.

## Main results

* `FiniteField.cDerivative_zero_left`, `FiniteField.cDerivative_zero_shift`,
  `FiniteField.cDerivative_charTwo`, `FiniteField.cDDTEntry_eq_card_filter`: basic $c$-derivative
  identities and finite `Finset` cardinality formula.
* `FiniteField.cDDTEntry_le_cDifferentialUniformity`,
  `FiniteField.cDifferentialUniformity_le_iff`, `FiniteField.one_le_cDifferentialUniformity`,
  `FiniteField.cDifferentialUniformity_eq_iff`: extremal characterizations and lower bound.
* `FiniteField.isPcN_iff_injective_cDerivative`, `FiniteField.isPcN_iff_bijective_cDerivative`,
  `FiniteField.isPcN_zero_iff_bijective`, `FiniteField.isPermutation_iff_isPcN_zero`:
  $\mathrm{P}c\mathrm{N}$ bijectivity and $\mathrm{P}0\mathrm{N}$ permutation-polynomial
  equivalences.
* `FiniteField.even_cDDTEntry_one_charTwo`, `FiniteField.not_isPcN_one_charTwo`: characteristic-$2$
  $1$-DDT parity and non-existence of $\mathrm{P}1\mathrm{N}$ functions.
* `FiniteField.isPcN_zero_id_zmod_two`, `FiniteField.isAPcN_one_id_zmod_two`,
  `FiniteField.not_isPcN_one_id_zmod_two`: concrete $\mathbb{F}_2$ (`ZMod 2`) identities.

## References

* P. Ellingsen, P. Felke, C. Riera, P. Stănică, and A. Tkachenko, *$c$-differentials,
  multiplicative uniformity, and (almost) perfect $c$-nonlinearity*, IEEE Trans. Inf. Theory
  66(6) (2020), 5781--5789.
* [S. Lang, *Algebra*][serge_lang_algebra] (2002), 3rd ed., Graduate Texts in Mathematics,
  Springer New York, NY, Ch. V--VI, doi:10.1007/978-1-4613-0041-0, ISBN 978-0-387-95385-4.
* Kirpa Garg, Sartaj Ul Hasan, Pantelimon Stanica, *The differential properties of certain
  permutation polynomials over finite fields*, arXiv:2310.20205 (2023) (source licensed under CC
  BY 4.0).

## Tags

c-differential uniformity, c-derivative, PcN, APcN, finite field, permutation polynomial
-/

public section

open Finset
open scoped Polynomial

namespace FiniteField

/-! ### 1. Multiplicative $c$-Derivatives and $c$-DDT Entries -/

section CDiffUniformity

/-- The multiplicative $c$-derivative ${}_c\Delta_F(x, a) = F(x + a) - c F(x)$ of a function
$F : R \to R$ at shift $a \in R$ with multiplier $c \in R$. -/
@[expose] def cDerivative {R : Type*} [Ring R] (F : R → R) (c a x : R) : R :=
  F (x + a) - c * F x

/-- Definitional unfolding of `FiniteField.cDerivative`. -/
theorem cDerivative_def {R : Type*} [Ring R] (F : R → R) (c a x : R) :
    cDerivative F c a x = F (x + a) - c * F x :=
  rfl

/-- Evaluation formula for `FiniteField.cDerivative`. -/
@[simp, grind =]
theorem cDerivative_apply {R : Type*} [Ring R] (F : R → R) (c a x : R) :
    cDerivative F c a x = F (x + a) - c * F x :=
  rfl

/-- At $c = 0$, the multiplicative $c$-derivative reduces to the shift $F(x + a)$. -/
theorem cDerivative_zero_left {R : Type*} [Ring R] (F : R → R) (a x : R) :
    cDerivative F 0 a x = F (x + a) := by
  rw [cDerivative_apply, zero_mul, sub_zero]

/-- At shift $a = 0$, the multiplicative $c$-derivative reduces to $(1 - c) F(x)$. -/
theorem cDerivative_zero_shift {R : Type*} [Ring R] (F : R → R) (c x : R) :
    cDerivative F c 0 x = (1 - c) * F x := by
  rw [cDerivative_apply, add_zero, sub_mul, one_mul]

/-- In characteristic $2$, the $c$-derivative satisfies
${}_c\Delta_F(x, a) = F(x + a) + c F(x)$. -/
theorem cDerivative_charTwo {R : Type*} [Ring R] [CharP R 2] (F : R → R) (c a x : R) :
    cDerivative F c a x = F (x + a) + c * F x := by
  rw [cDerivative_apply, CharTwo.sub_eq_add]

/-- The $c$-Difference Distribution Table ($c$-DDT) entry ${}_c\Delta_F(a, b)$ of $F : R \to R$ at
$(a, b) \in R \times R$: the cardinality `Nat.card` of solutions $x \in R$ to
$F(x + a) - c F(x) = b$ (returning `0` if the solution set is infinite). -/
@[expose] noncomputable def cDDTEntry {R : Type*} [Ring R] (F : R → R) (c a b : R) : ℕ :=
  Nat.card {x : R // cDerivative F c a x = b}

/-- Definitional unfolding of `FiniteField.cDDTEntry`. -/
theorem cDDTEntry_def {R : Type*} [Ring R] (F : R → R) (c a b : R) :
    cDDTEntry F c a b = Nat.card {x : R // cDerivative F c a x = b} :=
  rfl

/-- Over a finite ring with decidable equality, `FiniteField.cDDTEntry` equals the filtered
`Finset` cardinality of solutions. -/
theorem cDDTEntry_eq_card_filter {R : Type*} [Ring R] [Fintype R] [DecidableEq R]
    (F : R → R) (c a b : R) :
    cDDTEntry F c a b = #(Finset.univ.filter fun x : R ↦ cDerivative F c a x = b) := by
  rw [cDDTEntry_def, Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- Admissible pairs $(a, b) \in R \times R$ in the definition of $c$-differential uniformity:
all pairs $(a, b)$ when $c \neq 1$, and pairs with $a \neq 0$ when $c = 1$. -/
@[expose] def cDDTAdmissible {R : Type*} [Zero R] [One R] (c : R) : Set (R × R) :=
  {p : R × R | c = 1 → p.1 ≠ 0}

/-- Definitional unfolding of `FiniteField.cDDTAdmissible`. -/
theorem cDDTAdmissible_def {R : Type*} [Zero R] [One R] (c : R) :
    cDDTAdmissible c = {p : R × R | c = 1 → p.1 ≠ 0} :=
  rfl

/-- Membership characterization for `FiniteField.cDDTAdmissible`. -/
@[simp, grind =]
theorem mem_cDDTAdmissible {R : Type*} [Zero R] [One R] {c : R} {p : R × R} :
    p ∈ cDDTAdmissible c ↔ (c = 1 → p.1 ≠ 0) :=
  Iff.rfl

/-- The $c$-differential uniformity ${}_c\Delta_F$ of $F : R \to R$ over a ring $R$:
`sSup` in `ℕ` of $\{{}_c\Delta_F(a, b) : a, b \in R \text{ and } (c = 1 \Rightarrow a \neq 0)\}$
(returning `0` when the image is empty or unbounded above, and agreeing with the maximum over
nontrivial finite rings). -/
@[expose] noncomputable def cDifferentialUniformity {R : Type*} [Ring R] (F : R → R) (c : R) : ℕ :=
  sSup ((fun p : R × R ↦ cDDTEntry F c p.1 p.2) '' cDDTAdmissible c)

/-- Definitional unfolding of `FiniteField.cDifferentialUniformity`. -/
theorem cDifferentialUniformity_def {R : Type*} [Ring R] (F : R → R) (c : R) :
    cDifferentialUniformity F c =
      sSup ((fun p : R × R ↦ cDDTEntry F c p.1 p.2) '' cDDTAdmissible c) :=
  rfl

/-- A function $F : R \to R$ over a ring $R$ is perfect $c$-nonlinear (P$c$N) if its
$c$-differential uniformity equals $1$. -/
@[expose] def IsPcN {R : Type*} [Ring R] (F : R → R) (c : R) : Prop :=
  cDifferentialUniformity F c = 1

/-- Definitional unfolding of `FiniteField.IsPcN`. -/
theorem isPcN_def {R : Type*} [Ring R] (F : R → R) (c : R) :
    IsPcN F c = (cDifferentialUniformity F c = 1) :=
  rfl

/-- Equivalence characterization of `FiniteField.IsPcN`. -/
@[simp, grind =]
theorem isPcN_iff {R : Type*} [Ring R] {F : R → R} {c : R} :
    IsPcN F c ↔ cDifferentialUniformity F c = 1 :=
  Iff.rfl

/-- A function $F : R \to R$ over a ring $R$ is almost perfect $c$-nonlinear (AP$c$N) if its
$c$-differential uniformity equals $2$. -/
@[expose] def IsAPcN {R : Type*} [Ring R] (F : R → R) (c : R) : Prop :=
  cDifferentialUniformity F c = 2

/-- Definitional unfolding of `FiniteField.IsAPcN`. -/
theorem isAPcN_def {R : Type*} [Ring R] (F : R → R) (c : R) :
    IsAPcN F c = (cDifferentialUniformity F c = 2) :=
  rfl

/-- Equivalence characterization of `FiniteField.IsAPcN`. -/
@[simp, grind =]
theorem isAPcN_iff {R : Type*} [Ring R] {F : R → R} {c : R} :
    IsAPcN F c ↔ cDifferentialUniformity F c = 2 :=
  Iff.rfl

/-! ### 2. Uniformity Bounds and Bijectivity Characterizations -/

private lemma bddAbove_cDDTAdmissible_image {R : Type*} [Ring R] [Finite R]
    (F : R → R) (c : R) :
    BddAbove ((fun p : R × R ↦ cDDTEntry F c p.1 p.2) '' cDDTAdmissible c) := by
  refine ⟨Nat.card R, ?_⟩
  rintro _ ⟨⟨a, b⟩, -, rfl⟩
  exact Nat.card_le_card_of_injective Subtype.val Subtype.val_injective

private lemma nonempty_cDDTAdmissible {R : Type*} [Ring R] [Nontrivial R] (c : R) :
    (cDDTAdmissible c).Nonempty := by
  by_cases hc : c = 1
  · obtain ⟨a, ha⟩ := exists_ne (0 : R)
    exact ⟨(a, 0), fun _ ↦ ha⟩
  · exact ⟨(0, 0), fun h ↦ False.elim (hc h)⟩

/-- Every admissible $c$-DDT entry is bounded above by the $c$-differential uniformity over a
finite ring. -/
theorem cDDTEntry_le_cDifferentialUniformity {R : Type*} [Ring R] [Finite R]
    (F : R → R) {c a b : R} (ha : c = 1 → a ≠ 0) :
    cDDTEntry F c a b ≤ cDifferentialUniformity F c :=
  le_csSup (bddAbove_cDDTAdmissible_image F c) ⟨(a, b), ha, rfl⟩

/-- Upper-bound characterization of $c$-differential uniformity over a nontrivial finite ring. -/
theorem cDifferentialUniformity_le_iff {R : Type*} [Ring R] [Finite R] [Nontrivial R]
    {F : R → R} {c : R} {k : ℕ} :
    cDifferentialUniformity F c ≤ k ↔ ∀ a b : R, (c = 1 → a ≠ 0) → cDDTEntry F c a b ≤ k := by
  have hne : ((fun p : R × R ↦ cDDTEntry F c p.1 p.2) '' cDDTAdmissible c).Nonempty :=
    (nonempty_cDDTAdmissible c).image _
  rw [cDifferentialUniformity_def, csSup_le_iff (bddAbove_cDDTAdmissible_image F c) hne]
  exact ⟨fun h a b hab ↦ h _ ⟨(a, b), hab, rfl⟩,
    fun h _ ⟨⟨a, b⟩, hab, heq⟩ ↦ heq ▸ h a b hab⟩

/-- Over a nontrivial finite ring $R$, every function has $c$-differential uniformity at least
$1$. -/
theorem one_le_cDifferentialUniformity {R : Type*} [Ring R] [Finite R] [Nontrivial R]
    (F : R → R) (c : R) : 1 ≤ cDifferentialUniformity F c := by
  rcases nonempty_cDDTAdmissible c with ⟨⟨a, _⟩, ha⟩
  have hpos : 0 < cDDTEntry F c a (cDerivative F c a 0) := by
    have : Nonempty {x : R // cDerivative F c a x = cDerivative F c a 0} := ⟨⟨0, rfl⟩⟩
    rw [cDDTEntry_def]
    exact Nat.card_pos
  exact le_trans hpos (cDDTEntry_le_cDifferentialUniformity F ha)

/-- Exact characterization of $c$-differential uniformity: ${}_c\Delta_F = k$ iff every admissible
$c$-DDT entry is at most $k$ and some admissible pair $(a, b)$ attains $k$. -/
theorem cDifferentialUniformity_eq_iff {R : Type*} [Ring R] [Finite R] [Nontrivial R]
    {F : R → R} {c : R} {k : ℕ} :
    cDifferentialUniformity F c = k ↔
      (∀ a b : R, (c = 1 → a ≠ 0) → cDDTEntry F c a b ≤ k) ∧
        ∃ a b : R, (c = 1 → a ≠ 0) ∧ cDDTEntry F c a b = k := by
  constructor
  · rintro rfl
    rcases Nat.sSup_mem ((nonempty_cDDTAdmissible c).image _) (bddAbove_cDDTAdmissible_image F c)
      with ⟨⟨a, b⟩, hab, heq⟩
    exact ⟨cDifferentialUniformity_le_iff.mp le_rfl, a, b, hab, heq⟩
  · rintro ⟨hle, a, b, hab, hge⟩
    exact le_antisymm (cDifferentialUniformity_le_iff.mpr hle)
      (hge ▸ cDDTEntry_le_cDifferentialUniformity F hab)

private lemma nat_card_le_one_iff_subsingleton {α : Type*} [Finite α] :
    Nat.card α ≤ 1 ↔ Subsingleton α := by
  let _ := Fintype.ofFinite α
  rw [Nat.card_eq_fintype_card, Fintype.card_le_one_iff_subsingleton]

/-- Over a nontrivial finite ring $R$, $F$ is P$c$N if and only if for every admissible shift $a$,
the $c$-derivative $x \mapsto F(x + a) - c F(x)$ is injective. -/
theorem isPcN_iff_injective_cDerivative {R : Type*} [Ring R] [Finite R] [Nontrivial R]
    {F : R → R} {c : R} :
    IsPcN F c ↔ ∀ a : R, (c = 1 → a ≠ 0) → Function.Injective (cDerivative F c a) := by
  rw [isPcN_iff]
  constructor
  · intro h1 a ha x₁ x₂ hx
    have hle : cDDTEntry F c a (cDerivative F c a x₁) ≤ 1 := by
      rw [← h1]
      exact cDDTEntry_le_cDifferentialUniformity F ha
    rw [cDDTEntry_def, nat_card_le_one_iff_subsingleton] at hle
    exact congrArg Subtype.val (@Subsingleton.elim _ hle ⟨x₁, rfl⟩ ⟨x₂, hx.symm⟩)
  · intro hinj
    refine le_antisymm ?_ (one_le_cDifferentialUniformity F c)
    rw [cDifferentialUniformity_le_iff]
    intro a b ha
    rw [cDDTEntry_def, nat_card_le_one_iff_subsingleton]
    exact ⟨fun ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩ ↦ Subtype.ext (hinj a ha (hx₁.trans hx₂.symm))⟩

/-- Over a nontrivial finite ring $R$, $F$ is P$c$N if and only if for every admissible shift $a$,
$x \mapsto F(x + a) - c F(x)$ is bijective. -/
theorem isPcN_iff_bijective_cDerivative {R : Type*} [Ring R] [Finite R] [Nontrivial R]
    {F : R → R} {c : R} :
    IsPcN F c ↔ ∀ a : R, (c = 1 → a ≠ 0) → Function.Bijective (cDerivative F c a) := by
  rw [isPcN_iff_injective_cDerivative]
  exact forall_congr' fun a ↦ imp_congr_right fun _ ↦ Finite.injective_iff_bijective

/-- At $c = 0$ over a nontrivial finite ring $R$, $F$ is P$0$N if and only if $F$ is bijective. -/
theorem isPcN_zero_iff_bijective {R : Type*} [Ring R] [Finite R] [Nontrivial R] {F : R → R} :
    IsPcN F 0 ↔ Function.Bijective F := by
  rw [isPcN_iff_bijective_cDerivative]
  constructor
  · intro h
    have heq : cDerivative F 0 0 = F :=
      funext fun x ↦ (cDerivative_zero_left F 0 x).trans (congrArg F (add_zero x))
    exact heq ▸ h 0 (fun h01 ↦ False.elim (zero_ne_one h01))
  · intro hF a _
    have hcomp : cDerivative F 0 a = F ∘ (fun x : R ↦ x + a) :=
      funext fun x ↦ cDerivative_zero_left F a x
    exact hcomp ▸ hF.comp (Equiv.addRight a).bijective

/-- A polynomial $P \in R[X]$ over a nontrivial finite commutative ring $R$ is a permutation
polynomial if and only if its evaluation map is P$0$N. -/
theorem isPermutation_iff_isPcN_zero {R : Type*} [CommRing R] [Finite R] [Nontrivial R]
    {P : R[X]} :
    P.IsPermutation ↔ IsPcN (fun x : R ↦ P.eval x) 0 := by
  rw [Polynomial.isPermutation_iff, isPcN_zero_iff_bijective]

/-! ### 3. Characteristic-$2$ Parity Obstruction and Concrete Witnesses -/

private lemma finset_even_card_of_fixed_point_free_invol {α : Type*}
    (S : Finset α) (f : α → α) (hf_invol : ∀ x ∈ S, f (f x) = x)
    (hf_mem : ∀ x ∈ S, f x ∈ S) (hf_ne : ∀ x ∈ S, f x ≠ x) :
    Even #S := by
  classical
  induction hn : #S using Nat.strong_induction_on generalizing S with
  | _ n ih =>
    rcases S.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · rw [Finset.card_empty] at hn
      exact hn ▸ Even.zero
    · let y := f x
      have hy : y ∈ S := hf_mem x hx
      have hyx : y ≠ x := hf_ne x hx
      let S' := (S.erase x).erase y
      have hcard_S' : #S' + 2 = n := by
        have h1 : #(S.erase x) + 1 = #S := Finset.card_erase_add_one hx
        have h2 : #S' + 1 = #(S.erase x) :=
          Finset.card_erase_add_one (Finset.mem_erase.mpr ⟨hyx, hy⟩)
        omega
      have hS'_sub : ∀ z ∈ S', z ∈ S := fun z hz ↦
        Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hz)
      have hS'_mem : ∀ z ∈ S', f z ∈ S' := fun z hz ↦ by
        rw [Finset.mem_erase, Finset.mem_erase] at hz ⊢
        refine ⟨fun hfz_y ↦ hz.2.1 ?_, fun hfz_x ↦ hz.1 ?_, hf_mem z hz.2.2⟩
        · rw [← hf_invol z hz.2.2, hfz_y, hf_invol x hx]
        · rw [← hf_invol z hz.2.2, hfz_x]
      have heven' : Even #S' := ih #S' (by omega) S'
        (fun z hz ↦ hf_invol z (hS'_sub z hz)) hS'_mem (fun z hz ↦ hf_ne z (hS'_sub z hz)) rfl
      exact hcard_S' ▸ heven'.add even_two

/-- Over a finite ring of characteristic $2$, every $1$-DDT entry ${}_1\Delta_F(a, b)$ with
$a \neq 0$ is even because solutions pair freely under $x \mapsto x + a$. -/
theorem even_cDDTEntry_one_charTwo {R : Type*} [Ring R] [CharP R 2] [Finite R]
    (F : R → R) {a : R} (ha : a ≠ 0) (b : R) :
    Even (cDDTEntry F 1 a b) := by
  classical
  let _ := Fintype.ofFinite R
  rw [cDDTEntry_eq_card_filter]
  refine finset_even_card_of_fixed_point_free_invol
    (Finset.univ.filter fun x : R ↦ cDerivative F 1 a x = b) (fun x ↦ x + a) ?_ ?_ ?_
  · exact fun x _ ↦ by rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
  · intro x hx
    rw [Finset.mem_filter] at hx ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    have hxa : x + a + a = x := by rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
    rw [cDerivative_charTwo, one_mul, hxa, add_comm (F x), ← one_mul (F x), ← cDerivative_charTwo]
    exact hx.2
  · exact fun x _ h ↦ ha (left_eq_add.mp h.symm)

/-- Over any nontrivial finite ring of characteristic $2$, no function is P$1$N
(${}_1\Delta_F \neq 1$). -/
theorem not_isPcN_one_charTwo {R : Type*} [Ring R] [CharP R 2] [Finite R] [Nontrivial R]
    (F : R → R) :
    ¬ IsPcN F 1 := by
  intro hpcn
  rw [isPcN_iff, cDifferentialUniformity_eq_iff] at hpcn
  rcases hpcn.2 with ⟨a, b, ha1, hab⟩
  have heven := even_cDDTEntry_one_charTwo F (ha1 rfl) b
  rw [hab] at heven
  exact Nat.not_even_one heven

/-- Concrete positive witness over $\mathbb{F}_2$: the identity map on `ZMod 2` is P$0$N. -/
theorem isPcN_zero_id_zmod_two : IsPcN (id : ZMod 2 → ZMod 2) 0 :=
  isPcN_zero_iff_bijective.mpr Function.bijective_id

/-- Concrete AP$1$N witness over $\mathbb{F}_2$: the identity map on `ZMod 2` is almost perfect
$1$-nonlinear (${}_1\Delta_{\mathrm{id}} = 2$). -/
theorem isAPcN_one_id_zmod_two : IsAPcN (id : ZMod 2 → ZMod 2) 1 := by
  rw [isAPcN_iff, cDifferentialUniformity_eq_iff]
  refine ⟨fun a b _ ↦ ?_, 1, 1, fun _ ↦ one_ne_zero, ?_⟩
  · rw [cDDTEntry_def]
    exact (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective).trans
      (Nat.card_zmod 2).le
  · rw [cDDTEntry_def,
      Nat.card_congr (Equiv.subtypeUnivEquiv fun x : ZMod 2 ↦ by simp [cDerivative_apply]),
      Nat.card_zmod 2]

/-- Concrete negative witness over $\mathbb{F}_2$: the identity map on `ZMod 2` is not P$1$N. -/
theorem not_isPcN_one_id_zmod_two : ¬ IsPcN (id : ZMod 2 → ZMod 2) 1 :=
  not_isPcN_one_charTwo (id : ZMod 2 → ZMod 2)

end CDiffUniformity

end FiniteField
