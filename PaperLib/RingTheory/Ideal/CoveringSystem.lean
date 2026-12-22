/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Field.IsField
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.RingTheory.Ideal.Quotient.Defs
public import Mathlib.RingTheory.Ideal.Span

/-!
# Ideal-Theoretic Covering Systems and the Erdős–Selfridge Odd Covering Conjecture

This module develops coset covering systems (`Ideal.IsCoveringSystem`) and strict coset covering
systems (`Ideal.IsStrictCoveringSystem`) of a commutative ring `R` by additive cosets `aᵢ + Iᵢ` of
proper nonzero ideals `Iᵢ : Ideal R` indexed by an arbitrary (not necessarily finite) type `ι`,
together with quotient characterizations, universe-polymorphic index equivalences, ring-theoretic
obstructions over subsingleton rings and fields, index nontriviality and finite minimum-cardinality
bounds, concrete covering witnesses over `ℤ`, and the existential formulation of the open
Erdős–Selfridge odd covering problem (`Ideal.ErdosSelfridgeOddCoveringConjecture`).

## Main definitions

- `Ideal.IsCoveringSystem`: predicate asserting that `(residues : ι → R)` and
  `(moduli : ι → Ideal R)` (for an arbitrary index type `ι`) cover `R` by cosets
  `residues i +ᵥ (moduli i : Set R)` of nonzero proper ideals (`moduli i ≠ ⊥`, `moduli i ≠ ⊤`).
- `Ideal.IsStrictCoveringSystem`: predicate asserting that `(residues, moduli)` is an
  `Ideal.IsCoveringSystem` with `Function.Injective moduli`.
- `Ideal.parityResidues`, `Ideal.parityModuli`: the non-strict two-coset parity covering system
  `{0 + (2), 1 + (2)}` of `ℤ`.
- `Ideal.erdosTwelveResidues`, `Ideal.erdosTwelveModuli`: Erdős's period-12 strict covering
  system `{0 + (2), 0 + (3), 1 + (4), 5 + (6), 7 + (12)}` of `ℤ`.
- `Ideal.ErdosSelfridgeOddCoveringConjecture`: the existential (affirmative) form of the open
  Erdős–Selfridge odd covering problem (Erdős Problem #7), asserting the existence of a finite
  strict ideal covering system of `ℤ` avoiding `(2)` (Selfridge conjectured its negation).

## Main results

- `Ideal.mem_vadd_ideal_iff`, `Ideal.mem_vadd_ideal_iff_quotient_mk_eq`: difference and quotient
  characterizations of ideal coset membership.
- `Ideal.IsCoveringSystem.comp_equiv`, `Ideal.IsStrictCoveringSystem.comp_equiv`,
  `Ideal.isCoveringSystem_comp_equiv_iff`, `Ideal.isStrictCoveringSystem_comp_equiv_iff`:
  invariance under index equivalences across arbitrary universes.
- `Ideal.IsCoveringSystem.nonempty_index`, `Ideal.IsCoveringSystem.nontrivial_index`,
  `Ideal.IsCoveringSystem.nontrivial_ring`, `Ideal.IsCoveringSystem.two_le_card`,
  `Ideal.not_isCoveringSystem_of_subsingleton`, `Ideal.not_isCoveringSystem_of_isField`:
  structural nonemptiness and nontriviality of the index type, ring nontriviality, finite
  cardinality lower bound `2 ≤ Fintype.card ι`, and impossibility over subsingleton rings and
  fields.
- `Ideal.isCoveringSystem_parity`, `Ideal.not_isStrictCoveringSystem_parity`,
  `Ideal.isStrictCoveringSystem_erdosTwelve`, `Ideal.not_odd_erdosTwelveModuli`: verification of
  the parity and Erdős period-12 ideal covering witnesses over `ℤ`.
- `Ideal.IsStrictCoveringSystem.erdosSelfridgeOddCoveringConjecture_of_odd`,
  `Ideal.ErdosSelfridgeOddCoveringConjecture.exists_two_le_card`: universe-polymorphic
  introduction and `2 ≤ k` cardinality consequence for `Ideal.ErdosSelfridgeOddCoveringConjecture`.

## References

- P. Erdős, *On integers of the form $2^k + p$ and some related problems*, Summa Brasil. Math.
  **2** (1950), 113–123.
- R. K. Guy, *Unsolved Problems in Number Theory*, 3rd ed., Problem Books in Mathematics,
  Springer, New York, 2004, `ISBN 978-1-4419-1928-1`, `doi:10.1007/978-0-387-26677-0` (§F13).
- B. Hough, *Solution of the minimum modulus problem for covering systems*, Ann. of Math. (2)
  **181** (2015), no. 1, 361–382, `doi:10.4007/annals.2015.181.1.6`.
- A. Schinzel, *Reducibility of polynomials and covering systems of congruences*, Acta Arith.
  **13** (1967), no. 1, 91–101, `doi:10.4064/aa-13-1-91-101`.
* Ibrahim Mian, Shayaan Siddique, *Kernel-Checked Exclusions for the Erdős-Selfridge Odd
  Covering Problem: Any Odd Covering of $\mathbb{Z}$ Has lcm Exceeding 10000*, arXiv:2607.25628
  (2026) (source licensed under CC BY 4.0).

## Tags

covering system, ideal covering system, strict covering system, odd covering conjecture,
Erdős–Selfridge conjecture
-/

public section

open scoped Pointwise

namespace Ideal

universe u v w

section DefinitionsAndCosets

variable {R : Type u} [CommRing R] {ι : Type v}

/-- Membership of `x : R` in the additive coset `a +ᵥ (I : Set R)` is equivalent to `x - a ∈ I`. -/
theorem mem_vadd_ideal_iff {a x : R} {I : Ideal R} :
    x ∈ a +ᵥ (I : Set R) ↔ x - a ∈ I := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    simpa only [vadd_eq_add, SetLike.mem_coe, add_sub_cancel_left] using hy
  · intro h
    exact ⟨x - a, h, by simp only [vadd_eq_add, add_sub_cancel]⟩

/-- Membership of `x : R` in `a +ᵥ (I : Set R)` holds iff `x` and `a` have equal images in `R ⧸ I`.
-/
theorem mem_vadd_ideal_iff_quotient_mk_eq {a x : R} {I : Ideal R} :
    x ∈ a +ᵥ (I : Set R) ↔ Ideal.Quotient.mk I x = Ideal.Quotient.mk I a := by
  rw [mem_vadd_ideal_iff, Ideal.Quotient.eq]

/-- A family of coset representatives `residues : ι → R` and ideals `moduli : ι → Ideal R`
(indexed by an arbitrary type `ι`, not necessarily finite) forms an ideal covering system of `R`
if every element of `R` lies in some coset `residues i +ᵥ (moduli i : Set R)` and every modulus
ideal is nonzero (`≠ ⊥`) and proper (`≠ ⊤`). -/
@[expose] def IsCoveringSystem (residues : ι → R) (moduli : ι → Ideal R) : Prop :=
  (∀ x : R, ∃ i : ι, x ∈ residues i +ᵥ (moduli i : Set R)) ∧
    (∀ i : ι, moduli i ≠ ⊥) ∧ ∀ i : ι, moduli i ≠ ⊤

/-- Definitional equality for `Ideal.IsCoveringSystem`. -/
lemma isCoveringSystem_def (residues : ι → R) (moduli : ι → Ideal R) :
    IsCoveringSystem residues moduli =
      ((∀ x : R, ∃ i : ι, x ∈ residues i +ᵥ (moduli i : Set R)) ∧
        (∀ i : ι, moduli i ≠ ⊥) ∧ ∀ i : ι, moduli i ≠ ⊤) := by
  rfl

/-- Unfolding characterization of `Ideal.IsCoveringSystem`. -/
theorem isCoveringSystem_iff {residues : ι → R} {moduli : ι → Ideal R} :
    IsCoveringSystem residues moduli ↔
      (∀ x : R, ∃ i : ι, x ∈ residues i +ᵥ (moduli i : Set R)) ∧
        (∀ i : ι, moduli i ≠ ⊥) ∧ ∀ i : ι, moduli i ≠ ⊤ := by
  rfl

/-- Extract the coset-covering property from `Ideal.IsCoveringSystem`. -/
theorem IsCoveringSystem.covers {residues : ι → R} {moduli : ι → Ideal R}
    (h : IsCoveringSystem residues moduli) (x : R) :
    ∃ i : ι, x ∈ residues i +ᵥ (moduli i : Set R) :=
  (isCoveringSystem_iff.mp h).1 x

/-- Every modulus ideal in an `Ideal.IsCoveringSystem` is nonzero (`≠ ⊥`). -/
theorem IsCoveringSystem.ne_bot {residues : ι → R} {moduli : ι → Ideal R}
    (h : IsCoveringSystem residues moduli) (i : ι) : moduli i ≠ ⊥ :=
  (isCoveringSystem_iff.mp h).2.1 i

/-- Every modulus ideal in an `Ideal.IsCoveringSystem` is proper (`≠ ⊤`). -/
theorem IsCoveringSystem.ne_top {residues : ι → R} {moduli : ι → Ideal R}
    (h : IsCoveringSystem residues moduli) (i : ι) : moduli i ≠ ⊤ :=
  (isCoveringSystem_iff.mp h).2.2 i

/-- Difference formulation of coverage: for every `x : R`, there exists `i : ι` with
`x - residues i ∈ moduli i`. -/
theorem IsCoveringSystem.exists_sub_mem {residues : ι → R} {moduli : ι → Ideal R}
    (h : IsCoveringSystem residues moduli) (x : R) :
    ∃ i : ι, x - residues i ∈ moduli i := by
  rcases h.covers x with ⟨i, hi⟩
  exact ⟨i, mem_vadd_ideal_iff.mp hi⟩

/-- A strict ideal covering system of `R` is an `Ideal.IsCoveringSystem` whose modulus-ideal map
`moduli : ι → Ideal R` is injective (all modulus ideals are pairwise distinct). -/
@[expose] def IsStrictCoveringSystem (residues : ι → R) (moduli : ι → Ideal R) : Prop :=
  IsCoveringSystem residues moduli ∧ Function.Injective moduli

/-- Definitional equality for `Ideal.IsStrictCoveringSystem`. -/
lemma isStrictCoveringSystem_def (residues : ι → R) (moduli : ι → Ideal R) :
    IsStrictCoveringSystem residues moduli =
      (IsCoveringSystem residues moduli ∧ Function.Injective moduli) := by
  rfl

/-- Unfolding characterization of `Ideal.IsStrictCoveringSystem`. -/
theorem isStrictCoveringSystem_iff {residues : ι → R} {moduli : ι → Ideal R} :
    IsStrictCoveringSystem residues moduli ↔
      IsCoveringSystem residues moduli ∧ Function.Injective moduli := by
  rfl

/-- Every `Ideal.IsStrictCoveringSystem` is an `Ideal.IsCoveringSystem`. -/
theorem IsStrictCoveringSystem.isCoveringSystem {residues : ι → R} {moduli : ι → Ideal R}
    (h : IsStrictCoveringSystem residues moduli) : IsCoveringSystem residues moduli :=
  (isStrictCoveringSystem_iff.mp h).1

/-- Distinctness of the modulus ideals in an `Ideal.IsStrictCoveringSystem`. -/
theorem IsStrictCoveringSystem.injective {residues : ι → R} {moduli : ι → Ideal R}
    (h : IsStrictCoveringSystem residues moduli) : Function.Injective moduli :=
  (isStrictCoveringSystem_iff.mp h).2

end DefinitionsAndCosets

section ReindexAndObstructions

variable {R : Type u} [CommRing R] {ι : Type v} {ι' : Type w}

/-- Reindexing an `Ideal.IsCoveringSystem` along an equivalence `e : ι' ≃ ι`. -/
theorem IsCoveringSystem.comp_equiv {residues : ι → R} {moduli : ι → Ideal R}
    (h : IsCoveringSystem residues moduli) (e : ι' ≃ ι) :
    IsCoveringSystem (residues ∘ e) (moduli ∘ e) := by
  rw [isCoveringSystem_iff]
  refine ⟨fun x ↦ ?_, fun j ↦ h.ne_bot (e j), fun j ↦ h.ne_top (e j)⟩
  rcases h.covers x with ⟨i, hi⟩
  exact ⟨e.symm i, by simpa only [Function.comp_apply, Equiv.apply_symm_apply] using hi⟩

/-- Equivalence invariance of `Ideal.IsCoveringSystem`. -/
theorem isCoveringSystem_comp_equiv_iff {residues : ι → R} {moduli : ι → Ideal R} (e : ι' ≃ ι) :
    IsCoveringSystem (residues ∘ e) (moduli ∘ e) ↔ IsCoveringSystem residues moduli := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.comp_equiv e⟩
  simpa only [Function.comp_assoc, e.self_comp_symm, Function.comp_id] using h.comp_equiv e.symm

/-- Reindexing an `Ideal.IsStrictCoveringSystem` along an equivalence `e : ι' ≃ ι`. -/
theorem IsStrictCoveringSystem.comp_equiv {residues : ι → R} {moduli : ι → Ideal R}
    (h : IsStrictCoveringSystem residues moduli) (e : ι' ≃ ι) :
    IsStrictCoveringSystem (residues ∘ e) (moduli ∘ e) :=
  isStrictCoveringSystem_iff.mpr ⟨h.isCoveringSystem.comp_equiv e, h.injective.comp e.injective⟩

/-- Equivalence invariance of `Ideal.IsStrictCoveringSystem`. -/
theorem isStrictCoveringSystem_comp_equiv_iff {residues : ι → R} {moduli : ι → Ideal R}
    (e : ι' ≃ ι) :
    IsStrictCoveringSystem (residues ∘ e) (moduli ∘ e) ↔
      IsStrictCoveringSystem residues moduli := by
  simp only [isStrictCoveringSystem_iff, isCoveringSystem_comp_equiv_iff]
  exact and_congr_right' (e.injective_comp moduli)

/-- Every `Ideal.IsCoveringSystem` has a nonempty index type, since `0 : R` is covered. -/
theorem IsCoveringSystem.nonempty_index {residues : ι → R} {moduli : ι → Ideal R}
    (h : IsCoveringSystem residues moduli) : Nonempty ι := by
  rcases h.covers 0 with ⟨i, _⟩
  exact ⟨i⟩

/-- Any commutative ring admitting an `Ideal.IsCoveringSystem` is nontrivial. -/
theorem IsCoveringSystem.nontrivial_ring {residues : ι → R} {moduli : ι → Ideal R}
    (h : IsCoveringSystem residues moduli) : Nontrivial R := by
  rcases h.nonempty_index with ⟨i⟩
  by_contra hnt
  rw [not_nontrivial_iff_subsingleton] at hnt
  exact h.ne_top i (Subsingleton.elim (moduli i) ⊤)

/-- Every `Ideal.IsCoveringSystem` has a nontrivial index type, because a single coset of a proper
ideal cannot contain both `residues i` and `residues i + 1`. -/
theorem IsCoveringSystem.nontrivial_index {residues : ι → R} {moduli : ι → Ideal R}
    (h : IsCoveringSystem residues moduli) : Nontrivial ι := by
  rcases h.nonempty_index with ⟨i₀⟩
  by_contra hnt
  rw [not_nontrivial_iff_subsingleton] at hnt
  rcases h.exists_sub_mem (residues i₀ + 1) with ⟨j, hj⟩
  have hij : j = i₀ := Subsingleton.elim j i₀
  subst hij
  have hone : (1 : R) ∈ moduli j := by simpa only [add_sub_cancel_left] using hj
  exact h.ne_top j ((Ideal.eq_top_iff_one (moduli j)).mpr hone)

/-- Every finite `Ideal.IsCoveringSystem` uses at least two cosets (`2 ≤ Fintype.card ι`), as a
consequence of `Ideal.IsCoveringSystem.nontrivial_index`. -/
theorem IsCoveringSystem.two_le_card [Fintype ι] {residues : ι → R} {moduli : ι → Ideal R}
    (h : IsCoveringSystem residues moduli) : 2 ≤ Fintype.card ι := by
  have : Nontrivial ι := h.nontrivial_index
  by_contra hlt
  exact not_subsingleton ι (Fintype.card_le_one_iff_subsingleton.mp (by omega))

/-- Subsingleton rings admit no `Ideal.IsCoveringSystem`. -/
theorem not_isCoveringSystem_of_subsingleton [Subsingleton R] (residues : ι → R)
    (moduli : ι → Ideal R) : ¬ IsCoveringSystem residues moduli := by
  intro h
  have : Nontrivial R := h.nontrivial_ring
  exact not_subsingleton R ‹Subsingleton R›

/-- Fields admit no `Ideal.IsCoveringSystem`, since every nonzero ideal of a field contains `1`. -/
theorem not_isCoveringSystem_of_isField (hF : IsField R) (residues : ι → R)
    (moduli : ι → Ideal R) : ¬ IsCoveringSystem residues moduli := by
  intro h
  rcases h.nonempty_index with ⟨i⟩
  rcases Submodule.exists_mem_ne_zero_of_ne_bot (h.ne_bot i) with ⟨x, hxI, hx0⟩
  rcases hF.mul_inv_cancel hx0 with ⟨y, hxy⟩
  have hone : (1 : R) ∈ moduli i := hxy ▸ (moduli i).mul_mem_right y hxI
  exact h.ne_top i ((Ideal.eq_top_iff_one (moduli i)).mpr hone)

end ReindexAndObstructions

section IntegerWitnessesAndConjecture

private lemma int_span_natCast_ne_bot {n : ℕ} (hn : 0 < n) :
    Ideal.span {(n : ℤ)} ≠ (⊥ : Ideal ℤ) := by
  intro h
  have hmem : (n : ℤ) ∈ (⊥ : Ideal ℤ) := h ▸ Ideal.subset_span (Set.mem_singleton (n : ℤ))
  rw [Ideal.mem_bot] at hmem
  omega

private lemma int_span_natCast_ne_top {n : ℕ} (hn : 1 < n) :
    Ideal.span {(n : ℤ)} ≠ (⊤ : Ideal ℤ) := by
  intro h
  have hmem : (1 : ℤ) ∈ Ideal.span {(n : ℤ)} := h.symm ▸ Submodule.mem_top
  rw [Ideal.mem_span_singleton] at hmem
  have hdvd : n ∣ 1 := Int.natCast_dvd_natCast.mp hmem
  have hle := Nat.le_of_dvd Nat.one_pos hdvd
  omega

private lemma int_span_natCast_inj {m n : ℕ}
    (h : (Ideal.span {(m : ℤ)} : Ideal ℤ) = Ideal.span {(n : ℤ)}) : m = n := by
  have hm : (m : ℤ) ∈ Ideal.span {(n : ℤ)} := h ▸ Ideal.subset_span (Set.mem_singleton (m : ℤ))
  have hn : (n : ℤ) ∈ Ideal.span {(m : ℤ)} := h.symm ▸ Ideal.subset_span (Set.mem_singleton (n : ℤ))
  rw [Ideal.mem_span_singleton] at hm hn
  exact Nat.dvd_antisymm (Int.natCast_dvd_natCast.mp hn) (Int.natCast_dvd_natCast.mp hm)

/-- Residues `![0, 1]` of the parity ideal covering system of `ℤ`. -/
@[expose] def parityResidues : Fin 2 → ℤ := ![0, 1]

/-- Moduli `fun _ ↦ Ideal.span {2}` of the parity ideal covering system of `ℤ`. -/
@[expose] def parityModuli : Fin 2 → Ideal ℤ := fun _ ↦ Ideal.span {(2 : ℤ)}

/-- The parity cosets `{0 + (2), 1 + (2)}` form an `Ideal.IsCoveringSystem` of `ℤ`. -/
theorem isCoveringSystem_parity : IsCoveringSystem parityResidues parityModuli := by
  rw [isCoveringSystem_iff]
  refine ⟨fun x ↦ ?_, fun _ ↦ int_span_natCast_ne_bot (by decide),
    fun _ ↦ int_span_natCast_ne_top (by decide)⟩
  rcases Int.emod_two_eq_zero_or_one x with h0 | h1
  · refine ⟨0, mem_vadd_ideal_iff.mpr ?_⟩
    rw [parityModuli, Ideal.mem_span_singleton]
    exact ⟨x / 2, by simp only [parityResidues, Matrix.cons_val_zero]; omega⟩
  · refine ⟨1, mem_vadd_ideal_iff.mpr ?_⟩
    rw [parityModuli, Ideal.mem_span_singleton]
    exact ⟨(x - 1) / 2, by
      simp only [parityResidues, Matrix.cons_val_one, Matrix.cons_val_zero]
      omega⟩

/-- The parity covering system is not strict: both indices share the ideal `(2)`. -/
theorem not_isStrictCoveringSystem_parity :
    ¬ IsStrictCoveringSystem parityResidues parityModuli := by
  intro h
  exact Fin.zero_ne_one (h.injective rfl)

/-- Residues `![0, 0, 1, 5, 7]` of Erdős's classic period-12 strict covering system of `ℤ`. -/
@[expose] def erdosTwelveResidues : Fin 5 → ℤ := ![0, 0, 1, 5, 7]

private def erdosTwelveModuliNat : Fin 5 → ℕ := ![2, 3, 4, 6, 12]

/-- Modulus ideals `(2), (3), (4), (6), (12)` of Erdős's classic period-12 strict covering system
of `ℤ`. -/
@[expose] def erdosTwelveModuli : Fin 5 → Ideal ℤ :=
  fun i ↦ Ideal.span {((![2, 3, 4, 6, 12] : Fin 5 → ℕ) i : ℤ)}

private lemma erdosTwelve_covers_range :
    ∀ r ∈ Finset.range 12,
      ∃ i : Fin 5, (erdosTwelveModuliNat i : ℤ) ∣ ((r : ℤ) - erdosTwelveResidues i) := by
  decide

private lemma erdosTwelve_covers (x : ℤ) :
    ∃ i : Fin 5, (erdosTwelveModuliNat i : ℤ) ∣ (x - erdosTwelveResidues i) := by
  let r : ℕ := (x % 12).toNat
  have hr_nonneg : 0 ≤ x % 12 := Int.emod_nonneg x (by decide)
  have hr_cast : (r : ℤ) = x % 12 := Int.toNat_of_nonneg hr_nonneg
  have hr_lt : r < 12 := (Int.toNat_lt hr_nonneg).mpr (Int.emod_lt_of_pos x (by decide))
  rcases erdosTwelve_covers_range r (Finset.mem_range.mpr hr_lt) with ⟨i, hi⟩
  have hxr : (12 : ℤ) ∣ (x - (r : ℤ)) := by
    rw [hr_cast]
    refine ⟨x / 12, ?_⟩
    have := Int.mul_ediv_add_emod x 12
    omega
  have hdvd12 : (erdosTwelveModuliNat i : ℤ) ∣ 12 := by fin_cases i <;> decide
  have h1 : (erdosTwelveModuliNat i : ℤ) ∣ (x - (r : ℤ)) := dvd_trans hdvd12 hxr
  exact ⟨i, by simpa only [sub_add_sub_cancel] using Int.dvd_add h1 hi⟩

/-- Erdős's classic period-12 family `{0 + (2), 0 + (3), 1 + (4), 5 + (6), 7 + (12)}` is an
`Ideal.IsStrictCoveringSystem` of `ℤ`. -/
theorem isStrictCoveringSystem_erdosTwelve :
    IsStrictCoveringSystem erdosTwelveResidues erdosTwelveModuli := by
  rw [isStrictCoveringSystem_iff, isCoveringSystem_iff]
  refine ⟨⟨fun x ↦ ?_, fun i ↦ int_span_natCast_ne_bot (by fin_cases i <;> decide),
    fun i ↦ int_span_natCast_ne_top (by fin_cases i <;> decide)⟩, ?_⟩
  · rcases erdosTwelve_covers x with ⟨i, hi⟩
    exact ⟨i, mem_vadd_ideal_iff.mpr (Ideal.mem_span_singleton.mpr hi)⟩
  · intro i j hij
    have heq := int_span_natCast_inj hij
    fin_cases i <;> fin_cases j <;> first | rfl | exact absurd heq (by decide)

/-- Erdős's period-12 strict covering system uses even modulus ideals (`erdosTwelveModuli 0 = (2)`).
-/
theorem not_odd_erdosTwelveModuli :
    ¬ ∀ i : Fin 5, ¬ erdosTwelveModuli i ≤ Ideal.span {(2 : ℤ)} := by
  intro h
  exact h 0 le_rfl

/-- The open **Erdős–Selfridge odd covering conjecture** (Erdős Problem #7; see P. Erdős (1950),
*Summa Brasil. Math.* 2, 113–123, and R. K. Guy (2004), *Unsolved Problems in Number Theory*,
3rd ed., §F13): there exists a finite strict ideal covering system of `ℤ` whose modulus ideals all
avoid the prime ideal `(2)` (equivalently, a finite covering of `ℤ` by congruence classes with
pairwise distinct odd moduli strictly greater than `1`). -/
@[expose] def ErdosSelfridgeOddCoveringConjecture : Prop :=
  ∃ (k : ℕ) (residues : Fin k → ℤ) (moduli : Fin k → Ideal ℤ),
    IsStrictCoveringSystem residues moduli ∧ ∀ i : Fin k, ¬ moduli i ≤ Ideal.span {(2 : ℤ)}

/-- Definitional equality for `Ideal.ErdosSelfridgeOddCoveringConjecture`. -/
lemma erdosSelfridgeOddCoveringConjecture_def :
    ErdosSelfridgeOddCoveringConjecture =
      ∃ (k : ℕ) (residues : Fin k → ℤ) (moduli : Fin k → Ideal ℤ),
        IsStrictCoveringSystem residues moduli ∧
          ∀ i : Fin k, ¬ moduli i ≤ Ideal.span {(2 : ℤ)} := by
  rfl

/-- Unfolding characterization of `Ideal.ErdosSelfridgeOddCoveringConjecture`. -/
@[simp, grind =]
theorem erdosSelfridgeOddCoveringConjecture_iff :
    ErdosSelfridgeOddCoveringConjecture ↔
      ∃ (k : ℕ) (residues : Fin k → ℤ) (moduli : Fin k → Ideal ℤ),
        IsStrictCoveringSystem residues moduli ∧
          ∀ i : Fin k, ¬ moduli i ≤ Ideal.span {(2 : ℤ)} := by
  rfl

/-- Universe-polymorphic introduction rule for `Ideal.ErdosSelfridgeOddCoveringConjecture`: an odd
`IsStrictCoveringSystem` indexed by any finite type `ι` in universe `v` reindexes onto `Fin k`. -/
theorem IsStrictCoveringSystem.erdosSelfridgeOddCoveringConjecture_of_odd
    {ι : Type v} [Finite ι] {residues : ι → ℤ} {moduli : ι → Ideal ℤ}
    (hC : IsStrictCoveringSystem residues moduli)
    (hodd : ∀ i : ι, ¬ moduli i ≤ Ideal.span {(2 : ℤ)}) :
    ErdosSelfridgeOddCoveringConjecture := by
  classical
  cases nonempty_fintype ι
  let e := (Fintype.equivFin ι).symm
  exact ⟨Fintype.card ι, residues ∘ e, moduli ∘ e, hC.comp_equiv e, fun j ↦ hodd (e j)⟩

/-- Conditional structural consequence under standard Lean axioms: if
`Ideal.ErdosSelfridgeOddCoveringConjecture` holds, there exists an odd strict ideal covering system
of `ℤ` using `k ≥ 2` distinct proper nonzero ideals avoiding `(2)`. -/
theorem ErdosSelfridgeOddCoveringConjecture.exists_two_le_card
    (h : ErdosSelfridgeOddCoveringConjecture) :
    ∃ (k : ℕ) (residues : Fin k → ℤ) (moduli : Fin k → Ideal ℤ),
      2 ≤ k ∧ IsStrictCoveringSystem residues moduli ∧
        ∀ i : Fin k, ¬ moduli i ≤ Ideal.span {(2 : ℤ)} := by
  rcases erdosSelfridgeOddCoveringConjecture_iff.mp h with ⟨k, residues, moduli, hC, hodd⟩
  have hk : 2 ≤ k := by simpa only [Fintype.card_fin] using hC.isCoveringSystem.two_le_card
  exact ⟨k, residues, moduli, hk, hC, hodd⟩

end IntegerWitnessesAndConjecture

end Ideal
