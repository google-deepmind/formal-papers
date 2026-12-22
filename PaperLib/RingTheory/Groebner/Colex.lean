module

public import PaperLib.RingTheory.Noetherian.Equivariant
public import PaperLib.RingTheory.Groebner.InitialIdealDim
public import PaperLib.RingTheory.Groebner.MatrixOrder.Basic
public import Mathlib.Data.Fin.Tuple.Sort
public import TauCeti.Algebra.MvPolynomial.Equiv
public import TauCeti.Data.Finsupp.Fin

import Mathlib.Data.Finsupp.WellFounded
import TauCeti.RingTheory.MvPolynomial.Groebner.NormalForm

/-!
# Ascending Lexicographic (Colex) Monomial Orders and Initial-Ideal Incomparability

This module builds on the canonical colexicographic monomial order `PaperLib.MonomialOrder.colex`
(from `PaperLib.RingTheory.Noetherian.Equivariant`) to develop its last-variable polynomial degree
decomposition, variable-permutation realization of any finite monomial order on single variables,
and the incomparability theorem for monomial initial ideals over arbitrary fields:

1. **Colexicographic order API on `Fin (n + 1)`**: order-preserving domain embeddings preserve
   `PaperLib.MonomialOrder.colex` (`colex_mapDomain_le_iff`, `colex_castSucc_le_iff`), and
   `colex.degree` of a nonzero polynomial decomposed in `X (Fin.last n)` equals the `colex`-degree
   of its leading polynomial coefficient plus `d • e_{last}` (`colex_degree_finLast_sum`,
   `colex_degree_finSuccEquivLast`).
2. **Permutation realization and linear-difference leading terms**: every
   `m : MonomialOrder (Fin n)` agrees on single variables with `comapEquiv colex σ.symm` for
   `σ = Tuple.sort ...`, and products of linear differences `X a - X b` (`a ≠ b`) over a domain
   share the exact same leading exponent under `m` and `comapEquiv colex σ.symm`.
3. **Initial-ideal incomparability and Gröbner basis transfer**: over any field `K`, if
   `m₁.initialIdeal I ≤ m₂.initialIdeal I`, then `m₁.initialIdeal I = m₂.initialIdeal I`
   (`MonomialOrder.initialIdeal_eq_of_le`). Consequently, if `m₁.IsGroebnerBasis G I` and
   `∀ g ∈ G, m₂.degree g = m₁.degree g`, then `m₂.initialIdeal I = m₁.initialIdeal I` and
   `m₂.IsGroebnerBasis G I` (`MonomialOrder.IsGroebnerBasis.of_degree_eq`), giving a general
   criterion `MonomialOrder.IsUniversalGroebnerBasis.of_forall_exists_isGroebnerBasis_degree_eq`.
4. **Concrete witnesses in `MvPolynomial (Fin 2) ℚ`**: separation between `colex` and `lex` on
   `X 0` and `X 1`, and sharpness showing `IsGroebnerBasis.of_degree_eq` fails when leading
   exponents on `G` differ.

## Main declarations

- `MonomialOrder.colex_single_le_iff`, `MonomialOrder.colex_lt_iff_of_unique`,
  `MonomialOrder.colex_le_iff_of_unique`, `MonomialOrder.colex_mapDomain_le_iff`,
  `MonomialOrder.colex_castSucc_le_iff`, `MonomialOrder.colex_degree_rename_castSucc`,
  `MonomialOrder.colex_leadingCoeff_rename_castSucc`,
  `MonomialOrder.colex_leadingTerm_rename_castSucc`,
  `MonomialOrder.colex_lt_of_last_lt`, `MonomialOrder.colex_lt_iff_snoc`,
  `MonomialOrder.colex_degree_finSuccEquivLast`, `MonomialOrder.colex_degree_finLast_sum`.
- `MonomialOrder.exists_perm_colex_single_lt_iff`, `MonomialOrder.degree_sub_X_of_lt`,
  `MonomialOrder.degree_prod_sub_X_eq_of_single_lt_iff`.
- `MonomialOrder.initialIdeal_eq_of_le`, `MonomialOrder.IsGroebnerBasis.of_leadingTerm_eq`,
  `MonomialOrder.IsGroebnerBasis.of_degree_eq`,
  `MonomialOrder.IsUniversalGroebnerBasis.of_forall_exists_isGroebnerBasis_degree_eq`.
- `MonomialOrder.colex_single_zero_lt_one`, `MonomialOrder.lex_single_one_lt_zero`,
  `MonomialOrder.not_isGroebnerBasis_colex_witnessPair`,
  `MonomialOrder.incomparable_initialIdeal_witnessPair`.

## References

* Satoshi Murai, Hidefumi Ohsugi, Kohji Yanagawa, *A note on the reducedness and Gr\"obner bases
  of Specht ideals*, arXiv:2111.05525 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

universe u

open scoped MonomialOrder

namespace MonomialOrder

open Finsupp MvPolynomial

/-! ### 1. Further API for the colexicographic (ascending lexicographic) monomial order -/

section Colex

variable {σ : Type*} [LinearOrder σ] [WellFoundedLT σ]

/-- In `PaperLib.MonomialOrder.colex`, single variables satisfy `X i ≼[colex] X j ↔ i ≤ j`. -/
@[grind =]
theorem colex_single_le_iff {i j : σ} :
    Finsupp.single i 1 ≼[PaperLib.MonomialOrder.colex] Finsupp.single j 1 ↔ i ≤ j := by
  rw [PaperLib.MonomialOrder.colex_le_iff,
    Finsupp.single_left_inj (by decide : (1 : ℕ) ≠ 0),
    PaperLib.MonomialOrder.colex_single_lt_iff, le_iff_eq_or_lt]

/-- In one variable, `colex` strict comparison reduces to comparison at `default`. -/
theorem colex_lt_iff_of_unique [Unique σ] {a b : σ →₀ ℕ} :
    a ≺[PaperLib.MonomialOrder.colex] b ↔ a default < b default := by
  rw [PaperLib.MonomialOrder.colex_lt_iff]
  constructor
  · rintro ⟨i, _, hlt⟩
    rwa [Unique.eq_default i] at hlt
  · intro hlt
    refine ⟨default, fun j hj ↦ ?_, hlt⟩
    rw [Unique.eq_default j] at hj
    exact absurd hj (lt_irrefl _)

/-- In one variable, `colex` weak comparison reduces to comparison at `default`. -/
theorem colex_le_iff_of_unique [Unique σ] {a b : σ →₀ ℕ} :
    a ≼[PaperLib.MonomialOrder.colex] b ↔ a default ≤ b default := by
  rw [PaperLib.MonomialOrder.colex_le_iff, colex_lt_iff_of_unique, le_iff_eq_or_lt]
  refine or_congr_left ⟨fun h ↦ congrArg (fun f : σ →₀ ℕ ↦ f default) h, fun h ↦ ?_⟩
  exact Finsupp.ext fun i ↦ by rwa [Unique.eq_default i]

end Colex

section ColexFin

variable {n : ℕ} {R : Type*}

/-- Strictly order-preserving embeddings preserve `PaperLib.MonomialOrder.colex`. -/
theorem colex_mapDomain_le_iff {σ τ : Type*} [LinearOrder σ] [WellFoundedLT σ]
    [LinearOrder τ] [WellFoundedLT τ] (f : σ ↪o τ) (a b : σ →₀ ℕ) :
    a ≼[PaperLib.MonomialOrder.colex] b ↔
      a.mapDomain f ≼[PaperLib.MonomialOrder.colex] b.mapDomain f := by
  have hlt (x y : σ →₀ ℕ) : x ≺[PaperLib.MonomialOrder.colex] y ↔
      x.mapDomain f ≺[PaperLib.MonomialOrder.colex] y.mapDomain f := by
    rw [PaperLib.MonomialOrder.colex_lt_iff, PaperLib.MonomialOrder.colex_lt_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨i, hi, hlt⟩
      refine ⟨f i, fun j hj ↦ ?_, by
        simp only [Finsupp.mapDomain_apply_of_injective f.injective]; exact hlt⟩
      by_cases hmem : j ∈ Set.range f
      · obtain ⟨k, rfl⟩ := hmem
        simp only [Finsupp.mapDomain_apply_of_injective f.injective]
        exact hi k (f.lt_iff_lt.1 hj)
      · rw [Finsupp.mapDomain_of_notMem_range x j hmem,
          Finsupp.mapDomain_of_notMem_range y j hmem]
    · rintro ⟨j, hj, hlt⟩
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support
        (Finsupp.mem_support_iff.2 (Nat.zero_lt_of_lt hlt).ne'))
      refine ⟨i, fun k hki ↦ ?_, ?_⟩
      · have hfk := hj (f k) (f.lt_iff_lt.2 hki)
        rwa [Finsupp.mapDomain_apply_of_injective f.injective,
          Finsupp.mapDomain_apply_of_injective f.injective] at hfk
      · rwa [Finsupp.mapDomain_apply_of_injective f.injective,
          Finsupp.mapDomain_apply_of_injective f.injective] at hlt
  rw [PaperLib.MonomialOrder.colex_le_iff, PaperLib.MonomialOrder.colex_le_iff,
    (Finsupp.mapDomain_injective f.injective).eq_iff]
  exact or_congr_right (hlt a b)

/-- On `Fin (n + 1)`, embedding exponents via `Fin.castSucc` preserves
`PaperLib.MonomialOrder.colex`. -/
theorem colex_castSucc_le_iff (a b : Fin n →₀ ℕ) :
    a ≼[PaperLib.MonomialOrder.colex] b ↔
      a.mapDomain Fin.castSucc ≼[PaperLib.MonomialOrder.colex] b.mapDomain Fin.castSucc :=
  colex_mapDomain_le_iff ⟨Fin.castSuccEmb, Fin.castSucc_le_castSucc_iff⟩ a b

/-- Renaming variables along `Fin.castSucc` commutes with `colex.degree`. -/
theorem colex_degree_rename_castSucc [CommSemiring R] (g : MvPolynomial (Fin n) R) :
    (PaperLib.MonomialOrder.colex : MonomialOrder (Fin (n + 1))).degree
        (rename Fin.castSucc g) =
      (PaperLib.MonomialOrder.colex.degree g).mapDomain Fin.castSucc :=
  degree_rename (fun a b ↦ colex_castSucc_le_iff a b) g

/-- Renaming variables along `Fin.castSucc` preserves `colex.leadingCoeff`. -/
theorem colex_leadingCoeff_rename_castSucc [CommSemiring R] (g : MvPolynomial (Fin n) R) :
    (PaperLib.MonomialOrder.colex : MonomialOrder (Fin (n + 1))).leadingCoeff
        (rename Fin.castSucc g) =
      PaperLib.MonomialOrder.colex.leadingCoeff g :=
  leadingCoeff_rename (fun a b ↦ colex_castSucc_le_iff a b) g

/-- Renaming variables along `Fin.castSucc` commutes with `colex.leadingTerm`. -/
theorem colex_leadingTerm_rename_castSucc [CommSemiring R] (g : MvPolynomial (Fin n) R) :
    (PaperLib.MonomialOrder.colex : MonomialOrder (Fin (n + 1))).leadingTerm
        (rename Fin.castSucc g) =
      rename Fin.castSucc (PaperLib.MonomialOrder.colex.leadingTerm g) :=
  leadingTerm_rename (fun a b ↦ colex_castSucc_le_iff a b) g

/-- In `Fin (n + 1)`, if `a (Fin.last n) < b (Fin.last n)` then `a ≺[colex] b`. -/
theorem colex_lt_of_last_lt {a b : Fin (n + 1) →₀ ℕ}
    (h : a (Fin.last n) < b (Fin.last n)) : a ≺[PaperLib.MonomialOrder.colex] b :=
  PaperLib.MonomialOrder.colex_lt_iff.2
    ⟨Fin.last n, fun j hj ↦ absurd (Fin.le_last j) hj.not_ge, h⟩

/-- In `Fin (n + 1)`, `colex` compares the `Fin.last n` coordinate first, and on ties compares the
initial coordinates via `colex`. -/
theorem colex_lt_iff_snoc {a b : Fin (n + 1) →₀ ℕ} :
    a ≺[PaperLib.MonomialOrder.colex] b ↔
      a (Fin.last n) < b (Fin.last n) ∨
        a (Fin.last n) = b (Fin.last n) ∧ a.init ≺[PaperLib.MonomialOrder.colex] b.init := by
  constructor
  · intro h
    obtain ⟨i, hi, hlt⟩ := PaperLib.MonomialOrder.colex_lt_iff.1 h
    cases i using Fin.lastCases with
    | last => exact Or.inl hlt
    | cast i =>
      refine Or.inr ⟨hi (Fin.last n) (Fin.castSucc_lt_last i),
        PaperLib.MonomialOrder.colex_lt_iff.2 ⟨i, ?_, ?_⟩⟩
      · intro j hj
        simpa [Finsupp.init_apply] using hi j.castSucc (Fin.castSucc_lt_castSucc_iff.2 hj)
      · simpa [Finsupp.init_apply] using hlt
  · rintro (hlt | ⟨heq, hinit⟩)
    · exact colex_lt_of_last_lt hlt
    · obtain ⟨i, hi, hlt⟩ := PaperLib.MonomialOrder.colex_lt_iff.1 hinit
      refine PaperLib.MonomialOrder.colex_lt_iff.2 ⟨i.castSucc, fun j hj ↦ ?_, ?_⟩
      · cases j using Fin.lastCases with
        | last => exact heq
        | cast j =>
          simpa [Finsupp.init_apply] using hi j (Fin.castSucc_lt_castSucc_iff.1 hj)
      · simpa [Finsupp.init_apply] using hlt

private lemma last_notMem_range_castSucc :
    Fin.last n ∉ Set.range (Fin.castSucc : Fin n → Fin (n + 1)) := by
  rintro ⟨i, hi⟩
  exact Fin.castSucc_ne_last i hi

private lemma X_last_pow_eq_monomial [CommSemiring R] (k : ℕ) :
    (X (Fin.last n) : MvPolynomial (Fin (n + 1)) R) ^ k =
      monomial (Finsupp.single (Fin.last n) k) 1 := by
  rw [X, monomial_pow, one_pow, Finsupp.smul_single, smul_eq_mul, mul_one]

private lemma coeff_rename_castSucc_mul_X_last_pow [CommSemiring R]
    (g : MvPolynomial (Fin n) R) (k : ℕ) (a : Fin n →₀ ℕ) :
    (rename Fin.castSucc g * X (Fin.last n) ^ k).coeff
        (a.mapDomain Fin.castSucc + Finsupp.single (Fin.last n) k) = g.coeff a := by
  rw [X_last_pow_eq_monomial, mul_comm, coeff_monomial_mul']
  have hle : Finsupp.single (Fin.last n) k ≤
      a.mapDomain Fin.castSucc + Finsupp.single (Fin.last n) k := le_add_self
  rw [ite_eq_left hle, add_tsub_cancel_right, one_mul,
    coeff_rename_mapDomain _ (Fin.castSucc_injective n)]

private lemma mem_support_rename_castSucc_mul_X_last_pow [CommSemiring R]
    (g : MvPolynomial (Fin n) R) (k : ℕ) {e : Fin (n + 1) →₀ ℕ}
    (he : e ∈ (rename Fin.castSucc g * X (Fin.last n) ^ k).support) :
    e (Fin.last n) = k ∧
      ∃ a ∈ g.support, e = a.mapDomain Fin.castSucc + Finsupp.single (Fin.last n) k := by
  classical
  rw [X_last_pow_eq_monomial] at he
  obtain ⟨u, hu, v, hv, huv⟩ := Finset.mem_add.1 (MvPolynomial.support_mul _ _ he)
  rw [support_rename_of_injective (Fin.castSucc_injective n), Finset.mem_image] at hu
  obtain ⟨a, ha, rfl⟩ := hu
  have hv' : v = Finsupp.single (Fin.last n) k :=
    Finset.mem_singleton.1 (support_monomial_subset hv)
  subst hv'
  refine ⟨?_, a, ha, huv.symm⟩
  rw [← huv, add_apply,
    Finsupp.mapDomain_of_notMem_range _ _ last_notMem_range_castSucc,
    zero_add, Finsupp.single_eq_same]

/-- Over a commutative semiring, if
`f = ∑ k ∈ Finset.range (d + 1), rename Fin.castSucc (g k) * X (Fin.last n) ^ k`
with `g d ≠ 0`, then `colex.degree f` equals
`(colex.degree (g d)).mapDomain Fin.castSucc + single (Fin.last n) d`. -/
theorem colex_degree_finLast_sum [CommSemiring R] {d : ℕ}
    (g : ℕ → MvPolynomial (Fin n) R) (hgd : g d ≠ 0) :
    (PaperLib.MonomialOrder.colex : MonomialOrder (Fin (n + 1))).degree
        (∑ k ∈ Finset.range (d + 1), rename Fin.castSucc (g k) * X (Fin.last n) ^ k) =
      (PaperLib.MonomialOrder.colex.degree (g d)).mapDomain Fin.castSucc +
        Finsupp.single (Fin.last n) d := by
  classical
  set f := ∑ k ∈ Finset.range (d + 1), rename Fin.castSucc (g k) * X (Fin.last n) ^ k
  set degTop :=
    (PaperLib.MonomialOrder.colex.degree (g d)).mapDomain Fin.castSucc +
      Finsupp.single (Fin.last n) d
  have htop_last : degTop (Fin.last n) = d := by
    simp [degTop, Finsupp.mapDomain_of_notMem_range _ _ last_notMem_range_castSucc]
  have hcoeff_top : f.coeff degTop = PaperLib.MonomialOrder.colex.leadingCoeff (g d) := by
    rw [coeff_sum, Finset.sum_eq_single d]
    · exact coeff_rename_castSucc_mul_X_last_pow (g d) d
        (PaperLib.MonomialOrder.colex.degree (g d))
    · intro k hk hkd
      by_contra h0
      have hmem : degTop ∈ (rename Fin.castSucc (g k) * X (Fin.last n) ^ k).support :=
        MvPolynomial.mem_support_iff.2 h0
      have hlast := (mem_support_rename_castSucc_mul_X_last_pow (g k) k hmem).1
      exact hkd (htop_last ▸ hlast).symm
    · intro hd; exact absurd (Finset.mem_range.2 (Nat.lt_succ_self d)) hd
  have hmem_top : degTop ∈ f.support := by
    rw [MvPolynomial.mem_support_iff, hcoeff_top]
    exact PaperLib.MonomialOrder.colex.leadingCoeff_ne_zero_iff.2 hgd
  refine (PaperLib.MonomialOrder.colex : MonomialOrder (Fin (n + 1))).toSyn.injective <|
    le_antisymm (PaperLib.MonomialOrder.colex.degree_le_iff.2 fun e he ↦ ?_)
      (PaperLib.MonomialOrder.colex.le_degree hmem_top)
  obtain ⟨k, hk, hek⟩ := Finset.mem_biUnion.1 (MvPolynomial.support_sum he)
  obtain ⟨hlast, a, ha, rfl⟩ := mem_support_rename_castSucc_mul_X_last_pow (g k) k hek
  have hk_le : k ≤ d := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
  rcases lt_or_eq_of_le hk_le with hlt | hkd
  · refine (colex_lt_of_last_lt ?_).le
    rw [add_apply, Finsupp.mapDomain_of_notMem_range _ _ last_notMem_range_castSucc,
      zero_add, Finsupp.single_eq_same, htop_last]
    exact hlt
  · subst hkd
    have hle := (colex_castSucc_le_iff a (PaperLib.MonomialOrder.colex.degree (g k))).1
      (PaperLib.MonomialOrder.colex.le_degree ha)
    change (PaperLib.MonomialOrder.colex : MonomialOrder (Fin (n + 1))).toSyn
        (a.mapDomain Fin.castSucc + Finsupp.single (Fin.last n) k) ≤
      (PaperLib.MonomialOrder.colex : MonomialOrder (Fin (n + 1))).toSyn degTop
    dsimp only [degTop]
    rw [map_add, map_add]
    exact add_le_add_left hle _

/-- For `f : MvPolynomial (Fin (n + 1)) R` (`f ≠ 0`) over a commutative semiring, `colex.degree f`
equals `(colex.degree P.leadingCoeff).mapDomain Fin.castSucc + single (Fin.last n) P.natDegree`
where `P = MvPolynomial.finSuccEquiv' R (Fin.last n) f`. -/
theorem colex_degree_finSuccEquivLast [CommSemiring R]
    {f : MvPolynomial (Fin (n + 1)) R} (hf : f ≠ 0) :
    let P := MvPolynomial.finSuccEquiv' R (Fin.last n) f
    (PaperLib.MonomialOrder.colex : MonomialOrder (Fin (n + 1))).degree f =
      (PaperLib.MonomialOrder.colex.degree P.leadingCoeff).mapDomain Fin.castSucc +
        Finsupp.single (Fin.last n) P.natDegree := by
  intro P
  have hP0 : P ≠ 0 := (MvPolynomial.finSuccEquiv' R (Fin.last n)).map_ne_zero_iff.2 hf
  have hdecomp : f = ∑ k ∈ Finset.range (P.natDegree + 1),
      rename Fin.castSucc (P.coeff k) * X (Fin.last n) ^ k := by
    have hP_def : (MvPolynomial.finSuccEquiv' R (Fin.last n)) f = P := rfl
    conv_lhs =>
      rw [← (MvPolynomial.finSuccEquiv' R (Fin.last n)).symm_apply_apply f, hP_def,
        Polynomial.as_sum_range P, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [← Polynomial.C_mul_X_pow_eq_monomial, finSuccEquiv'_symm_C, finSuccEquiv'_symm_X,
      Fin.succAbove_last]
  conv_lhs => rw [hdecomp]
  exact colex_degree_finLast_sum (fun k ↦ P.coeff k) (Polynomial.leadingCoeff_ne_zero.2 hP0)

end ColexFin

/-! ### 2. Permutation realization and leading monomials of linear differences -/

section PermColexLinear

/-- Every monomial order `m` on `Fin n` agrees on single variables with a permuted colexicographic
order `comapEquiv PaperLib.MonomialOrder.colex σ.symm` for some permutation
`σ : Equiv.Perm (Fin n)`. -/
theorem exists_perm_colex_single_lt_iff {n : ℕ} (m : MonomialOrder (Fin n)) :
    ∃ σ : Equiv.Perm (Fin n),
      ∀ a b : Fin n,
        Finsupp.single a 1 ≺[comapEquiv PaperLib.MonomialOrder.colex σ.symm]
            Finsupp.single b 1 ↔
          Finsupp.single a 1 ≺[m] Finsupp.single b 1 := by
  let f : Fin n → m.syn := fun i ↦ m.toSyn (Finsupp.single i 1)
  have hf_inj : Function.Injective f := fun i j hij ↦
    (Finsupp.single_left_inj (by decide : (1 : ℕ) ≠ 0)).1 (m.toSyn.injective hij)
  let σ : Equiv.Perm (Fin n) := Tuple.sort f
  have hstrict : StrictMono (f ∘ σ) :=
    (Tuple.monotone_sort f).strictMono_of_injective (hf_inj.comp σ.injective)
  refine ⟨σ, fun a b ↦ ?_⟩
  rw [comapEquiv_lt_iff, Finsupp.mapDomain_single, Finsupp.mapDomain_single,
    PaperLib.MonomialOrder.colex_single_lt_iff]
  simpa [f] using (hstrict.lt_iff_lt (a := σ.symm a) (b := σ.symm b)).symm

/-- Over a nontrivial ring, the leading exponent of `X a - X b` (`a ≠ b`) under a monomial order
`m` is `Finsupp.single b 1` if `X a ≺[m] X b`, and `Finsupp.single a 1` if `X b ≺[m] X a`. -/
theorem degree_sub_X_of_lt {σ R : Type*} [CommRing R] [Nontrivial R] {m : MonomialOrder σ}
    {a b : σ} (hlt : Finsupp.single a 1 ≺[m] Finsupp.single b 1) :
    m.degree (X a - X b : MvPolynomial σ R) = Finsupp.single b 1 := by
  have h1 : (X a - X b : MvPolynomial σ R) = - X b + X a := by ring
  have hmdeg : m.degree (- X b : MvPolynomial σ R) = Finsupp.single b 1 := by
    rw [m.degree_neg, m.degree_X]
  rw [h1, m.degree_add_of_lt (by simpa [hmdeg, m.degree_X] using hlt), hmdeg]

/-- If two monomial orders agree on all comparisons of single variables, then they assign the exact
same leading exponent to any product of linear differences `X a - X b` (`a ≠ b`) over a domain. -/
theorem degree_prod_sub_X_eq_of_single_lt_iff {σ R ι : Type*} [CommRing R] [IsDomain R]
    {m₁ m₂ : MonomialOrder σ}
    (hvar : ∀ a b : σ, Finsupp.single a 1 ≺[m₁] Finsupp.single b 1 ↔
      Finsupp.single a 1 ≺[m₂] Finsupp.single b 1)
    (s : Finset ι) (a b : ι → σ) (hab : ∀ i ∈ s, a i ≠ b i) :
    m₁.degree (∏ i ∈ s, (X (a i) - X (b i) : MvPolynomial σ R)) =
      m₂.degree (∏ i ∈ s, (X (a i) - X (b i) : MvPolynomial σ R)) := by
  have hne (i : ι) (hi : i ∈ s) : (X (a i) - X (b i) : MvPolynomial σ R) ≠ 0 := by
    rw [sub_ne_zero]
    intro h
    exact hab i hi (X_injective h)
  rw [m₁.degree_prod hne, m₂.degree_prod hne]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hneq : Finsupp.single (a i) 1 ≠ Finsupp.single (b i) 1 :=
    (Finsupp.single_left_inj (by decide : (1 : ℕ) ≠ 0)).ne.2 (hab i hi)
  rcases lt_or_gt_of_ne (m₁.toSyn.injective.ne hneq) with hlt | hgt
  · rw [degree_sub_X_of_lt hlt, degree_sub_X_of_lt ((hvar _ _).1 hlt)]
  · have h1 : (X (a i) - X (b i) : MvPolynomial σ R) = - (X (b i) - X (a i)) := by ring
    rw [h1, m₁.degree_neg, m₂.degree_neg,
      degree_sub_X_of_lt hgt, degree_sub_X_of_lt ((hvar _ _).1 hgt)]

end PermColexLinear

/-! ### 3. Incomparability of initial ideals and leading-term Gröbner transfer -/

section Antichain

variable {σ : Type u} {K : Type*} [Field K]

/-- **Incomparability of initial ideals.** Over a field `K` (for any index type `σ` and any ideal
`I`), if `m₁.initialIdeal I ≤ m₂.initialIdeal I`, then `m₁.initialIdeal I = m₂.initialIdeal I`. -/
theorem initialIdeal_eq_of_le {m₁ m₂ : MonomialOrder σ} {I : Ideal (MvPolynomial σ K)}
    (hle : m₁.initialIdeal I ≤ m₂.initialIdeal I) :
    m₁.initialIdeal I = m₂.initialIdeal I := by
  classical
  refine le_antisymm hle fun p hp ↦ ?_
  rw [mem_initialIdeal_iff_forall_monomial] at hp ⊢
  intro α hα
  by_contra hnot
  have hα₁ : α ∈ m₁.standardMonomials I :=
    mem_standardMonomials_iff_monomial_notMem_initialIdeal.2 hnot
  have hsub : m₂.standardMonomials I ⊆ m₁.standardMonomials I := fun β hβ ↦
    mem_standardMonomials_iff_monomial_notMem_initialIdeal.2 fun hmem ↦
      mem_standardMonomials_iff_monomial_notMem_initialIdeal.1 hβ (hle hmem)
  have hI₂ := m₂.isGroebnerBasis_self I
  have hu₂ : ∀ g ∈ (I : Set (MvPolynomial σ K)), g ≠ 0 → IsUnit (m₂.leadingCoeff g) :=
    fun _ _ hg0 ↦ m₂.isUnit_leadingCoeff.2 hg0
  let r : MvPolynomial σ K := hI₂.normalForm hu₂ (monomial α 1)
  have hr_sub : monomial α 1 - r ∈ I := hI₂.sub_normalForm_mem hu₂ (monomial α 1)
  have hr_supp : r ∈ restrictSupport K (m₂.standardMonomials I) :=
    hI₂.normalForm_mem_restrictSupport hu₂ (monomial α 1)
  have hf_supp : monomial α 1 - r ∈ restrictSupport K (m₁.standardMonomials I) := by
    refine (mem_restrictSupport_iff K).2 fun β hβ ↦ ?_
    rcases Finset.mem_union.1 (MvPolynomial.support_sub _ _ _ hβ) with hβα | hβr
    · rw [Finset.mem_singleton.1 (support_monomial_subset hβα)]
      exact hα₁
    · exact hsub ((mem_restrictSupport_iff K).1 hr_supp hβr)
  have hf_zero : monomial α 1 - r = 0 :=
    Submodule.disjoint_def.1 (disjoint_restrictSupport_standardMonomials m₁ I) _
      hf_supp ((Submodule.restrictScalars_mem _ _ _).2 hr_sub)
  have hα₂ : α ∈ m₂.standardMonomials I := by
    have hr_eq : monomial α (1 : K) = r := sub_eq_zero.1 hf_zero
    have hα_supp : α ∈ r.support := by
      rw [← hr_eq]
      exact MvPolynomial.mem_support_iff.2 (by simp)
    exact (mem_restrictSupport_iff K).1 hr_supp hα_supp
  exact mem_standardMonomials_iff_monomial_notMem_initialIdeal.1 hα₂ (hp α hα)

/-- **Gröbner basis transfer under matching leading terms.** Over a field, if `G` is an
`m₁`-Gröbner basis of `I` and `m₂.leadingTerm g = m₁.leadingTerm g` for every `g ∈ G`, then
`m₂.initialIdeal I = m₁.initialIdeal I` and `G` is an `m₂`-Gröbner basis of `I`. -/
theorem IsGroebnerBasis.of_leadingTerm_eq {m₁ m₂ : MonomialOrder σ} {G : Set (MvPolynomial σ K)}
    {I : Ideal (MvPolynomial σ K)} (hG : m₁.IsGroebnerBasis G I)
    (hlt : ∀ g ∈ G, m₂.leadingTerm g = m₁.leadingTerm g) :
    m₂.initialIdeal I = m₁.initialIdeal I ∧ m₂.IsGroebnerBasis G I := by
  have hspan_eq : Ideal.span (m₂.leadingTerm '' G) = Ideal.span (m₁.leadingTerm '' G) :=
    congrArg Ideal.span (Set.image_congr hlt)
  have hle : m₁.initialIdeal I ≤ m₂.initialIdeal I := by
    rw [hG.initialIdeal_eq_span, ← hspan_eq, initialIdeal_def]
    exact Ideal.span_mono (Set.image_mono hG.subset)
  have heq : m₁.initialIdeal I = m₂.initialIdeal I := initialIdeal_eq_of_le hle
  refine ⟨heq.symm, IsGroebnerBasis.mk hG.subset ?_⟩
  rw [← initialIdeal_def, ← heq, hG.initialIdeal_eq_span, hspan_eq]

/-- **Gröbner basis transfer under matching leading exponents.** Over a field, if `G` is an
`m₁`-Gröbner basis of `I` and `m₂.degree g = m₁.degree g` for every `g ∈ G`, then
`m₂.initialIdeal I = m₁.initialIdeal I` and `G` is an `m₂`-Gröbner basis of `I`. -/
theorem IsGroebnerBasis.of_degree_eq {m₁ m₂ : MonomialOrder σ} {G : Set (MvPolynomial σ K)}
    {I : Ideal (MvPolynomial σ K)} (hG : m₁.IsGroebnerBasis G I)
    (hdeg : ∀ g ∈ G, m₂.degree g = m₁.degree g) :
    m₂.initialIdeal I = m₁.initialIdeal I ∧ m₂.IsGroebnerBasis G I :=
  hG.of_leadingTerm_eq fun g hg ↦ m₁.leadingTerm_eq_of_degree_eq m₂ (hdeg g hg)

/-- If for every monomial order `m` on `σ` there exists a monomial order `m'` for which `G` is a
Gröbner basis of `I` and `∀ g ∈ G, m.degree g = m'.degree g`, then `G` is a universal Gröbner
basis of `I`. -/
theorem IsUniversalGroebnerBasis.of_forall_exists_isGroebnerBasis_degree_eq
    {G : Set (MvPolynomial σ K)} {I : Ideal (MvPolynomial σ K)}
    (h : ∀ m : MonomialOrder.{u, u} σ,
      ∃ m' : MonomialOrder.{u, u} σ,
        m'.IsGroebnerBasis G I ∧ ∀ g ∈ G, m.degree g = m'.degree g) :
    IsUniversalGroebnerBasis G I := by
  intro m
  obtain ⟨m', hm', hdeg⟩ := h m
  exact (hm'.of_degree_eq hdeg).2

end Antichain

/-! ### 4. Concrete separation and sharpness witnesses in `MvPolynomial (Fin 2) ℚ` -/

section Witnesses

/-- In `PaperLib.MonomialOrder.colex` on `Fin 2`, `X 0 ≺[colex] X 1`. -/
theorem colex_single_zero_lt_one :
    Finsupp.single (0 : Fin 2) 1 ≺[PaperLib.MonomialOrder.colex] Finsupp.single 1 1 :=
  PaperLib.MonomialOrder.colex_single_lt_iff.2 Fin.zero_lt_one

/-- In `MonomialOrder.lex` on `Fin 2`, `X 1 ≺[lex] X 0`, opposite to `colex`. -/
theorem lex_single_one_lt_zero :
    Finsupp.single (1 : Fin 2) 1 ≺[lex] Finsupp.single 0 1 := by
  rw [lex_lt_iff, Finsupp.Lex.single_lt_iff]
  exact Fin.zero_lt_one

private lemma degree_add_X_colex_fin_two :
    (PaperLib.MonomialOrder.colex : MonomialOrder (Fin 2)).degree
        (X 0 + X 1 : MvPolynomial (Fin 2) ℚ) =
      Finsupp.single 1 1 := by
  have hlt :
      (PaperLib.MonomialOrder.colex : MonomialOrder (Fin 2)).degree
          (X 0 : MvPolynomial (Fin 2) ℚ) ≺[PaperLib.MonomialOrder.colex]
        (PaperLib.MonomialOrder.colex : MonomialOrder (Fin 2)).degree
          (X 1 : MvPolynomial (Fin 2) ℚ) := by
    simpa [PaperLib.MonomialOrder.colex.degree_X] using colex_single_zero_lt_one
  rw [add_comm, PaperLib.MonomialOrder.colex.degree_add_of_lt hlt,
    PaperLib.MonomialOrder.colex.degree_X]

private lemma degree_X_sq_colex_fin_two (i : Fin 2) :
    (PaperLib.MonomialOrder.colex : MonomialOrder (Fin 2)).degree
        (X i ^ 2 : MvPolynomial (Fin 2) ℚ) =
      Finsupp.single i 2 := by
  have hmon : (X i ^ 2 : MvPolynomial (Fin 2) ℚ) = monomial (Finsupp.single i 2) 1 := by
    rw [sq, X, monomial_mul_monomial, mul_one, ← Finsupp.single_add]
  rw [hmon, PaperLib.MonomialOrder.colex.degree_monomial, ite_eq_right one_ne_zero]

/-- Sharpness witness: `{X 0 + X 1, X 1 ^ 2}` is a `lex`-Gröbner basis of
`Ideal.span {X 0 + X 1, X 1 ^ 2}` over `ℚ`, yet fails to be a `colex`-Gröbner basis because
`colex.degree (X 0 + X 1) = single 1 1 ≠ single 0 1 = lex.degree (X 0 + X 1)`. -/
theorem not_isGroebnerBasis_colex_witnessPair :
    ¬ (PaperLib.MonomialOrder.colex : MonomialOrder (Fin 2)).IsGroebnerBasis
      ({X 0 + X 1, X 1 ^ 2} : Set (MvPolynomial (Fin 2) ℚ))
      (Ideal.span ({X 0 + X 1, X 1 ^ 2} : Set (MvPolynomial (Fin 2) ℚ))) := by
  intro hgb
  have hmem : (X 0 ^ 2 : MvPolynomial (Fin 2) ℚ) ∈
      Ideal.span ({X 0 + X 1, X 1 ^ 2} : Set (MvPolynomial (Fin 2) ℚ)) := by
    have heq : (X 0 ^ 2 : MvPolynomial (Fin 2) ℚ) = (X 0 - X 1) * (X 0 + X 1) + X 1 ^ 2 := by
      ring
    rw [heq]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert _ _)))
      (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
  have hne0 : (X 0 ^ 2 : MvPolynomial (Fin 2) ℚ) ≠ 0 := by
    intro h0
    have hdeg := congrArg (fun p ↦ PaperLib.MonomialOrder.colex.degree p 0) h0
    simp [degree_X_sq_colex_fin_two 0] at hdeg
  obtain ⟨g, hg, -, hdeg⟩ := hgb.exists_degree_le_degree hmem hne0
  rw [degree_X_sq_colex_fin_two 0] at hdeg
  rcases hg with rfl | rfl
  · rw [degree_add_X_colex_fin_two, Finsupp.single_le_iff] at hdeg
    simp at hdeg
  · rw [degree_X_sq_colex_fin_two 1, Finsupp.single_le_iff] at hdeg
    simp at hdeg

/-- Concrete separation witness: for `I = Ideal.span {X 0 + X 1, X 1 ^ 2}` over `ℚ`,
`lex.initialIdeal I` and `colex.initialIdeal I` are incomparable (`¬ lex ≤ colex` and
`¬ colex ≤ lex`). -/
theorem incomparable_initialIdeal_witnessPair :
    let I : Ideal (MvPolynomial (Fin 2) ℚ) := Ideal.span {X 0 + X 1, X 1 ^ 2}
    ¬ (lex : MonomialOrder (Fin 2)).initialIdeal I ≤
        PaperLib.MonomialOrder.colex.initialIdeal I ∧
      ¬ (PaperLib.MonomialOrder.colex : MonomialOrder (Fin 2)).initialIdeal I ≤
        lex.initialIdeal I := by
  intro I
  have hX0_lex : monomial (Finsupp.single (0 : Fin 2) 1) (1 : ℚ) ∈ lex.initialIdeal I := by
    have hmem : (X 0 + X 1 : MvPolynomial (Fin 2) ℚ) ∈ I :=
      Ideal.subset_span (Set.mem_insert _ _)
    have hdeg : lex.degree (X 0 + X 1 : MvPolynomial (Fin 2) ℚ) = Finsupp.single 0 1 := by
      rw [lex.degree_add_of_lt (by simpa [lex.degree_X] using lex_single_one_lt_zero),
        lex.degree_X]
    rw [← hdeg]
    exact monomial_degree_mem_initialIdeal hmem (by
      intro h0
      have hd := congrArg (fun p ↦ lex.degree p 0) h0
      simp [hdeg] at hd)
  have hX1_colex : monomial (Finsupp.single (1 : Fin 2) 1) (1 : ℚ) ∈
      PaperLib.MonomialOrder.colex.initialIdeal I := by
    have hmem : (X 0 + X 1 : MvPolynomial (Fin 2) ℚ) ∈ I :=
      Ideal.subset_span (Set.mem_insert _ _)
    rw [← degree_add_X_colex_fin_two]
    exact monomial_degree_mem_initialIdeal hmem (by
      intro h0
      have hd := congrArg (fun p ↦ PaperLib.MonomialOrder.colex.degree p 1) h0
      simp [degree_add_X_colex_fin_two] at hd)
  have hnot_colex :
      ¬ (PaperLib.MonomialOrder.colex : MonomialOrder (Fin 2)).initialIdeal I ≤
        lex.initialIdeal I := by
    intro hle
    obtain ⟨f, hfI, hf0, hf_le⟩ := monomial_mem_initialIdeal_iff.1 (hle hX1_colex)
    obtain ⟨g, hg, -, hgd⟩ := isGroebnerBasis_lex_witnessPair.exists_degree_le_degree hfI hf0
    have hgle : lex.degree g ≤ Finsupp.single (1 : Fin 2) 1 := hgd.trans hf_le
    rcases hg with rfl | rfl
    · have hd : (lex : MonomialOrder (Fin 2)).degree (X 0 + X 1 : MvPolynomial (Fin 2) ℚ) =
          Finsupp.single 0 1 := by
        rw [lex.degree_add_of_lt (by simpa [lex.degree_X] using lex_single_one_lt_zero),
          lex.degree_X]
      have h0 := hgle 0
      simp [hd] at h0
    · have hmon : (X 1 ^ 2 : MvPolynomial (Fin 2) ℚ) = monomial (Finsupp.single 1 2) 1 := by
        rw [sq, X, monomial_mul_monomial, mul_one, ← Finsupp.single_add]
      have hd : (lex : MonomialOrder (Fin 2)).degree (X 1 ^ 2 : MvPolynomial (Fin 2) ℚ) =
          Finsupp.single 1 2 := by
        rw [hmon, lex.degree_monomial, ite_eq_right one_ne_zero]
      have h1 := hgle 1
      simp [hd] at h1
  exact ⟨fun hle ↦ hnot_colex (initialIdeal_eq_of_le hle).ge, hnot_colex⟩

end Witnesses

end MonomialOrder
