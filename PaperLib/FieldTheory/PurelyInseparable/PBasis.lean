module

public import Mathlib.Algebra.CharP.Frobenius
public import Mathlib.Algebra.Field.Subfield.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.FieldTheory.PurelyInseparable.Exponent
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.RingTheory.Ideal.Span
public import TauCeti.FieldTheory.Frobenius.PBasis
public import TauCeti.FieldTheory.Frobenius.PIndependent
public import TauCeti.FieldTheory.Frobenius.Range

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Dimension.OrzechProperty

/-!
# Frobenius Subfields, $p$-Monomials, and $p$-Bases

This module develops the characteristic-$p$ and exponential-characteristic-$p$ field theory of
$p$-monomials, the Frobenius subfield $F^p$ and iterated power subfields $F^{p^n}$, intermediate
subfields $F^p(A)$, the $p$-monomial span identity
$F^p(b_0, \dots, b_{n-1}) = \mathrm{span}_{F^p}(\text{$p$-monomials})$, the inseparability exponent
bound $e(F / F^p) \le 1$, finite-dimensionality instances for finitely generated subfields over
$F^p$, $p$-independence (`PaperLib.Field.IsPIndependent`, `PaperLib.Field.IsPIndependentSet`),
$p$-bases (`PaperLib.Field.IsPBasis`, `PaperLib.Field.IsTuplePBasis`), the four-way equivalence
`PaperLib.Field.isPIndependent_tfae`, existence of $p$-bases (`PaperLib.Field.exists_isPBasis`),
iterated $F^{p^n}$-bases (`PaperLib.Field.IsPBasis.pPowBasis`), multivariate polynomial reduction
modulo $X_b^q - c_b$ (`PaperLib.Field.exists_mvPolynomial_reduced`), bridges to
`TauCeti.frobeniusPowers`, `TauCeti.IsPIndependent`, and `TauCeti.IsPBasis`, and concrete positive
and negative witnesses over $\mathbb{F}_p(X)$.

## Main definitions

- `PaperLib.Field.PMonomialIndex`, `PaperLib.Field.pMonomialEval`, `PaperLib.Field.pMonomialPoly`:
  $p$-monomial multi-indices $\mathrm{Fin}\,n \to \mathrm{Fin}\,p$, $p$-monomial evaluations, and
  universal multivariate $p$-monomial polynomials.
- `PaperLib.Field.frobeniusSubfield`, `PaperLib.Field.frobeniusAdjoin`,
  `PaperLib.Field.pMonomialSpan`: the Frobenius subfield $F^p$, intermediate fields $F^p(A)$, and
  $p$-monomial spans.
- `PaperLib.Field.IsPIndependent`, `PaperLib.Field.IsPIndependentSet`, `PaperLib.Field.IsPBasis`,
  `PaperLib.Field.IsTuplePBasis`: $p$-independent tuples and subsets, $p$-bases, and tuple
  $p$-bases.
- `PaperLib.Field.pPowSubfield`, `PaperLib.Field.iterateFrobeniusEquivPPowSubfield`,
  `PaperLib.Field.PMonomial`, `PaperLib.Field.evalPMonomial`,
  `PaperLib.Field.IsPBasis.pPowBasis`: iterated power subfields $k^{p^n}$, bounded-exponent
  monomials on sets, and canonical $k^{p^n}$-bases attached to a $p$-basis.

## Main results

- `PaperLib.Field.frobeniusAdjoin_range_toSubmodule_eq_pMonomialSpan`,
  `PaperLib.Field.exponent_frobeniusSubfield_le_one`,
  `PaperLib.Field.finiteDimensional_frobeniusAdjoin_of_finite`: $p$-monomial span equality,
  inseparability exponent $\le 1$ of $F / F^p$, and finite-dimensionality over $F^p$.
- `PaperLib.Field.rank_frobeniusAdjoin_insert`, `PaperLib.Field.finrank_frobeniusAdjoin_insert`,
  `PaperLib.Field.finrank_adjoin_simple_of_frobeniusSubfield`,
  `PaperLib.Field.isPIndependent_snoc_iff`, `PaperLib.Field.isPIndependent_tfae`,
  `PaperLib.Field.finrank_frobeniusSubfield_eq_pow_of_isTuplePBasis`: tower formulas, simple
  extension dichotomy ($1$ vs. $p$), four-way `List.TFAE` equivalence, and $[F : F^p] = p^e$.
- `PaperLib.Field.isPIndependentSet_iff_linearIndependent_pPow`,
  `PaperLib.Field.isPBasis_iff_pPow`, `PaperLib.Field.exists_isPBasis`,
  `PaperLib.Field.IsPBasis.pPowBasis_apply`, `PaperLib.Field.exists_mvPolynomial_reduced`:
  bounded-monomial basis characterizations, Teichmüller existence of $p$-bases in characteristic
  $p$, evaluation of `pPowBasis`, and multivariate polynomial reduction modulo $X_b^q - c_b$.
- `PaperLib.Field.frobeniusPowers_one_toSubfield`, `PaperLib.Field.isPIndependent_iff_tauCeti`,
  `PaperLib.Field.isPIndependentSet_iff_tauCeti`, `PaperLib.Field.isPBasis_iff_tauCeti`,
  `PaperLib.Field.isTuplePBasis_iff_tauCeti`, `PaperLib.Field.isTuplePBasis_X_ratFunc_zmod`,
  `PaperLib.Field.isPBasis_singleton_X_ratFunc_zmod`: bridges to `TauCeti` and singleton $p$-basis
  witnesses on $\mathbb{F}_p(X)$.

## References

* [H. Matsumura, *Commutative Ring Theory*][matsumura1987] (1987), Cambridge University Press,
  DOI `10.1017/cbo9781139171762`, ISBN `9781139171762`.
* [S. Mac Lane, *Modular fields. I. Separating transcendence bases*][maclane_1939_modular_fields_i]
  (1939), Duke Mathematical Journal, DOI `10.1215/s0012-7094-39-00532-6`.
* [N. Bourbaki, *Algebra. II. Chapters 4--7*][bourbaki1981] (1990), Springer-Verlag, Berlin,
  ISBN `3-540-19375-8`, MR1080964.
* [S. Lang, *Algebra*][lang_2002] (2002), Revised 3rd ed., Springer,
  DOI `10.1007/978-1-4613-0041-0`.
-/

public section

namespace PaperLib.Field

section PMonomial

/-- The type of $p$-monomial degree multi-indices in $n$ variables,
$\mathrm{Fin}\;n \to \mathrm{Fin}\;p$. -/
abbrev PMonomialIndex (p n : ℕ) : Type := Fin n → Fin p

/-- The cardinality of `PMonomialIndex p n` is $p^n$. -/
theorem card_pMonomialIndex (p n : ℕ) : Fintype.card (PMonomialIndex p n) = p ^ n := by
  simp [PMonomialIndex]

/-- Evaluation of a $p$-monomial $m \in \mathrm{Mon}_p(n)$ on an $n$-tuple
$b : \mathrm{Fin}\;n \to R$, defined by $m(b) = \prod_{j < n} b_j^{m(j)}$. -/
@[expose] def pMonomialEval {R : Type*} [CommMonoid R] {p n : ℕ}
    (m : PMonomialIndex p n) (b : Fin n → R) : R :=
  ∏ j : Fin n, b j ^ (m j : ℕ)

/-- Definitional unfolding of `pMonomialEval` at the function level. -/
lemma pMonomialEval_def {R : Type*} [CommMonoid R] {p n : ℕ} :
    pMonomialEval (R := R) (p := p) (n := n) =
      fun m b ↦ ∏ j : Fin n, b j ^ (m j : ℕ) :=
  rfl

/-- Unfolding formula for `pMonomialEval m b`. -/
@[grind =]
theorem pMonomialEval_apply {R : Type*} [CommMonoid R] {p n : ℕ}
    (m : PMonomialIndex p n) (b : Fin n → R) :
    pMonomialEval m b = ∏ j : Fin n, b j ^ (m j : ℕ) :=
  rfl

/-- Evaluating the zero multi-index $0 \in \mathrm{PMonomialIndex}\;p\;n$ at any tuple $b$ yields
$1$. -/
@[simp, grind =]
theorem pMonomialEval_zero {R : Type*} [CommMonoid R] {p n : ℕ} [NeZero p] (b : Fin n → R) :
    pMonomialEval (0 : PMonomialIndex p n) b = 1 := by
  simp [pMonomialEval]

/-- Evaluating any $0$-variable $p$-monomial at a $0$-tuple yields $1$. -/
@[simp, grind =]
theorem pMonomialEval_empty {R : Type*} [CommMonoid R] {p : ℕ}
    (m : PMonomialIndex p 0) (b : Fin 0 → R) :
    pMonomialEval m b = 1 := by
  simp [pMonomialEval]

/-- Ring homomorphisms commute with $p$-monomial evaluation `pMonomialEval`. -/
@[simp, grind =]
theorem map_pMonomialEval {R S : Type*} [CommSemiring R] [CommSemiring S] {p n : ℕ}
    (f : R →+* S) (m : PMonomialIndex p n) (b : Fin n → R) :
    f (pMonomialEval m b) = pMonomialEval m (f ∘ b) := by
  simp [pMonomialEval, map_prod, map_pow]

/-- Splitting a $p$-monomial evaluation on `Fin.snoc b a` into `Fin.init m` on $b$ times the last
factor $a^{m(n)}$. -/
theorem pMonomialEval_snoc {R : Type*} [CommMonoid R] {p n : ℕ}
    (m : PMonomialIndex p (n + 1)) (b : Fin n → R) (a : R) :
    pMonomialEval m (Fin.snoc b a) =
      pMonomialEval (Fin.init m) b * a ^ (m (Fin.last n) : ℕ) := by
  simp [pMonomialEval, Fin.prod_univ_castSucc, Fin.init]

/-- The universal multivariate polynomial $\prod_{j < n} X_j^{m(j)} \in R[X_0, \dots, X_{n-1}]$
associated to a $p$-monomial degree multi-index $m : \mathrm{PMonomialIndex}\;p\;n$. -/
@[expose] noncomputable def pMonomialPoly {R : Type*} [CommSemiring R] {p n : ℕ}
    (m : PMonomialIndex p n) : MvPolynomial (Fin n) R :=
  ∏ j : Fin n, MvPolynomial.X j ^ (m j : ℕ)

/-- Definitional unfolding of `pMonomialPoly m`. -/
lemma pMonomialPoly_def {R : Type*} [CommSemiring R] {p n : ℕ}
    (m : PMonomialIndex p n) :
    pMonomialPoly (R := R) m = ∏ j : Fin n, MvPolynomial.X j ^ (m j : ℕ) :=
  rfl

/-- Evaluating `pMonomialPoly m` via `MvPolynomial.aeval` at $b$ yields `pMonomialEval m b`. -/
@[simp, grind =]
theorem aeval_pMonomialPoly {R S : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S] {p n : ℕ}
    (m : PMonomialIndex p n) (b : Fin n → S) :
    MvPolynomial.aeval b (pMonomialPoly (R := R) m) = pMonomialEval m b := by
  simp [pMonomialPoly, pMonomialEval, map_prod]

/-- Evaluating `pMonomialPoly m` via `MvPolynomial.eval` at $b$ yields `pMonomialEval m b`. -/
@[simp, grind =]
theorem eval_pMonomialPoly {R : Type*} [CommSemiring R] {p n : ℕ}
    (m : PMonomialIndex p n) (b : Fin n → R) :
    MvPolynomial.eval b (pMonomialPoly (R := R) m) = pMonomialEval m b := by
  simp [pMonomialPoly, pMonomialEval, map_prod]

/-- Euclidean division decomposition of an arbitrary monomial $\prod_{j < n} b_j^{e(j)}$ into a
$p$-th power times a $p$-monomial evaluation $m_{e \bmod p}(b)$. -/
theorem prod_pow_eq_pow_mul_pMonomialEval {R : Type*} [CommMonoid R] {p n : ℕ} [NeZero p]
    (b : Fin n → R) (e : Fin n → ℕ) :
    (∏ j : Fin n, b j ^ e j) =
      (∏ j : Fin n, b j ^ (e j / p)) ^ p *
        pMonomialEval (fun j : Fin n ↦ ⟨e j % p, Nat.mod_lt (e j) (NeZero.pos p)⟩) b := by
  rw [← Finset.prod_pow, pMonomialEval, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [← pow_mul, mul_comm _ p, ← pow_add, Nat.div_add_mod]

end PMonomial

section FrobeniusSubfield

open scoped IntermediateField

variable (F : Type*) [Field F] (p : ℕ) [ExpChar F p]

/-- The Frobenius subfield $F^p = \mathrm{im}(\mathrm{frobenius}\;F\;p) = \{x^p \mid x \in F\}$
of a field $F$ of exponential characteristic $p$. -/
@[expose] def frobeniusSubfield : Subfield F :=
  (frobenius F p).fieldRange

/-- Definitional unfolding of `PaperLib.Field.frobeniusSubfield F p` as
`(frobenius F p).fieldRange`. -/
theorem frobeniusSubfield_def : frobeniusSubfield F p = (frobenius F p).fieldRange := rfl

variable {F p}

/-- An element $x \in F$ belongs to `PaperLib.Field.frobeniusSubfield F p` if and only if
$x = y^p$ for some $y \in F$. -/
@[grind =]
theorem mem_frobeniusSubfield_iff {x : F} : x ∈ frobeniusSubfield F p ↔ ∃ y : F, y ^ p = x :=
  Iff.rfl

/-- Every $p$-th power $x^p$ in $F$ belongs to `PaperLib.Field.frobeniusSubfield F p`. -/
theorem pow_mem_frobeniusSubfield (x : F) : x ^ p ∈ frobeniusSubfield F p :=
  ⟨x, rfl⟩

/-- The Frobenius subfield $F^p$ equals the whole field $F$ if and only if the Frobenius
endomorphism `frobenius F p` is surjective. -/
@[simp, grind =]
theorem frobeniusSubfield_eq_top_iff :
    frobeniusSubfield F p = ⊤ ↔ Function.Surjective (frobenius F p) :=
  RingHom.fieldRange_eq_top_iff

variable (F p)

/-- For a subset $A \subseteq F$, `PaperLib.Field.frobeniusAdjoin F p A` is the intermediate field
$F^p(A)$ generated by $A$ over the Frobenius subfield $F^p$. -/
@[expose] def frobeniusAdjoin (A : Set F) : IntermediateField (frobeniusSubfield F p) F :=
  IntermediateField.adjoin (frobeniusSubfield F p) A

/-- Definitional unfolding of `PaperLib.Field.frobeniusAdjoin F p A`. -/
lemma frobeniusAdjoin_def (A : Set F) :
    frobeniusAdjoin F p A = IntermediateField.adjoin (frobeniusSubfield F p) A :=
  rfl

/-- Adjoining the empty set to $F^p$ yields the bottom intermediate field $F^p$. -/
@[simp, grind =]
theorem frobeniusAdjoin_empty : frobeniusAdjoin F p ∅ = ⊥ :=
  IntermediateField.adjoin_empty _ _

/-- For an $n$-tuple $b : \mathrm{Fin}\;n \to F$, `PaperLib.Field.pMonomialSpan F p b` is the
$F^p$-submodule of $F$ spanned by the $p^n$ $p$-monomial evaluations
$\{m(b) \mid m \in \mathrm{Mon}_p(n)\}$. -/
@[expose] def pMonomialSpan {n : ℕ} (b : Fin n → F) : Submodule (frobeniusSubfield F p) F :=
  Submodule.span (frobeniusSubfield F p)
    (Set.range fun m : PMonomialIndex p n ↦ pMonomialEval m b)

/-- Definitional unfolding of `PaperLib.Field.pMonomialSpan F p b`. -/
lemma pMonomialSpan_def {n : ℕ} (b : Fin n → F) :
    pMonomialSpan F p b =
      Submodule.span (frobeniusSubfield F p)
        (Set.range fun m : PMonomialIndex p n ↦ pMonomialEval m b) :=
  rfl

/- Instance safety: targets the `Prop`-valued class `IsPurelyInseparable` with concrete head
argument `↥(frobeniusSubfield F p)` determining `(F, p)`, so it is proof-irrelevant (diamond-free)
and cannot trigger synthesis loops. -/
/-- The extension $F / F^p$ is purely inseparable. -/
@[expose] instance isPurelyInseparable_frobeniusSubfield :
    IsPurelyInseparable (frobeniusSubfield F p) F := by
  have : ExpChar (frobeniusSubfield F p) p := Subfield.expChar (frobeniusSubfield F p) p
  rw [isPurelyInseparable_iff_pow_mem (frobeniusSubfield F p) p]
  intro x
  exact ⟨1, ⟨x ^ p, pow_mem_frobeniusSubfield x⟩, by rw [pow_one]; rfl⟩

/- Instance safety: targets the `Prop`-valued class `IsPurelyInseparable.HasExponent` with concrete
head argument `↥(frobeniusSubfield F p)` determining `(F, p)`, so it is proof-irrelevant
(diamond-free) and cannot trigger synthesis loops. -/
/-- The purely inseparable extension $F / F^p$ has finite inseparability exponent, witnessed by
$e = 1$ since $x^{p^1} = x^p \in F^p$ for every $x \in F$. -/
@[expose] instance instHasExponentFrobeniusSubfield :
    IsPurelyInseparable.HasExponent (frobeniusSubfield F p) F := by
  have : ExpChar (frobeniusSubfield F p) p := Subfield.expChar (frobeniusSubfield F p) p
  rw [IsPurelyInseparable.hasExponent_iff' (frobeniusSubfield F p) F p]
  exact ⟨1, fun x ↦ ⟨⟨x ^ p, pow_mem_frobeniusSubfield x⟩, by rw [pow_one]; rfl⟩⟩

/-- The inseparability exponent of $F$ over its Frobenius subfield $F^p$ is at most $1$. -/
theorem exponent_frobeniusSubfield_le_one :
    IsPurelyInseparable.exponent (frobeniusSubfield F p) F ≤ 1 := by
  have : ExpChar (frobeniusSubfield F p) p := Subfield.expChar (frobeniusSubfield F p) p
  by_contra! h
  obtain ⟨a, ha⟩ := IsPurelyInseparable.exponent_min' (K := frobeniusSubfield F p) (L := F) p h
  exact ha ⟨⟨a ^ p, pow_mem_frobeniusSubfield a⟩, by rw [pow_one]; rfl⟩

/- Instance safety: targets the `Prop`-valued class `Algebra.IsAlgebraic` with concrete head
argument `↥(frobeniusSubfield F p)` determining `(F, p)`, so it is proof-irrelevant (diamond-free)
and cannot trigger synthesis loops. -/
/-- The extension $F / F^p$ is algebraic. -/
@[expose] instance isAlgebraic_frobeniusSubfield :
    Algebra.IsAlgebraic (frobeniusSubfield F p) F :=
  IsPurelyInseparable.isAlgebraic (frobeniusSubfield F p) F

/-- Since $F / F^p$ is algebraic, the underlying $F^p$-subalgebra of the intermediate field
$F^p(A)$ coincides with `Algebra.adjoin (PaperLib.Field.frobeniusSubfield F p) A`. -/
@[simp, grind =]
lemma frobeniusAdjoin_toSubalgebra (A : Set F) :
    (frobeniusAdjoin F p A).toSubalgebra = Algebra.adjoin (frobeniusSubfield F p) A :=
  IntermediateField.adjoin_toSubalgebra A

variable {F p}

/-- The intermediate field $F^p(b_0, \dots, b_{n-1})$ coincides as an $F^p$-submodule of $F$ with
the $F^p$-linear span of the $p^n$ $p$-monomial evaluations $m(b)$. -/
theorem frobeniusAdjoin_range_toSubmodule_eq_pMonomialSpan {n : ℕ} (b : Fin n → F) :
    (frobeniusAdjoin F p (Set.range b)).toSubalgebra.toSubmodule = pMonomialSpan F p b := by
  have : NeZero p := ⟨expChar_ne_zero F p⟩
  rw [frobeniusAdjoin_toSubalgebra]
  apply le_antisymm
  · rintro x hx
    rw [Subalgebra.mem_toSubmodule, Algebra.adjoin_range_eq_range_aeval] at hx
    rcases hx with ⟨P, rfl⟩
    rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, P.as_sum, map_sum]
    refine Submodule.sum_mem _ fun d _ ↦ ?_
    rw [MvPolynomial.aeval_monomial, Finsupp.prod_of_support_subset _
      (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _),
      prod_pow_eq_pow_mul_pMonomialEval (p := p) b d]
    let c : frobeniusSubfield F p :=
      P.coeff d * ⟨(∏ j : Fin n, b j ^ (d j / p)) ^ p, pow_mem_frobeniusSubfield _⟩
    have hc : (algebraMap (frobeniusSubfield F p) F) (P.coeff d) *
        ((∏ j : Fin n, b j ^ (d j / p)) ^ p *
          pMonomialEval (fun j : Fin n ↦ ⟨d j % p, Nat.mod_lt (d j) (NeZero.pos p)⟩) b) =
        c • pMonomialEval (fun j : Fin n ↦ ⟨d j % p, Nat.mod_lt (d j) (NeZero.pos p)⟩) b :=
      (mul_assoc (P.coeff d : F) _ _).symm
    rw [hc]
    exact Submodule.smul_mem _ c (Submodule.subset_span ⟨_, rfl⟩)
  · rw [pMonomialSpan, Submodule.span_le]
    rintro _ ⟨m, rfl⟩
    dsimp only
    rw [SetLike.mem_coe, Subalgebra.mem_toSubmodule, pMonomialEval_apply]
    exact Subalgebra.prod_mem _ fun j _ ↦
      Subalgebra.pow_mem _ (Algebra.subset_adjoin (Set.mem_range_self j)) _

/-- An element $t \in F$ belongs to the intermediate field $F^p(b_0, \dots, b_{n-1})$ if and only
if $t$ belongs to the $F^p$-submodule `PaperLib.Field.pMonomialSpan F p b` spanned by the
$p$-monomials $m(b)$. -/
lemma mem_frobeniusAdjoin_range_iff_mem_pMonomialSpan {n : ℕ} {b : Fin n → F} {t : F} :
    t ∈ frobeniusAdjoin F p (Set.range b) ↔ t ∈ pMonomialSpan F p b := by
  rw [← frobeniusAdjoin_range_toSubmodule_eq_pMonomialSpan]
  rfl

/-- An element $t \in F$ belongs to $F^p(b_0, \dots, b_{n-1})$ if and only if $t$ can be written as
$\sum_{m \in \mathrm{Mon}_p(n)} c(m)^p \cdot m(b)$ for some coefficient family
$c : \mathrm{PMonomialIndex}\;p\;n \to F$. -/
theorem mem_frobeniusAdjoin_range_iff_exists_sum_pow_mul_pMonomialEval {n : ℕ}
    {b : Fin n → F} {t : F} :
    t ∈ frobeniusAdjoin F p (Set.range b) ↔
      ∃ c : PMonomialIndex p n → F,
        t = ∑ m : PMonomialIndex p n, (c m) ^ p * pMonomialEval m b := by
  classical
  rw [mem_frobeniusAdjoin_range_iff_mem_pMonomialSpan, pMonomialSpan,
    Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨r, rfl⟩
    choose c hc using fun m : PMonomialIndex p n ↦ (r m).property
    refine ⟨c, Finset.sum_congr rfl fun m _ ↦ ?_⟩
    rw [Subsemiring.smul_def, ← hc m, frobenius_def, smul_eq_mul]
  · rintro ⟨c, rfl⟩
    refine ⟨fun m ↦ ⟨(c m) ^ p, pow_mem_frobeniusSubfield (c m)⟩, ?_⟩
    rfl

/-- For any finite subset $S \subseteq F$, the intermediate field $F^p(S)$ is finite-dimensional
over the Frobenius subfield $F^p$. -/
theorem finiteDimensional_frobeniusAdjoin_of_finite {S : Set F} (hS : S.Finite) :
    FiniteDimensional (frobeniusSubfield F p) (frobeniusAdjoin F p S) := by
  have : Finite S := hS.to_subtype
  exact IntermediateField.finiteDimensional_adjoin fun x _ ↦
    IsPurelyInseparable.isIntegral' (frobeniusSubfield F p) x

/-- For any $n$-tuple $b : \mathrm{Fin}\;n \to F$, the intermediate field
$F^p(\mathrm{range}\;b)$ is finite-dimensional over $F^p$. -/
@[expose] instance instFiniteDimensionalFrobeniusAdjoinRange {n : ℕ} (b : Fin n → F) :
    FiniteDimensional (frobeniusSubfield F p) (frobeniusAdjoin F p (Set.range b)) :=
  finiteDimensional_frobeniusAdjoin_of_finite (Set.finite_range b)

end FrobeniusSubfield

section PBasis

open scoped IntermediateField
open Polynomial

variable (F : Type*) [Field F] (p : ℕ) [ExpChar F p]

/-- An $n$-tuple $b : \mathrm{Fin}\;n \to F$ is $p$-independent in $F$ if $(1 < p \lor n = 0)$ and
the $p^n$ $p$-monomials $m(b)$ are linearly independent over $F^p$ (so in characteristic zero,
where $p = 1$, only the empty $0$-tuple is $1$-independent). -/
@[expose] def IsPIndependent {n : ℕ} (b : Fin n → F) : Prop :=
  (1 < p ∨ n = 0) ∧
    LinearIndependent (frobeniusSubfield F p) (fun m : PMonomialIndex p n ↦ pMonomialEval m b)

/-- A subset $B \subseteq F$ is $p$-independent in $F$ if every finite injective tuple in $B$ is
$p$-independent in $F$. -/
@[expose] def IsPIndependentSet (B : Set F) : Prop :=
  ∀ (n : ℕ) (b : Fin n → F), Function.Injective b → Set.range b ⊆ B → IsPIndependent F p b

/-- A subset $B \subseteq F$ is a $p$-basis of $F$ if $B$ is $p$-independent in $F$ and
$F^p(B) = F$. -/
@[expose] def IsPBasis (B : Set F) : Prop :=
  IsPIndependentSet F p B ∧ frobeniusAdjoin F p B = ⊤

/-- An $n$-tuple $b : \mathrm{Fin}\;n \to F$ is a tuple $p$-basis of $F$ if $b$ is $p$-independent
in $F$ and $F^p(\mathrm{range}\;b) = F$. -/
@[expose] def IsTuplePBasis {n : ℕ} (b : Fin n → F) : Prop :=
  IsPIndependent F p b ∧ frobeniusAdjoin F p (Set.range b) = ⊤

variable {F p}

/-- Unfolding characterization of `PaperLib.Field.IsPIndependent F p b`. -/
@[grind =]
theorem isPIndependent_iff {n : ℕ} {b : Fin n → F} :
    IsPIndependent F p b ↔
      (1 < p ∨ n = 0) ∧
        LinearIndependent (frobeniusSubfield F p)
          (fun m : PMonomialIndex p n ↦ pMonomialEval m b) :=
  Iff.rfl

/-- In prime characteristic $p > 0$, an $n$-tuple $b : \mathrm{Fin}\;n \to F$ is $p$-independent in
$F$ if and only if its $p^n$ $p$-monomials are linearly independent over $F^p$. -/
@[grind =]
theorem isPIndependent_iff_linearIndependent [Fact p.Prime] {n : ℕ} {b : Fin n → F} :
    IsPIndependent F p b ↔
      LinearIndependent (frobeniusSubfield F p)
        (fun m : PMonomialIndex p n ↦ pMonomialEval m b) :=
  and_iff_right (Or.inl (Fact.out : p.Prime).one_lt)

/-- Unfolding characterization of `PaperLib.Field.IsPIndependentSet F p B`. -/
@[grind =]
theorem isPIndependentSet_iff {B : Set F} :
    IsPIndependentSet F p B ↔
      ∀ (n : ℕ) (b : Fin n → F), Function.Injective b → Set.range b ⊆ B → IsPIndependent F p b :=
  Iff.rfl

/-- Unfolding characterization of `PaperLib.Field.IsPBasis F p B`. -/
@[grind =]
theorem isPBasis_iff {B : Set F} :
    IsPBasis F p B ↔ IsPIndependentSet F p B ∧ frobeniusAdjoin F p B = ⊤ := Iff.rfl

/-- Unfolding characterization of `PaperLib.Field.IsTuplePBasis F p b`. -/
@[grind =]
theorem isTuplePBasis_iff {n : ℕ} {b : Fin n → F} :
    IsTuplePBasis F p b ↔ IsPIndependent F p b ∧ frobeniusAdjoin F p (Set.range b) = ⊤ := Iff.rfl

/-- Over any field $F$ of exponential characteristic $p$, an $n$-tuple $b : \mathrm{Fin}\;n \to F$
is $p$-independent in $F$ if and only if $(1 < p \lor n = 0)$ and
$[F^p(b_0, \dots, b_{n-1}) : F^p] = p^n$. -/
@[grind =]
theorem isPIndependent_iff_finrank_eq_pow_and {n : ℕ} {b : Fin n → F} :
    IsPIndependent F p b ↔
      (1 < p ∨ n = 0) ∧
        Module.finrank (frobeniusSubfield F p) (frobeniusAdjoin F p (Set.range b)) = p ^ n := by
  classical
  rw [isPIndependent_iff, linearIndependent_iff_card_eq_finrank_span, card_pMonomialIndex,
    Set.finrank, ← pMonomialSpan, ← frobeniusAdjoin_range_toSubmodule_eq_pMonomialSpan,
    @eq_comm _ (p ^ n)]
  rfl

/-- In prime characteristic $p > 0$, an $n$-tuple $b : \mathrm{Fin}\;n \to F$ is $p$-independent in
$F$ if and only if $[F^p(b_0, \dots, b_{n-1}) : F^p] = p^n$. -/
@[grind =]
theorem isPIndependent_iff_finrank_eq_pow [Fact p.Prime] {n : ℕ} {b : Fin n → F} :
    IsPIndependent F p b ↔
      Module.finrank (frobeniusSubfield F p) (frobeniusAdjoin F p (Set.range b)) = p ^ n :=
  isPIndependent_iff_finrank_eq_pow_and.trans (and_iff_right (Or.inl (Fact.out : p.Prime).one_lt))

/-- For any $n$-tuple $b : \mathrm{Fin}\;n \to F$, the degree $[F^p(b_0, \dots, b_{n-1}) : F^p]$ is
at most $p^n$. -/
theorem finrank_frobeniusAdjoin_range_le_pow {n : ℕ} (b : Fin n → F) :
    Module.finrank (frobeniusSubfield F p) (frobeniusAdjoin F p (Set.range b)) ≤ p ^ n := by
  have h : Module.finrank (frobeniusSubfield F p) (frobeniusAdjoin F p (Set.range b)) =
      Module.finrank (frobeniusSubfield F p) (pMonomialSpan F p b) := by
    rw [← frobeniusAdjoin_range_toSubmodule_eq_pMonomialSpan]
    rfl
  rw [h, pMonomialSpan, ← card_pMonomialIndex p n]
  exact finrank_range_le_card _

/-- Every empty $0$-tuple $b : \mathrm{Fin}\;0 \to F$ is $p$-independent in $F$. -/
lemma isPIndependent_empty (b : Fin 0 → F) : IsPIndependent F p b := by
  rw [isPIndependent_iff_finrank_eq_pow_and, Set.range_eq_empty, pow_zero, frobeniusAdjoin_empty,
    IntermediateField.finrank_bot]
  exact ⟨Or.inr rfl, rfl⟩

/-- For any intermediate field $L$ of $F / F^p$ and any $x \in F$, the simple extension $L(x) / L$
is finite-dimensional. -/
@[expose] instance instFiniteDimensionalAdjoinSimpleOfFrobeniusSubfield
    (L : IntermediateField (frobeniusSubfield F p) F) (x : F) :
    FiniteDimensional L L⟮x⟯ := by
  have : IsPurelyInseparable L F :=
    IsPurelyInseparable.tower_top (frobeniusSubfield F p) L F
  exact IntermediateField.adjoin.finiteDimensional (IsPurelyInseparable.isIntegral' L x)

/-- Unconditional cardinal tower formula for adjoining an element $a \in F$ to
`PaperLib.Field.frobeniusAdjoin F p S` over $F^p$. -/
theorem rank_frobeniusAdjoin_insert (S : Set F) (a : F) :
    Module.rank (frobeniusSubfield F p) (frobeniusAdjoin F p (insert a S)) =
      Module.rank (frobeniusSubfield F p) (frobeniusAdjoin F p S) *
        Module.rank (frobeniusAdjoin F p S) (frobeniusAdjoin F p S)⟮a⟯ := by
  let K := frobeniusSubfield F p
  let L := frobeniusAdjoin F p S
  have h_eq : frobeniusAdjoin F p (insert a S) = L⟮a⟯.restrictScalars K := by
    rw [frobeniusAdjoin, Set.insert_eq, Set.union_comm, ← IntermediateField.adjoin_adjoin_left]
    rfl
  rw [h_eq]
  exact (_root_.rank_mul_rank K L L⟮a⟯).symm

/-- Finite-degree tower formula for adjoining an element $a \in F$ to
`PaperLib.Field.frobeniusAdjoin F p S` over $F^p$ when $S \subseteq F$ is finite. -/
theorem finrank_frobeniusAdjoin_insert {S : Set F} (hS : S.Finite) (a : F) :
    Module.finrank (frobeniusSubfield F p) (frobeniusAdjoin F p (insert a S)) =
      Module.finrank (frobeniusSubfield F p) (frobeniusAdjoin F p S) *
        Module.finrank (frobeniusAdjoin F p S) (frobeniusAdjoin F p S)⟮a⟯ := by
  have : FiniteDimensional (frobeniusSubfield F p) (frobeniusAdjoin F p S) :=
    finiteDimensional_frobeniusAdjoin_of_finite hS
  let K := frobeniusSubfield F p
  let L := frobeniusAdjoin F p S
  have h_eq : frobeniusAdjoin F p (insert a S) = L⟮a⟯.restrictScalars K := by
    rw [frobeniusAdjoin, Set.insert_eq, Set.union_comm, ← IntermediateField.adjoin_adjoin_left]
    rfl
  rw [h_eq]
  exact (Module.finrank_mul_finrank K L L⟮a⟯).symm

/-- For an intermediate field $L$ of $F / F^p$ and $x \in L$, the simple extension $L(x)/L$ has
degree $1$. -/
lemma finrank_adjoin_simple_of_mem
    {L : IntermediateField (frobeniusSubfield F p) F} {x : F} (hx : x ∈ L) :
    Module.finrank L L⟮x⟯ = 1 := by
  have : L⟮x⟯ = ⊥ := IntermediateField.adjoin_simple_eq_bot_iff.mpr ⟨⟨x, hx⟩, rfl⟩
  rw [this, IntermediateField.finrank_bot]

/-- In prime characteristic $p$, for an intermediate field $L$ of $F / F^p$ and $x \notin L$, the
simple extension $L(x)/L$ has degree $p$. -/
lemma finrank_adjoin_simple_of_notMem [Fact p.Prime]
    {L : IntermediateField (frobeniusSubfield F p) F} {x : F} (hx : x ∉ L) :
    Module.finrank L L⟮x⟯ = p := by
  have : ExpChar L p := IntermediateField.expChar' L p
  have : IsPurelyInseparable L F :=
    IsPurelyInseparable.tower_top (frobeniusSubfield F p) L F
  have hx_int : IsIntegral L x := IsPurelyInseparable.isIntegral' L x
  rw [IntermediateField.adjoin.finrank hx_int]
  obtain ⟨k, y, hmin⟩ := IsPurelyInseparable.minpoly_eq_X_pow_sub_C L p x
  have hdeg : (minpoly L x).natDegree = p ^ k := by
    rw [hmin, natDegree_X_pow_sub_C]
  have hdvd :
      minpoly L x ∣ X ^ p - C ⟨x ^ p, L.algebraMap_mem ⟨x ^ p, pow_mem_frobeniusSubfield x⟩⟩ := by
    refine minpoly.dvd L x ?_
    simp [aeval_def, eval₂_sub, eval₂_X_pow, eval₂_C]
  have hle : p ^ k ≤ p := by
    rw [← hdeg]
    refine (natDegree_le_of_dvd hdvd ?_).trans ?_
    · exact (monic_X_pow_sub_C _ (Fact.out : p.Prime).ne_zero).ne_zero
    · rw [natDegree_X_pow_sub_C]
  have hk_ne_zero : k ≠ 0 := by
    rintro rfl
    rw [pow_zero, pow_one] at hmin
    have hx_eq : x = y := by
      have h0 := minpoly.aeval L x
      rw [hmin, map_sub, aeval_X, aeval_C] at h0
      exact sub_eq_zero.mp h0
    exact hx (hx_eq ▸ y.property)
  have hk1 : k = 1 := by
    have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
    have hkl : k ≤ 1 := by
      by_contra! hgt
      have : p ^ 2 ≤ p ^ k := Nat.pow_le_pow_right hp1.le hgt
      have : p < p ^ 2 := by nlinarith
      omega
    omega
  rw [hdeg, hk1, pow_one]

/-- For any intermediate field $L$ of $F / F^p$ and any $x \in F$, the simple extension $L(x)/L$
has degree $1$ if $x \in L$ and $p$ if $x \notin L$. -/
theorem finrank_adjoin_simple_of_frobeniusSubfield [Fact p.Prime]
    (L : IntermediateField (frobeniusSubfield F p) F) (x : F) [Decidable (x ∈ L)] :
    Module.finrank L L⟮x⟯ = if x ∈ L then 1 else p := by
  split_ifs with hx
  · exact finrank_adjoin_simple_of_mem hx
  · exact finrank_adjoin_simple_of_notMem hx

/-- Single-element exchange for $p$-independence: for an $n$-tuple $b : \mathrm{Fin}\;n \to F$ and
$a \in F$, the $(n+1)$-tuple $\mathrm{Fin.snoc}\;b\;a$ is $p$-independent in $F$ if and only if $b$
is $p$-independent in $F$ and $a \notin F^p(\mathrm{range}\;b)$. -/
@[grind =]
theorem isPIndependent_snoc_iff [Fact p.Prime] {n : ℕ} {b : Fin n → F} {a : F} :
    IsPIndependent F p (Fin.snoc b a) ↔
      IsPIndependent F p b ∧ a ∉ frobeniusAdjoin F p (Set.range b) := by
  rw [isPIndependent_iff_finrank_eq_pow, isPIndependent_iff_finrank_eq_pow,
    Fin.range_snoc, finrank_frobeniusAdjoin_insert (Set.finite_range b)]
  have hle : Module.finrank (frobeniusSubfield F p) (frobeniusAdjoin F p (Set.range b)) ≤ p ^ n :=
    finrank_frobeniusAdjoin_range_le_pow b
  have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
  have hpn_pos : 0 < p ^ n := Nat.pos_of_ne_zero (pow_ne_zero n (Fact.out : p.Prime).ne_zero)
  by_cases ha : a ∈ frobeniusAdjoin F p (Set.range b)
  · rw [finrank_adjoin_simple_of_mem ha, mul_one]
    refine ⟨fun h ↦ False.elim ?_, fun h ↦ False.elim (h.2 ha)⟩
    have hlt : p ^ n < p ^ (n + 1) := pow_succ p n ▸ lt_mul_of_one_lt_right hpn_pos hp1
    omega
  · rw [finrank_adjoin_simple_of_notMem ha, pow_succ]
    exact ⟨fun h ↦ ⟨Nat.eq_of_mul_eq_mul_right (by omega) h, ha⟩, fun h ↦ by rw [h.1]⟩

/-- Prefix characterization of $p$-independence: an $n$-tuple $b : \mathrm{Fin}\;n \to F$ is
$p$-independent in $F$ if and only if for every $j < n$,
$b_j \notin F^p(\{b_k \mid k < j\})$. -/
theorem isPIndependent_iff_forall_notMem_frobeniusAdjoin_lt [Fact p.Prime]
    {n : ℕ} {b : Fin n → F} :
    IsPIndependent F p b ↔
      ∀ j : Fin n, b j ∉ frobeniusAdjoin F p (b '' {k : Fin n | k < j}) := by
  induction n with
  | zero =>
    exact ⟨fun _ j ↦ Fin.elim0 j, fun _ ↦ isPIndependent_empty b⟩
  | succ n ih =>
    conv_lhs => rw [← Fin.snoc_init_self b]
    rw [isPIndependent_snoc_iff, ih, Fin.forall_fin_succ']
    have h_init_range : Set.range (Fin.init b) = b '' {k : Fin (n + 1) | k < Fin.last n} := by
      ext x
      simp only [Set.mem_range, Fin.init_def, Set.mem_image, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨i, rfl⟩
        exact ⟨i.castSucc, Fin.castSucc_lt_last i, rfl⟩
      · rintro ⟨k, hk, rfl⟩
        obtain ⟨i, rfl⟩ := Fin.eq_castSucc_of_ne_last hk.ne
        exact ⟨i, rfl⟩
    rw [h_init_range]
    refine and_congr_left' (forall_congr' fun j ↦ ?_)
    have h_sub : Fin.init b '' {k : Fin n | k < j} =
        b '' {k : Fin (n + 1) | k < j.castSucc} := by
      ext x
      simp only [Set.mem_image, Set.mem_ofPred_eq, Fin.init_def]
      constructor
      · rintro ⟨k, hkj, rfl⟩
        exact ⟨k.castSucc, Fin.castSucc_lt_castSucc_iff.mpr hkj, rfl⟩
      · rintro ⟨k, hkj, rfl⟩
        have hk_ne : k ≠ Fin.last n := (hkj.trans (Fin.castSucc_lt_last j)).ne
        obtain ⟨i, rfl⟩ := Fin.eq_castSucc_of_ne_last hk_ne
        exact ⟨i, Fin.castSucc_lt_castSucc_iff.mp hkj, rfl⟩
    rw [h_sub, Fin.init_def]

/-- Symmetric exchange characterization of $p$-independence: an $n$-tuple
$b : \mathrm{Fin}\;n \to F$ is $p$-independent in $F$ if and only if for every $j < n$,
$b_j \notin F^p(\{b_k \mid k \ne j\})$. -/
theorem isPIndependent_iff_forall_notMem_frobeniusAdjoin_compl [Fact p.Prime]
    {n : ℕ} {b : Fin n → F} :
    IsPIndependent F p b ↔
      ∀ j : Fin n, b j ∉ frobeniusAdjoin F p (b '' {j}ᶜ) := by
  constructor
  · intro hb j hmem
    cases n with
    | zero => exact Fin.elim0 j
    | succ m =>
      have hfin := isPIndependent_iff_finrank_eq_pow.mp hb
      have h_ins : Set.range b = insert (b j) (b '' {j}ᶜ) := by
        ext x
        simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_image, Set.mem_compl_iff,
          Set.mem_singleton_iff]
        constructor
        · rintro ⟨k, rfl⟩
          rcases eq_or_ne k j with rfl | hne
          · exact Or.inl rfl
          · exact Or.inr ⟨k, hne, rfl⟩
        · rintro (rfl | ⟨k, -, rfl⟩)
          · exact ⟨j, rfl⟩
          · exact ⟨k, rfl⟩
      have h_range_sub : b '' {j}ᶜ = Set.range (b ∘ j.succAbove) := by
        ext x
        simp only [Set.mem_image, Set.mem_compl_iff, Set.mem_singleton_iff, Set.mem_range,
          Function.comp_apply]
        constructor
        · rintro ⟨k, hkj, rfl⟩
          obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hkj
          exact ⟨i, rfl⟩
        · rintro ⟨i, rfl⟩
          exact ⟨j.succAbove i, Fin.succAbove_ne j i, rfl⟩
      have hle :
          Module.finrank (frobeniusSubfield F p) (frobeniusAdjoin F p (b '' {j}ᶜ)) ≤ p ^ m := by
        rw [h_range_sub]
        exact finrank_frobeniusAdjoin_range_le_pow (b ∘ j.succAbove)
      rw [h_ins, finrank_frobeniusAdjoin_insert (Set.toFinite _),
        finrank_adjoin_simple_of_mem hmem, mul_one] at hfin
      have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
      have hpm_pos : 0 < p ^ m := Nat.pos_of_ne_zero (pow_ne_zero m (Fact.out : p.Prime).ne_zero)
      have hlt : p ^ m < p ^ (m + 1) := pow_succ p m ▸ lt_mul_of_one_lt_right hpm_pos hp1
      omega
  · intro h
    rw [isPIndependent_iff_forall_notMem_frobeniusAdjoin_lt]
    intro j hj
    refine h j (IntermediateField.adjoin.mono _ _ _ ?_ hj)
    exact Set.image_mono fun _ hk ↦ ne_of_lt hk

/-- Four-way equivalence of the characterizations of $p$-independence of an $n$-tuple
$b : \mathrm{Fin}\;n \to F$:
1. $F^p$-linear independence of the $p^n$ $p$-monomials $m(b)$
   (`PaperLib.Field.IsPIndependent F p b`),
2. $[F^p(b_0, \dots, b_{n-1}) : F^p] = p^n$,
3. symmetric exchange condition $\forall j,\; b_j \notin F^p(b(\{j\}^c))$,
4. prefix condition $\forall j,\; b_j \notin F^p(\{b_k \mid k < j\})$. -/
theorem isPIndependent_tfae [Fact p.Prime] {n : ℕ} (b : Fin n → F) :
    List.TFAE [
      IsPIndependent F p b,
      Module.finrank (frobeniusSubfield F p) (frobeniusAdjoin F p (Set.range b)) = p ^ n,
      ∀ j : Fin n, b j ∉ frobeniusAdjoin F p (b '' {j}ᶜ),
      ∀ j : Fin n, b j ∉ frobeniusAdjoin F p (b '' {k : Fin n | k < j})] := by
  tfae_have 1 ↔ 2 := isPIndependent_iff_finrank_eq_pow
  tfae_have 1 ↔ 3 := isPIndependent_iff_forall_notMem_frobeniusAdjoin_compl
  tfae_have 1 ↔ 4 := isPIndependent_iff_forall_notMem_frobeniusAdjoin_lt
  tfae_finish

/-- If $b : \mathrm{Fin}\;e \to F$ is a tuple $p$-basis of $F$, then $F$ is finite-dimensional over
its Frobenius subfield $F^p$. -/
theorem finite_frobeniusSubfield_of_isTuplePBasis {e : ℕ} {b : Fin e → F}
    (hb : IsTuplePBasis F p b) :
    Module.Finite (frobeniusSubfield F p) F := by
  have htop : pMonomialSpan F p b = ⊤ := by
    rw [← frobeniusAdjoin_range_toSubmodule_eq_pMonomialSpan, hb.2]
    rfl
  rw [Module.finite_def, ← htop, pMonomialSpan_def]
  exact Submodule.fg_span (Set.finite_range _)

/-- If $b : \mathrm{Fin}\;e \to F$ is a tuple $p$-basis of $F$, then $[F : F^p] = p^e$. -/
theorem finrank_frobeniusSubfield_eq_pow_of_isTuplePBasis {e : ℕ} {b : Fin e → F}
    (hb : IsTuplePBasis F p b) :
    Module.finrank (frobeniusSubfield F p) F = p ^ e := by
  have : Module.Finite (frobeniusSubfield F p) F := finite_frobeniusSubfield_of_isTuplePBasis hb
  have h1 := (isPIndependent_iff_finrank_eq_pow_and.mp hb.1).2
  rw [hb.2] at h1
  exact (LinearEquiv.finrank_eq IntermediateField.topEquiv.toLinearEquiv).symm.trans h1

/-- Restricting a $p$-independent $m$-tuple $b : \mathrm{Fin}\;m \to F$ along `Fin.castLE hnm`
for $n \le m$ yields a $p$-independent $n$-tuple. -/
theorem IsPIndependent.comp_castLE {n m : ℕ} (hnm : n ≤ m) {b : Fin m → F}
    (hb : IsPIndependent F p b) :
    IsPIndependent F p (b ∘ Fin.castLE hnm) := by
  rcases ‹ExpChar F p› with _ | ⟨hp⟩
  · have hm0 : m = 0 := hb.1.resolve_left (by omega)
    obtain rfl : n = 0 := by omega
    exact isPIndependent_empty _
  · have : Fact p.Prime := ⟨hp⟩
    rw [isPIndependent_iff_forall_notMem_frobeniusAdjoin_lt] at hb ⊢
    intro j hj
    refine hb (Fin.castLE hnm j) (IntermediateField.adjoin.mono _ _ _ ?_ hj)
    rintro x ⟨k, hkj, rfl⟩
    exact ⟨Fin.castLE hnm k, hkj, rfl⟩

/-- If the Frobenius endomorphism of $F$ is surjective, then every empty $0$-tuple
$b : \mathrm{Fin}\;0 \to F$ is a tuple $p$-basis of $F$. -/
theorem isTuplePBasis_empty_of_surjective_frobenius {b : Fin 0 → F}
    (hsurj : Function.Surjective (frobenius F p)) :
    IsTuplePBasis F p b := by
  refine ⟨isPIndependent_empty _, ?_⟩
  rw [eq_top_iff]
  rintro x -
  obtain ⟨y, hy⟩ := hsurj x
  exact IntermediateField.algebraMap_mem _ (⟨x, ⟨y, hy⟩⟩ : frobeniusSubfield F p)

/-- The $1$-tuple $(0)$ is not $p$-independent in $F$. -/
theorem not_isPIndependent_zero : ¬ IsPIndependent F p (fun _ : Fin 1 ↦ (0 : F)) := by
  rcases ‹ExpChar F p› with _ | ⟨hp⟩
  · intro h
    have := h.1
    omega
  · have : Fact p.Prime := ⟨hp⟩
    rw [isPIndependent_iff_forall_notMem_frobeniusAdjoin_lt]
    push Not
    exact ⟨0, zero_mem _⟩

/-- The $1$-tuple $(0)$ is not a tuple $p$-basis of $F$. -/
theorem not_isTuplePBasis_zero : ¬ IsTuplePBasis F p (fun _ : Fin 1 ↦ (0 : F)) :=
  fun h ↦ not_isPIndependent_zero h.1

/-- The empty set $\emptyset \subseteq F$ is $p$-independent in $F$. -/
theorem isPIndependentSet_empty : IsPIndependentSet F p (∅ : Set F) := by
  intro n b _ hb
  cases n with
  | zero => exact isPIndependent_empty b
  | succ m =>
    exfalso
    exact Set.notMem_empty (b 0) (hb (Set.mem_range_self 0))

/-- If the Frobenius endomorphism of $F$ is surjective, then the empty set
$\emptyset \subseteq F$ is a $p$-basis of $F$. -/
theorem isPBasis_empty_of_surjective_frobenius
    (hsurj : Function.Surjective (frobenius F p)) :
    IsPBasis F p (∅ : Set F) := by
  refine ⟨isPIndependentSet_empty, ?_⟩
  simpa using (isTuplePBasis_empty_of_surjective_frobenius (b := Fin.elim0) hsurj).2

/-- The singleton $\{0\} \subseteq F$ is not $p$-independent in $F$. -/
theorem not_isPIndependentSet_singleton_zero : ¬ IsPIndependentSet F p ({0} : Set F) := by
  intro h
  refine not_isPIndependent_zero (F := F) (p := p)
    (h 1 (fun _ ↦ 0) (fun i j _ ↦ Subsingleton.elim i j) ?_)
  rintro _ ⟨_, rfl⟩
  exact Set.mem_singleton 0

/-- The singleton $\{0\} \subseteq F$ is not a $p$-basis of $F$. -/
theorem not_isPBasis_singleton_zero : ¬ IsPBasis F p ({0} : Set F) :=
  fun h ↦ not_isPIndependentSet_singleton_zero h.1

end PBasis

section TauCetiBridges

/-- Over a perfect base field $k$ of exponential characteristic $p$, the underlying subfield of the
first Frobenius power intermediate field `TauCeti.frobeniusPowers k F p 1` coincides with
`PaperLib.Field.frobeniusSubfield F p`. -/
theorem frobeniusPowers_one_toSubfield (k F : Type*) [Field k] [Field F] [Algebra k F]
    (p : ℕ) [ExpChar k p] [PerfectRing k p] [ExpChar F p] :
    (TauCeti.frobeniusPowers k F p 1).toSubfield = frobeniusSubfield F p := by
  rw [TauCeti.frobeniusPowers_toSubfield k F p 1, frobeniusSubfield_def]
  congr 1
  rw [Subsingleton.elim
    (expChar_of_injective_algebraMap (algebraMap k F).injective p) ‹ExpChar F p›]
  exact iterateFrobenius_one F p

/-- In prime characteristic $p > 0$, an $n$-tuple $b : \mathrm{Fin}\;n \to F$ satisfies
`PaperLib.Field.IsPIndependent F p b` if and only if it satisfies `TauCeti.IsPIndependent p b`. -/
theorem isPIndependent_iff_tauCeti {F : Type*} [Field F] (p : ℕ) [Fact p.Prime]
    [ExpChar F p] {n : ℕ} (b : Fin n → F) :
    IsPIndependent F p b ↔ TauCeti.IsPIndependent p b := by
  rw [isPIndependent_iff_linearIndependent, TauCeti.isPIndependent_iff_fintype]
  rfl

/-- In prime characteristic $p > 0$, a subset $B \subseteq F$ satisfies
`PaperLib.Field.IsPIndependentSet F p B` if and only if its subtype inclusion satisfies
`TauCeti.IsPIndependent p ((↑) : B → F)`. -/
theorem isPIndependentSet_iff_tauCeti {F : Type*} [Field F] (p : ℕ) [Fact p.Prime]
    [ExpChar F p] (B : Set F) :
    IsPIndependentSet F p B ↔ TauCeti.IsPIndependent p ((↑) : B → F) := by
  constructor
  · intro hB
    rw [TauCeti.isPIndependent_iff_finset]
    intro s
    let e : s ≃ Fin (Fintype.card s) := Fintype.equivFin s
    let b : Fin (Fintype.card s) → F := fun i ↦ ((e.symm i).val : F)
    have hb : Function.Injective b :=
      Subtype.val_injective.comp (Subtype.val_injective.comp e.symm.injective)
    have hsub : Set.range b ⊆ B := by
      rintro _ ⟨i, rfl⟩
      exact (e.symm i).val.property
    have htau : TauCeti.IsPIndependent p b := (isPIndependent_iff_tauCeti p b).mp (hB _ b hb hsub)
    have hcomp : (fun i : s ↦ (i.val : F)) = b ∘ e := by
      funext i
      simp [b]
    rw [hcomp]
    exact (TauCeti.isPIndependent_equiv b e).mpr htau
  · intro hB n b hb hsub
    rw [isPIndependent_iff_tauCeti]
    let f : Fin n → B := fun i ↦ ⟨b i, hsub ⟨i, rfl⟩⟩
    have hf : Function.Injective f := fun i j hij ↦ hb (congrArg Subtype.val hij)
    exact hB.comp hf

/-- In prime characteristic $p > 0$, a subset $B \subseteq F$ satisfies
`PaperLib.Field.IsPBasis F p B` if and only if its subtype inclusion satisfies
`TauCeti.IsPBasis p ((↑) : B → F)`. -/
theorem isPBasis_iff_tauCeti {F : Type*} [Field F] (p : ℕ) [Fact p.Prime]
    [ExpChar F p] (B : Set F) :
    IsPBasis F p B ↔ TauCeti.IsPBasis p ((↑) : B → F) := by
  rw [isPBasis_iff, isPIndependentSet_iff_tauCeti,
    TauCeti.isPBasis_iff_isPIndependent_and_adjoin_eq_top, Subtype.range_coe_subtype]
  rfl

/-- In prime characteristic $p > 0$, an $n$-tuple $b : \mathrm{Fin}\;n \to F$ satisfies
`PaperLib.Field.IsTuplePBasis F p b` if and only if it satisfies `TauCeti.IsPBasis p b`. -/
theorem isTuplePBasis_iff_tauCeti {F : Type*} [Field F] (p : ℕ) [Fact p.Prime]
    [ExpChar F p] {n : ℕ} (b : Fin n → F) :
    IsTuplePBasis F p b ↔ TauCeti.IsPBasis p b := by
  rw [isTuplePBasis_iff, isPIndependent_iff_tauCeti,
    TauCeti.isPBasis_iff_isPIndependent_and_adjoin_eq_top]
  rfl

end TauCetiBridges

section CharZero

/-- In characteristic zero (`ExpChar K 1`), an $n$-tuple $b : \mathrm{Fin}\;n \to K$ is
$1$-independent in $K$ if and only if $n = 0$. -/
@[grind =]
theorem isPIndependent_one_iff (K : Type*) [Field K] [ExpChar K 1] {n : ℕ} {b : Fin n → K} :
    IsPIndependent K 1 b ↔ n = 0 := by
  refine ⟨fun h ↦ h.1.resolve_left (by omega), ?_⟩
  rintro rfl
  exact isPIndependent_empty b

end CharZero

section RatFunc

open Polynomial

/-- Over a prime field $\mathbb{F}_p$, the indeterminate $X \in \mathbb{F}_p(X)$ does not belong
to the Frobenius subfield $\mathbb{F}_p(X)^p$. -/
theorem X_notMem_frobeniusSubfield_ratFunc_zmod (p : ℕ) [Fact p.Prime] :
    (RatFunc.X : RatFunc (ZMod p)) ∉ frobeniusSubfield (RatFunc (ZMod p)) p := by
  rintro ⟨g, hg⟩
  have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hden : algebraMap (ZMod p)[X] (RatFunc (ZMod p)) g.denom ≠ 0 :=
    (map_ne_zero_iff _ (RatFunc.algebraMap_injective (ZMod p))).mpr g.denom_ne_zero
  have hge : (algebraMap (ZMod p)[X] (RatFunc (ZMod p)) g.num /
      algebraMap (ZMod p)[X] (RatFunc (ZMod p)) g.denom) ^ p =
      algebraMap (ZMod p)[X] (RatFunc (ZMod p)) X := by
    rw [RatFunc.num_div_denom g, RatFunc.algebraMap_X]
    exact hg
  rw [div_pow, div_eq_iff (pow_ne_zero p hden), ← map_pow, ← map_pow, ← map_mul] at hge
  have hpoly : g.num ^ p = X * g.denom ^ p := RatFunc.algebraMap_injective (ZMod p) hge
  have hd := congrArg Polynomial.natDegree hpoly
  rw [natDegree_pow, natDegree_mul X_ne_zero (pow_ne_zero p g.denom_ne_zero),
    natDegree_X, natDegree_pow] at hd
  have hmod := congrArg (· % p) hd
  simp only [Nat.mul_mod_right, Nat.add_mul_mod_self_left] at hmod
  have h1 : 1 % p = 1 := Nat.mod_eq_of_lt (by omega)
  omega

/-- Over a prime field $\mathbb{F}_p$, the $1$-tuple $(X)$ is $p$-independent in the rational
function field $\mathbb{F}_p(X)$. -/
theorem isPIndependent_X_ratFunc_zmod (p : ℕ) [Fact p.Prime] :
    IsPIndependent (RatFunc (ZMod p)) p ![RatFunc.X] := by
  have hsnoc : (![RatFunc.X] : Fin 1 → RatFunc (ZMod p)) = Fin.snoc Fin.elim0 RatFunc.X := by
    ext i; fin_cases i; rfl
  rw [hsnoc, isPIndependent_snoc_iff]
  refine ⟨isPIndependent_empty _, ?_⟩
  rw [Set.range_eq_empty, frobeniusAdjoin_empty]
  rintro ⟨⟨y, hy⟩, hy_eq⟩
  exact X_notMem_frobeniusSubfield_ratFunc_zmod p (hy_eq ▸ hy)

/-- Adjoining the indeterminate $X$ to the Frobenius subfield $\mathbb{F}_p(X)^p$ generates the
full rational function field $\mathbb{F}_p(X)$. -/
theorem frobeniusAdjoin_X_ratFunc_zmod_eq_top (p : ℕ) [Fact p.Prime] :
    frobeniusAdjoin (RatFunc (ZMod p)) p (Set.range ![RatFunc.X]) = ⊤ := by
  let L := frobeniusAdjoin (RatFunc (ZMod p)) p (Set.range ![RatFunc.X])
  rw [eq_top_iff]
  rintro r -
  have hX_mem : (RatFunc.X : RatFunc (ZMod p)) ∈ L :=
    IntermediateField.subset_adjoin _ _ ⟨0, rfl⟩
  have hpoly : ∀ f : (ZMod p)[X], algebraMap (ZMod p)[X] (RatFunc (ZMod p)) f ∈ L := by
    intro f
    induction f using Polynomial.induction_on' with
    | add f₁ f₂ ih₁ ih₂ =>
      rw [map_add]
      exact L.add_mem ih₁ ih₂
    | monomial n c =>
      rw [RatFunc.algebraMap_monomial]
      refine L.mul_mem ?_ (L.pow_mem hX_mem n)
      have hc : (RatFunc.C c : RatFunc (ZMod p)) ^ p = RatFunc.C c := by
        rw [← map_pow, ZMod.pow_card]
      exact L.algebraMap_mem ⟨RatFunc.C c, ⟨RatFunc.C c, hc⟩⟩
  rw [← RatFunc.num_div_denom r]
  exact L.div_mem (hpoly r.num) (hpoly r.denom)

/-- For every prime $p$, the $1$-tuple $(X)$ is a tuple $p$-basis of the rational function field
$\mathbb{F}_p(X)$. -/
theorem isTuplePBasis_X_ratFunc_zmod (p : ℕ) [Fact p.Prime] :
    IsTuplePBasis (RatFunc (ZMod p)) p ![RatFunc.X] :=
  ⟨isPIndependent_X_ratFunc_zmod p, frobeniusAdjoin_X_ratFunc_zmod_eq_top p⟩

/-- For every prime $p$, the singleton $\{X\} \subseteq \mathbb{F}_p(X)$ is $p$-independent in the
rational function field $\mathbb{F}_p(X)$. -/
theorem isPIndependentSet_singleton_X_ratFunc_zmod (p : ℕ) [Fact p.Prime] :
    IsPIndependentSet (RatFunc (ZMod p)) p ({RatFunc.X} : Set (RatFunc (ZMod p))) := by
  intro n b hinj hsub
  match n with
  | 0 => exact isPIndependent_empty b
  | 1 =>
    have hb : b = ![RatFunc.X] := by
      ext i
      fin_cases i
      exact Set.mem_singleton_iff.mp (hsub (Set.mem_range_self 0))
    rw [hb]
    exact isPIndependent_X_ratFunc_zmod p
  | m + 2 =>
    have h0 : b 0 = RatFunc.X := Set.mem_singleton_iff.mp (hsub (Set.mem_range_self 0))
    have h1 : b 1 = RatFunc.X := Set.mem_singleton_iff.mp (hsub (Set.mem_range_self 1))
    exact False.elim (Fin.zero_ne_one (hinj (h0.trans h1.symm)))

/-- For every prime $p$, the singleton $\{X\} \subseteq \mathbb{F}_p(X)$ forms a $p$-basis of the
rational function field $\mathbb{F}_p(X)$. -/
theorem isPBasis_singleton_X_ratFunc_zmod (p : ℕ) [Fact p.Prime] :
    IsPBasis (RatFunc (ZMod p)) p ({RatFunc.X} : Set (RatFunc (ZMod p))) := by
  refine ⟨isPIndependentSet_singleton_X_ratFunc_zmod p, ?_⟩
  have hrange : (Set.range (![RatFunc.X] : Fin 1 → RatFunc (ZMod p))) = {RatFunc.X} := by ext; simp
  rw [← hrange]
  exact frobeniusAdjoin_X_ratFunc_zmod_eq_top p

end RatFunc

section PPowSubfieldAndBasis

universe u

/-- The subfield $k^{p^n} \subseteq k$ consisting of $p^n$-th powers in a field $k$ of prime
characteristic $p$. -/
@[expose] noncomputable def pPowSubfield (k : Type u) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p]
    (n : ℕ) : Subfield k :=
  (iterateFrobenius k p n).fieldRange

/-- Membership in `PaperLib.Field.pPowSubfield k p n` holds if and only if $x$ is a $p^n$-th
power. -/
theorem mem_pPowSubfield_iff {k : Type u} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p]
    {n : ℕ} {x : k} :
    x ∈ pPowSubfield k p n ↔ ∃ y : k, y ^ (p ^ n) = x := by
  simp [pPowSubfield, iterateFrobenius_def]

/-- At exponent $1$, `PaperLib.Field.pPowSubfield k p 1` coincides with
`PaperLib.Field.frobeniusSubfield k p`. -/
theorem pPowSubfield_one_eq_frobeniusSubfield (k : Type u) [Field k] (p : ℕ) [Fact p.Prime]
    [CharP k p] : pPowSubfield k p 1 = frobeniusSubfield k p := by
  ext x
  simp [mem_pPowSubfield_iff, mem_frobeniusSubfield_iff]

/-- The ring isomorphism $k \simeq+* k^{p^n}$ given by $x \mapsto x^{p^n}$. -/
noncomputable def iterateFrobeniusEquivPPowSubfield (k : Type u) [Field k] (p : ℕ) [Fact p.Prime]
    [CharP k p] (n : ℕ) : k ≃+* pPowSubfield k p n :=
  RingEquiv.ofBijective
    ({ toFun := fun x ↦ ⟨iterateFrobenius k p n x, mem_pPowSubfield_iff.mpr ⟨x, by
        simp [iterateFrobenius_def]⟩⟩
       map_one' := Subtype.ext (map_one _)
       map_mul' := fun x y ↦ Subtype.ext (map_mul _ x y)
       map_zero' := Subtype.ext (map_zero _)
       map_add' := fun x y ↦ Subtype.ext (map_add _ x y) } : k →+* pPowSubfield k p n)
    ⟨fun _ _ h ↦ (iterateFrobenius k p n).injective (congrArg Subtype.val h),
     fun ⟨_, hy⟩ ↦ by
       obtain ⟨x, rfl⟩ := mem_pPowSubfield_iff.mp hy
       exact ⟨x, Subtype.ext (by simp [iterateFrobenius_def])⟩⟩

/-- Evaluation of `PaperLib.Field.iterateFrobeniusEquivPPowSubfield k p n` on $x \in k$ equals
$x^{p^n}$ in $k$. -/
@[simp, grind =]
theorem coe_iterateFrobeniusEquivPPowSubfield_apply (k : Type u) [Field k] (p : ℕ) [Fact p.Prime]
    [CharP k p] (n : ℕ) (x : k) :
    (iterateFrobeniusEquivPPowSubfield k p n x : k) = x ^ (p ^ n) := by
  simp [iterateFrobeniusEquivPPowSubfield, iterateFrobenius_def]

/-- Applying $(\cdot)^{p^n}$ to the inverse of
`PaperLib.Field.iterateFrobeniusEquivPPowSubfield k p n` recovers the underlying element of
$k^{p^n}$. -/
@[simp, grind =]
theorem iterateFrobeniusEquivPPowSubfield_symm_pow (k : Type u) [Field k] (p : ℕ) [Fact p.Prime]
    [CharP k p] (n : ℕ) (x : pPowSubfield k p n) :
    ((iterateFrobeniusEquivPPowSubfield k p n).symm x) ^ (p ^ n) = (x : k) := by
  simpa only [coe_iterateFrobeniusEquivPPowSubfield_apply] using
    congrArg Subtype.val ((iterateFrobeniusEquivPPowSubfield k p n).apply_symm_apply x)

/-- Monomials supported on `S : Set k` with all exponents strictly less than `q`. -/
abbrev PMonomial {k : Type u} (S : Set k) (q : ℕ) : Type u :=
  {m : S →₀ ℕ // ∀ b : S, m b < q}

/-- Value of a bounded monomial `m : PMonomial S q` in `k`. -/
@[expose] def evalPMonomial {k : Type u} [CommSemiring k] {S : Set k} {q : ℕ}
    (m : PMonomial S q) : k :=
  m.val.prod fun b e ↦ (b : k) ^ e

/-- Definitional unfolding of `PaperLib.Field.evalPMonomial`. -/
theorem evalPMonomial_def {k : Type u} [CommSemiring k] {S : Set k} {q : ℕ}
    (m : PMonomial S q) : evalPMonomial m = m.val.prod fun b e ↦ (b : k) ^ e := rfl

/-- Evaluating the zero bounded monomial yields $1$. -/
@[simp]
theorem evalPMonomial_zero {k : Type u} [CommSemiring k] {S : Set k} {q : ℕ} (hq : 0 < q) :
    evalPMonomial (⟨0, fun _ ↦ hq⟩ : PMonomial S q) = 1 := by
  simp [evalPMonomial]

section PPowCharacterization

variable {k : Type u} [Field k] {p : ℕ} [hp : Fact p.Prime] [CharP k p]

private lemma prod_smul_finsupp {α R : Type*} [CommMonoid R] (f : α →₀ ℕ) (n : ℕ) (g : α → R) :
    (n • f).prod (fun a e ↦ g a ^ e) = (f.prod fun a e ↦ g a ^ e) ^ n := by
  classical
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [Finsupp.prod, Finsupp.prod, Finsupp.support_smul_eq hn, ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun a _ ↦ ?_
    simp only [smul_apply, smul_eq_mul, mul_comm n (f a), pow_mul]

private lemma finsuppProd_divMod_eq {ι R : Type*} [CommMonoid R] (f : ι → R)
    (e : ι →₀ ℕ) (N : ℕ) :
    (e.prod fun b n ↦ f b ^ n) =
      ((e.mapRange (· / N) (Nat.zero_div N)).prod fun b n ↦ f b ^ n) ^ N *
        ((e.mapRange (· % N) (Nat.zero_mod N)).prod fun b n ↦ f b ^ n) := by
  have hq : ((e.mapRange (· / N) (Nat.zero_div N)).prod fun b n ↦ f b ^ n) ^ N =
      (e.mapRange (· / N) (Nat.zero_div N)).prod fun b n ↦ f b ^ (N * n) := by
    simp only [Finsupp.prod, ← Finset.prod_pow]
    exact Finset.prod_congr rfl fun _ _ ↦ by rw [← pow_mul, mul_comm]
  rw [hq, Finsupp.prod_of_support_subset _ Finsupp.support_mapRange _ (fun _ _ ↦ by simp),
    Finsupp.prod_of_support_subset _ Finsupp.support_mapRange _ (fun _ _ ↦ by simp),
    ← Finset.prod_mul_distrib]
  exact (Finset.prod_congr rfl fun b _ ↦ by
    simp only [Finsupp.mapRange_apply, ← pow_add, Nat.div_add_mod]).symm

private lemma adjoin_pPowSubfield_one_eq_span_bounded (B : Set k) :
    (IntermediateField.adjoin (pPowSubfield k p 1) B).toSubmodule =
      Submodule.span (pPowSubfield k p 1) (Set.range fun m : PMonomial B p ↦ evalPMonomial m) := by
  have halg : (IntermediateField.adjoin (pPowSubfield k p 1) B).toSubalgebra =
      Algebra.adjoin (pPowSubfield k p 1) B :=
    IntermediateField.adjoin_toSubalgebra_of_isAlgebraic fun x _ ↦
      ⟨Polynomial.X ^ p -
        Polynomial.C ⟨x ^ p, mem_pPowSubfield_iff.mpr ⟨x, by simp⟩⟩,
        Polynomial.X_pow_sub_C_ne_zero hp.out.pos _, by simp [Subfield.algebraMap_ofSubfield]⟩
  change (IntermediateField.adjoin (pPowSubfield k p 1) B).toSubalgebra.toSubmodule = _
  rw [halg, Algebra.adjoin_eq_span]
  refine le_antisymm (Submodule.span_le.mpr fun x hx ↦ ?_) (Submodule.span_mono ?_)
  · classical
    obtain ⟨e, rfl⟩ : ∃ e : B →₀ ℕ, (e.prod fun b n ↦ (b : k) ^ n) = x :=
      Submonoid.closure_induction (hx := hx)
        (fun b hb ↦ ⟨Finsupp.single ⟨b, hb⟩ 1, by simp⟩) ⟨0, by simp⟩
        (fun _ _ _ _ ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ↦ ⟨e₁ + e₂, by
          rw [Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _), he₁, he₂]⟩)
    rw [finsuppProd_divMod_eq Subtype.val e p]
    exact Submodule.smul_mem _
      (⟨_, mem_pPowSubfield_iff.mpr
        ⟨(e.mapRange (· / p) (Nat.zero_div p)).prod fun b n ↦ (b : k) ^ n, by simp⟩⟩ :
          pPowSubfield k p 1)
      (Submodule.subset_span ⟨⟨e.mapRange (· % p) (Nat.zero_mod p),
        fun _ ↦ by simp [Nat.mod_lt _ hp.out.pos]⟩, rfl⟩)
  · rintro _ ⟨m, rfl⟩
    exact Submonoid.prod_mem _ fun b _ ↦ pow_mem (Submonoid.subset_closure b.property) _

/-- `Finsupp`-monomial characterization of `PaperLib.Field.IsPIndependentSet` over
`PaperLib.Field.pPowSubfield k p 1`. -/
theorem isPIndependentSet_iff_linearIndependent_pPow (S : Set k) :
    IsPIndependentSet k p S ↔
      LinearIndependent (pPowSubfield k p 1) (fun m : PMonomial S p ↦ evalPMonomial m) := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have hsub : ∀ {n : ℕ} {f : PMonomialIndex p n → k},
      LinearIndependent (frobeniusSubfield k p) f ↔ LinearIndependent (pPowSubfield k p 1) f := by
    intro n f; rw [pPowSubfield_one_eq_frobeniusSubfield]
  constructor
  · intro hS; rw [linearIndependent_iff']; intro s g hsum e he; classical
    let U : Finset S := s.biUnion fun d ↦ d.val.support
    let embF : Fin U.card ↪ S := (U.equivFin.symm.toEmbedding).trans (Function.Embedding.subtype _)
    let bTuple : Fin U.card → k := fun j ↦ (embF j).val
    have hli_tuple := hsub.mp (isPIndependent_iff_linearIndependent.mp
      (hS U.card bTuple (Subtype.val_injective.comp embF.injective)
        (by rintro _ ⟨j, rfl⟩; exact (embF j).property)))
    let liftM : {d // d ∈ s} → PMonomialIndex p U.card :=
      fun d j ↦ ⟨d.val.val (embF j), d.val.property (embF j)⟩
    have hlift_prod : ∀ d : {d // d ∈ s},
        pMonomialEval (liftM d) bTuple = evalPMonomial d.val := fun d ↦ by
      have hsupp : d.val.val.support ⊆ U :=
        fun x hx ↦ Finset.mem_biUnion.mpr ⟨d.val, d.property, hx⟩
      rw [evalPMonomial_def,
        Finsupp.prod_of_support_subset d.val.val hsupp _ (fun _ _ ↦ pow_zero _),
        pMonomialEval_apply]
      exact Finset.prod_bij (fun j _ ↦ embF j) (fun j _ ↦ (U.equivFin.symm j).property)
        (fun _ _ _ _ h ↦ embF.injective h)
        (fun x hxU ↦ ⟨U.equivFin ⟨x, hxU⟩, Finset.mem_univ _, by simp [embF]⟩) (fun _ _ ↦ rfl)
    have hlift_inj : Function.Injective liftM := fun d₁ d₂ h ↦ Subtype.ext <| Subtype.ext <|
      Finsupp.ext fun x ↦ by
        by_cases hxU : x ∈ U
        · simpa [liftM, embF] using congrArg Fin.val (congrFun h (U.equivFin ⟨x, hxU⟩))
        · have hx₁ : x ∉ d₁.val.val.support :=
          fun hx ↦ hxU (Finset.mem_biUnion.mpr ⟨d₁.val, d₁.property, hx⟩)
          have hx₂ : x ∉ d₂.val.val.support :=
            fun hx ↦ hxU (Finset.mem_biUnion.mpr ⟨d₂.val, d₂.property, hx⟩)
          rw [Finsupp.notMem_support_iff.mp hx₁, Finsupp.notMem_support_iff.mp hx₂]
    have hli_sub : LinearIndependent (pPowSubfield k p 1)
        (fun d : {d // d ∈ s} ↦ evalPMonomial d.val) := by
      simpa only [Function.comp_def, hlift_prod] using hli_tuple.comp liftM hlift_inj
    exact linearIndependent_iff'.mp hli_sub Finset.univ (fun d ↦ g d.val)
      (by rw [Finset.univ_eq_attach, Finset.sum_attach s fun d ↦ g d • evalPMonomial d]; exact hsum)
      ⟨e, he⟩ (Finset.mem_univ _)
  · intro hli n b hb_inj hb_sub
    refine isPIndependent_iff_linearIndependent.mpr (hsub.mpr ?_)
    let emb : Fin n ↪ S := ⟨fun j ↦ ⟨b j, hb_sub (Set.mem_range_self j)⟩,
      fun _ _ h ↦ hb_inj (congrArg Subtype.val h)⟩
    let toBounded : PMonomialIndex p n → PMonomial S p := fun m ↦
      ⟨(Finsupp.equivFunOnFinite.symm fun j ↦ (m j : ℕ)).embDomain emb, fun x ↦ by
        classical
        by_cases hx : x ∈ Set.range emb
        · obtain ⟨j, rfl⟩ := hx; rw [Finsupp.embDomain_apply_self]; simp
        · rw [Finsupp.embDomain_of_notMem_range]; exacts [hp.out.pos, hx]⟩
    have hto_inj : Function.Injective toBounded := fun _ _ h ↦ funext fun j ↦ Fin.ext <| by
      simpa [toBounded] using congrArg (fun e : PMonomial S p ↦ e.val (emb j)) h
    have hcomp : (fun m : PMonomialIndex p n ↦ pMonomialEval m b) =
        (fun e : PMonomial S p ↦ evalPMonomial e) ∘ toBounded := by
      ext m; dsimp only [Function.comp_apply, toBounded]
      rw [evalPMonomial_def, Finsupp.prod_embDomain,
        Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _),
        pMonomialEval_apply]
      exact Finset.prod_congr rfl fun j _ ↦ by simp; rfl
    rw [hcomp]; exact hli.comp toBounded hto_inj

/-- Bounded-monomial basis characterization of `PaperLib.Field.IsPBasis` over
`PaperLib.Field.pPowSubfield k p 1`. -/
theorem isPBasis_iff_pPow (B : Set k) :
    IsPBasis k p B ↔
      LinearIndependent (pPowSubfield k p 1) (fun m : PMonomial B p ↦ evalPMonomial m) ∧
        Submodule.span (pPowSubfield k p 1)
          (Set.range fun m : PMonomial B p ↦ evalPMonomial m) = ⊤ := by
  have hadj : frobeniusAdjoin k p B = ⊤ ↔ IntermediateField.adjoin (pPowSubfield k p 1) B = ⊤ := by
    rw [frobeniusAdjoin_def, pPowSubfield_one_eq_frobeniusSubfield]
  have hspan : IntermediateField.adjoin (pPowSubfield k p 1) B = ⊤ ↔
      Submodule.span (pPowSubfield k p 1)
        (Set.range fun m : PMonomial B p ↦ evalPMonomial m) = ⊤ := by
    rw [← adjoin_pPowSubfield_one_eq_span_bounded]
    exact ⟨fun h ↦ by rw [h]; rfl, fun h ↦ IntermediateField.ext fun x ↦ ⟨fun _ ↦ trivial,
      fun _ ↦ by
      change x ∈ (IntermediateField.adjoin (pPowSubfield k p 1) B).toSubmodule; rw [h]; trivial⟩⟩
  rw [isPBasis_iff, isPIndependentSet_iff_linearIndependent_pPow, hadj, hspan]

variable (k p) in
/-- Every field `k` of prime characteristic `p` admits a `p`-basis `B ⊆ k`. -/
theorem exists_isPBasis : ∃ B : Set k, IsPBasis k p B :=
  let ⟨B, hB⟩ := TauCeti.exists_isPBasis p k
  ⟨B, (isPBasis_iff_tauCeti p B).mpr hB⟩

private theorem exists_basis_pPow_aux {B : Set k} (hB : IsPBasis k p B) (n : ℕ) :
    ∃ b : Module.Basis (PMonomial B (p ^ n)) (pPowSubfield k p n) k,
      ∀ m, b m = evalPMonomial m := by
  classical
  obtain ⟨hB_li, hB_sp⟩ := (isPBasis_iff_pPow B).mp hB
  induction n with
  | zero =>
    have hli : LinearIndependent (pPowSubfield k p 0)
        (fun m : PMonomial B (p ^ 0) ↦ evalPMonomial m) := by
      rw [linearIndependent_iff']
      intro s g hsum m hm
      have hm0 : m.val = 0 := by ext b; exact Nat.lt_one_iff.mp (by simpa using m.property b)
      have hs_eq : s = {m} := Finset.Subset.antisymm (fun n _ ↦ by
        simp only [Finset.mem_singleton]
        apply Subtype.ext; ext b
        have hn0 : n.val b = 0 := Nat.lt_one_iff.mp (by simpa using n.property b)
        rw [hn0, hm0]; rfl)
        (Finset.singleton_subset_iff.mpr hm)
      rw [hs_eq, Finset.sum_singleton] at hsum
      have hev : evalPMonomial m = 1 := by simp [evalPMonomial, hm0]
      rw [hev, Algebra.smul_def, mul_one] at hsum
      exact (algebraMap (pPowSubfield k p 0) k).injective (by simpa using hsum)
    have hsp : ⊤ ≤ Submodule.span (pPowSubfield k p 0)
        (Set.range (fun m : PMonomial B (p ^ 0) ↦ evalPMonomial m)) := by
      rw [top_le_iff, eq_top_iff]
      intro x _
      have hx : x ∈ pPowSubfield k p 0 := mem_pPowSubfield_iff.mpr ⟨x, by simp⟩
      have h1 : (1 : k) = evalPMonomial (⟨0, fun _ ↦ by simp⟩ : PMonomial B (p ^ 0)) := by
        simp [evalPMonomial]
      have : x = (⟨x, hx⟩ : pPowSubfield k p 0) •
          evalPMonomial (⟨0, fun _ ↦ by simp⟩ : PMonomial B (p ^ 0)) := by
        rw [← h1, Algebra.smul_def, mul_one]; rfl
      rw [this]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
    exact ⟨Module.Basis.mk hli hsp, fun m ↦ Module.Basis.mk_apply hli hsp m⟩
  | succ n ih =>
    obtain ⟨bn, hbn⟩ := ih
    have hle : pPowSubfield k p (n + 1) ≤ pPowSubfield k p n := fun x hx ↦ by
      obtain ⟨y, rfl⟩ := mem_pPowSubfield_iff.mp hx
      exact mem_pPowSubfield_iff.mpr ⟨y ^ p, by rw [← pow_mul, mul_comm p, ← pow_succ]⟩
    let _ : Algebra (pPowSubfield k p (n + 1)) (pPowSubfield k p n) :=
      (Subfield.inclusion hle).toAlgebra
    have : IsScalarTower (pPowSubfield k p (n + 1)) (pPowSubfield k p n) k :=
      IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    let φn : k ≃+* pPowSubfield k p n := iterateFrobeniusEquivPPowSubfield k p n
    let v_mid : PMonomial B p → pPowSubfield k p n := fun m ↦ φn (evalPMonomial m)
    have hmid_li : LinearIndependent (pPowSubfield k p (n + 1)) v_mid := by
      rw [linearIndependent_iff']
      intro s g hsum m hm
      choose r hr using fun t : PMonomial B p ↦ mem_pPowSubfield_iff.mp (g t).property
      let c (t : PMonomial B p) : pPowSubfield k p 1 :=
        ⟨r t ^ p, mem_pPowSubfield_iff.mpr ⟨r t, by simp⟩⟩
      have hsum_pow : (∑ t ∈ s, c t • evalPMonomial t) ^ (p ^ n) = 0 := by
        rw [← iterateFrobenius_def, map_sum]
        have hterm (t : PMonomial B p) :
            iterateFrobenius k p n (c t • evalPMonomial t) =
              ((g t • v_mid t : pPowSubfield k p n) : k) := by
          rw [iterateFrobenius_def, Algebra.smul_def, mul_pow]
          change (r t ^ p) ^ (p ^ n) * (evalPMonomial t) ^ (p ^ n) =
            (g t : k) * (φn (evalPMonomial t) : k)
          rw [← pow_mul, mul_comm p, ← pow_succ, hr t]
          rfl
        simp_rw [hterm]
        have hsub : (∑ x ∈ s, ((g x • v_mid x : pPowSubfield k p n) : k)) =
            (pPowSubfield k p n).subtype (∑ x ∈ s, g x • v_mid x) := by
          rw [map_sum]; rfl
        rw [hsub, hsum, map_zero]
      have hsum_k : ∑ t ∈ s, c t • evalPMonomial t = 0 := eq_zero_of_pow_eq_zero hsum_pow
      have hcm := linearIndependent_iff'.mp hB_li s c hsum_k m hm
      have hrm : r m ^ p = 0 := congrArg Subtype.val hcm
      apply Subtype.ext
      change (g m : k) = 0
      rw [← hr m, pow_succ', pow_mul, hrm, zero_pow (pow_ne_zero n hp.out.ne_zero)]
    have hmid_sp : ⊤ ≤ Submodule.span (pPowSubfield k p (n + 1)) (Set.range v_mid) := by
      rw [top_le_iff, eq_top_iff]
      intro z _
      obtain ⟨x, rfl⟩ := φn.surjective z
      have hx : x ∈ Submodule.span (pPowSubfield k p 1)
          (Set.range (fun m : PMonomial B p ↦ evalPMonomial m)) := hB_sp ▸ Submodule.mem_top
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
      · rintro _ ⟨m, rfl⟩; exact Submodule.subset_span ⟨m, rfl⟩
      · rw [map_zero]; exact Submodule.zero_mem _
      · intro a b _ _ ha hb; rw [map_add]; exact Submodule.add_mem _ ha hb
      · intro d a _ ha
        obtain ⟨y, hy⟩ := mem_pPowSubfield_iff.mp d.property
        rw [pow_one] at hy
        have hd : (d : k) ^ (p ^ n) ∈ pPowSubfield k p (n + 1) :=
          mem_pPowSubfield_iff.mpr ⟨y, by rw [pow_succ', pow_mul, hy]⟩
        have hEq : φn (d • a) = (⟨(d : k) ^ (p ^ n), hd⟩ : pPowSubfield k p (n + 1)) • φn a := by
          apply Subtype.ext
          change ((d : k) * a) ^ (p ^ n) = (d : k) ^ (p ^ n) * a ^ (p ^ n)
          exact mul_pow _ _ _
        rw [hEq]
        exact Submodule.smul_mem _ _ ha
    let b_mid : Module.Basis (PMonomial B p) (pPowSubfield k p (n + 1)) (pPowSubfield k p n) :=
      Module.Basis.mk hmid_li hmid_sp
    have hpn_pos : 0 < p ^ n := pow_pos hp.out.pos n
    let eqv : PMonomial B p × PMonomial B (p ^ n) ≃ PMonomial B (p ^ (n + 1)) :=
      { toFun := fun ⟨m₁, m₀⟩ ↦ ⟨m₀.val + p ^ n • m₁.val, fun b ↦ by
          simp only [add_apply, smul_apply, smul_eq_mul]
          have h0 := m₀.property b; have h1 := m₁.property b
          calc m₀.val b + p ^ n * m₁.val b < p ^ n + p ^ n * m₁.val b := by omega
            _ = p ^ n * (m₁.val b + 1) := by ring
            _ ≤ p ^ n * p := Nat.mul_le_mul_left _ h1
            _ = p ^ (n + 1) := by rw [pow_succ]⟩
        invFun := fun m ↦
          (⟨m.val.mapRange (· / p ^ n) (Nat.zero_div _), fun b ↦ by
            simp only [Finsupp.mapRange_apply]
            exact Nat.div_lt_of_lt_mul (by rw [← pow_succ]; exact m.property b)⟩,
           ⟨m.val.mapRange (· % p ^ n) (Nat.zero_mod _), fun b ↦ by
            simp only [Finsupp.mapRange_apply]; exact Nat.mod_lt _ hpn_pos⟩)
        left_inv := fun ⟨m₁, m₀⟩ ↦ by
          refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
          · ext b
            simp only [Finsupp.mapRange_apply, add_apply, smul_apply,
              smul_eq_mul]
            rw [Nat.add_mul_div_left _ _ hpn_pos, Nat.div_eq_of_lt (m₀.property b), zero_add]
          · ext b
            simp only [Finsupp.mapRange_apply, add_apply, smul_apply,
              smul_eq_mul]
            rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (m₀.property b)]
        right_inv := fun m ↦ by
          apply Subtype.ext; ext b
          simp only [add_apply, smul_apply, smul_eq_mul, Finsupp.mapRange_apply]
          exact Nat.mod_add_div _ _ }
    refine ⟨(b_mid.smulTower bn).reindex eqv, fun m ↦ ?_⟩
    rw [Module.Basis.reindex_apply, Module.Basis.smulTower_apply]
    set m₁ := (eqv.symm m).1
    set m₀ := (eqv.symm m).2
    have hbm : (b_mid m₁ : k) = (evalPMonomial m₁) ^ (p ^ n) := by
      simp only [b_mid, Module.Basis.mk_apply, v_mid, φn, iterateFrobeniusEquivPPowSubfield]
      simp [iterateFrobenius_def]
    change (b_mid m₁ : k) * bn m₀ = evalPMonomial m
    rw [hbm, hbn m₀]
    have hm_eq : m = eqv (m₁, m₀) := (eqv.apply_symm_apply m).symm
    rw [hm_eq]
    simp only [evalPMonomial, eqv, Equiv.coe_fn_mk]
    rw [Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _),
      prod_smul_finsupp, mul_comm]

/-- For a `p`-basis `B` of `k` and any `n : ℕ`, the bounded monomials `PMonomial B (p ^ n)` form
a `pPowSubfield k p n`-basis of `k`. -/
noncomputable def IsPBasis.pPowBasis {B : Set k} (hB : IsPBasis k p B) (n : ℕ) :
    Module.Basis (PMonomial B (p ^ n)) (pPowSubfield k p n) k :=
  (exists_basis_pPow_aux hB n).choose

/-- Evaluation of `PaperLib.Field.IsPBasis.pPowBasis` at a bounded monomial yields
`PaperLib.Field.evalPMonomial`. -/
@[simp]
theorem IsPBasis.pPowBasis_apply {B : Set k} (hB : IsPBasis k p B) (n : ℕ)
    (m : PMonomial B (p ^ n)) : hB.pPowBasis n m = evalPMonomial m :=
  (exists_basis_pPow_aux hB n).choose_spec m

end PPowCharacterization

/-- Reduction of a multivariate polynomial modulo `X b ^ q - C (c b)` to one supported on
monomials with all exponents strictly less than `q`. -/
theorem exists_mvPolynomial_reduced {σ R : Type*} [CommRing R] {q : ℕ} (hq : 0 < q)
    (c : σ → R) (P : MvPolynomial σ R) :
    ∃ Q : MvPolynomial σ R,
      (∀ m ∈ Q.support, ∀ b : σ, m b < q) ∧
      P - Q ∈ Ideal.span (Set.range fun b : σ ↦ MvPolynomial.X b ^ q - MvPolynomial.C (c b)) := by
  classical
  let J := Ideal.span (Set.range fun b : σ ↦ MvPolynomial.X b ^ q - MvPolynomial.C (c b))
  induction P using MvPolynomial.induction_on' with
  | monomial m r =>
    let e_q : σ →₀ ℕ := m.mapRange (· / q) (Nat.zero_div q)
    let e_r : σ →₀ ℕ := m.mapRange (· % q) (Nat.zero_mod q)
    let r' : R := r * e_q.prod fun b k ↦ c b ^ k
    refine ⟨MvPolynomial.monomial e_r r', ?_, ?_⟩
    · intro n hn b
      have hne : n = e_r := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hn)
      subst hne
      simp only [e_r, Finsupp.mapRange_apply]
      exact Nat.mod_lt _ hq
    · have hmon_mod : ∀ (d : σ →₀ ℕ),
          MvPolynomial.monomial (e_r + q • d) (1 : R) -
            MvPolynomial.monomial e_r (d.prod fun b k ↦ c b ^ k) ∈ J := by
        intro d
        induction d using Finsupp.induction_linear with
        | zero => simp
        | add d₁ d₂ ih₁ ih₂ =>
          have heq : MvPolynomial.monomial (e_r + q • (d₁ + d₂)) (1 : R) -
              MvPolynomial.monomial e_r ((d₁ + d₂).prod fun b k ↦ c b ^ k) =
            (MvPolynomial.monomial (e_r + q • d₁) 1 -
              MvPolynomial.monomial e_r (d₁.prod fun b k ↦ c b ^ k)) *
              MvPolynomial.monomial (q • d₂) 1 +
            MvPolynomial.C (d₁.prod fun b k ↦ c b ^ k) *
              (MvPolynomial.monomial (e_r + q • d₂) 1 -
                MvPolynomial.monomial e_r (d₂.prod fun b k ↦ c b ^ k)) := by
            simp only [sub_mul, mul_sub, MvPolynomial.monomial_mul_monomial,
              MvPolynomial.C_mul_monomial, mul_one, smul_add, add_assoc]
            rw [Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _)]
            have h1 : e_r + (q • d₁ + q • d₂) = e_r + q • d₁ + q • d₂ := (add_assoc _ _ _).symm
            rw [h1]; ring
          rw [heq]
          exact J.add_mem (J.mul_mem_right _ ih₁) (J.mul_mem_left _ ih₂)
        | single b t =>
          induction t with
          | zero => simp
          | succ t iht =>
            have hgen : (MvPolynomial.X b ^ q - MvPolynomial.C (c b) : MvPolynomial σ R) ∈ J :=
              Ideal.subset_span ⟨b, rfl⟩
            have hstep : MvPolynomial.monomial (e_r + q • Finsupp.single b (t + 1)) (1 : R) -
                MvPolynomial.monomial e_r ((Finsupp.single b (t + 1)).prod fun b k ↦ c b ^ k) =
              MvPolynomial.monomial (e_r + q • Finsupp.single b t) 1 *
                (MvPolynomial.X b ^ q - MvPolynomial.C (c b)) +
              MvPolynomial.C (c b) *
                (MvPolynomial.monomial (e_r + q • Finsupp.single b t) 1 -
                  MvPolynomial.monomial e_r ((Finsupp.single b t).prod fun b k ↦ c b ^ k)) := by
              have hprod1 : (Finsupp.single b (t + 1)).prod (fun b k ↦ c b ^ k) =
                  c b ^ (t + 1) := Finsupp.prod_single_index (pow_zero (c b))
              have hprod0 : (Finsupp.single b t).prod (fun b k ↦ c b ^ k) =
                  c b ^ t := Finsupp.prod_single_index (pow_zero (c b))
              rw [hprod1, hprod0, MvPolynomial.X_pow_eq_monomial]
              simp only [mul_sub, MvPolynomial.monomial_mul_monomial,
                MvPolynomial.C_mul_monomial, mul_one]
              have h1 : e_r + q • Finsupp.single b t + Finsupp.single b q =
                  e_r + q • Finsupp.single b (t + 1) := by
                ext x
                simp only [add_apply, smul_apply, smul_eq_mul,
                  Finsupp.single_apply]
                split_ifs <;> ring
              have h2 : MvPolynomial.monomial (e_r + q • Finsupp.single b t) 1 *
                  MvPolynomial.C (c b) =
                  MvPolynomial.monomial (e_r + q • Finsupp.single b t) (c b) := by
                rw [mul_comm, MvPolynomial.C_mul_monomial, mul_one]
              rw [h1, h2, pow_succ']; ring
            rw [hstep]
            exact J.add_mem (J.mul_mem_left _ hgen) (J.mul_mem_left _ iht)
      have hm_eq : m = e_r + q • e_q := by
        ext b; simp [e_r, e_q, Nat.mod_add_div]
      have hdiff : MvPolynomial.monomial m r - MvPolynomial.monomial e_r r' =
          MvPolynomial.C r *
            (MvPolynomial.monomial (e_r + q • e_q) 1 -
              MvPolynomial.monomial e_r (e_q.prod fun b k ↦ c b ^ k)) := by
        rw [hm_eq, mul_sub, MvPolynomial.C_mul_monomial, MvPolynomial.C_mul_monomial, mul_one]
      rw [hdiff]
      exact J.mul_mem_left _ (hmon_mod e_q)
  | add P₁ P₂ ih₁ ih₂ =>
    obtain ⟨Q₁, hQ₁, hP₁⟩ := ih₁
    obtain ⟨Q₂, hQ₂, hP₂⟩ := ih₂
    refine ⟨Q₁ + Q₂, fun m hm b ↦ ?_, ?_⟩
    · rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h1 | h2
      · exact hQ₁ m h1 b
      · exact hQ₂ m h2 b
    · have : P₁ + P₂ - (Q₁ + Q₂) = (P₁ - Q₁) + (P₂ - Q₂) := by ring
      rw [this]
      exact J.add_mem hP₁ hP₂

end PPowSubfieldAndBasis

end PaperLib.Field
