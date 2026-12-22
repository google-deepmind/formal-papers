module

public import Mathlib.Data.Finsupp.Weight
public import Mathlib.Data.Nat.Prime.Defs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Multi-Index Eigenvalue Resonances and Homological Denominators

For a finite index type `ι` and an eigenvalue tuple `eig: ι → R`, formal conjugacy of a nonlinear
local map to its diagonal linear part `xᵢ ↦ eig i * xᵢ` reduces degree-by-degree to solving scalar
homological equations `(∏ i, eig i ^ m i - eig j) * c = b` for multi-indices `m: ι → ℕ` of total
degree `∑ i, m i ≥ 2`. This module develops multi-index total degrees, eigenvalue monomials,
homological resonance denominators, resonance and non-resonance predicates, invertible-denominator
typeclasses over commutative rings and fields, the single-step homological linearizer solver, and
concrete positive and negative witnesses over `ℚ` and `ℤ`.

## Main declarations

- `Dynamics.multiIndexDegree`, `Dynamics.multiIndexMonomial`: total degree `∑ i, m i` and
  monomial `∏ i, eig i ^ m i` of a finite multi-index `m: ι → ℕ`, together with bridges to
  `Finsupp.degree` and `Finsupp.prod` and invariance under index equivalences.
- `Dynamics.resonanceDenom`, `Dynamics.IsResonantMultiIndex`, `Dynamics.HasResonance`,
  `Dynamics.IsNonResonant`: homological resonance denominators `∏ i, eig i ^ m i - eig j` and
  multi-index resonance / non-resonance predicates in degrees `≥ 2`.
- `Dynamics.HasUnitResonanceDenoms`: mixin `Prop` class asserting that all resonance denominators
  of degree `≥ 2` are units in a commutative ring `R`, equivalent to `Dynamics.IsNonResonant` over
  a field (`Dynamics.hasUnitResonanceDenoms_iff_isNonResonant`).
- `Dynamics.formalLinearizerStep`, `Dynamics.formalLinearizerStep_spec`,
  `Dynamics.formalLinearizerStep_unique`: explicit solution and uniqueness for the single-step
  homological equation `multiIndexMonomial eig m * c = eig j * c + rhs`.
- `Dynamics.isNonResonant_const_prime_rat`, `Dynamics.isNonResonant_const_two_rat`,
  `Dynamics.instHasUnitResonanceDenomsConstTwoRat`, `Dynamics.isNonResonant_const_two_int`,
  `Dynamics.not_hasUnitResonanceDenoms_const_two_int`: concrete witnesses separating non-resonance
  from unit resonance denominators over `ℚ` and `ℤ`.

## Source correspondence

-: finite-index
  eigenvalue monomials, homological resonance denominators, and formal linearization denominators.
- `Dynamics.multiIndexDegree`,
  `Dynamics.multiIndexDegree_finsupp`, `Dynamics.multiIndexDegree_finsupp_eq_degree`,
  `Dynamics.multiIndexMonomial`, `Dynamics.multiIndexMonomial_finsupp`, `Dynamics.resonanceDenom`,
  `Dynamics.resonanceDenom_finsupp`, `Dynamics.IsResonantMultiIndex`, `Dynamics.HasResonance`,
  `Dynamics.IsNonResonant`, `Dynamics.HasUnitResonanceDenoms`.
- `Dynamics.not_isResonantMultiIndex_single`,
  `Dynamics.isNonResonant_const_two_int`, `Dynamics.not_hasUnitResonanceDenoms_const_two_int`,
  `Dynamics.isNonResonant_const_two_rat`, `Dynamics.instHasUnitResonanceDenomsConstTwoRat`.
- `Dynamics.multiIndexDegree_single`,
  `Dynamics.not_isResonantMultiIndex_single`, `Dynamics.isResonantMultiIndex_const_one`,
  `Dynamics.hasResonance_const_one`, `Dynamics.not_isNonResonant_const_one`,
  `Dynamics.not_hasUnitResonanceDenoms_const_one`,
  `Dynamics.isNonResonant_of_forall_isUnit_resonanceDenom`,
  `Dynamics.HasUnitResonanceDenoms.isNonResonant`,
  `Dynamics.forall_isUnit_resonanceDenom_iff_isNonResonant`,
  `Dynamics.hasUnitResonanceDenoms_iff_isNonResonant`,
  `Dynamics.IsNonResonant.hasUnitResonanceDenoms`,
  `Dynamics.isNonResonant_const_prime_rat`, `Dynamics.isNonResonant_const_two_rat`,
  `Dynamics.isNonResonant_two_two_rat`, `Dynamics.instHasUnitResonanceDenomsConstTwoRat`,
  `Dynamics.isNonResonant_const_two_int`, `Dynamics.not_hasUnitResonanceDenoms_const_two_int`.
- `Dynamics.formalLinearizerStep`,
  `Dynamics.formalLinearizerStep_spec`, `Dynamics.formalLinearizerStep_unique`.
-/

@[expose] public section

namespace Dynamics

section MultiIndexDegree

variable {ι ι' : Type*} [Fintype ι] [Fintype ι']

/-- The total degree $|m| = \sum_{i \in \iota} m_i$ of a multi-index $m : \iota \to \mathbb{N}$ on
a finite index type $\iota$. -/
def multiIndexDegree (m : ι → ℕ) : ℕ :=
  ∑ i, m i

/-- Definitional expansion of `Dynamics.multiIndexDegree` as the finite sum $\sum_i m_i$. -/
lemma multiIndexDegree_def (m : ι → ℕ) :
    multiIndexDegree m = ∑ i, m i :=
  rfl

/-- The zero multi-index has total degree $0$. -/
@[simp, grind =]
lemma multiIndexDegree_zero : multiIndexDegree (0 : ι → ℕ) = 0 := by
  simp [multiIndexDegree]

/-- Total degree is additive on multi-indices: $|m_1 + m_2| = |m_1| + |m_2|$. -/
@[simp, grind =]
lemma multiIndexDegree_add (m₁ m₂ : ι → ℕ) :
    multiIndexDegree (m₁ + m₂) = multiIndexDegree m₁ + multiIndexDegree m₂ := by
  simp [multiIndexDegree, Finset.sum_add_distrib]

/-- The total degree of a single-coordinate multi-index $k e_i$ equals $k$. -/
@[simp, grind =]
lemma multiIndexDegree_single [DecidableEq ι] (i : ι) (k : ℕ) :
    multiIndexDegree (Pi.single i k) = k := by
  simp [multiIndexDegree]

/-- For a finitely supported multi-index $m : \iota \to_0 \mathbb{N}$, `multiIndexDegree`
coincides with the sum of its entries over its support. -/
lemma multiIndexDegree_finsupp (m : ι →₀ ℕ) :
    multiIndexDegree (fun i ↦ m i) = m.sum (fun _ k ↦ k) :=
  (Finsupp.sum_fintype m (fun _ k ↦ k) (fun _ ↦ rfl)).symm

/-- For a finitely supported multi-index $d : \iota \to_0 \mathbb{N}$, `multiIndexDegree` of its
underlying function equals `Finsupp.degree d`. -/
@[simp, grind =]
lemma multiIndexDegree_finsupp_eq_degree (d : ι →₀ ℕ) :
    multiIndexDegree (fun i ↦ d i) = d.degree :=
  (Finsupp.degree_eq_sum d).symm

/-- Total degree of a multi-index is invariant under reindexing along an equivalence
$e : \iota' \simeq \iota$. -/
@[simp, grind =]
lemma multiIndexDegree_comp_equiv (e : ι' ≃ ι) (m : ι → ℕ) :
    multiIndexDegree (m ∘ e) = multiIndexDegree m :=
  Equiv.sum_comp e m

end MultiIndexDegree

section MultiIndexMonomial

variable {ι ι' R : Type*} [Fintype ι] [Fintype ι'] [CommMonoid R]

/-- For a tuple $\lambda : \iota \to R$ in a commutative monoid $R$ and a multi-index
$m : \iota \to \mathbb{N}$ on a finite index type $\iota$, `multiIndexMonomial eig m` is the
monomial $\lambda^m = \prod_{i \in \iota} \lambda_i^{m_i}$. -/
def multiIndexMonomial (eig : ι → R) (m : ι → ℕ) : R :=
  ∏ i, eig i ^ m i

/-- Definitional expansion of `Dynamics.multiIndexMonomial` as $\prod_i \lambda_i^{m_i}$. -/
lemma multiIndexMonomial_def (eig : ι → R) (m : ι → ℕ) :
    multiIndexMonomial eig m = ∏ i, eig i ^ m i :=
  rfl

/-- Evaluating an eigenvalue monomial at the zero multi-index yields $1$. -/
@[simp, grind =]
lemma multiIndexMonomial_zero (eig : ι → R) :
    multiIndexMonomial eig 0 = 1 := by
  simp [multiIndexMonomial]

/-- Eigenvalue monomials are multiplicative in the multi-index:
$\lambda^{m_1 + m_2} = \lambda^{m_1} \lambda^{m_2}$. -/
@[simp, grind =]
lemma multiIndexMonomial_add (eig : ι → R) (m₁ m₂ : ι → ℕ) :
    multiIndexMonomial eig (m₁ + m₂) = multiIndexMonomial eig m₁ * multiIndexMonomial eig m₂ := by
  simp [multiIndexMonomial, pow_add, Finset.prod_mul_distrib]

/-- The eigenvalue monomial at a single-coordinate multi-index $k e_i$ equals $\lambda_i^k$. -/
@[simp, grind =]
lemma multiIndexMonomial_single [DecidableEq ι] (eig : ι → R) (i : ι) (k : ℕ) :
    multiIndexMonomial eig (Pi.single i k) = eig i ^ k := by
  rw [multiIndexMonomial, Finset.prod_eq_single i]
  · simp
  · intro b _ hb
    simp [Pi.single_eq_of_ne hb]
  · intro hi
    exact False.elim (hi (Finset.mem_univ i))

/-- The eigenvalue monomial at the finitely supported single-coordinate multi-index
`Finsupp.single i k` equals $\lambda_i^k$. -/
lemma multiIndexMonomial_finsupp_single (eig : ι → R) (i : ι) (k : ℕ) :
    multiIndexMonomial eig (fun b ↦ Finsupp.single i k b) = eig i ^ k := by
  classical
  rw [multiIndexMonomial, Finset.prod_eq_single i]
  · simp
  · intro b _ hb
    simp [hb.symm]
  · intro hi
    exact False.elim (hi (Finset.mem_univ i))

/-- For a constant eigenvalue tuple $\lambda_i = \mu$, the monomial $\lambda^m$ equals
$\mu^{|m|}$. -/
@[simp]
lemma multiIndexMonomial_const (μ : R) (m : ι → ℕ) :
    multiIndexMonomial (fun _ : ι ↦ μ) m = μ ^ multiIndexDegree m := by
  simp [multiIndexMonomial, multiIndexDegree, Finset.prod_pow_eq_pow_sum]

/-- For a finitely supported multi-index $m : \iota \to_0 \mathbb{N}$, `multiIndexMonomial`
coincides with the finitely supported product $\prod_{i \in \mathrm{supp}(m)} \lambda_i^{m_i}$. -/
@[simp, grind =]
lemma multiIndexMonomial_finsupp (eig : ι → R) (m : ι →₀ ℕ) :
    multiIndexMonomial eig (fun i ↦ m i) = m.prod (fun i k ↦ eig i ^ k) :=
  (Finsupp.prod_pow m eig).symm

/-- Coercion from units $R^\times \to R$ commutes with `Dynamics.multiIndexMonomial`. -/
@[simp]
lemma multiIndexMonomial_coe_units (eig : ι → Rˣ) (m : ι → ℕ) :
    multiIndexMonomial (fun i ↦ (eig i : R)) m = ↑(multiIndexMonomial eig m) := by
  simp [multiIndexMonomial]

/-- `Dynamics.multiIndexMonomial` is invariant under simultaneous reindexing of eigenvalues and
multi-indices along an equivalence $e : \iota' \simeq \iota$. -/
@[simp, grind =]
lemma multiIndexMonomial_comp_equiv (e : ι' ≃ ι) (eig : ι → R) (m : ι → ℕ) :
    multiIndexMonomial (eig ∘ e) (m ∘ e) = multiIndexMonomial eig m :=
  Equiv.prod_comp e fun i ↦ eig i ^ m i

end MultiIndexMonomial

section EigenvalueResonances

variable {ι ι' R : Type*} [Fintype ι] [Fintype ι'] [CommRing R]

/-- For an eigenvalue tuple $\lambda : \iota \to R$ over a commutative ring $R$, a multi-index
$m : \iota \to \mathbb{N}$, and a target coordinate $j \in \iota$, `resonanceDenom eig m j` is the
homological resonance denominator $\Delta_{m, j}(\lambda) = \prod_{i \in \iota} \lambda_i^{m_i} -
\lambda_j$. -/
def resonanceDenom (eig : ι → R) (m : ι → ℕ) (j : ι) : R :=
  multiIndexMonomial eig m - eig j

/-- Definitional expansion of `Dynamics.resonanceDenom`. -/
lemma resonanceDenom_def (eig : ι → R) (m : ι → ℕ) (j : ι) :
    resonanceDenom eig m j = multiIndexMonomial eig m - eig j :=
  rfl

/-- For a constant eigenvalue tuple $\lambda_i = \mu$, the resonance denominator equals
$\mu^{|m|} - \mu$. -/
@[simp]
lemma resonanceDenom_const (μ : R) (m : ι → ℕ) (j : ι) :
    resonanceDenom (fun _ : ι ↦ μ) m j = μ ^ multiIndexDegree m - μ := by
  rw [resonanceDenom_def, multiIndexMonomial_const]

/-- For a finitely supported multi-index $m : \iota \to_0 \mathbb{N}$, `resonanceDenom` equals
$\bigl(\prod_{i \in \mathrm{supp}(m)} \lambda_i^{m_i}\bigr) - \lambda_j$. -/
lemma resonanceDenom_finsupp (eig : ι → R) (m : ι →₀ ℕ) (j : ι) :
    resonanceDenom eig (fun i ↦ m i) j = m.prod (fun i k ↦ eig i ^ k) - eig j := by
  rw [resonanceDenom_def, multiIndexMonomial_finsupp]

/-- `Dynamics.resonanceDenom` is equivariant under reindexing along an equivalence
$e : \iota' \simeq \iota$. -/
@[simp, grind =]
lemma resonanceDenom_comp_equiv (e : ι' ≃ ι) (eig : ι → R) (m : ι → ℕ) (j' : ι') :
    resonanceDenom (eig ∘ e) (m ∘ e) j' = resonanceDenom eig m (e j') := by
  simp [resonanceDenom_def]

/-- A pair $(m, j)$ is a resonant multi-index for $\lambda : \iota \to R$ if $|m| \ge 2$ and
$\Delta_{m, j}(\lambda) = \prod_{i \in \iota} \lambda_i^{m_i} - \lambda_j = 0$. -/
def IsResonantMultiIndex (eig : ι → R) (m : ι → ℕ) (j : ι) : Prop :=
  2 ≤ multiIndexDegree m ∧ resonanceDenom eig m j = 0

/-- Definitional expansion of `Dynamics.IsResonantMultiIndex`. -/
lemma isResonantMultiIndex_def (eig : ι → R) (m : ι → ℕ) (j : ι) :
    IsResonantMultiIndex eig m j = (2 ≤ multiIndexDegree m ∧ resonanceDenom eig m j = 0) :=
  rfl

/-- Characterization of `Dynamics.IsResonantMultiIndex`: $|m| \ge 2$ and
$\Delta_{m, j}(\lambda) = 0$. -/
@[simp, grind =]
lemma isResonantMultiIndex_iff {eig : ι → R} {m : ι → ℕ} {j : ι} :
    IsResonantMultiIndex eig m j ↔ 2 ≤ multiIndexDegree m ∧ resonanceDenom eig m j = 0 :=
  Iff.rfl

/-- Reindexing invariance of `Dynamics.IsResonantMultiIndex` along an equivalence
$e : \iota' \simeq \iota$. -/
lemma isResonantMultiIndex_comp_equiv_iff (e : ι' ≃ ι) (eig : ι → R) (m : ι → ℕ) (j' : ι') :
    IsResonantMultiIndex (eig ∘ e) (m ∘ e) j' ↔ IsResonantMultiIndex eig m (e j') := by
  simp

/-- An eigenvalue tuple $\lambda : \iota \to R$ has a resonance if there exist a multi-index
$m : \iota \to \mathbb{N}$ of total degree $|m| \ge 2$ and an index $j \in \iota$ with
$\Delta_{m, j}(\lambda) = 0$. -/
def HasResonance (eig : ι → R) : Prop :=
  ∃ (m : ι → ℕ) (j : ι), IsResonantMultiIndex eig m j

/-- Definitional expansion of `Dynamics.HasResonance`. -/
lemma hasResonance_def (eig : ι → R) :
    HasResonance eig = ∃ (m : ι → ℕ) (j : ι), IsResonantMultiIndex eig m j :=
  rfl

/-- Characterization of `Dynamics.HasResonance` as the existence of a resonant multi-index
$(m, j)$. -/
@[simp, grind =]
lemma hasResonance_iff {eig : ι → R} :
    HasResonance eig ↔ ∃ (m : ι → ℕ) (j : ι), IsResonantMultiIndex eig m j :=
  Iff.rfl

/-- Reindexing invariance of `Dynamics.HasResonance` along an equivalence
$e : \iota' \simeq \iota$. -/
lemma hasResonance_comp_equiv_iff (e : ι' ≃ ι) (eig : ι → R) :
    HasResonance (eig ∘ e) ↔ HasResonance eig := by
  rw [hasResonance_iff, hasResonance_iff]
  refine ⟨fun ⟨m', j', hm'⟩ ↦ ⟨m' ∘ e.symm, e j', ?_⟩,
    fun ⟨m, j, hm⟩ ↦ ⟨m ∘ e, e.symm j, ?_⟩⟩
  · have hcomp : (m' ∘ e.symm) ∘ e = m' := by ext x; simp
    rwa [← isResonantMultiIndex_comp_equiv_iff e eig (m' ∘ e.symm) j', hcomp]
  · rw [isResonantMultiIndex_comp_equiv_iff, Equiv.apply_symm_apply]
    exact hm

/-- An eigenvalue tuple $\lambda : \iota \to R$ is non-resonant if it has no resonances, i.e.,
$\prod_{i \in \iota} \lambda_i^{m_i} - \lambda_j \ne 0$ for every multi-index $m : \iota \to
\mathbb{N}$ with $|m| \ge 2$ and every $j \in \iota$. -/
def IsNonResonant (eig : ι → R) : Prop :=
  ¬ HasResonance eig

/-- Definitional expansion of `Dynamics.IsNonResonant`. -/
lemma isNonResonant_def (eig : ι → R) :
    IsNonResonant eig = ¬ HasResonance eig :=
  rfl

/-- Characterization of `Dynamics.IsNonResonant`: $\Delta_{m, j}(\lambda) \ne 0$ for all
multi-indices $m$ with $|m| \ge 2$ and all coordinates $j \in \iota$. -/
@[simp, grind =]
lemma isNonResonant_iff {eig : ι → R} :
    IsNonResonant eig ↔
      ∀ m : ι → ℕ, 2 ≤ multiIndexDegree m → ∀ j : ι, resonanceDenom eig m j ≠ 0 := by
  rw [isNonResonant_def, hasResonance_iff]
  simp_rw [isResonantMultiIndex_iff]
  push Not
  exact ⟨fun h m hm j ↦ h m j hm, fun h m j hm ↦ h m hm j⟩

/-- Reindexing invariance of `Dynamics.IsNonResonant` along an equivalence
$e : \iota' \simeq \iota$. -/
lemma isNonResonant_comp_equiv_iff (e : ι' ≃ ι) (eig : ι → R) :
    IsNonResonant (eig ∘ e) ↔ IsNonResonant eig :=
  not_congr (hasResonance_comp_equiv_iff e eig)

/-- Mixin `Prop` class asserting that for $\lambda : \iota \to R$ over a commutative ring $R$,
every resonance denominator $\Delta_{m, j}(\lambda)$ of total degree $|m| \ge 2$ is a unit in
$R$. -/
class HasUnitResonanceDenoms (eig : ι → R) : Prop where
  /-- Every resonance denominator of multi-index degree $|m| \ge 2$ is invertible in $R$. -/
  isUnit_resonanceDenom :
    ∀ m : ι → ℕ, 2 ≤ multiIndexDegree m → ∀ j : ι, IsUnit (resonanceDenom eig m j)

/-- Characterization of `Dynamics.HasUnitResonanceDenoms`: every resonance denominator
$\Delta_{m, j}(\lambda)$ of degree $|m| \ge 2$ is a unit in $R$. -/
@[simp, grind =]
lemma hasUnitResonanceDenoms_iff {eig : ι → R} :
    HasUnitResonanceDenoms eig ↔
      ∀ m : ι → ℕ, 2 ≤ multiIndexDegree m → ∀ j : ι, IsUnit (resonanceDenom eig m j) :=
  ⟨fun h ↦ h.isUnit_resonanceDenom, fun h ↦ ⟨h⟩⟩

/-- Reindexing invariance of `Dynamics.HasUnitResonanceDenoms` along an equivalence
$e : \iota' \simeq \iota$. -/
lemma hasUnitResonanceDenoms_comp_equiv_iff (e : ι' ≃ ι) (eig : ι → R) :
    HasUnitResonanceDenoms (eig ∘ e) ↔ HasUnitResonanceDenoms eig := by
  rw [hasUnitResonanceDenoms_iff, hasUnitResonanceDenoms_iff]
  refine ⟨fun h m hm j ↦ ?_, fun h m' hm' j' ↦ ?_⟩
  · have hdeg : 2 ≤ multiIndexDegree (m ∘ e) := by simpa using hm
    simpa [resonanceDenom_comp_equiv] using h (m ∘ e) hdeg (e.symm j)
  · have hcomp : (m' ∘ e.symm) ∘ e = m' := by ext x; simp
    have hdeg : 2 ≤ multiIndexDegree (m' ∘ e.symm) := by
      simpa [← multiIndexDegree_comp_equiv e (m' ∘ e.symm), hcomp] using hm'
    simpa [← resonanceDenom_comp_equiv e eig (m' ∘ e.symm) j', hcomp] using
      h (m' ∘ e.symm) hdeg (e j')

/-- Whenever every resonance denominator of degree $|m| \ge 2$ is a unit in a nontrivial
commutative ring $R$, the eigenvalue tuple $\lambda$ is non-resonant. -/
theorem isNonResonant_of_forall_isUnit_resonanceDenom [Nontrivial R] {eig : ι → R}
    (hu : ∀ m : ι → ℕ, 2 ≤ multiIndexDegree m → ∀ j : ι, IsUnit (resonanceDenom eig m j)) :
    IsNonResonant eig :=
  isNonResonant_iff.mpr fun m hm j ↦ (hu m hm j).ne_zero

/-- Over a nontrivial commutative ring $R$, any eigenvalue tuple satisfying
`HasUnitResonanceDenoms` is non-resonant. -/
theorem HasUnitResonanceDenoms.isNonResonant [Nontrivial R] {eig : ι → R}
    [h : HasUnitResonanceDenoms eig] : IsNonResonant eig :=
  isNonResonant_of_forall_isUnit_resonanceDenom h.isUnit_resonanceDenom

/-- Because resonances require total degree $|m| \ge 2$, the single-coordinate multi-index $e_i$
of degree $1$ is never a resonant multi-index, even when $\lambda_i = \lambda_j$. -/
theorem not_isResonantMultiIndex_single [DecidableEq ι] (eig : ι → R) (i j : ι) :
    ¬ IsResonantMultiIndex eig (Pi.single i 1) j := by
  intro ⟨hdeg, _⟩
  rw [multiIndexDegree_single] at hdeg
  omega

/-- For the constant unit tuple $\lambda = (1, \dots, 1)$, the degree-$2$ multi-index $2 e_i$ is
resonant at every coordinate $j$. -/
lemma isResonantMultiIndex_const_one [DecidableEq ι] (i j : ι) :
    IsResonantMultiIndex (fun _ : ι ↦ (1 : R)) (Pi.single i 2) j := by
  refine ⟨by simp, ?_⟩
  rw [resonanceDenom_const]
  simp

/-- On any nonempty finite index type $\iota$, the constant tuple $\lambda = (1, \dots, 1)$ has a
resonance. -/
lemma hasResonance_const_one [Nonempty ι] :
    HasResonance (fun _ : ι ↦ (1 : R)) := by
  classical
  obtain ⟨i⟩ := ‹Nonempty ι›
  exact ⟨Pi.single i 2, i, isResonantMultiIndex_const_one i i⟩

/-- On any nonempty finite index type $\iota$, the constant tuple $\lambda = (1, \dots, 1)$ is not
non-resonant. -/
lemma not_isNonResonant_const_one [Nonempty ι] :
    ¬ IsNonResonant (fun _ : ι ↦ (1 : R)) :=
  not_not.mpr hasResonance_const_one

/-- Over a nontrivial commutative ring $R$ on a nonempty finite index type $\iota$, the constant
tuple $\lambda = (1, \dots, 1)$ does not have unit resonance denominators. -/
lemma not_hasUnitResonanceDenoms_const_one [Nontrivial R] [Nonempty ι] :
    ¬ HasUnitResonanceDenoms (fun _ : ι ↦ (1 : R)) :=
  fun h ↦ not_isNonResonant_const_one (@HasUnitResonanceDenoms.isNonResonant ι R _ _ _ _ h)

/-- Given a unit $u \in R^\times$ representing $\Delta_{m, j}(\lambda) = \prod_{i \in \iota}
\lambda_i^{m_i} - \lambda_j$ and a lower-degree obstruction `rhs : R`,
`formalLinearizerStep u rhs` is the unique coefficient $c = u^{-1} \cdot \mathrm{rhs}$ solving the
homological step equation $\lambda^m c = \lambda_j c + \mathrm{rhs}$. -/
def formalLinearizerStep (u : Rˣ) (rhs : R) : R :=
  (↑u⁻¹ : R) * rhs

/-- Definitional expansion of `Dynamics.formalLinearizerStep`. -/
lemma formalLinearizerStep_def (u : Rˣ) :
    formalLinearizerStep u = fun rhs : R ↦ (↑u⁻¹ : R) * rhs :=
  rfl

/-- Evaluation of `Dynamics.formalLinearizerStep u` at `rhs` equals $u^{-1} \cdot \mathrm{rhs}$. -/
@[simp, grind =]
lemma formalLinearizerStep_apply (u : Rˣ) (rhs : R) :
    formalLinearizerStep u rhs = (↑u⁻¹ : R) * rhs :=
  rfl

/-- If $u \in R^\times$ represents $\Delta_{m, j}(\lambda)$, then
`formalLinearizerStep u rhs` satisfies the degree-$m$ homological equation
$\lambda^m c = \lambda_j c + \mathrm{rhs}$. -/
theorem formalLinearizerStep_spec (eig : ι → R) (m : ι → ℕ) (j : ι)
    (u : Rˣ) (hu : (u : R) = resonanceDenom eig m j) (rhs : R) :
    multiIndexMonomial eig m * formalLinearizerStep u rhs =
      eig j * formalLinearizerStep u rhs + rhs := by
  have hsub : (multiIndexMonomial eig m - eig j) * formalLinearizerStep u rhs = rhs := by
    rw [resonanceDenom_def] at hu
    rw [← hu, formalLinearizerStep_apply, ← mul_assoc, Units.mul_inv, one_mul]
  calc multiIndexMonomial eig m * formalLinearizerStep u rhs
      = eig j * formalLinearizerStep u rhs +
          (multiIndexMonomial eig m - eig j) * formalLinearizerStep u rhs := by ring
    _ = eig j * formalLinearizerStep u rhs + rhs := by rw [hsub]

/-- If $u \in R^\times$ represents $\Delta_{m, j}(\lambda)$, then any $c \in R$ solving the
homological equation $\lambda^m c = \lambda_j c + \mathrm{rhs}$ equals
`formalLinearizerStep u rhs`. -/
theorem formalLinearizerStep_unique (eig : ι → R) (m : ι → ℕ) (j : ι)
    (u : Rˣ) (hu : (u : R) = resonanceDenom eig m j) (rhs c : R)
    (hc : multiIndexMonomial eig m * c = eig j * c + rhs) :
    c = formalLinearizerStep u rhs := by
  have hsub : (u : R) * c = rhs := by
    rw [hu, resonanceDenom, sub_mul, hc]
    ring
  rw [← one_mul c, ← Units.inv_mul u, mul_assoc, hsub, formalLinearizerStep]

end EigenvalueResonances

section EigenvalueResonancesField

variable {ι K : Type*} [Fintype ι] [Field K]

/-- Over a field $K$, every resonance denominator of degree $|m| \ge 2$ is a unit in $K$ if and
only if $\lambda : \iota \to K$ is non-resonant. -/
theorem forall_isUnit_resonanceDenom_iff_isNonResonant (eig : ι → K) :
    (∀ m : ι → ℕ, 2 ≤ multiIndexDegree m → ∀ j : ι,
      IsUnit (resonanceDenom eig m j)) ↔ IsNonResonant eig := by
  rw [isNonResonant_iff]
  simp [isUnit_iff_ne_zero]

/-- Over a field $K$, `HasUnitResonanceDenoms eig` is equivalent to `IsNonResonant eig`. -/
theorem hasUnitResonanceDenoms_iff_isNonResonant (eig : ι → K) :
    HasUnitResonanceDenoms eig ↔ IsNonResonant eig := by
  rw [hasUnitResonanceDenoms_iff, forall_isUnit_resonanceDenom_iff_isNonResonant]

/-- Over a field $K$, non-resonance of $\lambda : \iota \to K$ implies
`HasUnitResonanceDenoms eig`. -/
theorem IsNonResonant.hasUnitResonanceDenoms {eig : ι → K}
    (heig : IsNonResonant eig) : HasUnitResonanceDenoms eig :=
  (hasUnitResonanceDenoms_iff_isNonResonant eig).mpr heig

end EigenvalueResonancesField

section ConcreteWitnesses

/-- For every prime $p$ and finite index type $\iota$, the constant tuple
$\lambda = (p, \dots, p) : \iota \to \mathbb{Q}$ is non-resonant. -/
theorem isNonResonant_const_prime_rat {p : ℕ} (hp : p.Prime) (ι : Type*) [Fintype ι] :
    IsNonResonant (fun _ : ι ↦ (p : ℚ)) := by
  rw [isNonResonant_iff]
  intro m hm j
  rw [resonanceDenom_const]
  have hp2 : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp.two_le
  have hpow : (p : ℚ) * (p : ℚ) ≤ (p : ℚ) ^ multiIndexDegree m := by
    calc (p : ℚ) * (p : ℚ) = (p : ℚ) ^ (2 : ℕ) := by ring
      _ ≤ (p : ℚ) ^ multiIndexDegree m := pow_le_pow_right₀ (by linarith) hm
  have hgt : (p : ℚ) < (p : ℚ) * (p : ℚ) := by nlinarith
  linarith

/-- For every finite index type $\iota$, the constant tuple
$\lambda = (2, \dots, 2) : \iota \to \mathbb{Q}$ is non-resonant, since $2^{|m|} \ge 4 > 2$
whenever $|m| \ge 2$. -/
theorem isNonResonant_const_two_rat (ι : Type*) [Fintype ι] :
    IsNonResonant (fun _ : ι ↦ (2 : ℚ)) := by
  simpa using isNonResonant_const_prime_rat Nat.prime_two ι

/-- The repeated-eigenvalue pair $\lambda = (2, 2) \in \mathbb{Q}^2$ is non-resonant. -/
theorem isNonResonant_two_two_rat : IsNonResonant (fun _ : Fin 2 ↦ (2 : ℚ)) :=
  isNonResonant_const_two_rat (Fin 2)

/-- For every finite index type $\iota$, the constant tuple $(2, \dots, 2) : \iota \to \mathbb{Q}$
has invertible resonance denominators in all degrees $|m| \ge 2$. -/
scoped instance instHasUnitResonanceDenomsConstTwoRat (ι : Type*) [Fintype ι] :
    HasUnitResonanceDenoms (fun _ : ι ↦ (2 : ℚ)) :=
  (isNonResonant_const_two_rat ι).hasUnitResonanceDenoms

/-- For every finite index type $\iota$, the constant integer tuple
$\lambda = (2, \dots, 2) : \iota \to \mathbb{Z}$ is non-resonant. -/
theorem isNonResonant_const_two_int (ι : Type*) [Fintype ι] :
    IsNonResonant (fun _ : ι ↦ (2 : ℤ)) := by
  rw [isNonResonant_iff]
  intro m hm j
  rw [resonanceDenom_const]
  have hpow : (4 : ℤ) ≤ (2 : ℤ) ^ multiIndexDegree m := by
    calc (4 : ℤ) = (2 : ℤ) ^ (2 : ℕ) := by norm_num
      _ ≤ (2 : ℤ) ^ multiIndexDegree m := pow_le_pow_right₀ (by norm_num) hm
  omega

/-- On any nonempty finite index type $\iota$, the constant integer tuple
$\lambda = (2, \dots, 2) : \iota \to \mathbb{Z}$ is non-resonant yet fails to satisfy
`HasUnitResonanceDenoms` because $\Delta_{2 e_i, i}(2, \dots, 2) = 2 \notin \mathbb{Z}^\times$. -/
theorem not_hasUnitResonanceDenoms_const_two_int {ι : Type*} [Fintype ι] [Nonempty ι] :
    ¬ HasUnitResonanceDenoms (fun _ : ι ↦ (2 : ℤ)) := by
  classical
  obtain ⟨i⟩ := ‹Nonempty ι›
  intro h
  have hu : IsUnit (resonanceDenom (fun _ : ι ↦ (2 : ℤ)) (Pi.single i 2) i) :=
    h.isUnit_resonanceDenom (Pi.single i 2) (by simp) i
  rw [resonanceDenom_const, multiIndexDegree_single] at hu
  rcases Int.isUnit_iff.mp hu with h1 | hm1 <;> omega

end ConcreteWitnesses

end Dynamics
