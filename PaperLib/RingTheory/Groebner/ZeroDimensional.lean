module

public import PaperLib.RingTheory.Groebner.InitialIdealDim
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.Nullstellensatz

import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.FieldTheory.Minpoly.Finite
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.Tactic.Linarith
import TauCeti.RingTheory.MvPolynomial.MonomialOrder

/-!
# Zero-Dimensional Polynomial Ideals and the Gröbner Finiteness Theorem

This module develops the pure-power leading-monomial criterion (`MonomialOrder.HasPurePowerLeading`)
and the Finiteness Theorem for zero-dimensional multivariate polynomial ideals via Gröbner bases:

1. **Univariate specialization and pure-power leading monomials**: leading-term formula for
   `Polynomial.aeval (MvPolynomial.X i) P` (building on `Polynomial.toMvPolynomial_injective`,
   `MonomialOrder.degree_toMvPolynomial`, and `MonomialOrder.leadingCoeff_toMvPolynomial`);
   `MonomialOrder.HasPurePowerLeading` with monotonicity, Gröbner invariance from witness
   polynomials in `I`, behavior on `⊤` and `⊥`, `1 ≤ d` on proper ideals, and initial-ideal
   characterization over a field.
2. **Standard monomials, quotient finite-dimensionality, Krull dimension, and univariate
   elimination**: equivalences between `(m.standardMonomials I).Finite`, pure-power monomials in
   `m.initialIdeal I`, `m.HasPurePowerLeading G`, `Module.Finite K (MvPolynomial σ K ⧸ I)`, and
   `ringKrullDim (MvPolynomial σ K ⧸ I) ≤ 0`, the Cartesian box bound
   `(m.standardMonomials I).ncard ≤ ∏ i, d i`, `Module.finrank` identity, and monic univariate
   elimination polynomials `Polynomial.aeval (MvPolynomial.X i) P ∈ I`.
3. **Affine zero-locus finiteness**: finiteness and degree-product bound for
   `{x : σ → L | ∀ f ∈ I, MvPolynomial.aeval x f = 0}` over any integral-domain `K`-algebra `L`,
   plus the six-way `List.TFAE` equivalence over algebraically closed fields.
4. **Concrete witnesses in `MvPolynomial (Fin 2) ℚ`**: positive witness
   `Ideal.span {X 0 ^ 2 - 1, X 1 - X 0}` and sharpness witnesses
   `Ideal.span {X 0 ^ 2 + X 1 ^ 2 + 1}` and `Ideal.span {X 0}`.

## Main declarations

- Pure-power API: `leadingTerm_aeval_X`, `HasPurePowerLeading`,
  `HasPurePowerLeading.mono`, `IsGroebnerBasis.hasPurePowerLeading_iff_ideal`,
  `IsGroebnerBasis.hasPurePowerLeading_of_forall_exists`,
  `IsGroebnerBasis.hasPurePowerLeading_of_forall_aeval_X_mem`, `hasPurePowerLeading_top`,
  `not_hasPurePowerLeading_bot`, `one_le_of_degree_eq_single_of_ne_top`,
  `IsGroebnerBasis.hasPurePowerLeading_iff`, `HasPurePowerLeading.exists_pos_of_ne_top`.
- Standard monomials, dimension, and elimination:
  `finite_and_ncard_standardMonomials_le_prod`, `ncard_standardMonomials_le_prod`,
  `finite_standardMonomials_iff_forall_exists_monomial`,
  `IsGroebnerBasis.finite_standardMonomials_iff_hasPurePowerLeading`,
  `moduleFinite_quotient_iff_finite_standardMonomials`,
  `finrank_quotient_eq_ncard_standardMonomials`,
  `finrank_quotient_le_prod_of_monomial_mem_initialIdeal`,
  `HasPurePowerLeading.moduleFinite_quotient`,
  `ringKrullDim_quotient_le_zero_iff_finite_standardMonomials`,
  `ringKrullDim_quotient_eq_zero_iff`, `MvPolynomial.exists_monic_aeval_X_mem_of_moduleFinite`,
  `HasPurePowerLeading.exists_monic_aeval_X_mem`.
- Zero loci and witnesses: `MvPolynomial.setOf_forall_aeval_eq_zero_span`,
  `MvPolynomial.finite_setOf_forall_aeval_eq_zero_of_moduleFinite`,
  `MvPolynomial.ncard_setOf_forall_aeval_eq_zero_le_prod`,
  `HasPurePowerLeading.finite_setOf_forall_aeval_eq_zero`,
  `HasPurePowerLeading.finite_setOf_forall_aeval_eq_zero_of_subset_span`,
  `HasPurePowerLeading.finite_zeroLocus`,
  `IsGroebnerBasis.finite_zeroLocus_iff_hasPurePowerLeading`,
  `IsGroebnerBasis.finite_zeroLocus_tfae`,
  `IsGroebnerBasis.finite_zeroLocus_ext_iff_hasPurePowerLeading`,
  `hasPurePowerLeading_witness_diagonal_quad`,
  `empty_zeroLocus_and_not_hasPurePowerLeading_sum_sq_add_one`,
  `purePower_zero_only_and_infinite_zeroLocus_span_X_zero`.

## References

* Valeria Giunta, Thomas Hillen, Mark A. Lewis, Jonathan R. Potts, *Detecting minimum energy
  states and multi-stability in nonlocal advection-diffusion models for interacting species*,
  arXiv:2206.07398 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open MvPolynomial
open scoped MonomialOrder

/-! ### 1. Univariate polynomial specialization and pure-power leading monomials -/

namespace MonomialOrder

section PurePowerCommSemiring

variable {σ R : Type*} [CommSemiring R]

private lemma eq_single_apply_of_le_single {α : σ →₀ ℕ} {i : σ} {d : ℕ}
    (hle : α ≤ Finsupp.single i d) : α = Finsupp.single i (α i) := by
  classical
  ext j; by_cases hji : j = i
  · subst hji; simp
  · have hj0 : α j ≤ 0 := by simpa [Finsupp.single_eq_of_ne hji] using hle j
    simp [Nat.eq_zero_of_le_zero hj0, Finsupp.single_eq_of_ne hji]

private lemma eq_single_apply_of_support_subset_singleton {α : σ →₀ ℕ} {i : σ}
    (hsub : (α.support : Set σ) ⊆ {i}) : α = Finsupp.single i (α i) := by
  classical
  ext j; by_cases hji : j = i
  · subst hji; simp
  · have hj0 : α j = 0 := by
      by_contra hne
      exact hji (Set.mem_singleton_iff.1 (hsub (Finsupp.mem_support_iff.2 hne)))
    simp [hj0, Finsupp.single_eq_of_ne hji]

/-- For every monomial order `m`, variable `i : σ`, and `P : Polynomial R`, the `m`-leading term of
`Polynomial.aeval (MvPolynomial.X i) P` is `monomial (Finsupp.single i P.natDegree) P.leadingCoeff`.
-/
theorem leadingTerm_aeval_X (m : MonomialOrder σ) (i : σ) (P : Polynomial R) :
    m.leadingTerm (Polynomial.aeval (X i : MvPolynomial σ R) P) =
      monomial (Finsupp.single i P.natDegree) P.leadingCoeff := by
  change m.leadingTerm (Polynomial.toMvPolynomial i P) = _
  rw [leadingTerm, m.degree_toMvPolynomial P i, m.leadingCoeff_toMvPolynomial P i]

/-- A set of multivariate polynomials `G` has *pure-power leading monomials* with respect to `m` if
for every variable `i : σ` there exist `g ∈ G` with `g ≠ 0` and `d : ℕ` such that
`m.degree g = Finsupp.single i d`. -/
def HasPurePowerLeading (m : MonomialOrder σ) (G : Set (MvPolynomial σ R)) : Prop :=
  ∀ i : σ, ∃ g ∈ G, g ≠ 0 ∧ ∃ d : ℕ, m.degree g = Finsupp.single i d

theorem hasPurePowerLeading_def (m : MonomialOrder σ) (G : Set (MvPolynomial σ R)) :
    m.HasPurePowerLeading G =
      ∀ i : σ, ∃ g ∈ G, g ≠ 0 ∧ ∃ d : ℕ, m.degree g = Finsupp.single i d :=
  rfl

@[simp, grind =]
theorem hasPurePowerLeading_iff {m : MonomialOrder σ} {G : Set (MvPolynomial σ R)} :
    m.HasPurePowerLeading G ↔
      ∀ i : σ, ∃ g ∈ G, g ≠ 0 ∧ ∃ d : ℕ, m.degree g = Finsupp.single i d :=
  Iff.rfl

variable {m : MonomialOrder σ} {G G' G₁ G₂ : Set (MvPolynomial σ R)}
  {I : Ideal (MvPolynomial σ R)}

/-- Enlarging a set of polynomials preserves `HasPurePowerLeading`. -/
theorem HasPurePowerLeading.mono (h : m.HasPurePowerLeading G) (hGG' : G ⊆ G') :
    m.HasPurePowerLeading G' :=
  fun i ↦ let ⟨g, hg, hg0, hd⟩ := h i; ⟨g, hGG' hg, hg0, hd⟩

/-- If `G ⊆ I` has pure-power leading monomials, then `(I : Set _)` also has pure-power leading
monomials. -/
theorem HasPurePowerLeading.ideal (h : m.HasPurePowerLeading G) (hGI : G ⊆ I) :
    m.HasPurePowerLeading (I : Set (MvPolynomial σ R)) :=
  h.mono hGI

/-- Removing `0` from `G` does not affect `HasPurePowerLeading`. -/
theorem hasPurePowerLeading_sdiff_singleton_zero :
    m.HasPurePowerLeading (G \ {0}) ↔ m.HasPurePowerLeading G := by
  refine ⟨fun h ↦ h.mono Set.sdiff_subset, fun h i ↦ ?_⟩
  obtain ⟨g, hg, hg0, hd⟩ := h i
  exact ⟨g, ⟨hg, hg0⟩, hg0, hd⟩

/-- Witness constructor for an ideal: if for each `i : σ` some nonzero `f ∈ I` has pure-power
`m`-leading exponent `Finsupp.single i d`, then `(I : Set _)` satisfies `HasPurePowerLeading`. -/
theorem hasPurePowerLeading_ideal_of_forall_exists
    (h : ∀ i : σ, ∃ f ∈ I, f ≠ 0 ∧ ∃ d : ℕ, m.degree f = Finsupp.single i d) :
    m.HasPurePowerLeading (I : Set (MvPolynomial σ R)) :=
  h

/-- If `(I : Set _)` satisfies `m.HasPurePowerLeading`, then every `m`-Gröbner basis `G` of `I`
satisfies `m.HasPurePowerLeading G`. -/
theorem IsGroebnerBasis.hasPurePowerLeading_of_ideal (hG : m.IsGroebnerBasis G I)
    (hI : m.HasPurePowerLeading (I : Set (MvPolynomial σ R))) :
    m.HasPurePowerLeading G := by
  intro i
  obtain ⟨f, hfI, hf0, d, hfd⟩ := hI i
  obtain ⟨g, hgG, hg0, hgf⟩ := hG.exists_degree_le_degree hfI hf0
  exact ⟨g, hgG, hg0, m.degree g i, eq_single_apply_of_le_single (hfd ▸ hgf)⟩

/-- An `m`-Gröbner basis `G` of `I` has pure-power leading monomials iff `I` itself does. -/
theorem IsGroebnerBasis.hasPurePowerLeading_iff_ideal (hG : m.IsGroebnerBasis G I) :
    m.HasPurePowerLeading G ↔ m.HasPurePowerLeading (I : Set (MvPolynomial σ R)) :=
  ⟨fun h ↦ h.ideal hG.subset, hG.hasPurePowerLeading_of_ideal⟩

/-- Witness constructor for Gröbner bases: if for every `i : σ` there exists a nonzero `f ∈ I`
with `m.degree f = Finsupp.single i d`, then every `m`-Gröbner basis `G` of `I` satisfies
`m.HasPurePowerLeading G`. -/
theorem IsGroebnerBasis.hasPurePowerLeading_of_forall_exists (hG : m.IsGroebnerBasis G I)
    (h : ∀ i : σ, ∃ f ∈ I, f ≠ 0 ∧ ∃ d : ℕ, m.degree f = Finsupp.single i d) :
    m.HasPurePowerLeading G :=
  hG.hasPurePowerLeading_of_ideal h

/-- Any two `m`-Gröbner bases of the same ideal satisfy `HasPurePowerLeading` simultaneously. -/
theorem IsGroebnerBasis.hasPurePowerLeading_congr (hG₁ : m.IsGroebnerBasis G₁ I)
    (hG₂ : m.IsGroebnerBasis G₂ I) :
    m.HasPurePowerLeading G₁ ↔ m.HasPurePowerLeading G₂ :=
  hG₁.hasPurePowerLeading_iff_ideal.trans hG₂.hasPurePowerLeading_iff_ideal.symm

/-- If for each `i : σ` the ideal `I` contains a nonzero univariate polynomial in `X i`, then every
`m`-Gröbner basis `G` of `I` satisfies `m.HasPurePowerLeading G`. -/
theorem IsGroebnerBasis.hasPurePowerLeading_of_forall_aeval_X_mem (hG : m.IsGroebnerBasis G I)
    (h : ∀ i : σ, ∃ P : Polynomial R, P ≠ 0 ∧ Polynomial.aeval (X i) P ∈ I) :
    m.HasPurePowerLeading G :=
  hG.hasPurePowerLeading_of_forall_exists fun i ↦
    let ⟨P, hP0, hPI⟩ := h i
    ⟨Polynomial.aeval (X i) P, hPI,
      (map_ne_zero_iff (Polynomial.toMvPolynomial i) (Polynomial.toMvPolynomial_injective i)).2 hP0,
      P.natDegree, m.degree_toMvPolynomial P i⟩

/-- Over any nontrivial commutative semiring, the unit ideal `⊤` satisfies `HasPurePowerLeading`. -/
theorem hasPurePowerLeading_top [Nontrivial R] (m : MonomialOrder σ) :
    m.HasPurePowerLeading ((⊤ : Ideal (MvPolynomial σ R)) : Set (MvPolynomial σ R)) :=
  fun _ ↦ ⟨1, Submodule.mem_top, one_ne_zero, 0, by simp⟩

/-- Over any nontrivial commutative semiring, every `m`-Gröbner basis of `⊤` satisfies
`HasPurePowerLeading`. -/
theorem IsGroebnerBasis.hasPurePowerLeading_top [Nontrivial R]
    (hG : m.IsGroebnerBasis G (⊤ : Ideal (MvPolynomial σ R))) :
    m.HasPurePowerLeading G :=
  hG.hasPurePowerLeading_of_ideal (MonomialOrder.hasPurePowerLeading_top m)

/-- In a nonempty variable set, the zero ideal `⊥` does not satisfy `HasPurePowerLeading`. -/
theorem not_hasPurePowerLeading_bot [Nonempty σ] (m : MonomialOrder σ) :
    ¬ m.HasPurePowerLeading ((⊥ : Ideal (MvPolynomial σ R)) : Set (MvPolynomial σ R)) := by
  intro h; obtain ⟨i⟩ := ‹Nonempty σ›; obtain ⟨_, hg, hg0, -⟩ := h i
  exact hg0 (Ideal.mem_bot.1 hg)

/-- On a proper ideal `I ≠ ⊤`, any `g ∈ I` with unit `m`-leading coefficient and pure-power
leading exponent `m.degree g = Finsupp.single i d` satisfies `1 ≤ d`. -/
theorem one_le_of_degree_eq_single_of_ne_top (hI : I ≠ ⊤) {g : MvPolynomial σ R} (hgI : g ∈ I)
    (hu : IsUnit (m.leadingCoeff g)) {i : σ} {d : ℕ} (hdeg : m.degree g = Finsupp.single i d) :
    1 ≤ d := by
  by_contra hd
  have hdeg0 : m.degree g = 0 := by simp [hdeg, Nat.eq_zero_of_not_pos hd]
  have hunit : IsUnit g := eq_C_of_degree_eq_zero hdeg0 ▸ hu.map C
  exact hI ((Ideal.eq_top_iff_one I).2 ((Ideal.unit_mul_mem_iff_mem I hunit).1 (by simpa)))

end PurePowerCommSemiring

section PurePowerField

variable {σ K : Type*} [Field K] {m : MonomialOrder σ} {G : Set (MvPolynomial σ K)}
  {I : Ideal (MvPolynomial σ K)}

/-- Over a field `K`, `(I : Set _)` satisfies `m.HasPurePowerLeading` iff for every `i : σ` some
pure power `monomial (Finsupp.single i d) 1` belongs to `m.initialIdeal I`. -/
theorem hasPurePowerLeading_ideal_iff_initialIdeal :
    m.HasPurePowerLeading (I : Set (MvPolynomial σ K)) ↔
      ∀ i : σ, ∃ d : ℕ, monomial (Finsupp.single i d) (1 : K) ∈ m.initialIdeal I := by
  refine ⟨fun h i ↦ ?_, fun h i ↦ ?_⟩
  · obtain ⟨g, hgI, hg0, d, hgd⟩ := h i
    exact ⟨d, hgd ▸ monomial_degree_mem_initialIdeal hgI hg0⟩
  · obtain ⟨d, hd⟩ := h i
    obtain ⟨f, hfI, hf0, hfd⟩ := monomial_mem_initialIdeal_iff.1 hd
    exact ⟨f, hfI, hf0, m.degree f i, eq_single_apply_of_le_single hfd⟩

/-- Over a field `K`, an `m`-Gröbner basis `G` of `I` satisfies `m.HasPurePowerLeading G` iff for
every `i : σ` some pure power `monomial (Finsupp.single i d) 1` lies in `m.initialIdeal I`. -/
theorem IsGroebnerBasis.hasPurePowerLeading_iff (hG : m.IsGroebnerBasis G I) :
    m.HasPurePowerLeading G ↔
      ∀ i : σ, ∃ d : ℕ, monomial (Finsupp.single i d) (1 : K) ∈ m.initialIdeal I :=
  hG.hasPurePowerLeading_iff_ideal.trans hasPurePowerLeading_ideal_iff_initialIdeal

/-- Over a field `K`, if `I ≠ ⊤` and `G ⊆ I` satisfies `m.HasPurePowerLeading G`, then for every
`i : σ` there exists `g ∈ G` with `g ≠ 0` and `m.degree g = Finsupp.single i d` with `1 ≤ d`. -/
theorem HasPurePowerLeading.exists_pos_of_ne_top (h : m.HasPurePowerLeading G) (hGI : G ⊆ I)
    (hI : I ≠ ⊤) (i : σ) :
    ∃ g ∈ G, g ≠ 0 ∧ ∃ d : ℕ, 1 ≤ d ∧ m.degree g = Finsupp.single i d := by
  obtain ⟨g, hgG, hg0, d, hdeg⟩ := h i
  exact ⟨g, hgG, hg0, d,
    one_le_of_degree_eq_single_of_ne_top hI (hGI hgG) (m.isUnit_leadingCoeff.2 hg0) hdeg, hdeg⟩

end PurePowerField

/-! ### 2. Standard monomials, quotient dimension, Krull dimension, and univariate elimination -/

section StandardMonomialsAnySigma

variable {σ K : Type*} [Field K]

/-- For an arbitrary variable set `σ` over a field `K`, if `m.standardMonomials I` is finite, then
every `i : σ` admits a pure power `monomial (Finsupp.single i d) 1` in `m.initialIdeal I`. -/
theorem exists_monomial_single_mem_initialIdeal_of_finite_standardMonomials {m : MonomialOrder σ}
    {I : Ideal (MvPolynomial σ K)} (hfin : (m.standardMonomials I).Finite) (i : σ) :
    ∃ d : ℕ, monomial (Finsupp.single i d) (1 : K) ∈ m.initialIdeal I := by
  by_contra hall
  push Not at hall
  have : Finite (m.standardMonomials I) := hfin.to_subtype
  have : Finite ℕ := Finite.of_injective
    (fun d : ℕ ↦ (⟨Finsupp.single i d,
      mem_standardMonomials_iff_monomial_notMem_initialIdeal.2 (hall d)⟩ : m.standardMonomials I))
    fun a b hab ↦ by simpa using congr_arg (fun x : m.standardMonomials I ↦ x.val i) hab
  exact not_finite ℕ

/-- Over any field `K` and arbitrary variable set `σ`, `MvPolynomial σ K ⧸ I` is finite-dimensional
over `K` if and only if `m.standardMonomials I` is finite. -/
theorem moduleFinite_quotient_iff_finite_standardMonomials (m : MonomialOrder σ)
    (I : Ideal (MvPolynomial σ K)) :
    Module.Finite K (MvPolynomial σ K ⧸ I) ↔ (m.standardMonomials I).Finite := by
  let b := (m.isGroebnerBasis_self I).basisQuotient fun _ _ hg ↦ m.isUnit_leadingCoeff.2 hg
  refine ⟨fun _ ↦ ?_, fun hfin ↦ ?_⟩
  · have : Finite (m.standardMonomials I) := (FiniteDimensional.fintypeBasisIndex b).finite
    exact Set.toFinite _
  · have : Finite (m.standardMonomials I) := hfin.to_subtype
    exact Module.Finite.of_basis b

/-- Over any field `K` and arbitrary variable set `σ`, `Module.finrank K (MvPolynomial σ K ⧸ I)`
equals `(m.standardMonomials I).ncard` (both coinciding with `Nat.card ↥(m.standardMonomials I)`
and vanishing together when `(m.standardMonomials I)` is infinite). -/
theorem finrank_quotient_eq_ncard_standardMonomials (m : MonomialOrder σ)
    (I : Ideal (MvPolynomial σ K)) :
    Module.finrank K (MvPolynomial σ K ⧸ I) = (m.standardMonomials I).ncard := by
  let b := (m.isGroebnerBasis_self I).basisQuotient fun _ _ hg ↦ m.isUnit_leadingCoeff.2 hg
  rw [Module.finrank_eq_nat_card_basis b, Nat.card_coe_set_eq]

end StandardMonomialsAnySigma

section StandardMonomialsFintype

variable {σ K : Type*} [Field K] [Fintype σ] {m : MonomialOrder σ} {I : Ideal (MvPolynomial σ K)}

/-- Over a field `K` on `[Fintype σ]`, if `monomial (Finsupp.single i (d i)) 1 ∈ m.initialIdeal I`
for every `i : σ`, then `m.standardMonomials I` is finite of cardinality at most `∏ i, d i`. -/
theorem finite_and_ncard_standardMonomials_le_prod {d : σ → ℕ}
    (hd : ∀ i : σ, monomial (Finsupp.single i (d i)) (1 : K) ∈ m.initialIdeal I) :
    (m.standardMonomials I).Finite ∧ (m.standardMonomials I).ncard ≤ ∏ i : σ, d i := by
  classical
  let box : Finset (σ → ℕ) := Fintype.piFinset fun i : σ ↦ Finset.range (d i)
  have hmem_box : ∀ α : m.standardMonomials I, (fun i : σ ↦ α.val i) ∈ box := by
    rintro ⟨α, hα⟩
    refine Fintype.mem_piFinset.2 fun i ↦ Finset.mem_range.2 ?_
    by_contra hge
    have hle : Finsupp.single i (d i) ≤ α := fun j ↦ by
      by_cases hji : j = i
      · subst hji; simpa using Nat.le_of_not_lt hge
      · simp [Finsupp.single_eq_of_ne hji]
    obtain ⟨f, hfI, hf0, hfd⟩ := monomial_mem_initialIdeal_iff.1 (hd i)
    exact (mem_standardMonomials_iff.1 hα) f hfI hf0 (hfd.trans hle)
  let emb : m.standardMonomials I → box := fun α ↦ ⟨fun i ↦ α.val i, hmem_box α⟩
  have hemb_inj : Function.Injective emb := fun a b hab ↦
    Subtype.ext (Finsupp.ext fun i ↦ congr_fun (congr_arg Subtype.val hab) i)
  have : Finite (m.standardMonomials I) := Finite.of_injective emb hemb_inj
  refine ⟨Set.toFinite _, ?_⟩
  rw [← Nat.card_coe_set_eq]
  calc Nat.card (m.standardMonomials I)
      ≤ box.card := (Nat.card_le_card_of_injective emb hemb_inj).trans_eq (by simp)
    _ = ∏ i : σ, d i := by simp [box, Fintype.card_piFinset]

/-- Explicit Cartesian box bound on standard monomials: if `monomial (Finsupp.single i (d i)) 1 ∈
m.initialIdeal I` for every `i : σ`, then `(m.standardMonomials I).ncard ≤ ∏ i, d i`. -/
theorem ncard_standardMonomials_le_prod {d : σ → ℕ}
    (hd : ∀ i : σ, monomial (Finsupp.single i (d i)) (1 : K) ∈ m.initialIdeal I) :
    (m.standardMonomials I).ncard ≤ ∏ i : σ, d i :=
  (finite_and_ncard_standardMonomials_le_prod hd).2

/-- Over a field `K` on `[Fintype σ]`, if `monomial (Finsupp.single i (d i)) 1 ∈ m.initialIdeal I`
for every `i : σ`, then `Module.finrank K (MvPolynomial σ K ⧸ I) ≤ ∏ i, d i`. -/
theorem finrank_quotient_le_prod_of_monomial_mem_initialIdeal {d : σ → ℕ}
    (hd : ∀ i : σ, monomial (Finsupp.single i (d i)) (1 : K) ∈ m.initialIdeal I) :
    Module.finrank K (MvPolynomial σ K ⧸ I) ≤ ∏ i : σ, d i :=
  (finrank_quotient_eq_ncard_standardMonomials m I).trans_le (ncard_standardMonomials_le_prod hd)

end StandardMonomialsFintype

section StandardMonomialsFinite

variable {σ K : Type*} [Field K] [Finite σ] {m : MonomialOrder σ} {G : Set (MvPolynomial σ K)}
  {I : Ideal (MvPolynomial σ K)}

/-- Over a field `K` in finitely many variables, `m.standardMonomials I` is finite iff for every
`i : σ` some pure power `monomial (Finsupp.single i d) 1` lies in `m.initialIdeal I`. -/
theorem finite_standardMonomials_iff_forall_exists_monomial :
    (m.standardMonomials I).Finite ↔
      ∀ i : σ, ∃ d : ℕ, monomial (Finsupp.single i d) (1 : K) ∈ m.initialIdeal I := by
  classical
  let _ : Fintype σ := Fintype.ofFinite σ
  refine ⟨exists_monomial_single_mem_initialIdeal_of_finite_standardMonomials, fun h ↦ ?_⟩
  choose d hd using h
  exact (finite_and_ncard_standardMonomials_le_prod hd).1

/-- Over a field `K` in finitely many variables, for any `m`-Gröbner basis `G` of `I`,
`m.standardMonomials I` is finite if and only if `m.HasPurePowerLeading G`. -/
theorem IsGroebnerBasis.finite_standardMonomials_iff_hasPurePowerLeading
    (hG : m.IsGroebnerBasis G I) :
    (m.standardMonomials I).Finite ↔ m.HasPurePowerLeading G :=
  finite_standardMonomials_iff_forall_exists_monomial.trans hG.hasPurePowerLeading_iff.symm

/-- Over a field `K` in finitely many variables, `m.HasPurePowerLeading G` for `G ⊆ I` implies
`(m.standardMonomials I).Finite`. -/
theorem HasPurePowerLeading.finite_standardMonomials (h : m.HasPurePowerLeading G) (hGI : G ⊆ I) :
    (m.standardMonomials I).Finite :=
  (m.isGroebnerBasis_self I).finite_standardMonomials_iff_hasPurePowerLeading.2 (h.ideal hGI)

/-- Over a field `K` in finitely many variables, `m.HasPurePowerLeading G` for `G ⊆ I` implies
`Module.Finite K (MvPolynomial σ K ⧸ I)`. -/
theorem HasPurePowerLeading.moduleFinite_quotient (h : m.HasPurePowerLeading G) (hGI : G ⊆ I) :
    Module.Finite K (MvPolynomial σ K ⧸ I) :=
  (moduleFinite_quotient_iff_finite_standardMonomials m I).2 (h.finite_standardMonomials hGI)

/-- Over a field `K` in finitely many variables, for any `m`-Gröbner basis `G` of `I`,
`Module.Finite K (MvPolynomial σ K ⧸ I)` holds if and only if `m.HasPurePowerLeading G`. -/
theorem IsGroebnerBasis.moduleFinite_quotient_iff_hasPurePowerLeading
    (hG : m.IsGroebnerBasis G I) :
    Module.Finite K (MvPolynomial σ K ⧸ I) ↔ m.HasPurePowerLeading G :=
  (moduleFinite_quotient_iff_finite_standardMonomials m I).trans
    hG.finite_standardMonomials_iff_hasPurePowerLeading

private lemma ringKrullDim_le_zero_of_moduleFinite {A : Type*} [CommRing A] [Algebra K A]
    [Module.Finite K A] : ringKrullDim A ≤ 0 := by
  have hle : Ring.KrullDimLE 0 A := Ring.krullDimLE_zero_iff.2 fun P hP ↦ by
    have : P.IsPrime := hP
    have hmax : (Ideal.under K P).IsMaximal := by
      rcases Ideal.eq_bot_or_top (Ideal.under K P) with hbot | htop
      · rw [hbot]; exact Ideal.bot_isMaximal
      · exact ((Ideal.IsPrime.under K P).ne_top htop).elim
    exact Ideal.isMaximal_of_isIntegral_of_isMaximal_under (R := K) P hmax
  simpa using (Ring.krullDimLE_iff (n := 0) (R := A)).1 hle

/-- Over a field `K` in finitely many variables, `ringKrullDim (MvPolynomial σ K ⧸ m.initialIdeal I)
≤ 0` if and only if `m.standardMonomials I` is finite. -/
theorem ringKrullDim_quotient_initialIdeal_le_zero_iff
    (m : MonomialOrder σ) (I : Ideal (MvPolynomial σ K)) :
    ringKrullDim (MvPolynomial σ K ⧸ m.initialIdeal I) ≤ 0 ↔ (m.standardMonomials I).Finite := by
  classical
  refine ⟨fun hdim ↦ finite_standardMonomials_iff_forall_exists_monomial.2 fun i ↦ ?_,
    fun hfin ↦ ?_⟩
  · by_contra hall
    push Not at hall
    have havoid : ∀ α : σ →₀ ℕ, (α.support : Set σ) ⊆ ({i} : Finset σ) →
        monomial α (1 : K) ∉ m.initialIdeal I := fun α hα ↦ by
      have hαeq : α = Finsupp.single i (α i) :=
        eq_single_apply_of_support_subset_singleton (by simpa using hα)
      rw [hαeq]; exact hall (α i)
    have h1 : (({i} : Finset σ).card : WithBot ℕ∞) ≤
        ringKrullDim (MvPolynomial σ K ⧸ m.initialIdeal I) := by
      rw [ringKrullDim_quotient_initialIdeal_eq_iSup]
      exact le_iSup₂_of_le {i} havoid le_rfl
    have h10 : (1 : WithBot ℕ∞) ≤ 0 :=
      (by simp : (1 : WithBot ℕ∞) = ({i} : Finset σ).card).trans_le (h1.trans hdim)
    exact absurd h10 (by decide)
  · have : Module.Finite K (MvPolynomial σ K ⧸ m.initialIdeal I) :=
      (moduleFinite_quotient_iff_finite_standardMonomials m (m.initialIdeal I)).2
        (by rwa [standardMonomials_initialIdeal])
    exact ringKrullDim_le_zero_of_moduleFinite (K := K)

/-- Over a field `K` in finitely many variables, `ringKrullDim (MvPolynomial σ K ⧸ I) ≤ 0` if and
only if `m.standardMonomials I` is finite. -/
theorem ringKrullDim_quotient_le_zero_iff_finite_standardMonomials
    (m : MonomialOrder σ) (I : Ideal (MvPolynomial σ K)) :
    ringKrullDim (MvPolynomial σ K ⧸ I) ≤ 0 ↔ (m.standardMonomials I).Finite := by
  refine ⟨fun hdim ↦ (ringKrullDim_quotient_initialIdeal_le_zero_iff m I).1
    ((ringKrullDim_quotient_initialIdeal_le m I).trans hdim), fun hfin ↦ ?_⟩
  have : Module.Finite K (MvPolynomial σ K ⧸ I) :=
    (moduleFinite_quotient_iff_finite_standardMonomials m I).2 hfin
  exact ringKrullDim_le_zero_of_moduleFinite (K := K)

/-- Over a field `K` in finitely many variables, `ringKrullDim (MvPolynomial σ K ⧸ I) = 0` iff
`I ≠ ⊤` and `(m.standardMonomials I).Finite`. -/
theorem ringKrullDim_quotient_eq_zero_iff :
    ringKrullDim (MvPolynomial σ K ⧸ I) = 0 ↔ I ≠ ⊤ ∧ (m.standardMonomials I).Finite := by
  by_cases hI : I = ⊤
  · subst hI
    have : Subsingleton (MvPolynomial σ K ⧸ (⊤ : Ideal (MvPolynomial σ K))) :=
      Ideal.Quotient.subsingleton_iff.2 rfl
    simp [ringKrullDim_eq_bot_of_subsingleton]
  · have : Nontrivial (MvPolynomial σ K ⧸ I) := Ideal.Quotient.nontrivial_iff.2 hI
    exact ⟨fun h0 ↦ ⟨hI, (ringKrullDim_quotient_le_zero_iff_finite_standardMonomials m I).1 h0.le⟩,
      fun ⟨_, hfin⟩ ↦ le_antisymm
        ((ringKrullDim_quotient_le_zero_iff_finite_standardMonomials m I).2 hfin)
        ringKrullDim_nonneg_of_nontrivial⟩

end StandardMonomialsFinite

end MonomialOrder

namespace MvPolynomial

/-- **Univariate elimination theorem (finite-dimensional quotient form).** Whenever
`MvPolynomial σ K ⧸ I` is finite-dimensional over a field `K`, every variable `i : σ` admits a
monic nonzero univariate polynomial `P : Polynomial K` with
`P.natDegree ≤ Module.finrank K (MvPolynomial σ K ⧸ I)` (and `1 ≤ P.natDegree` when `I ≠ ⊤`) such
that `Polynomial.aeval (MvPolynomial.X i) P ∈ I`. -/
theorem exists_monic_aeval_X_mem_of_moduleFinite {σ K : Type*} [Field K]
    {I : Ideal (MvPolynomial σ K)} [Module.Finite K (MvPolynomial σ K ⧸ I)] (i : σ) :
    ∃ P : Polynomial K, P.Monic ∧ P ≠ 0 ∧
      P.natDegree ≤ Module.finrank K (MvPolynomial σ K ⧸ I) ∧
      (I ≠ ⊤ → 1 ≤ P.natDegree) ∧
      Polynomial.aeval (X i) P ∈ I := by
  let xbar : MvPolynomial σ K ⧸ I := Ideal.Quotient.mk I (X i)
  let P : Polynomial K := minpoly K xbar
  have hint : IsIntegral K xbar := Algebra.IsIntegral.isIntegral xbar
  have hmon : P.Monic := minpoly.monic hint
  have hmem : Polynomial.aeval (X i) P ∈ I := by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    change (Ideal.Quotient.mkₐ K I) (Polynomial.aeval (X i) P) = 0
    rw [← Polynomial.aeval_algHom_apply, Ideal.Quotient.mkₐ_eq_mk]
    exact minpoly.aeval K xbar
  refine ⟨P, hmon, hmon.ne_zero, minpoly.natDegree_le xbar, fun hI ↦ ?_, hmem⟩
  by_contra h0
  rw [Polynomial.eq_one_of_monic_natDegree_zero hmon (Nat.eq_zero_of_not_pos h0), map_one] at hmem
  exact hI ((Ideal.eq_top_iff_one I).2 hmem)

end MvPolynomial

namespace MonomialOrder

/-- **Univariate elimination theorem (pure-power Gröbner form).** Over a field `K` in finitely many
variables, if `G ⊆ I` satisfies `m.HasPurePowerLeading G`, then for every `i : σ` there exists a
monic nonzero `P : Polynomial K` with `P.natDegree ≤ Module.finrank K (MvPolynomial σ K ⧸ I)` (and
`1 ≤ P.natDegree` when `I ≠ ⊤`) such that `Polynomial.aeval (MvPolynomial.X i) P ∈ I`. -/
theorem HasPurePowerLeading.exists_monic_aeval_X_mem {σ K : Type*} [Field K] [Finite σ]
    {m : MonomialOrder σ} {G : Set (MvPolynomial σ K)} {I : Ideal (MvPolynomial σ K)}
    (h : m.HasPurePowerLeading G) (hGI : G ⊆ I) (i : σ) :
    ∃ P : Polynomial K, P.Monic ∧ P ≠ 0 ∧
      P.natDegree ≤ Module.finrank K (MvPolynomial σ K ⧸ I) ∧
      (I ≠ ⊤ → 1 ≤ P.natDegree) ∧
      Polynomial.aeval (X i) P ∈ I := by
  have : Module.Finite K (MvPolynomial σ K ⧸ I) := h.moduleFinite_quotient hGI
  exact MvPolynomial.exists_monic_aeval_X_mem_of_moduleFinite i

end MonomialOrder

/-! ### 3. Finiteness of affine zero loci over domain extensions and algebraically closed fields -/

namespace MvPolynomial

section DomainExtension

/-- For any commutative semiring `R`, `R`-algebra `L`, and generating set `S ⊆ MvPolynomial σ R`,
the common `L`-zero locus of `Ideal.span S` coincides with that of `S`. -/
theorem setOf_forall_aeval_eq_zero_span {σ R L : Type*} [CommSemiring R] [CommSemiring L]
    [Algebra R L] (S : Set (MvPolynomial σ R)) :
    {x : σ → L | ∀ f ∈ Ideal.span S, aeval x f = 0} =
      {x : σ → L | ∀ f ∈ S, aeval x f = 0} := by
  ext x
  simp only [Set.mem_ofPred_eq]
  exact ⟨fun hx f hf ↦ hx f (Ideal.subset_span hf), fun hx f hf ↦
    (Ideal.span_le.2 (fun g hg ↦ hx g hg) :
      Ideal.span S ≤ RingHom.ker (aeval (R := R) x).toRingHom) hf⟩

private noncomputable def setOfForallAevalEqZeroEquivAlgHom {σ R L : Type*} [CommRing R]
    [CommRing L] [Algebra R L] (I : Ideal (MvPolynomial σ R)) :
    {x : σ → L | ∀ f ∈ I, aeval x f = 0} ≃ ((MvPolynomial σ R ⧸ I) →ₐ[R] L) :=
  let hcomp (φ : (MvPolynomial σ R ⧸ I) →ₐ[R] L) :
      aeval (fun i ↦ φ (Ideal.Quotient.mk I (X i))) = φ.comp (Ideal.Quotient.mkₐ R I) :=
    MvPolynomial.algHom_ext fun _ ↦ by simp
  let hmem (φ : (MvPolynomial σ R ⧸ I) →ₐ[R] L) :
      ∀ f ∈ I, aeval (fun i ↦ φ (Ideal.Quotient.mk I (X i))) f = 0 := fun f hf ↦ by
    rw [hcomp φ, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk,
      Ideal.Quotient.eq_zero_iff_mem.2 hf, map_zero]
  { toFun := fun x ↦ Ideal.Quotient.liftₐ I (aeval x.val) x.property
    invFun := fun φ ↦ ⟨fun i ↦ φ (Ideal.Quotient.mk I (X i)), hmem φ⟩
    left_inv := fun x ↦ Subtype.ext <| funext fun i ↦ by
      simpa using AlgHom.congr_fun (Ideal.Quotient.liftₐ_comp I (aeval x.val) x.property) (X i)
    right_inv := fun φ ↦ AlgHom.ext fun a ↦ by
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
      exact (AlgHom.congr_fun (Ideal.Quotient.liftₐ_comp I _ (hmem φ)) p).trans
        (AlgHom.congr_fun (hcomp φ) p) }

/-- Over a field `K` and an arbitrary variable set `σ`, if `MvPolynomial σ K ⧸ I` is
finite-dimensional over `K`, then for every integral domain `L` that is a `K`-algebra, the common
zero locus `{x : σ → L | ∀ f ∈ I, MvPolynomial.aeval x f = 0}` is finite. -/
theorem finite_setOf_forall_aeval_eq_zero_of_moduleFinite {σ K : Type*} [Field K]
    (L : Type*) [CommRing L] [IsDomain L] [Algebra K L]
    (I : Ideal (MvPolynomial σ K)) [Module.Finite K (MvPolynomial σ K ⧸ I)] :
    {x : σ → L | ∀ f ∈ I, aeval x f = 0}.Finite := by
  have : Finite ((MvPolynomial σ K ⧸ I) →ₐ[K] L) := inferInstance
  exact Set.finite_coe_iff.1 (Finite.of_equiv _ (setOfForallAevalEqZeroEquivAlgHom I).symm)

/-- Over a field `K` on `[Fintype σ]`, if `P : σ → Polynomial K` are monic polynomials satisfying
`Polynomial.aeval (MvPolynomial.X i) (P i) ∈ I` for every `i : σ`, then for any integral domain `L`
over `K` the common zero locus of `I` in `σ → L` has cardinality at most `∏ i, (P i).natDegree`. -/
theorem ncard_setOf_forall_aeval_eq_zero_le_prod {σ K : Type*} [Field K] [Fintype σ]
    (L : Type*) [CommRing L] [IsDomain L] [Algebra K L]
    {I : Ideal (MvPolynomial σ K)} {P : σ → Polynomial K}
    (hP : ∀ i : σ, (P i).Monic) (hmem : ∀ i : σ, Polynomial.aeval (X i) (P i) ∈ I) :
    {x : σ → L | ∀ f ∈ I, aeval x f = 0}.ncard ≤ ∏ i : σ, (P i).natDegree := by
  classical
  let Q : σ → Polynomial L := fun i ↦ (P i).map (algebraMap K L)
  have hQ0 : ∀ i : σ, Q i ≠ 0 := fun i ↦ ((hP i).map (algebraMap K L)).ne_zero
  let box : Finset (σ → L) := Fintype.piFinset fun i : σ ↦ (Q i).roots.toFinset
  have hsub : {x : σ → L | ∀ f ∈ I, aeval x f = 0} ⊆ (box : Set (σ → L)) := by
    intro x hx
    rw [Finset.mem_coe, Fintype.mem_piFinset]
    intro i
    rw [Multiset.mem_toFinset, Polynomial.mem_roots (hQ0 i), Polynomial.IsRoot.def,
      Polynomial.eval_map, ← Polynomial.aeval_def]
    have hval : (aeval (R := K) x) (Polynomial.aeval (X i) (P i)) = 0 := hx _ (hmem i)
    rwa [← Polynomial.aeval_algHom_apply (aeval (R := K) x), aeval_X] at hval
  calc {x : σ → L | ∀ f ∈ I, aeval x f = 0}.ncard
      ≤ (box : Set (σ → L)).ncard := Set.ncard_le_ncard hsub (Finset.finite_toSet box)
    _ = ∏ i : σ, (Q i).roots.toFinset.card := by rw [Set.ncard_coe_finset, Fintype.card_piFinset]
    _ ≤ ∏ i : σ, (P i).natDegree := Finset.prod_le_prod fun i _ ↦
        (Multiset.toFinset_card_le _).trans
          ((Polynomial.card_roots' (Q i)).trans_eq ((hP i).natDegree_map (algebraMap K L)))

end DomainExtension

end MvPolynomial

namespace MonomialOrder

section ZeroLocusDomainExt

variable {σ K : Type*} [Field K] [Finite σ] {m : MonomialOrder σ}
  {G S : Set (MvPolynomial σ K)} {I : Ideal (MvPolynomial σ K)}

/-- **Extension-domain zero-locus finiteness.** Let `K` be a field, `σ` finite, and `L` any
integral-domain `K`-algebra. If `G ⊆ I` satisfies `m.HasPurePowerLeading G`, then
`{x : σ → L | ∀ f ∈ I, MvPolynomial.aeval x f = 0}` is finite. -/
theorem HasPurePowerLeading.finite_setOf_forall_aeval_eq_zero
    (L : Type*) [CommRing L] [IsDomain L] [Algebra K L]
    (h : m.HasPurePowerLeading G) (hGI : G ⊆ I) :
    {x : σ → L | ∀ f ∈ I, aeval x f = 0}.Finite := by
  have : Module.Finite K (MvPolynomial σ K ⧸ I) := h.moduleFinite_quotient hGI
  exact MvPolynomial.finite_setOf_forall_aeval_eq_zero_of_moduleFinite L I

/-- **Generator-set zero-locus finiteness over an extension domain.** If `G ⊆ Ideal.span S`
satisfies `m.HasPurePowerLeading G` over a field `K` in finitely many variables, then for any
integral domain `L` over `K` the common zero locus `{x : σ → L | ∀ f ∈ S, MvPolynomial.aeval x f =
0}` is finite. -/
theorem HasPurePowerLeading.finite_setOf_forall_aeval_eq_zero_of_subset_span
    (L : Type*) [CommRing L] [IsDomain L] [Algebra K L]
    (h : m.HasPurePowerLeading G) (hGS : G ⊆ Ideal.span S) :
    {x : σ → L | ∀ f ∈ S, aeval x f = 0}.Finite := by
  rw [← MvPolynomial.setOf_forall_aeval_eq_zero_span S]
  exact h.finite_setOf_forall_aeval_eq_zero L hGS

/-- Specialization of `HasPurePowerLeading.finite_setOf_forall_aeval_eq_zero` to an extension field
`L` of `K`: `m.HasPurePowerLeading G` with `G ⊆ I` implies `(MvPolynomial.zeroLocus L I).Finite`. -/
theorem HasPurePowerLeading.finite_zeroLocus (L : Type*) [Field L] [Algebra K L]
    (h : m.HasPurePowerLeading G) (hGI : G ⊆ I) :
    (MvPolynomial.zeroLocus L I).Finite :=
  h.finite_setOf_forall_aeval_eq_zero L hGI

/-- **Extension-field finiteness equivalence.** Over any field `K` and any algebraically closed
extension field `L` of `K` on a finite variable set `σ`, for any `m`-Gröbner basis `G` of
`I : Ideal (MvPolynomial σ K)`, `(MvPolynomial.zeroLocus L I).Finite` holds if and only if
`m.HasPurePowerLeading G`. -/
theorem IsGroebnerBasis.finite_zeroLocus_ext_iff_hasPurePowerLeading
    (L : Type*) [Field L] [Algebra K L] [IsAlgClosed L]
    (hG : m.IsGroebnerBasis G I) :
    (MvPolynomial.zeroLocus L I).Finite ↔ m.HasPurePowerLeading G := by
  refine ⟨fun hfin ↦ ?_, fun h ↦ h.finite_zeroLocus L hG.subset⟩
  classical
  let A := MvPolynomial σ K ⧸ I
  have hex : ∀ M : {M : Ideal A // M.IsMaximal},
      ∃ φ : A →ₐ[K] L, ∀ a : A, φ a = 0 ↔ a ∈ M.val := by
    rintro ⟨M, hM⟩
    let _ : Field (A ⧸ M) := Ideal.Quotient.field M
    have : Algebra.IsAlgebraic K (A ⧸ M) := by
      rw [Algebra.isAlgebraic_iff_isIntegral, ← algebraMap_isIntegral_iff]
      exact MvPolynomial.comp_C_integral_of_surjective_of_isJacobsonRing
        ((Ideal.Quotient.mk M).comp (Ideal.Quotient.mk I))
        (Ideal.Quotient.mk_surjective.comp Ideal.Quotient.mk_surjective)
    let ι : (A ⧸ M) →ₐ[K] L := IsAlgClosed.lift
    refine ⟨ι.comp (Ideal.Quotient.mkₐ K M), fun a ↦ ?_⟩
    rw [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk]
    exact ⟨fun h ↦ Ideal.Quotient.eq_zero_iff_mem.1 (ι.injective (h.trans (map_zero ι).symm)),
      fun ha ↦ by rw [Ideal.Quotient.eq_zero_iff_mem.2 ha, map_zero]⟩
  choose φ hφ using hex
  let toZero : {M : Ideal A // M.IsMaximal} → MvPolynomial.zeroLocus L I :=
    fun M ↦ ⟨fun i ↦ φ M (Ideal.Quotient.mk I (X i)), fun p hp ↦ by
      have hcomp : aeval (fun i ↦ φ M (Ideal.Quotient.mk I (X i))) =
          (φ M).comp (Ideal.Quotient.mkₐ K I) := MvPolynomial.algHom_ext fun _ ↦ by simp; rfl
      rw [hcomp, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk,
        Ideal.Quotient.eq_zero_iff_mem.2 hp, map_zero]⟩
  have hinj : Function.Injective toZero := by
    intro M₁ M₂ heq
    have hcomp : (φ M₁).comp (Ideal.Quotient.mkₐ K I) = (φ M₂).comp (Ideal.Quotient.mkₐ K I) := by
      ext i; exact congr_fun (congr_arg Subtype.val heq) i
    have hφeq : φ M₁ = φ M₂ := AlgHom.ext fun a ↦ by
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
      exact AlgHom.congr_fun hcomp p
    apply Subtype.ext; ext a; rw [← hφ M₁ a, ← hφ M₂ a, hφeq]
  have hfinMax : ({M : Ideal A | M.IsMaximal}).Finite := by
    have : Finite (MvPolynomial.zeroLocus L I) := hfin.to_subtype
    exact Finite.of_injective toZero hinj
  have hkrull : Ring.KrullDimLE 0 A := Ring.krullDimLE_zero_iff.2 fun P hP ↦ by
    let T : Set (Ideal A) := {M : Ideal A | P ≤ M ∧ M.IsMaximal}
    have hTfin : T.Finite := hfinMax.subset fun _ hM ↦ hM.2
    have hjac : sInf T = P := P.radical_eq_jacobson.symm.trans hP.radical
    obtain ⟨M, hM, hMP⟩ := (hP.inf_le' (s := hTfin.toFinset) (f := id)).mp
      (by simpa only [Finset.inf_id_eq_sInf, Set.Finite.coe_toFinset] using hjac.le)
    rw [Set.Finite.mem_toFinset] at hM
    exact (le_antisymm hM.1 hMP) ▸ hM.2
  have hdim : ringKrullDim A ≤ 0 := (Ring.krullDimLE_iff (n := 0) (R := A)).1 hkrull
  exact hG.finite_standardMonomials_iff_hasPurePowerLeading.1
    ((ringKrullDim_quotient_le_zero_iff_finite_standardMonomials m I).1 hdim)

end ZeroLocusDomainExt

section ZeroLocusAlgClosed

variable {σ K : Type*} [Field K] [Finite σ] {m : MonomialOrder σ}
  {G : Set (MvPolynomial σ K)} {I : Ideal (MvPolynomial σ K)}

/-- **Nullstellensatz converse of the Gröbner finiteness theorem.** Over an algebraically closed
field `K` in finitely many variables, if `(MvPolynomial.zeroLocus K I).Finite` holds, then every
`m`-Gröbner basis `G` of `I` satisfies `m.HasPurePowerLeading G`. -/
theorem IsGroebnerBasis.hasPurePowerLeading_of_finite_zeroLocus
    (hG : m.IsGroebnerBasis G I) [IsAlgClosed K] (hfin : (MvPolynomial.zeroLocus K I).Finite) :
    m.HasPurePowerLeading G := by
  classical
  refine hG.hasPurePowerLeading_of_forall_aeval_X_mem fun i ↦ ?_
  let S : Finset K := (hfin.image fun x : σ → K ↦ x i).toFinset
  let Q : Polynomial K := ∏ c ∈ S, (Polynomial.X - Polynomial.C c)
  have hQmon : Q.Monic := Polynomial.monic_prod_of_monic _ _ fun c _ ↦ Polynomial.monic_X_sub_C c
  have hvan : Polynomial.aeval (X i : MvPolynomial σ K) Q ∈
      MvPolynomial.vanishingIdeal K (MvPolynomial.zeroLocus K I) := by
    rw [MvPolynomial.mem_vanishingIdeal_iff]
    intro x hx
    rw [← Polynomial.aeval_algHom_apply (aeval (R := K) x), aeval_X, map_prod]
    exact Finset.prod_eq_zero ((Set.Finite.mem_toFinset _).2 ⟨x, hx, rfl⟩) (by simp)
  rw [MvPolynomial.vanishingIdeal_zeroLocus_eq_radical] at hvan
  obtain ⟨r, hr⟩ := hvan
  exact ⟨Q ^ r, (hQmon.pow r).ne_zero, by rwa [map_pow]⟩

/-- **Finiteness theorem (`↔` form) over an algebraically closed field.** For any monomial order
`m` on a finite variable set `σ` over an algebraically closed field `K`, an ideal `I` has finite
affine zero locus `MvPolynomial.zeroLocus K I` if and only if an `m`-Gröbner basis `G` of `I`
satisfies `m.HasPurePowerLeading G`. -/
theorem IsGroebnerBasis.finite_zeroLocus_iff_hasPurePowerLeading
    (hG : m.IsGroebnerBasis G I) [IsAlgClosed K] :
    (MvPolynomial.zeroLocus K I).Finite ↔ m.HasPurePowerLeading G :=
  ⟨hG.hasPurePowerLeading_of_finite_zeroLocus, fun h ↦ h.finite_zeroLocus K hG.subset⟩

/-- **Finiteness theorem (`List.TFAE` form) for zero-dimensional polynomial ideals.** Over an
algebraically closed field `K` on a finite variable set `σ`, for any monomial order `m`, ideal
`I : Ideal (MvPolynomial σ K)`, and `m`-Gröbner basis `G` of `I`, the following six conditions are
equivalent:
1. `(MvPolynomial.zeroLocus K I).Finite`;
2. `m.HasPurePowerLeading G`;
3. `∀ i : σ, ∃ d : ℕ, monomial (Finsupp.single i d) (1 : K) ∈ m.initialIdeal I`;
4. `(m.standardMonomials I).Finite`;
5. `Module.Finite K (MvPolynomial σ K ⧸ I)`;
6. `ringKrullDim (MvPolynomial σ K ⧸ I) ≤ 0`. -/
theorem IsGroebnerBasis.finite_zeroLocus_tfae (hG : m.IsGroebnerBasis G I) [IsAlgClosed K] :
    List.TFAE
      [(MvPolynomial.zeroLocus K I).Finite,
       m.HasPurePowerLeading G,
       ∀ i : σ, ∃ d : ℕ, monomial (Finsupp.single i d) (1 : K) ∈ m.initialIdeal I,
       (m.standardMonomials I).Finite,
       Module.Finite K (MvPolynomial σ K ⧸ I),
       ringKrullDim (MvPolynomial σ K ⧸ I) ≤ 0] := by
  tfae_have 1 ↔ 2 := hG.finite_zeroLocus_iff_hasPurePowerLeading
  tfae_have 2 ↔ 3 := hG.hasPurePowerLeading_iff
  tfae_have 3 ↔ 4 := finite_standardMonomials_iff_forall_exists_monomial.symm
  tfae_have 4 ↔ 5 := (moduleFinite_quotient_iff_finite_standardMonomials m I).symm
  tfae_have 4 ↔ 6 := (ringKrullDim_quotient_le_zero_iff_finite_standardMonomials m I).symm
  tfae_finish

end ZeroLocusAlgClosed

/-! ### 4. Concrete non-vacuity and sharpness witnesses in `MvPolynomial (Fin 2) ℚ` -/

section Witnesses

/-- **Positive zero-dimensional witness in `MvPolynomial (Fin 2) ℚ`.** For
`I = Ideal.span {X 0 ^ 2 - 1, X 1 - X 0}`, every `m`-Gröbner basis `G` of `I` (and `(I : Set _)`
under `degLex`) satisfies `HasPurePowerLeading`, and the real zero locus
`MvPolynomial.zeroLocus ℝ I` is finite (equal to `{![1, 1], ![-1, -1]}`). -/
theorem hasPurePowerLeading_witness_diagonal_quad (m : MonomialOrder (Fin 2)) :
    let I : Ideal (MvPolynomial (Fin 2) ℚ) := Ideal.span {X 0 ^ 2 - 1, X 1 - X 0}
    (∀ {G : Set (MvPolynomial (Fin 2) ℚ)}, m.IsGroebnerBasis G I → m.HasPurePowerLeading G) ∧
    (degLex : MonomialOrder (Fin 2)).HasPurePowerLeading (I : Set (MvPolynomial (Fin 2) ℚ)) ∧
    MvPolynomial.zeroLocus ℝ I = {![(1 : ℝ), 1], ![(-1 : ℝ), -1]} ∧
    (MvPolynomial.zeroLocus ℝ I).Finite := by
  intro I
  have h0mem : (X 0 : MvPolynomial (Fin 2) ℚ) ^ 2 - 1 ∈ I := Ideal.subset_span (by simp)
  have h10mem : (X 1 : MvPolynomial (Fin 2) ℚ) - X 0 ∈ I := Ideal.subset_span (by simp)
  have h1mem : (X 1 : MvPolynomial (Fin 2) ℚ) ^ 2 - 1 ∈ I := by
    have hid : (X 1 : MvPolynomial (Fin 2) ℚ) ^ 2 - 1 =
        (X 1 + X 0) * (X 1 - X 0) + (X 0 ^ 2 - 1) := by ring
    exact hid ▸ I.add_mem (I.mul_mem_left _ h10mem) h0mem
  let P : Polynomial ℚ := Polynomial.X ^ 2 - 1
  have hPmon : P.Monic := Polynomial.monic_X_pow_sub_C (1 : ℚ) (by decide)
  have huniv : ∀ i : Fin 2, ∃ Q : Polynomial ℚ, Q ≠ 0 ∧ Polynomial.aeval (X i) Q ∈ I := fun i ↦ by
    refine ⟨P, hPmon.ne_zero, ?_⟩
    have haeval : Polynomial.aeval (X i : MvPolynomial (Fin 2) ℚ) P = X i ^ 2 - 1 := by simp [P]
    rw [haeval]; fin_cases i; exacts [h0mem, h1mem]
  have hdegLexI :
      (degLex : MonomialOrder (Fin 2)).HasPurePowerLeading (I : Set (MvPolynomial (Fin 2) ℚ)) :=
    (degLex.isGroebnerBasis_self I).hasPurePowerLeading_of_forall_aeval_X_mem huniv
  have hZR : MvPolynomial.zeroLocus ℝ I = {![(1 : ℝ), 1], ![(-1 : ℝ), -1]} := by
    ext x
    simp only [I, MvPolynomial.zeroLocus_span, Set.mem_ofPred_eq, Set.mem_insert_iff,
      Set.mem_singleton_iff, forall_eq_or_imp, forall_eq, map_sub, map_pow, aeval_X, map_one,
      sub_eq_zero]
    refine ⟨fun ⟨hx0, hx1⟩ ↦ ?_, ?_⟩
    · rcases sq_eq_one_iff.1 hx0 with h1 | hm1
      · exact Or.inl (funext fun i ↦ by fin_cases i <;> simp [h1, hx1])
      · exact Or.inr (funext fun i ↦ by fin_cases i <;> simp [hm1, hx1])
    · rintro (rfl | rfl) <;> simp
  exact ⟨fun hG ↦ hG.hasPurePowerLeading_of_forall_aeval_X_mem huniv,
    hdegLexI, hZR, hdegLexI.finite_zeroLocus ℝ subset_rfl⟩

private lemma degLex_leadingTerm_sum_sq_add_one :
    (degLex : MonomialOrder (Fin 2)).leadingTerm
        ((X 0 : MvPolynomial (Fin 2) ℚ) ^ 2 + X 1 ^ 2 + 1) = X 0 ^ 2 := by
  have hdegX : ∀ i : Fin 2, (degLex : MonomialOrder (Fin 2)).degree
      ((X i : MvPolynomial (Fin 2) ℚ) ^ 2) = Finsupp.single i 2 := fun i ↦ by
    have h := (degLex : MonomialOrder (Fin 2)).degree_toMvPolynomial
      (Polynomial.X ^ 2 : Polynomial ℚ) i
    rwa [Polynomial.toMvPolynomial, map_pow, Polynomial.aeval_X, Polynomial.natDegree_X_pow] at h
  have hlt1 : (0 : Fin 2 →₀ ℕ) ≺[degLex] Finsupp.single 1 2 :=
    degLex_lt_iff.2 (Finsupp.DegLex.lt_iff.2 (Or.inl (by simp)))
  have hdeg_tail : (degLex : MonomialOrder (Fin 2)).degree
      ((X 1 : MvPolynomial (Fin 2) ℚ) ^ 2 + 1) = Finsupp.single 1 2 := by
    have h := (degLex : MonomialOrder (Fin 2)).degree_add_of_lt
      (f := (X 1 : MvPolynomial (Fin 2) ℚ) ^ 2) (g := 1) (by simpa [hdegX 1] using hlt1)
    simpa [hdegX 1] using h
  have hlt0 : Finsupp.single (1 : Fin 2) 2 ≺[degLex] Finsupp.single 0 2 :=
    degLex_lt_iff.2 <| Finsupp.DegLex.lt_iff.2 <| Or.inr
      ⟨by simp, Finsupp.Lex.lt_iff.2 ⟨0, fun j hj ↦ (Fin.not_lt_zero j hj).elim, by simp⟩⟩
  have hdeg : (degLex : MonomialOrder (Fin 2)).degree
      ((X 0 : MvPolynomial (Fin 2) ℚ) ^ 2 + X 1 ^ 2 + 1) = Finsupp.single 0 2 := by
    rw [add_assoc]
    have h := (degLex : MonomialOrder (Fin 2)).degree_add_of_lt
      (f := (X 0 : MvPolynomial (Fin 2) ℚ) ^ 2) (g := (X 1 : MvPolynomial (Fin 2) ℚ) ^ 2 + 1)
      (by simpa [hdeg_tail, hdegX 0] using hlt0)
    simpa [hdegX 0] using h
  have hne01 : Finsupp.single (0 : Fin 2) 2 ≠ Finsupp.single 1 2 := fun h ↦ by
    have := congr_arg (fun f : Fin 2 →₀ ℕ ↦ f 0) h; simp at this
  rw [leadingTerm, hdeg, leadingCoeff, hdeg]
  have hcoeff : ((X 0 : MvPolynomial (Fin 2) ℚ) ^ 2 + X 1 ^ 2 + 1).coeff
      (Finsupp.single 0 2) = 1 := by
    simp [X_pow_eq_monomial, coeff_monomial, coeff_one, hne01]
  rw [hcoeff, X_pow_eq_monomial]

/-- **Sharpness witness 1 (necessity of `IsAlgClosed` for `(1) → (2)`).** For
`I = Ideal.span {X 0 ^ 2 + X 1 ^ 2 + 1}` in `MvPolynomial (Fin 2) ℚ`, both
`MvPolynomial.zeroLocus ℝ I` and `MvPolynomial.zeroLocus ℚ I` are empty (hence finite), yet
`¬ Module.Finite ℚ (MvPolynomial (Fin 2) ℚ ⧸ I)` and no subset `G ⊆ I` satisfies
`m.HasPurePowerLeading G` under any monomial order `m`. -/
theorem empty_zeroLocus_and_not_hasPurePowerLeading_sum_sq_add_one (m : MonomialOrder (Fin 2)) :
    let I : Ideal (MvPolynomial (Fin 2) ℚ) := Ideal.span {X 0 ^ 2 + X 1 ^ 2 + 1}
    MvPolynomial.zeroLocus ℝ I = ∅ ∧ (MvPolynomial.zeroLocus ℝ I).Finite ∧
    (MvPolynomial.zeroLocus ℚ I).Finite ∧ ¬ Module.Finite ℚ (MvPolynomial (Fin 2) ℚ ⧸ I) ∧
    ∀ {G : Set (MvPolynomial (Fin 2) ℚ)}, G ⊆ I → ¬ m.HasPurePowerLeading G := by
  intro I
  have hZR : MvPolynomial.zeroLocus ℝ I = ∅ := Set.eq_empty_iff_forall_notMem.2 fun x hx ↦ by
    have hval : x 0 ^ 2 + x 1 ^ 2 + 1 = 0 := by simpa [I, MvPolynomial.zeroLocus_span] using hx
    linarith [sq_nonneg (x 0), sq_nonneg (x 1)]
  have hZQ : MvPolynomial.zeroLocus ℚ I = ∅ := Set.eq_empty_iff_forall_notMem.2 fun x hx ↦ by
    have hval : x 0 ^ 2 + x 1 ^ 2 + 1 = 0 := by simpa [I, MvPolynomial.zeroLocus_span] using hx
    linarith [sq_nonneg (x 0), sq_nonneg (x 1)]
  have hnot_mem : ∀ d : ℕ, monomial (Finsupp.single (1 : Fin 2) d) (1 : ℚ) ∉
      (degLex : MonomialOrder (Fin 2)).initialIdeal I := fun d hmem ↦ by
    dsimp only [I] at hmem
    rw [initialIdeal_span_singleton, degLex_leadingTerm_sum_sq_add_one] at hmem
    have hker : Ideal.span {(X 0 : MvPolynomial (Fin 2) ℚ) ^ 2} ≤
        RingHom.ker (aeval ![(0 : ℚ), 1]).toRingHom := by
      refine Ideal.span_le.2 ?_; rintro _ rfl; simp
    have h0 := hker hmem
    rw [RingHom.mem_ker, ← X_pow_eq_monomial] at h0; simp at h0
  have hnot_std : ¬ ((degLex : MonomialOrder (Fin 2)).standardMonomials I).Finite := fun hfin ↦
    let ⟨d, hd⟩ := exists_monomial_single_mem_initialIdeal_of_finite_standardMonomials hfin 1
    hnot_mem d hd
  have hnot_mod : ¬ Module.Finite ℚ (MvPolynomial (Fin 2) ℚ ⧸ I) := fun hmod ↦
    hnot_std ((moduleFinite_quotient_iff_finite_standardMonomials degLex I).1 hmod)
  exact ⟨hZR, hZR ▸ Set.finite_empty, hZQ ▸ Set.finite_empty, hnot_mod,
    fun hGI hpure ↦ hnot_mod (hpure.moduleFinite_quotient hGI)⟩

/-- **Sharpness witness 2 (necessity of pure powers in every variable).** For
`I = Ideal.span {X 0}` in `MvPolynomial (Fin 2) ℚ` and any monomial order `m`, `{X 0}` is an
`m`-Gröbner basis of `I` containing a pure-power leading monomial in variable `0`
(`m.degree (X 0) = Finsupp.single 0 1`), yet no nonzero `g ∈ I` has a pure-power leading monomial
in variable `1` (`¬ m.HasPurePowerLeading (I : Set _)`), and both `MvPolynomial.zeroLocus ℚ I`
and `MvPolynomial.zeroLocus ℝ I` are infinite. -/
theorem purePower_zero_only_and_infinite_zeroLocus_span_X_zero (m : MonomialOrder (Fin 2)) :
    let I : Ideal (MvPolynomial (Fin 2) ℚ) := Ideal.span {X 0}
    m.IsGroebnerBasis {(X 0 : MvPolynomial (Fin 2) ℚ)} I ∧
    ((X 0 : MvPolynomial (Fin 2) ℚ) ≠ 0 ∧
      m.degree (X 0 : MvPolynomial (Fin 2) ℚ) = Finsupp.single 0 1) ∧
    (∀ g ∈ I, g ≠ 0 → ∀ d : ℕ, m.degree g ≠ Finsupp.single 1 d) ∧
    ¬ m.HasPurePowerLeading (I : Set (MvPolynomial (Fin 2) ℚ)) ∧
    (MvPolynomial.zeroLocus ℚ I).Infinite ∧ (MvPolynomial.zeroLocus ℝ I).Infinite := by
  intro I
  have hG : m.IsGroebnerBasis {(X 0 : MvPolynomial (Fin 2) ℚ)} I :=
    IsGroebnerBasis.mk (fun _ hg ↦ Ideal.subset_span hg) <| by
      rw [← initialIdeal_def]; dsimp only [I]
      rw [initialIdeal_span_singleton, Set.image_singleton]
  have hno1 : ∀ g ∈ I, g ≠ 0 → ∀ d : ℕ, m.degree g ≠ Finsupp.single 1 d := fun g hgI hg0 d hdeg ↦ by
    have hmem : monomial (Finsupp.single (1 : Fin 2) d) (1 : ℚ) ∈ m.initialIdeal I :=
      hdeg ▸ monomial_degree_mem_initialIdeal hgI hg0
    dsimp only [I] at hmem
    rw [initialIdeal_span_singleton, leadingTerm_X] at hmem
    have hker : Ideal.span {(X 0 : MvPolynomial (Fin 2) ℚ)} ≤
        RingHom.ker (aeval ![(0 : ℚ), 1]).toRingHom := by
      refine Ideal.span_le.2 ?_; rintro _ rfl; simp
    have h0 := hker hmem
    rw [RingHom.mem_ker, ← X_pow_eq_monomial] at h0; simp at h0
  have hnot_pure : ¬ m.HasPurePowerLeading (I : Set (MvPolynomial (Fin 2) ℚ)) :=
    fun hpure ↦ let ⟨g, hgI, hg0, d, hdeg⟩ := hpure 1; hno1 g hgI hg0 d hdeg
  have hinfQ : (MvPolynomial.zeroLocus ℚ I).Infinite :=
    Set.infinite_of_injective_forall_mem
      (f := fun t : ℚ ↦ ![(0 : ℚ), t]) (fun a b hab ↦ by simpa using congr_fun hab 1)
      (fun t ↦ by simp [I, MvPolynomial.zeroLocus_span])
  have hinfR : (MvPolynomial.zeroLocus ℝ I).Infinite :=
    Set.infinite_of_injective_forall_mem
      (f := fun t : ℝ ↦ ![(0 : ℝ), t]) (fun a b hab ↦ by simpa using congr_fun hab 1)
      (fun t ↦ by simp [I, MvPolynomial.zeroLocus_span])
  exact ⟨hG, ⟨X_ne_zero 0, m.degree_X⟩, hno1, hnot_pure, hinfQ, hinfR⟩

end Witnesses

end MonomialOrder
