module

public import PaperLib.RingTheory.Groebner.BuchbergerMoller.Lagrange
public import TauCeti.RingTheory.MvPolynomial.Groebner.NormalForm
public import TauCeti.RingTheory.MvPolynomial.Groebner.Reduced

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Data.Finsupp.PWO

/-!
# Gröbner Escaliers, Monomial Borders, and Sauer--de Boor Degree-Reducing Spaces

This module develops Gröbner escaliers (`MonomialOrder.standardMonomials`), monomial borders,
Macaulay normal-form degree bounds, Sauer--de Boor degree-reducing multivariate interpolation
spaces, and monotone degree-reducing Newton bases over a field `K` and variable index type `σ`:

1. **Macaulay normal form**: `restrictSupport R (m.standardMonomials I)` is complementary to `I`,
   `IsGroebnerBasis.normalForm` never increases `m.withBotDegree` or `m.degree`, and over a field
   `K` every ideal `I` admits a canonical normal-form projection `m.normalForm I`.
2. **Escaliers**: `m.standardMonomials I` is a divisibility lower set, antitonic in `I`, contains
   `0` over a field iff `I ≠ ⊤`, and for `vanishingIdeal K ↑Ξ` is finite of cardinality `Ξ.card`
   (`MonomialOrder.standardMonomialsFinset`) for arbitrary `σ`.
3. **Monomial borders**: `MonomialOrder.monomialBorder N` collects `e_i`-shifts of `N` outside `N`,
   minimal non-members when `0 ∈ N` have the form `α + Finsupp.single i 1` (`α ∈ N`), and
   `{X^β - m.normalForm I (X^β)}` over minimal non-standard exponents is the unique reduced monic
   Gröbner basis of `I`.
4. **Sauer--de Boor uniqueness and DRINB**: `MvPolynomial.escalierSubmodule m Ξ` is the unique
   monomial-spanned `m`-degree-reducing interpolation space for `Ξ` (with sharpness witnesses over
   `ℚ`), and `MvPolynomial.IsDegreeReducingNewtonBasis` proves escalier generation and bijective
   leading-exponent enumeration for `m`-monotone degree-reducing Newton bases.

## Main declarations

* Macaulay normal form: `MonomialOrder.IsGroebnerBasis.isCompl_restrictSupport_standardMonomials`,
  `MonomialOrder.IsGroebnerBasis.withBotDegree_normalForm_le`,
  `MonomialOrder.IsGroebnerBasis.degree_normalForm_le`, `MonomialOrder.normalForm`,
  `MonomialOrder.withBotDegree_normalForm_le`, `MonomialOrder.degree_normalForm_le`.
* Escaliers and borders: `MvPolynomial.vanishingIdeal_eq_top_iff`,
  `MonomialOrder.isLowerSet_standardMonomials`, `MonomialOrder.standardMonomials_anti`,
  `MonomialOrder.zero_mem_standardMonomials_iff`, `MonomialOrder.standardMonomialsFinset`,
  `MonomialOrder.card_standardMonomialsFinset`, `MonomialOrder.monomialBorder`,
  `MonomialOrder.exists_minimal_le_of_notMem`, `MonomialOrder.minimal_notMem_mem_border`,
  `MonomialOrder.isReducedGroebnerBasis_image_minimalCompl`.
* Degree-reducing spaces and DRINB: `MvPolynomial.linearMap_withBotDegree_le_iff_forall_monomial`,
  `MvPolynomial.escalierSubmodule`, `MvPolynomial.IsDegreeReducingSpace`,
  `MvPolynomial.isInterpolationSpace_escalierSubmodule`,
  `MvPolynomial.lagrangeProjector_escalierSubmodule_eq_normalForm`,
  `MvPolynomial.isDegreeReducingSpace_escalierSubmodule`,
  `MvPolynomial.eq_standardMonomials_of_isDegreeReducingSpace_span_monomial`,
  `MvPolynomial.IsDegreeReducingNewtonBasis`,
  `MvPolynomial.IsDegreeReducingNewtonBasis.of_escalierSubmodule`,
  `MvPolynomial.IsDegreeReducingNewtonBasis.span_eq_escalierSubmodule`,
  `MvPolynomial.IsDegreeReducingNewtonBasis.range_degree_eq_standardMonomials`,
  `MvPolynomial.isInterpolationSpace_and_not_isDegreeReducingSpace_witness`,
  `MvPolynomial.isDegreeReducingSpace_witness_nonmonomial`.

## References

* Xiaoying Wang, Shugong Zhang, Tian Dong, *A Bivariate Preprocessing Paradigm for
  Buchberger-Möller Algorithm*, arXiv:1001.1186 (2010) (source licensed under CC BY 3.0).
-/

@[expose] public section

open MvPolynomial
open scoped MonomialOrder

namespace MonomialOrder

/-! ### 1. Macaulay normal-form degree inequality and field normal form -/

section NormalFormCommRing

variable {σ R : Type*} [CommRing R] {m : MonomialOrder σ}
  {I : Ideal (MvPolynomial σ R)} {G : Set (MvPolynomial σ R)}

/-- If `r` is supported on `m.standardMonomials I` and congruent to `q` modulo `I`, then the
`WithBot` degree of `r` is at most that of `q`. -/
theorem withBotDegree_le_of_mem_restrictSupport_standardMonomials {q r : MvPolynomial σ R}
    (hr : r ∈ restrictSupport R (m.standardMonomials I)) (hqr : q - r ∈ I) :
    m.toWithBotSyn (m.withBotDegree r) ≤ m.toWithBotSyn (m.withBotDegree q) := by
  classical
  rcases eq_or_ne r 0 with rfl | hr0; · simp
  by_contra hlt; replace hlt := lt_of_not_ge hlt; set μ := m.degree r
  have hμ_supp : μ ∈ r.support := m.degree_mem_support hr0
  have hμ_std : μ ∈ m.standardMonomials I := ((mem_restrictSupport_iff R).1 hr) hμ_supp
  have hdeg_r : m.toWithBotSyn (m.withBotDegree r) = m.toSyn μ := by
    rw [(m.withBotDegree_eq_coe_degree_iff r).2 hr0, toWithBotSyn_apply_coe]
  have hμ_not_q : μ ∉ q.support := fun hμq ↦ by
    have hle : (m.toSyn μ : WithBot m.syn) ≤ m.toWithBotSyn (m.withBotDegree q) := by
      simpa [toWithBotSyn_apply_coe] using m.le_withBotDegree hμq
    exact not_le_of_gt hlt (hdeg_r ▸ hle)
  have hcoeff : (r - q).coeff μ ≠ 0 := by
    rw [AddMonoidAlgebra.coeff_sub, sub_apply]
    have hq0 : q.coeff μ = 0 := notMem_support_iff.1 hμ_not_q
    rw [hq0, sub_zero]
    exact mem_support_iff.1 hμ_supp
  have hrq0 : r - q ≠ 0 := fun h0 ↦ hcoeff (by simp [h0])
  have hrqI : r - q ∈ I := by simpa using I.neg_mem hqr
  have hdeg_rq : m.degree (r - q) = μ := by
    refine m.toSyn.injective (le_antisymm (m.degree_le_iff.2 fun α hα ↦ ?_)
      (m.le_degree (mem_support_iff.2 hcoeff)))
    rcases Finset.mem_union.1 (support_sub σ r q hα) with hαr | hαq
    · exact m.le_degree hαr
    · have hle : (m.toSyn α : WithBot m.syn) ≤ m.toWithBotSyn (m.withBotDegree q) := by
        simpa [toWithBotSyn_apply_coe] using m.le_withBotDegree hαq
      exact (WithBot.coe_lt_coe.1 (hle.trans_lt (hdeg_r ▸ hlt))).le
  exact (mem_standardMonomials_iff.1 hμ_std) (r - q) hrqI hrq0 hdeg_rq.le

/-- If `r` is supported on `m.standardMonomials I` and congruent to `q` modulo `I`, then
`m.degree r ≼[m] m.degree q`. -/
theorem degree_le_of_mem_restrictSupport_standardMonomials {q r : MvPolynomial σ R}
    (hr : r ∈ restrictSupport R (m.standardMonomials I)) (hqr : q - r ∈ I) :
    m.degree r ≼[m] m.degree q := by
  rcases eq_or_ne r 0 with rfl | hr0
  · simp
  have hle := withBotDegree_le_of_mem_restrictSupport_standardMonomials hr hqr
  rw [(m.withBotDegree_eq_coe_degree_iff r).2 hr0, toWithBotSyn_apply_coe] at hle
  exact WithBot.coe_le_coe.1 (hle.trans (m.toWithBotSyn_withBotDegree_le_toSyn_degree q))

/-- **Macaulay direct-sum decomposition.** Given a Gröbner basis of `I` whose nonzero members have
unit leading coefficients, `MvPolynomial σ R` is the direct sum of
`restrictSupport R (m.standardMonomials I)` and `I`. -/
theorem IsGroebnerBasis.isCompl_restrictSupport_standardMonomials (h : m.IsGroebnerBasis G I)
    (hG : ∀ g ∈ G, g ≠ 0 → IsUnit (m.leadingCoeff g)) :
    IsCompl (restrictSupport R (m.standardMonomials I)) (I.restrictScalars R) := by
  refine ⟨m.disjoint_restrictSupport_standardMonomials I, codisjoint_iff.2 ?_⟩
  rw [Submodule.eq_top_iff']; intro q; rw [(add_sub_cancel (h.normalForm hG q) q).symm]
  exact Submodule.add_mem_sup (h.normalForm_mem_restrictSupport hG q) (h.sub_normalForm_mem hG q)

/-- **Macaulay normal-form degree inequality (`WithBot` form).** Reducing `q` to normal form modulo
a Gröbner basis with unit leading coefficients never increases `m.withBotDegree`. -/
theorem IsGroebnerBasis.withBotDegree_normalForm_le (h : m.IsGroebnerBasis G I)
    (hG : ∀ g ∈ G, g ≠ 0 → IsUnit (m.leadingCoeff g)) (q : MvPolynomial σ R) :
    m.toWithBotSyn (m.withBotDegree (h.normalForm hG q)) ≤ m.toWithBotSyn (m.withBotDegree q) :=
  withBotDegree_le_of_mem_restrictSupport_standardMonomials
    (h.normalForm_mem_restrictSupport hG q) (h.sub_normalForm_mem hG q)

/-- **Macaulay normal-form degree inequality (leading-exponent form).** Reducing `q` to normal form
modulo a Gröbner basis with unit leading coefficients satisfies
`m.degree (h.normalForm hG q) ≼[m] m.degree q`. -/
theorem IsGroebnerBasis.degree_normalForm_le (h : m.IsGroebnerBasis G I)
    (hG : ∀ g ∈ G, g ≠ 0 → IsUnit (m.leadingCoeff g)) (q : MvPolynomial σ R) :
    m.degree (h.normalForm hG q) ≼[m] m.degree q :=
  degree_le_of_mem_restrictSupport_standardMonomials
    (h.normalForm_mem_restrictSupport hG q) (h.sub_normalForm_mem hG q)

/-- Uniqueness of the Gröbner normal-form projector: any idempotent `R`-linear endomorphism of
`MvPolynomial σ R` with range `restrictSupport R (m.standardMonomials I)` and kernel `I` equals
`h.normalForm hG`. -/
theorem IsGroebnerBasis.eq_normalForm_of_range_of_ker (h : m.IsGroebnerBasis G I)
    (hG : ∀ g ∈ G, g ≠ 0 → IsUnit (m.leadingCoeff g))
    {E : MvPolynomial σ R →ₗ[R] MvPolynomial σ R} (hidem : ∀ q, E (E q) = E q)
    (hrange : LinearMap.range E = restrictSupport R (m.standardMonomials I))
    (hker : LinearMap.ker E = I.restrictScalars R) : E = h.normalForm hG := by
  refine LinearMap.ext fun q ↦ ((h.normalForm_eq_iff hG).2
    ⟨hrange ▸ LinearMap.mem_range_self E q, ?_⟩).symm
  have hmem : q - E q ∈ LinearMap.ker E := by rw [LinearMap.mem_ker, map_sub, hidem q, sub_self]
  rwa [hker, Submodule.restrictScalars_mem] at hmem

end NormalFormCommRing

section NormalFormField

variable {σ K : Type*} [Field K]

private lemma isUnit_self {m : MonomialOrder σ} (I : Ideal (MvPolynomial σ K)) :
    ∀ g ∈ (I : Set (MvPolynomial σ K)), g ≠ 0 → IsUnit (m.leadingCoeff g) :=
  fun _ _ hg ↦ m.isUnit_leadingCoeff.2 hg

/-- **Gröbner normal form** modulo an arbitrary ideal `I` over a field `K`: the unique `K`-linear
projection onto `restrictSupport K (m.standardMonomials I)` with kernel `I`. -/
noncomputable def normalForm (m : MonomialOrder σ) (I : Ideal (MvPolynomial σ K)) :
    MvPolynomial σ K →ₗ[K] MvPolynomial σ K :=
  (m.isGroebnerBasis_self I).normalForm fun _ _ hg ↦ m.isUnit_leadingCoeff.2 hg

theorem normalForm_def (m : MonomialOrder σ) (I : Ideal (MvPolynomial σ K)) :
    m.normalForm I =
      (m.isGroebnerBasis_self I).normalForm fun _ _ hg ↦ m.isUnit_leadingCoeff.2 hg := rfl

variable {m : MonomialOrder σ} {I : Ideal (MvPolynomial σ K)}

theorem normalForm_eq_iff {q r : MvPolynomial σ K} :
    m.normalForm I q = r ↔ r ∈ restrictSupport K (m.standardMonomials I) ∧ q - r ∈ I :=
  (m.isGroebnerBasis_self I).normalForm_eq_iff (isUnit_self I)

@[simp] theorem normalForm_of_mem_restrictSupport {r : MvPolynomial σ K}
    (hr : r ∈ restrictSupport K (m.standardMonomials I)) : m.normalForm I r = r :=
  (m.isGroebnerBasis_self I).normalForm_of_mem_restrictSupport (isUnit_self I) hr

@[simp] theorem normalForm_eq_zero_iff {q : MvPolynomial σ K} : m.normalForm I q = 0 ↔ q ∈ I :=
  (m.isGroebnerBasis_self I).normalForm_eq_zero_iff (isUnit_self I)

variable (m I)

@[simp] theorem normalForm_mem_restrictSupport (q : MvPolynomial σ K) :
    m.normalForm I q ∈ restrictSupport K (m.standardMonomials I) :=
  (m.isGroebnerBasis_self I).normalForm_mem_restrictSupport (isUnit_self I) q

@[simp] theorem sub_normalForm_mem (q : MvPolynomial σ K) : q - m.normalForm I q ∈ I :=
  (m.isGroebnerBasis_self I).sub_normalForm_mem (isUnit_self I) q

theorem normalForm_idem (q : MvPolynomial σ K) :
    m.normalForm I (m.normalForm I q) = m.normalForm I q :=
  (m.isGroebnerBasis_self I).normalForm_normalForm (isUnit_self I) q

/-- Direct-sum decomposition `MvPolynomial σ K = restrictSupport K (m.standardMonomials I) ⊕ I`. -/
theorem isCompl_restrictSupport_standardMonomials :
    IsCompl (restrictSupport K (m.standardMonomials I)) (I.restrictScalars K) :=
  (m.isGroebnerBasis_self I).isCompl_restrictSupport_standardMonomials (isUnit_self I)

/-- Over a field `K`, `m.normalForm I` never increases `m.withBotDegree`. -/
theorem withBotDegree_normalForm_le (q : MvPolynomial σ K) :
    m.toWithBotSyn (m.withBotDegree (m.normalForm I q)) ≤ m.toWithBotSyn (m.withBotDegree q) :=
  (m.isGroebnerBasis_self I).withBotDegree_normalForm_le (isUnit_self I) q

/-- Over a field `K`, `m.normalForm I` satisfies `m.degree (m.normalForm I q) ≼[m] m.degree q`. -/
theorem degree_normalForm_le (q : MvPolynomial σ K) :
    m.degree (m.normalForm I q) ≼[m] m.degree q :=
  (m.isGroebnerBasis_self I).degree_normalForm_le (isUnit_self I) q

end NormalFormField
end MonomialOrder

/-! ### 2. Combinatorial properties of `standardMonomials` and point-set escaliers -/

namespace MvPolynomial

/-- Over a field extension `K / k`, `vanishingIdeal k V = ⊤` if and only if `V = ∅`. -/
theorem vanishingIdeal_eq_top_iff {σ k K : Type*} [Field k] [Field K] [Algebra k K]
    {V : Set (σ → K)} : vanishingIdeal k V = ⊤ ↔ V = ∅ := by
  refine ⟨fun h ↦ Set.eq_empty_iff_forall_notMem.2 fun x hx ↦ ?_, ?_⟩
  · have h1 : (1 : MvPolynomial σ k) ∈ vanishingIdeal k V := h ▸ Submodule.mem_top
    exact one_ne_zero (by simpa using mem_vanishingIdeal_iff.1 h1 x hx : (1 : K) = 0)
  · rintro rfl; exact vanishingIdeal_empty

end MvPolynomial

namespace MonomialOrder

section EscalierCommSemiring

variable {σ R : Type*} [CommSemiring R]

/-- Ideal inclusion reverses standard-monomial escaliers: `I ≤ J` implies
`m.standardMonomials J ⊆ m.standardMonomials I`. -/
theorem standardMonomials_anti {m : MonomialOrder σ} {I J : Ideal (MvPolynomial σ R)}
    (hIJ : I ≤ J) : m.standardMonomials J ⊆ m.standardMonomials I := fun _ hc ↦
  mem_standardMonomials_iff.2 fun p hp ↦ (mem_standardMonomials_iff.1 hc) p (hIJ hp)

end EscalierCommSemiring

section EscalierField

variable {σ K : Type*} [Field K]

/-- Point-set monotonicity of the Gröbner escalier: `V ⊆ W` implies
`m.standardMonomials (vanishingIdeal k V) ⊆ m.standardMonomials (vanishingIdeal k W)`. -/
theorem standardMonomials_vanishingIdeal_mono {k : Type*} [Field k] [Algebra k K]
    {m : MonomialOrder σ} {V W : Set (σ → K)} (hVW : V ⊆ W) :
    m.standardMonomials (vanishingIdeal k V) ⊆ m.standardMonomials (vanishingIdeal k W) :=
  standardMonomials_anti (vanishingIdeal_anti_mono hVW)

private lemma eq_C_leadingCoeff_of_degree_le_zero {m : MonomialOrder σ} {p : MvPolynomial σ K}
    (hp : m.degree p ≤ 0) : p = C (m.leadingCoeff p) := by
  classical
  have hdeg0 : m.degree p = 0 := le_antisymm hp (fun _ ↦ Nat.zero_le _)
  ext α; rw [coeff_C]; split_ifs with hα
  · subst hα; rw [leadingCoeff, hdeg0]
  · by_contra hne
    have hle : m.toSyn α ≤ m.toSyn 0 := hdeg0 ▸ m.le_degree (mem_support_iff.2 hne)
    exact hα (m.toSyn.injective (le_antisymm hle (by simp)))

/-- Over a field `K`, `(0 : σ →₀ ℕ) ∈ m.standardMonomials I` if and only if `I ≠ ⊤`. -/
theorem zero_mem_standardMonomials_iff {m : MonomialOrder σ}
    {I : Ideal (MvPolynomial σ K)} : (0 : σ →₀ ℕ) ∈ m.standardMonomials I ↔ I ≠ ⊤ := by
  rw [mem_standardMonomials_iff]
  refine ⟨fun h0 htop ↦ h0 1 (htop ▸ Submodule.mem_top) one_ne_zero (by simp),
    fun hne p hp hp0 hdeg ↦ hne ((Ideal.eq_top_iff_one I).2 ?_)⟩
  have hpC : p = C (m.leadingCoeff p) := eq_C_leadingCoeff_of_degree_le_zero hdeg
  have h1 : (C (m.leadingCoeff p)⁻¹ : MvPolynomial σ K) * C (m.leadingCoeff p) = 1 := by
    rw [← C_mul, inv_mul_cancel₀ (m.leadingCoeff_ne_zero_iff.2 hp0), map_one]
  exact h1 ▸ (hpC ▸ I.mul_mem_left (C (m.leadingCoeff p)⁻¹) hp)

/-- Over a field `K`, `m.standardMonomials I = ∅` if and only if `I = ⊤`. -/
theorem standardMonomials_eq_empty_iff {m : MonomialOrder σ}
    {I : Ideal (MvPolynomial σ K)} : m.standardMonomials I = ∅ ↔ I = ⊤ :=
  ⟨fun h ↦ by_contra fun hne ↦ Set.notMem_empty 0 (h ▸ zero_mem_standardMonomials_iff.2 hne),
   fun h ↦ Set.eq_empty_iff_forall_notMem.2 fun _ hα ↦
    (zero_mem_standardMonomials_iff.1
      (m.isLowerSet_standardMonomials I (fun _ ↦ Nat.zero_le _) hα)) h⟩

/-- Over a field `K`, `m.standardMonomials I` is nonempty if and only if `I ≠ ⊤`. -/
theorem standardMonomials_nonempty_iff {m : MonomialOrder σ} {I : Ideal (MvPolynomial σ K)} :
    (m.standardMonomials I).Nonempty ↔ I ≠ ⊤ := by
  rw [← Set.ne_empty_iff_nonempty, ne_eq, standardMonomials_eq_empty_iff]

/-- Over a field `K`, `0 ∈ m.standardMonomials (vanishingIdeal K V)` iff `V.Nonempty`. -/
theorem zero_mem_standardMonomials_vanishingIdeal_iff {m : MonomialOrder σ} {V : Set (σ → K)} :
    (0 : σ →₀ ℕ) ∈ m.standardMonomials (vanishingIdeal K V) ↔ V.Nonempty := by
  rw [zero_mem_standardMonomials_iff, ne_eq, MvPolynomial.vanishingIdeal_eq_top_iff]
  exact Set.ne_empty_iff_nonempty

/-- For any finite point set `Ξ : Finset (σ → K)` and arbitrary variable index type `σ`, the
escalier `m.standardMonomials (vanishingIdeal K ↑Ξ)` is finite. -/
theorem finite_standardMonomials_vanishingIdeal (m : MonomialOrder σ) (Ξ : Finset (σ → K)) :
    (m.standardMonomials (vanishingIdeal K (Ξ : Set (σ → K)))).Finite := by
  let I := vanishingIdeal K (Ξ : Set (σ → K))
  have : Module.Finite K (MvPolynomial σ K ⧸ I) := moduleFinite_quotient_vanishingIdeal Ξ
  have : Finite ↥(m.standardMonomials I) :=
    Module.Finite.finite_basis ((m.isGroebnerBasis_self I).basisQuotient (isUnit_self I))
  exact Set.toFinite _

/-- The cardinality of `m.standardMonomials (vanishingIdeal K ↑Ξ)` equals `Ξ.card`. -/
theorem natCard_standardMonomials_vanishingIdeal (m : MonomialOrder σ) (Ξ : Finset (σ → K)) :
    Nat.card ↥(m.standardMonomials (vanishingIdeal K (Ξ : Set (σ → K)))) = Ξ.card := by
  let I := vanishingIdeal K (Ξ : Set (σ → K))
  have : Module.Finite K (MvPolynomial σ K ⧸ I) := moduleFinite_quotient_vanishingIdeal Ξ
  let b := (m.isGroebnerBasis_self I).basisQuotient (isUnit_self I)
  have : Finite ↥(m.standardMonomials I) := Module.Finite.finite_basis b
  let _ : Fintype ↥(m.standardMonomials I) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card, ← Module.finrank_eq_card_basis b, finrank_quotient_vanishingIdeal]

/-- Finite Gröbner escalier `N_≺(I(Ξ))` of `Ξ : Finset (σ → K)` bundled as a `Finset (σ →₀ ℕ)`. -/
noncomputable def standardMonomialsFinset (m : MonomialOrder σ) (Ξ : Finset (σ → K)) :
    Finset (σ →₀ ℕ) := (m.finite_standardMonomials_vanishingIdeal Ξ).toFinset

theorem standardMonomialsFinset_def (m : MonomialOrder σ) (Ξ : Finset (σ → K)) :
    m.standardMonomialsFinset Ξ = (m.finite_standardMonomials_vanishingIdeal Ξ).toFinset := rfl

@[simp, grind =] theorem mem_standardMonomialsFinset {m : MonomialOrder σ} {Ξ : Finset (σ → K)}
    {α : σ →₀ ℕ} : α ∈ m.standardMonomialsFinset Ξ ↔
      α ∈ m.standardMonomials (vanishingIdeal K (Ξ : Set (σ → K))) := Set.Finite.mem_toFinset _

@[simp] theorem coe_standardMonomialsFinset (m : MonomialOrder σ) (Ξ : Finset (σ → K)) :
    (m.standardMonomialsFinset Ξ : Set (σ →₀ ℕ)) =
      m.standardMonomials (vanishingIdeal K (Ξ : Set (σ → K))) := Set.Finite.coe_toFinset _

/-- The finite Gröbner escalier `m.standardMonomialsFinset Ξ` has cardinality `Ξ.card`. -/
@[simp] theorem card_standardMonomialsFinset (m : MonomialOrder σ) (Ξ : Finset (σ → K)) :
    (m.standardMonomialsFinset Ξ).card = Ξ.card := by
  have h := m.natCard_standardMonomials_vanishingIdeal Ξ
  rwa [← coe_standardMonomialsFinset, Nat.card_coe_set_eq, Set.ncard_coe_finset] at h

theorem standardMonomialsFinset_mono {m : MonomialOrder σ} {Ξ' Ξ : Finset (σ → K)}
    (h : Ξ' ⊆ Ξ) : m.standardMonomialsFinset Ξ' ⊆ m.standardMonomialsFinset Ξ := by
  rw [← Finset.coe_subset, coe_standardMonomialsFinset, coe_standardMonomialsFinset]
  exact standardMonomials_vanishingIdeal_mono (Finset.coe_subset.2 h)

@[simp] theorem standardMonomialsFinset_empty (m : MonomialOrder σ) :
    m.standardMonomialsFinset (∅ : Finset (σ → K)) = ∅ := by
  rw [← Finset.card_eq_zero, card_standardMonomialsFinset, Finset.card_empty]

/-- The Gröbner escalier of any singleton point `{ξ}` is `{0}`. -/
@[simp] theorem standardMonomialsFinset_singleton (m : MonomialOrder σ) (ξ : σ → K) :
    m.standardMonomialsFinset ({ξ} : Finset (σ → K)) = {0} := by
  have h0 : (0 : σ →₀ ℕ) ∈ m.standardMonomialsFinset ({ξ} : Finset (σ → K)) := by
    rw [mem_standardMonomialsFinset, zero_mem_standardMonomials_vanishingIdeal_iff]
    exact Finset.coe_nonempty.2 (Finset.singleton_nonempty ξ)
  obtain ⟨α, hα⟩ := Finset.card_eq_one.1
    (by simp : (m.standardMonomialsFinset ({ξ} : Finset (σ → K))).card = 1)
  rw [hα] at h0 ⊢; rw [Finset.mem_singleton.1 h0]

end EscalierField

/-! ### 3. Monomial border and minimal complement characterization -/

section MonomialBorder
variable {σ : Type*}

/-- **Monomial border** `∂N` of `N : Finset (σ →₀ ℕ)` over a finite variable type `σ`: the finite
set of exponents outside `N` obtained by adding a unit coordinate `e_i` to an element of `N`. -/
noncomputable def monomialBorder [Fintype σ] [DecidableEq σ] (N : Finset (σ →₀ ℕ)) :
    Finset (σ →₀ ℕ) := (Finset.univ.biUnion fun i ↦ N.image (· + Finsupp.single i 1)) \ N

theorem monomialBorder_def [Fintype σ] [DecidableEq σ] (N : Finset (σ →₀ ℕ)) :
    monomialBorder N = (Finset.univ.biUnion fun i ↦ N.image (· + Finsupp.single i 1)) \ N := rfl

@[simp, grind =] theorem mem_monomialBorder_iff [Fintype σ] [DecidableEq σ]
    {N : Finset (σ →₀ ℕ)} {β : σ →₀ ℕ} :
    β ∈ monomialBorder N ↔ β ∉ N ∧ ∃ α ∈ N, ∃ i : σ, β = α + Finsupp.single i 1 := by
  rw [monomialBorder_def, Finset.mem_sdiff, Finset.mem_biUnion]
  refine ⟨fun ⟨⟨i, _, hmem⟩, hnot⟩ ↦ ?_, fun ⟨hnot, α, hα, i, hβ⟩ ↦ ?_⟩
  · obtain ⟨α, hα, rfl⟩ := Finset.mem_image.1 hmem; exact ⟨hnot, α, hα, i, rfl⟩
  · exact ⟨⟨i, Finset.mem_univ i, Finset.mem_image.2 ⟨α, hα, hβ.symm⟩⟩, hnot⟩

@[simp] theorem monomialBorder_empty [Fintype σ] [DecidableEq σ] :
    monomialBorder (∅ : Finset (σ →₀ ℕ)) = ∅ := by ext β; simp

theorem disjoint_monomialBorder [Fintype σ] [DecidableEq σ] (N : Finset (σ →₀ ℕ)) :
    Disjoint (monomialBorder N) N := Finset.sdiff_disjoint

/-- Every exponent `γ ∉ N` lies above (`≥`) some divisibility-minimal element of `Nᶜ`. -/
theorem exists_minimal_le_of_notMem {N : Set (σ →₀ ℕ)} {γ : σ →₀ ℕ} (hγ : γ ∉ N) :
    ∃ β, Minimal (· ∉ N) β ∧ β ≤ γ :=
  let ⟨β, hβγ, hmin⟩ := exists_minimal_le_of_wellFoundedLT (· ∉ N) γ hγ
  ⟨β, hmin, hβγ⟩

/-- If `0 ∈ N`, every divisibility-minimal element `β` of `Nᶜ` has the form
`α + Finsupp.single i 1` for some `α ∈ N` and coordinate `i : σ`. -/
theorem minimal_notMem_mem_border {N : Set (σ →₀ ℕ)} (h0 : (0 : σ →₀ ℕ) ∈ N) {β : σ →₀ ℕ}
    (hβ : Minimal (· ∉ N) β) : ∃ α ∈ N, ∃ i : σ, β = α + Finsupp.single i 1 := by
  obtain ⟨i, hi⟩ := Finsupp.ne_iff.1 (fun h : β = 0 ↦ hβ.prop (h ▸ h0))
  have hle : Finsupp.single i 1 ≤ β := fun j ↦ by
    rcases eq_or_ne j i with rfl | hji
    · rw [Finsupp.single_eq_same]; exact Nat.one_le_iff_ne_zero.2 (by simpa using hi)
    · rw [Finsupp.single_eq_of_ne hji]; exact Nat.zero_le _
  set α := β - Finsupp.single i 1
  have hadd : α + Finsupp.single i 1 = β := tsub_add_cancel_of_le hle
  have hlt : α < β := lt_of_le_of_ne (hadd ▸ le_self_add) fun heq ↦ by
    have hval := congr_arg (fun f : σ →₀ ℕ ↦ f i) (heq ▸ hadd); simp at hval
  exact ⟨α, by_contra fun hα ↦ not_le_of_gt hlt (hβ.le_of_le hα hlt.le), i, hadd.symm⟩

/-- For finite `σ` and `N : Finset (σ →₀ ℕ)` containing `0`, every divisibility-minimal element of
`(N : Set (σ →₀ ℕ))ᶜ` belongs to `monomialBorder N`. -/
theorem mem_monomialBorder_of_minimal_notMem [Fintype σ] [DecidableEq σ] {N : Finset (σ →₀ ℕ)}
    (h0 : (0 : σ →₀ ℕ) ∈ N) {β : σ →₀ ℕ} (hβ : Minimal (· ∉ (N : Set (σ →₀ ℕ))) β) :
    β ∈ monomialBorder N :=
  mem_monomialBorder_iff.2 ⟨hβ.prop, minimal_notMem_mem_border h0 hβ⟩

/-- Over a finite variable set `σ`, the divisibility-minimal elements of `Nᶜ` form a finite set by
Dickson's lemma. -/
theorem finite_minimal_notMem [Finite σ] (N : Set (σ →₀ ℕ)) :
    {β : σ →₀ ℕ | Minimal (· ∉ N) β}.Finite :=
  WellQuasiOrderedLE.finite_of_isAntichain
    fun _ (hα : Minimal (· ∉ N) _) _ (hβ : Minimal (· ∉ N) _) hne hle ↦
      hne (le_antisymm hle (hβ.le_of_le hα.prop hle))

end MonomialBorder

section MinimalComplGroebner

variable {σ K : Type*} [Field K]

/-- For a proper ideal `I ≠ ⊤` over a field `K` on a finite variable type `σ` with finite escalier
`m.standardMonomials I`, the divisibility-minimal non-standard exponents lie inside
`monomialBorder hfin.toFinset`. -/
theorem minimalCompl_standardMonomials_subset_monomialBorder [Fintype σ] [DecidableEq σ]
    {m : MonomialOrder σ} {I : Ideal (MvPolynomial σ K)} (hI : I ≠ ⊤)
    (hfin : (m.standardMonomials I).Finite) :
    {β : σ →₀ ℕ | Minimal (· ∉ m.standardMonomials I) β} ⊆
      (monomialBorder hfin.toFinset : Set (σ →₀ ℕ)) := fun _ hβ ↦
  mem_monomialBorder_of_minimal_notMem (hfin.mem_toFinset.2 (zero_mem_standardMonomials_iff.2 hI))
    (by simpa [hfin.coe_toFinset] using hβ)

private lemma minimal_notMem_standardMonomials_iff_minimal_degree {m : MonomialOrder σ}
    {I : Ideal (MvPolynomial σ K)} {β : σ →₀ ℕ} :
    Minimal (· ∉ m.standardMonomials I) β ↔
      Minimal (· ∈ m.degree '' {p : MvPolynomial σ K | p ∈ I ∧ p ≠ 0}) β := by
  let D : Set (σ →₀ ℕ) := m.degree '' {p : MvPolynomial σ K | p ∈ I ∧ p ≠ 0}
  have hnot_iff : ∀ γ : σ →₀ ℕ, γ ∉ m.standardMonomials I ↔ ∃ α ∈ D, α ≤ γ := fun γ ↦ by
    rw [mem_standardMonomials_iff]; push Not
    exact ⟨fun ⟨p, hp, hp0, hpγ⟩ ↦ ⟨m.degree p, ⟨p, ⟨hp, hp0⟩, rfl⟩, hpγ⟩,
      fun ⟨_, ⟨p, ⟨hp, hp0⟩, rfl⟩, hpγ⟩ ↦ ⟨p, hp, hp0, hpγ⟩⟩
  refine ⟨fun hβ ↦ ⟨?_, fun α hαD hαβ ↦ hβ.le_of_le ((hnot_iff α).2 ⟨α, hαD, le_rfl⟩) hαβ⟩,
    fun hβ ↦ ⟨(hnot_iff β).2 ⟨β, hβ.prop, le_rfl⟩, fun γ hγ hγβ ↦ ?_⟩⟩
  · obtain ⟨α, hαD, hαβ⟩ := (hnot_iff β).1 hβ.prop
    exact le_antisymm (hβ.le_of_le ((hnot_iff α).2 ⟨α, hαD, le_rfl⟩) hαβ) hαβ ▸ hαD
  · obtain ⟨α, hαD, hαγ⟩ := (hnot_iff γ).1 hγ
    exact (hβ.le_of_le hαD (hαγ.trans hγβ)).trans hαγ

private lemma monic_monomial_sub_normalForm {m : MonomialOrder σ}
    {I : Ideal (MvPolynomial σ K)} {a : σ →₀ ℕ}
    (ha : a ∈ m.degree '' {p : MvPolynomial σ K | p ∈ I ∧ p ≠ 0}) :
    monomial a (1 : K) - m.normalForm I (monomial a 1) ∈ I ∧
      monomial a (1 : K) - m.normalForm I (monomial a 1) ≠ 0 ∧
      m.degree (monomial a (1 : K) - m.normalForm I (monomial a 1)) = a ∧
      m.Monic (monomial a (1 : K) - m.normalForm I (monomial a 1)) := by
  obtain ⟨p, ⟨hp, hp0⟩, rfl⟩ := ha
  exact (m.isGroebnerBasis_self I).monic_monomial_sub_of_isRemainder
    (((m.isGroebnerBasis_self I).isRemainder_iff_eq_normalForm (isUnit_self I)).2 rfl) hp hp0 rfl

/-- **Canonical reduced monic Gröbner basis from minimal non-standard exponents.** Over a field
`K`, the set `{X^β - m.normalForm I (X^β) | Minimal (· ∉ m.standardMonomials I) β}` is a reduced
monic Gröbner basis of `I`. -/
theorem isReducedGroebnerBasis_image_minimalCompl (m : MonomialOrder σ)
    (I : Ideal (MvPolynomial σ K)) :
    m.IsReducedGroebnerBasis
      ((fun β ↦ monomial β (1 : K) - m.normalForm I (monomial β (1 : K))) ''
        {β : σ →₀ ℕ | Minimal (· ∉ m.standardMonomials I) β}) I := by
  let D : Set (σ →₀ ℕ) := m.degree '' {p : MvPolynomial σ K | p ∈ I ∧ p ≠ 0}
  let red (a : σ →₀ ℕ) : MvPolynomial σ K := monomial a (1 : K) - m.normalForm I (monomial a 1)
  have hM : {β : σ →₀ ℕ | Minimal (· ∉ m.standardMonomials I) β} = {a | Minimal (· ∈ D) a} :=
    Set.ext fun _ ↦ minimal_notMem_standardMonomials_iff_minimal_degree
  rw [hM]
  refine ⟨(m.isGroebnerBasis_iff_forall_exists_degree_le_degree ?_).2 ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · rintro _ ⟨a, ha, rfl⟩ -
    rw [(monic_monomial_sub_normalForm ha.prop).2.2.2.leadingCoeff_eq_one]; exact isUnit_one
  · rintro _ ⟨a, ha, rfl⟩; exact (monic_monomial_sub_normalForm ha.prop).1
  · intro p hp hp0
    obtain ⟨a, hap, ha⟩ := exists_minimal_le_of_wellFoundedLT (· ∈ D) (m.degree p)
      ⟨p, ⟨hp, hp0⟩, rfl⟩
    exact ⟨red a, ⟨a, ha, rfl⟩, (monic_monomial_sub_normalForm ha.prop).2.1,
      (monic_monomial_sub_normalForm ha.prop).2.2.1.symm ▸ hap⟩
  · rintro _ ⟨a, ha, rfl⟩; exact (monic_monomial_sub_normalForm ha.prop).2.1
  · rintro _ ⟨a, ha, rfl⟩; exact (monic_monomial_sub_normalForm ha.prop).2.2.2
  · rintro _ ⟨a, ha, rfl⟩ c hc _ ⟨b, hb, rfl⟩ hne hle
    classical
    rw [(monic_monomial_sub_normalForm hb.prop).2.2.1] at hle
    rcases Finset.mem_union.1 (support_sub σ _ _ hc) with hc | hc
    · rw [Finset.mem_singleton.1 (support_monomial_subset hc)] at hle
      exact hne (congrArg red (le_antisymm hle (ha.le_of_le hb.prop hle)))
    · obtain ⟨q, ⟨hq, hq0⟩, hqb⟩ := hb.prop
      exact (m.isGroebnerBasis_self I).not_degree_le_of_isRemainder
        (((m.isGroebnerBasis_self I).isRemainder_iff_eq_normalForm (isUnit_self I)).2 rfl)
        hc hq hq0 (hqb ▸ hle)

/-- Any reduced monic Gröbner basis `G` of `I` over a field `K` equals the canonical family
`{X^β - m.normalForm I (X^β) | Minimal (· ∉ m.standardMonomials I) β}`. -/
theorem eq_image_minimalCompl_of_isReducedGroebnerBasis {m : MonomialOrder σ}
    {G : Set (MvPolynomial σ K)} {I : Ideal (MvPolynomial σ K)}
    (hG : m.IsReducedGroebnerBasis G I) :
    G = (fun β ↦ monomial β (1 : K) - m.normalForm I (monomial β (1 : K))) ''
      {β : σ →₀ ℕ | Minimal (· ∉ m.standardMonomials I) β} :=
  hG.eq (m.isReducedGroebnerBasis_image_minimalCompl I)

/-- The leading exponents of any reduced monic Gröbner basis `G` of `I` over a field `K` are
precisely the divisibility-minimal elements of `(m.standardMonomials I)ᶜ`. -/
theorem image_degree_eq_minimalCompl_of_isReducedGroebnerBasis {m : MonomialOrder σ}
    {G : Set (MvPolynomial σ K)} {I : Ideal (MvPolynomial σ K)}
    (hG : m.IsReducedGroebnerBasis G I) :
    m.degree '' G = {β : σ →₀ ℕ | Minimal (· ∉ m.standardMonomials I) β} := by
  rw [eq_image_minimalCompl_of_isReducedGroebnerBasis hG, Set.image_image]; ext β
  refine ⟨?_, fun hβ ↦ ⟨β, hβ, ?_⟩⟩
  · rintro ⟨α, hα, rfl⟩; dsimp only
    rwa [(monic_monomial_sub_normalForm
      (minimal_notMem_standardMonomials_iff_minimal_degree.1 hα).prop).2.2.1]
  · dsimp only
    exact (monic_monomial_sub_normalForm
      (minimal_notMem_standardMonomials_iff_minimal_degree.1 hβ).prop).2.2.1

end MinimalComplGroebner
end MonomialOrder

/-! ### 4. Escalier submodule and degree-reducing interpolation spaces -/

namespace MvPolynomial
section MonomialTest
variable {σ R : Type*} [CommSemiring R]

/-- **Monomial test for degree reduction.** An `R`-linear endomorphism `L` of `MvPolynomial σ R`
never increases `m.withBotDegree` on all polynomials if and only if it never increases
`m.withBotDegree` on pure monomials `monomial α 1`. -/
theorem linearMap_withBotDegree_le_iff_forall_monomial (m : MonomialOrder σ)
    (L : MvPolynomial σ R →ₗ[R] MvPolynomial σ R) :
    (∀ q : MvPolynomial σ R,
        m.toWithBotSyn (m.withBotDegree (L q)) ≤ m.toWithBotSyn (m.withBotDegree q)) ↔
      ∀ α : σ →₀ ℕ,
        m.toWithBotSyn (m.withBotDegree (L (monomial α (1 : R)))) ≤
          m.toWithBotSyn (m.withBotDegree (monomial α (1 : R))) := by
  refine ⟨fun h α ↦ h (monomial α 1), fun h q ↦ ?_⟩
  classical
  rcases subsingleton_or_nontrivial R with hsub | hnt
  · simp [Subsingleton.elim q 0]
  have hq : q = ∑ α ∈ q.support, q.coeff α • monomial α (1 : R) := by
    conv_lhs => rw [q.as_sum]
    exact Finset.sum_congr rfl fun α _ ↦ by simp [smul_monomial]
  conv_lhs => rw [hq, map_sum]
  refine m.withBotDegree_sum_le.trans (Finset.sup_le fun α hα ↦ ?_)
  rw [map_smul]
  refine (m.withBotDegree_le_withBotDegree_of_support_subset support_smul).trans ((h α).trans ?_)
  have hdeg : m.withBotDegree (monomial α (1 : R)) = α := by simp [m.withBotDegree_monomial]
  rw [hdeg]; exact m.le_withBotDegree hα

end MonomialTest
section DegreeReducingSpace
variable {σ K : Type*} [Field K]

/-- **Escalier submodule** `P_≺(Ξ)` of `MvPolynomial σ K` attached to `m` and `Ξ : Finset (σ → K)`:
the `K`-submodule of polynomials supported on `m.standardMonomials (vanishingIdeal K ↑Ξ)`. -/
noncomputable def escalierSubmodule (m : MonomialOrder σ) (Ξ : Finset (σ → K)) :
    Submodule K (MvPolynomial σ K) :=
  restrictSupport K (m.standardMonomials (vanishingIdeal K (Ξ : Set (σ → K))))

theorem escalierSubmodule_def (m : MonomialOrder σ) (Ξ : Finset (σ → K)) :
    escalierSubmodule m Ξ =
      restrictSupport K (m.standardMonomials (vanishingIdeal K (Ξ : Set (σ → K)))) := rfl

@[simp, grind =] theorem mem_escalierSubmodule_iff {m : MonomialOrder σ} {Ξ : Finset (σ → K)}
    {p : MvPolynomial σ K} : p ∈ escalierSubmodule m Ξ ↔
      (p.support : Set (σ →₀ ℕ)) ⊆ m.standardMonomials (vanishingIdeal K (Ξ : Set (σ → K))) :=
  Iff.rfl

theorem monomial_mem_escalierSubmodule_iff {m : MonomialOrder σ} {Ξ : Finset (σ → K)}
    {α : σ →₀ ℕ} : monomial α (1 : K) ∈ escalierSubmodule m Ξ ↔
      α ∈ m.standardMonomials (vanishingIdeal K (Ξ : Set (σ → K))) := by
  rw [escalierSubmodule_def, monomial_mem_restrictSupport, or_iff_left one_ne_zero]

theorem escalierSubmodule_eq_span_monomial (m : MonomialOrder σ) (Ξ : Finset (σ → K)) :
    escalierSubmodule m Ξ = Submodule.span K ((fun α ↦ monomial α (1 : K)) ''
      m.standardMonomials (vanishingIdeal K (Ξ : Set (σ → K)))) :=
  restrictSupport_eq_span (R := K) _

/-- **Sauer--de Boor `m`-degree-reducing interpolation space**: a `K`-submodule `P` of
`MvPolynomial σ K` is `m`-degree-reducing for `Ξ` when `P` interpolates `Ξ` and its Lagrange
projector never increases `m.withBotDegree`. -/
def IsDegreeReducingSpace (m : MonomialOrder σ) (Ξ : Finset (σ → K))
    (P : Submodule K (MvPolynomial σ K)) : Prop :=
  ∃ h : IsInterpolationSpace Ξ P, ∀ q : MvPolynomial σ K,
    m.toWithBotSyn (m.withBotDegree (h.lagrangeProjector q)) ≤ m.toWithBotSyn (m.withBotDegree q)

theorem isDegreeReducingSpace_def (m : MonomialOrder σ) (Ξ : Finset (σ → K))
    (P : Submodule K (MvPolynomial σ K)) :
    IsDegreeReducingSpace m Ξ P ↔ ∃ h : IsInterpolationSpace Ξ P, ∀ q : MvPolynomial σ K,
      m.toWithBotSyn (m.withBotDegree (h.lagrangeProjector q)) ≤
        m.toWithBotSyn (m.withBotDegree q) := Iff.rfl

/-- Elementwise characterization of `MvPolynomial.IsDegreeReducingSpace`: `P` interpolates `Ξ`, and
every `p ∈ P` agreeing with `q` on `Ξ` has `withBotDegree` at most that of `q`. -/
theorem isDegreeReducingSpace_iff {m : MonomialOrder σ} {Ξ : Finset (σ → K)}
    {P : Submodule K (MvPolynomial σ K)} :
    IsDegreeReducingSpace m Ξ P ↔ IsInterpolationSpace Ξ P ∧
      ∀ q p : MvPolynomial σ K, p ∈ P → q - p ∈ vanishingIdeal K (Ξ : Set (σ → K)) →
        m.toWithBotSyn (m.withBotDegree p) ≤ m.toWithBotSyn (m.withBotDegree q) := by
  rw [isDegreeReducingSpace_def]
  refine ⟨fun ⟨h, hdeg⟩ ↦ ⟨h, fun q p hp hqp ↦ ?_⟩, fun ⟨h, hdeg⟩ ↦ ⟨h, fun q ↦ ?_⟩⟩
  · rw [← h.lagrangeProjector_eq_iff.2 ⟨hp, hqp⟩]; exact hdeg q
  · exact hdeg q (h.lagrangeProjector q) (h.lagrangeProjector_mem q)
      (h.sub_lagrangeProjector_mem_vanishingIdeal q)

/-- Monomial criterion for `MvPolynomial.IsDegreeReducingSpace`: it suffices to verify degree
reduction of `lagrangeProjector` on pure monomials `monomial α 1`. -/
theorem isDegreeReducingSpace_iff_forall_monomial {m : MonomialOrder σ} {Ξ : Finset (σ → K)}
    {P : Submodule K (MvPolynomial σ K)} :
    IsDegreeReducingSpace m Ξ P ↔ ∃ h : IsInterpolationSpace Ξ P, ∀ α : σ →₀ ℕ,
      m.toWithBotSyn (m.withBotDegree (h.lagrangeProjector (monomial α (1 : K)))) ≤
        m.toWithBotSyn (m.withBotDegree (monomial α (1 : K))) :=
  exists_congr fun h ↦ linearMap_withBotDegree_le_iff_forall_monomial m h.lagrangeProjector

@[simp, grind =] theorem isDegreeReducingSpace_empty_iff {m : MonomialOrder σ}
    {P : Submodule K (MvPolynomial σ K)} :
    IsDegreeReducingSpace m (∅ : Finset (σ → K)) P ↔ P = ⊥ := by
  rw [isDegreeReducingSpace_iff, isInterpolationSpace_empty_iff]
  refine ⟨And.left, fun h ↦ ⟨h, fun q p hp _ ↦ ?_⟩⟩; subst h; rw [(Submodule.mem_bot K).1 hp]; simp

theorem isDegreeReducingSpace_empty (m : MonomialOrder σ) :
    IsDegreeReducingSpace m (∅ : Finset (σ → K)) (⊥ : Submodule K (MvPolynomial σ K)) :=
  isDegreeReducingSpace_empty_iff.2 rfl

namespace IsDegreeReducingSpace
variable {m : MonomialOrder σ} {Ξ : Finset (σ → K)} {P : Submodule K (MvPolynomial σ K)}

theorem isInterpolationSpace (h : IsDegreeReducingSpace m Ξ P) : IsInterpolationSpace Ξ P := h.1

/-- The Lagrange projector of an `m`-degree-reducing space never increases `m.withBotDegree`. -/
theorem withBotDegree_lagrangeProjector_le (h : IsDegreeReducingSpace m Ξ P)
    (q : MvPolynomial σ K) :
    m.toWithBotSyn (m.withBotDegree (h.isInterpolationSpace.lagrangeProjector q)) ≤
      m.toWithBotSyn (m.withBotDegree q) := h.2 q

theorem degree_lagrangeProjector_le (h : IsDegreeReducingSpace m Ξ P) (q : MvPolynomial σ K) :
    m.degree (h.isInterpolationSpace.lagrangeProjector q) ≼[m] m.degree q := by
  set r := h.isInterpolationSpace.lagrangeProjector q
  rcases eq_or_ne r 0 with hr0 | hr0
  · rw [hr0]; simp
  · have hle : m.toWithBotSyn (m.withBotDegree r) ≤ m.toWithBotSyn (m.withBotDegree q) :=
      h.withBotDegree_lagrangeProjector_le q
    rw [(m.withBotDegree_eq_coe_degree_iff r).2 hr0, m.toWithBotSyn_apply_coe] at hle
    exact WithBot.coe_le_coe.1 (hle.trans (m.toWithBotSyn_withBotDegree_le_toSyn_degree q))

/-- **Leading-exponent escalier membership.** In any `m`-degree-reducing interpolation space `P` for
`Ξ`, the leading exponent `m.degree p` of every nonzero `p ∈ P` belongs to
`m.standardMonomials (vanishingIdeal K ↑Ξ)`. -/
theorem degree_mem_standardMonomials (h : IsDegreeReducingSpace m Ξ P) {p : MvPolynomial σ K}
    (hp : p ∈ P) (hp0 : p ≠ 0) :
    m.degree p ∈ m.standardMonomials (vanishingIdeal K (Ξ : Set (σ → K))) := by
  classical
  rw [MonomialOrder.mem_standardMonomials_iff]; intro f hf hf0 hfp
  let I : Ideal (MvPolynomial σ K) := vanishingIdeal K (Ξ : Set (σ → K))
  let u : MvPolynomial σ K := monomial (m.degree p - m.degree f) (1 : K) * m.monicNormalize f
  have hu_monic : m.Monic u :=
    (m.monic_monomial_one (d := m.degree p - m.degree f)).mul (m.monic_monicNormalize hf0)
  have hu_deg : m.degree u = m.degree p := by
    have h10 := (m.monic_monomial_one (R := K) (d := m.degree p - m.degree f)).ne_zero
    have hdega : m.degree (monomial (m.degree p - m.degree f) (1 : K)) =
        m.degree p - m.degree f := by simp [m.degree_monomial]
    rw [m.degree_mul h10 (m.monic_monicNormalize hf0).ne_zero, hdega, m.degree_monicNormalize,
      tsub_add_cancel_of_le hfp]
  let g : MvPolynomial σ K := C (m.leadingCoeff p) * u
  have hgI : g ∈ I := I.mul_mem_left _ (I.mul_mem_left _
    (by rw [m.monicNormalize_def]; exact I.mul_mem_left _ hf))
  have hgp_deg : m.toWithBotSyn (m.withBotDegree g) ≤ m.toWithBotSyn (m.withBotDegree p) := by
    have hlc : C (m.leadingCoeff p) ≠ (0 : MvPolynomial σ K) :=
      C_ne_zero.2 (m.leadingCoeff_ne_zero_iff.2 hp0)
    have hg0 : g ≠ 0 := mul_ne_zero hlc hu_monic.ne_zero
    rw [(m.withBotDegree_eq_coe_degree_iff g).2 hg0, (m.withBotDegree_eq_coe_degree_iff p).2 hp0,
      m.toWithBotSyn_apply_coe, m.toWithBotSyn_apply_coe, WithBot.coe_le_coe,
      m.degree_mul hlc hu_monic.ne_zero, m.degree_C, zero_add, hu_deg]
  have hlt := m.withBotDegree_sub_lt hp0 hgp_deg
    (by rw [coeff_C_mul, ← hu_deg, hu_monic.coeff_degree, mul_one])
  have hproj : h.isInterpolationSpace.lagrangeProjector (p - g) = p :=
    h.isInterpolationSpace.lagrangeProjector_eq_iff.2 ⟨hp, sub_sub_cancel_left p g ▸ I.neg_mem hgI⟩
  have hle := h.withBotDegree_lagrangeProjector_le (p - g)
  rw [hproj] at hle; exact not_lt_of_ge hle hlt

end IsDegreeReducingSpace

/-! ### 5. Sauer--de Boor uniqueness and monotone degree-reducing Newton bases -/

/-- **Escalier interpolation theorem.** For any monomial order `m` and finite point set `Ξ`, the
escalier submodule `escalierSubmodule m Ξ` is a multivariate interpolation space for `Ξ`. -/
theorem isInterpolationSpace_escalierSubmodule (m : MonomialOrder σ) (Ξ : Finset (σ → K)) :
    IsInterpolationSpace Ξ (escalierSubmodule m Ξ) := by
  rw [isInterpolationSpace_def, escalierSubmodule_def]
  let I := vanishingIdeal K (Ξ : Set (σ → K))
  let e₁ := (m.isGroebnerBasis_self I).restrictSupportEquivQuotient
    fun _ _ hg ↦ m.isUnit_leadingCoeff.2 hg
  let e₂ := (quotientVanishingIdealAlgEquiv Ξ).toLinearEquiv
  have heq : (evalOnFinset Ξ).toLinearMap.comp
      (restrictSupport K (m.standardMonomials I)).subtype = (e₁.trans e₂).toLinearMap := by
    ext ⟨r, hr⟩ ξ; dsimp only [e₁, e₂]
    rw [LinearMap.comp_apply, Submodule.coe_subtype, AlgHom.toLinearMap_apply,
      LinearEquiv.coe_toLinearMap, LinearEquiv.trans_apply,
      MonomialOrder.IsGroebnerBasis.restrictSupportEquivQuotient_apply,
      AlgEquiv.toLinearEquiv_apply, quotientVanishingIdealAlgEquiv_mk]
  rw [heq]; exact (e₁.trans e₂).bijective

/-- The Lagrange projector onto `escalierSubmodule m Ξ` coincides with
`m.normalForm (vanishingIdeal K ↑Ξ)`. -/
@[simp] theorem lagrangeProjector_escalierSubmodule_eq_normalForm (m : MonomialOrder σ)
    (Ξ : Finset (σ → K)) :
    (isInterpolationSpace_escalierSubmodule m Ξ).lagrangeProjector =
      m.normalForm (vanishingIdeal K (Ξ : Set (σ → K))) :=
  LinearMap.ext fun q ↦ (isInterpolationSpace_escalierSubmodule m Ξ).lagrangeProjector_eq_iff.2
    ⟨m.normalForm_mem_restrictSupport _ q, m.sub_normalForm_mem _ q⟩

/-- `escalierSubmodule m Ξ` is an `m`-degree-reducing interpolation space for `Ξ`. -/
theorem isDegreeReducingSpace_escalierSubmodule (m : MonomialOrder σ) (Ξ : Finset (σ → K)) :
    IsDegreeReducingSpace m Ξ (escalierSubmodule m Ξ) :=
  ⟨isInterpolationSpace_escalierSubmodule m Ξ, fun q ↦ by
    rw [lagrangeProjector_escalierSubmodule_eq_normalForm]; exact m.withBotDegree_normalForm_le _ q⟩

/-- **Sauer--de Boor uniqueness theorem (exponent set form).** If `M : Set (σ →₀ ℕ)` is any set of
exponents whose monomials span an `m`-degree-reducing interpolation space for `Ξ`, then
`M = m.standardMonomials (vanishingIdeal K ↑Ξ)`. -/
theorem eq_standardMonomials_of_isDegreeReducingSpace_span_monomial {m : MonomialOrder σ}
    {Ξ : Finset (σ → K)} {M : Set (σ →₀ ℕ)}
    (hM : IsDegreeReducingSpace m Ξ (Submodule.span K ((fun α ↦ monomial α (1 : K)) '' M))) :
    M = m.standardMonomials (vanishingIdeal K (Ξ : Set (σ → K))) := by
  classical
  let P := Submodule.span K ((fun α ↦ monomial α (1 : K)) '' M)
  have hsub : M ⊆ m.standardMonomials (vanishingIdeal K (Ξ : Set (σ → K))) := fun α hα ↦ by
    have hdeg : m.degree (monomial α (1 : K)) = α := by simp [m.degree_monomial]
    exact hdeg ▸ hM.degree_mem_standardMonomials (Submodule.subset_span ⟨α, hα, rfl⟩) (by simp)
  have hle : P ≤ escalierSubmodule m Ξ := by
    rw [escalierSubmodule_eq_span_monomial]; exact Submodule.span_mono (Set.image_mono hsub)
  have : Module.Finite K (escalierSubmodule m Ξ) :=
    (isInterpolationSpace_escalierSubmodule m Ξ).moduleFinite
  have hfin : Module.finrank K P = Module.finrank K (escalierSubmodule m Ξ) := by
    rw [hM.isInterpolationSpace.finrank_eq_card,
      (isInterpolationSpace_escalierSubmodule m Ξ).finrank_eq_card]
  have hPeq : restrictSupport K M =
      restrictSupport K (m.standardMonomials (vanishingIdeal K (Ξ : Set (σ → K)))) := by
    rw [restrictSupport_eq_span, ← escalierSubmodule_def]
    exact Submodule.eq_of_le_of_finrank_eq hle hfin
  ext α; simpa [monomial_mem_restrictSupport, one_ne_zero] using
    SetLike.ext_iff.1 hPeq (monomial α (1 : K))

/-- **Sauer--de Boor uniqueness theorem (submodule form).** Any monomial-spanned `m`-degree-reducing
interpolation space for `Ξ` equals `escalierSubmodule m Ξ`. -/
theorem span_monomial_eq_escalierSubmodule_of_isDegreeReducingSpace {m : MonomialOrder σ}
    {Ξ : Finset (σ → K)} {M : Set (σ →₀ ℕ)}
    (hM : IsDegreeReducingSpace m Ξ (Submodule.span K ((fun α ↦ monomial α (1 : K)) '' M))) :
    Submodule.span K ((fun α ↦ monomial α (1 : K)) '' M) = escalierSubmodule m Ξ := by
  rw [eq_standardMonomials_of_isDegreeReducingSpace_span_monomial hM,
    ← escalierSubmodule_eq_span_monomial]

section DegreeReducingNewtonBasis

/-- An `ι`-indexed family `q : ι → MvPolynomial σ K` with enumeration `ξ : ι ≃ Ξ` is an
**`m`-monotone degree-reducing interpolation Newton basis** for `Ξ` when `q` spans an
`m`-degree-reducing interpolation space for `Ξ`, is upper unitriangular on `ξ`, and is strictly
increasing in `m.withBotDegree`. -/
def IsDegreeReducingNewtonBasis (m : MonomialOrder σ) (Ξ : Finset (σ → K))
    {ι : Type*} [LinearOrder ι] (q : ι → MvPolynomial σ K) (ξ : ι ≃ Ξ) : Prop :=
  IsDegreeReducingSpace m Ξ (Submodule.span K (Set.range q)) ∧
    IsNewtonBasis Ξ (Submodule.span K (Set.range q)) q ξ ∧
    StrictMono (fun i ↦ m.toWithBotSyn (m.withBotDegree (q i)))

theorem isDegreeReducingNewtonBasis_def (m : MonomialOrder σ) (Ξ : Finset (σ → K))
    {ι : Type*} [LinearOrder ι] (q : ι → MvPolynomial σ K) (ξ : ι ≃ Ξ) :
    IsDegreeReducingNewtonBasis m Ξ q ξ ↔
      IsDegreeReducingSpace m Ξ (Submodule.span K (Set.range q)) ∧
        IsNewtonBasis Ξ (Submodule.span K (Set.range q)) q ξ ∧
        StrictMono (fun i ↦ m.toWithBotSyn (m.withBotDegree (q i))) := Iff.rfl

theorem isDegreeReducingNewtonBasis_iff {m : MonomialOrder σ} {Ξ : Finset (σ → K)}
    {ι : Type*} [LinearOrder ι] {q : ι → MvPolynomial σ K} {ξ : ι ≃ Ξ} :
    IsDegreeReducingNewtonBasis m Ξ q ξ ↔
      IsDegreeReducingSpace m Ξ (Submodule.span K (Set.range q)) ∧
        (∀ i j, i ≤ j → aeval (ξ i).val (q j) = if i = j then 1 else 0) ∧
        StrictMono (fun i ↦ m.toWithBotSyn (m.withBotDegree (q i))) := by
  simp [isDegreeReducingNewtonBasis_def, isNewtonBasis_def]

namespace IsDegreeReducingNewtonBasis
variable {m : MonomialOrder σ} {Ξ : Finset (σ → K)} {ι : Type*} [LinearOrder ι]
  {q : ι → MvPolynomial σ K} {ξ : ι ≃ Ξ}

theorem isDegreeReducingSpace (h : IsDegreeReducingNewtonBasis m Ξ q ξ) :
    IsDegreeReducingSpace m Ξ (Submodule.span K (Set.range q)) := h.1

theorem isNewtonBasis (h : IsDegreeReducingNewtonBasis m Ξ q ξ) :
    IsNewtonBasis Ξ (Submodule.span K (Set.range q)) q ξ := h.2.1

theorem strictMono_withBotDegree (h : IsDegreeReducingNewtonBasis m Ξ q ξ) :
    StrictMono (fun i ↦ m.toWithBotSyn (m.withBotDegree (q i))) := h.2.2

theorem ne_zero (h : IsDegreeReducingNewtonBasis m Ξ q ξ) (i : ι) : q i ≠ 0 := fun h0 ↦ by
  have h1 := h.isNewtonBasis.aeval_self i; rw [h0, map_zero] at h1; exact zero_ne_one h1

theorem strictMono_degree (h : IsDegreeReducingNewtonBasis m Ξ q ξ) :
    StrictMono (fun i ↦ m.toSyn (m.degree (q i))) := fun i j hij ↦ by
  have hlt : m.toWithBotSyn (m.withBotDegree (q i)) < m.toWithBotSyn (m.withBotDegree (q j)) :=
    h.strictMono_withBotDegree hij
  rwa [(m.withBotDegree_eq_coe_degree_iff (q i)).2 (h.ne_zero i),
    (m.withBotDegree_eq_coe_degree_iff (q j)).2 (h.ne_zero j),
    m.toWithBotSyn_apply_coe, m.toWithBotSyn_apply_coe, WithBot.coe_lt_coe] at hlt

/-- **Escalier-supported `m`-monotone Newton basis criterion.** Any `m`-monotone upper unitriangular
family `q` contained in `escalierSubmodule m Ξ` spans `escalierSubmodule m Ξ` and forms an
`m`-monotone degree-reducing Newton basis. -/
theorem of_escalierSubmodule (hq : ∀ i, q i ∈ escalierSubmodule m Ξ)
    (htri : ∀ i j, i ≤ j → aeval (ξ i).val (q j) = if i = j then 1 else 0)
    (hmono : StrictMono (fun i ↦ m.toWithBotSyn (m.withBotDegree (q i)))) :
    IsDegreeReducingNewtonBasis m Ξ q ξ := by
  have hN : IsNewtonBasis Ξ (escalierSubmodule m Ξ) q ξ :=
    IsNewtonBasis.of_isInterpolationSpace (isInterpolationSpace_escalierSubmodule m Ξ) hq htri
  exact ⟨hN.span_eq ▸ isDegreeReducingSpace_escalierSubmodule m Ξ,
    (isNewtonBasis_def _ _ _ _).2 ⟨rfl, htri⟩, hmono⟩

/-- Any `m`-monotone degree-reducing Newton basis whose members lie in `escalierSubmodule m Ξ` spans
`escalierSubmodule m Ξ`. -/
theorem span_eq_escalierSubmodule (h : IsDegreeReducingNewtonBasis m Ξ q ξ)
    (hq : ∀ i, q i ∈ escalierSubmodule m Ξ) :
    Submodule.span K (Set.range q) = escalierSubmodule m Ξ :=
  (IsNewtonBasis.of_isInterpolationSpace (isInterpolationSpace_escalierSubmodule m Ξ)
    hq h.isNewtonBasis.2).span_eq

/-- For any `m`-monotone degree-reducing Newton basis `q` on `Ξ`, the leading exponents
`m.degree (q i)` enumerate `m.standardMonomials (vanishingIdeal K ↑Ξ)` bijectively. -/
theorem range_degree_eq_standardMonomials (h : IsDegreeReducingNewtonBasis m Ξ q ξ) :
    Set.range (fun i ↦ m.degree (q i)) =
      m.standardMonomials (vanishingIdeal K (Ξ : Set (σ → K))) := by
  classical
  let _ : Fintype ι := Fintype.ofEquiv Ξ ξ.symm
  have hmem : ∀ i, m.degree (q i) ∈ m.standardMonomialsFinset Ξ := fun i ↦
    m.mem_standardMonomialsFinset.2 <| h.isDegreeReducingSpace.degree_mem_standardMonomials
      (h.isNewtonBasis.mem_submodule i) (h.ne_zero i)
  have hinj : Function.Injective (fun i ↦ m.degree (q i)) := fun _ _ hij ↦
    h.strictMono_degree.injective (congrArg m.toSyn hij)
  let img : Finset (σ →₀ ℕ) := Finset.univ.image (fun i ↦ m.degree (q i))
  have hsub : img ⊆ m.standardMonomialsFinset Ξ := fun α hα ↦ by
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hα; exact hmem i
  have hcard : img.card = (m.standardMonomialsFinset Ξ).card := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, m.card_standardMonomialsFinset,
      ← Fintype.card_coe, Fintype.card_congr ξ]
  have heq : (img : Set (σ →₀ ℕ)) = (m.standardMonomialsFinset Ξ : Set (σ →₀ ℕ)) :=
    congrArg (SetLike.coe : Finset (σ →₀ ℕ) → Set (σ →₀ ℕ))
      (Finset.eq_of_subset_of_card_le hsub hcard.ge)
  simpa [img, m.coe_standardMonomialsFinset] using heq

end IsDegreeReducingNewtonBasis
end DegreeReducingNewtonBasis
end DegreeReducingSpace

/-! ### 6. Concrete sharpness witnesses over `ℚ` -/

section Witnesses

private noncomputable def singletonOneEquiv : Fin 1 ≃ ({![(1 : ℚ)]} : Finset (Fin 1 → ℚ)) :=
  Equiv.ofBijective ![⟨![(1 : ℚ)], by simp⟩]
    ⟨fun i j _ ↦ Subsingleton.elim i j, by
      rintro ⟨x, hx⟩; rw [Finset.mem_singleton] at hx; subst hx; exact ⟨0, rfl⟩⟩

/-- **Sharpness of degree reduction.** On `Ξ = {![1]}` in `ℚ¹`, `span_ℚ {X 0}` is an interpolation
space for `Ξ`, yet fails `IsDegreeReducingSpace` under every monomial order `m` (`L_P 1 = X 0 ≻ 1`).
-/
theorem isInterpolationSpace_and_not_isDegreeReducingSpace_witness (m : MonomialOrder (Fin 1)) :
    IsInterpolationSpace ({![(1 : ℚ)]} : Finset (Fin 1 → ℚ))
      (Submodule.span ℚ ({X 0} : Set (MvPolynomial (Fin 1) ℚ))) ∧
    ¬ IsDegreeReducingSpace m ({![(1 : ℚ)]} : Finset (Fin 1 → ℚ))
      (Submodule.span ℚ ({X 0} : Set (MvPolynomial (Fin 1) ℚ))) := by
  classical
  let Ξ : Finset (Fin 1 → ℚ) := {![(1 : ℚ)]}
  let P : Submodule ℚ (MvPolynomial (Fin 1) ℚ) := Submodule.span ℚ {X 0}
  have hN : IsNewtonBasis Ξ P (![X 0] : Fin 1 → MvPolynomial (Fin 1) ℚ) singletonOneEquiv := by
    refine ⟨?_, ?_⟩
    · congr 1; ext p; simp only [Set.mem_range, Set.mem_singleton_iff]
      exact ⟨by rintro ⟨i, rfl⟩; fin_cases i; rfl, fun hp ↦ hp ▸ ⟨0, rfl⟩⟩
    · intro i j _; fin_cases i; fin_cases j
      change aeval (![(1 : ℚ)]) (X (0 : Fin 1)) = if (0 : Fin 1) = 0 then 1 else 0; simp
  refine ⟨hN.isInterpolationSpace, fun hdeg ↦ ?_⟩
  have hproj : hdeg.isInterpolationSpace.lagrangeProjector 1 = X 0 :=
    (IsInterpolationSpace.lagrangeProjector_eq_iff _).2
      ⟨Submodule.subset_span (Set.mem_singleton _), mem_vanishingIdeal_iff.2 fun x hx ↦ by
        rw [Finset.mem_coe, Finset.mem_singleton] at hx; subst hx; simp⟩
  have hle := hdeg.withBotDegree_lagrangeProjector_le 1
  have hdegX0 : m.withBotDegree (X (0 : Fin 1) : MvPolynomial (Fin 1) ℚ) =
      (Finsupp.single (0 : Fin 1) 1 : Fin 1 →₀ ℕ) := by
    change m.withBotDegree (monomial (Finsupp.single (0 : Fin 1) 1) (1 : ℚ)) = _
    simp [m.withBotDegree_monomial]
  have hdeg1 : m.withBotDegree (1 : MvPolynomial (Fin 1) ℚ) = ((0 : Fin 1 →₀ ℕ) : WithBot _) := by
    simp
  rw [hproj, hdegX0, hdeg1, m.toWithBotSyn_apply_coe, m.toWithBotSyn_apply_coe,
    WithBot.coe_le_coe] at hle
  refine not_lt_of_ge hle (m.toSyn_strictMono (lt_of_le_of_ne (fun _ ↦ Nat.zero_le _) fun h ↦ ?_))
  have hval := congr_arg (fun f : Fin 1 →₀ ℕ ↦ f 0) h; simp at hval

private noncomputable def twoAxisPointsEquiv :
    Fin 2 ≃ ({![(0 : ℚ), 0], ![1, 0]} : Finset (Fin 2 → ℚ)) :=
  Equiv.ofBijective ![⟨![0, 0], by simp⟩, ⟨![1, 0], by simp⟩]
    ⟨by
      intro i j hij; have hval := congr_arg Subtype.val hij
      fin_cases i <;> fin_cases j <;> simp_all,
     by
      rintro ⟨x, hx⟩; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩⟩

private lemma eval_monomial_fin_two (x : Fin 2 → ℚ) (α : Fin 2 →₀ ℕ) :
    eval x (monomial α (1 : ℚ)) = x 0 ^ α 0 * x 1 ^ α 1 := by
  rw [eval_monomial, one_mul,
    Finsupp.prod_of_support_subset α (Finset.subset_univ _) _ (fun i _ ↦ pow_zero (x i)),
    Fin.prod_univ_two]

private lemma coeff_X_zero_add_X_one (i : Fin 2) :
    (X 0 + X 1 : MvPolynomial (Fin 2) ℚ).coeff (Finsupp.single i 1) = 1 := by
  have hne : (Finsupp.single (0 : Fin 2) 1 : Fin 2 →₀ ℕ) ≠ Finsupp.single 1 1 := fun h ↦ by
    have h0 := congr_arg (fun f : Fin 2 →₀ ℕ ↦ f 0) h; simp at h0
  change (monomial (Finsupp.single (0 : Fin 2) 1) (1 : ℚ) +
    monomial (Finsupp.single 1 1) 1).coeff (Finsupp.single i 1) = 1
  fin_cases i <;> simp [coeff_monomial, hne, hne.symm]

private lemma lex_degree_X_zero_add_X_one :
    MonomialOrder.lex.degree ((X 0 + X 1 : MvPolynomial (Fin 2) ℚ)) = Finsupp.single 0 1 := by
  classical
  have hlt : Finsupp.single (1 : Fin 2) 1 ≺[MonomialOrder.lex] Finsupp.single 0 1 :=
    MonomialOrder.lex_lt_iff.2 (Finsupp.Lex.lt_iff.2
      ⟨0, fun j hj ↦ absurd hj (Fin.not_lt_zero j), by simp⟩)
  refine MonomialOrder.lex.toSyn.injective (le_antisymm
    (MonomialOrder.lex.degree_le_iff.2 fun c hc ↦ ?_)
    (MonomialOrder.lex.le_degree (mem_support_iff.2 (by rw [coeff_X_zero_add_X_one 0]; norm_num))))
  rcases Finset.mem_union.1 (support_add hc) with hc0 | hc1
  · change c ∈ (monomial (Finsupp.single (0 : Fin 2) 1) (1 : ℚ)).support at hc0
    rw [Finset.mem_singleton.1 (support_monomial_subset hc0)]
  · change c ∈ (monomial (Finsupp.single (1 : Fin 2) 1) (1 : ℚ)).support at hc1
    rw [Finset.mem_singleton.1 (support_monomial_subset hc1)]; exact hlt.le

/-- **Sharpness of the monomial-span assumption.** On `Ξ = {![0, 0], ![1, 0]}` in `ℚ²` under
`MonomialOrder.lex` (`X 1 ≺ X 0`), the non-monomial subspace `span_ℚ {1, X 0 + X 1}` satisfies
`IsDegreeReducingSpace MonomialOrder.lex Ξ`, yet differs from
`escalierSubmodule MonomialOrder.lex Ξ`. -/
theorem isDegreeReducingSpace_witness_nonmonomial :
    IsDegreeReducingSpace MonomialOrder.lex ({![(0 : ℚ), 0], ![1, 0]} : Finset (Fin 2 → ℚ))
      (Submodule.span ℚ ({1, X 0 + X 1} : Set (MvPolynomial (Fin 2) ℚ))) ∧
    Submodule.span ℚ ({1, X 0 + X 1} : Set (MvPolynomial (Fin 2) ℚ)) ≠
      escalierSubmodule MonomialOrder.lex ({![(0 : ℚ), 0], ![1, 0]} : Finset (Fin 2 → ℚ)) := by
  classical
  let Ξ : Finset (Fin 2 → ℚ) := {![(0 : ℚ), 0], ![1, 0]}
  let P : Submodule ℚ (MvPolynomial (Fin 2) ℚ) := Submodule.span ℚ {1, X 0 + X 1}
  have hN : IsNewtonBasis Ξ P (![1, X 0 + X 1] : Fin 2 → MvPolynomial (Fin 2) ℚ)
      twoAxisPointsEquiv := by
    refine ⟨?_, ?_⟩
    · congr 1; ext p; simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
      refine ⟨by rintro ⟨i, rfl⟩; fin_cases i <;> simp, ?_⟩
      rintro (rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
    · intro i j hij
      have hcoe : (twoAxisPointsEquiv i : Fin 2 → ℚ) =
          (![![(0 : ℚ), 0], ![1, 0]] : Fin 2 → Fin 2 → ℚ) i := by fin_cases i <;> rfl
      rw [hcoe]; fin_cases i <;> fin_cases j <;> simp_all
  have hP : IsInterpolationSpace Ξ P := hN.isInterpolationSpace
  refine ⟨isDegreeReducingSpace_iff_forall_monomial.2 ⟨hP, fun α ↦ ?_⟩, fun heq ↦ ?_⟩
  · by_cases hα1 : α 1 ≠ 0
    · have hv : monomial α (1 : ℚ) ∈ vanishingIdeal ℚ (Ξ : Set (Fin 2 → ℚ)) :=
        mem_vanishingIdeal_iff.2 fun x hx ↦ by
          simp only [Ξ, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> simp [eval_monomial_fin_two, zero_pow hα1]
      rw [hP.lagrangeProjector_eq_zero_iff.2 hv]; simp
    · push Not at hα1; by_cases hα0 : α 0 = 0
      · have hα_zero : α = 0 := by ext i; fin_cases i <;> simpa using ‹_›
        subst hα_zero
        rw [hP.lagrangeProjector_of_mem (by simpa using Submodule.subset_span (Set.mem_insert 1 _))]
      · have hproj : hP.lagrangeProjector (monomial α (1 : ℚ)) = X 0 + X 1 :=
          (IsInterpolationSpace.lagrangeProjector_eq_iff hP).2
            ⟨Submodule.subset_span (by simp), mem_vanishingIdeal_iff.2 fun x hx ↦ by
              simp only [Ξ, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl <;> simp [eval_monomial_fin_two, hα1, zero_pow hα0]⟩
        have hne : (X 0 + X 1 : MvPolynomial (Fin 2) ℚ) ≠ 0 := fun h0 ↦
          one_ne_zero (coeff_X_zero_add_X_one 0 ▸
            congr_arg (fun p : MvPolynomial (Fin 2) ℚ ↦ p.coeff (Finsupp.single 0 1)) h0)
        have hdegm : MonomialOrder.lex.withBotDegree (monomial α (1 : ℚ)) = α := by
          simp [MonomialOrder.lex.withBotDegree_monomial]
        rw [hproj, (MonomialOrder.lex.withBotDegree_eq_coe_degree_iff _).2 hne, hdegm,
          MonomialOrder.toWithBotSyn_apply_coe, MonomialOrder.toWithBotSyn_apply_coe,
          WithBot.coe_le_coe, lex_degree_X_zero_add_X_one]
        refine MonomialOrder.lex.toSyn_monotone fun i ↦ ?_
        fin_cases i
        · simp [Nat.one_le_iff_ne_zero.2 hα0]
        · simp
  · have hmemP : (X 0 + X 1 : MvPolynomial (Fin 2) ℚ) ∈
        Submodule.span ℚ ({1, X 0 + X 1} : Set (MvPolynomial (Fin 2) ℚ)) :=
      Submodule.subset_span (by simp)
    rw [heq, mem_escalierSubmodule_iff] at hmemP
    have he1_supp : Finsupp.single 1 1 ∈ (X 0 + X 1 : MvPolynomial (Fin 2) ℚ).support :=
      mem_support_iff.2 (by rw [coeff_X_zero_add_X_one 1]; exact one_ne_zero)
    have hX1_mem : (X 1 : MvPolynomial (Fin 2) ℚ) ∈ vanishingIdeal ℚ (Ξ : Set (Fin 2 → ℚ)) :=
      mem_vanishingIdeal_iff.2 fun x hx ↦ by
        simp only [Ξ, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> simp
    exact (MonomialOrder.mem_standardMonomials_iff.1 (hmemP he1_supp)) (X 1) hX1_mem (X_ne_zero 1)
      MonomialOrder.lex.degree_X.le

end Witnesses
end MvPolynomial
