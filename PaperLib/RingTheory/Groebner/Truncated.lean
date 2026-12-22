module

public import Mathlib.Data.Finsupp.MonomialOrder.DegLex
public import Mathlib.RingTheory.Nullstellensatz
public import TauCeti.RingTheory.MvPolynomial.Groebner.Reduced
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Variables
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import TauCeti.RingTheory.MvPolynomial.Groebner.Buchberger

/-!
# Coprime Leading Monomials, Finite-Domain Ideals, and Truncated Gröbner Bases

This module establishes three foundational results for multivariate polynomial ideals under
standard Lean axioms:

1. Buchberger's first (coprime leading monomials) criterion and monotonicity of zero remainders for
   `MonomialOrder.IsRemainder`, together with preservation of Gröbner bases and reduced monic
   Gröbner bases under unions on disjoint variable sets.
2. The finite-domain Strong and Weak Nullstellensatz over an arbitrary field `K`: any ideal
   containing a split squarefree univariate domain polynomial `∏ a ∈ D i, (X i - C a)` in every
   variable equals the vanishing ideal of its zero locus over `K` and is radical, and every finite
   subset of `σ → K` equals the zero locus of its vanishing ideal.
3. Degree-truncated Gröbner bases `{g ∈ G | g.totalDegree ≤ d}` in the graded lexicographic order
   `MonomialOrder.degLex`, showing that degree-bounded division and ideal membership depend only on
   basis elements of total degree at most `d`, together with intrinsic characterizations and
   uniqueness of `d`-truncated reduced `degLex` Gröbner bases.

## Main definitions

* `PaperLib.MonomialOrder.domainPoly`: the univariate domain polynomial
  `∏ a ∈ D, (MvPolynomial.X i - MvPolynomial.C a)`.
* `PaperLib.MonomialOrder.lagrangeIndicator`: the multivariate Lagrange indicator polynomial for a
  point of a finite Cartesian box `∏ i, D i`.
* `PaperLib.MonomialOrder.truncatedBasis`: the degree-`d` truncation `{g ∈ G | g.totalDegree ≤ d}`
  of a set of multivariate polynomials.
* `PaperLib.MonomialOrder.IsTruncatedGroebnerBasis`: predicate stating that `G'` is the degree-`d`
  truncation of some Gröbner basis of `I`.
* `PaperLib.MonomialOrder.IsTruncatedReducedGroebnerBasis`: predicate stating that `G'` is the
  degree-`d` truncation of a reduced monic Gröbner basis of `I`.

## Main results

* `PaperLib.MonomialOrder.isRemainder_zero_mono`: zero remainders persist upon enlarging the
  divisor set.
* `PaperLib.MonomialOrder.isRemainder_zero_of_finset_sum`: constructing a zero remainder from an
  explicit degree-bounded finite linear combination.
* `PaperLib.MonomialOrder.sup_eq_add_iff_disjoint_support`: equivalence between coprime exponent
  supports and `α ⊔ β = α + β`.
* `PaperLib.MonomialOrder.isRemainder_sPolynomial_zero_of_disjoint` and
  `PaperLib.MonomialOrder.isRemainder_sPolynomial_zero_of_sup_eq_add`: Buchberger's first
  criterion for polynomials with coprime leading monomials.
* `PaperLib.MonomialOrder.isGroebnerBasis_union_of_disjoint` and
  `PaperLib.MonomialOrder.isReducedGroebnerBasis_union_of_disjoint_vars`: unions of Gröbner bases
  and reduced monic Gröbner bases on disjoint variable supports.
* `PaperLib.MonomialOrder.vanishingIdeal_zeroLocus_eq_of_domainPoly_mem`: finite-domain Strong
  Nullstellensatz over an arbitrary field `K`.
* `PaperLib.MonomialOrder.one_mem_iff_zeroLocus_eq_empty_of_domainPoly_mem`: finite-domain Weak
  Nullstellensatz over an arbitrary field `K`.
* `PaperLib.MonomialOrder.isRadical_of_domainPoly_mem`: radicality of ideals containing finite
  domain polynomials in every variable.
* `PaperLib.MonomialOrder.zeroLocus_vanishingIdeal_eq_of_finite`: every finite point set in
  `σ → K` equals the zero locus of its vanishing ideal.
* `PaperLib.MonomialOrder.finsupp_degree_eq_sum`,
  `PaperLib.MonomialOrder.degree_le_of_degLex_le`, and
  `PaperLib.MonomialOrder.totalDegree_eq_degree_degLex_degree`: total exponent degree equals the
  coordinate sum, is monotone along `MonomialOrder.degLex`, and on `MonomialOrder.degLex.degree f`
  equals `f.totalDegree`.
* `PaperLib.MonomialOrder.isRemainder_truncatedBasis_iff`: under `MonomialOrder.degLex`, dividing a
  polynomial of total degree at most `d` by `B` coincides with dividing by `truncatedBasis B d`.
* `PaperLib.MonomialOrder.mem_iff_isRemainder_truncatedBasis_zero`: ideal membership for
  polynomials of total degree at most `d` is decided by zero remainder modulo `truncatedBasis G d`.
* `PaperLib.MonomialOrder.isTruncatedGroebnerBasis_degLex_iff` and
  `PaperLib.MonomialOrder.isTruncatedReducedGroebnerBasis_degLex_iff`: intrinsic characterizations
  of `d`-truncated and `d`-truncated reduced `degLex` Gröbner bases.
* `PaperLib.MonomialOrder.IsTruncatedReducedGroebnerBasis.eq`: uniqueness of the `d`-truncated
  reduced monic Gröbner basis of an ideal.

## References

* D. A. Cox, J. Little, D. O'Shea, *Ideals, Varieties, and Algorithms*, 4th ed., Undergraduate
  Texts in Mathematics, Springer, 2015, ISBN 978-3-319-16720-6, Chapter 2 (§§6–9) and Chapter 4
  (§2).
* W. W. Adams, P. Loustaunau, *An Introduction to Gröbner Bases*, Graduate Studies in Mathematics
  3, American Mathematical Society, 1994, ISBN 978-0-8218-3804-4.
* Arpitha P. Bharathi, Monaldo Mastrolilli, *Ideal Membership Problem for Boolean Minority and
  Dual Discriminator*, arXiv:2410.22102 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.MonomialOrder

open MvPolynomial
open scoped _root_.MonomialOrder

section CoprimeAndRemainder

variable {σ R : Type*} [CommRing R] {m : _root_.MonomialOrder σ}

/-- Zero remainders are monotone in the divisor set: if `0` is a remainder of `f` on division by
`H` and `H ⊆ G`, then `0` is also a remainder of `f` on division by `G`. -/
theorem isRemainder_zero_mono {f : MvPolynomial σ R} {H G : Set (MvPolynomial σ R)}
    (hHG : H ⊆ G) (hf : m.IsRemainder f H 0) :
    m.IsRemainder f G 0 := by
  classical
  obtain ⟨q, hfq, hdeg⟩ := hf.exists_linearCombination
  let incl : H → G := Set.inclusion hHG
  have hinj : Function.Injective incl := Set.inclusion_injective hHG
  refine _root_.MonomialOrder.isRemainder_iff.2
    ⟨⟨q.mapDomain incl, ?_, ?_⟩, fun c hc ↦ by simp at hc⟩
  · rw [Finsupp.linearCombination_mapDomain, hfq]
    rfl
  · intro b
    by_cases hb : ∃ a : H, incl a = b
    · rcases hb with ⟨a, rfl⟩
      rw [Finsupp.mapDomain_apply_of_injective hinj]
      exact hdeg a
    · push Not at hb
      have hqb : (q.mapDomain incl) b = 0 :=
        Finsupp.mapDomain_of_notMem_range q b (by rintro ⟨a, ha⟩; exact hb a ha)
      simp [hqb]

/-- Constructing a zero remainder from an explicit finite linear combination
`f = ∑ i ∈ s, q i * b i` in which each `b i ∈ G` and each summand satisfies the monomial-order
degree bound `deg(b i) + deg(q i) ≤ deg(f)`. -/
theorem isRemainder_zero_of_finset_sum {ι : Type*} {s : Finset ι} {f : MvPolynomial σ R}
    {G : Set (MvPolynomial σ R)} (q b : ι → MvPolynomial σ R)
    (hbG : ∀ i ∈ s, b i ∈ G)
    (hf : f = ∑ i ∈ s, q i * b i)
    (hdeg : ∀ i ∈ s, q i ≠ 0 → b i ≠ 0 →
      m.toSyn (m.degree (b i)) + m.toSyn (m.degree (q i)) ≤ m.toSyn (m.degree f)) :
    m.IsRemainder f G 0 := by
  classical
  rcases eq_or_ne f 0 with rfl | hf0
  · exact _root_.MonomialOrder.isRemainder_zero_left_iff.2 rfl
  let g : G →₀ MvPolynomial σ R :=
    ∑ i ∈ s, if hi : b i ∈ G then Finsupp.single ⟨b i, hi⟩ (q i) else 0
  refine _root_.MonomialOrder.isRemainder_iff.2 ⟨⟨g, ?_, ?_⟩, fun c hc ↦ by simp at hc⟩
  · rw [add_zero, map_sum, hf]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [dite_eq_left (hbG i hi), Finsupp.linearCombination_single, smul_eq_mul]
  · intro x
    rcases eq_or_ne (g x) 0 with hgx | hgx
    · simp [hgx]
    rcases eq_or_ne (x : MvPolynomial σ R) 0 with hx0 | hx0
    · simp [hx0]
    rw [_root_.MonomialOrder.toWithBotSyn_withBotDegree_add_le_iff hx0 hgx hf0]
    have hsum : g x = ∑ i ∈ s, if (x : MvPolynomial σ R) = b i then q i else 0 := by
      have happ : ∀ (t : Finset ι) (F : ι → G →₀ MvPolynomial σ R),
          (∑ i ∈ t, F i) x = ∑ i ∈ t, F i x := fun t F ↦ by
        induction t using Finset.induction with
        | empty => simp
        | @insert j u hju ih =>
          rw [Finset.sum_insert hju, add_apply, ih, Finset.sum_insert hju]
      change (∑ i ∈ s, if hi : b i ∈ G then Finsupp.single ⟨b i, hi⟩ (q i) else 0) x = _
      rw [happ]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [dite_eq_left (hbG i hi), Finsupp.single_apply]
      by_cases hxb : x = (⟨b i, hbG i hi⟩ : G)
      · simp [hxb]
      · have hval : (x : MvPolynomial σ R) ≠ b i := fun h ↦ hxb (Subtype.ext h)
        simp [hxb, hval]
    have hcoeff : (∑ i ∈ s, (if (x : MvPolynomial σ R) = b i then q i else 0).coeff
        (m.degree (g x))) ≠ 0 := by
      rw [← coeff_sum, ← hsum]
      exact m.coeff_degree_ne_zero_iff.2 hgx
    obtain ⟨i, hi, hci⟩ := Finset.exists_ne_zero_of_sum_ne_zero hcoeff
    by_cases hxb : (x : MvPolynomial σ R) = b i
    · rw [ite_eq_left hxb] at hci
      have hqi : q i ≠ 0 := fun h ↦ hci (by simp [h])
      have hbi : b i ≠ 0 := hxb ▸ hx0
      have hle : m.toSyn (m.degree (g x)) ≤ m.toSyn (m.degree (q i)) :=
        m.le_degree (mem_support_iff.2 hci)
      rw [hxb]
      exact (add_le_add (le_refl (m.toSyn (m.degree (b i)))) hle).trans (hdeg i hi hqi hbi)
    · rw [ite_eq_right hxb] at hci
      simp at hci

/-- Equivalence between disjointness of exponent supports and the least-common-multiple condition
`α ⊔ β = α + β` for monomials. -/
theorem sup_eq_add_iff_disjoint_support {α β : σ →₀ ℕ} :
    α ⊔ β = α + β ↔ Disjoint α.support β.support := by
  classical
  constructor
  · intro h
    rw [Finset.disjoint_left]
    intro i hia hib
    have ha : 0 < α i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 hia)
    have hb : 0 < β i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 hib)
    have hi := DFunLike.congr_fun h i
    simp only [Finsupp.sup_apply, add_apply] at hi
    omega
  · intro h
    ext i
    simp only [Finsupp.sup_apply, add_apply]
    by_cases hi : i ∈ α.support
    · have hb : β i = 0 := Finsupp.notMem_support_iff.1 (Finset.disjoint_left.1 h hi)
      simp [hb]
    · have ha : α i = 0 := Finsupp.notMem_support_iff.1 hi
      simp [ha]

/-- **Buchberger's first criterion (coprime leading monomials).** Over an integral domain, if
`f, g ∈ G` have relatively prime leading monomials (`Disjoint (m.degree f).support
(m.degree g).support`), then `0` is a remainder of `m.sPolynomial f g` on division by `G`. -/
theorem isRemainder_sPolynomial_zero_of_disjoint [IsDomain R]
    {G : Set (MvPolynomial σ R)} {f g : MvPolynomial σ R}
    (hfG : f ∈ G) (hgG : g ∈ G)
    (hcop : Disjoint (m.degree f).support (m.degree g).support) :
    m.IsRemainder (m.sPolynomial f g) G 0 := by
  classical
  rcases eq_or_ne f 0 with rfl | hf0
  · simp [_root_.MonomialOrder.sPolynomial, _root_.MonomialOrder.isRemainder_zero_left_iff]
  rcases eq_or_ne g 0 with rfl | hg0
  · simp [_root_.MonomialOrder.sPolynomial, _root_.MonomialOrder.isRemainder_zero_left_iff]
  rcases eq_or_ne (m.sPolynomial f g) 0 with hS0 | _
  · rw [hS0]
    exact _root_.MonomialOrder.isRemainder_zero_left_iff.2 rfl
  have hsup : m.degree f ⊔ m.degree g = m.degree f + m.degree g :=
    sup_eq_add_iff_disjoint_support.2 hcop
  have hsub_f : m.degree f ⊔ m.degree g - m.degree f = m.degree g := by
    rw [hsup, add_tsub_cancel_left]
  have hsub_g : m.degree f ⊔ m.degree g - m.degree g = m.degree f := by
    rw [hsup, add_tsub_cancel_right]
  set rf : MvPolynomial σ R := f - m.leadingTerm f
  set rg : MvPolynomial σ R := g - m.leadingTerm g
  have hS_eq : m.sPolynomial f g = (-rg) * f + rf * g := by
    rw [_root_.MonomialOrder.sPolynomial_def, hsub_f, hsub_g]
    have hlt_f : m.leadingTerm f = monomial (m.degree f) (m.leadingCoeff f) := rfl
    have hlt_g : m.leadingTerm g = monomial (m.degree g) (m.leadingCoeff g) := rfl
    simp only [rf, rg, hlt_f, hlt_g]
    ring
  have hrf_lt : ∀ hr : rf ≠ 0, m.degree rf ≺[m] m.degree f := fun hr ↦
    m.degree_sub_lt hr (by simp [_root_.MonomialOrder.leadingTerm, m.degree_monomial_le])
      (by simp [_root_.MonomialOrder.leadingTerm, _root_.MonomialOrder.leadingCoeff])
  have hne_deg : ∀ (hrf : rf ≠ 0) (hrg : rg ≠ 0),
      m.degree ((-rg) * f) ≠ m.degree (rf * g) := by
    intro hrf hrg heq
    have hneg_rg : -rg ≠ 0 := neg_ne_zero.2 hrg
    rw [m.degree_mul hneg_rg hf0, m.degree_mul hrf hg0, m.degree_neg] at heq
    have h1 : m.degree f ≤ m.degree rf + m.degree g := by
      intro i
      have hi : m.degree rg i + m.degree f i = m.degree rf i + m.degree g i := by
        simpa using DFunLike.congr_fun heq i
      change m.degree f i ≤ m.degree rf i + m.degree g i
      omega
    have h2 : m.degree f ≤ m.degree rf := by
      intro i
      by_cases hi : i ∈ (m.degree f).support
      · have hgi : m.degree g i = 0 :=
          Finsupp.notMem_support_iff.1 (Finset.disjoint_left.1 hcop hi)
        have h1i := h1 i
        simp only [FunLike.coe_add, Pi.add_apply, hgi, add_zero] at h1i
        exact h1i
      · rw [Finsupp.notMem_support_iff.1 hi]
        exact Nat.zero_le _
    exact not_lt_of_ge (m.toSyn_monotone h2) (hrf_lt hrf)
  let q : Fin 2 → MvPolynomial σ R := ![-rg, rf]
  let b : Fin 2 → MvPolynomial σ R := ![f, g]
  refine isRemainder_zero_of_finset_sum (s := Finset.univ) q b
    (fun i _ ↦ by fin_cases i <;> assumption)
    (by simp [Fin.sum_univ_two, q, b, hS_eq]) ?_
  intro i _ hqi _
  fin_cases i
  · dsimp only [q, b] at hqi ⊢
    have hneg_rg : -rg ≠ 0 := by simpa using hqi
    have hrg : rg ≠ 0 := neg_ne_zero.1 hneg_rg
    have hlhs : m.toSyn (m.degree f) + m.toSyn (m.degree (-rg)) =
        m.toSyn (m.degree ((-rg) * f)) := by
      rw [m.degree_mul hneg_rg hf0, map_add, add_comm]
    change m.toSyn (m.degree f) + m.toSyn (m.degree (-rg)) ≤ _
    rw [hlhs]
    rcases eq_or_ne rf 0 with hrf | hrf
    · have hS1 : m.sPolynomial f g = (-rg) * f := by simp [hS_eq, hrf]
      rw [hS1]
    · have hne_syn : m.toSyn (m.degree ((-rg) * f)) ≠ m.toSyn (m.degree (rf * g)) :=
        m.toSyn.injective.ne (hne_deg hrf hrg)
      rw [hS_eq]
      rcases lt_or_gt_of_ne hne_syn with hlt | hgt
      · rw [add_comm ((-rg) * f), m.degree_add_of_lt hlt]
        exact hlt.le
      · rw [m.degree_add_of_lt hgt]
  · dsimp only [q, b] at hqi ⊢
    have hrf : rf ≠ 0 := by simpa using hqi
    have hlhs : m.toSyn (m.degree g) + m.toSyn (m.degree rf) =
        m.toSyn (m.degree (rf * g)) := by
      rw [m.degree_mul hrf hg0, map_add, add_comm]
    change m.toSyn (m.degree g) + m.toSyn (m.degree rf) ≤ _
    rw [hlhs]
    rcases eq_or_ne rg 0 with hrg | hrg
    · have hS2 : m.sPolynomial f g = rf * g := by simp [hS_eq, hrg]
      rw [hS2]
    · have hne_syn : m.toSyn (m.degree ((-rg) * f)) ≠ m.toSyn (m.degree (rf * g)) :=
        m.toSyn.injective.ne (hne_deg hrf hrg)
      rw [hS_eq]
      rcases lt_or_gt_of_ne hne_syn with hlt | hgt
      · rw [add_comm ((-rg) * f), m.degree_add_of_lt hlt]
      · rw [m.degree_add_of_lt hgt]
        exact hgt.le

/-- Variant of Buchberger's first criterion phrased via the least-common-multiple identity
`m.degree f ⊔ m.degree g = m.degree f + m.degree g`. -/
theorem isRemainder_sPolynomial_zero_of_sup_eq_add [IsDomain R]
    {G : Set (MvPolynomial σ R)} {f g : MvPolynomial σ R}
    (hfG : f ∈ G) (hgG : g ∈ G)
    (hcop : m.degree f ⊔ m.degree g = m.degree f + m.degree g) :
    m.IsRemainder (m.sPolynomial f g) G 0 :=
  isRemainder_sPolynomial_zero_of_disjoint hfG hgG (sup_eq_add_iff_disjoint_support.1 hcop)

/-- The union of two Gröbner bases over a field whose members have pairwise disjoint leading
monomial supports is a Gröbner basis of the sum ideal `I₁ ⊔ I₂`. -/
theorem isGroebnerBasis_union_of_disjoint {K : Type*} [Field K]
    {m : _root_.MonomialOrder σ} {G₁ G₂ : Set (MvPolynomial σ K)}
    {I₁ I₂ : Ideal (MvPolynomial σ K)}
    (hG₁ : m.IsGroebnerBasis G₁ I₁) (hG₂ : m.IsGroebnerBasis G₂ I₂)
    (hdisj : ∀ g₁ ∈ G₁, ∀ g₂ ∈ G₂, Disjoint (m.degree g₁).support (m.degree g₂).support) :
    m.IsGroebnerBasis (G₁ ∪ G₂) (I₁ ⊔ I₂) := by
  have hunit : ∀ g ∈ G₁ ∪ G₂, g ≠ 0 → IsUnit (m.leadingCoeff g) :=
    fun _ _ hg0 ↦ m.isUnit_leadingCoeff.2 hg0
  rw [_root_.MonomialOrder.isGroebnerBasis_iff_span_eq_and_isRemainder_sPolynomial_zero hunit]
  refine ⟨by rw [Ideal.span_union, ← hG₁.ideal_eq_span, ← hG₂.ideal_eq_span], ?_⟩
  intro g₁ hg₁ g₂ hg₂
  rcases hg₁ with hg₁ | hg₁ <;> rcases hg₂ with hg₂ | hg₂
  · exact isRemainder_zero_mono Set.subset_union_left (hG₁.isRemainder_sPolynomial_zero hg₁ hg₂)
  · exact isRemainder_sPolynomial_zero_of_disjoint
      (Set.mem_union_left _ hg₁) (Set.mem_union_right _ hg₂) (hdisj g₁ hg₁ g₂ hg₂)
  · exact isRemainder_sPolynomial_zero_of_disjoint
      (Set.mem_union_right _ hg₁) (Set.mem_union_left _ hg₂) (hdisj g₂ hg₂ g₁ hg₁).symm
  · exact isRemainder_zero_mono Set.subset_union_right (hG₂.isRemainder_sPolynomial_zero hg₁ hg₂)

private theorem degree_ne_zero_of_mem_reduced {K : Type*} [Field K]
    {m : _root_.MonomialOrder σ} {G : Set (MvPolynomial σ K)} {I : Ideal (MvPolynomial σ K)}
    (hG : m.IsReducedGroebnerBasis G I) (hI : I ≠ ⊤) {g : MvPolynomial σ K} (hg : g ∈ G) :
    m.degree g ≠ 0 := by
  intro h0
  apply hI
  rw [Ideal.eq_top_iff_one]
  have hgc : g = C (m.leadingCoeff g) := m.eq_C_of_degree_eq_zero h0
  have hlc : m.leadingCoeff g = 1 := (hG.monic g hg).leadingCoeff_eq_one
  rw [hgc, hlc, map_one] at hg
  exact hG.isGroebnerBasis.subset hg

/-- The union of two reduced monic Gröbner bases over a field supported on disjoint sets of
variables (for proper ideals) is the reduced monic Gröbner basis of `I₁ ⊔ I₂`. -/
theorem isReducedGroebnerBasis_union_of_disjoint_vars {K : Type*} [Field K]
    {m : _root_.MonomialOrder σ} {G₁ G₂ : Set (MvPolynomial σ K)}
    {I₁ I₂ : Ideal (MvPolynomial σ K)}
    (hG₁ : m.IsReducedGroebnerBasis G₁ I₁) (hG₂ : m.IsReducedGroebnerBasis G₂ I₂)
    (hI₁ : I₁ ≠ ⊤) (hI₂ : I₂ ≠ ⊤)
    (hvars : ∀ g₁ ∈ G₁, ∀ g₂ ∈ G₂, Disjoint g₁.vars g₂.vars) :
    m.IsReducedGroebnerBasis (G₁ ∪ G₂) (I₁ ⊔ I₂) := by
  classical
  have hsupp_sub : ∀ (p : MvPolynomial σ K) {c : σ →₀ ℕ}, c ∈ p.support → c.support ⊆ p.vars :=
    fun p _ hc i hi ↦ (mem_vars_iff_mem_support i).2 ⟨_, hc, hi⟩
  have hdisj : ∀ g₁ ∈ G₁, ∀ g₂ ∈ G₂, Disjoint (m.degree g₁).support (m.degree g₂).support :=
    fun g₁ hg₁ g₂ hg₂ ↦ Disjoint.mono
      (hsupp_sub g₁ (m.degree_mem_support (hG₁.ne_zero g₁ hg₁)))
      (hsupp_sub g₂ (m.degree_mem_support (hG₂.ne_zero g₂ hg₂)))
      (hvars g₁ hg₁ g₂ hg₂)
  refine ⟨isGroebnerBasis_union_of_disjoint hG₁.isGroebnerBasis hG₂.isGroebnerBasis hdisj,
    ?_, ?_, ?_⟩
  · rintro g (hg | hg)
    · exact hG₁.ne_zero g hg
    · exact hG₂.ne_zero g hg
  · rintro g (hg | hg)
    · exact hG₁.monic g hg
    · exact hG₂.monic g hg
  · rintro g (hg | hg) c hc h (hh | hh) hne hle
    · exact hG₁.not_degree_le g hg c hc h hh hne hle
    · obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.2 (degree_ne_zero_of_mem_reduced hG₂ hI₂ hh)
      have hic : i ∈ c.support := Finsupp.mem_support_iff.2 <| Nat.ne_of_gt <|
        lt_of_lt_of_le (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 hi)) (hle i)
      exact Finset.disjoint_left.1 (hvars g hg h hh) (hsupp_sub g hc hic)
        (hsupp_sub h (m.degree_mem_support (hG₂.ne_zero h hh)) hi)
    · obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.2 (degree_ne_zero_of_mem_reduced hG₁ hI₁ hh)
      have hic : i ∈ c.support := Finsupp.mem_support_iff.2 <| Nat.ne_of_gt <|
        lt_of_lt_of_le (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 hi)) (hle i)
      exact Finset.disjoint_right.1 (hvars h hh g hg) (hsupp_sub g hc hic)
        (hsupp_sub h (m.degree_mem_support (hG₁.ne_zero h hh)) hi)
    · exact hG₂.not_degree_le g hg c hc h hh hne hle

end CoprimeAndRemainder

section FiniteDomainNullstellensatz

variable {σ K : Type*} [Field K]

/-- The univariate domain polynomial `∏ a ∈ D, (X i - C a)` in `MvPolynomial σ R`, vanishing
precisely when coordinate `i` lies in `D`. -/
@[expose]
noncomputable def domainPoly {R : Type*} [CommRing R] (D : Finset R) (i : σ) :
    MvPolynomial σ R :=
  ∏ a ∈ D, (X i - C a)

/-- Evaluating `domainPoly D i` at `x : σ → K` vanishes if and only if `x i ∈ D`. -/
@[simp]
theorem eval_domainPoly_eq_zero_iff (D : Finset K) (i : σ) (x : σ → K) :
    eval x (domainPoly D i) = 0 ↔ x i ∈ D := by
  simp [domainPoly, Finset.prod_eq_zero_iff, sub_eq_zero]

/-- Evaluating `domainPoly D i` via `aeval` at `x : σ → K` vanishes if and only if `x i ∈ D`. -/
theorem aeval_domainPoly_eq_zero_iff (D : Finset K) (i : σ) (x : σ → K) :
    aeval x (domainPoly D i) = 0 ↔ x i ∈ D := by
  simp [domainPoly, Finset.prod_eq_zero_iff, sub_eq_zero]

/-- Over an empty domain finset, `domainPoly ∅ i = 1`. -/
theorem domainPoly_empty {R : Type*} [CommRing R] (i : σ) :
    domainPoly (∅ : Finset R) i = 1 :=
  Finset.prod_empty

/-- Over a singleton domain `{a}`, `domainPoly {a} i = X i - C a`. -/
theorem domainPoly_singleton {R : Type*} [CommRing R] (a : R) (i : σ) :
    domainPoly ({a} : Finset R) i = X i - C a :=
  Finset.prod_singleton _ _

/-- Inserting a fresh element `a ∉ s` multiplies `domainPoly s i` by `X i - C a`. -/
theorem domainPoly_insert {R : Type*} [CommRing R] [DecidableEq R] {a : R} {s : Finset R}
    (ha : a ∉ s) (i : σ) :
    domainPoly (insert a s) i = (X i - C a) * domainPoly s i :=
  Finset.prod_insert ha

/-- For a duplicate-free list `l`, `domainPoly l.toFinset i` equals the list product
`∏ a ← l, (X i - C a)`. -/
theorem domainPoly_eq_list_prod {R : Type*} [CommRing R] [DecidableEq R] {l : List R}
    (hl : l.Nodup) (i : σ) :
    domainPoly l.toFinset i = (l.map fun a ↦ X i - C a).prod :=
  List.prod_toFinset _ hl

/-- Renaming variables transports `domainPoly D i` to `domainPoly D (f i)`. -/
theorem rename_domainPoly {τ R : Type*} [CommRing R] (f : σ → τ) (D : Finset R) (i : σ) :
    rename f (domainPoly D i) = domainPoly D (f i) := by
  simp [domainPoly, map_prod, map_sub]

/-- `domainPoly D i` is nonzero and monic with leading exponent `Finsupp.single i D.card` for
every monomial order `m`. -/
theorem degree_domainPoly (m : _root_.MonomialOrder σ) (D : Finset K) (i : σ) :
    m.degree (domainPoly D i) = Finsupp.single i D.card ∧ m.Monic (domainPoly D i) := by
  classical
  induction D using Finset.induction with
  | empty =>
    simp [domainPoly, _root_.MonomialOrder.Monic, _root_.MonomialOrder.leadingCoeff]
  | @insert a s has ih =>
    have hfac_deg : m.degree (X i - C a : MvPolynomial σ K) = Finsupp.single i 1 :=
      m.degree_X_sub_C i a
    have hfac_monic : m.Monic (X i - C a : MvPolynomial σ K) := m.monic_X_sub_C i a
    have hfac_ne : (X i - C a : MvPolynomial σ K) ≠ 0 := hfac_monic.ne_zero
    have hs_ne : domainPoly s i ≠ 0 := ih.2.ne_zero
    have hins : domainPoly (insert a s) i = (X i - C a) * domainPoly s i := by
      simp [domainPoly, Finset.prod_insert has]
    rw [hins, Finset.card_insert_of_notMem has]
    refine ⟨?_, hfac_monic.mul ih.2⟩
    rw [m.degree_mul hfac_ne hs_ne, hfac_deg, ih.1, ← Finsupp.single_add, add_comm]

/-- The total degree of `domainPoly D i` equals `D.card`. -/
@[simp]
theorem totalDegree_domainPoly (D : Finset K) (i : σ) :
    (domainPoly D i).totalDegree = D.card := by
  classical
  have htd_le : ∀ s : Finset K, (domainPoly s i).totalDegree ≤ s.card := fun s ↦ by
    induction s using Finset.induction with
    | empty => simp [domainPoly]
    | @insert a u hau ih =>
      have hins : domainPoly (insert a u) i = (X i - C a) * domainPoly u i := by
        simp [domainPoly, Finset.prod_insert hau]
      have hlin : (X i - C a : MvPolynomial σ K).totalDegree ≤ 1 :=
        (totalDegree_sub _ _).trans (by simp [totalDegree_X, totalDegree_C])
      rw [hins, Finset.card_insert_of_notMem hau]
      exact (totalDegree_mul _ _).trans ((Nat.add_le_add hlin ih).trans_eq (add_comm 1 _))
  refine le_antisymm (htd_le D) ?_
  have hc : (domainPoly D i).coeff (Finsupp.single i D.card) = 1 := by
    induction D using Finset.induction with
    | empty => simp [domainPoly]
    | @insert a s has ih =>
      rw [domainPoly, Finset.prod_insert has, ← domainPoly, Finset.card_insert_of_notMem has,
        sub_mul, AddMonoidAlgebra.coeff_sub, sub_apply, coeff_X_mul',
        ite_eq_left (Finsupp.mem_support_iff.2 (by simp :
          Finsupp.single i (s.card + 1) i ≠ 0)),
        show Finsupp.single i (s.card + 1) - Finsupp.single i 1 = Finsupp.single i s.card by
          rw [add_comm s.card 1, Finsupp.single_add, add_tsub_cancel_left],
        ih, coeff_C_mul]
      have h0 : (domainPoly s i).coeff (Finsupp.single i (s.card + 1)) = 0 := by
        by_contra hne
        have htd := le_totalDegree (mem_support_iff.2 hne)
        rw [Finsupp.sum_single_index (h := fun _ e ↦ e) rfl] at htd
        have hle := htd_le s
        omega
      rw [h0, mul_zero, sub_zero]
  have hmem : Finsupp.single i D.card ∈ (domainPoly D i).support :=
    mem_support_iff.2 (hc.symm ▸ (one_ne_zero (α := K)))
  simpa using le_totalDegree hmem

private noncomputable def uniLagrange [DecidableEq K] (D : Finset K) (i : σ) (a : K) :
    MvPolynomial σ K :=
  ∏ b ∈ D.erase a, C (a - b)⁻¹ * (X i - C b)

private theorem aeval_uniLagrange [DecidableEq K] {D : Finset K} {i : σ} {a : K}
    (x : σ → K) (hx : x i ∈ D) :
    eval x (uniLagrange D i a) = if x i = a then 1 else 0 := by
  simp only [uniLagrange, map_prod, map_mul, eval_C, map_sub, eval_X]
  split_ifs with hxa
  · rw [hxa]
    exact Finset.prod_eq_one fun b hb ↦
      inv_mul_cancel₀ (sub_ne_zero.2 (Finset.ne_of_mem_erase hb).symm)
  · exact Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hxa, hx⟩) (by simp)

private theorem sub_mul_uniLagrange [DecidableEq K] {D : Finset K} {i : σ} {a : K} (ha : a ∈ D) :
    (X i - C a) * uniLagrange D i a =
      C (∏ b ∈ D.erase a, (a - b)⁻¹) * domainPoly D i := by
  simp only [uniLagrange, domainPoly, Finset.prod_mul_distrib, map_prod]
  rw [← Finset.mul_prod_erase D (fun b ↦ X i - C b) ha]
  ring

private theorem sum_uniLagrange_eq_one [DecidableEq K] {D : Finset K} (hD : D.Nonempty) (i : σ) :
    ∑ a ∈ D, uniLagrange D i a = 1 := by
  let P : Polynomial K :=
    (∑ a ∈ D, ∏ b ∈ D.erase a, Polynomial.C (a - b)⁻¹ * (Polynomial.X - Polynomial.C b)) - 1
  have hP_eval : ∀ x ∈ D, P.eval x = 0 := by
    intro x hx
    have hev : P.eval x = (∑ a ∈ D, ∏ b ∈ D.erase a, (a - b)⁻¹ * (x - b)) - 1 := by
      have h1 : ∀ (s : Finset K) (F : K → Polynomial K),
          (∑ a ∈ s, F a).eval x = ∑ a ∈ s, (F a).eval x := fun s F ↦ by
        induction s using Finset.induction with
        | empty => simp
        | @insert a u hau ih =>
          rw [Finset.sum_insert hau, Polynomial.eval_add, ih, Finset.sum_insert hau]
      have h2 : ∀ (s : Finset K) (F : K → Polynomial K),
          (∏ b ∈ s, F b).eval x = ∏ b ∈ s, (F b).eval x := fun s F ↦ by
        induction s using Finset.induction with
        | empty => simp
        | @insert b u hbu ih =>
          rw [Finset.prod_insert hbu, Polynomial.eval_mul, ih, Finset.prod_insert hbu]
      simp only [P, Polynomial.eval_sub, Polynomial.eval_one, h1, sub_left_inj]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [h2]
      exact Finset.prod_congr rfl fun b _ ↦ by simp
    rw [hev, Finset.sum_eq_single x
      (fun a _ hax ↦ Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hax.symm, hx⟩) (by simp))
      (fun h ↦ absurd hx h),
      Finset.prod_eq_one fun b hb ↦
        inv_mul_cancel₀ (sub_ne_zero.2 (Finset.ne_of_mem_erase hb).symm), sub_self]
  have hP0 : P = 0 := by
    by_contra hne
    have hcard_pos : 0 < D.card := hD.card_pos
    have hdeg_lt : P.natDegree < D.card := by
      refine lt_of_le_of_lt (Polynomial.natDegree_sub_le _ _)
        (max_lt ?_ (by simpa using hcard_pos))
      refine lt_of_le_of_lt (Polynomial.natDegree_sum_le D _) ?_
      rw [Finset.fold_max_lt]
      refine ⟨hcard_pos, fun a ha ↦ ?_⟩
      have hprod_le : ∀ (s : Finset K) (F : K → Polynomial K),
          (∏ b ∈ s, F b).natDegree ≤ ∑ b ∈ s, (F b).natDegree := fun s F ↦ by
        induction s using Finset.induction with
        | empty => simp
        | @insert b u hbu ih =>
          rw [Finset.prod_insert hbu, Finset.sum_insert hbu]
          exact Polynomial.natDegree_mul_le.trans (Nat.add_le_add_left ih _)
      refine lt_of_le_of_lt (hprod_le (D.erase a) _) ?_
      have hterm : ∀ b ∈ D.erase a,
          (Polynomial.C (a - b)⁻¹ * (Polynomial.X - Polynomial.C b)).natDegree ≤ 1 := by
        intro b _
        refine Polynomial.natDegree_mul_le.trans ?_
        rw [Polynomial.natDegree_C, zero_add, Polynomial.natDegree_X_sub_C]
      refine lt_of_le_of_lt (Finset.sum_le_sum hterm) ?_
      simp [Finset.card_erase_of_mem ha, Nat.sub_lt hcard_pos Nat.one_pos]
    have hroots : D.val ≤ P.roots := by
      refine (Multiset.le_iff_subset D.nodup).2 fun x hx ↦ ?_
      exact (Polynomial.mem_roots hne).2 (hP_eval x hx)
    exact not_lt_of_ge ((Multiset.card_le_card hroots).trans (Polynomial.card_roots' P)) hdeg_lt
  have hsumP :
      (∑ a ∈ D, ∏ b ∈ D.erase a,
        Polynomial.C (a - b)⁻¹ * (Polynomial.X - Polynomial.C b)) = 1 :=
    sub_eq_zero.1 hP0
  have hmap := congrArg (Polynomial.aeval (X i : MvPolynomial σ K)) hsumP
  simpa [uniLagrange, map_sum, map_prod, map_mul, map_sub] using hmap

/-- The multivariate Lagrange indicator polynomial of a point `v : σ → K` relative to a finite
Cartesian box `∏ i, D i`. -/
noncomputable def lagrangeIndicator [Fintype σ] [DecidableEq K] (D : σ → Finset K) (v : σ → K) :
    MvPolynomial σ K :=
  ∏ i : σ, uniLagrange (D i) i (v i)

/-- On the Cartesian box `∏ i, D i`, `lagrangeIndicator D v` evaluates to `1` at `v` and `0` at
every other point of the box. -/
theorem aeval_lagrangeIndicator [Fintype σ] [DecidableEq K] [DecidableEq (σ → K)]
    (D : σ → Finset K) {v x : σ → K} (hx : ∀ i, x i ∈ D i) :
    aeval x (lagrangeIndicator D v) = if x = v then 1 else 0 := by
  change eval x (lagrangeIndicator D v) = if x = v then 1 else 0
  rw [lagrangeIndicator, map_prod]
  split_ifs with hxv
  · subst hxv
    exact Finset.prod_eq_one fun i _ ↦ by simp [aeval_uniLagrange x (hx i)]
  · have hex : ∃ i, x i ≠ v i := by
      by_contra hall
      push Not at hall
      exact hxv (funext hall)
    obtain ⟨i, hi⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [aeval_uniLagrange x (hx i), hi])

/-- When every factor `D i` is nonempty, the Lagrange indicator polynomials over the box
`Fintype.piFinset D` form a partition of unity summing to `1`. -/
theorem sum_lagrangeIndicator_eq_one [Fintype σ] [DecidableEq σ] [DecidableEq K]
    {D : σ → Finset K} (hD : ∀ i, (D i).Nonempty) :
    ∑ v ∈ Fintype.piFinset D, lagrangeIndicator D v = 1 := by
  have hprod : ∏ i : σ, (∑ a ∈ D i, uniLagrange (D i) i a) = 1 :=
    Finset.prod_eq_one fun i _ ↦ sum_uniLagrange_eq_one (hD i) i
  rw [← hprod, Finset.prod_univ_sum]
  rfl

private theorem sub_aeval_mul_lagrangeIndicator_mem [Fintype σ] [DecidableEq K]
    {D : σ → Finset K} {I : Ideal (MvPolynomial σ K)} (hI : ∀ i, domainPoly (D i) i ∈ I)
    {v : σ → K} (hv : ∀ i, v i ∈ D i) (f : MvPolynomial σ K) :
    (f - C (aeval v f)) * lagrangeIndicator D v ∈ I := by
  classical
  have hvar : ∀ i : σ, (X i - C (v i)) * lagrangeIndicator D v ∈ I := by
    intro i
    have hsplit : lagrangeIndicator D v =
        uniLagrange (D i) i (v i) *
          ∏ j ∈ Finset.univ.erase i, uniLagrange (D j) j (v j) := by
      rw [lagrangeIndicator, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    have hcalc : (X i - C (v i)) * lagrangeIndicator D v =
        (C (∏ b ∈ (D i).erase (v i), (v i - b)⁻¹) *
          ∏ j ∈ Finset.univ.erase i, uniLagrange (D j) j (v j)) * domainPoly (D i) i := by
      rw [hsplit, ← mul_assoc, sub_mul_uniLagrange (hv i)]
      ring
    rw [hcalc]
    exact I.mul_mem_left _ (hI i)
  induction f using MvPolynomial.induction_on with
  | C a =>
    simp
  | add p q hp hq =>
    have hsplit : (p + q - C (aeval v (p + q))) * lagrangeIndicator D v =
        (p - C (aeval v p)) * lagrangeIndicator D v +
        (q - C (aeval v q)) * lagrangeIndicator D v := by
      simp only [map_add]
      ring
    rw [hsplit]
    exact I.add_mem hp hq
  | mul_X p i hp =>
    have hsplit : (p * X i - C (aeval v (p * X i))) * lagrangeIndicator D v =
        p * ((X i - C (v i)) * lagrangeIndicator D v) +
        C (v i) * ((p - C (aeval v p)) * lagrangeIndicator D v) := by
      simp only [map_mul, aeval_X]
      ring
    rw [hsplit]
    exact I.add_mem (I.mul_mem_left _ (hvar i)) (I.mul_mem_left _ hp)

/-- **Finite-domain Strong Nullstellensatz.** Over an arbitrary field `K` and a finite variable
type `σ`, any ideal `I` of `MvPolynomial σ K` containing a split squarefree domain polynomial
`domainPoly (D i) i` for every `i : σ` equals the vanishing ideal of its zero locus over `K`. -/
theorem vanishingIdeal_zeroLocus_eq_of_domainPoly_mem [Finite σ]
    (D : σ → Finset K) (I : Ideal (MvPolynomial σ K))
    (hI : ∀ i, domainPoly (D i) i ∈ I) :
    vanishingIdeal K (zeroLocus K I) = I := by
  classical
  cases nonempty_fintype σ
  refine le_antisymm (fun f hf ↦ ?_) (le_vanishingIdeal_zeroLocus I)
  by_cases hD : ∀ i, (D i).Nonempty
  · have hone : f = ∑ v ∈ Fintype.piFinset D, f * lagrangeIndicator D v := by
      rw [← Finset.mul_sum, sum_lagrangeIndicator_eq_one hD, mul_one]
    rw [hone]
    refine I.sum_mem fun v hv ↦ ?_
    have hvD : ∀ i, v i ∈ D i := Fintype.mem_piFinset.1 hv
    have hdecomp : f * lagrangeIndicator D v =
        (f - C (aeval v f)) * lagrangeIndicator D v +
        C (aeval v f) * lagrangeIndicator D v := by ring
    rw [hdecomp]
    refine I.add_mem (sub_aeval_mul_lagrangeIndicator_mem hI hvD f) ?_
    by_cases hvZ : v ∈ zeroLocus K I
    · have hfv : aeval v f = 0 := hf v hvZ
      simp [hfv]
    · simp only [mem_zeroLocus_iff, not_forall] at hvZ
      obtain ⟨g, hgI, hgv⟩ := hvZ
      have hgsub := sub_aeval_mul_lagrangeIndicator_mem hI hvD g
      have hgl : g * lagrangeIndicator D v ∈ I := I.mul_mem_right _ hgI
      have hcl : C (aeval v g) * lagrangeIndicator D v ∈ I := by
        have hdiff := I.sub_mem hgl hgsub
        convert hdiff using 1
        ring
      have hl : lagrangeIndicator D v ∈ I := by
        have hm := I.mul_mem_left (C (aeval v g)⁻¹) hcl
        rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ hgv, map_one, one_mul] at hm
      exact I.mul_mem_left _ hl
  · push Not at hD
    obtain ⟨i, hi⟩ := hD
    have h1 : (1 : MvPolynomial σ K) ∈ I := by simpa [domainPoly, hi] using hI i
    exact (Ideal.eq_top_iff_one I |>.2 h1) ▸ Submodule.mem_top

/-- **Finite-domain radicality.** Any ideal in `MvPolynomial σ K` (with `σ` finite and `K` an
arbitrary field) containing `domainPoly (D i) i` for every `i : σ` is a radical ideal. -/
theorem isRadical_of_domainPoly_mem [Finite σ]
    (D : σ → Finset K) (I : Ideal (MvPolynomial σ K))
    (hI : ∀ i, domainPoly (D i) i ∈ I) :
    I.IsRadical := by
  intro f hf
  have hmem := radical_le_vanishingIdeal_zeroLocus (K := K) I hf
  rwa [vanishingIdeal_zeroLocus_eq_of_domainPoly_mem D I hI] at hmem

/-- **Finite-domain Weak Nullstellensatz.** Over an arbitrary field `K` and a finite variable type
`σ`, if `I` contains `domainPoly (D i) i` for every `i : σ`, then `1 ∈ I` if and only if the zero
locus `zeroLocus K I` is empty. -/
theorem one_mem_iff_zeroLocus_eq_empty_of_domainPoly_mem [Finite σ]
    (D : σ → Finset K) (I : Ideal (MvPolynomial σ K))
    (hI : ∀ i, domainPoly (D i) i ∈ I) :
    (1 : MvPolynomial σ K) ∈ I ↔ zeroLocus K I = ∅ := by
  constructor
  · intro h1
    rw [Ideal.eq_top_iff_one I |>.2 h1]
    exact zeroLocus_top
  · intro hempty
    rw [← vanishingIdeal_zeroLocus_eq_of_domainPoly_mem D I hI, hempty, vanishingIdeal_empty]
    exact Submodule.mem_top

/-- If every point `x ∈ S` has coordinate `x i` in the finite set `D`, then `domainPoly D i`
belongs to `vanishingIdeal K S`. -/
theorem domainPoly_mem_vanishingIdeal {S : Set (σ → K)} {D : Finset K} {i : σ}
    (hS : ∀ x ∈ S, x i ∈ D) :
    domainPoly D i ∈ vanishingIdeal K S :=
  fun x hx ↦ (aeval_domainPoly_eq_zero_iff D i x).2 (hS x hx)

/-- Over an arbitrary field `K` and finite variable type `σ`, every finite subset `S ⊆ (σ → K)`
equals the zero locus of its vanishing ideal. -/
theorem zeroLocus_vanishingIdeal_eq_of_finite [Finite σ] {S : Set (σ → K)} (hS : S.Finite) :
    zeroLocus K (vanishingIdeal K S) = S := by
  classical
  cases nonempty_fintype σ
  refine le_antisymm (fun x hx ↦ ?_) (zeroLocus_vanishingIdeal_le S)
  let D : σ → Finset K := fun i ↦ hS.toFinset.image (fun v ↦ v i)
  have hSD : ∀ v ∈ S, ∀ i, v i ∈ D i := fun v hv i ↦
    Finset.mem_image.2 ⟨v, hS.mem_toFinset.2 hv, rfl⟩
  have hxD : ∀ i, x i ∈ D i := fun i ↦
    (aeval_domainPoly_eq_zero_iff (D i) i x).1 <|
      hx _ (domainPoly_mem_vanishingIdeal fun v hv ↦ hSD v hv i)
  by_contra hxS
  have hmem : lagrangeIndicator D x ∈ vanishingIdeal K S := by
    intro v hv
    have hne : v ≠ x := fun hvx ↦ hxS (hvx ▸ hv)
    rw [aeval_lagrangeIndicator D (hSD v hv), ite_eq_right hne]
  have h0 : aeval x (lagrangeIndicator D x) = 0 := hx _ hmem
  rw [aeval_lagrangeIndicator D hxD, ite_eq_left rfl] at h0
  exact one_ne_zero h0

end FiniteDomainNullstellensatz

section TruncatedDegLex

variable {σ : Type*} [LinearOrder σ] [WellFoundedGT σ]

omit [LinearOrder σ] [WellFoundedGT σ] in
/-- The `Finsupp.degree` of a monomial exponent equals its coordinate sum `α.sum fun _ e ↦ e`. -/
theorem finsupp_degree_eq_sum (α : σ →₀ ℕ) : α.degree = α.sum fun _ e ↦ e := by
  simp [Finsupp.degree_eq_weight_one, Finsupp.weight_apply]

/-- Monotonicity of total exponent degree with respect to `MonomialOrder.degLex`. -/
theorem degree_le_of_degLex_le {α β : σ →₀ ℕ}
    (h : α ≼[_root_.MonomialOrder.degLex] β) : α.degree ≤ β.degree :=
  Finsupp.DegLex.monotone_degree h

/-- Monotonicity of total exponent degree under componentwise divisibility `α ≤ β`. -/
theorem degree_le_of_le {α β : σ →₀ ℕ} (h : α ≤ β) : α.degree ≤ β.degree :=
  degree_le_of_degLex_le (_root_.MonomialOrder.degLex.toSyn_monotone h)

/-- For every multivariate polynomial `f`, the total exponent degree of its `degLex` leading
monomial equals `f.totalDegree`. -/
@[simp]
theorem totalDegree_eq_degree_degLex_degree {R : Type*} [CommSemiring R]
    (f : MvPolynomial σ R) :
    (_root_.MonomialOrder.degLex.degree f).degree = f.totalDegree := by
  classical
  rcases eq_or_ne f 0 with rfl | hf0
  · simp
  apply le_antisymm
  · rw [finsupp_degree_eq_sum]
    exact le_totalDegree (_root_.MonomialOrder.degLex.degree_mem_support hf0)
  · rw [totalDegree]
    refine Finset.sup_le fun c hc ↦ ?_
    rw [← finsupp_degree_eq_sum]
    exact degree_le_of_degLex_le (_root_.MonomialOrder.degLex.le_degree hc)

/-- The degree-`d` truncation `G ∩ R[X]_d = {g ∈ G | g.totalDegree ≤ d}` of a set of multivariate
polynomials. -/
def truncatedBasis {R : Type*} [CommSemiring R]
    (G : Set (MvPolynomial σ R)) (d : ℕ) : Set (MvPolynomial σ R) :=
  {g ∈ G | g.totalDegree ≤ d}

omit [LinearOrder σ] [WellFoundedGT σ] in
/-- Membership in `truncatedBasis G d`. -/
@[simp]
theorem mem_truncatedBasis {R : Type*} [CommSemiring R]
    {G : Set (MvPolynomial σ R)} {d : ℕ} {g : MvPolynomial σ R} :
    g ∈ truncatedBasis G d ↔ g ∈ G ∧ g.totalDegree ≤ d :=
  Iff.rfl

omit [LinearOrder σ] [WellFoundedGT σ] in
/-- `truncatedBasis G d` is contained in `G`. -/
theorem truncatedBasis_subset {R : Type*} [CommSemiring R]
    (G : Set (MvPolynomial σ R)) (d : ℕ) : truncatedBasis G d ⊆ G :=
  fun _ hg ↦ hg.1

/-- Under `MonomialOrder.degLex`, any remainder `r` of a polynomial `f` with `f.totalDegree ≤ d`
also has `r.totalDegree ≤ d`, and every active divisor–quotient pair `(b, g b)` satisfies
`b.totalDegree + (g b).totalDegree ≤ d`. -/
theorem totalDegree_le_of_isRemainder_degLex {R : Type*} [CommRing R]
    {f r : MvPolynomial σ R} {B : Set (MvPolynomial σ R)} {d : ℕ}
    (hr : _root_.MonomialOrder.degLex.IsRemainder f B r) (hf : f.totalDegree ≤ d) :
    r.totalDegree ≤ d := by
  classical
  rcases eq_or_ne f 0 with rfl | hf0
  · rw [_root_.MonomialOrder.isRemainder_zero_left_iff.1 hr]
    simp
  obtain ⟨g, hfg, hdeg⟩ := hr.exists_linearCombination
  have hr_eq : r = f - Finsupp.linearCombination _ (fun b : B ↦ (b : MvPolynomial σ R)) g :=
    eq_sub_of_add_eq' hfg.symm
  rw [hr_eq]
  refine (totalDegree_sub _ _).trans (max_le hf ?_)
  rw [Finsupp.linearCombination_apply, Finsupp.sum]
  have hsum_td : ∀ (s : Finset B) (F : B → MvPolynomial σ R),
      (∀ b ∈ s, (F b).totalDegree ≤ d) → (∑ b ∈ s, F b).totalDegree ≤ d := fun s F ↦ by
    induction s using Finset.induction with
    | empty => simp
    | @insert a u hau ih =>
      intro hF
      rw [Finset.sum_insert hau]
      exact (totalDegree_add _ _).trans (max_le (hF a (Finset.mem_insert_self a u))
        (ih fun b hb ↦ hF b (Finset.mem_insert_of_mem hb)))
  refine hsum_td g.support _ fun b _ ↦ ?_
  rw [smul_eq_mul]
  rcases eq_or_ne (g b) 0 with hgb | hgb
  · simp [hgb]
  rcases eq_or_ne (b : MvPolynomial σ R) 0 with hb0 | hb0
  · simp [hb0]
  have hle := (_root_.MonomialOrder.toWithBotSyn_withBotDegree_add_le_iff hb0 hgb hf0).1 (hdeg b)
  rw [← map_add] at hle
  have hdeg_add : ((b : MvPolynomial σ R).totalDegree) + (g b).totalDegree ≤ f.totalDegree := by
    have hm := degree_le_of_degLex_le hle
    simpa [map_add] using hm
  exact (totalDegree_mul _ _).trans ((add_comm _ _).trans_le (hdeg_add.trans hf))

/-- **Degree-bounded division under `degLex`.** For any polynomial `f` with `f.totalDegree ≤ d`,
`r` is a `degLex`-remainder of `f` on division by `truncatedBasis B d` if and only if `r` is a
`degLex`-remainder of `f` on division by `B`. -/
theorem isRemainder_truncatedBasis_iff {R : Type*} [CommRing R]
    {f r : MvPolynomial σ R} {B : Set (MvPolynomial σ R)} {d : ℕ}
    (hf : f.totalDegree ≤ d) :
    _root_.MonomialOrder.degLex.IsRemainder f (truncatedBasis B d) r ↔
      _root_.MonomialOrder.degLex.IsRemainder f B r := by
  classical
  let m := _root_.MonomialOrder.degLex (σ := σ)
  let incl : truncatedBasis B d → B := Set.inclusion (truncatedBasis_subset B d)
  have hinj : Function.Injective incl := Set.inclusion_injective (truncatedBasis_subset B d)
  constructor
  · intro hr
    have hr_deg : r.totalDegree ≤ d := totalDegree_le_of_isRemainder_degLex hr hf
    obtain ⟨g, hfg, hdeg⟩ := hr.exists_linearCombination
    refine _root_.MonomialOrder.isRemainder_iff.2 ⟨⟨g.mapDomain incl, ?_, ?_⟩, ?_⟩
    · rw [Finsupp.linearCombination_mapDomain, hfg]
      rfl
    · intro b
      by_cases hb : ∃ a : truncatedBasis B d, incl a = b
      · rcases hb with ⟨a, rfl⟩
        rw [Finsupp.mapDomain_apply_of_injective hinj]
        exact hdeg a
      · push Not at hb
        have hgb : (g.mapDomain incl) b = 0 :=
          Finsupp.mapDomain_of_notMem_range g b (by rintro ⟨a, ha⟩; exact hb a ha)
        simp [hgb]
    · intro c hc b hb hb0 hle
      have hbd : b.totalDegree ≤ d := by
        calc b.totalDegree
            = (m.degree b).degree := (totalDegree_eq_degree_degLex_degree b).symm
          _ ≤ c.degree := degree_le_of_le hle
          _ = (c.sum fun _ e ↦ e) := finsupp_degree_eq_sum c
          _ ≤ r.totalDegree := le_totalDegree hc
          _ ≤ d := hr_deg
      exact hr.not_degree_le hc ⟨hb, hbd⟩ hb0 hle
  · intro hr
    rcases eq_or_ne f 0 with rfl | hf0
    · rw [_root_.MonomialOrder.isRemainder_zero_left_iff.1 hr]
      exact _root_.MonomialOrder.isRemainder_zero_left_iff.2 rfl
    obtain ⟨g, hfg, hdeg⟩ := hr.exists_linearCombination
    have hsupp_deg : ∀ b : B, g b ≠ 0 → (b : MvPolynomial σ R).totalDegree ≤ d := by
      intro b hgb
      rcases eq_or_ne (b : MvPolynomial σ R) 0 with hb0 | hb0
      · simp [hb0]
      have hle :=
        (_root_.MonomialOrder.toWithBotSyn_withBotDegree_add_le_iff hb0 hgb hf0).1 (hdeg b)
      rw [← map_add] at hle
      have hm := degree_le_of_degLex_le hle
      rw [map_add, totalDegree_eq_degree_degLex_degree,
        totalDegree_eq_degree_degLex_degree, totalDegree_eq_degree_degLex_degree] at hm
      exact (Nat.le_add_right _ _).trans (hm.trans hf)
    let g' : truncatedBasis B d →₀ MvPolynomial σ R :=
      g.comapDomain incl hinj.injOn
    refine _root_.MonomialOrder.isRemainder_iff.2 ⟨⟨g', ?_, ?_⟩, ?_⟩
    · rw [hfg, add_left_inj, Finsupp.linearCombination_apply, Finsupp.linearCombination_apply,
        Finsupp.sum, Finsupp.sum]
      symm
      refine Finset.sum_bij (fun a _ ↦ incl a)
        (fun a ha ↦ Finsupp.mem_support_iff.2 (by simpa [g'] using Finsupp.mem_support_iff.1 ha))
        (fun _ _ _ _ h ↦ hinj h)
        (fun b hb ↦ ?_)
        (fun a _ ↦ by simp [g', incl])
      have hgb : g b ≠ 0 := Finsupp.mem_support_iff.1 hb
      exact ⟨⟨b.val, b.property, hsupp_deg b hgb⟩,
        Finsupp.mem_support_iff.2 (by simpa [g', incl] using hgb), Subtype.ext rfl⟩
    · intro a
      simpa [g', incl] using hdeg (incl a)
    · intro c hc b hb hb0
      exact hr.not_degree_le hc hb.1 hb0

/-- **Degree-bounded ideal membership via truncated `degLex` Gröbner bases.** If `G` is a `degLex`
Gröbner basis of `I` and `f.totalDegree ≤ d`, then `f ∈ I` if and only if `0` is a
`degLex`-remainder of `f` on division by `truncatedBasis G d`. -/
theorem mem_iff_isRemainder_truncatedBasis_zero {R : Type*} [CommRing R]
    {G : Set (MvPolynomial σ R)} {I : Ideal (MvPolynomial σ R)}
    {f : MvPolynomial σ R} {d : ℕ}
    (hG : _root_.MonomialOrder.degLex.IsGroebnerBasis G I) (hf : f.totalDegree ≤ d) :
    f ∈ I ↔ _root_.MonomialOrder.degLex.IsRemainder f (truncatedBasis G d) 0 := by
  rw [isRemainder_truncatedBasis_iff hf, hG.isRemainder_zero_iff_mem]

/-- `G'` is a `d`-truncated Gröbner basis of `I` with respect to `m` if `G' = truncatedBasis G d`
for some Gröbner basis `G` of `I`. -/
def IsTruncatedGroebnerBasis {R : Type*} [CommSemiring R]
    (m : _root_.MonomialOrder σ) (d : ℕ)
    (G' : Set (MvPolynomial σ R)) (I : Ideal (MvPolynomial σ R)) : Prop :=
  ∃ G, m.IsGroebnerBasis G I ∧ G' = truncatedBasis G d

/-- `G'` is the `d`-truncated reduced monic Gröbner basis of `I` with respect to `m` if
`G' = truncatedBasis G d` for a reduced monic Gröbner basis `G` of `I`. -/
def IsTruncatedReducedGroebnerBasis {R : Type*} [CommSemiring R]
    (m : _root_.MonomialOrder σ) (d : ℕ)
    (G' : Set (MvPolynomial σ R)) (I : Ideal (MvPolynomial σ R)) : Prop :=
  ∃ G, m.IsReducedGroebnerBasis G I ∧ G' = truncatedBasis G d

omit [LinearOrder σ] [WellFoundedGT σ] in
/-- Every `d`-truncated reduced monic Gröbner basis is a `d`-truncated Gröbner basis. -/
theorem IsTruncatedReducedGroebnerBasis.isTruncatedGroebnerBasis {R : Type*} [CommSemiring R]
    {m : _root_.MonomialOrder σ} {d : ℕ}
    {G' : Set (MvPolynomial σ R)} {I : Ideal (MvPolynomial σ R)}
    (h : IsTruncatedReducedGroebnerBasis m d G' I) :
    IsTruncatedGroebnerBasis m d G' I := by
  obtain ⟨G, hG, rfl⟩ := h
  exact ⟨G, hG.isGroebnerBasis, rfl⟩

omit [LinearOrder σ] [WellFoundedGT σ] in
/-- **Uniqueness of the `d`-truncated reduced monic Gröbner basis.** -/
theorem IsTruncatedReducedGroebnerBasis.eq {R : Type*} [CommRing R]
    {m : _root_.MonomialOrder σ} {d : ℕ}
    {G₁ G₂ : Set (MvPolynomial σ R)} {I : Ideal (MvPolynomial σ R)}
    (h₁ : IsTruncatedReducedGroebnerBasis m d G₁ I)
    (h₂ : IsTruncatedReducedGroebnerBasis m d G₂ I) :
    G₁ = G₂ := by
  obtain ⟨H₁, hH₁, rfl⟩ := h₁
  obtain ⟨H₂, hH₂, rfl⟩ := h₂
  rw [hH₁.eq hH₂]

/-- Every `d`-truncated `degLex` Gröbner basis decides membership in `I` for polynomials of total
degree at most `d`. -/
theorem IsTruncatedGroebnerBasis.mem_iff_isRemainder_zero {R : Type*} [CommRing R]
    {d : ℕ} {G' : Set (MvPolynomial σ R)} {I : Ideal (MvPolynomial σ R)}
    {f : MvPolynomial σ R}
    (hG' : IsTruncatedGroebnerBasis _root_.MonomialOrder.degLex d G' I)
    (hf : f.totalDegree ≤ d) :
    f ∈ I ↔ _root_.MonomialOrder.degLex.IsRemainder f G' 0 := by
  obtain ⟨G, hG, rfl⟩ := hG'
  exact mem_iff_isRemainder_truncatedBasis_zero hG hf

/-- **Intrinsic characterization of `d`-truncated `degLex` Gröbner bases over a field.** A subset
`G'` is a `d`-truncated `degLex` Gröbner basis of `I` if and only if `G' ⊆ I`, every member of
`G'` has total degree at most `d`, and the `degLex` leading monomial of every nonzero `p ∈ I` of
total degree at most `d` is divisible by the `degLex` leading monomial of a nonzero element of
`G'`. -/
theorem isTruncatedGroebnerBasis_degLex_iff {K : Type*} [Field K]
    {d : ℕ} {G' : Set (MvPolynomial σ K)} {I : Ideal (MvPolynomial σ K)} :
    IsTruncatedGroebnerBasis _root_.MonomialOrder.degLex d G' I ↔
      G' ⊆ I ∧ (∀ g ∈ G', g.totalDegree ≤ d) ∧
      ∀ p ∈ I, p ≠ 0 → p.totalDegree ≤ d →
        ∃ g ∈ G', g ≠ 0 ∧
          _root_.MonomialOrder.degLex.degree g ≤ _root_.MonomialOrder.degLex.degree p := by
  let m := _root_.MonomialOrder.degLex (σ := σ)
  constructor
  · rintro ⟨G, hG, rfl⟩
    refine ⟨(truncatedBasis_subset G d).trans hG.subset, fun _ hg ↦ hg.2, ?_⟩
    intro p hp hp0 hpd
    obtain ⟨g, hgG, hg0, hle⟩ := hG.exists_degree_le_degree hp hp0
    have hgd : g.totalDegree ≤ d := by
      rw [← totalDegree_eq_degree_degLex_degree]
      exact (degree_le_of_le hle).trans ((totalDegree_eq_degree_degLex_degree p).trans_le hpd)
    exact ⟨g, ⟨hgG, hgd⟩, hg0, hle⟩
  · rintro ⟨hG'I, hdeg, hlead⟩
    let G : Set (MvPolynomial σ K) := G' ∪ {p ∈ I | d < p.totalDegree}
    refine ⟨G, ?_, ?_⟩
    · refine (_root_.MonomialOrder.isGroebnerBasis_iff_forall_exists_degree_le_degree
        (fun _ _ hg0 ↦ m.isUnit_leadingCoeff.2 hg0)).2 ⟨?_, ?_⟩
      · rintro g (hg | hg)
        · exact hG'I hg
        · exact hg.1
      · intro p hp hp0
        by_cases hpd : p.totalDegree ≤ d
        · obtain ⟨g, hg, hg0, hle⟩ := hlead p hp hp0 hpd
          exact ⟨g, Set.mem_union_left _ hg, hg0, hle⟩
        · exact ⟨p, Set.mem_union_right _ ⟨hp, lt_of_not_ge hpd⟩, hp0, le_rfl⟩
    · ext g
      simp only [G, mem_truncatedBasis, Set.mem_union, Set.mem_ofPred_eq]
      constructor
      · intro hg
        exact ⟨Or.inl hg, hdeg g hg⟩
      · rintro ⟨hg | ⟨_, hgt⟩, hle⟩
        · exact hg
        · exact absurd hle (not_le_of_gt hgt)

/-- **Intrinsic characterization of the `d`-truncated reduced monic `degLex` Gröbner basis over a
field.** -/
theorem isTruncatedReducedGroebnerBasis_degLex_iff {K : Type*} [Field K]
    {d : ℕ} {G' : Set (MvPolynomial σ K)} {I : Ideal (MvPolynomial σ K)} :
    IsTruncatedReducedGroebnerBasis _root_.MonomialOrder.degLex d G' I ↔
      G' ⊆ I ∧
      (∀ g ∈ G', g.totalDegree ≤ d) ∧
      (∀ g ∈ G', g ≠ 0) ∧
      (∀ g ∈ G', _root_.MonomialOrder.degLex.Monic g) ∧
      (∀ g ∈ G', ∀ c ∈ g.support, ∀ h ∈ G', h ≠ g →
        ¬ _root_.MonomialOrder.degLex.degree h ≤ c) ∧
      (∀ p ∈ I, p ≠ 0 → p.totalDegree ≤ d →
        ∃ g ∈ G', _root_.MonomialOrder.degLex.degree g ≤
          _root_.MonomialOrder.degLex.degree p) := by
  classical
  let m := _root_.MonomialOrder.degLex (σ := σ)
  constructor
  · rintro ⟨H, hH, rfl⟩
    refine ⟨(truncatedBasis_subset H d).trans hH.isGroebnerBasis.subset,
      fun _ hg ↦ hg.2,
      fun g hg ↦ hH.ne_zero g hg.1,
      fun g hg ↦ hH.monic g hg.1,
      fun g hg c hc h hh hne ↦ hH.not_degree_le g hg.1 c hc h hh.1 hne,
      ?_⟩
    intro p hp hp0 hpd
    obtain ⟨g, hgH, _, hle⟩ := hH.isGroebnerBasis.exists_degree_le_degree hp hp0
    have hgd : g.totalDegree ≤ d := by
      rw [← totalDegree_eq_degree_degLex_degree]
      exact (degree_le_of_le hle).trans ((totalDegree_eq_degree_degLex_degree p).trans_le hpd)
    exact ⟨g, ⟨hgH, hgd⟩, hle⟩
  · rintro ⟨hG'I, hdeg, hne0, hmonic, hred, hlead⟩
    obtain ⟨H, hH⟩ := m.exists_isReducedGroebnerBasis I
    refine ⟨H, hH, ?_⟩
    have hsub_HG : truncatedBasis H d ⊆ G' := by
      rintro h ⟨hhH, hhd⟩
      obtain ⟨g, hgG', hgh⟩ := hlead h (hH.isGroebnerBasis.subset hhH) (hH.ne_zero h hhH) hhd
      obtain ⟨h', hh'H, _, hh'g⟩ :=
        hH.isGroebnerBasis.exists_degree_le_degree (hG'I hgG') (hne0 g hgG')
      have hh'eq : h' = h := hH.eq_of_degree_le hhH hh'H (hh'g.trans hgh)
      rw [hh'eq] at hh'g
      have hdeg_eq : m.degree g = m.degree h := le_antisymm hgh hh'g
      have hgeq : g = h := by
        by_contra hne
        have hdiff0 : g - h ≠ 0 := sub_ne_zero.2 hne
        have hdiffI : g - h ∈ I := I.sub_mem (hG'I hgG') (hH.isGroebnerBasis.subset hhH)
        have hdiff_d : (g - h).totalDegree ≤ d :=
          (totalDegree_sub _ _).trans (max_le (hdeg g hgG') hhd)
        have hdiff_lt : m.degree (g - h) ≺[m] m.degree g :=
          m.degree_sub_lt hdiff0 (hdeg_eq ▸ le_rfl) (by
            have hg1 : m.leadingCoeff g = 1 := hmonic g hgG'
            have hh1 : h.coeff (m.degree h) = 1 := hH.monic h hhH
            rw [hdeg_eq, hh1, hg1])
        rcases Finset.mem_union.1 (support_sub σ g h (m.degree_mem_support hdiff0)) with hc | hc
        · obtain ⟨g₁, hg₁, hle₁⟩ := hlead (g - h) hdiffI hdiff0 hdiff_d
          have hne₁ : g₁ ≠ g := fun heq ↦
            not_lt_of_ge (m.toSyn_monotone (heq ▸ hle₁)) hdiff_lt
          exact hred g hgG' _ hc g₁ hg₁ hne₁ hle₁
        · obtain ⟨h₁, hh₁, _, hle₁⟩ :=
            hH.isGroebnerBasis.exists_degree_le_degree hdiffI hdiff0
          have hne₁ : h₁ ≠ h := fun heq ↦
            not_lt_of_ge (m.toSyn_monotone (hdeg_eq.symm ▸ heq ▸ hle₁)) hdiff_lt
          exact hH.not_degree_le h hhH _ hc h₁ hh₁ hne₁ hle₁
      exact hgeq ▸ hgG'
    refine Set.Subset.antisymm (fun g hgG' ↦ ?_) hsub_HG
    obtain ⟨h, hhH, _, hhg⟩ :=
      hH.isGroebnerBasis.exists_degree_le_degree (hG'I hgG') (hne0 g hgG')
    have hhd : h.totalDegree ≤ d := by
      rw [← totalDegree_eq_degree_degLex_degree]
      exact (degree_le_of_le hhg).trans
        ((totalDegree_eq_degree_degLex_degree g).trans_le (hdeg g hgG'))
    have hhG' : h ∈ G' := hsub_HG ⟨hhH, hhd⟩
    have heq : h = g := by
      by_contra hne
      exact hred g hgG' _ (m.degree_mem_support (hne0 g hgG')) h hhG' hne hhg
    exact heq ▸ ⟨hhH, hhd⟩

end TruncatedDegLex

-- Non-vacuity check: the Boolean vanishing ideal over `ℚ` in 2 variables equals its own
-- vanishing ideal of zero locus and is radical.
example :
    let D : Fin 2 → Finset ℚ := fun _ ↦ ({0, 1} : Finset ℚ)
    let I : Ideal (MvPolynomial (Fin 2) ℚ) :=
      Ideal.span {domainPoly (D 0) 0, domainPoly (D 1) 1, X 0 + X 1 - 1}
    vanishingIdeal ℚ (zeroLocus ℚ I) = I ∧ I.IsRadical := by
  intro D I
  have hD : ∀ i : Fin 2, domainPoly (D i) i ∈ I := fun i ↦ by
    fin_cases i
    · exact Ideal.subset_span (by simp)
    · exact Ideal.subset_span (by simp)
  exact ⟨vanishingIdeal_zeroLocus_eq_of_domainPoly_mem D I hD,
    isRadical_of_domainPoly_mem D I hD⟩

end PaperLib.MonomialOrder
