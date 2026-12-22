module

public import PaperLib.RingTheory.Groebner.BlockElimination
public import PaperLib.RingTheory.Groebner.MatrixOrder.Basic
public import Mathlib.Data.Finsupp.MonomialOrder.DegLex

import PaperLib.RingTheory.Groebner.MinimalBasis
import TauCeti.Data.Finsupp.MapDomain

/-!
# Refined LCM Buchberger Criterion, Monomial-Graph Extensions, and Binomial Reduction

This module develops three foundational tools for multivariate Gröbner basis theory and
computational binomial algebra:

1. **Buchberger's refined LCM criterion** (Cox, Little, O'Shea, Chapter 2, §9, Theorem 6): an
   indexed family `f : ι → MvPolynomial σ R` whose nonzero entries have unit leading coefficients
   forms a Gröbner basis of `Ideal.span (Set.range f)` if and only if for all `i ≠ j`, the
   S-polynomial `m.sPolynomial (f i) (f j)` admits a linear combination `∑ l, g l * f l` in which
   every nonzero summand `g l * f l` has leading exponent strictly below
   `m.degree (f i) ⊔ m.degree (f j)` (`MonomialOrder.isGroebnerBasis_span_iff_hasLcmRepresentation`,
   `MonomialOrder.isGroebnerBasis_range_iff_hasFinLcmRepresentation`).
2. **Monomial-graph ideal contraction and Gröbner basis extension**: adjoining auxiliary variables
   `X (Sum.inl i) - rename Sum.inr (monomial (M i) 1)` contracts back to `I` unconditionally over
   any commutative ring (`MvPolynomial.comap_rename_inr_sup_monomialGraphIdeal`), and lifts any
   `m_τ`-Gröbner basis of `I` (with unit leading coefficients) to an `m`-Gröbner basis of the
   extended graph ideal whenever `m` restricts to `m_τ` on `Sum.inr` and each `X (Sum.inl i)`
   strictly dominates `(M i).mapDomain Sum.inr`
   (`MonomialOrder.isGroebnerBasis_monomialGraphSet_union`, specialized to `sumLex` in
   `MonomialOrder.isGroebnerBasis_monomialGraphSet_union_sumLex`). A sharpness counterexample under
   `degLex` shows that variable dominance `X (Sum.inr j) ≺[m] X (Sum.inl ())` alone is insufficient
   (`MonomialOrder.not_isGroebnerBasis_monomialGraphSet_union_degLex`).
3. **Computable binomial rewriting and certified Buchberger criterion on `Fin d`**: executable
   exponent divisibility (`MonomialOrder.expDivides`), single-step rewriting
   (`MonomialOrder.binomStep`), fueled reduction (`MonomialOrder.binomReduce`), and irreducibility
   testing (`MonomialOrder.binomIrreducible`) produce verified polynomial remainders and certify
   both Gröbner bases (`MonomialOrder.isGroebnerBasis_binomSet_of_sPoly_binomReduce`) and ideal
   inclusions/equalities (`MonomialOrder.span_binomSet_le_of_binomReduce`,
   `MonomialOrder.span_binomSet_eq_of_binomReduce`) over arbitrary commutative rings, illustrated on
   the twisted cubic ideal (`MonomialOrder.isGroebnerBasis_twistedCubicRules`).

## Main declarations

- `MonomialOrder.HasLcmRepresentation`, `MonomialOrder.HasFinLcmRepresentation`,
  `MonomialOrder.hasFinLcmRepresentation_iff_hasLcmRepresentation`,
  `MonomialOrder.isGroebnerBasis_span_iff_hasLcmRepresentation`,
  `MonomialOrder.isGroebnerBasis_span_iff_hasLcmRepresentation_of_lt`,
  `MonomialOrder.isGroebnerBasis_range_iff_hasFinLcmRepresentation`: Buchberger's refined LCM
  criterion and finite-index specializations.
- `MvPolynomial.monomialGraphSet`, `MvPolynomial.monomialGraphIdeal`,
  `MvPolynomial.comap_rename_inr_sup_monomialGraphIdeal`,
  `MonomialOrder.isGroebnerBasis_monomialGraphSet_union`,
  `MonomialOrder.isGroebnerBasis_monomialGraphSet_union_sumLex`,
  `MonomialOrder.unitSumFinTwoEquiv`, `MonomialOrder.unitSumFinTwoDegLex`,
  `MonomialOrder.not_isGroebnerBasis_monomialGraphSet_union_degLex`: monomial-graph contraction,
  Gröbner basis extension, block-elimination corollary, and `degLex` sharpness counterexample.
- `MonomialOrder.binomPoly`, `MonomialOrder.binomSet`, `MonomialOrder.expDivides`,
  `MonomialOrder.binomStep`, `MonomialOrder.binomReduce`, `MonomialOrder.binomIrreducible`,
  `MonomialOrder.isRemainder_monomial_sub_binomReduce`,
  `MonomialOrder.isRemainder_monomial_binomReduce`,
  `MonomialOrder.isGroebnerBasis_binomSet_of_sPoly_binomReduce`,
  `MonomialOrder.span_binomSet_le_of_binomReduce`,
  `MonomialOrder.span_binomSet_eq_of_binomReduce`,
  `MonomialOrder.twistedCubicRules`, `MonomialOrder.isGroebnerBasis_twistedCubicRules`: computable
  binomial normal-form rewriting and certified Gröbner basis and ideal-equality criteria.

## References

* J. I. García-García, D. Marín-Aragón, A. Vigneron-Tenorio, *On the ideals of some sumset
  semigroups*, arXiv:2102.04100 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace MonomialOrder

open MvPolynomial
open scoped MonomialOrder

private lemma degree_monomial_one {σ R : Type*} [CommSemiring R] [Nontrivial R]
    (m : MonomialOrder σ) (a : σ →₀ ℕ) : m.degree (monomial a (1 : R)) = a := by
  classical simp [m.degree_monomial]

private lemma degree_and_monic_sub_monomial_one {σ R : Type*} [CommRing R] [Nontrivial R]
    {m : MonomialOrder σ} {a b : σ →₀ ℕ} (hab : b ≺[m] a) :
    m.degree (monomial a (1 : R) - monomial b 1) = a ∧
      m.Monic (monomial a (1 : R) - monomial b 1) := by
  have hlt : m.degree (-monomial b (1 : R)) ≺[m] m.degree (monomial a (1 : R)) := by
    rwa [m.degree_neg, degree_monomial_one, degree_monomial_one]
  rw [sub_eq_add_neg]
  exact ⟨(m.degree_add_of_lt hlt).trans (degree_monomial_one m a),
    m.monic_monomial_one.add_of_lt hlt⟩

/-! ### 1. Buchberger's refined LCM criterion -/

section LcmCriterion

variable {σ : Type*}

/-- An indexed family `f : ι → MvPolynomial σ R` has an *LCM representation* of the S-polynomial of
`f i` and `f j` under `m` (Cox, Little, O'Shea, *Ideals, Varieties, and Algorithms*, Chapter 2, §9,
Theorem 6) if `m.sPolynomial (f i) (f j) = ∑ l, g l * f l` for some finitely supported coefficient
family `g : ι →₀ MvPolynomial σ R` such that every nonzero summand `g l * f l` has `m`-degree
strictly below `m.degree (f i) ⊔ m.degree (f j)`. -/
def HasLcmRepresentation (m : MonomialOrder σ) {R : Type*} [CommRing R] {ι : Type*}
    (f : ι → MvPolynomial σ R) (i j : ι) : Prop :=
  ∃ g : ι →₀ MvPolynomial σ R,
    m.sPolynomial (f i) (f j) = Finsupp.linearCombination _ f g ∧
    ∀ l ∈ g.support, g l * f l ≠ 0 → m.degree (g l * f l) ≺[m] m.degree (f i) ⊔ m.degree (f j)

theorem hasLcmRepresentation_def (m : MonomialOrder σ) {R : Type*} [CommRing R] {ι : Type*}
    (f : ι → MvPolynomial σ R) (i j : ι) :
    m.HasLcmRepresentation f i j =
      ∃ g : ι →₀ MvPolynomial σ R,
        m.sPolynomial (f i) (f j) = Finsupp.linearCombination _ f g ∧
        ∀ l ∈ g.support, g l * f l ≠ 0 →
          m.degree (g l * f l) ≺[m] m.degree (f i) ⊔ m.degree (f j) := rfl

@[grind =]
theorem hasLcmRepresentation_iff {m : MonomialOrder σ} {R : Type*} [CommRing R] {ι : Type*}
    {f : ι → MvPolynomial σ R} {i j : ι} :
    m.HasLcmRepresentation f i j ↔
      ∃ g : ι →₀ MvPolynomial σ R,
        m.sPolynomial (f i) (f j) = Finsupp.linearCombination _ f g ∧
        ∀ l ∈ g.support, g l * f l ≠ 0 →
          m.degree (g l * f l) ≺[m] m.degree (f i) ⊔ m.degree (f j) := Iff.rfl

/-- Finite-index variant of `MonomialOrder.HasLcmRepresentation` for `f : Fin k → MvPolynomial σ R`,
written directly as a finite sum `∑ l : Fin k, g l * f l`. -/
def HasFinLcmRepresentation (m : MonomialOrder σ) {R : Type*} [CommRing R] {k : ℕ}
    (f : Fin k → MvPolynomial σ R) (i j : Fin k) : Prop :=
  ∃ g : Fin k → MvPolynomial σ R,
    m.sPolynomial (f i) (f j) = ∑ l : Fin k, g l * f l ∧
    ∀ l : Fin k, g l * f l ≠ 0 → m.degree (g l * f l) ≺[m] m.degree (f i) ⊔ m.degree (f j)

theorem hasFinLcmRepresentation_def (m : MonomialOrder σ) {R : Type*} [CommRing R] {k : ℕ}
    (f : Fin k → MvPolynomial σ R) (i j : Fin k) :
    m.HasFinLcmRepresentation f i j =
      ∃ g : Fin k → MvPolynomial σ R,
        m.sPolynomial (f i) (f j) = ∑ l : Fin k, g l * f l ∧
        ∀ l : Fin k, g l * f l ≠ 0 →
          m.degree (g l * f l) ≺[m] m.degree (f i) ⊔ m.degree (f j) := rfl

@[grind =]
theorem hasFinLcmRepresentation_iff {m : MonomialOrder σ} {R : Type*} [CommRing R] {k : ℕ}
    {f : Fin k → MvPolynomial σ R} {i j : Fin k} :
    m.HasFinLcmRepresentation f i j ↔
      ∃ g : Fin k → MvPolynomial σ R,
        m.sPolynomial (f i) (f j) = ∑ l : Fin k, g l * f l ∧
        ∀ l : Fin k, g l * f l ≠ 0 →
          m.degree (g l * f l) ≺[m] m.degree (f i) ⊔ m.degree (f j) := Iff.rfl

/-- Every index `i` trivially admits an LCM representation with itself. -/
@[simp]
theorem hasLcmRepresentation_self (m : MonomialOrder σ) {R : Type*} [CommRing R] {ι : Type*}
    (f : ι → MvPolynomial σ R) (i : ι) : m.HasLcmRepresentation f i i := ⟨0, by simp, by simp⟩

/-- Every index `i : Fin k` trivially admits a finite LCM representation with itself. -/
@[simp]
theorem hasFinLcmRepresentation_self (m : MonomialOrder σ) {R : Type*} [CommRing R] {k : ℕ}
    (f : Fin k → MvPolynomial σ R) (i : Fin k) : m.HasFinLcmRepresentation f i i :=
  ⟨0, by simp, by simp⟩

/-- Symmetry of `MonomialOrder.HasLcmRepresentation` via antisymmetry of S-polynomials. -/
theorem HasLcmRepresentation.symm {m : MonomialOrder σ} {R : Type*} [CommRing R] {ι : Type*}
    {f : ι → MvPolynomial σ R} {i j : ι} (h : m.HasLcmRepresentation f i j) :
    m.HasLcmRepresentation f j i := by
  obtain ⟨g, hsum, hdeg⟩ := h
  refine ⟨-g, by rw [m.sPolynomial_antisymm, map_neg, hsum], fun l hl hne ↦ ?_⟩
  rw [Finsupp.support_neg] at hl
  rw [FunLike.coe_neg, Pi.neg_apply, neg_mul] at hne ⊢
  rw [m.degree_neg, sup_comm]
  exact hdeg l hl (neg_ne_zero.1 hne)

/-- Equivalence between `HasFinLcmRepresentation` and `HasLcmRepresentation` on `Fin k`. -/
theorem hasFinLcmRepresentation_iff_hasLcmRepresentation (m : MonomialOrder σ)
    {R : Type*} [CommRing R] {k : ℕ} (f : Fin k → MvPolynomial σ R) (i j : Fin k) :
    m.HasFinLcmRepresentation f i j ↔ m.HasLcmRepresentation f i j := by
  refine ⟨fun ⟨g, hsum, hdeg⟩ ↦ ⟨Finsupp.equivFunOnFinite.symm g, ?_, fun l _ hne ↦ ?_⟩,
    fun ⟨g, hsum, hdeg⟩ ↦ ⟨g, ?_, fun l hne ↦ ?_⟩⟩
  · rw [Finsupp.linearCombination_apply, Finsupp.sum_fintype _ _ (fun l ↦ zero_smul _ (f l))]
    simpa [smul_eq_mul] using hsum
  · simpa using hdeg l (by simpa using hne)
  · rw [hsum, Finsupp.linearCombination_apply, Finsupp.sum_fintype _ _ (fun l ↦ zero_smul _ (f l))]
    simp [smul_eq_mul]
  · exact hdeg l (Finsupp.mem_support_iff.2 fun h0 ↦ hne (by simp [h0])) hne

/-- Any standard remainder-`0` representation of `m.sPolynomial (f i) (f j)` modulo `Set.range f`
yields an LCM representation. -/
theorem HasLcmRepresentation.of_isRemainder_sPolynomial_zero {m : MonomialOrder σ}
    {R : Type*} [CommRing R] {ι : Type*} {f : ι → MvPolynomial σ R} {i j : ι}
    (h : m.IsRemainder (m.sPolynomial (f i) (f j)) (Set.range f) 0) :
    m.HasLcmRepresentation f i j := by
  classical
  rcases eq_or_ne (m.sPolynomial (f i) (f j)) 0 with hS0 | hS0
  · exact ⟨0, by simp [hS0], by simp⟩
  obtain ⟨g₀, hg₀, hdeg₀⟩ := h.exists_linearCombination
  let idx : Set.range f → ι := fun b ↦ b.property.choose
  have hidx_spec (b : Set.range f) : f (idx b) = b.val := b.property.choose_spec
  have hidx_inj : Function.Injective idx := fun b₁ b₂ heq ↦
    Subtype.ext (by rw [← hidx_spec b₁, heq, hidx_spec b₂])
  refine ⟨g₀.mapDomain idx, ?_, fun l hl hne ↦ ?_⟩
  · rw [Finsupp.linearCombination_mapDomain]
    simpa [show f ∘ idx = Subtype.val from funext hidx_spec] using hg₀
  · by_cases hl_mem : l ∈ Set.range idx
    · obtain ⟨b, rfl⟩ := hl_mem
      have hmap := Finsupp.mapDomain_apply_of_injective hidx_inj g₀ b
      rw [hmap, hidx_spec b] at hne ⊢
      have hle := (toWithBotSyn_withBotDegree_add_le_iff
        (right_ne_zero_of_mul hne) (left_ne_zero_of_mul hne) hS0).1 (hdeg₀ b)
      calc m.toSyn (m.degree (g₀ b * b.val))
          ≤ m.toSyn (m.degree (g₀ b) + m.degree b.val) := m.degree_mul_le
        _ = m.toSyn (m.degree b.val) + m.toSyn (m.degree (g₀ b)) := by rw [map_add, add_comm]
        _ ≤ m.toSyn (m.degree (m.sPolynomial (f i) (f j))) := hle
        _ < m.toSyn (m.degree (f i) ⊔ m.degree (f j)) := m.degree_sPolynomial_lt_sup_degree hS0
    · exact absurd (Finsupp.mapDomain_of_notMem_range g₀ l hl_mem) (Finsupp.mem_support_iff.1 hl)

section LcmSpan

variable {R : Type*} [CommRing R] {m : MonomialOrder σ} {G : Set (MvPolynomial σ R)}

private noncomputable def lcmSpan (m : MonomialOrder σ) (G : Set (MvPolynomial σ R))
    (s : Set m.syn) : Submodule R (MvPolynomial σ R) :=
  Submodule.span R {p | ∃ b ∈ G, ∃ a, m.toSyn (a + m.degree b) ∈ s ∧ p = monomial a 1 * b}

private lemma monomial_one_mul_mem_lcmSpan {s : Set m.syn} {b : MvPolynomial σ R}
    (hb : b ∈ G) {a : σ →₀ ℕ} (has : m.toSyn (a + m.degree b) ∈ s) :
    monomial a 1 * b ∈ lcmSpan m G s :=
  Submodule.subset_span ⟨b, hb, a, has, rfl⟩

private lemma lcmSpan_mono {s t : Set m.syn} (hst : s ⊆ t) : lcmSpan m G s ≤ lcmSpan m G t :=
  Submodule.span_mono fun _ ⟨b, hb, a, has, hp⟩ ↦ ⟨b, hb, a, hst has, hp⟩

private lemma mem_lcmSpan_self {b : MvPolynomial σ R} (hb : b ∈ G) :
    b ∈ lcmSpan m G (Set.Iic (m.toSyn (m.degree b))) := by
  simpa using monomial_one_mul_mem_lcmSpan (G := G) (s := Set.Iic _) hb (a := 0) (by simp)

private lemma monomial_mul_mem_lcmSpan {s t : Set m.syn} {p : MvPolynomial σ R}
    (hp : p ∈ lcmSpan m G s) (c : σ →₀ ℕ) (r : R) (hst : ∀ x ∈ s, m.toSyn c + x ∈ t) :
    monomial c r * p ∈ lcmSpan m G t := by
  induction hp using Submodule.span_induction with
  | mem _ hp =>
    obtain ⟨b, hb, a, has, rfl⟩ := hp
    have hcab : monomial c r * (monomial a 1 * b) = r • (monomial (c + a) 1 * b) := by
      simp only [smul_eq_C_mul, ← mul_assoc, C_mul_monomial, monomial_mul_monomial, mul_one]
    rw [hcab]
    refine Submodule.smul_mem _ _ (monomial_one_mul_mem_lcmSpan hb ?_)
    rw [add_assoc, map_add]
    exact hst _ has
  | zero => simp
  | add _ _ _ _ hx hy => rw [mul_add]; exact add_mem hx hy
  | smul _ _ _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ hx

private lemma mul_mem_lcmSpan_Iic {d : m.syn} {p : MvPolynomial σ R}
    (hp : p ∈ lcmSpan m G (Set.Iic d)) (q : MvPolynomial σ R) :
    q * p ∈ lcmSpan m G (Set.Iic (m.toSyn (m.degree q) + d)) := by
  rw [show q * p = ∑ c ∈ q.support, monomial c (q.coeff c) * p by rw [← Finset.sum_mul, ← q.as_sum]]
  refine Submodule.sum_mem _ fun c hc ↦
    monomial_mul_mem_lcmSpan hp c _ fun x hx ↦ add_le_add (m.le_degree hc) hx

private lemma exists_mem_lcmSpan_of_mem_span {f : MvPolynomial σ R}
    (hf : f ∈ Ideal.span G) : ∃ d, f ∈ lcmSpan m G (Set.Iic d) := by
  induction hf using Submodule.span_induction with
  | mem b hb => exact ⟨_, mem_lcmSpan_self hb⟩
  | zero => exact ⟨0, zero_mem _⟩
  | add _ _ _ _ hx hy =>
    obtain ⟨d₁, hx⟩ := hx; obtain ⟨d₂, hy⟩ := hy
    exact ⟨d₁ ⊔ d₂, add_mem (lcmSpan_mono (Set.Iic_subset_Iic.2 le_sup_left) hx)
      (lcmSpan_mono (Set.Iic_subset_Iic.2 le_sup_right) hy)⟩
  | smul q _ _ hx => obtain ⟨d, hx⟩ := hx; exact ⟨_, mul_mem_lcmSpan_Iic hx q⟩

private lemma eq_zero_or_exists_mem_lcmSpan_Iic {d : m.syn} {f : MvPolynomial σ R}
    (hf : f ∈ lcmSpan m G (Set.Iio d)) : f = 0 ∨ ∃ d' < d, f ∈ lcmSpan m G (Set.Iic d') := by
  induction hf using Submodule.span_induction with
  | mem _ hp =>
    obtain ⟨b, hb, a, had, rfl⟩ := hp
    exact .inr ⟨_, had, monomial_one_mul_mem_lcmSpan hb le_rfl⟩
  | zero => exact .inl rfl
  | add _ _ _ _ hx hy =>
    rcases hx with rfl | ⟨d₁, hd₁, hx⟩; · rwa [zero_add]
    rcases hy with rfl | ⟨d₂, hd₂, hy⟩; · rw [add_zero]; exact .inr ⟨d₁, hd₁, hx⟩
    exact .inr ⟨d₁ ⊔ d₂, max_lt hd₁ hd₂, add_mem
      (lcmSpan_mono (Set.Iic_subset_Iic.2 le_sup_left) hx)
      (lcmSpan_mono (Set.Iic_subset_Iic.2 le_sup_right) hy)⟩
  | smul r _ _ hx =>
    rcases hx with rfl | ⟨d', hd', hx⟩; · exact .inl (smul_zero r)
    exact .inr ⟨d', hd', Submodule.smul_mem _ r hx⟩

private lemma exists_le_of_mem_lcmSpan {s : Set m.syn} {f : MvPolynomial σ R}
    (hf : f ∈ lcmSpan m G s) {e : σ →₀ ℕ} (he : f.coeff e ≠ 0) :
    ∃ b ∈ G, b ≠ 0 ∧ ∃ a, m.toSyn (a + m.degree b) ∈ s ∧ m.toSyn e ≤ m.toSyn (a + m.degree b) := by
  by_contra! H
  have hle : lcmSpan m G s ≤ LinearMap.ker (lcoeff R e) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨b, hb, a, has, rfl⟩
    rcases eq_or_ne b 0 with rfl | hb0; · simp
    simpa using m.coeff_eq_zero_of_lt
      ((m.toSyn_degree_monomial_mul_le a 1 b).trans_lt (H b hb hb0 a has))
  exact he (by simpa using hle hf)

private lemma sPolynomial_mem_lcmSpan_Iio {ι : Type*} {f : ι → MvPolynomial σ R}
    (hf : ∀ i, f i ≠ 0 → IsUnit (m.leadingCoeff (f i))) {i j : ι}
    (h : m.HasLcmRepresentation f i j) :
    m.sPolynomial (f i) (f j) ∈
      lcmSpan m (Set.range f) (Set.Iio (m.toSyn (m.degree (f i) ⊔ m.degree (f j)))) := by
  obtain ⟨g, hsum, hdeg⟩ := h
  rw [hsum, Finsupp.linearCombination_apply, Finsupp.sum]
  refine Submodule.sum_mem _ fun l hl ↦ ?_
  rw [smul_eq_mul]
  rcases eq_or_ne (g l) 0 with hgl | hgl; · simp [hgl]
  rcases eq_or_ne (f l) 0 with hfl | hfl; · simp [hfl]
  obtain ⟨u, hu⟩ := hf l hfl
  have hlc_ne : m.leadingCoeff (g l) * m.leadingCoeff (f l) ≠ 0 := fun h0 ↦ by
    rw [← hu] at h0
    have := congrArg (· * (↑u⁻¹ : R)) h0
    simp only [mul_assoc, Units.mul_inv, mul_one, zero_mul] at this
    exact m.leadingCoeff_ne_zero_iff.2 hgl this
  have hprod_ne : g l * f l ≠ 0 := fun h0 ↦ by
    have hc := m.coeff_mul_of_degree_add (f := g l) (g := f l)
    simp [h0] at hc
    exact hlc_ne hc.symm
  refine lcmSpan_mono (Set.Iic_subset_Iio.2 ?_)
    (mul_mem_lcmSpan_Iic (mem_lcmSpan_self (G := Set.range f) ⟨l, rfl⟩) (g l))
  rw [← map_add, ← m.degree_mul_of_mul_leadingCoeff_ne_zero hlc_ne]
  exact hdeg l hl hprod_ne

private lemma mem_lcmSpan_Iio_of_coeff_eq_zero {ι : Type*} {f : ι → MvPolynomial σ R}
    (hf : ∀ i, f i ≠ 0 → IsUnit (m.leadingCoeff (f i)))
    (hS : ∀ i j, i ≠ j → m.HasLcmRepresentation f i j) {D : σ →₀ ℕ} {p : MvPolynomial σ R}
    (hp : p ∈ lcmSpan m (Set.range f) (Set.Iic (m.toSyn D))) (hpD : p.coeff D = 0) :
    p ∈ lcmSpan m (Set.range f) (Set.Iio (m.toSyn D)) := by
  by_cases htop : ∃ b₀ ∈ Set.range f, b₀ ≠ 0 ∧ m.degree b₀ ≤ D
  swap
  · simp only [not_exists, not_and] at htop
    refine Submodule.span_le.2 ?_ hp
    rintro _ ⟨b, hb, a, had, rfl⟩
    rcases eq_or_ne b 0 with rfl | hb0; · simp
    exact monomial_one_mul_mem_lcmSpan hb
      (lt_of_le_of_ne had fun h ↦ htop b hb hb0 (m.toSyn.injective h ▸ le_add_self))
  obtain ⟨_, ⟨j, rfl⟩, hfj0, hfjD⟩ := htop
  obtain ⟨u₀, hu₀⟩ := hf j hfj0
  set q₀ := monomial (D - m.degree (f j)) (↑u₀⁻¹ : R) * f j
  have hle : lcmSpan m (Set.range f) (Set.Iic (m.toSyn D)) ≤
      (lcmSpan m (Set.range f) (Set.Iio (m.toSyn D))).comap
        (LinearMap.id - (lcoeff R D).smulRight q₀) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨_, ⟨i, rfl⟩, a, had, rfl⟩
    rcases eq_or_ne (f i) 0 with hfi0 | hfi0; · simp [hfi0]
    simp only [SetLike.mem_coe, Submodule.mem_comap, LinearMap.sub_apply, LinearMap.id_apply,
      LinearMap.smulRight_apply, lcoeff_apply]
    rcases eq_or_ne (a + m.degree (f i)) D with rfl | hne
    · rw [coeff_monomial_mul, one_mul, ← leadingCoeff,
        m.monomial_one_mul_sub_smul_eq_monomial_mul_sPolynomial hfjD u₀ hu₀]
      set L := m.degree (f i) ⊔ m.degree (f j)
      have hlcm : m.HasLcmRepresentation f i j := by
        classical
        exact if hij : i = j then hij ▸ m.hasLcmRepresentation_self f i else hS i j hij
      have hmem := monomial_mul_mem_lcmSpan (sPolynomial_mem_lcmSpan_Iio hf hlcm)
        (a + m.degree (f i) - L) (↑u₀⁻¹ : R)
        (t := Set.Iio (m.toSyn (a + m.degree (f i) - L) + m.toSyn L))
        fun _ hx ↦ add_lt_add_right hx _
      rwa [← map_add, tsub_add_cancel_of_le (sup_le le_add_self hfjD)] at hmem
    · have hlt : m.toSyn (a + m.degree (f i)) < m.toSyn D :=
        lt_of_le_of_ne had (m.toSyn.injective.ne hne)
      rw [m.coeff_eq_zero_of_lt ((m.toSyn_degree_monomial_mul_le a 1 (f i)).trans_lt hlt),
        zero_smul, sub_zero]
      exact monomial_one_mul_mem_lcmSpan (G := Set.range f) ⟨i, rfl⟩ hlt
  simpa [hpD] using hle hp

private lemma exists_degree_le_degree_of_mem_lcmSpan {ι : Type*} {f : ι → MvPolynomial σ R}
    (hf : ∀ i, f i ≠ 0 → IsUnit (m.leadingCoeff (f i)))
    (hS : ∀ i j, i ≠ j → m.HasLcmRepresentation f i j) (d : m.syn) {p : MvPolynomial σ R}
    (hp : p ∈ lcmSpan m (Set.range f) (Set.Iic d)) (hp0 : p ≠ 0) :
    ∃ g ∈ Set.range f, g ≠ 0 ∧ m.degree g ≤ m.degree p := by
  induction d using WellFoundedLT.induction generalizing p with
  | ind d ih =>
  obtain ⟨b, hb, hb0, a, had, hpa⟩ :=
    exists_le_of_mem_lcmSpan hp (m.coeff_degree_ne_zero_iff.2 hp0)
  rcases eq_or_ne (m.toSyn (m.degree p)) d with hpd | hpd
  · exact ⟨b, hb, hb0, m.toSyn.injective (le_antisymm (hpd ▸ had) hpa) ▸ le_add_self⟩
  · have hlt : m.toSyn (m.degree p) < d := lt_of_le_of_ne (hpa.trans had) hpd
    obtain ⟨D, rfl⟩ := m.toSyn.surjective d
    obtain hp' | ⟨d', hd', hp'⟩ := eq_zero_or_exists_mem_lcmSpan_Iic
      (mem_lcmSpan_Iio_of_coeff_eq_zero hf hS hp (m.coeff_eq_zero_of_lt hlt))
    · exact absurd hp' hp0
    · exact ih d' hd' hp' hp0

end LcmSpan

/-- **Buchberger's refined LCM criterion** (Cox, Little, O'Shea, Chapter 2, §9, Theorem 6):
for an indexed family `f : ι → MvPolynomial σ R` whose nonzero entries have unit leading
coefficients under `m`, `Set.range f` is a Gröbner basis of `Ideal.span (Set.range f)` if and only
if `m.HasLcmRepresentation f i j` holds for all `i ≠ j`. -/
theorem isGroebnerBasis_span_iff_hasLcmRepresentation {m : MonomialOrder σ} {R : Type*}
    [CommRing R] {ι : Type*} {f : ι → MvPolynomial σ R}
    (hf : ∀ i, f i ≠ 0 → IsUnit (m.leadingCoeff (f i))) :
    m.IsGroebnerBasis (Set.range f) (Ideal.span (Set.range f)) ↔
      ∀ i j, i ≠ j → m.HasLcmRepresentation f i j := by
  refine ⟨fun hG i j _ ↦ HasLcmRepresentation.of_isRemainder_sPolynomial_zero
    (hG.isRemainder_sPolynomial_zero ⟨i, rfl⟩ ⟨j, rfl⟩), fun hS ↦ ?_⟩
  refine (isGroebnerBasis_iff_forall_exists_degree_le_degree
    (by rintro _ ⟨i, rfl⟩ hi0; exact hf i hi0)).2 ⟨Ideal.subset_span, fun p hp hp0 ↦ ?_⟩
  obtain ⟨d, hpd⟩ := exists_mem_lcmSpan_of_mem_span (m := m) hp
  exact exists_degree_le_degree_of_mem_lcmSpan hf hS d hpd hp0

/-- Ordered-index refinement of Buchberger's LCM criterion: when `ι` is linearly ordered, it
suffices to check `m.HasLcmRepresentation f i j` for `i < j`. -/
theorem isGroebnerBasis_span_iff_hasLcmRepresentation_of_lt {m : MonomialOrder σ} {R : Type*}
    [CommRing R] {ι : Type*} [LinearOrder ι] {f : ι → MvPolynomial σ R}
    (hf : ∀ i, f i ≠ 0 → IsUnit (m.leadingCoeff (f i))) :
    m.IsGroebnerBasis (Set.range f) (Ideal.span (Set.range f)) ↔
      ∀ i j, i < j → m.HasLcmRepresentation f i j := by
  rw [isGroebnerBasis_span_iff_hasLcmRepresentation hf]
  refine ⟨fun h i j hij ↦ h i j hij.ne, fun h i j hij ↦ ?_⟩
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact h i j hlt
  · exact (h j i hgt).symm

/-- Finite-index `Fin k` specialization of Buchberger's refined LCM criterion over a commutative
ring `R`. -/
theorem isGroebnerBasis_span_range_iff_hasFinLcmRepresentation {m : MonomialOrder σ} {R : Type*}
    [CommRing R] {k : ℕ} {f : Fin k → MvPolynomial σ R}
    (hf : ∀ i, f i ≠ 0 → IsUnit (m.leadingCoeff (f i))) :
    m.IsGroebnerBasis (Set.range f) (Ideal.span (Set.range f)) ↔
      ∀ i j : Fin k, i ≠ j → m.HasFinLcmRepresentation f i j := by
  simp_rw [hasFinLcmRepresentation_iff_hasLcmRepresentation]
  exact isGroebnerBasis_span_iff_hasLcmRepresentation hf

/-- Field and `Fin k` specialization of Buchberger's refined LCM criterion: over a field `K`, for
`I = Ideal.span (Set.range f)`, `Set.range f` is an `m`-Gröbner basis of `I` if and only if
`m.HasFinLcmRepresentation f i j` holds for all `i ≠ j` in `Fin k` (holding even if some `f i`
vanishes, since `sPolynomial` with `0` is `0`). -/
theorem isGroebnerBasis_range_iff_hasFinLcmRepresentation {m : MonomialOrder σ} {K : Type*}
    [Field K] {k : ℕ} {f : Fin k → MvPolynomial σ K} {I : Ideal (MvPolynomial σ K)}
    (hI : I = Ideal.span (Set.range f)) :
    m.IsGroebnerBasis (Set.range f) I ↔
      ∀ i j : Fin k, i ≠ j → m.HasFinLcmRepresentation f i j := by
  subst hI
  exact isGroebnerBasis_span_range_iff_hasFinLcmRepresentation
    fun _ hi0 ↦ m.isUnit_leadingCoeff.2 hi0

end LcmCriterion

end MonomialOrder

/-! ### 2. Monomial-graph ideal contraction and Gröbner basis extension -/

namespace MvPolynomial

section MonomialGraph

variable {κ τ : Type*}

/-- The monomial-graph generator set `{X (Sum.inl i) - rename Sum.inr (monomial (M i) 1) | i : κ}`
in `MvPolynomial (κ ⊕ τ) R` attached to an exponent family `M : κ → (τ →₀ ℕ)`. -/
noncomputable def monomialGraphSet (R : Type*) [CommRing R] (M : κ → (τ →₀ ℕ)) :
    Set (MvPolynomial (κ ⊕ τ) R) :=
  Set.range fun i ↦ X (Sum.inl i) - rename Sum.inr (monomial (M i) 1)

theorem monomialGraphSet_def (R : Type*) [CommRing R] (M : κ → (τ →₀ ℕ)) :
    monomialGraphSet R M = Set.range fun i ↦ X (Sum.inl i) - rename Sum.inr (monomial (M i) 1) :=
  rfl

@[simp, grind =]
theorem mem_monomialGraphSet_iff {R : Type*} [CommRing R] {M : κ → (τ →₀ ℕ)}
    {p : MvPolynomial (κ ⊕ τ) R} :
    p ∈ monomialGraphSet R M ↔
      ∃ i : κ, X (Sum.inl i) - rename Sum.inr (monomial (M i) 1) = p := Iff.rfl

/-- The monomial-graph ideal in `MvPolynomial (κ ⊕ τ) R` generated by `monomialGraphSet R M`. -/
noncomputable def monomialGraphIdeal (R : Type*) [CommRing R] (M : κ → (τ →₀ ℕ)) :
    Ideal (MvPolynomial (κ ⊕ τ) R) :=
  Ideal.span (monomialGraphSet R M)

theorem monomialGraphIdeal_def (R : Type*) [CommRing R] (M : κ → (τ →₀ ℕ)) :
    monomialGraphIdeal R M = Ideal.span (monomialGraphSet R M) := rfl

/-- **Unconditional monomial-graph contraction**: over any commutative ring `R`, extending an ideal
`I` of `MvPolynomial τ R` along `rename Sum.inr`, adjoining the monomial-graph relations
`X (Sum.inl i) - rename Sum.inr (monomial (M i) 1)`, and contracting back along `rename Sum.inr`
recovers `I` identically. -/
theorem comap_rename_inr_sup_monomialGraphIdeal {R : Type*} [CommRing R]
    (I : Ideal (MvPolynomial τ R)) (M : κ → (τ →₀ ℕ)) :
    ((I.map (rename (R := R) (Sum.inr : τ → κ ⊕ τ))) ⊔ monomialGraphIdeal R M).comap
      (rename (R := R) (Sum.inr : τ → κ ⊕ τ)) = I := by
  refine le_antisymm ?_ (Ideal.le_comap_of_map_le le_sup_left)
  let φ : MvPolynomial (κ ⊕ τ) R →ₐ[R] MvPolynomial τ R :=
    aeval (Sum.elim (fun i ↦ monomial (M i) 1) X)
  have hφ_inr (p : MvPolynomial τ R) : φ (rename Sum.inr p) = p := by
    simp [φ, aeval_rename, Function.comp_def, aeval_X_left_apply]
  have hJ_le : I.map (rename (R := R) (Sum.inr : τ → κ ⊕ τ)) ⊔ monomialGraphIdeal R M ≤
      I.comap φ.toRingHom := by
    refine sup_le (Ideal.map_le_iff_le_comap.2 fun p hp ↦ ?_) ?_
    · simpa [Ideal.mem_comap, hφ_inr] using hp
    · rw [monomialGraphIdeal_def, Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      rw [SetLike.mem_coe, Ideal.mem_comap, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_sub,
        hφ_inr, show φ (X (Sum.inl i)) = monomial (M i) 1 by simp [φ], sub_self]
      exact Ideal.zero_mem _
  intro p hp
  simpa [Ideal.mem_comap, hφ_inr] using hJ_le hp

end MonomialGraph

end MvPolynomial

namespace MonomialOrder

open MvPolynomial

section MonomialGraphGroebner

variable {κ τ R : Type*} [CommRing R]

private lemma sPolynomial_rename {σ₁ σ₂ : Type*} {m₁ : MonomialOrder σ₁} {m₂ : MonomialOrder σ₂}
    {e : σ₁ → σ₂} (hm : ∀ a b : σ₁ →₀ ℕ, a ≼[m₁] b ↔ a.mapDomain e ≼[m₂] b.mapDomain e)
    (g₁ g₂ : MvPolynomial σ₁ R) :
    m₂.sPolynomial (rename e g₁) (rename e g₂) = rename e (m₁.sPolynomial g₁ g₂) := by
  have he := injective_of_forall_toSyn_le_iff hm
  have hsup (a b : σ₁ →₀ ℕ) : a.mapDomain e ⊔ b.mapDomain e = (a ⊔ b).mapDomain e := by
    classical
    ext x
    by_cases hx : x ∈ Set.range e
    · obtain ⟨y, rfl⟩ := hx
      simp [Finsupp.mapDomain_apply_of_injective he, Finsupp.sup_apply]
    · simp [Finsupp.mapDomain_of_notMem_range _ _ hx]
  have htsub (a b : σ₁ →₀ ℕ) : a.mapDomain e - b.mapDomain e = (a - b).mapDomain e := by
    classical
    ext x
    by_cases hx : x ∈ Set.range e
    · obtain ⟨y, rfl⟩ := hx
      simp [Finsupp.mapDomain_apply_of_injective he, Finsupp.tsub_apply]
    · simp [Finsupp.mapDomain_of_notMem_range _ _ hx]
  simp only [sPolynomial_def, degree_rename hm, leadingCoeff_rename hm, map_sub, map_mul,
    rename_monomial, hsup, htsub]

private lemma isRemainder_zero_rename {σ₁ σ₂ : Type*} {m₁ : MonomialOrder σ₁}
    {m₂ : MonomialOrder σ₂} {e : σ₁ → σ₂}
    (hm : ∀ a b : σ₁ →₀ ℕ, a ≼[m₁] b ↔ a.mapDomain e ≼[m₂] b.mapDomain e)
    {f : MvPolynomial σ₁ R} {G' : Set (MvPolynomial σ₁ R)} (h : m₁.IsRemainder f G' 0) :
    m₂.IsRemainder (rename e f) (rename e '' G') 0 := by
  have hren_inj : Function.Injective (rename (R := R) e) :=
    rename_injective e (injective_of_forall_toSyn_le_iff hm)
  rcases eq_or_ne f 0 with rfl | hf0; · simp
  have hrf0 : rename e f ≠ 0 := fun h0 ↦ hf0 (hren_inj (by simpa using h0))
  obtain ⟨c, hfc, hdeg⟩ := h.exists_linearCombination
  rw [add_zero, Finsupp.linearCombination_apply, Finsupp.sum] at hfc
  refine IsRemainder.zero_of_eq_finset_sum c.support
    (fun b ↦ rename e (c b)) (fun b ↦ rename e b.val) (fun b _ ↦ ⟨b.val, b.property, rfl⟩)
    (by conv_lhs => rw [hfc]; simp [map_sum, smul_eq_mul]) fun b _ ↦ ?_
  rcases eq_or_ne b.val 0 with hb0 | hb0; · simp [hb0]
  rcases eq_or_ne (c b) 0 with hcb0 | hcb0; · simp [hcb0]
  have hrb0 : rename e b.val ≠ 0 := fun h0 ↦ hb0 (hren_inj (by simpa using h0))
  have hrcb0 : rename e (c b) ≠ 0 := fun h0 ↦ hcb0 (hren_inj (by simpa using h0))
  rw [map_add]
  refine (toWithBotSyn_withBotDegree_add_le_iff hrb0 hrcb0 hrf0).2 ?_
  have hle := (toWithBotSyn_withBotDegree_add_le_iff hb0 hcb0 hf0).1 (hdeg b)
  rw [← map_add] at hle ⊢
  rw [degree_rename hm, degree_rename hm, degree_rename hm, ← Finsupp.mapDomain_add]
  exact (hm _ _).1 hle

/-- **Monomial-graph Gröbner basis union theorem**: let `m : MonomialOrder (κ ⊕ τ)` and
`m_τ : MonomialOrder τ` agree along `Sum.inr` (`hm`), and suppose every auxiliary variable
`X (Sum.inl i)` strictly dominates its target monomial `(M i).mapDomain Sum.inr` under `m` (`hM`).
If `G'` is an `m_τ`-Gröbner basis of `I` whose nonzero elements have unit leading coefficients,
then `monomialGraphSet R M ∪ rename Sum.inr '' G'` is an `m`-Gröbner basis of
`I.map (rename Sum.inr) ⊔ monomialGraphIdeal R M`. -/
theorem isGroebnerBasis_monomialGraphSet_union {m : MonomialOrder (κ ⊕ τ)}
    {m_τ : MonomialOrder τ} {M : κ → (τ →₀ ℕ)}
    {I : Ideal (MvPolynomial τ R)} {G' : Set (MvPolynomial τ R)}
    (hm : ∀ a b : τ →₀ ℕ, a ≼[m_τ] b ↔ a.mapDomain Sum.inr ≼[m] b.mapDomain Sum.inr)
    (hM : ∀ i : κ, (M i).mapDomain Sum.inr ≺[m] Finsupp.single (Sum.inl i) 1)
    (hG' : m_τ.IsGroebnerBasis G' I)
    (hG'_unit : ∀ g ∈ G', g ≠ 0 → IsUnit (m_τ.leadingCoeff g)) :
    m.IsGroebnerBasis (MvPolynomial.monomialGraphSet R M ∪ rename Sum.inr '' G')
      (I.map (rename (R := R) (Sum.inr : τ → κ ⊕ τ)) ⊔ MvPolynomial.monomialGraphIdeal R M) := by
  classical
  let G := MvPolynomial.monomialGraphSet R M ∪ rename Sum.inr '' G'
  have hspan : I.map (rename (R := R) (Sum.inr : τ → κ ⊕ τ)) ⊔
      MvPolynomial.monomialGraphIdeal R M = Ideal.span G := by
    rw [hG'.ideal_eq_span, Ideal.map_span, MvPolynomial.monomialGraphIdeal_def, Ideal.span_union,
      sup_comm, AlgHom.coe_toRingHom]
  rw [hspan]
  rcases subsingleton_or_nontrivial R with hR | hR
  · refine isGroebnerBasis_iff.2 ⟨Ideal.subset_span, ?_⟩
    apply le_antisymm <;>
      · rw [Ideal.span_le]; rintro p -; rw [Subsingleton.elim p 0]; exact Ideal.zero_mem _
  have hgraph_deg (i : κ) :
      m.degree (X (Sum.inl i) - rename Sum.inr (monomial (M i) (1 : R))) =
        Finsupp.single (Sum.inl i) 1 ∧
      m.Monic (X (Sum.inl i) - rename Sum.inr (monomial (M i) (1 : R))) := by
    rw [X, rename_monomial]
    exact degree_and_monic_sub_monomial_one (hM i)
  have hG_unit : ∀ b ∈ G, b ≠ 0 → IsUnit (m.leadingCoeff b) := by
    rintro b (⟨i, rfl⟩ | ⟨g, hgG', rfl⟩) hb0
    · rw [(hgraph_deg i).2.leadingCoeff_eq_one]; exact isUnit_one
    · rw [leadingCoeff_rename hm]; exact hG'_unit g hgG' fun hg0 ↦ hb0 (by simp [hg0])
  refine isGroebnerBasis_span_of_isRemainder_sPolynomial_zero_of_not_disjoint hG_unit
    fun b₁ hb₁ b₂ hb₂ hne hnd ↦ ?_
  rcases hb₁ with ⟨i, rfl⟩ | ⟨g₁, hg₁, rfl⟩
  · rcases hb₂ with ⟨j, rfl⟩ | ⟨g₂, hg₂, rfl⟩
    · exfalso; apply hnd
      have hij : i ≠ j := by rintro rfl; exact hne rfl
      rw [(hgraph_deg i).1, (hgraph_deg j).1, Finsupp.support_single _ one_ne_zero,
        Finsupp.support_single _ one_ne_zero]
      simp [hij]
    · exfalso; apply hnd
      rw [(hgraph_deg i).1, degree_rename hm, Finsupp.support_single _ one_ne_zero,
        Finset.disjoint_singleton_left]
      exact fun hmem ↦ (Finsupp.mem_support_iff.1 hmem)
        (Finsupp.mapDomain_of_notMem_range _ _ (by simp))
  · rcases hb₂ with ⟨j, rfl⟩ | ⟨g₂, hg₂, rfl⟩
    · exfalso; apply hnd
      rw [(hgraph_deg j).1, degree_rename hm, Finsupp.support_single _ one_ne_zero,
        Finset.disjoint_singleton_right]
      exact fun hmem ↦ (Finsupp.mem_support_iff.1 hmem)
        (Finsupp.mapDomain_of_notMem_range _ _ (by simp))
    · rw [sPolynomial_rename hm]
      exact (isRemainder_zero_rename hm
        (hG'.isRemainder_sPolynomial_zero hg₁ hg₂)).zero_mono Set.subset_union_right

/-- **Block-elimination corollary** of `isGroebnerBasis_monomialGraphSet_union` for
`m_κ.sumLex m_τ`: for *arbitrary* monomial orders `m_κ` on `κ` and `m_τ` on `τ` and *every*
monomial map `M : κ → (τ →₀ ℕ)`, adjoining `monomialGraphSet R M` to `rename Sum.inr '' G'` yields
an `m_κ.sumLex m_τ`-Gröbner basis of `I.map (rename Sum.inr) ⊔ monomialGraphIdeal R M`. -/
theorem isGroebnerBasis_monomialGraphSet_union_sumLex (m_κ : MonomialOrder κ)
    {m_τ : MonomialOrder τ} (M : κ → (τ →₀ ℕ)) {I : Ideal (MvPolynomial τ R)}
    {G' : Set (MvPolynomial τ R)} (hG' : m_τ.IsGroebnerBasis G' I)
    (hG'_unit : ∀ g ∈ G', g ≠ 0 → IsUnit (m_τ.leadingCoeff g)) :
    (m_κ.sumLex m_τ).IsGroebnerBasis (MvPolynomial.monomialGraphSet R M ∪ rename Sum.inr '' G')
      (I.map (rename (R := R) (Sum.inr : τ → κ ⊕ τ)) ⊔ MvPolynomial.monomialGraphIdeal R M) := by
  refine isGroebnerBasis_monomialGraphSet_union (fun _ _ ↦ mapDomain_inr_sumLex_le_iff.symm)
    (fun i ↦ mapDomain_inr_sumLex_lt_of_inl_ne_zero (M i) ?_) hG' hG'_unit
  intro h0
  have := congrArg (fun d : κ →₀ ℕ ↦ d i) h0
  rw [Finsupp.comapDomain_apply, Finsupp.single_eq_same, FunLike.coe_zero, Pi.zero_apply] at this
  exact one_ne_zero this

end MonomialGraphGroebner

section MonomialGraphSharpness

/-- Variable equivalence `Unit ⊕ Fin 2 ≃ Fin 3` sending `Sum.inl () ↦ 0`, `Sum.inr 0 ↦ 1`, and
`Sum.inr 1 ↦ 2`. -/
def unitSumFinTwoEquiv : Unit ⊕ Fin 2 ≃ Fin 3 where
  toFun
    | Sum.inl () => 0
    | Sum.inr ⟨0, _⟩ => 1
    | Sum.inr ⟨1, _⟩ => 2
  invFun
    | ⟨0, _⟩ => Sum.inl ()
    | ⟨1, _⟩ => Sum.inr 0
    | ⟨2, _⟩ => Sum.inr 1
  left_inv x := by
    rcases x with ⟨⟩ | ⟨_ | _ | n, hn⟩
    · rfl
    · rfl
    · rfl
    · omega
  right_inv k := by
    rcases k with ⟨_ | _ | _ | n, hn⟩
    · rfl
    · rfl
    · rfl
    · omega

theorem unitSumFinTwoEquiv_def (x : Unit ⊕ Fin 2) :
    unitSumFinTwoEquiv x =
      match x with
      | Sum.inl () => 0
      | Sum.inr ⟨0, _⟩ => 1
      | Sum.inr ⟨1, _⟩ => 2 := rfl

@[simp]
theorem unitSumFinTwoEquiv_inl : unitSumFinTwoEquiv (Sum.inl ()) = 0 := rfl

@[simp]
theorem unitSumFinTwoEquiv_inr (j : Fin 2) : unitSumFinTwoEquiv (Sum.inr j) = j.succ := by
  rcases j with ⟨_ | _ | n, hn⟩
  · rfl
  · rfl
  · omega

/-- Graded lexicographic monomial order on `Unit ⊕ Fin 2` pulled back from `MonomialOrder.degLex`
on `Fin 3` along `unitSumFinTwoEquiv`, ordering variables as
`X (Sum.inr 1) ≺ X (Sum.inr 0) ≺ X (Sum.inl ())`. -/
noncomputable def unitSumFinTwoDegLex : MonomialOrder (Unit ⊕ Fin 2) :=
  MonomialOrder.comapEquiv MonomialOrder.degLex unitSumFinTwoEquiv

theorem unitSumFinTwoDegLex_def :
    unitSumFinTwoDegLex = MonomialOrder.comapEquiv MonomialOrder.degLex unitSumFinTwoEquiv := rfl

@[simp, grind =]
theorem unitSumFinTwoDegLex_le_iff {a b : Unit ⊕ Fin 2 →₀ ℕ} :
    a ≼[unitSumFinTwoDegLex] b ↔
      a.mapDomain unitSumFinTwoEquiv ≼[MonomialOrder.degLex] b.mapDomain unitSumFinTwoEquiv :=
  comapEquiv_le_iff _ _

@[simp, grind =]
theorem unitSumFinTwoDegLex_lt_iff {a b : Unit ⊕ Fin 2 →₀ ℕ} :
    a ≺[unitSumFinTwoDegLex] b ↔
      a.mapDomain unitSumFinTwoEquiv ≺[MonomialOrder.degLex] b.mapDomain unitSumFinTwoEquiv :=
  comapEquiv_lt_iff _ _

/-- **Sharpness of monomial dominance in `isGroebnerBasis_monomialGraphSet_union`**: on
`Unit ⊕ Fin 2` equipped with `unitSumFinTwoDegLex`, `degLex` on `Fin 2` embeds compatibly along
`Sum.inr` and every individual variable `X (Sum.inr j)` lies strictly below `X (Sum.inl ())`, and
`G' = {X 0 ^ 2 - X 1}` is a `degLex`-Gröbner basis of `I = Ideal.span G'` over `ℚ`; nevertheless,
for `M () = Finsupp.single 0 2` (where `X (Sum.inl ()) ≺ X (Sum.inr 0) ^ 2` violates `hM`), the
union `monomialGraphSet ℚ M ∪ rename Sum.inr '' G'` fails to be a `unitSumFinTwoDegLex`-Gröbner
basis of `I.map (rename Sum.inr) ⊔ monomialGraphIdeal ℚ M`. -/
theorem not_isGroebnerBasis_monomialGraphSet_union_degLex :
    let G' : Set (MvPolynomial (Fin 2) ℚ) := {X 0 ^ 2 - X 1}
    let I : Ideal (MvPolynomial (Fin 2) ℚ) := Ideal.span G'
    let M : Unit → (Fin 2 →₀ ℕ) := fun _ ↦ Finsupp.single 0 2
    (∀ a b : Fin 2 →₀ ℕ,
      a ≼[MonomialOrder.degLex] b ↔
        a.mapDomain Sum.inr ≼[unitSumFinTwoDegLex] b.mapDomain Sum.inr) ∧
    (∀ j : Fin 2,
      Finsupp.single (Sum.inr j) 1 ≺[unitSumFinTwoDegLex] Finsupp.single (Sum.inl ()) 1) ∧
    MonomialOrder.degLex.IsGroebnerBasis G' I ∧
    ¬ unitSumFinTwoDegLex.IsGroebnerBasis
        (MvPolynomial.monomialGraphSet ℚ M ∪ rename Sum.inr '' G')
        (I.map (rename (R := ℚ) (Sum.inr : Fin 2 → Unit ⊕ Fin 2)) ⊔
          MvPolynomial.monomialGraphIdeal ℚ M) := by
  intro G' I M
  have hcomp : unitSumFinTwoEquiv ∘ (Sum.inr : Fin 2 → Unit ⊕ Fin 2) = Fin.succ := by
    ext j; simp
  have hdeg_succ (a : Fin 2 →₀ ℕ) : (a.mapDomain Fin.succ).degree = a.degree := by
    change (a.mapDomain Fin.succ).sum (fun _ n ↦ n) = a.sum (fun _ n ↦ n)
    exact Finsupp.sum_mapDomain_index (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b
    rw [unitSumFinTwoDegLex_le_iff, ← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp, hcomp,
      MonomialOrder.degLex_le_iff, MonomialOrder.degLex_le_iff,
      Finsupp.DegLex.le_iff, Finsupp.DegLex.le_iff]
    simp only [ofDegLex_toDegLex, hdeg_succ,
      Finsupp.toLex_mapDomain_le_toLex_mapDomain_iff (Fin.strictMono_succ (n := 2))]
  · intro j
    rw [unitSumFinTwoDegLex_lt_iff, Finsupp.mapDomain_single, Finsupp.mapDomain_single,
      unitSumFinTwoEquiv_inr, unitSumFinTwoEquiv_inl, MonomialOrder.degLex_single_lt_iff]
    exact Fin.succ_pos j
  · exact isGroebnerBasis_span_of_pairwise_disjoint_support
      (fun _ _ hg0 ↦ MonomialOrder.degLex.isUnit_leadingCoeff.2 hg0) (Set.pairwise_singleton _ _)
  · intro hGB
    let p₀ : MvPolynomial (Unit ⊕ Fin 2) ℚ :=
      X (Sum.inl ()) - rename Sum.inr (monomial (M ()) 1)
    let g₀ : MvPolynomial (Unit ⊕ Fin 2) ℚ := rename Sum.inr (X 0 ^ 2 - X 1)
    have hp₀_eq : p₀ = monomial (Finsupp.single (Sum.inl ()) 1) 1 -
        monomial (Finsupp.single (Sum.inr 0) 2) 1 := by
      simp [p₀, M, rename_monomial, X]
    have hg₀_eq : g₀ = monomial (Finsupp.single (Sum.inr 0) 2) 1 -
        monomial (Finsupp.single (Sum.inr 1) 1) 1 := by
      rw [show g₀ = rename Sum.inr (X 0 ^ 2 - X 1) from rfl, map_sub, map_pow, rename_X, rename_X,
        pow_two, X, X, monomial_mul_monomial, ← Finsupp.single_add, one_mul]
    have hlt_p₀ : Finsupp.single (Sum.inl ()) 1 ≺[unitSumFinTwoDegLex]
        Finsupp.single (Sum.inr 0) 2 := by
      rw [unitSumFinTwoDegLex_lt_iff, Finsupp.mapDomain_single, Finsupp.mapDomain_single,
        unitSumFinTwoEquiv_inl, unitSumFinTwoEquiv_inr, MonomialOrder.degLex_lt_iff,
        Finsupp.DegLex.lt_iff]
      exact Or.inl (by simp)
    have hlt_g₀ : Finsupp.single (Sum.inr 1) 1 ≺[unitSumFinTwoDegLex]
        Finsupp.single (Sum.inr 0) 2 := by
      rw [unitSumFinTwoDegLex_lt_iff, Finsupp.mapDomain_single, Finsupp.mapDomain_single,
        unitSumFinTwoEquiv_inr, unitSumFinTwoEquiv_inr, MonomialOrder.degLex_lt_iff,
        Finsupp.DegLex.lt_iff]
      exact Or.inl (by simp)
    have hlt_q : Finsupp.single (Sum.inr 1) 1 ≺[unitSumFinTwoDegLex]
        Finsupp.single (Sum.inl ()) 1 := by
      rw [unitSumFinTwoDegLex_lt_iff, Finsupp.mapDomain_single, Finsupp.mapDomain_single,
        unitSumFinTwoEquiv_inr, unitSumFinTwoEquiv_inl, MonomialOrder.degLex_single_lt_iff]
      decide
    have hp₀_deg : unitSumFinTwoDegLex.degree p₀ = Finsupp.single (Sum.inr 0) 2 := by
      rw [show p₀ = -(monomial (Finsupp.single (Sum.inr 0) 2) 1 -
          monomial (Finsupp.single (Sum.inl ()) 1) 1) by rw [hp₀_eq, neg_sub],
        unitSumFinTwoDegLex.degree_neg, (degree_and_monic_sub_monomial_one hlt_p₀).1]
    have hg₀_deg : unitSumFinTwoDegLex.degree g₀ = Finsupp.single (Sum.inr 0) 2 := by
      rw [hg₀_eq, (degree_and_monic_sub_monomial_one hlt_g₀).1]
    let q : MvPolynomial (Unit ⊕ Fin 2) ℚ := p₀ + g₀
    have hq_eq : q = monomial (Finsupp.single (Sum.inl ()) 1) 1 -
        monomial (Finsupp.single (Sum.inr 1) 1) 1 := by
      rw [show q = p₀ + g₀ from rfl, hp₀_eq, hg₀_eq]; abel
    have hq_mem : q ∈ I.map (rename (R := ℚ) (Sum.inr : Fin 2 → Unit ⊕ Fin 2)) ⊔
        MvPolynomial.monomialGraphIdeal ℚ M :=
      Submodule.add_mem _ (Ideal.mem_sup_right (Ideal.subset_span ⟨(), rfl⟩))
        (Ideal.mem_sup_left (Ideal.mem_map_of_mem _ (Ideal.subset_span (Set.mem_singleton _))))
    obtain ⟨hq_deg, hq_mon⟩ := degree_and_monic_sub_monomial_one (R := ℚ) hlt_q
    rw [← hq_eq] at hq_deg hq_mon
    obtain ⟨b, hb, _, hble⟩ := hGB.exists_degree_le_degree hq_mem hq_mon.ne_zero
    have hb_deg : unitSumFinTwoDegLex.degree b = Finsupp.single (Sum.inr 0) 2 := by
      rcases hb with ⟨⟨⟩, rfl⟩ | ⟨g, hg, rfl⟩
      · exact hp₀_deg
      · rw [Set.mem_singleton_iff.1 hg]; exact hg₀_deg
    have hcontra := hble (Sum.inr 0)
    rw [hb_deg, hq_deg] at hcontra
    simp at hcontra

end MonomialGraphSharpness

/-! ### 3. Computable binomial rewriting and certified Buchberger criterion on `Fin d` -/

section BinomialReduction

/-- The pure monic binomial `X ^ p.1 - X ^ p.2` in `MvPolynomial (Fin d) R` attached to a pair of
exponent tuples `p : (Fin d → ℕ) × (Fin d → ℕ)`. -/
noncomputable def binomPoly (R : Type*) [CommRing R] {d : ℕ}
    (p : (Fin d → ℕ) × (Fin d → ℕ)) : MvPolynomial (Fin d) R :=
  monomial (Finsupp.equivFunOnFinite.symm p.1) 1 -
    monomial (Finsupp.equivFunOnFinite.symm p.2) 1

theorem binomPoly_def (R : Type*) [CommRing R] {d : ℕ} (p : (Fin d → ℕ) × (Fin d → ℕ)) :
    binomPoly R p =
      monomial (Finsupp.equivFunOnFinite.symm p.1) 1 -
        monomial (Finsupp.equivFunOnFinite.symm p.2) 1 := rfl

@[simp]
theorem binomPoly_swap (R : Type*) [CommRing R] {d : ℕ} (p : (Fin d → ℕ) × (Fin d → ℕ)) :
    binomPoly R p.swap = -binomPoly R p := by simp [binomPoly_def]

/-- The set of pure binomials `{binomPoly R p | p ∈ rules}` in `MvPolynomial (Fin d) R` attached to
a finite list of exponent rules. -/
noncomputable def binomSet (R : Type*) [CommRing R] {d : ℕ}
    (rules : List ((Fin d → ℕ) × (Fin d → ℕ))) : Set (MvPolynomial (Fin d) R) :=
  { f | ∃ p ∈ rules, f = binomPoly R p }

theorem binomSet_def (R : Type*) [CommRing R] {d : ℕ}
    (rules : List ((Fin d → ℕ) × (Fin d → ℕ))) :
    binomSet R rules = { f | ∃ p ∈ rules, f = binomPoly R p } := rfl

@[simp, grind =]
theorem mem_binomSet_iff {R : Type*} [CommRing R] {d : ℕ}
    {rules : List ((Fin d → ℕ) × (Fin d → ℕ))} {f : MvPolynomial (Fin d) R} :
    f ∈ binomSet R rules ↔ ∃ p ∈ rules, f = binomPoly R p := Iff.rfl

/-- Swapping the two sides of every rule in `rules` preserves the generated binomial ideal. -/
@[simp]
theorem span_binomSet_map_swap (R : Type*) [CommRing R] {d : ℕ}
    (rules : List ((Fin d → ℕ) × (Fin d → ℕ))) :
    Ideal.span (binomSet R (rules.map Prod.swap)) = Ideal.span (binomSet R rules) := by
  refine le_antisymm (Ideal.span_le.2 ?_) (Ideal.span_le.2 ?_)
  · rintro _ ⟨_, hp, rfl⟩
    obtain ⟨p, hp', rfl⟩ := List.mem_map.1 hp
    have hmem : binomPoly R p ∈ Ideal.span (binomSet R rules) := Ideal.subset_span ⟨p, hp', rfl⟩
    simpa [binomPoly_swap] using neg_mem hmem
  · rintro _ ⟨p, hp, rfl⟩
    have hmem : binomPoly R p.swap ∈ Ideal.span (binomSet R (rules.map Prod.swap)) :=
      Ideal.subset_span ⟨p.swap, List.mem_map_of_mem hp, rfl⟩
    simpa [binomPoly_swap] using neg_mem hmem

/-- Executable componentwise exponent divisibility test `∀ i : Fin d, u i ≤ e i`. -/
def expDivides {d : ℕ} (u e : Fin d → ℕ) : Bool :=
  (List.finRange d).all (fun i ↦ decide (u i ≤ e i))

theorem expDivides_def {d : ℕ} (u e : Fin d → ℕ) :
    expDivides u e = (List.finRange d).all (fun i ↦ decide (u i ≤ e i)) := rfl

@[simp, grind =]
theorem expDivides_eq_true_iff {d : ℕ} {u e : Fin d → ℕ} :
    expDivides u e = true ↔ ∀ i : Fin d, u i ≤ e i := by
  simp [expDivides_def, List.mem_finRange]

theorem expDivides_eq_true_iff_le {d : ℕ} {u e : Fin d → ℕ} :
    expDivides u e = true ↔
      Finsupp.equivFunOnFinite.symm u ≤ Finsupp.equivFunOnFinite.symm e :=
  expDivides_eq_true_iff.trans ⟨fun h i ↦ h i, fun h i ↦ h i⟩

/-- Single computable binomial rewrite step: scans `rules` for the first `(u, v) ∈ rules` with
`expDivides u e = true` and returns `some (fun i ↦ e i - u i + v i)`, or `none` if no rule
applies. -/
def binomStep {d : ℕ} (rules : List ((Fin d → ℕ) × (Fin d → ℕ))) (e : Fin d → ℕ) :
    Option (Fin d → ℕ) :=
  match rules with
  | [] => none
  | p :: ps =>
    if expDivides p.1 e then some (fun i ↦ e i - p.1 i + p.2 i) else binomStep ps e

@[simp]
theorem binomStep_nil {d : ℕ} (e : Fin d → ℕ) : binomStep ([] : List _) e = none := rfl

theorem binomStep_cons {d : ℕ} (p : (Fin d → ℕ) × (Fin d → ℕ))
    (ps : List ((Fin d → ℕ) × (Fin d → ℕ))) (e : Fin d → ℕ) :
    binomStep (p :: ps) e =
      if expDivides p.1 e then some (fun i ↦ e i - p.1 i + p.2 i) else binomStep ps e := rfl

theorem exists_mem_of_binomStep_eq_some {d : ℕ}
    {rules : List ((Fin d → ℕ) × (Fin d → ℕ))} {e e' : Fin d → ℕ}
    (h : binomStep rules e = some e') :
    ∃ p ∈ rules, (∀ i, p.1 i ≤ e i) ∧ e' = fun i ↦ e i - p.1 i + p.2 i := by
  induction rules with
  | nil => simp at h
  | cons p ps ih =>
    rw [binomStep_cons] at h
    split_ifs at h with hdiv
    · exact ⟨p, List.mem_cons_self, expDivides_eq_true_iff.1 hdiv, (Option.some.injEq _ _ ▸ h).symm⟩
    · obtain ⟨q, hq, hle, he'⟩ := ih h
      exact ⟨q, List.mem_cons_of_mem _ hq, hle, he'⟩

@[simp, grind =]
theorem binomStep_eq_none_iff {d : ℕ} {rules : List ((Fin d → ℕ) × (Fin d → ℕ))}
    {e : Fin d → ℕ} : binomStep rules e = none ↔ ∀ p ∈ rules, ¬ ∀ i, p.1 i ≤ e i := by
  induction rules with
  | nil => simp
  | cons p ps ih =>
    rw [binomStep_cons, List.forall_mem_cons, ← expDivides_eq_true_iff]
    split_ifs with hdiv <;> simp [hdiv, ih]

/-- Fueled computable binomial reduction iterating `binomStep` up to `fuel` times and stopping early
as soon as `binomStep` returns `none`. -/
def binomReduce {d : ℕ} (fuel : ℕ) (rules : List ((Fin d → ℕ) × (Fin d → ℕ)))
    (e : Fin d → ℕ) : Fin d → ℕ :=
  match fuel with
  | 0 => e
  | fuel' + 1 =>
    match binomStep rules e with
    | none => e
    | some e' => binomReduce fuel' rules e'

@[simp]
theorem binomReduce_zero {d : ℕ} (rules : List ((Fin d → ℕ) × (Fin d → ℕ))) (e : Fin d → ℕ) :
    binomReduce 0 rules e = e := rfl

theorem binomReduce_succ {d : ℕ} (fuel : ℕ) (rules : List ((Fin d → ℕ) × (Fin d → ℕ)))
    (e : Fin d → ℕ) :
    binomReduce (fuel + 1) rules e =
      match binomStep rules e with
      | none => e
      | some e' => binomReduce fuel rules e' := rfl

theorem binomReduce_of_binomStep_eq_none {d : ℕ} (fuel : ℕ)
    {rules : List ((Fin d → ℕ) × (Fin d → ℕ))} {e : Fin d → ℕ} (h : binomStep rules e = none) :
    binomReduce fuel rules e = e := by
  cases fuel <;> simp [binomReduce_succ, h]

/-- Computable Boolean irreducibility test checking whether `binomStep rules e` is `none`. -/
def binomIrreducible {d : ℕ} (rules : List ((Fin d → ℕ) × (Fin d → ℕ))) (e : Fin d → ℕ) : Bool :=
  (binomStep rules e).isNone

theorem binomIrreducible_def {d : ℕ} (rules : List ((Fin d → ℕ) × (Fin d → ℕ))) (e : Fin d → ℕ) :
    binomIrreducible rules e = (binomStep rules e).isNone := rfl

@[simp, grind =]
theorem binomIrreducible_eq_true_iff {d : ℕ} {rules : List ((Fin d → ℕ) × (Fin d → ℕ))}
    {e : Fin d → ℕ} : binomIrreducible rules e = true ↔ ∀ p ∈ rules, ¬ ∀ i, p.1 i ≤ e i := by
  rw [binomIrreducible_def, Option.isNone_iff_eq_none, binomStep_eq_none_iff]

section BinomialTheorems

variable {d : ℕ} {R : Type*} [CommRing R]

private noncomputable abbrev toExp {n : ℕ} (e : Fin n → ℕ) : Fin n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm e

private lemma monomial_sub_binomStep_eq_mul {p : (Fin d → ℕ) × (Fin d → ℕ)} {e : Fin d → ℕ}
    (hle : ∀ i, p.1 i ≤ e i) :
    monomial (toExp e) (1 : R) - monomial (toExp fun i ↦ e i - p.1 i + p.2 i) 1 =
      monomial (toExp e - toExp p.1) 1 * binomPoly R p := by
  have h1 : toExp e - toExp p.1 + toExp p.1 = toExp e := tsub_add_cancel_of_le (fun i ↦ hle i)
  have h2 : toExp e - toExp p.1 + toExp p.2 = toExp (fun i ↦ e i - p.1 i + p.2 i) := by
    ext i; simp [toExp]
  rw [binomPoly_def, mul_sub, monomial_mul_monomial, monomial_mul_monomial, one_mul]
  change monomial (toExp e) 1 - monomial (toExp fun i ↦ e i - p.1 i + p.2 i) 1 =
    monomial (toExp e - toExp p.1 + toExp p.1) 1 - monomial (toExp e - toExp p.1 + toExp p.2) 1
  rw [h1, h2]

private lemma monomial_sub_binomReduce_mem_span (fuel : ℕ)
    (rules : List ((Fin d → ℕ) × (Fin d → ℕ))) (e : Fin d → ℕ) :
    monomial (toExp e) (1 : R) - monomial (toExp (binomReduce fuel rules e)) 1 ∈
      Ideal.span (binomSet R rules) := by
  induction fuel generalizing e with
  | zero => simp
  | succ fuel' ih =>
    rw [binomReduce_succ]
    rcases hstep : binomStep rules e with _ | e'
    · simp
    · obtain ⟨p, hp, hle, rfl⟩ := exists_mem_of_binomStep_eq_some hstep
      dsimp only
      set next := fun i ↦ e i - p.1 i + p.2 i
      have hsplit : monomial (toExp e) (1 : R) - monomial (toExp (binomReduce fuel' rules next)) 1 =
          (monomial (toExp e) 1 - monomial (toExp next) 1) +
            (monomial (toExp next) 1 - monomial (toExp (binomReduce fuel' rules next)) 1) := by
        abel
      rw [hsplit, monomial_sub_binomStep_eq_mul hle]
      exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨p, hp, rfl⟩)) (ih _)

/-- **Ideal inclusion from fueled binomial reduction**: over any commutative ring `R`, if every rule
`p ∈ rules₁` reduces on both sides to the same exponent tuple under `binomReduce fuel rules₂`, then
`Ideal.span (binomSet R rules₁) ≤ Ideal.span (binomSet R rules₂)` (without needing any monomial
order). -/
theorem span_binomSet_le_of_binomReduce
    {rules₁ rules₂ : List ((Fin d → ℕ) × (Fin d → ℕ))} {fuel : ℕ}
    (h : ∀ p ∈ rules₁, binomReduce fuel rules₂ p.1 = binomReduce fuel rules₂ p.2) :
    Ideal.span (binomSet R rules₁) ≤ Ideal.span (binomSet R rules₂) := by
  rw [Ideal.span_le]
  rintro _ ⟨p, hp, rfl⟩
  have h1 := monomial_sub_binomReduce_mem_span (R := R) fuel rules₂ p.1
  have h2 := monomial_sub_binomReduce_mem_span (R := R) fuel rules₂ p.2
  rw [← h p hp] at h2
  simpa [binomPoly_def, toExp] using Ideal.sub_mem _ h1 h2

/-- **Ideal equality from mutual fueled binomial reduction**: if every rule of `rules₁` joins under
`binomReduce fuel₁ rules₂` and every rule of `rules₂` joins under `binomReduce fuel₂ rules₁`, then
`binomSet R rules₁` and `binomSet R rules₂` generate the exact same ideal over any commutative ring
`R`. -/
theorem span_binomSet_eq_of_binomReduce
    {rules₁ rules₂ : List ((Fin d → ℕ) × (Fin d → ℕ))} {fuel₁ fuel₂ : ℕ}
    (h₁₂ : ∀ p ∈ rules₁, binomReduce fuel₁ rules₂ p.1 = binomReduce fuel₁ rules₂ p.2)
    (h₂₁ : ∀ p ∈ rules₂, binomReduce fuel₂ rules₁ p.1 = binomReduce fuel₂ rules₁ p.2) :
    Ideal.span (binomSet R rules₁) = Ideal.span (binomSet R rules₂) :=
  le_antisymm (span_binomSet_le_of_binomReduce h₁₂) (span_binomSet_le_of_binomReduce h₂₁)

variable {m : MonomialOrder (Fin d)}

private lemma binomStep_lt {rules : List ((Fin d → ℕ) × (Fin d → ℕ))}
    (hrules : ∀ p ∈ rules, toExp p.2 ≺[m] toExp p.1)
    {e e' : Fin d → ℕ} (h : binomStep rules e = some e') : toExp e' ≺[m] toExp e := by
  obtain ⟨p, hp, hle, rfl⟩ := exists_mem_of_binomStep_eq_some h
  have h1 : toExp e - toExp p.1 + toExp p.1 = toExp e := tsub_add_cancel_of_le (fun i ↦ hle i)
  have h2 : toExp (fun i ↦ e i - p.1 i + p.2 i) = toExp e - toExp p.1 + toExp p.2 := by
    ext i; simp [toExp]
  calc m.toSyn (toExp (fun i ↦ e i - p.1 i + p.2 i))
      = m.toSyn (toExp e - toExp p.1) + m.toSyn (toExp p.2) := by rw [h2, map_add]
    _ < m.toSyn (toExp e - toExp p.1) + m.toSyn (toExp p.1) := by gcongr; exact hrules p hp
    _ = m.toSyn (toExp e) := by rw [← map_add, h1]

private lemma binomReduce_eq_or_lt {rules : List ((Fin d → ℕ) × (Fin d → ℕ))}
    (hrules : ∀ p ∈ rules, toExp p.2 ≺[m] toExp p.1) (fuel : ℕ) (e : Fin d → ℕ) :
    binomReduce fuel rules e = e ∨ toExp (binomReduce fuel rules e) ≺[m] toExp e := by
  induction fuel generalizing e with
  | zero => exact .inl rfl
  | succ fuel' ih =>
    rw [binomReduce_succ]
    rcases hstep : binomStep rules e with _ | e'
    · exact .inl rfl
    · dsimp only
      right
      have hlt := binomStep_lt hrules hstep
      rcases ih e' with heq | hlt'
      · rwa [heq]
      · exact hlt'.trans hlt

private lemma binomReduce_le {rules : List ((Fin d → ℕ) × (Fin d → ℕ))}
    (hrules : ∀ p ∈ rules, toExp p.2 ≺[m] toExp p.1) (fuel : ℕ) (e : Fin d → ℕ) :
    toExp (binomReduce fuel rules e) ≼[m] toExp e := by
  rcases binomReduce_eq_or_lt hrules fuel e with heq | hlt
  · rw [heq]
  · exact hlt.le

private lemma degree_and_monic_binomPoly [Nontrivial R] {p : (Fin d → ℕ) × (Fin d → ℕ)}
    (hp : toExp p.2 ≺[m] toExp p.1) :
    m.degree (binomPoly R p) = toExp p.1 ∧ m.Monic (binomPoly R p) ∧ binomPoly R p ≠ 0 := by
  obtain ⟨hdeg, hmon⟩ := degree_and_monic_sub_monomial_one (R := R) hp
  exact ⟨hdeg, hmon, hmon.ne_zero⟩

/-- **Standard representation of binomial reduction**: if every rule `p ∈ rules` is oriented with
`p.2 ≺[m] p.1`, then for every `fuel : ℕ` and `e : Fin d → ℕ` over any commutative ring `R`,
`X ^ e - X ^ (binomReduce fuel rules e)` has remainder `0` on `m`-division by `binomSet R rules`. -/
theorem isRemainder_monomial_sub_binomReduce {rules : List ((Fin d → ℕ) × (Fin d → ℕ))}
    (hrules : ∀ p ∈ rules,
      Finsupp.equivFunOnFinite.symm p.2 ≺[m] Finsupp.equivFunOnFinite.symm p.1)
    (fuel : ℕ) (e : Fin d → ℕ) :
    m.IsRemainder
      (monomial (Finsupp.equivFunOnFinite.symm e) (1 : R) -
        monomial (Finsupp.equivFunOnFinite.symm (binomReduce fuel rules e)) 1)
      (binomSet R rules) 0 := by
  change m.IsRemainder (monomial (toExp e) (1 : R) -
    monomial (toExp (binomReduce fuel rules e)) 1) (binomSet R rules) 0
  rcases subsingleton_or_nontrivial R with _ | _
  · rw [Subsingleton.elim (monomial (toExp e) (1 : R) -
      monomial (toExp (binomReduce fuel rules e)) 1) 0]
    exact isRemainder_zero_left_iff.2 rfl
  induction fuel generalizing e with
  | zero => simp
  | succ fuel' ih =>
    rw [binomReduce_succ]
    rcases hstep : binomStep rules e with _ | e'
    · simp
    · dsimp only
      obtain ⟨p, hp, hle, rfl⟩ := exists_mem_of_binomStep_eq_some hstep
      set r := binomReduce fuel' rules fun i ↦ e i - p.1 i + p.2 i
      set f := monomial (toExp e) (1 : R) - monomial (toExp r) 1
      set q := monomial (toExp e - toExp p.1) (1 : R)
      have hf_sub : f - q * binomPoly R p =
          monomial (toExp fun i ↦ e i - p.1 i + p.2 i) 1 - monomial (toExp r) 1 := by
        rw [← monomial_sub_binomStep_eq_mul hle]; dsimp only [f]; abel
      have hr_lt : toExp r ≺[m] toExp e :=
        (binomReduce_le hrules fuel' _).trans_lt (binomStep_lt hrules hstep)
      obtain ⟨hf_deg, hf_mon⟩ := degree_and_monic_sub_monomial_one (R := R) hr_lt
      obtain ⟨hp_deg, _, hp_ne⟩ := degree_and_monic_binomPoly (R := R) (hrules p hp)
      have hq_ne : q ≠ 0 := by simp [q]
      refine IsRemainder.zero_of_sub_mul ⟨p, hp, rfl⟩ (hf_sub ▸ ih _) ?_
      rw [map_add]
      refine (toWithBotSyn_withBotDegree_add_le_iff hp_ne hq_ne hf_mon.ne_zero).2 ?_
      rw [← map_add, hp_deg, hf_deg, degree_monomial_one, add_tsub_cancel_of_le (fun i ↦ hle i)]

/-- **Certified remainder of a monomial under fueled binomial reduction**: if every rule `p ∈ rules`
is oriented with `p.2 ≺[m] p.1` and `r := binomReduce fuel rules e` satisfies
`binomIrreducible rules r = true`, then `monomial (Finsupp.equivFunOnFinite.symm r) 1` is an
`m`-remainder of `monomial (Finsupp.equivFunOnFinite.symm e) 1` modulo `binomSet R rules`. -/
theorem isRemainder_monomial_binomReduce {rules : List ((Fin d → ℕ) × (Fin d → ℕ))}
    {fuel : ℕ} {e : Fin d → ℕ}
    (hrules : ∀ p ∈ rules,
      Finsupp.equivFunOnFinite.symm p.2 ≺[m] Finsupp.equivFunOnFinite.symm p.1)
    (hirr : binomIrreducible rules (binomReduce fuel rules e) = true) :
    m.IsRemainder (monomial (Finsupp.equivFunOnFinite.symm e) (1 : R)) (binomSet R rules)
      (monomial (Finsupp.equivFunOnFinite.symm (binomReduce fuel rules e)) 1) := by
  change m.IsRemainder (monomial (toExp e) (1 : R)) (binomSet R rules)
    (monomial (toExp (binomReduce fuel rules e)) 1)
  rcases subsingleton_or_nontrivial R with _ | _
  · rw [Subsingleton.elim (monomial (toExp e) (1 : R)) 0,
      Subsingleton.elim (monomial (toExp (binomReduce fuel rules e)) (1 : R)) 0]
    exact isRemainder_zero_left_iff.2 rfl
  set r := binomReduce fuel rules e
  obtain ⟨g, hg, hdeg⟩ :=
    (isRemainder_monomial_sub_binomReduce (R := R) hrules fuel e).exists_linearCombination
  refine isRemainder_iff.2 ⟨⟨g, eq_add_of_sub_eq (by rwa [add_zero] at hg), fun b ↦ ?_⟩,
    fun c hc b hb _ ↦ ?_⟩
  · refine (hdeg b).trans ?_
    rw [(m.withBotDegree_eq_coe_degree_iff (monomial (toExp e) (1 : R))).2 (by simp),
      toWithBotSyn_apply_coe, degree_monomial_one]
    refine (m.toWithBotSyn_withBotDegree_le_toSyn_degree _).trans (WithBot.coe_le_coe.2 ?_)
    refine m.degree_sub_le.trans (sup_le ?_ ?_)
    · rw [degree_monomial_one]
    · rw [degree_monomial_one]; exact binomReduce_le hrules fuel e
  · have hc' := Finset.mem_singleton.1 (support_monomial_subset hc)
    subst hc'
    obtain ⟨p, hp, rfl⟩ := hb
    rw [(degree_and_monic_binomPoly (R := R) (hrules p hp)).1]
    exact fun hle ↦ binomIrreducible_eq_true_iff.1 hirr p hp (fun i ↦ hle i)

/-- **Certified binomial Buchberger criterion**: if every rule `p ∈ rules` is oriented with
`p.2 ≺[m] p.1` and for some `fuel : ℕ` every critical pair `(p₁, p₂)` in `rules` joins under
`binomReduce fuel rules`, then `binomSet R rules` is an `m`-Gröbner basis of
`Ideal.span (binomSet R rules)` over any commutative ring `R`. -/
theorem isGroebnerBasis_binomSet_of_sPoly_binomReduce {rules : List ((Fin d → ℕ) × (Fin d → ℕ))}
    {fuel : ℕ}
    (hrules : ∀ p ∈ rules,
      Finsupp.equivFunOnFinite.symm p.2 ≺[m] Finsupp.equivFunOnFinite.symm p.1)
    (hjoin : ∀ p₁ ∈ rules, ∀ p₂ ∈ rules,
      binomReduce fuel rules (fun i ↦ max (p₁.1 i) (p₂.1 i) - p₁.1 i + p₁.2 i) =
        binomReduce fuel rules (fun i ↦ max (p₁.1 i) (p₂.1 i) - p₂.1 i + p₂.2 i)) :
    m.IsGroebnerBasis (binomSet R rules) (Ideal.span (binomSet R rules)) := by
  classical
  rcases subsingleton_or_nontrivial R with _ | _
  · refine isGroebnerBasis_iff.2 ⟨Ideal.subset_span, ?_⟩
    apply le_antisymm <;>
      · rw [Ideal.span_le]; rintro p -; rw [Subsingleton.elim p 0]; exact Ideal.zero_mem _
  have hunit : ∀ b ∈ binomSet R rules, b ≠ 0 → IsUnit (m.leadingCoeff b) := by
    rintro _ ⟨p, hp, rfl⟩ _
    rw [(degree_and_monic_binomPoly (R := R) (hrules p hp)).2.1.leadingCoeff_eq_one]
    exact isUnit_one
  refine isGroebnerBasis_span_of_isRemainder_sPolynomial_zero hunit ?_
  rintro _ ⟨p₁, hp₁, rfl⟩ _ ⟨p₂, hp₂, rfl⟩
  obtain ⟨hdeg₁, hmon₁, _⟩ := degree_and_monic_binomPoly (R := R) (hrules p₁ hp₁)
  obtain ⟨hdeg₂, hmon₂, _⟩ := degree_and_monic_binomPoly (R := R) (hrules p₂ hp₂)
  let e₁ : Fin d → ℕ := fun i ↦ max (p₁.1 i) (p₂.1 i) - p₁.1 i + p₁.2 i
  let e₂ : Fin d → ℕ := fun i ↦ max (p₁.1 i) (p₂.1 i) - p₂.1 i + p₂.2 i
  have hsPoly : m.sPolynomial (binomPoly R p₁) (binomPoly R p₂) =
      monomial (toExp e₂) 1 - monomial (toExp e₁) 1 := by
    set L := toExp p₁.1 ⊔ toExp p₂.1
    have hL₁ : L - toExp p₁.1 + toExp p₁.1 = L := tsub_add_cancel_of_le le_sup_left
    have hL₂ : L - toExp p₂.1 + toExp p₂.1 = L := tsub_add_cancel_of_le le_sup_right
    have he₁ : L - toExp p₁.1 + toExp p₁.2 = toExp e₁ := by ext i; simp [L, e₁, toExp]
    have he₂ : L - toExp p₂.1 + toExp p₂.2 = toExp e₂ := by ext i; simp [L, e₂, toExp]
    rw [sPolynomial_def, hdeg₁, hdeg₂, hmon₁.leadingCoeff_eq_one, hmon₂.leadingCoeff_eq_one,
      binomPoly_def, binomPoly_def]
    change monomial (L - toExp p₁.1) 1 * (monomial (toExp p₁.1) 1 - monomial (toExp p₁.2) 1) -
      monomial (L - toExp p₂.1) 1 * (monomial (toExp p₂.1) 1 - monomial (toExp p₂.2) 1) = _
    rw [mul_sub, mul_sub, monomial_mul_monomial, monomial_mul_monomial, monomial_mul_monomial,
      monomial_mul_monomial, one_mul, hL₁, hL₂, he₁, he₂]
    abel
  rw [hsPoly]
  rcases eq_or_ne e₁ e₂ with heq | hne; · simp [heq]
  have hα_ne : toExp e₂ ≠ toExp e₁ :=
    fun h ↦ hne (Finsupp.equivFunOnFinite.symm.injective h).symm
  set w := binomReduce fuel rules e₁
  have hw_eq : w = binomReduce fuel rules e₂ := hjoin p₁ hp₁ p₂ hp₂
  have hr₁ : m.IsRemainder (monomial (toExp e₁) (1 : R) - monomial (toExp w) 1)
      (binomSet R rules) 0 :=
    isRemainder_monomial_sub_binomReduce (R := R) hrules fuel e₁
  have hr₂ : m.IsRemainder (monomial (toExp e₂) (1 : R) - monomial (toExp w) 1)
      (binomSet R rules) 0 := by
    rw [hw_eq]
    exact isRemainder_monomial_sub_binomReduce (R := R) hrules fuel e₂
  obtain ⟨g₁, hg₁, hdeg_g₁⟩ := hr₁.exists_linearCombination
  obtain ⟨g₂, hg₂, hdeg_g₂⟩ := hr₂.exists_linearCombination
  rw [add_zero] at hg₁ hg₂
  set diff := monomial (toExp e₂) (1 : R) - monomial (toExp e₁) 1
  have hdiff_ne : diff ≠ 0 := fun h0 ↦ by
    have hc : diff.coeff (toExp e₂) = 0 := by simp [h0]
    simp [diff, coeff_monomial, hne.symm] at hc
  have hdiff_deg : m.toSyn (m.degree diff) = m.toSyn (toExp e₂) ⊔ m.toSyn (toExp e₁) := by
    have hm₂ : m.degree (monomial (toExp e₂) (1 : R)) = toExp e₂ := degree_monomial_one m _
    have hm₁ : m.degree (-monomial (toExp e₁) (1 : R)) = toExp e₁ := by
      rw [m.degree_neg, degree_monomial_one]
    have h := m.degree_add_of_ne (f := monomial (toExp e₂) (1 : R))
      (g := -monomial (toExp e₁) (1 : R)) (by rwa [hm₂, hm₁])
    simpa [diff, sub_eq_add_neg, hm₂, hm₁] using h
  have hdiff_wdeg : m.toWithBotSyn (m.withBotDegree diff) =
      ↑(m.toSyn (toExp e₂) ⊔ m.toSyn (toExp e₁)) := by
    rw [(m.withBotDegree_eq_coe_degree_iff diff).2 hdiff_ne, toWithBotSyn_apply_coe, hdiff_deg]
  have hw_le (x : Fin d → ℕ) (hx : toExp w ≼[m] toExp x) :
      m.toWithBotSyn (m.withBotDegree (monomial (toExp x) (1 : R) - monomial (toExp w) 1)) ≤
        ↑(m.toSyn (toExp x)) := by
    refine (m.toWithBotSyn_withBotDegree_le_toSyn_degree _).trans (WithBot.coe_le_coe.2 ?_)
    refine m.degree_sub_le.trans (sup_le ?_ ?_)
    · rw [degree_monomial_one]
    · rwa [degree_monomial_one]
  refine isRemainder_iff.2 ⟨⟨g₂ - g₁, ?_, fun b ↦ ?_⟩, by simp⟩
  · rw [add_zero, map_sub, ← hg₂, ← hg₁]; dsimp only [diff]; abel
  · rw [FunLike.coe_sub, Pi.sub_apply, sub_eq_add_neg]
    refine (add_le_add_right (m.withBotDegree_add_le _ _) _).trans ?_
    rw [m.withBotDegree_neg, ← max_add_add_left, hdiff_wdeg, WithBot.coe_sup]
    exact sup_le_sup
      ((hdeg_g₂ b).trans (hw_le e₂ (hw_eq ▸ binomReduce_le hrules fuel e₂)))
      ((hdeg_g₁ b).trans (hw_le e₁ (binomReduce_le hrules fuel e₁)))

end BinomialTheorems

section TwistedCubicWitness

/-- The four `degLex`-oriented binomial rules of the twisted cubic curve `(t, t^2, t^3)` in
`Fin 3 → ℕ`: `x_0^2 - x_1`, `x_0 x_1 - x_2`, `x_0 x_2 - x_1^2`, and `x_1^3 - x_2^2`. -/
def twistedCubicRules : List ((Fin 3 → ℕ) × (Fin 3 → ℕ)) :=
  [ (![2, 0, 0], ![0, 1, 0]),
    (![1, 1, 0], ![0, 0, 1]),
    (![1, 0, 1], ![0, 2, 0]),
    (![0, 3, 0], ![0, 0, 2]) ]

theorem twistedCubicRules_def :
    twistedCubicRules =
      [ (![2, 0, 0], ![0, 1, 0]),
        (![1, 1, 0], ![0, 0, 1]),
        (![1, 0, 1], ![0, 2, 0]),
        (![0, 3, 0], ![0, 0, 2]) ] := rfl

/-- Concrete benchmark for `isGroebnerBasis_binomSet_of_sPoly_binomReduce` and
`span_binomSet_eq_of_binomReduce`: over *every* commutative ring `R`, `binomSet R twistedCubicRules`
is a `degLex`-Gröbner basis of the twisted cubic ideal generated by the two defining graph binomials
`x_0^2 - x_1` and `x_0 x_1 - x_2`. -/
theorem isGroebnerBasis_twistedCubicRules (R : Type*) [CommRing R] :
    let initRules : List ((Fin 3 → ℕ) × (Fin 3 → ℕ)) :=
      [(![2, 0, 0], ![0, 1, 0]), (![1, 1, 0], ![0, 0, 1])]
    Ideal.span (binomSet R twistedCubicRules) = Ideal.span (binomSet R initRules) ∧
      MonomialOrder.degLex.IsGroebnerBasis (binomSet R twistedCubicRules)
        (Ideal.span (binomSet R initRules)) := by
  intro initRules
  have helim : Ideal.span (binomSet R twistedCubicRules) = Ideal.span (binomSet R initRules) := by
    rw [← span_binomSet_map_swap R initRules]
    refine span_binomSet_eq_of_binomReduce (fuel₁ := 4) (fuel₂ := 1) ?_ ?_
    · rintro p hp
      simp only [twistedCubicRules, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl <;> funext i <;> fin_cases i <;> decide
    · rintro p hp
      simp only [initRules, List.map, Prod.swap, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> funext i <;> fin_cases i <;> decide
  refine ⟨helim, helim ▸ isGroebnerBasis_binomSet_of_sPoly_binomReduce (fuel := 3) ?_ ?_⟩
  · rintro p hp
    simp only [twistedCubicRules, List.mem_cons, List.not_mem_nil, or_false] at hp
    have hdeg3 (e : Fin 3 → ℕ) :
        (Finsupp.equivFunOnFinite.symm e).degree = e 0 + e 1 + e 2 := by
      rw [Finsupp.degree_eq_weight_one, Finsupp.weight_apply,
        Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
      simp [Fin.sum_univ_three, add_assoc]
    rcases hp with rfl | rfl | rfl | rfl
    · rw [MonomialOrder.degLex_lt_iff, Finsupp.DegLex.lt_iff]; left; simp [hdeg3]
    · rw [MonomialOrder.degLex_lt_iff, Finsupp.DegLex.lt_iff]; left; simp [hdeg3]
    · rw [MonomialOrder.degLex_lt_iff, Finsupp.DegLex.lt_iff]
      right
      refine ⟨by simp [hdeg3],
        Finsupp.Lex.lt_iff.2 ⟨0, fun j hj ↦ absurd hj (Fin.not_lt_zero j), ?_⟩⟩
      simp
    · rw [MonomialOrder.degLex_lt_iff, Finsupp.DegLex.lt_iff]; left; simp [hdeg3]
  · rintro p₁ hp₁ p₂ hp₂
    simp only [twistedCubicRules, List.mem_cons, List.not_mem_nil, or_false] at hp₁ hp₂
    rcases hp₁ with rfl | rfl | rfl | rfl <;>
      rcases hp₂ with rfl | rfl | rfl | rfl <;>
      funext i <;> fin_cases i <;> decide

end TwistedCubicWitness

end BinomialReduction

end MonomialOrder
