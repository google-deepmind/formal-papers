module

public import TauCeti.RingTheory.MvPolynomial.Groebner.Buchberger
public import TauCeti.RingTheory.MvPolynomial.Groebner.Reduced

import Mathlib.Data.Finsupp.PWO

/-!
# Standard-Representation Combinators, Buchberger's First Criterion, and Minimal Gröbner Bases

Combinators for standard representations (`MonomialOrder.IsRemainder _ _ 0`), Buchberger's first
criterion for S-polynomials with coprime leading monomials, and minimal Gröbner bases (pruning
redundant generators, invariance of leading exponents and cardinality, relation to reduced Gröbner
bases, and concrete witnesses over `ℚ`), built on `TauCeti.RingTheory.MvPolynomial.Groebner`.

## Main declarations

- `MonomialOrder.IsRemainder.zero_mono`, `MonomialOrder.IsRemainder.zero_of_eq_finset_sum`,
  `MonomialOrder.IsRemainder.zero_of_mul_mem`,
  `MonomialOrder.IsRemainder.zero_of_monomial_mul_mem`,
  `MonomialOrder.IsRemainder.zero_of_sub_mul`,
  `MonomialOrder.IsRemainder.zero_of_sub_mul_of_isUnit`: standard-representation combinators.
- `MonomialOrder.isRemainder_sPolynomial_zero_of_disjoint_support`,
  `MonomialOrder.isRemainder_sPolynomial_zero_of_disjoint_support_of_mem`,
  `MonomialOrder.isGroebnerBasis_span_of_isRemainder_sPolynomial_zero_of_not_disjoint`,
  `MonomialOrder.isGroebnerBasis_span_range_of_lt`,
  `MonomialOrder.isGroebnerBasis_span_of_pairwise_disjoint_support`: Buchberger's first criterion.
- `MonomialOrder.IsMinimalGroebnerBasis`, `MonomialOrder.isMinimalGroebnerBasis_iff`,
  `MonomialOrder.IsGroebnerBasis.sdiff_of_forall_exists_degree_le`,
  `MonomialOrder.IsGroebnerBasis.erase_of_degree_le`,
  `MonomialOrder.IsMinimalGroebnerBasis.image_degree_eq`,
  `MonomialOrder.IsMinimalGroebnerBasis.ncard_eq`,
  `MonomialOrder.IsReducedGroebnerBasis.isMinimalGroebnerBasis`: minimal Gröbner bases.
- `MonomialOrder.isMinimalGroebnerBasis_witness_pair_X`,
  `MonomialOrder.isGroebnerBasis_and_not_isMinimalGroebnerBasis_witness`,
  `MonomialOrder.isMinimalGroebnerBasis_and_not_isReducedGroebnerBasis_witness`: concrete
  non-vacuity and sharpness witnesses over `MvPolynomial (Fin 2) ℚ`.
-/

@[expose] public section

namespace MonomialOrder

open MvPolynomial
open scoped MonomialOrder

/-! ### 1. Standard-representation reduction combinators -/

section StandardRepCommSemiring

variable {σ R : Type*} [CommSemiring R] {m : MonomialOrder σ}
  {f g q : MvPolynomial σ R} {G G' : Set (MvPolynomial σ R)}

/-- Enlarging the divisor set preserves having remainder `0`. -/
theorem IsRemainder.zero_mono (h : m.IsRemainder f G 0) (hGG' : G ⊆ G') :
    m.IsRemainder f G' 0 := by
  classical
  obtain ⟨c, hfc, hdeg⟩ := h.exists_linearCombination
  refine isRemainder_iff.2 ⟨⟨c.mapDomain (Set.inclusion hGG'), ?_, fun b ↦ ?_⟩, by simp⟩
  · rwa [Finsupp.linearCombination_mapDomain]
  · by_cases hb : (b : MvPolynomial σ R) ∈ G
    · have hmap : c.mapDomain (Set.inclusion hGG') b = c ⟨b, hb⟩ := by
        simpa using Finsupp.mapDomain_apply_of_injective (Set.inclusion_injective hGG') c ⟨b, hb⟩
      simpa [hmap] using hdeg ⟨b, hb⟩
    · have hnot : b ∉ Set.range (Set.inclusion hGG') := by
        rintro ⟨⟨x, hx⟩, hxb⟩; exact hb (congrArg Subtype.val hxb ▸ hx)
      simp [Finsupp.mapDomain_of_notMem_range c b hnot]

private theorem exists_linearCombination_of_finset_sum {ι : Type*} {d : WithBot m.syn}
    (s : Finset ι) (q g : ι → MvPolynomial σ R) (hg : ∀ i ∈ s, g i ∈ G)
    (hdeg : ∀ i ∈ s, m.toWithBotSyn (m.withBotDegree (g i) + m.withBotDegree (q i)) ≤ d) :
    ∃ c : G →₀ MvPolynomial σ R,
      (∑ i ∈ s, q i * g i) =
        Finsupp.linearCombination _ (fun b : G ↦ (b : MvPolynomial σ R)) c ∧
      ∀ b : G, m.toWithBotSyn (m.withBotDegree (b : MvPolynomial σ R)) +
        m.toWithBotSyn (m.withBotDegree (c b)) ≤ d := by
  classical
  induction s using Finset.induction with
  | empty => exact ⟨0, by simp, by simp⟩
  | insert a s ha ih =>
    obtain ⟨c, hcs, hdegc⟩ := ih (fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))
      (fun i hi ↦ hdeg i (Finset.mem_insert_of_mem hi))
    refine ⟨Finsupp.single ⟨g a, hg a (Finset.mem_insert_self a s)⟩ (q a) + c, ?_, fun b ↦ ?_⟩
    · rw [Finset.sum_insert ha, map_add, Finsupp.linearCombination_single, smul_eq_mul, hcs]
    · refine (add_le_add_right (m.withBotDegree_add_le _ _) _).trans ?_
      rw [← max_add_add_left]; refine max_le ?_ (hdegc b); rw [Finsupp.single_apply]
      split_ifs with h
      · subst h; simpa [map_add] using hdeg a (Finset.mem_insert_self a s)
      · simp

/-- **Standard representation from a finite sum.** If `f = ∑ i ∈ s, q i * g i` with `g i ∈ G` and
`deg (g i) + deg (q i) ≤ deg f` (in `WithBot`) for every `i ∈ s`, then `0` is a remainder of `f`
on division by `G`. -/
theorem IsRemainder.zero_of_eq_finset_sum {ι : Type*} (s : Finset ι)
    (q g : ι → MvPolynomial σ R) (hg : ∀ i ∈ s, g i ∈ G) (hf : f = ∑ i ∈ s, q i * g i)
    (hdeg : ∀ i ∈ s, m.toWithBotSyn (m.withBotDegree (g i) + m.withBotDegree (q i)) ≤
      m.toWithBotSyn (m.withBotDegree f)) : m.IsRemainder f G 0 := by
  obtain ⟨c, hcs, hdegc⟩ := exists_linearCombination_of_finset_sum s q g hg hdeg
  exact isRemainder_iff.2 ⟨⟨c, by rw [hf, hcs, add_zero], hdegc⟩, by simp⟩

/-- If `g ∈ G` and `deg g + deg q ≤ deg (q * g)` in `WithBot`, then `q * g` has remainder `0` on
division by `G`. -/
theorem IsRemainder.zero_of_mul_mem_of_degree_le (hg : g ∈ G)
    (hdeg : m.toWithBotSyn (m.withBotDegree g + m.withBotDegree q) ≤
      m.toWithBotSyn (m.withBotDegree (q * g))) : m.IsRemainder (q * g) G 0 :=
  zero_of_eq_finset_sum ({()} : Finset Unit) (fun _ ↦ q) (fun _ ↦ g)
    (fun _ _ ↦ hg) (by simp) (fun _ _ ↦ hdeg)

/-- If `g ∈ G` has a unit leading coefficient whenever `g ≠ 0`, then any polynomial multiple
`q * g` has remainder `0` on division by `G`. -/
theorem IsRemainder.zero_of_mul_mem (hg : g ∈ G) (hu : g ≠ 0 → IsUnit (m.leadingCoeff g))
    (q : MvPolynomial σ R) : m.IsRemainder (q * g) G 0 := by
  rcases eq_or_ne g 0 with rfl | hg0
  · simp
  · refine zero_of_mul_mem_of_degree_le hg ?_
    rw [m.withBotDegree_mul_of_right_mem_nonZeroDivisors (hu hg0).mem_nonZeroDivisors, add_comm]

/-- Over a commutative semiring without zero divisors, every polynomial multiple `q * g` of a
generator `g ∈ G` has remainder `0` on division by `G`. -/
theorem IsRemainder.zero_of_mul_mem_of_noZeroDivisors [NoZeroDivisors R] (hg : g ∈ G)
    (q : MvPolynomial σ R) : m.IsRemainder (q * g) G 0 :=
  zero_of_mul_mem_of_degree_le hg (by rw [m.withBotDegree_mul, add_comm])

/-- If `g ∈ G` and `c` is a non-zero-divisor whenever `c ≠ 0`, then `monomial a c * g` has
remainder `0` on division by `G`, without any hypothesis on the leading coefficient of `g`. -/
theorem IsRemainder.zero_of_monomial_mul_mem (hg : g ∈ G) (a : σ →₀ ℕ) {c : R}
    (hc : c ≠ 0 → c ∈ nonZeroDivisors R) : m.IsRemainder (monomial a c * g) G 0 := by
  rcases eq_or_ne c 0 with rfl | hc0
  · simp
  · refine zero_of_mul_mem_of_degree_le hg ?_
    have hreg : m.leadingCoeff (monomial a c) ∈ nonZeroDivisors R := by
      simpa [m.leadingCoeff_monomial] using hc hc0
    rw [m.withBotDegree_mul_of_left_mem_nonZeroDivisors hreg, add_comm]

/-- Every element of `G` has remainder `0` on division by `G`. -/
theorem IsRemainder.zero_of_mem (hg : g ∈ G) : m.IsRemainder g G 0 := by
  simpa using zero_of_monomial_mul_mem (m := m) hg 0 (c := (1 : R))
    (fun _ ↦ Submonoid.one_mem (nonZeroDivisors R))

end StandardRepCommSemiring

section StandardRepCommRing

variable {σ R : Type*} [CommRing R] {m : MonomialOrder σ}
  {f g q : MvPolynomial σ R} {G : Set (MvPolynomial σ R)}

/-- Negation preserves having remainder `0`. -/
theorem IsRemainder.zero_neg (h : m.IsRemainder f G 0) : m.IsRemainder (-f) G 0 := by
  obtain ⟨c, hfc, hdeg⟩ := h.exists_linearCombination
  refine isRemainder_iff.2 ⟨⟨-c, ?_, fun b ↦ ?_⟩, by simp⟩
  · rw [add_zero] at hfc ⊢; rw [map_neg, hfc]
  · simpa [m.withBotDegree_neg] using hdeg b

/-- **One-step reduction combinator.** If `g ∈ G`, `f - q * g` has remainder `0` modulo `G`, and
`deg g + deg q ≤ deg f` in `WithBot`, then `f` has remainder `0` modulo `G`. -/
theorem IsRemainder.zero_of_sub_mul (hg : g ∈ G) (hr : m.IsRemainder (f - q * g) G 0)
    (hdeg : m.toWithBotSyn (m.withBotDegree g + m.withBotDegree q) ≤
      m.toWithBotSyn (m.withBotDegree f)) : m.IsRemainder f G 0 := by
  classical
  have hqg : m.toWithBotSyn (m.withBotDegree (q * g)) ≤ m.toWithBotSyn (m.withBotDegree f) :=
    (m.toWithBotSyn_withBotDegree_mul_le q g).trans (by simpa [map_add, add_comm] using hdeg)
  have hsub : m.toWithBotSyn (m.withBotDegree (f - q * g)) ≤
      m.toWithBotSyn (m.withBotDegree f) := by
    rw [sub_eq_add_neg]
    exact (m.withBotDegree_add_le f (-(q * g))).trans (max_le le_rfl (by rwa [m.withBotDegree_neg]))
  obtain ⟨c, hfc, hdegc⟩ := hr.exists_linearCombination
  refine isRemainder_iff.2 ⟨⟨c + Finsupp.single ⟨g, hg⟩ q, ?_, fun b ↦ ?_⟩, by simp⟩
  · rw [add_zero] at hfc ⊢
    rw [map_add, Finsupp.linearCombination_single, smul_eq_mul, ← hfc, sub_add_cancel]
  · refine (add_le_add_right (m.withBotDegree_add_le _ _) _).trans ?_
    rw [← max_add_add_left]; refine max_le ((hdegc b).trans hsub) ?_; rw [Finsupp.single_apply]
    split_ifs with h
    · subst h; simpa [map_add] using hdeg
    · simp

/-- One-step reduction combinator using `deg (q * g) ≤ deg f` when `g` has unit leading
coefficient whenever `g ≠ 0`. -/
theorem IsRemainder.zero_of_sub_mul_of_isUnit (hg : g ∈ G)
    (hu : g ≠ 0 → IsUnit (m.leadingCoeff g)) (hr : m.IsRemainder (f - q * g) G 0)
    (hdeg : m.toWithBotSyn (m.withBotDegree (q * g)) ≤ m.toWithBotSyn (m.withBotDegree f)) :
    m.IsRemainder f G 0 := by
  rcases eq_or_ne g 0 with rfl | hg0; · simpa using hr
  refine zero_of_sub_mul hg hr ?_
  rwa [add_comm, ← m.withBotDegree_mul_of_right_mem_nonZeroDivisors (hu hg0).mem_nonZeroDivisors]

/-- One-step reduction combinator over a ring without zero divisors using `deg (q * g) ≤ deg f`. -/
theorem IsRemainder.zero_of_sub_mul_of_noZeroDivisors [NoZeroDivisors R] (hg : g ∈ G)
    (hr : m.IsRemainder (f - q * g) G 0)
    (hdeg : m.toWithBotSyn (m.withBotDegree (q * g)) ≤ m.toWithBotSyn (m.withBotDegree f)) :
    m.IsRemainder f G 0 :=
  zero_of_sub_mul hg hr (by rwa [add_comm, ← m.withBotDegree_mul])

/-- Swapping arguments in an S-polynomial preserves having remainder `0`. -/
theorem isRemainder_sPolynomial_zero_comm :
    m.IsRemainder (m.sPolynomial f g) G 0 ↔ m.IsRemainder (m.sPolynomial g f) G 0 :=
  ⟨fun h ↦ by rw [m.sPolynomial_antisymm]; exact h.zero_neg,
    fun h ↦ by rw [m.sPolynomial_antisymm]; exact h.zero_neg⟩

end StandardRepCommRing

/-! ### 2. Buchberger's first criterion (coprime leading monomials) -/

section BuchbergerFirstCriterion

variable {σ R : Type*} [CommRing R] {m : MonomialOrder σ}
  {f g : MvPolynomial σ R} {G : Set (MvPolynomial σ R)}

/-- **Buchberger's first criterion.** If `f` and `g` have unit leading coefficients (when nonzero)
and disjoint leading-monomial supports, then `m.sPolynomial f g` has remainder `0` on division by
`{f, g}`. -/
theorem isRemainder_sPolynomial_zero_of_disjoint_support
    (hf : f ≠ 0 → IsUnit (m.leadingCoeff f)) (hg : g ≠ 0 → IsUnit (m.leadingCoeff g))
    (hdisj : Disjoint (m.degree f).support (m.degree g).support) :
    m.IsRemainder (m.sPolynomial f g) ({f, g} : Set (MvPolynomial σ R)) 0 := by
  classical
  rcases eq_or_ne f 0 with rfl | hf0
  · simp [m.sPolynomial_left_zero]
  rcases eq_or_ne g 0 with rfl | hg0
  · simp [m.sPolynomial_right_zero]
  have hsup : m.degree f ⊔ m.degree g = m.degree f + m.degree g := by
    ext i; simp only [Finsupp.sup_apply, add_apply]
    by_cases hfi : i ∈ (m.degree f).support
    · simp [Finsupp.notMem_support_iff.1 (Finset.disjoint_left.1 hdisj hfi)]
    · simp [Finsupp.notMem_support_iff.1 hfi]
  set f' : MvPolynomial σ R := f - m.leadingTerm f
  set g' : MvPolynomial σ R := g - m.leadingTerm g
  have hsp : m.sPolynomial f g = (-g') * f + f' * g := by
    rw [m.sPolynomial_def, hsup, add_tsub_cancel_left, add_tsub_cancel_right]
    change m.leadingTerm g * f - m.leadingTerm f * g = _; dsimp only [f', g']; ring
  have hf'_lt : m.toWithBotSyn (m.withBotDegree f') < m.toWithBotSyn (m.withBotDegree f) :=
    m.withBotDegree_sub_lt hf0 (by simp [m.withBotDegree_leadingTerm])
      (by simp [leadingTerm, leadingCoeff])
  have hdeg1 : m.withBotDegree ((-g') * f) = m.withBotDegree f + m.withBotDegree (-g') := by
    rw [m.withBotDegree_mul_of_right_mem_nonZeroDivisors (hf hf0).mem_nonZeroDivisors, add_comm]
  have hdeg2 : m.withBotDegree (f' * g) = m.withBotDegree g + m.withBotDegree f' := by
    rw [m.withBotDegree_mul_of_right_mem_nonZeroDivisors (hg hg0).mem_nonZeroDivisors, add_comm]
  have hbound : m.toWithBotSyn (m.withBotDegree ((-g') * f)) ≤
        m.toWithBotSyn (m.withBotDegree ((-g') * f + f' * g)) ∧
      m.toWithBotSyn (m.withBotDegree (f' * g)) ≤
        m.toWithBotSyn (m.withBotDegree ((-g') * f + f' * g)) := by
    rcases eq_or_ne g' 0 with hg'0 | hg'0; · simp [hg'0]
    rcases eq_or_ne f' 0 with hf'0 | hf'0; · simp [hf'0]
    have hne : m.toWithBotSyn (m.withBotDegree ((-g') * f)) ≠
        m.toWithBotSyn (m.withBotDegree (f' * g)) := by
      intro heq
      have heq' : m.degree f + m.degree g' = m.degree g + m.degree f' := by
        have h1 : m.withBotDegree ((-g') * f) = ↑(m.degree f + m.degree g') := by
          rw [hdeg1, m.withBotDegree_neg, (m.withBotDegree_eq_coe_degree_iff f).2 hf0,
            (m.withBotDegree_eq_coe_degree_iff g').2 hg'0, ← WithBot.coe_add]
        have h2 : m.withBotDegree (f' * g) = ↑(m.degree g + m.degree f') := by
          rw [hdeg2, (m.withBotDegree_eq_coe_degree_iff g).2 hg0,
            (m.withBotDegree_eq_coe_degree_iff f').2 hf'0, ← WithBot.coe_add]
        exact WithBot.coe_injective (m.toWithBotSyn.injective (by rwa [h1, h2] at heq))
      have hle : m.degree f ≤ m.degree f' := fun i ↦ by
        by_cases hfi : i ∈ (m.degree f).support
        · have hgi : (m.degree g) i = 0 :=
            Finsupp.notMem_support_iff.1 (Finset.disjoint_left.1 hdisj hfi)
          have hi := congrArg (fun d : σ →₀ ℕ ↦ d i) heq'
          simp only [add_apply, hgi, zero_add] at hi
          exact hi ▸ Nat.le_add_right _ _
        · rw [Finsupp.notMem_support_iff.1 hfi]; exact Nat.zero_le _
      exact (m.toSyn_monotone hle).not_gt
        ((m.withBotDegree_lt_withBotDegree_iff_of_ne_zero f hf'0).1 hf'_lt)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [m.withBotDegree_add_of_right_lt hlt]; exact ⟨hlt.le, le_rfl⟩
    · rw [m.withBotDegree_add_of_lt hgt]; exact ⟨le_rfl, hgt.le⟩
  refine IsRemainder.zero_of_eq_finset_sum (Finset.univ : Finset Bool)
    (fun b ↦ match b with | true => -g' | false => f')
    (fun b ↦ match b with | true => f | false => g)
    (fun b _ ↦ by cases b <;> simp) (by simp [hsp, add_comm]) (fun b _ ↦ ?_)
  cases b
  · rw [hsp, ← hdeg2]; exact hbound.2
  · rw [hsp, ← hdeg1]; exact hbound.1

/-- Corollary of Buchberger's first criterion for two members `f, g ∈ G` with disjoint
leading-monomial supports. -/
theorem isRemainder_sPolynomial_zero_of_disjoint_support_of_mem (hfG : f ∈ G) (hgG : g ∈ G)
    (hf : f ≠ 0 → IsUnit (m.leadingCoeff f)) (hg : g ≠ 0 → IsUnit (m.leadingCoeff g))
    (hdisj : Disjoint (m.degree f).support (m.degree g).support) :
    m.IsRemainder (m.sPolynomial f g) G 0 :=
  (isRemainder_sPolynomial_zero_of_disjoint_support hf hg hdisj).zero_mono (Set.pair_subset hfG hgG)

/-- **Buchberger's criterion with the first criterion.** If the nonzero members of `G` have unit
leading coefficients, then `G` is a Gröbner basis of `Ideal.span G` provided `m.sPolynomial g₁ g₂`
has remainder `0` modulo `G` for all distinct `g₁, g₂ ∈ G` whose leading monomials are not
coprime. -/
theorem isGroebnerBasis_span_of_isRemainder_sPolynomial_zero_of_not_disjoint
    (hG : ∀ g ∈ G, g ≠ 0 → IsUnit (m.leadingCoeff g))
    (hS : ∀ g₁ ∈ G, ∀ g₂ ∈ G, g₁ ≠ g₂ →
      ¬ Disjoint (m.degree g₁).support (m.degree g₂).support →
      m.IsRemainder (m.sPolynomial g₁ g₂) G 0) :
    m.IsGroebnerBasis G (Ideal.span G) := by
  refine isGroebnerBasis_span_of_isRemainder_sPolynomial_zero hG fun g₁ hg₁ g₂ hg₂ ↦ ?_
  rcases eq_or_ne g₁ g₂ with rfl | hne; · simp
  by_cases hdisj : Disjoint (m.degree g₁).support (m.degree g₂).support
  · exact isRemainder_sPolynomial_zero_of_disjoint_support_of_mem hg₁ hg₂ (hG g₁ hg₁) (hG g₂ hg₂)
      hdisj
  · exact hS g₁ hg₁ g₂ hg₂ hne hdisj

/-- **Indexed Buchberger's criterion with symmetry and the first criterion.** For an indexed family
`g : ι → MvPolynomial σ R` over a linear order `ι` whose nonzero entries have unit leading
coefficients, `Set.range g` is a Gröbner basis of `Ideal.span (Set.range g)` provided
`m.sPolynomial (g i) (g j)` has remainder `0` modulo `Set.range g` for all `i < j` whose leading
monomials are not coprime. -/
theorem isGroebnerBasis_span_range_of_lt {ι : Type*} [LinearOrder ι]
    (g : ι → MvPolynomial σ R) (hg : ∀ i, g i ≠ 0 → IsUnit (m.leadingCoeff (g i)))
    (hS : ∀ i j, i < j →
      ¬ Disjoint (m.degree (g i)).support (m.degree (g j)).support →
      m.IsRemainder (m.sPolynomial (g i) (g j)) (Set.range g) 0) :
    m.IsGroebnerBasis (Set.range g) (Ideal.span (Set.range g)) := by
  refine isGroebnerBasis_span_of_isRemainder_sPolynomial_zero_of_not_disjoint ?_ ?_
  · rintro _ ⟨i, rfl⟩ hi; exact hg i hi
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hne hnd
    rcases lt_trichotomy i j with hij | rfl | hji
    · exact hS i j hij hnd
    · exact absurd rfl hne
    · exact isRemainder_sPolynomial_zero_comm.1 (hS j i hji fun h ↦ hnd h.symm)

/-- A set of polynomials with unit leading coefficients (when nonzero) and pairwise disjoint
leading-monomial supports is automatically a Gröbner basis of the ideal it generates. -/
theorem isGroebnerBasis_span_of_pairwise_disjoint_support
    (hG : ∀ g ∈ G, g ≠ 0 → IsUnit (m.leadingCoeff g))
    (hdisj : G.Pairwise fun g₁ g₂ ↦ Disjoint (m.degree g₁).support (m.degree g₂).support) :
    m.IsGroebnerBasis G (Ideal.span G) :=
  isGroebnerBasis_span_of_isRemainder_sPolynomial_zero_of_not_disjoint hG fun _ hg₁ _ hg₂ hne hnd ↦
    absurd (hdisj hg₁ hg₂ hne) hnd

end BuchbergerFirstCriterion

/-! ### 3. Minimal Gröbner bases -/

section MinimalCommSemiring

variable {σ R : Type*} [CommSemiring R]

/-- A subset `G` of an ideal `I` is a *minimal Gröbner basis* of `I` for the monomial order `m`
(Cox–Little–O'Shea, Chapter 2, §7, Definition 4) if `G` is a Gröbner basis of `I`, every member of
`G` is nonzero with leading coefficient `1`, and no leading monomial of one element of `G` divides
the leading monomial of another distinct element of `G`. -/
def IsMinimalGroebnerBasis (m : MonomialOrder σ) (G : Set (MvPolynomial σ R))
    (I : Ideal (MvPolynomial σ R)) : Prop :=
  m.IsGroebnerBasis G I ∧ (∀ g ∈ G, g ≠ 0 ∧ m.leadingCoeff g = 1) ∧
    ∀ g ∈ G, ∀ h ∈ G, g ≠ h → ¬ m.degree h ≤ m.degree g

variable {m : MonomialOrder σ} {G G₁ G₂ H : Set (MvPolynomial σ R)}
  {I : Ideal (MvPolynomial σ R)}

theorem isMinimalGroebnerBasis_iff :
    m.IsMinimalGroebnerBasis G I ↔ m.IsGroebnerBasis G I ∧
      (∀ g ∈ G, g ≠ 0 ∧ m.leadingCoeff g = 1) ∧
      ∀ g ∈ G, ∀ h ∈ G, g ≠ h → ¬ m.degree h ≤ m.degree g := Iff.rfl

theorem IsMinimalGroebnerBasis.isGroebnerBasis (h : m.IsMinimalGroebnerBasis G I) :
    m.IsGroebnerBasis G I := h.1

theorem IsMinimalGroebnerBasis.ne_zero_of_mem (h : m.IsMinimalGroebnerBasis G I)
    {g : MvPolynomial σ R} (hg : g ∈ G) : g ≠ 0 := (h.2.1 g hg).1

theorem IsMinimalGroebnerBasis.leadingCoeff_eq_one (h : m.IsMinimalGroebnerBasis G I)
    {g : MvPolynomial σ R} (hg : g ∈ G) : m.leadingCoeff g = 1 := (h.2.1 g hg).2

theorem IsMinimalGroebnerBasis.monic_of_mem (h : m.IsMinimalGroebnerBasis G I)
    {g : MvPolynomial σ R} (hg : g ∈ G) : m.Monic g := h.leadingCoeff_eq_one hg

theorem IsMinimalGroebnerBasis.not_degree_le (h : m.IsMinimalGroebnerBasis G I)
    {g g' : MvPolynomial σ R} (hg : g ∈ G) (hg' : g' ∈ G) (hne : g ≠ g') :
    ¬ m.degree g' ≤ m.degree g := h.2.2 g hg g' hg' hne

/-- In a minimal Gröbner basis, divisibility between leading monomials forces equality. -/
theorem IsMinimalGroebnerBasis.eq_of_degree_le (h : m.IsMinimalGroebnerBasis G I)
    {g g' : MvPolynomial σ R} (hg : g ∈ G) (hg' : g' ∈ G) (hle : m.degree g' ≤ m.degree g) :
    g = g' := by
  by_contra hne; exact h.not_degree_le hg hg' hne hle

/-- The leading-exponent map `m.degree` is injective on any minimal Gröbner basis. -/
theorem IsMinimalGroebnerBasis.injOn_degree (h : m.IsMinimalGroebnerBasis G I) :
    Set.InjOn m.degree G := fun _ hg _ hg' hdeg ↦ h.eq_of_degree_le hg hg' hdeg.ge

/-- The empty set is a minimal Gröbner basis of the zero ideal. -/
@[simp]
theorem isMinimalGroebnerBasis_empty (m : MonomialOrder σ) :
    m.IsMinimalGroebnerBasis (∅ : Set (MvPolynomial σ R)) ⊥ :=
  ⟨IsGroebnerBasis.mk (Set.empty_subset _) (by simp), by simp, by simp⟩

/-- A minimal Gröbner basis is empty if and only if its ideal is zero. -/
theorem IsMinimalGroebnerBasis.eq_empty_iff (hG : m.IsMinimalGroebnerBasis G I) :
    G = ∅ ↔ I = ⊥ := by
  refine ⟨fun h ↦ (Submodule.eq_bot_iff I).2 fun p hp ↦ by_contra fun hp0 ↦ ?_,
    fun h ↦ Set.eq_empty_of_forall_notMem fun g hg ↦
      hG.ne_zero_of_mem hg (by simpa [h] using hG.isGroebnerBasis.subset hg)⟩
  obtain ⟨g, hg, _⟩ := hG.isGroebnerBasis.exists_degree_le_degree hp hp0; simp [h] at hg

/-- In finitely many variables, every minimal Gröbner basis is finite by Dickson's lemma. -/
theorem IsMinimalGroebnerBasis.finite [Finite σ] (hG : m.IsMinimalGroebnerBasis G I) :
    G.Finite := by
  refine Set.Finite.of_finite_image (WellQuasiOrderedLE.finite_of_isAntichain ?_) hG.injOn_degree
  rintro _ ⟨g, hg, rfl⟩ _ ⟨g', hg', rfl⟩ hne hle
  exact hne (congrArg m.degree (hG.eq_of_degree_le hg' hg hle).symm)

/-- **Batch pruning of redundant generators.** Removing any subset `D` from a Gröbner basis `G`
such that every `g ∈ G ∩ D` has a remaining element `h ∈ G \ D` with unit leading coefficient and
`m.degree h ≤ m.degree g` yields a Gröbner basis `G \ D` of the same ideal. -/
theorem IsGroebnerBasis.sdiff_of_forall_exists_degree_le (hG : m.IsGroebnerBasis G I)
    {D : Set (MvPolynomial σ R)}
    (hD : ∀ g ∈ G, g ∈ D → ∃ h ∈ G \ D, IsUnit (m.leadingCoeff h) ∧ m.degree h ≤ m.degree g) :
    m.IsGroebnerBasis (G \ D) I := by
  refine IsGroebnerBasis.mk (Set.sdiff_subset.trans hG.subset) ?_
  rw [hG.span_leadingTerm_image]
  refine le_antisymm (Ideal.span_le.2 ?_) (Ideal.span_mono (Set.image_mono Set.sdiff_subset))
  rintro _ ⟨g, hg, rfl⟩
  by_cases hgD : g ∈ D
  · obtain ⟨h, hh, ⟨u, hu⟩, hhg⟩ := hD g hg hgD
    have hlt : m.leadingTerm g =
        monomial (m.degree g - m.degree h) (m.leadingCoeff g * ↑u⁻¹) * m.leadingTerm h := by
      simp [leadingTerm, monomial_mul_monomial, tsub_add_cancel_of_le hhg, mul_assoc, ← hu]
    rw [SetLike.mem_coe, hlt]; exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨h, hh, rfl⟩)
  · exact Ideal.subset_span ⟨g, ⟨hg, hgD⟩, rfl⟩

/-- **Single-generator pruning.** Removing a redundant generator `g` from a Gröbner basis `G`
preserves being a Gröbner basis of `I` whenever some other `h ∈ G` has unit leading coefficient
and `m.degree h ≤ m.degree g`. -/
theorem IsGroebnerBasis.erase_of_degree_le (hG : m.IsGroebnerBasis G I)
    {g h : MvPolynomial σ R} (hh : h ∈ G) (hne : h ≠ g) (hu : IsUnit (m.leadingCoeff h))
    (hle : m.degree h ≤ m.degree g) : m.IsGroebnerBasis (G \ {g}) I :=
  hG.sdiff_of_forall_exists_degree_le fun _ _ hg' ↦
    ⟨h, ⟨hh, hne⟩, hu, (Set.mem_singleton_iff.1 hg').symm ▸ hle⟩

/-- Every leading exponent of a minimal Gröbner basis of `I` occurs as the leading exponent of a
nonzero element of any Gröbner basis of `I`. -/
theorem IsMinimalGroebnerBasis.exists_degree_eq (hG : m.IsMinimalGroebnerBasis G I)
    (hH : m.IsGroebnerBasis H I) {g : MvPolynomial σ R} (hg : g ∈ G) :
    ∃ h ∈ H, h ≠ 0 ∧ m.degree h = m.degree g := by
  obtain ⟨h, hh, hh0, hhg⟩ := hH.exists_degree_le_degree
    (hG.isGroebnerBasis.subset hg) (hG.ne_zero_of_mem hg)
  obtain ⟨g', hg', _, hg'h⟩ := hG.isGroebnerBasis.exists_degree_le_degree (hH.subset hh) hh0
  have heq := hG.eq_of_degree_le hg hg' (hg'h.trans hhg); subst heq
  exact ⟨h, hh, hh0, le_antisymm hhg hg'h⟩

/-- The leading exponents of a minimal Gröbner basis of `I` are precisely the divisibility-minimal
elements among the leading exponents of nonzero elements of `I`. -/
theorem IsMinimalGroebnerBasis.image_degree_eq_minimal (hG : m.IsMinimalGroebnerBasis G I) :
    m.degree '' G = {a | Minimal (· ∈ m.degree '' {p | p ∈ I ∧ p ≠ 0}) a} := by
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨g, hg, rfl⟩
    refine ⟨⟨g, ⟨hG.isGroebnerBasis.subset hg, hG.ne_zero_of_mem hg⟩, rfl⟩, ?_⟩
    rintro _ ⟨p, ⟨hp, hp0⟩, rfl⟩ hpg
    obtain ⟨g', hg', _, hg'p⟩ := hG.isGroebnerBasis.exists_degree_le_degree hp hp0
    have heq := hG.eq_of_degree_le hg hg' (hg'p.trans hpg); subst heq; exact hg'p
  · rintro a ⟨⟨p, ⟨hp, hp0⟩, rfl⟩, hmin⟩
    obtain ⟨g, hg, hg0, hgp⟩ := hG.isGroebnerBasis.exists_degree_le_degree hp hp0
    exact ⟨g, hg, le_antisymm hgp (hmin ⟨g, ⟨hG.isGroebnerBasis.subset hg, hg0⟩, rfl⟩ hgp)⟩

/-- Any two minimal Gröbner bases of the same ideal have the same set of leading exponents. -/
theorem IsMinimalGroebnerBasis.image_degree_eq (h₁ : m.IsMinimalGroebnerBasis G₁ I)
    (h₂ : m.IsMinimalGroebnerBasis G₂ I) : m.degree '' G₁ = m.degree '' G₂ := by
  rw [h₁.image_degree_eq_minimal, h₂.image_degree_eq_minimal]

/-- Any two minimal Gröbner bases of the same ideal have the same cardinality. -/
theorem IsMinimalGroebnerBasis.ncard_eq (h₁ : m.IsMinimalGroebnerBasis G₁ I)
    (h₂ : m.IsMinimalGroebnerBasis G₂ I) : G₁.ncard = G₂.ncard := by
  rw [← h₁.injOn_degree.ncard_image, ← h₂.injOn_degree.ncard_image, h₁.image_degree_eq h₂]

/-- Every reduced monic Gröbner basis is a minimal Gröbner basis. -/
theorem IsReducedGroebnerBasis.isMinimalGroebnerBasis (h : m.IsReducedGroebnerBasis G I) :
    m.IsMinimalGroebnerBasis G I :=
  ⟨h.isGroebnerBasis, fun g hg ↦ ⟨h.ne_zero g hg, (h.monic g hg).leadingCoeff_eq_one⟩,
    fun _ hg _ hg' hne hle ↦ hne (h.eq_of_degree_le hg hg' hle).symm⟩

end MinimalCommSemiring

section MinimalExistence

variable {σ R k : Type*} [CommRing R] [Field k]

/-- An ideal possessing a Gröbner basis whose nonzero members have unit leading coefficients
admits a minimal Gröbner basis. -/
theorem IsGroebnerBasis.exists_isMinimalGroebnerBasis {m : MonomialOrder σ}
    {G : Set (MvPolynomial σ R)} {I : Ideal (MvPolynomial σ R)} (h : m.IsGroebnerBasis G I)
    (hG : ∀ g ∈ G, g ≠ 0 → IsUnit (m.leadingCoeff g)) : ∃ H, m.IsMinimalGroebnerBasis H I :=
  let ⟨H, hH⟩ := h.exists_isReducedGroebnerBasis hG; ⟨H, hH.isMinimalGroebnerBasis⟩

/-- Over a field, every ideal admits a minimal Gröbner basis. -/
theorem exists_isMinimalGroebnerBasis (m : MonomialOrder σ) (I : Ideal (MvPolynomial σ k)) :
    ∃ G, m.IsMinimalGroebnerBasis G I :=
  let ⟨G, hG⟩ := m.exists_isReducedGroebnerBasis I; ⟨G, hG.isMinimalGroebnerBasis⟩

end MinimalExistence

/-! ### 4. Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Positive minimal Gröbner basis witness: for every monomial order `m` on `Fin 2`,
`{X 0, X 1}` is a minimal Gröbner basis of `Ideal.span {X 0, X 1}` in `MvPolynomial (Fin 2) ℚ`. -/
theorem isMinimalGroebnerBasis_witness_pair_X (m : MonomialOrder (Fin 2)) :
    let G : Set (MvPolynomial (Fin 2) ℚ) := {X 0, X 1}
    m.IsMinimalGroebnerBasis G (Ideal.span G) := by
  intro G
  refine ⟨isGroebnerBasis_span_of_pairwise_disjoint_support
    (fun _ _ hg0 ↦ m.isUnit_leadingCoeff.2 hg0) ?_, ?_, ?_⟩
  · rintro _ (rfl | rfl) _ (rfl | rfl) hne <;> [exact absurd rfl hne; simp [m.degree_X];
      simp [m.degree_X]; exact absurd rfl hne]
  · rintro _ (rfl | rfl) <;> exact ⟨X_ne_zero _, m.monic_X.leadingCoeff_eq_one⟩
  · rintro _ (rfl | rfl) _ (rfl | rfl) hne <;> [exact absurd rfl hne; simp [m.degree_X];
      simp [m.degree_X]; exact absurd rfl hne]

/-- Non-minimal Gröbner basis witness: for every monomial order `m` on `Fin 2`, `{X 0, X 0 ^ 2}`
is a Gröbner basis of `Ideal.span {X 0}` in `MvPolynomial (Fin 2) ℚ` whose elements are nonzero
and monic, yet fails `IsMinimalGroebnerBasis` because `X 0` divides `X 0 ^ 2`. -/
theorem isGroebnerBasis_and_not_isMinimalGroebnerBasis_witness (m : MonomialOrder (Fin 2)) :
    let G : Set (MvPolynomial (Fin 2) ℚ) := {X 0, X 0 ^ 2}
    m.IsGroebnerBasis G (Ideal.span ({X 0} : Set (MvPolynomial (Fin 2) ℚ))) ∧
      (∀ g ∈ G, g ≠ 0 ∧ m.leadingCoeff g = 1) ∧
      ¬ m.IsMinimalGroebnerBasis G (Ideal.span ({X 0} : Set (MvPolynomial (Fin 2) ℚ))) := by
  intro G
  have h1 : m.IsGroebnerBasis ({X 0} : Set (MvPolynomial (Fin 2) ℚ))
      (Ideal.span ({X 0} : Set (MvPolynomial (Fin 2) ℚ))) :=
    isGroebnerBasis_span_of_pairwise_disjoint_support
      (fun _ _ hg0 ↦ m.isUnit_leadingCoeff.2 hg0) (Set.pairwise_singleton _ _)
  have hsub : G ⊆ (Ideal.span ({X 0} : Set (MvPolynomial (Fin 2) ℚ)) : Set _) := by
    rintro _ (rfl | rfl)
    · exact Ideal.subset_span (Set.mem_singleton _)
    · rw [pow_two]; exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_singleton _))
  have hne : (X 0 ^ 2 : MvPolynomial (Fin 2) ℚ) ≠ X 0 := fun h ↦ by
    have hd := congrArg (fun p ↦ (m.degree p) (0 : Fin 2)) h; simp [m.degree_pow, m.degree_X] at hd
  have hle : m.degree (X 0 : MvPolynomial (Fin 2) ℚ) ≤
      m.degree (X 0 ^ 2 : MvPolynomial (Fin 2) ℚ) := by
    rw [m.degree_pow, m.degree_X]; intro i; by_cases hi : i = 0 <;> simp [hi]
  refine ⟨h1.mono (by simp [G]) hsub, ?_,
    fun hmin ↦ hmin.not_degree_le (by simp [G]) (by simp [G]) hne hle⟩
  rintro _ (rfl | rfl)
  · exact ⟨X_ne_zero 0, m.monic_X.leadingCoeff_eq_one⟩
  · exact ⟨pow_ne_zero 2 (X_ne_zero 0),
      (m.monic_X (R := ℚ) (s := (0 : Fin 2))).pow.leadingCoeff_eq_one⟩

/-- Separation between minimal and reduced Gröbner bases: under `MonomialOrder.lex` on `Fin 2`,
`{X 0 + X 1, X 1}` is a minimal Gröbner basis of `Ideal.span {X 0 + X 1, X 1}` in
`MvPolynomial (Fin 2) ℚ`, yet is not a reduced Gröbner basis because the tail `X 1` of
`X 0 + X 1` is divisible by the leading monomial of `X 1`. -/
theorem isMinimalGroebnerBasis_and_not_isReducedGroebnerBasis_witness :
    let G : Set (MvPolynomial (Fin 2) ℚ) := {X 0 + X 1, X 1}
    MonomialOrder.lex.IsMinimalGroebnerBasis G (Ideal.span G) ∧
      ¬ MonomialOrder.lex.IsReducedGroebnerBasis G (Ideal.span G) := by
  classical
  intro G
  have hlt : MonomialOrder.lex.degree (X 1 : MvPolynomial (Fin 2) ℚ) ≺[MonomialOrder.lex]
      MonomialOrder.lex.degree (X 0 : MvPolynomial (Fin 2) ℚ) := by
    rw [MonomialOrder.lex.degree_X, MonomialOrder.lex.degree_X, MonomialOrder.lex_lt_iff]
    exact ⟨0, by simp⟩
  have hdeg0 : MonomialOrder.lex.degree (X 0 + X 1 : MvPolynomial (Fin 2) ℚ) =
      Finsupp.single 0 1 :=
    (MonomialOrder.lex.degree_add_of_lt hlt).trans MonomialOrder.lex.degree_X
  have hmon0 : MonomialOrder.lex.Monic (X 0 + X 1 : MvPolynomial (Fin 2) ℚ) :=
    MonomialOrder.lex.monic_X.add_of_lt hlt
  have hne : (X 1 : MvPolynomial (Fin 2) ℚ) ≠ X 0 + X 1 := fun h ↦ by
    have hd := congrArg (fun p ↦ (MonomialOrder.lex.degree p) (0 : Fin 2)) h
    simp [MonomialOrder.lex.degree_X, hdeg0] at hd
  refine ⟨⟨isGroebnerBasis_span_of_pairwise_disjoint_support
      (fun _ _ hg0 ↦ MonomialOrder.lex.isUnit_leadingCoeff.2 hg0) ?_, ?_, ?_⟩, fun hred ↦ ?_⟩
  · rintro _ (rfl | rfl) _ (rfl | rfl) hne' <;> [exact absurd rfl hne';
      simp [hdeg0, MonomialOrder.lex.degree_X]; simp [hdeg0, MonomialOrder.lex.degree_X];
      exact absurd rfl hne']
  · rintro _ (rfl | rfl)
    · exact ⟨hmon0.ne_zero, hmon0.leadingCoeff_eq_one⟩
    · exact ⟨X_ne_zero 1, MonomialOrder.lex.monic_X.leadingCoeff_eq_one⟩
  · rintro _ (rfl | rfl) _ (rfl | rfl) hne' <;> [exact absurd rfl hne';
      simp [hdeg0, MonomialOrder.lex.degree_X]; simp [hdeg0, MonomialOrder.lex.degree_X];
      exact absurd rfl hne']
  · have hsupp : Finsupp.single (1 : Fin 2) 1 ∈ (X 0 + X 1 : MvPolynomial (Fin 2) ℚ).support := by
      have h01 : Finsupp.single (0 : Fin 2) 1 ≠ Finsupp.single (1 : Fin 2) 1 := fun h ↦ by
        have := congrArg (fun d : Fin 2 →₀ ℕ ↦ d 0) h; simp at this
      simp [mem_support_iff, coeff_X, h01.symm]
    exact hred.not_degree_le (X 0 + X 1) (by simp [G]) (Finsupp.single 1 1) hsupp (X 1)
      (by simp [G]) hne (by simp [MonomialOrder.lex.degree_X])

end Witnesses

end MonomialOrder
