module

public import PaperLib.RingTheory.Groebner.UniversalBasis
public import PaperLib.RingTheory.MvPolynomial.PositiveLaurent.ShiftedInitial
public import PaperLib.RingTheory.MvPolynomial.RealWeightInitial

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Real-Weight Monomial Orders and Bihomogeneous Polynomial Encoding

This module provides the polynomial and Gröbner-basis infrastructure used to relate Laurent
polynomial submodules to bihomogeneous ideals and real-weight initial forms:

1. **Real-weight monomial orders** (`PaperLib.realWeight`, `PaperLib.realWeightDeg`,
   `PaperLib.realWeightInitialForm`, `PaperLib.realWeightOrder`): refines any monomial order by a
   nonnegative real weight vector `W : σ → ℝ`, proves that a `W`-compatible Gröbner basis
   yields
   generators of the `W`-initial ideal
   (`PaperLib.realWeightInitialForm_mem_span_of_isGroebnerBasis`),
   and proves Gröbner-cone stability (`PaperLib.isGroebnerBasis_of_degree_eq`).
2. **Polynomial and bihomogeneous encoding** (`PaperLib.natToIntExp`, `PaperLib.polyToLaurent`,
   `PaperLib.toZLinear`, `PaperLib.fromZLinear`, `PaperLib.xHomog`, `PaperLib.dehomog`,
   `PaperLib.bihomogPart`, `PaperLib.zDegPart`): embeds Laurent tuples into `z`-linear polynomials
   and `(t, x)`-bihomogeneous polynomials over `Option (Fin k) ⊕ Fin n`.

## References

* Ruiwen Dong, *Termination of linear loops under commutative updates*, arXiv:2302.01003 (2023)
  (source licensed under CC BY 4.0).
-/

public section

open scoped MonomialOrder

namespace PaperLib

section RealWeightOrder

variable {σ : Type*}

/-- Real-valued linear weight of a polynomial exponent `a : σ →₀ ℕ` for `W : σ → ℝ`. -/
@[expose]
noncomputable def realWeight (W : σ → ℝ) (a : σ →₀ ℕ) : ℝ :=
  Finsupp.weight W a

theorem realWeight_def (W : σ → ℝ) (a : σ →₀ ℕ) :
    realWeight W a = a.sum fun x d ↦ (d : ℝ) * W x := by
  simp [realWeight, Finsupp.weight_apply, nsmul_eq_mul]

@[simp]
theorem realWeight_zero (W : σ → ℝ) : realWeight W 0 = 0 :=
  map_zero _

theorem realWeight_add (W : σ → ℝ) (a b : σ →₀ ℕ) :
    realWeight W (a + b) = realWeight W a + realWeight W b :=
  map_add _ a b

theorem realWeight_single (W : σ → ℝ) (x : σ) (d : ℕ) :
    realWeight W (Finsupp.single x d) = (d : ℝ) * W x := by
  simp [realWeight, Finsupp.weight_single, nsmul_eq_mul]

theorem realWeight_nonneg {W : σ → ℝ} (hW : ∀ x, 0 ≤ W x) (a : σ →₀ ℕ) :
    0 ≤ realWeight W a := by
  rw [realWeight_def]
  exact Finsupp.sum_nonneg fun x _ ↦ mul_nonneg (Nat.cast_nonneg _) (hW x)

/-- Real weighted degree of a multivariate polynomial `p : MvPolynomial σ ℝ` with respect to `W`,
defined as `0` when `p = 0`. -/
@[expose]
noncomputable def realWeightDeg (W : σ → ℝ) (p : MvPolynomial σ ℝ) : ℝ := by
  classical
  exact if p = 0 then 0 else MvPolynomial.realWeightedDeg W p

theorem realWeightDeg_zero (W : σ → ℝ) : realWeightDeg W (0 : MvPolynomial σ ℝ) = 0 := by
  classical simp [realWeightDeg]

theorem le_realWeightDeg (W : σ → ℝ) {p : MvPolynomial σ ℝ} {a : σ →₀ ℕ}
    (ha : a ∈ p.support) :
    realWeight W a ≤ realWeightDeg W p := by
  classical
  have hp : p ≠ 0 := MvPolynomial.ne_zero_iff.mpr ⟨a, MvPolynomial.mem_support_iff.mp ha⟩
  simp only [realWeightDeg, hp, ↓reduceIte, realWeight]
  exact MvPolynomial.le_realWeightedDeg W ha

theorem exists_mem_support_realWeight_eq (W : σ → ℝ) {p : MvPolynomial σ ℝ} (hp : p ≠ 0) :
    ∃ a ∈ p.support, realWeight W a = realWeightDeg W p := by
  classical
  simp only [realWeightDeg, hp, ↓reduceIte]
  exact MvPolynomial.exists_mem_support_weight_eq_realWeightedDeg W hp

theorem realWeightDeg_eq_of_le_of_exists (W : σ → ℝ) {p : MvPolynomial σ ℝ} {d : ℝ}
    (hle : ∀ a ∈ p.support, realWeight W a ≤ d)
    (hex : ∃ a ∈ p.support, realWeight W a = d) :
    realWeightDeg W p = d := by
  obtain ⟨a₀, ha₀, heq₀⟩ := hex
  have hp : p ≠ 0 := by
    intro h0; rw [h0] at ha₀; simp at ha₀
  obtain ⟨a₁, ha₁, heq₁⟩ := exists_mem_support_realWeight_eq W hp
  exact le_antisymm (heq₁ ▸ hle a₁ ha₁) (heq₀ ▸ le_realWeightDeg W ha₀)

/-- The `W`-initial form of `p : MvPolynomial σ ℝ`, keeping all terms of maximal `W`-weight. -/
@[expose]
noncomputable def realWeightInitialForm (W : σ → ℝ) (p : MvPolynomial σ ℝ) :
    MvPolynomial σ ℝ :=
  MvPolynomial.realWeightInitialForm W p

theorem realWeightInitialForm_zero (W : σ → ℝ) :
    realWeightInitialForm W (0 : MvPolynomial σ ℝ) = 0 :=
  MvPolynomial.realWeightInitialForm_zero W

theorem coeff_realWeightInitialForm (W : σ → ℝ) (p : MvPolynomial σ ℝ) (a : σ →₀ ℕ) :
    (realWeightInitialForm W p).coeff a =
      if realWeight W a = realWeightDeg W p then p.coeff a else 0 := by
  classical
  by_cases hp : p = 0
  · subst hp; simp [realWeightInitialForm_zero]
  · simp only [realWeightInitialForm, MvPolynomial.coeff_realWeightInitialForm, realWeightDeg, hp,
      ↓reduceIte, realWeight]

theorem mem_support_realWeightInitialForm (W : σ → ℝ) (p : MvPolynomial σ ℝ)
    (a : σ →₀ ℕ) :
    a ∈ (realWeightInitialForm W p).support ↔
      a ∈ p.support ∧ realWeight W a = realWeightDeg W p := by
  rw [MvPolynomial.mem_support_iff, MvPolynomial.mem_support_iff, coeff_realWeightInitialForm]
  split_ifs with h <;> simp [h]

theorem realWeightDeg_monomial_mul (W : σ → ℝ) (α : σ →₀ ℕ) {c : ℝ} (hc : c ≠ 0)
    {p : MvPolynomial σ ℝ} (hp : p ≠ 0) :
    realWeightDeg W (MvPolynomial.monomial α c * p) = realWeight W α + realWeightDeg W p := by
  classical
  have hmon : MvPolynomial.monomial α c ≠ 0 := mt MvPolynomial.monomial_eq_zero.mp hc
  simp only [realWeightDeg, mul_ne_zero hmon hp, hp, ↓reduceIte,
    MvPolynomial.realWeightedDeg_mul W hmon hp, MvPolynomial.realWeightedDeg_monomial W α hc,
    realWeight]

theorem realWeightInitialForm_monomial_mul (W : σ → ℝ) (α : σ →₀ ℕ)
    {c : ℝ} (_ : c ≠ 0)
    (p : MvPolynomial σ ℝ) :
    realWeightInitialForm W (MvPolynomial.monomial α c * p) =
      MvPolynomial.monomial α c * realWeightInitialForm W p := by
  rw [realWeightInitialForm, MvPolynomial.realWeightInitialForm_mul,
    MvPolynomial.realWeightInitialForm_monomial, realWeightInitialForm]

/-- Construct a monomial order on a finite variable type `σ` refining a nonnegative real weight
`W : σ → ℝ` with tie-breaking monomial order `m₀`. -/
noncomputable def realWeightOrder [Finite σ] (m₀ : MonomialOrder σ)
    (W : σ → ℝ) (hW : ∀ x, 0 ≤ W x) : MonomialOrder σ := by
  let wHom : (σ →₀ ℕ) →+ ℝ := Finsupp.weight W
  let f : (σ →₀ ℕ) →+ (ℝ ×ₗ m₀.syn) :=
    (toLexAddEquiv (ℝ × m₀.syn)).toAddMonoidHom.comp (wHom.prod m₀.toSyn.toAddMonoidHom)
  let e : (σ →₀ ℕ) ≃+ AddMonoidHom.mrange f :=
    AddEquiv.ofLeftInverse' f (g := fun x ↦ m₀.toSyn.symm (ofLex x).2)
      (fun a ↦ m₀.toSyn.symm_apply_apply a)
  exact MonomialOrder.ofAddEquiv e fun a ↦ by
    apply Prod.Lex.le_iff.2
    rcases lt_or_eq_of_le (realWeight_nonneg hW a) with h | h
    · exact Or.inl h
    · exact Or.inr ⟨h, by simp⟩

theorem realWeightOrder_lt_iff [Finite σ] (m₀ : MonomialOrder σ)
    (W : σ → ℝ) (hW : ∀ x, 0 ≤ W x) {a b : σ →₀ ℕ} :
    a ≺[realWeightOrder m₀ W hW] b ↔
      realWeight W a < realWeight W b ∨ realWeight W a = realWeight W b ∧ a ≺[m₀] b :=
  Prod.Lex.lt_iff

theorem realWeightOrder_lt_of_weight_lt [Finite σ] (m₀ : MonomialOrder σ)
    (W : σ → ℝ) (hW : ∀ x, 0 ≤ W x) {a b : σ →₀ ℕ}
    (h : realWeight W a < realWeight W b) :
    a ≺[realWeightOrder m₀ W hW] b :=
  (realWeightOrder_lt_iff m₀ W hW).mpr (Or.inl h)

/-- **Weight-compatibility theorem for Gröbner bases**: if `m` is any monomial order strictly
respecting `realWeight W` and `G` is an `m`-Gröbner basis of an ideal `I ⊆ ℝ[σ]`, then the
`W`-initial form of every `f ∈ I` lies in the ideal generated by
`realWeightInitialForm W '' G`. -/
theorem realWeightInitialForm_mem_span_of_isGroebnerBasis
    (m : MonomialOrder σ) (W : σ → ℝ)
    (hcompat : ∀ a b : σ →₀ ℕ, realWeight W a < realWeight W b → a ≺[m] b)
    {G : Set (MvPolynomial σ ℝ)} {I : Ideal (MvPolynomial σ ℝ)}
    (hGB : m.IsGroebnerBasis G I) :
    ∀ f ∈ I, realWeightInitialForm W f ∈ Ideal.span (realWeightInitialForm W '' G) := by
  have hdeg_wt : ∀ {p : MvPolynomial σ ℝ}, p ≠ 0 →
      realWeight W (m.degree p) = realWeightDeg W p := by
    intro p hp
    refine le_antisymm (le_realWeightDeg W (m.degree_mem_support hp)) ?_
    obtain ⟨a, ha, heq⟩ := exists_mem_support_realWeight_eq W hp
    rw [← heq]
    by_contra hlt
    push Not at hlt
    have hlt_m : m.degree p ≺[m] a := hcompat _ _ hlt
    exact not_lt_of_ge (m.le_degree ha) hlt_m
  have hind : ∀ s : m.syn, ∀ f ∈ I, m.toSyn (m.degree f) = s →
      realWeightInitialForm W f ∈ Ideal.span (realWeightInitialForm W '' G) := by
    intro s
    induction s using WellFoundedLT.induction with
    | ind s ih =>
      intro f hfI hs
      by_cases hf0 : f = 0
      · subst hf0; rw [realWeightInitialForm_zero]; exact Ideal.zero_mem _
      · obtain ⟨g, hgG, hg0, hgle⟩ := hGB.exists_degree_le_degree hfI hf0
        let α : σ →₀ ℕ := m.degree f - m.degree g
        let c : ℝ := m.leadingCoeff f / m.leadingCoeff g
        have hlc_f : m.leadingCoeff f ≠ 0 := m.leadingCoeff_ne_zero_iff.mpr hf0
        have hlc_g : m.leadingCoeff g ≠ 0 := m.leadingCoeff_ne_zero_iff.mpr hg0
        have hc : c ≠ 0 := div_ne_zero hlc_f hlc_g
        let q : MvPolynomial σ ℝ := MvPolynomial.monomial α c * g
        have hqI : q ∈ I := I.mul_mem_left _ (hGB.subset hgG)
        have hα_add : α + m.degree g = m.degree f := tsub_add_cancel_of_le hgle
        have hmon_ne : MvPolynomial.monomial α c ≠ 0 :=
          (MvPolynomial.monomial_eq_zero).not.mpr hc
        have hq_deg : m.degree q = m.degree f := by
          have h1 : m.degree (MvPolynomial.monomial α c) = α := by
            classical rw [m.degree_monomial]; simp [hc]
          rw [m.degree_mul hmon_ne hg0, h1, hα_add]
        have hq_lc : m.leadingCoeff q = m.leadingCoeff f := by
          rw [m.leadingCoeff_mul, m.leadingCoeff_monomial]
          exact div_mul_cancel₀ _ hlc_g
        have hq_ne : q ≠ 0 := mul_ne_zero hmon_ne hg0
        have hq_in_span :
            realWeightInitialForm W q ∈ Ideal.span (realWeightInitialForm W '' G) := by
          rw [realWeightInitialForm_monomial_mul W α hc g]
          exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨g, hgG, rfl⟩)
        let f' : MvPolynomial σ ℝ := f - q
        have hf'I : f' ∈ I := I.sub_mem hfI hqI
        have hdeg_q_wt : realWeightDeg W q = realWeightDeg W f := by
          rw [← hdeg_wt hq_ne, hq_deg, hdeg_wt hf0]
        by_cases hf'0 : f' = 0
        · have hfq : f = q := sub_eq_zero.mp hf'0
          rwa [hfq]
        · have hf'_lt : m.toSyn (m.degree f') < s := by
            rw [← hs]
            have hmem : m.degree f' ∈ f'.support := m.degree_mem_support hf'0
            have hle_f : m.toSyn (m.degree f') ≤ m.toSyn (m.degree f) := by
              by_cases haf : m.degree f' ∈ f.support
              · exact m.le_degree haf
              · have haq : m.degree f' ∈ q.support := by
                  by_contra hnq
                  have h0 : f'.coeff (m.degree f') = 0 := by
                    simp [f', MvPolynomial.notMem_support_iff.mp haf,
                      MvPolynomial.notMem_support_iff.mp hnq]
                  exact MvPolynomial.mem_support_iff.mp hmem h0
                rw [← hq_deg]
                exact m.le_degree haq
            have hne_f : m.degree f' ≠ m.degree f := by
              intro hEq
              have h0 : f'.coeff (m.degree f) = 0 := by
                have hqf : q.coeff (m.degree f) = f.coeff (m.degree f) := by
                  simpa only [MonomialOrder.leadingCoeff, hq_deg] using hq_lc
                simp [f', hqf]
              exact MvPolynomial.mem_support_iff.mp hmem (hEq ▸ h0)
            exact lt_of_le_of_ne hle_f (fun h ↦ hne_f (m.toSyn.injective h))
          have hf'_wt_le : realWeightDeg W f' ≤ realWeightDeg W f := by
            obtain ⟨a, ha, heq⟩ := exists_mem_support_realWeight_eq W hf'0
            rw [← heq]
            by_cases haf : a ∈ f.support
            · exact le_realWeightDeg W haf
            · have haq : a ∈ q.support := by
                by_contra hnq
                have h0 : f'.coeff a = 0 := by
                  simp [f', MvPolynomial.notMem_support_iff.mp haf,
                    MvPolynomial.notMem_support_iff.mp hnq]
                exact MvPolynomial.mem_support_iff.mp ha h0
              rw [← hdeg_q_wt]
              exact le_realWeightDeg W haq
          rcases lt_or_eq_of_le hf'_wt_le with hlt_wt | heq_wt
          · have hin_eq : realWeightInitialForm W f = realWeightInitialForm W q := by
              ext a
              rw [coeff_realWeightInitialForm, coeff_realWeightInitialForm, hdeg_q_wt]
              split_ifs with hw
              · have hf'_a : f'.coeff a = 0 := by
                  by_contra hne
                  have hle := le_realWeightDeg W (MvPolynomial.mem_support_iff.mpr hne)
                  linarith
                have : f.coeff a - q.coeff a = 0 := by
                  simpa [f'] using hf'_a
                linarith
              · rfl
            rw [hin_eq]
            exact hq_in_span
          · have hin_add : realWeightInitialForm W f =
                realWeightInitialForm W q + realWeightInitialForm W f' := by
              ext a
              simp only [AddMonoidAlgebra.coeff_add, add_apply,
                coeff_realWeightInitialForm, hdeg_q_wt, heq_wt]
              split_ifs with hw
              · simp [f']
              · simp
            rw [hin_add]
            exact Ideal.add_mem _ hq_in_span (ih _ hf'_lt f' hf'I rfl)
  intro f hfI
  exact hind _ f hfI rfl

/-- **Gröbner-cone stability lemma**: if `G` is an `m₁`-Gröbner basis of an ideal `I` over a
field and `m₂` assigns the same leading monomial `m₂.degree g = m₁.degree g`
to every `g ∈ G`, then `G` is automatically an `m₂`-Gröbner basis of `I`. -/
theorem isGroebnerBasis_of_degree_eq {K : Type*} [Field K]
    (m₁ m₂ : MonomialOrder σ) {I : Ideal (MvPolynomial σ K)} {G : Set (MvPolynomial σ K)}
    (hG : m₁.IsGroebnerBasis G I) (hdeg : ∀ g ∈ G, m₂.degree g = m₁.degree g) :
    m₂.IsGroebnerBasis G I := by
  rw [MonomialOrder.isGroebnerBasis_iff_isRemainder_zero]
  refine ⟨hG.subset, fun f hf ↦ ?_⟩
  obtain ⟨r, hr⟩ := m₂.exists_isRemainder
    (fun g _ hg0 ↦ isUnit_iff_ne_zero.mpr (m₂.leadingCoeff_ne_zero_iff.mpr hg0)) f
  have hrI : r ∈ I := by
    have hsub : f - r ∈ I := Ideal.span_le.2 hG.subset hr.sub_mem_span
    simpa using I.sub_mem hf hsub
  have hr0 : r = 0 := by
    by_contra hne
    obtain ⟨g, hgG, hg0, hgle⟩ := hG.exists_degree_le_degree hrI hne
    have hmem : m₁.degree r ∈ r.support := m₁.degree_mem_support hne
    exact hr.not_degree_le hmem hgG hg0 (hdeg g hgG ▸ hgle)
  rwa [hr0] at hr

end RealWeightOrder

section UniversalShiftedBasis

variable {k n : ℕ}

/-- Embed `Fin k →₀ ℕ` into `Fin k →₀ ℤ` coordinatewise. -/
noncomputable def natToIntExp (k : ℕ) : (Fin k →₀ ℕ) →+ (Fin k →₀ ℤ) :=
  Finsupp.mapRange.addMonoidHom (Nat.castAddMonoidHom ℤ)

@[simp]
theorem natToIntExp_apply (m : Fin k →₀ ℕ) (j : Fin k) :
    natToIntExp k m j = (m j : ℤ) := by
  simp [natToIntExp]

theorem natToIntExp_injective (k : ℕ) : Function.Injective (natToIntExp k) := by
  intro a b hab
  ext j
  have h := congr_arg (fun f : Fin k →₀ ℤ ↦ f j) hab
  simp only [natToIntExp_apply] at h
  exact Int.ofNat.inj h

/-- Embed multivariate polynomials `ℝ[x_0, …, x_{k-1}]` into Laurent polynomials
`ℝ[x_0^{±1}, …, x_{k-1}^{±1}]`. -/
noncomputable def polyToLaurent (k : ℕ) :
    MvPolynomial (Fin k) ℝ →+* AddMonoidAlgebra ℝ (Fin k →₀ ℤ) :=
  AddMonoidAlgebra.mapDomainRingHom ℝ (natToIntExp k)

theorem polyToLaurent_monomial (m : Fin k →₀ ℕ) (r : ℝ) :
    polyToLaurent k (MvPolynomial.monomial m r) =
      AddMonoidAlgebra.single (natToIntExp k m) r := by
  change AddMonoidAlgebra.mapDomain (natToIntExp k) (AddMonoidAlgebra.single m r) = _
  exact AddMonoidAlgebra.mapDomain_single

theorem coeff_polyToLaurent (p : MvPolynomial (Fin k) ℝ) (m : Fin k →₀ ℕ) :
    (polyToLaurent k p).coeff (natToIntExp k m) = p.coeff m := by
  classical
  conv_lhs => rw [p.as_sum, map_sum]
  rw [coeff_finset_sum_apply]
  by_cases hm : m ∈ p.support
  · rw [Finset.sum_eq_single m]
    · rw [polyToLaurent_monomial, AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same]
    · intro a _ hne
      rw [polyToLaurent_monomial, AddMonoidAlgebra.coeff_single,
        Finsupp.single_eq_of_ne (fun h ↦ hne (natToIntExp_injective k h.symm))]
    · intro hnot; exact (hnot hm).elim
  · rw [Finset.sum_eq_zero, MvPolynomial.notMem_support_iff.mp hm]
    intro a ha
    have hne : a ≠ m := fun h ↦ hm (h ▸ ha)
    rw [polyToLaurent_monomial, AddMonoidAlgebra.coeff_single,
      Finsupp.single_eq_of_ne (fun h ↦ hne (natToIntExp_injective k h.symm))]

theorem coeff_polyToLaurent_eq_zero_of_neg (p : MvPolynomial (Fin k) ℝ)
    {m : Fin k →₀ ℤ} (hnot : m ∉ Set.range (natToIntExp k)) :
    (polyToLaurent k p).coeff m = 0 := by
  classical
  rw [p.as_sum, map_sum, coeff_finset_sum_apply]
  refine Finset.sum_eq_zero fun a _ ↦ ?_
  rw [polyToLaurent_monomial, AddMonoidAlgebra.coeff_single,
    Finsupp.single_eq_of_ne (fun h ↦ hnot ⟨a, h.symm⟩)]

/-- Lift an `n`-tuple of polynomials to an `n`-tuple of Laurent polynomials. -/
noncomputable def polyToLaurentTuple (f : Fin n → MvPolynomial (Fin k) ℝ) :
    Fin n → AddMonoidAlgebra ℝ (Fin k →₀ ℤ) :=
  fun i ↦ polyToLaurent k (f i)

@[simp]
theorem polyToLaurentTuple_apply (f : Fin n → MvPolynomial (Fin k) ℝ) (i : Fin n) :
    polyToLaurentTuple f i = polyToLaurent k (f i) :=
  by rfl

/-- Every Laurent tuple can be shifted by a positive monomial into the image of
`polyToLaurentTuple`. -/
theorem exists_monomial_shift_to_poly (g : Fin n → AddMonoidAlgebra ℝ (Fin k →₀ ℤ)) :
    ∃ (μ : Fin k →₀ ℕ) (f : Fin n → MvPolynomial (Fin k) ℝ),
      AddMonoidAlgebra.single (natToIntExp k μ) (1 : ℝ) • g = polyToLaurentTuple f := by
  classical
  let exps : Finset (Fin k →₀ ℤ) := Finset.univ.biUnion fun i : Fin n ↦ (g i).coeff.support
  let μ : Fin k →₀ ℕ :=
    Finsupp.equivFunOnFinite.symm fun j : Fin k ↦
      exps.sup fun m ↦ (-m j).toNat
  have hμ_ge : ∀ i : Fin n, ∀ m ∈ (g i).coeff.support, ∀ j : Fin k,
      0 ≤ (μ j : ℤ) + m j := by
    intro i m hm j
    have hmem : m ∈ exps := Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hm⟩
    have hle : (-m j).toNat ≤ μ j := by
      simpa [μ] using Finset.le_sup (f := fun m' : Fin k →₀ ℤ ↦ (-m' j).toNat) hmem
    omega
  let toNatExp : (Fin k →₀ ℤ) → (Fin k →₀ ℕ) := fun m ↦
    Finsupp.equivFunOnFinite.symm fun j : Fin k ↦ ((μ j : ℤ) + m j).toNat
  let f : Fin n → MvPolynomial (Fin k) ℝ := fun i ↦
    ∑ m ∈ (g i).coeff.support, MvPolynomial.monomial (toNatExp m) ((g i).coeff m)
  refine ⟨μ, f, funext fun i ↦ ?_⟩
  ext e
  change (AddMonoidAlgebra.single (natToIntExp k μ) (1 : ℝ) * g i).coeff e =
    (polyToLaurent k (f i)).coeff e
  rw [AddMonoidAlgebra.coeff_single_mul_apply, one_mul, map_sum, coeff_finset_sum_apply]
  have hterm : ∀ m ∈ (g i).coeff.support,
      (polyToLaurent k (MvPolynomial.monomial (toNatExp m) ((g i).coeff m))).coeff e =
        if natToIntExp k μ + m = e then (g i).coeff m else 0 := by
    intro m hm
    rw [polyToLaurent_monomial, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    have hmeq : natToIntExp k (toNatExp m) = natToIntExp k μ + m := by
      ext j
      have hnn := hμ_ge i m hm j
      simp only [natToIntExp_apply, toNatExp, Finsupp.coe_equivFunOnFinite_symm,
        add_apply]
      omega
    rw [hmeq]
    exact if_congr eq_comm rfl rfl
  rw [Finset.sum_congr rfl hterm]
  by_cases he : -natToIntExp k μ + e ∈ (g i).coeff.support
  · rw [Finset.sum_eq_single (-natToIntExp k μ + e)]
    · have hadd : natToIntExp k μ + (-natToIntExp k μ + e) = e := by abel
      simp [hadd]
    · intro m _ hne
      have hne' : natToIntExp k μ + m ≠ e := fun hEq ↦
        hne (by rw [← hEq]; abel)
      simp [hne']
    · intro hnot; exact (hnot he).elim
  · rw [Finset.sum_eq_zero, Finsupp.notMem_support_iff.mp he]
    intro m hm
    have hne' : natToIntExp k μ + m ≠ e := fun hEq ↦
      he (by rw [← hEq]; convert hm using 1; abel)
    simp [hne']

/-- Encode an `n`-tuple of `k`-variable polynomials as a `z`-linear polynomial in
`MvPolynomial (Fin k ⊕ Fin n) ℝ`. -/
noncomputable def toZLinear (f : Fin n → MvPolynomial (Fin k) ℝ) :
    MvPolynomial (Fin k ⊕ Fin n) ℝ :=
  ∑ i : Fin n, MvPolynomial.rename Sum.inl (f i) * MvPolynomial.X (Sum.inr i)

theorem toZLinear_add (f g : Fin n → MvPolynomial (Fin k) ℝ) :
    toZLinear (f + g) = toZLinear f + toZLinear g := by
  simp only [toZLinear, Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]

/-- Extract the `n`-tuple of `x`-polynomial coefficients of `z_0, …, z_{n-1}` from a polynomial
in `MvPolynomial (Fin k ⊕ Fin n) ℝ`. -/
noncomputable def fromZLinear (p : MvPolynomial (Fin k ⊕ Fin n) ℝ) :
    Fin n → MvPolynomial (Fin k) ℝ := by
  classical
  exact fun i ↦
    ∑ a ∈ p.support.filter (fun a ↦ ∀ i' : Fin n, a (Sum.inr i') = if i' = i then 1 else 0),
      MvPolynomial.monomial
        (Finsupp.equivFunOnFinite.symm fun j : Fin k ↦ a (Sum.inl j))
        (p.coeff a)

@[simp]
theorem fromZLinear_zero :
    fromZLinear (0 : MvPolynomial (Fin k ⊕ Fin n) ℝ) = 0 := by
  funext i
  simp [fromZLinear]

/-- Predicate that every monomial in `p : MvPolynomial (Fin k ⊕ Fin n) ℝ` has `z`-degree `1`. -/
def IsZLinear (p : MvPolynomial (Fin k ⊕ Fin n) ℝ) : Prop :=
  ∀ a ∈ p.support, (∑ i : Fin n, a (Sum.inr i)) = 1

theorem isZLinear_iff {p : MvPolynomial (Fin k ⊕ Fin n) ℝ} :
    IsZLinear p ↔ ∀ a ∈ p.support, (∑ i : Fin n, a (Sum.inr i)) = 1 :=
  Iff.rfl

theorem coeff_toZLinear (f : Fin n → MvPolynomial (Fin k) ℝ)
    (a : Fin k ⊕ Fin n →₀ ℕ) :
    (toZLinear f).coeff a =
      ∑ i : Fin n,
        if (∀ i' : Fin n, a (Sum.inr i') = if i' = i then 1 else 0) then
          (f i).coeff (Finsupp.equivFunOnFinite.symm fun j : Fin k ↦ a (Sum.inl j))
        else 0 := by
  classical
  simp only [toZLinear, MvPolynomial.coeff_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [MvPolynomial.X, mul_comm, MvPolynomial.coeff_monomial_mul', one_mul]
  by_cases hi : ∀ i' : Fin n, a (Sum.inr i') = if i' = i then 1 else 0
  · have hle : Finsupp.single (Sum.inr i) 1 ≤ a := by
      intro x
      cases x with
      | inl j => simp
      | inr i' =>
        by_cases h : i' = i
        · subst h; simp [hi i']
        · simp [Ne.symm h]
    simp only [hle, hi, implies_true, ↓reduceIte]
    let m : Fin k →₀ ℕ := Finsupp.equivFunOnFinite.symm fun j : Fin k ↦ a (Sum.inl j)
    have ha_sub : a - Finsupp.single (Sum.inr i) 1 = Finsupp.mapDomain Sum.inl m := by
      ext x
      cases x with
      | inl j =>
        simp only [Finsupp.tsub_apply, Finsupp.single_apply, Sum.inl_ne_inr, ↓reduceIte,
          tsub_zero]
        rw [Finsupp.mapDomain_apply_of_injective Sum.inl_injective]
        simp [m]
      | inr i' =>
        rw [Finsupp.mapDomain_of_notMem_range _ _ (by rintro ⟨j, hj⟩; cases hj)]
        simp only [Finsupp.tsub_apply, hi i', Finsupp.single_apply]
        by_cases h : i' = i
        · subst h; simp
        · simp [h]
    rw [ha_sub]
    rw [MvPolynomial.coeff_rename_mapDomain _ Sum.inl_injective]
  · simp only [hi, ↓reduceIte]
    split_ifs with hle
    · have hnot : a - Finsupp.single (Sum.inr i) 1 ∉ Set.range (Finsupp.mapDomain Sum.inl) := by
        rintro ⟨m, hm⟩
        apply hi
        intro i'
        have hval := congr_arg (fun f : Fin k ⊕ Fin n →₀ ℕ ↦ f (Sum.inr i')) hm
        rw [Finsupp.mapDomain_of_notMem_range _ _ (by rintro ⟨j, hj⟩; cases hj)] at hval
        simp only [Finsupp.tsub_apply, Finsupp.single_apply] at hval
        by_cases h : i' = i
        · subst h
          have h1 : 1 ≤ a (Sum.inr i') := by simpa using hle (Sum.inr i')
          simp only [↓reduceIte] at hval ⊢
          omega
        · simp only [Sum.inr.injEq, h, ↓reduceIte, tsub_zero] at hval
          simp only [h, ↓reduceIte]
          exact hval.symm
      rw [(f i).as_sum, map_sum, MvPolynomial.coeff_sum]
      refine Finset.sum_eq_zero fun m _ ↦ ?_
      rw [MvPolynomial.rename_monomial, MvPolynomial.coeff_monomial]
      have hne : Finsupp.mapDomain Sum.inl m ≠ a - Finsupp.single (Sum.inr i) 1 :=
        fun hEq ↦ hnot ⟨m, hEq⟩
      simp [hne.symm]
    · rfl

theorem fromZLinear_toZLinear (f : Fin n → MvPolynomial (Fin k) ℝ) :
    fromZLinear (toZLinear f) = f := by
  classical
  funext i
  ext m
  simp only [fromZLinear, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
  let a₀ : Fin k ⊕ Fin n →₀ ℕ :=
    Finsupp.mapDomain Sum.inl m + Finsupp.single (Sum.inr i) 1
  have ha₀_z : ∀ i' : Fin n, a₀ (Sum.inr i') = if i' = i then 1 else 0 := by
    intro i'
    simp only [a₀, add_apply]
    rw [Finsupp.mapDomain_of_notMem_range m (Sum.inr i') (by rintro ⟨j, hj⟩; cases hj), zero_add]
    simp only [Finsupp.single_apply, Sum.inr.injEq, eq_comm]
  have ha₀_x : (Finsupp.equivFunOnFinite.symm fun j : Fin k ↦ a₀ (Sum.inl j)) = m := by
    ext j
    simp only [a₀, Finsupp.coe_equivFunOnFinite_symm, add_apply, Finsupp.single_apply,
      Sum.inl_ne_inr, ↓reduceIte, add_zero]
    exact Finsupp.mapDomain_apply_of_injective Sum.inl_injective m j
  have ha₀_coeff : (toZLinear f).coeff a₀ = (f i).coeff m := by
    rw [coeff_toZLinear, Finset.sum_eq_single i]
    · simp [ha₀_z, ha₀_x]
    · intro i' _ hne
      have hnot : ¬ ∀ i'' : Fin n, a₀ (Sum.inr i'') = if i'' = i' then 1 else 0 := by
        intro hall
        have := hall i
        rw [ha₀_z i] at this
        simp [Ne.symm hne] at this
      simp [hnot]
    · intro hnot; exact (hnot (Finset.mem_univ i)).elim
  by_cases hm : m ∈ (f i).support
  · have ha₀_supp : a₀ ∈ (toZLinear f).support :=
      MvPolynomial.mem_support_iff.mpr (ha₀_coeff ▸ MvPolynomial.mem_support_iff.mp hm)
    rw [Finset.sum_eq_single a₀]
    · simp [ha₀_x, ha₀_coeff]
    · intro b hb hne
      have hb_z := (Finset.mem_filter.mp hb).2
      have hne_x : (Finsupp.equivFunOnFinite.symm fun j : Fin k ↦ b (Sum.inl j)) ≠ m := by
        intro heq
        apply hne
        ext x
        cases x with
        | inl j =>
          have h1 := congr_arg (fun g : Fin k →₀ ℕ ↦ g j) heq
          have h2 := congr_arg (fun g : Fin k →₀ ℕ ↦ g j) ha₀_x
          simpa using h1.trans h2.symm
        | inr i' => rw [hb_z i', ha₀_z i']
      simp [hne_x.symm]
    · intro hnot; exact (hnot (Finset.mem_filter.mpr ⟨ha₀_supp, ha₀_z⟩)).elim
  · rw [Finset.sum_eq_zero, MvPolynomial.notMem_support_iff.mp hm]
    intro b hb
    have hb_mem := Finset.mem_filter.mp hb
    have hne_x : (Finsupp.equivFunOnFinite.symm fun j : Fin k ↦ b (Sum.inl j)) ≠ m := by
      intro heq
      have hba : b = a₀ := by
        ext x
        cases x with
        | inl j =>
          have h1 := congr_arg (fun g : Fin k →₀ ℕ ↦ g j) heq
          have h2 := congr_arg (fun g : Fin k →₀ ℕ ↦ g j) ha₀_x
          simpa using h1.trans h2.symm
        | inr i' => rw [hb_mem.2 i', ha₀_z i']
      rw [hba] at hb_mem
      exact MvPolynomial.mem_support_iff.mp hb_mem.1
        (ha₀_coeff.trans (MvPolynomial.notMem_support_iff.mp hm))
    simp [hne_x.symm]

theorem toZLinear_fromZLinear {p : MvPolynomial (Fin k ⊕ Fin n) ℝ} (hp : IsZLinear p) :
    toZLinear (fromZLinear p) = p := by
  classical
  ext a
  rw [coeff_toZLinear]
  by_cases ha : a ∈ p.support
  · have hsum1 : (∑ i : Fin n, a (Sum.inr i)) = 1 := hp a ha
    have hex : ∃ i₀ : Fin n, ∀ i' : Fin n, a (Sum.inr i') = if i' = i₀ then 1 else 0 := by
      have hex_pos : ∃ i₀ : Fin n, a (Sum.inr i₀) ≠ 0 := by
        by_contra hall
        push Not at hall
        have : ∑ i : Fin n, a (Sum.inr i) = 0 := Finset.sum_eq_zero fun i _ ↦ hall i
        omega
      obtain ⟨i₀, hi₀⟩ := hex_pos
      refine ⟨i₀, fun i' ↦ ?_⟩
      have hle := Finset.single_le_sum (f := fun i : Fin n ↦ a (Sum.inr i))
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i₀)
      have hi₀_eq : a (Sum.inr i₀) = 1 := by omega
      by_cases h : i' = i₀
      · subst h; simp [hi₀_eq]
      · simp only [h, ↓reduceIte]
        have hpair : a (Sum.inr i₀) + a (Sum.inr i') ≤ ∑ i : Fin n, a (Sum.inr i) := by
          have hsub : ({i₀, i'} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
          have hle2 := Finset.sum_le_sum_of_subset_of_nonneg (f := fun i : Fin n ↦ a (Sum.inr i))
            hsub fun _ _ _ ↦ Nat.zero_le _
          rw [Finset.sum_pair (Ne.symm h)] at hle2
          exact hle2
        omega
    obtain ⟨i₀, hi₀⟩ := hex
    rw [Finset.sum_eq_single i₀]
    · simp only [hi₀, implies_true, ↓reduceIte, fromZLinear, MvPolynomial.coeff_sum,
        MvPolynomial.coeff_monomial]
      rw [Finset.sum_eq_single a]
      · simp
      · intro b hb hne
        have hb_z := (Finset.mem_filter.mp hb).2
        have hne_x : (Finsupp.equivFunOnFinite.symm fun j : Fin k ↦ b (Sum.inl j)) ≠
            (Finsupp.equivFunOnFinite.symm fun j : Fin k ↦ a (Sum.inl j)) := by
          intro heq
          apply hne
          ext x
          cases x with
          | inl j => simpa using congr_arg (fun g : Fin k →₀ ℕ ↦ g j) heq
          | inr i' => rw [hb_z i', hi₀ i']
        simp [hne_x.symm]
      · intro hnot; exact (hnot (Finset.mem_filter.mpr ⟨ha, hi₀⟩)).elim
    · intro i' _ hne
      have hnot : ¬ ∀ i'' : Fin n, a (Sum.inr i'') = if i'' = i' then 1 else 0 := by
        intro hall
        have := hall i₀
        rw [hi₀ i₀] at this
        simp [Ne.symm hne] at this
      simp [hnot]
    · intro hnot; exact (hnot (Finset.mem_univ i₀)).elim
  · rw [MvPolynomial.notMem_support_iff.mp ha]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    split_ifs with hi
    · simp only [fromZLinear, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
      refine Finset.sum_eq_zero fun b hb ↦ ?_
      have hb_mem := Finset.mem_filter.mp hb
      have hne_x : (Finsupp.equivFunOnFinite.symm fun j : Fin k ↦ b (Sum.inl j)) ≠
          (Finsupp.equivFunOnFinite.symm fun j : Fin k ↦ a (Sum.inl j)) := by
        intro heq
        have hba : b = a := by
          ext x
          cases x with
          | inl j => simpa using congr_arg (fun g : Fin k →₀ ℕ ↦ g j) heq
          | inr i' => rw [hb_mem.2 i', hi i']
        exact ha (hba ▸ hb_mem.1)
      simp [hne_x.symm]
    · rfl

/-- Total `(t, x)`-degree of a monomial in `Option (Fin k) ⊕ Fin n →₀ ℕ`. -/
def txDeg (β : Option (Fin k) ⊕ Fin n →₀ ℕ) : ℕ :=
  β (Sum.inl none) + ∑ j : Fin k, β (Sum.inl (some j))

theorem txDeg_def (β : Option (Fin k) ⊕ Fin n →₀ ℕ) :
    txDeg β = β (Sum.inl none) + ∑ j : Fin k, β (Sum.inl (some j)) :=
  by rfl

/-- Total `z`-degree of a monomial in `Option (Fin k) ⊕ Fin n →₀ ℕ`. -/
def zDeg (β : Option (Fin k) ⊕ Fin n →₀ ℕ) : ℕ :=
  ∑ i : Fin n, β (Sum.inr i)

theorem zDeg_def (β : Option (Fin k) ⊕ Fin n →₀ ℕ) :
    zDeg β = ∑ i : Fin n, β (Sum.inr i) :=
  by rfl

theorem txDeg_add (a b : Option (Fin k) ⊕ Fin n →₀ ℕ) :
    txDeg (a + b) = txDeg a + txDeg b := by
  simp only [txDeg, add_apply, Finset.sum_add_distrib]
  ring

theorem zDeg_add (a b : Option (Fin k) ⊕ Fin n →₀ ℕ) :
    zDeg (a + b) = zDeg a + zDeg b := by
  simp only [zDeg, add_apply, Finset.sum_add_distrib]

/-- Bihomogeneous component of `P` of `(t, x)`-degree `d` and `z`-degree `e`. -/
noncomputable def bihomogPart (d e : ℕ) (P : MvPolynomial (Option (Fin k) ⊕ Fin n) ℝ) :
    MvPolynomial (Option (Fin k) ⊕ Fin n) ℝ := by
  classical
  exact ∑ β ∈ P.support.filter (fun β ↦ txDeg β = d ∧ zDeg β = e),
    MvPolynomial.monomial β (P.coeff β)

theorem coeff_bihomogPart (d e : ℕ) (P : MvPolynomial (Option (Fin k) ⊕ Fin n) ℝ)
    (β : Option (Fin k) ⊕ Fin n →₀ ℕ) :
    (bihomogPart d e P).coeff β = if txDeg β = d ∧ zDeg β = e then P.coeff β else 0 := by
  classical
  simp only [bihomogPart, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
  by_cases hβ : β ∈ P.support ∧ txDeg β = d ∧ zDeg β = e
  · rw [Finset.sum_eq_single β]
    · simp [hβ.2]
    · intro b _ hne; simp [hne.symm]
    · intro hnot; exact (hnot (Finset.mem_filter.mpr hβ)).elim
  · rw [Finset.sum_eq_zero]
    · split_ifs with hde
      · by_contra hne
        exact hβ ⟨MvPolynomial.mem_support_iff.mpr (Ne.symm hne), hde⟩
      · rfl
    · intro b hb
      have hne : b ≠ β := fun hEq ↦ hβ (hEq ▸ Finset.mem_filter.mp hb)
      simp [hne.symm]

theorem mem_support_bihomogPart (d e : ℕ) (P : MvPolynomial (Option (Fin k) ⊕ Fin n) ℝ)
    (β : Option (Fin k) ⊕ Fin n →₀ ℕ) :
    β ∈ (bihomogPart d e P).support ↔ β ∈ P.support ∧ txDeg β = d ∧ zDeg β = e := by
  rw [MvPolynomial.mem_support_iff, MvPolynomial.mem_support_iff, coeff_bihomogPart]
  split_ifs with h <;> simp [h]

theorem bihomogPart_add (d e : ℕ) (P Q : MvPolynomial (Option (Fin k) ⊕ Fin n) ℝ) :
    bihomogPart d e (P + Q) = bihomogPart d e P + bihomogPart d e Q := by
  ext β
  simp only [AddMonoidAlgebra.coeff_add, add_apply, coeff_bihomogPart]
  split_ifs <;> simp

theorem bihomogPart_mul_of_bihomog {d₀ e₀ : ℕ}
    {P : MvPolynomial (Option (Fin k) ⊕ Fin n) ℝ}
    (hP : ∀ β ∈ P.support, txDeg β = d₀ ∧ zDeg β = e₀)
    (Q : MvPolynomial (Option (Fin k) ⊕ Fin n) ℝ) (d e : ℕ) :
    bihomogPart d e (Q * P) =
      if d₀ ≤ d ∧ e₀ ≤ e then bihomogPart (d - d₀) (e - e₀) Q * P else 0 := by
  classical
  ext β
  rw [coeff_bihomogPart]
  by_cases hde : txDeg β = d ∧ zDeg β = e
  · simp only [hde.1, hde.2, and_self, ↓reduceIte]
    by_cases hle : d₀ ≤ d ∧ e₀ ≤ e
    · simp only [hle.1, hle.2, and_self, ↓reduceIte, MvPolynomial.coeff_mul]
      refine Finset.sum_congr rfl fun xy hxy ↦ ?_
      rw [coeff_bihomogPart]
      by_cases hy : xy.2 ∈ P.support
      · have hxy_add : xy.1 + xy.2 = β := Finset.mem_antidiagonal.mp hxy
        have hP_y := hP xy.2 hy
        have htx : txDeg xy.1 + d₀ = d := by rw [← hP_y.1, ← txDeg_add, hxy_add, hde.1]
        have hz : zDeg xy.1 + e₀ = e := by rw [← hP_y.2, ← zDeg_add, hxy_add, hde.2]
        have hcond : txDeg xy.1 = d - d₀ ∧ zDeg xy.1 = e - e₀ := by omega
        simp only [hcond.1, hcond.2, and_self, ↓reduceIte]
      · rw [MvPolynomial.notMem_support_iff.mp hy, mul_zero, mul_zero]
    · simp only [hle, ↓reduceIte, MvPolynomial.coeff_mul]
      simp only [AddMonoidAlgebra.coeff_zero,
        zero_apply]
      refine Finset.sum_eq_zero fun xy hxy ↦ ?_
      by_cases hy : xy.2 ∈ P.support
      · exfalso
        have hxy_add : xy.1 + xy.2 = β := Finset.mem_antidiagonal.mp hxy
        have hP_y := hP xy.2 hy
        have htx : txDeg xy.1 + d₀ = d := by rw [← hP_y.1, ← txDeg_add, hxy_add, hde.1]
        have hz : zDeg xy.1 + e₀ = e := by rw [← hP_y.2, ← zDeg_add, hxy_add, hde.2]
        exact hle ⟨by omega, by omega⟩
      · rw [MvPolynomial.notMem_support_iff.mp hy, mul_zero]
  · simp only [hde, ↓reduceIte]
    by_cases hle : d₀ ≤ d ∧ e₀ ≤ e
    · simp only [hle.1, hle.2, and_self, ↓reduceIte, MvPolynomial.coeff_mul]
      symm
      refine Finset.sum_eq_zero fun xy hxy ↦ ?_
      rw [coeff_bihomogPart]
      by_cases hy : xy.2 ∈ P.support
      · split_ifs with h1
        · exfalso
          have hxy_add : xy.1 + xy.2 = β := Finset.mem_antidiagonal.mp hxy
          have hP_y := hP xy.2 hy
          have htx : txDeg β = d := by
            rw [← hxy_add, txDeg_add, h1.1, hP_y.1]; omega
          have hz : zDeg β = e := by
            rw [← hxy_add, zDeg_add, h1.2, hP_y.2]; omega
          exact hde ⟨htx, hz⟩
        · exact zero_mul _
      · rw [MvPolynomial.notMem_support_iff.mp hy, mul_zero]
    · simp [hle]

/-- `z`-degree-`e` component of `P : MvPolynomial (Option (Fin k) ⊕ Fin n) ℝ`. -/
noncomputable def zDegPart (e : ℕ) (P : MvPolynomial (Option (Fin k) ⊕ Fin n) ℝ) :
    MvPolynomial (Option (Fin k) ⊕ Fin n) ℝ := by
  classical
  exact ∑ β ∈ P.support.filter (fun β ↦ zDeg β = e),
    MvPolynomial.monomial β (P.coeff β)

theorem coeff_zDegPart (e : ℕ) (P : MvPolynomial (Option (Fin k) ⊕ Fin n) ℝ)
    (β : Option (Fin k) ⊕ Fin n →₀ ℕ) :
    (zDegPart e P).coeff β = if zDeg β = e then P.coeff β else 0 := by
  classical
  simp only [zDegPart, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
  by_cases hβ : β ∈ P.support ∧ zDeg β = e
  · rw [Finset.sum_eq_single β]
    · simp [hβ.2]
    · intro b _ hne; simp [hne.symm]
    · intro hnot; exact (hnot (Finset.mem_filter.mpr hβ)).elim
  · rw [Finset.sum_eq_zero]
    · split_ifs with he
      · by_contra hne
        exact hβ ⟨MvPolynomial.mem_support_iff.mpr (Ne.symm hne), he⟩
      · rfl
    · intro b hb
      have hne : b ≠ β := fun hEq ↦ hβ (hEq ▸ Finset.mem_filter.mp hb)
      simp [hne.symm]

theorem zDegPart_add (e : ℕ) (P Q : MvPolynomial (Option (Fin k) ⊕ Fin n) ℝ) :
    zDegPart e (P + Q) = zDegPart e P + zDegPart e Q := by
  ext β
  simp only [AddMonoidAlgebra.coeff_add, add_apply, coeff_zDegPart]
  split_ifs <;> simp

theorem zDegPart_one_mul_of_zDeg_ge_one {e₀ : ℕ} (he₀ : 1 ≤ e₀)
    {P : MvPolynomial (Option (Fin k) ⊕ Fin n) ℝ}
    (hP : ∀ β ∈ P.support, zDeg β = e₀)
    (Q : MvPolynomial (Option (Fin k) ⊕ Fin n) ℝ) :
    zDegPart 1 (Q * P) = if e₀ = 1 then zDegPart 0 Q * P else 0 := by
  classical
  ext β
  rw [coeff_zDegPart]
  by_cases h1 : zDeg β = 1
  · simp only [h1, ↓reduceIte]
    by_cases he1 : e₀ = 1
    · simp only [he1, ↓reduceIte, MvPolynomial.coeff_mul]
      refine Finset.sum_congr rfl fun xy hxy ↦ ?_
      rw [coeff_zDegPart]
      by_cases hy : xy.2 ∈ P.support
      · have hxy_add : xy.1 + xy.2 = β := Finset.mem_antidiagonal.mp hxy
        have hz2 : zDeg xy.2 = 1 := he1 ▸ hP xy.2 hy
        have hz1 : zDeg xy.1 = 0 := by
          have := congr_arg zDeg hxy_add
          rw [zDeg_add, hz2, h1] at this
          omega
        simp only [hz1, ↓reduceIte]
      · rw [MvPolynomial.notMem_support_iff.mp hy, mul_zero, mul_zero]
    · simp only [he1, ↓reduceIte, MvPolynomial.coeff_mul]
      simp only [AddMonoidAlgebra.coeff_zero, zero_apply]
      refine Finset.sum_eq_zero fun xy hxy ↦ ?_
      by_cases hy : xy.2 ∈ P.support
      · exfalso
        have hxy_add : xy.1 + xy.2 = β := Finset.mem_antidiagonal.mp hxy
        have hz2 : zDeg xy.2 = e₀ := hP xy.2 hy
        have := congr_arg zDeg hxy_add
        rw [zDeg_add, hz2, h1] at this
        omega
      · rw [MvPolynomial.notMem_support_iff.mp hy, mul_zero]
  · simp only [h1, ↓reduceIte]
    by_cases he1 : e₀ = 1
    · simp only [he1, ↓reduceIte, MvPolynomial.coeff_mul]
      symm
      refine Finset.sum_eq_zero fun xy hxy ↦ ?_
      rw [coeff_zDegPart]
      by_cases hy : xy.2 ∈ P.support
      · split_ifs with hz1
        · exfalso
          have hxy_add : xy.1 + xy.2 = β := Finset.mem_antidiagonal.mp hxy
          have hz2 : zDeg xy.2 = 1 := he1 ▸ hP xy.2 hy
          have := congr_arg zDeg hxy_add
          rw [zDeg_add, hz1, hz2] at this
          exact h1 this.symm
        · exact zero_mul _
      · rw [MvPolynomial.notMem_support_iff.mp hy, mul_zero]
    · simp [he1]

/-- `x`-homogenization of `p : MvPolynomial (Fin k ⊕ Fin n) ℝ` using homogenizing variable
`Sum.inl none`. -/
noncomputable def xHomog (p : MvPolynomial (Fin k ⊕ Fin n) ℝ) :
    MvPolynomial (Option (Fin k) ⊕ Fin n) ℝ := by
  classical
  let D : ℕ := p.support.sup fun a ↦ ∑ j : Fin k, a (Sum.inl j)
  exact ∑ a ∈ p.support,
    MvPolynomial.monomial
      (Finsupp.single (Sum.inl none) (D - ∑ j : Fin k, a (Sum.inl j)) +
        Finsupp.mapDomain (Sum.map some id) a)
      (p.coeff a)

/-- Dehomogenization setting the homogenizing variable `Sum.inl none` to `1`. -/
noncomputable def dehomog (k n : ℕ) :
    MvPolynomial (Option (Fin k) ⊕ Fin n) ℝ →+* MvPolynomial (Fin k ⊕ Fin n) ℝ :=
  MvPolynomial.eval₂Hom MvPolynomial.C fun x ↦
    match x with
    | Sum.inl none => 1
    | Sum.inl (some j) => MvPolynomial.X (Sum.inl j)
    | Sum.inr i => MvPolynomial.X (Sum.inr i)

/-- Project an `(Option (Fin k) ⊕ Fin n)`-polynomial to `MvPolynomial (Fin k) ℝ` by setting
`t ↦ 1` and `z_i ↦ 0`. -/
noncomputable def dehomogZZero (k n : ℕ) :
    MvPolynomial (Option (Fin k) ⊕ Fin n) ℝ →+* MvPolynomial (Fin k) ℝ :=
  MvPolynomial.eval₂Hom MvPolynomial.C fun x ↦
    match x with
    | Sum.inl none => 1
    | Sum.inl (some j) => MvPolynomial.X j
    | Sum.inr _ => 0

theorem dehomog_monomial (β : Option (Fin k) ⊕ Fin n →₀ ℕ) (r : ℝ) :
    dehomog k n (MvPolynomial.monomial β r) =
      MvPolynomial.monomial
        (Finsupp.equivFunOnFinite.symm fun x : Fin k ⊕ Fin n ↦
          match x with
          | Sum.inl j => β (Sum.inl (some j))
          | Sum.inr i => β (Sum.inr i))
        r := by
  classical
  rw [dehomog, MvPolynomial.eval₂Hom_monomial]
  have hprod :
      β.prod (fun x d ↦
        (match x with
        | Sum.inl none => (1 : MvPolynomial (Fin k ⊕ Fin n) ℝ)
        | Sum.inl (some j) => MvPolynomial.X (Sum.inl j)
        | Sum.inr i => MvPolynomial.X (Sum.inr i)) ^ d) =
      MvPolynomial.monomial
        (Finsupp.equivFunOnFinite.symm fun x : Fin k ⊕ Fin n ↦
          match x with
          | Sum.inl j => β (Sum.inl (some j))
          | Sum.inr i => β (Sum.inr i))
        (1 : ℝ) := by
    rw [Finsupp.prod_of_support_subset β (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _)]
    rw [Fintype.prod_sum_type, Fintype.prod_option]
    simp only [one_pow, one_mul]
    have hmon : ∀ a : Fin k ⊕ Fin n →₀ ℕ,
        MvPolynomial.monomial a (1 : ℝ) =
          (∏ j : Fin k, MvPolynomial.X (Sum.inl j) ^ a (Sum.inl j)) *
          (∏ i : Fin n, MvPolynomial.X (Sum.inr i) ^ a (Sum.inr i)) := by
      intro a
      rw [MvPolynomial.monomial_eq, map_one, one_mul,
        Finsupp.prod_of_support_subset a (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _),
        Fintype.prod_sum_type]
    rw [hmon]
    simp
  rw [hprod, MvPolynomial.C_mul_monomial, mul_one]

theorem dehomog_eq_rename_dehomogZZero {Q : MvPolynomial (Option (Fin k) ⊕ Fin n) ℝ}
    (hQ : ∀ β ∈ Q.support, zDeg β = 0) :
    dehomog k n Q = MvPolynomial.rename Sum.inl (dehomogZZero k n Q) := by
  classical
  conv_lhs => rw [Q.as_sum]
  conv_rhs => rw [Q.as_sum]
  rw [map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun β hβ ↦ ?_
  have hz0 : ∀ i : Fin n, β (Sum.inr i) = 0 := by
    have hsum := hQ β hβ
    simp only [zDeg] at hsum
    intro i
    have hle := Finset.single_le_sum (f := fun i' : Fin n ↦ β (Sum.inr i'))
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    omega
  rw [dehomog_monomial, dehomogZZero, MvPolynomial.eval₂Hom_monomial, map_mul,
    MvPolynomial.rename_C]
  have hprod :
      β.prod (fun x d ↦
        (match x with
        | Sum.inl none => (1 : MvPolynomial (Fin k) ℝ)
        | Sum.inl (some j) => MvPolynomial.X j
        | Sum.inr _ => 0) ^ d) =
      MvPolynomial.monomial
        (Finsupp.equivFunOnFinite.symm fun j : Fin k ↦ β (Sum.inl (some j))) (1 : ℝ) := by
    rw [Finsupp.prod_of_support_subset β (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _),
      Fintype.prod_sum_type, Fintype.prod_option]
    simp only [one_pow, one_mul]
    have h1 : ∏ i : Fin n, (0 : MvPolynomial (Fin k) ℝ) ^ β (Sum.inr i) = 1 :=
      Finset.prod_eq_one fun i _ ↦ by rw [hz0 i, pow_zero]
    rw [h1, mul_one, MvPolynomial.monomial_eq, map_one, one_mul,
      Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _)]
    simp
  rw [hprod, MvPolynomial.rename_monomial, MvPolynomial.C_mul_monomial, mul_one]
  refine congr_arg (fun a ↦ MvPolynomial.monomial a _) ?_
  ext x
  cases x with
  | inl j =>
    simp only [Finsupp.coe_equivFunOnFinite_symm]
    symm
    rw [Finsupp.mapDomain_apply_of_injective Sum.inl_injective]
    simp
  | inr i =>
    simp only [Finsupp.coe_equivFunOnFinite_symm, hz0 i]
    symm
    exact Finsupp.mapDomain_of_notMem_range _ _ (by rintro ⟨j, hj⟩; cases hj)

theorem dehomog_xHomog (p : MvPolynomial (Fin k ⊕ Fin n) ℝ) :
    dehomog k n (xHomog p) = p := by
  classical
  unfold xHomog
  rw [map_sum]
  calc
    ∑ a ∈ p.support, dehomog k n (MvPolynomial.monomial
        (Finsupp.single (Sum.inl none)
          ((p.support.sup fun a' ↦ ∑ j : Fin k, a' (Sum.inl j)) -
            ∑ j : Fin k, a (Sum.inl j)) +
          Finsupp.mapDomain (Sum.map some id) a)
        (p.coeff a))
      = ∑ a ∈ p.support, MvPolynomial.monomial a (p.coeff a) := by
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [dehomog_monomial]
          refine congr_arg (fun a ↦ MvPolynomial.monomial a _) ?_
          ext x
          cases x with
          | inl j =>
            simp only [Finsupp.coe_equivFunOnFinite_symm, add_apply,
              Finsupp.single_eq_of_ne (by simp : (Sum.inl (some j) : Option (Fin k) ⊕ Fin n) ≠
                Sum.inl none), zero_add]
            have hinj : Function.Injective (Sum.map (@some (Fin k)) (@id (Fin n))) :=
              Sum.map_injective.mpr ⟨Option.some_injective _, Function.injective_id⟩
            exact Finsupp.mapDomain_apply_of_injective hinj a (Sum.inl j)
          | inr i =>
            simp only [Finsupp.coe_equivFunOnFinite_symm, add_apply,
              Finsupp.single_eq_of_ne (by simp : (Sum.inr i : Option (Fin k) ⊕ Fin n) ≠
                Sum.inl none), zero_add]
            have hinj : Function.Injective (Sum.map (@some (Fin k)) (@id (Fin n))) :=
              Sum.map_injective.mpr ⟨Option.some_injective _, Function.injective_id⟩
            exact Finsupp.mapDomain_apply_of_injective hinj a (Sum.inr i)
    _ = p := p.as_sum.symm

theorem xHomog_bihomog_of_isZLinear {p : MvPolynomial (Fin k ⊕ Fin n) ℝ} (hp : IsZLinear p) :
    ∃ D : ℕ, ∀ β ∈ (xHomog p).support, txDeg β = D ∧ zDeg β = 1 := by
  classical
  let D : ℕ := p.support.sup fun a ↦ ∑ j : Fin k, a (Sum.inl j)
  refine ⟨D, fun β hβ ↦ ?_⟩
  rw [MvPolynomial.mem_support_iff, xHomog, MvPolynomial.coeff_sum] at hβ
  obtain ⟨a, ha, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hβ
  rw [MvPolynomial.coeff_monomial] at hne
  split_ifs at hne with hEq
  · subst hEq
    have hle : (∑ j : Fin k, a (Sum.inl j)) ≤ D :=
      Finset.le_sup (f := fun a' : Fin k ⊕ Fin n →₀ ℕ ↦ ∑ j : Fin k, a' (Sum.inl j)) ha
    have hinj : Function.Injective (Sum.map (@some (Fin k)) (@id (Fin n))) :=
      Sum.map_injective.mpr ⟨Option.some_injective _, Function.injective_id⟩
    have h0 : (Finsupp.mapDomain (Sum.map some id) a) (Sum.inl none) = 0 :=
      Finsupp.mapDomain_of_notMem_range _ _ (by rintro ⟨x, hx⟩; cases x <;> simp at hx)
    have htx : txDeg (Finsupp.single (Sum.inl none) (D - ∑ j : Fin k, a (Sum.inl j)) +
        Finsupp.mapDomain (Sum.map some id) a) = D := by
      simp only [txDeg, add_apply, Finsupp.single_eq_same, h0, add_zero]
      have hsum : ∀ j : Fin k,
          (Finsupp.single (Sum.inl none : Option (Fin k) ⊕ Fin n)
            (D - ∑ j' : Fin k, a (Sum.inl j')))
            (Sum.inl (some j)) +
          (Finsupp.mapDomain (Sum.map some id) a) (Sum.inl (some j)) = a (Sum.inl j) := by
        intro j
        rw [Finsupp.single_eq_of_ne (by simp), zero_add]
        exact Finsupp.mapDomain_apply_of_injective hinj a (Sum.inl j)
      simp only [hsum]
      omega
    have hz : zDeg (Finsupp.single (Sum.inl none) (D - ∑ j : Fin k, a (Sum.inl j)) +
        Finsupp.mapDomain (Sum.map some id) a) = 1 := by
      simp only [zDeg, add_apply]
      have hsum : ∀ i : Fin n,
          (Finsupp.single (Sum.inl none : Option (Fin k) ⊕ Fin n)
            (D - ∑ j' : Fin k, a (Sum.inl j'))) (Sum.inr i) +
          (Finsupp.mapDomain (Sum.map some id) a) (Sum.inr i) = a (Sum.inr i) := by
        intro i
        rw [Finsupp.single_eq_of_ne (by simp), zero_add]
        exact Finsupp.mapDomain_apply_of_injective hinj a (Sum.inr i)
      simp only [hsum]
      exact hp a ha
    exact ⟨htx, hz⟩
  · exact (hne rfl).elim

theorem isZLinear_toZLinear (f : Fin n → MvPolynomial (Fin k) ℝ) :
    IsZLinear (toZLinear f) := by
  intro a ha
  rw [MvPolynomial.mem_support_iff, coeff_toZLinear] at ha
  obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero ha
  split_ifs at hi with hz
  · simp [hz]
  · exact (hi rfl).elim

theorem toZLinear_smul (q : MvPolynomial (Fin k) ℝ) (f : Fin n → MvPolynomial (Fin k) ℝ) :
    MvPolynomial.rename Sum.inl q * toZLinear f = toZLinear (q • f) := by
  simp only [toZLinear, Finset.mul_sum, Pi.smul_apply, smul_eq_mul, map_mul, mul_assoc]

end UniversalShiftedBasis

end PaperLib
