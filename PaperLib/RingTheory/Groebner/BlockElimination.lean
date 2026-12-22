module

public import TauCeti.RingTheory.MvPolynomial.Groebner.Basic
public import TauCeti.RingTheory.MvPolynomial.ZariskiClosure

import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import TauCeti.RingTheory.MvPolynomial.Groebner.Colon

/-!
# Block Elimination Orders, Geometric Extension, and Implicitization

This module develops block product (`MonomialOrder.sumLex`) and single-variable
(`MonomialOrder.optionLex`) elimination monomial orders, the Geometric Extension Theorem via
Sylvester resultants (with hyperbola sharpness), and polynomial and rational implicitization via
graph ideals and Rabinowitsch localization.

## Main declarations

- `MonomialOrder.sumLex`, `MonomialOrder.optionLex`,
  `MonomialOrder.mem_range_rename_inr_iff_coe_support_degree_sumLex_subset`,
  `MonomialOrder.mem_range_rename_some_iff_coe_support_degree_optionLex_subset`: block and
  single-variable elimination monomial orders and leading-exponent subring tests.
- `MonomialOrder.IsGroebnerBasis.comap_rename_sumLex`,
  `MonomialOrder.IsGroebnerBasis.comap_rename_optionLex`,
  `MonomialOrder.IsGroebnerBasis.comap_map_algebraMap_away_optionLex`,
  `MonomialOrder.IsGroebnerBasis.colon_singleton_eq_span_optionLex`: elimination, saturation, and
  colon ideal Gröbner basis theorems.
- `MvPolynomial.exists_forall_aeval_option_eq_zero`,
  `MvPolynomial.exists_mem_zeroLocus_option_of_leadingCoeff_ne_zero`,
  `MvPolynomial.exists_mem_zeroLocus_span_option`,
  `MvPolynomial.not_exists_mem_zeroLocus_hyperbola_zero`: Geometric Extension Theorem and sharpness.
- `MvPolynomial.vanishingIdeal_range_aeval_eq_comap_graph`, `MvPolynomial.rabinowitschGraphIdeal`,
  `MvPolynomial.nonempty_forall_aeval_ne_zero`,
  `MvPolynomial.vanishingIdeal_rationalImage_eq_comap_rabinowitsch`,
  `MvPolynomial.zeroLocus_comap_rabinowitsch_eq_zariskiClosure`: polynomial and rational
  implicitization via graph elimination.

## References

* Andrés Corrada-Emmanuel, *Streaming algorithms for evaluating noisy judges on unlabeled data
  -- binary classification*, arXiv:2306.01726 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped MonomialOrder

namespace MonomialOrder

open Finsupp MvPolynomial

section SumLex

variable {σ₁ σ₂ : Type*}

/-- Block product monomial order on `σ₁ ⊕ σ₂`, comparing the `σ₁`-component under `m₁` first and
breaking ties on the `σ₂`-component under `m₂` via the lexicographic product `m₁.syn ×ₗ m₂.syn`. -/
noncomputable def sumLex (m₁ : MonomialOrder σ₁) (m₂ : MonomialOrder σ₂) :
    MonomialOrder (σ₁ ⊕ σ₂) where
  syn := m₁.syn ×ₗ m₂.syn
  toSyn := sumFinsuppAddEquivProdFinsupp.trans
    ((m₁.toSyn.prodCongr m₂.toSyn).trans (toLexAddEquiv (m₁.syn × m₂.syn)))
  toSyn_monotone a b hab := by
    refine Prod.Lex.le_iff.2 ?_
    have h₁ : a.comapDomain Sum.inl Sum.inl_injective.injOn ≤
        b.comapDomain Sum.inl Sum.inl_injective.injOn := fun i ↦ hab (Sum.inl i)
    have h₂ : a.comapDomain Sum.inr Sum.inr_injective.injOn ≤
        b.comapDomain Sum.inr Sum.inr_injective.injOn := fun j ↦ hab (Sum.inr j)
    rcases lt_or_eq_of_le (m₁.toSyn_monotone h₁) with hlt | heq
    · exact Or.inl hlt
    · exact Or.inr ⟨heq, m₂.toSyn_monotone h₂⟩

/-- Definitional specification of the `toSyn` equivalence for `MonomialOrder.sumLex`. -/
theorem sumLex_def (m₁ : MonomialOrder σ₁) (m₂ : MonomialOrder σ₂) (a : σ₁ ⊕ σ₂ →₀ ℕ) :
    (m₁.sumLex m₂).toSyn a =
      toLex (m₁.toSyn (a.comapDomain Sum.inl Sum.inl_injective.injOn),
        m₂.toSyn (a.comapDomain Sum.inr Sum.inr_injective.injOn)) :=
  rfl

variable {m₁ : MonomialOrder σ₁} {m₂ : MonomialOrder σ₂}

/-- Weak comparison in `m₁.sumLex m₂` compares the `Sum.inl` projection under `m₁` first and breaks
ties on the `Sum.inr` projection under `m₂`. -/
@[grind =]
theorem sumLex_le_iff {a b : σ₁ ⊕ σ₂ →₀ ℕ} :
    a ≼[m₁.sumLex m₂] b ↔
      a.comapDomain Sum.inl Sum.inl_injective.injOn ≺[m₁]
          b.comapDomain Sum.inl Sum.inl_injective.injOn ∨
        a.comapDomain Sum.inl Sum.inl_injective.injOn =
            b.comapDomain Sum.inl Sum.inl_injective.injOn ∧
          a.comapDomain Sum.inr Sum.inr_injective.injOn ≼[m₂]
            b.comapDomain Sum.inr Sum.inr_injective.injOn :=
  (Prod.Lex.le_iff (x := (m₁.sumLex m₂).toSyn a) (y := (m₁.sumLex m₂).toSyn b)).trans
    (or_congr_right (and_congr_left' m₁.toSyn.injective.eq_iff))

/-- Strict comparison in `m₁.sumLex m₂` compares the `Sum.inl` projection under `m₁` first and
breaks ties on the `Sum.inr` projection under `m₂`. -/
@[grind =]
theorem sumLex_lt_iff {a b : σ₁ ⊕ σ₂ →₀ ℕ} :
    a ≺[m₁.sumLex m₂] b ↔
      a.comapDomain Sum.inl Sum.inl_injective.injOn ≺[m₁]
          b.comapDomain Sum.inl Sum.inl_injective.injOn ∨
        a.comapDomain Sum.inl Sum.inl_injective.injOn =
            b.comapDomain Sum.inl Sum.inl_injective.injOn ∧
          a.comapDomain Sum.inr Sum.inr_injective.injOn ≺[m₂]
            b.comapDomain Sum.inr Sum.inr_injective.injOn :=
  (Prod.Lex.lt_iff (x := (m₁.sumLex m₂).toSyn a) (y := (m₁.sumLex m₂).toSyn b)).trans
    (or_congr_right (and_congr_left' m₁.toSyn.injective.eq_iff))

private lemma comapDomain_inl_mapDomain_inl (a : σ₁ →₀ ℕ) :
    (a.mapDomain (Sum.inl : σ₁ → σ₁ ⊕ σ₂)).comapDomain Sum.inl Sum.inl_injective.injOn = a := by
  ext i
  simp [Sum.inl_injective]

private lemma comapDomain_inr_mapDomain_inl (a : σ₁ →₀ ℕ) :
    (a.mapDomain (Sum.inl : σ₁ → σ₁ ⊕ σ₂)).comapDomain Sum.inr Sum.inr_injective.injOn = 0 := by
  ext j
  rw [comapDomain_apply, FunLike.coe_zero, Pi.zero_apply, mapDomain_of_notMem_range]
  simp

private lemma comapDomain_inl_mapDomain_inr (a : σ₂ →₀ ℕ) :
    (a.mapDomain (Sum.inr : σ₂ → σ₁ ⊕ σ₂)).comapDomain Sum.inl Sum.inl_injective.injOn = 0 := by
  ext i
  rw [comapDomain_apply, FunLike.coe_zero, Pi.zero_apply, mapDomain_of_notMem_range]
  simp

private lemma comapDomain_inr_mapDomain_inr (a : σ₂ →₀ ℕ) :
    (a.mapDomain (Sum.inr : σ₂ → σ₁ ⊕ σ₂)).comapDomain Sum.inr Sum.inr_injective.injOn = a := by
  ext j
  simp [Sum.inr_injective]

/-- Restricting `m₁.sumLex m₂` along `Sum.inl` recovers `m₁`. -/
@[simp high]
theorem mapDomain_inl_sumLex_le_iff {a b : σ₁ →₀ ℕ} :
    a.mapDomain Sum.inl ≼[m₁.sumLex m₂] b.mapDomain Sum.inl ↔ a ≼[m₁] b := by
  rw [sumLex_le_iff, comapDomain_inl_mapDomain_inl, comapDomain_inl_mapDomain_inl,
    comapDomain_inr_mapDomain_inl, comapDomain_inr_mapDomain_inl]
  simp only [le_refl, and_true, ← m₁.toSyn.injective.eq_iff, ← le_iff_lt_or_eq]

/-- Strict comparison of `Sum.inl` exponents in `m₁.sumLex m₂` recovers `m₁`. -/
@[simp high]
theorem mapDomain_inl_sumLex_lt_iff {a b : σ₁ →₀ ℕ} :
    a.mapDomain Sum.inl ≺[m₁.sumLex m₂] b.mapDomain Sum.inl ↔ a ≺[m₁] b := by
  rw [sumLex_lt_iff, comapDomain_inl_mapDomain_inl, comapDomain_inl_mapDomain_inl,
    comapDomain_inr_mapDomain_inl, comapDomain_inr_mapDomain_inl]
  simp

/-- Restricting `m₁.sumLex m₂` along `Sum.inr` recovers `m₂`. -/
@[simp high]
theorem mapDomain_inr_sumLex_le_iff {a b : σ₂ →₀ ℕ} :
    a.mapDomain Sum.inr ≼[m₁.sumLex m₂] b.mapDomain Sum.inr ↔ a ≼[m₂] b := by
  rw [sumLex_le_iff, comapDomain_inl_mapDomain_inr, comapDomain_inl_mapDomain_inr,
    comapDomain_inr_mapDomain_inr, comapDomain_inr_mapDomain_inr]
  simp

/-- Strict comparison of `Sum.inr` exponents in `m₁.sumLex m₂` recovers `m₂`. -/
@[simp high]
theorem mapDomain_inr_sumLex_lt_iff {a b : σ₂ →₀ ℕ} :
    a.mapDomain Sum.inr ≺[m₁.sumLex m₂] b.mapDomain Sum.inr ↔ a ≺[m₂] b := by
  rw [sumLex_lt_iff, comapDomain_inl_mapDomain_inr, comapDomain_inl_mapDomain_inr,
    comapDomain_inr_mapDomain_inr, comapDomain_inr_mapDomain_inr]
  simp

/-- Every exponent involving at least one `σ₁` variable strictly dominates every exponent supported
in `σ₂` under `m₁.sumLex m₂`. -/
theorem mapDomain_inr_sumLex_lt_of_inl_ne_zero (a : σ₂ →₀ ℕ) {b : σ₁ ⊕ σ₂ →₀ ℕ}
    (hb : b.comapDomain Sum.inl Sum.inl_injective.injOn ≠ 0) :
    a.mapDomain Sum.inr ≺[m₁.sumLex m₂] b := by
  rw [sumLex_lt_iff, comapDomain_inl_mapDomain_inr]
  refine Or.inl ?_
  rw [map_zero, m₁.toSyn_lt_iff_ne_zero, ne_eq, m₁.toSyn_eq_zero_iff]
  exact hb

/-- Downward support-containment for `m₁.sumLex m₂`: any exponent below an exponent supported in
`Set.range Sum.inr` is itself supported in `Set.range Sum.inr`. -/
theorem coe_support_subset_range_inr_of_sumLex_le {a b : σ₁ ⊕ σ₂ →₀ ℕ}
    (hab : a ≼[m₁.sumLex m₂] b)
    (hb : ↑b.support ⊆ Set.range (Sum.inr : σ₂ → σ₁ ⊕ σ₂)) :
    ↑a.support ⊆ Set.range (Sum.inr : σ₂ → σ₁ ⊕ σ₂) := by
  have hb0 : b.comapDomain Sum.inl Sum.inl_injective.injOn = 0 := by
    ext i
    rw [comapDomain_apply, FunLike.coe_zero, Pi.zero_apply]
    by_contra hbi
    obtain ⟨j, hj⟩ := hb (mem_support_iff.2 hbi)
    exact Sum.inr_ne_inl hj
  have ha0 : a.comapDomain Sum.inl Sum.inl_injective.injOn = 0 := by
    rcases sumLex_le_iff.1 hab with hlt | ⟨heq, -⟩
    · rw [hb0, map_zero] at hlt
      exact absurd hlt (not_lt_of_ge (m₁.zero_le _))
    · exact heq.trans hb0
  rintro (i | j) hx
  · exfalso
    have hai : (a.comapDomain Sum.inl Sum.inl_injective.injOn) i = 0 := by simp [ha0]
    exact mem_support_iff.1 hx hai
  · exact ⟨j, rfl⟩

/-- Leading-monomial subring membership test for `m₁.sumLex m₂`: a polynomial in
`MvPolynomial (σ₁ ⊕ σ₂) R` belongs to the image of `rename Sum.inr` if and only if its
`m₁.sumLex m₂`-leading exponent is supported in `Set.range Sum.inr`. -/
theorem mem_range_rename_inr_iff_coe_support_degree_sumLex_subset {R : Type*} [CommSemiring R]
    {f : MvPolynomial (σ₁ ⊕ σ₂) R} :
    f ∈ Set.range (MvPolynomial.rename (R := R) (Sum.inr : σ₂ → σ₁ ⊕ σ₂)) ↔
      ↑((m₁.sumLex m₂).degree f).support ⊆ Set.range (Sum.inr : σ₂ → σ₁ ⊕ σ₂) := by
  refine ⟨?_, fun hdeg ↦ ?_⟩
  · rintro ⟨g, rfl⟩
    rw [degree_rename (m := m₁.sumLex m₂) (m' := m₂)
      (fun _ _ ↦ mapDomain_inr_sumLex_le_iff.symm)]
    intro x hx
    by_contra hx_not
    exact (mem_support_iff.1 hx) (mapDomain_of_notMem_range _ _ hx_not)
  · exact exists_rename_eq_of_coe_support_degree_subset
      (fun _ _ ↦ coe_support_subset_range_inr_of_sumLex_le) hdeg

/-- Block elimination theorem for `m₁.sumLex m₂`: the members of an `m₁.sumLex m₂`-Gröbner basis
`G` of `I` involving only `Sum.inr` variables form an `m₂`-Gröbner basis of
`I.comap (rename Sum.inr)`. -/
theorem IsGroebnerBasis.comap_rename_sumLex {R : Type*} [CommSemiring R]
    {G : Set (MvPolynomial (σ₁ ⊕ σ₂) R)} {I : Ideal (MvPolynomial (σ₁ ⊕ σ₂) R)}
    (h : (m₁.sumLex m₂).IsGroebnerBasis G I) :
    m₂.IsGroebnerBasis (rename Sum.inr ⁻¹' G)
      (I.comap (RingHomClass.toRingHom (rename Sum.inr))) :=
  h.comap_rename (fun _ _ ↦ mapDomain_inr_sumLex_le_iff.symm)
    fun _ _ ↦ coe_support_subset_range_inr_of_sumLex_le

/-- Over a commutative ring, the members of an `m₁.sumLex m₂`-Gröbner basis of `I` involving only
`Sum.inr` variables generate the elimination ideal `I.comap (rename Sum.inr)`. -/
theorem IsGroebnerBasis.comap_rename_sumLex_eq_span {R : Type*} [CommRing R]
    {G : Set (MvPolynomial (σ₁ ⊕ σ₂) R)} {I : Ideal (MvPolynomial (σ₁ ⊕ σ₂) R)}
    (h : (m₁.sumLex m₂).IsGroebnerBasis G I) :
    I.comap (RingHomClass.toRingHom (rename Sum.inr)) = Ideal.span (rename Sum.inr ⁻¹' G) :=
  h.comap_rename_sumLex.ideal_eq_span

end SumLex

section OptionLex

variable {σ : Type*}

/-- Single-variable elimination monomial order on `Option σ`, comparing the `none`-exponent in `ℕ`
first and breaking ties on the `Option.some` variables via `m` on `ℕ ×ₗ m.syn`. -/
noncomputable def optionLex (m : MonomialOrder σ) : MonomialOrder (Option σ) where
  syn := ℕ ×ₗ m.syn
  toSyn :=
    { toFun d := toLex (d none, m.toSyn d.some)
      invFun x := (m.toSyn.symm (ofLex x).2).optionElim (ofLex x).1
      left_inv d := by simp
      right_inv x := by simp
      map_add' a b := by
        apply ofLex.injective
        ext
        · rfl
        · simp [some_add, map_add] }
  toSyn_monotone a b hab := by
    refine Prod.Lex.le_iff.2 ?_
    rcases lt_or_eq_of_le (hab none) with hlt | heq
    · exact Or.inl hlt
    · exact Or.inr ⟨heq, m.toSyn_monotone fun i ↦ hab (Option.some i)⟩

/-- Definitional specification of `toSyn` for `MonomialOrder.optionLex`. -/
theorem optionLex_def (m : MonomialOrder σ) (d : Option σ →₀ ℕ) :
    m.optionLex.toSyn d = toLex (d none, m.toSyn d.some) :=
  rfl

variable {m : MonomialOrder σ}

/-- Weak comparison in `m.optionLex` compares the `none`-exponent first and breaks ties on
`Finsupp.some` under `m`. -/
@[grind =]
theorem optionLex_le_iff {a b : Option σ →₀ ℕ} :
    a ≼[m.optionLex] b ↔ a none < b none ∨ a none = b none ∧ a.some ≼[m] b.some :=
  Prod.Lex.le_iff

/-- Strict comparison in `m.optionLex` compares the `none`-exponent first and breaks ties on
`Finsupp.some` under `m`. -/
@[grind =]
theorem optionLex_lt_iff {a b : Option σ →₀ ℕ} :
    a ≺[m.optionLex] b ↔ a none < b none ∨ a none = b none ∧ a.some ≺[m] b.some :=
  Prod.Lex.lt_iff

private lemma mapDomain_some_apply_none (a : σ →₀ ℕ) :
    (a.mapDomain Option.some) none = 0 := by
  rw [mapDomain_of_notMem_range]
  simp

private lemma some_mapDomain_some (a : σ →₀ ℕ) :
    (a.mapDomain Option.some).some = a := by
  ext i
  simp [Option.some_injective]

/-- Restricting `m.optionLex` along `Option.some` recovers `m`. -/
@[simp high]
theorem mapDomain_some_optionLex_le_iff {a b : σ →₀ ℕ} :
    a.mapDomain Option.some ≼[m.optionLex] b.mapDomain Option.some ↔ a ≼[m] b := by
  rw [optionLex_le_iff, mapDomain_some_apply_none, mapDomain_some_apply_none,
    some_mapDomain_some, some_mapDomain_some]
  simp

/-- Strict comparison of `Option.some` exponents in `m.optionLex` recovers `m`. -/
@[simp high]
theorem mapDomain_some_optionLex_lt_iff {a b : σ →₀ ℕ} :
    a.mapDomain Option.some ≺[m.optionLex] b.mapDomain Option.some ↔ a ≺[m] b := by
  rw [optionLex_lt_iff, mapDomain_some_apply_none, mapDomain_some_apply_none,
    some_mapDomain_some, some_mapDomain_some]
  simp

/-- Every exponent with positive `none`-exponent strictly dominates every exponent supported in
`Option.some` under `m.optionLex`. -/
theorem mapDomain_some_optionLex_lt_of_none_ne_zero (a : σ →₀ ℕ) {b : Option σ →₀ ℕ}
    (hb : b none ≠ 0) :
    a.mapDomain Option.some ≺[m.optionLex] b := by
  rw [optionLex_lt_iff, mapDomain_some_apply_none]
  exact Or.inl (Nat.pos_of_ne_zero hb)

/-- Downward support-containment for `m.optionLex`: any exponent below an exponent supported in
`Set.range Option.some` is itself supported in `Set.range Option.some`. -/
theorem coe_support_subset_range_some_of_optionLex_le {a b : Option σ →₀ ℕ}
    (hab : a ≼[m.optionLex] b)
    (hb : ↑b.support ⊆ Set.range (Option.some : σ → Option σ)) :
    ↑a.support ⊆ Set.range (Option.some : σ → Option σ) := by
  have hb0 : b none = 0 := by
    by_contra hbn
    obtain ⟨i, hi⟩ := hb (mem_support_iff.2 hbn)
    exact Option.some_ne_none i hi
  have ha0 : a none = 0 := by
    rcases optionLex_le_iff.1 hab with hlt | ⟨heq, -⟩
    · rw [hb0] at hlt
      exact absurd hlt (Nat.not_lt_zero _)
    · exact heq.trans hb0
  rintro (_ | i) hx
  · exact absurd ha0 (mem_support_iff.1 hx)
  · exact ⟨i, rfl⟩

/-- Leading-monomial subring membership test for `m.optionLex`: a polynomial in
`MvPolynomial (Option σ) R` belongs to the image of `rename Option.some` if and only if its
`m.optionLex`-leading exponent is supported in `Set.range Option.some`. -/
theorem mem_range_rename_some_iff_coe_support_degree_optionLex_subset {R : Type*} [CommSemiring R]
    {f : MvPolynomial (Option σ) R} :
    f ∈ Set.range (MvPolynomial.rename (R := R) (Option.some : σ → Option σ)) ↔
      ↑(m.optionLex.degree f).support ⊆ Set.range (Option.some : σ → Option σ) := by
  refine ⟨?_, fun hdeg ↦ ?_⟩
  · rintro ⟨g, rfl⟩
    rw [degree_rename (m := m.optionLex) (m' := m)
      (fun _ _ ↦ mapDomain_some_optionLex_le_iff.symm)]
    intro x hx
    by_contra hx_not
    exact (mem_support_iff.1 hx) (mapDomain_of_notMem_range _ _ hx_not)
  · exact exists_rename_eq_of_coe_support_degree_subset
      (fun _ _ ↦ coe_support_subset_range_some_of_optionLex_le) hdeg

/-- Single-variable elimination theorem for `m.optionLex`: the members of an `m.optionLex`-Gröbner
basis `G` of `I` free of `X none` form an `m`-Gröbner basis of `I.comap (rename Option.some)`. -/
theorem IsGroebnerBasis.comap_rename_optionLex {R : Type*} [CommSemiring R]
    {G : Set (MvPolynomial (Option σ) R)} {I : Ideal (MvPolynomial (Option σ) R)}
    (h : m.optionLex.IsGroebnerBasis G I) :
    m.IsGroebnerBasis (rename Option.some ⁻¹' G)
      (I.comap (RingHomClass.toRingHom (rename Option.some))) :=
  h.comap_rename (fun _ _ ↦ mapDomain_some_optionLex_le_iff.symm)
    fun _ _ ↦ coe_support_subset_range_some_of_optionLex_le

/-- Over a commutative ring, the members of an `m.optionLex`-Gröbner basis of `I` free of `X none`
generate `I.comap (rename Option.some)`. -/
theorem IsGroebnerBasis.comap_rename_optionLex_eq_span {R : Type*} [CommRing R]
    {G : Set (MvPolynomial (Option σ) R)} {I : Ideal (MvPolynomial (Option σ) R)}
    (h : m.optionLex.IsGroebnerBasis G I) :
    I.comap (RingHomClass.toRingHom (rename Option.some)) =
      Ideal.span (rename Option.some ⁻¹' G) :=
  h.comap_rename_optionLex.ideal_eq_span

/-- Saturation by `m.optionLex`: the members free of `X none` of an `m.optionLex`-Gröbner basis of
`I.map (rename Option.some) ⊔ span {rename Option.some f * X none - 1}` form an `m`-Gröbner basis
of the saturation of `I` away from `f`. -/
theorem IsGroebnerBasis.comap_map_algebraMap_away_optionLex {R : Type*} [CommRing R]
    {G : Set (MvPolynomial (Option σ) R)} {I : Ideal (MvPolynomial σ R)} {f : MvPolynomial σ R}
    (h : m.optionLex.IsGroebnerBasis G
      (I.map (RingHomClass.toRingHom (rename Option.some)) ⊔
        Ideal.span {rename Option.some f * X none - 1}))
    (S : Type*) [CommSemiring S] [Algebra (MvPolynomial σ R) S] [IsLocalization.Away f S] :
    m.IsGroebnerBasis (rename Option.some ⁻¹' G)
      ((I.map (algebraMap _ S)).comap (algebraMap _ S)) :=
  h.comap_map_algebraMap_away (fun _ _ ↦ mapDomain_some_optionLex_le_iff.symm)
    (fun _ _ ↦ coe_support_subset_range_some_of_optionLex_le) S

/-- Colon ideal computation by `m.optionLex`: for left-regular `f`, the quotients by `f` of the
members free of `X none` in an `m.optionLex`-Gröbner basis of the added-variable intersection
ideal generate `(Ideal.span s).colon {f}`. -/
theorem IsGroebnerBasis.colon_singleton_eq_span_optionLex {R : Type*} [CommRing R]
    {G : Set (MvPolynomial (Option σ) R)} {s : Set (MvPolynomial σ R)} {f : MvPolynomial σ R}
    (h : m.optionLex.IsGroebnerBasis G
      (Ideal.span ((fun p ↦ X none * rename Option.some p) '' s ∪
        {(1 - X none) * rename Option.some f})))
    (hf : IsLeftRegular f) :
    (Ideal.span s).colon {f} = Ideal.span {q | rename Option.some (f * q) ∈ G} :=
  h.colon_singleton_eq_span (fun _ _ ↦ mapDomain_some_optionLex_le_iff.symm)
    (fun _ _ ↦ coe_support_subset_range_some_of_optionLex_le) hf

end OptionLex

end MonomialOrder

namespace MvPolynomial

section GeometricExtension

section CommRing

private lemma clear_denom_polynomial_fractionRing {A : Type*} [CommRing A] [IsDomain A]
    (p : Polynomial (FractionRing A)) :
    ∃ d : nonZeroDivisors A, ∃ p₀ : Polynomial A,
      p₀.map (algebraMap A (FractionRing A)) =
        Polynomial.C (algebraMap A (FractionRing A) d) * p := by
  classical
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors A) p.support p.coeff
  choose! f hf using hd
  refine ⟨d, ∑ i ∈ p.support, Polynomial.monomial i (f i), ?_⟩
  ext n
  rw [Polynomial.coeff_map, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul]
  simp only [Polynomial.coeff_monomial_apply, Finset.sum_ite_eq]
  split_ifs with hn
  · simpa [Algebra.smul_def] using hf n hn
  · rw [map_zero, Polynomial.notMem_support_iff.1 hn, mul_zero]

private lemma exists_nonZeroDivisors_mul_mem_map_fractionRing {A B : Type*} [CommRing A]
    [CommRing B] [IsDomain B] {φ₀ : A →+* B} (hφ₀ : Function.Surjective φ₀)
    (J : Ideal (Polynomial A))
    {q : Polynomial (FractionRing B)}
    (hq : q ∈ J.map (Polynomial.mapRingHom ((algebraMap B (FractionRing B)).comp φ₀))) :
    ∃ s : nonZeroDivisors B, ∃ g ∈ J,
      g.map ((algebraMap B (FractionRing B)).comp φ₀) =
        Polynomial.C (algebraMap B (FractionRing B) s) * q := by
  let ψ := (algebraMap B (FractionRing B)).comp φ₀
  refine Submodule.span_induction (p := fun q _ ↦
    ∃ s : nonZeroDivisors B, ∃ g ∈ J,
      g.map ψ = Polynomial.C (algebraMap B (FractionRing B) s) * q) ?_ ?_ ?_ ?_ hq
  · rintro _ ⟨g, hgJ, rfl⟩
    exact ⟨1, g, hgJ, by simp [ψ]⟩
  · exact ⟨1, 0, J.zero_mem, by simp⟩
  · rintro q₁ q₂ _ _ ⟨s₁, g₁, hg₁, heq₁⟩ ⟨s₂, g₂, hg₂, heq₂⟩
    obtain ⟨u₁, hu₁⟩ := hφ₀ s₁.val
    obtain ⟨u₂, hu₂⟩ := hφ₀ s₂.val
    refine ⟨s₁ * s₂, Polynomial.C u₂ * g₁ + Polynomial.C u₁ * g₂,
      J.add_mem (J.mul_mem_left _ hg₁) (J.mul_mem_left _ hg₂), ?_⟩
    have hψ₁ : ψ u₁ = algebraMap B (FractionRing B) s₁ := by simp [ψ, hu₁]
    have hψ₂ : ψ u₂ = algebraMap B (FractionRing B) s₂ := by simp [ψ, hu₂]
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, hψ₁, hψ₂, heq₁, heq₂,
      Submonoid.coe_mul, map_mul, mul_add]
    ring
  · rintro p q _ ⟨s₀, g₀, hg₀, heq₀⟩
    obtain ⟨d, p_B, hp_B⟩ := clear_denom_polynomial_fractionRing p
    obtain ⟨p_A, rfl⟩ := Polynomial.map_surjective φ₀ hφ₀ p_B
    refine ⟨d * s₀, p_A * g₀, J.mul_mem_left _ hg₀, ?_⟩
    have hp_ψ : p_A.map ψ = Polynomial.C (algebraMap B (FractionRing B) d) * p := by
      simpa [ψ, Polynomial.map_map] using hp_B
    rw [Polynomial.map_mul, hp_ψ, heq₀, smul_eq_mul, Submonoid.coe_mul, map_mul, Polynomial.C_mul]
    ring

variable {σ R K : Type*} [CommRing R] [Field K] [Algebra R K]

private lemma aeval_optionElim_eq_eval_map (a₀ : K) (a : σ → K) (p : MvPolynomial (Option σ) R) :
    aeval (Option.elim' a₀ a) p =
      Polynomial.eval a₀ ((optionEquivLeft R σ p).map (aeval a).toRingHom) := by
  let ψ : Polynomial (MvPolynomial σ R) →ₐ[R] K :=
    ((Polynomial.aeval a₀).restrictScalars R).comp (Polynomial.mapAlgHom (aeval a))
  have hcomp : aeval (Option.elim' a₀ a) = ψ.comp (optionEquivLeft R σ).toAlgHom := by
    ext x
    cases x with
    | none => simp [ψ, optionEquivLeft_X_none]
    | some i => simp [ψ, optionEquivLeft_X_some]
  simpa [ψ, Polynomial.coe_aeval_eq_eval] using DFunLike.congr_fun hcomp p

variable [IsAlgClosed K]

/-- **The Geometric Extension Theorem** over an arbitrary commutative coefficient ring `R` and
algebraically closed `R`-algebra field `K`: if `a : σ → K` vanishes on the elimination ideal
`I.comap (rename Option.some)` of `I : Ideal (MvPolynomial (Option σ) R)` and some `f ∈ I` has
`X none`-leading coefficient not vanishing at `a`, then `a` extends to a common zero
`Option.elim' a₀ a` of `I` in `K`. -/
theorem exists_forall_aeval_option_eq_zero {I : Ideal (MvPolynomial (Option σ) R)} {a : σ → K}
    (ha : ∀ g ∈ I.comap (RingHomClass.toRingHom (rename (R := R) Option.some)), aeval a g = 0)
    {f : MvPolynomial (Option σ) R} (hfI : f ∈ I)
    (hlead : aeval a (optionEquivLeft R σ f).leadingCoeff ≠ 0) :
    ∃ a₀ : K, ∀ p ∈ I, aeval (Option.elim' a₀ a) p = 0 := by
  classical
  let e := optionEquivLeft R σ
  let φ : MvPolynomial σ R →+* K := (aeval a).toRingHom
  let F₀ : Polynomial (MvPolynomial σ R) := e f
  have hcomp_C : e.toRingHom.comp (rename (R := R) Option.some).toRingHom = Polynomial.C := by
    ext <;> simp [e]
  have he_some (g : MvPolynomial σ R) : e (rename Option.some g) = Polynomial.C g :=
    RingHom.congr_fun hcomp_C g
  let J : Ideal (Polynomial (MvPolynomial σ R)) := I.map e.toRingHom
  have hJ_comap_C (g : MvPolynomial σ R) (hg : Polynomial.C g ∈ J) : φ g = 0 := by
    rw [← he_some] at hg
    have hg' : e.toRingHom (rename Option.some g) ∈ J := hg
    have hgI : rename Option.some g ∈ I :=
      I.comap_map_of_bijective e.toRingHom e.bijective ▸ Ideal.mem_comap.2 hg'
    exact ha g hgI
  have hm_ne : F₀.natDegree ≠ 0 := by
    intro hm0
    have hF₀_eq : F₀ = Polynomial.C F₀.leadingCoeff := by
      rw [Polynomial.leadingCoeff, hm0]
      exact Polynomial.eq_C_of_natDegree_eq_zero hm0
    exact hlead (hJ_comap_C F₀.leadingCoeff (hF₀_eq ▸ Ideal.mem_map_of_mem e.toRingHom hfI))
  let B : Subring K := φ.range
  let L := FractionRing B
  let ι : L →+* K := IsFractionRing.lift (g := B.subtype) Subtype.val_injective
  let ψ : MvPolynomial σ R →+* L := (algebraMap B L).comp φ.rangeRestrict
  have hι_alg (b : B) : ι (algebraMap B L b) = b.val :=
    IsFractionRing.lift_algebraMap Subtype.val_injective b
  have hι_ψ : ι.comp ψ = φ := RingHom.ext fun x ↦ hι_alg (φ.rangeRestrict x)
  let J_L : Ideal (Polynomial L) := J.map (Polynomial.mapRingHom ψ)
  have hJ_L_ne_top : J_L ≠ ⊤ := by
    intro htop
    obtain ⟨s, g, hgJ, hg_eq⟩ := exists_nonZeroDivisors_mul_mem_map_fractionRing
      φ.rangeRestrict_surjective J (htop ▸ Submodule.mem_top)
    rw [mul_one] at hg_eq
    have hg_φ : g.map φ = Polynomial.C (s.val.val : K) := by
      have := congrArg (Polynomial.map ι) hg_eq
      rwa [Polynomial.map_map, hι_ψ, Polynomial.map_C, hι_alg] at this
    obtain ⟨u, v, -, -, hbezout⟩ :=
      Polynomial.exists_mul_add_mul_eq_C_resultant F₀ g le_rfl le_rfl (Or.inl hm_ne)
    have hrJ : Polynomial.C (F₀.resultant g F₀.natDegree g.natDegree) ∈ J := by
      rw [← hbezout]
      exact J.add_mem (J.mul_mem_right u (Ideal.mem_map_of_mem e.toRingHom hfI))
        (J.mul_mem_right v hgJ)
    have hφr0 : φ (F₀.resultant g F₀.natDegree g.natDegree) = 0 := hJ_comap_C _ hrJ
    have hφr_eq : φ (F₀.resultant g F₀.natDegree g.natDegree) =
        (φ F₀.leadingCoeff) ^ g.natDegree * (s.val.val : K) ^ F₀.natDegree := by
      rw [← Polynomial.resultant_map_map, hg_φ, Polynomial.resultant_C_right,
        Polynomial.coeff_map, Polynomial.leadingCoeff]
    have hs_ne : (s.val.val : K) ≠ 0 :=
      fun h0 ↦ nonZeroDivisors.ne_zero s.property (Subtype.ext h0)
    exact mul_ne_zero (pow_ne_zero _ hlead) (pow_ne_zero _ hs_ne) (hφr_eq ▸ hφr0)
  let h₀ : Polynomial L := Submodule.IsPrincipal.generator J_L
  have hJ_L_span : J_L = Ideal.span {h₀} :=
    (Submodule.IsPrincipal.span_singleton_generator J_L).symm
  have hF₀_L_mem : F₀.map ψ ∈ J_L :=
    Ideal.mem_map_of_mem (Polynomial.mapRingHom ψ) (Ideal.mem_map_of_mem e.toRingHom hfI)
  have hF₀_L_ne : F₀.map ψ ≠ 0 := by
    intro h0
    have hF₀_φ : F₀.map φ = 0 := by rw [← hι_ψ, ← Polynomial.map_map, h0, Polynomial.map_zero]
    have hc : (F₀.map φ).coeff F₀.natDegree = 0 := by simp [hF₀_φ]
    rw [Polynomial.coeff_map, ← Polynomial.leadingCoeff] at hc
    exact hlead hc
  obtain ⟨q₀, hq₀⟩ := Ideal.mem_span_singleton.1 (hJ_L_span ▸ hF₀_L_mem)
  have hh₀_not_unit : ¬ IsUnit h₀ :=
    fun hu ↦ hJ_L_ne_top (hJ_L_span.trans (Ideal.span_singleton_eq_top.2 hu))
  have hh₀_deg : h₀.degree ≠ 0 := mt Polynomial.isUnit_iff_degree_eq_zero.2 hh₀_not_unit
  have hmap_deg : (h₀.map ι).degree ≠ 0 := by
    rwa [Polynomial.degree_map_eq_of_injective ι.injective]
  obtain ⟨a₀, ha₀⟩ := IsAlgClosed.exists_root (h₀.map ι) hmap_deg
  refine ⟨a₀, fun p hpI ↦ ?_⟩
  have hp_L : (e p).map ψ ∈ J_L :=
    Ideal.mem_map_of_mem (Polynomial.mapRingHom ψ) (Ideal.mem_map_of_mem e.toRingHom hpI)
  obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.1 (hJ_L_span ▸ hp_L)
  have hp_φ : (e p).map φ = (h₀.map ι) * (q.map ι) := by
    rw [← hι_ψ, ← Polynomial.map_map, hq, Polynomial.map_mul]
  rw [aeval_optionElim_eq_eval_map, hp_φ, Polynomial.eval_mul, Polynomial.IsRoot.def.1 ha₀,
    zero_mul]

/-- Generator-set form of the Geometric Extension Theorem over a commutative ring `R`. -/
theorem exists_forall_aeval_span_option_eq_zero {S : Set (MvPolynomial (Option σ) R)} {a : σ → K}
    (ha : ∀ g ∈ (Ideal.span S).comap (RingHomClass.toRingHom (rename (R := R) Option.some)),
      aeval a g = 0)
    {f : MvPolynomial (Option σ) R} (hfS : f ∈ S)
    (hlead : aeval a (optionEquivLeft R σ f).leadingCoeff ≠ 0) :
    ∃ a₀ : K, ∀ p ∈ Ideal.span S, aeval (Option.elim' a₀ a) p = 0 :=
  exists_forall_aeval_option_eq_zero ha (Ideal.subset_span hfS) hlead

end CommRing

section Field

variable {σ k K : Type*} [Field k] [Field K] [Algebra k K]

/-- **The Geometric Extension Theorem** stated in terms of `MvPolynomial.zeroLocus`: if
`a ∈ zeroLocus K (I.comap (rename Option.some))` over an algebraically closed extension `K` of `k`
and some `f ∈ I` has `X none`-leading coefficient nonvanishing at `a`, then `Option.elim' a₀ a ∈
zeroLocus K I` for some `a₀ : K`. -/
theorem exists_mem_zeroLocus_option_of_leadingCoeff_ne_zero [IsAlgClosed K]
    {I : Ideal (MvPolynomial (Option σ) k)} {a : σ → K}
    (ha : a ∈ zeroLocus K (I.comap (RingHomClass.toRingHom (rename Option.some))))
    {f : MvPolynomial (Option σ) k} (hfI : f ∈ I)
    (hlead : aeval a (optionEquivLeft k σ f).leadingCoeff ≠ 0) :
    ∃ a₀ : K, Option.elim' a₀ a ∈ zeroLocus K I :=
  exists_forall_aeval_option_eq_zero ha hfI hlead

/-- Generator-set form of the Geometric Extension Theorem for `MvPolynomial.zeroLocus`. -/
theorem exists_mem_zeroLocus_span_option [IsAlgClosed K]
    {S : Set (MvPolynomial (Option σ) k)} {a : σ → K}
    (ha : a ∈ zeroLocus K ((Ideal.span S).comap (RingHomClass.toRingHom (rename Option.some))))
    {f : MvPolynomial (Option σ) k} (hfS : f ∈ S)
    (hlead : aeval a (optionEquivLeft k σ f).leadingCoeff ≠ 0) :
    ∃ a₀ : K, Option.elim' a₀ a ∈ zeroLocus K (Ideal.span S) :=
  exists_mem_zeroLocus_option_of_leadingCoeff_ne_zero ha (Ideal.subset_span hfS) hlead

/-- Eliminating `X none` from the hyperbola ideal `⟨X none * X (some i₀) - 1⟩` gives `⊥`. -/
theorem comap_rename_some_span_hyperbola_eq_bot (i₀ : σ) :
    (Ideal.span {(X none * X (Option.some i₀) - 1 : MvPolynomial (Option σ) K)}).comap
        (RingHomClass.toRingHom (rename Option.some)) = ⊥ := by
  refine eq_bot_iff.2 fun g hg ↦ Ideal.mem_bot.2 ?_
  rw [Ideal.mem_comap, Ideal.mem_span_singleton, AlgHom.coe_toRingHom] at hg
  obtain ⟨q, hq⟩ := hg
  let e := optionEquivLeft K σ
  have he : e (rename Option.some g) = e (X none * X (Option.some i₀) - 1) * e q := by
    rw [← map_mul, hq]
  have hleft : e (rename Option.some g) = Polynomial.C g := by
    have hcomp : e.toAlgHom.comp (rename (R := K) Option.some) = Polynomial.CAlgHom := by
      ext
      simp [e]
    exact AlgHom.congr_fun hcomp g
  have hgen : e (X none * X (Option.some i₀) - 1) =
      Polynomial.C (X i₀) * Polynomial.X - 1 := by
    rw [map_sub, map_mul, map_one, show e (X none) = Polynomial.X from optionEquivLeft_X_none K σ,
      show e (X (Option.some i₀)) = Polynomial.C (X i₀) from optionEquivLeft_X_some K σ i₀,
      mul_comm]
  rw [hleft, hgen] at he
  have hXi₀ : (X i₀ : MvPolynomial σ K) ≠ 0 := X_ne_zero i₀
  have hdeg1 : (Polynomial.C (X i₀ : MvPolynomial σ K) * Polynomial.X - 1).natDegree = 1 := by
    rw [← Polynomial.C_1, Polynomial.natDegree_sub_C, Polynomial.natDegree_C_mul_X _ hXi₀]
  have hgen_ne : Polynomial.C (X i₀ : MvPolynomial σ K) * Polynomial.X - 1 ≠ 0 := by
    intro h0
    simp [h0] at hdeg1
  by_cases hq0 : e q = 0
  · rw [hq0, mul_zero] at he
    exact Polynomial.C_eq_zero.1 he
  · exfalso
    have hdeg := congrArg Polynomial.natDegree he
    rw [Polynomial.natDegree_C, Polynomial.natDegree_mul hgen_ne hq0, hdeg1] at hdeg
    omega

/-- The origin `0 : σ → K` belongs to the zero locus of the elimination ideal of the hyperbola
`⟨X none * X (some i₀) - 1⟩`. -/
theorem zero_mem_zeroLocus_comap_span_hyperbola (i₀ : σ) :
    (0 : σ → K) ∈ zeroLocus K
      ((Ideal.span {(X none * X (Option.some i₀) - 1 : MvPolynomial (Option σ) K)}).comap
        (RingHomClass.toRingHom (rename Option.some))) := by
  rw [comap_rename_some_span_hyperbola_eq_bot, zeroLocus_bot]
  trivial

/-- **Sharpness of the nonvanishing leading-coefficient hypothesis** in the Geometric Extension
Theorem: although `0 ∈ zeroLocus K (I.comap (rename Option.some))` for the hyperbola ideal
`I = ⟨X none * X (some i₀) - 1⟩`, the `X none`-leading coefficient `X i₀` vanishes at `0` and no
`a₀ : K` extends `0` into `zeroLocus K I`. -/
theorem not_exists_mem_zeroLocus_hyperbola_zero (i₀ : σ) :
    ¬ ∃ a₀ : K, Option.elim' a₀ (0 : σ → K) ∈
      zeroLocus K (Ideal.span {(X none * X (Option.some i₀) - 1 : MvPolynomial (Option σ) K)}) := by
  rintro ⟨a₀, ha₀⟩
  have h := ha₀ (X none * X (Option.some i₀) - 1) (Ideal.subset_span rfl)
  simp at h

/-- Positive witness for hyperbola extension: every `a : σ → K` with `a i₀ ≠ 0` extends into the
zero locus of `⟨X none * X (some i₀) - 1⟩`. -/
theorem exists_mem_zeroLocus_hyperbola_of_ne_zero (i₀ : σ) {a : σ → K} (ha : a i₀ ≠ 0) :
    ∃ a₀ : K, Option.elim' a₀ a ∈
      zeroLocus K (Ideal.span {(X none * X (Option.some i₀) - 1 : MvPolynomial (Option σ) K)}) := by
  refine ⟨(a i₀)⁻¹, ?_⟩
  rw [zeroLocus_span]
  rintro _ rfl
  simp [inv_mul_cancel₀ ha]

/-- Non-vacuous quadratic witness for `exists_mem_zeroLocus_span_option` over any algebraically
closed field `K`: every `a : σ → K` extends to a zero of `⟨X none ^ 2 + X (some i₀) + 1⟩`. -/
theorem exists_mem_zeroLocus_quadratic_option [IsAlgClosed K] (i₀ : σ) (a : σ → K) :
    ∃ a₀ : K, Option.elim' a₀ a ∈
      zeroLocus K
        (Ideal.span {(X none ^ 2 + X (Option.some i₀) + 1 : MvPolynomial (Option σ) K)}) := by
  let f : MvPolynomial (Option σ) K := X none ^ 2 + X (Option.some i₀) + 1
  have hf_eq : optionEquivLeft K σ f = Polynomial.X ^ 2 + Polynomial.C (X i₀ + 1) := by
    simp [f, optionEquivLeft_X_none, optionEquivLeft_X_some, add_assoc]
  have hmonic : (optionEquivLeft K σ f).Monic := by
    rw [hf_eq]
    exact Polynomial.monic_X_pow_add_C _ two_ne_zero
  have hcomap : (Ideal.span {f}).comap (RingHomClass.toRingHom (rename Option.some)) = ⊥ := by
    refine eq_bot_iff.2 fun g hg ↦ Ideal.mem_bot.2 ?_
    rw [Ideal.mem_comap, Ideal.mem_span_singleton, AlgHom.coe_toRingHom] at hg
    obtain ⟨q, hq⟩ := hg
    let e := optionEquivLeft K σ
    have he : Polynomial.C g = e f * e q := by
      have hcomp : e.toAlgHom.comp (rename (R := K) Option.some) = Polynomial.CAlgHom := by
        ext
        simp [e]
      calc Polynomial.C g = e (rename Option.some g) := (AlgHom.congr_fun hcomp g).symm
        _ = e (f * q) := congrArg e hq
        _ = e f * e q := map_mul e f q
    have hdegf : (e f).natDegree = 2 := by
      rw [show e f = optionEquivLeft K σ f from rfl, hf_eq, Polynomial.natDegree_X_pow_add_C]
    by_cases hq0 : e q = 0
    · rw [hq0, mul_zero] at he
      exact Polynomial.C_eq_zero.1 he
    · exfalso
      have hdeg := congrArg Polynomial.natDegree he
      rw [Polynomial.natDegree_C, Polynomial.natDegree_mul hmonic.ne_zero hq0, hdegf] at hdeg
      omega
  refine exists_mem_zeroLocus_span_option ?_ (Set.mem_singleton f) ?_
  · rw [hcomap, zeroLocus_bot]
    trivial
  · rw [hmonic.leadingCoeff, map_one]
    exact one_ne_zero

end Field

end GeometricExtension

section Implicitization

variable {σ τ k K : Type*} [Field k] [Field K] [Algebra k K]

private lemma eq_zero_of_forall_aeval_eq_zero [Infinite K] {P : MvPolynomial σ k}
    (hP : ∀ a : σ → K, aeval a P = 0) : P = 0 := by
  apply map_injective (algebraMap k K) (algebraMap k K).injective
  rw [map_zero]
  refine MvPolynomial.funext fun a ↦ ?_
  rw [eval_map, ← aeval_def, hP a, map_zero]

/-- Over an infinite extension field `K` of `k`, the `k`-vanishing ideal of the image of the
polynomial map `a ↦ (j ↦ aeval a (p j))` equals the kernel `RingHom.ker (aeval p)`. -/
theorem vanishingIdeal_range_aeval_eq_ker_aeval [Infinite K] (p : τ → MvPolynomial σ k) :
    vanishingIdeal k (Set.range fun (a : σ → K) (j : τ) ↦ aeval a (p j)) =
      RingHom.ker (RingHomClass.toRingHom (aeval p)) := by
  ext F
  have hcomp (a : σ → K) :
      aeval (fun j ↦ aeval a (p j)) F = aeval a (aeval p F) := by
    have h : aeval (R := k) (fun j ↦ aeval a (p j)) = (aeval a).comp (aeval p) := by
      ext j
      simp
    exact DFunLike.congr_fun h F
  simp only [mem_vanishingIdeal_iff, Set.forall_mem_range, hcomp, RingHom.mem_ker,
    AlgHom.coe_toRingHom]
  exact ⟨eq_zero_of_forall_aeval_eq_zero, fun hF a ↦ by rw [hF, map_zero]⟩

/-- **Polynomial implicitization via graph elimination**: over an infinite extension field `K` of
`k`, the `k`-vanishing ideal of the image of `a ↦ (j ↦ aeval a (p j))` equals the contraction of
the graph ideal `⟨X (Sum.inr j) - rename Sum.inl (p j)⟩` along `rename Sum.inr`. -/
theorem vanishingIdeal_range_aeval_eq_comap_graph [Infinite K] (p : τ → MvPolynomial σ k) :
    vanishingIdeal k (Set.range fun (a : σ → K) (j : τ) ↦ aeval a (p j)) =
      (Ideal.span (Set.range fun j ↦ X (Sum.inr j) - rename Sum.inl (p j))).comap
        (RingHomClass.toRingHom (rename (R := k) Sum.inr)) := by
  rw [vanishingIdeal_range_aeval_eq_ker_aeval, ker_aeval_eq_comap_graph]

/-- Over an infinite extension field `K` of `k`, the zero locus of the polynomial graph
elimination ideal equals the `k`-Zariski closure of the polynomial image. -/
theorem zeroLocus_comap_graph_eq_zariskiClosure [Infinite K] (p : τ → MvPolynomial σ k) :
    zeroLocus K
        ((Ideal.span (Set.range fun j ↦ X (Sum.inr j) - rename Sum.inl (p j))).comap
          (RingHomClass.toRingHom (rename (R := k) Sum.inr))) =
      zariskiClosure k (Set.range fun (a : σ → K) (j : τ) ↦ aeval a (p j)) := by
  rw [zariskiClosure_apply, vanishingIdeal_range_aeval_eq_comap_graph]

/-- The **Rabinowitsch graph ideal** in `MvPolynomial (Option (σ ⊕ τ)) R` attached to a rational
parametrization `p_j / q_j` (`j : τ`), generated by `1 - X none * ∏ j, q_j(t)` together with the
cleared-denominator graph relations `q_j(t) * y_j - p_j(t)`. -/
noncomputable def rabinowitschGraphIdeal {R : Type*} [CommRing R] [Fintype τ]
    (p q : τ → MvPolynomial σ R) : Ideal (MvPolynomial (Option (σ ⊕ τ)) R) :=
  Ideal.span (Set.insert
    (1 - X none * rename (Option.some ∘ Sum.inl) (∏ j, q j))
    (Set.range fun j ↦
      rename (Option.some ∘ Sum.inl) (q j) * X (Option.some (Sum.inr j)) -
        rename (Option.some ∘ Sum.inl) (p j)))

/-- Definitional equality for `MvPolynomial.rabinowitschGraphIdeal`. -/
theorem rabinowitschGraphIdeal_def {R : Type*} [CommRing R] [Fintype τ]
    (p q : τ → MvPolynomial σ R) :
    rabinowitschGraphIdeal p q =
      Ideal.span (Set.insert
        (1 - X none * rename (Option.some ∘ Sum.inl) (∏ j, q j))
        (Set.range fun j ↦
          rename (Option.some ∘ Sum.inl) (q j) * X (Option.some (Sum.inr j)) -
            rename (Option.some ∘ Sum.inl) (p j))) :=
  rfl

/-- Over an infinite extension field `K` of `k`, finitely many nonzero polynomials `q : τ →
MvPolynomial σ k` admit a point `a : σ → K` at which none of the `q j` vanishes. -/
theorem nonempty_forall_aeval_ne_zero [Infinite K] [Finite τ] {q : τ → MvPolynomial σ k}
    (hq : ∀ j, q j ≠ 0) :
    {a : σ → K | ∀ j, aeval a (q j) ≠ 0}.Nonempty := by
  let _ : Fintype τ := Fintype.ofFinite τ
  by_contra hemp
  rw [Set.not_nonempty_iff_eq_empty] at hemp
  have hQ_ne : (∏ j, q j) ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ ↦ hq j
  refine hQ_ne (eq_zero_of_forall_aeval_eq_zero (K := K) fun a ↦ ?_)
  have ha : ¬ ∀ j, aeval a (q j) ≠ 0 := fun h ↦ Set.eq_empty_iff_forall_notMem.1 hemp a h
  push Not at ha
  obtain ⟨j, hj⟩ := ha
  rw [map_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ j) hj

/-- **Rational implicitization via Rabinowitsch graph elimination**: over an infinite extension
field `K` of `k`, for finitely many rational coordinate functions `p_j / q_j` with `q j ≠ 0` for
all `j : τ`, the `k`-vanishing ideal of the rational image on `{a : σ → K | ∀ j, aeval a (q j) ≠ 0}`
equals the contraction of `rabinowitschGraphIdeal p q` along `rename (Option.some ∘ Sum.inr)`. -/
theorem vanishingIdeal_rationalImage_eq_comap_rabinowitsch [Infinite K] [Fintype τ]
    {p q : τ → MvPolynomial σ k} (hq : ∀ j, q j ≠ 0) :
    vanishingIdeal k
        ((fun (a : σ → K) (j : τ) ↦ aeval a (p j) / aeval a (q j)) ''
          {a : σ → K | ∀ j, aeval a (q j) ≠ 0}) =
      (rabinowitschGraphIdeal p q).comap
        (RingHomClass.toRingHom (rename (R := k) (Option.some ∘ Sum.inr))) := by
  classical
  let J := rabinowitschGraphIdeal p q
  let Q : MvPolynomial σ k := ∏ j, q j
  have hQ_ne : Q ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ ↦ hq j
  refine le_antisymm (fun F hF ↦ ?_) (fun F hF ↦ ?_)
  · let d := F.totalDegree
    have hα_le {α : τ →₀ ℕ} (hα : α ∈ F.support) (j : τ) : α j ≤ d := by
      calc α j ≤ ∑ u ∈ α.support, α u := by
            by_cases hj : j ∈ α.support
            · exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hj
            · simp [Finsupp.notMem_support_iff.1 hj]
        _ = α.sum fun _ e ↦ e := rfl
        _ ≤ d := le_totalDegree hα
    let H : MvPolynomial σ k :=
      ∑ α ∈ F.support, C (F.coeff α) * ∏ j : τ, p j ^ α j * q j ^ (d - α j)
    have hQH : Q * H = 0 := by
      refine eq_zero_of_forall_aeval_eq_zero (K := K) fun a ↦ ?_
      rw [map_mul]
      by_cases ha : ∀ j, aeval a (q j) ≠ 0
      · have hFa : aeval (fun j ↦ aeval a (p j) / aeval a (q j)) F = 0 :=
          mem_vanishingIdeal_iff.1 hF _ ⟨a, ha, rfl⟩
        have hHa : aeval a H =
            (aeval a Q) ^ d * aeval (fun j ↦ aeval a (p j) / aeval a (q j)) F := by
          conv_rhs => rw [F.as_sum, map_sum, Finset.mul_sum]
          simp only [H, map_sum, map_mul, aeval_C, map_prod, map_pow, aeval_monomial,
            Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
          refine Finset.sum_congr rfl fun α hα ↦ ?_
          have hprod_d : (aeval a Q) ^ d = ∏ j : τ, (aeval a (q j)) ^ d := by
            simp [Q, map_prod, Finset.prod_pow]
          rw [mul_left_comm (aeval a Q ^ d), hprod_d, ← Finset.prod_mul_distrib]
          congr 1
          refine Finset.prod_congr rfl fun j _ ↦ ?_
          have hpow : (aeval a (q j)) ^ d =
              (aeval a (q j)) ^ α j * (aeval a (q j)) ^ (d - α j) := by
            rw [← pow_add, Nat.add_sub_cancel' (hα_le hα j)]
          have hqj_pow : (aeval a (q j)) ^ α j ≠ 0 := pow_ne_zero _ (ha j)
          rw [hpow, div_pow, mul_right_comm, mul_div_cancel₀ _ hqj_pow]
        rw [hHa, hFa, mul_zero, mul_zero]
      · push Not at ha
        obtain ⟨j, hj⟩ := ha
        have hQa : aeval a Q = 0 := by
          rw [show Q = ∏ j, q j from rfl, map_prod]
          exact Finset.prod_eq_zero (Finset.mem_univ j) hj
        rw [hQa, zero_mul]
    have hH0 : H = 0 := (mul_eq_zero.1 hQH).resolve_left hQ_ne
    rw [Ideal.mem_comap]
    let π := Ideal.Quotient.mkₐ k J
    let ι₁ : MvPolynomial σ k →ₐ[k] MvPolynomial (Option (σ ⊕ τ)) k :=
      rename (Option.some ∘ Sum.inl)
    let ι₂ : MvPolynomial τ k →ₐ[k] MvPolynomial (Option (σ ⊕ τ)) k :=
      rename (Option.some ∘ Sum.inr)
    have hrel_z : π (X none) * π (ι₁ Q) = 1 := by
      have hmem : 1 - X none * ι₁ Q ∈ J := Ideal.subset_span (Set.mem_insert _ _)
      have h0 : π (1 - X none * ι₁ Q) = 0 := Ideal.Quotient.eq_zero_iff_mem.2 hmem
      rw [map_sub, map_one, map_mul, sub_eq_zero] at h0
      exact h0.symm
    have hrel_y (j : τ) : π (ι₁ (q j)) * π (X (Option.some (Sum.inr j))) = π (ι₁ (p j)) := by
      have hmem : ι₁ (q j) * X (Option.some (Sum.inr j)) - ι₁ (p j) ∈ J :=
        Ideal.subset_span (Set.mem_insert_of_mem _ ⟨j, rfl⟩)
      have h0 : π (ι₁ (q j) * X (Option.some (Sum.inr j)) - ι₁ (p j)) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.2 hmem
      rwa [map_sub, map_mul, sub_eq_zero] at h0
    have hQ_mul_F : π (ι₁ Q) ^ d * π (ι₂ F) = π (ι₁ H) := by
      conv_lhs => rw [F.as_sum, map_sum, map_sum, Finset.mul_sum]
      simp only [H, map_sum, map_mul, ← algebraMap_eq, AlgHom.commutes, map_prod, map_pow]
      refine Finset.sum_congr rfl fun α hα ↦ ?_
      have hmon : π (ι₂ (monomial α (F.coeff α))) =
          algebraMap k _ (F.coeff α) * ∏ j : τ, π (X (Option.some (Sum.inr j))) ^ α j := by
        rw [monomial_eq, map_mul, map_mul, ← algebraMap_eq, AlgHom.commutes, AlgHom.commutes,
          Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), map_prod, map_prod]
        simp [ι₂]
      have hQd : π (ι₁ Q) ^ d = ∏ j : τ, π (ι₁ (q j)) ^ d := by
        simp [Q, map_prod, Finset.prod_pow]
      rw [hmon, mul_left_comm (π (ι₁ Q) ^ d), hQd, ← Finset.prod_mul_distrib]
      congr 1
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      have hpow : π (ι₁ (q j)) ^ d = π (ι₁ (q j)) ^ α j * π (ι₁ (q j)) ^ (d - α j) := by
        rw [← pow_add, Nat.add_sub_cancel' (hα_le hα j)]
      rw [hpow, mul_right_comm, ← mul_pow, hrel_y]
    have hπF : π (ι₂ F) = 0 := by
      have hzQ_d : π (X none) ^ d * π (ι₁ Q) ^ d = 1 := by
        rw [← mul_pow, hrel_z, one_pow]
      calc π (ι₂ F) = 1 * π (ι₂ F) := (one_mul _).symm
        _ = (π (X none) ^ d * π (ι₁ Q) ^ d) * π (ι₂ F) := by rw [hzQ_d]
        _ = π (X none) ^ d * (π (ι₁ Q) ^ d * π (ι₂ F)) := mul_assoc _ _ _
        _ = π (X none) ^ d * π (ι₁ H) := by rw [hQ_mul_F]
        _ = 0 := by simp [hH0]
    exact Ideal.Quotient.eq_zero_iff_mem.1 hπF
  · rw [mem_vanishingIdeal_iff]
    rintro _ ⟨a, ha, rfl⟩
    have hQa : aeval a Q ≠ 0 := by
      rw [show Q = ∏ j, q j from rfl, map_prod]
      exact Finset.prod_ne_zero_iff.2 fun j _ ↦ ha j
    let pt : Option (σ ⊕ τ) → K :=
      Option.elim' (aeval a Q)⁻¹ (Sum.elim a fun j ↦ aeval a (p j) / aeval a (q j))
    have hpt_inl : pt ∘ (Option.some ∘ Sum.inl) = a := by
      ext i
      simp [pt]
    have hpt_inr : pt ∘ (Option.some ∘ Sum.inr) = fun j ↦ aeval a (p j) / aeval a (q j) := by
      ext j
      simp [pt]
    have hJ_le : J ≤ RingHom.ker (RingHomClass.toRingHom (aeval (R := k) pt)) := by
      refine Ideal.span_le.2 ?_
      rintro g (rfl | ⟨j, rfl⟩)
      · rw [SetLike.mem_coe, RingHom.mem_ker, AlgHom.coe_toRingHom, map_sub, map_one, map_mul,
          aeval_X, aeval_rename, hpt_inl, show pt none = (aeval a Q)⁻¹ from rfl,
          inv_mul_cancel₀ hQa, sub_self]
      · rw [SetLike.mem_coe, RingHom.mem_ker, AlgHom.coe_toRingHom, map_sub, map_mul,
          aeval_rename, aeval_rename, hpt_inl, aeval_X]
        change aeval a (q j) * (aeval a (p j) / aeval a (q j)) - aeval a (p j) = 0
        rw [mul_div_cancel₀ _ (ha j), sub_self]
    have hptF : aeval pt (rename (Option.some ∘ Sum.inr) F) = 0 :=
      RingHom.mem_ker.1 (hJ_le hF)
    rwa [aeval_rename, hpt_inr] at hptF

/-- **Zariski closure of a rational parametrization**: over an infinite extension field `K` of `k`,
the zero locus of the Rabinowitsch elimination ideal equals the `k`-Zariski closure of the
rational image `Φ(U)`. -/
theorem zeroLocus_comap_rabinowitsch_eq_zariskiClosure [Infinite K] [Fintype τ]
    {p q : τ → MvPolynomial σ k} (hq : ∀ j, q j ≠ 0) :
    zeroLocus K
        ((rabinowitschGraphIdeal p q).comap
          (RingHomClass.toRingHom (rename (R := k) (Option.some ∘ Sum.inr)))) =
      zariskiClosure k
        ((fun (a : σ → K) (j : τ) ↦ aeval a (p j) / aeval a (q j)) ''
          {a : σ → K | ∀ j, aeval a (q j) ≠ 0}) := by
  rw [zariskiClosure_apply, vanishingIdeal_rationalImage_eq_comap_rabinowitsch hq]

end Implicitization

end MvPolynomial

namespace MonomialOrder

open MvPolynomial

variable {σ τ k K : Type*} [Field k] [Field K] [Algebra k K] [Infinite K]

/-- End-to-end Gröbner polynomial implicitization: for any `m₁ : MonomialOrder σ` and
`m₂ : MonomialOrder τ`, an `m₁.sumLex m₂`-Gröbner basis of the polynomial graph ideal restricts to
an `m₂`-Gröbner basis of the `k`-vanishing ideal of `a ↦ (j ↦ aeval a (p j))`. -/
theorem IsGroebnerBasis.vanishingIdeal_range_aeval {m₁ : MonomialOrder σ} {m₂ : MonomialOrder τ}
    {p : τ → MvPolynomial σ k} {G : Set (MvPolynomial (σ ⊕ τ) k)}
    (h : (m₁.sumLex m₂).IsGroebnerBasis G
      (Ideal.span (Set.range fun j ↦ X (Sum.inr j) - rename Sum.inl (p j)))) :
    m₂.IsGroebnerBasis (rename Sum.inr ⁻¹' G)
      (vanishingIdeal k (Set.range fun (a : σ → K) (j : τ) ↦ aeval a (p j))) := by
  rw [vanishingIdeal_range_aeval_eq_comap_graph]
  exact h.comap_rename_sumLex

/-- End-to-end Gröbner rational implicitization: for `m₁ : MonomialOrder σ` and
`m₂ : MonomialOrder τ`, an `(m₁.sumLex m₂).optionLex`-Gröbner basis of `rabinowitschGraphIdeal p q`
restricts along `rename (Option.some ∘ Sum.inr)` to an `m₂`-Gröbner basis of the `k`-vanishing
ideal of the rational image `Φ(U)`. -/
theorem IsGroebnerBasis.vanishingIdeal_rationalImage [Fintype τ] {m₁ : MonomialOrder σ}
    {m₂ : MonomialOrder τ} {p q : τ → MvPolynomial σ k} (hq : ∀ j, q j ≠ 0)
    {G : Set (MvPolynomial (Option (σ ⊕ τ)) k)}
    (h : (m₁.sumLex m₂).optionLex.IsGroebnerBasis G (rabinowitschGraphIdeal p q)) :
    m₂.IsGroebnerBasis (rename (Option.some ∘ Sum.inr) ⁻¹' G)
      (vanishingIdeal k
        ((fun (a : σ → K) (j : τ) ↦ aeval a (p j) / aeval a (q j)) ''
          {a : σ → K | ∀ j, aeval a (q j) ≠ 0})) := by
  have hpre : rename (R := k) (Option.some ∘ Sum.inr) ⁻¹' G =
      rename Sum.inr ⁻¹' (rename Option.some ⁻¹' G) := by
    ext g
    simp [rename_rename]
  have hcomap : (rabinowitschGraphIdeal p q).comap
        (RingHomClass.toRingHom (rename (R := k) (Option.some ∘ Sum.inr))) =
      ((rabinowitschGraphIdeal p q).comap (RingHomClass.toRingHom (rename Option.some))).comap
        (RingHomClass.toRingHom (rename Sum.inr)) := by
    ext g
    simp [rename_rename]
  rw [vanishingIdeal_rationalImage_eq_comap_rabinowitsch hq, hpre, hcomap]
  exact h.comap_rename_optionLex.comap_rename_sumLex

end MonomialOrder
