/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.Lie.WittAlgebra.Basic
public import Mathlib.Data.Int.Interval
public import Mathlib.RingTheory.MvPowerSeries.Derivative

/-!
# Formal Witt Lie Algebra of Formal Vector Fields

This module develops the structure theory of the formal Witt Lie algebra $\mathcal{W}_\sigma(R)$
of formal vector fields over a commutative ring $R$ in finitely many indeterminates $\sigma$,
modelled directly on Mathlib's canonical carrier
`Derivation R (MvPowerSeries σ R) (MvPowerSeries σ R)` with its commutator `LieAlgebra R`
structure. All results are proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main definitions

* `MvPowerSeries.derivationEvalEquiv`: coordinate linear equivalence identifying
  `Derivation R (MvPowerSeries σ R) (MvPowerSeries σ R)` with `σ → MvPowerSeries σ R` via
  evaluation on variables `X i`.
* `MvPolynomial.derivationToMvPowerSeries`: the canonical Lie algebra homomorphism
  `Derivation R (MvPolynomial σ R) (MvPolynomial σ R) →ₗ⁅R⁆`
  `Derivation R (MvPowerSeries σ R) (MvPowerSeries σ R)`.
* `MvPowerSeries.formalWittFiltration`: the order filtration Lie subalgebras $\mathcal{L}_j$
  (`j : ℤ`) of formal derivations vanishing below degree `j + 1` on every variable `X i`.
* `MvPowerSeries.derivationHomogPart`: the `R`-linear projection extracting the degree-`k`
  polynomial homogeneous component `D_k ∈ MvPolynomial.wittPiece R σ k`.

## Main results

* `MvPowerSeries.derivation_apply_eq_sum`, `MvPowerSeries.derivation_eq_sum_pderiv`,
  `MvPowerSeries.derivation_ext_of_X`: structure theorem identifying every `R`-derivation `D` of
  `MvPowerSeries σ R` (`σ` finite) with `∑ i, D (X i) • pderiv i`.
* `MvPolynomial.derivationToMvPowerSeries_injective`,
  `MvPolynomial.derivationToMvPowerSeries_apply_coe`,
  `MvPolynomial.derivationToMvPowerSeries_derivationMonomial`: injectivity and compatibility of the
  polynomial-to-formal Lie embedding with coefficients and monomial vector fields.
* `MvPowerSeries.formalWittFiltration_neg_one_eq_top`,
  `MvPowerSeries.formalWittFiltration_antitone`,
  `MvPowerSeries.lie_mem_formalWittFiltration`,
  `MvPowerSeries.derivationToMvPowerSeries_mem_formalWittFiltration_iff`: Lie filtration
  properties $\mathcal{L}_{-1} = \top$, antitonicity,
  $[\mathcal{L}_i, \mathcal{L}_j] \subseteq \mathcal{L}_{i + j}$, and compatibility with
  `MvPolynomial.wittGe`.
* `MvPowerSeries.derivationHomogPart_mem_wittPiece`,
  `MvPowerSeries.sub_sum_derivationHomogPart_mem_formalWittFiltration`,
  `MvPowerSeries.derivationHomogPart_lie`: homogeneous component containment, polynomial tail
  approximation modulo $\mathcal{L}_{N + 1}$, and the exact graded bracket convolution formula.
* `MvPowerSeries.formalWitt_nontrivial_witnesses`: positive and negative membership witnesses over
  `Fin 2`.

## References

* [J. E. Humphreys, *Introduction to Lie Algebras and Representation Theory*][humphreys1972] (1972),
  Graduate Texts in Mathematics 9, Ch. I, MR323842.
* [H. Matsumura, *Commutative Ring Theory*][matsumura1987] (1987), Cambridge University Press, §8 &
  Ch. 9, doi:10.1017/cbo9781139171762, ISBN 9781139171762.
* [D. Eisenbud, *Commutative Algebra*][Eisenbud1995] (1995), Graduate Texts in Mathematics, Ch. 7 &
  Ch. 16, doi:10.1007/978-1-4612-5350-1, ISBN 978-0-387-94268-1.
* [N. Bourbaki, *Lie Groups and Lie Algebras. Chapters 1--3*][bourbaki1975] (1998), Elements of
  Mathematics, Ch. I--III, ISBN 3-540-64242-0, MR1728312.
* Zhiqiang Li, Cunguang Cheng, Shiyuan Liu, Rencai Lu, Kaiming Zhao, et al., *Simple smooth
  modules over the Lie algebras of polynomial vector fields*, arXiv:2506.18262 (2025) (source
  licensed under CC BY 4.0).

## Tags

witt algebra, formal vector fields, multivariate power series, derivation, filtration, Lie algebra
-/

public section

noncomputable section

namespace MvPowerSeries

private lemma derivation_sum_apply {R A M ι : Type*} [CommSemiring R] [CommSemiring A]
    [Algebra R A] [AddCommMonoid M] [Module A M] [Module R M]
    (s : Finset ι) (f : ι → Derivation R A M) (a : A) :
    (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a := by
  rw [← Derivation.coeFn_coe, Derivation.coe_sum_linearMap, LinearMap.sum_apply]; rfl

section StructureTheorem

variable {R : Type*} [CommRing R] {σ : Type*}

private lemma coeff_X_mul_eq (j : σ) (f : MvPowerSeries σ R) (α : σ →₀ ℕ) :
    coeff α (X j * f) =
      if Finsupp.single j 1 ≤ α then coeff (α - Finsupp.single j 1) f else 0 := by
  rw [X, coeff_monomial_mul, one_mul]

private lemma exists_sum_X_mul_of_coeff_zero [Fintype σ] {m : ℕ} {g : MvPowerSeries σ R}
    (hg : ∀ α : σ →₀ ℕ, α.degree < m + 1 → coeff α g = 0) :
    ∃ h : σ → MvPowerSeries σ R,
      g = ∑ j : σ, X j * h j ∧ ∀ (j : σ) (β : σ →₀ ℕ), β.degree < m → coeff β (h j) = 0 := by
  classical
  let pick : (σ →₀ ℕ) → Option σ := fun α ↦
    if hα : α ≠ 0 then some (Finsupp.support_nonempty_iff.mpr hα).choose else none
  have hpick_some : ∀ {α : σ →₀ ℕ} (hα : α ≠ 0),
      ∃ j₀ ∈ α.support, pick α = some j₀ := fun hα ↦
    ⟨(Finsupp.support_nonempty_iff.mpr hα).choose,
      (Finsupp.support_nonempty_iff.mpr hα).choose_spec, dite_eq_left hα⟩
  let h : σ → MvPowerSeries σ R := fun j β ↦
    if pick (β + Finsupp.single j 1) = some j then coeff (β + Finsupp.single j 1) g else 0
  have hcoeff : ∀ (j : σ) (β : σ →₀ ℕ),
      coeff β (h j) =
        if pick (β + Finsupp.single j 1) = some j then coeff (β + Finsupp.single j 1) g else 0 :=
    fun _ _ ↦ rfl
  refine ⟨h, ?_, ?_⟩
  · ext α
    rw [map_sum]
    by_cases hα : α = 0
    · subst hα
      rw [hg 0 (by simp only [map_zero]; exact Nat.zero_lt_succ _)]
      symm
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [coeff_X_mul_eq, ite_eq_right]
      intro hle; exact absurd (hle j) (by simp)
    · obtain ⟨j₀, hj₀_mem, hpick_eq⟩ := hpick_some hα
      have hj₀_le : Finsupp.single j₀ 1 ≤ α :=
        Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hj₀_mem))
      symm
      rw [Finset.sum_eq_single j₀]
      · rw [coeff_X_mul_eq, ite_eq_left hj₀_le, hcoeff, tsub_add_cancel_of_le hj₀_le, hpick_eq,
          ite_eq_left rfl]
      · intro j _ hne
        rw [coeff_X_mul_eq]
        split_ifs with hle
        · rw [hcoeff, tsub_add_cancel_of_le hle, hpick_eq, ite_eq_right]
          intro hsome; exact hne (Option.some.inj hsome).symm
        · rfl
      · intro hnot; exact absurd (Finset.mem_univ j₀) hnot
  · intro j β hβ
    rw [hcoeff]
    split_ifs
    · exact hg (β + Finsupp.single j 1) (by simp only [map_add, Finsupp.degree_single]; omega)
    · rfl

private lemma coeff_derivation_eq_zero_of_lt [Finite σ]
    (D : Derivation R (MvPowerSeries σ R) (MvPowerSeries σ R)) (m : ℕ) :
    ∀ {g : MvPowerSeries σ R}, (∀ α : σ →₀ ℕ, α.degree < m + 1 → coeff α g = 0) →
      ∀ α : σ →₀ ℕ, α.degree < m → coeff α (D g) = 0 := by
  let _ := Fintype.ofFinite σ
  induction m with
  | zero => intro g _ α hα; exact absurd hα (Nat.not_lt_zero _)
  | succ m ih =>
    intro g hg α hα
    obtain ⟨h, rfl, hh⟩ := exists_sum_X_mul_of_coeff_zero hg
    rw [map_sum, map_sum]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [D.leibniz, smul_eq_mul, smul_eq_mul, map_add]
    have h1 : coeff α (X j * D (h j)) = 0 := by
      rw [coeff_X_mul_eq]
      split_ifs with hle
      · refine ih (hh j) (α - Finsupp.single j 1) ?_
        have hsub : (α - Finsupp.single j 1).degree + 1 = α.degree := by
          have := congr_arg Finsupp.degree (tsub_add_cancel_of_le hle)
          simpa only [map_add, Finsupp.degree_single] using this
        omega
      · rfl
    have h2 : coeff α (h j * D (X j)) = 0 := by
      classical
      rw [coeff_mul]
      refine Finset.sum_eq_zero fun uv huv ↦ ?_
      rw [Finset.mem_antidiagonal] at huv
      have hu : uv.1.degree < m + 1 := by
        have hadd : uv.1.degree + uv.2.degree = α.degree := by rw [← map_add, huv]
        omega
      rw [hh j uv.1 hu, zero_mul]
    rw [h1, h2, add_zero]

private lemma derivation_coe_eq_zero_of_X_eq_zero
    {E : Derivation R (MvPowerSeries σ R) (MvPowerSeries σ R)}
    (hE : ∀ i : σ, E (X i) = 0) (p : MvPolynomial σ R) :
    E (p : MvPowerSeries σ R) = 0 := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [MvPolynomial.coe_C, show (C a : MvPowerSeries σ R) = algebraMap R (MvPowerSeries σ R) a
      from rfl, E.map_algebraMap]
  | add p q hp hq => rw [MvPolynomial.coe_add, map_add, hp, hq, add_zero]
  | mul_X p i hp =>
    rw [MvPolynomial.coe_mul, MvPolynomial.coe_X, E.leibniz, hp, hE i, smul_zero, smul_zero,
      add_zero]

variable (R σ)

/-- Every `R`-derivation `D` of `MvPowerSeries σ R` (with `σ` finite) evaluates on any formal
power series `f` as `D f = ∑ i, D (X i) * pderiv i f`. -/
theorem derivation_apply_eq_sum [Fintype σ]
    (D : Derivation R (MvPowerSeries σ R) (MvPowerSeries σ R)) (f : MvPowerSeries σ R) :
    D f = ∑ i : σ, D (X i) * pderiv i f := by
  classical
  let E : Derivation R (MvPowerSeries σ R) (MvPowerSeries σ R) :=
    D - ∑ i : σ, D (X i) • pderiv i
  have hEX : ∀ j : σ, E (X j) = 0 := fun j ↦ by
    dsimp only [E]
    rw [sub_apply, derivation_sum_apply]
    simp [pderiv_X, Pi.single_apply]
  have hEf : E f = 0 := by
    ext d
    let p : MvPolynomial σ R := truncTotal (d.degree + 2) f
    let rem : MvPowerSeries σ R := f - (p : MvPowerSeries σ R)
    have hrem : ∀ α : σ →₀ ℕ, α.degree < d.degree + 2 → coeff α rem = 0 := fun α hα ↦ by
      rw [map_sub, MvPolynomial.coeff_coe, coeff_truncTotal f hα, sub_self]
    have hErem : coeff d (E rem) = 0 :=
      coeff_derivation_eq_zero_of_lt E (d.degree + 1) hrem d (Nat.lt_succ_self _)
    rw [show f = (p : MvPowerSeries σ R) + rem from (add_sub_cancel _ _).symm, map_add,
      derivation_coe_eq_zero_of_X_eq_zero hEX p, zero_add, hErem, map_zero]
  have hsub : D f - ∑ i : σ, D (X i) * pderiv i f = 0 := by
    simpa only [E, sub_apply, derivation_sum_apply, smul_apply, smul_eq_mul] using hEf
  exact sub_eq_zero.mp hsub

/-- Every `R`-derivation `D` of `MvPowerSeries σ R` (with `σ` finite) equals
`∑ i, D (X i) • pderiv i`. -/
theorem derivation_eq_sum_pderiv [Fintype σ]
    (D : Derivation R (MvPowerSeries σ R) (MvPowerSeries σ R)) :
    D = ∑ i : σ, D (X i) • pderiv i := by
  apply Derivation.ext
  intro f
  rw [derivation_sum_apply]
  simpa only [smul_apply, smul_eq_mul] using derivation_apply_eq_sum R σ D f

/-- Two `R`-derivations of `MvPowerSeries σ R` (`σ` finite) that agree on all variables `X i` are
equal. -/
theorem derivation_ext_of_X [Finite σ]
    {D₁ D₂ : Derivation R (MvPowerSeries σ R) (MvPowerSeries σ R)}
    (h : ∀ i : σ, D₁ (X i) = D₂ (X i)) :
    D₁ = D₂ := by
  let _ := Fintype.ofFinite σ
  rw [derivation_eq_sum_pderiv R σ D₁, derivation_eq_sum_pderiv R σ D₂]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [h i]

/-- Coordinate linear equivalence identifying `Derivation R (MvPowerSeries σ R) (MvPowerSeries σ R)`
with `σ → MvPowerSeries σ R` via evaluation on variables `X i`, with explicit inverse
`f ↦ ∑ i, f i • pderiv i`. -/
@[expose]
def derivationEvalEquiv [Fintype σ] :
    Derivation R (MvPowerSeries σ R) (MvPowerSeries σ R) ≃ₗ[R] (σ → MvPowerSeries σ R) where
  toFun D i := D (X i)
  invFun f := ∑ i : σ, f i • pderiv i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv D := (derivation_eq_sum_pderiv R σ D).symm
  right_inv f := by
    classical
    funext j; dsimp only; rw [derivation_sum_apply]
    simp [pderiv_X, Pi.single_apply]

/-- Forward evaluation formula for `MvPowerSeries.derivationEvalEquiv`. -/
@[simp]
theorem derivationEvalEquiv_apply [Fintype σ]
    (D : Derivation R (MvPowerSeries σ R) (MvPowerSeries σ R)) (i : σ) :
    derivationEvalEquiv R σ D i = D (X i) := rfl

/-- Inverse evaluation formula for `MvPowerSeries.derivationEvalEquiv`. -/
@[simp]
theorem derivationEvalEquiv_symm_apply [Fintype σ] (f : σ → MvPowerSeries σ R) :
    (derivationEvalEquiv R σ).symm f = ∑ i : σ, f i • pderiv i := rfl

end StructureTheorem

end MvPowerSeries

namespace MvPolynomial

section Embedding

variable (R : Type*) [CommRing R] (σ : Type*)

private lemma derivationToMvPowerSeries_apply_coe_aux [Fintype σ]
    (D : Derivation R (MvPolynomial σ R) (MvPolynomial σ R)) (p : MvPolynomial σ R) :
    (∑ i : σ, (D (X i) : MvPowerSeries σ R) • MvPowerSeries.pderiv i) (p : MvPowerSeries σ R) =
      (D p : MvPowerSeries σ R) := by
  have hsum : (∑ i : σ, (D (X i) : MvPowerSeries σ R) • MvPowerSeries.pderiv i)
      (p : MvPowerSeries σ R) =
      ∑ i : σ, (D (X i) : MvPowerSeries σ R) * (pderiv i p : MvPowerSeries σ R) := by
    rw [← Derivation.coeFn_coe, Derivation.coe_sum_linearMap, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change ((D (X i) : MvPowerSeries σ R) • MvPowerSeries.pderiv i) (p : MvPowerSeries σ R) = _
    rw [smul_apply, smul_eq_mul, MvPowerSeries.pderiv_coe]
  rw [hsum]
  conv_rhs => rw [derivation_eq_sum_pderiv R σ D]
  have hpoly :
      (∑ i : σ, D (X i) • (pderiv i : Derivation R (MvPolynomial σ R) (MvPolynomial σ R))) p =
        ∑ i : σ, D (X i) * pderiv i p := by
    rw [← Derivation.coeFn_coe, Derivation.coe_sum_linearMap, LinearMap.sum_apply]
    rfl
  rw [hpoly]
  have hmap : ((∑ i : σ, D (X i) * pderiv i p : MvPolynomial σ R) : MvPowerSeries σ R) =
      ∑ i : σ, ((D (X i) * pderiv i p : MvPolynomial σ R) : MvPowerSeries σ R) := by
    ext α
    rw [MvPolynomial.coeff_coe, coeff_sum, map_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ (MvPolynomial.coeff_coe _ _).symm
  rw [hmap]
  exact Finset.sum_congr rfl fun i _ ↦ (coe_mul _ _).symm

/-- The canonical Lie algebra embedding `W_σ(R) →ₗ⁅R⁆ 𝒲_σ(R)` from polynomial derivations to
formal power series derivations, sending `D` to `∑ i, (D (X i) : MvPowerSeries σ R) • pderiv i`. -/
@[expose]
def derivationToMvPowerSeries [Fintype σ] :
    Derivation R (MvPolynomial σ R) (MvPolynomial σ R) →ₗ⁅R⁆
      Derivation R (MvPowerSeries σ R) (MvPowerSeries σ R) where
  toFun D := ∑ i : σ, (D (X i) : MvPowerSeries σ R) • MvPowerSeries.pderiv i
  map_add' D₁ D₂ := by
    apply MvPowerSeries.derivation_ext_of_X R σ
    intro j
    rw [← coe_X, derivationToMvPowerSeries_apply_coe_aux, add_apply, add_apply,
      derivationToMvPowerSeries_apply_coe_aux, derivationToMvPowerSeries_apply_coe_aux, coe_add]
  map_smul' r D := by
    apply MvPowerSeries.derivation_ext_of_X R σ
    intro j
    rw [← coe_X, derivationToMvPowerSeries_apply_coe_aux, RingHom.id_apply, smul_apply, smul_apply,
      derivationToMvPowerSeries_apply_coe_aux, coe_smul]
  map_lie' {D₁ D₂} := by
    apply MvPowerSeries.derivation_ext_of_X R σ
    intro j
    rw [← coe_X, derivationToMvPowerSeries_apply_coe_aux, Derivation.commutator_apply,
      Derivation.commutator_apply, derivationToMvPowerSeries_apply_coe_aux,
      derivationToMvPowerSeries_apply_coe_aux, derivationToMvPowerSeries_apply_coe_aux,
      derivationToMvPowerSeries_apply_coe_aux]
    ext α; simp [MvPolynomial.coeff_coe]

/-- Definitional formula for `MvPolynomial.derivationToMvPowerSeries`. -/
theorem derivationToMvPowerSeries_def [Fintype σ]
    (D : Derivation R (MvPolynomial σ R) (MvPolynomial σ R)) :
    derivationToMvPowerSeries R σ D =
      ∑ i : σ, (D (X i) : MvPowerSeries σ R) • MvPowerSeries.pderiv i := rfl

/-- Compatibility of `MvPolynomial.derivationToMvPowerSeries` with the polynomial-to-power-series
inclusion. -/
@[simp]
theorem derivationToMvPowerSeries_apply_coe [Fintype σ]
    (D : Derivation R (MvPolynomial σ R) (MvPolynomial σ R)) (p : MvPolynomial σ R) :
    derivationToMvPowerSeries R σ D (p : MvPowerSeries σ R) = (D p : MvPowerSeries σ R) :=
  derivationToMvPowerSeries_apply_coe_aux R σ D p

/-- Evaluation of `MvPolynomial.derivationToMvPowerSeries R σ D` on a variable `MvPowerSeries.X i`.
-/
@[simp]
theorem derivationToMvPowerSeries_apply_X [Fintype σ]
    (D : Derivation R (MvPolynomial σ R) (MvPolynomial σ R)) (i : σ) :
    derivationToMvPowerSeries R σ D (MvPowerSeries.X i) = (D (X i) : MvPowerSeries σ R) := by
  rw [← coe_X, derivationToMvPowerSeries_apply_coe]

/-- The Lie algebra homomorphism `MvPolynomial.derivationToMvPowerSeries R σ` is injective. -/
theorem derivationToMvPowerSeries_injective [Fintype σ] :
    Function.Injective (derivationToMvPowerSeries R σ) := by
  intro D₁ D₂ h
  apply derivation_ext
  intro i
  have hi : derivationToMvPowerSeries R σ D₁ (MvPowerSeries.X i) =
      derivationToMvPowerSeries R σ D₂ (MvPowerSeries.X i) :=
    congr_arg (fun D ↦ D (MvPowerSeries.X i)) h
  rwa [derivationToMvPowerSeries_apply_X, derivationToMvPowerSeries_apply_X, coe_inj] at hi

/-- The embedding `MvPolynomial.derivationToMvPowerSeries` sends each monomial vector field
`t^α ∂_i` to `MvPowerSeries.monomial α 1 • MvPowerSeries.pderiv i`. -/
@[simp]
theorem derivationToMvPowerSeries_derivationMonomial [Fintype σ] (α : σ →₀ ℕ) (i : σ) :
    derivationToMvPowerSeries R σ (derivationMonomial R α i) =
      MvPowerSeries.monomial α (1 : R) • MvPowerSeries.pderiv i := by
  classical
  apply MvPowerSeries.derivation_ext_of_X R σ
  intro j
  rw [derivationToMvPowerSeries_apply_X, derivationMonomial_X, smul_apply, smul_eq_mul,
    MvPowerSeries.pderiv_X, Pi.single_apply]
  by_cases h : i = j
  · subst h; simp
  · simp [h, Ne.symm h]

end Embedding

end MvPolynomial

namespace MvPowerSeries

section FiltrationAndHomogPart

variable (R : Type*) [CommRing R] (σ : Type*)

private lemma coeff_derivation_of_lt_order [Finite σ] {r m : ℤ}
    {D : Derivation R (MvPowerSeries σ R) (MvPowerSeries σ R)}
    (hD : ∀ (i : σ) (α : σ →₀ ℕ), (α.degree : ℤ) < r + 1 → coeff α (D (X i)) = 0)
    {f : MvPowerSeries σ R} (hf : ∀ β : σ →₀ ℕ, (β.degree : ℤ) < m → coeff β f = 0)
    {α : σ →₀ ℕ} (hα : (α.degree : ℤ) < m + r) :
    coeff α (D f) = 0 := by
  classical
  let _ := Fintype.ofFinite σ
  rw [derivation_apply_eq_sum R σ D f, map_sum]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun uv huv ↦ ?_
  rw [Finset.mem_antidiagonal] at huv
  have hadd : uv.1.degree + uv.2.degree = α.degree := by rw [← map_add, huv]
  by_cases hu : (uv.1.degree : ℤ) < r + 1
  · rw [hD k uv.1 hu, zero_mul]
  · have hv : ((uv.2 + Finsupp.single k 1).degree : ℤ) < m := by
      simp only [map_add, Finsupp.degree_single, Nat.cast_add, Nat.cast_one]; omega
    rw [coeff_pderiv, hf _ hv, zero_mul, mul_zero]

private lemma coeff_commutator_of_lt_order [Finite σ] {r s : ℤ}
    {D₁ D₂ : Derivation R (MvPowerSeries σ R) (MvPowerSeries σ R)}
    (h₁ : ∀ (i : σ) (α : σ →₀ ℕ), (α.degree : ℤ) < r + 1 → coeff α (D₁ (X i)) = 0)
    (h₂ : ∀ (i : σ) (α : σ →₀ ℕ), (α.degree : ℤ) < s + 1 → coeff α (D₂ (X i)) = 0)
    {i : σ} {α : σ →₀ ℕ} (hα : (α.degree : ℤ) < r + s + 1) :
    coeff α (⁅D₁, D₂⁆ (X i)) = 0 := by
  rw [Derivation.commutator_apply, map_sub]
  have h12 : coeff α (D₁ (D₂ (X i))) = 0 :=
    coeff_derivation_of_lt_order R σ h₁ (fun β hβ ↦ h₂ i β hβ) (by omega)
  have h21 : coeff α (D₂ (D₁ (X i))) = 0 :=
    coeff_derivation_of_lt_order R σ h₂ (fun β hβ ↦ h₁ i β hβ) (by omega)
  rw [h12, h21, sub_self]

/-- The order filtration Lie subalgebra `ℒ_j` of the formal Witt Lie algebra, consisting of formal
derivations `D` whose variable images `D (X i)` have vanishing coefficients in all degrees
strictly less than `j + 1`. -/
@[expose]
def formalWittFiltration [Finite σ] (j : ℤ) :
    LieSubalgebra R (Derivation R (MvPowerSeries σ R) (MvPowerSeries σ R)) where
  carrier := { D | ∀ (i : σ) (α : σ →₀ ℕ), (α.degree : ℤ) < j + 1 → coeff α (D (X i)) = 0 }
  add_mem' {D₁ D₂} h₁ h₂ i α hα := by
    rw [add_apply, map_add, h₁ i α hα, h₂ i α hα, add_zero]
  zero_mem' i α _ := by simp
  smul_mem' c {D} hD i α hα := by
    rw [smul_apply, map_smul, hD i α hα, smul_zero]
  lie_mem' {D₁ D₂} h₁ h₂ i α hα := by
    by_cases hj : j ≤ -1
    · omega
    · exact coeff_commutator_of_lt_order R σ h₁ h₂ (by omega)

/-- Membership characterization for `MvPowerSeries.formalWittFiltration`. -/
@[simp, grind =]
theorem mem_formalWittFiltration_iff [Finite σ] {j : ℤ}
    {D : Derivation R (MvPowerSeries σ R) (MvPowerSeries σ R)} :
    D ∈ formalWittFiltration R σ j ↔
      ∀ (i : σ) (α : σ →₀ ℕ), (α.degree : ℤ) < j + 1 → coeff α (D (X i)) = 0 := Iff.rfl

/-- For `j ≤ -1`, `formalWittFiltration R σ j` is the whole formal Witt Lie algebra `⊤`. -/
theorem formalWittFiltration_eq_top_of_le_neg_one [Finite σ] {j : ℤ} (hj : j ≤ -1) :
    formalWittFiltration R σ j = ⊤ := by
  ext D
  simp only [mem_formalWittFiltration_iff, LieSubalgebra.mem_top, iff_true]
  intro _ α hα; omega

/-- At `j = -1`, `formalWittFiltration R σ (-1)` equals `⊤`. -/
@[simp]
theorem formalWittFiltration_neg_one_eq_top [Finite σ] : formalWittFiltration R σ (-1) = ⊤ :=
  formalWittFiltration_eq_top_of_le_neg_one R σ le_rfl

/-- The order filtration `formalWittFiltration R σ` is antitone in the filtration index. -/
theorem formalWittFiltration_antitone [Finite σ] : Antitone (formalWittFiltration R σ) :=
  fun _ _ hij _ hD k α hα ↦ hD k α (by omega)

/-- The order filtration is a Lie algebra filtration: `[ℒ_i, ℒ_j] ⊆ ℒ_{i + j}`. -/
theorem lie_mem_formalWittFiltration [Finite σ] {i j : ℤ}
    {D₁ D₂ : Derivation R (MvPowerSeries σ R) (MvPowerSeries σ R)}
    (h₁ : D₁ ∈ formalWittFiltration R σ i) (h₂ : D₂ ∈ formalWittFiltration R σ j) :
    ⁅D₁, D₂⁆ ∈ formalWittFiltration R σ (i + j) :=
  fun _ _ hα ↦ coeff_commutator_of_lt_order R σ h₁ h₂ hα

/-- A polynomial derivation embeds into `formalWittFiltration R σ j` iff it lies in
`MvPolynomial.wittGe R σ j`. -/
theorem derivationToMvPowerSeries_mem_formalWittFiltration_iff [Fintype σ] {j : ℤ}
    {D : Derivation R (MvPolynomial σ R) (MvPolynomial σ R)} :
    MvPolynomial.derivationToMvPowerSeries R σ D ∈ formalWittFiltration R σ j ↔
      D ∈ MvPolynomial.wittGe R σ j := by
  simp only [mem_formalWittFiltration_iff, MvPolynomial.mem_wittGe_iff,
    MvPolynomial.derivationToMvPowerSeries_apply_X, MvPolynomial.coeff_coe]

private def seriesHomogPoly [Finite σ] (k : ℤ) : MvPowerSeries σ R →ₗ[R] MvPolynomial σ R :=
  if 0 ≤ k + 1 then
    truncFinset R (Finsupp.finite_of_degree_eq (σ := σ) (k + 1).toNat).toFinset
  else
    0

private lemma coeff_seriesHomogPoly [Finite σ] (k : ℤ) (f : MvPowerSeries σ R) (α : σ →₀ ℕ) :
    (seriesHomogPoly R σ k f).coeff α =
      if (α.degree : ℤ) = k + 1 then coeff α f else 0 := by
  classical
  by_cases hk : 0 ≤ k + 1
  · simp only [seriesHomogPoly, ite_eq_left hk, coeff_truncFinset, Set.Finite.mem_toFinset,
      Set.mem_ofPred_eq]
    have hiff : α.degree = (k + 1).toNat ↔ (α.degree : ℤ) = k + 1 := by omega
    simp only [hiff]
  · simp only [seriesHomogPoly, ite_eq_right hk, LinearMap.zero_apply, AddMonoidAlgebra.coeff_zero,
      FunLike.coe_zero, Pi.zero_apply]
    rw [ite_eq_right (by omega)]

/-- The `R`-linear projection extracting the degree-`k` polynomial homogeneous component `D_k` of a
formal derivation `D`. For `k < -1`, this map is `0`. -/
def derivationHomogPart [Finite σ] (k : ℤ) :
    Derivation R (MvPowerSeries σ R) (MvPowerSeries σ R) →ₗ[R]
      Derivation R (MvPolynomial σ R) (MvPolynomial σ R) :=
  (MvPolynomial.mkDerivationEquiv (R := R) (σ := σ) (A := MvPolynomial σ R)).toLinearMap.comp <|
    LinearMap.pi fun i : σ ↦
      (seriesHomogPoly R σ k).comp
        ({ toFun := fun D ↦ D (X i)
           map_add' := fun _ _ ↦ rfl
           map_smul' := fun _ _ ↦ rfl } :
          Derivation R (MvPowerSeries σ R) (MvPowerSeries σ R) →ₗ[R] MvPowerSeries σ R)

/-- Coefficient formula for `derivationHomogPart R σ k D (MvPolynomial.X i)`. -/
@[simp]
theorem coeff_derivationHomogPart_X [Finite σ] (k : ℤ)
    (D : Derivation R (MvPowerSeries σ R) (MvPowerSeries σ R)) (α : σ →₀ ℕ) (i : σ) :
    (derivationHomogPart R σ k D (MvPolynomial.X i)).coeff α =
      if (α.degree : ℤ) = k + 1 then coeff α (D (X i)) else 0 := by
  have heval : derivationHomogPart R σ k D (MvPolynomial.X i) =
      seriesHomogPoly R σ k (D (X i)) :=
    MvPolynomial.mkDerivation_X R (fun j ↦ seriesHomogPoly R σ k (D (X j))) i
  rw [heval, coeff_seriesHomogPoly]

/-- The degree-`k` component `derivationHomogPart R σ k D` lies in `MvPolynomial.wittPiece R σ k`.
-/
theorem derivationHomogPart_mem_wittPiece [Finite σ] (k : ℤ)
    (D : Derivation R (MvPowerSeries σ R) (MvPowerSeries σ R)) :
    derivationHomogPart R σ k D ∈ MvPolynomial.wittPiece R σ k := by
  intro i α hα
  rw [coeff_derivationHomogPart_X, ite_eq_right hα]

/-- For `k < -1`, the homogeneous component `derivationHomogPart R σ k D` vanishes. -/
theorem derivationHomogPart_of_lt_neg_one [Finite σ] {k : ℤ} (hk : k < -1)
    (D : Derivation R (MvPowerSeries σ R) (MvPowerSeries σ R)) :
    derivationHomogPart R σ k D = 0 := by
  have hmem := derivationHomogPart_mem_wittPiece R σ k D
  rwa [MvPolynomial.wittPiece_eq_bot_of_lt_neg_one R σ hk, Submodule.mem_bot] at hmem

/-- If `D ∈ formalWittFiltration R σ j` and `k < j`, then `derivationHomogPart R σ k D = 0`. -/
theorem derivationHomogPart_eq_zero_of_mem_formalWittFiltration [Finite σ] {j k : ℤ}
    {D : Derivation R (MvPowerSeries σ R) (MvPowerSeries σ R)}
    (hD : D ∈ formalWittFiltration R σ j) (hkj : k < j) :
    derivationHomogPart R σ k D = 0 := by
  ext i α
  rw [coeff_derivationHomogPart_X, zero_apply, AddMonoidAlgebra.coeff_zero, FunLike.coe_zero,
    Pi.zero_apply]
  split_ifs with hdeg
  · exact hD i α (by omega)
  · rfl

/-- Applying `derivationHomogPart R σ k` to the formal embedding of
`D ∈ MvPolynomial.wittPiece R σ k` recovers `D`. -/
theorem derivationHomogPart_toMvPowerSeries_of_mem_wittPiece [Fintype σ] {k : ℤ}
    {D : Derivation R (MvPolynomial σ R) (MvPolynomial σ R)}
    (hD : D ∈ MvPolynomial.wittPiece R σ k) :
    derivationHomogPart R σ k (MvPolynomial.derivationToMvPowerSeries R σ D) = D := by
  ext i α
  rw [coeff_derivationHomogPart_X, MvPolynomial.derivationToMvPowerSeries_apply_X,
    MvPolynomial.coeff_coe]
  split_ifs with hdeg
  · rfl
  · exact (hD i α hdeg).symm

/-- Applying `derivationHomogPart R σ l` to the formal embedding of
`D ∈ MvPolynomial.wittPiece R σ k` gives `0` whenever `l ≠ k`. -/
theorem derivationHomogPart_toMvPowerSeries_of_mem_wittPiece_ne [Fintype σ] {k l : ℤ}
    {D : Derivation R (MvPolynomial σ R) (MvPolynomial σ R)}
    (hD : D ∈ MvPolynomial.wittPiece R σ k) (hkl : l ≠ k) :
    derivationHomogPart R σ l (MvPolynomial.derivationToMvPowerSeries R σ D) = 0 := by
  ext i α
  rw [coeff_derivationHomogPart_X, MvPolynomial.derivationToMvPowerSeries_apply_X,
    MvPolynomial.coeff_coe, zero_apply, AddMonoidAlgebra.coeff_zero, FunLike.coe_zero,
    Pi.zero_apply]
  split_ifs with hdeg
  · exact hD i α (by omega)
  · rfl

/-- Subtracting the partial sum of homogeneous components of degrees `-1 ≤ k ≤ N` leaves a formal
derivation in `formalWittFiltration R σ (N + 1)`. -/
theorem sub_sum_derivationHomogPart_mem_formalWittFiltration [Fintype σ] (N : ℤ)
    (D : Derivation R (MvPowerSeries σ R) (MvPowerSeries σ R)) :
    D - ∑ k ∈ Finset.Icc (-1 : ℤ) N,
        MvPolynomial.derivationToMvPowerSeries R σ (derivationHomogPart R σ k D) ∈
      formalWittFiltration R σ (N + 1) := by
  intro i α hα
  rw [sub_apply, map_sub, derivation_sum_apply, map_sum]
  have hmem : (α.degree : ℤ) - 1 ∈ Finset.Icc (-1 : ℤ) N := by rw [Finset.mem_Icc]; omega
  have hsum :
      ∑ k ∈ Finset.Icc (-1 : ℤ) N,
        coeff α ((MvPolynomial.derivationToMvPowerSeries R σ (derivationHomogPart R σ k D)) (X i)) =
      coeff α (D (X i)) := by
    rw [Finset.sum_eq_single ((α.degree : ℤ) - 1)]
    · rw [MvPolynomial.derivationToMvPowerSeries_apply_X, MvPolynomial.coeff_coe,
        coeff_derivationHomogPart_X, ite_eq_left (by omega)]
    · intro k _ hne
      rw [MvPolynomial.derivationToMvPowerSeries_apply_X, MvPolynomial.coeff_coe,
        coeff_derivationHomogPart_X, ite_eq_right (by omega)]
    · intro hnot; exact absurd hmem hnot
  rw [hsum, sub_self]

/-- Exact graded bracket convolution formula for homogeneous components of formal derivations:
for `-1 ≤ k`, `(⁅D₁, D₂⁆)_k = ∑_{i = -1}^{k + 1} ⁅(D₁)_i, (D₂)_{k - i}⁆`. -/
theorem derivationHomogPart_lie [Finite σ] {k : ℤ} (hk : -1 ≤ k)
    (D₁ D₂ : Derivation R (MvPowerSeries σ R) (MvPowerSeries σ R)) :
    derivationHomogPart R σ k ⁅D₁, D₂⁆ =
      ∑ i ∈ Finset.Icc (-1 : ℤ) (k + 1),
        ⁅derivationHomogPart R σ i D₁, derivationHomogPart R σ (k - i) D₂⁆ := by
  let _ := Fintype.ofFinite σ
  let φ := MvPolynomial.derivationToMvPowerSeries R σ
  let P₁ := ∑ i ∈ Finset.Icc (-1 : ℤ) (k + 1), φ (derivationHomogPart R σ i D₁)
  let P₂ := ∑ j ∈ Finset.Icc (-1 : ℤ) (k + 1), φ (derivationHomogPart R σ j D₂)
  let R₁ := D₁ - P₁
  let R₂ := D₂ - P₂
  -- Step 1: Truncate both derivations at degree `k + 1` and bound the remainders in `ℒ_{k + 2}`.
  have hR₁ : R₁ ∈ formalWittFiltration R σ (k + 2) := by
    simpa only [R₁, P₁, φ, show k + 1 + 1 = k + 2 by omega] using
      sub_sum_derivationHomogPart_mem_formalWittFiltration R σ (k + 1) D₁
  have hR₂ : R₂ ∈ formalWittFiltration R σ (k + 2) := by
    simpa only [R₂, P₂, φ, show k + 1 + 1 = k + 2 by omega] using
      sub_sum_derivationHomogPart_mem_formalWittFiltration R σ (k + 1) D₂
  have hP₁ : P₁ ∈ formalWittFiltration R σ (-1) := by
    rw [formalWittFiltration_neg_one_eq_top]; exact LieSubalgebra.mem_top _
  have hP₂ : P₂ ∈ formalWittFiltration R σ (-1) := by
    rw [formalWittFiltration_neg_one_eq_top]; exact LieSubalgebra.mem_top _
  -- Step 2: Cross and remainder brackets lie in `ℒ_{k + 1}`, so `derivationHomogPart k` kills them.
  have h12 : ⁅P₁, R₂⁆ ∈ formalWittFiltration R σ (k + 1) := by
    simpa only [show (-1 : ℤ) + (k + 2) = k + 1 by omega] using
      lie_mem_formalWittFiltration R σ hP₁ hR₂
  have h21 : ⁅R₁, P₂⁆ ∈ formalWittFiltration R σ (k + 1) := by
    simpa only [show (k + 2) + (-1 : ℤ) = k + 1 by omega] using
      lie_mem_formalWittFiltration R σ hR₁ hP₂
  have h22 : ⁅R₁, R₂⁆ ∈ formalWittFiltration R σ (k + 1) :=
    formalWittFiltration_antitone R σ (by omega : k + 1 ≤ (k + 2) + (k + 2))
      (lie_mem_formalWittFiltration R σ hR₁ hR₂)
  have hsplit : ⁅D₁, D₂⁆ = ⁅P₁, P₂⁆ + ⁅P₁, R₂⁆ + ⁅R₁, P₂⁆ + ⁅R₁, R₂⁆ := by
    conv_lhs =>
      rw [show D₁ = P₁ + R₁ from (add_sub_cancel _ _).symm,
        show D₂ = P₂ + R₂ from (add_sub_cancel _ _).symm]
    simp only [add_lie, lie_add]; abel
  rw [hsplit, map_add, map_add, map_add,
    derivationHomogPart_eq_zero_of_mem_formalWittFiltration R σ h12 (by omega),
    derivationHomogPart_eq_zero_of_mem_formalWittFiltration R σ h21 (by omega),
    derivationHomogPart_eq_zero_of_mem_formalWittFiltration R σ h22 (by omega),
    add_zero, add_zero, add_zero]
  -- Step 3: Expand `⁅P₁, P₂⁆`; only `j = k - i` survives projection onto degree `k`.
  dsimp only [P₁, P₂]
  rw [sum_lie, map_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [lie_sum, map_sum]
  have hik : k - i ∈ Finset.Icc (-1 : ℤ) (k + 1) := by rw [Finset.mem_Icc] at hi ⊢; omega
  rw [Finset.sum_eq_single (k - i)]
  · rw [← LieHom.map_lie]
    have hpiece : ⁅derivationHomogPart R σ i D₁, derivationHomogPart R σ (k - i) D₂⁆ ∈
        MvPolynomial.wittPiece R σ k := by
      simpa only [show i + (k - i) = k by omega] using
        MvPolynomial.lie_mem_wittPiece R σ
          (derivationHomogPart_mem_wittPiece R σ i D₁)
          (derivationHomogPart_mem_wittPiece R σ (k - i) D₂)
    exact derivationHomogPart_toMvPowerSeries_of_mem_wittPiece R σ hpiece
  · intro j _ hne
    rw [← LieHom.map_lie]
    exact derivationHomogPart_toMvPowerSeries_of_mem_wittPiece_ne R σ
      (MvPolynomial.lie_mem_wittPiece R σ
        (derivationHomogPart_mem_wittPiece R σ i D₁)
        (derivationHomogPart_mem_wittPiece R σ j D₂))
      (by omega)
  · intro hnot; exact absurd hik hnot

end FiltrationAndHomogPart

section Witnesses

variable (R : Type*) [CommRing R] [Nontrivial R]

/-- Positive and negative witnesses on the nontrivial carrier `Fin 2`:
the embedded Euler derivation lies in `formalWittFiltration R (Fin 2) 0` outside
`formalWittFiltration R (Fin 2) 1`, while the formal derivation `(∑_α t^α) ∂_0` lies outside
`formalWittFiltration R (Fin 2) 0` and outside the range of `derivationToMvPowerSeries`. -/
theorem formalWitt_nontrivial_witnesses :
    let e : Derivation R (MvPowerSeries (Fin 2) R) (MvPowerSeries (Fin 2) R) :=
      MvPolynomial.derivationToMvPowerSeries R (Fin 2) (MvPolynomial.wittEuler R (Fin 2))
    let s : MvPowerSeries (Fin 2) R := fun _ ↦ 1
    let f : Derivation R (MvPowerSeries (Fin 2) R) (MvPowerSeries (Fin 2) R) :=
      s • pderiv (R := R) (0 : Fin 2)
    e ∈ formalWittFiltration R (Fin 2) 0 ∧
      e ∉ formalWittFiltration R (Fin 2) 1 ∧
      f ∉ formalWittFiltration R (Fin 2) 0 ∧
      ∀ P : Derivation R (MvPolynomial (Fin 2) R) (MvPolynomial (Fin 2) R),
        MvPolynomial.derivationToMvPowerSeries R (Fin 2) P ≠ f := by
  intro e s f
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [derivationToMvPowerSeries_mem_formalWittFiltration_iff]
    exact MvPolynomial.wittEuler_mem_wittGe_zero R (Fin 2)
  · intro h
    have h1 := h 0 (Finsupp.single 0 1) (by simp)
    simp only [e, MvPolynomial.derivationToMvPowerSeries_apply_X, MvPolynomial.wittEuler_X,
      MvPolynomial.coeff_coe, MvPolynomial.coeff_X, ↓reduceIte] at h1
    exact one_ne_zero h1
  · intro h
    have h0 := h 0 0 (by simp)
    simp only [f, smul_apply, smul_eq_mul, pderiv_X_self, mul_one] at h0
    exact one_ne_zero h0
  · intro P hP
    let q : MvPolynomial (Fin 2) R := P (MvPolynomial.X 0)
    let α : Fin 2 →₀ ℕ := Finsupp.single 0 (q.totalDegree + 1)
    have hq_zero : q.coeff α = 0 :=
      MvPolynomial.coeff_eq_zero_of_totalDegree_lt (by change q.totalDegree < α.degree; simp [α])
    have hX := congr_arg (fun D ↦ coeff α (D (X 0))) hP
    simp only [MvPolynomial.derivationToMvPowerSeries_apply_X, MvPolynomial.coeff_coe,
      f, smul_apply, smul_eq_mul, pderiv_X_self, mul_one] at hX
    change q.coeff α = (1 : R) at hX
    rw [hq_zero] at hX
    exact zero_ne_one hX

end Witnesses

end MvPowerSeries
