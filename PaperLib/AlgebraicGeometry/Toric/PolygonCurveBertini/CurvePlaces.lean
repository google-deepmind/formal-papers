/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

public import PaperLib.AlgebraicGeometry.Toric.PolygonCurveBertini.LatticePolygonGeometry
public import PaperLib.AlgebraicGeometry.Toric.PolygonCurveBertini.ToricCurve
public import TauCeti.FieldTheory.FunctionField.Basic
public import TauCeti.FieldTheory.FunctionField.Place.Basic
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.RingTheory.Kaehler.Basic

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.Perfect
import Mathlib.FieldTheory.Separable
import Mathlib.RingTheory.DiscreteValuationRing.TFAE
import TauCeti.FieldTheory.FunctionField.Place.Degree
import TauCeti.FieldTheory.FunctionField.Place.OfValuationSubring

/-!
# Helper Lemmas for the Baker–Khovanskii Genus Formula

This module collects algebraic and valuation-theoretic building blocks used in
`PaperLib.AlgebraicGeometry.Toric.PolygonCurveBertini.Genus`:
- Lexicographic support-extremum lemmas for Laurent polynomials over `ℂ`.
- Local smooth-point place construction (`smooth_point_place`) yielding a place of degree 1
  with uniformizer `X₀ - a`.
- Logarithmic Kähler differential power rule and separability/transcendence helpers over `ℂ`.
- Edge polynomials `edgePoly D c i` and simple-root counting under edge nondegeneracy.

## References

* H. F. Baker, *Examples of applications of Newton's polygon to the theory of singular points of
  algebraic functions*, Trans. Cambridge Philos. Soc. **15** (1893), 403–450.
* A. G. Khovanskii, *Newton polyhedra and the genus of complete intersections*, Functional Analysis
  and Its Applications **12** (1978), 38–46.
* D. A. Cox, J. B. Little, and H. K. Schenck, *Toric Varieties*, Graduate Studies in Mathematics
  **124**, AMS, 2011, Section 10.5, Proposition 10.5.8.
* H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., GTM **254**, Springer, 2009.
-/

public section

open MvPolynomial TauCeti TauCeti.Toric EuclideanGeometry Polygon
open scoped KaehlerDifferential WithZero

namespace PaperLib.AlgebraicGeometry


/-! ### 1. Elementary Algebra Helpers: Taylor Decomposition and Lex-Order Support -/

/-- First-order Taylor decomposition of a bivariate polynomial `P ∈ ℂ[X₀, X₁]` at `(a, b)`,
together with the partial derivative identity `Q₂(b) = (∂₁ P)(a, b)`. -/
lemma mvPoly_taylor_fin2 (P : MvPolynomial (Fin 2) ℂ) (a b : ℂ) :
    ∃ (Q₁ : MvPolynomial (Fin 2) ℂ) (Q₂ : Polynomial ℂ),
      P = C (aeval ![a, b] P) + (X 0 - C a) * Q₁ +
        (X 1 - C b) * Polynomial.aeval (X (1 : Fin 2) : MvPolynomial (Fin 2) ℂ) Q₂ ∧
      Q₂.eval b = aeval ![a, b] (pderiv 1 P) := by
  have hex : ∃ (Q₁ : MvPolynomial (Fin 2) ℂ) (Q₂ : Polynomial ℂ),
      P = C (aeval ![a, b] P) + (X 0 - C a) * Q₁ +
        (X 1 - C b) * Polynomial.aeval (X (1 : Fin 2) : MvPolynomial (Fin 2) ℂ) Q₂ := by
    induction P using MvPolynomial.induction_on with
    | C r => exact ⟨0, 0, by simp⟩
    | add p q hp hq =>
      obtain ⟨Q₁p, Q₂p, hp'⟩ := hp
      obtain ⟨Q₁q, Q₂q, hq'⟩ := hq
      refine ⟨Q₁p + Q₁q, Q₂p + Q₂q, ?_⟩
      rw [map_add, map_add, map_add]
      linear_combination hp' + hq'
    | mul_X p j hp =>
      obtain ⟨Q₁, Q₂, hp'⟩ := hp
      fin_cases j
      · refine ⟨Q₁ * C a + p, Q₂ * Polynomial.C a, ?_⟩
        simp only [Fin.mk_zero, map_mul, aeval_X, Matrix.cons_val_zero, Polynomial.aeval_C,
          MvPolynomial.algebraMap_eq]
        linear_combination C a * hp'
      · refine ⟨Q₁ * X 1, Q₂ * Polynomial.X + Polynomial.C (aeval ![a, b] p), ?_⟩
        simp only [Fin.mk_one, map_mul, map_add, aeval_X, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, Polynomial.aeval_X, Polynomial.aeval_C,
          MvPolynomial.algebraMap_eq]
        linear_combination X 1 * hp'
  obtain ⟨Q₁, Q₂, hdecomp⟩ := hex
  refine ⟨Q₁, Q₂, hdecomp, ?_⟩
  have hev_Q2 : ∀ R : Polynomial ℂ,
      aeval ![a, b] (Polynomial.aeval (X (1 : Fin 2) : MvPolynomial (Fin 2) ℂ) R) = R.eval b := by
    intro R
    induction R using Polynomial.induction_on' with
    | add p q hp hq => simp [map_add, hp, hq]
    | monomial n r => simp [Polynomial.eval_monomial]
  have hpd := congrArg (fun g ↦ aeval ![a, b] (pderiv 1 g)) hdecomp
  simp [map_add, Derivation.leibniz, pderiv_X, hev_Q2] at hpd
  exact hpd.symm

/-- A strict additive linear order on `Fin 2 → ℤ` induced by `(φ m, m 0, m 1)`. -/
private def lexKey (φ : (Fin 2 → ℤ) →+ ℤ) (m : Fin 2 → ℤ) : ℤ ×ₗ ℤ ×ₗ ℤ :=
  toLex (φ m, toLex (m 0, m 1))

private lemma lexKey_injective (φ : (Fin 2 → ℤ) →+ ℤ) : Function.Injective (lexKey φ) := by
  intro u v h
  have h1 := congrArg (fun z : ℤ ×ₗ ℤ ×ₗ ℤ ↦ (ofLex (ofLex z).2).1) h
  have h2 := congrArg (fun z : ℤ ×ₗ ℤ ×ₗ ℤ ↦ (ofLex (ofLex z).2).2) h
  ext j; fin_cases j
  · exact h1
  · exact h2

private lemma lexKey_add (φ : (Fin 2 → ℤ) →+ ℤ) (u v : Fin 2 → ℤ) :
    lexKey φ (u + v) = lexKey φ u + lexKey φ v := by
  simp only [lexKey, map_add, Pi.add_apply]
  rfl

private lemma lexKey_add_lt_add_of_lt_of_le (φ : (Fin 2 → ℤ) →+ ℤ)
    {a b c d : Fin 2 → ℤ} (h1 : lexKey φ a < lexKey φ b) (h2 : lexKey φ c ≤ lexKey φ d) :
    lexKey φ (a + c) < lexKey φ (b + d) := by
  have hle_iff (x y : Fin 2 → ℤ) : lexKey φ x ≤ lexKey φ y ↔
      φ x < φ y ∨ (φ x = φ y ∧ (x 0 < y 0 ∨ (x 0 = y 0 ∧ x 1 ≤ y 1))) := by
    simp only [lexKey, Prod.Lex.le_iff, ofLex_toLex]
  have hlt_iff (x y : Fin 2 → ℤ) : lexKey φ x < lexKey φ y ↔
      φ x < φ y ∨ (φ x = φ y ∧ (x 0 < y 0 ∨ (x 0 = y 0 ∧ x 1 < y 1))) := by
    simp only [lexKey, Prod.Lex.lt_iff, ofLex_toLex]
  rw [hlt_iff] at h1 ⊢
  rw [hle_iff] at h2
  simp only [map_add, Pi.add_apply]
  rcases h1 with h1 | ⟨h1e, h1 | ⟨h1e0, h11⟩⟩ <;>
    rcases h2 with h2 | ⟨h2e, h2 | ⟨h2e0, h21⟩⟩ <;> omega

private lemma lexKey_le_zero_of_add_le (φ : (Fin 2 → ℤ) →+ ℤ)
    {a b : Fin 2 → ℤ} (h : lexKey φ (a + b) ≤ lexKey φ a) : lexKey φ b ≤ 0 := by
  have h0 : (0 : ℤ ×ₗ ℤ ×ₗ ℤ) = lexKey φ 0 := by simp [lexKey]; rfl
  rw [h0]
  have hle_iff (x y : Fin 2 → ℤ) : lexKey φ x ≤ lexKey φ y ↔
      φ x < φ y ∨ (φ x = φ y ∧ (x 0 < y 0 ∨ (x 0 = y 0 ∧ x 1 ≤ y 1))) := by
    simp only [lexKey, Prod.Lex.le_iff, ofLex_toLex]
  rw [hle_iff] at h ⊢
  simp only [map_add, map_zero, Pi.add_apply, Pi.zero_apply] at h ⊢
  omega

private lemma lexKey_zero_le_of_le_add (φ : (Fin 2 → ℤ) →+ ℤ)
    {a b : Fin 2 → ℤ} (h : lexKey φ a ≤ lexKey φ (a + b)) : 0 ≤ lexKey φ b := by
  have h0 : (0 : ℤ ×ₗ ℤ ×ₗ ℤ) = lexKey φ 0 := by simp [lexKey]; rfl
  rw [h0]
  have hle_iff (x y : Fin 2 → ℤ) : lexKey φ x ≤ lexKey φ y ↔
      φ x < φ y ∨ (φ x = φ y ∧ (x 0 < y 0 ∨ (x 0 = y 0 ∧ x 1 ≤ y 1))) := by
    simp only [lexKey, Prod.Lex.le_iff, ofLex_toLex]
  rw [hle_iff] at h ⊢
  simp only [map_add, map_zero, Pi.add_apply, Pi.zero_apply] at h ⊢
  omega

private lemma finsupp_finset_sum_apply {α ι β : Type*} [AddCommMonoid β]
    (s : Finset ι) (g : ι → α →₀ β) (x : α) :
    (∑ i ∈ s, g i) x = ∑ i ∈ s, g i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha]

/-- Product of two nonzero Laurent polynomials has support containing the sum of their
`lexKey φ`-maxima and the sum of their `lexKey φ`-minima. -/
private lemma mul_lexKey_extremes_mem_support (φ : (Fin 2 → ℤ) →+ ℤ)
    {p q : AddMonoidAlgebra ℂ (Fin 2 → ℤ)} (hp : p ≠ 0) (hq : q ≠ 0) :
    ∃ (mp mq np nq : Fin 2 → ℤ),
      mp ∈ p.coeff.support ∧ mq ∈ q.coeff.support ∧
      np ∈ p.coeff.support ∧ nq ∈ q.coeff.support ∧
      (∀ u ∈ p.coeff.support, lexKey φ u ≤ lexKey φ mp) ∧
      (∀ v ∈ q.coeff.support, lexKey φ v ≤ lexKey φ mq) ∧
      (∀ u ∈ p.coeff.support, lexKey φ np ≤ lexKey φ u) ∧
      (∀ v ∈ q.coeff.support, lexKey φ nq ≤ lexKey φ v) ∧
      mp + mq ∈ (p * q).coeff.support ∧ np + nq ∈ (p * q).coeff.support := by
  have hp_ne : p.coeff.support.Nonempty :=
    Finsupp.support_nonempty_iff.mpr (mt AddMonoidAlgebra.coeff_eq_zero.mp hp)
  have hq_ne : q.coeff.support.Nonempty :=
    Finsupp.support_nonempty_iff.mpr (mt AddMonoidAlgebra.coeff_eq_zero.mp hq)
  obtain ⟨mp, hmp, hmp_max⟩ := Finset.exists_max_image p.coeff.support (lexKey φ) hp_ne
  obtain ⟨mq, hmq, hmq_max⟩ := Finset.exists_max_image q.coeff.support (lexKey φ) hq_ne
  obtain ⟨np, hnp, hnp_min⟩ := Finset.exists_min_image p.coeff.support (lexKey φ) hp_ne
  obtain ⟨nq, hnq, hnq_min⟩ := Finset.exists_min_image q.coeff.support (lexKey φ) hq_ne
  have hcoeff_max : (p * q).coeff (mp + mq) = p.coeff mp * q.coeff mq := by
    rw [AddMonoidAlgebra.coeff_mul, Finsupp.sum, Finset.sum_eq_single mp]
    · rw [Finsupp.sum, Finset.sum_eq_single mq]
      · simp
      · intro v hv hne
        have hlt : lexKey φ v < lexKey φ mq := lt_of_le_of_ne (hmq_max v hv)
          (fun h ↦ hne (lexKey_injective φ h))
        have hne_add : mp + v ≠ mp + mq := by
          intro heq
          have hkeq := congrArg (lexKey φ) heq
          rw [lexKey_add, lexKey_add] at hkeq
          exact hlt.ne (add_left_cancel hkeq)
        simp [hne_add]
      · intro h; exact absurd hmq h
    · intro u hu hne
      rw [Finsupp.sum]
      refine Finset.sum_eq_zero fun v hv ↦ ?_
      have hlt : lexKey φ u < lexKey φ mp := lt_of_le_of_ne (hmp_max u hu)
        (fun h ↦ hne (lexKey_injective φ h))
      have hle : lexKey φ v ≤ lexKey φ mq := hmq_max v hv
      have hne_add : u + v ≠ mp + mq := fun heq ↦
        (lexKey_add_lt_add_of_lt_of_le φ hlt hle).ne (congrArg (lexKey φ) heq)
      simp [hne_add]
    · intro h; exact absurd hmp h
  have hcoeff_min : (p * q).coeff (np + nq) = p.coeff np * q.coeff nq := by
    rw [AddMonoidAlgebra.coeff_mul, Finsupp.sum, Finset.sum_eq_single np]
    · rw [Finsupp.sum, Finset.sum_eq_single nq]
      · simp
      · intro v hv hne
        have hlt : lexKey φ nq < lexKey φ v := lt_of_le_of_ne (hnq_min v hv)
          (fun h ↦ hne (lexKey_injective φ h.symm))
        have hne_add : np + v ≠ np + nq := by
          intro heq
          have hkeq := congrArg (lexKey φ) heq
          rw [lexKey_add, lexKey_add] at hkeq
          exact hlt.ne' (add_left_cancel hkeq)
        simp [hne_add]
      · intro h; exact absurd hnq h
    · intro u hu hne
      rw [Finsupp.sum]
      refine Finset.sum_eq_zero fun v hv ↦ ?_
      have hlt : lexKey φ np < lexKey φ u := lt_of_le_of_ne (hnp_min u hu)
        (fun h ↦ hne (lexKey_injective φ h.symm))
      have hle : lexKey φ nq ≤ lexKey φ v := hnq_min v hv
      have hne_add : u + v ≠ np + nq := fun heq ↦
        (lexKey_add_lt_add_of_lt_of_le φ hlt hle).ne' (congrArg (lexKey φ) heq)
      simp [hne_add]
    · intro h; exact absurd hnp h
  refine ⟨mp, mq, np, nq, hmp, hmq, hnp, hnq, hmp_max, hmq_max, hnp_min, hnq_min, ?_, ?_⟩
  · rw [Finsupp.mem_support_iff, hcoeff_max]
    exact mul_ne_zero (Finsupp.mem_support_iff.mp hmp) (Finsupp.mem_support_iff.mp hmq)
  · rw [Finsupp.mem_support_iff, hcoeff_min]
    exact mul_ne_zero (Finsupp.mem_support_iff.mp hnp) (Finsupp.mem_support_iff.mp hnq)

/-- For any additive functional `φ : (Fin 2 → ℤ) →+ ℤ` and nonzero Laurent polynomials `p, q`,
the support of `p * q` contains `mp + mq` attaining the maxima of `φ` on `p` and `q`, and
`np + nq` attaining the minima of `φ` on `p` and `q`. -/
lemma mul_hom_extremes_mem_support (φ : (Fin 2 → ℤ) →+ ℤ)
    {p q : AddMonoidAlgebra ℂ (Fin 2 → ℤ)} (hp : p ≠ 0) (hq : q ≠ 0) :
    ∃ (mp mq np nq : Fin 2 → ℤ),
      mp ∈ p.coeff.support ∧ mq ∈ q.coeff.support ∧
      np ∈ p.coeff.support ∧ nq ∈ q.coeff.support ∧
      (∀ u ∈ p.coeff.support, φ u ≤ φ mp) ∧ (∀ v ∈ q.coeff.support, φ v ≤ φ mq) ∧
      (∀ u ∈ p.coeff.support, φ np ≤ φ u) ∧ (∀ v ∈ q.coeff.support, φ nq ≤ φ v) ∧
      mp + mq ∈ (p * q).coeff.support ∧ np + nq ∈ (p * q).coeff.support := by
  obtain ⟨mp, mq, np, nq, hmp, hmq, hnp, hnq, hmpM, hmqM, hnpm, hnqm, hM, hm⟩ :=
    mul_lexKey_extremes_mem_support φ hp hq
  have hfst : ∀ {a b : Fin 2 → ℤ}, lexKey φ a ≤ lexKey φ b → φ a ≤ φ b := by
    intro a b h
    rcases Prod.Lex.le_iff.mp h with hlt | ⟨heq, _⟩
    · exact le_of_lt hlt
    · exact le_of_eq heq
  exact ⟨mp, mq, np, nq, hmp, hmq, hnp, hnq,
    fun u hu ↦ hfst (hmpM u hu), fun v hv ↦ hfst (hmqM v hv),
    fun u hu ↦ hfst (hnpm u hu), fun v hv ↦ hfst (hnqm v hv), hM, hm⟩

/-- Helper: if `g` is a multiple of `f = ∑ m : L, single m (c m)` with
`g.coeff.support ⊆ f.coeff.support` and `hc_vert`, then `g = a • f` for some `a : ℂ`. -/
lemma eq_smul_of_dvd_of_support_subset {S L : Finset (Fin 2 → ℤ)}
    (D : PlanarLatticePolygon S L) {c : L → ℂ} (hc_vert : ∀ i : Fin D.r, c ⟨D.z i, D.hz_mem i⟩ ≠ 0)
    {g : AddMonoidAlgebra ℂ (Fin 2 → ℤ)}
    (hdvd : (∑ m : L, AddMonoidAlgebra.single m.val (c m)) ∣ g)
    (hsupp : g.coeff.support ⊆ (∑ m : L, AddMonoidAlgebra.single m.val (c m)).coeff.support) :
    ∃ a : ℂ, g = a • (∑ m : L, AddMonoidAlgebra.single m.val (c m)) := by
  let f : AddMonoidAlgebra ℂ (Fin 2 → ℤ) := ∑ m : L, AddMonoidAlgebra.single m.val (c m)
  obtain ⟨q, hq⟩ := hdvd
  by_cases hq0 : q = 0
  · exact ⟨0, by rw [hq, hq0, mul_zero, zero_smul]⟩
  · have hf0 : f ≠ 0 := by
      intro h0
      have hi0 : Fin D.r := ⟨0, by have := D.hr; omega⟩
      have hcoeff := congrArg (fun p : AddMonoidAlgebra ℂ (Fin 2 → ℤ) ↦ p.coeff (D.z hi0)) h0
      rw [AddMonoidAlgebra.coeff_sum, finsupp_finset_sum_apply, AddMonoidAlgebra.coeff_zero,
        zero_apply] at hcoeff
      have hsum : (∑ m : L, (AddMonoidAlgebra.single m.val (c m)).coeff (D.z hi0)) =
          c ⟨D.z hi0, D.hz_mem hi0⟩ := by
        rw [Finset.sum_eq_single ⟨D.z hi0, D.hz_mem hi0⟩]
        · simp [AddMonoidAlgebra.coeff_single]
        · intro m _ hm
          simp [AddMonoidAlgebra.coeff_single,
            show m.val ≠ D.z hi0 from fun h ↦ hm (Subtype.ext h)]
        · intro h; exact absurd (Finset.mem_univ _) h
      exact hc_vert hi0 (hsum.symm.trans hcoeff)
    obtain ⟨mf, mq, nf, nq, _, hmq, _, hnq, hmf_max, hmq_max, hnf_min, hnq_min, hmax_mem,
      hmin_mem⟩ := mul_lexKey_extremes_mem_support 0 hf0 hq0
    rw [← hq] at hmax_mem hmin_mem
    have hmq_le : lexKey 0 mq ≤ 0 := lexKey_le_zero_of_add_le 0 (hmf_max _ (hsupp hmax_mem))
    have hnq_ge : 0 ≤ lexKey 0 nq := lexKey_zero_le_of_le_add 0 (hnf_min _ (hsupp hmin_mem))
    have hq_supp : ∀ v ∈ q.coeff.support, v = 0 := fun v hv ↦ by
      have hle : lexKey 0 v ≤ 0 := (hmq_max v hv).trans hmq_le
      have hge : 0 ≤ lexKey 0 v := hnq_ge.trans (hnq_min v hv)
      have h0 : lexKey 0 v = lexKey 0 0 := (le_antisymm hle hge).trans (by rfl)
      exact lexKey_injective 0 h0
    refine ⟨q.coeff 0, ?_⟩
    have hq_eq : q = q.coeff 0 • (1 : AddMonoidAlgebra ℂ (Fin 2 → ℤ)) := by
      apply AddMonoidAlgebra.coeff_injective
      ext v
      rw [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, AddMonoidAlgebra.one_def,
        AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
      by_cases hv : v = 0
      · subst hv; simp
      · simp only [hv, ↓reduceIte, mul_zero]
        by_contra hne
        exact hv (hq_supp v (Finsupp.mem_support_iff.mpr hne))
    conv_lhs => rw [hq, hq_eq, mul_smul_comm, mul_one]

/-- Helper: no non-constant `g` supported on a single line `ℤ • u` (`u ≠ 0`) is divisible by `f`. -/
lemma not_dvd_of_support_on_line {S L : Finset (Fin 2 → ℤ)}
    (D : PlanarLatticePolygon S L) {c : L → ℂ} (hc_vert : ∀ i : Fin D.r, c ⟨D.z i, D.hz_mem i⟩ ≠ 0)
    {u : Fin 2 → ℤ} (hu : u ≠ 0) {g : AddMonoidAlgebra ℂ (Fin 2 → ℤ)} (hg : g ≠ 0)
    (hline : ∀ m ∈ g.coeff.support, planarDot m (planarPerp u) = 0) :
    ¬ ((∑ m : L, AddMonoidAlgebra.single m.val (c m)) ∣ g) := by
  let f : AddMonoidAlgebra ℂ (Fin 2 → ℤ) := ∑ m : L, AddMonoidAlgebra.single m.val (c m)
  rintro ⟨q, hq⟩
  have hq0 : q ≠ 0 := by intro h0; rw [h0, mul_zero] at hq; exact hg hq
  have hf_coeff (k : Fin D.r) : f.coeff (D.z k) = c ⟨D.z k, D.hz_mem k⟩ := by
    rw [AddMonoidAlgebra.coeff_sum, finsupp_finset_sum_apply]
    rw [Finset.sum_eq_single ⟨D.z k, D.hz_mem k⟩]
    · simp [AddMonoidAlgebra.coeff_single]
    · intro m _ hm
      simp [AddMonoidAlgebra.coeff_single,
        show m.val ≠ D.z k from fun h ↦ hm (Subtype.ext h)]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hvert_supp (k : Fin D.r) : D.z k ∈ f.coeff.support := by
    rw [Finsupp.mem_support_iff, hf_coeff k]; exact hc_vert k
  have hf0 : f ≠ 0 := by
    intro h0
    have hi0 : Fin D.r := ⟨0, by have := D.hr; omega⟩
    exact (Finsupp.mem_support_iff.mp (hvert_supp hi0)) (by simp [h0])
  let φ : (Fin 2 → ℤ) →+ ℤ :=
    { toFun := fun m ↦ planarDot m (planarPerp u)
      map_zero' := planarDot_zero_left _
      map_add' := fun a b ↦ planarDot_add_left a b _ }
  obtain ⟨mf, mq, nf, nq, _, hmq, _, hnq, hmf_max, hmq_max, hnf_min, hnq_min, hmax_mem,
    hmin_mem⟩ := mul_lexKey_extremes_mem_support φ hf0 hq0
  rw [← hq] at hmax_mem hmin_mem
  have hφ_max : φ mf + φ mq = 0 := by
    have := hline _ hmax_mem; rwa [← map_add]
  have hφ_min : φ nf + φ nq = 0 := by
    have := hline _ hmin_mem; rwa [← map_add]
  have hfst_le {a b : Fin 2 → ℤ} (h : lexKey φ a ≤ lexKey φ b) : φ a ≤ φ b := by
    rcases Prod.Lex.le_iff.mp h with hlt | ⟨heq, _⟩
    · exact le_of_lt hlt
    · exact le_of_eq heq
  have hle_q : φ nq ≤ φ mq := hfst_le (hmq_max nq hnq)
  have hmf_le_nf : φ mf ≤ φ nf := by linarith
  have hφ_vert (k : Fin D.r) : φ (D.z k) = φ mf := by
    have h1 : φ (D.z k) ≤ φ mf := hfst_le (hmf_max _ (hvert_supp k))
    have h2 : φ nf ≤ φ (D.z k) := hfst_le (hnf_min _ (hvert_supp k))
    omega
  have hφ_w (k : Fin D.r) : φ (D.w k) = 0 := by
    have hsub : φ (D.z (finRotate D.r k) - D.z k) = 0 := by
      rw [map_sub, hφ_vert, hφ_vert, sub_self]
    rw [D.hzw k, map_zsmul, zsmul_eq_mul] at hsub
    exact (mul_eq_zero.mp hsub).resolve_left (Int.natCast_ne_zero.mpr (D.hℓ_pos k).ne')
  let i₀ : Fin D.r := ⟨0, by have := D.hr; omega⟩
  let i₁ : Fin D.r := (finRotate D.r).symm i₀
  have hdet : 0 < finTwoDet (D.n i₁) (D.n i₀) := D.h_det_pos i₀
  have hdet_w : 0 < finTwoDet (D.w i₁) (D.w i₀) := by
    rw [D.hn_def i₁, D.hn_def i₀, finTwoDet_apply, planarPerp_zero_coord, planarPerp_one_coord,
      planarPerp_zero_coord, planarPerp_one_coord] at hdet
    rw [finTwoDet_apply]; linarith
  have hw0 : D.w i₀ 0 * (-u 1) + D.w i₀ 1 * u 0 = 0 := by
    simpa [φ, planarDot_def, planarPerp_zero_coord, planarPerp_one_coord] using hφ_w i₀
  have hw1 : D.w i₁ 0 * (-u 1) + D.w i₁ 1 * u 0 = 0 := by
    simpa [φ, planarDot_def, planarPerp_zero_coord, planarPerp_one_coord] using hφ_w i₁
  have hu0 : finTwoDet (D.w i₁) (D.w i₀) * u 0 = 0 := by
    rw [finTwoDet_apply]; linear_combination D.w i₁ 0 * hw0 - D.w i₀ 0 * hw1
  have hu1 : finTwoDet (D.w i₁) (D.w i₀) * u 1 = 0 := by
    rw [finTwoDet_apply]; linear_combination D.w i₁ 1 * hw0 - D.w i₀ 1 * hw1
  have h0 : u 0 = 0 := (mul_eq_zero.mp hu0).resolve_left hdet_w.ne'
  have h1 : u 1 = 0 := (mul_eq_zero.mp hu1).resolve_left hdet_w.ne'
  exact hu (by ext j; fin_cases j <;> assumption)

/-! ### 2. Smooth-Point DVR Construction of Places -/

/-- A smooth `ℂ`-point `(a, b)` of an integral Noetherian `ℂ`-algebra `R` with fraction field `F`
produces a unique `Place ℂ F` whose valuation ring is the localization `R_{(x-a, y-b)}` and for
which `x - a` has order `1`. -/
lemma smooth_point_place {F : Type*} [Field F] [Algebra ℂ F]
    (hF : IsFunctionField ℂ F)
    {R : Type*} [CommRing R] [Algebra ℂ R] [IsNoetherianRing R]
    (ι : R →ₐ[ℂ] F) (hι_inj : Function.Injective ι)
    (hι_frac : ∀ z : F, ∃ r s : R, s ≠ 0 ∧ z = ι r / ι s)
    (ev : R →ₐ[ℂ] ℂ) {x y : R} {a b : ℂ}
    (hx_ev : ev x = a) (hx_ne : ι x ≠ algebraMap ℂ F a)
    (hgen : ∀ r : R, ∃ s u v : R, ev s ≠ 0 ∧
      s * (r - algebraMap ℂ R (ev r)) =
        (x - algebraMap ℂ R a) * u + (y - algebraMap ℂ R b) * v)
    (hrel : ∃ u v : R, ev v ≠ 0 ∧
      (x - algebraMap ℂ R a) * u + (y - algebraMap ℂ R b) * v = 0) :
    ∃ P : Place ℂ F,
      (∀ r : R, ι r ∈ P.integers) ∧
      (∀ r : R, P.valuation (ι r - algebraMap ℂ F (ev r)) < 1) ∧
      P.ord (ι x - algebraMap ℂ F a) = 1 ∧
      ∀ Q : Place ℂ F, (∀ r : R, ι r ∈ Q.integers) →
        (∀ r : R, ev r ≠ 0 → Q.valuation (ι r) = 1) → Q = P := by
  let m : Ideal R := RingHom.ker ev.toRingHom
  have hm_surj : Function.Surjective ev.toRingHom := fun z ↦ ⟨algebraMap ℂ R z, ev.commutes z⟩
  have hm_max : m.IsMaximal := RingHom.ker_isMaximal_of_surjective ev.toRingHom hm_surj
  have _ : m.IsPrime := hm_max.isPrime
  have hmem_m (r : R) : r ∈ m ↔ ev r = 0 := Iff.rfl
  have hunit : ∀ s : m.primeCompl, IsUnit (ι.toRingHom s.val) := fun s ↦ by
    have hs0 : (s : R) ≠ 0 := by
      intro h0; exact s.property (by rw [h0]; exact Ideal.zero_mem m)
    exact isUnit_iff_ne_zero.mpr fun h ↦ hs0 (hι_inj (h.trans (map_zero ι).symm))
  let locToF : Localization.AtPrime m →+* F :=
    IsLocalization.lift (M := m.primeCompl) (g := ι.toRingHom) hunit
  have hloc_mk (r : R) (s : m.primeCompl) : locToF (Localization.mk r s) * ι s.val = ι r := by
    change locToF (Localization.mk r s) * ι.toRingHom s.val = ι.toRingHom r
    rw [Localization.mk_eq_mk', ← IsLocalization.lift_eq (S := Localization.AtPrime m)
      (M := m.primeCompl) (g := ι.toRingHom) (hg := hunit) s.val, ← map_mul,
      IsLocalization.mk'_spec, IsLocalization.lift_eq]
  have hloc_inj : Function.Injective locToF := by
    intro a₁ a₂ h
    induction a₁, a₂ using Localization.induction_on₂ with
    | H p q =>
      change locToF (Localization.mk p.1 p.2) = locToF (Localization.mk q.1 q.2) at h
      have h1 : ι p.1 * ι q.2 = ι q.1 * ι p.2 := by
        have hmul : locToF (Localization.mk p.1 p.2) * ι p.2 * ι q.2 =
            locToF (Localization.mk q.1 q.2) * ι p.2 * ι q.2 := by rw [h]
        have hp' : locToF (Localization.mk p.1 p.2) * ι p.2 = ι p.1 := hloc_mk p.1 p.2
        have hq' : locToF (Localization.mk q.1 q.2) * ι q.2 = ι q.1 := hloc_mk q.1 q.2
        linear_combination hmul - ι q.2 * hp' + ι p.2 * hq'
      have heq : p.1 * q.2 = q.1 * p.2 := hι_inj (by simpa [map_mul] using h1)
      rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists]
      exact ⟨1, by simpa [mul_comm] using heq⟩
  let A : Subring F := locToF.range
  let eLoc : Localization.AtPrime m ≃+* A := RingEquiv.ofBijective
    (locToF.rangeRestrict) ⟨fun _ _ h ↦ hloc_inj (congrArg Subtype.val h),
      locToF.rangeRestrict_surjective⟩
  have hA_mem (z : F) : z ∈ A ↔ ∃ r s : R, ev s ≠ 0 ∧ z = ι r / ι s := by
    constructor
    · rintro ⟨w, rfl⟩
      induction w using Localization.induction_on with
      | H p =>
        refine ⟨p.1, p.2.val, p.2.property, ?_⟩
        have hs0 : ι p.2.val ≠ 0 := fun h ↦ p.2.property (by
          have : p.2.val = 0 := hι_inj (h.trans (map_zero ι).symm)
          rw [this]; exact Ideal.zero_mem m)
        exact eq_div_of_mul_eq hs0 (hloc_mk p.1 p.2)
    · rintro ⟨r, s, hs, rfl⟩
      refine ⟨Localization.mk r ⟨s, hs⟩, ?_⟩
      have hs0 : ι s ≠ 0 := fun h ↦ hs (by
        have : s = 0 := hι_inj (h.trans (map_zero ι).symm); rw [this, map_zero])
      exact eq_div_of_mul_eq hs0 (hloc_mk r ⟨s, hs⟩)
  have _ : IsNoetherianRing (Localization.AtPrime m) :=
    IsLocalization.isNoetherianRing m.primeCompl _ inferInstance
  have _ : IsNoetherianRing A := isNoetherianRing_of_ringEquiv _ eLoc
  have _ : IsLocalRing A := eLoc.isLocalRing
  let πA : A := ⟨ι x - algebraMap ℂ F a, (hA_mem _).mpr ⟨x - algebraMap ℂ R a, 1, by simp, by
    simp [map_sub, ι.commutes]⟩⟩
  have hπA_ne : πA ≠ 0 := fun h ↦ hx_ne (sub_eq_zero.mp (congrArg Subtype.val h))
  have hA_unit (z : A) : IsUnit z ↔ ∃ r s : R, ev r ≠ 0 ∧ ev s ≠ 0 ∧ (z : F) = ι r / ι s := by
    constructor
    · rintro ⟨u, hu⟩
      obtain ⟨r₁, s₁, hs₁, h1⟩ := (hA_mem z.val).mp z.property
      let uinv : A := ↑(u⁻¹)
      obtain ⟨r₂, s₂, hs₂, h2⟩ := (hA_mem uinv.val).mp uinv.property
      have hmul : (z : F) * uinv.val = 1 := by
        have := congrArg (fun t : A ↦ (t : F)) u.mul_inv
        simpa [hu, uinv] using this
      have hs₁0 : ι s₁ ≠ 0 := fun h ↦ hs₁ (by
        have : s₁ = 0 := hι_inj (h.trans (map_zero ι).symm); rw [this, map_zero])
      have hs₂0 : ι s₂ ≠ 0 := fun h ↦ hs₂ (by
        have : s₂ = 0 := hι_inj (h.trans (map_zero ι).symm); rw [this, map_zero])
      have hprod : r₁ * r₂ = s₁ * s₂ := hι_inj (by
        rw [map_mul, map_mul]
        rw [h1, h2, div_mul_div_comm, div_eq_one_iff_eq (mul_ne_zero hs₁0 hs₂0)] at hmul
        exact hmul)
      have hr₁ : ev r₁ ≠ 0 := fun h0 ↦ by
        have := congrArg ev hprod; rw [map_mul, map_mul, h0, zero_mul] at this
        exact mul_ne_zero hs₁ hs₂ this.symm
      exact ⟨r₁, s₁, hr₁, hs₁, h1⟩
    · rintro ⟨r, s, hr, hs, hz⟩
      have hinv : (z : F)⁻¹ ∈ A := (hA_mem _).mpr ⟨s, r, hr, by rw [hz, inv_div]⟩
      have hz0 : (z : F) ≠ 0 := by
        rw [hz]; exact div_ne_zero (fun h ↦ hr (by
          have : r = 0 := hι_inj (h.trans (map_zero ι).symm); rw [this, map_zero]))
          (fun h ↦ hs (by
            have : s = 0 := hι_inj (h.trans (map_zero ι).symm); rw [this, map_zero]))
      exact isUnit_iff_exists_inv.mpr ⟨⟨(z : F)⁻¹, hinv⟩, Subtype.ext (mul_inv_cancel₀ hz0)⟩
  have hπA_nonunit : ¬ IsUnit πA := by
    rw [hA_unit]
    rintro ⟨r, s, hr, hs, heq⟩
    have hs0 : ι s ≠ 0 := fun h ↦ hs (by
      have : s = 0 := hι_inj (h.trans (map_zero ι).symm); rw [this, map_zero])
    have hmul : (x - algebraMap ℂ R a) * s = r := hι_inj (by
      rw [map_mul, map_sub, ι.commutes]
      exact (eq_div_iff hs0).mp heq)
    have := congrArg ev hmul
    simp only [map_mul, map_sub, hx_ev, ev.commutes, Algebra.algebraMap_self, RingHom.id_apply,
      sub_self, zero_mul] at this
    exact hr this.symm
  have hmax_eq : IsLocalRing.maximalIdeal A = Ideal.span {πA} := by
    apply le_antisymm
    · intro z hz
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at hz
      obtain ⟨r, s, hs, hzs⟩ := (hA_mem z.val).mp z.property
      have hr0 : ev r = 0 := by
        by_contra hr
        exact hz ((hA_unit z).mpr ⟨r, s, hr, hs, hzs⟩)
      obtain ⟨s', u₁, v₁, hs', h1⟩ := hgen r
      rw [hr0, map_zero, sub_zero] at h1
      obtain ⟨u₀, v₀, hv₀, h0⟩ := hrel
      have hdiv : s' * v₀ * r = (x - algebraMap ℂ R a) * (u₁ * v₀ - v₁ * u₀) := by
        linear_combination v₀ * h1 + v₁ * h0
      have hssv : ev (s * s' * v₀) ≠ 0 := by
        rw [map_mul, map_mul]; exact mul_ne_zero (mul_ne_zero hs hs') hv₀
      have hq_mem : ι (u₁ * v₀ - v₁ * u₀) / ι (s * s' * v₀) ∈ A :=
        (hA_mem _).mpr ⟨_, _, hssv, rfl⟩
      rw [Ideal.mem_span_singleton]
      refine ⟨⟨_, hq_mem⟩, Subtype.ext ?_⟩
      change (z : F) = (ι x - algebraMap ℂ F a) * (ι (u₁ * v₀ - v₁ * u₀) / ι (s * s' * v₀))
      have hssv0 : ι (s * s' * v₀) ≠ 0 := fun h ↦ hssv (by
        have : s * s' * v₀ = 0 := hι_inj (h.trans (map_zero ι).symm); rw [this, map_zero])
      have hs0 : ι s ≠ 0 := fun h ↦ hs (by
        have : s = 0 := hι_inj (h.trans (map_zero ι).symm); rw [this, map_zero])
      have hιdiv : ι s' * ι v₀ * ι r = (ι x - algebraMap ℂ F a) * ι (u₁ * v₀ - v₁ * u₀) := by
        have := congrArg ι hdiv; simpa [map_mul, map_sub, ι.commutes] using this
      rw [hzs, mul_div_assoc', eq_div_iff hssv0, div_mul_eq_mul_div, div_eq_iff hs0]
      rw [map_mul, map_mul]
      linear_combination ι s * hιdiv
    · rw [Ideal.span_singleton_le_iff_mem, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
      exact hπA_nonunit
  have hnotField : ¬ IsField A := by
    rw [IsLocalRing.isField_iff_maximalIdeal_eq, hmax_eq]
    intro h0
    have : πA = 0 := Ideal.mem_bot.mp (h0 ▸ Ideal.subset_span rfl)
    exact hπA_ne this
  have hprin : (IsLocalRing.maximalIdeal A).IsPrincipal := ⟨⟨πA, hmax_eq⟩⟩
  have hVR : ValuationRing A :=
    ((IsDiscreteValuationRing.TFAE A hnotField).out 5 2).mp hprin
  let V : ValuationSubring F :=
    { toSubring := A
      mem_or_inv_mem' := fun z ↦ by
        obtain ⟨r, s, hs0, rfl⟩ := hι_frac z
        have hrA : ι r ∈ A := (hA_mem _).mpr ⟨r, 1, by simp, by simp⟩
        have hsA : ι s ∈ A := (hA_mem _).mpr ⟨s, 1, by simp, by simp⟩
        have hιs0 : ι s ≠ 0 := fun h ↦ hs0 (hι_inj (h.trans (map_zero ι).symm))
        rcases ValuationRing.dvd_total (⟨ι s, hsA⟩ : A) ⟨ι r, hrA⟩ with ⟨q, hq⟩ | ⟨q, hq⟩
        · left
          have hqF : ι r = ι s * (q : F) := congrArg Subtype.val hq
          have : ι r / ι s = (q : F) := by rw [hqF, mul_div_cancel_left₀ _ hιs0]
          rw [this]; exact q.property
        · by_cases hr0 : r = 0
          · left; simp [hr0, A.zero_mem]
          · right
            have hιr0 : ι r ≠ 0 := fun h ↦ hr0 (hι_inj (h.trans (map_zero ι).symm))
            have hqF : ι s = ι r * (q : F) := congrArg Subtype.val hq
            have : (ι r / ι s)⁻¹ = (q : F) := by
              rw [inv_div, hqF, mul_div_cancel_left₀ _ hιr0]
            rw [this]; exact q.property }
  have hk : ∀ c : ℂ, algebraMap ℂ F c ∈ V := fun c ↦
    (hA_mem _).mpr ⟨algebraMap ℂ R c, 1, by simp, by simp [ι.commutes]⟩
  have hV_ne_top : V ≠ ⊤ := by
    intro htop
    have hinv_mem : (πA : F)⁻¹ ∈ A := by
      change (πA : F)⁻¹ ∈ V; rw [htop]; trivial
    have hπF0 : (πA : F) ≠ 0 := fun h ↦ hπA_ne (Subtype.ext h)
    exact hπA_nonunit (isUnit_iff_exists_inv.mpr ⟨⟨(πA : F)⁻¹, hinv_mem⟩,
      Subtype.ext (mul_inv_cancel₀ hπF0)⟩)
  let P : Place ℂ F := Place.ofValuationSubring hF hk hV_ne_top
  have hP_int : P.integers = V := Place.integers_ofValuationSubring hF hk hV_ne_top
  have hP_mem (z : F) : z ∈ P.integers ↔ z ∈ A := by rw [hP_int]; rfl
  refine ⟨P, fun r ↦ (hP_mem _).mpr ((hA_mem _).mpr ⟨r, 1, by simp, by simp⟩), ?_, ?_, ?_⟩
  · intro r
    let z : P.integers := ⟨ι r - algebraMap ℂ F (ev r),
      (hP_mem _).mpr ((hA_mem _).mpr ⟨r - algebraMap ℂ R (ev r), 1, by simp, by
        simp [map_sub, ι.commutes]⟩)⟩
    change P.valuation (z : F) < 1
    rw [← P.mem_maximalIdeal_iff_valuation_lt_one, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    intro hu
    have hzu : IsUnit (⟨(z : F), (hP_mem _).mp z.property⟩ : A) := by
      rcases isUnit_iff_exists_inv.mp hu with ⟨v, hv⟩
      exact isUnit_iff_exists_inv.mpr ⟨⟨v.val, (hP_mem _).mp v.property⟩,
        Subtype.ext (by simpa using congrArg Subtype.val hv)⟩
    obtain ⟨r', s', hr', hs', heq⟩ := (hA_unit _).mp hzu
    have hs'0 : ι s' ≠ 0 := fun h ↦ hs' (by
      have : s' = 0 := hι_inj (h.trans (map_zero ι).symm); rw [this, map_zero])
    have hmul : (r - algebraMap ℂ R (ev r)) * s' = r' := hι_inj (by
      rw [map_mul, map_sub, ι.commutes]; exact (eq_div_iff hs'0).mp heq)
    have := congrArg ev hmul
    simp only [map_mul, map_sub, ev.commutes, Algebra.algebraMap_self, RingHom.id_apply,
      sub_self, zero_mul] at this
    exact hr' this.symm
  · obtain ⟨t, ht⟩ := P.exists_isUniformizer
    have ht_ord : P.ord t = 1 := P.isUniformizer_iff_ord_eq_one.mp ht
    have ht0 : t ≠ 0 := by intro h0; rw [h0, P.ord_zero] at ht_ord; omega
    have ht_mem : t ∈ P.integers := P.mem_integers_iff_ord_nonneg.mpr (by omega)
    have ht_maxA : (⟨t, (hP_mem _).mp ht_mem⟩ : A) ∈ IsLocalRing.maximalIdeal A := by
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
      intro hu
      have huP : IsUnit (⟨t, ht_mem⟩ : P.integers) := by
        rcases isUnit_iff_exists_inv.mp hu with ⟨v, hv⟩
        exact isUnit_iff_exists_inv.mpr ⟨⟨v.val, (hP_mem _).mpr v.property⟩,
          Subtype.ext (by simpa using congrArg Subtype.val hv)⟩
      have h0 : P.ord t = 0 := (P.isUnit_iff_ord_eq_zero (x := ⟨t, ht_mem⟩) ht0).mp huP
      omega
    rw [hmax_eq, Ideal.mem_span_singleton] at ht_maxA
    obtain ⟨q, hq⟩ := ht_maxA
    have hqF : t = (ι x - algebraMap ℂ F a) * (q : F) := congrArg Subtype.val hq
    have hπ0 : ι x - algebraMap ℂ F a ≠ 0 := sub_ne_zero.mpr hx_ne
    have hq0 : (q : F) ≠ 0 := fun h ↦ ht0 (by rw [hqF, h, mul_zero])
    have hq_nn : 0 ≤ P.ord (q : F) := P.mem_integers_iff_ord_nonneg.mp ((hP_mem _).mpr q.property)
    have hπ_pos : 0 < P.ord (ι x - algebraMap ℂ F a) := by
      rw [← P.valuation_lt_one_iff_ord_pos hπ0]
      have hπ_mem : ι x - algebraMap ℂ F a ∈ P.integers := (hP_mem _).mpr πA.property
      rw [← P.mem_maximalIdeal_iff_valuation_lt_one (f := ⟨_, hπ_mem⟩),
        IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
      intro hu
      rcases isUnit_iff_exists_inv.mp hu with ⟨v, hv⟩
      exact hπA_nonunit (isUnit_iff_exists_inv.mpr ⟨⟨v.val, (hP_mem _).mp v.property⟩,
        Subtype.ext (by simpa using congrArg Subtype.val hv)⟩)
    rw [hqF, P.ord_mul hπ0 hq0] at ht_ord
    omega
  · intro Q hQ_int hQ_unit
    symm
    refine Place.eq_of_integers_le fun z hz ↦ ?_
    obtain ⟨r, s, hs, rfl⟩ := (hA_mem z).mp ((hP_mem z).mp hz)
    rw [Q.mem_integers_iff, map_div₀, hQ_unit s hs, div_one]
    exact Q.mem_integers_iff.mp (hQ_int r)

/-! ### 3. Kähler Differential Helpers, Separability, and Edge Polynomials -/

/-- Logarithmic Kähler differential of an integer power `u ^ k` for `u ≠ 0` in a field `F`. -/
lemma kaehler_D_zpow {F : Type*} [Field F] [Algebra ℂ F] {u : F} (hu : u ≠ 0) (k : ℤ) :
    KaehlerDifferential.D ℂ F (u ^ k) =
      ((k : ℂ) • (u ^ (k - 1))) • KaehlerDifferential.D ℂ F u := by
  have hpow (n : ℕ) :
      KaehlerDifferential.D ℂ F (u ^ n) =
        ((n : ℂ) • u ^ (n - 1)) • KaehlerDifferential.D ℂ F u := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, Derivation.leibniz, ih, smul_smul, ← add_smul]
      congr 1
      cases n with
      | zero => simp
      | succ m =>
        simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, Algebra.smul_def, map_add,
          map_one, pow_succ]
        ring
  cases k with
  | ofNat n =>
    cases n with
    | zero => simp
    | succ m =>
      change KaehlerDifferential.D ℂ F (u ^ ((m + 1 : ℕ) : ℤ)) =
        (((m + 1 : ℕ) : ℂ) • u ^ (((m + 1 : ℕ) : ℤ) - 1)) • KaehlerDifferential.D ℂ F u
      rw [zpow_natCast, hpow (m + 1)]
      congr 2
      have hexp : ((m + 1 : ℕ) : ℤ) - 1 = ((m + 1 - 1 : ℕ) : ℤ) := by omega
      rw [hexp, zpow_natCast]
  | negSucc n =>
    have hm : u ^ (n + 1) * u ^ (Int.negSucc n) = 1 := by
      rw [Int.negSucc_eq, zpow_neg, ← Nat.cast_succ, zpow_natCast,
        mul_inv_cancel₀ (pow_ne_zero _ hu)]
    have hD := congrArg (KaehlerDifferential.D ℂ F) hm
    rw [Derivation.leibniz, Derivation.map_one_eq_zero, hpow (n + 1), smul_smul] at hD
    have h1 : u ^ (n + 1) • KaehlerDifferential.D ℂ F (u ^ Int.negSucc n) =
        -(u ^ Int.negSucc n * ((↑(n + 1) : ℂ) • u ^ n)) • KaehlerDifferential.D ℂ F u := by
      rw [neg_smul]
      exact eq_neg_of_add_eq_zero_left (by simpa [add_comm] using hD)
    have h2 := congrArg ((u ^ (n + 1))⁻¹ • ·) h1
    rw [smul_smul, inv_mul_cancel₀ (pow_ne_zero _ hu), one_smul, smul_smul] at h2
    rw [h2]
    congr 1
    rw [Int.negSucc_eq, Algebra.smul_def, Algebra.smul_def]
    have hmul : (u ^ (n + 1))⁻¹ * u ^ (-(↑n + 1 : ℤ)) * u ^ n =
        u ^ (-(↑n + 1 : ℤ) - 1) := by
      rw [← zpow_natCast u (n + 1), ← zpow_neg, ← zpow_natCast u n,
        ← zpow_add₀ hu, ← zpow_add₀ hu]
      congr 1; push_cast; ring
    simp only [Int.cast_neg, Int.cast_add, Int.cast_natCast, Int.cast_one, Nat.cast_add,
      Nat.cast_one, map_neg, map_add, map_one]
    linear_combination -((algebraMap ℂ F ↑n + 1) * hmul)

/-- Over `ℂ`, every function-field extension `ℂ⟮t⟯ ⊆ F` (for `t` transcendental) is separable. -/
lemma isSeparable_adjoin_complex {F : Type*} [Field F] [Algebra ℂ F]
    (hF : IsFunctionField ℂ F) {t : F} (ht : Transcendental ℂ t) :
    Algebra.IsSeparable (IntermediateField.adjoin ℂ ({t} : Set F)) F := by
  have _ : FiniteDimensional (IntermediateField.adjoin ℂ ({t} : Set F)) F :=
    hF.finiteDimensional_adjoin ht
  have _ : CharZero (IntermediateField.adjoin ℂ ({t} : Set F)) :=
    charZero_of_injective_algebraMap
      (algebraMap ℂ (IntermediateField.adjoin ℂ ({t} : Set F))).injective
  exact Algebra.IsAlgebraic.isSeparable_of_perfectField

/-- Over `ℂ`, every place residue field of a function field is separable over `ℂ`. -/
lemma isSeparable_residueField_complex {F : Type*} [Field F] [Algebra ℂ F]
    (hF : IsFunctionField ℂ F) (P : Place ℂ F) : Algebra.IsSeparable ℂ P.ResidueField := by
  have _ : FiniteDimensional ℂ P.ResidueField := P.finiteDimensional_residueField hF
  exact Algebra.IsAlgebraic.isSeparable_of_perfectField

/-- Any element `t ∈ F` having order `1` at a place `P : Place ℂ F` is transcendental over `ℂ`. -/
lemma transcendental_of_ord_eq_one {F : Type*} [Field F] [Algebra ℂ F]
    {P : Place ℂ F} {t : F} (htP : P.ord t = 1) : Transcendental ℂ t := by
  intro halg
  have hint : IsIntegral ℂ t := halg.isIntegral
  have hdeg : (minpoly ℂ t).degree = 1 :=
    IsAlgClosed.degree_eq_one_of_irreducible ℂ (minpoly.irreducible hint)
  have hndeg : (minpoly ℂ t).natDegree = 1 := Polynomial.natDegree_eq_of_degree_eq_some hdeg
  have hmon : (minpoly ℂ t).Monic := minpoly.monic hint
  have hcoeff := Polynomial.eq_X_add_C_of_degree_le_one (le_of_eq hdeg)
  have hlead : (minpoly ℂ t).coeff 1 = 1 := by
    rw [← hndeg]; exact hmon.leadingCoeff
  rw [hlead, Polynomial.C_1, one_mul] at hcoeff
  have hroot : Polynomial.aeval t (minpoly ℂ t) = 0 := minpoly.aeval ℂ t
  rw [hcoeff, map_add, Polynomial.aeval_X, Polynomial.aeval_C] at hroot
  have ht_eq : t = algebraMap ℂ F (-((minpoly ℂ t).coeff 0)) := by
    rw [map_neg]; exact eq_neg_of_add_eq_zero_left hroot
  rw [ht_eq, P.ord_algebraMap] at htP
  omega

/-- If `planarDot · u` is bounded below by `c₀` on every vertex `D.z k` of a lattice polygon, it
is bounded below by `c₀` on every lattice point `m ∈ L` (convexity). -/
lemma min_dot_of_vertices_genus {S L : Finset (Fin 2 → ℤ)}
    (D : PlanarLatticePolygon S L) (u : Fin 2 → ℤ) (c₀ : ℤ)
    (hvert : ∀ k : Fin D.r, c₀ ≤ planarDot (D.z k) u) {m : Fin 2 → ℤ} (hm : m ∈ L) :
    c₀ ≤ planarDot m u := by
  have hm_hull : intCastVec m ∈ newtonPolygonHull S :=
    (D.h_mem_hull (intCastVec m)).mpr fun i ↦ by
      have hi : (D.hmin i : ℝ) ≤ (planarDot m (D.n i) : ℝ) := by
        exact_mod_cast D.h_le_dot i m hm
      simpa [planarDot_def, intCastVec_apply] using hi
  have hm_poly : (EuclideanSpace.equiv (Fin 2) ℝ).symm (intCastVec m) ∈
      convexHull ℝ (Set.range D.poly) := by
    change (EuclideanSpace.equiv (Fin 2) ℝ).symm (intCastVec m) ∈ D.poly.hull ℝ
    rw [D.hhull]
    exact ⟨intCastVec m, hm_hull, rfl⟩
  have hsub : convexHull ℝ (Set.range D.poly) ⊆
      {p : EuclideanSpace ℝ (Fin 2) | (c₀ : ℝ) ≤ p 0 * (u 0 : ℝ) + p 1 * (u 1 : ℝ)} := by
    refine convexHull_min ?_ ?_
    · rintro _ ⟨k, rfl⟩
      have hk : (c₀ : ℝ) ≤ (planarDot (D.z k) u : ℝ) := by exact_mod_cast hvert k
      simpa [D.hpoly k, planarDot_def, _root_.AlgebraicGeometry.intToEuclidean] using hk
    · intro x hx y hy a b ha hb hab
      simp only [Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx hy ⊢
      calc (c₀ : ℝ) = a * (c₀ : ℝ) + b * (c₀ : ℝ) := by linear_combination -(c₀ : ℝ) * hab
        _ ≤ a * (x.ofLp 0 * (u 0 : ℝ) + x.ofLp 1 * (u 1 : ℝ)) +
              b * (y.ofLp 0 * (u 0 : ℝ) + y.ofLp 1 * (u 1 : ℝ)) :=
            add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
        _ = (a * x.ofLp 0 + b * y.ofLp 0) * (u 0 : ℝ) +
              (a * x.ofLp 1 + b * y.ofLp 1) * (u 1 : ℝ) := by ring
  have hmR : (c₀ : ℝ) ≤ (planarDot m u : ℝ) := by
    simpa [planarDot_def, intCastVec_apply] using hsub hm_poly
  exact_mod_cast hmR

/-- The univariate edge polynomial `E_i(t) = ∑_{k=0}^{ℓ_i} c(z_i + k w_i) t^k` of edge `i`. -/
noncomputable def edgePoly {S L : Finset (Fin 2 → ℤ)} (D : PlanarLatticePolygon S L)
    (c : L → ℂ) (i : Fin D.r) : Polynomial ℂ :=
  ∑ k : Fin (D.ℓ i + 1),
    Polynomial.C (c ⟨D.z i +
        (k.val : ℤ) • D.w i, D.h_seg_mem i k.val (Nat.lt_succ_iff.mp k.isLt)⟩) *
      Polynomial.X ^ k.val

/-- `edgePoly D c i` evaluated at `0` equals the vertex coefficient `c (D.z i)`. -/
private lemma edgePoly_eval_zero {S L : Finset (Fin 2 → ℤ)} (D : PlanarLatticePolygon S L)
    (c : L → ℂ) (i : Fin D.r) :
    (edgePoly D c i).eval 0 = c ⟨D.z i, D.hz_mem i⟩ := by
  change Polynomial.evalRingHom 0 (edgePoly D c i) = _
  rw [edgePoly, map_sum]
  rw [Finset.sum_eq_single (⟨0, Nat.zero_lt_succ _⟩ : Fin (D.ℓ i + 1))]
  · simp [zero_smul]
  · intro k _ hk
    have hk0 : k.val ≠ 0 := fun h ↦ hk (Fin.ext h)
    simp [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, zero_pow hk0]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- `edgePoly D c i` has `natDegree = D.ℓ i` when the end-vertex coefficient is nonzero. -/
private lemma edgePoly_natDegree {S L : Finset (Fin 2 → ℤ)} (D : PlanarLatticePolygon S L)
    {c : L → ℂ} (i : Fin D.r)
    (hc_end : c ⟨D.z (finRotate D.r i), D.hz_mem (finRotate D.r i)⟩ ≠ 0) :
    (edgePoly D c i).natDegree = D.ℓ i := by
  have hle : (edgePoly D c i).natDegree ≤ D.ℓ i := by
    rw [edgePoly]
    refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun k _ ↦ ?_)
    refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    rw [Polynomial.natDegree_X_pow]
    exact Nat.lt_succ_iff.mp k.isLt
  have hcoeff : (edgePoly D c i).coeff (D.ℓ i) ≠ 0 := by
    change Polynomial.lcoeff ℂ (D.ℓ i) (edgePoly D c i) ≠ 0
    rw [edgePoly, map_sum]
    rw [Finset.sum_eq_single (⟨D.ℓ i, Nat.lt_succ_self _⟩ : Fin (D.ℓ i + 1))]
    · simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow, ↓reduceIte]
      have hz_eq : (⟨D.z i + (D.ℓ i : ℤ) • D.w i, D.h_seg_mem i (D.ℓ i) le_rfl⟩ : L) =
          ⟨D.z (finRotate D.r i), D.hz_mem (finRotate D.r i)⟩ := by
        apply Subtype.ext; dsimp only; rw [← D.hzw i]; abel
      rw [hz_eq]; exact hc_end
    · intro k _ hk
      have hkne : D.ℓ i ≠ k.val := fun h ↦ hk (Fin.ext h.symm)
      simp [Polynomial.lcoeff_apply, hkne]
    · intro h; exact absurd (Finset.mem_univ _) h
  exact le_antisymm hle (Polynomial.le_natDegree_of_ne_zero hcoeff)

/-- Setting `X 0 = 0, X 1 = Polynomial.X` in `rayChartPoly D c i` yields
`Polynomial.X ^ (rayChartShift D i) * edgePoly D c i`. -/
lemma aeval_zero_X_rayChartPoly {S L : Finset (Fin 2 → ℤ)} (D : PlanarLatticePolygon S L)
    (c : L → ℂ) (i : Fin D.r) :
    aeval ![(0 : Polynomial ℂ), Polynomial.X] (rayChartPoly D c i) =
      Polynomial.X ^ (rayChartShift D i) * edgePoly D c i := by
  rw [rayChartPoly_def, map_sum, edgePoly, Finset.mul_sum]
  let S_edge : Finset L := Finset.univ.filter fun m : L ↦ planarDot (m.val - D.z i) (D.n i) = 0
  have hsum_filter :
      ∑ m : L, aeval ![(0 : Polynomial ℂ), Polynomial.X]
          (C (c m) * X 0 ^ (planarDot (m.val - D.z i) (D.n i)).toNat *
            X 1 ^ (finTwoDet (m.val - D.z i) (D.rayBasisVec i) + (rayChartShift D i : ℤ)).toNat) =
      ∑ m ∈ S_edge,
        Polynomial.C (c m) *
          Polynomial.X ^ (finTwoDet (m.val - D.z i) (D.rayBasisVec i) +
            (rayChartShift D i : ℤ)).toNat := by
    rw [← Finset.sum_subset (Finset.subset_univ S_edge)]
    · refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hdot0 : planarDot (m.val - D.z i) (D.n i) = 0 := (Finset.mem_filter.mp hm).2
      simp [map_mul, map_pow, aeval_X, hdot0]
    · intro m _ hm
      have hdot_nn : 0 ≤ planarDot (m.val - D.z i) (D.n i) := by
        rw [planarDot_sub_left, ← D.hmin_def i]; linarith [D.h_le_dot i m.val m.property]
      have hdot_ne : planarDot (m.val - D.z i) (D.n i) ≠ 0 :=
        fun h0 ↦ hm (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩)
      have htn_ne : (planarDot (m.val - D.z i) (D.n i)).toNat ≠ 0 := by omega
      simp only [map_mul, map_pow, aeval_X, Matrix.cons_val_zero, zero_pow htn_ne, mul_zero,
        zero_mul]
  rw [hsum_filter]
  symm
  refine Finset.sum_nbij (fun k : Fin (D.ℓ i + 1) ↦
      (⟨D.z i + (k.val : ℤ) • D.w i, D.h_seg_mem i k.val (Nat.lt_succ_iff.mp k.isLt)⟩ : L))
    ?_ ?_ ?_ ?_
  · intro k _
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [add_sub_cancel_left, planarDot_smul_left, planarDot_comm, D.hn_def i,
      planarDot_planarPerp_self, mul_zero]
  · intro k₁ _ k₂ _ heq
    have h1 : (k₁.val : ℤ) • D.w i = (k₂.val : ℤ) • D.w i := by
      have := congrArg Subtype.val heq; dsimp only at this; exact add_left_cancel this
    have hdet := congrArg (fun v ↦ finTwoDet v (D.rayBasisVec i)) h1
    simp only [finTwoDet_smul_left, D.finTwoDet_w_rayBasisVec, mul_one] at hdet
    exact Fin.ext (by omega)
  · intro m hm
    have hdot0 : planarDot (m.val - D.z i) (D.n i) = 0 := (Finset.mem_filter.mp hm).2
    have hdot_eq : planarDot m.val (D.n i) = D.hmin i := by
      rw [planarDot_sub_left, ← D.hmin_def i] at hdot0; linarith
    obtain ⟨k, hk_le, hm_eq⟩ := (D.h_eq_dot i m.val m.property).mp hdot_eq
    exact ⟨⟨k, Nat.lt_succ_iff.mpr hk_le⟩, Finset.mem_univ _, Subtype.ext hm_eq.symm⟩
  · intro k _
    have hdet : finTwoDet ((D.z i + (k.val : ℤ) • D.w i) - D.z i) (D.rayBasisVec i) =
        (k.val : ℤ) := by
      rw [add_sub_cancel_left, finTwoDet_smul_left, D.finTwoDet_w_rayBasisVec, mul_one]
    rw [hdet]
    have htn : ((k.val : ℤ) + (rayChartShift D i : ℤ)).toNat = k.val + rayChartShift D i := by omega
    rw [htn, pow_add]
    ring

/-- Evaluation of `pderiv 1 P` along `(0, Polynomial.X)` equals the univariate derivative of
`aeval ![0, Polynomial.X] P`. -/
private lemma aeval_zero_X_pderiv_one (P : MvPolynomial (Fin 2) ℂ) :
    aeval ![(0 : Polynomial ℂ), Polynomial.X] (pderiv 1 P) =
      (aeval ![(0 : Polynomial ℂ), Polynomial.X] P).derivative := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p j hp =>
    fin_cases j
    · simp [Derivation.leibniz, pderiv_X, aeval_X]
    · simp only [Fin.mk_one, Derivation.leibniz, pderiv_X, Pi.single_eq_same, mul_one, smul_eq_mul,
        map_add, map_mul, aeval_X, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Polynomial.derivative_mul, Polynomial.derivative_X, hp]
      ring

/-- Under edge nondegeneracy `h_edge_nd` and nonvanishing vertex coefficients `hc_vert`, the
edge polynomial `edgePoly D c i` has exactly `D.ℓ i` distinct nonzero simple roots, and at each
root `b`, `(∂₁ P_i)(0, b) ≠ 0`. -/
lemma edgePoly_roots_card_and_pderiv_ne {S L : Finset (Fin 2 → ℤ)}
    (D : PlanarLatticePolygon S L) {c : L → ℂ} (i : Fin D.r)
    (hc_vert : ∀ j : Fin D.r, c ⟨D.z j, D.hz_mem j⟩ ≠ 0)
    (h_edge_nd : ∀ b : ℂ, b ≠ 0 → aeval ![0, b] (rayChartPoly D c i) = 0 →
      aeval ![0, b] (pderiv 1 (rayChartPoly D c i)) ≠ 0) :
    (edgePoly D c i).roots.toFinset.card = D.ℓ i ∧
    ∀ b ∈ (edgePoly D c i).roots.toFinset,
      b ≠ 0 ∧ aeval ![0, b] (rayChartPoly D c i) = 0 ∧
      aeval ![0, b] (pderiv 1 (rayChartPoly D c i)) ≠ 0 := by
  have hE_ne : edgePoly D c i ≠ 0 := by
    intro h0
    have := edgePoly_eval_zero D c i
    rw [h0, Polynomial.eval_zero] at this
    exact hc_vert i this.symm
  have hdeg : (edgePoly D c i).natDegree = D.ℓ i :=
    edgePoly_natDegree D i (hc_vert (finRotate D.r i))
  have hev_P (b : ℂ) :
      aeval ![0, b] (rayChartPoly D c i) = b ^ rayChartShift D i * (edgePoly D c i).eval b := by
    have hcomp : (Polynomial.aeval b).comp (aeval ![(0 : Polynomial ℂ), Polynomial.X]) =
        (aeval ![0, b] : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] ℂ) := by
      apply MvPolynomial.algHom_ext; intro j; fin_cases j <;> simp
    have := congrArg (Polynomial.eval b) (aeval_zero_X_rayChartPoly D c i)
    have hlhs : Polynomial.eval b (aeval ![(0 : Polynomial ℂ), Polynomial.X] (rayChartPoly D c i)) =
        aeval ![0, b] (rayChartPoly D c i) := by
      simpa [Polynomial.coe_aeval_eq_eval] using
        AlgHom.congr_fun hcomp (rayChartPoly D c i)
    rw [hlhs, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X] at this
    exact this
  have hev_pd (b : ℂ) :
      aeval ![0, b] (pderiv 1 (rayChartPoly D c i)) =
        (Polynomial.X ^ rayChartShift D i * edgePoly D c i).derivative.eval b := by
    have hcomp : (Polynomial.aeval b).comp (aeval ![(0 : Polynomial ℂ), Polynomial.X]) =
        (aeval ![0, b] : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] ℂ) := by
      apply MvPolynomial.algHom_ext; intro j; fin_cases j <;> simp
    have h1 : Polynomial.eval b
        (aeval ![(0 : Polynomial ℂ), Polynomial.X] (pderiv 1 (rayChartPoly D c i))) =
        aeval ![0, b] (pderiv 1 (rayChartPoly D c i)) := by
      simpa [Polynomial.coe_aeval_eq_eval] using
        AlgHom.congr_fun hcomp (pderiv 1 (rayChartPoly D c i))
    rw [← h1, aeval_zero_X_pderiv_one, aeval_zero_X_rayChartPoly]
  have hroot_props : ∀ b ∈ (edgePoly D c i).roots.toFinset,
      b ≠ 0 ∧ aeval ![0, b] (rayChartPoly D c i) = 0 ∧
      aeval ![0, b] (pderiv 1 (rayChartPoly D c i)) ≠ 0 ∧
      (edgePoly D c i).derivative.eval b ≠ 0 := by
    intro b hb
    have hb_root : (edgePoly D c i).eval b = 0 :=
      (Polynomial.mem_roots hE_ne).mp (Multiset.mem_toFinset.mp hb)
    have hb0 : b ≠ 0 := by
      intro h0; subst h0; rw [edgePoly_eval_zero] at hb_root; exact hc_vert i hb_root
    have hP0 : aeval ![0, b] (rayChartPoly D c i) = 0 := by rw [hev_P, hb_root, mul_zero]
    have hpd_ne : aeval ![0, b] (pderiv 1 (rayChartPoly D c i)) ≠ 0 := h_edge_nd b hb0 hP0
    have hderiv_ne : (edgePoly D c i).derivative.eval b ≠ 0 := by
      intro hd0
      apply hpd_ne
      rw [hev_pd, Polynomial.derivative_mul, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_mul, hb_root, hd0, mul_zero, mul_zero, add_zero]
    exact ⟨hb0, hP0, hpd_ne, hderiv_ne⟩
  have hnodup : (edgePoly D c i).roots.Nodup := by
    rw [Multiset.nodup_iff_count_le_one]
    intro b
    by_cases hb : b ∈ (edgePoly D c i).roots
    · have hd := (hroot_props b (Multiset.mem_toFinset.mpr hb)).2.2.2
      rw [Polynomial.count_roots]
      have hnot2 : ¬ (Polynomial.X - Polynomial.C b) ^ 2 ∣ edgePoly D c i := by
        rintro ⟨q, hq⟩
        apply hd
        have hdq := congrArg Polynomial.derivative hq
        rw [Polynomial.derivative_mul, Polynomial.derivative_pow, Polynomial.derivative_sub,
          Polynomial.derivative_X, Polynomial.derivative_C, sub_zero, mul_one] at hdq
        rw [hdq]; simp
      have hlt2 : Polynomial.rootMultiplicity b (edgePoly D c i) < 2 := by
        by_contra hge
        push Not at hge
        exact hnot2 ((pow_dvd_pow _ hge).trans (Polynomial.pow_rootMultiplicity_dvd _ _))
      omega
    · rw [Multiset.count_eq_zero.mpr hb]; exact Nat.zero_le _
  have hcard : (edgePoly D c i).roots.toFinset.card = D.ℓ i := by
    rw [Multiset.toFinset_card_of_nodup hnodup,
      IsAlgClosed.card_roots_eq_natDegree (p := edgePoly D c i), hdeg]
  exact ⟨hcard, fun b hb ↦ ⟨(hroot_props b hb).1, (hroot_props b hb).2.1, (hroot_props b hb).2.2.1⟩⟩


end PaperLib.AlgebraicGeometry
