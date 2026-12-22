/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.Design.ProjectiveArc.Basic
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Eval.Defs

import PaperLib.Combinatorics.Design.ProjectiveArc.Barlotti
import PaperLib.Combinatorics.Design.ProjectiveArc.PlanarIncidence
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Projectivization.Cardinality
import Mathlib.RingTheory.AdjoinRoot

/-!
# Quadratic Affine Charts and Lacunary Polynomial Divisibility for Planar Maximal Arcs

This module establishes the algebraic, affine-chart, direction-circle, and polynomial divisibility
foundations used to prove the Ball–Blokhuis–Mazzocca nonexistence theorem for planar maximal arcs
in odd characteristic under standard Lean axioms.

## Main results

* `PaperLib.Projectivization.not_dvd_choose_mul_prime_pow`: for a prime `p` with `¬ p ∣ k`, `p`
  does not divide `(k * p ^ e).choose (p ^ e)`.
* `PaperLib.Projectivization.coeff_pow_char_pow_eq_zero_of_not_dvd`,
  `PaperLib.Projectivization.exists_pow_of_coeff_eq_zero`: over a finite field of characteristic
  `p`, a polynomial is a `p ^ e`-th power if and only if all coefficients at indices not divisible
  by `p ^ e` vanish.
* `PaperLib.Projectivization.poly_eq_zero_of_natDegree_lt_card`: vanishing of polynomials of degree
  `< |E|` evaluating to zero across a finite field `E`.
* `PaperLib.Projectivization.exists_quad_ext_of_ringChar_ne_two`,
  `PaperLib.Projectivization.exists_external_of_isMaximalProjectiveArc`,
  `PaperLib.Projectivization.exists_affine_arc_in_quad_ext`: existence of a degree-`2` extension
  `E / F` when `ringChar F ≠ 2`, existence of an external line to any planar maximal arc (`s + 2 <
  Nat.card F`), and affine embedding of `K` into `E` with `{0, s + 2}` line-intersection
  multiplicities.
* `PaperLib.Projectivization.card_unitCircle_and_prod`,
  `PaperLib.Projectivization.unitCircle_direction_counts`: exact size `q + 1`, product identity
  `∏ u ∈ U, (1 - C u * X) = 1 - X ^ (q + 1)`, and direction-pencil multiplicities on the
  `(q + 1)`-st roots of unity `U ⊆ E`.
* `PaperLib.Projectivization.prod_X_sub_C_pow_dvd_of_dvd_pow`,
  `PaperLib.Projectivization.prod_one_sub_C_mul_X_dvd`,
  `PaperLib.Projectivization.natDegree_prod_one_sub_C_mul_X`,
  `PaperLib.Projectivization.eq_C_eval_zero_mul_of_dvd_of_natDegree_le`,
  `PaperLib.Projectivization.coeff_eq_zero_of_mul_coeff_eq_zero`,
  `PaperLib.Projectivization.coeff_coeff_prod_linear_eq_zero`,
  `PaperLib.Projectivization.coeff_sub_X_pow_mul_X_pow`,
  `PaperLib.Projectivization.eval_derivative_prod_X_sub_C`,
  `PaperLib.Projectivization.natDegree_coeff_prod_one_sub_le`,
  `PaperLib.Projectivization.coeff_one_sub_X_pow_pow_eq_zero`,
  `PaperLib.Projectivization.eq_sum_range_C_mul_X_pow`: root-product divisibility, lacunary series
  vanishing, and bivariate degree/coefficient expansions.

## References

* S. Ball, A. Blokhuis, and F. Mazzocca, *Maximal arcs in Desarguesian planes of odd order do not
  exist*, Combinatorica **17** (1997), no. 1, 31–41.
* S. Ball and A. Blokhuis, *An easier proof of the maximal arcs conjecture*, Proc. Amer. Math. Soc.
  **126** (1998), no. 11, 3377–3380.
* Tim L. Alderson, *When Arcs Extend Uniquely: A Higher-Dimensional Generalization of Barlotti's
  Result*, arXiv:2511.06193 (2025) (source licensed under CC BY 4.0).
-/

public section

open Projectivization
open scoped LinearAlgebra.Projectivization

namespace PaperLib.Projectivization

universe u

section LucasAndFrobenius

/-- By Lucas's theorem, for any prime `p`, exponent `e : ℕ`, and `k : ℕ` not divisible by `p`,
`p` does not divide `(k * p ^ e).choose (p ^ e)`. -/
theorem not_dvd_choose_mul_prime_pow {p e k : ℕ} (hp : p.Prime)
    (hk : ¬ p ∣ k) : ¬ p ∣ (k * p ^ e).choose (p ^ e) := by
  have : Fact p.Prime := ⟨hp⟩
  have hpos : 0 < p ^ e := pow_pos hp.pos e
  have hmod : ((k * p ^ e).choose (p ^ e) : ℤ) ≡
      ((k * p ^ e / p ^ e).choose (p ^ e / p ^ e)) *
        ∏ i ∈ Finset.range e,
          (k * p ^ e / p ^ i % p).choose (p ^ e / p ^ i % p) [ZMOD p] :=
    Choose.choose_modEq_choose_mul_prod_range_choose e
  rw [Nat.mul_div_cancel _ hpos, Nat.div_self hpos, Nat.choose_one_right] at hmod
  have hprod : ∏ i ∈ Finset.range e,
      (k * p ^ e / p ^ i % p).choose (p ^ e / p ^ i % p) = 1 := by
    refine Finset.prod_eq_one fun i hi ↦ ?_
    rw [Finset.mem_range] at hi
    have hpow : p ^ (i + 1) ∣ p ^ e := pow_dvd_pow p hi
    rcases hpow with ⟨m, hm⟩
    have h1 : p ^ e / p ^ i % p = 0 := by
      rw [hm, pow_succ, mul_assoc, Nat.mul_div_cancel_left _ (pow_pos hp.pos i),
        Nat.mul_mod_right]
    rw [h1, Nat.choose_zero_right]
  rw [hprod, Nat.cast_one, mul_one] at hmod
  intro hdvd
  have h0 : ((k * p ^ e).choose (p ^ e) : ℤ) ≡ 0 [ZMOD p] :=
    Int.modEq_zero_iff_dvd.mpr (by exact_mod_cast hdvd)
  have hk0 : (k : ℤ) ≡ 0 [ZMOD p] := hmod.symm.trans h0
  exact hk (by exact_mod_cast Int.modEq_zero_iff_dvd.mp hk0)

/-- Over a field `E` of prime characteristic `p`, every coefficient of `h ^ (p ^ e)` at an index
not divisible by `p ^ e` vanishes. -/
theorem coeff_pow_char_pow_eq_zero_of_not_dvd {E : Type*} [Field E] {p : ℕ}
    (hp : p.Prime) [CharP E p] (e : ℕ) (h : Polynomial E) {k : ℕ} (hk : ¬ p ^ e ∣ k) :
    (h ^ (p ^ e)).coeff k = 0 := by
  have : Fact p.Prime := ⟨hp⟩
  rw [← Polynomial.map_iterateFrobenius_expand p h e, Polynomial.coeff_map,
    Polynomial.coeff_expand (pow_pos hp.pos e), ite_eq_right hk, map_zero]

/-- Over a finite field `E` of prime characteristic `p`, if `g.coeff n = 0` whenever `¬ p ^ e ∣ n`,
then `g` is a `p ^ e`-th power in `Polynomial E`. -/
theorem exists_pow_of_coeff_eq_zero {E : Type*} [Field E] [Finite E] {p : ℕ}
    (hp : p.Prime) [CharP E p] (e : ℕ) (g : Polynomial E)
    (hcoeff : ∀ n : ℕ, ¬ p ^ e ∣ n → g.coeff n = 0) :
    ∃ h : Polynomial E, g = h ^ (p ^ e) := by
  have : Fact p.Prime := ⟨hp⟩
  have hbij : Function.Bijective (iterateFrobenius E p e) :=
    Finite.injective_iff_bijective.mp (iterateFrobenius_inj E p e)
  let φ := Equiv.ofBijective (iterateFrobenius E p e) hbij
  let h : Polynomial E :=
    ∑ j ∈ Finset.range (g.natDegree / p ^ e + 1),
      Polynomial.monomial j (φ.symm (g.coeff (j * p ^ e)))
  refine ⟨h, ?_⟩
  rw [← Polynomial.map_iterateFrobenius_expand p h e]
  ext n
  rw [Polynomial.coeff_map, Polynomial.coeff_expand (pow_pos hp.pos e)]
  by_cases hdvd : p ^ e ∣ n
  · rw [ite_eq_left hdvd]
    rcases hdvd with ⟨j, rfl⟩
    rw [Nat.mul_div_cancel_left j (pow_pos hp.pos e)]
    have hhj : h.coeff j = φ.symm (g.coeff (j * p ^ e)) := by
      dsimp only [h]
      rw [Polynomial.finsetSum_coeff]
      simp_rw [Polynomial.coeff_monomial_apply]
      by_cases hj : j ∈ Finset.range (g.natDegree / p ^ e + 1)
      · rw [Finset.sum_eq_single j (fun b _ hbj ↦ ite_eq_right hbj.symm) (fun h' ↦ absurd hj h'),
          ite_eq_left rfl]
      · rw [Finset.sum_eq_zero (fun b hb ↦ ite_eq_right fun hjb : j = b ↦ hj (hjb ▸ hb))]
        rw [Finset.mem_range, not_lt] at hj
        have hgt : g.natDegree < j * p ^ e :=
          (Nat.div_lt_iff_lt_mul (pow_pos hp.pos e)).mp (by omega)
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt]
        exact (φ.injective (by
          rw [φ.apply_symm_apply]
          exact (map_zero (iterateFrobenius E p e)).symm)).symm
    rw [hhj, mul_comm (p ^ e) j]
    exact (φ.apply_symm_apply _).symm
  · rw [ite_eq_right hdvd, map_zero]
    exact hcoeff n hdvd

/-- A polynomial over a finite field `E` of degree strictly less than `Fintype.card E` that
evaluates to zero at every point of `E` is the zero polynomial. -/
theorem poly_eq_zero_of_natDegree_lt_card {E : Type*} [Field E] [Fintype E]
    {P : Polynomial E} (hdeg : P.natDegree < Fintype.card E)
    (heval : ∀ x : E, P.eval x = 0) : P = 0 := by
  by_contra hne
  have hsub : (Finset.univ : Finset E).val ⊆ P.roots :=
    fun x _ ↦ (Polynomial.mem_roots hne).mpr (heval x)
  have hcard : Fintype.card E ≤ P.roots.card :=
    Multiset.card_le_card ((Multiset.le_iff_subset (Finset.univ : Finset E).nodup).mpr hsub)
  have hle := Polynomial.card_roots' P
  omega

end LucasAndFrobenius

section QuadraticAffinePlane

private theorem finite_subspace_fin_three_aux (F : Type*) [Field F] [Finite F] :
    Finite (Projectivization.Subspace F (Fin 3 → F)) := by
  have : Finite (Fin 3 → F) := Module.finite_of_finite F
  exact Finite.of_injective
    (SetLike.coe : Projectivization.Subspace F (Fin 3 → F) → Set (ℙ F (Fin 3 → F)))
    SetLike.coe_injective

/-- Every finite field `F` of odd characteristic (`ringChar F ≠ 2`) admits a quadratic field
extension `E` of `F`-dimension `2` and cardinality `(Nat.card F) ^ 2`. -/
theorem exists_quad_ext_of_ringChar_ne_two {F : Type u} [Field F] [Finite F]
    (hchar : ringChar F ≠ 2) :
    ∃ (E : Type u) (_ : Field E) (_ : Finite E) (_ : Algebra F E),
      Module.finrank F E = 2 ∧ Nat.card E = Nat.card F ^ 2 := by
  have hp : (ringChar F).Prime := CharP.char_is_prime F (ringChar F)
  have htwo_ne : (2 : F) ≠ 0 := by
    intro h20
    have hdvd : ringChar F ∣ 2 := ringChar.dvd (by exact_mod_cast h20)
    rcases Nat.Prime.eq_one_or_self_of_dvd Nat.prime_two (ringChar F) hdvd with h1 | h2
    · exact hp.ne_one h1
    · exact hchar h2
  have hone_ne : (1 : F) ≠ -1 := fun h ↦ htwo_ne (by linear_combination h)
  have hnot_inj : ¬ Function.Injective (fun x : F ↦ x ^ 2) := by
    intro hinj
    exact hone_ne (hinj (by ring : (1 : F) ^ 2 = (-1) ^ 2))
  have hnot_surj : ¬ Function.Surjective (fun x : F ↦ x ^ 2) :=
    fun hsurj ↦ hnot_inj (Finite.injective_iff_surjective.mpr hsurj)
  obtain ⟨δ, hδ⟩ : ∃ δ : F, ∀ x : F, x ^ 2 ≠ δ := by
    by_contra hall
    push Not at hall
    exact hnot_surj hall
  let P : Polynomial F := Polynomial.X ^ 2 - Polynomial.C δ
  have hP_monic : P.Monic := Polynomial.monic_X_pow_sub_C δ two_ne_zero
  have hP_deg : P.natDegree = 2 := Polynomial.natDegree_X_pow_sub_C (n := 2) (a := δ)
  have hP_irr : Irreducible P := by
    refine ⟨fun hu ↦ ?_, fun a b hab ↦ ?_⟩
    · have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
      omega
    · have ha0 : a ≠ 0 := fun h0 ↦ hP_monic.ne_zero (by rw [hab, h0, zero_mul])
      have hb0 : b ≠ 0 := fun h0 ↦ hP_monic.ne_zero (by rw [hab, h0, mul_zero])
      have hdeg_sum : a.natDegree + b.natDegree = 2 := by
        rw [← Polynomial.natDegree_mul ha0 hb0, ← hab, hP_deg]
      by_cases ha_deg0 : a.natDegree = 0
      · left
        rw [Polynomial.eq_C_of_natDegree_eq_zero ha_deg0]
        have hc0 : a.coeff 0 ≠ 0 := fun h0 ↦
          ha0 ((Polynomial.eq_C_of_natDegree_eq_zero ha_deg0).trans (by simp [h0]))
        exact Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc0)
      · by_cases hb_deg0 : b.natDegree = 0
        · right
          rw [Polynomial.eq_C_of_natDegree_eq_zero hb_deg0]
          have hc0 : b.coeff 0 ≠ 0 := fun h0 ↦
            hb0 ((Polynomial.eq_C_of_natDegree_eq_zero hb_deg0).trans (by simp [h0]))
          exact Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc0)
        · exfalso
          have ha_deg1 : a.natDegree = 1 := by omega
          have ha_eq : a = Polynomial.C (a.coeff 1) * Polynomial.X + Polynomial.C (a.coeff 0) :=
            Polynomial.eq_X_add_C_of_natDegree_le_one ha_deg1.le
          have hc1 : a.coeff 1 ≠ 0 := by
            rw [← ha_deg1]
            exact Polynomial.leadingCoeff_ne_zero.mpr ha0
          let r : F := -a.coeff 0 / a.coeff 1
          have har : a.eval r = 0 := by
            rw [ha_eq, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
              Polynomial.eval_X, Polynomial.eval_C]
            dsimp only [r]
            rw [mul_div_cancel₀ _ hc1]
            ring
          have hPr : P.eval r = 0 := by
            rw [hab, Polynomial.eval_mul, har, zero_mul]
          have hr2 : r ^ 2 = δ := by
            dsimp only [P] at hPr
            rw [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
              Polynomial.eval_C, sub_eq_zero] at hPr
            exact hPr
          exact hδ r hr2
  have hFact : Fact (Irreducible P) := ⟨hP_irr⟩
  let E := AdjoinRoot P
  let pb := AdjoinRoot.powerBasis hP_monic.ne_zero
  have hfinrank : Module.finrank F E = 2 := by
    rw [pb.finrank, AdjoinRoot.powerBasis_dim hP_monic.ne_zero, hP_deg]
  have hfd : FiniteDimensional F E := pb.finite
  have hfinE : Finite E := Module.finite_of_finite F
  have hcardE : Nat.card E = Nat.card F ^ 2 := by
    rw [Module.natCard_eq_pow_finrank (K := F) (V := E), hfinrank]
  exact ⟨E, inferInstance, hfinE, inferInstance, hfinrank, hcardE⟩

/-- Every maximal projective arc `K ⊆ ℙ F (Fin 3 → F)` of defect `s` with `s + 2 < Nat.card F`
admits at least one external line (`(K ∩ H₀).ncard = 0`). -/
theorem exists_external_of_isMaximalProjectiveArc {F : Type*} [Field F] [Finite F]
    {s : ℕ} {K : Set (ℙ F (Fin 3 → F))} (hs_lt : s + 2 < Nat.card F)
    (hK : IsMaximalProjectiveArc F K s) :
    ∃ H₀ : Projectivization.Subspace F (Fin 3 → F), IsProjectiveHyperplane H₀ ∧
      (K ∩ (H₀ : Set (ℙ F (Fin 3 → F)))).ncard = 0 := by
  classical
  have : Finite (Fin 3 → F) := Module.finite_of_finite F
  have hfin_sub : Finite (Projectivization.Subspace F (Fin 3 → F)) :=
    finite_subspace_fin_three_aux F
  let _ : Fintype (Projectivization.Subspace F (Fin 3 → F)) := Fintype.ofFinite _
  have hK_iff := isProjectiveArc_iff.mp (isMaximalProjectiveArc_iff.mp hK)
  have hK_card : K.ncard = (s + 1) * (Nat.card F + 1) + 1 := by
    have := hK_iff.2.2.1
    omega
  have huniv : (Set.univ : Set (ℙ F (Fin 3 → F))).ncard = Nat.card F ^ 2 + Nat.card F + 1 :=
    ncard_univ_fin_three
  have hne_univ : K ≠ Set.univ := by
    intro heq
    rw [heq, huniv] at hK_card
    nlinarith
  obtain ⟨Q, hQK⟩ : ∃ Q : ℙ F (Fin 3 → F), Q ∉ K := by
    by_contra hall
    push Not at hall
    exact hne_univ (Set.eq_univ_of_forall hall)
  let hypsQ := Finset.univ.filter fun H : Projectivization.Subspace F (Fin 3 → F) ↦
    IsProjectiveHyperplane H ∧ Q ∈ H
  have hhypsQ_card : hypsQ.card = Nat.card F + 1 := by
    rw [← Set.ncard_coe_finset]
    have hset : (hypsQ : Set (Projectivization.Subspace F (Fin 3 → F))) =
        {H | IsProjectiveHyperplane H ∧ Q ∈ H} := by
      ext H
      simp [hypsQ]
    rw [hset, ncard_hyperplanes_through_fin_three Q]
  have hsum := sum_hyperplanes_through_inter_fin_three K hQK hypsQ (fun H ↦ by simp [hypsQ])
  by_contra hnone
  push Not at hnone
  have hall_sec : ∀ H ∈ hypsQ, (K ∩ (H : Set (ℙ F (Fin 3 → F)))).ncard = s + 2 := by
    intro H hH
    have hH' : IsProjectiveHyperplane H := (Finset.mem_filter.mp hH).2.1
    exact (ncard_inter_mem_zero_or_secant_of_isMaximalProjectiveArc_fin_three hK hH').resolve_left
      (hnone H hH')
  rw [Finset.sum_congr rfl hall_sec, Finset.sum_const, hhypsQ_card, smul_eq_mul, hK_card] at hsum
  nlinarith

/-- Given a quadratic extension `E / F` (`Module.finrank F E = 2`) and a maximal arc
`K ⊆ ℙ F (Fin 3 → F)` of defect `s` (`s + 2 < Nat.card F`), removing an external line embeds `K` as
a subset `A : Finset E` of cardinality `(s + 1) * (Nat.card F + 1) + 1` meeting every affine
`F`-line in `0` or `s + 2` points. -/
theorem exists_affine_arc_in_quad_ext {F E : Type*} [Field F] [Finite F]
    [Field E] [Finite E] [Algebra F E] (hfinrank : Module.finrank F E = 2)
    {s : ℕ} {K : Set (ℙ F (Fin 3 → F))} (hs_lt : s + 2 < Nat.card F)
    (hK : IsMaximalProjectiveArc F K s) :
    ∃ A : Finset E,
      A.card = (s + 1) * (Nat.card F + 1) + 1 ∧
      ∀ (x₀ u : E), u ≠ 0 →
        {z : E | z ∈ A ∧ ∃ c : F, z = x₀ + c • u}.ncard = 0 ∨
        {z : E | z ∈ A ∧ ∃ c : F, z = x₀ + c • u}.ncard = s + 2 := by
  classical
  let _ : Fintype E := Fintype.ofFinite E
  have : Finite (Fin 3 → F) := Module.finite_of_finite F
  obtain ⟨H₀, hH₀, hKH₀⟩ := exists_external_of_isMaximalProjectiveArc hs_lt hK
  have hH₀_dim : Module.finrank F H₀.submodule = 2 := by
    have := hH₀.finrank_submodule
    rw [Module.finrank_fin_fun] at this
    omega
  let e₀ : E ≃ₗ[F] H₀.submodule :=
    LinearEquiv.ofFinrankEq E H₀.submodule (hfinrank.trans hH₀_dim.symm)
  have hH₀_ne_top : H₀.submodule ≠ ⊤ := by
    intro htop
    rw [htop, finrank_top, Module.finrank_fin_fun] at hH₀_dim
    omega
  obtain ⟨v₂, hv₂⟩ : ∃ v₂ : Fin 3 → F, v₂ ∉ H₀.submodule := by
    by_contra hall
    push Not at hall
    exact hH₀_ne_top (Submodule.eq_top_iff'.mpr hall)
  let ι : E → (Fin 3 → F) := fun z ↦ (e₀ z : Fin 3 → F) + v₂
  have hι_notMem : ∀ z : E, ι z ∉ H₀.submodule := fun z hmem ↦
    hv₂ (by
      have hsub := H₀.submodule.sub_mem hmem (e₀ z).property
      rwa [add_sub_cancel_left] at hsub)
  have hι_ne : ∀ z : E, ι z ≠ 0 := fun z h0 ↦ hι_notMem z (h0 ▸ H₀.submodule.zero_mem)
  let emb : E → ℙ F (Fin 3 → F) := fun z ↦ mk F (ι z) (hι_ne z)
  have hemb_inj : Function.Injective emb := by
    intro z₁ z₂ heq
    obtain ⟨c, hc⟩ := (mk_eq_mk_iff' F (ι z₁) (ι z₂) (hι_ne z₁) (hι_ne z₂)).mp heq
    have hcv : (c - 1) • v₂ ∈ H₀.submodule := by
      have hrew : (c - 1) • v₂ = (e₀ z₁ : Fin 3 → F) - c • (e₀ z₂ : Fin 3 → F) := by
        dsimp only [ι] at hc
        calc (c - 1) • v₂ = c • ((e₀ z₂ : Fin 3 → F) + v₂) - v₂ - c • (e₀ z₂ : Fin 3 → F) := by
              rw [sub_smul, one_smul, smul_add]
              abel
          _ = ((e₀ z₁ : Fin 3 → F) + v₂) - v₂ - c • (e₀ z₂ : Fin 3 → F) := by rw [hc]
          _ = (e₀ z₁ : Fin 3 → F) - c • (e₀ z₂ : Fin 3 → F) := by abel
      rw [hrew]
      exact H₀.submodule.sub_mem (e₀ z₁).property (H₀.submodule.smul_mem c (e₀ z₂).property)
    have hc1 : c = 1 := by
      by_contra hne
      have hc0 : c - 1 ≠ 0 := sub_ne_zero.mpr hne
      have hv₂' := H₀.submodule.smul_mem (c - 1)⁻¹ hcv
      rw [inv_smul_smul₀ hc0] at hv₂'
      exact hv₂ hv₂'
    rw [hc1, one_smul] at hc
    have he₀ : e₀ z₂ = e₀ z₁ := Subtype.ext (add_right_cancel hc)
    exact (e₀.injective he₀).symm
  have hK_disj : ∀ P ∈ K, P ∉ H₀ := by
    intro P hPK hPH₀
    have hpos : 0 < (K ∩ (H₀ : Set (ℙ F (Fin 3 → F)))).ncard :=
      (Set.ncard_pos (Set.toFinite _)).mpr ⟨P, hPK, hPH₀⟩
    omega
  have hsup_top : H₀.submodule ⊔ Submodule.span F {v₂} = ⊤ := by
    have hlt : H₀.submodule < H₀.submodule ⊔ Submodule.span F {v₂} := by
      refine lt_of_le_of_ne le_sup_left fun heq ↦ hv₂ ?_
      have hmem : v₂ ∈ H₀.submodule ⊔ Submodule.span F {v₂} :=
        Submodule.mem_sup_right (Submodule.mem_span_singleton_self v₂)
      rwa [← heq] at hmem
    have hfr := Submodule.finrank_lt_finrank_of_lt hlt
    rw [hH₀_dim] at hfr
    have hle : Module.finrank F ↥(H₀.submodule ⊔ Submodule.span F {v₂}) ≤ 3 := by
      simpa [Module.finrank_fin_fun] using
        (Submodule.finrank_le (H₀.submodule ⊔ Submodule.span F {v₂}))
    refine Submodule.eq_top_of_finrank_eq ?_
    rw [Module.finrank_fin_fun]
    omega
  have hK_sub : K ⊆ Set.range emb := by
    intro P hPK
    have hPH₀ : P ∉ H₀ := hK_disj P hPK
    have hmem_top : P.rep ∈ (⊤ : Submodule F (Fin 3 → F)) := Submodule.mem_top
    rw [← hsup_top, Submodule.mem_sup] at hmem_top
    obtain ⟨h, hh, w, hw, hhw⟩ := hmem_top
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw
    have hc0 : c ≠ 0 := by
      rintro rfl
      rw [zero_smul, add_zero] at hhw
      have hPmem : P ∈ H₀ := by
        rw [← P.mk_rep]
        exact (Projectivization.Subspace.mem_submodule_iff H₀ P.rep_ne_zero).mp (hhw ▸ hh)
      exact hPH₀ hPmem
    let z : E := e₀.symm ⟨c⁻¹ • h, H₀.submodule.smul_mem c⁻¹ hh⟩
    refine ⟨z, ?_⟩
    conv_rhs => rw [← P.mk_rep]
    rw [mk_eq_mk_iff' F (ι z) P.rep (hι_ne z) P.rep_ne_zero]
    refine ⟨c⁻¹, ?_⟩
    rw [← hhw, smul_add, smul_smul, inv_mul_cancel₀ hc0, one_smul]
    have hz : (e₀ z : Fin 3 → F) = c⁻¹ • h :=
      congrArg Subtype.val (e₀.apply_symm_apply ⟨c⁻¹ • h, H₀.submodule.smul_mem c⁻¹ hh⟩)
    dsimp only [ι]
    rw [hz]
  let A : Finset E := Finset.univ.filter fun z : E ↦ emb z ∈ K
  have hemb_A : emb '' (A : Set E) = K := by
    ext P
    simp only [Set.mem_image, Finset.mem_coe, A, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨_z, hz, hP⟩ ↦ hP ▸ hz, fun hPK ↦ by
      obtain ⟨z, rfl⟩ := hK_sub hPK
      exact ⟨z, hPK, rfl⟩⟩
  have hK_iff := isProjectiveArc_iff.mp (isMaximalProjectiveArc_iff.mp hK)
  have hA_card : A.card = (s + 1) * (Nat.card F + 1) + 1 := by
    rw [← Set.ncard_coe_finset, ← Set.ncard_image_of_injective _ hemb_inj, hemb_A]
    have := hK_iff.2.2.1
    omega
  refine ⟨A, hA_card, fun x₀ u hu0 ↦ ?_⟩
  let w₁ : Fin 3 → F := ι x₀
  let w₂ : Fin 3 → F := (e₀ u : Fin 3 → F)
  have hw₂_ne : w₂ ≠ 0 := fun h0 ↦ hu0 (e₀.injective (Subtype.ext (by simpa [w₂] using h0)))
  let W : Submodule F (Fin 3 → F) := Submodule.span F (Set.range ![w₁, w₂])
  have hli : LinearIndependent F ![w₁, w₂] := by
    rw [LinearIndependent.pair_iff]
    intro a b hab
    have ha0 : a = 0 := by
      by_contra ha_ne
      have hw₁_mem : w₁ ∈ H₀.submodule := by
        have heq : w₁ = -(a⁻¹ • b • w₂) := by
          calc w₁ = a⁻¹ • (a • w₁ + b • w₂) - a⁻¹ • b • w₂ := by
                rw [smul_add, inv_smul_smul₀ ha_ne, add_sub_cancel_right]
            _ = -(a⁻¹ • b • w₂) := by rw [hab, smul_zero, zero_sub]
        rw [heq]
        exact H₀.submodule.neg_mem (H₀.submodule.smul_mem a⁻¹ (H₀.submodule.smul_mem b
            (e₀ u).property))
      exact hι_notMem x₀ hw₁_mem
    rw [ha0, zero_smul, zero_add] at hab
    exact ⟨ha0, (smul_eq_zero.mp hab).resolve_right hw₂_ne⟩
  have hW_dim : Module.finrank F W = 2 := by
    simpa [W, Fintype.card_fin] using finrank_span_eq_card hli
  have hW_eq : W = Submodule.span F {w₁, w₂} := by
    dsimp only [W]
    congr 1
    ext v
    simp only [Matrix.range_cons, Matrix.range_empty, Set.union_empty, Set.singleton_union]
  let H : Projectivization.Subspace F (Fin 3 → F) := W.projectivization
  have hH_hyp : IsProjectiveHyperplane H := by
    rw [isProjectiveHyperplane_iff, Projectivization.Subspace.submodule.apply_symm_apply, hW_dim,
      Module.finrank_fin_fun]
  have hemb_H : ∀ z : E, emb z ∈ H ↔ ∃ c : F, z = x₀ + c • u := by
    intro z
    dsimp only [emb, H]
    rw [← Projectivization.Subspace.mem_submodule_iff _ (hι_ne z),
      Projectivization.Subspace.submodule.apply_symm_apply, hW_eq,
      Submodule.mem_span_pair]
    constructor
    · rintro ⟨a, b, hab⟩
      have ha1 : a = 1 := by
        by_contra hne
        have ha_sub : (a - 1) • v₂ ∈ H₀.submodule := by
          have hrew : (a - 1) • v₂ =
              (e₀ z : Fin 3 → F) - a • (e₀ x₀ : Fin 3 → F) - b • w₂ := by
            dsimp only [w₁, ι] at hab
            calc (a - 1) • v₂
                = (a • ((e₀ x₀ : Fin 3 → F) + v₂) + b • w₂) - v₂ -
                    a • (e₀ x₀ : Fin 3 → F) - b • w₂ := by
                  rw [sub_smul, one_smul, smul_add]
                  abel
              _ = ((e₀ z : Fin 3 → F) + v₂) - v₂ - a • (e₀ x₀ : Fin 3 → F) - b • w₂ := by
                  rw [hab]
              _ = (e₀ z : Fin 3 → F) - a • (e₀ x₀ : Fin 3 → F) - b • w₂ := by abel
          rw [hrew]
          exact H₀.submodule.sub_mem
            (H₀.submodule.sub_mem (e₀ z).property (H₀.submodule.smul_mem a (e₀ x₀).property))
            (H₀.submodule.smul_mem b (e₀ u).property)
        have ha0 : a - 1 ≠ 0 := sub_ne_zero.mpr hne
        have hv₂' := H₀.submodule.smul_mem (a - 1)⁻¹ ha_sub
        rw [inv_smul_smul₀ ha0] at hv₂'
        exact hv₂ hv₂'
      rw [ha1, one_smul] at hab
      dsimp only [w₁, w₂, ι] at hab
      have heq_sub : (e₀ (x₀ + b • u) : Fin 3 → F) = (e₀ z : Fin 3 → F) := by
        rw [map_add, map_smul]
        calc (e₀ x₀ : Fin 3 → F) + b • (e₀ u : Fin 3 → F)
            = ((e₀ x₀ : Fin 3 → F) + v₂ + b • (e₀ u : Fin 3 → F)) - v₂ := by abel
          _ = ((e₀ z : Fin 3 → F) + v₂) - v₂ := by rw [hab]
          _ = (e₀ z : Fin 3 → F) := by abel
      exact ⟨b, e₀.injective (Subtype.ext heq_sub.symm)⟩
    · rintro ⟨c, rfl⟩
      refine ⟨1, c, ?_⟩
      dsimp only [w₁, w₂, ι]
      rw [one_smul, map_add, map_smul]
      change (e₀ x₀ : Fin 3 → F) + v₂ + c • (e₀ u : Fin 3 → F) =
        (e₀ x₀ : Fin 3 → F) + c • (e₀ u : Fin 3 → F) + v₂
      abel
  have hcard_eq : {z : E | z ∈ A ∧ ∃ c : F, z = x₀ + c • u}.ncard =
      (K ∩ (H : Set (ℙ F (Fin 3 → F)))).ncard := by
    rw [← Set.ncard_image_of_injective _ hemb_inj]
    congr 1
    ext P
    simp only [Set.mem_image, Set.mem_ofPred_eq, A, Finset.mem_filter, Finset.mem_univ,
      true_and, Set.mem_inter_iff, SetLike.mem_coe, ← hemb_H]
    exact ⟨fun ⟨z, ⟨hzK, hzH⟩, hP⟩ ↦ hP ▸ ⟨hzK, hzH⟩, fun ⟨hPK, hPH⟩ ↦ by
      obtain ⟨z, rfl⟩ := hK_sub hPK
      exact ⟨z, ⟨hPK, hPH⟩, rfl⟩⟩
  rw [hcard_eq]
  exact ncard_inter_mem_zero_or_secant_of_isMaximalProjectiveArc_fin_three hK hH_hyp

/-- In a finite field `E` of cardinality `q ^ 2` (`2 ≤ q`), the subgroup `U` of `(q + 1)`-st roots
of unity has cardinality `q + 1` and satisfies `∏ u ∈ U, (1 - C u * X) = 1 - X ^ (q + 1)`. -/
theorem card_unitCircle_and_prod {E : Type*} [Field E] [Fintype E] [DecidableEq E]
    {q : ℕ} (hq : 2 ≤ q) (hcardE : Fintype.card E = q ^ 2) :
    (Finset.univ.filter fun u : E ↦ u ^ (q + 1) = 1).card = q + 1 ∧
      (∏ u ∈ Finset.univ.filter fun u : E ↦ u ^ (q + 1) = 1,
        (1 - Polynomial.C u * Polynomial.X) : Polynomial E) =
        1 - Polynomial.X ^ (q + 1) := by
  let U : Finset E := Finset.univ.filter fun u : E ↦ u ^ (q + 1) = 1
  change U.card = q + 1 ∧
    (∏ u ∈ U, (1 - Polynomial.C u * Polynomial.X) : Polynomial E) = 1 - Polynomial.X ^ (q + 1)
  have hq2_gt1 : 1 < q ^ 2 := by nlinarith
  have hq2_pos : 0 < q ^ 2 - 1 := by omega
  have hmul_eq : (q + 1) * (q - 1) = q ^ 2 - 1 := by
    zify [show 1 ≤ q by omega, show 1 ≤ q ^ 2 by nlinarith]
    ring
  let Q : Polynomial E := ∑ j ∈ Finset.range (q - 1), (Polynomial.X ^ (q + 1)) ^ j
  have hgeom : Q * (Polynomial.X ^ (q + 1) - 1) = Polynomial.X ^ (q ^ 2 - 1) - 1 := by
    dsimp only [Q]
    rw [geom_sum_mul, ← pow_mul, hmul_eq]
  have hXq2_ne : (Polynomial.X ^ (q ^ 2 - 1) - 1 : Polynomial E) ≠ 0 := by
    rw [← Polynomial.C_1]
    exact Polynomial.X_pow_sub_C_ne_zero hq2_pos 1
  have hQ_ne : Q ≠ 0 := fun h0 ↦ hXq2_ne (by rw [← hgeom, h0, zero_mul])
  have hQ_deg : Q.natDegree ≤ (q - 2) * (q + 1) := by
    refine (Polynomial.natDegree_sum_le _ _).trans ?_
    refine Finset.sup_le fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    change ((Polynomial.X ^ (q + 1)) ^ j : Polynomial E).natDegree ≤ (q - 2) * (q + 1)
    rw [← pow_mul, Polynomial.natDegree_X_pow]
    have hle : j ≤ q - 2 := by omega
    calc (q + 1) * j = j * (q + 1) := mul_comm _ _
      _ ≤ (q - 2) * (q + 1) := Nat.mul_le_mul_right (q + 1) hle
  have hXq1_ne : (Polynomial.X ^ (q + 1) - 1 : Polynomial E) ≠ 0 := by
    rw [← Polynomial.C_1]
    exact Polynomial.X_pow_sub_C_ne_zero (by omega) 1
  have hXq1_deg : (Polynomial.X ^ (q + 1) - 1 : Polynomial E).natDegree = q + 1 := by
    rw [← Polynomial.C_1]
    exact Polynomial.natDegree_X_pow_sub_C (n := q + 1) (a := (1 : E))
  have hU_le : U.card ≤ q + 1 := by
    have hsub : U.val ⊆ (Polynomial.X ^ (q + 1) - 1 : Polynomial E).roots := by
      intro u hu
      rw [Polynomial.mem_roots hXq1_ne, Polynomial.IsRoot.def, Polynomial.eval_sub,
        Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one, sub_eq_zero]
      exact (Finset.mem_filter.mp hu).2
    have hc := Multiset.card_le_card ((Multiset.le_iff_subset U.nodup).mpr hsub)
    exact hc.trans ((Polynomial.card_roots' _).trans hXq1_deg.le)
  let E_nz : Finset E := Finset.univ.erase 0
  have hU_sub : U ⊆ E_nz := by
    intro u hu
    rw [Finset.mem_erase]
    refine ⟨fun h0 ↦ ?_, Finset.mem_univ u⟩
    have hu1 := (Finset.mem_filter.mp hu).2
    rw [h0, zero_pow (by omega)] at hu1
    exact zero_ne_one hu1
  let V : Finset E := E_nz \ U
  have hV_le : V.card ≤ (q - 2) * (q + 1) := by
    have hsub : V.val ⊆ Q.roots := by
      intro z hz
      rw [Polynomial.mem_roots hQ_ne, Polynomial.IsRoot.def]
      have hz_nz : z ≠ 0 := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hz).1).1
      have hz_notU : z ∉ U := (Finset.mem_sdiff.mp hz).2
      have hzq1 : z ^ (q + 1) - 1 ≠ 0 := by
        intro h0
        apply hz_notU
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ z, sub_eq_zero.mp h0⟩
      have hpow1 : z ^ (q ^ 2 - 1) = 1 := by
        rw [← hcardE]
        exact FiniteField.pow_card_sub_one_eq_one z hz_nz
      have hev := congrArg (Polynomial.eval z) hgeom
      rw [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_one, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_one, hpow1, sub_self] at hev
      exact (mul_eq_zero.mp hev).resolve_right hzq1
    have hc := Multiset.card_le_card ((Multiset.le_iff_subset V.nodup).mpr hsub)
    exact hc.trans ((Polynomial.card_roots' Q).trans hQ_deg)
  have hsum_UV : V.card + U.card = q ^ 2 - 1 := by
    dsimp only [V]
    rw [Finset.card_sdiff_add_card_eq_card hU_sub]
    dsimp only [E_nz]
    rw [Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, hcardE]
  have hsum_alg : (q + 1) + (q - 2) * (q + 1) = q ^ 2 - 1 := by
    zify [hq, show 1 ≤ q ^ 2 by nlinarith]
    ring
  have hU_card : U.card = q + 1 := by omega
  refine ⟨hU_card, ?_⟩
  let P₁ : Polynomial E := ∏ u ∈ U, (1 - Polynomial.C u * Polynomial.X)
  let P₂ : Polynomial E := 1 - Polynomial.X ^ (q + 1)
  have hP₁_deg : P₁.natDegree ≤ q + 1 := by
    refine (Polynomial.natDegree_prod_le U _).trans ?_
    have h1 : ∀ u ∈ U, (1 - Polynomial.C u * Polynomial.X : Polynomial E).natDegree ≤ 1 :=
      fun u _ ↦ (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp)
        ((Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le))
    exact (Finset.sum_le_sum h1).trans (by simp [hU_card])
  have hP₂_deg : P₂.natDegree ≤ q + 1 :=
    (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) (by simp))
  have hdiff_deg : (P₁ - P₂).natDegree ≤ q + 1 :=
    (Polynomial.natDegree_sub_le P₁ P₂).trans (max_le hP₁_deg hP₂_deg)
  by_contra hne
  have hdiff_ne : P₁ - P₂ ≠ 0 := sub_ne_zero.mpr hne
  let S : Finset E := insert 0 U
  have h0_notU : (0 : E) ∉ U := fun h0 ↦ by
    have := (Finset.mem_filter.mp h0).2
    rw [zero_pow (by omega)] at this
    exact zero_ne_one this
  have hS_card : S.card = q + 2 := by
    dsimp only [S]
    rw [Finset.card_insert_of_notMem h0_notU, hU_card]
  have hS_roots : S.val ⊆ (P₁ - P₂).roots := by
    intro w hw
    rw [Polynomial.mem_roots hdiff_ne, Polynomial.IsRoot.def, Polynomial.eval_sub]
    rcases Finset.mem_insert.mp hw with rfl | hwU
    · have he1 : P₁.eval 0 = 1 := by
        dsimp only [P₁]
        rw [Polynomial.eval_prod]
        exact Finset.prod_eq_one fun u _ ↦ by simp
      have he2 : P₂.eval 0 = 1 := by
        dsimp only [P₂]
        rw [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_pow, Polynomial.eval_X,
          zero_pow (by omega), sub_zero]
      rw [he1, he2, sub_self]
    · have hw_nz : w ≠ 0 := fun h0 ↦ h0_notU (h0 ▸ hwU)
      have hw_pow : w ^ (q + 1) = 1 := (Finset.mem_filter.mp hwU).2
      have hinvU : w⁻¹ ∈ U := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [inv_pow, hw_pow, inv_one]
      have he1 : P₁.eval w = 0 := by
        dsimp only [P₁]
        rw [Polynomial.eval_prod]
        refine Finset.prod_eq_zero hinvU ?_
        rw [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_X, inv_mul_cancel₀ hw_nz, sub_self]
      have he2 : P₂.eval w = 0 := by
        dsimp only [P₂]
        rw [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_pow, Polynomial.eval_X,
          hw_pow, sub_self]
      rw [he1, he2, sub_self]
  have hc : S.card ≤ (P₁ - P₂).roots.card :=
    Multiset.card_le_card ((Multiset.le_iff_subset S.nodup).mpr hS_roots)
  have hle := hc.trans ((Polynomial.card_roots' _).trans hdiff_deg)
  omega

/-- If `A ⊆ E` meets every affine `F`-line in `0` or `n` points (`|E| = q ^ 2`, `q = Nat.card F`),
then along each unit-circle direction `u` (`u ^ (q + 1) = 1`), `A \ {x}` has exactly `n - 1` points
at `(a - x) ^ (q - 1) = u` when `x ∈ A`, and `A` has `0` or `n` such points when `x ∉ A`. -/
theorem unitCircle_direction_counts {F E : Type*} [Field F] [Finite F]
    [Field E] [Fintype E] [DecidableEq E] [Algebra F E]
    (hcardE : Fintype.card E = Nat.card F ^ 2)
    {A : Finset E} {n : ℕ}
    (hlines : ∀ (x₀ u : E), u ≠ 0 →
      {z : E | z ∈ A ∧ ∃ c : F, z = x₀ + c • u}.ncard = 0 ∨
      {z : E | z ∈ A ∧ ∃ c : F, z = x₀ + c • u}.ncard = n) :
    (∀ x ∈ A, ∀ u ∈ Finset.univ.filter (fun u : E ↦ u ^ (Nat.card F + 1) = 1),
      ((A.erase x).filter fun a : E ↦ (a - x) ^ (Nat.card F - 1) = u).card = n - 1) ∧
    (∀ x : E, x ∉ A → ∀ u ∈ Finset.univ.filter (fun u : E ↦ u ^ (Nat.card F + 1) = 1),
      (A.filter fun a : E ↦ (a - x) ^ (Nat.card F - 1) = u).card = 0 ∨
      (A.filter fun a : E ↦ (a - x) ^ (Nat.card F - 1) = u).card = n) := by
  classical
  set q := Nat.card F
  have hq : 2 ≤ q := Finite.one_lt_card
  let _ : Fintype F := Fintype.ofFinite F
  have hcardF : Fintype.card F = q := Nat.card_eq_fintype_card.symm
  let U : Finset E := Finset.univ.filter fun u : E ↦ u ^ (q + 1) = 1
  have hU_card : U.card = q + 1 := (card_unitCircle_and_prod hq hcardE).1
  have hF_pow : ∀ w : E, w ^ q = w ↔ ∃ c : F, algebraMap F E c = w := by
    let F_img : Finset E := Finset.univ.image (algebraMap F E)
    let R_q : Finset E := Finset.univ.filter fun w : E ↦ w ^ q = w
    have hF_sub : F_img ⊆ R_q := by
      intro w hw
      obtain ⟨c, -, rfl⟩ := Finset.mem_image.mp hw
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [← map_pow, ← hcardF, FiniteField.pow_card]
    have hF_card : F_img.card = q := by
      rw [Finset.card_image_of_injective _ (algebraMap F E).injective, Finset.card_univ, hcardF]
    have hXq_ne : (Polynomial.X ^ q - Polynomial.X : Polynomial E) ≠ 0 :=
      Polynomial.X_pow_sub_X_ne_zero (by omega)
    have hRq_le : R_q.card ≤ q := by
      have hsub : R_q.val ⊆ (Polynomial.X ^ q - Polynomial.X : Polynomial E).roots := by
        intro w hw
        rw [Polynomial.mem_roots hXq_ne, Polynomial.IsRoot.def, Polynomial.eval_sub,
          Polynomial.eval_pow, Polynomial.eval_X, sub_eq_zero]
        exact (Finset.mem_filter.mp hw).2
      have hc := Multiset.card_le_card ((Multiset.le_iff_subset R_q.nodup).mpr hsub)
      refine hc.trans ((Polynomial.card_roots' _).trans ?_)
      refine (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) ?_)
      rw [Polynomial.natDegree_X]
      omega
    have hFR_eq : F_img = R_q := Finset.eq_of_subset_of_card_le hF_sub (by omega)
    intro w
    have hmem : w ∈ R_q ↔ w ∈ F_img := by rw [hFR_eq]
    simpa [R_q, F_img] using hmem
  have hfib_line : ∀ (x : E) (u : E), u ∈ U →
      ∃ y₀ : E, y₀ ≠ x ∧ (y₀ - x) ^ (q - 1) = u ∧
        ∀ z : E, (z = x ∨ (z ≠ x ∧ (z - x) ^ (q - 1) = u)) ↔
          ∃ c : F, z = x + c • (y₀ - x) := by
    intro x u huU
    let fib : E → Finset E := fun v ↦
      (Finset.univ.erase x).filter fun z : E ↦ (z - x) ^ (q - 1) = v
    have hline_of_mem : ∀ v ∈ U, ∀ y₀ ∈ fib v,
        (∀ z : E, (z = x ∨ (z ≠ x ∧ (z - x) ^ (q - 1) = v)) ↔
          ∃ c : F, z = x + c • (y₀ - x)) ∧ (fib v).card = q - 1 := by
      intro v _ y₀ hy₀
      have hy₀_ne : y₀ ≠ x := (Finset.mem_erase.mp (Finset.mem_filter.mp hy₀).1).1
      have hy₀_sub_ne : y₀ - x ≠ 0 := sub_ne_zero.mpr hy₀_ne
      have hy₀_dir : (y₀ - x) ^ (q - 1) = v := (Finset.mem_filter.mp hy₀).2
      have hiff : ∀ z : E, (z = x ∨ (z ≠ x ∧ (z - x) ^ (q - 1) = v)) ↔
          ∃ c : F, z = x + c • (y₀ - x) := by
        intro z
        constructor
        · rintro (rfl | ⟨hz_ne, hz_dir⟩)
          · exact ⟨0, by simp⟩
          · let w : E := (z - x) / (y₀ - x)
            have hw_pow : w ^ (q - 1) = 1 := by
              dsimp only [w]
              rw [div_pow, hz_dir, hy₀_dir, div_self (fun h0 ↦ by
                rw [h0] at hy₀_dir
                exact pow_ne_zero (q - 1) hy₀_sub_ne hy₀_dir)]
            have hw_q : w ^ q = w := by
              calc w ^ q = w ^ (q - 1) * w := by
                    rw [← pow_succ, Nat.sub_add_cancel (by omega)]
                _ = w := by rw [hw_pow, one_mul]
            obtain ⟨c, hc⟩ := (hF_pow w).mp hw_q
            refine ⟨c, ?_⟩
            rw [Algebra.smul_def, hc]
            dsimp only [w]
            rw [div_mul_cancel₀ _ hy₀_sub_ne, add_sub_cancel]
        · rintro ⟨c, rfl⟩
          by_cases hc0 : c = 0
          · left
            simp [hc0]
          · right
            have hcE_ne : algebraMap F E c ≠ 0 :=
              fun h0 ↦ hc0 ((map_eq_zero_iff (algebraMap F E) (algebraMap F E).injective).mp h0)
            have hne_z : x + c • (y₀ - x) ≠ x := by
              intro heq
              have h0 : c • (y₀ - x) = 0 := add_left_cancel (heq.trans (add_zero x).symm)
              rw [Algebra.smul_def] at h0
              exact (mul_eq_zero.mp h0).elim hcE_ne hy₀_sub_ne
            refine ⟨hne_z, ?_⟩
            rw [add_sub_cancel_left, Algebra.smul_def, mul_pow, hy₀_dir]
            have hcq1 : (algebraMap F E c) ^ (q - 1) = 1 := by
              rw [← map_pow, ← hcardF, FiniteField.pow_card_sub_one_eq_one c hc0, map_one]
            rw [hcq1, one_mul]
      refine ⟨hiff, ?_⟩
      let F_nz : Finset F := Finset.univ.erase 0
      have hbij : fib v = F_nz.image (fun c : F ↦ x + c • (y₀ - x)) := by
        ext z
        simp only [fib, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true,
          Finset.mem_image, F_nz]
        constructor
        · intro hz
          obtain ⟨c, rfl⟩ := (hiff z).mp (Or.inr hz)
          have hc0 : c ≠ 0 := fun h0 ↦ hz.1 (by simp [h0])
          exact ⟨c, hc0, rfl⟩
        · rintro ⟨c, hc0, rfl⟩
          rcases (hiff (x + c • (y₀ - x))).mpr ⟨c, rfl⟩ with heq | hok
          · exfalso
            have h0 : c • (y₀ - x) = 0 := add_left_cancel (heq.trans (add_zero x).symm)
            exact (smul_eq_zero.mp h0).elim hc0 hy₀_sub_ne
          · exact hok
      have hinj_c : Function.Injective (fun c : F ↦ x + c • (y₀ - x)) := by
        intro c₁ c₂ h12
        have hsub : (c₁ - c₂) • (y₀ - x) = 0 := by
          rw [sub_smul]
          exact sub_eq_zero.mpr (add_left_cancel h12)
        exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hy₀_sub_ne)
      rw [hbij, Finset.card_image_of_injective _ hinj_c]
      dsimp only [F_nz]
      rw [Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, hcardF]
    have hfib_le : ∀ v ∈ U, (fib v).card ≤ q - 1 := by
      intro v hv
      by_cases hne : (fib v).Nonempty
      · obtain ⟨y₀, hy₀⟩ := hne
        exact (hline_of_mem v hv y₀ hy₀).2.le
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
        exact Nat.zero_le _
    have hbiU : U.biUnion fib = Finset.univ.erase x := by
      ext z
      simp only [Finset.mem_biUnion, fib, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ,
        and_true]
      constructor
      · rintro ⟨_, -, hz, -⟩
        exact hz
      · intro hzx
        refine ⟨(z - x) ^ (q - 1), ?_, hzx, rfl⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [← pow_mul, show (q - 1) * (q + 1) = Fintype.card E - 1 by
          rw [hcardE]
          zify [show 1 ≤ q by omega, show 1 ≤ q ^ 2 by nlinarith]
          ring]
        exact FiniteField.pow_card_sub_one_eq_one (z - x) (sub_ne_zero.mpr hzx)
    have hdisj : Set.PairwiseDisjoint (U : Set E) fib := by
      intro v₁ _ v₂ _ hne
      exact Finset.disjoint_left.mpr fun z hz₁ hz₂ ↦
        hne ((Finset.mem_filter.mp hz₁).2.symm.trans (Finset.mem_filter.mp hz₂).2)
    have hsum_eq : ∑ v ∈ U, (fib v).card = (q + 1) * (q - 1) := by
      rw [← Finset.card_biUnion hdisj, hbiU, Finset.card_erase_of_mem (Finset.mem_univ x),
        Finset.card_univ, hcardE]
      zify [show 1 ≤ q by omega, show 1 ≤ q ^ 2 by nlinarith]
      ring
    have hfib_u_eq : (fib u).card = q - 1 := by
      by_contra hlt
      have hlt' : (fib u).card < q - 1 := lt_of_le_of_ne (hfib_le u huU) hlt
      have hsum_lt : ∑ v ∈ U, (fib v).card < ∑ _v ∈ U, (q - 1) :=
        Finset.sum_lt_sum hfib_le ⟨u, huU, hlt'⟩
      rw [Finset.sum_const, hU_card, smul_eq_mul, hsum_eq] at hsum_lt
      exact lt_irrefl _ hsum_lt
    have hne : (fib u).Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨y₀, hy₀⟩ := hne
    have hy₀_ne : y₀ ≠ x := (Finset.mem_erase.mp (Finset.mem_filter.mp hy₀).1).1
    have hy₀_dir : (y₀ - x) ^ (q - 1) = u := (Finset.mem_filter.mp hy₀).2
    exact ⟨y₀, hy₀_ne, hy₀_dir, (hline_of_mem u huU y₀ hy₀).1⟩
  refine ⟨fun x hxA u huU ↦ ?_, fun x hxnotA u huU ↦ ?_⟩
  · obtain ⟨y₀, hy₀_ne, -, hiff⟩ := hfib_line x u huU
    let F_sub := (A.erase x).filter fun a : E ↦ (a - x) ^ (q - 1) = u
    have hins : (insert x F_sub : Set E) =
        {z : E | z ∈ A ∧ ∃ c : F, z = x + c • (y₀ - x)} := by
      ext z
      simp only [Set.mem_insert_iff, Finset.mem_coe, F_sub,
        Finset.mem_filter, Finset.mem_erase, Set.mem_ofPred_eq, ← hiff z]
      constructor
      · rintro (rfl | ⟨⟨hzx, hzA⟩, hdir⟩)
        · exact ⟨hxA, Or.inl rfl⟩
        · exact ⟨hzA, Or.inr ⟨hzx, hdir⟩⟩
      · rintro ⟨hzA, rfl | ⟨hzx, hdir⟩⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨⟨hzx, hzA⟩, hdir⟩
    have hx_not : x ∉ F_sub := by simp [F_sub]
    have hncard : {z : E | z ∈ A ∧ ∃ c : F, z = x + c • (y₀ - x)}.ncard = F_sub.card + 1 := by
      rw [← hins, ← Finset.coe_insert, Set.ncard_coe_finset, Finset.card_insert_of_notMem hx_not]
    change F_sub.card = n - 1
    rcases hlines x (y₀ - x) (sub_ne_zero.mpr hy₀_ne) with h0 | hn
    · omega
    · omega
  · obtain ⟨y₀, hy₀_ne, -, hiff⟩ := hfib_line x u huU
    let F_sub := A.filter fun a : E ↦ (a - x) ^ (q - 1) = u
    have heq_set : (F_sub : Set E) = {z : E | z ∈ A ∧ ∃ c : F, z = x + c • (y₀ - x)} := by
      ext z
      simp only [Set.mem_ofPred_eq, Finset.mem_coe, F_sub, Finset.mem_filter, ← hiff z]
      constructor
      · rintro ⟨hzA, hdir⟩
        have hzx : z ≠ x := fun h0 ↦ hxnotA (h0 ▸ hzA)
        exact ⟨hzA, Or.inr ⟨hzx, hdir⟩⟩
      · rintro ⟨hzA, rfl | ⟨_, hdir⟩⟩
        · exact absurd hzA hxnotA
        · exact ⟨hzA, hdir⟩
    have hncard : F_sub.card = {z : E | z ∈ A ∧ ∃ c : F, z = x + c • (y₀ - x)}.ncard := by
      rw [← Set.ncard_coe_finset, heq_set]
    change F_sub.card = 0 ∨ F_sub.card = n
    rw [hncard]
    exact hlines x (y₀ - x) (sub_ne_zero.mpr hy₀_ne)

end QuadraticAffinePlane

section PolynomialDivisibilityAndBivariate

private theorem prod_X_sub_C_dvd_of_eval_eq_zero {E : Type*} [Field E]
    (A : Finset E) {P : Polynomial E} (hroot : ∀ a ∈ A, P.eval a = 0) :
    (∏ a ∈ A, (Polynomial.X - Polynomial.C a)) ∣ P := by
  classical
  induction A using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    obtain ⟨Q, hQ⟩ := ih (fun b hb ↦ hroot b (Finset.mem_insert_of_mem hb))
    have ha0 : P.eval a = 0 := hroot a (Finset.mem_insert_self a s)
    rw [hQ, Polynomial.eval_mul, Polynomial.eval_prod] at ha0
    have hprod_ne : (∏ x ∈ s, (Polynomial.X - Polynomial.C x).eval a) ≠ 0 := by
      refine Finset.prod_ne_zero_iff.mpr fun b hb ↦ ?_
      rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      exact sub_ne_zero.mpr fun hab ↦ ha (hab ▸ hb)
    have hQa : Q.eval a = 0 := (mul_eq_zero.mp ha0).resolve_left hprod_ne
    obtain ⟨Q', hQ'⟩ := Polynomial.dvd_iff_isRoot.mpr hQa
    refine ⟨Q', ?_⟩
    rw [hQ, hQ']
    ring

/-- If a squarefree linear product `∏ a ∈ A, (X - C a)` divides a power `R ^ p` (`p ≠ 0`) over a
field `E`, then `(∏ a ∈ A, (X - C a)) ^ p` divides `R ^ p`. -/
theorem prod_X_sub_C_pow_dvd_of_dvd_pow {E : Type*} [Field E]
    (A : Finset E) {R : Polynomial E} {p : ℕ} (hp : p ≠ 0)
    (hdvd : (∏ a ∈ A, (Polynomial.X - Polynomial.C a)) ∣ R ^ p) :
    (∏ a ∈ A, (Polynomial.X - Polynomial.C a)) ^ p ∣ R ^ p := by
  classical
  refine pow_dvd_pow_of_dvd (prod_X_sub_C_dvd_of_eval_eq_zero A fun a ha ↦ ?_) p
  obtain ⟨Q, hQ⟩ := hdvd
  have hev := congrArg (Polynomial.eval a) hQ
  rw [Polynomial.eval_pow, Polynomial.eval_mul, Polynomial.eval_prod,
    Finset.prod_eq_zero ha (by simp), zero_mul] at hev
  exact (pow_eq_zero_iff hp).mp hev

/-- If `S` is a finite set of nonzero elements of a field `E` and `H.eval v⁻¹ = 0` for every
`v ∈ S`, then `∏ v ∈ S, (1 - C v * X)` divides `H`. -/
theorem prod_one_sub_C_mul_X_dvd {E : Type*} [Field E]
    (S : Finset E) (hS0 : ∀ v ∈ S, v ≠ 0) {H : Polynomial E}
    (hroot : ∀ v ∈ S, H.eval v⁻¹ = 0) :
    (∏ v ∈ S, (1 - Polynomial.C v * Polynomial.X)) ∣ H := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert v s hv ih =>
    rw [Finset.prod_insert hv]
    have hv0 : v ≠ 0 := hS0 v (Finset.mem_insert_self v s)
    obtain ⟨Q, hQ⟩ := ih (fun w hw ↦ hS0 w (Finset.mem_insert_of_mem hw))
      (fun w hw ↦ hroot w (Finset.mem_insert_of_mem hw))
    have hv_ev : H.eval v⁻¹ = 0 := hroot v (Finset.mem_insert_self v s)
    rw [hQ, Polynomial.eval_mul, Polynomial.eval_prod] at hv_ev
    have hprod_ne : (∏ w ∈ s, (1 - Polynomial.C w * Polynomial.X).eval v⁻¹) ≠ 0 := by
      refine Finset.prod_ne_zero_iff.mpr fun w hw ↦ ?_
      rw [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X]
      intro h0
      have hwv : w * v⁻¹ = 1 := (sub_eq_zero.mp h0).symm
      have hw_eq : w = v := by
        calc w = (w * v⁻¹) * v := (inv_mul_cancel_right₀ hv0 w).symm
          _ = v := by rw [hwv, one_mul]
      exact hv (hw_eq ▸ hw)
    have hQv : Q.eval v⁻¹ = 0 := (mul_eq_zero.mp hv_ev).resolve_left hprod_ne
    obtain ⟨Q', hQ'⟩ := Polynomial.dvd_iff_isRoot.mpr hQv
    refine ⟨-Polynomial.C v⁻¹ * Q', ?_⟩
    have hlin : Polynomial.X - Polynomial.C v⁻¹ =
        (1 - Polynomial.C v * Polynomial.X) * (-Polynomial.C v⁻¹) := by
      have hvv : Polynomial.C v * Polynomial.C v⁻¹ = 1 := by
        rw [← Polynomial.C_mul, mul_inv_cancel₀ hv0, Polynomial.C_1]
      linear_combination -Polynomial.X * hvv
    rw [hQ, hQ', hlin]
    ring

/-- For any finite set `S` of nonzero elements of a field `E`, `∏ v ∈ S, (1 - C v * X)` has degree
`S.card` and constant term `1`. -/
theorem natDegree_prod_one_sub_C_mul_X {E : Type*} [Field E]
    (S : Finset E) (hS0 : ∀ v ∈ S, v ≠ 0) :
    (∏ v ∈ S, (1 - Polynomial.C v * Polynomial.X)).natDegree = S.card ∧
      (∏ v ∈ S, (1 - Polynomial.C v * Polynomial.X)).eval 0 = 1 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert v s hv ih =>
    rw [Finset.prod_insert hv, Finset.card_insert_of_notMem hv]
    have hv0 : v ≠ 0 := hS0 v (Finset.mem_insert_self v s)
    obtain ⟨hdeg_s, hev_s⟩ := ih (fun w hw ↦ hS0 w (Finset.mem_insert_of_mem hw))
    have hcoeff1 : (1 - Polynomial.C v * Polynomial.X).coeff 1 = -v := by
      rw [Polynomial.coeff_sub, Polynomial.coeff_one, ite_eq_right one_ne_zero, zero_sub,
        Polynomial.coeff_C_mul, Polynomial.coeff_X_one, mul_one]
    have hdeg1 : (1 - Polynomial.C v * Polynomial.X).natDegree = 1 := by
      refine le_antisymm ?_ (Polynomial.le_natDegree_of_ne_zero (hcoeff1 ▸ neg_ne_zero.mpr hv0))
      exact (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp)
        ((Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le))
    have hne1 : (1 - Polynomial.C v * Polynomial.X) ≠ 0 :=
      fun h0 ↦ neg_ne_zero.mpr hv0 (hcoeff1 ▸ by simp [h0])
    have hne_s : (∏ w ∈ s, (1 - Polynomial.C w * Polynomial.X)) ≠ 0 :=
      fun h0 ↦ by simp [h0] at hev_s
    refine ⟨?_, ?_⟩
    · rw [Polynomial.natDegree_mul hne1 hne_s, hdeg1, hdeg_s, add_comm]
    · rw [Polynomial.eval_mul, hev_s]
      simp

/-- If `P` divides `F₁`, `P.eval 0 = 1`, and `F₁.natDegree ≤ P.natDegree`, then
`F₁ = C (F₁.eval 0) * P`. -/
theorem eq_C_eval_zero_mul_of_dvd_of_natDegree_le {E : Type*} [Field E]
    {P F₁ : Polynomial E} (hP0 : P.eval 0 = 1) (hdvd : P ∣ F₁)
    (hdeg : F₁.natDegree ≤ P.natDegree) :
    F₁ = Polynomial.C (F₁.eval 0) * P := by
  obtain ⟨Q, rfl⟩ := hdvd
  have hP_ne : P ≠ 0 := fun h0 ↦ by simp [h0] at hP0
  by_cases hQ : Q = 0
  · simp [hQ]
  · rw [Polynomial.natDegree_mul hP_ne hQ] at hdeg
    have hQ_deg : Q.natDegree = 0 := by omega
    rw [Polynomial.eq_C_of_natDegree_eq_zero hQ_deg, Polynomial.eval_mul, hP0, one_mul,
      Polynomial.eval_C, mul_comm]

/-- If `P₀` has constant term `1` and zero coefficients at indices `1 ≤ j ≤ q` with `¬ n ∣ j`, and
`P₀ * F₁` (`F₁.natDegree ≤ q`) also has zero coefficients at indices `1 ≤ k ≤ q` with `¬ n ∣ k`,
then `F₁.coeff k = 0` for all `k` not divisible by `n`. -/
theorem coeff_eq_zero_of_mul_coeff_eq_zero {E : Type*} [Field E]
    {P₀ F₁ : Polynomial E} {n q : ℕ} (hdeg : F₁.natDegree ≤ q)
    (hP0 : P₀.coeff 0 = 1)
    (hP_vanish : ∀ j : ℕ, 1 ≤ j → j ≤ q → ¬ n ∣ j → P₀.coeff j = 0)
    (hmul_vanish : ∀ k : ℕ, 1 ≤ k → k ≤ q → ¬ n ∣ k → (P₀ * F₁).coeff k = 0) :
    ∀ k : ℕ, ¬ n ∣ k → F₁.coeff k = 0 := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hnk
    by_cases hkq : q < k
    · exact Polynomial.coeff_eq_zero_of_natDegree_lt (hdeg.trans_lt hkq)
    · have hk_pos : 1 ≤ k := by
        rcases Nat.eq_zero_or_pos k with rfl | hpos
        · exact absurd (dvd_zero n) hnk
        · exact hpos
      have hsum := hmul_vanish k hk_pos (not_lt.mp hkq) hnk
      rw [Polynomial.coeff_mul] at hsum
      have hmem : (0, k) ∈ Finset.antidiagonal k := Finset.mem_antidiagonal.mpr (zero_add k)
      rw [← Finset.add_sum_erase _ _ hmem] at hsum
      have herase :
          ∑ x ∈ (Finset.antidiagonal k).erase (0, k), P₀.coeff x.1 * F₁.coeff x.2 = 0 := by
        refine Finset.sum_eq_zero fun x hx ↦ ?_
        have hne : x ≠ (0, k) := (Finset.mem_erase.mp hx).1
        have hanti : x.1 + x.2 = k := Finset.mem_antidiagonal.mp (Finset.mem_erase.mp hx).2
        have hx1_pos : 1 ≤ x.1 := by
          rcases Nat.eq_zero_or_pos x.1 with hx0 | hpos
          · exfalso
            apply hne
            ext
            · exact hx0
            · dsimp only
              omega
          · exact hpos
        by_cases hdvd1 : n ∣ x.1
        · have hnot2 : ¬ n ∣ x.2 := fun hdvd2 ↦ hnk (hanti ▸ dvd_add hdvd1 hdvd2)
          rw [ih x.2 (by omega) hnot2, mul_zero]
        · rw [hP_vanish x.1 hx1_pos (by omega) hdvd1, zero_mul]
      rw [herase, add_zero, hP0, one_mul] at hsum
      exact hsum

/-- Total-degree vanishing of the bivariate linear product
`∏ a ∈ A, (C (X - C a) + C (C (a ^ q)) * T)`: for `A.card < k + i`, the `X ^ i T ^ k`-coefficient
vanishes. -/
theorem coeff_coeff_prod_linear_eq_zero {E : Type*} [CommRing E]
    (A : Finset E) (q : ℕ) :
    ∀ k i : ℕ, A.card < k + i →
      (((∏ a ∈ A, (Polynomial.C (Polynomial.X - Polynomial.C a) +
        Polynomial.C (Polynomial.C (a ^ q)) * Polynomial.X) :
          Polynomial (Polynomial E))).coeff k).coeff i = 0 := by
  classical
  induction A using Finset.induction_on with
  | empty =>
    intro k i hki
    rw [Finset.prod_empty]
    rcases k with _ | k
    · rw [Finset.card_empty] at hki
      rw [Polynomial.coeff_one, ite_eq_left rfl, Polynomial.coeff_one,
        ite_eq_right (by omega : i ≠ 0)]
    · rw [Polynomial.coeff_one, ite_eq_right (Nat.succ_ne_zero k), Polynomial.coeff_zero]
  | @insert a s ha ih =>
    intro k i hki
    rw [Finset.card_insert_of_notMem ha] at hki
    rw [Finset.prod_insert ha]
    set Q : Polynomial (Polynomial E) :=
      ∏ b ∈ s, (Polynomial.C (Polynomial.X - Polynomial.C b) +
        Polynomial.C (Polynomial.C (b ^ q)) * Polynomial.X)
    rw [right_distrib, Polynomial.coeff_add, Polynomial.coeff_C_mul, mul_assoc,
      Polynomial.coeff_C_mul, Polynomial.coeff_add, sub_mul, Polynomial.coeff_sub,
      Polynomial.coeff_C_mul, Polynomial.coeff_C_mul]
    have h1 : ((Polynomial.X : Polynomial E) * Q.coeff k).coeff i = 0 := by
      rcases i with _ | i'
      · rw [Polynomial.coeff_X_mul_zero]
      · rw [Polynomial.coeff_X_mul]
        exact ih k i' (by omega)
    have h2 : (Q.coeff k).coeff i = 0 := ih k i (by omega)
    have h3 : ((Polynomial.X * Q).coeff k).coeff i = 0 := by
      rcases k with _ | k'
      · rw [Polynomial.coeff_X_mul_zero, Polynomial.coeff_zero]
      · rw [Polynomial.coeff_X_mul]
        exact ih k' i (by omega)
    rw [h1, h2, h3]
    ring

/-- Monomial formula for the `T ^ m`-coefficient of `(C X - C (X ^ q) * T) ^ i` in
`Polynomial (Polynomial E)`. -/
theorem coeff_sub_X_pow_mul_X_pow {E : Type*} [CommRing E] (q i m : ℕ) :
    (((Polynomial.C (Polynomial.X : Polynomial E) -
      Polynomial.C ((Polynomial.X : Polynomial E) ^ q) * Polynomial.X) ^ i :
        Polynomial (Polynomial E))).coeff m =
      Polynomial.C ((-1 : E) ^ m * (i.choose m : E)) *
        (Polynomial.X : Polynomial E) ^ (i - m + q * m) := by
  induction i generalizing m with
  | zero =>
    rw [pow_zero]
    rcases m with _ | m
    · simp
    · rw [Nat.choose_zero_succ, Nat.cast_zero, mul_zero, map_zero, zero_mul]
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (by simp)
  | succ i ih =>
    rw [pow_succ', sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul, mul_assoc,
      Polynomial.coeff_C_mul]
    rcases m with _ | m'
    · rw [Polynomial.coeff_X_mul_zero, mul_zero, sub_zero, ih 0]
      simp [← pow_succ']
    · rw [Polynomial.coeff_X_mul, ih (m' + 1), ih m']
      by_cases hlt : i < m'
      · have h1 : i.choose (m' + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
        have h2 : i.choose m' = 0 := Nat.choose_eq_zero_of_lt hlt
        have h3 : (i + 1).choose (m' + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
        simp [h1, h2, h3]
      · push Not at hlt
        have hX1 : (Polynomial.X : Polynomial E) *
            (Polynomial.C ((-1 : E) ^ (m' + 1) * (i.choose (m' + 1) : E)) *
              (Polynomial.X : Polynomial E) ^ (i - (m' + 1) + q * (m' + 1))) =
            Polynomial.C ((-1 : E) ^ (m' + 1) * (i.choose (m' + 1) : E)) *
              (Polynomial.X : Polynomial E) ^ (i - m' + q * (m' + 1)) := by
          by_cases heq : m' = i
          · subst heq
            simp
          · calc (Polynomial.X : Polynomial E) *
                (Polynomial.C ((-1 : E) ^ (m' + 1) * (i.choose (m' + 1) : E)) *
                  (Polynomial.X : Polynomial E) ^ (i - (m' + 1) + q * (m' + 1)))
              = Polynomial.C ((-1 : E) ^ (m' + 1) * (i.choose (m' + 1) : E)) *
                  ((Polynomial.X : Polynomial E) *
                    (Polynomial.X : Polynomial E) ^ (i - (m' + 1) + q * (m' + 1))) := by ring
              _ = Polynomial.C ((-1 : E) ^ (m' + 1) * (i.choose (m' + 1) : E)) *
                    (Polynomial.X : Polynomial E) ^ (i - m' + q * (m' + 1)) := by
                  rw [← pow_succ']
                  congr 2
                  omega
        have hX2 : ((Polynomial.X : Polynomial E) ^ q) *
            (Polynomial.C ((-1 : E) ^ m' * (i.choose m' : E)) *
              (Polynomial.X : Polynomial E) ^ (i - m' + q * m')) =
            Polynomial.C ((-1 : E) ^ m' * (i.choose m' : E)) *
              (Polynomial.X : Polynomial E) ^ (i - m' + q * (m' + 1)) := by
          calc ((Polynomial.X : Polynomial E) ^ q) *
              (Polynomial.C ((-1 : E) ^ m' * (i.choose m' : E)) *
                (Polynomial.X : Polynomial E) ^ (i - m' + q * m'))
            = Polynomial.C ((-1 : E) ^ m' * (i.choose m' : E)) *
                ((Polynomial.X : Polynomial E) ^ q *
                  (Polynomial.X : Polynomial E) ^ (i - m' + q * m')) := by ring
            _ = Polynomial.C ((-1 : E) ^ m' * (i.choose m' : E)) *
                  (Polynomial.X : Polynomial E) ^ (i - m' + q * (m' + 1)) := by
                rw [← pow_add]
                congr 2
                ring
        rw [hX1, hX2, ← sub_mul, ← Polynomial.C_sub, Nat.succ_sub_succ_eq_sub,
          Nat.choose_succ_succ, Nat.cast_add]
        congr 2
        rw [pow_succ]
        ring

/-- Evaluation at `x` of the derivative of `∏ a ∈ A, (X - C a)` equals the sum over `a ∈ A` of
`∏ b ∈ A.erase a, (x - b)`. -/
theorem eval_derivative_prod_X_sub_C {E : Type*} [CommRing E] [DecidableEq E]
    (A : Finset E) (x : E) :
    (Polynomial.derivative (∏ a ∈ A, (Polynomial.X - Polynomial.C a))).eval x =
      ∑ a ∈ A, ∏ b ∈ A.erase a, (x - b) := by
  induction A using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Polynomial.derivative_mul, Polynomial.derivative_sub,
      Polynomial.derivative_X, Polynomial.derivative_C, sub_zero, one_mul,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C, ih, Finset.sum_insert ha, Finset.erase_insert ha,
      Polynomial.eval_prod]
    have h1 : ∏ b ∈ s, (Polynomial.X - Polynomial.C b).eval x = ∏ b ∈ s, (x - b) :=
      Finset.prod_congr rfl fun b _ ↦ by simp
    rw [h1]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b hb ↦ ?_
    have hba : b ≠ a := fun h ↦ ha (h ▸ hb)
    have herase : (insert a s).erase b = insert a (s.erase b) := by
      ext c
      simp only [Finset.mem_erase, Finset.mem_insert]
      exact ⟨fun ⟨hcb, hca⟩ ↦ hca.elim (fun h1 ↦ Or.inl h1) (fun h2 ↦ Or.inr ⟨hcb, h2⟩),
        fun h ↦ h.elim (fun h1 ↦ ⟨h1 ▸ hba.symm, Or.inl h1⟩)
          (fun ⟨hcb, hcs⟩ ↦ ⟨hcb, Or.inr hcs⟩)⟩
    rw [herase, Finset.prod_insert (fun h ↦ ha (Finset.mem_of_mem_erase h))]

/-- If `(g a).natDegree ≤ d` for every `a ∈ s`, then the `T ^ k`-coefficient of
`∏ a ∈ s, (1 - C (g a) * T)` has degree at most `k * d`. -/
theorem natDegree_coeff_prod_one_sub_le {E : Type*} [CommRing E]
    (s : Finset E) (g : E → Polynomial E) (d : ℕ)
    (hg : ∀ a ∈ s, (g a).natDegree ≤ d) :
    ∀ k : ℕ,
      (((∏ a ∈ s, (1 - Polynomial.C (g a) * Polynomial.X)) :
        Polynomial (Polynomial E)).coeff k).natDegree ≤ k * d := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro k
    rw [Finset.prod_empty]
    rcases k with _ | k
    · simp
    · rw [Polynomial.coeff_one, ite_eq_right (Nat.succ_ne_zero k), Polynomial.natDegree_zero]
      exact Nat.zero_le _
  | @insert a t ha ih =>
    intro k
    rw [Finset.prod_insert ha]
    set Q : Polynomial (Polynomial E) := ∏ b ∈ t, (1 - Polynomial.C (g b) * Polynomial.X)
    have ih' := ih (fun b hb ↦ hg b (Finset.mem_insert_of_mem hb))
    have hga : (g a).natDegree ≤ d := hg a (Finset.mem_insert_self a t)
    rw [sub_mul, one_mul, mul_assoc, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
    rcases k with _ | k'
    · rw [Polynomial.coeff_X_mul_zero, mul_zero, sub_zero]
      exact ih' 0
    · rw [Polynomial.coeff_X_mul]
      refine (Polynomial.natDegree_sub_le _ _).trans (max_le (ih' (k' + 1)) ?_)
      refine Polynomial.natDegree_mul_le.trans ?_
      calc (g a).natDegree + (Q.coeff k').natDegree
          ≤ d + k' * d := Nat.add_le_add hga (ih' k')
        _ = (k' + 1) * d := by ring

/-- For `1 ≤ k ≤ q`, the `X ^ k`-coefficient of `(1 - X ^ (q + 1)) ^ m` vanishes. -/
theorem coeff_one_sub_X_pow_pow_eq_zero {E : Type*} [CommRing E]
    {q m k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ q) :
    (((1 - (Polynomial.X : Polynomial E) ^ (q + 1)) ^ m : Polynomial E)).coeff k = 0 := by
  have hexp : ((1 - (Polynomial.X : Polynomial E) ^ (q + 1)) ^ m : Polynomial E) =
      Polynomial.expand E (q + 1) ((1 - Polynomial.X) ^ m) := by
    rw [map_pow, map_sub, map_one, Polynomial.expand_X]
  rw [hexp, Polynomial.coeff_expand (by omega : 0 < q + 1),
    ite_eq_right (Nat.not_dvd_of_pos_of_lt hk1 (by omega))]

/-- Every polynomial `p` over a semiring `R` equals the finite sum of `C (p.coeff i) * X ^ i` over
`Finset.range (p.natDegree + 1)`. -/
theorem eq_sum_range_C_mul_X_pow {R : Type*} [Semiring R] (p : Polynomial R) :
    p = ∑ i ∈ Finset.range (p.natDegree + 1), Polynomial.C (p.coeff i) * Polynomial.X ^ i := by
  ext m : 2
  rw [Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_C_mul_X_pow]
  by_cases hm : m ∈ Finset.range (p.natDegree + 1)
  · rw [Finset.sum_eq_single m (fun b _ hbm ↦ ite_eq_right hbm.symm)
      (fun h' ↦ absurd hm h'), ite_eq_left rfl]
  · rw [Finset.sum_eq_zero (fun b hb ↦ ite_eq_right fun hmb : m = b ↦ hm (hmb ▸ hb))]
    rw [Finset.mem_range, not_lt] at hm
    exact Polynomial.coeff_eq_zero_of_natDegree_lt hm

end PolynomialDivisibilityAndBivariate

end PaperLib.Projectivization
