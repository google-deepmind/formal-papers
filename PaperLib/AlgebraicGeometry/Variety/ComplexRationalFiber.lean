/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.Variety.RationalFiberDim

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
import TauCeti.RingTheory.KrullDimension.FiniteType
import TauCeti.Topology.Algebra.MvPolynomial.ZeroLocus

/-!
# Euclidean Non-Isolation of Complex Rational Fibers under Jacobian Rank Deficiency

This module proves Euclidean non-isolation of points on 1-dimensional complex affine curves and on
fibers of complex rational maps `x ↦ (num i (x) / den(x))ᵢ` whenever the quotient-rule numerator
Jacobian `MvPolynomial.rationalNumJacobiAt` has rank strictly below `Fintype.card σ` at every
regular point (`eval x den ≠ 0`), proved unconditionally under standard Lean axioms:

1. **Euclidean non-isolation on 1-dimensional complex curves**:
   Any point `x₀ ∈ MvPolynomial.zeroLocus ℂ p` on a 1-dimensional irreducible affine curve
   (`p` prime with `ringKrullDim (MvPolynomial σ ℂ ⧸ p) = 1`) is non-isolated in `σ → ℂ`
   (`MvPolynomial.exists_ne_norm_sub_lt_of_ringKrullDim_quotient_eq_one`).
2. **Main theorem and `Fin 2` witnesses**:
   Combining `MvPolynomial.exists_isPrime_lt_vanishingIdeal_singleton_ringKrullDim_eq_one` and
   curve non-isolation yields non-isolation in the rational fiber at every regular point `x₀`
   (`MvPolynomial.exists_ne_norm_sub_lt_eval_div_eq_of_rank_rationalNumJacobiAt_lt`), illustrated
   on `![X 0 * X 1, C 0]` with `den = 1` and shown sharp on `![X 0, X 1]` with `den = 1`.

## Main results

* `MvPolynomial.exists_ne_norm_sub_lt_of_ringKrullDim_quotient_eq_one`: Euclidean non-isolation
  on 1-dimensional complex affine varieties.
* `MvPolynomial.exists_ne_norm_sub_lt_eval_div_eq_of_rank_rationalNumJacobiAt_lt`: main rational
  fiber non-isolation theorem under Jacobian rank deficiency.
* `MvPolynomial.complex_fiber_nonIsolation_fin_two_witness`: positive `Fin 2` witness on
  `![X 0 * X 1, C 0]`, `den = 1`.
* `MvPolynomial.complex_fiber_rank_sharpness_fin_two_witness`: sharpness witness on
  `![X 0, X 1]`, `den = 1`.

## References

* [M. F. Atiyah and I. G. Macdonald, *Introduction to commutative algebra*][atiyah-macdonald]
  (1969), Addison-Wesley Publishing Co., Reading, Mass.-London-Don Mills, Ont, Ch. 5 & Ch. 11,
  MR242802.
* [H. Matsumura, *Commutative Ring Theory*][matsumura1987] (1987), Cambridge University Press, §§5,
  9, 13, 33, doi:10.1017/cbo9781139171762, ISBN 9781139171762.
* [D. Eisenbud, *Commutative algebra*][Eisenbud1995] (1995), Graduate Texts in Mathematics 150, Ch.
  13, doi:10.1007/978-1-4612-5350-1, ISBN 978-0-387-94268-1.
* Antoine Legat, Julien M. Hendrickx, *Path-Based Conditions for Local Network Identifiability
  -- Full Version*, arXiv:2110.00126 (2021) (source licensed under CC BY 4.0).

## Tags

complex algebraic curve, rational map, Jacobian rank, Euclidean non-isolation, Krull dimension
-/

public section

open Filter Topology

namespace MvPolynomial

section Step3CurveNonIsolation

private lemma exists_poly_algHom_injective_isIntegral_of_krullDim_eq_one
    {R : Type*} [CommRing R] [IsDomain R] [Algebra ℂ R] [Algebra.FiniteType ℂ R]
    (hdim : ringKrullDim R = 1) (evR : R →ₐ[ℂ] ℂ) :
    ∃ t : R, evR t = 0 ∧ t ≠ 0 ∧
      Function.Injective (Polynomial.aeval t : Polynomial ℂ →ₐ[ℂ] R) ∧
      (Polynomial.aeval t : Polynomial ℂ →ₐ[ℂ] R).toRingHom.IsIntegral := by
  obtain ⟨s, g, hinj, hint⟩ := exists_integral_inj_algHom_of_fg ℂ R
  have hs := TauCeti.ringKrullDim_eq_of_injective_of_isIntegral_mvPolynomial g.toRingHom hinj hint
  rw [hdim, Nat.card_eq_fintype_card, Fintype.card_fin] at hs
  have hs1 : s = 1 := Nat.cast_injective (WithBot.coe_injective hs.symm)
  subst hs1
  let e : MvPolynomial (Fin 1) ℂ ≃ₐ[ℂ] Polynomial ℂ := MvPolynomial.uniqueAlgEquiv ℂ (Fin 1)
  let g₁ : Polynomial ℂ →ₐ[ℂ] R := g.comp e.symm.toAlgHom
  have hg₁_inj : Function.Injective g₁ := hinj.comp e.symm.injective
  have hg₁_int : g₁.toRingHom.IsIntegral :=
    (RingHom.isIntegral_of_surjective _ e.symm.surjective).trans _ _ hint
  let c₀ : ℂ := evR (g₁ Polynomial.X)
  let shift : Polynomial ℂ ≃ₐ[ℂ] Polynomial ℂ :=
    AlgEquiv.ofAlgHom
      (Polynomial.aeval (Polynomial.X - Polynomial.C c₀))
      (Polynomial.aeval (Polynomial.X + Polynomial.C c₀))
      (Polynomial.algHom_ext (by simp))
      (Polynomial.algHom_ext (by simp))
  let t : R := g₁ (Polynomial.X - Polynomial.C c₀)
  have hcomp : (Polynomial.aeval t : Polynomial ℂ →ₐ[ℂ] R) = g₁.comp shift.toAlgHom :=
    Polynomial.algHom_ext (by simp [t, shift])
  refine ⟨t, ?_, ?_, ?_, ?_⟩
  · have hcc : g₁ (Polynomial.C c₀) = algebraMap ℂ R c₀ := g₁.commutes c₀
    simp [t, c₀, map_sub, hcc]
  · intro ht0
    have hinj' : Function.Injective (g₁.comp shift.toAlgHom) := hg₁_inj.comp shift.injective
    have hX : Polynomial.X = (0 : Polynomial ℂ) := hinj' (by simpa [← hcomp] using ht0)
    exact Polynomial.X_ne_zero hX
  · rw [hcomp]
    exact hg₁_inj.comp shift.injective
  · rw [hcomp]
    exact (RingHom.isIntegral_of_surjective _ shift.surjective).trans _ _ hg₁_int

private lemma mem_minimalPrimes_and_isMaximal_of_krullDim_eq_one
    {R : Type*} [CommRing R] [IsDomain R] (hdim : ringKrullDim R = 1)
    {t : R} (ht : t ≠ 0) {n : Ideal R} (hn : n.IsPrime) (htn : t ∈ n) :
    n ∈ (Ideal.span {t}).minimalPrimes ∧ n.IsMaximal := by
  have hno_chain : ∀ {q₁ q₂ : Ideal R}, q₁.IsPrime → q₂.IsPrime → ⊥ < q₁ → q₁ < q₂ → False := by
    intro q₁ q₂ hq₁ hq₂ h01 h12
    let l : LTSeries (PrimeSpectrum R) :=
      { length := 2
        toFun := ![⟨⊥, Ideal.isPrime_bot⟩, ⟨q₁, hq₁⟩, ⟨q₂, hq₂⟩]
        step := fun i ↦ by
          fin_cases i
          · exact h01
          · exact h12 }
    have hle : (2 : WithBot ℕ∞) ≤ ringKrullDim R := Order.LTSeries.length_le_krullDim l
    norm_num [hdim] at hle
  constructor
  · refine ⟨⟨hn, Ideal.span_le.mpr (Set.singleton_subset_iff.mpr htn)⟩,
      fun q ⟨hq, hqt⟩ hqn ↦ ?_⟩
    by_contra hne
    have hlt : q < n := lt_of_le_of_ne hqn fun h ↦ hne (le_of_eq h.symm)
    have h0q : ⊥ < q := bot_lt_iff_ne_bot.mpr fun h0 ↦ ht <| by
      have htq : t ∈ q := hqt (Ideal.mem_span_singleton_self t)
      rwa [h0, Ideal.mem_bot] at htq
    exact hno_chain hq hn h0q hlt
  · obtain ⟨M, hM, hnM⟩ := Ideal.exists_le_maximal n hn.ne_top
    have h0n : ⊥ < n := bot_lt_iff_ne_bot.mpr fun h0 ↦ ht (by rwa [h0, Ideal.mem_bot] at htn)
    by_cases heq : n = M
    · exact heq ▸ hM
    · exact False.elim (hno_chain hn hM.isPrime h0n (lt_of_le_of_ne hnM heq))

private lemma exists_mem_maximal_sub_one_mem_minimalPrimes
    {R : Type*} [CommRing R] [IsDomain R] [IsNoetherianRing R]
    (hdim : ringKrullDim R = 1) {t : R} (ht : t ≠ 0)
    {m : Ideal R} (hm : m.IsMaximal) (htm : t ∈ m) :
    ∃ w ∈ m, ∀ n ∈ (Ideal.span {t}).minimalPrimes, n ≠ m → w - 1 ∈ n := by
  classical
  let ι_min := {n : Ideal R // n ∈ (Ideal.span {t}).minimalPrimes}
  have : Finite ι_min := ((Ideal.span {t}).finite_minimalPrimes_of_isNoetherianRing).to_subtype
  let : Fintype ι_min := Fintype.ofFinite ι_min
  have hmax_all : ∀ i : ι_min, i.val.IsMaximal := fun i ↦
    (mem_minimalPrimes_and_isMaximal_of_krullDim_eq_one hdim ht i.property.1.1
      (i.property.1.2 (Ideal.mem_span_singleton_self t))).2
  have hpair : Pairwise fun i j : ι_min ↦ IsCoprime i.val j.val := by
    intro i j hij
    rw [Ideal.isCoprime_iff_sup_eq]
    by_contra hne_top
    have hsup1 : i.val = i.val ⊔ j.val := (hmax_all i).eq_of_le hne_top le_sup_left
    have hj_le : j.val ≤ i.val := hsup1 ▸ le_sup_right
    have hji : j.val = i.val := (hmax_all j).eq_of_le (hmax_all i).ne_top hj_le
    exact hij (Subtype.ext hji.symm)
  let e := Ideal.quotientInfRingEquivPiQuotient (fun i : ι_min ↦ i.val) hpair
  let target : ∀ i : ι_min, R ⧸ i.val := fun i ↦ if i.val = m then 0 else 1
  obtain ⟨w, hw⟩ := Ideal.Quotient.mk_surjective (e.symm target)
  have hm_min : m ∈ (Ideal.span {t}).minimalPrimes :=
    (mem_minimalPrimes_and_isMaximal_of_krullDim_eq_one hdim ht hm.isPrime htm).1
  have hquot : ∀ i : ι_min, Ideal.Quotient.mk i.val w = target i := fun i ↦ by
    have h1 := congrFun (congrArg e hw) i
    rw [Ideal.quotientInfRingEquivPiQuotient_mk_apply, e.apply_symm_apply] at h1
    exact h1
  refine ⟨w, ?_, fun n hn hne ↦ ?_⟩
  · have h0 := hquot ⟨m, hm_min⟩
    simp only [target, ↓reduceIte] at h0
    exact Ideal.Quotient.eq_zero_iff_mem.mp h0
  · have h1 := hquot ⟨n, hn⟩
    have hif : target ⟨n, hn⟩ = 1 := by simp only [target, hne, ↓reduceIte]
    rw [hif] at h1
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one, h1, sub_self]

private lemma norm_le_of_monic_eval_eq_zero (P : Polynomial (Polynomial ℂ)) (hP : P.Monic)
    {c z : ℂ} (hc : ‖c‖ ≤ 1) (hz : (P.map (Polynomial.evalRingHom c)).eval z = 0) :
    ‖z‖ ≤ 1 + ∑ l ∈ Finset.range P.natDegree,
      ∑ m ∈ (P.coeff l).support, ‖(P.coeff l).coeff m‖ := by
  set Q := P.map (Polynomial.evalRingHom c)
  have hQ_monic : Q.Monic := hP.map _
  have hQ_deg : Q.natDegree = P.natDegree := hP.natDegree_map _
  have hcoeff : ∀ l, ‖Q.coeff l‖ ≤ ∑ m ∈ (P.coeff l).support, ‖(P.coeff l).coeff m‖ := fun l ↦ by
    rw [Polynomial.coeff_map, Polynomial.coe_evalRingHom, Polynomial.eval_eq_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ ↦ ?_)
    rw [norm_mul, norm_pow]
    exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hc)
  by_cases hz1 : ‖z‖ ≤ 1
  · exact hz1.trans (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ norm_nonneg _))
  · push Not at hz1
    have hdeg_pos : 0 < Q.natDegree := by
      by_contra h0
      have hQ1 : Q = 1 := Polynomial.eq_one_of_monic_natDegree_zero hQ_monic (by omega)
      rw [hQ1, Polynomial.eval_one] at hz
      exact one_ne_zero hz
    have hpow_eq : z ^ Q.natDegree = -∑ l ∈ Finset.range Q.natDegree, Q.coeff l * z ^ l := by
      have hsum := Polynomial.eval_eq_sum_range (p := Q) z
      rw [Finset.sum_range_succ, ← Polynomial.leadingCoeff, hQ_monic.leadingCoeff,
        one_mul] at hsum
      exact eq_neg_of_add_eq_zero_right (hsum.symm.trans hz)
    have hnorm_pow : ‖z‖ ^ Q.natDegree ≤
        (∑ l ∈ Finset.range Q.natDegree, ‖Q.coeff l‖) * ‖z‖ ^ (Q.natDegree - 1) := by
      calc
        ‖z‖ ^ Q.natDegree = ‖z ^ Q.natDegree‖ := (norm_pow z Q.natDegree).symm
        _ = ‖∑ l ∈ Finset.range Q.natDegree, Q.coeff l * z ^ l‖ := by rw [hpow_eq, norm_neg]
        _ ≤ ∑ l ∈ Finset.range Q.natDegree, ‖Q.coeff l‖ * ‖z‖ ^ l :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ ↦ by rw [norm_mul, norm_pow])
        _ ≤ ∑ l ∈ Finset.range Q.natDegree, ‖Q.coeff l‖ * ‖z‖ ^ (Q.natDegree - 1) := by
          refine Finset.sum_le_sum fun l hl ↦ mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
          exact pow_le_pow_right₀ hz1.le (Nat.le_sub_one_of_lt (Finset.mem_range.mp hl))
        _ = (∑ l ∈ Finset.range Q.natDegree, ‖Q.coeff l‖) * ‖z‖ ^ (Q.natDegree - 1) :=
          (Finset.sum_mul _ _ _).symm
    have hpow_pos : 0 < ‖z‖ ^ (Q.natDegree - 1) := pow_pos (zero_lt_one.trans hz1) _
    have hmul_le : ‖z‖ * ‖z‖ ^ (Q.natDegree - 1) ≤
        (∑ l ∈ Finset.range Q.natDegree, ‖Q.coeff l‖) * ‖z‖ ^ (Q.natDegree - 1) := by
      simpa [← pow_succ', Nat.sub_add_cancel hdeg_pos] using hnorm_pow
    have hle_sum : ‖z‖ ≤ ∑ l ∈ Finset.range Q.natDegree, ‖Q.coeff l‖ :=
      le_of_mul_le_mul_right hmul_le hpow_pos
    refine hle_sum.trans ((Finset.sum_le_sum fun l _ ↦ hcoeff l).trans ?_)
    rw [hQ_deg]
    exact le_add_of_nonneg_left zero_le_one

private lemma pow_card_le_prod_map_norm (s : Multiset ℂ) (ζ : ℂ)
    (hmin : ∀ a ∈ s, ‖ζ‖ ≤ ‖a‖) :
    ‖ζ‖ ^ s.card ≤ (s.map fun z : ℂ ↦ ‖z‖).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons a s ih =>
    rw [Multiset.card_cons, pow_succ', Multiset.map_cons, Multiset.prod_cons]
    exact mul_le_mul (hmin a (Multiset.mem_cons_self a s))
      (ih fun z hz ↦ hmin z (Multiset.mem_cons_of_mem hz))
      (pow_nonneg (norm_nonneg _) _) (norm_nonneg _)

private lemma exists_roots_tendsto_zero (F : Polynomial (Polynomial ℂ)) (hF : F.Monic)
    (hdeg : 0 < F.natDegree) (hF0 : (F.coeff 0).eval 0 = 0) :
    ∃ ζ : ℕ → ℂ,
      (∀ k : ℕ, (F.map (Polynomial.evalRingHom (1 / ((k : ℂ) + 1)))).eval (ζ k) = 0) ∧
      Tendsto ζ atTop (𝓝 0) := by
  let c : ℕ → ℂ := fun k ↦ 1 / ((k : ℂ) + 1)
  let Fk : ℕ → Polynomial ℂ := fun k ↦ F.map (Polynomial.evalRingHom (c k))
  have hFk_monic : ∀ k, (Fk k).Monic := fun k ↦ hF.map _
  have hFk_deg : ∀ k, (Fk k).natDegree = F.natDegree := fun k ↦ hF.natDegree_map _
  have hex_root : ∀ k : ℕ, ∃ ζ : ℂ, (Fk k).eval ζ = 0 ∧
      ‖ζ‖ ^ F.natDegree ≤ ‖(F.coeff 0).eval (c k)‖ := fun k ↦ by
    have hsp : (Fk k).Splits := IsAlgClosed.splits (Fk k)
    have hcard : (Fk k).roots.card = F.natDegree := by
      rw [← hsp.natDegree_eq_card_roots, hFk_deg]
    have hne : (Fk k).roots.toFinset.Nonempty := by
      rw [← Finset.ne_empty_iff_nonempty]
      intro h0
      have hrc : (Fk k).roots = 0 := Multiset.toFinset_eq_empty.mp h0
      rw [hrc, Multiset.card_zero] at hcard
      omega
    obtain ⟨ζ, hζ_mem, hζ_min⟩ :=
      Finset.exists_min_image (Fk k).roots.toFinset (fun z : ℂ ↦ ‖z‖) hne
    have hζ_root : (Fk k).eval ζ = 0 := by
      rw [← Polynomial.IsRoot.def, ← Polynomial.mem_roots (hFk_monic k).ne_zero]
      exact Multiset.mem_toFinset.mp hζ_mem
    have hev0 := hsp.eval_eq_prod_roots_of_monic (hFk_monic k) 0
    simp only [zero_sub] at hev0
    have hnorm0 : ‖(Fk k).eval 0‖ = ((Fk k).roots.map fun z : ℂ ↦ ‖z‖).prod := by
      simp only [hev0, Multiset.norm_prod, Multiset.map_map, Function.comp_def, norm_neg]
    have hle_prod := pow_card_le_prod_map_norm (Fk k).roots ζ
      (fun a ha ↦ hζ_min a (Multiset.mem_toFinset.mpr ha))
    rw [hcard, ← hnorm0] at hle_prod
    have hFk0 : (Fk k).eval 0 = (F.coeff 0).eval (c k) := by
      simp [Fk, Polynomial.eval_map, Polynomial.eval₂_at_zero]
    exact ⟨ζ, hζ_root, hFk0 ▸ hle_prod⟩
  choose ζ hζ_root hζ_bd using hex_root
  have hc_tend : Tendsto c atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hζ_tend : Tendsto ζ atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero, Metric.tendsto_atTop]
    intro δ hδ
    have hval_tend : Tendsto (fun k ↦ ‖(F.coeff 0).eval (c k)‖) atTop (𝓝 0) := by
      have hcont : Continuous (fun z : ℂ ↦ ‖(F.coeff 0).eval z‖) :=
        (F.coeff 0).continuous.norm
      simpa [Function.comp_def, hF0] using hcont.continuousAt.tendsto.comp hc_tend
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hval_tend (δ ^ F.natDegree) (pow_pos hδ _)
    refine ⟨N, fun k hk ↦ ?_⟩
    have hk_lt : ‖(F.coeff 0).eval (c k)‖ < δ ^ F.natDegree := by
      simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg _)] using hN k hk
    have hpow_lt : ‖ζ k‖ ^ F.natDegree < δ ^ F.natDegree := (hζ_bd k).trans_lt hk_lt
    have hlt : ‖ζ k‖ < δ := lt_of_pow_lt_pow_left₀ F.natDegree hδ.le hpow_lt
    simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg _)] using hlt
  exact ⟨ζ, hζ_root, hζ_tend⟩

private lemma exists_point_eval_eq_of_minpoly {σ : Type*} [Finite σ]
    (p : Ideal (MvPolynomial σ ℂ)) [p.IsPrime] (t w : MvPolynomial σ ℂ ⧸ p)
    (hι_inj : Function.Injective (Polynomial.aeval t : Polynomial ℂ →ₐ[ℂ] MvPolynomial σ ℂ ⧸ p))
    (hι_int : (Polynomial.aeval t : Polynomial ℂ →ₐ[ℂ] MvPolynomial σ ℂ ⧸ p).toRingHom.IsIntegral)
    (c ζ : ℂ) (hroot :
      let _ : Algebra (Polynomial ℂ) (MvPolynomial σ ℂ ⧸ p) :=
        (Polynomial.aeval t : Polynomial ℂ →ₐ[ℂ] _).toRingHom.toAlgebra
      ((minpoly (Polynomial ℂ) w).map (Polynomial.evalRingHom c)).eval ζ = 0) :
    ∃ xk ∈ MvPolynomial.zeroLocus ℂ p,
      (∀ q : MvPolynomial σ ℂ, Ideal.Quotient.mk p q = t → eval xk q = c) ∧
      (∀ q : MvPolynomial σ ℂ, Ideal.Quotient.mk p q = w → eval xk q = ζ) := by
  classical
  let R := MvPolynomial σ ℂ ⧸ p
  have : IsDomain R := (Ideal.Quotient.isDomain_iff_prime p).mpr ‹_›
  let ι_t : Polynomial ℂ →ₐ[ℂ] R := Polynomial.aeval t
  let : Algebra (Polynomial ℂ) R := ι_t.toRingHom.toAlgebra
  have : IsScalarTower ℂ (Polynomial ℂ) R := IsScalarTower.of_algebraMap_eq fun z ↦ by
    change algebraMap ℂ R z = ι_t (Polynomial.C z)
    simp [ι_t]
  have : FaithfulSMul (Polynomial ℂ) R :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 hι_inj
  have : Algebra.IsIntegral (Polynomial ℂ) R := ⟨hι_int⟩
  let F : Polynomial (Polynomial ℂ) := minpoly (Polynomial ℂ) w
  have hw_int : IsIntegral (Polynomial ℂ) w := Algebra.IsIntegral.isIntegral w
  let S₀ := Algebra.adjoin (Polynomial ℂ) ({w} : Set R)
  have : Algebra.IsIntegral S₀ R := Algebra.IsIntegral.tower_top (Polynomial ℂ)
  have : FaithfulSMul S₀ R :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 Subtype.val_injective
  let eqv_S₀ : AdjoinRoot F ≃ₐ[Polynomial ℂ] S₀ := minpoly.equivAdjoin hw_int
  let ψ_adj : AdjoinRoot F →+* ℂ :=
    AdjoinRoot.lift (Polynomial.aeval c).toRingHom ζ (by
      have h1 : F.eval₂ (Polynomial.aeval c).toRingHom ζ =
          (F.map (Polynomial.evalRingHom c)).eval ζ := by
        simp [Polynomial.eval_map]
      exact h1.trans hroot)
  let ψ : S₀ →+* ℂ := ψ_adj.comp (eqv_S₀.symm : S₀ →+* AdjoinRoot F)
  have hψ_poly : ∀ P : Polynomial ℂ, ψ (algebraMap (Polynomial ℂ) S₀ P) = P.eval c :=
    fun P ↦ by
      change ψ_adj (eqv_S₀.symm (algebraMap (Polynomial ℂ) S₀ P)) = P.eval c
      rw [AlgEquiv.commutes]
      change ψ_adj (AdjoinRoot.of F P) = P.eval c
      rw [AdjoinRoot.lift_of]
      simp
  have hψ_surj : Function.Surjective ψ := fun z ↦
    ⟨algebraMap ℂ S₀ z, by rw [IsScalarTower.algebraMap_apply ℂ (Polynomial ℂ) S₀, hψ_poly]; simp⟩
  let Qk : Ideal S₀ := RingHom.ker ψ
  have hQk_max : Qk.IsMaximal := RingHom.ker_isMaximal_of_surjective ψ hψ_surj
  obtain ⟨Mk, hMk_max, hMk_over⟩ :=
    Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := R) Qk
  let Mk_poly : Ideal (MvPolynomial σ ℂ) := Mk.comap (Ideal.Quotient.mk p)
  have hMk_poly_max : Mk_poly.IsMaximal :=
    Ideal.comap_isMaximal_of_surjective _ Ideal.Quotient.mk_surjective
  obtain ⟨xk, hxk⟩ := eq_vanishingIdeal_singleton_of_isMaximal ℂ hMk_poly_max
  have hmem_xk : xk ∈ MvPolynomial.zeroLocus ℂ p := by
    refine mem_zeroLocus_iff.mpr fun f hf ↦ ?_
    rw [← mem_vanishingIdeal_singleton_iff, ← hxk]
    refine Ideal.mem_comap.mpr ?_
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hf]
    exact Mk.zero_mem
  have hev_mk : ∀ r : MvPolynomial σ ℂ, ∀ z : ℂ,
      Ideal.Quotient.mk p r - algebraMap ℂ R z ∈ Mk → eval xk r = z := fun r z hr ↦ by
    have hr' : r - C z ∈ Mk_poly := by
      refine Ideal.mem_comap.mpr ?_
      rw [map_sub, ← MvPolynomial.algebraMap_eq, Ideal.Quotient.mk_algebraMap]
      exact hr
    rw [hxk, mem_vanishingIdeal_singleton_iff, map_sub, aeval_eq_eval] at hr'
    simpa [sub_eq_zero] using hr'
  refine ⟨xk, hmem_xk, fun q hq ↦ hev_mk q c ?_, fun q hq ↦ hev_mk q ζ ?_⟩
  · rw [hq]
    have ht_eq : (algebraMap (Polynomial ℂ) R Polynomial.X) = t := Polynomial.aeval_X t
    rw [← ht_eq]
    change algebraMap S₀ R (algebraMap (Polynomial ℂ) S₀ Polynomial.X -
        algebraMap ℂ S₀ c) ∈ Mk
    rw [← Ideal.mem_comap, ← Ideal.under_def, ← hMk_over.over]
    change ψ (algebraMap (Polynomial ℂ) S₀ Polynomial.X - algebraMap ℂ S₀ c) = 0
    rw [IsScalarTower.algebraMap_apply ℂ (Polynomial ℂ) S₀, RingHom.map_sub, hψ_poly, hψ_poly]
    simp
  · rw [hq]
    have hwS : w ∈ S₀ := Algebra.subset_adjoin (Set.mem_singleton w)
    change algebraMap S₀ R (⟨w, hwS⟩ - algebraMap ℂ S₀ ζ) ∈ Mk
    rw [← Ideal.mem_comap, ← Ideal.under_def, ← hMk_over.over]
    change ψ (⟨w, hwS⟩ - algebraMap ℂ S₀ ζ) = 0
    rw [IsScalarTower.algebraMap_apply ℂ (Polynomial ℂ) S₀, RingHom.map_sub, hψ_poly]
    have hrt : eqv_S₀ (AdjoinRoot.root F) = ⟨w, hwS⟩ := by
      have hpb := Algebra.adjoin.powerBasis'_gen hw_int
      have hpb' : ((AdjoinRoot.powerBasis' (minpoly.monic hw_int)).map eqv_S₀).gen =
          eqv_S₀ (AdjoinRoot.root F) := by
        rw [PowerBasis.map_gen, AdjoinRoot.powerBasis'_gen]
      exact hpb'.symm.trans hpb
    have h1 : ψ ⟨w, hwS⟩ = ζ := by
      rw [← hrt]
      change ψ_adj (eqv_S₀.symm (eqv_S₀ (AdjoinRoot.root F))) = ζ
      rw [eqv_S₀.symm_apply_apply]
      simp [ψ_adj]
    rw [h1, Polynomial.algebraMap_eq, Polynomial.eval_C, sub_self]

private noncomputable def evalQuot {σ : Type*} (p : Ideal (MvPolynomial σ ℂ))
    {x : σ → ℂ} (hx : x ∈ MvPolynomial.zeroLocus ℂ p) :
    (MvPolynomial σ ℂ ⧸ p) →ₐ[ℂ] ℂ :=
  Ideal.Quotient.liftₐ p (aeval x) fun f hf ↦ by
    simpa [aeval_eq_eval] using hx f hf

private lemma evalQuot_mk {σ : Type*} (p : Ideal (MvPolynomial σ ℂ))
    {x : σ → ℂ} (hx : x ∈ MvPolynomial.zeroLocus ℂ p) (f : MvPolynomial σ ℂ) :
    evalQuot p hx (Ideal.Quotient.mk p f) = eval x f := by
  change aeval x f = eval x f
  rw [aeval_eq_eval]

private lemma mem_ker_evalQuot_of_tendsto {σ : Type*} {p : Ideal (MvPolynomial σ ℂ)}
    {x_inf : σ → ℂ} (hx_inf : x_inf ∈ MvPolynomial.zeroLocus ℂ p)
    {x : ℕ → σ → ℂ} {φ : ℕ → ℕ} (hφ : Tendsto (x ∘ φ) atTop (𝓝 x_inf))
    {u : MvPolynomial σ ℂ ⧸ p} (qu : MvPolynomial σ ℂ) (hqu : Ideal.Quotient.mk p qu = u)
    {a : ℕ → ℂ} (ha : Tendsto (a ∘ φ) atTop (𝓝 0)) (hx_u : ∀ k, eval (x k) qu = a k) :
    u ∈ RingHom.ker (evalQuot p hx_inf).toRingHom := by
  change evalQuot p hx_inf u = 0
  rw [← hqu, evalQuot_mk]
  have hlim : Tendsto (fun k ↦ a (φ k)) atTop (𝓝 (eval x_inf qu)) := by
    have hcont := (continuous_eval_complex qu).continuousAt.tendsto.comp hφ
    simpa only [Function.comp_def, hx_u] using hcont
  exact tendsto_nhds_unique hlim ha

private lemma exists_closedBall_of_isIntegral_poly {σ : Type*} [Fintype σ]
    (p : Ideal (MvPolynomial σ ℂ)) (t : MvPolynomial σ ℂ ⧸ p)
    (hι_int : (Polynomial.aeval t : Polynomial ℂ →ₐ[ℂ] MvPolynomial σ ℂ ⧸ p).toRingHom.IsIntegral)
    (qt : MvPolynomial σ ℂ) (hqt : Ideal.Quotient.mk p qt = t)
    (x : ℕ → σ → ℂ) (hx_locus : ∀ k : ℕ, x k ∈ MvPolynomial.zeroLocus ℂ p)
    (c : ℕ → ℂ) (hc_norm : ∀ k : ℕ, ‖c k‖ ≤ 1)
    (hx_t : ∀ k : ℕ, eval (x k) qt = c k) :
    ∃ R_max : ℝ, ∀ k : ℕ, x k ∈ Metric.closedBall (0 : σ → ℂ) R_max := by
  let R := MvPolynomial σ ℂ ⧸ p
  let ι_t : Polynomial ℂ →ₐ[ℂ] R := Polynomial.aeval t
  let : Algebra (Polynomial ℂ) R := ι_t.toRingHom.toAlgebra
  have : Algebra.IsIntegral (Polynomial ℂ) R := ⟨hι_int⟩
  have hex_P : ∀ j : σ, ∃ Pj : Polynomial (Polynomial ℂ), Pj.Monic ∧
      Polynomial.aeval (Ideal.Quotient.mk p (X j)) Pj = 0 := fun j ↦
    Algebra.IsIntegral.isIntegral (Ideal.Quotient.mk p (X j))
  choose Pj hPj_monic hPj_ev using hex_P
  let Bnd : σ → ℝ := fun j ↦ 1 + ∑ l ∈ Finset.range (Pj j).natDegree,
    ∑ m ∈ ((Pj j).coeff l).support, ‖((Pj j).coeff l).coeff m‖
  have hBnd_nonneg : ∀ j : σ, 0 ≤ Bnd j := fun j ↦
    add_nonneg zero_le_one (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
  let R_max : ℝ := 1 + ∑ j : σ, Bnd j
  have hR_nonneg : 0 ≤ R_max := add_nonneg zero_le_one (Finset.sum_nonneg fun j _ ↦ hBnd_nonneg j)
  refine ⟨R_max, fun k ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hR_nonneg]
  intro j
  let evk : R →ₐ[ℂ] ℂ := evalQuot p (hx_locus k)
  have hevk_t : evk t = c k := by
    rw [← hqt, evalQuot_mk]
    exact hx_t k
  have hcomp : evk.comp ι_t = Polynomial.aeval (c k) :=
    Polynomial.algHom_ext (by simpa [ι_t] using hevk_t)
  have hmap := congrArg evk (hPj_ev j)
  rw [map_zero] at hmap
  have hev_eq : ((Pj j).map (Polynomial.evalRingHom (c k))).eval (x k j) = 0 := by
    rw [Polynomial.eval_map]
    have hev_hom : evk.toRingHom ((Pj j).eval₂ (algebraMap (Polynomial ℂ) R)
        (Ideal.Quotient.mk p (X j))) =
        (Pj j).eval₂ (Polynomial.evalRingHom (c k)) (x k j) := by
      rw [Polynomial.hom_eval₂]
      congr 1
      · exact RingHom.ext fun P ↦ by
          change evk (ι_t P) = Polynomial.eval (c k) P
          simpa [Polynomial.coe_aeval_eq_eval] using AlgHom.congr_fun hcomp P
      · simpa using evalQuot_mk p (hx_locus k) (X j)
    exact hev_hom.symm.trans (by simpa [Polynomial.aeval_def] using hmap)
  have hle := norm_le_of_monic_eval_eq_zero (Pj j) (hPj_monic j) (hc_norm k) hev_eq
  have hle_sum : Bnd j ≤ ∑ i : σ, Bnd i :=
    Finset.single_le_sum (fun i _ ↦ hBnd_nonneg i) (Finset.mem_univ j)
  linarith

/-- **Euclidean Non-Isolation on 1-Dimensional Complex Curves**:
Given `[Fintype σ]`, `x₀ : σ → ℂ`, a prime ideal `p ≤ vanishingIdeal ℂ {x₀}` with
`ringKrullDim (MvPolynomial σ ℂ ⧸ p) = 1`, and `ε > 0`, there exists
`x₁ ∈ MvPolynomial.zeroLocus ℂ p` such that `x₁ ≠ x₀` and `‖x₁ - x₀‖ < ε`. -/
theorem exists_ne_norm_sub_lt_of_ringKrullDim_quotient_eq_one
    {σ : Type*} [Fintype σ] (x₀ : σ → ℂ) (p : Ideal (MvPolynomial σ ℂ)) [p.IsPrime]
    (hp_le : p ≤ vanishingIdeal ℂ {x₀})
    (hp_dim : ringKrullDim (MvPolynomial σ ℂ ⧸ p) = 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ x₁ ∈ MvPolynomial.zeroLocus ℂ p, x₁ ≠ x₀ ∧ ‖x₁ - x₀‖ < ε := by
  classical
  let R := MvPolynomial σ ℂ ⧸ p
  have : IsDomain R := (Ideal.Quotient.isDomain_iff_prime p).mpr ‹_›
  have : Algebra.FiniteType ℂ R :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ ℂ p) Ideal.Quotient.mk_surjective
  have : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing ℂ R
  -- Step 1: Apply Noether normalization to obtain `t ∈ m` with `R` integral over `ℂ[t]`.
  have hx₀_locus : x₀ ∈ MvPolynomial.zeroLocus ℂ p :=
    le_zeroLocus_iff_le_vanishingIdeal.mpr hp_le rfl
  let evR : R →ₐ[ℂ] ℂ := evalQuot p hx₀_locus
  let m : Ideal R := RingHom.ker evR.toRingHom
  have hm_max : m.IsMaximal := RingHom.ker_isMaximal_of_surjective _ fun z ↦
    ⟨algebraMap ℂ R z, by simp⟩
  obtain ⟨t, htm_ev, ht0, hι_inj, hι_int⟩ :=
    exists_poly_algHom_injective_isIntegral_of_krullDim_eq_one hp_dim evR
  -- Step 2: Use the Chinese remainder theorem on minimal primes over `(t)` to select `w ∈ m`.
  obtain ⟨w, hwm, hw_other⟩ :=
    exists_mem_maximal_sub_one_mem_minimalPrimes hp_dim ht0 hm_max htm_ev
  let ι_t : Polynomial ℂ →ₐ[ℂ] R := Polynomial.aeval t
  let : Algebra (Polynomial ℂ) R := ι_t.toRingHom.toAlgebra
  have : IsScalarTower ℂ (Polynomial ℂ) R := IsScalarTower.of_algebraMap_eq fun c ↦ by
    change algebraMap ℂ R c = ι_t (Polynomial.C c)
    simp [ι_t]
  have : FaithfulSMul (Polynomial ℂ) R :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 hι_inj
  have : Algebra.IsIntegral (Polynomial ℂ) R := ⟨hι_int⟩
  let F : Polynomial (Polynomial ℂ) := minpoly (Polynomial ℂ) w
  have hw_int : IsIntegral (Polynomial ℂ) w := Algebra.IsIntegral.isIntegral w
  have hF0_eval : (F.coeff 0).eval 0 = 0 := by
    have hmem : F.coeff 0 ∈ m.comap ι_t.toRingHom :=
      Ideal.coeff_zero_mem_comap_of_root_mem hwm (minpoly.aeval (Polynomial ℂ) w)
    have hev : evR (ι_t (F.coeff 0)) = (F.coeff 0).eval 0 := by
      have hcomp : evR.comp ι_t = Polynomial.aeval (0 : ℂ) :=
        Polynomial.algHom_ext (by simpa [ι_t] using htm_ev)
      simpa [Polynomial.coe_aeval_eq_eval] using AlgHom.congr_fun hcomp (F.coeff 0)
    rw [← hev]
    exact hmem
  -- Step 3: Build roots `ζ k → 0` of `F(1 / (k + 1), ·)` and lift points `x k ∈ zeroLocus ℂ p`.
  let c : ℕ → ℂ := fun k ↦ 1 / ((k : ℂ) + 1)
  have hc_ne : ∀ k : ℕ, c k ≠ 0 := fun k ↦ one_div_ne_zero (Nat.cast_add_one_ne_zero k)
  have hc_norm : ∀ k : ℕ, ‖c k‖ ≤ 1 := fun k ↦ by
    have hk : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hnorm : ‖((k : ℂ) + 1)‖ = (k : ℝ) + 1 := by
      rw [show (k : ℂ) + 1 = ((k + 1 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (by positivity)]
    simpa [c, hnorm] using inv_le_one_of_one_le₀ hk
  have hc_tend : Tendsto c atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨ζ, hζ_root, hζ_tend⟩ :=
    exists_roots_tendsto_zero F (minpoly.monic hw_int) (minpoly.natDegree_pos hw_int) hF0_eval
  have hex_pt : ∀ k : ℕ, ∃ xk ∈ MvPolynomial.zeroLocus ℂ p,
      (∀ q : MvPolynomial σ ℂ, Ideal.Quotient.mk p q = t → eval xk q = c k) ∧
      (∀ q : MvPolynomial σ ℂ, Ideal.Quotient.mk p q = w → eval xk q = ζ k) := fun k ↦
    exists_point_eval_eq_of_minpoly p t w hι_inj hι_int (c k) (ζ k) (hζ_root k)
  choose x hxk_locus hxk_t hxk_w using hex_pt
  obtain ⟨qt, hqt⟩ := Ideal.Quotient.mk_surjective t
  obtain ⟨qw, hqw⟩ := Ideal.Quotient.mk_surjective w
  -- Step 4: Bound `(x k)` in a compact ball and extract a limit point `x_inf ∈ zeroLocus ℂ p`.
  obtain ⟨R_max, hxk_ball⟩ := exists_closedBall_of_isIntegral_poly p t hι_int qt hqt x hxk_locus
    c hc_norm (fun k ↦ hxk_t k qt hqt)
  obtain ⟨x_inf, _, φ, hφ_mono, hφ_tend⟩ :=
    (isCompact_closedBall (0 : σ → ℂ) R_max).tendsto_subseq hxk_ball
  have hx_inf_locus : x_inf ∈ MvPolynomial.zeroLocus ℂ p :=
    (MvPolynomial.isClosed_zeroLocus (k := ℂ) (K := ℂ) p).mem_of_tendsto hφ_tend
      (Eventually.of_forall fun k ↦ hxk_locus (φ k))
  -- Step 5: Show `ker(ev_{x_inf}) = m`, forcing `x_inf = x₀`, and pick `x (φ K)` within `ε`.
  let ev_inf : R →ₐ[ℂ] ℂ := evalQuot p hx_inf_locus
  let n_inf : Ideal R := RingHom.ker ev_inf.toRingHom
  have hn_prime : n_inf.IsPrime := RingHom.ker_isPrime _
  have ht_inf : t ∈ n_inf :=
    mem_ker_evalQuot_of_tendsto hx_inf_locus hφ_tend qt hqt
      (hc_tend.comp hφ_mono.tendsto_atTop) (fun k ↦ hxk_t k qt hqt)
  have hw_inf : w ∈ n_inf :=
    mem_ker_evalQuot_of_tendsto hx_inf_locus hφ_tend qw hqw
      (hζ_tend.comp hφ_mono.tendsto_atTop) (fun k ↦ hxk_w k qw hqw)
  have hn_min : n_inf ∈ (Ideal.span {t}).minimalPrimes :=
    (mem_minimalPrimes_and_isMaximal_of_krullDim_eq_one hp_dim ht0 hn_prime ht_inf).1
  have hn_eq_m : n_inf = m := by
    by_contra hne
    have hw1 : w - 1 ∈ n_inf := hw_other n_inf hn_min hne
    have h1 : (1 : R) ∈ n_inf := by
      simpa using n_inf.sub_mem hw_inf hw1
    exact hn_prime.ne_top (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one)
  have hx_inf_eq : x_inf = x₀ := by
    ext j
    have hj_m : Ideal.Quotient.mk p (X j - C (x₀ j)) ∈ m := by
      change evR (Ideal.Quotient.mk p (X j - C (x₀ j))) = 0
      rw [evalQuot_mk]
      simp
    rw [← hn_eq_m] at hj_m
    have hj_eval : eval x_inf (X j - C (x₀ j)) = 0 := by
      change ev_inf (Ideal.Quotient.mk p (X j - C (x₀ j))) = 0 at hj_m
      rwa [evalQuot_mk] at hj_m
    simpa [sub_eq_zero] using hj_eval
  rw [hx_inf_eq] at hφ_tend
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hφ_tend ε hε
  refine ⟨x (φ K), hxk_locus (φ K), fun heq ↦ hc_ne (φ K) ?_, ?_⟩
  · have h1 := hxk_t (φ K) qt hqt
    rw [heq] at h1
    have h2 : eval x₀ qt = 0 := by
      have h3 : evR (Ideal.Quotient.mk p qt) = 0 := hqt ▸ htm_ev
      rwa [evalQuot_mk] at h3
    exact h1.symm.trans h2
  · simpa [dist_eq_norm] using hK K le_rfl

end Step3CurveNonIsolation

section MainTheoremAndWitnesses

/-- **Main Theorem (Non-Isolation of Complex Rational Fibers under Jacobian Rank Deficiency)**:
Let `σ` and `ι` be finite index types, `num : ι → MvPolynomial σ ℂ`, and `den : MvPolynomial σ ℂ`.
If `(rationalNumJacobiAt num den x).rank < Fintype.card σ` at every `x : σ → ℂ` with
`eval x den ≠ 0`, then for every `x₀ : σ → ℂ` with `eval x₀ den ≠ 0` and every `ε > 0`, there
exists `x₁ : σ → ℂ` with `x₁ ≠ x₀`, `‖x₁ - x₀‖ < ε`, `eval x₁ den ≠ 0`, and
`eval x₁ (num i) / eval x₁ den = eval x₀ (num i) / eval x₀ den` for all `i : ι`. -/
theorem exists_ne_norm_sub_lt_eval_div_eq_of_rank_rationalNumJacobiAt_lt
    {σ ι : Type*} [Fintype σ] [Finite ι]
    (num : ι → MvPolynomial σ ℂ) (den : MvPolynomial σ ℂ)
    (hrk : ∀ x : σ → ℂ, eval x den ≠ 0 → (rationalNumJacobiAt num den x).rank < Fintype.card σ)
    (x₀ : σ → ℂ) (hx₀ : eval x₀ den ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ x₁ : σ → ℂ, x₁ ≠ x₀ ∧ ‖x₁ - x₀‖ < ε ∧ eval x₁ den ≠ 0 ∧
      ∀ i : ι, eval x₁ (num i) / eval x₁ den = eval x₀ (num i) / eval x₀ den := by
  have hopen : IsOpen {x : σ → ℂ | eval x den ≠ 0} := isOpen_setOf_eval_ne_zero den
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hopen x₀ hx₀
  obtain ⟨p, hp_prime, hp_lt, hp_dim, hp_den, hp_rel⟩ :=
    exists_isPrime_lt_vanishingIdeal_singleton_ringKrullDim_eq_one num den hrk x₀ hx₀
  obtain ⟨x₁, hx₁_locus, hx₁_ne, hx₁_norm⟩ :=
    exists_ne_norm_sub_lt_of_ringKrullDim_quotient_eq_one x₀ p hp_lt.le hp_dim
      (lt_min hε hδ)
  have hx₁_den : eval x₁ den ≠ 0 := hball <| by
    rw [Metric.mem_ball, dist_eq_norm]
    exact hx₁_norm.trans_le (min_le_right ε δ)
  refine ⟨x₁, hx₁_ne, hx₁_norm.trans_le (min_le_left ε δ), hx₁_den, fun i ↦ ?_⟩
  have hrel := mem_zeroLocus_iff.mp hx₁_locus _ (hp_rel i)
  simp only [map_sub, map_mul, aeval_eq_eval, eval_C, sub_eq_zero] at hrel
  exact (div_eq_div_iff hx₁_den hx₀).mpr hrel

/-- Concrete `Fin 2` positive witness: for `num = ![X 0 * X 1, C 0]` and `den = 1`, the numerator
Jacobian has rank `≤ 1 < 2` everywhere, so every point `x₀ : Fin 2 → ℂ` is non-isolated in its
fiber. -/
theorem complex_fiber_nonIsolation_fin_two_witness (x₀ : Fin 2 → ℂ) {ε : ℝ} (hε : 0 < ε) :
    let num : Fin 2 → MvPolynomial (Fin 2) ℂ := ![X 0 * X 1, C 0]
    let den : MvPolynomial (Fin 2) ℂ := 1
    (∀ x : Fin 2 → ℂ, eval x den ≠ 0 →
        (rationalNumJacobiAt num den x).rank < Fintype.card (Fin 2)) ∧
      ∃ x₁ : Fin 2 → ℂ, x₁ ≠ x₀ ∧ ‖x₁ - x₀‖ < ε ∧ eval x₁ den ≠ 0 ∧
        ∀ i : Fin 2, eval x₁ (num i) / eval x₁ den = eval x₀ (num i) / eval x₀ den := by
  intro num den
  have hrk : ∀ x : Fin 2 → ℂ, eval x den ≠ 0 →
      (rationalNumJacobiAt num den x).rank < Fintype.card (Fin 2) := fun x _ ↦ by
    let e₀ : Fin 2 → ℂ := ![1, 0]
    have hrange : Submodule.span ℂ (Set.range (rationalNumJacobiAt num den x).col) ≤
        Submodule.span ℂ {e₀} := by
      rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      refine Submodule.mem_span_singleton.mpr ⟨rationalNumJacobiAt num den x 0 j, ?_⟩
      ext i
      fin_cases i
      · simp [e₀]
      · simp [e₀, num, den]
    have hle : (rationalNumJacobiAt num den x).rank ≤
        Module.finrank ℂ (Submodule.span ℂ ({e₀} : Set (Fin 2 → ℂ))) := by
      rw [← Matrix.finrank_span_range_col]
      exact Submodule.finrank_mono hrange
    have hcard : Module.finrank ℂ (Submodule.span ℂ ({e₀} : Set (Fin 2 → ℂ))) ≤ 1 :=
      (finrank_span_le_card ({e₀} : Set (Fin 2 → ℂ))).trans (by simp)
    have hlt : (rationalNumJacobiAt num den x).rank < 2 := (hle.trans hcard).trans_lt Nat.one_lt_two
    simpa [Fintype.card_fin] using hlt
  have hx₀ : eval x₀ den ≠ 0 := by simp [den]
  exact ⟨hrk, exists_ne_norm_sub_lt_eval_div_eq_of_rank_rationalNumJacobiAt_lt
    num den hrk x₀ hx₀ hε⟩

/-- Concrete `Fin 2` sharpness witness: for `num = ![X 0, X 1]` and `den = 1`, the numerator
Jacobian is the `2 × 2` identity matrix of rank `2 = Fintype.card (Fin 2)` everywhere, and the
fiber over `0 : Fin 2 → ℂ` is isolated. -/
theorem complex_fiber_rank_sharpness_fin_two_witness :
    let num : Fin 2 → MvPolynomial (Fin 2) ℂ := ![X 0, X 1]
    let den : MvPolynomial (Fin 2) ℂ := 1
    (∀ x : Fin 2 → ℂ, (rationalNumJacobiAt num den x).rank = Fintype.card (Fin 2)) ∧
      ¬ ∃ x₁ : Fin 2 → ℂ, x₁ ≠ 0 ∧ ‖x₁ - 0‖ < 1 ∧ eval x₁ den ≠ 0 ∧
        ∀ i : Fin 2, eval x₁ (num i) / eval x₁ den = eval (0 : Fin 2 → ℂ) (num i) /
          eval (0 : Fin 2 → ℂ) den := by
  intro num den
  constructor
  · intro x
    have hid : rationalNumJacobiAt num den x = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [num, den]
    rw [hid, Matrix.rank_one]
  · rintro ⟨x₁, hx₁_ne, _, _, hfiber⟩
    apply hx₁_ne
    ext i
    fin_cases i
    · simpa [num, den] using hfiber 0
    · simpa [num, den] using hfiber 1

end MainTheoremAndWitnesses

end MvPolynomial
