/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.FieldTheory.Separable
public import TauCeti.RingTheory.Polynomial.Monic.OfCoeff.Basic
public import TauCeti.RingTheory.Polynomial.Monic.OfCoeff.Discriminant
public import TauCeti.RingTheory.Polynomial.Monic.OfCoeff.Residues
public import TauCeti.RingTheory.Polynomial.Monic.OfCoeff.ZMod
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Meromorphic.NormalForm
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.Polynomial.Vieta
import TauCeti.Analysis.Analytic.IsolatedZeros
import TauCeti.Analysis.Analytic.Multiset
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Analysis.Complex.Weierstrass
import TauCeti.Analysis.Contour.Residue.LogDeriv
import TauCeti.Analysis.Contour.Residue.Theorem
import TauCeti.Analysis.Meromorphic.Divisor
import TauCeti.Analysis.Meromorphic.Order
import TauCeti.Analysis.Polynomial.Monic.OfCoeff
import TauCeti.Analysis.Polynomial.Order
import TauCeti.Analysis.Polynomial.Puiseux.Monic
import TauCeti.Analysis.Polynomial.SimpleRoots.Covering
import TauCeti.RingTheory.Polynomial.Subresultant.FirstNonzero

/-!
# Complex Square-Free Reduction, Global Weierstrass Polynomials, and Puiseux Branches

This module establishes three complex analytic polynomial results used in Diederich–Fornæss
(1978, Theorem 2) for `ℂ³`:

1. **Square-free analytic reduction (`exists_squarefree_analytic_factor`)**: every monic analytic
   polynomial family `P : ℂ → ℂ[X]` on `ball 0 ρ` of degree `d ≥ 1` admits a monic analytic
   factor `Q : ℂ → ℂ[X]` on `ball 0 ρ` of degree `1 ≤ m ≤ d` with the exact same root set at
   every `z ∈ ball 0 ρ` and generically separable (`∃ z ∈ ball 0 ρ, (Q z).Separable`).
2. **Global Weierstrass zero polynomial (`exists_global_weierstrass_poly`)**: any holomorphic
   function `g` on `ball 0 ρ₁ ×ˢ closedBall 0 ρ₂` nonvanishing on `ball 0 ρ₁ ×ˢ sphere 0 ρ₂` has
   a monic analytic zero polynomial `P` on `ball 0 ρ₁` capturing all zeros in `ball 0 ρ₂`.
3. **Puiseux parameterization (`exists_puiseux_branches`)**: every monic analytic polynomial
   family on `ball 0 ρ` splits after `z = t ^ (m!)` into `m` holomorphic branches
   `η : Fin m → ℂ → ℂ` on `ball 0 r` capturing the exact root set.
-/

public section

open Complex Filter Function Metric Polynomial Real Set Topology
open scoped Matrix ComplexConjugate

namespace Complex

/-! ### Section 1: Subresultants, Monic Division, and Square-Free Analytic Reduction -/

section SquareFreeSec

private lemma analyticAt_matrix_det {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {n : ℕ} {M : E → Matrix (Fin n) (Fin n) ℂ} {x₀ : E}
    (hM : ∀ i j, AnalyticAt ℂ (fun x ↦ M x i j) x₀) :
    AnalyticAt ℂ (fun x ↦ (M x).det) x₀ := by
  have heq : (fun x ↦ (M x).det) = fun x ↦ ∑ σ : Equiv.Perm (Fin n),
      (Equiv.Perm.sign σ : ℂ) * ∏ i : Fin n, M x (σ i) i := by
    funext x
    simp [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
  rw [heq]
  exact Finset.analyticAt_fun_sum _ fun σ _ ↦
    analyticAt_const.fun_mul (Finset.analyticAt_fun_prod _ fun i _ ↦ hM (σ i) i)

private lemma analyticAt_subresultantCoeff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F G : E → ℂ[X]} {x₀ : E} {m n : ℕ}
    (hF : ∀ i ≤ m, AnalyticAt ℂ (fun x ↦ (F x).coeff i) x₀)
    (hG : ∀ i ≤ n, AnalyticAt ℂ (fun x ↦ (G x).coeff i) x₀) (j k : ℕ) :
    AnalyticAt ℂ (fun x ↦ subresultantCoeff (F x) (G x) m n j k) x₀ := by
  simp only [subresultantCoeff_def]
  refine analyticAt_matrix_det fun i l ↦ ?_
  induction l using Fin.addCases with
  | left l =>
    simp only [subresultantCoeffMatrix_castAdd]
    split_ifs <;> first | exact hG _ (by omega) | exact analyticAt_const
  | right l =>
    simp only [subresultantCoeffMatrix_natAdd]
    split_ifs <;> first | exact hF _ (by omega) | exact analyticAt_const

private lemma analyticAt_coeff_subresultant {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F G : E → ℂ[X]} {x₀ : E} {m n : ℕ}
    (hF : ∀ i ≤ m, AnalyticAt ℂ (fun x ↦ (F x).coeff i) x₀)
    (hG : ∀ i ≤ n, AnalyticAt ℂ (fun x ↦ (G x).coeff i) x₀) (j k : ℕ) :
    AnalyticAt ℂ (fun x ↦ (subresultant (F x) (G x) m n j).coeff k) x₀ := by
  simp only [coeff_subresultant]
  split_ifs
  · exact analyticAt_subresultantCoeff hF hG j k
  · exact analyticAt_const

private lemma analyticAt_psc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F G : E → ℂ[X]} {x₀ : E} {m n : ℕ}
    (hF : ∀ i ≤ m, AnalyticAt ℂ (fun x ↦ (F x).coeff i) x₀)
    (hG : ∀ i ≤ n, AnalyticAt ℂ (fun x ↦ (G x).coeff i) x₀) (j : ℕ) :
    AnalyticAt ℂ (fun x ↦ psc (F x) (G x) m n j) x₀ := by
  simpa only [subresultantCoeff_self] using analyticAt_subresultantCoeff hF hG j j

private lemma coeff_divByMonic_eq_sub_sum {p g : ℂ[X]} {d j t : ℕ}
    (hjd : j ≤ d) (hp : p.natDegree ≤ d) (hg : g.Monic) (hgd : g.natDegree = j)
    (ht : t ≤ d - j) :
    (p /ₘ g).coeff (d - j - t) = p.coeff (d - j - t + j) -
      ∑ s ∈ Finset.Icc 1 (min t j), (p /ₘ g).coeff (d - j - (t - s)) * g.coeff (j - s) := by
  set k := d - j - t
  have hQd : (p /ₘ g).natDegree ≤ d - j := by
    rw [natDegree_divByMonic p hg]; omega
  have hdiv := congrArg (fun q : ℂ[X] ↦ q.coeff (k + j)) (modByMonic_add_div p g)
  rw [coeff_add] at hdiv
  have hrem0 : (p %ₘ g).coeff (k + j) = 0 := by
    by_cases hmod : p %ₘ g = 0
    · simp [hmod]
    · have hg1 : g ≠ 1 := fun h ↦ hmod (by rw [h, modByMonic_one])
      exact coeff_eq_zero_of_natDegree_lt
        ((natDegree_modByMonic_lt p hg hg1).trans_le (by omega))
  rw [hrem0, zero_add, mul_comm, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b ↦ (p /ₘ g).coeff a * g.coeff b)] at hdiv
  have hsub : ∑ i ∈ Finset.range (k + j + 1), (p /ₘ g).coeff i * g.coeff (k + j - i) =
      ∑ i ∈ Finset.Icc k (k + min t j), (p /ₘ g).coeff i * g.coeff (k + j - i) := by
    refine (Finset.sum_subset (fun i hi ↦ ?_) fun i hi hnot ↦ ?_).symm
    · simp only [Finset.mem_Icc] at hi
      exact Finset.mem_range.mpr (by omega)
    · simp only [Finset.mem_range] at hi
      simp only [Finset.mem_Icc, not_and, not_le] at hnot
      by_cases hik : i < k
      · rw [coeff_eq_zero_of_natDegree_lt (by rw [hgd]; omega : g.natDegree < k + j - i), mul_zero]
      · have hgt := hnot (not_lt.mp hik)
        rw [coeff_eq_zero_of_natDegree_lt (by omega : (p /ₘ g).natDegree < i), zero_mul]
  rw [hsub] at hdiv
  have hk_mem : k ∈ Finset.Icc k (k + min t j) := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
  rw [← Finset.add_sum_erase _ _ hk_mem] at hdiv
  have hGj1 : g.coeff (k + j - k) = 1 := by
    rw [show k + j - k = j by omega, ← hgd]; exact hg.coeff_natDegree
  rw [hGj1, mul_one] at hdiv
  have hbij : ∑ i ∈ (Finset.Icc k (k + min t j)).erase k, (p /ₘ g).coeff i * g.coeff (k + j - i) =
      ∑ s ∈ Finset.Icc 1 (min t j), (p /ₘ g).coeff (d - j - (t - s)) * g.coeff (j - s) := by
    refine Finset.sum_nbij' (fun i ↦ i - k) (fun s ↦ k + s)
      (fun i hi ↦ ?_) (fun s hs ↦ ?_) (fun i hi ↦ ?_) (fun s hs ↦ ?_) (fun i hi ↦ ?_)
    · simp only [Finset.mem_erase, Finset.mem_Icc] at hi
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · simp only [Finset.mem_Icc] at hs
      exact Finset.mem_erase.mpr ⟨by omega, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
    · simp only [Finset.mem_erase, Finset.mem_Icc] at hi; omega
    · simp only [Finset.mem_Icc] at hs; omega
    · simp only [Finset.mem_erase, Finset.mem_Icc] at hi
      rw [show d - j - (t - (i - k)) = i by omega, show j - (i - k) = k + j - i by omega]
  rw [hbij] at hdiv
  linear_combination hdiv

private lemma analyticAt_coeff_divByMonic_of_natDegree_eq {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {F G : E → ℂ[X]} {x₀ : E} {d j : ℕ} (hjd : j ≤ d)
    (hF : ∀ i ≤ d, AnalyticAt ℂ (fun x ↦ (F x).coeff i) x₀)
    (hG : ∀ i ≤ j, AnalyticAt ℂ (fun x ↦ (G x).coeff i) x₀)
    (hFdeg : ∀ᶠ x in 𝓝 x₀, (F x).natDegree ≤ d)
    (hGmon : ∀ᶠ x in 𝓝 x₀, (G x).Monic)
    (hGdeg : ∀ᶠ x in 𝓝 x₀, (G x).natDegree = j) :
    ∀ k : ℕ, AnalyticAt ℂ (fun x ↦ (F x /ₘ G x).coeff k) x₀ := by
  have hQdeg : ∀ᶠ x in 𝓝 x₀, (F x /ₘ G x).natDegree ≤ d - j := by
    filter_upwards [hFdeg, hGmon, hGdeg] with x hFd hGm hGd
    rw [natDegree_divByMonic (F x) hGm]; omega
  have hrec : ∀ t : ℕ, t ≤ d - j →
      AnalyticAt ℂ (fun x ↦ (F x /ₘ G x).coeff (d - j - t)) x₀ := by
    intro t
    induction t using Nat.strongRecOn with
    | ind t ih =>
      intro ht
      have hkj : d - j - t + j ≤ d := by omega
      have hform : (fun x ↦ (F x /ₘ G x).coeff (d - j - t)) =ᶠ[𝓝 x₀]
          fun x ↦ (F x).coeff (d - j - t + j) -
            ∑ s ∈ Finset.Icc 1 (min t j), (F x /ₘ G x).coeff (d - j - (t - s)) *
              (G x).coeff (j - s) := by
        filter_upwards [hFdeg, hGmon, hGdeg] with x hFd hGm hGd
        exact coeff_divByMonic_eq_sub_sum hjd hFd hGm hGd ht
      exact ((hF (d - j - t + j) hkj).sub (Finset.analyticAt_fun_sum _ fun s hs ↦ by
        simp only [Finset.mem_Icc] at hs
        exact (ih (t - s) (by omega) (by omega)).fun_mul (hG (j - s) (by omega)))).congr hform.symm
  intro k
  by_cases hk : k ≤ d - j
  · simpa only [show d - j - (d - j - k) = k by omega] using hrec (d - j - k) (by omega)
  · refine (analyticAt_const (v := (0 : ℂ))).congr ?_
    filter_upwards [hQdeg] with x hx
    exact (coeff_eq_zero_of_natDegree_lt (by omega)).symm

private lemma analyticAt_coeff_modByMonic_of_natDegree_eq {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {F G : E → ℂ[X]} {x₀ : E} {d j : ℕ} (hjd : j ≤ d)
    (hF : ∀ i ≤ d, AnalyticAt ℂ (fun x ↦ (F x).coeff i) x₀)
    (hG : ∀ i ≤ j, AnalyticAt ℂ (fun x ↦ (G x).coeff i) x₀)
    (hFdeg : ∀ᶠ x in 𝓝 x₀, (F x).natDegree ≤ d)
    (hGmon : ∀ᶠ x in 𝓝 x₀, (G x).Monic)
    (hGdeg : ∀ᶠ x in 𝓝 x₀, (G x).natDegree = j) :
    ∀ k : ℕ, AnalyticAt ℂ (fun x ↦ (F x %ₘ G x).coeff k) x₀ := by
  have hQ := analyticAt_coeff_divByMonic_of_natDegree_eq hjd hF hG hFdeg hGmon hGdeg
  intro k
  by_cases hk : k ≤ d
  · have hform : (fun x ↦ (F x %ₘ G x).coeff k) =ᶠ[𝓝 x₀]
        fun x ↦ (F x).coeff k - ∑ a ∈ Finset.antidiagonal k,
          (G x).coeff a.1 * (F x /ₘ G x).coeff a.2 := by
      filter_upwards [hGmon] with x _
      have h := congrArg (fun p : ℂ[X] ↦ p.coeff k) (modByMonic_add_div (F x) (G x))
      rw [coeff_add, coeff_mul] at h
      linear_combination h
    refine ((hF k hk).sub (Finset.analyticAt_fun_sum _ fun a ha ↦ ?_)).congr hform.symm
    by_cases ha1 : a.1 ≤ j
    · exact (hG a.1 ha1).fun_mul (hQ a.2)
    · refine ((analyticAt_const (v := (0 : ℂ))).congr ?_).fun_mul (hQ a.2)
      filter_upwards [hGdeg] with x hx
      exact (coeff_eq_zero_of_natDegree_lt (by omega)).symm
  · refine (analyticAt_const (v := (0 : ℂ))).congr ?_
    filter_upwards [hGmon, hGdeg] with x hGm hGd
    by_cases hmod : F x %ₘ G x = 0
    · simp [hmod]
    · have hg1 : G x ≠ 1 := fun h ↦ hmod (by rw [h, modByMonic_one])
      exact (coeff_eq_zero_of_natDegree_lt
        ((natDegree_modByMonic_lt (F x) hGm hg1).trans_le (by omega))).symm

private lemma norm_coeff_multiset_prod_X_sub_C_le (S : Multiset ℂ) {B : ℝ} (hB : 0 ≤ B)
    (hS : ∀ α ∈ S, ‖α‖ ≤ B) :
    ∀ k : ℕ, ‖((S.map fun α ↦ X - C α).prod).coeff k‖ ≤ (1 + B) ^ S.card := by
  induction S using Multiset.induction_on with
  | empty =>
    intro k
    simp only [Multiset.map_zero, Multiset.prod_zero, Multiset.card_zero, pow_zero]
    rw [coeff_one]
    split_ifs <;> simp
  | cons α S ih =>
    intro k
    have hα : ‖α‖ ≤ B := hS α (Multiset.mem_cons_self α S)
    have hih := ih fun β hβ ↦ hS β (Multiset.mem_cons_of_mem hβ)
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, pow_succ]
    set P := (S.map fun β ↦ X - C β).prod
    have hcoeff : ((X - C α) * P).coeff k =
        (if k = 0 then 0 else P.coeff (k - 1)) - α * P.coeff k := by
      rw [sub_mul, coeff_sub, coeff_C_mul]
      cases k with
      | zero => simp
      | succ k' => simp [coeff_X_mul]
    rw [hcoeff]
    have h1 : ‖if k = 0 then (0 : ℂ) else P.coeff (k - 1)‖ ≤ (1 + B) ^ S.card := by
      split_ifs
      · rw [norm_zero]; positivity
      · exact hih (k - 1)
    have h2 : ‖α * P.coeff k‖ ≤ B * (1 + B) ^ S.card := by
      rw [norm_mul]
      exact mul_le_mul hα (hih k) (norm_nonneg _) hB
    calc ‖(if k = 0 then (0 : ℂ) else P.coeff (k - 1)) - α * P.coeff k‖
        ≤ ‖if k = 0 then (0 : ℂ) else P.coeff (k - 1)‖ + ‖α * P.coeff k‖ := norm_sub_le _ _
      _ ≤ (1 + B) ^ S.card + B * (1 + B) ^ S.card := add_le_add h1 h2
      _ = (1 + B) ^ S.card * (1 + B) := by ring

private lemma rootMultiplicity_gcd_eq_min {a b : ℂ[X]} (ha : a ≠ 0) (hb : b ≠ 0) (α : ℂ) :
    (EuclideanDomain.gcd a b).rootMultiplicity α =
      min (a.rootMultiplicity α) (b.rootMultiplicity α) := by
  have hg : EuclideanDomain.gcd a b ≠ 0 := fun h ↦
    ha (EuclideanDomain.gcd_eq_zero_iff.mp h).1
  refine le_antisymm ?_ ?_
  · exact le_min
      (rootMultiplicity_le_rootMultiplicity_of_dvd ha (EuclideanDomain.gcd_dvd_left a b) α)
      (rootMultiplicity_le_rootMultiplicity_of_dvd hb (EuclideanDomain.gcd_dvd_right a b) α)
  · rw [le_rootMultiplicity_iff hg]
    exact EuclideanDomain.dvd_gcd
      ((le_rootMultiplicity_iff ha).mp (min_le_left _ _))
      ((le_rootMultiplicity_iff hb).mp (min_le_right _ _))

private lemma rootMultiplicity_pow_eq {q : ℂ[X]} (hq : q ≠ 0) (α : ℂ) :
    ∀ n : ℕ, (q ^ n).rootMultiplicity α = n * q.rootMultiplicity α
  | 0 => by simp
  | n + 1 => by
    rw [pow_succ, rootMultiplicity_mul (mul_ne_zero (pow_ne_zero n hq) hq),
      rootMultiplicity_pow_eq hq α n]
    ring

private lemma monic_divByMonic_gcd_derivative_spec {p : ℂ[X]} (hp : p.Monic)
    (hd : 1 ≤ p.natDegree) :
    let g := normalize (EuclideanDomain.gcd p (derivative p))
    let q := p /ₘ g
    g.Monic ∧ q.Monic ∧ g * q = p ∧ q.natDegree = p.natDegree - g.natDegree ∧
      1 ≤ q.natDegree ∧ q.Separable ∧ (∀ α : ℂ, p.IsRoot α ↔ q.IsRoot α) ∧
      p ∣ q ^ p.natDegree ∧
      (g.natDegree = p.natDegree - 1 →
        q = X + C (p.coeff (p.natDegree - 1) / (p.natDegree : ℂ))) := by
  intro g q
  have hp'_ne : derivative p ≠ 0 := by
    intro h0
    have htop : (derivative p).coeff (p.natDegree - 1) = (p.natDegree : ℂ) := by
      rw [coeff_derivative, show p.natDegree - 1 + 1 = p.natDegree by omega,
        hp.coeff_natDegree, one_mul, ← Nat.cast_add_one,
        show p.natDegree - 1 + 1 = p.natDegree by omega]
    rw [h0, coeff_zero] at htop
    exact Nat.cast_ne_zero.mpr (by omega) htop.symm
  have hgcd0 : EuclideanDomain.gcd p (derivative p) ≠ 0 := fun h ↦
    hp.ne_zero (EuclideanDomain.gcd_eq_zero_iff.mp h).1
  have hg_mon : g.Monic := monic_normalize hgcd0
  have hg_dvd : g ∣ p := normalize_dvd_iff.mpr (EuclideanDomain.gcd_dvd_left p (derivative p))
  have hmul : g * q = p := by
    have hmod : p %ₘ g = 0 := (modByMonic_eq_zero_iff_dvd hg_mon).mpr hg_dvd
    have hadd := modByMonic_add_div p g
    rw [hmod, zero_add] at hadd
    exact hadd
  have hq_mon : q.Monic := by
    have hlc := congrArg Polynomial.leadingCoeff hmul
    rw [leadingCoeff_mul, hg_mon.leadingCoeff, one_mul, hp.leadingCoeff] at hlc
    exact hlc
  have hdeg_add : p.natDegree = g.natDegree + q.natDegree := by
    rw [← hmul, natDegree_mul hg_mon.ne_zero hq_mon.ne_zero]
  have hrm_g : ∀ α : ℂ, g.rootMultiplicity α =
      min (p.rootMultiplicity α) ((derivative p).rootMultiplicity α) := fun α ↦ by
    have hass : Associated g (EuclideanDomain.gcd p (derivative p)) := normalize_associated _
    rcases hass with ⟨u, hu⟩
    have hrm_eq :
        g.rootMultiplicity α = (EuclideanDomain.gcd p (derivative p)).rootMultiplicity α := by
      have hu0 : (u : ℂ[X]) ≠ 0 := u.ne_zero
      have hdeg_u : (u : ℂ[X]).natDegree = 0 := natDegree_eq_zero_of_isUnit u.isUnit
      have hrm_u : (u : ℂ[X]).rootMultiplicity α = 0 := by
        refine rootMultiplicity_eq_zero ?_
        rw [IsRoot.def, eq_C_of_natDegree_eq_zero hdeg_u, eval_C]
        intro hc
        apply hu0
        rw [eq_C_of_natDegree_eq_zero hdeg_u, hc, map_zero]
      have h1 : (g * (u : ℂ[X])).rootMultiplicity α = g.rootMultiplicity α := by
        rw [rootMultiplicity_mul (mul_ne_zero hg_mon.ne_zero hu0), hrm_u, add_zero]
      rw [← h1, hu]
    rw [hrm_eq, rootMultiplicity_gcd_eq_min hp.ne_zero hp'_ne]
  have hrm_q : ∀ α : ℂ, q.rootMultiplicity α = if p.IsRoot α then 1 else 0 := fun α ↦ by
    have hsum : p.rootMultiplicity α = g.rootMultiplicity α + q.rootMultiplicity α := by
      rw [← hmul, rootMultiplicity_mul (mul_ne_zero hg_mon.ne_zero hq_mon.ne_zero)]
    by_cases hroot : p.IsRoot α
    · simp only [hroot, ↓reduceIte]
      have hpos : 1 ≤ p.rootMultiplicity α := (rootMultiplicity_pos hp.ne_zero).mpr hroot
      have hder := derivative_rootMultiplicity_of_root hroot
      have hgm : g.rootMultiplicity α = p.rootMultiplicity α - 1 := by
        rw [hrm_g α, hder]; omega
      omega
    · simp only [hroot, ↓reduceIte]
      have h0 : p.rootMultiplicity α = 0 := rootMultiplicity_eq_zero hroot
      omega
  have hroot_iff : ∀ α : ℂ, p.IsRoot α ↔ q.IsRoot α := fun α ↦ by
    rw [← rootMultiplicity_pos hq_mon.ne_zero, hrm_q α]
    split_ifs with h
    · exact ⟨fun _ ↦ Nat.one_pos, fun _ ↦ h⟩
    · exact ⟨fun hp' ↦ (h hp').elim, fun h0 ↦ absurd h0 (by omega)⟩
  have hq_nodup : q.roots.Nodup := by
    rw [Multiset.nodup_iff_count_le_one]
    intro α
    rw [count_roots, hrm_q α]
    split_ifs <;> omega
  have hq_sep : q.Separable :=
    (nodup_roots_iff_of_splits hq_mon.ne_zero (IsAlgClosed.splits q)).mp hq_nodup
  have hp_card : p.roots.card = p.natDegree := (IsAlgClosed.splits p).natDegree_eq_card_roots.symm
  have hq_card : q.roots.card = q.natDegree := (IsAlgClosed.splits q).natDegree_eq_card_roots.symm
  have hq_deg_pos : 1 ≤ q.natDegree := by
    obtain ⟨α, hα⟩ := Multiset.card_pos_iff_exists_mem.mp (by omega : 0 < p.roots.card)
    have hαq : α ∈ q.roots := (mem_roots hq_mon.ne_zero).mpr
      ((hroot_iff α).mp ((mem_roots hp.ne_zero).mp hα))
    have hqcard : 0 < q.roots.card := Multiset.card_pos_iff_exists_mem.mpr ⟨α, hαq⟩
    omega
  have hp_dvd : p ∣ q ^ p.natDegree := by
    have hle_roots : p.roots ≤ (q ^ p.natDegree).roots := by
      rw [Multiset.le_iff_count]
      intro α
      rw [count_roots, count_roots, rootMultiplicity_pow_eq hq_mon.ne_zero, hrm_q α]
      split_ifs with hroot
      · rw [mul_one]
        exact (count_roots p ▸ Multiset.count_le_card α p.roots).trans hp_card.le
      · simp [rootMultiplicity_eq_zero hroot]
    obtain ⟨R, hR⟩ := Multiset.le_iff_exists_add.mp hle_roots
    have hp_prod : (p.roots.map fun α ↦ X - C α).prod = p :=
      prod_multiset_X_sub_C_of_monic_of_roots_card_eq hp hp_card
    have hqd_mon : (q ^ p.natDegree).Monic := hq_mon.pow _
    have hqd_prod : ((q ^ p.natDegree).roots.map fun α ↦ X - C α).prod = q ^ p.natDegree :=
      prod_multiset_X_sub_C_of_monic_of_roots_card_eq hqd_mon
        (IsAlgClosed.splits _).natDegree_eq_card_roots.symm
    refine ⟨(R.map fun α ↦ X - C α).prod, ?_⟩
    calc q ^ p.natDegree = ((q ^ p.natDegree).roots.map fun α ↦ X - C α).prod := hqd_prod.symm
      _ = (p.roots.map fun α ↦ X - C α).prod * (R.map fun α ↦ X - C α).prod := by
          rw [hR, Multiset.map_add, Multiset.prod_add]
      _ = p * (R.map fun α ↦ X - C α).prod := by rw [hp_prod]
  refine ⟨hg_mon, hq_mon, hmul, by omega, hq_deg_pos, hq_sep, hroot_iff, hp_dvd, fun hgd ↦ ?_⟩
  have hq1 : q.natDegree = 1 := by omega
  set a : ℂ := -q.coeff 0
  have hq_lin : q = X - C a := by
    ext k
    rcases k with _ | _ | k'
    · simp [a]
    · rw [coeff_sub, coeff_X_one, coeff_C_succ, sub_zero, show (0 : ℕ) + 1 = q.natDegree by omega,
        hq_mon.coeff_natDegree]
    · rw [coeff_eq_zero_of_natDegree_lt (by omega), coeff_sub, coeff_X, coeff_C]
      simp
  have hp_roots : p.roots = Multiset.replicate p.natDegree a := by
    refine Multiset.eq_replicate.mpr ⟨hp_card, fun α hα ↦ ?_⟩
    have hαq : q.IsRoot α := (hroot_iff α).mp ((mem_roots hp.ne_zero).mp hα)
    rw [hq_lin, IsRoot.def, eval_sub, eval_X, eval_C, sub_eq_zero] at hαq
    exact hαq
  have hp_pow : p = (X - C a) ^ p.natDegree := by
    have hp_prod : (p.roots.map fun α ↦ X - C α).prod = p :=
      prod_multiset_X_sub_C_of_monic_of_roots_card_eq hp hp_card
    calc p = (p.roots.map fun α ↦ X - C α).prod := hp_prod.symm
      _ = (X - C a) ^ p.natDegree := by
          rw [hp_roots, Multiset.map_replicate, Multiset.prod_replicate]
  have hcoeff_top : p.coeff (p.natDegree - 1) = -(p.natDegree : ℂ) * a := by
    have h1 := Multiset.prod_X_sub_C_coeff (Multiset.replicate p.natDegree a)
      (k := p.natDegree - 1) (by simp)
    have hp_prod : ((Multiset.replicate p.natDegree a).map fun α ↦ X - C α).prod = p := by
      rw [Multiset.map_replicate, Multiset.prod_replicate, ← hp_pow]
    rw [hp_prod, Multiset.card_replicate] at h1
    have hsub : p.natDegree - (p.natDegree - 1) = 1 := by omega
    have hes1 : (Multiset.replicate p.natDegree a).esymm 1 = (p.natDegree : ℂ) * a := by
      simp [Multiset.esymm, Multiset.powersetCard_one, Multiset.sum_replicate, nsmul_eq_mul]
    rw [hsub, pow_one, hes1] at h1
    rw [h1]; ring
  have hd_ne : (p.natDegree : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have ha_eq : a = -(p.coeff (p.natDegree - 1) / (p.natDegree : ℂ)) := by
    rw [hcoeff_top]; field_simp
  rw [hq_lin, ha_eq, map_neg, sub_neg_eq_add]

/-- **Square-free analytic reduction of a monic polynomial family.**
Given a monic polynomial family `P z = monicOfCoeff (c · z)` of degree `d ≥ 1` with analytic
coefficients on `ball 0 ρ`, there exists a monic analytic family `Q z = monicOfCoeff (q · z)` of
degree `1 ≤ m ≤ d` on `ball 0 ρ` that is generically separable (`∃ z ∈ ball 0 ρ, (Q z).Separable`)
and has the exact same complex roots as `P z` at every point `z ∈ ball 0 ρ`. -/
theorem exists_squarefree_analytic_factor {d : ℕ} (hd : 1 ≤ d) {ρ : ℝ} (hρ : 0 < ρ)
    {c : Fin d → ℂ → ℂ} (hc : ∀ i, AnalyticOnNhd ℂ (c i) (ball 0 ρ)) :
    ∃ (m : ℕ) (q : Fin m → ℂ → ℂ), 1 ≤ m ∧ m ≤ d ∧
      (∀ i, AnalyticOnNhd ℂ (q i) (ball 0 ρ)) ∧
      (∃ z ∈ ball 0 ρ, (TauCeti.Polynomial.monicOfCoeff (fun i ↦ q i z)).Separable) ∧
      ∀ z ∈ ball 0 ρ, ∀ w : ℂ,
        (TauCeti.Polynomial.monicOfCoeff (fun i ↦ c i z)).eval w = 0 ↔
          (TauCeti.Polynomial.monicOfCoeff (fun i ↦ q i z)).eval w = 0 := by
  classical
  let P : ℂ → ℂ[X] := fun z ↦ TauCeti.Polynomial.monicOfCoeff (fun i ↦ c i z)
  have hP_mon (z : ℂ) : (P z).Monic := TauCeti.Polynomial.monic_monicOfCoeff _
  have hP_deg (z : ℂ) : (P z).natDegree = d := TauCeti.Polynomial.natDegree_monicOfCoeff _
  have hP_coeff (i : ℕ) : AnalyticOnNhd ℂ (fun z ↦ (P z).coeff i) (ball 0 ρ) := by
    by_cases hi : i < d
    · simpa only [P, TauCeti.Polynomial.coeff_monicOfCoeff _ (⟨i, hi⟩ : Fin d)] using hc ⟨i, hi⟩
    · by_cases hid : i = d
      · subst hid
        refine fun z _ ↦ (analyticAt_const (v := (1 : ℂ))).congr (Filter.Eventually.of_forall ?_)
        intro w; exact (hP_deg w ▸ (hP_mon w).coeff_natDegree).symm
      · refine fun z _ ↦ (analyticAt_const (v := (0 : ℂ))).congr (Filter.Eventually.of_forall ?_)
        intro w; exact (coeff_eq_zero_of_natDegree_lt (by rw [hP_deg w]; omega)).symm
  have hP'_coeff (i : ℕ) : AnalyticOnNhd ℂ (fun z ↦ (derivative (P z)).coeff i) (ball 0 ρ) := by
    intro z hz
    simp only [coeff_derivative]
    exact (hP_coeff (i + 1) z hz).mul analyticAt_const
  have hP'_deg (z : ℂ) : (derivative (P z)).natDegree = d - 1 := by
    have hlc : (P z).coeff d = 1 := hP_deg z ▸ (hP_mon z).coeff_natDegree
    have htop : (derivative (P z)).coeff (d - 1) = (d : ℂ) := by
      rw [coeff_derivative, show d - 1 + 1 = d by omega, hlc, one_mul,
        ← Nat.cast_add_one, show d - 1 + 1 = d by omega]
    refine le_antisymm ((natDegree_derivative_le _).trans (by rw [hP_deg z])) ?_
    exact le_natDegree_of_ne_zero (by rw [htop]; exact Nat.cast_ne_zero.mpr (by omega))
  -- Choose the minimal gcd degree achieved on `ball 0 ρ`.
  have hex : ∃ j : ℕ, ∃ z ∈ ball (0 : ℂ) ρ,
      (EuclideanDomain.gcd (P z) (derivative (P z))).natDegree = j :=
    ⟨_, 0, mem_ball_self hρ, rfl⟩
  set j₀ : ℕ := Nat.find hex
  obtain ⟨z₀, hz₀, hj₀_eq⟩ := Nat.find_spec hex
  have hj₀_eq' : (EuclideanDomain.gcd (P z₀) (derivative (P z₀))).natDegree = j₀ := hj₀_eq
  have hj₀_min : ∀ z ∈ ball (0 : ℂ) ρ,
      j₀ ≤ (EuclideanDomain.gcd (P z) (derivative (P z))).natDegree := fun z hz ↦
    Nat.find_min' hex ⟨z, hz, rfl⟩
  have hP'_ne (z : ℂ) : derivative (P z) ≠ 0 := by
    intro h0
    have htop : (derivative (P z)).coeff (d - 1) = (d : ℂ) := by
      rw [coeff_derivative, show d - 1 + 1 = d by omega,
        ← hP_deg z, (hP_mon z).coeff_natDegree, one_mul, ← Nat.cast_add_one,
        show (P z).natDegree - 1 + 1 = (P z).natDegree by rw [hP_deg z]; omega, hP_deg z]
    rw [h0, coeff_zero] at htop
    exact Nat.cast_ne_zero.mpr (by omega) htop.symm
  have hj₀_le : j₀ ≤ d - 1 := by
    rw [← hj₀_eq', ← hP'_deg z₀]
    exact natDegree_le_of_dvd (EuclideanDomain.gcd_dvd_right _ _) (hP'_ne z₀)
  -- Case 1: `j₀ = d - 1` (every fiber is a `d`-th power of a linear factor).
  by_cases hcase : j₀ = d - 1
  · refine ⟨1, fun _ z ↦ c ⟨d - 1, by omega⟩ z / (d : ℂ), le_rfl, hd,
      fun _ ↦ (hc ⟨d - 1, by omega⟩).div analyticOnNhd_const
        (fun _ _ ↦ Nat.cast_ne_zero.mpr (by omega)),
      ⟨0, mem_ball_self hρ, ?_⟩, fun z hz w ↦ ?_⟩
    · have hQ1 : TauCeti.Polynomial.monicOfCoeff
            (fun _ : Fin 1 ↦ c ⟨d - 1, by omega⟩ 0 / (d : ℂ)) =
          X - C (-(c ⟨d - 1, by omega⟩ 0 / (d : ℂ))) := by
        ext k
        rcases k with _ | _ | k'
        · have h0 := TauCeti.Polynomial.coeff_monicOfCoeff
            (fun _ : Fin 1 ↦ c ⟨d - 1, by omega⟩ 0 / (d : ℂ)) (0 : Fin 1)
          simp only [Fin.val_zero] at h0
          rw [h0, coeff_sub, coeff_X_zero, coeff_C_zero, zero_sub, neg_neg]
        · have h1 := (TauCeti.Polynomial.monic_monicOfCoeff
            (fun _ : Fin 1 ↦ c ⟨d - 1, by omega⟩ 0 / (d : ℂ))).coeff_natDegree
          rw [TauCeti.Polynomial.natDegree_monicOfCoeff] at h1
          rw [h1, coeff_sub, coeff_X_one, coeff_C_succ, sub_zero]
        · rw [coeff_eq_zero_of_natDegree_lt
            (by rw [TauCeti.Polynomial.natDegree_monicOfCoeff]; omega),
            coeff_sub, coeff_X, coeff_C]
          simp
      rw [hQ1]
      exact separable_X_sub_C
    · have hspec := monic_divByMonic_gcd_derivative_spec (hP_mon z) (by rw [hP_deg z]; exact hd)
      have hg_deg : (normalize (EuclideanDomain.gcd (P z) (derivative (P z)))).natDegree =
          (P z).natDegree - 1 := by
        rw [natDegree_normalize, hP_deg z]
        exact le_antisymm
          ((natDegree_le_of_dvd (EuclideanDomain.gcd_dvd_right _ _) (hP'_ne z)).trans
            (hP'_deg z).le)
          (hcase ▸ hj₀_min z hz)
      have hq_eq := hspec.2.2.2.2.2.2.2.2 hg_deg
      rw [hP_deg z] at hq_eq
      have hQ_eq : TauCeti.Polynomial.monicOfCoeff
            (fun _ : Fin 1 ↦ c ⟨d - 1, by omega⟩ z / (d : ℂ)) =
          P z /ₘ normalize (EuclideanDomain.gcd (P z) (derivative (P z))) := by
        rw [hq_eq]
        ext k
        rcases k with _ | _ | k'
        · have h0 := TauCeti.Polynomial.coeff_monicOfCoeff
            (fun _ : Fin 1 ↦ c ⟨d - 1, by omega⟩ z / (d : ℂ)) (0 : Fin 1)
          simp only [Fin.val_zero] at h0
          rw [h0, coeff_add, coeff_X_zero, coeff_C_zero, zero_add]
          exact congrArg (· / (d : ℂ))
            (TauCeti.Polynomial.coeff_monicOfCoeff (fun i ↦ c i z) ⟨d - 1, by omega⟩).symm
        · have h1 := (TauCeti.Polynomial.monic_monicOfCoeff
            (fun _ : Fin 1 ↦ c ⟨d - 1, by omega⟩ z / (d : ℂ))).coeff_natDegree
          rw [TauCeti.Polynomial.natDegree_monicOfCoeff] at h1
          rw [h1, coeff_add, coeff_X_one, coeff_C_succ, add_zero]
        · rw [coeff_eq_zero_of_natDegree_lt
            (by rw [TauCeti.Polynomial.natDegree_monicOfCoeff]; omega),
            coeff_add, coeff_X, coeff_C]
          simp
      rw [hQ_eq]
      exact hspec.2.2.2.2.2.2.1 w
  -- Case 2: `j₀ < d - 1`, so `j₀ < min d (d - 1)` and subresultant recovery applies on `U*`.
  · have hj₀_lt : j₀ < min d (d - 1) := by omega
    let h : ℂ → ℂ := fun z ↦ psc (P z) (derivative (P z)) d (d - 1) j₀
    have hh_an : AnalyticOnNhd ℂ h (ball 0 ρ) := fun z hz ↦
      analyticAt_psc (fun i _ ↦ hP_coeff i z hz) (fun i _ ↦ hP'_coeff i z hz) j₀
    have hh_z₀ : h z₀ ≠ 0 := by
      dsimp only [h]
      rw [← hj₀_eq']
      exact psc_natDegree_gcd_ne_zero (hP_mon z₀).ne_zero (hP_deg z₀) (hP'_deg z₀).le
    let Ustar : Set ℂ := {z ∈ ball 0 ρ | h z ≠ 0}
    have hUstar_open : IsOpen Ustar :=
      hh_an.continuousOn.isOpen_inter_preimage isOpen_ball isOpen_compl_singleton
    have hdeg_Ustar : ∀ z ∈ Ustar,
        (EuclideanDomain.gcd (P z) (derivative (P z))).natDegree = j₀ := fun z hz ↦ by
      refine le_antisymm ?_ (hj₀_min z hz.1)
      by_contra hgt
      push Not at hgt
      exact hz.2 (psc_eq_zero_of_lt_natDegree_gcd (hP_deg z).le (hP'_deg z).le hgt)
    let G : ℂ → ℂ[X] := fun z ↦
      C (h z)⁻¹ * subresultant (P z) (derivative (P z)) d (d - 1) j₀
    have hG_eq : ∀ z ∈ Ustar, G z = normalize (EuclideanDomain.gcd (P z) (derivative (P z))) := by
      intro z hz
      have hsub := subresultant_natDegree_gcd (hP_deg z).le (hP'_deg z).le
        (by rw [hdeg_Ustar z hz]; exact hj₀_lt)
      rw [hdeg_Ustar z hz] at hsub
      dsimp only [G, h]
      rw [hsub, ← mul_assoc, ← C_mul, inv_mul_cancel₀ hz.2, map_one, one_mul]
    have hG_an : ∀ i ≤ j₀, AnalyticOnNhd ℂ (fun z ↦ (G z).coeff i) Ustar := by
      intro i _ z hz
      simp only [G, coeff_C_mul]
      exact ((hh_an z hz.1).inv hz.2).fun_mul
        (analyticAt_coeff_subresultant (fun k _ ↦ hP_coeff k z hz.1)
          (fun k _ ↦ hP'_coeff k z hz.1) j₀ i)
    let m : ℕ := d - j₀
    have hm_pos : 1 ≤ m := by omega
    have hm_le : m ≤ d := Nat.sub_le d j₀
    let Qraw : ℂ → ℂ[X] := fun z ↦ P z /ₘ G z
    have hQraw_spec : ∀ z ∈ Ustar, (Qraw z).Monic ∧ (Qraw z).natDegree = m ∧
        (Qraw z).Separable ∧ (∀ w : ℂ, (P z).IsRoot w ↔ (Qraw z).IsRoot w) ∧
        P z ∣ (Qraw z) ^ d ∧ Qraw z ∣ P z := by
      intro z hz
      have hspec := monic_divByMonic_gcd_derivative_spec (hP_mon z) (by rw [hP_deg z]; exact hd)
      have hGq := hG_eq z hz
      have hQeq : Qraw z = P z /ₘ normalize (EuclideanDomain.gcd (P z) (derivative (P z))) := by
        dsimp only [Qraw]; rw [hGq]
      have hg_deg : (normalize (EuclideanDomain.gcd (P z) (derivative (P z)))).natDegree = j₀ := by
        rw [natDegree_normalize, hdeg_Ustar z hz]
      refine ⟨hQeq ▸ hspec.2.1, ?_, hQeq ▸ hspec.2.2.2.2.2.1, hQeq ▸ hspec.2.2.2.2.2.2.1,
        ?_, ⟨G z, by rw [hGq, hQeq, mul_comm, hspec.2.2.1]⟩⟩
      · rw [hQeq, hspec.2.2.2.1, hP_deg z, hg_deg]
      · simpa only [hQeq, hP_deg z] using hspec.2.2.2.2.2.2.2.1
    have hQraw_an : ∀ k : ℕ, AnalyticOnNhd ℂ (fun z ↦ (Qraw z).coeff k) Ustar := by
      intro k z hz
      refine analyticAt_coeff_divByMonic_of_natDegree_eq (by omega : j₀ ≤ d)
        (fun i _ ↦ hP_coeff i z hz.1) (fun i hi ↦ hG_an i hi z hz)
        (Eventually.of_forall fun w ↦ (hP_deg w).le) ?_ ?_ k
      · filter_upwards [hUstar_open.mem_nhds hz] with w hw
        rw [hG_eq w hw]
        exact monic_normalize fun h0 ↦ (hP_mon w).ne_zero (EuclideanDomain.gcd_eq_zero_iff.mp h0).1
      · filter_upwards [hUstar_open.mem_nhds hz] with w hw
        rw [hG_eq w hw, natDegree_normalize, hdeg_Ustar w hw]
    -- Extend each lower coefficient of `Qraw` across the isolated zeros of `h` on `ball 0 ρ`.
    let q : Fin m → ℂ → ℂ := fun i z ↦
      if z ∈ Ustar then (Qraw z).coeff i.val
      else limUnder (𝓝[≠] z) (fun ζ ↦ (Qraw ζ).coeff i.val)
    have hq_eq_Ustar : ∀ i (z : ℂ), z ∈ Ustar → q i z = (Qraw z).coeff i.val := fun i z hz ↦ by
      simp [q, hz]
    have hq_an : ∀ i : Fin m, AnalyticOnNhd ℂ (q i) (ball 0 ρ) := by
      intro i
      -- Show `DifferentiableOn ℂ (q i) (ball 0 ρ)` and use `DifferentiableOn.analyticOnNhd`.
      refine DifferentiableOn.analyticOnNhd (fun a ha ↦ ?_) isOpen_ball
      by_cases haU : a ∈ Ustar
      · refine (((hQraw_an i.val a haU).differentiableAt).congr_of_eventuallyEq ?_)
          |>.differentiableWithinAt
        filter_upwards [hUstar_open.mem_nhds haU] with z hz
        exact hq_eq_Ustar i z hz
      · -- `a` is an isolated zero of `h` in `ball 0 ρ`.
        have hev_ne : ∀ᶠ z in 𝓝[≠] a, h z ≠ 0 :=
          (hh_an a ha).eventually_eq_zero_or_eventually_ne_zero.resolve_left fun hzero ↦ hh_z₀
            (hh_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero
              (convex_ball 0 ρ).isPreconnected ha hzero hz₀)
        obtain ⟨r₁, hr₁, hr₁_sub⟩ := Metric.mem_nhds_iff.mp
          (inter_mem (isOpen_ball.mem_nhds ha) (eventually_nhdsWithin_iff.mp hev_ne))
        have hball_U : ∀ z ∈ ball a r₁ \ {a}, z ∈ Ustar := fun z hz ↦
          ⟨(hr₁_sub hz.1).1, (hr₁_sub hz.1).2 hz.2⟩
        -- Bound `‖c j z‖` on `closedBall a (r₁ / 2)` to apply removable singularity.
        have hc_cont : ContinuousOn (fun z : ℂ ↦ fun j : Fin d ↦ c j z) (closedBall a (r₁ / 2)) :=
          continuousOn_pi.mpr fun j ↦ (hc j).continuousOn.mono
            (fun z hz ↦ (hr₁_sub (ball_subset_ball (by linarith)
              (closedBall_subset_ball (by linarith : r₁ / 2 < r₁) hz))).1)
        obtain ⟨M, hM⟩ := (isCompact_closedBall a (r₁ / 2)).exists_bound_of_continuousOn hc_cont
        have hM_nn : 0 ≤ max M 0 := le_max_right M 0
        have hbdd : BddAbove (norm ∘ (fun z ↦ (Qraw z).coeff i.val) '' (ball a (r₁ / 2) \ {a}))
          := by
          refine ⟨(1 + (max M 0 + 1)) ^ m, ?_⟩
          rintro _ ⟨z, ⟨hzb, hzne⟩, rfl⟩
          have hzU : z ∈ Ustar := hball_U z ⟨ball_subset_ball (by linarith) hzb, hzne⟩
          obtain ⟨hQm, hQd, _, hQr, _, _⟩ := hQraw_spec z hzU
          have hQprod : ((Qraw z).roots.map fun α ↦ X - C α).prod = Qraw z :=
            prod_multiset_X_sub_C_of_monic_of_roots_card_eq hQm
              (IsAlgClosed.splits _).natDegree_eq_card_roots.symm
          have hroot_bd : ∀ α ∈ (Qraw z).roots, ‖α‖ ≤ max M 0 + 1 := fun α hα ↦ by
            have hαP : (P z).IsRoot α := (hQr α).mpr ((mem_roots hQm.ne_zero).mp hα)
            have hlt := TauCeti.Polynomial.norm_lt_of_isRoot_monicOfCoeff (fun j ↦ c j z) hαP
            have hcz : ‖fun j : Fin d ↦ c j z‖ ≤ M := hM z (ball_subset_closedBall hzb)
            linarith [le_max_left M 0]
          have hcard : (Qraw z).roots.card = m :=
            (IsAlgClosed.splits _).natDegree_eq_card_roots.symm.trans hQd
          simpa only [Function.comp_apply, hQprod, hcard] using
            norm_coeff_multiset_prod_X_sub_C_le (Qraw z).roots (by positivity) hroot_bd i.val
        have hdiff_upd : DifferentiableAt ℂ
            (Function.update (fun z ↦ (Qraw z).coeff i.val) a
              (limUnder (𝓝[≠] a) (fun ζ ↦ (Qraw ζ).coeff i.val))) a := by
          have hdo := Complex.differentiableOn_update_limUnder_of_bddAbove
            (ball_mem_nhds a (half_pos hr₁))
            (fun z hz ↦ (hQraw_an i.val z (hball_U z ⟨ball_subset_ball (by linarith) hz.1, hz.2⟩))
              |>.differentiableAt.differentiableWithinAt) hbdd
          exact hdo.differentiableAt (ball_mem_nhds a (half_pos hr₁))
        refine (hdiff_upd.congr_of_eventuallyEq ?_).differentiableWithinAt
        filter_upwards [ball_mem_nhds a hr₁] with z hz
        by_cases hza : z = a
        · subst hza; simp [q, haU]
        · simp [Function.update_of_ne hza, q, hball_U z ⟨hz, hza⟩]
    let Q : ℂ → ℂ[X] := fun z ↦ TauCeti.Polynomial.monicOfCoeff (fun i ↦ q i z)
    have hQ_mon (z : ℂ) : (Q z).Monic := TauCeti.Polynomial.monic_monicOfCoeff _
    have hQ_deg (z : ℂ) : (Q z).natDegree = m := TauCeti.Polynomial.natDegree_monicOfCoeff _
    have hQ_eq_Ustar : ∀ z ∈ Ustar, Q z = Qraw z := fun z hz ↦ by
      obtain ⟨hQm, hQd, _⟩ := hQraw_spec z hz
      rw [← TauCeti.Polynomial.monicOfCoeff_coeff hQm hQd]
      exact congrArg _ (funext fun i ↦ hq_eq_Ustar i z hz)
    have hQ_coeff (i : ℕ) : AnalyticOnNhd ℂ (fun z ↦ (Q z).coeff i) (ball 0 ρ) := by
      by_cases hi : i < m
      · simpa only [Q, TauCeti.Polynomial.coeff_monicOfCoeff _ (⟨i, hi⟩ : Fin m)] using
          hq_an ⟨i, hi⟩
      · by_cases him : i = m
        · subst him
          exact fun z _ ↦ (analyticAt_const (v := (1 : ℂ))).congr (Eventually.of_forall fun w ↦
            (hQ_deg w ▸ (hQ_mon w).coeff_natDegree).symm)
        · exact fun z _ ↦ (analyticAt_const (v := (0 : ℂ))).congr (Eventually.of_forall fun w ↦
            (coeff_eq_zero_of_natDegree_lt (by rw [hQ_deg w]; omega)).symm)
    have hQd_coeff (i : ℕ) : AnalyticOnNhd ℂ (fun z ↦ ((Q z) ^ d).coeff i) (ball 0 ρ) := by
      have hpow : ∀ n : ℕ, ∀ k : ℕ, AnalyticOnNhd ℂ (fun z ↦ ((Q z) ^ n).coeff k) (ball 0 ρ) := by
        intro n
        induction n with
        | zero =>
          intro k
          simp only [pow_zero, coeff_one]
          split_ifs <;> exact analyticOnNhd_const
        | succ n ih =>
          intro k z hz
          simp only [pow_succ, coeff_mul]
          exact Finset.analyticAt_fun_sum _ fun a _ ↦ (ih a.1 z hz).fun_mul (hQ_coeff a.2 z hz)
      exact hpow d i
    -- Both remainders `P %ₘ Q` and `Q ^ d %ₘ P` are analytic on `ball 0 ρ` and vanish on `Ustar`.
    have hrem1_zero : ∀ z ∈ ball (0 : ℂ) ρ, P z %ₘ Q z = 0 := by
      intro z hz
      ext k
      have han : AnalyticOnNhd ℂ (fun w ↦ (P w %ₘ Q w).coeff k) (ball 0 ρ) := fun w hw ↦
        analyticAt_coeff_modByMonic_of_natDegree_eq hm_le
          (fun i _ ↦ hP_coeff i w hw) (fun i _ ↦ hQ_coeff i w hw)
          (Eventually.of_forall fun u ↦ (hP_deg u).le)
          (Eventually.of_forall hQ_mon) (Eventually.of_forall hQ_deg) k
      have hev : (fun w ↦ (P w %ₘ Q w).coeff k) =ᶠ[𝓝 z₀] 0 := by
        filter_upwards [hUstar_open.mem_nhds ⟨hz₀, hh_z₀⟩] with w hw
        have hdvd : Q w ∣ P w := hQ_eq_Ustar w hw ▸ (hQraw_spec w hw).2.2.2.2.2
        rw [(modByMonic_eq_zero_iff_dvd (hQ_mon w)).mpr hdvd, coeff_zero]; rfl
      exact han.eqOn_zero_of_preconnected_of_eventuallyEq_zero
        (convex_ball 0 ρ).isPreconnected hz₀ hev hz
    have hrem2_zero : ∀ z ∈ ball (0 : ℂ) ρ, (Q z) ^ d %ₘ P z = 0 := by
      intro z hz
      ext k
      have hQdd : ∀ u, ((Q u) ^ d).natDegree ≤ m * d := fun u ↦ by
        rw [natDegree_pow, hQ_deg u]; ring_nf; exact le_rfl
      have hdm : d ≤ m * d := Nat.le_mul_of_pos_left d (by omega)
      have han : AnalyticOnNhd ℂ (fun w ↦ ((Q w) ^ d %ₘ P w).coeff k) (ball 0 ρ) := fun w hw ↦
        analyticAt_coeff_modByMonic_of_natDegree_eq hdm
          (fun i _ ↦ hQd_coeff i w hw) (fun i _ ↦ hP_coeff i w hw)
          (Eventually.of_forall hQdd)
          (Eventually.of_forall hP_mon) (Eventually.of_forall hP_deg) k
      have hev : (fun w ↦ ((Q w) ^ d %ₘ P w).coeff k) =ᶠ[𝓝 z₀] 0 := by
        filter_upwards [hUstar_open.mem_nhds ⟨hz₀, hh_z₀⟩] with w hw
        have hdvd : P w ∣ (Q w) ^ d := hQ_eq_Ustar w hw ▸ (hQraw_spec w hw).2.2.2.2.1
        rw [(modByMonic_eq_zero_iff_dvd (hP_mon w)).mpr hdvd, coeff_zero]; rfl
      exact han.eqOn_zero_of_preconnected_of_eventuallyEq_zero
        (convex_ball 0 ρ).isPreconnected hz₀ hev hz
    refine ⟨m, q, hm_pos, hm_le, hq_an, ⟨z₀, hz₀, ?_⟩, fun z hz w ↦ ?_⟩
    · change (Q z₀).Separable
      rw [hQ_eq_Ustar z₀ ⟨hz₀, hh_z₀⟩]
      exact (hQraw_spec z₀ ⟨hz₀, hh_z₀⟩).2.2.1
    · have hdvd1 : Q z ∣ P z := (modByMonic_eq_zero_iff_dvd (hQ_mon z)).mp (hrem1_zero z hz)
      have hdvd2 : P z ∣ (Q z) ^ d := (modByMonic_eq_zero_iff_dvd (hP_mon z)).mp (hrem2_zero z hz)
      constructor
      · intro hPw
        rcases hdvd2 with ⟨R, hR⟩
        have hpow0 : ((Q z).eval w) ^ d = 0 := by
          rw [← eval_pow, hR, eval_mul, hPw, zero_mul]
        exact eq_zero_of_pow_eq_zero hpow0
      · intro hQw
        rcases hdvd1 with ⟨R, hR⟩
        change (P z).eval w = 0
        rw [hR, eval_mul, hQw, zero_mul]

end SquareFreeSec

/-! ### Section 2: Global Weierstrass Zero Polynomial on `ball 0 ρ₁ ×ˢ closedBall 0 ρ₂` -/

section GlobalWeierstrassSec

private noncomputable def globZeroDivisor {g : ℂ → ℂ} {R : ℝ}
    (hg : AnalyticOnNhd ℂ g (closedBall 0 R)) : ℂ →₀ ℕ :=
  Finsupp.ofSupportFinite (fun z ↦ (MeromorphicOn.divisor g (ball 0 R) z).toNat) <|
    (MeromorphicOn.divisor_ball_support_finite hg.meromorphicOn).subset fun z hz ↦
      Function.mem_support.2 fun h0 ↦ Function.mem_support.1 hz (by simp [h0])

private noncomputable def globZeroMultiset {g : ℂ → ℂ} {R : ℝ}
    (hg : AnalyticOnNhd ℂ g (closedBall 0 R)) : Multiset ℂ :=
  (globZeroDivisor hg).toMultiset

private lemma natCast_globZeroDivisor_apply {g : ℂ → ℂ} {R : ℝ}
    (hg : AnalyticOnNhd ℂ g (closedBall 0 R)) (z : ℂ) :
    (globZeroDivisor hg z : ℤ) = MeromorphicOn.divisor g (ball 0 R) z :=
  Int.toNat_of_nonneg
    (MeromorphicOn.AnalyticOnNhd.divisor_nonneg (hg.mono ball_subset_closedBall) z)

private lemma mem_ball_of_mem_globZeroMultiset {g : ℂ → ℂ} {R : ℝ}
    (hg : AnalyticOnNhd ℂ g (closedBall 0 R)) {α : ℂ} (hα : α ∈ globZeroMultiset hg) :
    α ∈ ball 0 R := by
  rw [globZeroMultiset, Finsupp.mem_toMultiset, Finsupp.mem_support_iff] at hα
  exact (MeromorphicOn.divisor g (ball 0 R)).supportWithinDomain
    (Function.mem_support.2 fun h0 ↦ hα (by simp [globZeroDivisor, h0]))

private lemma meromorphicOrderAt_eq_count_globZeroMultiset {g : ℂ → ℂ} {R : ℝ}
    (hg : AnalyticOnNhd ℂ g (closedBall 0 R)) (hsphere : ∀ ζ ∈ sphere 0 R, g ζ ≠ 0)
    {z : ℂ} (hz : z ∈ closedBall 0 R) :
    meromorphicOrderAt g z = ((Multiset.count z (globZeroMultiset hg) : ℕ) : WithTop ℤ) := by
  classical
  rcases (ball_union_sphere (x := (0 : ℂ)) (ε := R) ▸ hz) with hzb | hzs
  · rw [← WithTop.coe_untop₀_of_ne_top
        (hg.meromorphicOrderAt_ne_top_of_forall_mem_sphere_ne_zero hsphere hz),
      ← (hg.mono ball_subset_closedBall).meromorphicOn.divisor_apply hzb,
      ← natCast_globZeroDivisor_apply hg z, globZeroMultiset, Finsupp.count_toMultiset]
    rfl
  · have hc0 : Multiset.count z (globZeroMultiset hg) = 0 := Multiset.count_eq_zero.2 fun hmem ↦
      (mem_ball.1 (mem_ball_of_mem_globZeroMultiset hg hmem)).ne (mem_sphere.1 hzs)
    rw [(hg z hz).meromorphicOrderAt_eq, (hg z hz).analyticOrderAt_eq_zero.2 (hsphere z hzs), hc0]
    simp

private lemma sum_map_globZeroMultiset_eq_circleIntegral {g φ : ℂ → ℂ} {R : ℝ} (hR : 0 < R)
    (hg : AnalyticOnNhd ℂ g (closedBall 0 R)) (hsphere : ∀ ζ ∈ sphere 0 R, g ζ ≠ 0)
    (hφ : AnalyticOnNhd ℂ φ (closedBall 0 R)) :
    ((globZeroMultiset hg).map φ).sum = (2 * π * I)⁻¹ * ∮ ζ in C(0, R), φ ζ * logDeriv g ζ := by
  classical
  set S := (globZeroDivisor hg).support
  have hgb : AnalyticOnNhd ℂ g (ball 0 R) := hg.mono ball_subset_closedBall
  have hS_ball : (S : Set ℂ) ⊆ ball 0 R := fun z hz ↦
    mem_ball_of_mem_globZeroMultiset hg ((Finsupp.mem_toMultiset _ _).2 hz)
  have hsupp : ∀ z ∈ closedBall 0 R,
      meromorphicOrderAt (fun ζ ↦ φ ζ * logDeriv g ζ) z < 0 → z ∈ S := by
    intro z hz hneg
    by_contra hzS
    have hc0 : Multiset.count z (globZeroMultiset hg) = 0 := by
      rw [globZeroMultiset, Finsupp.count_toMultiset]
      exact Finsupp.notMem_support_iff.1 hzS
    have hord0 := meromorphicOrderAt_eq_count_globZeroMultiset hg hsphere hz
    rw [hc0, (hg z hz).meromorphicOrderAt_eq] at hord0
    have hgz : g z ≠ 0 := (hg z hz).analyticOrderAt_eq_zero.1 (by simpa using hord0)
    exact not_le_of_gt hneg
      ((hφ z hz).fun_mul (AnalyticAt.logDeriv (hg z hz) hgz)
        |>.meromorphicOrderAt_nonneg)
  have hres := TauCeti.Contour.classicalResidueTheorem_circle_of_meromorphicOrderAt_neg
    (f := fun ζ ↦ φ ζ * logDeriv g ζ) hR S
    (hφ.meromorphicOn.mul hg.meromorphicOn.logDeriv) hS_ball hsupp
  have hsum_multiset : ((globZeroMultiset hg).map φ).sum =
      ∑ s ∈ S, (MeromorphicOn.divisor g (ball 0 R) s : ℂ) * φ s := by
    rw [globZeroMultiset, Finsupp.toMultiset_map, Finsupp.sum_toMultiset,
      Finsupp.sum_mapDomain_index (h := fun b n ↦ n • b)
        (fun _ ↦ zero_nsmul _) (fun b m n ↦ add_nsmul b m n), Finsupp.sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [nsmul_eq_mul, ← Int.cast_natCast, natCast_globZeroDivisor_apply]
  have hsum_res : ∑ s ∈ S, TauCeti.Contour.residue (fun ζ ↦ φ ζ * logDeriv g ζ) s =
      ∑ s ∈ S, (MeromorphicOn.divisor g (ball 0 R) s : ℂ) * φ s := by
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hsb := hS_ball hs
    have hsc := ball_subset_closedBall hsb
    have hord : meromorphicOrderAt g s = (MeromorphicOn.divisor g (ball 0 R) s : WithTop ℤ) := by
      rw [hgb.meromorphicOn.divisor_apply hsb, WithTop.coe_untop₀_of_ne_top
        (hg.meromorphicOrderAt_ne_top_of_forall_mem_sphere_ne_zero hsphere hsc)]
    have hgs := (hg s hsc).meromorphicAt
    have hlim := ((hφ s hsc).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).mul
      (TauCeti.Contour.tendsto_sub_mul_nhds_residue hgs.logDeriv
        (by simpa using TauCeti.Contour.neg_one_le_meromorphicOrderAt_logDeriv hgs))
    rw [TauCeti.Contour.residue_logDeriv_eq_meromorphicOrderAt hgs hord, mul_comm (φ s)] at hlim
    exact TauCeti.Contour.residue_eq_of_tendsto_sub_mul ((hφ s hsc).meromorphicAt.mul hgs.logDeriv)
      (hlim.congr fun ζ ↦ by ring)
  rw [hres, hsum_res, inv_mul_cancel_left₀ two_pi_I_ne_zero, hsum_multiset]

/-- **Global Weierstrass zero polynomial on `ball 0 ρ₁ ×ˢ closedBall 0 ρ₂`.**
If `g : ℂ × ℂ → ℂ` is analytic on `ball 0 ρ₁ ×ˢ closedBall 0 ρ₂` and nonvanishing on
`ball 0 ρ₁ ×ˢ sphere 0 ρ₂`, there exist `d : ℕ` and analytic coefficients `c : Fin d → ℂ → ℂ` on
`ball 0 ρ₁` such that for all `x ∈ ball 0 ρ₁`:
1. every complex root of `monicOfCoeff (c · x)` lies in `ball 0 ρ₂`;
2. for all `w ∈ ball 0 ρ₂`, `g (x, w) = 0 ↔ (monicOfCoeff (c · x)).eval w = 0`. -/
theorem exists_global_weierstrass_poly {ρ₁ ρ₂ : ℝ} (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂)
    {g : ℂ × ℂ → ℂ}
    (hg_an : ∀ x ∈ ball (0 : ℂ) ρ₁, ∀ w ∈ closedBall (0 : ℂ) ρ₂, AnalyticAt ℂ g (x, w))
    (hg_sphere : ∀ x ∈ ball (0 : ℂ) ρ₁, ∀ ζ ∈ sphere (0 : ℂ) ρ₂, g (x, ζ) ≠ 0) :
    ∃ (d : ℕ) (c : Fin d → ℂ → ℂ), (∀ i, AnalyticOnNhd ℂ (c i) (ball 0 ρ₁)) ∧
      (∀ x ∈ ball (0 : ℂ) ρ₁, ∀ w : ℂ,
        (TauCeti.Polynomial.monicOfCoeff (fun i ↦ c i x)).eval w = 0 → w ∈ ball (0 : ℂ) ρ₂) ∧
      (∀ x ∈ ball (0 : ℂ) ρ₁, ∀ w ∈ ball (0 : ℂ) ρ₂,
        g (x, w) = 0 ↔ (TauCeti.Polynomial.monicOfCoeff (fun i ↦ c i x)).eval w = 0) := by
  classical
  have hgx_an {x : ℂ} (hx : x ∈ ball (0 : ℂ) ρ₁) :
      AnalyticOnNhd ℂ (fun w ↦ g (x, w)) (closedBall 0 ρ₂) :=
    fun w hw ↦ (hg_an x hx w hw).curry_right
  let Z : ℂ → Multiset ℂ := fun x ↦ if hx : x ∈ ball 0 ρ₁ then globZeroMultiset (hgx_an hx) else 0
  have hZ_eq {x : ℂ} (hx : x ∈ ball (0 : ℂ) ρ₁) : Z x = globZeroMultiset (hgx_an hx) :=
    dite_eq_left hx
  have hpow_int (k : ℕ) {x : ℂ} (hx : x ∈ ball (0 : ℂ) ρ₁) : ((Z x).map (· ^ k)).sum =
      (2 * π * I)⁻¹ * ∮ ζ in C(0, ρ₂), ζ ^ k * (fderiv ℂ g (x, ζ) (0, 1) / g (x, ζ)) := by
    rw [hZ_eq hx, sum_map_globZeroMultiset_eq_circleIntegral hρ₂ (hgx_an hx) (hg_sphere x hx)
      (fun z _ ↦ by simpa using (analyticAt_id (𝕜 := ℂ) (z := z)).fun_pow k)]
    refine congrArg (_ * ·) (circleIntegral.integral_congr hρ₂.le fun ζ hζ ↦ ?_)
    have hderiv : deriv (fun w ↦ g (x, w)) ζ = fderiv ℂ g (x, ζ) (0, 1) :=
      ((hg_an x hx ζ (sphere_subset_closedBall hζ)).differentiableAt.hasFDerivAt.comp_hasDerivAt
        ζ ((hasDerivAt_const ζ x).prodMk (hasDerivAt_id' ζ))).deriv
    rw [logDeriv_apply, hderiv]
  have hpow_an (k : ℕ) : AnalyticOnNhd ℂ (fun x ↦ ((Z x).map (· ^ k)).sum) (ball 0 ρ₁) := by
    refine AnalyticOnNhd.congr isOpen_ball (fun x hx ↦ ?_) fun x hx ↦ (hpow_int k hx).symm
    refine analyticAt_const.fun_mul (TauCeti.analyticAt_circleIntegral
      (f := fun q : ℂ × ℂ ↦ q.2 ^ k * (fderiv ℂ g q (0, 1) / g q)) fun ζ hζ ↦ ?_)
    rw [abs_of_pos hρ₂] at hζ
    have hgp := hg_an x hx ζ (sphere_subset_closedBall hζ)
    exact (analyticAt_snd.fun_pow k).fun_mul
      ((((ContinuousLinearMap.apply ℂ ℂ ((0 : ℂ), (1 : ℂ))).analyticAt _).comp_of_eq
        hgp.fderiv rfl).fun_div hgp (hg_sphere x hx ζ hζ))
  let d : ℕ := (Z 0).card
  have hcard {x : ℂ} (hx : x ∈ ball (0 : ℂ) ρ₁) : (Z x).card = d := by
    have hcont : ContinuousOn (fun x ↦ (Z x).card) (ball 0 ρ₁) :=
      Nat.isClosedEmbedding_coe_real.isInducing.continuousOn_iff.2
        ((Complex.continuous_re.comp_continuousOn (hpow_an 0).continuousOn).congr fun _ _ ↦ by simp)
    exact (convex_ball (0 : ℂ) ρ₁).isPreconnected.constant hcont hx (mem_ball_self hρ₁)
  let c : Fin d → ℂ → ℂ := fun i x ↦ (-1) ^ (d - (i : ℕ)) * (Z x).esymm (d - (i : ℕ))
  have hmonic {x : ℂ} (hx : x ∈ ball (0 : ℂ) ρ₁) :
      TauCeti.Polynomial.monicOfCoeff (fun i ↦ c i x) =
        ((Z x).map (fun α ↦ X - C α)).prod := by
    rw [← TauCeti.Polynomial.monicOfCoeff_coeff
      (monic_multiset_prod_of_monic _ _ fun α _ ↦ monic_X_sub_C α)
      ((natDegree_multiset_prod_X_sub_C_eq_card _).trans (hcard hx))]
    exact congrArg _ (funext fun i ↦ by
      rw [Multiset.prod_X_sub_C_coeff (Z x) (by rw [hcard hx]; exact i.isLt.le), hcard hx])
  refine ⟨d, c, fun i x hx ↦ analyticAt_const.fun_mul
    (TauCeti.analyticAt_esymm_of_forall_analyticAt_sum_map_pow _ fun j _ _ ↦ hpow_an j x hx),
    fun x hx w hw ↦ ?_, fun x hx w hw ↦ ?_⟩
  · rw [hmonic hx, eval_multiset_prod, Multiset.prod_eq_zero_iff] at hw
    rcases Multiset.mem_map.mp hw with ⟨p, hp, hpw⟩
    rcases Multiset.mem_map.mp hp with ⟨α, hα, rfl⟩
    have heq : w = α := by
      simpa only [eval_sub, eval_X, eval_C, sub_eq_zero] using hpw
    subst heq
    exact mem_ball_of_mem_globZeroMultiset (hgx_an hx) (hZ_eq hx ▸ hα)
  · rw [hmonic hx, eval_multiset_prod, Multiset.prod_eq_zero_iff]
    have hmem_iff :
        (0 : ℂ) ∈ ((Z x).map fun α ↦ X - C α).map (Polynomial.eval w) ↔ w ∈ Z x := by
      simp only [Multiset.mem_map]
      constructor
      · rintro ⟨_, ⟨α, hα, rfl⟩, hwa⟩
        have hwa' : w = α := by simpa only [eval_sub, eval_X, eval_C, sub_eq_zero] using hwa
        exact hwa' ▸ hα
      · intro hwZ
        exact ⟨X - C w, ⟨w, hwZ, rfl⟩, by simp only [eval_sub, eval_X, eval_C, sub_self]⟩
    rw [hmem_iff, hZ_eq hx, ← Multiset.count_pos]
    have hord := meromorphicOrderAt_eq_count_globZeroMultiset (hgx_an hx) (hg_sphere x hx)
      (ball_subset_closedBall hw)
    rw [(hgx_an hx w (ball_subset_closedBall hw)).meromorphicOrderAt_eq] at hord
    constructor
    · intro hgw
      have hne0 : analyticOrderAt (fun u ↦ g (x, u)) w ≠ 0 := fun h0 ↦
        ((hgx_an hx w (ball_subset_closedBall hw)).analyticOrderAt_eq_zero.mp h0) hgw
      by_contra hc0
      have h0 : Multiset.count w (globZeroMultiset (hgx_an hx)) = 0 := by omega
      rw [h0] at hord
      exact hne0 (by simpa using hord)
    · intro hpos
      by_contra hne
      have h0 : analyticOrderAt (fun u ↦ g (x, u)) w = 0 :=
        (hgx_an hx w (ball_subset_closedBall hw)).analyticOrderAt_eq_zero.mpr hne
      rw [h0] at hord
      have : Multiset.count w (globZeroMultiset (hgx_an hx)) = 0 := by simpa using hord.symm
      omega

end GlobalWeierstrassSec

/-! ### Section 3: Discriminant Locus and Puiseux Parameterization -/

section PuiseuxGeometrySec

/-- Every coefficient of a monic polynomial family with analytic coefficients is analytic. -/
theorem analyticOnNhd_coeff_monicOfCoeff {m : ℕ} {U : Set ℂ} {q : Fin m → ℂ → ℂ}
    (hq : ∀ i, AnalyticOnNhd ℂ (q i) U) (i : ℕ) :
    AnalyticOnNhd ℂ (fun z ↦ (TauCeti.Polynomial.monicOfCoeff (fun j ↦ q j z)).coeff i) U := by
  by_cases hi : i < m
  · simpa only [TauCeti.Polynomial.coeff_monicOfCoeff _ (⟨i, hi⟩ : Fin m)] using hq ⟨i, hi⟩
  · by_cases him : i = m
    · subst him
      exact fun z _ ↦ (analyticAt_const (v := (1 : ℂ))).congr (Eventually.of_forall fun w ↦
        ((TauCeti.Polynomial.natDegree_monicOfCoeff (fun j ↦ q j w) ▸
          (TauCeti.Polynomial.monic_monicOfCoeff (fun j ↦ q j w)).coeff_natDegree)).symm)
    · exact fun z _ ↦ (analyticAt_const (v := (0 : ℂ))).congr (Eventually.of_forall fun w ↦
        (coeff_eq_zero_of_natDegree_lt
          (by rw [TauCeti.Polynomial.natDegree_monicOfCoeff]; omega)).symm)

/-- **Analytic discriminant of a generically separable monic polynomial family.**
Given `1 ≤ m` and `q : Fin m → ℂ → ℂ` analytic on `ball 0 ρ` such that
`Q z := monicOfCoeff (q · z)` is separable at `z₀`, there exists an analytic function
`disc : ℂ → ℂ` on `ball 0 ρ` with `disc z₀ ≠ 0` such that `disc z ≠ 0 → (Q z).Separable` for
every `z ∈ ball 0 ρ`. -/
theorem exists_discriminant_of_separable_monicOfCoeff {m : ℕ} (hm : 1 ≤ m) {ρ : ℝ}
    {q : Fin m → ℂ → ℂ} (hq : ∀ i, AnalyticOnNhd ℂ (q i) (ball 0 ρ))
    {z₀ : ℂ} (hsep₀ : (TauCeti.Polynomial.monicOfCoeff (fun i ↦ q i z₀)).Separable) :
    ∃ disc : ℂ → ℂ, AnalyticOnNhd ℂ disc (ball 0 ρ) ∧ disc z₀ ≠ 0 ∧
      ∀ z ∈ ball (0 : ℂ) ρ, disc z ≠ 0 →
        (TauCeti.Polynomial.monicOfCoeff (fun i ↦ q i z)).Separable := by
  let Q : ℂ → ℂ[X] := fun z ↦ TauCeti.Polynomial.monicOfCoeff (fun i ↦ q i z)
  have hQ_mon (z : ℂ) : (Q z).Monic := TauCeti.Polynomial.monic_monicOfCoeff _
  have hQ_deg (z : ℂ) : (Q z).natDegree = m := TauCeti.Polynomial.natDegree_monicOfCoeff _
  have hQ_coeff (i : ℕ) : AnalyticOnNhd ℂ (fun z ↦ (Q z).coeff i) (ball 0 ρ) :=
    analyticOnNhd_coeff_monicOfCoeff hq i
  have hQ'_coeff (i : ℕ) : AnalyticOnNhd ℂ (fun z ↦ (derivative (Q z)).coeff i) (ball 0 ρ) := by
    intro z hz; simp only [coeff_derivative]
    exact (hQ_coeff (i + 1) z hz).mul analyticAt_const
  let disc : ℂ → ℂ := fun z ↦ psc (Q z) (derivative (Q z)) m (m - 1) 0
  refine ⟨disc, fun z hz ↦ analyticAt_psc (fun i _ ↦ hQ_coeff i z hz)
      (fun i _ ↦ hQ'_coeff i z hz) 0, ?_, fun z _ hdz ↦ ?_⟩
  · have hcop : IsCoprime (Q z₀) (derivative (Q z₀)) := hsep₀
    have hgcd0 : (EuclideanDomain.gcd (Q z₀) (derivative (Q z₀))).natDegree = 0 := by
      have hu : IsUnit (EuclideanDomain.gcd (Q z₀) (derivative (Q z₀))) := by
        rcases hcop with ⟨a, b, hab⟩
        have hg0 : EuclideanDomain.gcd (Q z₀) (derivative (Q z₀)) ≠ 0 := fun h ↦
          (hQ_mon z₀).ne_zero (EuclideanDomain.gcd_eq_zero_iff.mp h).1
        have h1 := EuclideanDomain.mul_div_cancel' hg0
          (EuclideanDomain.gcd_dvd_left (Q z₀) (derivative (Q z₀)))
        have h2 := EuclideanDomain.mul_div_cancel' hg0
          (EuclideanDomain.gcd_dvd_right (Q z₀) (derivative (Q z₀)))
        refine isUnit_of_dvd_one ⟨a * (Q z₀ / EuclideanDomain.gcd (Q z₀) (derivative (Q z₀))) +
          b * (derivative (Q z₀) / EuclideanDomain.gcd (Q z₀) (derivative (Q z₀))), ?_⟩
        calc (1 : ℂ[X]) = a * Q z₀ + b * derivative (Q z₀) := hab.symm
          _ = a * (EuclideanDomain.gcd (Q z₀) (derivative (Q z₀)) *
                (Q z₀ / EuclideanDomain.gcd (Q z₀) (derivative (Q z₀)))) +
              b * (EuclideanDomain.gcd (Q z₀) (derivative (Q z₀)) *
                (derivative (Q z₀) / EuclideanDomain.gcd (Q z₀) (derivative (Q z₀)))) := by
              rw [h1, h2]
          _ = EuclideanDomain.gcd (Q z₀) (derivative (Q z₀)) *
                (a * (Q z₀ / EuclideanDomain.gcd (Q z₀) (derivative (Q z₀))) +
                 b * (derivative (Q z₀) / EuclideanDomain.gcd (Q z₀) (derivative (Q z₀)))) := by
              ring
      exact natDegree_eq_zero_of_isUnit hu
    have hQ'deg : (derivative (Q z₀)).natDegree ≤ m - 1 :=
      (natDegree_derivative_le _).trans (by rw [hQ_deg z₀])
    dsimp only [disc]
    rw [← hgcd0]
    exact psc_natDegree_gcd_ne_zero (hQ_mon z₀).ne_zero (hQ_deg z₀) hQ'deg
  · have hQ'deg : (derivative (Q z)).natDegree ≤ m - 1 :=
      (natDegree_derivative_le _).trans (by rw [hQ_deg z])
    have hgcd_deg : (EuclideanDomain.gcd (Q z) (derivative (Q z))).natDegree = 0 := by
      by_contra hpos
      exact hdz (psc_eq_zero_of_lt_natDegree_gcd (hQ_deg z).le hQ'deg (Nat.pos_of_ne_zero hpos))
    have hspec := monic_divByMonic_gcd_derivative_spec (hQ_mon z) (by rw [hQ_deg z]; exact hm)
    have hg1 : normalize (EuclideanDomain.gcd (Q z) (derivative (Q z))) = 1 :=
      hspec.1.natDegree_eq_zero.mp (by rw [natDegree_normalize, hgcd_deg])
    have hQeq : Q z = Q z /ₘ normalize (EuclideanDomain.gcd (Q z) (derivative (Q z))) := by
      rw [hg1, divByMonic_one]
    change (Q z).Separable
    rw [hQeq]
    exact hspec.2.2.2.2.2.1

/-- **Puiseux parameterization of a monic analytic polynomial family.**
Given `d ≥ 1`, `ρ > 0`, and `c : Fin d → ℂ → ℂ` analytic on `ball 0 ρ`, there exist `1 ≤ m ≤ d`,
`r > 0` with `r ^ m.factorial ≤ ρ`, and holomorphic branches `η : Fin m → ℂ → ℂ` on `ball 0 r`
such that for every `t ∈ ball 0 r` and `w : ℂ`,
`(monicOfCoeff (c · (t ^ m!))).eval w = 0 ↔ ∃ i, w = η i t`. -/
theorem exists_puiseux_branches {d : ℕ} (hd : 1 ≤ d) {ρ : ℝ} (hρ : 0 < ρ)
    {c : Fin d → ℂ → ℂ} (hc : ∀ i, AnalyticOnNhd ℂ (c i) (ball 0 ρ)) :
    ∃ (m : ℕ) (r : ℝ) (η : Fin m → ℂ → ℂ), 1 ≤ m ∧ m ≤ d ∧ 0 < r ∧ r ^ m.factorial ≤ ρ ∧
      (∀ i, AnalyticOnNhd ℂ (η i) (ball 0 r)) ∧
      ∀ t ∈ ball (0 : ℂ) r, ∀ w : ℂ,
        (TauCeti.Polynomial.monicOfCoeff (fun i ↦ c i (t ^ m.factorial))).eval w = 0 ↔
          ∃ i : Fin m, w = η i t := by
  obtain ⟨m, q, hm1, hmd, hq_an, ⟨z₀, hz₀, hsep₀⟩, hiff⟩ :=
    exists_squarefree_analytic_factor hd hρ hc
  let Q : ℂ → ℂ[X] := fun z ↦ TauCeti.Polynomial.monicOfCoeff (fun i ↦ q i z)
  have hQ_mon (z : ℂ) : (Q z).Monic := TauCeti.Polynomial.monic_monicOfCoeff _
  have hQ_deg (z : ℂ) : (Q z).natDegree = m := TauCeti.Polynomial.natDegree_monicOfCoeff _
  have hQ_coeff (i : ℕ) : AnalyticOnNhd ℂ (fun z ↦ (Q z).coeff i) (ball 0 ρ) :=
    analyticOnNhd_coeff_monicOfCoeff hq_an i
  obtain ⟨disc, hdisc_an, hdisc_z₀, hdisc_sep⟩ :=
    exists_discriminant_of_separable_monicOfCoeff hm1 hq_an hsep₀
  have hev_ne : ∀ᶠ z in 𝓝[≠] (0 : ℂ), disc z ≠ 0 :=
    (hdisc_an 0 (mem_ball_self hρ)).eventually_eq_zero_or_eventually_ne_zero.resolve_left fun h0 ↦
      hdisc_z₀ (hdisc_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero
        (convex_ball 0 ρ).isPreconnected (mem_ball_self hρ) h0 hz₀)
  obtain ⟨R, hR, hR_sub⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (ball_mem_nhds (0 : ℂ) hρ) (eventually_nhdsWithin_iff.mp hev_ne))
  have hR_le : R ≤ ρ := by
    by_contra hgt
    push Not at hgt
    have hmem : ((ρ : ℂ)) ∈ ball (0 : ℂ) R := by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hρ.le]; linarith
    have h1 := (hR_sub hmem).1
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hρ.le] at h1
    exact h1.false
  have hsep_punc : ∀ z ∈ ball (0 : ℂ) R \ {0}, (Q z).Separable := fun z hz ↦
    hdisc_sep z (ball_subset_ball hR_le hz.1) ((hR_sub hz.1).2 hz.2)
  -- Apply `TauCeti.Polynomial.exists_analyticOnNhd_prod_X_sub_C_powerSubstitution_ball` on `PUnit`.
  let r : ℝ := min R 1 / 2
  have hr : 0 < r := by dsimp only [r]; positivity
  have hr_le_R : r ≤ R := by dsimp only [r]; linarith [min_le_left R 1]
  have hr_le_1 : r ≤ 1 := by dsimp only [r]; linarith [min_le_right R 1]
  have hfit : r ^ m.factorial ≤ R :=
    (pow_le_of_le_one hr.le hr_le_1 m.factorial_ne_zero).trans hr_le_R
  let : ContractibleSpace (univ : Set (Fin 0 → ℂ)) := convex_univ.contractibleSpace ⟨0, trivial⟩
  let : SimplyConnectedSpace (univ : Set (Fin 0 → ℂ)) := SimplyConnectedSpace.ofContractible _
  let F : (Fin 0 → ℂ) × ℂ → ℂ[X] := fun p ↦ Q p.2
  have hF_an : ∀ i < m, AnalyticOnNhd ℂ (fun b ↦ (F b).coeff i)
      ((univ : Set (Fin 0 → ℂ)) ×ˢ (ball 0 R \ {0})) := fun i _ b hb ↦
    (hQ_coeff i b.2 (ball_subset_ball hR_le hb.2.1)).comp analyticAt_snd
  have hF_cont : ∀ i < m, ContinuousOn (fun b ↦ (F b).coeff i)
      ((univ : Set (Fin 0 → ℂ)) ×ˢ ball 0 R) := fun i _ ↦
    ((hQ_coeff i).mono (ball_subset_ball hR_le)).continuousOn.comp continuous_snd.continuousOn
      fun _ hb ↦ hb.2
  obtain ⟨s, hs_an, hs_fac, _⟩ :=
    TauCeti.Polynomial.exists_analyticOnNhd_prod_X_sub_C_powerSubstitution_ball (F := F)
      isOpen_univ hF_an hF_cont (fun _ _ ↦ hQ_mon _) (fun _ _ ↦ hQ_deg _)
      (fun _ hb ↦ hsep_punc _ hb.2) m.factorial_ne_zero hfit (dvd_refl _)
  refine ⟨m, r, fun i t ↦ s i (0, t), hm1, hmd, hr, hfit.trans hR_le,
    fun i t ht ↦ (hs_an i (0, t) ⟨trivial, ht⟩).comp (analyticAt_const.prod analyticAt_id),
    fun t ht w ↦ ?_⟩
  have htR : t ^ m.factorial ∈ ball (0 : ℂ) ρ := by
    rw [mem_ball_zero_iff, norm_pow]
    exact ((pow_lt_pow_left₀ (mem_ball_zero_iff.mp ht) (norm_nonneg t)
      m.factorial_ne_zero).trans_le hfit).trans_le hR_le
  rw [hiff (t ^ m.factorial) htR w]
  have hfac := hs_fac (0, t) ⟨trivial, ht⟩
  dsimp only [F, Q] at hfac
  rw [hfac, eval_prod, Finset.prod_eq_zero_iff]
  simp [sub_eq_zero]


end PuiseuxGeometrySec

end Complex
