module

public import PaperLib.InformationTheory.RateDistortion.SourceChannelSeparation

import PaperLib.InformationTheory.ChannelCapacity.CodingTheorem
import PaperLib.InformationTheory.RateDistortion.Duality
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Base
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Two-Sided Side-Information Rate-Distortion Covering and Source-Channel Separation

Random-coding achievability for memoryless discrete sources with identical side information
available at both encoder and decoder (`exists_siSourceCode_covering`) and the direct
source-channel separation theorem (`exists_siJsccCode_achievable`,
`isAchievableSideInfoJSCCRatio_achievable`, and `isAchievableSideInfoJSCCRatio_iff`).

## Main declarations

- `InformationTheory.exists_siSourceCode_covering`.
- `InformationTheory.exists_siJsccCode_achievable`,
  `InformationTheory.isAchievableSideInfoJSCCRatio_achievable`,
  `InformationTheory.isAchievableSideInfoJSCCRatio_iff`.

## References

* Sravan Kumar Ankireddy, S. Ashwin Hebbar, Yihan Jiang, Hyeji Kim, Pramod Viswanath,
  *Compressed Error HARQ: Feedback Communication on Noise-Asymmetric Channels*, arXiv:2302.10170
  (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open Filter MeasureTheory ProbabilityTheory Set

namespace InformationTheory

private lemma log_two_pos_sic : 0 < Real.log 2 := Real.log_pos (by norm_num)

private lemma exists_le_of_pmf_expectation_le_sic {α : Type*} [Fintype α] (μ : PMF α) {f : α → ℝ}
    {B : ℝ} (hle : ∑ a : α, (μ a).toReal * f a ≤ B) : ∃ a : α, f a ≤ B := by
  by_contra hall; push Not at hall
  obtain ⟨a₀, ha₀⟩ := μ.support_nonempty
  have ha₀_pos : 0 < (μ a₀).toReal :=
    ENNReal.toReal_pos ((μ.mem_support_iff a₀).mp ha₀) (μ.apply_ne_top a₀)
  have hstrict : ∑ a : α, (μ a).toReal * B < ∑ a : α, (μ a).toReal * f a :=
    Finset.sum_lt_sum (fun a _ ↦ mul_le_mul_of_nonneg_left (hall a).le ENNReal.toReal_nonneg)
      ⟨a₀, Finset.mem_univ a₀, mul_lt_mul_of_pos_left (hall a₀) ha₀_pos⟩
  rw [← Finset.sum_mul, μ.sum_toReal_eq_one, one_mul] at hstrict; linarith

private lemma sum_toReal_mul_comp {α β : Type*} [Fintype α] [Fintype β]
    (p : PMF α) (f : α → β) (g : β → ℝ) :
    (∑ a : α, (p a).toReal * g (f a)) = ∑ b : β, (p.map f b).toReal * g b := by
  classical
  have hmap : ∀ b : β, (p.map f b).toReal = ∑ a : α, if f a = b then (p a).toReal else 0 :=
    fun b ↦ by
      rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum fun a _ ↦ by
        split_ifs <;> [exact PMF.apply_ne_top _ _; exact ENNReal.zero_ne_top]]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      by_cases h : b = f a
      · rw [ite_eq_left h, ite_eq_left h.symm]
      · rw [ite_eq_right h, ite_eq_right (Ne.symm h), ENNReal.toReal_zero]
  simp_rw [hmap, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_eq_single (f a)]
  · rw [ite_eq_left rfl]
  · intro b _ hb; rw [ite_eq_right (Ne.symm hb), zero_mul]
  · intro hfa; exact False.elim (hfa (Finset.mem_univ _))

private lemma exp_neg_mul_le_linear {c t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    Real.exp (-c * t) ≤ 1 - t + Real.exp (-c) := by
  have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (-c))
    (sub_nonneg.mpr ht1) ht0 (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, mul_neg, Real.exp_zero, mul_one] at hconv
  rw [show -c * t = -(t * c) by ring]
  have h1 : t * Real.exp (-c) ≤ 1 * Real.exp (-c) :=
    mul_le_mul_of_nonneg_right ht1 (Real.exp_nonneg _)
  linarith

private lemma one_sub_pow_le_exp_neg_mul {x : ℝ} (hx1 : x ≤ 1) (M : ℕ) :
    (1 - x) ^ M ≤ Real.exp (-(M : ℝ) * x) := by
  have h1 : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
  calc (1 - x) ^ M ≤ (Real.exp (-x)) ^ M := pow_le_pow_left₀ (by linarith) h1 M
    _ = Real.exp ((M : ℝ) * (-x)) := (Real.exp_natCast_mul M (-x)).symm
    _ = Real.exp (-(M : ℝ) * x) := by ring_nf

private lemma pi_expectation_pair_prod {α : Type*} [Fintype α] (q : PMF α) (K : ℕ)
    (g : α → ℝ) (k₁ k₂ : Fin K) (hne : k₁ ≠ k₂) :
    (∑ x : Fin K → α, (PMF.pi (fun _ : Fin K ↦ q) x).toReal * (g (x k₁) * g (x k₂))) =
      (∑ a : α, (q a).toReal * g a) * (∑ b : α, (q b).toReal * g b) := by
  classical
  let e : (α × α × (∀ j : {j : Fin K // j ≠ k₁ ∧ j ≠ k₂}, α)) ≃ (Fin K → α) :=
    { toFun := fun ⟨a, b, r⟩ j ↦
        if hj1 : j = k₁ then a
        else if hj2 : j = k₂ then b
        else r ⟨j, hj1, hj2⟩
      invFun := fun x ↦ (x k₁, x k₂, fun j ↦ x j.val)
      left_inv := fun ⟨a, b, r⟩ ↦ by
        refine Prod.ext (by simp) (Prod.ext (by simp [hne.symm]) (funext fun ⟨j, hj1, hj2⟩ ↦ ?_))
        simp [hj1, hj2]
      right_inv := fun x ↦ by
        funext j; dsimp only; split_ifs with h1 h2
        · rw [h1]
        · rw [h2]
        · rfl }
  rw [← e.sum_comp]
  simp only [Fintype.sum_prod_type]
  have hterm : ∀ (a b : α) (r : ∀ j : {j : Fin K // j ≠ k₁ ∧ j ≠ k₂}, α),
      (PMF.pi (fun _ : Fin K ↦ q) (e (a, b, r))).toReal *
        (g (e (a, b, r) k₁) * g (e (a, b, r) k₂)) =
      ((q a).toReal * g a) * ((q b).toReal * g b) *
        ∏ j : {j : Fin K // j ≠ k₁ ∧ j ≠ k₂}, (q (r j)).toReal := by
    intro a b r
    have hk1 : e (a, b, r) k₁ = a := by simp [e]
    have hk2 : e (a, b, r) k₂ = b := by simp [e, hne.symm]
    rw [hk1, hk2, PMF.pi_apply, ENNReal.toReal_prod]
    have hprod_split : (∏ j : Fin K, (q (e (a, b, r) j)).toReal) =
        (q a).toReal * (q b).toReal *
          ∏ j : {j : Fin K // j ≠ k₁ ∧ j ≠ k₂}, (q (r j)).toReal := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k₁)]
      rw [hk1, ← Finset.mul_prod_erase (Finset.univ.erase k₁) _
        (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ k₂⟩)]
      rw [hk2, ← mul_assoc]
      congr 1
      let esub : ↥((Finset.univ.erase k₁).erase k₂) ≃ {j : Fin K // j ≠ k₁ ∧ j ≠ k₂} :=
        { toFun := fun j ↦ ⟨j.val, (Finset.mem_erase.mp (Finset.mem_erase.mp j.property).2).1,
            (Finset.mem_erase.mp j.property).1⟩
          invFun := fun j ↦ ⟨j.val, Finset.mem_erase.mpr
            ⟨j.property.2, Finset.mem_erase.mpr ⟨j.property.1, Finset.mem_univ _⟩⟩⟩
          left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
      rw [← Finset.prod_coe_sort ((Finset.univ.erase k₁).erase k₂), ← esub.symm.prod_comp]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      have hj : e (a, b, r) j.val = r j := by simp [e, j.property.1, j.property.2]
      simpa [esub] using congrArg (fun x ↦ (q x).toReal) hj
    rw [hprod_split]; ring
  simp_rw [hterm]
  have hsum_r : ∀ a b : α,
      (∑ r : ∀ j : {j : Fin K // j ≠ k₁ ∧ j ≠ k₂}, α,
        (q a).toReal * g a * ((q b).toReal * g b) *
          ∏ j : {j : Fin K // j ≠ k₁ ∧ j ≠ k₂}, (q (r j)).toReal) =
      (q a).toReal * g a * ((q b).toReal * g b) := fun a b ↦ by
    rw [← Finset.mul_sum]
    have hsum1 : (∑ r : ∀ j : {j : Fin K // j ≠ k₁ ∧ j ≠ k₂}, α,
        ∏ j : {j : Fin K // j ≠ k₁ ∧ j ≠ k₂}, (q (r j)).toReal) = 1 := by
      rw [← Fintype.prod_sum (fun (j : {j : Fin K // j ≠ k₁ ∧ j ≠ k₂}) (x : α) ↦ (q x).toReal)]
      exact Finset.prod_eq_one fun _ _ ↦ q.sum_toReal_eq_one
    rw [hsum1, mul_one]
  simp_rw [hsum_r]
  have hrw : (∑ a : α, ∑ b : α, (q a).toReal * g a * ((q b).toReal * g b)) =
      (∑ a : α, (q a).toReal * g a) * ∑ b : α, (q b).toReal * g b := by
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
  exact hrw

private lemma pi_expectation_sq_diag {α : Type*} [Fintype α] (q : PMF α) (K : ℕ)
    (g : α → ℝ) (k : Fin K) :
    (∑ x : Fin K → α, (PMF.pi (fun _ : Fin K ↦ q) x).toReal * (g (x k)) ^ 2) =
      ∑ a : α, (q a).toReal * (g a) ^ 2 := by
  have hcomp := sum_toReal_mul_comp (PMF.pi (fun _ : Fin K ↦ q)) (fun x : Fin K → α ↦ x k)
    (fun a ↦ (g a) ^ 2)
  rw [map_eval_pi_const] at hcomp
  exact hcomp

private lemma chebyshev_pi_sum_gt {α : Type*} [Fintype α] (q : PMF α) (f : α → ℝ)
    {K : ℕ} (hK : 1 ≤ K) {η : ℝ} (hη : 0 < η) :
    let μ := ∑ a : α, (q a).toReal * f a
    let V := ∑ a : α, (q a).toReal * (f a - μ) ^ 2
    (∑ x ∈ Finset.univ.filter (fun x : Fin K → α ↦ η < (∑ k : Fin K, f (x k)) / (K : ℝ) - μ),
      (PMF.pi (fun _ : Fin K ↦ q) x).toReal) ≤ V / ((K : ℝ) * η ^ 2) := by
  intro μ V
  classical
  have hK_pos : (0 : ℝ) < K := by exact_mod_cast hK
  let g : α → ℝ := fun a ↦ f a - μ
  have hg_mean : ∑ a : α, (q a).toReal * g a = 0 := by
    simp only [g, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, q.sum_toReal_eq_one, one_mul,
      μ, sub_self]
  have hvar_eq :
      (∑ x : Fin K → α, (PMF.pi (fun _ : Fin K ↦ q) x).toReal *
        ((∑ k : Fin K, g (x k)) / (K : ℝ)) ^ 2) = V / (K : ℝ) := by
    have hsq : ∀ x : Fin K → α,
        ((∑ k : Fin K, g (x k)) / (K : ℝ)) ^ 2 =
          (∑ k₁ : Fin K, ∑ k₂ : Fin K, g (x k₁) * g (x k₂)) / (K : ℝ) ^ 2 := fun x ↦ by
      rw [div_pow, sq, Finset.sum_mul_sum, sq]
    have hterm : ∀ x : Fin K → α,
        (PMF.pi (fun _ : Fin K ↦ q) x).toReal * ((∑ k : Fin K, g (x k)) / (K : ℝ)) ^ 2 =
          (∑ k₁ : Fin K, ∑ k₂ : Fin K,
            (PMF.pi (fun _ : Fin K ↦ q) x).toReal * (g (x k₁) * g (x k₂))) / (K : ℝ) ^ 2 :=
      fun x ↦ by
        rw [hsq x, mul_div_assoc', Finset.mul_sum]
        refine congrArg (· / (K : ℝ) ^ 2) (Finset.sum_congr rfl fun k₁ _ ↦ ?_)
        rw [Finset.mul_sum]
    simp_rw [hterm, ← Finset.sum_div]
    have hnum : (∑ x : Fin K → α, ∑ k₁ : Fin K, ∑ k₂ : Fin K,
        (PMF.pi (fun _ : Fin K ↦ q) x).toReal * (g (x k₁) * g (x k₂))) = (K : ℝ) * V := by
      rw [Finset.sum_comm]
      have hrow : ∀ k₁ : Fin K,
          (∑ x : Fin K → α, ∑ k₂ : Fin K,
            (PMF.pi (fun _ : Fin K ↦ q) x).toReal * (g (x k₁) * g (x k₂))) = V := fun k₁ ↦ by
        rw [Finset.sum_comm, Finset.sum_eq_single k₁]
        · simp_rw [← sq]
          exact pi_expectation_sq_diag q K g k₁
        · intro k₂ _ hne
          rw [pi_expectation_pair_prod q K g k₁ k₂ hne.symm, hg_mean, mul_zero]
        · intro hk₁; exact False.elim (hk₁ (Finset.mem_univ k₁))
      simp_rw [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hnum, sq, ← div_div, mul_div_cancel_left₀ _ hK_pos.ne']
  have hmarkov :
      (∑ x ∈ Finset.univ.filter (fun x : Fin K → α ↦ η < (∑ k : Fin K, f (x k)) / (K : ℝ) - μ),
        (PMF.pi (fun _ : Fin K ↦ q) x).toReal) * η ^ 2 ≤
      ∑ x : Fin K → α, (PMF.pi (fun _ : Fin K ↦ q) x).toReal *
        ((∑ k : Fin K, g (x k)) / (K : ℝ)) ^ 2 := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_univ_sum_of_nonneg (fun x ↦ mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _))
      |>.trans' (Finset.sum_le_sum fun x hx ↦ ?_)
    have hlt := (Finset.mem_filter.mp hx).2
    have havg : (∑ k : Fin K, g (x k)) / (K : ℝ) = (∑ k : Fin K, f (x k)) / (K : ℝ) - μ := by
      simp only [g, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, sub_div]
      rw [mul_div_cancel_left₀ _ hK_pos.ne']
    rw [havg]
    exact mul_le_mul_of_nonneg_left
      (sq_le_sq.mpr (by rw [abs_of_pos hη, abs_of_pos (lt_trans hη hlt)]; exact hlt.le))
      ENNReal.toReal_nonneg
  rw [hvar_eq] at hmarkov
  rw [le_div_iff₀ (mul_pos hK_pos (sq_pos_of_pos hη))]
  have h1 :
      (∑ x ∈ Finset.univ.filter (fun x : Fin K → α ↦ η < (∑ k : Fin K, f (x k)) / (K : ℝ) - μ),
        (PMF.pi (fun _ : Fin K ↦ q) x).toReal) * ((K : ℝ) * η ^ 2) =
      (K : ℝ) * ((∑ x ∈ Finset.univ.filter
        (fun x : Fin K → α ↦ η < (∑ k : Fin K, f (x k)) / (K : ℝ) - μ),
        (PMF.pi (fun _ : Fin K ↦ q) x).toReal) * η ^ 2) := by ring
  rw [h1]
  have h2 := mul_le_mul_of_nonneg_left hmarkov hK_pos.le
  rwa [mul_div_cancel₀ _ hK_pos.ne'] at h2

private lemma covering_badCode_prob {K M : ℕ} {S V : Type*} [Fintype S] [Fintype V]
    [DecidableEq S]
    (qS : S → PMF V) (sK : Fin K → S) (GoodSet : Set (Fin K → V)) [DecidablePred (· ∈ GoodSet)]
    (p_q : ℝ) (hpq : p_q = ∑ vK ∈ Finset.univ.filter (fun vK : Fin K → V ↦ vK ∈ GoodSet),
      (PMF.pi (fun k : Fin K ↦ qS (sK k)) vK).toReal) :
    let codePMF : PMF (Fin M × (Fin K → S) → Fin K → V) :=
      PMF.pi fun p : Fin M × (Fin K → S) ↦ PMF.pi fun k : Fin K ↦ qS (p.2 k)
    (∑ C ∈ Finset.univ.filter (fun C : Fin M × (Fin K → S) → Fin K → V ↦
      ∀ m : Fin M, C (m, sK) ∉ GoodSet), (codePMF C).toReal) = (1 - p_q) ^ M := by
  classical
  intro codePMF
  let f_p : (Fin M × (Fin K → S)) → (Fin K → V) → ℝ := fun p vK ↦
    if p.2 = sK then
      (if vK ∉ GoodSet then (PMF.pi (fun k : Fin K ↦ qS (p.2 k)) vK).toReal else 0)
    else (PMF.pi (fun k : Fin K ↦ qS (p.2 k)) vK).toReal
  have hfactor_C : ∀ C : Fin M × (Fin K → S) → Fin K → V,
      (if ∀ m : Fin M, C (m, sK) ∉ GoodSet then (codePMF C).toReal else 0) =
        ∏ p : Fin M × (Fin K → S), f_p p (C p) := fun C ↦ by
    rw [show codePMF = PMF.pi fun p : Fin M × (Fin K → S) ↦
      PMF.pi fun k : Fin K ↦ qS (p.2 k) from rfl, PMF.pi_apply, ENNReal.toReal_prod]
    by_cases hall : ∀ m : Fin M, C (m, sK) ∉ GoodSet
    · rw [ite_eq_left hall]
      refine Finset.prod_congr rfl fun p _ ↦ ?_
      rcases p with ⟨m, s'⟩
      dsimp only [f_p]
      by_cases hs' : s' = sK
      · subst hs'; simp [hall m, PMF.pi_apply, ENNReal.toReal_prod]
      · simp [hs', PMF.pi_apply, ENNReal.toReal_prod]
    · rw [ite_eq_right hall]
      push Not at hall
      obtain ⟨m₀, hm₀⟩ := hall
      exact (Finset.prod_eq_zero (Finset.mem_univ (m₀, sK))
        (by dsimp [f_p]; simp [hm₀])).symm
  rw [Finset.sum_filter]
  simp_rw [hfactor_C]
  rw [← Fintype.prod_sum f_p]
  have hrow_p : ∀ p : Fin M × (Fin K → S),
      (∑ vK : Fin K → V, f_p p vK) = if p.2 = sK then 1 - p_q else 1 := fun ⟨m, s'⟩ ↦ by
    dsimp only [f_p]
    by_cases hs' : s' = sK
    · subst hs'
      simp only [↓reduceIte, ← Finset.sum_filter]
      have hcompl := Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun vK : Fin K → V ↦ vK ∈ GoodSet)
        (fun vK ↦ (PMF.pi (fun k : Fin K ↦ qS (s' k)) vK).toReal)
      rw [(PMF.pi (fun k : Fin K ↦ qS (s' k))).sum_toReal_eq_one] at hcompl
      linarith [hpq]
    · simp only [hs', ↓reduceIte]
      exact (PMF.pi (fun k : Fin K ↦ qS (s' k))).sum_toReal_eq_one
  simp_rw [hrow_p, Fintype.prod_prod_type]
  have hinner : ∀ m : Fin M,
      (∏ s' : Fin K → S, if s' = sK then 1 - p_q else 1) = 1 - p_q := fun _ ↦
    (Finset.prod_eq_single sK (fun s' _ hs' ↦ ite_eq_right hs')
      (fun h ↦ False.elim (h (Finset.mem_univ _)))).trans (ite_eq_left rfl)
  calc (∏ m : Fin M, ∏ s' : Fin K → S, if s' = sK then 1 - p_q else 1)
      = ∏ _m : Fin M, (1 - p_q) := Finset.prod_congr rfl fun m _ ↦ hinner m
    _ = (1 - p_q) ^ M := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

private lemma pi_prod_eq_one_univ {K : ℕ} {V : Type*} [Fintype V] (p : Fin K → PMF V) :
    (∑ vK : Fin K → V, ∏ k : Fin K, (p k (vK k)).toReal) = 1 := by
  have h := (PMF.pi p).sum_toReal_eq_one
  simp only [PMF.pi_apply, ENNReal.toReal_prod] at h
  exact h

section CoveringAndSeparation

variable {U S X Y V : Type*} [Fintype U] [Fintype S] [Fintype X] [Fintype Y] [Fintype V]

/-- **Two-sided side-information rate-distortion covering theorem**: whenever
`siRdFeasibleChannels pUS d D` is nonempty and `δ > 0`, there exist `K, M ≥ 1` and block
source encoder/decoder maps `α : U^K × S^K → Fin M` and `β : Fin M × S^K → V^K` of rate
`log₂ M / K < R_SI(p_{U,S}, d, D) + δ` achieving normalized expected distortion at most `D + δ`. -/
theorem exists_siSourceCode_covering (pUS : PMF (U × S)) (d : U → V → ℝ) (D : ℝ)
    (hfeas : (siRdFeasibleChannels pUS d D).Nonempty) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (K M : ℕ) (α : (Fin K → U) × (Fin K → S) → Fin M)
      (β : Fin M × (Fin K → S) → (Fin K → V)),
      1 ≤ K ∧ 1 ≤ M ∧
      Real.logb 2 (M : ℝ) / (K : ℝ) < siRateDistortion pUS d D + δ ∧
      (∑ us : Fin K → U × S, (PMF.pi (fun _ : Fin K ↦ pUS) us).toReal *
        ((∑ k : Fin K, d (us k).1
          (β (α (fun k ↦ (us k).1, fun k ↦ (us k).2), fun k ↦ (us k).2) k)) / (K : ℝ))) ≤
        D + δ := by
  classical
  obtain ⟨W₀, hW₀_feas, hW₀_rate⟩ := siRateDistortion_attained hfeas
  obtain ⟨z₀, _⟩ := pUS.support_nonempty
  obtain ⟨v₀, _⟩ := (W₀ z₀).support_nonempty
  have _ : Nonempty V := ⟨v₀⟩
  let qS : S → PMF V := fun s ↦
    if hs : siMarginal pUS s ≠ 0 then
      channelOutputPMF (siFiberSourcePMF pUS s hs) (fun u ↦ W₀ (u, s))
    else PMF.pure v₀
  let qUSV : PMF ((U × S) × V) := channelJointPMF pUS W₀
  let infoF : (U × S) × V → ℝ := fun z ↦
    Real.logb 2 ((W₀ z.1 z.2).toReal / (qS z.1.2 z.2).toReal)
  let distF : (U × S) × V → ℝ := fun z ↦ d z.1.1 z.2
  have hdist_mean : (∑ z : (U × S) × V, (qUSV z).toReal * distF z) ≤ D := by
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    simpa [qUSV, distF, channelJointPMF_apply, ENNReal.toReal_mul, siExpectedDistortion_def] using
      hW₀_feas
  have hinfo_mean :
      (∑ z : (U × S) × V, (qUSV z).toReal * infoF z) = siRateDistortion pUS d D := by
    rw [← hW₀_rate, siChannelMutualInfo_def, siChannelMutualInfoNat_def, Fintype.sum_prod_type,
      Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_div]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    by_cases hs : siMarginal pUS s = 0
    · simp only [hs, ne_eq, not_true_eq_false, ↓reduceDIte, zero_div]
      have hsum0 : ∑ u : U, (pUS (u, s)).toReal = 0 := by
        rw [← toReal_siMarginal_apply_fintype, hs, ENNReal.toReal_zero]
      have hu0 : ∀ u : U, (pUS (u, s)).toReal = 0 := fun u ↦
        le_antisymm ((Finset.single_le_sum (f := fun u' ↦ (pUS (u', s)).toReal)
          (fun _ _ ↦ ENNReal.toReal_nonneg) (Finset.mem_univ u)).trans_eq hsum0)
          ENNReal.toReal_nonneg
      simp [qUSV, channelJointPMF_apply, ENNReal.toReal_mul, hu0]
    · simp only [hs, ne_eq, not_false_eq_true, ↓reduceDIte, channelMutualInfo_eq_sum,
        channelMutualInfoNat_eq_log_two_mul_channelMutualInfo]
      have hlog2 := log_two_pos_sic
      rw [mul_div_assoc ((siMarginal pUS s).toReal), mul_div_cancel_left₀ _ hlog2.ne',
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      have hqS :
          qS s v = channelOutputPMF (siFiberSourcePMF pUS s hs) (fun u' ↦ W₀ (u', s)) v := by
        simp [qS, hs]
      simp only [qUSV, infoF, channelJointPMF_apply, ENNReal.toReal_mul, hqS, ← mul_assoc]
      congr 2
      rw [toReal_siMarginal_mul_siFiberSourcePMF]
  let dmax : ℝ := ∑ u : U, ∑ v : V, |d u v| + 1
  have hd_bound : ∀ u v, |d u v| ≤ dmax := fun u v ↦ by
    have h1 : |d u v| ≤ ∑ v' : V, |d u v'| :=
      Finset.single_le_sum (f := fun v' ↦ |d u v'|) (fun v' _ ↦ abs_nonneg _) (Finset.mem_univ v)
    have h2 : (∑ v' : V, |d u v'|) ≤ ∑ u' : U, ∑ v' : V, |d u' v'| :=
      Finset.single_le_sum (f := fun u' ↦ ∑ v' : V, |d u' v'|)
        (fun u' _ ↦ Finset.sum_nonneg fun v' _ ↦ abs_nonneg _) (Finset.mem_univ u)
    linarith
  have hdmax_pos : 0 < dmax := by
    have hnonneg : 0 ≤ ∑ u : U, ∑ v : V, |d u v| :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    linarith
  let V_d :=
    ∑ z : (U × S) × V, (qUSV z).toReal * (distF z - ∑ w, (qUSV w).toReal * distF w) ^ 2
  let V_i :=
    ∑ z : (U × S) × V, (qUSV z).toReal * (infoF z - ∑ w, (qUSV w).toReal * infoF w) ^ 2
  have hVd_nn : 0 ≤ V_d :=
    Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)
  have hVi_nn : 0 ≤ V_i :=
    Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)
  let η : ℝ := min (δ / 2) (δ / 4)
  have hη_pos : 0 < η := lt_min (by linarith) (by linarith)
  have hη_le1 : η ≤ δ / 2 := min_le_left _ _
  have hη_le2 : η ≤ δ / 4 := min_le_right _ _
  let R0 : ℝ := siRateDistortion pUS d D
  have hR0_nn : 0 ≤ R0 := siRateDistortion_nonneg hfeas
  have hlog2 := log_two_pos_sic
  have hex_K : ∃ K : ℕ, 1 ≤ K ∧
      (V_d + V_i) / ((K : ℝ) * η ^ 2) ≤ δ / (8 * dmax) ∧
      Real.exp (-((2 : ℝ) ^ ((K : ℝ) * (δ / 4)))) ≤ δ / (8 * dmax) ∧
      Real.log 2 / ((K : ℝ) * Real.log 2) ≤ δ / 2 := by
    have ht1 : Tendsto (fun K : ℕ ↦ (V_d + V_i) / ((K : ℝ) * η ^ 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_mul_const (sq_pos_of_pos hη_pos))
    have ht2 : Tendsto (fun K : ℕ ↦ Real.exp (-((2 : ℝ) ^ ((K : ℝ) * (δ / 4))))) atTop (𝓝 0) := by
      refine Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp ?_)
      have hexp2 : (fun K : ℕ ↦ (2 : ℝ) ^ ((K : ℝ) * (δ / 4))) =
          fun K : ℕ ↦ Real.exp (Real.log 2 * ((K : ℝ) * (δ / 4))) := funext fun K ↦ by
        rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm]
      rw [hexp2]
      exact Real.tendsto_exp_atTop.comp
        ((tendsto_natCast_atTop_atTop.atTop_mul_const (by linarith : 0 < δ / 4)).const_mul_atTop
          hlog2)
    have ht3 : Tendsto (fun K : ℕ ↦ Real.log 2 / ((K : ℝ) * Real.log 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_mul_const hlog2)
    have hev := ((ht1.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < δ / (8 * dmax)))).and
      ((ht2.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < δ / (8 * dmax)))).and
      ((ht3.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < δ / 2))).and
      (eventually_ge_atTop 1)))).exists
    obtain ⟨K, h1, h2, h3, hK1⟩ := hev
    exact ⟨K, hK1, h1.le, h2.le, h3.le⟩
  obtain ⟨K, hK1, hK_cheb, hK_exp, hK_rate⟩ := hex_K
  have hK_pos : (0 : ℝ) < K := by exact_mod_cast hK1
  let M : ℕ := Nat.floor ((2 : ℝ) ^ ((K : ℝ) * (R0 + δ / 2))) + 1
  have hM1 : 1 ≤ M := Nat.succ_le_succ (Nat.zero_le _)
  have hM_rate : Real.logb 2 (M : ℝ) / (K : ℝ) < R0 + δ := by
    have hpow_gt1 : (1 : ℝ) < (2 : ℝ) ^ ((K : ℝ) * (R0 + δ / 2)) :=
      Real.one_lt_rpow (by norm_num) (mul_pos hK_pos (by linarith))
    have hM_lt : (M : ℝ) < 2 * (2 : ℝ) ^ ((K : ℝ) * (R0 + δ / 2)) := by
      have hf : (Nat.floor ((2 : ℝ) ^ ((K : ℝ) * (R0 + δ / 2))) : ℝ) ≤
          (2 : ℝ) ^ ((K : ℝ) * (R0 + δ / 2)) := Nat.floor_le (by positivity)
      simp only [M, Nat.cast_add, Nat.cast_one]; linarith
    have hM_pos : (0 : ℝ) < M := by exact_mod_cast hM1
    have hlogM : Real.log (M : ℝ) < Real.log 2 + (K : ℝ) * (R0 + δ / 2) * Real.log 2 :=
      calc Real.log (M : ℝ)
          < Real.log (2 * (2 : ℝ) ^ ((K : ℝ) * (R0 + δ / 2))) := Real.log_lt_log hM_pos hM_lt
        _ = Real.log 2 + Real.log ((2 : ℝ) ^ ((K : ℝ) * (R0 + δ / 2))) :=
            Real.log_mul (by norm_num) (by positivity)
        _ = Real.log 2 + (K : ℝ) * (R0 + δ / 2) * Real.log 2 := by
            rw [Real.log_rpow (by norm_num : (0 : ℝ) < 2)]
    rw [Real.logb, div_div, mul_comm (Real.log 2) (K : ℝ), div_lt_iff₀ (mul_pos hK_pos hlog2)]
    have hstep : Real.log 2 ≤ (δ / 2) * ((K : ℝ) * Real.log 2) := by
      rwa [div_le_iff₀ (mul_pos hK_pos hlog2)] at hK_rate
    linarith [hK_pos, hlog2, hstep, hlogM]
  let Good : Set ((Fin K → U × S) × (Fin K → V)) :=
    {z | (∑ k : Fin K, d (z.1 k).1 (z.2 k)) / (K : ℝ) ≤ D + δ / 2 ∧
      (∑ k : Fin K, infoF (z.1 k, z.2 k)) ≤ (K : ℝ) * (R0 + δ / 4)}
  let eqv : ((Fin K → U × S) × (Fin K → V)) ≃ (Fin K → (U × S) × V) :=
    { toFun := fun ⟨us, vK⟩ k ↦ (us k, vK k)
      invFun := fun z ↦ (fun k ↦ (z k).1, fun k ↦ (z k).2)
      left_inv := fun ⟨_, _⟩ ↦ rfl, right_inv := fun _ ↦ rfl }
  have hGood_compl :
      (∑ z ∈ Finset.univ.filter (fun z : (Fin K → U × S) × (Fin K → V) ↦ z ∉ Good),
        (PMF.pi (fun _ : Fin K ↦ qUSV) (eqv z)).toReal) ≤ δ / (8 * dmax) := by
    have hsum_eq :
        (∑ z ∈ Finset.univ.filter (fun z : (Fin K → U × S) × (Fin K → V) ↦ z ∉ Good),
          (PMF.pi (fun _ : Fin K ↦ qUSV) (eqv z)).toReal) =
        ∑ w ∈ Finset.univ.filter (fun w : Fin K → (U × S) × V ↦
            ¬ ((∑ k : Fin K, distF (w k)) / (K : ℝ) ≤ D + δ / 2 ∧
              (∑ k : Fin K, infoF (w k)) ≤ (K : ℝ) * (R0 + δ / 4))),
          (PMF.pi (fun _ : Fin K ↦ qUSV) w).toReal := by
      refine Finset.sum_bij (fun z _ ↦ eqv z) ?_ ?_ ?_ ?_
      · intro z hz
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Good] at hz ⊢
        exact hz
      · intro z₁ _ z₂ _ h; exact eqv.injective h
      · intro w hw
        refine ⟨eqv.symm w, ?_, eqv.apply_symm_apply w⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Good] at hw ⊢
        exact hw
      · intro _ _; rfl
    rw [hsum_eq]
    let S_d := Finset.univ.filter (fun w : Fin K → (U × S) × V ↦
      η < (∑ k : Fin K, distF (w k)) / (K : ℝ) - ∑ z, (qUSV z).toReal * distF z)
    let S_i := Finset.univ.filter (fun w : Fin K → (U × S) × V ↦
      η < (∑ k : Fin K, infoF (w k)) / (K : ℝ) - ∑ z, (qUSV z).toReal * infoF z)
    have hsub :
        Finset.univ.filter (fun w : Fin K → (U × S) × V ↦
          ¬ ((∑ k : Fin K, distF (w k)) / (K : ℝ) ≤ D + δ / 2 ∧
            (∑ k : Fin K, infoF (w k)) ≤ (K : ℝ) * (R0 + δ / 4))) ⊆ S_d ∪ S_i := by
      intro w hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, S_d, S_i] at hw ⊢
      rw [not_and_or, not_le, not_le] at hw
      rcases hw with hd_gt | hi_gt
      · left; linarith
      · right
        rw [hinfo_mean]
        have hdiv : R0 + δ / 4 < (∑ k : Fin K, infoF (w k)) / (K : ℝ) := by
          rw [lt_div_iff₀ hK_pos]; linarith
        linarith
    have hunion :
        (∑ w ∈ S_d ∪ S_i, (PMF.pi (fun _ : Fin K ↦ qUSV) w).toReal) ≤
          (∑ w ∈ S_d, (PMF.pi (fun _ : Fin K ↦ qUSV) w).toReal) +
            ∑ w ∈ S_i, (PMF.pi (fun _ : Fin K ↦ qUSV) w).toReal := by
      have h := Finset.sum_union_inter (s₁ := S_d) (s₂ := S_i)
        (f := fun w ↦ (PMF.pi (fun _ : Fin K ↦ qUSV) w).toReal)
      have hinter_nn : 0 ≤ ∑ w ∈ S_d ∩ S_i, (PMF.pi (fun _ : Fin K ↦ qUSV) w).toReal :=
        Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg
      linarith
    calc (∑ w ∈ Finset.univ.filter _, (PMF.pi (fun _ : Fin K ↦ qUSV) w).toReal)
        ≤ (∑ w ∈ S_d ∪ S_i, (PMF.pi (fun _ : Fin K ↦ qUSV) w).toReal) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ ENNReal.toReal_nonneg
      _ ≤ (∑ w ∈ S_d, (PMF.pi (fun _ : Fin K ↦ qUSV) w).toReal) +
            (∑ w ∈ S_i, (PMF.pi (fun _ : Fin K ↦ qUSV) w).toReal) := hunion
      _ ≤ V_d / ((K : ℝ) * η ^ 2) + V_i / ((K : ℝ) * η ^ 2) :=
          add_le_add (chebyshev_pi_sum_gt qUSV distF hK1 hη_pos)
            (chebyshev_pi_sum_gt qUSV infoF hK1 hη_pos)
      _ = (V_d + V_i) / ((K : ℝ) * η ^ 2) := (add_div _ _ _).symm
      _ ≤ δ / (8 * dmax) := hK_cheb
  have hlikelihood : ∀ (us : Fin K → U × S) (vK : Fin K → V), (us, vK) ∈ Good →
      (∏ k : Fin K, (pUS (us k)).toReal * (W₀ (us k) (vK k)).toReal) ≤
        (2 : ℝ) ^ ((K : ℝ) * (R0 + δ / 4)) *
          (∏ k : Fin K, (pUS (us k)).toReal * (qS (us k).2 (vK k)).toReal) := by
    intro us vK hgood
    by_cases hzero : ∃ k : Fin K, (pUS (us k)).toReal * (W₀ (us k) (vK k)).toReal = 0
    · obtain ⟨k₀, hk₀⟩ := hzero
      have hlhs0 : (∏ k : Fin K, (pUS (us k)).toReal * (W₀ (us k) (vK k)).toReal) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ k₀) hk₀
      rw [hlhs0]
      exact mul_nonneg (Real.rpow_nonneg (by norm_num) _)
        (Finset.prod_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
    · push Not at hzero
      have hpos_all : ∀ k : Fin K, 0 < (pUS (us k)).toReal ∧ 0 < (W₀ (us k) (vK k)).toReal :=
        fun k ↦ ⟨lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm (mul_ne_zero_iff.mp (hzero k)).1),
          lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm (mul_ne_zero_iff.mp (hzero k)).2)⟩
      have hqS_pos : ∀ k : Fin K, 0 < (qS (us k).2 (vK k)).toReal := fun k ↦ by
        have hs : siMarginal pUS (us k).2 ≠ 0 := by
          intro hs0
          have htr : (siMarginal pUS (us k).2).toReal = 0 := by simp [hs0]
          rw [toReal_siMarginal_apply_fintype] at htr
          have hle := Finset.single_le_sum (f := fun u' ↦ (pUS (u', (us k).2)).toReal)
            (fun _ _ ↦ ENNReal.toReal_nonneg) (Finset.mem_univ (us k).1)
          linarith [(hpos_all k).1]
        have hqS_eq : qS (us k).2 =
            channelOutputPMF (siFiberSourcePMF pUS (us k).2 hs) (fun u ↦ W₀ (u, (us k).2)) := by
          simp [qS, hs]
        rw [hqS_eq, toReal_channelOutputPMF_apply]
        have hfib_pos : 0 < (siFiberSourcePMF pUS (us k).2 hs (us k).1).toReal := by
          have hm := toReal_siMarginal_mul_siFiberSourcePMF pUS (us k).2 hs (us k).1
          nlinarith [(hpos_all k).1, ENNReal.toReal_nonneg (a := siMarginal pUS (us k).2)]
        have hterm_pos :
            0 < (siFiberSourcePMF pUS (us k).2 hs (us k).1).toReal * (W₀ (us k) (vK k)).toReal :=
          mul_pos hfib_pos (hpos_all k).2
        have hsingle := Finset.single_le_sum
          (f := fun u' : U ↦
            (siFiberSourcePMF pUS (us k).2 hs u').toReal * (W₀ (u', (us k).2) (vK k)).toReal)
          (fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
          (Finset.mem_univ (us k).1)
        exact lt_of_lt_of_le hterm_pos (by simpa using hsingle)
      have hratio_k : ∀ k : Fin K,
          (W₀ (us k) (vK k)).toReal =
            (2 : ℝ) ^ (infoF (us k, vK k)) * (qS (us k).2 (vK k)).toReal := fun k ↦ by
        simp only [infoF, Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1)
          (div_pos (hpos_all k).2 (hqS_pos k))]
        rw [div_mul_cancel₀ _ (hqS_pos k).ne']
      calc (∏ k : Fin K, (pUS (us k)).toReal * (W₀ (us k) (vK k)).toReal)
          = ∏ k : Fin K, (2 : ℝ) ^ (infoF (us k, vK k)) *
              ((pUS (us k)).toReal * (qS (us k).2 (vK k)).toReal) := by
            refine Finset.prod_congr rfl fun k _ ↦ ?_
            rw [hratio_k k]; ring
        _ = (∏ k : Fin K, (2 : ℝ) ^ (infoF (us k, vK k))) *
              (∏ k : Fin K, (pUS (us k)).toReal * (qS (us k).2 (vK k)).toReal) :=
            Finset.prod_mul_distrib
        _ = (2 : ℝ) ^ (∑ k : Fin K, infoF (us k, vK k)) *
              (∏ k : Fin K, (pUS (us k)).toReal * (qS (us k).2 (vK k)).toReal) := by
            rw [← Real.rpow_sum_of_pos (by norm_num : (0 : ℝ) < 2)]
        _ ≤ (2 : ℝ) ^ ((K : ℝ) * (R0 + δ / 4)) *
              (∏ k : Fin K, (pUS (us k)).toReal * (qS (us k).2 (vK k)).toReal) :=
            mul_le_mul_of_nonneg_right
              (Real.rpow_le_rpow_of_exponent_le (by norm_num) hgood.2)
              (Finset.prod_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
  let codePMF : PMF (Fin M × (Fin K → S) → Fin K → V) :=
    PMF.pi fun p : Fin M × (Fin K → S) ↦ PMF.pi fun k : Fin K ↦ qS (p.2 k)
  let bestDist : (Fin M × (Fin K → S) → Fin K → V) → (Fin K → U × S) → ℝ := fun C us ↦
    Finset.inf' Finset.univ Finset.univ_nonempty fun m : Fin M ↦
      (∑ k : Fin K, d (us k).1 (C (m, fun k' ↦ (us k').2) k)) / (K : ℝ)
  let bestIdx : (Fin M × (Fin K → S) → Fin K → V) → (Fin K → U × S) → Fin M := fun C us ↦
    (Finset.exists_mem_eq_inf' Finset.univ_nonempty fun m : Fin M ↦
      (∑ k : Fin K, d (us k).1 (C (m, fun k' ↦ (us k').2) k)) / (K : ℝ)).choose
  have hbestIdx_spec : ∀ C us,
      (∑ k : Fin K, d (us k).1 (C (bestIdx C us, fun k' ↦ (us k').2) k)) / (K : ℝ) =
        bestDist C us := fun C us ↦
    ((Finset.exists_mem_eq_inf' Finset.univ_nonempty fun m : Fin M ↦
      (∑ k : Fin K, d (us k).1 (C (m, fun k' ↦ (us k').2) k)) / (K : ℝ)).choose_spec.2).symm
  have hbestDist_le_of_good : ∀ C us m, (us, C (m, fun k' ↦ (us k').2)) ∈ Good →
      bestDist C us ≤ D + δ / 2 := fun C us m hgood ↦
    (Finset.inf'_le _ (Finset.mem_univ m)).trans hgood.1
  have hbestDist_upper : ∀ C us, bestDist C us ≤ dmax := fun C us ↦ by
    refine (Finset.inf'_le _ (Finset.mem_univ ⟨0, hM1⟩)).trans ?_
    rw [div_le_iff₀ hK_pos]
    calc (∑ k : Fin K, d (us k).1 (C (⟨0, hM1⟩, fun k' ↦ (us k').2) k))
        ≤ ∑ _k : Fin K, dmax := Finset.sum_le_sum fun k _ ↦ (le_abs_self _).trans (hd_bound _ _)
      _ = dmax * (K : ℝ) := by simp [mul_comm]
  let c_rate : ℝ := (M : ℝ) * (2 : ℝ) ^ (-(K : ℝ) * (R0 + δ / 4))
  have hc_rate_ge : (2 : ℝ) ^ ((K : ℝ) * (δ / 4)) ≤ c_rate := by
    have hM_gt : (2 : ℝ) ^ ((K : ℝ) * (R0 + δ / 2)) ≤ (M : ℝ) := by
      have hlt : (2 : ℝ) ^ ((K : ℝ) * (R0 + δ / 2)) < (M : ℝ) := by
        simp only [M, Nat.cast_add, Nat.cast_one]
        exact Nat.lt_floor_add_one _
      exact hlt.le
    calc (2 : ℝ) ^ ((K : ℝ) * (δ / 4))
        = (2 : ℝ) ^ ((K : ℝ) * (R0 + δ / 2)) * (2 : ℝ) ^ (-(K : ℝ) * (R0 + δ / 4)) := by
          rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
          congr 1; ring
      _ ≤ c_rate := mul_le_mul_of_nonneg_right hM_gt (Real.rpow_nonneg (by norm_num) _)
  have hexp_c_le : Real.exp (-c_rate) ≤ δ / (8 * dmax) :=
    (Real.exp_le_exp.mpr (neg_le_neg hc_rate_ge)).trans hK_exp
  have hus_exp : ∀ us : Fin K → U × S,
      (PMF.pi (fun _ : Fin K ↦ pUS) us).toReal *
        (∑ C, (codePMF C).toReal * bestDist C us) ≤
      (PMF.pi (fun _ : Fin K ↦ pUS) us).toReal * (D + δ / 2) +
        (2 * dmax) * ((∑ vK ∈ Finset.univ.filter (fun vK : Fin K → V ↦ (us, vK) ∉ Good),
            (PMF.pi (fun _ : Fin K ↦ qUSV) (eqv (us, vK))).toReal) +
          (PMF.pi (fun _ : Fin K ↦ pUS) us).toReal * Real.exp (-c_rate)) := by
    intro us
    let sK : Fin K → S := fun k ↦ (us k).2
    let p_q : ℝ := ∑ vK ∈ Finset.univ.filter (fun vK : Fin K → V ↦ (us, vK) ∈ Good),
      (PMF.pi (fun k : Fin K ↦ qS (sK k)) vK).toReal
    have hpq0 : 0 ≤ p_q := Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg
    have hpq1 : p_q ≤ 1 :=
      (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ ENNReal.toReal_nonneg).trans_eq
        (PMF.pi (fun k : Fin K ↦ qS (sK k))).sum_toReal_eq_one
    let BadCode : Finset (Fin M × (Fin K → S) → Fin K → V) :=
      Finset.univ.filter fun C ↦ ∀ m : Fin M, (us, C (m, sK)) ∉ Good
    have hBadCode_prob : (∑ C ∈ BadCode, (codePMF C).toReal) = (1 - p_q) ^ M :=
      covering_badCode_prob qS sK {vK | (us, vK) ∈ Good} p_q rfl
    have hsplit_C :
        (∑ C, (codePMF C).toReal * bestDist C us) ≤
          (D + δ / 2) + (2 * dmax) * (1 - p_q) ^ M := by
      have hpart := Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun C : Fin M × (Fin K → S) → Fin K → V ↦ ∀ m : Fin M, (us, C (m, sK)) ∉ Good)
        (fun C ↦ (codePMF C).toReal * bestDist C us)
      rw [← hpart]
      have hbad_le :
          (∑ C ∈ BadCode, (codePMF C).toReal * bestDist C us) ≤
            (∑ C ∈ BadCode, (codePMF C).toReal) * dmax := by
        rw [Finset.sum_mul]
        exact Finset.sum_le_sum fun C _ ↦
          mul_le_mul_of_nonneg_left (hbestDist_upper C us) ENNReal.toReal_nonneg
      have hgood_le :
          (∑ C ∈ Finset.univ.filter (fun C ↦ ¬ ∀ m : Fin M, (us, C (m, sK)) ∉ Good),
            (codePMF C).toReal * bestDist C us) ≤
          (1 - (1 - p_q) ^ M) * (D + δ / 2) := by
        have hsum_good_prob :
            (∑ C ∈ Finset.univ.filter (fun C ↦ ¬ ∀ m : Fin M, (us, C (m, sK)) ∉ Good),
              (codePMF C).toReal) = 1 - (1 - p_q) ^ M := by
          have hp := Finset.sum_filter_add_sum_filter_not Finset.univ
            (fun C : Fin M × (Fin K → S) → Fin K → V ↦ ∀ m : Fin M, (us, C (m, sK)) ∉ Good)
            (fun C ↦ (codePMF C).toReal)
          rw [codePMF.sum_toReal_eq_one] at hp
          change (∑ C ∈ BadCode, _) + _ = 1 at hp
          linarith [hBadCode_prob]
        calc (∑ C ∈ Finset.univ.filter _, (codePMF C).toReal * bestDist C us)
            ≤ ∑ C ∈ Finset.univ.filter _, (codePMF C).toReal * (D + δ / 2) := by
              refine Finset.sum_le_sum fun C hC ↦ ?_
              have hex := (Finset.mem_filter.mp hC).2
              push Not at hex
              obtain ⟨m, hm⟩ := hex
              exact mul_le_mul_of_nonneg_left (hbestDist_le_of_good C us m hm)
                ENNReal.toReal_nonneg
          _ = (1 - (1 - p_q) ^ M) * (D + δ / 2) := by
              rw [← Finset.sum_mul, hsum_good_prob]
      have hD_lower : -dmax ≤ D + δ / 2 := by
        have h1 : -dmax ≤ ∑ z : (U × S) × V, (qUSV z).toReal * distF z := by
          calc -dmax = ∑ z : (U × S) × V, (qUSV z).toReal * (-dmax) := by
                rw [← Finset.sum_mul, qUSV.sum_toReal_eq_one, one_mul]
            _ ≤ ∑ z : (U × S) × V, (qUSV z).toReal * distF z :=
                Finset.sum_le_sum fun z _ ↦ mul_le_mul_of_nonneg_left
                  (by linarith [neg_abs_le (distF z), hd_bound z.1.1 z.2]) ENNReal.toReal_nonneg
        linarith
      rw [hBadCode_prob] at hbad_le
      have hpow_nn : 0 ≤ (1 - p_q) ^ M := pow_nonneg (by linarith) M
      nlinarith
    let p_W : ℝ := ∑ vK ∈ Finset.univ.filter (fun vK : Fin K → V ↦ (us, vK) ∈ Good),
      ∏ k : Fin K, (W₀ (us k) (vK k)).toReal
    have hpW0 : 0 ≤ p_W := Finset.sum_nonneg fun _ _ ↦
      Finset.prod_nonneg fun _ _ ↦ ENNReal.toReal_nonneg
    have hpW1 : p_W ≤ 1 := by
      have hsum_le : p_W ≤ ∑ vK : Fin K → V, ∏ k : Fin K, (W₀ (us k) (vK k)).toReal :=
        Finset.sum_le_univ_sum_of_nonneg fun _ ↦
          Finset.prod_nonneg fun _ _ ↦ ENNReal.toReal_nonneg
      exact hsum_le.trans_eq (pi_prod_eq_one_univ (fun k : Fin K ↦ W₀ (us k)))
    have hp_us_lik :
        (PMF.pi (fun _ : Fin K ↦ pUS) us).toReal * p_W ≤
          (2 : ℝ) ^ ((K : ℝ) * (R0 + δ / 4)) *
            ((PMF.pi (fun _ : Fin K ↦ pUS) us).toReal * p_q) := by
      simp only [p_W, p_q, PMF.pi_apply, ENNReal.toReal_prod, Finset.mul_sum]
      refine Finset.sum_le_sum fun vK hvK ↦ ?_
      have hgood := (Finset.mem_filter.mp hvK).2
      calc (∏ k : Fin K, (pUS (us k)).toReal) * (∏ k : Fin K, (W₀ (us k) (vK k)).toReal)
          = ∏ k : Fin K, (pUS (us k)).toReal * (W₀ (us k) (vK k)).toReal :=
            Finset.prod_mul_distrib.symm
        _ ≤ (2 : ℝ) ^ ((K : ℝ) * (R0 + δ / 4)) *
              (∏ k : Fin K, (pUS (us k)).toReal * (qS (us k).2 (vK k)).toReal) :=
            hlikelihood us vK hgood
        _ = (2 : ℝ) ^ ((K : ℝ) * (R0 + δ / 4)) *
              ((∏ k : Fin K, (pUS (us k)).toReal) *
                (∏ k : Fin K, (qS (sK k) (vK k)).toReal)) := by
            rw [Finset.prod_mul_distrib]
    have hexp_bound :
        (PMF.pi (fun _ : Fin K ↦ pUS) us).toReal * (1 - p_q) ^ M ≤
          (PMF.pi (fun _ : Fin K ↦ pUS) us).toReal * (1 - p_W) +
            (PMF.pi (fun _ : Fin K ↦ pUS) us).toReal * Real.exp (-c_rate) := by
      by_cases hpus0 : (PMF.pi (fun _ : Fin K ↦ pUS) us).toReal = 0
      · rw [hpus0]; simp
      · have hpus_pos : 0 < (PMF.pi (fun _ : Fin K ↦ pUS) us).toReal :=
          lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hpus0)
        have hpq_ge : (2 : ℝ) ^ (-(K : ℝ) * (R0 + δ / 4)) * p_W ≤ p_q := by
          have h1 : p_W ≤ (2 : ℝ) ^ ((K : ℝ) * (R0 + δ / 4)) * p_q := by
            rw [← mul_assoc, mul_comm ((2 : ℝ) ^ ((K : ℝ) * (R0 + δ / 4)))
              ((PMF.pi (fun _ : Fin K ↦ pUS) us).toReal), mul_assoc] at hp_us_lik
            exact le_of_mul_le_mul_left hp_us_lik hpus_pos
          have h2 : (2 : ℝ) ^ (-(K : ℝ) * (R0 + δ / 4)) *
              ((2 : ℝ) ^ ((K : ℝ) * (R0 + δ / 4)) * p_q) = p_q := by
            rw [← mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
            have hexp0 : -(K : ℝ) * (R0 + δ / 4) + (K : ℝ) * (R0 + δ / 4) = 0 := by ring
            rw [hexp0, Real.rpow_zero, one_mul]
          have h3 := mul_le_mul_of_nonneg_left h1
            (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (-(K : ℝ) * (R0 + δ / 4)))
          linarith
        have hstep1 : (1 - p_q) ^ M ≤ Real.exp (-c_rate * p_W) := by
          refine (one_sub_pow_le_exp_neg_mul hpq1 M).trans (Real.exp_le_exp.mpr ?_)
          have hM_nn : (0 : ℝ) ≤ M := Nat.cast_nonneg M
          have hmul : (M : ℝ) * ((2 : ℝ) ^ (-(K : ℝ) * (R0 + δ / 4)) * p_W) ≤ (M : ℝ) * p_q :=
            mul_le_mul_of_nonneg_left hpq_ge hM_nn
          have hc_eq : -c_rate * p_W = -((M : ℝ) * ((2 : ℝ) ^ (-(K : ℝ) * (R0 + δ / 4)) * p_W)) :=
            by dsimp [c_rate]; ring
          rw [hc_eq]
          linarith
        have hstep2 : Real.exp (-c_rate * p_W) ≤ (1 - p_W) + Real.exp (-c_rate) :=
          exp_neg_mul_le_linear hpW0 hpW1
        calc (PMF.pi (fun _ : Fin K ↦ pUS) us).toReal * (1 - p_q) ^ M
            ≤ (PMF.pi (fun _ : Fin K ↦ pUS) us).toReal * ((1 - p_W) + Real.exp (-c_rate)) :=
              mul_le_mul_of_nonneg_left (hstep1.trans hstep2) hpus_pos.le
          _ = (PMF.pi (fun _ : Fin K ↦ pUS) us).toReal * (1 - p_W) +
                (PMF.pi (fun _ : Fin K ↦ pUS) us).toReal * Real.exp (-c_rate) := by ring
    have hcompl_us :
        (PMF.pi (fun _ : Fin K ↦ pUS) us).toReal * (1 - p_W) =
          ∑ vK ∈ Finset.univ.filter (fun vK : Fin K → V ↦ (us, vK) ∉ Good),
            (PMF.pi (fun _ : Fin K ↦ qUSV) (eqv (us, vK))).toReal := by
      have hpi_eqv : ∀ vK : Fin K → V,
          (PMF.pi (fun _ : Fin K ↦ qUSV) (eqv (us, vK))).toReal =
            (∏ k : Fin K, (pUS (us k)).toReal) * ∏ k : Fin K, (W₀ (us k) (vK k)).toReal :=
        fun vK ↦ by
          rw [PMF.pi_apply, ENNReal.toReal_prod]
          have hprod : (∏ k : Fin K, (qUSV (eqv (us, vK) k)).toReal) =
              ∏ k : Fin K, (pUS (us k)).toReal * (W₀ (us k) (vK k)).toReal :=
            Finset.prod_congr rfl fun k _ ↦ by
              dsimp [eqv, qUSV]
              rw [channelJointPMF_apply, ENNReal.toReal_mul]
          rw [hprod, Finset.prod_mul_distrib]
      have htot : (∑ vK : Fin K → V, (PMF.pi (fun _ : Fin K ↦ qUSV) (eqv (us, vK))).toReal) =
          (PMF.pi (fun _ : Fin K ↦ pUS) us).toReal := by
        simp_rw [hpi_eqv, ← Finset.mul_sum]
        rw [PMF.pi_apply, ENNReal.toReal_prod,
          pi_prod_eq_one_univ (fun k : Fin K ↦ W₀ (us k)), mul_one]
      have hgood_qUSV :
          (∑ vK ∈ Finset.univ.filter (fun vK : Fin K → V ↦ (us, vK) ∈ Good),
            (PMF.pi (fun _ : Fin K ↦ qUSV) (eqv (us, vK))).toReal) =
          (PMF.pi (fun _ : Fin K ↦ pUS) us).toReal * p_W := by
        simp_rw [hpi_eqv, ← Finset.mul_sum, p_W, PMF.pi_apply, ENNReal.toReal_prod]
      have hpart := Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun vK : Fin K → V ↦ (us, vK) ∈ Good)
        (fun vK ↦ (PMF.pi (fun _ : Fin K ↦ qUSV) (eqv (us, vK))).toReal)
      linarith
    calc (PMF.pi (fun _ : Fin K ↦ pUS) us).toReal * (∑ C, (codePMF C).toReal * bestDist C us)
        ≤ (PMF.pi (fun _ : Fin K ↦ pUS) us).toReal * ((D + δ / 2) + (2 * dmax) * (1 - p_q) ^ M) :=
          mul_le_mul_of_nonneg_left hsplit_C ENNReal.toReal_nonneg
      _ = (PMF.pi (fun _ : Fin K ↦ pUS) us).toReal * (D + δ / 2) +
            (2 * dmax) * ((PMF.pi (fun _ : Fin K ↦ pUS) us).toReal * (1 - p_q) ^ M) := by ring
      _ ≤ (PMF.pi (fun _ : Fin K ↦ pUS) us).toReal * (D + δ / 2) +
            (2 * dmax) * ((PMF.pi (fun _ : Fin K ↦ pUS) us).toReal * (1 - p_W) +
              (PMF.pi (fun _ : Fin K ↦ pUS) us).toReal * Real.exp (-c_rate)) :=
          add_le_add_right
            (mul_le_mul_of_nonneg_left hexp_bound (by positivity : 0 ≤ 2 * dmax)) _
      _ = (PMF.pi (fun _ : Fin K ↦ pUS) us).toReal * (D + δ / 2) +
            (2 * dmax) * ((∑ vK ∈ Finset.univ.filter (fun vK : Fin K → V ↦ (us, vK) ∉ Good),
                (PMF.pi (fun _ : Fin K ↦ qUSV) (eqv (us, vK))).toReal) +
              (PMF.pi (fun _ : Fin K ↦ pUS) us).toReal * Real.exp (-c_rate)) := by
          rw [hcompl_us]
  have hexp_total :
      (∑ C, (codePMF C).toReal *
        (∑ us : Fin K → U × S, (PMF.pi (fun _ : Fin K ↦ pUS) us).toReal * bestDist C us)) ≤
      D + δ := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    have hcomm : ∀ us : Fin K → U × S,
        (∑ C, (codePMF C).toReal *
          ((PMF.pi (fun _ : Fin K ↦ pUS) us).toReal * bestDist C us)) =
        (PMF.pi (fun _ : Fin K ↦ pUS) us).toReal *
          (∑ C, (codePMF C).toReal * bestDist C us) := fun us ↦ by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun C _ ↦ by ring
    simp_rw [hcomm]
    have hsum_notGood :
        (∑ us : Fin K → U × S,
            (∑ vK ∈ Finset.univ.filter (fun vK : Fin K → V ↦ (us, vK) ∉ Good),
              (PMF.pi (fun _ : Fin K ↦ qUSV) (eqv (us, vK))).toReal)) =
          ∑ z ∈ Finset.univ.filter (fun z : (Fin K → U × S) × (Fin K → V) ↦ z ∉ Good),
            (PMF.pi (fun _ : Fin K ↦ qUSV) (eqv z)).toReal := by
      simp_rw [Finset.sum_filter]
      rw [Fintype.sum_prod_type]
    calc (∑ us : Fin K → U × S,
            (PMF.pi (fun _ : Fin K ↦ pUS) us).toReal *
              (∑ C, (codePMF C).toReal * bestDist C us))
        ≤ ∑ us : Fin K → U × S,
            ((PMF.pi (fun _ : Fin K ↦ pUS) us).toReal * (D + δ / 2) +
              (2 * dmax) * ((∑ vK ∈ Finset.univ.filter (fun vK : Fin K → V ↦ (us, vK) ∉ Good),
                  (PMF.pi (fun _ : Fin K ↦ qUSV) (eqv (us, vK))).toReal) +
                (PMF.pi (fun _ : Fin K ↦ pUS) us).toReal * Real.exp (-c_rate))) :=
          Finset.sum_le_sum fun us _ ↦ hus_exp us
      _ = (D + δ / 2) + (2 * dmax) *
            ((∑ z ∈ Finset.univ.filter (fun z : (Fin K → U × S) × (Fin K → V) ↦ z ∉ Good),
                (PMF.pi (fun _ : Fin K ↦ qUSV) (eqv z)).toReal) + Real.exp (-c_rate)) := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul,
            (PMF.pi (fun _ : Fin K ↦ pUS)).sum_toReal_eq_one, one_mul, ← Finset.mul_sum]
          congr 1; congr 1
          rw [Finset.sum_add_distrib, hsum_notGood, ← Finset.sum_mul,
            (PMF.pi (fun _ : Fin K ↦ pUS)).sum_toReal_eq_one, one_mul]
      _ ≤ (D + δ / 2) + (2 * dmax) * (δ / (8 * dmax) + δ / (8 * dmax)) :=
          add_le_add_right
            (mul_le_mul_of_nonneg_left (add_le_add hGood_compl hexp_c_le)
              (by positivity : 0 ≤ 2 * dmax)) _
      _ = D + δ := by field_simp [hdmax_pos.ne']; ring
  obtain ⟨C₀, hC₀⟩ := exists_le_of_pmf_expectation_le_sic codePMF hexp_total
  refine ⟨K, M, fun ⟨uK, sK⟩ ↦ bestIdx C₀ (fun k ↦ (uK k, sK k)),
    fun ⟨m, sK⟩ ↦ C₀ (m, sK), hK1, hM1, hM_rate, ?_⟩
  simpa only [hbestIdx_spec] using hC₀

private lemma pi_map_restrict_block {a K₀ : ℕ} {α : Type*} [Finite α]
    (q : Fin (a * K₀) → PMF α) (e : Fin a × Fin K₀ ≃ Fin (a * K₀)) (j : Fin a) :
    (PMF.pi q).map (fun x k₀ ↦ x (e (j, k₀))) = PMF.pi (fun k₀ ↦ q (e (j, k₀))) := by
  classical
  have : Fintype α := Fintype.ofFinite α
  ext w₀
  rw [PMF.map_apply, PMF.pi_apply]
  let img : Finset (Fin (a * K₀)) := Finset.univ.image (fun k₀ ↦ e (j, k₀))
  let eSplit : ((Fin K₀ → α) × (∀ i : {i : Fin (a * K₀) // i ∉ img}, α)) ≃
      (Fin (a * K₀) → α) :=
    { toFun := fun ⟨w, r⟩ i ↦
        if hi : ∃ k₀ : Fin K₀, e (j, k₀) = i then w hi.choose
        else r ⟨i, by simpa [img] using hi⟩
      invFun := fun x ↦ (fun k₀ ↦ x (e (j, k₀)), fun i ↦ x i.val)
      left_inv := fun ⟨w, r⟩ ↦ by
        refine Prod.ext (funext fun k₀ ↦ ?_) (funext fun ⟨i, hi⟩ ↦ ?_)
        · have hex : ∃ k₀' : Fin K₀, e (j, k₀') = e (j, k₀) := ⟨k₀, rfl⟩
          have hch : hex.choose = k₀ := (Prod.mk.inj (e.injective hex.choose_spec)).2
          change (if hi : ∃ k₀' : Fin K₀, e (j, k₀') = e (j, k₀) then w hi.choose else _) = w k₀
          rw [dite_eq_left hex, hch]
        · have hnot : ¬ ∃ k₀ : Fin K₀, e (j, k₀) = i := by simpa [img] using hi
          simp [hnot]
      right_inv := fun x ↦ by
        funext i; dsimp only; split_ifs with hi
        · exact congrArg x hi.choose_spec
        · rfl }
  rw [← eSplit.tsum_eq, _root_.tsum_prod']
  have heval : ∀ (w : Fin K₀ → α) (r : ∀ i : {i : Fin (a * K₀) // i ∉ img}, α),
      (fun k₀ ↦ eSplit (w, r) (e (j, k₀))) = w := fun w r ↦ by
    funext k₀
    have hex : ∃ k₀' : Fin K₀, e (j, k₀') = e (j, k₀) := ⟨k₀, rfl⟩
    have hch : hex.choose = k₀ := (Prod.mk.inj (e.injective hex.choose_spec)).2
    change (if hi : ∃ k₀' : Fin K₀, e (j, k₀') = e (j, k₀) then w hi.choose else _) = w k₀
    rw [dite_eq_left hex, hch]
  have hprod_s : ∀ (w : Fin K₀ → α) (r : ∀ i : {i : Fin (a * K₀) // i ∉ img}, α),
      PMF.pi q (eSplit (w, r)) =
        (∏ k₀ : Fin K₀, q (e (j, k₀)) (w k₀)) *
          ∏ i : {i : Fin (a * K₀) // i ∉ img}, q i.val (r i) := fun w r ↦ by
    rw [PMF.pi_apply, ← Finset.prod_mul_prod_compl img]
    congr 1
    · rw [Finset.prod_image fun k₁ _ k₂ _ h ↦ (Prod.mk.inj (e.injective h)).2]
      refine Finset.prod_congr rfl fun k₀ _ ↦ congrArg (q (e (j, k₀))) (congrFun (heval w r) k₀)
    · rw [← Finset.prod_coe_sort imgᶜ]
      let esub : ↥imgᶜ ≃ {i : Fin (a * K₀) // i ∉ img} :=
        { toFun := fun i ↦ ⟨i.val, Finset.mem_compl.mp i.property⟩
          invFun := fun i ↦ ⟨i.val, Finset.mem_compl.mpr i.property⟩
          left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
      rw [← esub.symm.prod_comp]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      have hnot : ¬ ∃ k₀ : Fin K₀, e (j, k₀) = i.val := by simpa [img] using i.property
      simp [eSplit, esub, hnot]
  have hrow_w : ∀ w : Fin K₀ → α,
      (∑' r : ∀ i : {i : Fin (a * K₀) // i ∉ img}, α,
        if w₀ = (fun k₀ ↦ eSplit (w, r) (e (j, k₀))) then
          PMF.pi q (eSplit (w, r)) else 0) =
      if w₀ = w then ∏ k₀ : Fin K₀, q (e (j, k₀)) (w k₀) else 0 := fun w ↦ by
    simp_rw [heval w, hprod_s w]
    by_cases hw : w₀ = w
    · have h1 : (∑' r : ∀ i : {i : Fin (a * K₀) // i ∉ img}, α, ∏ i, q i.val (r i)) = 1 := by
        simpa [PMF.pi_apply] using (PMF.pi (fun i : {i : Fin
            (a * K₀) // i ∉ img} ↦ q i.val)).tsum_coe
      simp_rw [ite_eq_left hw]
      rw [ENNReal.tsum_mul_left, h1, mul_one]
    · simp_rw [ite_eq_right hw, tsum_zero]
  refine (tsum_congr fun w ↦ by convert hrow_w w).trans ?_
  rw [tsum_fintype, Fintype.sum_eq_single w₀ (fun w hw ↦ ite_eq_right hw.symm),
    ite_eq_left rfl]

private lemma jscc_block_source_marginal {a K₀ : ℕ} {α : Type*} [Finite α] (p : PMF α)
    (eK : Fin a × Fin K₀ ≃ Fin (a * K₀)) (j : Fin a) :
    (PMF.pi (fun _ : Fin (a * K₀) ↦ p)).map (fun us k₀ ↦ us (eK (j, k₀))) =
      PMF.pi (fun _ : Fin K₀ ↦ p) :=
  pi_map_restrict_block (fun _ : Fin (a * K₀) ↦ p) eK j

omit [Fintype X] [Fintype Y] in
private lemma jscc_block_channel_marginal {b N₀ : ℕ} [Finite Y]
    (Wch : DiscreteChannel X Y) (eN : Fin b × Fin N₀ ≃ Fin (b * N₀))
    (xN : Fin (b * N₀) → X) (l : Fin b) (x₀ : Fin N₀ → X)
    (henc : ∀ n₀ : Fin N₀, xN (eN (l, n₀)) = x₀ n₀) :
    ((PMF.pi fun i : Fin (b * N₀) ↦ Wch (xN i)).map (fun yN n₀ ↦ yN (eN (l, n₀)))) =
      dmcExtend N₀ Wch x₀ := by
  rw [pi_map_restrict_block (fun i : Fin (b * N₀) ↦ Wch (xN i)) eN l, dmcExtend_def]
  simp only [henc]

/-- **Joint source-channel separation direct achievability**: whenever
`siRdFeasibleChannels pUS d D` is nonempty, `X` is nonempty, `0 ≤ ρ`, and either
`ρ * siRateDistortion pUS d D < infoCapacity Wch` or
`siRateDistortion pUS d D = 0 ∧ 0 ≤ infoCapacity Wch`, there exists a `(K, N)` two-sided
side-information JSCC code achieving `K / N ≥ ρ - ε` and distortion `≤ D + ε`. -/
theorem exists_siJsccCode_achievable [Nonempty X] (pUS : PMF (U × S)) (Wch : DiscreteChannel X Y)
    (d : U → V → ℝ) {D ρ : ℝ} (hfeas : (siRdFeasibleChannels pUS d D).Nonempty)
    (hρ : 0 ≤ ρ)
    (hstrict : ρ * siRateDistortion pUS d D < infoCapacity Wch ∨
      (siRateDistortion pUS d D = 0 ∧ 0 ≤ infoCapacity Wch))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (K N : ℕ) (code : SideInfoJSCCCode U S X Y V K N),
      1 ≤ K ∧ 1 ≤ N ∧ ρ - ε ≤ (K : ℝ) / (N : ℝ) ∧
        siJsccAvgDistortion pUS Wch d code ≤ D + ε := by
  classical
  obtain ⟨x₀⟩ := ‹Nonempty X›
  rcases eq_or_lt_of_le (siRateDistortion_nonneg hfeas) with hR0 | hR_pos
  · obtain ⟨g, hg⟩ := (siRateDistortion_eq_zero_iff pUS d D hfeas).mp hR0.symm
    let K : ℕ := max 1 (Nat.ceil ρ)
    have hK1 : 1 ≤ K := le_max_left 1 _
    let code : SideInfoJSCCCode U S X Y V K 1 :=
      { enc := fun _ _ ↦ x₀
        dec := fun ⟨_, sK⟩ k ↦ g (sK k) }
    refine ⟨K, 1, code, hK1, le_rfl, ?_, ?_⟩
    · simp only [Nat.cast_one, div_one]
      have hceil : ρ ≤ (K : ℝ) := (Nat.le_ceil ρ).trans (Nat.cast_le.mpr (le_max_right 1 _))
      linarith
    · rw [siJsccAvgDistortion_def]
      have hK_pos : (0 : ℝ) < K := by exact_mod_cast hK1
      have hsum :
          (∑ z, ((siJsccJointLaw pUS Wch code) z).toReal *
            ((∑ k : Fin K, d (z.1 k) (z.2.2.2.2 k)) / (K : ℝ))) =
          ∑ u : U, ∑ s : S, (pUS (u, s)).toReal * d u (g s) := by
        have hterm : ∀ z : (Fin K → U) × (Fin K → S) × (Fin 1 → X) × (Fin 1 → Y) × (Fin K → V),
            ((siJsccJointLaw pUS Wch code) z).toReal *
              ((∑ k : Fin K, d (z.1 k) (z.2.2.2.2 k)) / (K : ℝ)) =
            (∑ k : Fin K, ((siJsccJointLaw pUS Wch code) z).toReal * d (z.1 k) (z.2.2.2.2 k)) /
              (K : ℝ) := fun z ↦ by
          rw [mul_div_assoc', Finset.mul_sum]
        simp_rw [hterm, ← Finset.sum_div]
        rw [Finset.sum_comm]
        have hcoord : ∀ k : Fin K,
            (∑ z, ((siJsccJointLaw pUS Wch code) z).toReal * d (z.1 k) (z.2.2.2.2 k)) =
              ∑ u : U, ∑ s : S, (pUS (u, s)).toReal * d u (g s) := fun k ↦ by
          have hdec_eq : ∀ z, ((siJsccJointLaw pUS Wch code) z).toReal * d (z.1 k) (z.2.2.2.2 k) =
              ((siJsccJointLaw pUS Wch code) z).toReal * d (z.1 k) (g (z.2.1 k)) := fun z ↦ by
            rcases z with ⟨uK, sK, xN, yN, vK⟩
            by_cases hv : vK = fun k' ↦ g (sK k')
            · subst hv; rfl
            · simp [siJsccJointLaw_apply, code, hv]
          simp_rw [hdec_eq]
          have hcomp := sum_toReal_mul_comp (siJsccJointLaw pUS Wch code)
            (fun z : (Fin K → U) × (Fin K → S) × (Fin 1 → X) × (Fin 1 → Y) × (Fin K → V) ↦
              (z.1 k, z.2.1 k)) (fun p : U × S ↦ d p.1 (g p.2))
          have hmap_k : (siJsccJointLaw pUS Wch code).map
              (fun z : (Fin K → U) × (Fin K → S) × (Fin 1 → X) × (Fin 1 → Y) × (Fin K → V) ↦
                (z.1 k, z.2.1 k)) = pUS := by
            have hcomp2 : (fun z : (Fin K → U) × (Fin K → S) × (Fin 1 → X) × (Fin 1 → Y) ×
                (Fin K → V) ↦ (z.1 k, z.2.1 k)) =
                (fun us : Fin K → U × S ↦ us k) ∘
                  fun z ↦ fun j : Fin K ↦ (z.1 j, z.2.1 j) := rfl
            rw [hcomp2, ← PMF.map_comp, siJsccJointLaw_map_source, map_eval_pi_const]
          rw [hmap_k] at hcomp
          calc (∑ x, ((siJsccJointLaw pUS Wch code) x).toReal * d (x.1 k) (g (x.2.1 k)))
              = ∑ b : U × S, (pUS b).toReal * d b.1 (g b.2) := hcomp
            _ = ∑ u : U, ∑ s : S, (pUS (u, s)).toReal * d u (g s) := Fintype.sum_prod_type _
        simp_rw [hcoord, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          mul_div_cancel_left₀ _ hK_pos.ne']
      rw [hsum]
      linarith
  · have hlt : ρ * siRateDistortion pUS d D < infoCapacity Wch := by
      rcases hstrict with h1 | ⟨h0, _⟩
      · exact h1
      · linarith
    let R0 := siRateDistortion pUS d D
    let C := infoCapacity Wch
    have hC_pos : 0 < C := lt_of_le_of_lt (mul_nonneg hρ hR_pos.le) hlt
    let dmax : ℝ := ∑ u : U, ∑ v : V, |d u v| + 1
    have hd_bound : ∀ u v, |d u v| ≤ dmax := fun u v ↦ by
      have h1 : |d u v| ≤ ∑ v' : V, |d u v'| :=
        Finset.single_le_sum (f := fun v' ↦ |d u v'|) (fun v' _ ↦ abs_nonneg _) (Finset.mem_univ v)
      have h2 : (∑ v' : V, |d u v'|) ≤ ∑ u' : U, ∑ v' : V, |d u' v'| :=
        Finset.single_le_sum (f := fun u' ↦ ∑ v' : V, |d u' v'|)
          (fun u' _ ↦ Finset.sum_nonneg fun v' _ ↦ abs_nonneg _) (Finset.mem_univ u)
      linarith
    have hdmax_pos : 0 < dmax := by
      have hnonneg : 0 ≤ ∑ u : U, ∑ v : V, |d u v| :=
        Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      linarith
    let lo : ℝ := max 0 (ρ - ε)
    let hi : ℝ := min (ρ + 1) (C / R0)
    have hlo_nn : 0 ≤ lo := le_max_left _ _
    have hlo_lt_hi : lo < hi := by
      refine max_lt (lt_min (by linarith) (div_pos hC_pos hR_pos)) ?_
      refine lt_min (by linarith) ((lt_div_iff₀ hR_pos).mpr ?_)
      have h1 : (ρ - ε) * R0 < ρ * R0 := mul_lt_mul_of_pos_right (by linarith) hR_pos
      linarith
    let q : ℕ := Nat.floor (2 / (hi - lo)) + 1
    have hq1 : 1 ≤ q := Nat.succ_le_succ (Nat.zero_le _)
    have hq_pos : (0 : ℝ) < q := by exact_mod_cast hq1
    have hq_inv : 1 / (q : ℝ) < (hi - lo) / 2 := by
      have hgt : 2 / (hi - lo) < (q : ℝ) := by
        simp only [q, Nat.cast_add, Nat.cast_one]
        exact Nat.lt_floor_add_one _
      have h2 : 2 < (q : ℝ) * (hi - lo) := (div_lt_iff₀ (sub_pos.mpr hlo_lt_hi)).mp hgt
      rw [div_lt_div_iff₀ hq_pos (by norm_num)]
      linarith
    let p : ℕ := Nat.floor ((q : ℝ) * lo) + 1
    have hp1 : 1 ≤ p := Nat.succ_le_succ (Nat.zero_le _)
    have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp1
    let r_rat : ℝ := (p : ℝ) / (q : ℝ)
    have hr_pos : 0 < r_rat := div_pos hp_pos hq_pos
    have hρ_sub_le_r : ρ - ε ≤ r_rat := by
      have hlt_p : (q : ℝ) * lo < (p : ℝ) := by
        simp only [p, Nat.cast_add, Nat.cast_one]
        exact Nat.lt_floor_add_one _
      have hlo_le : lo ≤ r_rat := by
        rw [le_div_iff₀ hq_pos]
        linarith
      exact (le_max_right 0 (ρ - ε)).trans hlo_le
    have hr_mul_lt_C : r_rat * R0 < C := by
      have hp_le : (p : ℝ) ≤ (q : ℝ) * lo + 1 := by
        have hf := Nat.floor_le (mul_nonneg hq_pos.le hlo_nn)
        simp only [p, Nat.cast_add, Nat.cast_one]; linarith
      have hr_le : r_rat ≤ lo + 1 / (q : ℝ) := by
        rw [div_le_iff₀ hq_pos]
        have h1 : (lo + 1 / (q : ℝ)) * (q : ℝ) = (q : ℝ) * lo + 1 := by
          rw [add_mul, one_div_mul_cancel hq_pos.ne']; ring
        linarith
      have hr_lt_hi : r_rat < hi := by linarith
      exact (lt_div_iff₀ hR_pos).mp (hr_lt_hi.trans_le (min_le_right _ _))
    let gap_c : ℝ := C - r_rat * R0
    have hgap_c : 0 < gap_c := sub_pos.mpr hr_mul_lt_C
    let R_src : ℝ := R0 + gap_c / (2 * r_rat)
    let R_ch : ℝ := r_rat * R_src + gap_c / 4
    have hRch_nn : 0 ≤ R_ch := by positivity
    have hRch_lt_C : R_ch < C := by
      have hmul : r_rat * R_src = r_rat * R0 + gap_c / 2 := by
        dsimp [R_src]; field_simp [hr_pos.ne']
      dsimp [R_ch, gap_c] at hmul ⊢
      linarith
    let δ_src : ℝ := min (ε / 2) (gap_c / (2 * r_rat))
    have hδ_src : 0 < δ_src := lt_min (by linarith) (by positivity)
    obtain ⟨K₀, M₀, α₀, β₀, hK₀1, hM₀1, hrate_src, hdist_src⟩ :=
      exists_siSourceCode_covering pUS d D hfeas hδ_src
    have hK₀_pos : (0 : ℝ) < K₀ := by exact_mod_cast hK₀1
    have hM₀_pos : (0 : ℝ) < M₀ := by exact_mod_cast hM₀1
    have hrate_src_le : Real.logb 2 (M₀ : ℝ) / (K₀ : ℝ) ≤ R_src :=
      hrate_src.le.trans (add_le_add_right (min_le_right _ _) R0)
    let b : ℕ := q * K₀
    have hb1 : 1 ≤ b := Nat.mul_pos hq1 hK₀1
    have hb_pos : (0 : ℝ) < b := by exact_mod_cast hb1
    let η : ℝ := min (gap_c / 8) ((ε / 2) / ((b : ℝ) * (2 * dmax)))
    have hη_pos : 0 < η := lt_min (by positivity) (by positivity)
    obtain ⟨_, M_seq, C_seq, hM_seq, hTendsto⟩ :=
      isAchievableMaxRate_of_lt_infoCapacity hRch_nn hRch_lt_C
    obtain ⟨N₀, hN₀_err, hN₀1⟩ :=
      ((hTendsto.eventually (gt_mem_nhds hη_pos)).and (eventually_ge_atTop 1)).exists
    have hN₀_pos : (0 : ℝ) < N₀ := by exact_mod_cast hN₀1
    let M_ch : ℕ := M_seq N₀
    let C_ch : ChannelBlockCode X Y N₀ M_ch := C_seq N₀
    have hM_ch1 : 1 ≤ M_ch := (hM_seq N₀ hN₀1).1
    have hM_ch_pos : (0 : ℝ) < M_ch := by exact_mod_cast hM_ch1
    have hRch_le : R_ch ≤ Real.logb 2 (M_ch : ℝ) / (N₀ : ℝ) := (hM_seq N₀ hN₀1).2
    let a : ℕ := p * N₀
    have ha1 : 1 ≤ a := Nat.mul_pos hp1 hN₀1
    have ha_pos : (0 : ℝ) < a := by exact_mod_cast ha1
    let K : ℕ := a * K₀
    let N : ℕ := b * N₀
    have hK1 : 1 ≤ K := Nat.mul_pos ha1 hK₀1
    have hN1 : 1 ≤ N := Nat.mul_pos hb1 hN₀1
    have hKN_ratio : ρ - ε ≤ (K : ℝ) / (N : ℝ) := by
      have heq : (K : ℝ) / (N : ℝ) = r_rat := by
        dsimp [K, N, a, b, r_rat]
        push_cast
        field_simp [hq_pos.ne', hK₀_pos.ne', hN₀_pos.ne']
      rwa [heq]
    have hM_card : M₀ ^ a ≤ M_ch ^ b := by
      have hlog2 := log_two_pos_sic
      have h1 : Real.log (M₀ : ℝ) ≤ (K₀ : ℝ) * R_src * Real.log 2 := by
        rw [Real.logb, div_div, mul_comm (Real.log 2) (K₀ : ℝ)] at hrate_src_le
        have h1' := (div_le_iff₀ (mul_pos hK₀_pos hlog2)).mp hrate_src_le
        linarith
      have h2 : (N₀ : ℝ) * R_ch * Real.log 2 ≤ Real.log (M_ch : ℝ) := by
        rw [Real.logb, div_div, mul_comm (Real.log 2) (N₀ : ℝ)] at hRch_le
        have h2' := (le_div_iff₀ (mul_pos hN₀_pos hlog2)).mp hRch_le
        linarith
      have h3 : Real.log (((M₀ ^ a : ℕ) : ℝ)) ≤ Real.log (((M_ch ^ b : ℕ) : ℝ)) := by
        simp only [Nat.cast_pow, Real.log_pow]
        have hstep1 : (a : ℝ) * Real.log (M₀ : ℝ) ≤ (a : ℝ) * ((K₀ : ℝ) * R_src * Real.log 2) :=
          mul_le_mul_of_nonneg_left h1 ha_pos.le
        have hstep2 : (a : ℝ) * ((K₀ : ℝ) * R_src * Real.log 2) ≤
            (b : ℝ) * ((N₀ : ℝ) * R_ch * Real.log 2) := by
          have heq_ab : (a : ℝ) * ((K₀ : ℝ) * R_src * Real.log 2) =
              (b : ℝ) * ((N₀ : ℝ) * (r_rat * R_src) * Real.log 2) := by
            dsimp [a, b, r_rat]; push_cast; field_simp [hq_pos.ne']
          rw [heq_ab]
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ hlog2.le) hb_pos.le
          refine mul_le_mul_of_nonneg_left ?_ hN₀_pos.le
          dsimp [R_ch]; linarith
        have hstep3 : (b : ℝ) * ((N₀ : ℝ) * R_ch * Real.log 2) ≤ (b : ℝ) * Real.log (M_ch : ℝ) :=
          mul_le_mul_of_nonneg_left h2 hb_pos.le
        linarith
      exact_mod_cast (Real.log_le_log_iff (by positivity) (by positivity)).mp h3
    let eA : (Fin a → Fin M₀) ≃ Fin (M₀ ^ a) := Fintype.equivFinOfCardEq (by simp)
    let eB : (Fin b → Fin M_ch) ≃ Fin (M_ch ^ b) := Fintype.equivFinOfCardEq (by simp)
    let emb : (Fin a → Fin M₀) → (Fin b → Fin M_ch) := fun mA ↦
      eB.symm (Fin.castLE hM_card (eA mA))
    let proj : (Fin b → Fin M_ch) → (Fin a → Fin M₀) := fun mB ↦
      if h : (eB mB).val < M₀ ^ a then eA.symm ⟨(eB mB).val, h⟩ else fun _ ↦ ⟨0, hM₀1⟩
    have hproj_emb : ∀ mA : Fin a → Fin M₀, proj (emb mA) = mA := fun mA ↦ by
      dsimp [proj, emb]
      rw [eB.apply_symm_apply]
      have hlt : (eA mA).val < M₀ ^ a := (eA mA).isLt
      simp [hlt]
    let eK : Fin a × Fin K₀ ≃ Fin K := finProdFinEquiv
    let eN : Fin b × Fin N₀ ≃ Fin N := finProdFinEquiv
    let code : SideInfoJSCCCode U S X Y V K N :=
      { enc := fun ⟨uK, sK⟩ idx ↦
          let pN := eN.symm idx
          let mA : Fin a → Fin M₀ := fun j ↦
            α₀ (fun k₀ ↦ uK (eK (j, k₀)), fun k₀ ↦ sK (eK (j, k₀)))
          C_ch.encoder (emb mA pN.1) pN.2
        dec := fun ⟨yN, sK⟩ idx ↦
          let pK := eK.symm idx
          let mB_hat : Fin b → Fin M_ch := fun l ↦
            C_ch.decoder (fun n₀ ↦ yN (eN (l, n₀)))
          let mA_hat : Fin a → Fin M₀ := proj mB_hat
          β₀ (mA_hat pK.1, fun k₀ ↦ sK (eK (pK.1, k₀))) pK.2 }
    refine ⟨K, N, code, hK1, hN1, hKN_ratio, ?_⟩
    let srcBlockDist : (Fin K → U) → (Fin K → S) → ℝ := fun uK sK ↦
      (∑ j : Fin a, (∑ k₀ : Fin K₀,
        d (uK (eK (j, k₀)))
          (β₀ (α₀ (fun k₀' ↦ uK (eK (j, k₀')), fun k₀' ↦ sK (eK (j, k₀'))),
            fun k₀' ↦ sK (eK (j, k₀'))) k₀)) / (K₀ : ℝ)) / (a : ℝ)
    have hsrc_bound : ∀ uK sK, |srcBlockDist uK sK| ≤ dmax := fun uK sK ↦ by
      dsimp [srcBlockDist]
      rw [abs_div, abs_of_pos ha_pos, div_le_iff₀ ha_pos]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ j : Fin a, |(∑ k₀ : Fin K₀, _) / (K₀ : ℝ)|
          ≤ ∑ _j : Fin a, dmax := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            rw [abs_div, abs_of_pos hK₀_pos, div_le_iff₀ hK₀_pos]
            refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
            calc ∑ k₀ : Fin K₀, |d _ _| ≤ ∑ _k₀ : Fin K₀, dmax :=
                  Finset.sum_le_sum fun k₀ _ ↦ hd_bound _ _
              _ = dmax * (K₀ : ℝ) := by simp [mul_comm]
        _ = dmax * (a : ℝ) := by simp [mul_comm]
    have hptwise : ∀ z : (Fin K → U) × (Fin K → S) × (Fin N → X) × (Fin N → Y) × (Fin K → V),
        siJsccJointLaw pUS Wch code z ≠ 0 →
        ((∑ i : Fin K, d (z.1 i) (z.2.2.2.2 i)) / (K : ℝ)) ≤
          srcBlockDist z.1 z.2.1 +
            ∑ l : Fin b,
              (if C_ch.decoder (fun n₀ ↦ z.2.2.2.1 (eN (l, n₀))) ≠
                  emb (fun j ↦ α₀ (fun k₀ ↦ z.1 (eK (j, k₀)), fun k₀ ↦ z.2.1 (eK (j, k₀)))) l
                then 2 * dmax else 0) := by
      rintro ⟨uK, sK, xN, yN, vK⟩ hz
      have hv_eq : vK = code.dec (yN, sK) := by
        by_contra hne
        apply hz
        simp [siJsccJointLaw_apply, hne]
      by_cases hall_ok : ∀ l : Fin b,
          C_ch.decoder (fun n₀ ↦ yN (eN (l, n₀))) =
            emb (fun j ↦ α₀ (fun k₀ ↦ uK (eK (j, k₀)), fun k₀ ↦ sK (eK (j, k₀)))) l
      · have hzero_pen :
            (∑ l : Fin b,
              (if C_ch.decoder (fun n₀ ↦ yN (eN (l, n₀))) ≠
                  emb (fun j ↦ α₀ (fun k₀ ↦ uK (eK (j, k₀)), fun k₀ ↦ sK (eK (j, k₀)))) l
                then 2 * dmax else 0)) = 0 :=
          Finset.sum_eq_zero fun l _ ↦ ite_eq_right (not_not.mpr (hall_ok l))
        rw [hzero_pen, add_zero]
        have hmB_eq : (fun l : Fin b ↦ C_ch.decoder (fun n₀ ↦ yN (eN (l, n₀)))) =
            emb (fun j ↦ α₀ (fun k₀ ↦ uK (eK (j, k₀)), fun k₀ ↦ sK (eK (j, k₀)))) :=
          funext hall_ok
        have hmA_eq : proj (fun l : Fin b ↦ C_ch.decoder (fun n₀ ↦ yN (eN (l, n₀)))) =
            fun j ↦ α₀ (fun k₀ ↦ uK (eK (j, k₀)), fun k₀ ↦ sK (eK (j, k₀))) := by
          rw [hmB_eq, hproj_emb]
        have heq_sum : (∑ i : Fin K, d (uK i) (vK i)) / (K : ℝ) = srcBlockDist uK sK := by
          rw [← eK.sum_comp, Fintype.sum_prod_type]
          dsimp [srcBlockDist, K]
          push_cast
          simp_rw [← Finset.sum_div, div_div, mul_comm (K₀ : ℝ) (a : ℝ)]
          refine congrArg (· / ((a : ℝ) * (K₀ : ℝ)))
            (Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k₀ _ ↦ ?_)
          rw [hv_eq]
          dsimp [code]
          rw [eK.symm_apply_apply]
          exact congrArg (fun m ↦ d (uK (eK (j, k₀))) (β₀ (m, fun k₀' ↦ sK (eK (j, k₀'))) k₀))
            (congrFun hmA_eq j)
        exact heq_sum.le
      · push Not at hall_ok
        obtain ⟨l₀, hl₀⟩ := hall_ok
        have hpen_ge : 2 * dmax ≤
            ∑ l : Fin b,
              (if C_ch.decoder (fun n₀ ↦ yN (eN (l, n₀))) ≠
                  emb (fun j ↦ α₀ (fun k₀ ↦ uK (eK (j, k₀)), fun k₀ ↦ sK (eK (j, k₀)))) l
                then 2 * dmax else 0) :=
          calc 2 * dmax
              = (if C_ch.decoder (fun n₀ ↦ yN (eN (l₀, n₀))) ≠
                    emb (fun j ↦ α₀ (fun k₀ ↦ uK (eK (j, k₀)),
                      fun k₀ ↦ sK (eK (j, k₀)))) l₀
                  then 2 * dmax else 0) := (ite_eq_left hl₀).symm
            _ ≤ ∑ l : Fin b,
                  (if C_ch.decoder (fun n₀ ↦ yN (eN (l, n₀))) ≠
                      emb (fun j ↦ α₀ (fun k₀ ↦ uK (eK (j, k₀)),
                        fun k₀ ↦ sK (eK (j, k₀)))) l
                    then 2 * dmax else 0) :=
                Finset.single_le_sum
                  (f := fun l : Fin b ↦
                    if C_ch.decoder (fun n₀ ↦ yN (eN (l, n₀))) ≠
                        emb (fun j ↦ α₀ (fun k₀ ↦ uK (eK (j, k₀)),
                          fun k₀ ↦ sK (eK (j, k₀)))) l
                      then 2 * dmax else 0)
                  (fun l _ ↦ by split_ifs <;> linarith) (Finset.mem_univ l₀)
        have hK_pos : (0 : ℝ) < K := by exact_mod_cast hK1
        have hblk_le : (∑ i : Fin K, d (uK i) (vK i)) / (K : ℝ) ≤ dmax := by
          rw [div_le_iff₀ hK_pos]
          calc ∑ i : Fin K, d (uK i) (vK i)
              ≤ ∑ _i : Fin K, dmax :=
                Finset.sum_le_sum fun i _ ↦ (le_abs_self _).trans (hd_bound _ _)
            _ = dmax * (K : ℝ) := by simp [mul_comm]
        have hsrc_ge : -dmax ≤ srcBlockDist uK sK := by
          linarith [neg_abs_le (srcBlockDist uK sK), hsrc_bound uK sK]
        linarith
    rw [siJsccAvgDistortion_def]
    have hsplit_exp :
        (∑ z, ((siJsccJointLaw pUS Wch code) z).toReal *
          ((∑ i : Fin K, d (z.1 i) (z.2.2.2.2 i)) / (K : ℝ))) ≤
        (∑ z, ((siJsccJointLaw pUS Wch code) z).toReal * srcBlockDist z.1 z.2.1) +
          ∑ l : Fin b, ∑ z, ((siJsccJointLaw pUS Wch code) z).toReal *
            (if C_ch.decoder (fun n₀ ↦ z.2.2.2.1 (eN (l, n₀))) ≠
                emb (fun j ↦ α₀ (fun k₀ ↦ z.1 (eK (j, k₀)), fun k₀ ↦ z.2.1 (eK (j, k₀)))) l
              then 2 * dmax else 0) := by
      have h1 :
          (∑ z, ((siJsccJointLaw pUS Wch code) z).toReal *
            ((∑ i : Fin K, d (z.1 i) (z.2.2.2.2 i)) / (K : ℝ))) ≤
          ∑ z, ((siJsccJointLaw pUS Wch code) z).toReal *
            (srcBlockDist z.1 z.2.1 +
              ∑ l : Fin b,
                (if C_ch.decoder (fun n₀ ↦ z.2.2.2.1 (eN (l, n₀))) ≠
                    emb (fun j ↦ α₀ (fun k₀ ↦ z.1 (eK (j, k₀)), fun k₀ ↦ z.2.1 (eK (j, k₀)))) l
                  then 2 * dmax else 0)) := by
        refine Finset.sum_le_sum fun z _ ↦ ?_
        by_cases hz : siJsccJointLaw pUS Wch code z = 0
        · simp [hz]
        · exact mul_le_mul_of_nonneg_left (hptwise z hz) ENNReal.toReal_nonneg
      refine h1.trans_eq ?_
      simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      rw [Finset.sum_comm]
    have hsrc_exp_le :
        (∑ z, ((siJsccJointLaw pUS Wch code) z).toReal * srcBlockDist z.1 z.2.1) ≤ D + ε / 2 := by
      have hcomp := sum_toReal_mul_comp (siJsccJointLaw pUS Wch code)
        (fun z : (Fin K → U) × (Fin K → S) × (Fin N → X) × (Fin N → Y) × (Fin K → V) ↦
          fun i : Fin K ↦ (z.1 i, z.2.1 i))
        (fun us : Fin K → U × S ↦
          (∑ j : Fin a, (∑ k₀ : Fin K₀,
            d (us (eK (j, k₀))).1
              (β₀ (α₀ (fun k₀' ↦ (us (eK (j, k₀'))).1, fun k₀' ↦ (us (eK (j, k₀'))).2),
                fun k₀' ↦ (us (eK (j, k₀'))).2) k₀)) / (K₀ : ℝ)) / (a : ℝ))
      rw [siJsccJointLaw_map_source] at hcomp
      change (∑ z, ((siJsccJointLaw pUS Wch code) z).toReal * srcBlockDist z.1 z.2.1) = _ at hcomp
      rw [hcomp]
      have hfactor : ∀ us : Fin K → U × S,
          (PMF.pi (fun _ : Fin K ↦ pUS) us).toReal *
            ((∑ j : Fin a, (∑ k₀ : Fin K₀,
              d (us (eK (j, k₀))).1
                (β₀ (α₀ (fun k₀' ↦ (us (eK (j, k₀'))).1, fun k₀' ↦ (us (eK (j, k₀'))).2),
                  fun k₀' ↦ (us (eK (j, k₀'))).2) k₀)) / (K₀ : ℝ)) / (a : ℝ)) =
          (∑ j : Fin a, (PMF.pi (fun _ : Fin K ↦ pUS) us).toReal *
            ((∑ k₀ : Fin K₀,
              d (us (eK (j, k₀))).1
                (β₀ (α₀ (fun k₀' ↦ (us (eK (j, k₀'))).1, fun k₀' ↦ (us (eK (j, k₀'))).2),
                  fun k₀' ↦ (us (eK (j, k₀'))).2) k₀)) / (K₀ : ℝ))) / (a : ℝ) := fun us ↦ by
        rw [mul_div_assoc', Finset.mul_sum]
      simp_rw [hfactor]
      rw [← Finset.sum_div, Finset.sum_comm, div_le_iff₀ ha_pos]
      have hblk_j : ∀ j : Fin a,
          (∑ us : Fin K → U × S, (PMF.pi (fun _ : Fin K ↦ pUS) us).toReal *
            ((∑ k₀ : Fin K₀,
              d (us (eK (j, k₀))).1
                (β₀ (α₀ (fun k₀' ↦ (us (eK (j, k₀'))).1, fun k₀' ↦ (us (eK (j, k₀'))).2),
                  fun k₀' ↦ (us (eK (j, k₀'))).2) k₀)) / (K₀ : ℝ))) ≤
          D + δ_src := fun j ↦ by
        have hblk_eq := jscc_block_source_marginal pUS eK j
        have hcomp2 := sum_toReal_mul_comp (PMF.pi (fun _ : Fin K ↦ pUS))
          (fun us : Fin K → U × S ↦ fun k₀ ↦ us (eK (j, k₀)))
          (fun us₀ : Fin K₀ → U × S ↦
            (∑ k₀ : Fin K₀, d (us₀ k₀).1
              (β₀ (α₀ (fun k₀' ↦ (us₀ k₀').1, fun k₀' ↦ (us₀ k₀').2),
                fun k₀' ↦ (us₀ k₀').2) k₀)) / (K₀ : ℝ))
        rw [hblk_eq] at hcomp2
        exact hcomp2.trans_le hdist_src
      calc ∑ j : Fin a,
            ∑ us : Fin K → U × S, (PMF.pi (fun _ : Fin K ↦ pUS) us).toReal *
              ((∑ k₀ : Fin K₀,
                d (us (eK (j, k₀))).1
                  (β₀ (α₀ (fun k₀' ↦ (us (eK (j, k₀'))).1, fun k₀' ↦ (us (eK (j, k₀'))).2),
                    fun k₀' ↦ (us (eK (j, k₀'))).2) k₀)) / (K₀ : ℝ))
          ≤ ∑ _j : Fin a, (D + δ_src) := Finset.sum_le_sum fun j _ ↦ hblk_j j
        _ = (D + δ_src) * (a : ℝ) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
        _ ≤ (D + ε / 2) * (a : ℝ) :=
            mul_le_mul_of_nonneg_right (add_le_add_right (min_le_left _ _) D) ha_pos.le
    have hch_exp_le :
        (∑ l : Fin b, ∑ z, ((siJsccJointLaw pUS Wch code) z).toReal *
          (if C_ch.decoder (fun n₀ ↦ z.2.2.2.1 (eN (l, n₀))) ≠
              emb (fun j ↦ α₀ (fun k₀ ↦ z.1 (eK (j, k₀)), fun k₀ ↦ z.2.1 (eK (j, k₀)))) l
            then 2 * dmax else 0)) ≤ ε / 2 := by
      have hblock_l : ∀ l : Fin b,
          (∑ z, ((siJsccJointLaw pUS Wch code) z).toReal *
            (if C_ch.decoder (fun n₀ ↦ z.2.2.2.1 (eN (l, n₀))) ≠
                emb (fun j ↦ α₀ (fun k₀ ↦ z.1 (eK (j, k₀)), fun k₀ ↦ z.2.1 (eK (j, k₀)))) l
              then 2 * dmax else 0)) ≤ η * (2 * dmax) := fun l ↦ by
        rw [siJsccJointLaw_def]
        simp_rw [PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum fun _ _ ↦ ENNReal.mul_ne_top
          (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _), ENNReal.toReal_mul, Finset.sum_mul]
        rw [Finset.sum_comm]
        have hrw : ∀ (us : Fin K → U × S),
            (∑ z, (PMF.pi (fun _ : Fin K ↦ pUS) us).toReal *
              ((PMF.pi fun j : Fin N ↦
                  Wch (code.enc (fun i ↦ (us i).1, fun i ↦ (us i).2) j)).map
                (fun yN ↦ (fun i ↦ (us i).1, fun i ↦ (us i).2,
                  code.enc (fun i ↦ (us i).1, fun i ↦ (us i).2), yN,
                  code.dec (yN, fun i ↦ (us i).2))) z).toReal *
              (if C_ch.decoder (fun n₀ ↦ z.2.2.2.1 (eN (l, n₀))) ≠
                  emb (fun j ↦ α₀ (fun k₀ ↦ z.1 (eK (j, k₀)), fun k₀ ↦ z.2.1 (eK (j, k₀)))) l
                then 2 * dmax else 0)) =
            (PMF.pi (fun _ : Fin K ↦ pUS) us).toReal *
              (∑ z, ((PMF.pi fun j : Fin N ↦
                  Wch (code.enc (fun i ↦ (us i).1, fun i ↦ (us i).2) j)).map
                (fun yN ↦ (fun i ↦ (us i).1, fun i ↦ (us i).2,
                  code.enc (fun i ↦ (us i).1, fun i ↦ (us i).2), yN,
                  code.dec (yN, fun i ↦ (us i).2))) z).toReal *
              (if C_ch.decoder (fun n₀ ↦ z.2.2.2.1 (eN (l, n₀))) ≠
                  emb (fun j ↦ α₀ (fun k₀ ↦ z.1 (eK (j, k₀)), fun k₀ ↦ z.2.1 (eK (j, k₀)))) l
                then 2 * dmax else 0)) := fun us ↦ by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun z _ ↦ by ring
        simp_rw [hrw]
        calc ∑ us : Fin K → U × S, (PMF.pi (fun _ : Fin K ↦ pUS) us).toReal * _
            ≤ ∑ us : Fin K → U × S,
                (PMF.pi (fun _ : Fin K ↦ pUS) us).toReal * (η * (2 * dmax)) := by
              refine Finset.sum_le_sum fun us _ ↦ mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
              let uK : Fin K → U := fun i ↦ (us i).1
              let sK : Fin K → S := fun i ↦ (us i).2
              let mA : Fin a → Fin M₀ := fun j ↦
                α₀ (fun k₀ ↦ uK (eK (j, k₀)), fun k₀ ↦ sK (eK (j, k₀)))
              have hmap_y := sum_toReal_mul_comp
                (PMF.pi fun j : Fin N ↦ Wch (code.enc (uK, sK) j))
                (fun yN : Fin N → Y ↦ (uK, sK, code.enc (uK, sK), yN, code.dec (yN, sK)))
                (fun z ↦ if C_ch.decoder (fun n₀ ↦ z.2.2.2.1 (eN (l, n₀))) ≠
                    emb (fun j ↦ α₀ (fun k₀ ↦ z.1 (eK (j, k₀)), fun k₀ ↦ z.2.1 (eK (j, k₀)))) l
                  then 2 * dmax else 0)
              have hmap_blk := sum_toReal_mul_comp
                (PMF.pi fun j : Fin N ↦ Wch (code.enc (uK, sK) j))
                (fun yN : Fin N → Y ↦ fun n₀ : Fin N₀ ↦ yN (eN (l, n₀)))
                (fun y₀ : Fin N₀ → Y ↦ if C_ch.decoder y₀ ≠ emb mA l then 2 * dmax else 0)
              have hblk_law := jscc_block_channel_marginal Wch eN (code.enc (uK, sK)) l
                (C_ch.encoder (emb mA l)) (fun n₀ ↦ by
                  dsimp [code, mA]
                  rw [eN.symm_apply_apply])
              rw [hblk_law] at hmap_blk
              have hgoal_eq :
                  (∑ z, ((PMF.map (fun yN ↦ (uK, sK, code.enc (uK, sK), yN, code.dec (yN, sK)))
                      (PMF.pi fun j ↦ Wch (code.enc (uK, sK) j))) z).toReal *
                    (if C_ch.decoder (fun n₀ ↦ z.2.2.2.1 (eN (l, n₀))) ≠
                        emb (fun j ↦ α₀ (fun k₀ ↦ z.1 (eK (j, k₀)),
                          fun k₀ ↦ z.2.1 (eK (j, k₀)))) l
                      then 2 * dmax else 0)) =
                  ∑ y₀ : Fin N₀ → Y, (dmcExtend N₀ Wch (C_ch.encoder (emb mA l)) y₀).toReal *
                    (if C_ch.decoder y₀ ≠ emb mA l then 2 * dmax else 0) :=
                hmap_y.symm.trans hmap_blk
              change _ = _ at hgoal_eq
              rw [hgoal_eq]
              have herr_sum :
                  (∑ y₀ : Fin N₀ → Y, (dmcExtend N₀ Wch (C_ch.encoder (emb mA l)) y₀).toReal *
                    (if C_ch.decoder y₀ ≠ emb mA l then 2 * dmax else 0)) =
                  codeWordError Wch C_ch (emb mA l) * (2 * dmax) := by
                rw [codeWordError_def, Finset.sum_mul]
                refine Finset.sum_congr rfl fun y₀ _ ↦ ?_
                split_ifs <;> ring
              rw [herr_sum]
              exact mul_le_mul_of_nonneg_right
                ((codeWordError_le_maxBlockError Wch C_ch (emb mA l)).trans hN₀_err.le)
                (by positivity)
          _ = η * (2 * dmax) := by
              rw [← Finset.sum_mul, (PMF.pi (fun _ : Fin K ↦ pUS)).sum_toReal_eq_one, one_mul]
      calc ∑ l : Fin b, _
          ≤ ∑ _l : Fin b, η * (2 * dmax) := Finset.sum_le_sum fun l _ ↦ hblock_l l
        _ = (b : ℝ) * (η * (2 * dmax)) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ ≤ ε / 2 := by
            have hη_le : η ≤ (ε / 2) / ((b : ℝ) * (2 * dmax)) := min_le_right _ _
            have h1 := (le_div_iff₀ (by positivity : (0 : ℝ) < (b : ℝ) * (2 * dmax))).mp hη_le
            linarith
    linarith

/-- **Joint source-channel separation direct part**: strict inequality
`ρ * siRateDistortion pUS d D < infoCapacity Wch` (or zero rate-distortion with nonnegative
capacity) implies `IsAchievableSideInfoJSCCRatio pUS Wch d D ρ`. -/
theorem isAchievableSideInfoJSCCRatio_achievable [Nonempty X] (pUS : PMF (U × S))
    (Wch : DiscreteChannel X Y) (d : U → V → ℝ) {D ρ : ℝ}
    (hfeas : (siRdFeasibleChannels pUS d D).Nonempty) (hρ : 0 ≤ ρ)
    (hstrict : ρ * siRateDistortion pUS d D < infoCapacity Wch ∨
      (siRateDistortion pUS d D = 0 ∧ 0 ≤ infoCapacity Wch)) :
    IsAchievableSideInfoJSCCRatio pUS Wch d D ρ := fun _ hε ↦
  exists_siJsccCode_achievable pUS Wch d hfeas hρ hstrict hε

/-- **Joint source-channel separation theorem with two-sided side information**: for
`0 ≤ ρ` with `ρ * siRateDistortion pUS d D ≠ infoCapacity Wch`, `ρ` is operationally achievable
at distortion level `D` if and only if `ρ * siRateDistortion pUS d D ≤ infoCapacity Wch`. -/
theorem isAchievableSideInfoJSCCRatio_iff [Nonempty X] (pUS : PMF (U × S))
    (Wch : DiscreteChannel X Y) (d : U → V → ℝ) {D ρ : ℝ}
    (hfeas : (siRdFeasibleChannels pUS d D).Nonempty) (hρ : 0 ≤ ρ)
    (hinterior : ρ * siRateDistortion pUS d D ≠ infoCapacity Wch) :
    IsAchievableSideInfoJSCCRatio pUS Wch d D ρ ↔
      ρ * siRateDistortion pUS d D ≤ infoCapacity Wch := by
  refine ⟨isAchievableSideInfoJSCCRatio_converse pUS Wch d hρ, fun hle ↦ ?_⟩
  exact isAchievableSideInfoJSCCRatio_achievable pUS Wch d hfeas hρ
    (Or.inl (lt_of_le_of_ne hle hinterior))

end CoveringAndSeparation

end InformationTheory

end
