module

public import PaperLib.Combinatorics.Additive.EntropicRuzsa

import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Topology.Compactness.Compact
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Entropic Polynomial Freiman–Ruzsa Theorem over Elementary Abelian 2-Groups

Complete proof of the entropic Balog–Szemerédi–Gowers theorem and the entropic Polynomial
Freiman–Ruzsa (PFR) theorem over finite elementary abelian 2-groups (Marton's conjecture in
characteristic 2), following Gowers–Green–Manners–Tao (*On a conjecture of Marton*, Ann. of Math.
201(2) (2025), 515–549) and Tao (*Sumset and inverse sumset theory for Shannon entropy*, Combin.
Probab. Comput. 19 (2010), 603–639).

## Main declarations

* Entropic Balog–Szemerédi–Gowers: `Additive.sameCondRuzsaDist_add_le`,
  `Additive.sameCondRuzsaDist_le_of_add_eq_zero`.
* Variational functional & minimizer: `Additive.tauFunctional`,
  `Additive.exists_tauFunctional_minimizer`, `Additive.tau_min_le`,
  `Additive.tau_min_le_condRuzsaDist`, `Additive.tau_min_le_sameCondRuzsaDist`.
* 4-copy estimates and endgame: `Additive.entropic_pfr_first_estimate`,
  `Additive.entropic_pfr_second_estimate`, `Additive.entropic_pfr_six_perm_fiber`,
  `Additive.ruzsaDist_eq_zero_of_tau_minimizer`.
* Entropic PFR theorems: `Additive.entropic_pfr_two_torsion`,
  `Additive.entropic_pfr_two_torsion_left`, `Additive.entropic_pfr_zmod_two_module`,
  `Additive.entropic_pfr_zmod_two`.

## References

* Emmanuel Abbe, Colin Sandon, Vladyslav Shashkov, Maryna Viazovska, *Polynomial Freiman-Ruzsa,
  Reed-Muller codes and Shannon capacity*, arXiv:2411.13493 (2026) (source licensed under CC BY
  4.0).
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal
open InformationTheory

namespace Additive

/-! ### 0. Internal PMF and two-torsion helpers -/

section Helpers

variable {α β γ δ G : Type*}

private lemma pmf_map_congr_support' (p : PMF α) {f g : α → β}
    (h : ∀ x ∈ p.support, f x = g x) : p.map f = p.map g := by
  ext y; rw [PMF.map_apply, PMF.map_apply]
  refine tsum_congr fun x ↦ ?_
  by_cases hx : p x = 0 <;> [simp [hx]; rw [h x ((p.mem_support_iff x).2 hx)]]

private lemma pmf_map_apply_eq_of_equiv' (p : PMF α) (e : α ≃ β) (y : β) :
    p.map e y = p (e.symm y) := by
  rw [PMF.map_apply, tsum_eq_single (e.symm y)
    (fun x hx ↦ by have hne : y ≠ e x := fun h ↦ hx (by simp [h]); simp [hne])]; simp

private lemma pmf_prod_map_fst' (p : PMF α) (q : PMF β) : (p.prod q).map Prod.fst = p := by
  classical
  ext a; rw [PMF.map_apply, _root_.tsum_prod', tsum_eq_single a
    (fun _ ha' ↦ tsum_eq_zero_iff.mpr fun _ ↦ by simp [Ne.symm ha'])]
  simp [PMF.prod_apply, ENNReal.tsum_mul_left, q.tsum_coe]

private lemma pmf_prod_map_snd' (p : PMF α) (q : PMF β) : (p.prod q).map Prod.snd = q := by
  classical
  ext b; rw [PMF.map_apply, _root_.tsum_prod']
  have h1 : ∀ a : α, ∑' b' : β, (if b = b' then p.prod q (a, b') else 0) = p a * q b := fun a ↦ by
    rw [tsum_eq_single b (fun _ hb' ↦ by simp [Ne.symm hb'])]; simp [PMF.prod_apply]
  simp_rw [h1, ENNReal.tsum_mul_right, p.tsum_coe, one_mul]

private lemma pmf_prod_map_prodMap' (p : PMF α) (q : PMF β) (f : α → γ) (g : β → δ) :
    (p.prod q).map (Prod.map f g) = (p.map f).prod (q.map g) := by
  classical
  ext ⟨c, d⟩
  rw [PMF.prod_apply, PMF.map_apply, PMF.map_apply, PMF.map_apply, _root_.tsum_prod',
    ← ENNReal.tsum_mul_right]
  refine tsum_congr fun a ↦ ?_
  by_cases hfa : c = f a
  · subst hfa
    rw [ite_eq_left_iff.2 (fun h ↦ False.elim (h rfl)), ← ENNReal.tsum_mul_left]
    exact tsum_congr fun b ↦ by by_cases hgb : d = g b <;> simp [hgb, PMF.prod_apply]
  · rw [ite_eq_right_iff.2 (fun h ↦ False.elim (hfa h)), zero_mul]
    exact tsum_eq_zero_iff.mpr fun b ↦ by
      have hne : (c, d) ≠ (f a, g b) := fun h ↦ hfa (Prod.mk.inj h).1; simp [hne]

private lemma fiberCond_map_eq_map_fiberCond' (p : PMF α) (f : α → β) (g : β → γ) (c : γ)
    (hc : p.map (g ∘ f) c ≠ 0) :
    (p.map f).fiberCond g c (by rwa [PMF.map_comp]) = (p.fiberCond (g ∘ f) c hc).map f := by
  classical
  ext b; rw [PMF.fiberCond_apply, PMF.map_comp]
  by_cases hgb : g b = c
  · simp only [Set.mem_preimage, Set.mem_singleton_iff, hgb, Set.indicator_of_mem, PMF.map_apply]
    rw [← ENNReal.tsum_mul_right]
    refine tsum_congr fun a ↦ ?_
    by_cases hfa : b = f a
    · subst hfa; simp [PMF.fiberCond_apply, hgb]
    · simp [hfa]
  · simp only [Set.mem_preimage, Set.mem_singleton_iff, hgb, not_false_eq_true,
      Set.indicator_of_notMem, zero_mul, PMF.map_apply]
    symm; refine tsum_eq_zero_iff.mpr fun a ↦ ?_
    by_cases hfa : b = f a
    · subst hfa; simp [PMF.fiberCond_apply, hgb]
    · simp [hfa]

private lemma neg_eq_self_of_two_torsion [AddCommGroup G] (h2 : ∀ x : G, x + x = 0) (x : G) :
    -x = x := neg_eq_of_add_eq_zero_left (h2 x)

private lemma sub_eq_add_of_two_torsion [AddCommGroup G] (h2 : ∀ x : G, x + x = 0) (x y : G) :
    x - y = x + y := by rw [sub_eq_add_neg, neg_eq_self_of_two_torsion h2]

end Helpers

/-! ### 1. Entropic Balog–Szemerédi–Gowers theorem -/

section EntropicBSG

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- **Entropic Balog–Szemerédi–Gowers theorem** (additive form): for any joint PMF `ρ` of `(A, B)`
on a finite commutative group `G` and $S = A + B$,
$$d(A \mid S ; B \mid S) \le 3\, I_2(A : B) + 2\, H_2(A + B) - H_2(A) - H_2(B).$$ -/
theorem sameCondRuzsaDist_add_le (ρ : PMF (G × G)) :
    sameCondRuzsaDist (ρ.map fun p ↦ ((p.1, p.2), p.1 + p.2)) ≤
      3 * pmfMutualInfo ρ + 2 * pmfEntropyBase 2 (ρ.map fun p ↦ p.1 + p.2) -
        pmfEntropyBase 2 (ρ.map Prod.fst) - pmfEntropyBase 2 (ρ.map Prod.snd) := by
  classical
  let sumFn : G × G → G := fun p ↦ p.1 + p.2
  let pS : PMF G := ρ.map sumFn
  let fib : G → PMF ((G × G) × (G × G)) := fun s ↦
    if hs : pS s = 0 then PMF.pure ((0, 0), (0, 0))
    else (ρ.fiberCond sumFn s hs).prod (ρ.fiberCond sumFn s hs)
  let Q : PMF ((G × G) × (G × G)) := pS.bind fib
  let gS : (G × G) × (G × G) → G := fun q ↦ q.1.1 + q.1.2
  have hQ_apply : ∀ q : (G × G) × (G × G), Q q = pS (gS q) * fib (gS q) q := fun q ↦ by
    rw [PMF.bind_apply, tsum_eq_single (gS q)]
    intro s hsne
    by_cases hs : pS s = 0
    · simp [hs]
    · have h0 : ρ.fiberCond sumFn s hs q.1 = 0 := by
        rw [PMF.fiberCond_apply]; simp [sumFn, gS, Ne.symm hsne]
      simp [fib, hs, PMF.prod_apply, h0]
  have hQ_map_gS : Q.map gS = pS := by
    ext s; rw [PMF.map_apply]
    have hsum : ∀ q : (G × G) × (G × G),
        (if s = gS q then Q q else 0) = pS s * (if s = gS q then fib s q else 0) := fun q ↦ by
      by_cases hsq : s = gS q
      · subst hsq; simp [hQ_apply]
      · simp [hsq]
    simp_rw [hsum, ENNReal.tsum_mul_left]
    by_cases hs : pS s = 0
    · simp [hs]
    · have h1 : (∑' q : (G × G) × (G × G), if s = gS q then fib s q else 0) = 1 := by
        rw [← (fib s).tsum_coe]; refine tsum_congr fun q ↦ ?_
        by_cases hsq : s = gS q
        · simp [hsq]
        · have h0 : ρ.fiberCond sumFn s hs q.1 = 0 := by
            rw [PMF.fiberCond_apply]; simp [sumFn, gS, Ne.symm hsq]
          simp [hsq, fib, hs, PMF.prod_apply, h0]
      rw [h1, mul_one]
  have hQ_fiber : ∀ (s : G) (hs : pS s ≠ 0),
      Q.fiberCond gS s (by rw [hQ_map_gS]; exact hs) =
        (ρ.fiberCond sumFn s hs).prod (ρ.fiberCond sumFn s hs) := fun s hs ↦ by
    ext q; rw [PMF.fiberCond_apply, hQ_map_gS]
    by_cases hsq : gS q = s
    · simp only [Set.mem_preimage, Set.mem_singleton_iff, hsq, Set.indicator_of_mem]
      rw [hQ_apply, hsq, mul_comm (pS s), mul_assoc, ENNReal.mul_inv_cancel hs (pS.apply_ne_top s),
        mul_one]; simp [fib, hs]
    · simp only [Set.mem_preimage, Set.mem_singleton_iff, hsq, not_false_eq_true,
        Set.indicator_of_notMem, zero_mul]
      have h0 : ρ.fiberCond sumFn s hs q.1 = 0 := by
        rw [PMF.fiberCond_apply]; simp [sumFn, gS, hsq]
      simp [PMF.prod_apply, h0]
  have hQ_supp : ∀ q ∈ Q.support, q.1.1 + q.1.2 = q.2.1 + q.2.2 := fun q hq ↦ by
    have hqne : Q q ≠ 0 := (Q.mem_support_iff q).1 hq
    rw [hQ_apply] at hqne
    have hs : pS (gS q) ≠ 0 := left_ne_zero_of_mul hqne
    have hfib_ne : fib (gS q) q ≠ 0 := right_ne_zero_of_mul hqne
    simp only [fib, dite_eq_right hs, PMF.prod_apply] at hfib_ne
    have hmem2 : q.2 ∈ (ρ.fiberCond sumFn (gS q) hs).support :=
      (PMF.mem_support_iff _ _).2 (right_ne_zero_of_mul hfib_ne)
    rw [PMF.support_fiberCond] at hmem2
    exact hmem2.1.symm
  have hQ_fst : Q.map Prod.fst = ρ := by
    ext p; rw [PMF.map_apply, _root_.tsum_prod', tsum_eq_single p
      (fun _ hp' ↦ tsum_eq_zero_iff.mpr fun _ ↦ by simp [Ne.symm hp'])]
    have hval : ∀ q₂ : G × G, Q (p, q₂) =
        if hs : pS (sumFn p) = 0 then 0
        else pS (sumFn p) * (ρ.fiberCond sumFn (sumFn p) hs p *
          ρ.fiberCond sumFn (sumFn p) hs q₂) := fun q₂ ↦ by
      rw [hQ_apply]; change pS (sumFn p) * fib (sumFn p) (p, q₂) = _
      by_cases hs : pS (sumFn p) = 0
      · simp [hs]
      · simp [fib, hs, PMF.prod_apply]
    refine (tsum_congr (g := fun q₂ ↦ if hs : pS (sumFn p) = 0 then 0 else
      pS (sumFn p) * (ρ.fiberCond sumFn (sumFn p) hs p *
        ρ.fiberCond sumFn (sumFn p) hs q₂)) fun q₂ ↦ ?_).trans ?_
    · split_ifs with h₁ h₂
      · rw [hval q₂, dite_eq_left h₂]
      · rw [hval q₂, dite_eq_right h₂]
      · exact absurd rfl h₁
      · exact absurd rfl h₁
    by_cases hs : pS (sumFn p) = 0
    · simp only [dite_eq_left hs, tsum_zero]
      have hle : ρ p ≤ ∑' r : G × G, if sumFn p = sumFn r then ρ r else 0 := by
        simpa using le_tsum (f := fun r : G × G ↦ if sumFn p = sumFn r then ρ r else 0) p
      exact (le_antisymm (hle.trans_eq ((PMF.map_apply sumFn ρ (sumFn p)).symm.trans hs))
        zero_le).symm
    · simp_rw [dite_eq_right hs, ← mul_assoc]
      rw [ENNReal.tsum_mul_left, (ρ.fiberCond sumFn (sumFn p) hs).tsum_coe, mul_one,
        PMF.fiberCond_apply, Set.indicator_of_mem (Set.mem_preimage.2 rfl)]
      change pS (sumFn p) * (ρ p * (pS (sumFn p))⁻¹) = ρ p
      rw [mul_left_comm, ENNReal.mul_inv_cancel hs (pS.apply_ne_top _), mul_one]
  have hQ_snd : Q.map Prod.snd = ρ := by
    have hswap : Q.map Prod.swap = Q := by
      ext ⟨q₁, q₂⟩
      rw [show (Prod.swap : ((G × G) × (G × G)) → _) = Equiv.prodComm _ _ from rfl,
        pmf_map_apply_eq_of_equiv' Q (Equiv.prodComm _ _), Equiv.prodComm_symm,
        Equiv.prodComm_apply, Prod.swap_prod_mk, hQ_apply, hQ_apply]
      by_cases heq : gS (q₂, q₁) = gS (q₁, q₂)
      · rw [heq]; by_cases hs : pS (gS (q₁, q₂)) = 0
        · simp [hs]
        · simp [fib, hs, PMF.prod_apply, mul_comm]
      · have hzero : ∀ a b : G × G, gS (a, b) ≠ gS (b, a) →
            pS (gS (a, b)) * fib (gS (a, b)) (a, b) = 0 := fun a b hne ↦ by
          by_cases hs : pS (gS (a, b)) = 0
          · simp [hs]
          · have h0 : ρ.fiberCond sumFn (gS (a, b)) hs b = 0 := by
              rw [PMF.fiberCond_apply]; simp [sumFn, gS, Ne.symm hne]
            simp [fib, hs, PMF.prod_apply, h0]
        rw [hzero q₂ q₁ heq, hzero q₁ q₂ (Ne.symm heq)]
    rw [← hswap, PMF.map_comp]; exact hQ_fst
  have hHQ : pmfEntropyBase 2 Q = 2 * pmfEntropyBase 2 ρ - pmfEntropyBase 2 pS := by
    have hsum : (∑ s : G, if hs : pS s ≠ 0 then
          (pS s).toReal * pmfEntropyBase 2 (Q.fiberCond gS s (by rw [hQ_map_gS]; exact hs))
        else 0) = 2 * (pmfEntropyBase 2 ρ - pmfEntropyBase 2 pS) := by
      rw [pmfEntropyBase_two_grouping ρ sumFn, add_sub_cancel_left, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      by_cases hs : pS s = 0
      · have hs' : ρ.map sumFn s = 0 := hs
        simp [hs, hs']
      · rw [dite_eq_left hs, dite_eq_left hs, hQ_fiber s hs, pmfEntropyBase_two_prod]; ring
    have hgrp : (∑ s : G, if hs : Q.map gS s ≠ 0 then
          (Q.map gS s).toReal * pmfEntropyBase 2 (Q.fiberCond gS s hs) else 0) =
        ∑ s : G, if hs : pS s ≠ 0 then
          (pS s).toReal * pmfEntropyBase 2 (Q.fiberCond gS s (by rw [hQ_map_gS]; exact hs))
        else 0 := Finset.sum_congr rfl fun s _ ↦ by
      by_cases hs : pS s = 0
      · have hs' : Q.map gS s = 0 := by rw [hQ_map_gS, hs]
        simp [hs', hs]
      · have hs' : Q.map gS s ≠ 0 := by rw [hQ_map_gS]; exact hs
        rw [dite_eq_left hs', dite_eq_left hs]
        congr 1; exact congrArg ENNReal.toReal (congrFun (congrArg DFunLike.coe hQ_map_gS) s)
    rw [pmfEntropyBase_two_grouping Q gS, hgrp,
      show pmfEntropyBase 2 (Q.map gS) = pmfEntropyBase 2 pS by rw [hQ_map_gS], hsum]; ring
  have hsub := pmfEntropyBase_two_submodular_of_eq Q
    (fun q ↦ (q.1.1, q.2.2)) (fun q ↦ (q.2.1, q.1.2))
    (fun p ↦ p.1 - p.2) (fun p ↦ p.1 - p.2) (fun q hq ↦ by
      have h := hQ_supp q hq
      have h1 := congrArg (· - q.1.2 - q.2.2) h
      abel_nf at h1 ⊢; exact h1)
  have hjoint : pmfEntropyBase 2 (Q.map fun q ↦ ((q.1.1, q.2.2), (q.2.1, q.1.2))) =
      pmfEntropyBase 2 Q :=
    pmfEntropyBase_two_map_of_injective Q fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ⟨⟨_, _⟩, ⟨_, _⟩⟩ h ↦ by
      obtain ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩ := by simpa [Prod.ext_iff] using h
      rfl
  have hle1 : pmfEntropyBase 2 (Q.map fun q ↦ (q.1.1, q.2.2)) ≤
      pmfEntropyBase 2 (ρ.map Prod.fst) + pmfEntropyBase 2 (ρ.map Prod.snd) := by
    have hmi := pmfMutualInfo_nonneg (Q.map fun q ↦ (q.1.1, q.2.2))
    rw [pmfMutualInfo_def, PMF.map_comp, PMF.map_comp] at hmi
    have hf1 : Q.map (Prod.fst ∘ fun q : (G × G) × (G × G) ↦ (q.1.1, q.2.2)) = ρ.map Prod.fst := by
      rw [← hQ_fst, PMF.map_comp]; rfl
    have hf2 : Q.map (Prod.snd ∘ fun q : (G × G) × (G × G) ↦ (q.1.1, q.2.2)) = ρ.map Prod.snd := by
      rw [← hQ_snd, PMF.map_comp]; rfl
    rw [hf1, hf2] at hmi; linarith
  have hle2 : pmfEntropyBase 2 (Q.map fun q ↦ (q.2.1, q.1.2)) ≤
      pmfEntropyBase 2 (ρ.map Prod.fst) + pmfEntropyBase 2 (ρ.map Prod.snd) := by
    have hmi := pmfMutualInfo_nonneg (Q.map fun q ↦ (q.2.1, q.1.2))
    rw [pmfMutualInfo_def, PMF.map_comp, PMF.map_comp] at hmi
    have hf1 : Q.map (Prod.fst ∘ fun q : (G × G) × (G × G) ↦ (q.2.1, q.1.2)) = ρ.map Prod.fst := by
      rw [← hQ_snd, PMF.map_comp]; rfl
    have hf2 : Q.map (Prod.snd ∘ fun q : (G × G) × (G × G) ↦ (q.2.1, q.1.2)) = ρ.map Prod.snd := by
      rw [← hQ_fst, PMF.map_comp]; rfl
    rw [hf1, hf2] at hmi; linarith
  have hdiff_le : pmfEntropyBase 2 (Q.map fun q ↦ q.1.1 - q.2.2) ≤
      2 * pmfEntropyBase 2 (ρ.map Prod.fst) + 2 * pmfEntropyBase 2 (ρ.map Prod.snd) -
        2 * pmfEntropyBase 2 ρ + pmfEntropyBase 2 pS := by
    rw [hjoint, hHQ] at hsub; change _ + pmfEntropyBase 2 (Q.map fun q ↦ q.1.1 - q.2.2) ≤ _ at hsub
    linarith
  have hsame : sameCondRuzsaDist (ρ.map fun p ↦ ((p.1, p.2), p.1 + p.2)) =
      pmfCondEnt (Q.map fun q ↦ (q.1.1 - q.2.2, gS q)) -
        (pmfEntropyBase 2 ρ - pmfEntropyBase 2 pS) := by
    let ρS : PMF ((G × G) × G) := ρ.map fun p ↦ ((p.1, p.2), sumFn p)
    let τ : PMF (G × G) := Q.map fun q ↦ (q.1.1 - q.2.2, gS q)
    change sameCondRuzsaDist ρS = pmfCondEnt τ - (pmfEntropyBase 2 ρ - pmfEntropyBase 2 pS)
    have hρS_snd : ρS.map Prod.snd = pS := PMF.map_comp ..
    have hτ_snd : τ.map Prod.snd = pS := by rw [PMF.map_comp]; exact hQ_map_gS
    rw [sameCondRuzsaDist_def, pmfCondEnt_eq_sum_fiberCond τ, pmfEntropyBase_two_grouping ρ sumFn,
      add_sub_cancel_left, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    by_cases hs : pS s = 0
    · have hs1 : ρS.map Prod.snd s = 0 := by rw [hρS_snd, hs]
      have hs2 : τ.map Prod.snd s = 0 := by rw [hτ_snd, hs]
      have hs3 : ρ.map sumFn s = 0 := hs
      simp [hs1, hs2, hs3]
    · have hs1 : ρS.map Prod.snd s ≠ 0 := by rw [hρS_snd]; exact hs
      have hs2 : τ.map Prod.snd s ≠ 0 := by rw [hτ_snd]; exact hs
      rw [dite_eq_left hs1, dite_eq_left hs2, dite_eq_left hs, hρS_snd, hτ_snd]
      have hfibρ : (ρS.fiberCond Prod.snd s hs1).map Prod.fst = ρ.fiberCond sumFn s hs := by
        rw [fiberCond_map_eq_map_fiberCond' ρ (fun p ↦ ((p.1, p.2), sumFn p)) Prod.snd s hs,
          PMF.map_comp]; exact PMF.map_id _
      have hfibτ : (τ.fiberCond Prod.snd s hs2).map Prod.fst =
          pmfConvSub ((ρ.fiberCond sumFn s hs).map Prod.fst)
            ((ρ.fiberCond sumFn s hs).map Prod.snd) := by
        rw [fiberCond_map_eq_map_fiberCond' Q (fun q ↦ (q.1.1 - q.2.2, gS q)) Prod.snd s
            (by rw [← PMF.map_comp]; exact hs2)]
        change ((Q.fiberCond gS s (by rw [hQ_map_gS]; exact hs)).map
          (fun q ↦ (q.1.1 - q.2.2, gS q))).map Prod.fst = _
        rw [hQ_fiber s hs, PMF.map_comp, pmfConvSub_eq_map_prod, ← pmf_prod_map_prodMap',
          PMF.map_comp]; rfl
      have hHfst : pmfEntropyBase 2 ((ρ.fiberCond sumFn s hs).map Prod.fst) =
          pmfEntropyBase 2 (ρ.fiberCond sumFn s hs) := by
        rw [pmfEntropyBase_two_map_eq_iff]
        rintro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ ha
        dsimp at ha; rw [PMF.support_fiberCond] at h₁ h₂
        have hb : b₁ = b₂ := by
          have := h₁.1.trans h₂.1.symm; dsimp [sumFn] at this; rw [ha] at this
          exact add_left_cancel this
        exact Prod.ext ha hb
      have hHsnd : pmfEntropyBase 2 ((ρ.fiberCond sumFn s hs).map Prod.snd) =
          pmfEntropyBase 2 (ρ.fiberCond sumFn s hs) := by
        rw [pmfEntropyBase_two_map_eq_iff]
        rintro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ hb
        dsimp at hb; rw [PMF.support_fiberCond] at h₁ h₂
        have ha : a₁ = a₂ := by
          have := h₁.1.trans h₂.1.symm; dsimp [sumFn] at this; rw [hb] at this
          exact add_right_cancel this
        exact Prod.ext ha hb
      rw [hfibρ, hfibτ, ruzsaDist_def, hHfst, hHsnd]; ring
  have hcond_le := pmfCondEnt_le_fst (Q.map fun q ↦ (q.1.1 - q.2.2, gS q))
  rw [PMF.map_comp] at hcond_le
  change pmfCondEnt (Q.map fun q ↦ (q.1.1 - q.2.2, gS q)) ≤
    pmfEntropyBase 2 (Q.map fun q ↦ q.1.1 - q.2.2) at hcond_le
  rw [pmfMutualInfo_def]; linarith

/-- **Entropic Balog–Szemerédi–Gowers theorem** (zero-sum triple form): if `τ` is supported on
$\{(t_1, t_2, t_3) \in G^3 : t_1 + t_2 + t_3 = 0\}$, then
$$d(T_1 \mid T_3 ; T_2 \mid T_3) \le 3\, I_2(T_1 : T_2) + 2\, H_2(T_3) - H_2(T_1) - H_2(T_2).$$ -/
theorem sameCondRuzsaDist_le_of_add_eq_zero (τ : PMF (G × G × G))
    (hsum : ∀ t ∈ τ.support, t.1 + t.2.1 + t.2.2 = 0) :
    sameCondRuzsaDist (τ.map fun t ↦ ((t.1, t.2.1), t.2.2)) ≤
      3 * pmfMutualInfo (τ.map fun t ↦ (t.1, t.2.1)) +
        2 * pmfEntropyBase 2 (τ.map fun t ↦ t.2.2) -
        pmfEntropyBase 2 (τ.map fun t ↦ t.1) -
        pmfEntropyBase 2 (τ.map fun t ↦ t.2.1) := by
  let ρ : PMF (G × G) := τ.map fun t ↦ (t.1, t.2.1)
  have hbsg := sameCondRuzsaDist_add_le ρ
  have heq_triple : τ.map (fun t ↦ ((t.1, t.2.1), t.2.2)) =
      (ρ.map fun p ↦ ((p.1, p.2), p.1 + p.2)).map fun q ↦ (q.1, (Equiv.neg G) q.2) := by
    rw [PMF.map_comp, PMF.map_comp]
    exact pmf_map_congr_support' τ fun t ht ↦
      Prod.ext rfl (eq_neg_of_add_eq_zero_right (hsum t ht))
  have hH3 : pmfEntropyBase 2 (ρ.map fun p ↦ p.1 + p.2) =
      pmfEntropyBase 2 (τ.map fun t ↦ t.2.2) := by
    rw [← pmfEntropyBase_two_map_equiv (τ.map fun t ↦ t.2.2) (Equiv.neg G), PMF.map_comp,
      PMF.map_comp]
    congr 1; exact pmf_map_congr_support' τ fun t ht ↦
      eq_neg_of_add_eq_zero_left (hsum t ht)
  have hH1 : ρ.map Prod.fst = τ.map fun t ↦ t.1 := PMF.map_comp ..
  have hH2 : ρ.map Prod.snd = τ.map fun t ↦ t.2.1 := PMF.map_comp ..
  rw [heq_triple, sameCondRuzsaDist_map_equiv_right _ (Equiv.neg G)]
  rwa [hH3, hH1, hH2] at hbsg

end EntropicBSG

/-! ### 2. Variational τ-functional, compactness, and minimality inequalities -/

section TauMinimizer

variable {G A B Z : Type*} [AddCommGroup G] [Fintype G]

/-- The Gowers–Green–Manners–Tao variational functional
$\tau(\mu_1, \mu_2) = d(\mu_1, \mu_2) + \eta\, d(\mu_1^0, \mu_1) + \eta\, d(\mu_2^0, \mu_2)$. -/
def tauFunctional (μ₁₀ μ₂₀ : PMF G) (η : ℝ) (μ₁ μ₂ : PMF G) : ℝ :=
  ruzsaDist μ₁ μ₂ + η * ruzsaDist μ₁₀ μ₁ + η * ruzsaDist μ₂₀ μ₂

/-- Definitional unfolding of `Additive.tauFunctional`. -/
lemma tauFunctional_def (μ₁₀ μ₂₀ : PMF G) (η : ℝ) (μ₁ μ₂ : PMF G) :
    tauFunctional μ₁₀ μ₂₀ η μ₁ μ₂ =
      ruzsaDist μ₁ μ₂ + η * ruzsaDist μ₁₀ μ₁ + η * ruzsaDist μ₂₀ μ₂ := rfl

private lemma continuous_finset_sum_real {ι X : Type*} [TopologicalSpace X] (s : Finset ι)
    (f : ι → X → ℝ) (hf : ∀ x ∈ s, Continuous (f x)) : Continuous fun a ↦ ∑ x ∈ s, f x a := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun x hx ↦ hf x (Finset.mem_insert_of_mem hx))

/-- Compactness existence theorem: `tauFunctional μ₁₀ μ₂₀ η` attains its global minimum on
`PMF G × PMF G`. -/
theorem exists_tauFunctional_minimizer (μ₁₀ μ₂₀ : PMF G) (η : ℝ) :
    ∃ μ₁ μ₂ : PMF G, ∀ ν₁ ν₂ : PMF G,
      tauFunctional μ₁₀ μ₂₀ η μ₁ μ₂ ≤ tauFunctional μ₁₀ μ₂₀ η ν₁ ν₂ := by
  let S : Set (G → ℝ) :=
    (Set.pi Set.univ fun _ : G ↦ Set.Icc (0 : ℝ) 1) ∩ {p : G → ℝ | ∑ x : G, p x = 1}
  have hS_compact : IsCompact S :=
    (isCompact_univ_pi fun _ ↦ isCompact_Icc).inter_right
      (isClosed_eq (continuous_finset_sum_real Finset.univ (fun x (p : G → ℝ) ↦ p x)
        fun x _ ↦ continuous_apply x) continuous_const)
  let toS : PMF G → (G → ℝ) := fun μ x ↦ (μ x).toReal
  have htoS_mem : ∀ μ : PMF G, toS μ ∈ S := fun μ ↦
    ⟨fun x _ ↦ ⟨ENNReal.toReal_nonneg,
      (Finset.single_le_sum (f := fun y ↦ (μ y).toReal)
        (fun _ _ ↦ ENNReal.toReal_nonneg) (Finset.mem_univ x)).trans_eq μ.sum_toReal_eq_one⟩,
      μ.sum_toReal_eq_one⟩
  have hS_nonempty : S.Nonempty := ⟨toS μ₁₀, htoS_mem μ₁₀⟩
  let entR : (G → ℝ) → ℝ := fun p ↦ (∑ x : G, Real.negMulLog (p x)) / Real.log 2
  let convR : (G → ℝ) × (G → ℝ) → (G → ℝ) := fun r z ↦ ∑ x : G, r.1 x * r.2 (x - z)
  let ruzsaR : (G → ℝ) × (G → ℝ) → ℝ := fun r ↦
    entR (convR r) - (entR r.1 + entR r.2) / 2
  let tauR : (G → ℝ) × (G → ℝ) → ℝ := fun r ↦
    ruzsaR r + η * ruzsaR (toS μ₁₀, r.1) + η * ruzsaR (toS μ₂₀, r.2)
  have hentR_cont : Continuous entR :=
    (continuous_finset_sum_real Finset.univ (fun x (p : G → ℝ) ↦ Real.negMulLog (p x)) fun x _ ↦
      Real.continuous_negMulLog.comp (continuous_apply x)).div_const _
  have hconvR_cont : Continuous convR :=
    continuous_pi fun z ↦
      continuous_finset_sum_real Finset.univ
        (fun x (r : (G → ℝ) × (G → ℝ)) ↦ r.1 x * r.2 (x - z)) fun x _ ↦
        ((continuous_apply x).comp continuous_fst).mul
          ((continuous_apply (x - z)).comp continuous_snd)
  have hruzsaR_cont : Continuous ruzsaR :=
    (hentR_cont.comp hconvR_cont).sub
      (((hentR_cont.comp continuous_fst).add (hentR_cont.comp continuous_snd)).div_const 2)
  have htauR_cont : Continuous tauR :=
    (hruzsaR_cont.add
      (continuous_const.mul (hruzsaR_cont.comp (continuous_const.prodMk continuous_fst)))).add
      (continuous_const.mul (hruzsaR_cont.comp (continuous_const.prodMk continuous_snd)))
  have hentR_eq : ∀ μ : PMF G, entR (toS μ) = pmfEntropyBase 2 μ := fun μ ↦ by
    rw [pmfEntropyBase_two_eq_div_log, pmfShannonEntropyReal_def]
  have hconvR_eq : ∀ μ ν : PMF G, convR (toS μ, toS ν) = toS (pmfConvSub μ ν) := fun μ ν ↦ by
    funext z; simp only [convR, toS, pmfConvSub_apply]
    rw [ENNReal.toReal_sum fun x _ ↦ ENNReal.mul_ne_top (μ.apply_ne_top x) (ν.apply_ne_top _)]
    exact Finset.sum_congr rfl fun x _ ↦ (ENNReal.toReal_mul).symm
  have hruzsaR_eq : ∀ μ ν : PMF G, ruzsaR (toS μ, toS ν) = ruzsaDist μ ν := fun μ ν ↦ by
    simp only [ruzsaR, hconvR_eq, hentR_eq, ruzsaDist_def]
  have htauR_eq : ∀ μ ν : PMF G, tauR (toS μ, toS ν) = tauFunctional μ₁₀ μ₂₀ η μ ν := fun μ ν ↦ by
    simp only [tauR, hruzsaR_eq, tauFunctional_def]
  obtain ⟨⟨p₁, p₂⟩, ⟨hp₁, hp₂⟩, hmin⟩ :=
    (hS_compact.prod hS_compact).exists_isMinOn (hS_nonempty.prod hS_nonempty)
      htauR_cont.continuousOn
  let ofS : ∀ p : G → ℝ, p ∈ S → PMF G := fun p hp ↦
    PMF.ofFintype (fun x ↦ ENNReal.ofReal (p x)) (by
      rw [← ENNReal.ofReal_sum_of_nonneg fun x _ ↦ (hp.1 x (Set.mem_univ x)).1, hp.2,
        ENNReal.ofReal_one])
  have hto_of : ∀ (p : G → ℝ) (hp : p ∈ S), toS (ofS p hp) = p := fun p hp ↦ by
    funext x; exact ENNReal.toReal_ofReal (hp.1 x (Set.mem_univ x)).1
  refine ⟨ofS p₁ hp₁, ofS p₂ hp₂, fun ν₁ ν₂ ↦ ?_⟩
  rw [← htauR_eq, ← htauR_eq, hto_of p₁ hp₁, hto_of p₂ hp₂]
  exact hmin ⟨htoS_mem ν₁, htoS_mem ν₂⟩

/-- Unconditional minimality inequality for a `tauFunctional` minimizer `(μ₁, μ₂)`. -/
theorem tau_min_le {μ₁₀ μ₂₀ μ₁ μ₂ : PMF G} {η : ℝ}
    (hmin : ∀ ν₁ ν₂ : PMF G, tauFunctional μ₁₀ μ₂₀ η μ₁ μ₂ ≤ tauFunctional μ₁₀ μ₂₀ η ν₁ ν₂)
    (ν₁ ν₂ : PMF G) :
    ruzsaDist μ₁ μ₂ ≤ ruzsaDist ν₁ ν₂ +
      η * (ruzsaDist μ₁₀ ν₁ - ruzsaDist μ₁₀ μ₁) +
      η * (ruzsaDist μ₂₀ ν₂ - ruzsaDist μ₂₀ μ₂) := by
  have h := hmin ν₁ ν₂; rw [tauFunctional_def, tauFunctional_def] at h; linarith

/-- Two-sided conditional minimality inequality for a `tauFunctional` minimizer `(μ₁, μ₂)`. -/
theorem tau_min_le_condRuzsaDist [Fintype A] [Fintype B] {μ₁₀ μ₂₀ μ₁ μ₂ : PMF G} {η : ℝ}
    (hmin : ∀ ν₁ ν₂ : PMF G, tauFunctional μ₁₀ μ₂₀ η μ₁ μ₂ ≤ tauFunctional μ₁₀ μ₂₀ η ν₁ ν₂)
    (ρ₁ : PMF (G × A)) (ρ₂ : PMF (G × B)) :
    ruzsaDist μ₁ μ₂ ≤ condRuzsaDist ρ₁ ρ₂ +
      η * (condRuzsaDistLeft μ₁₀ ρ₁ - ruzsaDist μ₁₀ μ₁) +
      η * (condRuzsaDistLeft μ₂₀ ρ₂ - ruzsaDist μ₂₀ μ₂) := by
  have hpair : ∀ a : A, ∀ b : B,
      (ρ₁.map Prod.snd a).toReal * (ρ₂.map Prod.snd b).toReal * ruzsaDist μ₁ μ₂ ≤
        (ρ₁.map Prod.snd a).toReal * (ρ₂.map Prod.snd b).toReal *
          (if ha : ρ₁.map Prod.snd a ≠ 0 then
            if hb : ρ₂.map Prod.snd b ≠ 0 then
              ruzsaDist ((ρ₁.fiberCond Prod.snd a ha).map Prod.fst)
                ((ρ₂.fiberCond Prod.snd b hb).map Prod.fst)
            else 0 else 0) +
        η * ((ρ₂.map Prod.snd b).toReal *
          ((if ha : ρ₁.map Prod.snd a ≠ 0 then
              (ρ₁.map Prod.snd a).toReal *
                ruzsaDist μ₁₀ ((ρ₁.fiberCond Prod.snd a ha).map Prod.fst)
            else 0) - (ρ₁.map Prod.snd a).toReal * ruzsaDist μ₁₀ μ₁)) +
        η * ((ρ₁.map Prod.snd a).toReal *
          ((if hb : ρ₂.map Prod.snd b ≠ 0 then
              (ρ₂.map Prod.snd b).toReal *
                ruzsaDist μ₂₀ ((ρ₂.fiberCond Prod.snd b hb).map Prod.fst)
            else 0) - (ρ₂.map Prod.snd b).toReal * ruzsaDist μ₂₀ μ₂)) := fun a b ↦ by
    by_cases ha : ρ₁.map Prod.snd a = 0
    · simp [ha]
    · by_cases hb : ρ₂.map Prod.snd b = 0
      · simp [hb]
      · rw [dite_eq_left ha, dite_eq_left hb, dite_eq_left ha, dite_eq_left hb]
        have hle := tau_min_le hmin ((ρ₁.fiberCond Prod.snd a ha).map Prod.fst)
          ((ρ₂.fiberCond Prod.snd b hb).map Prod.fst)
        have hmul := mul_le_mul_of_nonneg_left hle
          (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg :
            0 ≤ (ρ₁.map Prod.snd a).toReal * (ρ₂.map Prod.snd b).toReal)
        linarith
  have hsum := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) ↦
    Finset.sum_le_sum fun b (_ : b ∈ Finset.univ) ↦ hpair a b
  have hlhs : (∑ a : A, ∑ b : B,
      (ρ₁.map Prod.snd a).toReal * (ρ₂.map Prod.snd b).toReal * ruzsaDist μ₁ μ₂) =
      ruzsaDist μ₁ μ₂ := by
    simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul, (ρ₂.map Prod.snd).sum_toReal_eq_one,
      one_mul, (ρ₁.map Prod.snd).sum_toReal_eq_one, one_mul]
  have h1 : (∑ a : A, ∑ b : B, (ρ₂.map Prod.snd b).toReal *
      ((if ha : ρ₁.map Prod.snd a ≠ 0 then
          (ρ₁.map Prod.snd a).toReal * ruzsaDist μ₁₀ ((ρ₁.fiberCond Prod.snd a ha).map Prod.fst)
        else 0) - (ρ₁.map Prod.snd a).toReal * ruzsaDist μ₁₀ μ₁)) =
      condRuzsaDistLeft μ₁₀ ρ₁ - ruzsaDist μ₁₀ μ₁ := by
    simp_rw [← Finset.sum_mul, (ρ₂.map Prod.snd).sum_toReal_eq_one, one_mul,
      Finset.sum_sub_distrib, ← Finset.sum_mul, (ρ₁.map Prod.snd).sum_toReal_eq_one, one_mul,
      condRuzsaDistLeft_def]
  have h2 : (∑ a : A, ∑ b : B, (ρ₁.map Prod.snd a).toReal *
      ((if hb : ρ₂.map Prod.snd b ≠ 0 then
          (ρ₂.map Prod.snd b).toReal * ruzsaDist μ₂₀ ((ρ₂.fiberCond Prod.snd b hb).map Prod.fst)
        else 0) - (ρ₂.map Prod.snd b).toReal * ruzsaDist μ₂₀ μ₂)) =
      condRuzsaDistLeft μ₂₀ ρ₂ - ruzsaDist μ₂₀ μ₂ := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, (ρ₁.map Prod.snd).sum_toReal_eq_one, one_mul,
      Finset.sum_sub_distrib, ← Finset.sum_mul, (ρ₂.map Prod.snd).sum_toReal_eq_one, one_mul,
      condRuzsaDistLeft_def]
  have hsplit : ∀ f g h : A → B → ℝ,
      (∑ a : A, ∑ b : B, (f a b + η * g a b + η * h a b)) =
        (∑ a : A, ∑ b : B, f a b) + η * (∑ a : A, ∑ b : B, g a b) +
          η * (∑ a : A, ∑ b : B, h a b) := fun _ _ _ ↦ by
    simp only [Finset.sum_add_distrib, Finset.mul_sum]
  rw [hlhs, hsplit, ← condRuzsaDist_def, h1, h2] at hsum
  exact hsum

/-- Shared-conditioning minimality inequality for a `tauFunctional` minimizer `(μ₁, μ₂)`. -/
theorem tau_min_le_sameCondRuzsaDist [Fintype Z] {μ₁₀ μ₂₀ μ₁ μ₂ : PMF G} {η : ℝ}
    (hmin : ∀ ν₁ ν₂ : PMF G, tauFunctional μ₁₀ μ₂₀ η μ₁ μ₂ ≤ tauFunctional μ₁₀ μ₂₀ η ν₁ ν₂)
    (ρ : PMF ((G × G) × Z)) :
    ruzsaDist μ₁ μ₂ ≤ sameCondRuzsaDist ρ +
      η * (condRuzsaDistLeft μ₁₀ (ρ.map fun p ↦ (p.1.1, p.2)) - ruzsaDist μ₁₀ μ₁) +
      η * (condRuzsaDistLeft μ₂₀ (ρ.map fun p ↦ (p.1.2, p.2)) - ruzsaDist μ₂₀ μ₂) := by
  have hsnd1 : (ρ.map fun p ↦ (p.1.1, p.2)).map Prod.snd = ρ.map Prod.snd := PMF.map_comp ..
  have hsnd2 : (ρ.map fun p ↦ (p.1.2, p.2)).map Prod.snd = ρ.map Prod.snd := PMF.map_comp ..
  have hterm : ∀ z : Z, (ρ.map Prod.snd z).toReal * ruzsaDist μ₁ μ₂ ≤
      (if hz : ρ.map Prod.snd z ≠ 0 then
        (ρ.map Prod.snd z).toReal *
          ruzsaDist (((ρ.fiberCond Prod.snd z hz).map Prod.fst).map Prod.fst)
            (((ρ.fiberCond Prod.snd z hz).map Prod.fst).map Prod.snd)
      else 0) +
      η * ((if hz : (ρ.map fun p ↦ (p.1.1, p.2)).map Prod.snd z ≠ 0 then
          ((ρ.map fun p ↦ (p.1.1, p.2)).map Prod.snd z).toReal *
            ruzsaDist μ₁₀ (((ρ.map fun p ↦ (p.1.1, p.2)).fiberCond Prod.snd z hz).map Prod.fst)
        else 0) - (ρ.map Prod.snd z).toReal * ruzsaDist μ₁₀ μ₁) +
      η * ((if hz : (ρ.map fun p ↦ (p.1.2, p.2)).map Prod.snd z ≠ 0 then
          ((ρ.map fun p ↦ (p.1.2, p.2)).map Prod.snd z).toReal *
            ruzsaDist μ₂₀ (((ρ.map fun p ↦ (p.1.2, p.2)).fiberCond Prod.snd z hz).map Prod.fst)
        else 0) - (ρ.map Prod.snd z).toReal * ruzsaDist μ₂₀ μ₂) := fun z ↦ by
    by_cases hz : ρ.map Prod.snd z = 0
    · simp [hsnd1, hsnd2, hz]
    · have hz1 : (ρ.map fun p ↦ (p.1.1, p.2)).map Prod.snd z ≠ 0 := by rw [hsnd1]; exact hz
      have hz2 : (ρ.map fun p ↦ (p.1.2, p.2)).map Prod.snd z ≠ 0 := by rw [hsnd2]; exact hz
      have hfib1 : ((ρ.map fun p ↦ (p.1.1, p.2)).fiberCond Prod.snd z hz1).map Prod.fst =
          ((ρ.fiberCond Prod.snd z hz).map Prod.fst).map Prod.fst := by
        rw [fiberCond_map_eq_map_fiberCond' ρ (fun p ↦ (p.1.1, p.2)) Prod.snd z hz,
          PMF.map_comp, PMF.map_comp]; rfl
      have hfib2 : ((ρ.map fun p ↦ (p.1.2, p.2)).fiberCond Prod.snd z hz2).map Prod.fst =
          ((ρ.fiberCond Prod.snd z hz).map Prod.fst).map Prod.snd := by
        rw [fiberCond_map_eq_map_fiberCond' ρ (fun p ↦ (p.1.2, p.2)) Prod.snd z hz,
          PMF.map_comp, PMF.map_comp]; rfl
      rw [dite_eq_left hz, dite_eq_left hz1, dite_eq_left hz2, hsnd1, hsnd2, hfib1, hfib2]
      have hle := tau_min_le hmin (((ρ.fiberCond Prod.snd z hz).map Prod.fst).map Prod.fst)
        (((ρ.fiberCond Prod.snd z hz).map Prod.fst).map Prod.snd)
      have hmul := mul_le_mul_of_nonneg_left hle
        (ENNReal.toReal_nonneg : 0 ≤ (ρ.map Prod.snd z).toReal)
      linarith
  have hsum := Finset.sum_le_sum fun z (_ : z ∈ Finset.univ) ↦ hterm z
  simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_mul,
    (ρ.map Prod.snd).sum_toReal_eq_one, one_mul] at hsum
  simpa only [sameCondRuzsaDist_def, condRuzsaDistLeft_def] using hsum

end TauMinimizer

/-! ### 3. The 4-copy estimates and 6-permutation endgame over elementary abelian 2-groups -/

section FourCopyEndgame

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- **6-permutation fiber inequality**: for any `tauFunctional` minimizer `(μ₁, μ₂)` with `0 ≤ η`
and any zero-sum triple `τ : PMF (G × G × G)` (`t.1 + t.2.1 + t.2.2 = 0` on `τ.support`),
averaging `tau_min_le_sameCondRuzsaDist` and Entropic BSG over all 6 permutations yields
$$d(\mu_1, \mu_2) \le \Bigl(1 + \frac{\eta}{3}\Bigr)\sum_{i < j} I_2(T_i : T_j)
  + \frac{\eta}{3}\sum_{r=1}^2 \sum_{j=1}^3 \bigl(d(\mu_r^0, T_j) - d(\mu_r^0, \mu_r)\bigr).$$ -/
theorem entropic_pfr_six_perm_fiber {μ₁₀ μ₂₀ μ₁ μ₂ : PMF G} {η : ℝ} (hη : 0 ≤ η)
    (hmin : ∀ ν₁ ν₂ : PMF G, tauFunctional μ₁₀ μ₂₀ η μ₁ μ₂ ≤ tauFunctional μ₁₀ μ₂₀ η ν₁ ν₂)
    (τ : PMF (G × G × G)) (hsum : ∀ t ∈ τ.support, t.1 + t.2.1 + t.2.2 = 0) :
    ruzsaDist μ₁ μ₂ ≤
      (1 + η / 3) * (pmfMutualInfo (τ.map fun t ↦ (t.1, t.2.1)) +
          pmfMutualInfo (τ.map fun t ↦ (t.1, t.2.2)) +
          pmfMutualInfo (τ.map fun t ↦ (t.2.1, t.2.2))) +
        (η / 3) * ((ruzsaDist μ₁₀ (τ.map fun t ↦ t.1) - ruzsaDist μ₁₀ μ₁) +
          (ruzsaDist μ₁₀ (τ.map fun t ↦ t.2.1) - ruzsaDist μ₁₀ μ₁) +
          (ruzsaDist μ₁₀ (τ.map fun t ↦ t.2.2) - ruzsaDist μ₁₀ μ₁) +
          (ruzsaDist μ₂₀ (τ.map fun t ↦ t.1) - ruzsaDist μ₂₀ μ₂) +
          (ruzsaDist μ₂₀ (τ.map fun t ↦ t.2.1) - ruzsaDist μ₂₀ μ₂) +
          (ruzsaDist μ₂₀ (τ.map fun t ↦ t.2.2) - ruzsaDist μ₂₀ μ₂)) := by
  have hperm : ∀ σ : PMF (G × G × G), (∀ t ∈ σ.support, t.1 + t.2.1 + t.2.2 = 0) →
      ruzsaDist μ₁ μ₂ ≤
        3 * pmfMutualInfo (σ.map fun t ↦ (t.1, t.2.1)) +
          2 * pmfEntropyBase 2 (σ.map fun t ↦ t.2.2) -
          pmfEntropyBase 2 (σ.map fun t ↦ t.1) -
          pmfEntropyBase 2 (σ.map fun t ↦ t.2.1) +
          η * (ruzsaDist μ₁₀ (σ.map fun t ↦ t.1) - ruzsaDist μ₁₀ μ₁ +
            pmfMutualInfo (σ.map fun t ↦ (t.1, t.2.2)) / 2) +
          η * (ruzsaDist μ₂₀ (σ.map fun t ↦ t.2.1) - ruzsaDist μ₂₀ μ₂ +
            pmfMutualInfo (σ.map fun t ↦ (t.2.1, t.2.2)) / 2) := fun σ hσ ↦ by
    have h1 := tau_min_le_sameCondRuzsaDist hmin (σ.map fun t ↦ ((t.1, t.2.1), t.2.2))
    have h2 := sameCondRuzsaDist_le_of_add_eq_zero σ hσ
    have hc1 := condRuzsaDistLeft_sub_le μ₁₀ (σ.map fun t ↦ (t.1, t.2.2))
    have hc2 := condRuzsaDistLeft_sub_le μ₂₀ (σ.map fun t ↦ (t.2.1, t.2.2))
    rw [← pmfMutualInfo_eq_sub_condEnt] at hc1 hc2
    have hm1 : (σ.map fun t ↦ ((t.1, t.2.1), t.2.2)).map (fun p ↦ (p.1.1, p.2)) =
        σ.map fun t ↦ (t.1, t.2.2) := PMF.map_comp ..
    have hm2 : (σ.map fun t ↦ ((t.1, t.2.1), t.2.2)).map (fun p ↦ (p.1.2, p.2)) =
        σ.map fun t ↦ (t.2.1, t.2.2) := PMF.map_comp ..
    have hfst1 : (σ.map fun t ↦ (t.1, t.2.2)).map Prod.fst = σ.map fun t ↦ t.1 := PMF.map_comp ..
    have hfst2 : (σ.map fun t ↦ (t.2.1, t.2.2)).map Prod.fst = σ.map fun t ↦ t.2.1 :=
      PMF.map_comp ..
    rw [hm1, hm2] at h1; rw [hfst1] at hc1; rw [hfst2] at hc2
    have hη1 := mul_le_mul_of_nonneg_left hc1 hη
    have hη2 := mul_le_mul_of_nonneg_left hc2 hη
    linarith
  have hmap_sum : ∀ (f : G × G × G → G × G × G),
      (∀ t : G × G × G, t.1 + t.2.1 + t.2.2 = 0 → (f t).1 + (f t).2.1 + (f t).2.2 = 0) →
      ∀ s ∈ (τ.map f).support, s.1 + s.2.1 + s.2.2 = 0 := fun f hf s hs ↦ by
    obtain ⟨t, ht, rfl⟩ := (PMF.mem_support_map_iff f τ s).1 hs
    exact hf t (hsum t ht)
  have h_123 := hperm τ hsum
  have h_213 := hperm (τ.map fun t ↦ (t.2.1, t.1, t.2.2))
    (hmap_sum _ fun t ht ↦ by rw [← ht]; abel)
  have h_132 := hperm (τ.map fun t ↦ (t.1, t.2.2, t.2.1))
    (hmap_sum _ fun t ht ↦ by rw [← ht]; abel)
  have h_312 := hperm (τ.map fun t ↦ (t.2.2, t.1, t.2.1))
    (hmap_sum _ fun t ht ↦ by rw [← ht]; abel)
  have h_231 := hperm (τ.map fun t ↦ (t.2.1, t.2.2, t.1))
    (hmap_sum _ fun t ht ↦ by rw [← ht]; abel)
  have h_321 := hperm (τ.map fun t ↦ (t.2.2, t.2.1, t.1))
    (hmap_sum _ fun t ht ↦ by rw [← ht]; abel)
  simp only [PMF.map_comp, Function.comp_def] at h_213 h_132 h_312 h_231 h_321
  have hswap12 : pmfMutualInfo (τ.map fun t ↦ (t.2.1, t.1)) =
      pmfMutualInfo (τ.map fun t ↦ (t.1, t.2.1)) := by
    rw [← pmfMutualInfo_comm (τ.map fun t ↦ (t.1, t.2.1)), PMF.map_comp]; rfl
  have hswap13 : pmfMutualInfo (τ.map fun t ↦ (t.2.2, t.1)) =
      pmfMutualInfo (τ.map fun t ↦ (t.1, t.2.2)) := by
    rw [← pmfMutualInfo_comm (τ.map fun t ↦ (t.1, t.2.2)), PMF.map_comp]; rfl
  have hswap23 : pmfMutualInfo (τ.map fun t ↦ (t.2.2, t.2.1)) =
      pmfMutualInfo (τ.map fun t ↦ (t.2.1, t.2.2)) := by
    rw [← pmfMutualInfo_comm (τ.map fun t ↦ (t.2.1, t.2.2)), PMF.map_comp]; rfl
  rw [hswap12] at h_213; rw [hswap23] at h_132; rw [hswap13, hswap23] at h_312
  rw [hswap12, hswap13] at h_231; rw [hswap23, hswap13, hswap12] at h_321
  linarith

/-- **First 4-copy estimate** (Gowers–Green–Manners–Tao): for a `tauFunctional` minimizer
`(μ₁, μ₂)` on an elementary abelian 2-group with `0 ≤ η`, `P = (μ₁ ⊗ μ₂) ⊗ (μ₁ ⊗ μ₂)`,
`U = X₁ + X₂`, `V = X₁ + Y₂`, and `S = X₁ + X₂ + Y₁ + Y₂`:
$$I_2(U : V \mid S) \le 2\eta\, d(\mu_1, \mu_2) \quad\text{and}\quad
  H_2(S) - H_2(U) \le (1 + \eta)\, d(\mu_1, \mu_2).$$ -/
theorem entropic_pfr_first_estimate (h2 : ∀ x : G, x + x = 0)
    {μ₁₀ μ₂₀ μ₁ μ₂ : PMF G} {η : ℝ} (hη : 0 ≤ η)
    (hmin : ∀ ν₁ ν₂ : PMF G, tauFunctional μ₁₀ μ₂₀ η μ₁ μ₂ ≤ tauFunctional μ₁₀ μ₂₀ η ν₁ ν₂) :
    let P : PMF ((G × G) × (G × G)) := (μ₁.prod μ₂).prod (μ₁.prod μ₂)
    pmfCondMutualInfo (P.map fun ω ↦ (ω.1.1 + ω.1.2, ω.1.1 + ω.2.2,
        ω.1.1 + ω.1.2 + ω.2.1 + ω.2.2)) ≤ 2 * η * ruzsaDist μ₁ μ₂ ∧
      pmfEntropyBase 2 (P.map fun ω ↦ ω.1.1 + ω.1.2 + ω.2.1 + ω.2.2) -
        pmfEntropyBase 2 (pmfConvAdd μ₁ μ₂) ≤ (1 + η) * ruzsaDist μ₁ μ₂ := by
  intro P
  set k := ruzsaDist μ₁ μ₂
  set H₁ := pmfEntropyBase 2 μ₁
  set H₂ := pmfEntropyBase 2 μ₂
  set μU := pmfConvAdd μ₁ μ₂
  set HU := pmfEntropyBase 2 μU
  have hHU : HU = k + (H₁ + H₂) / 2 := by
    simp only [k, HU, μU, ruzsaDist_def, pmfConvAdd_eq_pmfConvSub_of_add_self_eq_zero h2]; ring
  let ρ₁ : PMF (G × G) := (μ₁.prod μ₂).map fun p ↦ (p.1, p.1 + p.2)
  let ρ₂ : PMF (G × G) := (μ₁.prod μ₂).map fun p ↦ (p.2, p.1 + p.2)
  have hρ₁_fst : ρ₁.map Prod.fst = μ₁ := by rw [PMF.map_comp]; exact pmf_prod_map_fst' μ₁ μ₂
  have hρ₂_fst : ρ₂.map Prod.fst = μ₂ := by rw [PMF.map_comp]; exact pmf_prod_map_snd' μ₁ μ₂
  have hρ₁_snd : ρ₁.map Prod.snd = μU := by
    rw [PMF.map_comp]; exact (pmfConvAdd_eq_map_prod ..).symm
  have hρ₂_snd : ρ₂.map Prod.snd = μU := by
    rw [PMF.map_comp]; exact (pmfConvAdd_eq_map_prod ..).symm
  have hHρ₁ : pmfEntropyBase 2 ρ₁ = H₁ + H₂ := by
    rw [pmfEntropyBase_two_map_of_injective _ (fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h ↦ by
      obtain ⟨rfl, hsum⟩ := Prod.mk.inj h; exact Prod.ext rfl (add_left_cancel hsum)),
      pmfEntropyBase_two_prod]
  have hHρ₂ : pmfEntropyBase 2 ρ₂ = H₁ + H₂ := by
    rw [pmfEntropyBase_two_map_of_injective _ (fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h ↦ by
      obtain ⟨rfl, hsum⟩ := Prod.mk.inj h; exact Prod.ext (add_right_cancel hsum) rfl),
      pmfEntropyBase_two_prod]
  have hCE₁ : pmfCondEnt ρ₁ = H₁ + H₂ - HU := by rw [pmfCondEnt_def, hHρ₁, hρ₁_snd]
  have hCE₂ : pmfCondEnt ρ₂ = H₁ + H₂ - HU := by rw [pmfCondEnt_def, hHρ₂, hρ₂_snd]
  let fU : (G × G) × (G × G) → G := fun ω ↦ ω.1.1 + ω.1.2
  let fU' : (G × G) × (G × G) → G := fun ω ↦ ω.2.1 + ω.2.2
  let fV : (G × G) × (G × G) → G := fun ω ↦ ω.1.1 + ω.2.2
  let fV' : (G × G) × (G × G) → G := fun ω ↦ ω.2.1 + ω.1.2
  let fS : (G × G) × (G × G) → G := fun ω ↦ ω.1.1 + ω.1.2 + ω.2.1 + ω.2.2
  have hUU' : P.map (fun ω ↦ (fU ω, fU' ω)) = μU.prod μU := by
    change P.map (Prod.map (fun p : G × G ↦ p.1 + p.2) (fun p : G × G ↦ p.1 + p.2)) = μU.prod μU
    rw [pmf_prod_map_prodMap', ← pmfConvAdd_eq_map_prod]
  have hS_law : P.map fS = pmfConvAdd μU μU := by
    rw [pmfConvAdd_eq_map_prod, ← hUU', PMF.map_comp]
    congr 1; funext ω; dsimp [fS, fU, fU']; abel
  have hUS : pmfEntropyBase 2 (P.map fun ω ↦ (fU ω, fS ω)) = 2 * HU := by
    let e : G × G ≃ G × G := ⟨fun p ↦ (p.1, p.1 + p.2), fun p ↦ (p.1, p.1 + p.2),
      fun ⟨a, b⟩ ↦ by ext <;> dsimp; rw [← add_assoc, h2, zero_add],
      fun ⟨a, b⟩ ↦ by ext <;> dsimp; rw [← add_assoc, h2, zero_add]⟩
    rw [show P.map (fun ω ↦ (fU ω, fS ω)) = (P.map fun ω ↦ (fU ω, fU' ω)).map e by
      rw [PMF.map_comp]; congr 1; funext ω; exact Prod.ext rfl (by dsimp [fS, fU, fU', e]; abel),
      pmfEntropyBase_two_map_equiv _ e, hUU', pmfEntropyBase_two_prod]; ring
  have hVS : pmfEntropyBase 2 (P.map fun ω ↦ (fV ω, fS ω)) = 2 * HU := by
    let σ : ((G × G) × (G × G)) ≃ ((G × G) × (G × G)) :=
      ⟨fun ω ↦ ((ω.1.1, ω.2.2), (ω.2.1, ω.1.2)), fun ω ↦ ((ω.1.1, ω.2.2), (ω.2.1, ω.1.2)),
        fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl, fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl⟩
    have hPσ : P.map σ = P := by
      ext ⟨⟨x₁, x₂⟩, ⟨y₁, y₂⟩⟩
      rw [pmf_map_apply_eq_of_equiv' P σ]
      simp only [P, σ, Equiv.coe_fn_symm_mk, PMF.prod_apply]; ring
    rw [show P.map (fun ω ↦ (fV ω, fS ω)) = (P.map σ).map fun ω ↦ (fU ω, fS ω) by
      rw [PMF.map_comp]; congr 1; funext ω; exact Prod.ext rfl (by dsimp [fS, fU, fV, σ]; abel),
      hPσ, hUS]
  have hcond_id : condRuzsaDist ρ₁ ρ₂ =
      pmfEntropyBase 2 (P.map fun ω ↦ (fU ω, fV ω, fS ω)) - HU - H₁ - H₂ := by
    rw [condRuzsaDist_eq, hCE₁, hCE₂, pmfCondEnt_def]
    have hprod_map : ((ρ₁.prod ρ₂).map fun p ↦ (p.1.1 - p.2.1, (p.1.2, p.2.2))) =
        P.map fun ω ↦ (fV ω, (fU ω, fU' ω)) := by
      rw [show ρ₁.prod ρ₂ = P.map (Prod.map (fun p : G × G ↦ (p.1, p.1 + p.2))
        (fun p : G × G ↦ (p.2, p.1 + p.2))) from (pmf_prod_map_prodMap' ..).symm, PMF.map_comp]
      congr 1; funext ω; exact Prod.ext (sub_eq_add_of_two_torsion h2 _ _) rfl
    have hsnd_eq : (P.map fun ω ↦ (fV ω, (fU ω, fU' ω))).map Prod.snd = μU.prod μU := by
      rw [PMF.map_comp]; exact hUU'
    let e3 : (G × G × G) ≃ (G × G × G) :=
      ⟨fun t ↦ (t.2.1, t.1, t.2.1 + t.2.2), fun t ↦ (t.2.1, t.1, t.1 + t.2.2),
        fun ⟨a, b, c⟩ ↦ by ext <;> dsimp; rw [← add_assoc, h2, zero_add],
        fun ⟨a, b, c⟩ ↦ by ext <;> dsimp; rw [← add_assoc, h2, zero_add]⟩
    have hH3 : pmfEntropyBase 2 (P.map fun ω ↦ (fV ω, (fU ω, fU' ω))) =
        pmfEntropyBase 2 (P.map fun ω ↦ (fU ω, fV ω, fS ω)) := by
      rw [← pmfEntropyBase_two_map_equiv _ e3, PMF.map_comp]
      congr 2; funext ω; exact Prod.ext rfl (Prod.ext rfl (by dsimp [e3, fU, fU', fV, fS]; abel))
    rw [hprod_map, hsnd_eq, pmfEntropyBase_two_prod, hH3]; ring
  have hI_eq : pmfCondMutualInfo (P.map fun ω ↦ (fU ω, fV ω, fS ω)) =
      4 * HU - pmfEntropyBase 2 (P.map fun ω ↦ (fU ω, fV ω, fS ω)) -
        pmfEntropyBase 2 (P.map fS) := by
    rw [pmfCondMutualInfo_eq_entropy, PMF.map_comp, PMF.map_comp, PMF.map_comp]
    change pmfEntropyBase 2 (P.map fun ω ↦ (fU ω, fS ω)) +
      pmfEntropyBase 2 (P.map fun ω ↦ (fV ω, fS ω)) - _ - pmfEntropyBase 2 (P.map fS) = _
    rw [hUS, hVS]; ring
  have hdUU : ruzsaDist μU μU = pmfEntropyBase 2 (P.map fS) - HU := by
    rw [ruzsaDist_def, ← pmfConvAdd_eq_pmfConvSub_of_add_self_eq_zero h2, ← hS_law]; ring
  have hsum_id : condRuzsaDist ρ₁ ρ₂ + ruzsaDist μU μU +
      pmfCondMutualInfo (P.map fun ω ↦ (fU ω, fV ω, fS ω)) = 2 * k := by linarith
  have hlb1 : (1 - η) * k ≤ condRuzsaDist ρ₁ ρ₂ := by
    have hm := tau_min_le_condRuzsaDist hmin ρ₁ ρ₂
    have hc1 := condRuzsaDistLeft_sub_le μ₁₀ ρ₁
    have hc2 := condRuzsaDistLeft_sub_le μ₂₀ ρ₂
    rw [hρ₁_fst, hCE₁] at hc1; rw [hρ₂_fst, hCE₂] at hc2
    have hcomb : (condRuzsaDistLeft μ₁₀ ρ₁ - ruzsaDist μ₁₀ μ₁) +
        (condRuzsaDistLeft μ₂₀ ρ₂ - ruzsaDist μ₂₀ μ₂) ≤ k := by linarith
    have hmul := mul_le_mul_of_nonneg_left hcomb hη
    linarith
  have hlb2 : (1 - η) * k ≤ ruzsaDist μU μU := by
    have hm := tau_min_le hmin μU μU
    have hc1 := ruzsaDist_convAdd_sub_le μ₁₀ μ₁ μ₂
    have hc2 := ruzsaDist_convAdd_sub_le μ₂₀ μ₂ μ₁
    rw [pmfConvAdd_comm μ₂ μ₁] at hc2
    have hcomb : (ruzsaDist μ₁₀ μU - ruzsaDist μ₁₀ μ₁) +
        (ruzsaDist μ₂₀ μU - ruzsaDist μ₂₀ μ₂) ≤ k := by linarith
    have hmul := mul_le_mul_of_nonneg_left hcomb hη
    linarith
  have hI_nonneg := pmfCondMutualInfo_nonneg (P.map fun ω ↦ (fU ω, fV ω, fS ω))
  exact ⟨by linarith, by linarith⟩

/-- **Second 4-copy estimate** (Gowers–Green–Manners–Tao): for a `tauFunctional` minimizer
`(μ₁, μ₂)` on an elementary abelian 2-group with `0 ≤ η < 1`, `P = (μ₁ ⊗ μ₂) ⊗ (μ₁ ⊗ μ₂)`,
`U = X₁ + X₂`, `V = X₁ + Y₂`, `W = X₁ + Y₁`, and `S = X₁ + X₂ + Y₁ + Y₂`:
$$I_2(V : W \mid S) = I_2(U : W \mid S) \le \frac{2\eta}{1 - \eta}\, d(\mu_1, \mu_2).$$ -/
theorem entropic_pfr_second_estimate (h2 : ∀ x : G, x + x = 0)
    {μ₁₀ μ₂₀ μ₁ μ₂ : PMF G} {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η < 1)
    (hmin : ∀ ν₁ ν₂ : PMF G, tauFunctional μ₁₀ μ₂₀ η μ₁ μ₂ ≤ tauFunctional μ₁₀ μ₂₀ η ν₁ ν₂) :
    let P : PMF ((G × G) × (G × G)) := (μ₁.prod μ₂).prod (μ₁.prod μ₂)
    pmfCondMutualInfo (P.map fun ω ↦ (ω.1.1 + ω.2.2, ω.1.1 + ω.2.1,
        ω.1.1 + ω.1.2 + ω.2.1 + ω.2.2)) =
      pmfCondMutualInfo (P.map fun ω ↦ (ω.1.1 + ω.1.2, ω.1.1 + ω.2.1,
        ω.1.1 + ω.1.2 + ω.2.1 + ω.2.2)) ∧
      pmfCondMutualInfo (P.map fun ω ↦ (ω.1.1 + ω.1.2, ω.1.1 + ω.2.1,
        ω.1.1 + ω.1.2 + ω.2.1 + ω.2.2)) ≤ (2 * η / (1 - η)) * ruzsaDist μ₁ μ₂ := by
  intro P
  set k := ruzsaDist μ₁ μ₂
  set H₁ := pmfEntropyBase 2 μ₁
  set H₂ := pmfEntropyBase 2 μ₂
  set μU := pmfConvAdd μ₁ μ₂
  set μW := pmfConvAdd μ₁ μ₁
  set μW' := pmfConvAdd μ₂ μ₂
  set HU := pmfEntropyBase 2 μU
  set HW := pmfEntropyBase 2 μW
  set HW' := pmfEntropyBase 2 μW'
  have hHU : HU = k + (H₁ + H₂) / 2 := by
    simp only [k, HU, μU, ruzsaDist_def, pmfConvAdd_eq_pmfConvSub_of_add_self_eq_zero h2]; ring
  have hHW : HW = ruzsaDist μ₁ μ₁ + H₁ := by
    simp only [HW, μW, ruzsaDist_def, pmfConvAdd_eq_pmfConvSub_of_add_self_eq_zero h2]; ring
  have hHW' : HW' = ruzsaDist μ₂ μ₂ + H₂ := by
    simp only [HW', μW', ruzsaDist_def, pmfConvAdd_eq_pmfConvSub_of_add_self_eq_zero h2]; ring
  let fU : (G × G) × (G × G) → G := fun ω ↦ ω.1.1 + ω.1.2
  let fU' : (G × G) × (G × G) → G := fun ω ↦ ω.2.1 + ω.2.2
  let fV : (G × G) × (G × G) → G := fun ω ↦ ω.1.1 + ω.2.2
  let fW : (G × G) × (G × G) → G := fun ω ↦ ω.1.1 + ω.2.1
  let fW' : (G × G) × (G × G) → G := fun ω ↦ ω.1.2 + ω.2.2
  let fS : (G × G) × (G × G) → G := fun ω ↦ ω.1.1 + ω.1.2 + ω.2.1 + ω.2.2
  let σ₂ : ((G × G) × (G × G)) ≃ ((G × G) × (G × G)) :=
    ⟨fun ω ↦ ((ω.1.1, ω.2.2), (ω.2.1, ω.1.2)), fun ω ↦ ((ω.1.1, ω.2.2), (ω.2.1, ω.1.2)),
      fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl, fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl⟩
  have hPσ₂ : P.map σ₂ = P := by
    ext ⟨⟨x₁, x₂⟩, ⟨y₁, y₂⟩⟩
    rw [pmf_map_apply_eq_of_equiv' P σ₂]
    simp only [P, σ₂, Equiv.coe_fn_symm_mk, PMF.prod_apply]; ring
  have hIVW_eq : pmfCondMutualInfo (P.map fun ω ↦ (fV ω, fW ω, fS ω)) =
      pmfCondMutualInfo (P.map fun ω ↦ (fU ω, fW ω, fS ω)) := by
    rw [show P.map (fun ω ↦ (fV ω, fW ω, fS ω)) = (P.map σ₂).map fun ω ↦ (fU ω, fW ω, fS ω) by
      rw [PMF.map_comp]; congr 1; funext ω
      exact Prod.ext rfl (Prod.ext rfl (by dsimp [fS, fU, fV, fW, σ₂]; abel)), hPσ₂]
  let τtr : ((G × G) × (G × G)) ≃ ((G × G) × (G × G)) :=
    ⟨fun ω ↦ ((ω.1.1, ω.2.1), (ω.1.2, ω.2.2)), fun ω ↦ ((ω.1.1, ω.2.1), (ω.1.2, ω.2.2)),
      fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl, fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl⟩
  have hPτ : P.map τtr = (μ₁.prod μ₁).prod (μ₂.prod μ₂) := by
    ext ⟨⟨x₁, y₁⟩, ⟨x₂, y₂⟩⟩
    rw [pmf_map_apply_eq_of_equiv' P τtr]
    simp only [P, τtr, Equiv.coe_fn_symm_mk, PMF.prod_apply]; ring
  have hWW' : P.map (fun ω ↦ (fW ω, fW' ω)) = μW.prod μW' := by
    rw [show P.map (fun ω ↦ (fW ω, fW' ω)) =
      (P.map τtr).map (Prod.map (fun p : G × G ↦ p.1 + p.2) (fun p : G × G ↦ p.1 + p.2)) by
        rw [PMF.map_comp]; rfl, hPτ, pmf_prod_map_prodMap', ← pmfConvAdd_eq_map_prod,
      ← pmfConvAdd_eq_map_prod]
  have hUU' : P.map (fun ω ↦ (fU ω, fU' ω)) = μU.prod μU := by
    change P.map (Prod.map (fun p : G × G ↦ p.1 + p.2) (fun p : G × G ↦ p.1 + p.2)) = μU.prod μU
    rw [pmf_prod_map_prodMap', ← pmfConvAdd_eq_map_prod]
  have hS_WW' : P.map fS = pmfConvAdd μW μW' := by
    rw [pmfConvAdd_eq_map_prod, ← hWW', PMF.map_comp]
    congr 1; funext ω; dsimp [fS, fW, fW']; abel
  let eAdd : G × G ≃ G × G := ⟨fun p ↦ (p.1, p.1 + p.2), fun p ↦ (p.1, p.1 + p.2),
    fun ⟨a, b⟩ ↦ by ext <;> dsimp; rw [← add_assoc, h2, zero_add],
    fun ⟨a, b⟩ ↦ by ext <;> dsimp; rw [← add_assoc, h2, zero_add]⟩
  have hUS : pmfEntropyBase 2 (P.map fun ω ↦ (fU ω, fS ω)) = 2 * HU := by
    rw [show P.map (fun ω ↦ (fU ω, fS ω)) = (P.map fun ω ↦ (fU ω, fU' ω)).map eAdd by
      rw [PMF.map_comp]; congr 1; funext ω; exact Prod.ext rfl (by dsimp [fS, fU, fU', eAdd]; abel),
      pmfEntropyBase_two_map_equiv _ eAdd, hUU', pmfEntropyBase_two_prod]; ring
  have hVS : pmfEntropyBase 2 (P.map fun ω ↦ (fV ω, fS ω)) = 2 * HU := by
    rw [show P.map (fun ω ↦ (fV ω, fS ω)) = (P.map σ₂).map fun ω ↦ (fU ω, fS ω) by
      rw [PMF.map_comp]; congr 1; funext ω; exact Prod.ext rfl (by dsimp [fS, fU, fV, σ₂]; abel),
      hPσ₂, hUS]
  have hWS : pmfEntropyBase 2 (P.map fun ω ↦ (fW ω, fS ω)) = HW + HW' := by
    rw [show P.map (fun ω ↦ (fW ω, fS ω)) = (P.map fun ω ↦ (fW ω, fW' ω)).map eAdd by
      rw [PMF.map_comp]; congr 1; funext ω; exact Prod.ext rfl (by dsimp [fS, fW, fW', eAdd]; abel),
      pmfEntropyBase_two_map_equiv _ eAdd, hWW', pmfEntropyBase_two_prod]
  have hHUWS_eq : pmfEntropyBase 2 (P.map fun ω ↦ (fU ω, fW ω, fS ω)) =
      pmfEntropyBase 2 (P.map fun ω ↦ (fU ω, fV ω, fS ω)) := by
    let φ : (G × G × G) ≃ (G × G × G) :=
      ⟨fun t ↦ (t.1, t.1 + t.2.1 + t.2.2, t.2.2), fun t ↦ (t.1, t.1 + t.2.1 + t.2.2, t.2.2),
        fun ⟨u, v, s⟩ ↦ by
          ext <;> dsimp
          calc u + (u + v + s) + s = (u + u) + v + (s + s) := by abel
            _ = v := by rw [h2, h2, zero_add, add_zero],
        fun ⟨u, v, s⟩ ↦ by
          ext <;> dsimp
          calc u + (u + v + s) + s = (u + u) + v + (s + s) := by abel
            _ = v := by rw [h2, h2, zero_add, add_zero]⟩
    rw [show P.map (fun ω ↦ (fU ω, fW ω, fS ω)) = (P.map fun ω ↦ (fU ω, fV ω, fS ω)).map φ by
      rw [PMF.map_comp]; congr 1; funext ω
      refine Prod.ext rfl (Prod.ext ?_ rfl); dsimp [φ, fU, fV, fW, fS]
      calc ω.1.1 + ω.2.1 = (ω.1.1 + ω.1.1) + ω.1.1 + (ω.1.2 + ω.1.2) + ω.2.1 + (ω.2.2 + ω.2.2) :=
              by rw [h2, h2, h2]; abel
        _ = ω.1.1 + ω.1.2 + (ω.1.1 + ω.2.2) + (ω.1.1 + ω.1.2 + ω.2.1 + ω.2.2) := by abel,
      pmfEntropyBase_two_map_equiv _ φ]
  have hIUW_eq : pmfCondMutualInfo (P.map fun ω ↦ (fU ω, fW ω, fS ω)) =
      2 * HU + HW + HW' - pmfEntropyBase 2 (P.map fun ω ↦ (fU ω, fW ω, fS ω)) -
        pmfEntropyBase 2 (P.map fS) := by
    rw [pmfCondMutualInfo_eq_entropy, PMF.map_comp, PMF.map_comp, PMF.map_comp]
    change pmfEntropyBase 2 (P.map fun ω ↦ (fU ω, fS ω)) +
      pmfEntropyBase 2 (P.map fun ω ↦ (fW ω, fS ω)) - _ - pmfEntropyBase 2 (P.map fS) = _
    rw [hUS, hWS]; ring
  have hIUV_eq : pmfCondMutualInfo (P.map fun ω ↦ (fU ω, fV ω, fS ω)) =
      4 * HU - pmfEntropyBase 2 (P.map fun ω ↦ (fU ω, fV ω, fS ω)) -
        pmfEntropyBase 2 (P.map fS) := by
    rw [pmfCondMutualInfo_eq_entropy, PMF.map_comp, PMF.map_comp, PMF.map_comp]
    change pmfEntropyBase 2 (P.map fun ω ↦ (fU ω, fS ω)) +
      pmfEntropyBase 2 (P.map fun ω ↦ (fV ω, fS ω)) - _ - pmfEntropyBase 2 (P.map fS) = _
    rw [hUS, hVS]; ring
  have hdiff_I : pmfCondMutualInfo (P.map fun ω ↦ (fU ω, fW ω, fS ω)) -
      pmfCondMutualInfo (P.map fun ω ↦ (fU ω, fV ω, fS ω)) =
      ruzsaDist μ₁ μ₁ + ruzsaDist μ₂ μ₂ - 2 * k := by linarith
  let ρW : PMF (G × G) := (μ₁.prod μ₁).map fun p ↦ (p.1, p.1 + p.2)
  let ρW' : PMF (G × G) := (μ₂.prod μ₂).map fun p ↦ (p.1, p.1 + p.2)
  have hρW_fst : ρW.map Prod.fst = μ₁ := by rw [PMF.map_comp]; exact pmf_prod_map_fst' μ₁ μ₁
  have hρW'_fst : ρW'.map Prod.fst = μ₂ := by rw [PMF.map_comp]; exact pmf_prod_map_fst' μ₂ μ₂
  have hρW_snd : ρW.map Prod.snd = μW := by
    rw [PMF.map_comp]; exact (pmfConvAdd_eq_map_prod ..).symm
  have hρW'_snd : ρW'.map Prod.snd = μW' := by
    rw [PMF.map_comp]; exact (pmfConvAdd_eq_map_prod ..).symm
  have hCEW : pmfCondEnt ρW = 2 * H₁ - HW := by
    rw [pmfCondEnt_def, hρW_snd, pmfEntropyBase_two_map_of_injective _ (fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h ↦ by
      obtain ⟨rfl, hsum⟩ := Prod.mk.inj h; exact Prod.ext rfl (add_left_cancel hsum)),
      pmfEntropyBase_two_prod]; ring
  have hCEW' : pmfCondEnt ρW' = 2 * H₂ - HW' := by
    rw [pmfCondEnt_def, hρW'_snd, pmfEntropyBase_two_map_of_injective _
      (fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h ↦ by
        obtain ⟨rfl, hsum⟩ := Prod.mk.inj h; exact Prod.ext rfl (add_left_cancel hsum)),
      pmfEntropyBase_two_prod]; ring
  have hcond_WW' : condRuzsaDist ρW ρW' =
      pmfEntropyBase 2 (P.map fun ω ↦ (fU ω, fW ω, fS ω)) - (HW + HW') / 2 - H₁ - H₂ := by
    rw [condRuzsaDist_eq, hCEW, hCEW', pmfCondEnt_def]
    have hprod_map : ((ρW.prod ρW').map fun p ↦ (p.1.1 - p.2.1, (p.1.2, p.2.2))) =
        P.map fun ω ↦ (fU ω, (fW ω, fW' ω)) := by
      rw [show ρW.prod ρW' = (P.map τtr).map (Prod.map (fun p : G × G ↦ (p.1, p.1 + p.2))
        (fun p : G × G ↦ (p.1, p.1 + p.2))) by rw [hPτ, pmf_prod_map_prodMap'],
        PMF.map_comp, PMF.map_comp]
      congr 1; funext ω; exact Prod.ext (sub_eq_add_of_two_torsion h2 _ _) rfl
    have hsnd_eq : (P.map fun ω ↦ (fU ω, (fW ω, fW' ω))).map Prod.snd = μW.prod μW' := by
      rw [PMF.map_comp]; exact hWW'
    let eW : (G × G × G) ≃ (G × G × G) :=
      ⟨fun t ↦ (t.1, t.2.1, t.2.1 + t.2.2), fun t ↦ (t.1, t.2.1, t.2.1 + t.2.2),
        fun ⟨a, b, c⟩ ↦ by ext <;> dsimp; rw [← add_assoc, h2, zero_add],
        fun ⟨a, b, c⟩ ↦ by ext <;> dsimp; rw [← add_assoc, h2, zero_add]⟩
    have hH3 : pmfEntropyBase 2 (P.map fun ω ↦ (fU ω, (fW ω, fW' ω))) =
        pmfEntropyBase 2 (P.map fun ω ↦ (fU ω, fW ω, fS ω)) := by
      rw [← pmfEntropyBase_two_map_equiv _ eW, PMF.map_comp]
      congr 2; funext ω; exact Prod.ext rfl (Prod.ext rfl (by dsimp [eW, fW, fW', fS]; abel))
    rw [hprod_map, hsnd_eq, pmfEntropyBase_two_prod, hH3]; ring
  have hdWW' : ruzsaDist μW μW' = pmfEntropyBase 2 (P.map fS) - (HW + HW') / 2 := by
    rw [ruzsaDist_def, ← pmfConvAdd_eq_pmfConvSub_of_add_self_eq_zero h2, ← hS_WW']
  have hsum_id2 : condRuzsaDist ρW ρW' + ruzsaDist μW μW' +
      pmfCondMutualInfo (P.map fun ω ↦ (fU ω, fW ω, fS ω)) = 2 * k := by linarith
  have hlbW1 : k ≤ condRuzsaDist ρW ρW' + (η / 2) * (ruzsaDist μ₁ μ₁ + ruzsaDist μ₂ μ₂) := by
    have hm := tau_min_le_condRuzsaDist hmin ρW ρW'
    have hc1 := condRuzsaDistLeft_sub_le μ₁₀ ρW
    have hc2 := condRuzsaDistLeft_sub_le μ₂₀ ρW'
    rw [hρW_fst, hCEW] at hc1; rw [hρW'_fst, hCEW'] at hc2
    have hcomb : (condRuzsaDistLeft μ₁₀ ρW - ruzsaDist μ₁₀ μ₁) +
        (condRuzsaDistLeft μ₂₀ ρW' - ruzsaDist μ₂₀ μ₂) ≤
        (ruzsaDist μ₁ μ₁ + ruzsaDist μ₂ μ₂) / 2 := by linarith
    have hmul := mul_le_mul_of_nonneg_left hcomb hη0
    linarith
  have hlbW2 : k ≤ ruzsaDist μW μW' + (η / 2) * (ruzsaDist μ₁ μ₁ + ruzsaDist μ₂ μ₂) := by
    have hm := tau_min_le hmin μW μW'
    have hc1 := ruzsaDist_convAdd_sub_le μ₁₀ μ₁ μ₁
    have hc2 := ruzsaDist_convAdd_sub_le μ₂₀ μ₂ μ₂
    have hcomb : (ruzsaDist μ₁₀ μW - ruzsaDist μ₁₀ μ₁) +
        (ruzsaDist μ₂₀ μW' - ruzsaDist μ₂₀ μ₂) ≤
        (ruzsaDist μ₁ μ₁ + ruzsaDist μ₂ μ₂) / 2 := by linarith
    have hmul := mul_le_mul_of_nonneg_left hcomb hη0
    linarith
  have hIUW_le_d : pmfCondMutualInfo (P.map fun ω ↦ (fU ω, fW ω, fS ω)) ≤
      η * (ruzsaDist μ₁ μ₁ + ruzsaDist μ₂ μ₂) := by linarith
  have hIUV_nonneg := pmfCondMutualInfo_nonneg (P.map fun ω ↦ (fU ω, fV ω, fS ω))
  have hsub_le : (1 - η) * pmfCondMutualInfo (P.map fun ω ↦ (fU ω, fW ω, fS ω)) ≤
      2 * η * k := by nlinarith
  refine ⟨hIVW_eq, ?_⟩
  rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith : 0 < 1 - η)]; linarith

/-- **Endgame**: any `tauFunctional` minimizer `(μ₁, μ₂)` at parameter `η = 1 / 9` on a finite
elementary abelian 2-group satisfies `ruzsaDist μ₁ μ₂ = 0`. -/
theorem ruzsaDist_eq_zero_of_tau_minimizer (h2 : ∀ x : G, x + x = 0)
    {μ₁₀ μ₂₀ μ₁ μ₂ : PMF G}
    (hmin : ∀ ν₁ ν₂ : PMF G,
      tauFunctional μ₁₀ μ₂₀ (1 / 9) μ₁ μ₂ ≤ tauFunctional μ₁₀ μ₂₀ (1 / 9) ν₁ ν₂) :
    ruzsaDist μ₁ μ₂ = 0 := by
  classical
  set η : ℝ := 1 / 9
  have hη0 : 0 ≤ η := by norm_num [η]
  have hη1 : η < 1 := by norm_num [η]
  set k := ruzsaDist μ₁ μ₂
  set H₁ := pmfEntropyBase 2 μ₁
  set H₂ := pmfEntropyBase 2 μ₂
  set μU := pmfConvAdd μ₁ μ₂
  set μW := pmfConvAdd μ₁ μ₁
  set μW' := pmfConvAdd μ₂ μ₂
  set HU := pmfEntropyBase 2 μU
  set HW := pmfEntropyBase 2 μW
  set HW' := pmfEntropyBase 2 μW'
  have hHU : HU = k + (H₁ + H₂) / 2 := by
    simp only [k, HU, μU, ruzsaDist_def, pmfConvAdd_eq_pmfConvSub_of_add_self_eq_zero h2]; ring
  let P : PMF ((G × G) × (G × G)) := (μ₁.prod μ₂).prod (μ₁.prod μ₂)
  let fU : (G × G) × (G × G) → G := fun ω ↦ ω.1.1 + ω.1.2
  let fU' : (G × G) × (G × G) → G := fun ω ↦ ω.2.1 + ω.2.2
  let fV : (G × G) × (G × G) → G := fun ω ↦ ω.1.1 + ω.2.2
  let fW : (G × G) × (G × G) → G := fun ω ↦ ω.1.1 + ω.2.1
  let fW' : (G × G) × (G × G) → G := fun ω ↦ ω.1.2 + ω.2.2
  let fS : (G × G) × (G × G) → G := fun ω ↦ ω.1.1 + ω.1.2 + ω.2.1 + ω.2.2
  set HS := pmfEntropyBase 2 (P.map fS)
  have hfirst := entropic_pfr_first_estimate h2 hη0 hmin
  have hsecond := entropic_pfr_second_estimate h2 hη0 hη1 hmin
  have hIUV_le : pmfCondMutualInfo (P.map fun ω ↦ (fU ω, fV ω, fS ω)) ≤ 2 * η * k := hfirst.1
  have hHSU_le : HS - HU ≤ (1 + η) * k := hfirst.2
  have hIVW_eq : pmfCondMutualInfo (P.map fun ω ↦ (fV ω, fW ω, fS ω)) =
      pmfCondMutualInfo (P.map fun ω ↦ (fU ω, fW ω, fS ω)) := hsecond.1
  have hIUW_le : pmfCondMutualInfo (P.map fun ω ↦ (fU ω, fW ω, fS ω)) ≤
      (2 * η / (1 - η)) * k := hsecond.2
  have hfiber : ∀ s : G, (P.map fS s).toReal * k ≤
      if hs : P.map fS s ≠ 0 then
        (P.map fS s).toReal * (
          (1 + η / 3) * (
            pmfMutualInfo ((P.fiberCond fS s hs).map fun ω ↦ (fU ω, fV ω)) +
            pmfMutualInfo ((P.fiberCond fS s hs).map fun ω ↦ (fU ω, fW ω)) +
            pmfMutualInfo ((P.fiberCond fS s hs).map fun ω ↦ (fV ω, fW ω))) +
          (η / 3) * (
            (ruzsaDist μ₁₀ ((P.fiberCond fS s hs).map fU) - ruzsaDist μ₁₀ μ₁) +
            (ruzsaDist μ₁₀ ((P.fiberCond fS s hs).map fV) - ruzsaDist μ₁₀ μ₁) +
            (ruzsaDist μ₁₀ ((P.fiberCond fS s hs).map fW) - ruzsaDist μ₁₀ μ₁) +
            (ruzsaDist μ₂₀ ((P.fiberCond fS s hs).map fU) - ruzsaDist μ₂₀ μ₂) +
            (ruzsaDist μ₂₀ ((P.fiberCond fS s hs).map fV) - ruzsaDist μ₂₀ μ₂) +
            (ruzsaDist μ₂₀ ((P.fiberCond fS s hs).map fW') - ruzsaDist μ₂₀ μ₂)))
      else 0 := fun s ↦ by
    by_cases hs : P.map fS s = 0
    · simp [hs]
    · rw [dite_eq_left hs]
      let Ps := P.fiberCond fS s hs
      let τ : PMF (G × G × G) := Ps.map fun ω ↦ (fU ω + s, fV ω, fW ω)
      have hτ_sum : ∀ t ∈ τ.support, t.1 + t.2.1 + t.2.2 = 0 := fun t ht ↦ by
        obtain ⟨ω, hω, rfl⟩ := (PMF.mem_support_map_iff _ Ps t).1 ht
        rw [PMF.support_fiberCond] at hω; have hSω : fS ω = s := hω.1
        dsimp [fU, fV, fW]
        calc ω.1.1 + ω.1.2 + s + (ω.1.1 + ω.2.2) + (ω.1.1 + ω.2.1) =
              (ω.1.1 + ω.1.1) + (fS ω + s) := by dsimp [fS]; abel
          _ = 0 := by rw [hSω, h2, h2, add_zero]
      have h6 := entropic_pfr_six_perm_fiber hη0 hmin τ hτ_sum
      simp only [τ, PMF.map_comp, Function.comp_def] at h6
      have hm12 : pmfMutualInfo (Ps.map fun ω ↦ (fU ω + s, fV ω)) =
          pmfMutualInfo (Ps.map fun ω ↦ (fU ω, fV ω)) := by
        rw [show Ps.map (fun ω ↦ (fU ω + s, fV ω)) =
          (Ps.map fun ω ↦ (fU ω, fV ω)).map fun p ↦ ((Equiv.addRight s) p.1, p.2) by
            rw [PMF.map_comp]; rfl, pmfMutualInfo_map_equiv_left]
      have hm13 : pmfMutualInfo (Ps.map fun ω ↦ (fU ω + s, fW ω)) =
          pmfMutualInfo (Ps.map fun ω ↦ (fU ω, fW ω)) := by
        rw [show Ps.map (fun ω ↦ (fU ω + s, fW ω)) =
          (Ps.map fun ω ↦ (fU ω, fW ω)).map fun p ↦ ((Equiv.addRight s) p.1, p.2) by
            rw [PMF.map_comp]; rfl, pmfMutualInfo_map_equiv_left]
      have hU_shift : Ps.map (fun ω ↦ fU ω + s) = (Ps.map fU).map (s + ·) := by
        rw [PMF.map_comp]; congr 1; funext ω; dsimp; abel
      have hW_shift : Ps.map fW = (Ps.map fW').map (s + ·) := by
        rw [PMF.map_comp]
        refine pmf_map_congr_support' Ps fun ω hω ↦ ?_
        rw [PMF.support_fiberCond] at hω; have hSω : fS ω = s := hω.1
        dsimp [fW, fW']
        calc ω.1.1 + ω.2.1 = fS ω + (ω.1.2 + ω.2.2) := by
              have h0 : ω.1.2 + ω.1.2 = 0 := h2 _
              have h1 : ω.2.2 + ω.2.2 = 0 := h2 _
              dsimp [fS]; calc ω.1.1 + ω.2.1 =
                  ω.1.1 + ω.2.1 + (ω.1.2 + ω.1.2) + (ω.2.2 + ω.2.2) := by rw [h0, h1]; abel
                _ = _ := by abel
          _ = s + (ω.1.2 + ω.2.2) := by rw [hSω]
      rw [hm12, hm13, hU_shift, ruzsaDist_map_add_const_right, ruzsaDist_map_add_const_right] at h6
      have hdW' : ruzsaDist μ₂₀ (Ps.map fW) = ruzsaDist μ₂₀ (Ps.map fW') := by
        rw [hW_shift, ruzsaDist_map_add_const_right]
      rw [hdW'] at h6
      exact mul_le_mul_of_nonneg_left h6 ENNReal.toReal_nonneg
  have hsum_all := Finset.sum_le_sum fun s (_ : s ∈ Finset.univ) ↦ hfiber s
  have hlhs : (∑ s : G, (P.map fS s).toReal * k) = k := by
    rw [← Finset.sum_mul, (P.map fS).sum_toReal_eq_one, one_mul]
  have hmi_sum : ∀ (f g : (G × G) × (G × G) → G),
      (∑ s : G, if hs : P.map fS s ≠ 0 then
          (P.map fS s).toReal * pmfMutualInfo ((P.fiberCond fS s hs).map fun ω ↦ (f ω, g ω))
        else 0) = pmfCondMutualInfo (P.map fun ω ↦ (f ω, g ω, fS ω)) := fun f g ↦ by
    rw [pmfCondMutualInfo_eq_sum_fiberCond]
    have hsnd : (P.map fun ω ↦ (f ω, g ω, fS ω)).map (fun x ↦ x.2.2) = P.map fS := PMF.map_comp ..
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    by_cases hs : P.map fS s = 0
    · simp [hsnd, hs]
    · have hs' : (P.map fun ω ↦ (f ω, g ω, fS ω)).map (fun x ↦ x.2.2) s ≠ 0 := by
        rw [hsnd]; exact hs
      rw [dite_eq_left hs, dite_eq_left hs', hsnd,
        fiberCond_map_eq_map_fiberCond' P (fun ω ↦ (f ω, g ω, fS ω)) (fun x ↦ x.2.2) s hs,
        PMF.map_comp]; rfl
  have hd_sum : ∀ (ν μ : PMF G) (f : (G × G) × (G × G) → G),
      (∑ s : G, if hs : P.map fS s ≠ 0 then
          (P.map fS s).toReal * (ruzsaDist ν ((P.fiberCond fS s hs).map f) - ruzsaDist ν μ)
        else 0) = condRuzsaDistLeft ν (P.map fun ω ↦ (f ω, fS ω)) - ruzsaDist ν μ := by
    intro ν μ f
    have hsnd : (P.map fun ω ↦ (f ω, fS ω)).map Prod.snd = P.map fS := PMF.map_comp ..
    conv_rhs =>
      rw [condRuzsaDistLeft_def, ← one_mul (ruzsaDist ν μ), ← (P.map fS).sum_toReal_eq_one,
        Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    by_cases hs : P.map fS s = 0
    · simp [hsnd, hs]
    · have hs' : (P.map fun ω ↦ (f ω, fS ω)).map Prod.snd s ≠ 0 := by rw [hsnd]; exact hs
      rw [dite_eq_left hs, dite_eq_left hs', hsnd,
        fiberCond_map_eq_map_fiberCond' P (fun ω ↦ (f ω, fS ω)) Prod.snd s hs, PMF.map_comp]
      exact mul_sub (P.map fS s).toReal _ _
  have hsplit_rhs :
      (∑ s : G, if hs : P.map fS s ≠ 0 then
        (P.map fS s).toReal * (
          (1 + η / 3) * (
            pmfMutualInfo ((P.fiberCond fS s hs).map fun ω ↦ (fU ω, fV ω)) +
            pmfMutualInfo ((P.fiberCond fS s hs).map fun ω ↦ (fU ω, fW ω)) +
            pmfMutualInfo ((P.fiberCond fS s hs).map fun ω ↦ (fV ω, fW ω))) +
          (η / 3) * (
            (ruzsaDist μ₁₀ ((P.fiberCond fS s hs).map fU) - ruzsaDist μ₁₀ μ₁) +
            (ruzsaDist μ₁₀ ((P.fiberCond fS s hs).map fV) - ruzsaDist μ₁₀ μ₁) +
            (ruzsaDist μ₁₀ ((P.fiberCond fS s hs).map fW) - ruzsaDist μ₁₀ μ₁) +
            (ruzsaDist μ₂₀ ((P.fiberCond fS s hs).map fU) - ruzsaDist μ₂₀ μ₂) +
            (ruzsaDist μ₂₀ ((P.fiberCond fS s hs).map fV) - ruzsaDist μ₂₀ μ₂) +
            (ruzsaDist μ₂₀ ((P.fiberCond fS s hs).map fW') - ruzsaDist μ₂₀ μ₂)))
      else 0) =
      (1 + η / 3) * (
        pmfCondMutualInfo (P.map fun ω ↦ (fU ω, fV ω, fS ω)) +
        pmfCondMutualInfo (P.map fun ω ↦ (fU ω, fW ω, fS ω)) +
        pmfCondMutualInfo (P.map fun ω ↦ (fV ω, fW ω, fS ω))) +
      (η / 3) * (
        (condRuzsaDistLeft μ₁₀ (P.map fun ω ↦ (fU ω, fS ω)) - ruzsaDist μ₁₀ μ₁) +
        (condRuzsaDistLeft μ₁₀ (P.map fun ω ↦ (fV ω, fS ω)) - ruzsaDist μ₁₀ μ₁) +
        (condRuzsaDistLeft μ₁₀ (P.map fun ω ↦ (fW ω, fS ω)) - ruzsaDist μ₁₀ μ₁) +
        (condRuzsaDistLeft μ₂₀ (P.map fun ω ↦ (fU ω, fS ω)) - ruzsaDist μ₂₀ μ₂) +
        (condRuzsaDistLeft μ₂₀ (P.map fun ω ↦ (fV ω, fS ω)) - ruzsaDist μ₂₀ μ₂) +
        (condRuzsaDistLeft μ₂₀ (P.map fun ω ↦ (fW' ω, fS ω)) - ruzsaDist μ₂₀ μ₂)) := by
    rw [← hmi_sum fU fV, ← hmi_sum fU fW, ← hmi_sum fV fW,
      ← hd_sum μ₁₀ μ₁ fU, ← hd_sum μ₁₀ μ₁ fV, ← hd_sum μ₁₀ μ₁ fW,
      ← hd_sum μ₂₀ μ₂ fU, ← hd_sum μ₂₀ μ₂ fV, ← hd_sum μ₂₀ μ₂ fW']
    simp_rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    by_cases hs : P.map fS s = 0
    · simp [hs]
    · simp only [dite_eq_left hs]; ring
  rw [hlhs, hsplit_rhs] at hsum_all
  have hUU' : P.map (fun ω ↦ (fU ω, fU' ω)) = μU.prod μU := by
    change P.map (Prod.map (fun p : G × G ↦ p.1 + p.2) (fun p : G × G ↦ p.1 + p.2)) = μU.prod μU
    rw [pmf_prod_map_prodMap', ← pmfConvAdd_eq_map_prod]
  let eAdd : G × G ≃ G × G := ⟨fun p ↦ (p.1, p.1 + p.2), fun p ↦ (p.1, p.1 + p.2),
    fun ⟨a, b⟩ ↦ by ext <;> dsimp; rw [← add_assoc, h2, zero_add],
    fun ⟨a, b⟩ ↦ by ext <;> dsimp; rw [← add_assoc, h2, zero_add]⟩
  have hUS_H : pmfEntropyBase 2 (P.map fun ω ↦ (fU ω, fS ω)) = 2 * HU := by
    rw [show P.map (fun ω ↦ (fU ω, fS ω)) = (P.map fun ω ↦ (fU ω, fU' ω)).map eAdd by
      rw [PMF.map_comp]; congr 1; funext ω; exact Prod.ext rfl (by dsimp [fS, fU, fU', eAdd]; abel),
      pmfEntropyBase_two_map_equiv _ eAdd, hUU', pmfEntropyBase_two_prod]; ring
  let σ₂ : ((G × G) × (G × G)) ≃ ((G × G) × (G × G)) :=
    ⟨fun ω ↦ ((ω.1.1, ω.2.2), (ω.2.1, ω.1.2)), fun ω ↦ ((ω.1.1, ω.2.2), (ω.2.1, ω.1.2)),
      fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl, fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl⟩
  have hPσ₂ : P.map σ₂ = P := by
    ext ⟨⟨x₁, x₂⟩, ⟨y₁, y₂⟩⟩
    rw [pmf_map_apply_eq_of_equiv' P σ₂]
    simp only [P, σ₂, Equiv.coe_fn_symm_mk, PMF.prod_apply]; ring
  have hVS_law : P.map (fun ω ↦ (fV ω, fS ω)) = P.map (fun ω ↦ (fU ω, fS ω)) := by
    rw [show P.map (fun ω ↦ (fV ω, fS ω)) = (P.map σ₂).map fun ω ↦ (fU ω, fS ω) by
      rw [PMF.map_comp]; congr 1; funext ω; exact Prod.ext rfl (by dsimp [fS, fU, fV, σ₂]; abel),
      hPσ₂]
  let τtr : ((G × G) × (G × G)) ≃ ((G × G) × (G × G)) :=
    ⟨fun ω ↦ ((ω.1.1, ω.2.1), (ω.1.2, ω.2.2)), fun ω ↦ ((ω.1.1, ω.2.1), (ω.1.2, ω.2.2)),
      fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl, fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl⟩
  have hPτ : P.map τtr = (μ₁.prod μ₁).prod (μ₂.prod μ₂) := by
    ext ⟨⟨x₁, y₁⟩, ⟨x₂, y₂⟩⟩
    rw [pmf_map_apply_eq_of_equiv' P τtr]
    simp only [P, τtr, Equiv.coe_fn_symm_mk, PMF.prod_apply]; ring
  have hWW' : P.map (fun ω ↦ (fW ω, fW' ω)) = μW.prod μW' := by
    rw [show P.map (fun ω ↦ (fW ω, fW' ω)) =
      (P.map τtr).map (Prod.map (fun p : G × G ↦ p.1 + p.2) (fun p : G × G ↦ p.1 + p.2)) by
        rw [PMF.map_comp]; rfl, hPτ, pmf_prod_map_prodMap', ← pmfConvAdd_eq_map_prod,
      ← pmfConvAdd_eq_map_prod]
  have hWS_H : pmfEntropyBase 2 (P.map fun ω ↦ (fW ω, fS ω)) = HW + HW' := by
    rw [show P.map (fun ω ↦ (fW ω, fS ω)) = (P.map fun ω ↦ (fW ω, fW' ω)).map eAdd by
      rw [PMF.map_comp]; congr 1; funext ω; exact Prod.ext rfl (by dsimp [fS, fW, fW', eAdd]; abel),
      pmfEntropyBase_two_map_equiv _ eAdd, hWW', pmfEntropyBase_two_prod]
  have hW'S_H : pmfEntropyBase 2 (P.map fun ω ↦ (fW' ω, fS ω)) = HW + HW' := by
    rw [show P.map (fun ω ↦ (fW' ω, fS ω)) = ((P.map fun ω ↦ (fW ω, fW' ω)).map Prod.swap).map eAdd
      by rw [PMF.map_comp, PMF.map_comp]; congr 1; funext ω
         exact Prod.ext rfl (by dsimp [fS, fW, fW', eAdd]; abel),
      pmfEntropyBase_two_map_equiv _ eAdd,
      pmfEntropyBase_two_map_of_injective _ Prod.swap_injective,
      hWW', pmfEntropyBase_two_prod]
  have hU_law : (P.map fun ω ↦ (fU ω, fS ω)).map Prod.fst = μU := by
    rw [PMF.map_comp, show Prod.fst ∘ (fun ω ↦ (fU ω, fS ω)) = Prod.fst ∘ (fun ω ↦ (fU ω, fU' ω))
      from rfl, ← PMF.map_comp, hUU', pmf_prod_map_fst']
  have hW_law : (P.map fun ω ↦ (fW ω, fS ω)).map Prod.fst = μW := by
    rw [PMF.map_comp, show Prod.fst ∘ (fun ω ↦ (fW ω, fS ω)) = Prod.fst ∘ (fun ω ↦ (fW ω, fW' ω))
      from rfl, ← PMF.map_comp, hWW', pmf_prod_map_fst']
  have hW'_law : (P.map fun ω ↦ (fW' ω, fS ω)).map Prod.fst = μW' := by
    rw [PMF.map_comp, show Prod.fst ∘ (fun ω ↦ (fW' ω, fS ω)) = Prod.snd ∘ (fun ω ↦ (fW ω, fW' ω))
      from rfl, ← PMF.map_comp, hWW', pmf_prod_map_snd']
  have hU_snd : (P.map fun ω ↦ (fU ω, fS ω)).map Prod.snd = P.map fS := PMF.map_comp ..
  have hW_snd : (P.map fun ω ↦ (fW ω, fS ω)).map Prod.snd = P.map fS := PMF.map_comp ..
  have hW'_snd : (P.map fun ω ↦ (fW' ω, fS ω)).map Prod.snd = P.map fS := PMF.map_comp ..
  have hbd_U1 : condRuzsaDistLeft μ₁₀ (P.map fun ω ↦ (fU ω, fS ω)) - ruzsaDist μ₁₀ μ₁ ≤
      (HS - HU) / 2 + (HU - H₁) / 2 := by
    have h1 := condRuzsaDistLeft_sub_le μ₁₀ (P.map fun ω ↦ (fU ω, fS ω))
    have h2' := ruzsaDist_convAdd_sub_le μ₁₀ μ₁ μ₂
    rw [hU_law, pmfCondEnt_def, hUS_H, hU_snd] at h1; linarith
  have hbd_U2 : condRuzsaDistLeft μ₂₀ (P.map fun ω ↦ (fU ω, fS ω)) - ruzsaDist μ₂₀ μ₂ ≤
      (HS - HU) / 2 + (HU - H₂) / 2 := by
    have h1 := condRuzsaDistLeft_sub_le μ₂₀ (P.map fun ω ↦ (fU ω, fS ω))
    have h2' := ruzsaDist_convAdd_sub_le μ₂₀ μ₂ μ₁
    rw [pmfConvAdd_comm μ₂ μ₁] at h2'
    rw [hU_law, pmfCondEnt_def, hUS_H, hU_snd] at h1; linarith
  have hbd_W1 : condRuzsaDistLeft μ₁₀ (P.map fun ω ↦ (fW ω, fS ω)) - ruzsaDist μ₁₀ μ₁ ≤
      (HS - HW') / 2 + (HW - H₁) / 2 := by
    have h1 := condRuzsaDistLeft_sub_le μ₁₀ (P.map fun ω ↦ (fW ω, fS ω))
    have h2' := ruzsaDist_convAdd_sub_le μ₁₀ μ₁ μ₁
    rw [hW_law, pmfCondEnt_def, hWS_H, hW_snd] at h1; linarith
  have hbd_W2 : condRuzsaDistLeft μ₂₀ (P.map fun ω ↦ (fW' ω, fS ω)) - ruzsaDist μ₂₀ μ₂ ≤
      (HS - HW) / 2 + (HW' - H₂) / 2 := by
    have h1 := condRuzsaDistLeft_sub_le μ₂₀ (P.map fun ω ↦ (fW' ω, fS ω))
    have h2' := ruzsaDist_convAdd_sub_le μ₂₀ μ₂ μ₂
    rw [hW'_law, pmfCondEnt_def, hW'S_H, hW'_snd] at h1; linarith
  rw [hVS_law, hIVW_eq] at hsum_all
  have hk_le : k ≤ (1 + η / 3) * (2 * η * k + 2 * ((2 * η / (1 - η)) * k)) +
      η * ((1 + η) * k + k) := by
    have h1 : pmfCondMutualInfo (P.map fun ω ↦ (fU ω, fV ω, fS ω)) +
        pmfCondMutualInfo (P.map fun ω ↦ (fU ω, fW ω, fS ω)) +
        pmfCondMutualInfo (P.map fun ω ↦ (fU ω, fW ω, fS ω)) ≤
        2 * η * k + 2 * ((2 * η / (1 - η)) * k) :=
      (add_le_add (add_le_add hIUV_le hIUW_le) hIUW_le).trans_eq (by ring)
    have h2' : (condRuzsaDistLeft μ₁₀ (P.map fun ω ↦ (fU ω, fS ω)) - ruzsaDist μ₁₀ μ₁) +
        (condRuzsaDistLeft μ₁₀ (P.map fun ω ↦ (fU ω, fS ω)) - ruzsaDist μ₁₀ μ₁) +
        (condRuzsaDistLeft μ₁₀ (P.map fun ω ↦ (fW ω, fS ω)) - ruzsaDist μ₁₀ μ₁) +
        (condRuzsaDistLeft μ₂₀ (P.map fun ω ↦ (fU ω, fS ω)) - ruzsaDist μ₂₀ μ₂) +
        (condRuzsaDistLeft μ₂₀ (P.map fun ω ↦ (fU ω, fS ω)) - ruzsaDist μ₂₀ μ₂) +
        (condRuzsaDistLeft μ₂₀ (P.map fun ω ↦ (fW' ω, fS ω)) - ruzsaDist μ₂₀ μ₂) ≤
        3 * ((1 + η) * k + k) := by linarith
    have hm1 := mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ 1 + η / 3)
    have hm2 := mul_le_mul_of_nonneg_left h2' (by linarith : 0 ≤ η / 3)
    linarith
  have hk_nonneg : 0 ≤ k := ruzsaDist_nonneg μ₁ μ₂
  have hk_lt : (1 + η / 3) * (2 * η * k + 2 * ((2 * η / (1 - η)) * k)) +
      η * ((1 + η) * k + k) = (239 / 243 : ℝ) * k := by norm_num [η]; ring
  rw [hk_lt] at hk_le
  linarith

end FourCopyEndgame

/-! ### 4. Main Entropic Polynomial Freiman–Ruzsa theorems -/

section MainTheorems

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- **Entropic Polynomial Freiman–Ruzsa theorem over elementary abelian 2-groups (two-sided)**:
for any finite elementary abelian 2-group `G` (`∀ x : G, x + x = 0`) and any `μ₁, μ₂ : PMF G`,
there exists an additive subgroup `H ≤ G` such that
$$d(\mu_1, U_H) + d(\mu_2, U_H) \le 11\, d(\mu_1, \mu_2).$$ -/
theorem entropic_pfr_two_torsion (h2 : ∀ x : G, x + x = 0) (μ₁ μ₂ : PMF G) :
    ∃ H : AddSubgroup G,
      ruzsaDist μ₁ (uniformSubgroupPMF H) + ruzsaDist μ₂ (uniformSubgroupPMF H) ≤
        11 * ruzsaDist μ₁ μ₂ := by
  obtain ⟨ν₁, ν₂, hmin⟩ := exists_tauFunctional_minimizer μ₁ μ₂ (1 / 9)
  have hzero : ruzsaDist ν₁ ν₂ = 0 := ruzsaDist_eq_zero_of_tau_minimizer h2 hmin
  obtain ⟨H, a, b, rfl, rfl⟩ := (ruzsaDist_eq_zero_iff ν₁ ν₂).1 hzero
  have hcmp := hmin μ₂ μ₁
  rw [tauFunctional_def, tauFunctional_def, hzero, ruzsaDist_map_add_const_right,
    ruzsaDist_map_add_const_right, ruzsaDist_comm μ₂ μ₁] at hcmp
  exact ⟨H, by linarith⟩

/-- **Entropic Polynomial Freiman–Ruzsa theorem over elementary abelian 2-groups (one-sided)**:
for any finite elementary abelian 2-group `G` and any `μ₁, μ₂ : PMF G`, there exists an additive
subgroup `H ≤ G` such that $d(\mu_1, U_H) \le 6\, d(\mu_1, \mu_2)$. -/
theorem entropic_pfr_two_torsion_left (h2 : ∀ x : G, x + x = 0) (μ₁ μ₂ : PMF G) :
    ∃ H : AddSubgroup G, ruzsaDist μ₁ (uniformSubgroupPMF H) ≤ 6 * ruzsaDist μ₁ μ₂ := by
  obtain ⟨H, hH⟩ := entropic_pfr_two_torsion h2 μ₁ μ₂
  have htri := ruzsaDist_triangle μ₁ μ₂ (uniformSubgroupPMF H)
  exact ⟨H, by linarith⟩

/-- **Entropic PFR over finite $\mathbb{F}_2$-vector spaces**: for any finite `ZMod 2`-vector
space `V` and any `μ₁, μ₂ : PMF V`, there exists a `ZMod 2`-subspace `H ≤ V` such that
$d(\mu_1, U_H) \le 6\, d(\mu_1, \mu_2)$. -/
theorem entropic_pfr_zmod_two_module {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V]
    (μ₁ μ₂ : PMF V) :
    ∃ H : Submodule (ZMod 2) V,
      ruzsaDist μ₁ (uniformSubgroupPMF H.toAddSubgroup) ≤ 6 * ruzsaDist μ₁ μ₂ := by
  have h2 : ∀ x : V, x + x = 0 := fun x ↦ by
    calc x + x = (1 : ZMod 2) • x + (1 : ZMod 2) • x := by simp
      _ = ((1 : ZMod 2) + 1) • x := (add_smul _ _ _).symm
      _ = (0 : ZMod 2) • x := by rfl
      _ = 0 := zero_smul _ _
  obtain ⟨H, hH⟩ := entropic_pfr_two_torsion_left h2 μ₁ μ₂
  let H' : Submodule (ZMod 2) V :=
    { H with
      smul_mem' := fun c x hx ↦ by
        fin_cases c
        · change (0 : ZMod 2) • x ∈ H; rw [zero_smul]; exact H.zero_mem
        · change (1 : ZMod 2) • x ∈ H; rw [one_smul]; exact hx }
  exact ⟨H', hH⟩

/-- **Entropic PFR on $\mathbb{F}_2^\iota$**: for any finite index type `ι` and any
`μ₁, μ₂ : PMF (ι → ZMod 2)`, there exists a `ZMod 2`-subspace `H ≤ (ι → ZMod 2)` such that
$d(\mu_1, U_H) \le 6\, d(\mu_1, \mu_2)$. -/
theorem entropic_pfr_zmod_two {ι : Type*} [Fintype ι] [DecidableEq ι] (μ₁ μ₂ : PMF (ι → ZMod 2)) :
    ∃ H : Submodule (ZMod 2) (ι → ZMod 2),
      ruzsaDist μ₁ (uniformSubgroupPMF H.toAddSubgroup) ≤ 6 * ruzsaDist μ₁ μ₂ :=
  entropic_pfr_zmod_two_module μ₁ μ₂

end MainTheorems

/-! ### 5. Concrete non-vacuity witness on `Fin 2 → ZMod 2` -/

section Witnesses

/-- Concrete non-vacuity witness for `entropic_pfr_zmod_two` on `Fin 2 → ZMod 2` with a pair of
non-degenerate distributions having strictly positive entropic Ruzsa distance. -/
theorem exists_entropic_pfr_fin_two_witness :
    ∃ (μ₁ μ₂ : PMF (Fin 2 → ZMod 2)) (H : Submodule (ZMod 2) (Fin 2 → ZMod 2)),
      0 < ruzsaDist μ₁ μ₂ ∧
        ruzsaDist μ₁ (uniformSubgroupPMF H.toAddSubgroup) ≤ 6 * ruzsaDist μ₁ μ₂ := by
  let μ₁ : PMF (Fin 2 → ZMod 2) := PMF.pure 0
  let μ₂ : PMF (Fin 2 → ZMod 2) := PMF.uniformFintype (Fin 2 → ZMod 2)
  have hpos : 0 < ruzsaDist μ₁ μ₂ := by
    have hconv : pmfConvSub μ₁ μ₂ = μ₂ := by
      ext z; rw [pmfConvSub_apply, Finset.sum_eq_single (0 : Fin 2 → ZMod 2)
        (fun _ _ hx ↦ by simp [μ₁, PMF.pure_apply, hx]) (by simp)]
      simp [μ₁, μ₂, PMF.pure_apply, PMF.uniformFintype_apply]
    rw [ruzsaDist_def, hconv, pmfEntropyBase_pure, pmfEntropyBase_two_uniformFintype]
    have hcard : Fintype.card (Fin 2 → ZMod 2) = 4 := by
      simp [Fintype.card_pi, ZMod.card]
    rw [hcard, Nat.cast_ofNat, show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.logb_pow,
      Real.logb_self_eq_one one_lt_two]; norm_num
  obtain ⟨H, hH⟩ := entropic_pfr_zmod_two μ₁ μ₂
  exact ⟨μ₁, μ₂, H, hpos, hH⟩

end Witnesses

end Additive

end
