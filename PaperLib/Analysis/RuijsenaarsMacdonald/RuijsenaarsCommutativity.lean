/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.RuijsenaarsMacdonald.RuijsenaarsElliptic

import Mathlib.Analysis.Complex.Liouville

/-!
# Commutativity of Ruijsenaars Difference Operators

This module establishes the trigonometric (`RuijsenaarsMacdonald.ruijsenaarsCommSum_eq_neg_sin`) and
rational
(`RuijsenaarsMacdonald.ruijsenaarsCommSum_eq_neg_id`) Ruijsenaars commutativity identities, combines
them with
the elliptic identity `RuijsenaarsMacdonald.ruijsenaarsCommSum_eq_neg_jacobiOddTheta` and
`Complex.IsHirotaEntire.classification` to obtain the general theorem
`RuijsenaarsMacdonald.ruijsenaarsCommSum_eq_neg` for every nonzero entire solution of Hirota's
three-term
addition equation, and deduces the multiplicative trigonometric identity
`RuijsenaarsMacdonald.ruijsenaarsCommSum_trig`.

## Main declarations

* `RuijsenaarsMacdonald.ruijsenaarsCommSum_eq_neg_sin`,
  `RuijsenaarsMacdonald.ruijsenaarsCommSum_eq_neg_id`:
  trigonometric and rational Ruijsenaars commutativity identities.
* `RuijsenaarsMacdonald.ruijsenaarsCommSum_eq_neg`: general commutativity identity for an arbitrary
  `Complex.IsHirotaEntire` function.
* `RuijsenaarsMacdonald.ruijsenaarsCommSum_trig`: multiplicative trigonometric commutativity
  identity in
  variables $z_1, \dots, z_m$ and parameters $q, t \in \mathbb{C}^\times$.

## References

* Masatoshi Noumi, Ayako Sano, *An infinite family of higher-order difference operators that
  commute with Ruijsenaars operators of type A*, arXiv:2012.03135 (2021) (source licensed under
  CC BY 4.0).
-/

@[expose] public section

open Filter Topology
open scoped BigOperators Real

namespace RuijsenaarsMacdonald

/-! ### 1. Shared Limit Helper for Asymptotic Cases -/

section LimitInfra

private lemma tendsto_commSum_update_of_tendsto_commRatio {f : ℂ → ℂ}
    (hf_neg : ∀ w, f (-w) = -f w) {n p : ℕ} (hp0 : 0 < p) (x : Fin (n + 2) → ℂ) (κ' δ' : ℂ)
    {l : Filter ℂ}
    (hl : ∀ c κ₁ δ₁, Tendsto (fun u : ℂ ↦ commRatio f (u + c) κ₁ δ₁) l (𝓝 1)) :
    Tendsto (fun u ↦ ruijsenaarsCommSum f p (Function.update x 0 u) κ' δ') l
      (𝓝 (ruijsenaarsCommSum f (p - 1) (x ∘ Fin.succ) κ' δ' +
        ruijsenaarsCommSum f p (x ∘ Fin.succ) κ' δ')) := by
  classical
  let P := (Finset.univ : Finset (Fin (n + 2))).powersetCard p
  have hsplit (u : ℂ) :
      ruijsenaarsCommSum f p (Function.update x 0 u) κ' δ' =
        ∑ I ∈ P.filter (fun I ↦ 0 ∈ I),
          ∏ a ∈ I, ∏ b ∈ Finset.univ \ I,
            commRatio f (Function.update x 0 u a - Function.update x 0 u b) κ' δ' +
        ∑ I ∈ P.filter (fun I ↦ 0 ∉ I),
          ∏ a ∈ I, ∏ b ∈ Finset.univ \ I,
            commRatio f (Function.update x 0 u a - Function.update x 0 u b) κ' δ' := by
    rw [ruijsenaarsCommSum_eq_sum_commRatio,
      ← Finset.sum_filter_add_sum_filter_not P (fun I ↦ 0 ∈ I)]
  have h1_lim :
      Tendsto (fun u ↦ ∑ I ∈ P.filter (fun I ↦ 0 ∈ I),
          ∏ a ∈ I, ∏ b ∈ Finset.univ \ I,
            commRatio f (Function.update x 0 u a - Function.update x 0 u b) κ' δ')
        l (𝓝 (ruijsenaarsCommSum f (p - 1) (x ∘ Fin.succ) κ' δ')) := by
    let P₁ := (Finset.univ : Finset (Fin (n + 1))).powersetCard (p - 1)
    have hbij : ∀ u : ℂ,
        ∑ I ∈ P.filter (fun I ↦ 0 ∈ I),
          ∏ a ∈ I, ∏ b ∈ Finset.univ \ I,
            commRatio f (Function.update x 0 u a - Function.update x 0 u b) κ' δ' =
        ∑ S ∈ P₁,
          (∏ b ∈ Finset.univ \ S, commRatio f (u - x b.succ) κ' δ') *
            (∏ a ∈ S, ∏ b ∈ Finset.univ \ S, commRatio f (x a.succ - x b.succ) κ' δ') := by
      intro u; symm
      refine Finset.sum_bij (fun S _ ↦ insert 0 (S.image Fin.succ)) ?_ ?_ ?_ ?_
      · intro S hS
        rw [Finset.mem_powersetCard] at hS
        have h0S : (0 : Fin (n + 2)) ∉ S.image Fin.succ := by
          simp only [Finset.mem_image, not_exists, not_and]; intro a _; exact Fin.succ_ne_zero a
        simp only [P, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and,
          Finset.mem_insert, true_or, and_true]
        rw [Finset.card_insert_of_notMem h0S,
          Finset.card_image_of_injective _ (@Fin.succ_injective (n + 1)), hS.2]; omega
      · intro S₁ _ S₂ _ h
        have h01 : (0 : Fin (n + 2)) ∉ S₁.image Fin.succ := by
          simp only [Finset.mem_image, not_exists, not_and]; intro a _; exact Fin.succ_ne_zero a
        have h02 : (0 : Fin (n + 2)) ∉ S₂.image Fin.succ := by
          simp only [Finset.mem_image, not_exists, not_and]; intro a _; exact Fin.succ_ne_zero a
        have h' := congrArg (fun T ↦ T.erase 0) h
        simp only [Finset.erase_insert h01, Finset.erase_insert h02] at h'
        exact Finset.image_injective (@Fin.succ_injective (n + 1)) h'
      · intro I hI
        simp only [P, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ,
          true_and] at hI
        let S : Finset (Fin (n + 1)) := Finset.univ.filter (fun s ↦ s.succ ∈ I.erase 0)
        have hSe : S.image Fin.succ = I.erase 0 := by
          ext k
          simp only [S, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_erase]
          refine ⟨by rintro ⟨s, ⟨hs0, hsI⟩, rfl⟩; exact ⟨hs0, hsI⟩, fun ⟨hk0, hkI⟩ ↦ ?_⟩
          exact ⟨k.pred hk0, ⟨by simpa using hk0, by simpa using hkI⟩, Fin.succ_pred k hk0⟩
        refine ⟨S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩,
          by rw [hSe, Finset.insert_erase hI.2]⟩
        have hc := congrArg Finset.card hSe
        rw [Finset.card_image_of_injective _ (@Fin.succ_injective (n + 1)),
          Finset.card_erase_of_mem hI.2, hI.1] at hc
        exact hc
      · intro S _
        have h0S : (0 : Fin (n + 2)) ∉ S.image Fin.succ := by
          simp only [Finset.mem_image, not_exists, not_and]; intro a _; exact Fin.succ_ne_zero a
        have hcomp : Finset.univ \ insert 0 (S.image Fin.succ) =
            (Finset.univ \ S).image Fin.succ := by
          ext k; by_cases hk0 : k = 0
          · subst hk0; simp
          · rw [← Fin.succ_pred k hk0]
            simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
              Finset.mem_image, Fin.succ_ne_zero, false_or]
            constructor
            · intro h; refine ⟨k.pred hk0, fun hmem ↦ h ⟨k.pred hk0, hmem, rfl⟩, rfl⟩
            · rintro ⟨a, ha, heq⟩ ⟨b, hb, hbeq⟩
              exact ha ((@Fin.succ_injective (n + 1)) (hbeq.trans heq.symm) ▸ hb)
        rw [hcomp, Finset.prod_insert h0S]
        have hprod1 : (∏ b ∈ (Finset.univ \ S).image Fin.succ,
            commRatio f (Function.update x 0 u 0 - Function.update x 0 u b) κ' δ') =
            ∏ b ∈ Finset.univ \ S, commRatio f (u - x b.succ) κ' δ' := by
          rw [Finset.prod_image (fun a _ b _ h ↦ (@Fin.succ_injective (n + 1)) h)]
          exact Finset.prod_congr rfl fun b _ ↦ by simp [Fin.succ_ne_zero]
        have hprod2 : (∏ a ∈ S.image Fin.succ, ∏ b ∈ (Finset.univ \ S).image Fin.succ,
            commRatio f (Function.update x 0 u a - Function.update x 0 u b) κ' δ') =
            ∏ a ∈ S, ∏ b ∈ Finset.univ \ S, commRatio f (x a.succ - x b.succ) κ' δ' := by
          rw [Finset.prod_image (fun a _ b _ h ↦ (@Fin.succ_injective (n + 1)) h)]
          refine Finset.prod_congr rfl fun a _ ↦ ?_
          rw [Finset.prod_image (fun c _ d _ h ↦ (@Fin.succ_injective (n + 1)) h)]
          exact Finset.prod_congr rfl fun b _ ↦ by simp [Fin.succ_ne_zero]
        rw [hprod1, hprod2]
    simp_rw [hbij]; rw [ruijsenaarsCommSum_eq_sum_commRatio]
    refine tendsto_finsetSum _ fun S _ ↦ ?_
    have hp : Tendsto (fun u ↦ ∏ b ∈ Finset.univ \ S,
        commRatio f (u - x b.succ) κ' δ') l (𝓝 1) := by
      convert tendsto_finsetProd (Finset.univ \ S) fun b _ ↦
        (hl (-x b.succ) κ' δ').congr (fun u ↦ by rw [← sub_eq_add_neg])
      simp
    simpa using hp.mul tendsto_const_nhds
  have h2_lim :
      Tendsto (fun u ↦ ∑ I ∈ P.filter (fun I ↦ 0 ∉ I),
          ∏ a ∈ I, ∏ b ∈ Finset.univ \ I,
            commRatio f (Function.update x 0 u a - Function.update x 0 u b) κ' δ')
        l (𝓝 (ruijsenaarsCommSum f p (x ∘ Fin.succ) κ' δ')) := by
    let P₂ := (Finset.univ : Finset (Fin (n + 1))).powersetCard p
    have hbij : ∀ u : ℂ,
        ∑ I ∈ P.filter (fun I ↦ 0 ∉ I),
          ∏ a ∈ I, ∏ b ∈ Finset.univ \ I,
            commRatio f (Function.update x 0 u a - Function.update x 0 u b) κ' δ' =
        ∑ T ∈ P₂,
          (∏ a ∈ T, commRatio f (x a.succ - u) κ' δ') *
            (∏ a ∈ T, ∏ b ∈ Finset.univ \ T, commRatio f (x a.succ - x b.succ) κ' δ') := by
      intro u; symm
      refine Finset.sum_bij (fun T _ ↦ T.image Fin.succ) ?_ ?_ ?_ ?_
      · intro T hT
        rw [Finset.mem_powersetCard] at hT
        simp only [P, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and,
          Finset.mem_image, not_exists, not_and]
        exact ⟨by rw [Finset.card_image_of_injective _ (@Fin.succ_injective (n + 1)), hT.2],
          fun a _ ↦ Fin.succ_ne_zero a⟩
      · intro T₁ _ T₂ _ h; exact Finset.image_injective (@Fin.succ_injective (n + 1)) h
      · intro I hI
        simp only [P, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ,
          true_and] at hI
        let T : Finset (Fin (n + 1)) := Finset.univ.filter (fun s ↦ s.succ ∈ I)
        have hTe : T.image Fin.succ = I := by
          ext k; simp only [T, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨by rintro ⟨s, hs, rfl⟩; exact hs, fun hkI ↦ ?_⟩
          have hk0 : k ≠ 0 := fun h ↦ hI.2 (h ▸ hkI)
          exact ⟨k.pred hk0, by simpa using hkI, Fin.succ_pred k hk0⟩
        refine ⟨T, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩, hTe⟩
        have hc := congrArg Finset.card hTe
        rw [Finset.card_image_of_injective _ (@Fin.succ_injective (n + 1)), hI.1] at hc; exact hc
      · intro T _
        have h0Tc : (0 : Fin (n + 2)) ∉ (Finset.univ \ T).image Fin.succ := by
          simp only [Finset.mem_image, not_exists, not_and]; intro a _; exact Fin.succ_ne_zero a
        have hcomp : Finset.univ \ T.image Fin.succ =
            insert 0 ((Finset.univ \ T).image Fin.succ) := by
          ext k; by_cases hk0 : k = 0
          · subst hk0; simp [Fin.succ_ne_zero]
          · rw [← Fin.succ_pred k hk0]
            simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_image,
              Finset.mem_insert, Fin.succ_ne_zero]
            constructor
            · intro h; exact Or.inr ⟨k.pred hk0, fun hmem ↦ h ⟨k.pred hk0, hmem, rfl⟩, rfl⟩
            · rintro (h0 | ⟨a, ha, heq⟩) ⟨b, hb, hbeq⟩
              · exact False.elim h0
              · exact ha ((@Fin.succ_injective (n + 1)) (hbeq.trans heq.symm) ▸ hb)
        rw [hcomp, Finset.prod_image (fun a _ b _ h ↦ (@Fin.succ_injective (n + 1)) h)]
        simp_rw [Finset.prod_insert h0Tc, Finset.prod_mul_distrib]
        have hprod1 : (∏ a ∈ T,
            commRatio f (Function.update x 0 u a.succ - Function.update x 0 u 0) κ' δ') =
            ∏ a ∈ T, commRatio f (x a.succ - u) κ' δ' :=
          Finset.prod_congr rfl fun s _ ↦ by simp [Fin.succ_ne_zero]
        have hprod2 : (∏ a ∈ T, ∏ b ∈ (Finset.univ \ T).image Fin.succ,
            commRatio f (Function.update x 0 u a.succ - Function.update x 0 u b) κ' δ') =
            ∏ a ∈ T, ∏ b ∈ Finset.univ \ T, commRatio f (x a.succ - x b.succ) κ' δ' := by
          refine Finset.prod_congr rfl fun a _ ↦ ?_
          rw [Finset.prod_image (fun c _ d _ h ↦ (@Fin.succ_injective (n + 1)) h)]
          exact Finset.prod_congr rfl fun b _ ↦ by simp [Fin.succ_ne_zero]
        rw [hprod1, hprod2]
    simp_rw [hbij]; rw [ruijsenaarsCommSum_eq_sum_commRatio]
    refine tendsto_finsetSum _ fun T _ ↦ ?_
    have hp : Tendsto (fun u ↦ ∏ a ∈ T, commRatio f (x a.succ - u) κ' δ') l (𝓝 1) := by
      convert tendsto_finsetProd T fun a _ ↦
        (hl (-x a.succ) (-κ') (-δ')).congr (fun u ↦ by
          rw [← commRatio_neg hf_neg, show -(u + -x a.succ) = x a.succ - u by ring])
      simp
    simpa using hp.mul tendsto_const_nhds
  simpa only [hsplit] using h1_lim.add h2_lim

end LimitInfra

/-! ### 2. Trigonometric and Rational Cases -/

section TrigAndRational

private lemma tendsto_sin_div_sin_im_top (a b : ℂ) :
    Tendsto (fun z : ℂ ↦ Complex.sin (z + a) / Complex.sin (z + b))
      (comap Complex.im atTop) (𝓝 (Complex.exp ((b - a) * Complex.I))) := by
  have hsin_eq (w : ℂ) :
      Complex.sin w =
        Complex.exp (-w * Complex.I) * (1 - Complex.exp (2 * w * Complex.I)) * Complex.I / 2 := by
    calc Complex.sin w
        = (Complex.exp (-w * Complex.I) - Complex.exp (w * Complex.I)) * Complex.I / 2 := rfl
      _ = Complex.exp (-w * Complex.I) * (1 - Complex.exp (2 * w * Complex.I)) *
            Complex.I / 2 := by
          rw [mul_sub, mul_one, ← Complex.exp_add,
            show -w * Complex.I + 2 * w * Complex.I = w * Complex.I by ring]
  have hlim (c : ℂ) :
      Tendsto (fun z : ℂ ↦ 1 - Complex.exp (2 * (z + c) * Complex.I))
        (comap Complex.im atTop) (𝓝 1) := by
    have hexp0 :
        Tendsto (fun z : ℂ ↦ Complex.exp (2 * (z + c) * Complex.I))
          (comap Complex.im atTop) (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have him : Tendsto Complex.im (comap Complex.im atTop) atTop := tendsto_comap
      have hre : Tendsto (fun z : ℂ ↦ -2 * (z.im + c.im)) (comap Complex.im atTop) atBot :=
        (him.atTop_add tendsto_const_nhds).const_mul_atTop_of_neg (by norm_num)
      refine (Real.tendsto_exp_atBot.comp hre).congr fun z ↦ ?_
      rw [Complex.norm_exp, Function.comp_apply]; congr 1; simp
    simpa using tendsto_const_nhds.sub hexp0
  have hq :
      Tendsto (fun z : ℂ ↦
          Complex.exp ((b - a) * Complex.I) *
            ((1 - Complex.exp (2 * (z + a) * Complex.I)) /
              (1 - Complex.exp (2 * (z + b) * Complex.I))))
        (comap Complex.im atTop) (𝓝 (Complex.exp ((b - a) * Complex.I))) := by
    simpa using tendsto_const_nhds.mul ((hlim a).div (hlim b) one_ne_zero)
  refine hq.congr fun z ↦ ?_
  rw [hsin_eq (z + a), hsin_eq (z + b)]
  have hexp_ratio :
      Complex.exp (-(z + a) * Complex.I) / Complex.exp (-(z + b) * Complex.I) =
        Complex.exp ((b - a) * Complex.I) := by
    rw [← Complex.exp_sub]; congr 1; ring
  have h2I : (Complex.I / 2 : ℂ) ≠ 0 := div_ne_zero Complex.I_ne_zero two_ne_zero
  calc Complex.exp ((b - a) * Complex.I) *
        ((1 - Complex.exp (2 * (z + a) * Complex.I)) /
          (1 - Complex.exp (2 * (z + b) * Complex.I)))
      = (Complex.exp (-(z + a) * Complex.I) / Complex.exp (-(z + b) * Complex.I)) *
          ((1 - Complex.exp (2 * (z + a) * Complex.I)) /
            (1 - Complex.exp (2 * (z + b) * Complex.I))) := by rw [hexp_ratio]
    _ = (Complex.exp (-(z + a) * Complex.I) * (1 - Complex.exp (2 * (z + a) * Complex.I)) *
            Complex.I / 2) /
          (Complex.exp (-(z + b) * Complex.I) * (1 - Complex.exp (2 * (z + b) * Complex.I)) *
            Complex.I / 2) := by
        rw [div_mul_div_comm]; field_simp [h2I]

private lemma tendsto_commRatio_sin_im_top (c κ δ : ℂ) :
    Tendsto (fun z : ℂ ↦ commRatio Complex.sin (z + c) κ δ) (comap Complex.im atTop) (𝓝 1) := by
  have h1 := tendsto_sin_div_sin_im_top (c + κ) c
  have h2 := tendsto_sin_div_sin_im_top (c + δ - κ) (c + δ)
  have hprod : Tendsto (fun z : ℂ ↦
      (Complex.sin (z + (c + κ)) / Complex.sin (z + c)) *
        (Complex.sin (z + (c + δ - κ)) / Complex.sin (z + (c + δ))))
      (comap Complex.im atTop)
      (𝓝 (Complex.exp ((c - (c + κ)) * Complex.I) *
        Complex.exp (((c + δ) - (c + δ - κ)) * Complex.I))) := h1.mul h2
  have hexp1 : Complex.exp ((c - (c + κ)) * Complex.I) *
      Complex.exp (((c + δ) - (c + δ - κ)) * Complex.I) = 1 := by
    rw [← Complex.exp_add, show (c - (c + κ)) * Complex.I +
      ((c + δ) - (c + δ - κ)) * Complex.I = 0 by ring, Complex.exp_zero]
  rw [hexp1] at hprod
  refine hprod.congr fun z ↦ ?_
  rw [commRatio_def]; simp only [add_assoc, add_sub_assoc]; ring

private lemma tendsto_commRatio_sin_im_bot (c κ δ : ℂ) :
    Tendsto (fun z : ℂ ↦ commRatio Complex.sin (z + c) κ δ) (comap Complex.im atBot) (𝓝 1) := by
  have hneg : Tendsto (fun z : ℂ ↦ -z) (comap Complex.im atBot) (comap Complex.im atTop) :=
    tendsto_comap_iff.mpr
      ((Filter.tendsto_neg_atBot_atTop.comp
        (tendsto_comap : Tendsto Complex.im (comap Complex.im atBot) atBot)).congr
        fun z ↦ (Complex.neg_im z).symm)
  have h := (tendsto_commRatio_sin_im_top (-c) (-κ) (-δ)).comp hneg
  refine h.congr fun z ↦ ?_
  simp only [Function.comp_apply, show -z + -c = -(z + c) by ring,
    commRatio_neg Complex.sin_neg, neg_neg]

private lemma eq_zero_of_periodic_pi_tendsto_im {H : ℂ → ℂ} (hH : Differentiable ℂ H)
    (hper : Function.Periodic H π)
    (htop : Tendsto H (comap Complex.im atTop) (𝓝 0))
    (hbot : Tendsto H (comap Complex.im atBot) (𝓝 0)) (u : ℂ) : H u = 0 := by
  have hne_top : (comap Complex.im atTop).NeBot := Filter.comap_neBot fun t ht ↦ by
    obtain ⟨M, hM⟩ := Filter.mem_atTop_sets.mp ht
    exact ⟨(M : ℂ) * Complex.I, by simpa using hM M le_rfl⟩
  obtain ⟨s₁, hs₁, htop_b⟩ := (htop.eventually (Metric.ball_mem_nhds 0 one_pos)).exists_mem
  obtain ⟨t₁, ht₁, hM₁⟩ := mem_comap.mp hs₁
  obtain ⟨M₁', hM₁'⟩ := mem_atTop_sets.mp ht₁
  obtain ⟨s₂, hs₂, hbot_b⟩ := (hbot.eventually (Metric.ball_mem_nhds 0 one_pos)).exists_mem
  obtain ⟨t₂, ht₂, hM₂⟩ := mem_comap.mp hs₂
  obtain ⟨M₂', hM₂'⟩ := mem_atBot_sets.mp ht₂
  let M : ℝ := max (max M₁' (-M₂')) 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let K : Set ℂ := {z : ℂ | z.re ∈ Set.Icc 0 π ∧ z.im ∈ Set.Icc (-M) M}
  have hK_closed : IsClosed K :=
    (isClosed_Icc.preimage Complex.continuous_re).inter
      (isClosed_Icc.preimage Complex.continuous_im)
  have hK_bdd : Bornology.IsBounded K := (Metric.isBounded_iff_subset_closedBall 0).2
    ⟨π + M, fun z hz ↦ by
      simp only [Metric.mem_closedBall, dist_zero_right]
      have h1 : ‖(z.re : ℂ)‖ ≤ π := by
        simpa [Complex.norm_real, Real.norm_of_nonneg hz.1.1] using hz.1.2
      have h2 : ‖(z.im : ℂ) * Complex.I‖ ≤ M := by
        simpa [norm_mul, Complex.norm_real] using abs_le.mpr hz.2
      calc ‖z‖ = ‖(z.re : ℂ) + (z.im : ℂ) * Complex.I‖ := by rw [Complex.re_add_im]
        _ ≤ ‖(z.re : ℂ)‖ + ‖(z.im : ℂ) * Complex.I‖ := norm_add_le _ _
        _ ≤ π + M := add_le_add h1 h2⟩
  have hK_compact : IsCompact K := Metric.isCompact_of_isClosed_isBounded hK_closed hK_bdd
  obtain ⟨C₀, hC₀⟩ := (hK_compact.image hH.continuous).isBounded.exists_norm_le
  have hbound : ∀ z : ℂ, ‖H z‖ ≤ max 1 C₀ := fun z ↦ by
    by_cases hhi : M ≤ z.im
    · have hz1 : z ∈ s₁ := hM₁ (hM₁' z.im (le_trans (le_trans (le_max_left _ _)
        (le_max_left _ _)) hhi))
      have hz1' : ‖H z‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using htop_b z hz1
      exact le_trans hz1'.le (le_max_left _ _)
    · by_cases hlo : z.im ≤ -M
      · have hz2 : z ∈ s₂ := hM₂ (hM₂' z.im (by
          have := le_max_right M₁' (-M₂')
          have := le_max_left (max M₁' (-M₂')) 1
          linarith))
        have hz2' : ‖H z‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hbot_b z hz2
        exact le_trans hz2'.le (le_max_left _ _)
      · push Not at hhi hlo
        let n : ℤ := ⌊z.re / π⌋
        let z' : ℂ := z + ((-n : ℤ) : ℂ) * π
        have hz'K : z' ∈ K := by
          refine ⟨⟨?_, ?_⟩, ?_⟩
          · have hfl : (n : ℝ) * π ≤ z.re :=
              (le_div_iff₀ Real.pi_pos).mp (Int.floor_le (z.re / π))
            simp only [z', Complex.add_re, Complex.mul_re, Complex.ofReal_re,
              Complex.ofReal_im, mul_zero, sub_zero, Int.cast_neg, Complex.neg_re,
              Complex.intCast_re]
            linarith
          · have hfl : z.re < ((n : ℝ) + 1) * π :=
              (div_lt_iff₀ Real.pi_pos).mp (Int.lt_floor_add_one (z.re / π))
            simp only [z', Complex.add_re, Complex.mul_re, Complex.ofReal_re,
              Complex.ofReal_im, mul_zero, sub_zero, Int.cast_neg, Complex.neg_re,
              Complex.intCast_re]
            linarith
          · simp only [z', Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.ofReal_im,
              Complex.intCast_im, Complex.ofReal_re, mul_zero, zero_mul, add_zero]
            exact ⟨hlo.le, hhi.le⟩
        have hHz : H z' = H z := by simpa [z'] using hper.int_mul (-n) z
        rw [← hHz]
        exact le_trans (hC₀ _ ⟨z', hz'K, rfl⟩) (le_max_right _ _)
  have hconst : ∀ z : ℂ, H z = H 0 := fun z ↦
    hH.apply_eq_apply_of_bounded (Metric.isBounded_iff_subset_closedBall 0 |>.mpr
      ⟨max 1 C₀, fun w hw ↦ by rcases hw with ⟨z', rfl⟩; simpa using hbound z'⟩) z 0
  have ht0 : Tendsto (fun _ : ℂ ↦ H 0) (comap Complex.im atTop) (𝓝 (H 0)) := tendsto_const_nhds
  rw [hconst u]
  exact tendsto_nhds_unique (ht0.congr fun z ↦ (hconst z).symm) htop

private lemma sin_commSum_eq_of_good (m : ℕ) :
    ∀ p : ℕ, ∀ x : Fin m → ℂ, ∀ κ δ : ℂ,
      Complex.sin δ ≠ 0 → Complex.sin (2 * δ) ≠ 0 →
      GoodX m Complex.sin x δ →
      ruijsenaarsCommSum Complex.sin p x κ δ =
        ruijsenaarsCommSum Complex.sin p x (-κ) (-δ) := by
  classical
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro p x κ δ hδ h2δ hx
    rcases eq_or_ne p 0 with rfl | hp0
    · simp
    rcases le_or_gt m p with hmp | hpm
    · rcases eq_or_lt_of_le hmp with rfl | hlt
      · rw [ruijsenaarsCommSum_card, ruijsenaarsCommSum_card]
      · rw [ruijsenaarsCommSum_gt _ hlt, ruijsenaarsCommSum_gt _ hlt]
    rcases m with _ | _ | n
    · omega
    · omega
    have hsin_per : ∀ w ∈ AddSubgroup.zmultiples (π : ℂ), ∀ z κ' δ',
        commRatio Complex.sin (z + w) κ' δ' = commRatio Complex.sin z κ' δ' := by
      intro w hw z κ' δ'
      obtain ⟨k, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hw
      have hp : Function.Periodic (fun u ↦ commRatio Complex.sin u κ' δ') π := fun u ↦ by
        dsimp only; rw [commRatio_def, commRatio_def,
          show u + (π : ℂ) + κ' = (u + κ') + π by ring,
          show u + (π : ℂ) + δ' - κ' = (u + δ' - κ') + π by ring,
          show u + (π : ℂ) + δ' = (u + δ') + π by ring,
          Complex.sin_add_pi, Complex.sin_add_pi, Complex.sin_add_pi, Complex.sin_add_pi]
        ring
      simpa [zsmul_eq_mul, add_comm] using hp.int_mul k z
    obtain ⟨H, hH_diff, hH_per, hHG⟩ := exists_entire_periodic_commDiff (Nat.pos_of_ne_zero hp0)
      (AddSubgroup.zmultiples (π : ℂ)) Complex.differentiable_sin Complex.sin_zero
      (by simp [Complex.deriv_sin]) Complex.sin_neg
      (fun z ↦ by
        rw [Complex.sin_eq_zero_iff, AddSubgroup.mem_zmultiples_iff]
        exact ⟨fun ⟨k, hk⟩ ↦ ⟨k, by simp [zsmul_eq_mul, hk]⟩,
          fun ⟨k, hk⟩ ↦ ⟨k, by simp [zsmul_eq_mul] at hk; exact hk.symm⟩⟩)
      hsin_per x κ δ hx hδ h2δ fun j hj0 ↦
        ih n (by omega) (p - 1) (x ∘ embedPair j hj0) κ δ hδ h2δ
          (goodX_comp_injective hx (embedPair_injective hj0))
    let G : ℂ → ℂ := fun u ↦
      ruijsenaarsCommSum Complex.sin p (Function.update x 0 u) κ δ -
        ruijsenaarsCommSum Complex.sin p (Function.update x 0 u) (-κ) (-δ)
    let M₀ : ℝ :=
      (Finset.univ.sup' Finset.univ_nonempty fun j : Fin (n + 2) ↦ |((x j).im)|) + |δ.im| + 1
    have hHG_large : ∀ u : ℂ, M₀ ≤ |u.im| → H u = G u := fun u hu ↦ by
      refine hHG u fun j _ ↦ ?_
      have hjM : |((x j).im)| + |δ.im| + 1 ≤ M₀ := by
        have hle : |((x j).im)| ≤
            Finset.univ.sup' Finset.univ_nonempty fun k : Fin (n + 2) ↦ |((x k).im)| :=
          Finset.le_sup' (fun k : Fin (n + 2) ↦ |((x k).im)|) (Finset.mem_univ j)
        linarith
      have hne_im (a : ℂ) (ha : a.im ≠ 0) : Complex.sin a ≠ 0 := fun h ↦ by
        obtain ⟨k, hk⟩ := Complex.sin_eq_zero_iff.mp h
        apply ha; rw [hk]; simp
      have h1 : (u - x j).im ≠ 0 := fun h ↦ by
        have : |u.im| = |(x j).im| := by
          have : u.im = (x j).im := by simpa using sub_eq_zero.mp h
          rw [this]
        linarith [abs_nonneg δ.im]
      have h2 : (u - x j + δ).im ≠ 0 := fun h ↦ by
        have h' : u.im = (x j).im - δ.im := by
          have him : u.im - (x j).im + δ.im = 0 := by simpa using h
          linarith
        have habs : |u.im| ≤ |(x j).im| + |δ.im| := by
          rw [h', sub_eq_add_neg]; exact (abs_add_le _ _).trans (by simp)
        linarith
      have h3 : (u - x j - δ).im ≠ 0 := fun h ↦ by
        have h' : u.im = (x j).im + δ.im := by
          have him : u.im - (x j).im - δ.im = 0 := by simpa using h
          linarith
        have habs : |u.im| ≤ |(x j).im| + |δ.im| := by rw [h']; exact abs_add_le _ _
        linarith
      exact ⟨hne_im _ h1, hne_im _ h2, hne_im _ h3⟩
    have h1 := ih (n + 1) (by omega) (p - 1) (x ∘ Fin.succ) κ δ hδ h2δ
      (goodX_comp_injective hx (@Fin.succ_injective (n + 1)))
    have h2 := ih (n + 1) (by omega) p (x ∘ Fin.succ) κ δ hδ h2δ
      (goodX_comp_injective hx (@Fin.succ_injective (n + 1)))
    have hzero : ((ruijsenaarsCommSum Complex.sin (p - 1) (x ∘ Fin.succ) κ δ +
          ruijsenaarsCommSum Complex.sin p (x ∘ Fin.succ) κ δ) -
        (ruijsenaarsCommSum Complex.sin (p - 1) (x ∘ Fin.succ) (-κ) (-δ) +
          ruijsenaarsCommSum Complex.sin p (x ∘ Fin.succ) (-κ) (-δ))) = 0 := by
      rw [h1, h2]; ring
    have htop : Tendsto H (comap Complex.im atTop) (𝓝 0) := by
      have hG_lim := (tendsto_commSum_update_of_tendsto_commRatio Complex.sin_neg
        (Nat.pos_of_ne_zero hp0) x κ δ tendsto_commRatio_sin_im_top).sub
        (tendsto_commSum_update_of_tendsto_commRatio Complex.sin_neg (Nat.pos_of_ne_zero hp0)
          x (-κ) (-δ) tendsto_commRatio_sin_im_top)
      rw [hzero] at hG_lim
      refine hG_lim.congr' ?_
      filter_upwards [mem_comap.mpr ⟨Set.Ici M₀, mem_atTop M₀, fun _ h ↦ h⟩] with u hu
      exact (hHG_large u (le_trans hu (le_abs_self u.im))).symm
    have hbot : Tendsto H (comap Complex.im atBot) (𝓝 0) := by
      have hG_lim := (tendsto_commSum_update_of_tendsto_commRatio Complex.sin_neg
        (Nat.pos_of_ne_zero hp0) x κ δ tendsto_commRatio_sin_im_bot).sub
        (tendsto_commSum_update_of_tendsto_commRatio Complex.sin_neg (Nat.pos_of_ne_zero hp0)
          x (-κ) (-δ) tendsto_commRatio_sin_im_bot)
      rw [hzero] at hG_lim
      refine hG_lim.congr' ?_
      filter_upwards [mem_comap.mpr ⟨Set.Iic (-M₀), mem_atBot (-M₀), fun _ h ↦ h⟩] with u hu
      have hsup : 0 ≤ Finset.univ.sup' Finset.univ_nonempty
          (fun j : Fin (n + 2) ↦ |((x j).im)|) :=
        le_trans (abs_nonneg _) (Finset.le_sup' (fun j : Fin (n + 2) ↦ |((x j).im)|)
          (Finset.mem_univ 0))
      have hM0_nonneg : 0 ≤ M₀ := by linarith [abs_nonneg δ.im, hsup]
      have hu_nonpos : u.im ≤ 0 := le_trans hu (neg_nonpos.mpr hM0_nonneg)
      refine (hHG_large u ?_).symm
      rw [abs_of_nonpos hu_nonpos]
      have hu' : u.im ≤ -M₀ := hu
      linarith
    have hper_pi : Function.Periodic H π :=
      hH_per (π : ℂ) (by simp)
    have h0 := eq_zero_of_periodic_pi_tendsto_im hH_diff hper_pi htop hbot (x 0)
    have hx' := (goodX_iff (n + 2) Complex.sin x δ).mp hx
    have hHx0 : H (x 0) = G (x 0) := hHG (x 0) fun j hj0 ↦
      ⟨(hx' 0 j hj0.symm).1, (hx' 0 j hj0.symm).2.1, (hx' 0 j hj0.symm).2.2.1⟩
    simpa [G, Function.update_eq_self, sub_eq_zero] using hHx0.symm.trans h0

/-- **Trigonometric Ruijsenaars commutativity identity** for `Complex.sin`. -/
theorem ruijsenaarsCommSum_eq_neg_sin {m : ℕ} (p : ℕ) (x : Fin m → ℂ) (κ δ : ℂ)
    (h0 : ∀ i j : Fin m, i ≠ j → Complex.sin (x i - x j) ≠ 0)
    (h1 : ∀ i j : Fin m, i ≠ j → Complex.sin (x i - x j + δ) ≠ 0)
    (h2 : ∀ i j : Fin m, i ≠ j → Complex.sin (x i - x j - δ) ≠ 0) :
    ruijsenaarsCommSum Complex.sin p x κ δ = ruijsenaarsCommSum Complex.sin p x (-κ) (-δ) :=
  ruijsenaarsCommSum_eq_neg_of_dense_goodTuple Complex.differentiable_sin
    ⟨(π : ℂ) / 2, by simp⟩ p
    (fun q hq ↦ by
      have hq' := (mem_goodTuple_iff _ _ _).mp hq
      have hkd' := (goodKD_iff _ _ _ _).mp hq'.1
      exact sin_commSum_eq_of_good m p q.1 q.2.1 q.2.2 hkd'.1 hkd'.2.1 hq'.2)
    x κ δ h0 h1 h2

private lemma tendsto_commRatio_id_cocompact (c κ δ : ℂ) :
    Tendsto (fun z : ℂ ↦ commRatio id (z + c) κ δ) (cocompact ℂ) (𝓝 1) := by
  have hinv : Tendsto (fun z : ℂ ↦ z⁻¹) (cocompact ℂ) (𝓝 0) := by
    rw [← Metric.cobounded_eq_cocompact]
    exact tendsto_inv₀_cobounded
  have hdiv : ∀ a b : ℂ, Tendsto (fun z : ℂ ↦ (z + a) / (z + b)) (cocompact ℂ) (𝓝 1) := by
    intro a b
    have h1 : Tendsto (fun z : ℂ ↦ 1 + a * z⁻¹) (cocompact ℂ) (𝓝 (1 + a * 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.mul hinv)
    have h2 : Tendsto (fun z : ℂ ↦ 1 + b * z⁻¹) (cocompact ℂ) (𝓝 (1 + b * 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.mul hinv)
    have ht : Tendsto (fun z : ℂ ↦ (1 + a * z⁻¹) / (1 + b * z⁻¹)) (cocompact ℂ) (𝓝 1) := by
      convert h1.div h2 (by simp : (1 : ℂ) + b * 0 ≠ 0) using 1
      simp
    refine ht.congr' ?_
    have hev : ∀ᶠ z : ℂ in cocompact ℂ, z ≠ 0 := by
      rw [← Metric.cobounded_eq_cocompact]
      exact Bornology.eventually_ne_cobounded (0 : ℂ)
    filter_upwards [hev] with z hz
    field_simp [hz]
  have hprod := (hdiv (c + κ) c).mul (hdiv (c + δ - κ) (c + δ))
  rw [mul_one] at hprod
  refine hprod.congr fun z ↦ ?_
  rw [commRatio_def, div_mul_div_comm]
  simp only [id_eq]
  congr 1 <;> ring

private lemma id_commSum_eq_of_good (m : ℕ) :
    ∀ p : ℕ, ∀ x : Fin m → ℂ, ∀ κ δ : ℂ,
      δ ≠ 0 → 2 * δ ≠ 0 → GoodX m id x δ →
      ruijsenaarsCommSum id p x κ δ = ruijsenaarsCommSum id p x (-κ) (-δ) := by
  classical
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro p x κ δ hδ h2δ hx
    rcases eq_or_ne p 0 with rfl | hp0
    · simp
    rcases le_or_gt m p with hmp | hpm
    · rcases eq_or_lt_of_le hmp with rfl | hlt
      · rw [ruijsenaarsCommSum_card, ruijsenaarsCommSum_card]
      · rw [ruijsenaarsCommSum_gt _ hlt, ruijsenaarsCommSum_gt _ hlt]
    rcases m with _ | _ | n
    · omega
    · omega
    obtain ⟨H, hH_diff, _, hHG⟩ := exists_entire_periodic_commDiff (Nat.pos_of_ne_zero hp0)
      (⊥ : AddSubgroup ℂ) differentiable_id rfl (by simp) (fun _ ↦ rfl)
      (fun z ↦ by simp) (fun w hw _ _ _ ↦ by simp [AddSubgroup.mem_bot.mp hw])
      x κ δ hx hδ h2δ fun j hj0 ↦
        ih n (by omega) (p - 1) (x ∘ embedPair j hj0) κ δ hδ h2δ
          (goodX_comp_injective hx (embedPair_injective hj0))
    let G : ℂ → ℂ := fun u ↦
      ruijsenaarsCommSum id p (Function.update x 0 u) κ δ -
        ruijsenaarsCommSum id p (Function.update x 0 u) (-κ) (-δ)
    have h1 := ih (n + 1) (by omega) (p - 1) (x ∘ Fin.succ) κ δ hδ h2δ
      (goodX_comp_injective hx (@Fin.succ_injective (n + 1)))
    have h2 := ih (n + 1) (by omega) p (x ∘ Fin.succ) κ δ hδ h2δ
      (goodX_comp_injective hx (@Fin.succ_injective (n + 1)))
    have hG_lim : Tendsto G (cocompact ℂ) (𝓝 0) := by
      have hlim := (tendsto_commSum_update_of_tendsto_commRatio (f := id) (fun _ ↦ rfl)
        (Nat.pos_of_ne_zero hp0) x κ δ tendsto_commRatio_id_cocompact).sub
        (tendsto_commSum_update_of_tendsto_commRatio (f := id) (fun _ ↦ rfl)
          (Nat.pos_of_ne_zero hp0) x (-κ) (-δ) tendsto_commRatio_id_cocompact)
      rwa [show ((ruijsenaarsCommSum id (p - 1) (x ∘ Fin.succ) κ δ +
            ruijsenaarsCommSum id p (x ∘ Fin.succ) κ δ) -
          (ruijsenaarsCommSum id (p - 1) (x ∘ Fin.succ) (-κ) (-δ) +
            ruijsenaarsCommSum id p (x ∘ Fin.succ) (-κ) (-δ))) = 0 by rw [h1, h2]; ring] at hlim
    have hev_eq : ∀ᶠ u in cocompact ℂ, H u = G u := by
      have hev_ne : ∀ j : Fin (n + 2), ∀ c : ℂ, ∀ᶠ u in cocompact ℂ, u - x j + c ≠ 0 := by
        intro j c
        have hc : ∀ᶠ u : ℂ in cocompact ℂ, u ≠ x j - c := by
          rw [← Metric.cobounded_eq_cocompact]
          exact Bornology.eventually_ne_cobounded (x j - c)
        exact hc.mono fun u hu h0 ↦ hu (by linear_combination h0)
      have hfin : ∀ᶠ u in cocompact ℂ, ∀ j ∈ (Finset.univ : Finset (Fin (n + 2))),
          u - x j ≠ 0 ∧ u - x j + δ ≠ 0 ∧ u - x j - δ ≠ 0 := by
        rw [eventually_all_finset]
        intro j _
        exact ((hev_ne j 0).and ((hev_ne j δ).and (hev_ne j (-δ)))).mono
          fun u ⟨h1, h2, h3⟩ ↦ ⟨by simpa using h1, h2, by simpa [sub_eq_add_neg] using h3⟩
      exact hfin.mono fun u hu ↦ hHG u fun j _ ↦ hu j (Finset.mem_univ j)
    have hH_const := hH_diff.eq_const_of_tendsto_cocompact
      (hG_lim.congr' (hev_eq.mono fun _ h ↦ h.symm))
    have hx' := (goodX_iff (n + 2) id x δ).mp hx
    have hHx0 : H (x 0) = G (x 0) := hHG (x 0) fun j hj0 ↦
      ⟨(hx' 0 j hj0.symm).1, (hx' 0 j hj0.symm).2.1, (hx' 0 j hj0.symm).2.2.1⟩
    have h0 := congrFun hH_const (x 0)
    rw [hHx0] at h0
    simpa [G, Function.update_eq_self, sub_eq_zero] using h0

/-- **Rational Ruijsenaars commutativity identity** for `id : ℂ → ℂ`. -/
theorem ruijsenaarsCommSum_eq_neg_id {m : ℕ} (p : ℕ) (x : Fin m → ℂ) (κ δ : ℂ)
    (h0 : ∀ i j : Fin m, i ≠ j → x i - x j ≠ 0)
    (h1 : ∀ i j : Fin m, i ≠ j → x i - x j + δ ≠ 0)
    (h2 : ∀ i j : Fin m, i ≠ j → x i - x j - δ ≠ 0) :
    ruijsenaarsCommSum id p x κ δ = ruijsenaarsCommSum id p x (-κ) (-δ) :=
  ruijsenaarsCommSum_eq_neg_of_dense_goodTuple differentiable_id ⟨1, one_ne_zero⟩ p
    (fun q hq ↦ by
      have hq' := (mem_goodTuple_iff _ _ _).mp hq
      have hkd' := (goodKD_iff _ _ _ _).mp hq'.1
      exact id_commSum_eq_of_good m p q.1 q.2.1 q.2.2 hkd'.1 hkd'.2.1 hq'.2)
    x κ δ h0 h1 h2

end TrigAndRational

/-! ### 3. General Hirota Commutativity and Multiplicative Trigonometric Corollary -/

section MainTheorems

/-- **General Ruijsenaars commutativity identity**: for any nonzero entire solution `f` of
Hirota's three-term addition functional equation (`Complex.IsHirotaEntire`), the scalar sum
`RuijsenaarsMacdonald.ruijsenaarsCommSum f p x κ δ` is invariant under `(κ, δ) ↦ (-κ, -δ)`. -/
theorem ruijsenaarsCommSum_eq_neg {f : ℂ → ℂ} (hf : Complex.IsHirotaEntire f)
    {m : ℕ} (p : ℕ) (x : Fin m → ℂ) (κ δ : ℂ)
    (h0 : ∀ i j : Fin m, i ≠ j → f (x i - x j) ≠ 0)
    (h1 : ∀ i j : Fin m, i ≠ j → f (x i - x j + δ) ≠ 0)
    (h2 : ∀ i j : Fin m, i ≠ j → f (x i - x j - δ) ≠ 0) :
    ruijsenaarsCommSum f p x κ δ = ruijsenaarsCommSum f p x (-κ) (-δ) := by
  obtain ⟨C, c, b, hC, _, hclass⟩ := hf.classification
  have hexp_eq : Complex.exp (2 * (p : ℂ) * ((m : ℂ) - p) * c * κ * (κ - δ)) =
      Complex.exp (2 * (p : ℂ) * ((m : ℂ) - p) * c * (-κ) * (-κ - -δ)) := by
    congr 1; ring
  rcases hclass with ⟨τ, hEq⟩ | hEq | hEq
  · obtain ⟨C₁, hC₁, hθ⟩ := UpperHalfPlane.exists_const_mul_jacobiOddTheta_eq_oddTheta τ
    have hf_eq : f = fun z ↦ (C * C₁) * Complex.exp (c * z ^ 2) * τ.jacobiOddTheta (b * z) := by
      ext z; rw [hEq z, ← hθ (b * z)]; ring
    have hCC₁ : C * C₁ ≠ 0 := mul_ne_zero hC hC₁
    have hden (w : ℂ) (hw : f w ≠ 0) : τ.jacobiOddTheta (b * w) ≠ 0 := fun hzero ↦
      hw (by rw [hf_eq]; dsimp only; rw [hzero, mul_zero])
    rw [hf_eq, ruijsenaarsCommSum_const_mul_exp_sq_comp_mul _ p x κ δ hCC₁ c b,
      ruijsenaarsCommSum_const_mul_exp_sq_comp_mul _ p x (-κ) (-δ) hCC₁ c b, ← hexp_eq]
    congr 1
    simp only [mul_neg]
    exact ruijsenaarsCommSum_eq_neg_jacobiOddTheta τ p (fun i ↦ b * x i) (b * κ) (b * δ)
      (fun i j hij ↦ by rw [← mul_sub]; exact hden _ (h0 i j hij))
      (fun i j hij ↦ by rw [← mul_sub, ← mul_add]; exact hden _ (h1 i j hij))
      (fun i j hij ↦ by rw [← mul_sub, ← mul_sub]; exact hden _ (h2 i j hij))
  · have hf_eq : f = fun z ↦ C * Complex.exp (c * z ^ 2) * Complex.sin (b * z) := funext hEq
    have hden (w : ℂ) (hw : f w ≠ 0) : Complex.sin (b * w) ≠ 0 := fun hzero ↦
      hw (by rw [hf_eq]; dsimp only; rw [hzero, mul_zero])
    rw [hf_eq, ruijsenaarsCommSum_const_mul_exp_sq_comp_mul _ p x κ δ hC c b,
      ruijsenaarsCommSum_const_mul_exp_sq_comp_mul _ p x (-κ) (-δ) hC c b, ← hexp_eq]
    congr 1
    simp only [mul_neg]
    exact ruijsenaarsCommSum_eq_neg_sin p (fun i ↦ b * x i) (b * κ) (b * δ)
      (fun i j hij ↦ by rw [← mul_sub]; exact hden _ (h0 i j hij))
      (fun i j hij ↦ by rw [← mul_sub, ← mul_add]; exact hden _ (h1 i j hij))
      (fun i j hij ↦ by rw [← mul_sub, ← mul_sub]; exact hden _ (h2 i j hij))
  · have hf_eq : f = fun z ↦ C * Complex.exp (c * z ^ 2) * id (b * z) := funext hEq
    have hden (w : ℂ) (hw : f w ≠ 0) : b * w ≠ 0 := fun hzero ↦
      hw (by rw [hf_eq]; dsimp only; simp only [id_eq, hzero, mul_zero])
    rw [hf_eq, ruijsenaarsCommSum_const_mul_exp_sq_comp_mul _ p x κ δ hC c b,
      ruijsenaarsCommSum_const_mul_exp_sq_comp_mul _ p x (-κ) (-δ) hC c b, ← hexp_eq]
    congr 1
    simp only [mul_neg]
    exact ruijsenaarsCommSum_eq_neg_id p (fun i ↦ b * x i) (b * κ) (b * δ)
      (fun i j hij ↦ by rw [← mul_sub]; exact hden _ (h0 i j hij))
      (fun i j hij ↦ by rw [← mul_sub, ← mul_add]; exact hden _ (h1 i j hij))
      (fun i j hij ↦ by rw [← mul_sub, ← mul_sub]; exact hden _ (h2 i j hij))

/-- **Multiplicative trigonometric Ruijsenaars commutativity identity** in variables
$z_1, \dots, z_m$ and parameters $q, t \in \mathbb{C}^\times$. -/
theorem ruijsenaarsCommSum_trig {m : ℕ} (p : ℕ) (z : Fin m → ℂ) {q t : ℂ}
    (hq : q ≠ 0) (ht : t ≠ 0)
    (hz : ∀ i j : Fin m, i ≠ j → z i ≠ z j)
    (hqz₁ : ∀ i j : Fin m, i ≠ j → q * z i ≠ z j)
    (hqz₂ : ∀ i j : Fin m, i ≠ j → z i ≠ q * z j) :
    ∑ I ∈ Finset.univ.powersetCard p,
      ∏ i ∈ I, ∏ j ∈ Finset.univ \ I,
        ((t * z i - z j) * (q * z i - t * z j)) / ((z i - z j) * (q * z i - z j)) =
      ∑ I ∈ Finset.univ.powersetCard p,
        ∏ i ∈ I, ∏ j ∈ Finset.univ \ I,
          ((z i - t * z j) * (t * z i - q * z j)) / ((z i - z j) * (z i - q * z j)) := by
  have hnonzero : ∀ z' : Fin m → ℂ, (∀ i : Fin m, z' i ≠ 0) →
      (∀ i j : Fin m, i ≠ j → z' i ≠ z' j) →
      (∀ i j : Fin m, i ≠ j → q * z' i ≠ z' j) →
      (∀ i j : Fin m, i ≠ j → z' i ≠ q * z' j) →
      ∑ I ∈ Finset.univ.powersetCard p,
        ∏ i ∈ I, ∏ j ∈ Finset.univ \ I,
          ((t * z' i - z' j) * (q * z' i - t * z' j)) / ((z' i - z' j) * (q * z' i - z' j)) =
      ∑ I ∈ Finset.univ.powersetCard p,
        ∏ i ∈ I, ∏ j ∈ Finset.univ \ I,
          ((z' i - t * z' j) * (t * z' i - q * z' j)) / ((z' i - z' j) * (z' i - q * z' j)) := by
    intro z' hz'0 hz' hqz₁' hqz₂'
    let x : Fin m → ℂ := fun i ↦ Complex.log (z' i) / (2 * Complex.I)
    let κ : ℂ := Complex.log t / (2 * Complex.I)
    let δ : ℂ := Complex.log q / (2 * Complex.I)
    have h2I : (2 * Complex.I : ℂ) ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
    have hexp_z (i : Fin m) : Complex.exp (2 * Complex.I * x i) = z' i := by
      simp only [x, mul_div_cancel₀ _ h2I, Complex.exp_log (hz'0 i)]
    have hexp_t : Complex.exp (2 * Complex.I * κ) = t := by
      simp only [κ, mul_div_cancel₀ _ h2I, Complex.exp_log ht]
    have hexp_q : Complex.exp (2 * Complex.I * δ) = q := by
      simp only [δ, mul_div_cancel₀ _ h2I, Complex.exp_log hq]
    have hsin_diff (a b : ℂ) :
        Complex.sin (a - b) =
          (Complex.exp (2 * Complex.I * a) - Complex.exp (2 * Complex.I * b)) /
            (2 * Complex.I * Complex.exp (Complex.I * (a + b))) := by
      rw [Complex.sin]
      have h1 : Complex.exp (-(a - b) * Complex.I) =
          Complex.exp (2 * Complex.I * b) / Complex.exp (Complex.I * (a + b)) := by
        rw [← Complex.exp_sub]; congr 1; ring
      have h2 : Complex.exp ((a - b) * Complex.I) =
          Complex.exp (2 * Complex.I * a) / Complex.exp (Complex.I * (a + b)) := by
        rw [← Complex.exp_sub]; congr 1; ring
      rw [h1, h2]
      have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
      have hexp_ne : Complex.exp (Complex.I * (a + b)) ≠ 0 := Complex.exp_ne_zero _
      field_simp [h2I, hexp_ne]
      linear_combination (Complex.exp (2 * Complex.I * b) - Complex.exp (2 * Complex.I * a)) * hI2
    have hsin0 : ∀ i j : Fin m, i ≠ j → Complex.sin (x i - x j) ≠ 0 := fun i j hij ↦ by
      rw [hsin_diff, hexp_z i, hexp_z j]
      exact div_ne_zero (sub_ne_zero.mpr (hz' i j hij))
        (mul_ne_zero h2I (Complex.exp_ne_zero _))
    have hsin1 : ∀ i j : Fin m, i ≠ j → Complex.sin (x i - x j + δ) ≠ 0 := fun i j hij ↦ by
      rw [show x i - x j + δ = (x i + δ) - x j by ring, hsin_diff,
        show 2 * Complex.I * (x i + δ) = 2 * Complex.I * x i + 2 * Complex.I * δ by ring,
        Complex.exp_add, hexp_z i, hexp_q, mul_comm (z' i) q, hexp_z j]
      exact div_ne_zero (sub_ne_zero.mpr (hqz₁' i j hij))
        (mul_ne_zero h2I (Complex.exp_ne_zero _))
    have hsin2 : ∀ i j : Fin m, i ≠ j → Complex.sin (x i - x j - δ) ≠ 0 := fun i j hij ↦ by
      rw [show x i - x j - δ = x i - (x j + δ) by ring, hsin_diff,
        show 2 * Complex.I * (x j + δ) = 2 * Complex.I * x j + 2 * Complex.I * δ by ring,
        Complex.exp_add, hexp_z i, hexp_z j, hexp_q, mul_comm (z' j) q]
      exact div_ne_zero (sub_ne_zero.mpr (hqz₂' i j hij))
        (mul_ne_zero h2I (Complex.exp_ne_zero _))
    have hcomm := ruijsenaarsCommSum_eq_neg_sin p x κ δ hsin0 hsin1 hsin2
    have hfrac (N₁ D₁ N₂ D₂ N₃ D₃ N₄ D₄ : ℂ) :
        ((N₁ / D₁) * (N₂ / D₂)) / ((N₃ / D₃) * (N₄ / D₄)) =
          ((D₃ * D₄) / (D₁ * D₂)) * ((N₁ * N₂) / (N₃ * N₄)) := by
      rw [div_mul_div_comm, div_mul_div_comm, div_div_div_eq, div_mul_div_comm,
        mul_comm (N₁ * N₂)]
    have hfac_lhs : ∀ i j : Fin m,
        commRatio Complex.sin (x i - x j) κ δ =
          t⁻¹ * (((t * z' i - z' j) * (q * z' i - t * z' j)) /
            ((z' i - z' j) * (q * z' i - z' j))) := by
      intro i j
      rw [commRatio_def, show x i - x j + κ = (x i + κ) - x j by ring,
        show x i - x j + δ - κ = (x i + δ) - (x j + κ) by ring,
        show x i - x j + δ = (x i + δ) - x j by ring,
        hsin_diff (x i + κ) (x j), hsin_diff (x i + δ) (x j + κ),
        hsin_diff (x i) (x j), hsin_diff (x i + δ) (x j)]
      have hA : Complex.exp (2 * Complex.I * (x i + κ)) = t * z' i := by
        rw [mul_add, Complex.exp_add, hexp_z i, hexp_t, mul_comm]
      have hB : Complex.exp (2 * Complex.I * (x i + δ)) = q * z' i := by
        rw [mul_add, Complex.exp_add, hexp_z i, hexp_q, mul_comm]
      have hC : Complex.exp (2 * Complex.I * (x j + κ)) = t * z' j := by
        rw [mul_add, Complex.exp_add, hexp_z j, hexp_t, mul_comm]
      rw [hA, hB, hC, hexp_z i, hexp_z j]
      have hE :
          (2 * Complex.I * Complex.exp (Complex.I * (x i + x j))) *
              (2 * Complex.I * Complex.exp (Complex.I * (x i + δ + x j))) /
            ((2 * Complex.I * Complex.exp (Complex.I * (x i + κ + x j))) *
              (2 * Complex.I * Complex.exp (Complex.I * (x i + δ + (x j + κ))))) = t⁻¹ := by
        have ht_inv : t⁻¹ = Complex.exp (-2 * Complex.I * κ) := by
          rw [← hexp_t, ← Complex.exp_neg]; congr 1; ring
        have hexp_eq :
            Complex.exp (Complex.I * (x i + x j)) * Complex.exp (Complex.I * (x i + δ + x j)) /
              (Complex.exp (Complex.I * (x i + κ + x j)) *
                Complex.exp (Complex.I * (x i + δ + (x j + κ)))) =
              Complex.exp (-2 * Complex.I * κ) := by
          rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_sub]; congr 1; ring
        rw [ht_inv, ← hexp_eq]
        field_simp [h2I, Complex.exp_ne_zero]
      rw [hfrac, hE]
    have hfac_rhs : ∀ i j : Fin m,
        commRatio Complex.sin (x i - x j) (-κ) (-δ) =
          t⁻¹ * (((z' i - t * z' j) * (t * z' i - q * z' j)) /
            ((z' i - z' j) * (z' i - q * z' j))) := by
      intro i j
      rw [commRatio_def, show x i - x j + -κ = x i - (x j + κ) by ring,
        show x i - x j + -δ - -κ = (x i + κ) - (x j + δ) by ring,
        show x i - x j + -δ = x i - (x j + δ) by ring,
        hsin_diff (x i) (x j + κ), hsin_diff (x i + κ) (x j + δ),
        hsin_diff (x i) (x j), hsin_diff (x i) (x j + δ)]
      have hA : Complex.exp (2 * Complex.I * (x i + κ)) = t * z' i := by
        rw [mul_add, Complex.exp_add, hexp_z i, hexp_t, mul_comm]
      have hB : Complex.exp (2 * Complex.I * (x j + δ)) = q * z' j := by
        rw [mul_add, Complex.exp_add, hexp_z j, hexp_q, mul_comm]
      have hC : Complex.exp (2 * Complex.I * (x j + κ)) = t * z' j := by
        rw [mul_add, Complex.exp_add, hexp_z j, hexp_t, mul_comm]
      rw [hA, hB, hC, hexp_z i, hexp_z j]
      have hE :
          (2 * Complex.I * Complex.exp (Complex.I * (x i + x j))) *
              (2 * Complex.I * Complex.exp (Complex.I * (x i + (x j + δ)))) /
            ((2 * Complex.I * Complex.exp (Complex.I * (x i + (x j + κ)))) *
              (2 * Complex.I * Complex.exp (Complex.I * (x i + κ + (x j + δ))))) = t⁻¹ := by
        have ht_inv : t⁻¹ = Complex.exp (-2 * Complex.I * κ) := by
          rw [← hexp_t, ← Complex.exp_neg]; congr 1; ring
        have hexp_eq :
            Complex.exp (Complex.I * (x i + x j)) *
                Complex.exp (Complex.I * (x i + (x j + δ))) /
              (Complex.exp (Complex.I * (x i + (x j + κ))) *
                Complex.exp (Complex.I * (x i + κ + (x j + δ)))) =
              Complex.exp (-2 * Complex.I * κ) := by
          rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_sub]; congr 1; ring
        rw [ht_inv, ← hexp_eq]
        field_simp [h2I, Complex.exp_ne_zero]
      rw [hfrac, hE]
    rw [ruijsenaarsCommSum_eq_sum_commRatio, ruijsenaarsCommSum_eq_sum_commRatio] at hcomm
    have hpull (g : Fin m → Fin m → ℂ) :
        (∑ I ∈ Finset.univ.powersetCard p,
            ∏ i ∈ I, ∏ j ∈ Finset.univ \ I, (t⁻¹ * g i j)) =
          (t⁻¹) ^ (p * (m - p)) *
            ∑ I ∈ Finset.univ.powersetCard p, ∏ i ∈ I, ∏ j ∈ Finset.univ \ I, g i j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun I hI ↦ ?_
      have hIc : (Finset.univ \ I).card = m - p := by
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
          (Finset.mem_powersetCard.mp hI).2]
      simp_rw [Finset.prod_mul_distrib, Finset.prod_const,
        (Finset.mem_powersetCard.mp hI).2, hIc, ← pow_mul, mul_comm (m - p) p]
    simp_rw [hfac_lhs, hfac_rhs, hpull] at hcomm
    exact mul_left_cancel₀ (pow_ne_zero _ (inv_ne_zero ht)) hcomm
  let U : Set (Fin m → ℂ) := ⋂ i ∈ (Finset.univ : Finset (Fin m)), {z' | z' i ≠ 0}
  have hU_dense : Dense U := (isOpen_dense_biInter (Finset.univ : Finset (Fin m))
    (fun i ↦ {z' : Fin m → ℂ | z' i ≠ 0}) fun i _ ↦
      isOpen_dense_ne_zero_affine differentiable_id ⟨1, one_ne_zero⟩
        (continuous_apply i) (Function.update 0 i 1) fun p s ↦ by
          simp).2
  let V : Set (Fin m → ℂ) :=
    {z' | (∀ i j : Fin m, i ≠ j → z' i ≠ z' j) ∧
      (∀ i j : Fin m, i ≠ j → q * z' i ≠ z' j) ∧
      (∀ i j : Fin m, i ≠ j → z' i ≠ q * z' j)}
  have hV_open : IsOpen V := by
    have hV_eq : V =
        (⋂ ij ∈ (Finset.univ : Finset (Fin m × Fin m)).filter (fun ij ↦ ij.1 ≠ ij.2),
          {z' : Fin m → ℂ | z' ij.1 - z' ij.2 ≠ 0}) ∩
        (⋂ ij ∈ (Finset.univ : Finset (Fin m × Fin m)).filter (fun ij ↦ ij.1 ≠ ij.2),
          {z' : Fin m → ℂ | q * z' ij.1 - z' ij.2 ≠ 0}) ∩
        (⋂ ij ∈ (Finset.univ : Finset (Fin m × Fin m)).filter (fun ij ↦ ij.1 ≠ ij.2),
          {z' : Fin m → ℂ | z' ij.1 - q * z' ij.2 ≠ 0}) := by
      ext z'
      simp only [V, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq, Finset.mem_filter,
        Finset.mem_univ, true_and, sub_ne_zero, Prod.forall]
      tauto
    rw [hV_eq]
    refine ((isOpen_biInter_finset fun ij _ ↦ isOpen_compl_singleton.preimage
      ((continuous_apply ij.1).sub (continuous_apply ij.2))).inter
      (isOpen_biInter_finset fun ij _ ↦ isOpen_compl_singleton.preimage
        ((continuous_const.mul (continuous_apply ij.1)).sub (continuous_apply ij.2)))).inter
      (isOpen_biInter_finset fun ij _ ↦ isOpen_compl_singleton.preimage
        ((continuous_apply ij.1).sub (continuous_const.mul (continuous_apply ij.2))))
  have hzV : z ∈ V := ⟨hz, hqz₁, hqz₂⟩
  have hcont_l : ContinuousAt (fun z' : Fin m → ℂ ↦
      ∑ I ∈ Finset.univ.powersetCard p, ∏ i ∈ I, ∏ j ∈ Finset.univ \ I,
        ((t * z' i - z' j) * (q * z' i - t * z' j)) / ((z' i - z' j) * (q * z' i - z' j))) z := by
    refine tendsto_finsetSum _ fun I _ ↦ tendsto_finsetProd _ fun i hi ↦
      tendsto_finsetProd _ fun j hj ↦ ContinuousAt.div ?_ ?_ ?_
    · exact (((continuous_const.mul (continuous_apply i)).sub (continuous_apply j)).mul
        ((continuous_const.mul (continuous_apply i)).sub
          (continuous_const.mul (continuous_apply j)))).continuousAt
    · exact (((continuous_apply i).sub (continuous_apply j)).mul
        ((continuous_const.mul (continuous_apply i)).sub (continuous_apply j))).continuousAt
    · have hij : i ≠ j := fun h ↦ (Finset.mem_sdiff.mp hj).2 (h ▸ hi)
      exact mul_ne_zero (sub_ne_zero.mpr (hz i j hij)) (sub_ne_zero.mpr (hqz₁ i j hij))
  have hcont_r : ContinuousAt (fun z' : Fin m → ℂ ↦
      ∑ I ∈ Finset.univ.powersetCard p, ∏ i ∈ I, ∏ j ∈ Finset.univ \ I,
        ((z' i - t * z' j) * (t * z' i - q * z' j)) / ((z' i - z' j) * (z' i - q * z' j))) z := by
    refine tendsto_finsetSum _ fun I _ ↦ tendsto_finsetProd _ fun i hi ↦
      tendsto_finsetProd _ fun j hj ↦ ContinuousAt.div ?_ ?_ ?_
    · exact (((continuous_apply i).sub (continuous_const.mul (continuous_apply j))).mul
        ((continuous_const.mul (continuous_apply i)).sub
          (continuous_const.mul (continuous_apply j)))).continuousAt
    · exact (((continuous_apply i).sub (continuous_apply j)).mul
        ((continuous_apply i).sub (continuous_const.mul (continuous_apply j)))).continuousAt
    · have hij : i ≠ j := fun h ↦ (Finset.mem_sdiff.mp hj).2 (h ▸ hi)
      exact mul_ne_zero (sub_ne_zero.mpr (hz i j hij)) (sub_ne_zero.mpr (hqz₂ i j hij))
  have hnebot : (nhdsWithin z U).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (hU_dense z)
  have hev : ∀ᶠ z' in nhdsWithin z U,
      (∑ I ∈ Finset.univ.powersetCard p, ∏ i ∈ I, ∏ j ∈ Finset.univ \ I,
        ((t * z' i - z' j) * (q * z' i - t * z' j)) / ((z' i - z' j) * (q * z' i - z' j))) =
      (∑ I ∈ Finset.univ.powersetCard p, ∏ i ∈ I, ∏ j ∈ Finset.univ \ I,
        ((z' i - t * z' j) * (t * z' i - q * z' j)) / ((z' i - z' j) * (z' i - q * z' j))) := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (hV_open.mem_nhds hzV)] with
      z' hz'U hz'V
    simp only [U, Set.mem_iInter, Finset.mem_univ, forall_true_left, Set.mem_ofPred_eq] at hz'U
    exact hnonzero z' hz'U hz'V.1 hz'V.2.1 hz'V.2.2
  exact tendsto_nhds_unique (hcont_l.tendsto.mono_left nhdsWithin_le_nhds)
    ((hcont_r.tendsto.mono_left nhdsWithin_le_nhds).congr' (hev.mono fun _ h ↦ h.symm))

end MainTheorems

end RuijsenaarsMacdonald
