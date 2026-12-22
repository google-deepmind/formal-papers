/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.RuijsenaarsMacdonald.HirotaTheta

/-!
# Ruijsenaars Commutativity Sum: Gauge Covariance and Removable Singularity Infrastructure

This module defines the scalar Ruijsenaars commutativity sum
`RuijsenaarsMacdonald.ruijsenaarsCommSum`, proves
its base-case identities and exponential-quadratic Hirota gauge covariance, and builds the shared
analytic removable-singularity and open-dense continuity-extension infrastructure used in
`PaperLib.Analysis.RuijsenaarsMacdonald.RuijsenaarsElliptic` and
`PaperLib.Analysis.RuijsenaarsMacdonald.RuijsenaarsCommutativity`.

## Main declarations

* `RuijsenaarsMacdonald.ruijsenaarsCommSum`, `RuijsenaarsMacdonald.ruijsenaarsCommSum_def`,
  `RuijsenaarsMacdonald.ruijsenaarsCommSum_zero`, `RuijsenaarsMacdonald.ruijsenaarsCommSum_gt`,
  `RuijsenaarsMacdonald.ruijsenaarsCommSum_card`,
  `RuijsenaarsMacdonald.ruijsenaarsCommSum_const_mul_exp_sq_comp_mul`,
  `RuijsenaarsMacdonald.ruijsenaarsCommSum_comp_equiv`: definition, base cases, permutation
  invariance, and
  exponential-quadratic gauge covariance of the Ruijsenaars commutativity sum.
* `RuijsenaarsMacdonald.commRatio`, `RuijsenaarsMacdonald.GoodX`, `RuijsenaarsMacdonald.embedPair`,
  `RuijsenaarsMacdonald.exists_entire_periodic_commDiff`: ratio form, generic node separation
  predicate, pair
  embedding, and removable-singularity entire periodic extension of the commutativity difference
  in the first variable.
* `RuijsenaarsMacdonald.isOpen_dense_ne_zero_affine`, `RuijsenaarsMacdonald.isOpen_dense_biInter`,
  `RuijsenaarsMacdonald.GoodKD`,
  `RuijsenaarsMacdonald.GoodTuple`, `RuijsenaarsMacdonald.isOpen_dense_goodTuple`,
  `RuijsenaarsMacdonald.ruijsenaarsCommSum_eq_neg_of_dense_goodTuple`: open-dense nonvanishing loci
  and
  continuity extension from generic tuples.

## References

* Masatoshi Noumi, Ayako Sano, *An infinite family of higher-order difference operators that
  commute with Ruijsenaars operators of type A*, arXiv:2012.03135 (2021) (source licensed under
  CC BY 4.0).
-/

@[expose] public section

open Filter Topology
open scoped BigOperators

namespace RuijsenaarsMacdonald

/-! ### 1. Definition and Gauge Covariance -/

section Definition

/-- The scalar Ruijsenaars commutativity sum
$\sum_{|I| = p} \prod_{i \in I} \prod_{j \notin I}
\frac{f(x_i - x_j + \kappa)\,f(x_i - x_j + \delta - \kappa)}{f(x_i - x_j)\,f(x_i - x_j + \delta)}$
over $p$-element subsets $I \subseteq \mathrm{Fin}\,m$. -/
noncomputable def ruijsenaarsCommSum (f : ℂ → ℂ) {m : ℕ} (p : ℕ) (x : Fin m → ℂ) (κ δ : ℂ) : ℂ :=
  ∑ I ∈ Finset.univ.powersetCard p,
    ∏ i ∈ I, ∏ j ∈ Finset.univ \ I,
      (f (x i - x j + κ) * f (x i - x j + δ - κ)) / (f (x i - x j) * f (x i - x j + δ))

/-- Definitional expansion of `RuijsenaarsMacdonald.ruijsenaarsCommSum`. -/
theorem ruijsenaarsCommSum_def (f : ℂ → ℂ) {m : ℕ} (p : ℕ) (x : Fin m → ℂ) (κ δ : ℂ) :
    ruijsenaarsCommSum f p x κ δ =
      ∑ I ∈ Finset.univ.powersetCard p,
        ∏ i ∈ I, ∏ j ∈ Finset.univ \ I,
          (f (x i - x j + κ) * f (x i - x j + δ - κ)) / (f (x i - x j) * f (x i - x j + δ)) :=
  rfl

@[simp, grind =]
theorem ruijsenaarsCommSum_zero (f : ℂ → ℂ) {m : ℕ} (x : Fin m → ℂ) (κ δ : ℂ) :
    ruijsenaarsCommSum f 0 x κ δ = 1 := by
  simp [ruijsenaarsCommSum_def]

@[simp, grind =]
theorem ruijsenaarsCommSum_gt (f : ℂ → ℂ) {m p : ℕ} (hp : m < p) (x : Fin m → ℂ) (κ δ : ℂ) :
    ruijsenaarsCommSum f p x κ δ = 0 := by
  rw [ruijsenaarsCommSum_def, Finset.powersetCard_eq_empty.mpr (by simpa using hp),
    Finset.sum_empty]

/-- Full-subset evaluation `ruijsenaarsCommSum f m x κ δ = 1`. -/
theorem ruijsenaarsCommSum_card (f : ℂ → ℂ) {m : ℕ} (x : Fin m → ℂ) (κ δ : ℂ) :
    ruijsenaarsCommSum f m x κ δ = 1 := by
  rw [ruijsenaarsCommSum_def]
  have hpc : (Finset.univ : Finset (Fin m)).powersetCard m = {Finset.univ} := by
    ext I
    simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and, Finset.mem_singleton]
    exact ⟨fun h ↦ Finset.eq_univ_of_card I (by simpa using h), fun h ↦ by simp [h]⟩
  simp [hpc]

/-- Covariance of `RuijsenaarsMacdonald.ruijsenaarsCommSum` under the Hirota gauge transformation
$f(z) \mapsto C e^{c z^2} f(b z)$ for $C \neq 0$. -/
theorem ruijsenaarsCommSum_const_mul_exp_sq_comp_mul (f : ℂ → ℂ) {m : ℕ} (p : ℕ)
    (x : Fin m → ℂ) (κ δ : ℂ) {C : ℂ} (hC : C ≠ 0) (c b : ℂ) :
    ruijsenaarsCommSum (fun z ↦ C * Complex.exp (c * z ^ 2) * f (b * z)) p x κ δ =
      Complex.exp (2 * (p : ℂ) * ((m : ℂ) - p) * c * κ * (κ - δ)) *
        ruijsenaarsCommSum f p (fun i ↦ b * x i) (b * κ) (b * δ) := by
  rw [ruijsenaarsCommSum_def, ruijsenaarsCommSum_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun I hI ↦ ?_
  have hI_card : I.card = p := (Finset.mem_powersetCard.mp hI).2
  have hIc_card : (Finset.univ \ I).card = m - p := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hI_card]
  have hp_le : p ≤ m := by simpa [hI_card] using Finset.card_le_univ I
  have hterm : ∀ i j : Fin m,
      ((C * Complex.exp (c * (x i - x j + κ) ^ 2) * f (b * (x i - x j + κ))) *
        (C * Complex.exp (c * (x i - x j + δ - κ) ^ 2) * f (b * (x i - x j + δ - κ)))) /
        ((C * Complex.exp (c * (x i - x j) ^ 2) * f (b * (x i - x j))) *
          (C * Complex.exp (c * (x i - x j + δ) ^ 2) * f (b * (x i - x j + δ)))) =
      Complex.exp (2 * c * κ * (κ - δ)) *
        ((f (b * x i - b * x j + b * κ) * f (b * x i - b * x j + b * δ - b * κ)) /
          (f (b * x i - b * x j) * f (b * x i - b * x j + b * δ))) := by
    intro i j
    set w := x i - x j
    have hnum_exp :
        Complex.exp (c * (w + κ) ^ 2) * Complex.exp (c * (w + δ - κ) ^ 2) =
          Complex.exp (2 * c * κ * (κ - δ)) *
            (Complex.exp (c * w ^ 2) * Complex.exp (c * (w + δ) ^ 2)) := by
      rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]; congr 1; ring
    have hb1 : b * (w + κ) = b * x i - b * x j + b * κ := by simp only [w]; ring
    have hb2 : b * (w + δ - κ) = b * x i - b * x j + b * δ - b * κ := by simp only [w]; ring
    have hb3 : b * w = b * x i - b * x j := by simp only [w]; ring
    have hb4 : b * (w + δ) = b * x i - b * x j + b * δ := by simp only [w]; ring
    rw [hb1, hb2, hb3, hb4]
    set den := f (b * x i - b * x j) * f (b * x i - b * x j + b * δ)
    set num := f (b * x i - b * x j + b * κ) * f (b * x i - b * x j + b * δ - b * κ)
    have hexp_den : Complex.exp (c * w ^ 2) * Complex.exp (c * (w + δ) ^ 2) ≠ 0 :=
      mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _)
    have hLHS_num :
        (C * Complex.exp (c * (w + κ) ^ 2) * f (b * x i - b * x j + b * κ)) *
          (C * Complex.exp (c * (w + δ - κ) ^ 2) *
            f (b * x i - b * x j + b * δ - b * κ)) =
          C ^ 2 * (Complex.exp (c * w ^ 2) * Complex.exp (c * (w + δ) ^ 2)) *
            (Complex.exp (2 * c * κ * (κ - δ)) * num) := by
      calc (C * Complex.exp (c * (w + κ) ^ 2) * f (b * x i - b * x j + b * κ)) *
            (C * Complex.exp (c * (w + δ - κ) ^ 2) *
              f (b * x i - b * x j + b * δ - b * κ))
          = C ^ 2 * (Complex.exp (c * (w + κ) ^ 2) * Complex.exp (c * (w + δ - κ) ^ 2)) * num := by
            simp only [num]; ring
        _ = C ^ 2 * (Complex.exp (2 * c * κ * (κ - δ)) *
              (Complex.exp (c * w ^ 2) * Complex.exp (c * (w + δ) ^ 2))) * num := by rw [hnum_exp]
        _ = C ^ 2 * (Complex.exp (c * w ^ 2) * Complex.exp (c * (w + δ) ^ 2)) *
              (Complex.exp (2 * c * κ * (κ - δ)) * num) := by ring
    have hLHS_den :
        (C * Complex.exp (c * w ^ 2) * f (b * x i - b * x j)) *
          (C * Complex.exp (c * (w + δ) ^ 2) * f (b * x i - b * x j + b * δ)) =
          C ^ 2 * (Complex.exp (c * w ^ 2) * Complex.exp (c * (w + δ) ^ 2)) * den := by
      simp only [den]; ring
    rw [hLHS_num, hLHS_den, mul_div_mul_left _ _ (mul_ne_zero (pow_ne_zero 2 hC) hexp_den),
      mul_div_assoc]
  simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_const, hI_card, hIc_card, ← pow_mul,
    ← Complex.exp_natCast_mul]
  congr 2; push_cast [Nat.cast_sub hp_le]; ring

/-- Reindexing invariance of `RuijsenaarsMacdonald.ruijsenaarsCommSum` under a permutation of
`Fin m`. -/
theorem ruijsenaarsCommSum_comp_equiv {m n : ℕ} (e : Fin m ≃ Fin n)
    (f : ℂ → ℂ) (p : ℕ) (x : Fin n → ℂ) (κ δ : ℂ) :
    ruijsenaarsCommSum f p (x ∘ e) κ δ = ruijsenaarsCommSum f p x κ δ := by
  rw [ruijsenaarsCommSum_def, ruijsenaarsCommSum_def]
  refine Finset.sum_bij (fun I _ ↦ I.map e.toEmbedding) ?_ ?_ ?_ ?_
  · intro I hI; rw [Finset.mem_powersetCard] at hI ⊢
    exact ⟨Finset.subset_univ _, by rw [Finset.card_map, hI.2]⟩
  · intro I₁ _ I₂ _ h; exact Finset.map_injective e.toEmbedding h
  · intro J hJ
    refine ⟨J.map e.symm.toEmbedding, ?_, by ext a; simp⟩
    rw [Finset.mem_powersetCard] at hJ ⊢
    exact ⟨Finset.subset_univ _, by rw [Finset.card_map, hJ.2]⟩
  · intro I _
    have hcomp : Finset.univ \ I.map e.toEmbedding = (Finset.univ \ I).map e.toEmbedding := by
      ext b
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_map,
        Equiv.toEmbedding_apply]
      exact ⟨fun hb ↦ ⟨e.symm b, fun h ↦ hb ⟨e.symm b, h, by simp⟩, by simp⟩,
        fun ⟨a, ha, heq⟩ ⟨a', ha', heq'⟩ ↦
          ha (e.injective (heq'.trans heq.symm) ▸ ha')⟩
    rw [hcomp, Finset.prod_map]
    refine Finset.prod_congr rfl fun i _ ↦ ?_; rw [Finset.prod_map]; rfl

end Definition

/-! ### 2. Commutativity Ratios and Removable Singularities -/

section AnalyticInfra

/-- The elementary four-factor commutativity ratio
$\frac{f(z + \kappa)\,f(z + \delta - \kappa)}{f(z)\,f(z + \delta)}$. -/
noncomputable def commRatio (f : ℂ → ℂ) (z κ δ : ℂ) : ℂ :=
  (f (z + κ) * f (z + δ - κ)) / (f z * f (z + δ))

/-- Definitional expansion of `RuijsenaarsMacdonald.commRatio`. -/
theorem commRatio_def (f : ℂ → ℂ) (z κ δ : ℂ) :
    commRatio f z κ δ = (f (z + κ) * f (z + δ - κ)) / (f z * f (z + δ)) := rfl

/-- Negating the argument of `RuijsenaarsMacdonald.commRatio` for an odd function negates `(κ, δ)`.
-/
theorem commRatio_neg {f : ℂ → ℂ} (hf_neg : ∀ w, f (-w) = -f w) (z κ δ : ℂ) :
    commRatio f (-z) κ δ = commRatio f z (-κ) (-δ) := by
  have h1 : -z + κ = -(z - κ) := by ring
  have h2 : -z + δ - κ = -(z - δ + κ) := by ring
  have h3 : -z + δ = -(z - δ) := by ring
  have h4 : z + -κ = z - κ := by ring
  have h5 : z + -δ - -κ = z - δ + κ := by ring
  have h6 : z + -δ = z - δ := by ring
  rw [commRatio_def, commRatio_def, h1, h2, h3, h4, h5, h6, hf_neg, hf_neg, hf_neg, hf_neg]
  ring

/-- Expansion of `RuijsenaarsMacdonald.commRatio` at negated parameters `(-κ, -δ)`. -/
theorem commRatio_neg_params (f : ℂ → ℂ) (z κ δ : ℂ) :
    commRatio f z (-κ) (-δ) = (f (z - κ) * f (z - δ + κ)) / (f z * f (z - δ)) := by
  simp only [commRatio_def, sub_eq_add_neg]; ring_nf

/-- Expression of `RuijsenaarsMacdonald.ruijsenaarsCommSum` in terms of
`RuijsenaarsMacdonald.commRatio`. -/
theorem ruijsenaarsCommSum_eq_sum_commRatio (f : ℂ → ℂ) {m : ℕ} (p : ℕ)
    (x : Fin m → ℂ) (κ δ : ℂ) :
    ruijsenaarsCommSum f p x κ δ =
      ∑ I ∈ Finset.univ.powersetCard p,
        ∏ i ∈ I, ∏ j ∈ Finset.univ \ I, commRatio f (x i - x j) κ δ :=
  rfl

private lemma analyticAt_add_dslope_div {A N D : ℂ → ℂ} {u₀ : ℂ}
    (hA : AnalyticAt ℂ A u₀) (hN : AnalyticAt ℂ N u₀) (hD : AnalyticAt ℂ D u₀)
    (hN0 : N u₀ = 0) (hD0 : D u₀ = 0) (hdD : deriv D u₀ ≠ 0) :
    ∃ F : ℂ → ℂ, AnalyticAt ℂ F u₀ ∧ ∀ᶠ u in 𝓝[≠] u₀, A u + N u / D u = F u := by
  let F : ℂ → ℂ := fun u ↦ A u + dslope N u₀ u / dslope D u₀ u
  refine ⟨F, hA.add ((hN.dslope u₀).div (hD.dslope u₀) (by simpa [dslope_same] using hdD)), ?_⟩
  filter_upwards [self_mem_nhdsWithin] with u (hne : u ≠ u₀)
  simp only [F, dslope_of_ne _ hne, slope_def_field, hN0, hD0, sub_zero,
    div_div_div_cancel_right₀ (sub_ne_zero.mpr hne)]

private lemma analyticAt_commRatio {f L : ℂ → ℂ} {u₀ κ δ : ℂ}
    (hf_diff : Differentiable ℂ f) (hL : AnalyticAt ℂ L u₀)
    (h1 : f (L u₀) ≠ 0) (h2 : f (L u₀ + δ) ≠ 0) :
    AnalyticAt ℂ (fun u ↦ commRatio f (L u) κ δ) u₀ := by
  have hfL : ∀ c : ℂ, AnalyticAt ℂ (fun u ↦ f (L u + c)) u₀ := fun c ↦
    (hf_diff.analyticAt _).comp (hL.add analyticAt_const)
  have heq : (fun u ↦ commRatio f (L u) κ δ) =
      fun u ↦ (f (L u + κ) * f (L u + (δ - κ))) / (f (L u + 0) * f (L u + δ)) := by
    ext u; simp [commRatio_def, add_sub_assoc]
  rw [heq]
  exact ((hfL κ).mul (hfL (δ - κ))).div ((hfL 0).mul (hfL δ))
    (mul_ne_zero (by simpa using h1) h2)

private lemma analyticAt_commSum_update {n : ℕ} {f : ℂ → ℂ} (hf_diff : Differentiable ℂ f)
    (x : Fin (n + 1) → ℂ) (κ δ : ℂ) (S : Finset (Finset (Fin (n + 1)))) {u₀ : ℂ}
    (h : ∀ I ∈ S, ∀ a ∈ I, ∀ b ∈ Finset.univ \ I,
      (a = 0 → f (u₀ - x b) ≠ 0 ∧ f (u₀ - x b + δ) ≠ 0) ∧
      (b = 0 → f (x a - u₀) ≠ 0 ∧ f (x a - u₀ + δ) ≠ 0)) :
    AnalyticAt ℂ (fun u ↦ ∑ I ∈ S, ∏ a ∈ I, ∏ b ∈ Finset.univ \ I,
      commRatio f (Function.update x 0 u a - Function.update x 0 u b) κ δ) u₀ := by
  refine Finset.analyticAt_fun_sum _ fun I hI ↦
    Finset.analyticAt_fun_prod _ fun a ha ↦ Finset.analyticAt_fun_prod _ fun b hb ↦ ?_
  have hbu : b ∉ I := (Finset.mem_sdiff.mp hb).2
  have hab : a ≠ b := fun h' ↦ hbu (h' ▸ ha)
  have hcond := h I hI a ha b hb
  by_cases ha0 : a = 0
  · subst ha0
    have heq : (fun u ↦ commRatio f (Function.update x 0 u 0 - Function.update x 0 u b) κ δ) =
        fun u ↦ commRatio f (u - x b) κ δ := by ext u; simp [Function.update_of_ne hab.symm]
    rw [heq]
    exact analyticAt_commRatio hf_diff (analyticAt_id.sub analyticAt_const)
      (hcond.1 rfl).1 (hcond.1 rfl).2
  · by_cases hb0 : b = 0
    · subst hb0
      have heq : (fun u ↦ commRatio f (Function.update x 0 u a - Function.update x 0 u 0) κ δ) =
          fun u ↦ commRatio f (x a - u) κ δ := by ext u; simp [Function.update_of_ne ha0]
      rw [heq]
      exact analyticAt_commRatio hf_diff (analyticAt_const.sub analyticAt_id)
        (hcond.2 rfl).1 (hcond.2 rfl).2
    · have heq : (fun u ↦ commRatio f (Function.update x 0 u a - Function.update x 0 u b) κ δ) =
          fun _ ↦ commRatio f (x a - x b) κ δ := by
        ext u; simp [Function.update_of_ne ha0, Function.update_of_ne hb0]
      rw [heq]; exact analyticAt_const

private lemma differentiable_limUnder_of_exists_analyticAt {G : ℂ → ℂ}
    (hG : ∀ u₀ : ℂ, ∃ F : ℂ → ℂ, AnalyticAt ℂ F u₀ ∧ ∀ᶠ u in 𝓝[≠] u₀, G u = F u) :
    let H : ℂ → ℂ := fun u ↦ limUnder (𝓝[≠] u) G
    Differentiable ℂ H ∧
      (∀ u₀ : ℂ, ContinuousAt G u₀ → H u₀ = G u₀) ∧
      (∀ w : ℂ, Function.Periodic G w → Function.Periodic H w) := by
  intro H
  have hlim : ∀ u₀ : ℂ, Tendsto G (𝓝[≠] u₀) (𝓝 (H u₀)) := by
    intro u₀
    obtain ⟨F, hF, hGF⟩ := hG u₀
    have ht : Tendsto G (𝓝[≠] u₀) (𝓝 (F u₀)) :=
      (hF.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
        (hGF.mono fun _ h ↦ h.symm)
    rwa [← ht.limUnder_eq] at ht
  refine ⟨fun u₀ ↦ ?_, fun u₀ hcont ↦ ?_, fun w hw u₀ ↦ ?_⟩
  · obtain ⟨F, hF, hGF⟩ := hG u₀
    obtain ⟨U, hU_prop, hU_open, hu₀U⟩ := eventually_nhds_iff.mp
      ((eventually_nhdsWithin_iff.mp hGF).and hF.eventually_analyticAt)
    have hHF : H =ᶠ[𝓝 u₀] F := by
      filter_upwards [hU_open.mem_nhds hu₀U] with v hv
      have hGFv : ∀ᶠ z in 𝓝[≠] v, G z = F z := by
        by_cases hvu : v = u₀
        · subst hvu; exact hGF
        · filter_upwards [mem_nhdsWithin_of_mem_nhds (hU_open.mem_nhds hv),
            mem_nhdsWithin_of_mem_nhds (isOpen_compl_singleton.mem_nhds hvu)] with z hzU hzu
          exact (hU_prop z hzU).1 hzu
      have ht : Tendsto G (𝓝[≠] v) (𝓝 (F v)) :=
        ((hU_prop v hv).2.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
          (hGFv.mono fun _ h ↦ h.symm)
      exact ht.limUnder_eq
    exact hF.differentiableAt.congr_of_eventuallyEq hHF
  · exact (hcont.tendsto.mono_left nhdsWithin_le_nhds).limUnder_eq
  · have hadd : Tendsto (fun z : ℂ ↦ z + w) (𝓝[≠] u₀) (𝓝[≠] (u₀ + w)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · exact (continuousAt_id.add continuousAt_const).tendsto.mono_left nhdsWithin_le_nhds
      · exact eventually_nhdsWithin_of_forall fun z (hz : z ≠ u₀) heq ↦ hz (add_right_cancel heq)
    have h1 : Tendsto G (𝓝[≠] u₀) (𝓝 (H (u₀ + w))) := by
      simpa [Function.comp_def, hw _] using (hlim (u₀ + w)).comp hadd
    exact tendsto_nhds_unique h1 (hlim u₀)

/-- Generic separation predicate on a tuple `x : Fin m → ℂ` with respect to `f` and shift `δ`:
for all `i ≠ j`, `f(x_i - x_j)` and `f(x_i - x_j ± δ)` and `f(x_i - x_j ± 2δ)` are nonzero. -/
def GoodX (m : ℕ) (f : ℂ → ℂ) (x : Fin m → ℂ) (δ : ℂ) : Prop :=
  ∀ i j : Fin m, i ≠ j →
    f (x i - x j) ≠ 0 ∧ f (x i - x j + δ) ≠ 0 ∧ f (x i - x j - δ) ≠ 0 ∧
      f (x i - x j + 2 * δ) ≠ 0 ∧ f (x i - x j - 2 * δ) ≠ 0

/-- Expansion lemma for `RuijsenaarsMacdonald.GoodX`. -/
theorem goodX_iff (m : ℕ) (f : ℂ → ℂ) (x : Fin m → ℂ) (δ : ℂ) :
    GoodX m f x δ ↔ ∀ i j : Fin m, i ≠ j →
      f (x i - x j) ≠ 0 ∧ f (x i - x j + δ) ≠ 0 ∧ f (x i - x j - δ) ≠ 0 ∧
        f (x i - x j + 2 * δ) ≠ 0 ∧ f (x i - x j - 2 * δ) ≠ 0 :=
  Iff.rfl

/-- Pulling back `RuijsenaarsMacdonald.GoodX` along an injective index map preserves `GoodX`. -/
theorem goodX_comp_injective {m k : ℕ} {f : ℂ → ℂ} {x : Fin m → ℂ} {δ : ℂ}
    (hx : GoodX m f x δ) {e : Fin k → Fin m} (he : Function.Injective e) :
    GoodX k f (x ∘ e) δ := fun i j hij ↦
  hx (e i) (e j) (fun h ↦ hij (he h))

/-- `RuijsenaarsMacdonald.GoodX` is invariant under negating `δ`. -/
theorem goodX_neg {m : ℕ} {f : ℂ → ℂ} {x : Fin m → ℂ} {δ : ℂ}
    (hx : GoodX m f x δ) : GoodX m f x (-δ) := fun a b hab ↦ by
  have h := hx a b hab
  refine ⟨h.1, ?_, ?_, ?_, ?_⟩ <;>
    [simpa [sub_eq_add_neg] using h.2.2.1; simpa [sub_eq_add_neg] using h.2.1;
      simpa [sub_eq_add_neg, mul_neg] using h.2.2.2.2;
      simpa [sub_eq_add_neg, mul_neg] using h.2.2.2.1]

/-- Embedding of `Fin n` onto `{k : Fin (n + 2) | k ≠ 0 ∧ k ≠ j}`. -/
noncomputable def embedPair {n : ℕ} (j : Fin (n + 2)) (hj0 : j ≠ 0) :
    Fin n → Fin (n + 2) :=
  Fin.succ ∘ (j.pred hj0).succAbove

/-- `RuijsenaarsMacdonald.embedPair` is injective. -/
theorem embedPair_injective {n : ℕ} {j : Fin (n + 2)} (hj0 : j ≠ 0) :
    Function.Injective (embedPair j hj0) :=
  (Fin.succ_injective (n := n + 1)).comp Fin.succAbove_right_injective

private lemma embedPair_ne_zero {n : ℕ} {j : Fin (n + 2)} (hj0 : j ≠ 0) (a : Fin n) :
    embedPair j hj0 a ≠ 0 :=
  Fin.succ_ne_zero _

private lemma embedPair_ne_j {n : ℕ} {j : Fin (n + 2)} (hj0 : j ≠ 0) (a : Fin n) :
    embedPair j hj0 a ≠ j := fun h ↦
  Fin.succAbove_ne (j.pred hj0) a (Fin.succ_injective (n := n + 1) (by simpa [embedPair] using h))

private lemma image_embedPair_univ {n : ℕ} {j : Fin (n + 2)} (hj0 : j ≠ 0) :
    Finset.univ.image (embedPair j hj0) = (Finset.univ : Finset (Fin (n + 2))) \ {0, j} := by
  ext k
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_sdiff,
    Finset.mem_insert, Finset.mem_singleton, not_or]
  refine ⟨by rintro ⟨a, rfl⟩; exact ⟨embedPair_ne_zero hj0 a, embedPair_ne_j hj0 a⟩, ?_⟩
  rintro ⟨hk0, hkj⟩
  obtain ⟨a, ha⟩ := Fin.exists_succAbove_eq (x := k.pred hk0) (y := j.pred hj0)
    (fun h ↦ hkj (by rw [← Fin.succ_pred k hk0, h, Fin.succ_pred]))
  exact ⟨a, by simp [embedPair, ha]⟩

private lemma prod_insert_zero_j {n : ℕ} {j : Fin (n + 2)} (hj0 : j ≠ 0)
    (S : Finset (Fin n)) (h : Fin (n + 2) → Fin (n + 2) → ℂ) :
    let e := embedPair j hj0
    let S' := S.image e
    let T' := (Finset.univ \ S).image e
    (∏ a ∈ insert 0 S', ∏ b ∈ Finset.univ \ insert 0 S', h a b =
      h 0 j * (∏ b ∈ T', h 0 b) * (∏ a ∈ S', h a j) * (∏ a ∈ S', ∏ b ∈ T', h a b)) ∧
    (∏ a ∈ insert j S', ∏ b ∈ Finset.univ \ insert j S', h a b =
      h j 0 * (∏ b ∈ T', h j b) * (∏ a ∈ S', h a 0) * (∏ a ∈ S', ∏ b ∈ T', h a b)) := by
  intro e S' T'
  have he_inj : Function.Injective e := embedPair_injective hj0
  have h0S : (0 : Fin (n + 2)) ∉ S' := by
    simp only [S', Finset.mem_image, not_exists, not_and]; intro a _; exact embedPair_ne_zero hj0 a
  have hjS : j ∉ S' := by
    simp only [S', Finset.mem_image, not_exists, not_and]; intro a _; exact embedPair_ne_j hj0 a
  have h0T : (0 : Fin (n + 2)) ∉ T' := by
    simp only [T', Finset.mem_image, not_exists, not_and]; intro a _; exact embedPair_ne_zero hj0 a
  have hjT : j ∉ T' := by
    simp only [T', Finset.mem_image, not_exists, not_and]; intro a _; exact embedPair_ne_j hj0 a
  have hdisj : ∀ k ∈ Finset.univ \ ({0, j} : Finset (Fin (n + 2))), k ∈ S' ↔ k ∉ T' := by
    intro k hk
    rw [← image_embedPair_univ hj0, Finset.mem_image] at hk
    obtain ⟨a, _, rfl⟩ := hk
    constructor
    · rintro hS hT
      obtain ⟨a₁, ha₁, ha₁'⟩ := Finset.mem_image.mp hS
      obtain ⟨a₂, ha₂, ha₂'⟩ := Finset.mem_image.mp hT
      exact (Finset.mem_sdiff.mp ha₂).2 (he_inj (ha₂'.trans ha₁'.symm) ▸ ha₁)
    · intro hT
      by_cases haS : a ∈ S
      · exact Finset.mem_image_of_mem _ haS
      · exact absurd (Finset.mem_image_of_mem _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, haS⟩)) hT
  have hcomp0 : Finset.univ \ insert 0 S' = insert j T' := by
    ext k
    by_cases hk0 : k = 0 <;> by_cases hkj : k = j
    · exact False.elim (hj0 (hkj.symm.trans hk0))
    · simp [hk0, hj0.symm, h0T]
    · simp [hkj, hj0, hjS]
    · simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, true_and, hk0,
        hkj, false_or]
      exact (hdisj k (by simp [hk0, hkj])).not_left
  have hcompj : Finset.univ \ insert j S' = insert 0 T' := by
    ext k
    by_cases hk0 : k = 0 <;> by_cases hkj : k = j
    · exact False.elim (hj0 (hkj.symm.trans hk0))
    · simp [hk0, hj0.symm, h0S]
    · simp [hkj, hj0, hjT]
    · simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, true_and, hk0,
        hkj, false_or]
      exact (hdisj k (by simp [hk0, hkj])).not_left
  refine ⟨?_, ?_⟩
  · rw [hcomp0, Finset.prod_insert h0S, Finset.prod_insert hjT]
    simp_rw [Finset.prod_insert hjT]; rw [Finset.prod_mul_distrib]; ring
  · rw [hcompj, Finset.prod_insert hjS, Finset.prod_insert h0T]
    simp_rw [Finset.prod_insert h0T]; rw [Finset.prod_mul_distrib]; ring

private lemma sum_filter_powersetCard_insert_zero_or_j {n p : ℕ} (hp0 : 0 < p)
    (j : Fin (n + 2)) (hj0 : j ≠ 0) (g : Finset (Fin (n + 2)) → ℂ) :
    let P := (Finset.univ : Finset (Fin (n + 2))).powersetCard p
    let e := embedPair j hj0
    (∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard (p - 1), g (insert 0 (S.image e)) =
      ∑ I ∈ P.filter (fun I ↦ 0 ∈ I ∧ j ∉ I), g I) ∧
    (∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard (p - 1), g (insert j (S.image e)) =
      ∑ I ∈ P.filter (fun I ↦ 0 ∉ I ∧ j ∈ I), g I) := by
  intro P e
  have he_inj : Function.Injective e := embedPair_injective hj0
  have hbij (a b : Fin (n + 2)) (hab : a ≠ b) (ha : ∀ s, e s ≠ a) (hb : ∀ s, e s ≠ b)
      (hsub : ∀ k, k ≠ a → k ≠ b → ∃ s, e s = k) :
      ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard (p - 1), g (insert a (S.image e)) =
        ∑ I ∈ P.filter (fun I ↦ a ∈ I ∧ b ∉ I), g I := by
    refine Finset.sum_bij (fun S _ ↦ insert a (S.image e)) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro S hS
      rw [Finset.mem_powersetCard] at hS
      have haS : a ∉ S.image e := by
        simp only [Finset.mem_image, not_exists, not_and]; intro s _; exact ha s
      simp only [P, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and,
        Finset.mem_insert, Finset.mem_image, true_or]
      refine ⟨?_, ?_⟩
      · rw [Finset.card_insert_of_notMem haS, Finset.card_image_of_injective _ he_inj, hS.2]; omega
      · rintro (h | ⟨s, _, hs⟩)
        · exact hab h.symm
        · exact hb s hs
    · intro S₁ _ S₂ _ h
      have ha₁ : a ∉ S₁.image e := by
        simp only [Finset.mem_image, not_exists, not_and]; intro s _; exact ha s
      have ha₂ : a ∉ S₂.image e := by
        simp only [Finset.mem_image, not_exists, not_and]; intro s _; exact ha s
      have h' := congrArg (fun T ↦ T.erase a) h
      simp only [Finset.erase_insert ha₁, Finset.erase_insert ha₂] at h'
      exact Finset.image_injective he_inj h'
    · intro I hI
      simp only [P, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hI
      obtain ⟨hcard, haI, hbI⟩ := hI
      let S : Finset (Fin n) := Finset.univ.filter (fun s ↦ e s ∈ I.erase a)
      have hSe : S.image e = I.erase a := by
        ext k
        simp only [S, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_erase]
        refine ⟨by rintro ⟨s, ⟨hka, hkI⟩, rfl⟩; exact ⟨hka, hkI⟩, fun ⟨hka, hkI⟩ ↦ ?_⟩
        obtain ⟨s, rfl⟩ := hsub k hka (fun h ↦ hbI (h ▸ hkI))
        exact ⟨s, ⟨hka, hkI⟩, rfl⟩
      refine ⟨S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩,
        by rw [hSe, Finset.insert_erase haI]⟩
      have hc := congrArg Finset.card hSe
      rw [Finset.card_image_of_injective _ he_inj, Finset.card_erase_of_mem haI, hcard] at hc
      exact hc
  have hmem : ∀ k : Fin (n + 2), k ≠ 0 → k ≠ j → ∃ s, e s = k := fun k hk0 hkj ↦ by
    have hm : k ∈ (Finset.univ : Finset (Fin (n + 2))) \ {0, j} := by simp [hk0, hkj]
    rw [← image_embedPair_univ hj0, Finset.mem_image] at hm
    obtain ⟨s, _, rfl⟩ := hm; exact ⟨s, rfl⟩
  refine ⟨hbij 0 j hj0.symm (embedPair_ne_zero hj0) (embedPair_ne_j hj0) hmem, ?_⟩
  rw [hbij j 0 hj0 (embedPair_ne_j hj0) (embedPair_ne_zero hj0) fun k hkj hk0 ↦ hmem k hk0 hkj]
  exact Finset.sum_congr (by ext; simp [and_comm]) fun _ _ ↦ rfl

private lemma sum_powersetCard_split_zero_j {n p : ℕ} (hp0 : 0 < p)
    (j : Fin (n + 2)) (hj0 : j ≠ 0) (g : Finset (Fin (n + 2)) → ℂ) :
    let P := (Finset.univ : Finset (Fin (n + 2))).powersetCard p
    let e := embedPair j hj0
    ∑ I ∈ P, g I =
      ∑ I ∈ P.filter (fun I ↦ (0 ∈ I ↔ j ∈ I)), g I +
        ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard (p - 1), g (insert 0 (S.image e)) +
        ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard (p - 1), g (insert j (S.image e)) := by
  intro P e
  have h1 := (Finset.sum_filter_add_sum_filter_not P (fun I ↦ (0 ∈ I ↔ j ∈ I)) g).symm
  have h2 := (Finset.sum_filter_add_sum_filter_not (P.filter (fun I ↦ ¬(0 ∈ I ↔ j ∈ I)))
    (fun I ↦ 0 ∈ I ∧ j ∉ I) g).symm
  have hsplit : ∑ I ∈ P, g I =
      ∑ I ∈ P.filter (fun I ↦ (0 ∈ I ↔ j ∈ I)), g I +
        ∑ I ∈ P.filter (fun I ↦ 0 ∈ I ∧ j ∉ I), g I +
        ∑ I ∈ P.filter (fun I ↦ 0 ∉ I ∧ j ∈ I), g I := by
    rw [h1, h2, add_assoc]
    congr 1; congr 1 <;> exact Finset.sum_congr (by ext I; simp; tauto) fun _ _ ↦ rfl
  obtain ⟨h10, h01⟩ := sum_filter_powersetCard_insert_zero_or_j hp0 j hj0 g
  rw [hsplit, h10, h01]

private lemma prod_image_embedPair_commRatio {n : ℕ} (f : ℂ → ℂ) (x : Fin (n + 2) → ℂ)
    (κ δ : ℂ) (j : Fin (n + 2)) (hj0 : j ≠ 0) (S : Finset (Fin n)) :
    let e := embedPair j hj0
    (∏ a ∈ S.image e, ∏ b ∈ (Finset.univ \ S).image e, commRatio f (x a - x b) κ δ) =
      ∏ a ∈ S, ∏ b ∈ Finset.univ \ S, commRatio f (x (e a) - x (e b)) κ δ := by
  intro e
  have he_inj : Function.Injective e := embedPair_injective hj0
  rw [Finset.prod_image (fun a _ b _ h ↦ he_inj h)]
  exact Finset.prod_congr rfl fun a _ ↦ Finset.prod_image (fun a _ b _ h ↦ he_inj h)

private lemma prod_insert_zero_j_update {n : ℕ} (f : ℂ → ℂ) (x : Fin (n + 2) → ℂ)
    {j : Fin (n + 2)} (hj0 : j ≠ 0) (S : Finset (Fin n)) (u κ δ : ℂ) :
    let e := embedPair j hj0
    let S' := S.image e
    let T' := (Finset.univ \ S).image e
    (∏ a ∈ insert 0 S', ∏ b ∈ Finset.univ \ insert 0 S',
        commRatio f (Function.update x 0 u a - Function.update x 0 u b) κ δ =
      commRatio f (u - x j) κ δ * (∏ b ∈ T', commRatio f (u - x b) κ δ) *
        (∏ a ∈ S', commRatio f (x a - x j) κ δ) *
        (∏ a ∈ S', ∏ b ∈ T', commRatio f (x a - x b) κ δ)) ∧
    (∏ a ∈ insert j S', ∏ b ∈ Finset.univ \ insert j S',
        commRatio f (Function.update x 0 u a - Function.update x 0 u b) κ δ =
      commRatio f (x j - u) κ δ * (∏ b ∈ T', commRatio f (x j - x b) κ δ) *
        (∏ a ∈ S', commRatio f (x a - u) κ δ) *
        (∏ a ∈ S', ∏ b ∈ T', commRatio f (x a - x b) κ δ)) := by
  intro e S' T'
  have hfac := prod_insert_zero_j hj0 S fun a b ↦
    commRatio f (Function.update x 0 u a - Function.update x 0 u b) κ δ
  have hx_0j : Function.update x 0 u 0 - Function.update x 0 u j = u - x j := by
    simp [Function.update_of_ne hj0]
  have hx_j0 : Function.update x 0 u j - Function.update x 0 u 0 = x j - u := by
    simp [Function.update_of_ne hj0]
  have hx_up : ∀ c ∈ S' ∪ T', Function.update x 0 u c = x c := fun c hc ↦ by
    rcases Finset.mem_union.mp hc with hc | hc <;>
      · obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hc
        rw [Function.update_of_ne (embedPair_ne_zero hj0 s)]
  have h0b : (∏ b ∈ T', commRatio f (Function.update x 0 u 0 - Function.update x 0 u b) κ δ) =
      ∏ b ∈ T', commRatio f (u - x b) κ δ :=
    Finset.prod_congr rfl fun b hb ↦ by
      rw [Function.update_self, hx_up b (Finset.mem_union_right S' hb)]
  have haj : (∏ a ∈ S', commRatio f (Function.update x 0 u a - Function.update x 0 u j) κ δ) =
      ∏ a ∈ S', commRatio f (x a - x j) κ δ :=
    Finset.prod_congr rfl fun a ha ↦ by
      rw [hx_up a (Finset.mem_union_left T' ha), Function.update_of_ne hj0]
  have hjb : (∏ b ∈ T', commRatio f (Function.update x 0 u j - Function.update x 0 u b) κ δ) =
      ∏ b ∈ T', commRatio f (x j - x b) κ δ :=
    Finset.prod_congr rfl fun b hb ↦ by
      rw [Function.update_of_ne hj0, hx_up b (Finset.mem_union_right S' hb)]
  have ha0 : (∏ a ∈ S', commRatio f (Function.update x 0 u a - Function.update x 0 u 0) κ δ) =
      ∏ a ∈ S', commRatio f (x a - u) κ δ :=
    Finset.prod_congr rfl fun a ha ↦ by
      rw [hx_up a (Finset.mem_union_left T' ha), Function.update_self]
  have hab : (∏ a ∈ S', ∏ b ∈ T',
      commRatio f (Function.update x 0 u a - Function.update x 0 u b) κ δ) =
      ∏ a ∈ S', ∏ b ∈ T', commRatio f (x a - x b) κ δ :=
    Finset.prod_congr rfl fun a ha ↦ Finset.prod_congr rfl fun b hb ↦ by
      rw [hx_up a (Finset.mem_union_left T' ha), hx_up b (Finset.mem_union_right S' hb)]
  exact ⟨by rw [hfac.1, hx_0j, h0b, haj, hab], by rw [hfac.2, hx_j0, hjb, ha0, hab]⟩

private lemma deriv_sub_const_at {f : ℂ → ℂ} (hf_diff : Differentiable ℂ f) (a : ℂ) :
    deriv (fun u ↦ f (u - a)) a = deriv f 0 := by
  have hd : HasDerivAt (fun u ↦ f (u - a)) (deriv f 0) a := by
    simpa only [Function.comp_def, id_eq, mul_one] using
      (hf_diff 0).hasDerivAt.comp_of_eq a ((hasDerivAt_id a).sub_const a) (sub_self a).symm
  exact hd.deriv

private lemma exists_analyticAt_at_xj {n p : ℕ} (hp0 : 0 < p) {f : ℂ → ℂ}
    (hf_diff : Differentiable ℂ f) (hf0 : f 0 = 0) (hdf0 : deriv f 0 ≠ 0)
    (hf_neg : ∀ w, f (-w) = -f w)
    (x : Fin (n + 2) → ℂ) (κ δ : ℂ) (hx : GoodX (n + 2) f x δ) (hδ : f δ ≠ 0)
    (j : Fin (n + 2)) (hj0 : j ≠ 0) :
    ∃ F : ℂ → ℂ, AnalyticAt ℂ F (x j) ∧
      ∀ᶠ u in 𝓝[≠] (x j), ruijsenaarsCommSum f p (Function.update x 0 u) κ δ = F u := by
  let P := (Finset.univ : Finset (Fin (n + 2))).powersetCard p
  let e := embedPair j hj0
  let P' := (Finset.univ : Finset (Fin n)).powersetCard (p - 1)
  have hx_mem (k : Fin (n + 2)) (hkj : k ≠ j) :
      f (x j - x k) ≠ 0 ∧ f (x j - x k + δ) ≠ 0 ∧ f (x k - x j) ≠ 0 ∧ f (x k - x j + δ) ≠ 0 :=
    ⟨(hx j k hkj.symm).1, (hx j k hkj.symm).2.1, (hx k j hkj).1, (hx k j hkj).2.1⟩
  have hA_an : AnalyticAt ℂ (fun u ↦ ∑ I ∈ P.filter (fun I ↦ (0 ∈ I ↔ j ∈ I)),
      ∏ a ∈ I, ∏ b ∈ Finset.univ \ I,
        commRatio f (Function.update x 0 u a - Function.update x 0 u b) κ δ) (x j) := by
    refine analyticAt_commSum_update hf_diff x κ δ _ fun I hI a ha b hb ↦ ?_
    have hIiff := (Finset.mem_filter.mp hI).2
    have hbu := (Finset.mem_sdiff.mp hb).2
    refine ⟨fun ha0 ↦ ?_, fun hb0 ↦ ?_⟩
    · have hm := hx_mem b (fun h ↦ hbu (h ▸ hIiff.mp (ha0 ▸ ha))); exact ⟨hm.1, hm.2.1⟩
    · have hm := hx_mem a (fun h ↦ hbu (hb0 ▸ hIiff.mpr (h ▸ ha))); exact ⟨hm.2.2.1, hm.2.2.2⟩
  let N₁ : Finset (Fin n) → ℂ → ℂ := fun S u ↦
    let S' := S.image e; let T' := (Finset.univ \ S).image e
    ((f (u - x j + κ) * f (u - x j + δ - κ)) / f (u - x j + δ)) *
      (∏ b ∈ T', commRatio f (u - x b) κ δ) * (∏ a ∈ S', commRatio f (x a - x j) κ δ) *
      (∏ a ∈ S', ∏ b ∈ T', commRatio f (x a - x b) κ δ)
  let N₂ : Finset (Fin n) → ℂ → ℂ := fun S u ↦
    let S' := S.image e; let T' := (Finset.univ \ S).image e
    ((f (u - x j - κ) * f (u - x j - δ + κ)) / f (u - x j - δ)) *
      (∏ b ∈ T', commRatio f (x j - x b) κ δ) * (∏ a ∈ S', commRatio f (x a - u) κ δ) *
      (∏ a ∈ S', ∏ b ∈ T', commRatio f (x a - x b) κ δ)
  have hN_an : AnalyticAt ℂ (fun u ↦ ∑ S ∈ P', (N₁ S u + N₂ S u)) (x j) := by
    have han : ∀ c : ℂ, AnalyticAt ℂ (fun u ↦ f (u - x j + c)) (x j) := fun c ↦
      (hf_diff.analyticAt _).comp ((analyticAt_id.sub analyticAt_const).add analyticAt_const)
    refine Finset.analyticAt_fun_sum _ fun S _ ↦ AnalyticAt.add ?_ ?_
    · have hq : AnalyticAt ℂ (fun u ↦
          (f (u - x j + κ) * f (u - x j + (δ - κ))) / f (u - x j + δ)) (x j) :=
        ((han κ).mul (han (δ - κ))).div (han δ) (by simpa using hδ)
      have hq' : AnalyticAt ℂ (fun u ↦
          (f (u - x j + κ) * f (u - x j + δ - κ)) / f (u - x j + δ)) (x j) := by
        simpa only [add_sub_assoc] using hq
      have hp : AnalyticAt ℂ (fun u ↦
          ∏ b ∈ (Finset.univ \ S).image e, commRatio f (u - x b) κ δ) (x j) := by
        refine Finset.analyticAt_fun_prod _ fun b hb ↦ ?_
        obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hb
        have hm := hx_mem (e s) (embedPair_ne_j hj0 s)
        exact analyticAt_commRatio hf_diff (analyticAt_id.sub analyticAt_const) hm.1 hm.2.1
      exact ((hq'.mul hp).mul analyticAt_const).mul analyticAt_const
    · have hnegδ : f (-δ) ≠ 0 := by rw [hf_neg]; exact neg_ne_zero.mpr hδ
      have hq : AnalyticAt ℂ (fun u ↦
          (f (u - x j + (-κ)) * f (u - x j + (κ - δ))) / f (u - x j + (-δ))) (x j) :=
        ((han (-κ)).mul (han (κ - δ))).div (han (-δ)) (by simpa using hnegδ)
      have hq' : AnalyticAt ℂ (fun u ↦
          (f (u - x j - κ) * f (u - x j - δ + κ)) / f (u - x j - δ)) (x j) := by
        convert hq using 2 with u; ring_nf
      have hp : AnalyticAt ℂ (fun u ↦
          ∏ a ∈ S.image e, commRatio f (x a - u) κ δ) (x j) := by
        refine Finset.analyticAt_fun_prod _ fun a ha ↦ ?_
        obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp ha
        have hm := hx_mem (e s) (embedPair_ne_j hj0 s)
        exact analyticAt_commRatio hf_diff (analyticAt_const.sub analyticAt_id) hm.2.2.1 hm.2.2.2
      exact ((hq'.mul analyticAt_const).mul hp).mul analyticAt_const
  have hN0 : (∑ S ∈ P', (N₁ S (x j) + N₂ S (x j))) = 0 := by
    refine Finset.sum_eq_zero fun S _ ↦ ?_
    dsimp only [N₁, N₂]; simp only [sub_self, zero_add, zero_sub]
    have hneg_quot : (f (-κ) * f (-δ + κ)) / f (-δ) = -(f κ * f (δ - κ) / f δ) := by
      rw [show -δ + κ = -(δ - κ) by ring, hf_neg, hf_neg, hf_neg]; ring
    rw [hneg_quot]; ring
  have hD_an : AnalyticAt ℂ (fun u ↦ f (u - x j)) (x j) :=
    (hf_diff.analyticAt _).comp (analyticAt_id.sub analyticAt_const)
  have hdD : deriv (fun u ↦ f (u - x j)) (x j) ≠ 0 := by
    rw [deriv_sub_const_at hf_diff]; exact hdf0
  obtain ⟨F, hF_an, hF_eq⟩ := analyticAt_add_dslope_div hA_an hN_an hD_an hN0
    (by rw [sub_self, hf0]) hdD
  refine ⟨F, hF_an, hF_eq.mono fun u hu ↦ ?_⟩
  rw [← hu, ruijsenaarsCommSum_eq_sum_commRatio, sum_powersetCard_split_zero_j hp0 j hj0]
  have hS_eq : ∀ S ∈ P',
      (∏ a ∈ insert 0 (S.image e), ∏ b ∈ Finset.univ \ insert 0 (S.image e),
          commRatio f (Function.update x 0 u a - Function.update x 0 u b) κ δ) +
        (∏ a ∈ insert j (S.image e), ∏ b ∈ Finset.univ \ insert j (S.image e),
          commRatio f (Function.update x 0 u a - Function.update x 0 u b) κ δ) =
      (N₁ S u + N₂ S u) / f (u - x j) := by
    intro S _
    have hfac := prod_insert_zero_j_update f x hj0 S u κ δ
    have hx_0j : commRatio f (u - x j) κ δ =
        ((f (u - x j + κ) * f (u - x j + δ - κ)) / f (u - x j + δ)) / f (u - x j) := by
      simp only [commRatio_def]; rw [div_div, mul_comm (f (u - x j + δ))]
    have hx_j0 : commRatio f (x j - u) κ δ =
        ((f (u - x j - κ) * f (u - x j - δ + κ)) / f (u - x j - δ)) / f (u - x j) := by
      rw [show x j - u = -(u - x j) by ring, commRatio_neg hf_neg, commRatio_neg_params,
        div_div, mul_comm (f (u - x j - δ))]
    rw [hfac.1, hfac.2, hx_0j, hx_j0]; simp only [N₁, N₂]; ring
  have hsum : (∑ S ∈ P',
      ∏ a ∈ insert 0 (S.image e), ∏ b ∈ Finset.univ \ insert 0 (S.image e),
        commRatio f (Function.update x 0 u a - Function.update x 0 u b) κ δ) +
      (∑ S ∈ P',
      ∏ a ∈ insert j (S.image e), ∏ b ∈ Finset.univ \ insert j (S.image e),
        commRatio f (Function.update x 0 u a - Function.update x 0 u b) κ δ) =
      (∑ S ∈ P', (N₁ S u + N₂ S u)) / f (u - x j) := by
    rw [← Finset.sum_add_distrib, Finset.sum_congr rfl hS_eq, ← Finset.sum_div]
  rw [add_assoc, hsum, Finset.sum_add_distrib]

private lemma exists_analyticAt_at_xj_sub_delta {n p : ℕ} (hp0 : 0 < p) {f : ℂ → ℂ}
    (hf_diff : Differentiable ℂ f) (hf0 : f 0 = 0) (hdf0 : deriv f 0 ≠ 0)
    (hf_neg : ∀ w, f (-w) = -f w)
    (x : Fin (n + 2) → ℂ) (κ δ : ℂ) (hx : GoodX (n + 2) f x δ)
    (hδ : f δ ≠ 0) (h2δ : f (2 * δ) ≠ 0) (j : Fin (n + 2)) (hj0 : j ≠ 0)
    (hIH : ruijsenaarsCommSum f (p - 1) (x ∘ embedPair j hj0) κ δ =
      ruijsenaarsCommSum f (p - 1) (x ∘ embedPair j hj0) (-κ) (-δ)) :
    ∃ F : ℂ → ℂ, AnalyticAt ℂ F (x j - δ) ∧
      ∀ᶠ u in 𝓝[≠] (x j - δ),
        ruijsenaarsCommSum f p (Function.update x 0 u) κ δ -
          ruijsenaarsCommSum f p (Function.update x 0 u) (-κ) (-δ) = F u := by
  let P := (Finset.univ : Finset (Fin (n + 2))).powersetCard p
  let e := embedPair j hj0
  let P' := (Finset.univ : Finset (Fin n)).powersetCard (p - 1)
  have hnegδ : f (-δ) ≠ 0 := by rw [hf_neg]; exact neg_ne_zero.mpr hδ
  have hneg2δ : f (-2 * δ) ≠ 0 := by
    rw [show -2 * δ = -(2 * δ) by ring, hf_neg]; exact neg_ne_zero.mpr h2δ
  have hx_mem (k : Fin (n + 2)) (hkj : k ≠ j) :
      f (x j - δ - x k) ≠ 0 ∧ f (x j - δ - x k + δ) ≠ 0 ∧ f (x j - δ - x k - δ) ≠ 0 ∧
        f (x k - (x j - δ)) ≠ 0 ∧ f (x k - (x j - δ) + δ) ≠ 0 ∧
        f (x k - (x j - δ) - δ) ≠ 0 := by
    have hjk := hx j k hkj.symm; have hkj' := hx k j hkj
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [show x j - δ - x k = x j - x k - δ by ring]; exact hjk.2.2.1
    · rw [show x j - δ - x k + δ = x j - x k by ring]; exact hjk.1
    · rw [show x j - δ - x k - δ = x j - x k - 2 * δ by ring]; exact hjk.2.2.2.2
    · rw [show x k - (x j - δ) = x k - x j + δ by ring]; exact hkj'.2.1
    · rw [show x k - (x j - δ) + δ = x k - x j + 2 * δ by ring]; exact hkj'.2.2.2.1
    · rw [show x k - (x j - δ) - δ = x k - x j by ring]; exact hkj'.1
  have hA1_an : AnalyticAt ℂ (fun u ↦
      ∑ I ∈ P.filter (fun I ↦ (0 ∈ I ↔ j ∈ I)) ∪ P.filter (fun I ↦ 0 ∉ I ∧ j ∈ I),
        ∏ a ∈ I, ∏ b ∈ Finset.univ \ I,
          commRatio f (Function.update x 0 u a - Function.update x 0 u b) κ δ) (x j - δ) := by
    refine analyticAt_commSum_update hf_diff x κ δ _ fun I hI a ha b hb ↦ ?_
    have hI' : ¬(0 ∈ I ∧ j ∉ I) := by
      simp only [Finset.mem_union, Finset.mem_filter] at hI
      rcases hI with ⟨_, h⟩ | ⟨_, h⟩ <;> tauto
    have hbu := (Finset.mem_sdiff.mp hb).2
    refine ⟨fun ha0 ↦ ?_, fun hb0 ↦ ?_⟩
    · have hm := hx_mem b (fun h ↦ hI' ⟨ha0 ▸ ha, h ▸ hbu⟩); exact ⟨hm.1, hm.2.1⟩
    · by_cases haj : a = j
      · rw [haj]
        exact ⟨by simpa using hδ, by rw [show x j - (x j - δ) + δ = 2 * δ by ring]; exact h2δ⟩
      · have hm := hx_mem a haj; exact ⟨hm.2.2.2.1, hm.2.2.2.2.1⟩
  have hA2_an : AnalyticAt ℂ (fun u ↦
      ∑ I ∈ P.filter (fun I ↦ (0 ∈ I ↔ j ∈ I)) ∪ P.filter (fun I ↦ 0 ∈ I ∧ j ∉ I),
        ∏ a ∈ I, ∏ b ∈ Finset.univ \ I,
          commRatio f (Function.update x 0 u a - Function.update x 0 u b) (-κ) (-δ))
      (x j - δ) := by
    refine analyticAt_commSum_update hf_diff x (-κ) (-δ) _ fun I hI a ha b hb ↦ ?_
    have hI' : ¬(0 ∉ I ∧ j ∈ I) := by
      simp only [Finset.mem_union, Finset.mem_filter] at hI
      rcases hI with ⟨_, h⟩ | ⟨_, h⟩ <;> tauto
    have hbu := (Finset.mem_sdiff.mp hb).2
    refine ⟨fun ha0 ↦ ?_, fun hb0 ↦ ?_⟩
    · by_cases hbj : b = j
      · rw [hbj]
        exact ⟨by simpa using hnegδ,
          by rw [show x j - δ - x j + -δ = -2 * δ by ring]; exact hneg2δ⟩
      · have hm := hx_mem b hbj
        exact ⟨hm.1, by rw [show x j - δ - x b + -δ = x j - δ - x b - δ by ring]; exact hm.2.2.1⟩
    · have hm := hx_mem a (fun h ↦ hI' ⟨fun h0 ↦ hbu (hb0 ▸ h0), h ▸ ha⟩)
      exact ⟨hm.2.2.2.1,
        by rw [show x a - (x j - δ) + -δ = x a - (x j - δ) - δ by ring]; exact hm.2.2.2.2.2⟩
  let N₁ : Finset (Fin n) → ℂ → ℂ := fun S u ↦
    let S' := S.image e; let T' := (Finset.univ \ S).image e
    ((f (u - x j + κ) * f (u - x j + δ - κ)) / f (u - x j)) *
      (∏ b ∈ T', commRatio f (u - x b) κ δ) * (∏ a ∈ S', commRatio f (x a - x j) κ δ) *
      (∏ a ∈ S', ∏ b ∈ T', commRatio f (x a - x b) κ δ)
  let N₂ : Finset (Fin n) → ℂ → ℂ := fun S u ↦
    let S' := S.image e; let T' := (Finset.univ \ S).image e
    (-(f (x j - u - κ) * f (x j - u - δ + κ)) / f (x j - u)) *
      (∏ b ∈ T', commRatio f (x j - x b) (-κ) (-δ)) *
      (∏ a ∈ S', commRatio f (x a - u) (-κ) (-δ)) *
      (∏ a ∈ S', ∏ b ∈ T', commRatio f (x a - x b) (-κ) (-δ))
  have hN_an : AnalyticAt ℂ (fun u ↦ ∑ S ∈ P', (N₁ S u - N₂ S u)) (x j - δ) := by
    refine Finset.analyticAt_fun_sum _ fun S _ ↦ AnalyticAt.sub ?_ ?_
    · have han : ∀ c : ℂ, AnalyticAt ℂ (fun u ↦ f (u - x j + c)) (x j - δ) := fun c ↦
        (hf_diff.analyticAt _).comp ((analyticAt_id.sub analyticAt_const).add analyticAt_const)
      have hq : AnalyticAt ℂ (fun u ↦
          (f (u - x j + κ) * f (u - x j + (δ - κ))) / f (u - x j + 0)) (x j - δ) :=
        ((han κ).mul (han (δ - κ))).div (han 0) (by simpa using hnegδ)
      have hq' : AnalyticAt ℂ (fun u ↦
          (f (u - x j + κ) * f (u - x j + δ - κ)) / f (u - x j)) (x j - δ) := by
        convert hq using 2 with u; simp [add_sub_assoc]
      have hp : AnalyticAt ℂ (fun u ↦
          ∏ b ∈ (Finset.univ \ S).image e, commRatio f (u - x b) κ δ) (x j - δ) := by
        refine Finset.analyticAt_fun_prod _ fun b hb ↦ ?_
        obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hb
        have hm := hx_mem (e s) (embedPair_ne_j hj0 s)
        exact analyticAt_commRatio hf_diff (analyticAt_id.sub analyticAt_const) hm.1 hm.2.1
      exact ((hq'.mul hp).mul analyticAt_const).mul analyticAt_const
    · have han : ∀ c : ℂ, AnalyticAt ℂ (fun u ↦ f (x j - u + c)) (x j - δ) := fun c ↦
        (hf_diff.analyticAt _).comp ((analyticAt_const.sub analyticAt_id).add analyticAt_const)
      have hq : AnalyticAt ℂ (fun u ↦
          -((f (x j - u + (-κ)) * f (x j - u + (κ - δ))) / f (x j - u + 0))) (x j - δ) :=
        (((han (-κ)).mul (han (κ - δ))).div (han 0) (by simpa using hδ)).neg
      have hq' : AnalyticAt ℂ (fun u ↦
          -(f (x j - u - κ) * f (x j - u - δ + κ)) / f (x j - u)) (x j - δ) := by
        convert hq using 2 with u; rw [neg_div]; ring_nf
      have hp : AnalyticAt ℂ (fun u ↦
          ∏ a ∈ S.image e, commRatio f (x a - u) (-κ) (-δ)) (x j - δ) := by
        refine Finset.analyticAt_fun_prod _ fun a ha ↦ ?_
        obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp ha
        have hm := hx_mem (e s) (embedPair_ne_j hj0 s)
        exact analyticAt_commRatio hf_diff (analyticAt_const.sub analyticAt_id) hm.2.2.2.1
          (by rw [show x (e s) - (x j - δ) + -δ = x (e s) - (x j - δ) - δ by ring]
              exact hm.2.2.2.2.2)
      exact ((hq'.mul analyticAt_const).mul hp).mul analyticAt_const
  have hN0 : (∑ S ∈ P', (N₁ S (x j - δ) - N₂ S (x j - δ))) = 0 := by
    let c₀ : ℂ := -(f κ * f (δ - κ) / f δ)
    let g_all : ℂ := ∏ a : Fin n, commRatio f (x (e a) - x j) κ δ
    have hN1_val : ∀ S ∈ P', N₁ S (x j - δ) =
        c₀ * g_all * ∏ a ∈ S, ∏ b ∈ Finset.univ \ S, commRatio f (x (e a) - x (e b)) κ δ := by
      intro S _; dsimp only [N₁]
      have hc : (f (x j - δ - x j + κ) * f (x j - δ - x j + δ - κ)) / f (x j - δ - x j) = c₀ := by
        rw [show x j - δ - x j + κ = -(δ - κ) by ring,
          show x j - δ - x j + δ - κ = -κ by ring,
          show x j - δ - x j = -δ by ring, hf_neg, hf_neg, hf_neg]
        simp only [c₀]; ring
      have hb_eq : (∏ b ∈ (Finset.univ \ S).image e, commRatio f (x j - δ - x b) κ δ) =
          ∏ b ∈ Finset.univ \ S, commRatio f (x (e b) - x j) κ δ := by
        rw [Finset.prod_image (fun a _ b _ h ↦ embedPair_injective hj0 h)]
        refine Finset.prod_congr rfl fun b _ ↦ ?_
        rw [show x j - δ - x (e b) = -(x (e b) - x j + δ) by ring, commRatio_neg hf_neg,
          commRatio_neg_params, show x (e b) - x j + δ - κ = x (e b) - x j + δ - κ by ring,
          show x (e b) - x j + δ - δ + κ = x (e b) - x j + κ by ring,
          show x (e b) - x j + δ - δ = x (e b) - x j by ring]
        simp only [commRatio_def]; ring
      have ha_eq : (∏ a ∈ S.image e, commRatio f (x a - x j) κ δ) =
          ∏ a ∈ S, commRatio f (x (e a) - x j) κ δ :=
        Finset.prod_image (fun a _ b _ h ↦ embedPair_injective hj0 h)
      rw [hc, hb_eq, ha_eq, prod_image_embedPair_commRatio f x κ δ j hj0 S]
      have hprod_all : (∏ a ∈ S, commRatio f (x (e a) - x j) κ δ) *
          (∏ b ∈ Finset.univ \ S, commRatio f (x (e b) - x j) κ δ) = g_all := by
        rw [← Finset.compl_eq_univ_sdiff, Finset.prod_mul_prod_compl]
      linear_combination (c₀ * (∏ a ∈ S, ∏ b ∈ Finset.univ \ S,
        commRatio f (x (e a) - x (e b)) κ δ)) * hprod_all
    have hN2_val : ∀ S ∈ P', N₂ S (x j - δ) =
        c₀ * g_all *
          ∏ a ∈ S, ∏ b ∈ Finset.univ \ S, commRatio f (x (e a) - x (e b)) (-κ) (-δ) := by
      intro S _; dsimp only [N₂]
      have hc : -(f (x j - (x j - δ) - κ) * f (x j - (x j - δ) - δ + κ)) / f (x j - (x j - δ)) =
          c₀ := by
        rw [show x j - (x j - δ) - κ = δ - κ by ring,
          show x j - (x j - δ) - δ + κ = κ by ring, show x j - (x j - δ) = δ by ring]
        simp only [c₀]; ring
      have hb_eq : (∏ b ∈ (Finset.univ \ S).image e, commRatio f (x j - x b) (-κ) (-δ)) =
          ∏ b ∈ Finset.univ \ S, commRatio f (x (e b) - x j) κ δ := by
        rw [Finset.prod_image (fun a _ b _ h ↦ embedPair_injective hj0 h)]
        refine Finset.prod_congr rfl fun b _ ↦ ?_
        rw [show x j - x (e b) = -(x (e b) - x j) by ring, commRatio_neg hf_neg, neg_neg, neg_neg]
      have ha_eq : (∏ a ∈ S.image e, commRatio f (x a - (x j - δ)) (-κ) (-δ)) =
          ∏ a ∈ S, commRatio f (x (e a) - x j) κ δ := by
        rw [Finset.prod_image (fun a _ b _ h ↦ embedPair_injective hj0 h)]
        refine Finset.prod_congr rfl fun a _ ↦ ?_
        rw [commRatio_neg_params, show x (e a) - (x j - δ) - κ = x (e a) - x j + δ - κ by ring,
          show x (e a) - (x j - δ) - δ + κ = x (e a) - x j + κ by ring,
          show x (e a) - (x j - δ) - δ = x (e a) - x j by ring,
          show x (e a) - (x j - δ) = x (e a) - x j + δ by ring]
        simp only [commRatio_def]; ring
      rw [hc, hb_eq, ha_eq, prod_image_embedPair_commRatio f x (-κ) (-δ) j hj0 S]
      have hprod_all : (∏ a ∈ S, commRatio f (x (e a) - x j) κ δ) *
          (∏ b ∈ Finset.univ \ S, commRatio f (x (e b) - x j) κ δ) = g_all := by
        rw [← Finset.compl_eq_univ_sdiff, Finset.prod_mul_prod_compl]
      linear_combination (c₀ * (∏ a ∈ S, ∏ b ∈ Finset.univ \ S,
        commRatio f (x (e a) - x (e b)) (-κ) (-δ))) * hprod_all
    rw [Finset.sum_sub_distrib, Finset.sum_congr rfl hN1_val, Finset.sum_congr rfl hN2_val,
      ← Finset.mul_sum, ← Finset.mul_sum]
    exact sub_eq_zero.mpr (congrArg (c₀ * g_all * ·) hIH)
  have hD_an : AnalyticAt ℂ (fun u ↦ f (u - (x j - δ))) (x j - δ) :=
    (hf_diff.analyticAt _).comp (analyticAt_id.sub analyticAt_const)
  have hdD : deriv (fun u ↦ f (u - (x j - δ))) (x j - δ) ≠ 0 := by
    rw [deriv_sub_const_at hf_diff]; exact hdf0
  obtain ⟨F, hF_an, hF_eq⟩ := analyticAt_add_dslope_div (hA1_an.sub hA2_an) hN_an hD_an hN0
    (by rw [sub_self, hf0]) hdD
  refine ⟨F, hF_an, hF_eq.mono fun u hu ↦ ?_⟩
  rw [← hu]
  have hdisj1 : Disjoint (P.filter (fun I ↦ (0 ∈ I ↔ j ∈ I)))
      (P.filter (fun I ↦ 0 ∉ I ∧ j ∈ I)) := by
    rw [Finset.disjoint_left]; intro I h1 h2; simp only [Finset.mem_filter] at h1 h2; tauto
  have hdisj2 : Disjoint (P.filter (fun I ↦ (0 ∈ I ↔ j ∈ I)))
      (P.filter (fun I ↦ 0 ∈ I ∧ j ∉ I)) := by
    rw [Finset.disjoint_left]; intro I h1 h2; simp only [Finset.mem_filter] at h1 h2; tauto
  have hsplit1 : ruijsenaarsCommSum f p (Function.update x 0 u) κ δ =
      (∑ I ∈ P.filter (fun I ↦ (0 ∈ I ↔ j ∈ I)) ∪ P.filter (fun I ↦ 0 ∉ I ∧ j ∈ I),
        ∏ a ∈ I, ∏ b ∈ Finset.univ \ I,
          commRatio f (Function.update x 0 u a - Function.update x 0 u b) κ δ) +
      (∑ S ∈ P', N₁ S u) / f (u - (x j - δ)) := by
    let g₁ : Finset (Fin (n + 2)) → ℂ := fun I ↦ ∏ a ∈ I, ∏ b ∈ Finset.univ \ I,
      commRatio f (Function.update x 0 u a - Function.update x 0 u b) κ δ
    have hs := sum_powersetCard_split_zero_j hp0 j hj0 g₁
    have hb := (sum_filter_powersetCard_insert_zero_or_j hp0 j hj0 g₁).2
    change ruijsenaarsCommSum f p (Function.update x 0 u) κ δ =
      (∑ I ∈ P.filter (fun I ↦ (0 ∈ I ↔ j ∈ I)) ∪ P.filter (fun I ↦ 0 ∉ I ∧ j ∈ I), g₁ I) +
        (∑ S ∈ P', N₁ S u) / f (u - (x j - δ))
    rw [ruijsenaarsCommSum_eq_sum_commRatio]
    change ∑ I ∈ P, g₁ I = _
    rw [hs, hb, add_right_comm, ← Finset.sum_union hdisj1]
    congr 1; rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    change g₁ (insert 0 (S.image e)) = N₁ S u / f (u - (x j - δ))
    dsimp only [g₁]
    rw [(prod_insert_zero_j_update f x hj0 S u κ δ).1]
    have hx_0j : commRatio f (u - x j) κ δ =
        ((f (u - x j + κ) * f (u - x j + δ - κ)) / f (u - x j)) / f (u - (x j - δ)) := by
      simp only [commRatio_def, show u - (x j - δ) = u - x j + δ by ring, div_div]
    rw [hx_0j]; simp only [N₁]; ring
  have hsplit2 : ruijsenaarsCommSum f p (Function.update x 0 u) (-κ) (-δ) =
      (∑ I ∈ P.filter (fun I ↦ (0 ∈ I ↔ j ∈ I)) ∪ P.filter (fun I ↦ 0 ∈ I ∧ j ∉ I),
        ∏ a ∈ I, ∏ b ∈ Finset.univ \ I,
          commRatio f (Function.update x 0 u a - Function.update x 0 u b) (-κ) (-δ)) +
      (∑ S ∈ P', N₂ S u) / f (u - (x j - δ)) := by
    let g₂ : Finset (Fin (n + 2)) → ℂ := fun I ↦ ∏ a ∈ I, ∏ b ∈ Finset.univ \ I,
      commRatio f (Function.update x 0 u a - Function.update x 0 u b) (-κ) (-δ)
    have hs := sum_powersetCard_split_zero_j hp0 j hj0 g₂
    have hb := (sum_filter_powersetCard_insert_zero_or_j hp0 j hj0 g₂).1
    change ruijsenaarsCommSum f p (Function.update x 0 u) (-κ) (-δ) =
      (∑ I ∈ P.filter (fun I ↦ (0 ∈ I ↔ j ∈ I)) ∪ P.filter (fun I ↦ 0 ∈ I ∧ j ∉ I), g₂ I) +
        (∑ S ∈ P', N₂ S u) / f (u - (x j - δ))
    rw [ruijsenaarsCommSum_eq_sum_commRatio]
    change ∑ I ∈ P, g₂ I = _
    rw [hs, hb, ← Finset.sum_union hdisj2]
    congr 1; rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    change g₂ (insert j (S.image e)) = N₂ S u / f (u - (x j - δ))
    dsimp only [g₂]
    rw [(prod_insert_zero_j_update f x hj0 S u (-κ) (-δ)).2]
    have hx_j0 : commRatio f (x j - u) (-κ) (-δ) =
        (-(f (x j - u - κ) * f (x j - u - δ + κ)) / f (x j - u)) / f (u - (x j - δ)) := by
      rw [commRatio_neg_params, show x j - u - δ = -(u - (x j - δ)) by ring, hf_neg]
      ring
    rw [hx_j0]; simp only [N₂]; ring
  rw [hsplit1, hsplit2, Finset.sum_sub_distrib, sub_div]
  simp only [Pi.sub_apply]; ring

/-- Given an entire odd function `f` with a simple zero at `0` whose zero set is an additive
subgroup `Γ` leaving `RuijsenaarsMacdonald.commRatio f` periodic, and assuming the inductive
commutativity
identity on `(n)`-tuples after removing `0` and `j`, the commutativity difference in the first
variable `u` extends to an entire `Γ`-periodic function `H`. -/
theorem exists_entire_periodic_commDiff {n p : ℕ} (hp0 : 0 < p) {f : ℂ → ℂ}
    (Γ : AddSubgroup ℂ) (hf_diff : Differentiable ℂ f) (hf0 : f 0 = 0) (hdf0 : deriv f 0 ≠ 0)
    (hf_neg : ∀ w, f (-w) = -f w) (hf_zero : ∀ z, f z = 0 ↔ z ∈ Γ)
    (hf_per : ∀ w ∈ Γ, ∀ z κ δ, commRatio f (z + w) κ δ = commRatio f z κ δ)
    (x : Fin (n + 2) → ℂ) (κ δ : ℂ) (hx : GoodX (n + 2) f x δ)
    (hδ : f δ ≠ 0) (h2δ : f (2 * δ) ≠ 0)
    (hIH : ∀ (j : Fin (n + 2)) (hj0 : j ≠ 0),
      ruijsenaarsCommSum f (p - 1) (x ∘ embedPair j hj0) κ δ =
        ruijsenaarsCommSum f (p - 1) (x ∘ embedPair j hj0) (-κ) (-δ)) :
    let G : ℂ → ℂ := fun u ↦
      ruijsenaarsCommSum f p (Function.update x 0 u) κ δ -
        ruijsenaarsCommSum f p (Function.update x 0 u) (-κ) (-δ)
    ∃ H : ℂ → ℂ, Differentiable ℂ H ∧ (∀ w ∈ Γ, Function.Periodic H w) ∧
      (∀ u, (∀ j : Fin (n + 2), j ≠ 0 →
        f (u - x j) ≠ 0 ∧ f (u - x j + δ) ≠ 0 ∧ f (u - x j - δ) ≠ 0) → H u = G u) := by
  intro G
  have hG_per : ∀ w ∈ Γ, Function.Periodic G w := by
    intro w hw u
    have hsum_per : ∀ κ' δ',
        ruijsenaarsCommSum f p (Function.update x 0 (u + w)) κ' δ' =
          ruijsenaarsCommSum f p (Function.update x 0 u) κ' δ' := by
      intro κ' δ'
      simp only [ruijsenaarsCommSum_eq_sum_commRatio]
      refine Finset.sum_congr rfl fun I _ ↦ Finset.prod_congr rfl fun a ha ↦
        Finset.prod_congr rfl fun b hb ↦ ?_
      have hab : a ≠ b := fun h ↦ (Finset.mem_sdiff.mp hb).2 (h ▸ ha)
      by_cases ha0 : a = 0
      · subst ha0
        simp only [Function.update_self, Function.update_of_ne hab.symm, add_sub_right_comm]
        exact hf_per w hw _ κ' δ'
      · by_cases hb0 : b = 0
        · subst hb0
          simp only [Function.update_self, Function.update_of_ne ha0]
          rw [show x a - (u + w) = (x a - u) + (-w) by ring]
          exact hf_per (-w) (Γ.neg_mem hw) _ κ' δ'
        · simp [Function.update_of_ne ha0, Function.update_of_ne hb0]
    simp only [G, hsum_per κ δ, hsum_per (-κ) (-δ)]
  have hG_an_good : ∀ u₀ : ℂ, (∀ j : Fin (n + 2), j ≠ 0 →
      f (u₀ - x j) ≠ 0 ∧ f (u₀ - x j + δ) ≠ 0 ∧ f (u₀ - x j - δ) ≠ 0) →
      AnalyticAt ℂ G u₀ := by
    intro u₀ hu₀
    have h1 := analyticAt_commSum_update hf_diff x κ δ (Finset.univ.powersetCard p)
      fun I _ a ha b hb ↦ by
        have hab : a ≠ b := fun h ↦ (Finset.mem_sdiff.mp hb).2 (h ▸ ha)
        refine ⟨fun ha0 ↦ ⟨(hu₀ b (ha0 ▸ hab.symm)).1, (hu₀ b (ha0 ▸ hab.symm)).2.1⟩,
          fun hb0 ↦ ⟨?_, ?_⟩⟩
        · rw [show x a - u₀ = -(u₀ - x a) by ring, hf_neg]
          exact neg_ne_zero.mpr (hu₀ a (hb0 ▸ hab)).1
        · rw [show x a - u₀ + δ = -(u₀ - x a - δ) by ring, hf_neg]
          exact neg_ne_zero.mpr (hu₀ a (hb0 ▸ hab)).2.2
    have h2 := analyticAt_commSum_update hf_diff x (-κ) (-δ) (Finset.univ.powersetCard p)
      fun I _ a ha b hb ↦ by
        have hab : a ≠ b := fun h ↦ (Finset.mem_sdiff.mp hb).2 (h ▸ ha)
        refine ⟨fun ha0 ↦ ⟨(hu₀ b (ha0 ▸ hab.symm)).1, ?_⟩, fun hb0 ↦ ⟨?_, ?_⟩⟩
        · simpa [sub_eq_add_neg] using (hu₀ b (ha0 ▸ hab.symm)).2.2
        · rw [show x a - u₀ = -(u₀ - x a) by ring, hf_neg]
          exact neg_ne_zero.mpr (hu₀ a (hb0 ▸ hab)).1
        · rw [show x a - u₀ + -δ = -(u₀ - x a + δ) by ring, hf_neg]
          exact neg_ne_zero.mpr (hu₀ a (hb0 ▸ hab)).2.1
    exact h1.sub h2
  have hshift_analytic {u₀ u₁ : ℂ} (hw : u₁ - u₀ ∈ Γ)
      (h : ∃ F₀ : ℂ → ℂ, AnalyticAt ℂ F₀ u₁ ∧ ∀ᶠ v in 𝓝[≠] u₁, G v = F₀ v) :
      ∃ F : ℂ → ℂ, AnalyticAt ℂ F u₀ ∧ ∀ᶠ u in 𝓝[≠] u₀, G u = F u := by
    obtain ⟨F₀, hF₀, hGF₀⟩ := h
    set w := u₁ - u₀
    have hadd : Tendsto (fun u : ℂ ↦ u + w) (𝓝[≠] u₀) (𝓝[≠] u₁) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have ht : Tendsto (fun u : ℂ ↦ u + w) (𝓝 u₀) (𝓝 u₁) := by
          have hc : ContinuousAt (fun u : ℂ ↦ u + w) u₀ := continuousAt_id.add continuousAt_const
          simpa [w] using hc.tendsto
        exact ht.mono_left nhdsWithin_le_nhds
      · exact eventually_nhdsWithin_of_forall fun u (hu : u ≠ u₀) heq ↦
          hu (by simp only [Set.mem_singleton_iff, w] at heq; linear_combination heq)
    refine ⟨fun u ↦ F₀ (u + w), hF₀.comp_of_eq (analyticAt_id.add analyticAt_const) (by simp [w]),
      ?_⟩
    filter_upwards [hadd.eventually hGF₀] with u hu
    rw [← hG_per w hw u]; exact hu
  have hG_an : ∀ u₀ : ℂ, ∃ F : ℂ → ℂ, AnalyticAt ℂ F u₀ ∧ ∀ᶠ u in 𝓝[≠] u₀, G u = F u := by
    intro u₀
    by_cases h1 : ∃ j : Fin (n + 2), j ≠ 0 ∧ u₀ - x j ∈ Γ
    · obtain ⟨j, hj0, hmem⟩ := h1
      apply hshift_analytic (by simpa [neg_sub] using Γ.neg_mem hmem)
      obtain ⟨F₁, hF₁, hF1⟩ := exists_analyticAt_at_xj hp0 hf_diff hf0 hdf0 hf_neg x κ δ hx hδ j hj0
      obtain ⟨F₂, hF₂, hF2⟩ := exists_analyticAt_at_xj hp0 hf_diff hf0 hdf0 hf_neg x (-κ) (-δ)
        (goodX_neg hx) (by rw [hf_neg]; exact neg_ne_zero.mpr hδ) j hj0
      exact ⟨fun v ↦ F₁ v - F₂ v, hF₁.sub hF₂,
        (hF1.and hF2).mono fun v ⟨hv1, hv2⟩ ↦ by simp [G, hv1, hv2]⟩
    · by_cases h2 : ∃ j : Fin (n + 2), j ≠ 0 ∧ u₀ - x j + δ ∈ Γ
      · obtain ⟨j, hj0, hmem⟩ := h2
        have hw : (x j - δ) - u₀ ∈ Γ := by
          simpa [show (x j - δ) - u₀ = -(u₀ - x j + δ) by ring] using Γ.neg_mem hmem
        apply hshift_analytic hw
        exact exists_analyticAt_at_xj_sub_delta hp0 hf_diff hf0 hdf0 hf_neg x κ δ hx hδ h2δ j hj0
          (hIH j hj0)
      · by_cases h3 : ∃ j : Fin (n + 2), j ≠ 0 ∧ u₀ - x j - δ ∈ Γ
        · obtain ⟨j, hj0, hmem⟩ := h3
          have hw : (x j + δ) - u₀ ∈ Γ := by
            simpa [show (x j + δ) - u₀ = -(u₀ - x j - δ) by ring] using Γ.neg_mem hmem
          apply hshift_analytic hw
          have hnegδ : f (-δ) ≠ 0 := by rw [hf_neg]; exact neg_ne_zero.mpr hδ
          have hneg2δ : f (2 * (-δ)) ≠ 0 := by
            rw [show 2 * (-δ) = -(2 * δ) by ring, hf_neg]; exact neg_ne_zero.mpr h2δ
          obtain ⟨F₀, hF₀, hGF₀⟩ := exists_analyticAt_at_xj_sub_delta hp0 hf_diff hf0 hdf0 hf_neg
            x (-κ) (-δ) (goodX_neg hx) hnegδ hneg2δ j hj0
            (by simpa only [neg_neg] using (hIH j hj0).symm)
          have hF₀' : AnalyticAt ℂ (fun v ↦ -F₀ v) (x j + δ) := by
            simpa only [show x j - (-δ) = x j + δ by ring] using hF₀.fun_neg
          refine ⟨fun v ↦ -F₀ v, hF₀', ?_⟩
          rw [show x j - (-δ) = x j + δ by ring] at hGF₀
          exact hGF₀.mono fun v hv ↦ by simp only [G, neg_neg] at hv ⊢; linear_combination -hv
        · simp only [not_exists, not_and] at h1 h2 h3
          exact ⟨G, hG_an_good u₀ (fun j hj0 ↦ ⟨mt (hf_zero _).mp (h1 j hj0),
            mt (hf_zero _).mp (h2 j hj0), mt (hf_zero _).mp (h3 j hj0)⟩),
            Eventually.of_forall fun _ ↦ rfl⟩
  obtain ⟨hH_diff, hH_cont, hH_per⟩ := differentiable_limUnder_of_exists_analyticAt hG_an
  exact ⟨fun u ↦ limUnder (𝓝[≠] u) G, hH_diff, fun w hw ↦ hH_per w (hG_per w hw),
    fun u hu ↦ hH_cont u (hG_an_good u hu).continuousAt⟩

end AnalyticInfra

/-! ### 3. Density and Generic Locus -/

section Density

/-- The nonvanishing locus of `f ∘ L` for a nonzero entire function `f` and an affine functional
`L` admitting a unit-slope shift direction is open and dense. -/
theorem isOpen_dense_ne_zero_affine {E : Type*}
    [TopologicalSpace E] [AddCommMonoid E] [Module ℂ E]
    [ContinuousAdd E] [ContinuousSMul ℂ E]
    {f : ℂ → ℂ} (hf_diff : Differentiable ℂ f) (hf_ne : ∃ z₀ : ℂ, f z₀ ≠ 0)
    {L : E → ℂ} (hL_cont : Continuous L) (v : E)
    (hL_shift : ∀ (p : E) (t : ℂ), L (p + t • v) = L p + t) :
    IsOpen {p : E | f (L p) ≠ 0} ∧ Dense {p : E | f (L p) ≠ 0} := by
  refine ⟨isOpen_compl_singleton.preimage (hf_diff.continuous.comp hL_cont), fun p ↦ ?_⟩
  have hf_an : AnalyticOnNhd ℂ f Set.univ := fun z _ ↦ hf_diff.analyticAt z
  obtain ⟨z₀, hfz₀⟩ := hf_ne
  have hev : ∀ᶠ z in nhdsWithin (L p) {L p}ᶜ, f z ≠ 0 := Filter.not_frequently.mp fun h ↦
    hfz₀ (hf_an.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ
      (Set.mem_univ (L p)) h (Set.mem_univ z₀))
  have htend_add : Tendsto (fun t : ℂ ↦ L p + t) (nhdsWithin (0 : ℂ) {(0 : ℂ)}ᶜ)
      (nhdsWithin (L p) {L p}ᶜ) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within (fun t : ℂ ↦ L p + t) ?_
      (eventually_nhdsWithin_of_forall fun t ht ↦ by simpa using ht)
    have hc : ContinuousAt (fun t : ℂ ↦ L p + t) 0 := continuousAt_const.add continuousAt_id
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hev_t : ∀ᶠ t in nhdsWithin (0 : ℂ) {0}ᶜ, p + t • v ∈ {q : E | f (L q) ≠ 0} := by
    filter_upwards [htend_add.eventually hev] with t ht
    simpa [Set.mem_ofPred_eq, hL_shift p t] using ht
  have htend_p : Tendsto (fun t : ℂ ↦ p + t • v) (nhdsWithin (0 : ℂ) {0}ᶜ) (nhds p) := by
    have h0 : p + (0 : ℂ) • v = p := by simp
    conv_rhs => rw [← h0]
    exact ((continuous_const.add
      (continuous_id.smul continuous_const)).continuousAt.tendsto).mono_left nhdsWithin_le_nhds
  exact mem_closure_of_tendsto htend_p hev_t

/-- Finite intersections of open dense sets are open and dense. -/
theorem isOpen_dense_biInter {α E : Type*} [TopologicalSpace E]
    (s : Finset α) (P : α → Set E) (h : ∀ a ∈ s, IsOpen (P a) ∧ Dense (P a)) :
    IsOpen (⋂ a ∈ s, P a) ∧ Dense (⋂ a ∈ s, P a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [isOpen_univ, dense_univ]
  | @insert a s _ ih =>
    have ha' := h a (Finset.mem_insert_self a s)
    have ih' := ih fun b hb ↦ h b (Finset.mem_insert_of_mem hb)
    have hset : (⋂ x ∈ insert a s, P x) = P a ∩ ⋂ x ∈ s, P x := by ext y; simp
    rw [hset]
    exact ⟨ha'.1.inter ih'.1, ha'.2.inter_of_isOpen_left ih'.2 ha'.1⟩

/-- Generic nonvanishing condition on parameters `(κ, δ)` up to order `m`. -/
def GoodKD (f : ℂ → ℂ) (m : ℕ) (κ δ : ℂ) : Prop :=
  f δ ≠ 0 ∧ f (2 * δ) ≠ 0 ∧
    ∀ k : ℤ, -(m : ℤ) ≤ k → k ≤ m → (k ≠ 0 → f ((k : ℂ) * κ) ≠ 0) ∧
      f ((k : ℂ) * κ + δ) ≠ 0 ∧ f ((k : ℂ) * κ - δ) ≠ 0 ∧
      f ((k : ℂ) * κ + 2 * δ) ≠ 0 ∧ f ((k : ℂ) * κ - 2 * δ) ≠ 0

/-- Expansion lemma for `RuijsenaarsMacdonald.GoodKD`. -/
theorem goodKD_iff (f : ℂ → ℂ) (m : ℕ) (κ δ : ℂ) :
    GoodKD f m κ δ ↔ f δ ≠ 0 ∧ f (2 * δ) ≠ 0 ∧
      ∀ k : ℤ, -(m : ℤ) ≤ k → k ≤ m → (k ≠ 0 → f ((k : ℂ) * κ) ≠ 0) ∧
        f ((k : ℂ) * κ + δ) ≠ 0 ∧ f ((k : ℂ) * κ - δ) ≠ 0 ∧
        f ((k : ℂ) * κ + 2 * δ) ≠ 0 ∧ f ((k : ℂ) * κ - 2 * δ) ≠ 0 :=
  Iff.rfl

/-- Generic locus of triples `(x, κ, δ)` satisfying `GoodKD f m κ δ` and `GoodX m f x δ`. -/
def GoodTuple (f : ℂ → ℂ) (m : ℕ) : Set ((Fin m → ℂ) × ℂ × ℂ) :=
  {p | GoodKD f m p.2.1 p.2.2 ∧ GoodX m f p.1 p.2.2}

/-- Membership expansion for `RuijsenaarsMacdonald.GoodTuple`. -/
theorem mem_goodTuple_iff (f : ℂ → ℂ) (m : ℕ) (p : (Fin m → ℂ) × ℂ × ℂ) :
    p ∈ GoodTuple f m ↔ GoodKD f m p.2.1 p.2.2 ∧ GoodX m f p.1 p.2.2 :=
  Iff.rfl

/-- For any nonzero entire function `f`, `RuijsenaarsMacdonald.GoodTuple f m` is open and dense. -/
theorem isOpen_dense_goodTuple {f : ℂ → ℂ} (hf_diff : Differentiable ℂ f)
    (hf_ne : ∃ z₀ : ℂ, f z₀ ≠ 0) (m : ℕ) :
    IsOpen (GoodTuple f m) ∧ Dense (GoodTuple f m) := by
  classical
  let coeffs : Finset ℤ := {0, 1, -1, 2, -2}
  let Skd : Finset (ℤ × ℤ) :=
    (Finset.Icc (-(m : ℤ)) m ×ˢ coeffs).filter (fun ab ↦ ab ≠ (0, 0))
  let Sx : Finset (Fin m × Fin m × ℤ) :=
    (Finset.univ ×ˢ Finset.univ ×ˢ coeffs).filter (fun ijc ↦ ijc.1 ≠ ijc.2.1)
  let Ukd := ⋂ ab ∈ Skd,
    {p : (Fin m → ℂ) × ℂ × ℂ | f ((ab.1 : ℂ) * p.2.1 + (ab.2 : ℂ) * p.2.2) ≠ 0}
  let Ux := ⋂ ijc ∈ Sx,
    {p : (Fin m → ℂ) × ℂ × ℂ | f (p.1 ijc.1 - p.1 ijc.2.1 + (ijc.2.2 : ℂ) * p.2.2) ≠ 0}
  have hUkd : IsOpen Ukd ∧ Dense Ukd := by
    refine isOpen_dense_biInter Skd _ fun ab hab ↦ ?_
    have hab0 : ab ≠ (0, 0) := (Finset.mem_filter.mp hab).2
    by_cases hb : ab.2 ≠ 0
    · have hbC : (ab.2 : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hb
      refine isOpen_dense_ne_zero_affine hf_diff hf_ne
        (L := fun p : (Fin m → ℂ) × ℂ × ℂ ↦ (ab.1 : ℂ) * p.2.1 + (ab.2 : ℂ) * p.2.2)
        ((continuous_const.mul (continuous_fst.comp continuous_snd)).add
          (continuous_const.mul (continuous_snd.comp continuous_snd)))
        (0, 0, (ab.2 : ℂ)⁻¹) fun p t ↦ ?_
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
        mul_zero, add_zero]
      calc (ab.1 : ℂ) * p.2.1 + (ab.2 : ℂ) * (p.2.2 + t * (ab.2 : ℂ)⁻¹)
          = (ab.1 : ℂ) * p.2.1 + (ab.2 : ℂ) * p.2.2 + t * ((ab.2 : ℂ) * (ab.2 : ℂ)⁻¹) := by ring
        _ = (ab.1 : ℂ) * p.2.1 + (ab.2 : ℂ) * p.2.2 + t := by rw [mul_inv_cancel₀ hbC, mul_one]
    · have ha : ab.1 ≠ 0 := fun h ↦ hab0 (Prod.ext h (not_not.mp hb))
      have haC : (ab.1 : ℂ) ≠ 0 := Int.cast_ne_zero.mpr ha
      refine isOpen_dense_ne_zero_affine hf_diff hf_ne
        (L := fun p : (Fin m → ℂ) × ℂ × ℂ ↦ (ab.1 : ℂ) * p.2.1 + (ab.2 : ℂ) * p.2.2)
        ((continuous_const.mul (continuous_fst.comp continuous_snd)).add
          (continuous_const.mul (continuous_snd.comp continuous_snd)))
        (0, (ab.1 : ℂ)⁻¹, 0) fun p t ↦ ?_
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
        mul_zero, add_zero]
      calc (ab.1 : ℂ) * (p.2.1 + t * (ab.1 : ℂ)⁻¹) + (ab.2 : ℂ) * p.2.2
          = (ab.1 : ℂ) * p.2.1 + (ab.2 : ℂ) * p.2.2 + t * ((ab.1 : ℂ) * (ab.1 : ℂ)⁻¹) := by ring
        _ = (ab.1 : ℂ) * p.2.1 + (ab.2 : ℂ) * p.2.2 + t := by rw [mul_inv_cancel₀ haC, mul_one]
  have hUx : IsOpen Ux ∧ Dense Ux := by
    refine isOpen_dense_biInter Sx _ fun ijc hijc ↦ ?_
    have hij : ijc.1 ≠ ijc.2.1 := (Finset.mem_filter.mp hijc).2
    refine isOpen_dense_ne_zero_affine hf_diff hf_ne
      (L := fun p : (Fin m → ℂ) × ℂ × ℂ ↦ p.1 ijc.1 - p.1 ijc.2.1 + (ijc.2.2 : ℂ) * p.2.2)
      ((((continuous_apply ijc.1).comp continuous_fst).sub
        ((continuous_apply ijc.2.1).comp continuous_fst)).add
        (continuous_const.mul (continuous_snd.comp continuous_snd)))
      (Function.update (0 : Fin m → ℂ) ijc.1 1, 0, 0) fun p t ↦ ?_
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, Function.update_self, Function.update_of_ne hij.symm,
      Pi.zero_apply, mul_one, mul_zero, add_zero]
    ring
  have heq : GoodTuple f m = Ukd ∩ Ux := by
    ext p
    simp only [GoodTuple, GoodKD, GoodX, Ukd, Ux, Set.mem_inter_iff, Set.mem_iInter,
      Set.mem_ofPred_eq, Skd, Sx, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
      Finset.mem_univ, true_and, ne_eq, coeffs, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hδ, h2δ, hk⟩, hx⟩
      refine ⟨fun ab ⟨⟨⟨hm1, hm2⟩, hc⟩, hab0⟩ ↦ ?_, fun ijc ⟨hc, hij⟩ ↦ ?_⟩
      · have hkm := hk ab.1 hm1 hm2
        rcases hc with hc | hc | hc | hc | hc <;> rw [hc]
        · have ha0 : ab.1 ≠ 0 := fun h ↦ hab0 (Prod.ext h hc)
          simpa using hkm.1 ha0
        · simpa using hkm.2.1
        · simpa [sub_eq_add_neg] using hkm.2.2.1
        · simpa using hkm.2.2.2.1
        · simpa [sub_eq_add_neg] using hkm.2.2.2.2
      · have hix := hx ijc.1 ijc.2.1 hij
        rcases hc with hc | hc | hc | hc | hc <;> rw [hc]
        · simpa using hix.1
        · simpa using hix.2.1
        · simpa [sub_eq_add_neg] using hix.2.2.1
        · simpa using hix.2.2.2.1
        · simpa [sub_eq_add_neg] using hix.2.2.2.2
    · rintro ⟨hkd, hx⟩
      have h0_mem : (-(m : ℤ) ≤ 0 ∧ 0 ≤ (m : ℤ)) := ⟨by omega, by omega⟩
      refine ⟨⟨?_, ?_, fun k hk1 hk2 ↦ ⟨fun hk0 ↦ ?_, ?_, ?_, ?_, ?_⟩⟩,
        fun i j hij ↦ ⟨?_, ?_, ?_, ?_, ?_⟩⟩
      · simpa using hkd (0, 1) ⟨⟨h0_mem, by simp⟩, by simp⟩
      · simpa using hkd (0, 2) ⟨⟨h0_mem, by simp⟩, by simp⟩
      · simpa using hkd (k, 0) ⟨⟨⟨hk1, hk2⟩, by simp⟩, fun h ↦ hk0 (congrArg Prod.fst h)⟩
      · simpa using hkd (k, 1) ⟨⟨⟨hk1, hk2⟩, by simp⟩, by simp⟩
      · simpa [sub_eq_add_neg] using hkd (k, -1) ⟨⟨⟨hk1, hk2⟩, by simp⟩, by simp⟩
      · simpa using hkd (k, 2) ⟨⟨⟨hk1, hk2⟩, by simp⟩, by simp⟩
      · simpa [sub_eq_add_neg] using hkd (k, -2) ⟨⟨⟨hk1, hk2⟩, by simp⟩, by simp⟩
      · simpa using hx (i, j, 0) ⟨by simp, hij⟩
      · simpa using hx (i, j, 1) ⟨by simp, hij⟩
      · simpa [sub_eq_add_neg] using hx (i, j, -1) ⟨by simp, hij⟩
      · simpa using hx (i, j, 2) ⟨by simp, hij⟩
      · simpa [sub_eq_add_neg] using hx (i, j, -2) ⟨by simp, hij⟩
  rw [heq]
  exact ⟨hUkd.1.inter hUx.1, hUkd.2.inter_of_isOpen_left hUx.2 hUkd.1⟩

/-- Continuity extension of `RuijsenaarsMacdonald.ruijsenaarsCommSum` commutativity from
`GoodTuple f m`
to all tuples `(x, κ, δ)` where the denominators `f(x_i - x_j)` and `f(x_i - x_j ± δ)` do not
vanish. -/
theorem ruijsenaarsCommSum_eq_neg_of_dense_goodTuple {f : ℂ → ℂ}
    (hf_diff : Differentiable ℂ f) (hf_ne : ∃ z₀ : ℂ, f z₀ ≠ 0) {m : ℕ} (p_card : ℕ)
    (hgen : ∀ q ∈ GoodTuple f m,
      ruijsenaarsCommSum f p_card q.1 q.2.1 q.2.2 =
        ruijsenaarsCommSum f p_card q.1 (-q.2.1) (-q.2.2))
    (x : Fin m → ℂ) (κ δ : ℂ)
    (h0 : ∀ i j : Fin m, i ≠ j → f (x i - x j) ≠ 0)
    (h1 : ∀ i j : Fin m, i ≠ j → f (x i - x j + δ) ≠ 0)
    (h2 : ∀ i j : Fin m, i ≠ j → f (x i - x j - δ) ≠ 0) :
    ruijsenaarsCommSum f p_card x κ δ = ruijsenaarsCommSum f p_card x (-κ) (-δ) := by
  have hU_dense : Dense (GoodTuple f m) := (isOpen_dense_goodTuple hf_diff hf_ne m).2
  have hcont : ∀ (s : ℂ),
      (∀ i j : Fin m, i ≠ j → f (x i - x j + s * δ) ≠ 0) →
      ContinuousAt (fun q : (Fin m → ℂ) × ℂ × ℂ ↦
        ruijsenaarsCommSum f p_card q.1 (s * q.2.1) (s * q.2.2)) (x, κ, δ) := by
    intro s hs
    simp only [ruijsenaarsCommSum_def]
    refine tendsto_finsetSum _ fun I _ ↦ tendsto_finsetProd _ fun i hi ↦
      tendsto_finsetProd _ fun j hj ↦ ?_
    have hij : i ≠ j := fun h ↦ (Finset.mem_sdiff.mp hj).2 (h ▸ hi)
    have hdiff_cont : Continuous (fun q : (Fin m → ℂ) × ℂ × ℂ ↦ q.1 i - q.1 j) :=
      ((continuous_apply i).comp continuous_fst).sub ((continuous_apply j).comp continuous_fst)
    have hκ_cont : Continuous (fun q : (Fin m → ℂ) × ℂ × ℂ ↦ s * q.2.1) :=
      continuous_const.mul (continuous_fst.comp continuous_snd)
    have hδ_cont : Continuous (fun q : (Fin m → ℂ) × ℂ × ℂ ↦ s * q.2.2) :=
      continuous_const.mul (continuous_snd.comp continuous_snd)
    refine ContinuousAt.div ?_ ?_ (mul_ne_zero (h0 i j hij) (hs i j hij))
    · exact ((hf_diff.continuous.comp (hdiff_cont.add hκ_cont)).mul
        (hf_diff.continuous.comp ((hdiff_cont.add hδ_cont).sub hκ_cont))).continuousAt
    · exact ((hf_diff.continuous.comp hdiff_cont).mul
        (hf_diff.continuous.comp (hdiff_cont.add hδ_cont))).continuousAt
  have hcont_l : ContinuousAt
      (fun q : (Fin m → ℂ) × ℂ × ℂ ↦ ruijsenaarsCommSum f p_card q.1 q.2.1 q.2.2) (x, κ, δ) := by
    simpa using hcont 1 (by simpa using h1)
  have hcont_r : ContinuousAt
      (fun q : (Fin m → ℂ) × ℂ × ℂ ↦ ruijsenaarsCommSum f p_card q.1 (-q.2.1) (-q.2.2))
      (x, κ, δ) := by
    simpa using hcont (-1) (by simpa [sub_eq_add_neg] using h2)
  have hnebot : (nhdsWithin (x, κ, δ) (GoodTuple f m)).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (hU_dense (x, κ, δ))
  exact tendsto_nhds_unique (hcont_l.tendsto.mono_left nhdsWithin_le_nhds)
    ((hcont_r.tendsto.mono_left nhdsWithin_le_nhds).congr'
      ((eventually_nhdsWithin_of_forall fun _ hq ↦ (hgen _ hq).symm)))

end Density

end RuijsenaarsMacdonald
