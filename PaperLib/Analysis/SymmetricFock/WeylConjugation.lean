/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.SymmetricFock.Weyl

import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Weyl Conjugation, Domain Preservation, and $\mathrm{d}\Gamma(A)$ Shift Identities

Domain preservation, exact Bogoliubov-Weyl conjugation formulas, and quadratic-form bounds for
unbounded Fock-space operators conjugated by unitary Weyl operators `SymmetricFock.weylOp`:

* Preservation of $\mathcal{D}(N^{1/2})$ under `weylOp f` (`weylOp_mem_numberOpSqrt_domain`),
  with relative bounds `norm_numberOpSqrt_weylOp_le`, `norm_numberOpShiftSqrt_weylOp_le`, and the
  exact number-form shift `norm_sq_numberOpSqrt_weylOp`;
* Exact Bogoliubov-Weyl conjugation formulas for `annihilOp`, `createOp`, `fieldOp`, and
  `antiFieldOp` on $\mathcal{D}(N^{1/2})$;
* Preservation of $\mathcal{D}(\mathrm{d}\Gamma(A)^{1/2})$ under `weylOp f` for any
  self-adjoint nonnegative `A` and `f ∈ dom(A^{1/2})`, with the quadratic bound
  `‖(dGamma A)^{1/2} (W(f) Ψ)‖² ≤ 2 ‖(dGamma A)^{1/2} Ψ‖² + 2 ‖A^{1/2} f‖² ‖Ψ‖²`
  and the exact shift identity
  `‖(dGamma A)^{1/2} (W(f) Ψ)‖² = ‖(dGamma A)^{1/2} Ψ‖² + Re ⟪Ψ, φ(A f) Ψ⟫ + ‖A^{1/2} f‖² ‖Ψ‖²`
  for `f ∈ dom(A)` and `Ψ ∈ D(N^{1/2}) ∩ D((dGamma A)^{1/2})`.

## Main declarations

* `SymmetricFock.weylOp_mem_numberOpSqrt_domain`, `SymmetricFock.norm_numberOpSqrt_weylOp_le`,
  `SymmetricFock.norm_numberOpShiftSqrt_weylOp_le`, `SymmetricFock.norm_sq_numberOpSqrt_weylOp`
* `SymmetricFock.weylOp_symm_annihilOp_weylOp`, `SymmetricFock.weylOp_symm_createOp_weylOp`,
  `SymmetricFock.weylOp_symm_fieldOp_weylOp`, `SymmetricFock.weylOp_symm_antiFieldOp_weylOp`
* `SymmetricFock.dGammaBounded_expVec`, `SymmetricFock.inner_expVec_dGammaBounded_expVec`
* `SymmetricFock.weylOp_mem_dGamma_rpow_half_domain_and_le`,
  `SymmetricFock.weylOp_mem_dGamma_rpow_half_domain`,
  `SymmetricFock.norm_sq_dGamma_rpow_half_weylOp_le`,
  `SymmetricFock.norm_sq_dGamma_rpow_half_weylOp`
-/

@[expose] public section

noncomputable section

open Complex Filter Set Submodule TauCeti
open scoped ComplexConjugate ENNReal InnerProductSpace LinearPMap NNReal Topology

namespace SymmetricFock

open PaperLib.SymmetricFock

universe u

private theorem inner_self_eq_ofReal_norm_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (v : E) : ⟪v, v⟫_ℂ = ((‖v‖ ^ 2 : ℝ) : ℂ) := by
  rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl

section WeylNumberAndFields

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private theorem expCombo_eq_sum (c : H →₀ ℂ) :
    expCombo c = ∑ g ∈ c.support, c g • expVec g := by
  rw [show expCombo c = ((expComboDom c : (numberOpSqrt (H := H)).domain) : SymFock H) from rfl,
    expComboDom_eq_sum, Submodule.coe_sum]
  rfl

private theorem weylOp_expCombo_mem_numberOpSqrt_domain (f : H) (c : H →₀ ℂ) :
    weylOp f (expCombo c) ∈ (numberOpSqrt (H := H)).domain := by
  rw [expCombo_eq_sum, map_sum]
  refine Submodule.sum_mem _ fun g _ ↦ ?_
  rw [map_smul, weylOp_expVec]
  exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (expVec_mem_numberOpSqrt_domain (g + f)))

private def weylExpComboDom (f : H) (c : H →₀ ℂ) : (numberOpSqrt (H := H)).domain :=
  ⟨weylOp f (expCombo c), weylOp_expCombo_mem_numberOpSqrt_domain f c⟩

private theorem weylExpComboDom_eq_sum (f : H) (c : H →₀ ℂ) :
    weylExpComboDom f c = ∑ g ∈ c.support, (c g * weylScalar f g) •
      ⟨expVec (g + f), expVec_mem_numberOpSqrt_domain (g + f)⟩ := by
  apply Subtype.ext
  change weylOp f (expCombo c) = ↑(∑ g ∈ c.support, (c g * weylScalar f g) •
    (⟨expVec (g + f), expVec_mem_numberOpSqrt_domain (g + f)⟩ : (numberOpSqrt (H := H)).domain))
  rw [expCombo_eq_sum, map_sum, Submodule.coe_sum]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  rw [map_smul, weylOp_expVec, smul_smul]
  rfl

private lemma inner_expVec_fieldOp_expVec (f g₁ g₂ : H) :
    ⟪expVec g₁, fieldOp f ⟨expVec g₂, expVec_mem_numberOpSqrt_domain g₂⟩⟫_ℂ =
      (⟪g₁, f⟫_ℂ + ⟪f, g₂⟫_ℂ) * Complex.exp ⟪g₁, g₂⟫_ℂ := by
  have hcr : ⟪expVec g₁, createOp f ⟨expVec g₂, expVec_mem_numberOpSqrt_domain g₂⟩⟫_ℂ =
      ⟪annihilOp f ⟨expVec g₁, expVec_mem_numberOpSqrt_domain g₁⟩, expVec g₂⟫_ℂ :=
    (inner_annihilOp_eq_inner_createOp f
      ⟨expVec g₁, expVec_mem_numberOpSqrt_domain g₁⟩
      ⟨expVec g₂, expVec_mem_numberOpSqrt_domain g₂⟩).symm
  change ⟪expVec g₁, createOp f ⟨expVec g₂, expVec_mem_numberOpSqrt_domain g₂⟩ +
    annihilOp f ⟨expVec g₂, expVec_mem_numberOpSqrt_domain g₂⟩⟫_ℂ = _
  rw [inner_add_right, hcr, annihilOp_expVec, annihilOp_expVec, inner_smul_left, inner_smul_right,
    inner_expVec, inner_conj_symm, add_mul]

private theorem norm_sq_numberOpSqrt_weylOp_expCombo (f : H) (c : H →₀ ℂ) :
    ‖numberOpSqrt (weylExpComboDom f c)‖ ^ 2 =
      ‖numberOpSqrt (expComboDom c)‖ ^ 2 +
        (⟪expCombo c, fieldOp f (expComboDom c)⟫_ℂ).re +
        ‖f‖ ^ 2 * ‖expCombo c‖ ^ 2 := by
  let Φ := expComboDom c
  let WΦ := weylExpComboDom f c
  have h_id : ((‖numberOpSqrt WΦ‖ ^ 2 : ℝ) : ℂ) =
      ((‖numberOpSqrt Φ‖ ^ 2 : ℝ) : ℂ) + ⟪(Φ : SymFock H), fieldOp f Φ⟫_ℂ +
        ((‖f‖ ^ 2 : ℝ) : ℂ) * ⟪expCombo c, expCombo c⟫_ℂ := by
    rw [← inner_self_eq_ofReal_norm_sq, ← inner_self_eq_ofReal_norm_sq]
    have hNΦ : numberOpSqrt Φ = ∑ g ∈ c.support, c g •
        numberOpSqrt ⟨expVec g, expVec_mem_numberOpSqrt_domain g⟩ := by
      change (numberOpSqrt (H := H)).toFun Φ = _; rw [show Φ = _ from expComboDom_eq_sum c, map_sum]
      exact Finset.sum_congr rfl fun g _ ↦ map_smul (numberOpSqrt (H := H)).toFun _ _
    have hNWΦ : numberOpSqrt WΦ = ∑ g ∈ c.support, (c g * weylScalar f g) •
        numberOpSqrt ⟨expVec (g + f), expVec_mem_numberOpSqrt_domain (g + f)⟩ := by
      change (numberOpSqrt (H := H)).toFun WΦ = _
      rw [show WΦ = _ from weylExpComboDom_eq_sum f c, map_sum]
      exact Finset.sum_congr rfl fun g _ ↦ map_smul (numberOpSqrt (H := H)).toFun _ _
    have hfield : fieldOp f Φ =
        ∑ g ∈ c.support, c g • fieldOp f ⟨expVec g, expVec_mem_numberOpSqrt_domain g⟩ := by
      change (createOpLinear f + annihilOpLinear f) Φ = _
      rw [show Φ = _ from expComboDom_eq_sum c, map_sum]
      exact Finset.sum_congr rfl fun g _ ↦ map_smul (createOpLinear f + annihilOpLinear f) _ _
    have hΦ_coe : (Φ : SymFock H) = ∑ g ∈ c.support, c g • expVec g := expCombo_eq_sum c
    rw [hNWΦ, hNΦ, hfield, hΦ_coe, show expCombo c = _ from expCombo_eq_sum c,
      sum_inner, sum_inner, sum_inner, sum_inner, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun g₁ _ ↦ ?_
    rw [inner_sum, inner_sum, inner_sum, inner_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun g₂ _ ↦ ?_
    simp only [inner_smul_left, inner_smul_right, inner_numberOpSqrt_expVec,
      inner_expVec_fieldOp_expVec, inner_expVec, map_mul, inner_add_left, inner_add_right,
      inner_self_eq_ofReal_norm_sq f]
    have hk := weylScalar_kernel_eq f g₁ g₂
    simp only [inner_add_left, inner_add_right, inner_self_eq_ofReal_norm_sq f] at hk
    linear_combination conj (c g₁) * c g₂ *
      (⟪g₁, g₂⟫_ℂ + ⟪g₁, f⟫_ℂ + ⟪f, g₂⟫_ℂ + ((‖f‖ ^ 2 : ℝ) : ℂ)) * hk
  have hre := congrArg Complex.re h_id
  rw [inner_self_eq_ofReal_norm_sq (expCombo c)] at hre
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, zero_mul,
    sub_zero] at hre
  exact hre

private theorem norm_numberOpSqrt_weylOp_expCombo_le (f : H) (c : H →₀ ℂ) :
    ‖numberOpSqrt (weylExpComboDom f c)‖ ≤
      ‖numberOpSqrt (expComboDom c)‖ + ‖f‖ * ‖expCombo c‖ := by
  let Φ := expComboDom c
  have hre_eq : (⟪expCombo c, fieldOp f Φ⟫_ℂ).re =
      2 * (⟪annihilOp f Φ, (Φ : SymFock H)⟫_ℂ).re := by
    change (⟪(Φ : SymFock H), createOp f Φ + annihilOp f Φ⟫_ℂ).re = _
    rw [inner_add_right, ← inner_annihilOp_eq_inner_createOp f Φ Φ,
      ← inner_conj_symm (Φ : SymFock H) (annihilOp f Φ), Complex.add_re, Complex.conj_re]
    ring
  have hcs : (⟪annihilOp f Φ, (Φ : SymFock H)⟫_ℂ).re ≤ ‖annihilOp f Φ‖ * ‖expCombo c‖ :=
    (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
  have hann := norm_annihilOp_le f Φ
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), norm_sq_numberOpSqrt_weylOp_expCombo, hre_eq]
  nlinarith [mul_le_mul_of_nonneg_right hann (norm_nonneg (expCombo c))]

private theorem exists_expComboSeq_shiftSqrt (Ψ : (numberOpSqrt (H := H)).domain) :
    ∃ c : ℕ → H →₀ ℂ,
      Tendsto (fun n : ℕ ↦ ‖shiftSqrtMap (Ψ - expComboDom (c n))‖) atTop (𝓝 0) := by
  have hex : ∀ n : ℕ, ∃ c : H →₀ ℂ,
      ‖shiftSqrtMap (Ψ - expComboDom c)‖ < (1 : ℝ) / ((n : ℝ) + 1) :=
    fun n ↦ exists_expCombo_approx_shiftSqrt Ψ (by positivity)
  choose c hc using hex
  exact ⟨c, squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ (hc n).le)
    tendsto_one_div_add_atTop_nhds_zero_nat⟩

private theorem tendsto_expCombo_of_shiftSqrt {Ψ : (numberOpSqrt (H := H)).domain}
    {c : ℕ → H →₀ ℂ}
    (h : Tendsto (fun n : ℕ ↦ ‖shiftSqrtMap (Ψ - expComboDom (c n))‖) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ expCombo (c n)) atTop (𝓝 (Ψ : SymFock H)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) h
  rw [norm_sub_rev]
  exact norm_le_norm_numberOpShiftSqrt (Ψ - expComboDom (c n))

private theorem tendsto_numberOpSqrt_expCombo_of_shiftSqrt
    {Ψ : (numberOpSqrt (H := H)).domain} {c : ℕ → H →₀ ℂ}
    (h : Tendsto (fun n : ℕ ↦ ‖shiftSqrtMap (Ψ - expComboDom (c n))‖) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ numberOpSqrt (expComboDom (c n))) atTop (𝓝 (numberOpSqrt Ψ)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) h
  rw [norm_sub_rev, ← (numberOpSqrt (H := H)).map_sub]
  exact norm_numberOpSqrt_le_norm_numberOpShiftSqrt (Ψ - expComboDom (c n))

private theorem tendsto_fieldOp_expCombo_of_shiftSqrt (g : H)
    {Ψ : (numberOpSqrt (H := H)).domain} {c : ℕ → H →₀ ℂ}
    (h : Tendsto (fun n : ℕ ↦ ‖shiftSqrtMap (Ψ - expComboDom (c n))‖) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ fieldOp g (expComboDom (c n))) atTop (𝓝 (fieldOp g Ψ)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hm : Tendsto (fun n : ℕ ↦ 2 * ‖g‖ * ‖shiftSqrtMap (Ψ - expComboDom (c n))‖)
      atTop (𝓝 0) := by
    simpa only [mul_zero] using h.const_mul (2 * ‖g‖)
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hm
  rw [norm_sub_rev]
  have hmap : fieldOp g Ψ - fieldOp g (expComboDom (c n)) =
      fieldOp g (Ψ - expComboDom (c n)) :=
    ((fieldOp g).map_sub Ψ (expComboDom (c n))).symm
  rw [hmap]
  exact norm_fieldOp_le g (Ψ - expComboDom (c n))

private theorem weylOp_mem_numberOpSqrt_domain_and_bound (f : H)
    (Ψ : (numberOpSqrt (H := H)).domain) :
    ∃ hW : weylOp f (Ψ : SymFock H) ∈ (numberOpSqrt (H := H)).domain,
      ‖numberOpSqrt ⟨weylOp f (Ψ : SymFock H), hW⟩‖ ≤
        ‖numberOpSqrt Ψ‖ + ‖f‖ * ‖(Ψ : SymFock H)‖ := by
  obtain ⟨c, htend_shift⟩ := exists_expComboSeq_shiftSqrt Ψ
  have htend_val := tendsto_expCombo_of_shiftSqrt htend_shift
  have htend_N := tendsto_numberOpSqrt_expCombo_of_shiftSqrt htend_shift
  have htend_Wval : Tendsto (fun n : ℕ ↦ weylOp f (expCombo (c n)))
      atTop (𝓝 (weylOp f (Ψ : SymFock H))) :=
    (weylOp f).continuous.continuousAt.tendsto.comp htend_val
  let u : ℕ → SymFock H := fun n ↦ numberOpSqrt (weylExpComboDom f (c n))
  have hcauchy_u : CauchySeq u := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N₁, hN₁⟩ := Metric.cauchySeq_iff.mp htend_N.cauchySeq (ε / 2) (by positivity)
    obtain ⟨N₂, hN₂⟩ := Metric.cauchySeq_iff.mp htend_val.cauchySeq
      (ε / (2 * (‖f‖ + 1))) (by positivity)
    refine ⟨max N₁ N₂, fun m hm k hk ↦ ?_⟩
    rw [dist_eq_norm]
    have hdiff : u m - u k = numberOpSqrt (weylExpComboDom f (c m - c k)) := by
      dsimp [u]
      rw [← (numberOpSqrt (H := H)).map_sub]
      congr 1; apply Subtype.ext
      change weylOp f (expCombo (c m)) - weylOp f (expCombo (c k)) = weylOp f (expCombo (c m - c k))
      rw [map_sub, map_sub]
    rw [hdiff]
    have hb := norm_numberOpSqrt_weylOp_expCombo_le f (c m - c k)
    have h1 : ‖numberOpSqrt (expComboDom (c m - c k))‖ < ε / 2 := by
      rw [map_sub (expComboDom (H := H)), (numberOpSqrt (H := H)).map_sub, ← dist_eq_norm]
      exact hN₁ m ((le_max_left _ _).trans hm) k ((le_max_left _ _).trans hk)
    have h2 : ‖f‖ * ‖expCombo (c m - c k)‖ < ε / 2 := by
      rw [map_sub, ← dist_eq_norm]
      have hd := hN₂ m ((le_max_right _ _).trans hm) k ((le_max_right _ _).trans hk)
      have hpos : 0 < ‖f‖ + 1 := by positivity
      calc
        ‖f‖ * dist (expCombo (c m)) (expCombo (c k))
          ≤ (‖f‖ + 1) * dist (expCombo (c m)) (expCombo (c k)) :=
            mul_le_mul_of_nonneg_right (by linarith) dist_nonneg
        _ < (‖f‖ + 1) * (ε / (2 * (‖f‖ + 1))) := mul_lt_mul_of_pos_left hd hpos
        _ = ε / 2 := by field_simp [hpos.ne']
    linarith
  obtain ⟨ξ, hξ⟩ := cauchySeq_tendsto_of_complete hcauchy_u
  have hmem_graph : (weylOp f (Ψ : SymFock H), ξ) ∈ (numberOpSqrt (H := H)).graph :=
    isSelfAdjoint_numberOpSqrt.isClosed.mem_of_tendsto (htend_Wval.prodMk_nhds hξ) <|
      Eventually.of_forall fun n ↦ (numberOpSqrt (H := H)).mem_graph (weylExpComboDom f (c n))
  obtain ⟨⟨y, hy⟩, hy_eq, hξ_eq⟩ := (numberOpSqrt (H := H)).mem_graph_iff.mp hmem_graph
  dsimp only at hy_eq hξ_eq; subst hy_eq
  refine ⟨hy, ?_⟩
  rw [hξ_eq]
  refine le_of_tendsto_of_tendsto hξ.norm
    (htend_N.norm.add (tendsto_const_nhds.mul htend_val.norm))
    (Eventually.of_forall fun n ↦ norm_numberOpSqrt_weylOp_expCombo_le f (c n))

/-- `weylOp f` maps `(numberOpSqrt (H := H)).domain` into `(numberOpSqrt (H := H)).domain`. -/
theorem weylOp_mem_numberOpSqrt_domain (f : H) {Ψ : SymFock H}
    (hΨ : Ψ ∈ (numberOpSqrt (H := H)).domain) :
    weylOp f Ψ ∈ (numberOpSqrt (H := H)).domain :=
  (weylOp_mem_numberOpSqrt_domain_and_bound f ⟨Ψ, hΨ⟩).1

/-- Explicit relative bound `‖N^{1/2} (W(f) Ψ)‖ ≤ ‖N^{1/2} Ψ‖ + ‖f‖ * ‖Ψ‖` on
`numberOpSqrt.domain`. -/
theorem norm_numberOpSqrt_weylOp_le (f : H) (Ψ : (numberOpSqrt (H := H)).domain) :
    ‖numberOpSqrt ⟨weylOp f (Ψ : SymFock H), weylOp_mem_numberOpSqrt_domain f Ψ.property⟩‖ ≤
      ‖numberOpSqrt Ψ‖ + ‖f‖ * ‖(Ψ : SymFock H)‖ :=
  (weylOp_mem_numberOpSqrt_domain_and_bound f Ψ).2

/-- Explicit bound on `numberOpShiftSqrt` after applying `weylOp f`:
`‖(N + 1)^{1/2} (W(f) Ψ)‖ ≤ (1 + ‖f‖) * ‖(N + 1)^{1/2} Ψ‖`. -/
theorem norm_numberOpShiftSqrt_weylOp_le (f : H) (Ψ : (numberOpSqrt (H := H)).domain) :
    ‖numberOpShiftSqrt (toShiftSqrtDomain
      ⟨weylOp f (Ψ : SymFock H), weylOp_mem_numberOpSqrt_domain f Ψ.property⟩)‖ ≤
      (1 + ‖f‖) * ‖numberOpShiftSqrt (toShiftSqrtDomain Ψ)‖ := by
  let S := ‖numberOpShiftSqrt (toShiftSqrtDomain Ψ)‖
  have hS : 0 ≤ S := norm_nonneg _
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), norm_sq_toShiftSqrtDomain]
  have hN := norm_numberOpSqrt_weylOp_le f Ψ
  have h1 : ‖numberOpSqrt Ψ‖ ≤ S := norm_numberOpSqrt_le_norm_numberOpShiftSqrt Ψ
  have h2 : ‖(Ψ : SymFock H)‖ ≤ S := norm_le_norm_numberOpShiftSqrt Ψ
  have h3 : ‖weylOp f (Ψ : SymFock H)‖ = ‖(Ψ : SymFock H)‖ := (weylOp f).norm_map _
  have hN2 : ‖numberOpSqrt ⟨weylOp f
      (Ψ : SymFock H), weylOp_mem_numberOpSqrt_domain f Ψ.property⟩‖ ^ 2 ≤
      (‖numberOpSqrt Ψ‖ + ‖f‖ * ‖(Ψ : SymFock H)‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hN 2
  have hcross : ‖numberOpSqrt Ψ‖ * ‖(Ψ : SymFock H)‖ ≤ S ^ 2 := by
    nlinarith [mul_le_mul h1 h2 (norm_nonneg _) hS]
  have hpyth := norm_sq_toShiftSqrtDomain Ψ
  rw [h3]
  nlinarith [sq_nonneg ‖numberOpSqrt Ψ‖, mul_le_mul_of_nonneg_left hcross (norm_nonneg f),
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h2 2) (sq_nonneg ‖f‖)]

/-- Exact number-form shift identity on $\mathcal{D}(N^{1/2})$:
`‖N^{1/2} (W(f) Ψ)‖² = ‖N^{1/2} Ψ‖² + Re ⟪Ψ, fieldOp f Ψ⟫_ℂ + ‖f‖² ‖Ψ‖²`. -/
theorem norm_sq_numberOpSqrt_weylOp (f : H) (Ψ : (numberOpSqrt (H := H)).domain) :
    ‖numberOpSqrt ⟨weylOp f (Ψ : SymFock H), weylOp_mem_numberOpSqrt_domain f Ψ.property⟩‖ ^ 2 =
      ‖numberOpSqrt Ψ‖ ^ 2 + (⟪(Ψ : SymFock H), fieldOp f Ψ⟫_ℂ).re +
        ‖f‖ ^ 2 * ‖(Ψ : SymFock H)‖ ^ 2 := by
  obtain ⟨c, htend_shift⟩ := exists_expComboSeq_shiftSqrt Ψ
  have htend_val := tendsto_expCombo_of_shiftSqrt htend_shift
  have htend_N := tendsto_numberOpSqrt_expCombo_of_shiftSqrt htend_shift
  have htend_field := tendsto_fieldOp_expCombo_of_shiftSqrt f htend_shift
  have htend_NW : Tendsto (fun n : ℕ ↦ numberOpSqrt (weylExpComboDom f (c n)))
      atTop (𝓝 (numberOpSqrt
        ⟨weylOp f (Ψ : SymFock H), weylOp_mem_numberOpSqrt_domain f Ψ.property⟩)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (by simpa using htend_shift.const_mul (1 + ‖f‖))
    rw [norm_sub_rev]
    have hdiff : numberOpSqrt ⟨weylOp f
        (Ψ : SymFock H), weylOp_mem_numberOpSqrt_domain f Ψ.property⟩ -
        numberOpSqrt (weylExpComboDom f (c n)) =
        numberOpSqrt ⟨weylOp f ((Ψ - expComboDom (c n) : (numberOpSqrt (H := H)).domain) :
          SymFock H), weylOp_mem_numberOpSqrt_domain f (Ψ - expComboDom (c n)).property⟩ := by
      rw [← (numberOpSqrt (H := H)).map_sub]
      congr 1; apply Subtype.ext; exact (map_sub (weylOp f) _ _).symm
    rw [hdiff]
    exact (norm_numberOpSqrt_weylOp_le f (Ψ - expComboDom (c n))).trans <|
      (add_le_add (norm_numberOpSqrt_le_norm_numberOpShiftSqrt _)
        (mul_le_mul_of_nonneg_left (norm_le_norm_numberOpShiftSqrt _) (norm_nonneg f))).trans_eq
        (by simp; ring)
  have htend_rhs : Tendsto (fun n : ℕ ↦
      ‖numberOpSqrt (expComboDom (c n))‖ ^ 2 +
        (⟪expCombo (c n), fieldOp f (expComboDom (c n))⟫_ℂ).re +
        ‖f‖ ^ 2 * ‖expCombo (c n)‖ ^ 2) atTop
      (𝓝 (‖numberOpSqrt Ψ‖ ^ 2 + (⟪(Ψ : SymFock H), fieldOp f Ψ⟫_ℂ).re +
        ‖f‖ ^ 2 * ‖(Ψ : SymFock H)‖ ^ 2)) :=
    (((htend_N.norm).pow 2).add ((Complex.continuous_re.tendsto _).comp
      (htend_val.inner htend_field))).add (tendsto_const_nhds.mul ((htend_val.norm).pow 2))
  exact tendsto_nhds_unique ((htend_NW.norm).pow 2)
    (htend_rhs.congr fun n ↦ (norm_sq_numberOpSqrt_weylOp_expCombo f (c n)).symm)

/-- **Bogoliubov-Weyl shift of the annihilation operator**:
`(weylOp f).symm (annihilOp g (weylOp f Ψ)) = annihilOp g Ψ + ⟪g, f⟫_ℂ • Ψ`
for every `Ψ ∈ (numberOpSqrt (H := H)).domain`. -/
theorem weylOp_symm_annihilOp_weylOp (f g : H) (Ψ : (numberOpSqrt (H := H)).domain) :
    (weylOp f).symm (annihilOp g ⟨weylOp f (Ψ : SymFock H),
      weylOp_mem_numberOpSqrt_domain f Ψ.property⟩) =
      annihilOp g Ψ + ⟪g, f⟫_ℂ • (Ψ : SymFock H) := by
  have h_combo : ∀ c : H →₀ ℂ,
      (weylOp f).symm (annihilOp g (weylExpComboDom f c)) =
        annihilOp g (expComboDom c) + ⟪g, f⟫_ℂ • expCombo c := fun c ↦ by
    have h1 : annihilOp g (weylExpComboDom f c) =
        ∑ u ∈ c.support, (c u * weylScalar f u) • (⟪g, u + f⟫_ℂ • expVec (u + f)) := by
      change (annihilOpLinear g) (weylExpComboDom f c) = _
      rw [weylExpComboDom_eq_sum, map_sum]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [map_smul]; congr 1; exact annihilOp_expVec g (u + f)
    have h2 : annihilOp g (expComboDom c) =
        ∑ u ∈ c.support, c u • (⟪g, u⟫_ℂ • expVec u) := by
      change (annihilOpLinear g) (expComboDom c) = _
      rw [expComboDom_eq_sum, map_sum]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [map_smul]; congr 1; exact annihilOp_expVec g u
    rw [h1, h2, expCombo_eq_sum, map_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [map_smul, mul_smul, map_smul, smul_comm (⟪g, f⟫_ℂ) (c u), ← smul_add]
    congr 1
    rw [smul_comm (weylScalar f u), ← map_smul,
      show weylScalar f u • expVec (u + f) = weylOp f (expVec u) from (weylOp_expVec f u).symm,
      (weylOp f).symm_apply_apply, inner_add_right, add_smul]
  obtain ⟨c, htend_shift⟩ := exists_expComboSeq_shiftSqrt Ψ
  refine tendsto_nhds_unique (l := atTop) (f := fun n : ℕ ↦
    (weylOp f).symm (annihilOp g (weylExpComboDom f (c n)))) ?_ ?_
  · refine (weylOp f).symm.continuous.continuousAt.tendsto.comp ?_
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (by simpa using (htend_shift.const_mul (1 + ‖f‖)).const_mul ‖g‖)
    let WΨ : (numberOpSqrt (H := H)).domain :=
      ⟨weylOp f (Ψ : SymFock H), weylOp_mem_numberOpSqrt_domain f Ψ.property⟩
    let Wd : (numberOpSqrt (H := H)).domain :=
      ⟨weylOp f ((Ψ - expComboDom (c n) : (numberOpSqrt (H := H)).domain) : SymFock H),
        weylOp_mem_numberOpSqrt_domain f (Ψ - expComboDom (c n)).property⟩
    have hW_eq : weylExpComboDom f (c n) - WΨ = -Wd := by
      apply Subtype.ext
      change weylOp f (expCombo (c n)) - weylOp f (Ψ : SymFock H) = -weylOp f _
      rw [← map_sub (weylOp f), Submodule.coe_sub, ← neg_sub, ← map_neg (weylOp f)]
      rfl
    have hmap : annihilOp g (weylExpComboDom f (c n)) - annihilOp g WΨ =
        annihilOp g (weylExpComboDom f (c n) - WΨ) :=
      ((annihilOpLinear g).map_sub (weylExpComboDom f (c n)) WΨ).symm
    have hneg : annihilOp g (-Wd) = -annihilOp g Wd := (annihilOpLinear g).map_neg Wd
    change ‖annihilOp g (weylExpComboDom f (c n)) - annihilOp g WΨ‖ ≤ _
    rw [hmap, hW_eq, hneg, norm_neg]
    exact (norm_annihilOp_le_shiftSqrt g Wd).trans
      (mul_le_mul_of_nonneg_left (norm_numberOpShiftSqrt_weylOp_le f (Ψ - expComboDom (c n)))
        (norm_nonneg g))
  · simp_rw [h_combo]
    refine Tendsto.add ?_ ((tendsto_expCombo_of_shiftSqrt htend_shift).const_smul ⟪g, f⟫_ℂ)
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (by simpa using htend_shift.const_mul ‖g‖)
    have hmap : annihilOp g Ψ - annihilOp g (expComboDom (c n)) =
        annihilOp g (Ψ - expComboDom (c n)) :=
      ((annihilOpLinear g).map_sub Ψ (expComboDom (c n))).symm
    rw [norm_sub_rev, hmap]
    exact norm_annihilOp_le_shiftSqrt g (Ψ - expComboDom (c n))

/-- **Bogoliubov-Weyl shift of the creation operator**:
`(weylOp f).symm (createOp g (weylOp f Ψ)) = createOp g Ψ + ⟪f, g⟫_ℂ • Ψ`
for every `Ψ ∈ (numberOpSqrt (H := H)).domain`. -/
theorem weylOp_symm_createOp_weylOp (f g : H) (Ψ : (numberOpSqrt (H := H)).domain) :
    (weylOp f).symm (createOp g ⟨weylOp f (Ψ : SymFock H),
      weylOp_mem_numberOpSqrt_domain f Ψ.property⟩) =
      createOp g Ψ + ⟪f, g⟫_ℂ • (Ψ : SymFock H) := by
  refine ext_inner_right ℂ fun Ξ ↦ ?_
  have hd : Dense ((numberOpSqrt (H := H)).domain : Set (SymFock H)) := by
    rw [numberOpSqrt_def, fockWeightOp_domain]; exact dense_fockWeightDomain _
  have hpair : ∀ Φ : (numberOpSqrt (H := H)).domain,
      ⟪(weylOp f).symm (createOp g ⟨weylOp f (Ψ : SymFock H),
        weylOp_mem_numberOpSqrt_domain f Ψ.property⟩), (Φ : SymFock H)⟫_ℂ =
        ⟪createOp g Ψ + ⟪f, g⟫_ℂ • (Ψ : SymFock H), (Φ : SymFock H)⟫_ℂ := fun Φ ↦ by
    let WΨ : (numberOpSqrt (H := H)).domain :=
      ⟨weylOp f (Ψ : SymFock H), weylOp_mem_numberOpSqrt_domain f Ψ.property⟩
    let WΦ : (numberOpSqrt (H := H)).domain :=
      ⟨weylOp f (Φ : SymFock H), weylOp_mem_numberOpSqrt_domain f Φ.property⟩
    have h1 : ⟪(weylOp f).symm (createOp g WΨ), (Φ : SymFock H)⟫_ℂ =
        ⟪createOp g WΨ, (WΦ : SymFock H)⟫_ℂ := by
      rw [← (weylOp f).inner_map_map ((weylOp f).symm (createOp g WΨ)) (Φ : SymFock H),
        (weylOp f).apply_symm_apply]
    have hadj1 := (inner_annihilOp_eq_inner_createOp g WΦ WΨ).symm
    have hadj2 := (inner_annihilOp_eq_inner_createOp g Φ Ψ).symm
    have hc : ⟪createOp g Ψ, (Φ : SymFock H)⟫_ℂ = ⟪(Ψ : SymFock H), annihilOp g Φ⟫_ℂ := by
      rw [← inner_conj_symm, hadj2, inner_conj_symm]
    have hweyl : ⟪(Ψ : SymFock H), (weylOp f).symm (annihilOp g WΦ)⟫_ℂ =
        ⟪(Ψ : SymFock H), annihilOp g Φ + ⟪g, f⟫_ℂ • (Φ : SymFock H)⟫_ℂ :=
      congrArg (⟪(Ψ : SymFock H), ·⟫_ℂ) (weylOp_symm_annihilOp_weylOp f g Φ)
    change ⟪(weylOp f).symm (createOp g WΨ), (Φ : SymFock H)⟫_ℂ = _
    rw [h1, ← inner_conj_symm, hadj1, inner_conj_symm,
      ← (weylOp f).symm.inner_map_map (WΨ : SymFock H) (annihilOp g WΦ),
      show (weylOp f).symm (WΨ : SymFock H) = (Ψ : SymFock H) from (weylOp f).symm_apply_apply _,
      hweyl, inner_add_right, inner_smul_right, inner_add_left, inner_smul_left, hc]
    exact congrArg (fun z ↦ ⟪(Ψ : SymFock H), (annihilOpLinear g Φ : SymFock H)⟫_ℂ +
      z * ⟪(Ψ : SymFock H), (Φ : SymFock H)⟫_ℂ) (inner_conj_symm g f).symm
  obtain ⟨u, hu_mem, hu_lim⟩ := mem_closure_iff_seq_limit.mp (hd Ξ)
  exact tendsto_nhds_unique
    ((continuous_const.inner continuous_id).continuousAt.tendsto.comp hu_lim)
    (((continuous_const.inner continuous_id).continuousAt.tendsto.comp hu_lim).congr
      fun n ↦ (hpair ⟨u n, hu_mem n⟩).symm)

/-- **Bogoliubov-Weyl shift of the Segal field operator**:
`(weylOp f).symm (fieldOp g (weylOp f Ψ)) = fieldOp g Ψ + ((2 * Re ⟪g, f⟫_ℂ : ℝ) : ℂ) • Ψ`. -/
theorem weylOp_symm_fieldOp_weylOp (f g : H) (Ψ : (numberOpSqrt (H := H)).domain) :
    (weylOp f).symm (fieldOp g ⟨weylOp f (Ψ : SymFock H),
      weylOp_mem_numberOpSqrt_domain f Ψ.property⟩) =
      fieldOp g Ψ + ((2 * (⟪g, f⟫_ℂ).re : ℝ) : ℂ) • (Ψ : SymFock H) := by
  have hcr := weylOp_symm_createOp_weylOp f g Ψ
  have han := weylOp_symm_annihilOp_weylOp f g Ψ
  have hadd : ⟪f, g⟫_ℂ + ⟪g, f⟫_ℂ = ((2 * (⟪g, f⟫_ℂ).re : ℝ) : ℂ) := by
    rw [← inner_conj_symm g f, Complex.add_conj, Complex.conj_re]
  change (weylOp f).symm (createOp g ⟨weylOp f (Ψ : SymFock H),
      weylOp_mem_numberOpSqrt_domain f Ψ.property⟩ + annihilOp g ⟨weylOp f (Ψ : SymFock H),
      weylOp_mem_numberOpSqrt_domain f Ψ.property⟩) =
    (createOp g Ψ + annihilOp g Ψ) + ((2 * (⟪g, f⟫_ℂ).re : ℝ) : ℂ) • (Ψ : SymFock H)
  rw [map_add, hcr, han, ← hadd, add_smul]; abel

/-- **Bogoliubov-Weyl shift of the skew-Hermitian field generator**:
`(weylOp f).symm (antiFieldOp g (weylOp f Ψ)) =`
`antiFieldOp g Ψ + (((2 * Im ⟪f, g⟫_ℂ : ℝ) : ℂ) * Complex.I) • Ψ`. -/
theorem weylOp_symm_antiFieldOp_weylOp (f g : H) (Ψ : (numberOpSqrt (H := H)).domain) :
    (weylOp f).symm (antiFieldOp g ⟨weylOp f (Ψ : SymFock H),
      weylOp_mem_numberOpSqrt_domain f Ψ.property⟩) =
      antiFieldOp g Ψ + (((2 * (⟪f, g⟫_ℂ).im : ℝ) : ℂ) * Complex.I) • (Ψ : SymFock H) := by
  have hcr := weylOp_symm_createOp_weylOp f g Ψ
  have han := weylOp_symm_annihilOp_weylOp f g Ψ
  have hsub : ⟪f, g⟫_ℂ - ⟪g, f⟫_ℂ = ((2 * (⟪f, g⟫_ℂ).im : ℝ) : ℂ) * Complex.I := by
    rw [show ⟪g, f⟫_ℂ = conj ⟪f, g⟫_ℂ from (inner_conj_symm g f).symm]
    apply Complex.ext <;> simp [-inner_conj_symm]; ring
  change (weylOp f).symm (createOp g ⟨weylOp f (Ψ : SymFock H),
      weylOp_mem_numberOpSqrt_domain f Ψ.property⟩ - annihilOp g ⟨weylOp f (Ψ : SymFock H),
      weylOp_mem_numberOpSqrt_domain f Ψ.property⟩) =
    (createOp g Ψ - annihilOp g Ψ) +
      (((2 * (⟪f, g⟫_ℂ).im : ℝ) : ℂ) * Complex.I) • (Ψ : SymFock H)
  rw [map_sub, hcr, han, ← hsub, sub_smul]; abel

end WeylNumberAndFields

/-! ### 2. Conjugation of $\mathrm{d}\Gamma(A)^{1/2}$ by Weyl Operators -/

section WeylDGamma

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
/-- Action of `dGammaBounded B` on an exponential vector:
`dGammaBounded B (expVec g) = createOp (B g) (expVec g)`. -/
theorem dGammaBounded_expVec (B : H →L[ℂ] H) (g : H) :
    dGammaBounded B ⟨expVec g,
      numberOp_domain_le_dGammaBounded_domain B (expVec_mem_numberOp_domain g)⟩ =
      createOp (B g) ⟨expVec g, expVec_mem_numberOpSqrt_domain g⟩ := by
  refine lp.ext (funext fun n ↦ ?_)
  cases n with
  | zero =>
    rw [dGammaBounded_apply, dGammaSector_zero, zero_apply,
      show (createOp (B g) ⟨expVec g, expVec_mem_numberOpSqrt_domain g⟩) 0 = 0 from rfl]
  | succ m =>
    rw [dGammaBounded_apply,
      show (createOp (B g) ⟨expVec g, expVec_mem_numberOpSqrt_domain g⟩) (m + 1) =
        createSector m (B g) (expVec g m) from rfl,
      expVec_apply, expVec_apply, map_smul, map_smul, dGammaSector_symPow, createSector_symPow,
      smul_smul]
    have hpos : (0 : ℝ) < m + 1 := by positivity
    have hsqrt_ne : Real.sqrt (m + 1 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    have hsc : (Real.sqrt ((m + 1).factorial : ℝ))⁻¹ =
        (Real.sqrt (m.factorial : ℝ))⁻¹ * (Real.sqrt (m + 1 : ℝ))⁻¹ := by
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Real.sqrt_mul hpos.le,
        mul_inv, mul_comm]
    have hdir : dirDerivSymPow (m + 1) g (B g) =
        ((Real.sqrt (m + 1 : ℝ) : ℝ) : ℂ) • createSector m (B g) (symPow m g) := by
      rw [createSector_symPow, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hsqrt_ne,
        Complex.ofReal_one, one_smul]
    rw [hdir, smul_smul, smul_smul, hsc, Complex.ofReal_mul, mul_assoc, ← Complex.ofReal_mul,
      inv_mul_cancel₀ hsqrt_ne, Complex.ofReal_one, mul_one]

omit [CompleteSpace H] in
/-- Exponential-vector matrix element of `dGammaBounded B`:
`⟪expVec u, dGammaBounded B (expVec v)⟫_ℂ = ⟪u, B v⟫_ℂ * exp ⟪u, v⟫_ℂ`. -/
theorem inner_expVec_dGammaBounded_expVec (B : H →L[ℂ] H) (u v : H) :
    ⟪expVec u, dGammaBounded B ⟨expVec v,
      numberOp_domain_le_dGammaBounded_domain B (expVec_mem_numberOp_domain v)⟩⟫_ℂ =
      ⟪u, B v⟫_ℂ * Complex.exp ⟪u, v⟫_ℂ := by
  have hadj : ⟪expVec u, createOp (B v) ⟨expVec v, expVec_mem_numberOpSqrt_domain v⟩⟫_ℂ =
      ⟪annihilOp (B v) ⟨expVec u, expVec_mem_numberOpSqrt_domain u⟩, expVec v⟫_ℂ :=
    (inner_annihilOp_eq_inner_createOp (B v)
      ⟨expVec u, expVec_mem_numberOpSqrt_domain u⟩
      ⟨expVec v, expVec_mem_numberOpSqrt_domain v⟩).symm
  rw [dGammaBounded_expVec, hadj, annihilOp_expVec, inner_smul_left, inner_expVec,
    inner_conj_symm]

omit [CompleteSpace H] in
private theorem expCombo_mem_numberOp_domain (c : H →₀ ℂ) :
    expCombo c ∈ (numberOp (H := H)).domain := by
  rw [expCombo_eq_sum]
  exact Submodule.sum_mem _ fun g _ ↦ Submodule.smul_mem _ _ (expVec_mem_numberOp_domain g)

omit [CompleteSpace H] in
private theorem weylOp_expCombo_mem_numberOp_domain (f : H) (c : H →₀ ℂ) :
    weylOp f (expCombo c) ∈ (numberOp (H := H)).domain := by
  rw [expCombo_eq_sum, map_sum]
  refine Submodule.sum_mem _ fun g _ ↦ ?_
  rw [map_smul, weylOp_expVec]
  exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (expVec_mem_numberOp_domain (g + f)))

private theorem isSelfAdjoint_toPMap_of_nonneg {P : H →L[ℂ] H} (hP : 0 ≤ P) :
    IsSelfAdjoint ((P : H →ₗ[ℂ] H).toPMap ⊤) :=
  LinearPMap.isSelfAdjoint_toPMap_top
    (ContinuousLinearMap.nonneg_iff_isPositive.mp hP).isSelfAdjoint

private theorem norm_sq_dGamma_bounded_apply_of_mem_numberOp {B : H →L[ℂ] H} (hB : 0 ≤ B)
    {χ : SymFock H} (hχ : χ ∈ (numberOp (H := H)).domain) :
    ∃ hχ_dG : χ ∈ ((dGamma ((B : H →ₗ[ℂ] H).toPMap ⊤)
        (isSelfAdjoint_toPMap_of_nonneg hB)).rpow
        (isSelfAdjoint_dGamma _ (isSelfAdjoint_toPMap_of_nonneg hB))
        (isNonnegative_dGamma (isSelfAdjoint_toPMap_of_nonneg hB)
          (isNonnegative_toPMap_of_nonneg hB)) (1 / 2)).domain,
      ‖(dGamma ((B : H →ₗ[ℂ] H).toPMap ⊤) (isSelfAdjoint_toPMap_of_nonneg hB)).rpow
        (isSelfAdjoint_dGamma _ (isSelfAdjoint_toPMap_of_nonneg hB))
        (isNonnegative_dGamma (isSelfAdjoint_toPMap_of_nonneg hB)
          (isNonnegative_toPMap_of_nonneg hB)) (1 / 2) ⟨χ, hχ_dG⟩‖ ^ 2 =
        (⟪χ, dGammaBounded B ⟨χ, numberOp_domain_le_dGammaBounded_domain B hχ⟩⟫_ℂ).re := by
  let T := ((B : H →ₗ[ℂ] H).toPMap ⊤)
  have hB_sa : IsSelfAdjoint B := (ContinuousLinearMap.nonneg_iff_isPositive.mp hB).isSelfAdjoint
  have hT_sa := isSelfAdjoint_toPMap_of_nonneg hB
  have hT_nn := isNonnegative_toPMap_of_nonneg hB
  let D := dGamma T hT_sa
  have hD_sa := isSelfAdjoint_dGamma T hT_sa
  have hD_nn := isNonnegative_dGamma hT_sa hT_nn
  have hD_eq : D = lpDirectSum (fun n ↦
      (((dGammaSector n B : SymSector H n →L[ℂ] SymSector H n) :
        SymSector H n →ₗ[ℂ] SymSector H n).toPMap ⊤)) := by
    rw [show D = dGamma T hT_sa from rfl, dGamma_def]
    congr 1; funext n; exact dGammaSectorOp_toPMap_top hB_sa n
  have hχ_lp : χ ∈ (lpDirectSum (fun n ↦
      (((dGammaSector n B : SymSector H n →L[ℂ] SymSector H n) :
        SymSector H n →ₗ[ℂ] SymSector H n).toPMap ⊤))).domain := by
    rw [lpDirectSum_domain, mem_lpDirectSumDomain_iff]
    refine ⟨fun _ ↦ Submodule.mem_top, ?_⟩
    have hχ_dom : χ ∈ (dGammaBounded B).domain := numberOp_domain_le_dGammaBounded_domain B hχ
    change Memℓp (fun n : ℕ ↦ dGammaSector n B (χ n)) 2 at hχ_dom
    rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)] at hχ_dom
    simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hχ_dom
    exact hχ_dom
  have hχ_D : χ ∈ D.domain := by rw [hD_eq]; exact hχ_lp
  have hχ_1 : χ ∈ (D.rpow hD_sa hD_nn 1).domain := by rw [LinearPMap.rpow_one]; exact hχ_D
  have hχ_12 : χ ∈ (D.rpow hD_sa hD_nn (1 / 2)).domain :=
    LinearPMap.rpow_domain_le_of_le hD_sa hD_nn (p := 1) (q := 1 / 2)
      (by norm_num) (by norm_num) hχ_1
  refine ⟨hχ_12, ?_⟩
  have hsq := LinearPMap.norm_sq_rpow_half_eq_re_inner hD_sa hD_nn zero_lt_one ⟨χ, hχ_1⟩
  have hD_apply : D ⟨χ, hχ_D⟩ =
      dGammaBounded B ⟨χ, numberOp_domain_le_dGammaBounded_domain B hχ⟩ := by
    rw [linearPMap_congr_apply hD_eq hχ_D hχ_lp]
    exact lp.ext (funext fun n ↦ rfl)
  rw [show D.rpow hD_sa hD_nn (1 / 2) ⟨χ, hχ_12⟩ =
      D.rpow hD_sa hD_nn (1 / 2) ⟨(⟨χ, hχ_1⟩ : (D.rpow hD_sa hD_nn 1).domain),
        LinearPMap.rpow_domain_le_of_le hD_sa hD_nn (by norm_num) (by norm_num) hχ_1⟩ from rfl,
    hsq, linearPMap_congr_apply (LinearPMap.rpow_one hD_sa hD_nn) hχ_1 hχ_D, hD_apply]

private theorem inner_dGammaBounded_weylOp_expCombo {B : H →L[ℂ] H} (hB_sa : IsSelfAdjoint B)
    (f : H) (c : H →₀ ℂ) :
    ⟪weylOp f (expCombo c), dGammaBounded B ⟨weylOp f (expCombo c),
        numberOp_domain_le_dGammaBounded_domain B (weylOp_expCombo_mem_numberOp_domain f c)⟩⟫_ℂ =
      ⟪expCombo c, dGammaBounded B ⟨expCombo c,
        numberOp_domain_le_dGammaBounded_domain B (expCombo_mem_numberOp_domain c)⟩⟫_ℂ +
        ⟪expCombo c, fieldOp (B f) (expComboDom c)⟫_ℂ +
        ⟪f, B f⟫_ℂ * ⟪expCombo c, expCombo c⟫_ℂ := by
  have hB_adj : B.adjoint = B := by rw [← ContinuousLinearMap.star_eq_adjoint, hB_sa.star_eq]
  have hW_val : weylOp f (expCombo c) =
      ∑ g ∈ c.support, (c g * weylScalar f g) • expVec (g + f) := by
    rw [expCombo_eq_sum, map_sum]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    rw [map_smul, weylOp_expVec, ← weylScalar_def, smul_smul]
  have hdGW : dGammaBounded B ⟨weylOp f (expCombo c),
      numberOp_domain_le_dGammaBounded_domain B (weylOp_expCombo_mem_numberOp_domain f c)⟩ =
      ∑ g ∈ c.support, (c g * weylScalar f g) • dGammaBounded B ⟨expVec (g + f),
        numberOp_domain_le_dGammaBounded_domain B (expVec_mem_numberOp_domain (g + f))⟩ := by
    refine lp.ext (funext fun n ↦ ?_)
    change dGammaSector n B (weylOp f (expCombo c) n) = _
    rw [hW_val, lp_sum_apply, map_sum, lp_sum_apply]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    rw [FunLike.coe_smul, Pi.smul_apply, map_smul, FunLike.coe_smul, Pi.smul_apply,
      dGammaBounded_apply]
  have hdGΦ : dGammaBounded B ⟨expCombo c,
      numberOp_domain_le_dGammaBounded_domain B (expCombo_mem_numberOp_domain c)⟩ =
      ∑ g ∈ c.support, c g • dGammaBounded B ⟨expVec g,
        numberOp_domain_le_dGammaBounded_domain B (expVec_mem_numberOp_domain g)⟩ := by
    refine lp.ext (funext fun n ↦ ?_)
    change dGammaSector n B (expCombo c n) = _
    rw [expCombo_eq_sum, lp_sum_apply, map_sum, lp_sum_apply]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    rw [FunLike.coe_smul, Pi.smul_apply, map_smul, FunLike.coe_smul, Pi.smul_apply,
      dGammaBounded_apply]
  have hfield : fieldOp (B f) (expComboDom c) =
      ∑ g ∈ c.support, c g • fieldOp (B f) ⟨expVec g, expVec_mem_numberOpSqrt_domain g⟩ := by
    change (createOpLinear (B f) + annihilOpLinear (B f)) (expComboDom c) = _
    rw [expComboDom_eq_sum, map_sum]
    exact Finset.sum_congr rfl fun g _ ↦ map_smul (createOpLinear (B f) + annihilOpLinear (B f)) _ _
  rw [hdGW, hdGΦ, hfield, hW_val, expCombo_eq_sum,
    sum_inner, sum_inner, sum_inner, sum_inner, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun g₁ _ ↦ ?_
  rw [inner_sum, inner_sum, inner_sum, inner_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun g₂ _ ↦ ?_
  simp only [inner_smul_left, inner_smul_right, inner_expVec_dGammaBounded_expVec,
    inner_expVec_fieldOp_expVec, inner_expVec, map_mul, map_add, inner_add_left,
    inner_add_right, inner_self_eq_ofReal_norm_sq f]
  have hBg : ⟪f, B g₂⟫_ℂ = ⟪B f, g₂⟫_ℂ := by rw [← ContinuousLinearMap.adjoint_inner_left, hB_adj]
  have hk := weylScalar_kernel_eq f g₁ g₂
  simp only [inner_add_left, inner_add_right, inner_self_eq_ofReal_norm_sq f] at hk
  rw [hBg]
  linear_combination conj (c g₁) * c g₂ *
    (⟪g₁, B g₂⟫_ℂ + ⟪g₁, B f⟫_ℂ + ⟪B f, g₂⟫_ℂ + ⟪f, B f⟫_ℂ) * hk

omit [CompleteSpace H] in
private lemma dirDerivSymPow_smul (n : ℕ) (h : H) (c : ℂ) (g : H) :
    dirDerivSymPow n h (c • g) = c • dirDerivSymPow n h g := by
  ext
  rw [coe_dirDerivSymPow, Submodule.coe_smul, coe_dirDerivSymPow]
  have hd1 : HasDerivAt (fun z : ℂ ↦ TensorPow.purePow n (h + z • (c • g)))
      (TensorPow.dirDerivPurePow n h (c • g)) 0 := by
    simpa [zero_smul, add_zero] using TensorPow.hasDerivAt_purePow_line_complex n h (c • g) 0
  have hd2 : HasDerivAt (fun z : ℂ ↦ TensorPow.purePow n (h + z • (c • g)))
      (c • TensorPow.dirDerivPurePow n h g) 0 := by
    have h0 : HasDerivAt (fun z : ℂ ↦ c * z) c 0 := by
      simpa using (hasDerivAt_id (0 : ℂ)).const_mul c
    have hg : HasDerivAt (fun z : ℂ ↦ TensorPow.purePow n (h + z • g))
        (TensorPow.dirDerivPurePow n h g) 0 := by
      simpa [zero_smul, add_zero] using TensorPow.hasDerivAt_purePow_line_complex n h g 0
    refine (hg.scomp_of_eq 0 h0 (mul_zero c).symm).congr_of_eventuallyEq
      (Eventually.of_forall fun z ↦ ?_)
    dsimp only [Function.comp_def]; rw [mul_smul, smul_comm]
  exact hd1.unique hd2

omit [CompleteSpace H] in
private lemma dGammaSector_smul (n : ℕ) (c : ℂ) (P : H →L[ℂ] H) :
    dGammaSector n (c • P) = c • dGammaSector n P :=
  ext_symSector_clm fun g ↦ by simp [dGammaSector_symPow, dirDerivSymPow_smul]

private lemma cutOp_sq_nonneg {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    (hA_nn : A.IsNonnegative) (K : ℕ) : 0 ≤ cutOp A hA (K ^ 2) := by
  rw [← cutSqrtOp_adjoint_comp_self hA hA_nn K, ContinuousLinearMap.nonneg_iff_isPositive]
  have h_sa : IsSelfAdjoint
      ((cutRpowOp A hA (1 / 2) K).adjoint ∘L cutRpowOp A hA (1 / 2) K) := by
    rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint]
    simp [ContinuousLinearMap.adjoint_comp]
  refine ⟨h_sa.isSymmetric, fun x ↦ ?_⟩
  change 0 ≤ RCLike.re ⟪((cutRpowOp A hA (1 / 2) K).adjoint ∘L cutRpowOp A hA (1 / 2) K) x, x⟫_ℂ
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left]
  exact inner_self_nonneg

private lemma mem_dGammaSectorOp_rpow_half_bounded {B : H →L[ℂ] H} (hB : 0 ≤ B)
    (n : ℕ) (ψ : SymSector H n) :
    let T := ((B : H →ₗ[ℂ] H).toPMap ⊤)
    let hT_sa := isSelfAdjoint_toPMap_of_nonneg hB
    let hT_nn := isNonnegative_toPMap_of_nonneg hB
    ψ ∈ ((dGammaSectorOp T hT_sa n).rpow (isSelfAdjoint_dGammaSectorOp T hT_sa n)
      (isNonnegative_dGammaSectorOp hT_sa hT_nn n) (1 / 2)).domain := by
  intro T hT_sa hT_nn
  have hB_sa : IsSelfAdjoint B := (ContinuousLinearMap.nonneg_iff_isPositive.mp hB).isSelfAdjoint
  let Sn := dGammaSectorOp T hT_sa n
  have hSn_sa := isSelfAdjoint_dGammaSectorOp T hT_sa n
  have hSn_nn := isNonnegative_dGammaSectorOp hT_sa hT_nn n
  have hSn_eq : Sn = (dGammaSector n B : SymSector H n →ₗ[ℂ] SymSector H n).toPMap ⊤ :=
    dGammaSectorOp_toPMap_top hB_sa n
  have hψ_S : ψ ∈ Sn.domain := by rw [hSn_eq]; trivial
  have hψ_1 : ψ ∈ (Sn.rpow hSn_sa hSn_nn 1).domain := by rw [LinearPMap.rpow_one]; exact hψ_S
  exact LinearPMap.rpow_domain_le_of_le hSn_sa hSn_nn (p := 1) (q := 1 / 2)
    (by norm_num) (by norm_num) hψ_1

private lemma norm_sq_dGammaSector_bounded_rpow_half {B : H →L[ℂ] H} (hB : 0 ≤ B)
    (n : ℕ) (ψ : SymSector H n)
    (hψ : ψ ∈ ((dGammaSectorOp ((B : H →ₗ[ℂ] H).toPMap ⊤)
        (isSelfAdjoint_toPMap_of_nonneg hB) n).rpow
      (isSelfAdjoint_dGammaSectorOp _ (isSelfAdjoint_toPMap_of_nonneg hB) n)
      (isNonnegative_dGammaSectorOp (isSelfAdjoint_toPMap_of_nonneg hB)
        (isNonnegative_toPMap_of_nonneg hB) n) (1 / 2)).domain) :
    ‖(dGammaSectorOp ((B : H →ₗ[ℂ] H).toPMap ⊤)
        (isSelfAdjoint_toPMap_of_nonneg hB) n).rpow
      (isSelfAdjoint_dGammaSectorOp _ (isSelfAdjoint_toPMap_of_nonneg hB) n)
      (isNonnegative_dGammaSectorOp (isSelfAdjoint_toPMap_of_nonneg hB)
        (isNonnegative_toPMap_of_nonneg hB) n) (1 / 2) ⟨ψ, hψ⟩‖ ^ 2 =
      (⟪ψ, dGammaSector n B ψ⟫_ℂ).re := by
  let T := ((B : H →ₗ[ℂ] H).toPMap ⊤)
  have hB_sa : IsSelfAdjoint B := (ContinuousLinearMap.nonneg_iff_isPositive.mp hB).isSelfAdjoint
  have hT_sa := isSelfAdjoint_toPMap_of_nonneg hB
  have hT_nn := isNonnegative_toPMap_of_nonneg hB
  let Sn := dGammaSectorOp T hT_sa n
  have hSn_sa := isSelfAdjoint_dGammaSectorOp T hT_sa n
  have hSn_nn := isNonnegative_dGammaSectorOp hT_sa hT_nn n
  have hSn_eq : Sn = (dGammaSector n B : SymSector H n →ₗ[ℂ] SymSector H n).toPMap ⊤ :=
    dGammaSectorOp_toPMap_top hB_sa n
  have hψ_S : ψ ∈ Sn.domain := by rw [hSn_eq]; trivial
  have hψ_1 : ψ ∈ (Sn.rpow hSn_sa hSn_nn 1).domain := by rw [LinearPMap.rpow_one]; exact hψ_S
  have hsq := LinearPMap.norm_sq_rpow_half_eq_re_inner hSn_sa hSn_nn zero_lt_one ⟨ψ, hψ_1⟩
  have hSn_apply : Sn ⟨ψ, hψ_S⟩ = dGammaSector n B ψ := by
    rw [linearPMap_congr_apply hSn_eq hψ_S Submodule.mem_top]; rfl
  rw [show Sn.rpow hSn_sa hSn_nn (1 / 2) ⟨ψ, hψ⟩ =
      Sn.rpow hSn_sa hSn_nn (1 / 2) ⟨(⟨ψ, hψ_1⟩ : (Sn.rpow hSn_sa hSn_nn 1).domain),
        LinearPMap.rpow_domain_le_of_le hSn_sa hSn_nn (by norm_num) (by norm_num) hψ_1⟩ from rfl,
    hsq, linearPMap_congr_apply (LinearPMap.rpow_one hSn_sa hSn_nn) hψ_1 hψ_S, hSn_apply]

private theorem norm_sq_dGamma_bounded_rpow_half_eq_tsum {B : H →L[ℂ] H} (hB : 0 ≤ B)
    {Φ : SymFock H}
    (hΦ : Φ ∈ ((dGamma ((B : H →ₗ[ℂ] H).toPMap ⊤) (isSelfAdjoint_toPMap_of_nonneg hB)).rpow
      (isSelfAdjoint_dGamma _ (isSelfAdjoint_toPMap_of_nonneg hB))
      (isNonnegative_dGamma (isSelfAdjoint_toPMap_of_nonneg hB)
        (isNonnegative_toPMap_of_nonneg hB)) (1 / 2)).domain) :
    ‖(dGamma ((B : H →ₗ[ℂ] H).toPMap ⊤) (isSelfAdjoint_toPMap_of_nonneg hB)).rpow
        (isSelfAdjoint_dGamma _ (isSelfAdjoint_toPMap_of_nonneg hB))
        (isNonnegative_dGamma (isSelfAdjoint_toPMap_of_nonneg hB)
          (isNonnegative_toPMap_of_nonneg hB)) (1 / 2) ⟨Φ, hΦ⟩‖ ^ 2 =
      ∑' n : ℕ, (⟪Φ n, dGammaSector n B (Φ n)⟫_ℂ).re := by
  have hT_sa := isSelfAdjoint_toPMap_of_nonneg hB
  have hT_nn := isNonnegative_toPMap_of_nonneg hB
  have hΦ_lp : Φ ∈ (lpDirectSum fun n ↦
      (dGammaSectorOp ((B : H →ₗ[ℂ] H).toPMap ⊤) hT_sa n).rpow
        (isSelfAdjoint_dGammaSectorOp _ hT_sa n)
        (isNonnegative_dGammaSectorOp hT_sa hT_nn n) (1 / 2)).domain := by
    rw [← rpow_dGamma hT_sa hT_nn (1 / 2)]; exact hΦ
  obtain ⟨hsecΦ, _⟩ := mem_lpDirectSum_domain_iff.mp hΦ_lp
  have hnorm := norm_sq_lpDirectSum_apply _ ⟨Φ, hΦ_lp⟩ hsecΦ
  rw [← linearPMap_congr_apply (rpow_dGamma hT_sa hT_nn (1 / 2)) hΦ hΦ_lp] at hnorm
  rw [hnorm]
  exact tsum_congr fun n ↦ norm_sq_dGammaSector_bounded_rpow_half hB n (Φ n) (hsecΦ n)

private theorem sum_range_re_inner_dGammaSector_le_rpow_half {B : H →L[ℂ] H} (hB : 0 ≤ B)
    {Φ : SymFock H}
    (hΦ : Φ ∈ ((dGamma ((B : H →ₗ[ℂ] H).toPMap ⊤) (isSelfAdjoint_toPMap_of_nonneg hB)).rpow
      (isSelfAdjoint_dGamma _ (isSelfAdjoint_toPMap_of_nonneg hB))
      (isNonnegative_dGamma (isSelfAdjoint_toPMap_of_nonneg hB)
        (isNonnegative_toPMap_of_nonneg hB)) (1 / 2)).domain) (M : ℕ) :
    ∑ n ∈ Finset.range M, (⟪Φ n, dGammaSector n B (Φ n)⟫_ℂ).re ≤
      ‖(dGamma ((B : H →ₗ[ℂ] H).toPMap ⊤) (isSelfAdjoint_toPMap_of_nonneg hB)).rpow
        (isSelfAdjoint_dGamma _ (isSelfAdjoint_toPMap_of_nonneg hB))
        (isNonnegative_dGamma (isSelfAdjoint_toPMap_of_nonneg hB)
          (isNonnegative_toPMap_of_nonneg hB)) (1 / 2) ⟨Φ, hΦ⟩‖ ^ 2 := by
  have hT_sa := isSelfAdjoint_toPMap_of_nonneg hB
  have hT_nn := isNonnegative_toPMap_of_nonneg hB
  have hΦ_lp : Φ ∈ (lpDirectSum fun n ↦
      (dGammaSectorOp ((B : H →ₗ[ℂ] H).toPMap ⊤) hT_sa n).rpow
        (isSelfAdjoint_dGammaSectorOp _ hT_sa n)
        (isNonnegative_dGammaSectorOp hT_sa hT_nn n) (1 / 2)).domain := by
    rw [← rpow_dGamma hT_sa hT_nn (1 / 2)]; exact hΦ
  obtain ⟨hsecΦ, hsumΦ⟩ := mem_lpDirectSum_domain_iff.mp hΦ_lp
  have hnorm := norm_sq_lpDirectSum_apply _ ⟨Φ, hΦ_lp⟩ hsecΦ
  rw [← linearPMap_congr_apply (rpow_dGamma hT_sa hT_nn (1 / 2)) hΦ hΦ_lp] at hnorm
  simp_rw [fun n ↦ (norm_sq_dGammaSector_bounded_rpow_half hB n (Φ n) (hsecΦ n)).symm]
  rw [hnorm]
  exact hsumΦ.sum_le_tsum (Finset.range M) fun _ _ ↦ sq_nonneg _

private theorem norm_sq_dGamma_cut_weylOp_of_mem_numberOpSqrt {A : H →ₗ.[ℂ] H}
    (hA : IsSelfAdjoint A) (hA_nn : A.IsNonnegative) (K : ℕ) (f : H)
    (Ψ : (numberOpSqrt (H := H)).domain) :
    let B := cutOp A hA (K ^ 2)
    let T := ((B : H →ₗ[ℂ] H).toPMap ⊤)
    let D := dGamma T (isSelfAdjoint_toPMap_of_nonneg (cutOp_sq_nonneg hA hA_nn K))
    let D_half := D.rpow
      (isSelfAdjoint_dGamma T (isSelfAdjoint_toPMap_of_nonneg (cutOp_sq_nonneg hA hA_nn K)))
      (isNonnegative_dGamma (isSelfAdjoint_toPMap_of_nonneg (cutOp_sq_nonneg hA hA_nn K))
        (isNonnegative_toPMap_of_nonneg (cutOp_sq_nonneg hA hA_nn K))) (1 / 2)
    ∃ (hΨ : (Ψ : SymFock H) ∈ D_half.domain)
      (hWΨ : weylOp f (Ψ : SymFock H) ∈ D_half.domain),
      ‖D_half ⟨weylOp f (Ψ : SymFock H), hWΨ⟩‖ ^ 2 =
        ‖D_half ⟨(Ψ : SymFock H), hΨ⟩‖ ^ 2 + (⟪(Ψ : SymFock H), fieldOp (B f) Ψ⟫_ℂ).re +
          ‖cutRpowOp A hA (1 / 2) K f‖ ^ 2 * ‖(Ψ : SymFock H)‖ ^ 2 ∧
      ‖D_half ⟨weylOp f (Ψ : SymFock H), hWΨ⟩‖ ^ 2 ≤
        2 * ‖D_half ⟨(Ψ : SymFock H), hΨ⟩‖ ^ 2 +
          2 * ‖cutRpowOp A hA (1 / 2) K f‖ ^ 2 * ‖(Ψ : SymFock H)‖ ^ 2 := by
  intro B T D D_half
  have hB : 0 ≤ B := cutOp_sq_nonneg hA hA_nn K
  have hT_sa := isSelfAdjoint_toPMap_of_nonneg hB
  have hT_nn := isNonnegative_toPMap_of_nonneg hB
  have hD_sa := isSelfAdjoint_dGamma T hT_sa
  have hD_nn := isNonnegative_dGamma hT_sa hT_nn
  let M : ℝ := ‖B‖ + 1
  have hM : 0 < M := by positivity
  let P : H →L[ℂ] H := M⁻¹ • B
  have hP₀ : 0 ≤ P := smul_nonneg (inv_nonneg.mpr hM.le) hB
  have hP₁ : P ≤ 1 := by
    rw [← sub_nonneg, ContinuousLinearMap.nonneg_iff_isPositive]
    have hP_sa : IsSelfAdjoint P := (ContinuousLinearMap.nonneg_iff_isPositive.mp hP₀).isSelfAdjoint
    refine ⟨(IsSelfAdjoint.one _).sub hP_sa |>.isSymmetric, fun x ↦ ?_⟩
    change 0 ≤ (⟪(1 - P) x, x⟫_ℂ).re
    rw [sub_apply, one_apply_eq_self, inner_sub_left,
      Complex.sub_re, sub_nonneg, inner_self_eq_ofReal_norm_sq, Complex.ofReal_re]
    have h1 : (⟪P x, x⟫_ℂ).re ≤ ‖P x‖ * ‖x‖ :=
      (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
    have h2 : ‖P x‖ ≤ ‖B‖ / M * ‖x‖ := by
      dsimp [P]
      rw [smul_apply, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hM.le)]
      calc
        M⁻¹ * ‖B x‖ ≤ M⁻¹ * (‖B‖ * ‖x‖) :=
          mul_le_mul_of_nonneg_left (B.le_opNorm x) (inv_nonneg.mpr hM.le)
        _ = ‖B‖ / M * ‖x‖ := by ring
    have h3 : ‖B‖ / M ≤ 1 := (div_le_one hM).mpr (by dsimp [M]; linarith)
    calc
      (⟪P x, x⟫_ℂ).re ≤ ‖P x‖ * ‖x‖ := h1
      _ ≤ (‖B‖ / M * ‖x‖) * ‖x‖ := mul_le_mul_of_nonneg_right h2 (norm_nonneg x)
      _ ≤ (1 * ‖x‖) * ‖x‖ := by gcongr
      _ = ‖x‖ ^ 2 := by ring
  have hBP : B = (M : ℂ) • P := by
    rw [show (M : ℂ) • P = M • P from rfl]
    dsimp [P]
    rw [smul_smul, mul_inv_cancel₀ hM.ne', one_smul]
  have hsec_eq : ∀ (n : ℕ) (ψ : SymSector H n),
      ∃ hψ : ψ ∈ ((dGammaSectorOp T hT_sa n).rpow (isSelfAdjoint_dGammaSectorOp T hT_sa n)
        (isNonnegative_dGammaSectorOp hT_sa hT_nn n) (1 / 2)).domain,
        ‖(dGammaSectorOp T hT_sa n).rpow (isSelfAdjoint_dGammaSectorOp T hT_sa n)
          (isNonnegative_dGammaSectorOp hT_sa hT_nn n) (1 / 2) ⟨ψ, hψ⟩‖ ^ 2 =
          (⟪ψ, dGammaSector n B ψ⟫_ℂ).re ∧
        (⟪ψ, dGammaSector n B ψ⟫_ℂ).re ≤ M * ((n : ℝ) * ‖ψ‖ ^ 2) := fun n ψ ↦ by
    have hψ := mem_dGammaSectorOp_rpow_half_bounded hB n ψ
    refine ⟨hψ, norm_sq_dGammaSector_bounded_rpow_half hB n ψ hψ, ?_⟩
    have hmono := re_inner_nonneg_of_nonneg (sub_nonneg.mpr (dGammaSector_mono hP₁ n)) ψ
    rw [FunLike.coe_sub, Pi.sub_apply, inner_sub_right, Complex.sub_re, sub_nonneg,
      ContinuousLinearMap.one_def, dGammaSector_id, smul_apply,
      ContinuousLinearMap.id_apply, inner_smul_right, inner_self_eq_ofReal_norm_sq,
      ← Complex.ofReal_natCast, ← Complex.ofReal_mul, Complex.ofReal_re] at hmono
    rw [hBP, dGammaSector_smul, smul_apply, inner_smul_right,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    exact mul_le_mul_of_nonneg_left hmono hM.le
  have hdom_all : ∀ Φ : (numberOpSqrt (H := H)).domain, ∃ hΦ : (Φ : SymFock H) ∈ D_half.domain,
      ‖D_half ⟨(Φ : SymFock H), hΦ⟩‖ ≤ Real.sqrt M * ‖numberOpSqrt Φ‖ := fun Φ ↦ by
    have hsec_dom : ∀ n : ℕ, (Φ : SymFock H) n ∈ ((dGammaSectorOp T hT_sa n).rpow
        (isSelfAdjoint_dGammaSectorOp T hT_sa n)
        (isNonnegative_dGammaSectorOp hT_sa hT_nn n) (1 / 2)).domain :=
      fun n ↦ (hsec_eq n ((Φ : SymFock H) n)).1
    have hsN := ((mem_numberOpSqrt_domain_iff _).mp Φ.property).mul_left M
    have hsum : Summable (fun n : ℕ ↦ ‖(dGammaSectorOp T hT_sa n).rpow
        (isSelfAdjoint_dGammaSectorOp T hT_sa n)
        (isNonnegative_dGammaSectorOp hT_sa hT_nn n) (1 / 2)
        ⟨(Φ : SymFock H) n, hsec_dom n⟩‖ ^ 2) := by
      refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun n ↦ ?_) hsN
      have h := hsec_eq n ((Φ : SymFock H) n)
      exact (congrArg (fun x ↦ ‖x‖ ^ 2) (congrArg _ (Subtype.ext rfl))).trans_le
        (h.2.1.trans_le h.2.2)
    have hΦ_lp : (Φ : SymFock H) ∈ (lpDirectSum fun n ↦ (dGammaSectorOp T hT_sa n).rpow
        (isSelfAdjoint_dGammaSectorOp T hT_sa n)
        (isNonnegative_dGammaSectorOp hT_sa hT_nn n) (1 / 2)).domain :=
      mem_lpDirectSum_domain_iff.mpr ⟨hsec_dom, hsum⟩
    have hΦ_D : (Φ : SymFock H) ∈ D_half.domain := by
      rw [show D_half = D.rpow hD_sa hD_nn (1 / 2) from rfl, rpow_dGamma hT_sa hT_nn (1 / 2)]
      exact hΦ_lp
    refine ⟨hΦ_D, (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_⟩
    rw [mul_pow, Real.sq_sqrt hM.le, norm_sq_numberOpSqrt,
      linearPMap_congr_apply (rpow_dGamma hT_sa hT_nn (1 / 2)) hΦ_D hΦ_lp,
      norm_sq_lpDirectSum_apply _ ⟨(Φ : SymFock H), hΦ_lp⟩ hsec_dom, ← tsum_mul_left]
    exact Summable.tsum_le_tsum (fun n ↦ (hsec_eq n ((Φ : SymFock H) n)).2.1.trans_le
      (hsec_eq n ((Φ : SymFock H) n)).2.2) hsum hsN
  let R : H →L[ℂ] H := cutRpowOp A hA (1 / 2) K
  have hRR : R.adjoint ∘L R = B := cutSqrtOp_adjoint_comp_self hA hA_nn K
  have hBf_eq : B f = R.adjoint (R f) := by rw [← ContinuousLinearMap.comp_apply, hRR]
  have han_bound_num : ∀ χ : (numberOp (H := H)).domain,
      ‖annihilOp (B f) ⟨(χ : SymFock H), numberOp_domain_le_numberOpSqrt_domain χ.property⟩‖ ≤
        ‖R f‖ * ‖D_half ⟨(χ : SymFock H),
          (hdom_all ⟨(χ : SymFock H), numberOp_domain_le_numberOpSqrt_domain χ.property⟩).1⟩‖ := by
    intro χ
    let χ_sq : (numberOpSqrt (H := H)).domain :=
      ⟨(χ : SymFock H), numberOp_domain_le_numberOpSqrt_domain χ.property⟩
    have hχ_D := (hdom_all χ_sq).1
    have hχ_lp : (χ : SymFock H) ∈ (lpDirectSum fun n ↦ (dGammaSectorOp T hT_sa n).rpow
        (isSelfAdjoint_dGammaSectorOp T hT_sa n)
        (isNonnegative_dGammaSectorOp hT_sa hT_nn n) (1 / 2)).domain := by
      rwa [← rpow_dGamma hT_sa hT_nn (1 / 2)]
    obtain ⟨hsec, hsum_dG⟩ := mem_lpDirectSum_domain_iff.mp hχ_lp
    have hsec_bd : ∀ m : ℕ, ‖annihilOp (B f) χ_sq m‖ ^ 2 ≤ ‖R f‖ ^ 2 *
        ‖(dGammaSectorOp T hT_sa (m + 1)).rpow (isSelfAdjoint_dGammaSectorOp T hT_sa (m + 1))
          (isNonnegative_dGammaSectorOp hT_sa hT_nn (m + 1)) (1 / 2)
          ⟨(χ : SymFock H) (m + 1), hsec (m + 1)⟩‖ ^ 2 := fun m ↦ by
      have h1 := norm_sq_annihilSector_adjoint_le m R (R f) ((χ : SymFock H) (m + 1))
      rw [← hBf_eq, hRR] at h1
      exact h1.trans_eq (congrArg (‖R f‖ ^ 2 * ·)
        (norm_sq_dGammaSector_bounded_rpow_half hB (m + 1) _ (hsec (m + 1))).symm)
    have hs_an : Summable (fun m : ℕ ↦ ‖annihilOp (B f) χ_sq m‖ ^ 2) := by
      simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
        (lp.memℓp (annihilOp (B f) χ_sq)).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
    have hs_dG1 : Summable (fun m : ℕ ↦ ‖R f‖ ^ 2 *
        ‖(dGammaSectorOp T hT_sa (m + 1)).rpow (isSelfAdjoint_dGammaSectorOp T hT_sa (m + 1))
          (isNonnegative_dGammaSectorOp hT_sa hT_nn (m + 1)) (1 / 2)
          ⟨(χ : SymFock H) (m + 1), hsec (m + 1)⟩‖ ^ 2) :=
      ((summable_nat_add_iff 1).mpr hsum_dG).mul_left (‖R f‖ ^ 2)
    rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow]
    have han_norm := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
      (annihilOp (B f) χ_sq)
    simp only [ENNReal.toReal_ofNat, Real.rpow_two] at han_norm
    have hdG_norm := norm_sq_lpDirectSum_apply _ ⟨(χ : SymFock H), hχ_lp⟩ hsec
    rw [← linearPMap_congr_apply (rpow_dGamma hT_sa hT_nn (1 / 2)) hχ_D hχ_lp] at hdG_norm
    dsimp only at hdG_norm
    calc
      ‖annihilOp (B f) χ_sq‖ ^ 2 = ∑' m : ℕ, ‖annihilOp (B f) χ_sq m‖ ^ 2 := han_norm
      _ ≤ ∑' m : ℕ, ‖R f‖ ^ 2 *
          ‖(dGammaSectorOp T hT_sa (m + 1)).rpow (isSelfAdjoint_dGammaSectorOp T hT_sa (m + 1))
            (isNonnegative_dGammaSectorOp hT_sa hT_nn (m + 1)) (1 / 2)
            ⟨(χ : SymFock H) (m + 1), hsec (m + 1)⟩‖ ^ 2 :=
          Summable.tsum_le_tsum hsec_bd hs_an hs_dG1
      _ = ‖R f‖ ^ 2 * ∑' m : ℕ,
          ‖(dGammaSectorOp T hT_sa (m + 1)).rpow (isSelfAdjoint_dGammaSectorOp T hT_sa (m + 1))
            (isNonnegative_dGammaSectorOp hT_sa hT_nn (m + 1)) (1 / 2)
            ⟨(χ : SymFock H) (m + 1), hsec (m + 1)⟩‖ ^ 2 := tsum_mul_left
      _ ≤ ‖R f‖ ^ 2 * ‖D_half ⟨(χ : SymFock H), hχ_D⟩‖ ^ 2 := by
          refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
          rw [hdG_norm, hsum_dG.tsum_eq_zero_add]
          linarith [sq_nonneg ‖(dGammaSectorOp T hT_sa 0).rpow
            (isSelfAdjoint_dGammaSectorOp T hT_sa 0)
            (isNonnegative_dGammaSectorOp hT_sa hT_nn 0) (1 / 2)
            ⟨(χ : SymFock H) 0, hsec 0⟩‖]
  have hΨ_D := (hdom_all Ψ).1
  let WΨ : (numberOpSqrt (H := H)).domain :=
    ⟨weylOp f (Ψ : SymFock H), weylOp_mem_numberOpSqrt_domain f Ψ.property⟩
  have hWΨ_D := (hdom_all WΨ).1
  obtain ⟨c, htend_shift⟩ := exists_expComboSeq_shiftSqrt Ψ
  have htend_val := tendsto_expCombo_of_shiftSqrt htend_shift
  have htend_field := tendsto_fieldOp_expCombo_of_shiftSqrt (B f) htend_shift
  have htend_DΨ : Tendsto (fun n : ℕ ↦ D_half ⟨expCombo (c n), (hdom_all (expComboDom (c n))).1⟩)
      atTop (𝓝 (D_half ⟨(Ψ : SymFock H), hΨ_D⟩)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (by simpa using htend_shift.const_mul (Real.sqrt M))
    rw [norm_sub_rev, show D_half ⟨(Ψ : SymFock H), hΨ_D⟩ -
        D_half ⟨expCombo (c n), (hdom_all (expComboDom (c n))).1⟩ =
        D_half ⟨((Ψ - expComboDom (c n) : (numberOpSqrt (H := H)).domain) : SymFock H),
          (hdom_all (Ψ - expComboDom (c n))).1⟩ from (D_half.map_sub _ _).symm]
    exact (hdom_all (Ψ - expComboDom (c n))).2.trans
      (mul_le_mul_of_nonneg_left (norm_numberOpSqrt_le_norm_numberOpShiftSqrt _)
        (Real.sqrt_nonneg M))
  have htend_DWΨ : Tendsto (fun n : ℕ ↦ D_half ⟨weylOp f (expCombo (c n)),
        (hdom_all (weylExpComboDom f (c n))).1⟩)
      atTop (𝓝 (D_half ⟨weylOp f (Ψ : SymFock H), hWΨ_D⟩)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (by simpa using htend_shift.const_mul (Real.sqrt M * (1 + ‖f‖)))
    rw [norm_sub_rev]
    let Φn : (numberOpSqrt (H := H)).domain := Ψ - expComboDom (c n)
    let WΦn : (numberOpSqrt (H := H)).domain :=
      ⟨weylOp f (Φn : SymFock H), weylOp_mem_numberOpSqrt_domain f Φn.property⟩
    have hdiff : D_half ⟨weylOp f (Ψ : SymFock H), hWΨ_D⟩ -
        D_half ⟨weylOp f (expCombo (c n)), (hdom_all (weylExpComboDom f (c n))).1⟩ =
        D_half ⟨(WΦn : SymFock H), (hdom_all WΦn).1⟩ := by
      rw [← D_half.map_sub]
      congr 1; apply Subtype.ext; exact (map_sub (weylOp f) _ _).symm
    rw [hdiff]
    calc
      ‖D_half ⟨(WΦn : SymFock H), (hdom_all WΦn).1⟩‖
        ≤ Real.sqrt M * ‖numberOpSqrt WΦn‖ := (hdom_all WΦn).2
      _ ≤ Real.sqrt M * (‖numberOpSqrt Φn‖ + ‖f‖ * ‖(Φn : SymFock H)‖) :=
        mul_le_mul_of_nonneg_left (norm_numberOpSqrt_weylOp_le f Φn) (Real.sqrt_nonneg M)
      _ ≤ Real.sqrt M * ((1 + ‖f‖) * ‖shiftSqrtMap Φn‖) := by
        refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg M)
        have h1 := norm_numberOpSqrt_le_norm_numberOpShiftSqrt Φn
        have h2 := norm_le_norm_numberOpShiftSqrt Φn
        simp only [shiftSqrtMap_apply] at *; nlinarith [norm_nonneg f]
      _ = Real.sqrt M * (1 + ‖f‖) * ‖shiftSqrtMap (Ψ - expComboDom (c n))‖ := by ring
  have hid : ‖D_half ⟨weylOp f (Ψ : SymFock H), hWΨ_D⟩‖ ^ 2 =
      ‖D_half ⟨(Ψ : SymFock H), hΨ_D⟩‖ ^ 2 + (⟪(Ψ : SymFock H), fieldOp (B f) Ψ⟫_ℂ).re +
        ‖R f‖ ^ 2 * ‖(Ψ : SymFock H)‖ ^ 2 := by
    have hB_sa : IsSelfAdjoint B := (ContinuousLinearMap.nonneg_iff_isPositive.mp hB).isSelfAdjoint
    have htend_rhs : Tendsto (fun n : ℕ ↦
        ‖D_half ⟨expCombo (c n), (hdom_all (expComboDom (c n))).1⟩‖ ^ 2 +
          (⟪expCombo (c n), fieldOp (B f) (expComboDom (c n))⟫_ℂ).re +
          ‖R f‖ ^ 2 * ‖expCombo (c n)‖ ^ 2) atTop
        (𝓝 (‖D_half ⟨(Ψ : SymFock H), hΨ_D⟩‖ ^ 2 + (⟪(Ψ : SymFock H), fieldOp (B f) Ψ⟫_ℂ).re +
          ‖R f‖ ^ 2 * ‖(Ψ : SymFock H)‖ ^ 2)) :=
      (((htend_DΨ.norm).pow 2).add ((Complex.continuous_re.tendsto _).comp
        (htend_val.inner htend_field))).add (tendsto_const_nhds.mul ((htend_val.norm).pow 2))
    refine tendsto_nhds_unique ((htend_DWΨ.norm).pow 2) (htend_rhs.congr fun n ↦ ?_)
    obtain ⟨h1_dom, h1_eq⟩ := norm_sq_dGamma_bounded_apply_of_mem_numberOp hB
      (expCombo_mem_numberOp_domain (c n))
    obtain ⟨h2_dom, h2_eq⟩ := norm_sq_dGamma_bounded_apply_of_mem_numberOp hB
      (weylOp_expCombo_mem_numberOp_domain f (c n))
    have h1_congr : D_half ⟨expCombo (c n), (hdom_all (expComboDom (c n))).1⟩ =
        D_half ⟨expCombo (c n), h1_dom⟩ := congrArg D_half (Subtype.ext rfl)
    have h2_congr : D_half ⟨weylOp f (expCombo (c n)), (hdom_all (weylExpComboDom f (c n))).1⟩ =
        D_half ⟨weylOp f (expCombo (c n)), h2_dom⟩ := congrArg D_half (Subtype.ext rfl)
    rw [h1_congr, h2_congr, h1_eq, h2_eq, inner_dGammaBounded_weylOp_expCombo hB_sa f (c n)]
    have him_mul : (⟪f, B f⟫_ℂ * ⟪expCombo (c n), expCombo (c n)⟫_ℂ).re =
        ‖R f‖ ^ 2 * ‖expCombo (c n)‖ ^ 2 := by
      rw [inner_self_eq_ofReal_norm_sq (expCombo (c n)),
        show ⟪f, B f⟫_ℂ = ((‖R f‖ ^ 2 : ℝ) : ℂ) from by
          rw [hBf_eq, ContinuousLinearMap.adjoint_inner_right, inner_self_eq_ofReal_norm_sq],
        ← Complex.ofReal_mul, Complex.ofReal_re]
    simp only [Complex.add_re]
    rw [him_mul]
  refine ⟨hΨ_D, hWΨ_D, hid, ?_⟩
  have han_Ψ : ‖annihilOp (B f) Ψ‖ ≤ ‖R f‖ * ‖D_half ⟨(Ψ : SymFock H), hΨ_D⟩‖ := by
    have htend_an : Tendsto (fun n : ℕ ↦ annihilOp (B f) (expComboDom (c n)))
        atTop (𝓝 (annihilOp (B f) Ψ)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
        (by simpa using htend_shift.const_mul ‖B f‖)
      have hsub : annihilOp (B f) Ψ - annihilOp (B f) (expComboDom (c n)) =
          annihilOp (B f) (Ψ - expComboDom (c n)) :=
        ((annihilOpLinear (B f)).map_sub Ψ (expComboDom (c n))).symm
      rw [norm_sub_rev, hsub]
      exact norm_annihilOp_le_shiftSqrt (B f) (Ψ - expComboDom (c n))
    refine le_of_tendsto_of_tendsto htend_an.norm (htend_DΨ.norm.const_mul ‖R f‖)
      (Eventually.of_forall fun n ↦
        han_bound_num ⟨expCombo (c n), expCombo_mem_numberOp_domain (c n)⟩)
  have hre_field : (⟪(Ψ : SymFock H), fieldOp (B f) Ψ⟫_ℂ).re =
      2 * (⟪annihilOp (B f) Ψ, (Ψ : SymFock H)⟫_ℂ).re := by
    change (⟪(Ψ : SymFock H), createOp (B f) Ψ + annihilOp (B f) Ψ⟫_ℂ).re = _
    rw [inner_add_right, ← inner_annihilOp_eq_inner_createOp (B f) Ψ Ψ,
      ← inner_conj_symm (Ψ : SymFock H) (annihilOp (B f) Ψ), Complex.add_re, Complex.conj_re]
    ring
  have hcs : (⟪annihilOp (B f) Ψ, (Ψ : SymFock H)⟫_ℂ).re ≤
      ‖annihilOp (B f) Ψ‖ * ‖(Ψ : SymFock H)‖ :=
    (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
  have hbound : (⟪(Ψ : SymFock H), fieldOp (B f) Ψ⟫_ℂ).re ≤
      2 * (‖R f‖ * ‖D_half ⟨(Ψ : SymFock H), hΨ_D⟩‖) * ‖(Ψ : SymFock H)‖ := by
    rw [hre_field]
    nlinarith [mul_le_mul_of_nonneg_right han_Ψ (norm_nonneg (Ψ : SymFock H))]
  nlinarith [sq_nonneg (‖D_half ⟨(Ψ : SymFock H), hΨ_D⟩‖ - ‖R f‖ * ‖(Ψ : SymFock H)‖)]

private theorem re_inner_dGammaSector_cut_mono {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    (hA_nn : A.IsNonnegative) (n : ℕ) (ψ : SymSector H n) :
    Monotone (fun K : ℕ ↦ (⟪ψ, dGammaSector n (cutOp A hA (K ^ 2)) ψ⟫_ℂ).re) := by
  intro K L hKL
  dsimp only
  rw [← cutSqrtOp_adjoint_comp_self hA hA_nn K, ← cutSqrtOp_adjoint_comp_self hA hA_nn L]
  cases n with
  | zero => simp
  | succ m =>
    rw [re_inner_dGammaSector_comp_adjoint_self, re_inner_dGammaSector_comp_adjoint_self]
    refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ?_ 2) (by positivity)
    let S_K : Set ℝ := {r : ℝ | |(max r 0) ^ (2⁻¹ : ℝ)| ≤ (K : ℝ)}
    have hSK : MeasurableSet S_K := measurableSet_le
      (continuous_abs.measurable.comp (LinearPMap.measurable_max_zero_rpow (2⁻¹ : ℝ)))
      measurable_const
    have hfac : cutRpowOp A hA (1 / 2) K =
        ((A.spectralPVM hA).proj S_K hSK) ∘L cutRpowOp A hA (1 / 2) L := by
      rw [← ContinuousLinearMap.mul_def, cutRpowOp_def, cutRpowOp_def,
        ← (A.spectralPVM hA).integral_indicator hSK, ← map_mul]
      congr 1; ext r
      simp only [_root_.mul_apply, BoundedBorelFunction.indicator_apply,
        BoundedBorelFunction.truncate_apply, Set.indicator_apply, Set.mem_ofPred_eq,
        Complex.norm_real, Real.norm_eq_abs, one_div]
      by_cases hr : r ∈ S_K
      · have hrK : |max r 0 ^ (2⁻¹ : ℝ)| ≤ (K : ℝ) := hr
        have hrL : |max r 0 ^ (2⁻¹ : ℝ)| ≤ (L : ℝ) := hrK.trans (Nat.cast_le.mpr hKL)
        simp [hr, hrK, hrL]
      · have hr' : ¬ |max r 0 ^ (2⁻¹ : ℝ)| ≤ (K : ℝ) := hr
        simp [hr, hr']
    have hfirst : firstMap m (cutRpowOp A hA (1 / 2) K) =
        firstMap m ((A.spectralPVM hA).proj S_K hSK) ∘L
          firstMap m (cutRpowOp A hA (1 / 2) L) := by
      rw [← firstMap_comp, hfac]
    rw [hfirst, ContinuousLinearMap.comp_apply]
    refine (firstMap m _).le_opNorm _ |>.trans (mul_le_of_le_one_left (norm_nonneg _) ?_)
    exact (norm_firstMap_le m _).trans
      (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun ξ ↦ by
        simpa using (A.spectralPVM hA).norm_proj_apply_le S_K hSK ξ)

private theorem tendsto_re_inner_dGammaSector_cut {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    (hA_nn : A.IsNonnegative) (n : ℕ)
    (φ : ((dGammaSectorOp A hA n).rpow (isSelfAdjoint_dGammaSectorOp A hA n)
      (isNonnegative_dGammaSectorOp hA hA_nn n) (1 / 2)).domain) :
    Tendsto (fun K : ℕ ↦
        (⟪(φ : SymSector H n), dGammaSector n (cutOp A hA (K ^ 2)) (φ : SymSector H n)⟫_ℂ).re)
      atTop (𝓝 (‖(dGammaSectorOp A hA n).rpow (isSelfAdjoint_dGammaSectorOp A hA n)
        (isNonnegative_dGammaSectorOp hA hA_nn n) (1 / 2) φ‖ ^ 2)) := by
  let a : ℕ → ℝ := fun K ↦
    (⟪(φ : SymSector H n), dGammaSector n (cutOp A hA (K ^ 2)) (φ : SymSector H n)⟫_ℂ).re
  let R := ‖(dGammaSectorOp A hA n).rpow (isSelfAdjoint_dGammaSectorOp A hA n)
    (isNonnegative_dGammaSectorOp hA hA_nn n) (1 / 2) φ‖ ^ 2
  have hmono : Monotone a := re_inner_dGammaSector_cut_mono hA hA_nn n (φ : SymSector H n)
  have hbdd : BddAbove (Set.range a) := ⟨R, by
    rintro _ ⟨K, rfl⟩
    exact re_inner_dGammaSector_cut_le_rpow_half hA hA_nn n K φ⟩
  have hsup_nonneg : 0 ≤ ⨆ K : ℕ, a K := by
    have ha0 : 0 ≤ a 0 := by
      dsimp [a]
      change 0 ≤ (⟪(φ : SymSector H n),
        dGammaSector n (cutOp A hA (0 ^ 2)) (φ : SymSector H n)⟫_ℂ).re
      rw [← cutSqrtOp_adjoint_comp_self hA hA_nn 0]
      cases n with
      | zero => simp
      | succ m => rw [re_inner_dGammaSector_comp_adjoint_self]; positivity
    exact ha0.trans (le_ciSup hbdd 0)
  have hC : ‖(dGammaSectorOp A hA n).rpow (isSelfAdjoint_dGammaSectorOp A hA n)
      (isNonnegative_dGammaSectorOp hA hA_nn n) (1 / 2) φ‖ ≤
      Real.sqrt (⨆ K : ℕ, a K) := by
    obtain ⟨hφ', hle⟩ := mem_dGammaSectorOp_rpow_half_of_cut_le hA hA_nn
      (Real.sqrt_nonneg (⨆ K : ℕ, a K)) fun K ↦ by
        rw [Real.sq_sqrt hsup_nonneg]
        exact le_ciSup hbdd K
    simpa [show (⟨(φ : SymSector H n), hφ'⟩ : _) = φ from Subtype.ext rfl] using hle
  have hsup_eq : ⨆ K : ℕ, a K = R := by
    refine le_antisymm (ciSup_le fun K ↦ re_inner_dGammaSector_cut_le_rpow_half hA hA_nn n K φ) ?_
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hC 2
    rwa [Real.sq_sqrt hsup_nonneg] at hsq
  simpa only [hsup_eq] using tendsto_atTop_ciSup hmono hbdd

private theorem tendsto_tsum_dGamma_cut_of_mem_rpow_half {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    (hA_nn : A.IsNonnegative)
    (Ψ : ((dGamma A hA).rpow (isSelfAdjoint_dGamma A hA)
      (isNonnegative_dGamma hA hA_nn) (1 / 2)).domain) :
    Tendsto (fun K : ℕ ↦ ∑' n : ℕ,
        (⟪(Ψ : SymFock H) n, dGammaSector n (cutOp A hA (K ^ 2)) ((Ψ : SymFock H) n)⟫_ℂ).re)
      atTop (𝓝 (‖(dGamma A hA).rpow (isSelfAdjoint_dGamma A hA)
        (isNonnegative_dGamma hA hA_nn) (1 / 2) Ψ‖ ^ 2)) := by
  have hΨ_lp : (Ψ : SymFock H) ∈ (lpDirectSum fun n ↦ (dGammaSectorOp A hA n).rpow
      (isSelfAdjoint_dGammaSectorOp A hA n) (isNonnegative_dGammaSectorOp hA hA_nn n)
      (1 / 2)).domain := by rw [← rpow_dGamma hA hA_nn (1 / 2)]; exact Ψ.property
  obtain ⟨hsec, hsum⟩ := mem_lpDirectSum_domain_iff.mp hΨ_lp
  have hdG_norm := norm_sq_lpDirectSum_apply _ ⟨(Ψ : SymFock H), hΨ_lp⟩ hsec
  rw [← linearPMap_congr_apply (rpow_dGamma hA hA_nn (1 / 2)) Ψ.property hΨ_lp] at hdG_norm
  dsimp only at hdG_norm
  rw [hdG_norm]
  refine tendsto_tsum_of_dominated_convergence (g := fun n : ℕ ↦
      ‖(dGammaSectorOp A hA n).rpow (isSelfAdjoint_dGammaSectorOp A hA n)
        (isNonnegative_dGammaSectorOp hA hA_nn n) (1 / 2)
        ⟨(Ψ : SymFock H) n, hsec n⟩‖ ^ 2) hsum
    (fun n ↦ tendsto_re_inner_dGammaSector_cut hA hA_nn n ⟨(Ψ : SymFock H) n, hsec n⟩) ?_
  refine Eventually.of_forall fun K n ↦ ?_
  rw [Real.norm_of_nonneg]
  · exact re_inner_dGammaSector_cut_le_rpow_half hA hA_nn n K ⟨(Ψ : SymFock H) n, hsec n⟩
  · rw [← cutSqrtOp_adjoint_comp_self hA hA_nn K]
    cases n with
    | zero => simp
    | succ m => rw [re_inner_dGammaSector_comp_adjoint_self]; positivity

/-- Domain preservation and quadratic bound for `dGamma(A)^{1/2}` under `weylOp f`:
for `f ∈ dom(A^{1/2})` and `Ψ ∈ dom(dGamma(A)^{1/2})`, we have
`weylOp f Ψ ∈ dom(dGamma(A)^{1/2})` and
`‖(dGamma A)^{1/2} (W(f) Ψ)‖² ≤ 2 ‖(dGamma A)^{1/2} Ψ‖² + 2 ‖A^{1/2} f‖² ‖Ψ‖²`. -/
theorem weylOp_mem_dGamma_rpow_half_domain_and_le {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    (hA_nn : A.IsNonnegative) (f : (A.rpow hA hA_nn (1 / 2)).domain)
    (Ψ : ((dGamma A hA).rpow (isSelfAdjoint_dGamma A hA)
      (isNonnegative_dGamma hA hA_nn) (1 / 2)).domain) :
    ∃ hWΨ : weylOp (f : H) (Ψ : SymFock H) ∈ ((dGamma A hA).rpow (isSelfAdjoint_dGamma A hA)
      (isNonnegative_dGamma hA hA_nn) (1 / 2)).domain,
      ‖(dGamma A hA).rpow (isSelfAdjoint_dGamma A hA) (isNonnegative_dGamma hA hA_nn) (1 / 2)
        ⟨weylOp (f : H) (Ψ : SymFock H), hWΨ⟩‖ ^ 2 ≤
        2 * ‖(dGamma A hA).rpow (isSelfAdjoint_dGamma A hA)
          (isNonnegative_dGamma hA hA_nn) (1 / 2) Ψ‖ ^ 2 +
          2 * ‖A.rpow hA hA_nn (1 / 2) f‖ ^ 2 * ‖(Ψ : SymFock H)‖ ^ 2 := by
  have hΨ_lp : (Ψ : SymFock H) ∈ (lpDirectSum fun n ↦ (dGammaSectorOp A hA n).rpow
      (isSelfAdjoint_dGammaSectorOp A hA n) (isNonnegative_dGammaSectorOp hA hA_nn n)
      (1 / 2)).domain := by rw [← rpow_dGamma hA hA_nn (1 / 2)]; exact Ψ.property
  obtain ⟨hsec, hsum⟩ := mem_lpDirectSum_domain_iff.mp hΨ_lp
  let D := (dGamma A hA).rpow (isSelfAdjoint_dGamma A hA) (isNonnegative_dGamma hA hA_nn) (1 / 2)
  let bound : ℝ := 2 * ‖D Ψ‖ ^ 2 + 2 * ‖A.rpow hA hA_nn (1 / 2) f‖ ^ 2 * ‖(Ψ : SymFock H)‖ ^ 2
  have hbound_nn : 0 ≤ bound := by positivity
  let trunc : ℕ → SymFock H := fun N ↦
    ⟨fun n ↦ if n ≤ N then (Ψ : SymFock H) n else 0,
      (lp.memℓp (Ψ : SymFock H)).mono' fun n ↦ by split_ifs <;> simp⟩
  have htrunc_num : ∀ N : ℕ, trunc N ∈ (numberOp (H := H)).domain := fun N ↦ by
    rw [mem_numberOp_domain_iff]
    refine summable_of_ne_finset_zero (s := Finset.range (N + 1)) fun n hn ↦ ?_
    have hgt : ¬ n ≤ N := by simpa [Finset.mem_range, Nat.lt_succ_iff] using hn
    simp [trunc, hgt]
  have htrunc_dG : ∀ N : ℕ, ∃ hN : trunc N ∈ D.domain, ‖D ⟨trunc N, hN⟩‖ ^ 2 ≤ ‖D Ψ‖ ^ 2 := by
    intro N
    have hsecN : ∀ n : ℕ, trunc N n ∈ ((dGammaSectorOp A hA n).rpow
        (isSelfAdjoint_dGammaSectorOp A hA n) (isNonnegative_dGammaSectorOp hA hA_nn n)
        (1 / 2)).domain := fun n ↦ by
      dsimp [trunc]; split_ifs
      · exact hsec n
      · exact Submodule.zero_mem _
    have hsumN : Summable (fun n : ℕ ↦ ‖(dGammaSectorOp A hA n).rpow
        (isSelfAdjoint_dGammaSectorOp A hA n) (isNonnegative_dGammaSectorOp hA hA_nn n) (1 / 2)
        ⟨trunc N n, hsecN n⟩‖ ^ 2) := by
      refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun n ↦ ?_) hsum
      dsimp [trunc]; split_ifs
      · exact le_rfl
      · simp [show (⟨0, _⟩ : ((dGammaSectorOp A hA n).rpow (isSelfAdjoint_dGammaSectorOp A hA n)
          (isNonnegative_dGammaSectorOp hA hA_nn n) (1 / 2)).domain) = 0 from Subtype.ext rfl]
    have hN_lp : trunc N ∈ (lpDirectSum fun n ↦ (dGammaSectorOp A hA n).rpow
        (isSelfAdjoint_dGammaSectorOp A hA n) (isNonnegative_dGammaSectorOp hA hA_nn n)
        (1 / 2)).domain := mem_lpDirectSum_domain_iff.mpr ⟨hsecN, hsumN⟩
    have hN_D : trunc N ∈ D.domain := by
      dsimp [D]; rw [rpow_dGamma hA hA_nn (1 / 2)]; exact hN_lp
    refine ⟨hN_D, ?_⟩
    have hn1 := norm_sq_lpDirectSum_apply _ ⟨trunc N, hN_lp⟩ hsecN
    rw [← linearPMap_congr_apply (rpow_dGamma hA hA_nn (1 / 2)) hN_D hN_lp] at hn1
    have hn2 := norm_sq_lpDirectSum_apply _ ⟨(Ψ : SymFock H), hΨ_lp⟩ hsec
    rw [← linearPMap_congr_apply (rpow_dGamma hA hA_nn (1 / 2)) Ψ.property hΨ_lp] at hn2
    change ‖D ⟨trunc N, hN_D⟩‖ ^ 2 ≤ ‖D Ψ‖ ^ 2
    rw [hn1, hn2]
    refine Summable.tsum_le_tsum (fun n ↦ ?_) hsumN hsum
    dsimp [trunc]; split_ifs
    · exact le_rfl
    · simp [show (⟨0, _⟩ : ((dGammaSectorOp A hA n).rpow (isSelfAdjoint_dGammaSectorOp A hA n)
        (isNonnegative_dGammaSectorOp hA hA_nn n) (1 / 2)).domain) = 0 from Subtype.ext rfl]
  have hnorm_sq : ∀ x : SymFock H, ‖x‖ ^ 2 = ∑' n : ℕ, ‖x n‖ ^ 2 := fun x ↦ by
    simpa [ENNReal.toReal_ofNat, Real.rpow_two] using
      lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) x
  have hs_sq : ∀ x : SymFock H, Summable (fun n : ℕ ↦ ‖x n‖ ^ 2) := fun x ↦ by
    simpa [ENNReal.toReal_ofNat, Real.rpow_two] using
      (lp.memℓp x).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
  have htrunc_norm : ∀ N : ℕ, ‖trunc N‖ ^ 2 ≤ ‖(Ψ : SymFock H)‖ ^ 2 := fun N ↦ by
    rw [hnorm_sq, hnorm_sq]
    refine Summable.tsum_le_tsum (fun n ↦ ?_) (hs_sq _) (hs_sq _)
    dsimp [trunc]; split_ifs <;> simp
  have htrunc_lim : Tendsto trunc atTop (𝓝 (Ψ : SymFock H)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hs_tail := hs_sq (Ψ : SymFock H)
    rw [Metric.tendsto_nhds]; intro ε hε
    have hrem : Tendsto (fun N : ℕ ↦ ∑' n : ℕ, ‖(Ψ : SymFock H) (n + (N + 1))‖ ^ 2)
        atTop (𝓝 0) := by
      have hp := hs_tail.hasSum.tendsto_sum_nat
      have hsub_lim := (tendsto_const_nhds (x := ∑' n, ‖(Ψ : SymFock H) n‖ ^ 2)).sub
        (hp.comp (tendsto_add_atTop_nat 1))
      rw [sub_self] at hsub_lim
      refine hsub_lim.congr fun N ↦ ?_
      dsimp only [Function.comp_def]
      rw [← hs_tail.sum_add_tsum_nat_add (N + 1), add_sub_cancel_left]
    filter_upwards [(Metric.tendsto_nhds.mp hrem) (ε ^ 2) (by positivity)] with N hN
    rw [dist_zero_right, Real.norm_of_nonneg (norm_nonneg _)]
    refine (sq_lt_sq₀ (norm_nonneg _) hε.le).mp ?_
    have hts : (∑' n : ℕ, ‖(trunc N - (Ψ : SymFock H)) n‖ ^ 2) =
        ∑' n : ℕ, ‖(Ψ : SymFock H) (n + (N + 1))‖ ^ 2 := by
      rw [← (hs_sq (trunc N - (Ψ : SymFock H))).sum_add_tsum_nat_add (N + 1)]
      have hhead : ∑ n ∈ Finset.range (N + 1), ‖(trunc N - (Ψ : SymFock H)) n‖ ^ 2 = 0 :=
        Finset.sum_eq_zero fun n hn ↦ by
          have hle : n ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
          rw [FunLike.coe_sub, Pi.sub_apply]
          change ‖(if n ≤ N then (Ψ : SymFock H) n else 0) - (Ψ : SymFock H) n‖ ^ 2 = 0
          simp [hle]
      rw [hhead, zero_add]
      refine tsum_congr fun n ↦ ?_
      have hgt : ¬ n + (N + 1) ≤ N := by omega
      rw [FunLike.coe_sub, Pi.sub_apply]
      change ‖(if n + (N + 1) ≤ N then (Ψ : SymFock H) (n + (N + 1)) else 0) -
        (Ψ : SymFock H) (n + (N + 1))‖ ^ 2 = _
      simp [hgt]
    rw [hnorm_sq, hts]
    rw [dist_zero_right, Real.norm_of_nonneg (tsum_nonneg fun _ ↦ sq_nonneg _)] at hN
    exact hN
  have hfin_cut : ∀ (K M : ℕ), ∑ n ∈ Finset.range M,
      (⟪weylOp (f : H) (Ψ : SymFock H) n,
        dGammaSector n (cutOp A hA (K ^ 2)) (weylOp (f : H) (Ψ : SymFock H) n)⟫_ℂ).re ≤
      bound := fun K M ↦ by
    have hW_lim : Tendsto (fun N : ℕ ↦ weylOp (f : H) (trunc N)) atTop
        (𝓝 (weylOp (f : H) (Ψ : SymFock H))) :=
      (weylOp (f : H)).continuous.continuousAt.tendsto.comp htrunc_lim
    have hsum_lim : Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range M,
        (⟪weylOp (f : H) (trunc N) n,
          dGammaSector n (cutOp A hA (K ^ 2)) (weylOp (f : H) (trunc N) n)⟫_ℂ).re) atTop
        (𝓝 (∑ n ∈ Finset.range M,
          (⟪weylOp (f : H) (Ψ : SymFock H) n,
            dGammaSector n (cutOp A hA (K ^ 2)) (weylOp (f : H) (Ψ : SymFock H) n)⟫_ℂ).re)) := by
      refine tendsto_finsetSum _ fun n _ ↦ ?_
      have hn_lim : Tendsto (fun N : ℕ ↦ weylOp (f : H) (trunc N) n) atTop
          (𝓝 (weylOp (f : H) (Ψ : SymFock H) n)) :=
        (lp.evalCLM ℂ (SymSector H) 2 n).continuous.continuousAt.tendsto.comp hW_lim
      exact (Complex.continuous_re.tendsto _).comp
        (hn_lim.inner (((dGammaSector n (cutOp A hA (K ^ 2))).continuous.tendsto _).comp hn_lim))
    refine le_of_tendsto hsum_lim (Eventually.of_forall fun N ↦ ?_)
    have hB := cutOp_sq_nonneg hA hA_nn K
    have hT_sa := isSelfAdjoint_toPMap_of_nonneg hB
    have hT_nn := isNonnegative_toPMap_of_nonneg hB
    let DK := (dGamma ((cutOp A hA (K ^ 2) : H →ₗ[ℂ] H).toPMap ⊤) hT_sa).rpow
      (isSelfAdjoint_dGamma _ hT_sa) (isNonnegative_dGamma hT_sa hT_nn) (1 / 2)
    obtain ⟨hN_DK, hWN_DK, _, hWN_le⟩ := norm_sq_dGamma_cut_weylOp_of_mem_numberOpSqrt
      hA hA_nn K (f : H) ⟨trunc N, numberOp_domain_le_numberOpSqrt_domain (htrunc_num N)⟩
    have hsum_part := sum_range_re_inner_dGammaSector_le_rpow_half hB hWN_DK M
    have hN_DK_le : ‖DK ⟨trunc N, hN_DK⟩‖ ^ 2 ≤ ‖D Ψ‖ ^ 2 := by
      have hN_lp : trunc N ∈ (lpDirectSum fun n ↦ (dGammaSectorOp
          ((cutOp A hA (K ^ 2) : H →ₗ[ℂ] H).toPMap ⊤) hT_sa n).rpow
          (isSelfAdjoint_dGammaSectorOp _ hT_sa n)
          (isNonnegative_dGammaSectorOp hT_sa hT_nn n) (1 / 2)).domain := by
        rw [← rpow_dGamma hT_sa hT_nn (1 / 2)]; exact hN_DK
      obtain ⟨hsecN, hsumN⟩ := mem_lpDirectSum_domain_iff.mp hN_lp
      obtain ⟨hN_D, hN_D_le⟩ := htrunc_dG N
      have hN_D_lp : trunc N ∈ (lpDirectSum fun n ↦ (dGammaSectorOp A hA n).rpow
          (isSelfAdjoint_dGammaSectorOp A hA n) (isNonnegative_dGammaSectorOp hA hA_nn n)
          (1 / 2)).domain := by rw [← rpow_dGamma hA hA_nn (1 / 2)]; exact hN_D
      obtain ⟨hsecND, hsumND⟩ := mem_lpDirectSum_domain_iff.mp hN_D_lp
      have hN_D_norm := norm_sq_lpDirectSum_apply _ ⟨trunc N, hN_D_lp⟩ hsecND
      rw [← linearPMap_congr_apply (rpow_dGamma hA hA_nn (1 / 2)) hN_D hN_D_lp] at hN_D_norm
      have hs_cut : Summable (fun n ↦ (⟪trunc N n,
          dGammaSector n (cutOp A hA (K ^ 2)) (trunc N n)⟫_ℂ).re) :=
        hsumN.congr fun n ↦ norm_sq_dGammaSector_bounded_rpow_half hB n (trunc N n) (hsecN n)
      rw [norm_sq_dGamma_bounded_rpow_half_eq_tsum hB hN_DK]
      exact (Summable.tsum_le_tsum (fun n ↦
        re_inner_dGammaSector_cut_le_rpow_half hA hA_nn n K ⟨trunc N n, hsecND n⟩)
        hs_cut hsumND).trans (hN_D_norm.symm.le.trans hN_D_le)
    have hRf_sq : ‖cutRpowOp A hA (1 / 2) K (f : H)‖ ^ 2 ≤ ‖A.rpow hA hA_nn (1 / 2) f‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_cutRpowOp_apply_le hA hA_nn (1 / 2) K f) 2
    have hN_norm_sq := htrunc_norm N
    calc
      ∑ n ∈ Finset.range M, (⟪weylOp (f : H) (trunc N) n,
          dGammaSector n (cutOp A hA (K ^ 2)) (weylOp (f : H) (trunc N) n)⟫_ℂ).re
        ≤ ‖DK ⟨weylOp (f : H) (trunc N), hWN_DK⟩‖ ^ 2 := hsum_part
      _ ≤ 2 * ‖DK ⟨trunc N, hN_DK⟩‖ ^ 2 +
            2 * ‖cutRpowOp A hA (1 / 2) K (f : H)‖ ^ 2 * ‖trunc N‖ ^ 2 := hWN_le
      _ ≤ 2 * ‖D Ψ‖ ^ 2 + 2 * ‖A.rpow hA hA_nn (1 / 2) f‖ ^ 2 * ‖(Ψ : SymFock H)‖ ^ 2 := by
          gcongr
  have hsecW : ∀ n : ℕ, ∃ hw : weylOp (f : H) (Ψ : SymFock H) n ∈
      ((dGammaSectorOp A hA n).rpow (isSelfAdjoint_dGammaSectorOp A hA n)
        (isNonnegative_dGammaSectorOp hA hA_nn n) (1 / 2)).domain,
      ‖(dGammaSectorOp A hA n).rpow (isSelfAdjoint_dGammaSectorOp A hA n)
        (isNonnegative_dGammaSectorOp hA hA_nn n) (1 / 2)
        ⟨weylOp (f : H) (Ψ : SymFock H) n, hw⟩‖ ≤ Real.sqrt bound := fun n ↦ by
    refine mem_dGammaSectorOp_rpow_half_of_cut_le hA hA_nn (Real.sqrt_nonneg bound) fun K ↦ ?_
    rw [Real.sq_sqrt hbound_nn]
    have h1 := hfin_cut K (n + 1)
    have hnn : ∀ m : ℕ, 0 ≤ (⟪weylOp (f : H) (Ψ : SymFock H) m,
        dGammaSector m (cutOp A hA (K ^ 2)) (weylOp (f : H) (Ψ : SymFock H) m)⟫_ℂ).re := fun m ↦ by
      rw [← cutSqrtOp_adjoint_comp_self hA hA_nn K]
      cases m with
      | zero => simp
      | succ k => rw [re_inner_dGammaSector_comp_adjoint_self]; positivity
    exact (Finset.single_le_sum (fun m _ ↦ hnn m)
      (Finset.mem_range.mpr (Nat.lt_succ_self n))).trans h1
  have hpart_le : ∀ M : ℕ, ∑ n ∈ Finset.range M, ‖(dGammaSectorOp A hA n).rpow
      (isSelfAdjoint_dGammaSectorOp A hA n) (isNonnegative_dGammaSectorOp hA hA_nn n) (1 / 2)
      ⟨weylOp (f : H) (Ψ : SymFock H) n, (hsecW n).1⟩‖ ^ 2 ≤ bound := fun M ↦ by
    have hlim : Tendsto (fun K : ℕ ↦ ∑ n ∈ Finset.range M,
        (⟪weylOp (f : H) (Ψ : SymFock H) n,
          dGammaSector n (cutOp A hA (K ^ 2)) (weylOp (f : H) (Ψ : SymFock H) n)⟫_ℂ).re) atTop
        (𝓝 (∑ n ∈ Finset.range M, ‖(dGammaSectorOp A hA n).rpow
          (isSelfAdjoint_dGammaSectorOp A hA n) (isNonnegative_dGammaSectorOp hA hA_nn n) (1 / 2)
          ⟨weylOp (f : H) (Ψ : SymFock H) n, (hsecW n).1⟩‖ ^ 2)) :=
      tendsto_finsetSum _ fun n _ ↦
        tendsto_re_inner_dGammaSector_cut hA hA_nn n ⟨_, (hsecW n).1⟩
    exact le_of_tendsto hlim (Eventually.of_forall fun K ↦ hfin_cut K M)
  have hsumW : Summable (fun n : ℕ ↦ ‖(dGammaSectorOp A hA n).rpow
      (isSelfAdjoint_dGammaSectorOp A hA n) (isNonnegative_dGammaSectorOp hA hA_nn n) (1 / 2)
      ⟨weylOp (f : H) (Ψ : SymFock H) n, (hsecW n).1⟩‖ ^ 2) :=
    summable_of_sum_range_le (fun _ ↦ sq_nonneg _) hpart_le
  have hW_lp : weylOp (f : H) (Ψ : SymFock H) ∈ (lpDirectSum fun n ↦ (dGammaSectorOp A hA n).rpow
      (isSelfAdjoint_dGammaSectorOp A hA n) (isNonnegative_dGammaSectorOp hA hA_nn n)
      (1 / 2)).domain :=
    mem_lpDirectSum_domain_iff.mpr ⟨fun n ↦ (hsecW n).1, hsumW⟩
  have hW_D : weylOp (f : H) (Ψ : SymFock H) ∈ D.domain := by
    change weylOp (f : H) (Ψ : SymFock H) ∈ ((dGamma A hA).rpow
      (isSelfAdjoint_dGamma A hA) (isNonnegative_dGamma hA hA_nn) (1 / 2)).domain
    exact (congrArg (fun (T : SymFock H →ₗ.[ℂ] SymFock H) ↦
      weylOp (f : H) (Ψ : SymFock H) ∈ T.domain) (rpow_dGamma hA hA_nn (1 / 2))).mpr hW_lp
  refine ⟨hW_D, ?_⟩
  have hnW := norm_sq_lpDirectSum_apply _ ⟨weylOp (f : H) (Ψ : SymFock H), hW_lp⟩
    (fun n ↦ (hsecW n).1)
  rw [← linearPMap_congr_apply (rpow_dGamma hA hA_nn (1 / 2)) hW_D hW_lp] at hnW
  change ‖D ⟨weylOp (f : H) (Ψ : SymFock H), hW_D⟩‖ ^ 2 ≤ bound
  rw [hnW]
  exact hsumW.tsum_le_of_sum_range_le hpart_le

/-- Domain preservation for `dGamma(A)^{1/2}` under `weylOp f` when `f ∈ dom(A^{1/2})`. -/
theorem weylOp_mem_dGamma_rpow_half_domain {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    (hA_nn : A.IsNonnegative) (f : (A.rpow hA hA_nn (1 / 2)).domain) {Ψ : SymFock H}
    (hΨ : Ψ ∈ ((dGamma A hA).rpow (isSelfAdjoint_dGamma A hA)
      (isNonnegative_dGamma hA hA_nn) (1 / 2)).domain) :
    weylOp (f : H) Ψ ∈ ((dGamma A hA).rpow (isSelfAdjoint_dGamma A hA)
      (isNonnegative_dGamma hA hA_nn) (1 / 2)).domain :=
  (weylOp_mem_dGamma_rpow_half_domain_and_le hA hA_nn f ⟨Ψ, hΨ⟩).1

/-- Quadratic bound
`‖(dGamma A)^{1/2} (W(f) Ψ)‖² ≤ 2 ‖(dGamma A)^{1/2} Ψ‖² + 2 ‖A^{1/2} f‖² ‖Ψ‖²`
for `f ∈ dom(A^{1/2})` and `Ψ ∈ dom(dGamma(A)^{1/2})`. -/
theorem norm_sq_dGamma_rpow_half_weylOp_le {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    (hA_nn : A.IsNonnegative) (f : (A.rpow hA hA_nn (1 / 2)).domain)
    (Ψ : ((dGamma A hA).rpow (isSelfAdjoint_dGamma A hA)
      (isNonnegative_dGamma hA hA_nn) (1 / 2)).domain) :
    ‖(dGamma A hA).rpow (isSelfAdjoint_dGamma A hA) (isNonnegative_dGamma hA hA_nn) (1 / 2)
      ⟨weylOp (f : H) (Ψ : SymFock H),
        weylOp_mem_dGamma_rpow_half_domain hA hA_nn f Ψ.property⟩‖ ^ 2 ≤
      2 * ‖(dGamma A hA).rpow (isSelfAdjoint_dGamma A hA)
        (isNonnegative_dGamma hA hA_nn) (1 / 2) Ψ‖ ^ 2 +
        2 * ‖A.rpow hA hA_nn (1 / 2) f‖ ^ 2 * ‖(Ψ : SymFock H)‖ ^ 2 :=
  (weylOp_mem_dGamma_rpow_half_domain_and_le hA hA_nn f Ψ).2

omit [CompleteSpace H] in
private lemma createOp_sub_vec (u v : H) (Ψ : (numberOpSqrt (H := H)).domain) :
    createOp (u - v) Ψ = createOp u Ψ - createOp v Ψ := by
  refine lp.ext (funext fun n ↦ ?_)
  cases n with
  | zero => simp
  | succ m =>
    rw [FunLike.coe_sub, Pi.sub_apply, createOp_apply_succ, createOp_apply_succ,
      createOp_apply_succ, sub_eq_add_neg, createSector_add_vec, ← neg_one_smul ℂ v,
      createSector_smul_vec]
    simp [sub_eq_add_neg]

omit [CompleteSpace H] in
private lemma annihilOp_sub_vec (u v : H) (Ψ : (numberOpSqrt (H := H)).domain) :
    annihilOp (u - v) Ψ = annihilOp u Ψ - annihilOp v Ψ := by
  refine lp.ext (funext fun n ↦ ?_)
  rw [FunLike.coe_sub, Pi.sub_apply, annihilOp_apply, annihilOp_apply, annihilOp_apply,
    sub_eq_add_neg, annihilSector_add_vec, ← neg_one_smul ℂ v, annihilSector_smul_vec]
  simp [sub_eq_add_neg]

/-- Exact energy-form Weyl shift identity on `D(N^{1/2}) ∩ D(dGamma(A)^{1/2})` for `f ∈ D(A)`:
`‖(dGamma A)^{1/2} (W(f) Ψ)‖² =`
`‖(dGamma A)^{1/2} Ψ‖² + Re ⟪Ψ, fieldOp (A f) Ψ⟫ + ‖A^{1/2} f‖² ‖Ψ‖²`. -/
theorem norm_sq_dGamma_rpow_half_weylOp {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    (hA_nn : A.IsNonnegative) (f : A.domain) (Ψ : (numberOpSqrt (H := H)).domain)
    (hΨ_dG : (Ψ : SymFock H) ∈ ((dGamma A hA).rpow (isSelfAdjoint_dGamma A hA)
      (isNonnegative_dGamma hA hA_nn) (1 / 2)).domain) :
    let hf_1 : (f : H) ∈ (A.rpow hA hA_nn 1).domain := by rw [LinearPMap.rpow_one]; exact f.property
    let hf_12 : (f : H) ∈ (A.rpow hA hA_nn (1 / 2)).domain :=
      LinearPMap.rpow_domain_le_of_le hA hA_nn (p := 1) (q := 1 / 2)
        (by norm_num) (by norm_num) hf_1
    ‖(dGamma A hA).rpow (isSelfAdjoint_dGamma A hA) (isNonnegative_dGamma hA hA_nn) (1 / 2)
      ⟨weylOp (f : H) (Ψ : SymFock H),
        weylOp_mem_dGamma_rpow_half_domain hA hA_nn ⟨(f : H), hf_12⟩ hΨ_dG⟩‖ ^ 2 =
      ‖(dGamma A hA).rpow (isSelfAdjoint_dGamma A hA) (isNonnegative_dGamma hA hA_nn) (1 / 2)
        ⟨(Ψ : SymFock H), hΨ_dG⟩‖ ^ 2 + (⟪(Ψ : SymFock H), fieldOp (A f) Ψ⟫_ℂ).re +
        ‖A.rpow hA hA_nn (1 / 2) ⟨(f : H), hf_12⟩‖ ^ 2 * ‖(Ψ : SymFock H)‖ ^ 2 := by
  intro hf_1 hf_12
  have hWΨ_dG := weylOp_mem_dGamma_rpow_half_domain hA hA_nn ⟨(f : H), hf_12⟩ hΨ_dG
  have hlhs := tendsto_tsum_dGamma_cut_of_mem_rpow_half hA hA_nn
    ⟨weylOp (f : H) (Ψ : SymFock H), hWΨ_dG⟩
  have hrhs1 := tendsto_tsum_dGamma_cut_of_mem_rpow_half hA hA_nn ⟨(Ψ : SymFock H), hΨ_dG⟩
  have hcut_f : Tendsto (fun K : ℕ ↦ cutOp A hA (K ^ 2) (f : H)) atTop (𝓝 (A f)) := by
    have hf_bf : (f : H) ∈ (A.borelFunc hA id measurable_id).domain := by
      rw [LinearPMap.borelFunc_id hA]; exact f.property
    have hlim := (LinearPMap.tendsto_borelFunc_apply hA measurable_id ⟨(f : H), hf_bf⟩).comp
      (tendsto_pow_atTop two_ne_zero)
    rwa [linearPMap_congr_apply (LinearPMap.borelFunc_id hA) hf_bf f.property] at hlim
  have hfield_cut : Tendsto (fun K : ℕ ↦ fieldOp (cutOp A hA (K ^ 2) (f : H)) Ψ)
      atTop (𝓝 (fieldOp (A f) Ψ)) := by
    rw [Metric.tendsto_nhds]; intro ε hε
    let S := 2 * ‖numberOpShiftSqrt (toShiftSqrtDomain Ψ)‖ + 1; have hS : 0 < S := by positivity
    filter_upwards [(Metric.tendsto_nhds.mp hcut_f) (ε / S) (by positivity)] with K hK
    rw [dist_eq_norm] at hK ⊢
    rw [show fieldOp (cutOp A hA (K ^ 2) (f : H)) Ψ - fieldOp (A f) Ψ =
        fieldOp (cutOp A hA (K ^ 2) (f : H) - A f) Ψ by
      rw [fieldOp_apply, fieldOp_apply, fieldOp_apply, createOp_sub_vec, annihilOp_sub_vec]; abel]
    have hle : 2 * ‖cutOp A hA (K ^ 2) (f : H) - A f‖ *
        ‖numberOpShiftSqrt (toShiftSqrtDomain Ψ)‖ ≤
        ‖cutOp A hA (K ^ 2) (f : H) - A f‖ * S := by
      dsimp [S]; nlinarith [norm_nonneg (cutOp A hA (K ^ 2) (f : H) - A f)]
    exact ((norm_fieldOp_le _ Ψ).trans hle).trans_lt
      ((mul_lt_mul_of_pos_right hK hS).trans_eq (div_mul_cancel₀ _ hS.ne'))
  have hrpow_f := LinearPMap.tendsto_rpow_apply hA hA_nn (1 / 2) ⟨(f : H), hf_12⟩
  have hrhs := (hrhs1.add ((Complex.continuous_re.tendsto _).comp
    ((tendsto_const_nhds (x := (Ψ : SymFock H))).inner hfield_cut))).add
    ((hrpow_f.norm.pow 2).mul_const (‖(Ψ : SymFock H)‖ ^ 2))
  refine tendsto_nhds_unique hlhs (hrhs.congr fun K ↦ ?_)
  have hB := cutOp_sq_nonneg hA hA_nn K
  obtain ⟨hΨ_DK, hWΨ_DK, h_id_K, _⟩ :=
    norm_sq_dGamma_cut_weylOp_of_mem_numberOpSqrt hA hA_nn K (f : H) Ψ
  rwa [← norm_sq_dGamma_bounded_rpow_half_eq_tsum hB hΨ_DK,
    ← norm_sq_dGamma_bounded_rpow_half_eq_tsum hB hWΨ_DK, eq_comm]

end WeylDGamma

end SymmetricFock

end
