/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.BoundedVariation.OperatorBV.LipschitzStarCover
public import PaperLib.Analysis.OperatorBV.Basic
public import PaperLib.Analysis.OperatorBV.Symbol
public import Mathlib.Analysis.Normed.Operator.Compact.Basic

import PaperLib.Analysis.BoundedVariation.OperatorBV.AveragedTaylor
import PaperLib.Analysis.BoundedVariation.OperatorBV.SmithCutoffOperator
import PaperLib.Analysis.BoundedVariation.OperatorBV.SmithKernel
import PaperLib.Analysis.BoundedVariation.OperatorBV.StarShapedMollification
import PaperLib.Analysis.BoundedVariation.OperatorBV.SymbolFactorization
import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension
import Mathlib.MeasureTheory.Function.LpSpace.Complete

/-!
# Compact Embedding of $\mathrm{BV}^{\mathbb{A}}$ on Star-Shaped Bounded Domains

Under standard Lean axioms, this module proves the compact embedding
`PaperLib.OperatorBV.bva_isCompactOperator_toLpCLM_of_isStarShapedWrtBall` of
$\mathrm{BV}^{\mathbb{A}}(U)$ into $L^1(U, \mu; V)$ for every $\mathbb{C}$-elliptic
constant-coefficient first-order symbol `A : E →L[ℝ] (V →L[ℝ] W)` and every bounded open domain
`U : Opens E` that is star-shaped with respect to an open ball `ball x₀ r₀ ⊆ U`.

When `dim E = 0`, `L¹(U; V)` is finite-dimensional, so compactness is immediate. When
`dim E ≥ 1`, contracted star-shaped mollifications `starShapedMollify` combine with the
Nullstellensatz symbol factorization, the finite-rank averaged Taylor projection
`taylorPolyProjCLM`, the compact smooth truncated Smith integral operator `smithAdjOpL1`, and the
uniform $O(\delta)$ Riesz-potential remainder estimate to approximate `BVA.toLpCLM` in operator
norm by compact operators `(Π_B + S_δ) ∘ BVA.toLpCLM` as `δ → 0⁺`.

## Main results

* `PaperLib.OperatorBV.bva_isCompactOperator_toLpCLM_of_isStarShapedWrtBall`:
  compactness of `BVA.toLpCLM` on any bounded open domain star-shaped with respect to a ball.

## References

* F. Gmeineder and B. Raiță, *Embeddings for $\mathbb{A}$-weakly differentiable functions on
  domains*, J. Funct. Anal. 277 (2019), no. 12, 108278.
* Pascal Steinke, *Inequalities for $\mathrm{BV}^{\mathbb{A}} $-Functions*, arXiv:2112.06019
  (2021) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace TauCeti OperatorBV
open scoped ContDiff ENNReal NNReal Topology

namespace PaperLib.OperatorBV

section StarShapedCompactness

private theorem bva_isCompactOperator_toLpCLM_of_finrank_eq_zero
    {E V W : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    (A : E →L[ℝ] (V →L[ℝ] W)) {μ : Measure E} [μ.IsAddHaarMeasure]
    {U : Opens E} (hU_bdd : Bornology.IsBounded (U : Set E))
    (hd : Module.finrank ℝ E = 0) :
    IsCompactOperator (BVA.toLpCLM (A := A) (μ := μ) (Ω := U)) := by
  have : Subsingleton E := Module.finrank_zero_iff.mp hd
  have _ : IsFiniteMeasure (μ.restrict (U : Set E)) := ⟨by simp [hU_bdd.measure_lt_top]⟩
  let constLp : V →ₗ[ℝ] (E →₁[μ.restrict (U : Set E)] V) :=
    { toFun := fun v ↦ (memLp_const v).toLp (fun _ ↦ v)
      map_add' := fun v₁ v₂ ↦ Lp.ext <| by
        filter_upwards [(memLp_const (v₁ + v₂)).coeFn_toLp,
          Lp.coeFn_add ((memLp_const v₁).toLp (fun _ ↦ v₁))
            ((memLp_const v₂).toLp (fun _ ↦ v₂)),
          (memLp_const v₁).coeFn_toLp, (memLp_const v₂).coeFn_toLp] with x h12 hadd h1 h2
        change ((memLp_const (v₁ + v₂)).toLp (fun _ ↦ v₁ + v₂) : E → V) x =
          (((memLp_const v₁).toLp (fun _ ↦ v₁) + (memLp_const v₂).toLp (fun _ ↦ v₂) :
            E →₁[μ.restrict (U : Set E)] V) : E → V) x
        rw [h12, hadd, Pi.add_apply, h1, h2]
      map_smul' := fun c v ↦ Lp.ext <| by
        filter_upwards [(memLp_const (c • v)).coeFn_toLp,
          Lp.coeFn_smul c ((memLp_const v).toLp (fun _ ↦ v)),
          (memLp_const v).coeFn_toLp] with x hcv hsm hv
        change ((memLp_const (c • v)).toLp (fun _ ↦ c • v) : E → V) x =
          ((c • (memLp_const v).toLp (fun _ ↦ v) :
            E →₁[μ.restrict (U : Set E)] V) : E → V) x
        rw [hcv, hsm, Pi.smul_apply, hv] }
  have hsurj : Function.Surjective constLp := fun f ↦ ⟨(f : E → V) 0, Lp.ext <| by
    filter_upwards [(memLp_const ((f : E → V) 0)).coeFn_toLp] with x hx
    change ((memLp_const ((f : E → V) 0)).toLp (fun _ ↦ (f : E → V) 0) : E → V) x =
      (f : E → V) x
    rw [hx, Subsingleton.elim x 0]⟩
  have hfin : FiniteDimensional ℝ (E →₁[μ.restrict (U : Set E)] V) :=
    Module.Finite.of_surjective constLp hsurj
  exact (isCompactOperator_id_iff_finiteDimensional.mpr hfin).comp_clm
    (BVA.toLpCLM (A := A) (μ := μ) (Ω := U))

private theorem starShapedMollify_sub_proj_cutoff_norm_le
    {E V W : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {A : E →L[ℝ] (V →L[ℝ] W)} {μ : Measure E} [μ.IsAddHaarMeasure]
    {U : Opens E} (hU_bdd : Bornology.IsBounded (U : Set E))
    {x₀ : E} {r₀ : ℝ} (hstar : IsStarShapedWrtBall (U : Set E) x₀ r₀)
    {η : E → ℝ} (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
    (hη1 : ∫ y, η y ∂μ = 1) (hηU : tsupport η ⊆ (U : Set E))
    (hstar_join : ∀ x ∈ (U : Set E), ∀ y ∈ tsupport η, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (1 - t) • y + t • x ∈ (U : Set E))
    {l : ℕ} (coeff : (Fin (l + 1) → Fin (Module.finrank ℝ E)) →
      (Fin l → Fin (Module.finrank ℝ E)) → (W →L[ℝ] V))
    (hfac : ∀ {S : Set E}, IsOpen S → ∀ {u : E → V}, ContDiffOn ℝ (l + 1) u S →
      ∀ x ∈ S, ∀ f : Fin (l + 1) → Fin (Module.finrank ℝ E),
        iterCoordDerivList (List.ofFn f) u x = ∑ g : Fin l → Fin (Module.finrank ℝ E),
          coeff f g (iterCoordDerivList (List.ofFn g) (firstOrderApply A u) x))
    {C : ℝ} (hC0 : 0 ≤ C)
    (hrem : ∀ {δ : ℝ}, 0 < δ → ∀ {g : E → W},
      ContinuousOn g (U : Set E) → IntegrableOn g (U : Set E) μ →
        ∫⁻ x in (U : Set E),
          ‖∫ z in (U : Set E),
            (smithKernel η coeff x z - smithKernelCutoff δ η coeff x z) (g z) ∂μ‖ₑ ∂μ ≤
          ENNReal.ofReal (C * δ) * ∫⁻ z in (U : Set E), ‖g z‖ₑ ∂μ)
    {δ : ℝ} (hδ : 0 < δ) (u : BVA A μ U)
    {lam : ℝ} (hlam : lam ∈ Set.Ioo (0 : ℝ) 1) :
    let proj := taylorPolyProjCLM (V := V) μ η hη hηc U hU_bdd hηU l
    let S_δ := smithAdjOpL1 μ δ hδ.ne' A η hη hηc coeff U hU_bdd
    let u_lam := starShapedMollify μ x₀ hstar.pos hlam U (u : E → V)
    let u_lamLp := (memLp_starShapedMollify x₀ hstar.pos hlam U u.integrableOn).toLp u_lam
    ‖u_lamLp - (proj + S_δ) u_lamLp‖ ≤
      (C * δ) * (lam / lam ^ Module.finrank ℝ E) * (aTotalVariationOn A μ U u).toReal := by
  intro proj S_δ u_lam u_lamLp
  have hmem := memLp_starShapedMollify x₀ hstar.pos hlam U u.integrableOn
  have hul_cd : ContDiff ℝ ∞ u_lam := starShapedMollify_contDiff x₀ hstar.pos hlam U u.integrableOn
  let g : E → W := firstOrderApply A u_lam
  have hg_cd : ContDiff ℝ ∞ g := contDiff_firstOrderApply A hul_cd
  have hg_cont : ContinuousOn g (U : Set E) := hg_cd.continuous.continuousOn
  have hg_tv : ∫⁻ z in (U : Set E), ‖g z‖ₑ ∂μ ≤
      ENNReal.ofReal (lam / lam ^ Module.finrank ℝ E) * aTotalVariationOn A μ U u :=
    firstOrderApply_starShapedMollify_setLIntegral_enorm_le A x₀ hstar.pos hlam U
      (fun y hy x hx t ht ↦ hstar.star hy hx ht) u.integrableOn
  have hg_int : IntegrableOn g (U : Set E) μ :=
    ⟨hg_cd.continuous.aestronglyMeasurable.restrict,
      hg_tv.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top u.aTotalVariationOn_lt_top)⟩
  have hae : (⇑(u_lamLp - (proj + S_δ) u_lamLp) : E → V) =ᵐ[μ.restrict (U : Set E)] fun x ↦
      ∫ z in (U : Set E),
        (smithKernel η coeff x z - smithKernelCutoff δ η coeff x z) (g z) ∂μ := by
    have hproj_ae := taylorPolyProjCLM_ae (V := V) μ η hη hηc U hU_bdd hηU l u_lamLp
    have hS_ae := smithAdjOpL1_ae μ δ hδ.ne' A η hη hηc coeff U hU_bdd u_lamLp
    filter_upwards [Lp.coeFn_sub u_lamLp ((proj + S_δ) u_lamLp), hmem.coeFn_toLp,
      Lp.coeFn_add (proj u_lamLp) (S_δ u_lamLp), hproj_ae, hS_ae,
      ae_restrict_mem U.isOpen.measurableSet] with x hsub hcoeu hadd hprojx hSx hxU
    have htaylor : taylorPolyProj μ η l (u_lamLp : E → V) x = taylorPolyProj μ η l u_lam x := by
      rw [taylorPolyProj_def, taylorPolyProj_def]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun σ _ ↦
        Finset.sum_congr rfl fun S _ ↦ congrArg _ (integral_congr_ae ?_)
      filter_upwards [ae_imp_of_ae_restrict hmem.coeFn_toLp] with y hy
      by_cases hyU : y ∈ (U : Set E)
      · rw [hy hyU]
      · simp [image_eq_zero_of_notMem_tsupport fun hm ↦
          hyU (hηU (taylorPolyWeight_tsupport_subset η k σ S hm))]
    have hadj_congr :
        ∫ z in (U : Set E), smithAdjKernelCutoff δ A η coeff x z ((u_lamLp : E → V) z) ∂μ =
          ∫ z in (U : Set E), smithAdjKernelCutoff δ A η coeff x z (u_lam z) ∂μ :=
      integral_congr_ae (hmem.coeFn_toLp.mono fun z hz ↦ by dsimp only; rw [hz])
    have hibp :
        ∫ z in (U : Set E), smithAdjKernelCutoff δ A η coeff x z (u_lam z) ∂μ =
          ∫ z in (U : Set E), smithKernelCutoff δ η coeff x z (g z) ∂μ :=
      (setIntegral_smithKernelCutoff_firstOrderApply U.isOpen hδ.ne' A hη hηc coeff
        (hstar_join x hxU) (hul_cd.contDiffOn.of_le (by simp))).symm
    have hrep : u_lam x = taylorPolyProj μ η l u_lam x +
        ∫ z in (U : Set E), smithKernel η coeff x z (g z) ∂μ :=
      eq_taylorPolyProj_add_setIntegral_smithKernel U.isOpen hη hηc hη1 hηU coeff
        (hul_cd.contDiffOn.of_le (by simp)) (hstar_join x hxU)
        (fun z hz f ↦ hfac U.isOpen (hul_cd.contDiffOn.of_le (by simp)) z hz f)
    have hk1 : IntegrableOn (fun z ↦ smithKernel η coeff x z (g z)) (U : Set E) μ :=
      (integrable_smithKernel_apply U.isOpen hη hηc (hstar_join x hxU) coeff hg_cont).integrableOn
    have hk2 : IntegrableOn (fun z ↦ smithKernelCutoff δ η coeff x z (g z)) (U : Set E) μ := by
      have hcont_k2 : Continuous (fun z ↦ smithKernelCutoff δ η coeff x z (g z)) :=
        ((smithKernelCutoff_contDiff hδ.ne' hη hηc coeff).comp
          (contDiff_const.prodMk contDiff_id)).continuous.clm_apply hg_cd.continuous
      have hcs_k2 : HasCompactSupport (fun z ↦ smithKernelCutoff δ η coeff x z (g z)) :=
        HasCompactSupport.of_support_subset_isCompact
          (hasCompactSupport_smithKernel hηc coeff x).isCompact fun z hz ↦ by
            by_contra hnot
            have h0 : smithKernelCutoff δ η coeff x z = 0 := by
              by_contra hne
              exact hnot (smithKernelCutoff_support_subset hne).2
            exact hz (by simp [h0])
      exact (hcont_k2.integrable_of_hasCompactSupport hcs_k2).integrableOn
    have hadd' : (((proj + S_δ) u_lamLp : E →₁[μ.restrict (U : Set E)] V) : E → V) x =
        (proj u_lamLp : E → V) x + (S_δ u_lamLp : E → V) x := hadd
    have hcoeu' : ((u_lamLp : E → V) x) = u_lam x := hcoeu
    rw [hsub, Pi.sub_apply, hcoeu', hadd', hprojx, htaylor, hSx, hadj_congr, hibp, hrep,
      add_sub_add_left_eq_sub, ← integral_sub hk1 hk2]
    exact integral_congr_ae (.of_forall fun z ↦ rfl)
  have heLp : eLpNorm (u_lamLp - (proj + S_δ) u_lamLp) 1 (μ.restrict (U : Set E)) ≤
      ENNReal.ofReal (C * δ) *
        (ENNReal.ofReal (lam / lam ^ Module.finrank ℝ E) * aTotalVariationOn A μ U u) := by
    rw [eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable _),
      lintegral_congr_ae (hae.mono fun x hx ↦ congrArg eNorm hx)]
    exact (hrem hδ hg_cont hg_int).trans (by gcongr)
  have hscale_nn : 0 ≤ lam / lam ^ Module.finrank ℝ E :=
    div_nonneg hlam.1.le (pow_nonneg hlam.1.le _)
  have hne_top : ENNReal.ofReal (C * δ) *
      (ENNReal.ofReal (lam / lam ^ Module.finrank ℝ E) * aTotalVariationOn A μ U u) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top u.aTotalVariationOn_lt_top.ne)
  rw [Lp.norm_def]
  refine (ENNReal.toReal_mono hne_top heLp).trans_eq ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (mul_nonneg hC0 hδ.le),
    ENNReal.toReal_ofReal hscale_nn]
  ring

/-- **Compact embedding of $\mathrm{BV}^{\mathbb{A}}(U)$ into $L^1(U; V)$ on star-shaped bounded
domains**: for every $\mathbb{C}$-elliptic constant-coefficient first-order symbol `A` between
finite-dimensional real inner product spaces and every bounded open set `U` star-shaped with respect
to a ball `ball x₀ r₀ ⊆ U`, the canonical inclusion `BVA.toLpCLM` is a compact linear operator. -/
theorem bva_isCompactOperator_toLpCLM_of_isStarShapedWrtBall
    {E V W : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {A : E →L[ℝ] (V →L[ℝ] W)} (hA : IsCEllipticSymbol A)
    {μ : Measure E} [μ.IsAddHaarMeasure]
    {U : Opens E} (hU_bdd : Bornology.IsBounded (U : Set E))
    {x₀ : E} {r₀ : ℝ} (hstar : IsStarShapedWrtBall (U : Set E) x₀ r₀) :
    IsCompactOperator (BVA.toLpCLM (A := A) (μ := μ) (Ω := U)) := by
  by_cases hd : Module.finrank ℝ E = 0
  · exact bva_isCompactOperator_toLpCLM_of_finrank_eq_zero A hU_bdd hd
  have hd_pos : 1 ≤ Module.finrank ℝ E := Nat.pos_of_ne_zero hd
  obtain ⟨l, coeff, hfac⟩ := exists_iterCoordDerivList_eq_sum_firstOrderApply hA
  let η := ballMollifier μ x₀ hstar.pos
  have hη : ContDiff ℝ ∞ η := ballMollifier_contDiff μ x₀ hstar.pos
  have hηc : HasCompactSupport η := ballMollifier_hasCompactSupport μ x₀ hstar.pos
  have hη1 : ∫ y, η y ∂μ = 1 := ballMollifier_integral_eq_one μ x₀ hstar.pos
  have hηU : tsupport η ⊆ (U : Set E) :=
    (ballMollifier_tsupport_subset_ball μ x₀ hstar.pos).trans hstar.ball_subset
  have hstar_join (x : E) (hx : x ∈ (U : Set E)) :
      ∀ y ∈ tsupport η, ∀ t ∈ Set.Icc (0 : ℝ) 1, (1 - t) • y + t • x ∈ (U : Set E) :=
    fun y hy t ht ↦ hstar.star (ballMollifier_tsupport_subset_ball μ x₀ hstar.pos hy) hx ht
  let proj := taylorPolyProjCLM (V := V) μ η hη hηc U hU_bdd hηU l
  have hproj : IsCompactOperator (proj : _ →L[ℝ] _) :=
    isCompactOperator_taylorPolyProjCLM μ η hη hηc U hU_bdd hηU l
  let S (δ : ℝ) (hδ : 0 < δ) := smithAdjOpL1 (V := V) μ δ hδ.ne' A η hη hηc coeff U hU_bdd
  have hS (δ : ℝ) (hδ : 0 < δ) : IsCompactOperator (S δ hδ : _ →L[ℝ] _) :=
    isCompactOperator_smithAdjOpL1 μ δ hδ.ne' A η hη hηc coeff U hU_bdd
  let T (δ : ℝ) (hδ : 0 < δ) : BVA A μ U →L[ℝ] (E →₁[μ.restrict (U : Set E)] V) :=
    (proj + S δ hδ).comp (BVA.toLpCLM (A := A) (μ := μ) (Ω := U))
  have hT_cpt (δ : ℝ) (hδ : 0 < δ) : IsCompactOperator (T δ hδ) :=
    (hproj.add (hS δ hδ)).comp_clm _
  obtain ⟨C, hC0, hrem⟩ :=
    setLIntegral_smithKernel_sub_smithKernelCutoff_le (μ := μ) hd_pos U hU_bdd hη hηc coeff
  let lam : ℕ → ℝ := fun n ↦ 1 - 1 / ((n : ℝ) + 3)
  have hhalf : ∀ n, lam n ∈ Set.Ioo (1 / 2 : ℝ) 1 := fun n ↦
    ⟨by have hlt : 1 / ((n : ℝ) + 3) < 1 / 2 :=
          one_div_lt_one_div_of_lt two_pos (by linarith [Nat.cast_nonneg (α := ℝ) n])
        linarith,
     sub_lt_self 1 (one_div_pos.mpr (by positivity))⟩
  have hlam01 : ∀ n, lam n ∈ Set.Ioo (0 : ℝ) 1 := fun n ↦
    ⟨by linarith [(hhalf n).1], (hhalf n).2⟩
  have hlim : Tendsto lam atTop (𝓝 1) := by
    have ht : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 3)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa only [lam, sub_zero] using tendsto_const_nhds.sub ht
  have hop (δ : ℝ) (hδ : 0 < δ) :
      ‖BVA.toLpCLM (A := A) (μ := μ) (Ω := U) - T δ hδ‖ ≤ C * δ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hC0 hδ.le) fun u ↦ ?_
    let u_nLp : ℕ → E →₁[μ.restrict (U : Set E)] V := fun n ↦
      (memLp_starShapedMollify x₀ hstar.pos (hlam01 n) U u.integrableOn).toLp
        (starShapedMollify μ x₀ hstar.pos (hlam01 n) U (u : E → V))
    have hconv_u : Tendsto u_nLp atTop (𝓝 (BVA.toLpCLM (A := A) (μ := μ) (Ω := U) u)) := by
      rw [BVA.toLpCLM_apply]
      exact tendsto_toLp_starShapedMollify x₀ hstar.pos U u hhalf hlim
    have hconv_err : Tendsto (fun n ↦ ‖u_nLp n - (proj + S δ hδ) (u_nLp n)‖) atTop
        (𝓝 ‖BVA.toLpCLM u - T δ hδ u‖) := by
      have h1 := hconv_u.sub (((proj + S δ hδ).continuous.tendsto _).comp hconv_u)
      simpa only [T, ContinuousLinearMap.comp_apply, Function.comp_def] using h1.norm
    have hscale_lim : Tendsto (fun n ↦ lam n / lam n ^ Module.finrank ℝ E) atTop (𝓝 1) := by
      have hpow : Tendsto (fun n ↦ lam n ^ Module.finrank ℝ E) atTop (𝓝 1) := by
        simpa using hlim.pow (Module.finrank ℝ E)
      have hdiv : Tendsto (fun n ↦ lam n / lam n ^ Module.finrank ℝ E) atTop (𝓝 (1 / 1)) :=
        hlim.div hpow one_ne_zero
      simpa only [div_one] using hdiv
    have hrhs_lim : Tendsto (fun n ↦ (C * δ) * (lam n / lam n ^ Module.finrank ℝ E) *
        (aTotalVariationOn A μ U u).toReal) atTop
        (𝓝 ((C * δ) * (aTotalVariationOn A μ U u).toReal)) := by
      simpa using ((tendsto_const_nhds.mul hscale_lim).mul_const
        (aTotalVariationOn A μ U u).toReal)
    have hbound : ‖BVA.toLpCLM u - T δ hδ u‖ ≤ (C * δ) * (aTotalVariationOn A μ U u).toReal :=
      le_of_tendsto_of_tendsto hconv_err hrhs_lim <| .of_forall fun n ↦
        starShapedMollify_sub_proj_cutoff_norm_le hU_bdd hstar hη hηc hη1 hηU hstar_join coeff
          hfac hC0 hrem hδ u (hlam01 n)
    have htv_le : (aTotalVariationOn A μ U u).toReal ≤ ‖u‖ := by
      rw [BVA.norm_def]
      exact le_add_of_nonneg_left (norm_nonneg u.toLp)
    exact hbound.trans (mul_le_mul_of_nonneg_left htv_le (mul_nonneg hC0 hδ.le))
  let δ_seq : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1)⁻¹
  have hδ_pos (k : ℕ) : 0 < δ_seq k := by positivity
  let T_seq : ℕ → BVA A μ U →L[ℝ] (E →₁[μ.restrict (U : Set E)] V) :=
    fun k ↦ T (δ_seq k) (hδ_pos k)
  have hδ_lim : Tendsto δ_seq atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hT_tendsto : Tendsto T_seq atTop (𝓝 (BVA.toLpCLM (A := A) (μ := μ) (Ω := U))) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      (by simpa using hδ_lim.const_mul C)
    rw [norm_sub_rev]
    exact hop (δ_seq k) (hδ_pos k)
  exact isCompactOperator_of_tendsto hT_tendsto (.of_forall fun k ↦ hT_cpt (δ_seq k) (hδ_pos k))

/-- Concrete non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` with `U = ball 0 1` and
Frobenius-valued `fullGradSymbol`: `BVA.toLpCLM` is a compact linear operator under standard Lean
axioms. -/
private theorem bva_isCompactOperator_toLpCLM_unitBall2D_witness :
    let E := EuclideanSpace ℝ (Fin 2)
    let A : E →L[ℝ] (E →L[ℝ] EuclideanSpace ℝ (Fin 2 × Fin 2)) :=
      (ContinuousLinearMap.compL ℝ E (E →L[ℝ] E) _ (frobeniusEquiv2D : _ →L[ℝ] _)).comp
        (fullGradSymbol E E)
    let U : Opens E := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
    IsCompactOperator (BVA.toLpCLM (A := A) (μ := (volume : Measure E)) (Ω := U)) := by
  intro E A U
  have hA : IsCEllipticSymbol A := by
    rw [isCEllipticSymbol_iff]
    intro ξ hξ v₁ v₂ hv
    refine (isCEllipticSymbol_iff _).mp (isCEllipticSymbol_fullGradSymbol E E) ξ hξ
      (Complexification.ext ?_ ?_)
    · have hre := congrArg Complexification.re hv
      simp only [A, complexSymbol_apply_re, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.compL_apply] at hre ⊢
      rw [← map_sub, ← map_sub] at hre
      exact frobeniusEquiv2D.injective hre
    · have him := congrArg Complexification.im hv
      simp only [A, complexSymbol_apply_im, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.compL_apply] at him ⊢
      rw [← map_add, ← map_add] at him
      exact frobeniusEquiv2D.injective him
  exact bva_isCompactOperator_toLpCLM_of_isStarShapedWrtBall hA Metric.isBounded_ball
    (isStarShapedWrtBall_ball (0 : E) one_pos)

end StarShapedCompactness

end PaperLib.OperatorBV

end
