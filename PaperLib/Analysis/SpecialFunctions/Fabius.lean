module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Topology.MetricSpace.Contracting

/-!
# The Classical Fabius Function

This module constructs the classical Fabius function `Real.fabius : ℝ → ℝ` by an elementary
method — Banach's fixed-point theorem on $C([0, 1], \mathbb{R})$ producing the compactly
supported $C^\infty$ Rvachev bump on $[0, 2]$, followed by compatible dyadic extension via
normalized iterated derivatives — and establishes its defining delay-differential equation,
smoothness, symmetries, global and interval uniqueness, strict monotonicity on $[0, 1]$, and
Arias de Reyna's moment identity.

## Main declarations

* `Real.fabius`: the classical Fabius function on $\mathbb{R}$.
* `Real.IsFabiusFunction`, `Real.isFabiusFunction_def`, `Real.isFabiusFunction_iff`: characterizing
  predicate for a function vanishing on $(-\infty, 0]$, symmetric via $f(1 - x) = 1 - f(x)$ on
  $[0, 1]$, and solving $f'(x) = 2 f(2 x)$ on $\mathbb{R}$.
* `Real.fabius_of_nonpos`, `Real.fabius_zero`, `Real.fabius_one`, `Real.fabius_one_half`,
  `Real.fabius_one_sub`, `Real.fabius_one_add`, `Real.fabius_one_add_eq_one_sub`: support,
  special values, and reflection symmetries on $[0, 2]$.
* `Real.hasDerivAt_fabius`, `Real.deriv_fabius`, `Real.contDiff_fabius`, `Real.continuous_fabius`,
  `Real.differentiable_fabius`, `Real.fabius_eq_integral`: delay-differential equation,
  $C^\infty$-smoothness, and integral identity.
* `Real.isFabiusFunction_fabius`, `Real.not_isFabiusFunction_zero`, `Real.eqOn_fabius_Icc`,
  `Real.eq_fabius_of_isFabiusFunction`: existence, nontriviality, and uniqueness on $[0, 1]$
  and on all of $\mathbb{R}$.
* `Real.monotoneOn_fabius_Icc`, `Real.fabius_nonneg_of_mem_Icc`, `Real.fabius_le_one_of_mem_Icc`,
  `Real.fabius_pos_of_mem_Ioc`, `Real.strictMonoOn_fabius_Icc`: bounds, positivity, and strict
  monotonicity on $[0, 1]$.
* `Real.integral_fabius_mul_pow`: Arias de Reyna's moment identity expressing
  $\int_0^1 F(x) x^n\,dx$ in terms of $F(2^{-n-1})$.
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace Real

/-! ### Banach fixed-point construction on `[0, 1]` -/

private noncomputable def reflectUnit (x : Icc (0 : ℝ) 1) : Icc (0 : ℝ) 1 :=
  ⟨1 - x.val, by linarith [x.property.1, x.property.2], by linarith [x.property.1, x.property.2]⟩

private noncomputable def evenExt (f : C(Icc (0 : ℝ) 1, ℝ)) (u : ℝ) : ℝ :=
  f (Set.projIcc (0 : ℝ) 1 zero_le_one (1 - |u - 1|))

private lemma continuous_evenExt (f : C(Icc (0 : ℝ) 1, ℝ)) : Continuous (evenExt f) :=
  f.continuous.comp (continuous_projIcc.comp (by fun_prop))

private lemma evenExt_eq_apply (f : C(Icc (0 : ℝ) 1, ℝ)) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    evenExt f u = f ⟨u, hu⟩ := by
  have h1 : 1 - |u - 1| = u := by rw [abs_of_nonpos (by linarith [hu.2])]; ring
  simp [evenExt, h1, Set.projIcc_of_mem zero_le_one hu]

private lemma evenExt_symm_two (f : C(Icc (0 : ℝ) 1, ℝ)) (u : ℝ) :
    evenExt f (2 - u) = evenExt f u := by
  simp [evenExt, show 2 - u - 1 = 1 - u by ring, abs_sub_comm]

private lemma evenExt_of_nonpos {f : C(Icc (0 : ℝ) 1, ℝ)}
    (hf0 : f ⟨0, left_mem_Icc.mpr zero_le_one⟩ = 0) {u : ℝ} (hu : u ≤ 0) :
    evenExt f u = 0 := by
  have h1 : 1 - |u - 1| ≤ 0 := by rw [abs_of_nonpos (by linarith)]; linarith
  rw [evenExt, Set.projIcc_of_le_left zero_le_one h1]
  exact hf0

private lemma evenExt_of_two_le {f : C(Icc (0 : ℝ) 1, ℝ)}
    (hf0 : f ⟨0, left_mem_Icc.mpr zero_le_one⟩ = 0) {u : ℝ} (hu : 2 ≤ u) :
    evenExt f u = 0 := by
  rw [← evenExt_symm_two]
  exact evenExt_of_nonpos hf0 (by linarith)

private lemma abs_evenExt_sub_le_dist (f g : C(Icc (0 : ℝ) 1, ℝ)) (u : ℝ) :
    |evenExt f u - evenExt g u| ≤ dist f g := by
  simpa [evenExt, Real.dist_eq] using ContinuousMap.dist_apply_le_dist
    (Set.projIcc (0 : ℝ) 1 zero_le_one (1 - |u - 1|)) (f := f) (g := g)

private lemma intervalIntegral_eq_zero_of_eq_zero {f : ℝ → ℝ} {a b : ℝ}
    (hf : ∀ u ∈ Set.uIcc a b, f u = 0) : ∫ u in a..b, f u = 0 := by
  rw [intervalIntegral.integral_congr hf, intervalIntegral.integral_zero]

private def fabiusSymmSet : Set C(Icc (0 : ℝ) 1, ℝ) :=
  {f | f ⟨0, left_mem_Icc.mpr zero_le_one⟩ = 0 ∧ ∀ x, f (reflectUnit x) = 1 - f x}

private def fabiusMonoSet : Set C(Icc (0 : ℝ) 1, ℝ) :=
  {f | f ∈ fabiusSymmSet ∧ Monotone f}

private lemma isClosed_fabiusMonoSet : IsClosed fabiusMonoSet := by
  have h0 : IsClosed {f : C(Icc (0 : ℝ) 1, ℝ) | f ⟨0, left_mem_Icc.mpr zero_le_one⟩ = 0} :=
    isClosed_eq (continuous_eval_const _) continuous_const
  have h1 : IsClosed {f : C(Icc (0 : ℝ) 1, ℝ) | ∀ x, f (reflectUnit x) = 1 - f x} := by
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun x ↦ isClosed_eq (continuous_eval_const (reflectUnit x))
      (continuous_const.sub (continuous_eval_const x))
  have h2 : IsClosed {f : C(Icc (0 : ℝ) 1, ℝ) | Monotone f} := by
    have heq : {f : C(Icc (0 : ℝ) 1, ℝ) | Monotone f} =
        ⋂ x : Icc (0 : ℝ) 1, ⋂ y : Icc (0 : ℝ) 1, ⋂ (_ : x ≤ y),
          {f : C(Icc (0 : ℝ) 1, ℝ) | f x ≤ f y} := by
      ext f; simp only [mem_ofPred_eq, mem_iInter, Monotone]
    rw [heq]
    exact isClosed_iInter fun x ↦ isClosed_iInter fun y ↦ isClosed_iInter fun _ ↦
      isClosed_le (continuous_eval_const x) (continuous_eval_const y)
  have heq : fabiusMonoSet =
      ({f : C(Icc (0 : ℝ) 1, ℝ) | f ⟨0, left_mem_Icc.mpr zero_le_one⟩ = 0} ∩
        {f : C(Icc (0 : ℝ) 1, ℝ) | ∀ x, f (reflectUnit x) = 1 - f x}) ∩
      {f : C(Icc (0 : ℝ) 1, ℝ) | Monotone f} := by
    ext f; simp [fabiusMonoSet, fabiusSymmSet]
  rw [heq]
  exact (h0.inter h1).inter h2

private lemma id_mem_fabiusMonoSet :
    (⟨fun x : Icc (0 : ℝ) 1 ↦ x.val, continuous_subtypeVal⟩ : C(Icc (0 : ℝ) 1, ℝ)) ∈
      fabiusMonoSet :=
  ⟨⟨rfl, fun _ ↦ rfl⟩, fun _ _ h ↦ h⟩

private lemma integral_evenExt_zero_one {f : C(Icc (0 : ℝ) 1, ℝ)} (hf : f ∈ fabiusSymmSet) :
    ∫ u in (0 : ℝ)..1, evenExt f u = 1 / 2 := by
  have hsub : ∫ u in (0 : ℝ)..1, evenExt f (1 - u) = ∫ u in (0 : ℝ)..1, evenExt f u := by
    simp [intervalIntegral.integral_comp_sub_left]
  have hcongr : ∫ u in (0 : ℝ)..1, evenExt f (1 - u) = ∫ u in (0 : ℝ)..1, (1 - evenExt f u) := by
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [Set.uIcc_of_le zero_le_one] at hu
    have hu' : 1 - u ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hu.2], by linarith [hu.1]⟩
    rw [evenExt_eq_apply f hu', evenExt_eq_apply f hu]
    exact hf.2 ⟨u, hu⟩
  have hcalc : ∫ u in (0 : ℝ)..1, (1 - evenExt f u) = 1 - ∫ u in (0 : ℝ)..1, evenExt f u := by
    rw [intervalIntegral.integral_sub intervalIntegrable_const
      ((continuous_evenExt f).intervalIntegrable 0 1)]
    simp
  linarith

private lemma integral_evenExt_zero_two {f : C(Icc (0 : ℝ) 1, ℝ)} (hf : f ∈ fabiusSymmSet) :
    ∫ u in (0 : ℝ)..2, evenExt f u = 1 := by
  have hcont := continuous_evenExt f
  have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hcont.intervalIntegrable 0 1) (hcont.intervalIntegrable 1 2)
  have h12 : ∫ u in (1 : ℝ)..2, evenExt f u = ∫ u in (0 : ℝ)..1, evenExt f u := by
    have hcomp := intervalIntegral.integral_comp_sub_left (fun u ↦ evenExt f u) (2 : ℝ)
      (a := 0) (b := 1)
    rw [show (fun u ↦ evenExt f (2 - u)) = evenExt f from funext (evenExt_symm_two f)] at hcomp
    simpa [show (2 : ℝ) - 1 = 1 by norm_num, show (2 : ℝ) - 0 = 2 by norm_num] using hcomp.symm
  rw [← hsplit, h12, integral_evenExt_zero_one hf]
  norm_num

private noncomputable def fabiusOp (f : C(Icc (0 : ℝ) 1, ℝ)) : C(Icc (0 : ℝ) 1, ℝ) where
  toFun x := ∫ u in (0 : ℝ)..(2 * x.val), evenExt f u
  continuous_toFun :=
    (intervalIntegral.continuous_primitive
      (fun a b ↦ (continuous_evenExt f).intervalIntegrable a b) 0).comp
      (continuous_const.mul continuous_subtypeVal)

private lemma fabiusOp_mem_symmSet {f : C(Icc (0 : ℝ) 1, ℝ)} (hf : f ∈ fabiusSymmSet) :
    fabiusOp f ∈ fabiusSymmSet := by
  refine ⟨by simp [fabiusOp], fun x ↦ ?_⟩
  change (∫ u in (0 : ℝ)..(2 * (1 - x.val)), evenExt f u) =
    1 - ∫ u in (0 : ℝ)..(2 * x.val), evenExt f u
  have hcont := continuous_evenExt f
  have hsub : ∫ u in (0 : ℝ)..(2 * x.val), evenExt f u =
      ∫ v in (2 - 2 * x.val)..2, evenExt f v := by
    have hcomp := intervalIntegral.integral_comp_sub_left (fun u ↦ evenExt f u) (2 : ℝ)
      (a := 0) (b := 2 * x.val)
    rw [show (fun u ↦ evenExt f (2 - u)) = evenExt f from funext (evenExt_symm_two f)] at hcomp
    simpa [sub_zero] using hcomp
  have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hcont.intervalIntegrable 0 (2 - 2 * x.val)) (hcont.intervalIntegrable (2 - 2 * x.val) 2)
  rw [integral_evenExt_zero_two hf] at hadd
  rw [show 2 * (1 - x.val) = 2 - 2 * x.val by ring, hsub]
  linarith

private lemma fabiusOp_mem_monoSet {f : C(Icc (0 : ℝ) 1, ℝ)} (hf : f ∈ fabiusMonoSet) :
    fabiusOp f ∈ fabiusMonoSet := by
  have hcont := continuous_evenExt f
  refine ⟨fabiusOp_mem_symmSet hf.1, fun x y hxy ↦ ?_⟩
  change (∫ u in (0 : ℝ)..(2 * x.val), evenExt f u) ≤ ∫ u in (0 : ℝ)..(2 * y.val), evenExt f u
  have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hcont.intervalIntegrable 0 (2 * x.val)) (hcont.intervalIntegrable (2 * x.val) (2 * y.val))
  have hnonneg : 0 ≤ ∫ u in (2 * x.val)..(2 * y.val), evenExt f u :=
    intervalIntegral.integral_nonneg (by linarith [show x.val ≤ y.val from hxy]) fun u _ ↦ by
      rw [← hf.1.1]
      exact hf.2 (Set.projIcc (0 : ℝ) 1 zero_le_one (1 - |u - 1|)).property.1
  linarith

private lemma dist_fabiusOp_le {f g : C(Icc (0 : ℝ) 1, ℝ)}
    (hf : f ∈ fabiusSymmSet) (hg : g ∈ fabiusSymmSet) :
    dist (fabiusOp f) (fabiusOp g) ≤ (1 / 2 : ℝ) * dist f g := by
  have hhalf : ∀ x : Icc (0 : ℝ) 1, x.val ≤ 1 / 2 →
      dist (fabiusOp f x) (fabiusOp g x) ≤ (1 / 2 : ℝ) * dist f g := by
    intro x hx
    rw [Real.dist_eq]
    change |((∫ u in (0 : ℝ)..(2 * x.val), evenExt f u) -
      ∫ u in (0 : ℝ)..(2 * x.val), evenExt g u)| ≤ (1 / 2 : ℝ) * dist f g
    have hcf := continuous_evenExt f
    have hcg := continuous_evenExt g
    rw [← intervalIntegral.integral_sub (hcf.intervalIntegrable _ _) (hcg.intervalIntegrable _ _)]
    have hnorm : ∀ a b : ℝ, a ≤ b →
        |∫ u in a..b, (evenExt f u - evenExt g u)| ≤ dist f g * (b - a) := by
      intro a b hab
      have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (C := dist f g)
        (a := a) (b := b) (f := fun u ↦ evenExt f u - evenExt g u)
        fun u _ ↦ by simpa [Real.norm_eq_abs] using abs_evenExt_sub_le_dist f g u
      rwa [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hab)] at hbd
    by_cases hx4 : 2 * x.val ≤ 1 / 2
    · calc |∫ u in (0 : ℝ)..(2 * x.val), (evenExt f u - evenExt g u)|
          ≤ dist f g * (2 * x.val - 0) := hnorm 0 (2 * x.val) (by linarith [x.property.1])
        _ ≤ dist f g * (1 / 2) := mul_le_mul_of_nonneg_left (by linarith) dist_nonneg
        _ = (1 / 2 : ℝ) * dist f g := mul_comm _ _
    · push Not at hx4
      have htot : ∫ u in (0 : ℝ)..1, (evenExt f u - evenExt g u) = 0 := by
        rw [intervalIntegral.integral_sub (hcf.intervalIntegrable _ _) (hcg.intervalIntegrable _ _),
          integral_evenExt_zero_one hf, integral_evenExt_zero_one hg, sub_self]
      have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        ((hcf.sub hcg).intervalIntegrable 0 (2 * x.val))
        ((hcf.sub hcg).intervalIntegrable (2 * x.val) 1)
      dsimp only [Pi.sub_apply] at hsplit
      rw [show (∫ u in (0 : ℝ)..(2 * x.val), (evenExt f u - evenExt g u)) =
          -(∫ u in (2 * x.val)..1, (evenExt f u - evenExt g u)) by linarith, abs_neg]
      calc |∫ u in (2 * x.val)..1, (evenExt f u - evenExt g u)|
          ≤ dist f g * (1 - 2 * x.val) := hnorm (2 * x.val) 1 (by linarith)
        _ ≤ dist f g * (1 / 2) := mul_le_mul_of_nonneg_left (by linarith) dist_nonneg
        _ = (1 / 2 : ℝ) * dist f g := mul_comm _ _
  rw [ContinuousMap.dist_le (by positivity)]
  intro x
  rcases le_total x.val (1 / 2) with hx | hx
  · exact hhalf x hx
  · have heq : dist (fabiusOp f x) (fabiusOp g x) =
        dist (fabiusOp f (reflectUnit x)) (fabiusOp g (reflectUnit x)) := by
      rw [Real.dist_eq, Real.dist_eq, (fabiusOp_mem_symmSet hf).2 x, (fabiusOp_mem_symmSet hg).2 x,
        show (1 - fabiusOp f x) - (1 - fabiusOp g x) = -(fabiusOp f x - fabiusOp g x) by ring,
        abs_neg]
    rw [heq]
    exact hhalf (reflectUnit x) (by change 1 - x.val ≤ 1 / 2; linarith)

private lemma fabiusOp_mapsTo_monoSet : Set.MapsTo fabiusOp fabiusMonoSet fabiusMonoSet :=
  fun _ hf ↦ fabiusOp_mem_monoSet hf

private lemma contractingWith_fabiusOp :
    ContractingWith (1 / 2 : NNReal)
      (fabiusOp_mapsTo_monoSet.restrict fabiusOp fabiusMonoSet fabiusMonoSet) := by
  refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun f g ↦ ?_⟩
  change dist (fabiusOp f.val) (fabiusOp g.val) ≤ ((1 / 2 : NNReal) : ℝ) * dist f.val g.val
  simpa using dist_fabiusOp_le f.property.1 g.property.1

private lemma exists_fabiusUnit :
    ∃ f ∈ fabiusMonoSet, Function.IsFixedPt fabiusOp f := by
  let x₀ : C(Icc (0 : ℝ) 1, ℝ) := ⟨fun x ↦ x.val, continuous_subtypeVal⟩
  rcases contractingWith_fabiusOp.exists_fixedPoint' isClosed_fabiusMonoSet.isComplete
      fabiusOp_mapsTo_monoSet id_mem_fabiusMonoSet (edist_ne_top x₀ (fabiusOp x₀)) with
    ⟨f, hf, hfix, _, _⟩
  exact ⟨f, hf, hfix⟩

private noncomputable def fabiusUnit : C(Icc (0 : ℝ) 1, ℝ) :=
  Classical.choose exists_fabiusUnit

private lemma fabiusUnit_mem_monoSet : fabiusUnit ∈ fabiusMonoSet :=
  (Classical.choose_spec exists_fabiusUnit).1

private lemma fabiusOp_fabiusUnit : fabiusOp fabiusUnit = fabiusUnit :=
  (Classical.choose_spec exists_fabiusUnit).2

private lemma eq_fabiusUnit_of_fixedPt {f : C(Icc (0 : ℝ) 1, ℝ)} (hf : f ∈ fabiusSymmSet)
    (hfix : fabiusOp f = f) : f = fabiusUnit := by
  have hle : dist f fabiusUnit ≤ (1 / 2 : ℝ) * dist f fabiusUnit := by
    calc dist f fabiusUnit = dist (fabiusOp f) (fabiusOp fabiusUnit) := by
          rw [hfix, fabiusOp_fabiusUnit]
      _ ≤ (1 / 2 : ℝ) * dist f fabiusUnit := dist_fabiusOp_le hf fabiusUnit_mem_monoSet.1
  exact dist_eq_zero.mp (by linarith [dist_nonneg (x := f) (y := fabiusUnit)])

/-! ### Smooth Rvachev bump on `[0, 2]` and scaled iterated derivatives -/

private noncomputable def rvachevBump : ℝ → ℝ :=
  evenExt fabiusUnit

private lemma continuous_rvachevBump : Continuous rvachevBump :=
  continuous_evenExt fabiusUnit

private lemma rvachevBump_of_nonpos {x : ℝ} (hx : x ≤ 0) : rvachevBump x = 0 :=
  evenExt_of_nonpos fabiusUnit_mem_monoSet.1.1 hx

private lemma rvachevBump_of_two_le {x : ℝ} (hx : 2 ≤ x) : rvachevBump x = 0 :=
  evenExt_of_two_le fabiusUnit_mem_monoSet.1.1 hx

private lemma rvachevBump_symm_two (x : ℝ) : rvachevBump (2 - x) = rvachevBump x :=
  evenExt_symm_two fabiusUnit x

private lemma rvachevBump_eq_unit {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    rvachevBump x = fabiusUnit ⟨x, hx⟩ :=
  evenExt_eq_apply fabiusUnit hx

private lemma rvachevBump_eq_integral_Icc {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    rvachevBump x = ∫ u in (0 : ℝ)..(2 * x), rvachevBump u := by
  rw [rvachevBump_eq_unit hx]
  exact (congrArg (fun g : C(Icc (0 : ℝ) 1, ℝ) ↦ g ⟨x, hx⟩) fabiusOp_fabiusUnit).symm

private lemma integral_rvachevBump_of_nonpos {a : ℝ} (ha : a ≤ 0) :
    ∫ u in (0 : ℝ)..a, rvachevBump u = 0 :=
  intervalIntegral_eq_zero_of_eq_zero fun _ hu ↦
    rvachevBump_of_nonpos (by rw [Set.uIcc_of_ge ha] at hu; exact hu.2)

private lemma integral_rvachevBump_of_two_le {b : ℝ} (hb : 2 ≤ b) :
    ∫ u in (0 : ℝ)..b, rvachevBump u = 1 := by
  have hcont := continuous_rvachevBump
  have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hcont.intervalIntegrable 0 2) (hcont.intervalIntegrable 2 b)
  have htail : ∫ u in (2 : ℝ)..b, rvachevBump u = 0 :=
    intervalIntegral_eq_zero_of_eq_zero fun _ hu ↦
      rvachevBump_of_two_le (by rw [Set.uIcc_of_le hb] at hu; exact hu.1)
  rw [← hsplit, htail, add_zero]
  exact integral_evenExt_zero_two fabiusUnit_mem_monoSet.1

private lemma rvachevBump_eq_integral (x : ℝ) :
    rvachevBump x =
      ∫ t in (0 : ℝ)..x, (2 * rvachevBump (2 * t) - 2 * rvachevBump (2 * t - 2)) := by
  have hcont := continuous_rvachevBump
  have h1 : (∫ t in (0 : ℝ)..x, 2 * rvachevBump (2 * t)) =
      ∫ u in (0 : ℝ)..(2 * x), rvachevBump u := by
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_mul_left rvachevBump (two_ne_zero : (2 : ℝ) ≠ 0)]
    simp
  have h2 : (∫ t in (0 : ℝ)..x, 2 * rvachevBump (2 * t - 2)) =
      ∫ u in (0 : ℝ)..(2 * x - 2), rvachevBump u := by
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_mul_sub rvachevBump (two_ne_zero : (2 : ℝ) ≠ 0) 2]
    have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hcont.intervalIntegrable (-2) 0) (hcont.intervalIntegrable 0 (2 * x - 2))
    have hneg : ∫ u in (-2 : ℝ)..0, rvachevBump u = 0 :=
      intervalIntegral_eq_zero_of_eq_zero fun _ hu ↦
        rvachevBump_of_nonpos (by rw [Set.uIcc_of_le (by norm_num)] at hu; exact hu.2)
    rw [hneg, zero_add] at hsplit
    rw [mul_zero, zero_sub, ← hsplit, smul_eq_mul]
    ring
  have hint1 : IntervalIntegrable (fun t ↦ 2 * rvachevBump (2 * t)) volume 0 x :=
    (continuous_const.mul (hcont.comp (continuous_const.mul continuous_id))).intervalIntegrable 0 x
  have hint2 : IntervalIntegrable (fun t ↦ 2 * rvachevBump (2 * t - 2)) volume 0 x :=
    (continuous_const.mul (hcont.comp
      ((continuous_const.mul continuous_id).sub continuous_const))).intervalIntegrable 0 x
  rw [intervalIntegral.integral_sub hint1 hint2, h1, h2]
  by_cases hx0 : x ≤ 0
  · rw [rvachevBump_of_nonpos hx0, integral_rvachevBump_of_nonpos (a := 2 * x) (by linarith),
      integral_rvachevBump_of_nonpos (a := 2 * x - 2) (by linarith), sub_self]
  · push Not at hx0
    by_cases hx1 : x ≤ 1
    · rw [integral_rvachevBump_of_nonpos (a := 2 * x - 2) (by linarith), sub_zero]
      exact rvachevBump_eq_integral_Icc ⟨hx0.le, hx1⟩
    · push Not at hx1
      by_cases hx2 : x ≤ 2
      · rw [integral_rvachevBump_of_two_le (b := 2 * x) (by linarith)]
        have hmem : x - 1 ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
        have hmem' : 2 - x ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
        rw [show 2 * x - 2 = 2 * (x - 1) by ring, ← rvachevBump_eq_integral_Icc hmem,
          rvachevBump_eq_unit hmem, ← rvachevBump_symm_two x, rvachevBump_eq_unit hmem']
        have hsym := fabiusUnit_mem_monoSet.1.2 ⟨x - 1, hmem⟩
        have harg : reflectUnit ⟨x - 1, hmem⟩ = ⟨2 - x, hmem'⟩ := by
          ext; change 1 - (x - 1) = 2 - x; ring
        rwa [harg] at hsym
      · push Not at hx2
        rw [rvachevBump_of_two_le hx2.le, integral_rvachevBump_of_two_le (b := 2 * x) (by linarith),
          integral_rvachevBump_of_two_le (b := 2 * x - 2) (by linarith), sub_self]

private lemma hasDerivAt_rvachevBump (x : ℝ) :
    HasDerivAt rvachevBump (2 * rvachevBump (2 * x) - 2 * rvachevBump (2 * x - 2)) x := by
  have hcont : Continuous fun t : ℝ ↦ 2 * rvachevBump (2 * t) - 2 * rvachevBump (2 * t - 2) := by
    have hc := continuous_rvachevBump
    exact (continuous_const.mul (hc.comp (continuous_const.mul continuous_id))).sub
      (continuous_const.mul (hc.comp ((continuous_const.mul continuous_id).sub continuous_const)))
  simpa [← rvachevBump_eq_integral] using intervalIntegral.integral_hasDerivAt_right
    (hcont.intervalIntegrable 0 x) (hcont.stronglyMeasurableAtFilter volume (𝓝 x))
    hcont.continuousAt

private lemma deriv_rvachevBump :
    deriv rvachevBump = fun x ↦ 2 * rvachevBump (2 * x) - 2 * rvachevBump (2 * x - 2) :=
  funext fun x ↦ (hasDerivAt_rvachevBump x).deriv

private lemma contDiff_rvachevBump : ContDiff ℝ (⊤ : ℕ∞) rvachevBump := by
  rw [contDiff_infty]
  intro n
  induction n with
  | zero => exact contDiff_zero.mpr continuous_rvachevBump
  | succ n ih =>
    rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv]
    refine ⟨fun x ↦ (hasDerivAt_rvachevBump x).differentiableAt, by simp, ?_⟩
    rw [deriv_rvachevBump]
    exact (contDiff_const.mul (ih.comp (contDiff_const.mul contDiff_id))).sub
      (contDiff_const.mul (ih.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)))

private lemma contDiff_iteratedDeriv_infty {f : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (k : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (iteratedDeriv k f) := by
  induction k with
  | zero => simpa [iteratedDeriv_zero] using hf
  | succ k ih =>
    rw [iteratedDeriv_succ, contDiff_infty]
    intro n
    exact (contDiff_succ_iff_deriv.mp ((contDiff_infty.mp ih) (n + 1))).2.2

private lemma iteratedDeriv_succ_rvachevBump_of_lt_one (k : ℕ) {t : ℝ} (ht : t < 1) :
    iteratedDeriv (k + 1) rvachevBump t =
      (2 : ℝ) ^ (k + 1) * iteratedDeriv k rvachevBump (2 * t) := by
  have hev : deriv rvachevBump =ᶠ[𝓝 t] fun s ↦ 2 * rvachevBump (2 * s) := by
    filter_upwards [isOpen_Iio.mem_nhds ht] with s hs
    rw [deriv_rvachevBump]
    dsimp only
    rw [rvachevBump_of_nonpos (x := 2 * s - 2) (by linarith [show s < 1 from hs]), mul_zero,
      sub_zero]
  rw [iteratedDeriv_succ', hev.iteratedDeriv_eq k, iteratedDeriv_const_mul_field,
    congrFun (iteratedDeriv_comp_const_mul (n := k)
      ((contDiff_infty.mp contDiff_rvachevBump) k) (2 : ℝ)) t]
  ring

private noncomputable def scaledDeriv (k : ℕ) (x : ℝ) : ℝ :=
  ((2 : ℝ) ^ (k * (k + 1) / 2))⁻¹ * iteratedDeriv k rvachevBump (x / (2 : ℝ) ^ k)

private lemma tri_succ (k : ℕ) : (k + 1) * (k + 2) / 2 = k * (k + 1) / 2 + (k + 1) := by
  rw [show (k + 1) * (k + 2) = k * (k + 1) + 2 * (k + 1) by ring,
    Nat.add_mul_div_left _ _ (by norm_num)]

private lemma scaledDeriv_succ_eq (k : ℕ) {x : ℝ} (hx : x < (2 : ℝ) ^ (k + 1)) :
    scaledDeriv (k + 1) x = scaledDeriv k x := by
  have hpow : (0 : ℝ) < (2 : ℝ) ^ (k + 1) := by positivity
  unfold scaledDeriv
  rw [iteratedDeriv_succ_rvachevBump_of_lt_one k ((div_lt_one hpow).mpr hx), tri_succ k, pow_add,
    mul_inv, show 2 * (x / (2 : ℝ) ^ (k + 1)) = x / (2 : ℝ) ^ k by rw [pow_succ]; field_simp]
  field_simp [hpow.ne']

private lemma scaledDeriv_eq_of_le {k m : ℕ} (hkm : k ≤ m) {x : ℝ} (hx : x < (2 : ℝ) ^ (k + 1)) :
    scaledDeriv m x = scaledDeriv k x := by
  induction m, hkm using Nat.le_induction with
  | base => rfl
  | succ m hkm ih =>
    rw [scaledDeriv_succ_eq m (hx.trans_le
      (pow_le_pow_right₀ (by norm_num) (Nat.add_le_add_right hkm 1))), ih]

private lemma lt_two_pow_ceil_succ (x : ℝ) :
    x < (2 : ℝ) ^ (Nat.ceil (max x 0) + 1) := by
  set m := Nat.ceil (max x 0)
  have h1 : x ≤ (m : ℝ) := (le_max_left x 0).trans (Nat.le_ceil (max x 0))
  have h2 : (m : ℝ) < (2 : ℝ) ^ m := by exact_mod_cast Nat.lt_two_pow_self (n := m)
  have h3 : (2 : ℝ) ^ m ≤ (2 : ℝ) ^ (m + 1) := pow_le_pow_right₀ (by norm_num) (Nat.le_succ m)
  linarith

/-! ### Definition and fundamental properties of `Real.fabius` -/

/-- The classical Fabius function `Real.fabius : ℝ → ℝ`, the unique smooth function vanishing on
`(-∞, 0]`, satisfying `fabius (1 - x) = 1 - fabius x` on `[0, 1]`, and solving the
delay-differential equation `fabius'(x) = 2 * fabius (2 * x)` on `ℝ`. -/
noncomputable def fabius (x : ℝ) : ℝ :=
  scaledDeriv (Nat.ceil (max x 0) + 1) x

private lemma fabius_eq_scaledDeriv {k : ℕ} {x : ℝ} (hx : x < (2 : ℝ) ^ (k + 1)) :
    fabius x = scaledDeriv k x := by
  unfold fabius
  set n := Nat.ceil (max x 0) + 1
  have hxn : x < (2 : ℝ) ^ (n + 1) :=
    (lt_two_pow_ceil_succ x).trans_le (pow_le_pow_right₀ (by norm_num) (Nat.le_succ n))
  rcases le_total k n with hkn | hnk
  · exact scaledDeriv_eq_of_le hkn hx
  · exact (scaledDeriv_eq_of_le hnk hxn).symm

private lemma fabius_eq_rvachevBump {x : ℝ} (hx : x ≤ 2) :
    fabius x = rvachevBump x := by
  rcases hx.eq_or_lt with rfl | hlt
  · rw [fabius_eq_scaledDeriv (k := 1) (x := 2) (by norm_num)]
    unfold scaledDeriv
    rw [iteratedDeriv_one, deriv_rvachevBump, rvachevBump_of_two_le (by norm_num),
      show (2 : ℝ) / (2 : ℝ) ^ 1 = 1 by norm_num]
    dsimp only
    rw [rvachevBump_of_two_le (x := 2 * 1) (by norm_num),
      rvachevBump_of_nonpos (x := 2 * 1 - 2) (by norm_num)]
    norm_num
  · simpa [scaledDeriv] using fabius_eq_scaledDeriv (k := 0) (by simpa using hlt)

/-- A real function `f : ℝ → ℝ` is a *Fabius function* if it vanishes on `(-∞, 0]`, satisfies
the reflection symmetry `f (1 - x) = 1 - f x` on `[0, 1]`, and obeys the delay-differential
equation `f'(x) = 2 * f (2 * x)` everywhere on `ℝ`. -/
@[expose]
def IsFabiusFunction (f : ℝ → ℝ) : Prop :=
  (∀ x ≤ 0, f x = 0) ∧
  (∀ x ∈ Set.Icc (0 : ℝ) 1, f (1 - x) = 1 - f x) ∧
  (∀ x : ℝ, HasDerivAt f (2 * f (2 * x)) x)

/-- Definitional unfolding of `Real.IsFabiusFunction`. -/
theorem isFabiusFunction_def (f : ℝ → ℝ) :
    IsFabiusFunction f =
      ((∀ x ≤ 0, f x = 0) ∧
       (∀ x ∈ Set.Icc (0 : ℝ) 1, f (1 - x) = 1 - f x) ∧
       (∀ x : ℝ, HasDerivAt f (2 * f (2 * x)) x)) :=
  rfl

/-- Characterization of `Real.IsFabiusFunction` as the conjunction of its three defining laws. -/
theorem isFabiusFunction_iff (f : ℝ → ℝ) :
    IsFabiusFunction f ↔
      (∀ x ≤ 0, f x = 0) ∧
      (∀ x ∈ Set.Icc (0 : ℝ) 1, f (1 - x) = 1 - f x) ∧
      (∀ x : ℝ, HasDerivAt f (2 * f (2 * x)) x) :=
  Iff.rfl

/-- The Fabius function vanishes identically on `(-∞, 0]`. -/
theorem fabius_of_nonpos {x : ℝ} (hx : x ≤ 0) : fabius x = 0 := by
  rw [fabius_eq_rvachevBump (by linarith), rvachevBump_of_nonpos hx]

/-- Boundary evaluation `fabius 0 = 0`. -/
@[simp, grind =]
theorem fabius_zero : fabius 0 = 0 :=
  fabius_of_nonpos le_rfl

/-- Reflection symmetry `fabius (1 - x) = 1 - fabius x` on `[0, 1]`. -/
theorem fabius_one_sub {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    fabius (1 - x) = 1 - fabius x := by
  have hx' : 1 - x ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hx.2], by linarith [hx.1]⟩
  rw [fabius_eq_rvachevBump (by linarith [hx'.2]), fabius_eq_rvachevBump (by linarith [hx.2]),
    rvachevBump_eq_unit hx', rvachevBump_eq_unit hx]
  exact fabiusUnit_mem_monoSet.1.2 ⟨x, hx⟩

/-- Boundary evaluation `fabius 1 = 1`. -/
@[simp, grind =]
theorem fabius_one : fabius 1 = 1 := by
  simpa using fabius_one_sub (x := 0) (left_mem_Icc.mpr zero_le_one)

/-- Midpoint evaluation `fabius (1 / 2) = 1 / 2`. -/
theorem fabius_one_half : fabius (1 / 2) = 1 / 2 := by
  have h := fabius_one_sub (x := 1 / 2) (by norm_num)
  linarith [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, h]

/-- Even symmetry about `1`: `fabius (1 + x) = fabius (1 - x)` for `x ∈ [0, 1]`. -/
theorem fabius_one_add {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    fabius (1 + x) = fabius (1 - x) := by
  rw [fabius_eq_rvachevBump (by linarith [hx.2]), fabius_eq_rvachevBump (by linarith [hx.1]),
    ← rvachevBump_symm_two (1 + x)]
  congr 1; ring

/-- Reflection identity on `[1, 2]`: `fabius (1 + x) = 1 - fabius x` for `x ∈ [0, 1]`. -/
theorem fabius_one_add_eq_one_sub {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    fabius (1 + x) = 1 - fabius x := by
  rw [fabius_one_add hx, fabius_one_sub hx]

/-! ### Delay-differential equation, smoothness, and integral identity -/

private lemma hasDerivAt_scaledDeriv (k : ℕ) (x : ℝ) :
    HasDerivAt (scaledDeriv k) (2 * scaledDeriv (k + 1) (2 * x)) x := by
  have hdiff : DifferentiableAt ℝ (iteratedDeriv k rvachevBump) (x / (2 : ℝ) ^ k) :=
    (((contDiff_infty.mp (contDiff_iteratedDeriv_infty contDiff_rvachevBump k)) 1).differentiable
      (by norm_num)).differentiableAt
  have h1 : HasDerivAt (iteratedDeriv k rvachevBump)
      (iteratedDeriv (k + 1) rvachevBump (x / (2 : ℝ) ^ k)) (x / (2 : ℝ) ^ k) := by
    rw [iteratedDeriv_succ]; exact hdiff.hasDerivAt
  have h2 : HasDerivAt (fun y : ℝ ↦ y / (2 : ℝ) ^ k) ((2 : ℝ) ^ k)⁻¹ x := by
    simpa [div_eq_mul_inv] using (hasDerivAt_id' x).mul_const ((2 : ℝ) ^ k)⁻¹
  have h3 : HasDerivAt (scaledDeriv k)
      (((2 : ℝ) ^ (k * (k + 1) / 2))⁻¹ *
        (iteratedDeriv (k + 1) rvachevBump (x / (2 : ℝ) ^ k) * ((2 : ℝ) ^ k)⁻¹)) x :=
    (h1.comp x h2).const_mul ((2 : ℝ) ^ (k * (k + 1) / 2))⁻¹
  refine h3.congr_deriv ?_
  unfold scaledDeriv
  rw [tri_succ k, pow_add, mul_inv,
    show 2 * x / (2 : ℝ) ^ (k + 1) = x / (2 : ℝ) ^ k by rw [pow_succ]; field_simp, pow_succ]
  have hne : (2 : ℝ) ^ k ≠ 0 := by positivity
  field_simp [hne]

/-- The Fabius function satisfies the delay-differential equation `fabius'(x) = 2 * fabius (2 * x)`
at every real number `x`. -/
theorem hasDerivAt_fabius (x : ℝ) : HasDerivAt fabius (2 * fabius (2 * x)) x := by
  set k := Nat.ceil (max x 0) + 1
  have hx : x < (2 : ℝ) ^ k := lt_two_pow_ceil_succ x
  have h2x : 2 * x < (2 : ℝ) ^ (k + 2) := by
    calc 2 * x < 2 * (2 : ℝ) ^ k := by linarith
      _ = (2 : ℝ) ^ (k + 1) := by rw [pow_succ]; ring
      _ ≤ (2 : ℝ) ^ (k + 2) := pow_le_pow_right₀ (by norm_num) (Nat.le_succ _)
  have hev : fabius =ᶠ[𝓝 x] scaledDeriv k := by
    filter_upwards [isOpen_Iio.mem_nhds (hx.trans_le
      (pow_le_pow_right₀ (by norm_num) (Nat.le_succ k)))] with y hy
    exact fabius_eq_scaledDeriv hy
  rw [fabius_eq_scaledDeriv h2x]
  exact (hasDerivAt_scaledDeriv k x).congr_of_eventuallyEq hev

/-- Explicit derivative formula `deriv fabius x = 2 * fabius (2 * x)` for all `x : ℝ`. -/
theorem deriv_fabius (x : ℝ) : deriv fabius x = 2 * fabius (2 * x) :=
  (hasDerivAt_fabius x).deriv

/-- The Fabius function is infinitely differentiable (`C^∞`) on `ℝ`. -/
theorem contDiff_fabius : ContDiff ℝ (⊤ : ℕ∞) fabius := by
  rw [contDiff_iff_contDiffAt]
  intro x
  set k := Nat.ceil (max x 0) + 1
  have hx : x < (2 : ℝ) ^ (k + 1) :=
    (lt_two_pow_ceil_succ x).trans_le (pow_le_pow_right₀ (by norm_num) (Nat.le_succ k))
  have hev : fabius =ᶠ[𝓝 x] scaledDeriv k := by
    filter_upwards [isOpen_Iio.mem_nhds hx] with y hy
    exact fabius_eq_scaledDeriv hy
  have hsmooth : ContDiff ℝ (⊤ : ℕ∞) (scaledDeriv k) :=
    contDiff_const.mul ((contDiff_iteratedDeriv_infty contDiff_rvachevBump k).comp
      (contDiff_id.div_const _))
  exact hsmooth.contDiffAt.congr_of_eventuallyEq hev

/-- The Fabius function is continuous on `ℝ`. -/
theorem continuous_fabius : Continuous fabius :=
  contDiff_fabius.continuous

/-- The Fabius function is differentiable everywhere on `ℝ`. -/
theorem differentiable_fabius : Differentiable ℝ fabius :=
  fun x ↦ (hasDerivAt_fabius x).differentiableAt

/-- Global integral identity `fabius x = ∫ u in (0 : ℝ)..(2 * x), fabius u` for every `x : ℝ`. -/
theorem fabius_eq_integral (x : ℝ) : fabius x = ∫ u in (0 : ℝ)..(2 * x), fabius u := by
  have hftc : (∫ t in (0 : ℝ)..x, 2 * fabius (2 * t)) = fabius x - fabius 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hasDerivAt_fabius t)
      ((continuous_const.mul (continuous_fabius.comp
        (continuous_const.mul continuous_id))).intervalIntegrable 0 x)
  rw [fabius_zero, sub_zero, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_left fabius (two_ne_zero : (2 : ℝ) ≠ 0)] at hftc
  simpa using hftc.symm

/-! ### Witnesses and uniqueness -/

/-- The constructed function `Real.fabius` satisfies `Real.IsFabiusFunction`. -/
theorem isFabiusFunction_fabius : IsFabiusFunction fabius :=
  ⟨fun _ hx ↦ fabius_of_nonpos hx, fun _ hx ↦ fabius_one_sub hx, hasDerivAt_fabius⟩

/-- The identically zero function is not a Fabius function. -/
theorem not_isFabiusFunction_zero : ¬ IsFabiusFunction 0 := by
  intro h
  have h1 := h.2.1 0 (left_mem_Icc.mpr zero_le_one)
  norm_num at h1

/-- Interval uniqueness: any continuous function on `[0, 1]` vanishing at `0`, satisfying
`f (1 - x) = 1 - f x` on `[0, 1]`, and solving `f'(x) = 2 * f (2 * x)` on `(0, 1 / 2)` agrees
with `Real.fabius` on `[0, 1]`. -/
theorem eqOn_fabius_Icc {f : ℝ → ℝ} (hf_cont : ContinuousOn f (Set.Icc 0 1))
    (hf0 : f 0 = 0) (hf_symm : ∀ x ∈ Set.Icc (0 : ℝ) 1, f (1 - x) = 1 - f x)
    (hf_deriv : ∀ x ∈ Set.Ioo (0 : ℝ) (1 / 2), HasDerivAt f (2 * f (2 * x)) x) :
    Set.EqOn f fabius (Set.Icc 0 1) := by
  let g : C(Icc (0 : ℝ) 1, ℝ) :=
    ⟨fun x ↦ f x.val, continuousOn_iff_continuous_domRestrict.mp hf_cont⟩
  have hg_symm : g ∈ fabiusSymmSet := ⟨hf0, fun x ↦ hf_symm x.val x.property⟩
  have hfix : fabiusOp g = g := by
    have hhalf : ∀ x : Icc (0 : ℝ) 1, x.val ≤ 1 / 2 → fabiusOp g x = g x := by
      intro x hx
      let φ : ℝ → ℝ := fun t ↦ f t - ∫ u in (0 : ℝ)..(2 * t), evenExt g u
      have hφ_cont : ContinuousOn φ (Icc 0 (1 / 2)) :=
        (hf_cont.mono (Icc_subset_Icc_right (by norm_num))).sub
          (((intervalIntegral.continuous_primitive
            (fun a b ↦ (continuous_evenExt g).intervalIntegrable a b) 0).comp
            (continuous_const.mul continuous_id)).continuousOn)
      have hφ_deriv : ∀ t ∈ interior (Icc (0 : ℝ) (1 / 2)), HasDerivAt φ 0 t := by
        intro t ht
        rw [interior_Icc] at ht
        have hc := continuous_evenExt g
        have hprim : HasDerivAt (fun s : ℝ ↦ ∫ u in (0 : ℝ)..(2 * s), evenExt g u)
            (2 * evenExt g (2 * t)) t := by
          have h1 := intervalIntegral.integral_hasDerivAt_right
            (hc.intervalIntegrable 0 (2 * t)) (hc.stronglyMeasurableAtFilter volume (𝓝 (2 * t)))
            hc.continuousAt
          have h2 : HasDerivAt (fun s : ℝ ↦ 2 * s) 2 t := by
            simpa using (hasDerivAt_id' t).const_mul (2 : ℝ)
          exact (h1.comp t h2).congr_deriv (mul_comm _ _)
        rw [evenExt_eq_apply g ⟨by linarith [ht.1], by linarith [ht.2]⟩] at hprim
        exact ((hf_deriv t ht).fun_sub hprim).congr_deriv (sub_self _)
      have h0mem : (0 : ℝ) ∈ Icc (0 : ℝ) (1 / 2) := left_mem_Icc.mpr (by norm_num)
      have hxmem : x.val ∈ Icc (0 : ℝ) (1 / 2) := ⟨x.property.1, hx⟩
      have hmono := monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2)) hφ_cont
        (fun t ht ↦ (hφ_deriv t ht).differentiableAt.differentiableWithinAt)
        (fun t ht ↦ by rw [(hφ_deriv t ht).deriv]) h0mem hxmem x.property.1
      have hanti := antitoneOn_of_deriv_nonpos (convex_Icc 0 (1 / 2)) hφ_cont
        (fun t ht ↦ (hφ_deriv t ht).differentiableAt.differentiableWithinAt)
        (fun t ht ↦ by rw [(hφ_deriv t ht).deriv]) h0mem hxmem x.property.1
      have hφx : φ x.val = 0 := (le_antisymm hanti hmono).trans (by simp [φ, hf0])
      change (∫ u in (0 : ℝ)..(2 * x.val), evenExt g u) = f x.val
      linarith [show f x.val - ∫ u in (0 : ℝ)..(2 * x.val), evenExt g u = 0 from hφx]
    ext x
    rcases le_total x.val (1 / 2) with hx | hx
    · exact hhalf x hx
    · have h1 := (fabiusOp_mem_symmSet hg_symm).2 x
      have h2 := hg_symm.2 x
      have h3 := hhalf (reflectUnit x) (by change 1 - x.val ≤ 1 / 2; linarith)
      linarith
  have hg_eq : g = fabiusUnit := eq_fabiusUnit_of_fixedPt hg_symm hfix
  intro x hx
  calc f x = g ⟨x, hx⟩ := rfl
    _ = fabiusUnit ⟨x, hx⟩ := congrArg (fun h : C(Icc (0 : ℝ) 1, ℝ) ↦ h ⟨x, hx⟩) hg_eq
    _ = rvachevBump x := (rvachevBump_eq_unit hx).symm
    _ = fabius x := (fabius_eq_rvachevBump (by linarith [hx.2])).symm

/-- Global uniqueness: any function satisfying `Real.IsFabiusFunction` equals `Real.fabius`
everywhere on `ℝ`. -/
theorem eq_fabius_of_isFabiusFunction {f : ℝ → ℝ} (hf : IsFabiusFunction f) : f = fabius := by
  have hf_cont : Continuous f :=
    Differentiable.continuous fun x ↦ (hf.2.2 x).differentiableAt
  have hIcc : Set.EqOn f fabius (Icc 0 1) :=
    eqOn_fabius_Icc hf_cont.continuousOn (hf.1 0 le_rfl) hf.2.1 fun x _ ↦ hf.2.2 x
  have hpow : ∀ n : ℕ, ∀ x < (2 : ℝ) ^ n, f x = fabius x := by
    intro n
    induction n with
    | zero =>
      intro x hx
      rw [pow_zero] at hx
      rcases le_or_gt x 0 with hx0 | hx0
      · rw [hf.1 x hx0, fabius_of_nonpos hx0]
      · exact hIcc ⟨hx0.le, hx.le⟩
    | succ n ih =>
      intro x hx
      have ht : x / 2 < (2 : ℝ) ^ n := by rw [pow_succ] at hx; linarith
      have hev : f =ᶠ[𝓝 (x / 2)] fabius := by
        filter_upwards [isOpen_Iio.mem_nhds ht] with y hy
        exact ih y hy
      have hd : deriv f (x / 2) = deriv fabius (x / 2) := hev.deriv_eq
      rw [(hf.2.2 (x / 2)).deriv, deriv_fabius (x / 2), show 2 * (x / 2) = x by ring] at hd
      linarith
  funext x
  exact hpow (Nat.ceil (max x 0) + 1) x (lt_two_pow_ceil_succ x)

/-! ### Bounds, positivity, and strict monotonicity on `[0, 1]` -/

/-- `Real.fabius` is monotone on `[0, 1]`. -/
theorem monotoneOn_fabius_Icc : MonotoneOn fabius (Set.Icc 0 1) := by
  intro x hx y hy hxy
  rw [fabius_eq_rvachevBump (by linarith [hx.2]), fabius_eq_rvachevBump (by linarith [hy.2]),
    rvachevBump_eq_unit hx, rvachevBump_eq_unit hy]
  exact fabiusUnit_mem_monoSet.2 hxy

/-- `Real.fabius` is nonnegative on `[0, 1]`. -/
theorem fabius_nonneg_of_mem_Icc {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) : 0 ≤ fabius x := by
  rw [← fabius_zero]
  exact monotoneOn_fabius_Icc (left_mem_Icc.mpr zero_le_one) hx hx.1

/-- `Real.fabius` is bounded above by `1` on `[0, 1]`. -/
theorem fabius_le_one_of_mem_Icc {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) : fabius x ≤ 1 := by
  rw [← fabius_one]
  exact monotoneOn_fabius_Icc hx (right_mem_Icc.mpr zero_le_one) hx.2

private lemma fabius_inv_two_pow_pos (n : ℕ) : 0 < fabius (1 / (2 : ℝ) ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hpos : (0 : ℝ) < 1 / (2 : ℝ) ^ n := by positivity
    have hle : 1 / (2 : ℝ) ^ n ≤ 1 :=
      div_le_one_of_le₀ (one_le_pow₀ (by norm_num)) (by positivity)
    rw [fabius_eq_integral, show 2 * (1 / (2 : ℝ) ^ (n + 1)) = 1 / (2 : ℝ) ^ n by
      rw [pow_succ]; field_simp]
    exact intervalIntegral.integral_pos hpos continuous_fabius.continuousOn
      (fun u hu ↦ fabius_nonneg_of_mem_Icc ⟨hu.1.le, hu.2.trans hle⟩)
      ⟨1 / (2 : ℝ) ^ n, right_mem_Icc.mpr hpos.le, ih⟩

/-- `Real.fabius` is strictly positive on `(0, 1]`. -/
theorem fabius_pos_of_mem_Ioc {x : ℝ} (hx : x ∈ Set.Ioc (0 : ℝ) 1) : 0 < fabius x := by
  rcases exists_pow_lt_of_lt_one hx.1 (by norm_num : (1 / 2 : ℝ) < 1) with ⟨n, hn⟩
  have h1 : 1 / (2 : ℝ) ^ n < x := by simpa [one_div, inv_pow] using hn
  exact (fabius_inv_two_pow_pos n).trans_le
    (monotoneOn_fabius_Icc ⟨by positivity, h1.le.trans hx.2⟩ ⟨hx.1.le, hx.2⟩ h1.le)

/-- `Real.fabius` is strictly increasing on `[0, 1]`. -/
theorem strictMonoOn_fabius_Icc : StrictMonoOn fabius (Set.Icc 0 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 1) continuous_fabius.continuousOn fun x hx ↦ ?_
  rw [interior_Icc] at hx
  rw [deriv_fabius]
  have hpos : 0 < fabius (2 * x) := by
    rcases le_or_gt x (1 / 2) with hx2 | hx2
    · exact fabius_pos_of_mem_Ioc ⟨by linarith [hx.1], by linarith⟩
    · rw [show 2 * x = 1 + (2 * x - 1) by ring,
        fabius_one_add ⟨by linarith, by linarith [hx.2]⟩]
      exact fabius_pos_of_mem_Ioc ⟨by linarith [hx.2], by linarith⟩
  linarith

/-! ### Arias de Reyna's moment identity -/

private noncomputable def fabiusAntideriv (k : ℕ) (x : ℝ) : ℝ :=
  (2 : ℝ) ^ (k * (k - 1) / 2) * fabius (x / (2 : ℝ) ^ k)

private lemma continuous_fabiusAntideriv (k : ℕ) : Continuous (fabiusAntideriv k) :=
  continuous_const.mul (continuous_fabius.comp (continuous_id.div_const _))

private lemma hasDerivAt_fabiusAntideriv (k : ℕ) (x : ℝ) :
    HasDerivAt (fabiusAntideriv (k + 1)) (fabiusAntideriv k x) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ t / (2 : ℝ) ^ (k + 1)) ((2 : ℝ) ^ (k + 1))⁻¹ x := by
    simpa [div_eq_mul_inv] using (hasDerivAt_id' x).mul_const ((2 : ℝ) ^ (k + 1))⁻¹
  have h2 : HasDerivAt (fun t : ℝ ↦ (2 : ℝ) ^ ((k + 1) * k / 2) * fabius (t / (2 : ℝ) ^ (k + 1)))
      ((2 : ℝ) ^ ((k + 1) * k / 2) *
        (2 * fabius (2 * (x / (2 : ℝ) ^ (k + 1))) * ((2 : ℝ) ^ (k + 1))⁻¹)) x :=
    ((hasDerivAt_fabius (x / (2 : ℝ) ^ (k + 1))).comp x h1).const_mul
      ((2 : ℝ) ^ ((k + 1) * k / 2))
  rw [show fabiusAntideriv (k + 1) =
      fun t : ℝ ↦ (2 : ℝ) ^ ((k + 1) * k / 2) * fabius (t / (2 : ℝ) ^ (k + 1)) by
    ext t; simp [fabiusAntideriv]]
  refine h2.congr_deriv ?_
  unfold fabiusAntideriv
  have hexp : (k + 1) * k / 2 = k * (k - 1) / 2 + k := by
    cases k with
    | zero => simp
    | succ m =>
      simp only [Nat.add_sub_cancel]
      rw [show (m + 1 + 1) * (m + 1) = (m + 1) * m + 2 * (m + 1) by ring,
        Nat.add_mul_div_left _ _ (by norm_num)]
  rw [show 2 * (x / (2 : ℝ) ^ (k + 1)) = x / (2 : ℝ) ^ k by rw [pow_succ]; field_simp,
    hexp, pow_add, pow_succ]
  have hne : (2 : ℝ) ^ k ≠ 0 := by positivity
  field_simp [hne]

private lemma integral_fabiusAntideriv_mul_one_sub_pow (m : ℕ) :
    ∀ k : ℕ, (∫ t in (0 : ℝ)..1, fabiusAntideriv k t * (1 - t) ^ m) =
      (m.factorial : ℝ) * fabiusAntideriv (k + m + 1) 1 := by
  induction m with
  | zero =>
    intro k
    simpa [fabiusAntideriv] using intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ ↦ hasDerivAt_fabiusAntideriv k t)
      ((continuous_fabiusAntideriv k).intervalIntegrable 0 1)
  | succ m ih =>
    intro k
    let u : ℝ → ℝ := fun t ↦ (1 - t) ^ (m + 1)
    let u' : ℝ → ℝ := fun t ↦ -((m + 1 : ℝ) * (1 - t) ^ m)
    have hu : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt u (u' t) t := fun t _ ↦ by
      have hlin : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t := by
        simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id' t)
      exact ((hasDerivAt_pow (m + 1) (1 - t)).comp t hlin).congr_deriv (by
        dsimp only [u']; push_cast; ring)
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu
      (fun t _ ↦ hasDerivAt_fabiusAntideriv k t)
      ((by fun_prop : Continuous u').intervalIntegrable 0 1)
      ((continuous_fabiusAntideriv k).intervalIntegrable 0 1)
    rw [intervalIntegral.integral_congr (g := fun t ↦ u t * fabiusAntideriv k t)
      (fun t _ ↦ mul_comm _ _), hibp]
    have hbd : u 1 * fabiusAntideriv (k + 1) 1 - u 0 * fabiusAntideriv (k + 1) 0 = 0 := by
      simp [u, fabiusAntideriv]
    have hrhs : (∫ t in (0 : ℝ)..1, u' t * fabiusAntideriv (k + 1) t) =
        -((m + 1 : ℝ) * ∫ t in (0 : ℝ)..1, fabiusAntideriv (k + 1) t * (1 - t) ^ m) := by
      rw [intervalIntegral.integral_congr
        (g := fun t ↦ (-(m + 1 : ℝ)) * (fabiusAntideriv (k + 1) t * (1 - t) ^ m))
        (fun t _ ↦ by dsimp only [u']; ring), intervalIntegral.integral_const_mul]
      ring
    rw [hbd, zero_sub, hrhs, neg_neg, ih (k + 1),
      show k + 1 + m + 1 = k + (m + 1) + 1 by omega, Nat.factorial_succ]
    push_cast
    ring

/-- Arias de Reyna's moment identity for the Fabius function on `[0, 1]`: for every `n : ℕ`,
`∫ x in 0..1, fabius x * x ^ n = 1 / (n + 1) - 2 ^ (n * (n + 1) / 2) * n! * fabius (2 ^ (-n - 1))`.
-/
theorem integral_fabius_mul_pow (n : ℕ) :
    (∫ x in (0 : ℝ)..1, fabius x * x ^ n) =
      1 / ((n : ℝ) + 1) -
        (2 : ℝ) ^ (n * (n + 1) / 2) * (n.factorial : ℝ) * fabius ((2 : ℝ) ^ (-(n : ℤ) - 1)) := by
  have hsub : (∫ x in (0 : ℝ)..1, fabius x * x ^ n) =
      ∫ t in (0 : ℝ)..1, fabius (1 - t) * (1 - t) ^ n := by
    simpa using (intervalIntegral.integral_comp_sub_left
      (fun x ↦ fabius x * x ^ n) (1 : ℝ) (a := 0) (b := 1)).symm
  have hcongr : (∫ t in (0 : ℝ)..1, fabius (1 - t) * (1 - t) ^ n) =
      ∫ t in (0 : ℝ)..1, ((1 - t) ^ n - fabius t * (1 - t) ^ n) := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le zero_le_one] at ht
    rw [fabius_one_sub ht]
    ring
  have hpow_int : (∫ t in (0 : ℝ)..1, (1 - t) ^ n) = 1 / ((n : ℝ) + 1) := by
    have hcomp := intervalIntegral.integral_comp_sub_left (fun x : ℝ ↦ x ^ n) (1 : ℝ)
      (a := 0) (b := 1)
    rw [show (1 : ℝ) - 1 = 0 by norm_num, sub_zero] at hcomp
    have hftc : (∫ x in (0 : ℝ)..1, x ^ n) =
        (1 : ℝ) ^ (n + 1) / ((n : ℝ) + 1) - (0 : ℝ) ^ (n + 1) / ((n : ℝ) + 1) := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun x : ℝ ↦ x ^ (n + 1) / ((n : ℝ) + 1)) (fun x _ ↦ ?_)
        ((continuous_pow n).intervalIntegrable 0 1)
      have hne : (n : ℝ) + 1 ≠ 0 := by positivity
      exact ((hasDerivAt_pow (n + 1) x).div_const ((n : ℝ) + 1)).congr_deriv (by
        push_cast; field_simp [hne])
    rw [hcomp, hftc]
    simp
  have hmom := integral_fabiusAntideriv_mul_one_sub_pow n 0
  rw [show (fun t ↦ fabiusAntideriv 0 t * (1 - t) ^ n) = fun t ↦ fabius t * (1 - t) ^ n by
    ext t; simp [fabiusAntideriv], zero_add] at hmom
  have hval : fabiusAntideriv (n + 1) 1 =
      (2 : ℝ) ^ (n * (n + 1) / 2) * fabius ((2 : ℝ) ^ (-(n : ℤ) - 1)) := by
    unfold fabiusAntideriv
    rw [show (n + 1) * (n + 1 - 1) = n * (n + 1) by simp [Nat.mul_comm],
      show (1 : ℝ) / (2 : ℝ) ^ (n + 1) = (2 : ℝ) ^ (-(n : ℤ) - 1) by
        rw [show -(n : ℤ) - 1 = -((n + 1 : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast,
          one_div]]
  have hint2 : IntervalIntegrable (fun t : ℝ ↦ fabius t * (1 - t) ^ n) volume 0 1 :=
    (continuous_fabius.mul (by fun_prop)).intervalIntegrable 0 1
  rw [hsub, hcongr, intervalIntegral.integral_sub
      ((by fun_prop : Continuous fun t : ℝ ↦ (1 - t) ^ n).intervalIntegrable 0 1) hint2,
    hpow_int, hmom, hval]
  ring

end Real
