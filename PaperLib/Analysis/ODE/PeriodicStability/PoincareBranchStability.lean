/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.ODE.PeriodicPoincare
public import PaperLib.Analysis.ODE.PeriodicStability.NonautStability

import PaperLib.Analysis.ODE.PeriodicStability.AnalyticFlow
import PaperLib.Analysis.ODE.PeriodicStability.PoincareStability
import TauCeti.Analysis.Calculus.JointImplicitFunction

/-!
# Persistence of Orbital Asymptotic Stability along Real-Analytic Continuation Branches

Under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), this module proves that
along a Poincaré real-analytic periodic continuation branch starting at a `T`-periodic planar orbit
with Schur–Cohn stable monodromy (`|M₀.det| < 1` and `|M₀.trace| < 1 + M₀.det`), every nearby
parameter value admits a locally unique `T`-periodic solution that is locally asymptotically stable
on `Set.Ici t₀` for every initial time `t₀ : ℝ`.

## Main results

- `PaperLib.ODE.exists_analyticOnNhd_asymptoticallyStable_periodic_branch`: persistence of orbital
  asymptotic stability along a Poincaré real-analytic periodic continuation branch.

## References

- B. Anderson and E. Jury, *A simplified Schur-Cohn test*, IEEE Trans. Automat. Control **18**
  (1973), no. 2, 157–163, `doi:10.1109/tac.1973.1100253`.
- V. I. Arnold, *Geometrical Methods in the Theory of Ordinary Differential Equations*,
  Springer-Verlag, New York, 1988, `doi:10.1007/978-1-4612-1037-5`, `ISBN 978-1-4612-6994-6`.
- John Guckenheimer and Philip Holmes, *Nonlinear Oscillations, Dynamical Systems, and Bifurcations
  of Vector Fields*, Springer-Verlag, New York, 1983, `doi:10.1007/978-1-4612-1140-2`,
  `ISBN 978-1-4612-7020-1`.
- Lawrence Perko, *Differential Equations and Dynamical Systems*, Springer-Verlag, New York, 2001,
  `doi:10.1007/978-1-4613-0003-8`, `ISBN 978-1-4612-6526-9`.
* Ivan Polekhin, *Asymptotically Stable Non-Falling Solutions of the Kapitza-Whitney Pendulum*,
  arXiv:2205.12057 (2022) (source licensed under CC BY 4.0).

## Tags

Poincaré continuation, orbital asymptotic stability, Schur–Cohn criterion, monodromy matrix,
real-analytic ODE
-/

public section

open Filter Function intervalIntegral Matrix Metric Set Topology
open scoped ContDiff ENNReal Matrix.Norms.Operator NNReal

open ODE (IsNonautAsymptoticallyStableOn IsNonautODESolOn IsNonautPeriodicODESol
  exists_analyticOnNhd_nonaut_picard_flow exists_isNonautPeriodicODESol_of_eq_endpoint
  isNonautAsymptoticallyStableOn_of_monodromy_schurCohn prodMatrixCLM prodMatrixCLM_apply
  prodMatrixCLM_one)

namespace PaperLib.ODE

section PoincareBranchStability

private lemma exists_int_mul_add_mem_Icc {T : ℝ} (hT : 0 < T) (t : ℝ) :
    ∃ (k : ℤ) (s : ℝ), s ∈ Icc (0 : ℝ) T ∧ t = (k : ℝ) * T + s := by
  refine ⟨⌊t / T⌋, t - (⌊t / T⌋ : ℝ) * T, ⟨?_, ?_⟩, by ring⟩
  · have hfl := Int.floor_le (t / T); rw [le_div_iff₀ hT] at hfl; linarith
  · have hlt := Int.lt_floor_add_one (t / T); rw [div_lt_iff₀ hT] at hlt; linarith

private noncomputable def prodMatrixCLM_CLM :
    Matrix (Fin 2) (Fin 2) ℝ →L[ℝ] ((ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) :=
  LinearMap.toContinuousLinearMap
    { toFun := prodMatrixCLM
      map_add' := fun M N ↦ ContinuousLinearMap.ext fun ⟨_, _⟩ ↦ by
        ext <;> simp [prodMatrixCLM_apply] <;> ring
      map_smul' := fun c M ↦ ContinuousLinearMap.ext fun ⟨_, _⟩ ↦ by
        ext <;> simp [prodMatrixCLM_apply] <;> ring }

private lemma prodMatrixCLM_mul (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    prodMatrixCLM (A * B) = (prodMatrixCLM A).comp (prodMatrixCLM B) := by
  refine ContinuousLinearMap.ext fun ⟨_, _⟩ ↦ ?_
  ext <;> simp [prodMatrixCLM_apply, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

private lemma prodMatrixCLM_isInvertible_of_det_ne_zero {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hdet : M.det ≠ 0) : (prodMatrixCLM M).IsInvertible := by
  have hm1 : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr hdet)
  have hm2 : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M (isUnit_iff_ne_zero.mpr hdet)
  refine ⟨ContinuousLinearEquiv.ofContinuousLinearMap (prodMatrixCLM M) (prodMatrixCLM M⁻¹)
    (by rw [← prodMatrixCLM_mul, hm1, prodMatrixCLM_one])
    (by rw [← prodMatrixCLM_mul, hm2, prodMatrixCLM_one]), rfl⟩

private lemma det_sub_one_ne_zero_of_abs_trace_lt {M : Matrix (Fin 2) (Fin 2) ℝ}
    (htr : |M.trace| < 1 + M.det) : (M - 1).det ≠ 0 := by
  have htr_b := abs_lt.mp htr
  simp only [Matrix.det_fin_two, Matrix.trace_fin_two, Matrix.sub_apply, Matrix.one_apply_eq,
    Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
    Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0)] at htr_b ⊢
  linarith

private lemma prodMatrixCLM_linearPropagator {A : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    (hA : Continuous A) (t s : ℝ) :
    TauCeti.linearPropagator (fun τ ↦ prodMatrixCLM (A τ)) t s =
      prodMatrixCLM (TauCeti.linearPropagator A t s) := by
  have hM : Continuous (fun τ ↦ prodMatrixCLM (A τ)) :=
    (prodMatrixCLM_CLM.continuous.comp hA).congr fun _ ↦
      congrFun (LinearMap.coe_toContinuousLinearMap' _) _
  let Y : ℝ → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := fun r ↦ prodMatrixCLM (TauCeti.linearPropagator A r s)
  have hY : ∀ r : ℝ, HasDerivAt Y (prodMatrixCLM (A r) * Y r) r := fun r ↦ by
    have hd := TauCeti.hasDerivAt_linearPropagator_left hA r s
    have hd' := prodMatrixCLM_CLM.hasFDerivAt.comp_hasDerivAt r hd
    simp only [Function.comp_def, prodMatrixCLM_CLM, LinearMap.coe_toContinuousLinearMap'] at hd'
    refine hd'.congr_deriv ?_
    change prodMatrixCLM (A r * TauCeti.linearPropagator A r s) = prodMatrixCLM (A r) * Y r
    exact prodMatrixCLM_mul (A r) (TauCeti.linearPropagator A r s)
  have heq := TauCeti.eq_linearPropagator_mul hM hY t s
  have hYs : Y s = 1 := by
    change prodMatrixCLM (TauCeti.linearPropagator A s s) = ContinuousLinearMap.id ℝ (ℝ × ℝ)
    rw [TauCeti.linearPropagator_self hA s, prodMatrixCLM_one]
  simpa only [Y, hYs, mul_one] using heq.symm

private lemma prodMatrixCLM_of_fderiv_eq (g : (ℝ × ℝ) → (ℝ × ℝ)) (x : ℝ × ℝ) :
    fderiv ℝ g x = prodMatrixCLM (Matrix.of fun i j : Fin 2 ↦
      let vec := fderiv ℝ g x (if j = 0 then (1, 0) else (0, 1))
      if i = 0 then vec.1 else vec.2) := by
  refine ContinuousLinearMap.ext fun y ↦ ?_
  have hxy : y = y.1 • (1, (0 : ℝ)) + y.2 • (0, (1 : ℝ)) := by ext <;> simp
  have hy : fderiv ℝ g x y =
      y.1 • fderiv ℝ g x (1, 0) + y.2 • fderiv ℝ g x (0, 1) := by
    conv_lhs => rw [hxy, map_add, map_smul, map_smul]
  rw [hy]
  ext <;> simp [prodMatrixCLM_apply] <;> ring

private lemma continuousOn_fderiv_snd_uncurry {P E F : Type*} [NormedAddCommGroup P]
    [NormedSpace ℝ P] [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {U : Set (P × E)} (hU : IsOpen U) {g : P → E → F}
    (hg : ContDiffOn ℝ 1 (Function.uncurry g) U) :
    ContinuousOn (fun q : P × E ↦ fderiv ℝ (fun z ↦ g q.1 z) q.2) U := by
  have hcont_g : ContinuousOn (fun q : P × E ↦ fderiv ℝ (Function.uncurry g) q) U := by
    have h1 := (hg.continuousOn_iteratedFDerivWithin (m := 1) le_rfl
      hU.uniqueDiffOn).congr fun q hq ↦ (iteratedFDerivWithin_of_isOpen 1 hU hq).symm
    have hfun : (fun q : P × E ↦ fderiv ℝ (Function.uncurry g) q) =
        (continuousMultilinearCurryFin1 ℝ (P × E) F) ∘
          (fun q : P × E ↦ iteratedFDeriv ℝ 1 (Function.uncurry g) q) := by
      funext q; refine ContinuousLinearMap.ext fun v ↦ ?_
      simp [continuousMultilinearCurryFin1_apply]
    rw [hfun]
    exact (continuousMultilinearCurryFin1 ℝ (P × E) F).continuous.comp_continuousOn h1
  let L : ((P × E) →L[ℝ] F) →L[ℝ] (E →L[ℝ] F) :=
    (ContinuousLinearMap.compL ℝ E (P × E) F).flip (ContinuousLinearMap.inr ℝ P E)
  refine (L.continuous.comp_continuousOn hcont_g).congr fun q hq ↦ ?_
  have hd : HasFDerivAt (Function.uncurry g) (fderiv ℝ (Function.uncurry g) q) (q.1, q.2) :=
    ((hg.contDiffAt (hU.mem_nhds hq)).differentiableAt one_ne_zero).hasFDerivAt
  simpa [L, Function.comp_def] using (hd.comp q.2 (hasFDerivAt_prodMk_right q.1 q.2)).fderiv

private lemma continuous_variationalMatrix {α P : Type*} [TopologicalSpace α]
    [TopologicalSpace P] {U : Set (ℝ × P × (ℝ × ℝ))}
    {f : ℝ → P → (ℝ × ℝ) → (ℝ × ℝ)}
    (hcont_dz : ContinuousOn
      (fun q : (ℝ × P) × (ℝ × ℝ) ↦ fderiv ℝ (fun z ↦ f q.1.1 q.1.2 z) q.2)
      {q : (ℝ × P) × (ℝ × ℝ) | (q.1.1, q.1.2, q.2) ∈ U})
    {γ : α → (ℝ × P) × (ℝ × ℝ)} (hγ : Continuous γ)
    (hγU : ∀ a, ((γ a).1.1, (γ a).1.2, (γ a).2) ∈ U) :
    Continuous (fun a : α ↦ Matrix.of fun i j : Fin 2 ↦
      let vec := fderiv ℝ (fun z ↦ f (γ a).1.1 (γ a).1.2 z) (γ a).2
        (if j = 0 then (1, 0) else (0, 1))
      if i = 0 then vec.1 else vec.2) := by
  refine continuous_matrix fun i j ↦ ?_
  have heval :=
    (ContinuousLinearMap.apply ℝ (ℝ × ℝ) (if j = 0 then (1, 0) else (0, 1))).continuous.comp
      (hcont_dz.comp_continuous hγ hγU)
  have hproj : Continuous (fun p : ℝ × ℝ ↦ if i = 0 then p.1 else p.2) := by
    fin_cases i <;> [exact continuous_fst; exact continuous_snd]
  exact hproj.comp heval

/-- **Persistence of orbital asymptotic stability along a Poincaré continuation branch**:
let `P` be a real Banach space, `T > 0`, `U ⊆ ℝ × P × (ℝ × ℝ)` be open, and
`f : ℝ → P → (ℝ × ℝ) → (ℝ × ℝ)` be real-analytic on `U` and `T`-periodic in `t`. Suppose
`xStar : ℝ → ℝ × ℝ` is a `T`-periodic solution at `p₀` with `(t, p₀, xStar t) ∈ U` on
`Set.Icc 0 T` whose period-`T` monodromy matrix `M₀` satisfies `|M₀.det| < 1` and
`|M₀.trace| < 1 + M₀.det`. Then there exist open neighborhoods `V ⊆ P` of `p₀` and
`O ⊆ ℝ × ℝ` of `xStar 0`, a real-analytic initial-value branch `z₀ : P → ℝ × ℝ` on `V` with
`z₀ p₀ = xStar 0`, and `T`-periodic solutions `x p` on `V` satisfying `x p 0 = z₀ p ∈ O` and
`(t, p, x p t) ∈ U` on `Set.Icc 0 T`, which are locally unique in `O` (among `T`-periodic
solutions remaining in `U` on `Set.Icc 0 T`) and locally asymptotically stable on `Set.Ici t₀`
for every `p ∈ V` and every `t₀ : ℝ`. -/
theorem exists_analyticOnNhd_asymptoticallyStable_periodic_branch
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
    {T : ℝ} (hT : 0 < T) {U : Set (ℝ × P × (ℝ × ℝ))} (hU : IsOpen U)
    {f : ℝ → P → (ℝ × ℝ) → (ℝ × ℝ)}
    (hf_an : AnalyticOnNhd ℝ (fun q : ℝ × P × (ℝ × ℝ) ↦ f q.1 q.2.1 q.2.2) U)
    (hf_per : ∀ t p z, f (t + T) p z = f t p z)
    (p₀ : P) {xStar : ℝ → ℝ × ℝ}
    (hxStar_per : IsNonautPeriodicODESol T (fun t ↦ f t p₀) xStar)
    (hxStar_U : ∀ t ∈ Icc (0 : ℝ) T, (t, p₀, xStar t) ∈ U)
    (hdet : |((TauCeti.monodromyOp (fun t ↦ Matrix.of fun i j : Fin 2 ↦
        let vec := fderiv ℝ (fun z ↦ f (projIcc 0 T hT.le t) p₀ z)
          (xStar (projIcc 0 T hT.le t)) (if j = 0 then (1, 0) else (0, 1))
        if i = 0 then vec.1 else vec.2) T 0)).det| < 1)
    (htr : |((TauCeti.monodromyOp (fun t ↦ Matrix.of fun i j : Fin 2 ↦
        let vec := fderiv ℝ (fun z ↦ f (projIcc 0 T hT.le t) p₀ z)
          (xStar (projIcc 0 T hT.le t)) (if j = 0 then (1, 0) else (0, 1))
        if i = 0 then vec.1 else vec.2) T 0)).trace| <
      1 + ((TauCeti.monodromyOp (fun t ↦ Matrix.of fun i j : Fin 2 ↦
        let vec := fderiv ℝ (fun z ↦ f (projIcc 0 T hT.le t) p₀ z)
          (xStar (projIcc 0 T hT.le t)) (if j = 0 then (1, 0) else (0, 1))
        if i = 0 then vec.1 else vec.2) T 0)).det) :
    ∃ V : Set P, IsOpen V ∧ p₀ ∈ V ∧
      ∃ O : Set (ℝ × ℝ), IsOpen O ∧ xStar 0 ∈ O ∧
        ∃ z₀ : P → ℝ × ℝ, AnalyticOnNhd ℝ z₀ V ∧ z₀ p₀ = xStar 0 ∧
          ∃ x : P → ℝ → (ℝ × ℝ),
            (∀ p ∈ V, IsNonautPeriodicODESol T (fun t ↦ f t p) (x p) ∧
              x p 0 = z₀ p ∧ x p 0 ∈ O ∧
              (∀ t ∈ Icc (0 : ℝ) T, (t, p, x p t) ∈ U) ∧
              (∀ t₀ : ℝ, IsNonautAsymptoticallyStableOn (fun t ↦ f t p) (x p) t₀)) ∧
            (∀ p ∈ V, ∀ y : ℝ → (ℝ × ℝ),
              IsNonautPeriodicODESol T (fun t ↦ f t p) y →
              y 0 ∈ O →
              (∀ t ∈ Icc (0 : ℝ) T, (t, p, y t) ∈ U) →
              ∀ t : ℝ, y t = x p t) := by
  classical
  -- Step 1: Picard flow around the reference periodic orbit on `[0, T]`.
  let F : ℝ × P × (ℝ × ℝ) → (ℝ × ℝ) := fun q ↦ f q.1 q.2.1 q.2.2
  let γ₀ : C(Icc (0 : ℝ) T, ℝ × ℝ) :=
    ⟨fun t : Icc (0 : ℝ) T ↦ xStar t, hxStar_per.continuous.comp continuous_subtypeVal⟩
  have hγ₀_int : ∀ t : Icc (0 : ℝ) T,
      γ₀ t = xStar 0 + ∫ s in (0 : ℝ)..(t : ℝ), F (s, p₀, γ₀ (projIcc 0 T hT.le s)) := fun t ↦ by
    have hcont : ContinuousOn (fun s : ℝ ↦ F (s, p₀, xStar s)) (Icc 0 (t : ℝ)) :=
      hf_an.continuousOn.comp
        (continuous_id.prodMk (continuous_const.prodMk hxStar_per.continuous)).continuousOn
        fun s hs ↦ hxStar_U s ⟨hs.1, hs.2.trans t.property.2⟩
    have hcongr : ∫ s in (0 : ℝ)..(t : ℝ), F (s, p₀, γ₀ (projIcc 0 T hT.le s)) =
        ∫ s in (0 : ℝ)..(t : ℝ), F (s, p₀, xStar s) :=
      intervalIntegral.integral_congr fun s hs ↦ by
        dsimp [γ₀]
        rw [projIcc_of_mem hT.le (uIcc_subset_Icc (left_mem_Icc.mpr hT.le) t.property hs)]
    rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ ↦ hxStar_per.2 s) (hcont.intervalIntegrable_of_Icc t.property.1)]
    simp [γ₀]
  obtain ⟨W, hW_open, hbase_W, Φ, hΦ_an, hΦ_eq_γ₀, hΦ_U, hΦ_int, hΦ_deriv, hΦ_uniq,
      hΦ_eval_an, hspatial_var, _⟩ :=
    exists_analyticOnNhd_nonaut_picard_flow hT.le (left_mem_Icc.mpr hT.le) hU hf_an
      p₀ (xStar 0) γ₀ (fun t ↦ hxStar_U t.val t.property) hγ₀_int
  -- Step 2: Period-`T` displacement map `G` and invertibility of `D_z G(p₀, xStar 0) = M₀ - I`.
  let Tpt : Icc (0 : ℝ) T := ⟨T, right_mem_Icc.mpr hT.le⟩
  let G : P × (ℝ × ℝ) → (ℝ × ℝ) := fun q ↦ Φ q Tpt - q.2
  have hG_an : AnalyticOnNhd ℝ G W := (hΦ_eval_an Tpt).sub analyticOnNhd_snd
  have hG_at : AnalyticAt ℝ G (p₀, xStar 0) := hG_an (p₀, xStar 0) hbase_W
  have hG_strict : HasStrictFDerivAt G (fderiv ℝ G (p₀, xStar 0)) (p₀, xStar 0) :=
    hG_at.hasStrictFDerivAt
  have hG_base : G (p₀, xStar 0) = 0 := by
    have hT_eq : xStar T = xStar 0 := by simpa only [zero_add] using hxStar_per.1 0
    simp [G, hΦ_eq_γ₀, γ₀, Tpt, hT_eq]
  let A₀ : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun t ↦
    Matrix.of fun i j : Fin 2 ↦
      let vec := fderiv ℝ (fun z ↦ f (projIcc 0 T hT.le t) p₀ z)
        (xStar (projIcc 0 T hT.le t)) (if j = 0 then (1, 0) else (0, 1))
      if i = 0 then vec.1 else vec.2
  have hcont_dz : ContinuousOn
      (fun q : (ℝ × P) × (ℝ × ℝ) ↦ fderiv ℝ (fun z ↦ f q.1.1 q.1.2 z) q.2)
      {q : (ℝ × P) × (ℝ × ℝ) | (q.1.1, q.1.2, q.2) ∈ U} := by
    let e : ((ℝ × P) × (ℝ × ℝ)) ≃L[ℝ] (ℝ × P × (ℝ × ℝ)) :=
      ContinuousLinearEquiv.prodAssoc ℝ ℝ P (ℝ × ℝ)
    have hU' : IsOpen {q : (ℝ × P) × (ℝ × ℝ) | (q.1.1, q.1.2, q.2) ∈ U} := hU.preimage e.continuous
    have hg : ContDiffOn ℝ 1
        (Function.uncurry fun a : ℝ × P ↦ fun z : ℝ × ℝ ↦ f a.1 a.2 z)
        {q : (ℝ × P) × (ℝ × ℝ) | (q.1.1, q.1.2, q.2) ∈ U} :=
      (hf_an.contDiffOn hU.uniqueDiffOn).comp e.contDiff.contDiffOn fun _ hq ↦ hq
    exact continuousOn_fderiv_snd_uncurry hU' hg
  have hA₀_cont : Continuous A₀ :=
    continuous_variationalMatrix hcont_dz
      (((continuous_subtypeVal.comp (continuous_projIcc (h := hT.le))).prodMk
        continuous_const).prodMk
        (hxStar_per.continuous.comp
          (continuous_subtypeVal.comp (continuous_projIcc (h := hT.le)))))
      fun t ↦ hxStar_U _ (projIcc 0 T hT.le t).property
  have hpartial_G : fderiv ℝ G (p₀, xStar 0) ∘L ContinuousLinearMap.inr ℝ P (ℝ × ℝ) =
      prodMatrixCLM (TauCeti.monodromyOp A₀ T 0 - 1) := by
    have hdiff_Φ : DifferentiableAt ℝ (fun z ↦ Φ (p₀, z) Tpt) (xStar 0) :=
      ((hΦ_eval_an Tpt (p₀, xStar 0) hbase_W).comp
        (analyticAt_const.prod analyticAt_id)).differentiableAt
    have hG_z : HasFDerivAt (fun z ↦ G (p₀, z))
        (fderiv ℝ (fun z ↦ Φ (p₀, z) Tpt) (xStar 0) - ContinuousLinearMap.id ℝ (ℝ × ℝ))
        (xStar 0) :=
      hdiff_Φ.hasFDerivAt.sub (hasFDerivAt_id (xStar 0))
    have hG_comp : HasFDerivAt (fun z ↦ G (p₀, z))
        (fderiv ℝ G (p₀, xStar 0) ∘L ContinuousLinearMap.inr ℝ P (ℝ × ℝ)) (xStar 0) :=
      hG_strict.hasFDerivAt.comp (xStar 0) (hasFDerivAt_prodMk_right p₀ (xStar 0))
    rw [hG_comp.unique hG_z]
    refine ContinuousLinearMap.ext fun v ↦ ?_
    have hsv := hspatial_var Tpt v
    have hM₀_eq : (fun t ↦ fderiv ℝ (fun y ↦ F (projIcc 0 T hT.le t, p₀, y))
        (γ₀ (projIcc 0 T hT.le t))) = fun t ↦ prodMatrixCLM (A₀ t) := by
      funext t
      exact prodMatrixCLM_of_fderiv_eq (fun y ↦ f (projIcc 0 T hT.le t) p₀ y) _
    rw [hM₀_eq, prodMatrixCLM_linearPropagator hA₀_cont] at hsv
    simp only [FunLike.coe_sub, Pi.sub_apply, ContinuousLinearMap.id_apply, prodMatrixCLM_apply,
      Matrix.sub_apply, Matrix.one_apply, Tpt, TauCeti.monodromyOp_def, zero_add] at hsv ⊢
    rw [hsv]; ext <;> simp <;> ring
  have hinv_G : (fderiv ℝ G (p₀, xStar 0) ∘L ContinuousLinearMap.inr ℝ P (ℝ × ℝ)).IsInvertible := by
    rw [hpartial_G]
    exact prodMatrixCLM_isInvertible_of_det_ne_zero (det_sub_one_ne_zero_of_abs_trace_lt htr)
  -- Step 3: Implicit-function branch `z₀`, uniqueness radius `rO`, and continuous monodromy `M(p)`.
  let z₀ : P → (ℝ × ℝ) := fun p ↦ hG_strict.jointImplicitFunctionOfProdDomain hinv_G (p, 0)
  have hz₀_an0 : AnalyticAt ℝ z₀ p₀ := by
    have h1 := hG_strict.analyticAt_jointImplicitFunctionOfProdDomain hinv_G hG_at
    rw [hG_base] at h1
    exact h1.comp (f := fun p : P ↦ (p, (0 : ℝ × ℝ)))
      (g := hG_strict.jointImplicitFunctionOfProdDomain hinv_G)
      (analyticAt_id.prod analyticAt_const)
  have hz₀_base : z₀ p₀ = xStar 0 := by
    dsimp only [z₀]; rw [← hG_base]
    exact hG_strict.jointImplicitFunctionOfProdDomain_apply_self hinv_G
  have hz₀_solve : ∀ᶠ p in 𝓝 p₀, G (p, z₀ p) = 0 := by
    have h1 := hG_strict.eventually_apply_jointImplicitFunctionOfProdDomain hinv_G
    rw [hG_base] at h1
    exact (continuous_id.prodMk continuous_const).continuousAt.tendsto.eventually h1
  have hz₀_mem_W : ∀ᶠ p in 𝓝 p₀, (p, z₀ p) ∈ W :=
    (continuousAt_id.prodMk hz₀_an0.continuousAt).tendsto.eventually
      (hW_open.mem_nhds (by simpa [hz₀_base] using hbase_W))
  obtain ⟨rW, hrW, hballW⟩ := Metric.isOpen_iff.mp hW_open (p₀, xStar 0) hbase_W
  have hiff_G : ∀ᶠ q in 𝓝 ((p₀, xStar 0), (0 : ℝ × ℝ)),
      G q.1 = q.2 ↔ hG_strict.jointImplicitFunctionOfProdDomain hinv_G (q.1.1, q.2) = q.1.2 := by
    simpa only [hG_base] using
      hG_strict.eventually_apply_eq_iff_jointImplicitFunctionOfProdDomain hinv_G
  obtain ⟨rG, hrG, hballG⟩ := Metric.mem_nhds_iff.mp hiff_G
  let rO : ℝ := min rW rG
  have hrO : 0 < rO := lt_min hrW hrG
  let O : Set (ℝ × ℝ) := Metric.ball (xStar 0) rO
  have hO_open : IsOpen O := isOpen_ball
  have hzStar_O : xStar 0 ∈ O := mem_ball_self hrO
  have hz₀_in_O : ∀ᶠ p in 𝓝 p₀, z₀ p ∈ O :=
    hz₀_an0.continuousAt.tendsto.eventually
      (hO_open.mem_nhds (by simpa [hz₀_base] using hzStar_O))
  have hp_rO : ∀ᶠ p in 𝓝 p₀, dist p p₀ < rO := Metric.ball_mem_nhds p₀ hrO
  obtain ⟨W₀, ⟨hp₀_W₀, hW₀_open⟩, hW₀_sub⟩ := (nhds_basis_opens p₀).mem_iff.mp
    (hz₀_an0.eventually_analyticAt.and hz₀_mem_W)
  let A_branch : P → ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun p t ↦
    Matrix.of fun i j : Fin 2 ↦
      let vec := fderiv ℝ (fun z ↦ f (projIcc 0 T hT.le t) p z)
        (Φ (p, z₀ p) (projIcc 0 T hT.le t)) (if j = 0 then (1, 0) else (0, 1))
      if i = 0 then vec.1 else vec.2
  have hA_branch_cont : Continuous (Function.uncurry fun p : W₀ ↦ A_branch p.val) := by
    have hz_cont_W₀ : ContinuousOn z₀ W₀ :=
      fun p hp ↦ (hW₀_sub hp).1.continuousAt.continuousWithinAt
    have hΦ_cont_W₀ : ContinuousOn (fun p : P ↦ Φ (p, z₀ p)) W₀ :=
      hΦ_an.continuousOn.comp (continuousOn_id.prodMk hz_cont_W₀) fun p hp ↦ (hW₀_sub hp).2
    have heval_cont : Continuous (fun q : W₀ × ℝ ↦
        (((projIcc 0 T hT.le q.2 : ℝ), q.1.val), Φ (q.1.val, z₀ q.1.val)
            (projIcc 0 T hT.le q.2))) :=
      ((continuous_subtypeVal.comp (continuous_projIcc (h := hT.le))).comp continuous_snd |>.prodMk
        (continuous_subtypeVal.comp continuous_fst)).prodMk
        (Continuous.eval
          (hΦ_cont_W₀.comp_continuous
              (continuous_subtypeVal.comp continuous_fst) fun q ↦ q.1.property)
          ((continuous_projIcc (h := hT.le)).comp continuous_snd))
    exact continuous_variationalMatrix hcont_dz heval_cont fun q ↦
      hΦ_U (q.1.val, z₀ q.1.val) (hW₀_sub q.1.property).2 (projIcc 0 T hT.le q.2)
  have hmon_cont : ContinuousAt (fun p : P ↦ TauCeti.monodromyOp (A_branch p) T 0) p₀ := by
    have hdys : Continuous (fun p : W₀ ↦ TauCeti.dysonSeriesLeft (A_branch p.val) T) :=
      (TauCeti.continuous_parametric_dysonSeriesLeft hA_branch_cont).comp
        (continuous_id.prodMk continuous_const)
    have hcont_on : ContinuousOn (fun p : P ↦ TauCeti.dysonSeriesLeft (A_branch p) T) W₀ :=
      continuousOn_iff_continuous_domRestrict.mpr hdys
    have heq_fn : (fun p : P ↦ TauCeti.monodromyOp (A_branch p) T 0) =
        fun p : P ↦ TauCeti.dysonSeriesLeft (A_branch p) T := by
      funext p; exact TauCeti.monodromyOp_zero_right _ _
    rw [heq_fn]
    exact (hcont_on p₀ hp₀_W₀).continuousAt (hW₀_open.mem_nhds hp₀_W₀)
  have hA_branch_base : A_branch p₀ = A₀ := by
    ext t i j; simp [A_branch, A₀, hz₀_base, hΦ_eq_γ₀, γ₀]
  -- Step 4: Shrink to `V ⊆ P` where `z₀` is analytic, `z₀ p ∈ O`, and Schur–Cohn persists.
  have hdet_ev : ∀ᶠ p in 𝓝 p₀, |(TauCeti.monodromyOp (A_branch p) T 0).det| < 1 :=
    isOpen_lt (by fun_prop : Continuous fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ |M.det|) continuous_const
      |>.mem_nhds (by simpa [hA_branch_base] using hdet) |> hmon_cont.eventually
  have htr_ev : ∀ᶠ p in 𝓝 p₀,
      |(TauCeti.monodromyOp (A_branch p) T 0).trace| <
        1 + (TauCeti.monodromyOp (A_branch p) T 0).det :=
    isOpen_lt (by fun_prop : Continuous fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ |M.trace|)
      (by fun_prop : Continuous fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ 1 + M.det)
      |>.mem_nhds (by simpa [hA_branch_base] using htr) |> hmon_cont.eventually
  obtain ⟨V, ⟨hp₀_V, hV_open⟩, hV_sub⟩ := (nhds_basis_opens p₀).mem_iff.mp
    (hz₀_an0.eventually_analyticAt.and (hz₀_solve.and (hz₀_mem_W.and
      (hz₀_in_O.and (hp_rO.and (hdet_ev.and htr_ev))))))
  have hz₀_an : AnalyticOnNhd ℝ z₀ V := fun p hp ↦ (hV_sub hp).1
  -- Step 5: Construct global `T`-periodic solutions `x p`, orbital stability, and uniqueness.
  have hx_exists : ∀ p : P, ∃ xp : ℝ → (ℝ × ℝ),
      (p ∈ V → IsNonautPeriodicODESol T (fun t ↦ f t p) xp ∧
        EqOn xp (fun r ↦ Φ (p, z₀ p) (projIcc 0 T hT.le r)) (Icc 0 T) ∧
        (∀ t ∈ Icc (0 : ℝ) T, (t, p, xp t) ∈ U)) := by
    intro p
    by_cases hp : p ∈ V
    · obtain ⟨_, hpG, hpW, _, _, _, _⟩ := hV_sub hp
      have hU_p : ∀ t ∈ Icc (0 : ℝ) T,
          (t, p, Φ (p, z₀ p) (projIcc 0 T hT.le t)) ∈ U := fun t ht ↦ by
        rw [projIcc_of_mem hT.le ht]; exact hΦ_U (p, z₀ p) hpW ⟨t, ht⟩
      have hsol_p : IsNonautODESolOn (fun t ↦ f t p)
          (fun r ↦ Φ (p, z₀ p) (projIcc 0 T hT.le r)) (Icc 0 T) := fun t ht ↦ by
        have hd := hΦ_deriv (p, z₀ p) hpW ⟨t, ht⟩
        simpa [F, projIcc_of_mem hT.le ht] using hd
      have heq_end : Φ (p, z₀ p) (projIcc 0 T hT.le (0 + T)) =
          Φ (p, z₀ p) (projIcc 0 T hT.le 0) := by
        have h0 : Φ (p, z₀ p) (projIcc 0 T hT.le 0) = z₀ p := by
          rw [projIcc_of_mem hT.le (left_mem_Icc.mpr hT.le)]
          simpa using hΦ_int (p, z₀ p) hpW ⟨0, left_mem_Icc.mpr hT.le⟩
        have hT' : Φ (p, z₀ p) (projIcc 0 T hT.le (0 + T)) = Φ (p, z₀ p) Tpt := by
          rw [zero_add, projIcc_of_mem hT.le (right_mem_Icc.mpr hT.le)]
        rw [h0, hT']; exact sub_eq_zero.mp hpG
      obtain ⟨yp, hyp_per, hyp_eq, _⟩ := exists_isNonautPeriodicODESol_of_eq_endpoint
        (t₀ := 0) (K := univ) hT (fun t y ↦ hf_per t p y) (fun _ _ ↦ mem_univ _)
        (by simpa only [zero_add] using hsol_p) (by simpa only [zero_add] using heq_end)
      refine ⟨yp, fun _ ↦ ⟨hyp_per, by simpa only [zero_add] using hyp_eq, fun t ht ↦ ?_⟩⟩
      rw [hyp_eq (by simpa only [zero_add] using ht)]; exact hU_p t ht
    · exact ⟨fun _ ↦ xStar 0, fun hp' ↦ absurd hp' hp⟩
  choose x hx_spec using hx_exists
  refine ⟨V, hV_open, hp₀_V, O, hO_open, hzStar_O, z₀, hz₀_an, hz₀_base, x, ?_, ?_⟩
  · intro p hp
    obtain ⟨_, _, hpW, hpO, _, hdet_p, htr_p⟩ := hV_sub hp
    obtain ⟨hx_per, hx_eq, hx_U⟩ := hx_spec p hp
    have hx0 : x p 0 = z₀ p := by
      rw [hx_eq (left_mem_Icc.mpr hT.le)]; dsimp only
      rw [projIcc_of_mem hT.le (left_mem_Icc.mpr hT.le)]
      simpa using hΦ_int (p, z₀ p) hpW ⟨0, left_mem_Icc.mpr hT.le⟩
    have hUp_open : IsOpen {q : ℝ × (ℝ × ℝ) | (q.1, p, q.2) ∈ U} :=
      hU.preimage (continuous_fst.prodMk (continuous_const.prodMk continuous_snd))
    have hfp_c1 : ContDiffOn ℝ 1 (Function.uncurry fun t ↦ f t p)
        {q : ℝ × (ℝ × ℝ) | (q.1, p, q.2) ∈ U} :=
      (hf_an.contDiffOn hU.uniqueDiffOn).comp
        (contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd)).contDiffOn fun _ hq ↦ hq
    have hAp_eq : (fun t ↦ Matrix.of fun i j : Fin 2 ↦
        let vec := fderiv ℝ (fun z ↦ f (projIcc 0 T hT.le t) p z)
          (x p (projIcc 0 T hT.le t)) (if j = 0 then (1, 0) else (0, 1))
        if i = 0 then vec.1 else vec.2) = A_branch p := by
      ext t i j
      have hxp_t : x p (projIcc 0 T hT.le t) = Φ (p, z₀ p) (projIcc 0 T hT.le t) := by
        simpa using hx_eq (projIcc 0 T hT.le t).property
      simp [A_branch, hxp_t]
    have hstab_p : ∀ t₀ : ℝ, IsNonautAsymptoticallyStableOn (fun t ↦ f t p) (x p) t₀ :=
      fun t₀ ↦ isNonautAsymptoticallyStableOn_of_monodromy_schurCohn hT hUp_open hfp_c1
        (fun t z ↦ hf_per t p z) hx_per hx_U (hAp_eq ▸ hdet_p) (hAp_eq ▸ htr_p) t₀
    exact ⟨hx_per, hx0, hx0 ▸ hpO, hx_U, hstab_p⟩
  · intro p hp y hy_per hy0 hy_U t
    obtain ⟨_, _, _, _, hprO, _, _⟩ := hV_sub hp
    have hpW : (p, y 0) ∈ W :=
      hballW (lt_of_lt_of_le (max_lt hprO hy0) (min_le_left _ _))
    have hy_eq_Φ : EqOn y (fun r ↦ Φ (p, y 0) (projIcc 0 T hT.le r)) (Icc 0 T) :=
      hΦ_uniq (p, y 0) hpW y hy_per.continuous.continuousOn rfl hy_U fun s _ ↦ hy_per.2 s
    have hG_y : G (p, y 0) = 0 := by
      dsimp only [G]
      have hT_eq : Φ (p, y 0) Tpt = y T := by
        have h1 := (hy_eq_Φ (right_mem_Icc.mpr hT.le)).symm
        simpa [Tpt, projIcc_of_mem hT.le (right_mem_Icc.mpr hT.le)] using h1
      rw [hT_eq, show y T = y (0 + T) by rw [zero_add], hy_per.1 0, sub_self]
    have hy0_eq_z₀ : y 0 = z₀ p := by
      have hmem : ((p, y 0), (0 : ℝ × ℝ)) ∈ Metric.ball ((p₀, xStar 0), (0 : ℝ × ℝ)) rG := by
        simpa [Prod.dist_eq, dist_self] using lt_of_lt_of_le (max_lt hprO hy0) (min_le_right _ _)
      exact ((hballG hmem).mp hG_y).symm
    obtain ⟨hx_per, hx_eq, _⟩ := hx_spec p hp
    have h_eq_Icc : EqOn y (x p) (Icc 0 T) := fun s hs ↦ by rw [hy_eq_Φ hs, hx_eq hs, hy0_eq_z₀]
    obtain ⟨k, r, hr_mem, ht_eq⟩ := exists_int_mul_add_mem_Icc hT t
    have hy_shift : y t = y r := by
      have h1 := Function.Periodic.int_mul hy_per.1 k r; rwa [add_comm, ← ht_eq] at h1
    have hx_shift : x p t = x p r := by
      have h1 := Function.Periodic.int_mul hx_per.1 k r; rwa [add_comm, ← ht_eq] at h1
    rw [hy_shift, hx_shift]
    exact h_eq_Icc hr_mem

end PoincareBranchStability

end PaperLib.ODE
