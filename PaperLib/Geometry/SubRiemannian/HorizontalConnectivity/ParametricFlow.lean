module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import PaperLib.Geometry.SubRiemannian.HorizontalConnectivity.PiecewiseCurves

import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.ODE.SmoothParameter

/-!
# Smooth Parametric Horizontal Flows

Smooth parameter dependence for autonomous horizontal flows vanishing at zero control:
given a `C^(n+1)` map `g : C → E` near `c₀` with `g c₀ ∈ U` and `C^(n+1)` vector fields
`X : Fin m → E → E` on an open set `U ⊆ E`, `ODE.exists_contDiffOn_paramFlow_of_vectorFields`
constructs a `C^(n+1)` map `Ψ : C × (Fin m → ℝ) → E` near `(c₀, 0)` with `Ψ (c, 0) = g c`,
horizontal integral curves joining `g c` to `Ψ (c, μ)` in `U`, and the exact Fréchet derivative
at `(c₀, 0)`.

## Main declarations

- `ODE.exists_contDiffOn_paramFlow_of_vectorFields`.

## References

* Der-Chen Chang, Ophir Frieder, Chi-Feng Hung, Hao-Ren Yao, *The Analysis from Nonlinear
  Distance Metric to Kernel-based Drug Prescription Prediction System*, arXiv:2102.02446 (2021)
  (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set TopologicalSpace Topology
open scoped ContDiff

namespace ODE

universe u₁ u₂

private noncomputable def uliftLIE (X : Type u₁) [NormedAddCommGroup X] [NormedSpace ℝ X] :
    X ≃ₗᵢ[ℝ] ULift.{u₂} X where
  toFun := ULift.up
  invFun := ULift.down
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' _ := rfl

private theorem exists_contDiffOn_picard_solution_hetero
    {E : Type u₁} {F : Type u₂}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {n : ℕ∞} (f : E × F → F) (p₀ : E) (x₀ : F) (s : Set (E × F))
    (hs : IsOpen s) (hbase : (p₀, x₀) ∈ s) (hf : ContDiffOn ℝ (n + 1) f s)
    (hzero : ∀ᶠ y in 𝓝 x₀, f (p₀, y) = 0) :
    ∃ (γ : E → C(Icc (0 : ℝ) 1, F)) (U : Set E),
      IsOpen U ∧ p₀ ∈ U ∧ ContDiffOn ℝ (n + 1) γ U ∧
      γ p₀ = ContinuousMap.const _ x₀ ∧
      ∀ p ∈ U,
        (∀ t : Icc (0 : ℝ) 1, (p, γ p t) ∈ s) ∧
        (∀ t : Icc (0 : ℝ) 1, γ p t = x₀ + ∫ r in (0 : ℝ)..t,
          f (p, γ p (projIcc 0 1 zero_le_one r))) ∧
        (∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt
          (fun r ↦ γ p (projIcc 0 1 zero_le_one r))
          (f (p, γ p (projIcc 0 1 zero_le_one t))) t) ∧
        ∀ t ∈ Ico (0 : ℝ) 1, HasDerivWithinAt
          (fun r ↦ γ p (projIcc 0 1 zero_le_one r))
          (f (p, γ p (projIcc 0 1 zero_le_one t))) (Ici t) t := by
  let eE := (uliftLIE.{u₁, u₂} E).toContinuousLinearEquiv
  let eF := (uliftLIE.{u₂, u₁} F).toContinuousLinearEquiv
  let f' : ULift.{u₂} E × ULift.{u₁} F → ULift.{u₁} F :=
    fun z ↦ eF (f (eE.symm z.1, eF.symm z.2))
  let s' : Set (ULift.{u₂} E × ULift.{u₁} F) :=
    (fun z ↦ (eE.symm z.1, eF.symm z.2)) ⁻¹' s
  have hs' : IsOpen s' := hs.preimage (eE.symm.continuous.prodMap eF.symm.continuous)
  have hbase' : (eE p₀, eF x₀) ∈ s' := by simpa [s'] using hbase
  have hf' : ContDiffOn ℝ (n + 1) f' s' :=
    eF.contDiff.comp_contDiffOn
      (hf.comp (eE.symm.contDiff.prodMap eF.symm.contDiff).contDiffOn fun _ hz ↦ hz)
  have hzero' : ∀ᶠ y' in 𝓝 (eF x₀), f' (eE p₀, y') = 0 := by
    have htend : Tendsto (eF.symm : ULift.{u₁} F → F) (𝓝 (eF x₀)) (𝓝 x₀) := by
      simpa using eF.symm.continuous.tendsto (eF x₀)
    exact (htend.eventually hzero).mono fun y' hy' ↦ by simp [f', hy']
  obtain ⟨γ', U', hU', hp₀U', hγ', hγ₀', hprop'⟩ :=
    ODE.exists_contDiffOn_picard_solution (n := n) f' (eE p₀) (eF x₀) hs' hbase' hf' hzero'
  let postCLM : C(Icc (0 : ℝ) 1, ULift.{u₁} F) →L[ℝ] C(Icc (0 : ℝ) 1, F) :=
    eF.symm.toContinuousLinearMap.compLeftContinuous ℝ (Icc (0 : ℝ) 1)
  let γ : E → C(Icc (0 : ℝ) 1, F) := fun p ↦ postCLM (γ' (eE p))
  let U : Set E := eE ⁻¹' U'
  refine ⟨γ, U, hU'.preimage eE.continuous, hp₀U',
    postCLM.contDiff.comp_contDiffOn (hγ'.comp eE.contDiff.contDiffOn fun _ hp ↦ hp),
    ?_, fun p hp ↦ ?_⟩
  · ext t
    simp [γ, postCLM, hγ₀']
  · obtain ⟨hpath, hpic, hinterior, hright⟩ := hprop' (eE p) hp
    refine ⟨fun t ↦ ?_, fun t ↦ ?_, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
    · simpa [s', γ, postCLM] using hpath t
    · have hpt := hpic t
      have hcomm : eF.symm (∫ r in (0 : ℝ)..(t : ℝ),
          f' (eE p, γ' (eE p) (projIcc 0 1 zero_le_one r))) =
          ∫ r in (0 : ℝ)..(t : ℝ),
            eF.symm (f' (eE p, γ' (eE p) (projIcc 0 1 zero_le_one r))) :=
        ((uliftLIE.{u₂, u₁} F).symm.toLinearIsometry.intervalIntegral_comp_comm
          (f := fun r ↦ f' (eE p, γ' (eE p) (projIcc 0 1 zero_le_one r)))).symm
      have heval : γ p t = eF.symm (γ' (eE p) t) := rfl
      rw [heval, hpt, map_add, eF.symm_apply_apply, hcomm]
      rfl
    · exact (eF.symm.hasFDerivAt.comp_hasDerivAt t (hinterior t ht)).congr_deriv
        (by simp [f', γ, postCLM])
    · exact (eF.symm.hasFDerivAt.comp_hasDerivWithinAt t (hright t ht)).congr_deriv
        (by simp [f', γ, postCLM])

/-- Smooth parameter dependence for autonomous horizontal flows vanishing at zero control. Given
a `C^(n+1)` map `g : C → E` near `c₀` with `g c₀ ∈ U` and `C^(n+1)` vector fields
`X : Fin m → E → E` on an open set `U ⊆ E`, there exists a `C^(n+1)` map
`Ψ : C × (Fin m → ℝ) → E` near `(c₀, 0)` with `Ψ (c, 0) = g c`, horizontal integral curves
joining `g c` to `Ψ (c, μ)` in `U`, and Fréchet derivative at `(c₀, 0)` sending
`(w, μ) ↦ fderiv ℝ g c₀ w + ∑ j, μ j • X j (g c₀)`. -/
theorem exists_contDiffOn_paramFlow_of_vectorFields
    {C E : Type*} [NormedAddCommGroup C] [NormedSpace ℝ C] [CompleteSpace C]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {n : ℕ∞} {m : ℕ} {U : Set E} (hU : IsOpen U)
    {V : Set C} (hV : IsOpen V) {c₀ : C} (hc₀ : c₀ ∈ V)
    {g : C → E} (hg : ContDiffOn ℝ (n + 1) g V) (hgU : g c₀ ∈ U)
    {X : Fin m → E → E} (hX : ∀ j, ContDiffOn ℝ (n + 1) (X j) U) :
    ∃ (Ψ : C × (Fin m → ℝ) → E) (η : C → (Fin m → ℝ) → ℝ → E)
        (B_C : Set C) (B_Λ : Set (Fin m → ℝ)),
      IsOpen B_C ∧ c₀ ∈ B_C ∧ B_C ⊆ V ∧
      IsOpen B_Λ ∧ (0 : Fin m → ℝ) ∈ B_Λ ∧
      ContDiffOn ℝ (n + 1) Ψ (B_C ×ˢ B_Λ) ∧
      MapsTo Ψ (B_C ×ˢ B_Λ) U ∧
      (∀ c ∈ B_C, Ψ (c, 0) = g c) ∧
      (∀ c ∈ B_C, ∀ μ ∈ B_Λ,
        η c μ 0 = g c ∧ η c μ 1 = Ψ (c, μ) ∧
        (∀ t ∈ Icc (0 : ℝ) 1, η c μ t ∈ U) ∧
        (∀ t ∈ Icc (0 : ℝ) 1,
          HasDerivWithinAt (η c μ) (∑ j : Fin m, μ j • X j (η c μ t)) (Icc 0 1) t) ∧
        Manifold.HorizontalCurveStepIn U
          (fun x ↦ Submodule.span ℝ (Set.range (X · x))) (g c) (Ψ (c, μ))) ∧
      HasFDerivAt Ψ
        ((fderiv ℝ g c₀).comp (ContinuousLinearMap.fst ℝ C (Fin m → ℝ)) +
          ∑ j : Fin m,
            ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) j).comp
              (ContinuousLinearMap.snd ℝ C (Fin m → ℝ))).smulRight (X j (g c₀)))
        (c₀, 0) := by
  let P := C × (Fin m → ℝ)
  let F : P × E → E := fun z ↦ ∑ j : Fin m, z.1.2 j • X j (g z.1.1 + z.2)
  let A : Set (P × E) := {z : P × E | z.1.1 ∈ V}
  have hA : IsOpen A := hV.preimage (continuous_fst.comp continuous_fst)
  have hsum_cont : ContinuousOn (fun z : P × E ↦ g z.1.1 + z.2) A :=
    (hg.continuousOn.comp (continuous_fst.comp continuous_fst).continuousOn
      fun _ hz ↦ hz).add continuous_snd.continuousOn
  let s : Set (P × E) := A ∩ (fun z : P × E ↦ g z.1.1 + z.2) ⁻¹' U
  have hs : IsOpen s := hsum_cont.isOpen_inter_preimage hA hU
  have hbase : ((c₀, (0 : Fin m → ℝ)), (0 : E)) ∈ s := ⟨hc₀, by simpa using hgU⟩
  have hF : ContDiffOn ℝ (n + 1) F s := by
    refine ContDiffOn.sum fun j _ ↦ ?_
    have hμ : ContDiffOn ℝ (n + 1) (fun z : P × E ↦ z.1.2 j) s :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) j).contDiff.comp
        (contDiff_snd.comp contDiff_fst)).contDiffOn
    have harg : ContDiffOn ℝ (n + 1) (fun z : P × E ↦ g z.1.1 + z.2) s :=
      (hg.comp (contDiff_fst.comp contDiff_fst).contDiffOn fun z (hz : z ∈ s) ↦ hz.1).add
        contDiffOn_snd
    exact hμ.smul ((hX j).comp harg fun z (hz : z ∈ s) ↦ hz.2)
  have hzero : ∀ᶠ y in 𝓝 (0 : E), F ((c₀, (0 : Fin m → ℝ)), y) = 0 :=
    Eventually.of_forall fun y ↦ by simp [F]
  obtain ⟨γ, W, hW, hp₀W, hγW, hγ₀, hprop⟩ :=
    exists_contDiffOn_picard_solution_hetero (n := n) F (c₀, (0 : Fin m → ℝ)) (0 : E)
      s hs hbase hF hzero
  have hW_nhds : W ∈ 𝓝 (c₀, (0 : Fin m → ℝ)) := hW.mem_nhds hp₀W
  rw [nhds_prod_eq] at hW_nhds
  obtain ⟨B_C, hBC_mem, B_Λ, hBΛ_mem, hsubW⟩ := Filter.mem_prod_iff.mp hW_nhds
  obtain ⟨B_C', hBC'sub, hBC', hc₀B⟩ := mem_nhds_iff.mp (Filter.inter_mem hBC_mem (hV.mem_nhds hc₀))
  obtain ⟨B_Λ', hBΛ'sub, hBΛ', h0B⟩ := mem_nhds_iff.mp hBΛ_mem
  have hprod_sub : B_C' ×ˢ B_Λ' ⊆ W :=
    (Set.prod_mono (hBC'sub.trans inter_subset_left) hBΛ'sub).trans hsubW
  have hBC'V : B_C' ⊆ V := hBC'sub.trans inter_subset_right
  let Ψ : C × (Fin m → ℝ) → E := fun p ↦ g p.1 + γ p ⟨1, right_mem_Icc.2 zero_le_one⟩
  let η : C → (Fin m → ℝ) → ℝ → E := fun c μ t ↦ g c + γ (c, μ) (projIcc 0 1 zero_le_one t)
  have heval_smooth : ContDiffOn ℝ (n + 1)
      (fun p : P ↦ γ p ⟨1, right_mem_Icc.2 zero_le_one⟩) (B_C' ×ˢ B_Λ') := by
    let ev : C(Icc (0 : ℝ) 1, E) →L[ℝ] E :=
      ContinuousMap.evalCLM ℝ ⟨1, right_mem_Icc.2 zero_le_one⟩
    exact ev.contDiff.comp_contDiffOn (hγW.mono hprod_sub)
  have hΨ_smooth : ContDiffOn ℝ (n + 1) Ψ (B_C' ×ˢ B_Λ') :=
    (hg.comp contDiffOn_fst fun p (hp : p ∈ B_C' ×ˢ B_Λ') ↦ hBC'V hp.1).add heval_smooth
  have hΨ0 : ∀ c ∈ B_C', Ψ (c, 0) = g c := fun c hc ↦ by
    have hpic := (hprop (c, 0) (hprod_sub ⟨hc, h0B⟩)).2.1 ⟨1, right_mem_Icc.2 zero_le_one⟩
    have hint : (∫ r in (0 : ℝ)..(1 : ℝ),
        F ((c, 0), γ (c, 0) (projIcc 0 1 zero_le_one r))) = 0 := by
      simp [F]
    simp only [Ψ, hpic, hint, add_zero]
  refine ⟨Ψ, η, B_C', B_Λ', hBC', hc₀B, hBC'V, hBΛ', h0B, hΨ_smooth, ?_, hΨ0, ?_, ?_⟩
  · intro p hp
    exact (hprop p (hprod_sub hp)).1 ⟨1, right_mem_Icc.2 zero_le_one⟩ |>.2
  · intro c hc μ hμ
    obtain ⟨hpath, hpicard, -, -⟩ := hprop (c, μ) (hprod_sub ⟨hc, hμ⟩)
    have hη_mem : ∀ t : ℝ, η c μ t ∈ U := fun t ↦
      (hpath (projIcc 0 1 zero_le_one t)).2
    have hη0 : η c μ 0 = g c := by
      have h0p := hpicard ⟨0, left_mem_Icc.2 zero_le_one⟩
      simp only [intervalIntegral.integral_same, add_zero] at h0p
      dsimp only [η]
      rw [projIcc_left]
      exact (congrArg (g c + ·) h0p).trans (add_zero (g c))
    have hη1 : η c μ 1 = Ψ (c, μ) := by simp [η, Ψ, projIcc_right]
    let v : ℝ → E := fun r ↦ ∑ j : Fin m, μ j • X j (η c μ r)
    have hv_cont : Continuous v := by
      refine continuous_finsetSum Finset.univ fun j _ ↦ continuous_const.smul ?_
      exact (hX j).continuousOn.comp_continuous
        (continuous_const.add ((γ (c, μ)).continuous.comp continuous_projIcc)) hη_mem
    let J : ℝ → E := fun t ↦ g c + ∫ r in (0 : ℝ)..t, v r
    have hJ_deriv : ∀ t : ℝ, HasDerivAt J (v t) t := fun t ↦
      (hv_cont.integral_hasStrictDerivAt 0 t).hasDerivAt.const_add (g c)
    have heq_Icc : EqOn (η c μ) J (Icc 0 1) := fun t ht ↦ by
      have hpt := hpicard ⟨t, ht⟩
      simp only [η, J, projIcc_of_mem zero_le_one ht, zero_add] at hpt ⊢
      exact congrArg (g c + ·) hpt
    have hderivWithin : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (η c μ) (v t) (Icc 0 1) t :=
      fun t ht ↦ (hJ_deriv t).hasDerivWithinAt.congr_of_eventuallyEq
        heq_Icc.eventuallyEq_nhdsWithin (heq_Icc ht)
    refine ⟨hη0, hη1, fun t _ ↦ hη_mem t, hderivWithin, ?_⟩
    let τ : ℝ → ℝ := fun t ↦ Real.smoothTransition (3 * t - 1)
    have hτ : ContDiff ℝ 1 τ := Real.smoothTransition.contDiff.comp (by fun_prop)
    have hτ_mem : ∀ t : ℝ, τ t ∈ Icc (0 : ℝ) 1 := fun t ↦
      ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
    have hderivJ : deriv J = v := funext fun t ↦ (hJ_deriv t).deriv
    have hJ_c1 : ContDiff ℝ 1 J := contDiff_one_iff_deriv.mpr
      ⟨fun t ↦ (hJ_deriv t).differentiableAt, hderivJ ▸ hv_cont⟩
    rw [Manifold.horizontalCurveStepIn_iff]
    refine ⟨J ∘ τ, hJ_c1.comp hτ, ?_, ?_, fun t _ ↦ ?_, fun t _ ↦ ?_⟩
    · have hτ0 : τ 0 = 0 := Real.smoothTransition.zero_of_nonpos (by norm_num)
      simp [J, hτ0]
    · have hτ1 : τ 1 = 1 := Real.smoothTransition.one_of_one_le (by norm_num)
      rw [Function.comp_apply, hτ1]
      exact (heq_Icc (right_mem_Icc.2 zero_le_one)).symm.trans hη1
    · rw [Function.comp_apply, ← heq_Icc (hτ_mem t)]
      exact hη_mem (τ t)
    · have hd : deriv (J ∘ τ) t = deriv τ t • deriv J (τ t) :=
        ((hJ_deriv (τ t)).scomp t (hτ.differentiable one_ne_zero t).hasDerivAt).deriv.trans
          (by rw [hderivJ])
      rw [Function.comp_apply, hd, hderivJ, ← heq_Icc (hτ_mem t)]
      refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun j _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩))
  · have hΨ_diff : DifferentiableAt ℝ Ψ (c₀, 0) :=
      (hΨ_smooth.differentiableOn (by simp)).differentiableAt
        ((hBC'.prod hBΛ').mem_nhds ⟨hc₀B, h0B⟩)
    set L := fderiv ℝ Ψ (c₀, 0)
    have hL : HasFDerivAt Ψ L (c₀, 0) := hΨ_diff.hasFDerivAt
    have hfst_L : L.comp (ContinuousLinearMap.inl ℝ C (Fin m → ℝ)) = fderiv ℝ g c₀ := by
      have h1 := hL.comp c₀ (hasFDerivAt_prodMk_left (𝕜 := ℝ) c₀ (0 : Fin m → ℝ))
      have hg_diff : DifferentiableAt ℝ g c₀ :=
        (hg.differentiableOn (by simp)).differentiableAt (hV.mem_nhds hc₀)
      have h2 : HasFDerivAt (fun c ↦ Ψ (c, 0)) (fderiv ℝ g c₀) c₀ :=
        hg_diff.hasFDerivAt.congr_of_eventuallyEq
          (eventually_of_mem (hBC'.mem_nhds hc₀B) hΨ0)
      exact h1.unique h2
    have hsnd_L : ∀ μ : Fin m → ℝ, L (0, μ) = ∑ j : Fin m, μ j • X j (g c₀) := by
      intro μ
      have hline0 : HasDerivAt (fun ε : ℝ ↦ (c₀, ε • μ)) (0, (1 : ℝ) • μ) 0 :=
        (hasDerivAt_const (0 : ℝ) c₀).prodMk ((hasDerivAt_id (0 : ℝ)).smul_const μ)
      have hline : HasDerivAt (fun ε : ℝ ↦ (c₀, ε • μ)) (0, μ) 0 := by
        rw [one_smul] at hline0
        exact hline0
      have hL0 : HasFDerivAt Ψ L ((fun ε : ℝ ↦ (c₀, ε • μ)) 0) := by
        simpa using hL
      have h1 : HasDerivAt (fun ε : ℝ ↦ Ψ (c₀, ε • μ)) (L (0, μ)) 0 :=
        HasFDerivAt.comp_hasDerivAt (f := fun ε : ℝ ↦ (c₀, ε • μ)) 0 hL0 hline
      let I : ℝ → E := fun ε ↦
        ∫ r in (0 : ℝ)..(1 : ℝ),
          ∑ j : Fin m, μ j • X j (g c₀ + γ (c₀, ε • μ) (projIcc 0 1 zero_le_one r))
      have hcont_ray : Continuous (fun ε : ℝ ↦ (c₀, ε • μ)) :=
        continuous_const.prodMk (continuous_id.smul continuous_const)
      have h0_prod : (c₀, (0 : ℝ) • μ) ∈ B_C' ×ˢ B_Λ' := ⟨hc₀B, by simpa using h0B⟩
      obtain ⟨δ, hδ, hδ_ball⟩ := Metric.mem_nhds_iff.mp
        (hcont_ray.continuousAt.preimage_mem_nhds ((hBC'.prod hBΛ').mem_nhds h0_prod))
      have hI_cont : ContinuousAt I 0 := by
        let G : ℝ → ℝ → E := fun ε r ↦
          ∑ j : Fin m, μ j • X j (g c₀ + γ (c₀, ε • μ) (projIcc 0 1 zero_le_one r))
        have hG_mem : ∀ ε ∈ Metric.closedBall (0 : ℝ) (δ / 2), ∀ r : ℝ,
            g c₀ + γ (c₀, ε • μ) (projIcc 0 1 zero_le_one r) ∈ U := fun ε hε r ↦
          (hprop (c₀, ε • μ) (hprod_sub (hδ_ball (Metric.closedBall_subset_ball
            (half_lt_self hδ) hε)))).1 (projIcc 0 1 zero_le_one r) |>.2
        have hG_contOn : ContinuousOn (fun q : ℝ × ℝ ↦ G q.1 q.2)
            (Metric.closedBall (0 : ℝ) (δ / 2) ×ˢ Icc (0 : ℝ) 1) := by
          refine continuousOn_finsetSum Finset.univ fun j _ ↦ continuousOn_const.smul ?_
          refine (hX j).continuousOn.comp ?_ fun q hq ↦ hG_mem q.1 hq.1 q.2
          have hγ_cont : ContinuousOn (fun q : ℝ × ℝ ↦ γ (c₀, q.1 • μ))
              (Metric.closedBall (0 : ℝ) (δ / 2) ×ˢ Icc (0 : ℝ) 1) :=
            (hγW.continuousOn.mono hprod_sub).comp
              (hcont_ray.comp continuous_fst).continuousOn
              fun q hq ↦ hδ_ball (Metric.closedBall_subset_ball (half_lt_self hδ) hq.1)
          have heval_cont : ContinuousOn
              (fun q : ℝ × ℝ ↦ γ (c₀, q.1 • μ) (projIcc 0 1 zero_le_one q.2))
              (Metric.closedBall (0 : ℝ) (δ / 2) ×ˢ Icc (0 : ℝ) 1) :=
            (continuous_eval : Continuous
              (fun p : C(Icc (0 : ℝ) 1, E) × Icc (0 : ℝ) 1 ↦ p.1 p.2)).comp_continuousOn
              (hγ_cont.prodMk
                ((continuous_projIcc (a := (0 : ℝ)) (b := 1) (h := zero_le_one)).comp
                  continuous_snd).continuousOn)
          exact continuousOn_const.add heval_cont
        obtain ⟨M, hM⟩ := ((isCompact_closedBall (0 : ℝ) (δ / 2)).prod isCompact_Icc)
          |>.exists_bound_of_continuousOn hG_contOn
        refine intervalIntegral.continuousAt_of_dominated_interval (bound := fun _ ↦ M) ?_ ?_
          intervalIntegrable_const ?_
        · filter_upwards [Metric.closedBall_mem_nhds 0 (half_pos hδ)] with ε hε
          have hGε : Continuous (G ε) := by
            refine continuous_finsetSum Finset.univ fun j _ ↦ continuous_const.smul ?_
            exact (hX j).continuousOn.comp_continuous
              (continuous_const.add ((γ (c₀, ε • μ)).continuous.comp continuous_projIcc))
              (hG_mem ε hε)
          exact hGε.aestronglyMeasurable
        · filter_upwards [Metric.closedBall_mem_nhds 0 (half_pos hδ)] with ε hε
          exact Eventually.of_forall fun r hr ↦
            hM (ε, r) ⟨hε, Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ Set.uIoc_subset_uIcc hr⟩
        · refine Eventually.of_forall fun r _ ↦ ?_
          have h_each : ∀ j ∈ Finset.univ, ContinuousAt
              (fun ε : ℝ ↦ μ j • X j (g c₀ + γ (c₀, ε • μ) (projIcc 0 1 zero_le_one r))) 0 := by
            intro j _
            refine continuousAt_const.smul ?_
            have hmem0 : g c₀ + γ (c₀, (0 : ℝ) • μ) (projIcc 0 1 zero_le_one r) ∈ U :=
              hG_mem 0 (Metric.mem_closedBall_self (half_pos hδ).le) r
            have hXj_at : ContinuousAt (X j)
                (g c₀ + γ (c₀, (0 : ℝ) • μ) (projIcc 0 1 zero_le_one r)) :=
              (hX j).continuousOn.continuousAt (hU.mem_nhds hmem0)
            have hγ_at : ContinuousAt γ (c₀, (0 : ℝ) • μ) := by
              simpa using hγW.continuousOn.continuousAt (hW.mem_nhds hp₀W)
            have hγ0_at : ContinuousAt (fun ε : ℝ ↦ γ (c₀, ε • μ)) 0 :=
              ContinuousAt.comp (g := γ) (f := fun ε : ℝ ↦ (c₀, ε • μ))
                hγ_at hcont_ray.continuousAt
            let ev : C(Icc (0 : ℝ) 1, E) →L[ℝ] E :=
              ContinuousMap.evalCLM ℝ (projIcc 0 1 zero_le_one r)
            exact ContinuousAt.comp (g := X j)
              (f := fun ε : ℝ ↦ g c₀ + γ (c₀, ε • μ) (projIcc 0 1 zero_le_one r))
              hXj_at ((continuousAt_const (x := (0 : ℝ)) (y := g c₀)).add
                (ev.continuous.continuousAt.comp hγ0_at))
          suffices ∀ s : Finset (Fin m), ContinuousAt (fun ε : ℝ ↦
              ∑ j ∈ s, μ j • X j (g c₀ + γ (c₀, ε • μ) (projIcc 0 1 zero_le_one r))) 0 from
            this Finset.univ
          intro s
          induction s using Finset.induction with
          | empty => simp [continuousAt_const]
          | insert j s hj ih =>
            simp only [Finset.sum_insert hj]
            exact (h_each j (Finset.mem_univ j)).add ih
      have h2 : HasDerivAt (fun ε : ℝ ↦ g c₀ + ε • I ε) (I 0) 0 := by
        rw [hasDerivAt_iff_tendsto_slope]
        have hslope : slope (fun ε : ℝ ↦ g c₀ + ε • I ε) 0 =ᶠ[𝓝[≠] (0 : ℝ)] I := by
          filter_upwards [self_mem_nhdsWithin] with ε (hε : ε ≠ 0)
          simp [slope, vsub_eq_sub, smul_smul, inv_mul_cancel₀ hε]
        exact (hI_cont.tendsto.mono_left nhdsWithin_le_nhds).congr' hslope.symm
      have heq_ray : (fun ε : ℝ ↦ Ψ (c₀, ε • μ)) =ᶠ[𝓝 (0 : ℝ)]
          (fun ε : ℝ ↦ g c₀ + ε • I ε) := by
        filter_upwards [Metric.ball_mem_nhds 0 hδ] with ε hε
        have hpic := (hprop (c₀, ε • μ) (hprod_sub (hδ_ball hε))).2.1
          ⟨1, right_mem_Icc.2 zero_le_one⟩
        simp only [Ψ, hpic, zero_add]
        congr 1
        simp only [F, Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum]
        exact intervalIntegral.integral_smul ε _
      have hI0 : I 0 = ∑ j : Fin m, μ j • X j (g c₀) := by
        simp [I, hγ₀]
      exact (h1.congr_of_eventuallyEq heq_ray.symm).unique (hI0 ▸ h2)
    suffices hL_eq :
        ((fderiv ℝ g c₀).comp (ContinuousLinearMap.fst ℝ C (Fin m → ℝ)) +
          ∑ j : Fin m,
            ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) j).comp
              (ContinuousLinearMap.snd ℝ C (Fin m → ℝ))).smulRight (X j (g c₀))) = L from
      hL_eq ▸ hL
    refine ContinuousLinearMap.ext fun x ↦ ?_
    rcases x with ⟨w, μ⟩
    have hsplit : (w, μ) = ContinuousLinearMap.inl ℝ C (Fin m → ℝ) w + (0, μ) := by
      ext <;> simp
    rw [hsplit, map_add, map_add]
    have hL_inl : L (ContinuousLinearMap.inl ℝ C (Fin m → ℝ) w) = fderiv ℝ g c₀ w :=
      DFunLike.congr_fun hfst_L w
    rw [hL_inl, hsnd_L]
    simp

end ODE

end
