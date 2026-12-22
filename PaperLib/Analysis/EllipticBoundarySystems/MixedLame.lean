/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.EllipticBoundarySystems.DirichletLift
public import PaperLib.Analysis.EllipticBoundarySystems.NeumannLift
import Mathlib.Analysis.Normed.Operator.Banach
import TauCeti.Analysis.Sobolev.Wkp.Gluing

/-!
# Global Mixed-Boundary Lamé Higher Regularity and ADN Shift Estimate

Combines the three local `H^{k+2}` regularity lifts (`interior_ball_lame_lift`,
`dirichlet_chart_lame_lift`, and `neumann_chart_lame_lift`) over a finite open cover of the
compact closure `closure Ω = Ω ∪ Γ_D ∪ Γ_N` via Sobolev gluing (`TauCeti.Wkp.exists_glue`) to
construct a global `H^{k+2}(Ω; ℝ^d)` lift for every weak mixed Lamé solution, and upgrades
qualitative lifting to the uniform Agmon--Douglis--Nirenberg shift estimate via the closed graph
theorem (`ContinuousLinearMap.ofSeqClosedGraph`).
-/

public section

noncomputable section

open MeasureTheory Metric Set Filter Topology TopologicalSpace
open scoped ContDiff Distributions ENNReal InnerProductSpace NNReal

namespace TauCeti.PDE

section MixedLameRegularity

variable {d k : ℕ}

/-- **Global Qualitative `H^{k+2}` Lift for Weak Mixed Lamé Solutions**: every weak mixed Lamé
solution `u ∈ H¹(Ω; ℝ^d)` on a bounded `C^{k+2,γ}` domain with separated boundary partition
`(Γ_D, Γ_N)` and data `(f, U_D, G_N_lift) ∈ H^k × H^{k+2} × H^{k+1}` lifts globally to
`U ∈ H^{k+2}(Ω; ℝ^d)`. -/
theorem exists_lame_mixed_higher_lift {γ μ lam : ℝ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} {ΓD ΓN : Set (EuclideanSpace ℝ (Fin d))}
    (hP : IsSeparatedBoundaryPartition (k + 2) γ (Ω : Set (EuclideanSpace ℝ (Fin d))) ΓD ΓN)
    (hμ : 0 < μ) (hbulk : 0 < 2 * μ + (d : ℝ) * lam)
    (f : SobolevHkVec Ω k) (U_D : SobolevHkVec Ω (k + 2))
    (G_N_lift : SobolevHkVec Ω (k + 1))
    (G_N : StrongDual ℝ (MixedDirichletH1Vec
      (Nat.lt_of_lt_of_le Nat.zero_lt_two hP.isBoundedCkHolderDomain.two_le_dim)
      hP.isBoundedLipschitzDomain ΓD))
    (u : SobolevH1Vec Ω)
    (hGN : ∀ v : MixedDirichletH1Vec
        (Nat.lt_of_lt_of_le Nat.zero_lt_two hP.isBoundedCkHolderDomain.two_le_dim)
        hP.isBoundedLipschitzDomain ΓD,
      G_N v = ⟪vecPartialBoundaryTraceL
          (Nat.lt_of_lt_of_le Nat.zero_lt_two hP.isBoundedCkHolderDomain.two_le_dim)
          hP.isBoundedLipschitzDomain ΓN
          (sobolevHkVecCastLEL (show 1 ≤ k + 1 by omega) G_N_lift),
        vecPartialBoundaryTraceL
          (Nat.lt_of_lt_of_le Nat.zero_lt_two hP.isBoundedCkHolderDomain.two_le_dim)
          hP.isBoundedLipschitzDomain ΓN (v : SobolevH1Vec Ω)⟫_ℝ)
    (hdir : Sub.sub (α := SobolevH1Vec Ω) u
        (sobolevHkVecCastLEL (show 1 ≤ k + 2 by omega) U_D) ∈
      mixedDirichletSubmodule
        (Nat.lt_of_lt_of_le Nat.zero_lt_two hP.isBoundedCkHolderDomain.two_le_dim)
        hP.isBoundedLipschitzDomain ΓD)
    (hpde : ∀ v : MixedDirichletH1Vec
        (Nat.lt_of_lt_of_le Nat.zero_lt_two hP.isBoundedCkHolderDomain.two_le_dim)
        hP.isBoundedLipschitzDomain ΓD,
      isotropicElasticBilin μ lam u (v : SobolevH1Vec Ω) =
        ⟪sobolevHkVecCastLEL (Nat.zero_le k) f,
          sobolevH1VecValueL (v : SobolevH1Vec Ω)⟫_ℝ + G_N v) :
    ∃ U : SobolevHkVec Ω (k + 2),
      sobolevHkVecCastLEL (show 1 ≤ k + 2 by omega) U = u := by
  obtain ⟨R, hR⟩ :=
    hP.isBoundedCkHolderDomain.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin d))
  have hcomp : IsCompact (closure (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) R).of_isClosed_subset isClosed_closure
      (closure_minimal hR isClosed_closedBall)
  rcases isSeparatedBoundaryPartition_iff.mp hP with ⟨_, _, _, hcover, _⟩
  have hloc : ∀ x : closure (Ω : Set (EuclideanSpace ℝ (Fin d))),
      ∃ V : Opens (EuclideanSpace ℝ (Fin d)), x.val ∈ (V : Set (EuclideanSpace ℝ (Fin d))) ∧
        ∃ U : SobolevHkVec (Ω ⊓ V) (k + 2),
          sobolevHkVecCastLEL (show 1 ≤ k + 2 by omega) U =
            restrictVecH1 (inf_le_left : Ω ⊓ V ≤ Ω) u := fun x ↦ by
    by_cases hxΩ : x.val ∈ (Ω : Set (EuclideanSpace ℝ (Fin d)))
    · exact interior_ball_lame_lift hP hμ hbulk f G_N_lift G_N u hGN hpde hxΩ
    · have hfr : x.val ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin d))) :=
        ⟨x.property, by rwa [Ω.isOpen.interior_eq]⟩
      rw [← hcover] at hfr
      rcases hfr with hxD | hxN
      · exact dirichlet_chart_lame_lift hP hμ hbulk f U_D G_N_lift G_N u hGN hdir hpde hxD
      · exact neumann_chart_lame_lift hP hμ hbulk f G_N_lift G_N u hGN hpde hxN
  choose V hxV U_loc hU_loc using hloc
  obtain ⟨s, hs⟩ := hcomp.elim_finite_subcover
    (fun x : closure (Ω : Set (EuclideanSpace ℝ (Fin d))) ↦
      (V x : Set (EuclideanSpace ℝ (Fin d))))
    (fun x ↦ (V x).isOpen)
    (by
      intro x hx
      exact mem_iUnion.mpr ⟨⟨x, hx⟩, hxV ⟨x, hx⟩⟩)
  let W : s → Opens (EuclideanSpace ℝ (Fin d)) := fun i ↦ Ω ⊓ V i.val
  have hle : ∀ i : s, W i ≤ Ω := fun _ ↦ inf_le_left
  have hcov : Ω ≤ ⨆ i : s, W i := by
    intro x hxΩ
    change x ∈ ((⨆ i : s, W i : Opens (EuclideanSpace ℝ (Fin d))) : Set _)
    rw [Opens.coe_iSup]
    obtain ⟨i, his, hiV⟩ := mem_iUnion₂.mp (hs (subset_closure hxΩ))
    exact mem_iUnion.mpr ⟨⟨i, his⟩, ⟨hxΩ, hiV⟩⟩
  have hglue : ∀ a : Fin d, ∃ Ua : Wkp volume Ω 2 (k + 2),
      (Wkp.value (k + 2) Ua : EuclideanSpace ℝ (Fin d) → ℝ)
        =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
          (W1p.value (u a) : EuclideanSpace ℝ (Fin d) → ℝ) := fun a ↦ by
    obtain ⟨Ua, hUa, _, _⟩ := Wkp.exists_glue hle hcov (k + 2) (fun i : s ↦ U_loc i.val a)
      (u := (W1p.value (u a) : EuclideanSpace ℝ (Fin d) → ℝ)) fun i ↦ by
      have hcast := congrArg (fun q : SobolevH1Vec (W i) ↦ W1p.value (q a)) (hU_loc i.val)
      have hL : W1p.value (sobolevHkVecCastLEL (show 1 ≤ k + 2 by omega) (U_loc i.val) a) =
          Wkp.value (k + 2) (U_loc i.val a) := by
        rw [sobolevHkVecCastLEL_apply, ← Wkp.value_one, value_wkpCastLEL]
      rw [hL, restrictVecH1_apply] at hcast
      exact (EventuallyEq.of_eq (congrArg (fun f : Lp ℝ 2 _ ↦ (f : _ → ℝ)) hcast)).trans
        (W1p.value_restrictL_ae (hle i) (u a))
    exact ⟨Ua, hUa⟩
  choose U_comp hU_comp using hglue
  refine ⟨WithLp.toLp 2 U_comp, PiLp.ext fun a ↦ W1p.ext_value (Lp.ext ?_)⟩
  rw [sobolevHkVecCastLEL_apply, ← Wkp.value_one, value_wkpCastLEL]
  exact hU_comp a

private def piLpMapVecL {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (T : E →L[ℝ] F) :
    PiLp 2 (fun _ : Fin d ↦ E) →L[ℝ] PiLp 2 (fun _ : Fin d ↦ F) :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ WithLp.toLp 2 (fun a : Fin d ↦ T (u a))
      map_add' := fun u v ↦ PiLp.ext fun a ↦ by simp only [PiLp.add_apply, map_add]
      map_smul' := fun c u ↦ PiLp.ext fun a ↦ by
        simp only [RingHom.id_apply, PiLp.smul_apply, map_smul] }
    ‖T‖ fun u ↦ by
      have hC : 0 ≤ ‖T‖ := norm_nonneg T
      rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2, ← Real.sqrt_sq hC, ← Real.sqrt_mul (sq_nonneg _)]
      refine Real.sqrt_le_sqrt ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun a _ ↦ ?_
      have h1 := T.le_opNorm (u a)
      have h2 := mul_self_le_mul_self (norm_nonneg _) h1
      simpa only [LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp, sq, mul_mul_mul_comm] using h2

private lemma piLpMapVecL_apply {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (T : E →L[ℝ] F)
    (u : PiLp 2 (fun _ : Fin d ↦ E)) (a : Fin d) :
    piLpMapVecL T u a = T (u a) := rfl

private def castToH1L (Ω : Opens (EuclideanSpace ℝ (Fin d))) (m : ℕ) :
    SobolevHkVec Ω (m + 1) →L[ℝ] SobolevH1Vec Ω :=
  piLpMapVecL (Wkp.firstOrderL (mu := volume) (Omega := Ω) (p := 2) m)

private lemma castToH1L_eq_castLEL {Ω : Opens (EuclideanSpace ℝ (Fin d))} (m : ℕ)
    (u : SobolevHkVec Ω (m + 1)) :
    castToH1L Ω m u = sobolevHkVecCastLEL (Nat.succ_le_succ (Nat.zero_le m)) u := by
  refine PiLp.ext fun a ↦ W1p.ext_value ?_
  rw [castToH1L, piLpMapVecL_apply, sobolevHkVecCastLEL_apply, ← Wkp.value_one,
    value_wkpCastLEL, Wkp.firstOrderL_apply, Wkp.value_firstOrder]

private def castToL2L (Ω : Opens (EuclideanSpace ℝ (Fin d))) (m : ℕ) :
    SobolevHkVec Ω m →L[ℝ]
      PiLp 2 (fun _ : Fin d ↦ Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :=
  piLpMapVecL (Wkp.valueL (mu := volume) (Omega := Ω) (p := 2) m)

private lemma inner_castToL2L_eq {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (f : SobolevHkVec Ω k)
    (w : PiLp 2 (fun _ : Fin d ↦ Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))) :
    ⟪castToL2L Ω k f, w⟫_ℝ = ⟪sobolevHkVecCastLEL (Nat.zero_le k) f, w⟫_ℝ := by
  rw [PiLp.inner_apply, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have h : castToL2L Ω k f a = sobolevHkVecCastLEL (Nat.zero_le k) f a := by
    rw [castToL2L, piLpMapVecL_apply, Wkp.valueL_apply, sobolevHkVecCastLEL_apply,
      ← Wkp.value_zero (wkpCastLEL (Nat.zero_le k) (f a)), value_wkpCastLEL]
  exact congrArg (fun x : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) ↦
    ⟪x, w a⟫_ℝ) h

private def innerRightSL {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (y : E) :
    E →L[ℝ] ℝ :=
  innerSL ℝ y

private lemma innerRightSL_piLp_apply {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] (y x : PiLp 2 (fun _ : Fin d ↦ F)) :
    innerRightSL y x = ⟪x, y⟫_ℝ :=
  (innerSL_apply_apply ℝ y x).trans (real_inner_comm x y)

private lemma innerSL_piLp_apply {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] (x y : PiLp 2 (fun _ : Fin d ↦ F)) :
    innerSL ℝ x y = ⟪x, y⟫_ℝ :=
  innerSL_apply_apply ℝ x y

private def canonicalNeumannDual {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hd0 : 0 < d) (hLip : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (ΓD ΓN : Set (EuclideanSpace ℝ (Fin d))) (G_N_lift : SobolevHkVec Ω (k + 1)) :
    StrongDual ℝ (MixedDirichletH1Vec hd0 hLip ΓD) :=
  ((innerSL ℝ (vecPartialBoundaryTraceL hd0 hLip ΓN (castToH1L Ω k G_N_lift))).comp
    (vecPartialBoundaryTraceL hd0 hLip ΓN)).comp
      (mixedDirichletSubmodule hd0 hLip ΓD).subtypeL

private lemma exists_clm_section {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (i : F →L[ℝ] G) (hi : Function.Injective i) (p : E →L[ℝ] G)
    (hlift : ∀ x : E, ∃ y : F, i y = p x) :
    ∃ L : E →L[ℝ] F, ∀ x : E, i (L x) = p x := by
  choose liftFn hliftFn using hlift
  let L_lin : E →ₗ[ℝ] F :=
    { toFun := liftFn
      map_add' := fun x₁ x₂ ↦ hi <| by
        rw [hliftFn (x₁ + x₂), map_add, map_add, hliftFn x₁, hliftFn x₂]
      map_smul' := fun c x ↦ hi <| by
        rw [hliftFn (c • x), RingHom.id_apply, map_smul, map_smul, hliftFn x] }
  let L_clm : E →L[ℝ] F :=
    ContinuousLinearMap.ofSeqClosedGraph (g := L_lin) fun xn x y hxn hy ↦ by
      have hy' : Tendsto (fun n ↦ i (L_lin (xn n))) atTop (𝓝 (i y)) :=
        (i.continuous.tendsto y).comp hy
      have hx' : Tendsto (fun n ↦ i (L_lin (xn n))) atTop (𝓝 (i (L_lin x))) := by
        have hfun : (fun n ↦ i (L_lin (xn n))) = fun n ↦ p (xn n) :=
          funext fun n ↦ hliftFn (xn n)
        have hx_eq : i (L_lin x) = p x := hliftFn x
        rw [hfun, hx_eq]
        exact (p.continuous.tendsto x).comp hxn
      exact hi (tendsto_nhds_unique hy' hx')
  exact ⟨L_clm, hliftFn⟩

private lemma exists_shift_bound_of_closed_graph
    {D₁ D₂ D₃ U H : Type*}
    [NormedAddCommGroup D₁] [NormedSpace ℝ D₁] [CompleteSpace D₁]
    [NormedAddCommGroup D₂] [NormedSpace ℝ D₂] [CompleteSpace D₂]
    [NormedAddCommGroup D₃] [NormedSpace ℝ D₃] [CompleteSpace D₃]
    [NormedAddCommGroup U] [NormedSpace ℝ U] [CompleteSpace U]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    {ι : Type*}
    (castH : H →L[ℝ] U) (hcastH : Function.Injective castH)
    (dirSub : Submodule ℝ U) (hdirSub : IsClosed (dirSub : Set U))
    (dirMap : D₂ →L[ℝ] U)
    (lhsMap : ι → U →L[ℝ] ℝ)
    (rhs₁Map : ι → D₁ →L[ℝ] ℝ)
    (rhs₃Map : ι → D₃ →L[ℝ] ℝ)
    (hlift : ∀ (d₁ : D₁) (d₂ : D₂) (d₃ : D₃) (u : U),
      u - dirMap d₂ ∈ dirSub →
      (∀ v : ι, lhsMap v u = rhs₁Map v d₁ + rhs₃Map v d₃) →
      ∃ y : H, castH y = u) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (d₁ : D₁) (d₂ : D₂) (d₃ : D₃) (u : U),
        u - dirMap d₂ ∈ dirSub →
        (∀ v : ι, lhsMap v u = rhs₁Map v d₁ + rhs₃Map v d₃) →
        ∃ y : H, castH y = u ∧ ‖y‖ ≤ C * (‖d₁‖ + ‖d₂‖ + ‖d₃‖ + ‖u‖) := by
  let P := D₁ × D₂ × D₃ × U
  let p₁ : P →L[ℝ] D₁ := ContinuousLinearMap.fst ℝ D₁ (D₂ × D₃ × U)
  let p₂ : P →L[ℝ] D₂ := (ContinuousLinearMap.fst ℝ D₂ (D₃ × U)).comp
    (ContinuousLinearMap.snd ℝ D₁ (D₂ × D₃ × U))
  let p₃ : P →L[ℝ] D₃ := (ContinuousLinearMap.fst ℝ D₃ U).comp
    ((ContinuousLinearMap.snd ℝ D₂ (D₃ × U)).comp (ContinuousLinearMap.snd ℝ D₁ (D₂ × D₃ × U)))
  let pU : P →L[ℝ] U := (ContinuousLinearMap.snd ℝ D₃ U).comp
    ((ContinuousLinearMap.snd ℝ D₂ (D₃ × U)).comp (ContinuousLinearMap.snd ℝ D₁ (D₂ × D₃ × U)))
  let dirL : P →L[ℝ] U := pU - dirMap.comp p₂
  let pdeL : ι → P →L[ℝ] ℝ := fun v ↦
    (lhsMap v).comp pU - (rhs₁Map v).comp p₁ - (rhs₃Map v).comp p₃
  let S : Submodule ℝ P :=
    dirSub.comap dirL.toLinearMap ⊓ ⨅ v : ι, LinearMap.ker (pdeL v).toLinearMap
  have hmem : ∀ q : P, q ∈ S ↔
      (q.2.2.2 - dirMap q.2.1 ∈ dirSub ∧
        ∀ v : ι, lhsMap v q.2.2.2 = rhs₁Map v q.1 + rhs₃Map v q.2.2.1) := fun q ↦ by
    simp only [S, Submodule.mem_inf, Submodule.mem_comap, Submodule.mem_iInf,
      LinearMap.mem_ker, ContinuousLinearMap.coe_coe, dirL, pdeL, p₁, p₂, p₃, pU]
    simp only [sub_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd']
    simp only [sub_sub, sub_eq_zero]
    exact Iff.rfl
  have hclosed : IsClosed (S : Set P) := by
    have hset : (S : Set P) = (dirL ⁻¹' (dirSub : Set U)) ∩ ⋂ v : ι, (pdeL v) ⁻¹' {0} := by
      ext q
      simp only [S, SetLike.mem_coe, Submodule.mem_inf, Submodule.mem_comap,
        Submodule.mem_iInf, LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
        mem_inter_iff, mem_preimage, mem_iInter, mem_singleton_iff]
    rw [hset]
    exact (hdirSub.preimage dirL.continuous).inter
      (isClosed_iInter fun v ↦ isClosed_singleton.preimage (pdeL v).continuous)
  have hcompS : CompleteSpace S := hclosed.completeSpace_coe
  have hliftS : ∀ q : S, ∃ y : H, castH y = (pU.comp S.subtypeL) q := fun q ↦ by
    obtain ⟨hd, hp⟩ := (hmem q.val).mp q.property
    exact hlift q.val.1 q.val.2.1 q.val.2.2.1 q.val.2.2.2 hd hp
  obtain ⟨L_clm, hL_clm⟩ := @exists_clm_section S H U _ _ hcompS _ _ _ _ _
    castH hcastH (pU.comp S.subtypeL) hliftS
  refine ⟨‖L_clm‖ + 1, by positivity, fun d₁ d₂ d₃ u hdir hpde ↦ ?_⟩
  let q : S := ⟨(d₁, d₂, d₃, u), (hmem _).mpr ⟨hdir, hpde⟩⟩
  refine ⟨L_clm q, hL_clm q, ?_⟩
  have hnorm_q : ‖q‖ ≤ ‖d₁‖ + ‖d₂‖ + ‖d₃‖ + ‖u‖ := by
    change ‖(d₁, d₂, d₃, u)‖ ≤ ‖d₁‖ + ‖d₂‖ + ‖d₃‖ + ‖u‖
    simp only [Prod.norm_def]
    have h0 := norm_nonneg d₁
    have h1 := norm_nonneg d₂
    have h2 := norm_nonneg d₃
    have h3 := norm_nonneg u
    exact max_le (by linarith) (max_le (by linarith) (max_le (by linarith) (by linarith)))
  exact (L_clm.le_opNorm q).trans
    (mul_le_mul (by linarith) hnorm_q (norm_nonneg q) (by positivity))

private lemma castToH1L_injective {Ω : Opens (EuclideanSpace ℝ (Fin d))} (m : ℕ) :
    Function.Injective (castToH1L Ω m) := fun U₁ U₂ h ↦ by
  refine PiLp.ext fun a ↦ Wkp.ext (m + 1) ?_
  have ha := congrArg (fun q : SobolevH1Vec Ω ↦ W1p.value (q a)) h
  change W1p.value (Wkp.firstOrderL m (U₁ a)) = W1p.value (Wkp.firstOrderL m (U₂ a)) at ha
  rw [Wkp.firstOrderL_apply, Wkp.firstOrderL_apply,
    Wkp.value_firstOrder, Wkp.value_firstOrder] at ha
  exact ha

private lemma sub_castToH1L_eq {Ω : Opens (EuclideanSpace ℝ (Fin d))} (m : ℕ)
    (u : SobolevH1Vec Ω) (U_D : SobolevHkVec Ω (m + 1)) :
    u - castToH1L Ω m U_D =
      Sub.sub (α := SobolevH1Vec Ω) u
        (sobolevHkVecCastLEL (Nat.succ_le_succ (Nat.zero_le m)) U_D) :=
  congrArg (fun x : SobolevH1Vec Ω ↦ u - x) (castToH1L_eq_castLEL m U_D)

private lemma trace_castToH1L_eq {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hd0 : 0 < d) (hLip : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (Γ : Set (EuclideanSpace ℝ (Fin d))) (m : ℕ) (g : SobolevHkVec Ω (m + 1)) :
    vecPartialBoundaryTraceL hd0 hLip Γ (castToH1L Ω m g) =
      vecPartialBoundaryTraceL hd0 hLip Γ
        (sobolevHkVecCastLEL (Nat.succ_le_succ (Nat.zero_le m)) g) :=
  congrArg (vecPartialBoundaryTraceL hd0 hLip Γ) (castToH1L_eq_castLEL m g)

private lemma lame_mixed_lift_clean {γ μ lam : ℝ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} {ΓD ΓN : Set (EuclideanSpace ℝ (Fin d))}
    (hP : IsSeparatedBoundaryPartition (k + 2) γ (Ω : Set (EuclideanSpace ℝ (Fin d))) ΓD ΓN)
    (hμ : 0 < μ) (hbulk : 0 < 2 * μ + (d : ℝ) * lam)
    (f : SobolevHkVec Ω k) (U_D : SobolevHkVec Ω (k + 2))
    (G_N_lift : SobolevHkVec Ω (k + 1)) (u : SobolevH1Vec Ω)
    (hdir : u - castToH1L Ω (k + 1) U_D ∈
      mixedDirichletSubmodule
        (Nat.lt_of_lt_of_le Nat.zero_lt_two hP.isBoundedCkHolderDomain.two_le_dim)
        hP.isBoundedLipschitzDomain ΓD)
    (hpde : ∀ v : MixedDirichletH1Vec
        (Nat.lt_of_lt_of_le Nat.zero_lt_two hP.isBoundedCkHolderDomain.two_le_dim)
        hP.isBoundedLipschitzDomain ΓD,
      isotropicElasticBilin μ lam u (v : SobolevH1Vec Ω) =
        ⟪castToL2L Ω k f, sobolevH1VecValueL (v : SobolevH1Vec Ω)⟫_ℝ +
        ⟪vecPartialBoundaryTraceL
            (Nat.lt_of_lt_of_le Nat.zero_lt_two hP.isBoundedCkHolderDomain.two_le_dim)
            hP.isBoundedLipschitzDomain ΓN (castToH1L Ω k G_N_lift),
          vecPartialBoundaryTraceL
            (Nat.lt_of_lt_of_le Nat.zero_lt_two hP.isBoundedCkHolderDomain.two_le_dim)
            hP.isBoundedLipschitzDomain ΓN (v : SobolevH1Vec Ω)⟫_ℝ) :
    ∃ U : SobolevHkVec Ω (k + 2), castToH1L Ω (k + 1) U = u := by
  let hd0 : 0 < d := Nat.lt_of_lt_of_le Nat.zero_lt_two hP.isBoundedCkHolderDomain.two_le_dim
  let hLip := hP.isBoundedLipschitzDomain
  let G_N := canonicalNeumannDual hd0 hLip ΓD ΓN G_N_lift
  have hGN_h1 : ∀ v : MixedDirichletH1Vec hd0 hLip ΓD,
      G_N v = ⟪vecPartialBoundaryTraceL hd0 hLip ΓN (castToH1L Ω k G_N_lift),
        vecPartialBoundaryTraceL hd0 hLip ΓN (v : SobolevH1Vec Ω)⟫_ℝ := fun v ↦ by
    simp only [G_N, canonicalNeumannDual, ContinuousLinearMap.comp_apply,
      Submodule.subtypeL_apply, innerSL_piLp_apply]
  have hGN : ∀ v : MixedDirichletH1Vec hd0 hLip ΓD,
      G_N v = ⟪vecPartialBoundaryTraceL hd0 hLip ΓN
          (sobolevHkVecCastLEL (show 1 ≤ k + 1 by omega) G_N_lift),
        vecPartialBoundaryTraceL hd0 hLip ΓN (v : SobolevH1Vec Ω)⟫_ℝ := fun v ↦
    (hGN_h1 v).trans (congrArg (fun x ↦
      ⟪x, vecPartialBoundaryTraceL hd0 hLip ΓN (v : SobolevH1Vec Ω)⟫_ℝ)
      (trace_castToH1L_eq hd0 hLip ΓN k G_N_lift))
  have hdir' : Sub.sub (α := SobolevH1Vec Ω) u
      (sobolevHkVecCastLEL (show 1 ≤ k + 2 by omega) U_D) ∈
      mixedDirichletSubmodule hd0 hLip ΓD := by
    rw [← sub_castToH1L_eq (k + 1) u U_D]; exact hdir
  have hpde' : ∀ v : MixedDirichletH1Vec hd0 hLip ΓD,
      isotropicElasticBilin μ lam u (v : SobolevH1Vec Ω) =
        ⟪sobolevHkVecCastLEL (Nat.zero_le k) f,
          sobolevH1VecValueL (v : SobolevH1Vec Ω)⟫_ℝ + G_N v := fun v ↦
    (hpde v).trans (congrArg₂ (· + ·) (inner_castToL2L_eq f _) (hGN_h1 v).symm)
  obtain ⟨U, hU⟩ := exists_lame_mixed_higher_lift hP hμ hbulk f U_D G_N_lift G_N u
    hGN hdir' hpde'
  exact ⟨U, (castToH1L_eq_castLEL (Ω := Ω) (k + 1) U).trans hU⟩

private lemma lame_mixed_shift_clean {γ μ lam : ℝ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} {ΓD ΓN : Set (EuclideanSpace ℝ (Fin d))}
    (hP : IsSeparatedBoundaryPartition (k + 2) γ (Ω : Set (EuclideanSpace ℝ (Fin d))) ΓD ΓN)
    (hμ : 0 < μ) (hbulk : 0 < 2 * μ + (d : ℝ) * lam) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (f : SobolevHkVec Ω k) (U_D : SobolevHkVec Ω (k + 2))
        (G_N_lift : SobolevHkVec Ω (k + 1)) (u : SobolevH1Vec Ω),
        u - castToH1L Ω (k + 1) U_D ∈
          mixedDirichletSubmodule
            (Nat.lt_of_lt_of_le Nat.zero_lt_two hP.isBoundedCkHolderDomain.two_le_dim)
            hP.isBoundedLipschitzDomain ΓD →
        (∀ v : MixedDirichletH1Vec
            (Nat.lt_of_lt_of_le Nat.zero_lt_two hP.isBoundedCkHolderDomain.two_le_dim)
            hP.isBoundedLipschitzDomain ΓD,
          isotropicElasticBilin μ lam u (v : SobolevH1Vec Ω) =
            ⟪castToL2L Ω k f, sobolevH1VecValueL (v : SobolevH1Vec Ω)⟫_ℝ +
            ⟪vecPartialBoundaryTraceL
                (Nat.lt_of_lt_of_le Nat.zero_lt_two hP.isBoundedCkHolderDomain.two_le_dim)
                hP.isBoundedLipschitzDomain ΓN (castToH1L Ω k G_N_lift),
              vecPartialBoundaryTraceL
                (Nat.lt_of_lt_of_le Nat.zero_lt_two hP.isBoundedCkHolderDomain.two_le_dim)
                hP.isBoundedLipschitzDomain ΓN (v : SobolevH1Vec Ω)⟫_ℝ) →
        ∃ U : SobolevHkVec Ω (k + 2),
          castToH1L Ω (k + 1) U = u ∧
          ‖U‖ ≤ C * (‖f‖ + ‖U_D‖ + ‖G_N_lift‖ + ‖u‖) := by
  let hd0 : 0 < d := Nat.lt_of_lt_of_le Nat.zero_lt_two hP.isBoundedCkHolderDomain.two_le_dim
  let hLip := hP.isBoundedLipschitzDomain
  let lhsMap : MixedDirichletH1Vec hd0 hLip ΓD → SobolevH1Vec Ω →L[ℝ] ℝ := fun v ↦
    (ContinuousLinearMap.apply ℝ ℝ (v : SobolevH1Vec Ω)).comp (isotropicElasticBilin μ lam)
  let rhs₁Map : MixedDirichletH1Vec hd0 hLip ΓD → SobolevHkVec Ω k →L[ℝ] ℝ := fun v ↦
    (innerRightSL (sobolevH1VecValueL (v : SobolevH1Vec Ω))).comp (castToL2L Ω k)
  let rhs₃Map : MixedDirichletH1Vec hd0 hLip ΓD → SobolevHkVec Ω (k + 1) →L[ℝ] ℝ := fun v ↦
    ((innerRightSL (vecPartialBoundaryTraceL hd0 hLip ΓN (v : SobolevH1Vec Ω))).comp
      (vecPartialBoundaryTraceL hd0 hLip ΓN)).comp (castToH1L Ω k)
  obtain ⟨C, hC, hbound⟩ := exists_shift_bound_of_closed_graph
    (castToH1L Ω (k + 1)) (castToH1L_injective (k + 1))
    (mixedDirichletSubmodule hd0 hLip ΓD) (isClosed_mixedDirichletSubmodule hd0 hLip ΓD)
    (castToH1L Ω (k + 1)) lhsMap rhs₁Map rhs₃Map
    (fun f U_D G_N_lift u hdir hpde ↦
      lame_mixed_lift_clean hP hμ hbulk f U_D G_N_lift u hdir fun v ↦ by
        have hv := hpde v
        simp only [lhsMap, rhs₁Map, rhs₃Map, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.apply_apply, innerRightSL_piLp_apply] at hv
        exact hv)
  refine ⟨C, hC, fun f U_D G_N_lift u hdir hpde ↦ hbound f U_D G_N_lift u hdir fun v ↦ ?_⟩
  simp only [lhsMap, rhs₁Map, rhs₃Map, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.apply_apply, innerRightSL_piLp_apply]
  exact hpde v

/-- **Quantitative Mixed-Boundary Lamé Higher Regularity**: establishes the uniform
Agmon--Douglis--Nirenberg shift estimate `‖U‖ ≤ C (‖f‖ + ‖U_D‖ + ‖G_N_lift‖ + ‖u‖)` via the closed
graph theorem applied to the global `H^{k+2}` lift operator on the closed solution subspace. -/
theorem lame_mixed_boundary_regularity_proof {γ μ lam : ℝ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} {ΓD ΓN : Set (EuclideanSpace ℝ (Fin d))}
    (hP : IsSeparatedBoundaryPartition (k + 2) γ (Ω : Set (EuclideanSpace ℝ (Fin d))) ΓD ΓN)
    (hμ : 0 < μ) (hbulk : 0 < 2 * μ + (d : ℝ) * lam) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (f : SobolevHkVec Ω k) (U_D : SobolevHkVec Ω (k + 2))
        (G_N_lift : SobolevHkVec Ω (k + 1))
        (G_N : StrongDual ℝ (MixedDirichletH1Vec
          (Nat.lt_of_lt_of_le Nat.zero_lt_two hP.isBoundedCkHolderDomain.two_le_dim)
          hP.isBoundedLipschitzDomain ΓD))
        (u : SobolevH1Vec Ω),
        (∀ v : MixedDirichletH1Vec
            (Nat.lt_of_lt_of_le Nat.zero_lt_two hP.isBoundedCkHolderDomain.two_le_dim)
            hP.isBoundedLipschitzDomain ΓD,
          G_N v = ⟪vecPartialBoundaryTraceL
              (Nat.lt_of_lt_of_le Nat.zero_lt_two hP.isBoundedCkHolderDomain.two_le_dim)
              hP.isBoundedLipschitzDomain ΓN
              (sobolevHkVecCastLEL (show 1 ≤ k + 1 by omega) G_N_lift),
            vecPartialBoundaryTraceL
              (Nat.lt_of_lt_of_le Nat.zero_lt_two hP.isBoundedCkHolderDomain.two_le_dim)
              hP.isBoundedLipschitzDomain ΓN (v : SobolevH1Vec Ω)⟫_ℝ) →
        (Sub.sub (α := SobolevH1Vec Ω) u
            (sobolevHkVecCastLEL (show 1 ≤ k + 2 by omega) U_D) ∈
          mixedDirichletSubmodule
            (Nat.lt_of_lt_of_le Nat.zero_lt_two hP.isBoundedCkHolderDomain.two_le_dim)
            hP.isBoundedLipschitzDomain ΓD) →
        (∀ v : MixedDirichletH1Vec
            (Nat.lt_of_lt_of_le Nat.zero_lt_two hP.isBoundedCkHolderDomain.two_le_dim)
            hP.isBoundedLipschitzDomain ΓD,
          isotropicElasticBilin μ lam u (v : SobolevH1Vec Ω) =
            ⟪sobolevHkVecCastLEL (Nat.zero_le k) f,
              sobolevH1VecValueL (v : SobolevH1Vec Ω)⟫_ℝ + G_N v) →
        ∃ U : SobolevHkVec Ω (k + 2),
          sobolevHkVecCastLEL (show 1 ≤ k + 2 by omega) U = u ∧
          ‖U‖ ≤ C * (‖f‖ + ‖U_D‖ + ‖G_N_lift‖ + ‖u‖) := by
  let hd0 : 0 < d := Nat.lt_of_lt_of_le Nat.zero_lt_two hP.isBoundedCkHolderDomain.two_le_dim
  let hLip := hP.isBoundedLipschitzDomain
  obtain ⟨C, hC, hbound⟩ := lame_mixed_shift_clean hP hμ hbulk
  refine ⟨C, hC, fun f U_D G_N_lift G_N u hGN hdir hpde ↦ ?_⟩
  have hdir' : u - castToH1L Ω (k + 1) U_D ∈ mixedDirichletSubmodule hd0 hLip ΓD := by
    rw [sub_castToH1L_eq (k + 1) u U_D]; exact hdir
  have hpde' : ∀ v : MixedDirichletH1Vec hd0 hLip ΓD,
      isotropicElasticBilin μ lam u (v : SobolevH1Vec Ω) =
        ⟪castToL2L Ω k f, sobolevH1VecValueL (v : SobolevH1Vec Ω)⟫_ℝ +
        ⟪vecPartialBoundaryTraceL hd0 hLip ΓN (castToH1L Ω k G_N_lift),
          vecPartialBoundaryTraceL hd0 hLip ΓN (v : SobolevH1Vec Ω)⟫_ℝ := fun v ↦
    (hpde v).trans (congrArg₂ (· + ·) (inner_castToL2L_eq f _).symm
      ((hGN v).trans (congrArg (fun x ↦
        ⟪x, vecPartialBoundaryTraceL hd0 hLip ΓN (v : SobolevH1Vec Ω)⟫_ℝ)
        (trace_castToH1L_eq hd0 hLip ΓN k G_N_lift).symm)))
  obtain ⟨U, hU, hnorm⟩ := hbound f U_D G_N_lift u hdir' hpde'
  exact ⟨U, (castToH1L_eq_castLEL (Ω := Ω) (k + 1) U).symm.trans hU, hnorm⟩

end MixedLameRegularity

end TauCeti.PDE
