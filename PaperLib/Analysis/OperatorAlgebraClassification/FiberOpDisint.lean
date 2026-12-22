/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.OperatorAlgebraClassification.AFDInjective
public import PaperLib.Analysis.OperatorAlgebraClassification.FiberFactorDisint
public import PaperLib.Analysis.OperatorAlgebraClassification.HaagerupBridge
public import PaperLib.Analysis.OperatorAlgebraClassification.SemidiscreteBridge
public import PaperLib.Analysis.OperatorAlgebraClassification.TypeIIISplit

/-!
# Operator Disintegration and Tomita Center Commutation

This module provides Tomita modular operator commutation with central elements and almost-everywhere
disintegration of operators commuting with the central skeleton `sk.z` onto `fiberSubspace sk x`.
-/

@[expose] public section

open scoped CompactlySupported ENNReal InnerProductSpace Topology
open Filter MeasureTheory TopologicalSpace

namespace VonNeumannAlgebra

section TomitaCenterComm

variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

private lemma comm_realOrthProj_of_sa_invariant {z : K →L[ℂ] K} (hz_sa : IsSelfAdjoint z)
    (S : Submodule ℝ K) (hS : IsClosed (S : Set K)) (hinv : ∀ v ∈ S, z v ∈ S) (x : K) :
    z (realOrthProj S hS x) = realOrthProj S hS (z x) := by
  have hz_px : z (realOrthProj S hS x) ∈ S := hinv _ (realOrthProj_mem S hS x)
  have horth : ∀ η ∈ S, (⟪η, z (x - realOrthProj S hS x)⟫_ℂ).re = 0 := fun η hη ↦ by
    have hadj : ContinuousLinearMap.adjoint z = z := by
      rw [← ContinuousLinearMap.star_eq_adjoint, hz_sa.star_eq]
    rw [← ContinuousLinearMap.adjoint_inner_left, hadj, inner_sub_right, Complex.sub_re]
    have h1 : (⟪z η, realOrthProj S hS x⟫_ℂ).re = (⟪z η, x⟫_ℂ).re := by
      conv_rhs =>
        rw [← realOrthProj_eq_self hS (hinv η hη), realOrthProj_re_inner]
    rw [h1, sub_self]
  have hzero : realOrthProj S hS (z (x - realOrthProj S hS x)) = 0 :=
    (realOrthProj_eq_zero_iff S hS _).mpr horth
  have hsplit : z x = z (realOrthProj S hS x) + z (x - realOrthProj S hS x) := by
    rw [← map_add, add_sub_cancel]
  conv_rhs => rw [hsplit, map_add, realOrthProj_eq_self hS hz_px, hzero, add_zero]

private lemma comm_tomitaRealSubspace_of_central {M : VonNeumannAlgebra K} {Ω : K}
    {z : K →L[ℂ] K} (hz_M : z ∈ M) (hz_comm : z ∈ M.commutant) (hz_sa : IsSelfAdjoint z)
    {v : K} (hv : v ∈ tomitaRealSubspace M Ω) :
    z v ∈ tomitaRealSubspace M Ω := by
  let S₀ : Submodule ℝ K :=
    Submodule.span ℝ {w : K | ∃ a ∈ M, IsSelfAdjoint a ∧ w = a Ω}
  have hmem : ∀ w ∈ S₀, z w ∈ (tomitaRealSubspace M Ω : Set K) := fun w hw ↦ by
    induction hw using Submodule.span_induction with
    | mem _ hx =>
        rcases hx with ⟨a, haM, ha_sa, rfl⟩
        refine mem_tomitaRealSubspace_of_sa (M.mul_mem hz_M haM) ?_
        rw [IsSelfAdjoint, star_mul, hz_sa.star_eq, ha_sa.star_eq]
        exact mem_commutant_iff.mp hz_comm a haM
    | zero => rw [map_zero]; exact (tomitaRealSubspace M Ω).zero_mem
    | add _ _ _ _ hx hy => rw [map_add]; exact (tomitaRealSubspace M Ω).add_mem hx hy
    | smul c w _ hx =>
        rw [← algebraMap_smul ℂ c w, map_smul, algebraMap_smul]
        exact (tomitaRealSubspace M Ω).smul_mem c hx
  have hcl : z '' (S₀ : Set K) ⊆ (tomitaRealSubspace M Ω : Set K) := by
    rintro _ ⟨w, hw, rfl⟩; exact hmem w hw
  have hzv : z v ∈ closure (z '' (S₀ : Set K)) :=
    map_mem_closure z.continuous hv fun _ h ↦ Set.mem_image_of_mem z h
  exact (isClosed_tomitaRealSubspace M Ω).closure_eq.subset (closure_mono hcl hzv)

lemma central_comm_tomitaH (M : VonNeumannAlgebra K) (Ω : K)
    (hΩ_cyc : M.IsCyclicVector Ω) (hΩ_sep : M.commutant.IsCyclicVector Ω)
    {z : K →L[ℂ] K} (hz_M : z ∈ M) (hz_comm : z ∈ M.commutant) (hz_sa : IsSelfAdjoint z) :
    z * tomitaH M Ω hΩ_cyc hΩ_sep = tomitaH M Ω hΩ_cyc hΩ_sep * z := by
  have hz_P : ∀ x, z (tomitaP M Ω x) = tomitaP M Ω (z x) :=
    comm_realOrthProj_of_sa_invariant hz_sa _ (isClosed_tomitaRealSubspace M Ω)
      fun _ hv ↦ comm_tomitaRealSubspace_of_central hz_M hz_comm hz_sa hv
  have hz_M' : z ∈ M.commutant.commutant := by rwa [M.commutant_commutant]
  have hz_Q : ∀ x, z (tomitaQ M Ω x) = tomitaQ M Ω (z x) :=
    comm_realOrthProj_of_sa_invariant hz_sa _ (isClosed_tomitaRealSubspace M.commutant Ω)
      fun _ hv ↦ comm_tomitaRealSubspace_of_central hz_comm hz_M' hz_sa hv
  ext x
  simp only [mul_apply_eq_comp, tomitaH_apply, map_sub, map_add, hz_P, hz_Q]

lemma central_comm_tomitaDeltaPow (M : VonNeumannAlgebra K) (Ω : K)
    (hΩ_cyc : M.IsCyclicVector Ω) (hΩ_sep : M.commutant.IsCyclicVector Ω)
    {z : K →L[ℂ] K} (hz_M : z ∈ M) (hz_comm : z ∈ M.commutant) (hz_sa : IsSelfAdjoint z)
    (t : ℝ) :
    z * tomitaDeltaPow M Ω hΩ_cyc hΩ_sep t =
      tomitaDeltaPow M Ω hΩ_cyc hΩ_sep t * z := by
  have _ : IsStarNormal (tomitaH M Ω hΩ_cyc hΩ_sep) :=
    (tomitaH_isSelfAdjoint M Ω hΩ_cyc hΩ_sep).isStarNormal
  have hcomm : Commute z (tomitaH M Ω hΩ_cyc hΩ_sep) :=
    central_comm_tomitaH M Ω hΩ_cyc hΩ_sep hz_M hz_comm hz_sa
  have hspec :=
    ((tomitaH M Ω hΩ_cyc hΩ_sep).forall_commute_borelCalculus_iff z).mpr hcomm
      (tomitaDeltaPowSym M Ω hΩ_cyc hΩ_sep t)
  exact hspec.eq

end TomitaCenterComm

section FiberOperatorDisint

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [SeparableSpace H] {N : VonNeumannAlgebra H}

/-- Normalized fiber matrix associated to an operator `T : H →L[ℂ] H` commuting with `sk.z`:
represents `(‖T‖ + 1)⁻¹ • T` on `fiberSubspace sk x`. -/
noncomputable def fiberOpNormMatrix (sk : CountableSkeleton H N) (T : H →L[ℂ] H)
    (x : CantorSpace) (m n : ℕ) : ℂ :=
  ((‖T‖ + 1 : ℝ)⁻¹ : ℂ) *
    fiberDensity sk.z sk.hz_proj sk.hz_comm (skMeasure sk) (T (sk.v₀ m)) (sk.v₀ n) x

lemma measurable_fiberOpNormMatrix (sk : CountableSkeleton H N) (T : H →L[ℂ] H) (m n : ℕ) :
    Measurable (fun x ↦ fiberOpNormMatrix sk T x m n) :=
  measurable_const.mul (measurable_fiberDensity ..)

lemma fiberDensity_finset_sum_right (sk : CountableSkeleton H N)
    (s : Finset ℕ) (g : ℕ → ℂ) (w : H) :
    (fun x ↦ ∑ n ∈ s, g n *
      fiberDensity sk.z sk.hz_proj sk.hz_comm (skMeasure sk) w (sk.v₀ n) x) =ᵐ[skMeasure sk]
      fiberDensity sk.z sk.hz_proj sk.hz_comm (skMeasure sk) w
        (∑ n ∈ s, g n • sk.v₀ n) := by
  classical
  have : IsFiniteMeasure (domMeasure sk.z sk.hz_proj sk.hz_comm) := isFiniteMeasure_skMeasure sk
  induction s using Finset.induction with
  | empty =>
      simp only [Finset.sum_empty]
      have hac1 := cantorMeasure_ac_domMeasure sk.z sk.hz_proj sk.hz_comm w
      have hac2 := cantorMeasure_ac_domMeasure sk.z sk.hz_proj sk.hz_comm (0 : H)
      have hsm := fiberDensity_smul_right sk.z sk.hz_proj sk.hz_comm (0 : ℂ) hac1 hac2
      filter_upwards [hsm] with x hx
      rw [zero_smul, zero_mul] at hx
      exact hx.symm
  | @insert n s hn ih =>
      simp only [Finset.sum_insert hn]
      have hac1 := cantorMeasure_ac_domMeasure sk.z sk.hz_proj sk.hz_comm w
      have hac2 := cantorMeasure_ac_domMeasure sk.z sk.hz_proj sk.hz_comm (g n • sk.v₀ n)
      have hac3 := cantorMeasure_ac_domMeasure sk.z sk.hz_proj sk.hz_comm
        (∑ i ∈ s, g i • sk.v₀ i)
      have hac2' := cantorMeasure_ac_domMeasure sk.z sk.hz_proj sk.hz_comm (sk.v₀ n)
      have hadd := fiberDensity_add_right sk.z sk.hz_proj sk.hz_comm hac1 hac2 hac3
      have hsm := fiberDensity_smul_right sk.z sk.hz_proj sk.hz_comm (g n) hac1 hac2'
      filter_upwards [ih, hadd, hsm] with x hih ha hs
      rw [skMeasure_def] at hih
      change g n * fiberDensity sk.z sk.hz_proj sk.hz_comm
          (domMeasure sk.z sk.hz_proj sk.hz_comm) w (sk.v₀ n) x +
        ∑ i ∈ s, g i * fiberDensity sk.z sk.hz_proj sk.hz_comm
          (domMeasure sk.z sk.hz_proj sk.hz_comm) w (sk.v₀ i) x =
        fiberDensity sk.z sk.hz_proj sk.hz_comm
          (domMeasure sk.z sk.hz_proj sk.hz_comm) w
          (g n • sk.v₀ n + ∑ i ∈ s, g i • sk.v₀ i) x
      rw [ha, hs, hih]

private lemma fiberDensity_finset_sum_left (sk : CountableSkeleton H N)
    (s : Finset ℕ) (f : ℕ → ℂ) (u : ℕ → H) (v : H) :
    (fun x ↦ ∑ m ∈ s, star (f m) *
      fiberDensity sk.z sk.hz_proj sk.hz_comm (skMeasure sk) (u m) v x) =ᵐ[skMeasure sk]
      fiberDensity sk.z sk.hz_proj sk.hz_comm (skMeasure sk)
        (∑ m ∈ s, f m • u m) v := by
  classical
  have : IsFiniteMeasure (domMeasure sk.z sk.hz_proj sk.hz_comm) := isFiniteMeasure_skMeasure sk
  induction s using Finset.induction with
  | empty =>
      simp only [Finset.sum_empty]
      have hac1 := cantorMeasure_ac_domMeasure sk.z sk.hz_proj sk.hz_comm (0 : H)
      have hac2 := cantorMeasure_ac_domMeasure sk.z sk.hz_proj sk.hz_comm v
      have hsm := fiberDensity_smul_left sk.z sk.hz_proj sk.hz_comm (0 : ℂ) hac1 hac2
      filter_upwards [hsm] with x hx
      rw [zero_smul, star_zero, zero_mul] at hx
      exact hx.symm
  | @insert m s hm ih =>
      simp only [Finset.sum_insert hm]
      have hac1 := cantorMeasure_ac_domMeasure sk.z sk.hz_proj sk.hz_comm (f m • u m)
      have hac2 := cantorMeasure_ac_domMeasure sk.z sk.hz_proj sk.hz_comm
        (∑ i ∈ s, f i • u i)
      have hac3 := cantorMeasure_ac_domMeasure sk.z sk.hz_proj sk.hz_comm v
      have hac1' := cantorMeasure_ac_domMeasure sk.z sk.hz_proj sk.hz_comm (u m)
      have hadd := fiberDensity_add_left sk.z sk.hz_proj sk.hz_comm hac1 hac2 hac3
      have hsm := fiberDensity_smul_left sk.z sk.hz_proj sk.hz_comm (f m) hac1' hac3
      filter_upwards [ih, hadd, hsm] with x hih ha hs
      rw [skMeasure_def] at hih
      change star (f m) * fiberDensity sk.z sk.hz_proj sk.hz_comm
          (domMeasure sk.z sk.hz_proj sk.hz_comm) (u m) v x +
        ∑ i ∈ s, star (f i) * fiberDensity sk.z sk.hz_proj sk.hz_comm
          (domMeasure sk.z sk.hz_proj sk.hz_comm) (u i) v x =
        fiberDensity sk.z sk.hz_proj sk.hz_comm
          (domMeasure sk.z sk.hz_proj sk.hz_comm) (f m • u m + ∑ i ∈ s, f i • u i) v x
      rw [ha, hs, hih]

lemma countable_finsupp_rat' : Countable (ℕ →₀ ℚ × ℚ) := by
  refine Function.Injective.countable
    (f := fun f : ℕ →₀ ℚ × ℚ ↦ (f.support.sort (· ≤ ·)).map fun n ↦ (n, f n)) ?_
  intro f g hfg
  dsimp only at hfg
  have hmem : ∀ n : ℕ,
      (n ∈ f.support → f n = g n) ∧ (n ∈ g.support → g n = f n) := fun n ↦ by
    refine ⟨fun hn ↦ ?_, fun hn ↦ ?_⟩
    · have h1 : (n, f n) ∈ (f.support.sort (· ≤ ·)).map fun k ↦ (k, f k) :=
        List.mem_map.mpr ⟨n, (Finset.mem_sort (· ≤ ·)).mpr hn, rfl⟩
      rw [hfg] at h1
      obtain ⟨k, _, hk⟩ := List.mem_map.mp h1
      obtain ⟨rfl, hval⟩ := Prod.mk.inj hk
      exact hval.symm
    · have h1 : (n, g n) ∈ (g.support.sort (· ≤ ·)).map fun k ↦ (k, g k) :=
        List.mem_map.mpr ⟨n, (Finset.mem_sort (· ≤ ·)).mpr hn, rfl⟩
      rw [← hfg] at h1
      obtain ⟨k, _, hk⟩ := List.mem_map.mp h1
      obtain ⟨rfl, hval⟩ := Prod.mk.inj hk
      exact hval.symm
  ext n
  · by_cases hnf : n ∈ f.support
    · exact congrArg Prod.fst ((hmem n).1 hnf)
    · by_cases hng : n ∈ g.support
      · exact congrArg Prod.fst ((hmem n).2 hng).symm
      · simp [Finsupp.notMem_support_iff.mp hnf, Finsupp.notMem_support_iff.mp hng]
  · by_cases hnf : n ∈ f.support
    · exact congrArg Prod.snd ((hmem n).1 hnf)
    · by_cases hng : n ∈ g.support
      · exact congrArg Prod.snd ((hmem n).2 hng).symm
      · simp [Finsupp.notMem_support_iff.mp hnf, Finsupp.notMem_support_iff.mp hng]

lemma gramForm_fiberOpNormMatrix_ae (sk : CountableSkeleton H N) (T : H →L[ℂ] H)
    (hT_comm : ∀ k, T * sk.z k = sk.z k * T) :
    ∀ᵐ x ∂skMeasure sk,
      (∀ f g : ℕ →₀ ℚ × ℚ,
        ‖gramForm (fiberOpNormMatrix sk T x) (ratToComplexFinsupp f)
          (ratToComplexFinsupp g)‖ ^ 2 ≤
          (gramForm (fiberKernel sk x) (ratToComplexFinsupp f)
            (ratToComplexFinsupp f)).re *
          (gramForm (fiberKernel sk x) (ratToComplexFinsupp g)
            (ratToComplexFinsupp g)).re) := by
  let μ := skMeasure sk
  have _ : IsFiniteMeasure (domMeasure sk.z sk.hz_proj sk.hz_comm) :=
    isFiniteMeasure_skMeasure sk
  have _ : IsFiniteMeasure μ := isFiniteMeasure_skMeasure sk
  let c₀ : ℝ := (‖T‖ + 1)⁻¹
  have hc₀_pos : 0 < c₀ := by positivity
  have hc₀_T : c₀ * ‖T‖ ≤ 1 := by
    dsimp only [c₀]
    rw [inv_mul_le_one₀ (by positivity)]
    linarith
  have hsingle : ∀ (f g : ℕ →₀ ℚ × ℚ),
      ∀ᵐ x ∂μ,
        ‖gramForm (fiberOpNormMatrix sk T x) (ratToComplexFinsupp f)
          (ratToComplexFinsupp g)‖ ^ 2 ≤
          (gramForm (fiberKernel sk x) (ratToComplexFinsupp f)
            (ratToComplexFinsupp f)).re *
          (gramForm (fiberKernel sk x) (ratToComplexFinsupp g)
            (ratToComplexFinsupp g)).re := fun f g ↦ by
    let fc := ratToComplexFinsupp f
    let gc := ratToComplexFinsupp g
    let u := skSpanVec sk fc
    let v := skSpanVec sk gc
    let Tu : H := (c₀ : ℂ) • T u
    have hTu_comm : ∀ E : Set CantorSpace, ∀ hE : MeasurableSet E,
        cantorProj sk hE Tu = (c₀ : ℂ) • T (cantorProj sk hE u) := fun E hE ↦ by
      have hT_cp := cantorProj_comm_of_comm_z sk hE T hT_comm
      dsimp only [Tu]
      rw [map_smul]
      congr 1
      exact congrArg (fun S : H →L[ℂ] H ↦ S u) hT_cp.symm
    have hLHS_ae :
        (fun x ↦ gramForm (fiberOpNormMatrix sk T x) fc gc) =ᵐ[μ]
          fiberDensity sk.z sk.hz_proj sk.hz_comm μ Tu v := by
      have hpair : ∀ m n : ℕ,
          (fun x ↦ fiberOpNormMatrix sk T x m n) =ᵐ[μ]
            fiberDensity sk.z sk.hz_proj sk.hz_comm μ
              ((c₀ : ℂ) • T (sk.v₀ m)) (sk.v₀ n) :=
        fun m n ↦ by
        have hac1 := cantorMeasure_ac_domMeasure sk.z sk.hz_proj sk.hz_comm (T (sk.v₀ m))
        have hac2 := cantorMeasure_ac_domMeasure sk.z sk.hz_proj sk.hz_comm (sk.v₀ n)
        have hsm := fiberDensity_smul_left sk.z sk.hz_proj sk.hz_comm (c₀ : ℂ) hac1 hac2
        filter_upwards [hsm] with x hx
        change ((‖T‖ + 1 : ℝ)⁻¹ : ℂ) *
            fiberDensity sk.z sk.hz_proj sk.hz_comm
              (domMeasure sk.z sk.hz_proj sk.hz_comm) (T (sk.v₀ m)) (sk.v₀ n) x =
          fiberDensity sk.z sk.hz_proj sk.hz_comm
            (domMeasure sk.z sk.hz_proj sk.hz_comm) ((c₀ : ℂ) • T (sk.v₀ m)) (sk.v₀ n) x
        have hconj : star (c₀ : ℂ) = (c₀ : ℂ) := by
          rw [Complex.star_def, Complex.conj_ofReal]
        rw [hx, hconj]
        simp only [c₀, Complex.ofReal_inv]
      have hall : ∀ᵐ x ∂μ, ∀ m ∈ fc.support, ∀ n ∈ gc.support,
          fiberOpNormMatrix sk T x m n =
            fiberDensity sk.z sk.hz_proj sk.hz_comm μ
              ((c₀ : ℂ) • T (sk.v₀ m)) (sk.v₀ n) x := by
        have h_ae : ∀ p : ℕ × ℕ, ∀ᵐ x ∂μ,
            fiberOpNormMatrix sk T x p.1 p.2 =
              fiberDensity sk.z sk.hz_proj sk.hz_comm μ
                ((c₀ : ℂ) • T (sk.v₀ p.1)) (sk.v₀ p.2) x :=
          fun p ↦ hpair p.1 p.2
        filter_upwards [ae_all_iff.mpr h_ae] with x hx m _ n _
        exact hx (m, n)
      have hTu_eq : Tu = ∑ m ∈ fc.support, fc m • ((c₀ : ℂ) • T (sk.v₀ m)) := by
        dsimp only [Tu, u]; rw [skSpanVec_def]
        rw [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, Finset.smul_sum]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [map_smul, smul_comm]
      have hv_eq : v = ∑ n ∈ gc.support, gc n • sk.v₀ n := by
        dsimp only [v]; rw [skSpanVec_def]
        rw [Finsupp.linearCombination_apply, Finsupp.sum]
      have hleft_step : ∀ m : ℕ,
          (fun x ↦ ∑ n ∈ gc.support, gc n *
            fiberDensity sk.z sk.hz_proj sk.hz_comm μ
              ((c₀ : ℂ) • T (sk.v₀ m)) (sk.v₀ n) x) =ᵐ[μ]
            fiberDensity sk.z sk.hz_proj sk.hz_comm μ ((c₀ : ℂ) • T (sk.v₀ m)) v := by
        intro m
        rw [hv_eq]
        exact fiberDensity_finset_sum_right sk gc.support gc ((c₀ : ℂ) • T (sk.v₀ m))
      have houter :
          (fun x ↦ ∑ m ∈ fc.support, star (fc m) *
            fiberDensity sk.z sk.hz_proj sk.hz_comm μ
              ((c₀ : ℂ) • T (sk.v₀ m)) v x) =ᵐ[μ]
            fiberDensity sk.z sk.hz_proj sk.hz_comm μ Tu v := by
        rw [hTu_eq]
        exact fiberDensity_finset_sum_left sk fc.support fc
          (fun m ↦ (c₀ : ℂ) • T (sk.v₀ m)) v
      have hswap : ∀ᵐ x ∂μ, ∀ m ∈ fc.support,
          (∑ n ∈ gc.support, gc n *
            fiberDensity sk.z sk.hz_proj sk.hz_comm μ
              ((c₀ : ℂ) • T (sk.v₀ m)) (sk.v₀ n) x) =
            fiberDensity sk.z sk.hz_proj sk.hz_comm μ ((c₀ : ℂ) • T (sk.v₀ m)) v x := by
        filter_upwards [ae_all_iff.mpr hleft_step] with x hx m _
        exact hx m
      filter_upwards [hall, hswap, houter] with x hx1 hx2 hx3
      rw [← hx3]
      rw [gramForm_def]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      rw [← hx2 m hm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      rw [hx1 m hm n hn]
      ring
    have hRHS_f := fiberDensity_skSpanVec sk fc fc
    have hRHS_g := fiberDensity_skSpanVec sk gc gc
    have hTu_ac := cantorMeasure_ac_domMeasure sk.z sk.hz_proj sk.hz_comm Tu
    have hv_ac := cantorMeasure_ac_domMeasure sk.z sk.hz_proj sk.hz_comm v
    have hu_ac := cantorMeasure_ac_domMeasure sk.z sk.hz_proj sk.hz_comm u
    have hcs_dens := fiberDensity_norm_sq_le sk.z sk.hz_proj sk.hz_comm hTu_ac hv_ac
    have hTu_self :
        (fun x ↦ (fiberDensity sk.z sk.hz_proj sk.hz_comm μ Tu Tu x).re) ≤ᵐ[μ]
          (fun x ↦ (fiberDensity sk.z sk.hz_proj sk.hz_comm μ u u x).re) := by
      have hnonneg : ∀ᵐ x ∂μ,
          0 ≤ (fiberDensity sk.z sk.hz_proj sk.hz_comm μ u u x).re -
            (fiberDensity sk.z sk.hz_proj sk.hz_comm μ Tu Tu x).re := by
        have hint_diff : Integrable
            (fun x ↦ (fiberDensity sk.z sk.hz_proj sk.hz_comm μ u u x).re -
              (fiberDensity sk.z sk.hz_proj sk.hz_comm μ Tu Tu x).re) μ :=
          (Complex.reCLM.integrable_comp
            (integrable_fiberDensity sk.z sk.hz_proj sk.hz_comm hu_ac hu_ac)).sub
            (Complex.reCLM.integrable_comp
              (integrable_fiberDensity sk.z sk.hz_proj sk.hz_comm hTu_ac hTu_ac))
        refine ae_nonneg_of_forall_setIntegral_nonneg hint_diff fun E hE _ ↦ ?_
        have hint1 : Integrable (fun x ↦ (fiberDensity sk.z sk.hz_proj sk.hz_comm μ u u x).re)
            (μ.restrict E) :=
          (Complex.reCLM.integrable_comp
            (integrable_fiberDensity sk.z sk.hz_proj sk.hz_comm hu_ac hu_ac)).integrableOn
        have hint2 : Integrable (fun x ↦ (fiberDensity sk.z sk.hz_proj sk.hz_comm μ Tu Tu x).re)
            (μ.restrict E) :=
          (Complex.reCLM.integrable_comp
            (integrable_fiberDensity sk.z sk.hz_proj sk.hz_comm hTu_ac hTu_ac)).integrableOn
        rw [integral_sub hint1 hint2]
        have h_u_int : ∫ x in E, (fiberDensity sk.z sk.hz_proj sk.hz_comm μ u u x).re ∂μ =
            ‖cantorProj sk hE u‖ ^ 2 := by
          have hae := fiberDensity_self_eq sk.z sk.hz_proj sk.hz_comm hu_ac
          dsimp only [μ]; rw [skMeasure_def]
          rw [setIntegral_congr_ae hE (hae.mono fun x hx _ ↦ by
            have := congrArg Complex.re hx; simpa using this)]
          exact (norm_sq_cantorProj sk hE u).symm
        have h_Tu_int : ∫ x in E, (fiberDensity sk.z sk.hz_proj sk.hz_comm μ Tu Tu x).re ∂μ =
            ‖cantorProj sk hE Tu‖ ^ 2 := by
          have hae := fiberDensity_self_eq sk.z sk.hz_proj sk.hz_comm hTu_ac
          dsimp only [μ]; rw [skMeasure_def]
          rw [setIntegral_congr_ae hE (hae.mono fun x hx _ ↦ by
            have := congrArg Complex.re hx; simpa using this)]
          exact (norm_sq_cantorProj sk hE Tu).symm
        rw [h_u_int, h_Tu_int, sub_nonneg, hTu_comm E hE]
        have hle : ‖(c₀ : ℂ) • T (cantorProj sk hE u)‖ ≤ ‖cantorProj sk hE u‖ := by
          rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hc₀_pos.le]
          calc c₀ * ‖T (cantorProj sk hE u)‖
              ≤ c₀ * (‖T‖ * ‖cantorProj sk hE u‖) := by
                gcongr; exact T.le_opNorm _
            _ = (c₀ * ‖T‖) * ‖cantorProj sk hE u‖ := by ring
            _ ≤ 1 * ‖cantorProj sk hE u‖ := by gcongr
            _ = ‖cantorProj sk hE u‖ := one_mul _
        exact sq_le_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mpr hle
      filter_upwards [hnonneg] with x hx
      exact sub_nonneg.mp hx
    have hre_Tu := fiberDensity_self_eq sk.z sk.hz_proj sk.hz_comm hTu_ac
    have hre_u := fiberDensity_self_eq sk.z sk.hz_proj sk.hz_comm hu_ac
    have hre_v := fiberDensity_self_eq sk.z sk.hz_proj sk.hz_comm hv_ac
    filter_upwards [hLHS_ae, hRHS_f, hRHS_g, hcs_dens, hTu_self, hre_Tu, hre_v] with
        x hxL hRf hRg hcs hTu_le hRTu hRv
    rw [hxL, ← hRf, ← hRg]
    have hRTu_re : cantorRealDensity sk.z sk.hz_proj sk.hz_comm
          (domMeasure sk.z sk.hz_proj sk.hz_comm) Tu x =
        (fiberDensity sk.z sk.hz_proj sk.hz_comm μ Tu Tu x).re := by
      have := congrArg Complex.re hRTu
      simpa [μ, skMeasure_def] using this.symm
    have hRv_re : cantorRealDensity sk.z sk.hz_proj sk.hz_comm
          (domMeasure sk.z sk.hz_proj sk.hz_comm) v x =
        (fiberDensity sk.z sk.hz_proj sk.hz_comm μ v v x).re := by
      have := congrArg Complex.re hRv
      simpa [μ, skMeasure_def] using this.symm
    have hnn2 : 0 ≤ (fiberDensity sk.z sk.hz_proj sk.hz_comm μ v v x).re := by
      rw [← hRv_re]
      exact cantorRealDensity_nonneg sk.z sk.hz_proj sk.hz_comm
        (domMeasure sk.z sk.hz_proj sk.hz_comm) v x
    rw [hRTu_re, hRv_re] at hcs
    exact hcs.trans (mul_le_mul_of_nonneg_right hTu_le hnn2)
  have _ : Countable (ℕ →₀ ℚ × ℚ) := countable_finsupp_rat'
  have _ : Countable ((ℕ →₀ ℚ × ℚ) × (ℕ →₀ ℚ × ℚ)) := inferInstance
  have hpair_all : ∀ᵐ x ∂μ, ∀ p : (ℕ →₀ ℚ × ℚ) × (ℕ →₀ ℚ × ℚ),
      ‖gramForm (fiberOpNormMatrix sk T x) (ratToComplexFinsupp p.1)
        (ratToComplexFinsupp p.2)‖ ^ 2 ≤
        (gramForm (fiberKernel sk x) (ratToComplexFinsupp p.1)
          (ratToComplexFinsupp p.1)).re *
        (gramForm (fiberKernel sk x) (ratToComplexFinsupp p.2)
          (ratToComplexFinsupp p.2)).re :=
    ae_all_iff.mpr fun p ↦ hsingle p.1 p.2
  filter_upwards [hpair_all] with x hx f g
  exact hx (f, g)

private lemma gramForm_add_left_any (c : ℕ → ℕ → ℂ) (f₁ f₂ g : ℕ →₀ ℂ) :
    gramForm c (f₁ + f₂) g = gramForm c f₁ g + gramForm c f₂ g := by
  simp_rw [gramForm_def]
  classical
  have hL :
      ∑ m ∈ (f₁ + f₂).support, ∑ n ∈ g.support, star ((f₁ + f₂) m) * g n * c m n =
      ∑ m ∈ f₁.support ∪ f₂.support,
        ∑ n ∈ g.support, star ((f₁ + f₂) m) * g n * c m n :=
    Finset.sum_subset Finsupp.support_add fun m _ hm ↦ by
      simp [Finsupp.notMem_support_iff.mp hm]
  have h1 : ∑ m ∈ f₁.support, ∑ n ∈ g.support, star (f₁ m) * g n * c m n =
      ∑ m ∈ f₁.support ∪ f₂.support, ∑ n ∈ g.support, star (f₁ m) * g n * c m n :=
    Finset.sum_subset Finset.subset_union_left fun m _ hm ↦ by
      simp [Finsupp.notMem_support_iff.mp hm]
  have h2 : ∑ m ∈ f₂.support, ∑ n ∈ g.support, star (f₂ m) * g n * c m n =
      ∑ m ∈ f₁.support ∪ f₂.support, ∑ n ∈ g.support, star (f₂ m) * g n * c m n :=
    Finset.sum_subset Finset.subset_union_right fun m _ hm ↦ by
      simp [Finsupp.notMem_support_iff.mp hm]
  rw [hL, h1, h2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  simp [add_apply, star_add, add_mul]

private lemma gramForm_sub_left_any (c : ℕ → ℕ → ℂ) (f₁ f₂ g : ℕ →₀ ℂ) :
    gramForm c (f₁ - f₂) g = gramForm c f₁ g - gramForm c f₂ g := by
  have h := gramForm_add_left_any c (f₁ - f₂) f₂ g
  rw [sub_add_cancel] at h
  exact eq_sub_of_add_eq h.symm

private lemma gramForm_smul_left_any (c : ℕ → ℕ → ℂ) (r : ℂ) (f g : ℕ →₀ ℂ) :
    gramForm c (r • f) g = star r * gramForm c f g := by
  simp_rw [gramForm_def]
  have hL : ∑ m ∈ (r • f).support, ∑ n ∈ g.support, star ((r • f) m) * g n * c m n =
      ∑ m ∈ f.support, ∑ n ∈ g.support, star ((r • f) m) * g n * c m n :=
    Finset.sum_subset (Finsupp.support_smul) fun m _ hm ↦ by
      simp [Finsupp.notMem_support_iff.mp hm]
  rw [hL, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, star_mul']
  ring

private lemma gramForm_cs_of_cond1' {sk : CountableSkeleton H N} {x : CantorSpace}
    (hgood : GoodFiber sk x) {c : ℕ → ℕ → ℂ}
    (h1 : ∀ f g : ℕ →₀ ℚ × ℚ,
      ‖gramForm c (ratToComplexFinsupp f) (ratToComplexFinsupp g)‖ ^ 2 ≤
        (gramForm (fiberKernel sk x) (ratToComplexFinsupp f)
          (ratToComplexFinsupp f)).re *
        (gramForm (fiberKernel sk x) (ratToComplexFinsupp g)
          (ratToComplexFinsupp g)).re)
    (f g : ℕ →₀ ℂ) :
    ‖gramForm c f g‖ ≤ ‖fiberSpanVec sk x f‖ * ‖fiberSpanVec sk x g‖ := by
  have htL := (continuous_norm.pow 2).continuousAt.tendsto.comp
    (gramForm_approxRatFinsupp_tendsto c f g)
  have htR1 := Complex.continuous_re.continuousAt.tendsto.comp
    (gramForm_approxRatFinsupp_tendsto (fiberKernel sk x) f f)
  have htR2 := Complex.continuous_re.continuousAt.tendsto.comp
    (gramForm_approxRatFinsupp_tendsto (fiberKernel sk x) g g)
  have hsq : ‖gramForm c f g‖ ^ 2 ≤
      (gramForm (fiberKernel sk x) f f).re * (gramForm (fiberKernel sk x) g g).re :=
    le_of_tendsto_of_tendsto htL (htR1.mul htR2)
      (Eventually.of_forall fun k ↦ h1 (approxRatFinsupp f k) (approxRatFinsupp g k))
  have hf_norm : (gramForm (fiberKernel sk x) f f).re = ‖fiberSpanVec sk x f‖ ^ 2 := by
    change _ = ‖fiberSpanMap sk x f‖ ^ 2
    exact (norm_sq_fiberSpanMap hgood f).symm
  have hg_norm : (gramForm (fiberKernel sk x) g g).re = ‖fiberSpanVec sk x g‖ ^ 2 := by
    change _ = ‖fiberSpanMap sk x g‖ ^ 2
    exact (norm_sq_fiberSpanMap hgood g).symm
  rw [hf_norm, hg_norm, ← mul_pow] at hsq
  exact le_of_sq_le_sq hsq (mul_nonneg (norm_nonneg _) (norm_nonneg _))

private lemma fiberCentralDual_apply_spanVec' {sk : CountableSkeleton H N} {x : CantorSpace}
    (hgood : GoodFiber sk x) {c : ℕ → ℕ → ℂ}
    (h1 : ∀ f g : ℕ →₀ ℚ × ℚ,
      ‖gramForm c (ratToComplexFinsupp f) (ratToComplexFinsupp g)‖ ^ 2 ≤
        (gramForm (fiberKernel sk x) (ratToComplexFinsupp f)
          (ratToComplexFinsupp f)).re *
        (gramForm (fiberKernel sk x) (ratToComplexFinsupp g)
          (ratToComplexFinsupp g)).re)
    (f g : ℕ →₀ ℂ) :
    fiberCentralDual hgood h1 f (fiberSpanVec sk x g) = gramForm c f g := by
  let u : fiberDenseSubmodule sk x :=
    ⟨fiberSpanVec sk x g, fiberSpanMap_mem_fiberFinSpan sk x g⟩
  have hui : IsUniformInducing (fiberDenseSubmodule sk x).subtypeL :=
    Isometry.isUniformInducing fun _ _ ↦ rfl
  have hsub : fiberSpanVec sk x (fiberSubWitness sk x u - g) = 0 := by
    ext1
    change fiberSpanMap sk x (fiberSubWitness sk x u - g) = 0
    rw [map_sub, fiberSpanMap_fiberSubWitness]
    change (fiberSpanMap sk x g) - fiberSpanMap sk x g = 0
    exact sub_self _
  have hbd := gramForm_cs_of_cond1' hgood h1 f (fiberSubWitness sk x u - g)
  rw [hsub, norm_zero, mul_zero, norm_le_zero_iff, gramForm_sub_right, sub_eq_zero] at hbd
  rw [fiberCentralDual_def]
  change (fiberCentralDualPre hgood h1 f).extend (fiberDenseSubmodule sk x).subtypeL
    ((fiberDenseSubmodule sk x).subtypeL u) = _
  rw [ContinuousLinearMap.extend_eq _ (denseRange_fiberDenseSubmodule_subtype sk x) hui u]
  exact hbd

private lemma norm_fiberCentralDual_le' {sk : CountableSkeleton H N} {x : CantorSpace}
    (hgood : GoodFiber sk x) {c : ℕ → ℕ → ℂ}
    (h1 : ∀ f g : ℕ →₀ ℚ × ℚ,
      ‖gramForm c (ratToComplexFinsupp f) (ratToComplexFinsupp g)‖ ^ 2 ≤
        (gramForm (fiberKernel sk x) (ratToComplexFinsupp f)
          (ratToComplexFinsupp f)).re *
        (gramForm (fiberKernel sk x) (ratToComplexFinsupp g)
          (ratToComplexFinsupp g)).re)
    (f : ℕ →₀ ℂ) :
    ‖fiberCentralDual hgood h1 f‖ ≤ ‖fiberSpanVec sk x f‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun w ↦ ?_
  have hcont : Continuous fun v : fiberSubspace sk x ↦
      ‖fiberCentralDual hgood h1 f v‖ - ‖fiberSpanVec sk x f‖ * ‖v‖ :=
    ((fiberCentralDual hgood h1 f).continuous.norm).sub (continuous_const.mul continuous_norm)
  have hle0 : ∀ v : fiberSubspace sk x,
      ‖fiberCentralDual hgood h1 f v‖ -
        ‖fiberSpanVec sk x f‖ * ‖v‖ ≤ 0 := fun v ↦ by
    refine DenseRange.induction_on (denseRange_fiberDenseSubmodule_subtype sk x) v
      (isClosed_le hcont continuous_const) fun u ↦ ?_
    obtain ⟨g, hg⟩ := exists_fiberSpanMap_eq_of_mem_fiberFinSpan sk x u.property
    have hu_eq : (fiberDenseSubmodule sk x).subtypeL u = fiberSpanVec sk x g := by
      ext1; exact hg.symm
    rw [hu_eq, fiberCentralDual_apply_spanVec' hgood h1 f g]
    exact sub_nonpos.mpr (gramForm_cs_of_cond1' hgood h1 f g)
  exact sub_nonpos.mp (hle0 w)

/-- Bounded linear map on the dense finitary span subspace associated with a fiberwise
matrix `c` satisfying the Gram Cauchy-Schwarz bound `h1`. -/
noncomputable def fiberMatrixOpPre {sk : CountableSkeleton H N} {x : CantorSpace}
    (hgood : GoodFiber sk x) {c : ℕ → ℕ → ℂ}
    (h1 : ∀ f g : ℕ →₀ ℚ × ℚ,
      ‖gramForm c (ratToComplexFinsupp f) (ratToComplexFinsupp g)‖ ^ 2 ≤
        (gramForm (fiberKernel sk x) (ratToComplexFinsupp f)
          (ratToComplexFinsupp f)).re *
        (gramForm (fiberKernel sk x) (ratToComplexFinsupp g)
          (ratToComplexFinsupp g)).re) :
    fiberDenseSubmodule sk x →L[ℂ] fiberSubspace sk x :=
  let L : fiberDenseSubmodule sk x →ₗ[ℂ] fiberSubspace sk x :=
    { toFun := fun u ↦
        (InnerProductSpace.toDual ℂ (fiberSubspace sk x)).symm
          (fiberCentralDual hgood h1 (fiberSubWitness sk x u))
      map_add' := fun u₁ u₂ ↦ by
        apply (InnerProductSpace.toDual ℂ (fiberSubspace sk x)).injective
        ext w
        simp only [LinearIsometryEquiv.apply_symm_apply, map_add, add_apply]
        refine DenseRange.induction_on (denseRange_fiberDenseSubmodule_subtype sk x) w
          (isClosed_eq (fiberCentralDual hgood h1 _).continuous
            ((fiberCentralDual hgood h1 _).continuous.add
              (fiberCentralDual hgood h1 _).continuous)) fun v ↦ ?_
        obtain ⟨g, hg⟩ := exists_fiberSpanMap_eq_of_mem_fiberFinSpan sk x v.property
        have hv_eq : (fiberDenseSubmodule sk x).subtypeL v = fiberSpanVec sk x g := by
          ext1; exact hg.symm
        change (fiberCentralDual hgood h1 _) _ =
          (fiberCentralDual hgood h1 _) _ + (fiberCentralDual hgood h1 _) _
        rw [hv_eq, fiberCentralDual_apply_spanVec' hgood h1,
          fiberCentralDual_apply_spanVec' hgood h1, fiberCentralDual_apply_spanVec' hgood h1]
        have hsum : fiberSpanVec sk x (fiberSubWitness sk x (u₁ + u₂) -
            (fiberSubWitness sk x u₁ + fiberSubWitness sk x u₂)) = 0 := by
          ext1
          change fiberSpanMap sk x (fiberSubWitness sk x (u₁ + u₂) -
            (fiberSubWitness sk x u₁ + fiberSubWitness sk x u₂)) = 0
          rw [map_sub, map_add, fiberSpanMap_fiberSubWitness, fiberSpanMap_fiberSubWitness,
            fiberSpanMap_fiberSubWitness]
          simp [sub_self]
        have hbd := gramForm_cs_of_cond1' hgood h1
          (fiberSubWitness sk x (u₁ + u₂) -
            (fiberSubWitness sk x u₁ + fiberSubWitness sk x u₂)) g
        rw [hsum, norm_zero, zero_mul, norm_le_zero_iff] at hbd
        rw [gramForm_sub_left_any, gramForm_add_left_any, sub_eq_zero] at hbd
        exact hbd
      map_smul' := fun r u ↦ by
        apply (InnerProductSpace.toDual ℂ (fiberSubspace sk x)).injective
        ext w
        have hsymm : (InnerProductSpace.toDual ℂ (fiberSubspace sk x))
            (r • (InnerProductSpace.toDual ℂ (fiberSubspace sk x)).symm
              (fiberCentralDual hgood h1 (fiberSubWitness sk x u))) w =
            star r * fiberCentralDual hgood h1 (fiberSubWitness sk x u) w := by
          change ⟪r • (InnerProductSpace.toDual ℂ (fiberSubspace sk x)).symm
            (fiberCentralDual hgood h1 (fiberSubWitness sk x u)), w⟫_ℂ = _
          rw [inner_smul_left, InnerProductSpace.toDual_symm_apply]
          rfl
        simp only [LinearIsometryEquiv.apply_symm_apply, RingHom.id_apply]
        rw [hsymm]
        refine DenseRange.induction_on (denseRange_fiberDenseSubmodule_subtype sk x) w
          (isClosed_eq (fiberCentralDual hgood h1 _).continuous
            (continuous_const.mul (fiberCentralDual hgood h1 _).continuous)) fun v ↦ ?_
        obtain ⟨g, hg⟩ := exists_fiberSpanMap_eq_of_mem_fiberFinSpan sk x v.property
        have hv_eq : (fiberDenseSubmodule sk x).subtypeL v = fiberSpanVec sk x g := by
          ext1; exact hg.symm
        change (fiberCentralDual hgood h1 _) _ = star r * (fiberCentralDual hgood h1 _) _
        rw [hv_eq, fiberCentralDual_apply_spanVec' hgood h1,
          fiberCentralDual_apply_spanVec' hgood h1]
        have hsm : fiberSpanVec sk x (fiberSubWitness sk x (r • u) -
            r • fiberSubWitness sk x u) = 0 := by
          ext1
          change fiberSpanMap sk x (fiberSubWitness sk x (r • u) -
            r • fiberSubWitness sk x u) = 0
          rw [map_sub, map_smul, fiberSpanMap_fiberSubWitness, fiberSpanMap_fiberSubWitness]
          simp [sub_self]
        have hbd := gramForm_cs_of_cond1' hgood h1
          (fiberSubWitness sk x (r • u) - r • fiberSubWitness sk x u) g
        rw [hsm, norm_zero, zero_mul, norm_le_zero_iff] at hbd
        rw [gramForm_sub_left_any, gramForm_smul_left_any, sub_eq_zero] at hbd
        exact hbd }
  L.mkContinuous 1 fun u ↦ by
    rw [one_mul]
    change ‖(InnerProductSpace.toDual ℂ (fiberSubspace sk x)).symm
      (fiberCentralDual hgood h1 (fiberSubWitness sk x u))‖ ≤ ‖u‖
    rw [LinearIsometryEquiv.norm_map]
    have hnorm : ‖fiberSpanVec sk x (fiberSubWitness sk x u)‖ = ‖u‖ := by
      change ‖fiberSpanMap sk x (fiberSubWitness sk x u)‖ =
        ‖(u : lp (fun _ : ℕ ↦ ℂ) 2)‖
      rw [fiberSpanMap_fiberSubWitness]
    exact (norm_fiberCentralDual_le' hgood h1 _).trans_eq hnorm

/-- Bounded linear operator on `fiberSubspace sk x` defined by matrix `c`. -/
noncomputable def fiberMatrixOp {sk : CountableSkeleton H N} {x : CantorSpace}
    (hgood : GoodFiber sk x) {c : ℕ → ℕ → ℂ}
    (h1 : ∀ f g : ℕ →₀ ℚ × ℚ,
      ‖gramForm c (ratToComplexFinsupp f) (ratToComplexFinsupp g)‖ ^ 2 ≤
        (gramForm (fiberKernel sk x) (ratToComplexFinsupp f)
          (ratToComplexFinsupp f)).re *
        (gramForm (fiberKernel sk x) (ratToComplexFinsupp g)
          (ratToComplexFinsupp g)).re) :
    fiberSubspace sk x →L[ℂ] fiberSubspace sk x :=
  (fiberMatrixOpPre hgood h1).extend (fiberDenseSubmodule sk x).subtypeL

lemma inner_fiberMatrixOp_spanVec {sk : CountableSkeleton H N} {x : CantorSpace}
    (hgood : GoodFiber sk x) {c : ℕ → ℕ → ℂ}
    (h1 : ∀ f g : ℕ →₀ ℚ × ℚ,
      ‖gramForm c (ratToComplexFinsupp f) (ratToComplexFinsupp g)‖ ^ 2 ≤
        (gramForm (fiberKernel sk x) (ratToComplexFinsupp f)
          (ratToComplexFinsupp f)).re *
        (gramForm (fiberKernel sk x) (ratToComplexFinsupp g)
          (ratToComplexFinsupp g)).re)
    (f g : ℕ →₀ ℂ) :
    ⟪fiberMatrixOp hgood h1 (fiberSpanVec sk x f), fiberSpanVec sk x g⟫_ℂ =
      gramForm c f g := by
  let u : fiberDenseSubmodule sk x :=
    ⟨fiberSpanVec sk x f, fiberSpanMap_mem_fiberFinSpan sk x f⟩
  have hui : IsUniformInducing (fiberDenseSubmodule sk x).subtypeL :=
    Isometry.isUniformInducing fun _ _ ↦ rfl
  have hext : fiberMatrixOp hgood h1 (fiberSpanVec sk x f) =
      (InnerProductSpace.toDual ℂ (fiberSubspace sk x)).symm
        (fiberCentralDual hgood h1 (fiberSubWitness sk x u)) := by
    dsimp only [fiberMatrixOp]
    change (fiberMatrixOpPre hgood h1).extend (fiberDenseSubmodule sk x).subtypeL
      ((fiberDenseSubmodule sk x).subtypeL u) = _
    rw [ContinuousLinearMap.extend_eq _ (denseRange_fiberDenseSubmodule_subtype sk x) hui u]
    rfl
  rw [hext, InnerProductSpace.toDual_symm_apply, fiberCentralDual_apply_spanVec' hgood h1]
  have hsub : fiberSpanVec sk x (fiberSubWitness sk x u - f) = 0 := by
    ext1
    change fiberSpanMap sk x (fiberSubWitness sk x u - f) = 0
    rw [map_sub, fiberSpanMap_fiberSubWitness]
    change (fiberSpanMap sk x f) - fiberSpanMap sk x f = 0
    exact sub_self _
  have hbd := gramForm_cs_of_cond1' hgood h1 (fiberSubWitness sk x u - f) g
  rw [hsub, norm_zero, zero_mul, norm_le_zero_iff] at hbd
  rw [gramForm_sub_left_any, sub_eq_zero] at hbd
  exact hbd

/-- Disintegrated fiber operator corresponding to global operator `T`. -/
noncomputable def fiberDiagOp {sk : CountableSkeleton H N} (T : H →L[ℂ] H)
    {x : CantorSpace} (hgood : GoodFiber sk x)
    (h1 : ∀ f g : ℕ →₀ ℚ × ℚ,
      ‖gramForm (fiberOpNormMatrix sk T x) (ratToComplexFinsupp f)
        (ratToComplexFinsupp g)‖ ^ 2 ≤
        (gramForm (fiberKernel sk x) (ratToComplexFinsupp f)
          (ratToComplexFinsupp f)).re *
        (gramForm (fiberKernel sk x) (ratToComplexFinsupp g)
          (ratToComplexFinsupp g)).re) :
    fiberSubspace sk x →L[ℂ] fiberSubspace sk x :=
  ((‖T‖ + 1 : ℝ) : ℂ) • fiberMatrixOp hgood h1

lemma inner_fiberDiagOp_single {sk : CountableSkeleton H N} (T : H →L[ℂ] H)
    {x : CantorSpace} (hgood : GoodFiber sk x)
    (h1 : ∀ f g : ℕ →₀ ℚ × ℚ,
      ‖gramForm (fiberOpNormMatrix sk T x) (ratToComplexFinsupp f)
        (ratToComplexFinsupp g)‖ ^ 2 ≤
        (gramForm (fiberKernel sk x) (ratToComplexFinsupp f)
          (ratToComplexFinsupp f)).re *
        (gramForm (fiberKernel sk x) (ratToComplexFinsupp g)
          (ratToComplexFinsupp g)).re)
    (m n : ℕ) :
    ⟪fiberDiagOp T hgood h1 (fiberSpanVec sk x (Finsupp.single m 1)),
      fiberSpanVec sk x (Finsupp.single n 1)⟫_ℂ =
      fiberDensity sk.z sk.hz_proj sk.hz_comm (skMeasure sk) (T (sk.v₀ m)) (sk.v₀ n) x := by
  dsimp only [fiberDiagOp]
  rw [smul_apply, inner_smul_left, inner_fiberMatrixOp_spanVec hgood h1,
    gramForm_single, fiberOpNormMatrix]
  have hpos : ((‖T‖ + 1 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  rw [Complex.conj_ofReal, ← mul_assoc, mul_inv_cancel₀ hpos, one_mul]

/-- Fiberwise predicate that `x` is a good fiber and the `fiberOpNormMatrix` of `T` satisfies
the rational Gram Cauchy-Schwarz bound needed to disintegrate `T`. -/
def HasFiberOpMatrix (sk : CountableSkeleton H N) (T : H →L[ℂ] H) (x : CantorSpace) : Prop :=
  GoodFiber sk x ∧
  ∀ f g : ℕ →₀ ℚ × ℚ,
    ‖gramForm (fiberOpNormMatrix sk T x) (ratToComplexFinsupp f)
      (ratToComplexFinsupp g)‖ ^ 2 ≤
      (gramForm (fiberKernel sk x) (ratToComplexFinsupp f)
        (ratToComplexFinsupp f)).re *
      (gramForm (fiberKernel sk x) (ratToComplexFinsupp g)
        (ratToComplexFinsupp g)).re

lemma ae_hasFiberOpMatrix (sk : CountableSkeleton H N) (T : H →L[ℂ] H)
    (hT : ∀ n, T * sk.z n = sk.z n * T) :
    ∀ᵐ x ∂skMeasure sk, HasFiberOpMatrix sk T x := by
  filter_upwards [ae_goodFiber sk, gramForm_fiberOpNormMatrix_ae sk T hT] with x h1 h2
  exact ⟨h1, h2⟩

/-- Disintegrated operator on `fiberSubspace sk x` associated with `T : H →L[ℂ] H`. -/
noncomputable def disintOp (sk : CountableSkeleton H N) (T : H →L[ℂ] H) (x : CantorSpace) :
    fiberSubspace sk x →L[ℂ] fiberSubspace sk x := by
  classical
  exact if h : HasFiberOpMatrix sk T x then fiberDiagOp T h.1 h.2 else 0

lemma inner_disintOp_single {sk : CountableSkeleton H N} {T : H →L[ℂ] H} {x : CantorSpace}
    (hx : HasFiberOpMatrix sk T x) (m n : ℕ) :
    ⟪disintOp sk T x (fiberSpanVec sk x (Finsupp.single m 1)),
      fiberSpanVec sk x (Finsupp.single n 1)⟫_ℂ =
      fiberDensity sk.z sk.hz_proj sk.hz_comm (skMeasure sk) (T (sk.v₀ m)) (sk.v₀ n) x := by
  classical
  simp only [disintOp, dite_eq_left hx]
  exact inner_fiberDiagOp_single T hx.1 hx.2 m n

@[simp] theorem disintOp_of_not_hasFiberOpMatrix {sk : CountableSkeleton H N}
    {T : H →L[ℂ] H} {x : CantorSpace} (hx : ¬ HasFiberOpMatrix sk T x) :
    disintOp sk T x = 0 := by
  classical
  simp [disintOp, hx]

private lemma norm_fiberMatrixOp_le_one {sk : CountableSkeleton H N} {x : CantorSpace}
    (hgood : GoodFiber sk x) {c : ℕ → ℕ → ℂ}
    (h1 : ∀ f g : ℕ →₀ ℚ × ℚ,
      ‖gramForm c (ratToComplexFinsupp f) (ratToComplexFinsupp g)‖ ^ 2 ≤
        (gramForm (fiberKernel sk x) (ratToComplexFinsupp f)
          (ratToComplexFinsupp f)).re *
        (gramForm (fiberKernel sk x) (ratToComplexFinsupp g)
          (ratToComplexFinsupp g)).re) :
    ‖fiberMatrixOp hgood h1‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w ↦ ?_
  rw [one_mul]
  refine DenseRange.induction_on (denseRange_fiberDenseSubmodule_subtype sk x) w
    (isClosed_le (fiberMatrixOp hgood h1).continuous.norm continuous_norm) fun u ↦ ?_
  have hui : IsUniformInducing (fiberDenseSubmodule sk x).subtypeL :=
    Isometry.isUniformInducing fun _ _ ↦ rfl
  have heq : fiberMatrixOp hgood h1 ((fiberDenseSubmodule sk x).subtypeL u) =
      fiberMatrixOpPre hgood h1 u :=
    ContinuousLinearMap.extend_eq _ (denseRange_fiberDenseSubmodule_subtype sk x) hui u
  rw [heq]
  change ‖fiberMatrixOpPre hgood h1 u‖ ≤ ‖u‖
  refine (ContinuousLinearMap.le_opNorm (fiberMatrixOpPre hgood h1) u).trans ?_
  refine mul_le_of_le_one_left (norm_nonneg _) ?_
  dsimp only [fiberMatrixOpPre]
  exact LinearMap.mkContinuous_norm_le _ zero_le_one _

lemma norm_disintOp_le (sk : CountableSkeleton H N) (T : H →L[ℂ] H) (x : CantorSpace) :
    ‖disintOp sk T x‖ ≤ ‖T‖ + 1 := by
  classical
  by_cases hx : HasFiberOpMatrix sk T x
  · simp only [disintOp, dite_eq_left hx, fiberDiagOp]
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right (by positivity) (norm_fiberMatrixOp_le_one hx.1 hx.2)
  · simp only [disintOp, dite_eq_right hx, norm_zero]
    positivity

lemma disintOp_one (sk : CountableSkeleton H N) :
    ∀ᵐ x ∂skMeasure sk, disintOp sk (1 : H →L[ℂ] H) x = 1 := by
  have h1 : ∀ n, (1 : H →L[ℂ] H) * sk.z n = sk.z n * (1 : H →L[ℂ] H) := fun _ ↦ by simp
  filter_upwards [ae_hasFiberOpMatrix sk 1 h1] with x hx
  refine fiberOp_ext_single fun m n ↦ ?_
  rw [inner_disintOp_single hx m n, one_apply_eq_self, one_apply_eq_self]
  exact (inner_fiberSpanVec_eq_kernel hx.1 m n).symm

lemma disintOp_add (sk : CountableSkeleton H N) (S T : H →L[ℂ] H)
    (hS : ∀ n, S * sk.z n = sk.z n * S) (hT : ∀ n, T * sk.z n = sk.z n * T) :
    ∀ᵐ x ∂skMeasure sk, disintOp sk (S + T) x = disintOp sk S x + disintOp sk T x := by
  have hST : ∀ n, (S + T) * sk.z n = sk.z n * (S + T) := fun n ↦ by
    rw [add_mul, mul_add, hS n, hT n]
  have hae_add : ∀ m n : ℕ, ∀ᵐ x ∂skMeasure sk,
      fiberDensity sk.z sk.hz_proj sk.hz_comm (skMeasure sk)
          ((S + T) (sk.v₀ m)) (sk.v₀ n) x =
        fiberDensity sk.z sk.hz_proj sk.hz_comm (skMeasure sk) (S (sk.v₀ m)) (sk.v₀ n) x +
          fiberDensity sk.z sk.hz_proj sk.hz_comm (skMeasure sk) (T (sk.v₀ m)) (sk.v₀ n) x := by
    intro m n
    have : IsFiniteMeasure (domMeasure sk.z sk.hz_proj sk.hz_comm) := isFiniteMeasure_skMeasure sk
    have h1 := cantorMeasure_ac_domMeasure sk.z sk.hz_proj sk.hz_comm (S (sk.v₀ m))
    have h2 := cantorMeasure_ac_domMeasure sk.z sk.hz_proj sk.hz_comm (T (sk.v₀ m))
    have h3 := cantorMeasure_ac_domMeasure sk.z sk.hz_proj sk.hz_comm (sk.v₀ n)
    rw [skMeasure_def]
    exact fiberDensity_add_left sk.z sk.hz_proj sk.hz_comm h1 h2 h3
  have hall := ae_all_iff.mpr fun p : ℕ × ℕ ↦ hae_add p.1 p.2
  filter_upwards [ae_hasFiberOpMatrix sk S hS, ae_hasFiberOpMatrix sk T hT,
    ae_hasFiberOpMatrix sk (S + T) hST, hall] with x hxS hxT hxST hadd
  refine fiberOp_ext_single fun m n ↦ ?_
  rw [add_apply, inner_add_left, inner_disintOp_single hxST m n,
    inner_disintOp_single hxS m n, inner_disintOp_single hxT m n]
  exact hadd (m, n)

lemma disintOp_smul (sk : CountableSkeleton H N) (c : ℂ) (T : H →L[ℂ] H)
    (hT : ∀ n, T * sk.z n = sk.z n * T) :
    ∀ᵐ x ∂skMeasure sk, disintOp sk (c • T) x = c • disintOp sk T x := by
  have hcT : ∀ n, (c • T) * sk.z n = sk.z n * (c • T) := fun n ↦ by
    rw [smul_mul_assoc, mul_smul_comm, hT n]
  have hae_smul : ∀ m n : ℕ, ∀ᵐ x ∂skMeasure sk,
      fiberDensity sk.z sk.hz_proj sk.hz_comm (skMeasure sk)
          ((c • T) (sk.v₀ m)) (sk.v₀ n) x =
        star c * fiberDensity sk.z sk.hz_proj sk.hz_comm (skMeasure sk)
          (T (sk.v₀ m)) (sk.v₀ n) x := by
    intro m n
    have : IsFiniteMeasure (domMeasure sk.z sk.hz_proj sk.hz_comm) := isFiniteMeasure_skMeasure sk
    have h1 := cantorMeasure_ac_domMeasure sk.z sk.hz_proj sk.hz_comm (T (sk.v₀ m))
    have h2 := cantorMeasure_ac_domMeasure sk.z sk.hz_proj sk.hz_comm (sk.v₀ n)
    rw [skMeasure_def]
    exact fiberDensity_smul_left sk.z sk.hz_proj sk.hz_comm c h1 h2
  have hall := ae_all_iff.mpr fun p : ℕ × ℕ ↦ hae_smul p.1 p.2
  filter_upwards [ae_hasFiberOpMatrix sk T hT, ae_hasFiberOpMatrix sk (c • T) hcT,
    hall] with x hxT hxcT hsm
  refine fiberOp_ext_single fun m n ↦ ?_
  rw [smul_apply, inner_smul_left, inner_disintOp_single hxcT m n,
    inner_disintOp_single hxT m n]
  simpa [RCLike.star_def] using hsm (m, n)

lemma disintOp_star (sk : CountableSkeleton H N) (T : H →L[ℂ] H)
    (hT : ∀ n, T * sk.z n = sk.z n * T) :
    ∀ᵐ x ∂skMeasure sk, disintOp sk (star T) x = star (disintOp sk T x) := by
  have hsT : ∀ n, star T * sk.z n = sk.z n * star T := fun n ↦ by
    simpa [ContinuousLinearMap.star_eq_adjoint] using cylProj_comm_adjoint sk.z sk.hz_proj T hT n
  have hae_star : ∀ m n : ℕ, ∀ᵐ x ∂skMeasure sk,
      fiberDensity sk.z sk.hz_proj sk.hz_comm (skMeasure sk)
          ((star T) (sk.v₀ m)) (sk.v₀ n) x =
        star (fiberDensity sk.z sk.hz_proj sk.hz_comm (skMeasure sk)
          (T (sk.v₀ n)) (sk.v₀ m) x) := by
    intro m n
    have : IsFiniteMeasure (domMeasure sk.z sk.hz_proj sk.hz_comm) := isFiniteMeasure_skMeasure sk
    have hm := cantorMeasure_ac_domMeasure sk.z sk.hz_proj sk.hz_comm (sk.v₀ m)
    have hn := cantorMeasure_ac_domMeasure sk.z sk.hz_proj sk.hz_comm (sk.v₀ n)
    have hTn := cantorMeasure_ac_domMeasure sk.z sk.hz_proj sk.hz_comm (T (sk.v₀ n))
    have hcomm := fiberDensity_comm_op sk.z sk.hz_proj sk.hz_comm hm hn (star T) hsT
    have hconj := fiberDensity_conj sk.z sk.hz_proj sk.hz_comm hm hTn
    have hadj : ContinuousLinearMap.adjoint (star T) = T := by
      rw [← ContinuousLinearMap.star_eq_adjoint, star_star]
    rw [hadj] at hcomm
    filter_upwards [hcomm, hconj] with x h1 h2
    exact h1.trans h2
  have hall := ae_all_iff.mpr fun p : ℕ × ℕ ↦ hae_star p.1 p.2
  filter_upwards [ae_hasFiberOpMatrix sk T hT, ae_hasFiberOpMatrix sk (star T) hsT,
    hall] with x hxT hxsT hst
  refine fiberOp_ext_single fun m n ↦ ?_
  have hadj : ⟪star (disintOp sk T x) (fiberSpanVec sk x (Finsupp.single m 1)),
      fiberSpanVec sk x (Finsupp.single n 1)⟫_ℂ =
      star ⟪disintOp sk T x (fiberSpanVec sk x (Finsupp.single n 1)),
        fiberSpanVec sk x (Finsupp.single m 1)⟫_ℂ := by
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
    exact (inner_conj_symm _ _).symm
  rw [hadj, inner_disintOp_single hxsT m n, inner_disintOp_single hxT n m]
  exact hst (m, n)

lemma denseRange_ratFiberSpanVec (sk : CountableSkeleton H N) (x : CantorSpace) :
    DenseRange (fun f : ℕ →₀ ℚ × ℚ ↦ fiberSpanVec sk x (ratToComplexFinsupp f)) := by
  rw [Metric.denseRange_iff]
  intro w ε hε
  obtain ⟨u, hu_mem_range, hu⟩ := Metric.mem_closure_iff.mp
    ((denseRange_fiberDenseSubmodule_subtype sk x).closure_eq ▸ Set.mem_univ w) (ε / 2)
    (by linarith)
  obtain ⟨u₀, hu₀⟩ := hu_mem_range
  have hu_mem : (u : lp (fun _ : ℕ ↦ ℂ) 2) ∈ fiberFinSpan sk x := by
    rw [← hu₀]; exact u₀.property
  obtain ⟨f, hf⟩ := exists_fiberSpanMap_eq_of_mem_fiberFinSpan sk x hu_mem
  have hu_eq : u = fiberSpanVec sk x f := by
    ext1; exact hf.symm
  have hsum : ∀ q : ℕ →₀ ℚ × ℚ, q.support ⊆ f.support →
      ‖fiberSpanVec sk x f - fiberSpanVec sk x (ratToComplexFinsupp q)‖ ≤
        ∑ i ∈ f.support, ‖f i - complexRat (q i)‖ *
          ‖fiberSpanVec sk x (Finsupp.single i 1)‖ := by
    intro q hq
    have hsub : fiberSpanVec sk x f - fiberSpanVec sk x (ratToComplexFinsupp q) =
        ∑ i ∈ f.support, (f i - complexRat (q i)) •
          fiberSpanVec sk x (Finsupp.single i 1) := by
      rw [fiberSpanVec_eq_sum, fiberSpanVec_eq_sum]
      have hsub_supp : (ratToComplexFinsupp q).support ⊆ f.support :=
        Finsupp.support_mapRange.trans hq
      have hq_sum :
          (∑ i ∈ (ratToComplexFinsupp q).support,
            (ratToComplexFinsupp q) i • fiberSpanVec sk x (Finsupp.single i 1)) =
          ∑ i ∈ f.support, complexRat (q i) • fiberSpanVec sk x (Finsupp.single i 1) := by
        refine Finset.sum_subset hsub_supp fun i _ hi ↦ ?_
        have hqi : (ratToComplexFinsupp q) i = 0 := by
          rwa [Finsupp.notMem_support_iff] at hi
        rw [hqi, zero_smul]
      rw [hq_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← sub_smul]
    rw [hsub]
    refine (norm_sum_le _ _).trans ?_
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [norm_smul]
  let n : ℕ := f.support.card + 1
  have hex_i : ∀ i ∈ f.support, ∃ qi : ℚ × ℚ,
      ‖f i - complexRat qi‖ * ‖fiberSpanVec sk x (Finsupp.single i 1)‖ < ε / (2 * n) := by
    intro i _
    set M := ‖fiberSpanVec sk x (Finsupp.single i 1)‖ + 1
    have hM : 0 < M := by positivity
    have hδ : 0 < ε / (4 * n * M) := by positivity
    obtain ⟨r1, hr1⟩ := exists_rat_btwn (show (f i).re - ε / (4 * n * M) <
      (f i).re + ε / (4 * n * M) by linarith)
    obtain ⟨r2, hr2⟩ := exists_rat_btwn (show (f i).im - ε / (4 * n * M) <
      (f i).im + ε / (4 * n * M) by linarith)
    refine ⟨(r1, r2), ?_⟩
    have hre : |(f i - complexRat (r1, r2)).re| < ε / (4 * n * M) := by
      simp [complexRat_def, abs_lt]; constructor <;> linarith
    have him : |(f i - complexRat (r1, r2)).im| < ε / (4 * n * M) := by
      simp [complexRat_def, abs_lt]; constructor <;> linarith
    have hnorm : ‖f i - complexRat (r1, r2)‖ < ε / (2 * n * M) := by
      calc ‖f i - complexRat (r1, r2)‖
          ≤ |(f i - complexRat (r1, r2)).re| + |(f i - complexRat (r1, r2)).im| :=
            Complex.norm_le_abs_re_add_abs_im _
        _ < ε / (4 * n * M) + ε / (4 * n * M) := add_lt_add hre him
        _ = ε / (2 * n * M) := by field_simp; ring
    calc ‖f i - complexRat (r1, r2)‖ * ‖fiberSpanVec sk x (Finsupp.single i 1)‖
        < (ε / (2 * n * M)) * M := by
          gcongr; linarith [norm_nonneg (fiberSpanVec sk x (Finsupp.single i 1))]
      _ = ε / (2 * n) := by field_simp
  choose qf hqf using fun i : f.support ↦ hex_i i.val i.property
  classical
  let q : ℕ →₀ ℚ × ℚ := Finsupp.onFinset f.support
    (fun i ↦ if hi : i ∈ f.support then qf ⟨i, hi⟩ else 0) (fun _ h ↦ by
      by_contra hnot; simp [hnot] at h)
  have hq_supp : q.support ⊆ f.support := Finsupp.support_onFinset_subset
  refine ⟨q, ?_⟩
  have hsum_lt :
      ‖fiberSpanVec sk x f - fiberSpanVec sk x (ratToComplexFinsupp q)‖ < ε / 2 := by
    refine (hsum q hq_supp).trans_lt ?_
    by_cases hne : f.support.Nonempty
    · have h1 : ∑ i ∈ f.support, ‖f i - complexRat (q i)‖ *
          ‖fiberSpanVec sk x (Finsupp.single i 1)‖ <
          ∑ _i ∈ f.support, (ε / (2 * n) : ℝ) := by
        refine Finset.sum_lt_sum (fun i hi ↦ le_of_lt ?_) ?_
        · simp only [q, Finsupp.onFinset_apply, dite_eq_left hi]
          exact hqf ⟨i, hi⟩
        · obtain ⟨i₀, hi₀⟩ := hne
          exact ⟨i₀, hi₀, by
            simp only [q, Finsupp.onFinset_apply, dite_eq_left hi₀]
            exact hqf ⟨i₀, hi₀⟩⟩
      refine h1.trans_le ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      have hn : (f.support.card : ℝ) ≤ n := by dsimp [n]; exact_mod_cast Nat.le_succ _
      calc (f.support.card : ℝ) * (ε / (2 * n))
          ≤ (n : ℝ) * (ε / (2 * n)) := by gcongr
        _ = ε / 2 := by
            have : (n : ℝ) ≠ 0 := by positivity
            field_simp
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
      linarith
  rw [dist_eq_norm]
  have hu' : ‖w - u‖ < ε / 2 := by simpa [dist_eq_norm] using hu
  calc ‖w - fiberSpanVec sk x (ratToComplexFinsupp q)‖
      ≤ ‖w - u‖ + ‖u - fiberSpanVec sk x (ratToComplexFinsupp q)‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ < ε / 2 + ε / 2 := by
        rw [hu_eq] at hu' ⊢
        exact add_lt_add hu' hsum_lt
    _ = ε := add_halves ε

lemma ae_tendsto_zero_of_summable_cantorRealDensity
    (sk : CountableSkeleton H N)
    (w : ℕ → H) (C : ℝ) (hC : 0 ≤ C)
    (hw : ∀ j, ‖w j‖ ^ 2 ≤ C * (1 / 16 : ℝ) ^ j) :
    ∀ᵐ x ∂skMeasure sk, Tendsto (fun j ↦ cantorRealDensity sk.z sk.hz_proj sk.hz_comm
      (skMeasure sk) (w j) x) atTop (𝓝 0) := by
  let μ := skMeasure sk
  have : IsFiniteMeasure (domMeasure sk.z sk.hz_proj sk.hz_comm) := isFiniteMeasure_skMeasure sk
  have : IsFiniteMeasure μ := isFiniteMeasure_skMeasure sk
  have hint : ∀ j,
      ∫⁻ x, ENNReal.ofReal (cantorRealDensity sk.z sk.hz_proj sk.hz_comm μ (w j) x) ∂μ ≤
        ENNReal.ofReal (C * (1 / 16 : ℝ) ^ j) := fun j ↦ by
    have hnn : 0 ≤ᵐ[μ] cantorRealDensity sk.z sk.hz_proj sk.hz_comm μ (w j) :=
      ae_of_all _ (cantorRealDensity_nonneg sk.z sk.hz_proj sk.hz_comm μ (w j))
    have hi := integrable_cantorRealDensity sk.z sk.hz_proj sk.hz_comm (w j)
      (cantorMeasure_ac_domMeasure sk.z sk.hz_proj sk.hz_comm (w j))
    dsimp only [μ]; rw [skMeasure_def]
    rw [← ofReal_integral_eq_lintegral_ofReal hi hnn]
    refine ENNReal.ofReal_le_ofReal ?_
    have huniv : (Set.univ : Set CantorSpace) = cantorCyl 0 Fin.elim0 :=
      (cantorCyl_zero Fin.elim0).symm
    rw [← setIntegral_univ, huniv]
    rw [setIntegral_cantorRealDensity_cyl sk.z sk.hz_proj sk.hz_comm (w j)
      (cantorMeasure_ac_domMeasure sk.z sk.hz_proj sk.hz_comm (w j)) 0 Fin.elim0, cylProj_zero]
    exact hw j
  have htsum_lt : ∫⁻ x, ∑' j, ENNReal.ofReal
      (cantorRealDensity sk.z sk.hz_proj sk.hz_comm μ (w j) x) ∂μ < ⊤ := by
    rw [lintegral_tsum (fun j ↦ (measurable_cantorRealDensity sk.z sk.hz_proj sk.hz_comm
      μ (w j)).aemeasurable.ennreal_ofReal)]
    refine lt_of_le_of_lt (tsum_le_tsum hint) ?_
    have hsumm : Summable (fun j ↦ C * (1 / 16 : ℝ) ^ j) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left C
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun j ↦ by positivity) hsumm]
    exact ENNReal.ofReal_lt_top
  filter_upwards [ae_lt_top' (Measurable.tsum fun j ↦
    (measurable_cantorRealDensity sk.z sk.hz_proj sk.hz_comm
      μ (w j)).ennreal_ofReal).aemeasurable htsum_lt.ne] with x hx
  have hzero : Tendsto (fun j ↦ ENNReal.ofReal
      (cantorRealDensity sk.z sk.hz_proj sk.hz_comm μ (w j) x)) atTop (𝓝 0) :=
    ENNReal.tendsto_atTop_zero_of_tsum_ne_top hx.ne
  have hreal := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hzero
  simp only [ENNReal.toReal_zero] at hreal
  refine hreal.congr' (Eventually.of_forall fun j ↦ ?_)
  exact ENNReal.toReal_ofReal (cantorRealDensity_nonneg sk.z sk.hz_proj sk.hz_comm μ (w j) x)

lemma ae_norm_sq_disintOp_sub_single_le (sk : CountableSkeleton H N)
    (T : H →L[ℂ] H) (hT : ∀ n, T * sk.z n = sk.z n * T) (m k : ℕ) :
    ∀ᵐ x ∂skMeasure sk,
      ‖disintOp sk T x (fiberSpanVec sk x (Finsupp.single m 1)) -
        fiberSpanVec sk x (Finsupp.single k 1)‖ ^ 2 ≤
        cantorRealDensity sk.z sk.hz_proj sk.hz_comm (skMeasure sk)
          (T (sk.v₀ m) - sk.v₀ k) x := by
  let μ := skMeasure sk
  have : IsFiniteMeasure (domMeasure sk.z sk.hz_proj sk.hz_comm) := isFiniteMeasure_skMeasure sk
  have : IsFiniteMeasure μ := isFiniteMeasure_skMeasure sk
  have hTm_ac := cantorMeasure_ac_domMeasure sk.z sk.hz_proj sk.hz_comm (T (sk.v₀ m))
  have hvk_ac := cantorMeasure_ac_domMeasure sk.z sk.hz_proj sk.hz_comm (-sk.v₀ k)
  have hdiff_ac :=
    cantorMeasure_ac_domMeasure sk.z sk.hz_proj sk.hz_comm (T (sk.v₀ m) - sk.v₀ k)
  have hpair : ∀ f : ℕ →₀ ℚ × ℚ, ∀ᵐ x ∂μ,
      ‖⟪disintOp sk T x (fiberSpanVec sk x (Finsupp.single m 1)) -
          fiberSpanVec sk x (Finsupp.single k 1),
          fiberSpanVec sk x (ratToComplexFinsupp f)⟫_ℂ‖ ^ 2 ≤
        cantorRealDensity sk.z sk.hz_proj sk.hz_comm μ (T (sk.v₀ m) - sk.v₀ k) x *
          ‖fiberSpanVec sk x (ratToComplexFinsupp f)‖ ^ 2 := by
    intro f
    let rf := ratToComplexFinsupp f
    have hvf_ac := cantorMeasure_ac_domMeasure sk.z sk.hz_proj sk.hz_comm (skSpanVec sk rf)
    have hlin_Tm : (fun x ↦ ∑ j ∈ rf.support, rf j *
          fiberDensity sk.z sk.hz_proj sk.hz_comm μ (T (sk.v₀ m)) (sk.v₀ j) x) =ᵐ[μ]
        fiberDensity sk.z sk.hz_proj sk.hz_comm μ (T (sk.v₀ m)) (skSpanVec sk rf) := by
      have hrf : skSpanVec sk rf = ∑ j ∈ rf.support, rf j • sk.v₀ j := by
        simp [skSpanVec_def, Finsupp.linearCombination_apply, Finsupp.sum]
      rw [hrf]
      exact fiberDensity_finset_sum_right sk rf.support rf (T (sk.v₀ m))
    have hlin_vk : (fun x ↦ ∑ j ∈ rf.support, rf j *
          fiberDensity sk.z sk.hz_proj sk.hz_comm μ (sk.v₀ k) (sk.v₀ j) x) =ᵐ[μ]
        fiberDensity sk.z sk.hz_proj sk.hz_comm μ (sk.v₀ k) (skSpanVec sk rf) := by
      have hrf : skSpanVec sk rf = ∑ j ∈ rf.support, rf j • sk.v₀ j := by
        simp [skSpanVec_def, Finsupp.linearCombination_apply, Finsupp.sum]
      rw [hrf]
      exact fiberDensity_finset_sum_right sk rf.support rf (sk.v₀ k)
    have hvk0_ac := cantorMeasure_ac_domMeasure sk.z sk.hz_proj sk.hz_comm (sk.v₀ k)
    have hadd_fd := fiberDensity_add_left sk.z sk.hz_proj sk.hz_comm hTm_ac hvk_ac hvf_ac
    have hneg_fd := fiberDensity_smul_left sk.z sk.hz_proj sk.hz_comm (-1 : ℂ) hvk0_ac hvf_ac
    have hcs := fiberDensity_norm_sq_le sk.z sk.hz_proj sk.hz_comm hdiff_ac hvf_ac
    have hre_diff := fiberDensity_self_eq sk.z sk.hz_proj sk.hz_comm hdiff_ac
    have hre_vf := fiberDensity_self_eq sk.z sk.hz_proj sk.hz_comm hvf_ac
    have hsk_vf := cantorRealDensity_skSpanVec sk rf
    filter_upwards [ae_hasFiberOpMatrix sk T hT, hlin_Tm, hlin_vk, hadd_fd, hneg_fd,
      hcs, hre_diff, hre_vf, hsk_vf] with x hx hTm hvk hadd hneg hcsx hreD hreV hskV
    have hsub_fd : fiberDensity sk.z sk.hz_proj sk.hz_comm μ (T (sk.v₀ m)) (skSpanVec sk rf) x -
          fiberDensity sk.z sk.hz_proj sk.hz_comm μ (sk.v₀ k) (skSpanVec sk rf) x =
        fiberDensity sk.z sk.hz_proj sk.hz_comm μ
          (T (sk.v₀ m) - sk.v₀ k) (skSpanVec sk rf) x := by
      dsimp only [μ]; rw [skMeasure_def]
      rw [sub_eq_add_neg, show -(fiberDensity sk.z sk.hz_proj sk.hz_comm
          (domMeasure sk.z sk.hz_proj sk.hz_comm) (sk.v₀ k) (skSpanVec sk rf) x) =
          star (-1 : ℂ) * fiberDensity sk.z sk.hz_proj sk.hz_comm
            (domMeasure sk.z sk.hz_proj sk.hz_comm) (sk.v₀ k) (skSpanVec sk rf) x by simp,
        ← hneg, show (-1 : ℂ) • sk.v₀ k = -sk.v₀ k by simp, ← hadd, sub_eq_add_neg]
    have hinner : ⟪disintOp sk T x (fiberSpanVec sk x (Finsupp.single m 1)) -
          fiberSpanVec sk x (Finsupp.single k 1), fiberSpanVec sk x rf⟫_ℂ =
        fiberDensity sk.z sk.hz_proj sk.hz_comm μ (T (sk.v₀ m) - sk.v₀ k)
          (skSpanVec sk rf) x := by
      rw [inner_sub_left, fiberSpanVec_eq_sum rf, inner_sum, inner_sum]
      simp_rw [inner_smul_right, inner_disintOp_single hx,
        inner_fiberSpanVec_eq_kernel hx.1 k]
      have hk_id : ∀ j : ℕ, fiberKernel sk x k j =
          fiberDensity sk.z sk.hz_proj sk.hz_comm μ (sk.v₀ k) (sk.v₀ j) x := fun _ ↦ rfl
      simp_rw [hk_id]
      rw [hTm, hvk, hsub_fd]
    rw [hinner]
    have hC2 : cantorRealDensity sk.z sk.hz_proj sk.hz_comm μ (skSpanVec sk rf) x =
        ‖fiberSpanVec sk x rf‖ ^ 2 := by
      have h2 := congrArg Complex.re hskV
      rw [Complex.ofReal_re] at h2
      have h3 : (gramForm (fiberKernel sk x) rf rf).re = ‖fiberSpanVec sk x rf‖ ^ 2 := by
        change _ = ‖fiberSpanMap sk x rf‖ ^ 2
        exact (norm_sq_fiberSpanMap hx.1 rf).symm
      exact h2.trans h3
    dsimp only [μ] at hC2 ⊢; rw [skMeasure_def] at hC2 ⊢
    rw [hC2] at hcsx
    exact hcsx
  have _ : Countable (ℕ →₀ ℚ × ℚ) := countable_finsupp_rat'
  filter_upwards [ae_all_iff.mpr hpair] with x hx
  set d := disintOp sk T x (fiberSpanVec sk x (Finsupp.single m 1)) -
    fiberSpanVec sk x (Finsupp.single k 1)
  set C := cantorRealDensity sk.z sk.hz_proj sk.hz_comm μ (T (sk.v₀ m) - sk.v₀ k) x
  have hall_w : ∀ w : fiberSubspace sk x,
      ‖⟪d, w⟫_ℂ‖ ^ 2 ≤ C * ‖w‖ ^ 2 := fun w ↦ by
    have hclosed : IsClosed
        {w : fiberSubspace sk x | ‖⟪d, w⟫_ℂ‖ ^ 2 ≤ C * ‖w‖ ^ 2} :=
      isClosed_le ((continuous_const.inner continuous_id).norm.pow 2)
        (continuous_const.mul (continuous_norm.pow 2))
    exact DenseRange.induction_on (denseRange_ratFiberSpanVec sk x) w hclosed hx
  have hd_sq := hall_w d
  rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal,
    abs_of_nonneg (norm_nonneg _), sq (‖d‖ ^ 2)] at hd_sq
  by_cases hd0 : ‖d‖ = 0
  · rw [hd0, sq, mul_zero]
    exact cantorRealDensity_nonneg sk.z sk.hz_proj sk.hz_comm μ (T (sk.v₀ m) - sk.v₀ k) x
  · have hpos : 0 < ‖d‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (norm_ne_zero_iff.mp hd0))
    exact le_of_mul_le_mul_right hd_sq hpos

private lemma fiberDensity_sub_left (sk : CountableSkeleton H N) (u₁ u₂ v : H) :
    (fun x ↦ fiberDensity sk.z sk.hz_proj sk.hz_comm (skMeasure sk) u₁ v x -
        fiberDensity sk.z sk.hz_proj sk.hz_comm (skMeasure sk) u₂ v x) =ᵐ[skMeasure sk]
      fiberDensity sk.z sk.hz_proj sk.hz_comm (skMeasure sk) (u₁ - u₂) v := by
  have : IsFiniteMeasure (domMeasure sk.z sk.hz_proj sk.hz_comm) := isFiniteMeasure_skMeasure sk
  have h1 := cantorMeasure_ac_domMeasure sk.z sk.hz_proj sk.hz_comm u₁
  have h2 := cantorMeasure_ac_domMeasure sk.z sk.hz_proj sk.hz_comm u₂
  have h2' := cantorMeasure_ac_domMeasure sk.z sk.hz_proj sk.hz_comm (-u₂)
  have h3 := cantorMeasure_ac_domMeasure sk.z sk.hz_proj sk.hz_comm v
  have hadd := fiberDensity_add_left sk.z sk.hz_proj sk.hz_comm h1 h2' h3
  have hneg := fiberDensity_smul_left sk.z sk.hz_proj sk.hz_comm (-1 : ℂ) h2 h3
  filter_upwards [hadd, hneg] with x hxadd hxneg
  rw [skMeasure_def]
  rw [sub_eq_add_neg, show -(fiberDensity sk.z sk.hz_proj sk.hz_comm
        (domMeasure sk.z sk.hz_proj sk.hz_comm) u₂ v x) =
      star (-1 : ℂ) * fiberDensity sk.z sk.hz_proj sk.hz_comm
        (domMeasure sk.z sk.hz_proj sk.hz_comm) u₂ v x by simp,
    ← hxneg, show (-1 : ℂ) • u₂ = -u₂ by simp, ← hxadd, ← sub_eq_add_neg]

private lemma ae_norm_sq_fiberDensity_sub_left_le (sk : CountableSkeleton H N)
    (u₁ u₂ v : H) :
    ∀ᵐ x ∂skMeasure sk,
      ‖fiberDensity sk.z sk.hz_proj sk.hz_comm (skMeasure sk) u₁ v x -
          fiberDensity sk.z sk.hz_proj sk.hz_comm (skMeasure sk) u₂ v x‖ ^ 2 ≤
        cantorRealDensity sk.z sk.hz_proj sk.hz_comm (skMeasure sk) (u₁ - u₂) x *
          cantorRealDensity sk.z sk.hz_proj sk.hz_comm (skMeasure sk) v x := by
  have : IsFiniteMeasure (domMeasure sk.z sk.hz_proj sk.hz_comm) := isFiniteMeasure_skMeasure sk
  have hd := cantorMeasure_ac_domMeasure sk.z sk.hz_proj sk.hz_comm (u₁ - u₂)
  have hv := cantorMeasure_ac_domMeasure sk.z sk.hz_proj sk.hz_comm v
  have hsub := fiberDensity_sub_left sk u₁ u₂ v
  have hcs := fiberDensity_norm_sq_le sk.z sk.hz_proj sk.hz_comm hd hv
  filter_upwards [hsub, hcs] with x hxsub hxcs
  rw [skMeasure_def] at hxsub ⊢
  rw [hxsub]
  exact hxcs

lemma disintOp_mul (sk : CountableSkeleton H N) (S T : H →L[ℂ] H)
    (hS : ∀ n, S * sk.z n = sk.z n * S) (hT : ∀ n, T * sk.z n = sk.z n * T) :
    ∀ᵐ x ∂skMeasure sk, disintOp sk (T * S) x = disintOp sk T x * disintOp sk S x := by
  have hTS : ∀ n, (T * S) * sk.z n = sk.z n * (T * S) := fun n ↦ by
    rw [mul_assoc, hS n, ← mul_assoc, hT n, mul_assoc]
  have hae_mn : ∀ m n : ℕ, ∀ᵐ x ∂skMeasure sk,
      ⟪disintOp sk (T * S) x (fiberSpanVec sk x (Finsupp.single m 1)),
        fiberSpanVec sk x (Finsupp.single n 1)⟫_ℂ =
      ⟪(disintOp sk T x * disintOp sk S x) (fiberSpanVec sk x (Finsupp.single m 1)),
        fiberSpanVec sk x (Finsupp.single n 1)⟫_ℂ := by
    intro m n
    let μ := skMeasure sk
    have : IsFiniteMeasure μ := isFiniteMeasure_skMeasure sk
    have hdense : ∀ j : ℕ, ∃ k : ℕ,
        ‖S (sk.v₀ m) - sk.v₀ k‖ ^ 2 ≤ (1 / 16 : ℝ) ^ j := fun j ↦ by
      have hpos : (0 : ℝ) < (1 / 4 : ℝ) ^ j := by positivity
      obtain ⟨d, hd⟩ := (TopologicalSpace.denseRange_denseSeq H).exists_dist_lt
        (S (sk.v₀ m)) hpos
      refine ⟨sk.denseIdx d, ?_⟩
      rw [← sk.hdenseIdx d, dist_eq_norm] at hd
      have hsq : ‖S (sk.v₀ m) - sk.v₀ (sk.denseIdx d)‖ ^ 2 ≤ ((1 / 4 : ℝ) ^ j) ^ 2 :=
        sq_le_sq₀ (norm_nonneg _) (by positivity) |>.mpr hd.le
      refine hsq.trans_eq ?_
      rw [← pow_mul, mul_comm, pow_mul]
      norm_num
    choose k hk using hdense
    have hT_bd : ∀ j : ℕ, ‖T (S (sk.v₀ m)) - T (sk.v₀ (k j))‖ ^ 2 ≤
        ‖T‖ ^ 2 * (1 / 16 : ℝ) ^ j := fun j ↦ by
      rw [← map_sub]
      calc ‖T (S (sk.v₀ m) - sk.v₀ (k j))‖ ^ 2
          ≤ (‖T‖ * ‖S (sk.v₀ m) - sk.v₀ (k j)‖) ^ 2 :=
            sq_le_sq₀ (norm_nonneg _) (by positivity) |>.mpr (T.le_opNorm _)
        _ = ‖T‖ ^ 2 * ‖S (sk.v₀ m) - sk.v₀ (k j)‖ ^ 2 := mul_pow _ _ _
        _ ≤ ‖T‖ ^ 2 * (1 / 16 : ℝ) ^ j := by gcongr; exact hk j
    have hbc1 := ae_tendsto_zero_of_summable_cantorRealDensity sk
      (fun j ↦ S (sk.v₀ m) - sk.v₀ (k j)) 1 zero_le_one (fun j ↦ by simpa using hk j)
    have hbc2 := ae_tendsto_zero_of_summable_cantorRealDensity sk
      (fun j ↦ T (S (sk.v₀ m)) - T (sk.v₀ (k j))) (‖T‖ ^ 2) (sq_nonneg _) hT_bd
    have hnorm_j := ae_all_iff.mpr fun j ↦ ae_norm_sq_disintOp_sub_single_le sk S hS m (k j)
    have hdiff_j := ae_all_iff.mpr fun j ↦
      ae_norm_sq_fiberDensity_sub_left_le sk ((T * S) (sk.v₀ m)) (T (sk.v₀ (k j))) (sk.v₀ n)
    filter_upwards [ae_hasFiberOpMatrix sk T hT, ae_hasFiberOpMatrix sk (T * S) hTS,
      hbc1, hbc2, hnorm_j, hdiff_j] with x hxT hxTS ht1 ht2 hnj hdj
    have hvec_tendsto : Tendsto (fun j ↦ fiberSpanVec sk x (Finsupp.single (k j) 1)) atTop
        (𝓝 (disintOp sk S x (fiberSpanVec sk x (Finsupp.single m 1)))) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have hsq_tendsto : Tendsto (fun j ↦
          ‖disintOp sk S x (fiberSpanVec sk x (Finsupp.single m 1)) -
            fiberSpanVec sk x (Finsupp.single (k j) 1)‖ ^ 2) atTop (𝓝 0) :=
        tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht1
          (fun _ ↦ sq_nonneg _) hnj
      have hnorm_tendsto : Tendsto (fun j ↦
          ‖disintOp sk S x (fiberSpanVec sk x (Finsupp.single m 1)) -
            fiberSpanVec sk x (Finsupp.single (k j) 1)‖) atTop (𝓝 0) := by
        simpa only [Real.sqrt_zero] using ((Real.continuous_sqrt.tendsto 0).comp hsq_tendsto).congr
          fun j ↦ Real.sqrt_sq (norm_nonneg _)
      exact hnorm_tendsto.congr fun j ↦ norm_sub_rev _ _
    have hlim1 : Tendsto (fun j ↦ ⟪disintOp sk T x (fiberSpanVec sk x (Finsupp.single (k j) 1)),
          fiberSpanVec sk x (Finsupp.single n 1)⟫_ℂ) atTop
        (𝓝 ⟪(disintOp sk T x * disintOp sk S x) (fiberSpanVec sk x (Finsupp.single m 1)),
          fiberSpanVec sk x (Finsupp.single n 1)⟫_ℂ) :=
      ((continuous_id.inner continuous_const).comp (disintOp sk T x).continuous).tendsto _
        |>.comp hvec_tendsto
    have hlim2 : Tendsto (fun j ↦ fiberDensity sk.z sk.hz_proj sk.hz_comm μ (T (sk.v₀ (k j)))
          (sk.v₀ n) x) atTop
        (𝓝 (fiberDensity sk.z sk.hz_proj sk.hz_comm μ ((T * S) (sk.v₀ m))
          (sk.v₀ n) x)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have hprod : Tendsto (fun j ↦ cantorRealDensity sk.z sk.hz_proj sk.hz_comm μ
          (T (S (sk.v₀ m)) - T (sk.v₀ (k j))) x *
          cantorRealDensity sk.z sk.hz_proj sk.hz_comm μ (sk.v₀ n) x) atTop (𝓝 0) := by
        have h0 := ht2.mul_const (cantorRealDensity sk.z sk.hz_proj sk.hz_comm μ (sk.v₀ n) x)
        rwa [zero_mul] at h0
      have hsq_tendsto : Tendsto (fun j ↦
          ‖fiberDensity sk.z sk.hz_proj sk.hz_comm μ ((T * S) (sk.v₀ m)) (sk.v₀ n) x -
            fiberDensity sk.z sk.hz_proj sk.hz_comm μ (T (sk.v₀ (k j))) (sk.v₀ n) x‖ ^ 2)
          atTop (𝓝 0) :=
        tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hprod
          (fun _ ↦ sq_nonneg _) hdj
      have hnorm_tendsto : Tendsto (fun j ↦
          ‖fiberDensity sk.z sk.hz_proj sk.hz_comm μ ((T * S) (sk.v₀ m)) (sk.v₀ n) x -
            fiberDensity sk.z sk.hz_proj sk.hz_comm μ (T (sk.v₀ (k j))) (sk.v₀ n) x‖)
          atTop (𝓝 0) := by
        simpa only [Real.sqrt_zero] using ((Real.continuous_sqrt.tendsto 0).comp hsq_tendsto).congr
          fun j ↦ Real.sqrt_sq (norm_nonneg _)
      exact hnorm_tendsto.congr fun j ↦ norm_sub_rev _ _
    have hlim1' : Tendsto (fun j ↦ fiberDensity sk.z sk.hz_proj sk.hz_comm μ (T (sk.v₀ (k j)))
          (sk.v₀ n) x) atTop
        (𝓝 ⟪(disintOp sk T x * disintOp sk S x) (fiberSpanVec sk x (Finsupp.single m 1)),
          fiberSpanVec sk x (Finsupp.single n 1)⟫_ℂ) :=
      hlim1.congr fun j ↦ inner_disintOp_single hxT (k j) n
    rw [inner_disintOp_single hxTS m n]
    exact tendsto_nhds_unique hlim2 hlim1'
  filter_upwards [ae_all_iff.mpr fun p : ℕ × ℕ ↦ hae_mn p.1 p.2] with x hx
  refine fiberOp_ext_single fun m n ↦ hx (m, n)

lemma disintOp_norm_le_ae (sk : CountableSkeleton H N) (T : H →L[ℂ] H)
    (hT : ∀ n, T * sk.z n = sk.z n * T) :
    ∀ᵐ x ∂skMeasure sk, ‖disintOp sk T x‖ ≤ ‖T‖ := by
  let μ := skMeasure sk
  have : IsFiniteMeasure (domMeasure sk.z sk.hz_proj sk.hz_comm) := isFiniteMeasure_skMeasure sk
  have : IsFiniteMeasure μ := isFiniteMeasure_skMeasure sk
  have hpair : ∀ f g : ℕ →₀ ℚ × ℚ, ∀ᵐ x ∂μ,
      ‖⟪disintOp sk T x (fiberSpanVec sk x (ratToComplexFinsupp f)),
          fiberSpanVec sk x (ratToComplexFinsupp g)⟫_ℂ‖ ^ 2 ≤
        ‖T‖ ^ 2 * ‖fiberSpanVec sk x (ratToComplexFinsupp f)‖ ^ 2 *
          ‖fiberSpanVec sk x (ratToComplexFinsupp g)‖ ^ 2 := by
    intro f g
    let rf := ratToComplexFinsupp f
    let rg := ratToComplexFinsupp g
    have hu_ac := cantorMeasure_ac_domMeasure sk.z sk.hz_proj sk.hz_comm (skSpanVec sk rf)
    have hv_ac := cantorMeasure_ac_domMeasure sk.z sk.hz_proj sk.hz_comm (skSpanVec sk rg)
    have hTu_ac := cantorMeasure_ac_domMeasure sk.z sk.hz_proj sk.hz_comm (T (skSpanVec sk rf))
    have hcs := fiberDensity_norm_sq_le sk.z sk.hz_proj sk.hz_comm hTu_ac hv_ac
    have hTu_self : ∀ᵐ x ∂μ, cantorRealDensity sk.z sk.hz_proj sk.hz_comm μ
          (T (skSpanVec sk rf)) x ≤
        ‖T‖ ^ 2 * cantorRealDensity sk.z sk.hz_proj sk.hz_comm μ (skSpanVec sk rf) x := by
      have hnonneg : ∀ᵐ x ∂μ, 0 ≤ ‖T‖ ^ 2 *
          cantorRealDensity sk.z sk.hz_proj sk.hz_comm μ (skSpanVec sk rf) x -
          cantorRealDensity sk.z sk.hz_proj sk.hz_comm μ (T (skSpanVec sk rf)) x := by
        have hint_diff : Integrable (fun x ↦ ‖T‖ ^ 2 *
            cantorRealDensity sk.z sk.hz_proj sk.hz_comm μ (skSpanVec sk rf) x -
            cantorRealDensity sk.z sk.hz_proj sk.hz_comm μ (T (skSpanVec sk rf)) x) μ :=
          ((integrable_cantorRealDensity sk.z sk.hz_proj sk.hz_comm _ hu_ac).const_mul _).sub
            (integrable_cantorRealDensity sk.z sk.hz_proj sk.hz_comm _ hTu_ac)
        refine ae_nonneg_of_forall_setIntegral_nonneg hint_diff fun E hE _ ↦ ?_
        have hint1 : Integrable (fun x ↦ ‖T‖ ^ 2 *
            cantorRealDensity sk.z sk.hz_proj sk.hz_comm μ (skSpanVec sk rf) x) (μ.restrict E) :=
          ((integrable_cantorRealDensity sk.z sk.hz_proj sk.hz_comm _
            hu_ac).const_mul _).integrableOn
        have hint2 : Integrable (fun x ↦
            cantorRealDensity sk.z sk.hz_proj sk.hz_comm μ (T (skSpanVec sk rf)) x)
            (μ.restrict E) :=
          (integrable_cantorRealDensity sk.z sk.hz_proj sk.hz_comm _ hTu_ac).integrableOn
        rw [integral_sub hint1 hint2, MeasureTheory.integral_const_mul, sub_nonneg]
        dsimp only [μ]
        rw [← norm_sq_cantorProj sk hE (skSpanVec sk rf),
          ← norm_sq_cantorProj sk hE (T (skSpanVec sk rf))]
        have hcp := cantorProj_comm_of_comm_z sk hE T hT
        have hcomm : cantorProj sk hE (T (skSpanVec sk rf)) =
            T (cantorProj sk hE (skSpanVec sk rf)) :=
          congrArg (fun S : H →L[ℂ] H ↦ S (skSpanVec sk rf)) hcp.symm
        rw [hcomm]
        calc ‖T (cantorProj sk hE (skSpanVec sk rf))‖ ^ 2
            ≤ (‖T‖ * ‖cantorProj sk hE (skSpanVec sk rf)‖) ^ 2 :=
              sq_le_sq₀ (norm_nonneg _) (by positivity) |>.mpr (T.le_opNorm _)
          _ = ‖T‖ ^ 2 * ‖cantorProj sk hE (skSpanVec sk rf)‖ ^ 2 := mul_pow _ _ _
      filter_upwards [hnonneg] with x hx
      exact sub_nonneg.mp hx
    have hre_Tu := fiberDensity_self_eq sk.z sk.hz_proj sk.hz_comm hTu_ac
    have hre_u := fiberDensity_self_eq sk.z sk.hz_proj sk.hz_comm hu_ac
    have hre_v := fiberDensity_self_eq sk.z sk.hz_proj sk.hz_comm hv_ac
    have hsk_u := cantorRealDensity_skSpanVec sk rf
    have hsk_v := cantorRealDensity_skSpanVec sk rg
    have hfd_Tu : ∀ᵐ x ∂μ,
        (∑ i ∈ rf.support, ∑ j ∈ rg.support, star (rf i) * rg j *
          fiberDensity sk.z sk.hz_proj sk.hz_comm μ (T (sk.v₀ i)) (sk.v₀ j) x) =
          fiberDensity sk.z sk.hz_proj sk.hz_comm μ (T (skSpanVec sk rf)) (skSpanVec sk rg) x := by
      have hrf : skSpanVec sk rf = ∑ i ∈ rf.support, rf i • sk.v₀ i := by
        simp [skSpanVec_def, Finsupp.linearCombination_apply, Finsupp.sum]
      have hT_rf : T (skSpanVec sk rf) = ∑ i ∈ rf.support, rf i • T (sk.v₀ i) := by
        rw [hrf, map_sum]; refine Finset.sum_congr rfl fun i _ ↦ by rw [map_smul]
      have hleft : (fun x ↦ ∑ i ∈ rf.support, star (rf i) *
            fiberDensity sk.z sk.hz_proj sk.hz_comm μ (T (sk.v₀ i)) (skSpanVec sk rg) x) =ᵐ[μ]
          fiberDensity sk.z sk.hz_proj sk.hz_comm μ (T (skSpanVec sk rf)) (skSpanVec sk rg) := by
        rw [hT_rf]
        exact fiberDensity_finset_sum_left sk rf.support rf
          (fun i ↦ T (sk.v₀ i)) (skSpanVec sk rg)
      have hr : ∀ i ∈ rf.support, ∀ᵐ x ∂μ,
          (∑ j ∈ rg.support, rg j *
            fiberDensity sk.z sk.hz_proj sk.hz_comm μ (T (sk.v₀ i)) (sk.v₀ j) x) =
            fiberDensity sk.z sk.hz_proj sk.hz_comm μ (T (sk.v₀ i)) (skSpanVec sk rg) x := by
        intro i _
        have hrg : skSpanVec sk rg = ∑ j ∈ rg.support, rg j • sk.v₀ j := by
          simp [skSpanVec_def, Finsupp.linearCombination_apply, Finsupp.sum]
        rw [hrg]
        exact fiberDensity_finset_sum_right sk rg.support rg (T (sk.v₀ i))
      filter_upwards [hleft, ae_all_iff.mpr fun i : rf.support ↦ hr i.val i.property] with
        x hxL hxR
      rw [← hxL]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [← hxR ⟨i, hi⟩, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    filter_upwards [ae_hasFiberOpMatrix sk T hT, hcs, hTu_self, hre_Tu, hre_u, hre_v,
      hsk_u, hsk_v, hfd_Tu] with x hx hcsx hTule hRTu hRu hRv hsku hskv hfd
    have hinner : ⟪disintOp sk T x (fiberSpanVec sk x rf), fiberSpanVec sk x rg⟫_ℂ =
        fiberDensity sk.z sk.hz_proj sk.hz_comm μ (T (skSpanVec sk rf)) (skSpanVec sk rg) x := by
      rw [← hfd, fiberSpanVec_eq_sum rf, fiberSpanVec_eq_sum rg, map_sum, sum_inner]
      simp_rw [map_smul, inner_smul_left, inner_sum, inner_smul_right,
        inner_disintOp_single hx]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by
        simp only [RCLike.star_def]
        dsimp only [μ]; rw [skMeasure_def]
        ring
    rw [hinner]
    have hC1 : cantorRealDensity sk.z sk.hz_proj sk.hz_comm μ (T (skSpanVec sk rf)) x ≤
        ‖T‖ ^ 2 * ‖fiberSpanVec sk x rf‖ ^ 2 := by
      have h2 := congrArg Complex.re hsku
      rw [Complex.ofReal_re] at h2
      have h3 : (gramForm (fiberKernel sk x) rf rf).re = ‖fiberSpanVec sk x rf‖ ^ 2 := by
        change _ = ‖fiberSpanMap sk x rf‖ ^ 2
        exact (norm_sq_fiberSpanMap hx.1 rf).symm
      exact hTule.trans_eq (by rw [h2, h3])
    have hC2 : cantorRealDensity sk.z sk.hz_proj sk.hz_comm μ (skSpanVec sk rg) x =
        ‖fiberSpanVec sk x rg‖ ^ 2 := by
      have h2 := congrArg Complex.re hskv
      rw [Complex.ofReal_re] at h2
      have h3 : (gramForm (fiberKernel sk x) rg rg).re = ‖fiberSpanVec sk x rg‖ ^ 2 := by
        change _ = ‖fiberSpanMap sk x rg‖ ^ 2
        exact (norm_sq_fiberSpanMap hx.1 rg).symm
      exact h2.trans h3
    dsimp only [μ] at hC1 hC2 ⊢; rw [skMeasure_def] at hC1 hC2 ⊢
    rw [hC2] at hcsx
    exact hcsx.trans (mul_le_mul_of_nonneg_right hC1 (sq_nonneg _))
  have _ : Countable (ℕ →₀ ℚ × ℚ) := countable_finsupp_rat'
  have _ : Countable ((ℕ →₀ ℚ × ℚ) × (ℕ →₀ ℚ × ℚ)) := inferInstance
  filter_upwards
      [ae_all_iff.mpr fun p : (ℕ →₀ ℚ × ℚ) × (ℕ →₀ ℚ × ℚ) ↦ hpair p.1 p.2]
    with x hx
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun u ↦ ?_
  have hall : ∀ u v : fiberSubspace sk x,
      ‖⟪disintOp sk T x u, v⟫_ℂ‖ ^ 2 ≤
        ‖T‖ ^ 2 * ‖u‖ ^ 2 * ‖v‖ ^ 2 := fun u v ↦ by
    have h1 : ∀ f : ℕ →₀ ℚ × ℚ, ∀ v : fiberSubspace sk x,
        ‖⟪disintOp sk T x (fiberSpanVec sk x (ratToComplexFinsupp f)), v⟫_ℂ‖ ^ 2 ≤
          ‖T‖ ^ 2 * ‖fiberSpanVec sk x (ratToComplexFinsupp f)‖ ^ 2 *
            ‖v‖ ^ 2 := fun f v ↦ by
      have hcl : IsClosed {v : fiberSubspace sk x |
          ‖⟪disintOp sk T x (fiberSpanVec sk x (ratToComplexFinsupp f)), v⟫_ℂ‖ ^ 2 ≤
            ‖T‖ ^ 2 * ‖fiberSpanVec sk x (ratToComplexFinsupp f)‖ ^ 2 * ‖v‖ ^ 2} :=
        isClosed_le ((continuous_const.inner continuous_id).norm.pow 2)
          (continuous_const.mul (continuous_norm.pow 2))
      exact DenseRange.induction_on (denseRange_ratFiberSpanVec sk x) v hcl fun g ↦ hx (f, g)
    have hcl : IsClosed {u : fiberSubspace sk x |
        ‖⟪disintOp sk T x u, v⟫_ℂ‖ ^ 2 ≤ ‖T‖ ^ 2 * ‖u‖ ^ 2 * ‖v‖ ^ 2} :=
      isClosed_le ((((continuous_id.comp (disintOp sk T x).continuous).inner
        continuous_const).norm).pow 2) ((continuous_const.mul (continuous_norm.pow 2)).mul
        continuous_const)
    exact DenseRange.induction_on (denseRange_ratFiberSpanVec sk x) u hcl fun f ↦ h1 f v
  have hself := hall u (disintOp sk T x u)
  rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal,
    abs_of_nonneg (norm_nonneg _), sq (‖disintOp sk T x u‖ ^ 2)] at hself
  by_cases h0 : ‖disintOp sk T x u‖ = 0
  · rw [h0]; positivity
  · have hpos : 0 < ‖disintOp sk T x u‖ ^ 2 :=
      sq_pos_of_pos (norm_pos_iff.mpr (norm_ne_zero_iff.mp h0))
    have hsq : ‖disintOp sk T x u‖ ^ 2 ≤ (‖T‖ * ‖u‖) ^ 2 := by
      have hle := le_of_mul_le_mul_right hself hpos
      simpa [mul_pow] using hle
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq

end FiberOperatorDisint

end VonNeumannAlgebra
