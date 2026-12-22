/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.BoundedVariation.OperatorBV.CancellingAdjugate
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.BumpFunction.Normed

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ParametricIntegral
import TauCeti.Analysis.Sobolev.Morrey.Basic
import TauCeti.MeasureTheory.Function.Lp.Duality
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Scaled Bump Kernel Decay and Morrey Approximation on Hyperplanes

For a finite-dimensional real inner product space `H` of dimension `n = dim_ℝ H ≥ 1` (`d = n + 1`),
this module proves the two tangential hyperplane convolution bounds underlying Van Schaftingen's
coarea-slice duality method:

1. **Tangential coordinate differentiation under a compactly supported scaled kernel**
   (`PaperLib.OperatorBV.iteratedCoordDerivFun_integral_compact_kernel`):
   `∂_{x'}^β (y' ↦ ∫_H K(z') φ(y' - s • z') dz') x' = ∫_H K(z') (∂^β φ)(x' - s • z') dz'`.
2. **Scaled bump derivative decay** (`PaperLib.OperatorBV.exists_scaled_bump_conv_deriv_bound`):
   mixed scale-tangential derivatives of `Ψ_g(σ, x') = ∫_H χ(z') g(x' - σ • z') dz'` of total order
   `a + |β| ≥ 1` decay as `σ^{1/d - a - |β|} ‖Dg‖_{L^d(H)}`.
3. **Morrey near-field bound** (`PaperLib.OperatorBV.exists_morrey_bump_sub_bound`):
   `‖g(x') - Ψ_g(τ, x')‖ₑ ≤ C τ^{1/d} ‖Dg‖_{L^d(H)}` via Morrey's inequality on `H` at `d > n`.

## Main results

* `PaperLib.OperatorBV.iteratedCoordDerivFun_integral_compact_kernel`
* `PaperLib.OperatorBV.exists_scaled_bump_conv_deriv_bound`
* `PaperLib.OperatorBV.exists_morrey_bump_sub_bound`

## References

* J. Van Schaftingen, *Limiting Sobolev inequalities for vector fields and canceling linear
  differential operators*, J. Eur. Math. Soc. (JEMS) 15 (2013), no. 3, 877–921.
* Pascal Steinke, *Inequalities for $\mathrm{BV}^{\mathbb{A}} $-Functions*, arXiv:2112.06019
  (2021) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open ContinuousLinearMap Filter MeasureTheory Metric OperatorBV Set TopologicalSpace TauCeti
open scoped ContDiff ENNReal InnerProductSpace NNReal Topology

namespace PaperLib.OperatorBV

section KernelAndMorrey

private theorem holderConjugate_finrank_succ (d : ℕ) (hd : 2 ≤ d) :
    ENNReal.HolderConjugate ((d : ℝ≥0∞) / ((d - 1 : ℕ) : ℝ≥0∞)) (d : ℝ≥0∞) := by
  rw [ENNReal.holderConjugate_iff]
  have hd0 : (d : ℝ≥0∞) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  have hd_top : (d : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top d
  have hd1_0 : ((d - 1 : ℕ) : ℝ≥0∞) ≠ 0 := by exact_mod_cast (show d - 1 ≠ 0 by omega)
  have hd1_top : ((d - 1 : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top (d - 1)
  rw [ENNReal.inv_div (.inl hd1_top) (.inl hd1_0)]
  calc ((d - 1 : ℕ) : ℝ≥0∞) / (d : ℝ≥0∞) + ((d : ℝ≥0∞))⁻¹
      = (((d - 1 : ℕ) : ℝ≥0∞) + 1) / (d : ℝ≥0∞) := by
        rw [div_eq_mul_inv, div_eq_mul_inv]; ring
    _ = (d : ℝ≥0∞) / (d : ℝ≥0∞) := by
        congr 1
        exact_mod_cast (show (d - 1) + 1 = d by omega)
    _ = 1 := ENNReal.div_self hd0 hd_top

private theorem lineDeriv_integral_compact_kernel {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    [MeasurableSpace H] [BorelSpace H]
    {K φ : H → ℝ} (hK : ContDiff ℝ ∞ K) (hKc : HasCompactSupport K)
    (hφ : ContDiff ℝ ∞ φ) (s : ℝ) (x' v : H) :
    lineDeriv ℝ (fun y' ↦ ∫ z', K z' * φ (y' - s • z')) x' v =
      ∫ z', K z' * lineDeriv ℝ φ (x' - s • z') v := by
  set k : Set H := tsupport K
  have hk : IsCompact k := hKc.isCompact
  have hmk : volume k ≠ ⊤ := hk.measure_lt_top.ne
  let F : H → H → ℝ := fun y' z' ↦ K z' * φ (y' - s • z')
  have hset_eq (y' : H) : ∫ z' in k, F y' z' = ∫ z', F y' z' :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun z' hz' ↦ by
      simp [F, image_eq_zero_of_notMem_tsupport hz']
  have hF_cd : ContDiff ℝ 1 F.uncurry := by
    have h1 : ContDiff ℝ ∞ (fun p : H × H ↦ K p.2) := hK.comp contDiff_snd
    have h2 : ContDiff ℝ ∞ (fun p : H × H ↦ φ (p.1 - s • p.2)) :=
      hφ.comp (contDiff_fst.sub (contDiff_snd.const_smul s))
    exact (h1.mul h2).of_le (by simp)
  have hfd := hasFDerivAt_integral_of_contDiffOn (μ := volume) (u := univ) Filter.univ_mem hk hmk
    Subset.rfl hF_cd.contDiffOn (x₀ := x')
  have hfd_full : HasFDerivAt (fun y' ↦ ∫ z', F y' z')
      (∫ z' in k, fderiv ℝ (fun y' ↦ F y' z') x') x' := by
    simpa only [funext hset_eq] using hfd
  rw [(hfd_full.hasLineDerivAt v).lineDeriv]
  have hint_fd : IntegrableOn (fun z' ↦ fderiv ℝ (fun y' ↦ F y' z') x') k volume := by
    have hcont : Continuous (fun z' : H ↦ fderiv ℝ (fun y' ↦ F y' z') x') := by
      have hf1 : ∀ z', fderiv ℝ (fun y' ↦ F y' z') x' = K z' • fderiv ℝ φ (x' - s • z') := by
        intro z'
        have hd1 : HasFDerivAt (fun y' : H ↦ φ (y' - s • z')) (fderiv ℝ φ (x' - s • z')) x' := by
          have hc := (hφ.differentiable (by simp) (x' - s • z')).hasFDerivAt.comp x'
            ((hasFDerivAt_id x').sub_const (s • z'))
          rwa [ContinuousLinearMap.comp_id] at hc
        exact (hd1.const_mul (K z')).fderiv
      simp_rw [hf1]
      exact hK.continuous.smul
        ((hφ.continuous_fderiv (by simp)).comp (continuous_const.sub (continuous_id.const_smul s)))
    exact hcont.continuousOn.integrableOn_compact hk
  change (ContinuousLinearMap.apply ℝ ℝ v) (∫ z' in k, fderiv ℝ (fun y' ↦ F y' z') x') = _
  rw [← (ContinuousLinearMap.apply ℝ ℝ v).integral_comp_comm hint_fd]
  have hp (z' : H) : (fderiv ℝ (fun y' ↦ F y' z') x') v =
      K z' * lineDeriv ℝ φ (x' - s • z') v := by
    have hd1 : HasFDerivAt (fun y' : H ↦ φ (y' - s • z')) (fderiv ℝ φ (x' - s • z')) x' := by
      have hc := (hφ.differentiable (by simp) (x' - s • z')).hasFDerivAt.comp x'
        ((hasFDerivAt_id x').sub_const (s • z'))
      rwa [ContinuousLinearMap.comp_id] at hc
    rw [(hd1.const_mul (K z')).fderiv, smul_apply, smul_eq_mul,
      (hφ.differentiable (by simp) _).lineDeriv_eq_fderiv]
  dsimp only [apply_apply]
  simp_rw [hp]
  exact setIntegral_eq_integral_of_forall_compl_eq_zero fun z' hz' ↦ by
    simp [image_eq_zero_of_notMem_tsupport hz']

/-- **Iterated coordinate differentiation under a compactly supported scaled kernel.**
For any smooth compactly supported kernel `K : H → ℝ`, smooth function `φ : H → ℝ`, scale `s : ℝ`,
and multi-index `β`, `iteratedCoordDerivFun β` commutes with integration against `K(z')` in the
translated argument `y' - s • z'`. -/
theorem iteratedCoordDerivFun_integral_compact_kernel {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    [MeasurableSpace H] [BorelSpace H]
    (β : Fin (Module.finrank ℝ H) → ℕ) {K φ : H → ℝ}
    (hK : ContDiff ℝ ∞ K) (hKc : HasCompactSupport K) (hφ : ContDiff ℝ ∞ φ) (s : ℝ) (x' : H) :
    iteratedCoordDerivFun β (fun y' ↦ ∫ z', K z' * φ (y' - s • z')) x' =
      ∫ z', K z' * iteratedCoordDerivFun β φ (x' - s • z') := by
  classical
  suffices ∀ (m : ℕ) (γ : Fin (Module.finrank ℝ H) → ℕ), (∑ i, γ i = m) →
      ContDiff ℝ ∞ (fun y' ↦ ∫ z', K z' * iteratedCoordDerivFun γ φ (y' - s • z')) ∧
      ∀ y' : H, iteratedCoordDerivFun γ (fun w' ↦ ∫ z', K z' * φ (w' - s • z')) y' =
        ∫ z', K z' * iteratedCoordDerivFun γ φ (y' - s • z') from
    (this (∑ i, β i) β rfl).2 x'
  have hbase_cd : ∀ {ψ : H → ℝ}, ContDiff ℝ ∞ ψ →
      ContDiff ℝ ∞ (fun y' ↦ ∫ z', K z' * ψ (y' - s • z')) := fun {ψ} hψ ↦ by
    set k : Set H := tsupport K
    have hset (y' : H) : ∫ z' in k, K z' * ψ (y' - s • z') = ∫ z', K z' * ψ (y' - s • z') :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun z' hz' ↦ by
        simp [image_eq_zero_of_notMem_tsupport hz']
    have hcd : ContDiff ℝ ∞ (Function.uncurry fun y' z' : H ↦ K z' * ψ (y' - s • z')) :=
      (hK.comp contDiff_snd).mul (hψ.comp (contDiff_fst.sub (contDiff_snd.const_smul s)))
    have hp := hcd.parametric_integral (μ := volume) hKc.isCompact Subset.rfl
      (hKc.isCompact.measure_lt_top (μ := volume)).ne
    rwa [funext hset] at hp
  intro m; induction m with
  | zero =>
    intro γ hγ
    have h0 : γ = 0 := funext fun i ↦ Nat.eq_zero_of_le_zero
      (hγ ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i))
    subst h0
    exact ⟨by simpa using hbase_cd hφ, fun y' ↦ by simp⟩
  | succ m ih =>
    intro γ hγ
    obtain ⟨i₀, hi₀⟩ : ∃ i, γ i ≠ 0 := by
      by_contra! hall; rw [Finset.sum_eq_zero fun i _ ↦ hall i] at hγ; omega
    let γ' := Function.update γ i₀ (γ i₀ - 1)
    have hγ_eq : γ = γ' + Pi.single i₀ 1 := funext fun j ↦ by
      by_cases hj : j = i₀
      · subst hj; simp only [γ', Pi.add_apply, Function.update_self, Pi.single_eq_same]; omega
      · simp [γ', hj]
    have hsum' : ∑ j, γ' j = m := by
      have h1 : ∑ j, γ j = ∑ j, γ' j + ∑ j, (Pi.single i₀ 1 : Fin _ → ℕ) j := by
        conv_lhs => rw [hγ_eq]; exact Finset.sum_add_distrib
      have h2 : ∑ j, (Pi.single i₀ 1 : Fin _ → ℕ) j = 1 := by simp [Pi.single_apply]
      omega
    obtain ⟨_, heq'⟩ := ih γ' hsum'
    refine ⟨hbase_cd (contDiff_iteratedCoordDerivFun γ hφ), fun y' ↦ ?_⟩
    rw [hγ_eq, iteratedCoordDerivFun_add_single γ' i₀ (hbase_cd hφ), funext heq']
    dsimp only
    rw [lineDeriv_integral_compact_kernel hK hKc (contDiff_iteratedCoordDerivFun γ' hφ) s y']
    refine integral_congr_ae (.of_forall fun z' ↦ ?_)
    rw [add_comm γ', iteratedCoordDerivFun_add (Pi.single i₀ 1) γ' hφ,
      iteratedCoordDerivFun_single]

private theorem deriv_scale_integral_compact_kernel {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    [MeasurableSpace H] [BorelSpace H]
    {K φ : H → ℝ} (hK : ContDiff ℝ ∞ K) (hKc : HasCompactSupport K)
    (hφ : ContDiff ℝ ∞ φ) (x' : H) (s : ℝ) :
    deriv (fun r : ℝ ↦ ∫ z', K z' * φ (x' - r • z')) s =
      ∑ i : Fin (Module.finrank ℝ H),
        ∫ z', (-⟪z', stdOrthonormalBasis ℝ H i⟫_ℝ * K z') *
          iteratedCoordDerivFun (Pi.single i 1) φ (x' - s • z') := by
  set k : Set H := tsupport K
  have hk : IsCompact k := hKc.isCompact
  have hmk : volume k ≠ ⊤ := hk.measure_lt_top.ne
  let F : ℝ → H → ℝ := fun r z' ↦ K z' * φ (x' - r • z')
  have hset_eq (r : ℝ) : ∫ z' in k, F r z' = ∫ z', F r z' :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun z' hz' ↦ by
      simp [F, image_eq_zero_of_notMem_tsupport hz']
  have hF_cd : ContDiff ℝ 1 F.uncurry := by
    have h1 : ContDiff ℝ ∞ (fun p : ℝ × H ↦ K p.2) := hK.comp contDiff_snd
    have h2 : ContDiff ℝ ∞ (fun p : ℝ × H ↦ φ (x' - p.1 • p.2)) :=
      hφ.comp (contDiff_const.sub (contDiff_fst.smul contDiff_snd))
    exact (h1.mul h2).of_le (by simp)
  have hfd := hasFDerivAt_integral_of_contDiffOn (μ := volume) (u := univ) Filter.univ_mem hk hmk
    Subset.rfl hF_cd.contDiffOn (x₀ := s)
  have hfd_full : HasFDerivAt (fun r ↦ ∫ z', F r z')
      (∫ z' in k, fderiv ℝ (fun r ↦ F r z') s) s := by
    simpa only [funext hset_eq] using hfd
  rw [hfd_full.hasDerivAt.deriv]
  set b := stdOrthonormalBasis ℝ H
  have hfd_eq (z' : H) : fderiv ℝ (fun r ↦ F r z') s =
      ContinuousLinearMap.toSpanSingleton ℝ (K z' * fderiv ℝ φ (x' - s • z') (-z')) := by
    have hpath : HasDerivAt (fun r : ℝ ↦ x' - r • z') (-z') s := by
      have hc : HasDerivAt (fun r : ℝ ↦ x' - r • z') (0 - (1 : ℝ) • z') s :=
        (hasDerivAt_const s x').sub ((hasDerivAt_id s).smul_const z')
      rwa [one_smul, zero_sub] at hc
    exact ((((hφ.differentiable (by simp) (x' - s • z')).hasFDerivAt.comp_hasDerivAt s
      hpath)).const_mul (K z')).hasFDerivAt.fderiv
  have hp_fderiv (z' : H) : fderiv ℝ (fun r : ℝ ↦ F r z') s 1 =
      ∑ i : Fin (Module.finrank ℝ H),
        (-⟪z', b i⟫_ℝ * K z') * iteratedCoordDerivFun (Pi.single i 1) φ (x' - s • z') := by
    rw [hfd_eq z', ContinuousLinearMap.toSpanSingleton_apply, one_smul, map_neg, mul_neg]
    conv_lhs => arg 1; arg 2; arg 2; rw [← b.sum_repr' z']
    simp only [map_sum, map_smul, smul_eq_mul, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [iteratedCoordDerivFun_single]
    dsimp only
    rw [(hφ.differentiable (by simp) _).lineDeriv_eq_fderiv, real_inner_comm]
    ring
  have hint_fd : IntegrableOn (fun z' ↦ fderiv ℝ (fun r ↦ F r z') s) k volume := by
    have hcont : Continuous (fun z' : H ↦ fderiv ℝ (fun r ↦ F r z') s) := by
      have hts (c : ℝ) :
          ContinuousLinearMap.toSpanSingleton ℝ c = c • ContinuousLinearMap.id ℝ ℝ := by
        ext; simp [mul_comm]
      simp_rw [hfd_eq, hts]
      exact (hK.continuous.mul (((hφ.continuous_fderiv (by simp)).comp
        (continuous_const.sub (continuous_id.const_smul s))).clm_apply continuous_id.neg)).smul
        continuous_const
    exact hcont.continuousOn.integrableOn_compact hk
  change (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)) (∫ z' in k, fderiv ℝ (fun r ↦ F r z') s) = _
  rw [← (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).integral_comp_comm hint_fd]
  change ∫ z' in k, fderiv ℝ (fun r ↦ F r z') s 1 = _
  simp_rw [hp_fderiv]
  have hfull : ∫ z' in k, (∑ i, (-⟪z', b i⟫_ℝ * K z') *
        iteratedCoordDerivFun (Pi.single i 1) φ (x' - s • z')) =
      ∫ z', ∑ i, (-⟪z', b i⟫_ℝ * K z') *
        iteratedCoordDerivFun (Pi.single i 1) φ (x' - s • z') :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun z' hz' ↦ by
      simp [image_eq_zero_of_notMem_tsupport hz']
  rw [hfull, integral_finsetSum]
  intro i _
  exact (((continuous_id.inner continuous_const).neg.mul hK.continuous).mul
    ((contDiff_iteratedCoordDerivFun _ hφ).continuous.comp
      (continuous_const.sub (continuous_id.const_smul s)))).integrable_of_hasCompactSupport
    ((hKc.mul_left).mul_right)

private theorem exists_scale_iteratedDeriv_kernels {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    [MeasurableSpace H] [BorelSpace H]
    {K₀ : H → ℝ} (hK₀ : ContDiff ℝ ∞ K₀) (hK₀c : HasCompactSupport K₀) (a : ℕ) :
    ∃ K : (Fin (Module.finrank ℝ H) → ℕ) → (H → ℝ),
      (∀ γ, ContDiff ℝ ∞ (K γ) ∧ HasCompactSupport (K γ)) ∧
      ∀ {φ : H → ℝ}, ContDiff ℝ ∞ φ → ∀ (x' : H) (s : ℝ),
        iteratedDeriv a (fun r ↦ ∫ z', K₀ z' * φ (x' - r • z')) s =
          ∑ γ ∈ multiIndicesEq (Module.finrank ℝ H) a,
            ∫ z', K γ z' * iteratedCoordDerivFun γ φ (x' - s • z') := by
  classical
  let n := Module.finrank ℝ H
  let b := stdOrthonormalBasis ℝ H
  induction a with
  | zero =>
    refine ⟨fun _ ↦ K₀, fun _ ↦ ⟨hK₀, hK₀c⟩, fun {φ} _ x' s ↦ ?_⟩
    have h0_mem : (0 : Fin n → ℕ) ∈ multiIndicesEq n 0 := by simp
    rw [iteratedDeriv_zero, Finset.sum_eq_single 0]
    · simp
    · intro γ hγ hne
      exfalso; apply hne
      have hs0 : ∑ i, γ i = 0 := mem_multiIndicesEq.mp hγ
      exact funext fun i ↦ Nat.eq_zero_of_le_zero
        (hs0 ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i))
    · intro h; exact absurd h0_mem h
  | succ a ih =>
    obtain ⟨K, hK_reg, hK_eq⟩ := ih
    let K' : (Fin n → ℕ) → (H → ℝ) := fun δ z' ↦
      ∑ γ ∈ multiIndicesEq n a, ∑ i : Fin n,
        if γ + Pi.single i 1 = δ then -⟪z', b i⟫_ℝ * K γ z' else 0
    have hcs_sum {ι : Type} (s : Finset ι) (g : ι → H → ℝ)
        (hg : ∀ j ∈ s, HasCompactSupport (g j)) :
        HasCompactSupport (fun z' ↦ ∑ j ∈ s, g j z') :=
      HasCompactSupport.intro (s.isCompact_biUnion fun j hj ↦ (hg j hj).isCompact) fun z' hz' ↦
        Finset.sum_eq_zero fun j hj ↦ image_eq_zero_of_notMem_tsupport fun hmem ↦
          hz' (Set.mem_biUnion hj hmem)
    have hK'_reg (δ : Fin n → ℕ) : ContDiff ℝ ∞ (K' δ) ∧ HasCompactSupport (K' δ) := by
      refine ⟨?_, ?_⟩
      · dsimp only [K']
        refine ContDiff.sum fun γ _ ↦ ContDiff.sum fun i _ ↦ ?_
        split_ifs
        · exact (-(innerSLFlip ℝ (b i))).contDiff.mul (hK_reg γ).1
        · exact contDiff_const
      · dsimp only [K']
        refine hcs_sum (multiIndicesEq n a) _ fun γ _ ↦ hcs_sum Finset.univ _ fun i _ ↦ ?_
        split_ifs
        · exact (hK_reg γ).2.mul_left
        · exact HasCompactSupport.zero
    refine ⟨K', hK'_reg, fun {φ} hφ x' s ↦ ?_⟩
    rw [iteratedDeriv_succ, funext (hK_eq hφ x')]
    have hcd_term (γ : Fin n → ℕ) : ContDiff ℝ ∞
        (fun r : ℝ ↦ ∫ z', K γ z' * iteratedCoordDerivFun γ φ (x' - r • z')) := by
      set k := tsupport (K γ)
      have hset (r : ℝ) : ∫ z' in k, K γ z' * iteratedCoordDerivFun γ φ (x' - r • z') =
          ∫ z', K γ z' * iteratedCoordDerivFun γ φ (x' - r • z') :=
        setIntegral_eq_integral_of_forall_compl_eq_zero fun z' hz' ↦ by
          simp [image_eq_zero_of_notMem_tsupport hz']
      have hcd_u : ContDiff ℝ ∞
          (Function.uncurry fun (r : ℝ) (z' : H) ↦
            K γ z' * iteratedCoordDerivFun γ φ (x' - r • z')) :=
        ((hK_reg γ).1.comp contDiff_snd).mul
          ((contDiff_iteratedCoordDerivFun γ hφ).comp
            (contDiff_const.sub (contDiff_fst.smul contDiff_snd)))
      have hp := hcd_u.parametric_integral (μ := volume)
        (hK_reg γ).2.isCompact Subset.rfl ((hK_reg γ).2.isCompact.measure_lt_top (μ := volume)).ne
      rwa [funext hset] at hp
    have hdiff_sum : deriv (fun r ↦ ∑ γ ∈ multiIndicesEq n a,
          ∫ z', K γ z' * iteratedCoordDerivFun γ φ (x' - r • z')) s =
        ∑ γ ∈ multiIndicesEq n a,
          deriv (fun r ↦ ∫ z', K γ z' * iteratedCoordDerivFun γ φ (x' - r • z')) s := by
      have hd : HasDerivAt (fun r ↦ ∑ γ ∈ multiIndicesEq n a,
          ∫ z', K γ z' * iteratedCoordDerivFun γ φ (x' - r • z'))
          (∑ γ ∈ multiIndicesEq n a,
            deriv (fun r ↦ ∫ z', K γ z' * iteratedCoordDerivFun γ φ (x' - r • z')) s) s := by
        have hd0 := HasDerivAt.sum fun γ (_ : γ ∈ multiIndicesEq n a) ↦
          ((hcd_term γ).differentiable (by simp) s).hasDerivAt
        rwa [Finset.sum_fn] at hd0
      exact hd.deriv
    rw [hdiff_sum]
    have hstep (γ : Fin n → ℕ) :
        deriv (fun r ↦ ∫ z', K γ z' * iteratedCoordDerivFun γ φ (x' - r • z')) s =
          ∑ i : Fin n, ∫ z', (-⟪z', b i⟫_ℝ * K γ z') *
            iteratedCoordDerivFun (γ + Pi.single i 1) φ (x' - s • z') := by
      rw [deriv_scale_integral_compact_kernel (hK_reg γ).1 (hK_reg γ).2
        (contDiff_iteratedCoordDerivFun γ hφ) x' s]
      refine Finset.sum_congr rfl fun i _ ↦ integral_congr_ae (.of_forall fun z' ↦ ?_)
      rw [add_comm γ, iteratedCoordDerivFun_add (Pi.single i 1) γ hφ]
    simp_rw [hstep]
    symm
    have hint_gi (γ : Fin n → ℕ) (i : Fin n) (δ : Fin n → ℕ) :
        Integrable (fun z' ↦ if γ + Pi.single i 1 = δ then
          (-⟪z', b i⟫_ℝ * K γ z') * iteratedCoordDerivFun δ φ (x' - s • z') else 0) volume := by
      split_ifs
      · exact (((continuous_id.inner continuous_const).neg.mul (hK_reg γ).1.continuous).mul
          ((contDiff_iteratedCoordDerivFun δ hφ).continuous.comp
            (continuous_const.sub (continuous_id.const_smul s)))).integrable_of_hasCompactSupport
          (((hK_reg γ).2.mul_left).mul_right)
      · exact integrable_zero _ _ _
    have hexpand (δ : Fin n → ℕ) :
        ∫ z', K' δ z' * iteratedCoordDerivFun δ φ (x' - s • z') =
          ∑ γ ∈ multiIndicesEq n a, ∑ i : Fin n,
            if γ + Pi.single i 1 = δ then
              ∫ z', (-⟪z', b i⟫_ℝ * K γ z') * iteratedCoordDerivFun δ φ (x' - s • z')
            else 0 := by
      simp only [K', Finset.sum_mul, ite_mul, zero_mul]
      rw [integral_finsetSum _ fun γ _ ↦ integrable_finsetSum _ fun i _ ↦ hint_gi γ i δ]
      refine Finset.sum_congr rfl fun γ _ ↦ ?_
      rw [integral_finsetSum _ fun i _ ↦ hint_gi γ i δ]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      split_ifs <;> simp
    simp_rw [hexpand]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun γ hγ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hmem : γ + Pi.single i 1 ∈ multiIndicesEq n (a + 1) := by
      rw [mem_multiIndicesEq, Pi.add_def, Finset.sum_add_distrib, mem_multiIndicesEq.mp hγ]
      simp [Pi.single_apply]
    rw [Finset.sum_ite_eq, ite_eq_left_iff.mpr fun h ↦ absurd hmem h]

private theorem eLpNorm_comp_affine_scale {H F : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    [MeasurableSpace H] [BorelSpace H] [NormedAddCommGroup F]
    {h : H → F} (hh : AEStronglyMeasurable h volume)
    (x' : H) {σ : ℝ} (hσ : 0 < σ) {p : ℝ≥0∞} (hp0 : p ≠ 0) :
    eLpNorm (fun z' : H ↦ h (x' - σ • z')) p volume =
      ENNReal.ofReal (σ ^ (-(Module.finrank ℝ H : ℝ) / p.toReal)) * eLpNorm h p volume := by
  let T : H ≃L[ℝ] H :=
    ContinuousLinearEquiv.smulLeft (Units.mk0 (-σ) (neg_ne_zero.mpr hσ.ne'))
  have hT_apply (z' : H) : x' + T z' = x' - σ • z' := by
    change x' + (-σ) • z' = x' - σ • z'
    rw [neg_smul, sub_eq_add_neg]
  have hdet : LinearMap.det (T : H →ₗ[ℝ] H) = (-σ) ^ Module.finrank ℝ H := by
    change LinearMap.det ((-σ) • LinearMap.id (R := ℝ) (M := H)) = _
    rw [LinearMap.det_smul, LinearMap.det_id, mul_one]
  have habs_inv : |(LinearMap.det (T : H →ₗ[ℝ] H))⁻¹| = (σ ^ Module.finrank ℝ H)⁻¹ := by
    rw [hdet, abs_inv, abs_pow, abs_neg, abs_of_pos hσ]
  have hmap := Measure.map_affine_addHaar_eq_smul (volume : Measure H) T x'
  rw [habs_inv] at hmap
  have hemb : MeasurableEmbedding (fun z' : H ↦ x' + T z') :=
    (T.toHomeomorph.trans (Homeomorph.addLeft x')).measurableEmbedding
  have hpull : eLpNorm h p ((volume : Measure H).map (fun z' : H ↦ x' + T z')) =
      eLpNorm (fun z' : H ↦ h (x' + T z')) p volume := by
    rw [eLpNorm_map_measure (by rw [hmap]; exact hh.smul_measure _) hemb.measurable.aemeasurable]
    rfl
  have hc0 : ENNReal.ofReal ((σ ^ Module.finrank ℝ H)⁻¹) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (inv_pos.mpr (pow_pos hσ _))).ne'
  have _ := hp0
  simp_rw [← hT_apply]
  rw [← hpull, hmap, eLpNorm_smul_measure_of_ne_zero hc0, smul_eq_mul, one_div,
    ENNReal.ofReal_rpow_of_pos (inv_pos.mpr (pow_pos hσ _))]
  congr 2
  rw [inv_eq_one_div, Real.div_rpow zero_le_one (pow_nonneg hσ.le _), Real.one_rpow,
    ← Real.rpow_natCast, ← Real.rpow_mul hσ.le, one_div, ← Real.rpow_neg hσ.le, ENNReal.toReal_inv]
  ring_nf

/-- **Uniform derivative decay for growing-scale tangential convolutions.**
For `dim_ℝ H ≥ 1`, `d = dim_ℝ H + 1`, a normalized bump `ρ.normed volume`, and any `a : ℕ` and
multi-index `β` with `1 ≤ a + ∑ i, β i`, the mixed scale-tangential derivative of
`Ψ_g(σ, x') = ∫_H ρ.normed volume z' * g(x' - σ • z') dz'` is bounded by
`C * σ^{1/d - a - |β|} * ‖Dg‖_{L^d(H)}` for every smooth `g : H → ℝ` and `σ > 0`. -/
theorem exists_scaled_bump_conv_deriv_bound {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    [MeasurableSpace H] [BorelSpace H]
    (hH : 1 ≤ Module.finrank ℝ H) (ρ : ContDiffBump (0 : H))
    (a : ℕ) (β : Fin (Module.finrank ℝ H) → ℕ) (haβ : 1 ≤ a + ∑ i, β i) :
    ∃ C : ℝ, 0 < C ∧ ∀ {g : H → ℝ}, ContDiff ℝ ∞ g → ∀ (σ : ℝ), 0 < σ → ∀ x' : H,
      ‖iteratedDeriv a
          (fun s ↦ iteratedCoordDerivFun β
            (fun y' ↦ ∫ z', ρ.normed volume z' * g (y' - s • z')) x') σ‖ₑ ≤
        ENNReal.ofReal C *
          ENNReal.ofReal
            (σ ^ ((1 : ℝ) / ((Module.finrank ℝ H + 1 : ℕ) : ℝ) - (a : ℝ) -
              ((∑ i, β i : ℕ) : ℝ))) *
          eLpNorm (fderiv ℝ g) ((Module.finrank ℝ H + 1 : ℕ) : ℝ≥0∞) volume := by
  classical
  let n := Module.finrank ℝ H
  let d := n + 1
  have hd2 : 2 ≤ d := by dsimp only [d, n]; omega
  let _ : ENNReal.HolderConjugate ((d : ℝ≥0∞) / ((d - 1 : ℕ) : ℝ≥0∞)) (d : ℝ≥0∞) :=
    holderConjugate_finrank_succ d hd2
  obtain ⟨K, hK_reg, hK_eq⟩ := exists_scale_iteratedDeriv_kernels (H := H)
    ρ.contDiff_normed (ρ.hasCompactSupport_normed (μ := volume)) a
  let p_dual : ℝ≥0∞ := (d : ℝ≥0∞) / ((d - 1 : ℕ) : ℝ≥0∞)
  have hK_lp (γ : Fin n → ℕ) (α' : Fin n → ℕ) :
      eLpNorm (iteratedCoordDerivFun α' (K γ)) p_dual volume ≠ ⊤ := by
    have hcd := contDiff_iteratedCoordDerivFun α' (hK_reg γ).1
    have hcs := hasCompactSupport_iteratedCoordDerivFun α' (hK_reg γ).1 (hK_reg γ).2
    exact (hcd.continuous.memLp_of_hasCompactSupport hcs (μ := volume) (p := p_dual)).eLpNorm_ne_top
  have hsplit (γ : Fin n → ℕ) (hγ : γ ∈ multiIndicesEq n a) :
      ∃ (i₀ : Fin n) (α' : Fin n → ℕ),
        γ + β = α' + Pi.single i₀ 1 ∧ ∑ i, α' i = a + (∑ i, β i) - 1 := by
    have hsum : ∑ i, (γ i + β i) = a + ∑ i, β i := by
      rw [Finset.sum_add_distrib, mem_multiIndicesEq.mp hγ]
    obtain ⟨i₀, hi₀⟩ : ∃ i, γ i + β i ≠ 0 := by
      by_contra! hall
      have h0 : ∑ i, (γ i + β i) = 0 := Finset.sum_eq_zero fun i _ ↦ hall i
      omega
    have hi₀_pos : 1 ≤ (γ + β) i₀ := Nat.one_le_iff_ne_zero.mpr hi₀
    let α' := Function.update (γ + β) i₀ ((γ + β) i₀ - 1)
    have heq : γ + β = α' + Pi.single i₀ 1 := funext fun j ↦ by
      by_cases hj : j = i₀
      · subst hj; simp only [α', Pi.add_apply, Function.update_self, Pi.single_eq_same]; omega
      · simp [α', hj]
    refine ⟨i₀, α', heq, ?_⟩
    have h1 : ∑ j, (γ j + β j) = ∑ j, α' j + ∑ j, (Pi.single i₀ 1 : Fin n → ℕ) j := by
      change ∑ j, (γ + β) j = _
      rw [heq]; exact Finset.sum_add_distrib
    have h2 : ∑ j, (Pi.single i₀ 1 : Fin n → ℕ) j = 1 := by simp [Pi.single_apply]
    omega
  choose! i₀ α' hα'_eq hα'_sum using hsplit
  let C₀ : ℝ := ∑ γ ∈ multiIndicesEq n a,
    (eLpNorm (iteratedCoordDerivFun (α' γ) (K γ)) p_dual volume).toReal
  have hC₀_nonneg : 0 ≤ C₀ := Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg
  refine ⟨C₀ + 1, by positivity, fun {g} hg σ hσ x' ↦ ?_⟩
  have hfun_eq : (fun s : ℝ ↦ iteratedCoordDerivFun β
        (fun y' ↦ ∫ z', ρ.normed volume z' * g (y' - s • z')) x') =
      fun s : ℝ ↦ ∫ z', ρ.normed volume z' * iteratedCoordDerivFun β g (x' - s • z') :=
    funext fun s ↦ iteratedCoordDerivFun_integral_compact_kernel β
      ρ.contDiff_normed (ρ.hasCompactSupport_normed (μ := volume)) hg s x'
  rw [hfun_eq, hK_eq (contDiff_iteratedCoordDerivFun β hg) x' σ]
  have hterm_bd (γ : Fin n → ℕ) (hγ : γ ∈ multiIndicesEq n a) :
      ‖∫ z', K γ z' * iteratedCoordDerivFun γ (iteratedCoordDerivFun β g) (x' - σ • z')‖ₑ ≤
        eLpNorm (iteratedCoordDerivFun (α' γ) (K γ)) p_dual volume *
          ENNReal.ofReal (σ ^ ((1 : ℝ) / (d : ℝ) - (a : ℝ) - ((∑ i, β i : ℕ) : ℝ))) *
          eLpNorm (fderiv ℝ g) (d : ℝ≥0∞) volume := by
    set i₁ := i₀ γ hγ
    set α₁ := α' γ
    let h : H → ℝ := iteratedCoordDerivFun (Pi.single i₁ 1) g
    have hh_cd : ContDiff ℝ ∞ h := contDiff_iteratedCoordDerivFun _ hg
    have hderiv_eq (z' : H) :
        iteratedCoordDerivFun γ (iteratedCoordDerivFun β g) (x' - σ • z') =
          iteratedCoordDerivFun α₁ h (x' - σ • z') := by
      rw [← iteratedCoordDerivFun_add γ β hg, hα'_eq γ hγ,
        iteratedCoordDerivFun_add α₁ (Pi.single i₁ 1) hg]
    simp_rw [hderiv_eq]
    have h1σ : 1 + σ ≠ 0 := by linarith
    let y₀ : H := (1 + σ)⁻¹ • x'
    have haff_pt (z' : H) : (1 - (-σ)) • y₀ + (-σ) • z' = x' - σ • z' := by
      have h1 : (1 - -σ) * (1 + σ)⁻¹ = 1 := by
        rw [sub_neg_eq_add]; exact mul_inv_cancel₀ h1σ
      dsimp only [y₀]
      rw [smul_smul, h1, one_smul, neg_smul, sub_eq_add_neg]
    have hchain (z' : H) :
        iteratedCoordDerivFun α₁ (fun w' ↦ h (x' - σ • w')) z' =
          (-σ) ^ (∑ i, α₁ i) * iteratedCoordDerivFun α₁ h (x' - σ • z') := by
      have hc := iteratedCoordDerivFun_comp_affine α₁ hh_cd y₀ z' (-σ)
      simpa only [haff_pt, smul_eq_mul] using hc
    have hpow_ne : (-σ) ^ (∑ i, α₁ i) ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr hσ.ne')
    have hrewrite (z' : H) :
        K γ z' * iteratedCoordDerivFun α₁ h (x' - σ • z') =
          ((-σ) ^ (∑ i, α₁ i))⁻¹ *
            (K γ z' • iteratedCoordDerivFun α₁ (fun w' ↦ h (x' - σ • w')) z') := by
      rw [hchain z', smul_eq_mul]; field_simp
    simp_rw [hrewrite]
    have hh_sub_cd : ContDiff ℝ ∞ (fun w' ↦ h (x' - σ • w')) :=
      hh_cd.comp (contDiff_const.sub (contDiff_id.const_smul σ))
    rw [integral_const_mul,
      integral_smul_iteratedCoordDerivFun_eq volume α₁ (hK_reg γ).1 (hK_reg γ).2 hh_sub_cd,
      smul_eq_mul, ← mul_assoc]
    have hsign : ((-σ) ^ (∑ i, α₁ i))⁻¹ * (-1 : ℝ) ^ (∑ i, α₁ i) =
        (σ ^ (∑ i, α₁ i))⁻¹ := by
      have hns : (-σ) ^ (∑ i, α₁ i) = (-1 : ℝ) ^ (∑ i, α₁ i) * σ ^ (∑ i, α₁ i) := by
        rw [← mul_pow]; ring_nf
      have hneg1_ne : (-1 : ℝ) ^ (∑ i, α₁ i) ≠ 0 := pow_ne_zero _ (by norm_num)
      rw [hns, mul_inv, mul_comm ((-1 : ℝ) ^ _)⁻¹, mul_assoc, inv_mul_cancel₀ hneg1_ne, mul_one]
    rw [hsign]
    simp_rw [smul_eq_mul]
    rw [eNorm_mul, Real.eNorm_of_nonneg (inv_nonneg.mpr (pow_nonneg hσ.le _))]
    have hholder : ‖∫ z', iteratedCoordDerivFun α₁ (K γ) z' * h (x' - σ • z')‖ₑ ≤
        eLpNorm (iteratedCoordDerivFun α₁ (K γ)) p_dual volume *
          eLpNorm (fun z' ↦ h (x' - σ • z')) (d : ℝ≥0∞) volume :=
      TauCeti.enorm_integral_mul_le (μ := volume) (p := p_dual) (q := (d : ℝ≥0∞))
    have hd_ne0 : (d : ℝ≥0∞) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
    have hscale := eLpNorm_comp_affine_scale hh_cd.continuous.aestronglyMeasurable x' hσ hd_ne0
    rw [ENNReal.toReal_natCast] at hscale
    have hh_le_Dg : eLpNorm h (d : ℝ≥0∞) volume ≤ eLpNorm (fderiv ℝ g) (d : ℝ≥0∞) volume := by
      refine eLpNorm_mono hh_cd.continuous.aestronglyMeasurable fun w' ↦ ?_
      dsimp only [h]
      rw [iteratedCoordDerivFun_single]
      dsimp only
      rw [(hg.differentiable (by simp) w').lineDeriv_eq_fderiv]
      simpa [(stdOrthonormalBasis ℝ H).orthonormal.1 i₁] using
        (fderiv ℝ g w').le_opNorm (stdOrthonormalBasis ℝ H i₁)
    have hexp_eq :
        ENNReal.ofReal ((σ ^ (∑ i, α₁ i))⁻¹) * ENNReal.ofReal (σ ^ (-(n : ℝ) / (d : ℝ))) =
          ENNReal.ofReal (σ ^ ((1 : ℝ) / (d : ℝ) - (a : ℝ) - ((∑ i, β i : ℕ) : ℝ))) := by
      rw [← ENNReal.ofReal_mul (inv_nonneg.mpr (pow_nonneg hσ.le _)), ← Real.rpow_natCast,
        ← Real.rpow_neg hσ.le, ← Real.rpow_add hσ]
      congr 2
      have hsum1 : ((∑ i, α₁ i : ℕ) : ℝ) = (a : ℝ) + ((∑ i, β i : ℕ) : ℝ) - 1 := by
        rw [hα'_sum γ hγ, Nat.cast_sub haβ, Nat.cast_add, Nat.cast_one]
      have hnd : (d : ℝ) = (n : ℝ) + 1 := by exact_mod_cast (rfl : d = n + 1)
      have hd_pos : (0 : ℝ) < d := by positivity
      rw [hsum1]; field_simp; linarith
    calc ENNReal.ofReal ((σ ^ (∑ i, α₁ i))⁻¹) *
          ‖∫ z', iteratedCoordDerivFun α₁ (K γ) z' * h (x' - σ • z')‖ₑ
        ≤ ENNReal.ofReal ((σ ^ (∑ i, α₁ i))⁻¹) *
            (eLpNorm (iteratedCoordDerivFun α₁ (K γ)) p_dual volume *
              (ENNReal.ofReal (σ ^ (-(n : ℝ) / (d : ℝ))) * eLpNorm h (d : ℝ≥0∞) volume)) := by
          gcongr; exact hholder.trans_eq (by rw [hscale])
      _ = eLpNorm (iteratedCoordDerivFun α₁ (K γ)) p_dual volume *
            (ENNReal.ofReal ((σ ^ (∑ i, α₁ i))⁻¹) * ENNReal.ofReal (σ ^ (-(n : ℝ) / (d : ℝ)))) *
            eLpNorm h (d : ℝ≥0∞) volume := by ring
      _ ≤ eLpNorm (iteratedCoordDerivFun α₁ (K γ)) p_dual volume *
            ENNReal.ofReal (σ ^ ((1 : ℝ) / (d : ℝ) - (a : ℝ) - ((∑ i, β i : ℕ) : ℝ))) *
            eLpNorm (fderiv ℝ g) (d : ℝ≥0∞) volume := by
          rw [hexp_eq]; gcongr
  calc ‖∑ γ ∈ multiIndicesEq n a,
          ∫ z', K γ z' * iteratedCoordDerivFun γ (iteratedCoordDerivFun β g) (x' - σ • z')‖ₑ
      ≤ ∑ γ ∈ multiIndicesEq n a,
          ‖∫ z', K γ z' * iteratedCoordDerivFun γ (iteratedCoordDerivFun β g) (x' - σ • z')‖ₑ :=
        eNorm_sum_le _ _
    _ ≤ ∑ γ ∈ multiIndicesEq n a,
          eLpNorm (iteratedCoordDerivFun (α' γ) (K γ)) p_dual volume *
            ENNReal.ofReal (σ ^ ((1 : ℝ) / (d : ℝ) - (a : ℝ) - ((∑ i, β i : ℕ) : ℝ))) *
            eLpNorm (fderiv ℝ g) (d : ℝ≥0∞) volume :=
        Finset.sum_le_sum hterm_bd
    _ = (∑ γ ∈ multiIndicesEq n a,
          eLpNorm (iteratedCoordDerivFun (α' γ) (K γ)) p_dual volume) *
          ENNReal.ofReal (σ ^ ((1 : ℝ) / (d : ℝ) - (a : ℝ) - ((∑ i, β i : ℕ) : ℝ))) *
          eLpNorm (fderiv ℝ g) (d : ℝ≥0∞) volume := by
        simp_rw [← Finset.sum_mul]
    _ ≤ ENNReal.ofReal (C₀ + 1) *
          ENNReal.ofReal (σ ^ ((1 : ℝ) / (d : ℝ) - (a : ℝ) - ((∑ i, β i : ℕ) : ℝ))) *
          eLpNorm (fderiv ℝ g) (d : ℝ≥0∞) volume := by
        gcongr
        have hsum_eq : ∑ γ ∈ multiIndicesEq n a,
            eLpNorm (iteratedCoordDerivFun (α' γ) (K γ)) p_dual volume = ENNReal.ofReal C₀ := by
          dsimp only [C₀]
          rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ ENNReal.toReal_nonneg]
          exact Finset.sum_congr rfl fun γ _ ↦ (ENNReal.ofReal_toReal (hK_lp γ (α' γ))).symm
        rw [hsum_eq]
        exact ENNReal.ofReal_le_ofReal (by linarith)

/-- **Morrey near-field approximation on hyperplanes.**
For `dim_ℝ H ≥ 1`, `d = dim_ℝ H + 1`, and a normalized smooth bump `ρ` supported in the unit ball
(`ρ.rOut ≤ 1`), there exists `C > 0` such that
`‖g x' - ∫_H ρ.normed volume z' * g(x' - τ • z') dz'‖ₑ ≤ C * τ^{1/d} * ‖Dg‖_{L^d(H)}`
for every smooth `g : H → ℝ`, `τ > 0`, and `x' ∈ H`. -/
theorem exists_morrey_bump_sub_bound {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    [MeasurableSpace H] [BorelSpace H]
    (hH : 1 ≤ Module.finrank ℝ H) (ρ : ContDiffBump (0 : H)) (hρ : ρ.rOut ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ {g : H → ℝ}, ContDiff ℝ ∞ g → ∀ (τ : ℝ), 0 < τ → ∀ x' : H,
      ‖g x' - ∫ z', ρ.normed volume z' * g (x' - τ • z')‖ₑ ≤
        ENNReal.ofReal C *
          ENNReal.ofReal (τ ^ ((1 : ℝ) / ((Module.finrank ℝ H + 1 : ℕ) : ℝ))) *
          eLpNorm (fderiv ℝ g) ((Module.finrank ℝ H + 1 : ℕ) : ℝ≥0∞) volume := by
  set n := Module.finrank ℝ H
  set d := n + 1
  let p_nn : ℝ≥0 := (d : ℝ≥0)
  have hp_lt : (n : ℝ≥0) < p_nn := by
    dsimp only [p_nn, d]; exact_mod_cast Nat.lt_succ_self n
  set m1 : ℝ := (volume : Measure H).real (ball (0 : H) 1)
  set K_mor : ℝ := (n : ℝ) * m1 * ((p_nn : ℝ) - 1) / ((p_nn : ℝ) - (n : ℝ))
  set C₀ : ℝ := 2 ^ (n + 1) / ((n : ℝ) * m1) *
    K_mor ^ (1 - 1 / (p_nn : ℝ)) * 2 ^ ((1 : ℝ) / (d : ℝ))
  have hK_nonneg : 0 ≤ K_mor := by
    have hp_sub : (p_nn : ℝ) - (n : ℝ) = 1 := by simp only [p_nn, d]; push_cast; ring
    have hp1 : 0 ≤ (p_nn : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (p_nn : ℝ) := by
        dsimp only [p_nn]; exact_mod_cast (show 2 ≤ d by omega)
      linarith
    dsimp only [K_mor]
    rw [hp_sub, div_one]
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg n) measureReal_nonneg) hp1
  have hC₀_nonneg : 0 ≤ C₀ :=
    mul_nonneg (mul_nonneg (div_nonneg (by positivity)
      (mul_nonneg (Nat.cast_nonneg n) measureReal_nonneg)) (Real.rpow_nonneg hK_nonneg _))
      (by positivity)
  refine ⟨C₀ + 1, by positivity, fun {g} hg τ hτ x' ↦ ?_⟩
  have hint1 : Integrable (fun z' : H ↦ ρ.normed volume z' * g x') volume :=
    ρ.integrable_normed.mul_const (g x')
  have hint2 : Integrable (fun z' : H ↦ ρ.normed volume z' * g (x' - τ • z')) volume :=
    ((ρ.contDiff_normed (n := 1)).continuous.mul
      (hg.continuous.comp
        (continuous_const.sub (continuous_id.const_smul τ)))).integrable_of_hasCompactSupport
      (ρ.hasCompactSupport_normed (μ := volume)).mul_right
  have hdiff_eq : g x' - ∫ z', ρ.normed volume z' * g (x' - τ • z') =
      ∫ z', ρ.normed volume z' * (g x' - g (x' - τ • z')) := by
    have h1 : g x' = ∫ z', ρ.normed volume z' * g x' := by
      rw [integral_mul_const, ρ.integral_normed, one_mul]
    conv_lhs => arg 1; rw [h1]
    rw [← integral_sub hint1 hint2]
    exact integral_congr_ae (.of_forall fun z' ↦ (mul_sub _ _ _).symm)
  rw [hdiff_eq]
  have hexp_eq : 1 - (n : ℝ) / (p_nn : ℝ) = (1 : ℝ) / (d : ℝ) := by
    have hd_pos : (0 : ℝ) < d := by positivity
    have hp_eq : (p_nn : ℝ) = (d : ℝ) := by simp [p_nn]
    have hn_eq : (n : ℝ) = (d : ℝ) - 1 := by simp [d]
    rw [hp_eq, hn_eq]; field_simp; ring
  have hp_coe : (p_nn : ℝ≥0∞) = (d : ℝ≥0∞) := by simp [p_nn]
  have hpt (z' : H) :
      ‖ρ.normed volume z' * (g x' - g (x' - τ • z'))‖ₑ ≤
        ‖ρ.normed volume z'‖ₑ *
          (ENNReal.ofReal (C₀ + 1) * ENNReal.ofReal (τ ^ ((1 : ℝ) / (d : ℝ))) *
            eLpNorm (fderiv ℝ g) (d : ℝ≥0∞) volume) := by
    rw [eNorm_mul]
    by_cases hz : z' ∈ ball (0 : H) ρ.rOut
    · have hz_le1 : ‖z'‖ ≤ 1 := (mem_ball_zero_iff.mp hz).le.trans hρ
      have hmor := TauCeti.enorm_sub_le_of_contDiff_of_finrank_lt (μ := volume) (p := p_nn)
        (hg.of_le (by simp)) x' (x' - τ • z') hp_lt
      rw [hp_coe] at hmor
      have hsub_norm : ‖x' - (x' - τ • z')‖ ≤ τ := by
        rw [sub_sub_cancel, norm_smul, Real.norm_of_nonneg hτ.le]
        exact mul_le_of_le_one_right hτ.le hz_le1
      have hrpow : (2 * ‖x' - (x' - τ • z')‖) ^ (1 - (n : ℝ) / (p_nn : ℝ)) ≤
          2 ^ ((1 : ℝ) / (d : ℝ)) * τ ^ ((1 : ℝ) / (d : ℝ)) := by
        rw [hexp_eq, ← Real.mul_rpow zero_le_two hτ.le]
        exact Real.rpow_le_rpow (by positivity) (by linarith) (by positivity)
      have hconst_le : 2 ^ (n + 1) / ((n : ℝ) * m1) * K_mor ^ (1 - 1 / (p_nn : ℝ)) *
            (2 * ‖x' - (x' - τ • z')‖) ^ (1 - (n : ℝ) / (p_nn : ℝ)) ≤
          (C₀ + 1) * τ ^ ((1 : ℝ) / (d : ℝ)) := by
        have hpref : 0 ≤ 2 ^ (n + 1) / ((n : ℝ) * m1) * K_mor ^ (1 - 1 / (p_nn : ℝ)) :=
          mul_nonneg (div_nonneg (by positivity) (mul_nonneg (Nat.cast_nonneg n)
            measureReal_nonneg)) (Real.rpow_nonneg hK_nonneg _)
        calc 2 ^ (n + 1) / ((n : ℝ) * m1) * K_mor ^ (1 - 1 / (p_nn : ℝ)) *
              (2 * ‖x' - (x' - τ • z')‖) ^ (1 - (n : ℝ) / (p_nn : ℝ))
            ≤ 2 ^ (n + 1) / ((n : ℝ) * m1) * K_mor ^ (1 - 1 / (p_nn : ℝ)) *
                (2 ^ ((1 : ℝ) / (d : ℝ)) * τ ^ ((1 : ℝ) / (d : ℝ))) :=
              mul_le_mul_of_nonneg_left hrpow hpref
          _ = C₀ * τ ^ ((1 : ℝ) / (d : ℝ)) := by simp only [C₀]; ring
          _ ≤ (C₀ + 1) * τ ^ ((1 : ℝ) / (d : ℝ)) :=
              mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      gcongr
      refine hmor.trans ?_
      rw [← ENNReal.ofReal_mul (by positivity)]
      gcongr
    · have h0 : ρ.normed volume z' = 0 := by
        by_contra hne
        exact hz (ρ.support_normed_eq (μ := volume) ▸ Function.mem_support.mpr hne)
      rw [h0]; simp
  have hlint_one : ∫⁻ z' : H, ‖ρ.normed volume z'‖ₑ = 1 := by
    have hnn (z' : H) : 0 ≤ ρ.normed volume z' := ρ.nonneg_normed z'
    simp_rw [Real.eNorm_of_nonneg (hnn _)]
    rw [← ofReal_integral_eq_lintegral_ofReal ρ.integrable_normed (.of_forall hnn),
      ρ.integral_normed, ENNReal.ofReal_one]
  calc ‖∫ z', ρ.normed volume z' * (g x' - g (x' - τ • z'))‖ₑ
      ≤ ∫⁻ z', ‖ρ.normed volume z' * (g x' - g (x' - τ • z'))‖ₑ :=
        eNorm_integral_le_lintegral_eNorm _
    _ ≤ ∫⁻ z', ‖ρ.normed volume z'‖ₑ *
          (ENNReal.ofReal (C₀ + 1) * ENNReal.ofReal (τ ^ ((1 : ℝ) / (d : ℝ))) *
            eLpNorm (fderiv ℝ g) (d : ℝ≥0∞) volume) := lintegral_mono hpt
    _ = (∫⁻ z', ‖ρ.normed volume z'‖ₑ) *
          (ENNReal.ofReal (C₀ + 1) * ENNReal.ofReal (τ ^ ((1 : ℝ) / (d : ℝ))) *
            eLpNorm (fderiv ℝ g) (d : ℝ≥0∞) volume) :=
        lintegral_mul_const'' _ ρ.integrable_normed.aestronglyMeasurable.eNorm
    _ = ENNReal.ofReal (C₀ + 1) * ENNReal.ofReal (τ ^ ((1 : ℝ) / (d : ℝ))) *
          eLpNorm (fderiv ℝ g) (d : ℝ≥0∞) volume := by rw [hlint_one, one_mul]

end KernelAndMorrey

end PaperLib.OperatorBV
