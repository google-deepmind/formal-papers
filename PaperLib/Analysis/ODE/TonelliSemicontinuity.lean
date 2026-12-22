/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.FilippovSignum
public import Mathlib.Analysis.Convex.Function

import PaperLib.Analysis.ODE.PerturbedInclusion
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.Analysis.LocallyConvex.WeakSpace.Basic
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.Topology.Algebra.Module.WeakSpace.Basic

/-!
# Time-Reversal Compactness and Tonelli Weak-$L^2$ Lower Semicontinuity

This module extends `PaperLib.Analysis.ODE.FilippovSignum` and
`PaperLib.Analysis.ODE.PerturbedInclusion` with compactness and semicontinuity tools for
autonomous differential inclusions $\dot{x}(t) \in F(x(t))$ and integral cost functionals:

1. **Time-reversal symmetry and varying-horizon compactness**
   (`ODE.isMarchaudMap_neg`, `ODE.isDiffInclusionSolOn_neg_iff_isNonautDiffInclusionSolOn`,
   `ODE.isNonautDiffInclusionSolOn_timeReverse`,
   `ODE.isNonautDiffInclusionSolOn_of_tendstoUniformlyOn`,
   `ODE.exists_subseq_tendstoUniformlyOn_isNonautDiffInclusionSolOn_varyingHorizon`): invariance of
   Marchaud inclusions under negation and time reversal, closedness under uniform convergence on
   $[0, T]$, and compact subsequence extraction on converging variable horizons $T_n \to T > 0$.
2. **Weak-$L^2$ compactness and derivative identification**
   (`ODE.exists_subseq_tendstoUniformlyOn_weak_L2`): weak-$L^2$ subsequence convergence of
   uniformly bounded velocities along uniformly converging AC curves.
3. **Tonelli weak-$L^2$ lower semicontinuity**
   (`ODE.integral_le_of_convexOn_tendstoUniformlyOn`, `ODE.exists_tonelli_nonconvex_sharpness`):
   for continuous integrands $\psi(x, v)$ convex in $v$, uniform convergence of absolutely
   continuous curves $y_k \to y$ with uniformly bounded velocities preserves upper bounds on
   $\int_a^b \psi(y_k, v_k)$, together with a concrete oscillatory sharpness witness showing
   convexity in $v$ cannot be dropped.

## Main declarations

- `ODE.isMarchaudMap_neg`, `ODE.isDiffInclusionSolOn_neg_iff_isNonautDiffInclusionSolOn`,
  `ODE.isNonautDiffInclusionSolOn_timeReverse`,
  `ODE.isNonautDiffInclusionSolOn_of_tendstoUniformlyOn`,
  `ODE.exists_subseq_tendstoUniformlyOn_isNonautDiffInclusionSolOn_varyingHorizon`.
- `ODE.exists_subseq_tendstoUniformlyOn_weak_L2`.
- `ODE.integral_le_of_convexOn_tendstoUniformlyOn`, `ODE.exists_tonelli_nonconvex_sharpness`.

## References

* Niles Armstrong, Jory Denny, Jeremy LeCrone, *Kinodynamic Control Systems and Discontinuities
  in Clearance*, arXiv:2208.07488 (2022) (source licensed under CC BY 4.0).
-/

public section

open Filter Function intervalIntegral MeasureTheory Metric Set
open scoped NNReal Topology InnerProductSpace Pointwise

namespace ODE

/-! ## 1. Negation, Time-Reversal, and Varying-Horizon Compactness -/

section ClosednessAndCompactness

/-- Negating a Marchaud set-valued map preserves the Marchaud property. -/
theorem isMarchaudMap_neg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → Set E} (hF : IsMarchaudMap F) : IsMarchaudMap (fun x ↦ -F x) := by
  refine ⟨fun x ↦ (hF.nonempty x).neg, fun x ↦ (hF.convex x).neg, ?_, ?_⟩
  · have heq : {p : E × E | p.2 ∈ -F p.1} =
        (fun p : E × E ↦ (p.1, -p.2)) ⁻¹' {q : E × E | q.2 ∈ F q.1} := by
      ext ⟨x, v⟩
      simp [Set.mem_neg]
    rw [hasClosedGraphSetValued_iff, heq]
    exact hF.hasClosedGraph.preimage (continuous_fst.prodMk continuous_snd.neg)
  · intro x
    obtain ⟨U, hU, M, hM⟩ := hF.isLocallyBounded x
    refine ⟨U, hU, M, fun y hy v hv ↦ ?_⟩
    rw [← norm_neg]
    exact hM y hy (-v) (Set.mem_neg.mp hv)

/-- Solutions of `\dot{\gamma} ∈ -(-F)(\gamma)` on `[0, T]` coincide with non-autonomous
solutions of `\dot{\gamma} ∈ F(\gamma)` on `[0, T]`. -/
theorem isDiffInclusionSolOn_neg_iff_isNonautDiffInclusionSolOn
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → Set E} {T : ℝ} {γ : ℝ → E} :
    IsDiffInclusionSolOn (fun x ↦ -F x) T γ ↔
      IsNonautDiffInclusionSolOn (fun _ x ↦ F x) 0 T γ := by
  simp only [isDiffInclusionSolOn_iff, isNonautDiffInclusionSolOn_iff, Set.mem_neg, neg_neg]

/-- Time reversal `t ↦ γ (T - t)` establishes a bijection between solutions of
`\dot{\gamma} ∈ F(\gamma)` and `\dot{\tilde\gamma} ∈ -F(\tilde\gamma)` on `[0, T]`. -/
theorem isNonautDiffInclusionSolOn_timeReverse
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → Set E} {T : ℝ} (hT : 0 ≤ T) {γ : ℝ → E} :
    IsNonautDiffInclusionSolOn (fun _ x ↦ F x) 0 T γ ↔
      IsNonautDiffInclusionSolOn (fun _ x ↦ -F x) 0 T (fun t ↦ γ (T - t)) := by
  constructor
  · intro ⟨v, hv, hrep, hae⟩
    have hv_rev : IntervalIntegrable (fun s ↦ -v (T - s)) volume 0 T := by
      change IntervalIntegrable (-fun x ↦ v (T - x)) volume 0 T
      simpa only [sub_zero, sub_self] using (hv.comp_sub_left T).neg.symm
    refine ⟨fun s ↦ -v (T - s), hv_rev, fun t ht ↦ ?_, ?_⟩
    · dsimp only
      have hsub0 : Set.uIcc 0 (T - t) ⊆ Set.uIcc 0 T := by
        rw [uIcc_of_le (sub_nonneg.mpr ht.2), uIcc_of_le hT]
        exact Set.Icc_subset_Icc_right (sub_le_self T ht.1)
      have hsub1 : Set.uIcc (T - t) T ⊆ Set.uIcc 0 T := by
        rw [uIcc_of_le (sub_le_self T ht.1), uIcc_of_le hT]
        exact Set.Icc_subset_Icc_left (sub_nonneg.mpr ht.2)
      have hadj := intervalIntegral.integral_add_adjacent_intervals
        (hv.mono_set hsub0) (hv.mono_set hsub1)
      have hcomp : ∫ s in (0 : ℝ)..t, -v (T - s) = -(∫ u in (T - t)..T, v u) := by
        rw [intervalIntegral.integral_neg, intervalIntegral.integral_comp_sub_left v T, sub_zero]
      rw [hcomp, sub_zero, hrep T ⟨hT, le_rfl⟩,
        hrep (T - t) ⟨sub_nonneg.mpr ht.2, sub_le_self T ht.1⟩, ← hadj]
      abel
    · rw [ae_restrict_iff' measurableSet_Icc] at hae ⊢
      have hmp : MeasurePreserving (fun s : ℝ ↦ T - s) volume volume :=
        Measure.measurePreserving_sub_left volume T
      have hcomp := hmp.quasiMeasurePreserving.ae hae
      filter_upwards [hcomp] with s hs hsmem
      rw [Set.mem_neg, neg_neg]
      exact hs ⟨sub_nonneg.mpr hsmem.2, sub_le_self T hsmem.1⟩
  · intro ⟨v, hv, hrep, hae⟩
    have hv_rev : IntervalIntegrable (fun s ↦ -v (T - s)) volume 0 T := by
      change IntervalIntegrable (-fun x ↦ v (T - x)) volume 0 T
      simpa only [sub_zero, sub_self] using (hv.comp_sub_left T).neg.symm
    refine ⟨fun s ↦ -v (T - s), hv_rev, fun t ht ↦ ?_, ?_⟩
    · dsimp only
      have hsub0 : Set.uIcc 0 (T - t) ⊆ Set.uIcc 0 T := by
        rw [uIcc_of_le (sub_nonneg.mpr ht.2), uIcc_of_le hT]
        exact Set.Icc_subset_Icc_right (sub_le_self T ht.1)
      have hsub1 : Set.uIcc (T - t) T ⊆ Set.uIcc 0 T := by
        rw [uIcc_of_le (sub_le_self T ht.1), uIcc_of_le hT]
        exact Set.Icc_subset_Icc_left (sub_nonneg.mpr ht.2)
      have hadj := intervalIntegral.integral_add_adjacent_intervals
        (hv.mono_set hsub0) (hv.mono_set hsub1)
      have hcomp : ∫ s in (0 : ℝ)..t, -v (T - s) = -(∫ u in (T - t)..T, v u) := by
        rw [intervalIntegral.integral_neg, intervalIntegral.integral_comp_sub_left v T, sub_zero]
      have h0 := hrep T ⟨hT, le_rfl⟩
      have h1 := hrep (T - t) ⟨sub_nonneg.mpr ht.2, sub_le_self T ht.1⟩
      dsimp only at h0 h1
      rw [sub_self] at h0
      rw [sub_sub_cancel, sub_zero] at h1
      rw [sub_zero] at h0
      rw [hcomp]
      calc γ t = γ T + ∫ s in (0 : ℝ)..(T - t), v s := h1
        _ = (γ T + ∫ s in (0 : ℝ)..T, v s) + -(∫ u in (T - t)..T, v u) := by
            rw [← hadj]; abel
        _ = γ 0 + -(∫ u in (T - t)..T, v u) := by rw [← h0]
    · rw [ae_restrict_iff' measurableSet_Icc] at hae ⊢
      have hmp : MeasurePreserving (fun s : ℝ ↦ T - s) volume volume :=
        Measure.measurePreserving_sub_left volume T
      have hcomp := hmp.quasiMeasurePreserving.ae hae
      filter_upwards [hcomp] with s hs hsmem
      have hmem := hs ⟨sub_nonneg.mpr hsmem.2, sub_le_self T hsmem.1⟩
      rw [Set.mem_neg] at hmem
      rwa [sub_sub_cancel] at hmem

/-- Closedness of autonomous non-autonomous differential inclusion solutions under uniform
convergence on `[0, T]` inside a compact set `K`. -/
theorem isNonautDiffInclusionSolOn_of_tendstoUniformlyOn
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {F : E → Set E} (hF : IsMarchaudMap F) {K : Set E} (hK : IsCompact K)
    {T : ℝ} (hT : 0 < T) {γs : ℕ → ℝ → E} {γ_lim : ℝ → E}
    (hsol : ∀ n : ℕ, IsNonautDiffInclusionSolOn (fun _ x ↦ F x) 0 T (γs n))
    (hmem : ∀ n : ℕ, ∀ t ∈ Set.Icc 0 T, γs n t ∈ K)
    (hunif : TendstoUniformlyOn γs γ_lim atTop (Set.Icc 0 T)) :
    IsNonautDiffInclusionSolOn (fun _ x ↦ F x) 0 T γ_lim ∧ ∀ t ∈ Set.Icc 0 T, γ_lim t ∈ K := by
  have h1 := isDiffInclusionSolOn_of_tendstoUniformlyOn (isMarchaudMap_neg hF) hK hT
    (fun n ↦ isDiffInclusionSolOn_neg_iff_isNonautDiffInclusionSolOn.mpr (hsol n)) hmem hunif
  exact ⟨isDiffInclusionSolOn_neg_iff_isNonautDiffInclusionSolOn.mp h1.1, h1.2⟩

private lemma dist_min_le_dist (a b c : ℝ) : dist (min a c) (min b c) ≤ dist a b := by
  rw [Real.dist_eq, Real.dist_eq, abs_le]
  rcases le_total a c with hac | hca <;> rcases le_total b c with hbc | hcb
  · rw [min_eq_left hac, min_eq_left hbc]; exact ⟨neg_abs_le (a - b), le_abs_self (a - b)⟩
  · rw [min_eq_left hac, min_eq_right hcb]
    have h : |a - b| = b - a :=
      (abs_of_nonpos (sub_nonpos.mpr (hac.trans hcb))).trans (neg_sub a b)
    exact ⟨by linarith, by linarith⟩
  · rw [min_eq_right hca, min_eq_left hbc]
    have h : |a - b| = a - b := abs_of_nonneg (sub_nonneg.mpr (hbc.trans hca))
    exact ⟨by linarith, by linarith⟩
  · rw [min_eq_right hca, min_eq_right hcb, sub_self]
    exact ⟨neg_nonpos.mpr (abs_nonneg _), abs_nonneg _⟩

private lemma lipschitzOnWith_of_isNonautDiffInclusionSolOn_compact
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → Set E} {K : Set E} {M : ℝ≥0} {T : ℝ} {γ : ℝ → E}
    (hM : ∀ x ∈ K, ∀ v ∈ F x, ‖v‖ ≤ M)
    (hsol : IsNonautDiffInclusionSolOn (fun _ x ↦ F x) 0 T γ)
    (hmem : ∀ t ∈ Set.Icc 0 T, γ t ∈ K) : LipschitzOnWith M γ (Set.Icc 0 T) := by
  obtain ⟨v, hv, hrep, hae⟩ := hsol
  refine IsAbsolutelyContinuousOn.lipschitzOnWith_of_ae_norm_le hv hrep ?_
  filter_upwards [hae, ae_restrict_mem measurableSet_Icc] with t ht htmem
  exact hM (γ t) (hmem t htmem) (v t) ht

/-- **Varying-horizon trajectory compactness**: given a Marchaud map `F` on a
finite-dimensional real normed space `E`, variable horizons `T_seq n > 0` converging to `T > 0`,
and solutions `γs n` of `\dot{\gamma}_n ∈ F(\gamma_n)` on `[0, T_seq n]` remaining in a compact
set `K`, there exist a strictly increasing subsequence `φ` and a limiting solution `γ_lim` on
`[0, T]` remaining in `K` such that `γs (φ k)` converges uniformly on every `[0, a]` (`a ∈ (0, T)`),
rescaled paths `s ↦ γs (φ k) (s * T_seq (φ k))` converge uniformly to `s ↦ γ_lim (s * T)` on
`[0, 1]`, and the endpoints converge. -/
theorem exists_subseq_tendstoUniformlyOn_isNonautDiffInclusionSolOn_varyingHorizon
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {F : E → Set E} (hF : IsMarchaudMap F) {K : Set E} (hK : IsCompact K)
    {T : ℝ} (hT : 0 < T) {T_seq : ℕ → ℝ} (hT_pos : ∀ n, 0 < T_seq n)
    (hT_tend : Tendsto T_seq atTop (𝓝 T)) {γs : ℕ → ℝ → E}
    (hsol : ∀ n, IsNonautDiffInclusionSolOn (fun _ x ↦ F x) 0 (T_seq n) (γs n))
    (hmem : ∀ n, ∀ t ∈ Set.Icc 0 (T_seq n), γs n t ∈ K) :
    ∃ (φ : ℕ → ℕ) (γ_lim : ℝ → E), StrictMono φ ∧
      IsNonautDiffInclusionSolOn (fun _ x ↦ F x) 0 T γ_lim ∧
      (∀ t ∈ Set.Icc 0 T, γ_lim t ∈ K) ∧
      Tendsto (fun k ↦ γs (φ k) 0) atTop (𝓝 (γ_lim 0)) ∧
      Tendsto (fun k ↦ γs (φ k) (T_seq (φ k))) atTop (𝓝 (γ_lim T)) ∧
      TendstoUniformlyOn (fun k s ↦ γs (φ k) (s * T_seq (φ k)))
        (fun s ↦ γ_lim (s * T)) atTop (Set.Icc 0 1) ∧
      ∀ a ∈ Set.Ioo 0 T, TendstoUniformlyOn (fun k ↦ γs (φ k)) γ_lim atTop (Set.Icc 0 a) := by
  obtain ⟨M, hM0, hM⟩ := hF.isLocallyBounded.exists_bound_on_isCompact hK
  let Mnn : ℝ≥0 := ⟨M, hM0⟩
  let γext : ℕ → ℝ → E := fun n t ↦ γs n (min t (T_seq n))
  have hmem_ext : ∀ n, ∀ t ≥ (0 : ℝ), γext n t ∈ K := fun n t ht ↦
    hmem n (min t (T_seq n)) ⟨le_min ht (hT_pos n).le, min_le_right _ _⟩
  have hlip_ext : ∀ n, LipschitzOnWith Mnn (γext n) (Set.Ici 0) := fun n ↦ by
    have hlip_n := lipschitzOnWith_of_isNonautDiffInclusionSolOn_compact (M := Mnn) hM (hsol n)
      (hmem n)
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro a ha b hb
    have h1 := (lipschitzOnWith_iff_dist_le_mul.mp hlip_n)
      (min a (T_seq n)) ⟨le_min ha (hT_pos n).le, min_le_right _ _⟩
      (min b (T_seq n)) ⟨le_min hb (hT_pos n).le, min_le_right _ _⟩
    exact h1.trans (mul_le_mul_of_nonneg_left (dist_min_le_dist a b (T_seq n)) hM0)
  obtain ⟨φ, γ_lim, hφ_mono, hlim_mem_Ici, hlim_lip, hunif⟩ :=
    exists_subseq_tendstoUniformlyOn_Icc_of_lipschitzOnWith hK hmem_ext hlip_ext
  have hlim_mem_T : ∀ t ∈ Set.Icc 0 T, γ_lim t ∈ K := fun t ht ↦ hlim_mem_Ici t ht.1
  have hsol_sub : ∀ a ∈ Set.Ioo 0 T,
      IsNonautDiffInclusionSolOn (fun _ x ↦ F x) 0 a γ_lim ∧
        TendstoUniformlyOn (fun k ↦ γs (φ k)) γ_lim atTop (Set.Icc 0 a) := by
    intro a ⟨ha0, haT⟩
    obtain ⟨N, hN⟩ := eventually_atTop.mp ((hT_tend.comp hφ_mono.tendsto_atTop).eventually
      (Ioi_mem_nhds haT))
    let shift : ℕ → ℕ := fun k ↦ φ (k + N)
    have hunif_shift : TendstoUniformlyOn (fun k ↦ γs (shift k)) γ_lim atTop (Set.Icc 0 a) := by
      have h1 := (hunif (T + 1) (by linarith)).mono
        (Set.Icc_subset_Icc_right (by linarith : a ≤ T + 1))
      refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦ ?_
      obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp h1 ε hε)
      refine eventually_atTop.mpr ⟨K₀, fun k hk t ht ↦ ?_⟩
      have hTa : a < T_seq (shift k) := hN (k + N) (Nat.le_add_left N k)
      have hmin : min t (T_seq (shift k)) = t := min_eq_left (ht.2.trans hTa.le)
      have hres := hK₀ (k + N) (hk.trans (Nat.le_add_right k N)) t ht
      dsimp only [γext] at hres
      dsimp only [shift]
      rwa [hmin] at hres
    have hsol_T := isNonautDiffInclusionSolOn_of_tendstoUniformlyOn hF hK ha0
      (fun k ↦ (hsol (shift k)).mono le_rfl ha0.le (hN (k + N) (Nat.le_add_left N k)).le)
      (fun k t ht ↦ hmem (shift k) t ⟨ht.1, ht.2.trans (hN (k + N) (Nat.le_add_left N k)).le⟩)
      hunif_shift
    have hunif_full : TendstoUniformlyOn (fun k ↦ γs (φ k)) γ_lim atTop (Set.Icc 0 a) := by
      rw [Metric.tendstoUniformlyOn_iff] at hunif_shift ⊢
      intro ε hε
      obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp (hunif_shift ε hε)
      refine eventually_atTop.mpr ⟨K₀ + N, fun k hk t ht ↦ ?_⟩
      have hk' : K₀ ≤ k - N := Nat.le_sub_of_add_le hk
      simpa only [shift, Nat.sub_add_cancel (le_trans (Nat.le_add_left N K₀) hk)] using
        hK₀ (k - N) hk' t ht
    exact ⟨hsol_T.1, hunif_full⟩
  have hsol_T : IsNonautDiffInclusionSolOn (fun _ x ↦ F x) 0 T γ_lim := by
    obtain ⟨v, hv_int, hrep, _⟩ :=
      lipschitzOnWith_isAbsolutelyContinuousOn hT.le (hlim_lip.mono fun _ ht ↦ ht.1)
    refine ⟨v, hv_int, hrep, ?_⟩
    rw [ae_restrict_iff' measurableSet_Icc]
    have hae_n : ∀ m : ℕ,
        ∀ᵐ t ∂volume, t ∈ Set.Icc 0 (T - T / ((m : ℝ) + 2)) → v t ∈ F (γ_lim t) := fun m ↦ by
      set a : ℝ := T - T / ((m : ℝ) + 2)
      have ha0 : 0 < a := by
        have hpos : (0 : ℝ) < (m : ℝ) + 2 := by positivity
        have hlt : T / ((m : ℝ) + 2) < T := (div_lt_iff₀ hpos).mpr (by nlinarith)
        linarith
      have haT : a < T := sub_lt_self T (div_pos hT (by positivity))
      obtain ⟨va, hva_int, hrepa, haea⟩ := (hsol_sub a ⟨ha0, haT⟩).1
      have ha_sub : Set.Icc 0 a ⊆ Set.Icc 0 T := Set.Icc_subset_Icc_right haT.le
      have hva_ae := IsAbsolutelyContinuousOn.ae_hasDerivAt ha0.le hva_int hrepa
      have hv_ae := IsAbsolutelyContinuousOn.ae_hasDerivAt hT.le hv_int hrep
      rw [ae_restrict_iff' measurableSet_Icc] at hva_ae hv_ae haea
      filter_upwards [hva_ae, hv_ae, haea] with t htva htv htae htmem
      have hveq : v t = va t := (htv (ha_sub htmem)).unique (htva htmem)
      rw [hveq]
      exact htae htmem
    have hneT : ∀ᵐ t : ℝ, t ≠ T := by simp [ae_iff, measure_singleton]
    filter_upwards [ae_all_iff.mpr hae_n, hneT] with t htm htne htmem
    have hltT : t < T := htmem.2.lt_of_ne htne
    obtain ⟨m, hm⟩ := exists_nat_gt (T / (T - t))
    have hle_a : t ≤ T - T / ((m : ℝ) + 2) := by
      have h1 : T / ((m : ℝ) + 2) < T - t :=
        (div_lt_iff₀ (by positivity)).mpr <| by
          have := (div_lt_iff₀ (sub_pos.mpr hltT)).mp hm
          nlinarith
      linarith
    exact htm m ⟨htmem.1, hle_a⟩
  have h0_tend : Tendsto (fun k ↦ γs (φ k) 0) atTop (𝓝 (γ_lim 0)) := by
    have h := (hunif (T + 1) (by linarith)).tendsto_at ⟨le_rfl, by linarith⟩
    refine h.congr fun k ↦ ?_
    simp [γext, (hT_pos (φ k)).le]
  have h_rescaled : TendstoUniformlyOn (fun k s ↦ γs (φ k) (s * T_seq (φ k)))
      (fun s ↦ γ_lim (s * T)) atTop (Set.Icc 0 1) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have hTφ := hT_tend.comp hφ_mono.tendsto_atTop
    have hunif_T1 := Metric.tendstoUniformlyOn_iff.mp (hunif (T + 1) (by linarith)) (ε / 2)
      (half_pos hε)
    have hδ_T : ∃ N₁, ∀ k ≥ N₁, |T_seq (φ k) - T| < min 1 ((ε / 2) / (M + 1)) := by
      have := Metric.tendsto_atTop.mp hTφ (min 1 ((ε / 2) / (M + 1)))
        (lt_min zero_lt_one (by positivity))
      simpa [Real.dist_eq] using this
    obtain ⟨N₁, hN₁⟩ := hδ_T
    obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp hunif_T1
    refine eventually_atTop.mpr ⟨max N₁ N₂, fun k hk s hs ↦ ?_⟩
    have hTdiff := hN₁ k ((le_max_left N₁ N₂).trans hk)
    have hTle : T_seq (φ k) ≤ T + 1 := by
      linarith [(abs_lt.mp hTdiff).2, min_le_left 1 ((ε / 2) / (M + 1))]
    have hsTk_mem : s * T_seq (φ k) ∈ Set.Icc 0 (T + 1) :=
      ⟨mul_nonneg hs.1 (hT_pos (φ k)).le,
        (mul_le_mul_of_nonneg_right hs.2 (hT_pos (φ k)).le).trans (by linarith)⟩
    have hmin_eq : min (s * T_seq (φ k)) (T_seq (φ k)) = s * T_seq (φ k) :=
      min_eq_left (by nlinarith [hs.2, hT_pos (φ k)])
    have h1 := hN₂ k ((le_max_right N₁ N₂).trans hk) (s * T_seq (φ k)) hsTk_mem
    rw [dist_comm] at h1
    dsimp only [γext] at h1
    rw [hmin_eq] at h1
    have h2 : dist (γ_lim (s * T_seq (φ k))) (γ_lim (s * T)) < ε / 2 := by
      have hlip_s := (lipschitzOnWith_iff_dist_le_mul.mp hlim_lip)
        (s * T_seq (φ k)) hsTk_mem.1 (s * T) (mul_nonneg hs.1 hT.le)
      have hdist_t : dist (s * T_seq (φ k)) (s * T) < (ε / 2) / (M + 1) := by
        rw [Real.dist_eq, ← mul_sub, abs_mul, abs_of_nonneg hs.1]
        have hlt := hTdiff.trans_le (min_le_right 1 ((ε / 2) / (M + 1)))
        calc s * |T_seq (φ k) - T| ≤ 1 * |T_seq (φ k) - T| :=
              mul_le_mul_of_nonneg_right hs.2 (abs_nonneg _)
          _ < (ε / 2) / (M + 1) := by linarith
      calc dist (γ_lim (s * T_seq (φ k))) (γ_lim (s * T))
          ≤ M * dist (s * T_seq (φ k)) (s * T) := hlip_s
        _ < ε / 2 := by
            rcases hM0.eq_or_lt with hM_zero | hM_pos
            · calc M * dist (s * T_seq (φ k)) (s * T) = 0 := by rw [← hM_zero, zero_mul]
                _ < ε / 2 := half_pos hε
            · have hpos : 0 < M + 1 := by positivity
              calc M * dist (s * T_seq (φ k)) (s * T)
                  < M * ((ε / 2) / (M + 1)) := mul_lt_mul_of_pos_left hdist_t hM_pos
                _ ≤ (M + 1) * ((ε / 2) / (M + 1)) :=
                    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
                _ = ε / 2 := by field_simp [hpos.ne']
    have htri := dist_triangle (γs (φ k) (s * T_seq (φ k)))
      (γ_lim (s * T_seq (φ k))) (γ_lim (s * T))
    rw [dist_comm (γs (φ k) (s * T_seq (φ k))) (γ_lim (s * T))] at htri
    linarith
  have hT_end : Tendsto (fun k ↦ γs (φ k) (T_seq (φ k))) atTop (𝓝 (γ_lim T)) := by
    simpa only [one_mul] using h_rescaled.tendsto_at ⟨zero_le_one, le_rfl⟩
  exact ⟨φ, γ_lim, hφ_mono, hsol_T, hlim_mem_T, h0_tend, hT_end, h_rescaled,
    fun a ha ↦ (hsol_sub a ha).2⟩

end ClosednessAndCompactness

/-! ## 2. Weak-`L²` Convex Closure and Tonelli Lower Semicontinuity -/

section TonelliLSC

private lemma intervalIntegral_eq_integral_Icc_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℝ} (hab : a ≤ b) (f : ℝ → E) :
    ∫ t in a..b, f t = ∫ t in Set.Icc a b, f t := by
  rw [intervalIntegral.integral_of_le hab, Measure.restrict_congr_set Ioc_ae_eq_Icc]

private lemma integrableOn_comp_compact {H : Type*} [NormedAddCommGroup H] [ProperSpace H]
    {a b M : ℝ} {K : Set H} (hK : IsCompact K)
    {ψ : H × H → ℝ} (hψ_cont : Continuous ψ)
    {y : ℝ → H} (hy_meas : AEStronglyMeasurable y (volume.restrict (Set.Icc a b)))
    (hy_mem : ∀ t ∈ Set.Icc a b, y t ∈ K)
    {v : ℝ → H} (hv_meas : AEStronglyMeasurable v (volume.restrict (Set.Icc a b)))
    (hv_bdd : ∀ᵐ t ∂(volume.restrict (Set.Icc a b)), ‖v t‖ ≤ M) :
    IntegrableOn (fun t ↦ ψ (y t, v t)) (Set.Icc a b) := by
  by_cases hKne : K.Nonempty
  · have hKc : IsCompact (K ×ˢ Metric.closedBall (0 : H) M) := hK.prod (isCompact_closedBall 0 M)
    obtain ⟨B, hB⟩ := hKc.exists_bound_of_continuousOn hψ_cont.continuousOn
    refine (integrableOn_const (C := B) (hs := measure_Icc_lt_top.ne)).mono'
      (hψ_cont.comp_aestronglyMeasurable (hy_meas.prodMk hv_meas)) ?_
    filter_upwards [hv_bdd, ae_restrict_mem measurableSet_Icc] with t hvt htmem
    exact hB (y t, v t)
      ⟨hy_mem t htmem, by simpa [Metric.mem_closedBall, dist_zero_right] using hvt⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hKne
    by_cases hI : a ≤ b
    · exact False.elim ((Set.eq_empty_iff_forall_notMem.mp hKne) (y a) (hy_mem a ⟨le_rfl, hI⟩))
    · rw [Set.Icc_eq_empty hI]; exact integrableOn_empty

private lemma surjective_inclusionInDoubleDual_hilbert {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] :
    Surjective ⇑(NormedSpace.inclusionInDoubleDual ℝ E) := by
  intro φ
  let e : E →L[ℝ] StrongDual ℝ E :=
    (InnerProductSpace.toDual ℝ E).toContinuousLinearEquiv.toContinuousLinearMap
  let x : E := (InnerProductSpace.toDual ℝ E).symm (φ.comp e)
  refine ⟨x, ContinuousLinearMap.ext fun f ↦ ?_⟩
  let g : E := (InnerProductSpace.toDual ℝ E).symm f
  have hfg : InnerProductSpace.toDual ℝ E g = f := (InnerProductSpace.toDual ℝ E).apply_symm_apply f
  change f x = φ f
  rw [← hfg, InnerProductSpace.toDual_apply_apply, real_inner_comm]
  change ((InnerProductSpace.toDual ℝ E) x) g = φ (e g)
  rw [(InnerProductSpace.toDual ℝ E).apply_symm_apply]
  rfl

/-- Weak-$L^2$ compactness and derivative identification: if `y_seq → y_lim` uniformly on `[a, b]`
with uniformly bounded velocities `v_seq`, then a subsequence of `v_seq` converges weakly in
`Lp H 2 (volume.restrict (Set.Icc a b))` to `v_lim`. -/
theorem exists_subseq_tendstoUniformlyOn_weak_L2
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {a b M : ℝ} (hab : a < b) (hM : 0 ≤ M)
    {y_seq : ℕ → ℝ → H} {y_lim : ℝ → H} {v_seq : ℕ → ℝ → H} {v_lim : ℝ → H}
    (hy_unif : TendstoUniformlyOn y_seq y_lim atTop (Set.Icc a b))
    (hv_int : ∀ k, IntervalIntegrable (v_seq k) volume a b)
    (hy_rep : ∀ k, ∀ t ∈ Set.Icc a b, y_seq k t = y_seq k a + ∫ s in a..t, v_seq k s)
    (hv_bdd : ∀ k, ∀ᵐ t ∂(volume.restrict (Set.Icc a b)), ‖v_seq k t‖ ≤ M)
    (hv_lim_int : IntervalIntegrable v_lim volume a b)
    (hy_lim_rep : ∀ t ∈ Set.Icc a b, y_lim t = y_lim a + ∫ s in a..t, v_lim s) :
    ∃ (φ : ℕ → ℕ) (hv_memLp : ∀ k, MemLp (v_seq k) 2 (volume.restrict (Set.Icc a b)))
      (hv_lim_memLp : MemLp v_lim 2 (volume.restrict (Set.Icc a b))),
      StrictMono φ ∧
      ∀ f : StrongDual ℝ (Lp H 2 (volume.restrict (Set.Icc a b))),
        Tendsto (fun j ↦ f ((hv_memLp (φ j)).toLp (v_seq (φ j)))) atTop
          (𝓝 (f (hv_lim_memLp.toLp v_lim))) := by
  set μ : Measure ℝ := volume.restrict (Set.Icc a b)
  have hμ_fin : IsFiniteMeasure μ := ⟨by simp [μ]⟩
  have hv_memLp : ∀ k, MemLp (v_seq k) 2 μ := fun k ↦
    MemLp.of_bound ((hv_int k).1.aestronglyMeasurable.mono_measure
      (Measure.restrict_congr_set Ioc_ae_eq_Icc).symm.le) M (hv_bdd k)
  let vLp (k : ℕ) : Lp H 2 μ := (hv_memLp k).toLp (v_seq k)
  set R₂ : ℝ := (measureUnivNNReal μ : ℝ) ^ (2 : ℝ)⁻¹ * M
  have hvLp_ball : ∀ k, vLp k ∈ Metric.closedBall (0 : Lp H 2 μ) R₂ := fun k ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    simpa [R₂, ENNReal.toReal_ofNat] using
      Lp.norm_le_of_ae_bound (f := vLp k) (C := M) hM
        (by filter_upwards [(hv_memLp k).coeFn_toLp, hv_bdd k] with t hvt ht
            rwa [hvt])
  have h_comp := TauCeti.isCompact_toWeakSpace_closedBall
    (surjective_inclusionInDoubleDual_hilbert (E := Lp H 2 μ)) (0 : Lp H 2 μ) R₂
  obtain ⟨_, ⟨w, _, hw_eq⟩, φ, hφ_mono, hφ_lim⟩ :=
    TauCeti.isSeqCompact_toWeakSpace_of_isCompact h_comp
      (x := fun k ↦ toWeakSpace ℝ (Lp H 2 μ) (vLp k))
      (fun k ↦ Set.mem_image_of_mem _ (hvLp_ball k))
  rw [← hw_eq] at hφ_lim
  have hw_weak : ∀ f : StrongDual ℝ (Lp H 2 μ),
      Tendsto (fun j ↦ f (vLp (φ j))) atTop (𝓝 (f w)) :=
    TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hφ_lim
  have hw_eq_vlim : ∀ᵐ t ∂μ, (w : ℝ → H) t = v_lim t := by
    have h_int_eq : ∀ t₀ ∈ Set.Icc a b, ∫ s in a..t₀, (w : ℝ → H) s = ∫ s in a..t₀, v_lim s := by
      intro t₀ ht₀
      refine ext_inner_left ℝ fun u ↦ ?_
      let gfun : ℝ → H := (Set.Ioc a t₀).indicator (fun _ ↦ u)
      have hg_memLp : MemLp gfun 2 μ :=
        MemLp.of_bound (aestronglyMeasurable_const.indicator measurableSet_Ioc) ‖u‖
          (Eventually.of_forall fun t ↦ by by_cases ht : t ∈ Set.Ioc a t₀ <;> simp [gfun, ht])
      let f : StrongDual ℝ (Lp H 2 μ) := InnerProductSpace.toDual ℝ _ (hg_memLp.toLp gfun)
      have h_sub : Set.Ioc a t₀ ⊆ Set.Icc a b :=
        Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc_right ht₀.2)
      have hfw : f w = ⟪u, ∫ s in a..t₀, (w : ℝ → H) s⟫_ℝ := by
        change ⟪hg_memLp.toLp gfun, w⟫_ℝ = _
        have hw_int : IntegrableOn (w : ℝ → H) (Set.Ioc a t₀) :=
          IntegrableOn.mono_set ((Lp.memLp w).integrable one_le_two) h_sub
        rw [L2.inner_def, intervalIntegral.integral_of_le ht₀.1,
          show ⟪u, ∫ s in Set.Ioc a t₀, (w : ℝ → H) s⟫_ℝ =
            (innerSL ℝ u) (∫ s in Set.Ioc a t₀, (w : ℝ → H) s) from rfl,
          ← (innerSL ℝ u).integral_comp_comm hw_int, ← Set.inter_eq_right.mpr h_sub,
          ← MeasureTheory.setIntegral_indicator measurableSet_Ioc]
        refine MeasureTheory.integral_congr_ae ?_
        filter_upwards [hg_memLp.coeFn_toLp] with s hgs
        rw [hgs]
        by_cases hs : s ∈ Set.Ioc a t₀ <;> simp [gfun, hs, innerSL_apply_apply]
      have hfv : ∀ k, f (vLp k) = ⟪u, y_seq k t₀ - y_seq k a⟫_ℝ := fun k ↦ by
        change ⟪hg_memLp.toLp gfun, vLp k⟫_ℝ = _
        have hk_sub : Set.uIcc a t₀ ⊆ Set.uIcc a b := by
          rw [uIcc_of_le ht₀.1, uIcc_of_le hab.le]; exact Set.Icc_subset_Icc_right ht₀.2
        have hv_int_t₀ : IntegrableOn (v_seq k) (Set.Ioc a t₀) :=
          ((hv_int k).mono_set hk_sub).1
        rw [L2.inner_def, hy_rep k t₀ ht₀, add_sub_cancel_left,
          intervalIntegral.integral_of_le ht₀.1,
          show ⟪u, ∫ s in Set.Ioc a t₀, v_seq k s⟫_ℝ =
            (innerSL ℝ u) (∫ s in Set.Ioc a t₀, v_seq k s) from rfl,
          ← (innerSL ℝ u).integral_comp_comm hv_int_t₀, ← Set.inter_eq_right.mpr h_sub,
          ← MeasureTheory.setIntegral_indicator measurableSet_Ioc]
        refine MeasureTheory.integral_congr_ae ?_
        filter_upwards [hg_memLp.coeFn_toLp, (hv_memLp k).coeFn_toLp] with s hgs hvs
        rw [hgs, hvs]
        by_cases hs : s ∈ Set.Ioc a t₀ <;> simp [gfun, hs, innerSL_apply_apply]
      have hlim_rhs : Tendsto (fun j ↦ ⟪u, y_seq (φ j) t₀ - y_seq (φ j) a⟫_ℝ) atTop
          (𝓝 ⟪u, ∫ s in a..t₀, v_lim s⟫_ℝ) := by
        rw [← add_sub_cancel_left (y_lim a) (∫ s in a..t₀, v_lim s), ← hy_lim_rep t₀ ht₀]
        exact (continuous_const.inner continuous_id).continuousAt.tendsto.comp
          (((hy_unif.tendsto_at ht₀).comp hφ_mono.tendsto_atTop).sub
            ((hy_unif.tendsto_at (left_mem_Icc.mpr hab.le)).comp hφ_mono.tendsto_atTop))
      have heq := tendsto_nhds_unique (hw_weak f) (hlim_rhs.congr fun j ↦ (hfv (φ j)).symm)
      rw [hfw] at heq
      exact heq
    have hw_int : IntervalIntegrable (w : ℝ → H) volume a b := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab.le]
      exact (Lp.memLp w).integrable one_le_two
    have hw_ae := IsAbsolutelyContinuousOn.ae_hasDerivAt hab.le hw_int
      (γ := fun t ↦ ∫ s in a..t, (w : ℝ → H) s) (fun t _ ↦ by simp)
    have hv_ae := IsAbsolutelyContinuousOn.ae_hasDerivAt hab.le hv_lim_int
      (γ := fun t ↦ y_lim t) hy_lim_rep
    rw [ae_restrict_iff' measurableSet_Icc] at hw_ae hv_ae ⊢
    have hnea : ∀ᵐ t : ℝ, t ≠ a := by simp [ae_iff, measure_singleton]
    have hneb : ∀ᵐ t : ℝ, t ≠ b := by simp [ae_iff, measure_singleton]
    filter_upwards [hw_ae, hv_ae, hnea, hneb] with t hdw hdv hta htb htmem
    have hIoo : Set.Ioo a b ∈ 𝓝 t := Ioo_mem_nhds (htmem.1.lt_of_ne' hta) (htmem.2.lt_of_ne htb)
    have h_ev : (fun s ↦ ∫ u in a..s, (w : ℝ → H) u) =ᶠ[𝓝 t] fun s ↦ y_lim s - y_lim a :=
      Filter.mem_of_superset hIoo fun s hs ↦ by
        have hsI : s ∈ Set.Icc a b := Set.Ioo_subset_Icc_self hs
        change (∫ u in a..s, (w : ℝ → H) u) = y_lim s - y_lim a
        rw [h_int_eq s hsI, hy_lim_rep s hsI, add_sub_cancel_left]
    exact (hdw htmem).unique (((hdv htmem).sub_const (y_lim a)).congr_of_eventuallyEq h_ev)
  have hv_lim_memLp : MemLp v_lim 2 μ :=
    (Lp.memLp w).ae_eq hw_eq_vlim
  have hw_eq_toLp : w = hv_lim_memLp.toLp v_lim :=
    Lp.ext (EventuallyEq.trans hw_eq_vlim (EventuallyEq.symm hv_lim_memLp.coeFn_toLp))
  refine ⟨φ, hv_memLp, hv_lim_memLp, hφ_mono, fun f ↦ ?_⟩
  rw [← hw_eq_toLp]
  exact hw_weak f

/-- **Tonelli weak-$L^2$ lower semicontinuity**: if `ψ : H × H → ℝ` is continuous and convex in
the second variable on `closedBall 0 M`, `y_seq k → y_lim` uniformly on `[a, b]` inside a compact
set `K`, velocities `v_seq k` are uniformly bounded by `M` a.e., and each `∫_a^b ψ (y_seq k t,
v_seq k t) ≤ c`, then `∫_a^b ψ (y_lim t, v_lim t) ≤ c`. -/
theorem integral_le_of_convexOn_tendstoUniformlyOn
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [ProperSpace H]
    {a b M c : ℝ} (hab : a < b) (hM : 0 ≤ M) {K : Set H} (hK : IsCompact K)
    {ψ : H × H → ℝ} (hψ_cont : Continuous ψ)
    (hψ_conv : ∀ x ∈ K, ConvexOn ℝ (Metric.closedBall (0 : H) M) (fun v ↦ ψ (x, v)))
    {y_seq : ℕ → ℝ → H} {y_lim : ℝ → H} {v_seq : ℕ → ℝ → H} {v_lim : ℝ → H}
    (hy_mem : ∀ k, ∀ t ∈ Set.Icc a b, y_seq k t ∈ K)
    (hy_lim_mem : ∀ t ∈ Set.Icc a b, y_lim t ∈ K)
    (hy_unif : TendstoUniformlyOn y_seq y_lim atTop (Set.Icc a b))
    (hv_int : ∀ k, IntervalIntegrable (v_seq k) volume a b)
    (hy_rep : ∀ k, ∀ t ∈ Set.Icc a b, y_seq k t = y_seq k a + ∫ s in a..t, v_seq k s)
    (hv_bdd : ∀ k, ∀ᵐ t ∂(volume.restrict (Set.Icc a b)), ‖v_seq k t‖ ≤ M)
    (hv_lim_int : IntervalIntegrable v_lim volume a b)
    (hy_lim_rep : ∀ t ∈ Set.Icc a b, y_lim t = y_lim a + ∫ s in a..t, v_lim s)
    (hcost : ∀ k, ∫ t in a..b, ψ (y_seq k t, v_seq k t) ≤ c) :
    ∫ t in a..b, ψ (y_lim t, v_lim t) ≤ c := by
  set μ : Measure ℝ := volume.restrict (Set.Icc a b)
  have hμ_fin : IsFiniteMeasure μ := ⟨by simp [μ]⟩
  have hy_lim_cont : ContinuousOn y_lim (Set.Icc a b) :=
    IsAbsolutelyContinuousOn.continuousOn hab.le ⟨v_lim, hv_lim_int, hy_lim_rep⟩
  have hy_lim_meas : AEStronglyMeasurable y_lim μ :=
    hy_lim_cont.aestronglyMeasurable measurableSet_Icc
  have hKc : IsCompact (K ×ˢ Metric.closedBall (0 : H) M) := hK.prod (isCompact_closedBall 0 M)
  obtain ⟨B, hB⟩ := hKc.exists_bound_of_continuousOn hψ_cont.continuousOn
  obtain ⟨φ, hv_memLp, hv_lim_memLp, hφ_mono, hw_weak⟩ :=
    exists_subseq_tendstoUniformlyOn_weak_L2 hab hM hy_unif hv_int hy_rep hv_bdd hv_lim_int
      hy_lim_rep
  let vLp (k : ℕ) : Lp H 2 μ := (hv_memLp k).toLp (v_seq k)
  let w : Lp H 2 μ := hv_lim_memLp.toLp v_lim
  have hw_eq_vlim : ∀ᵐ t ∂μ, (w : ℝ → H) t = v_lim t := hv_lim_memLp.coeFn_toLp
  let S : Set (Lp H 2 μ × ℝ) :=
    {p | (∀ᵐ t ∂μ, ‖(p.1 : ℝ → H) t‖ ≤ M) ∧
      (∫ t in Set.Icc a b, ψ (y_lim t, (p.1 : ℝ → H) t) ∂volume) ≤ p.2}
  have hS_conv : Convex ℝ S := by
    rintro ⟨u₁, r₁⟩ hu₁ ⟨u₂, r₂⟩ hu₂ a₁ a₂ ha₁ ha₂ ha12
    have hmem_comb : ∀ᵐ t ∂μ, ‖((a₁ • u₁ + a₂ • u₂ : Lp H 2 μ) : ℝ → H) t‖ ≤ M := by
      filter_upwards [Lp.coeFn_add (a₁ • u₁) (a₂ • u₂), Lp.coeFn_smul a₁ u₁,
        Lp.coeFn_smul a₂ u₂, hu₁.1, hu₂.1] with t hadd hs1 hs2 h1 h2
      rw [hadd, Pi.add_apply, hs1, hs2, Pi.smul_apply, Pi.smul_apply]
      calc ‖a₁ • (u₁ : ℝ → H) t + a₂ • (u₂ : ℝ → H) t‖
          ≤ ‖a₁ • (u₁ : ℝ → H) t‖ + ‖a₂ • (u₂ : ℝ → H) t‖ := norm_add_le _ _
        _ = a₁ * ‖(u₁ : ℝ → H) t‖ + a₂ * ‖(u₂ : ℝ → H) t‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg ha₁, Real.norm_of_nonneg ha₂]
        _ ≤ a₁ * M + a₂ * M := add_le_add
            (mul_le_mul_of_nonneg_left h1 ha₁) (mul_le_mul_of_nonneg_left h2 ha₂)
        _ = M := by nlinarith
    have hi1 : IntegrableOn (fun t ↦ ψ (y_lim t, (u₁ : ℝ → H) t)) (Set.Icc a b) :=
      integrableOn_comp_compact hK hψ_cont hy_lim_meas hy_lim_mem
        (Lp.aestronglyMeasurable u₁) hu₁.1
    have hi2 : IntegrableOn (fun t ↦ ψ (y_lim t, (u₂ : ℝ → H) t)) (Set.Icc a b) :=
      integrableOn_comp_compact hK hψ_cont hy_lim_meas hy_lim_mem
        (Lp.aestronglyMeasurable u₂) hu₂.1
    have hic : IntegrableOn (fun t ↦ ψ (y_lim t, ((a₁ • u₁ + a₂ • u₂ : Lp H 2 μ) : ℝ → H) t))
        (Set.Icc a b) :=
      integrableOn_comp_compact hK hψ_cont hy_lim_meas hy_lim_mem
        (Lp.aestronglyMeasurable _) hmem_comb
    have hle_pt : ∀ᵐ t ∂μ, ψ (y_lim t, ((a₁ • u₁ + a₂ • u₂ : Lp H 2 μ) : ℝ → H) t) ≤
        a₁ * ψ (y_lim t, (u₁ : ℝ → H) t) + a₂ * ψ (y_lim t, (u₂ : ℝ → H) t) := by
      filter_upwards [Lp.coeFn_add (a₁ • u₁) (a₂ • u₂), Lp.coeFn_smul a₁ u₁,
        Lp.coeFn_smul a₂ u₂, hu₁.1, hu₂.1, ae_restrict_mem measurableSet_Icc]
        with t hadd hs1 hs2 h1 h2 htmem
      rw [hadd, Pi.add_apply, hs1, hs2, Pi.smul_apply, Pi.smul_apply]
      have h1b : (u₁ : ℝ → H) t ∈ Metric.closedBall (0 : H) M := by
        simpa [Metric.mem_closedBall, dist_zero_right] using h1
      have h2b : (u₂ : ℝ → H) t ∈ Metric.closedBall (0 : H) M := by
        simpa [Metric.mem_closedBall, dist_zero_right] using h2
      simpa only [smul_eq_mul] using (hψ_conv (y_lim t) (hy_lim_mem t htmem)).2 h1b h2b ha₁ ha₂ ha12
    have hint_le : (∫ t in Set.Icc a b, ψ (y_lim t, ((a₁ • u₁ + a₂ • u₂ : Lp H 2 μ) : ℝ → H) t))
        ≤ a₁ * (∫ t in Set.Icc a b, ψ (y_lim t, (u₁ : ℝ → H) t)) +
          a₂ * (∫ t in Set.Icc a b, ψ (y_lim t, (u₂ : ℝ → H) t)) := by
      calc ∫ t in Set.Icc a b, ψ (y_lim t, ((a₁ • u₁ + a₂ • u₂ : Lp H 2 μ) : ℝ → H) t)
          ≤ ∫ t in Set.Icc a b,
              (a₁ * ψ (y_lim t, (u₁ : ℝ → H) t) + a₂ * ψ (y_lim t, (u₂ : ℝ → H) t)) :=
            MeasureTheory.integral_mono_ae hic ((hi1.const_mul a₁).add (hi2.const_mul a₂)) hle_pt
        _ = (∫ t in Set.Icc a b, a₁ * ψ (y_lim t, (u₁ : ℝ → H) t)) +
              (∫ t in Set.Icc a b, a₂ * ψ (y_lim t, (u₂ : ℝ → H) t)) :=
            MeasureTheory.integral_add (hi1.const_mul a₁) (hi2.const_mul a₂)
        _ = a₁ * (∫ t in Set.Icc a b, ψ (y_lim t, (u₁ : ℝ → H) t)) +
              a₂ * (∫ t in Set.Icc a b, ψ (y_lim t, (u₂ : ℝ → H) t)) := by
            rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
    refine ⟨hmem_comb, hint_le.trans ?_⟩
    exact add_le_add (mul_le_mul_of_nonneg_left hu₁.2 ha₁) (mul_le_mul_of_nonneg_left hu₂.2 ha₂)
  have hS_cl : IsClosed S := by
    rw [← isSeqClosed_iff_isClosed]
    rintro p ⟨u, r⟩ hp_mem hp_tend
    have hu_tend : Tendsto (fun n ↦ (p n).1) atTop (𝓝 u) := continuous_fst.continuousAt.tendsto.comp
      hp_tend
    have hr_tend : Tendsto (fun n ↦ (p n).2) atTop (𝓝 r) := continuous_snd.continuousAt.tendsto.comp
      hp_tend
    obtain ⟨ns, hns_mono, hns_ae⟩ :=
      (MeasureTheory.tendstoInMeasure_of_tendsto_Lp hu_tend).exists_seq_tendsto_ae
    have hu_bdd : ∀ᵐ t ∂μ, ‖(u : ℝ → H) t‖ ≤ M := by
      filter_upwards [hns_ae, ae_all_iff.mpr fun j ↦ (hp_mem (ns j)).1] with t ht hjt
      exact le_of_tendsto ht.norm (Eventually.of_forall hjt)
    have hint_lim : Tendsto (fun j ↦ ∫ t in Set.Icc a b, ψ (y_lim t, ((p (ns j)).1 : ℝ → H) t))
        atTop (𝓝 (∫ t in Set.Icc a b, ψ (y_lim t, (u : ℝ → H) t))) := by
      refine MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ ↦ B)
        (fun j ↦ hψ_cont.comp_aestronglyMeasurable (hy_lim_meas.prodMk
          (Lp.aestronglyMeasurable (p (ns j)).1)))
        (integrableOn_const (C := B) (hs := measure_Icc_lt_top.ne)) (fun j ↦ ?_) ?_
      · filter_upwards [(hp_mem (ns j)).1, ae_restrict_mem measurableSet_Icc] with t hjt htmem
        exact hB (y_lim t, ((p (ns j)).1 : ℝ → H) t)
          ⟨hy_lim_mem t htmem, by simpa [Metric.mem_closedBall, dist_zero_right] using hjt⟩
      · filter_upwards [hns_ae] with t ht
        exact (hψ_cont.continuousAt.tendsto).comp (tendsto_const_nhds.prodMk_nhds ht)
    refine ⟨hu_bdd, le_of_tendsto_of_tendsto hint_lim (hr_tend.comp hns_mono.tendsto_atTop) ?_⟩
    exact Eventually.of_forall fun j ↦ (hp_mem (ns j)).2
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have huc := hKc.uniformContinuousOn_of_continuous hψ_cont.continuousOn
  obtain ⟨δ, hδ_pos, hδ_uc⟩ := Metric.uniformContinuousOn_iff.mp huc (ε / (b - a))
    (div_pos hε (sub_pos.mpr hab))
  obtain ⟨J, hJ⟩ := eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp hy_unif δ hδ_pos)
  have h_shift_mem : ∀ j : ℕ, (vLp (φ (j + J)), c + ε) ∈ S := fun j ↦ by
    set k := φ (j + J)
    have hk_ge : J ≤ k := J.le_add_left j |>.trans (hφ_mono.id_le (j + J))
    have h_diff_pt : ∀ᵐ t ∂μ,
        ψ (y_lim t, (vLp k : ℝ → H) t) ≤ ψ (y_seq k t, v_seq k t) + ε / (b - a) := by
      filter_upwards [(hv_memLp k).coeFn_toLp, hv_bdd k, ae_restrict_mem measurableSet_Icc]
        with t hvt hbdd htmem
      rw [hvt]
      have h1 : (y_lim t, v_seq k t) ∈ K ×ˢ Metric.closedBall (0 : H) M :=
        ⟨hy_lim_mem t htmem, by simpa [Metric.mem_closedBall, dist_zero_right] using hbdd⟩
      have h2 : (y_seq k t, v_seq k t) ∈ K ×ˢ Metric.closedBall (0 : H) M :=
        ⟨hy_mem k t htmem, by simpa [Metric.mem_closedBall, dist_zero_right] using hbdd⟩
      have hdist : dist (y_lim t, v_seq k t) (y_seq k t, v_seq k t) < δ := by
        simpa [Prod.dist_eq, dist_comm] using hJ k hk_ge t htmem
      have huc_t := hδ_uc _ h1 _ h2 hdist
      rw [Real.dist_eq] at huc_t
      linarith [(abs_lt.mp huc_t).2]
    have hi_lim : IntegrableOn (fun t ↦ ψ (y_lim t, (vLp k : ℝ → H) t)) (Set.Icc a b) :=
      integrableOn_comp_compact hK hψ_cont hy_lim_meas hy_lim_mem (Lp.aestronglyMeasurable _)
        (by filter_upwards [(hv_memLp k).coeFn_toLp, hv_bdd k] with t hvt h; rwa [hvt])
    have hi_seq : IntegrableOn (fun t ↦ ψ (y_seq k t, v_seq k t)) (Set.Icc a b) :=
      integrableOn_comp_compact hK hψ_cont
        ((IsAbsolutelyContinuousOn.continuousOn hab.le
          ⟨v_seq k, hv_int k, hy_rep k⟩).aestronglyMeasurable measurableSet_Icc)
        (hy_mem k) ((hv_memLp k).aestronglyMeasurable) (hv_bdd k)
    refine ⟨by filter_upwards [(hv_memLp k).coeFn_toLp, hv_bdd k] with t hvt h; rwa [hvt], ?_⟩
    have hint_le := MeasureTheory.integral_mono_ae hi_lim
      (hi_seq.add (integrableOn_const (C := ε / (b - a)) (hs := measure_Icc_lt_top.ne))) h_diff_pt
    rw [show ((fun t ↦ ψ (y_seq k t, v_seq k t)) + fun _ ↦ ε / (b - a)) =
        fun t ↦ ψ (y_seq k t, v_seq k t) + ε / (b - a) from rfl,
      MeasureTheory.integral_add hi_seq (integrableOn_const (hs := measure_Icc_lt_top.ne)),
      MeasureTheory.setIntegral_const, Real.volume_real_Icc_of_le hab.le, smul_eq_mul,
      ← intervalIntegral_eq_integral_Icc_le hab.le (fun t ↦ ψ (y_seq k t, v_seq k t))] at hint_le
    have hmul : (b - a) * (ε / (b - a)) = ε := mul_div_cancel₀ ε (sub_pos.mpr hab).ne'
    linarith [hcost k]
  have hw_pair_mem : (w, c + ε) ∈ S := by
    refine TauCeti.isSeqClosed_toWeakSpace_image_iff.mp
      (hS_conv.isClosed_toWeakSpace_image ℝ hS_cl).isSeqClosed h_shift_mem
      (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mpr fun f ↦ ?_)
    let f₁ : StrongDual ℝ (Lp H 2 μ) := f.comp (ContinuousLinearMap.inl ℝ (Lp H 2 μ) ℝ)
    have hweak_shift : Tendsto (fun j ↦ f₁ (vLp (φ (j + J)))) atTop (𝓝 (f₁ w)) :=
      (hw_weak f₁).comp (tendsto_add_atTop_nat J)
    have hfun : (fun j ↦ f (vLp (φ (j + J)), c + ε)) =
        fun j ↦ f₁ (vLp (φ (j + J))) + f (0, c + ε) := funext fun j ↦ by
      change f (vLp (φ (j + J)), c + ε) = f (vLp (φ (j + J)), 0) + f (0, c + ε)
      rw [← map_add]; simp
    have hlim_val : f (w, c + ε) = f₁ w + f (0, c + ε) := by
      change f (w, c + ε) = f (w, 0) + f (0, c + ε)
      rw [← map_add]; simp
    rw [hfun, hlim_val]
    exact hweak_shift.add tendsto_const_nhds
  have hcongr_vlim : ∫ t in a..b, ψ (y_lim t, v_lim t) =
      ∫ t in Set.Icc a b, ψ (y_lim t, (w : ℝ → H) t) := by
    rw [intervalIntegral_eq_integral_Icc_le hab.le]
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards [hw_eq_vlim] with t ht
    rw [ht]
  linarith [hw_pair_mem.2]

end TonelliLSC

/-! ## 3. Sharpness Witness for Nonconvex Velocity Integrands -/

section Sharpness

/-- Sharpness of velocity convexity in `ODE.integral_le_of_convexOn_tendstoUniformlyOn`: with the
nonconvex integrand `ψ(x, v) = 1 - v ^ 2`, smooth oscillatory curves `y_k(t) =
sin(2π(k+1)t)/(2π(k+1))` converge uniformly to `0` on `[0, 1]` with `|y_k'(t)| ≤ 1` and cost
`∫_0^1 (1 - y_k'(t)^2) dt = 1 / 2`, whereas the limit curve `y = 0` has cost `1 > 1 / 2`. -/
theorem exists_tonelli_nonconvex_sharpness :
    let ψ : ℝ × ℝ → ℝ := fun p ↦ 1 - p.2 ^ 2
    let y_seq : ℕ → ℝ → ℝ := fun k t ↦ Real.sin (2 * Real.pi * ((k : ℝ) + 1) * t) /
      (2 * Real.pi * ((k : ℝ) + 1))
    let v_seq : ℕ → ℝ → ℝ := fun k t ↦ Real.cos (2 * Real.pi * ((k : ℝ) + 1) * t)
    Continuous ψ ∧
      TendstoUniformlyOn y_seq (fun _ ↦ 0) atTop (Set.Icc 0 1) ∧
      (∀ k, ∀ t ∈ Set.Icc (0 : ℝ) 1, y_seq k t = y_seq k 0 + ∫ s in (0 : ℝ)..t, v_seq k s) ∧
      (∀ k, ∀ t, ‖v_seq k t‖ ≤ 1) ∧
      (∀ k, ∫ t in (0 : ℝ)..1, ψ (y_seq k t, v_seq k t) = 1 / 2) ∧
      ∫ _t in (0 : ℝ)..1, ψ (0, 0) = 1 := by
  intro ψ y_seq v_seq
  refine ⟨continuous_const.sub (continuous_snd.pow 2), ?_, ?_, ?_, ?_, by simp [ψ]⟩
  · rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine eventually_atTop.mpr ⟨N, fun k hk t _ ↦ ?_⟩
    rw [Real.dist_eq, zero_sub, abs_neg]
    have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hden_pos : 0 < 2 * Real.pi * ((k : ℝ) + 1) := by positivity
    have h1 : |y_seq k t| ≤ 1 / (2 * Real.pi * ((k : ℝ) + 1)) := by
      dsimp only [y_seq]
      rw [abs_div, abs_of_pos hden_pos]
      exact div_le_div_of_nonneg_right (Real.abs_sin_le_one _) hden_pos.le
    have h2 : 1 / (2 * Real.pi * ((k : ℝ) + 1)) < 1 / ((k : ℝ) + 1) :=
      one_div_lt_one_div_of_lt hk_pos (by nlinarith [Real.two_le_pi])
    have h3 : 1 / ((k : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hk 1)
    linarith
  · intro k t _
    have hc : ∀ s : ℝ, HasDerivAt (y_seq k) (v_seq k s) s := fun s ↦ by
      have hpos : 2 * Real.pi * ((k : ℝ) + 1) ≠ 0 := by positivity
      have harg : HasDerivAt (fun u : ℝ ↦ 2 * Real.pi * ((k : ℝ) + 1) * u)
          (2 * Real.pi * ((k : ℝ) + 1)) s := by
        simpa using (hasDerivAt_id s).const_mul (2 * Real.pi * ((k : ℝ) + 1))
      have hd := ((Real.hasDerivAt_sin _).comp s harg).div_const (2 * Real.pi * ((k : ℝ) + 1))
      simpa only [Function.comp_def, y_seq, v_seq, mul_div_cancel_right₀ _ hpos] using hd
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hc s)
      ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 t)
    simp only [y_seq, mul_zero, Real.sin_zero, zero_div] at hftc ⊢
    linarith
  · intro k t
    rw [Real.norm_eq_abs]
    exact Real.abs_cos_le_one _
  · intro k
    have hc_pos : (4 * Real.pi * ((k : ℝ) + 1)) ≠ 0 := by positivity
    have hint_sin : ∫ t in (0 : ℝ)..1,
        Real.cos (4 * Real.pi * ((k : ℝ) + 1) * t) = 0 := by
      have hd : ∀ t : ℝ, HasDerivAt
          (fun s ↦ Real.sin (4 * Real.pi * ((k : ℝ) + 1) * s) / (4 * Real.pi * ((k : ℝ) + 1)))
          (Real.cos (4 * Real.pi * ((k : ℝ) + 1) * t)) t := fun t ↦ by
        have harg : HasDerivAt (fun u : ℝ ↦ 4 * Real.pi * ((k : ℝ) + 1) * u)
            (4 * Real.pi * ((k : ℝ) + 1)) t := by
          simpa using (hasDerivAt_id t).const_mul (4 * Real.pi * ((k : ℝ) + 1))
        have h := ((Real.hasDerivAt_sin _).comp t harg).div_const (4 * Real.pi * ((k : ℝ) + 1))
        simpa only [Function.comp_def, mul_div_cancel_right₀ _ hc_pos] using h
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hd t)
        ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 1)
      have hsin1 : Real.sin (4 * Real.pi * ((k : ℝ) + 1) * 1) = 0 := by
        rw [mul_one, show 4 * Real.pi * ((k : ℝ) + 1) = ↑(4 * (k + 1)) * Real.pi by
          push_cast; ring]
        exact Real.sin_nat_mul_pi (4 * (k + 1))
      simp only [hsin1, zero_div, mul_zero, Real.sin_zero, sub_self] at hftc
      exact hftc
    have hfun : (fun t : ℝ ↦ ψ (y_seq k t, v_seq k t)) =
        fun t ↦ (1 / 2 : ℝ) - (1 / 2 : ℝ) * Real.cos (4 * Real.pi * ((k : ℝ) + 1) * t) := by
      ext t
      dsimp only [ψ, v_seq]
      have hcos2 := Real.cos_sq' (2 * Real.pi * ((k : ℝ) + 1) * t)
      have hdouble := Real.cos_two_mul (2 * Real.pi * ((k : ℝ) + 1) * t)
      rw [show 2 * (2 * Real.pi * ((k : ℝ) + 1) * t) = 4 * Real.pi * ((k : ℝ) + 1) * t by ring]
        at hdouble
      linarith
    have hcos_int : IntervalIntegrable (fun t ↦ Real.cos (4 * Real.pi * ((k : ℝ) + 1) * t))
        volume 0 1 :=
      (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 1
    rw [hfun, intervalIntegral.integral_sub intervalIntegrable_const (hcos_int.const_mul (1 / 2)),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul, hint_sin]
    norm_num

end Sharpness

end ODE
