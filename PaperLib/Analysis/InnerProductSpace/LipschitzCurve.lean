/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.LocallyConvex.WeakSpace
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous

import PaperLib.Analysis.Variational.WeakStarCompactness
import PaperLib.Optimization.QuasiFejer.QuasiFejer
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import TauCeti.Topology.Algebra.Module.WeakSpace.Basic
import TauCeti.Topology.Algebra.Module.WeakSpace.DiagonalNet
import TauCeti.Topology.Algebra.Module.WeakSpace.GammaConvergence
import TauCeti.Topology.Algebra.Module.WeakSpace.Semicontinuity

/-!
# Kōmura Differentiability, Bochner Calculus, and Continuous-Time Opial Theory on Hilbert Spaces

This module develops infinite-dimensional trajectory calculus and weak asymptotic convergence on
arbitrary (not necessarily finite-dimensional or separable) real Hilbert spaces `H`:

1. **Kōmura–Radon–Nikodym differentiability and Bochner fundamental theorem of calculus**:
   every curve `γ : ℝ → H` that is `K`-Lipschitz on `[a, b]` (`a ≤ b`) is strongly differentiable
   almost everywhere on `(a, b)` (`InnerProductSpace.lipschitzOnWith_ae_hasDerivAt_Ioo`), has
   derivative norm
   bounded almost everywhere by `K` (`InnerProductSpace.ae_norm_deriv_le_of_lipschitzOnWith`),
   and has
   Bochner-integrable derivative
   (`InnerProductSpace.intervalIntegrable_deriv_of_lipschitzOnWith`) satisfying
   `∫ t in a..b, deriv γ t = γ b - γ a`
   (`InnerProductSpace.integral_deriv_eq_sub_of_lipschitzOnWith`) and
   `‖γ b - γ a‖ ≤ ∫ t in a..b, ‖deriv γ t‖`
   (`InnerProductSpace.norm_sub_le_integral_norm_deriv_of_lipschitzOnWith`). Locally Lipschitz
   trajectories
   on half-lines `[t₀, ∞)` are strongly differentiable almost everywhere on `(t₀, ∞)` and `[t₀,
   ∞)`
   (`InnerProductSpace.ae_hasDerivAt_of_locally_lipschitzOn_Ioi`,
   `InnerProductSpace.ae_hasDerivAt_of_locally_lipschitzOn_Ici`), and `K`-Lipschitzness on `[a,
   b]` is
   characterized by absolute continuity together with a.e. differentiability and `‖deriv γ t‖ ≤ K`
   (`InnerProductSpace.lipschitzOnWith_of_ae_hasDerivAt_norm_le`,
   `InnerProductSpace.lipschitzOnWith_Icc_iff_ae_hasDerivAt_norm_le`).
2. **Inner-product and quadratic-energy calculus along Lipschitz curves**:
   along two curves Lipschitz on `[a, b]`, `t ↦ ⟪γ₁ t, γ₂ t⟫_ℝ` is absolutely continuous on
   `[a, b]` (`InnerProductSpace.absolutelyContinuousOnInterval_inner_of_lipschitzOnWith`), has
   a.e.
   derivative `⟪deriv γ₁ t, γ₂ t⟫_ℝ + ⟪γ₁ t, deriv γ₂ t⟫_ℝ`
   (`InnerProductSpace.ae_hasDerivAt_inner_of_lipschitzOnWith`), and satisfies integration by
   parts
   (`InnerProductSpace.integral_inner_deriv_eq_sub_of_lipschitzOnWith`), with corresponding
   quadratic-energy
   identities for `t ↦ ‖γ t‖ ^ 2 / 2`
   (`InnerProductSpace.absolutelyContinuousOnInterval_half_norm_sq_of_lipschitzOnWith`,
   `InnerProductSpace.ae_hasDerivAt_half_norm_sq_of_lipschitzOnWith`,
   `InnerProductSpace.integral_inner_deriv_self_eq_half_norm_sq_sub_of_lipschitzOnWith`).
3. **Continuous-time Opial weak convergence**:
   subsequential uniqueness upgrades norm-bounded sequences and half-line trajectories to full
   weak
   convergence (`InnerProductSpace.tendsto_toWeakSpace_of_bounded_of_forall_subseq`,
   `InnerProductSpace.tendsto_toWeakSpace_atTop_of_bounded_of_forall_subseq`), yielding the
   continuous-time
   Opial weak convergence theorem
   (`InnerProductSpace.existsUnique_mem_and_tendsto_toWeakSpace_atTop_of_tendsto_norm_sub_ge`,
   `InnerProductSpace.existsUnique_mem_and_tendsto_toWeakSpace_atTop_of_forall_tendsto_norm_sub`,
   `InnerProductSpace.exists_mem_and_tendsto_toWeakSpace_atTop_of_forall_tendsto_norm_sub`).
4. **Infinite-dimensional `ℓ²(ℕ; ℝ)` witnesses and sharpness counterexamples**:
   explicit Lipschitz Bochner FTC and weak-but-not-strong unit-sphere Opial witnesses in
   `lp (fun _ : ℕ ↦ ℝ) 2`, alongside corner non-differentiability and oscillating unit-sphere
   sharpness counterexamples.

## Main declarations

* `InnerProductSpace.lipschitzOnWith_ae_hasDerivAt_Ioo`,
  `InnerProductSpace.ae_norm_deriv_le_of_lipschitzOnWith`,
  `InnerProductSpace.intervalIntegrable_deriv_of_lipschitzOnWith`,
  `InnerProductSpace.integral_deriv_eq_sub_of_lipschitzOnWith`,
  `InnerProductSpace.norm_sub_le_integral_norm_deriv_of_lipschitzOnWith`,
  `InnerProductSpace.ae_hasDerivAt_of_locally_lipschitzOn_Ioi`,
  `InnerProductSpace.ae_hasDerivAt_of_locally_lipschitzOn_Ici`,
  `InnerProductSpace.lipschitzOnWith_of_ae_hasDerivAt_norm_le`,
  `InnerProductSpace.lipschitzOnWith_Icc_iff_ae_hasDerivAt_norm_le`.
* `InnerProductSpace.absolutelyContinuousOnInterval_inner_of_lipschitzOnWith`,
  `InnerProductSpace.ae_hasDerivAt_inner_of_lipschitzOnWith`,
  `InnerProductSpace.integral_inner_deriv_eq_sub_of_lipschitzOnWith`,
  `InnerProductSpace.absolutelyContinuousOnInterval_half_norm_sq_of_lipschitzOnWith`,
  `InnerProductSpace.ae_hasDerivAt_half_norm_sq_of_lipschitzOnWith`,
  `InnerProductSpace.integral_inner_deriv_self_eq_half_norm_sq_sub_of_lipschitzOnWith`.
* `InnerProductSpace.tendsto_toWeakSpace_of_bounded_of_forall_subseq`,
  `InnerProductSpace.tendsto_toWeakSpace_atTop_of_bounded_of_forall_subseq`,
  `InnerProductSpace.existsUnique_mem_and_tendsto_toWeakSpace_atTop_of_tendsto_norm_sub_ge`,
  `InnerProductSpace.existsUnique_mem_and_tendsto_toWeakSpace_atTop_of_forall_tendsto_norm_sub`,
  `InnerProductSpace.exists_mem_and_tendsto_toWeakSpace_atTop_of_forall_tendsto_norm_sub`.
* `InnerProductSpace.exists_lipschitz_curve_lp_two_integral_deriv_witness`,
  `InnerProductSpace.exists_continuous_opial_weak_not_norm_lp_two_witness`,
  `InnerProductSpace.not_hasDerivAt_abs_smul_zero`,
  `InnerProductSpace.exists_bounded_unit_sphere_not_opial_cluster_mem`.

## References

* Mikhail Karapetyants, *A fast continuous time approach for non-smooth convex optimization
  using Tikhonov regularization technique*, arXiv:2303.09980 (2023) (source licensed under CC BY
  4.0).
-/

public section

open Filter MeasureTheory Set TauCeti Topology
open scoped ENNReal NNReal InnerProductSpace lp

namespace InnerProductSpace

/-! ### 1. Kōmura Differentiability and Bochner FTC for Lipschitz Curves -/

section KomuraFTC

private lemma countable_of_orthonormal {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [TopologicalSpace.SeparableSpace E] {v : ι → E}
    (hv : Orthonormal ℝ v) : Countable ι := by
  refine Pairwise.countable_of_isOpen_disjoint (s := fun i ↦ Metric.ball (v i) (2⁻¹ : ℝ))
    (fun i j hij ↦ Metric.ball_disjoint_ball ?_) (fun _ ↦ Metric.isOpen_ball)
    fun i ↦ ⟨v i, Metric.mem_ball_self (by norm_num)⟩
  have hsq : dist (v i) (v j) ^ 2 = 2 := by
    rw [dist_eq_norm, norm_sub_sq_real, hv.1 i, hv.1 j, hv.inner_eq_zero hij]; norm_num
  nlinarith [dist_nonneg (x := v i) (y := v j)]

private lemma ae_Ioc_iff_ae_Ioo {P : ℝ → Prop} {a b : ℝ} :
    (∀ᵐ t ∂volume.restrict (Ioc a b), P t) ↔ (∀ᵐ t ∂volume.restrict (Ioo a b), P t) := by
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]

/-- Core separable Hilbert-basis reconstruction engine: for `a < b` and `γ : ℝ → H` `K`-Lipschitz
on `[a, b]`, constructs a Bochner-integrable velocity `v : ℝ → H` bounded a.e. by `K` such that
`γ t = γ a + ∫ s in a..t, v s` for all `t ∈ [a, b]` and `HasDerivAt γ (v t) t` a.e. on `(a, b)`.
-/
private lemma exists_intervalIntegrable_velocity_of_lipschitzOnWith {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {γ : ℝ → H} {a b : ℝ} {K : ℝ≥0} (hab : a < b) (hγ : LipschitzOnWith K γ (Icc a b)) :
    ∃ v : ℝ → H, IntervalIntegrable v volume a b ∧
      (∀ᵐ t ∂volume.restrict (Ioo a b), ‖v t‖ ≤ K) ∧
      (∀ t ∈ Icc a b, γ t = γ a + ∫ s in a..t, v s) ∧
      (∀ᵐ t ∂volume.restrict (Ioo a b), HasDerivAt γ (v t) t) := by
  let S : Submodule ℝ H := (Submodule.span ℝ (γ '' Icc a b)).topologicalClosure
  have hγS (t : ℝ) (ht : t ∈ Icc a b) : γ t ∈ S :=
    Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨t, ht, rfl⟩)
  have : CompleteSpace S := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  have : TopologicalSpace.SeparableSpace S := by
    have hsep : TopologicalSpace.IsSeparable (S : Set H) := by
      rw [Submodule.topologicalClosure_coe]
      exact (hγ.continuousOn.isSeparable_image (.of_separableSpace _)).span.closure
    exact hsep.separableSpace
  obtain ⟨w, e, -⟩ := exists_hilbertBasis ℝ S
  have : Countable w := countable_of_orthonormal e.orthonormal
  let f : w → ℝ → ℝ := fun i t ↦ ⟪((e i : S) : H), γ t⟫_ℝ
  have hf_lip (i : w) : LipschitzOnWith K (f i) (Icc a b) := by
    refine LipschitzOnWith.of_dist_le_mul fun s hs t ht ↦ ?_
    have he_norm : ‖((e i : S) : H)‖ = 1 := e.orthonormal.1 i
    calc dist (f i s) (f i t)
        = ‖⟪((e i : S) : H), γ s - γ t⟫_ℝ‖ := by simp only [f, dist_eq_norm, ← inner_sub_right]
      _ ≤ ‖((e i : S) : H)‖ * ‖γ s - γ t‖ := norm_inner_le_norm _ _
      _ = dist (γ s) (γ t) := by rw [he_norm, one_mul, dist_eq_norm]
      _ ≤ K * dist s t := hγ.dist_le_mul s hs t ht
  have hf_ac (i : w) : AbsolutelyContinuousOnInterval (f i) a b := by
    refine LipschitzOnWith.absolutelyContinuousOnInterval (K := K) ?_
    rw [uIcc_of_le hab.le]; exact hf_lip i
  have hae_coord : ∀ᵐ t ∂volume.restrict (Ioo a b), ∀ i : w,
      HasDerivAt (f i) (deriv (f i) t) t := by
    rw [ae_all_iff]; intro i; rw [ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [(hf_ac i).ae_differentiableAt] with t ht ht_mem
    refine (ht ?_).hasDerivAt
    rw [uIcc_of_le hab.le]; exact Ioo_subset_Icc_self ht_mem
  have hbessel : ∀ t ∈ Ioo a b, (∀ i : w, HasDerivAt (f i) (deriv (f i) t) t) →
      ∀ F : Finset w, ∑ i ∈ F, ‖deriv (f i) t‖ ^ (2 : ℝ≥0∞).toReal ≤ (K : ℝ) ^ 2 := by
    intro t ht hd F
    let u : S := ∑ i ∈ F, deriv (f i) t • e i
    have hu_sq : ‖u‖ ^ 2 = ∑ i ∈ F, ‖deriv (f i) t‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, e.orthonormal.inner_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_; simp [Real.norm_eq_abs, sq]
    let g : ℝ → ℝ := fun s ↦ ⟪(u : H), γ s⟫_ℝ
    have hg_eq (s : ℝ) : g s = ∑ i ∈ F, deriv (f i) t * f i s := by
      simp [g, u, f, sum_inner, inner_smul_left]
    have hg_deriv : HasDerivAt g (‖u‖ ^ 2) t := by
      have hsum : HasDerivAt (fun s ↦ ∑ i ∈ F, deriv (f i) t * f i s)
          (∑ i ∈ F, deriv (f i) t * deriv (f i) t) t :=
        HasDerivAt.fun_sum fun i _ ↦ (hd i).const_mul (deriv (f i) t)
      have hval : ∑ i ∈ F, deriv (f i) t * deriv (f i) t = ‖u‖ ^ 2 := by
        rw [hu_sq]; refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Real.norm_eq_abs, sq_abs, sq]
      simpa only [← hg_eq, hval] using hsum
    have hg_lip : LipschitzOnWith (‖u‖₊ * K) g (Icc a b) := by
      refine LipschitzOnWith.of_dist_le_mul fun s₁ hs₁ s₂ hs₂ ↦ ?_
      calc dist (g s₁) (g s₂)
          = ‖⟪(u : H), γ s₁ - γ s₂⟫_ℝ‖ := by simp only [g, dist_eq_norm, ← inner_sub_right]
        _ ≤ ‖(u : H)‖ * ‖γ s₁ - γ s₂‖ := norm_inner_le_norm _ _
        _ = ‖u‖ * dist (γ s₁) (γ s₂) := by rw [Submodule.norm_coe, dist_eq_norm]
        _ ≤ ‖u‖ * (K * dist s₁ s₂) :=
          mul_le_mul_of_nonneg_left (hγ.dist_le_mul s₁ hs₁ s₂ hs₂) (norm_nonneg u)
        _ = ↑(‖u‖₊ * K) * dist s₁ s₂ := by simp [NNReal.coe_mul, mul_assoc]
    have hle_mul : ‖u‖ ^ 2 ≤ ‖u‖ * K := by
      simpa [Real.norm_of_nonneg (sq_nonneg ‖u‖), NNReal.coe_mul] using
        hg_deriv.le_of_lipschitzOn (Icc_mem_nhds ht.1 ht.2) hg_lip
    have hu_le : ‖u‖ ≤ K := by
      rcases eq_or_lt_of_le (norm_nonneg u) with h0 | hpos
      · rw [← h0]; exact K.coe_nonneg
      · exact le_of_mul_le_mul_left (by linarith [sq ‖u‖]) hpos
    simp only [ENNReal.toReal_ofNat, Real.rpow_two]
    rw [← hu_sq]; exact pow_le_pow_left₀ (norm_nonneg u) hu_le 2
  let vS : ℝ → S := fun t ↦ ∑' i : w, deriv (f i) t • e i
  let v : ℝ → H := fun t ↦ (vS t : H)
  have hvS_good : ∀ t ∈ Ioo a b, (∀ i : w, HasDerivAt (f i) (deriv (f i) t) t) →
      ‖vS t‖ ≤ K ∧ (∀ i : w, ⟪e i, vS t⟫_ℝ = deriv (f i) t) ∧
      Tendsto (fun F : Finset w ↦ ∑ i ∈ F, deriv (f i) t • e i) atTop (𝓝 (vS t)) := by
    intro t ht hd
    have hmem : Memℓp (fun i : w ↦ deriv (f i) t) 2 := memℓp_gen' (hbessel t ht hd)
    let c : ℓ²(w, ℝ) := ⟨fun i ↦ deriv (f i) t, hmem⟩
    have hc_hasSum : HasSum (fun i : w ↦ deriv (f i) t • e i) (e.repr.symm c) :=
      e.hasSum_repr_symm c
    have hvS_eq : vS t = e.repr.symm c := hc_hasSum.tsum_eq
    have hc_norm_sq : ‖c‖ ^ 2 ≤ (K : ℝ) ^ 2 := by
      have hsum_c := lp.hasSum_norm (by simp : 0 < (2 : ℝ≥0∞).toReal) c
      simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hsum_c
      rw [← hsum_c.tsum_eq]
      exact Real.tsum_le_of_sum_le (fun _ ↦ sq_nonneg _) fun F ↦ by
        simpa [c, Real.rpow_two] using hbessel t ht hd F
    have hc_norm : ‖c‖ ≤ K := by nlinarith [norm_nonneg c, K.coe_nonneg]
    refine ⟨?_, fun i ↦ ?_, ?_⟩
    · rw [hvS_eq, LinearIsometryEquiv.norm_map]; exact hc_norm
    · rw [hvS_eq, ← e.repr_apply_apply, LinearIsometryEquiv.apply_symm_apply]; rfl
    · rw [hvS_eq]; exact hc_hasSum
  have hvS_meas : AEStronglyMeasurable vS (volume.restrict (Ioc a b)) := by
    refine aestronglyMeasurable_of_tendsto_ae (u := (atTop : Filter (Finset w)))
      (f := fun (F : Finset w) (t : ℝ) ↦ ∑ i ∈ F, deriv (f i) t • e i)
      (fun F ↦ Finset.aestronglyMeasurable_fun_sum F fun i _ ↦
        (aestronglyMeasurable_deriv (f i) _).smul_const (e i)) ?_
    rw [ae_Ioc_iff_ae_Ioo]
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hae_coord] with t ht hd
    exact (hvS_good t ht hd).2.2
  have hvS_bound_Ioo : ∀ᵐ t ∂volume.restrict (Ioo a b), ‖vS t‖ ≤ K := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hae_coord] with t ht hd
    exact (hvS_good t ht hd).1
  have hvS_int : IntervalIntegrable vS volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le]
    exact (MemLp.of_bound hvS_meas K (ae_Ioc_iff_ae_Ioo.mpr hvS_bound_Ioo)).integrable one_le_two
  have hv_int : IntervalIntegrable v volume a b :=
    ⟨S.subtypeL.integrable_comp hvS_int.1, S.subtypeL.integrable_comp hvS_int.2⟩
  have hrep (t : ℝ) (ht : t ∈ Icc a b) : γ t = γ a + ∫ s in a..t, v s := by
    have hsub : uIcc a t ⊆ uIcc a b := by
      rw [uIcc_of_le ht.1, uIcc_of_le hab.le]; exact Icc_subset_Icc_right ht.2
    have hvS_int_t : IntervalIntegrable vS volume a t := hvS_int.mono_set hsub
    let diffS : S := ⟨γ t - γ a, S.sub_mem (hγS t ht) (hγS a (left_mem_Icc.mpr hab.le))⟩
    have heqS : ∫ s in a..t, vS s = diffS := by
      apply e.repr.injective; ext i
      rw [e.repr_apply_apply, e.repr_apply_apply]
      have hcomm : ⟪e i, ∫ s in a..t, vS s⟫_ℝ = ∫ s in a..t, ⟪e i, vS s⟫_ℝ :=
        ((innerSL ℝ (e i)).intervalIntegral_comp_comm hvS_int_t).symm
      have hcongr : ∫ s in a..t, ⟪e i, vS s⟫_ℝ = ∫ s in a..t, deriv (f i) s := by
        refine intervalIntegral.integral_congr_ae_restrict ?_
        rw [uIoc_of_le ht.1, Filter.EventuallyEq, ae_Ioc_iff_ae_Ioo]
        have hsub_oo : Ioo a t ⊆ Ioo a b := Ioo_subset_Ioo_right ht.2
        filter_upwards [ae_restrict_mem measurableSet_Ioo,
          ae_restrict_of_ae_restrict_of_subset hsub_oo hae_coord] with s hs hd
        exact (hvS_good s (hsub_oo hs) hd).2.1 i
      rw [hcomm, hcongr, ((hf_ac i).mono hsub).integral_deriv_eq_sub]
      simp only [f, diffS, Submodule.coe_inner, ← inner_sub_right]
    have hcoe : ∫ s in a..t, v s = ((∫ s in a..t, vS s : S) : H) :=
      S.subtypeL.intervalIntegral_comp_comm hvS_int_t
    rw [hcoe, heqS]
    simp [diffS]
  have hae_deriv : ∀ᵐ t ∂volume.restrict (Ioo a b), HasDerivAt γ (v t) t := by
    rw [ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [hv_int.ae_hasDerivAt_integral] with t ht ht_oo
    have ht_cc : t ∈ uIcc a b := by rw [uIcc_of_le hab.le]; exact Ioo_subset_Icc_self ht_oo
    have hd_int : HasDerivAt (fun x ↦ γ a + ∫ s in a..x, v s) (v t) t := by
      simpa using (ht ht_cc a left_mem_uIcc).const_add (γ a)
    refine hd_int.congr_of_eventuallyEq ?_
    filter_upwards [Icc_mem_nhds ht_oo.1 ht_oo.2] with x hx
    exact hrep x hx
  exact ⟨v, hv_int, hvS_bound_Ioo, hrep, hae_deriv⟩

/-- **Kōmura differentiability for Lipschitz curves in a real Hilbert space.** Every curve
`γ : ℝ → H` into a real Hilbert space (not assumed finite-dimensional or separable) that is
`K`-Lipschitz on `[a, b]` has strong derivative `deriv γ t` at Lebesgue-almost every
`t ∈ (a, b)`. -/
theorem lipschitzOnWith_ae_hasDerivAt_Ioo {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {γ : ℝ → H} {a b : ℝ} {K : ℝ≥0} (hγ : LipschitzOnWith K γ (Icc a b)) :
    ∀ᵐ t ∂volume.restrict (Ioo a b), HasDerivAt γ (deriv γ t) t := by
  rcases lt_or_ge a b with hab | hba
  · obtain ⟨v, -, -, -, hae⟩ := exists_intervalIntegrable_velocity_of_lipschitzOnWith hab hγ
    filter_upwards [hae] with t ht
    rwa [ht.deriv]
  · simp [Ioo_eq_empty_of_le hba]

/-- Along any curve `γ : ℝ → E` into a normed space that is `K`-Lipschitz on `[a, b]`, the norm
`‖deriv γ t‖` is bounded by `K` at Lebesgue-almost every `t ∈ (a, b)`. -/
theorem ae_norm_deriv_le_of_lipschitzOnWith {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {γ : ℝ → E} {a b : ℝ} {K : ℝ≥0} (hγ : LipschitzOnWith K γ (Icc a b)) :
    ∀ᵐ t ∂volume.restrict (Ioo a b), ‖deriv γ t‖ ≤ K := by
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  exact norm_deriv_le_of_lipschitzOn (Icc_mem_nhds ht.1 ht.2) hγ

/-- In any real Hilbert space `H`, if `a ≤ b` and `γ : ℝ → H` is `K`-Lipschitz on `[a, b]`, then
`deriv γ` is Bochner interval-integrable on `a..b`. -/
theorem intervalIntegrable_deriv_of_lipschitzOnWith {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {γ : ℝ → H} {a b : ℝ} {K : ℝ≥0} (hab : a ≤ b) (hγ : LipschitzOnWith K γ (Icc a b)) :
    IntervalIntegrable (deriv γ) volume a b := by
  rcases hab.eq_or_lt with rfl | hab_lt
  · simp
  · obtain ⟨v, hv_int, -, -, hae⟩ :=
      exists_intervalIntegrable_velocity_of_lipschitzOnWith hab_lt hγ
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab] at hv_int ⊢
    refine hv_int.congr_fun_ae ?_
    rw [Filter.EventuallyEq, ae_Ioc_iff_ae_Ioo]
    filter_upwards [hae] with t ht
    exact ht.deriv.symm

/-- **Bochner fundamental theorem of calculus for Lipschitz curves in a real Hilbert space.** If
`a ≤ b` and `γ : ℝ → H` is `K`-Lipschitz on `[a, b]`, then `∫ t in a..b, deriv γ t = γ b - γ a`.
-/
theorem integral_deriv_eq_sub_of_lipschitzOnWith {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {γ : ℝ → H} {a b : ℝ} {K : ℝ≥0} (hab : a ≤ b) (hγ : LipschitzOnWith K γ (Icc a b)) :
    ∫ t in a..b, deriv γ t = γ b - γ a := by
  rcases hab.eq_or_lt with rfl | hab_lt
  · simp
  · obtain ⟨v, -, -, hrep, hae⟩ :=
      exists_intervalIntegrable_velocity_of_lipschitzOnWith hab_lt hγ
    have hcongr : ∫ t in a..b, deriv γ t = ∫ t in a..b, v t := by
      refine intervalIntegral.integral_congr_ae_restrict ?_
      rw [uIoc_of_le hab, Filter.EventuallyEq, ae_Ioc_iff_ae_Ioo]
      filter_upwards [hae] with t ht
      exact ht.deriv
    rw [hcongr, hrep b (right_mem_Icc.mpr hab), add_sub_cancel_left]

/-- Endpoint displacement bound via the `L¹` norm of `deriv γ` for a Lipschitz curve in a real
Hilbert space (`a ≤ b`). -/
theorem norm_sub_le_integral_norm_deriv_of_lipschitzOnWith {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {γ : ℝ → H} {a b : ℝ} {K : ℝ≥0} (hab : a ≤ b) (hγ : LipschitzOnWith K γ (Icc a b)) :
    ‖γ b - γ a‖ ≤ ∫ t in a..b, ‖deriv γ t‖ := by
  rw [← integral_deriv_eq_sub_of_lipschitzOnWith hab hγ]
  exact intervalIntegral.norm_integral_le_integral_norm hab

/-- Every trajectory `γ : ℝ → H` in a real Hilbert space that is Lipschitz on every compact
subinterval `[a, b] ⊆ [t₀, ∞)` (`t₀ ≤ a ≤ b`) is strongly differentiable almost everywhere on
`(t₀, ∞)`. -/
theorem ae_hasDerivAt_of_locally_lipschitzOn_Ioi {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {γ : ℝ → H} {t₀ : ℝ}
    (hγ : ∀ a b, t₀ ≤ a → a ≤ b → ∃ K : ℝ≥0, LipschitzOnWith K γ (Icc a b)) :
    ∀ᵐ t ∂volume.restrict (Ioi t₀), HasDerivAt γ (deriv γ t) t := by
  have hcov : Ioi t₀ = ⋃ n : ℕ, Ioo t₀ (t₀ + (n : ℝ) + 1) := by
    ext t; simp only [mem_Ioi, mem_iUnion, mem_Ioo]
    exact ⟨fun ht ↦ let ⟨n, hn⟩ := exists_nat_gt (t - t₀); ⟨n, ht, by linarith⟩,
      fun ⟨_, ht, _⟩ ↦ ht⟩
  rw [hcov, ae_restrict_iUnion_iff]; intro n
  obtain ⟨K, hK⟩ := hγ t₀ (t₀ + (n : ℝ) + 1) le_rfl (by linarith [Nat.cast_nonneg (α := ℝ) n])
  exact lipschitzOnWith_ae_hasDerivAt_Ioo hK

/-- Half-closed `[t₀, ∞)` variant of
`InnerProductSpace.ae_hasDerivAt_of_locally_lipschitzOn_Ioi`. -/
theorem ae_hasDerivAt_of_locally_lipschitzOn_Ici {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {γ : ℝ → H} {t₀ : ℝ}
    (hγ : ∀ a b, t₀ ≤ a → a ≤ b → ∃ K : ℝ≥0, LipschitzOnWith K γ (Icc a b)) :
    ∀ᵐ t ∂volume.restrict (Ici t₀), HasDerivAt γ (deriv γ t) t := by
  rw [Measure.restrict_congr_set Ioi_ae_eq_Ici.symm]
  exact ae_hasDerivAt_of_locally_lipschitzOn_Ioi hγ

/-- In any real Banach space `E`, if `a ≤ b`, `γ : ℝ → E` is absolutely continuous on `[a, b]`,
and
`γ` has strong derivative `v t` with `‖v t‖ ≤ K` at a.e. `t ∈ (a, b)`, then `γ` is `K`-Lipschitz
on `[a, b]`. -/
theorem lipschitzOnWith_of_ae_hasDerivAt_norm_le {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {γ v : ℝ → E} {a b : ℝ} {K : ℝ≥0} (hab : a ≤ b)
    (hγ_ac : AbsolutelyContinuousOnInterval γ a b)
    (hderiv : ∀ᵐ t ∂volume.restrict (Ioo a b), HasDerivAt γ (v t) t)
    (hbound : ∀ᵐ t ∂volume.restrict (Ioo a b), ‖v t‖ ≤ K) :
    LipschitzOnWith K γ (Icc a b) := by
  rcases hab.eq_or_lt with rfl | hab_lt
  · exact LipschitzOnWith.of_dist_le_mul (by simp)
  have hv_meas : AEStronglyMeasurable v (volume.restrict (Ioc a b)) := by
    refine (aestronglyMeasurable_deriv γ (volume.restrict (Ioc a b))).congr ?_
    rw [Filter.EventuallyEq, ae_Ioc_iff_ae_Ioo]
    filter_upwards [hderiv] with t ht using ht.deriv
  have hv_int : IntervalIntegrable v volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
    exact (MemLp.of_bound hv_meas K (ae_Ioc_iff_ae_Ioo.mpr hbound)).integrable one_le_two
  let P : ℝ → E := fun t ↦ ∫ s in a..t, v s
  have hord_P : ∀ s t, s ∈ Icc a b → t ∈ Icc a b → s ≤ t → dist (P s) (P t) ≤ K * dist s t := by
    intro s t hs ht hst
    have hsub_s : uIcc a s ⊆ uIcc a b := by
      rw [uIcc_of_le hs.1, uIcc_of_le hab]; exact Icc_subset_Icc_right hs.2
    have hsub_st : uIcc s t ⊆ uIcc a b := by
      rw [uIcc_of_le hst, uIcc_of_le hab]; exact Icc_subset_Icc hs.1 ht.2
    have hdiff : P t - P s = ∫ r in s..t, v r := by
      have hadj := intervalIntegral.integral_add_adjacent_intervals (hv_int.mono_set hsub_s)
        (hv_int.mono_set hsub_st)
      dsimp only [P]; rw [← hadj]; abel
    have hle_ae : (fun r ↦ ‖v r‖) ≤ᵐ[volume.restrict (Icc s t)] fun _ ↦ (K : ℝ) := by
      rw [Filter.EventuallyLE, Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
      exact ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo hs.1 ht.2) hbound
    calc dist (P s) (P t) = ‖∫ r in s..t, v r‖ := by rw [dist_comm, dist_eq_norm, hdiff]
      _ ≤ ∫ r in s..t, ‖v r‖ := intervalIntegral.norm_integral_le_integral_norm hst
      _ ≤ ∫ _ in s..t, (K : ℝ) := intervalIntegral.integral_mono_ae_restrict hst
          (hv_int.mono_set hsub_st).norm intervalIntegrable_const hle_ae
      _ = K * dist s t := by
        rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm, Real.dist_eq, abs_sub_comm,
          abs_of_nonneg (sub_nonneg.mpr hst)]
  have hP_lip : LipschitzOnWith K P (Icc a b) := by
    refine LipschitzOnWith.of_dist_le_mul fun s hs t ht ↦ ?_
    rcases le_total s t with hst | hts
    · exact hord_P s t hs ht hst
    · rw [dist_comm (P s), dist_comm s]; exact hord_P t s ht hs hts
  have hP_ac : AbsolutelyContinuousOnInterval P a b := by
    refine LipschitzOnWith.absolutelyContinuousOnInterval (K := K) ?_
    rwa [uIcc_of_le hab]
  have hψ_ac : AbsolutelyContinuousOnInterval (fun t ↦ γ t - P t) a b := hγ_ac.fun_sub hP_ac
  have hnull_ab : volume ({a, b} : Set ℝ) = 0 := by
    rw [Set.insert_eq]; exact measure_union_null (by simp) (by simp)
  have hψ_zero : ∀ᵐ t ∂volume, t ∈ uIcc a b → HasDerivAt (fun s ↦ γ s - P s) 0 t := by
    have hd_ae : ∀ᵐ t ∂volume, t ∈ Ioo a b → HasDerivAt γ (v t) t :=
      (ae_restrict_iff' measurableSet_Ioo).mp hderiv
    filter_upwards [hd_ae, hv_int.ae_hasDerivAt_integral, compl_mem_ae_iff.mpr hnull_ab]
      with t hdt hint hne ht_cc
    have ht_icc : t ∈ Icc a b := by rwa [uIcc_of_le hab] at ht_cc
    have ht_oo : t ∈ Ioo a b :=
      ⟨lt_of_le_of_ne ht_icc.1 fun h ↦ hne (by simp [h]),
       lt_of_le_of_ne ht_icc.2 fun h ↦ hne (by simp [h])⟩
    have hd_sub := (hdt ht_oo).fun_sub (hint ht_cc a left_mem_uIcc)
    rwa [sub_self] at hd_sub
  obtain ⟨C, hC⟩ := hψ_ac.const_of_ae_hasDerivAt_zero hψ_zero
  have hrep (t : ℝ) (ht : t ∈ Icc a b) : γ t = γ a + P t := by
    have ht_u : t ∈ uIcc a b := by rwa [uIcc_of_le hab]
    have hta := hC t ht_u
    have haa := hC a left_mem_uIcc
    simp only [P, intervalIntegral.integral_same, sub_zero] at haa
    rw [← haa] at hta
    exact eq_add_of_sub_eq hta
  refine LipschitzOnWith.of_dist_le_mul fun s hs t ht ↦ ?_
  rw [hrep s hs, hrep t ht, dist_add_left]
  exact hP_lip.dist_le_mul s hs t ht

/-- On a real Hilbert space `H` and `[a, b]` (`a ≤ b`), `γ` is `K`-Lipschitz on `[a, b]` if and
only if `γ` is absolutely continuous on `[a, b]`, a.e. differentiable on `(a, b)`, and satisfies
`‖deriv γ t‖ ≤ K` a.e. on `(a, b)`. -/
theorem lipschitzOnWith_Icc_iff_ae_hasDerivAt_norm_le {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {γ : ℝ → H} {a b : ℝ} {K : ℝ≥0} (hab : a ≤ b) :
    LipschitzOnWith K γ (Icc a b) ↔
      AbsolutelyContinuousOnInterval γ a b ∧
        (∀ᵐ t ∂volume.restrict (Ioo a b), HasDerivAt γ (deriv γ t) t) ∧
        (∀ᵐ t ∂volume.restrict (Ioo a b), ‖deriv γ t‖ ≤ K) := by
  refine ⟨fun hγ ↦ ⟨?_, lipschitzOnWith_ae_hasDerivAt_Ioo hγ,
    ae_norm_deriv_le_of_lipschitzOnWith hγ⟩,
    fun ⟨hac, hd, hbd⟩ ↦ lipschitzOnWith_of_ae_hasDerivAt_norm_le hab hac hd hbd⟩
  refine LipschitzOnWith.absolutelyContinuousOnInterval (K := K) ?_
  rwa [uIcc_of_le hab]

end KomuraFTC

/-! ### 2. Inner-Product and Quadratic-Energy Calculus Along Lipschitz Curves -/

section InnerCalculus

/-- Along two curves `γ₁, γ₂ : ℝ → H` into a real inner product space that are Lipschitz on
`[a, b]` (`a ≤ b`), the inner product `t ↦ ⟪γ₁ t, γ₂ t⟫_ℝ` is absolutely continuous on `[a, b]`.
-/
theorem absolutelyContinuousOnInterval_inner_of_lipschitzOnWith {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {γ₁ γ₂ : ℝ → H} {a b : ℝ} {K₁ K₂ : ℝ≥0} (hab : a ≤ b)
    (hγ₁ : LipschitzOnWith K₁ γ₁ (Icc a b)) (hγ₂ : LipschitzOnWith K₂ γ₂ (Icc a b)) :
    AbsolutelyContinuousOnInterval (fun t ↦ ⟪γ₁ t, γ₂ t⟫_ℝ) a b := by
  let L : ℝ≥0 := Real.toNNReal (b - a)
  let M₁ : ℝ≥0 := ‖γ₁ a‖₊ + K₁ * L
  let M₂ : ℝ≥0 := ‖γ₂ a‖₊ + K₂ * L
  have hbd {γ : ℝ → H} {K : ℝ≥0} (hγ : LipschitzOnWith K γ (Icc a b)) (t : ℝ)
      (ht : t ∈ Icc a b) : ‖γ t‖ ≤ (‖γ a‖₊ + K * L : ℝ≥0) := by
    have hd : dist t a ≤ L := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1),
        Real.coe_toNNReal (b - a) (sub_nonneg.mpr hab)]
      exact sub_le_sub_right ht.2 a
    calc ‖γ t‖ ≤ ‖γ a‖ + dist (γ t) (γ a) := by
          rw [dist_eq_norm]; exact norm_le_insert' (γ t) (γ a)
      _ ≤ ‖γ a‖ + K * dist t a := add_le_add_right (hγ.dist_le_mul t ht a ⟨le_rfl, hab⟩) _
      _ ≤ ↑(‖γ a‖₊ + K * L) := by
        simp only [NNReal.coe_add, NNReal.coe_mul, coe_nnNorm]
        exact add_le_add_right (mul_le_mul_of_nonneg_left hd K.coe_nonneg) _
  have hlip : LipschitzOnWith (K₁ * M₂ + M₁ * K₂) (fun t ↦ ⟪γ₁ t, γ₂ t⟫_ℝ) (Icc a b) := by
    refine LipschitzOnWith.of_dist_le_mul fun s hs t ht ↦ ?_
    have hsplit : ⟪γ₁ s, γ₂ s⟫_ℝ - ⟪γ₁ t, γ₂ t⟫_ℝ =
        ⟪γ₁ s - γ₁ t, γ₂ s⟫_ℝ + ⟪γ₁ t, γ₂ s - γ₂ t⟫_ℝ := by
      rw [inner_sub_left, inner_sub_right]; ring
    have hd₁ : ‖γ₁ s - γ₁ t‖ ≤ K₁ * dist s t := by
      rw [← dist_eq_norm]; exact hγ₁.dist_le_mul s hs t ht
    have hd₂ : ‖γ₂ s - γ₂ t‖ ≤ K₂ * dist s t := by
      rw [← dist_eq_norm]; exact hγ₂.dist_le_mul s hs t ht
    calc dist ⟪γ₁ s, γ₂ s⟫_ℝ ⟪γ₁ t, γ₂ t⟫_ℝ
        = ‖⟪γ₁ s - γ₁ t, γ₂ s⟫_ℝ + ⟪γ₁ t, γ₂ s - γ₂ t⟫_ℝ‖ := by rw [dist_eq_norm, hsplit]
      _ ≤ ‖⟪γ₁ s - γ₁ t, γ₂ s⟫_ℝ‖ + ‖⟪γ₁ t, γ₂ s - γ₂ t⟫_ℝ‖ := norm_add_le _ _
      _ ≤ ‖γ₁ s - γ₁ t‖ * ‖γ₂ s‖ + ‖γ₁ t‖ * ‖γ₂ s - γ₂ t‖ :=
        add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _)
      _ ≤ (K₁ * dist s t) * M₂ + M₁ * (K₂ * dist s t) :=
        add_le_add
          (mul_le_mul hd₁ (hbd hγ₂ s hs) (norm_nonneg _) (by positivity))
          (mul_le_mul (hbd hγ₁ t ht) hd₂ (norm_nonneg _) M₁.coe_nonneg)
      _ = ↑(K₁ * M₂ + M₁ * K₂) * dist s t := by
        simp only [NNReal.coe_add, NNReal.coe_mul]; ring
  refine LipschitzOnWith.absolutelyContinuousOnInterval (K := K₁ * M₂ + M₁ * K₂) ?_
  rwa [uIcc_of_le hab]

/-- **Almost-everywhere Leibniz rule for inner products along Lipschitz curves** in a real Hilbert
space. -/
theorem ae_hasDerivAt_inner_of_lipschitzOnWith {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {γ₁ γ₂ : ℝ → H} {a b : ℝ} {K₁ K₂ : ℝ≥0}
    (hγ₁ : LipschitzOnWith K₁ γ₁ (Icc a b)) (hγ₂ : LipschitzOnWith K₂ γ₂ (Icc a b)) :
    ∀ᵐ t ∂volume.restrict (Ioo a b),
      HasDerivAt (fun s ↦ ⟪γ₁ s, γ₂ s⟫_ℝ) (⟪deriv γ₁ t, γ₂ t⟫_ℝ + ⟪γ₁ t, deriv γ₂ t⟫_ℝ) t := by
  filter_upwards [lipschitzOnWith_ae_hasDerivAt_Ioo hγ₁, lipschitzOnWith_ae_hasDerivAt_Ioo hγ₂]
    with t hd₁ hd₂
  simpa only [add_comm] using hd₁.inner ℝ hd₂

/-- Integration-by-parts / fundamental-theorem identity for inner products along Lipschitz curves
in a real Hilbert space (`a ≤ b`). -/
theorem integral_inner_deriv_eq_sub_of_lipschitzOnWith {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {γ₁ γ₂ : ℝ → H} {a b : ℝ} {K₁ K₂ : ℝ≥0} (hab : a ≤ b)
    (hγ₁ : LipschitzOnWith K₁ γ₁ (Icc a b)) (hγ₂ : LipschitzOnWith K₂ γ₂ (Icc a b)) :
    ∫ t in a..b, (⟪deriv γ₁ t, γ₂ t⟫_ℝ + ⟪γ₁ t, deriv γ₂ t⟫_ℝ) =
      ⟪γ₁ b, γ₂ b⟫_ℝ - ⟪γ₁ a, γ₂ a⟫_ℝ := by
  have hac := absolutelyContinuousOnInterval_inner_of_lipschitzOnWith hab hγ₁ hγ₂
  rw [← hac.integral_deriv_eq_sub]
  refine intervalIntegral.integral_congr_ae_restrict ?_
  rw [uIoc_of_le hab, Filter.EventuallyEq, ae_Ioc_iff_ae_Ioo]
  filter_upwards [ae_hasDerivAt_inner_of_lipschitzOnWith hγ₁ hγ₂] with t hd
  exact hd.deriv.symm

/-- Along any curve `γ : ℝ → H` Lipschitz on `[a, b]` (`a ≤ b`), the quadratic energy
`t ↦ ‖γ t‖ ^ 2 / 2` is absolutely continuous on `[a, b]`. -/
theorem absolutelyContinuousOnInterval_half_norm_sq_of_lipschitzOnWith {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {γ : ℝ → H} {a b : ℝ} {K : ℝ≥0} (hab : a ≤ b) (hγ : LipschitzOnWith K γ (Icc a b)) :
    AbsolutelyContinuousOnInterval (fun t ↦ ‖γ t‖ ^ 2 / 2) a b := by
  have heq : (fun t ↦ ‖γ t‖ ^ 2 / 2) = fun t ↦ (2⁻¹ : ℝ) * ⟪γ t, γ t⟫_ℝ := by
    ext t; rw [real_inner_self_eq_norm_sq]; ring
  rw [heq]
  exact (absolutelyContinuousOnInterval_inner_of_lipschitzOnWith hab hγ hγ).const_mul _

/-- Along any curve `γ : ℝ → H` in a real Hilbert space Lipschitz on `[a, b]`, the quadratic
energy
`t ↦ ‖γ t‖ ^ 2 / 2` has derivative `⟪γ t, deriv γ t⟫_ℝ` at a.e. `t ∈ (a, b)`. -/
theorem ae_hasDerivAt_half_norm_sq_of_lipschitzOnWith {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {γ : ℝ → H} {a b : ℝ} {K : ℝ≥0} (hγ : LipschitzOnWith K γ (Icc a b)) :
    ∀ᵐ t ∂volume.restrict (Ioo a b),
      HasDerivAt (fun s ↦ ‖γ s‖ ^ 2 / 2) ⟪γ t, deriv γ t⟫_ℝ t := by
  filter_upwards [ae_hasDerivAt_inner_of_lipschitzOnWith hγ hγ] with t hd
  have heq : (fun s ↦ ‖γ s‖ ^ 2 / 2) = fun s ↦ ⟪γ s, γ s⟫_ℝ / 2 := by
    ext s; rw [real_inner_self_eq_norm_sq]
  rw [heq]
  convert hd.div_const 2 using 1
  rw [real_inner_comm (deriv γ t) (γ t)]; ring

/-- Fundamental-theorem identity `∫ t in a..b, ⟪γ t, deriv γ t⟫_ℝ = ‖γ b‖ ^ 2 / 2 - ‖γ a‖ ^ 2 / 2`
for any curve `γ : ℝ → H` in a real Hilbert space Lipschitz on `[a, b]` (`a ≤ b`). -/
theorem integral_inner_deriv_self_eq_half_norm_sq_sub_of_lipschitzOnWith {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {γ : ℝ → H} {a b : ℝ} {K : ℝ≥0} (hab : a ≤ b) (hγ : LipschitzOnWith K γ (Icc a b)) :
    ∫ t in a..b, ⟪γ t, deriv γ t⟫_ℝ = ‖γ b‖ ^ 2 / 2 - ‖γ a‖ ^ 2 / 2 := by
  have hac := absolutelyContinuousOnInterval_half_norm_sq_of_lipschitzOnWith hab hγ
  rw [← hac.integral_deriv_eq_sub]
  refine intervalIntegral.integral_congr_ae_restrict ?_
  rw [uIoc_of_le hab, Filter.EventuallyEq, ae_Ioc_iff_ae_Ioo]
  filter_upwards [ae_hasDerivAt_half_norm_sq_of_lipschitzOnWith hγ] with t hd
  exact hd.deriv.symm

end InnerCalculus

/-! ### 3. Continuous-Time Opial's Lemma and Hilbert Weak-Cluster Convergence -/

section ContinuousTimeOpial

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- In a real Hilbert space `H`, if a sequence `x : ℕ → H` is norm-bounded (`∃ C, ∀ n, ‖x n‖ ≤ C`)
and every weakly convergent subsequence of `x` has weak limit `xStar`, then `x` converges weakly
to
`xStar`. -/
theorem tendsto_toWeakSpace_of_bounded_of_forall_subseq {x : ℕ → H} {xStar : H}
    (hbdd : ∃ C : ℝ, ∀ n, ‖x n‖ ≤ C)
    (hsub : ∀ (φ : ℕ → ℕ) (y : H), StrictMono φ →
      Tendsto (fun k ↦ toWeakSpace ℝ H (x (φ k))) atTop (𝓝 (toWeakSpace ℝ H y)) → y = xStar) :
    Tendsto (fun n ↦ toWeakSpace ℝ H (x n)) atTop (𝓝 (toWeakSpace ℝ H xStar)) := by
  obtain ⟨C, hC⟩ := hbdd
  refine tendsto_of_subseq_tendsto fun ν hν ↦ ?_
  obtain ⟨σ, -, hνσ⟩ := strictMono_subseq_of_tendsto_atTop hν
  obtain ⟨y, -, τ, hτ, hlim⟩ := exists_subseq_tendsto_toWeakSpace_of_bounded
    (u := fun k ↦ x (ν (σ k))) (fun k ↦ hC (ν (σ k)))
  exact ⟨fun k ↦ σ (τ k), hsub (fun k ↦ ν (σ (τ k))) y (hνσ.comp hτ) hlim ▸ hlim⟩

/-- Continuous-parameter weak convergence criterion as `t → +∞`: in any real Hilbert space `H`
(where `WeakSpace ℝ H` need not be first-countable), if `x : ℝ → H` is norm-bounded on `[t₀, ∞)`
and every weakly convergent sequence `x (t_n)` along `t_n ≥ t₀` with `t_n → +∞` has weak limit
`xStar`, then `x t ⇀ xStar` weakly as `t → +∞`. -/
theorem tendsto_toWeakSpace_atTop_of_bounded_of_forall_subseq {x : ℝ → H} {t₀ : ℝ} {xStar : H}
    (hbdd : ∃ C : ℝ, ∀ t ≥ t₀, ‖x t‖ ≤ C)
    (hsub : ∀ (t_n : ℕ → ℝ) (y : H), (∀ n, t₀ ≤ t_n n) → Tendsto t_n atTop atTop →
      Tendsto (fun n ↦ toWeakSpace ℝ H (x (t_n n))) atTop (𝓝 (toWeakSpace ℝ H y)) → y = xStar) :
    Tendsto (fun t ↦ toWeakSpace ℝ H (x t)) atTop (𝓝 (toWeakSpace ℝ H xStar)) := by
  obtain ⟨C, hC⟩ := hbdd
  rw [tendsto_toWeakSpace_iff_forall_eval_tendsto]; intro ℓ
  refine tendsto_of_subseq_tendsto fun t_n ht_n ↦ ?_
  obtain ⟨N, hN⟩ := eventually_atTop.mp (ht_n.eventually (eventually_ge_atTop t₀))
  obtain ⟨y, -, φ, hφ, hlim⟩ := exists_subseq_tendsto_toWeakSpace_of_bounded
    (u := fun k ↦ x (t_n (k + N))) (fun k ↦ hC (t_n (k + N)) (hN (k + N) (Nat.le_add_left N k)))
  let ψ : ℕ → ℕ := fun k ↦ φ k + N
  have hψ_mono : StrictMono ψ := fun i j hij ↦ Nat.add_lt_add_right (hφ hij) N
  have hy : y = xStar := hsub (fun k ↦ t_n (ψ k)) y
    (fun k ↦ hN (ψ k) (Nat.le_add_left N (φ k))) (ht_n.comp hψ_mono.tendsto_atTop) hlim
  exact ⟨ψ, (tendsto_toWeakSpace_iff_forall_eval_tendsto.mp (hy ▸ hlim)) ℓ⟩

/-- **Continuous-time Opial's lemma** (`[t₀, ∞)`-guarded cluster form): in any real Hilbert space
`H`, if `S` is nonempty, `‖x t - z‖` converges as `t → +∞` for every `z ∈ S`, and every weak
cluster point of `x` along sequences `t_n ≥ t₀` with `t_n → +∞` belongs to `S`, then `x t`
converges weakly as `t → +∞` to a unique point `xStar ∈ S`. -/
theorem existsUnique_mem_and_tendsto_toWeakSpace_atTop_of_tendsto_norm_sub_ge
    {S : Set H} (hS : S.Nonempty) {x : ℝ → H} (t₀ : ℝ)
    (hlim : ∀ z ∈ S, ∃ l : ℝ, Tendsto (fun t ↦ ‖x t - z‖) atTop (𝓝 l))
    (hsub : ∀ (t_n : ℕ → ℝ) (y : H), (∀ n, t₀ ≤ t_n n) → Tendsto t_n atTop atTop →
      Tendsto (fun n ↦ toWeakSpace ℝ H (x (t_n n))) atTop (𝓝 (toWeakSpace ℝ H y)) → y ∈ S) :
    ∃! xStar : H, xStar ∈ S ∧
      Tendsto (fun t ↦ toWeakSpace ℝ H (x t)) atTop (𝓝 (toWeakSpace ℝ H xStar)) := by
  obtain ⟨z₀, hz₀⟩ := hS
  obtain ⟨l₀, hl₀⟩ := hlim z₀ hz₀
  obtain ⟨T₀, hT₀⟩ := Metric.tendsto_atTop.mp hl₀ 1 zero_lt_one
  let T₁ : ℝ := max t₀ T₀
  let C : ℝ := l₀ + 1 + ‖z₀‖
  have hbdd : ∀ t ≥ T₁, ‖x t‖ ≤ C := fun t ht ↦ by
    have hdist := hT₀ t ((le_max_right t₀ T₀).trans ht)
    rw [Real.dist_eq, abs_lt] at hdist
    calc ‖x t‖ = ‖(x t - z₀) + z₀‖ := by abel_nf
      _ ≤ ‖x t - z₀‖ + ‖z₀‖ := norm_add_le _ _
      _ ≤ (l₀ + 1) + ‖z₀‖ := add_le_add_left (by linarith) _
  let τ : ℕ → ℝ := fun k ↦ max T₁ (k : ℝ)
  obtain ⟨xStar, -, φ₀, hφ₀, hlim₀⟩ :=
    exists_subseq_tendsto_toWeakSpace_of_bounded (u := fun k ↦ x (τ k))
      (fun k ↦ hbdd (τ k) (le_max_left T₁ (k : ℝ)))
  let s₀ : ℕ → ℝ := fun k ↦ τ (φ₀ k)
  have hs₀_ge (k : ℕ) : t₀ ≤ s₀ k :=
    (le_max_left t₀ T₀).trans (le_max_left T₁ (φ₀ k : ℝ))
  have hs₀_lim : Tendsto s₀ atTop atTop :=
    (tendsto_atTop_mono (fun k : ℕ ↦ le_max_right T₁ (k : ℝ))
      tendsto_natCast_atTop_atTop).comp hφ₀.tendsto_atTop
  have hxStar_mem : xStar ∈ S := hsub s₀ xStar hs₀_ge hs₀_lim hlim₀
  have hfull : Tendsto (fun t ↦ toWeakSpace ℝ H (x t)) atTop (𝓝 (toWeakSpace ℝ H xStar)) := by
    refine tendsto_toWeakSpace_atTop_of_bounded_of_forall_subseq ⟨C, hbdd⟩
      fun t_n y ht_n_ge ht_n_lim hy_lim ↦ ?_
    have hy_mem : y ∈ S :=
      hsub t_n y (fun n ↦ (le_max_left t₀ T₀).trans (ht_n_ge n)) ht_n_lim hy_lim
    let r : ℕ → ℝ := fun k ↦ if Even k then s₀ (k / 2) else t_n (k / 2)
    have hr_lim : Tendsto r atTop atTop := by
      rw [tendsto_atTop_atTop]; intro B
      obtain ⟨N₁, hN₁⟩ := tendsto_atTop_atTop.mp hs₀_lim B
      obtain ⟨N₂, hN₂⟩ := tendsto_atTop_atTop.mp ht_n_lim B
      refine ⟨2 * max N₁ N₂, fun k hk ↦ ?_⟩
      have hdiv : max N₁ N₂ ≤ k / 2 := by omega
      dsimp only [r]; split_ifs
      · exact hN₁ (k / 2) ((le_max_left N₁ N₂).trans hdiv)
      · exact hN₂ (k / 2) ((le_max_right N₁ N₂).trans hdiv)
    let u : ℕ → H := fun k ↦ x (r k)
    have hu_lim : ∀ z ∈ S, ∃ l : ℝ, Tendsto (fun k ↦ ‖u k - z‖) atTop (𝓝 l) := fun z hz ↦
      let ⟨l, hl⟩ := hlim z hz; ⟨l, hl.comp hr_lim⟩
    have hxStar_cl : xStar ∈ Optimization.weakSeqClusterSet u := by
      refine ⟨fun k ↦ 2 * k, fun i j hij ↦ by dsimp; omega, hlim₀.congr fun k ↦ ?_⟩
      have hev : Even (2 * k) := ⟨k, by ring⟩
      simp [u, r, s₀, hev]
    have hy_cl : y ∈ Optimization.weakSeqClusterSet u := by
      refine ⟨fun k ↦ 2 * k + 1, fun i j hij ↦ by dsimp; omega, hy_lim.congr fun k ↦ ?_⟩
      have hodd : ¬ Even (2 * k + 1) := by simp
      have hdiv : (2 * k + 1) / 2 = k := by omega
      simp [u, r, hodd, hdiv]
    exact Optimization.eq_of_mem_weakSeqClusterSet_of_forall_tendsto_norm_sub
      hu_lim hy_mem hxStar_mem hy_cl hxStar_cl
  refine ⟨xStar, ⟨hxStar_mem, hfull⟩, ?_⟩
  rintro y ⟨-, hy⟩
  exact (toWeakSpace ℝ H).injective (tendsto_nhds_unique hy hfull)

/-- **Continuous-time Opial's lemma**: in any real Hilbert space `H`, if `S` is nonempty,
`‖x t - z‖` converges to a finite limit as `t → +∞` for every `z ∈ S`, and every sequential weak
cluster point of `x` as `t_n → +∞` lies in `S`, then `x t` converges weakly as `t → +∞` to a
unique point `xStar ∈ S`. -/
theorem existsUnique_mem_and_tendsto_toWeakSpace_atTop_of_forall_tendsto_norm_sub
    {S : Set H} (hS : S.Nonempty) {x : ℝ → H}
    (hlim : ∀ z ∈ S, ∃ l : ℝ, Tendsto (fun t ↦ ‖x t - z‖) atTop (𝓝 l))
    (hsub : ∀ (t_n : ℕ → ℝ) (y : H), Tendsto t_n atTop atTop →
      Tendsto (fun n ↦ toWeakSpace ℝ H (x (t_n n))) atTop (𝓝 (toWeakSpace ℝ H y)) → y ∈ S) :
    ∃! xStar : H, xStar ∈ S ∧
      Tendsto (fun t ↦ toWeakSpace ℝ H (x t)) atTop (𝓝 (toWeakSpace ℝ H xStar)) :=
  existsUnique_mem_and_tendsto_toWeakSpace_atTop_of_tendsto_norm_sub_ge hS 0 hlim
    fun t_n y _ ht hy ↦ hsub t_n y ht hy

/-- Existential form of continuous-time Opial's lemma (`∃ xStar ∈ S, x t ⇀ xStar` as `t → +∞`). -/
theorem exists_mem_and_tendsto_toWeakSpace_atTop_of_forall_tendsto_norm_sub
    {S : Set H} (hS : S.Nonempty) {x : ℝ → H}
    (hlim : ∀ z ∈ S, ∃ l : ℝ, Tendsto (fun t ↦ ‖x t - z‖) atTop (𝓝 l))
    (hsub : ∀ (t_n : ℕ → ℝ) (y : H), Tendsto t_n atTop atTop →
      Tendsto (fun n ↦ toWeakSpace ℝ H (x (t_n n))) atTop (𝓝 (toWeakSpace ℝ H y)) → y ∈ S) :
    ∃ xStar ∈ S, Tendsto (fun t ↦ toWeakSpace ℝ H (x t)) atTop (𝓝 (toWeakSpace ℝ H xStar)) := by
  obtain ⟨xStar, hx, -⟩ :=
    existsUnique_mem_and_tendsto_toWeakSpace_atTop_of_forall_tendsto_norm_sub hS hlim hsub
  exact ⟨xStar, hx⟩

end ContinuousTimeOpial

/-! ### 4. Infinite-Dimensional `ℓ²(ℕ; ℝ)` Witnesses and Sharpness Counterexamples -/

section Witnesses

/-- **Positive infinite-dimensional witness in `ℓ²(ℕ; ℝ)` (Lipschitz Bochner FTC with interior
corner).** There exist an infinite-support vector `w₀ : lp (fun _ : ℕ ↦ ℝ) 2` (`∀ n, w₀ n ≠ 0`)
and a curve `γ : ℝ → lp (fun _ : ℕ ↦ ℝ) 2` (`γ t = exp (-max t 0) • w₀`) that is Lipschitz on
`[-1, 1]`, fails `DifferentiableAt` at `0 ∈ (-1, 1)`, and satisfies
`∫ t in (-1 : ℝ)..1, deriv γ t = γ 1 - γ (-1)`. -/
theorem exists_lipschitz_curve_lp_two_integral_deriv_witness :
    ∃ (w₀ : lp (fun _ : ℕ ↦ ℝ) 2) (γ : ℝ → lp (fun _ : ℕ ↦ ℝ) 2) (K : ℝ≥0),
      (∀ n : ℕ, w₀ n ≠ 0) ∧
      LipschitzOnWith K γ (Icc (-1 : ℝ) 1) ∧
      ¬ DifferentiableAt ℝ γ 0 ∧
      ∫ t in (-1 : ℝ)..1, deriv γ t = γ 1 - γ (-1) := by
  have hw₀_mem : Memℓp (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) 2 := by
    apply memℓp_gen
    have hpow2 : (2 : ℝ≥0∞).toReal = 2 := by simp
    rw [hpow2]
    refine (summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 4 : ℝ) < 1)).congr
      fun n ↦ ?_
    have hnn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ n := by positivity
    rw [Real.norm_of_nonneg hnn, Real.rpow_two, ← pow_mul, mul_comm n 2, pow_mul]
    norm_num
  let w₀ : lp (fun _ : ℕ ↦ ℝ) 2 := ⟨fun n ↦ (1 / 2 : ℝ) ^ n, hw₀_mem⟩
  let φ : ℝ → ℝ := fun t ↦ Real.exp (-max t 0)
  let γ : ℝ → lp (fun _ : ℕ ↦ ℝ) 2 := fun t ↦ φ t • w₀
  have hd_exp (u : ℝ) : HasDerivAt (fun x : ℝ ↦ Real.exp (-x)) (-Real.exp (-u)) u := by
    simpa using (hasDerivAt_id u).fun_neg.exp
  have hφ_lip : LipschitzWith 1 φ := by
    refine LipschitzWith.of_dist_le_mul fun s t ↦ ?_
    have hexp : dist (Real.exp (-max s 0)) (Real.exp (-max t 0)) ≤
        1 * dist (max s 0) (max t 0) := by
      simpa only [dist_eq_norm] using
        (convex_Ici (0 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
          (fun u _ ↦ (hd_exp u).hasDerivWithinAt)
          (fun u hu ↦ by
            rw [norm_neg, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
            linarith [mem_Ici.mp hu])
          (le_max_right t 0) (le_max_right s 0)
    have hmax : dist (max s 0) (max t 0) ≤ dist s t := by
      rcases le_total s 0 <;> rcases le_total t 0 <;> grind [Real.dist_eq]
    simpa [φ] using hexp.trans (by simpa using hmax)
  have hγ_lip : LipschitzOnWith ‖w₀‖₊ γ (Icc (-1 : ℝ) 1) := by
    refine (LipschitzWith.of_dist_le_mul fun s t ↦ ?_).lipschitzOnWith
    calc dist (γ s) (γ t) = ‖(φ s - φ t) • w₀‖ := by rw [dist_eq_norm, ← sub_smul]
      _ = dist (φ s) (φ t) * ‖w₀‖ := by rw [norm_smul, Real.dist_eq, Real.norm_eq_abs]
      _ ≤ (1 * dist s t) * ‖w₀‖ := mul_le_mul_of_nonneg_right (hφ_lip.dist_le_mul s t)
          (norm_nonneg _)
      _ = ‖w₀‖₊ * dist s t := by simp [mul_comm]
  have hnot_diff : ¬ DifferentiableAt ℝ γ 0 := by
    intro hdiff
    let eval0 : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] ℝ := innerSL ℝ (lp.single 2 0 (1 : ℝ))
    have hcomp : DifferentiableAt ℝ (eval0 ∘ γ) 0 := eval0.differentiableAt.comp 0 hdiff
    have heq_φ : eval0 ∘ γ = φ := by
      ext t; simp [eval0, γ, lp.inner_single_left, w₀]
    rw [heq_φ] at hcomp
    have hleft : HasDerivWithinAt φ 0 (Iic 0) 0 := by
      refine (hasDerivWithinAt_const (0 : ℝ) (Iic 0) (1 : ℝ)).congr (fun t ht ↦ ?_) (by simp [φ])
      simp [φ, max_eq_right (mem_Iic.mp ht)]
    have hright : HasDerivWithinAt φ (-1) (Ici 0) 0 := by
      have hd0 : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (-1) 0 := by simpa using hd_exp 0
      refine hd0.hasDerivWithinAt.congr (fun t ht ↦ ?_) (by simp [φ])
      simp [φ, max_eq_left (mem_Ici.mp ht)]
    have hu_l : UniqueDiffWithinAt ℝ (Iic (0 : ℝ)) 0 := uniqueDiffOn_Iic 0 0 (mem_Iic.mpr le_rfl)
    have hu_r : UniqueDiffWithinAt ℝ (Ici (0 : ℝ)) 0 := uniqueDiffOn_Ici 0 0 (mem_Ici.mpr le_rfl)
    have hl := hleft.derivWithin hu_l
    have hr := hright.derivWithin hu_r
    rw [hcomp.hasDerivAt.hasDerivWithinAt.derivWithin hu_l] at hl
    rw [hcomp.hasDerivAt.hasDerivWithinAt.derivWithin hu_r] at hr
    linarith
  exact ⟨w₀, γ, ‖w₀‖₊, fun n ↦ by simp only [w₀, lp.coe_mk]; positivity, hγ_lip, hnot_diff,
    integral_deriv_eq_sub_of_lipschitzOnWith (by norm_num) hγ_lip⟩

/-- **Positive infinite-dimensional witness in `ℓ²(ℕ; ℝ)` (continuous unit-sphere Opial weak
convergence without norm convergence).** The continuous quarter-circle trajectory `x : ℝ → ℓ²(ℕ;
ℝ)`
along the canonical basis `(lp.single 2 n 1)` has `‖x t‖ = 1` for all `t` (so `¬ (x t → 0)` in
norm), satisfies both hypotheses of continuous-time Opial's lemma with `S = {0}`, and converges
weakly to `0` as `t → +∞`. -/
theorem exists_continuous_opial_weak_not_norm_lp_two_witness :
    ∃ x : ℝ → lp (fun _ : ℕ ↦ ℝ) 2,
      Continuous x ∧
      (∀ t : ℝ, ‖x t‖ = 1) ∧
      ¬ Tendsto x atTop (𝓝 0) ∧
      Tendsto (fun t ↦ toWeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2) (x t)) atTop
        (𝓝 (toWeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2) 0)) := by
  let e : ℕ → lp (fun _ : ℕ ↦ ℝ) 2 := fun n ↦ lp.single 2 n (1 : ℝ)
  let x₀ : ℝ → lp (fun _ : ℕ ↦ ℝ) 2 := fun t ↦
    Real.cos (Real.pi / 2 * (t - (⌊t⌋₊ : ℝ))) • e ⌊t⌋₊ +
      Real.sin (Real.pi / 2 * (t - (⌊t⌋₊ : ℝ))) • e (⌊t⌋₊ + 1)
  let x : ℝ → lp (fun _ : ℕ ↦ ℝ) 2 := fun t ↦ x₀ (max t 0)
  have he_inner (m n : ℕ) : ⟪e m, e n⟫_ℝ = if m = n then 1 else 0 := by
    simp [e, lp.inner_single_left, lp.single_apply, Pi.single_apply]
  have hx₀_norm (t : ℝ) : ‖x₀ t‖ = 1 := by
    have hsq : ‖x₀ t‖ ^ 2 = 1 := by
      have hne1 : ⌊t⌋₊ ≠ ⌊t⌋₊ + 1 := Nat.ne_of_lt (Nat.lt_succ_self _)
      have hne2 : ⌊t⌋₊ + 1 ≠ ⌊t⌋₊ := hne1.symm
      rw [← real_inner_self_eq_norm_sq]
      simp only [x₀, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
        RCLike.conj_to_real, he_inner, ↓reduceIte, hne1, hne2, mul_zero, mul_one, add_zero,
        zero_add]
      calc Real.cos (Real.pi / 2 * (t - ↑⌊t⌋₊)) * Real.cos (Real.pi / 2 * (t - ↑⌊t⌋₊)) +
            Real.sin (Real.pi / 2 * (t - ↑⌊t⌋₊)) * Real.sin (Real.pi / 2 * (t - ↑⌊t⌋₊))
          = Real.cos (Real.pi / 2 * (t - ↑⌊t⌋₊)) ^ 2 +
              Real.sin (Real.pi / 2 * (t - ↑⌊t⌋₊)) ^ 2 := by ring
        _ = 1 := Real.cos_sq_add_sin_sq _
    nlinarith [norm_nonneg (x₀ t)]
  have hx_norm (t : ℝ) : ‖x t‖ = 1 := hx₀_norm (max t 0)
  have hx_cont : Continuous x := by
    let fk : ℕ → ℝ → lp (fun _ : ℕ ↦ ℝ) 2 := fun k s ↦
      Real.cos (Real.pi / 2 * (s - (k : ℝ))) • e k +
        Real.sin (Real.pi / 2 * (s - (k : ℝ))) • e (k + 1)
    have hfk_cont (k : ℕ) : Continuous (fk k) := by fun_prop
    have hfk_eq (k : ℕ) {s : ℝ} (hs : s ∈ Icc (k : ℝ) ((k : ℝ) + 1)) : x₀ s = fk k s := by
      rcases hs.2.eq_or_lt with rfl | hlt
      · simp [x₀, fk, Nat.floor_add_one (Nat.cast_nonneg k), Nat.floor_natCast]
      · simp [x₀, fk, Nat.floor_eq_on_Ico k s ⟨hs.1, hlt⟩]
    have hx₀_cont : ContinuousOn x₀ (Ici 0) := by
      intro s hs
      rcases (Nat.floor_le hs).eq_or_lt with hks | hks_lt
      · rcases hk : ⌊s⌋₊ with _ | m
        · have hs0 : s = 0 := by rw [← hks, hk, Nat.cast_zero]
          subst hs0
          have hc0 : ContinuousWithinAt x₀ (Icc (0 : ℝ) 1) 0 :=
            ((hfk_cont 0).continuousWithinAt (s := Icc (0 : ℝ) 1)).congr
              (fun y hy ↦ hfk_eq 0 (by simpa using hy)) (hfk_eq 0 (by simp))
          exact hc0.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE zero_lt_one)
        · have hsm : s = (m : ℝ) + 1 := by
            rw [← hks, hk, Nat.cast_add, Nat.cast_one]
          have h1 : ContinuousWithinAt x₀ (Icc (m : ℝ) ((m : ℝ) + 1)) s :=
            ((hfk_cont m).continuousWithinAt (s := Icc (m : ℝ) ((m : ℝ) + 1))).congr
              (fun y hy ↦ hfk_eq m hy) (hfk_eq m ⟨by linarith, by linarith⟩)
          have h2 : ContinuousWithinAt x₀ (Icc ((m : ℝ) + 1) ((m : ℝ) + 2)) s :=
            ((hfk_cont (m + 1)).continuousWithinAt (s := Icc ((m : ℝ) + 1) ((m : ℝ) + 2))).congr
              (fun y hy ↦ hfk_eq (m + 1) ⟨by push_cast; linarith [hy.1],
                by push_cast; linarith [hy.2]⟩)
              (hfk_eq (m + 1) ⟨by push_cast; linarith, by push_cast; linarith⟩)
          have hun := h1.union h2
          have hnhds : Icc (m : ℝ) ((m : ℝ) + 1) ∪ Icc ((m : ℝ) + 1) ((m : ℝ) + 2) ∈ 𝓝 s := by
            rw [Icc_union_Icc_eq_Icc (by linarith) (by linarith)]
            exact Icc_mem_nhds (by linarith) (by linarith)
          exact (continuousWithinAt_iff_continuousAt hnhds |>.mp hun).continuousWithinAt
      · have hs_lt : s < (⌊s⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one s
        have h1 : ContinuousWithinAt x₀ (Icc (⌊s⌋₊ : ℝ) ((⌊s⌋₊ : ℝ) + 1)) s :=
          ((hfk_cont ⌊s⌋₊).continuousWithinAt (s := Icc (⌊s⌋₊ : ℝ) ((⌊s⌋₊ : ℝ) + 1))).congr
            (fun y hy ↦ hfk_eq ⌊s⌋₊ hy) (hfk_eq ⌊s⌋₊ ⟨hks_lt.le, hs_lt.le⟩)
        exact (continuousWithinAt_iff_continuousAt (Icc_mem_nhds hks_lt hs_lt) |>.mp
          h1).continuousWithinAt
    exact hx₀_cont.comp_continuous (continuous_id.max continuous_const) fun t ↦ le_max_right t 0
  have hweak_seq : ∀ t_n : ℕ → ℝ, Tendsto t_n atTop atTop →
      Tendsto (fun k ↦ toWeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2) (x (t_n k))) atTop
        (𝓝 (toWeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2) 0)) := by
    intro t_n ht_n
    rw [tendsto_toWeakSpace_iff_forall_eval_tendsto]; intro ℓ
    let z : lp (fun _ : ℕ ↦ ℝ) 2 := (InnerProductSpace.toDual ℝ _).symm ℓ
    have hℓ_eq (u : lp (fun _ : ℕ ↦ ℝ) 2) : ℓ u = ⟪z, u⟫_ℝ := by
      change ℓ u = InnerProductSpace.toDual ℝ _ z u; simp [z]
    simp_rw [hℓ_eq, inner_zero_right]
    have hz_zero : Tendsto (fun m : ℕ ↦ |z m|) atTop (𝓝 0) := by
      have hsum := (lp.hasSum_norm (by simp : 0 < (2 : ℝ≥0∞).toReal)
      z).summable.tendsto_atTop_zero
      have hpow2 : (2 : ℝ≥0∞).toReal = 2 := by simp
      rw [hpow2] at hsum
      simpa [Function.comp_def, Real.rpow_two, Real.sqrt_sq_eq_abs] using
        (Real.continuous_sqrt.tendsto 0).comp hsum
    have hidx : Tendsto (fun k : ℕ ↦ ⌊max (t_n k) 0⌋₊) atTop atTop :=
      tendsto_nat_floor_atTop.comp (tendsto_atTop_mono (fun k ↦ le_max_left (t_n k) 0) ht_n)
    have hmaj : Tendsto (fun k : ℕ ↦ |z ⌊max (t_n k) 0⌋₊| + |z (⌊max (t_n k) 0⌋₊ + 1)|)
        atTop (𝓝 0) := by
      simpa using (hz_zero.comp hidx).add (hz_zero.comp ((tendsto_add_atTop_nat 1).comp hidx))
    refine squeeze_zero_norm (fun k ↦ ?_) hmaj
    let τk := max (t_n k) 0
    have hpair : ⟪z, x (t_n k)⟫_ℝ =
        Real.cos (Real.pi / 2 * (τk - ↑⌊τk⌋₊)) * z ⌊τk⌋₊ +
          Real.sin (Real.pi / 2 * (τk - ↑⌊τk⌋₊)) * z (⌊τk⌋₊ + 1) := by
      simp [x, x₀, τk, e, inner_add_right, inner_smul_right, lp.inner_single_right]
    rw [hpair, Real.norm_eq_abs]
    calc |Real.cos (Real.pi / 2 * (τk - ↑⌊τk⌋₊)) * z ⌊τk⌋₊ +
            Real.sin (Real.pi / 2 * (τk - ↑⌊τk⌋₊)) * z (⌊τk⌋₊ + 1)|
        ≤ |Real.cos (Real.pi / 2 * (τk - ↑⌊τk⌋₊)) * z ⌊τk⌋₊| +
            |Real.sin (Real.pi / 2 * (τk - ↑⌊τk⌋₊)) * z (⌊τk⌋₊ + 1)| := abs_add_le _ _
      _ = |Real.cos (Real.pi / 2 * (τk - ↑⌊τk⌋₊))| * |z ⌊τk⌋₊| +
            |Real.sin (Real.pi / 2 * (τk - ↑⌊τk⌋₊))| * |z (⌊τk⌋₊ + 1)| := by rw [abs_mul, abs_mul]
      _ ≤ 1 * |z ⌊τk⌋₊| + 1 * |z (⌊τk⌋₊ + 1)| :=
        add_le_add (mul_le_mul_of_nonneg_right (Real.abs_cos_le_one _) (abs_nonneg _))
          (mul_le_mul_of_nonneg_right (Real.abs_sin_le_one _) (abs_nonneg _))
      _ = |z ⌊τk⌋₊| + |z (⌊τk⌋₊ + 1)| := by ring
  obtain ⟨xStar, ⟨hxStar_mem, hx_weak⟩, -⟩ :=
    existsUnique_mem_and_tendsto_toWeakSpace_atTop_of_forall_tendsto_norm_sub
      (S := ({0} : Set (lp (fun _ : ℕ ↦ ℝ) 2))) (singleton_nonempty 0)
      (fun z hz ↦ ⟨1, by rw [mem_singleton_iff.mp hz]; simp [hx_norm]⟩)
      (fun t_n y ht_n hy ↦ mem_singleton_iff.mpr
        ((toWeakSpace ℝ _).injective (tendsto_nhds_unique hy (hweak_seq t_n ht_n))))
  rw [mem_singleton_iff.mp hxStar_mem] at hx_weak
  refine ⟨x, hx_cont, hx_norm, fun hnorm ↦ ?_, hx_weak⟩
  have h1 : Tendsto (fun t : ℝ ↦ ‖x t‖) atTop (𝓝 ‖(0 : lp (fun _ : ℕ ↦ ℝ) 2)‖) := hnorm.norm
  simp only [hx_norm, norm_zero] at h1
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h1)

/-- **Sharpness of a.e. differentiability**: for any nonzero vector `v` in a real Hilbert space,
`t ↦ |t| • v` is globally `‖v‖₊`-Lipschitz yet fails `HasDerivAt` at `t = 0`. -/
theorem not_hasDerivAt_abs_smul_zero {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {v : H} (hv : v ≠ 0) :
    LipschitzWith ‖v‖₊ (fun t : ℝ ↦ |t| • v) ∧
      ∀ w : H, ¬ HasDerivAt (fun t : ℝ ↦ |t| • v) w 0 := by
  refine ⟨LipschitzWith.of_dist_le_mul fun s t ↦ ?_, fun w hw ↦ ?_⟩
  · calc dist (|s| • v) (|t| • v) = |(|s| - |t|)| * ‖v‖ := by
          rw [dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs]
      _ ≤ |s - t| * ‖v‖ := mul_le_mul_of_nonneg_right (abs_abs_sub_abs_le_abs_sub s t)
          (norm_nonneg v)
      _ = ‖v‖₊ * dist s t := by rw [Real.dist_eq, mul_comm, coe_nnNorm]
  · have hpair : HasDerivAt (fun t : ℝ ↦ ⟪v, |t| • v⟫_ℝ) ⟪v, w⟫_ℝ 0 :=
      (innerSL ℝ v).hasFDerivAt.comp_hasDerivAt 0 hw
    have hnv : ‖v‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hv)
    have habs : HasDerivAt (fun t : ℝ ↦ |t|) (⟪v, w⟫_ℝ / ‖v‖ ^ 2) 0 := by
      convert hpair.div_const (‖v‖ ^ 2) using 1
      ext t
      rw [inner_smul_right, real_inner_self_eq_norm_sq, mul_div_cancel_right₀ _ hnv]
    exact not_differentiableAt_abs_zero habs.differentiableAt

/-- **Sharpness of Opial's weak-cluster-in-`S` hypothesis**: on any nontrivial real Hilbert space
`H`, there exists a unit-sphere sequence `x : ℕ → H` (`∀ n, ‖x n‖ = 1`) such that `‖x n - z‖`
converges as `n → ∞` for every `z ∈ ({0} : Set H)`, yet `x` has weak sequential cluster points
outside `{0}` and fails to converge weakly in `H`. -/
theorem exists_bounded_unit_sphere_not_opial_cluster_mem (H : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [Nontrivial H] :
    ∃ x : ℕ → H,
      (∀ n, ‖x n‖ = 1) ∧
      (∀ z ∈ ({0} : Set H), ∃ l : ℝ, Tendsto (fun n ↦ ‖x n - z‖) atTop (𝓝 l)) ∧
      (∃ (φ : ℕ → ℕ) (y : H), StrictMono φ ∧
        Tendsto (fun k ↦ toWeakSpace ℝ H (x (φ k))) atTop (𝓝 (toWeakSpace ℝ H y)) ∧
        y ∉ ({0} : Set H)) ∧
      ¬ ∃ xStar : H,
        Tendsto (fun n ↦ toWeakSpace ℝ H (x n)) atTop (𝓝 (toWeakSpace ℝ H xStar)) := by
  obtain ⟨u, hu⟩ := exists_ne (0 : H)
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  let v : H := ‖u‖⁻¹ • u
  have hv_norm : ‖v‖ = 1 := by simp [v, norm_smul, hu_pos.ne']
  have hv_ne : v ≠ 0 := fun h ↦ by simp [h] at hv_norm
  let x : ℕ → H := fun n ↦ (-1 : ℝ) ^ n • v
  have hx_norm (n : ℕ) : ‖x n‖ = 1 := by simp [x, norm_smul, hv_norm]
  have heven : Tendsto (fun k ↦ toWeakSpace ℝ H (x (2 * k))) atTop (𝓝 (toWeakSpace ℝ H v)) := by
    refine tendsto_const_nhds.congr fun k ↦ ?_; simp [x, pow_mul]
  have hodd : Tendsto (fun k ↦ toWeakSpace ℝ H (x (2 * k + 1))) atTop
      (𝓝 (toWeakSpace ℝ H (-v))) := by
    refine tendsto_const_nhds.congr fun k ↦ ?_; simp [x, pow_add, pow_mul]
  have h2k : StrictMono fun k : ℕ ↦ 2 * k := fun i j hij ↦ by dsimp; omega
  have h2k1 : StrictMono fun k : ℕ ↦ 2 * k + 1 := fun i j hij ↦ by dsimp; omega
  refine ⟨x, hx_norm, fun z hz ↦ ⟨1, by rw [mem_singleton_iff.mp hz]; simp [hx_norm]⟩,
    ⟨fun k ↦ 2 * k, v, h2k, heven, by simpa using hv_ne⟩, ?_⟩
  rintro ⟨xStar, hxStar⟩
  have h1 : v = xStar :=
    (toWeakSpace ℝ H).injective (tendsto_nhds_unique heven (hxStar.comp h2k.tendsto_atTop))
  have h2 : -v = xStar :=
    (toWeakSpace ℝ H).injective (tendsto_nhds_unique hodd (hxStar.comp h2k1.tendsto_atTop))
  have hv_eq_neg : v = -v := h1.trans h2.symm
  have h2v : ‖v - (-v)‖ = 0 := by rw [← hv_eq_neg, sub_self, norm_zero]
  rw [sub_neg_eq_add, ← two_smul ℝ v, norm_smul, Real.norm_ofNat, hv_norm, mul_one] at h2v
  norm_num at h2v

end Witnesses

end InnerProductSpace

end
