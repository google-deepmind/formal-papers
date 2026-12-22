module

public import PaperLib.Analysis.PDE.QuasilinearEvolution.Defs
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Normed.Module.DoubleDual
public import Mathlib.MeasureTheory.Integral.Bochner.Set

import PaperLib.Analysis.Semigroups.Duhamel
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.Topology.Algebra.Module.WeakSpace.Basic
import TauCeti.Topology.Algebra.Module.WeakSpace.DiagonalNet
import TauCeti.Topology.Algebra.Module.WeakSpace.GammaConvergence
import TauCeti.Topology.Algebra.Module.WeakSpace.Semicontinuity

/-!
# Weak Limits in `S`-Balls, Steklov Step Approximations, and `KatoBallBounds`

Hilbert-space weak compactness and Bochner measurability, uniform Steklov step approximations, and
`PaperLib.QuasilinearEvolution.KatoBallBounds`, proved under standard Lean axioms.

## References

* Nilay Duruk Mutlubas, Igor Leite Freire, *Existence and uniqueness of periodic pseudospherical
  surfaces emanating from Cauchy problems*, arXiv:2309.06291 (2023) (source licensed under CC BY
  4.0).
-/

public section
noncomputable section
open scoped Topology NNReal InnerProductSpace
open Filter Set MeasureTheory
open QuasilinearEvolution

namespace PaperLib.QuasilinearEvolution
open TauCeti.Semigroups

/-! ### 1. Hilbert-space weak continuity, measurability, and weak limits in `S`-balls -/
section WeakHilbert

private lemma real_toDual_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (u v : E) : InnerProductSpace.toDual ℝ E u v = ⟪u, v⟫_ℝ :=
  by simpa only [LinearIsometryEquiv.symm_apply_apply] using
    (InnerProductSpace.toDual_symm_apply (E := E) (x := v)
      (y := InnerProductSpace.toDual ℝ E u)).symm

/-- Every real Hilbert space is reflexive: `inclusionInDoubleDual ℝ E` is surjective. -/
theorem surjective_inclusionInDoubleDual_hilbert {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] :
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E) := fun Φ ↦ by
  let toD := InnerProductSpace.toDual ℝ E
  let ψ : StrongDual ℝ E := Φ.comp toD.toContinuousLinearEquiv.toContinuousLinearMap
  refine ⟨toD.symm ψ, ?_⟩
  ext φ; change φ (toD.symm ψ) = Φ φ
  conv_lhs => rw [(toD.apply_symm_apply φ).symm, real_toDual_apply, real_inner_comm]
  rw [InnerProductSpace.toDual_symm_apply]; exact congrArg Φ (by simp [toD])

/-- Adjoint of an injective `Y →L[ℝ] X` between real Hilbert spaces has dense range in `Y`. -/
theorem dense_range_adjoint_of_injective {X Y : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [CompleteSpace X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [CompleteSpace Y] {ι : Y →L[ℝ] X} (hι : Function.Injective ι) :
    Dense (Set.range (ContinuousLinearMap.adjoint ι)) := by
  let adj := ContinuousLinearMap.adjoint ι
  change Dense (LinearMap.range ((adj : X →L[ℝ] Y) : X →ₗ[ℝ] Y) : Set Y)
  rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff,
    eq_bot_iff]
  intro y hy
  have hnorm : ⟪ι y, ι y⟫_ℝ = 0 := by
    have h1 := (Submodule.mem_orthogonal _ _).mp hy (adj (ι y)) ⟨ι y, rfl⟩
    rwa [ContinuousLinearMap.adjoint_inner_left] at h1
  rw [real_inner_self_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero] at hnorm
  simpa [Submodule.mem_bot] using hι (hnorm.trans (map_zero ι).symm)

/-- If `ι : Y →L[ℝ] X` is injective, `v` is bounded on `Set.Icc 0 T`, and `ι ∘ v` is continuous
on `Set.Icc 0 T`, then `v` is weakly continuous on `Set.Icc 0 T`. -/
theorem weak_continuousOn_of_norm_bdd_of_continuousOn_map {X Y : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [CompleteSpace X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [CompleteSpace Y] {ι : Y →L[ℝ] X} (hι : Function.Injective ι) {v : ℝ → Y} {T R : ℝ}
    (hv_bdd : ∀ t ∈ Set.Icc 0 T, ‖v t‖ ≤ R) (hv_cont : ContinuousOn (ι ∘ v) (Set.Icc 0 T))
    (y : Y) : ContinuousOn (fun t ↦ ⟪v t, y⟫_ℝ) (Set.Icc 0 T) := by
  rw [Metric.continuousOn_iff]; intro t₀ ht₀ ε hε
  let M : ℝ := max R 1; have hM : 0 < M := lt_of_lt_of_le one_pos (le_max_right _ _)
  let ιs := ContinuousLinearMap.adjoint ι
  obtain ⟨x, hx⟩ := Metric.mem_closure_range_iff.mp
    ((dense_range_adjoint_of_injective hι).closure_eq ▸ trivial : y ∈ closure (Set.range ιs))
    (ε / (3 * M)) (by positivity)
  have happrox : ∀ s ∈ Set.Icc 0 T, |⟪v s, y - ιs x⟫_ℝ| < ε / 3 := fun s hs ↦
    ((abs_real_inner_le_norm (v s) _).trans (mul_le_mul_of_nonneg_right
      ((hv_bdd s hs).trans (le_max_left R 1)) (norm_nonneg _))).trans_lt
      ((mul_lt_mul_of_pos_left (by simpa only [dist_eq_norm] using hx) hM).trans_eq
        (by field_simp [hM.ne']))
  obtain ⟨δ, hδ, hδ_spec⟩ := Metric.continuousOn_iff.mp
    (hv_cont.inner continuousOn_const : ContinuousOn (fun t ↦ ⟪ι (v t), x⟫_ℝ) (Set.Icc 0 T))
    t₀ ht₀ (ε / 3) (by positivity)
  refine ⟨δ, hδ, fun t ht hdist ↦ ?_⟩
  rw [Real.dist_eq, show ⟪v t, y⟫_ℝ - ⟪v t₀, y⟫_ℝ = ⟪v t, y - ιs x⟫_ℝ +
      (⟪ι (v t), x⟫_ℝ - ⟪ι (v t₀), x⟫_ℝ) - ⟪v t₀, y - ιs x⟫_ℝ by
    simp only [ιs, inner_sub_right, ← ContinuousLinearMap.adjoint_inner_right]; ring]
  exact ((abs_sub _ _).trans_lt (add_lt_add ((abs_add_le _ _).trans_lt (add_lt_add (happrox t ht)
    (by simpa only [Real.dist_eq, Function.comp_apply] using hδ_spec t ht hdist)))
    (happrox t₀ ht₀))).trans_eq (by ring)

/-- Every weakly continuous `v : ℝ → Y` on `[0, T]` (`0 ≤ T`) into a real Hilbert space `Y` is
`AEStronglyMeasurable` with respect to `volume.restrict (Set.Icc 0 T)`. -/
theorem aestronglyMeasurable_of_weak_continuousOn_Icc {Y : Type*} [NormedAddCommGroup Y]
    [InnerProductSpace ℝ Y] [CompleteSpace Y] {v : ℝ → Y} {T : ℝ} (hT : 0 ≤ T)
    (hweak : ∀ y : Y, ContinuousOn (fun t ↦ ⟪v t, y⟫_ℝ) (Set.Icc 0 T)) :
    MeasureTheory.AEStronglyMeasurable v (MeasureTheory.volume.restrict (Set.Icc 0 T)) := by
  have : Nonempty (Set.Icc 0 T) := ⟨⟨0, Set.left_mem_Icc.mpr hT⟩⟩
  obtain ⟨d₀, hd₀⟩ := TopologicalSpace.exists_dense_seq (Set.Icc 0 T)
  let F : ℕ → Submodule ℝ Y := fun n ↦ Submodule.span ℝ ((fun k ↦ v (d₀ k : ℝ)) '' Set.Iio n)
  have hF_mono : Monotone F :=
    fun _ _ h ↦ Submodule.span_mono (Set.image_mono (Set.Iio_subset_Iio h))
  have : ∀ n, FiniteDimensional ℝ (F n) :=
    fun n ↦ FiniteDimensional.span_of_finite ℝ ((Set.finite_Iio n).image _)
  have : ∀ n, (F n).HasOrthogonalProjection := fun _ ↦ inferInstance
  let K : Submodule ℝ Y := (⨆ n, F n).topologicalClosure
  have : K.HasOrthogonalProjection := inferInstance
  have hK_mem : ∀ t ∈ Set.Icc 0 T, K.starProjection (v t) = v t := fun t ht ↦ by
    let y : Y := v t - K.starProjection (v t)
    have hy_orth : y ∈ Kᗮ := Submodule.sub_starProjection_mem_orthogonal (v t)
    have hvd : ∀ n : ℕ, ⟪v (d₀ n : ℝ), y⟫_ℝ = 0 := fun n ↦ (Submodule.mem_orthogonal _ _).mp
      hy_orth (v (d₀ n : ℝ)) (Submodule.le_topologicalClosure _
        (le_iSup F (n + 1) (Submodule.subset_span ⟨n, Nat.lt_succ_self n, rfl⟩)))
    obtain ⟨seq, hseq_mem, hseq_lim⟩ := mem_closure_iff_seq_limit.mp (hd₀ ⟨t, ht⟩)
    have hvt_y : ⟪v t, y⟫_ℝ = 0 := tendsto_nhds_unique
      (((hweak y t ht).tendsto).comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        ((continuous_subtypeVal.tendsto ⟨t, ht⟩).comp hseq_lim)
        (Eventually.of_forall fun k ↦ (seq k).property)))
      (tendsto_const_nhds.congr fun k ↦ let ⟨n, hn⟩ := hseq_mem k; (hn ▸ hvd n).symm)
    have hy_self : ⟪y, y⟫_ℝ = 0 := by
      rw [inner_sub_left, hvt_y, (Submodule.mem_orthogonal _ _).mp hy_orth
        (K.starProjection (v t)) (Submodule.coe_mem _), sub_zero]
    rw [real_inner_self_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero] at hy_self
    exact hy_self.symm
  let g : ℕ → ℝ → Y := fun n t ↦ ∑ i : Fin (Module.finrank ℝ (F n)),
    ((Set.Icc 0 T).piecewise (fun s ↦ ⟪v s, (stdOrthonormalBasis ℝ (F n) i : Y)⟫_ℝ)
      (fun _ ↦ 0) t) • (stdOrthonormalBasis ℝ (F n) i : Y)
  let v' : ℝ → Y := fun t ↦ if t ∈ Set.Icc 0 T then v t else 0
  have hg_sm : ∀ n, StronglyMeasurable (g n) := fun n ↦
    Finset.stronglyMeasurable_fun_sum _ fun i _ ↦ ((hweak _).measurable_piecewise
      continuousOn_const measurableSet_Icc).stronglyMeasurable.smul_const _
  have hg_lim : ∀ t : ℝ, Tendsto (fun n ↦ g n t) atTop (𝓝 (v' t)) := fun t ↦ by
    by_cases ht : t ∈ Set.Icc 0 T
    · have hgn : ∀ n, g n t = (F n).starProjection (v t) := fun n ↦ by
        simpa [g, ht, sum_apply, InnerProductSpace.rankOne_apply, real_inner_comm] using
          (DFunLike.congr_fun
            (stdOrthonormalBasis ℝ (F n)).starProjection_eq_sum_rankOne (v t)).symm
      have hK_eq : (⨆ n, F n).topologicalClosure.starProjection (v t) = v t := hK_mem t ht
      simpa only [v', ht, ↓reduceIte, hgn, hK_eq] using
        Submodule.starProjection_tendsto_closure_iSup F hF_mono (v t)
    · simp only [g, v', ht, ↓reduceIte, Set.piecewise_eq_of_notMem _ _ _ ht, zero_smul,
        Finset.sum_const_zero, tendsto_const_nhds]
  refine (stronglyMeasurable_of_tendsto atTop hg_sm
    (tendsto_pi_nhds.mpr hg_lim)).aestronglyMeasurable.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht; simp only [v', ht, ↓reduceIte]

/-- Weakly continuous, norm-bounded `v : ℝ → Y` on `Set.Icc 0 T` is Bochner integrable on it. -/
theorem integrableOn_Icc_of_norm_bdd_of_weak_continuousOn {Y : Type*} [NormedAddCommGroup Y]
    [InnerProductSpace ℝ Y] [CompleteSpace Y] {v : ℝ → Y} {T R : ℝ}
    (hv_bdd : ∀ t ∈ Set.Icc 0 T, ‖v t‖ ≤ R)
    (hweak : ∀ y : Y, ContinuousOn (fun t ↦ ⟪v t, y⟫_ℝ) (Set.Icc 0 T)) :
    MeasureTheory.IntegrableOn v (Set.Icc 0 T) MeasureTheory.volume := by
  by_cases hT : 0 ≤ T
  · refine MeasureTheory.IntegrableOn.of_bound measure_Icc_lt_top
      (aestronglyMeasurable_of_weak_continuousOn_Icc hT hweak) (max R 0) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact (hv_bdd t ht).trans (le_max_left _ _)
  · rw [Set.Icc_eq_empty (by linarith)]; exact integrableOn_empty

private lemma exists_weak_limit_seq_in_S_ball {X Y : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [CompleteSpace X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [CompleteSpace Y] {ι : Y →L[ℝ] X} (hι : Function.Injective ι) (S : Y ≃L[ℝ] X)
    {R_S : ℝ} (hRS : 0 ≤ R_S) {x : ℕ → Y} {w₀ : X}
    (hx_bdd : ∀ n, ‖S (x n)‖ ≤ R_S) (hw_lim : Tendsto (fun n ↦ ι (x n)) atTop (𝓝 w₀)) :
    ∃ u₀ : Y, ι u₀ = w₀ ∧ ‖S u₀‖ ≤ R_S ∧
      ∀ y : Y, Tendsto (fun n ↦ ⟪x n, y⟫_ℝ) atTop (𝓝 ⟪u₀, y⟫_ℝ) := by
  let R_Y : ℝ := ‖(S.symm : X →L[ℝ] Y)‖ * R_S
  have hx_Y : ∀ n, x n ∈ Metric.closedBall (0 : Y) R_Y := fun n ↦ by
    rw [Metric.mem_closedBall, dist_zero_right, ← S.symm_apply_apply (x n)]
    exact ((S.symm : X →L[ℝ] Y).le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (hx_bdd n) (norm_nonneg _))
  have hcomp : IsCompact (closure (toWeakSpace ℝ Y '' Metric.closedBall (0 : Y) R_Y)) := by
    have hball := TauCeti.isCompact_toWeakSpace_closedBall
      (surjective_inclusionInDoubleDual_hilbert (E := Y)) (0 : Y) R_Y
    rwa [hball.isClosed.closure_eq]
  have hsubseq_eq : ∀ {φ : ℕ → ℕ} {u' : Y}, StrictMono φ →
      Tendsto (fun k ↦ toWeakSpace ℝ Y (x (φ k))) atTop (𝓝 (toWeakSpace ℝ Y u')) →
      ι u' = w₀ := fun {φ u'} hφ hlim ↦ by
    have h0 : ⟪ι u' - w₀, ι u' - w₀⟫_ℝ = 0 := by
      let ψ := InnerProductSpace.toDual ℝ X (ι u' - w₀)
      have hd : ψ (ι u') = ψ w₀ := tendsto_nhds_unique
        ((TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hlim) (ψ.comp ι))
        ((ψ.continuous.tendsto w₀).comp (hw_lim.comp hφ.tendsto_atTop))
      rw [← real_toDual_apply (ι u' - w₀) (ι u' - w₀), map_sub, hd, sub_self]
    rw [real_inner_self_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero] at h0; exact h0
  obtain ⟨u₀, φ₀, hφ₀, hlim₀⟩ :=
    TauCeti.tendsto_subseq_toWeakSpace_of_isCompact_closure hcomp hx_Y
  have hu₀_eq : ι u₀ = w₀ := hsubseq_eq hφ₀ hlim₀
  have hweak_full : ∀ y : Y, Tendsto (fun n ↦ ⟪x n, y⟫_ℝ) atTop (𝓝 ⟪u₀, y⟫_ℝ) := fun y ↦ by
    by_contra hnot; rw [Metric.tendsto_atTop] at hnot; push Not at hnot
    obtain ⟨ε, hε, hfreq⟩ := hnot; choose ψ hψ_ge hψ_far using hfreq
    let σ : ℕ → ℕ := Nat.rec (ψ 0) (fun _ a ↦ ψ (a + 1))
    have hσ : StrictMono σ :=
      strictMono_nat_of_lt_succ fun k ↦ Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (hψ_ge _)
    obtain ⟨u', τ, hτ, hlim'⟩ := TauCeti.tendsto_subseq_toWeakSpace_of_isCompact_closure hcomp
      (u := fun k ↦ x (σ k)) (fun k ↦ hx_Y (σ k))
    rw [hι ((hsubseq_eq (hσ.comp hτ) hlim').trans hu₀_eq.symm)] at hlim'
    have hy_lim : Tendsto (fun k ↦ ⟪x (σ (τ k)), y⟫_ℝ) atTop (𝓝 ⟪u₀, y⟫_ℝ) := by
      simpa only [real_toDual_apply, real_inner_comm y] using
        (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hlim')
          (InnerProductSpace.toDual ℝ Y y)
    obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hy_lim ε hε
    exact absurd (hK K le_rfl) (not_lt_of_ge (Nat.rec (hψ_far 0) (fun k _ ↦ hψ_far _) (τ K)))
  refine ⟨u₀, hu₀_eq, ?_, hweak_full⟩
  have hle : ‖S u₀‖ ^ 2 ≤ R_S * ‖S u₀‖ := by
    rw [← real_inner_self_eq_norm_sq]
    exact le_of_tendsto (by simpa only [ContinuousLinearMap.adjoint_inner_right,
        ContinuousLinearEquiv.coe_coe] using hweak_full ((S : Y →L[ℝ] X).adjoint (S u₀)))
      (Eventually.of_forall fun n ↦ (real_inner_le_norm (S (x n)) (S u₀)).trans
        (mul_le_mul_of_nonneg_right (hx_bdd n) (norm_nonneg _)))
  rcases eq_or_lt_of_le (norm_nonneg (S u₀)) with h0 | hpos
  · exact h0 ▸ hRS
  · rw [sq] at hle; exact le_of_mul_le_mul_right hle hpos

/-- **Pointwise weak-limit extraction in `S`-balls**: if `‖S (v n t)‖ ≤ R_S` on `[0, T]` and
`ι (v n t) → w t` pointwise, then `v n t ⇀ u t` weakly with `ι (u t) = w t`, `‖S (u t)‖ ≤ R_S`. -/
theorem exists_weak_limit_in_S_ball {X Y : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [CompleteSpace X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [CompleteSpace Y] {ι : Y →L[ℝ] X} (hι : Function.Injective ι) (S : Y ≃L[ℝ] X)
    {T R_S : ℝ} (hRS : 0 ≤ R_S) {v : ℕ → ℝ → Y} {w : ℝ → X}
    (hv_bdd : ∀ n, ∀ t ∈ Set.Icc 0 T, ‖S (v n t)‖ ≤ R_S)
    (hw_lim : ∀ t ∈ Set.Icc 0 T, Filter.Tendsto (fun n ↦ ι (v n t)) Filter.atTop (𝓝 (w t))) :
    ∃ u : ℝ → Y, ∀ t ∈ Set.Icc 0 T, ι (u t) = w t ∧ ‖S (u t)‖ ≤ R_S ∧
      ∀ y : Y, Filter.Tendsto (fun n ↦ ⟪v n t, y⟫_ℝ) Filter.atTop (𝓝 ⟪u t, y⟫_ℝ) := by
  classical
  have hpt : ∀ t ∈ Set.Icc 0 T, ∃ u₀ : Y, ι u₀ = w t ∧ ‖S u₀‖ ≤ R_S ∧
      ∀ y : Y, Tendsto (fun n ↦ ⟪v n t, y⟫_ℝ) atTop (𝓝 ⟪u₀, y⟫_ℝ) := fun t ht ↦
    exists_weak_limit_seq_in_S_ball hι S hRS (fun n ↦ hv_bdd n t ht) (hw_lim t ht)
  exact ⟨fun t ↦ if ht : t ∈ Set.Icc 0 T then (hpt t ht).choose else 0,
    fun t ht ↦ by simp only [ht, ↓reduceDIte]; exact (hpt t ht).choose_spec⟩
end WeakHilbert

/-! ### 2. Uniform Steklov average step approximations on `[0, T]` -/
section Steklov

private abbrev steklovCell (T : ℝ) (N j : ℕ) : Set ℝ :=
  Set.Ioc ((j : ℝ) * (T / N)) (((j : ℝ) + 1) * (T / N))

/-- Grid index `min (N - 1) ⌊r * N / T⌋` for a uniform `N`-subinterval partition of `[0, T]`. -/
def steklovGridIndex (T : ℝ) (N : ℕ) (r : ℝ) : ℕ := min (N - 1) (Nat.floor (r * (N : ℝ) / T))

/-- Definitional equality for `steklovGridIndex`. -/
theorem steklovGridIndex_def (T : ℝ) (N : ℕ) (r : ℝ) :
    steklovGridIndex T N r = min (N - 1) (Nat.floor (r * (N : ℝ) / T)) := by rfl

/-- Evaluation formula for `steklovGridIndex`. -/
@[simp] theorem steklovGridIndex_apply (T : ℝ) (N : ℕ) (r : ℝ) :
    steklovGridIndex T N r = min (N - 1) (Nat.floor (r * (N : ℝ) / T)) := by rfl

/-- Steklov average of `v` over `(j * (T / N), (j + 1) * (T / N)]` (`0` if `T ≤ 0` or `N = 0`). -/
def steklovStepVal {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (v : ℝ → Y) (T : ℝ) (N : ℕ) (j : ℕ) : Y :=
  if 0 < T ∧ 0 < N then
    ((N : ℝ) / T) • ∫ s in Set.Ioc ((j : ℝ) * (T / N)) (((j : ℝ) + 1) * (T / N)), v s
  else 0

/-- Definitional equality for `steklovStepVal`. -/
theorem steklovStepVal_def {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (v : ℝ → Y) (T : ℝ) (N : ℕ) (j : ℕ) :
    steklovStepVal v T N j = if 0 < T ∧ 0 < N then
      ((N : ℝ) / T) • ∫ s in Set.Ioc ((j : ℝ) * (T / N)) (((j : ℝ) + 1) * (T / N)), v s
    else 0 := by rfl

/-- Evaluation of `steklovStepVal` when `0 < T` and `0 < N`. -/
@[simp] theorem steklovStepVal_of_pos {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (v : ℝ → Y) {T : ℝ} {N : ℕ} (hT : 0 < T) (hN : 0 < N) (j : ℕ) :
    steklovStepVal v T N j =
      ((N : ℝ) / T) • ∫ s in Set.Ioc ((j : ℝ) * (T / N)) (((j : ℝ) + 1) * (T / N)), v s := by
  rw [steklovStepVal_def]; exact ite_eq_left_iff.mpr fun h ↦ absurd ⟨hT, hN⟩ h

/-- Piecewise-constant Steklov average approximation of `v` on `Set.Icc 0 T` (zero outside). -/
def steklovStepFun {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (v : ℝ → Y) (T : ℝ) (N : ℕ) (r : ℝ) : Y :=
  if r ∈ Set.Icc 0 T then steklovStepVal v T N (steklovGridIndex T N r) else 0

/-- Definitional equality for `steklovStepFun`. -/
theorem steklovStepFun_def {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (v : ℝ → Y) (T : ℝ) (N : ℕ) (r : ℝ) : steklovStepFun v T N r =
      if r ∈ Set.Icc 0 T then steklovStepVal v T N (steklovGridIndex T N r) else 0 := by rfl

/-- Evaluation of `steklovStepFun` on `Set.Icc 0 T`. -/
@[simp] theorem steklovStepFun_of_mem {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (v : ℝ → Y) {T : ℝ} (N : ℕ) {r : ℝ} (hr : r ∈ Set.Icc 0 T) :
    steklovStepFun v T N r = steklovStepVal v T N (steklovGridIndex T N r) := by
  rw [steklovStepFun_def]; exact ite_eq_left_iff.mpr fun h ↦ absurd hr h

/-- Evaluation of `steklovStepFun` outside `Set.Icc 0 T`. -/
@[simp] theorem steklovStepFun_of_notMem {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (v : ℝ → Y) {T : ℝ} (N : ℕ) {r : ℝ} (hr : r ∉ Set.Icc 0 T) : steklovStepFun v T N r = 0 := by
  rw [steklovStepFun_def]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hr

private lemma steklov_cell_subset_Icc {T : ℝ} {N j : ℕ} (hT : 0 < T) (hN : 0 < N) (hj : j < N) :
    steklovCell T N j ⊆ Set.Icc 0 T := fun _ hs ↦
  ⟨(by positivity : 0 ≤ (j : ℝ) * (T / N)).trans hs.1.le, hs.2.trans
    ((mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hj)
      (by positivity)).trans_eq (mul_div_cancel₀ T (Nat.cast_ne_zero.mpr hN.ne')))⟩

private lemma volume_real_steklov_cell {T : ℝ} (hT : 0 < T) (N j : ℕ) :
    volume.real (steklovCell T N j) = T / N := by
  rw [Real.volume_real_Ioc_of_le (by nlinarith [div_nonneg hT.le (Nat.cast_nonneg N)])]; ring

/-- Every Steklov average value `steklovStepVal v T N j` (`j < N`) stays inside any closed
`S`-ball `‖S ·‖ ≤ R_S` containing `v` on `Set.Icc 0 T`. -/
theorem norm_S_steklovStepVal_le {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] (S : Y ≃L[ℝ] X)
    {v : ℝ → Y} {T R_S : ℝ} {N : ℕ} (hT : 0 < T) (hN : 0 < N)
    (hv_int : MeasureTheory.IntegrableOn v (Set.Icc 0 T) MeasureTheory.volume)
    (hv_bdd : ∀ t ∈ Set.Icc 0 T, ‖S (v t)‖ ≤ R_S) :
    ∀ j < N, ‖S (steklovStepVal v T N j)‖ ≤ R_S := fun j hj ↦ by
  have : CompleteSpace X := (UniformEquiv.mk S.toEquiv S.toContinuousLinearMap.uniformContinuous
    S.symm.toContinuousLinearMap.uniformContinuous).completeSpace_iff.mp inferInstance
  have hsub := steklov_cell_subset_Icc hT hN hj
  have hcomm : S (∫ s in steklovCell T N j, v s) = ∫ s in steklovCell T N j, S (v s) :=
    ((S : Y →L[ℝ] X).integral_comp_comm (hv_int.mono_set hsub)).symm
  rw [steklovStepVal_of_pos v hT hN j, map_smul, hcomm, norm_smul,
    Real.norm_of_nonneg (div_nonneg (Nat.cast_nonneg N) hT.le)]
  refine (mul_le_mul_of_nonneg_left (MeasureTheory.norm_setIntegral_le_of_norm_le_const (C := R_S)
    (measure_Ioc_lt_top (μ := volume)) fun s hs ↦ hv_bdd s (hsub hs)) (by positivity)).trans_eq ?_
  rw [volume_real_steklov_cell hT N j]; field_simp [hT.ne', (Nat.cast_ne_zero.mpr hN.ne')]

private lemma biUnion_steklov_Ioc {T : ℝ} {N : ℕ} (hT : 0 < T) (hN : 0 < N) :
    ⋃ j ∈ Finset.range N, steklovCell T N j = Set.Ioc 0 T := by
  have haux : ∀ n : ℕ, ⋃ j < n, steklovCell T N j = Set.Ioc 0 ((n : ℝ) * (T / N)) := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Set.biUnion_lt_succ, ih, Nat.cast_succ]
      exact Set.Ioc_union_Ioc_eq_Ioc (by positivity)
        (by nlinarith [div_nonneg hT.le (Nat.cast_nonneg N)])
  simp_rw [Finset.mem_range]; rw [haux N, mul_div_cancel₀ T (Nat.cast_ne_zero.mpr hN.ne')]

private lemma pairwiseDisjoint_steklov_Ioc {T : ℝ} {N : ℕ} (hT : 0 < T) :
    Set.Pairwise (Finset.range N : Set ℕ) (Function.onFun Disjoint (steklovCell T N)) := by
  intro i _ j _ hij; dsimp [Function.onFun]; rw [Set.disjoint_iff]; intro s ⟨hsi, hsj⟩
  have hstep : 0 ≤ T / (N : ℝ) := div_nonneg hT.le (Nat.cast_nonneg N)
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · linarith [hsi.2, hsj.1, mul_le_mul_of_nonneg_right
      (by exact_mod_cast Nat.succ_le_of_lt hlt : ((i : ℝ) + 1) ≤ j) hstep]
  · linarith [hsi.1, hsj.2, mul_le_mul_of_nonneg_right
      (by exact_mod_cast Nat.succ_le_of_lt hgt : ((j : ℝ) + 1) ≤ i) hstep]

private lemma steklovStepFun_eq_on_Ioo {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (v : ℝ → Y) {T : ℝ} {N j : ℕ} (hT : 0 < T) (hN : 0 < N) (hj : j < N)
    {s : ℝ} (hs : s ∈ Set.Ioo ((j : ℝ) * (T / N)) (((j : ℝ) + 1) * (T / N))) :
    steklovStepFun v T N s = steklovStepVal v T N j := by
  have hs_Icc := steklov_cell_subset_Icc hT hN hj (Set.Ioo_subset_Ioc_self hs)
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hfl : Nat.floor (s * (N : ℝ) / T) = j :=
    (Nat.floor_eq_iff (div_nonneg (mul_nonneg hs_Icc.1 hN_pos.le) hT.le)).mpr
      ⟨(le_div_iff₀ hT).mpr (by rw [show (j : ℝ) * T = (j : ℝ) * (T / N) * N by
        field_simp [hN_pos.ne']]; exact (mul_lt_mul_of_pos_right hs.1 hN_pos).le),
       (div_lt_iff₀ hT).mpr (by rw [show ((j : ℝ) + 1) * T = (((j : ℝ) + 1) * (T / N)) * N by
        field_simp [hN_pos.ne']]; exact mul_lt_mul_of_pos_right hs.2 hN_pos)⟩
  rw [steklovStepFun_of_mem v N hs_Icc, steklovGridIndex_apply, hfl,
    min_eq_right (Nat.le_sub_one_of_lt hj)]

private lemma integrableOn_steklovStepFun {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (v : ℝ → Y) {T : ℝ} {N : ℕ} (hT : 0 < T) (hN : 0 < N) :
    MeasureTheory.IntegrableOn (steklovStepFun v T N) (Set.Ioc 0 T) MeasureTheory.volume := by
  rw [← biUnion_steklov_Ioc hT hN, integrableOn_finset_iUnion]; intro j hj_mem
  have hconst : IntegrableOn (fun _ : ℝ ↦ steklovStepVal v T N j)
      (Set.Ioo ((j : ℝ) * (T / N)) (((j : ℝ) + 1) * (T / N))) volume :=
    integrableOn_const (hs := measure_Ioo_lt_top.ne)
  exact (hconst.congr_fun
    (fun _ hs ↦ (steklovStepFun_eq_on_Ioo v hT hN (Finset.mem_range.mp hj_mem) hs).symm)
    measurableSet_Ioo).congr_set_ae MeasureTheory.Ioo_ae_eq_Ioc.symm

private lemma integral_norm_steklovStepFun_le {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {w : ℝ → Y} {T : ℝ} {N : ℕ} (hT : 0 < T) (hN : 0 < N)
    (hw_int : MeasureTheory.IntegrableOn w (Set.Ioc 0 T) MeasureTheory.volume) :
    ∫ s in Set.Ioc 0 T, ‖steklovStepFun w T N s‖ ≤ ∫ s in Set.Ioc 0 T, ‖w s‖ := by
  have hunion := biUnion_steklov_Ioc hT hN
  have hsum : ∀ {f : ℝ → ℝ}, IntegrableOn f (Set.Ioc 0 T) volume →
      ∫ s in ⋃ j ∈ Finset.range N, steklovCell T N j, f s =
        ∑ j ∈ Finset.range N, ∫ s in steklovCell T N j, f s := fun hf ↦
    MeasureTheory.integral_biUnion_finset (Finset.range N) (fun _ _ ↦ measurableSet_Ioc)
      (pairwiseDisjoint_steklov_Ioc hT)
      (fun j hj ↦ hf.mono_set (hunion ▸ Set.subset_biUnion_of_mem (u := steklovCell T N) hj))
  rw [← hunion, hsum (integrableOn_steklovStepFun w hT hN).norm, hsum hw_int.norm]
  refine Finset.sum_le_sum fun j hj_mem ↦ ?_
  rw [MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.setIntegral_congr_fun
      measurableSet_Ioo (fun s hs ↦ congrArg norm
        (steklovStepFun_eq_on_Ioo w hT hN (Finset.mem_range.mp hj_mem) hs)),
    ← MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.setIntegral_const,
    volume_real_steklov_cell hT N j, smul_eq_mul, steklovStepVal_of_pos w hT hN j, norm_smul,
    Real.norm_of_nonneg (div_nonneg (Nat.cast_nonneg N) hT.le),
    show T / (N : ℝ) * ((N : ℝ) / T * ‖∫ s in steklovCell T N j, w s‖) =
      ‖∫ s in steklovCell T N j, w s‖ by field_simp [hT.ne', (Nat.cast_ne_zero.mpr hN.ne')]]
  exact MeasureTheory.norm_integral_le_integral_norm _

private lemma norm_steklovStepFun_sub_le_of_continuous {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] [CompleteSpace Y] {g : ℝ → Y} (hg : Continuous g) {T ε : ℝ} (hT : 0 < T)
    (hε : 0 < ε) :
    ∃ N₀ : ℕ, 0 < N₀ ∧ ∀ N ≥ N₀, ∀ r ∈ Set.Icc 0 T, ‖steklovStepFun g T N r - g r‖ ≤ ε := by
  obtain ⟨η, hη, hη_spec⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc (a := (0 : ℝ)) (b := T)).uniformContinuousOn_of_continuous hg.continuousOn)
    ε hε
  obtain ⟨M₀, hM₀⟩ := exists_nat_one_div_lt (div_pos hη hT)
  refine ⟨M₀ + 1, Nat.succ_pos M₀, fun N hN r hr ↦ ?_⟩
  have hN_pos : 0 < N := (Nat.succ_pos M₀).trans_le hN
  have hstep_lt : T / (N : ℝ) < η := by
    have h1 : T / (N : ℝ) ≤ T * (1 / ((M₀ : ℝ) + 1)) := by
      rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left
        (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hN)) hT.le
    exact h1.trans_lt ((mul_lt_mul_of_pos_left hM₀ hT).trans_eq (mul_div_cancel₀ η hT.ne'))
  let j := steklovGridIndex T N r
  have hj : j < N := lt_of_le_of_lt (min_le_left _ _) (Nat.sub_lt hN_pos zero_lt_one)
  have hr_cell : (j : ℝ) * (T / N) ≤ r ∧ r ≤ ((j : ℝ) + 1) * (T / N) := by
    have htn : 0 ≤ T / (N : ℝ) := div_nonneg hT.le (Nat.cast_nonneg N)
    have hdiv : (r * (N : ℝ) / T) * (T / N) = r := by field_simp [hT.ne', hN_pos.ne']
    refine ⟨(mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr (min_le_right _ _)).trans
      (Nat.floor_le (div_nonneg (mul_nonneg hr.1 (Nat.cast_nonneg N)) hT.le))) htn).trans_eq
      hdiv, ?_⟩
    rcases le_total (N - 1) (Nat.floor (r * (N : ℝ) / T)) with h | h
    · have hj1 : (j : ℝ) + 1 = N := by
        dsimp [j, steklovGridIndex]; rw [min_eq_left h]; exact_mod_cast Nat.sub_add_cancel hN_pos
      rw [hj1, mul_div_cancel₀ T (Nat.cast_ne_zero.mpr hN_pos.ne')]; exact hr.2
    · rw [show j = Nat.floor (r * (N : ℝ) / T) from min_eq_right h]
      exact hdiv.symm.trans_le (mul_le_mul_of_nonneg_right (Nat.lt_floor_add_one _).le htn)
  have hsub_Icc := steklov_cell_subset_Icc hT hN_pos hj
  have hdiff_eq : steklovStepFun g T N r - g r =
      ((N : ℝ) / T) • ∫ s in steklovCell T N j, (g s - g r) := by
    rw [steklovStepFun_of_mem g N hr, steklovStepVal_of_pos g hT hN_pos j,
      MeasureTheory.integral_sub (hg.continuousOn.integrableOn_Icc.mono_set hsub_Icc)
        (integrableOn_const (hs := measure_Ioc_lt_top.ne)), smul_sub,
      MeasureTheory.setIntegral_const, volume_real_steklov_cell hT N j, smul_smul,
      show (N : ℝ) / T * (T / (N : ℝ)) = 1 by field_simp [hT.ne', hN_pos.ne'], one_smul]
  have hpt_g : ∀ s ∈ steklovCell T N j, ‖g s - g r‖ ≤ ε := fun s hs ↦ by
    have hba : ((j : ℝ) + 1) * (T / N) - (j : ℝ) * (T / N) = T / (N : ℝ) := by ring
    have hdist : dist s r < η := by
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith [hs.1, hr_cell.2, hstep_lt, hba],
        by linarith [hs.2, hr_cell.1, hstep_lt, hba]⟩
    simpa only [dist_eq_norm] using (hη_spec s (hsub_Icc hs) r hr hdist).le
  rw [hdiff_eq, norm_smul, Real.norm_of_nonneg (div_nonneg (Nat.cast_nonneg N) hT.le)]
  refine (mul_le_mul_of_nonneg_left (MeasureTheory.norm_setIntegral_le_of_norm_le_const (C := ε)
    (measure_Ioc_lt_top (μ := volume)) hpt_g) (by positivity)).trans_eq ?_
  rw [volume_real_steklov_cell hT N j]; field_simp [hT.ne', hN_pos.ne']

/-- The uniform Steklov average step approximations `steklovStepFun v T N` converge to `v` in
$L^1((0, T]; Y)$ as `N → ∞` whenever `0 < T` and `IntegrableOn v (Set.Icc 0 T) volume`. -/
theorem tendsto_integral_norm_steklovStepFun_sub {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] [CompleteSpace Y] {v : ℝ → Y} {T : ℝ} (hT : 0 < T)
    (hv_int : MeasureTheory.IntegrableOn v (Set.Icc 0 T) MeasureTheory.volume) :
    Filter.Tendsto (fun N : ℕ ↦ ∫ s in Set.Ioc 0 T, ‖steklovStepFun v T N s - v s‖)
      Filter.atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  let μ : Measure ℝ := volume.restrict (Set.Ioc 0 T); have : IsFiniteMeasure μ := ⟨by simp [μ]⟩
  have hv_Ioc : Integrable v μ := hv_int.mono_set Set.Ioc_subset_Icc_self
  obtain ⟨g, hg_bound, hg_Ioc⟩ :=
    hv_Ioc.exists_boundedContinuous_integral_sub_le (ε := ε / 4) (by positivity)
  obtain ⟨N₀, hN₀, hN₀_spec⟩ :=
    norm_steklovStepFun_sub_le_of_continuous g.continuous hT (ε := ε / (4 * T)) (by positivity)
  refine ⟨N₀, fun N hN ↦ ?_⟩
  have hN_pos : 0 < N := hN₀.trans_le hN
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (MeasureTheory.integral_nonneg fun _ ↦ norm_nonneg _)]
  let vg : ℝ → Y := fun s ↦ v s - g s
  have hsub_fn : ∀ r : ℝ, steklovStepFun vg T N r =
      steklovStepFun v T N r - steklovStepFun g T N r := fun r ↦ by
    by_cases hr : r ∈ Set.Icc 0 T
    · simp only [steklovStepFun_of_mem _ N hr, steklovStepVal_of_pos _ hT hN_pos]
      have hsub := steklov_cell_subset_Icc (j := steklovGridIndex T N r) hT hN_pos
        (lt_of_le_of_lt (min_le_left _ _) (Nat.sub_lt hN_pos zero_lt_one))
      rw [← smul_sub, ← integral_sub (hv_int.mono_set hsub)
        (g.continuous.continuousOn.integrableOn_Icc.mono_set hsub)]
    · simp [steklovStepFun_of_notMem _ N hr]
  have hint_pt : IntegrableOn (fun s ↦ ‖steklovStepFun v T N s - v s‖) (Set.Ioc 0 T) volume :=
    ((integrableOn_steklovStepFun v hT hN_pos).sub hv_Ioc).norm
  have hint1 : IntegrableOn (fun s ↦ ‖steklovStepFun vg T N s‖) (Set.Ioc 0 T) volume :=
    (integrableOn_steklovStepFun vg hT hN_pos).norm
  have hint2 : IntegrableOn (fun s ↦ ‖steklovStepFun g T N s - g s‖) (Set.Ioc 0 T) volume :=
    ((integrableOn_steklovStepFun g hT hN_pos).sub hg_Ioc).norm
  have hint3 : IntegrableOn (fun s ↦ ‖g s - v s‖) (Set.Ioc 0 T) volume := (hg_Ioc.sub hv_Ioc).norm
  have hint12 : IntegrableOn (fun s ↦ ‖steklovStepFun vg T N s‖ + ‖steklovStepFun g T N s - g s‖)
      (Set.Ioc 0 T) volume := hint1.add hint2
  have hint123 : IntegrableOn (fun s ↦ (‖steklovStepFun vg T N s‖ +
      ‖steklovStepFun g T N s - g s‖) + ‖g s - v s‖) (Set.Ioc 0 T) volume := hint12.add hint3
  have hint_mono := MeasureTheory.setIntegral_mono_on hint_pt hint123 measurableSet_Ioc
      fun s _ ↦ by
    rw [show steklovStepFun v T N s - v s = steklovStepFun vg T N s +
      (steklovStepFun g T N s - g s) + (g s - v s) by rw [hsub_fn s]; abel]
    exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  rw [MeasureTheory.integral_add hint12 hint3,
    MeasureTheory.integral_add hint1 hint2] at hint_mono
  have h1 : ∫ s in Set.Ioc 0 T, ‖steklovStepFun vg T N s‖ ≤ ε / 4 :=
    (integral_norm_steklovStepFun_le hT hN_pos (hv_Ioc.sub hg_Ioc)).trans
      (by simpa [μ, Pi.sub_apply] using hg_bound)
  have h2 : ∫ s in Set.Ioc 0 T, ‖steklovStepFun g T N s - g s‖ ≤ ε / 4 :=
    (MeasureTheory.setIntegral_mono_on hint2 (integrableOn_const (hs := measure_Ioc_lt_top.ne))
      measurableSet_Ioc fun s hs ↦ hN₀_spec N hN s (Set.Ioc_subset_Icc_self hs)).trans_eq
        (by rw [MeasureTheory.setIntegral_const, Real.volume_real_Ioc_of_le hT.le, sub_zero,
          smul_eq_mul]; field_simp [hT.ne'])
  linarith [hint_mono, h1, h2,
    (by simpa only [norm_sub_rev] using hg_bound : ∫ s in Set.Ioc 0 T, ‖g s - v s‖ ≤ ε / 4)]
end Steklov

/-! ### 3. `KatoBallBounds` bundle and `S`-norm contractivity / Duhamel lemmas -/
section KatoBall

/-- Local `S`-ball bundle packaging Kato's hypotheses `(A1)`–`(A4)` and all derived uniform
constants on the closed `S`-ball `{w : Y | ‖S w‖ ≤ R_S}`. -/
structure KatoBallBounds {X Y : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    (ι : Y →L[ℝ] X) (S : Y ≃L[ℝ] X) (A : Y → X →ₗ.[ℝ] X) (A_Y : Y → Y →L[ℝ] X)
    (B : Y → X →L[ℝ] X) (f : Y → Y) (R_S : ℝ) where
  /-- Positivity of the `S`-ball radius `R_S`. -/
  R_S_pos : 0 < R_S
  /-- Enclosing `Y`-ball radius dominating `{w : Y | ‖S w‖ ≤ R_S}`. -/
  R : ℝ
  /-- Positivity of `R`. -/
  R_pos : 0 < R
  /-- Every `w` in `{w : Y | ‖S w‖ ≤ R_S}` satisfies `‖w‖ ≤ R`. -/
  R_spec : ∀ w : Y, ‖S w‖ ≤ R_S → ‖w‖ ≤ R
  /-- Uniform quasi-contractivity exponent `ω ≥ 0` on the `S`-ball. -/
  ω : ℝ
  /-- Nonnegativity of `ω`. -/
  ω_nonneg : 0 ≤ ω
  /-- Frozen-coefficient `(A1)` semigroup generation on `{w : Y | ‖S w‖ ≤ R_S}`. -/
  semigroup_exists : ∀ w : Y, ‖S w‖ ≤ R_S → ∃ T_w : StronglyContinuousSemigroup X,
    T_w.generator = -(A w) ∧ ∀ t : ℝ≥0, ‖T_w t‖ ≤ Real.exp (ω * (t : ℝ))
  /-- Domain inclusion and action identification `(A2)` on `{w : Y | ‖S w‖ ≤ R_S}`. -/
  A_Y_spec : ∀ w y : Y, ‖S w‖ ≤ R_S → ∃ hy : ι y ∈ (A w).domain, A_Y w y = A w ⟨ι y, hy⟩
  /-- `X`-to-`L(Y, X)` Lipschitz constant `C₁ ≥ 0` for `A_Y` on the `S`-ball. -/
  C₁ : ℝ
  /-- Nonnegativity of `C₁`. -/
  C₁_nonneg : 0 ≤ C₁
  /-- Restricted Lipschitz estimate for `A_Y` on `{w : Y | ‖S w‖ ≤ R_S}`. -/
  A_Y_lipschitz : ∀ u v : Y, ‖S u‖ ≤ R_S → ‖S v‖ ≤ R_S → ‖A_Y u - A_Y v‖ ≤ C₁ * ‖ι u - ι v‖
  /-- Uniform operator-norm bound `boundA ≥ 0` for `A_Y` on the `S`-ball. -/
  boundA : ℝ
  /-- Nonnegativity of `boundA`. -/
  boundA_nonneg : 0 ≤ boundA
  /-- Uniform operator-norm estimate `‖A_Y w‖ ≤ boundA` on `{w : Y | ‖S w‖ ≤ R_S}`. -/
  A_Y_norm_le : ∀ w : Y, ‖S w‖ ≤ R_S → ‖A_Y w‖ ≤ boundA
  /-- Domain intertwining condition in `(A3)` on `{w : Y | ‖S w‖ ≤ R_S}`. -/
  intertwined_domain : ∀ w : Y, ‖S w‖ ≤ R_S → ∀ x : X,
    (∃ hy : ι (S.symm x) ∈ (A w).domain, ∃ z : Y, ι z = A w ⟨ι (S.symm x), hy⟩) ↔ x ∈ (A w).domain
  /-- Action intertwining identity in `(A3)` on `{w : Y | ‖S w‖ ≤ R_S}`. -/
  intertwined_apply : ∀ w : Y, ‖S w‖ ≤ R_S →
    ∀ (x : (A w).domain) (hy : ι (S.symm (x : X)) ∈ (A w).domain) (z : Y),
      ι z = A w ⟨ι (S.symm (x : X)), hy⟩ → S z = A w x + B w (x : X)
  /-- `Y`-to-`L(X)` Lipschitz constant `C₂ ≥ 0` for `B` on the `S`-ball. -/
  C₂ : ℝ
  /-- Nonnegativity of `C₂`. -/
  C₂_nonneg : 0 ≤ C₂
  /-- Lipschitz estimate for `B` on `{w : Y | ‖S w‖ ≤ R_S}`. -/
  B_lipschitz : ∀ u v : Y, ‖S u‖ ≤ R_S → ‖S v‖ ≤ R_S → ‖B u - B v‖ ≤ C₂ * ‖u - v‖
  /-- Uniform operator-norm bound `boundB ≥ 0` for `B` on the `S`-ball. -/
  boundB : ℝ
  /-- Nonnegativity of `boundB`. -/
  boundB_nonneg : 0 ≤ boundB
  /-- Uniform operator-norm estimate `‖B w‖ ≤ boundB` on `{w : Y | ‖S w‖ ≤ R_S}`. -/
  B_norm_le : ∀ w : Y, ‖S w‖ ≤ R_S → ‖B w‖ ≤ boundB
  /-- `X`-Lipschitz constant `C₃ ≥ 0` for `ι ∘ f` on the `S`-ball. -/
  C₃ : ℝ
  /-- Nonnegativity of `C₃`. -/
  C₃_nonneg : 0 ≤ C₃
  /-- `X`-Lipschitz estimate for `ι ∘ f` on `{w : Y | ‖S w‖ ≤ R_S}`. -/
  map_f_lipschitz : ∀ u v : Y, ‖S u‖ ≤ R_S → ‖S v‖ ≤ R_S → ‖ι (f u) - ι (f v)‖ ≤ C₃ * ‖ι u - ι v‖
  /-- `Y`-Lipschitz constant `C₄ ≥ 0` for `f` on the `S`-ball. -/
  C₄ : ℝ
  /-- Nonnegativity of `C₄`. -/
  C₄_nonneg : 0 ≤ C₄
  /-- `Y`-Lipschitz estimate for `f` on `{w : Y | ‖S w‖ ≤ R_S}`. -/
  f_lipschitz : ∀ u v : Y, ‖S u‖ ≤ R_S → ‖S v‖ ≤ R_S → ‖f u - f v‖ ≤ C₄ * ‖u - v‖
  /-- Uniform `Y`-norm bound `boundF ≥ 0` for `f` on the `S`-ball. -/
  boundF : ℝ
  /-- Nonnegativity of `boundF`. -/
  boundF_nonneg : 0 ≤ boundF
  /-- Uniform `Y`-norm estimate `‖f w‖ ≤ boundF` on `{w : Y | ‖S w‖ ≤ R_S}`. -/
  f_norm_le : ∀ w : Y, ‖S w‖ ≤ R_S → ‖f w‖ ≤ boundF

namespace KatoBallBounds
variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

private lemma norm_le_add_of_lip {E : Type*} [NormedAddCommGroup E] {x x₀ : E} {c r R : ℝ}
    (hc : 0 ≤ c) (hlip : ‖x - x₀‖ ≤ c * r) (hr : r ≤ R) : ‖x‖ ≤ ‖x₀‖ + c * R :=
  (by simpa only [add_sub_cancel] using norm_add_le x₀ (x - x₀) : ‖x‖ ≤ ‖x₀‖ + ‖x - x₀‖).trans
    (add_le_add le_rfl (hlip.trans (mul_le_mul_of_nonneg_left hr hc)))

/-- Constructs a `KatoBallBounds` bundle on any `S`-ball of radius `R_S > 0` from Kato's global
hypotheses `(A1)`–`(A4)`. -/
def ofHypotheses {ι : Y →L[ℝ] X} {S : Y ≃L[ℝ] X} {A : Y → X →ₗ.[ℝ] X}
    {A_Y : Y → Y →L[ℝ] X} {B : Y → X →L[ℝ] X} {f : Y → Y} {R_S : ℝ}
    (hA1 : IsQuasiMAccretiveOnBalls A) (hA2 : IsRestrictedLipschitz ι A A_Y)
    (hA3 : IsIntertwinedCommutator ι S A B) (hA4 : IsBiscaleLipschitz ι f)
    (hRS : 0 < R_S) : KatoBallBounds ι S A A_Y B f R_S :=
  let R : ℝ := max (‖(S.symm : X →L[ℝ] Y)‖ * R_S) 1
  have hR_pos : 0 < R := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hR_spec : ∀ w : Y, ‖S w‖ ≤ R_S → ‖w‖ ≤ R := fun w hw ↦ by
    rw [← S.symm_apply_apply w]; exact (((S.symm : X →L[ℝ] Y).le_opNorm _).trans
      (mul_le_mul_of_nonneg_left hw (norm_nonneg _))).trans (le_max_left _ _)
  have h0_le : ‖(0 : Y)‖ ≤ R := by simpa only [norm_zero] using hR_pos.le
  let h1 := hA1 R hR_pos; let h2 := hA2.2 R hR_pos; let h3 := hA3.2.2 R hR_pos
  let h4x := hA4.1 R hR_pos; let h4y := hA4.2 R hR_pos
  { R_S_pos := hRS, R, R_pos := hR_pos, R_spec := hR_spec
    ω := h1.choose, ω_nonneg := h1.choose_spec.1
    semigroup_exists := fun w hw ↦ h1.choose_spec.2 w (hR_spec w hw)
    A_Y_spec := fun w y _ ↦ hA2.1 w y, C₁ := h2.choose, C₁_nonneg := h2.choose_spec.1
    A_Y_lipschitz := fun u v hu hv ↦ h2.choose_spec.2 u v (hR_spec u hu) (hR_spec v hv)
    boundA := ‖A_Y 0‖ + h2.choose * (‖ι‖ * R)
    boundA_nonneg := by have := h2.choose_spec.1; positivity
    A_Y_norm_le := fun w hw ↦ norm_le_add_of_lip h2.choose_spec.1
      (by simpa only [map_zero, sub_zero] using h2.choose_spec.2 w 0 (hR_spec w hw) h0_le)
      ((ι.le_opNorm w).trans (mul_le_mul_of_nonneg_left (hR_spec w hw) (norm_nonneg _)))
    intertwined_domain := fun w _ x ↦ hA3.1 w x
    intertwined_apply := fun w _ x hy z hz ↦ hA3.2.1 w x hy z hz
    C₂ := h3.choose, C₂_nonneg := h3.choose_spec.1
    B_lipschitz := fun u v hu hv ↦ h3.choose_spec.2 u v (hR_spec u hu) (hR_spec v hv)
    boundB := ‖B 0‖ + h3.choose * R, boundB_nonneg := by have := h3.choose_spec.1; positivity
    B_norm_le := fun w hw ↦ norm_le_add_of_lip h3.choose_spec.1
      (by simpa only [sub_zero] using h3.choose_spec.2 w 0 (hR_spec w hw) h0_le) (hR_spec w hw)
    C₃ := h4x.choose, C₃_nonneg := h4x.choose_spec.1
    map_f_lipschitz := fun u v hu hv ↦ h4x.choose_spec.2 u v (hR_spec u hu) (hR_spec v hv)
    C₄ := h4y.choose, C₄_nonneg := h4y.choose_spec.1
    f_lipschitz := fun u v hu hv ↦ h4y.choose_spec.2 u v (hR_spec u hu) (hR_spec v hv)
    boundF := ‖f 0‖ + h4y.choose * R, boundF_nonneg := by have := h4y.choose_spec.1; positivity
    f_norm_le := fun w hw ↦ norm_le_add_of_lip h4y.choose_spec.1
      (by simpa only [sub_zero] using h4y.choose_spec.2 w 0 (hR_spec w hw) h0_le) (hR_spec w hw) }

variable {ι : Y →L[ℝ] X} {S : Y ≃L[ℝ] X} {A : Y → X →ₗ.[ℝ] X} {A_Y : Y → Y →L[ℝ] X}
  {B : Y → X →L[ℝ] X} {f : Y → Y} {R_S : ℝ}

/-- The frozen-coefficient $C_0$-semigroup on `X` generated by `-(A w)` for `‖S w‖ ≤ R_S`. -/
def semigroupX (d : KatoBallBounds ι S A A_Y B f R_S) {w : Y} (hw : ‖S w‖ ≤ R_S) :
    StronglyContinuousSemigroup X := (d.semigroup_exists w hw).choose

/-- The infinitesimal generator of `d.semigroupX hw` is `-(A w)`. -/
theorem semigroupX_generator (d : KatoBallBounds ι S A A_Y B f R_S)
    {w : Y} (hw : ‖S w‖ ≤ R_S) :
    (d.semigroupX hw).generator = -(A w) := (d.semigroup_exists w hw).choose_spec.1

/-- Uniform quasi-contractive growth bound on `X` for `d.semigroupX hw`. -/
theorem norm_semigroupX_le (d : KatoBallBounds ι S A A_Y B f R_S) {w : Y} (hw : ‖S w‖ ≤ R_S)
    (t : ℝ≥0) : ‖d.semigroupX hw t‖ ≤ Real.exp (d.ω * (t : ℝ)) :=
  (d.semigroup_exists w hw).choose_spec.2 t

/-- Real-time quasi-contractive growth bound on `X` for `(d.semigroupX hw).realOperator`. -/
theorem norm_semigroupX_realOperator_le (d : KatoBallBounds ι S A A_Y B f R_S) {w : Y}
    (hw : ‖S w‖ ≤ R_S) {t : ℝ} (ht : 0 ≤ t) :
    ‖(d.semigroupX hw).realOperator t‖ ≤ Real.exp (d.ω * t) := by
  rw [StronglyContinuousSemigroup.realOperator_def]
  simpa only [Real.coe_toNNReal t ht] using d.norm_semigroupX_le hw t.toNNReal

private lemma isIntertwinedCommutator_const (d : KatoBallBounds ι S A A_Y B f R_S) {w : Y}
    (hw : ‖S w‖ ≤ R_S) : IsIntertwinedCommutator ι S (fun _ : Y ↦ A w) (fun _ : Y ↦ B w) :=
  ⟨fun _ x ↦ d.intertwined_domain w hw x, fun _ x hy z hz ↦ d.intertwined_apply w hw x hy z hz,
    fun _ _ ↦ ⟨0, le_rfl, fun _ _ _ _ ↦ by simp⟩⟩

private lemma exists_admissible_semigroupX (d : KatoBallBounds ι S A A_Y B f R_S)
    (hι : Function.Injective ι) {w : Y} (hw : ‖S w‖ ≤ R_S) :
    ∃ hadm : IsAdmissibleSubspace (d.semigroupX hw) ι,
      (admissibleSemigroup hadm).generator = -partInSubspace (A w) ι hι :=
  isAdmissibleSubspace_of_kato_hypotheses hι
    (d.isIntertwinedCommutator_const hw) w (d.semigroupX_generator hw)

/-- Restricted $C_0$-semigroup on `Y` obtained by admissibility of `(Y, ι)` for `semigroupX`. -/
def semigroupY (d : KatoBallBounds ι S A A_Y B f R_S) (hι : Function.Injective ι) {w : Y}
    (hw : ‖S w‖ ≤ R_S) : StronglyContinuousSemigroup Y :=
  admissibleSemigroup (d.exists_admissible_semigroupX hι hw).choose

/-- The infinitesimal generator of `d.semigroupY hι hw` is `-partInSubspace (A w) ι hι`. -/
theorem semigroupY_generator (d : KatoBallBounds ι S A A_Y B f R_S) (hι : Function.Injective ι)
    {w : Y} (hw : ‖S w‖ ≤ R_S) :
    (d.semigroupY hι hw).generator = -partInSubspace (A w) ι hι :=
  (d.exists_admissible_semigroupX hι hw).choose_spec

/-- Intertwining identity `ι (d.semigroupY hι hw t y) = d.semigroupX hw t (ι y)` at `t : ℝ≥0`. -/
@[simp] theorem map_semigroupY_apply (d : KatoBallBounds ι S A A_Y B f R_S)
    (hι : Function.Injective ι) {w : Y} (hw : ‖S w‖ ≤ R_S) (t : ℝ≥0) (y : Y) :
    ι (d.semigroupY hι hw t y) = d.semigroupX hw t (ι y) :=
  map_admissibleSemigroup_apply (d.exists_admissible_semigroupX hι hw).choose t y

/-- Real-time intertwining identity for `d.semigroupY hι hw`. -/
@[simp] theorem map_semigroupY_realOperator_apply (d : KatoBallBounds ι S A A_Y B f R_S)
    (hι : Function.Injective ι) {w : Y} (hw : ‖S w‖ ≤ R_S) (t : ℝ) (y : Y) :
    ι ((d.semigroupY hι hw).realOperator t y) = (d.semigroupX hw).realOperator t (ι y) :=
  map_admissibleSemigroup_realOperator_apply (d.exists_admissible_semigroupX hι hw).choose t y

private lemma conj_semigroupX_generator_eq_vadd (d : KatoBallBounds ι S A A_Y B f R_S)
    (hι : Function.Injective ι) {w : Y} (hw : ‖S w‖ ≤ R_S) :
    conjByEquiv S (partInSubspace (d.semigroupX hw).generator ι hι) =
      ((-B w : X →L[ℝ] X) : X →ₗ[ℝ] X) +ᵥ (d.semigroupX hw).generator := by
  have hconj :=
    ((isIntertwinedCommutator_iff_conjByEquiv hι).mp (d.isIntertwinedCommutator_const hw)).1 w
  rw [d.semigroupX_generator hw, partInSubspace_neg, conjByEquiv_neg, hconj]
  exact LinearPMap.ext (by ext x; simp) fun x _ _ ↦ by
    simp only [LinearPMap.neg_apply, LinearPMap.vadd_apply, ContinuousLinearMap.toLinearMap_neg,
      LinearMap.neg_apply, neg_add_rev]; abel

/-- Exponential `S`-norm growth `‖S (d.semigroupY hι hw t y)‖ ≤ exp ((ω + boundB) * t) * ‖S y‖`. -/
theorem norm_S_semigroupY_apply_le (d : KatoBallBounds ι S A A_Y B f R_S)
    (hι : Function.Injective ι) {w : Y} (hw : ‖S w‖ ≤ R_S) (t : ℝ≥0) (y : Y) :
    ‖S (d.semigroupY hι hw t y)‖ ≤ Real.exp ((d.ω + d.boundB) * (t : ℝ)) * ‖S y‖ := by
  obtain ⟨hadm, hbound⟩ := isAdmissibleSubspace_of_quasiContractive_of_conjByEquiv_eq_vadd
    (d.semigroupX hw) (d.norm_semigroupX_le hw) hι S (d.conj_semigroupX_generator_eq_vadd hι hw)
  rw [admissibleSemigroup_eq_of_intertwine hadm hι (d.map_semigroupY_apply hι hw)] at hbound
  rw [show S (d.semigroupY hι hw t y) = ((d.semigroupY hι hw).similar S) t (S y) by
    rw [StronglyContinuousSemigroup.similar_apply_apply, S.symm_apply_apply]]
  refine (ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  simpa only [StronglyContinuousSemigroup.realOperator_coe, one_mul] using
    (hbound.mono_omega (by linarith [norm_neg (B w), d.B_norm_le w hw])).bound (t : ℝ)
      t.coe_nonneg

/-- Real-time exponential `S`-norm growth estimate for `(d.semigroupY hι hw).realOperator`. -/
theorem norm_S_semigroupY_realOperator_apply_le (d : KatoBallBounds ι S A A_Y B f R_S)
    (hι : Function.Injective ι) {w : Y} (hw : ‖S w‖ ≤ R_S) {t : ℝ} (ht : 0 ≤ t) (y : Y) :
    ‖S ((d.semigroupY hι hw).realOperator t y)‖ ≤
      Real.exp ((d.ω + d.boundB) * t) * ‖S y‖ := by
  rw [StronglyContinuousSemigroup.realOperator_def]
  simpa only [Real.coe_toNNReal t ht] using d.norm_S_semigroupY_apply_le hι hw t.toNNReal y

/-- **Commutator Duhamel identity** for `S ((d.semigroupY hι hw).realOperator t y)`. -/
theorem S_semigroupY_apply_eq_duhamel (d : KatoBallBounds ι S A A_Y B f R_S)
    (hι : Function.Injective ι) {w : Y} (hw : ‖S w‖ ≤ R_S) {t : ℝ} (ht : 0 ≤ t) (y : Y) :
    S ((d.semigroupY hι hw).realOperator t y) = (d.semigroupX hw).realOperator t (S y) -
      ∫ s in Set.Ioc 0 t, (d.semigroupX hw).realOperator (t - s)
        (B w (S ((d.semigroupY hι hw).realOperator s y))) := by
  have hgen : ((d.semigroupY hι hw).similar S).generator =
      ((-B w : X →L[ℝ] X) : X →ₗ[ℝ] X) +ᵥ (d.semigroupX hw).generator := by
    have h := d.conj_semigroupX_generator_eq_vadd hι hw
    rw [d.semigroupX_generator hw, partInSubspace_neg, conjByEquiv_neg,
      ← d.semigroupX_generator hw] at h
    rwa [similar_generator, d.semigroupY_generator hι hw, conjByEquiv_neg]
  have hsim_eval : ∀ r : ℝ, ((d.semigroupY hι hw).similar S).realOperator r (S y) =
      S ((d.semigroupY hι hw).realOperator r y) := fun r ↦ by
    simp [StronglyContinuousSemigroup.realOperator_def,
      StronglyContinuousSemigroup.similar_apply_apply]
  have hduh :=
    StronglyContinuousSemigroup.realOperator_eq_duhamel_of_generator_eq_vadd hgen (S y) ht
  rw [StronglyContinuousSemigroup.duhamel_apply, hsim_eval t,
    show (∫ s in Set.Ioc 0 t, (d.semigroupX hw).realOperator (t - s)
        ((-B w) (((d.semigroupY hι hw).similar S).realOperator s (S y)))) =
      -∫ s in Set.Ioc 0 t, (d.semigroupX hw).realOperator (t - s)
        (B w (S ((d.semigroupY hι hw).realOperator s y))) by
      rw [← integral_neg]; exact setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ by
        rw [hsim_eval s, neg_apply, map_neg], ← sub_eq_add_neg] at hduh
  exact hduh

end KatoBallBounds
end KatoBall
end PaperLib.QuasilinearEvolution
end
