module

public import PaperLib.Analysis.LectureErgodicTransformations.Mixing

import TauCeti.Dynamics.Ergodic.MeasurePreserving
import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreserving.Equiv

/-!
# Dense-Subspace Koopman Mixing Criteria and Mod-0 Measure-Theoretic Isomorphism

This module extends `PaperLib.Analysis.LectureErgodicTransformations.Mixing` in three directions:

1. **Real and complex `L²` Koopman characterization of strong mixing**:
   for any `[RCLike 𝕜]` (in particular `𝕜 = ℝ` and `𝕜 = ℂ`), strong mixing of a measure-preserving
   transformation `T` on a finite measure space `(X, μ)` is equivalent to asymptotic decorrelation
   `⟪(Lp.compMeasurePreserving T hT)^[n] u, v⟫_𝕜 * (μ.real Set.univ : 𝕜) →
   starRingEnd 𝕜 (∫ x, u x ∂μ) * (∫ x, v x ∂μ)` for all `u, v : Lp 𝕜 2 μ`, together with probability
   and `MemLp` integral specializations.
2. **Dense-subset, dense-subspace, and spanning-set Koopman criteria** (Einsiedler–Ward, Ch. 2):
   because the Koopman operator is a linear isometry on `Lp 𝕜 2 μ`, strong mixing holds if and only
   if the Koopman inner-product limit holds on a dense subset `D ⊆ Lp 𝕜 2 μ`, on a dense submodule
   `W` (`W.topologicalClosure = ⊤`), or on any generating family `S` whose linear span is dense
   (`(Submodule.span 𝕜 S).topologicalClosure = ⊤`).
3. **Almost-everywhere factor descent and mod-0 measure-theoretic isomorphism**:
   ergodicity, weak mixing, and strong mixing descend along any measure-preserving map satisfying
   almost-everywhere semiconjugacy `φ ∘ T =ᵐ[μ] S ∘ φ`. We define canonical mod-0
   measure-theoretic isomorphism `MeasureTheory.IsMeasurablyIsomorphic` via almost-everywhere
   inverse measure-preserving maps, prove that it is an equivalence relation preserving ergodicity,
   weak mixing, and strong mixing, and bridge it to both global almost-everywhere equivariant
   measurable equivalences and full-measure invariant subset isomorphisms.

## Main declarations

- `MeasureTheory.MeasurePreserving.isStronglyMixing_iff_tendsto_inner_compMeasurePreserving_rclike`
  and its probability and complex specializations (`isStronglyMixing_prob_iff_tendsto_inner_rclike`,
  `isStronglyMixing_prob_iff_tendsto_inner_complex`,
  `isStronglyMixing_prob_iff_tendsto_integral_mul_complex`, and
  `isStronglyMixing_iff_tendsto_integral_mul_comp_iterate_complex`).
- `MeasureTheory.MeasurePreserving.isStronglyMixing_iff_dense_tendsto_inner`,
  `MeasureTheory.MeasurePreserving.isStronglyMixing_prob_iff_dense_tendsto_inner`,
  `MeasureTheory.MeasurePreserving.isStronglyMixing_iff_exists_dense_tendsto_inner`,
  `MeasureTheory.MeasurePreserving.isStronglyMixing_prob_iff_exists_dense_tendsto_inner`,
  `MeasureTheory.MeasurePreserving.isStronglyMixing_iff_submodule_tendsto_inner`,
  `MeasureTheory.MeasurePreserving.isStronglyMixing_prob_iff_submodule_tendsto_inner`,
  `MeasureTheory.MeasurePreserving.isStronglyMixing_iff_span_tendsto_inner`,
  `MeasureTheory.MeasurePreserving.isStronglyMixing_prob_iff_span_tendsto_inner`.
- `MeasureTheory.MeasurePreserving.ae_semiconj_iterate`,
  `MeasureTheory.MeasurePreserving.ergodic_of_ae_semiconj`,
  `MeasureTheory.MeasurePreserving.isWeaklyMixing_of_ae_semiconj`,
  `MeasureTheory.MeasurePreserving.isStronglyMixing_of_ae_semiconj`.
- `MeasureTheory.IsMeasurablyIsomorphic`, `MeasureTheory.isMeasurablyIsomorphic_def`,
  `MeasureTheory.isMeasurablyIsomorphic_iff`, `MeasureTheory.IsMeasurablyIsomorphic.refl`,
  `MeasureTheory.IsMeasurablyIsomorphic.symm`, `MeasureTheory.IsMeasurablyIsomorphic.trans`,
  `MeasureTheory.IsMeasurablyIsomorphic.of_ae_inv_pair`,
  `MeasureTheory.IsMeasurablyIsomorphic.of_measurableEquiv`,
  `MeasureTheory.IsMeasurablyIsomorphic.of_measurableEquiv_fullMeasure`,
  `MeasureTheory.IsMeasurablyIsomorphic.ergodic_iff`,
  `MeasureTheory.IsMeasurablyIsomorphic.isWeaklyMixing_iff`,
  `MeasureTheory.IsMeasurablyIsomorphic.isStronglyMixing_iff`,
  `MeasureTheory.IsStronglyMixing.of_measurableEquiv_fullMeasure`.
- `MeasureTheory.exists_nontrivial_isMeasurablyIsomorphic`,
  `MeasureTheory.exists_nontrivial_not_isMeasurablyIsomorphic`.

## References

* E. Daviaud, *Hausdorff dimension OF dynamical Dophantine approximation associated with ergodic
  mixing systems*, arXiv:2502.13051 (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter Function Set
open scoped ENNReal ComplexConjugate InnerProductSpace Topology

namespace MeasureTheory

/-! ### 1. Closedness and `[RCLike 𝕜]` Koopman characterization of strong mixing -/

section KoopmanRCLike

variable {𝕜 : Type*} [RCLike 𝕜]
variable {X : Type*} [MeasurableSpace X] {T : X → X} {μ : Measure X} [IsFiniteMeasure μ]

private lemma isClosed_setOf_tendsto_addMonoidHom_rclike {E : Type*} [SeminormedAddCommGroup E]
    (Φ : ℕ → E →+ 𝕜) (L : E →+ 𝕜) {K : ℝ} (hK : 0 ≤ K)
    (hΦ : ∀ n x, ‖Φ n x‖ ≤ K * ‖x‖) (hL : ∀ x, ‖L x‖ ≤ K * ‖x‖) :
    IsClosed {x : E | Tendsto (fun n ↦ Φ n x) atTop (𝓝 (L x))} := by
  rw [← closure_subset_iff_isClosed]
  intro x hx
  rw [Set.mem_ofPred_eq, Metric.tendsto_atTop]
  intro ε hε
  let M : ℝ := 2 * K + 1
  have hM : 0 < M := by positivity
  obtain ⟨y, hy_mem, hy_dist⟩ := Metric.mem_closure_iff.mp hx ((ε / 2) / M) (by positivity)
  rw [dist_eq_norm] at hy_dist
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hy_mem (ε / 2) (half_pos hε)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hdiff_Φ : ‖Φ n x - Φ n y‖ ≤ K * ‖x - y‖ := by
    simpa only [map_sub] using hΦ n (x - y)
  have hdiff_L : ‖L x - L y‖ ≤ K * ‖x - y‖ := by
    simpa only [map_sub] using hL (x - y)
  have herr : ‖(Φ n x - L x) - (Φ n y - L y)‖ < ε / 2 := by
    have hsplit : (Φ n x - L x) - (Φ n y - L y) = (Φ n x - Φ n y) - (L x - L y) := by ring
    have htri := norm_sub_le (Φ n x - Φ n y) (L x - L y)
    have hM_mul : M * ‖x - y‖ < ε / 2 := by
      calc
        M * ‖x - y‖ < M * ((ε / 2) / M) := mul_lt_mul_of_pos_left hy_dist hM
        _ = ε / 2 := mul_div_cancel₀ _ hM.ne'
    have h2K : 2 * K * ‖x - y‖ ≤ M * ‖x - y‖ :=
      mul_le_mul_of_nonneg_right (by dsimp [M]; linarith) (norm_nonneg _)
    rw [hsplit]
    linarith
  have hyn : ‖Φ n y - L y‖ < ε / 2 := by simpa only [dist_eq_norm] using hN n hn
  rw [dist_eq_norm]
  have htri := norm_add_le ((Φ n x - L x) - (Φ n y - L y)) (Φ n y - L y)
  rw [sub_add_cancel] at htri
  linarith

private lemma norm_integral_Lp_le (w : Lp 𝕜 2 μ) :
    ‖∫ x, w x ∂μ‖ ≤
      ‖indicatorConstLp 2 MeasurableSet.univ (measure_ne_top μ Set.univ) (1 : 𝕜)‖ * ‖w‖ := by
  have heq : ∫ x, w x ∂μ =
      ⟪indicatorConstLp 2 MeasurableSet.univ (measure_ne_top μ Set.univ) (1 : 𝕜), w⟫_𝕜 := by
    rw [L2.inner_indicatorConstLp_one MeasurableSet.univ (measure_ne_top μ Set.univ) w,
      Measure.restrict_univ]
  rw [heq]
  exact norm_inner_le_norm _ _

private lemma compMeasurePreserving_indicatorConstLp_rclike (hT : MeasurePreserving T μ μ)
    {A : Set X} (hA : MeasurableSet A) (hμA : μ A ≠ ∞) (c : 𝕜) :
    Lp.compMeasurePreserving T hT (indicatorConstLp 2 hA hμA c) =
      indicatorConstLp 2 (hT.measurable hA) (measure_ne_top μ (T ⁻¹' A)) c := by
  have h1 := Lp.coeFn_compMeasurePreserving (indicatorConstLp 2 hA hμA c) hT
  have h2 := hT.quasiMeasurePreserving.ae_eq_comp
    (indicatorConstLp_coeFn (p := 2) (μ := μ) (s := A) (hs := hA) (hμs := hμA) (c := c))
  have h3 := indicatorConstLp_coeFn (p := 2) (μ := μ) (s := T ⁻¹' A)
    (hs := hT.measurable hA) (hμs := measure_ne_top μ (T ⁻¹' A)) (c := c)
  exact Lp.ext_iff.mpr (h1.trans (h2.trans h3.symm))

private lemma integral_Lp_add (w₁ w₂ : Lp 𝕜 2 μ) :
    ∫ x, (w₁ + w₂) x ∂μ = (∫ x, w₁ x ∂μ) + ∫ x, w₂ x ∂μ := by
  rw [integral_congr_ae (Lp.coeFn_add w₁ w₂),
    integral_add' ((Lp.memLp w₁).integrable one_le_two) ((Lp.memLp w₂).integrable one_le_two)]

omit [IsFiniteMeasure μ] in
private lemma integral_Lp_smul (c : 𝕜) (w : Lp 𝕜 2 μ) :
    ∫ x, (c • w) x ∂μ = c * ∫ x, w x ∂μ := by
  rw [integral_congr_ae (Lp.coeFn_smul c w)]
  simpa only [Pi.smul_apply, smul_eq_mul] using integral_const_mul c (fun x ↦ w x)

omit [IsFiniteMeasure μ] in
private lemma integral_Lp_zero :
    ∫ x, (0 : Lp 𝕜 2 μ) x ∂μ = 0 := by
  rw [integral_congr_ae (Lp.coeFn_zero 𝕜 2 μ), Pi.zero_def, integral_zero]

private lemma isClosed_setOf_tendsto_inner_right (hT : MeasurePreserving T μ μ) (u : Lp 𝕜 2 μ) :
    IsClosed {v : Lp 𝕜 2 μ |
      Tendsto (fun n : ℕ ↦ ⟪(Lp.compMeasurePreserving T hT)^[n] u, v⟫_𝕜 * (μ.real Set.univ : 𝕜))
        atTop (𝓝 (starRingEnd 𝕜 (∫ x, u x ∂μ) * ∫ x, v x ∂μ))} := by
  let oneUniv : Lp 𝕜 2 μ :=
    indicatorConstLp 2 MeasurableSet.univ (measure_ne_top μ Set.univ) (1 : 𝕜)
  let Φ : ℕ → Lp 𝕜 2 μ →+ 𝕜 := fun n ↦
    { toFun := fun v ↦ ⟪(Lp.compMeasurePreserving T hT)^[n] u, v⟫_𝕜 * (μ.real Set.univ : 𝕜)
      map_zero' := by simp
      map_add' := fun v₁ v₂ ↦ by rw [inner_add_right, add_mul] }
  let L : Lp 𝕜 2 μ →+ 𝕜 :=
    { toFun := fun v ↦ starRingEnd 𝕜 (∫ x, u x ∂μ) * ∫ x, v x ∂μ
      map_zero' := by rw [integral_Lp_zero, mul_zero]
      map_add' := fun v₁ v₂ ↦ by rw [integral_Lp_add, mul_add] }
  refine isClosed_setOf_tendsto_addMonoidHom_rclike Φ L
    (K := ‖u‖ * μ.real Set.univ + ‖∫ x, u x ∂μ‖ * ‖oneUniv‖) (by positivity)
    (fun n v ↦ ?_) (fun v ↦ ?_)
  · have hnorm : ‖(Lp.compMeasurePreserving T hT)^[n] u‖ = ‖u‖ := by
      rw [Lp.compMeasurePreserving_iterate hT n, Lp.norm_compMeasurePreserving]
    have h1 : ‖Φ n v‖ ≤ (‖u‖ * μ.real Set.univ) * ‖v‖ := by
      dsimp [Φ]
      rw [norm_mul, RCLike.norm_ofReal, abs_of_nonneg measureReal_nonneg,
        show (‖u‖ * μ.real Set.univ) * ‖v‖ = (‖u‖ * ‖v‖) * μ.real Set.univ by ring, ← hnorm]
      exact mul_le_mul_of_nonneg_right (norm_inner_le_norm _ _) measureReal_nonneg
    exact h1.trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (mul_nonneg (norm_nonneg _) (norm_nonneg _))) (norm_nonneg v))
  · have h1 : ‖L v‖ ≤ (‖∫ x, u x ∂μ‖ * ‖oneUniv‖) * ‖v‖ := by
      dsimp [L]
      rw [norm_mul, RCLike.norm_conj, mul_assoc]
      exact mul_le_mul_of_nonneg_left (norm_integral_Lp_le v) (norm_nonneg _)
    exact h1.trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left (mul_nonneg (norm_nonneg _) measureReal_nonneg)) (norm_nonneg v))

private lemma isClosed_setOf_tendsto_inner_left (hT : MeasurePreserving T μ μ) (v : Lp 𝕜 2 μ) :
    IsClosed {u : Lp 𝕜 2 μ |
      Tendsto (fun n : ℕ ↦ ⟪(Lp.compMeasurePreserving T hT)^[n] u, v⟫_𝕜 * (μ.real Set.univ : 𝕜))
        atTop (𝓝 (starRingEnd 𝕜 (∫ x, u x ∂μ) * ∫ x, v x ∂μ))} := by
  let oneUniv : Lp 𝕜 2 μ :=
    indicatorConstLp 2 MeasurableSet.univ (measure_ne_top μ Set.univ) (1 : 𝕜)
  let Φ : ℕ → Lp 𝕜 2 μ →+ 𝕜 := fun n ↦
    { toFun := fun u ↦ ⟪(Lp.compMeasurePreserving T hT)^[n] u, v⟫_𝕜 * (μ.real Set.univ : 𝕜)
      map_zero' := by rw [Lp.compMeasurePreserving_iterate hT n]; simp
      map_add' := fun u₁ u₂ ↦ by
        rw [Lp.compMeasurePreserving_iterate hT n, map_add, inner_add_left, add_mul] }
  let L : Lp 𝕜 2 μ →+ 𝕜 :=
    { toFun := fun u ↦ starRingEnd 𝕜 (∫ x, u x ∂μ) * ∫ x, v x ∂μ
      map_zero' := by rw [integral_Lp_zero, map_zero, zero_mul]
      map_add' := fun u₁ u₂ ↦ by rw [integral_Lp_add, map_add, add_mul] }
  refine isClosed_setOf_tendsto_addMonoidHom_rclike Φ L
    (K := ‖v‖ * μ.real Set.univ + ‖oneUniv‖ * ‖∫ x, v x ∂μ‖) (by positivity)
    (fun n u ↦ ?_) (fun u ↦ ?_)
  · have hnorm : ‖(Lp.compMeasurePreserving T hT)^[n] u‖ = ‖u‖ := by
      rw [Lp.compMeasurePreserving_iterate hT n, Lp.norm_compMeasurePreserving]
    have h1 : ‖Φ n u‖ ≤ (‖v‖ * μ.real Set.univ) * ‖u‖ := by
      dsimp [Φ]
      rw [norm_mul, RCLike.norm_ofReal, abs_of_nonneg measureReal_nonneg,
        show (‖v‖ * μ.real Set.univ) * ‖u‖ = (‖u‖ * ‖v‖) * μ.real Set.univ by ring, ← hnorm]
      exact mul_le_mul_of_nonneg_right (norm_inner_le_norm _ _) measureReal_nonneg
    exact h1.trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (mul_nonneg (norm_nonneg _) (norm_nonneg _))) (norm_nonneg u))
  · have h1 : ‖L u‖ ≤ (‖oneUniv‖ * ‖∫ x, v x ∂μ‖) * ‖u‖ := by
      dsimp [L]
      rw [norm_mul, RCLike.norm_conj,
        show (‖oneUniv‖ * ‖∫ x, v x ∂μ‖) * ‖u‖ = (‖oneUniv‖ * ‖u‖) * ‖∫ x, v x ∂μ‖ by ring]
      exact mul_le_mul_of_nonneg_right (norm_integral_Lp_le u) (norm_nonneg _)
    exact h1.trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left (mul_nonneg (norm_nonneg _) measureReal_nonneg)) (norm_nonneg u))

private def tendstoInnerRightSubmodule (hT : MeasurePreserving T μ μ) (u : Lp 𝕜 2 μ) :
    Submodule 𝕜 (Lp 𝕜 2 μ) where
  carrier := {v : Lp 𝕜 2 μ |
    Tendsto (fun n : ℕ ↦ ⟪(Lp.compMeasurePreserving T hT)^[n] u, v⟫_𝕜 * (μ.real Set.univ : 𝕜))
      atTop (𝓝 (starRingEnd 𝕜 (∫ x, u x ∂μ) * ∫ x, v x ∂μ))}
  zero_mem' := by
    simp only [Set.mem_ofPred_eq, inner_zero_right, zero_mul, integral_Lp_zero, mul_zero]
    exact tendsto_const_nhds
  add_mem' := fun {v₁ v₂} hv₁ hv₂ ↦ by
    simp only [Set.mem_ofPred_eq, inner_add_right, add_mul, integral_Lp_add, mul_add]
    exact hv₁.add hv₂
  smul_mem' := fun c {v} hv ↦ by
    simp only [Set.mem_ofPred_eq, inner_smul_right, integral_Lp_smul]
    have hmul : Tendsto
        (fun n : ℕ ↦ c * (⟪(Lp.compMeasurePreserving T hT)^[n] u, v⟫_𝕜 * (μ.real Set.univ : 𝕜)))
        atTop (𝓝 (c * (starRingEnd 𝕜 (∫ x, u x ∂μ) * ∫ x, v x ∂μ))) :=
      hv.const_mul c
    have hcongr := hmul.congr fun n ↦ (mul_assoc c _ _).symm
    rwa [show c * (starRingEnd 𝕜 (∫ x, u x ∂μ) * ∫ x, v x ∂μ) =
      starRingEnd 𝕜 (∫ x, u x ∂μ) * (c * ∫ x, v x ∂μ) by ring] at hcongr

private def tendstoInnerLeftSubmodule (hT : MeasurePreserving T μ μ) (v : Lp 𝕜 2 μ) :
    Submodule 𝕜 (Lp 𝕜 2 μ) where
  carrier := {u : Lp 𝕜 2 μ |
    Tendsto (fun n : ℕ ↦ ⟪(Lp.compMeasurePreserving T hT)^[n] u, v⟫_𝕜 * (μ.real Set.univ : 𝕜))
      atTop (𝓝 (starRingEnd 𝕜 (∫ x, u x ∂μ) * ∫ x, v x ∂μ))}
  zero_mem' := by
    simp only [Set.mem_ofPred_eq, integral_Lp_zero, map_zero, zero_mul]
    have h0 : ∀ n : ℕ, ⟪(Lp.compMeasurePreserving T hT)^[n] (0 : Lp 𝕜 2 μ), v⟫_𝕜 *
        (μ.real Set.univ : 𝕜) = 0 := fun n ↦ by
      rw [Lp.compMeasurePreserving_iterate hT n]; simp
    simp_rw [h0]
    exact tendsto_const_nhds
  add_mem' := fun {u₁ u₂} hu₁ hu₂ ↦ by
    have hterm (n : ℕ) :
        ⟪(Lp.compMeasurePreserving T hT)^[n] (u₁ + u₂), v⟫_𝕜 * (μ.real Set.univ : 𝕜) =
          ⟪(Lp.compMeasurePreserving T hT)^[n] u₁, v⟫_𝕜 * (μ.real Set.univ : 𝕜) +
            ⟪(Lp.compMeasurePreserving T hT)^[n] u₂, v⟫_𝕜 * (μ.real Set.univ : 𝕜) := by
      rw [Lp.compMeasurePreserving_iterate hT n, map_add, inner_add_left, add_mul]
    simp only [Set.mem_ofPred_eq, integral_Lp_add, map_add, add_mul]
    simp_rw [hterm]
    exact hu₁.add hu₂
  smul_mem' := fun c {u} hu ↦ by
    have hterm (n : ℕ) :
        ⟪(Lp.compMeasurePreserving T hT)^[n] (c • u), v⟫_𝕜 * (μ.real Set.univ : 𝕜) =
          starRingEnd 𝕜 c *
            (⟪(Lp.compMeasurePreserving T hT)^[n] u, v⟫_𝕜 * (μ.real Set.univ : 𝕜)) := by
      rw [Lp.compMeasurePreserving_iterate hT n,
        ← Lp.compMeasurePreservingₗᵢ_apply 𝕜 (hT.iterate n), map_smul,
        Lp.compMeasurePreservingₗᵢ_apply 𝕜 (hT.iterate n), inner_smul_left, mul_assoc]
    simp only [Set.mem_ofPred_eq, integral_Lp_smul, map_mul, mul_assoc]
    simp_rw [hterm]
    exact hu.const_mul (starRingEnd 𝕜 c)

/-- **Koopman `L²` inner-product characterization of strong mixing over `ℝ` or `ℂ`.**
A measure-preserving transformation `T` of a finite measure space `(X, μ)` is strongly mixing if
and only if `⟪(Lp.compMeasurePreserving T hT)^[n] u, v⟫_𝕜 * (μ.real Set.univ : 𝕜)` converges to
`starRingEnd 𝕜 (∫ x, u x ∂μ) * ∫ x, v x ∂μ` for all `u, v : Lp 𝕜 2 μ`. -/
theorem MeasurePreserving.isStronglyMixing_iff_tendsto_inner_compMeasurePreserving_rclike
    (hT : MeasurePreserving T μ μ) :
    IsStronglyMixing T μ ↔
      ∀ u v : Lp 𝕜 2 μ,
        Tendsto (fun n : ℕ ↦
            ⟪(Lp.compMeasurePreserving T hT)^[n] u, v⟫_𝕜 * (μ.real Set.univ : 𝕜))
          atTop (𝓝 (starRingEnd 𝕜 (∫ x, u x ∂μ) * ∫ x, v x ∂μ)) := by
  constructor
  · intro hmix
    have hstep1 : ∀ (a : 𝕜) {A : Set X} (hA : MeasurableSet A) (hμA : μ A ≠ ∞) (v : Lp 𝕜 2 μ),
        Tendsto (fun n : ℕ ↦
            ⟪(Lp.compMeasurePreserving T hT)^[n] (indicatorConstLp 2 hA hμA a), v⟫_𝕜 *
              (μ.real Set.univ : 𝕜))
          atTop (𝓝 (starRingEnd 𝕜 (∫ x, (indicatorConstLp 2 hA hμA a) x ∂μ) * ∫ x, v x ∂μ)) := by
      intro a A hA hμA
      refine Lp.induction (p := 2) ENNReal.ofNat_ne_top
        (motive := fun v : Lp 𝕜 2 μ ↦
          Tendsto (fun n : ℕ ↦
              ⟪(Lp.compMeasurePreserving T hT)^[n] (indicatorConstLp 2 hA hμA a), v⟫_𝕜 *
                (μ.real Set.univ : 𝕜))
            atTop (𝓝 (starRingEnd 𝕜 (∫ x, (indicatorConstLp 2 hA hμA a) x ∂μ) * ∫ x, v x ∂μ)))
        (fun b B hB hμB ↦ ?_)
        (fun _ _ _ _ _ h₁ h₂ ↦ (tendstoInnerRightSubmodule hT _).add_mem h₁ h₂)
        (isClosed_setOf_tendsto_inner_right hT _)
      rw [Lp.simpleFunc.coe_indicatorConst]
      have hterm (n : ℕ) :
          ⟪(Lp.compMeasurePreserving T hT)^[n] (indicatorConstLp 2 hA hμA a),
              indicatorConstLp 2 hB hμB.ne b⟫_𝕜 * (μ.real Set.univ : 𝕜) =
            (starRingEnd 𝕜 a * b) *
              ((μ.real (T^[n] ⁻¹' A ∩ B) * μ.real Set.univ : ℝ) : 𝕜) := by
        rw [Lp.compMeasurePreserving_iterate hT n,
          compMeasurePreserving_indicatorConstLp_rclike (hT.iterate n) hA hμA a,
          L2.inner_indicatorConstLp_indicatorConstLp ((hT.iterate n).measurable hA) hB _ hμB.ne a b]
        simp only [RCLike.inner_apply, RCLike.real_smul_eq_coe_mul, RCLike.ofReal_mul]
        ring
      have hlim :
          starRingEnd 𝕜 (∫ x, (indicatorConstLp 2 hA hμA a) x ∂μ) *
              ∫ x, (indicatorConstLp 2 hB hμB.ne b) x ∂μ =
            (starRingEnd 𝕜 a * b) * ((μ.real A * μ.real B : ℝ) : 𝕜) := by
        rw [integral_indicatorConstLp hA hμA a, integral_indicatorConstLp hB hμB.ne b]
        simp only [RCLike.real_smul_eq_coe_mul, map_mul, RCLike.conj_ofReal]
        ring
      simp_rw [hterm, hlim]
      exact ((RCLike.continuous_ofReal.tendsto _).comp
        (hmix.tendsto_measureReal_inter hA hB)).const_mul (starRingEnd 𝕜 a * b)
    intro u v
    refine Lp.induction (p := 2) ENNReal.ofNat_ne_top
      (motive := fun u : Lp 𝕜 2 μ ↦
        Tendsto (fun n : ℕ ↦
            ⟪(Lp.compMeasurePreserving T hT)^[n] u, v⟫_𝕜 * (μ.real Set.univ : 𝕜))
          atTop (𝓝 (starRingEnd 𝕜 (∫ x, u x ∂μ) * ∫ x, v x ∂μ)))
      (fun a A hA hμA ↦ by
        rw [Lp.simpleFunc.coe_indicatorConst]
        exact hstep1 a hA hμA.ne v)
      (fun _ _ _ _ _ h₁ h₂ ↦ (tendstoInnerLeftSubmodule hT v).add_mem h₁ h₂)
      (isClosed_setOf_tendsto_inner_left hT v) u
  · intro hinner
    refine isStronglyMixing_iff.mpr ⟨‹IsFiniteMeasure μ›, hT, fun A B hA hB ↦ ?_⟩
    let u : Lp 𝕜 2 μ := indicatorConstLp 2 hA (measure_ne_top μ A) (1 : 𝕜)
    let v : Lp 𝕜 2 μ := indicatorConstLp 2 hB (measure_ne_top μ B) (1 : 𝕜)
    have hterm (n : ℕ) :
        ⟪(Lp.compMeasurePreserving T hT)^[n] u, v⟫_𝕜 * (μ.real Set.univ : 𝕜) =
          ((μ.real (T^[n] ⁻¹' A ∩ B) * μ.real Set.univ : ℝ) : 𝕜) := by
      dsimp [u, v]
      rw [Lp.compMeasurePreserving_iterate hT n,
        compMeasurePreserving_indicatorConstLp_rclike (hT.iterate n) hA (measure_ne_top μ A) 1,
        L2.inner_indicatorConstLp_one_indicatorConstLp_one ((hT.iterate n).measurable hA) hB,
        RCLike.ofReal_mul]
    have hu_int : ∫ x, u x ∂μ = (μ.real A : 𝕜) := by
      simpa only [u, RCLike.real_smul_eq_coe_mul, mul_one] using
        integral_indicatorConstLp hA (measure_ne_top μ A) (1 : 𝕜)
    have hv_int : ∫ x, v x ∂μ = (μ.real B : 𝕜) := by
      simpa only [v, RCLike.real_smul_eq_coe_mul, mul_one] using
        integral_indicatorConstLp hB (measure_ne_top μ B) (1 : 𝕜)
    have hlim : starRingEnd 𝕜 (∫ x, u x ∂μ) * ∫ x, v x ∂μ =
        ((μ.real A * μ.real B : ℝ) : 𝕜) := by
      rw [hu_int, hv_int, RCLike.conj_ofReal, RCLike.ofReal_mul]
    have hre := (RCLike.continuous_re.tendsto _).comp (hinner u v)
    simpa only [Function.comp_def, hterm, hlim, RCLike.ofReal_re] using hre

/-- **Complex `L²` Koopman inner-product characterization of strong mixing on finite measure
spaces.** -/
theorem MeasurePreserving.isStronglyMixing_iff_tendsto_inner_compMeasurePreserving_complex
    (hT : MeasurePreserving T μ μ) :
    IsStronglyMixing T μ ↔
      ∀ u v : Lp ℂ 2 μ,
        Tendsto (fun n : ℕ ↦
            ⟪(Lp.compMeasurePreserving T hT)^[n] u, v⟫_ℂ * (μ.real Set.univ : ℂ))
          atTop (𝓝 (starRingEnd ℂ (∫ x, u x ∂μ) * ∫ x, v x ∂μ)) :=
  hT.isStronglyMixing_iff_tendsto_inner_compMeasurePreserving_rclike (𝕜 := ℂ)

/-- **Complex `L²` integral correlation characterization of strong mixing on finite measure
spaces.** -/
theorem MeasurePreserving.isStronglyMixing_iff_tendsto_integral_mul_comp_iterate_complex
    (hT : MeasurePreserving T μ μ) :
    IsStronglyMixing T μ ↔
      ∀ ⦃f g : X → ℂ⦄, MemLp f 2 μ → MemLp g 2 μ →
        Tendsto (fun n : ℕ ↦ (∫ x, f (T^[n] x) * g x ∂μ) * (μ.real Set.univ : ℂ))
          atTop (𝓝 ((∫ x, f x ∂μ) * ∫ x, g x ∂μ)) := by
  rw [hT.isStronglyMixing_iff_tendsto_inner_compMeasurePreserving_complex]
  constructor
  · intro hinner f g hf hg
    have hf_conj : MemLp (fun x ↦ starRingEnd ℂ (f x)) 2 μ := by
      simpa only [Pi.star_def, RCLike.star_def] using hf.star
    have hint_f : starRingEnd ℂ (∫ x, (hf_conj.toLp (fun x ↦ starRingEnd ℂ (f x))) x ∂μ) =
        ∫ x, f x ∂μ := by
      rw [integral_congr_ae hf_conj.coeFn_toLp, ← integral_conj]
      simp only [starRingEnd_self_apply]
    have hint_g : ∫ x, (hg.toLp g) x ∂μ = ∫ x, g x ∂μ := integral_congr_ae hg.coeFn_toLp
    have hterm (n : ℕ) :
        ⟪(Lp.compMeasurePreserving T hT)^[n] (hf_conj.toLp (fun x ↦ starRingEnd ℂ (f x))),
            hg.toLp g⟫_ℂ =
          ∫ x, f (T^[n] x) * g x ∂μ := by
      rw [L2.inner_def, Lp.compMeasurePreserving_iterate hT n]
      have hiter_ae :
          ⇑(Lp.compMeasurePreserving (T^[n]) (hT.iterate n)
              (hf_conj.toLp (fun x ↦ starRingEnd ℂ (f x)))) =ᵐ[μ]
            (fun x ↦ starRingEnd ℂ (f x)) ∘ T^[n] :=
        (Lp.coeFn_compMeasurePreserving _ (hT.iterate n)).trans
          ((hT.iterate n).quasiMeasurePreserving.ae_eq_comp hf_conj.coeFn_toLp)
      refine integral_congr_ae ?_
      filter_upwards [hiter_ae, hg.coeFn_toLp] with x hfx hgx
      simp only [RCLike.inner_apply, hfx, hgx, Function.comp_apply, starRingEnd_self_apply,
        mul_comm]
    simpa only [hint_f, hint_g, hterm] using hinner (hf_conj.toLp _) (hg.toLp g)
  · intro hint u v
    have hu_conj : MemLp (fun x ↦ starRingEnd ℂ (u x)) 2 μ := by
      simpa only [Pi.star_def, RCLike.star_def] using (Lp.memLp u).star
    have hterm (n : ℕ) :
        ⟪(Lp.compMeasurePreserving T hT)^[n] u, v⟫_ℂ =
          ∫ x, starRingEnd ℂ (u (T^[n] x)) * v x ∂μ := by
      rw [L2.inner_def, Lp.compMeasurePreserving_iterate hT n]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_compMeasurePreserving u (hT.iterate n)] with x hx
      simp only [RCLike.inner_apply, hx, Function.comp_apply, mul_comm]
    have hint_conj : ∫ x, starRingEnd ℂ (u x) ∂μ = starRingEnd ℂ (∫ x, u x ∂μ) :=
      integral_conj
    simpa only [hterm, hint_conj] using hint hu_conj (Lp.memLp v)

/-! ### 2. Dense-subset, dense-subspace, and spanning-set Koopman criteria -/

/-- **Dense-subset Koopman criterion for strong mixing.** A measure-preserving transformation `T`
of a finite measure space `(X, μ)` is strongly mixing if and only if asymptotic decorrelation holds
on a given dense subset `D ⊆ Lp 𝕜 2 μ`. -/
theorem MeasurePreserving.isStronglyMixing_iff_dense_tendsto_inner
    (hT : MeasurePreserving T μ μ) {D : Set (Lp 𝕜 2 μ)} (hD : Dense D) :
    IsStronglyMixing T μ ↔
      ∀ u ∈ D, ∀ v ∈ D,
        Tendsto (fun n : ℕ ↦
            ⟪(Lp.compMeasurePreserving T hT)^[n] u, v⟫_𝕜 * (μ.real Set.univ : 𝕜))
          atTop (𝓝 (starRingEnd 𝕜 (∫ x, u x ∂μ) * ∫ x, v x ∂μ)) := by
  rw [hT.isStronglyMixing_iff_tendsto_inner_compMeasurePreserving_rclike (𝕜 := 𝕜)]
  refine ⟨fun h u _ v _ ↦ h u v, fun h u v ↦ ?_⟩
  have hright (u₀ : Lp 𝕜 2 μ) (hu₀ : u₀ ∈ D) (w : Lp 𝕜 2 μ) :
      Tendsto (fun n : ℕ ↦
          ⟪(Lp.compMeasurePreserving T hT)^[n] u₀, w⟫_𝕜 * (μ.real Set.univ : 𝕜))
        atTop (𝓝 (starRingEnd 𝕜 (∫ x, u₀ x ∂μ) * ∫ x, w x ∂μ)) := by
    have hsub : D ⊆ {w : Lp 𝕜 2 μ |
        Tendsto (fun n : ℕ ↦
            ⟪(Lp.compMeasurePreserving T hT)^[n] u₀, w⟫_𝕜 * (μ.real Set.univ : 𝕜))
          atTop (𝓝 (starRingEnd 𝕜 (∫ x, u₀ x ∂μ) * ∫ x, w x ∂μ))} :=
      fun w hw ↦ h u₀ hu₀ w hw
    have hcl := closure_minimal hsub (isClosed_setOf_tendsto_inner_right hT u₀)
    rw [hD.closure_eq] at hcl
    exact hcl (Set.mem_univ w)
  have hleft_sub : D ⊆ {w : Lp 𝕜 2 μ |
      Tendsto (fun n : ℕ ↦
          ⟪(Lp.compMeasurePreserving T hT)^[n] w, v⟫_𝕜 * (μ.real Set.univ : 𝕜))
        atTop (𝓝 (starRingEnd 𝕜 (∫ x, w x ∂μ) * ∫ x, v x ∂μ))} :=
    fun w hw ↦ hright w hw v
  have hcl := closure_minimal hleft_sub (isClosed_setOf_tendsto_inner_left hT v)
  rw [hD.closure_eq] at hcl
  exact hcl (Set.mem_univ u)

/-- **Existential dense-subset Koopman criterion for strong mixing.** -/
theorem MeasurePreserving.isStronglyMixing_iff_exists_dense_tendsto_inner
    (hT : MeasurePreserving T μ μ) :
    IsStronglyMixing T μ ↔
      ∃ D : Set (Lp 𝕜 2 μ), Dense D ∧
        ∀ u ∈ D, ∀ v ∈ D,
          Tendsto (fun n : ℕ ↦
              ⟪(Lp.compMeasurePreserving T hT)^[n] u, v⟫_𝕜 * (μ.real Set.univ : 𝕜))
            atTop (𝓝 (starRingEnd 𝕜 (∫ x, u x ∂μ) * ∫ x, v x ∂μ)) :=
  ⟨fun h ↦ ⟨Set.univ, dense_univ, fun u _ v _ ↦
      (hT.isStronglyMixing_iff_tendsto_inner_compMeasurePreserving_rclike (𝕜 := 𝕜)).mp h u v⟩,
    fun ⟨_, hD, h⟩ ↦ (hT.isStronglyMixing_iff_dense_tendsto_inner hD).mpr h⟩

/-- **Dense-subspace Koopman criterion for strong mixing.** A measure-preserving transformation `T`
of a finite measure space `(X, μ)` is strongly mixing if and only if asymptotic decorrelation holds
on a dense submodule `W ≤ Lp 𝕜 2 μ` (`W.topologicalClosure = ⊤`). -/
theorem MeasurePreserving.isStronglyMixing_iff_submodule_tendsto_inner
    (hT : MeasurePreserving T μ μ) {W : Submodule 𝕜 (Lp 𝕜 2 μ)}
    (hW : W.topologicalClosure = ⊤) :
    IsStronglyMixing T μ ↔
      ∀ u ∈ W, ∀ v ∈ W,
        Tendsto (fun n : ℕ ↦
            ⟪(Lp.compMeasurePreserving T hT)^[n] u, v⟫_𝕜 * (μ.real Set.univ : 𝕜))
          atTop (𝓝 (starRingEnd 𝕜 (∫ x, u x ∂μ) * ∫ x, v x ∂μ)) := by
  have hD : Dense (W : Set (Lp 𝕜 2 μ)) := by
    rw [dense_iff_closure_eq]
    exact congrArg SetLike.coe hW
  exact hT.isStronglyMixing_iff_dense_tendsto_inner hD

/-- **Spanning-set Koopman criterion for strong mixing.** If the linear span of `S ⊆ Lp 𝕜 2 μ` is
dense in `Lp 𝕜 2 μ`, then a measure-preserving transformation `T` is strongly mixing if and only if
asymptotic decorrelation holds for all pairs `u, v ∈ S`. -/
theorem MeasurePreserving.isStronglyMixing_iff_span_tendsto_inner
    (hT : MeasurePreserving T μ μ) {S : Set (Lp 𝕜 2 μ)}
    (hS : (Submodule.span 𝕜 S).topologicalClosure = ⊤) :
    IsStronglyMixing T μ ↔
      ∀ u ∈ S, ∀ v ∈ S,
        Tendsto (fun n : ℕ ↦
            ⟪(Lp.compMeasurePreserving T hT)^[n] u, v⟫_𝕜 * (μ.real Set.univ : 𝕜))
          atTop (𝓝 (starRingEnd 𝕜 (∫ x, u x ∂μ) * ∫ x, v x ∂μ)) := by
  rw [hT.isStronglyMixing_iff_tendsto_inner_compMeasurePreserving_rclike (𝕜 := 𝕜)]
  refine ⟨fun h u _ v _ ↦ h u v, fun h u v ↦ ?_⟩
  have hright (u₀ : Lp 𝕜 2 μ) (hu₀ : u₀ ∈ S) (w : Lp 𝕜 2 μ) :
      Tendsto (fun n : ℕ ↦
          ⟪(Lp.compMeasurePreserving T hT)^[n] u₀, w⟫_𝕜 * (μ.real Set.univ : 𝕜))
        atTop (𝓝 (starRingEnd 𝕜 (∫ x, u₀ x ∂μ) * ∫ x, w x ∂μ)) := by
    have hspan : Submodule.span 𝕜 S ≤ tendstoInnerRightSubmodule hT u₀ :=
      Submodule.span_le.mpr fun w hw ↦ h u₀ hu₀ w hw
    have hcl : (Submodule.span 𝕜 S).topologicalClosure ≤ tendstoInnerRightSubmodule hT u₀ :=
      Submodule.topologicalClosure_minimal (Submodule.span 𝕜 S) hspan
        (isClosed_setOf_tendsto_inner_right hT u₀)
    rw [hS] at hcl
    exact hcl Submodule.mem_top
  have hspan_left : Submodule.span 𝕜 S ≤ tendstoInnerLeftSubmodule hT v :=
    Submodule.span_le.mpr fun w hw ↦ hright w hw v
  have hcl_left : (Submodule.span 𝕜 S).topologicalClosure ≤ tendstoInnerLeftSubmodule hT v :=
    Submodule.topologicalClosure_minimal (Submodule.span 𝕜 S) hspan_left
      (isClosed_setOf_tendsto_inner_left hT v)
  rw [hS] at hcl_left
  exact hcl_left Submodule.mem_top

end KoopmanRCLike

section KoopmanProb

variable {𝕜 : Type*} [RCLike 𝕜]
variable {X : Type*} [MeasurableSpace X] {T : X → X} {μ : Measure X} [IsProbabilityMeasure μ]

/-- **Probability-space Koopman `L²` characterization of strong mixing over `ℝ` or `ℂ`.** -/
theorem MeasurePreserving.isStronglyMixing_prob_iff_tendsto_inner_rclike
    (hT : MeasurePreserving T μ μ) :
    IsStronglyMixing T μ ↔
      ∀ u v : Lp 𝕜 2 μ,
        Tendsto (fun n : ℕ ↦ ⟪(Lp.compMeasurePreserving T hT)^[n] u, v⟫_𝕜)
          atTop (𝓝 (starRingEnd 𝕜 (∫ x, u x ∂μ) * ∫ x, v x ∂μ)) := by
  simpa only [probReal_univ, RCLike.ofReal_one, mul_one] using
    hT.isStronglyMixing_iff_tendsto_inner_compMeasurePreserving_rclike (𝕜 := 𝕜)

/-- **Probability-space complex `L²` Koopman characterization of strong mixing.** -/
theorem MeasurePreserving.isStronglyMixing_prob_iff_tendsto_inner_complex
    (hT : MeasurePreserving T μ μ) :
    IsStronglyMixing T μ ↔
      ∀ u v : Lp ℂ 2 μ,
        Tendsto (fun n : ℕ ↦ ⟪(Lp.compMeasurePreserving T hT)^[n] u, v⟫_ℂ)
          atTop (𝓝 (starRingEnd ℂ (∫ x, u x ∂μ) * ∫ x, v x ∂μ)) :=
  hT.isStronglyMixing_prob_iff_tendsto_inner_rclike (𝕜 := ℂ)

/-- **Probability-space complex `L²` integral correlation characterization of strong mixing.** -/
theorem MeasurePreserving.isStronglyMixing_prob_iff_tendsto_integral_mul_complex
    (hT : MeasurePreserving T μ μ) :
    IsStronglyMixing T μ ↔
      ∀ ⦃f g : X → ℂ⦄, MemLp f 2 μ → MemLp g 2 μ →
        Tendsto (fun n : ℕ ↦ ∫ x, f (T^[n] x) * g x ∂μ)
          atTop (𝓝 ((∫ x, f x ∂μ) * ∫ x, g x ∂μ)) := by
  simpa only [probReal_univ, Complex.ofReal_one, mul_one] using
    hT.isStronglyMixing_iff_tendsto_integral_mul_comp_iterate_complex

/-- **Probability-space dense-subset Koopman criterion for strong mixing.** -/
theorem MeasurePreserving.isStronglyMixing_prob_iff_dense_tendsto_inner
    (hT : MeasurePreserving T μ μ) {D : Set (Lp 𝕜 2 μ)} (hD : Dense D) :
    IsStronglyMixing T μ ↔
      ∀ u ∈ D, ∀ v ∈ D,
        Tendsto (fun n : ℕ ↦ ⟪(Lp.compMeasurePreserving T hT)^[n] u, v⟫_𝕜)
          atTop (𝓝 (starRingEnd 𝕜 (∫ x, u x ∂μ) * ∫ x, v x ∂μ)) := by
  simpa only [probReal_univ, RCLike.ofReal_one, mul_one] using
    hT.isStronglyMixing_iff_dense_tendsto_inner hD

/-- **Probability-space existential dense-subset Koopman criterion for strong mixing.** -/
theorem MeasurePreserving.isStronglyMixing_prob_iff_exists_dense_tendsto_inner
    (hT : MeasurePreserving T μ μ) :
    IsStronglyMixing T μ ↔
      ∃ D : Set (Lp 𝕜 2 μ), Dense D ∧
        ∀ u ∈ D, ∀ v ∈ D,
          Tendsto (fun n : ℕ ↦ ⟪(Lp.compMeasurePreserving T hT)^[n] u, v⟫_𝕜)
            atTop (𝓝 (starRingEnd 𝕜 (∫ x, u x ∂μ) * ∫ x, v x ∂μ)) := by
  simpa only [probReal_univ, RCLike.ofReal_one, mul_one] using
    hT.isStronglyMixing_iff_exists_dense_tendsto_inner (𝕜 := 𝕜)

/-- **Probability-space dense-subspace Koopman criterion for strong mixing.** -/
theorem MeasurePreserving.isStronglyMixing_prob_iff_submodule_tendsto_inner
    (hT : MeasurePreserving T μ μ) {W : Submodule 𝕜 (Lp 𝕜 2 μ)}
    (hW : W.topologicalClosure = ⊤) :
    IsStronglyMixing T μ ↔
      ∀ u ∈ W, ∀ v ∈ W,
        Tendsto (fun n : ℕ ↦ ⟪(Lp.compMeasurePreserving T hT)^[n] u, v⟫_𝕜)
          atTop (𝓝 (starRingEnd 𝕜 (∫ x, u x ∂μ) * ∫ x, v x ∂μ)) := by
  simpa only [probReal_univ, RCLike.ofReal_one, mul_one] using
    hT.isStronglyMixing_iff_submodule_tendsto_inner hW

/-- **Probability-space spanning-set Koopman criterion for strong mixing.** -/
theorem MeasurePreserving.isStronglyMixing_prob_iff_span_tendsto_inner
    (hT : MeasurePreserving T μ μ) {S : Set (Lp 𝕜 2 μ)}
    (hS : (Submodule.span 𝕜 S).topologicalClosure = ⊤) :
    IsStronglyMixing T μ ↔
      ∀ u ∈ S, ∀ v ∈ S,
        Tendsto (fun n : ℕ ↦ ⟪(Lp.compMeasurePreserving T hT)^[n] u, v⟫_𝕜)
          atTop (𝓝 (starRingEnd 𝕜 (∫ x, u x ∂μ) * ∫ x, v x ∂μ)) := by
  simpa only [probReal_univ, RCLike.ofReal_one, mul_one] using
    hT.isStronglyMixing_iff_span_tendsto_inner hS

end KoopmanProb

/-! ### 3. Almost-everywhere factor descent and mod-0 measure-theoretic isomorphism -/

section AEFactors

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
variable {T : X → X} {S : Y → Y} {μ : Measure X} {ν : Measure Y} {φ : X → Y}

omit [MeasurableSpace Y] in
/-- Almost-everywhere semiconjugacy `φ ∘ T =ᵐ[μ] S ∘ φ` propagates to all iterates `n : ℕ`
whenever `T` preserves `μ`. -/
theorem MeasurePreserving.ae_semiconj_iterate (hT : MeasurePreserving T μ μ)
    (hsemi : φ ∘ T =ᵐ[μ] S ∘ φ) (n : ℕ) :
    φ ∘ T^[n] =ᵐ[μ] S^[n] ∘ φ := by
  induction n with
  | zero => exact EventuallyEq.rfl
  | succ n ih =>
    have h1 : (φ ∘ T^[n]) ∘ T =ᵐ[μ] (S^[n] ∘ φ) ∘ T :=
      hT.quasiMeasurePreserving.ae_eq_comp ih
    have h2 : S^[n] ∘ (φ ∘ T) =ᵐ[μ] S^[n] ∘ (S ∘ φ) :=
      hsemi.mono fun x hx ↦ congrArg (S^[n]) hx
    simpa only [iterate_succ, Function.comp_assoc] using h1.trans h2

private lemma measureReal_preimage_iterate_inter_of_ae_semiconj
    (hT : MeasurePreserving T μ μ) (hS : MeasurePreserving S ν ν)
    (hφ : MeasurePreserving φ μ ν) (hsemi : φ ∘ T =ᵐ[μ] S ∘ φ)
    {A B : Set Y} (hA : MeasurableSet A) (hB : MeasurableSet B) (n : ℕ) :
    ν.real (S^[n] ⁻¹' A ∩ B) = μ.real (T^[n] ⁻¹' (φ ⁻¹' A) ∩ φ ⁻¹' B) := by
  have hpre : (T^[n] ⁻¹' (φ ⁻¹' A) ∩ φ ⁻¹' B : Set X) =ᵐ[μ] φ ⁻¹' (S^[n] ⁻¹' A ∩ B) := by
    have hiter := hT.ae_semiconj_iterate hsemi n
    filter_upwards [hiter] with x hx
    simp only [mem_inter_iff, mem_preimage, ← Function.comp_apply (f := φ) (g := T^[n]), hx,
      Function.comp_apply]
  have hmeas_eq : μ (T^[n] ⁻¹' (φ ⁻¹' A) ∩ φ ⁻¹' B) = ν (S^[n] ⁻¹' A ∩ B) := by
    rw [measure_congr hpre,
      hφ.measure_preimage (((hS.iterate n).measurable hA).inter hB).nullMeasurableSet]
  simp only [measureReal_def, hmeas_eq]

/-- **Almost-everywhere factor descent of ergodicity.** If `T` is ergodic and `φ` is a
measure-preserving map with `φ ∘ T =ᵐ[μ] S ∘ φ`, then `S` is ergodic. -/
theorem MeasurePreserving.ergodic_of_ae_semiconj (hφ : MeasurePreserving φ μ ν)
    (hT : Ergodic T μ) (hS : MeasurePreserving S ν ν) (hsemi : φ ∘ T =ᵐ[μ] S ∘ φ) :
    Ergodic S ν := by
  refine Ergodic.of_preimage_eq hS fun A hA hinv ↦ ?_
  have hpre_inv : T ⁻¹' (φ ⁻¹' A) =ᵐ[μ] φ ⁻¹' A := by
    filter_upwards [hsemi] with x hx
    change φ (T x) ∈ A ↔ φ x ∈ A
    rw [show φ (T x) = S (φ x) from hx]
    exact ⟨fun h ↦ by rwa [← hinv], fun h ↦ by rwa [← mem_preimage (f := S), hinv]⟩
  rcases hT.measure_self_or_compl_eq_zero (hφ.measurable hA).nullMeasurableSet hpre_inv with
    h0 | hc0
  · rw [hφ.measure_preimage hA.nullMeasurableSet] at h0
    exact eventuallyEmptyOrUniv_iff.mpr (Or.inr (ae_iff.mpr (by simpa using h0)))
  · rw [← preimage_compl, hφ.measure_preimage hA.compl.nullMeasurableSet] at hc0
    exact eventuallyEmptyOrUniv_iff.mpr (Or.inl (ae_iff.mpr hc0))

/-- **Almost-everywhere factor descent of strong mixing.** If `T` is strongly mixing and `φ` is a
measure-preserving map with `φ ∘ T =ᵐ[μ] S ∘ φ`, then `S` is strongly mixing. -/
theorem MeasurePreserving.isStronglyMixing_of_ae_semiconj (hφ : MeasurePreserving φ μ ν)
    (hT : IsStronglyMixing T μ) (hS : MeasurePreserving S ν ν) (hsemi : φ ∘ T =ᵐ[μ] S ∘ φ) :
    IsStronglyMixing S ν := by
  have : IsFiniteMeasure μ := hT.isFiniteMeasure
  have : IsFiniteMeasure ν := hφ.isFiniteMeasure
  refine isStronglyMixing_iff.mpr ⟨this, hS, fun A B hA hB ↦ ?_⟩
  have hA' : MeasurableSet (φ ⁻¹' A) := hφ.measurable hA
  have hB' : MeasurableSet (φ ⁻¹' B) := hφ.measurable hB
  have hμA : ν.real A = μ.real (φ ⁻¹' A) := by
    rw [measureReal_def, measureReal_def, hφ.measure_preimage hA.nullMeasurableSet]
  have hμB : ν.real B = μ.real (φ ⁻¹' B) := by
    rw [measureReal_def, measureReal_def, hφ.measure_preimage hB.nullMeasurableSet]
  have hμU : ν.real Set.univ = μ.real Set.univ := by
    rw [measureReal_def, measureReal_def, ← preimage_univ (f := φ),
      hφ.measure_preimage MeasurableSet.univ.nullMeasurableSet]
  have hterm (n : ℕ) :
      ν.real (S^[n] ⁻¹' A ∩ B) * ν.real Set.univ =
        μ.real (T^[n] ⁻¹' (φ ⁻¹' A) ∩ φ ⁻¹' B) * μ.real Set.univ := by
    rw [measureReal_preimage_iterate_inter_of_ae_semiconj hT.measurePreserving hS hφ hsemi hA hB n,
      hμU]
  simpa only [hterm, hμA, hμB] using hT.tendsto_measureReal_inter hA' hB'

/-- **Almost-everywhere factor descent of weak mixing.** If `T` is weakly mixing and `φ` is a
measure-preserving map with `φ ∘ T =ᵐ[μ] S ∘ φ`, then `S` is weakly mixing. -/
theorem MeasurePreserving.isWeaklyMixing_of_ae_semiconj (hφ : MeasurePreserving φ μ ν)
    (hT : IsWeaklyMixing T μ) (hS : MeasurePreserving S ν ν) (hsemi : φ ∘ T =ᵐ[μ] S ∘ φ) :
    IsWeaklyMixing S ν := by
  have : IsFiniteMeasure μ := hT.isFiniteMeasure
  have : IsFiniteMeasure ν := hφ.isFiniteMeasure
  refine isWeaklyMixing_iff.mpr ⟨this, hS, fun A B hA hB ↦ ?_⟩
  have hA' : MeasurableSet (φ ⁻¹' A) := hφ.measurable hA
  have hB' : MeasurableSet (φ ⁻¹' B) := hφ.measurable hB
  have hμA : ν.real A = μ.real (φ ⁻¹' A) := by
    rw [measureReal_def, measureReal_def, hφ.measure_preimage hA.nullMeasurableSet]
  have hμB : ν.real B = μ.real (φ ⁻¹' B) := by
    rw [measureReal_def, measureReal_def, hφ.measure_preimage hB.nullMeasurableSet]
  have hμU : ν.real Set.univ = μ.real Set.univ := by
    rw [measureReal_def, measureReal_def, ← preimage_univ (f := φ),
      hφ.measure_preimage MeasurableSet.univ.nullMeasurableSet]
  have hterm (k : ℕ) :
      ν.real (S^[k] ⁻¹' A ∩ B) * ν.real Set.univ =
        μ.real (T^[k] ⁻¹' (φ ⁻¹' A) ∩ φ ⁻¹' B) * μ.real Set.univ := by
    rw [measureReal_preimage_iterate_inter_of_ae_semiconj hT.measurePreserving hS hφ hsemi hA hB k,
      hμU]
  simpa only [hterm, hμA, hμB] using hT.tendsto_cesaro_abs_sub hA' hB'

end AEFactors

section MeasurableIsomorphism

variable {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]

/-- Two dynamical systems `(X, μ, T)` and `(Y, ν, S)` are **measurably isomorphic (mod 0)** if
there exist measure-preserving maps `φ : X → Y` and `ψ : Y → X` that are almost-everywhere mutual
inverses (`ψ ∘ φ =ᵐ[μ] id` and `φ ∘ ψ =ᵐ[ν] id`) and almost-everywhere intertwine the dynamics
(`φ ∘ T =ᵐ[μ] S ∘ φ` and `ψ ∘ S =ᵐ[ν] T ∘ ψ`). -/
def IsMeasurablyIsomorphic (T : X → X) (μ : Measure X) (S : Y → Y) (ν : Measure Y) : Prop :=
  ∃ (φ : X → Y) (ψ : Y → X),
    MeasurePreserving φ μ ν ∧ MeasurePreserving ψ ν μ ∧
      ψ ∘ φ =ᵐ[μ] id ∧ φ ∘ ψ =ᵐ[ν] id ∧ φ ∘ T =ᵐ[μ] S ∘ φ ∧ ψ ∘ S =ᵐ[ν] T ∘ ψ

/-- Definitional equality unfolding `MeasureTheory.IsMeasurablyIsomorphic`. -/
lemma isMeasurablyIsomorphic_def (T : X → X) (μ : Measure X) (S : Y → Y) (ν : Measure Y) :
    IsMeasurablyIsomorphic T μ S ν =
      (∃ (φ : X → Y) (ψ : Y → X),
        MeasurePreserving φ μ ν ∧ MeasurePreserving ψ ν μ ∧
          ψ ∘ φ =ᵐ[μ] id ∧ φ ∘ ψ =ᵐ[ν] id ∧ φ ∘ T =ᵐ[μ] S ∘ φ ∧ ψ ∘ S =ᵐ[ν] T ∘ ψ) := by rfl

/-- Logical characterization of `MeasureTheory.IsMeasurablyIsomorphic`. -/
@[simp, grind =]
lemma isMeasurablyIsomorphic_iff {T : X → X} {μ : Measure X} {S : Y → Y} {ν : Measure Y} :
    IsMeasurablyIsomorphic T μ S ν ↔
      ∃ (φ : X → Y) (ψ : Y → X),
        MeasurePreserving φ μ ν ∧ MeasurePreserving ψ ν μ ∧
          ψ ∘ φ =ᵐ[μ] id ∧ φ ∘ ψ =ᵐ[ν] id ∧ φ ∘ T =ᵐ[μ] S ∘ φ ∧ ψ ∘ S =ᵐ[ν] T ∘ ψ := by rfl

/-- Reflexivity of `MeasureTheory.IsMeasurablyIsomorphic`. -/
theorem IsMeasurablyIsomorphic.refl (T : X → X) (μ : Measure X) :
    IsMeasurablyIsomorphic T μ T μ :=
  ⟨id, id, MeasurePreserving.id μ, MeasurePreserving.id μ,
    EventuallyEq.rfl, EventuallyEq.rfl, EventuallyEq.rfl, EventuallyEq.rfl⟩

/-- Symmetry of `MeasureTheory.IsMeasurablyIsomorphic`. -/
theorem IsMeasurablyIsomorphic.symm {T : X → X} {μ : Measure X} {S : Y → Y} {ν : Measure Y}
    (h : IsMeasurablyIsomorphic T μ S ν) : IsMeasurablyIsomorphic S ν T μ :=
  let ⟨φ, ψ, hφ, hψ, hψφ, hφψ, hφT, hψS⟩ := h
  ⟨ψ, φ, hψ, hφ, hφψ, hψφ, hψS, hφT⟩

/-- Transitivity of `MeasureTheory.IsMeasurablyIsomorphic`. -/
theorem IsMeasurablyIsomorphic.trans {T : X → X} {μ : Measure X} {S : Y → Y} {ν : Measure Y}
    {R : Z → Z} {ρ : Measure Z}
    (h₁ : IsMeasurablyIsomorphic T μ S ν) (h₂ : IsMeasurablyIsomorphic S ν R ρ) :
    IsMeasurablyIsomorphic T μ R ρ := by
  rcases h₁ with ⟨φ₁, ψ₁, hφ₁, hψ₁, hψ₁φ₁, hφ₁ψ₁, hφ₁T, hψ₁S⟩
  rcases h₂ with ⟨φ₂, ψ₂, hφ₂, hψ₂, hψ₂φ₂, hφ₂ψ₂, hφ₂S, hψ₂R⟩
  refine ⟨φ₂ ∘ φ₁, ψ₁ ∘ ψ₂, hφ₂.comp hφ₁, hψ₁.comp hψ₂, ?_, ?_, ?_, ?_⟩
  · have hstep : (ψ₁ ∘ ψ₂) ∘ (φ₂ ∘ φ₁) =ᵐ[μ] ψ₁ ∘ φ₁ :=
      (hφ₁.quasiMeasurePreserving.ae_eq_comp hψ₂φ₂).mono fun x hx ↦ congrArg ψ₁ hx
    exact hstep.trans hψ₁φ₁
  · have hstep : (φ₂ ∘ φ₁) ∘ (ψ₁ ∘ ψ₂) =ᵐ[ρ] φ₂ ∘ ψ₂ :=
      (hψ₂.quasiMeasurePreserving.ae_eq_comp hφ₁ψ₁).mono fun z hz ↦ congrArg φ₂ hz
    exact hstep.trans hφ₂ψ₂
  · have h1 : (φ₂ ∘ φ₁) ∘ T =ᵐ[μ] φ₂ ∘ (S ∘ φ₁) :=
      hφ₁T.mono fun x hx ↦ congrArg φ₂ hx
    have h2 : (φ₂ ∘ S) ∘ φ₁ =ᵐ[μ] (R ∘ φ₂) ∘ φ₁ :=
      hφ₁.quasiMeasurePreserving.ae_eq_comp hφ₂S
    exact h1.trans h2
  · have h1 : (ψ₁ ∘ ψ₂) ∘ R =ᵐ[ρ] ψ₁ ∘ (S ∘ ψ₂) :=
      hψ₂R.mono fun z hz ↦ congrArg ψ₁ hz
    have h2 : (ψ₁ ∘ S) ∘ ψ₂ =ᵐ[ρ] (T ∘ ψ₁) ∘ ψ₂ :=
      hψ₂.quasiMeasurePreserving.ae_eq_comp hψ₁S
    exact h1.trans h2

/-- When `T` is quasi-measure-preserving, one-sided almost-everywhere semiconjugacy `φ ∘ T =ᵐ S ∘ φ`
together with almost-everywhere mutual inverses `(φ, ψ)` automatically implies `ψ ∘ S =ᵐ T ∘ ψ`
and yields `IsMeasurablyIsomorphic T μ S ν`. -/
theorem IsMeasurablyIsomorphic.of_ae_inv_pair {T : X → X} {μ : Measure X}
    {S : Y → Y} {ν : Measure Y} {φ : X → Y} {ψ : Y → X}
    (hT : QuasiMeasurePreserving T μ μ) (hφ : MeasurePreserving φ μ ν)
    (hψ : MeasurePreserving ψ ν μ) (hψφ : ψ ∘ φ =ᵐ[μ] id) (hφψ : φ ∘ ψ =ᵐ[ν] id)
    (hsemi : φ ∘ T =ᵐ[μ] S ∘ φ) :
    IsMeasurablyIsomorphic T μ S ν := by
  refine ⟨φ, ψ, hφ, hψ, hψφ, hφψ, hsemi, ?_⟩
  have h1 : ∀ᵐ y ∂ν, ψ (S y) = ψ (S (φ (ψ y))) :=
    hφψ.mono fun y hy ↦ congrArg (ψ ∘ S) hy.symm
  have h2 : ∀ᵐ y ∂ν, φ (T (ψ y)) = S (φ (ψ y)) :=
    hψ.quasiMeasurePreserving.ae_eq_comp hsemi
  have h3 : ∀ᵐ y ∂ν, ψ (φ (T (ψ y))) = T (ψ y) :=
    (hT.comp hψ.quasiMeasurePreserving).ae_eq_comp hψφ
  filter_upwards [h1, h2, h3] with y hy1 hy2 hy3
  change ψ (S y) = T (ψ y)
  rw [hy1, ← hy2, hy3]

/-- A global measure-preserving `MeasurableEquiv` that almost-everywhere intertwines `T` and `S`
induces a mod-0 measurable isomorphism `IsMeasurablyIsomorphic T μ S ν`. -/
theorem IsMeasurablyIsomorphic.of_measurableEquiv {T : X → X} {μ : Measure X}
    {S : Y → Y} {ν : Measure Y} (e : X ≃ᵐ Y)
    (hT : QuasiMeasurePreserving T μ μ) (he : MeasurePreserving e μ ν)
    (hsemi : (e : X → Y) ∘ T =ᵐ[μ] S ∘ e) :
    IsMeasurablyIsomorphic T μ S ν :=
  IsMeasurablyIsomorphic.of_ae_inv_pair hT he (he.symm e)
    (Eventually.of_forall e.left_inv) (Eventually.of_forall e.right_inv) hsemi

private lemma extendSubtype_measurable {A : Set X} [DecidablePred (· ∈ A)]
    (hA : MeasurableSet A) (f : A → Y) (hf : Measurable f) (y₀ : Y) :
    Measurable (fun x : X ↦ if hx : x ∈ A then f ⟨x, hx⟩ else y₀) := by
  classical
  intro U hU
  have hsub : (fun x : X ↦ if hx : x ∈ A then f ⟨x, hx⟩ else y₀) ⁻¹' U =
      (Subtype.val '' (f ⁻¹' U)) ∪ (if y₀ ∈ U then Aᶜ else ∅) := by
    ext x
    by_cases hx : x ∈ A
    · simp only [mem_preimage, dite_eq_left hx, mem_union, mem_image, Subtype.exists,
        exists_and_right, exists_eq_right]
      constructor
      · intro h; exact Or.inl ⟨hx, h⟩
      · rintro (⟨_, h⟩ | h)
        · exact h
        · split_ifs at h <;> simp_all
    · simp only [mem_preimage, dite_eq_right hx, mem_union, mem_image, Subtype.exists,
        exists_and_right, exists_eq_right]
      by_cases hy : y₀ ∈ U
      · simp [hx, hy]
      · simp [hx, hy]
  rw [hsub]
  refine ((MeasurableEmbedding.subtypeVal hA).measurableSet_image.mpr (hf hU)).union ?_
  split_ifs
  · exact hA.compl
  · exact MeasurableSet.empty

private lemma extendSubtype_measurePreserving {A : Set X} {B : Set Y} [DecidablePred (· ∈ A)]
    {μ : Measure X} {ν : Measure Y} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hA_full : μ Aᶜ = 0) (hB_full : ν Bᶜ = 0)
    (e : A ≃ᵐ B) (he : MeasurePreserving e (μ.comap Subtype.val) (ν.comap Subtype.val))
    (y₀ : Y) :
    MeasurePreserving (fun x : X ↦ if hx : x ∈ A then (e ⟨x, hx⟩ : Y) else y₀) μ ν := by
  let φ : X → Y := fun x ↦ if hx : x ∈ A then (e ⟨x, hx⟩ : Y) else y₀
  have hφ_meas : Measurable φ :=
    extendSubtype_measurable hA (fun x : A ↦ (e x : Y))
      (measurable_subtypeVal.comp e.measurable) y₀
  refine ⟨hφ_meas, Measure.ext fun U hU ↦ ?_⟩
  rw [Measure.map_apply hφ_meas hU]
  have hpre_ae : φ ⁻¹' U =ᵐ[μ] Subtype.val '' (e ⁻¹' (Subtype.val ⁻¹' U)) := by
    have hA_ae : ∀ᵐ x ∂μ, x ∈ A := ae_iff.mpr hA_full
    filter_upwards [hA_ae] with x hx
    change φ x ∈ U ↔ x ∈ Subtype.val '' (e ⁻¹' (Subtype.val ⁻¹' U))
    simp only [φ, dite_eq_left hx, mem_image, mem_preimage, Subtype.exists, exists_and_right,
      exists_eq_right]
    exact ⟨fun h ↦ ⟨hx, h⟩, fun ⟨_, h⟩ ↦ h⟩
  have hmeas_emb_A : MeasurableEmbedding (Subtype.val : A → X) :=
    MeasurableEmbedding.subtypeVal hA
  have hmeas_emb_B : MeasurableEmbedding (Subtype.val : B → Y) :=
    MeasurableEmbedding.subtypeVal hB
  have hU_B : MeasurableSet (Subtype.val ⁻¹' U : Set B) := measurable_subtypeVal hU
  have hpre_eq : μ (φ ⁻¹' U) = (μ.comap Subtype.val) (e ⁻¹' (Subtype.val ⁻¹' U)) := by
    rw [measure_congr hpre_ae, Measure.comap_apply Subtype.val Subtype.val_injective
      (fun s hs ↦ hmeas_emb_A.measurableSet_image.mpr hs) _ (e.measurable hU_B)]
  rw [hpre_eq, he.measure_preimage hU_B.nullMeasurableSet,
    Measure.comap_apply Subtype.val Subtype.val_injective
      (fun s hs ↦ hmeas_emb_B.measurableSet_image.mpr hs) _ hU_B]
  have hU_ae : (Subtype.val '' (Subtype.val ⁻¹' U : Set B) : Set Y) =ᵐ[ν] U := by
    have hB_ae : ∀ᵐ y ∂ν, y ∈ B := ae_iff.mpr hB_full
    filter_upwards [hB_ae] with y hy
    simp only [mem_image, mem_preimage, Subtype.exists, exists_and_right, exists_eq_right]
    exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨hy, h⟩⟩
  exact measure_congr hU_ae

/-- **Full-measure invariant-subset isomorphism induces `IsMeasurablyIsomorphic`.**
Suppose `X` and `Y` are either both nonempty or both empty (`hXY : Nonempty X ↔ Nonempty Y`).
If `X' ⊆ X` and `Y' ⊆ Y` are full-measure invariant measurable subsets and `e : X' ≃ᵐ Y'` is a
measure-preserving measurable equivalence intertwining the restricted dynamics, then `(X, μ, T)`
and `(Y, ν, S)` are measurably isomorphic (mod 0) in the sense of `IsMeasurablyIsomorphic`. -/
theorem IsMeasurablyIsomorphic.of_measurableEquiv_fullMeasure
    (hXY : Nonempty X ↔ Nonempty Y)
    {T : X → X} {μ : Measure X} {S : Y → Y} {ν : Measure Y}
    {X' : Set X} {Y' : Set Y} (hX' : MeasurableSet X') (hY' : MeasurableSet Y')
    (hX'_full : μ X'ᶜ = 0) (hY'_full : ν Y'ᶜ = 0)
    (hTX' : MapsTo T X' X') (hSY' : MapsTo S Y' Y')
    (e : X' ≃ᵐ Y') (he : MeasurePreserving e (μ.comap Subtype.val) (ν.comap Subtype.val))
    (hconj : ∀ x : X', (e ⟨T x, hTX' x.property⟩ : Y) = S (e x)) :
    IsMeasurablyIsomorphic T μ S ν := by
  classical
  by_cases hX : Nonempty X
  · have : Nonempty X := hX
    have : Nonempty Y := hXY.mp hX
    let x₀ : X := Classical.arbitrary X
    let y₀ : Y := Classical.arbitrary Y
    let φ : X → Y := fun x ↦ if hx : x ∈ X' then (e ⟨x, hx⟩ : Y) else y₀
    let ψ : Y → X := fun y ↦ if hy : y ∈ Y' then (e.symm ⟨y, hy⟩ : X) else x₀
    have hφ : MeasurePreserving φ μ ν :=
      extendSubtype_measurePreserving hX' hY' hX'_full hY'_full e he y₀
    have hψ : MeasurePreserving ψ ν μ :=
      extendSubtype_measurePreserving hY' hX' hY'_full hX'_full e.symm (he.symm e) x₀
    have hX'_ae : ∀ᵐ x ∂μ, x ∈ X' := ae_iff.mpr hX'_full
    have hY'_ae : ∀ᵐ y ∂ν, y ∈ Y' := ae_iff.mpr hY'_full
    refine ⟨φ, ψ, hφ, hψ, ?_, ?_, ?_, ?_⟩
    · filter_upwards [hX'_ae] with x hx
      change ψ (φ x) = x
      simp only [φ, ψ, dite_eq_left, hx, (e ⟨x, hx⟩).property, Subtype.coe_eta, e.symm_apply_apply]
    · filter_upwards [hY'_ae] with y hy
      change φ (ψ y) = y
      simp only [ψ, φ, dite_eq_left, hy,
          (e.symm ⟨y, hy⟩).property, Subtype.coe_eta, e.apply_symm_apply]
    · filter_upwards [hX'_ae] with x hx
      change φ (T x) = S (φ x)
      simp only [φ, dite_eq_left, hTX' hx, hx]
      exact hconj ⟨x, hx⟩
    · filter_upwards [hY'_ae] with y hy
      change ψ (S y) = T (ψ y)
      simp only [ψ, dite_eq_left, hSY' hy, hy]
      have h := hconj (e.symm ⟨y, hy⟩)
      simp only [e.apply_symm_apply] at h
      have hsub : e ⟨T (e.symm ⟨y, hy⟩), hTX' (e.symm ⟨y, hy⟩).property⟩ = ⟨S y, hSY' hy⟩ :=
        Subtype.ext h
      simpa only [e.symm_apply_apply] using
        congrArg (fun z : X' ↦ (z : X)) (congrArg e.symm hsub).symm
  · have hX_emp : IsEmpty X := not_nonempty_iff.mp hX
    have hY_emp : IsEmpty Y := not_nonempty_iff.mp (mt hXY.mpr hX)
    let φ : X → Y := hX_emp.elim
    let ψ : Y → X := hY_emp.elim
    have hφ : MeasurePreserving φ μ ν := by
      refine ⟨measurable_of_subsingleton_codomain φ, ?_⟩
      ext s _
      rw [Set.eq_empty_of_isEmpty s]
      simp
    have hψ : MeasurePreserving ψ ν μ := by
      refine ⟨measurable_of_subsingleton_codomain ψ, ?_⟩
      ext s _
      rw [Set.eq_empty_of_isEmpty s]
      simp
    exact ⟨φ, ψ, hφ, hψ,
      Eventually.of_forall fun x ↦ hX_emp.elim x,
      Eventually.of_forall fun y ↦ hY_emp.elim y,
      Eventually.of_forall fun x ↦ hX_emp.elim x,
      Eventually.of_forall fun y ↦ hY_emp.elim y⟩

/-- Ergodicity is invariant under mod-0 measurable isomorphism. -/
theorem IsMeasurablyIsomorphic.ergodic_iff {T : X → X} {μ : Measure X}
    {S : Y → Y} {ν : Measure Y} (hT : MeasurePreserving T μ μ) (hS : MeasurePreserving S ν ν)
    (h : IsMeasurablyIsomorphic T μ S ν) :
    Ergodic T μ ↔ Ergodic S ν :=
  let ⟨_, _, hφ, hψ, _, _, hφT, hψS⟩ := h
  ⟨fun hTe ↦ hφ.ergodic_of_ae_semiconj hTe hS hφT,
    fun hSe ↦ hψ.ergodic_of_ae_semiconj hSe hT hψS⟩

/-- Weak mixing is invariant under mod-0 measurable isomorphism. -/
theorem IsMeasurablyIsomorphic.isWeaklyMixing_iff {T : X → X} {μ : Measure X}
    {S : Y → Y} {ν : Measure Y} (hT : MeasurePreserving T μ μ) (hS : MeasurePreserving S ν ν)
    (h : IsMeasurablyIsomorphic T μ S ν) :
    IsWeaklyMixing T μ ↔ IsWeaklyMixing S ν :=
  let ⟨_, _, hφ, hψ, _, _, hφT, hψS⟩ := h
  ⟨fun hTw ↦ hφ.isWeaklyMixing_of_ae_semiconj hTw hS hφT,
    fun hSw ↦ hψ.isWeaklyMixing_of_ae_semiconj hSw hT hψS⟩

/-- Strong mixing is invariant under mod-0 measurable isomorphism. -/
theorem IsMeasurablyIsomorphic.isStronglyMixing_iff {T : X → X} {μ : Measure X}
    {S : Y → Y} {ν : Measure Y} (hT : MeasurePreserving T μ μ) (hS : MeasurePreserving S ν ν)
    (h : IsMeasurablyIsomorphic T μ S ν) :
    IsStronglyMixing T μ ↔ IsStronglyMixing S ν :=
  let ⟨_, _, hφ, hψ, _, _, hφT, hψS⟩ := h
  ⟨fun hTm ↦ hφ.isStronglyMixing_of_ae_semiconj hTm hS hφT,
    fun hSm ↦ hψ.isStronglyMixing_of_ae_semiconj hSm hT hψS⟩

/-- Direct transfer of strong mixing across a full-measure invariant-subset measurable equivalence,
requiring no extra `Nonempty` assumptions on the ambient spaces. -/
theorem IsStronglyMixing.of_measurableEquiv_fullMeasure
    {T : X → X} {μ : Measure X} {S : Y → Y} {ν : Measure Y}
    (hT : IsStronglyMixing T μ) (hS : MeasurePreserving S ν ν)
    {X' : Set X} {Y' : Set Y} (hX' : MeasurableSet X') (hY' : MeasurableSet Y')
    (hX'_full : μ X'ᶜ = 0) (hY'_full : ν Y'ᶜ = 0)
    (hTX' : MapsTo T X' X')
    (e : X' ≃ᵐ Y') (he : MeasurePreserving e (μ.comap Subtype.val) (ν.comap Subtype.val))
    (hconj : ∀ x : X', (e ⟨T x, hTX' x.property⟩ : Y) = S (e x)) :
    IsStronglyMixing S ν := by
  classical
  by_cases hY : Nonempty Y
  · let y₀ : Y := Classical.choice hY
    let φ : X → Y := fun x ↦ if hx : x ∈ X' then (e ⟨x, hx⟩ : Y) else y₀
    have hφ : MeasurePreserving φ μ ν :=
      extendSubtype_measurePreserving hX' hY' hX'_full hY'_full e he y₀
    have hX'_ae : ∀ᵐ x ∂μ, x ∈ X' := ae_iff.mpr hX'_full
    have hsemi : φ ∘ T =ᵐ[μ] S ∘ φ := by
      filter_upwards [hX'_ae] with x hx
      change φ (T x) = S (φ x)
      simp only [φ, dite_eq_left, hTX' hx, hx]
      exact hconj ⟨x, hx⟩
    exact hφ.isStronglyMixing_of_ae_semiconj hT hS hsemi
  · rw [not_nonempty_iff] at hY
    have hν0 : ν = 0 := Measure.eq_zero_of_isEmpty ν
    subst hν0
    refine isStronglyMixing_iff.mpr ⟨inferInstance, hS, fun A B _ _ ↦ ?_⟩
    simp only [measureReal_zero_apply, mul_zero]
    exact tendsto_const_nhds

end MeasurableIsomorphism

/-! ### 4. Nontrivial positive and negative witnesses -/

section Witnesses

/-- Positive witness on a nontrivial space: `(Bool, 2⁻¹ • Measure.count, Bool.not)` is measurably
isomorphic to itself. -/
theorem exists_nontrivial_isMeasurablyIsomorphic :
    ∃ (X : Type) (_ : MeasurableSpace X) (_ : Nontrivial X)
      (T S : X → X) (μ : Measure X),
      IsProbabilityMeasure μ ∧ IsMeasurablyIsomorphic T μ S μ := by
  let μ : Measure Bool := (2⁻¹ : ℝ≥0∞) • Measure.count
  have hμ : IsProbabilityMeasure μ := ⟨by
    simp only [μ, smul_apply, smul_eq_mul, Measure.count_univ, ENat.card_eq_coe_fintype_card,
      Fintype.card_bool, Nat.cast_ofNat, ENat.toENNReal_ofNat]
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)⟩
  exact ⟨Bool, inferInstance, inferInstance, Bool.not, Bool.not, μ, hμ,
    IsMeasurablyIsomorphic.refl Bool.not μ⟩

/-- Negative witness on a nontrivial space: `Bool.not` and `id` on `(Bool, 2⁻¹ • Measure.count)`
are not measurably isomorphic (mod 0). -/
theorem exists_nontrivial_not_isMeasurablyIsomorphic :
    ∃ (X : Type) (_ : MeasurableSpace X) (_ : Nontrivial X)
      (T S : X → X) (μ : Measure X),
      IsProbabilityMeasure μ ∧ MeasurePreserving T μ μ ∧ MeasurePreserving S μ μ ∧
        ¬ IsMeasurablyIsomorphic T μ S μ := by
  let μ : Measure Bool := (2⁻¹ : ℝ≥0∞) • Measure.count
  have hμ : IsProbabilityMeasure μ := ⟨by
    simp only [μ, smul_apply, smul_eq_mul, Measure.count_univ, ENat.card_eq_coe_fintype_card,
      Fintype.card_bool, Nat.cast_ofNat, ENat.toENNReal_ofNat]
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)⟩
  have hnot_mp : MeasurePreserving Bool.not μ μ := by
    refine ⟨measurable_of_countable _, Measure.ext fun s _ ↦ ?_⟩
    rw [Measure.map_apply (measurable_of_countable _) (MeasurableSet.of_discrete)]
    simp only [μ, smul_apply, smul_eq_mul]
    congr 1
    by_cases ht : true ∈ s <;> by_cases hf : false ∈ s
    · have hs : s = Set.univ := Set.eq_univ_iff_forall.mpr fun b ↦ by cases b <;> assumption
      rw [hs, preimage_univ]
    · have hs : s = {true} := by ext b; cases b <;> simp [ht, hf]
      have hpre : Bool.not ⁻¹' {true} = {false} := by ext b; cases b <;> simp
      simp [hs, hpre]
    · have hs : s = {false} := by ext b; cases b <;> simp [ht, hf]
      have hpre : Bool.not ⁻¹' {false} = {true} := by ext b; cases b <;> simp
      simp [hs, hpre]
    · have hs : s = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun b ↦ by cases b <;> assumption
      simp [hs]
  have hnot_erg : Ergodic Bool.not μ := by
    refine Ergodic.of_preimage_eq hnot_mp fun s _ hinv ↦ ?_
    have hiff : ∀ b : Bool, (!b) ∈ s ↔ b ∈ s := fun b ↦
      Eq.to_iff (congrArg (b ∈ ·) hinv)
    by_cases ht : true ∈ s
    · have hf : false ∈ s := (hiff true).mpr ht
      have huniv : s = Set.univ := Set.eq_univ_iff_forall.mpr fun b ↦ by cases b <;> assumption
      exact eventuallyEmptyOrUniv_iff.mpr
        (Or.inl (Eventually.of_forall (fun x ↦ huniv ▸ mem_univ x)))
    · have hf : false ∉ s := mt (hiff true).mp ht
      have hempty : s = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun b ↦ by cases b <;> assumption
      exact eventuallyEmptyOrUniv_iff.mpr
        (Or.inr (Eventually.of_forall (fun x ↦ hempty ▸ notMem_empty x)))
  have hid_not_erg : ¬ Ergodic (id : Bool → Bool) μ := by
    intro herg
    have htrue : MeasurableSet ({true} : Set Bool) := MeasurableSet.of_discrete
    rcases herg.measure_self_or_compl_eq_zero htrue.nullMeasurableSet
        (Eventually.of_forall fun _ ↦ Iff.rfl) with h0 | hc0
    · simp only [μ, smul_apply, smul_eq_mul, Measure.count_singleton, mul_one,
        ENNReal.inv_eq_zero] at h0
      exact ENNReal.ofNat_ne_top h0
    · have hcompl : ({true} : Set Bool)ᶜ = {false} := by ext b; cases b <;> simp
      rw [hcompl] at hc0
      simp only [μ, smul_apply, smul_eq_mul, Measure.count_singleton, mul_one,
        ENNReal.inv_eq_zero] at hc0
      exact ENNReal.ofNat_ne_top hc0
  refine ⟨Bool, inferInstance, inferInstance, Bool.not, id, μ, hμ, hnot_mp,
    MeasurePreserving.id μ, fun hiso ↦ ?_⟩
  exact hid_not_erg ((hiso.ergodic_iff hnot_mp (MeasurePreserving.id μ)).mp hnot_erg)

end Witnesses

end MeasureTheory
