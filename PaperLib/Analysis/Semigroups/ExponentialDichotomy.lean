module

public import PaperLib.Analysis.Semigroups.Constructions
public import PaperLib.Analysis.Semigroups.Spectral
public import Mathlib.Analysis.Normed.Algebra.GelfandRadius
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import TauCeti.Topology.Algebra.Module.Equiv.RestrictScalars

import PaperLib.Analysis.Spectral.RieszProjection.Decomposition
import TauCeti.Analysis.Normed.Algebra.Resolvent

/-!
# Exponential Dichotomy and Hyperbolic Semigroup Spectral Theory

This module develops the theory of exponential dichotomy (hyperbolicity) for complex-linear
strongly continuous one-parameter semigroups (`C₀`-semigroups) on complex normed and Banach
spaces, proving the Gelfand–spectral-radius characterization of uniform exponential stability,
the Engel–Nagel unit-circle spectral characterization of exponential dichotomy via Dunford–Riesz
spectral projections, operator-norm persistence of hyperbolicity and stability, and concrete
saddle, damped, and identity witnesses.

On a complex Banach space `X`, a complex-linear `C₀`-semigroup `S` admits an exponential
dichotomy (`S.HasExponentialDichotomy hS`) if and only if the time-one operator
`T(1) = S.complexLinearOperator hS 1` has no spectrum on the unit circle `Metric.sphere 0 1`.
When `σ(T(1)) ∩ {|z| = 1} = ∅`, the Dunford–Riesz projection along `circleCycle 0 1` splits
`X = ran(P) ⊕ ker(P)` into `S`-invariant subspaces on which `σ(T(1)|_{ran(P)}) ⊆ {|z| < 1}`
yields forward exponential decay and `σ(T(1)|_{ker(P)}) ⊆ {|z| > 1}` yields invertibility of
all `T(t)|_{ker(P)}` with exponentially decaying inverses `T(-t)`.

## Main declarations

* `TauCeti.Semigroups.StronglyContinuousSemigroup.HasExponentialDichotomy` — exponential
  dichotomy (hyperbolicity) of a complex-linear `C₀`-semigroup, with
  `hasExponentialDichotomy_def`, `hasExponentialDichotomy_iff`,
  `hasExponentialDichotomy_subsingleton`,
  `IsUniformlyExponentiallyStable.hasExponentialDichotomy`,
  `IsComplexLinear.similar`, `HasExponentialDichotomy.similar`, and
  `hasExponentialDichotomy_similar_iff`.
* `TauCeti.Semigroups.StronglyContinuousSemigroup.complexLinearOperator_pow`,
  `TauCeti.Semigroups.StronglyContinuousSemigroup.norm_complexLinearOperator`,
  `TauCeti.Semigroups.StronglyContinuousSemigroup.norm_complexLinearOperator_sub` — power and
  operator-norm bridges between `S.complexLinearOperator hS` and `S`.
* `StronglyContinuousSemigroup.isUniformlyExponentiallyStable_iff_gelfandRadius_lt_one`,
  `StronglyContinuousSemigroup.isUniformlyExponentiallyStable_iff_spectralRadius_lt_one` —
  characterization of uniform exponential stability by `r_σ(T(1)) < 1`.
* `StronglyContinuousSemigroup.hasExponentialDichotomy_iff_disjoint_spectrum_unitCircle`,
  `StronglyContinuousSemigroup.hasExponentialDichotomy_iff_sphere_subset_resolventSet` —
  Engel–Nagel unit-circle spectral characterization of exponential dichotomy.
* `StronglyContinuousSemigroup.HasExponentialDichotomy.exists_delta_hasExponentialDichotomy`,
  `IsUniformlyExponentiallyStable.exists_time_delta_isUniformlyExponentiallyStable` —
  operator-norm persistence of exponential dichotomy at `t = 1` and of uniform exponential
  stability at a positive integer time `n₀ ≥ 1`.
* `TauCeti.Semigroups.saddleSemigroup`,
  `TauCeti.Semigroups.saddleSemigroup_hasExponentialDichotomy`,
  `TauCeti.Semigroups.exists_nontrivial_projection_saddleSemigroup`,
  `TauCeti.Semigroups.spectrum_saddleSemigroup_one`,
  `TauCeti.Semigroups.not_saddleSemigroup_isUniformlyExponentiallyStable`,
  `TauCeti.Semigroups.expShift_one_id_complex_isUniformlyExponentiallyStable`,
  `TauCeti.Semigroups.expShift_one_id_complex_hasExponentialDichotomy`,
  `TauCeti.Semigroups.StronglyContinuousSemigroup.not_id_hasExponentialDichotomy`,
  `TauCeti.Semigroups.exists_and_exists_not_hasExponentialDichotomy` — concrete witnesses.

## References

* Xuan-Quang Bui, Nguyen Duc Huy, Vu Trong Luong, Nguyen Van Minh, *A generation theorem for the
  perturbation of strongly continuous semigroups by unbounded operators*, arXiv:2405.06812
  (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Metric Set
open scoped ENNReal NNReal Topology

namespace TauCeti.Semigroups

/-! ### Section 1: Exponential dichotomy and basic permanence properties -/

namespace StronglyContinuousSemigroup

section ExponentialDichotomyDefs

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- Exponential dichotomy (hyperbolicity) of a complex-linear `C₀`-semigroup `S` on a complex
normed space `X`: there exist a bounded idempotent projection `P : X →L[ℂ] X` (`P * P = P`) and
constants `N > 0`, `α > 0` such that `P` commutes with `S` at all nonnegative times, orbits on
`range P` decay exponentially at rate `α` forward in time, and `S t` restricts on `ker P` to a
continuous `ℂ`-linear equivalence whose inverse decays exponentially at rate `α`. -/
@[expose]
def HasExponentialDichotomy (S : StronglyContinuousSemigroup X) (hS : S.IsComplexLinear) : Prop :=
  ∃ P : X →L[ℂ] X, IsIdempotentElem P ∧ ∃ N : ℝ, 0 < N ∧ ∃ α : ℝ, 0 < α ∧
    (∀ t : ℝ≥0, S.complexLinearOperator hS t * P = P * S.complexLinearOperator hS t) ∧
    (∀ (t : ℝ≥0) (x : LinearMap.range P.toLinearMap),
      ‖S t (x : X)‖ ≤ N * Real.exp (-α * (t : ℝ)) * ‖x‖) ∧
    (∀ t : ℝ≥0,
      ∃ e : LinearMap.ker P.toLinearMap ≃L[ℂ] LinearMap.ker P.toLinearMap,
        (∀ x : LinearMap.ker P.toLinearMap, (e x : X) = S t (x : X)) ∧
        ∀ x : LinearMap.ker P.toLinearMap, ‖e.symm x‖ ≤ N * Real.exp (-α * (t : ℝ)) * ‖x‖)

/-- Unfolding equation for `StronglyContinuousSemigroup.HasExponentialDichotomy`. -/
theorem hasExponentialDichotomy_def (S : StronglyContinuousSemigroup X) (hS : S.IsComplexLinear) :
    S.HasExponentialDichotomy hS =
      (∃ P : X →L[ℂ] X, IsIdempotentElem P ∧ ∃ N : ℝ, 0 < N ∧ ∃ α : ℝ, 0 < α ∧
        (∀ t : ℝ≥0, S.complexLinearOperator hS t * P = P * S.complexLinearOperator hS t) ∧
        (∀ (t : ℝ≥0) (x : LinearMap.range P.toLinearMap),
          ‖S t (x : X)‖ ≤ N * Real.exp (-α * (t : ℝ)) * ‖x‖) ∧
        (∀ t : ℝ≥0,
          ∃ e : LinearMap.ker P.toLinearMap ≃L[ℂ] LinearMap.ker P.toLinearMap,
            (∀ x : LinearMap.ker P.toLinearMap, (e x : X) = S t (x : X)) ∧
            ∀ x : LinearMap.ker P.toLinearMap,
              ‖e.symm x‖ ≤ N * Real.exp (-α * (t : ℝ)) * ‖x‖)) :=
  rfl

@[simp, grind =]
theorem hasExponentialDichotomy_iff (S : StronglyContinuousSemigroup X) (hS : S.IsComplexLinear) :
    S.HasExponentialDichotomy hS ↔
      ∃ P : X →L[ℂ] X, IsIdempotentElem P ∧ ∃ N : ℝ, 0 < N ∧ ∃ α : ℝ, 0 < α ∧
        (∀ t : ℝ≥0, S.complexLinearOperator hS t * P = P * S.complexLinearOperator hS t) ∧
        (∀ (t : ℝ≥0) (x : LinearMap.range P.toLinearMap),
          ‖S t (x : X)‖ ≤ N * Real.exp (-α * (t : ℝ)) * ‖x‖) ∧
        (∀ t : ℝ≥0,
          ∃ e : LinearMap.ker P.toLinearMap ≃L[ℂ] LinearMap.ker P.toLinearMap,
            (∀ x : LinearMap.ker P.toLinearMap, (e x : X) = S t (x : X)) ∧
            ∀ x : LinearMap.ker P.toLinearMap,
              ‖e.symm x‖ ≤ N * Real.exp (-α * (t : ℝ)) * ‖x‖) :=
  Iff.rfl

/-- On a subsingleton complex normed space, every complex-linear `C₀`-semigroup admits an
exponential dichotomy (witnessed by `P = 0`). -/
theorem hasExponentialDichotomy_subsingleton [Subsingleton X]
    (S : StronglyContinuousSemigroup X) (hS : S.IsComplexLinear) :
    S.HasExponentialDichotomy hS := by
  refine ⟨0, IsIdempotentElem.zero, 1, zero_lt_one, 1, zero_lt_one,
    fun t ↦ by rw [mul_zero, zero_mul], fun t x ↦ ?_, fun t ↦ ?_⟩
  · rw [Subsingleton.elim (S t (x : X)) 0, norm_zero]
    positivity
  · refine ⟨ContinuousLinearEquiv.refl ℂ _, fun x ↦ Subsingleton.elim _ _, fun x ↦ ?_⟩
    rw [Subsingleton.elim ((ContinuousLinearEquiv.refl ℂ _).symm x) 0, norm_zero]
    positivity

/-- Every uniformly exponentially stable complex-linear `C₀`-semigroup admits an exponential
dichotomy with projection `P = 1` (`range 1 = ⊤`, `ker 1 = ⊥`). -/
theorem IsUniformlyExponentiallyStable.hasExponentialDichotomy
    {S : StronglyContinuousSemigroup X} (h : S.IsUniformlyExponentiallyStable)
    (hS : S.IsComplexLinear) :
    S.HasExponentialDichotomy hS := by
  obtain ⟨α, hα, M, hb⟩ := S.isUniformlyExponentiallyStable_iff.mp h
  have hM : 0 < M := zero_lt_one.trans_le hb.one_le
  refine ⟨1, IsIdempotentElem.one, M, hM, α, hα, fun t ↦ by rw [mul_one, one_mul],
    fun t x ↦ ?_, fun t ↦ ?_⟩
  · calc ‖S t (x : X)‖
        ≤ ‖S t‖ * ‖(x : X)‖ := (S t).le_opNorm (x : X)
      _ ≤ (M * Real.exp (-α * (t : ℝ))) * ‖x‖ := by
          rw [Submodule.norm_coe]
          exact mul_le_mul_of_nonneg_right
            (by simpa only [S.realOperator_coe] using hb.bound (t : ℝ) t.coe_nonneg)
            (norm_nonneg x)
  · refine ⟨ContinuousLinearEquiv.refl ℂ _, fun x ↦ ?_, fun x ↦ ?_⟩
    · have hx0 : (x : X) = 0 := x.property
      change (x : X) = S t (x : X)
      rw [hx0, ContinuousLinearMap.map_zero]
    · have hx0 : x = 0 := Subtype.ext x.property
      rw [hx0, ContinuousLinearEquiv.map_zero, norm_zero, mul_zero]

/-- Transporting a complex-linear `C₀`-semigroup along a complex continuous linear equivalence
`e : X ≃L[ℂ] Y` preserves complex linearity. -/
theorem IsComplexLinear.similar {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    {S : StronglyContinuousSemigroup X} (hS : S.IsComplexLinear) (e : X ≃L[ℂ] Y) :
    (S.similar (e.restrictScalars' ℝ)).IsComplexLinear := by
  rw [isComplexLinear_iff]
  intro t z y
  simp only [similar_apply_apply, ContinuousLinearEquiv.coe_restrictScalars',
    ContinuousLinearEquiv.coe_restrictScalars'_symm]
  rw [e.symm.map_smul, hS.map_smul, e.map_smul]

theorem complexLinearOperator_similar_apply {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    (S : StronglyContinuousSemigroup X) (hS : S.IsComplexLinear) (e : X ≃L[ℂ] Y)
    (t : ℝ≥0) (y : Y) :
    (S.similar (e.restrictScalars' ℝ)).complexLinearOperator (hS.similar e) t y =
      e (S t (e.symm y)) := by
  simp only [complexLinearOperator_apply, similar_apply_apply,
    ContinuousLinearEquiv.coe_restrictScalars', ContinuousLinearEquiv.coe_restrictScalars'_symm]

/-- Exponential dichotomy is preserved under similarity along any complex continuous linear
equivalence `e : X ≃L[ℂ] Y`. -/
theorem HasExponentialDichotomy.similar {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    {S : StronglyContinuousSemigroup X} {hS : S.IsComplexLinear}
    (hd : S.HasExponentialDichotomy hS) (e : X ≃L[ℂ] Y) :
    (S.similar (e.restrictScalars' ℝ)).HasExponentialDichotomy (hS.similar e) := by
  obtain ⟨P, hP, N₀, hN₀, α, hα, hcomm, hstab, hunstab⟩ := hd
  let Q : Y →L[ℂ] Y := (e : X →L[ℂ] Y).comp (P.comp (e.symm : Y →L[ℂ] X))
  have hQ_apply : ∀ y : Y, Q y = e (P (e.symm y)) := fun _ ↦ rfl
  have hQ : IsIdempotentElem Q := by
    refine ContinuousLinearMap.ext fun y ↦ ?_
    simp only [mul_apply_eq_comp, hQ_apply, e.symm_apply_apply]
    have hPP : P (P (e.symm y)) = P (e.symm y) := by
      simpa only [mul_apply_eq_comp] using DFunLike.congr_fun hP.eq (e.symm y)
    rw [hPP]
  set C : ℝ := max 1 (‖(e : X →L[ℂ] Y)‖ * ‖(e.symm : Y →L[ℂ] X)‖)
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hCN_pos : 0 < C * N₀ := mul_pos hC_pos hN₀
  refine ⟨Q, hQ, C * N₀, hCN_pos, α, hα, fun t ↦ ?_, fun t y ↦ ?_, fun t ↦ ?_⟩
  · refine ContinuousLinearMap.ext fun w ↦ ?_
    rw [mul_apply_eq_comp, mul_apply_eq_comp, hQ_apply,
      complexLinearOperator_similar_apply S hS e t, e.symm_apply_apply,
      complexLinearOperator_similar_apply S hS e t, hQ_apply, e.symm_apply_apply]
    have hcw := DFunLike.congr_fun (hcomm t) (e.symm w)
    simp only [mul_apply_eq_comp, S.complexLinearOperator_apply] at hcw
    exact congrArg e hcw
  · obtain ⟨w, hw⟩ := y.property
    have hmem : e.symm (y : Y) ∈ LinearMap.range P.toLinearMap := by
      refine ⟨e.symm w, ?_⟩
      have hw' : e (P (e.symm w)) = (y : Y) := hw
      exact (e.symm_apply_apply (P (e.symm w))).symm.trans (congrArg e.symm hw')
    calc ‖S.similar (e.restrictScalars' ℝ) t (y : Y)‖
        = ‖e (S t (e.symm (y : Y)))‖ := by
          simp only [similar_apply_apply, ContinuousLinearEquiv.coe_restrictScalars',
            ContinuousLinearEquiv.coe_restrictScalars'_symm]
      _ ≤ ‖(e : X →L[ℂ] Y)‖ * ‖S t (e.symm (y : Y))‖ :=
          (e : X →L[ℂ] Y).le_opNorm _
      _ ≤ ‖(e : X →L[ℂ] Y)‖ * (N₀ * Real.exp (-α * (t : ℝ)) *
            ‖(⟨e.symm (y : Y), hmem⟩ : LinearMap.range P.toLinearMap)‖) :=
          mul_le_mul_of_nonneg_left (hstab t ⟨e.symm (y : Y), hmem⟩) (norm_nonneg _)
      _ ≤ ‖(e : X →L[ℂ] Y)‖ *
            (N₀ * Real.exp (-α * (t : ℝ)) * (‖(e.symm : Y →L[ℂ] X)‖ * ‖(y : Y)‖)) := by
          gcongr
          change ‖e.symm (y : Y)‖ ≤ ‖(e.symm : Y →L[ℂ] X)‖ * ‖(y : Y)‖
          exact (e.symm : Y →L[ℂ] X).le_opNorm (y : Y)
      _ = (‖(e : X →L[ℂ] Y)‖ * ‖(e.symm : Y →L[ℂ] X)‖) * N₀ *
            Real.exp (-α * (t : ℝ)) * ‖y‖ := by
          rw [Submodule.norm_coe]; ring
      _ ≤ (C * N₀) * Real.exp (-α * (t : ℝ)) * ‖y‖ := by
          gcongr
          exact le_max_right _ _
  · obtain ⟨et, het_eq, het_inv⟩ := hunstab t
    have hker_to : ∀ x : LinearMap.ker P.toLinearMap,
        e (x : X) ∈ LinearMap.ker Q.toLinearMap := fun x ↦ by
      change e (P (e.symm (e (x : X)))) = 0
      rw [e.symm_apply_apply, show P (x : X) = 0 from x.property, e.map_zero]
    have hker_from : ∀ y : LinearMap.ker Q.toLinearMap,
        e.symm (y : Y) ∈ LinearMap.ker P.toLinearMap := fun y ↦ by
      have hy : e (P (e.symm (y : Y))) = 0 := y.property
      exact e.injective (hy.trans e.map_zero.symm)
    let fTo : LinearMap.ker P.toLinearMap →L[ℂ] LinearMap.ker Q.toLinearMap :=
      ((e : X →L[ℂ] Y).comp (LinearMap.ker P.toLinearMap).subtypeL).codRestrict
        (LinearMap.ker Q.toLinearMap) hker_to
    let fFrom : LinearMap.ker Q.toLinearMap →L[ℂ] LinearMap.ker P.toLinearMap :=
      ((e.symm : Y →L[ℂ] X).comp (LinearMap.ker Q.toLinearMap).subtypeL).codRestrict
        (LinearMap.ker P.toLinearMap) hker_from
    let eK : LinearMap.ker P.toLinearMap ≃L[ℂ] LinearMap.ker Q.toLinearMap :=
      ContinuousLinearEquiv.ofContinuousLinearMap fTo fFrom
        (ContinuousLinearMap.ext fun y ↦ Subtype.ext (e.apply_symm_apply (y : Y)))
        (ContinuousLinearMap.ext fun x ↦ Subtype.ext (e.symm_apply_apply (x : X)))
    let ft : LinearMap.ker Q.toLinearMap ≃L[ℂ] LinearMap.ker Q.toLinearMap :=
      eK.symm.trans (et.trans eK)
    refine ⟨ft, fun y ↦ ?_, fun y ↦ ?_⟩
    · change e (et ⟨e.symm (y : Y), hker_from y⟩) = S.similar (e.restrictScalars' ℝ) t (y : Y)
      rw [het_eq]
      simp only [similar_apply_apply, ContinuousLinearEquiv.coe_restrictScalars',
        ContinuousLinearEquiv.coe_restrictScalars'_symm]
    · have hsymm : (ft.symm y : Y) = e (et.symm ⟨e.symm (y : Y), hker_from y⟩) := rfl
      calc ‖ft.symm y‖
          = ‖(ft.symm y : Y)‖ := (Submodule.norm_coe _).symm
        _ = ‖e (et.symm ⟨e.symm (y : Y), hker_from y⟩)‖ := by rw [hsymm]
        _ ≤ ‖(e : X →L[ℂ] Y)‖ * ‖et.symm ⟨e.symm (y : Y), hker_from y⟩‖ :=
            (e : X →L[ℂ] Y).le_opNorm _
        _ ≤ ‖(e : X →L[ℂ] Y)‖ *
              (N₀ * Real.exp (-α * (t : ℝ)) * ‖(⟨e.symm (y : Y), hker_from y⟩ :
                LinearMap.ker P.toLinearMap)‖) :=
            mul_le_mul_of_nonneg_left (het_inv _) (norm_nonneg _)
        _ ≤ ‖(e : X →L[ℂ] Y)‖ *
              (N₀ * Real.exp (-α * (t : ℝ)) * (‖(e.symm : Y →L[ℂ] X)‖ * ‖(y : Y)‖)) := by
            gcongr
            change ‖e.symm (y : Y)‖ ≤ ‖(e.symm : Y →L[ℂ] X)‖ * ‖(y : Y)‖
            exact (e.symm : Y →L[ℂ] X).le_opNorm (y : Y)
        _ = (‖(e : X →L[ℂ] Y)‖ * ‖(e.symm : Y →L[ℂ] X)‖) * N₀ *
              Real.exp (-α * (t : ℝ)) * ‖y‖ := by
            rw [Submodule.norm_coe]; ring
        _ ≤ (C * N₀) * Real.exp (-α * (t : ℝ)) * ‖y‖ := by
            gcongr
            exact le_max_right _ _

/-- Similarity along a complex continuous linear equivalence `e : X ≃L[ℂ] Y` preserves and
reflects exponential dichotomy. -/
theorem hasExponentialDichotomy_similar_iff {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    (S : StronglyContinuousSemigroup X) (hS : S.IsComplexLinear) (e : X ≃L[ℂ] Y) :
    (S.similar (e.restrictScalars' ℝ)).HasExponentialDichotomy (hS.similar e) ↔
      S.HasExponentialDichotomy hS := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.similar e⟩
  have hback := h.similar e.symm
  have hsim : (S.similar (e.restrictScalars' ℝ)).similar (e.symm.restrictScalars' ℝ) = S := by
    ext t x
    simp
  have hgen : ∀ (S' : StronglyContinuousSemigroup X) (h' : S' = S) (hS' : S'.IsComplexLinear),
      S'.HasExponentialDichotomy hS' → S.HasExponentialDichotomy hS := by
    rintro _ rfl _ hd
    exact hd
  exact hgen _ hsim _ hback

end ExponentialDichotomyDefs

/-! ### Section 2: Spectral radius characterization of uniform exponential stability -/

section SpectralRadiusStability

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- Natural-number powers of `S.complexLinearOperator hS t` agree with evaluating the complex
semigroup bundle at `(n : ℝ≥0) * t`. -/
theorem complexLinearOperator_pow (S : StronglyContinuousSemigroup X) (hS : S.IsComplexLinear)
    (t : ℝ≥0) (n : ℕ) :
    (S.complexLinearOperator hS t) ^ n = S.complexLinearOperator hS ((n : ℝ≥0) * t) := by
  induction n with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_mul, S.complexLinearOperator_zero hS,
      ContinuousLinearMap.one_def]
  | succ n ih =>
    rw [pow_succ', ih, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm ((n : ℝ≥0) * t) t,
      S.complexLinearOperator_add hS, ContinuousLinearMap.mul_def]

/-- Operator norm of `S.complexLinearOperator hS t` equals the underlying real operator norm
`‖S t‖`. -/
@[simp]
theorem norm_complexLinearOperator (S : StronglyContinuousSemigroup X) (hS : S.IsComplexLinear)
    (t : ℝ≥0) :
    ‖S.complexLinearOperator hS t‖ = ‖S t‖ := by
  refine le_antisymm
    (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ by
      rw [S.complexLinearOperator_apply]
      exact (S t).le_opNorm x)
    (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ by
      rw [← S.complexLinearOperator_apply hS]
      exact (S.complexLinearOperator hS t).le_opNorm x)

/-- Operator norm of the difference of complex-linear semigroup operators equals the real operator
norm difference. -/
theorem norm_complexLinearOperator_sub (S₁ S₂ : StronglyContinuousSemigroup X)
    (hS₁ : S₁.IsComplexLinear) (hS₂ : S₂.IsComplexLinear) (t : ℝ≥0) :
    ‖S₁.complexLinearOperator hS₁ t - S₂.complexLinearOperator hS₂ t‖ = ‖S₁ t - S₂ t‖ := by
  refine le_antisymm
    (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ by
      have hx : (S₁.complexLinearOperator hS₁ t - S₂.complexLinearOperator hS₂ t) x =
          (S₁ t - S₂ t) x := by
        simp only [_root_.sub_apply, complexLinearOperator_apply]
      rw [hx]
      exact (S₁ t - S₂ t).le_opNorm x)
    (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ by
      have hx : (S₁ t - S₂ t) x =
          (S₁.complexLinearOperator hS₁ t - S₂.complexLinearOperator hS₂ t) x := by
        simp only [_root_.sub_apply, complexLinearOperator_apply]
      rw [hx]
      exact (S₁.complexLinearOperator hS₁ t - S₂.complexLinearOperator hS₂ t).le_opNorm x)

variable [CompleteSpace X]

/-- **Gelfand-radius characterization of uniform exponential stability.** A complex-linear
`C₀`-semigroup `S` on a complex Banach space `X` is uniformly exponentially stable if and only if
`gelfandRadius (S.complexLinearOperator hS 1) < 1`. -/
theorem isUniformlyExponentiallyStable_iff_gelfandRadius_lt_one
    (S : StronglyContinuousSemigroup X) (hS : S.IsComplexLinear) :
    S.IsUniformlyExponentiallyStable ↔ gelfandRadius (S.complexLinearOperator hS 1) < 1 := by
  set B := S.complexLinearOperator hS 1
  constructor
  · intro hstab
    obtain ⟨ε, hε, M, hb⟩ := S.isUniformlyExponentiallyStable_iff.mp hstab
    have hle : gelfandRadius B ≤ Real.exp (-ε) := by
      refine gelfandRadius_le_of_bound (C := M) (Real.exp_nonneg (-ε)) fun n ↦ ?_
      have hpow : B ^ n = S.complexLinearOperator hS n := by
        simpa using S.complexLinearOperator_pow hS 1 n
      rw [hpow, S.norm_complexLinearOperator hS n, ← S.realOperator_coe n]
      calc ‖S.realOperator (n : ℝ)‖
          ≤ M * Real.exp (-ε * (n : ℝ)) := hb.bound (n : ℝ) (Nat.cast_nonneg n)
        _ = M * (Real.exp (-ε)) ^ n := by
            rw [← Real.exp_natCast_mul]
            ring_nf
    exact hle.trans_lt (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hε))
  · intro hlt
    set r : ℝ := (gelfandRadius B + 1) / 2
    have hr_gt : gelfandRadius B < r := by dsimp only [r]; linarith
    have hr_pos : 0 < r := (gelfandRadius_nonneg B).trans_lt hr_gt
    have hr_lt : r < 1 := by dsimp only [r]; linarith
    obtain ⟨C, -, hpow⟩ := norm_pow_le_mul_pow_of_gelfandRadius_lt B hr_gt
    have htend : Tendsto (fun n : ℕ ↦ C * r ^ n) atTop (𝓝 0) := by
      simpa only [mul_zero] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one hr_pos.le hr_lt).const_mul C
    obtain ⟨N, hN⟩ := eventually_atTop.mp (htend.eventually (gt_mem_nhds zero_lt_one))
    set n₀ : ℕ := max N 1
    have hn₀_pos : (0 : ℝ≥0) < (n₀ : ℝ≥0) := by
      exact_mod_cast lt_of_lt_of_le zero_lt_one (le_max_right N 1)
    have hnorm : ‖S n₀‖ < 1 := by
      have hBn : B ^ n₀ = S.complexLinearOperator hS n₀ := by
        simpa using S.complexLinearOperator_pow hS 1 n₀
      rw [← S.norm_complexLinearOperator hS n₀, ← hBn]
      exact (hpow n₀).trans_lt (hN n₀ (le_max_left N 1))
    exact S.isUniformlyExponentiallyStable_of_exists_norm_lt_one ⟨n₀, hn₀_pos, hnorm⟩

/-- **Spectral radius characterization of uniform exponential stability.** A complex-linear
`C₀`-semigroup `S` on a complex Banach space `X` is uniformly exponentially stable if and only if
`spectralRadius ℂ (S.complexLinearOperator hS 1) < 1`. -/
theorem isUniformlyExponentiallyStable_iff_spectralRadius_lt_one
    (S : StronglyContinuousSemigroup X) (hS : S.IsComplexLinear) :
    S.IsUniformlyExponentiallyStable ↔
      spectralRadius ℂ (S.complexLinearOperator hS 1) < 1 := by
  rw [S.isUniformlyExponentiallyStable_iff_gelfandRadius_lt_one hS,
    spectrum.spectralRadius_eq_gelfandRadius, ← ENNReal.ofReal_one,
    ENNReal.ofReal_lt_ofReal_iff zero_lt_one]

end SpectralRadiusStability

/-! ### Section 3: Engel–Nagel unit-circle spectral characterization of exponential dichotomy -/

section EngelNagel

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- Restriction of a complex-linear `C₀`-semigroup to an `S`-invariant complex submodule `W`,
retaining the `NormedSpace ℂ W` structure on the subtype `W`. -/
private def restrictComplexSubmodule (S : StronglyContinuousSemigroup X) (hS : S.IsComplexLinear)
    (W : Submodule ℂ X) (hW : ∀ t : ℝ≥0, ∀ x ∈ W, S t x ∈ W) :
    StronglyContinuousSemigroup W where
  toFun t :=
    (((S.complexLinearOperator hS t).comp W.subtypeL).codRestrict W
      (fun w ↦ by
        simpa only [ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply,
          S.complexLinearOperator_apply] using hW t (w : X) w.property)).restrictScalars ℝ
  map_zero' := by ext w; simp
  map_add' s t := by ext w; simp
  continuousAt_zero' w :=
    Topology.IsInducing.subtypeVal.continuousAt_iff.mpr <|
      (S.continuousAt_zero (w : X)).congr
        (Eventually.of_forall fun t ↦ (S.complexLinearOperator_apply hS t (w : X)).symm)

private theorem coe_restrictComplexSubmodule_apply (S : StronglyContinuousSemigroup X)
    (hS : S.IsComplexLinear) (W : Submodule ℂ X) (hW : ∀ t : ℝ≥0, ∀ x ∈ W, S t x ∈ W)
    (t : ℝ≥0) (w : W) :
    ((restrictComplexSubmodule S hS W hW t w : W) : X) = S t (w : X) := by
  change (S.complexLinearOperator hS t) (w : X) = S t (w : X)
  exact S.complexLinearOperator_apply hS t (w : X)

private theorem restrictComplexSubmodule_isComplexLinear (S : StronglyContinuousSemigroup X)
    (hS : S.IsComplexLinear) (W : Submodule ℂ X) (hW : ∀ t : ℝ≥0, ∀ x ∈ W, S t x ∈ W) :
    (restrictComplexSubmodule S hS W hW).IsComplexLinear := by
  rw [isComplexLinear_iff]
  intro t z w
  apply Subtype.ext
  rw [coe_restrictComplexSubmodule_apply, Submodule.coe_smul_of_tower,
    Submodule.coe_smul_of_tower, coe_restrictComplexSubmodule_apply, hS.map_smul]

private theorem coe_restrictComplexSubmodule_complexLinearOperator_apply
    (S : StronglyContinuousSemigroup X) (hS : S.IsComplexLinear)
    (W : Submodule ℂ X) (hW : ∀ t : ℝ≥0, ∀ x ∈ W, S t x ∈ W)
    (t : ℝ≥0) (w : W) :
    (((restrictComplexSubmodule S hS W hW).complexLinearOperator
      (restrictComplexSubmodule_isComplexLinear S hS W hW) t w : W) : X) = S t (w : X) := by
  rw [complexLinearOperator_apply, coe_restrictComplexSubmodule_apply]

/-- The range of a continuous idempotent linear map is closed. -/
private theorem isClosed_range_of_isIdempotentElem {P : X →L[ℂ] X} (hP : IsIdempotentElem P) :
    IsClosed (LinearMap.range P.toLinearMap : Set X) := by
  have heq : (LinearMap.range P.toLinearMap : Set X) = {x : X | P x = x} := by
    ext x
    refine ⟨?_, fun hx ↦ ⟨x, hx⟩⟩
    rintro ⟨y, rfl⟩
    exact DFunLike.congr_fun hP.eq y
  rw [heq]
  exact isClosed_eq P.continuous continuous_id

/-- If `B : X →L[ℂ] X` commutes with an idempotent `P : X →L[ℂ] X`, and the restrictions of `B`
to `range P` and `ker P` are units, then `B` is a unit in `X →L[ℂ] X`. -/
private theorem isUnit_of_isUnit_range_ker {B P : X →L[ℂ] X} (hP : IsIdempotentElem P)
    (hBP : B * P = P * B)
    (hBM : ∀ x ∈ LinearMap.range P.toLinearMap, B x ∈ LinearMap.range P.toLinearMap)
    (hBK : ∀ x ∈ LinearMap.ker P.toLinearMap, B x ∈ LinearMap.ker P.toLinearMap)
    (huM : IsUnit ((B.comp (LinearMap.range P.toLinearMap).subtypeL).codRestrict
      (LinearMap.range P.toLinearMap) fun x ↦ hBM (x : X) x.property))
    (huK : IsUnit ((B.comp (LinearMap.ker P.toLinearMap).subtypeL).codRestrict
      (LinearMap.ker P.toLinearMap) fun x ↦ hBK (x : X) x.property)) :
    IsUnit B := by
  let M := LinearMap.range P.toLinearMap
  let K := LinearMap.ker P.toLinearMap
  let B_M : M →L[ℂ] M := (B.comp M.subtypeL).codRestrict M fun x ↦ hBM (x : X) x.property
  let B_K : K →L[ℂ] K := (B.comp K.subtypeL).codRestrict K fun x ↦ hBK (x : X) x.property
  let R_M : M →L[ℂ] M := ((huM.unit⁻¹ : (M →L[ℂ] M)ˣ) : M →L[ℂ] M)
  let R_K : K →L[ℂ] K := ((huK.unit⁻¹ : (K →L[ℂ] K)ˣ) : K →L[ℂ] K)
  let P_M : X →L[ℂ] M := P.codRestrict M fun x ↦ ⟨x, rfl⟩
  let Q_K : X →L[ℂ] K := (1 - P).codRestrict K fun x ↦ by
    change P (x - P x) = 0
    have hPP : P (P x) = P x := DFunLike.congr_fun hP.eq x
    rw [ContinuousLinearMap.map_sub, hPP, sub_self]
  let R : X →L[ℂ] X := M.subtypeL ∘L R_M ∘L P_M + K.subtypeL ∘L R_K ∘L Q_K
  have hM_right : B_M * R_M = 1 := huM.mul_val_inv
  have hM_left : R_M * B_M = 1 := huM.val_inv_mul
  have hK_right : B_K * R_K = 1 := huK.mul_val_inv
  have hK_left : R_K * B_K = 1 := huK.val_inv_mul
  refine isUnit_iff_exists.mpr ⟨R, ?_, ?_⟩
  · refine ContinuousLinearMap.ext fun x ↦ ?_
    have h1 : B (R_M (P_M x)) = P x := congrArg Subtype.val (DFunLike.congr_fun hM_right (P_M x))
    have h2 : B (R_K (Q_K x)) = x - P x :=
      congrArg Subtype.val (DFunLike.congr_fun hK_right (Q_K x))
    change B ((R_M (P_M x) : X) + (R_K (Q_K x) : X)) = x
    rw [ContinuousLinearMap.map_add, h1, h2]
    abel
  · refine ContinuousLinearMap.ext fun x ↦ ?_
    have hPM_comm : P_M (B x) = B_M (P_M x) := by
      apply Subtype.ext
      change P (B x) = B (P x)
      simpa only [mul_apply_eq_comp] using DFunLike.congr_fun hBP.symm x
    have hQK_comm : Q_K (B x) = B_K (Q_K x) := by
      apply Subtype.ext
      have hcomm_x : P (B x) = B (P x) := by
        simpa only [mul_apply_eq_comp] using DFunLike.congr_fun hBP.symm x
      change B x - P (B x) = B (x - P x)
      rw [hcomm_x, ContinuousLinearMap.map_sub]
    have h1 : R_M (P_M (B x)) = P_M x := by
      rw [hPM_comm]
      exact DFunLike.congr_fun hM_left (P_M x)
    have h2 : R_K (Q_K (B x)) = Q_K x := by
      rw [hQK_comm]
      exact DFunLike.congr_fun hK_left (Q_K x)
    change (R_M (P_M (B x)) : X) + (R_K (Q_K (B x)) : X) = x
    rw [h1, h2]
    change P x + (x - P x) = x
    abel

private theorem mem_range_of_comm {S : StronglyContinuousSemigroup X} {hS : S.IsComplexLinear}
    {P : X →L[ℂ] X} (hcomm : ∀ t : ℝ≥0, S.complexLinearOperator hS t * P =
      P * S.complexLinearOperator hS t) :
    ∀ t : ℝ≥0, ∀ x ∈ LinearMap.range P.toLinearMap, S t x ∈ LinearMap.range P.toLinearMap := by
  rintro t _ ⟨y, rfl⟩
  refine ⟨S.complexLinearOperator hS t y, ?_⟩
  have hcy := DFunLike.congr_fun (hcomm t) y
  simp only [mul_apply_eq_comp, S.complexLinearOperator_apply] at hcy ⊢
  exact hcy.symm

private theorem mem_ker_of_comm {S : StronglyContinuousSemigroup X} {hS : S.IsComplexLinear}
    {P : X →L[ℂ] X} (hcomm : ∀ t : ℝ≥0, S.complexLinearOperator hS t * P =
      P * S.complexLinearOperator hS t) :
    ∀ t : ℝ≥0, ∀ x ∈ LinearMap.ker P.toLinearMap, S t x ∈ LinearMap.ker P.toLinearMap := by
  intro t x hx
  have hcx := DFunLike.congr_fun (hcomm t) x
  simp only [mul_apply_eq_comp, S.complexLinearOperator_apply] at hcx
  change P (S t x) = 0
  rw [← hcx, show P x = 0 from hx, ContinuousLinearMap.map_zero]

private theorem codRestrict_algebraMap_sub_eq {S : StronglyContinuousSemigroup X}
    (hS : S.IsComplexLinear) (W : Submodule ℂ X) (hW : ∀ t : ℝ≥0, ∀ x ∈ W, S t x ∈ W) (z : ℂ)
    (hBW : ∀ x ∈ W, (algebraMap ℂ (X →L[ℂ] X) z - S.complexLinearOperator hS 1) x ∈ W) :
    (((algebraMap ℂ (X →L[ℂ] X) z - S.complexLinearOperator hS 1).comp W.subtypeL).codRestrict W
      fun x ↦ hBW (x : X) x.property) =
      algebraMap ℂ (W →L[ℂ] W) z -
        (restrictComplexSubmodule S hS W hW).complexLinearOperator
          (restrictComplexSubmodule_isComplexLinear S hS W hW) 1 := by
  refine ContinuousLinearMap.ext fun x ↦ Subtype.ext ?_
  change (algebraMap ℂ (X →L[ℂ] X) z - S.complexLinearOperator hS 1) (x : X) =
    (((algebraMap ℂ (W →L[ℂ] W) z -
      (restrictComplexSubmodule S hS W hW).complexLinearOperator
        (restrictComplexSubmodule_isComplexLinear S hS W hW) 1) x : W) : X)
  rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, _root_.sub_apply,
    _root_.sub_apply, _root_.smul_apply, _root_.smul_apply, one_apply_eq_self,
    one_apply_eq_self, Submodule.coe_sub, Submodule.coe_smul_of_tower,
    S.complexLinearOperator_apply, coe_restrictComplexSubmodule_complexLinearOperator_apply]

/-- Forward direction of the Engel–Nagel characterization: exponential dichotomy implies that the
spectrum of `T(1)` is disjoint from the unit circle. -/
private theorem disjoint_spectrum_unitCircle_of_hasExponentialDichotomy [CompleteSpace X]
    {S : StronglyContinuousSemigroup X} {hS : S.IsComplexLinear}
    (hd : S.HasExponentialDichotomy hS) :
    Disjoint (spectrum ℂ (S.complexLinearOperator hS 1)) (Metric.sphere 0 1) := by
  obtain ⟨P, hP, N₀, hN₀, α, hα, hcomm, hstab, hunstab⟩ := hd
  set T := S.complexLinearOperator hS
  let M := LinearMap.range P.toLinearMap
  let K := LinearMap.ker P.toLinearMap
  have : CompleteSpace M := (isClosed_range_of_isIdempotentElem hP).completeSpace_coe
  have : CompleteSpace K := P.isClosed_ker.completeSpace_coe
  have hM_inv := mem_range_of_comm hcomm
  have hK_inv := mem_ker_of_comm hcomm
  let S_M := restrictComplexSubmodule S hS M hM_inv
  let hS_M := restrictComplexSubmodule_isComplexLinear S hS M hM_inv
  let T_M := S_M.complexLinearOperator hS_M
  have hSM_stab : S_M.IsUniformlyExponentiallyStable := by
    refine S_M.isUniformlyExponentiallyStable_iff.mpr ⟨α, hα, max 1 N₀, ?_⟩
    refine hasGrowthBound_of_bound (le_max_left 1 N₀) fun t ht ↦ ?_
    rw [S_M.realOperator_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
    have hcoe : (t.toNNReal : ℝ) = t := Real.coe_toNNReal t ht
    have hval : ‖S_M t.toNNReal x‖ = ‖S t.toNNReal (x : X)‖ := by
      rw [← Submodule.norm_coe, coe_restrictComplexSubmodule_apply]
    calc ‖S_M t.toNNReal x‖
        = ‖S t.toNNReal (x : X)‖ := hval
      _ ≤ N₀ * Real.exp (-α * (t.toNNReal : ℝ)) * ‖x‖ := hstab t.toNNReal x
      _ = N₀ * Real.exp (-α * t) * ‖x‖ := by rw [hcoe]
      _ ≤ max 1 N₀ * Real.exp (-α * t) * ‖x‖ := by gcongr; exact le_max_right 1 N₀
  have hrM : spectralRadius ℂ (T_M 1) < 1 :=
    (S_M.isUniformlyExponentiallyStable_iff_spectralRadius_lt_one hS_M).mp hSM_stab
  let S_K := restrictComplexSubmodule S hS K hK_inv
  let hS_K := restrictComplexSubmodule_isComplexLinear S hS K hK_inv
  let T_K := S_K.complexLinearOperator hS_K
  obtain ⟨e₁, he₁_eq, -⟩ := hunstab 1
  have he₁_TK : (e₁ : K →L[ℂ] K) = T_K 1 :=
    ContinuousLinearMap.ext fun x ↦ Subtype.ext <| by
      rw [ContinuousLinearEquiv.coe_coe, he₁_eq x,
        ← coe_restrictComplexSubmodule_complexLinearOperator_apply S hS K hK_inv 1 x]
  let U₁ : K →L[ℂ] K := (e₁.symm : K →L[ℂ] K)
  have hTK_U₁ : T_K 1 * U₁ = 1 := by
    rw [← he₁_TK]
    exact ContinuousLinearMap.ext fun x ↦ by
      simpa only [mul_apply_eq_comp, one_apply_eq_self, U₁, ContinuousLinearEquiv.coe_coe] using
        e₁.apply_symm_apply x
  have hU₁_TK : U₁ * T_K 1 = 1 := by
    rw [← he₁_TK]
    exact ContinuousLinearMap.ext fun x ↦ by
      simpa only [mul_apply_eq_comp, one_apply_eq_self, U₁, ContinuousLinearEquiv.coe_coe] using
        e₁.symm_apply_apply x
  have hcomm_U₁ : Commute U₁ (T_K 1) := hU₁_TK.trans hTK_U₁.symm
  have hU₁_pow_norm : ∀ n : ℕ, ‖U₁ ^ n‖ ≤ N₀ * (Real.exp (-α)) ^ n := fun n ↦ by
    obtain ⟨en, hen_eq, hen_inv⟩ := hunstab n
    have hen_TKn : (en : K →L[ℂ] K) = (T_K 1) ^ n := by
      have hpow : (T_K 1) ^ n = T_K n := by simpa using S_K.complexLinearOperator_pow hS_K 1 n
      rw [hpow]
      exact ContinuousLinearMap.ext fun x ↦ Subtype.ext <| by
        rw [ContinuousLinearEquiv.coe_coe, hen_eq x,
          ← coe_restrictComplexSubmodule_complexLinearOperator_apply S hS K hK_inv n x]
    have hUn_eq : U₁ ^ n = (en.symm : K →L[ℂ] K) := by
      have hmul1 : (U₁ ^ n) * ((T_K 1) ^ n) = 1 := by rw [← hcomm_U₁.mul_pow, hU₁_TK, one_pow]
      have hmul2 : (en : K →L[ℂ] K) * (en.symm : K →L[ℂ] K) = 1 :=
        ContinuousLinearMap.ext fun x ↦ by
          simpa only [mul_apply_eq_comp, one_apply_eq_self, ContinuousLinearEquiv.coe_coe] using
            en.apply_symm_apply x
      calc U₁ ^ n = (U₁ ^ n) * ((en : K →L[ℂ] K) * (en.symm : K →L[ℂ] K)) := by rw [hmul2, mul_one]
        _ = ((U₁ ^ n) * ((T_K 1) ^ n)) * (en.symm : K →L[ℂ] K) := by rw [hen_TKn, mul_assoc]
        _ = (en.symm : K →L[ℂ] K) := by rw [hmul1, one_mul]
    rw [hUn_eq]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
    calc ‖en.symm x‖ ≤ N₀ * Real.exp (-α * (n : ℝ)) * ‖x‖ := hen_inv x
      _ = N₀ * (Real.exp (-α)) ^ n * ‖x‖ := by rw [← Real.exp_natCast_mul]; ring_nf
  have hrU : spectralRadius ℂ U₁ < 1 := by
    rw [spectrum.spectralRadius_eq_gelfandRadius, ← ENNReal.ofReal_one,
      ENNReal.ofReal_lt_ofReal_iff zero_lt_one]
    exact (gelfandRadius_le_of_bound (C := N₀) (Real.exp_nonneg (-α)) hU₁_pow_norm).trans_lt
      (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hα))
  rw [Set.disjoint_right]
  intro z hz hz_spec
  have hz_norm : ‖z‖ = 1 := mem_sphere_zero_iff_norm.mp hz
  have hz_ne : z ≠ 0 := norm_ne_zero_iff.mp (hz_norm.symm ▸ one_ne_zero)
  have hz_nnnorm : (‖z‖₊ : ℝ≥0∞) = 1 := by
    rw [ENNReal.coe_eq_one, ← NNReal.coe_eq_one, coe_nnNorm, hz_norm]
  have hz_inv_nnnorm : (‖z⁻¹‖₊ : ℝ≥0∞) = 1 := by
    rw [ENNReal.coe_eq_one, ← NNReal.coe_eq_one, coe_nnNorm, norm_inv, hz_norm, inv_one]
  have huM : IsUnit (algebraMap ℂ (M →L[ℂ] M) z - T_M 1) :=
    spectrum.mem_resolventSet_of_spectralRadius_lt (hrM.trans_eq hz_nnnorm.symm)
  have huU : IsUnit (algebraMap ℂ (K →L[ℂ] K) z⁻¹ - U₁) :=
    spectrum.mem_resolventSet_of_spectralRadius_lt (hrU.trans_eq hz_inv_nnnorm.symm)
  have huTK1 : IsUnit (T_K 1) := he₁_TK ▸ e₁.toUnit.isUnit
  have hu_smul : IsUnit ((-z) • T_K 1) := by
    rw [Algebra.smul_def]
    exact ((Units.mk0 (-z) (neg_ne_zero.mpr hz_ne)).isUnit.map
      (algebraMap ℂ (K →L[ℂ] K))).mul huTK1
  have hfac : ((-z) • T_K 1) * (algebraMap ℂ (K →L[ℂ] K) z⁻¹ - U₁) =
      algebraMap ℂ (K →L[ℂ] K) z - T_K 1 := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, mul_sub,
      smul_mul_smul_comm, mul_one, smul_mul_assoc, hTK_U₁, neg_mul, mul_inv_cancel₀ hz_ne,
      neg_one_smul, neg_smul, sub_neg_eq_add, neg_add_eq_sub]
  have huK : IsUnit (algebraMap ℂ (K →L[ℂ] K) z - T_K 1) := hfac ▸ hu_smul.mul huU
  let B : X →L[ℂ] X := algebraMap ℂ (X →L[ℂ] X) z - T 1
  have hBP : B * P = P * B := by
    dsimp only [B]
    rw [sub_mul, mul_sub, Algebra.commutes z P, hcomm 1]
  have hBM : ∀ x ∈ M, B x ∈ M := fun x hx ↦
    M.sub_mem (M.smul_mem z hx) (by
      change S.complexLinearOperator hS 1 x ∈ M
      rw [S.complexLinearOperator_apply]
      exact hM_inv 1 x hx)
  have hBK : ∀ x ∈ K, B x ∈ K := fun x hx ↦
    K.sub_mem (K.smul_mem z hx) (by
      change S.complexLinearOperator hS 1 x ∈ K
      rw [S.complexLinearOperator_apply]
      exact hK_inv 1 x hx)
  exact hz_spec (isUnit_of_isUnit_range_ker hP hBP hBM hBK
    (codRestrict_algebraMap_sub_eq hS M hM_inv z hBM ▸ huM)
    (codRestrict_algebraMap_sub_eq hS K hK_inv z hBK ▸ huK))

variable [CompleteSpace X]

/-- The unit circle `circleCycle 0 1` is a spectral cycle for `σ(B) ∩ ball 0 1` whenever `σ(B)`
is disjoint from `sphere 0 1`. -/
private theorem isSpectralCycle_unitCircle {B : X →L[ℂ] X}
    (hdisj : Disjoint (spectrum ℂ B) (Metric.sphere 0 1)) :
    (B.toLinearMap.toPMap ⊤).IsSpectralCycle (spectrum ℂ B ∩ Metric.ball 0 1)
      (TauCeti.Contour.circleCycle 0 1) where
  isIn_resolventSet := by
    rw [TauCeti.Contour.Cycle.isIn_iff, TauCeti.Contour.Cycle.trace_circleCycle, abs_one]
    intro z hz
    rw [ContinuousLinearMap.mem_continuousResolventSet_toPMap_top_iff]
    exact not_not.mp (Set.disjoint_right.mp hdisj hz)
  subset_spectrum := by
    rw [ContinuousLinearMap.spectrum_toPMap_top]
    exact Set.inter_subset_left
  isCompact := by
    have heq : spectrum ℂ B ∩ Metric.ball 0 1 = spectrum ℂ B ∩ Metric.closedBall 0 1 := by
      ext z
      simp only [Set.mem_inter_iff, mem_ball_zero_iff, mem_closedBall_zero_iff]
      refine ⟨fun ⟨hz, hlt⟩ ↦ ⟨hz, hlt.le⟩, fun ⟨hz, hle⟩ ↦ ⟨hz, hle.lt_of_ne fun heq1 ↦ ?_⟩⟩
      exact Set.disjoint_left.mp hdisj hz (mem_sphere_zero_iff_norm.mpr heq1)
    rw [heq]
    exact (spectrum.isCompact ℂ B).inter_right Metric.isClosed_closedBall
  isClosed_sdiff := by
    rw [ContinuousLinearMap.spectrum_toPMap_top]
    have heq : spectrum ℂ B \ (spectrum ℂ B ∩ Metric.ball 0 1) =
        spectrum ℂ B ∩ (Metric.ball 0 1)ᶜ := by
      ext z
      simp only [Set.mem_sdiff, Set.mem_inter_iff, Set.mem_compl_iff]
      tauto
    rw [heq]
    exact (spectrum.isClosed ℂ B).inter Metric.isOpen_ball.isClosed_compl
  windingNumber_eq_one s hs :=
    TauCeti.Contour.Cycle.windingNumber_circleCycle_eq_one_of_dist_lt hs.2
  windingNumber_eq_zero s hs := by
    rw [ContinuousLinearMap.spectrum_toPMap_top] at hs
    have hge : 1 ≤ dist s 0 := not_lt.mp fun hlt ↦ hs.2 ⟨hs.1, hlt⟩
    have hne : dist s 0 ≠ 1 := fun heq1 ↦
      Set.disjoint_left.mp hdisj hs.1 (Metric.mem_sphere.mpr heq1)
    exact TauCeti.Contour.Cycle.windingNumber_circleCycle_eq_zero_of_lt_dist zero_le_one
      (lt_of_le_of_ne hge hne.symm)

/-- Any continuous linear operator `D` commuting with `B` commutes with the Riesz projection of
`B.toLinearMap.toPMap ⊤` along a cycle in its resolvent set. -/
private theorem commute_rieszProjection_toPMap_top {B D : X →L[ℂ] X} {C : TauCeti.Contour.Cycle}
    (hC : C.IsIn (B.toLinearMap.toPMap ⊤).continuousResolventSet) (hDB : Commute D B) :
    D * (B.toLinearMap.toPMap ⊤).rieszProjection C =
      (B.toLinearMap.toPMap ⊤).rieszProjection C * D := by
  let A : X →ₗ.[ℂ] X := B.toLinearMap.toPMap ⊤
  have hcont : ContinuousOn (fun s ↦ (1 : ℂ) • A.resolvent s) (TauCeti.Contour.Cycle.trace C) :=
    (A.analyticOnNhd_resolvent.continuousOn.mono
      (TauCeti.Contour.Cycle.isIn_iff.mp hC)).const_smul (1 : ℂ)
  have hl := TauCeti.Contour.Cycle.integral_comp_comm
    (f := fun s ↦ (1 : ℂ) • A.resolvent s)
    (fun _ hγ ↦ TauCeti.Contour.Cycle.intervalIntegrable_of_mem_support hcont hγ)
    (ContinuousLinearMap.mul ℂ (X →L[ℂ] X) D)
  have hr := TauCeti.Contour.Cycle.integral_comp_comm
    (f := fun s ↦ (1 : ℂ) • A.resolvent s)
    (fun _ hγ ↦ TauCeti.Contour.Cycle.intervalIntegrable_of_mem_support hcont hγ)
    ((ContinuousLinearMap.mul ℂ (X →L[ℂ] X)).flip D)
  simp only [ContinuousLinearMap.mul_apply', ContinuousLinearMap.flip_apply] at hl hr
  change D * A.rieszProjection C = A.rieszProjection C * D
  rw [LinearPMap.rieszProjection_def, LinearPMap.rieszIntegral_def, mul_smul_comm, smul_mul_assoc,
    ← hl, ← hr]
  congr 1
  refine TauCeti.Contour.Cycle.integral_congr fun s hs ↦ ?_
  rw [one_smul]
  have hsA : s ∈ A.continuousResolventSet := TauCeti.Contour.Cycle.isIn_iff.mp hC hs
  have hsB : s ∈ _root_.resolventSet ℂ B :=
    (ContinuousLinearMap.mem_continuousResolventSet_toPMap_top_iff B s).mp hsA
  have hres : A.resolvent s = ((hsB.unit⁻¹ : (X →L[ℂ] X)ˣ) : X →L[ℂ] X) := by
    rw [ContinuousLinearMap.resolvent_toPMap_top B hsB, spectrum.resolvent_eq hsB,
      ← Ring.inverse_unit hsB.unit]
  rw [hres]
  have hcomm_s : Commute D (algebraMap ℂ (X →L[ℂ] X) s) := (Algebra.commutes s D).symm
  have hcomm_shift : Commute D (hsB.unit : X →L[ℂ] X) := hcomm_s.sub_right hDB
  exact (hcomm_shift.units_inv_right).eq

/-- On any complex Banach space `Y`, if every spectral value of `U : Y →L[ℂ] Y` lies strictly
inside the unit disc, then `spectralRadius ℂ U < 1`. -/
private theorem spectralRadius_lt_one_of_forall_norm_lt_one {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y] (U : Y →L[ℂ] Y)
    (hU : ∀ z ∈ spectrum ℂ U, ‖z‖ < 1) :
    spectralRadius ℂ U < 1 := by
  rcases subsingleton_or_nontrivial Y with hsub | hnontriv
  · rw [spectralRadius_of_subsingleton]
    exact zero_lt_one
  · have : Nontrivial (Y →L[ℂ] Y) := by
      obtain ⟨y, hy⟩ := exists_ne (0 : Y)
      exact ⟨⟨1, 0, fun h ↦ hy (by simpa using DFunLike.congr_fun h y)⟩⟩
    exact_mod_cast spectrum.spectralRadius_lt_of_forall_lt U (r := 1) fun z hz ↦ by
      exact_mod_cast hU z hz

/-- If every spectral point of the time-one operator of a complex-linear `C₀`-semigroup `S_K` on a
complex Banach space `Y` has norm strictly greater than `1`, then `S_K t` is invertible at every
time `t ≥ 0` with exponentially decaying inverses. -/
private theorem exists_equiv_decay_of_spectrum_gt_one {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
    (S_K : StronglyContinuousSemigroup Y) (hS_K : S_K.IsComplexLinear)
    (hspec : ∀ z ∈ spectrum ℂ (S_K.complexLinearOperator hS_K 1), 1 < ‖z‖) :
    ∃ N₂ : ℝ, 0 < N₂ ∧ ∃ α₂ : ℝ, 0 < α₂ ∧
      ∀ t : ℝ≥0, ∃ et : Y ≃L[ℂ] Y,
        (∀ x : Y, et x = S_K t x) ∧
        ∀ x : Y, ‖et.symm x‖ ≤ N₂ * Real.exp (-α₂ * (t : ℝ)) * ‖x‖ := by
  let T_K := S_K.complexLinearOperator hS_K
  have h0_not : (0 : ℂ) ∉ spectrum ℂ (T_K 1) := fun h0 ↦ by
    have := hspec 0 h0; rw [norm_zero] at this; linarith
  have hu1 : IsUnit (T_K 1) := by
    rwa [spectrum.mem_iff, _root_.map_zero, zero_sub, IsUnit.neg_iff, not_not] at h0_not
  let u₁ : (Y →L[ℂ] Y)ˣ := hu1.unit
  let V : Y →L[ℂ] Y := ((u₁⁻¹ : (Y →L[ℂ] Y)ˣ) : Y →L[ℂ] Y)
  have hgV : gelfandRadius V < 1 := by
    have hrV : spectralRadius ℂ V < 1 := by
      refine spectralRadius_lt_one_of_forall_norm_lt_one V fun w hw ↦ ?_
      have hw_inv : w⁻¹ ∈ spectrum ℂ (T_K 1) := by
        have hmem' : w⁻¹ ∈ spectrum ℂ (u₁ : Y →L[ℂ] Y) := spectrum.inv₀_mem_inv_iff.mpr hw
        simpa [u₁] using hmem'
      have hgt : 1 < ‖w⁻¹‖ := hspec w⁻¹ hw_inv
      rw [norm_inv] at hgt
      have hw_pos : 0 < ‖w‖ := by
        by_contra! hle
        rw [le_antisymm hle (norm_nonneg w), inv_zero] at hgt
        linarith
      exact (inv_lt_inv₀ (by norm_num : (0 : ℝ) < 1) hw_pos).mp (by simpa using hgt)
    rwa [spectrum.spectralRadius_eq_gelfandRadius, ← ENNReal.ofReal_one,
      ENNReal.ofReal_lt_ofReal_iff zero_lt_one] at hrV
  set ρ : ℝ := (gelfandRadius V + 1) / 2
  have hρ_gt : gelfandRadius V < ρ := by dsimp only [ρ]; linarith
  have hρ_pos : 0 < ρ := (gelfandRadius_nonneg V).trans_lt hρ_gt
  have hρ_lt1 : ρ < 1 := by dsimp only [ρ]; linarith
  set α₂ : ℝ := -Real.log ρ
  have hα₂_pos : 0 < α₂ := neg_pos.mpr (Real.log_neg hρ_pos hρ_lt1)
  have hexp_α₂ : Real.exp (-α₂) = ρ := by dsimp only [α₂]; rw [neg_neg, Real.exp_log hρ_pos]
  obtain ⟨K₁, hK₁_pos, hV_pow⟩ := norm_pow_le_mul_pow_of_gelfandRadius_lt V hρ_gt
  obtain ⟨ω_K, M_K, hb_K⟩ := S_K.existsGrowthBound
  set K₀ : ℝ := M_K * Real.exp (max ω_K 0 * 1)
  have hK₀_pos : 0 < K₀ := mul_pos (zero_lt_one.trans_le hb_K.one_le) (Real.exp_pos _)
  refine ⟨K₀ * K₁, mul_pos hK₀_pos hK₁_pos, α₂, hα₂_pos, fun t ↦ ?_⟩
  set n : ℕ := ⌊(t : ℝ)⌋₊ + 1
  have ht_lt_n : (t : ℝ) < (n : ℝ) := by
    simpa [n, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one (t : ℝ)
  have ht_le_n : t ≤ (n : ℝ≥0) := by exact_mod_cast ht_lt_n.le
  set s : ℝ≥0 := (n : ℝ≥0) - t
  have hs_le_one : (s : ℝ) ≤ 1 := by
    have hcoe : (s : ℝ) = (n : ℝ) - (t : ℝ) := NNReal.coe_sub ht_le_n
    have hfl : (⌊(t : ℝ)⌋₊ : ℝ) ≤ (t : ℝ) := Nat.floor_le t.coe_nonneg
    have hn_coe : (n : ℝ) = (⌊(t : ℝ)⌋₊ : ℝ) + 1 := by simp [n]
    linarith
  have hpow : (T_K 1) ^ n = T_K n := by simpa using S_K.complexLinearOperator_pow hS_K 1 n
  have hTK_ts : T_K t * T_K s = (T_K 1) ^ n := by
    rw [hpow, ContinuousLinearMap.mul_def, ← S_K.complexLinearOperator_add hS_K,
      add_tsub_cancel_of_le ht_le_n]
  have hTK_st : T_K s * T_K t = (T_K 1) ^ n := by
    rw [hpow, ContinuousLinearMap.mul_def, ← S_K.complexLinearOperator_add hS_K,
      tsub_add_cancel_of_le ht_le_n]
  have hTK1_V_pow : (T_K 1) ^ n * V ^ n = 1 := by
    change (u₁ : Y →L[ℂ] Y) ^ n * ((u₁⁻¹ : (Y →L[ℂ] Y)ˣ) : Y →L[ℂ] Y) ^ n = 1
    rw [← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, ← Units.val_mul,
      inv_pow, mul_inv_cancel, Units.val_one]
  have hV_TK1_pow : V ^ n * (T_K 1) ^ n = 1 := by
    change ((u₁⁻¹ : (Y →L[ℂ] Y)ˣ) : Y →L[ℂ] Y) ^ n * (u₁ : Y →L[ℂ] Y) ^ n = 1
    rw [← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, ← Units.val_mul,
      inv_pow, inv_mul_cancel, Units.val_one]
  have hcomm_s_V : Commute (T_K s) (V ^ n) := by
    have hcomm1 : Commute (T_K s) (u₁ : Y →L[ℂ] Y) := by
      change T_K s * T_K 1 = T_K 1 * T_K s
      rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def,
        ← S_K.complexLinearOperator_add hS_K, ← S_K.complexLinearOperator_add hS_K, add_comm]
    exact (hcomm1.units_inv_right).pow_right n
  let Wt : Y →L[ℂ] Y := T_K s * V ^ n
  have hright_t : (T_K t).comp Wt = ContinuousLinearMap.id ℂ Y := by
    rw [← ContinuousLinearMap.mul_def, ← ContinuousLinearMap.one_def, ← mul_assoc, hTK_ts,
      hTK1_V_pow]
  have hleft_t : Wt.comp (T_K t) = ContinuousLinearMap.id ℂ Y := by
    rw [← ContinuousLinearMap.mul_def, ← ContinuousLinearMap.one_def]
    dsimp only [Wt]
    rw [hcomm_s_V.eq, mul_assoc, hTK_st, hV_TK1_pow]
  let et : Y ≃L[ℂ] Y := ContinuousLinearEquiv.ofContinuousLinearMap (T_K t) Wt hright_t hleft_t
  refine ⟨et, fun x ↦ S_K.complexLinearOperator_apply hS_K t x, fun x ↦ ?_⟩
  have hTKs_norm : ‖T_K s‖ ≤ K₀ := by
    rw [S_K.norm_complexLinearOperator hS_K s, ← S_K.realOperator_coe s]
    exact hb_K.norm_le_mul_exp_max_zero_mul_of_le s.coe_nonneg hs_le_one
  have hVn_norm : ‖V ^ n‖ ≤ K₁ * Real.exp (-α₂ * (t : ℝ)) := by
    calc ‖V ^ n‖ ≤ K₁ * ρ ^ n := hV_pow n
      _ = K₁ * Real.exp (-α₂ * (n : ℝ)) := by rw [← hexp_α₂, ← Real.exp_natCast_mul]; ring_nf
      _ ≤ K₁ * Real.exp (-α₂ * (t : ℝ)) :=
          mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.mpr
              (mul_le_mul_of_nonpos_left ht_lt_n.le (neg_nonpos.mpr hα₂_pos.le)))
            hK₁_pos.le
  have hWt_norm : ‖Wt‖ ≤ (K₀ * K₁) * Real.exp (-α₂ * (t : ℝ)) := by
    calc ‖T_K s * V ^ n‖ ≤ ‖T_K s‖ * ‖V ^ n‖ := norm_mul_le _ _
      _ ≤ K₀ * (K₁ * Real.exp (-α₂ * (t : ℝ))) :=
          mul_le_mul hTKs_norm hVn_norm (norm_nonneg _) hK₀_pos.le
      _ = (K₀ * K₁) * Real.exp (-α₂ * (t : ℝ)) := by ring
  exact (Wt.le_opNorm x).trans (mul_le_mul_of_nonneg_right hWt_norm (norm_nonneg x))

/-- Backward direction of the Engel–Nagel characterization: if `σ(T(1))` is disjoint from the unit
circle, the Dunford–Riesz spectral projection along `circleCycle 0 1` yields an exponential
dichotomy for `S`. -/
private theorem hasExponentialDichotomy_of_disjoint_spectrum_unitCircle
    {S : StronglyContinuousSemigroup X} {hS : S.IsComplexLinear}
    (hdisj : Disjoint (spectrum ℂ (S.complexLinearOperator hS 1)) (Metric.sphere 0 1)) :
    S.HasExponentialDichotomy hS := by
  set T := S.complexLinearOperator hS
  let A : X →ₗ.[ℂ] X := (T 1).toLinearMap.toPMap ⊤
  set W : Set ℂ := spectrum ℂ (T 1) ∩ Metric.ball 0 1
  let C : TauCeti.Contour.Cycle := TauCeti.Contour.circleCycle 0 1
  have hC : A.IsSpectralCycle W C := isSpectralCycle_unitCircle hdisj
  let P : X →L[ℂ] X := A.rieszProjection C
  have hP : IsIdempotentElem P := LinearPMap.rieszProjection_mul_self hC
  have hcomm : ∀ t : ℝ≥0, T t * P = P * T t := fun t ↦ by
    refine commute_rieszProjection_toPMap_top hC.isIn_resolventSet ?_
    change T t * T 1 = T 1 * T t
    rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def, ← S.complexLinearOperator_add hS,
      ← S.complexLinearOperator_add hS, add_comm]
  let M := LinearMap.range P.toLinearMap
  let K := LinearMap.ker P.toLinearMap
  have : CompleteSpace M := (LinearPMap.isClosed_range_rieszProjection hC).completeSpace_coe
  have : CompleteSpace K := (LinearPMap.isClosed_ker_rieszProjection A C).completeSpace_coe
  have hM_inv := mem_range_of_comm hcomm
  have hK_inv := mem_ker_of_comm hcomm
  let S_M := restrictComplexSubmodule S hS M hM_inv
  let hS_M := restrictComplexSubmodule_isComplexLinear S hS M hM_inv
  let T_M := S_M.complexLinearOperator hS_M
  have hTM1_eq : T_M 1 = LinearPMap.spectralPartOnRange hC :=
    ContinuousLinearMap.ext fun y ↦ Subtype.ext <| by
      rw [coe_restrictComplexSubmodule_complexLinearOperator_apply,
        LinearPMap.coe_spectralPartOnRange_apply]
      exact (S.complexLinearOperator_apply hS 1 (y : X)).symm
  have hrM : spectralRadius ℂ (T_M 1) < 1 :=
    spectralRadius_lt_one_of_forall_norm_lt_one (T_M 1) fun z hz ↦ by
      rw [hTM1_eq, LinearPMap.spectrum_spectralPartOnRange hC] at hz
      exact mem_ball_zero_iff.mp hz.2
  obtain ⟨α₁, hα₁, N₁, hb_M⟩ := S_M.isUniformlyExponentiallyStable_iff.mp
    ((S_M.isUniformlyExponentiallyStable_iff_spectralRadius_lt_one hS_M).mpr hrM)
  let S_K := restrictComplexSubmodule S hS K hK_inv
  let hS_K := restrictComplexSubmodule_isComplexLinear S hS K hK_inv
  let T_K := S_K.complexLinearOperator hS_K
  have hTK1_pmap : (T_K 1).toLinearMap.toPMap ⊤ =
      LinearPMap.spectralPartOnKer hC.isIn_resolventSet := by
    apply LinearPMap.ext
    · ext x
      rw [LinearMap.toPMap_domain, LinearPMap.mem_spectralPartOnKer_domain]
      simp [A]
    · intro x _ hg
      apply Subtype.ext
      have hker := (LinearPMap.coe_spectralPartOnKer_apply hC.isIn_resolventSet ⟨x, hg⟩).symm
      have hA : A ⟨(x : X), Submodule.mem_top⟩ = S 1 (x : X) := S.complexLinearOperator_apply hS 1 _
      have hTK : (((T_K 1).toLinearMap.toPMap ⊤ ⟨x, Submodule.mem_top⟩ : K) : X) = S 1 (x : X) :=
        coe_restrictComplexSubmodule_complexLinearOperator_apply S hS K hK_inv 1 x
      exact hTK.trans (hA.symm.trans hker)
  have hspec_K_gt_one : ∀ z ∈ spectrum ℂ (T_K 1), 1 < ‖z‖ := by
    intro z hz
    rw [← ContinuousLinearMap.spectrum_toPMap_top (T_K 1), hTK1_pmap,
      LinearPMap.spectrum_spectralPartOnKer hC, ContinuousLinearMap.spectrum_toPMap_top] at hz
    have hge : 1 ≤ ‖z‖ := not_lt.mp fun hlt ↦ hz.2 ⟨hz.1, mem_ball_zero_iff.mpr hlt⟩
    have hne : ‖z‖ ≠ 1 := fun heq1 ↦
      Set.disjoint_left.mp hdisj hz.1 (mem_sphere_zero_iff_norm.mpr heq1)
    exact lt_of_le_of_ne hge hne.symm
  obtain ⟨N₂, hN₂, α₂, hα₂, hunstab_K⟩ :=
    exists_equiv_decay_of_spectrum_gt_one S_K hS_K hspec_K_gt_one
  set N : ℝ := max N₁ N₂
  set α : ℝ := min α₁ α₂
  have hN_pos : 0 < N := (zero_lt_one.trans_le hb_M.one_le).trans_le (le_max_left _ _)
  have hα_pos : 0 < α := lt_min hα₁ hα₂
  refine ⟨P, hP, N, hN_pos, α, hα_pos, hcomm, fun t x ↦ ?_, fun t ↦ ?_⟩
  · have hexp_le : Real.exp (-α₁ * (t : ℝ)) ≤ Real.exp (-α * (t : ℝ)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left α₁ α₂))
        t.coe_nonneg)
    have hval : ‖S t (x : X)‖ = ‖S_M t x‖ := by
      rw [← Submodule.norm_coe (S_M t x), coe_restrictComplexSubmodule_apply]
    calc ‖S t (x : X)‖ = ‖S_M t x‖ := hval
      _ ≤ ‖S_M t‖ * ‖x‖ := (S_M t).le_opNorm x
      _ ≤ (N₁ * Real.exp (-α₁ * (t : ℝ))) * ‖x‖ :=
          mul_le_mul_of_nonneg_right
            (by simpa only [S_M.realOperator_coe] using hb_M.bound (t : ℝ) t.coe_nonneg)
            (norm_nonneg x)
      _ ≤ N * Real.exp (-α * (t : ℝ)) * ‖x‖ := by gcongr; exact le_max_left _ _
  · obtain ⟨et, het_eq, het_inv⟩ := hunstab_K t
    have hexp_le : Real.exp (-α₂ * (t : ℝ)) ≤ Real.exp (-α * (t : ℝ)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right α₁ α₂))
        t.coe_nonneg)
    refine ⟨et, fun x ↦ ?_, fun x ↦ (het_inv x).trans ?_⟩
    · rw [het_eq x, coe_restrictComplexSubmodule_apply]
    · gcongr
      exact le_max_right _ _

/-- **Engel–Nagel spectral characterization of exponential dichotomy.** A complex-linear
`C₀`-semigroup `S` on a complex Banach space `X` admits an exponential dichotomy if and only if
the spectrum of its time-one operator `S.complexLinearOperator hS 1` is disjoint from the unit
circle `Metric.sphere 0 1`. -/
theorem hasExponentialDichotomy_iff_disjoint_spectrum_unitCircle
    (S : StronglyContinuousSemigroup X) (hS : S.IsComplexLinear) :
    S.HasExponentialDichotomy hS ↔
      Disjoint (spectrum ℂ (S.complexLinearOperator hS 1)) (Metric.sphere 0 1) :=
  ⟨disjoint_spectrum_unitCircle_of_hasExponentialDichotomy,
    hasExponentialDichotomy_of_disjoint_spectrum_unitCircle⟩

/-- Resolvent-set formulation of the Engel–Nagel spectral characterization: `S` admits an
exponential dichotomy if and only if `Metric.sphere 0 1 ⊆ resolventSet ℂ (T 1)`. -/
theorem hasExponentialDichotomy_iff_sphere_subset_resolventSet
    (S : StronglyContinuousSemigroup X) (hS : S.IsComplexLinear) :
    S.HasExponentialDichotomy hS ↔
      Metric.sphere (0 : ℂ) 1 ⊆ _root_.resolventSet ℂ (S.complexLinearOperator hS 1) := by
  rw [S.hasExponentialDichotomy_iff_disjoint_spectrum_unitCircle hS, Set.disjoint_right]
  refine ⟨fun h z hz ↦ not_not.mp (h hz), fun h z hz hspec ↦ hspec (h hz)⟩

end EngelNagel

/-! ### Section 4: Operator-norm persistence of exponential dichotomy and stability -/

section NormPersistence

/-- **Operator-norm persistence of exponential dichotomy at `t = 1`.** If a complex-linear
`C₀`-semigroup `S₁` on a complex Banach space `X` admits an exponential dichotomy, then there
exists `δ > 0` such that every complex-linear `C₀`-semigroup `S₂` on `X` with
`‖S₁.complexLinearOperator hS₁ 1 - S₂.complexLinearOperator hS₂ 1‖ < δ` also admits an exponential
dichotomy. -/
theorem HasExponentialDichotomy.exists_delta_hasExponentialDichotomy
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    {S₁ : StronglyContinuousSemigroup X} {hS₁ : S₁.IsComplexLinear}
    (h₁ : S₁.HasExponentialDichotomy hS₁) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ (S₂ : StronglyContinuousSemigroup X) (hS₂ : S₂.IsComplexLinear),
        ‖S₁.complexLinearOperator hS₁ 1 - S₂.complexLinearOperator hS₂ 1‖ < δ →
        S₂.HasExponentialDichotomy hS₂ := by
  set B₁ := S₁.complexLinearOperator hS₁ 1
  have hsphere : Metric.sphere (0 : ℂ) 1 ⊆ _root_.resolventSet ℂ B₁ :=
    (S₁.hasExponentialDichotomy_iff_sphere_subset_resolventSet hS₁).mp h₁
  have hcont : ContinuousOn (fun z : ℂ ↦ ‖_root_.resolvent B₁ z‖) (Metric.sphere (0 : ℂ) 1) :=
    continuous_norm.comp_continuousOn ((spectrum.differentiableOn_resolvent B₁).continuousOn.mono
      hsphere)
  have hne : (Metric.sphere (0 : ℂ) 1).Nonempty := ⟨1, by simp⟩
  obtain ⟨z₀, -, hz₀_max⟩ := (isCompact_sphere (0 : ℂ) 1).exists_isMaxOn hne hcont
  set K : ℝ := ‖_root_.resolvent B₁ z₀‖ + 1
  have hK_pos : 0 < K := by
    dsimp only [K]
    positivity
  refine ⟨K⁻¹, inv_pos.mpr hK_pos, fun S₂ hS₂ hdist ↦ ?_⟩
  set B₂ := S₂.complexLinearOperator hS₂ 1
  refine (S₂.hasExponentialDichotomy_iff_sphere_subset_resolventSet hS₂).mpr fun z hz ↦ ?_
  have hz₁ : z ∈ _root_.resolventSet ℂ B₁ := hsphere hz
  have hR_le : ‖_root_.resolvent B₁ z‖ ≤ K :=
    (isMaxOn_iff.mp hz₀_max z hz).trans (lt_add_one _).le
  have hprod_lt : ‖_root_.resolvent B₁ z * (B₂ - B₁)‖ < 1 := by
    calc ‖_root_.resolvent B₁ z * (B₂ - B₁)‖
        ≤ ‖_root_.resolvent B₁ z‖ * ‖B₂ - B₁‖ := norm_mul_le _ _
      _ ≤ K * ‖B₁ - B₂‖ := by
          rw [norm_sub_rev]
          exact mul_le_mul_of_nonneg_right hR_le (norm_nonneg _)
      _ < K * K⁻¹ := mul_lt_mul_of_pos_left hdist hK_pos
      _ = 1 := mul_inv_cancel₀ hK_pos.ne'
  have hu_sub : IsUnit (1 - _root_.resolvent B₁ z * (B₂ - B₁)) :=
    isUnit_one_sub_of_norm_lt_one hprod_lt
  have hfac : (algebraMap ℂ (X →L[ℂ] X) z - B₁) * (1 - _root_.resolvent B₁ z * (B₂ - B₁)) =
      algebraMap ℂ (X →L[ℂ] X) z - B₂ := by
    have hmul : (algebraMap ℂ (X →L[ℂ] X) z - B₁) * _root_.resolvent B₁ z = 1 := by
      rw [spectrum.resolvent_eq hz₁]
      exact hz₁.mul_val_inv
    rw [mul_sub, mul_one, ← mul_assoc, hmul, one_mul]
    abel
  rw [spectrum.mem_resolventSet_iff, ← hfac]
  exact hz₁.mul hu_sub

/-- **Operator-norm persistence of uniform exponential stability.** If a `C₀`-semigroup `S₁` on a
complete normed space `X` is uniformly exponentially stable, then there exist `n₀ ≥ 1` and `δ > 0`
such that every `C₀`-semigroup `S₂` on `X` with `‖S₁ n₀ - S₂ n₀‖ < δ` is uniformly exponentially
stable. -/
theorem IsUniformlyExponentiallyStable.exists_time_delta_isUniformlyExponentiallyStable
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {S₁ : StronglyContinuousSemigroup X} (h₁ : S₁.IsUniformlyExponentiallyStable) :
    ∃ (n₀ : ℕ) (δ : ℝ), 1 ≤ n₀ ∧ 0 < δ ∧
      ∀ S₂ : StronglyContinuousSemigroup X,
        ‖S₁ n₀ - S₂ n₀‖ < δ → S₂.IsUniformlyExponentiallyStable := by
  have htend : Tendsto (fun n : ℕ ↦ ‖S₁ n‖) atTop (𝓝 0) :=
    h₁.tendsto_norm_atTop_zero.comp tendsto_natCast_atTop_atTop
  obtain ⟨N, hN⟩ := eventually_atTop.mp (htend.eventually (gt_mem_nhds zero_lt_one))
  set n₀ : ℕ := max N 1
  have hn₀_ge : 1 ≤ n₀ := le_max_right N 1
  have hn₀_lt : ‖S₁ n₀‖ < 1 := hN n₀ (le_max_left N 1)
  refine ⟨n₀, 1 - ‖S₁ n₀‖, hn₀_ge, sub_pos.mpr hn₀_lt, fun S₂ hdist ↦ ?_⟩
  have hn₀_pos : (0 : ℝ≥0) < (n₀ : ℝ≥0) := by exact_mod_cast lt_of_lt_of_le zero_lt_one hn₀_ge
  have hS₂_lt : ‖S₂ n₀‖ < 1 := by
    have hsplit : S₂ n₀ = S₁ n₀ - (S₁ n₀ - S₂ n₀) := by abel
    calc ‖S₂ n₀‖
        = ‖S₁ n₀ - (S₁ n₀ - S₂ n₀)‖ := by rw [← hsplit]
      _ ≤ ‖S₁ n₀‖ + ‖S₁ n₀ - S₂ n₀‖ := norm_sub_le _ _
      _ < ‖S₁ n₀‖ + (1 - ‖S₁ n₀‖) := by gcongr
      _ = 1 := add_sub_cancel _ _
  exact S₂.isUniformlyExponentiallyStable_of_exists_norm_lt_one ⟨n₀, hn₀_pos, hS₂_lt⟩

end NormPersistence

/-! ### Section 5: Direct-product complex linearity and concrete witnesses -/

section ProductComplexLinear

/-- The direct product `S.prod T` of two complex-linear `C₀`-semigroups on `X` and `Y` is
complex-linear on `X × Y`. -/
theorem IsComplexLinear.prod {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    {S : StronglyContinuousSemigroup X} {T : StronglyContinuousSemigroup Y}
    (hS : S.IsComplexLinear) (hT : T.IsComplexLinear) :
    (S.prod T).IsComplexLinear := by
  rw [isComplexLinear_iff]
  intro t z p
  rw [prod_apply_apply, Prod.smul_mk, prod_apply_apply, hS.map_smul, hT.map_smul, Prod.smul_mk]

end ProductComplexLinear

section NegativeWitness

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [Nontrivial X]

/-- On any nontrivial complex normed space `X`, `1` belongs to the spectrum of the time-one
operator `(StronglyContinuousSemigroup.id X).complexLinearOperator hS 1`. -/
theorem one_mem_spectrum_id_complexLinearOperator
    (hS : (StronglyContinuousSemigroup.id X).IsComplexLinear) :
    (1 : ℂ) ∈ spectrum ℂ ((StronglyContinuousSemigroup.id X).complexLinearOperator hS 1) := by
  have hid : (StronglyContinuousSemigroup.id X).complexLinearOperator hS 1 = 1 := by
    ext x
    simp
  have : Nontrivial (X →L[ℂ] X) := by
    obtain ⟨x, hx⟩ := exists_ne (0 : X)
    exact ⟨⟨1, 0, fun h ↦ hx (by simpa using DFunLike.congr_fun h x)⟩⟩
  rw [hid, spectrum.one_eq]
  exact Set.mem_singleton 1

/-- On any nontrivial complex normed space `X`, the identity semigroup does not admit an
exponential dichotomy. -/
theorem not_id_hasExponentialDichotomy
    (hS : (StronglyContinuousSemigroup.id X).IsComplexLinear) :
    ¬ (StronglyContinuousSemigroup.id X).HasExponentialDichotomy hS := by
  rintro ⟨P, -, N₀, hN₀, α, hα, -, hstab, hunstab⟩
  obtain ⟨x₀, hx₀⟩ := exists_ne (0 : X)
  set t : ℝ≥0 := ((Real.log (max 1 N₀) + 1) / α).toNNReal
  have ht_pos : 0 < (Real.log (max 1 N₀) + 1) / α :=
    div_pos (by positivity [Real.log_nonneg (le_max_left 1 N₀)]) hα
  have ht_coe : (t : ℝ) = (Real.log (max 1 N₀) + 1) / α := Real.coe_toNNReal _ ht_pos.le
  have hprod_lt : N₀ * Real.exp (-α * (t : ℝ)) < 1 := by
    have hM_pos : 0 < max 1 N₀ := lt_of_lt_of_le zero_lt_one (le_max_left 1 N₀)
    have hexp : -α * (t : ℝ) = -(Real.log (max 1 N₀) + 1) := by
      rw [ht_coe]
      field_simp [hα.ne']
    calc N₀ * Real.exp (-α * (t : ℝ))
        ≤ max 1 N₀ * Real.exp (-α * (t : ℝ)) :=
          mul_le_mul_of_nonneg_right (le_max_right 1 N₀) (Real.exp_nonneg _)
      _ = max 1 N₀ * ((max 1 N₀)⁻¹ * (Real.exp 1)⁻¹) := by
          rw [hexp, Real.exp_neg, Real.exp_add, Real.exp_log hM_pos, mul_inv_rev,
            mul_comm (Real.exp 1)⁻¹]
      _ = (Real.exp 1)⁻¹ := by
          rw [← mul_assoc, mul_inv_cancel₀ hM_pos.ne', one_mul]
      _ < 1 := inv_lt_one_of_one_lt₀ (Real.one_lt_exp_iff.mpr zero_lt_one)
  by_cases hPx : P x₀ = 0
  · let y : LinearMap.ker P.toLinearMap := ⟨x₀, hPx⟩
    have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr (Subtype.coe_ne_coe.mp hx₀)
    obtain ⟨et, het_eq, het_inv⟩ := hunstab t
    have het_y : et y = y := Subtype.ext ((het_eq y).trans (id_apply_apply t x₀))
    have hsymm_y : et.symm y = y := by simpa [het_y] using et.symm_apply_apply y
    have hle := het_inv y
    rw [hsymm_y] at hle
    have := mul_lt_mul_of_pos_right hprod_lt hy_pos
    linarith
  · let y : LinearMap.range P.toLinearMap := ⟨P x₀, ⟨x₀, rfl⟩⟩
    have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr (Subtype.coe_ne_coe.mp hPx)
    have hle := hstab t y
    rw [id_apply_apply, Submodule.norm_coe] at hle
    have := mul_lt_mul_of_pos_right hprod_lt hy_pos
    linarith

end NegativeWitness

end StronglyContinuousSemigroup

section ConcreteWitnesses

private theorem id_isComplexLinear_aux {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] :
    (StronglyContinuousSemigroup.id X).IsComplexLinear := by
  rw [StronglyContinuousSemigroup.isComplexLinear_iff]
  intro t z x
  simp

private theorem expShift_isComplexLinear_aux {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {S : StronglyContinuousSemigroup X} (hS : S.IsComplexLinear) (r : ℝ) :
    (S.expShift r).IsComplexLinear := by
  rw [StronglyContinuousSemigroup.isComplexLinear_iff]
  intro t z x
  rw [StronglyContinuousSemigroup.expShift_apply_apply,
    StronglyContinuousSemigroup.expShift_apply_apply, hS.map_smul, smul_comm]

/-- The planar hyperbolic **saddle semigroup** on `ℂ × ℂ` given by
`t ↦ ((x, y) ↦ (e^{-t} • x, e^t • y))`. -/
def saddleSemigroup : StronglyContinuousSemigroup (ℂ × ℂ) :=
  ((StronglyContinuousSemigroup.id ℂ).expShift 1).prod
    ((StronglyContinuousSemigroup.id ℂ).expShift (-1))

/-- Unfolding equation for `saddleSemigroup`. -/
theorem saddleSemigroup_def :
    saddleSemigroup =
      ((StronglyContinuousSemigroup.id ℂ).expShift 1).prod
        ((StronglyContinuousSemigroup.id ℂ).expShift (-1)) := by
  rw [saddleSemigroup]

@[simp, grind =]
theorem saddleSemigroup_apply_apply (t : ℝ≥0) (p : ℂ × ℂ) :
    saddleSemigroup t p = (Real.exp (-(t : ℝ)) • p.1, Real.exp (t : ℝ) • p.2) := by
  rw [saddleSemigroup_def, StronglyContinuousSemigroup.prod_apply_apply,
    StronglyContinuousSemigroup.expShift_apply_apply,
    StronglyContinuousSemigroup.expShift_apply_apply,
    StronglyContinuousSemigroup.id_apply_apply,
    StronglyContinuousSemigroup.id_apply_apply, one_mul, neg_one_mul, neg_neg]

/-- The planar saddle semigroup `saddleSemigroup` on `ℂ × ℂ` is complex-linear. -/
theorem saddleSemigroup_isComplexLinear : saddleSemigroup.IsComplexLinear :=
  (expShift_isComplexLinear_aux id_isComplexLinear_aux 1).prod
    (expShift_isComplexLinear_aux id_isComplexLinear_aux (-1))

/-- Explicit nontrivial exponential dichotomy of `saddleSemigroup` on `ℂ × ℂ`: the coordinate
projection `P(x, y) = (x, 0)` satisfies `P ≠ 0`, `P ≠ 1`, `P * P = P`, and witnesses exponential
dichotomy with `N = 1` and `α = 1`. -/
theorem exists_nontrivial_projection_saddleSemigroup :
    ∃ P : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ), IsIdempotentElem P ∧ P ≠ 0 ∧ P ≠ 1 ∧
      (∀ t : ℝ≥0,
        saddleSemigroup.complexLinearOperator saddleSemigroup_isComplexLinear t * P =
          P * saddleSemigroup.complexLinearOperator saddleSemigroup_isComplexLinear t) ∧
      (∀ (t : ℝ≥0) (x : LinearMap.range P.toLinearMap),
        ‖saddleSemigroup t (x : ℂ × ℂ)‖ ≤ Real.exp (-(t : ℝ)) * ‖x‖) ∧
      (∀ t : ℝ≥0,
        ∃ e : LinearMap.ker P.toLinearMap ≃L[ℂ] LinearMap.ker P.toLinearMap,
          (∀ x : LinearMap.ker P.toLinearMap, (e x : ℂ × ℂ) = saddleSemigroup t (x : ℂ × ℂ)) ∧
          ∀ x : LinearMap.ker P.toLinearMap, ‖e.symm x‖ ≤ Real.exp (-(t : ℝ)) * ‖x‖) := by
  let P : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ) :=
    (ContinuousLinearMap.inl ℂ ℂ ℂ).comp (ContinuousLinearMap.fst ℂ ℂ ℂ)
  have hP_apply : ∀ p : ℂ × ℂ, P p = (p.1, 0) := fun _ ↦ rfl
  have hP_idem : IsIdempotentElem P :=
    ContinuousLinearMap.ext fun p ↦ Prod.ext rfl rfl
  have hP_ne_zero : P ≠ 0 := fun h0 ↦
    one_ne_zero (congrArg Prod.fst (DFunLike.congr_fun h0 (1, 0)))
  have hP_ne_one : P ≠ 1 := fun h1 ↦
    zero_ne_one (congrArg Prod.snd (DFunLike.congr_fun h1 (0, 1)))
  refine ⟨P, hP_idem, hP_ne_zero, hP_ne_one, fun t ↦ ?_, fun t x ↦ ?_, fun t ↦ ?_⟩
  · refine ContinuousLinearMap.ext fun p ↦ ?_
    simp [mul_apply_eq_comp, hP_apply]
  · obtain ⟨w, hw⟩ := x.property
    have hx2 : (x : ℂ × ℂ).2 = 0 := by
      have hw' : P w = (x : ℂ × ℂ) := hw
      simpa [hP_apply] using (congrArg Prod.snd hw').symm
    rw [saddleSemigroup_apply_apply, hx2, smul_zero, Prod.norm_def, norm_zero,
      max_eq_left (norm_nonneg _), norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _)]
    gcongr
    exact le_max_left _ _
  · let ut : ℂˣ :=
      Units.mk0 (Real.exp (t : ℝ) : ℂ) (Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _))
    let et : LinearMap.ker P.toLinearMap ≃L[ℂ] LinearMap.ker P.toLinearMap :=
      ut • ContinuousLinearEquiv.refl ℂ (LinearMap.ker P.toLinearMap)
    refine ⟨et, fun x ↦ ?_, fun x ↦ ?_⟩
    · have hx1 : (x : ℂ × ℂ).1 = 0 := congrArg Prod.fst x.property
      change (ut : ℂ) • (x : ℂ × ℂ) = saddleSemigroup t (x : ℂ × ℂ)
      rw [saddleSemigroup_apply_apply]
      ext
      · simp [ut, hx1]
      · simp [ut, RCLike.real_smul_eq_coe_smul (K := ℂ)]
    · have hinv : (↑ut⁻¹ : ℂ) = (Real.exp (-(t : ℝ)) : ℂ) := by
        simp [ut, Real.exp_neg]
      have hsymm : (et.symm x : ℂ × ℂ) = (Real.exp (-(t : ℝ)) : ℂ) • (x : ℂ × ℂ) := by
        change (↑ut⁻¹ : ℂ) • (x : ℂ × ℂ) = (Real.exp (-(t : ℝ)) : ℂ) • (x : ℂ × ℂ)
        rw [hinv]
      rw [← Submodule.norm_coe, hsymm, norm_smul, Complex.norm_real,
        Real.norm_of_nonneg (Real.exp_nonneg _), Submodule.norm_coe]

/-- The planar saddle semigroup `saddleSemigroup` on `ℂ × ℂ` admits an exponential dichotomy. -/
theorem saddleSemigroup_hasExponentialDichotomy :
    saddleSemigroup.HasExponentialDichotomy saddleSemigroup_isComplexLinear := by
  obtain ⟨P, hP, -, -, hcomm, hstab, hunstab⟩ := exists_nontrivial_projection_saddleSemigroup
  refine ⟨P, hP, 1, zero_lt_one, 1, zero_lt_one, hcomm, fun t x ↦ ?_, fun t ↦ ?_⟩
  · simpa using hstab t x
  · obtain ⟨et, het_eq, het_inv⟩ := hunstab t
    exact ⟨et, het_eq, fun x ↦ by simpa using het_inv x⟩

/-- The spectrum of the time-one saddle operator on `ℂ × ℂ` is `{e⁻¹, e}`. -/
theorem spectrum_saddleSemigroup_one :
    spectrum ℂ (saddleSemigroup.complexLinearOperator saddleSemigroup_isComplexLinear 1) =
      {(Real.exp (-1) : ℂ), (Real.exp 1 : ℂ)} := by
  set B := saddleSemigroup.complexLinearOperator saddleSemigroup_isComplexLinear 1
  ext z
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro hz
    by_contra! hne
    rcases hne with ⟨hne1, hne2⟩
    have hsub1 : z - (Real.exp (-1) : ℂ) ≠ 0 := sub_ne_zero.mpr hne1
    have hsub2 : z - (Real.exp 1 : ℂ) ≠ 0 := sub_ne_zero.mpr hne2
    let R : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ) :=
      ((z - (Real.exp (-1) : ℂ))⁻¹ • ContinuousLinearMap.id ℂ ℂ).prodMap
        ((z - (Real.exp 1 : ℂ))⁻¹ • ContinuousLinearMap.id ℂ ℂ)
    have hB_apply : ∀ x y : ℂ,
        B (x, y) = ((Real.exp (-1) : ℂ) * x, (Real.exp 1 : ℂ) * y) := fun x y ↦ by
      rw [StronglyContinuousSemigroup.complexLinearOperator_apply, saddleSemigroup_apply_apply,
        NNReal.coe_one, Complex.real_smul, Complex.real_smul]
    have hR_apply : ∀ x y : ℂ,
        R (x, y) = ((z - (Real.exp (-1) : ℂ))⁻¹ * x, (z - (Real.exp 1 : ℂ))⁻¹ * y) :=
      fun _ _ ↦ rfl
    have hright : (algebraMap ℂ ((ℂ × ℂ) →L[ℂ] (ℂ × ℂ)) z - B) * R = 1 := by
      refine ContinuousLinearMap.ext fun ⟨x, y⟩ ↦ ?_
      rw [mul_apply_eq_comp, _root_.sub_apply, Algebra.algebraMap_eq_smul_one, _root_.smul_apply,
        one_apply_eq_self, one_apply_eq_self, hR_apply, hB_apply]
      refine Prod.ext ?_ ?_
      · change z * ((z - ↑(Real.exp (-1)))⁻¹ * x) -
            ↑(Real.exp (-1)) * ((z - ↑(Real.exp (-1)))⁻¹ * x) = x
        calc z * ((z - ↑(Real.exp (-1)))⁻¹ * x) -
              ↑(Real.exp (-1)) * ((z - ↑(Real.exp (-1)))⁻¹ * x)
            = ((z - ↑(Real.exp (-1))) * (z - ↑(Real.exp (-1)))⁻¹) * x := by ring
          _ = x := by rw [mul_inv_cancel₀ hsub1, one_mul]
      · change z * ((z - ↑(Real.exp 1))⁻¹ * y) -
            ↑(Real.exp 1) * ((z - ↑(Real.exp 1))⁻¹ * y) = y
        calc z * ((z - ↑(Real.exp 1))⁻¹ * y) - ↑(Real.exp 1) * ((z - ↑(Real.exp 1))⁻¹ * y)
            = ((z - ↑(Real.exp 1)) * (z - ↑(Real.exp 1))⁻¹) * y := by ring
          _ = y := by rw [mul_inv_cancel₀ hsub2, one_mul]
    have hleft : R * (algebraMap ℂ ((ℂ × ℂ) →L[ℂ] (ℂ × ℂ)) z - B) = 1 := by
      refine ContinuousLinearMap.ext fun ⟨x, y⟩ ↦ ?_
      rw [mul_apply_eq_comp, _root_.sub_apply, Algebra.algebraMap_eq_smul_one, _root_.smul_apply,
        one_apply_eq_self, hB_apply]
      change R (z * x - ↑(Real.exp (-1)) * x, z * y - ↑(Real.exp 1) * y) = (x, y)
      rw [hR_apply]
      refine Prod.ext ?_ ?_
      · calc (z - ↑(Real.exp (-1)))⁻¹ * (z * x - ↑(Real.exp (-1)) * x)
            = ((z - ↑(Real.exp (-1)))⁻¹ * (z - ↑(Real.exp (-1)))) * x := by ring
          _ = x := by rw [inv_mul_cancel₀ hsub1, one_mul]
      · calc (z - ↑(Real.exp 1))⁻¹ * (z * y - ↑(Real.exp 1) * y)
            = ((z - ↑(Real.exp 1))⁻¹ * (z - ↑(Real.exp 1))) * y := by ring
          _ = y := by rw [inv_mul_cancel₀ hsub2, one_mul]
    exact hz (spectrum.mem_resolventSet_of_left_right_inverse hright hleft)
  · rintro (rfl | rfl) hu
    · have h0 : (algebraMap ℂ ((ℂ × ℂ) →L[ℂ] (ℂ × ℂ)) (Real.exp (-1) : ℂ) - B) (1, 0) = 0 := by
        ext <;> simp [B, RCLike.real_smul_eq_coe_smul (K := ℂ)]
      let uInv : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ) := ((hu.unit⁻¹ : ((ℂ × ℂ) →L[ℂ] (ℂ × ℂ))ˣ) :
        (ℂ × ℂ) →L[ℂ] (ℂ × ℂ))
      have h1 : ((1 : ℂ), (0 : ℂ)) = 0 := by
        calc ((1 : ℂ), (0 : ℂ))
            = (uInv * (algebraMap ℂ _ (Real.exp (-1) : ℂ) - B)) (1, 0) := by
                rw [show uInv * _ = 1 from hu.val_inv_mul]; rfl
          _ = uInv ((algebraMap ℂ _ (Real.exp (-1) : ℂ) - B) (1, 0)) := rfl
          _ = 0 := by rw [h0, ContinuousLinearMap.map_zero]
      exact one_ne_zero (congrArg Prod.fst h1)
    · have h0 : (algebraMap ℂ ((ℂ × ℂ) →L[ℂ] (ℂ × ℂ)) (Real.exp 1 : ℂ) - B) (0, 1) = 0 := by
        ext <;> simp [B, RCLike.real_smul_eq_coe_smul (K := ℂ)]
      let uInv : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ) := ((hu.unit⁻¹ : ((ℂ × ℂ) →L[ℂ] (ℂ × ℂ))ˣ) :
        (ℂ × ℂ) →L[ℂ] (ℂ × ℂ))
      have h1 : ((0 : ℂ), (1 : ℂ)) = 0 := by
        calc ((0 : ℂ), (1 : ℂ))
            = (uInv * (algebraMap ℂ _ (Real.exp 1 : ℂ) - B)) (0, 1) := by
                rw [show uInv * _ = 1 from hu.val_inv_mul]; rfl
          _ = uInv ((algebraMap ℂ _ (Real.exp 1 : ℂ) - B) (0, 1)) := rfl
          _ = 0 := by rw [h0, ContinuousLinearMap.map_zero]
      exact one_ne_zero (congrArg Prod.snd h1)

/-- The planar saddle semigroup `saddleSemigroup` is **not** uniformly exponentially stable
(separating `HasExponentialDichotomy` from `IsUniformlyExponentiallyStable`). -/
theorem not_saddleSemigroup_isUniformlyExponentiallyStable :
    ¬ saddleSemigroup.IsUniformlyExponentiallyStable := by
  intro hstab
  obtain ⟨t₀, -, hlt⟩ :=
    (saddleSemigroup.isUniformlyExponentiallyStable_iff_exists_norm_lt_one).mp hstab
  have hv : ‖saddleSemigroup t₀ (0, 1)‖ ≤ ‖saddleSemigroup t₀‖ * ‖((0 : ℂ), (1 : ℂ))‖ :=
    (saddleSemigroup t₀).le_opNorm (0, 1)
  have hnorm_p : ‖((0 : ℂ), (1 : ℂ))‖ = 1 := by simp [Prod.norm_def]
  have hnorm_img : ‖saddleSemigroup t₀ (0, 1)‖ = Real.exp (t₀ : ℝ) := by
    rw [saddleSemigroup_apply_apply, smul_zero, Prod.norm_def, norm_zero,
      max_eq_right (norm_nonneg _), norm_smul, norm_one, mul_one,
      Real.norm_of_nonneg (Real.exp_nonneg _)]
  rw [hnorm_p, mul_one, hnorm_img] at hv
  linarith [Real.one_le_exp t₀.coe_nonneg]

/-- The damped scalar semigroup `t ↦ e^{-t} • id` on `ℂ` is uniformly exponentially stable. -/
theorem expShift_one_id_complex_isUniformlyExponentiallyStable :
    ((StronglyContinuousSemigroup.id ℂ).expShift 1).IsUniformlyExponentiallyStable := by
  rw [StronglyContinuousSemigroup.isUniformlyExponentiallyStable_iff_growthBound_lt_zero,
    StronglyContinuousSemigroup.growthBound_expShift,
    StronglyContinuousSemigroup.growthBound_id]
  simp

/-- For any complex-linearity proof `hS`, the damped scalar semigroup `t ↦ e^{-t} • id` on `ℂ`
admits an exponential dichotomy. -/
theorem expShift_one_id_complex_hasExponentialDichotomy
    (hS : ((StronglyContinuousSemigroup.id ℂ).expShift 1).IsComplexLinear) :
    ((StronglyContinuousSemigroup.id ℂ).expShift 1).HasExponentialDichotomy hS :=
  expShift_one_id_complex_isUniformlyExponentiallyStable.hasExponentialDichotomy hS

/-- Combined non-vacuity and non-tautology witnesses on `ℂ` for
`StronglyContinuousSemigroup.HasExponentialDichotomy`. -/
theorem exists_and_exists_not_hasExponentialDichotomy :
    (∃ (S : StronglyContinuousSemigroup ℂ) (hS : S.IsComplexLinear),
      S.HasExponentialDichotomy hS) ∧
    (∃ (S : StronglyContinuousSemigroup ℂ) (hS : S.IsComplexLinear),
      ¬ S.HasExponentialDichotomy hS) :=
  ⟨⟨(StronglyContinuousSemigroup.id ℂ).expShift 1,
      expShift_isComplexLinear_aux id_isComplexLinear_aux 1,
      expShift_one_id_complex_hasExponentialDichotomy _⟩,
    ⟨StronglyContinuousSemigroup.id ℂ, id_isComplexLinear_aux,
      StronglyContinuousSemigroup.not_id_hasExponentialDichotomy id_isComplexLinear_aux⟩⟩

end ConcreteWitnesses

end TauCeti.Semigroups

end

end
