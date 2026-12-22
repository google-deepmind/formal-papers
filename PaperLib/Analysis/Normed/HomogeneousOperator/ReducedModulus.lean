module

public import TauCeti.Analysis.Normed.Module.Quotient
public import TauCeti.Analysis.Normed.Operator.Basic

import Mathlib.Analysis.InnerProductSpace.PiL2
import TauCeti.Analysis.Normed.Operator.MethodOfContinuity
import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Discrete

/-!
# Reduced Minimum Modulus and Casazza–Christensen Perturbation

This module develops two quantitative operator-theoretic pillars over `ℝ` or `ℂ` (`[RCLike 𝕜]`):

1. **Kato's reduced minimum modulus** `ContinuousLinearMap.reducedMinModulus` of a bounded linear
   operator `T : X →L[𝕜] Y`,
   $$\gamma(T) = \inf \{ \|T x\| \mid x \in X,\ \mathrm{dist}(x, \ker T) = 1 \},$$
   together with its canonical descent `ContinuousLinearMap.quotKerLift : (X ⧸ T.ker) →L[𝕜] Y`,
   sharp lower-bound characterization `γ(T) · dist(x, ker T) ≤ ‖T x‖`, operator-norm upper bound
   `γ(T) ≤ ‖T‖`, and Kato's closed-range theorem on Banach spaces (`range T` is closed if and only
   if `0 < γ(T)` for `T ≠ 0`).
2. **The Casazza–Christensen perturbation lemma** for continuous linear endomorphisms
   `A : X →L[𝕜] X` satisfying a two-parameter relative norm estimate
   `‖A x‖ ≤ μ₁ * ‖x‖ + μ₂ * ‖(1 + A) x‖` with `μ₁, μ₂ ∈ [0, 1)`, establishing two-sided norm
   bounds on `1 + A`, operator-norm bounds on `1 + A` and `A` (even when `‖A‖ ≥ 1`, beyond the
   Neumann series radius), invertibility of `1 + A` on Banach spaces via the method of continuity,
   and two-sided norm bounds on `(1 + A)⁻¹`.

## Main declarations

- `ContinuousLinearMap.quotKerLift`: continuous linear descent `(X ⧸ T.ker) →L[𝕜] Y` of `T`.
- `ContinuousLinearMap.quotKerLift_def`, `ContinuousLinearMap.quotKerLift_mk`,
  `ContinuousLinearMap.quotKerLift_comp_mkQL`, `ContinuousLinearMap.injective_quotKerLift`,
  `ContinuousLinearMap.range_quotKerLift`, `ContinuousLinearMap.opNorm_quotKerLift`: quotient-lift
  evaluation, injectivity, range, and isometric operator-norm API.
- `ContinuousLinearMap.reducedMinModulus`: Kato's reduced minimum modulus `γ(T)`.
- `ContinuousLinearMap.reducedMinModulus_def`, `ContinuousLinearMap.reducedMinModulus_nonneg`,
  `ContinuousLinearMap.reducedMinModulus_zero`,
  `ContinuousLinearMap.exists_infDist_ker_eq_one_of_ne_zero`,
  `ContinuousLinearMap.reducedMinModulus_mul_infDist_le`,
  `ContinuousLinearMap.reducedMinModulus_mul_norm_le_quotKerLift`,
  `ContinuousLinearMap.le_reducedMinModulus_of_forall_mul_infDist_le`,
  `ContinuousLinearMap.reducedMinModulus_le_opNorm`: quantitative properties and extremal
  characterization of `γ(T)`.
- `ContinuousLinearMap.isClosed_range_iff_reducedMinModulus_pos`: Kato's closed-range criterion
  `IsClosed (T.range : Set Y) ↔ 0 < T.reducedMinModulus` for nonzero operators between Banach
  spaces.
- `ContinuousLinearMap.norm_one_add_apply_bounds`,
  `ContinuousLinearMap.opNorm_one_add_le_of_norm_apply_le`,
  `ContinuousLinearMap.opNorm_le_of_norm_apply_le`,
  `ContinuousLinearMap.opNorm_le_two_add_div_of_norm_apply_le`,
  `ContinuousLinearMap.opNorm_ringInverse_one_add_le_of_norm_apply_le`,
  `ContinuousLinearMap.isInvertible_one_add_of_norm_apply_le`,
  `ContinuousLinearMap.bijective_one_add_of_norm_apply_le`,
  `ContinuousLinearMap.isUnit_one_add_of_norm_apply_le`,
  `ContinuousLinearMap.norm_ringInverse_one_add_apply_bounds`: Casazza–Christensen invertibility
  and quantitative norm bounds.
- `ContinuousLinearMap.exists_banach_not_injective_reducedMinModulus_eq_two`,
  `ContinuousLinearMap.exists_banach_injective_reducedMinModulus_eq_zero`,
  `ContinuousLinearMap.real_three_halves_casazza_christensen_witness`: concrete witnesses on
  `EuclideanSpace ℝ (Fin 2)`, `C₀(ℕ, ℝ)`, and `ℝ`.

## References

* Jianbing Cao, Yifeng Xue, *Perturbation analysis of bounded homogeneous generalized inverses
  on Banach spaces*, arXiv:1302.3965 (2013) (source licensed under CC BY 3.0).
-/

@[expose] public section

namespace ContinuousLinearMap

/-! ### Quotient Descent and Kato's Reduced Minimum Modulus -/

section ReducedMinModulus

variable {𝕜 X Y : Type*} [RCLike 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]

/-- The continuous linear operator `(X ⧸ T.ker) →L[𝕜] Y` induced on the quotient modulo `T.ker`
by a continuous linear operator `T : X →L[𝕜] Y`. -/
def quotKerLift (T : X →L[𝕜] Y) : (X ⧸ T.ker) →L[𝕜] Y :=
  T.ker.liftQL T le_rfl

/-- Definitional unfolding of `ContinuousLinearMap.quotKerLift` in terms of `Submodule.liftQL`. -/
theorem quotKerLift_def (T : X →L[𝕜] Y) : T.quotKerLift = T.ker.liftQL T le_rfl := rfl

/-- Evaluating `T.quotKerLift` on a quotient class `Submodule.Quotient.mk x` recovers `T x`. -/
@[simp, grind =]
theorem quotKerLift_mk (T : X →L[𝕜] Y) (x : X) : T.quotKerLift (Submodule.Quotient.mk x) = T x :=
  rfl

/-- Precomposing `T.quotKerLift` with `T.ker.mkQL` recovers `T`. -/
@[simp, grind =]
theorem quotKerLift_comp_mkQL (T : X →L[𝕜] Y) : T.quotKerLift.comp T.ker.mkQL = T := by
  ext x; rfl

/-- The quotient lift `T.quotKerLift : (X ⧸ T.ker) →L[𝕜] Y` is injective. -/
theorem injective_quotKerLift (T : X →L[𝕜] Y) : Function.Injective T.quotKerLift := by
  intro q₁ q₂ hq
  obtain ⟨x₁, rfl⟩ := Submodule.Quotient.mk_surjective T.ker q₁
  obtain ⟨x₂, rfl⟩ := Submodule.Quotient.mk_surjective T.ker q₂
  rw [quotKerLift_mk, quotKerLift_mk, ← sub_eq_zero, ← map_sub] at hq
  exact (Submodule.Quotient.eq T.ker).mpr hq

/-- The range of `T.quotKerLift` coincides with the range of `T`. -/
@[simp, grind =]
theorem range_quotKerLift (T : X →L[𝕜] Y) : Set.range T.quotKerLift = Set.range T := by
  ext y
  refine ⟨?_, fun ⟨x, hx⟩ ↦ ⟨Submodule.Quotient.mk x, hx ▸ T.quotKerLift_mk x⟩⟩
  rintro ⟨q, rfl⟩
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective T.ker q
  exact ⟨x, T.quotKerLift_mk x⟩

/-- Descending `T` to `X ⧸ T.ker` preserves the operator norm: `‖T.quotKerLift‖ = ‖T‖`. -/
@[simp, grind =]
theorem opNorm_quotKerLift (T : X →L[𝕜] Y) : ‖T.quotKerLift‖ = ‖T‖ :=
  T.ker.norm_liftQL T le_rfl

/-- Kato's **reduced minimum modulus** of a continuous linear operator `T : X →L[𝕜] Y`:
`γ(T) = inf { ‖T x‖ | x ∈ X, dist(x, ker T) = 1 }`. When `T = 0`, the set of vectors at unit
distance from `ker 0 = ⊤` is empty and `sInf ∅ = 0` in `ℝ`. -/
noncomputable def reducedMinModulus (T : X →L[𝕜] Y) : ℝ :=
  sInf ((fun x : X ↦ ‖T x‖) '' {x : X | Metric.infDist x (T.ker : Set X) = 1})

/-- Definitional unfolding of `ContinuousLinearMap.reducedMinModulus`. -/
theorem reducedMinModulus_def (T : X →L[𝕜] Y) :
    T.reducedMinModulus =
      sInf ((fun x : X ↦ ‖T x‖) '' {x : X | Metric.infDist x (T.ker : Set X) = 1}) :=
  rfl

/-- The reduced minimum modulus of any continuous linear operator is nonnegative. -/
theorem reducedMinModulus_nonneg (T : X →L[𝕜] Y) :
    0 ≤ T.reducedMinModulus := by
  refine Real.sInf_nonneg ?_
  rintro _ ⟨x, -, rfl⟩
  exact norm_nonneg (T x)

/-- The reduced minimum modulus of the zero operator is `0`. -/
@[simp, grind =]
theorem reducedMinModulus_zero :
    (0 : X →L[𝕜] Y).reducedMinModulus = 0 := by
  have hempty : {x : X | Metric.infDist x ((0 : X →L[𝕜] Y).ker : Set X) = 1} = ∅ := by
    ext x
    simp [LinearMap.ker_zero, Metric.infDist_zero_of_mem (Set.mem_univ x)]
  rw [reducedMinModulus_def, hempty, Set.image_empty, Real.sInf_empty]

private lemma infDist_smul_ker (T : X →L[𝕜] Y) (c : 𝕜) (x : X) :
    Metric.infDist (c • x) (T.ker : Set X) = ‖c‖ * Metric.infDist x (T.ker : Set X) := by
  rw [← T.ker.norm_mkQL_apply, map_smul, norm_smul, T.ker.norm_mkQL_apply]

/-- Every nonzero continuous linear operator `T : X →L[𝕜] Y` over `ℝ` or `ℂ` admits a vector
`x : X` at unit distance from `T.ker`. -/
theorem exists_infDist_ker_eq_one_of_ne_zero {T : X →L[𝕜] Y} (hT : T ≠ 0) :
    ∃ x : X, Metric.infDist x (T.ker : Set X) = 1 := by
  have hx₀ : ∃ x₀ : X, T x₀ ≠ 0 := by
    contrapose! hT
    ext x
    exact hT x
  obtain ⟨x₀, hx₀⟩ := hx₀
  have : IsClosed (T.ker : Set X) := T.isClosed_ker
  have hd_ne : Metric.infDist x₀ (T.ker : Set X) ≠ 0 := by
    rw [← T.ker.norm_mkQL_apply]
    intro hd0
    exact hx₀ (QuotientAddGroup.norm_mk_eq_zero.mp hd0)
  have hd_pos : 0 < Metric.infDist x₀ (T.ker : Set X) :=
    lt_of_le_of_ne Metric.infDist_nonneg hd_ne.symm
  set d := Metric.infDist x₀ (T.ker : Set X)
  refine ⟨((d⁻¹ : ℝ) : 𝕜) • x₀, ?_⟩
  rw [infDist_smul_ker, RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr hd_pos),
    inv_mul_cancel₀ hd_pos.ne']

/-- Fundamental lower bound of the reduced minimum modulus:
`γ(T) * dist(x, ker T) ≤ ‖T x‖` for every `x : X`. -/
theorem reducedMinModulus_mul_infDist_le (T : X →L[𝕜] Y) (x : X) :
    T.reducedMinModulus * Metric.infDist x (T.ker : Set X) ≤ ‖T x‖ := by
  rcases eq_or_lt_of_le (Metric.infDist_nonneg (x := x) (s := (T.ker : Set X))) with hd0 | hd_pos
  · rw [← hd0, mul_zero]
    exact norm_nonneg (T x)
  · set d := Metric.infDist x (T.ker : Set X)
    set y : X := ((d⁻¹ : ℝ) : 𝕜) • x
    have hy : Metric.infDist y (T.ker : Set X) = 1 := by
      rw [infDist_smul_ker, RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr hd_pos),
        inv_mul_cancel₀ hd_pos.ne']
    have hbdd : BddBelow ((fun z : X ↦ ‖T z‖) '' {z : X | Metric.infDist z (T.ker : Set X) = 1}) :=
      ⟨0, by rintro _ ⟨z, -, rfl⟩; exact norm_nonneg (T z)⟩
    have hle : T.reducedMinModulus ≤ ‖T y‖ := csInf_le hbdd ⟨y, hy, rfl⟩
    have hTy : ‖T y‖ = d⁻¹ * ‖T x‖ := by
      rw [show y = ((d⁻¹ : ℝ) : 𝕜) • x from rfl, map_smul, norm_smul, RCLike.norm_ofReal,
        abs_of_pos (inv_pos.mpr hd_pos)]
    rw [hTy] at hle
    exact (le_inv_mul_iff₀' hd_pos).mp hle

/-- Quotient-norm formulation of the reduced minimum modulus lower bound:
`γ(T) * ‖q‖ ≤ ‖T.quotKerLift q‖` for every `q : X ⧸ T.ker`. -/
theorem reducedMinModulus_mul_norm_le_quotKerLift (T : X →L[𝕜] Y) (q : X ⧸ T.ker) :
    T.reducedMinModulus * ‖q‖ ≤ ‖T.quotKerLift q‖ := by
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective T.ker q
  have hnorm : ‖(Submodule.Quotient.mk x : X ⧸ T.ker)‖ = Metric.infDist x (T.ker : Set X) :=
    T.ker.norm_mkQL_apply x
  rw [hnorm, quotKerLift_mk]
  exact T.reducedMinModulus_mul_infDist_le x

/-- Extremal greatest-lower-bound characterization of `γ(T)` for nonzero `T`: if
`c * dist(x, ker T) ≤ ‖T x‖` for all `x : X`, then `c ≤ γ(T)`. -/
theorem le_reducedMinModulus_of_forall_mul_infDist_le {T : X →L[𝕜] Y} {c : ℝ}
    (hT : T ≠ 0) (hc : ∀ x : X, c * Metric.infDist x (T.ker : Set X) ≤ ‖T x‖) :
    c ≤ T.reducedMinModulus := by
  obtain ⟨x₀, hx₀⟩ := exists_infDist_ker_eq_one_of_ne_zero hT
  refine le_csInf ⟨‖T x₀‖, x₀, hx₀, rfl⟩ ?_
  rintro _ ⟨x, hx : Metric.infDist x (T.ker : Set X) = 1, rfl⟩
  simpa only [hx, mul_one] using hc x

/-- The reduced minimum modulus never exceeds the operator norm: `γ(T) ≤ ‖T‖`. -/
theorem reducedMinModulus_le_opNorm (T : X →L[𝕜] Y) : T.reducedMinModulus ≤ ‖T‖ := by
  rcases eq_or_ne T 0 with rfl | hT
  · simp
  · obtain ⟨x₀, hx₀⟩ := exists_infDist_ker_eq_one_of_ne_zero hT
    set q₀ : X ⧸ T.ker := T.ker.mkQL x₀
    have hq₀ : ‖q₀‖ = 1 := (T.ker.norm_mkQL_apply x₀).trans hx₀
    calc T.reducedMinModulus = T.reducedMinModulus * ‖q₀‖ := by rw [hq₀, mul_one]
      _ ≤ ‖T.quotKerLift q₀‖ := T.reducedMinModulus_mul_norm_le_quotKerLift q₀
      _ ≤ ‖T.quotKerLift‖ * ‖q₀‖ := T.quotKerLift.le_opNorm q₀
      _ = ‖T‖ := by rw [opNorm_quotKerLift, hq₀, mul_one]

section Banach

variable [CompleteSpace X] [CompleteSpace Y]

/-- **Kato's closed-range criterion**: for a nonzero bounded linear operator `T : X →L[𝕜] Y`
between Banach spaces over `ℝ` or `ℂ`, the range of `T` is closed in `Y` if and only if
`0 < T.reducedMinModulus`. -/
theorem isClosed_range_iff_reducedMinModulus_pos {T : X →L[𝕜] Y} (hT : T ≠ 0) :
    IsClosed (T.range : Set Y) ↔ 0 < T.reducedMinModulus := by
  have : IsClosed (T.ker : Set X) := T.isClosed_ker
  rw [LinearMap.coe_range, coe_coe, ← T.range_quotKerLift,
    T.quotKerLift.isClosed_range_iff_antilipschitz_of_injective T.injective_quotKerLift]
  constructor
  · rintro ⟨K, hK⟩
    have hbound : ∀ x : X, Metric.infDist x (T.ker : Set X) ≤ (K : ℝ) * ‖T x‖ := fun x ↦ by
      have hq := hK.le_mul_norm (map_zero _) (T.ker.mkQL x)
      rw [T.ker.norm_mkQL_apply, Submodule.coe_mkQL, Submodule.mkQ_apply, quotKerLift_mk] at hq
      exact hq
    obtain ⟨x₀, hx₀⟩ := exists_infDist_ker_eq_one_of_ne_zero hT
    have hK_pos : 0 < (K : ℝ) := by
      have h1 : (1 : ℝ) ≤ (K : ℝ) * ‖T x₀‖ := by simpa only [hx₀] using hbound x₀
      rcases eq_or_lt_of_le (NNReal.coe_nonneg K) with hK0 | hKpos
      · exfalso
        rw [← hK0, zero_mul] at h1
        linarith
      · exact hKpos
    have hc : ∀ x : X, (K : ℝ)⁻¹ * Metric.infDist x (T.ker : Set X) ≤ ‖T x‖ := fun x ↦
      (inv_mul_le_iff₀ hK_pos).mpr (hbound x)
    exact (inv_pos.mpr hK_pos).trans_le (le_reducedMinModulus_of_forall_mul_infDist_le hT hc)
  · intro hγ
    refine ⟨⟨T.reducedMinModulus⁻¹, inv_nonneg.mpr hγ.le⟩,
      AddMonoidHomClass.antilipschitz_of_bound T.quotKerLift fun q ↦ ?_⟩
    exact (le_inv_mul_iff₀ hγ).mpr (T.reducedMinModulus_mul_norm_le_quotKerLift q)

end Banach

end ReducedMinModulus

/-! ### Casazza–Christensen Perturbation Lemma -/

section CasazzaChristensen

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- Pointwise two-sided norm estimates for `1 + A` under the Casazza–Christensen relative bound
`‖A x‖ ≤ μ₁ * ‖x‖ + μ₂ * ‖(1 + A) x‖` with `0 ≤ μ₂ < 1` (requiring no completeness on `X`). -/
theorem norm_one_add_apply_bounds {A : X →L[𝕜] X} {μ₁ μ₂ : ℝ}
    (h₂₀ : 0 ≤ μ₂) (h₂₁ : μ₂ < 1)
    (hA : ∀ x : X, ‖A x‖ ≤ μ₁ * ‖x‖ + μ₂ * ‖((1 : X →L[𝕜] X) + A) x‖) (x : X) :
    (1 - μ₁) / (1 + μ₂) * ‖x‖ ≤ ‖((1 : X →L[𝕜] X) + A) x‖ ∧
      ‖((1 : X →L[𝕜] X) + A) x‖ ≤ (1 + μ₁) / (1 - μ₂) * ‖x‖ := by
  have h1add : ((1 : X →L[𝕜] X) + A) x = x + A x := by simp
  constructor
  · have hx_le : ‖x‖ ≤ ‖((1 : X →L[𝕜] X) + A) x‖ + ‖A x‖ := by
      calc ‖x‖ = ‖(x + A x) - A x‖ := by rw [add_sub_cancel_right]
        _ ≤ ‖x + A x‖ + ‖A x‖ := norm_sub_le _ _
        _ = ‖((1 : X →L[𝕜] X) + A) x‖ + ‖A x‖ := by rw [h1add]
    have hlin : (1 - μ₁) * ‖x‖ ≤ (1 + μ₂) * ‖((1 : X →L[𝕜] X) + A) x‖ := by linarith [hA x]
    rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
    linarith
  · have hsum_le : ‖((1 : X →L[𝕜] X) + A) x‖ ≤ ‖x‖ + ‖A x‖ := h1add ▸ norm_add_le x (A x)
    have hlin : (1 - μ₂) * ‖((1 : X →L[𝕜] X) + A) x‖ ≤ (1 + μ₁) * ‖x‖ := by linarith [hA x]
    rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
    linarith

/-- Operator-norm upper bound `‖1 + A‖ ≤ (1 + μ₁) / (1 - μ₂)` under the Casazza–Christensen
relative bound. -/
theorem opNorm_one_add_le_of_norm_apply_le {A : X →L[𝕜] X} {μ₁ μ₂ : ℝ}
    (h₁₀ : 0 ≤ μ₁) (h₂₀ : 0 ≤ μ₂) (h₂₁ : μ₂ < 1)
    (hA : ∀ x : X, ‖A x‖ ≤ μ₁ * ‖x‖ + μ₂ * ‖((1 : X →L[𝕜] X) + A) x‖) :
    ‖(1 : X →L[𝕜] X) + A‖ ≤ (1 + μ₁) / (1 - μ₂) :=
  opNorm_le_bound _ (div_nonneg (by linarith) (by linarith)) fun x ↦
    (norm_one_add_apply_bounds h₂₀ h₂₁ hA x).2

/-- Sharp operator-norm upper bound `‖A‖ ≤ (μ₁ + μ₂) / (1 - μ₂)` under the Casazza–Christensen
relative bound. -/
theorem opNorm_le_of_norm_apply_le {A : X →L[𝕜] X} {μ₁ μ₂ : ℝ}
    (h₁₀ : 0 ≤ μ₁) (h₂₀ : 0 ≤ μ₂) (h₂₁ : μ₂ < 1)
    (hA : ∀ x : X, ‖A x‖ ≤ μ₁ * ‖x‖ + μ₂ * ‖((1 : X →L[𝕜] X) + A) x‖) :
    ‖A‖ ≤ (μ₁ + μ₂) / (1 - μ₂) := by
  have h1m : 0 < 1 - μ₂ := by linarith
  refine opNorm_le_bound _ (div_nonneg (by linarith) h1m.le) fun x ↦ ?_
  have h1 := (norm_one_add_apply_bounds h₂₀ h₂₁ hA x).2
  calc ‖A x‖ ≤ μ₁ * ‖x‖ + μ₂ * ‖((1 : X →L[𝕜] X) + A) x‖ := hA x
    _ ≤ μ₁ * ‖x‖ + μ₂ * ((1 + μ₁) / (1 - μ₂) * ‖x‖) := by gcongr
    _ = (μ₁ + μ₂) / (1 - μ₂) * ‖x‖ := by field_simp [h1m.ne']; ring

/-- Classical coarse operator-norm upper bound `‖A‖ ≤ (2 + μ₁) / (1 - μ₂)` deduced from
`opNorm_le_of_norm_apply_le`. -/
theorem opNorm_le_two_add_div_of_norm_apply_le {A : X →L[𝕜] X} {μ₁ μ₂ : ℝ}
    (h₁₀ : 0 ≤ μ₁) (h₂₀ : 0 ≤ μ₂) (h₂₁ : μ₂ < 1)
    (hA : ∀ x : X, ‖A x‖ ≤ μ₁ * ‖x‖ + μ₂ * ‖((1 : X →L[𝕜] X) + A) x‖) :
    ‖A‖ ≤ (2 + μ₁) / (1 - μ₂) :=
  (opNorm_le_of_norm_apply_le h₁₀ h₂₀ h₂₁ hA).trans
    (div_le_div_of_nonneg_right (by linarith) (by linarith))

/-- Operator-norm upper bound `‖Ring.inverse (1 + A)‖ ≤ (1 + μ₂) / (1 - μ₁)` under the
Casazza–Christensen relative bound (valid without completeness: if `1 + A` is not a unit,
`Ring.inverse (1 + A) = 0`). -/
theorem opNorm_ringInverse_one_add_le_of_norm_apply_le {A : X →L[𝕜] X} {μ₁ μ₂ : ℝ}
    (h₁₁ : μ₁ < 1) (h₂₀ : 0 ≤ μ₂) (h₂₁ : μ₂ < 1)
    (hA : ∀ x : X, ‖A x‖ ≤ μ₁ * ‖x‖ + μ₂ * ‖((1 : X →L[𝕜] X) + A) x‖) :
    ‖Ring.inverse ((1 : X →L[𝕜] X) + A)‖ ≤ (1 + μ₂) / (1 - μ₁) := by
  have h1m : 0 < 1 - μ₁ := by linarith
  have h1p : 0 < 1 + μ₂ := by linarith
  refine norm_ringInverse_le_of_forall_norm_le (div_nonneg h1p.le h1m.le) fun x ↦ ?_
  have hlow := (norm_one_add_apply_bounds h₂₀ h₂₁ hA x).1
  rw [div_mul_eq_mul_div, le_div_iff₀ h1m]
  rw [div_mul_eq_mul_div, div_le_iff₀ h1p] at hlow
  linarith

private lemma casazza_homotopy_real_bound {μ₁ μ₂ t nx nAx nLx : ℝ}
    (h₁₁ : μ₁ < 1) (h₂₀ : 0 ≤ μ₂) (h₂₁ : μ₂ < 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hnx : 0 ≤ nx) (hnLx : 0 ≤ nLx)
    (hA : nAx ≤ μ₁ * nx + μ₂ * (nLx + (1 - t) * nAx))
    (hsub : nx - nLx ≤ t * nAx) :
    nx ≤ (1 + μ₂) / min (1 - μ₁) (1 - μ₂) * nLx := by
  have ht_sub : 0 ≤ 1 - t := by linarith
  have hm_pos : 0 < min (1 - μ₁) (1 - μ₂) := lt_min (by linarith) (by linarith)
  have hAx : (1 - μ₂ * (1 - t)) * nAx ≤ μ₁ * nx + μ₂ * nLx := by linarith
  have hdenom : 0 ≤ 1 - μ₂ * (1 - t) := by
    have : μ₂ * (1 - t) ≤ μ₂ * 1 := mul_le_mul_of_nonneg_left (by linarith) h₂₀
    linarith
  have hcomb : ((1 - t) * (1 - μ₂) + t * (1 - μ₁)) * nx ≤ (1 - μ₂ + 2 * t * μ₂) * nLx := by
    have h1 := mul_le_mul_of_nonneg_left hsub hdenom
    have h2 := mul_le_mul_of_nonneg_left hAx ht0
    nlinarith
  have hm_le : min (1 - μ₁) (1 - μ₂) ≤ (1 - t) * (1 - μ₂) + t * (1 - μ₁) := by
    have h1 := mul_le_mul_of_nonneg_left (min_le_right (1 - μ₁) (1 - μ₂)) ht_sub
    have h2 := mul_le_mul_of_nonneg_left (min_le_left (1 - μ₁) (1 - μ₂)) ht0
    linarith
  have hrhs : 1 - μ₂ + 2 * t * μ₂ ≤ 1 + μ₂ := by
    have : t * μ₂ ≤ 1 * μ₂ := mul_le_mul_of_nonneg_right ht1 h₂₀
    linarith
  have hmx : min (1 - μ₁) (1 - μ₂) * nx ≤ (1 + μ₂) * nLx :=
    (mul_le_mul_of_nonneg_right hm_le hnx).trans
      (hcomb.trans (mul_le_mul_of_nonneg_right hrhs hnLx))
  rw [div_mul_eq_mul_div, le_div_iff₀ hm_pos]
  linarith

section Banach

variable [CompleteSpace X]

/-- **Casazza–Christensen perturbation theorem**: on a Banach space `X` over `ℝ` or `ℂ`, if
`A : X →L[𝕜] X` satisfies `‖A x‖ ≤ μ₁ * ‖x‖ + μ₂ * ‖(1 + A) x‖` for all `x : X` with `μ₁ < 1`
and `0 ≤ μ₂ < 1`, then `1 + A` is invertible as a continuous linear map. -/
theorem isInvertible_one_add_of_norm_apply_le {A : X →L[𝕜] X} {μ₁ μ₂ : ℝ}
    (h₁₁ : μ₁ < 1) (h₂₀ : 0 ≤ μ₂) (h₂₁ : μ₂ < 1)
    (hA : ∀ x : X, ‖A x‖ ≤ μ₁ * ‖x‖ + μ₂ * ‖((1 : X →L[𝕜] X) + A) x‖) :
    ((1 : X →L[𝕜] X) + A).IsInvertible := by
  have hL_cont : ContinuousOn (fun t : ℝ ↦ (1 : X →L[𝕜] X) + (t : 𝕜) • A) (Set.Icc (0 : ℝ) 1) := by
    refine (LipschitzWith.of_dist_le_mul (K := ‖A‖₊) fun s t ↦ le_of_eq ?_).continuous.continuousOn
    rw [dist_eq_norm, add_sub_add_left_eq_sub, ← sub_smul, ← RCLike.ofReal_sub, norm_smul,
      RCLike.norm_ofReal, Real.dist_eq, coe_nnNorm, mul_comm]
  have hC : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x : X,
      ‖x‖ ≤ (1 + μ₂) / min (1 - μ₁) (1 - μ₂) * ‖((1 : X →L[𝕜] X) + (t : 𝕜) • A) x‖ := by
    rintro t ⟨ht0, ht1⟩ x
    have ht_sub : 0 ≤ 1 - t := by linarith
    have hLt : ((1 : X →L[𝕜] X) + (t : 𝕜) • A) x = x + (t : 𝕜) • A x :=
      congrFun rfl x
    have hscalar : (t : 𝕜) + ((1 - t : ℝ) : 𝕜) = 1 := by
      rw [← RCLike.ofReal_add, add_sub_cancel, RCLike.ofReal_one]
    have h1A_decomp : ((1 : X →L[𝕜] X) + A) x =
        ((1 : X →L[𝕜] X) + (t : 𝕜) • A) x + ((1 - t : ℝ) : 𝕜) • A x := by
      rw [hLt, add_assoc, ← add_smul, hscalar, one_smul]
      rfl
    have h1A_le : ‖((1 : X →L[𝕜] X) + A) x‖ ≤
        ‖((1 : X →L[𝕜] X) + (t : 𝕜) • A) x‖ + (1 - t) * ‖A x‖ := by
      calc ‖((1 : X →L[𝕜] X) + A) x‖
          = ‖((1 : X →L[𝕜] X) + (t : 𝕜) • A) x + ((1 - t : ℝ) : 𝕜) • A x‖ :=
            congrArg norm h1A_decomp
        _ ≤ ‖((1 : X →L[𝕜] X) + (t : 𝕜) • A) x‖ + ‖((1 - t : ℝ) : 𝕜) • A x‖ := norm_add_le _ _
        _ = ‖((1 : X →L[𝕜] X) + (t : 𝕜) • A) x‖ + (1 - t) * ‖A x‖ := by
          rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg ht_sub]
    have hx_sub : ‖x‖ - ‖((1 : X →L[𝕜] X) + (t : 𝕜) • A) x‖ ≤ t * ‖A x‖ := by
      have hdiff : x - ((1 : X →L[𝕜] X) + (t : 𝕜) • A) x = -((t : 𝕜) • A x) := by
        rw [hLt]
        abel
      calc ‖x‖ - ‖((1 : X →L[𝕜] X) + (t : 𝕜) • A) x‖
          ≤ ‖x - ((1 : X →L[𝕜] X) + (t : 𝕜) • A) x‖ := norm_sub_norm_le _ _
        _ = ‖-((t : 𝕜) • A x)‖ := congrArg norm hdiff
        _ = t * ‖A x‖ := by rw [norm_neg, norm_smul, RCLike.norm_ofReal, abs_of_nonneg ht0]
    exact casazza_homotopy_real_bound h₁₁ h₂₀ h₂₁ ht0 ht1 (norm_nonneg x) (norm_nonneg _)
      ((hA x).trans (add_le_add_right (mul_le_mul_of_nonneg_left h1A_le h₂₀) _)) hx_sub
  have hL0_surj : Function.Surjective ((1 : X →L[𝕜] X) + ((0 : ℝ) : 𝕜) • A) := by
    rw [RCLike.ofReal_zero, zero_smul, add_zero]
    exact Function.surjective_id
  have hInv1 : ((1 : X →L[𝕜] X) + ((1 : ℝ) : 𝕜) • A).IsInvertible :=
    isPreconnected_Icc.isInvertible_of_forall_norm_le
      (L := fun t : ℝ ↦ (1 : X →L[𝕜] X) + (t : 𝕜) • A) hL_cont hC
      (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one) hL0_surj
  rwa [RCLike.ofReal_one, one_smul] at hInv1

/-- Under the hypotheses of the Casazza–Christensen perturbation lemma on a Banach space `X`,
`1 + A` is bijective. -/
theorem bijective_one_add_of_norm_apply_le {A : X →L[𝕜] X} {μ₁ μ₂ : ℝ}
    (h₁₁ : μ₁ < 1) (h₂₀ : 0 ≤ μ₂) (h₂₁ : μ₂ < 1)
    (hA : ∀ x : X, ‖A x‖ ≤ μ₁ * ‖x‖ + μ₂ * ‖((1 : X →L[𝕜] X) + A) x‖) :
    Function.Bijective ((1 : X →L[𝕜] X) + A) :=
  (isInvertible_one_add_of_norm_apply_le h₁₁ h₂₀ h₂₁ hA).bijective

/-- Under the hypotheses of the Casazza–Christensen perturbation lemma on a Banach space `X`,
`1 + A` is a unit in the algebra `X →L[𝕜] X`. -/
theorem isUnit_one_add_of_norm_apply_le {A : X →L[𝕜] X} {μ₁ μ₂ : ℝ}
    (h₁₁ : μ₁ < 1) (h₂₀ : 0 ≤ μ₂) (h₂₁ : μ₂ < 1)
    (hA : ∀ x : X, ‖A x‖ ≤ μ₁ * ‖x‖ + μ₂ * ‖((1 : X →L[𝕜] X) + A) x‖) :
    IsUnit ((1 : X →L[𝕜] X) + A) :=
  isUnit_iff_bijective.mpr (bijective_one_add_of_norm_apply_le h₁₁ h₂₀ h₂₁ hA)

/-- Pointwise two-sided norm bounds for `Ring.inverse (1 + A)` under the Casazza–Christensen
hypotheses on a Banach space `X`. -/
theorem norm_ringInverse_one_add_apply_bounds {A : X →L[𝕜] X} {μ₁ μ₂ : ℝ}
    (h₁₀ : 0 ≤ μ₁) (h₁₁ : μ₁ < 1) (h₂₀ : 0 ≤ μ₂) (h₂₁ : μ₂ < 1)
    (hA : ∀ x : X, ‖A x‖ ≤ μ₁ * ‖x‖ + μ₂ * ‖((1 : X →L[𝕜] X) + A) x‖) (x : X) :
    (1 - μ₂) / (1 + μ₁) * ‖x‖ ≤ ‖Ring.inverse ((1 : X →L[𝕜] X) + A) x‖ ∧
      ‖Ring.inverse ((1 : X →L[𝕜] X) + A) x‖ ≤ (1 + μ₂) / (1 - μ₁) * ‖x‖ := by
  have hUnit : IsUnit ((1 : X →L[𝕜] X) + A) := isUnit_one_add_of_norm_apply_le h₁₁ h₂₀ h₂₁ hA
  set y := Ring.inverse ((1 : X →L[𝕜] X) + A) x
  have hy : ((1 : X →L[𝕜] X) + A) y = x := apply_ringInverse_apply hUnit x
  obtain ⟨hlow, hupp⟩ := norm_one_add_apply_bounds h₂₀ h₂₁ hA y
  rw [hy] at hlow hupp
  constructor
  · rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
    rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)] at hupp
    linarith
  · rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
    rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)] at hlow
    linarith

end Banach

end CasazzaChristensen

/-! ### Domain-Authentic Witnesses -/

section Witnesses

open scoped ZeroAtInfty

private noncomputable def euclideanProjScale :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (2 : ℝ) • ContinuousLinearMap.smulRight (EuclideanSpace.proj (0 : Fin 2))
    (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))

private lemma euclideanProjScale_apply (x : EuclideanSpace ℝ (Fin 2)) :
    euclideanProjScale x = (2 * x 0) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by
  simp [euclideanProjScale, smul_smul]

/-- Concrete closed-range witness on `EuclideanSpace ℝ (Fin 2)`: the non-injective rank-one
projection/scaling `(x₀, x₁) ↦ (2 * x₀, 0)` is nonzero, fails to be injective, has exact reduced
minimum modulus `2`, and has closed range. -/
theorem exists_banach_not_injective_reducedMinModulus_eq_two :
    ∃ (X : Type) (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X) (_ : CompleteSpace X)
      (T : X →L[ℝ] X),
      T ≠ 0 ∧ ¬ Function.Injective T ∧ T.reducedMinModulus = 2 ∧ IsClosed (T.range : Set X) := by
  let E := EuclideanSpace ℝ (Fin 2)
  let T : E →L[ℝ] E := euclideanProjScale
  have he0_norm : ‖EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖ = 1 := by
    simp [EuclideanSpace.single]
  have hT_norm (x : E) : ‖T x‖ = 2 * |x 0| := by
    change ‖euclideanProjScale x‖ = 2 * |x 0|
    rw [euclideanProjScale_apply, norm_smul, Real.norm_eq_abs, he0_norm, mul_one, abs_mul,
      abs_of_pos two_pos]
  have hTe0 : T (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) ≠ 0 := by
    intro h0
    have hn := congrArg norm h0
    rw [hT_norm, norm_zero] at hn
    simp [EuclideanSpace.single] at hn
  have hT_ne : T ≠ 0 := fun h ↦ hTe0 (by simp [h])
  have hmem_ker (z : E) : z ∈ T.ker ↔ z 0 = 0 := by
    rw [LinearMap.mem_ker, coe_coe, ← norm_eq_zero, hT_norm]
    simp
  have hnot_inj : ¬ Function.Injective T := by
    intro hinj
    have h1 : T (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) = T 0 := by
      rw [map_zero, ← coe_coe, ← LinearMap.mem_ker, hmem_ker]; simp [EuclideanSpace.single]
    have hval := congrArg (fun v : E ↦ v 1) (hinj h1)
    simp [EuclideanSpace.single] at hval
  have hinfDist (x : E) : Metric.infDist x (T.ker : Set E) = |x 0| := by
    apply le_antisymm
    · let z : E := x 1 • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
      have hz : z ∈ (T.ker : Set E) := by
        rw [SetLike.mem_coe, hmem_ker]; simp [z, EuclideanSpace.single]
      have hdiff : x - z = x 0 • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by
        refine PiLp.ext fun i ↦ ?_
        fin_cases i
        · change x.ofLp 0 - x.ofLp 1 * 0 = x.ofLp 0 * 1; ring
        · change x.ofLp 1 - x.ofLp 1 * 1 = x.ofLp 0 * 0; ring
      calc Metric.infDist x (T.ker : Set E) ≤ dist x z := Metric.infDist_le_dist_of_mem hz
        _ = ‖x - z‖ := dist_eq_norm x z
        _ = |x 0| := by rw [hdiff, norm_smul, Real.norm_eq_abs, he0_norm, mul_one]
    · refine (Metric.le_infDist ⟨0, T.ker.zero_mem⟩).mpr fun z hz ↦ ?_
      have hz0 : z 0 = 0 := (hmem_ker z).mp hz
      have hsub0 : (x - z) 0 = x 0 := by change x.ofLp 0 - z.ofLp 0 = x.ofLp 0; rw [hz0, sub_zero]
      calc |x 0| = |(x - z) 0| := by rw [hsub0]
        _ = ‖(x - z) 0‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖x - z‖ := PiLp.norm_apply_le (x - z) 0
        _ = dist x z := (dist_eq_norm x z).symm
  have hγ : T.reducedMinModulus = 2 := by
    apply le_antisymm
    · have he0_dist : Metric.infDist (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
          (T.ker : Set E) = 1 := by
        rw [hinfDist]; simp [EuclideanSpace.single]
      have hbdd : BddBelow ((fun z : E ↦ ‖T z‖) ''
          {z : E | Metric.infDist z (T.ker : Set E) = 1}) :=
        ⟨0, by rintro _ ⟨z, -, rfl⟩; exact norm_nonneg (T z)⟩
      refine (csInf_le hbdd ⟨EuclideanSpace.single 0 1, he0_dist, rfl⟩).trans_eq ?_
      dsimp only
      rw [hT_norm]
      simp [EuclideanSpace.single]
    · refine le_reducedMinModulus_of_forall_mul_infDist_le hT_ne fun x ↦ ?_
      rw [hinfDist x, hT_norm x]
  exact ⟨E, inferInstance, inferInstance, inferInstance, T, hT_ne, hnot_inj, hγ,
    (isClosed_range_iff_reducedMinModulus_pos hT_ne).mpr (by linarith)⟩

private lemma tendsto_inv_succ_mul (u : C₀(ℕ, ℝ)) :
    Filter.Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹ * u n) Filter.cofinite (nhds 0) := by
  refine squeeze_zero_norm (fun n ↦ ?_) (by simpa only [norm_zero] using u.tendsto_cofinite.norm)
  rw [norm_mul, Real.norm_of_nonneg (by positivity)]
  have hle : ((n : ℝ) + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
  exact (mul_le_mul_of_nonneg_right hle (norm_nonneg (u n))).trans_eq (one_mul _)

private noncomputable def c0InvSuccDiag : C₀(ℕ, ℝ) →L[ℝ] C₀(ℕ, ℝ) :=
  LinearMap.mkContinuous
    { toFun u := ZeroAtInftyContinuousMap.mkOfDiscrete
        (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹ * u n) (tendsto_inv_succ_mul u)
      map_add' u v := by ext n; simp [mul_add]
      map_smul' c u := by ext n; simp [mul_left_comm] }
    1
    fun u ↦ by
      rw [one_mul]
      refine (ZeroAtInftyContinuousMap.norm_le (norm_nonneg u)).mpr fun n ↦ ?_
      rw [LinearMap.coe_mk, AddHom.coe_mk, ZeroAtInftyContinuousMap.coe_mkOfDiscrete,
        norm_mul, Real.norm_of_nonneg (by positivity)]
      have hle : ((n : ℝ) + 1)⁻¹ ≤ 1 :=
        inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
      exact (mul_le_mul_of_nonneg_right hle (norm_nonneg (u n))).trans
        (by simpa only [one_mul] using ZeroAtInftyContinuousMap.norm_coe_le_norm u n)

private lemma c0InvSuccDiag_apply (u : C₀(ℕ, ℝ)) (n : ℕ) :
    c0InvSuccDiag u n = ((n : ℝ) + 1)⁻¹ * u n :=
  congrFun (ZeroAtInftyContinuousMap.coe_mkOfDiscrete _ _) n

/-- Concrete non-closed-range witness on `C₀(ℕ, ℝ)`: the diagonal multiplier
`u ↦ (n ↦ (n + 1)⁻¹ * u n)` is nonzero and injective, yet has `reducedMinModulus = 0` and
non-closed range. -/
theorem exists_banach_injective_reducedMinModulus_eq_zero :
    ∃ (X : Type) (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X) (_ : CompleteSpace X)
      (T : X →L[ℝ] X),
      T ≠ 0 ∧ Function.Injective T ∧ T.reducedMinModulus = 0 ∧ ¬ IsClosed (T.range : Set X) := by
  let T : C₀(ℕ, ℝ) →L[ℝ] C₀(ℕ, ℝ) := c0InvSuccDiag
  have hTe0 : T (ZeroAtInftyContinuousMap.single 0 (1 : ℝ)) ≠ 0 := by
    intro h0
    have hval := congrArg (fun f : C₀(ℕ, ℝ) ↦ f 0) h0
    change c0InvSuccDiag (ZeroAtInftyContinuousMap.single 0 (1 : ℝ)) 0 = 0 at hval
    simp [c0InvSuccDiag_apply, ZeroAtInftyContinuousMap.single_eq_same] at hval
  have hT_ne : T ≠ 0 := fun h ↦ hTe0 (by simp [h])
  have hinj : Function.Injective T := by
    refine (injective_iff_map_eq_zero T).mpr fun u hu ↦ ?_
    ext n
    have hn : c0InvSuccDiag u n = 0 := congrArg (fun f : C₀(ℕ, ℝ) ↦ f n) hu
    rw [c0InvSuccDiag_apply, mul_eq_zero, inv_eq_zero] at hn
    have hpos : ((n : ℝ) + 1) ≠ 0 := by positivity
    exact hn.resolve_left hpos
  have hker : (T.ker : Set C₀(ℕ, ℝ)) = {0} := by
    rw [LinearMap.ker_eq_bot.mpr hinj]
    rfl
  have hγ_le (n : ℕ) : T.reducedMinModulus ≤ ((n : ℝ) + 1)⁻¹ := by
    let e := ZeroAtInftyContinuousMap.single n (1 : ℝ)
    have he_dist : Metric.infDist e (T.ker : Set C₀(ℕ, ℝ)) = 1 := by
      rw [hker, Metric.infDist_singleton, dist_zero_right,
        ZeroAtInftyContinuousMap.norm_single, norm_one]
    have hTe : T e = ZeroAtInftyContinuousMap.single n (((n : ℝ) + 1)⁻¹) := by
      ext k
      simp only [T, c0InvSuccDiag_apply, e, ZeroAtInftyContinuousMap.single_apply]
      split_ifs with hk <;> simp [hk]
    have hbdd : BddBelow ((fun z : C₀(ℕ, ℝ) ↦ ‖T z‖) ''
        {z : C₀(ℕ, ℝ) | Metric.infDist z (T.ker : Set C₀(ℕ, ℝ)) = 1}) :=
      ⟨0, by rintro _ ⟨z, -, rfl⟩; exact norm_nonneg (T z)⟩
    refine (csInf_le hbdd ⟨e, he_dist, rfl⟩).trans_eq ?_
    dsimp only
    rw [hTe, ZeroAtInftyContinuousMap.norm_single, Real.norm_of_nonneg (by positivity)]
  have hγ : T.reducedMinModulus = 0 := by
    apply le_antisymm _ T.reducedMinModulus_nonneg
    by_contra! hpos
    obtain ⟨n, hn⟩ := exists_nat_gt T.reducedMinModulus⁻¹
    have h1 : ((n : ℝ) + 1)⁻¹ < T.reducedMinModulus := by
      rw [inv_lt_comm₀ (by positivity) hpos]
      linarith
    linarith [hγ_le n]
  have hnot_closed : ¬ IsClosed (T.range : Set C₀(ℕ, ℝ)) := by
    rw [isClosed_range_iff_reducedMinModulus_pos hT_ne, hγ]
    exact lt_irrefl 0
  exact ⟨C₀(ℕ, ℝ), inferInstance, inferInstance, inferInstance, T, hT_ne, hinj, hγ, hnot_closed⟩

/-- Concrete Casazza–Christensen witness on `ℝ` outside the Neumann series regime: for
`A = (3 / 2) • id`, one has `‖A‖ = 3 / 2 > 1`, yet `‖A x‖ ≤ 0 * ‖x‖ + (3 / 5) * ‖(1 + A) x‖` holds
for all `x : ℝ`, and `1 + A` is invertible with `‖Ring.inverse (1 + A)‖ = 2 / 5 ≤ 8 / 5`. -/
theorem real_three_halves_casazza_christensen_witness :
    let A : ℝ →L[ℝ] ℝ := (3 / 2 : ℝ) • ContinuousLinearMap.id ℝ ℝ
    ‖A‖ = 3 / 2 ∧
      1 < ‖A‖ ∧
      (∀ x : ℝ, ‖A x‖ ≤ 0 * ‖x‖ + (3 / 5 : ℝ) * ‖((1 : ℝ →L[ℝ] ℝ) + A) x‖) ∧
      ((1 : ℝ →L[ℝ] ℝ) + A).IsInvertible ∧
      ‖Ring.inverse ((1 : ℝ →L[ℝ] ℝ) + A)‖ = 2 / 5 ∧
      ‖Ring.inverse ((1 : ℝ →L[ℝ] ℝ) + A)‖ ≤ (1 + 3 / 5) / (1 - 0) := by
  intro A
  have hAnorm : ‖A‖ = 3 / 2 := by dsimp only [A]; rw [norm_smul, norm_id]; norm_num
  have hAbound : ∀ x : ℝ, ‖A x‖ ≤ 0 * ‖x‖ + (3 / 5 : ℝ) * ‖((1 : ℝ →L[ℝ] ℝ) + A) x‖ := by
    intro x
    have hAx : A x = (3 / 2 : ℝ) * x := by simp [A]
    have h1Ax : ((1 : ℝ →L[ℝ] ℝ) + A) x = (5 / 2 : ℝ) * x := by
      change x + A x = (5 / 2 : ℝ) * x; rw [hAx]; ring
    rw [hAx, h1Ax, zero_mul, zero_add, norm_mul, norm_mul]
    norm_num
    linarith [norm_nonneg x]
  have hInv : ((1 : ℝ →L[ℝ] ℝ) + A).IsInvertible :=
    isInvertible_one_add_of_norm_apply_le (μ₁ := 0) (μ₂ := 3 / 5)
      (by norm_num) (by norm_num) (by norm_num) hAbound
  have h1A_eq : (1 : ℝ →L[ℝ] ℝ) + A = (5 / 2 : ℝ) • ContinuousLinearMap.id ℝ ℝ :=
    ContinuousLinearMap.ext fun x ↦ by change x + (3 / 2 : ℝ) * x = (5 / 2 : ℝ) * x; ring
  have hInv_eq : Ring.inverse ((1 : ℝ →L[ℝ] ℝ) + A) =
      (2 / 5 : ℝ) • ContinuousLinearMap.id ℝ ℝ := by
    rw [ringInverse_eq_inverse, h1A_eq]
    apply inverse_eq <;>
    · refine ContinuousLinearMap.ext fun x ↦ ?_
      simp only [comp_apply, smul_apply, id_apply, smul_eq_mul]
      ring
  have hInv_norm : ‖Ring.inverse ((1 : ℝ →L[ℝ] ℝ) + A)‖ = 2 / 5 := by
    rw [hInv_eq, norm_smul, norm_id]; norm_num
  exact ⟨hAnorm, by linarith, hAbound, hInv, hInv_norm,
    opNorm_ringInverse_one_add_le_of_norm_apply_le (μ₁ := 0) (μ₂ := 3 / 5)
      (by norm_num) (by norm_num) (by norm_num) hAbound⟩

end Witnesses

end ContinuousLinearMap
