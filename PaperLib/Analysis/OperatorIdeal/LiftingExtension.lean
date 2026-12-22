module

public import PaperLib.Analysis.Normed.InjectiveBanach.Basic
public import PaperLib.Analysis.OperatorIdeal.GelfandBernstein.Basic
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.Normed.Module.Dual
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import TauCeti.Analysis.Normed.Module.Quotient
public import TauCeti.Analysis.Normed.Operator.SNumbers.Kolmogorov
public import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Basic

import PaperLib.Analysis.OperatorIdeal.GelfandBernstein.Duality
import Mathlib.Analysis.Normed.Module.DoubleDual
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.HahnBanach
import TauCeti.Analysis.Normed.Module.Dual.Functoriality
import TauCeti.Analysis.Normed.Module.Dual.LocalReflexivity
import TauCeti.Analysis.Normed.Module.HahnBanach.Basic
import TauCeti.Analysis.Normed.Operator.Compact.Basic

/-!
# Metric Lifting, Metric Extension, and $s$-Number Equalities

The metric lifting property and metric extension property for Banach spaces, their canonical
realizations on $\ell_1(I, \mathbb{K})$ and $\ell_\infty(I, \mathbb{K})$, the resulting
coincidence of approximation numbers with Kolmogorov numbers ($a_n(T) = \delta_n(T)$) and Gelfand
numbers ($a_n(T) = c_n(T)$), Runde's finite-dimensional quotient characterization of compact
operators, the dual Gelfand--Kolmogorov identity $c_n(T^*) = \delta_n(T)$, Hutton's theorem
$a_n(T^*) = a_n(T)$ for compact operators, and the lifting/extension dualities $\delta_n(T^*) =
\delta_n(T)$ and $c_n(T^*) = c_n(T)$.

## Main declarations

* `NormedSpace.HasMetricLiftingProperty`, `NormedSpace.hasMetricLiftingProperty_def`,
  `NormedSpace.hasMetricLiftingProperty_iff`: the $(1 + \varepsilon)$-lifting property for
  bounded linear operators into quotients by closed subspaces.
* `NormedSpace.HasMetricExtensionProperty`, `NormedSpace.hasMetricExtensionProperty_def`,
  `NormedSpace.hasMetricExtensionProperty_iff`,
  `NormedSpace.isLambdaInjective_one_iff_hasMetricExtensionProperty`: the norm-preserving
  extension property from closed subspaces and its equivalence with $1$-injectivity.
* `NormedSpace.hasMetricLiftingProperty_lp_one`,
  `NormedSpace.hasMetricExtensionProperty_lp_infty`: $\ell_1(I, \mathbb{K})$ has the metric
  lifting property and $\ell_\infty(I, \mathbb{K})$ has the metric extension property.
* `ContinuousLinearMap.singularValue_eq_kolmogorovNumber_of_hasMetricLiftingProperty`,
  `ContinuousLinearMap.singularValue_eq_gelfandNumber_of_hasMetricExtensionProperty`,
  `ContinuousLinearMap.singularValue_eq_gelfandNumber_lp_infty`: equality $a_n(T) = \delta_n(T)$
  on metric-lifting domains and $a_n(T) = c_n(T)$ on metric-extending codomains (and
  arbitrary-universe $\ell_\infty(I, \mathbb{K})$).
* `ContinuousLinearMap.isCompactOperator_iff_forall_exists_finiteDimensional_quotient`:
  characterization of compact operators into a Banach space by arbitrarily small finite-dimensional
  quotient norms.
* `ContinuousLinearMap.gelfandNumber_precomp_eq_kolmogorovNumber_of_isCompactOperator`: equality
  $c_n(T^*) = \delta_n(T)$ for every compact operator $T$.
* `ContinuousLinearMap.singularValue_precomp_le`,
  `ContinuousLinearMap.singularValue_precomp_eq_of_isCompactOperator`: unconditional adjoint bound
  $a_n(T^*) \le a_n(T)$ and Hutton's theorem $a_n(T^*) = a_n(T)$ for compact operators.
* `ContinuousLinearMap.kolmogorovNumber_precomp_eq_of_lifting_of_extension`,
  `ContinuousLinearMap.gelfandNumber_precomp_eq_of_compact_of_lifting_of_extension`: adjoint
  identities $\delta_n(T^*) = \delta_n(T)$ and $c_n(T^*) = c_n(T)$ under lifting and extension.

## References

* Asuman Güven Aksoy, Daniel Akech Thiong, *Equality in Degrees of Compactness: Schauder's
  Theorem and s-numbers*, arXiv:2306.03629 (2023) (source licensed under CC BY 4.0).
-/

public section

universe u v w

open scoped NNReal

namespace NormedSpace

/-- A normed `𝕜`-space `X : Type v` has the *metric lifting property* if for every Banach space
`Y : Type (max u v)`, every closed subspace `F ≤ Y`, every `T : X →L[𝕜] (Y ⧸ F)`, and every
`ε > 0`, there exists `S : X →L[𝕜] Y` lifting `T` (`F.mkQL ∘L S = T`) with
`‖S‖ ≤ (1 + ε) * ‖T‖`. -/
def HasMetricLiftingProperty (𝕜 : Type u) [NontriviallyNormedField 𝕜]
    (X : Type v) [NormedAddCommGroup X] [NormedSpace 𝕜 X] : Prop :=
  ∀ (Y : Type (max u v)) [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y]
    (F : Submodule 𝕜 Y) [IsClosed (F : Set Y)]
    (T : X →L[𝕜] (Y ⧸ F)) {ε : ℝ}, 0 < ε →
    ∃ S : X →L[𝕜] Y, F.mkQL ∘L S = T ∧ ‖S‖ ≤ (1 + ε) * ‖T‖

/-- Definitional unfolding for `NormedSpace.HasMetricLiftingProperty`. -/
theorem hasMetricLiftingProperty_def (𝕜 : Type u) [NontriviallyNormedField 𝕜]
    (X : Type v) [NormedAddCommGroup X] [NormedSpace 𝕜 X] :
    HasMetricLiftingProperty 𝕜 X =
      ∀ (Y : Type (max u v)) [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y]
        (F : Submodule 𝕜 Y) [IsClosed (F : Set Y)]
        (T : X →L[𝕜] (Y ⧸ F)) {ε : ℝ}, 0 < ε →
        ∃ S : X →L[𝕜] Y, F.mkQL ∘L S = T ∧ ‖S‖ ≤ (1 + ε) * ‖T‖ :=
  (rfl)

/-- Simplification characterization of `NormedSpace.HasMetricLiftingProperty`. -/
@[simp, grind =]
theorem hasMetricLiftingProperty_iff (𝕜 : Type u) [NontriviallyNormedField 𝕜]
    (X : Type v) [NormedAddCommGroup X] [NormedSpace 𝕜 X] :
    HasMetricLiftingProperty 𝕜 X ↔
      ∀ (Y : Type (max u v)) [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y]
        (F : Submodule 𝕜 Y) [IsClosed (F : Set Y)]
        (T : X →L[𝕜] (Y ⧸ F)) {ε : ℝ}, 0 < ε →
        ∃ S : X →L[𝕜] Y, F.mkQL ∘L S = T ∧ ‖S‖ ≤ (1 + ε) * ‖T‖ :=
  Iff.rfl

/-- A normed `𝕜`-space `Y : Type v` has the *metric extension property* if for every Banach space
`X : Type (max u v)`, every closed subspace `M ≤ X`, and every `T : M →L[𝕜] Y`, there exists
`S : X →L[𝕜] Y` extending `T` (`S ∘L M.subtypeL = T`) with `‖S‖ = ‖T‖`. -/
def HasMetricExtensionProperty (𝕜 : Type u) [NontriviallyNormedField 𝕜]
    (Y : Type v) [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] : Prop :=
  ∀ (X : Type (max u v)) [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    (M : Submodule 𝕜 X) [IsClosed (M : Set X)]
    (T : M →L[𝕜] Y),
    ∃ S : X →L[𝕜] Y, S ∘L M.subtypeL = T ∧ ‖S‖ = ‖T‖

/-- Definitional unfolding for `NormedSpace.HasMetricExtensionProperty`. -/
theorem hasMetricExtensionProperty_def (𝕜 : Type u) [NontriviallyNormedField 𝕜]
    (Y : Type v) [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] :
    HasMetricExtensionProperty 𝕜 Y =
      ∀ (X : Type (max u v)) [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
        (M : Submodule 𝕜 X) [IsClosed (M : Set X)]
        (T : M →L[𝕜] Y),
        ∃ S : X →L[𝕜] Y, S ∘L M.subtypeL = T ∧ ‖S‖ = ‖T‖ :=
  (rfl)

/-- Simplification characterization of `NormedSpace.HasMetricExtensionProperty`. -/
@[simp, grind =]
theorem hasMetricExtensionProperty_iff (𝕜 : Type u) [NontriviallyNormedField 𝕜]
    (Y : Type v) [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] :
    HasMetricExtensionProperty 𝕜 Y ↔
      ∀ (X : Type (max u v)) [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
        (M : Submodule 𝕜 X) [IsClosed (M : Set X)]
        (T : M →L[𝕜] Y),
        ∃ S : X →L[𝕜] Y, S ∘L M.subtypeL = T ∧ ‖S‖ = ‖T‖ :=
  Iff.rfl

/-- Over any nontrivially normed field, a Banach `𝕜`-space `Y` has the metric extension property
if and only if `Y` is `1`-injective. -/
theorem isLambdaInjective_one_iff_hasMetricExtensionProperty
    (𝕜 : Type u) [NontriviallyNormedField 𝕜]
    (Y : Type v) [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y] :
    PaperLib.NormedSpace.IsLambdaInjective 𝕜 1 Y ↔ HasMetricExtensionProperty 𝕜 Y := by
  rw [PaperLib.NormedSpace.isLambdaInjective_iff]
  constructor
  · rintro ⟨_, _, hY⟩ X _ _ _ M hM T
    have : CompleteSpace M := hM.completeSpace_coe
    obtain ⟨S, hSext, hSnorm⟩ := hY X M T
    have hSext' : S ∘L M.subtypeL = T := ContinuousLinearMap.ext fun y ↦ hSext y
    refine ⟨S, hSext', le_antisymm (by simpa using hSnorm) ?_⟩
    calc ‖T‖ = ‖S ∘L M.subtypeL‖ := by rw [hSext']
      _ ≤ ‖S‖ * ‖M.subtypeL‖ := ContinuousLinearMap.opNorm_comp_le S M.subtypeL
      _ ≤ ‖S‖ * 1 := mul_le_mul_of_nonneg_left M.norm_subtypeL_le (norm_nonneg S)
      _ = ‖S‖ := mul_one ‖S‖
  · intro hY
    refine ⟨le_rfl, inferInstance, fun X _ _ _ M hM T ↦ ?_⟩
    have : IsClosed (M : Set X) := by
      have hcomp :=
        (completeSpace_iff_isComplete_range isometry_subtypeVal.isUniformInducing).mp hM
      simpa using hcomp.isClosed
    obtain ⟨S, hSext, hSnorm⟩ := hY X M T
    refine ⟨S, fun y ↦ DFunLike.congr_fun hSext y, ?_⟩
    rw [one_mul, hSnorm]

private lemma exists_lift_lp_one
    (𝕜 : Type u) [NontriviallyNormedField 𝕜] (I : Type v)
    (Y : Type w) [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y]
    (F : Submodule 𝕜 Y) [IsClosed (F : Set Y)]
    (T : lp (fun _ : I ↦ 𝕜) 1 →L[𝕜] (Y ⧸ F)) {ε : ℝ} (hε : 0 < ε) :
    ∃ S : lp (fun _ : I ↦ 𝕜) 1 →L[𝕜] Y, F.mkQL ∘L S = T ∧ ‖S‖ ≤ (1 + ε) * ‖T‖ := by
  classical
  by_cases hT : T = 0
  · subst hT
    exact ⟨0, by simp, by simp⟩
  · have hTpos : 0 < ‖T‖ := norm_pos_iff.mpr hT
    have hlift : ∀ i : I, ∃ y : Y, F.mkQ y = T (lp.single 1 i 1) ∧ ‖y‖ ≤ (1 + ε) * ‖T‖ := by
      intro i
      have hle : ‖T (lp.single 1 i 1)‖ ≤ ‖T‖ := by
        calc ‖T (lp.single 1 i 1)‖ ≤ ‖T‖ * ‖lp.single (E := fun _ : I ↦ 𝕜) 1 i 1‖ :=
              T.le_opNorm _
          _ = ‖T‖ * 1 := by simp [lp.norm_single]
          _ = ‖T‖ := mul_one ‖T‖
      have hlt : ‖T (lp.single 1 i 1)‖ < (1 + ε) * ‖T‖ := by nlinarith
      obtain ⟨y, hyq, hynorm⟩ := Submodule.Quotient.norm_mk_lt (T (lp.single 1 i 1))
        (sub_pos.mpr hlt)
      exact ⟨y, hyq, by linarith⟩
    choose y hyq hynorm using hlift
    let C : ℝ := (1 + ε) * ‖T‖
    have hC : 0 ≤ C := by positivity
    have hp1 : (0 : ℝ) < ENNReal.toReal 1 := by norm_num
    have hnorm_summable : ∀ ξ : lp (fun _ : I ↦ 𝕜) 1, Summable fun i : I ↦ ‖ξ i‖ := by
      intro ξ
      simpa [ENNReal.toReal_one, Real.rpow_one] using (lp.hasSum_norm hp1 ξ).summable
    have hsumm : ∀ ξ : lp (fun _ : I ↦ 𝕜) 1, Summable fun i : I ↦ ξ i • y i := by
      intro ξ
      refine Summable.of_norm_bounded (g := fun i : I ↦ C * ‖ξ i‖)
        ((hnorm_summable ξ).mul_left C) fun i ↦ ?_
      rw [norm_smul, mul_comm]
      exact mul_le_mul_of_nonneg_right (hynorm i) (norm_nonneg _)
    let Slin : lp (fun _ : I ↦ 𝕜) 1 →ₗ[𝕜] Y :=
      { toFun := fun ξ ↦ ∑' i : I, ξ i • y i
        map_add' := fun ξ η ↦ by
          have heq : (fun i : I ↦ (ξ + η) i • y i) = fun i : I ↦ ξ i • y i + η i • y i := by
            ext i; simp [add_smul]
          rw [heq, (hsumm ξ).tsum_add (hsumm η)]
        map_smul' := fun c ξ ↦ by
          have heq : (fun i : I ↦ (c • ξ) i • y i) = fun i : I ↦ c • (ξ i • y i) := by
            ext i; simp [mul_smul]
          rw [heq, RingHom.id_apply, (hsumm ξ).tsum_const_smul c] }
    have hSbound : ∀ ξ : lp (fun _ : I ↦ 𝕜) 1, ‖Slin ξ‖ ≤ C * ‖ξ‖ := by
      intro ξ
      have hnorm_sum : (∑' i : I, ‖ξ i‖) = ‖ξ‖ := by
        have h1 := (lp.hasSum_norm hp1 ξ).tsum_eq
        rw [lp.norm_eq_tsum_rpow hp1]
        simp only [ENNReal.toReal_one, Real.rpow_one, one_div, inv_one] at h1 ⊢
      refine le_of_tendsto' (hsumm ξ).hasSum.norm fun s ↦ ?_
      calc ‖∑ i ∈ s, ξ i • y i‖ ≤ ∑ i ∈ s, ‖ξ i • y i‖ := norm_sum_le s _
        _ ≤ ∑ i ∈ s, C * ‖ξ i‖ := Finset.sum_le_sum fun i _ ↦ by
            rw [norm_smul, mul_comm]
            exact mul_le_mul_of_nonneg_right (hynorm i) (norm_nonneg _)
        _ = C * ∑ i ∈ s, ‖ξ i‖ := (Finset.mul_sum s _ C).symm
        _ ≤ C * ∑' i : I, ‖ξ i‖ :=
            mul_le_mul_of_nonneg_left ((hnorm_summable ξ).sum_le_tsum s fun _ _ ↦ norm_nonneg _) hC
        _ = C * ‖ξ‖ := by rw [hnorm_sum]
    let S : lp (fun _ : I ↦ 𝕜) 1 →L[𝕜] Y := Slin.mkContinuous C hSbound
    refine ⟨S, ContinuousLinearMap.ext fun ξ ↦ ?_, Slin.mkContinuous_norm_le hC hSbound⟩
    change F.mkQL (∑' i : I, ξ i • y i) = T ξ
    have hhs := (lp.hasSum_single (by simp) ξ).map T T.continuous
    rw [(hsumm ξ).map_tsum F.mkQL F.mkQL.continuous, ← hhs.tsum_eq]
    congr 1 with i
    change F.mkQ (ξ i • y i) = T (lp.single 1 i (ξ i))
    rw [map_smul, hyq i, ← map_smul]
    congr 1
    ext j
    by_cases hji : j = i
    · subst hji; simp [lp.single_apply]
    · simp [lp.single_apply, hji]

/-- Every `ℓ₁(I, 𝕜)` space over a nontrivially normed field has the metric lifting property. -/
theorem hasMetricLiftingProperty_lp_one
    (𝕜 : Type u) [NontriviallyNormedField 𝕜] (I : Type v) :
    HasMetricLiftingProperty 𝕜 (lp (fun _ : I ↦ 𝕜) 1) :=
  fun Y _ _ _ F _ T _ hε ↦ exists_lift_lp_one 𝕜 I Y F T hε

/-- Every `ℓ_∞(I, 𝕜)` Banach space over `𝕜` (`[RCLike 𝕜]`) has the metric extension property. -/
theorem hasMetricExtensionProperty_lp_infty (𝕜 : Type u) [RCLike 𝕜] (I : Type v) :
    HasMetricExtensionProperty 𝕜 (lp (fun _ : I ↦ 𝕜) ⊤) :=
  (isLambdaInjective_one_iff_hasMetricExtensionProperty 𝕜 _).mp
    (PaperLib.NormedSpace.isLambdaInjective_lp_infty 𝕜 I)

end NormedSpace

namespace ContinuousLinearMap

private lemma finiteDimensional_of_rank_le_nat {K M : Type*} [DivisionRing K] [AddCommGroup M]
    [Module K M] {n : ℕ} (h : Module.rank K M ≤ n) : FiniteDimensional K M :=
  Module.rank_lt_aleph0_iff.mp (h.trans_lt Cardinal.natCast_lt_aleph0)

private lemma opNorm_le_of_closedBall_one {𝕜 E F : Type*} [RCLike 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]
    (T : E →L[𝕜] F) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ x ∈ Metric.closedBall (0 : E) 1, ‖T x‖ ≤ c) : ‖T‖ ≤ c := by
  refine T.opNorm_le_bound hc fun x ↦ ?_
  by_cases hx : ‖x‖ = 0
  · calc ‖T x‖ ≤ ‖T‖ * ‖x‖ := T.le_opNorm x
      _ = c * ‖x‖ := by rw [hx, mul_zero, mul_zero]
  · have hxpos : 0 < ‖x‖ := lt_of_le_of_ne (norm_nonneg x) (Ne.symm hx)
    have hmem : (algebraMap ℝ 𝕜 ‖x‖⁻¹) • x ∈ Metric.closedBall (0 : E) 1 := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, norm_algebraMap',
        Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hxpos.ne']
    have hle := h ((algebraMap ℝ 𝕜 ‖x‖⁻¹) • x) hmem
    rw [map_smul, norm_smul, norm_algebraMap', Real.norm_eq_abs, abs_inv, abs_norm,
      inv_mul_le_iff₀ hxpos] at hle
    exact hle.trans_eq (mul_comm _ _)

private lemma singularValue_eq_kolmogorovNumber_of_lift
    {𝕜 : Type u} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    {E : Type*} {F : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] (T : E →L[𝕜] F) (n : ℕ)
    (hlift : ∀ (G : Submodule 𝕜 F) [IsClosed (G : Set F)] {δ : ℝ}, 0 < δ →
      ∃ S : E →L[𝕜] F, G.mkQL ∘L S = G.mkQL ∘L T ∧ ‖S‖ ≤ (1 + δ) * ‖G.mkQL ∘L T‖) :
    T.singularValue n = T.kolmogorovNumber n := by
  refine le_antisymm ?_ (T.kolmogorovNumber_le_singularValue n)
  rw [← NNReal.coe_le_coe]
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  set δ : ℝ := min 1 (ε / (2 * (‖T‖ + 1)))
  have hδ : 0 < δ := lt_min zero_lt_one (div_pos hε (by positivity))
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδ2 : δ ≤ ε / (2 * (‖T‖ + 1)) := min_le_right _ _
  have hlt : T.kolmogorovNumber n < T.kolmogorovNumber n + ⟨δ, hδ.le⟩ := by
    exact_mod_cast (lt_add_of_pos_right (T.kolmogorovNumber n : ℝ) hδ)
  obtain ⟨G, hGrank, hGnorm⟩ := T.exists_nnnorm_mkQL_comp_lt_of_kolmogorovNumber_lt hlt
  have : FiniteDimensional 𝕜 G := finiteDimensional_of_rank_le_nat hGrank
  have : IsClosed (G : Set F) := G.isClosed_of_finiteDimensional
  obtain ⟨S, hSlift, hSnorm⟩ := hlift G hδ
  let R : E →L[𝕜] F := T - S
  have hRrange : LinearMap.range (R : E →ₗ[𝕜] F) ≤ G := by
    rintro _ ⟨x, rfl⟩
    rw [← Submodule.Quotient.mk_eq_zero G]
    have hx : G.mkQL (S x) = G.mkQL (T x) := DFunLike.congr_fun hSlift x
    change G.mkQL (T x - S x) = 0
    rw [map_sub, hx, sub_self]
  have hRrank : R.rank ≤ n := (Submodule.rank_mono hRrange).trans hGrank
  have ha_le : (T.singularValue n : ℝ) ≤ ‖S‖ := by
    have h1 := T.singularValue_le_nnnorm_sub hRrank
    have hTR : T - R = S := sub_sub_cancel T S
    rw [hTR] at h1
    exact_mod_cast h1
  have hGnorm' : ‖G.mkQL ∘L T‖ ≤ (T.kolmogorovNumber n : ℝ) + δ := by exact_mod_cast hGnorm.le
  have hkol_le : (T.kolmogorovNumber n : ℝ) ≤ ‖T‖ := by
    exact_mod_cast T.kolmogorovNumber_le_nnnorm n
  have hprod : δ * (‖T‖ + 1) ≤ ε / 2 := by
    rw [le_div_iff₀ (by positivity)] at hδ2
    linarith
  have hδhalf : δ * 1 ≤ ε / 2 := by nlinarith [norm_nonneg T]
  calc (T.singularValue n : ℝ) ≤ ‖S‖ := ha_le
    _ ≤ (1 + δ) * ‖G.mkQL ∘L T‖ := hSnorm
    _ ≤ (1 + δ) * ((T.kolmogorovNumber n : ℝ) + δ) := by gcongr
    _ = (T.kolmogorovNumber n : ℝ) + δ * ((T.kolmogorovNumber n : ℝ) + 1) + δ ^ 2 := by ring
    _ ≤ (T.kolmogorovNumber n : ℝ) + δ * (‖T‖ + 1) + δ * 1 := by nlinarith [sq_nonneg δ]
    _ ≤ (T.kolmogorovNumber n : ℝ) + ε := by linarith

private lemma singularValue_eq_gelfandNumber_of_extend
    {𝕜 : Type u} [NontriviallyNormedField 𝕜]
    {E : Type*} {F : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] (T : E →L[𝕜] F) (n : ℕ)
    (hext : ∀ (M : Submodule 𝕜 E) [IsClosed (M : Set E)] (U : M →L[𝕜] F),
      ∃ S : E →L[𝕜] F, S ∘L M.subtypeL = U ∧ ‖S‖ = ‖U‖) :
    T.singularValue n = T.gelfandNumber n := by
  refine le_antisymm ?_ (T.gelfandNumber_le_singularValue n)
  rw [← NNReal.coe_le_coe]
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hlt : T.gelfandNumber n < T.gelfandNumber n + ⟨ε, hε.le⟩ := by
    exact_mod_cast (lt_add_of_pos_right (T.gelfandNumber n : ℝ) hε)
  obtain ⟨M, hMclosed, hMcodim, hMnorm⟩ := T.exists_nnnorm_comp_subtypeL_lt hlt
  have : IsClosed (M : Set E) := hMclosed
  obtain ⟨S, hSext, hSnorm⟩ := hext M (T ∘L M.subtypeL)
  let R : E →L[𝕜] F := T - S
  have hker : M ≤ LinearMap.ker (R : E →ₗ[𝕜] F) := by
    intro x hx
    have hSx : S x = T x := DFunLike.congr_fun hSext ⟨x, hx⟩
    change T x - S x = 0
    rw [hSx, sub_self]
  have hRfact : (M.liftQ (R : E →ₗ[𝕜] F) hker).comp M.mkQ = (R : E →ₗ[𝕜] F) :=
    LinearMap.ext fun _ ↦ rfl
  have hQfd : FiniteDimensional 𝕜 (E ⧸ M) := finiteDimensional_of_rank_le_nat hMcodim
  have hRrange_eq : LinearMap.range (R : E →ₗ[𝕜] F) =
      LinearMap.range (M.liftQ (R : E →ₗ[𝕜] F) hker) := by
    conv_lhs => rw [← hRfact]
    rw [LinearMap.range_comp, Submodule.range_mkQ, Submodule.map_top]
  have hRfd : FiniteDimensional 𝕜 (LinearMap.range (R : E →ₗ[𝕜] F)) := by
    rw [hRrange_eq]
    exact inferInstance
  have hRrank : R.rank ≤ n := by
    rw [LinearMap.rank, ← Module.finrank_eq_rank, hRrange_eq]
    have h1 := LinearMap.finrank_range_le (M.liftQ (R : E →ₗ[𝕜] F) hker)
    have h2 : Module.finrank 𝕜 (E ⧸ M) ≤ n := by
      exact_mod_cast (Module.finrank_eq_rank 𝕜 (E ⧸ M)).trans_le hMcodim
    exact_mod_cast h1.trans h2
  have ha_le : (T.singularValue n : ℝ) ≤ ‖S‖ := by
    have h1 := T.singularValue_le_nnnorm_sub hRrank
    have hTR : T - R = S := sub_sub_cancel T S
    rw [hTR] at h1
    exact_mod_cast h1
  have hMnorm' : ‖T ∘L M.subtypeL‖ ≤ (T.gelfandNumber n : ℝ) + ε := by exact_mod_cast hMnorm.le
  calc (T.singularValue n : ℝ) ≤ ‖S‖ := ha_le
    _ = ‖T ∘L M.subtypeL‖ := hSnorm
    _ ≤ (T.gelfandNumber n : ℝ) + ε := hMnorm'

section LiftingExtension

variable {𝕜 : Type u} [NontriviallyNormedField 𝕜]

/-- **Carl--Stephani Proposition 2.2.3.** If `E` has the metric lifting property and `F` is a
Banach space, then `aₙ(T) = δₙ(T)` for every `T : E →L[𝕜] F` and `n : ℕ`. -/
theorem singularValue_eq_kolmogorovNumber_of_hasMetricLiftingProperty [CompleteSpace 𝕜]
    {E F : Type v} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]
    (hE : NormedSpace.HasMetricLiftingProperty 𝕜 E) (T : E →L[𝕜] F) (n : ℕ) :
    T.singularValue n = T.kolmogorovNumber n := by
  refine singularValue_eq_kolmogorovNumber_of_lift T n fun G hG {δ} hδ ↦ ?_
  let eF : ULift.{u} F ≃ₗᵢ[𝕜] F := { ULift.moduleEquiv with norm_map' := fun _ ↦ rfl }
  let G' : Submodule 𝕜 (ULift.{u} F) := G.comap eF.toLinearMap
  have : IsClosed (G' : Set (ULift.{u} F)) := hG.preimage eF.continuous
  let eFC : ULift.{u} F →L[𝕜] F := eF.toLinearIsometry.toContinuousLinearMap
  let eFCinv : F →L[𝕜] ULift.{u} F := eF.symm.toLinearIsometry.toContinuousLinearMap
  have hker1 : G' ≤ (G.mkQL ∘L eFC).ker := fun _ hz ↦ (Submodule.Quotient.mk_eq_zero G).mpr hz
  let q1 : (ULift.{u} F ⧸ G') →L[𝕜] (F ⧸ G) := G'.liftQL (G.mkQL ∘L eFC) hker1
  have hker2 : G ≤ (G'.mkQL ∘L eFCinv).ker := fun y hy ↦
    (Submodule.Quotient.mk_eq_zero G').mpr (by change eF (eF.symm y) ∈ G; simpa using hy)
  let q2 : (F ⧸ G) →L[𝕜] (ULift.{u} F ⧸ G') := G.liftQL (G'.mkQL ∘L eFCinv) hker2
  have hq2_le : ‖q2‖ ≤ 1 := (G.norm_liftQL_le _ hker2).trans <|
    (G'.norm_mkQL_comp_le _).trans eF.symm.toLinearIsometry.norm_toContinuousLinearMap_le
  obtain ⟨S', hS'lift, hS'norm⟩ := hE (ULift.{u} F) G' (G'.mkQL ∘L eFCinv ∘L T) hδ
  let S : E →L[𝕜] F := eFC ∘L S'
  have hSlift : G.mkQL ∘L S = G.mkQL ∘L T := by
    ext x
    calc (G.mkQL ∘L S) x = q1 ((G'.mkQL ∘L S') x) := rfl
      _ = q1 ((G'.mkQL ∘L eFCinv ∘L T) x) := by rw [hS'lift]
      _ = G.mkQL (eF (eF.symm (T x))) := rfl
      _ = (G.mkQL ∘L T) x := by simp
  have hSnorm : ‖S‖ ≤ (1 + δ) * ‖G.mkQL ∘L T‖ := by
    have hS_le : ‖S‖ ≤ ‖S'‖ := (opNorm_comp_le eFC S').trans <|
      mul_le_of_le_one_left (norm_nonneg _) eF.toLinearIsometry.norm_toContinuousLinearMap_le
    have hT'_eq : G'.mkQL ∘L eFCinv ∘L T = q2 ∘L (G.mkQL ∘L T) := by ext x; rfl
    have hT'_le : ‖G'.mkQL ∘L eFCinv ∘L T‖ ≤ ‖G.mkQL ∘L T‖ := by
      rw [hT'_eq]
      exact (opNorm_comp_le q2 _).trans (mul_le_of_le_one_left (norm_nonneg _) hq2_le)
    exact hS_le.trans (hS'norm.trans (mul_le_mul_of_nonneg_left hT'_le (by positivity)))
  exact ⟨S, hSlift, hSnorm⟩

/-- **Carl--Stephani Proposition 2.3.3.** If `F` has the metric extension property and `E`, `F`
are Banach spaces, then `aₙ(T) = cₙ(T)` for every `T : E →L[𝕜] F` and `n : ℕ`. -/
theorem singularValue_eq_gelfandNumber_of_hasMetricExtensionProperty
    {E F : Type v} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    (hF : NormedSpace.HasMetricExtensionProperty 𝕜 F) (T : E →L[𝕜] F) (n : ℕ) :
    T.singularValue n = T.gelfandNumber n := by
  refine singularValue_eq_gelfandNumber_of_extend T n fun Mbar hMbar U ↦ ?_
  let Mlift : Submodule 𝕜 (ULift.{u} E) := Mbar.comap ULift.moduleEquiv.toLinearMap
  have hMlift_closed : IsClosed (Mlift : Set (ULift.{u} E)) :=
    hMbar.preimage continuous_uliftDown
  let jM : Mlift →L[𝕜] Mbar :=
    { toLinearMap :=
        ((ULift.moduleEquiv (R := 𝕜) (M := E)).toLinearMap.domRestrict Mlift).codRestrict Mbar
          fun x ↦ x.property
      cont := continuous_induced_rng.mpr (continuous_uliftDown.comp continuous_subtypeVal) }
  obtain ⟨Slift, hSext, hSnorm⟩ := hF (ULift.{u} E) Mlift (U ∘L jM)
  let upL : E →L[𝕜] ULift.{u} E :=
    { toLinearMap := ULift.moduleEquiv.symm.toLinearMap
      cont := continuous_uliftUp }
  let S : E →L[𝕜] F := Slift ∘L upL
  have hSext' : S ∘L Mbar.subtypeL = U := by
    ext x
    exact DFunLike.congr_fun hSext ⟨ULift.up x.val, x.property⟩
  have hSnorm_le : ‖S‖ ≤ ‖U‖ := by
    have hjM_le : ‖jM‖ ≤ 1 := opNorm_le_bound _ zero_le_one fun x ↦ by
      change ‖x.val.down‖ ≤ 1 * ‖x.val‖; simp
    have hup_le : ‖upL‖ ≤ 1 := opNorm_le_bound _ zero_le_one fun x ↦ by
      change ‖ULift.up x‖ ≤ 1 * ‖x‖; simp
    calc ‖S‖ ≤ ‖Slift‖ * ‖upL‖ := opNorm_comp_le Slift upL
      _ ≤ ‖Slift‖ * 1 := mul_le_mul_of_nonneg_left hup_le (norm_nonneg _)
      _ = ‖U ∘L jM‖ := by rw [mul_one, hSnorm]
      _ ≤ ‖U‖ * ‖jM‖ := opNorm_comp_le U jM
      _ ≤ ‖U‖ * 1 := mul_le_mul_of_nonneg_left hjM_le (norm_nonneg _)
      _ = ‖U‖ := mul_one _
  have hSnorm_ge : ‖U‖ ≤ ‖S‖ := by
    calc ‖U‖ = ‖S ∘L Mbar.subtypeL‖ := by rw [hSext']
      _ ≤ ‖S‖ * ‖Mbar.subtypeL‖ := opNorm_comp_le S Mbar.subtypeL
      _ ≤ ‖S‖ * 1 := mul_le_mul_of_nonneg_left Mbar.norm_subtypeL_le (norm_nonneg _)
      _ = ‖S‖ := mul_one _
  exact ⟨S, hSext', le_antisymm hSnorm_le hSnorm_ge⟩

/-- **Carl--Stephani Proposition 2.3.3 for `ℓ_∞(I, 𝕜)` across arbitrary universes.** For any
`𝕜` (`[RCLike 𝕜]`), index type `I`, normed space `E`, and bounded operator
`T : E →L[𝕜] ℓ_∞(I, 𝕜)`, `aₙ(T) = cₙ(T)` for every `n : ℕ`. -/
theorem singularValue_eq_gelfandNumber_lp_infty {𝕜 : Type u} [RCLike 𝕜]
    {I : Type v} {E : Type w} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (T : E →L[𝕜] lp (fun _ : I ↦ 𝕜) ⊤) (n : ℕ) :
    T.singularValue n = T.gelfandNumber n := by
  refine singularValue_eq_gelfandNumber_of_extend T n fun Mbar _ U ↦ ?_
  obtain ⟨S, hSext, hSnorm⟩ := Mbar.exists_extension_lpInfty U
  exact ⟨S, hSext, congrArg NNReal.toReal hSnorm⟩

end LiftingExtension

section CompactQuotientDuality

variable {𝕜 : Type u} [RCLike 𝕜]
  {E : Type v} {F : Type w} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- **Runde's finite-dimensional quotient characterization of compact operators.**
A continuous linear operator `T : E →L[𝕜] F` into a Banach space `F` (`[RCLike 𝕜]`) is compact
if and only if for every `ε > 0` there is a finite-dimensional subspace `G ≤ F` such that
`‖G.mkQL ∘L T‖ < ε`. -/
theorem isCompactOperator_iff_forall_exists_finiteDimensional_quotient [CompleteSpace F]
    (T : E →L[𝕜] F) :
    IsCompactOperator T ↔
      ∀ ε : ℝ, 0 < ε → ∃ G : Submodule 𝕜 F, FiniteDimensional 𝕜 G ∧ ‖G.mkQL ∘L T‖ < ε := by
  have hcb := isCompactOperator_iff_totallyBounded_image_closedBall T.toLinearMap zero_lt_one
  change IsCompactOperator T.toLinearMap ↔ _
  rw [hcb]
  constructor
  · intro htb ε hε
    obtain ⟨s, hsfin, hscover⟩ := Metric.totallyBounded_iff.mp htb (ε / 2) (half_pos hε)
    let G : Submodule 𝕜 F := Submodule.span 𝕜 s
    have hGfd : FiniteDimensional 𝕜 G := FiniteDimensional.span_of_finite 𝕜 hsfin
    refine ⟨G, hGfd, ?_⟩
    have hbound : ‖G.mkQL ∘L T‖ ≤ ε / 2 := by
      refine opNorm_le_of_closedBall_one (G.mkQL ∘L T) (half_pos hε).le fun x hx ↦ ?_
      have hTx : T x ∈ T.toLinearMap '' Metric.closedBall 0 1 := ⟨x, hx, rfl⟩
      obtain ⟨y, hys, hyball⟩ := Set.mem_iUnion₂.mp (hscover hTx)
      have hyG : y ∈ G := Submodule.subset_span hys
      calc ‖(G.mkQL ∘L T) x‖ = Metric.infDist (T x) (G : Set F) := G.norm_mkQL_apply (T x)
        _ ≤ dist (T x) y := Metric.infDist_le_dist_of_mem hyG
        _ ≤ ε / 2 := (Metric.mem_ball.mp hyball).le
    linarith
  · intro hex
    rw [Metric.totallyBounded_iff]
    intro ε hε
    set δ : ℝ := ε / 3
    have hδ : 0 < δ := by positivity
    obtain ⟨G, hGfd, hGnorm⟩ := hex δ hδ
    have : ProperSpace G := FiniteDimensional.proper_rclike 𝕜 G
    have hcomp : IsCompact (Metric.closedBall (0 : G) (‖T‖ + δ)) := isCompact_closedBall _ _
    obtain ⟨t, htfin, htcover⟩ := Metric.totallyBounded_iff.mp hcomp.totallyBounded δ hδ
    refine ⟨Subtype.val '' t, htfin.image _, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    have hq : ‖G.mkQ (T x)‖ < δ := by
      calc ‖G.mkQ (T x)‖ = ‖(G.mkQL ∘L T) x‖ := rfl
        _ ≤ ‖G.mkQL ∘L T‖ * ‖x‖ := (G.mkQL ∘L T).le_opNorm x
        _ ≤ ‖G.mkQL ∘L T‖ * 1 :=
            mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hx) (norm_nonneg _)
        _ = ‖G.mkQL ∘L T‖ := mul_one _
        _ < δ := hGnorm
    obtain ⟨g₀, hg₀G, hTxg₀⟩ := Submodule.Quotient.norm_mk_lt (G.mkQ (T x)) (sub_pos.mpr hq)
    let g := T x - g₀
    have hgG : g ∈ G := by
      rw [← Submodule.Quotient.mk_eq_zero G]
      change G.mkQ (T x - g₀) = 0
      rw [map_sub, sub_eq_zero]
      exact hg₀G.symm
    have hTxg : ‖T x - g‖ < δ := by
      have heq : T x - g = g₀ := sub_sub_cancel _ _
      rw [heq]
      exact hTxg₀.trans_eq (add_sub_cancel _ _)
    have hgnorm : ‖(⟨g, hgG⟩ : G)‖ ≤ ‖T‖ + δ := by
      have hTx1 : ‖T x‖ ≤ ‖T‖ := by
        calc ‖T x‖ ≤ ‖T‖ * ‖x‖ := T.le_opNorm x
          _ ≤ ‖T‖ * 1 := mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hx) (norm_nonneg _)
          _ = ‖T‖ := mul_one _
      change ‖g‖ ≤ ‖T‖ + δ
      have htr : ‖g‖ ≤ ‖T x‖ + ‖T x - g‖ := by
        calc ‖g‖ = ‖T x - (T x - g)‖ := by rw [sub_sub_cancel]
          _ ≤ ‖T x‖ + ‖T x - g‖ := norm_sub_le (T x) (T x - g)
      linarith
    obtain ⟨u, hut, huball⟩ := Set.mem_iUnion₂.mp
      (htcover (mem_closedBall_zero_iff.mpr hgnorm))
    refine Set.mem_iUnion₂.mpr ⟨u.val, ⟨u, hut, rfl⟩, Metric.mem_ball.mpr ?_⟩
    have hgu : ‖g - u.val‖ < δ := by simpa [dist_eq_norm] using Metric.mem_ball.mp huball
    calc dist (T x) u.val = ‖T x - u.val‖ := dist_eq_norm _ _
      _ ≤ ‖T x - g‖ + ‖g - u.val‖ := norm_sub_le_norm_sub_add_norm_sub (T x) g u.val
      _ < δ + δ := add_lt_add hTxg hgu
      _ < ε := by simp only [δ]; linarith

private lemma real_plr_bound {a b c δ ε : ℝ} (hδ : 0 < δ) (ha : a < δ)
    (hb : b ≤ c + 2 * δ) (hprod : δ * (c + 2) ≤ ε / 2) (hrest : δ * (2 + 3 * δ) ≤ ε / 2) :
    a + (1 + δ) * (a + b) ≤ c + ε := by
  have h1 : a + b ≤ c + 3 * δ := by linarith
  have h2 : (1 + δ) * (a + b) ≤ (1 + δ) * (c + 3 * δ) := by nlinarith
  linarith [show a + (1 + δ) * (c + 3 * δ) = c + δ * (c + 2) + (a - δ) + δ * (2 + 3 * δ) by ring]

private lemma plr_local_pointwise_bound {δ c ε : ℝ} (hδ : 0 < δ)
    (hprod : δ * (c + 2) ≤ ε / 2) (hrest : δ * (2 + 3 * δ) ≤ ε / 2)
    {d y_dist w_dist v_dist sv_dist : ℝ}
    (hd : d ≤ y_dist + sv_dist) (hy : y_dist < δ) (hsv : sv_dist ≤ (1 + δ) * v_dist)
    (hv : v_dist ≤ y_dist + w_dist) (hw : w_dist ≤ c + 2 * δ) :
    d ≤ c + ε := by
  have h1 : (1 + δ) * v_dist ≤ (1 + δ) * (y_dist + w_dist) :=
    mul_le_mul_of_nonneg_left hv (by linarith)
  exact hd.trans ((add_le_add_right (hsv.trans h1) y_dist).trans
    (real_plr_bound hδ hy hw hprod hrest))

private lemma rank_image_comap_le {𝕜 : Type u} {M N : Type*} [DivisionRing 𝕜] [AddCommGroup M]
    [Module 𝕜 M] [AddCommGroup N] [Module 𝕜 N] (V W : Submodule 𝕜 M) (S : V →ₗ[𝕜] N) {n : ℕ}
    [FiniteDimensional 𝕜 W] (hW : Module.rank 𝕜 W ≤ n) :
    Module.rank 𝕜 (Submodule.map S (W.comap V.subtype)) ≤ n := by
  let φ : W.comap V.subtype →ₗ[𝕜] Submodule.map S (W.comap V.subtype) :=
    (S.domRestrict (W.comap V.subtype)).codRestrict _ fun ⟨x, hx⟩ ↦ ⟨x, hx, rfl⟩
  have hφ_surj : Function.Surjective φ := fun ⟨_, x, hx, rfl⟩ ↦ ⟨⟨x, hx⟩, rfl⟩
  let ψ : W.comap V.subtype →ₗ[𝕜] W :=
    { toFun := fun x ↦ ⟨x.val.val, x.property⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hψ_inj : Function.Injective ψ :=
    fun _ _ h ↦ Subtype.ext (Subtype.ext (congrArg (Subtype.val : W → M) h))
  have : FiniteDimensional 𝕜 (W.comap V.subtype) := FiniteDimensional.of_injective ψ hψ_inj
  have : FiniteDimensional 𝕜 (Submodule.map S (W.comap V.subtype)) :=
    LinearMap.finiteDimensional_of_surjective φ (LinearMap.range_eq_top.mpr hφ_surj)
  have h1 : Module.finrank 𝕜 (Submodule.map S (W.comap V.subtype)) ≤
      Module.finrank 𝕜 (W.comap V.subtype) := LinearMap.finrank_le_finrank_of_surjective hφ_surj
  have h2 : Module.finrank 𝕜 (W.comap V.subtype) ≤ Module.finrank 𝕜 W :=
    LinearMap.finrank_le_finrank_of_injective hψ_inj
  have h3 : Module.finrank 𝕜 W ≤ n := by
    exact_mod_cast (Module.finrank_eq_rank 𝕜 W).trans_le hW
  rw [← Module.finrank_eq_rank]
  exact_mod_cast (h1.trans h2).trans h3

/-- **Carl--Stephani Proposition 2.5.6.** For every compact operator `T : E →L[𝕜] F` into a
normed space `F` (`[RCLike 𝕜]`), `cₙ(T^*) = δₙ(T)` for all `n : ℕ`. -/
theorem gelfandNumber_precomp_eq_kolmogorovNumber_of_isCompactOperator
    (T : E →L[𝕜] F) (hT : IsCompactOperator T) (n : ℕ) :
    (precomp 𝕜 T : StrongDual 𝕜 F →L[𝕜] StrongDual 𝕜 E).gelfandNumber n =
      T.kolmogorovNumber n := by
  refine le_antisymm (T.gelfandNumber_precomp_le_kolmogorovNumber n) ?_
  let Tstar : StrongDual 𝕜 F →L[𝕜] StrongDual 𝕜 E := precomp 𝕜 T
  rw [← Tstar.kolmogorovNumber_precomp n, ← NNReal.coe_le_coe]
  have hT2norm :
      ‖(precomp 𝕜 Tstar : StrongDual 𝕜 (StrongDual 𝕜 E) →L[𝕜] StrongDual 𝕜 (StrongDual 𝕜 F))‖ =
        ‖T‖ :=
    (norm_precomp Tstar).trans (norm_precomp T)
  generalize hT2def :
      (precomp 𝕜 Tstar : StrongDual 𝕜 (StrongDual 𝕜 E) →L[𝕜] StrongDual 𝕜 (StrongDual 𝕜 F)) = T2
      at hT2norm ⊢
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  set δ : ℝ := min 1 (ε / (2 * (‖T‖ + 5)))
  have hδ : 0 < δ := lt_min zero_lt_one (div_pos hε (by positivity))
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδ2 : δ ≤ ε / (2 * (‖T‖ + 5)) := min_le_right _ _
  have hlt : T2.kolmogorovNumber n < T2.kolmogorovNumber n + ⟨δ, hδ.le⟩ := by
    exact_mod_cast (lt_add_of_pos_right (T2.kolmogorovNumber n : ℝ) hδ)
  obtain ⟨W, hWrank, hWnorm⟩ := T2.exists_nnnorm_mkQL_comp_lt_of_kolmogorovNumber_lt hlt
  have hWfd : FiniteDimensional 𝕜 W := finiteDimensional_of_rank_le_nat hWrank
  have htb : TotallyBounded (T '' Metric.closedBall 0 1) :=
    hT.totallyBounded_image_closedBall 1
  obtain ⟨s, hsfin, hscover⟩ := Metric.totallyBounded_iff.mp htb δ hδ
  let JF := NormedSpace.inclusionInDoubleDual 𝕜 F
  let JE := NormedSpace.inclusionInDoubleDual 𝕜 E
  have : FiniteDimensional 𝕜 (Submodule.span 𝕜 (JF '' s)) :=
    FiniteDimensional.span_of_finite 𝕜 (hsfin.image JF)
  let V : Submodule 𝕜 (StrongDual 𝕜 (StrongDual 𝕜 F)) :=
    W ⊔ Submodule.span 𝕜 (JF '' s)
  have hVfd : FiniteDimensional 𝕜 V :=
    Submodule.finiteDimensional_sup W (Submodule.span 𝕜 (JF '' s))
  obtain ⟨S, hSnorm, -, hSinv⟩ :=
    V.subtypeₗᵢ.exists_continuousLinearMap_of_doubleDual_norm_le_mul
      (⊥ : Submodule 𝕜 (StrongDual 𝕜 F)) hδ
  let G : Submodule 𝕜 F := Submodule.map (S : V →ₗ[𝕜] F) (W.comap V.subtype)
  have hGrank : Module.rank 𝕜 G ≤ n := rank_image_comap_le V W (S : V →ₗ[𝕜] F) hWrank
  have hWnorm' : ‖W.mkQL ∘L T2‖ ≤ (T2.kolmogorovNumber n : ℝ) + δ := by exact_mod_cast hWnorm.le
  have hkol_le : (T2.kolmogorovNumber n : ℝ) ≤ ‖T‖ := by
    have h1 : (T2.kolmogorovNumber n : ℝ) ≤ ‖T2‖ := by
      exact_mod_cast T2.kolmogorovNumber_le_nnnorm n
    rwa [hT2norm] at h1
  have hprod : δ * ((T2.kolmogorovNumber n : ℝ) + 2) ≤ ε / 2 := by
    rw [le_div_iff₀ (by positivity)] at hδ2
    nlinarith [NNReal.coe_nonneg (T2.kolmogorovNumber n)]
  have hrest : δ * (2 + 3 * δ) ≤ ε / 2 := by
    rw [le_div_iff₀ (by positivity)] at hδ2
    nlinarith [norm_nonneg T]
  have hGbound : ‖G.mkQL ∘L T‖ ≤ (T2.kolmogorovNumber n : ℝ) + ε := by
    refine opNorm_le_of_closedBall_one (G.mkQL ∘L T) (by positivity) fun x hx ↦ ?_
    obtain ⟨y, hys, hyball⟩ := Set.mem_iUnion₂.mp (hscover ⟨x, hx, rfl⟩)
    have hTxy : ‖T x - y‖ < δ := by simpa [dist_eq_norm] using Metric.mem_ball.mp hyball
    have hyV : JF y ∈ V := Submodule.mem_sup_right (Submodule.subset_span ⟨y, hys, rfl⟩)
    have hSy : S ⟨JF y, hyV⟩ = y := hSinv ⟨JF y, hyV⟩ y rfl
    have hT2x : T2 (JE x) = JF (T x) := by
      rw [← hT2def]
      exact precomp_precomp_inclusionInDoubleDual T x
    have hJEx : ‖JE x‖ ≤ 1 := by
      have h1 : ‖(NormedSpace.inclusionInDoubleDualLi 𝕜 (E := E)) x‖ ≤ 1 := by
        rw [(NormedSpace.inclusionInDoubleDualLi 𝕜 (E := E)).norm_map]
        exact mem_closedBall_zero_iff.mp hx
      exact h1
    have hq : ‖W.mkQ (JF (T x))‖ < (T2.kolmogorovNumber n : ℝ) + 2 * δ := by
      calc ‖W.mkQ (JF (T x))‖ = ‖(W.mkQL ∘L T2) (JE x)‖ := by rw [← hT2x]; rfl
        _ ≤ ‖W.mkQL ∘L T2‖ * ‖JE x‖ := (W.mkQL ∘L T2).le_opNorm _
        _ ≤ ‖W.mkQL ∘L T2‖ * 1 := mul_le_mul_of_nonneg_left hJEx (norm_nonneg _)
        _ = ‖W.mkQL ∘L T2‖ := mul_one _
        _ ≤ (T2.kolmogorovNumber n : ℝ) + δ := hWnorm'
        _ < (T2.kolmogorovNumber n : ℝ) + 2 * δ := by linarith
    obtain ⟨w₀, hw₀W, hJFxw⟩ := Submodule.Quotient.norm_mk_lt (W.mkQ (JF (T x))) (sub_pos.mpr hq)
    let w := JF (T x) - w₀
    have hwW : w ∈ W := by
      rw [← Submodule.Quotient.mk_eq_zero W]
      change W.mkQ (JF (T x) - w₀) = 0
      rw [map_sub, sub_eq_zero]
      exact hw₀W.symm
    have hwV : w ∈ V := Submodule.mem_sup_left hwW
    have hSwG : S ⟨w, hwV⟩ ∈ G := ⟨⟨w, hwV⟩, hwW, rfl⟩
    have hJFy : ‖JF y - JF (T x)‖ = ‖y - T x‖ := by
      rw [← map_sub]
      exact (NormedSpace.inclusionInDoubleDualLi 𝕜 (E := F)).norm_map (y - T x)
    have hJFxw' : ‖JF (T x) - w‖ ≤ (T2.kolmogorovNumber n : ℝ) + 2 * δ := by
      have heq : JF (T x) - w = w₀ := sub_sub_cancel _ _
      rw [heq]
      exact hJFxw.le.trans_eq (add_sub_cancel _ _)
    have htri1 : ‖JF y - w‖ ≤ ‖T x - y‖ + ‖JF (T x) - w‖ := by
      calc ‖JF y - w‖ ≤ ‖JF y - JF (T x)‖ + ‖JF (T x) - w‖ :=
            norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ = ‖T x - y‖ + ‖JF (T x) - w‖ := by rw [hJFy, norm_sub_rev]
    let vDiff : V := ⟨JF y, hyV⟩ - ⟨w, hwV⟩
    have hvDiff_norm : ‖vDiff‖ = ‖JF y - w‖ := rfl
    have hd0 : ‖(G.mkQL ∘L T) x‖ ≤ ‖T x - y‖ + ‖S vDiff‖ := by
      calc ‖(G.mkQL ∘L T) x‖ = Metric.infDist (T x) (G : Set F) := G.norm_mkQL_apply (T x)
        _ ≤ dist (T x) (S ⟨w, hwV⟩) := Metric.infDist_le_dist_of_mem hSwG
        _ = ‖T x - S ⟨w, hwV⟩‖ := dist_eq_norm _ _
        _ ≤ ‖T x - y‖ + ‖S ⟨JF y, hyV⟩ - S ⟨w, hwV⟩‖ := by
            rw [hSy]; exact norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ = ‖T x - y‖ + ‖S vDiff‖ := by rw [← map_sub]
    have hsv0 : ‖S vDiff‖ ≤ (1 + δ) * ‖JF y - w‖ := by
      rw [← hvDiff_norm]
      exact (hSnorm vDiff).1
    exact plr_local_pointwise_bound hδ hprod hrest hd0 hTxy hsv0 htri1 hJFxw'
  calc (T.kolmogorovNumber n : ℝ) ≤ ‖G.mkQL ∘L T‖ := by
        exact_mod_cast T.kolmogorovNumber_le hGrank
    _ ≤ (T2.kolmogorovNumber n : ℝ) + ε := hGbound

/-- For every bounded linear operator `T : E →L[𝕜] F` (`[RCLike 𝕜]`), `aₙ(T^*) ≤ aₙ(T)`. -/
theorem singularValue_precomp_le (T : E →L[𝕜] F) (n : ℕ) :
    (precomp 𝕜 T : StrongDual 𝕜 F →L[𝕜] StrongDual 𝕜 E).singularValue n ≤ T.singularValue n := by
  refine le_singularValue_iff.mpr fun R hR ↦ ?_
  let W : Submodule 𝕜 F := LinearMap.range R.toLinearMap
  have hWfd : FiniteDimensional 𝕜 W := finiteDimensional_of_rank_le_nat hR
  let Rcod : E →L[𝕜] W := R.codRestrict W fun x ↦ ⟨x, rfl⟩
  have hRfac : R = W.subtypeL.comp Rcod := ContinuousLinearMap.ext fun _ ↦ rfl
  let A : StrongDual 𝕜 W →L[𝕜] StrongDual 𝕜 E := precomp 𝕜 Rcod
  let B : StrongDual 𝕜 F →L[𝕜] StrongDual 𝕜 W := precomp 𝕜 W.subtypeL
  have hpre_fac : (precomp 𝕜 R : StrongDual 𝕜 F →L[𝕜] StrongDual 𝕜 E) = A.comp B := by
    ext f x
    rfl
  let toLin : StrongDual 𝕜 W →ₗ[𝕜] Module.Dual 𝕜 W :=
    { toFun := ContinuousLinearMap.toLinearMap
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have htoLin_inj : Function.Injective toLin := fun _ _ h ↦ ContinuousLinearMap.coe_injective h
  have : FiniteDimensional 𝕜 (Module.Dual 𝕜 W) := inferInstance
  have : FiniteDimensional 𝕜 (StrongDual 𝕜 W) := FiniteDimensional.of_injective toLin htoLin_inj
  have hfin_dual : Module.finrank 𝕜 (StrongDual 𝕜 W) ≤ n := by
    have h1 := LinearMap.finrank_le_finrank_of_injective htoLin_inj
    have h2 : Module.finrank 𝕜 (Module.Dual 𝕜 W) = Module.finrank 𝕜 W :=
      Subspace.dual_finrank_eq
    have h3 : Module.finrank 𝕜 W ≤ n := by
      exact_mod_cast (Module.finrank_eq_rank 𝕜 W).trans_le hR
    exact (h1.trans_eq h2).trans h3
  have hrank_pre : (precomp 𝕜 R : StrongDual 𝕜 F →L[𝕜] StrongDual 𝕜 E).rank ≤ n := by
    have hcoe : ((A.comp B : StrongDual 𝕜 F →L[𝕜] StrongDual 𝕜 E) :
        StrongDual 𝕜 F →ₗ[𝕜] StrongDual 𝕜 E) = A.toLinearMap.comp B.toLinearMap := rfl
    rw [hpre_fac, LinearMap.rank, hcoe]
    have hsub : LinearMap.range (A.toLinearMap.comp B.toLinearMap) ≤
        LinearMap.range A.toLinearMap := LinearMap.range_comp_le_range B.toLinearMap A.toLinearMap
    have : FiniteDimensional 𝕜 (LinearMap.range A.toLinearMap) :=
      LinearMap.finiteDimensional_of_surjective A.toLinearMap.rangeRestrict
        A.toLinearMap.range_rangeRestrict
    have : FiniteDimensional 𝕜 (LinearMap.range (A.toLinearMap.comp B.toLinearMap)) :=
      FiniteDimensional.of_injective (Submodule.inclusion hsub) (Submodule.inclusion_injective hsub)
    have h1 := Submodule.finrank_mono hsub
    have h2 := LinearMap.finrank_range_le A.toLinearMap
    rw [← Module.finrank_eq_rank]
    exact_mod_cast (h1.trans h2).trans hfin_dual
  have hnorm_eq :
      ‖(precomp 𝕜 T : StrongDual 𝕜 F →L[𝕜] StrongDual 𝕜 E) -
          (precomp 𝕜 R : StrongDual 𝕜 F →L[𝕜] StrongDual 𝕜 E)‖₊ = ‖T - R‖₊ := by
    have hsub :
        (precomp 𝕜 T : StrongDual 𝕜 F →L[𝕜] StrongDual 𝕜 E) -
            (precomp 𝕜 R : StrongDual 𝕜 F →L[𝕜] StrongDual 𝕜 E) =
          (precomp 𝕜 (T - R) : StrongDual 𝕜 F →L[𝕜] StrongDual 𝕜 E) := by
      ext f x
      simp [precomp_apply]
    rw [hsub, nnnorm_precomp]
  exact ((precomp 𝕜 T : StrongDual 𝕜 F →L[𝕜] StrongDual 𝕜 E).singularValue_le_nnnorm_sub
    hrank_pre).trans_eq hnorm_eq

/-- **Hutton's theorem.** For every compact operator `T : E →L[𝕜] F` (`[RCLike 𝕜]`),
`aₙ(T^*) = aₙ(T)` for all `n : ℕ`. -/
theorem singularValue_precomp_eq_of_isCompactOperator (T : E →L[𝕜] F)
    (hT : IsCompactOperator T) (n : ℕ) :
    (precomp 𝕜 T : StrongDual 𝕜 F →L[𝕜] StrongDual 𝕜 E).singularValue n =
      T.singularValue n := by
  refine le_antisymm (singularValue_precomp_le T n) ?_
  let Tstar : StrongDual 𝕜 F →L[𝕜] StrongDual 𝕜 E := precomp 𝕜 T
  refine le_trans ?_ (singularValue_precomp_le Tstar n)
  rw [← NNReal.coe_le_coe]
  let T2 : StrongDual 𝕜 (StrongDual 𝕜 E) →L[𝕜] StrongDual 𝕜 (StrongDual 𝕜 F) := precomp 𝕜 Tstar
  have hT2norm : ‖T2‖ = ‖T‖ := (norm_precomp Tstar).trans (norm_precomp T)
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  set δ : ℝ := min 1 (ε / (2 * (‖T‖ + 5)))
  have hδ : 0 < δ := lt_min zero_lt_one (div_pos hε (by positivity))
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδ2 : δ ≤ ε / (2 * (‖T‖ + 5)) := min_le_right _ _
  have hlt : T2.singularValue n < T2.singularValue n + ⟨δ, hδ.le⟩ := by
    exact_mod_cast (lt_add_of_pos_right (T2.singularValue n : ℝ) hδ)
  obtain ⟨A, hArank, hAnorm⟩ := T2.exists_rank_le_nnnorm_sub_lt hlt
  let W : Submodule 𝕜 (StrongDual 𝕜 (StrongDual 𝕜 F)) := LinearMap.range A.toLinearMap
  have hWfd : FiniteDimensional 𝕜 W := finiteDimensional_of_rank_le_nat hArank
  have htb : TotallyBounded (T '' Metric.closedBall 0 1) :=
    hT.totallyBounded_image_closedBall 1
  obtain ⟨s, hsfin, hscover⟩ := Metric.totallyBounded_iff.mp htb δ hδ
  let JF := NormedSpace.inclusionInDoubleDual 𝕜 F
  let JE := NormedSpace.inclusionInDoubleDual 𝕜 E
  have : FiniteDimensional 𝕜 (Submodule.span 𝕜 (JF '' s)) :=
    FiniteDimensional.span_of_finite 𝕜 (hsfin.image JF)
  let V : Submodule 𝕜 (StrongDual 𝕜 (StrongDual 𝕜 F)) :=
    W ⊔ Submodule.span 𝕜 (JF '' s)
  have hVfd : FiniteDimensional 𝕜 V :=
    Submodule.finiteDimensional_sup W (Submodule.span 𝕜 (JF '' s))
  obtain ⟨S, hSnorm, -, hSinv⟩ :=
    V.subtypeₗᵢ.exists_continuousLinearMap_of_doubleDual_norm_le_mul
      (⊥ : Submodule 𝕜 (StrongDual 𝕜 F)) hδ
  let Acod : StrongDual 𝕜 (StrongDual 𝕜 E) →L[𝕜] V :=
    A.codRestrict V fun u ↦ Submodule.mem_sup_left ⟨u, rfl⟩
  let R : E →L[𝕜] F := S.comp (Acod.comp JE)
  have hRrange : LinearMap.range (R : E →ₗ[𝕜] F) ≤ Submodule.map (S : V →ₗ[𝕜] F)
      (W.comap V.subtype) := by
    rintro _ ⟨x, rfl⟩
    refine ⟨Acod (JE x), ⟨JE x, rfl⟩, rfl⟩
  have hRrank : R.rank ≤ n :=
    (Submodule.rank_mono hRrange).trans (rank_image_comap_le V W (S : V →ₗ[𝕜] F) hArank)
  have hAnorm' : ‖T2 - A‖ ≤ (T2.singularValue n : ℝ) + δ := by exact_mod_cast hAnorm.le
  have hsing_le : (T2.singularValue n : ℝ) ≤ ‖T‖ := by
    have h1 : (T2.singularValue n : ℝ) ≤ ‖T2‖ := by exact_mod_cast T2.singularValue_le_nnnorm n
    rwa [hT2norm] at h1
  have hprod : δ * ((T2.singularValue n : ℝ) + 2) ≤ ε / 2 := by
    rw [le_div_iff₀ (by positivity)] at hδ2
    nlinarith [NNReal.coe_nonneg (T2.singularValue n)]
  have hrest : δ * (2 + 3 * δ) ≤ ε / 2 := by
    rw [le_div_iff₀ (by positivity)] at hδ2
    nlinarith [norm_nonneg T]
  have hRbound : ‖T - R‖ ≤ (T2.singularValue n : ℝ) + ε := by
    refine opNorm_le_of_closedBall_one (T - R) (by positivity) fun x hx ↦ ?_
    obtain ⟨y, hys, hyball⟩ := Set.mem_iUnion₂.mp (hscover ⟨x, hx, rfl⟩)
    have hTxy : ‖T x - y‖ < δ := by simpa [dist_eq_norm] using Metric.mem_ball.mp hyball
    have hyV : JF y ∈ V := Submodule.mem_sup_right (Submodule.subset_span ⟨y, hys, rfl⟩)
    have hSy : S ⟨JF y, hyV⟩ = y := hSinv ⟨JF y, hyV⟩ y rfl
    have hT2x : T2 (JE x) = JF (T x) := precomp_precomp_inclusionInDoubleDual T x
    have hJEx : ‖JE x‖ ≤ 1 := by
      have h1 : ‖(NormedSpace.inclusionInDoubleDualLi 𝕜 (E := E)) x‖ ≤ 1 := by
        rw [(NormedSpace.inclusionInDoubleDualLi 𝕜 (E := E)).norm_map]
        exact mem_closedBall_zero_iff.mp hx
      exact h1
    have hJFy : ‖JF y - JF (T x)‖ = ‖y - T x‖ := by
      rw [← map_sub]
      exact (NormedSpace.inclusionInDoubleDualLi 𝕜 (E := F)).norm_map (y - T x)
    have hdiff_tri : ‖JF y - A (JE x)‖ ≤ ‖T x - y‖ + ‖T2 (JE x) - A (JE x)‖ := by
      calc ‖JF y - A (JE x)‖ ≤ ‖JF y - JF (T x)‖ + ‖JF (T x) - A (JE x)‖ :=
            norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ = ‖T x - y‖ + ‖T2 (JE x) - A (JE x)‖ := by rw [hJFy, norm_sub_rev, hT2x]
    have hT2Ax : ‖T2 (JE x) - A (JE x)‖ ≤ (T2.singularValue n : ℝ) + 2 * δ := by
      calc ‖T2 (JE x) - A (JE x)‖ = ‖(T2 - A) (JE x)‖ := rfl
        _ ≤ ‖T2 - A‖ * ‖JE x‖ := (T2 - A).le_opNorm _
        _ ≤ ‖T2 - A‖ * 1 := mul_le_mul_of_nonneg_left hJEx (norm_nonneg _)
        _ = ‖T2 - A‖ := mul_one _
        _ ≤ (T2.singularValue n : ℝ) + δ := hAnorm'
        _ ≤ (T2.singularValue n : ℝ) + 2 * δ := by linarith
    let vDiff : V := ⟨JF y, hyV⟩ - Acod (JE x)
    have hvDiff_norm : ‖vDiff‖ = ‖JF y - A (JE x)‖ := rfl
    have hd0 : ‖(T - R) x‖ ≤ ‖T x - y‖ + ‖S vDiff‖ := by
      calc ‖(T - R) x‖ = ‖T x - S (Acod (JE x))‖ := rfl
        _ ≤ ‖T x - y‖ + ‖S ⟨JF y, hyV⟩ - S (Acod (JE x))‖ := by
            rw [hSy]; exact norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ = ‖T x - y‖ + ‖S vDiff‖ := by rw [← map_sub]
    have hsv0 : ‖S vDiff‖ ≤ (1 + δ) * ‖JF y - A (JE x)‖ := by
      rw [← hvDiff_norm]
      exact (hSnorm vDiff).1
    exact plr_local_pointwise_bound hδ hprod hrest hd0 hTxy hsv0 hdiff_tri hT2Ax
  calc (T.singularValue n : ℝ) ≤ ‖T - R‖ := by
        exact_mod_cast T.singularValue_le_nnnorm_sub hRrank
    _ ≤ (T2.singularValue n : ℝ) + ε := hRbound

end CompactQuotientDuality

section LiftingExtensionDuality

variable {𝕜 : Type u} [RCLike 𝕜]
  {E F : Type v} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]

/-- If `E` has the metric lifting property and `F` has the metric extension property, then
`δₙ(T^*) = δₙ(T)` for every `T : E →L[𝕜] F` and `n : ℕ`. -/
theorem kolmogorovNumber_precomp_eq_of_lifting_of_extension
    (hE : NormedSpace.HasMetricLiftingProperty 𝕜 E)
    (hF : NormedSpace.HasMetricExtensionProperty 𝕜 F) (T : E →L[𝕜] F) (n : ℕ) :
    (precomp 𝕜 T : StrongDual 𝕜 F →L[𝕜] StrongDual 𝕜 E).kolmogorovNumber n =
      T.kolmogorovNumber n := by
  rw [T.kolmogorovNumber_precomp n,
    ← singularValue_eq_gelfandNumber_of_hasMetricExtensionProperty hF T n,
    singularValue_eq_kolmogorovNumber_of_hasMetricLiftingProperty hE T n]

/-- If `E` has the metric lifting property, `F` has the metric extension property, and
`T : E →L[𝕜] F` is compact, then `cₙ(T^*) = cₙ(T)` for every `n : ℕ`. -/
theorem gelfandNumber_precomp_eq_of_compact_of_lifting_of_extension
    (hE : NormedSpace.HasMetricLiftingProperty 𝕜 E)
    (hF : NormedSpace.HasMetricExtensionProperty 𝕜 F)
    (T : E →L[𝕜] F) (hT : IsCompactOperator T) (n : ℕ) :
    (precomp 𝕜 T : StrongDual 𝕜 F →L[𝕜] StrongDual 𝕜 E).gelfandNumber n =
      T.gelfandNumber n := by
  rw [gelfandNumber_precomp_eq_kolmogorovNumber_of_isCompactOperator T hT n,
    ← singularValue_eq_kolmogorovNumber_of_hasMetricLiftingProperty hE T n,
    singularValue_eq_gelfandNumber_of_hasMetricExtensionProperty hF T n]

end LiftingExtensionDuality

end ContinuousLinearMap
