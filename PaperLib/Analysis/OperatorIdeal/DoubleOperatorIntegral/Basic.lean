module

public import PaperLib.Analysis.OperatorIdeal.DoubleOperatorIntegral.HilbertSchmidt
public import PaperLib.Analysis.OperatorIdeal.NuclearTraceClass
public import PaperLib.Analysis.OperatorSpace.HaagerupTensor.DiscreteSchurStability
public import TauCeti.Analysis.OperatorIdeal.Family.TraceClass

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.MeasureTheory.Function.Floor
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Schmidt

/-!
# Trace-Class Double Operator Integrals and Borel Schur Multipliers

Given projection-valued measures `E₁ : TauCeti.ProjValMeasure X H` and
`E₂ : TauCeti.ProjValMeasure Y H` on standard Borel spaces `X` and `Y` acting on a complex
Hilbert space `H`, this module develops trace-class (`S₁`) Schur multipliers, `(S₁)* ≅ B(H)`
duality with the bounded transformer `doubleOpIntegralOp`, Birman–Solomyak Haagerup-series
sufficiency, and universal Borel Schur multipliers including their contractive inclusion into
discrete Schur multipliers.

## Main declarations

* `DoubleOperatorIntegral.TraceClassSpace`, `DoubleOperatorIntegral.traceClassDualEquiv`,
  `DoubleOperatorIntegral.IsSchurMultiplier`, `DoubleOperatorIntegral.schurMultiplierNorm`,
  `DoubleOperatorIntegral.doubleOpIntegralOp`: trace-class Schur multipliers, predual
  representation, transpose symmetry, and isometric `B(H)` transformer.
* `DoubleOperatorIntegral.isSchurMultiplier_of_hasSum_mul`,
  `DoubleOperatorIntegral.schurMultiplierNorm_le_of_hasSum_mul`: Haagerup-series sufficiency.
* `DoubleOperatorIntegral.IsBorelSchurMultiplier`, `DoubleOperatorIntegral.borelSchurNorm`,
  `DoubleOperatorIntegral.discreteSchurNorm_le_borelSchurNorm`: universal Borel Schur multipliers
  and contractive inclusion into discrete Schur multipliers, with positive and Livshits witnesses.

## References

* Aleksei Aleksandrov, Vladimir Peller, *Analytic Schur multipliers*, arXiv:2506.15173 (2025)
  (source licensed under CC0 1.0).
-/

public section

noncomputable section

open MeasureTheory Filter Set Topology InnerProductSpace
open scoped InnerProductSpace ENNReal lp Matrix Matrix.Norms.L2Operator

namespace DoubleOperatorIntegral
/-! ## Trace-class Schur multipliers, `(S₁)* ≅ B(H)` duality, and operator transformers -/
/-- The **trace-class Banach space** `S₁(H)` on a complex Hilbert space `H`. -/
abbrev TraceClassSpace (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] : Type _ :=
  ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge H H).Carrier

section TraceClassPredual
universe u
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
/-- Trace-class norm `‖R‖ = R.toContinuousLinearMap.nuclearENorm.toReal`. -/
theorem norm_traceClassSpace (R : TraceClassSpace H) :
    ‖R‖ = R.toContinuousLinearMap.nuclearENorm.toReal := by
  rw [TauCeti.OperatorGauge.Carrier.norm_def, TauCeti.OperatorIdealFamily.operatorGauge_apply,
    TauCeti.OperatorIdealFamily.gauge_traceClass]
/-- Extended norm `‖R‖ₑ = R.toContinuousLinearMap.nuclearENorm`. -/
theorem enorm_traceClassSpace (R : TraceClassSpace H) :
    ‖R‖ₑ = R.toContinuousLinearMap.nuclearENorm := by
  rw [TauCeti.OperatorGauge.Carrier.enorm_eq_gauge,
    TauCeti.OperatorIdealFamily.operatorGauge_apply, TauCeti.OperatorIdealFamily.gauge_traceClass]
private lemma tcGauge_ne_top (R : TraceClassSpace H) :
    R.toContinuousLinearMap.nuclearENorm ≠ ∞ := by
  simpa [TauCeti.OperatorIdealFamily.operatorGauge_apply,
    TauCeti.OperatorIdealFamily.gauge_traceClass] using R.gauge_lt_top.ne
private lemma gauge_hilbertSchmidt_le_nuclearENorm (T : H →L[ℂ] H) :
    (TauCeti.OperatorIdealFamily.hilbertSchmidt ℂ).gauge T ≤ T.nuclearENorm := by
  have h := TauCeti.OperatorIdealFamily.gauge_schatten_le_of_le (𝕜 := ℂ)
    (le_rfl : (1 : ℝ) ≤ 1) one_le_two one_le_two T
  rwa [TauCeti.OperatorIdealFamily.schatten_two, TauCeti.OperatorIdealFamily.schatten_one,
    TauCeti.OperatorIdealFamily.gauge_traceClass] at h
/-- Contractive continuous linear inclusion `TraceClassSpace H →L[ℂ] HilbertSchmidtSpace H`. -/
def traceClassToHS : TraceClassSpace H →L[ℂ] HilbertSchmidtSpace H :=
  LinearMap.mkContinuous
    { toFun := fun R ↦ ⟨⟨R.toContinuousLinearMap, by
        rw [TauCeti.OperatorGauge.mem_finiteSubmodule,
          TauCeti.OperatorIdealFamily.operatorGauge_apply]
        exact (gauge_hilbertSchmidt_le_nuclearENorm _).trans_lt (tcGauge_ne_top R).lt_top⟩⟩
      map_add' := fun _ _ ↦ HilbertSchmidtSpace.ext_op rfl
      map_smul' := fun _ _ ↦ HilbertSchmidtSpace.ext_op rfl } 1 fun R ↦ by
    have hle := ENNReal.toReal_mono (tcGauge_ne_top R) (gauge_hilbertSchmidt_le_nuclearENorm _)
    rw [TauCeti.OperatorIdealFamily.toReal_gauge_hilbertSchmidt, ← norm_traceClassSpace] at hle
    simpa only [LinearMap.coe_mk, AddHom.coe_mk, one_mul,
      HilbertSchmidtSpace.norm_eq_hilbertSchmidtNorm, HilbertSchmidtSpace.op_def] using hle
@[simp] theorem op_traceClassToHS (R : TraceClassSpace H) :
    (traceClassToHS R).op = R.toContinuousLinearMap := by
  rw [HilbertSchmidtSpace.op_def]; rfl
/-- Rank-one operator `x ↦ ⟪u, x⟫_ℂ • v` bundled as an element of `TraceClassSpace H`. -/
def traceClassRankOne (v u : H) : TraceClassSpace H :=
  ⟨rankOne ℂ v u, ContinuousLinearMap.rankOne_mem_traceClass v u⟩
@[simp] theorem toContinuousLinearMap_traceClassRankOne (v u : H) :
    (traceClassRankOne v u).toContinuousLinearMap = rankOne ℂ v u := by rfl
@[simp] theorem norm_traceClassRankOne (v u : H) : ‖traceClassRankOne v u‖ = ‖v‖ * ‖u‖ := by
  rw [norm_traceClassSpace, toContinuousLinearMap_traceClassRankOne,
    ContinuousLinearMap.nuclearENorm_rankOne, ENNReal.toReal_mul, toReal_eNorm, toReal_eNorm]
/-- Rank-one operator `x ↦ ⟪u, x⟫_ℂ • v` bundled in `HilbertSchmidtSpace H`. -/
def hsRankOne (v u : H) : HilbertSchmidtSpace H := traceClassToHS (traceClassRankOne v u)
@[simp] theorem op_hsRankOne (v u : H) : (hsRankOne v u).op = rankOne ℂ v u := by
  change (traceClassToHS (traceClassRankOne v u)).op = _
  rw [op_traceClassToHS, toContinuousLinearMap_traceClassRankOne]
private lemma adjoint_hsRankOne (v u : H) : (hsRankOne v u).adjoint = hsRankOne u v :=
  HilbertSchmidtSpace.ext_op <| by
    ext x; refine ext_inner_left ℂ fun y ↦ ?_
    rw [HilbertSchmidtSpace.op_adjoint, op_hsRankOne, op_hsRankOne,
      ContinuousLinearMap.adjoint_inner_right, rankOne_apply, rankOne_apply,
      inner_smul_left, inner_smul_right, inner_conj_symm, mul_comm]
omit [CompleteSpace H] in
private lemma nuclearENorm_singular_tsum {T : H →L[ℂ] H} (hfin : T.nuclearENorm ≠ ∞)
    {ι : Type*} {σ : ι → ℝ} (hσ₀ : ∀ i, 0 ≤ σ i) (hσ_null : Tendsto σ cofinite (𝓝 0))
    (hsing : ∀ n, (T.singularValue n : ℝ) = TauCeti.decreasingRearrangement σ n) :
    Summable σ ∧ (∑' i, σ i) = T.nuclearENorm.toReal := by
  have hsum : Summable σ := (TauCeti.summable_decreasingRearrangement_iff hσ₀ hσ_null).1 <| by
    simpa only [hsing] using NNReal.summable_coe.2 (T.nuclearENorm_ne_top_iff_summable.1 hfin)
  refine ⟨hsum, ?_⟩
  rw [← TauCeti.tsum_decreasingRearrangement hσ₀ hσ_null]
  simp_rw [← hsing, ContinuousLinearMap.nuclearENorm_def]
  rw [ENNReal.tsum_toReal_eq fun _ ↦ ENNReal.coe_ne_top]; rfl
/-- **Schmidt expansion in `TraceClassSpace H`.** Every `R : TraceClassSpace H` expands in `S₁`
norm as `∑' i, (σ i : ℂ) • traceClassRankOne (f i) (e i)` with orthonormal `e, f` and
`∑' i, σ i = ‖R‖`. -/
theorem exists_orthonormal_hasSum_traceClassRankOne (R : TraceClassSpace H) :
    ∃ (ι : Type u) (e f : ι → H) (σ : ι → ℝ), Countable ι ∧ Orthonormal ℂ e ∧
      Orthonormal ℂ f ∧ (∀ i, 0 < σ i) ∧ Summable σ ∧
      HasSum (fun i ↦ (σ i : ℂ) • traceClassRankOne (f i) (e i)) R ∧ (∑' i, σ i) = ‖R‖ := by
  obtain ⟨ι, e, f, σ, hcnt, he, hf, hσ_pos, hσ_null, hsum_op, hsing⟩ :=
    IsCompactOperator.exists_orthonormal_hasSum_rankOne
      (R.toContinuousLinearMap.isCompactOperator_of_nuclearENorm_ne_top (tcGauge_ne_top R))
  obtain ⟨hσ_sum, htsum_σ⟩ := nuclearENorm_singular_tsum (tcGauge_ne_top R)
    (fun i ↦ (hσ_pos i).le) hσ_null hsing
  let g : ι → TraceClassSpace H := fun i ↦ (σ i : ℂ) • traceClassRankOne (f i) (e i)
  have hR' : HasSum g (∑' i, g i) := (Summable.of_norm <| hσ_sum.congr fun i ↦ by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (hσ_pos i).le, norm_traceClassRankOne,
      hf.1 i, he.1 i, mul_one, mul_one]).hasSum
  have heq : (∑' i, g i) = R := TauCeti.OperatorGauge.Carrier.ext <| by
    rw [← TauCeti.OperatorGauge.Carrier.toContinuousLinearMapL_apply]
    exact ((hR'.mapL (TauCeti.OperatorGauge.Carrier.toContinuousLinearMapL _)).congr_fun
      fun i ↦ by simp [g]).unique hsum_op
  exact ⟨ι, e, f, σ, hcnt, he, hf, hσ_pos, hσ_sum, heq ▸ hR',
    htsum_σ.trans (norm_traceClassSpace R).symm⟩
/-- Continuous linear maps out of `TraceClassSpace H` are uniquely determined on
`traceClassRankOne`. -/
theorem ext_of_traceClassRankOne {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {L₁ L₂ : TraceClassSpace H →L[ℂ] F}
    (h : ∀ v u : H, L₁ (traceClassRankOne v u) = L₂ (traceClassRankOne v u)) : L₁ = L₂ := by
  ext R
  obtain ⟨_, _, _, _, _, _, _, _, _, hsum, -⟩ := exists_orthonormal_hasSum_traceClassRankOne R
  exact ((hsum.mapL L₁).congr_fun fun i ↦ by rw [map_smul, map_smul, h]).unique (hsum.mapL L₂)
omit [CompleteSpace H] in
private lemma comp_rankOne_left (A : H →L[ℂ] H) (v u : H) :
    A ∘L rankOne ℂ v u = rankOne ℂ (A v) u := by ext x; simp [rankOne_apply]
private lemma comp_left_mem_tc (A : H →L[ℂ] H) (R : TraceClassSpace H) :
    A ∘L R.toContinuousLinearMap ∈
      ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge H H).finiteSubmodule :=
  (TauCeti.OperatorIdealFamily.traceClass ℂ).comp_left_mem_finiteSubmodule A R.mem_finiteSubmodule
/-- Trace pairing functional `R ↦ (A ∘L R).operatorTrace` in the dual of `TraceClassSpace H`. -/
def traceClassDualMap (A : H →L[ℂ] H) : TraceClassSpace H →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun R ↦ (A ∘L R.toContinuousLinearMap).operatorTrace
      map_add' := fun R₁ R₂ ↦ by
        rw [TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_add, ContinuousLinearMap.comp_add,
          ContinuousLinearMap.operatorTrace_add_of_mem_traceClass
            (comp_left_mem_tc A R₁) (comp_left_mem_tc A R₂)]
      map_smul' := fun c R ↦ by
        rw [TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_smul,
          ContinuousLinearMap.comp_smul, ContinuousLinearMap.operatorTrace_smul, smul_eq_mul,
          RingHom.id_apply] } ‖A‖ fun R ↦ by
    have hle := ENNReal.toReal_mono (ENNReal.mul_ne_top eNorm_ne_top (tcGauge_ne_top R)) <| by
      simpa only [TauCeti.OperatorIdealFamily.gauge_traceClass] using
        (TauCeti.OperatorIdealFamily.traceClass ℂ).gauge_comp_left_le A R.toContinuousLinearMap
    rw [ENNReal.toReal_mul, toReal_eNorm, ← norm_traceClassSpace] at hle
    exact (ContinuousLinearMap.norm_operatorTrace_le_nuclearENorm
      (comp_left_mem_tc A R)).trans hle
theorem traceClassDualMap_apply (A : H →L[ℂ] H) (R : TraceClassSpace H) :
    traceClassDualMap A R = (A ∘L R.toContinuousLinearMap).operatorTrace := by rfl
@[simp] theorem traceClassDualMap_traceClassRankOne (A : H →L[ℂ] H) (v u : H) :
    traceClassDualMap A (traceClassRankOne v u) = ⟪u, A v⟫_ℂ := by
  rw [traceClassDualMap_apply, toContinuousLinearMap_traceClassRankOne, comp_rankOne_left,
    ContinuousLinearMap.operatorTrace_rankOne]
private theorem norm_traceClassDualMap (A : H →L[ℂ] H) : ‖traceClassDualMap A‖ = ‖A‖ := by
  refine le_antisymm (LinearMap.mkContinuous_norm_le _ (norm_nonneg A) _)
    (A.opNorm_le_bound (norm_nonneg _) fun v ↦ ?_)
  by_cases hv : ‖A v‖ = 0
  · rw [hv]; positivity
  · refine le_of_mul_le_mul_right ?_ (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hv))
    calc ‖A v‖ * ‖A v‖ = ‖⟪A v, A v⟫_ℂ‖ := by
            rw [inner_self_eq_norm_sq_to_K, norm_pow]; simp [sq]
      _ = ‖traceClassDualMap A (traceClassRankOne v (A v))‖ := by
            rw [traceClassDualMap_traceClassRankOne]
      _ ≤ ‖traceClassDualMap A‖ * ‖traceClassRankOne v (A v)‖ := (traceClassDualMap A).le_opNorm _
      _ = (‖traceClassDualMap A‖ * ‖v‖) * ‖A v‖ := by rw [norm_traceClassRankOne, mul_assoc]
private def traceClassDualInv (L : TraceClassSpace H →L[ℂ] ℂ) : H →L[ℂ] H := by
  have hr_add (v u₁ u₂ : H) :
      traceClassRankOne v (u₁ + u₂) = traceClassRankOne v u₁ + traceClassRankOne v u₂ :=
    TauCeti.OperatorGauge.Carrier.ext <| by
      ext x
      simp only [TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_add, add_apply,
        toContinuousLinearMap_traceClassRankOne, rankOne_apply, inner_add_left, add_smul]
  have hr_smul (v : H) (c : ℂ) (u : H) :
      traceClassRankOne v (c • u) = star c • traceClassRankOne v u :=
    TauCeti.OperatorGauge.Carrier.ext <| by
      ext x
      simp only [TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_smul, smul_apply,
        toContinuousLinearMap_traceClassRankOne, rankOne_apply, inner_smul_left, RCLike.star_def,
        mul_smul]
  have hl_add (v₁ v₂ u : H) :
      traceClassRankOne (v₁ + v₂) u = traceClassRankOne v₁ u + traceClassRankOne v₂ u :=
    TauCeti.OperatorGauge.Carrier.ext <| by
      ext x
      simp only [TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_add, add_apply,
        toContinuousLinearMap_traceClassRankOne, rankOne_apply, smul_add]
  have hl_smul (c : ℂ) (v u : H) :
      traceClassRankOne (c • v) u = c • traceClassRankOne v u :=
    TauCeti.OperatorGauge.Carrier.ext <| by
      ext x
      rw [TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_smul, smul_apply,
        toContinuousLinearMap_traceClassRankOne, toContinuousLinearMap_traceClassRankOne,
        rankOne_apply, rankOne_apply, smul_comm]
  let φ (v : H) : StrongDual ℂ H := LinearMap.mkContinuous
    { toFun := fun u ↦ star (L (traceClassRankOne v u))
      map_add' := fun u₁ u₂ ↦ by rw [hr_add, map_add, star_add]
      map_smul' := fun c u ↦ by
        rw [hr_smul, map_smul, smul_eq_mul, star_mul', star_star, RingHom.id_apply, smul_eq_mul] }
    (‖L‖ * ‖v‖) fun u ↦ by
      simpa only [LinearMap.coe_mk, AddHom.coe_mk, norm_star, ← norm_traceClassRankOne, mul_assoc]
        using L.le_opNorm (traceClassRankOne v u)
  have hφ (v u : H) : ⟪u, (InnerProductSpace.toDual ℂ H).symm (φ v)⟫_ℂ =
      L (traceClassRankOne v u) := by
    have h1 : ⟪(InnerProductSpace.toDual ℂ H).symm (φ v), u⟫_ℂ =
        star (L (traceClassRankOne v u)) := InnerProductSpace.toDual_symm_apply
    rw [← inner_conj_symm, h1, ← RCLike.star_def, star_star]
  exact LinearMap.mkContinuous
    { toFun := fun v ↦ (InnerProductSpace.toDual ℂ H).symm (φ v)
      map_add' := fun v₁ v₂ ↦ ext_inner_left ℂ fun u ↦ by
        rw [hφ, inner_add_right, hφ, hφ, hl_add, map_add]
      map_smul' := fun c v ↦ ext_inner_left ℂ fun u ↦ by
        rw [hφ, inner_smul_right, hφ, hl_smul, map_smul, smul_eq_mul, RingHom.id_apply] }
    ‖L‖ fun v ↦ by
      rw [LinearMap.coe_mk, AddHom.coe_mk, LinearIsometryEquiv.norm_map]
      exact LinearMap.mkContinuous_norm_le _ (mul_nonneg (norm_nonneg L) (norm_nonneg v)) _
private lemma inner_traceClassDualInv (L : TraceClassSpace H →L[ℂ] ℂ) (v u : H) :
    ⟪u, traceClassDualInv L v⟫_ℂ = L (traceClassRankOne v u) := by
  have h1 : ⟪traceClassDualInv L v, u⟫_ℂ = star (L (traceClassRankOne v u)) :=
    InnerProductSpace.toDual_symm_apply
  rw [← inner_conj_symm, h1, ← RCLike.star_def, star_star]
/-- **Canonical isometric duality `(S₁(H))* ≅ B(H)`.** -/
def traceClassDualEquiv : (H →L[ℂ] H) ≃ₗᵢ[ℂ] (TraceClassSpace H →L[ℂ] ℂ) where
  toFun := traceClassDualMap; invFun := traceClassDualInv
  left_inv A := ContinuousLinearMap.ext fun v ↦ ext_inner_left ℂ fun u ↦ by
    rw [inner_traceClassDualInv, traceClassDualMap_traceClassRankOne]
  right_inv L := ext_of_traceClassRankOne fun v u ↦ by
    rw [traceClassDualMap_traceClassRankOne, inner_traceClassDualInv]
  map_add' A₁ A₂ := ext_of_traceClassRankOne fun v u ↦ by
    rw [add_apply, traceClassDualMap_traceClassRankOne, traceClassDualMap_traceClassRankOne,
      traceClassDualMap_traceClassRankOne, add_apply, inner_add_right]
  map_smul' c A := ext_of_traceClassRankOne fun v u ↦ by
    rw [RingHom.id_apply, smul_apply, traceClassDualMap_traceClassRankOne,
      traceClassDualMap_traceClassRankOne, smul_apply, inner_smul_right, smul_eq_mul]
  norm_map' := norm_traceClassDualMap
@[simp] theorem traceClassDualEquiv_apply (A : H →L[ℂ] H) (R : TraceClassSpace H) :
    traceClassDualEquiv A R = (A ∘L R.toContinuousLinearMap).operatorTrace :=
  traceClassDualMap_apply A R
/-- **Unique predual representation `(S₁(H))* ≅ B(H)`.** -/
theorem existsUnique_traceClassDual_rep (L : TraceClassSpace H →L[ℂ] ℂ) :
    ∃! A : H →L[ℂ] H,
      (∀ R : TraceClassSpace H, (A ∘L R.toContinuousLinearMap).operatorTrace = L R) ∧ ‖A‖ = ‖L‖ :=
  ⟨traceClassDualEquiv.symm L,
    ⟨fun R ↦ by simpa only [traceClassDualEquiv_apply] using
      DFunLike.congr_fun (traceClassDualEquiv.apply_symm_apply L) R,
      traceClassDualEquiv.symm.norm_map L⟩,
    fun A ⟨hA, _⟩ ↦ traceClassDualEquiv.injective <| ContinuousLinearMap.ext fun R ↦ by
      rw [traceClassDualEquiv_apply, hA R, traceClassDualEquiv.apply_symm_apply]⟩
end TraceClassPredual

section TraceClassSchur
variable {X Y H : Type*}
  [MeasurableSpace X] [MeasurableSpace Y] [StandardBorelSpace X] [StandardBorelSpace Y]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
/-- **Trace-class (`S₁`) Schur multiplier predicate** with respect to `E₁` and `E₂`. -/
def IsSchurMultiplier (E₁ : TauCeti.ProjValMeasure X H) (E₂ : TauCeti.ProjValMeasure Y H)
    (Φ : X → Y → ℂ) : Prop :=
  ∃ (hm : Measurable (Function.uncurry Φ)) (hb : ∃ B : ℝ, ∀ x y, ‖Φ x y‖ ≤ B),
    ∀ Q : TraceClassSpace H,
      (doubleOpIntegralHS E₁ E₂ (uncurryBoundedBorel Φ hm hb) (traceClassToHS Q)).op ∈
        ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge H H).finiteSubmodule
/-- Definitional expansion of `IsSchurMultiplier`. -/
theorem isSchurMultiplier_def (E₁ : TauCeti.ProjValMeasure X H) (E₂ : TauCeti.ProjValMeasure Y H)
    (Φ : X → Y → ℂ) :
    IsSchurMultiplier E₁ E₂ Φ ↔
      ∃ (hm : Measurable (Function.uncurry Φ)) (hb : ∃ B : ℝ, ∀ x y, ‖Φ x y‖ ≤ B),
        ∀ Q : TraceClassSpace H,
          (doubleOpIntegralHS E₁ E₂ (uncurryBoundedBorel Φ hm hb) (traceClassToHS Q)).op ∈
            ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge H H).finiteSubmodule :=
  Iff.rfl
/-- Underlying `BoundedBorelFunction (X × Y)` symbol of `hΦ : IsSchurMultiplier E₁ E₂ Φ`. -/
def IsSchurMultiplier.symbol {E₁ : TauCeti.ProjValMeasure X H} {E₂ : TauCeti.ProjValMeasure Y H}
    {Φ : X → Y → ℂ} (hΦ : IsSchurMultiplier E₁ E₂ Φ) : TauCeti.BoundedBorelFunction (X × Y) :=
  uncurryBoundedBorel Φ hΦ.choose hΦ.choose_spec.choose
@[simp] theorem IsSchurMultiplier.symbol_apply {E₁ : TauCeti.ProjValMeasure X H}
    {E₂ : TauCeti.ProjValMeasure Y H} {Φ : X → Y → ℂ} (hΦ : IsSchurMultiplier E₁ E₂ Φ)
    (p : X × Y) : hΦ.symbol p = Φ p.1 p.2 := uncurryBoundedBorel_apply _ _ _ p
/-- Joint Borel measurability of `Φ` from `IsSchurMultiplier E₁ E₂ Φ`. -/
theorem IsSchurMultiplier.measurable_uncurry {E₁ : TauCeti.ProjValMeasure X H}
    {E₂ : TauCeti.ProjValMeasure Y H} {Φ : X → Y → ℂ} (hΦ : IsSchurMultiplier E₁ E₂ Φ) :
    Measurable (Function.uncurry Φ) := hΦ.choose
/-- Uniform boundedness of `Φ` from `IsSchurMultiplier E₁ E₂ Φ`. -/
theorem IsSchurMultiplier.exists_bound {E₁ : TauCeti.ProjValMeasure X H}
    {E₂ : TauCeti.ProjValMeasure Y H} {Φ : X → Y → ℂ} (hΦ : IsSchurMultiplier E₁ E₂ Φ) :
    ∃ B : ℝ, ∀ x y, ‖Φ x y‖ ≤ B := hΦ.choose_spec.choose
private def s1LinearMap {E₁ : TauCeti.ProjValMeasure X H} {E₂ : TauCeti.ProjValMeasure Y H}
    {Φ : X → Y → ℂ} (hΦ : IsSchurMultiplier E₁ E₂ Φ) :
    TraceClassSpace H →ₗ[ℂ] TraceClassSpace H where
  toFun Q := ⟨(doubleOpIntegralHS E₁ E₂ hΦ.symbol (traceClassToHS Q)).op,
    hΦ.choose_spec.choose_spec Q⟩
  map_add' _ _ := TauCeti.OperatorGauge.Carrier.ext (by simp [map_add])
  map_smul' _ _ := TauCeti.OperatorGauge.Carrier.ext (by simp [map_smul])
private lemma closed_graph_s1LinearMap {E₁ : TauCeti.ProjValMeasure X H}
    {E₂ : TauCeti.ProjValMeasure Y H} {Φ : X → Y → ℂ} (hΦ : IsSchurMultiplier E₁ E₂ Φ)
    (u : ℕ → TraceClassSpace H) (x y : TraceClassSpace H) (hu : Tendsto u atTop (𝓝 x))
    (hgu : Tendsto (s1LinearMap hΦ ∘ u) atTop (𝓝 y)) : y = s1LinearMap hΦ x := by
  refine TauCeti.OperatorGauge.Carrier.ext ?_
  have hy : Tendsto (fun n ↦ (s1LinearMap hΦ (u n)).toContinuousLinearMap) atTop
      (𝓝 y.toContinuousLinearMap) := by
    simpa only [Function.comp_def,
      TauCeti.OperatorGauge.Carrier.toContinuousLinearMapL_apply] using
      ((TauCeti.OperatorGauge.Carrier.toContinuousLinearMapL _).continuous.tendsto y).comp hgu
  have hx : Tendsto (fun n ↦ (doubleOpIntegralHS E₁ E₂ hΦ.symbol (traceClassToHS (u n))).op)
      atTop (𝓝 ((doubleOpIntegralHS E₁ E₂ hΦ.symbol (traceClassToHS x)).op)) := by
    simpa only [Function.comp_def, HilbertSchmidtSpace.opCLM_apply] using
      ((HilbertSchmidtSpace.opCLM.continuous.comp ((doubleOpIntegralHS E₁ E₂
        hΦ.symbol).continuous.comp traceClassToHS.continuous)).tendsto x).comp hu
  exact tendsto_nhds_unique hy hx
/-- **Closed-graph continuous linear operator on `TraceClassSpace H`** induced by `hΦ`. -/
def IsSchurMultiplier.s1Op {E₁ : TauCeti.ProjValMeasure X H} {E₂ : TauCeti.ProjValMeasure Y H}
    {Φ : X → Y → ℂ} (hΦ : IsSchurMultiplier E₁ E₂ Φ) :
    TraceClassSpace H →L[ℂ] TraceClassSpace H :=
  ContinuousLinearMap.ofSeqClosedGraph (closed_graph_s1LinearMap hΦ)
@[simp] theorem IsSchurMultiplier.toContinuousLinearMap_s1Op {E₁ : TauCeti.ProjValMeasure X H}
    {E₂ : TauCeti.ProjValMeasure Y H} {Φ : X → Y → ℂ} (hΦ : IsSchurMultiplier E₁ E₂ Φ)
    (Q : TraceClassSpace H) :
    (hΦ.s1Op Q).toContinuousLinearMap =
      (doubleOpIntegralHS E₁ E₂ hΦ.symbol (traceClassToHS Q)).op :=
  congrArg TauCeti.OperatorGauge.Carrier.toContinuousLinearMap
    (congrFun (ContinuousLinearMap.coeFn_ofSeqClosedGraph (closed_graph_s1LinearMap hΦ)) Q)
/-- **Schur multiplier norm** of `Φ : X → Y → ℂ` with respect to `E₁` and `E₂`. -/
def schurMultiplierNorm (E₁ : TauCeti.ProjValMeasure X H) (E₂ : TauCeti.ProjValMeasure Y H)
    (Φ : X → Y → ℂ) : ℝ :=
  @dite _ (IsSchurMultiplier E₁ E₂ Φ) (Classical.propDecidable _)
    (fun hΦ ↦ sSup { r : ℝ | ∃ Q : TraceClassSpace H, ‖Q‖ ≤ 1 ∧ r = ‖hΦ.s1Op Q‖ }) (fun _ ↦ 0)
/-- Definitional expansion of `schurMultiplierNorm`. -/
theorem schurMultiplierNorm_def (E₁ : TauCeti.ProjValMeasure X H)
    (E₂ : TauCeti.ProjValMeasure Y H) (Φ : X → Y → ℂ) :
    schurMultiplierNorm E₁ E₂ Φ =
      @dite _ (IsSchurMultiplier E₁ E₂ Φ) (Classical.propDecidable _)
        (fun hΦ ↦ sSup { r : ℝ | ∃ Q : TraceClassSpace H, ‖Q‖ ≤ 1 ∧ r = ‖hΦ.s1Op Q‖ })
        (fun _ ↦ 0) := by rfl
/-- When `hΦ : IsSchurMultiplier E₁ E₂ Φ`, `schurMultiplierNorm E₁ E₂ Φ` equals `‖hΦ.s1Op‖`. -/
theorem schurMultiplierNorm_eq_opNorm {E₁ : TauCeti.ProjValMeasure X H}
    {E₂ : TauCeti.ProjValMeasure Y H} {Φ : X → Y → ℂ} (hΦ : IsSchurMultiplier E₁ E₂ Φ) :
    schurMultiplierNorm E₁ E₂ Φ = ‖hΦ.s1Op‖ := by
  rw [schurMultiplierNorm_def]; split_ifs
  let S : Set ℝ := { r : ℝ | ∃ Q : TraceClassSpace H, ‖Q‖ ≤ 1 ∧ r = ‖hΦ.s1Op Q‖ }
  have h0 : (0 : ℝ) ∈ S := ⟨0, by simp, by simp⟩
  have hbdd : BddAbove S := ⟨‖hΦ.s1Op‖, by
    rintro _ ⟨Q, hQ, rfl⟩
    exact (hΦ.s1Op.le_opNorm Q).trans (mul_le_of_le_one_right (norm_nonneg _) hQ)⟩
  refine le_antisymm (csSup_le ⟨0, h0⟩ fun r ⟨Q, hQ, hr⟩ ↦
      hr ▸ (hΦ.s1Op.le_opNorm Q).trans (mul_le_of_le_one_right (norm_nonneg _) hQ))
    (hΦ.s1Op.opNorm_le_bound (le_csSup hbdd h0) fun Q ↦ ?_)
  by_cases hQ : ‖Q‖ = 0
  · rw [hQ, mul_zero, norm_eq_zero.mp hQ, map_zero, norm_zero]
  · have hpos : 0 < ‖Q‖ := lt_of_le_of_ne (norm_nonneg Q) (Ne.symm hQ)
    have hle := le_csSup hbdd ⟨((‖Q‖⁻¹ : ℝ) : ℂ) • Q, by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le),
        inv_mul_cancel₀ hQ], rfl⟩
    rwa [map_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le),
      inv_mul_le_iff₀ hpos, mul_comm] at hle
/-- Nonnegativity of `schurMultiplierNorm E₁ E₂ Φ`. -/
theorem schurMultiplierNorm_nonneg (E₁ : TauCeti.ProjValMeasure X H)
    (E₂ : TauCeti.ProjValMeasure Y H) (Φ : X → Y → ℂ) : 0 ≤ schurMultiplierNorm E₁ E₂ Φ := by
  by_cases hΦ : IsSchurMultiplier E₁ E₂ Φ
  · rw [schurMultiplierNorm_eq_opNorm hΦ]; exact norm_nonneg _
  · rw [schurMultiplierNorm_def]; split_ifs; rfl
/-- Norm bound `‖hΦ.s1Op Q‖ ≤ schurMultiplierNorm E₁ E₂ Φ * ‖Q‖` on `TraceClassSpace H`. -/
theorem norm_s1Op_apply_le {E₁ : TauCeti.ProjValMeasure X H} {E₂ : TauCeti.ProjValMeasure Y H}
    {Φ : X → Y → ℂ} (hΦ : IsSchurMultiplier E₁ E₂ Φ) (Q : TraceClassSpace H) :
    ‖hΦ.s1Op Q‖ ≤ schurMultiplierNorm E₁ E₂ Φ * ‖Q‖ := by
  rw [schurMultiplierNorm_eq_opNorm hΦ]; exact hΦ.s1Op.le_opNorm Q
/-- **Rank-one reduction for `IsSchurMultiplier` and `schurMultiplierNorm`.** -/
theorem isSchurMultiplier_and_norm_le_of_rankOne {E₁ : TauCeti.ProjValMeasure X H}
    {E₂ : TauCeti.ProjValMeasure Y H} {Φ : X → Y → ℂ} {C : ℝ} (hC : 0 ≤ C)
    (hm : Measurable (Function.uncurry Φ)) (hb : ∃ B : ℝ, ∀ x y, ‖Φ x y‖ ≤ B)
    (hrank : ∀ v u : H, ‖v‖ = 1 → ‖u‖ = 1 →
      ((doubleOpIntegralHS E₁ E₂ (uncurryBoundedBorel Φ hm hb) (hsRankOne v u)).op).nuclearENorm ≤
        ENNReal.ofReal C) :
    IsSchurMultiplier E₁ E₂ Φ ∧ schurMultiplierNorm E₁ E₂ Φ ≤ C := by
  let Φb := uncurryBoundedBorel Φ hm hb
  have hQ_all (Q : TraceClassSpace H) : ∃ S : TraceClassSpace H,
      S.toContinuousLinearMap = (doubleOpIntegralHS E₁ E₂ Φb (traceClassToHS Q)).op ∧
        ‖S‖ ≤ C * ‖Q‖ := by
    obtain ⟨ι, e, f, σ, _, he, hf, hσ_pos, hσ_sum, hQ_sum, hσ_tsum⟩ :=
      exists_orthonormal_hasSum_traceClassRankOne Q
    let W : ι → TraceClassSpace H := fun i ↦
      ⟨(doubleOpIntegralHS E₁ E₂ Φb (hsRankOne (f i) (e i))).op, by
        rw [TauCeti.OperatorGauge.mem_finiteSubmodule,
          TauCeti.OperatorIdealFamily.operatorGauge_apply,
          TauCeti.OperatorIdealFamily.gauge_traceClass]
        exact (hrank (f i) (e i) (hf.1 i) (he.1 i)).trans_lt ENNReal.ofReal_lt_top⟩
    have hterm_le (i : ι) : ‖(σ i : ℂ) • W i‖ ≤ σ i * C := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (hσ_pos i).le, norm_traceClassSpace]
      exact mul_le_mul_of_nonneg_left ((ENNReal.toReal_mono ENNReal.ofReal_ne_top
        (hrank (f i) (e i) (hf.1 i) (he.1 i))).trans (by rw [ENNReal.toReal_ofReal hC]))
        (hσ_pos i).le
    have hnorm_sum : Summable (fun i ↦ ‖(σ i : ℂ) • W i‖) :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le (hσ_sum.mul_right C)
    refine ⟨∑' i, (σ i : ℂ) • W i, ?_, (norm_tsum_le_tsum_norm hnorm_sum).trans
      ((hnorm_sum.tsum_le_tsum hterm_le (hσ_sum.mul_right C)).trans (by
        rw [tsum_mul_right, hσ_tsum, mul_comm]))⟩
    have h₁ := (Summable.of_norm hnorm_sum).hasSum.mapL
      (TauCeti.OperatorGauge.Carrier.toContinuousLinearMapL _)
    have h₂ := hQ_sum.mapL (HilbertSchmidtSpace.opCLM.comp
      ((doubleOpIntegralHS E₁ E₂ Φb).comp traceClassToHS))
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      HilbertSchmidtSpace.opCLM_apply] at h₂
    rw [← TauCeti.OperatorGauge.Carrier.toContinuousLinearMapL_apply]
    refine (h₁.congr_fun fun i ↦ ?_).unique h₂
    rw [map_smul, map_smul, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      HilbertSchmidtSpace.opCLM_apply, TauCeti.OperatorGauge.Carrier.toContinuousLinearMapL_apply]
    change (σ i : ℂ) • (W i).toContinuousLinearMap =
      (σ i : ℂ) • (doubleOpIntegralHS E₁ E₂ Φb (hsRankOne (f i) (e i))).op
    rfl
  have hΦ : IsSchurMultiplier E₁ E₂ Φ := ⟨hm, hb, fun Q ↦ by
    obtain ⟨S, hS, -⟩ := hQ_all Q; exact hS ▸ S.mem_finiteSubmodule⟩
  refine ⟨hΦ, ?_⟩; rw [schurMultiplierNorm_eq_opNorm hΦ]
  refine hΦ.s1Op.opNorm_le_bound hC fun Q ↦ ?_
  obtain ⟨S, hS, hS_le⟩ := hQ_all Q
  rwa [show hΦ.s1Op Q = S from TauCeti.OperatorGauge.Carrier.ext <| by
    rw [hΦ.toContinuousLinearMap_s1Op, show hΦ.symbol = Φb from by ext p; simp [Φb], hS]]
/-- **Conjugate-transpose symmetry of `IsSchurMultiplier`.** -/
theorem IsSchurMultiplier.conjSwap {E₁ : TauCeti.ProjValMeasure X H}
    {E₂ : TauCeti.ProjValMeasure Y H} {Φ : X → Y → ℂ} (hΦ : IsSchurMultiplier E₁ E₂ Φ) :
    IsSchurMultiplier E₂ E₁ (fun y x ↦ star (Φ x y)) ∧
      schurMultiplierNorm E₂ E₁ (fun y x ↦ star (Φ x y)) ≤ schurMultiplierNorm E₁ E₂ Φ := by
  have hm : Measurable (Function.uncurry fun y x ↦ star (Φ x y)) :=
    continuous_star.measurable.comp (hΦ.measurable_uncurry.comp measurable_swap)
  obtain ⟨B, hB⟩ := hΦ.exists_bound
  have hb : ∃ B : ℝ, ∀ y x, ‖star (Φ x y)‖ ≤ B := ⟨B, fun y x ↦ by rw [norm_star]; exact hB x y⟩
  refine isSchurMultiplier_and_norm_le_of_rankOne (schurMultiplierNorm_nonneg E₁ E₂ Φ) hm hb
    fun v u hv hu ↦ ?_
  rw [show uncurryBoundedBorel (fun y x ↦ star (Φ x y)) hm hb = star (swapSymbol hΦ.symbol) by
    ext ⟨y, x⟩; simp, ← adjoint_hsRankOne u v,
    ← doubleOpIntegralHS_adjoint_op E₁ E₂ hΦ.symbol (hsRankOne u v),
    ContinuousLinearMap.nuclearENorm_adjoint, hsRankOne, ← hΦ.toContinuousLinearMap_s1Op,
    ← enorm_traceClassSpace, ← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal <| by
    simpa [norm_traceClassRankOne, hu, hv] using norm_s1Op_apply_le hΦ (traceClassRankOne u v)
private lemma pvm_inner_integral_star {Z : Type*} [MeasurableSpace Z]
    (P : TauCeti.ProjValMeasure Z H) (ξ : H) (φ₁ φ₂ : TauCeti.BoundedBorelFunction Z) :
    ⟪P.integral (star φ₁) ξ, P.integral (star φ₂) ξ⟫_ℂ =
      star ⟪P.integral φ₁ ξ, P.integral φ₂ ξ⟫_ℂ := by
  calc ⟪P.integral (star φ₁) ξ, P.integral (star φ₂) ξ⟫_ℂ
      = ⟪ξ, ContinuousLinearMap.adjoint (P.integral (star φ₁)) (P.integral (star φ₂) ξ)⟫_ℂ :=
          (ContinuousLinearMap.adjoint_inner_right _ _ _).symm
    _ = ⟪ξ, P.integral (star φ₂ * φ₁) ξ⟫_ℂ := by
          rw [← ContinuousLinearMap.star_eq_adjoint, ← map_star, star_star, ← mul_apply_eq_comp,
            ← map_mul, mul_comm]
    _ = ⟪P.integral φ₂ ξ, P.integral φ₁ ξ⟫_ℂ := by
          rw [map_mul, mul_apply_eq_comp, map_star, ContinuousLinearMap.star_eq_adjoint,
            ContinuousLinearMap.adjoint_inner_right]
    _ = star ⟪P.integral φ₁ ξ, P.integral φ₂ ξ⟫_ℂ := by rw [RCLike.star_def, inner_conj_symm]
private lemma pvm_norm_integral_star {Z : Type*} [MeasurableSpace Z]
    (P : TauCeti.ProjValMeasure Z H) (ξ : H) (φ : TauCeti.BoundedBorelFunction Z) :
    ‖P.integral (star φ) ξ‖ = ‖P.integral φ ξ‖ :=
  (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by simp [P.norm_sq_integral_apply])
private lemma doi_inner_star_symbol (E₁ : TauCeti.ProjValMeasure X H)
    (E₂ : TauCeti.ProjValMeasure Y H) (Ψ : TauCeti.BoundedBorelFunction (X × Y))
    (v u : H) (f : TauCeti.BoundedBorelFunction X) (g : TauCeti.BoundedBorelFunction Y) :
    ⟪E₁.integral (star f) v,
        (doubleOpIntegralHS E₁ E₂ (star Ψ) (hsRankOne v u)).op (E₂.integral (star g) u)⟫_ℂ =
      star ⟪E₁.integral f v,
        (doubleOpIntegralHS E₁ E₂ Ψ (hsRankOne v u)).op (E₂.integral g u)⟫_ℂ := by
  let R₀ := hsRankOne v u
  let w₁ := E₁.integral (star f) v; let z₁ := E₂.integral (star g) u
  let w₂ := E₁.integral f v; let z₂ := E₂.integral g u
  rw [← sub_eq_zero]
  refine eq_zero_of_forall_indicator_prod
    (D := fun Θ ↦ ⟪w₁, (doubleOpIntegralHS E₁ E₂ (star Θ) R₀).op z₁⟫_ℂ -
      star ⟪w₂, (doubleOpIntegralHS E₁ E₂ Θ R₀).op z₂⟫_ℂ)
    (((innerSL ℂ w₁).continuous.comp ((ContinuousLinearMap.apply ℂ H z₁).continuous.comp
      ((continuous_doubleOpIntegralHS_op E₁ E₂ R₀).comp continuous_star))).sub
      (continuous_star.comp ((innerSL ℂ w₂).continuous.comp
        ((ContinuousLinearMap.apply ℂ H z₂).continuous.comp
          (continuous_doubleOpIntegralHS_op E₁ E₂ R₀)))))
    (by simp) (fun Φ₁ Φ₂ ↦ by simp [doubleOpIntegralHS_add, inner_add_right]; ring)
    (fun c Φ hΦ ↦ by
      simp only [star_smul, doubleOpIntegralHS_smul, smul_apply, HilbertSchmidtSpace.op_smul,
        inner_smul_right, star_mul', ← mul_sub, hΦ, mul_zero])
    (fun k hk hdisj ↦ ?_) (fun {A} hA {B} hB ↦ ?_) Ψ
  · have h1 := (((innerSL ℂ w₁).continuous.comp
      (ContinuousLinearMap.apply ℂ H z₁).continuous).tendsto _).comp
        (tendsto_sum_doubleOpIntegralHS_indicator_op E₁ E₂ R₀ hk hdisj)
    have h2 := (((innerSL ℂ w₂).continuous.comp
      (ContinuousLinearMap.apply ℂ H z₂).continuous).tendsto _).comp
        (tendsto_sum_doubleOpIntegralHS_indicator_op E₁ E₂ R₀ hk hdisj)
    simp only [Function.comp_def, ContinuousLinearMap.apply_apply, innerSL_apply_apply,
      sum_apply] at h1 h2
    have h1' : Tendsto (fun n ↦ ∑ x < n, ⟪w₁, (doubleOpIntegralHS E₁ E₂
        (star (TauCeti.BoundedBorelFunction.indicator (k x) (hk x) 1)) R₀).op z₁⟫_ℂ) atTop
        (𝓝 ⟪w₁, (doubleOpIntegralHS E₁ E₂ (star
          (TauCeti.BoundedBorelFunction.indicator (⋃ j, k j) (.iUnion hk) 1)) R₀).op z₁⟫_ℂ) := by
      simpa only [star_indicator_one, inner_sum] using h1
    refine (h1'.sub h2.star).congr fun n ↦ ?_
    simp [inner_sum, star_sum, ← Finset.sum_sub_distrib]
  · have hB_star : star (TauCeti.BoundedBorelFunction.indicator B hB 1 * g) =
        TauCeti.BoundedBorelFunction.indicator B hB 1 * star g := by
      ext y; by_cases hy : y ∈ B <;> simp [hy]
    rw [star_indicator_one, doubleOpIntegralHS_indicator_prod_op E₁ E₂ hA hB, op_hsRankOne]
    simp only [w₁, z₁, w₂, z₂, ContinuousLinearMap.comp_apply, rankOne_apply, map_smul,
      inner_smul_right, star_mul', sub_eq_zero]
    congr 1
    · rw [← E₂.integral_indicator hB, ← mul_apply_eq_comp, ← map_mul, ← mul_apply_eq_comp,
        ← map_mul, ← hB_star]
      simpa using
        pvm_inner_integral_star E₂ u 1 (TauCeti.BoundedBorelFunction.indicator B hB 1 * g)
    · rw [← E₁.integral_indicator hA, ← star_indicator_one A hA,
        pvm_inner_integral_star E₁ v f (TauCeti.BoundedBorelFunction.indicator A hA 1),
        star_indicator_one]
private lemma doi_orthog_left (E₁ : TauCeti.ProjValMeasure X H) (E₂ : TauCeti.ProjValMeasure Y H)
    (Ψ : TauCeti.BoundedBorelFunction (X × Y)) {v u y : H}
    (hy : ∀ f : TauCeti.BoundedBorelFunction X, ⟪y, E₁.integral f v⟫_ℂ = 0) (x : H) :
    ⟪y, (doubleOpIntegralHS E₁ E₂ Ψ (hsRankOne v u)).op x⟫_ℂ = 0 := by
  let R₀ := hsRankOne v u
  refine eq_zero_of_forall_indicator_prod
    (D := fun Θ ↦ ⟪y, (doubleOpIntegralHS E₁ E₂ Θ R₀).op x⟫_ℂ)
    ((innerSL ℂ y).continuous.comp ((ContinuousLinearMap.apply ℂ H x).continuous.comp
      (continuous_doubleOpIntegralHS_op E₁ E₂ R₀)))
    (by simp) (fun Φ₁ Φ₂ ↦ by simp [doubleOpIntegralHS_add, inner_add_right])
    (fun c Φ hΦ ↦ by simp [doubleOpIntegralHS_smul, inner_smul_right, hΦ]) (fun k hk hdisj ↦ ?_)
    (fun {A} hA {B} hB ↦ ?_) Ψ
  · refine (((((innerSL ℂ y).continuous.comp (ContinuousLinearMap.apply ℂ H x).continuous).tendsto
      _).comp (tendsto_sum_doubleOpIntegralHS_indicator_op E₁ E₂ R₀ hk hdisj))).congr
      fun n ↦ by simp [inner_sum]
  · rw [doubleOpIntegralHS_indicator_prod_op E₁ E₂ hA hB, op_hsRankOne]
    simp only [ContinuousLinearMap.comp_apply, rankOne_apply, map_smul, inner_smul_right,
      ← E₁.integral_indicator hA, hy, mul_zero]
private lemma doi_orthog_right (E₁ : TauCeti.ProjValMeasure X H) (E₂ : TauCeti.ProjValMeasure Y H)
    (Ψ : TauCeti.BoundedBorelFunction (X × Y)) {v u x : H}
    (hx : ∀ g : TauCeti.BoundedBorelFunction Y, ⟪E₂.integral g u, x⟫_ℂ = 0) :
    (doubleOpIntegralHS E₁ E₂ Ψ (hsRankOne v u)).op x = 0 := by
  refine ext_inner_left ℂ fun y ↦ ?_
  rw [inner_zero_right, ← ContinuousLinearMap.adjoint_inner_left,
    doubleOpIntegralHS_adjoint_op E₁ E₂ Ψ (hsRankOne v u), adjoint_hsRankOne,
    ← inner_conj_symm, ← RCLike.star_def, star_eq_zero]
  exact doi_orthog_left E₂ E₁ (star (swapSymbol Ψ))
    (fun g ↦ by rw [← inner_conj_symm, hx g, map_zero]) y
private def cyclicSubmodule {Z : Type*} [MeasurableSpace Z] (P : TauCeti.ProjValMeasure Z H)
    (ξ : H) : Submodule ℂ H :=
  LinearMap.range
    { toFun := fun φ : TauCeti.BoundedBorelFunction Z ↦ P.integral φ ξ
      map_add' := fun φ₁ φ₂ ↦ by rw [map_add, add_apply]
      map_smul' := fun c φ ↦ by rw [map_smul, smul_apply, RingHom.id_apply] }
private lemma exists_conj_limit {Z : Type*} [MeasurableSpace Z] (P : TauCeti.ProjValMeasure Z H)
    (ξ : H) {w : H} (hw : w ∈ (cyclicSubmodule P ξ).topologicalClosure) :
    ∃ φ : ℕ → TauCeti.BoundedBorelFunction Z,
      Tendsto (fun n ↦ P.integral (φ n) ξ) atTop (𝓝 w) ∧
      ∃ w' : H, Tendsto (fun n ↦ P.integral (star (φ n)) ξ) atTop (𝓝 w') := by
  rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe, cyclicSubmodule, LinearMap.coe_range,
    mem_closure_iff_seq_limit] at hw
  obtain ⟨seq, hseq_mem, hseq_lim⟩ := hw; choose φ hφ using hseq_mem
  have hlim : Tendsto (fun n ↦ P.integral (φ n) ξ) atTop (𝓝 w) :=
    hseq_lim.congr fun n ↦ (hφ n).symm
  refine ⟨φ, hlim, cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.mpr fun ε hε ↦ ?_)⟩
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hlim.cauchySeq ε hε
  refine ⟨N, fun n hn m hm ↦ ?_⟩
  rw [dist_eq_norm, ← sub_apply, ← map_sub, ← star_sub, pvm_norm_integral_star, map_sub,
    sub_apply, ← dist_eq_norm]
  exact hN n hn m hm
/-- **Conjugate symmetry of `IsSchurMultiplier`.** -/
theorem IsSchurMultiplier.conj {E₁ : TauCeti.ProjValMeasure X H}
    {E₂ : TauCeti.ProjValMeasure Y H} {Φ : X → Y → ℂ} (hΦ : IsSchurMultiplier E₁ E₂ Φ) :
    IsSchurMultiplier E₁ E₂ (fun x y ↦ star (Φ x y)) ∧
      schurMultiplierNorm E₁ E₂ (fun x y ↦ star (Φ x y)) ≤ schurMultiplierNorm E₁ E₂ Φ := by
  have hm : Measurable (Function.uncurry fun x y ↦ star (Φ x y)) :=
    continuous_star.measurable.comp hΦ.measurable_uncurry
  obtain ⟨B, hB⟩ := hΦ.exists_bound
  have hb : ∃ B : ℝ, ∀ x y, ‖star (Φ x y)‖ ≤ B := ⟨B, fun x y ↦ by rw [norm_star]; exact hB x y⟩
  refine isSchurMultiplier_and_norm_le_of_rankOne (schurMultiplierNorm_nonneg E₁ E₂ Φ) hm hb
    fun v u hv hu ↦ ?_
  rw [show uncurryBoundedBorel (fun x y ↦ star (Φ x y)) hm hb = star hΦ.symbol by
    ext ⟨x, y⟩; simp]
  let T := (doubleOpIntegralHS E₁ E₂ hΦ.symbol (hsRankOne v u)).op
  let T' := (doubleOpIntegralHS E₁ E₂ (star hΦ.symbol) (hsRankOne v u)).op
  have hT_le : T.nuclearENorm ≤ ENNReal.ofReal (schurMultiplierNorm E₁ E₂ Φ) := by
    rw [show T = (hΦ.s1Op (traceClassRankOne v u)).toContinuousLinearMap from
      (hΦ.toContinuousLinearMap_s1Op _).symm, ← enorm_traceClassSpace, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal <| by
      simpa [norm_traceClassRankOne, hv, hu] using norm_s1Op_apply_le hΦ (traceClassRankOne v u)
  have hT_fin : T.nuclearENorm ≠ ∞ := (hT_le.trans_lt ENNReal.ofReal_lt_top).ne
  obtain ⟨ι, e, f, σ, _, he, hf, hσ_pos, hσ_null, hsum_T, hsing⟩ :=
    IsCompactOperator.exists_orthonormal_hasSum_rankOne
      (T.isCompactOperator_of_nuclearENorm_ne_top hT_fin)
  obtain ⟨hσ_sum, htsum_σ⟩ :=
    nuclearENorm_singular_tsum hT_fin (fun i ↦ (hσ_pos i).le) hσ_null hsing
  let K₁ := (cyclicSubmodule E₁ v).topologicalClosure
  let K₂ := (cyclicSubmodule E₂ u).topologicalClosure
  have hf_mem (i : ι) : f i ∈ K₁ := by
    dsimp only [K₁]; rw [← Submodule.orthogonal_orthogonal_eq_closure, Submodule.mem_orthogonal]
    intro y hy
    have hTe : T (e i) = (σ i : ℂ) • f i := by
      refine (hsum_T.mapL (ContinuousLinearMap.apply ℂ H (e i))).unique ?_
      classical
      convert hasSum_ite_eq i ((σ i : ℂ) • f i) with j
      by_cases hij : j = i
      · subst hij; simp [rankOne_apply, he.1 j]
      · simp [hij, he.2 hij]
    have h0 : ⟪y, (σ i : ℂ) • f i⟫_ℂ = 0 := hTe ▸ doi_orthog_left E₁ E₂ hΦ.symbol
      (fun φ ↦ by
        have h := hy _ (⟨φ, rfl⟩ : E₁.integral φ v ∈ cyclicSubmodule E₁ v)
        rw [← inner_conj_symm, h, map_zero]) _
    rw [inner_smul_right, mul_eq_zero, Complex.ofReal_eq_zero] at h0
    exact h0.resolve_left (hσ_pos i).ne'
  have he_mem (i : ι) : e i ∈ K₂ := by
    dsimp only [K₂]; rw [← Submodule.orthogonal_orthogonal_eq_closure, Submodule.mem_orthogonal]
    intro x hx
    have hTx : T x = 0 := doi_orthog_right E₁ E₂ hΦ.symbol
      fun ψ ↦ hx _ (⟨ψ, rfl⟩ : E₂.integral ψ u ∈ cyclicSubmodule E₂ u)
    have h0 : HasSum (fun j ↦ ⟪f i, ((σ j : ℂ) • rankOne ℂ (f j) (e j)) x⟫_ℂ) 0 := by
      simpa [hTx, -Complex.coe_smul, inner_smul_right] using
        (hsum_T.mapL (ContinuousLinearMap.apply ℂ H x)).mapL (innerSL ℂ (f i))
    have hite : HasSum (fun j ↦ ⟪f i, ((σ j : ℂ) • rankOne ℂ (f j) (e j)) x⟫_ℂ)
        ((σ i : ℂ) * ⟪e i, x⟫_ℂ) := by
      classical
      convert hasSum_ite_eq i ((σ i : ℂ) * ⟪e i, x⟫_ℂ) with j
      by_cases hij : j = i
      · subst hij; simp [-Complex.coe_smul, inner_smul_right, hf.1 j]
      · simp [hij, -Complex.coe_smul, inner_smul_right, hf.2 (Ne.symm hij)]
    have heq := hite.unique h0
    rw [mul_eq_zero, Complex.ofReal_eq_zero] at heq
    rw [← inner_conj_symm, heq.resolve_left (hσ_pos i).ne', map_zero]
  choose φ₁ hφ₁_lim f' hf'_lim using fun i ↦ exists_conj_limit E₁ v (hf_mem i)
  choose φ₂ hφ₂_lim e' he'_lim using fun i ↦ exists_conj_limit E₂ u (he_mem i)
  have hf'_norm (i : ι) : ‖f' i‖ = 1 := by
    rw [tendsto_nhds_unique ((hf'_lim i).norm.congr fun n ↦ pvm_norm_integral_star _ _ _)
      (hφ₁_lim i).norm, hf.1 i]
  have he'_norm (i : ι) : ‖e' i‖ = 1 := by
    rw [tendsto_nhds_unique ((he'_lim i).norm.congr fun n ↦ pvm_norm_integral_star _ _ _)
      (hφ₂_lim i).norm, he.1 i]
  have hf'_inner (i : ι) (φ : TauCeti.BoundedBorelFunction X) :
      ⟪E₁.integral (star φ) v, f' i⟫_ℂ = star ⟪E₁.integral φ v, f i⟫_ℂ :=
    tendsto_nhds_unique (tendsto_const_nhds.inner (hf'_lim i))
      (((tendsto_const_nhds.inner (hφ₁_lim i)).star).congr fun n ↦
        (pvm_inner_integral_star E₁ v φ (φ₁ i n)).symm)
  have he'_inner (i : ι) (ψ : TauCeti.BoundedBorelFunction Y) :
      ⟪e' i, E₂.integral (star ψ) u⟫_ℂ = star ⟪e i, E₂.integral ψ u⟫_ℂ :=
    tendsto_nhds_unique ((he'_lim i).inner tendsto_const_nhds)
      ((((hφ₂_lim i).inner tendsto_const_nhds).star).congr fun n ↦
        (pvm_inner_integral_star E₂ u (φ₂ i n) ψ).symm)
  have hf'_mem (i : ι) : f' i ∈ K₁ := by
    rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe]
    exact isClosed_closure.mem_of_tendsto (hf'_lim i)
      (Eventually.of_forall fun n ↦ subset_closure ⟨_, rfl⟩)
  have he'_mem (i : ι) : e' i ∈ K₂ := by
    rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe]
    exact isClosed_closure.mem_of_tendsto (he'_lim i)
      (Eventually.of_forall fun n ↦ subset_closure ⟨_, rfl⟩)
  let g_op : ι → (H →L[ℂ] H) := fun i ↦ (σ i : ℂ) • rankOne ℂ (f' i) (e' i)
  have hg_sum : Summable g_op := Summable.of_norm_bounded hσ_sum fun i ↦ by
    have hr1 : ‖rankOne ℂ (f' i) (e' i)‖ ≤ 1 := by
      have h := ENNReal.toReal_mono (ENNReal.mul_ne_top eNorm_ne_top eNorm_ne_top)
        ((ContinuousLinearMap.enorm_le_nuclearENorm (rankOne ℂ (f' i) (e' i))).trans_eq
          (ContinuousLinearMap.nuclearENorm_rankOne (f' i) (e' i)))
      simpa only [ENNReal.toReal_mul, toReal_eNorm, hf'_norm i, he'_norm i, mul_one] using h
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (hσ_pos i).le]
    exact mul_le_of_le_one_right (hσ_pos i).le hr1
  let S : H →L[ℂ] H := ∑' i, g_op i
  have hS_eq : T' = S := by
    ext x; refine ext_inner_left ℂ fun y ↦ ?_
    have hK₁_K₂ : ∀ y₁ ∈ K₁, ∀ x₁ ∈ K₂, ⟪y₁, T' x₁⟫_ℂ = ⟪y₁, S x₁⟫_ℂ := by
      have hrange (φ : TauCeti.BoundedBorelFunction X) (ψ : TauCeti.BoundedBorelFunction Y) :
          ⟪E₁.integral (star φ) v, T' (E₂.integral (star ψ) u)⟫_ℂ =
            ⟪E₁.integral (star φ) v, S (E₂.integral (star ψ) u)⟫_ℂ := by
        have hS_val := (hg_sum.hasSum.mapL (ContinuousLinearMap.apply ℂ H
          (E₂.integral (star ψ) u))).mapL (innerSL ℂ (E₁.integral (star φ) v))
        have hT_val := ((hsum_T.mapL (ContinuousLinearMap.apply ℂ H
          (E₂.integral ψ u))).mapL (innerSL ℂ (E₁.integral φ v))).star
        rw [doi_inner_star_symbol E₁ E₂ hΦ.symbol v u φ ψ]
        refine hT_val.unique (hS_val.congr_fun fun i ↦ ?_)
        simp only [g_op, innerSL_apply_apply, ContinuousLinearMap.apply_apply, smul_apply,
          rankOne_apply, inner_smul_right, hf'_inner i φ, he'_inner i ψ, star_mul',
          RCLike.star_def, RCLike.conj_ofReal]; rfl
      intro y₁ hy₁ x₁ hx₁
      have hz_closed : ∀ z ∈ cyclicSubmodule E₂ u, ⟪y₁, T' z⟫_ℂ = ⟪y₁, S z⟫_ℂ := by
        rintro z ⟨ψ, rfl⟩
        have hsub : (cyclicSubmodule E₁ v : Set H) ⊆
            {w : H | star ((innerSL ℂ (T' (E₂.integral ψ u))) w) =
              star ((innerSL ℂ (S (E₂.integral ψ u))) w)} := by
          rintro w ⟨φ, rfl⟩
          change star ⟪T' (E₂.integral ψ u), E₁.integral φ v⟫_ℂ =
            star ⟪S (E₂.integral ψ u), E₁.integral φ v⟫_ℂ
          rw [RCLike.star_def, inner_conj_symm (E₁.integral φ v),
            inner_conj_symm (E₁.integral φ v)]
          simpa [star_star] using hrange (star φ) (star ψ)
        rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe] at hy₁
        have hm := closure_minimal hsub (isClosed_eq
          (continuous_star.comp (innerSL ℂ _).continuous)
          (continuous_star.comp (innerSL ℂ _).continuous)) hy₁
        change star ⟪T' (E₂.integral ψ u), y₁⟫_ℂ = star ⟪S (E₂.integral ψ u), y₁⟫_ℂ at hm
        rwa [RCLike.star_def, inner_conj_symm y₁, inner_conj_symm y₁] at hm
      rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe] at hx₁
      exact closure_minimal (fun z hz ↦ hz_closed z hz)
        (isClosed_eq ((innerSL ℂ y₁).continuous.comp T'.continuous)
          ((innerSL ℂ y₁).continuous.comp S.continuous)) hx₁
    obtain ⟨y₁, hy₁, y₂, hy₂, rfl⟩ := K₁.exists_add_mem_mem_orthogonal y
    obtain ⟨x₁, hx₁, x₂, hx₂, rfl⟩ := K₂.exists_add_mem_mem_orthogonal x
    have hy₂_T' (z : H) : ⟪y₂, T' z⟫_ℂ = 0 := doi_orthog_left E₁ E₂ (star hΦ.symbol)
      (fun φ ↦ by
        have h := hy₂ _ (Submodule.le_topologicalClosure _
          (⟨φ, rfl⟩ : E₁.integral φ v ∈ cyclicSubmodule E₁ v))
        rw [← inner_conj_symm, h, map_zero]) z
    have hy₂_S (z : H) : ⟪y₂, S z⟫_ℂ = 0 := ((hg_sum.hasSum.mapL (ContinuousLinearMap.apply ℂ H
      z)).mapL (innerSL ℂ y₂)).unique (by
        convert hasSum_zero with i
        have h0 : ⟪y₂, f' i⟫_ℂ = 0 := by rw [← inner_conj_symm, hy₂ _ (hf'_mem i), map_zero]
        simp [g_op, rankOne_apply, h0])
    have hx₂_T' : T' x₂ = 0 := doi_orthog_right E₁ E₂ (star hΦ.symbol)
      (fun ψ ↦ hx₂ _ (Submodule.le_topologicalClosure _
        (⟨ψ, rfl⟩ : E₂.integral ψ u ∈ cyclicSubmodule E₂ u)))
    have hx₂_S : S x₂ = 0 := (hg_sum.hasSum.mapL (ContinuousLinearMap.apply ℂ H x₂)).unique
      (by convert hasSum_zero with i; simp [g_op, rankOne_apply, hx₂ _ (he'_mem i)])
    rw [map_add, map_add, hx₂_T', hx₂_S, add_zero, add_zero, inner_add_left, inner_add_left,
      hy₂_T', hy₂_S, add_zero, add_zero, hK₁_K₂ y₁ hy₁ x₁ hx₁]
  change T'.nuclearENorm ≤ _; rw [hS_eq]
  calc S.nuclearENorm ≤ ∑' i, (g_op i).nuclearENorm :=
          ContinuousLinearMap.nuclearENorm_le_tsum_of_hasSum hg_sum.hasSum
    _ = ∑' i, ENNReal.ofReal (σ i) := tsum_congr fun i ↦ by
          rw [ContinuousLinearMap.nuclearENorm_smul, ContinuousLinearMap.nuclearENorm_rankOne]
          simp_rw [← ofReal_norm, hf'_norm i, he'_norm i]
          rw [ENNReal.ofReal_one, mul_one, mul_one, Complex.norm_real,
            Real.norm_of_nonneg (hσ_pos i).le]
    _ = ENNReal.ofReal (∑' i, σ i) := (ENNReal.ofReal_tsum_of_nonneg (fun i ↦ (hσ_pos i).le)
          hσ_sum).symm
    _ = T.nuclearENorm := by rw [htsum_σ, ENNReal.ofReal_toReal hT_fin]
    _ ≤ ENNReal.ofReal (schurMultiplierNorm E₁ E₂ Φ) := hT_le
/-- **Transpose symmetry of `IsSchurMultiplier` (forward direction).** -/
theorem IsSchurMultiplier.swap {E₁ : TauCeti.ProjValMeasure X H} {E₂ : TauCeti.ProjValMeasure Y H}
    {Φ : X → Y → ℂ} (hΦ : IsSchurMultiplier E₁ E₂ Φ) :
    IsSchurMultiplier E₂ E₁ (fun y x ↦ Φ x y) := by
  simpa only [star_star] using hΦ.conj.1.conjSwap.1
/-- **Transpose symmetry equivalence for `IsSchurMultiplier`.** -/
theorem isSchurMultiplier_swap_iff (E₁ : TauCeti.ProjValMeasure X H)
    (E₂ : TauCeti.ProjValMeasure Y H) (Φ : X → Y → ℂ) :
    IsSchurMultiplier E₁ E₂ Φ ↔ IsSchurMultiplier E₂ E₁ (fun y x ↦ Φ x y) :=
  ⟨IsSchurMultiplier.swap, IsSchurMultiplier.swap⟩
/-- **Transpose invariance of `schurMultiplierNorm`.** -/
theorem schurMultiplierNorm_swap (E₁ : TauCeti.ProjValMeasure X H)
    (E₂ : TauCeti.ProjValMeasure Y H) (Φ : X → Y → ℂ) :
    schurMultiplierNorm E₁ E₂ Φ = schurMultiplierNorm E₂ E₁ (fun y x ↦ Φ x y) := by
  by_cases hΦ : IsSchurMultiplier E₁ E₂ Φ
  · refine le_antisymm ?_ ?_
    · simpa only [star_star] using hΦ.swap.conj.1.conjSwap.2.trans hΦ.swap.conj.2
    · simpa only [star_star] using hΦ.conj.1.conjSwap.2.trans hΦ.conj.2
  · have hΦ' : ¬ IsSchurMultiplier E₂ E₁ (fun y x ↦ Φ x y) :=
      fun h ↦ hΦ ((isSchurMultiplier_swap_iff E₁ E₂ Φ).2 h)
    rw [schurMultiplierNorm_def, schurMultiplierNorm_def]; split_ifs; rfl
/-- **Bounded operator double operator integral transformer `B(H) →L[ℂ] B(H)`.** -/
def doubleOpIntegralOp (E₁ : TauCeti.ProjValMeasure X H) (E₂ : TauCeti.ProjValMeasure Y H)
    {Φ : X → Y → ℂ} (hΦ : IsSchurMultiplier E₁ E₂ Φ) : (H →L[ℂ] H) →L[ℂ] (H →L[ℂ] H) :=
  LinearMap.mkContinuous
    { toFun := fun Q ↦ traceClassDualEquiv.symm ((traceClassDualEquiv Q).comp hΦ.swap.s1Op)
      map_add' := fun Q₁ Q₂ ↦ by simp [ContinuousLinearMap.add_comp]
      map_smul' := fun c Q ↦ by simp [ContinuousLinearMap.smul_comp] } ‖hΦ.swap.s1Op‖ fun Q ↦ by
    rw [LinearMap.coe_mk, AddHom.coe_mk, LinearIsometryEquiv.norm_map]
    exact ((traceClassDualEquiv Q).opNorm_comp_le hΦ.swap.s1Op).trans <| by
      rw [LinearIsometryEquiv.norm_map, mul_comm]
/-- **Trace duality characterization of `doubleOpIntegralOp`.** -/
theorem operatorTrace_doubleOpIntegralOp_comp (E₁ : TauCeti.ProjValMeasure X H)
    (E₂ : TauCeti.ProjValMeasure Y H) {Φ : X → Y → ℂ} (hΦ : IsSchurMultiplier E₁ E₂ Φ)
    (Q : H →L[ℂ] H) (R : TraceClassSpace H) :
    ((doubleOpIntegralOp E₁ E₂ hΦ Q) ∘L R.toContinuousLinearMap).operatorTrace =
      (Q ∘L (hΦ.swap.s1Op R).toContinuousLinearMap).operatorTrace := by
  rw [← traceClassDualEquiv_apply]
  change traceClassDualEquiv
    (traceClassDualEquiv.symm ((traceClassDualEquiv Q).comp hΦ.swap.s1Op)) R = _
  rw [traceClassDualEquiv.apply_symm_apply, ContinuousLinearMap.comp_apply,
    traceClassDualEquiv_apply]
@[simp] theorem doubleOpIntegralOp_op_eq (E₁ : TauCeti.ProjValMeasure X H)
    (E₂ : TauCeti.ProjValMeasure Y H) {Φ : X → Y → ℂ} (hΦ : IsSchurMultiplier E₁ E₂ Φ)
    (Q : HilbertSchmidtSpace H) :
    doubleOpIntegralOp E₁ E₂ hΦ Q.op = (doubleOpIntegralHS E₁ E₂ hΦ.symbol Q).op := by
  refine traceClassDualEquiv.injective <| ext_of_traceClassRankOne fun v u ↦ ?_
  have hsym : hΦ.swap.symbol = swapSymbol hΦ.symbol := by ext ⟨y, x⟩; simp
  rw [traceClassDualEquiv_apply, operatorTrace_doubleOpIntegralOp_comp,
    hΦ.swap.toContinuousLinearMap_s1Op, hsym,
    ← operatorTrace_doubleOpIntegralHS_comp E₁ E₂ hΦ.symbol Q
      (traceClassToHS (traceClassRankOne v u)),
    traceClassDualEquiv_apply, op_traceClassToHS]
@[simp] theorem norm_doubleOpIntegralOp (E₁ : TauCeti.ProjValMeasure X H)
    (E₂ : TauCeti.ProjValMeasure Y H) {Φ : X → Y → ℂ} (hΦ : IsSchurMultiplier E₁ E₂ Φ) :
    ‖doubleOpIntegralOp E₁ E₂ hΦ‖ = schurMultiplierNorm E₁ E₂ Φ := by
  rw [schurMultiplierNorm_swap E₁ E₂ Φ, schurMultiplierNorm_eq_opNorm hΦ.swap]
  refine le_antisymm (LinearMap.mkContinuous_norm_le _ (norm_nonneg _) _)
    (hΦ.swap.s1Op.opNorm_le_bound (norm_nonneg _) fun R ↦ ?_)
  obtain ⟨g, hg_norm, hg_eval⟩ := exists_dual_vector'' (𝕜 := ℂ) (hΦ.swap.s1Op R)
  let Q := traceClassDualEquiv.symm g
  have hQ_norm : ‖Q‖ ≤ 1 := by rwa [LinearIsometryEquiv.norm_map]
  calc ‖hΦ.swap.s1Op R‖ = ‖(‖hΦ.swap.s1Op R‖ : ℂ)‖ := by
          symm; rw [Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
    _ = ‖g (hΦ.swap.s1Op R)‖ := congrArg norm hg_eval.symm
    _ = ‖traceClassDualEquiv (doubleOpIntegralOp E₁ E₂ hΦ Q) R‖ := by
          rw [traceClassDualEquiv_apply, operatorTrace_doubleOpIntegralOp_comp,
            ← traceClassDualEquiv_apply, traceClassDualEquiv.apply_symm_apply]
    _ ≤ ‖traceClassDualEquiv (doubleOpIntegralOp E₁ E₂ hΦ Q)‖ * ‖R‖ :=
          (traceClassDualEquiv _).le_opNorm R
    _ = ‖doubleOpIntegralOp E₁ E₂ hΦ Q‖ * ‖R‖ := by rw [LinearIsometryEquiv.norm_map]
    _ ≤ ‖doubleOpIntegralOp E₁ E₂ hΦ‖ * ‖R‖ := by
          gcongr; exact ((doubleOpIntegralOp E₁ E₂ hΦ).le_opNorm Q).trans
            (mul_le_of_le_one_right (norm_nonneg _) hQ_norm)
end TraceClassSchur

/-! ## Birman–Solomyak Haagerup-series sufficiency -/
section HaagerupSufficiency
variable {X Y H : Type*} [MeasurableSpace X] [MeasurableSpace Y] [StandardBorelSpace X]
  [StandardBorelSpace Y] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
private lemma sum_mul_le_of_sum_sq_le {s : Finset ℕ} {a b : ℕ → ℝ} {C₁ C₂ : ℝ}
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (ha : ∑ n ∈ s, a n ^ 2 ≤ C₁ ^ 2) (hb : ∑ n ∈ s, b n ^ 2 ≤ C₂ ^ 2) :
    ∑ n ∈ s, a n * b n ≤ C₁ * C₂ := by
  by_cases h₁ : C₁ = 0
  · subst h₁
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun n _ ↦ sq_nonneg (a n)).mp
      (le_antisymm (by simpa using ha) (Finset.sum_nonneg fun n _ ↦ sq_nonneg (a n)))
    rw [Finset.sum_eq_zero fun n hn ↦ by rw [sq_eq_zero_iff.mp (h0 n hn), zero_mul], zero_mul]
  by_cases h₂ : C₂ = 0
  · subst h₂
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun n _ ↦ sq_nonneg (b n)).mp
      (le_antisymm (by simpa using hb) (Finset.sum_nonneg fun n _ ↦ sq_nonneg (b n)))
    rw [Finset.sum_eq_zero fun n hn ↦ by rw [sq_eq_zero_iff.mp (h0 n hn), mul_zero], mul_zero]
  have hsum := Finset.sum_le_sum (s := s) fun n _ ↦
    show 2 * C₁ * C₂ * (a n * b n) ≤ C₂ ^ 2 * a n ^ 2 + C₁ ^ 2 * b n ^ 2 by
      nlinarith [sq_nonneg (C₂ * a n - C₁ * b n)]
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
  nlinarith [mul_pos (lt_of_le_of_ne hC₁ (Ne.symm h₁)) (lt_of_le_of_ne hC₂ (Ne.symm h₂))]
private lemma sum_hsNorm_sq_integral_comp_le {Z : Type*} [MeasurableSpace Z]
    (E : TauCeti.ProjValMeasure Z H) {φ : ℕ → TauCeti.BoundedBorelFunction Z} {M : ℝ}
    (hsum : ∀ z, Summable fun n ↦ ‖φ n z‖ ^ 2) (hsq : ∀ z, (∑' n, ‖φ n z‖ ^ 2) ≤ M ^ 2)
    {A : H →L[ℂ] H} (hA : A.IsHilbertSchmidt) (s : Finset ℕ) :
    ∑ n ∈ s, ((E.integral (φ n) ∘L A).hilbertSchmidtNorm) ^ 2 ≤
      (M * A.hilbertSchmidtNorm) ^ 2 := by
  let b := (exists_hilbertBasis ℂ H).choose_spec.choose
  have hvec (ξ : H) : (∑' n, ENNReal.ofReal (‖E.integral (φ n) ξ‖ ^ 2)) ≤
      ENNReal.ofReal (M ^ 2 * ‖ξ‖ ^ 2) := by
    have hint (n : ℕ) : ENNReal.ofReal (‖E.integral (φ n) ξ‖ ^ 2) =
        ∫⁻ z, ENNReal.ofReal (‖φ n z‖ ^ 2) ∂(E.diag ξ) := by
      rw [E.norm_sq_integral_apply]
      exact ofReal_integral_eq_lintegral_ofReal
        (Integrable.of_bound ((φ n).measurable.norm.pow_const 2).aestronglyMeasurable (‖φ n‖ ^ 2)
          (Eventually.of_forall fun z ↦ by
            simpa [Real.norm_of_nonneg (sq_nonneg _)] using
              pow_le_pow_left₀ (norm_nonneg _) ((φ n).norm_coe_le_norm z) 2))
        (Eventually.of_forall fun _ ↦ sq_nonneg _)
    simp_rw [hint]
    rw [← lintegral_tsum fun n ↦ ((φ n).measurable.norm.pow_const 2).ennreal_ofReal.aemeasurable]
    calc ∫⁻ z, (∑' n, ENNReal.ofReal (‖φ n z‖ ^ 2)) ∂(E.diag ξ)
        ≤ ∫⁻ _, ENNReal.ofReal (M ^ 2) ∂(E.diag ξ) := lintegral_mono fun z ↦ by
          rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) (hsum z)]
          exact ENNReal.ofReal_le_ofReal (hsq z)
      _ = ENNReal.ofReal (M ^ 2 * ‖ξ‖ ^ 2) := by
          rw [lintegral_const, E.diag_univ, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg ξ),
            ← ENNReal.ofReal_mul (sq_nonneg M)]
  have htsum_enn : (∑' n, ENNReal.ofReal (((E.integral (φ n) ∘L A).hilbertSchmidtNorm) ^ 2)) ≤
      ENNReal.ofReal ((M * A.hilbertSchmidtNorm) ^ 2) := by
    have hterm (n : ℕ) : ENNReal.ofReal (((E.integral (φ n) ∘L A).hilbertSchmidtNorm) ^ 2) =
        ∑' i, ENNReal.ofReal (‖E.integral (φ n) (A (b i))‖ ^ 2) := by
      rw [← (hA.comp_left (E.integral (φ n))).tsum_norm_sq_apply b,
        ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _)
          ((hA.comp_left (E.integral (φ n))).summable_norm_sq_apply b)]; rfl
    simp_rw [hterm]; rw [tsum_comm]
    calc (∑' i, ∑' n, ENNReal.ofReal (‖E.integral (φ n) (A (b i))‖ ^ 2))
        ≤ ∑' i, ENNReal.ofReal (M ^ 2 * ‖A (b i)‖ ^ 2) := by gcongr with i; exact hvec (A (b i))
      _ = ENNReal.ofReal ((M * A.hilbertSchmidtNorm) ^ 2) := by
          rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity)
            ((hA.summable_norm_sq_apply b).mul_left _), tsum_mul_left,
            hA.tsum_norm_sq_apply b, mul_pow]
  have hs_sum : Summable fun n ↦ ((E.integral (φ n) ∘L A).hilbertSchmidtNorm) ^ 2 :=
    (ENNReal.summable_toReal (htsum_enn.trans_lt ENNReal.ofReal_lt_top).ne).congr fun n ↦
      ENNReal.toReal_ofReal (sq_nonneg _)
  have ht := ENNReal.toReal_mono ENNReal.ofReal_ne_top htsum_enn
  rw [ENNReal.toReal_ofReal (sq_nonneg _), ENNReal.tsum_toReal_eq fun _ ↦ ENNReal.ofReal_ne_top]
    at ht
  simp_rw [ENNReal.toReal_ofReal (sq_nonneg _)] at ht
  exact (hs_sum.sum_le_tsum s fun _ _ ↦ sq_nonneg _).trans ht
private lemma col_bound_of_sum_sq_le {Z : Type*} (f : ℕ → Z → ℂ) {M : ℝ} (hM : 0 ≤ M)
    (hs : ∀ z, Summable fun n ↦ ‖f n z‖ ^ 2) (hq : ∀ z, (∑' n, ‖f n z‖ ^ 2) ≤ M ^ 2)
    (n : ℕ) (z : Z) : ‖f n z‖ ≤ M := by
  rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq hM]
  exact Real.sqrt_le_sqrt (((hs z).le_tsum n fun _ _ ↦ sq_nonneg _).trans (hq z))
private lemma haagerup_s1_exists_and_bound (E₁ : TauCeti.ProjValMeasure X H)
    (E₂ : TauCeti.ProjValMeasure Y H) {φ : ℕ → X → ℂ} {ψ : ℕ → Y → ℂ} {M₁ M₂ : ℝ}
    (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    (hφ_meas : ∀ n, Measurable (φ n)) (hψ_meas : ∀ n, Measurable (ψ n))
    (hφ_sum : ∀ x, Summable fun n ↦ ‖φ n x‖ ^ 2) (hψ_sum : ∀ y, Summable fun n ↦ ‖ψ n y‖ ^ 2)
    (hφ_sq : ∀ x, (∑' n, ‖φ n x‖ ^ 2) ≤ M₁ ^ 2) (hψ_sq : ∀ y, (∑' n, ‖ψ n y‖ ^ 2) ≤ M₂ ^ 2)
    {Φ : X → Y → ℂ} (hΦ_sum : ∀ x y, HasSum (fun n ↦ φ n x * ψ n y) (Φ x y)) :
    IsSchurMultiplier E₁ E₂ Φ ∧ schurMultiplierNorm E₁ E₂ Φ ≤ M₁ * M₂ := by
  have hm : Measurable (Function.uncurry Φ) :=
    measurable_of_tendsto_metrizable (fun N ↦ Finset.measurable_sum _ fun n _ ↦
      ((hφ_meas n).comp measurable_fst).mul ((hψ_meas n).comp measurable_snd))
      (tendsto_pi_nhds.mpr fun p ↦ (hΦ_sum p.1 p.2).tendsto_sum_nat)
  have hpart_le (N : ℕ) (x : X) (y : Y) : ‖∑ n ∈ Finset.range N, φ n x * ψ n y‖ ≤ M₁ * M₂ :=
    (norm_sum_le _ _).trans <| by
      simp_rw [norm_mul]
      exact sum_mul_le_of_sum_sq_le hM₁ hM₂
        (((hφ_sum x).sum_le_tsum _ fun _ _ ↦ sq_nonneg _).trans (hφ_sq x))
        (((hψ_sum y).sum_le_tsum _ fun _ _ ↦ sq_nonneg _).trans (hψ_sq y))
  have hb : ∃ B : ℝ, ∀ x y, ‖Φ x y‖ ≤ B := ⟨M₁ * M₂, fun x y ↦ le_of_tendsto
    ((hΦ_sum x y).tendsto_sum_nat.norm) (Eventually.of_forall fun N ↦ hpart_le N x y)⟩
  let φb (n : ℕ) := TauCeti.BoundedBorelFunction.ofFunction (φ n) (hφ_meas n)
    ⟨M₁, hM₁, col_bound_of_sum_sq_le φ hM₁ hφ_sum hφ_sq n⟩
  let ψb (n : ℕ) := TauCeti.BoundedBorelFunction.ofFunction (ψ n) (hψ_meas n)
    ⟨M₂, hM₂, col_bound_of_sum_sq_le ψ hM₂ hψ_sum hψ_sq n⟩
  have hQ_res (Q : TraceClassSpace H) :
      (doubleOpIntegralHS E₁ E₂ (uncurryBoundedBorel Φ hm hb) (traceClassToHS Q)).op ∈
        ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge H H).finiteSubmodule ∧
      (doubleOpIntegralHS E₁ E₂ (uncurryBoundedBorel Φ hm hb)
        (traceClassToHS Q)).op.nuclearENorm ≤ ENNReal.ofReal (M₁ * M₂ * ‖Q‖) := by
    obtain ⟨S₁, S₂, hS₁, hS₂, hQ_fac, _, _, hmul⟩ :=
      ContinuousLinearMap.exists_isHilbertSchmidt_adjoint_comp_of_mem_traceClass
        Q.mem_finiteSubmodule
    let U (n : ℕ) := E₁.integral (φb n) ∘L ContinuousLinearMap.adjoint S₂
    let V (n : ℕ) := S₁ ∘L E₂.integral (ψb n)
    have hV_hs (n : ℕ) : (V n).IsHilbertSchmidt := hS₁.comp_right _
    have hU_hs (n : ℕ) : (U n).IsHilbertSchmidt := hS₂.adjoint.comp_left _
    have hsum_V (s : Finset ℕ) : ∑ n ∈ s, (V n).hilbertSchmidtNorm ^ 2 ≤
        (M₂ * S₁.hilbertSchmidtNorm) ^ 2 := by
      have hVn (n : ℕ) : (V n).hilbertSchmidtNorm =
          (E₂.integral (star (ψb n)) ∘L ContinuousLinearMap.adjoint S₁).hilbertSchmidtNorm := by
        rw [← ContinuousLinearMap.hilbertSchmidtNorm_adjoint, ContinuousLinearMap.adjoint_comp,
          ← ContinuousLinearMap.star_eq_adjoint, ← map_star]
      simp_rw [hVn]
      exact (sum_hsNorm_sq_integral_comp_le E₂ (fun y ↦ by simpa [ψb] using hψ_sum y)
        (fun y ↦ by simpa [ψb] using hψ_sq y) hS₁.adjoint s).trans
        (by rw [ContinuousLinearMap.hilbertSchmidtNorm_adjoint])
    have hsum_U (s : Finset ℕ) : ∑ n ∈ s, (U n).hilbertSchmidtNorm ^ 2 ≤
        (M₁ * S₂.hilbertSchmidtNorm) ^ 2 :=
      (sum_hsNorm_sq_integral_comp_le E₁ (fun x ↦ by simpa [φb] using hφ_sum x)
        (fun x ↦ by simpa [φb] using hφ_sq x) hS₂.adjoint s).trans
        (by rw [ContinuousLinearMap.hilbertSchmidtNorm_adjoint])
    let T (n : ℕ) : TraceClassSpace H := ⟨U n ∘L V n, (hU_hs n).comp_mem_traceClass (hV_hs n)⟩
    have hT_enorm (s : Finset ℕ) :
        (∑ n ∈ s, U n ∘L V n).nuclearENorm ≤ ENNReal.ofReal (M₁ * M₂ * ‖Q‖) := by
      calc (∑ n ∈ s, U n ∘L V n).nuclearENorm
          ≤ ∑ n ∈ s, (U n ∘L V n).nuclearENorm := ContinuousLinearMap.nuclearENorm_sum_le s _
        _ ≤ ∑ n ∈ s, ENNReal.ofReal ((U n).hilbertSchmidtNorm * (V n).hilbertSchmidtNorm) := by
              gcongr with n; exact (hU_hs n).nuclearENorm_comp_le_ofReal (hV_hs n)
        _ = ENNReal.ofReal (∑ n ∈ s, (U n).hilbertSchmidtNorm * (V n).hilbertSchmidtNorm) :=
              (ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ mul_nonneg
                (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _)
                (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _)).symm
        _ ≤ ENNReal.ofReal (M₁ * S₂.hilbertSchmidtNorm * (M₂ * S₁.hilbertSchmidtNorm)) := by
              gcongr; exact sum_mul_le_of_sum_sq_le
                (mul_nonneg hM₁ (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _))
                (mul_nonneg hM₂ (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _))
                (hsum_U s) (hsum_V s)
        _ = ENNReal.ofReal (M₁ * M₂ * ‖Q‖) := by rw [norm_traceClassSpace, ← hmul]; ring_nf
    have hT_cauchy : CauchySeq (fun N ↦ ∑ n ∈ Finset.range N, T n) := by
      have hUV : Summable (fun n ↦ (U n).hilbertSchmidtNorm * (V n).hilbertSchmidtNorm) :=
        (((summable_of_sum_le (fun _ ↦ sq_nonneg _) hsum_U).add
          (summable_of_sum_le (fun _ ↦ sq_nonneg _) hsum_V)).div_const 2).of_nonneg_of_le
          (fun _ ↦ mul_nonneg (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _)
            (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _))
          fun n ↦ by nlinarith [sq_nonneg ((U n).hilbertSchmidtNorm - (V n).hilbertSchmidtNorm)]
      refine cauchySeq_of_summable_dist (hUV.of_nonneg_of_le (fun _ ↦ dist_nonneg) fun n ↦ ?_)
      rw [dist_comm, dist_eq_norm, Finset.sum_range_succ, add_sub_cancel_left,
        norm_traceClassSpace]
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
        ((hU_hs n).nuclearENorm_comp_le_ofReal (hV_hs n))).trans
        (ENNReal.toReal_ofReal (mul_nonneg (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _)
          (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _))).le
    obtain ⟨W, hW_lim⟩ := cauchySeq_tendsto_of_complete hT_cauchy
    have hW_clm : Tendsto (fun N ↦ (∑ n ∈ Finset.range N, T n).toContinuousLinearMap) atTop
        (𝓝 W.toContinuousLinearMap) := by
      simpa only [Function.comp_def,
        TauCeti.OperatorGauge.Carrier.toContinuousLinearMapL_apply] using
        ((TauCeti.OperatorGauge.Carrier.toContinuousLinearMapL _).continuous.tendsto W).comp
          hW_lim
    let ΦN (N : ℕ) := ∑ n ∈ Finset.range N, (φb n).prod (ψb n)
    have hsum_bbf (N : ℕ) (p : X × Y) : ΦN N p = ∑ n ∈ Finset.range N, φb n p.1 * ψb n p.2 := by
      induction N with
      | zero => simp [ΦN]
      | succ N ih => simp [ΦN, Finset.sum_range_succ, ih]
    have h_part_eq (N : ℕ) : (doubleOpIntegralHS E₁ E₂ (ΦN N) (traceClassToHS Q)).op =
        (∑ n ∈ Finset.range N, T n).toContinuousLinearMap := by
      have h1 : (doubleOpIntegralHS E₁ E₂ (ΦN N) (traceClassToHS Q)).op =
          ∑ n ∈ Finset.range N,
            (doubleOpIntegralHS E₁ E₂ ((φb n).prod (ψb n)) (traceClassToHS Q)).op := by
        rw [doubleOpIntegralHS_def, map_sum (schattenProdPVM E₁ E₂).integral, sum_apply]
        simp_rw [← doubleOpIntegralHS_def]
        simpa only [HilbertSchmidtSpace.opCLM_apply] using map_sum HilbertSchmidtSpace.opCLM
          (fun n ↦ doubleOpIntegralHS E₁ E₂ ((φb n).prod (ψb n)) (traceClassToHS Q)) _
      have h2 : (∑ n ∈ Finset.range N, T n).toContinuousLinearMap =
          ∑ n ∈ Finset.range N, (T n).toContinuousLinearMap := by
        simpa only [TauCeti.OperatorGauge.Carrier.toContinuousLinearMapL_apply] using
          map_sum (TauCeti.OperatorGauge.Carrier.toContinuousLinearMapL _) T (Finset.range N)
      rw [h1, h2]; refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [doubleOpIntegralHS_prod_op, op_traceClassToHS, hQ_fac]
      simp [T, U, V, ContinuousLinearMap.comp_assoc]
    have h_dct : Tendsto (fun N ↦ (doubleOpIntegralHS E₁ E₂ (ΦN N) (traceClassToHS Q)).op) atTop
        (𝓝 (doubleOpIntegralHS E₁ E₂ (uncurryBoundedBorel Φ hm hb) (traceClassToHS Q)).op) := by
      have h_hs : Tendsto (fun N ↦ doubleOpIntegralHS E₁ E₂ (ΦN N) (traceClassToHS Q)) atTop
          (𝓝 (doubleOpIntegralHS E₁ E₂ (uncurryBoundedBorel Φ hm hb) (traceClassToHS Q))) :=
        tendsto_doubleOpIntegralHS_of_dominated_convergence E₁ E₂ (M := M₁ * M₂)
          (fun N p ↦ by simpa [hsum_bbf, φb, ψb] using hpart_le N p.1 p.2)
          (fun p ↦ by simpa [hsum_bbf, φb, ψb] using (hΦ_sum p.1 p.2).tendsto_sum_nat)
          (traceClassToHS Q)
      simpa only [Function.comp_def, HilbertSchmidtSpace.opCLM_apply] using
        (HilbertSchmidtSpace.opCLM.continuous.tendsto _).comp h_hs
    refine ⟨(tendsto_nhds_unique (h_dct.congr fun N ↦ h_part_eq N) hW_clm) ▸
      W.mem_finiteSubmodule, ?_⟩
    exact (ContinuousLinearMap.lowerSemicontinuous_nuclearENorm.isClosed_preimage
      _).mem_of_tendsto h_dct <| Eventually.of_forall fun N ↦ by
        rw [Set.mem_preimage, Set.mem_Iic, h_part_eq N,
          ← TauCeti.OperatorGauge.Carrier.toContinuousLinearMapL_apply,
          map_sum (TauCeti.OperatorGauge.Carrier.toContinuousLinearMapL _)]
        simpa only [TauCeti.OperatorGauge.Carrier.toContinuousLinearMapL_apply] using
          hT_enorm (Finset.range N)
  have hΦ : IsSchurMultiplier E₁ E₂ Φ := ⟨hm, hb, fun Q ↦ (hQ_res Q).1⟩
  refine ⟨hΦ, ?_⟩; rw [schurMultiplierNorm_eq_opNorm hΦ]
  refine hΦ.s1Op.opNorm_le_bound (mul_nonneg hM₁ hM₂) fun Q ↦ ?_
  have hsym : hΦ.symbol = uncurryBoundedBorel Φ hm hb := by ext p; simp
  rw [norm_traceClassSpace, hΦ.toContinuousLinearMap_s1Op, hsym]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hQ_res Q).2).trans
    (ENNReal.toReal_ofReal (by positivity)).le
/-- **Birman–Solomyak Haagerup-series sufficiency.** If `Φ x y = ∑' n, φ n x * ψ n y`
pointwise with Borel measurable columns satisfying `∑' n, ‖φ n x‖ ^ 2 ≤ M₁ ^ 2` and
`∑' n, ‖ψ n y‖ ^ 2 ≤ M₂ ^ 2`, then `Φ` is a trace-class Schur multiplier with respect to any pair
of projection-valued measures `E₁`, `E₂`. -/
theorem isSchurMultiplier_of_hasSum_mul (E₁ : TauCeti.ProjValMeasure X H)
    (E₂ : TauCeti.ProjValMeasure Y H) {φ : ℕ → X → ℂ} {ψ : ℕ → Y → ℂ} {M₁ M₂ : ℝ}
    (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    (hφ_meas : ∀ n, Measurable (φ n)) (hψ_meas : ∀ n, Measurable (ψ n))
    (hφ_sum : ∀ x, Summable fun n ↦ ‖φ n x‖ ^ 2) (hψ_sum : ∀ y, Summable fun n ↦ ‖ψ n y‖ ^ 2)
    (hφ_sq : ∀ x, (∑' n, ‖φ n x‖ ^ 2) ≤ M₁ ^ 2) (hψ_sq : ∀ y, (∑' n, ‖ψ n y‖ ^ 2) ≤ M₂ ^ 2)
    {Φ : X → Y → ℂ} (hΦ_sum : ∀ x y, HasSum (fun n ↦ φ n x * ψ n y) (Φ x y)) :
    IsSchurMultiplier E₁ E₂ Φ :=
  (haagerup_s1_exists_and_bound E₁ E₂ hM₁ hM₂ hφ_meas hψ_meas hφ_sum hψ_sum hφ_sq hψ_sq hΦ_sum).1
/-- **Birman–Solomyak Haagerup-series norm bound.** Under the hypotheses of
`isSchurMultiplier_of_hasSum_mul`, `schurMultiplierNorm E₁ E₂ Φ ≤ M₁ * M₂`. -/
theorem schurMultiplierNorm_le_of_hasSum_mul (E₁ : TauCeti.ProjValMeasure X H)
    (E₂ : TauCeti.ProjValMeasure Y H) {φ : ℕ → X → ℂ} {ψ : ℕ → Y → ℂ} {M₁ M₂ : ℝ}
    (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    (hφ_meas : ∀ n, Measurable (φ n)) (hψ_meas : ∀ n, Measurable (ψ n))
    (hφ_sum : ∀ x, Summable fun n ↦ ‖φ n x‖ ^ 2) (hψ_sum : ∀ y, Summable fun n ↦ ‖ψ n y‖ ^ 2)
    (hφ_sq : ∀ x, (∑' n, ‖φ n x‖ ^ 2) ≤ M₁ ^ 2) (hψ_sq : ∀ y, (∑' n, ‖ψ n y‖ ^ 2) ≤ M₂ ^ 2)
    {Φ : X → Y → ℂ} (hΦ_sum : ∀ x y, HasSum (fun n ↦ φ n x * ψ n y) (Φ x y)) :
    schurMultiplierNorm E₁ E₂ Φ ≤ M₁ * M₂ :=
  (haagerup_s1_exists_and_bound E₁ E₂ hM₁ hM₂ hφ_meas hψ_meas hφ_sum hψ_sum hφ_sq hψ_sq hΦ_sum).2
end HaagerupSufficiency

/-! ## Universal Borel Schur multipliers, discrete inclusion, and witnesses -/
section BorelSchur
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
/-- **Universal Borel Schur multiplier predicate:** `Φ : X → Y → ℂ` is jointly Borel measurable
and uniformly bounded as a trace-class Schur multiplier over all pairs of spectral measures
`E₁`, `E₂` on `ℓ²(ℕ, ℂ)`. -/
def IsBorelSchurMultiplier [StandardBorelSpace X] [StandardBorelSpace Y] (Φ : X → Y → ℂ) : Prop :=
  Measurable (Function.uncurry Φ) ∧
    ∃ C ≥ 0, ∀ (E₁ : TauCeti.ProjValMeasure X ℓ²(ℕ, ℂ))
      (E₂ : TauCeti.ProjValMeasure Y ℓ²(ℕ, ℂ)),
      IsSchurMultiplier E₁ E₂ Φ ∧ schurMultiplierNorm E₁ E₂ Φ ≤ C
/-- Definitional expansion of `IsBorelSchurMultiplier`. -/
theorem isBorelSchurMultiplier_def [StandardBorelSpace X] [StandardBorelSpace Y] (Φ : X → Y → ℂ) :
    IsBorelSchurMultiplier Φ ↔
      Measurable (Function.uncurry Φ) ∧
        ∃ C ≥ 0, ∀ (E₁ : TauCeti.ProjValMeasure X ℓ²(ℕ, ℂ))
          (E₂ : TauCeti.ProjValMeasure Y ℓ²(ℕ, ℂ)),
          IsSchurMultiplier E₁ E₂ Φ ∧ schurMultiplierNorm E₁ E₂ Φ ≤ C := Iff.rfl
/-- **Universal Borel Schur multiplier norm** of `Φ : X → Y → ℂ`. -/
def borelSchurNorm [StandardBorelSpace X] [StandardBorelSpace Y] (Φ : X → Y → ℂ) : ℝ :=
  @dite _ (IsBorelSchurMultiplier Φ) (Classical.propDecidable _)
    (fun _ ↦ sInf { C : ℝ | 0 ≤ C ∧
      ∀ (E₁ : TauCeti.ProjValMeasure X ℓ²(ℕ, ℂ)) (E₂ : TauCeti.ProjValMeasure Y ℓ²(ℕ, ℂ)),
        IsSchurMultiplier E₁ E₂ Φ ∧ schurMultiplierNorm E₁ E₂ Φ ≤ C }) (fun _ ↦ 0)
/-- Definitional expansion of `borelSchurNorm`. -/
theorem borelSchurNorm_def [StandardBorelSpace X] [StandardBorelSpace Y] (Φ : X → Y → ℂ) :
    borelSchurNorm Φ =
      @dite _ (IsBorelSchurMultiplier Φ) (Classical.propDecidable _)
        (fun _ ↦ sInf { C : ℝ | 0 ≤ C ∧
          ∀ (E₁ : TauCeti.ProjValMeasure X ℓ²(ℕ, ℂ)) (E₂ : TauCeti.ProjValMeasure Y ℓ²(ℕ, ℂ)),
            IsSchurMultiplier E₁ E₂ Φ ∧ schurMultiplierNorm E₁ E₂ Φ ≤ C }) (fun _ ↦ 0) := by rfl
/-- Nonnegativity of `borelSchurNorm Φ`. -/
theorem borelSchurNorm_nonneg [StandardBorelSpace X] [StandardBorelSpace Y] (Φ : X → Y → ℂ) :
    0 ≤ borelSchurNorm Φ := by
  by_cases hΦ : IsBorelSchurMultiplier Φ
  · rw [borelSchurNorm_def]; split_ifs; exact le_csInf hΦ.2 fun _ ⟨hc, _⟩ ↦ hc
  · rw [borelSchurNorm_def]; split_ifs; rfl
/-- Upper-bound characterization of `borelSchurNorm Φ`. -/
theorem isBorelSchurMultiplier_and_borelSchurNorm_le_iff [StandardBorelSpace X]
    [StandardBorelSpace Y] (Φ : X → Y → ℂ) {C : ℝ} (hC : 0 ≤ C) :
    (IsBorelSchurMultiplier Φ ∧ borelSchurNorm Φ ≤ C) ↔
      (Measurable (Function.uncurry Φ) ∧
        ∀ (E₁ : TauCeti.ProjValMeasure X ℓ²(ℕ, ℂ)) (E₂ : TauCeti.ProjValMeasure Y ℓ²(ℕ, ℂ)),
          IsSchurMultiplier E₁ E₂ Φ ∧ schurMultiplierNorm E₁ E₂ Φ ≤ C) := by
  constructor
  · rintro ⟨hΦ, hle⟩; refine ⟨hΦ.1, fun E₁ E₂ ↦ ?_⟩
    rw [borelSchurNorm_def] at hle; split_ifs at hle; obtain ⟨C₀, hC₀⟩ := hΦ.2
    exact ⟨(hC₀.2 E₁ E₂).1, (le_csInf ⟨C₀, hC₀⟩ fun D hD ↦ (hD.2 E₁ E₂).2).trans hle⟩
  · rintro ⟨hm, h_all⟩
    have hΦ : IsBorelSchurMultiplier Φ := ⟨hm, C, hC, h_all⟩
    refine ⟨hΦ, ?_⟩
    rw [borelSchurNorm_def]; split_ifs; exact csInf_le ⟨0, fun _ ⟨hD, _⟩ ↦ hD⟩ ⟨hC, h_all⟩
/-- **Supremum characterization of `borelSchurNorm`:**
`borelSchurNorm Φ = ⨆ E₁, ⨆ E₂, schurMultiplierNorm E₁ E₂ Φ`. -/
theorem borelSchurNorm_eq_iSup [StandardBorelSpace X] [StandardBorelSpace Y] {Φ : X → Y → ℂ}
    (hΦ : IsBorelSchurMultiplier Φ) :
    borelSchurNorm Φ =
      ⨆ (E₁ : TauCeti.ProjValMeasure X ℓ²(ℕ, ℂ)) (E₂ : TauCeti.ProjValMeasure Y ℓ²(ℕ, ℂ)),
        schurMultiplierNorm E₁ E₂ Φ := by
  obtain ⟨C₀, _, hC₀_all⟩ := hΦ.2
  rcases isEmpty_or_nonempty (TauCeti.ProjValMeasure X ℓ²(ℕ, ℂ)) with hX | ⟨⟨E₁₀⟩⟩
  · rw [(@iSup_of_empty' _ _ _ hX _).trans Real.sSup_empty]
    exact le_antisymm ((isBorelSchurMultiplier_and_borelSchurNorm_le_iff Φ le_rfl).2
      ⟨hΦ.1, fun E₁ _ ↦ False.elim (hX.false E₁)⟩).2 (borelSchurNorm_nonneg Φ)
  have : Nonempty (TauCeti.ProjValMeasure X ℓ²(ℕ, ℂ)) := ⟨E₁₀⟩
  rcases isEmpty_or_nonempty (TauCeti.ProjValMeasure Y ℓ²(ℕ, ℂ)) with hY | ⟨⟨E₂₀⟩⟩
  · have h0 (E₁ : TauCeti.ProjValMeasure X ℓ²(ℕ, ℂ)) :
        (⨆ E₂ : TauCeti.ProjValMeasure Y ℓ²(ℕ, ℂ), schurMultiplierNorm E₁ E₂ Φ) = 0 :=
      (@iSup_of_empty' _ _ _ hY _).trans Real.sSup_empty
    simp_rw [h0, ciSup_const]
    exact le_antisymm ((isBorelSchurMultiplier_and_borelSchurNorm_le_iff Φ le_rfl).2
      ⟨hΦ.1, fun _ E₂ ↦ False.elim (hY.false E₂)⟩).2 (borelSchurNorm_nonneg Φ)
  have : Nonempty (TauCeti.ProjValMeasure Y ℓ²(ℕ, ℂ)) := ⟨E₂₀⟩
  have h_bdd (E₁ : TauCeti.ProjValMeasure X ℓ²(ℕ, ℂ)) : BddAbove (Set.range fun
      E₂ : TauCeti.ProjValMeasure Y ℓ²(ℕ, ℂ) ↦ schurMultiplierNorm E₁ E₂ Φ) :=
    ⟨C₀, by rintro _ ⟨E₂, rfl⟩; exact (hC₀_all E₁ E₂).2⟩
  have h_bdd₁ : BddAbove (Set.range fun E₁ : TauCeti.ProjValMeasure X ℓ²(ℕ, ℂ) ↦
      ⨆ E₂, schurMultiplierNorm E₁ E₂ Φ) :=
    ⟨C₀, by rintro _ ⟨E₁, rfl⟩; exact ciSup_le fun E₂ ↦ (hC₀_all E₁ E₂).2⟩
  refine le_antisymm ?_ (ciSup_le fun E₁ ↦ ciSup_le fun E₂ ↦
    (((isBorelSchurMultiplier_and_borelSchurNorm_le_iff Φ (borelSchurNorm_nonneg Φ)).1
      ⟨hΦ, le_rfl⟩).2 E₁ E₂).2)
  have hs_nonneg : 0 ≤ ⨆ (E₁ : TauCeti.ProjValMeasure X ℓ²(ℕ, ℂ))
      (E₂ : TauCeti.ProjValMeasure Y ℓ²(ℕ, ℂ)), schurMultiplierNorm E₁ E₂ Φ :=
    (schurMultiplierNorm_nonneg E₁₀ E₂₀ Φ).trans
      ((le_ciSup (h_bdd E₁₀) E₂₀).trans (le_ciSup h_bdd₁ E₁₀))
  exact ((isBorelSchurMultiplier_and_borelSchurNorm_le_iff Φ hs_nonneg).2
    ⟨hΦ.1, fun E₁ E₂ ↦ ⟨(hC₀_all E₁ E₂).1,
      (le_ciSup (h_bdd E₁) E₂).trans (le_ciSup h_bdd₁ E₁)⟩⟩).2
/-- Universal Haagerup-series sufficiency for `IsBorelSchurMultiplier` and `borelSchurNorm`. -/
theorem isBorelSchurMultiplier_of_hasSum_mul [StandardBorelSpace X] [StandardBorelSpace Y]
    {φ : ℕ → X → ℂ} {ψ : ℕ → Y → ℂ} {M₁ M₂ : ℝ} (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    (hφ_meas : ∀ n, Measurable (φ n)) (hψ_meas : ∀ n, Measurable (ψ n))
    (hφ_sum : ∀ x, Summable fun n ↦ ‖φ n x‖ ^ 2) (hψ_sum : ∀ y, Summable fun n ↦ ‖ψ n y‖ ^ 2)
    (hφ_sq : ∀ x, (∑' n, ‖φ n x‖ ^ 2) ≤ M₁ ^ 2) (hψ_sq : ∀ y, (∑' n, ‖ψ n y‖ ^ 2) ≤ M₂ ^ 2)
    {Φ : X → Y → ℂ} (hΦ_sum : ∀ x y, HasSum (fun n ↦ φ n x * ψ n y) (Φ x y)) :
    IsBorelSchurMultiplier Φ ∧ borelSchurNorm Φ ≤ M₁ * M₂ := by
  have hm : Measurable (Function.uncurry Φ) :=
    measurable_of_tendsto_metrizable (fun N ↦ Finset.measurable_sum _ fun n _ ↦
      ((hφ_meas n).comp measurable_fst).mul ((hψ_meas n).comp measurable_snd))
      (tendsto_pi_nhds.mpr fun p ↦ (hΦ_sum p.1 p.2).tendsto_sum_nat)
  exact (isBorelSchurMultiplier_and_borelSchurNorm_le_iff Φ (mul_nonneg hM₁ hM₂)).2
    ⟨hm, fun E₁ E₂ ↦ ⟨isSchurMultiplier_of_hasSum_mul E₁ E₂ hM₁ hM₂ hφ_meas hψ_meas hφ_sum
      hψ_sum hφ_sq hψ_sq hΦ_sum, schurMultiplierNorm_le_of_hasSum_mul E₁ E₂ hM₁ hM₂ hφ_meas
        hψ_meas hφ_sum hψ_sum hφ_sq hψ_sq hΦ_sum⟩⟩
private def diagSeqOp {Z : Type*} (pts : ℕ → Z) (A : Set Z) : ℓ²(ℕ, ℂ) →L[ℂ] ℓ²(ℕ, ℂ) :=
  LinearMap.mkContinuous
    { toFun := fun v ↦ ⟨fun n ↦ @ite _ (pts n ∈ A) (Classical.propDecidable _) (v n) 0,
        (lp.memℓp v).mono' fun n ↦ by by_cases h : pts n ∈ A <;> simp [h]⟩
      map_add' := fun v w ↦ lp.ext <| funext fun n ↦ by
        classical
        change (if pts n ∈ A then v n + w n else 0) =
          (if pts n ∈ A then v n else 0) + (if pts n ∈ A then w n else 0)
        by_cases h : pts n ∈ A <;> simp [h]
      map_smul' := fun c v ↦ lp.ext <| funext fun n ↦ by
        classical
        change (if pts n ∈ A then c * v n else 0) = c * (if pts n ∈ A then v n else 0)
        by_cases h : pts n ∈ A <;> simp [h] }
    1 fun v ↦ by
      rw [one_mul]
      let w : ℓ²(ℕ, ℂ) := ⟨fun n ↦ @ite _ (pts n ∈ A) (Classical.propDecidable _) (v n) 0,
        (lp.memℓp v).mono' fun n ↦ by by_cases h : pts n ∈ A <;> simp [h]⟩
      have hp : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
      have hw : ‖w‖ ^ 2 ≤ ‖v‖ ^ 2 := by
        have hw2 := lp.norm_rpow_eq_tsum hp w; have hv2 := lp.norm_rpow_eq_tsum hp v
        simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hw2 hv2
        rw [hw2, hv2]
        refine Summable.tsum_le_tsum (fun n ↦ by by_cases h : pts n ∈ A <;> simp [w, h]) ?_ ?_
        · simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using (lp.memℓp w).summable hp
        · simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using (lp.memℓp v).summable hp
      change ‖w‖ ≤ ‖v‖; rw [← Real.sqrt_sq (norm_nonneg w), ← Real.sqrt_sq (norm_nonneg v)]
      exact Real.sqrt_le_sqrt hw
private lemma diagSeqOp_apply {Z : Type*} (pts : ℕ → Z) (A : Set Z) (v : ℓ²(ℕ, ℂ)) (n : ℕ) :
    diagSeqOp pts A v n = @ite _ (pts n ∈ A) (Classical.propDecidable _) (v n) 0 := rfl
private def diagSeqPVM {Z : Type*} [MeasurableSpace Z] (pts : ℕ → Z) :
    TauCeti.ProjValMeasure Z ℓ²(ℕ, ℂ) where
  proj A _ := diagSeqOp pts A
  diag v := Measure.sum fun n ↦ ‖v n‖ₑ ^ 2 • Measure.dirac (pts n)
  diag_finite v := by
    rw [isFiniteMeasure_iff, Measure.sum_apply _ MeasurableSet.univ]
    have hp : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
    have h2 := lp.norm_rpow_eq_tsum hp v; simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h2
    have hsum_v : Summable fun n ↦ ‖v n‖ ^ 2 := by
      simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using (lp.memℓp v).summable hp
    have hv : ∑' n, ‖v n‖ₑ ^ 2 = ‖v‖ₑ ^ 2 := by
      simp_rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hsum_v, ← h2]
    rw [show (∑' n, (‖v n‖ₑ ^ 2 • Measure.dirac (pts n)) Set.univ) = ∑' n, ‖v n‖ₑ ^ 2 from
      tsum_congr fun n ↦ by simp [Measure.dirac_apply' _ MeasurableSet.univ], hv]
    exact ENNReal.pow_lt_top eNorm_lt_top
  inner_proj A hA v := by
    rw [lp.inner_eq_tsum, Measure.sum_apply _ hA]
    have hp : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
    have h2 := lp.norm_rpow_eq_tsum hp v; simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h2
    have hsum_v : Summable fun n ↦ ‖v n‖ ^ 2 := by
      simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using (lp.memℓp v).summable hp
    have hfin : (∑' n, (‖v n‖ₑ ^ 2 • Measure.dirac (pts n)) A) ≠ ∞ := by
      have hle : (∑' n, (‖v n‖ₑ ^ 2 • Measure.dirac (pts n)) A) ≤
          ∑' n, (‖v n‖ₑ ^ 2 • Measure.dirac (pts n)) Set.univ := by
        gcongr with n; exact Set.subset_univ A
      have h_eq : (∑' n, (‖v n‖ₑ ^ 2 • Measure.dirac (pts n)) Set.univ) =
          ENNReal.ofReal (‖v‖ ^ 2) := by
        simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ,
          Set.indicator_univ, Pi.one_apply, mul_one, ← ofReal_norm,
          ← ENNReal.ofReal_pow (norm_nonneg _)]
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hsum_v, ← h2]
      refine ne_top_of_le_ne_top ?_ hle; rw [h_eq]; exact ENNReal.ofReal_ne_top
    have hre : (((∑' n, (‖v n‖ₑ ^ 2 • Measure.dirac (pts n)) A).toReal : ℝ) : ℂ) =
        ∑' n, (((((‖v n‖ₑ ^ 2 • Measure.dirac (pts n)) A).toReal : ℝ)) : ℂ) := by
      rw [ENNReal.tsum_toReal_eq fun n ↦ by
        rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ hA]
        by_cases h : pts n ∈ A <;> simp [h]]
      exact Complex.ofRealCLM.map_tsum (ENNReal.summable_toReal hfin)
    rw [hre]; refine tsum_congr fun n ↦ ?_
    rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ hA, diagSeqOp_apply]
    by_cases h : pts n ∈ A
    · simp [h, inner_self_eq_norm_sq_to_K, ← Complex.ofReal_pow, ← ofReal_norm,
        ENNReal.toReal_pow]
    · simp [h]
  proj_univ := by ext v n; simp [diagSeqOp_apply]
  proj_inter A₁ A₂ _ _ := by
    ext v n; change diagSeqOp pts A₁ (diagSeqOp pts A₂ v) n = diagSeqOp pts (A₁ ∩ A₂) v n
    rw [diagSeqOp_apply, diagSeqOp_apply, diagSeqOp_apply]
    by_cases h₁ : pts n ∈ A₁ <;> by_cases h₂ : pts n ∈ A₂ <;> simp [h₁, h₂]
private lemma diagSeqOp_inner_single {Z : Type*} (pts : ℕ → Z) (A : Set Z) (k : ℕ)
    (v : ℓ²(ℕ, ℂ)) :
    ⟪lp.single (E := fun _ : ℕ ↦ ℂ) 2 k (1 : ℂ), diagSeqOp pts A v⟫_ℂ =
      @ite _ (pts k ∈ A) (Classical.propDecidable _)
        ⟪lp.single (E := fun _ : ℕ ↦ ℂ) 2 k (1 : ℂ), v⟫_ℂ 0 := by
  rw [lp.inner_single_left, lp.inner_single_left, diagSeqOp_apply]
  by_cases h : pts k ∈ A <;> simp [h]
private lemma diagSeqOp_single {Z : Type*} (pts : ℕ → Z) (A : Set Z) (k : ℕ) :
    diagSeqOp pts A (lp.single (E := fun _ : ℕ ↦ ℂ) 2 k (1 : ℂ)) =
      @ite _ (pts k ∈ A) (Classical.propDecidable _)
        (lp.single (E := fun _ : ℕ ↦ ℂ) 2 k (1 : ℂ)) 0 := by
  ext m; rw [diagSeqOp_apply]; by_cases hA : pts k ∈ A <;> by_cases hm : m = k <;> simp [hA, hm]
private lemma doubleOpIntegralHS_diagSeqPVM_single [StandardBorelSpace X] [StandardBorelSpace Y]
    (pts₁ : ℕ → X) (pts₂ : ℕ → Y) (Ψ : TauCeti.BoundedBorelFunction (X × Y)) (i j : ℕ) :
    (doubleOpIntegralHS (diagSeqPVM pts₁) (diagSeqPVM pts₂) Ψ
      (hsRankOne (lp.single (E := fun _ : ℕ ↦ ℂ) 2 i (1 : ℂ))
        (lp.single (E := fun _ : ℕ ↦ ℂ) 2 j (1 : ℂ)))).op =
      Ψ (pts₁ i, pts₂ j) • rankOne ℂ (lp.single (E := fun _ : ℕ ↦ ℂ) 2 i (1 : ℂ))
        (lp.single (E := fun _ : ℕ ↦ ℂ) 2 j (1 : ℂ)) := by
  let eᵢ : ℓ²(ℕ, ℂ) := lp.single (E := fun _ : ℕ ↦ ℂ) 2 i (1 : ℂ)
  let eⱼ : ℓ²(ℕ, ℂ) := lp.single (E := fun _ : ℕ ↦ ℂ) 2 j (1 : ℂ)
  let R₀ := hsRankOne eᵢ eⱼ
  have heval : Continuous fun f : TauCeti.BoundedBorelFunction (X × Y) ↦ f (pts₁ i, pts₂ j) := by
    refine continuous_iff_continuousAt.mpr fun f ↦ Metric.continuousAt_iff.mpr fun ε hε ↦
      ⟨ε, hε, fun {g} hg ↦ ?_⟩
    rw [dist_eq_norm] at hg ⊢; rw [← sub_apply]
    exact ((g - f).norm_coe_le_norm _).trans_lt hg
  rw [← sub_eq_zero]
  refine eq_zero_of_forall_indicator_prod
    (D := fun Θ ↦ (doubleOpIntegralHS (diagSeqPVM pts₁) (diagSeqPVM pts₂) Θ R₀).op -
      Θ (pts₁ i, pts₂ j) • rankOne ℂ eᵢ eⱼ)
    ((continuous_doubleOpIntegralHS_op (diagSeqPVM pts₁) (diagSeqPVM pts₂) R₀).sub
      (heval.smul continuous_const))
    (by simp) (fun Φ₁ Φ₂ ↦ by simp [doubleOpIntegralHS_add, add_smul]; abel)
    (fun c Φ hΦ ↦ by
      simp only [doubleOpIntegralHS_smul, smul_apply, HilbertSchmidtSpace.op_smul,
        smul_assoc, ← smul_sub, hΦ, smul_zero])
    (fun k hk hdisj ↦ ?_) (fun {A} hA {B} hB ↦ ?_) Ψ
  · have hind (S : Set (X × Y)) (hS : MeasurableSet S) :
        (TauCeti.BoundedBorelFunction.indicator S hS
          (1 : TauCeti.BoundedBorelFunction (X × Y))) (pts₁ i, pts₂ j) =
          S.indicator (1 : X × Y → ℂ) (pts₁ i, pts₂ j) := by
      rw [TauCeti.BoundedBorelFunction.indicator_apply, FunLike.coe_one]
    have h_ind : Tendsto (fun n ↦ ∑ m < n, ((k m).indicator (1 : X × Y → ℂ) (pts₁ i, pts₂ j)))
        atTop (𝓝 ((⋃ m, k m).indicator (1 : X × Y → ℂ) (pts₁ i, pts₂ j))) := by
      by_cases hp : (pts₁ i, pts₂ j) ∈ ⋃ m, k m
      · rw [Set.mem_iUnion] at hp; obtain ⟨m₀, hm₀⟩ := hp
        have hfin : ∀ᶠ n in atTop,
            ∑ m < n, ((k m).indicator (1 : X × Y → ℂ) (pts₁ i, pts₂ j)) = 1 :=
          Filter.eventually_atTop.mpr ⟨m₀ + 1, fun n hn ↦ by
            rw [Finset.sum_eq_single m₀ (fun m _ hm ↦ by
              simp [Set.disjoint_left.mp (hdisj hm.symm) hm₀])
              fun hmem ↦ False.elim (hmem (Finset.mem_Iio.mpr (by omega)))]
            simp [hm₀]⟩
        simpa [Set.mem_iUnion.mpr ⟨m₀, hm₀⟩] using
          (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (1 : ℂ)) atTop (𝓝 1)).congr'
            (hfin.mono fun _ ↦ Eq.symm)
      · have hnot : ∀ m, (pts₁ i, pts₂ j) ∉ k m := fun m hm ↦ hp (Set.mem_iUnion.mpr ⟨m, hm⟩)
        simp [hp, hnot]
    have h_ind' : Tendsto (fun n ↦ ∑ m < n, (TauCeti.BoundedBorelFunction.indicator (k m) (hk m)
        (1 : TauCeti.BoundedBorelFunction (X × Y))) (pts₁ i, pts₂ j)) atTop
        (𝓝 ((TauCeti.BoundedBorelFunction.indicator (⋃ m, k m) (.iUnion hk)
          (1 : TauCeti.BoundedBorelFunction (X × Y))) (pts₁ i, pts₂ j))) := by
      simp_rw [hind]; exact h_ind
    refine ((tendsto_sum_doubleOpIntegralHS_indicator_op (diagSeqPVM pts₁) (diagSeqPVM pts₂) R₀
      hk hdisj).sub (h_ind'.smul tendsto_const_nhds)).congr fun n ↦ ?_
    simp [Finset.sum_smul, Finset.sum_sub_distrib]
  · rw [doubleOpIntegralHS_indicator_prod_op (diagSeqPVM pts₁) (diagSeqPVM pts₂) hA hB,
      op_hsRankOne, TauCeti.BoundedBorelFunction.indicator_apply, FunLike.coe_one, sub_eq_zero]
    ext v : 1
    simp only [ContinuousLinearMap.comp_apply, smul_apply, rankOne_apply, map_smul, diagSeqPVM]
    change ⟪eⱼ, diagSeqOp pts₂ B v⟫_ℂ • diagSeqOp pts₁ A eᵢ =
      (A ×ˢ B).indicator (1 : X × Y → ℂ) (pts₁ i, pts₂ j) • (⟪eⱼ, v⟫_ℂ • eᵢ)
    rw [diagSeqOp_single, diagSeqOp_inner_single]
    by_cases hA' : pts₁ i ∈ A <;> by_cases hB' : pts₂ j ∈ B <;>
      simp [eᵢ, eⱼ, hA', hB', smul_smul]
private lemma norm_submatrix_hadamard_le [StandardBorelSpace X] [StandardBorelSpace Y]
    {Φ : X → Y → ℂ} (hΦ : IsBorelSchurMultiplier Φ) {s t : Finset ℕ}
    (pts₁ : ℕ → X) (pts₂ : ℕ → Y) (B : Matrix s t ℂ) :
    ‖(Matrix.of (fun (i : s) (j : t) ↦ Φ (pts₁ i.val) (pts₂ j.val))) ⊙ B‖ ≤
      borelSchurNorm Φ * ‖B‖ := by
  classical
  let E₁ := diagSeqPVM pts₁; let E₂ := diagSeqPVM pts₂
  have hmult := ((isBorelSchurMultiplier_and_borelSchurNorm_le_iff Φ
    (borelSchurNorm_nonneg Φ)).1 ⟨hΦ, le_rfl⟩).2 E₁ E₂
  let M : ℓ²(ℕ, ℂ) →L[ℂ] ℓ²(ℕ, ℂ) := ContinuousLinearMap.ofFiniteMatrix B
  let C := doubleOpIntegralOp E₁ E₂ hmult.1 M
  have hC_norm : ‖C‖ ≤ borelSchurNorm Φ * ‖B‖ := by
    calc ‖C‖ ≤ ‖doubleOpIntegralOp E₁ E₂ hmult.1‖ * ‖M‖ :=
            (doubleOpIntegralOp E₁ E₂ hmult.1).le_opNorm M
      _ = schurMultiplierNorm E₁ E₂ Φ * ‖B‖ := by
            rw [norm_doubleOpIntegralOp, ContinuousLinearMap.norm_ofFiniteMatrix]
      _ ≤ borelSchurNorm Φ * ‖B‖ := by gcongr; exact hmult.2
  have hC_entry (i : s) (j : t) :
      C.matrixEntry i.val j.val = Φ (pts₁ i.val) (pts₂ j.val) * B i j := by
    let eᵢ := lp.single (E := fun _ : ℕ ↦ ℂ) 2 i.val (1 : ℂ)
    let eⱼ := lp.single (E := fun _ : ℕ ↦ ℂ) 2 j.val (1 : ℂ)
    let R := traceClassRankOne eⱼ eᵢ
    have hdual : (C ∘L R.toContinuousLinearMap).operatorTrace = C.matrixEntry i.val j.val := by
      rw [toContinuousLinearMap_traceClassRankOne, comp_rankOne_left,
        ContinuousLinearMap.operatorTrace_rankOne, ContinuousLinearMap.matrixEntry_def]
    have hdoi : (hmult.1.swap.s1Op R).toContinuousLinearMap =
        Φ (pts₁ i.val) (pts₂ j.val) • rankOne ℂ eⱼ eᵢ := by
      rw [hmult.1.swap.toContinuousLinearMap_s1Op]
      have hsym : hmult.1.swap.symbol = swapSymbol hmult.1.symbol := by ext ⟨y, x⟩; simp
      rw [hsym]
      change (doubleOpIntegralHS E₂ E₁ (swapSymbol hmult.1.symbol) (hsRankOne eⱼ eᵢ)).op = _
      simpa using doubleOpIntegralHS_diagSeqPVM_single pts₂ pts₁ (swapSymbol hmult.1.symbol)
        j.val i.val
    rw [← hdual, operatorTrace_doubleOpIntegralOp_comp E₁ E₂ hmult.1 M R, hdoi,
      ContinuousLinearMap.comp_smul, ContinuousLinearMap.operatorTrace_smul,
      comp_rankOne_left, ContinuousLinearMap.operatorTrace_rankOne,
      ← ContinuousLinearMap.matrixEntry_def]
    simp [M, ContinuousLinearMap.matrixEntry_ofFiniteMatrix_of_mem B i.property j.property]
  have hC_res : C.restrictFinset s t =
      (Matrix.of (fun (i : s) (j : t) ↦ Φ (pts₁ i.val) (pts₂ j.val))) ⊙ B := by
    ext i j; rw [ContinuousLinearMap.restrictFinset_apply, hC_entry i j, Matrix.hadamard_apply,
      Matrix.of_apply]
  rw [← hC_res]; exact (C.l2_opNorm_restrictFinset_le s t).trans hC_norm
private lemma l2_opNorm_submatrix_le {p q p' q' : Type*}
    [Fintype p] [Fintype q] [Fintype p'] [Fintype q'] [DecidableEq q] [DecidableEq q']
    (f₁ : p' ≃ p) (f₂ : q' ≃ q) (M : Matrix p q ℂ) : ‖M.submatrix f₁ f₂‖ ≤ ‖M‖ := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg M) fun x ↦ ?_
  let y : EuclideanSpace ℂ q := WithLp.toLp 2 (fun j ↦ x (f₂.symm j))
  have hy_norm : ‖y‖ = ‖x‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg y) (norm_nonneg x), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq]
    exact (Fintype.sum_equiv f₂ (fun j' ↦ ‖x j'‖ ^ 2) (fun j ↦ ‖y j‖ ^ 2) fun j' ↦ by
      simp [y]).symm
  have hmul :
      ‖WithLp.toLp 2 ((M.submatrix f₁ f₂) *ᵥ x.ofLp)‖ = ‖WithLp.toLp 2 (M *ᵥ y.ofLp)‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq]
    refine Fintype.sum_equiv f₁ _ _ fun i' ↦ ?_
    have hsum : ((M.submatrix f₁ f₂) *ᵥ x.ofLp) i' = (M *ᵥ y.ofLp) (f₁ i') := by
      simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply]
      exact Fintype.sum_equiv f₂ _ _ fun j' ↦ by simp [y]
    simp [hsum]
  change ‖((M.submatrix f₁ f₂).toEuclideanLin) x‖ ≤ _
  rw [Matrix.toLpLin_apply, hmul, ← hy_norm]
  exact (Matrix.l2_opNorm_mulVec M y).trans_eq' rfl
private lemma isDiscreteSchurMultiplier_and_norm_le_of_borel [StandardBorelSpace X]
    [StandardBorelSpace Y] {Φ : X → Y → ℂ} (hΦ : IsBorelSchurMultiplier Φ) :
    SchurMultiplier.IsDiscreteSchurMultiplier Φ ∧
      SchurMultiplier.discreteSchurNorm Φ ≤ borelSchurNorm Φ := by
  classical
  refine (SchurMultiplier.isDiscreteSchurMultiplier_and_discreteSchurNorm_le_iff Φ
    (borelSchurNorm_nonneg Φ)).2 fun s t ↦ ?_
  rw [Matrix.schurMultiplierNorm_le_iff_mul _ (borelSchurNorm_nonneg Φ)]; intro B
  rcases s.eq_empty_or_nonempty with rfl | ⟨x₀, _⟩
  · have hM : ((Matrix.of fun (i : (∅ : Finset X)) (j : t) ↦ Φ i.val j.val) ⊙ B) = 0 := by
      ext ⟨i, hi⟩; exact False.elim (Finset.notMem_empty i hi)
    rw [hM, norm_zero]; exact mul_nonneg (borelSchurNorm_nonneg Φ) (norm_nonneg B)
  rcases t.eq_empty_or_nonempty with rfl | ⟨y₀, _⟩
  · have hM : ((Matrix.of fun (i : s) (j : (∅ : Finset Y)) ↦ Φ i.val j.val) ⊙ B) = 0 := by
      ext i ⟨j, hj⟩; exact False.elim (Finset.notMem_empty j hj)
    rw [hM, norm_zero]; exact mul_nonneg (borelSchurNorm_nonneg Φ) (norm_nonneg B)
  let e₁ := s.equivFin; let e₂ := t.equivFin
  let pts₁ : ℕ → X := fun n ↦ if h : n < s.card then (e₁.symm ⟨n, h⟩).val else x₀
  let pts₂ : ℕ → Y := fun n ↦ if h : n < t.card then (e₂.symm ⟨n, h⟩).val else y₀
  let s' : Finset ℕ := Finset.range s.card; let t' : Finset ℕ := Finset.range t.card
  let e₁' : s ≃ s' := Equiv.ofBijective (fun i ↦ ⟨(e₁ i).val, Finset.mem_range.mpr (e₁ i).isLt⟩)
    ⟨fun i₁ i₂ h ↦ e₁.injective (Fin.ext (congrArg Subtype.val h)),
     fun ⟨n, hn⟩ ↦ ⟨e₁.symm ⟨n, Finset.mem_range.mp hn⟩, by simp⟩⟩
  let e₂' : t ≃ t' := Equiv.ofBijective (fun j ↦ ⟨(e₂ j).val, Finset.mem_range.mpr (e₂ j).isLt⟩)
    ⟨fun j₁ j₂ h ↦ e₂.injective (Fin.ext (congrArg Subtype.val h)),
     fun ⟨n, hn⟩ ↦ ⟨e₂.symm ⟨n, Finset.mem_range.mp hn⟩, by simp⟩⟩
  let B' : Matrix s' t' ℂ := B.submatrix e₁'.symm e₂'.symm
  have hpts₁ (i : s) : pts₁ (e₁' i).val = i.val := by
    change (if h : (e₁ i).val < s.card then (e₁.symm ⟨(e₁ i).val, h⟩).val else x₀) = i.val
    simp [(e₁ i).isLt]
  have hpts₂ (j : t) : pts₂ (e₂' j).val = j.val := by
    change (if h : (e₂ j).val < t.card then (e₂.symm ⟨(e₂ j).val, h⟩).val else y₀) = j.val
    simp [(e₂ j).isLt]
  have hB'_norm : ‖B'‖ ≤ ‖B‖ := l2_opNorm_submatrix_le e₁'.symm e₂'.symm B
  have h_had_eq : (Matrix.of (fun (i : s) (j : t) ↦ Φ i.val j.val)) ⊙ B =
      ((Matrix.of (fun (i' : s') (j' : t') ↦ Φ (pts₁ i'.val) (pts₂ j'.val))) ⊙ B').submatrix
        e₁' e₂' := by ext i j; simp [B', hpts₁ i, hpts₂ j]
  rw [h_had_eq]
  exact (l2_opNorm_submatrix_le e₁' e₂' _).trans ((norm_submatrix_hadamard_le hΦ pts₁ pts₂ B').trans
    (mul_le_mul_of_nonneg_left hB'_norm (borelSchurNorm_nonneg Φ)))
/-- **Contractive inclusion of universal Borel Schur multipliers into discrete Schur**
**multipliers:** every `Φ : X → Y → ℂ` satisfying `IsBorelSchurMultiplier Φ` is a discrete Schur
multiplier. -/
theorem IsBorelSchurMultiplier.isDiscreteSchurMultiplier [StandardBorelSpace X]
    [StandardBorelSpace Y] {Φ : X → Y → ℂ} (hΦ : IsBorelSchurMultiplier Φ) :
    SchurMultiplier.IsDiscreteSchurMultiplier Φ :=
  (isDiscreteSchurMultiplier_and_norm_le_of_borel hΦ).1
/-- **Contractive norm bound `discreteSchurNorm Φ ≤ borelSchurNorm Φ`.** -/
theorem discreteSchurNorm_le_borelSchurNorm [StandardBorelSpace X] [StandardBorelSpace Y]
    {Φ : X → Y → ℂ} (hΦ : IsBorelSchurMultiplier Φ) :
    SchurMultiplier.discreteSchurNorm Φ ≤ borelSchurNorm Φ :=
  (isDiscreteSchurMultiplier_and_norm_le_of_borel hΦ).2
/-- Constant-one kernel on `X × Y` is a universal Borel Schur multiplier with norm `≤ 1`. -/
theorem isBorelSchurMultiplier_const_one [StandardBorelSpace X] [StandardBorelSpace Y] :
    IsBorelSchurMultiplier (fun (_ : X) (_ : Y) ↦ (1 : ℂ)) ∧
      borelSchurNorm (fun (_ : X) (_ : Y) ↦ (1 : ℂ)) ≤ 1 := by
  let φ : ℕ → X → ℂ := fun n _ ↦ if n = 0 then 1 else 0
  let ψ : ℕ → Y → ℂ := fun n _ ↦ if n = 0 then 1 else 0
  have h := isBorelSchurMultiplier_of_hasSum_mul (X := X) (Y := Y) zero_le_one zero_le_one
    (fun _ ↦ measurable_const) (fun _ ↦ measurable_const)
    (fun (x : X) ↦ summable_of_ne_finset_zero (f := fun n ↦ ‖φ n x‖ ^ 2) (s := {0}) fun n hn ↦ by
      simp [φ, Finset.mem_singleton.not.mp hn])
    (fun (y : Y) ↦ summable_of_ne_finset_zero (f := fun n ↦ ‖ψ n y‖ ^ 2) (s := {0}) fun n hn ↦ by
      simp [ψ, Finset.mem_singleton.not.mp hn])
    (fun (x : X) ↦ le_of_eq_of_le (tsum_eq_single 0 fun n hn ↦ by
      change ‖if n = 0 then (1 : ℂ) else 0‖ ^ 2 = 0; simp [hn]) (by
      change ‖if (0 : ℕ) = 0 then (1 : ℂ) else 0‖ ^ 2 ≤ 1 ^ 2; norm_num))
    (fun (y : Y) ↦ le_of_eq_of_le (tsum_eq_single 0 fun n hn ↦ by
      change ‖if n = 0 then (1 : ℂ) else 0‖ ^ 2 = 0; simp [hn]) (by
      change ‖if (0 : ℕ) = 0 then (1 : ℂ) else 0‖ ^ 2 ≤ 1 ^ 2; norm_num))
    (Φ := fun (_ : X) (_ : Y) ↦ (1 : ℂ)) fun (x : X) (y : Y) ↦ by
      have h0 : (fun n : ℕ ↦ φ n x * ψ n y) = fun n ↦ if n = 0 then (1 : ℂ) else 0 := by
        ext n; by_cases hn : n = 0 <;> simp [φ, ψ, hn]
      exact h0 ▸ hasSum_ite_eq 0 1
  exact ⟨h.1, h.2.trans (by norm_num)⟩
/-- Positive witness on `ℝ × ℝ`: the constant-one kernel has `borelSchurNorm = 1`. -/
theorem borelSchurNorm_const_one_real :
    IsBorelSchurMultiplier (fun (_ : ℝ) (_ : ℝ) ↦ (1 : ℂ)) ∧
      borelSchurNorm (fun (_ : ℝ) (_ : ℝ) ↦ (1 : ℂ)) = 1 := by
  have hle := isBorelSchurMultiplier_const_one (X := ℝ) (Y := ℝ)
  refine ⟨hle.1, le_antisymm hle.2 ?_⟩
  calc (1 : ℝ) = SchurMultiplier.discreteSchurNorm (fun (_ : ℝ) (_ : ℝ) ↦ (1 : ℂ)) :=
          (SchurMultiplier.discreteSchurNorm_const_one (ι := ℝ) (κ := ℝ)).symm
    _ ≤ borelSchurNorm (fun (_ : ℝ) (_ : ℝ) ↦ (1 : ℂ)) :=
          discreteSchurNorm_le_borelSchurNorm hle.1
/-- Borel-measurable real-plane extension of the Livshits block kernel. -/
def livshitsRealKernel (x y : ℝ) : ℂ := SchurMultiplier.livshitsBlockKernel ⌊x⌋₊ ⌊y⌋₊
/-- The Livshits real-plane kernel is uniformly bounded by `1`. -/
theorem norm_livshitsRealKernel_le_one (x y : ℝ) : ‖livshitsRealKernel x y‖ ≤ 1 :=
  SchurMultiplier.norm_livshitsBlockKernel_le_one ⌊x⌋₊ ⌊y⌋₊
/-- Measurability of `Function.uncurry livshitsRealKernel`. -/
theorem measurable_livshitsRealKernel : Measurable (Function.uncurry livshitsRealKernel) :=
  (Measurable.of_discrete (f := Function.uncurry SchurMultiplier.livshitsBlockKernel)).comp
    ((Measurable.nat_floor measurable_fst).prodMk (Measurable.nat_floor measurable_snd))
/-- **Negative witness:** `livshitsRealKernel : ℝ → ℝ → ℂ` is bounded and jointly Borel measurable
yet is NOT a universal Borel Schur multiplier. -/
theorem not_isBorelSchurMultiplier_livshitsRealKernel :
    ¬ IsBorelSchurMultiplier livshitsRealKernel := by
  intro h
  have hd : SchurMultiplier.IsDiscreteSchurMultiplier SchurMultiplier.livshitsBlockKernel := by
    simpa [livshitsRealKernel, Nat.floor_natCast] using
      SchurMultiplier.isDiscreteSchurMultiplier_comp h.isDiscreteSchurMultiplier
        (Nat.cast : ℕ → ℝ) (Nat.cast : ℕ → ℝ)
  exact SchurMultiplier.not_isDiscreteSchurMultiplier_livshitsBlockKernel hd
end BorelSchur
end DoubleOperatorIntegral
