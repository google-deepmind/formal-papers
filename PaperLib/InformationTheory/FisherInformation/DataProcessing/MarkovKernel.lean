module

public import PaperLib.InformationTheory.FisherInformation.DataProcessing.Basic
public import PaperLib.InformationTheory.FisherInformation.Multivariate.Basic
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd

import PaperLib.InformationTheory.FisherInformation.Score.Tensorization
import Mathlib.MeasureTheory.Function.ConditionalExpectation.RadonNikodym
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.Composition.RadonNikodym
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Quadratic-Mean Score Pushforwards and Radon-Nikodym Formula for Markov Kernels

Existence, exact Hilbert-space projection constructions, Fisher information loss identities, and
dominated Radon-Nikodym formulas for quadratic-mean parametric scores (`HasScoreAt`,
`HasDirectionalScoreAt`, `HasLinearScoreOpAt`) under measurable maps, composition products, and
Markov kernels, proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `scoreMapOp`, `scoreCompProdOp`, `scoreBindOp`: pushforward score operators.
- `HasScoreAt.{map,exists_map,compProd,exists_compProd,bind,exists_bind}`: score preservation.
- `HasScoreAt.{integral_mul_score_bind,setIntegral_score_bind,integral_sq_eq_add_integral_sq_bind,
  toReal_fisherInfo_eq_add_integral_sq_bind,fisherInfo_bind_eq_iff}`: Fisher loss and equality.
- `bind_eq_withDensity_integral`, `toReal_rnDeriv_bind_eq_integral`,
  `HasScoreAt.{ae_mul_score_bind_eq_integral_of_withDensity,ae_score_bind_eq_div_of_withDensity}`:
  marginal density and Radon-Nikodym score formula.
- `HasDirectionalScoreAt.{map,compProd,bind}`, `HasLinearScoreOpAt.{map,compProd,bind}`,
  `fisherBilin_scoreBindOp_le`, `fisherOperator_scoreBindOp_le`,
  `posSemidef_fisherMatrix_sub_scoreBindOp`: multivariate transport and Loewner contractions.
- `exists_hasScoreAt_bind_{strict_lt,eq_zero,eq_pos}_bool`: `[Nontrivial]` `Bool` witnesses.

## Source correspondence (`source/.../DataProcessing/MarkovKernel.tex`)

- overview and notation.
- `scoreMapOp{,_def,_apply}`,
  `scoreCompProdOp{,_def,_apply}`, `scoreBindOp{,_def,_apply}`.
- `inner_scoreMapOp_{right,left}`,
  `integral_mul_scoreMapOp`, `norm_scoreMapOp_le`, `opNorm_scoreMapOp_le`,
  `norm_sq_eq_add_norm_sq_scoreMapOp`, `integral_sq_eq_add_integral_sq_scoreMapOp`,
  `ae_bdd_abs_scoreMapOp_of_ae_bdd_abs`, `scoreMapOp_eq_of_forall_integral_eq`,
  `coeFn_scoreCompProdOp`, `norm_scoreCompProdOp`, `inner_scoreCompProdOp`,
  `inner_scoreBindOp_{right,left}`, `integral_mul_scoreBindOp`, `norm_scoreBindOp_le`,
  `opNorm_scoreBindOp_le`, `norm_sq_eq_add_norm_sq_scoreBindOp`,
  `integral_sq_eq_add_integral_sq_scoreBindOp`.
-
  `HasScoreAt.{map,exists_map,score_map_eq,fisherInfo_map_ne_top,toReal_fisherInfo_map}`.
- `dqmRemainderSq_compProd`,
  `HasScoreAt.{compProd,exists_compProd,fisherInfo_compProd,bind,exists_bind,score_bind_eq,
  fisherInfo_bind_ne_top,toReal_fisherInfo_bind}`.
- `HasScoreAt.{integral_mul_score_bind,
  setIntegral_score_bind,integral_sq_eq_add_integral_sq_bind,norm_sq_eq_add_norm_sq_bind,
  toReal_fisherInfo_eq_add_integral_sq_bind,fisherInfo_bind_eq_iff}`.
- `bind_eq_withDensity_integral`,
  `toReal_rnDeriv_bind_eq_integral`, `HasScoreAt.ae_mul_score_bind_eq_integral_of_withDensity`,
  `HasScoreAt.ae_score_bind_eq_div_of_withDensity`.
-
  `HasDirectionalScoreAt.{map,exists_map,compProd,exists_compProd,bind,exists_bind}`,
  `HasLinearScoreOpAt.{map,exists_map,compProd,exists_compProd,bind,exists_bind}`,
  `fisherBilin_{scoreMapOp_le,scoreCompProdOp_eq,scoreBindOp_le}`,
  `fisherOperator_{scoreMapOp_le,scoreCompProdOp_eq,scoreBindOp_le}`,
  `posSemidef_fisherMatrix_sub_scoreMapOp`, `fisherMatrix_scoreCompProdOp_eq`,
  `posSemidef_fisherMatrix_sub_scoreBindOp`.
-
  `exists_hasScoreAt_bind_{strict_lt,eq_zero,eq_pos}_bool`.

## References

* Chiara Amorino, Arnaud Gloter, *Factorization by extremal privacy mechanisms: new insights
  into efficiency*, arXiv:2507.21769 (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology InnerProductSpace Matrix

namespace InformationTheory

/-! ### Score Pushforward Operators -/

section ScorePushforwardOperators

variable {Ω 𝒴 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒴]

private lemma norm_adjoint_comp_le {H₁ H₂ H₃ : Type*} [NormedAddCommGroup H₁]
    [InnerProductSpace ℝ H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    [NormedAddCommGroup H₃] [InnerProductSpace ℝ H₃] [CompleteSpace H₃]
    (ι : H₃ →ₗᵢ[ℝ] H₂) (J : H₁ →L[ℝ] H₂) (hJ : ∀ u, ‖J u‖ ≤ ‖u‖) (u : H₁) :
    ‖ι.toContinuousLinearMap.adjoint (J u)‖ ≤ ‖u‖ := by
  set v := ι.toContinuousLinearMap.adjoint (J u)
  have hsq : ‖v‖ ^ 2 ≤ ‖u‖ * ‖v‖ := calc
    ‖v‖ ^ 2 = ⟪ι v, J u⟫_ℝ :=
      (real_inner_self_eq_norm_sq v).symm.trans (ContinuousLinearMap.adjoint_inner_right _ _ _)
    _ ≤ ‖ι v‖ * ‖J u‖ := real_inner_le_norm _ _
    _ ≤ ‖u‖ * ‖v‖ := by rw [ι.norm_map, mul_comm]; gcongr; exact hJ u
  rcases eq_or_lt_of_le (norm_nonneg v) with h0 | _ <;> [exact h0 ▸ norm_nonneg u; nlinarith]

private lemma inner_eq_integral_mul {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (f g : Lp ℝ 2 μ) : ⟪f, g⟫_ℝ = ∫ x, f x * g x ∂μ := by
  rw [L2.inner_def]
  exact integral_congr_ae (ae_of_all _ fun _ ↦ by simp [RCLike.inner_apply, mul_comm])

private lemma integral_indicatorConstLp_one_mul {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {A : Set α} (hA : MeasurableSet A) (hμA : μ A ≠ ⊤) (v : α → ℝ) :
    ∫ y, indicatorConstLp 2 hA hμA (1 : ℝ) y * v y ∂μ = ∫ y in A, v y ∂μ :=
  (integral_congr_ae ((indicatorConstLp_coeFn (p := 2) (hs := hA) (hμs := hμA)
    (c := (1 : ℝ))).mono fun y hy ↦ by
    rw [hy]; by_cases hyA : y ∈ A <;> simp [hyA])).trans (integral_indicator hA)

private lemma norm_sub_sq_eq_integral_sq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {w₁ w₂ : Lp ℝ 2 μ} {f₁ f₂ : α → ℝ} (h₁ : (w₁ : α → ℝ) =ᵐ[μ] f₁)
    (h₂ : (w₂ : α → ℝ) =ᵐ[μ] f₂) : ‖w₁ - w₂‖ ^ 2 = ∫ x, (f₁ x - f₂ x) ^ 2 ∂μ := by
  rw [← Lp.integral_norm_sq_eq_norm_sq (w₁ - w₂)]; simp only [Real.norm_eq_abs, sq_abs]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub w₁ w₂, h₁, h₂] with x hs hx₁ hx₂; rw [hs, Pi.sub_apply, hx₁, hx₂]

/-- Canonical pushforward score operator under a measurable map `T : Ω → 𝒴`. -/
noncomputable def scoreMapOp (P : Measure Ω) (T : Ω → 𝒴) (hT : Measurable T) :
    Lp ℝ 2 P →L[ℝ] Lp ℝ 2 (P.map T) :=
  (Lp.compMeasurePreservingₗᵢ ℝ T ⟨hT, rfl⟩).toContinuousLinearMap.adjoint

/-- Definitional unfolding of `scoreMapOp`. -/
lemma scoreMapOp_def (P : Measure Ω) (T : Ω → 𝒴) (hT : Measurable T) :
    scoreMapOp P T hT =
      (Lp.compMeasurePreservingₗᵢ ℝ T ⟨hT, rfl⟩).toContinuousLinearMap.adjoint := by rfl

/-- Evaluation of `scoreMapOp P T hT` on an `L²(P)` element `u`. -/
@[simp, grind =]
theorem scoreMapOp_apply (P : Measure Ω) (T : Ω → 𝒴) (hT : Measurable T) (u : Lp ℝ 2 P) :
    scoreMapOp P T hT u =
      (Lp.compMeasurePreservingₗᵢ ℝ T ⟨hT, rfl⟩).toContinuousLinearMap.adjoint u := by rfl

/-- Right-slot adjoint inner product identity for `scoreMapOp`. -/
theorem inner_scoreMapOp_right (P : Measure Ω) {T : Ω → 𝒴} (hT : Measurable T)
    (f : Lp ℝ 2 (P.map T)) (u : Lp ℝ 2 P) :
    ⟪f, scoreMapOp P T hT u⟫_ℝ = ⟪Lp.compMeasurePreservingₗᵢ ℝ T ⟨hT, rfl⟩ f, u⟫_ℝ := by
  rw [scoreMapOp_apply, ContinuousLinearMap.adjoint_inner_right]; rfl

/-- Left-slot adjoint inner product identity for `scoreMapOp`. -/
theorem inner_scoreMapOp_left (P : Measure Ω) {T : Ω → 𝒴} (hT : Measurable T)
    (u : Lp ℝ 2 P) (f : Lp ℝ 2 (P.map T)) :
    ⟪scoreMapOp P T hT u, f⟫_ℝ = ⟪u, Lp.compMeasurePreservingₗᵢ ℝ T ⟨hT, rfl⟩ f⟫_ℝ := by
  rw [scoreMapOp_apply, ContinuousLinearMap.adjoint_inner_left]; rfl

/-- Integral pairing identity `∫ f(y) (scoreMapOp P T hT u)(y) d(T_# P) = ∫ f(T x) u(x) dP`. -/
theorem integral_mul_scoreMapOp (P : Measure Ω) {T : Ω → 𝒴} (hT : Measurable T)
    (f : Lp ℝ 2 (P.map T)) (u : Lp ℝ 2 P) :
    ∫ y, f y * scoreMapOp P T hT u y ∂(P.map T) = ∫ x, f (T x) * u x ∂P := by
  rw [← inner_eq_integral_mul, inner_scoreMapOp_right, inner_eq_integral_mul]
  exact integral_congr_ae ((Lp.coeFn_compMeasurePreserving f ⟨hT, rfl⟩).mono fun x hx ↦ by
    change (Lp.compMeasurePreserving T ⟨hT, rfl⟩ f) x * u x = f (T x) * u x; rw [hx]; rfl)

/-- Contraction bound `‖scoreMapOp P T hT u‖ ≤ ‖u‖`. -/
theorem norm_scoreMapOp_le (P : Measure Ω) {T : Ω → 𝒴} (hT : Measurable T) (u : Lp ℝ 2 P) :
    ‖scoreMapOp P T hT u‖ ≤ ‖u‖ :=
  norm_adjoint_comp_le (Lp.compMeasurePreservingₗᵢ ℝ T ⟨hT, rfl⟩) (ContinuousLinearMap.id ℝ _)
    (fun _ ↦ le_rfl) u

/-- Operator norm bound `‖scoreMapOp P T hT‖ ≤ 1`. -/
theorem opNorm_scoreMapOp_le (P : Measure Ω) {T : Ω → 𝒴} (hT : Measurable T) :
    ‖scoreMapOp P T hT‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦
    (norm_scoreMapOp_le P hT u).trans_eq (one_mul _).symm

/-- Hilbert-space Pythagorean identity for `scoreMapOp` in `L²(P)`. -/
theorem norm_sq_eq_add_norm_sq_scoreMapOp (P : Measure Ω) {T : Ω → 𝒴} (hT : Measurable T)
    (u : Lp ℝ 2 P) :
    ‖u‖ ^ 2 = ‖scoreMapOp P T hT u‖ ^ 2 +
      ‖u - Lp.compMeasurePreserving T ⟨hT, rfl⟩ (scoreMapOp P T hT u)‖ ^ 2 := by
  have h1 : ⟪u, Lp.compMeasurePreserving T ⟨hT, rfl⟩ (scoreMapOp P T hT u)⟫_ℝ =
      ‖scoreMapOp P T hT u‖ ^ 2 := by
    rw [real_inner_comm]; change ⟪Lp.compMeasurePreservingₗᵢ ℝ T ⟨hT, rfl⟩ _, u⟫_ℝ = _
    rw [← inner_scoreMapOp_right P hT _ u, real_inner_self_eq_norm_sq]
  rw [norm_sub_sq_real, h1, Lp.norm_compMeasurePreserving]; ring

/-- Integral Pythagorean identity for `scoreMapOp`. -/
theorem integral_sq_eq_add_integral_sq_scoreMapOp (P : Measure Ω) {T : Ω → 𝒴} (hT : Measurable T)
    (u : Lp ℝ 2 P) :
    ∫ x, u x ^ 2 ∂P = (∫ y, scoreMapOp P T hT u y ^ 2 ∂(P.map T)) +
      ∫ x, (u x - scoreMapOp P T hT u (T x)) ^ 2 ∂P := by
  have hpy := norm_sq_eq_add_norm_sq_scoreMapOp P hT u
  rw [← Lp.integral_norm_sq_eq_norm_sq u, ← Lp.integral_norm_sq_eq_norm_sq (scoreMapOp P T hT u),
    norm_sub_sq_eq_integral_sq (f₂ := fun x ↦ scoreMapOp P T hT u (T x))
      (ae_of_all _ fun _ ↦ rfl) (Lp.coeFn_compMeasurePreserving _ ⟨hT, rfl⟩)] at hpy
  simpa only [Real.norm_eq_abs, sq_abs] using hpy

private lemma setIntegral_scoreMapOp {P : Measure Ω} [IsFiniteMeasure P] {T : Ω → 𝒴}
    (hT : Measurable T) {A : Set 𝒴} (hA : MeasurableSet A) (u : Lp ℝ 2 P) :
    ∫ y in A, scoreMapOp P T hT u y ∂(P.map T) = ∫ x in T ⁻¹' A, u x ∂P := by
  let f : Lp ℝ 2 (P.map T) := indicatorConstLp 2 hA (measure_ne_top (P.map T) A) (1 : ℝ)
  have hrhs : ∫ x, f (T x) * u x ∂P = ∫ x in T ⁻¹' A, u x ∂P := by
    rw [← integral_indicator (hT hA)]
    exact integral_congr_ae ((ae_of_ae_map hT.aemeasurable indicatorConstLp_coeFn).mono
      fun x hx ↦ by dsimp only; rw [hx]; by_cases hxA : T x ∈ A <;> simp [hxA, Set.mem_preimage])
  exact (integral_indicatorConstLp_one_mul hA (measure_ne_top _ A) _).symm.trans
    ((integral_mul_scoreMapOp P hT f u).trans hrhs)

private lemma ae_le_scoreMapOp_of_ae_le {P : Measure Ω} [IsFiniteMeasure P] {T : Ω → 𝒴}
    (hT : Measurable T) {M : ℝ} {u : Lp ℝ 2 P} (hu : ∀ᵐ x ∂P, u x ≤ M) :
    ∀ᵐ y ∂(P.map T), scoreMapOp P T hT u y ≤ M := by
  let v := scoreMapOp P T hT u; let A : Set 𝒴 := {y | M < v y}
  have hA : MeasurableSet A := measurableSet_lt measurable_const v.val.measurable
  by_contra hnot; change ¬ ∀ᵐ y ∂(P.map T), v y ≤ M at hnot
  have hpos : 0 < (P.map T) A :=
    pos_iff_ne_zero.mpr (by simpa only [A, ae_iff, not_le] using hnot)
  have hv_int : IntegrableOn (v : 𝒴 → ℝ) A (P.map T) :=
    ((Lp.memLp v).integrable one_le_two).integrableOn
  have hpos_diff : 0 < ∫ y in A, (v y - M) ∂(P.map T) :=
    (setIntegral_pos_iff_support_of_nonneg_ae
      (ae_restrict_of_forall_mem hA fun _ hy ↦ sub_nonneg.mpr hy.le)
      (hv_int.sub integrableOn_const)).mpr (lt_of_lt_of_le hpos (measure_mono fun _ hy ↦
        ⟨Function.mem_support.mpr (sub_ne_zero.mpr hy.ne'), hy⟩))
  rw [integral_sub hv_int integrableOn_const, setIntegral_const, smul_eq_mul,
    mul_comm] at hpos_diff
  have hrhs : ∫ x in T ⁻¹' A, u x ∂P ≤ M * (P.map T).real A :=
    (setIntegral_mono_ae ((Lp.memLp u).integrable one_le_two).integrableOn
      integrableOn_const hu).trans_eq (by
        rw [setIntegral_const, smul_eq_mul, mul_comm, measureReal_def, measureReal_def,
          Measure.map_apply hT hA])
  linarith [setIntegral_scoreMapOp hT hA u, sub_pos.mp hpos_diff]

/-- Almost-everywhere uniform boundedness is preserved by `scoreMapOp` under finite measures. -/
theorem ae_bdd_abs_scoreMapOp_of_ae_bdd_abs {P : Measure Ω} [IsFiniteMeasure P]
    {T : Ω → 𝒴} (hT : Measurable T) {M : ℝ} {u : Lp ℝ 2 P} (hu : ∀ᵐ x ∂P, |u x| ≤ M) :
    ∀ᵐ y ∂(P.map T), |scoreMapOp P T hT u y| ≤ M := by
  have hup := ae_le_scoreMapOp_of_ae_le hT (hu.mono fun _ hx ↦ (abs_le.mp hx).2)
  have hlo := ae_le_scoreMapOp_of_ae_le hT (by
    filter_upwards [Lp.coeFn_neg u, hu] with x hneg hx
    rw [hneg, Pi.neg_apply]; linarith [(abs_le.mp hx).1])
  filter_upwards [hup, hlo, show (scoreMapOp P T hT (-u) : 𝒴 → ℝ) =ᵐ[P.map T]
    fun y ↦ -scoreMapOp P T hT u y by rw [map_neg]; exact Lp.coeFn_neg _] with y hy1 hy2 hy3
  rw [hy3] at hy2; exact abs_le.mpr ⟨by linarith, hy1⟩

/-- Uniqueness criterion for `scoreMapOp P T hT u` via `L²` inner pairings. -/
theorem scoreMapOp_eq_of_forall_integral_eq (P : Measure Ω) {T : Ω → 𝒴} (hT : Measurable T)
    {u : Lp ℝ 2 P} {v : Lp ℝ 2 (P.map T)}
    (hv : ∀ f : Lp ℝ 2 (P.map T), ∫ y, f y * v y ∂(P.map T) = ∫ x, f (T x) * u x ∂P) :
    v = scoreMapOp P T hT u := ext_inner_left ℝ fun f ↦ by
  rw [inner_eq_integral_mul, inner_eq_integral_mul, hv f, integral_mul_scoreMapOp]

/-- Isometric pullback of an `L²(P)` score to `L²(P ⊗ₘ κ)` via the first projection. -/
noncomputable def scoreCompProdOp (P : Measure Ω) [SFinite P] (κ : Kernel Ω 𝒴)
    [IsMarkovKernel κ] : Lp ℝ 2 P →L[ℝ] Lp ℝ 2 (P ⊗ₘ κ) :=
  (Lp.compMeasurePreservingₗᵢ ℝ Prod.fst
    ⟨measurable_fst, Measure.fst_compProd P κ⟩).toContinuousLinearMap

/-- Definitional unfolding of `scoreCompProdOp`. -/
lemma scoreCompProdOp_def (P : Measure Ω) [SFinite P] (κ : Kernel Ω 𝒴) [IsMarkovKernel κ] :
    scoreCompProdOp P κ = (Lp.compMeasurePreservingₗᵢ ℝ Prod.fst
      ⟨measurable_fst, Measure.fst_compProd P κ⟩).toContinuousLinearMap := by rfl

/-- Evaluation of `scoreCompProdOp P κ` on `u : Lp ℝ 2 P`. -/
@[simp, grind =]
theorem scoreCompProdOp_apply (P : Measure Ω) [SFinite P] (κ : Kernel Ω 𝒴) [IsMarkovKernel κ]
    (u : Lp ℝ 2 P) : scoreCompProdOp P κ u =
      Lp.compMeasurePreserving Prod.fst ⟨measurable_fst, Measure.fst_compProd P κ⟩ u := by rfl

/-- Almost-everywhere representative `(scoreCompProdOp P κ u) (x, y) = u x`. -/
theorem coeFn_scoreCompProdOp (P : Measure Ω) [SFinite P] (κ : Kernel Ω 𝒴) [IsMarkovKernel κ]
    (u : Lp ℝ 2 P) : (scoreCompProdOp P κ u : Ω × 𝒴 → ℝ) =ᵐ[P ⊗ₘ κ] fun p ↦ u p.1 :=
  Lp.coeFn_compMeasurePreserving u ⟨measurable_fst, Measure.fst_compProd P κ⟩

/-- `scoreCompProdOp P κ` preserves the `L²` norm. -/
theorem norm_scoreCompProdOp (P : Measure Ω) [SFinite P] (κ : Kernel Ω 𝒴) [IsMarkovKernel κ]
    (u : Lp ℝ 2 P) : ‖scoreCompProdOp P κ u‖ = ‖u‖ :=
  Lp.norm_compMeasurePreserving u ⟨measurable_fst, Measure.fst_compProd P κ⟩

/-- `scoreCompProdOp P κ` preserves the `L²` inner product. -/
theorem inner_scoreCompProdOp (P : Measure Ω) [SFinite P] (κ : Kernel Ω 𝒴) [IsMarkovKernel κ]
    (u₁ u₂ : Lp ℝ 2 P) : ⟪scoreCompProdOp P κ u₁, scoreCompProdOp P κ u₂⟫_ℝ = ⟪u₁, u₂⟫_ℝ :=
  (Lp.compMeasurePreservingₗᵢ ℝ Prod.fst
    ⟨measurable_fst, Measure.fst_compProd P κ⟩).inner_map_map u₁ u₂

/-- Canonical Markov-kernel pushforward score operator `Lp ℝ 2 P →L[ℝ] Lp ℝ 2 (κ ∘ₘ P)`. -/
noncomputable def scoreBindOp (P : Measure Ω) [SFinite P] (κ : Kernel Ω 𝒴) [IsMarkovKernel κ] :
    Lp ℝ 2 P →L[ℝ] Lp ℝ 2 (κ ∘ₘ P) :=
  (Lp.compMeasurePreservingₗᵢ ℝ Prod.snd
    ⟨measurable_snd, Measure.snd_compProd P κ⟩).toContinuousLinearMap.adjoint.comp
      (scoreCompProdOp P κ)

/-- Definitional unfolding of `scoreBindOp`. -/
lemma scoreBindOp_def (P : Measure Ω) [SFinite P] (κ : Kernel Ω 𝒴) [IsMarkovKernel κ] :
    scoreBindOp P κ = (Lp.compMeasurePreservingₗᵢ ℝ Prod.snd
      ⟨measurable_snd, Measure.snd_compProd P κ⟩).toContinuousLinearMap.adjoint.comp
        (scoreCompProdOp P κ) := by rfl

/-- Evaluation of `scoreBindOp P κ` on `u : Lp ℝ 2 P`. -/
@[simp, grind =]
theorem scoreBindOp_apply (P : Measure Ω) [SFinite P] (κ : Kernel Ω 𝒴) [IsMarkovKernel κ]
    (u : Lp ℝ 2 P) : scoreBindOp P κ u = (Lp.compMeasurePreservingₗᵢ ℝ Prod.snd
      ⟨measurable_snd, Measure.snd_compProd P κ⟩).toContinuousLinearMap.adjoint
        (scoreCompProdOp P κ u) := by rfl

/-- Right-slot adjoint inner product identity for `scoreBindOp`. -/
theorem inner_scoreBindOp_right (P : Measure Ω) [SFinite P] (κ : Kernel Ω 𝒴) [IsMarkovKernel κ]
    (g : Lp ℝ 2 (κ ∘ₘ P)) (u : Lp ℝ 2 P) :
    ⟪g, scoreBindOp P κ u⟫_ℝ =
      ⟪Lp.compMeasurePreservingₗᵢ ℝ Prod.snd ⟨measurable_snd, Measure.snd_compProd P κ⟩ g,
        scoreCompProdOp P κ u⟫_ℝ := by
  rw [scoreBindOp_apply, ContinuousLinearMap.adjoint_inner_right]; rfl

/-- Left-slot adjoint inner product identity for `scoreBindOp`. -/
theorem inner_scoreBindOp_left (P : Measure Ω) [SFinite P] (κ : Kernel Ω 𝒴) [IsMarkovKernel κ]
    (u : Lp ℝ 2 P) (g : Lp ℝ 2 (κ ∘ₘ P)) :
    ⟪scoreBindOp P κ u, g⟫_ℝ = ⟪scoreCompProdOp P κ u,
      Lp.compMeasurePreservingₗᵢ ℝ Prod.snd ⟨measurable_snd, Measure.snd_compProd P κ⟩ g⟫_ℝ := by
  rw [scoreBindOp_apply, ContinuousLinearMap.adjoint_inner_left]; rfl

/-- Adjoint integral identity
`∫ g(y) (scoreBindOp P κ u)(y) d(κ ∘ₘ P) = ∫ (∫ g(y) d(κ x)) u(x) dP`. -/
theorem integral_mul_scoreBindOp (P : Measure Ω) [IsFiniteMeasure P] (κ : Kernel Ω 𝒴)
    [IsMarkovKernel κ] (g : Lp ℝ 2 (κ ∘ₘ P)) (u : Lp ℝ 2 P) :
    ∫ y, g y * scoreBindOp P κ u y ∂(κ ∘ₘ P) = ∫ x, (∫ y, g y ∂(κ x)) * u x ∂P := by
  rw [← inner_eq_integral_mul, inner_scoreBindOp_right, inner_eq_integral_mul]
  let hmp : MeasurePreserving Prod.snd (P ⊗ₘ κ) (κ ∘ₘ P) :=
    ⟨measurable_snd, Measure.snd_compProd P κ⟩
  have hprod_ae : ∫ p, (Lp.compMeasurePreservingₗᵢ ℝ Prod.snd hmp g) p *
      (scoreCompProdOp P κ u) p ∂(P ⊗ₘ κ) = ∫ p, g p.2 * u p.1 ∂(P ⊗ₘ κ) :=
    integral_congr_ae (by
      filter_upwards [Lp.coeFn_compMeasurePreserving g hmp, coeFn_scoreCompProdOp P κ u]
        with p hgp hup
      change (Lp.compMeasurePreserving Prod.snd hmp g) p * (scoreCompProdOp P κ u) p = _
      rw [hgp, Function.comp_apply, hup])
  have hgu_int : Integrable (fun p : Ω × 𝒴 ↦ g p.2 * u p.1) (P ⊗ₘ κ) :=
    ((Lp.memLp g).comp_measurePreserving hmp).integrable_mul
      ((Lp.memLp u).comp_measurePreserving ⟨measurable_fst, Measure.fst_compProd P κ⟩)
  rw [hprod_ae, Measure.integral_compProd hgu_int]
  exact integral_congr_ae (ae_of_all _ fun x ↦ integral_mul_const (u x) (g : 𝒴 → ℝ))

/-- Contraction bound `‖scoreBindOp P κ u‖ ≤ ‖u‖`. -/
theorem norm_scoreBindOp_le (P : Measure Ω) [SFinite P] (κ : Kernel Ω 𝒴) [IsMarkovKernel κ]
    (u : Lp ℝ 2 P) : ‖scoreBindOp P κ u‖ ≤ ‖u‖ :=
  norm_adjoint_comp_le (Lp.compMeasurePreservingₗᵢ ℝ Prod.snd
    ⟨measurable_snd, Measure.snd_compProd P κ⟩) (scoreCompProdOp P κ) (fun _ ↦ by simp) u

/-- Operator norm bound `‖scoreBindOp P κ‖ ≤ 1`. -/
theorem opNorm_scoreBindOp_le (P : Measure Ω) [SFinite P] (κ : Kernel Ω 𝒴) [IsMarkovKernel κ] :
    ‖scoreBindOp P κ‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦
    (norm_scoreBindOp_le P κ u).trans_eq (one_mul _).symm

/-- Hilbert-space Pythagorean identity for `scoreBindOp` in `L²(P ⊗ₘ κ)`. -/
theorem norm_sq_eq_add_norm_sq_scoreBindOp (P : Measure Ω) [SFinite P] (κ : Kernel Ω 𝒴)
    [IsMarkovKernel κ] (u : Lp ℝ 2 P) :
    ‖u‖ ^ 2 = ‖scoreBindOp P κ u‖ ^ 2 +
      ‖scoreCompProdOp P κ u -
        Lp.compMeasurePreserving Prod.snd ⟨measurable_snd, Measure.snd_compProd P κ⟩
          (scoreBindOp P κ u)‖ ^ 2 := by
  let hmp : MeasurePreserving Prod.snd (P ⊗ₘ κ) (κ ∘ₘ P) :=
    ⟨measurable_snd, Measure.snd_compProd P κ⟩
  have h1 : ⟪scoreCompProdOp P κ u, Lp.compMeasurePreserving Prod.snd hmp (scoreBindOp P κ u)⟫_ℝ =
      ‖scoreBindOp P κ u‖ ^ 2 := by
    rw [real_inner_comm]; change ⟪Lp.compMeasurePreservingₗᵢ ℝ Prod.snd hmp _, _⟫_ℝ = _
    rw [← inner_scoreBindOp_right P κ _ u, real_inner_self_eq_norm_sq]
  rw [← norm_scoreCompProdOp P κ u, norm_sub_sq_real, h1, Lp.norm_compMeasurePreserving]; ring

/-- Integral Fisher loss identity for `scoreBindOp`. -/
theorem integral_sq_eq_add_integral_sq_scoreBindOp (P : Measure Ω) [SFinite P] (κ : Kernel Ω 𝒴)
    [IsMarkovKernel κ] (u : Lp ℝ 2 P) :
    ∫ x, u x ^ 2 ∂P = (∫ y, scoreBindOp P κ u y ^ 2 ∂(κ ∘ₘ P)) +
      ∫ p : Ω × 𝒴, (u p.1 - scoreBindOp P κ u p.2) ^ 2 ∂(P ⊗ₘ κ) := by
  have hpy := norm_sq_eq_add_norm_sq_scoreBindOp P κ u
  rw [← Lp.integral_norm_sq_eq_norm_sq u, ← Lp.integral_norm_sq_eq_norm_sq (scoreBindOp P κ u),
    norm_sub_sq_eq_integral_sq (f₂ := fun p : Ω × 𝒴 ↦ scoreBindOp P κ u p.2)
      (coeFn_scoreCompProdOp P κ u)
      (Lp.coeFn_compMeasurePreserving _ ⟨measurable_snd, Measure.snd_compProd P κ⟩)] at hpy
  simpa only [Real.norm_eq_abs, sq_abs] using hpy

end ScorePushforwardOperators

/-! ### Conditional-Expectation Helpers for DQM Pushforwards -/

section DQMMapHelpers

private lemma condExp_mul_sq_le {α : Type*} {m m₀ : MeasurableSpace α} {μ : Measure[m₀] α}
    {f g : α → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ∀ᵐ x ∂μ, (μ[fun a ↦ f a * g a | m] x) ^ 2 ≤
      μ[fun a ↦ f a ^ 2 | m] x * μ[fun a ↦ g a ^ 2 | m] x := by
  have hf2 : Integrable (f ^ 2) μ := hf.integrable_sq
  have hg2 : Integrable (g ^ 2) μ := hg.integrable_sq
  have hfg := hf.integrable_mul hg
  have h_quad : ∀ q : ℚ, ∀ᵐ x ∂μ,
      0 ≤ μ[f ^ 2 | m] x - 2 * (q : ℝ) * μ[f * g | m] x + (q : ℝ) ^ 2 * μ[g ^ 2 | m] x := by
    intro q
    have hnn : 0 ≤ᵐ[μ] (f ^ 2 - (2 * (q : ℝ)) • (f * g)) + ((q : ℝ) ^ 2) • (g ^ 2) :=
      ae_of_all _ fun a ↦ by
        change 0 ≤ f a ^ 2 - 2 * (q : ℝ) * (f a * g a) + (q : ℝ) ^ 2 * g a ^ 2
        nlinarith [sq_nonneg (f a - (q : ℝ) * g a)]
    filter_upwards [condExp_nonneg (m := m) hnn,
      condExp_add (hf2.sub (hfg.smul (2 * (q : ℝ)))) (hg2.smul ((q : ℝ) ^ 2)) m,
      condExp_sub hf2 (hfg.smul (2 * (q : ℝ))) m, (condExp_smul (2 * (q : ℝ)) (f * g) m : _),
      (condExp_smul ((q : ℝ) ^ 2) (g ^ 2) m : _)] with x hx1 hx2 hx3 hx4 hx5
    dsimp only [Pi.zero_apply] at hx1
    rw [hx2, Pi.add_apply, hx3, Pi.sub_apply, hx4, hx5, Pi.smul_apply, Pi.smul_apply,
      smul_eq_mul, smul_eq_mul] at hx1; exact hx1
  change ∀ᵐ x ∂μ, (μ[f * g | m] x) ^ 2 ≤ μ[f ^ 2 | m] x * μ[g ^ 2 | m] x
  filter_upwards [ae_all_iff.mpr h_quad,
    condExp_nonneg (m := m) (ae_of_all _ fun a ↦ sq_nonneg (g a))] with x hq hc
  dsimp only [Pi.zero_apply] at hc; change (0 : ℝ) ≤ μ[g ^ 2 | m] x at hc
  set A := μ[f ^ 2 | m] x; set B := μ[f * g | m] x; set C := μ[g ^ 2 | m] x
  have h_real : ∀ r : ℝ, 0 ≤ A - 2 * r * B + r ^ 2 * C := fun r ↦ by
    by_contra! hlt
    obtain ⟨q, hq_lt⟩ := Rat.denseRange_cast.exists_mem_open (isOpen_Iio.preimage
      (by fun_prop : Continuous fun t : ℝ ↦ A - 2 * t * B + t ^ 2 * C)) ⟨r, hlt⟩
    linarith [hq q, show A - 2 * (q : ℝ) * B + (q : ℝ) ^ 2 * C < 0 from hq_lt]
  rcases eq_or_lt_of_le hc with hC0 | _
  · have hB0 : B = 0 := by_contra fun hBne ↦ by
      have hspec := h_real ((A + 1) / (2 * B)); rw [← hC0, mul_zero, add_zero] at hspec
      have hcan : 2 * ((A + 1) / (2 * B)) * B = A + 1 := by field_simp [hBne]
      linarith
    rw [hB0, ← hC0]; simp
  · have hmul : C * (A - 2 * (B / C) * B + (B / C) ^ 2 * C) = A * C - B ^ 2 := by field_simp; ring
    linarith [hmul ▸ mul_nonneg hc (h_real (B / C))]

private noncomputable def truncReal (n : ℕ) (x : ℝ) : ℝ := max (-(n : ℝ)) (min (n : ℝ) x)

private lemma abs_truncReal_le (n : ℕ) (x : ℝ) : |truncReal n x| ≤ n := by
  dsimp [truncReal]; rw [abs_le]; exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

private lemma abs_truncReal_le_abs (n : ℕ) (x : ℝ) : |truncReal n x| ≤ |x| := by
  dsimp [truncReal]; rw [abs_le]
  exact ⟨le_max_iff.mpr (Or.inr (le_min (by linarith [abs_nonneg x]) (neg_abs_le x))),
    max_le (by linarith [abs_nonneg x]) ((min_le_right _ _).trans (le_abs_self x))⟩

private noncomputable def truncLp {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (u : Lp ℝ 2 μ) (n : ℕ) : Lp ℝ 2 μ :=
  ((Lp.memLp u).norm.mono' ((measurable_const.max (measurable_const.min measurable_id)).comp
    u.val.measurable).aestronglyMeasurable (ae_of_all _ fun x ↦ by
      rw [Real.norm_eq_abs, Real.norm_eq_abs]; exact abs_truncReal_le_abs n (u x))).toLp
    (fun x ↦ truncReal n (u x))

private lemma tendsto_norm_sub_truncLp_zero {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (u : Lp ℝ 2 μ) : Tendsto (fun n : ℕ ↦ ‖u - truncLp u n‖ ^ 2) atTop (𝓝 0) := by
  have hm : ∀ n : ℕ, Measurable (truncReal n) := fun _ ↦
    measurable_const.max (measurable_const.min measurable_id)
  have hdc := tendsto_integral_of_dominated_convergence (f := fun _ : α ↦ (0 : ℝ))
    (fun x ↦ 4 * u x ^ 2)
    (fun n ↦
      ((u.val.measurable.sub ((hm n).comp u.val.measurable)).pow_const 2).aestronglyMeasurable)
    ((Lp.memLp u).integrable_sq.const_mul 4) (fun n ↦ ae_of_all _ fun x ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
      have htri : |u x - truncReal n (u x)| ≤ 2 * |u x| :=
        (abs_sub _ _).trans (by linarith [abs_truncReal_le_abs n (u x)])
      calc |u x - truncReal n (u x)| ^ 2 ≤ (2 * |u x|) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) htri 2
        _ = 4 * u x ^ 2 := by rw [mul_pow, sq_abs]; ring)
    (ae_of_all _ fun x ↦ tendsto_atTop_of_eventually_const (i₀ := ⌈|u x|⌉₊) fun _ hn ↦ by
      have hx : |u x| ≤ _ := (Nat.le_ceil |u x|).trans (Nat.cast_le.mpr hn)
      simp [truncReal, min_eq_right (abs_le.mp hx).2, max_eq_right (abs_le.mp hx).1])
  simp only [integral_zero] at hdc; refine hdc.congr fun n ↦ ?_
  rw [← Lp.integral_norm_sq_eq_norm_sq (u - truncLp u n)]; simp only [Real.norm_eq_abs, sq_abs]
  have htr : (truncLp u n : α → ℝ) =ᵐ[μ] fun x ↦ truncReal n (u x) := MemLp.coeFn_toLp _
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub u (truncLp u n), htr] with x hs ht
  change (u x - truncReal n (u x)) ^ 2 = (u - truncLp u n) x ^ 2; rw [hs, Pi.sub_apply, ht]

private lemma dqmRemainderSq_add_le {Ω : Type*} [MeasurableSpace Ω] (P₀ Q : Measure Ω)
    [IsFiniteMeasure P₀] [IsFiniteMeasure Q] (h : ℝ) (v₁ v₂ : Lp ℝ 2 P₀) :
    MeasureTheory.dqmRemainderSq P₀ Q h (v₁ + v₂) ≤
      2 * MeasureTheory.dqmRemainderSq P₀ Q h v₁ + 2 * ((h / 2) ^ 2 * ‖v₂‖ ^ 2) := by
  set μ := P₀ + Q; have hPμ : P₀ ≪ μ := Measure.AbsolutelyContinuous.rfl.add_right Q
  have h1 := MeasureTheory.integrable_dqmIntegrand P₀ Q h v₁
  have h2 : Integrable (fun x ↦ (h / 2) ^ 2 * ((P₀.rnDeriv μ x).toReal * v₂ x ^ 2)) μ :=
    ((integrable_toReal_rnDeriv_mul_iff hPμ).mpr (Lp.memLp v₂).integrable_sq).const_mul _
  refine (integral_mono_ae (MeasureTheory.integrable_dqmIntegrand P₀ Q h (v₁ + v₂))
    ((h1.const_mul 2).add (h2.const_mul 2)) ?_).trans_eq ?_
  · filter_upwards [Measure.ae_rnDeriv_ne_zero_imp_of_ae μ (Lp.coeFn_add v₁ v₂)] with x hx
    dsimp only [Pi.add_apply]
    by_cases h0 : P₀.rnDeriv μ x = 0
    · simp only [μ, h0, ENNReal.toReal_zero, Real.sqrt_zero, mul_zero, sub_zero]
      nlinarith [sq_nonneg (√((Q.rnDeriv (P₀ + Q) x).toReal))]
    · rw [hx h0, Pi.add_apply]
      set sp := √((P₀.rnDeriv μ x).toReal); set sq := √((Q.rnDeriv μ x).toReal)
      set A := sq - sp - (h / 2) * v₁ x * sp; set B := (h / 2) * v₂ x * sp
      rw [show sq - sp - (h / 2) * (v₁ x + v₂ x) * sp = A - B by dsimp [A, B]; ring,
        show (h / 2) ^ 2 * ((P₀.rnDeriv μ x).toReal * v₂ x ^ 2) = B ^ 2 by
          dsimp [B]; rw [← Real.sq_sqrt ENNReal.toReal_nonneg]; ring]
      nlinarith [sq_nonneg (A + B)]
  · dsimp only [Pi.add_apply]
    rw [integral_add (h1.const_mul 2) (h2.const_mul 2), integral_const_mul, integral_const_mul,
      integral_const_mul, integral_toReal_rnDeriv_mul hPμ, ← Lp.integral_norm_sq_eq_norm_sq v₂,
      ← MeasureTheory.dqmRemainderSq_def]; simp only [Real.norm_eq_abs, sq_abs]

private lemma dqm_pointwise_bound {pB qB vp h hn R1 rBc u2c : ℝ}
    (hpB : 0 ≤ pB) (hqB : 0 ≤ qB) (hR1 : 0 ≤ R1) (hu2_nn : 0 ≤ u2c) (hu2_le : u2c ≤ hn ^ 2 * pB)
    (hvp : |vp| ≤ hn) (hbv : |(h / 2) * vp| ≤ 1 / 4) (hcs : |rBc| ≤ 2 * R1 * (√qB + √pB))
    (hDS : (√qB - √pB - (h / 2) * vp * √pB) * (√qB + √pB + (h / 2) * vp * √pB) =
      rBc + (h ^ 2 / 4) * (u2c - vp ^ 2 * pB)) :
    (√qB - √pB - (h / 2) * vp * √pB) ^ 2 ≤ 32 * R1 ^ 2 + (8 / 9 : ℝ) * h ^ 4 * hn ^ 4 * pB := by
  set D := √qB - √pB - (h / 2) * vp * √pB; set S := √qB + √pB + (h / 2) * vp * √pB
  have hsq_p := Real.sqrt_nonneg pB; have hsq_q := Real.sqrt_nonneg qB; have hbv' := abs_le.mp hbv
  have h_abs_D : |D| ≤ 4 * R1 + (2 / 3 : ℝ) * h ^ 2 * hn ^ 2 * √pB := by
    rcases eq_or_lt_of_le hpB with rfl | hp_pos
    · have hu2_0 : u2c = 0 := by linarith
      rcases eq_or_lt_of_le hqB with rfl | hq_pos
      · rw [show D = 0 by simp [D], abs_zero]; positivity
      · have hS_eq : S = √qB := by simp [S]
        have hS_pos : 0 < S := hS_eq ▸ Real.sqrt_pos.mpr hq_pos
        have h_mul : |D| * S ≤ 4 * R1 * S := calc
          |D| * S = |D * S| := by rw [abs_mul, abs_of_pos hS_pos]
          _ = |rBc| := by rw [hDS, hu2_0]; simp
          _ ≤ 4 * R1 * S := hcs.trans (by rw [Real.sqrt_zero, add_zero, ← hS_eq]; nlinarith)
        linarith [le_of_mul_le_mul_right h_mul hS_pos,
          show (0 : ℝ) ≤ (2 / 3 : ℝ) * h ^ 2 * hn ^ 2 * √0 by positivity]
    · have hS_p : (3 / 4 : ℝ) * √pB ≤ S := by dsimp [S]; nlinarith [hbv'.1]
      have hS_sum : (1 / 2 : ℝ) * (√qB + √pB) ≤ S := by dsimp [S]; nlinarith [hbv'.1]
      have hS_pos : 0 < S :=
        lt_of_lt_of_le (mul_pos (by norm_num) (Real.sqrt_pos.mpr hp_pos)) hS_p
      have hv2_le : vp ^ 2 * pB ≤ hn ^ 2 * pB := mul_le_mul_of_nonneg_right
        (sq_abs vp ▸ pow_le_pow_left₀ (abs_nonneg vp) hvp 2) hpB
      have h_diff : |u2c - vp ^ 2 * pB| ≤ 2 * hn ^ 2 * pB :=
        abs_le.mpr ⟨by nlinarith [sq_nonneg vp], by nlinarith [sq_nonneg vp]⟩
      have hterm2 : |(h ^ 2 / 4) * (u2c - vp ^ 2 * pB)| ≤
          ((2 / 3 : ℝ) * h ^ 2 * hn ^ 2 * √pB) * S := by
        rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ h ^ 2 / 4)]
        calc (h ^ 2 / 4) * |u2c - vp ^ 2 * pB| ≤ (h ^ 2 / 4) * (2 * hn ^ 2 * pB) := by gcongr
          _ = ((2 / 3 : ℝ) * h ^ 2 * hn ^ 2 * √pB) * ((3 / 4 : ℝ) * √pB) := by
            rw [show ((2 / 3 : ℝ) * h ^ 2 * hn ^ 2 * √pB) * ((3 / 4 : ℝ) * √pB) =
              (h ^ 2 / 4) * (2 * hn ^ 2 * √pB ^ 2) by ring, Real.sq_sqrt hpB]
          _ ≤ ((2 / 3 : ℝ) * h ^ 2 * hn ^ 2 * √pB) * S := by gcongr
      have h_mul : |D| * S ≤ (4 * R1 + (2 / 3 : ℝ) * h ^ 2 * hn ^ 2 * √pB) * S := calc
        |D| * S = |D * S| := by rw [abs_mul, abs_of_pos hS_pos]
        _ = |rBc + (h ^ 2 / 4) * (u2c - vp ^ 2 * pB)| := by rw [hDS]
        _ ≤ |rBc| + |(h ^ 2 / 4) * (u2c - vp ^ 2 * pB)| := abs_add_le _ _
        _ ≤ 4 * R1 * S + ((2 / 3 : ℝ) * h ^ 2 * hn ^ 2 * √pB) * S :=
          add_le_add (hcs.trans (by nlinarith [hS_sum, hR1])) hterm2
        _ = _ := by ring
      exact le_of_mul_le_mul_right h_mul hS_pos
  calc D ^ 2 = |D| ^ 2 := (sq_abs D).symm
    _ ≤ (4 * R1 + (2 / 3 : ℝ) * h ^ 2 * hn ^ 2 * √pB) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) h_abs_D 2
    _ ≤ 2 * (4 * R1) ^ 2 + 2 * ((2 / 3 : ℝ) * h ^ 2 * hn ^ 2 * √pB) ^ 2 := by
      nlinarith [sq_nonneg (4 * R1 - (2 / 3 : ℝ) * h ^ 2 * hn ^ 2 * √pB)]
    _ = 32 * R1 ^ 2 + (8 / 9 : ℝ) * h ^ 4 * hn ^ 4 * pB := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hpB]; ring

private lemma integrable_mul_of_bdd {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f g : Ω → ℝ}
    (hf : Integrable f μ) (hf_nn : ∀ x, 0 ≤ f x) (hg : Measurable g) {C : ℝ}
    (hC : ∀ x, |g x| ≤ C) : Integrable (fun x ↦ g x * f x) μ :=
  (hf.const_mul C).mono' (hg.aestronglyMeasurable.mul hf.aestronglyMeasurable)
    (ae_of_all _ fun x ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hf_nn x)]
      exact mul_le_mul_of_nonneg_right (hC x) (hf_nn x))

private lemma dqmRemainderSq_map_le_of_bdd {Ω 𝒴 : Type*} [mΩ : MeasurableSpace Ω]
    [m𝒴 : MeasurableSpace 𝒴] (P₀ Q : Measure Ω) [IsProbabilityMeasure P₀] [IsProbabilityMeasure Q]
    {T : Ω → 𝒴} (hT : Measurable T) {n : ℕ} {u : Lp ℝ 2 P₀}
    (hu_bdd : ∀ᵐ x ∂P₀, |u x| ≤ n) {h : ℝ} (hhn : |h| * n ≤ 1 / 2) :
    MeasureTheory.dqmRemainderSq (P₀.map T) (Q.map T) h (scoreMapOp P₀ T hT u) ≤
      32 * MeasureTheory.dqmRemainderSq P₀ Q h u + (8 / 9 : ℝ) * h ^ 4 * (n : ℝ) ^ 4 := by
  let v := scoreMapOp P₀ T hT u
  let u' : Ω → ℝ := fun x ↦ truncReal n (u x); let v' : 𝒴 → ℝ := fun y ↦ truncReal n (v y)
  have hm : Measurable (truncReal n) := measurable_const.max (measurable_const.min measurable_id)
  have hu'_meas := hm.comp u.val.measurable; have hv'_meas := hm.comp v.val.measurable
  have hu'_bdd : ∀ x, |u' x| ≤ n := fun x ↦ abs_truncReal_le n (u x)
  have hv'_bdd : ∀ y, |v' y| ≤ n := fun y ↦ abs_truncReal_le n (v y)
  have truncEq : ∀ {x : ℝ}, |x| ≤ n → truncReal n x = x := fun hx ↦ by
    dsimp [truncReal]; rw [min_eq_right (abs_le.mp hx).2, max_eq_right (abs_le.mp hx).1]
  have hu'_ae : u' =ᵐ[P₀] u := hu_bdd.mono fun _ h ↦ truncEq h
  have hv'_ae : v' =ᵐ[P₀.map T] v :=
    (ae_bdd_abs_scoreMapOp_of_ae_bdd_abs hT hu_bdd).mono fun _ h ↦ truncEq h
  set μ : Measure Ω := P₀ + Q
  have hPμ : P₀ ≪ μ := Measure.AbsolutelyContinuous.rfl.add_right Q
  have hQμ : Q ≪ μ := Measure.AbsolutelyContinuous.rfl.add_right' P₀
  have hμ_map : μ.map T = P₀.map T + Q.map T := Measure.map_add P₀ Q hT
  have hP_map_μ : P₀.map T ≪ μ.map T := hμ_map ▸ (Measure.AbsolutelyContinuous.rfl.add_right _)
  let p : Ω → ℝ := fun x ↦ (P₀.rnDeriv μ x).toReal
  let q : Ω → ℝ := fun x ↦ (Q.rnDeriv μ x).toReal
  let pBar₀ : 𝒴 → ℝ := fun y ↦ ((P₀.map T).rnDeriv (μ.map T) y).toReal
  let qBar₀ : 𝒴 → ℝ := fun y ↦ ((Q.map T).rnDeriv (μ.map T) y).toReal
  let pBar : Ω → ℝ := fun x ↦ pBar₀ (T x); let qBar : Ω → ℝ := fun x ↦ qBar₀ (T x)
  have hp_meas := (Measure.measurable_rnDeriv P₀ μ).ennreal_toReal
  have hq_meas := (Measure.measurable_rnDeriv Q μ).ennreal_toReal
  have hpBar₀_meas := (Measure.measurable_rnDeriv (P₀.map T) (μ.map T)).ennreal_toReal
  have hqBar₀_meas := (Measure.measurable_rnDeriv (Q.map T) (μ.map T)).ennreal_toReal
  have mkInt : ∀ (ν : Measure Ω) [IsFiniteMeasure ν],
      Integrable (fun x ↦ (ν.rnDeriv μ x).toReal) μ := fun _ _ ↦
    integrableOn_univ.mp (Measure.integrableOn_toReal_rnDeriv (measure_ne_top _ Set.univ))
  have hp_int := mkInt P₀; have hq_int := mkInt Q
  have hpBar_int : Integrable pBar μ :=
    (integrable_map_measure hpBar₀_meas.aestronglyMeasurable hT.aemeasurable).mp
      (integrableOn_univ.mp (Measure.integrableOn_toReal_rnDeriv (measure_ne_top _ Set.univ)))
  have hpBar_cond := toReal_rnDeriv_map hPμ hT; have hqBar_cond := toReal_rnDeriv_map hQμ hT
  have h_u_prod_int : Integrable (fun x ↦ u' x * p x) μ :=
    integrable_mul_of_bdd hp_int (fun _ ↦ ENNReal.toReal_nonneg) hu'_meas hu'_bdd
  have h_u2_prod_int : Integrable (fun x ↦ u' x ^ 2 * p x) μ :=
    integrable_mul_of_bdd hp_int (fun _ ↦ ENNReal.toReal_nonneg) (hu'_meas.pow_const 2)
      fun x ↦ by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hu'_bdd x) 2
  have huv_cond : (fun x ↦ v' (T x) * pBar x) =ᵐ[μ] μ[fun x ↦ u' x * p x | m𝒴.comap T] := by
    refine ae_eq_condExp_of_forall_setIntegral_eq hT.comap_le h_u_prod_int
      (fun _ _ _ ↦ (integrable_mul_of_bdd hpBar_int (fun _ ↦ ENNReal.toReal_nonneg)
        (hv'_meas.comp hT) fun x ↦ hv'_bdd (T x)).integrableOn) ?_
      ((hv'_meas.mul hpBar₀_meas).comp
        (measurable_iff_comap_le.mpr le_rfl)).stronglyMeasurable.aestronglyMeasurable
    rintro _ ⟨A, hA, rfl⟩ _
    have hL := ((setIntegral_map hA (hv'_meas.mul hpBar₀_meas).aestronglyMeasurable
      hT.aemeasurable).symm).trans ((setIntegral_congr_ae hA (ae_of_all _ fun _ _ ↦
        mul_comm _ _)).trans ((setIntegral_toReal_rnDeriv_mul hP_map_μ hA).trans
          (setIntegral_congr_ae hA (hv'_ae.mono fun _ hy _ ↦ hy))))
    have hR := (setIntegral_congr_ae (hT hA) (hu'_ae.symm.mono fun _ hx _ ↦ hx)).trans
      ((setIntegral_toReal_rnDeriv_mul hPμ (hT hA)).symm.trans
        (setIntegral_congr_ae (hT hA) (ae_of_all _ fun _ _ ↦ mul_comm _ _)))
    exact hL.trans ((setIntegral_scoreMapOp hT hA u).trans hR)
  let r : Ω → ℝ := fun x ↦ √(q x) - √(p x) - (h / 2) * u' x * √(p x)
  let B : Ω → ℝ := fun x ↦ √(q x) + √(p x) + (h / 2) * u' x * √(p x)
  let D : Ω → ℝ := fun x ↦ √(qBar x) - √(pBar x) - (h / 2) * v' (T x) * √(pBar x)
  have hr_meas : Measurable r :=
    (hq_meas.sqrt.sub hp_meas.sqrt).sub ((measurable_const.mul hu'_meas).mul hp_meas.sqrt)
  have hB_meas : Measurable B :=
    (hq_meas.sqrt.add hp_meas.sqrt).add ((measurable_const.mul hu'_meas).mul hp_meas.sqrt)
  have hD₀_meas : Measurable (fun y ↦ (√(qBar₀ y) - √(pBar₀ y) -
      (h / 2) * v' y * √(pBar₀ y)) ^ 2) := ((hqBar₀_meas.sqrt.sub hpBar₀_meas.sqrt).sub
    ((measurable_const.mul hv'_meas).mul hpBar₀_meas.sqrt)).pow_const 2
  have h_dqm_map : MeasureTheory.dqmRemainderSq (P₀.map T) (Q.map T) h v = ∫ x, D x ^ 2 ∂μ := by
    rw [MeasureTheory.dqmRemainderSq_def, ← hμ_map]
    refine (integral_congr_ae ?_).trans
      (integral_map hT.aemeasurable hD₀_meas.aestronglyMeasurable)
    filter_upwards [Measure.ae_rnDeriv_ne_zero_imp_of_ae (μ.map T) hv'_ae] with y hy
    by_cases hy0 : (P₀.map T).rnDeriv (μ.map T) y = 0 <;> simp [pBar₀, qBar₀, hy0, hy]
  have h_dqm_orig : MeasureTheory.dqmRemainderSq P₀ Q h u = ∫ x, r x ^ 2 ∂μ := by
    rw [MeasureTheory.dqmRemainderSq_def]; refine integral_congr_ae ?_
    filter_upwards [Measure.ae_rnDeriv_ne_zero_imp_of_ae μ hu'_ae] with x hx
    by_cases hx0 : P₀.rnDeriv μ x = 0 <;> simp [p, q, r, μ, hx0, hx]
  have hr_memLp : MemLp r 2 μ := (memLp_two_iff_integrable_sq hr_meas.aestronglyMeasurable).mpr
    (((hq_int.const_mul 3).add ((hp_int.const_mul 3).add (h_u2_prod_int.const_mul
      (3 * (h / 2) ^ 2)))).mono' (hr_meas.pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun x ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]; dsimp only [Pi.add_apply]
        have h1 : r x ^ 2 ≤ 3 * √(q x) ^ 2 + 3 * √(p x) ^ 2 + 3 * ((h / 2) * u' x * √(p x)) ^ 2 :=
          by dsimp [r]; nlinarith [sq_nonneg (√(q x) + √(p x)),
            sq_nonneg (√(q x) + (h / 2) * u' x * √(p x)),
            sq_nonneg (√(p x) - (h / 2) * u' x * √(p x))]
        rw [mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg, Real.sq_sqrt ENNReal.toReal_nonneg] at h1
        dsimp [p, q] at h1 ⊢; linarith))
  have hB_le : ∀ x, B x ^ 2 ≤ 4 * (q x + p x) := fun x ↦ by
    have hbu' := abs_le.mp (show |(h / 2) * u' x| ≤ 1 / 4 by
      rw [abs_mul, abs_div, abs_two]; nlinarith [hu'_bdd x, hhn, abs_nonneg h])
    have := Real.sqrt_nonneg (p x); have := Real.sqrt_nonneg (q x)
    have hB_abs : |B x| ≤ √(q x) + (5 / 4) * √(p x) := by
      dsimp [B]; rw [abs_le]; constructor <;> nlinarith [hbu'.1, hbu'.2]
    have := Real.sq_sqrt (x := q x) ENNReal.toReal_nonneg
    have := Real.sq_sqrt (x := p x) ENNReal.toReal_nonneg
    have hB2 := pow_le_pow_left₀ (abs_nonneg _) hB_abs 2; rw [sq_abs] at hB2
    nlinarith [sq_nonneg (√(q x) - (5 / 4) * √(p x))]
  have hB_memLp : MemLp B 2 μ := (memLp_two_iff_integrable_sq hB_meas.aestronglyMeasurable).mpr
    (((hq_int.add hp_int).const_mul 4).mono' (hB_meas.pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun x ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hB_le x))
  have h_rB_cond : ∀ᵐ x ∂μ, qBar x - pBar x - h * v' (T x) * pBar x =
      μ[fun a ↦ r a * B a | m𝒴.comap T] x +
        (h ^ 2 / 4) * μ[fun a ↦ u' a ^ 2 * p a | m𝒴.comap T] x := by
    have h_alg : (q - p) - h • (fun a ↦ u' a * p a) =
        r * B + (h ^ 2 / 4) • (fun a ↦ u' a ^ 2 * p a) := by
      ext a; simp only [Pi.sub_apply, Pi.add_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
      rw [show r a * B a = √(q a) ^ 2 - √(p a) ^ 2 - h * u' a * √(p a) ^ 2 -
          (h ^ 2 / 4) * u' a ^ 2 * √(p a) ^ 2 by dsimp [r, B]; ring,
        Real.sq_sqrt ENNReal.toReal_nonneg, Real.sq_sqrt ENNReal.toReal_nonneg]; ring
    filter_upwards [hpBar_cond, hqBar_cond, huv_cond,
      condExp_sub (hq_int.sub hp_int) (h_u_prod_int.smul h) (m𝒴.comap T),
      condExp_sub hq_int hp_int (m𝒴.comap T),
      (condExp_smul h (fun a ↦ u' a * p a) (m𝒴.comap T) : _),
      condExp_add (hr_memLp.integrable_mul hB_memLp) (h_u2_prod_int.smul (h ^ 2 / 4))
        (m𝒴.comap T), (condExp_smul (h ^ 2 / 4) (fun a ↦ u' a ^ 2 * p a) (m𝒴.comap T) : _)] with
      x hpB hqB huv hl1 hl2 hl3 hr1 hr2
    have hEq : μ[(q - p) - h • (fun a ↦ u' a * p a) | m𝒴.comap T] x =
        μ[r * B + (h ^ 2 / 4) • (fun a ↦ u' a ^ 2 * p a) | m𝒴.comap T] x := by rw [h_alg]
    rw [hl1, Pi.sub_apply, hl2, Pi.sub_apply, hl3, Pi.smul_apply, smul_eq_mul, ← hpB, ← hqB,
      ← huv, hr1, Pi.add_apply, hr2, Pi.smul_apply, smul_eq_mul] at hEq
    change (qBar x - pBar x) - h * (v' (T x) * pBar x) = μ[fun a ↦ r a * B a | m𝒴.comap T] x +
      (h ^ 2 / 4) * μ[fun a ↦ u' a ^ 2 * p a | m𝒴.comap T] x at hEq; linarith
  have h_u2_cond_le : ∀ᵐ x ∂μ,
      μ[fun a ↦ u' a ^ 2 * p a | m𝒴.comap T] x ≤ (n : ℝ) ^ 2 * pBar x := by
    filter_upwards [condExp_mono (m := m𝒴.comap T) h_u2_prod_int (hp_int.smul ((n : ℝ) ^ 2))
        (ae_of_all _ fun a ↦ mul_le_mul_of_nonneg_right (sq_abs (u' a) ▸
          pow_le_pow_left₀ (abs_nonneg _) (hu'_bdd a) 2) ENNReal.toReal_nonneg),
      (condExp_smul ((n : ℝ) ^ 2) p (m𝒴.comap T) : _), hpBar_cond] with x h1 h2 h3
    change _ ≤ μ[((n : ℝ) ^ 2) • p | m𝒴.comap T] x at h1
    rw [h2, Pi.smul_apply, smul_eq_mul, ← h3] at h1; exact h1
  have h_B2_cond_le : ∀ᵐ x ∂μ, μ[fun a ↦ B a ^ 2 | m𝒴.comap T] x ≤ 4 * (qBar x + pBar x) := by
    filter_upwards [condExp_mono (m := m𝒴.comap T) hB_memLp.integrable_sq
      ((hq_int.add hp_int).smul (4 : ℝ)) (ae_of_all _ hB_le),
      (condExp_smul (4 : ℝ) (q + p) (m𝒴.comap T) : _),
      condExp_add hq_int hp_int (m𝒴.comap T), hqBar_cond, hpBar_cond] with x h1 h2 h3 hqB hpB
    change _ ≤ μ[(4 : ℝ) • (q + p) | m𝒴.comap T] x at h1
    rw [h2, Pi.smul_apply, h3, Pi.add_apply, smul_eq_mul, ← hqB, ← hpB] at h1; exact h1
  have h_pt_sq : ∀ᵐ x ∂μ, D x ^ 2 ≤
      32 * μ[fun a ↦ r a ^ 2 | m𝒴.comap T] x + (8 / 9 : ℝ) * h ^ 4 * (n : ℝ) ^ 4 * pBar x := by
    filter_upwards [h_rB_cond, condExp_nonneg (m := m𝒴.comap T) (ae_of_all _ fun _ ↦
        mul_nonneg (sq_nonneg _) ENNReal.toReal_nonneg), h_u2_cond_le, h_B2_cond_le,
      condExp_nonneg (m := m𝒴.comap T) (ae_of_all _ fun a ↦ sq_nonneg (r a)),
      condExp_mul_sq_le (m := m𝒴.comap T) hr_memLp hB_memLp] with
      x hrB hu2_nn hu2_le hB2_le hr2_nn hcs
    change (0 : ℝ) ≤ μ[fun a ↦ u' a ^ 2 * p a | m𝒴.comap T] x at hu2_nn
    change (0 : ℝ) ≤ μ[fun a ↦ r a ^ 2 | m𝒴.comap T] x at hr2_nn
    set R1 := √(μ[fun a ↦ r a ^ 2 | m𝒴.comap T] x)
    have hR1_sq : R1 ^ 2 = μ[fun a ↦ r a ^ 2 | m𝒴.comap T] x := Real.sq_sqrt hr2_nn
    have hcs_abs : |μ[fun a ↦ r a * B a | m𝒴.comap T] x| ≤ 2 * R1 * (√(qBar x) + √(pBar x)) := by
      rw [← abs_of_nonneg (show 0 ≤ 2 * R1 * (√(qBar x) + √(pBar x)) by positivity)]
      refine sq_le_sq.mp ((hcs.trans (mul_le_mul_of_nonneg_left hB2_le hr2_nn)).trans ?_)
      have : 0 ≤ R1 ^ 2 * (√(qBar x) * √(pBar x)) := by positivity
      have hsq_q := Real.sq_sqrt (x := qBar x) ENNReal.toReal_nonneg
      have hsq_p := Real.sq_sqrt (x := pBar x) ENNReal.toReal_nonneg
      nlinarith [hR1_sq]
    have hDS : D x * (√(qBar x) + √(pBar x) + (h / 2) * v' (T x) * √(pBar x)) =
        μ[fun a ↦ r a * B a | m𝒴.comap T] x +
          (h ^ 2 / 4) * (μ[fun a ↦ u' a ^ 2 * p a | m𝒴.comap T] x - v' (T x) ^ 2 * pBar x) := by
      have h1 : D x * (√(qBar x) + √(pBar x) + (h / 2) * v' (T x) * √(pBar x)) =
          √(qBar x) ^ 2 - √(pBar x) ^ 2 - h * v' (T x) * √(pBar x) ^ 2 -
            (h ^ 2 / 4) * v' (T x) ^ 2 * √(pBar x) ^ 2 := by dsimp [D]; ring
      rw [h1, Real.sq_sqrt ENNReal.toReal_nonneg, Real.sq_sqrt ENNReal.toReal_nonneg, hrB]; ring
    have h_half_vx : |(h / 2) * v' (T x)| ≤ 1 / 4 := by
      rw [abs_mul, abs_div, abs_two]; nlinarith [hv'_bdd (T x), hhn, abs_nonneg h]
    simpa only [D, Real.sq_sqrt hr2_nn] using dqm_pointwise_bound (pB := pBar x) (qB := qBar x)
      ENNReal.toReal_nonneg ENNReal.toReal_nonneg (Real.sqrt_nonneg _) hu2_nn hu2_le
      (hv'_bdd (T x)) h_half_vx hcs_abs hDS
  have hD_sq_int : Integrable (fun x ↦ D x ^ 2) μ := by
    refine (integrable_map_measure hD₀_meas.aestronglyMeasurable hT.aemeasurable).mp ?_
    rw [hμ_map]; refine (MeasureTheory.integrable_dqmIntegrand (P₀.map T) (Q.map T) h v).congr'
      hD₀_meas.aestronglyMeasurable ?_
    filter_upwards [Measure.ae_rnDeriv_ne_zero_imp_of_ae (P₀.map T + Q.map T) hv'_ae] with y hy
    by_cases hy0 : (P₀.map T).rnDeriv (P₀.map T + Q.map T) y = 0 <;>
      simp [pBar₀, qBar₀, hμ_map, hy0, hy]
  have h_int_le := integral_mono_ae hD_sq_int
    ((integrable_condExp.const_mul 32).add (hpBar_int.const_mul _)) h_pt_sq
  dsimp only [Pi.add_apply] at h_int_le
  rw [integral_add (integrable_condExp.const_mul 32) (hpBar_int.const_mul _), integral_const_mul,
    integral_const_mul, integral_condExp hT.comap_le] at h_int_le
  have hpBar_eval : ∫ x, pBar x ∂μ = 1 :=
    (integral_map hT.aemeasurable hpBar₀_meas.aestronglyMeasurable).symm.trans
      ((Measure.integral_toReal_rnDeriv hP_map_μ).trans probReal_univ)
  rwa [← h_dqm_map, ← h_dqm_orig, hpBar_eval, mul_one] at h_int_le

private lemma tendsto_nhdsWithin_zero_of_continuous {f : ℝ → ℝ} (hc : Continuous f)
    (h0 : f 0 = 0) : Tendsto f (𝓝[≠] 0) (𝓝 0) :=
  (h0 ▸ hc.tendsto 0).mono_left nhdsWithin_le_nhds

private lemma tendsto_dqmRemainderSq_map {Ω 𝒴 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒴]
    {P₀ : Measure Ω} [IsProbabilityMeasure P₀] {Q : ℝ → Measure Ω}
    (hQ : ∀ᶠ h in 𝓝 (0 : ℝ), IsProbabilityMeasure (Q h)) {u : Lp ℝ 2 P₀}
    (hlim : Tendsto (fun h ↦ h⁻¹ ^ 2 * MeasureTheory.dqmRemainderSq P₀ (Q h) h u)
      (𝓝[≠] 0) (𝓝 0)) {T : Ω → 𝒴} (hT : Measurable T) :
    Tendsto (fun h ↦ h⁻¹ ^ 2 * MeasureTheory.dqmRemainderSq (P₀.map T) ((Q h).map T) h
      (scoreMapOp P₀ T hT u)) (𝓝[≠] 0) (𝓝 0) := by
  let v := scoreMapOp P₀ T hT u; rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨n, hn⟩ := ((tendsto_norm_sub_truncLp_zero u).eventually
    (gt_mem_nhds (by positivity : 0 < ε / (3 * 33)))).exists
  let u_n := truncLp u n; let t_n := u - u_n
  let v_n := scoreMapOp P₀ T hT u_n; let w_n := scoreMapOp P₀ T hT t_n
  change ‖t_n‖ ^ 2 < ε / (3 * 33) at hn
  have hv_split : v = v_n + w_n := by dsimp [v, v_n, w_n]; rw [← map_add, add_sub_cancel]
  have hwn_le : ‖w_n‖ ^ 2 ≤ ‖t_n‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_scoreMapOp_le P₀ hT t_n) 2
  have h_dqm_lim : ∀ᶠ h in 𝓝[≠] (0 : ℝ),
      128 * (h⁻¹ ^ 2 * MeasureTheory.dqmRemainderSq P₀ (Q h) h u) < ε / 3 :=
    (show Tendsto (fun h ↦ 128 * (h⁻¹ ^ 2 * MeasureTheory.dqmRemainderSq P₀ (Q h) h u))
        (𝓝[≠] 0) (𝓝 0) by simpa only [mul_zero] using hlim.const_mul 128).eventually
      (gt_mem_nhds (by positivity))
  have h_abs_lim : ∀ᶠ h in 𝓝[≠] (0 : ℝ), |h| * (n : ℝ) ≤ 1 / 2 :=
    ((tendsto_nhdsWithin_zero_of_continuous (by fun_prop) (by simp)).eventually
      (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).mono fun _ h ↦ h.le
  have h_poly_lim : ∀ᶠ h in 𝓝[≠] (0 : ℝ), (16 / 9 : ℝ) * h ^ 2 * (n : ℝ) ^ 4 < ε / 3 :=
    (tendsto_nhdsWithin_zero_of_continuous (by fun_prop) (by simp)).eventually
      (gt_mem_nhds (by positivity))
  filter_upwards [nhdsWithin_le_nhds hQ, self_mem_nhdsWithin,
    h_dqm_lim, h_abs_lim, h_poly_lim] with h hh_prob hh_ne h_dqm h_abs h_poly
  have : IsProbabilityMeasure (Q h) := hh_prob; have hh0 : h ≠ 0 := hh_ne
  have h1 : MeasureTheory.dqmRemainderSq (P₀.map T) ((Q h).map T) h v ≤
      2 * MeasureTheory.dqmRemainderSq (P₀.map T) ((Q h).map T) h v_n +
        2 * ((h / 2) ^ 2 * ‖w_n‖ ^ 2) :=
    hv_split ▸ dqmRemainderSq_add_le (P₀.map T) ((Q h).map T) h v_n w_n
  have hu_n_ae : (u_n : Ω → ℝ) =ᵐ[P₀] fun x ↦ truncReal n (u x) := MemLp.coeFn_toLp _
  have h2 : MeasureTheory.dqmRemainderSq (P₀.map T) ((Q h).map T) h v_n ≤
      32 * MeasureTheory.dqmRemainderSq P₀ (Q h) h u_n + (8 / 9 : ℝ) * h ^ 4 * (n : ℝ) ^ 4 :=
    dqmRemainderSq_map_le_of_bdd P₀ (Q h) hT
      (hu_n_ae.mono fun x hx ↦ by rw [hx]; exact abs_truncReal_le n (u x)) h_abs
  have h3 : MeasureTheory.dqmRemainderSq P₀ (Q h) h u_n ≤
      2 * MeasureTheory.dqmRemainderSq P₀ (Q h) h u + 2 * ((h / 2) ^ 2 * ‖t_n‖ ^ 2) := by
    simpa only [sub_eq_add_neg, norm_neg, show u_n = u - t_n by dsimp [t_n]; abel] using
      dqmRemainderSq_add_le P₀ (Q h) h u (-t_n)
  have hh2 : h⁻¹ ^ 2 * (h / 2) ^ 2 = 1 / 4 := by field_simp [hh0]; norm_num
  have hh4 : h⁻¹ ^ 2 * h ^ 4 = h ^ 2 := by field_simp [hh0]
  have h_step : h⁻¹ ^ 2 * MeasureTheory.dqmRemainderSq (P₀.map T) ((Q h).map T) h v ≤
      128 * (h⁻¹ ^ 2 * MeasureTheory.dqmRemainderSq P₀ (Q h) h u) +
        (128 * (1 / 4) * ‖t_n‖ ^ 2 + 2 * (1 / 4) * ‖w_n‖ ^ 2) +
        (16 / 9 : ℝ) * h ^ 2 * (n : ℝ) ^ 4 := by
    calc _ ≤ h⁻¹ ^ 2 * (2 * (32 * (2 * MeasureTheory.dqmRemainderSq P₀ (Q h) h u +
          2 * ((h / 2) ^ 2 * ‖t_n‖ ^ 2)) + (8 / 9 : ℝ) * h ^ 4 * (n : ℝ) ^ 4) +
          2 * ((h / 2) ^ 2 * ‖w_n‖ ^ 2)) := by gcongr; linarith
      _ = 128 * (h⁻¹ ^ 2 * MeasureTheory.dqmRemainderSq P₀ (Q h) h u) +
          (128 * (h⁻¹ ^ 2 * (h / 2) ^ 2) * ‖t_n‖ ^ 2 + 2 * (h⁻¹ ^ 2 * (h / 2) ^ 2) * ‖w_n‖ ^ 2) +
          (16 / 9 : ℝ) * (h⁻¹ ^ 2 * h ^ 4) * (n : ℝ) ^ 4 := by ring
      _ = _ := by rw [hh2, hh4]
  rw [Real.dist_eq, sub_zero, abs_of_nonneg
    (mul_nonneg (sq_nonneg _) (MeasureTheory.dqmRemainderSq_nonneg _ _ _ _))]
  linarith [hn, hwn_le, sq_nonneg ‖t_n‖]

end DQMMapHelpers

/-! ### Preservation of DQM Scores under Maps, Composition Products, and Markov Kernels -/

section HasScoreAtTransport

variable {Ω 𝒴 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒴]

/-- If `P` admits score `u` at `θ`, then `t ↦ (P t).map T` admits score
`scoreMapOp (P θ) T hT u` at `θ`. -/
theorem HasScoreAt.map {P : ℝ → Measure Ω} {θ : ℝ} {u : Lp ℝ 2 (P θ)}
    (hP : HasScoreAt P θ u) {T : Ω → 𝒴} (hT : Measurable T) :
    HasScoreAt (fun t ↦ (P t).map T) θ (scoreMapOp (P θ) T hT u) :=
  have := hP.isProbabilityMeasure
  ⟨⟨by rw [Measure.map_apply hT MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩,
    hP.eventually_isProbabilityMeasure.mono fun _ hh ↦
      ⟨by rw [Measure.map_apply hT MeasurableSet.univ, Set.preimage_univ, hh.measure_univ]⟩,
    tendsto_dqmRemainderSq_map hP.eventually_isProbabilityMeasure hP.tendsto_dqmRemainderSq hT⟩

/-- Existence of a quadratic-mean score for `t ↦ (P t).map T`. -/
theorem HasScoreAt.exists_map {P : ℝ → Measure Ω} {θ : ℝ} {u : Lp ℝ 2 (P θ)}
    (hP : HasScoreAt P θ u) {T : Ω → 𝒴} (hT : Measurable T) :
    ∃ v : Lp ℝ 2 ((P θ).map T), HasScoreAt (fun t ↦ (P t).map T) θ v :=
  ⟨scoreMapOp (P θ) T hT u, hP.map hT⟩

/-- Any score of `t ↦ (P t).map T` at `θ` equals `scoreMapOp (P θ) T hT u`. -/
theorem HasScoreAt.score_map_eq {P : ℝ → Measure Ω} {θ : ℝ} {u : Lp ℝ 2 (P θ)}
    (hP : HasScoreAt P θ u) {T : Ω → 𝒴} (hT : Measurable T) {v : Lp ℝ 2 ((P θ).map T)}
    (hQ : HasScoreAt (fun t ↦ (P t).map T) θ v) : v = scoreMapOp (P θ) T hT u :=
  hQ.unique (hP.map hT)

/-- Pushforward preserves finiteness of Fisher information. -/
theorem HasScoreAt.fisherInfo_map_ne_top {P : ℝ → Measure Ω} {θ : ℝ} {u : Lp ℝ 2 (P θ)}
    (hP : HasScoreAt P θ u) {T : Ω → 𝒴} (hT : Measurable T) :
    fisherInfo (fun t ↦ (P t).map T) θ ≠ ∞ := (hP.map hT).fisherInfo_ne_top

/-- Exact Fisher information formula under a measurable map `T`. -/
theorem HasScoreAt.toReal_fisherInfo_map {P : ℝ → Measure Ω} {θ : ℝ} {u : Lp ℝ 2 (P θ)}
    (hP : HasScoreAt P θ u) {T : Ω → 𝒴} (hT : Measurable T) :
    (fisherInfo (fun t ↦ (P t).map T) θ).toReal = ‖scoreMapOp (P θ) T hT u‖ ^ 2 :=
  (hP.map hT).toReal_fisherInfo

/-- Exact quadratic-mean remainder invariance under composition product with a Markov kernel. -/
theorem dqmRemainderSq_compProd {P₀ Q : Measure Ω} [IsProbabilityMeasure P₀]
    [IsProbabilityMeasure Q] (κ : Kernel Ω 𝒴) [IsMarkovKernel κ] (h : ℝ) (u : Lp ℝ 2 P₀) :
    MeasureTheory.dqmRemainderSq (P₀ ⊗ₘ κ) (Q ⊗ₘ κ) h (scoreCompProdOp P₀ κ u) =
      MeasureTheory.dqmRemainderSq P₀ Q h u := by
  let μ := P₀ + Q
  let F : Ω → ℝ := fun x ↦ (√((Q.rnDeriv μ x).toReal) - √((P₀.rnDeriv μ x).toReal) -
    (h / 2) * u x * √((P₀.rnDeriv μ x).toReal)) ^ 2
  have hF_meas : Measurable F := (((Measure.measurable_rnDeriv Q μ).ennreal_toReal.sqrt.sub
    (Measure.measurable_rnDeriv P₀ μ).ennreal_toReal.sqrt).sub ((measurable_const.mul
      u.val.measurable).mul (Measure.measurable_rnDeriv P₀ μ).ennreal_toReal.sqrt)).pow_const 2
  rw [MeasureTheory.dqmRemainderSq_def, MeasureTheory.dqmRemainderSq_def]
  have h_eq1 : ∫ p, (√(((Q ⊗ₘ κ).rnDeriv ((P₀ ⊗ₘ κ) + (Q ⊗ₘ κ)) p).toReal) -
      √(((P₀ ⊗ₘ κ).rnDeriv ((P₀ ⊗ₘ κ) + (Q ⊗ₘ κ)) p).toReal) - (h / 2) *
        scoreCompProdOp P₀ κ u p * √(((P₀ ⊗ₘ κ).rnDeriv ((P₀ ⊗ₘ κ) + (Q ⊗ₘ κ)) p).toReal)) ^ 2
      ∂((P₀ ⊗ₘ κ) + (Q ⊗ₘ κ)) = ∫ p, F p.1 ∂(μ ⊗ₘ κ) := by
    rw [← Measure.compProd_add_left P₀ Q κ]; refine integral_congr_ae ?_
    filter_upwards [ProbabilityTheory.rnDeriv_measure_compProd_left P₀ μ κ,
      ProbabilityTheory.rnDeriv_measure_compProd_left Q μ κ,
      Measure.ae_rnDeriv_ne_zero_imp_of_ae (μ ⊗ₘ κ) (coeFn_scoreCompProdOp P₀ κ u)]
      with p hp hq hw
    dsimp only [F]; rw [hp, hq]
    by_cases h0 : (P₀ ⊗ₘ κ).rnDeriv (μ ⊗ₘ κ) p = 0
    · simp [show P₀.rnDeriv μ p.1 = 0 by rwa [← hp]]
    · rw [hw h0]
  exact h_eq1.trans ((integral_map measurable_fst.aemeasurable
    hF_meas.aestronglyMeasurable).symm.trans
      (by rw [show (μ ⊗ₘ κ).map Prod.fst = μ from Measure.fst_compProd μ κ]))

/-- If `P` admits score `u` at `θ`, then `t ↦ P t ⊗ₘ κ` admits score
`scoreCompProdOp (P θ) κ u` at `θ`. -/
theorem HasScoreAt.compProd {P : ℝ → Measure Ω} {θ : ℝ} [SFinite (P θ)] {u : Lp ℝ 2 (P θ)}
    (hP : HasScoreAt P θ u) (κ : Kernel Ω 𝒴) [IsMarkovKernel κ] :
    HasScoreAt (fun t ↦ P t ⊗ₘ κ) θ (scoreCompProdOp (P θ) κ u) := by
  have := hP.isProbabilityMeasure
  refine ⟨inferInstance, hP.eventually_isProbabilityMeasure.mono fun _ hh ↦ by
    have : IsProbabilityMeasure _ := hh; infer_instance,
    hP.tendsto_dqmRemainderSq.congr'
      ((hP.eventually_isProbabilityMeasure.filter_mono nhdsWithin_le_nhds).mono fun h hh ↦ by
        have : IsProbabilityMeasure (P (θ + h)) := hh; dsimp only; rw [dqmRemainderSq_compProd])⟩

/-- Existence of a quadratic-mean score for `t ↦ P t ⊗ₘ κ`. -/
theorem HasScoreAt.exists_compProd {P : ℝ → Measure Ω} {θ : ℝ} {u : Lp ℝ 2 (P θ)}
    (hP : HasScoreAt P θ u) (κ : Kernel Ω 𝒴) [IsMarkovKernel κ] :
    ∃ w : Lp ℝ 2 (P θ ⊗ₘ κ), HasScoreAt (fun t ↦ P t ⊗ₘ κ) θ w :=
  have := hP.isProbabilityMeasure; ⟨scoreCompProdOp (P θ) κ u, hP.compProd κ⟩

/-- Composition product with a Markov kernel preserves Fisher information exactly. -/
theorem HasScoreAt.fisherInfo_compProd {P : ℝ → Measure Ω} {θ : ℝ} {u : Lp ℝ 2 (P θ)}
    (hP : HasScoreAt P θ u) (κ : Kernel Ω 𝒴) [IsMarkovKernel κ] :
    fisherInfo (fun t ↦ P t ⊗ₘ κ) θ = fisherInfo P θ := by
  have := hP.isProbabilityMeasure
  rw [(hP.compProd κ).fisherInfo_eq, hP.fisherInfo_eq, norm_scoreCompProdOp]

private lemma tendsto_dqmRemainderSq_bind {P₀ : Measure Ω} [IsProbabilityMeasure P₀]
    {Q : ℝ → Measure Ω} (hQ : ∀ᶠ t in 𝓝 (0 : ℝ), IsProbabilityMeasure (Q t))
    {u : Lp ℝ 2 P₀} (hlim : Tendsto (fun t ↦ t⁻¹ ^ 2 * MeasureTheory.dqmRemainderSq P₀ (Q t) t u)
      (𝓝[≠] 0) (𝓝 0)) (κ : Kernel Ω 𝒴) [IsMarkovKernel κ] :
    Tendsto (fun t ↦ t⁻¹ ^ 2 * MeasureTheory.dqmRemainderSq (κ ∘ₘ P₀) (κ ∘ₘ Q t) t
      (scoreBindOp P₀ κ u)) (𝓝[≠] 0) (𝓝 0) := by
  have hθ : (P₀ ⊗ₘ κ).map Prod.snd = κ ∘ₘ P₀ := Measure.snd_compProd P₀ κ
  let v₁ := scoreMapOp (P₀ ⊗ₘ κ) Prod.snd measurable_snd (scoreCompProdOp P₀ κ u)
  let v₂ := scoreBindOp P₀ κ u
  have h_symm : ∀ {μ₁ μ₂ : Measure 𝒴} (h : μ₁ = μ₂) (g : Lp ℝ 2 μ₂),
      ((h.symm ▸ g : Lp ℝ 2 μ₁) : 𝒴 → ℝ) =ᵐ[μ₁] g := by rintro _ _ rfl _; rfl
  have h_inn : ∀ {μ₁ μ₂ : Measure 𝒴} (h : μ₁ = μ₂) (f : Lp ℝ 2 μ₂) (v : Lp ℝ 2 μ₁),
      ⟪f, h ▸ v⟫_ℝ = ⟪h.symm ▸ f, v⟫_ℝ := by rintro _ _ rfl _ _; rfl
  have h_cast : ∀ {μ₁ μ₂ : Measure 𝒴} (h : μ₁ = μ₂) (v : Lp ℝ 2 μ₁),
      (v : 𝒴 → ℝ) =ᵐ[μ₁] (h ▸ v : Lp ℝ 2 μ₂) := by rintro _ _ rfl _; rfl
  have hv_eq : hθ ▸ v₁ = v₂ := ext_inner_left ℝ fun g ↦ by
    have hι : Lp.compMeasurePreservingₗᵢ ℝ Prod.snd ⟨measurable_snd, rfl⟩ (hθ.symm ▸ g) =
        Lp.compMeasurePreservingₗᵢ ℝ Prod.snd ⟨measurable_snd, hθ⟩ g := by
      rw [Lp.ext_iff]
      filter_upwards [Lp.coeFn_compMeasurePreserving (hθ.symm ▸ g) ⟨measurable_snd, rfl⟩,
        Lp.coeFn_compMeasurePreserving g ⟨measurable_snd, hθ⟩,
        ae_of_ae_map measurable_snd.aemeasurable (h_symm hθ g)] with _ h1 h2 h3
      exact h1.trans (h3.trans h2.symm)
    rw [h_inn hθ g v₁, inner_scoreMapOp_right, hι, ← inner_scoreBindOp_right]
  have hv_ae : (v₁ : 𝒴 → ℝ) =ᵐ[(P₀ ⊗ₘ κ).map Prod.snd] v₂ :=
    (h_cast hθ v₁).mono fun _ hy ↦ hy.trans (congrArg (fun z : Lp ℝ 2 _ ↦ z _) hv_eq)
  have h_cp_lim : Tendsto (fun t ↦ t⁻¹ ^ 2 * MeasureTheory.dqmRemainderSq (P₀ ⊗ₘ κ)
      (Q t ⊗ₘ κ) t (scoreCompProdOp P₀ κ u)) (𝓝[≠] 0) (𝓝 0) :=
    hlim.congr' ((hQ.filter_mono nhdsWithin_le_nhds).mono fun t ht ↦ by
      have : IsProbabilityMeasure (Q t) := ht; dsimp only; rw [dqmRemainderSq_compProd])
  refine (tendsto_dqmRemainderSq_map (hQ.mono fun _ ht ↦ by
    have : IsProbabilityMeasure _ := ht; exact inferInstance) h_cp_lim measurable_snd).congr' ?_
  filter_upwards [nhdsWithin_le_nhds hQ] with t ht
  have : IsProbabilityMeasure (Q t) := ht
  have hcongr : ∀ {P₁ P₂ Q' : Measure 𝒴} [IsFiniteMeasure P₁] [IsFiniteMeasure Q'] (hP : P₁ = P₂)
      (r : ℝ) {w₁ : Lp ℝ 2 P₁} {w₂ : Lp ℝ 2 P₂}, (w₁ : 𝒴 → ℝ) =ᵐ[P₁] w₂ →
      MeasureTheory.dqmRemainderSq P₁ Q' r w₁ = MeasureTheory.dqmRemainderSq P₂ Q' r w₂ := by
    rintro P₁ _ Q' _ _ rfl r w₁ w₂ hw
    rw [MeasureTheory.dqmRemainderSq_def, MeasureTheory.dqmRemainderSq_def]
    exact integral_congr_ae ((Measure.ae_rnDeriv_ne_zero_imp_of_ae (P₁ + Q') hw).mono fun y hy ↦
      by by_cases hy0 : P₁.rnDeriv (P₁ + Q') y = 0 <;> simp [hy0, hy])
  rw [hcongr hθ t hv_ae,
    show Measure.map Prod.snd (Q t ⊗ₘ κ) = κ ∘ₘ Q t from Measure.snd_compProd (Q t) κ]

/-- If `P` admits score `u` at `θ` and `κ : Kernel Ω 𝒴` is a Markov kernel, then
`t ↦ κ ∘ₘ P t` admits score `scoreBindOp (P θ) κ u` at `θ`. -/
theorem HasScoreAt.bind {P : ℝ → Measure Ω} {θ : ℝ} [SFinite (P θ)] {u : Lp ℝ 2 (P θ)}
    (hP : HasScoreAt P θ u) (κ : Kernel Ω 𝒴) [IsMarkovKernel κ] :
    HasScoreAt (fun t ↦ κ ∘ₘ P t) θ (scoreBindOp (P θ) κ u) :=
  have := hP.isProbabilityMeasure
  ⟨inferInstance, hP.eventually_isProbabilityMeasure.mono fun _ hh ↦ by
    have : IsProbabilityMeasure _ := hh; infer_instance,
    tendsto_dqmRemainderSq_bind hP.eventually_isProbabilityMeasure hP.tendsto_dqmRemainderSq κ⟩

/-- Existence of a quadratic-mean score for `t ↦ κ ∘ₘ P t`. -/
theorem HasScoreAt.exists_bind {P : ℝ → Measure Ω} {θ : ℝ} {u : Lp ℝ 2 (P θ)}
    (hP : HasScoreAt P θ u) (κ : Kernel Ω 𝒴) [IsMarkovKernel κ] :
    ∃ v : Lp ℝ 2 (κ ∘ₘ P θ), HasScoreAt (fun t ↦ κ ∘ₘ P t) θ v :=
  have := hP.isProbabilityMeasure; ⟨scoreBindOp (P θ) κ u, hP.bind κ⟩

/-- Any score of `t ↦ κ ∘ₘ P t` at `θ` equals `scoreBindOp (P θ) κ u`. -/
theorem HasScoreAt.score_bind_eq {P : ℝ → Measure Ω} {θ : ℝ} [SFinite (P θ)] {u : Lp ℝ 2 (P θ)}
    (hP : HasScoreAt P θ u) (κ : Kernel Ω 𝒴) [IsMarkovKernel κ] {v : Lp ℝ 2 (κ ∘ₘ P θ)}
    (hQ : HasScoreAt (fun t ↦ κ ∘ₘ P t) θ v) : v = scoreBindOp (P θ) κ u := hQ.unique (hP.bind κ)

/-- Markov-kernel pushforward preserves finiteness of Fisher information. -/
theorem HasScoreAt.fisherInfo_bind_ne_top {P : ℝ → Measure Ω} {θ : ℝ} {u : Lp ℝ 2 (P θ)}
    (hP : HasScoreAt P θ u) (κ : Kernel Ω 𝒴) [IsMarkovKernel κ] :
    fisherInfo (fun t ↦ κ ∘ₘ P t) θ ≠ ∞ :=
  (hP.exists_bind κ).elim fun _ hv ↦ hv.fisherInfo_ne_top

/-- Exact Fisher information formula under a Markov kernel `κ`. -/
theorem HasScoreAt.toReal_fisherInfo_bind {P : ℝ → Measure Ω} {θ : ℝ} [SFinite (P θ)]
    {u : Lp ℝ 2 (P θ)} (hP : HasScoreAt P θ u) (κ : Kernel Ω 𝒴) [IsMarkovKernel κ] :
    (fisherInfo (fun t ↦ κ ∘ₘ P t) θ).toReal = ‖scoreBindOp (P θ) κ u‖ ^ 2 :=
  (hP.bind κ).toReal_fisherInfo

end HasScoreAtTransport

/-! ### Exact Fisher Loss and Adjoint Identities for Markov Kernels -/

section MarkovKernelFisherLoss

variable {Ω 𝒴 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒴]

/-- Adjoint score projection identity for any quadratic-mean score `v` of `t ↦ κ ∘ₘ P t`. -/
theorem HasScoreAt.integral_mul_score_bind {P : ℝ → Measure Ω} {θ : ℝ} {u : Lp ℝ 2 (P θ)}
    (hP : HasScoreAt P θ u) (κ : Kernel Ω 𝒴) [IsMarkovKernel κ] {v : Lp ℝ 2 (κ ∘ₘ P θ)}
    (hQ : HasScoreAt (fun t ↦ κ ∘ₘ P t) θ v) (g : Lp ℝ 2 (κ ∘ₘ P θ)) :
    ∫ y, g y * v y ∂(κ ∘ₘ P θ) = ∫ x, (∫ y, g y ∂(κ x)) * u x ∂(P θ) := by
  have := hP.isProbabilityMeasure
  rw [hP.score_bind_eq κ hQ]; exact integral_mul_scoreBindOp _ κ g u

/-- Indicator specialization of `HasScoreAt.integral_mul_score_bind`. -/
theorem HasScoreAt.setIntegral_score_bind {P : ℝ → Measure Ω} {θ : ℝ} {u : Lp ℝ 2 (P θ)}
    (hP : HasScoreAt P θ u) (κ : Kernel Ω 𝒴) [IsMarkovKernel κ] {v : Lp ℝ 2 (κ ∘ₘ P θ)}
    (hQ : HasScoreAt (fun t ↦ κ ∘ₘ P t) θ v) {A : Set 𝒴} (hA : MeasurableSet A) :
    ∫ y in A, v y ∂(κ ∘ₘ P θ) = ∫ x, (κ x).real A * u x ∂(P θ) := by
  have := hP.isProbabilityMeasure; have := hQ.isProbabilityMeasure
  let g : Lp ℝ 2 (κ ∘ₘ P θ) := indicatorConstLp 2 hA (measure_ne_top (κ ∘ₘ P θ) A) (1 : ℝ)
  have hrhs : ∫ x, (κ x).real A * u x ∂(P θ) = ∫ x, (∫ y, g y ∂(κ x)) * u x ∂(P θ) :=
    integral_congr_ae ((Measure.ae_ae_of_ae_comp indicatorConstLp_coeFn).mono fun x hx ↦ by
      dsimp only; rw [(integral_congr_ae hx).trans
        (by rw [integral_indicator hA, setIntegral_const, smul_eq_mul, mul_one])])
  exact (integral_indicatorConstLp_one_mul hA (measure_ne_top _ A) _).symm.trans
    ((hP.integral_mul_score_bind κ hQ g).trans hrhs.symm)

/-- Integral Fisher information loss decomposition under a Markov kernel `κ`. -/
theorem HasScoreAt.integral_sq_eq_add_integral_sq_bind {P : ℝ → Measure Ω} {θ : ℝ}
    {u : Lp ℝ 2 (P θ)} (hP : HasScoreAt P θ u) (κ : Kernel Ω 𝒴) [IsMarkovKernel κ]
    {v : Lp ℝ 2 (κ ∘ₘ P θ)} (hQ : HasScoreAt (fun t ↦ κ ∘ₘ P t) θ v) :
    ∫ x, u x ^ 2 ∂(P θ) = (∫ y, v y ^ 2 ∂(κ ∘ₘ P θ)) +
      ∫ p : Ω × 𝒴, (u p.1 - v p.2) ^ 2 ∂(P θ ⊗ₘ κ) := by
  have := hP.isProbabilityMeasure
  rw [hP.score_bind_eq κ hQ]; exact integral_sq_eq_add_integral_sq_scoreBindOp (P θ) κ u

/-- `L²`-norm Fisher information loss decomposition under a Markov kernel `κ`. -/
theorem HasScoreAt.norm_sq_eq_add_norm_sq_bind {P : ℝ → Measure Ω} {θ : ℝ} [SFinite (P θ)]
    {u : Lp ℝ 2 (P θ)} (hP : HasScoreAt P θ u) (κ : Kernel Ω 𝒴) [IsMarkovKernel κ]
    {v : Lp ℝ 2 (κ ∘ₘ P θ)} (hQ : HasScoreAt (fun t ↦ κ ∘ₘ P t) θ v) :
    ‖u‖ ^ 2 = ‖v‖ ^ 2 + ‖scoreCompProdOp (P θ) κ u - Lp.compMeasurePreserving Prod.snd
      ⟨measurable_snd, Measure.snd_compProd (P θ) κ⟩ v‖ ^ 2 := by
  rw [hP.score_bind_eq κ hQ]; exact norm_sq_eq_add_norm_sq_scoreBindOp (P θ) κ u

/-- Exact Fisher information loss decomposition for `(fisherInfo P θ).toReal`. -/
theorem HasScoreAt.toReal_fisherInfo_eq_add_integral_sq_bind {P : ℝ → Measure Ω} {θ : ℝ}
    {u : Lp ℝ 2 (P θ)} (hP : HasScoreAt P θ u) (κ : Kernel Ω 𝒴) [IsMarkovKernel κ]
    {v : Lp ℝ 2 (κ ∘ₘ P θ)} (hQ : HasScoreAt (fun t ↦ κ ∘ₘ P t) θ v) :
    (fisherInfo P θ).toReal = (fisherInfo (fun t ↦ κ ∘ₘ P t) θ).toReal +
      ∫ p : Ω × 𝒴, (u p.1 - v p.2) ^ 2 ∂(P θ ⊗ₘ κ) := by
  rw [hP.toReal_fisherInfo_eq_integral_sq, hQ.toReal_fisherInfo_eq_integral_sq]
  exact hP.integral_sq_eq_add_integral_sq_bind κ hQ

/-- Equality characterization in the Markov-kernel data processing inequality. -/
theorem HasScoreAt.fisherInfo_bind_eq_iff {P : ℝ → Measure Ω} {θ : ℝ} {u : Lp ℝ 2 (P θ)}
    (hP : HasScoreAt P θ u) (κ : Kernel Ω 𝒴) [IsMarkovKernel κ] {v : Lp ℝ 2 (κ ∘ₘ P θ)}
    (hQ : HasScoreAt (fun t ↦ κ ∘ₘ P t) θ v) :
    fisherInfo (fun t ↦ κ ∘ₘ P t) θ = fisherInfo P θ ↔
      (fun p : Ω × 𝒴 ↦ u p.1) =ᵐ[P θ ⊗ₘ κ] fun p ↦ v p.2 := by
  have := hP.isProbabilityMeasure
  let hmp : MeasurePreserving Prod.snd (P θ ⊗ₘ κ) (κ ∘ₘ P θ) :=
    ⟨measurable_snd, Measure.snd_compProd (P θ) κ⟩
  let w₁ := scoreCompProdOp (P θ) κ u; let w₂ := Lp.compMeasurePreserving Prod.snd hmp v
  rw [hQ.fisherInfo_eq, hP.fisherInfo_eq,
    ENNReal.ofReal_eq_ofReal_iff (sq_nonneg _) (sq_nonneg _), hP.norm_sq_eq_add_norm_sq_bind κ hQ,
    show (‖v‖ ^ 2 = ‖v‖ ^ 2 + ‖w₁ - w₂‖ ^ 2 ↔ w₁ = w₂) from
      ⟨fun h ↦ sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))),
        fun h ↦ by rw [h]; simp⟩, Lp.ext_iff]
  constructor <;> intro h <;> filter_upwards [coeFn_scoreCompProdOp (P θ) κ u, h,
    Lp.coeFn_compMeasurePreserving v hmp] with _ h1 h12 h2
  · exact h1.symm.trans (h12.trans h2)
  · exact h1.trans (h12.trans h2.symm)

end MarkovKernelFisherLoss

/-! ### Dominated Radon-Nikodym Score Formula for Markov Kernels -/

section MarkovKernelRadonNikodym

variable {Ω 𝒴 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒴]

private lemma integrable_of_lintegral_ofReal_lt_top {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : α → ℝ} (hf_meas : Measurable f) (hf_nn : ∀ x, 0 ≤ f x)
    (hf_fin : ∫⁻ x, ENNReal.ofReal (f x) ∂μ < ⊤) : Integrable f μ :=
  ⟨hf_meas.aestronglyMeasurable, by
    rw [hasFiniteIntegral_iff_eNorm]
    simpa only [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hf_nn _)] using hf_fin⟩

private lemma setIntegral_withDensity_ofReal {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {f : α → ℝ} (hf_meas : Measurable f) (hf_nn : ∀ x, 0 ≤ f x) {A : Set α}
    (hA : MeasurableSet A) (g : α → ℝ) :
    ∫ x in A, g x ∂(μ.withDensity (fun x ↦ ENNReal.ofReal (f x))) = ∫ x in A, f x * g x ∂μ :=
  (setIntegral_withDensity_eq_setIntegral_toReal_smul (f := fun x ↦ ENNReal.ofReal (f x))
    hf_meas.ennreal_ofReal (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top) g hA).trans
    (setIntegral_congr_ae hA (ae_of_all _ fun x _ ↦ by
      rw [smul_eq_mul, ENNReal.toReal_ofReal (hf_nn x)]))

/-- Marginal density formula for Markov kernels with respect to an `SFinite` reference measure. -/
theorem bind_eq_withDensity_integral {μ : Measure Ω} [IsFiniteMeasure μ] {ν₀ : Measure 𝒴}
    [SFinite ν₀] (κ : Kernel Ω 𝒴) [IsMarkovKernel κ] {q : Ω → 𝒴 → ℝ}
    (hq_meas : Measurable (Function.uncurry q)) (hq_nn : ∀ x y, 0 ≤ q x y)
    (hκ : ∀ x, κ x = ν₀.withDensity (fun y ↦ ENNReal.ofReal (q x y))) :
    κ ∘ₘ μ = ν₀.withDensity (fun y ↦ ENNReal.ofReal (∫ x, q x y ∂μ)) := by
  have h_lin : κ ∘ₘ μ = ν₀.withDensity (fun y ↦ ∫⁻ x, ENNReal.ofReal (q x y) ∂μ) := by
    ext s hs; rw [Measure.bind_apply hs κ.aemeasurable, withDensity_apply _ hs]
    simp_rw [hκ, withDensity_apply _ hs]
    exact lintegral_lintegral_swap (μ := μ) (ν := ν₀.restrict s)
      hq_meas.ennreal_ofReal.aemeasurable
  have h_tot : ∫⁻ y, (∫⁻ x, ENNReal.ofReal (q x y) ∂μ) ∂ν₀ < ⊤ := by
    rw [show ∫⁻ y, (∫⁻ x, ENNReal.ofReal (q x y) ∂μ) ∂ν₀ = (κ ∘ₘ μ) Set.univ by
      rw [h_lin, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]]
    exact measure_lt_top (κ ∘ₘ μ) Set.univ
  exact h_lin.trans (withDensity_congr_ae
    ((ae_lt_top (hq_meas.ennreal_ofReal.lintegral_prod_left' (μ := μ)) h_tot.ne).mono
      fun y hy ↦ (ofReal_integral_eq_lintegral_ofReal (integrable_of_lintegral_ofReal_lt_top
        (hq_meas.comp measurable_prodMk_right) (fun x ↦ hq_nn x y) hy)
        (ae_of_all _ fun x ↦ hq_nn x y)).symm))

/-- Radon-Nikodym derivative formula for `κ ∘ₘ μ` under a `σ`-finite reference measure `ν₀`. -/
theorem toReal_rnDeriv_bind_eq_integral {μ : Measure Ω} [IsFiniteMeasure μ] {ν₀ : Measure 𝒴}
    [SigmaFinite ν₀] (κ : Kernel Ω 𝒴) [IsMarkovKernel κ] {q : Ω → 𝒴 → ℝ}
    (hq_meas : Measurable (Function.uncurry q)) (hq_nn : ∀ x y, 0 ≤ q x y)
    (hκ : ∀ x, κ x = ν₀.withDensity (fun y ↦ ENNReal.ofReal (q x y))) :
    (fun y ↦ ((κ ∘ₘ μ).rnDeriv ν₀ y).toReal) =ᵐ[ν₀] fun y ↦ ∫ x, q x y ∂μ := by
  have hp_meas : Measurable (fun y ↦ ∫ x, q x y ∂μ) :=
    (hq_meas.stronglyMeasurable.integral_prod_left' (μ := μ)).measurable
  rw [bind_eq_withDensity_integral κ hq_meas hq_nn hκ]
  filter_upwards [Measure.rnDeriv_withDensity ν₀ hp_meas.ennreal_ofReal] with y hy
  rw [hy, ENNReal.toReal_ofReal (integral_nonneg fun x ↦ hq_nn x y)]

/-- Dominated Radon-Nikodym score identity for Markov kernels given by conditional densities. -/
theorem HasScoreAt.ae_mul_score_bind_eq_integral_of_withDensity {P : ℝ → Measure Ω} {θ : ℝ}
    {u : Lp ℝ 2 (P θ)} (hP : HasScoreAt P θ u) (κ : Kernel Ω 𝒴) [IsMarkovKernel κ]
    {v : Lp ℝ 2 (κ ∘ₘ P θ)} (hQ : HasScoreAt (fun t ↦ κ ∘ₘ P t) θ v)
    {ν₀ : Measure 𝒴} [SFinite ν₀] {q : Ω → 𝒴 → ℝ}
    (hq_meas : Measurable (Function.uncurry q)) (hq_nn : ∀ x y, 0 ≤ q x y)
    (hκ : ∀ x, κ x = ν₀.withDensity (fun y ↦ ENNReal.ofReal (q x y))) :
    ∀ᵐ y ∂ν₀, (∫ x, q x y ∂(P θ)) * v y = ∫ x, u x * q x y ∂(P θ) := by
  have := hP.isProbabilityMeasure; have := hQ.isProbabilityMeasure
  let pTilde : 𝒴 → ℝ := fun y ↦ ∫ x, q x y ∂(P θ)
  have hpTilde_meas : Measurable pTilde :=
    (hq_meas.stronglyMeasurable.integral_prod_left' (μ := P θ)).measurable
  have hbind : κ ∘ₘ P θ = ν₀.withDensity (fun y ↦ ENNReal.ofReal (pTilde y)) :=
    bind_eq_withDensity_integral κ hq_meas hq_nn hκ
  have h_κ_real : ∀ {A : Set 𝒴}, MeasurableSet A → ∀ x, (κ x).real A = ∫ y in A, q x y ∂ν₀ :=
    fun hA x ↦ by
      have h1 := setIntegral_withDensity_ofReal ν₀ (f := q x)
        (hq_meas.comp measurable_prodMk_left) (hq_nn x) hA (fun _ ↦ (1 : ℝ))
      rw [← hκ x, setIntegral_const, smul_eq_mul, mul_one] at h1; simpa only [mul_one] using h1
  have hq_int_x : ∀ x, Integrable (fun y ↦ q x y) ν₀ := fun x ↦
    integrable_of_lintegral_ofReal_lt_top (hq_meas.comp measurable_prodMk_left) (hq_nn x) (by
      rw [show ∫⁻ y, ENNReal.ofReal (q x y) ∂ν₀ = (κ x) Set.univ by
        rw [hκ x, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ], measure_univ]
      exact ENNReal.one_lt_top)
  have hF_meas : Measurable (fun p : Ω × 𝒴 ↦ u p.1 * q p.1 p.2) :=
    (u.val.measurable.comp measurable_fst).mul hq_meas
  have hF_prod_int : Integrable (fun p : Ω × 𝒴 ↦ u p.1 * q p.1 p.2) ((P θ).prod ν₀) := by
    refine (integrable_prod_iff hF_meas.aestronglyMeasurable).mpr
      ⟨ae_of_all _ fun x ↦ (hq_int_x x).const_mul (u x),
        ((Lp.memLp u).integrable one_le_two).norm.congr (ae_of_all _ fun x ↦ ?_)⟩
    dsimp only; rw [Real.norm_eq_abs, ← mul_one |u x|, ← probReal_univ (μ := κ x),
      h_κ_real MeasurableSet.univ x, setIntegral_univ, ← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun y ↦ by
      dsimp only; rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hq_nn x y)])
  have hlhs_int : Integrable (fun y ↦ pTilde y * v y) ν₀ := by
    have hv_int : Integrable (v : 𝒴 → ℝ) (ν₀.withDensity (fun y ↦ ENNReal.ofReal (pTilde y))) :=
      hbind ▸ (Lp.memLp v).integrable one_le_two
    rw [integrable_withDensity_iff hpTilde_meas.ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)] at hv_int
    exact hv_int.congr (ae_of_all _ fun y ↦ by
      dsimp only; rw [ENNReal.toReal_ofReal (integral_nonneg fun x ↦ hq_nn x y), mul_comm])
  refine Integrable.ae_eq_of_forall_setIntegral_eq _ _ hlhs_int
    hF_prod_int.integral_prod_right fun A hA _ ↦ ?_
  have h_left : ∫ y in A, pTilde y * v y ∂ν₀ = ∫ y in A, v y ∂(κ ∘ₘ P θ) := by
    have h1 := setIntegral_withDensity_ofReal ν₀ hpTilde_meas
      (fun y ↦ integral_nonneg fun x ↦ hq_nn x y) hA (v : 𝒴 → ℝ)
    rw [← hbind] at h1; exact h1.symm
  have h_right : ∫ x, (κ x).real A * u x ∂(P θ) = ∫ y in A, (∫ x, u x * q x y ∂(P θ)) ∂ν₀ :=
    (integral_congr_ae (ae_of_all _ fun x ↦ by
      rw [h_κ_real hA x, mul_comm, ← integral_const_mul])).trans
      (integral_integral_swap (hF_prod_int.mono_measure
        (Measure.prod_mono le_rfl Measure.restrict_le_self)))
  exact h_left.trans ((hP.setIntegral_score_bind κ hQ hA).trans h_right)

/-- Explicit Radon-Nikodym score formula under `κ ∘ₘ P_θ`. -/
theorem HasScoreAt.ae_score_bind_eq_div_of_withDensity {P : ℝ → Measure Ω} {θ : ℝ}
    {u : Lp ℝ 2 (P θ)} (hP : HasScoreAt P θ u) (κ : Kernel Ω 𝒴) [IsMarkovKernel κ]
    {v : Lp ℝ 2 (κ ∘ₘ P θ)} (hQ : HasScoreAt (fun t ↦ κ ∘ₘ P t) θ v)
    {ν₀ : Measure 𝒴} [SFinite ν₀] {q : Ω → 𝒴 → ℝ}
    (hq_meas : Measurable (Function.uncurry q)) (hq_nn : ∀ x y, 0 ≤ q x y)
    (hκ : ∀ x, κ x = ν₀.withDensity (fun y ↦ ENNReal.ofReal (q x y))) :
    ∀ᵐ y ∂(κ ∘ₘ P θ), v y = (∫ x, u x * q x y ∂(P θ)) / (∫ x, q x y ∂(P θ)) := by
  have := hP.isProbabilityMeasure; let pTilde : 𝒴 → ℝ := fun y ↦ ∫ x, q x y ∂(P θ)
  have hbind : κ ∘ₘ P θ = ν₀.withDensity (fun y ↦ ENNReal.ofReal (pTilde y)) :=
    bind_eq_withDensity_integral κ hq_meas hq_nn hκ
  have h0_meas : MeasurableSet {y | pTilde y = 0} := measurableSet_eq_fun
    (hq_meas.stronglyMeasurable.integral_prod_left' (μ := P θ)).measurable measurable_const
  have h_pos : ∀ᵐ y ∂(κ ∘ₘ P θ), pTilde y ≠ 0 := by
    rw [ae_iff, show {y | ¬pTilde y ≠ 0} = {y | pTilde y = 0} by ext; simp, hbind,
      withDensity_apply _ h0_meas]
    exact lintegral_eq_zero_of_ae_eq_zero
      (ae_restrict_of_forall_mem h0_meas fun y (hy : pTilde y = 0) ↦ by simp [hy])
  filter_upwards [(hbind ▸ withDensity_absolutelyContinuous ν₀ _).ae_le
    (hP.ae_mul_score_bind_eq_integral_of_withDensity κ hQ hq_meas hq_nn hκ), h_pos] with y hy hne
  exact eq_div_of_mul_eq hne (by linarith [mul_comm (pTilde y) (v y)])

end MarkovKernelRadonNikodym

/-! ### Multivariate Score Pushforwards and Loewner Contractions -/

section MultivariateTransport

variable {Ω 𝒴 E : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒴]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Directional score pushforward under a measurable map `T : Ω → 𝒴`. -/
theorem HasDirectionalScoreAt.map {P : E → Measure Ω} {θ d : E} {u : Lp ℝ 2 (P θ)}
    (hP : HasDirectionalScoreAt P θ d u) {T : Ω → 𝒴} (hT : Measurable T) :
    HasDirectionalScoreAt (fun η ↦ (P η).map T) θ d (scoreMapOp (P θ) T hT u) := by
  rw [hasDirectionalScoreAt_iff] at hP ⊢; have := hP.1
  exact ⟨⟨by rw [Measure.map_apply hT MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩,
    hP.2.1.mono fun _ ht ↦
      ⟨by rw [Measure.map_apply hT MeasurableSet.univ, Set.preimage_univ, ht.measure_univ]⟩,
    tendsto_dqmRemainderSq_map hP.2.1 hP.2.2 hT⟩

/-- Existence of a directional score for `η ↦ (P η).map T`. -/
theorem HasDirectionalScoreAt.exists_map {P : E → Measure Ω} {θ d : E} {u : Lp ℝ 2 (P θ)}
    (hP : HasDirectionalScoreAt P θ d u) {T : Ω → 𝒴} (hT : Measurable T) :
    ∃ v : Lp ℝ 2 ((P θ).map T), HasDirectionalScoreAt (fun η ↦ (P η).map T) θ d v :=
  ⟨scoreMapOp (P θ) T hT u, hP.map hT⟩

/-- Directional score transport under composition product `η ↦ P η ⊗ₘ κ`. -/
theorem HasDirectionalScoreAt.compProd {P : E → Measure Ω} {θ d : E} [SFinite (P θ)]
    {u : Lp ℝ 2 (P θ)} (hP : HasDirectionalScoreAt P θ d u) (κ : Kernel Ω 𝒴) [IsMarkovKernel κ] :
    HasDirectionalScoreAt (fun η ↦ P η ⊗ₘ κ) θ d (scoreCompProdOp (P θ) κ u) := by
  rw [hasDirectionalScoreAt_iff] at hP ⊢; have := hP.1
  refine ⟨inferInstance, hP.2.1.mono fun _ ht ↦ let _ := ht; inferInstance,
    hP.2.2.congr' ((hP.2.1.filter_mono nhdsWithin_le_nhds).mono fun t ht ↦ by
      let _ := ht; dsimp only; rw [dqmRemainderSq_compProd])⟩

/-- Existence of a directional score for `η ↦ P η ⊗ₘ κ`. -/
theorem HasDirectionalScoreAt.exists_compProd {P : E → Measure Ω} {θ d : E} {u : Lp ℝ 2 (P θ)}
    (hP : HasDirectionalScoreAt P θ d u) (κ : Kernel Ω 𝒴) [IsMarkovKernel κ] :
    ∃ w : Lp ℝ 2 (P θ ⊗ₘ κ), HasDirectionalScoreAt (fun η ↦ P η ⊗ₘ κ) θ d w :=
  have := hP.isProbabilityMeasure; ⟨scoreCompProdOp (P θ) κ u, hP.compProd κ⟩

/-- Directional score transport under a Markov kernel `η ↦ κ ∘ₘ P η`. -/
theorem HasDirectionalScoreAt.bind {P : E → Measure Ω} {θ d : E} [SFinite (P θ)]
    {u : Lp ℝ 2 (P θ)} (hP : HasDirectionalScoreAt P θ d u) (κ : Kernel Ω 𝒴) [IsMarkovKernel κ] :
    HasDirectionalScoreAt (fun η ↦ κ ∘ₘ P η) θ d (scoreBindOp (P θ) κ u) := by
  rw [hasDirectionalScoreAt_iff] at hP ⊢; have := hP.1
  exact ⟨inferInstance, hP.2.1.mono fun _ ht ↦ let _ := ht; inferInstance,
    tendsto_dqmRemainderSq_bind hP.2.1 hP.2.2 κ⟩

/-- Existence of a directional score for `η ↦ κ ∘ₘ P η`. -/
theorem HasDirectionalScoreAt.exists_bind {P : E → Measure Ω} {θ d : E} {u : Lp ℝ 2 (P θ)}
    (hP : HasDirectionalScoreAt P θ d u) (κ : Kernel Ω 𝒴) [IsMarkovKernel κ] :
    ∃ v : Lp ℝ 2 (κ ∘ₘ P θ), HasDirectionalScoreAt (fun η ↦ κ ∘ₘ P η) θ d v :=
  have := hP.isProbabilityMeasure; ⟨scoreBindOp (P θ) κ u, hP.bind κ⟩

/-- Continuous linear score operator pushforward under a measurable map `T : Ω → 𝒴`. -/
theorem HasLinearScoreOpAt.map {P : E → Measure Ω} {θ : E} {S : E →L[ℝ] Lp ℝ 2 (P θ)}
    (hP : HasLinearScoreOpAt P θ S) (T : Ω → 𝒴) (hT : Measurable T) :
    HasLinearScoreOpAt (fun η ↦ (P η).map T) θ ((scoreMapOp (P θ) T hT).comp S) :=
  hasLinearScoreOpAt_iff.mpr fun d ↦ (hasLinearScoreOpAt_iff.mp hP d).map hT

/-- Existence of a continuous linear score operator for `η ↦ (P η).map T`. -/
theorem HasLinearScoreOpAt.exists_map {P : E → Measure Ω} {θ : E} {S : E →L[ℝ] Lp ℝ 2 (P θ)}
    (hP : HasLinearScoreOpAt P θ S) (T : Ω → 𝒴) (hT : Measurable T) :
    ∃ S' : E →L[ℝ] Lp ℝ 2 ((P θ).map T), HasLinearScoreOpAt (fun η ↦ (P η).map T) θ S' :=
  ⟨(scoreMapOp (P θ) T hT).comp S, hP.map T hT⟩

/-- Continuous linear score operator transport under composition product `η ↦ P η ⊗ₘ κ`. -/
theorem HasLinearScoreOpAt.compProd {P : E → Measure Ω} {θ : E} [SFinite (P θ)]
    {S : E →L[ℝ] Lp ℝ 2 (P θ)} (hP : HasLinearScoreOpAt P θ S) (κ : Kernel Ω 𝒴)
    [IsMarkovKernel κ] :
    HasLinearScoreOpAt (fun η ↦ P η ⊗ₘ κ) θ ((scoreCompProdOp (P θ) κ).comp S) :=
  hasLinearScoreOpAt_iff.mpr fun d ↦ (hasLinearScoreOpAt_iff.mp hP d).compProd κ

/-- Existence of a continuous linear score operator for `η ↦ P η ⊗ₘ κ`. -/
theorem HasLinearScoreOpAt.exists_compProd {P : E → Measure Ω} {θ : E}
    {S : E →L[ℝ] Lp ℝ 2 (P θ)} (hP : HasLinearScoreOpAt P θ S) (κ : Kernel Ω 𝒴)
    [IsMarkovKernel κ] :
    ∃ S' : E →L[ℝ] Lp ℝ 2 (P θ ⊗ₘ κ), HasLinearScoreOpAt (fun η ↦ P η ⊗ₘ κ) θ S' :=
  have := hP.isProbabilityMeasure; ⟨(scoreCompProdOp (P θ) κ).comp S, hP.compProd κ⟩

/-- Continuous linear score operator transport under a Markov kernel `η ↦ κ ∘ₘ P η`. -/
theorem HasLinearScoreOpAt.bind {P : E → Measure Ω} {θ : E} [SFinite (P θ)]
    {S : E →L[ℝ] Lp ℝ 2 (P θ)} (hP : HasLinearScoreOpAt P θ S) (κ : Kernel Ω 𝒴)
    [IsMarkovKernel κ] :
    HasLinearScoreOpAt (fun η ↦ κ ∘ₘ P η) θ ((scoreBindOp (P θ) κ).comp S) :=
  hasLinearScoreOpAt_iff.mpr fun d ↦ (hasLinearScoreOpAt_iff.mp hP d).bind κ

/-- Existence of a continuous linear score operator for `η ↦ κ ∘ₘ P η`. -/
theorem HasLinearScoreOpAt.exists_bind {P : E → Measure Ω} {θ : E}
    {S : E →L[ℝ] Lp ℝ 2 (P θ)} (hP : HasLinearScoreOpAt P θ S) (κ : Kernel Ω 𝒴)
    [IsMarkovKernel κ] :
    ∃ S' : E →L[ℝ] Lp ℝ 2 (κ ∘ₘ P θ), HasLinearScoreOpAt (fun η ↦ κ ∘ₘ P η) θ S' :=
  have := hP.isProbabilityMeasure; ⟨(scoreBindOp (P θ) κ).comp S, hP.bind κ⟩

/-- Quadratic-form Fisher contraction under measurable pushforward. -/
theorem fisherBilin_scoreMapOp_le (μ : Measure Ω) {T : Ω → 𝒴} (hT : Measurable T)
    (S : E →L[ℝ] Lp ℝ 2 μ) (v : E) :
    fisherBilin ((scoreMapOp μ T hT).comp S) v v ≤ fisherBilin S v v := by
  rw [fisherBilin_self_eq_norm_sq, fisherBilin_self_eq_norm_sq]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_scoreMapOp_le μ hT (S v)) 2

/-- Exact invariance of `fisherBilin` under composition product with a Markov kernel. -/
theorem fisherBilin_scoreCompProdOp_eq (μ : Measure Ω) [SFinite μ] (κ : Kernel Ω 𝒴)
    [IsMarkovKernel κ] (S : E →L[ℝ] Lp ℝ 2 μ) (v w : E) :
    fisherBilin ((scoreCompProdOp μ κ).comp S) v w = fisherBilin S v w := by
  rw [fisherBilin_apply, fisherBilin_apply]; exact inner_scoreCompProdOp μ κ (S v) (S w)

/-- Quadratic-form Fisher contraction under a Markov kernel `κ`. -/
theorem fisherBilin_scoreBindOp_le (μ : Measure Ω) [SFinite μ] (κ : Kernel Ω 𝒴)
    [IsMarkovKernel κ] (S : E →L[ℝ] Lp ℝ 2 μ) (v : E) :
    fisherBilin ((scoreBindOp μ κ).comp S) v v ≤ fisherBilin S v v := by
  rw [fisherBilin_self_eq_norm_sq, fisherBilin_self_eq_norm_sq]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_scoreBindOp_le μ κ (S v)) 2

section HilbertOperator

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma fisherOperator_comp_le_of_norm_le {μ : Measure Ω} {ν : Measure 𝒴}
    (A : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 ν) (hA : ∀ w, ‖A w‖ ≤ ‖w‖) (S : H →L[ℝ] Lp ℝ 2 μ) :
    fisherOperator (A.comp S) ≤ fisherOperator S := by
  rw [ContinuousLinearMap.le_def, ContinuousLinearMap.isPositive_iff']
  refine ⟨(isSelfAdjoint_fisherOperator S).sub (isSelfAdjoint_fisherOperator (A.comp S)),
    fun v ↦ ?_⟩
  rw [sub_apply, inner_sub_left, inner_fisherOperator_self, inner_fisherOperator_self, sub_nonneg]
  exact pow_le_pow_left₀ (norm_nonneg _) (hA (S v)) 2

/-- Loewner contraction of the Hilbert-space Fisher operator under measurable pushforward. -/
theorem fisherOperator_scoreMapOp_le (μ : Measure Ω) {T : Ω → 𝒴} (hT : Measurable T)
    (S : H →L[ℝ] Lp ℝ 2 μ) : fisherOperator ((scoreMapOp μ T hT).comp S) ≤ fisherOperator S :=
  fisherOperator_comp_le_of_norm_le _ (norm_scoreMapOp_le μ hT) S

/-- Exact invariance of `fisherOperator` under composition product with a Markov kernel. -/
theorem fisherOperator_scoreCompProdOp_eq (μ : Measure Ω) [SFinite μ] (κ : Kernel Ω 𝒴)
    [IsMarkovKernel κ] (S : H →L[ℝ] Lp ℝ 2 μ) :
    fisherOperator ((scoreCompProdOp μ κ).comp S) = fisherOperator S := by
  apply ContinuousLinearMap.ext fun v ↦ ?_; apply ext_inner_right ℝ fun w ↦ ?_
  rw [inner_fisherOperator_left, inner_fisherOperator_left, fisherBilin_scoreCompProdOp_eq]

/-- Loewner contraction of the Hilbert-space Fisher operator under a Markov kernel `κ`. -/
theorem fisherOperator_scoreBindOp_le (μ : Measure Ω) [SFinite μ] (κ : Kernel Ω 𝒴)
    [IsMarkovKernel κ] (S : H →L[ℝ] Lp ℝ 2 μ) :
    fisherOperator ((scoreBindOp μ κ).comp S) ≤ fisherOperator S :=
  fisherOperator_comp_le_of_norm_le _ (norm_scoreBindOp_le μ κ) S

end HilbertOperator

section MatrixLoewner

variable {ι : Type*} [DecidableEq ι]

private lemma posSemidef_fisherMatrix_sub_comp_of_norm_le [Finite ι] {μ : Measure Ω}
    {ν : Measure 𝒴} (A : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 ν) (hA : ∀ w, ‖A w‖ ≤ ‖w‖)
    (S : (ι → ℝ) →L[ℝ] Lp ℝ 2 μ) : (fisherMatrix S - fisherMatrix (A.comp S)).PosSemidef := by
  have := Fintype.ofFinite ι; rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨(isHermitian_fisherMatrix S).sub (isHermitian_fisherMatrix (A.comp S)), fun v ↦ ?_⟩
  rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub, dotProduct_mulVec_fisherMatrix_self,
    dotProduct_mulVec_fisherMatrix_self, sub_nonneg]
  exact pow_le_pow_left₀ (norm_nonneg _) (hA (S v)) 2

/-- Matrix Loewner contraction
`(fisherMatrix S - fisherMatrix ((scoreMapOp μ T hT).comp S)).PosSemidef`. -/
theorem posSemidef_fisherMatrix_sub_scoreMapOp [Finite ι] (μ : Measure Ω) {T : Ω → 𝒴}
    (hT : Measurable T) (S : (ι → ℝ) →L[ℝ] Lp ℝ 2 μ) :
    (fisherMatrix S - fisherMatrix ((scoreMapOp μ T hT).comp S)).PosSemidef :=
  posSemidef_fisherMatrix_sub_comp_of_norm_le _ (norm_scoreMapOp_le μ hT) S

/-- Exact invariance of `fisherMatrix` under composition product with a Markov kernel. -/
theorem fisherMatrix_scoreCompProdOp_eq (μ : Measure Ω) [SFinite μ] (κ : Kernel Ω 𝒴)
    [IsMarkovKernel κ] (S : (ι → ℝ) →L[ℝ] Lp ℝ 2 μ) :
    fisherMatrix ((scoreCompProdOp μ κ).comp S) = fisherMatrix S := by
  ext i j; rw [fisherMatrix_apply, fisherMatrix_apply]
  exact inner_scoreCompProdOp μ κ (S (Pi.single i 1)) (S (Pi.single j 1))

/-- Matrix Loewner contraction
`(fisherMatrix S - fisherMatrix ((scoreBindOp μ κ).comp S)).PosSemidef`. -/
theorem posSemidef_fisherMatrix_sub_scoreBindOp [Finite ι] (μ : Measure Ω) [SFinite μ]
    (κ : Kernel Ω 𝒴) [IsMarkovKernel κ] (S : (ι → ℝ) →L[ℝ] Lp ℝ 2 μ) :
    (fisherMatrix S - fisherMatrix ((scoreBindOp μ κ).comp S)).PosSemidef :=
  posSemidef_fisherMatrix_sub_comp_of_norm_le _ (norm_scoreBindOp_le μ κ) S

end MatrixLoewner

end MultivariateTransport

/-! ### Non-Vacuity and Sharpness Witnesses on `Bool` -/

section Witnesses

private noncomputable def boolFlipKernel (p : ℝ) : Kernel Bool Bool :=
  ⟨fun b ↦ if b
      then ENNReal.ofReal (1 - p) • Measure.dirac true + ENNReal.ofReal p • Measure.dirac false
      else ENNReal.ofReal p • Measure.dirac true + ENNReal.ofReal (1 - p) • Measure.dirac false,
    measurable_of_countable _⟩

private lemma isMarkovKernel_boolFlipKernel {p : ℝ} (hp : p ∈ Set.Icc 0 1) :
    IsMarkovKernel (boolFlipKernel p) := by
  refine ⟨fun b ↦ ⟨?_⟩⟩; have h1p : 0 ≤ 1 - p := sub_nonneg.mpr hp.2
  cases b <;> simp only [boolFlipKernel, Kernel.coe_mk, ↓reduceIte, Bool.false_eq_true, add_apply,
    smul_apply, measure_univ, smul_eq_mul, mul_one]
  · rw [← ENNReal.ofReal_add hp.1 h1p, add_sub_cancel, ENNReal.ofReal_one]
  · rw [← ENNReal.ofReal_add h1p hp.1, sub_add_cancel, ENNReal.ofReal_one]

private lemma bool_ae_eq_of_pos {μ : Measure Bool} {f g : Bool → ℝ}
    (hfg : f =ᵐ[μ] g) (hμ : ∀ b : Bool, 0 < μ {b}) (b : Bool) : f b = g b :=
  by_contra fun hne ↦ (hμ b).ne' (nonpos_iff_eq_zero.mp
    ((measure_mono (show {b} ⊆ {x | f x ≠ g x} by simpa using hne)).trans_eq (ae_iff.mp hfg)))

/-- `[Nontrivial]` randomized-response witness on `Bool`: flipping a Bernoulli model with
probability `p = 1/4` yields `0 < I_{κ ∘ P}(1/2) < I_P(1/2)`. -/
theorem exists_hasScoreAt_bind_strict_lt_bool :
    ∃ (P : ℝ → Measure Bool) (κ : Kernel Bool Bool) (θ : ℝ)
      (u : Lp ℝ 2 (P θ)) (v : Lp ℝ 2 (κ ∘ₘ P θ)),
      IsMarkovKernel κ ∧ HasScoreAt P θ u ∧ HasScoreAt (fun t ↦ κ ∘ₘ P t) θ v ∧
        0 < fisherInfo (fun t ↦ κ ∘ₘ P t) θ ∧
        fisherInfo (fun t ↦ κ ∘ₘ P t) θ < fisherInfo P θ := by
  let P := bernoulliParamMeasure; let κ := boolFlipKernel (1 / 4)
  have hκ : IsMarkovKernel κ := isMarkovKernel_boolFlipKernel ⟨by norm_num, by norm_num⟩
  have hθ : (1 / 2 : ℝ) ∈ Set.Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  have hP := hasScoreAt_bernoulliParamMeasure hθ; have := hP.isProbabilityMeasure
  let u := bernoulliScore (1 / 2); let v := scoreBindOp (P (1 / 2)) κ u; have hv := hP.bind κ
  have hκ_true : ∀ b : Bool, (κ b) {true} = ENNReal.ofReal (if b then 1 - 1 / 4 else 1 / 4) :=
    fun b ↦ by cases b <;> simp [κ, boolFlipKernel, Measure.dirac_apply']
  have hP_pos : ∀ b : Bool, 0 < P (1 / 2) {b} := fun b ↦ by
    cases b <;> [rw [bernoulliParamMeasure_singleton_false];
      rw [bernoulliParamMeasure_singleton_true]] <;> exact ENNReal.ofReal_pos.mpr (by norm_num)
  have h_pos_pair : ∀ b : Bool, 0 < (P (1 / 2) ⊗ₘ κ) {(b, true)} := fun b ↦ by
    rw [Measure.compProd_apply (measurableSet_singleton _), lintegral_fintype, Fintype.sum_bool]
    have hκ_pos : 0 < (κ b) {true} := by
      rw [hκ_true]; cases b <;> exact ENNReal.ofReal_pos.mpr (by norm_num)
    have h_term := ENNReal.mul_pos hκ_pos.ne' (hP_pos b).ne'
    rw [← show Prod.mk b ⁻¹' {(b, true)} = {true} by ext y; simp] at h_term
    cases b <;> [exact lt_of_lt_of_le h_term le_add_self; exact lt_of_lt_of_le h_term le_self_add]
  have h_strict_lt : fisherInfo (fun t ↦ κ ∘ₘ P t) (1 / 2) < fisherInfo P (1 / 2) :=
    lt_of_le_of_ne (hP.fisherInfo_comp_le hv) fun heq ↦ by
      have h_pt : ∀ b : Bool, u b = v true := fun b ↦ by_contra fun hne ↦
        (h_pos_pair b).ne' (nonpos_iff_eq_zero.mp ((measure_mono (μ := P (1 / 2) ⊗ₘ κ)
          (show {(b, true)} ⊆ {p : Bool × Bool | u p.1 ≠ v p.2} by simpa using hne)).trans_eq
            (ae_iff.mp ((hP.fisherInfo_bind_eq_iff κ hv).mp heq))))
      have hu_val := bool_ae_eq_of_pos (coeFn_bernoulliScore (1 / 2)) hP_pos
      have h_eq_u := (h_pt true).trans (h_pt false).symm
      rw [hu_val true, hu_val false, bernoulliScoreFun_true, bernoulliScoreFun_false] at h_eq_u
      norm_num at h_eq_u
  have h_pos_fi : 0 < fisherInfo (fun t ↦ κ ∘ₘ P t) (1 / 2) :=
    pos_iff_ne_zero.mpr fun h0 ↦ by
      have hv0 : v = 0 := hv.unique (fisherInfo_eq_zero_iff.mp h0)
      have hlhs : ∫ y in ({true} : Set Bool), v y ∂(κ ∘ₘ P (1 / 2)) = 0 := by rw [hv0]; simp
      have hrhs : ∫ x, (κ x).real {true} * u x ∂(P (1 / 2)) = 1 / 2 := by
        rw [(integral_congr_ae ((coeFn_bernoulliScore (1 / 2)).mono fun x hx ↦
          congrArg ((κ x).real {true} * ·) hx)).trans (integral_fintype Integrable.of_finite),
          Fintype.sum_bool]
        simp only [measureReal_def, bernoulliParamMeasure_singleton_true,
          bernoulliParamMeasure_singleton_false, bernoulliScoreFun_true, bernoulliScoreFun_false,
          hκ_true]; norm_num
      linarith [hP.setIntegral_score_bind κ hv (measurableSet_singleton true)]
  exact ⟨P, κ, 1 / 2, u, v, hκ, hP, hv, h_pos_fi, h_strict_lt⟩

private lemma hasScoreAt_zero_of_eventuallyEq_const {α : Type*} [MeasurableSpace α]
    {Q : ℝ → Measure α} {μ₀ : Measure α} [IsProbabilityMeasure μ₀] {θ : ℝ}
    (h_eq : Q =ᶠ[𝓝 θ] fun _ ↦ μ₀) : HasScoreAt Q θ 0 := by
  obtain rfl : μ₀ = Q θ := h_eq.self_of_nhds.symm
  exact (HasScoreAt.const (Q θ) θ).congr_nhds h_eq.symm EventuallyEq.rfl

/-- `[Nontrivial]` annihilation witness on `Bool`: a constant Markov kernel collapses Fisher
information from a strictly positive value to `0` with zero score. -/
theorem exists_hasScoreAt_bind_eq_zero_bool :
    ∃ (P : ℝ → Measure Bool) (κ : Kernel Bool Bool) (θ : ℝ) (u : Lp ℝ 2 (P θ)),
      IsMarkovKernel κ ∧ HasScoreAt P θ u ∧ HasScoreAt (fun t ↦ κ ∘ₘ P t) θ 0 ∧
        fisherInfo (fun t ↦ κ ∘ₘ P t) θ = 0 ∧ 0 < fisherInfo P θ := by
  let P := bernoulliParamMeasure
  let κ : Kernel Bool Bool := Kernel.const Bool (Measure.dirac true)
  have hθ : (1 / 2 : ℝ) ∈ Set.Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  have hP := hasScoreAt_bernoulliParamMeasure hθ
  have h_eq : (fun t ↦ κ ∘ₘ P t) =ᶠ[𝓝 (1 / 2 : ℝ)] fun _ ↦ Measure.dirac true :=
    hP.eventually_nhds_isProbabilityMeasure.mono fun t ht ↦ by
      let _ := ht; ext s _; rw [Measure.bind_apply MeasurableSet.of_discrete κ.aemeasurable]
      simp_rw [κ, Kernel.const_apply]; rw [lintegral_const, measure_univ, mul_one]
  have hv : HasScoreAt (fun t ↦ κ ∘ₘ P t) (1 / 2) 0 := hasScoreAt_zero_of_eventuallyEq_const h_eq
  exact ⟨P, κ, 1 / 2, bernoulliScore (1 / 2), inferInstance, hP, hv,
    fisherInfo_eq_zero_iff.mpr hv,
    by rw [fisherInfo_bernoulliParamMeasure hθ]; exact ENNReal.ofReal_pos.mpr (by norm_num)⟩

/-- `[Nontrivial]` invariance witness on `Bool`: the identity kernel `Kernel.id` preserves
`HasScoreAt` and strictly positive Fisher information exactly. -/
theorem exists_hasScoreAt_bind_eq_pos_bool :
    ∃ (P : ℝ → Measure Bool) (κ : Kernel Bool Bool) (θ : ℝ)
      (u : Lp ℝ 2 (P θ)) (v : Lp ℝ 2 (κ ∘ₘ P θ)),
      IsMarkovKernel κ ∧ HasScoreAt P θ u ∧ HasScoreAt (fun t ↦ κ ∘ₘ P t) θ v ∧
        0 < fisherInfo P θ ∧ fisherInfo (fun t ↦ κ ∘ₘ P t) θ = fisherInfo P θ := by
  have hθ : (1 / 2 : ℝ) ∈ Set.Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  have hP := hasScoreAt_bernoulliParamMeasure hθ; have := hP.isProbabilityMeasure
  have h_id : (fun t ↦ (Kernel.id : Kernel Bool Bool) ∘ₘ bernoulliParamMeasure t) =
      bernoulliParamMeasure := by ext t s _; simp
  exact ⟨bernoulliParamMeasure, Kernel.id, 1 / 2, bernoulliScore (1 / 2),
    scoreBindOp (bernoulliParamMeasure (1 / 2)) Kernel.id (bernoulliScore (1 / 2)), inferInstance,
    hP, hP.bind Kernel.id,
    by rw [fisherInfo_bernoulliParamMeasure hθ]; exact ENNReal.ofReal_pos.mpr (by norm_num),
    by rw [h_id]⟩

end Witnesses

end InformationTheory
