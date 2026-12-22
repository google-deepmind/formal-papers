module

public import PaperLib.Optimization.Bilevel.HypergradientSmoothnessExt
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Count

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Truncated Neumann Stochastic Hypergradient Estimator and Exponential Bias Decay

Measure-theoretic construction, Bochner integrability, closed-form expectation, and exponential
bias bound for the `K`-truncated Neumann inverse-Hessian stochastic hypergradient estimator in
smooth strongly-convex bilevel optimization (Ghadimi and Wang, 2018; Hong, Wai, Wang, and Yang,
2023; Khanduri, Zeng, Hong, Wai, Wang, and Yang, NeurIPS 2021), proved under standard Lean axioms:

1. **Sample space and product probability law**: `NeumannSample`, `uniformFinMeasure`,
   `neumannSampleMeasure`, `neumannProdCLM`, and `neumannHypergradEst`.
2. **Expectation and exponential bias decay**: Bochner integrability
   `integrable_neumannHypergradEst`, closed-form expectation `integral_neumannHypergradEst`, and
   exponential bias bound `norm_surrogateHypergrad_sub_integral_neumannHypergradEst_le`.
3. **Exact quadratic sharpness witness**: `quadratic_neumann_bias_exact_real` on `ℝ` with
   non-constant Rademacher stochastic perturbations achieving exact bias equality
   `c * (1 - 1 / L_g) ^ K`.

## Main declarations

* `Optimization.Bilevel.NeumannSample`, `Optimization.Bilevel.uniformFinMeasure`,
  `Optimization.Bilevel.instIsProbabilityMeasureUniformFinMeasure`,
  `Optimization.Bilevel.isProbabilityMeasure_uniformFinMeasure`,
  `Optimization.Bilevel.integral_uniformFinMeasure`,
  `Optimization.Bilevel.neumannSampleMeasure`,
  `Optimization.Bilevel.instIsProbabilityMeasureNeumannSampleMeasure`,
  `Optimization.Bilevel.isProbabilityMeasure_neumannSampleMeasure`.
* `Optimization.Bilevel.neumannProdCLM`, `Optimization.Bilevel.neumannHypergradEst`.
* `Optimization.Bilevel.integrable_neumannHypergradEst`,
  `Optimization.Bilevel.integral_neumannHypergradEst`,
  `Optimization.Bilevel.norm_surrogateHypergrad_sub_integral_neumannHypergradEst_le`,
  `Optimization.Bilevel.quadratic_neumann_bias_exact_real`.

## References

* Peiwen Qiu, Yining Li, Zhuqing Liu, Prashant Khanduri, Jia Liu, et al., *DIAMOND: Taming
  Sample and Communication Complexities in Decentralized Bilevel Optimization*, arXiv:2212.02376
  (2022) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory Set
open scoped ENNReal InnerProductSpace

namespace Optimization.Bilevel

/-! ### 1. Truncated Neumann Sample Space, Product Law, and Estimator -/

/-- Sample tuple `(ξ, ζ, k)` for the `K`-truncated Neumann inverse-Hessian stochastic hypergradient
estimator: one upper-level sample `ξ : Ξ`, `K + 1` independent lower-level samples
`ζ : Fin (K + 1) → Ζ`, and a uniform truncation index `k : Fin K`. -/
abbrev NeumannSample (Ξ Ζ : Type*) (K : ℕ) : Type _ :=
  Ξ × (Fin (K + 1) → Ζ) × Fin K

/-- Normalized counting measure `(K : ℝ≥0∞)⁻¹ • Measure.count` on `Fin K`. -/
noncomputable def uniformFinMeasure (K : ℕ) : Measure (Fin K) :=
  (K : ℝ≥0∞)⁻¹ • Measure.count

theorem uniformFinMeasure_def (K : ℕ) :
    uniformFinMeasure K = (K : ℝ≥0∞)⁻¹ • Measure.count := by
  rfl

/-- `uniformFinMeasure K` is a probability measure whenever `[NeZero K]`. -/
instance instIsProbabilityMeasureUniformFinMeasure (K : ℕ) [NeZero K] :
    IsProbabilityMeasure (uniformFinMeasure K) := by
  constructor
  have huniv : (univ : Set (Fin K)) = ↑(Finset.univ : Finset (Fin K)) := by simp
  rw [uniformFinMeasure_def, smul_apply, huniv, Measure.count_apply_finset, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul,
    ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr (NeZero.ne K)) (ENNReal.natCast_ne_top K)]

/-- Named theorem form of `instIsProbabilityMeasureUniformFinMeasure`. -/
theorem isProbabilityMeasure_uniformFinMeasure (K : ℕ) [NeZero K] :
    IsProbabilityMeasure (uniformFinMeasure K) :=
  inferInstance

@[simp, grind =]
theorem integral_uniformFinMeasure {G : Type*}
    [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    (K : ℕ) (φ : Fin K → G) :
    ∫ k, φ k ∂uniformFinMeasure K = (K : ℝ)⁻¹ • ∑ k : Fin K, φ k := by
  rcases eq_or_ne K 0 with rfl | hK
  · simp [integral_of_isEmpty]
  · rw [uniformFinMeasure_def, integral_smul_measure,
      integral_fintype (f := φ) Integrable.of_finite]
    simp [Measure.real, ENNReal.toReal_inv]

/-- Product law `π_f ⊗ (π_g^{⊗(K+1)} ⊗ Unif(Fin K))` on `NeumannSample Ξ Ζ K`. -/
noncomputable def neumannSampleMeasure {Ξ Ζ : Type*}
    [MeasurableSpace Ξ] [MeasurableSpace Ζ]
    (π_f : Measure Ξ) (π_g : Measure Ζ) (K : ℕ) :
    Measure (NeumannSample Ξ Ζ K) :=
  π_f.prod ((Measure.pi fun _ : Fin (K + 1) ↦ π_g).prod (uniformFinMeasure K))

theorem neumannSampleMeasure_def {Ξ Ζ : Type*}
    [MeasurableSpace Ξ] [MeasurableSpace Ζ]
    (π_f : Measure Ξ) (π_g : Measure Ζ) (K : ℕ) :
    neumannSampleMeasure π_f π_g K =
      π_f.prod ((Measure.pi fun _ : Fin (K + 1) ↦ π_g).prod (uniformFinMeasure K)) := by
  rfl

/-- `neumannSampleMeasure π_f π_g K` is a probability measure when `π_f` and `π_g` are probability
measures and `[NeZero K]`. -/
instance instIsProbabilityMeasureNeumannSampleMeasure {Ξ Ζ : Type*}
    [MeasurableSpace Ξ] [MeasurableSpace Ζ]
    (π_f : Measure Ξ) (π_g : Measure Ζ) (K : ℕ)
    [IsProbabilityMeasure π_f] [IsProbabilityMeasure π_g] [NeZero K] :
    IsProbabilityMeasure (neumannSampleMeasure π_f π_g K) := by
  rw [neumannSampleMeasure_def]
  infer_instance

/-- Named theorem form of `instIsProbabilityMeasureNeumannSampleMeasure`. -/
theorem isProbabilityMeasure_neumannSampleMeasure {Ξ Ζ : Type*}
    [MeasurableSpace Ξ] [MeasurableSpace Ζ]
    (π_f : Measure Ξ) (π_g : Measure Ζ) (K : ℕ)
    [IsProbabilityMeasure π_f] [IsProbabilityMeasure π_g] [NeZero K] :
    IsProbabilityMeasure (neumannSampleMeasure π_f π_g K) :=
  inferInstance

/-- Ordered operator product `∏_{j=1}^{k} (I - L_g⁻¹ • H_j)` in `F →L[ℝ] F` built from the tail
entries `H_1, ..., H_k` of `H : Fin (K + 1) → (F →L[ℝ] F)` for `k : Fin K`. -/
noncomputable def neumannProdCLM {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {K : ℕ}
    (L_g : ℝ) (H : Fin (K + 1) → (F →L[ℝ] F)) (k : Fin K) : F →L[ℝ] F :=
  (List.ofFn fun j : Fin k.val ↦
    ContinuousLinearMap.id ℝ F - L_g⁻¹ • H ⟨j.val + 1, by omega⟩).prod

theorem neumannProdCLM_def {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {K : ℕ}
    (L_g : ℝ) (H : Fin (K + 1) → (F →L[ℝ] F)) :
    neumannProdCLM L_g H = fun k ↦
      (List.ofFn fun j : Fin k.val ↦
        ContinuousLinearMap.id ℝ F - L_g⁻¹ • H ⟨j.val + 1, by omega⟩).prod := by
  rfl

@[simp, grind =]
theorem neumannProdCLM_apply {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {K : ℕ}
    (L_g : ℝ) (H : Fin (K + 1) → (F →L[ℝ] F)) (k : Fin K) (v : F) :
    neumannProdCLM L_g H k v =
      (List.ofFn fun j : Fin k.val ↦
        ContinuousLinearMap.id ℝ F - L_g⁻¹ • H ⟨j.val + 1, by omega⟩).prod v := by
  rfl

/-- Truncated Neumann stochastic hypergradient estimator (Ghadimi and Wang 2018; Hong et al. 2023;
Khanduri et al., NeurIPS 2021):
`∇_x F(x, y; ξ) - (K / L_g) ∇²_{xy} G(x, y; ζ_0) P_k ∇_y F(x, y; ξ)`, where `P_k` is the ordered
product `∏_{j=1}^{k} (I - L_g⁻¹ ∇²_{yy} G(x, y; ζ_j))`. -/
noncomputable def neumannHypergradEst {E F Ξ Ζ : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (fStoch : Ξ → E → F → ℝ) (gStoch : Ζ → E → F → ℝ)
    (L_g : ℝ) (K : ℕ) (x : E) (y : F) (s : NeumannSample Ξ Ζ K) : E :=
  partialGradX (fStoch s.1) x y -
    ((K : ℝ) / L_g) •
      partialHessXY (gStoch (s.2.1 0)) x y
        (neumannProdCLM L_g (fun j ↦ partialHessYY (gStoch (s.2.1 j)) x y) s.2.2
          (partialGradY (fStoch s.1) x y))

theorem neumannHypergradEst_def {E F Ξ Ζ : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (fStoch : Ξ → E → F → ℝ) (gStoch : Ζ → E → F → ℝ)
    (L_g : ℝ) (K : ℕ) (x : E) (y : F) :
    neumannHypergradEst fStoch gStoch L_g K x y = fun s ↦
      partialGradX (fStoch s.1) x y -
        ((K : ℝ) / L_g) •
          partialHessXY (gStoch (s.2.1 0)) x y
            (neumannProdCLM L_g (fun j ↦ partialHessYY (gStoch (s.2.1 j)) x y) s.2.2
              (partialGradY (fStoch s.1) x y)) := by
  rfl

@[simp, grind =]
theorem neumannHypergradEst_apply {E F Ξ Ζ : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (fStoch : Ξ → E → F → ℝ) (gStoch : Ζ → E → F → ℝ)
    (L_g : ℝ) (K : ℕ) (x : E) (y : F) (s : NeumannSample Ξ Ζ K) :
    neumannHypergradEst fStoch gStoch L_g K x y s =
      partialGradX (fStoch s.1) x y -
        ((K : ℝ) / L_g) •
          partialHessXY (gStoch (s.2.1 0)) x y
            (neumannProdCLM L_g (fun j ↦ partialHessYY (gStoch (s.2.1 j)) x y) s.2.2
              (partialGradY (fStoch s.1) x y)) := by
  rfl

/-! ### 2. Bochner Expectation and Exponential Bias Decay -/

section NeumannExpectation

private lemma integrable_finset_sum_aux {α β ι : Type*} [MeasurableSpace α]
    [NormedAddCommGroup β] {μ : Measure α} (s : Finset ι) {f : ι → α → β}
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun a ↦ ∑ i ∈ s, f i a) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i t hi ih =>
    have hi_int : Integrable (f i) μ := hf i (Finset.mem_insert_self i t)
    have ht_int : Integrable (fun a ↦ ∑ j ∈ t, f j a) μ :=
      ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    simp only [Finset.sum_insert hi]
    exact hi_int.add ht_int

private lemma integral_finset_sum_aux {α β ι : Type*} [MeasurableSpace α]
    [NormedAddCommGroup β] [NormedSpace ℝ β] {μ : Measure α} (s : Finset ι) {f : ι → α → β}
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ a, (∑ i ∈ s, f i a) ∂μ) = ∑ i ∈ s, ∫ a, f i a ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i t hi ih =>
    have hi_int : Integrable (f i) μ := hf i (Finset.mem_insert_self i t)
    have ht_fun : ∀ j ∈ t, Integrable (f j) μ := fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    have ht_int : Integrable (fun a ↦ ∑ j ∈ t, f j a) μ := integrable_finset_sum_aux t ht_fun
    simp only [Finset.sum_insert hi]
    rw [integral_add hi_int ht_int, ih ht_fun]

private lemma integrable_and_integral_pi_ofFn_prod {Ζ F : Type*}
    [MeasurableSpace Ζ] {π_g : Measure Ζ} [IsProbabilityMeasure π_g]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {B : Ζ → (F →L[ℝ] F)} (hB : Integrable B π_g) :
    ∀ (m n : ℕ) (hm : m ≤ n),
      Integrable (fun ζ : Fin n → Ζ ↦
        (List.ofFn fun j : Fin m ↦ B (ζ ⟨j.val, by omega⟩)).prod)
        (Measure.pi fun _ : Fin n ↦ π_g) ∧
      (∫ ζ : Fin n → Ζ,
        (List.ofFn fun j : Fin m ↦ B (ζ ⟨j.val, by omega⟩)).prod
        ∂Measure.pi fun _ : Fin n ↦ π_g) = (∫ z, B z ∂π_g) ^ m := by
  intro m
  induction m with
  | zero =>
    intro n _
    refine ⟨by simp, ?_⟩
    simp [integral_const]
  | succ m ih =>
    intro n hm
    cases n with
    | zero => omega
    | succ n =>
      have hm' : m ≤ n := by omega
      obtain ⟨hP_int, hP_eq⟩ := ih n hm'
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ Ζ) 0
      have he : MeasurePreserving e
          (Measure.pi fun _ : Fin (n + 1) ↦ π_g)
          (π_g.prod (Measure.pi fun _ : Fin n ↦ π_g)) :=
        measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ π_g) 0
      let C := ContinuousLinearMap.compL ℝ F F F
      let P' : (Fin n → Ζ) → (F →L[ℝ] F) := fun tail ↦
        (List.ofFn fun j : Fin m ↦ B (tail ⟨j.val, by omega⟩)).prod
      let Φ : Ζ × (Fin n → Ζ) → (F →L[ℝ] F) := fun p ↦ C (B p.1) (P' p.2)
      have hΦ_int : Integrable Φ (π_g.prod (Measure.pi fun _ : Fin n ↦ π_g)) :=
        hB.op_fst_snd (by fun_prop) ⟨‖C‖, C.le_opNorm₂⟩ hP_int
      have hcomp_eq : (fun ζ : Fin (n + 1) → Ζ ↦
          (List.ofFn fun j : Fin (m + 1) ↦ B (ζ ⟨j.val, by omega⟩)).prod) = Φ ∘ e := by
        ext ζ
        simp only [Function.comp_apply, Φ, C, P', e, MeasurableEquiv.piFinSuccAbove_apply,
          Fin.insertNthEquiv_symm_apply, Fin.removeNth_zero, List.ofFn_succ, List.prod_cons,
          ContinuousLinearMap.compL_apply]
        rfl
      refine ⟨by rw [hcomp_eq]; exact (he.integrable_comp_emb e.measurableEmbedding).mpr hΦ_int,
        ?_⟩
      rw [hcomp_eq]
      change ∫ ζ, Φ (e ζ) ∂Measure.pi (fun _ : Fin (n + 1) ↦ π_g) = _
      rw [he.integral_comp' Φ, integral_prod_bilin C hB hP_int, hP_eq]
      change (∫ z, B z ∂π_g) * (∫ z, B z ∂π_g) ^ m = _
      rw [← _root_.pow_succ']

private lemma integrable_and_integral_pi_hessXY_prod {E F Ζ : Type*}
    [MeasurableSpace Ζ] {π_g : Measure Ζ} [IsProbabilityMeasure π_g]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {A : Ζ → (F →L[ℝ] E)} {H : Ζ → (F →L[ℝ] F)} (L_g : ℝ) {K : ℕ}
    (hA : Integrable A π_g) (hH : Integrable H π_g) (k : Fin K) :
    Integrable (fun ζ : Fin (K + 1) → Ζ ↦
      (A (ζ 0)).comp (neumannProdCLM L_g (fun j ↦ H (ζ j)) k))
      (Measure.pi fun _ : Fin (K + 1) ↦ π_g) ∧
    (∫ ζ : Fin (K + 1) → Ζ,
      (A (ζ 0)).comp (neumannProdCLM L_g (fun j ↦ H (ζ j)) k)
      ∂Measure.pi fun _ : Fin (K + 1) ↦ π_g) =
      (∫ z, A z ∂π_g).comp ((ContinuousLinearMap.id ℝ F - L_g⁻¹ • ∫ z, H z ∂π_g) ^ k.val) := by
  let B : Ζ → (F →L[ℝ] F) := fun z ↦ ContinuousLinearMap.id ℝ F - L_g⁻¹ • H z
  have hH_smul : Integrable (fun z ↦ L_g⁻¹ • H z) π_g := hH.smul L_g⁻¹
  have hB : Integrable B π_g := (integrable_const _).sub hH_smul
  have hB_int_eq : ∫ z, B z ∂π_g = ContinuousLinearMap.id ℝ F - L_g⁻¹ • ∫ z, H z ∂π_g := by
    dsimp only [B]
    rw [integral_sub (integrable_const _) hH_smul, integral_const,
      probReal_univ, one_smul, integral_smul]
  obtain ⟨hP_int, hP_eq⟩ := integrable_and_integral_pi_ofFn_prod hB k.val K k.isLt.le
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (K + 1) ↦ Ζ) 0
  have he : MeasurePreserving e
      (Measure.pi fun _ : Fin (K + 1) ↦ π_g)
      (π_g.prod (Measure.pi fun _ : Fin K ↦ π_g)) :=
    measurePreserving_piFinSuccAbove (fun _ : Fin (K + 1) ↦ π_g) 0
  let C := ContinuousLinearMap.compL ℝ F F E
  let P' : (Fin K → Ζ) → (F →L[ℝ] F) := fun tail ↦
    (List.ofFn fun j : Fin k.val ↦ B (tail ⟨j.val, by omega⟩)).prod
  let Φ : Ζ × (Fin K → Ζ) → (F →L[ℝ] E) := fun p ↦ C (A p.1) (P' p.2)
  have hΦ_int : Integrable Φ (π_g.prod (Measure.pi fun _ : Fin K ↦ π_g)) :=
    hA.op_fst_snd (by fun_prop) ⟨‖C‖, C.le_opNorm₂⟩ hP_int
  have hcomp_eq : (fun ζ : Fin (K + 1) → Ζ ↦
      (A (ζ 0)).comp (neumannProdCLM L_g (fun j ↦ H (ζ j)) k)) = Φ ∘ e := by
    ext ζ v
    simp only [Function.comp_apply, Φ, C, P', B, e, neumannProdCLM_apply,
      MeasurableEquiv.piFinSuccAbove_apply, Fin.insertNthEquiv_symm_apply, Fin.removeNth_zero,
      ContinuousLinearMap.compL_apply, ContinuousLinearMap.comp_apply]
    rfl
  refine ⟨by rw [hcomp_eq]; exact (he.integrable_comp_emb e.measurableEmbedding).mpr hΦ_int, ?_⟩
  rw [hcomp_eq]
  change ∫ ζ, Φ (e ζ) ∂Measure.pi (fun _ : Fin (K + 1) ↦ π_g) = _
  rw [he.integral_comp' Φ, integral_prod_bilin C hA hP_int, hP_eq, hB_int_eq]
  rfl

private lemma integrable_and_integral_neumann_core {E F Ξ Ζ : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [MeasurableSpace Ξ] [MeasurableSpace Ζ]
    {π_f : Measure Ξ} {π_g : Measure Ζ} {K : ℕ}
    [IsProbabilityMeasure π_f] [IsProbabilityMeasure π_g] [NeZero K]
    {fStoch : Ξ → E → F → ℝ} {gStoch : Ζ → E → F → ℝ}
    (L_g : ℝ) (x : E) (y : F)
    (hfx : Integrable (fun ξ ↦ partialGradX (fStoch ξ) x y) π_f)
    (hfy : Integrable (fun ξ ↦ partialGradY (fStoch ξ) x y) π_f)
    (hgxy : Integrable (fun ζ ↦ partialHessXY (gStoch ζ) x y) π_g)
    (hgyy : Integrable (fun ζ ↦ partialHessYY (gStoch ζ) x y) π_g) :
    Integrable (neumannHypergradEst fStoch gStoch L_g K x y)
      (neumannSampleMeasure π_f π_g K) ∧
    (∫ s, neumannHypergradEst fStoch gStoch L_g K x y s ∂neumannSampleMeasure π_f π_g K) =
      (∫ ξ, partialGradX (fStoch ξ) x y ∂π_f) -
        (∫ ζ, partialHessXY (gStoch ζ) x y ∂π_g)
          ((∑ k ∈ Finset.range K,
            L_g⁻¹ •
              (ContinuousLinearMap.id ℝ F - L_g⁻¹ • ∫ ζ, partialHessYY (gStoch ζ) x y ∂π_g) ^ k)
            (∫ ξ, partialGradY (fStoch ξ) x y ∂π_f)) := by
  let μ_ζ : Measure (Fin (K + 1) → Ζ) := Measure.pi fun _ : Fin (K + 1) ↦ π_g
  let ν : Measure ((Fin (K + 1) → Ζ) × Fin K) := μ_ζ.prod (uniformFinMeasure K)
  let Q : Fin K → (Fin (K + 1) → Ζ) → (F →L[ℝ] E) := fun k ζ ↦
    (partialHessXY (gStoch (ζ 0)) x y).comp
      (neumannProdCLM L_g (fun j ↦ partialHessYY (gStoch (ζ j)) x y) k)
  have hQ : ∀ k : Fin K, Integrable (Q k) μ_ζ ∧
      ∫ ζ, Q k ζ ∂μ_ζ = (∫ z, partialHessXY (gStoch z) x y ∂π_g).comp
        ((ContinuousLinearMap.id ℝ F - L_g⁻¹ • ∫ z, partialHessYY (gStoch z) x y ∂π_g) ^ k.val) :=
    fun k ↦ integrable_and_integral_pi_hessXY_prod L_g hgxy hgyy k
  let B_smul : (F →L[ℝ] E) →L[ℝ] ℝ →L[ℝ] (F →L[ℝ] E) :=
    (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] (F →L[ℝ] E) →L[ℝ] (F →L[ℝ] E)).flip
  let indK : Fin K → Fin K → ℝ := fun k₀ k ↦ if k = k₀ then 1 else 0
  let R : ((Fin (K + 1) → Ζ) × Fin K) → (F →L[ℝ] E) := fun p ↦ Q p.2 p.1
  have hR_sum : R = fun p ↦ ∑ k₀ : Fin K, B_smul (Q k₀ p.1) (indK k₀ p.2) := by
    ext p v
    simp [R, B_smul, indK]
  have hterm_int : ∀ k₀ : Fin K, Integrable (fun p : (Fin (K + 1) → Ζ) × Fin K ↦
      B_smul (Q k₀ p.1) (indK k₀ p.2)) ν := fun k₀ ↦
    (hQ k₀).1.op_fst_snd (by fun_prop) ⟨‖B_smul‖, B_smul.le_opNorm₂⟩ Integrable.of_finite
  have hR_int : Integrable R ν := by
    rw [hR_sum]
    exact integrable_finset_sum_aux Finset.univ fun k₀ _ ↦ hterm_int k₀
  have hR_eq : ∫ p, R p ∂ν = ∑ k₀ : Fin K, (K : ℝ)⁻¹ •
      ((∫ z, partialHessXY (gStoch z) x y ∂π_g).comp
        ((ContinuousLinearMap.id ℝ F -
          L_g⁻¹ • ∫ z, partialHessYY (gStoch z) x y ∂π_g) ^ k₀.val)) := by
    rw [hR_sum, integral_finset_sum_aux Finset.univ fun k₀ _ ↦ hterm_int k₀]
    refine Finset.sum_congr rfl fun k₀ _ ↦ ?_
    rw [integral_prod_bilin B_smul (hQ k₀).1 Integrable.of_finite, (hQ k₀).2,
      integral_uniformFinMeasure]
    simp [B_smul, indK]
  let B_eval : F →L[ℝ] (F →L[ℝ] E) →L[ℝ] E :=
    (ContinuousLinearMap.id ℝ (F →L[ℝ] E)).flip
  have hterm1_int : Integrable (fun s : NeumannSample Ξ Ζ K ↦ partialGradX (fStoch s.1) x y)
      (π_f.prod ν) := hfx.comp_fst ν
  have hterm2_int : Integrable (fun s : NeumannSample Ξ Ζ K ↦
      B_eval (partialGradY (fStoch s.1) x y) (R s.2)) (π_f.prod ν) :=
    hfy.op_fst_snd (by fun_prop) ⟨‖B_eval‖, B_eval.le_opNorm₂⟩ hR_int
  have hest_eq : neumannHypergradEst fStoch gStoch L_g K x y =
      fun s ↦ partialGradX (fStoch s.1) x y -
        ((K : ℝ) / L_g) • B_eval (partialGradY (fStoch s.1) x y) (R s.2) := by
    ext s; simp [neumannHypergradEst_apply, B_eval, R, Q]
  rw [neumannSampleMeasure_def]
  change Integrable _ (π_f.prod ν) ∧ ∫ s, _ ∂(π_f.prod ν) = _
  have hterm2_smul : Integrable (fun s : NeumannSample Ξ Ζ K ↦
      ((K : ℝ) / L_g) • B_eval (partialGradY (fStoch s.1) x y) (R s.2)) (π_f.prod ν) :=
    hterm2_int.smul ((K : ℝ) / L_g)
  have hest_int : Integrable (neumannHypergradEst fStoch gStoch L_g K x y) (π_f.prod ν) := by
    rw [hest_eq]; exact hterm1_int.sub hterm2_smul
  refine ⟨hest_int, ?_⟩
  rw [hest_eq]
  dsimp only
  rw [integral_sub hterm1_int hterm2_smul,
    integral_prod _ hterm1_int, integral_smul, integral_prod_bilin B_eval hfy hR_int, hR_eq]
  have h1 : (∫ ξ, ∫ _p, partialGradX (fStoch ξ) x y ∂ν ∂π_f) =
      ∫ ξ, partialGradX (fStoch ξ) x y ∂π_f := by
    simp [integral_const]
  rw [h1]
  congr 1
  simp only [B_eval, ContinuousLinearMap.flip_apply, ContinuousLinearMap.id_apply,
    sum_apply, smul_apply, ContinuousLinearMap.comp_apply,
    Finset.smul_sum, smul_smul, map_sum, map_smul]
  have hKne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne K)
  have hKL : (K : ℝ) / L_g * (K : ℝ)⁻¹ = L_g⁻¹ := by field_simp [hKne]
  simp_rw [hKL]
  rw [← Fin.sum_univ_eq_sum_range]

variable {E F Ξ Ζ : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  [MeasurableSpace Ξ] [MeasurableSpace Ζ]

/-- Bochner integrability of `neumannHypergradEst` under `neumannSampleMeasure` when the four
stochastic partial derivatives at `(x, y)` are integrable. -/
theorem integrable_neumannHypergradEst
    {π_f : Measure Ξ} {π_g : Measure Ζ} {K : ℕ}
    [IsProbabilityMeasure π_f] [IsProbabilityMeasure π_g] [NeZero K]
    {fStoch : Ξ → E → F → ℝ} {gStoch : Ζ → E → F → ℝ}
    (L_g : ℝ) (x : E) (y : F)
    (hfx : Integrable (fun ξ ↦ partialGradX (fStoch ξ) x y) π_f)
    (hfy : Integrable (fun ξ ↦ partialGradY (fStoch ξ) x y) π_f)
    (hgxy : Integrable (fun ζ ↦ partialHessXY (gStoch ζ) x y) π_g)
    (hgyy : Integrable (fun ζ ↦ partialHessYY (gStoch ζ) x y) π_g) :
    Integrable (neumannHypergradEst fStoch gStoch L_g K x y)
      (neumannSampleMeasure π_f π_g K) :=
  (integrable_and_integral_neumann_core L_g x y hfx hfy hgxy hgyy).1

/-- Closed-form expectation of the `K`-truncated Neumann stochastic hypergradient estimator for
unbiased stochastic first- and second-order oracles. -/
theorem integral_neumannHypergradEst
    {π_f : Measure Ξ} {π_g : Measure Ζ} {K : ℕ}
    [IsProbabilityMeasure π_f] [IsProbabilityMeasure π_g] [NeZero K]
    {f g : E → F → ℝ} {fStoch : Ξ → E → F → ℝ} {gStoch : Ζ → E → F → ℝ}
    (L_g : ℝ) (x : E) (y : F)
    (hfx : Integrable (fun ξ ↦ partialGradX (fStoch ξ) x y) π_f)
    (hfy : Integrable (fun ξ ↦ partialGradY (fStoch ξ) x y) π_f)
    (hgxy : Integrable (fun ζ ↦ partialHessXY (gStoch ζ) x y) π_g)
    (hgyy : Integrable (fun ζ ↦ partialHessYY (gStoch ζ) x y) π_g)
    (hfx_eq : ∫ ξ, partialGradX (fStoch ξ) x y ∂π_f = partialGradX f x y)
    (hfy_eq : ∫ ξ, partialGradY (fStoch ξ) x y ∂π_f = partialGradY f x y)
    (hgxy_eq : ∫ ζ, partialHessXY (gStoch ζ) x y ∂π_g = partialHessXY g x y)
    (hgyy_eq : ∫ ζ, partialHessYY (gStoch ζ) x y ∂π_g = partialHessYY g x y) :
    (∫ s, neumannHypergradEst fStoch gStoch L_g K x y s ∂neumannSampleMeasure π_f π_g K) =
      partialGradX f x y -
        partialHessXY g x y
          ((∑ k ∈ Finset.range K,
            L_g⁻¹ • (ContinuousLinearMap.id ℝ F - L_g⁻¹ • partialHessYY g x y) ^ k)
            (partialGradY f x y)) := by
  rw [(integrable_and_integral_neumann_core L_g x y hfx hfy hgxy hgyy).2,
    hfx_eq, hfy_eq, hgxy_eq, hgyy_eq]

private lemma norm_pow_clm_apply_le {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (S : G →L[ℝ] G) : ∀ (n : ℕ) (w : G), ‖(S ^ n) w‖ ≤ ‖S‖ ^ n * ‖w‖
  | 0, w => by simp
  | n + 1, w => by
    rw [_root_.pow_succ']
    calc ‖(S * S ^ n) w‖
        = ‖S ((S ^ n) w)‖ := rfl
      _ ≤ ‖S‖ * ‖(S ^ n) w‖ := S.le_opNorm _
      _ ≤ ‖S‖ * (‖S‖ ^ n * ‖w‖) :=
          mul_le_mul_of_nonneg_left (norm_pow_clm_apply_le S n w) (norm_nonneg S)
      _ = ‖S‖ ^ (n + 1) * ‖w‖ := by rw [_root_.pow_succ']; ring

/-- Exponential bias bound `(C_gxy * C_fy / μ_g) (1 - μ_g / L_g) ^ K` between the exact surrogate
hypergradient and the expectation of the `K`-truncated Neumann estimator (Ghadimi and Wang 2018;
Hong et al. 2023; Khanduri et al., NeurIPS 2021). -/
theorem norm_surrogateHypergrad_sub_integral_neumannHypergradEst_le
    {π_f : Measure Ξ} {π_g : Measure Ζ} {K : ℕ}
    [IsProbabilityMeasure π_f] [IsProbabilityMeasure π_g] [NeZero K]
    {f g : E → F → ℝ} {fStoch : Ξ → E → F → ℝ} {gStoch : Ζ → E → F → ℝ}
    {μ_g L_g C_fy C_gxy : ℝ} (hμ_g : 0 < μ_g) (hμL : μ_g ≤ L_g)
    (x : E) (y : F)
    (hg : ContDiff ℝ 2 (g x))
    (hconv : StrongConvexOn univ μ_g (g x))
    (hlip : ∀ y₁ y₂ : F, ‖partialGradY g x y₁ - partialGradY g x y₂‖ ≤ L_g * ‖y₁ - y₂‖)
    (hC_fy : ‖partialGradY f x y‖ ≤ C_fy)
    (hC_gxy : ‖partialHessXY g x y‖ ≤ C_gxy)
    (hfx : Integrable (fun ξ ↦ partialGradX (fStoch ξ) x y) π_f)
    (hfy : Integrable (fun ξ ↦ partialGradY (fStoch ξ) x y) π_f)
    (hgxy : Integrable (fun ζ ↦ partialHessXY (gStoch ζ) x y) π_g)
    (hgyy : Integrable (fun ζ ↦ partialHessYY (gStoch ζ) x y) π_g)
    (hfx_eq : ∫ ξ, partialGradX (fStoch ξ) x y ∂π_f = partialGradX f x y)
    (hfy_eq : ∫ ξ, partialGradY (fStoch ξ) x y ∂π_f = partialGradY f x y)
    (hgxy_eq : ∫ ζ, partialHessXY (gStoch ζ) x y ∂π_g = partialHessXY g x y)
    (hgyy_eq : ∫ ζ, partialHessYY (gStoch ζ) x y ∂π_g = partialHessYY g x y) :
    ‖surrogateHypergrad f g x y -
        ∫ s, neumannHypergradEst fStoch gStoch L_g K x y s
          ∂neumannSampleMeasure π_f π_g K‖ ≤
      C_gxy * C_fy / μ_g * (1 - μ_g / L_g) ^ K := by
  have hL_pos : 0 < L_g := hμ_g.trans_le hμL
  have hC_fy0 : 0 ≤ C_fy := (norm_nonneg _).trans hC_fy
  have hC_gxy0 : 0 ≤ C_gxy := (norm_nonneg _).trans hC_gxy
  rw [integral_neumannHypergradEst L_g x y hfx hfy hgxy hgyy hfx_eq hfy_eq hgxy_eq hgyy_eq,
    surrogateHypergrad_apply]
  let H : F →L[ℝ] F := partialHessYY g x y
  let S : F →L[ℝ] F := ContinuousLinearMap.id ℝ F - L_g⁻¹ • H
  have hunit : IsUnit H := isUnit_partialHessYY hμ_g hconv hg y
  have hI_le : ‖Ring.inverse H‖ ≤ μ_g⁻¹ := norm_ringInverse_partialHessYY_le hμ_g hconv hg y
  have hS_le : ‖S‖ ≤ 1 - μ_g / L_g :=
    norm_id_sub_inv_smul_partialHessYY_le hμ_g hμL hconv hg hlip y
  have h1S : (1 : F →L[ℝ] F) - S = L_g⁻¹ • H := by
    change ContinuousLinearMap.id ℝ F - (ContinuousLinearMap.id ℝ F - L_g⁻¹ • H) = L_g⁻¹ • H
    abel
  have htelesc : Ring.inverse H - ∑ k ∈ Finset.range K, L_g⁻¹ • S ^ k =
      S ^ K * Ring.inverse H := by
    have hmulH : (∑ k ∈ Finset.range K, L_g⁻¹ • S ^ k) * H = 1 - S ^ K := by
      calc (∑ k ∈ Finset.range K, L_g⁻¹ • S ^ k) * H
          = (L_g⁻¹ • ∑ k ∈ Finset.range K, S ^ k) * H := by rw [Finset.smul_sum]
        _ = (∑ k ∈ Finset.range K, S ^ k) * (L_g⁻¹ • H) := by
            rw [smul_mul_assoc, mul_smul_comm]
        _ = (∑ k ∈ Finset.range K, S ^ k) * (1 - S) := by rw [h1S]
        _ = 1 - S ^ K := geom_sum_mul_neg S K
    calc Ring.inverse H - ∑ k ∈ Finset.range K, L_g⁻¹ • S ^ k
        = Ring.inverse H - ((∑ k ∈ Finset.range K, L_g⁻¹ • S ^ k) * H) * Ring.inverse H := by
          rw [mul_assoc, Ring.mul_inverse_cancel H hunit, mul_one]
      _ = Ring.inverse H - (1 - S ^ K) * Ring.inverse H := by rw [hmulH]
      _ = S ^ K * Ring.inverse H := by rw [sub_mul, one_mul, sub_sub_cancel]
  have hdiff : partialGradX f x y -
        partialHessXY g x y (Ring.inverse H (partialGradY f x y)) -
      (partialGradX f x y -
        partialHessXY g x y ((∑ k ∈ Finset.range K, L_g⁻¹ • S ^ k) (partialGradY f x y))) =
      -(partialHessXY g x y ((S ^ K) (Ring.inverse H (partialGradY f x y)))) := by
    rw [sub_sub_sub_cancel_left, ← map_sub, ← sub_apply, ← neg_sub,
      neg_apply, map_neg, htelesc]
    rfl
  change ‖partialGradX f x y - partialHessXY g x y (Ring.inverse H (partialGradY f x y)) -
      (partialGradX f x y -
        partialHessXY g x y ((∑ k ∈ Finset.range K, L_g⁻¹ • S ^ k) (partialGradY f x y)))‖ ≤ _
  rw [hdiff, norm_neg]
  have hIv : ‖Ring.inverse H (partialGradY f x y)‖ ≤ μ_g⁻¹ * C_fy :=
    ((Ring.inverse H).le_opNorm _).trans
      (mul_le_mul hI_le hC_fy (norm_nonneg _) (inv_nonneg.mpr hμ_g.le))
  have hSK : ‖(S ^ K) (Ring.inverse H (partialGradY f x y))‖ ≤
      (1 - μ_g / L_g) ^ K * (μ_g⁻¹ * C_fy) := by
    calc ‖(S ^ K) (Ring.inverse H (partialGradY f x y))‖
        ≤ ‖S‖ ^ K * ‖Ring.inverse H (partialGradY f x y)‖ := norm_pow_clm_apply_le S K _
      _ ≤ (1 - μ_g / L_g) ^ K * (μ_g⁻¹ * C_fy) :=
          mul_le_mul (pow_le_pow_left₀ (norm_nonneg S) hS_le K) hIv (norm_nonneg _)
            (pow_nonneg (sub_nonneg.mpr ((div_le_one hL_pos).mpr hμL)) K)
  calc ‖partialHessXY g x y ((S ^ K) (Ring.inverse H (partialGradY f x y)))‖
      ≤ ‖partialHessXY g x y‖ * ‖(S ^ K) (Ring.inverse H (partialGradY f x y))‖ :=
        (partialHessXY g x y).le_opNorm _
    _ ≤ C_gxy * ((1 - μ_g / L_g) ^ K * (μ_g⁻¹ * C_fy)) :=
        mul_le_mul hC_gxy hSK (norm_nonneg _) hC_gxy0
    _ = C_gxy * C_fy / μ_g * (1 - μ_g / L_g) ^ K := by ring

end NeumannExpectation

/-! ### 3. Exact Quadratic Bias Sharpness Witness on `ℝ` -/

section RealBiasWitness

private lemma gradient_linear_real (a b x : ℝ) :
    gradient (fun z : ℝ ↦ a * z + b) x = a := by
  have hd : HasDerivAt (fun z : ℝ ↦ a * z + b) a x := by
    simpa only [mul_one, add_zero] using ((hasDerivAt_id' x).const_mul a).add_const b
  exact hd.hasGradientAt'.gradient

private lemma gradient_quad_real (a c x y : ℝ) :
    gradient (fun z : ℝ ↦ a * (z ^ 2 / 2) - c * x * z) y = a * y - c * x := by
  have hd : HasDerivAt (fun z : ℝ ↦ a * (z ^ 2 / 2) - c * x * z) (a * y - c * x) y := by
    have h1 : HasDerivAt (fun z : ℝ ↦ z ^ 2 / 2) y y := by
      simpa using (((hasDerivAt_pow 2 y).div_const 2).congr_deriv (by ring))
    have h2 : HasDerivAt (fun z : ℝ ↦ c * x * z) (c * x) y := by
      simpa only [mul_one] using (hasDerivAt_id' y).const_mul (c * x)
    exact (h1.const_mul a).sub h2
  exact hd.hasGradientAt'.gradient

/-- **Exact quadratic sharpness witness on `ℝ` under non-constant Rademacher noise**:
for `f(x, y) = y` with stochastic upper-level oracle `F(x, y; ξ) = y + σ(ξ) x` on `Fin 2`, and
`g_c(x, y) = y² / 2 - c x y` (`0 ≤ c`) with stochastic lower-level oracle
`G_c(x, y; ζ) = y² / 2 - c x y + σ(ζ) x` on `Fin 2` (`σ(0) = 1`, `σ(1) = -1`), the lower-level
minimizer `y*(x) = c x` attains equality in `norm_argMin_sub_le`,
`surrogateHypergrad f g_c x y = c`, and the bias of the `K`-truncated Neumann estimator
(`1 ≤ L_g`, `[NeZero K]`) equals `c * (1 - 1 / L_g) ^ K` identically. -/
theorem quadratic_neumann_bias_exact_real (c L_g : ℝ) (hc : 0 ≤ c) (hL : 1 ≤ L_g)
    (K : ℕ) [NeZero K] (x y x₁ x₂ : ℝ) :
    let rad : Fin 2 → ℝ := fun ξ ↦ if ξ.val = 0 then 1 else -1
    let f : ℝ → ℝ → ℝ := fun _ y' ↦ y'
    let g : ℝ → ℝ → ℝ := fun x' y' ↦ y' ^ 2 / 2 - c * x' * y'
    let fStoch : Fin 2 → ℝ → ℝ → ℝ := fun ξ x' y' ↦ y' + rad ξ * x'
    let gStoch : Fin 2 → ℝ → ℝ → ℝ := fun ζ x' y' ↦
      y' ^ 2 / 2 - c * x' * y' + rad ζ * x'
    (fStoch 0 1 0 ≠ fStoch 1 1 0) ∧
    IsMinOn (g x) univ (c * x) ∧
    ‖c * x₁ - c * x₂‖ = argMinLipConst c 1 * ‖x₁ - x₂‖ ∧
    surrogateHypergrad f g x y = c ∧
    ‖surrogateHypergrad f g x y -
      ∫ s, neumannHypergradEst fStoch gStoch L_g K x y s
        ∂neumannSampleMeasure (uniformFinMeasure 2) (uniformFinMeasure 2) K‖ =
      c * (1 - 1 / L_g) ^ K := by
  intro rad f g fStoch gStoch
  have hL_pos : 0 < L_g := lt_of_lt_of_le one_pos hL
  have hgrad_fx : ∀ x' y', partialGradX f x' y' = 0 := fun x' y' ↦ by
    rw [partialGradX_apply]
    exact (hasDerivAt_const x' y').hasGradientAt'.gradient
  have hgrad_fy : ∀ x' y', partialGradY f x' y' = 1 := fun x' y' ↦ by
    rw [partialGradY_apply]
    simpa [f] using gradient_linear_real 1 0 y'
  have hgrad_gy : ∀ x' y', gradient (g x') y' = y' - c * x' := fun x' y' ↦ by
    simpa [g] using gradient_quad_real 1 c x' y'
  have hhess_yy : ∀ x' y', partialHessYY g x' y' = ContinuousLinearMap.id ℝ ℝ := fun x' y' ↦ by
    rw [partialHessYY_apply, show gradient (g x') = fun z ↦ z - c * x' from funext (hgrad_gy x')]
    have hd : HasDerivAt (fun z : ℝ ↦ z - c * x') 1 y' := (hasDerivAt_id' y').sub_const (c * x')
    rw [hd.hasFDerivAt.fderiv]
    ext
    simp
  have hhess_xy : ∀ x' y', partialHessXY g x' y' = (-c) • ContinuousLinearMap.id ℝ ℝ :=
    fun x' y' ↦ by
      rw [partialHessXY_apply, show (fun z ↦ gradient (g z) y') = fun z ↦ y' - c * z from
        funext fun z ↦ hgrad_gy z y']
      have hd : HasDerivAt (fun z : ℝ ↦ y' - c * z) (-c) x' := by
        have hd0 : HasDerivAt (fun z : ℝ ↦ y' - c * z) (0 - c * 1) x' :=
          (hasDerivAt_const x' y').sub ((hasDerivAt_id' x').const_mul c)
        simpa only [zero_sub, mul_one] using hd0
      have hfd : fderiv ℝ (fun z : ℝ ↦ y' - c * z) x' = (-c) • ContinuousLinearMap.id ℝ ℝ := by
        rw [hd.hasFDerivAt.fderiv]
        ext
        simp
      rw [hfd, map_smul, ContinuousLinearMap.adjoint_id]
  have hsur : surrogateHypergrad f g x y = c := by
    rw [surrogateHypergrad_apply, hgrad_fx, hgrad_fy, hhess_yy, hhess_xy]
    have hinv : Ring.inverse (ContinuousLinearMap.id ℝ ℝ) = ContinuousLinearMap.id ℝ ℝ :=
      Ring.inverse_one _
    rw [hinv]
    simp
  have hmin : IsMinOn (g x) univ (c * x) := fun z _ ↦ by
    change g x (c * x) ≤ g x z
    dsimp only [g]
    have : 0 ≤ (z - c * x) ^ 2 / 2 := by positivity
    linarith
  have hfx_stoch : ∀ ξ, partialGradX (fStoch ξ) x y = rad ξ := fun ξ ↦ by
    have heq : (fun x' ↦ fStoch ξ x' y) = fun x' ↦ rad ξ * x' + y := by
      ext x'; dsimp [fStoch]; ring
    rw [partialGradX_apply, heq, gradient_linear_real]
  have hfy_stoch : ∀ ξ, partialGradY (fStoch ξ) x y = 1 := fun ξ ↦ by
    have heq : fStoch ξ x = fun y' ↦ 1 * y' + rad ξ * x := by
      ext y'; dsimp [fStoch]; ring
    rw [partialGradY_apply, heq, gradient_linear_real]
  have hgy_stoch : ∀ ζ x' y', gradient (gStoch ζ x') y' = y' - c * x' := fun ζ x' y' ↦ by
    have hd1 : HasDerivAt (fun z : ℝ ↦ z ^ 2 / 2 - c * x' * z) (y' - c * x') y' := by
      exact HasGradientAt.hasDerivAt'
        (by rw [← hgrad_gy x' y']; exact
          ((by dsimp [g]; fun_prop : DifferentiableAt ℝ (g x') y')).hasGradientAt)
    have hd2 : HasDerivAt (gStoch ζ x') (y' - c * x') y' := hd1.add_const (rad ζ * x')
    exact hd2.hasGradientAt'.gradient
  have hgxy_stoch : ∀ ζ, partialHessXY (gStoch ζ) x y = partialHessXY g x y := fun ζ ↦ by
    rw [partialHessXY_apply, partialHessXY_apply]
    have heq : (fun z ↦ gradient (gStoch ζ z) y) = fun z ↦ gradient (g z) y :=
      funext fun z ↦ by rw [hgy_stoch, hgrad_gy]
    rw [heq]
  have hgyy_stoch : ∀ ζ, partialHessYY (gStoch ζ) x y = partialHessYY g x y := fun ζ ↦ by
    rw [partialHessYY_apply, partialHessYY_apply]
    have heq : gradient (gStoch ζ x) = gradient (g x) :=
      funext fun y' ↦ by rw [hgy_stoch, hgrad_gy]
    rw [heq]
  have hexp := integral_neumannHypergradEst
    (π_f := uniformFinMeasure 2) (π_g := uniformFinMeasure 2) (K := K) (f := f) (g := g)
    L_g x y Integrable.of_finite Integrable.of_finite Integrable.of_finite Integrable.of_finite
    (by rw [integral_uniformFinMeasure, Fin.sum_univ_two, hfx_stoch, hfx_stoch, hgrad_fx];
        norm_num [rad])
    (by rw [integral_uniformFinMeasure, Fin.sum_univ_two, hfy_stoch, hfy_stoch, hgrad_fy]; norm_num)
    (by rw [integral_uniformFinMeasure, Fin.sum_univ_two, hgxy_stoch, hgxy_stoch];
        ext; simp; linarith)
    (by rw [integral_uniformFinMeasure, Fin.sum_univ_two, hgyy_stoch, hgyy_stoch];
        ext; simp; linarith)
  have hbias : surrogateHypergrad f g x y -
      ∫ s, neumannHypergradEst fStoch gStoch L_g K x y s
        ∂neumannSampleMeasure (uniformFinMeasure 2) (uniformFinMeasure 2) K =
      c * (1 - 1 / L_g) ^ K := by
    rw [hsur, hexp, hgrad_fx, hgrad_fy, hhess_xy, hhess_yy]
    simp only [zero_sub, sub_neg_eq_add, sum_apply, smul_apply,
      ContinuousLinearMap.id_apply, smul_eq_mul]
    have hpow : ∀ k : ℕ,
        ((ContinuousLinearMap.id ℝ ℝ - L_g⁻¹ • ContinuousLinearMap.id ℝ ℝ) ^ k) 1 =
        (1 - 1 / L_g) ^ k := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [_root_.pow_succ']
        change (ContinuousLinearMap.id ℝ ℝ - L_g⁻¹ • ContinuousLinearMap.id ℝ ℝ)
          (((ContinuousLinearMap.id ℝ ℝ - L_g⁻¹ • ContinuousLinearMap.id ℝ ℝ) ^ k) 1) = _
        rw [ih]
        simp only [sub_apply, ContinuousLinearMap.id_apply, smul_apply, smul_eq_mul, one_div]
        ring
    simp_rw [hpow]
    rw [← Finset.mul_sum]
    rcases eq_or_lt_of_le hL with rfl | _
    · have hKpos : 0 < K := NeZero.pos K
      rw [inv_one, one_div_one, sub_self, zero_pow hKpos.ne', mul_zero]
      have : ∑ k ∈ Finset.range K, (0 : ℝ) ^ k = 1 := by
        rcases Nat.exists_eq_succ_of_ne_zero hKpos.ne' with ⟨m, rfl⟩
        rw [Finset.sum_range_succ']
        simp
      rw [this]; ring
    · have hq_ne : (1 - 1 / L_g) ≠ 1 := by
        intro heq; have : 1 / L_g = 0 := by linarith
        exact (one_div_ne_zero hL_pos.ne') this
      rw [geom_sum_eq hq_ne K]
      field_simp [hL_pos.ne', sub_ne_zero.mpr hq_ne]
      ring
  refine ⟨by norm_num [fStoch, rad], hmin, ?_, hsur, ?_⟩
  · rw [argMinLipConst_apply, div_one, ← mul_sub, norm_mul, Real.norm_of_nonneg hc]
  · rw [hbias, Real.norm_of_nonneg (mul_nonneg hc (pow_nonneg (by
      rw [sub_nonneg, div_le_one hL_pos]; exact hL) K))]

end RealBiasWitness

end Optimization.Bilevel
