module

public import Mathlib.MeasureTheory.Function.L2Space
public import TauCeti.Analysis.InnerProductSpace.InvariantSubspace
public import PaperLib.Analysis.InnerProductSpace.NumericalRange

/-!
# Constant-Fiber Direct Integrals, Decomposable Operators, and Cho's Theorem

Constant-fiber direct integrals `DirectIntegral μ H := Lp H 2 μ`, decomposable and diagonalisable
operators, their algebraic/norm/adjoint/normality calculus, measurable-subset reducing subspaces
with isometric restriction equivalences, Cho's essential-supremum numerical radius formula, and
fiberwise numerical-radius normaloidness.

## Main declarations

- `ContinuousLinearMap.DirectIntegral`, `ContinuousLinearMap.decomposableOp`,
  `ContinuousLinearMap.IsDecomposableOperator`, `ContinuousLinearMap.diagonalisableOp`,
  `ContinuousLinearMap.IsDiagonalisableOperator`: direct integrals and decomposable/diagonalisable
  operators.
- `ContinuousLinearMap.norm_decomposableOp`, `ContinuousLinearMap.decomposableOp_eq_iff`,
  `ContinuousLinearMap.decomposableOp_mul`, `ContinuousLinearMap.decomposableOp_pow`,
  `ContinuousLinearMap.adjoint_decomposableOp`,
  `ContinuousLinearMap.isStarNormal_decomposableOp_iff`,
  `ContinuousLinearMap.isStarNormal_diagonalisableOp`,
  `ContinuousLinearMap.ae_pow_eq_smul_one_of_pow_eq_diagonalisableOp`: decomposable operator
  calculus.
- `ContinuousLinearMap.decomposableIndicatorProj`, `ContinuousLinearMap.decomposableSubspace`,
  `ContinuousLinearMap.isReducing_decomposableSubspace`,
  `ContinuousLinearMap.decomposableSubspaceEquiv`, `ContinuousLinearMap.decomposableOpRestrict`,
  `ContinuousLinearMap.numericalRadius_decomposableOp`,
  `ContinuousLinearMap.norm_decomposableOpRestrict`,
  `ContinuousLinearMap.numericalRadius_decomposableOpRestrict`: reducing subspaces and Cho's
  theorem.
- `ContinuousLinearMap.nonNormaloidLocus`, `ContinuousLinearMap.nonNormaloidSlice`,
  `ContinuousLinearMap.ae_numericalRadius_eq_norm_of_decomposableRestrict`: fiberwise normaloidness.
- `ContinuousLinearMap.exists_isDiagonalisableOperator_bool`,
  `ContinuousLinearMap.exists_isDecomposableOperator_not_isDiagonalisableOperator`,
  `ContinuousLinearMap.exists_not_isDecomposableOperator`: witnesses on `Bool` with `Measure.count`.
-/

@[expose] public section

open MeasureTheory Filter
open scoped InnerProductSpace ENNReal NNReal

namespace ContinuousLinearMap

/-! ### Constant-Fiber Direct Integral and Decomposable Operators -/

/-- The constant-fiber direct integral $\int_\Lambda^\oplus H \, d\mu$, modeled canonically as
`MeasureTheory.Lp H 2 μ`. -/
abbrev DirectIntegral {Λ : Type*} [MeasurableSpace Λ] (μ : Measure Λ) (H : Type*)
    [NormedAddCommGroup H] : Type _ :=
  MeasureTheory.Lp H 2 μ

section MemLpClosures

variable {Λ : Type*} [MeasurableSpace Λ] {μ : Measure Λ}

private lemma ae_norm_le_toReal_eLpNorm {E : Type*} [NormedAddCommGroup E] {f : Λ → E}
    (hf : MemLp f ⊤ μ) : ∀ᵐ ω ∂μ, ‖f ω‖ ≤ (eLpNorm f ⊤ μ).toReal := by
  filter_upwards [ae_le_eLpNormEssSup (f := f) (μ := μ)] with ω hω
  rw [← eLpNorm_exponent_top hf.aestronglyMeasurable] at hω
  simpa [eNorm_eq_nnNorm] using ENNReal.toReal_mono hf.eLpNorm_ne_top hω

private lemma toReal_eLpNorm_le_of_ae_norm_le {E : Type*} [NormedAddCommGroup E] {f : Λ → E}
    (hf : AEStronglyMeasurable f μ) {c : ℝ} (hc : 0 ≤ c) (hae : ∀ᵐ ω ∂μ, ‖f ω‖ ≤ c) :
    (eLpNorm f ⊤ μ).toReal ≤ c := by
  have he : eLpNorm f ⊤ μ ≤ ENNReal.ofReal c := by
    rw [eLpNorm_exponent_top hf]; exact eLpNormEssSup_le_of_ae_bound hae
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top he).trans_eq (ENNReal.toReal_ofReal hc)

/-- Pointwise evaluation of an essentially bounded operator field on an `L^2` section lies in
`L^2`. -/
lemma memLp_top_apply {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    {T : Λ → (H →L[ℂ] H)} (hT : MemLp T ⊤ μ) (f : DirectIntegral μ H) :
    MemLp (fun ω ↦ T ω (f ω)) 2 μ := by
  refine (Lp.memLp f).of_le_mul (c := (eLpNorm T ⊤ μ).toReal)
    ((isBoundedBilinearMap_apply (𝕜 := ℂ) (E := H) (F := H)).continuous.comp_aestronglyMeasurable
      (hT.aestronglyMeasurable.prodMk (Lp.aestronglyMeasurable f))) ?_
  filter_upwards [ae_norm_le_toReal_eLpNorm hT] with ω hω
  exact (le_opNorm (T ω) (f ω)).trans (mul_le_mul_of_nonneg_right hω (norm_nonneg _))

/-- Pointwise product of two essentially bounded normed-ring-valued functions is essentially
bounded. -/
lemma memLp_top_mul {R : Type*} [NormedRing R] {f g : Λ → R}
    (hf : MemLp f ⊤ μ) (hg : MemLp g ⊤ μ) : MemLp (fun ω ↦ f ω * g ω) ⊤ μ := by
  refine hg.of_le_mul (c := (eLpNorm f ⊤ μ).toReal)
    (continuous_mul.comp_aestronglyMeasurable
      (hf.aestronglyMeasurable.prodMk hg.aestronglyMeasurable)) ?_
  filter_upwards [ae_norm_le_toReal_eLpNorm hf] with ω hω
  exact (norm_mul_le (f ω) (g ω)).trans (mul_le_mul_of_nonneg_right hω (norm_nonneg _))

/-- Pointwise powers of an essentially bounded normed-ring-valued function are essentially
bounded. -/
lemma memLp_top_pow {R : Type*} [NormedRing R] {f : Λ → R} (hf : MemLp f ⊤ μ) :
    ∀ n : ℕ, MemLp (fun ω ↦ (f ω) ^ n) ⊤ μ
  | 0 => by simpa using memLp_top_const (1 : R)
  | n + 1 => by simpa [pow_succ] using memLp_top_mul (memLp_top_pow hf n) hf

/-- Multiplying `1 : H →L[ℂ] H` by an essentially bounded scalar field is essentially bounded. -/
lemma memLp_top_smul_one {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    {φ : Λ → ℂ} (hφ : MemLp φ ⊤ μ) : MemLp (fun ω ↦ φ ω • (1 : H →L[ℂ] H)) ⊤ μ :=
  hφ.of_le_mul (c := ‖(1 : H →L[ℂ] H)‖) (hφ.aestronglyMeasurable.smul aestronglyMeasurable_const)
    (.of_forall fun ω ↦ by rw [norm_smul, mul_comm])

/-- The indicator function of a measurable set is essentially bounded. -/
lemma memLp_top_indicator_one {E : Set Λ} (hE : MeasurableSet E) :
    MemLp (E.indicator (1 : Λ → ℂ)) ⊤ μ := by
  rw [memLp_iff_eLpNorm_of_ne_zero ENNReal.top_ne_zero]
  change eLpNorm (E.indicator fun _ : Λ ↦ (1 : ℂ)) ⊤ μ < ∞
  rw [eLpNorm_exponent_top (aestronglyMeasurable_const.indicator hE)]
  exact (eLpNormEssSup_indicator_const_le E (1 : ℂ)).trans_lt (by simp)

/-- Pointwise adjoints of an essentially bounded operator field on a Hilbert space are essentially
bounded. -/
lemma memLp_top_adjoint {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {T : Λ → (H →L[ℂ] H)} (hT : MemLp T ⊤ μ) :
    MemLp (fun ω ↦ (T ω).adjoint) ⊤ μ :=
  hT.of_le_mul (c := 1)
    ((ContinuousLinearMap.adjoint (𝕜 := ℂ) (E := H) (F := H)).continuous.comp_aestronglyMeasurable
      hT.aestronglyMeasurable) (.of_forall fun _ ↦ by simp)

/-- Extending an `L^2` section on `μ.restrict E` by zero outside `E` lies in `L^2(μ)`. -/
lemma memLp_indicator_of_restrict {H : Type*} [NormedAddCommGroup H] {E : Set Λ}
    (hE : MeasurableSet E) (g : DirectIntegral (μ.restrict E) H) : MemLp (E.indicator g) 2 μ := by
  rw [memLp_iff_eLpNorm_of_ne_zero two_ne_zero,
    eLpNorm_indicator_eq_eLpNorm_restrict hE.nullMeasurableSet]
  exact Lp.eLpNorm_lt_top g

end MemLpClosures

section DecomposableDef

variable {Λ H : Type*} [MeasurableSpace Λ] {μ : Measure Λ}
  [NormedAddCommGroup H] [NormedSpace ℂ H]

variable (μ) in
/-- The decomposable bounded linear operator $\int_\Lambda^\oplus T(\omega) \, d\mu$ on
`DirectIntegral μ H` induced by an essentially bounded operator field `T : Λ → (H →L[ℂ] H)`. -/
noncomputable def decomposableOp (T : Λ → (H →L[ℂ] H)) (hT : MemLp T ⊤ μ) :
    DirectIntegral μ H →L[ℂ] DirectIntegral μ H :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ (memLp_top_apply hT f).toLp (fun ω ↦ T ω (f ω))
      map_add' := fun f g ↦ Lp.ext <| by
        filter_upwards [(memLp_top_apply hT (f + g)).coeFn_toLp,
          Lp.coeFn_add ((memLp_top_apply hT f).toLp _) ((memLp_top_apply hT g).toLp _),
          (memLp_top_apply hT f).coeFn_toLp, (memLp_top_apply hT g).coeFn_toLp,
          Lp.coeFn_add f g] with ω hfg hadd hf hg hfg'
        change ((memLp_top_apply hT (f + g)).toLp (fun ω ↦ T ω ((f + g) ω))) ω =
          (((memLp_top_apply hT f).toLp _) + ((memLp_top_apply hT g).toLp _)) ω
        rw [hfg, hadd, Pi.add_apply, hf, hg, hfg', Pi.add_apply, map_add]
      map_smul' := fun c f ↦ Lp.ext <| by
        filter_upwards [(memLp_top_apply hT (c • f)).coeFn_toLp,
          Lp.coeFn_smul c ((memLp_top_apply hT f).toLp _),
          (memLp_top_apply hT f).coeFn_toLp, Lp.coeFn_smul c f] with ω hcf hsm hf hcf'
        change ((memLp_top_apply hT (c • f)).toLp (fun ω ↦ T ω ((c • f) ω))) ω =
          (c • ((memLp_top_apply hT f).toLp _)) ω
        rw [hcf, hsm, Pi.smul_apply, hf, hcf', Pi.smul_apply, map_smul] }
    (eLpNorm T ⊤ μ).toReal fun f ↦ by
      set M : ℝ := (eLpNorm T ⊤ μ).toReal
      have hM : 0 ≤ M := ENNReal.toReal_nonneg
      change ‖(memLp_top_apply hT f).toLp (fun ω ↦ T ω (f ω))‖ ≤ M * ‖f‖
      rw [Lp.norm_toLp, Lp.norm_def]
      have hsmul : eLpNorm (fun ω ↦ T ω (f ω)) 2 μ ≤ eLpNorm (fun ω ↦ M • f ω) 2 μ := by
        refine eLpNorm_mono_ae (memLp_top_apply hT f).aestronglyMeasurable ?_
        filter_upwards [ae_norm_le_toReal_eLpNorm hT] with ω hω
        rw [norm_smul, Real.norm_of_nonneg hM]
        exact (le_opNorm (T ω) (f ω)).trans (mul_le_mul_of_nonneg_right hω (norm_nonneg _))
      have hmono : eLpNorm (fun ω ↦ T ω (f ω)) 2 μ ≤ ENNReal.ofReal M * eLpNorm f 2 μ :=
        hsmul.trans <| by
          simpa [Pi.smul_def, Real.eNorm_eq_ofReal hM] using
            (eLpNorm_const_smul M (f : Λ → H) 2 μ).le
      exact (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (Lp.eLpNorm_ne_top f)) hmono).trans_eq <| by
          rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hM]

lemma decomposableOp_apply_eq_toLp (T : Λ → (H →L[ℂ] H)) (hT : MemLp T ⊤ μ)
    (f : DirectIntegral μ H) :
    decomposableOp μ T hT f = (memLp_top_apply hT f).toLp (fun ω ↦ T ω (f ω)) := rfl

lemma decomposableOp_apply_ae (T : Λ → (H →L[ℂ] H)) (hT : MemLp T ⊤ μ) (f : DirectIntegral μ H) :
    ∀ᵐ ω ∂μ, (decomposableOp μ T hT f) ω = T ω (f ω) := (memLp_top_apply hT f).coeFn_toLp

/-- Upper operator-norm bound `‖decomposableOp μ T hT‖ ≤ (eLpNorm T ⊤ μ).toReal`. -/
theorem norm_decomposableOp_le (T : Λ → (H →L[ℂ] H)) (hT : MemLp T ⊤ μ) :
    ‖decomposableOp μ T hT‖ ≤ (eLpNorm T ⊤ μ).toReal :=
  LinearMap.mkContinuous_norm_le _ ENNReal.toReal_nonneg _

lemma decomposableOp_congr_ae {S T : Λ → (H →L[ℂ] H)} (hS : MemLp S ⊤ μ) (hT : MemLp T ⊤ μ)
    (hST : S =ᵐ[μ] T) : decomposableOp μ S hS = decomposableOp μ T hT :=
  ContinuousLinearMap.ext fun f ↦ Lp.ext <| by
    filter_upwards [decomposableOp_apply_ae S hS f, decomposableOp_apply_ae T hT f, hST]
      with ω h1 h2 h3
    rw [h1, h2, h3]

variable (μ) in
/-- Predicate asserting that a bounded operator on `DirectIntegral μ H` is decomposable. -/
def IsDecomposableOperator (A : DirectIntegral μ H →L[ℂ] DirectIntegral μ H) : Prop :=
  ∃ (T : Λ → (H →L[ℂ] H)) (hT : MemLp T ⊤ μ), A = decomposableOp μ T hT

@[simp, grind =]
lemma isDecomposableOperator_iff {A : DirectIntegral μ H →L[ℂ] DirectIntegral μ H} :
    IsDecomposableOperator μ A ↔
      ∃ (T : Λ → (H →L[ℂ] H)) (hT : MemLp T ⊤ μ), A = decomposableOp μ T hT := Iff.rfl

lemma isDecomposableOperator_decomposableOp (T : Λ → (H →L[ℂ] H)) (hT : MemLp T ⊤ μ) :
    IsDecomposableOperator μ (decomposableOp μ T hT) := ⟨T, hT, rfl⟩

variable (μ) in
/-- The diagonalisable operator induced by an essentially bounded scalar field `φ : Λ → ℂ`,
acting fiberwise by scalar multiplication `φ ω • 1`. -/
noncomputable def diagonalisableOp (φ : Λ → ℂ) (hφ : MemLp φ ⊤ μ) :
    DirectIntegral μ H →L[ℂ] DirectIntegral μ H :=
  decomposableOp μ (fun ω ↦ φ ω • (1 : H →L[ℂ] H)) (memLp_top_smul_one hφ)

lemma diagonalisableOp_def (φ : Λ → ℂ) (hφ : MemLp φ ⊤ μ) :
    diagonalisableOp μ (H := H) φ hφ =
      decomposableOp μ (fun ω ↦ φ ω • (1 : H →L[ℂ] H)) (memLp_top_smul_one hφ) := rfl

lemma diagonalisableOp_apply_ae (φ : Λ → ℂ) (hφ : MemLp φ ⊤ μ) (f : DirectIntegral μ H) :
    ∀ᵐ ω ∂μ, (diagonalisableOp μ φ hφ f) ω = φ ω • f ω := by
  rw [diagonalisableOp_def]
  filter_upwards [decomposableOp_apply_ae (fun ω ↦ φ ω • (1 : H →L[ℂ] H))
    (memLp_top_smul_one hφ) f] with ω hω
  simpa using hω

lemma diagonalisableOp_congr_ae {φ ψ : Λ → ℂ} (hφ : MemLp φ ⊤ μ) (hψ : MemLp ψ ⊤ μ)
    (h : φ =ᵐ[μ] ψ) : diagonalisableOp μ (H := H) φ hφ = diagonalisableOp μ ψ hψ :=
  decomposableOp_congr_ae _ _ (h.mono fun _ hω ↦ by simp [hω])

variable (μ) in
/-- Predicate asserting that a bounded operator on `DirectIntegral μ H` is diagonalisable. -/
def IsDiagonalisableOperator (A : DirectIntegral μ H →L[ℂ] DirectIntegral μ H) : Prop :=
  ∃ (φ : Λ → ℂ) (hφ : MemLp φ ⊤ μ), A = diagonalisableOp μ φ hφ

@[simp, grind =]
lemma isDiagonalisableOperator_iff {A : DirectIntegral μ H →L[ℂ] DirectIntegral μ H} :
    IsDiagonalisableOperator μ A ↔
      ∃ (φ : Λ → ℂ) (hφ : MemLp φ ⊤ μ), A = diagonalisableOp μ φ hφ := Iff.rfl

lemma isDiagonalisableOperator_diagonalisableOp (φ : Λ → ℂ) (hφ : MemLp φ ⊤ μ) :
    IsDiagonalisableOperator μ (diagonalisableOp μ (H := H) φ hφ) := ⟨φ, hφ, rfl⟩

/-- Every diagonalisable operator is decomposable. -/
lemma IsDiagonalisableOperator.isDecomposableOperator
    {A : DirectIntegral μ H →L[ℂ] DirectIntegral μ H} (hA : IsDiagonalisableOperator μ A) :
    IsDecomposableOperator μ A := by
  obtain ⟨φ, hφ, rfl⟩ := hA; exact ⟨fun ω ↦ φ ω • (1 : H →L[ℂ] H), memLp_top_smul_one hφ, rfl⟩

end DecomposableDef

/-! ### Decomposable Operator Calculus -/

section Calculus

variable {Λ H : Type*} [MeasurableSpace Λ] {μ : Measure Λ}
  [NormedAddCommGroup H] [NormedSpace ℂ H]

private lemma ae_le_of_lipschitz_of_no_pos_measure_ball [SigmaFinite μ]
    {T : Λ → (H →L[ℂ] H)} (hT : AEStronglyMeasurable T μ)
    (φ : (H →L[ℂ] H) → ℝ) (hφ : LipschitzWith 1 φ) (c : ℝ)
    (hcontra : ∀ (A : H →L[ℂ] H) (ε : ℝ), 0 < ε → c + 2 * ε < φ A →
      ∀ (F : Set Λ), MeasurableSet F → 0 < μ F → μ F ≠ ⊤ →
        (∀ᵐ ω ∂(μ.restrict F), ‖T ω - A‖ < ε) → False) :
    ∀ᵐ ω ∂μ, φ (T ω) ≤ c := by
  set T' := hT.mk T
  have hT'_sm : StronglyMeasurable T' := hT.stronglyMeasurable_mk
  have hTT' : T =ᵐ[μ] T' := hT.ae_eq_mk
  suffices h' : ∀ᵐ ω ∂μ, φ (T' ω) ≤ c by filter_upwards [hTT', h'] with ω h1 h2; rwa [h1]
  rw [ae_iff]; obtain ⟨D, hD_count, hD_dense⟩ := hT'_sm.isSeparable_range
  have hsub : {ω | ¬ φ (T' ω) ≤ c} ⊆ ⋃ A ∈ D, ⋃ m : ℕ,
      if c + 2 * ((1 : ℝ) / ((m : ℝ) + 1)) < φ A then
        {ω | ‖T' ω - A‖ < (1 : ℝ) / ((m : ℝ) + 1)} else ∅ := by
    intro ω hω; simp only [Set.mem_ofPred_eq, not_le] at hω
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt (show 0 < (φ (T' ω) - c) / 3 by linarith)
    set ε : ℝ := (1 : ℝ) / ((m : ℝ) + 1)
    obtain ⟨A, hAD, hdist⟩ := Metric.mem_closure_iff.mp (hD_dense (Set.mem_range_self ω)) ε
      (by positivity)
    rw [dist_eq_norm] at hdist
    have hlip : |φ (T' ω) - φ A| ≤ ‖T' ω - A‖ := by
      simpa [Real.dist_eq, dist_eq_norm] using hφ.dist_le_mul (T' ω) A
    have hφA : c + 2 * ε < φ A := by linarith [(le_abs_self _).trans hlip]
    simp only [Set.mem_iUnion, exists_prop]
    exact ⟨A, hAD, m, by rw [ite_eq_left_iff.mpr fun h ↦ absurd hφA h]; exact hdist⟩
  refine measure_mono_null hsub ((measure_biUnion_null_iff hD_count).mpr fun A _ ↦
    measure_iUnion_null fun m ↦ ?_)
  set ε : ℝ := (1 : ℝ) / ((m : ℝ) + 1)
  by_cases hφA : c + 2 * ε < φ A
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hφA h]
    have hE_meas : MeasurableSet {ω | ‖T' ω - A‖ < ε} :=
      ((continuous_norm.comp (continuous_id.sub continuous_const)).comp_stronglyMeasurable
        hT'_sm).measurable measurableSet_Iio
    by_contra hE_ne
    obtain ⟨F, hF_meas, hFE, hF_pos, hF_lt⟩ :=
      Measure.exists_subset_measure_lt_top (μ := μ) hE_meas (r := 0) (pos_iff_ne_zero.mpr hE_ne)
    exact hcontra A ε (by positivity) hφA F hF_meas hF_pos hF_lt.ne <| by
      filter_upwards [ae_restrict_of_ae hTT', ae_restrict_mem hF_meas] with ω h1 h2
      rw [h1]; exact hFE h2
  · simp [hφA]

/-- The operator norm of a decomposable operator on a `σ`-finite measure space equals the
essential supremum of the fiber operator norms:
`‖decomposableOp μ T hT‖ = (eLpNorm T ⊤ μ).toReal`. -/
theorem norm_decomposableOp [SigmaFinite μ] (T : Λ → (H →L[ℂ] H)) (hT : MemLp T ⊤ μ) :
    ‖decomposableOp μ T hT‖ = (eLpNorm T ⊤ μ).toReal := by
  refine le_antisymm (norm_decomposableOp_le T hT)
    (toReal_eLpNorm_le_of_ae_norm_le hT.aestronglyMeasurable (norm_nonneg _) ?_)
  set M : ℝ := ‖decomposableOp μ T hT‖
  refine ae_le_of_lipschitz_of_no_pos_measure_ball hT.aestronglyMeasurable norm
    (LipschitzWith.of_dist_le_mul fun A B ↦ by
      simpa [Real.dist_eq, dist_eq_norm] using abs_norm_sub_norm_le A B)
    M fun A ε hε hA F hF hF_pos hF_top hball ↦ ?_
  have hex : ∃ x : H, (M + 2 * ε) * ‖x‖ < ‖A x‖ := by
    by_contra hall; push Not at hall
    linarith [opNorm_le_bound A (by linarith [norm_nonneg (decomposableOp μ T hT)]) hall]
  obtain ⟨x, hx⟩ := hex
  have hx_ne : x ≠ 0 := by rintro rfl; simp at hx
  set v : H := ((‖x‖ : ℂ)⁻¹) • x
  have hv_norm : ‖v‖ = 1 := by
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg x),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx_ne)]
  have hAv : M + 2 * ε < ‖A v‖ := by
    rw [map_smul, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg x)]
    exact (lt_inv_mul_iff₀ (norm_pos_iff.mpr hx_ne)).mpr (by simpa [mul_comm] using hx)
  set f : DirectIntegral μ H := indicatorConstLp 2 hF hF_top v
  have hf_pos : 0 < ‖f‖ := by
    rw [norm_indicatorConstLp two_ne_zero ENNReal.ofNat_ne_top]
    simpa [hv_norm, Measure.real] using Real.rpow_pos_of_pos
      (ENNReal.toReal_pos hF_pos.ne' hF_top) ((1 : ℝ) / 2)
  have hMε : 0 ≤ M + ε := by linarith [norm_nonneg (decomposableOp μ T hT)]
  have hle_ae : ∀ᵐ ω ∂μ, ‖(M + ε) • f ω‖ ≤ ‖(decomposableOp μ T hT f) ω‖ := by
    filter_upwards [decomposableOp_apply_ae T hT f,
      indicatorConstLp_coeFn (p := 2) (hs := hF) (hμs := hF_top) (c := v),
      (ae_restrict_iff' hF).mp hball] with ω hTf hfω hωF
    rw [hTf, hfω]
    by_cases hmem : ω ∈ F
    · simp only [Set.indicator_of_mem hmem, norm_smul, Real.norm_of_nonneg hMε, hv_norm, mul_one]
      have hdiff : ‖A v - T ω v‖ ≤ ‖T ω - A‖ := by
        rw [norm_sub_rev, ← sub_apply]; simpa [hv_norm] using le_opNorm (T ω - A) v
      linarith [norm_sub_norm_le (A v) (T ω v), hωF hmem]
    · simp [Set.indicator_of_notMem hmem]
  have hnorm_ge : (M + ε) * ‖f‖ ≤ ‖decomposableOp μ T hT f‖ := by
    have h1 := eLpNorm_mono_ae (p := 2) ((Lp.aestronglyMeasurable f).const_smul (M + ε)) hle_ae
    rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal hMε] at h1
    have h3 := ENNReal.toReal_mono (Lp.eLpNorm_ne_top _) h1
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hMε] at h3; simpa [Lp.norm_def] using h3
  nlinarith [le_opNorm (decomposableOp μ T hT) f]

/-- Two decomposable operators on a `σ`-finite measure space are equal if and only if their
operator fields agree almost everywhere. -/
theorem decomposableOp_eq_iff [SigmaFinite μ] {S T : Λ → (H →L[ℂ] H)}
    (hS : MemLp S ⊤ μ) (hT : MemLp T ⊤ μ) :
    decomposableOp μ S hS = decomposableOp μ T hT ↔ S =ᵐ[μ] T := by
  refine ⟨fun h ↦ ?_, decomposableOp_congr_ae hS hT⟩
  have hsub : decomposableOp μ (S - T) (hS.sub hT) = 0 :=
    ContinuousLinearMap.ext fun f ↦ Lp.ext <| by
      filter_upwards [decomposableOp_apply_ae (S - T) (hS.sub hT) f,
        decomposableOp_apply_ae S hS f, decomposableOp_apply_ae T hT f,
        Lp.coeFn_zero H 2 μ] with ω h1 h2 h3 h0
      have hSTf : decomposableOp μ S hS f = decomposableOp μ T hT f := by rw [h]
      rw [h1, Pi.sub_apply, sub_apply, ← h2, ← h3, hSTf, sub_self]; simpa using h0.symm
  have hnorm0 : (eLpNorm (S - T) ⊤ μ).toReal = 0 := by
    rw [← norm_decomposableOp (S - T) (hS.sub hT), hsub, norm_zero]
  have he0 : eLpNorm (S - T) ⊤ μ = 0 :=
    (ENNReal.toReal_eq_zero_iff _).mp hnorm0 |>.resolve_right (hS.sub hT).eLpNorm_ne_top
  exact ((eLpNorm_eq_zero_iff ENNReal.top_ne_zero).mp he0).mono fun _ hω ↦ sub_eq_zero.mp hω

/-- The zero operator field induces the zero decomposable operator. -/
@[simp]
theorem decomposableOp_zero : decomposableOp μ (0 : Λ → (H →L[ℂ] H)) MemLp.zero = 0 :=
  ContinuousLinearMap.ext fun f ↦ Lp.ext <| by
    filter_upwards [decomposableOp_apply_ae (0 : Λ → (H →L[ℂ] H)) MemLp.zero f,
      Lp.coeFn_zero H 2 μ] with ω h1 h0
    simpa [h1] using h0.symm

/-- The constant identity operator field induces the identity decomposable operator. -/
@[simp]
theorem decomposableOp_one :
    decomposableOp μ (fun _ : Λ ↦ (1 : H →L[ℂ] H)) (memLp_top_const 1) = 1 :=
  ContinuousLinearMap.ext fun f ↦ Lp.ext <| by
    filter_upwards [decomposableOp_apply_ae (fun _ : Λ ↦ (1 : H →L[ℂ] H))
      (memLp_top_const 1) f] with ω h1
    simpa using h1

/-- Addition of decomposable operators corresponds to pointwise addition of operator fields. -/
theorem decomposableOp_add {S T : Λ → (H →L[ℂ] H)} (hS : MemLp S ⊤ μ) (hT : MemLp T ⊤ μ) :
    decomposableOp μ S hS + decomposableOp μ T hT =
      decomposableOp μ (fun ω ↦ S ω + T ω) (hS.add hT) :=
  ContinuousLinearMap.ext fun f ↦ Lp.ext <| by
    filter_upwards [Lp.coeFn_add (decomposableOp μ S hS f) (decomposableOp μ T hT f),
      decomposableOp_apply_ae S hS f, decomposableOp_apply_ae T hT f,
      decomposableOp_apply_ae (fun ω ↦ S ω + T ω) (hS.add hT) f] with ω h1 h2 h3 h4
    rw [add_apply, h1, Pi.add_apply, h2, h3, h4, add_apply]

/-- Scalar multiplication of a decomposable operator corresponds to pointwise scaling. -/
theorem decomposableOp_smul (c : ℂ) {T : Λ → (H →L[ℂ] H)} (hT : MemLp T ⊤ μ) :
    c • decomposableOp μ T hT = decomposableOp μ (fun ω ↦ c • T ω) (hT.const_smul c) :=
  ContinuousLinearMap.ext fun f ↦ Lp.ext <| by
    filter_upwards [Lp.coeFn_smul c (decomposableOp μ T hT f), decomposableOp_apply_ae T hT f,
      decomposableOp_apply_ae (fun ω ↦ c • T ω) (hT.const_smul c) f] with ω h1 h2 h3
    rw [smul_apply, h1, Pi.smul_apply, h2, h3, smul_apply]

/-- Subtraction of decomposable operators corresponds to pointwise subtraction. -/
theorem decomposableOp_sub {S T : Λ → (H →L[ℂ] H)} (hS : MemLp S ⊤ μ) (hT : MemLp T ⊤ μ) :
    decomposableOp μ S hS - decomposableOp μ T hT =
      decomposableOp μ (fun ω ↦ S ω - T ω) (hS.sub hT) := by
  rw [sub_eq_add_neg, ← neg_one_smul ℂ (decomposableOp μ T hT), decomposableOp_smul,
    decomposableOp_add]
  exact decomposableOp_congr_ae _ _ (.of_forall fun _ ↦ by simp [sub_eq_add_neg])

/-- Composition of decomposable operators corresponds to pointwise composition. -/
theorem decomposableOp_mul {T S : Λ → (H →L[ℂ] H)} (hT : MemLp T ⊤ μ) (hS : MemLp S ⊤ μ) :
    decomposableOp μ T hT * decomposableOp μ S hS =
      decomposableOp μ (fun ω ↦ T ω * S ω) (memLp_top_mul hT hS) :=
  ContinuousLinearMap.ext fun f ↦ Lp.ext <| by
    filter_upwards [decomposableOp_apply_ae T hT (decomposableOp μ S hS f),
      decomposableOp_apply_ae S hS f,
      decomposableOp_apply_ae (fun ω ↦ T ω * S ω) (memLp_top_mul hT hS) f] with ω h1 h2 h3
    rw [mul_apply_eq_comp, h1, h2, h3, mul_apply_eq_comp]

/-- Natural-number powers of a decomposable operator correspond to pointwise powers. -/
theorem decomposableOp_pow {T : Λ → (H →L[ℂ] H)} (hT : MemLp T ⊤ μ) (n : ℕ) :
    (decomposableOp μ T hT) ^ n = decomposableOp μ (fun ω ↦ (T ω) ^ n) (memLp_top_pow hT n) := by
  induction n with
  | zero =>
    rw [pow_zero]; exact (decomposableOp_one (μ := μ) (H := H)).symm.trans
      (decomposableOp_congr_ae _ _ (.of_forall fun _ ↦ by simp))
  | succ n ih =>
    rw [pow_succ, ih, decomposableOp_mul]
    exact decomposableOp_congr_ae _ _ (.of_forall fun _ ↦ (pow_succ _ _).symm)

/-- Every diagonalisable operator commutes with every decomposable operator. -/
theorem commute_diagonalisableOp_decomposableOp {φ : Λ → ℂ} (hφ : MemLp φ ⊤ μ)
    {T : Λ → (H →L[ℂ] H)} (hT : MemLp T ⊤ μ) :
    Commute (diagonalisableOp μ φ hφ) (decomposableOp μ T hT) := by
  rw [Commute, SemiconjBy, diagonalisableOp_def, decomposableOp_mul, decomposableOp_mul]
  exact decomposableOp_congr_ae _ _ (.of_forall fun _ ↦ by simp)

/-- Product of diagonalisable operators corresponds to pointwise scalar multiplication. -/
theorem diagonalisableOp_mul {φ ψ : Λ → ℂ} (hφ : MemLp φ ⊤ μ) (hψ : MemLp ψ ⊤ μ) :
    diagonalisableOp μ (H := H) φ hφ * diagonalisableOp μ ψ hψ =
      diagonalisableOp μ (fun ω ↦ φ ω * ψ ω) (memLp_top_mul hφ hψ) := by
  rw [diagonalisableOp_def, diagonalisableOp_def, diagonalisableOp_def, decomposableOp_mul]
  exact decomposableOp_congr_ae _ _
    (.of_forall fun _ ↦ by dsimp only; rw [smul_mul_smul_comm, one_mul])

/-- Powers of a diagonalisable operator correspond to pointwise powers of the scalar field. -/
theorem diagonalisableOp_pow {φ : Λ → ℂ} (hφ : MemLp φ ⊤ μ) (n : ℕ) :
    (diagonalisableOp μ (H := H) φ hφ) ^ n =
      diagonalisableOp μ (fun ω ↦ (φ ω) ^ n) (memLp_top_pow hφ n) := by
  rw [diagonalisableOp_def, diagonalisableOp_def, decomposableOp_pow]
  exact decomposableOp_congr_ae _ _ (.of_forall fun _ ↦ by simp [smul_pow])

/-- If `(decomposableOp μ T hT) ^ n = diagonalisableOp μ φ hφ` on a `σ`-finite measure space, then
`(T ω) ^ n = φ ω • 1` almost everywhere. -/
theorem ae_pow_eq_smul_one_of_pow_eq_diagonalisableOp [SigmaFinite μ]
    {T : Λ → (H →L[ℂ] H)} (hT : MemLp T ⊤ μ) {φ : Λ → ℂ} (hφ : MemLp φ ⊤ μ) {n : ℕ}
    (h : (decomposableOp μ T hT) ^ n = diagonalisableOp μ φ hφ) :
    ∀ᵐ ω ∂μ, (T ω) ^ n = φ ω • (1 : H →L[ℂ] H) := by
  rw [decomposableOp_pow, diagonalisableOp_def, decomposableOp_eq_iff] at h; exact h

end Calculus

section AdjointNormal

variable {Λ H : Type*} [MeasurableSpace Λ] {μ : Measure Λ}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The Hilbert-space adjoint of a decomposable operator is the decomposable operator of the
pointwise adjoint field. -/
theorem adjoint_decomposableOp {T : Λ → (H →L[ℂ] H)} (hT : MemLp T ⊤ μ) :
    (decomposableOp μ T hT).adjoint =
      decomposableOp μ (fun ω ↦ (T ω).adjoint) (memLp_top_adjoint hT) := by
  symm; rw [eq_adjoint_iff]; intro f g; rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [decomposableOp_apply_ae (fun ω ↦ (T ω).adjoint) (memLp_top_adjoint hT) f,
    decomposableOp_apply_ae T hT g] with ω h1 h2
  rw [h1, h2, adjoint_inner_left]

/-- A decomposable operator on a `σ`-finite direct integral of Hilbert spaces is normal iff its
fibers are normal almost everywhere. -/
theorem isStarNormal_decomposableOp_iff [SigmaFinite μ] {T : Λ → (H →L[ℂ] H)}
    (hT : MemLp T ⊤ μ) : IsStarNormal (decomposableOp μ T hT) ↔ ∀ᵐ ω ∂μ, IsStarNormal (T ω) := by
  have hiff : IsStarNormal (decomposableOp μ T hT) ↔
      (decomposableOp μ T hT).adjoint * decomposableOp μ T hT =
        decomposableOp μ T hT * (decomposableOp μ T hT).adjoint :=
    ⟨fun h ↦ h.star_comm_self, fun h ↦ ⟨h⟩⟩
  rw [hiff, adjoint_decomposableOp, decomposableOp_mul, decomposableOp_mul, decomposableOp_eq_iff]
  exact ⟨fun h ↦ h.mono fun _ hω ↦ ⟨hω⟩, fun h ↦ h.mono fun _ hω ↦ hω.star_comm_self⟩

/-- Every diagonalisable operator on a direct integral of Hilbert spaces is normal. -/
theorem isStarNormal_diagonalisableOp {φ : Λ → ℂ} (hφ : MemLp φ ⊤ μ) :
    IsStarNormal (diagonalisableOp μ (H := H) φ hφ) := by
  refine ⟨?_⟩
  change (diagonalisableOp μ (H := H) φ hφ).adjoint * diagonalisableOp μ (H := H) φ hφ =
    diagonalisableOp μ (H := H) φ hφ * (diagonalisableOp μ (H := H) φ hφ).adjoint
  rw [diagonalisableOp_def, adjoint_decomposableOp, decomposableOp_mul, decomposableOp_mul]
  exact decomposableOp_congr_ae _ _ (.of_forall fun _ ↦ by simp)

end AdjointNormal

/-! ### Measurable-Subset Reducing Subspaces and Cho's Numerical Radius Theorem -/

section ReducingSubspaces

variable {Λ H : Type*} [MeasurableSpace Λ] {μ : Measure Λ}
  [NormedAddCommGroup H] [NormedSpace ℂ H]

variable (μ) in
/-- Multiplication by the indicator of a measurable set `E` on `DirectIntegral μ H`. -/
noncomputable def decomposableIndicatorProj {E : Set Λ} (hE : MeasurableSet E) :
    DirectIntegral μ H →L[ℂ] DirectIntegral μ H :=
  diagonalisableOp μ (E.indicator (1 : Λ → ℂ)) (memLp_top_indicator_one hE)

lemma decomposableIndicatorProj_def {E : Set Λ} (hE : MeasurableSet E) :
    decomposableIndicatorProj μ (H := H) hE =
      diagonalisableOp μ (E.indicator (1 : Λ → ℂ)) (memLp_top_indicator_one hE) := rfl

lemma decomposableIndicatorProj_apply_ae {E : Set Λ} (hE : MeasurableSet E)
    (f : DirectIntegral μ H) : ∀ᵐ ω ∂μ, (decomposableIndicatorProj μ hE f) ω = E.indicator f ω := by
  rw [decomposableIndicatorProj_def]
  filter_upwards [diagonalisableOp_apply_ae (E.indicator (1 : Λ → ℂ))
    (memLp_top_indicator_one hE) f] with ω hω
  rw [hω]; by_cases h : ω ∈ E <;> simp [h]

lemma isIdempotentElem_decomposableIndicatorProj {E : Set Λ} (hE : MeasurableSet E) :
    IsIdempotentElem (decomposableIndicatorProj μ (H := H) hE) := by
  change decomposableIndicatorProj μ hE * decomposableIndicatorProj μ hE =
    decomposableIndicatorProj μ hE
  rw [decomposableIndicatorProj_def, diagonalisableOp_mul]
  exact diagonalisableOp_congr_ae _ _ (.of_forall fun ω ↦ by by_cases h : ω ∈ E <;> simp [h])

lemma commute_decomposableIndicatorProj_decomposableOp {E : Set Λ} (hE : MeasurableSet E)
    (T : Λ → (H →L[ℂ] H)) (hT : MemLp T ⊤ μ) :
    Commute (decomposableIndicatorProj μ hE) (decomposableOp μ T hT) :=
  commute_diagonalisableOp_decomposableOp (memLp_top_indicator_one hE) hT

variable (μ) in
/-- The closed subspace of `DirectIntegral μ H` consisting of sections supported a.e. on `E`,
defined as `ker (1 - decomposableIndicatorProj μ hE)`. -/
noncomputable def decomposableSubspace {E : Set Λ} (hE : MeasurableSet E) :
    Submodule ℂ (DirectIntegral μ H) :=
  LinearMap.ker ((1 : DirectIntegral μ H →L[ℂ] DirectIntegral μ H) -
    decomposableIndicatorProj μ (H := H) hE).toLinearMap

lemma decomposableSubspace_def {E : Set Λ} (hE : MeasurableSet E) :
    decomposableSubspace μ (H := H) hE = LinearMap.ker
      ((1 : DirectIntegral μ H →L[ℂ] DirectIntegral μ H) -
        decomposableIndicatorProj μ (H := H) hE).toLinearMap := rfl

@[simp, grind =]
lemma mem_decomposableSubspace_iff {E : Set Λ} (hE : MeasurableSet E) {f : DirectIntegral μ H} :
    f ∈ decomposableSubspace μ hE ↔ decomposableIndicatorProj μ hE f = f := by
  simp only [decomposableSubspace_def, LinearMap.mem_ker, coe_coe,
    sub_apply, one_def, id_apply, sub_eq_zero]
  exact eq_comm

lemma mem_decomposableSubspace_iff_ae {E : Set Λ} (hE : MeasurableSet E) {f : DirectIntegral μ H} :
    f ∈ decomposableSubspace μ hE ↔ ∀ᵐ ω ∂μ, ω ∉ E → f ω = 0 := by
  rw [mem_decomposableSubspace_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ Lp.ext ?_⟩
  · filter_upwards [decomposableIndicatorProj_apply_ae hE f] with ω hω hnot
    rw [← h, hω, Set.indicator_of_notMem hnot]
  · filter_upwards [decomposableIndicatorProj_apply_ae hE f, h] with ω hω hnot
    rw [hω]; by_cases hmem : ω ∈ E <;> simp [hmem, hnot]

lemma isClosed_decomposableSubspace {E : Set Λ} (hE : MeasurableSet E) :
    IsClosed (decomposableSubspace μ (H := H) hE : Set (DirectIntegral μ H)) := by
  convert isClosed_singleton (x := (0 : DirectIntegral μ H)) |>.preimage
    (ContinuousLinearMap.continuous ((1 : DirectIntegral μ H →L[ℂ] DirectIntegral μ H) -
      decomposableIndicatorProj μ (H := H) hE))
  ext f; simp [decomposableSubspace_def]

/-- When `H` is complete, `decomposableSubspace μ hE` is a complete closed subspace of
`DirectIntegral μ H`. -/
instance instCompleteSpaceDecomposableSubspace [CompleteSpace H] {E : Set Λ}
    (hE : MeasurableSet E) : CompleteSpace (decomposableSubspace μ (H := H) hE) :=
  (isClosed_decomposableSubspace hE).completeSpace_coe

lemma decomposableOp_mem_decomposableSubspace {E : Set Λ} (hE : MeasurableSet E)
    (T : Λ → (H →L[ℂ] H)) (hT : MemLp T ⊤ μ) {f : DirectIntegral μ H}
    (hf : f ∈ decomposableSubspace μ hE) :
    decomposableOp μ T hT f ∈ decomposableSubspace μ hE := by
  rw [mem_decomposableSubspace_iff] at hf ⊢
  have hcomm := congrArg (fun A : DirectIntegral μ H →L[ℂ] DirectIntegral μ H ↦ A f)
    (commute_decomposableIndicatorProj_decomposableOp hE T hT).eq
  simpa [mul_apply, hf] using hcomm

omit [NormedSpace ℂ H] in
private lemma indicator_ae_eq_of_ae_restrict {E : Set Λ} (hE : MeasurableSet E)
    {g₁ g₂ : Λ → H} (h : g₁ =ᵐ[μ.restrict E] g₂) : E.indicator g₁ =ᵐ[μ] E.indicator g₂ := by
  filter_upwards [(ae_restrict_iff' hE).mp h] with ω hω
  by_cases hmem : ω ∈ E <;> simp [hmem, hω]

variable (μ) in
/-- Canonical linear isometry equivalence identifying `decomposableSubspace μ hE` with
`DirectIntegral (μ.restrict E) H`. -/
noncomputable def decomposableSubspaceEquiv {E : Set Λ} (hE : MeasurableSet E) :
    decomposableSubspace μ (H := H) hE ≃ₗᵢ[ℂ] DirectIntegral (μ.restrict E) H where
  toFun f := ((Lp.memLp f.val).restrict E).toLp f.val
  invFun g := ⟨(memLp_indicator_of_restrict hE g).toLp (E.indicator g),
    (mem_decomposableSubspace_iff_ae hE).mpr <| by
      filter_upwards [(memLp_indicator_of_restrict hE g).coeFn_toLp] with ω hω hnot
      simp [hω, hnot]⟩
  map_add' f₁ f₂ := Lp.ext <| by
    filter_upwards [((Lp.memLp (f₁.val + f₂.val)).restrict E).coeFn_toLp,
      Lp.coeFn_add (((Lp.memLp f₁.val).restrict E).toLp f₁.val)
        (((Lp.memLp f₂.val).restrict E).toLp f₂.val),
      ((Lp.memLp f₁.val).restrict E).coeFn_toLp, ((Lp.memLp f₂.val).restrict E).coeFn_toLp,
      ae_restrict_of_ae (Lp.coeFn_add f₁.val f₂.val)] with ω h1 h2 h3 h4 h5
    change (((Lp.memLp (f₁.val + f₂.val)).restrict E).toLp (f₁.val + f₂.val)) ω =
      ((((Lp.memLp f₁.val).restrict E).toLp f₁.val) +
          (((Lp.memLp f₂.val).restrict E).toLp f₂.val)) ω
    rw [h1, h2, Pi.add_apply, h3, h4, h5, Pi.add_apply]
  map_smul' c f := Lp.ext <| by
    filter_upwards [((Lp.memLp (c • f.val)).restrict E).coeFn_toLp,
      Lp.coeFn_smul c (((Lp.memLp f.val).restrict E).toLp f.val),
      ((Lp.memLp f.val).restrict E).coeFn_toLp,
      ae_restrict_of_ae (Lp.coeFn_smul c f.val)] with ω h1 h2 h3 h4
    change (((Lp.memLp (c • f.val)).restrict E).toLp (c • f.val)) ω =
      (c • (((Lp.memLp f.val).restrict E).toLp f.val)) ω
    rw [h1, h2, Pi.smul_apply, h3, h4, Pi.smul_apply]
  left_inv f := Subtype.ext <| Lp.ext <| by
    set g : DirectIntegral (μ.restrict E) H := ((Lp.memLp f.val).restrict E).toLp f.val
    filter_upwards [(memLp_indicator_of_restrict hE g).coeFn_toLp,
      indicator_ae_eq_of_ae_restrict hE ((Lp.memLp f.val).restrict E).coeFn_toLp,
      (mem_decomposableSubspace_iff_ae hE).mp f.property] with ω h1 h2 h3
    rw [h1, h2]; by_cases hmem : ω ∈ E <;> simp [hmem, h3]
  right_inv g := Lp.ext <| by
    set y : DirectIntegral μ H := (memLp_indicator_of_restrict hE g).toLp (E.indicator g)
    filter_upwards [((Lp.memLp y).restrict E).coeFn_toLp,
      ae_restrict_of_ae (memLp_indicator_of_restrict hE g).coeFn_toLp,
      ae_restrict_mem hE] with ω h1 h2 hmem
    change (((Lp.memLp y).restrict E).toLp y) ω = g ω
    rw [h1, h2, Set.indicator_of_mem hmem]
  norm_map' f := by
    change ‖((Lp.memLp f.val).restrict E).toLp f.val‖ = ‖f‖
    rw [Lp.norm_toLp, ← Submodule.norm_coe, Lp.norm_def]
    congr 1; rw [← eLpNorm_indicator_eq_eLpNorm_restrict hE.nullMeasurableSet]
    refine eLpNorm_congr_ae ?_
    filter_upwards [(mem_decomposableSubspace_iff_ae hE).mp f.property] with ω hω
    by_cases hmem : ω ∈ E <;> simp [hmem, hω]

lemma decomposableSubspaceEquiv_apply {E : Set Λ} (hE : MeasurableSet E)
    (f : decomposableSubspace μ (H := H) hE) :
    decomposableSubspaceEquiv μ hE f = ((Lp.memLp f.val).restrict E).toLp f.val := rfl

lemma decomposableSubspaceEquiv_symm_apply {E : Set Λ} (hE : MeasurableSet E)
    (g : DirectIntegral (μ.restrict E) H) :
    ((decomposableSubspaceEquiv μ hE).symm g : DirectIntegral μ H) =
      (memLp_indicator_of_restrict hE g).toLp (E.indicator g) := rfl

lemma decomposableSubspaceEquiv_apply_ae {E : Set Λ} (hE : MeasurableSet E)
    (f : decomposableSubspace μ (H := H) hE) :
    ∀ᵐ ω ∂(μ.restrict E), (decomposableSubspaceEquiv μ hE f) ω = f.val ω :=
  ((Lp.memLp f.val).restrict E).coeFn_toLp

lemma decomposableSubspaceEquiv_symm_apply_ae {E : Set Λ} (hE : MeasurableSet E)
    (g : DirectIntegral (μ.restrict E) H) :
    ∀ᵐ ω ∂μ, ((decomposableSubspaceEquiv μ hE).symm g).val ω = E.indicator g ω :=
  (memLp_indicator_of_restrict hE g).coeFn_toLp

variable (μ) in
/-- Restriction of `decomposableOp μ T hT` to `decomposableSubspace μ hE`. -/
noncomputable def decomposableOpRestrict {E : Set Λ} (hE : MeasurableSet E)
    (T : Λ → (H →L[ℂ] H)) (hT : MemLp T ⊤ μ) :
    decomposableSubspace μ (H := H) hE →L[ℂ] decomposableSubspace μ (H := H) hE :=
  (decomposableOp μ T hT).restrict (fun _ hf ↦ decomposableOp_mem_decomposableSubspace hE T hT hf)

lemma decomposableOpRestrict_def {E : Set Λ} (hE : MeasurableSet E)
    (T : Λ → (H →L[ℂ] H)) (hT : MemLp T ⊤ μ) :
    decomposableOpRestrict μ hE T hT =
      (decomposableOp μ T hT).restrict
        (fun _ hf ↦ decomposableOp_mem_decomposableSubspace hE T hT hf) := rfl

@[simp]
lemma coe_decomposableOpRestrict_apply {E : Set Λ} (hE : MeasurableSet E)
    (T : Λ → (H →L[ℂ] H)) (hT : MemLp T ⊤ μ) (f : decomposableSubspace μ (H := H) hE) :
    (decomposableOpRestrict μ hE T hT f : DirectIntegral μ H) = decomposableOp μ T hT f.val := rfl

lemma decomposableOpRestrict_eq_conj {E : Set Λ} (hE : MeasurableSet E)
    (T : Λ → (H →L[ℂ] H)) (hT : MemLp T ⊤ μ) :
    decomposableOpRestrict μ hE T hT =
      ((decomposableSubspaceEquiv μ (H := H) hE).symm :
        DirectIntegral (μ.restrict E) H →L[ℂ] decomposableSubspace μ (H := H) hE) ∘L
        decomposableOp (μ.restrict E) T (hT.restrict E) ∘L
        (decomposableSubspaceEquiv μ (H := H) hE :
          decomposableSubspace μ (H := H) hE →L[ℂ] DirectIntegral (μ.restrict E) H) :=
  ContinuousLinearMap.ext fun f ↦ (decomposableSubspaceEquiv μ hE).injective <| by
    simp only [comp_apply, LinearIsometryEquiv.coe_coe'', LinearIsometryEquiv.apply_symm_apply]
    refine Lp.ext ?_
    filter_upwards [decomposableSubspaceEquiv_apply_ae hE (decomposableOpRestrict μ hE T hT f),
      ae_restrict_of_ae (decomposableOp_apply_ae T hT f.val),
      decomposableOp_apply_ae T (hT.restrict E) (decomposableSubspaceEquiv μ hE f),
      decomposableSubspaceEquiv_apply_ae hE f] with ω h1 h2 h3 h4
    rw [h1, coe_decomposableOpRestrict_apply, h2, h3, h4]

/-- The operator norm of `decomposableOpRestrict μ hE T hT` on a `σ`-finite measure space equals
`(eLpNorm T ⊤ (μ.restrict E)).toReal`. -/
theorem norm_decomposableOpRestrict [SigmaFinite μ] {E : Set Λ} (hE : MeasurableSet E)
    (T : Λ → (H →L[ℂ] H)) (hT : MemLp T ⊤ μ) :
    ‖decomposableOpRestrict μ hE T hT‖ = (eLpNorm T ⊤ (μ.restrict E)).toReal := by
  rw [decomposableOpRestrict_eq_conj hE T hT, ← norm_decomposableOp T (hT.restrict E)]
  set U := decomposableSubspaceEquiv μ (H := H) hE
  set B := decomposableOp (μ.restrict E) T (hT.restrict E)
  set C := (U.symm : DirectIntegral (μ.restrict E) H →L[ℂ] decomposableSubspace μ (H := H) hE) ∘L
    B ∘L (U : decomposableSubspace μ (H := H) hE →L[ℂ] DirectIntegral (μ.restrict E) H)
  refine le_antisymm (opNorm_le_bound _ (norm_nonneg B) fun f ↦ by
    change ‖U.symm (B (U f))‖ ≤ ‖B‖ * ‖f‖; rw [U.symm.norm_map]
    simpa [U.norm_map] using le_opNorm B (U f)) (opNorm_le_bound _ (norm_nonneg C) fun g ↦ ?_)
  have h1 := le_opNorm C (U.symm g)
  have hC : C (U.symm g) = U.symm (B g) := by simp [C]
  rwa [hC, U.symm.norm_map, U.symm.norm_map] at h1

end ReducingSubspaces

section ChoNumericalRadius

variable {Λ H : Type*} [MeasurableSpace Λ] {μ : Measure Λ}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]

lemma isSymmetric_decomposableIndicatorProj {E : Set Λ} (hE : MeasurableSet E) :
    (decomposableIndicatorProj μ (H := H) hE).IsSymmetric := by
  intro f g; simp only [coe_coe, L2.inner_def]; refine integral_congr_ae ?_
  filter_upwards [decomposableIndicatorProj_apply_ae hE f,
    decomposableIndicatorProj_apply_ae hE g] with ω hf hg
  rw [hf, hg]; by_cases hmem : ω ∈ E <;> simp [hmem]

lemma isSelfAdjoint_decomposableIndicatorProj [CompleteSpace H] {E : Set Λ}
    (hE : MeasurableSet E) : IsSelfAdjoint (decomposableIndicatorProj μ (H := H) hE) :=
  isSelfAdjoint_iff_isSymmetric.mpr (isSymmetric_decomposableIndicatorProj hE)

lemma orthogonal_decomposableSubspace_eq_ker {E : Set Λ} (hE : MeasurableSet E) :
    (decomposableSubspace μ (H := H) hE)ᗮ =
      LinearMap.ker (decomposableIndicatorProj μ (H := H) hE).toLinearMap := by
  ext g; simp only [Submodule.mem_orthogonal, LinearMap.mem_ker, coe_coe]
  refine ⟨fun hg ↦ ?_, fun hg f hf ↦ ?_⟩
  · have hPg_mem : decomposableIndicatorProj μ hE g ∈ decomposableSubspace μ hE := by
      rw [mem_decomposableSubspace_iff]
      exact congrArg (fun A : DirectIntegral μ H →L[ℂ] DirectIntegral μ H ↦ A g)
        (isIdempotentElem_decomposableIndicatorProj (μ := μ) (H := H) hE)
    refine inner_self_eq_zero (𝕜 := ℂ).mp ?_
    rw [← hg _ hPg_mem, L2.inner_def, L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [decomposableIndicatorProj_apply_ae hE g] with ω hω
    rw [hω]; by_cases hmem : ω ∈ E <;> simp [hmem]
  · rw [L2.inner_def]; refine integral_eq_zero_of_ae ?_
    filter_upwards [(mem_decomposableSubspace_iff_ae hE).mp hf,
      decomposableIndicatorProj_apply_ae hE g, Lp.coeFn_zero H 2 μ] with ω hfω hgω hzero
    by_cases hmem : ω ∈ E
    · rw [hg, hzero, Set.indicator_of_mem hmem] at hgω; simp [← hgω]
    · simp [hfω hmem]

/-- For every measurable set `E`, `decomposableSubspace μ hE` reduces every decomposable
operator. -/
theorem isReducing_decomposableSubspace {E : Set Λ} (hE : MeasurableSet E)
    (T : Λ → (H →L[ℂ] H)) (hT : MemLp T ⊤ μ) :
    (decomposableSubspace μ hE).IsReducing
      (decomposableOp μ T hT : Module.End ℂ (DirectIntegral μ H)) := by
  rw [Submodule.isReducing_iff, orthogonal_decomposableSubspace_eq_ker hE]
  refine ⟨(Module.End.mem_invtSubmodule _).mpr fun _ hf ↦
    decomposableOp_mem_decomposableSubspace hE T hT hf,
    (Module.End.mem_invtSubmodule _).mpr fun g hg ↦ ?_⟩
  simp only [Submodule.mem_comap, LinearMap.mem_ker, coe_coe] at hg ⊢
  have hcomm := congrArg (fun A : DirectIntegral μ H →L[ℂ] DirectIntegral μ H ↦ A g)
    (commute_decomposableIndicatorProj_decomposableOp hE T hT).eq
  simpa [mul_apply, hg] using hcomm

omit [MeasurableSpace Λ] in
/-- The numerical radius `T ↦ T.numericalRadius` is `1`-Lipschitz in the operator norm. -/
lemma lipschitzWith_numericalRadius :
    LipschitzWith 1 (ContinuousLinearMap.numericalRadius (𝕜 := ℂ) (E := H)) := by
  refine LipschitzWith.of_dist_le_mul fun A B ↦ ?_
  rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm, abs_sub_le_iff]
  constructor
  · have h := (A - B).numericalRadius_add_le B; rw [sub_add_cancel] at h
    linarith [numericalRadius_le_opNorm (A - B)]
  · have h := (B - A).numericalRadius_add_le A; rw [sub_add_cancel] at h
    rw [norm_sub_rev A B]; linarith [numericalRadius_le_opNorm (B - A)]

/-- For any essentially bounded operator field `T`, `ω ↦ (T ω).numericalRadius` is essentially
bounded. -/
lemma memLp_top_numericalRadius {T : Λ → (H →L[ℂ] H)} (hT : MemLp T ⊤ μ) :
    MemLp (fun ω ↦ (T ω).numericalRadius) ⊤ μ :=
  hT.of_le_mul (c := 1)
    (lipschitzWith_numericalRadius.continuous.comp_aestronglyMeasurable hT.aestronglyMeasurable)
    (.of_forall fun ω ↦ by
      rw [one_mul, Real.norm_of_nonneg (T ω).numericalRadius_nonneg]
      exact (T ω).numericalRadius_le_opNorm)

/-- **Cho's numerical radius theorem**: on a `σ`-finite measure space, the numerical radius of a
decomposable operator equals the essential supremum of the fiberwise numerical radii. -/
theorem numericalRadius_decomposableOp [SigmaFinite μ] (T : Λ → (H →L[ℂ] H)) (hT : MemLp T ⊤ μ) :
    (decomposableOp μ T hT).numericalRadius =
      (eLpNorm (fun ω ↦ (T ω).numericalRadius) ⊤ μ).toReal := by
  set w : ℝ := (eLpNorm (fun ω ↦ (T ω).numericalRadius) ⊤ μ).toReal
  refine le_antisymm ?_ ?_
  · rw [numericalRadius_le_iff ENNReal.toReal_nonneg]; intro f hf; rw [L2.inner_def]
    have hle : ∀ᵐ ω ∂μ, ‖⟪f ω, (decomposableOp μ T hT f) ω⟫_ℂ‖ ≤ w * ‖f ω‖ ^ 2 := by
      filter_upwards [decomposableOp_apply_ae T hT f,
        ae_norm_le_toReal_eLpNorm (memLp_top_numericalRadius hT)] with ω hTf hwω
      rw [hTf]; rw [Real.norm_of_nonneg (T ω).numericalRadius_nonneg] at hwω
      exact ((T ω).norm_inner_apply_self_le_numericalRadius (f ω)).trans
        (mul_le_mul_of_nonneg_right hwω (sq_nonneg _))
    have hnorm_int : ∫ ω, ‖f ω‖ ^ 2 ∂μ = 1 := by
      have hre : RCLike.re ⟪f, f⟫_ℂ = ∫ ω, ‖f ω‖ ^ 2 ∂μ := by
        rw [L2.inner_def, ← integral_re (L2.integrable_inner f f)]
        exact integral_congr_ae (.of_forall fun ω ↦ by
          change RCLike.re ⟪f ω, f ω⟫_ℂ = ‖f ω‖ ^ 2; rw [inner_self_eq_norm_sq])
      rw [← hre, inner_self_eq_norm_sq, hf, one_pow]
    calc
      ‖∫ ω, ⟪f ω, (decomposableOp μ T hT f) ω⟫_ℂ ∂μ‖
        ≤ ∫ ω, ‖⟪f ω, (decomposableOp μ T hT f) ω⟫_ℂ‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ ω, w * ‖f ω‖ ^ 2 ∂μ :=
        integral_mono_ae (L2.integrable_inner f (decomposableOp μ T hT f)).norm
          (((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).mp
            (Lp.memLp f)).const_mul w) hle
      _ = w := by rw [integral_const_mul, hnorm_int, mul_one]
  · set W : ℝ := (decomposableOp μ T hT).numericalRadius
    refine toReal_eLpNorm_le_of_ae_norm_le (memLp_top_numericalRadius hT).aestronglyMeasurable
      (decomposableOp μ T hT).numericalRadius_nonneg ?_
    refine (ae_le_of_lipschitz_of_no_pos_measure_ball hT.aestronglyMeasurable
      (ContinuousLinearMap.numericalRadius (𝕜 := ℂ) (E := H)) lipschitzWith_numericalRadius
      W fun A ε hε hA F hF hF_pos hF_top hball ↦ ?_).mono fun _ hω ↦ by
      rwa [Real.norm_of_nonneg (T _).numericalRadius_nonneg]
    have hex : ∃ v : H, ‖v‖ = 1 ∧ W + 2 * ε < ‖⟪v, A v⟫_ℂ‖ := by
      by_contra hall; push Not at hall
      linarith [(numericalRadius_le_iff
        (by linarith [(decomposableOp μ T hT).numericalRadius_nonneg])).mpr hall]
    obtain ⟨v, hv_norm, hv⟩ := hex
    set f : DirectIntegral μ H := indicatorConstLp 2 hF hF_top v
    have hf_sq : ‖f‖ ^ 2 = μ.real F := by
      rw [norm_indicatorConstLp two_ne_zero ENNReal.ofNat_ne_top]
      simp [hv_norm, Measure.real, ← Real.rpow_natCast, ← Real.rpow_mul ENNReal.toReal_nonneg]
    have hμF_pos : 0 < μ.real F := ENNReal.toReal_pos hF_pos.ne' hF_top
    have hae_F : (fun ω ↦ ⟪v, (decomposableOp μ T hT f) ω⟫_ℂ) =ᵐ[μ.restrict F]
        fun ω ↦ ⟪v, T ω v⟫_ℂ := by
      filter_upwards [ae_restrict_of_ae (decomposableOp_apply_ae T hT f),
        ae_restrict_of_ae (indicatorConstLp_coeFn (p := 2) (hs := hF) (hμs := hF_top) (c := v)),
        ae_restrict_mem hF] with ω hTf hfω hmem
      rw [hTf, hfω, Set.indicator_of_mem hmem]
    have hinner_eq : ⟪f, decomposableOp μ T hT f⟫_ℂ = ∫ ω in F, ⟪v, T ω v⟫_ℂ ∂μ := by
      rw [L2.inner_indicatorConstLp_eq_setIntegral_inner]; exact integral_congr_ae hae_F
    have hint_T : IntegrableOn (fun ω ↦ ⟪v, T ω v⟫_ℂ) F μ :=
      ((integrableOn_Lp_of_measure_ne_top (decomposableOp μ T hT f)
        fact_one_le_two_ennreal.elim hF_top).const_inner (𝕜 := ℂ) v).congr hae_F
    have hdiff_bound : ‖(∫ ω in F, ⟪v, T ω v⟫_ℂ ∂μ) - μ.real F • ⟪v, A v⟫_ℂ‖ ≤ μ.real F * ε := by
      rw [← setIntegral_const (⟪v, A v⟫_ℂ),
        ← integral_sub hint_T (integrableOn_const (hs := hF_top))]
      calc
        ‖∫ ω in F, (⟪v, T ω v⟫_ℂ - ⟪v, A v⟫_ℂ) ∂μ‖
          ≤ ∫ ω in F, ‖⟪v, T ω v⟫_ℂ - ⟪v, A v⟫_ℂ‖ ∂μ := norm_integral_le_integral_norm _
        _ ≤ ∫ _ in F, ε ∂μ := by
          refine integral_mono_ae (hint_T.sub (integrableOn_const (hs := hF_top))).norm
            (integrableOn_const (hs := hF_top)) (hball.mono fun ω hω ↦ ?_)
          dsimp only; rw [← inner_sub_right, ← sub_apply]
          have h1 := (norm_inner_le_norm (𝕜 := ℂ) v ((T ω - A) v)).trans
            (mul_le_mul_of_nonneg_left (le_opNorm (T ω - A) v) (norm_nonneg v))
          rw [hv_norm, one_mul, mul_one] at h1; exact h1.trans hω.le
        _ = μ.real F * ε := by simp
    have htri := norm_sub_norm_le (μ.real F • ⟪v, A v⟫_ℂ) (∫ ω in F, ⟪v, T ω v⟫_ℂ ∂μ)
    rw [norm_sub_rev, norm_smul, Real.norm_of_nonneg hμF_pos.le] at htri
    have hupper : ‖⟪f, decomposableOp μ T hT f⟫_ℂ‖ ≤ W * μ.real F := by
      simpa [hf_sq] using (decomposableOp μ T hT).norm_inner_apply_self_le_numericalRadius f
    rw [hinner_eq] at hupper; nlinarith

/-- The numerical radius of `decomposableOpRestrict μ hE T hT` on a `σ`-finite measure space
equals `(eLpNorm (fun ω ↦ (T ω).numericalRadius) ⊤ (μ.restrict E)).toReal`. -/
theorem numericalRadius_decomposableOpRestrict [SigmaFinite μ] {E : Set Λ} (hE : MeasurableSet E)
    (T : Λ → (H →L[ℂ] H)) (hT : MemLp T ⊤ μ) :
    (decomposableOpRestrict μ hE T hT).numericalRadius =
      (eLpNorm (fun ω ↦ (T ω).numericalRadius) ⊤ (μ.restrict E)).toReal := by
  rw [decomposableOpRestrict_eq_conj hE T hT, numericalRadius_linearIsometryEquiv_conj,
    numericalRadius_decomposableOp T (hT.restrict E)]

end ChoNumericalRadius

/-! ### Fiberwise Numerical-Radius Normaloidness -/

section NonNormaloidLocus

variable {Λ H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The locus of parameter points `ω` where `T ω` fails `w(T ω) = ‖T ω‖`. -/
def nonNormaloidLocus (T : Λ → (H →L[ℂ] H)) : Set Λ := {ω | (T ω).numericalRadius < ‖T ω‖}

lemma nonNormaloidLocus_def (T : Λ → (H →L[ℂ] H)) :
    nonNormaloidLocus T = {ω | (T ω).numericalRadius < ‖T ω‖} := rfl

@[simp, grind =] lemma mem_nonNormaloidLocus_iff {T : Λ → (H →L[ℂ] H)} {ω : Λ} :
    ω ∈ nonNormaloidLocus T ↔ (T ω).numericalRadius < ‖T ω‖ := Iff.rfl

/-- The `k`-th quantitative slice `{ω | w(T ω) + 1 / (k + 1) < ‖T ω‖}` of `nonNormaloidLocus T`. -/
def nonNormaloidSlice (T : Λ → (H →L[ℂ] H)) (k : ℕ) : Set Λ :=
  {ω | (T ω).numericalRadius + (1 : ℝ) / ((k : ℝ) + 1) < ‖T ω‖}

lemma nonNormaloidSlice_def (T : Λ → (H →L[ℂ] H)) (k : ℕ) :
    nonNormaloidSlice T k = {ω | (T ω).numericalRadius + (1 : ℝ) / ((k : ℝ) + 1) < ‖T ω‖} := rfl

@[simp, grind =] lemma mem_nonNormaloidSlice_iff {T : Λ → (H →L[ℂ] H)} {k : ℕ} {ω : Λ} :
    ω ∈ nonNormaloidSlice T k ↔ (T ω).numericalRadius + (1 : ℝ) / ((k : ℝ) + 1) < ‖T ω‖ := Iff.rfl

/-- `nonNormaloidLocus T` decomposes as the countable union of `nonNormaloidSlice T k`. -/
theorem nonNormaloidLocus_eq_iUnion (T : Λ → (H →L[ℂ] H)) :
    nonNormaloidLocus T = ⋃ k : ℕ, nonNormaloidSlice T k := by
  ext ω; simp only [mem_nonNormaloidLocus_iff, Set.mem_iUnion, mem_nonNormaloidSlice_iff]
  refine ⟨fun h ↦ ?_, fun ⟨k, hk⟩ ↦ ?_⟩
  · obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.mpr h); exact ⟨k, by linarith⟩
  · linarith [show (0 : ℝ) < (1 : ℝ) / ((k : ℝ) + 1) by positivity]

end NonNormaloidLocus

section FiberwiseNormaloid

variable {Λ H : Type*} [MeasurableSpace Λ] {μ : Measure Λ}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- If every measurable-subset restriction `decomposableOpRestrict μ hE T hT` of a decomposable
operator on a `σ`-finite measure space has numerical radius equal to its operator norm, then
`(T ω).numericalRadius = ‖T ω‖` for `μ`-almost every `ω`. -/
theorem ae_numericalRadius_eq_norm_of_decomposableRestrict [SigmaFinite μ]
    (T : Λ → (H →L[ℂ] H)) (hT : MemLp T ⊤ μ)
    (h : ∀ (E : Set Λ) (hE : MeasurableSet E),
      (decomposableOpRestrict μ hE T hT).numericalRadius = ‖decomposableOpRestrict μ hE T hT‖) :
    ∀ᵐ ω ∂μ, (T ω).numericalRadius = ‖T ω‖ := by
  set T' := hT.aestronglyMeasurable.mk T
  have hT'_sm : StronglyMeasurable T' := hT.aestronglyMeasurable.stronglyMeasurable_mk
  have hTT' : T =ᵐ[μ] T' := hT.aestronglyMeasurable.ae_eq_mk
  have hT'_mem : MemLp T' ⊤ μ := hT.ae_eq hTT'
  suffices hnull : μ (nonNormaloidLocus T') = 0 by
    have hae' : ∀ᵐ ω ∂μ, ¬ (T' ω).numericalRadius < ‖T' ω‖ := by
      rw [ae_iff]; simpa [nonNormaloidLocus_def] using hnull
    filter_upwards [hTT', hae'] with ω h1 h2
    rw [h1]; exact le_antisymm (T' ω).numericalRadius_le_opNorm (not_lt.mp h2)
  rw [nonNormaloidLocus_eq_iUnion]
  refine measure_iUnion_null fun k ↦ ?_
  set E := nonNormaloidSlice T' k; set δ : ℝ := (1 : ℝ) / ((k : ℝ) + 1)
  have hδ : 0 < δ := by positivity
  have hE_meas : MeasurableSet E := measurableSet_lt
    ((lipschitzWith_numericalRadius.continuous.comp_stronglyMeasurable hT'_sm).measurable.add
      measurable_const) (continuous_norm.comp_stronglyMeasurable hT'_sm).measurable
  by_contra hE_ne
  have hEq : (eLpNorm (fun ω ↦ (T' ω).numericalRadius) ⊤ (μ.restrict E)).toReal =
      (eLpNorm T' ⊤ (μ.restrict E)).toReal := by
    have h1 := h E hE_meas
    rw [numericalRadius_decomposableOpRestrict hE_meas T hT,
      norm_decomposableOpRestrict hE_meas T hT] at h1
    have hTT'E : T =ᵐ[μ.restrict E] T' := ae_restrict_of_ae hTT'
    rwa [eLpNorm_congr_ae (hTT'E.mono fun _ hω ↦ by rw [hω]), eLpNorm_congr_ae hTT'E] at h1
  set N : ℝ := (eLpNorm T' ⊤ (μ.restrict E)).toReal
  have hae_lt : ∀ᵐ ω ∂(μ.restrict E), (T' ω).numericalRadius + δ < N := by
    filter_upwards [ae_restrict_mem hE_meas, ae_norm_le_toReal_eLpNorm (hT'_mem.restrict E)]
      with ω hω hN
    exact lt_of_lt_of_le hω hN
  have hneBot : (ae (μ.restrict E)).NeBot := ae_neBot.mpr (by simpa using hE_ne)
  obtain ⟨ω₀, hω₀⟩ := hae_lt.exists
  have hle : (eLpNorm (fun ω ↦ (T' ω).numericalRadius) ⊤ (μ.restrict E)).toReal ≤ N - δ :=
    toReal_eLpNorm_le_of_ae_norm_le
      (memLp_top_numericalRadius (hT'_mem.restrict E)).aestronglyMeasurable
      (by linarith [(T' ω₀).numericalRadius_nonneg])
      (hae_lt.mono fun _ hω ↦ by rw [Real.norm_of_nonneg (T' _).numericalRadius_nonneg]; linarith)
  linarith

end FiberwiseNormaloid

/-! ### Non-Vacuity and Separation Witnesses -/

section Witnesses

private lemma ae_count_iff {p : Bool → Prop} :
    (∀ᵐ b ∂(Measure.count : Measure Bool), p b) ↔ ∀ b : Bool, p b := by
  rw [ae_iff]; refine ⟨fun h b ↦ ?_, fun h ↦ by simp [h]⟩
  by_contra hb
  have h1 := measure_mono (μ := (Measure.count : Measure Bool))
    (s := {b}) (t := {x | ¬ p x}) (Set.singleton_subset_iff.mpr hb)
  rw [h, Measure.count_singleton] at h1; exact not_le_of_gt (zero_lt_one : (0 : ℝ≥0∞) < 1) h1

/-- Witness of a diagonalisable operator on `DirectIntegral Measure.count ℂ` over `Bool`. -/
theorem exists_isDiagonalisableOperator_bool :
    ∃ A : DirectIntegral (Measure.count : Measure Bool) ℂ →L[ℂ]
        DirectIntegral (Measure.count : Measure Bool) ℂ,
      IsDiagonalisableOperator Measure.count A :=
  ⟨diagonalisableOp Measure.count (fun _ ↦ (1 : ℂ)) (memLp_top_const 1),
    isDiagonalisableOperator_diagonalisableOp _ _⟩

private noncomputable def projFirstPair : WithLp 2 (ℂ × ℂ) →L[ℂ] WithLp 2 (ℂ × ℂ) :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ WithLp.toLp 2 (x.fst, (0 : ℂ))
      map_add' := fun x y ↦ by apply WithLp.ofLp_injective 2; ext <;> simp
      map_smul' := fun c x ↦ by apply WithLp.ofLp_injective 2; ext <;> simp }
    1 (fun x ↦ by
      rw [one_mul]; change ‖WithLp.toLp 2 (x.fst, (0 : ℂ))‖ ≤ ‖x‖
      have h1 : ‖WithLp.toLp 2 (x.fst, (0 : ℂ))‖ ^ 2 = ‖x.fst‖ ^ 2 := by
        rw [WithLp.prod_norm_sq_eq_of_L2]; simp
      have h2 : ‖x‖ ^ 2 = ‖x.fst‖ ^ 2 + ‖x.snd‖ ^ 2 := WithLp.prod_norm_sq_eq_of_L2 x
      nlinarith [norm_nonneg (WithLp.toLp 2 (x.fst, (0 : ℂ))), norm_nonneg x, sq_nonneg ‖x.snd‖])

/-- Separation witness: there exists a decomposable operator on
`DirectIntegral Measure.count (WithLp 2 (ℂ × ℂ))` that is not diagonalisable. -/
theorem exists_isDecomposableOperator_not_isDiagonalisableOperator :
    ∃ A : DirectIntegral (Measure.count : Measure Bool) (WithLp 2 (ℂ × ℂ)) →L[ℂ]
        DirectIntegral (Measure.count : Measure Bool) (WithLp 2 (ℂ × ℂ)),
      IsDecomposableOperator Measure.count A ∧ ¬ IsDiagonalisableOperator Measure.count A := by
  refine ⟨decomposableOp Measure.count (fun _ ↦ projFirstPair) (memLp_top_const projFirstPair),
    isDecomposableOperator_decomposableOp _ _, ?_⟩
  rintro ⟨φ, hφ, heq⟩
  rw [diagonalisableOp_def, decomposableOp_eq_iff] at heq
  have htrue : projFirstPair = φ true • (1 : WithLp 2 (ℂ × ℂ) →L[ℂ] WithLp 2 (ℂ × ℂ)) :=
    (ae_count_iff.mp heq) true
  have h1 := congrArg (fun L : WithLp 2 (ℂ × ℂ) →L[ℂ] WithLp 2 (ℂ × ℂ) ↦
    (L (WithLp.toLp 2 ((1 : ℂ), (0 : ℂ)))).fst) htrue
  have h2 := congrArg (fun L : WithLp 2 (ℂ × ℂ) →L[ℂ] WithLp 2 (ℂ × ℂ) ↦
    (L (WithLp.toLp 2 ((0 : ℂ), (1 : ℂ)))).snd) htrue
  simp [projFirstPair] at h1 h2; exact one_ne_zero (h1.trans h2.symm)

private lemma measurePreserving_boolNot_count :
    MeasurePreserving Bool.not (Measure.count : Measure Bool) (Measure.count : Measure Bool) := by
  refine ⟨measurable_of_finite Bool.not, ?_⟩
  ext s hs
  rw [Measure.map_apply (measurable_of_finite Bool.not) hs,
    Measure.count_apply_finite' (Set.toFinite _) (measurable_of_finite Bool.not hs),
    Measure.count_apply_finite' (Set.toFinite _) hs]
  congr 1
  exact Finset.card_bij (fun b _ ↦ !b) (fun b hb ↦ by simpa using hb)
    (fun a _ b _ h ↦ by cases a <;> cases b <;> simp_all)
    (fun b hb ↦ ⟨!b, by simpa using hb, by simp⟩)

/-- Non-decomposability witness: the coordinate-swap operator on `DirectIntegral Measure.count ℂ`
over `Bool` is bounded and linear, yet not decomposable. -/
theorem exists_not_isDecomposableOperator :
    ∃ A : DirectIntegral (Measure.count : Measure Bool) ℂ →L[ℂ]
        DirectIntegral (Measure.count : Measure Bool) ℂ,
      ¬ IsDecomposableOperator Measure.count A := by
  set S : DirectIntegral (Measure.count : Measure Bool) ℂ →L[ℂ]
      DirectIntegral (Measure.count : Measure Bool) ℂ :=
    (Lp.compMeasurePreservingₗᵢ ℂ Bool.not measurePreserving_boolNot_count).toContinuousLinearMap
  refine ⟨S, ?_⟩; rintro ⟨T, hT, hS⟩
  set f : DirectIntegral (Measure.count : Measure Bool) ℂ :=
    indicatorConstLp 2 (measurableSet_singleton true) (by simp) (1 : ℂ)
  have hf_all := ae_count_iff.mp (indicatorConstLp_coeFn (p := 2)
    (hs := measurableSet_singleton true) (hμs := by simp) (c := (1 : ℂ)))
  have hSf_all : ∀ b : Bool, (S f) b = f (!b) :=
    ae_count_iff.mp (Lp.coeFn_compMeasurePreserving f measurePreserving_boolNot_count)
  have hTf_all := ae_count_iff.mp (decomposableOp_apply_ae T hT f)
  have hfalse : (S f) false = (decomposableOp Measure.count T hT f) false := by rw [hS]
  rw [hSf_all false, hTf_all false, Bool.not_false, hf_all true, hf_all false] at hfalse
  simp at hfalse

end Witnesses

end ContinuousLinearMap
