module

public import PaperLib.Analysis.HarmonicAnalysis.CalderonZygmund
public import Mathlib.Analysis.Distribution.Distribution
public import TauCeti.Analysis.Distribution.TestFunction.Lp
public import TauCeti.Analysis.Distribution.TestFunction.SmulLeft

/-!
# David–Journé $T(1)$ Core Definitions, Distributional Embeddings, and Algebraic Closure

Core (under standard Lean axioms) definitions and algebraic API for the David–Journé $T(1)$ theorem
on nontrivial
finite-dimensional real inner product spaces `V`:

* `MeasureTheory.testFunctionToLpComplex`, `MeasureTheory.lpToDistribution`: canonical continuous
  real-linear embeddings `𝓓(⊤, ℝ) →L[ℝ] Lp ℂ 2 volume` and `Lp ℂ 2 volume →L[ℝ] 𝓓'(⊤, ℂ)`.
* `MeasureTheory.HasWeakBoundednessProperty`, `MeasureTheory.HasOffDiagonalKernelRep`,
  `MeasureTheory.HasT1InBMO`, `MeasureTheory.HasTransposeT1InBMO`: Weak Boundedness Property (WBP),
  off-diagonal Calderón–Zygmund kernel representation, and cutoff-pairing `T(1), T^t(1) ∈ BMO(V)`
  predicates together with their `_def`/`_iff` API and linear closure properties.
* `MeasureTheory.hasWeakBoundednessProperty_of_L2_bounded`: necessary WBP estimate from bounded
  $L^2$ representability.
* `MeasureTheory.IsStandardCZKernel.mono_exponent`, `.neg`, `.add`, `.sub`: exponent monotonicity
  and linear closure for standard Calderón–Zygmund kernels.
-/

public section

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped Distributions ENNReal NNReal RealInnerProductSpace Topology

namespace MeasureTheory

section DistributionalEmbeddings

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- Canonical continuous real-linear embedding `𝓓(⊤, ℝ) →L[ℝ] Lp ℂ 2 volume`. -/
@[expose] noncomputable def testFunctionToLpComplex :
    𝓓((⊤ : Opens V), ℝ) →L[ℝ] Lp ℂ 2 (volume : Measure V) :=
  (TestFunction.ambientToLp ℝ (p := 2) (volume : Measure V)).comp
    (TestFunction.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM)

/-- Definitional unfolding of `MeasureTheory.testFunctionToLpComplex`. -/
theorem testFunctionToLpComplex_def :
    (testFunctionToLpComplex : 𝓓((⊤ : Opens V), ℝ) →L[ℝ] Lp ℂ 2 (volume : Measure V)) =
      (TestFunction.ambientToLp ℝ (p := 2) (volume : Measure V)).comp
        (TestFunction.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM) := rfl

/-- Almost-everywhere pointwise representative of `testFunctionToLpComplex φ`. -/
theorem coeFn_testFunctionToLpComplex (φ : 𝓓((⊤ : Opens V), ℝ)) :
    (testFunctionToLpComplex φ : V → ℂ) =ᵐ[volume] fun x ↦ (φ x : ℂ) :=
  (TestFunction.coeFn_ambientToLp (𝕜 := ℝ) (p := 2) (ν := (volume : Measure V))
    (TestFunction.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM φ)).mono fun _ hx ↦ hx

/-- Complex `L²` inner product of `testFunctionToLpComplex ψ` with `u`. -/
theorem inner_testFunctionToLpComplex (ψ : 𝓓((⊤ : Opens V), ℝ))
    (u : Lp ℂ 2 (volume : Measure V)) :
    inner ℂ (testFunctionToLpComplex ψ) u = ∫ x : V, u x * (ψ x : ℂ) := by
  rw [L2.inner_def]
  exact integral_congr_ae ((coeFn_testFunctionToLpComplex ψ).mono fun x hx ↦ by
    simp only [hx, RCLike.inner_apply, Complex.conj_ofReal])

/-- Squared `L²` norm of `testFunctionToLpComplex φ`. -/
theorem norm_testFunctionToLpComplex_sq (φ : 𝓓((⊤ : Opens V), ℝ)) :
    ‖testFunctionToLpComplex φ‖ ^ 2 = ∫ x : V, ‖φ x‖ ^ 2 := by
  rw [testFunctionToLpComplex, ContinuousLinearMap.comp_apply, TestFunction.norm_ambientToLp_sq]
  exact integral_congr_ae (.of_forall fun x ↦ by
    simp only [TestFunction.postcompCLM_apply, Function.comp_apply, Complex.ofRealCLM_apply,
      Complex.norm_real])

/-- Canonical continuous real-linear embedding `Lp ℂ 2 volume →L[ℝ] 𝓓'(⊤, ℂ)`. -/
@[expose] noncomputable def lpToDistribution :
    Lp ℂ 2 (volume : Measure V) →L[ℝ] 𝓓'((⊤ : Opens V), ℂ) :=
  let B : Lp ℂ 2 (volume : Measure V) →ₗ[ℝ] 𝓓'((⊤ : Opens V), ℂ) :=
    { toFun u :=
        { toFun ψ := inner ℂ (testFunctionToLpComplex ψ) u
          map_add' _ _ := by simp only [map_add, inner_add_left]
          map_smul' r ψ := by
            rw [map_smul, RingHom.id_apply, ← algebraMap_smul ℂ r]; exact inner_smul_real_left _ _ _
          cont := continuous_inner.comp
            (testFunctionToLpComplex.continuous.prodMk continuous_const) }
      map_add' u v := by ext ψ; exact inner_add_right _ u v
      map_smul' r u := by
        ext ψ; change inner ℂ _ (r • u) = r • inner ℂ _ u
        rw [← algebraMap_smul ℂ r u]; exact inner_smul_real_right _ _ _ }
  ⟨B, UniformConvergenceCLM.continuous_of_continuous_uncurry (𝔖 := {S | IsCompact S})
    (fun _ hs ↦ hs.isVonNBounded ℝ) B (continuous_inner.comp
      ((testFunctionToLpComplex.continuous.comp continuous_snd).prodMk continuous_fst))⟩

/-- Definitional unfolding of `MeasureTheory.lpToDistribution`. -/
theorem lpToDistribution_def (u : Lp ℂ 2 (volume : Measure V)) (ψ : 𝓓((⊤ : Opens V), ℝ)) :
    lpToDistribution u ψ = inner ℂ (testFunctionToLpComplex ψ) u := rfl

@[simp, grind =]
theorem lpToDistribution_apply (u : Lp ℂ 2 (volume : Measure V)) (ψ : 𝓓((⊤ : Opens V), ℝ)) :
    lpToDistribution u ψ = ∫ x : V, u x * (ψ x : ℂ) := inner_testFunctionToLpComplex ψ u

end DistributionalEmbeddings

section WeakBoundedness

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **Weak Boundedness Property** (WBP) on a finite-dimensional real normed space `V`: `V` is
finite-dimensional over `ℝ` and `‖T φ ψ‖ ≤ C * r ^ (finrank ℝ V)` uniformly for real test functions
supported in `closedBall x₀ r` (`r > 0`) with derivatives of order `k ≤ N` bounded by `r ^ (-k)`. -/
@[expose] def HasWeakBoundednessProperty
    (T : 𝓓((⊤ : Opens V), ℝ) →L[ℝ] 𝓓'((⊤ : Opens V), ℂ)) : Prop :=
  FiniteDimensional ℝ V ∧
    ∃ (C : ℝ≥0) (N : ℕ), ∀ (x₀ : V) (r : ℝ), 0 < r → ∀ φ ψ : 𝓓((⊤ : Opens V), ℝ),
      tsupport (φ : V → ℝ) ⊆ Metric.closedBall x₀ r →
      tsupport (ψ : V → ℝ) ⊆ Metric.closedBall x₀ r →
      (∀ k ≤ N, ∀ x : V, ‖iteratedFDeriv ℝ k (φ : V → ℝ) x‖ ≤ r ^ (-(k : ℝ))) →
      (∀ k ≤ N, ∀ x : V, ‖iteratedFDeriv ℝ k (ψ : V → ℝ) x‖ ≤ r ^ (-(k : ℝ))) →
      ‖T φ ψ‖ ≤ C * r ^ (Module.finrank ℝ V)

/-- Definitional unfolding of `MeasureTheory.HasWeakBoundednessProperty`. -/
theorem hasWeakBoundednessProperty_def (T : 𝓓((⊤ : Opens V), ℝ) →L[ℝ] 𝓓'((⊤ : Opens V), ℂ)) :
    HasWeakBoundednessProperty T = (FiniteDimensional ℝ V ∧ ∃ (C : ℝ≥0) (N : ℕ),
      ∀ (x₀ : V) (r : ℝ), 0 < r → ∀ φ ψ : 𝓓((⊤ : Opens V), ℝ),
        tsupport (φ : V → ℝ) ⊆ Metric.closedBall x₀ r →
        tsupport (ψ : V → ℝ) ⊆ Metric.closedBall x₀ r →
        (∀ k ≤ N, ∀ x : V, ‖iteratedFDeriv ℝ k (φ : V → ℝ) x‖ ≤ r ^ (-(k : ℝ))) →
        (∀ k ≤ N, ∀ x : V, ‖iteratedFDeriv ℝ k (ψ : V → ℝ) x‖ ≤ r ^ (-(k : ℝ))) →
        ‖T φ ψ‖ ≤ C * r ^ (Module.finrank ℝ V)) := rfl

@[simp, grind =]
theorem hasWeakBoundednessProperty_iff {T : 𝓓((⊤ : Opens V), ℝ) →L[ℝ] 𝓓'((⊤ : Opens V), ℂ)} :
    HasWeakBoundednessProperty T ↔ FiniteDimensional ℝ V ∧ ∃ (C : ℝ≥0) (N : ℕ),
      ∀ (x₀ : V) (r : ℝ), 0 < r → ∀ φ ψ : 𝓓((⊤ : Opens V), ℝ),
        tsupport (φ : V → ℝ) ⊆ Metric.closedBall x₀ r →
        tsupport (ψ : V → ℝ) ⊆ Metric.closedBall x₀ r →
        (∀ k ≤ N, ∀ x : V, ‖iteratedFDeriv ℝ k (φ : V → ℝ) x‖ ≤ r ^ (-(k : ℝ))) →
        (∀ k ≤ N, ∀ x : V, ‖iteratedFDeriv ℝ k (ψ : V → ℝ) x‖ ≤ r ^ (-(k : ℝ))) →
        ‖T φ ψ‖ ≤ C * r ^ (Module.finrank ℝ V) := Iff.rfl

/-- The zero operator satisfies the Weak Boundedness Property on any finite-dimensional space. -/
theorem hasWeakBoundednessProperty_zero [FiniteDimensional ℝ V] :
    HasWeakBoundednessProperty (0 : 𝓓((⊤ : Opens V), ℝ) →L[ℝ] 𝓓'((⊤ : Opens V), ℂ)) :=
  ⟨inferInstance, 0, 0, fun _ _ _ _ _ _ _ _ _ ↦ by simp⟩

/-- Negation preserves the Weak Boundedness Property. -/
theorem HasWeakBoundednessProperty.neg {T : 𝓓((⊤ : Opens V), ℝ) →L[ℝ] 𝓓'((⊤ : Opens V), ℂ)}
    (hT : HasWeakBoundednessProperty T) : HasWeakBoundednessProperty (-T) :=
  let ⟨hfin, C, N, hCN⟩ := hT; ⟨hfin, C, N, fun x₀ r hr φ ψ hφ hψ hdφ hdψ ↦ by
    simpa only [neg_apply, norm_neg] using hCN x₀ r hr φ ψ hφ hψ hdφ hdψ⟩

/-- Real scalar multiplication preserves the Weak Boundedness Property. -/
theorem HasWeakBoundednessProperty.smul {T : 𝓓((⊤ : Opens V), ℝ) →L[ℝ] 𝓓'((⊤ : Opens V), ℂ)}
    (hT : HasWeakBoundednessProperty T) (c : ℝ) : HasWeakBoundednessProperty (c • T) := by
  rcases hT with ⟨hfin, C, N, hCN⟩
  refine ⟨hfin, ‖c‖₊ * C, N, fun x₀ r hr φ ψ hφ hψ hdφ hdψ ↦ ?_⟩
  rw [smul_apply, smul_apply, norm_smul, NNReal.coe_mul, coe_nnNorm, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hCN x₀ r hr φ ψ hφ hψ hdφ hdψ) (norm_nonneg c)

/-- Addition preserves the Weak Boundedness Property. -/
theorem HasWeakBoundednessProperty.add
    {T₁ T₂ : 𝓓((⊤ : Opens V), ℝ) →L[ℝ] 𝓓'((⊤ : Opens V), ℂ)}
    (h₁ : HasWeakBoundednessProperty T₁) (h₂ : HasWeakBoundednessProperty T₂) :
    HasWeakBoundednessProperty (T₁ + T₂) := by
  rcases h₁ with ⟨hfin, C₁, N₁, hC₁⟩
  rcases h₂ with ⟨_, C₂, N₂, hC₂⟩
  refine ⟨hfin, C₁ + C₂, max N₁ N₂, fun x₀ r hr φ ψ hφ hψ hdφ hdψ ↦ ?_⟩
  have hb₁ := hC₁ x₀ r hr φ ψ hφ hψ
    (fun k hk ↦ hdφ k (hk.trans (le_max_left N₁ N₂)))
    (fun k hk ↦ hdψ k (hk.trans (le_max_left N₁ N₂)))
  have hb₂ := hC₂ x₀ r hr φ ψ hφ hψ
    (fun k hk ↦ hdφ k (hk.trans (le_max_right N₁ N₂)))
    (fun k hk ↦ hdψ k (hk.trans (le_max_right N₁ N₂)))
  calc ‖(T₁ + T₂) φ ψ‖ = ‖T₁ φ ψ + T₂ φ ψ‖ := rfl
    _ ≤ ‖T₁ φ ψ‖ + ‖T₂ φ ψ‖ := norm_add_le _ _
    _ ≤ (C₁ : ℝ) * r ^ Module.finrank ℝ V + (C₂ : ℝ) * r ^ Module.finrank ℝ V := add_le_add hb₁ hb₂
    _ = ((C₁ + C₂ : ℝ≥0) : ℝ) * r ^ Module.finrank ℝ V := by push_cast; ring

/-- Subtraction preserves the Weak Boundedness Property. -/
theorem HasWeakBoundednessProperty.sub
    {T₁ T₂ : 𝓓((⊤ : Opens V), ℝ) →L[ℝ] 𝓓'((⊤ : Opens V), ℂ)}
    (h₁ : HasWeakBoundednessProperty T₁) (h₂ : HasWeakBoundednessProperty T₂) :
    HasWeakBoundednessProperty (T₁ - T₂) := by
  rw [sub_eq_add_neg]; exact h₁.add h₂.neg

end WeakBoundedness

section DavidJourneDefs

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- Off-diagonal kernel representation of `T : 𝓓(⊤, ℝ) →L[ℝ] 𝓓'(⊤, ℂ)` by `K : V → V → ℂ`. -/
@[expose] def HasOffDiagonalKernelRep
    (T : 𝓓((⊤ : Opens V), ℝ) →L[ℝ] 𝓓'((⊤ : Opens V), ℂ)) (K : V → V → ℂ) : Prop :=
  ∀ φ ψ : 𝓓((⊤ : Opens V), ℝ), Disjoint (tsupport (φ : V → ℝ)) (tsupport (ψ : V → ℝ)) →
    T φ ψ = ∫ x : V, ∫ y : V, K x y * (φ y : ℂ) * (ψ x : ℂ)

/-- Definitional unfolding of `MeasureTheory.HasOffDiagonalKernelRep`. -/
theorem hasOffDiagonalKernelRep_def (T : 𝓓((⊤ : Opens V), ℝ) →L[ℝ] 𝓓'((⊤ : Opens V), ℂ))
    (K : V → V → ℂ) : HasOffDiagonalKernelRep T K =
      (∀ φ ψ : 𝓓((⊤ : Opens V), ℝ), Disjoint (tsupport (φ : V → ℝ)) (tsupport (ψ : V → ℝ)) →
        T φ ψ = ∫ x : V, ∫ y : V, K x y * (φ y : ℂ) * (ψ x : ℂ)) := rfl

@[simp, grind =]
theorem hasOffDiagonalKernelRep_iff {T : 𝓓((⊤ : Opens V), ℝ) →L[ℝ] 𝓓'((⊤ : Opens V), ℂ)}
    {K : V → V → ℂ} : HasOffDiagonalKernelRep T K ↔
      ∀ φ ψ : 𝓓((⊤ : Opens V), ℝ), Disjoint (tsupport (φ : V → ℝ)) (tsupport (ψ : V → ℝ)) →
        T φ ψ = ∫ x : V, ∫ y : V, K x y * (φ y : ℂ) * (ψ x : ℂ) := Iff.rfl

/-- The zero operator has off-diagonal kernel representation by the zero kernel. -/
theorem hasOffDiagonalKernelRep_zero :
    HasOffDiagonalKernelRep (0 : 𝓓((⊤ : Opens V), ℝ) →L[ℝ] 𝓓'((⊤ : Opens V), ℂ))
      (0 : V → V → ℂ) := fun _ _ _ ↦ by simp

/-- The **David–Journé $T(1) \in \mathrm{BMO}(V)$ condition** via cutoff pairing on mean-zero
test functions. -/
@[expose] def HasT1InBMO
    (T : 𝓓((⊤ : Opens V), ℝ) →L[ℝ] 𝓓'((⊤ : Opens V), ℂ)) (K : V → V → ℂ) : Prop :=
  ∃ b : V → ℂ, TauCeti.MemBMO b (volume : Measure V) ∧
    ∀ (ψ η : 𝓓((⊤ : Opens V), ℝ)) (x₀ : V) (R : ℝ), 0 < R → ∫ x : V, ψ x = 0 →
      tsupport (ψ : V → ℝ) ⊆ Metric.ball x₀ R → (∀ x ∈ Metric.ball x₀ (2 * R), η x = 1) →
      ∫ x : V, b x * (ψ x : ℂ) =
        T η ψ + ∫ x : V, ∫ y : V, (K x y - K x₀ y) * (1 - (η y : ℂ)) * (ψ x : ℂ)

/-- Definitional unfolding of `MeasureTheory.HasT1InBMO`. -/
theorem hasT1InBMO_def (T : 𝓓((⊤ : Opens V), ℝ) →L[ℝ] 𝓓'((⊤ : Opens V), ℂ)) (K : V → V → ℂ) :
    HasT1InBMO T K = (∃ b : V → ℂ, TauCeti.MemBMO b (volume : Measure V) ∧
      ∀ (ψ η : 𝓓((⊤ : Opens V), ℝ)) (x₀ : V) (R : ℝ), 0 < R → ∫ x : V, ψ x = 0 →
        tsupport (ψ : V → ℝ) ⊆ Metric.ball x₀ R → (∀ x ∈ Metric.ball x₀ (2 * R), η x = 1) →
        ∫ x : V, b x * (ψ x : ℂ) =
          T η ψ + ∫ x : V, ∫ y : V, (K x y - K x₀ y) * (1 - (η y : ℂ)) * (ψ x : ℂ)) := rfl

@[simp, grind =]
theorem hasT1InBMO_iff {T : 𝓓((⊤ : Opens V), ℝ) →L[ℝ] 𝓓'((⊤ : Opens V), ℂ)} {K : V → V → ℂ} :
    HasT1InBMO T K ↔ ∃ b : V → ℂ, TauCeti.MemBMO b (volume : Measure V) ∧
      ∀ (ψ η : 𝓓((⊤ : Opens V), ℝ)) (x₀ : V) (R : ℝ), 0 < R → ∫ x : V, ψ x = 0 →
        tsupport (ψ : V → ℝ) ⊆ Metric.ball x₀ R → (∀ x ∈ Metric.ball x₀ (2 * R), η x = 1) →
        ∫ x : V, b x * (ψ x : ℂ) =
          T η ψ + ∫ x : V, ∫ y : V, (K x y - K x₀ y) * (1 - (η y : ℂ)) * (ψ x : ℂ) := Iff.rfl

/-- The zero operator satisfies `T(1) ∈ BMO` with respect to the zero kernel. -/
theorem hasT1InBMO_zero :
    HasT1InBMO (0 : 𝓓((⊤ : Opens V), ℝ) →L[ℝ] 𝓓'((⊤ : Opens V), ℂ)) (0 : V → V → ℂ) :=
  ⟨0, TauCeti.memBMO_zero, fun _ _ _ _ _ _ _ _ ↦ by simp⟩

/-- The **David–Journé $T^t(1) \in \mathrm{BMO}(V)$ condition** via cutoff pairing on mean-zero
test functions. -/
@[expose] def HasTransposeT1InBMO
    (T : 𝓓((⊤ : Opens V), ℝ) →L[ℝ] 𝓓'((⊤ : Opens V), ℂ)) (K : V → V → ℂ) : Prop :=
  ∃ b : V → ℂ, TauCeti.MemBMO b (volume : Measure V) ∧
    ∀ (φ η : 𝓓((⊤ : Opens V), ℝ)) (x₀ : V) (R : ℝ), 0 < R → ∫ x : V, φ x = 0 →
      tsupport (φ : V → ℝ) ⊆ Metric.ball x₀ R → (∀ x ∈ Metric.ball x₀ (2 * R), η x = 1) →
      ∫ x : V, b x * (φ x : ℂ) =
        T φ η + ∫ x : V, ∫ y : V, (K y x - K y x₀) * (1 - (η y : ℂ)) * (φ x : ℂ)

/-- Definitional unfolding of `MeasureTheory.HasTransposeT1InBMO`. -/
theorem hasTransposeT1InBMO_def (T : 𝓓((⊤ : Opens V), ℝ) →L[ℝ] 𝓓'((⊤ : Opens V), ℂ))
    (K : V → V → ℂ) : HasTransposeT1InBMO T K =
      (∃ b : V → ℂ, TauCeti.MemBMO b (volume : Measure V) ∧
        ∀ (φ η : 𝓓((⊤ : Opens V), ℝ)) (x₀ : V) (R : ℝ), 0 < R → ∫ x : V, φ x = 0 →
          tsupport (φ : V → ℝ) ⊆ Metric.ball x₀ R → (∀ x ∈ Metric.ball x₀ (2 * R), η x = 1) →
          ∫ x : V, b x * (φ x : ℂ) =
            T φ η + ∫ x : V, ∫ y : V, (K y x - K y x₀) * (1 - (η y : ℂ)) * (φ x : ℂ)) := rfl

@[simp, grind =]
theorem hasTransposeT1InBMO_iff {T : 𝓓((⊤ : Opens V), ℝ) →L[ℝ] 𝓓'((⊤ : Opens V), ℂ)}
    {K : V → V → ℂ} : HasTransposeT1InBMO T K ↔ ∃ b : V → ℂ, TauCeti.MemBMO b (volume : Measure V) ∧
      ∀ (φ η : 𝓓((⊤ : Opens V), ℝ)) (x₀ : V) (R : ℝ), 0 < R → ∫ x : V, φ x = 0 →
        tsupport (φ : V → ℝ) ⊆ Metric.ball x₀ R → (∀ x ∈ Metric.ball x₀ (2 * R), η x = 1) →
        ∫ x : V, b x * (φ x : ℂ) =
          T φ η + ∫ x : V, ∫ y : V, (K y x - K y x₀) * (1 - (η y : ℂ)) * (φ x : ℂ) := Iff.rfl

/-- The zero operator satisfies `T^t(1) ∈ BMO` with respect to the zero kernel. -/
theorem hasTransposeT1InBMO_zero :
    HasTransposeT1InBMO (0 : 𝓓((⊤ : Opens V), ℝ) →L[ℝ] 𝓓'((⊤ : Opens V), ℂ)) (0 : V → V → ℂ) :=
  ⟨0, TauCeti.memBMO_zero, fun _ _ _ _ _ _ _ _ ↦ by simp⟩

/-- Under standard Lean axioms, antisymmetry reduction: if `T` and `K` are antisymmetric, `T(1) ∈
BMO` implies
`T^t(1) ∈ BMO` (witnessed by `-b`). -/
theorem HasT1InBMO.hasTransposeT1InBMO_of_antisymm
    {T : 𝓓((⊤ : Opens V), ℝ) →L[ℝ] 𝓓'((⊤ : Opens V), ℂ)} {K : V → V → ℂ}
    (hT1 : HasT1InBMO T K) (hT : ∀ φ ψ, T φ ψ = -T ψ φ) (hK : ∀ x y, K y x = -K x y) :
    HasTransposeT1InBMO T K := by
  rcases hT1 with ⟨b, hb, hpair⟩
  refine ⟨-b, hb.neg, fun φ η x₀ R hR hmean hsupp hη ↦ ?_⟩
  rw [show ∫ x : V, (-b) x * (φ x : ℂ) = -∫ x : V, b x * (φ x : ℂ) by
    simp only [Pi.neg_apply, neg_mul, integral_neg],
    hpair φ η x₀ R hR hmean hsupp hη, hT φ η, neg_add]
  congr 1; rw [← integral_neg]
  refine integral_congr_ae (.of_forall fun x ↦ ?_); dsimp only; rw [← integral_neg]
  exact integral_congr_ae (.of_forall fun y ↦ by dsimp only; rw [hK y x, hK y x₀]; ring)

/-- **Necessary direction (under standard Lean axioms)**: any distributional operator represented
by a bounded
operator `T₂ : Lp ℂ 2 volume →L[ℂ] Lp ℂ 2 volume` satisfies WBP with `N = 0`. -/
theorem hasWeakBoundednessProperty_of_L2_bounded
    {T : 𝓓((⊤ : Opens V), ℝ) →L[ℝ] 𝓓'((⊤ : Opens V), ℂ)}
    (T₂ : Lp ℂ 2 (volume : Measure V) →L[ℂ] Lp ℂ 2 (volume : Measure V))
    (hpair : ∀ φ ψ : 𝓓((⊤ : Opens V), ℝ),
      ∫ x : V, T₂ (testFunctionToLpComplex φ) x * (ψ x : ℂ) = T φ ψ) :
    HasWeakBoundednessProperty T := by
  set vol1 : ℝ := (volume (Metric.ball (0 : V) 1)).toReal
  have hvol1 : 0 ≤ vol1 := ENNReal.toReal_nonneg
  refine ⟨inferInstance, (‖T₂‖ * vol1).toNNReal, 0, fun x₀ r hr φ ψ hφ hψ hdφ hdψ ↦ ?_⟩
  have hL2_le : ∀ η : 𝓓((⊤ : Opens V), ℝ), tsupport (η : V → ℝ) ⊆ Metric.closedBall x₀ r →
      (∀ k ≤ 0, ∀ x : V, ‖iteratedFDeriv ℝ k (η : V → ℝ) x‖ ≤ r ^ (-(k : ℝ))) →
      ‖testFunctionToLpComplex η‖ ≤ Real.sqrt (r ^ Module.finrank ℝ V * vol1) := fun η hη hdη ↦ by
    refine Real.le_sqrt_of_sq_le ?_; rw [norm_testFunctionToLpComplex_sq]
    refine (integral_mono_of_nonneg (.of_forall fun _ ↦ sq_nonneg _)
      ((integrable_indicator_iff measurableSet_closedBall).mpr
        (integrableOn_const (C := (1 : ℝ)) measure_closedBall_lt_top.ne)) (.of_forall fun x ↦ by
          by_cases hx : x ∈ Metric.closedBall x₀ r
          · rw [indicator_of_mem hx]; have h0 := hdη 0 le_rfl x
            rw [norm_iteratedFDeriv_zero, Nat.cast_zero, neg_zero, Real.rpow_zero] at h0
            nlinarith [norm_nonneg (η x)]
          · rw [indicator_of_notMem hx,
              image_eq_zero_of_notMem_tsupport (fun hm ↦ hx (hη hm)), norm_zero,
              zero_pow two_ne_zero])).trans_eq ?_
    rw [integral_indicator_const _ measurableSet_closedBall, smul_eq_mul, mul_one,
      Measure.real_def, Measure.addHaar_closedBall volume x₀ hr.le, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity)]
  rw [← hpair φ ψ, ← inner_testFunctionToLpComplex]
  calc ‖inner ℂ (testFunctionToLpComplex ψ) (T₂ (testFunctionToLpComplex φ))‖
      ≤ ‖T₂‖ * (‖testFunctionToLpComplex φ‖ * ‖testFunctionToLpComplex ψ‖) := by
        have h1 := (norm_inner_le_norm (𝕜 := ℂ) (testFunctionToLpComplex ψ)
          (T₂ (testFunctionToLpComplex φ))).trans
          (mul_le_mul_of_nonneg_left (T₂.le_opNorm _) (norm_nonneg _))
        linarith
    _ ≤ ‖T₂‖ * (Real.sqrt (r ^ Module.finrank ℝ V * vol1) *
          Real.sqrt (r ^ Module.finrank ℝ V * vol1)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul (hL2_le φ hφ hdφ) (hL2_le ψ hψ hdψ)
          (norm_nonneg _) (Real.sqrt_nonneg _)) (norm_nonneg T₂)
    _ = ((‖T₂‖ * vol1).toNNReal : ℝ) * r ^ Module.finrank ℝ V := by
        rw [Real.mul_self_sqrt (by positivity), Real.coe_toNNReal _ (by positivity)]; ring

end DavidJourneDefs

section KernelClosure

variable {V G : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MeasurableSpace V]
  [SeminormedAddCommGroup G]

/-- Lowering the Hölder exponent `δ` of a standard Calderón–Zygmund kernel to any `0 < δ' ≤ δ`. -/
theorem IsStandardCZKernel.mono_exponent {K : V → V → G} {C₀ C : ℝ≥0} {δ δ' : ℝ}
    (hK : IsStandardCZKernel K C₀ C δ) (hδ' : 0 < δ') (hle : δ' ≤ δ) :
    IsStandardCZKernel K C₀ C δ' := by
  rw [isStandardCZKernel_iff] at hK ⊢
  rcases hK with ⟨hfin, hm, _, hsize, hs₂, hs₁⟩
  have hpow : ∀ {a b : ℝ}, 0 ≤ a → 2 * a < b →
      a ^ δ * b ^ (-((Module.finrank ℝ V : ℝ) + δ)) ≤
        a ^ δ' * b ^ (-((Module.finrank ℝ V : ℝ) + δ')) := fun {a b} ha hab ↦ by
    have hb : 0 < b := by linarith
    have hsplit : ∀ d : ℝ, a ^ d * b ^ (-((Module.finrank ℝ V : ℝ) + d)) =
        (a / b) ^ d * b ^ (-(Module.finrank ℝ V : ℝ)) := fun d ↦ by
      rw [Real.div_rpow ha hb.le, div_eq_mul_inv, mul_assoc, ← Real.rpow_neg hb.le,
        ← Real.rpow_add hb, neg_add_rev, add_comm]
    rw [hsplit δ, hsplit δ']
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hb.le _)
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · rw [zero_div, Real.zero_rpow (hδ'.trans_le hle).ne', Real.zero_rpow hδ'.ne']
    · exact Real.rpow_le_rpow_of_exponent_ge (div_pos ha_pos hb)
        ((div_le_one hb).mpr (by linarith)) hle
  exact ⟨hfin, hm, hδ', hsize,
    fun x y y' h ↦ (hs₂ x y y' h).trans
      (mul_le_mul_of_nonneg_left (hpow dist_nonneg h) C.coe_nonneg),
    fun x x' y h ↦ (hs₁ x x' y h).trans
      (mul_le_mul_of_nonneg_left (hpow dist_nonneg h) C.coe_nonneg)⟩

/-- Negation preserves standard Calderón–Zygmund kernels with identical constants. -/
theorem IsStandardCZKernel.neg {K : V → V → G} {C₀ C : ℝ≥0} {δ : ℝ}
    (hK : IsStandardCZKernel K C₀ C δ) :
    IsStandardCZKernel (fun x y ↦ -K x y) C₀ C δ := by
  rw [isStandardCZKernel_iff] at hK ⊢
  rcases hK with ⟨hfin, hm, hδ, hsize, hs₂, hs₁⟩
  refine ⟨hfin, hm.neg, hδ, fun x y hxy ↦ by simpa only [norm_neg] using hsize x y hxy,
    fun x y y' h ↦ ?_, fun x x' y h ↦ ?_⟩
  · simpa only [neg_sub_neg, norm_sub_rev] using hs₂ x y y' h
  · simpa only [neg_sub_neg, norm_sub_rev] using hs₁ x x' y h

/-- Addition preserves standard Calderón–Zygmund kernels (summing constants). -/
theorem IsStandardCZKernel.add {K₁ K₂ : V → V → G} {C₀₁ C₁ C₀₂ C₂ : ℝ≥0} {δ : ℝ}
    (h₁ : IsStandardCZKernel K₁ C₀₁ C₁ δ) (h₂ : IsStandardCZKernel K₂ C₀₂ C₂ δ) :
    IsStandardCZKernel (fun x y ↦ K₁ x y + K₂ x y) (C₀₁ + C₀₂) (C₁ + C₂) δ := by
  rw [isStandardCZKernel_iff] at h₁ h₂ ⊢
  rcases h₁ with ⟨hfin, hm₁, hδ, hsz₁, hs₂₁, hs₁₁⟩
  rcases h₂ with ⟨_, hm₂, _, hsz₂, hs₂₂, hs₁₂⟩
  refine ⟨hfin, hm₁.add hm₂, hδ, fun x y hxy ↦ ?_, fun x y y' h ↦ ?_, fun x x' y h ↦ ?_⟩
  · calc ‖K₁ x y + K₂ x y‖ ≤ ‖K₁ x y‖ + ‖K₂ x y‖ := norm_add_le _ _
      _ ≤ _ := add_le_add (hsz₁ x y hxy) (hsz₂ x y hxy)
      _ = ((C₀₁ + C₀₂ : ℝ≥0) : ℝ) * dist x y ^ (-(Module.finrank ℝ V : ℝ)) := by push_cast; ring
  · have hsub : K₁ x y + K₂ x y - (K₁ x y' + K₂ x y') =
        (K₁ x y - K₁ x y') + (K₂ x y - K₂ x y') := by abel
    rw [hsub]
    calc ‖(K₁ x y - K₁ x y') + (K₂ x y - K₂ x y')‖
        ≤ ‖K₁ x y - K₁ x y'‖ + ‖K₂ x y - K₂ x y'‖ := norm_add_le _ _
      _ ≤ _ := add_le_add (hs₂₁ x y y' h) (hs₂₂ x y y' h)
      _ = ((C₁ + C₂ : ℝ≥0) : ℝ) *
            (dist y y' ^ δ * dist x y' ^ (-(Module.finrank ℝ V + δ))) := by push_cast; ring
  · have hsub : K₁ x y + K₂ x y - (K₁ x' y + K₂ x' y) =
        (K₁ x y - K₁ x' y) + (K₂ x y - K₂ x' y) := by abel
    rw [hsub]
    calc ‖(K₁ x y - K₁ x' y) + (K₂ x y - K₂ x' y)‖
        ≤ ‖K₁ x y - K₁ x' y‖ + ‖K₂ x y - K₂ x' y‖ := norm_add_le _ _
      _ ≤ _ := add_le_add (hs₁₁ x x' y h) (hs₁₂ x x' y h)
      _ = ((C₁ + C₂ : ℝ≥0) : ℝ) *
            (dist x x' ^ δ * dist x' y ^ (-(Module.finrank ℝ V + δ))) := by push_cast; ring

/-- Subtraction preserves standard Calderón–Zygmund kernels (summing constants). -/
theorem IsStandardCZKernel.sub {K₁ K₂ : V → V → G} {C₀₁ C₁ C₀₂ C₂ : ℝ≥0} {δ : ℝ}
    (h₁ : IsStandardCZKernel K₁ C₀₁ C₁ δ) (h₂ : IsStandardCZKernel K₂ C₀₂ C₂ δ) :
    IsStandardCZKernel (fun x y ↦ K₁ x y - K₂ x y) (C₀₁ + C₀₂) (C₁ + C₂) δ := by
  simpa only [sub_eq_add_neg] using h₁.add h₂.neg

end KernelClosure

end MeasureTheory

end
