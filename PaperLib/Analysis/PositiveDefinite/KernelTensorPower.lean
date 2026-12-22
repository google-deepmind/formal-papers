module

public import PaperLib.Analysis.PositiveDefinite.KernelOperations
public import Mathlib.Analysis.InnerProductSpace.TensorProduct

import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Isometry

/-!
# Tensor-Product and Spectral Power Reproducing Kernel Hilbert Spaces

Domain-agnostic tensor-product and spectral power operations on reproducing kernel Hilbert spaces
(`RKHS`), complementing `PaperLib.Analysis.PositiveDefinite.KernelOperations`:

1. **Completed Hilbert tensor-product Hilbert bases and Hilbert–Schmidt multiplicativity**:
   `HilbertBasis.completionTensorProduct`, exact Hilbert–Schmidt energy multiplicativity
   `ContinuousLinearMap.hilbertSchmidtEnergy_completionMapL`, Hilbert–Schmidt tensor closure
   `ContinuousLinearMap.mem_hilbertSchmidt_completionMapL`, and norm multiplicativity
   `ContinuousLinearMap.hilbertSchmidtNorm_completionMapL`.
2. **Binary and iterated tensor-product RKHSs** (`RKHS.TensorProdSpace` and
   `RKHS.FinTensorProdSpace`):
   realization of `(x₁, x₂), (y₁, y₂) ↦ k₁ x₁ y₁ * k₂ x₂ y₂`
   on `X₁ × X₂`, pure tensors `pureTensor` with multiplicative cross-norm,
   Hilbert–Schmidt closure for evaluation-preserving maps (`tensorProdMapCLM_mem_hilbertSchmidt`),
   and iterated `Fin d` product RKHSs on `∀ i : Fin d, X i`.
3. **Spectral power RKHSs** (`RKHS.PowerSpace`):
   guarded positive-power weights `RKHS.posPow`, `ℓ²`-quotient realization for
   `∑' i, posPow (μ i) β * e i x * e i y`, membership and variational norm infimum,
   bounded monotonicity inclusion `powerSpaceInclOfLe` for `β ≤ α`, and unitary `ℓ²`
   equivalence when the feature map is injective.
4. **Nontrivial positive and negative witnesses** on `Fin 2` and `ℕ`.

## Main declarations

* `HilbertBasis.completionTensorProduct`,
  `ContinuousLinearMap.hilbertSchmidtEnergy_completionMapL`,
  `ContinuousLinearMap.mem_hilbertSchmidt_completionMapL`,
  `ContinuousLinearMap.hilbertSchmidtNorm_completionMapL`.
* `RKHS.tensorEvalCLM`, `RKHS.tensorKer`, `RKHS.tensorKer_eq_bot`, `RKHS.TensorProdSpace`,
  `RKHS.instRKHSTensorProdSpace`, `RKHS.tensorProdSpaceEquivCompletion`, `RKHS.pureTensor`,
  `RKHS.norm_pureTensor`, `RKHS.kernel_tensorProdSpace`, `RKHS.tensorProdMapCLM`,
  `RKHS.tensorProdMapCLM_coe_eq`, `RKHS.tensorProdMapCLM_mem_hilbertSchmidt`,
  `RKHS.FinTensorProdSpace`, `RKHS.kernel_finTensorProdSpace`, `RKHS.finPureTensor`,
  `RKHS.finTensorProdMapCLM`, `RKHS.finTensorProdMapCLM_mem_hilbertSchmidt`.
* `RKHS.posPow`, `RKHS.powerCLM`, `RKHS.powerKer`, `RKHS.PowerSpace`,
  `RKHS.instRKHSPowerSpace`, `RKHS.kernel_powerSpace`, `RKHS.mem_powerSpace_iff`,
  `RKHS.norm_mk_powerSpace_le`, `RKHS.norm_powerSpace_eq_sInf`, `RKHS.powerSpaceInclOfLe`,
  `RKHS.powerSpaceEquivLp`.
* `RKHS.tensorProdSpace_finTwo_witnesses`, `RKHS.powerSpace_finTwo_witnesses`.

## References

* Ingo Steinwart, *When does a Gaussian process have its paths in a reproducing kernel Hilbert
  space?*, arXiv:2407.11898 (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open ContinuousLinearMap InnerProductSpace Submodule UniformSpace
open scoped ComplexConjugate ComplexOrder ENNReal InnerProductSpace NNReal TensorProduct lp

universe u v w w'

namespace RKHS

/-! ### 1. Completed Hilbert Tensor Bases and Hilbert–Schmidt Multiplicativity -/

section HilbertTensorProductHS

variable {𝕜 E₁ E₂ F₁ F₂ ι₁ ι₂ : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E₁] [InnerProductSpace 𝕜 E₁] [CompleteSpace E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace 𝕜 E₂] [CompleteSpace E₂]
  [NormedAddCommGroup F₁] [InnerProductSpace 𝕜 F₁]
  [NormedAddCommGroup F₂] [InnerProductSpace 𝕜 F₂]

omit [CompleteSpace E₁] [CompleteSpace E₂] in
private lemma eq_zero_of_forall_inner_coe_tmul {Ψ : Completion (E₁ ⊗[𝕜] E₂)}
    {s₁ : Set E₁} (hs₁ : (Submodule.span 𝕜 s₁).topologicalClosure = ⊤)
    {s₂ : Set E₂} (hs₂ : (Submodule.span 𝕜 s₂).topologicalClosure = ⊤)
    (hΨ : ∀ a ∈ s₁, ∀ b ∈ s₂,
      ⟪((a ⊗ₜ[𝕜] b : E₁ ⊗[𝕜] E₂) : Completion (E₁ ⊗[𝕜] E₂)), Ψ⟫_𝕜 =
        0) :
    Ψ = 0 := by
  have step1 : ∀ a ∈ s₁, ∀ y : E₂,
      ⟪((a ⊗ₜ[𝕜] y : E₁ ⊗[𝕜] E₂) : Completion (E₁ ⊗[𝕜] E₂)), Ψ⟫_𝕜 =
        0 := by
    intro a ha y
    let K₂ : Submodule 𝕜 E₂ :=
      { carrier := {y : E₂ |
          ⟪((a ⊗ₜ[𝕜] y : E₁ ⊗[𝕜] E₂) : Completion (E₁ ⊗[𝕜] E₂)),
            Ψ⟫_𝕜 = 0}
        zero_mem' := by simp
        add_mem' := fun {y₁ y₂} hy₁ hy₂ ↦ by
          simp only [Set.mem_ofPred_eq, TensorProduct.tmul_add, Completion.coe_add]
            at hy₁ hy₂ ⊢
          rw [inner_add_left, hy₁, hy₂, add_zero]
        smul_mem' := fun c {y} hy ↦ by
          simp only [Set.mem_ofPred_eq, TensorProduct.tmul_smul, Completion.coe_smul,
            inner_smul_left] at hy ⊢
          rw [hy, mul_zero] }
    have hcont : Continuous fun y : E₂ ↦
        ⟪((a ⊗ₜ[𝕜] y : E₁ ⊗[𝕜] E₂) : Completion (E₁ ⊗[𝕜] E₂)),
          Ψ⟫_𝕜 :=
      Continuous.inner ((Completion.continuous_coe (α := E₁ ⊗[𝕜] E₂)).comp
        (TensorProduct.mkL 𝕜 E₁ E₂ a).continuous) continuous_const
    have hle : Submodule.span 𝕜 s₂ ≤ K₂ := Submodule.span_le.mpr fun b hb ↦ hΨ a ha b hb
    have htc : (Submodule.span 𝕜 s₂).topologicalClosure ≤ K₂ :=
      (Submodule.span 𝕜 s₂).topologicalClosure_minimal hle (isClosed_eq hcont continuous_const)
    rw [hs₂] at htc
    exact (SetLike.ext_iff.mp (top_unique htc) y).mpr trivial
  have step2 : ∀ x : E₁, ∀ y : E₂,
      ⟪((x ⊗ₜ[𝕜] y : E₁ ⊗[𝕜] E₂) : Completion (E₁ ⊗[𝕜] E₂)), Ψ⟫_𝕜 =
        0 := by
    intro x y
    let K₁ : Submodule 𝕜 E₁ :=
      { carrier := {x : E₁ |
          ⟪((x ⊗ₜ[𝕜] y : E₁ ⊗[𝕜] E₂) : Completion (E₁ ⊗[𝕜] E₂)),
            Ψ⟫_𝕜 = 0}
        zero_mem' := by simp
        add_mem' := fun {x₁ x₂} hx₁ hx₂ ↦ by
          simp only [Set.mem_ofPred_eq] at hx₁ hx₂ ⊢
          rw [TensorProduct.add_tmul, Completion.coe_add, inner_add_left, hx₁, hx₂, add_zero]
        smul_mem' := fun c {x} hx ↦ by
          simp only [Set.mem_ofPred_eq] at hx ⊢
          rw [← TensorProduct.smul_tmul', Completion.coe_smul, inner_smul_left, hx, mul_zero] }
    have hcont : Continuous fun x : E₁ ↦
        ⟪((x ⊗ₜ[𝕜] y : E₁ ⊗[𝕜] E₂) : Completion (E₁ ⊗[𝕜] E₂)),
          Ψ⟫_𝕜 :=
      Continuous.inner ((Completion.continuous_coe (α := E₁ ⊗[𝕜] E₂)).comp
        ((TensorProduct.mkL 𝕜 E₁ E₂).flip y).continuous) continuous_const
    have hle : Submodule.span 𝕜 s₁ ≤ K₁ := Submodule.span_le.mpr fun a ha ↦ step1 a ha y
    have htc : (Submodule.span 𝕜 s₁).topologicalClosure ≤ K₁ :=
      (Submodule.span 𝕜 s₁).topologicalClosure_minimal hle (isClosed_eq hcont continuous_const)
    rw [hs₁] at htc
    exact (SetLike.ext_iff.mp (top_unique htc) x).mpr trivial
  refine Completion.denseRange_coe.eq_zero_of_inner_right 𝕜 fun t ↦ ?_
  induction t using TensorProduct.inductionOn with
  | tmul x y => exact step2 x y
  | add t₁ t₂ ht₁ ht₂ => rw [Completion.coe_add, inner_add_left, ht₁, ht₂, add_zero]

/-- Hilbert basis of the completed tensor product `UniformSpace.Completion (E₁ ⊗[𝕜] E₂)`
induced by Hilbert bases `b₁` of `E₁` and `b₂` of `E₂`. -/
def _root_.HilbertBasis.completionTensorProduct (b₁ : HilbertBasis ι₁ 𝕜 E₁)
    (b₂ : HilbertBasis ι₂ 𝕜 E₂) :
    HilbertBasis (ι₁ × ι₂) 𝕜 (Completion (E₁ ⊗[𝕜] E₂)) := by
  classical
  refine HilbertBasis.mkOfOrthogonalEqBot
    (v := fun p : ι₁ × ι₂ ↦
      ((b₁ p.1 ⊗ₜ[𝕜] b₂ p.2 : E₁ ⊗[𝕜] E₂) :
        Completion (E₁ ⊗[𝕜] E₂))) ?_ ?_
  · rw [orthonormal_iff_ite]
    rintro ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    rw [Completion.inner_coe, TensorProduct.inner_tmul,
      orthonormal_iff_ite.mp b₁.orthonormal i₁ j₁,
      orthonormal_iff_ite.mp b₂.orthonormal i₂ j₂]
    by_cases h1 : i₁ = j₁ <;> by_cases h2 : i₂ = j₂ <;> simp [h1, h2]
  · refine (Submodule.eq_bot_iff _).2 fun Ψ hΨ ↦ ?_
    rw [Submodule.mem_orthogonal] at hΨ
    refine eq_zero_of_forall_inner_coe_tmul b₁.dense_span b₂.dense_span ?_
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    exact hΨ _ (Submodule.subset_span ⟨(i, j), rfl⟩)

omit [CompleteSpace E₁] [CompleteSpace E₂] in
/-- Evaluation formula for `HilbertBasis.completionTensorProduct`. -/
@[simp, grind =]
theorem _root_.HilbertBasis.completionTensorProduct_apply (b₁ : HilbertBasis ι₁ 𝕜 E₁)
    (b₂ : HilbertBasis ι₂ 𝕜 E₂) (i : ι₁) (j : ι₂) :
    b₁.completionTensorProduct b₂ (i, j) =
      ((b₁ i ⊗ₜ[𝕜] b₂ j : E₁ ⊗[𝕜] E₂) : Completion (E₁ ⊗[𝕜] E₂)) := by
  rw [HilbertBasis.completionTensorProduct, HilbertBasis.coe_mkOfOrthogonalEqBot]

omit [CompleteSpace E₁] [CompleteSpace E₂] in
/-- Exact multiplicative Hilbert–Schmidt energy identity for completed tensor products of
continuous linear maps: `E((T₁ ⊗ T₂).completion) = E(T₁) * E(T₂)`. -/
theorem _root_.ContinuousLinearMap.hilbertSchmidtEnergy_completionMapL
    (T₁ : E₁ →L[𝕜] F₁) (T₂ : E₂ →L[𝕜] F₂)
    (b₁ : HilbertBasis ι₁ 𝕜 E₁) (b₂ : HilbertBasis ι₂ 𝕜 E₂) :
    (TensorProduct.mapL T₁ T₂).completion.hilbertSchmidtEnergy
        (b₁.completionTensorProduct b₂) =
      T₁.hilbertSchmidtEnergy b₁ * T₂.hilbertSchmidtEnergy b₂ := by
  rw [ContinuousLinearMap.hilbertSchmidtEnergy_def, ContinuousLinearMap.hilbertSchmidtEnergy_def,
    ContinuousLinearMap.hilbertSchmidtEnergy_def]
  have hterm (p : ι₁ × ι₂) :
      ‖(TensorProduct.mapL T₁ T₂).completion (b₁.completionTensorProduct b₂ p)‖ₑ ^ 2 =
        ‖T₁ (b₁ p.1)‖ₑ ^ 2 * ‖T₂ (b₂ p.2)‖ₑ ^ 2 := by
    rcases p with ⟨i, j⟩
    rw [HilbertBasis.completionTensorProduct_apply,
      ContinuousLinearMap.completion_apply_coe, TensorProduct.mapL_tmul,
      UniformSpace.Completion.eNorm_coe, TensorProduct.eNorm_tmul, mul_pow]
  simp_rw [hterm]
  rw [tsum_prod']
  simp_rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]

/-- **Hilbert–Schmidt tensor closure**: if `T₁` and `T₂` belong to the Hilbert–Schmidt
ideal, then `(TensorProduct.mapL T₁ T₂).completion` belongs to the Hilbert–Schmidt ideal on
the completed tensor product. -/
theorem _root_.ContinuousLinearMap.mem_hilbertSchmidt_completionMapL
    [CompleteSpace F₁] [CompleteSpace F₂]
    {T₁ : E₁ →L[𝕜] F₁} {T₂ : E₂ →L[𝕜] F₂}
    (hT₁ : T₁ ∈
      ((TauCeti.OperatorIdealFamily.hilbertSchmidt 𝕜).operatorGauge E₁ F₁).finiteSubmodule)
    (hT₂ : T₂ ∈
      ((TauCeti.OperatorIdealFamily.hilbertSchmidt 𝕜).operatorGauge E₂ F₂).finiteSubmodule) :
    (TensorProduct.mapL T₁ T₂).completion ∈
      ((TauCeti.OperatorIdealFamily.hilbertSchmidt 𝕜).operatorGauge
        (Completion (E₁ ⊗[𝕜] E₂)) (Completion (F₁ ⊗[𝕜] F₂))).finiteSubmodule := by
  obtain ⟨_, b₁, -⟩ := exists_hilbertBasis 𝕜 E₁
  obtain ⟨_, b₂, -⟩ := exists_hilbertBasis 𝕜 E₂
  rw [TauCeti.OperatorIdealFamily.mem_finiteSubmodule_hilbertSchmidt_iff _
    (b₁.completionTensorProduct b₂),
    ContinuousLinearMap.hilbertSchmidtEnergy_completionMapL]
  have h1 := (TauCeti.OperatorIdealFamily.mem_finiteSubmodule_hilbertSchmidt_iff T₁ b₁).mp hT₁
  have h2 := (TauCeti.OperatorIdealFamily.mem_finiteSubmodule_hilbertSchmidt_iff T₂ b₂).mp hT₂
  exact ENNReal.mul_ne_top h1 h2

/-- **Multiplicativity of the Hilbert–Schmidt norm on completed tensor products**:
`‖(T₁ ⊗ T₂).completion‖_HS = ‖T₁‖_HS * ‖T₂‖_HS`. -/
theorem _root_.ContinuousLinearMap.hilbertSchmidtNorm_completionMapL
    [CompleteSpace F₁] [CompleteSpace F₂]
    (T₁ : E₁ →L[𝕜] F₁) (T₂ : E₂ →L[𝕜] F₂) :
    (TensorProduct.mapL T₁ T₂).completion.hilbertSchmidtNorm =
      T₁.hilbertSchmidtNorm * T₂.hilbertSchmidtNorm := by
  obtain ⟨_, b₁, -⟩ := exists_hilbertBasis 𝕜 E₁
  obtain ⟨_, b₂, -⟩ := exists_hilbertBasis 𝕜 E₂
  rw [ContinuousLinearMap.hilbertSchmidtNorm_eq_sqrt _ (b₁.completionTensorProduct b₂),
    ContinuousLinearMap.hilbertSchmidtEnergy_completionMapL, ENNReal.toReal_mul,
    Real.sqrt_mul ENNReal.toReal_nonneg,
    ← ContinuousLinearMap.hilbertSchmidtNorm_eq_sqrt T₁ b₁,
    ← ContinuousLinearMap.hilbertSchmidtNorm_eq_sqrt T₂ b₂]

private lemma hilbertSchmidt_conj_equiv [CompleteSpace F₁] [CompleteSpace F₂]
    (e : E₁ ≃ₗᵢ[𝕜] E₂) (e' : F₁ ≃ₗᵢ[𝕜] F₂) (T : E₂ →L[𝕜] F₂)
    (hT : T ∈ ((TauCeti.OperatorIdealFamily.hilbertSchmidt 𝕜).operatorGauge
      E₂ F₂).finiteSubmodule) :
    (e'.symm.toLinearIsometry.toContinuousLinearMap ∘L T ∘L
        e.toLinearIsometry.toContinuousLinearMap) ∈
      ((TauCeti.OperatorIdealFamily.hilbertSchmidt 𝕜).operatorGauge
        E₁ F₁).finiteSubmodule ∧
      (e'.symm.toLinearIsometry.toContinuousLinearMap ∘L T ∘L
        e.toLinearIsometry.toContinuousLinearMap).hilbertSchmidtNorm =
          T.hilbertSchmidtNorm := by
  let U := e'.symm.toLinearIsometry.toContinuousLinearMap
  let V := e.toLinearIsometry.toContinuousLinearMap
  have hU : ∀ z, ‖U z‖ = ‖z‖ := e'.symm.norm_map
  have hVadj : ContinuousLinearMap.adjoint V = e.symm.toLinearIsometry.toContinuousLinearMap :=
    ((ContinuousLinearMap.eq_adjoint_iff e.symm.toLinearIsometry.toContinuousLinearMap V).2
      fun a b ↦ e.symm.inner_map_eq_flip a b).symm
  have hV : ∀ z, ‖ContinuousLinearMap.adjoint V z‖ = ‖z‖ := fun z ↦ by
    rw [hVadj]; exact e.symm.norm_map z
  obtain ⟨_, b, -⟩ := exists_hilbertBasis 𝕜 E₁
  obtain ⟨_, c, -⟩ := exists_hilbertBasis 𝕜 E₂
  have hfin : T.hilbertSchmidtEnergy c ≠ ∞ :=
    (TauCeti.OperatorIdealFamily.mem_finiteSubmodule_hilbertSchmidt_iff T c).mp hT
  refine ⟨?_, ContinuousLinearMap.hilbertSchmidtNorm_isometry_comp_coisometry U hU T V hV⟩
  rw [TauCeti.OperatorIdealFamily.mem_finiteSubmodule_hilbertSchmidt_iff _ b,
    ContinuousLinearMap.hilbertSchmidtEnergy_isometry_comp_coisometry U hU T V hV b c]
  exact hfin

end HilbertTensorProductHS

/-! ### 2. Binary and Iterated Tensor-Product RKHSs (`RKHS.TensorProdSpace`) -/

section TensorProdRKHS

private lemma kerFun_one_dense {𝕜 X H : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H] [RKHS 𝕜 H X 𝕜] :
    (Submodule.span 𝕜 (Set.range fun x : X ↦ kerFun H x 1)).topologicalClosure = ⊤ := by
  have hsub : Submodule.span 𝕜 {kerFun H x c | (x : X) (c : 𝕜)} ≤
      Submodule.span 𝕜 (Set.range fun x : X ↦ kerFun H x 1) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨x, c, rfl⟩
    rw [show kerFun H x c = c • kerFun H x 1 by rw [← map_smul, smul_eq_mul, mul_one]]
    exact Submodule.smul_mem _ c (Submodule.subset_span ⟨x, rfl⟩)
  exact top_unique (kerFun_dense (H := H) ▸ Submodule.topologicalClosure_mono hsub)

variable {𝕜 X₁ X₂ : Type*} [RCLike 𝕜]

section TensorBase

variable (H₁ : Type*) [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁] [CompleteSpace H₁]
  [RKHS 𝕜 H₁ X₁ 𝕜]
variable (H₂ : Type*) [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂] [CompleteSpace H₂]
  [RKHS 𝕜 H₂ X₂ 𝕜]

/-- Evaluation operator on `Completion (H₁ ⊗[𝕜] H₂)` at `(x₁, x₂)` given by inner
product with `kerFun H₁ x₁ 1 ⊗ₜ kerFun H₂ x₂ 1`. -/
@[expose]
def tensorEvalCLM : Completion (H₁ ⊗[𝕜] H₂) →L[𝕜] (X₁ × X₂ → 𝕜) :=
  ContinuousLinearMap.pi fun p ↦
    innerSL 𝕜 (((kerFun H₁ p.1 1 ⊗ₜ[𝕜] kerFun H₂ p.2 1 : H₁ ⊗[𝕜] H₂) :
      Completion (H₁ ⊗[𝕜] H₂)))

/-- Nullspace of `RKHS.tensorEvalCLM` (proved equal to `⊥` in `tensorKer_eq_bot`). -/
@[expose]
def tensorKer : Submodule 𝕜 (Completion (H₁ ⊗[𝕜] H₂)) :=
  (tensorEvalCLM H₁ H₂).ker

/-- Unfolding equation for `RKHS.tensorKer`. -/
theorem tensorKer_def : tensorKer H₁ H₂ = (tensorEvalCLM H₁ H₂).ker := rfl

instance instIsClosedTensorKer :
    IsClosed (tensorKer H₁ H₂ : Set (Completion (H₁ ⊗[𝕜] H₂))) :=
  (tensorEvalCLM H₁ H₂).isClosed_ker

/-- `RKHS.tensorEvalCLM` is injective: `tensorKer H₁ H₂ = ⊥`. -/
theorem tensorKer_eq_bot : tensorKer H₁ H₂ = ⊥ := by
  rw [eq_bot_iff]
  intro Ψ hΨ
  rw [tensorKer_def, LinearMap.mem_ker, funext_iff] at hΨ
  rw [Submodule.mem_bot]
  refine eq_zero_of_forall_inner_coe_tmul kerFun_one_dense kerFun_one_dense ?_
  rintro _ ⟨x₁, rfl⟩ _ ⟨x₂, rfl⟩
  exact hΨ (x₁, x₂)

end TensorBase

/-- Tensor-product reproducing kernel Hilbert space on `X₁ × X₂`. -/
abbrev TensorProdSpace (H₁ : Type*) [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁]
    [CompleteSpace H₁] [RKHS 𝕜 H₁ X₁ 𝕜]
    (H₂ : Type*) [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂]
    [CompleteSpace H₂] [RKHS 𝕜 H₂ X₂ 𝕜] :=
  Completion (H₁ ⊗[𝕜] H₂) ⧸ tensorKer H₁ H₂

variable (H₁ : Type*) [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁] [CompleteSpace H₁]
  [RKHS 𝕜 H₁ X₁ 𝕜]
variable (H₂ : Type*) [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂] [CompleteSpace H₂]
  [RKHS 𝕜 H₂ X₂ 𝕜]

/-- Reproducing kernel Hilbert space structure on `TensorProdSpace H₁ H₂` over
`X₁ × X₂ → 𝕜`. -/
instance instRKHSTensorProdSpace : RKHS 𝕜 (TensorProdSpace H₁ H₂) (X₁ × X₂) 𝕜 where
  coeCLM := (tensorKer H₁ H₂).liftQL (tensorEvalCLM H₁ H₂) (by rw [tensorKer_def])
  coeCLM_injective := fun f g hfg ↦ by
    refine (Function.Injective.eq_iff ?_).mp hfg
    change Function.Injective ⇑((tensorKer H₁ H₂).liftQ
      (tensorEvalCLM H₁ H₂).toLinearMap _)
    rw [← LinearMap.ker_eq_bot]
    exact Submodule.ker_liftQ_eq_bot _ _ _ (by rw [tensorKer_def])

/-- Canonical linear isometry equivalence
`TensorProdSpace H₁ H₂ ≃ₗᵢ[𝕜] Completion (H₁ ⊗[𝕜] H₂)`. -/
def tensorProdSpaceEquivCompletion :
    TensorProdSpace H₁ H₂ ≃ₗᵢ[𝕜] Completion (H₁ ⊗[𝕜] H₂) :=
  quotientEquivOfKerEqBot (tensorKer_eq_bot H₁ H₂)

variable {H₁ H₂}

@[simp]
theorem tensorProdSpaceEquivCompletion_mk (Ψ : Completion (H₁ ⊗[𝕜] H₂)) :
    tensorProdSpaceEquivCompletion H₁ H₂ (Submodule.Quotient.mk Ψ) = Ψ :=
  quotientEquivOfKerEqBot_mk (tensorKer_eq_bot H₁ H₂) Ψ

@[simp]
theorem tensorProdSpaceEquivCompletion_symm_apply (Ψ : Completion (H₁ ⊗[𝕜] H₂)) :
    (tensorProdSpaceEquivCompletion H₁ H₂).symm Ψ = Submodule.Quotient.mk Ψ := by
  rw [LinearIsometryEquiv.symm_apply_eq]
  exact (tensorProdSpaceEquivCompletion_mk Ψ).symm

/-- Pure tensor `u ⊗ v` inside `TensorProdSpace H₁ H₂`. -/
@[expose]
def pureTensor (u : H₁) (v : H₂) : TensorProdSpace H₁ H₂ :=
  Submodule.Quotient.mk
    (((u ⊗ₜ[𝕜] v : H₁ ⊗[𝕜] H₂) : Completion (H₁ ⊗[𝕜] H₂)))

/-- Unfolding formula for `RKHS.pureTensor`. -/
theorem pureTensor_def (u : H₁) (v : H₂) :
    pureTensor u v =
      Submodule.Quotient.mk
        (((u ⊗ₜ[𝕜] v : H₁ ⊗[𝕜] H₂) : Completion (H₁ ⊗[𝕜] H₂))) :=
  rfl

/-- Evaluating a pure tensor `pureTensor u v` at `(x₁, x₂)` returns `u x₁ * v x₂`. -/
@[simp, grind =]
theorem pureTensor_apply (u : H₁) (v : H₂) (p : X₁ × X₂) :
    pureTensor u v p = u p.1 * v p.2 := by
  change tensorEvalCLM H₁ H₂
    (((u ⊗ₜ[𝕜] v : H₁ ⊗[𝕜] H₂) : Completion (H₁ ⊗[𝕜] H₂))) p =
      u p.1 * v p.2
  simp [tensorEvalCLM, Completion.inner_coe, TensorProduct.inner_tmul]

/-- Inner product of two pure tensors in `TensorProdSpace H₁ H₂`. -/
theorem inner_pureTensor (u₁ u₂ : H₁) (v₁ v₂ : H₂) :
    ⟪pureTensor u₁ v₁, pureTensor u₂ v₂⟫_𝕜 =
      ⟪u₁, u₂⟫_𝕜 * ⟪v₁, v₂⟫_𝕜 := by
  rw [← (tensorProdSpaceEquivCompletion H₁ H₂).inner_map_map]
  simp only [pureTensor_def, tensorProdSpaceEquivCompletion_mk, Completion.inner_coe,
    TensorProduct.inner_tmul]

/-- Multiplicative cross-norm on pure tensors: `‖pureTensor u v‖ = ‖u‖ * ‖v‖`. -/
@[simp]
theorem norm_pureTensor (u : H₁) (v : H₂) :
    ‖pureTensor u v‖ = ‖u‖ * ‖v‖ := by
  rw [pureTensor_def, ← (tensorProdSpaceEquivCompletion H₁ H₂).norm_map,
    tensorProdSpaceEquivCompletion_mk, Completion.norm_coe, TensorProduct.norm_tmul]

/-- Reproducing kernel vector of `TensorProdSpace H₁ H₂` at `p = (x₁, x₂)`. -/
@[simp]
theorem kerFun_tensorProdSpace (p : X₁ × X₂) :
    kerFun (TensorProdSpace H₁ H₂) p 1 =
      pureTensor (kerFun H₁ p.1 1) (kerFun H₂ p.2 1) := by
  refine ext_inner_right 𝕜 fun f ↦ ?_
  obtain ⟨Ψ, rfl⟩ := Submodule.Quotient.mk_surjective (tensorKer H₁ H₂) f
  rw [kerFun_inner, RCLike.inner_apply, map_one, mul_one, pureTensor_def]
  have hmem₁ : (((kerFun H₁ p.1 1 ⊗ₜ[𝕜] kerFun H₂ p.2 1 : H₁ ⊗[𝕜] H₂) :
      Completion (H₁ ⊗[𝕜] H₂))) ∈ (tensorKer H₁ H₂)ᗮ := by
    rw [tensorKer_eq_bot, Submodule.bot_orthogonal_eq_top]; trivial
  have hmem₂ : Ψ ∈ (tensorKer H₁ H₂)ᗮ := by
    rw [tensorKer_eq_bot, Submodule.bot_orthogonal_eq_top]; trivial
  rw [Submodule.Quotient.inner_mk_mk _ _ _ hmem₁ hmem₂]
  rfl

/-- **Tensor-product reproducing kernel identity**:
`kernel (TensorProdSpace H₁ H₂) p q 1 = kernel H₁ p.1 q.1 1 * kernel H₂ p.2 q.2 1`. -/
@[simp]
theorem kernel_tensorProdSpace (p q : X₁ × X₂) :
    kernel (TensorProdSpace H₁ H₂) p q 1 = kernel H₁ p.1 q.1 1 * kernel H₂ p.2 q.2 1 := by
  rw [← kerFun_apply, kerFun_tensorProdSpace, pureTensor_apply, kerFun_apply, kerFun_apply]

section TensorFunctoriality

variable {H₁' H₂' : Type*}
  [NormedAddCommGroup H₁'] [InnerProductSpace 𝕜 H₁'] [CompleteSpace H₁']
  [RKHS 𝕜 H₁' X₁ 𝕜]
  [NormedAddCommGroup H₂'] [InnerProductSpace 𝕜 H₂'] [CompleteSpace H₂']
  [RKHS 𝕜 H₂' X₂ 𝕜]

/-- Completed tensor product of continuous linear maps `J₁ : H₁ →L[𝕜] H₁'` and
`J₂ : H₂ →L[𝕜] H₂'` lifted to
`TensorProdSpace H₁ H₂ →L[𝕜] TensorProdSpace H₁' H₂'`. -/
@[expose]
def tensorProdMapCLM (J₁ : H₁ →L[𝕜] H₁') (J₂ : H₂ →L[𝕜] H₂') :
    TensorProdSpace H₁ H₂ →L[𝕜] TensorProdSpace H₁' H₂' :=
  (tensorProdSpaceEquivCompletion H₁' H₂').symm.toLinearIsometry.toContinuousLinearMap ∘L
    (TensorProduct.mapL J₁ J₂).completion ∘L
    (tensorProdSpaceEquivCompletion H₁ H₂).toLinearIsometry.toContinuousLinearMap

/-- Action of `RKHS.tensorProdMapCLM` on pure tensors. -/
@[simp, grind =]
theorem tensorProdMapCLM_pureTensor (J₁ : H₁ →L[𝕜] H₁') (J₂ : H₂ →L[𝕜] H₂')
    (u : H₁) (v : H₂) :
    tensorProdMapCLM J₁ J₂ (pureTensor u v) = pureTensor (J₁ u) (J₂ v) := by
  dsimp only [tensorProdMapCLM, pureTensor_def, ContinuousLinearMap.comp_apply,
    LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry]
  rw [tensorProdSpaceEquivCompletion_mk, ContinuousLinearMap.completion_apply_coe,
    TensorProduct.mapL_tmul, tensorProdSpaceEquivCompletion_symm_apply]

/-- If `J₁` and `J₂` preserve evaluation, then `tensorProdMapCLM J₁ J₂` preserves evaluation
on `X₁ × X₂`. -/
theorem tensorProdMapCLM_coe_eq {J₁ : H₁ →L[𝕜] H₁'} {J₂ : H₂ →L[𝕜] H₂'}
    (hJ₁ : ∀ u x₁, J₁ u x₁ = u x₁) (hJ₂ : ∀ v x₂, J₂ v x₂ = v x₂)
    (Ψ : TensorProdSpace H₁ H₂) (p : X₁ × X₂) :
    tensorProdMapCLM J₁ J₂ Ψ p = Ψ p := by
  rw [← (tensorProdSpaceEquivCompletion H₁ H₂).symm_apply_apply Ψ]
  set x := tensorProdSpaceEquivCompletion H₁ H₂ Ψ
  have hcont₁ : Continuous fun z : Completion (H₁ ⊗[𝕜] H₂) ↦
      tensorProdMapCLM J₁ J₂ ((tensorProdSpaceEquivCompletion H₁ H₂).symm z) p := by
    have hc := (eval (TensorProdSpace H₁' H₂') p).continuous.comp
      ((tensorProdMapCLM J₁ J₂).continuous.comp
        (tensorProdSpaceEquivCompletion H₁ H₂).symm.continuous)
    simpa only [Function.comp_def, eval_apply] using hc
  have hcont₂ : Continuous fun z : Completion (H₁ ⊗[𝕜] H₂) ↦
      (tensorProdSpaceEquivCompletion H₁ H₂).symm z p := by
    have hc := (eval (TensorProdSpace H₁ H₂) p).continuous.comp
      (tensorProdSpaceEquivCompletion H₁ H₂).symm.continuous
    simpa only [Function.comp_def, eval_apply] using hc
  refine Completion.induction_on x (isClosed_eq hcont₁ hcont₂) fun t ↦ ?_
  induction t using TensorProduct.inductionOn with
  | tmul u v =>
    rw [tensorProdSpaceEquivCompletion_symm_apply]
    change tensorProdMapCLM J₁ J₂ (pureTensor u v) p = pureTensor u v p
    simp [hJ₁, hJ₂]
  | add t₁ t₂ ht₁ ht₂ =>
    simp only [Completion.coe_add, map_add, RKHS.coe_add, Pi.add_apply] at ht₁ ht₂ ⊢
    rw [ht₁, ht₂]

/-- **Hilbert–Schmidt tensor closure**: if `J₁` and `J₂` are Hilbert–Schmidt, then
`tensorProdMapCLM J₁ J₂` is Hilbert–Schmidt with Hilbert–Schmidt norm
`J₁.hilbertSchmidtNorm * J₂.hilbertSchmidtNorm`. -/
theorem tensorProdMapCLM_mem_hilbertSchmidt
    {J₁ : H₁ →L[𝕜] H₁'} {J₂ : H₂ →L[𝕜] H₂'}
    (hJ₁ : J₁ ∈
      ((TauCeti.OperatorIdealFamily.hilbertSchmidt 𝕜).operatorGauge H₁ H₁').finiteSubmodule)
    (hJ₂ : J₂ ∈
      ((TauCeti.OperatorIdealFamily.hilbertSchmidt 𝕜).operatorGauge
        H₂ H₂').finiteSubmodule) :
    (tensorProdMapCLM J₁ J₂) ∈
        ((TauCeti.OperatorIdealFamily.hilbertSchmidt 𝕜).operatorGauge
          (TensorProdSpace H₁ H₂) (TensorProdSpace H₁' H₂')).finiteSubmodule ∧
      (tensorProdMapCLM J₁ J₂).hilbertSchmidtNorm =
        J₁.hilbertSchmidtNorm * J₂.hilbertSchmidtNorm := by
  have ⟨hm, hn⟩ := hilbertSchmidt_conj_equiv (tensorProdSpaceEquivCompletion H₁ H₂)
    (tensorProdSpaceEquivCompletion H₁' H₂') (TensorProduct.mapL J₁ J₂).completion
    (ContinuousLinearMap.mem_hilbertSchmidt_completionMapL hJ₁ hJ₂)
  exact ⟨hm, hn.trans (ContinuousLinearMap.hilbertSchmidtNorm_completionMapL J₁ J₂)⟩

end TensorFunctoriality

end TensorProdRKHS

section FinTensorProduct

/-- Minimal Kolmogorov RKHS of constant-one functions on `α`. -/
abbrev ConstOneSpace (𝕜 : Type u) [RCLike 𝕜] (α : Type v) :=
  @Matrix.PosSemidef.KolmogorovSpace 𝕜 _ α (fun _ _ ↦ (1 : 𝕜))
    (TauCeti.posSemidef_of_inner_eq (Φ₀ := fun _ : α ↦ (1 : 𝕜)) fun _ _ ↦ by
      rw [RCLike.inner_apply, map_one, one_mul])

private lemma kernel_constOneSpace (𝕜 : Type u) [RCLike 𝕜] (α : Type v) (x y : α) :
    kernel (ConstOneSpace 𝕜 α) x y 1 = 1 := by
  have hpsd : Matrix.PosSemidef (fun _ _ : α ↦ (1 : 𝕜)) :=
    TauCeti.posSemidef_of_inner_eq (Φ₀ := fun _ : α ↦ (1 : 𝕜)) fun _ _ ↦ by
      rw [RCLike.inner_apply, map_one, one_mul]
  let _ : Fact (TauCeti.positiveDefiniteKernelOperator
      (fun _ _ : α ↦ (1 : 𝕜))).PosSemidef :=
    ⟨TauCeti.posSemidef_positiveDefiniteKernelOperator hpsd⟩
  rw [OfKernel.kernel_ofKernel]
  change (TauCeti.positiveDefiniteKernelOperator (fun _ _ : α ↦ (1 : 𝕜)) x y) 1 = 1
  rw [TauCeti.positiveDefiniteKernelOperator_apply]
  simp

private def constOneSpaceEquivScalar (𝕜 : Type u) [RCLike 𝕜] (α : Type v) [Nonempty α] :
    ConstOneSpace 𝕜 α ≃ₗᵢ[𝕜] 𝕜 := by
  let a₀ : α := Classical.arbitrary α
  have hpsd : Matrix.PosSemidef (fun _ _ : α ↦ (1 : 𝕜)) :=
    TauCeti.posSemidef_of_inner_eq (Φ₀ := fun _ : α ↦ (1 : 𝕜)) fun _ _ ↦ by
      rw [RCLike.inner_apply, map_one, one_mul]
  refine Matrix.PosSemidef.kolmogorovEquiv hpsd (fun _ ↦ (1 : 𝕜))
    (fun _ _ ↦ by rw [RCLike.inner_apply, map_one, one_mul]) ?_
  have hsp : Submodule.span 𝕜 (Set.range fun _ : α ↦ (1 : 𝕜)) = ⊤ :=
    top_unique fun z _ ↦ by
      have hz : z • (1 : 𝕜) = z := (smul_eq_mul z 1).trans (mul_one z)
      rw [← hz]
      exact Submodule.smul_mem _ z (Submodule.subset_span ⟨a₀, rfl⟩)
  rw [hsp]
  exact top_unique (Submodule.le_topologicalClosure ⊤)

/-- RKHS instance for the `d = 0` base case of `FinTensorProdSpace`. -/
@[expose, instance_reducible]
def finTensorZeroRKHS {𝕜 : Type u} [RCLike 𝕜] (X : Fin 0 → Type v)
    (H : Fin 0 → Type w) [∀ i, NormedAddCommGroup (H i)]
    [∀ i, InnerProductSpace 𝕜 (H i)] :
    RKHS 𝕜 (WithLp 2 (ConstOneSpace 𝕜 (∀ i, X i) × PiLp 2 H)) (∀ i, X i) 𝕜 where
  coeCLM := (coeCLM 𝕜 (H := ConstOneSpace 𝕜 (∀ i, X i))).comp
    ((ContinuousLinearMap.fst 𝕜 (ConstOneSpace 𝕜 (∀ i, X i)) (PiLp 2 H)).comp
      (WithLp.prodContinuousLinearEquiv 2 𝕜
        (ConstOneSpace 𝕜 (∀ i, X i)) (PiLp 2 H)).toContinuousLinearMap)
  coeCLM_injective := fun f g hfg ↦ by
    have hfst : f.fst = g.fst := coeCLM_injective (𝕜 := 𝕜) hfg
    have hsnd : f.snd = g.snd := by ext i; exact i.elim0
    exact congrArg (WithLp.toLp 2) (Prod.ext hfst hsnd)

/-- Inductive construction of the `Fin d` tensor-product RKHS carrier and its instances. -/
@[expose]
def finTensorBundle (𝕜 : Type u) [RCLike 𝕜] :
    ∀ {d : ℕ} (X : Fin d → Type v) (H : Fin d → Type w)
      [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace 𝕜 (H i)]
      [∀ i, CompleteSpace (H i)] [∀ i, RKHS 𝕜 (H i) (X i) 𝕜],
      Σ C : Type (max u v w),
        Σ' (instN : NormedAddCommGroup C)
           (instI : @InnerProductSpace 𝕜 C _ instN.toSeminormedAddCommGroup),
          PLift (@CompleteSpace C instN.toUniformSpace) ×
            @RKHS 𝕜 C (∀ i, X i) 𝕜 _ _ _ instN instI
  | 0, X, H, _, _, _, _ =>
    ⟨WithLp 2 (ConstOneSpace 𝕜 (∀ i, X i) × PiLp 2 H),
      ⟨inferInstance, ⟨inferInstance, ⟨⟨inferInstance⟩, finTensorZeroRKHS X H⟩⟩⟩⟩
  | d + 1, X, H, _, _, _, _ =>
    let tail := finTensorBundle 𝕜 (fun i : Fin d ↦ X i.succ) (fun i : Fin d ↦ H i.succ)
    let _ := tail.2.1
    let _ := tail.2.2.1
    let _ := tail.2.2.2.1.down
    let _ := tail.2.2.2.2
    ⟨PullbackSpace (TensorProdSpace (H 0) tail.1)
        (fun x : (∀ i, X i) ↦ (x 0, fun i : Fin d ↦ x i.succ)),
      ⟨inferInstance, ⟨inferInstance, ⟨⟨inferInstance⟩, inferInstance⟩⟩⟩⟩

/-- Iterated `Fin d` tensor-product RKHS on `∀ i : Fin d, X i`. -/
@[expose]
def FinTensorProdSpace {𝕜 : Type u} [RCLike 𝕜] {d : ℕ} (X : Fin d → Type v)
    (H : Fin d → Type w) [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace 𝕜 (H i)]
    [∀ i, CompleteSpace (H i)] [∀ i, RKHS 𝕜 (H i) (X i) 𝕜] : Type (max u v w) :=
  (finTensorBundle 𝕜 X H).1

section FinTensorAPI

variable {𝕜 : Type u} [RCLike 𝕜] {d : ℕ} (X : Fin d → Type v) (H : Fin d → Type w)
  [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace 𝕜 (H i)]
  [∀ i, CompleteSpace (H i)] [∀ i, RKHS 𝕜 (H i) (X i) 𝕜]

instance instNormedAddCommGroupFinTensorProdSpace :
    NormedAddCommGroup (FinTensorProdSpace (𝕜 := 𝕜) X H) :=
  (finTensorBundle 𝕜 X H).2.1

instance instInnerProductSpaceFinTensorProdSpace :
    InnerProductSpace 𝕜 (FinTensorProdSpace (𝕜 := 𝕜) X H) :=
  (finTensorBundle 𝕜 X H).2.2.1

instance instCompleteSpaceFinTensorProdSpace :
    CompleteSpace (FinTensorProdSpace (𝕜 := 𝕜) X H) :=
  (finTensorBundle 𝕜 X H).2.2.2.1.down

instance instRKHSFinTensorProdSpace :
    RKHS 𝕜 (FinTensorProdSpace (𝕜 := 𝕜) X H) (∀ i, X i) 𝕜 :=
  (finTensorBundle 𝕜 X H).2.2.2.2

private def finTensorZeroEquiv {X : Fin 0 → Type v} {H : Fin 0 → Type w}
    [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace 𝕜 (H i)]
    [∀ i, CompleteSpace (H i)] [∀ i, RKHS 𝕜 (H i) (X i) 𝕜] :
    FinTensorProdSpace (𝕜 := 𝕜) X H ≃ₗᵢ[𝕜] ConstOneSpace 𝕜 (∀ i, X i) :=
  { toLinearEquiv :=
      { toFun := fun p ↦ (p : WithLp 2 (ConstOneSpace 𝕜 (∀ i, X i) × PiLp 2 H)).fst
        invFun := fun k ↦ WithLp.toLp 2 (k, 0)
        left_inv := fun p ↦ by
          let q : WithLp 2 (ConstOneSpace 𝕜 (∀ i, X i) × PiLp 2 H) := p
          have hq0 : q.snd = 0 := by ext i; exact i.elim0
          exact congrArg (WithLp.toLp 2) (Prod.ext rfl hq0.symm)
        right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    norm_map' := fun p ↦ by
      let q : WithLp 2 (ConstOneSpace 𝕜 (∀ i, X i) × PiLp 2 H) := p
      have hq0 : q.snd = 0 := by ext i; exact i.elim0
      change ‖q.fst‖ = ‖q‖
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2, hq0,
        norm_zero, zero_pow two_ne_zero, add_zero] }

private def finHeadTailEquiv {d : ℕ} (X : Fin (d + 1) → Type v) :
    (∀ i, X i) ≃ X 0 × (∀ i : Fin d, X i.succ) where
  toFun x := (x 0, fun i : Fin d ↦ x i.succ)
  invFun p := Fin.cons p.1 p.2
  left_inv x := funext fun i ↦
    Fin.cases (rfl : x 0 = x 0) (fun j ↦ (rfl : x j.succ = x j.succ)) i
  right_inv _ := Prod.ext rfl (funext fun _ ↦ rfl)

private def finTensorSuccEquiv {d : ℕ} (X : Fin (d + 1) → Type v)
    (H : Fin (d + 1) → Type w)
    [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace 𝕜 (H i)]
    [∀ i, CompleteSpace (H i)] [∀ i, RKHS 𝕜 (H i) (X i) 𝕜] :
    FinTensorProdSpace (𝕜 := 𝕜) X H ≃ₗᵢ[𝕜]
      TensorProdSpace (H 0) (FinTensorProdSpace (𝕜 := 𝕜)
        (fun i : Fin d ↦ X i.succ) (fun i : Fin d ↦ H i.succ)) :=
  pullbackSpaceEquivOfEquiv
    (H := TensorProdSpace (H 0) (FinTensorProdSpace (𝕜 := 𝕜)
      (fun i : Fin d ↦ X i.succ) (fun i : Fin d ↦ H i.succ)))
    (finHeadTailEquiv X)

private lemma finTensorSuccEquiv_symm_apply {d : ℕ} {X : Fin (d + 1) → Type v}
    {H : Fin (d + 1) → Type w}
    [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace 𝕜 (H i)]
    [∀ i, CompleteSpace (H i)] [∀ i, RKHS 𝕜 (H i) (X i) 𝕜]
    (Ψ : TensorProdSpace (H 0)
      (FinTensorProdSpace (𝕜 := 𝕜) (fun i : Fin d ↦ X i.succ) (fun i : Fin d ↦ H i.succ)))
    (x : ∀ i, X i) :
    (finTensorSuccEquiv (𝕜 := 𝕜) X H).symm Ψ x = Ψ (x 0, fun i : Fin d ↦ x i.succ) :=
  pullbackSpaceEquivOfEquiv_symm_apply
    (H := TensorProdSpace (H 0) (FinTensorProdSpace (𝕜 := 𝕜)
      (fun i : Fin d ↦ X i.succ) (fun i : Fin d ↦ H i.succ)))
    (finHeadTailEquiv X) Ψ x

variable {X H}

/-- **Iterated tensor-product reproducing kernel**:
`kernel (FinTensorProdSpace X H) x y 1 = ∏ i, kernel (H i) (x i) (y i) 1`. -/
@[simp]
theorem kernel_finTensorProdSpace :
    ∀ {d : ℕ} {X : Fin d → Type v} {H : Fin d → Type w}
      [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace 𝕜 (H i)]
      [∀ i, CompleteSpace (H i)] [∀ i, RKHS 𝕜 (H i) (X i) 𝕜]
      (x y : ∀ i, X i),
      kernel (FinTensorProdSpace (𝕜 := 𝕜) X H) x y 1 =
        ∏ i, kernel (H i) (x i) (y i) 1
  | 0, X, H, _, _, _, _, x, y => by
    rw [Fin.prod_univ_zero]
    have hker : kerFun (FinTensorProdSpace (𝕜 := 𝕜) X H) y 1 =
        (finTensorZeroEquiv (𝕜 := 𝕜)).symm
          (kerFun (ConstOneSpace 𝕜 (∀ i, X i)) y 1) := by
      refine ext_inner_right 𝕜 fun f ↦ ?_
      rw [kerFun_inner, ← (finTensorZeroEquiv (𝕜 := 𝕜)).inner_map_map,
        LinearIsometryEquiv.apply_symm_apply, kerFun_inner]
      rfl
    rw [← kerFun_apply, hker]
    change coeCLM 𝕜 (H := ConstOneSpace 𝕜 (∀ i, X i))
      (kerFun (ConstOneSpace 𝕜 (∀ i, X i)) y 1) x = 1
    rw [coeCLM_apply, kerFun_apply, kernel_constOneSpace]
  | d + 1, X, H, _, _, _, _, x, y => by
    rw [Fin.prod_univ_succ]
    have hker : kerFun (FinTensorProdSpace (𝕜 := 𝕜) X H) y 1 =
        (finTensorSuccEquiv (𝕜 := 𝕜) X H).symm
          (kerFun (TensorProdSpace (H 0) (FinTensorProdSpace (𝕜 := 𝕜)
            (fun i : Fin d ↦ X i.succ) (fun i : Fin d ↦ H i.succ)))
            (y 0, fun i : Fin d ↦ y i.succ) 1) := by
      refine ext_inner_right 𝕜 fun f ↦ ?_
      rw [kerFun_inner, ← (finTensorSuccEquiv (𝕜 := 𝕜) X H).inner_map_map,
        LinearIsometryEquiv.apply_symm_apply, kerFun_inner]
      have hf :
          ((finTensorSuccEquiv (𝕜 := 𝕜) X H) f) (y 0, fun i : Fin d ↦ y i.succ) = f y := by
        have h := finTensorSuccEquiv_symm_apply ((finTensorSuccEquiv (𝕜 := 𝕜) X H) f) y
        simpa using h.symm
      rw [hf]
    rw [← kerFun_apply, hker, finTensorSuccEquiv_symm_apply, kerFun_apply, kernel_tensorProdSpace,
      kernel_finTensorProdSpace (fun i : Fin d ↦ x i.succ) (fun i : Fin d ↦ y i.succ)]

/-- Pure tensor `⨂ᵢ fᵢ` inside `FinTensorProdSpace X H`. -/
def finPureTensor :
    ∀ {d : ℕ} {X : Fin d → Type v} {H : Fin d → Type w}
      [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace 𝕜 (H i)]
      [∀ i, CompleteSpace (H i)] [∀ i, RKHS 𝕜 (H i) (X i) 𝕜]
      (_f : ∀ i, H i), FinTensorProdSpace (𝕜 := 𝕜) X H
  | 0, X, _, _, _, _, _, _ =>
    (finTensorZeroEquiv (𝕜 := 𝕜)).symm
      (kerFun (ConstOneSpace 𝕜 (∀ i, X i)) (fun i ↦ i.elim0) 1)
  | d + 1, X, H, _, _, _, _, f =>
    (finTensorSuccEquiv (𝕜 := 𝕜) X H).symm
      (pureTensor (f 0) (finPureTensor fun i : Fin d ↦ f i.succ))

/-- Evaluating `finPureTensor f` at `x` returns `∏ i, f i (x i)`. -/
@[simp, grind =]
theorem finPureTensor_apply :
    ∀ {d : ℕ} {X : Fin d → Type v} {H : Fin d → Type w}
      [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace 𝕜 (H i)]
      [∀ i, CompleteSpace (H i)] [∀ i, RKHS 𝕜 (H i) (X i) 𝕜]
      (f : ∀ i, H i) (x : ∀ i, X i),
      finPureTensor (𝕜 := 𝕜) f x = ∏ i, f i (x i)
  | 0, X, _, _, _, _, _, _, x => by
    rw [Fin.prod_univ_zero]
    change coeCLM 𝕜 (H := ConstOneSpace 𝕜 (∀ i, X i))
      (kerFun (ConstOneSpace 𝕜 (∀ i, X i)) (fun i ↦ i.elim0) 1) x = 1
    rw [coeCLM_apply, kerFun_apply, kernel_constOneSpace]
  | d + 1, X, H, _, _, _, _, f, x => by
    rw [Fin.prod_univ_succ]
    change (finTensorSuccEquiv (𝕜 := 𝕜) X H).symm
      (pureTensor (f 0) (finPureTensor fun i : Fin d ↦ f i.succ)) x = _
    rw [finTensorSuccEquiv_symm_apply, pureTensor_apply,
      finPureTensor_apply (fun i : Fin d ↦ f i.succ) (fun i : Fin d ↦ x i.succ)]

/-- Multiplicative norm on iterated pure tensors: `‖finPureTensor f‖ = ∏ i, ‖f i‖`. -/
@[simp]
theorem norm_finPureTensor :
    ∀ {d : ℕ} {X : Fin d → Type v} {H : Fin d → Type w}
      [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace 𝕜 (H i)]
      [∀ i, CompleteSpace (H i)] [∀ i, RKHS 𝕜 (H i) (X i) 𝕜]
      (f : ∀ i, H i),
      ‖finPureTensor (𝕜 := 𝕜) f‖ = ∏ i, ‖f i‖
  | 0, X, H, _, _, _, _, f => by
    rw [Fin.prod_univ_zero, finPureTensor, (finTensorZeroEquiv (𝕜 := 𝕜)).symm.norm_map,
      ← Real.sqrt_sq (norm_nonneg _), ← inner_self_eq_norm_sq (𝕜 := 𝕜), kerFun_inner,
      kerFun_apply, kernel_constOneSpace]
    simp
  | d + 1, X, H, _, _, _, _, f => by
    rw [Fin.prod_univ_succ, finPureTensor, (finTensorSuccEquiv (𝕜 := 𝕜) X H).symm.norm_map,
      norm_pureTensor, norm_finPureTensor (fun i : Fin d ↦ f i.succ)]

/-- Iterated tensor product of bounded linear operators `J : ∀ i, H i →L[𝕜] H' i`. -/
def finTensorProdMapCLM :
    ∀ {d : ℕ} {X : Fin d → Type v} {H : Fin d → Type w} {H' : Fin d → Type w'}
      [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace 𝕜 (H i)]
      [∀ i, CompleteSpace (H i)] [∀ i, RKHS 𝕜 (H i) (X i) 𝕜]
      [∀ i, NormedAddCommGroup (H' i)] [∀ i, InnerProductSpace 𝕜 (H' i)]
      [∀ i, CompleteSpace (H' i)] [∀ i, RKHS 𝕜 (H' i) (X i) 𝕜],
      (∀ i, H i →L[𝕜] H' i) →
        FinTensorProdSpace (𝕜 := 𝕜) X H →L[𝕜] FinTensorProdSpace (𝕜 := 𝕜) X H'
  | 0, _, _, _, _, _, _, _, _, _, _, _, _ =>
    (finTensorZeroEquiv (𝕜 := 𝕜)).symm.toLinearIsometry.toContinuousLinearMap ∘L
      (finTensorZeroEquiv (𝕜 := 𝕜)).toLinearIsometry.toContinuousLinearMap
  | d + 1, X, H, H', _, _, _, _, _, _, _, _, J =>
    (finTensorSuccEquiv (𝕜 := 𝕜) X H').symm.toLinearIsometry.toContinuousLinearMap ∘L
      tensorProdMapCLM (J 0) (finTensorProdMapCLM fun i : Fin d ↦ J i.succ) ∘L
      (finTensorSuccEquiv (𝕜 := 𝕜) X H).toLinearIsometry.toContinuousLinearMap

/-- Iterated `finTensorProdMapCLM` preserves evaluation whenever each factor `J i` does. -/
theorem finTensorProdMapCLM_coe_eq :
    ∀ {d : ℕ} {X : Fin d → Type v} {H : Fin d → Type w} {H' : Fin d → Type w'}
      [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace 𝕜 (H i)]
      [∀ i, CompleteSpace (H i)] [∀ i, RKHS 𝕜 (H i) (X i) 𝕜]
      [∀ i, NormedAddCommGroup (H' i)] [∀ i, InnerProductSpace 𝕜 (H' i)]
      [∀ i, CompleteSpace (H' i)] [∀ i, RKHS 𝕜 (H' i) (X i) 𝕜]
      {J : ∀ i, H i →L[𝕜] H' i} (_hJ : ∀ i f x, J i f x = f x)
      (Ψ : FinTensorProdSpace (𝕜 := 𝕜) X H) (x : ∀ i, X i),
      finTensorProdMapCLM (𝕜 := 𝕜) J Ψ x = Ψ x
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, Ψ, _ => rfl
  | d + 1, X, H, H', _, _, _, _, _, _, _, _, J, hJ, Ψ, x => by
    dsimp only [finTensorProdMapCLM, ContinuousLinearMap.comp_apply,
      LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry]
    rw [finTensorSuccEquiv_symm_apply,
      tensorProdMapCLM_coe_eq (hJ 0) (finTensorProdMapCLM_coe_eq fun i : Fin d ↦ hJ i.succ),
      ← finTensorSuccEquiv_symm_apply ((finTensorSuccEquiv (𝕜 := 𝕜) X H) Ψ) x,
      LinearIsometryEquiv.symm_apply_apply]

private lemma finTensorProdMapCLM_mem_hilbertSchmidt_zero
    {X : Fin 0 → Type v} {H : Fin 0 → Type w} {H' : Fin 0 → Type w'}
    [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace 𝕜 (H i)]
    [∀ i, CompleteSpace (H i)] [∀ i, RKHS 𝕜 (H i) (X i) 𝕜]
    [∀ i, NormedAddCommGroup (H' i)] [∀ i, InnerProductSpace 𝕜 (H' i)]
    [∀ i, CompleteSpace (H' i)] [∀ i, RKHS 𝕜 (H' i) (X i) 𝕜]
    (J : ∀ i, H i →L[𝕜] H' i) :
    finTensorProdMapCLM (𝕜 := 𝕜) J ∈
        ((TauCeti.OperatorIdealFamily.hilbertSchmidt 𝕜).operatorGauge
          (FinTensorProdSpace (𝕜 := 𝕜) X H)
          (FinTensorProdSpace (𝕜 := 𝕜) X H')).finiteSubmodule ∧
      (finTensorProdMapCLM (𝕜 := 𝕜) J).hilbertSchmidtNorm =
        ∏ i, (J i).hilbertSchmidtNorm := by
  rw [Fin.prod_univ_zero]
  let c1 := constOneSpaceEquivScalar 𝕜 (∀ i, X i)
  let e := (finTensorZeroEquiv (𝕜 := 𝕜) (X := X) (H := H)).trans c1
  let e' := (finTensorZeroEquiv (𝕜 := 𝕜) (X := X) (H := H')).trans c1
  have hcomp : finTensorProdMapCLM (𝕜 := 𝕜) J =
      e'.symm.toLinearIsometry.toContinuousLinearMap ∘L
        ContinuousLinearMap.id 𝕜 𝕜 ∘L
        e.toLinearIsometry.toContinuousLinearMap := by
    refine ContinuousLinearMap.ext fun Ψ ↦ ?_
    dsimp only [finTensorProdMapCLM, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply, LinearIsometry.coe_toContinuousLinearMap,
      LinearIsometryEquiv.coe_toLinearIsometry, e, e']
    change (finTensorZeroEquiv (𝕜 := 𝕜)).symm (finTensorZeroEquiv Ψ) =
      (finTensorZeroEquiv (𝕜 := 𝕜)).symm (c1.symm (c1 (finTensorZeroEquiv Ψ)))
    rw [c1.symm_apply_apply]
  have ⟨hm, hn⟩ := hilbertSchmidt_conj_equiv e e' (ContinuousLinearMap.id 𝕜 𝕜)
    (ContinuousLinearMap.mem_hilbertSchmidt_of_finiteDimensional _)
  have hid_norm : (ContinuousLinearMap.id 𝕜 𝕜).hilbertSchmidtNorm = 1 := by
    let b1 : HilbertBasis Unit 𝕜 𝕜 := HilbertBasis.mk (v := fun _ : Unit ↦ (1 : 𝕜))
      (by rw [orthonormal_iff_ite]; intro _ _; simp)
      (fun z _ ↦ Submodule.le_topologicalClosure _
        (by
          have hz : z • (1 : 𝕜) = z := (smul_eq_mul z 1).trans (mul_one z)
          rw [← hz]
          exact Submodule.smul_mem _ z (Submodule.subset_span ⟨(), rfl⟩)))
    have hb1 : b1 () = 1 := congrFun (HilbertBasis.coe_mk _ _) ()
    rw [ContinuousLinearMap.hilbertSchmidtNorm_eq_sqrt _ b1,
      ContinuousLinearMap.hilbertSchmidtEnergy_def, tsum_fintype, Fintype.sum_unique,
      ContinuousLinearMap.id_apply, hb1, eNorm_one, one_pow, ENNReal.toReal_one, Real.sqrt_one]
  rw [hcomp]
  exact ⟨hm, hn.trans hid_norm⟩

/-- **Iterated Hilbert–Schmidt tensor closure**: if each `J i` is Hilbert–Schmidt, then
`finTensorProdMapCLM J` is Hilbert–Schmidt with
`‖finTensorProdMapCLM J‖_HS = ∏ i, ‖J i‖_HS`. -/
theorem finTensorProdMapCLM_mem_hilbertSchmidt :
    ∀ {d : ℕ} {X : Fin d → Type v} {H : Fin d → Type w} {H' : Fin d → Type w'}
      [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace 𝕜 (H i)]
      [∀ i, CompleteSpace (H i)] [∀ i, RKHS 𝕜 (H i) (X i) 𝕜]
      [∀ i, NormedAddCommGroup (H' i)] [∀ i, InnerProductSpace 𝕜 (H' i)]
      [∀ i, CompleteSpace (H' i)] [∀ i, RKHS 𝕜 (H' i) (X i) 𝕜]
      (J : ∀ i, H i →L[𝕜] H' i)
      (_hJ : ∀ i, J i ∈
        ((TauCeti.OperatorIdealFamily.hilbertSchmidt 𝕜).operatorGauge
          (H i) (H' i)).finiteSubmodule),
      finTensorProdMapCLM (𝕜 := 𝕜) J ∈
          ((TauCeti.OperatorIdealFamily.hilbertSchmidt 𝕜).operatorGauge
            (FinTensorProdSpace (𝕜 := 𝕜) X H)
            (FinTensorProdSpace (𝕜 := 𝕜) X H')).finiteSubmodule ∧
        (finTensorProdMapCLM (𝕜 := 𝕜) J).hilbertSchmidtNorm =
          ∏ i, (J i).hilbertSchmidtNorm
  | 0, _, _, _, _, _, _, _, _, _, _, _, J, _ =>
    finTensorProdMapCLM_mem_hilbertSchmidt_zero J
  | d + 1, X, H, H', _, _, _, _, _, _, _, _, J, hJ => by
    rw [Fin.prod_univ_succ]
    obtain ⟨htail_mem, htail_norm⟩ :=
      finTensorProdMapCLM_mem_hilbertSchmidt (fun i : Fin d ↦ J i.succ) fun i ↦ hJ i.succ
    obtain ⟨hmid_mem, hmid_norm⟩ := tensorProdMapCLM_mem_hilbertSchmidt (hJ 0) htail_mem
    have ⟨hm, hn⟩ := hilbertSchmidt_conj_equiv (finTensorSuccEquiv (𝕜 := 𝕜) X H)
      (finTensorSuccEquiv (𝕜 := 𝕜) X H')
      (tensorProdMapCLM (J 0) (finTensorProdMapCLM fun i : Fin d ↦ J i.succ)) hmid_mem
    have hdef : finTensorProdMapCLM (𝕜 := 𝕜) J =
        (finTensorSuccEquiv (𝕜 := 𝕜) X H').symm.toLinearIsometry.toContinuousLinearMap ∘L
          tensorProdMapCLM (J 0) (finTensorProdMapCLM fun i : Fin d ↦ J i.succ) ∘L
          (finTensorSuccEquiv (𝕜 := 𝕜) X H).toLinearIsometry.toContinuousLinearMap := rfl
    rw [hdef]
    exact ⟨hm, hn.trans (by rw [hmid_norm, htail_norm])⟩

end FinTensorAPI

end FinTensorProduct

/-! ### 3. Spectral Power RKHSs (`RKHS.PowerSpace`) -/

section SpectralPowerRKHS

/-- Guarded positive power `r ^ β` when `0 < r` and `0` otherwise, avoiding `0 ^ 0 = 1`. -/
@[expose]
def posPow (r β : ℝ) : ℝ := if 0 < r then r ^ β else 0

theorem posPow_nonneg (r β : ℝ) : 0 ≤ posPow r β := by
  unfold posPow
  split_ifs with h
  · exact Real.rpow_nonneg h.le β
  · exact le_rfl

@[simp]
theorem posPow_of_pos {r : ℝ} (hr : 0 < r) (β : ℝ) : posPow r β = r ^ β := by
  simp [posPow, hr]

@[simp]
theorem posPow_of_nonpos {r : ℝ} (hr : r ≤ 0) (β : ℝ) : posPow r β = 0 := by
  simp [posPow, not_lt.mpr hr]

theorem posPow_zero (β : ℝ) : posPow 0 β = 0 := posPow_of_nonpos le_rfl β

theorem posPow_add (r α β : ℝ) : posPow r (α + β) = posPow r α * posPow r β := by
  by_cases hr : 0 < r
  · simp [hr, Real.rpow_add hr]
  · simp [not_lt.mp hr]

private lemma posPow_le_rpow_of_le {r M β : ℝ} (hM : 0 < M) (hr : r ≤ M) (hβ : 0 ≤ β) :
    posPow r β ≤ M ^ β := by
  by_cases hpos : 0 < r
  · rw [posPow_of_pos hpos]; exact Real.rpow_le_rpow hpos.le hr hβ
  · rw [posPow_of_nonpos (not_lt.mp hpos)]
    exact Real.rpow_nonneg hM.le β

theorem posPow_le_mul_of_le {r M α β : ℝ} (hr : r ≤ M) (hβα : β ≤ α) :
    posPow r α ≤ M ^ (α - β) * posPow r β := by
  by_cases hpos : 0 < r
  · have hsub : α = (α - β) + β := by ring
    rw [posPow_of_pos hpos α, posPow_of_pos hpos β]
    conv_lhs => rw [hsub, Real.rpow_add hpos]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow hpos.le hr (sub_nonneg.mpr hβα)) (Real.rpow_nonneg hpos.le β)
  · simp [not_lt.mp hpos]

section PowerSpaceDef

variable {X ι : Type*} (μ : ι → ℝ) (e : ι → X → ℝ) (β : ℝ)
  (hsum : ∀ x : X, Summable (fun i ↦ posPow (μ i) β * e i x ^ 2))

/-- Feature vector in `ℓ²(ι)` at `x : X` with entries `√(posPow (μ i) β) * e i x`. -/
@[expose]
def powerFeatureVec (x : X) : lp (fun _ : ι ↦ ℝ) 2 :=
  ⟨fun i ↦ Real.sqrt (posPow (μ i) β) * e i x,
    (memℓp_gen_iff (by norm_num)).mpr <| by
      simpa [Real.norm_eq_abs, sq_abs, mul_pow, Real.sq_sqrt (posPow_nonneg _ _)] using hsum x⟩

@[simp]
theorem powerFeatureVec_apply (x : X) (i : ι) :
    powerFeatureVec μ e β hsum x i = Real.sqrt (posPow (μ i) β) * e i x := rfl

/-- Evaluation operator `c ↦ (x ↦ ∑' i, c i * √(posPow (μ i) β) * e i x)` on `ℓ²(ι)`.
-/
@[expose]
def powerCLM : lp (fun _ : ι ↦ ℝ) 2 →L[ℝ] (X → ℝ) :=
  ContinuousLinearMap.pi fun x ↦ innerSL ℝ (powerFeatureVec μ e β hsum x)

theorem powerCLM_apply (c : lp (fun _ : ι ↦ ℝ) 2) (x : X) :
    powerCLM μ e β hsum c x = ∑' i, c i * Real.sqrt (posPow (μ i) β) * e i x := by
  change ⟪powerFeatureVec μ e β hsum x, c⟫_ℝ = _
  rw [lp.inner_eq_tsum]
  refine tsum_congr fun i ↦ ?_
  rw [RCLike.inner_apply, conj_trivial, powerFeatureVec_apply]
  ring

/-- Nullspace `ker (powerCLM μ e β hsum)` inside `ℓ²(ι)`. -/
@[expose]
def powerKer : Submodule ℝ (lp (fun _ : ι ↦ ℝ) 2) := (powerCLM μ e β hsum).ker

theorem powerKer_def : powerKer μ e β hsum = (powerCLM μ e β hsum).ker := rfl

instance instIsClosedPowerKer :
    IsClosed (powerKer μ e β hsum : Set (lp (fun _ : ι ↦ ℝ) 2)) :=
  (powerCLM μ e β hsum).isClosed_ker

/-- Spectral `β`-power reproducing kernel Hilbert space
`H_k^β = ℓ²(ι) ⧸ powerKer μ e β hsum`. -/
abbrev PowerSpace := lp (fun _ : ι ↦ ℝ) 2 ⧸ powerKer μ e β hsum

/-- Reproducing kernel Hilbert space structure on `PowerSpace μ e β hsum`. -/
instance instRKHSPowerSpace : RKHS ℝ (PowerSpace μ e β hsum) X ℝ where
  coeCLM := (powerKer μ e β hsum).liftQL (powerCLM μ e β hsum) (by rw [powerKer_def])
  coeCLM_injective := fun f g hfg ↦ by
    refine (Function.Injective.eq_iff ?_).mp hfg
    change Function.Injective ⇑((powerKer μ e β hsum).liftQ
      (powerCLM μ e β hsum).toLinearMap _)
    rw [← LinearMap.ker_eq_bot]
    exact Submodule.ker_liftQ_eq_bot _ _ _ (by rw [powerKer_def])

variable {μ e β hsum}

@[simp]
theorem powerSpace_mk_apply (c : lp (fun _ : ι ↦ ℝ) 2) (x : X) :
    (Submodule.Quotient.mk c : PowerSpace μ e β hsum) x =
      ∑' i, c i * Real.sqrt (posPow (μ i) β) * e i x := by
  rw [← powerCLM_apply μ e β hsum c x]
  change ((powerKer μ e β hsum).liftQL (powerCLM μ e β hsum) (by rw [powerKer_def])
    (Submodule.Quotient.mk c)) x = _
  simp

/-- Reproducing kernel vector of `PowerSpace μ e β hsum` at `x`. -/
theorem kerFun_powerSpace_apply_eq_mk (x : X) :
    kerFun (PowerSpace μ e β hsum) x 1 =
      Submodule.Quotient.mk (powerFeatureVec μ e β hsum x) := by
  have hadj : (ContinuousLinearMap.proj x ∘L powerCLM μ e β hsum).adjoint 1 =
      powerFeatureVec μ e β hsum x := by
    refine ext_inner_left ℝ fun c ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply, RCLike.inner_apply, conj_trivial, one_mul]
    change ⟪powerFeatureVec μ e β hsum x, c⟫_ℝ = ⟪c, powerFeatureVec μ e β hsum x⟫_ℝ
    exact real_inner_comm _ _
  have hcoe : ∀ c : lp (fun _ : ι ↦ ℝ) 2,
      ⇑(Submodule.Quotient.mk c : PowerSpace μ e β hsum) =
        powerCLM μ e β hsum c := fun c ↦ by
    ext z; rw [powerSpace_mk_apply, powerCLM_apply]
  rw [quotient_kerFun_eq_mk (T := powerCLM μ e β hsum) (powerKer_def μ e β hsum) hcoe x 1, hadj]

/-- **Spectral power kernel identity**:
`kernel (PowerSpace μ e β hsum) x y 1 = ∑' i, posPow (μ i) β * e i x * e i y`. -/
@[simp]
theorem kernel_powerSpace (x y : X) :
    kernel (PowerSpace μ e β hsum) x y 1 = ∑' i, posPow (μ i) β * e i x * e i y := by
  rw [← kerFun_apply, kerFun_powerSpace_apply_eq_mk, powerSpace_mk_apply]
  refine tsum_congr fun i ↦ ?_
  rw [powerFeatureVec_apply]
  calc (Real.sqrt (posPow (μ i) β) * e i y) * Real.sqrt (posPow (μ i) β) * e i x
      = (Real.sqrt (posPow (μ i) β) * Real.sqrt (posPow (μ i) β)) * e i x * e i y := by ring
    _ = posPow (μ i) β * e i x * e i y := by
        rw [Real.mul_self_sqrt (posPow_nonneg _ _)]

/-- Membership iff in `PowerSpace μ e β hsum`. -/
theorem mem_powerSpace_iff {g : X → ℝ} :
    (∃ f : PowerSpace μ e β hsum, ⇑f = g) ↔
      ∃ c : lp (fun _ : ι ↦ ℝ) 2,
        ∀ x, g x = ∑' i, c i * Real.sqrt (posPow (μ i) β) * e i x := by
  constructor
  · rintro ⟨f, rfl⟩
    obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective _ f
    exact ⟨c, powerSpace_mk_apply c⟩
  · rintro ⟨c, hc⟩
    exact ⟨Submodule.Quotient.mk c, funext fun x ↦ by rw [powerSpace_mk_apply, hc x]⟩

/-- Quotient contraction bound: `‖[c]‖ ≤ ‖c‖` in `PowerSpace`. -/
theorem norm_mk_powerSpace_le (c : lp (fun _ : ι ↦ ℝ) 2) :
    ‖(Submodule.Quotient.mk c : PowerSpace μ e β hsum)‖ ≤ ‖c‖ :=
  Submodule.Quotient.norm_mk_le _ _

/-- **Variational norm formula for `PowerSpace`**: `‖f‖` equals the infimum of `‖c‖` over
`ℓ²(ι)` representations `f x = ∑' i, c i * √(posPow (μ i) β) * e i x`. -/
theorem norm_powerSpace_eq_sInf (f : PowerSpace μ e β hsum) :
    ‖f‖ = sInf {r : ℝ | ∃ c : lp (fun _ : ι ↦ ℝ) 2,
      (∀ x, f x = ∑' i, c i * Real.sqrt (posPow (μ i) β) * e i x) ∧ r = ‖c‖} := by
  have hcoe : ∀ c : lp (fun _ : ι ↦ ℝ) 2,
      ⇑(Submodule.Quotient.mk c : PowerSpace μ e β hsum) =
        powerCLM μ e β hsum c := fun c ↦ by
    ext z; rw [powerSpace_mk_apply, powerCLM_apply]
  simpa only [powerCLM_apply] using
    quotient_norm_eq_sInf (T := powerCLM μ e β hsum) (powerKer_def μ e β hsum) hcoe f

/-- When `powerKer = ⊥`, `PowerSpace μ e β hsum` is linearly isometrically equivalent to
`ℓ²(ι)`. -/
def powerSpaceEquivLp (hinj : powerKer μ e β hsum = ⊥) :
    PowerSpace μ e β hsum ≃ₗᵢ[ℝ] lp (fun _ : ι ↦ ℝ) 2 :=
  quotientEquivOfKerEqBot hinj

@[simp]
theorem powerSpaceEquivLp_mk (hinj : powerKer μ e β hsum = ⊥) (c : lp (fun _ : ι ↦ ℝ) 2) :
    powerSpaceEquivLp hinj (Submodule.Quotient.mk c) = c :=
  quotientEquivOfKerEqBot_mk hinj c

end PowerSpaceDef

section PowerSpaceInclusion

variable {X ι : Type*} {μ : ι → ℝ} {e : ι → X → ℝ} {α β M : ℝ}

private lemma sqrt_posPow_sub_mul (r α β : ℝ) :
    Real.sqrt (posPow r (α - β)) * Real.sqrt (posPow r β) = Real.sqrt (posPow r α) := by
  rw [← Real.sqrt_mul (posPow_nonneg _ _), ← posPow_add]
  congr 2
  ring

private lemma memℓp_mul (w : ι → ℝ) {C : ℝ} (hC : 0 ≤ C) (hw : ∀ i, ‖w i‖ ≤ C)
    (c : lp (fun _ : ι ↦ ℝ) 2) :
    Memℓp (fun i ↦ w i * c i) 2 := by
  rw [memℓp_gen_iff (by norm_num)]
  refine .of_nonneg_of_le (fun i ↦ by positivity) (fun i ↦ ?_)
    (((lp.memℓp c).summable (by norm_num)).mul_left (C ^ (2 : ℝ)))
  rw [Real.norm_eq_abs, abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
  refine mul_le_mul
    (Real.rpow_le_rpow (abs_nonneg _) (by simpa [Real.norm_eq_abs] using hw i) (by norm_num))
    (by rw [Real.norm_eq_abs]) (Real.rpow_nonneg (abs_nonneg _) 2) (by positivity)

private lemma norm_lp_mul_le (w : ι → ℝ) {C : ℝ} (hC : 0 ≤ C) (hw : ∀ i, ‖w i‖ ≤ C)
    (c : lp (fun _ : ι ↦ ℝ) 2) :
    ‖(⟨fun i ↦ w i * c i, memℓp_mul w hC hw c⟩ : lp (fun _ : ι ↦ ℝ) 2)‖ ≤
      C * ‖c‖ := by
  let sc : lp (fun _ : ι ↦ ℝ) 2 := ⟨fun i ↦ w i * c i, memℓp_mul w hC hw c⟩
  rw [← Real.sqrt_sq (norm_nonneg sc), ← Real.sqrt_sq (mul_nonneg hC (norm_nonneg c))]
  refine Real.sqrt_le_sqrt ?_
  rw [mul_pow, ← real_inner_self_eq_norm_sq c, ← real_inner_self_eq_norm_sq sc,
    lp.inner_eq_tsum sc sc, lp.inner_eq_tsum c c, ← tsum_mul_left]
  refine Summable.tsum_le_tsum (fun i ↦ ?_) (lp.summable_inner sc sc)
    ((lp.summable_inner c c).mul_left (C ^ 2))
  simp only [RCLike.inner_apply, conj_trivial]
  change (w i * c i) * (w i * c i) ≤ C ^ 2 * (c i * c i)
  have hwi : |w i| ≤ C := by simpa [Real.norm_eq_abs] using hw i
  obtain ⟨hw1, hw2⟩ := abs_le.mp hwi
  calc (w i * c i) * (w i * c i) = w i ^ 2 * (c i * c i) := by ring
    _ ≤ C ^ 2 * (c i * c i) :=
      mul_le_mul_of_nonneg_right (sq_le_sq' hw1 hw2) (mul_self_nonneg (c i))

private def lpScaleCLM (w : ι → ℝ) {C : ℝ} (hC : 0 ≤ C) (hw : ∀ i, ‖w i‖ ≤ C) :
    lp (fun _ : ι ↦ ℝ) 2 →L[ℝ] lp (fun _ : ι ↦ ℝ) 2 :=
  LinearMap.mkContinuous
    { toFun := fun c ↦ ⟨fun i ↦ w i * c i, memℓp_mul w hC hw c⟩
      map_add' := fun c d ↦ by ext i; exact mul_add (w i) (c i) (d i)
      map_smul' := fun r c ↦ by ext i; exact mul_left_comm (w i) r (c i) }
    C (norm_lp_mul_le w hC hw)

private lemma lpScaleCLM_apply (w : ι → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hw : ∀ i, ‖w i‖ ≤ C) (c : lp (fun _ : ι ↦ ℝ) 2) (i : ι) :
    lpScaleCLM w hC hw c i = w i * c i := rfl

private lemma norm_lpScaleCLM_apply_le (w : ι → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hw : ∀ i, ‖w i‖ ≤ C) (c : lp (fun _ : ι ↦ ℝ) 2) :
    ‖lpScaleCLM w hC hw c‖ ≤ C * ‖c‖ :=
  ((lpScaleCLM w hC hw).le_opNorm c).trans
    (mul_le_mul_of_nonneg_right (LinearMap.mkContinuous_norm_le _ hC _) (norm_nonneg c))

/-- Monotonicity of feature-series summability for `β ≤ α` when `μ i ≤ M`. -/
theorem summable_posPow_of_le (hμ : ∀ i, μ i ≤ M) (hβα : β ≤ α)
    (hsumβ : ∀ x : X, Summable (fun i ↦ posPow (μ i) β * e i x ^ 2)) (x : X) :
    Summable (fun i ↦ posPow (μ i) α * e i x ^ 2) := by
  refine .of_nonneg_of_le (fun i ↦ mul_nonneg (posPow_nonneg _ _) (sq_nonneg _)) (fun i ↦ ?_)
    ((hsumβ x).mul_left (M ^ (α - β)))
  have hle := posPow_le_mul_of_le (hμ i) hβα
  calc posPow (μ i) α * e i x ^ 2 ≤ (M ^ (α - β) * posPow (μ i) β) * e i x ^ 2 := by gcongr
    _ = M ^ (α - β) * (posPow (μ i) β * e i x ^ 2) := by ring

/-- Bounded inclusion `PowerSpace μ e α →L[ℝ] PowerSpace μ e β` for `β ≤ α` and
`μ i ≤ M`, preserving evaluation with operator norm at most `√(M ^ (α - β))`. -/
def powerSpaceInclOfLe (hM : 0 < M) (hμ : ∀ i, μ i ≤ M) (hβα : β ≤ α)
    (hsumβ : ∀ x : X, Summable (fun i ↦ posPow (μ i) β * e i x ^ 2))
    (hsumα : ∀ x : X, Summable (fun i ↦ posPow (μ i) α * e i x ^ 2) :=
      summable_posPow_of_le hμ hβα hsumβ) :
    PowerSpace μ e α hsumα →L[ℝ] PowerSpace μ e β hsumβ :=
  let w : ι → ℝ := fun i ↦ Real.sqrt (posPow (μ i) (α - β))
  have hw (i : ι) : ‖w i‖ ≤ Real.sqrt (M ^ (α - β)) := by
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_sqrt (posPow_le_rpow_of_le hM (hμ i) (sub_nonneg.mpr hβα))
  let scaleCLM := lpScaleCLM w (Real.sqrt_nonneg _) hw
  (powerKer μ e α hsumα).liftQL ((powerKer μ e β hsumβ).mkQL.comp scaleCLM) fun c hc ↦ by
    change (powerKer μ e β hsumβ).mkQ (scaleCLM c) = 0
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, powerKer_def, LinearMap.mem_ker,
      funext_iff]
    intro x
    change powerCLM μ e β hsumβ (scaleCLM c) x = 0
    rw [powerCLM_apply]
    have hc0 : powerCLM μ e α hsumα c x = 0 := congrFun (LinearMap.mem_ker.mp hc) x
    rw [powerCLM_apply] at hc0
    convert hc0 using 1
    refine tsum_congr fun i ↦ ?_
    rw [lpScaleCLM_apply, ← sqrt_posPow_sub_mul (μ i) α β]
    dsimp [w]
    ring

/-- The inclusion `powerSpaceInclOfLe` preserves pointwise function values. -/
theorem powerSpaceInclOfLe_apply (hM : 0 < M) (hμ : ∀ i, μ i ≤ M) (hβα : β ≤ α)
    (hsumβ : ∀ x : X, Summable (fun i ↦ posPow (μ i) β * e i x ^ 2))
    (hsumα : ∀ x : X, Summable (fun i ↦ posPow (μ i) α * e i x ^ 2) :=
      summable_posPow_of_le hμ hβα hsumβ)
    (f : PowerSpace μ e α hsumα) (x : X) :
    powerSpaceInclOfLe hM hμ hβα hsumβ hsumα f x = f x := by
  obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective _ f
  unfold powerSpaceInclOfLe
  dsimp only
  rw [Submodule.liftQL_apply, Submodule.liftQ_apply, ContinuousLinearMap.coe_coe,
    ContinuousLinearMap.comp_apply, Submodule.mkQL_apply, Submodule.mkQ_apply,
    powerSpace_mk_apply, powerSpace_mk_apply]
  refine tsum_congr fun i ↦ ?_
  rw [lpScaleCLM_apply, ← sqrt_posPow_sub_mul (μ i) α β]
  ring

/-- Operator norm bound `‖powerSpaceInclOfLe‖ ≤ √(M ^ (α - β))`. -/
theorem norm_powerSpaceInclOfLe_le (hM : 0 < M) (hμ : ∀ i, μ i ≤ M) (hβα : β ≤ α)
    (hsumβ : ∀ x : X, Summable (fun i ↦ posPow (μ i) β * e i x ^ 2))
    (hsumα : ∀ x : X, Summable (fun i ↦ posPow (μ i) α * e i x ^ 2) :=
      summable_posPow_of_le hμ hβα hsumβ) :
    ‖powerSpaceInclOfLe hM hμ hβα hsumβ hsumα‖ ≤ Real.sqrt (M ^ (α - β)) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun f ↦ ?_
  let Kα := powerKer μ e α hsumα
  let p : Kαᗮ := Kα.quotientEquivOrthogonal f
  have hf_mk : f = Submodule.Quotient.mk (p : lp (fun _ : ι ↦ ℝ) 2) := by
    rw [← Kα.quotientEquivOrthogonal_symm_eq_mk p p.property]
    exact (Kα.quotientEquivOrthogonal.symm_apply_apply f).symm
  have hp_norm : ‖(p : lp (fun _ : ι ↦ ℝ) 2)‖ = ‖f‖ :=
    Kα.quotientEquivOrthogonal.norm_map f
  let w : ι → ℝ := fun i ↦ Real.sqrt (posPow (μ i) (α - β))
  have hw (i : ι) : ‖w i‖ ≤ Real.sqrt (M ^ (α - β)) := by
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_sqrt (posPow_le_rpow_of_le hM (hμ i) (sub_nonneg.mpr hβα))
  let q := lpScaleCLM w (Real.sqrt_nonneg _) hw (p : lp (fun _ : ι ↦ ℝ) 2)
  have hincl_mk : powerSpaceInclOfLe hM hμ hβα hsumβ hsumα f = Submodule.Quotient.mk q := by
    refine RKHS.ext fun x ↦ ?_
    rw [powerSpaceInclOfLe_apply, hf_mk, powerSpace_mk_apply, powerSpace_mk_apply]
    refine tsum_congr fun i ↦ ?_
    rw [lpScaleCLM_apply, ← sqrt_posPow_sub_mul (μ i) α β]
    dsimp [w]
    ring
  calc ‖powerSpaceInclOfLe hM hμ hβα hsumβ hsumα f‖
      = ‖(Submodule.Quotient.mk q : PowerSpace μ e β hsumβ)‖ := by rw [hincl_mk]
    _ ≤ ‖q‖ := norm_mk_powerSpace_le q
    _ ≤ Real.sqrt (M ^ (α - β)) * ‖(p : lp (fun _ : ι ↦ ℝ) 2)‖ :=
        norm_lpScaleCLM_apply_le w (Real.sqrt_nonneg _) hw _
    _ = Real.sqrt (M ^ (α - β)) * ‖f‖ := by rw [hp_norm]

end PowerSpaceInclusion

end SpectralPowerRKHS

/-! ### 4. Nontrivial Positive and Negative Witnesses on `Fin 2` and `ℕ` -/

section Witnesses

private lemma finiteDimensional_kolmogorov {α : Type*} [Finite α]
    {K : Matrix α α ℝ} (hK : K.PosSemidef) :
    FiniteDimensional ℝ (Matrix.PosSemidef.KolmogorovSpace hK) := by
  let S := Submodule.span ℝ (Set.range (Matrix.PosSemidef.kolmogorovFeature hK))
  have : FiniteDimensional ℝ S := FiniteDimensional.span_of_finite ℝ (Set.finite_range _)
  have htop : S = ⊤ := by
    rw [← S.isClosed_of_finiteDimensional.submodule_topologicalClosure_eq]
    exact Matrix.PosSemidef.kolmogorovFeature_dense hK
  exact (Submodule.topEquiv.symm.trans (LinearEquiv.ofEq ⊤ S htop.symm)).symm.finiteDimensional

/-- Positive and negative `TensorProdSpace` and Hilbert–Schmidt witnesses:
for `TensorProdSpace FinTwoConstSpace FinTwoIdSpace`, `tensorProdMapCLM id id` has HS
norm `‖id‖_HS * ‖id‖_HS`, whereas `id` on `lp (fun _ : ℕ ↦ ℝ) 2` is not
Hilbert–Schmidt. -/
theorem tensorProdSpace_finTwo_witnesses :
    (tensorProdMapCLM (ContinuousLinearMap.id ℝ FinTwoConstSpace)
        (ContinuousLinearMap.id ℝ FinTwoIdSpace)).hilbertSchmidtNorm =
      (ContinuousLinearMap.id ℝ FinTwoConstSpace).hilbertSchmidtNorm *
        (ContinuousLinearMap.id ℝ FinTwoIdSpace).hilbertSchmidtNorm ∧
    ¬ (ContinuousLinearMap.id ℝ (lp (fun _ : ℕ ↦ ℝ) 2) ∈
      ((TauCeti.OperatorIdealFamily.hilbertSchmidt ℝ).operatorGauge
        (lp (fun _ : ℕ ↦ ℝ) 2) (lp (fun _ : ℕ ↦ ℝ) 2)).finiteSubmodule) := by
  have : FiniteDimensional ℝ FinTwoConstSpace :=
    finiteDimensional_kolmogorov
      (TauCeti.posSemidef_of_inner_eq (Φ₀ := fun _ : Fin 2 ↦ (1 : ℝ)) fun _ _ ↦ by
        rw [RCLike.inner_apply, map_one, one_mul])
  have : FiniteDimensional ℝ FinTwoIdSpace :=
    finiteDimensional_kolmogorov posSemidef_finTwo_id
  have h1 : ContinuousLinearMap.id ℝ FinTwoConstSpace ∈
      ((TauCeti.OperatorIdealFamily.hilbertSchmidt ℝ).operatorGauge
        FinTwoConstSpace FinTwoConstSpace).finiteSubmodule :=
    ContinuousLinearMap.mem_hilbertSchmidt_of_finiteDimensional _
  have h2 : ContinuousLinearMap.id ℝ FinTwoIdSpace ∈
      ((TauCeti.OperatorIdealFamily.hilbertSchmidt ℝ).operatorGauge
        FinTwoIdSpace FinTwoIdSpace).finiteSubmodule :=
    ContinuousLinearMap.mem_hilbertSchmidt_of_finiteDimensional _
  refine ⟨(tensorProdMapCLM_mem_hilbertSchmidt h1 h2).2, fun hmem ↦ ?_⟩
  obtain ⟨ι, b, -⟩ := exists_hilbertBasis ℝ (lp (fun _ : ℕ ↦ ℝ) 2)
  have hfin :
      (ContinuousLinearMap.id ℝ (lp (fun _ : ℕ ↦ ℝ) 2)).hilbertSchmidtEnergy b ≠ ∞ :=
    (TauCeti.OperatorIdealFamily.mem_finiteSubmodule_hilbertSchmidt_iff _ b).mp hmem
  have hinf : Infinite ι := by
    rw [← not_finite_iff_infinite]
    intro hfin_ι
    have : Finite ι := hfin_ι
    let lpEquivFun : lp (fun _ : ι ↦ ℝ) 2 ≃ₗ[ℝ] (ι → ℝ) :=
      { toFun := fun f i ↦ f i
        invFun := fun f ↦ ⟨f, (memℓp_gen_iff (by norm_num)).mpr Summable.of_finite⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    have hfd : FiniteDimensional ℝ (lp (fun _ : ℕ ↦ ℝ) 2) :=
      (b.repr.toLinearEquiv.trans lpEquivFun).symm.finiteDimensional
    let n := Module.finrank ℝ (lp (fun _ : ℕ ↦ ℝ) 2) + 1
    have horth : Orthonormal ℝ (fun k : Fin n ↦ (lp.single 2 (k : ℕ) (1 : ℝ) :
        lp (fun _ : ℕ ↦ ℝ) 2)) := by
      rw [orthonormal_iff_ite]
      intro i j
      rw [lp.inner_single_left]
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij, Pi.single_eq_of_ne (Fin.val_ne_of_ne hij)]
    have hcard := horth.linearIndependent.fintype_card_le_finrank
    simp [n] at hcard
  have htop :
      (ContinuousLinearMap.id ℝ (lp (fun _ : ℕ ↦ ℝ) 2)).hilbertSchmidtEnergy b = ∞ := by
    rw [ContinuousLinearMap.hilbertSchmidtEnergy_def]
    have hones : ∀ i : ι,
        ‖(ContinuousLinearMap.id ℝ (lp (fun _ : ℕ ↦ ℝ) 2)) (b i)‖ₑ ^ 2 = 1 :=
      fun i ↦ by
        rw [ContinuousLinearMap.id_apply, ← ofReal_norm (b i), b.orthonormal.norm_eq_one i]
        simp
    simp_rw [hones]
    by_contra hne
    have hsum : Summable (fun _ : ι ↦ (1 : ℝ≥0)) :=
      ENNReal.tsum_coe_ne_top_iff_summable.mp hne
    have : Finite ι := Finite.of_summable_const zero_lt_one (NNReal.summable_coe.mpr hsum)
    exact hinf.not_finite this
  exact hfin htop

/-- Positive and negative `PowerSpace` witnesses on `Fin 2` and `ℕ`:
for `μ = ![1, 0]` and `β = 0`, `kernel (PowerSpace μ e 0) 1 1 1 = 0`
(confirming `posPow 0 0 = 0`), `![0, 1]` does not lie in `PowerSpace`, and
`posPow 1 1 * 1 ^ 2` fails summability on `ℕ`. -/
theorem powerSpace_finTwo_witnesses :
    let μ : Fin 2 → ℝ := ![1, 0]
    let e : Fin 2 → Fin 2 → ℝ := fun i x ↦ if i = x then 1 else 0
    have hsum : ∀ x : Fin 2, Summable (fun i ↦ posPow (μ i) 0 * e i x ^ 2) := fun _ ↦
      Summable.of_finite
    kernel (PowerSpace μ e 0 hsum) 1 1 1 = 0 ∧
      ¬ (∃ f : PowerSpace μ e 0 hsum, ⇑f = (![0, 1] : Fin 2 → ℝ)) ∧
      ¬ (∀ _ : Fin 2, Summable (fun _ : ℕ ↦ posPow (1 : ℝ) 1 * (1 : ℝ) ^ 2)) := by
  intro μ e hsum
  refine ⟨?_, ?_, ?_⟩
  · rw [kernel_powerSpace]
    simp [μ, e]
  · rintro ⟨f, hf⟩
    obtain ⟨c, hc⟩ := (mem_powerSpace_iff).mp ⟨f, hf⟩
    have h1 := hc 1
    simp [μ, e] at h1
  · intro hs
    have h0 := hs 0
    simp only [posPow_of_pos zero_lt_one, Real.one_rpow, one_pow, mul_one] at h0
    exact (inferInstance : Infinite ℕ).not_finite (Finite.of_summable_const zero_lt_one h0)

end Witnesses

end RKHS
