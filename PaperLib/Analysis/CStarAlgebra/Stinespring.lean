module

public import PaperLib.Analysis.OperatorSpace.CompletelyPositive
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import Mathlib.Analysis.Normed.Operator.Extend

import TauCeti.Analysis.CStarAlgebra.CStarMatrix
import TauCeti.Analysis.CStarAlgebra.Matrix.Order

/-!
# Stinespring's Dilation Theorem, Unitary Uniqueness, and Multiplicative Domains

Operator-compression theory of completely positive maps `A →CP (H →L[ℂ] H)` into bounded operators
on a complex Hilbert space `H`: `CStarAlgebra.StinespringDilation` and `IsMinimal`, complete
positivity of general operator compressions `CStarAlgebra.compressionCP`, the canonical minimal
dilation `CompletelyPositiveMap.stinespringDilation` on `Φ.StinespringSpace` (`Type (max u v)`) with
`V_Φ† ∘ V_Φ = Φ 1`, `‖V_Φ‖ ^ 2 = ‖Φ 1‖ = ‖Φ‖`, and `Isometry Φ.stinespringOp ↔ Φ 1 = 1`, unique
intertwining unitaries (`minimalEquiv`, `existsUnique_minimal_intertwiner`), multiplicative domains
(`Φ.multiplicativeDomain`, `Φ.starMultiplicativeDomain`), Choi's bimodule identity,
$\star$-homomorphism rigidity (`rigidity_tfae`), and `[Nontrivial]` `Fin 2` witnesses.

## Main declarations

- `CStarAlgebra.IsStinespringDilation`, `CStarAlgebra.StinespringDilation`, `IsMinimal`,
  `CStarAlgebra.compressionCP`, `CompletelyPositiveMap.StinespringSpace`, `stinespringDilation`,
  `isMinimal_stinespringDilation`, `norm_stinespringOp_sq_eq_opNorm`, `isometry_stinespringOp_iff`,
  `CStarAlgebra.StinespringDilation.minimalEquiv`, `existsUnique_minimal_intertwiner`,
  `multiplicativeDomain`, `starMultiplicativeDomain`, `stinespring_rigidity_tfae`.

## References

* Priyabrata Bag, Azad Rohilla, Harsh Trivedi, *Quantum $U$-channels on $S$-spaces*,
  arXiv:2404.18160 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section
noncomputable section
open scoped CStarAlgebra ComplexOrder InnerProductSpace TensorProduct
section TensorHelper
variable {A H : Type*} [Ring A] [Algebra ℂ A] [AddCommGroup H] [Module ℂ H]
private lemma exists_fin_tmul (z : A ⊗[ℂ] H) :
    ∃ (n : ℕ) (a : Fin n → A) (ξ : Fin n → H), z = ∑ i : Fin n, a i ⊗ₜ[ℂ] ξ i := by
  obtain ⟨S, rfl⟩ := TensorProduct.exists_finset z
  exact ⟨S.card, fun i ↦ (S.equivFin.symm i).val.1, fun i ↦ (S.equivFin.symm i).val.2,
    (Finset.sum_coe_sort S _).symm.trans (Equiv.sum_comp S.equivFin.symm _).symm⟩
end TensorHelper

namespace CStarAlgebra
section CompressionLinear
variable {A H K : Type*} [NonUnitalCStarAlgebra A] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
/-- Operator compression `a ↦ V† ∘ π(a) ∘ V` as a $\mathbb{C}$-linear map. -/
def compressionLinearMap (π : A →⋆ₙₐ[ℂ] (K →L[ℂ] K)) (V : H →L[ℂ] K) : A →ₗ[ℂ] (H →L[ℂ] H) where
  toFun a := V.adjoint.comp ((π a).comp V)
  map_add' _ _ := by simp [ContinuousLinearMap.comp_add, ContinuousLinearMap.add_comp]
  map_smul' _ _ := by simp [ContinuousLinearMap.smul_comp]

/-- Evaluation formula for `CStarAlgebra.compressionLinearMap`. -/
@[simp, grind =] theorem compressionLinearMap_apply (π : A →⋆ₙₐ[ℂ] (K →L[ℂ] K)) (V : H →L[ℂ] K)
    (a : A) : compressionLinearMap π V a = V.adjoint.comp ((π a).comp V) := rfl
end CompressionLinear
section CompressionCP
variable {A H K : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
/-- Every operator compression `a ↦ V† ∘ π(a) ∘ V` of `π : A →⋆ₙₐ[ℂ] (K →L[ℂ] K)` along
`V : H →L[ℂ] K` is completely positive. -/
def compressionCP (π : A →⋆ₙₐ[ℂ] (K →L[ℂ] K)) (V : H →L[ℂ] K) : A →CP (H →L[ℂ] H) where
  toLinearMap := compressionLinearMap π V
  map_cstarMatrix_nonneg' k M hM := by
    obtain ⟨N, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hM
    rw [CStarMatrix.nonneg_iff_forall_sum_nonneg]; intro x
    have hterm (i j : Fin k) :
        star (x i) * ((star N * N).map (compressionLinearMap π V)) i j * x j =
          ∑ r : Fin k, ((π (N r i)).comp (V.comp (x i))).adjoint.comp
            ((π (N r j)).comp (V.comp (x j))) := by
      ext ξ; simp [CStarMatrix.map_apply, CStarMatrix.mul_apply, CStarMatrix.star_apply,
        compressionLinearMap, map_star, ContinuousLinearMap.star_eq_adjoint, sum_apply,
        mul_apply_eq_comp]
    have hsum : (∑ i : Fin k, ∑ j : Fin k,
          star (x i) * ((star N * N).map (compressionLinearMap π V)) i j * x j) =
        ∑ r : Fin k, ((∑ j : Fin k, (π (N r j)).comp (V.comp (x j))).adjoint.comp
          (∑ j : Fin k, (π (N r j)).comp (V.comp (x j)))) := by
      simp_rw [hterm]
      refine ((Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans Finset.sum_comm).trans
        (Finset.sum_congr rfl fun _ _ ↦ ?_)
      ext ξ; simp only [map_sum, sum_apply, ContinuousLinearMap.comp_apply]; exact Finset.sum_comm
    exact hsum.symm ▸ Finset.sum_nonneg fun _ _ ↦ ContinuousLinearMap.nonneg_iff_isPositive.mpr
      (ContinuousLinearMap.isPositive_adjoint_comp_self _)

/-- Underlying linear map of `CStarAlgebra.compressionCP`. -/
theorem compressionCP_def (π : A →⋆ₙₐ[ℂ] (K →L[ℂ] K)) (V : H →L[ℂ] K) :
    (compressionCP π V).toLinearMap = compressionLinearMap π V := rfl

/-- Evaluation formula for `CStarAlgebra.compressionCP`. -/
@[simp, grind =] theorem compressionCP_apply (π : A →⋆ₙₐ[ℂ] (K →L[ℂ] K)) (V : H →L[ℂ] K) (a : A) :
    compressionCP π V a = V.adjoint.comp ((π a).comp V) := rfl

/-- Pointwise vector evaluation formula for `CStarAlgebra.compressionCP`. -/
theorem compressionCP_apply_apply (π : A →⋆ₙₐ[ℂ] (K →L[ℂ] K)) (V : H →L[ℂ] K) (a : A)
    (ξ : H) : compressionCP π V a ξ = V.adjoint (π a (V ξ)) := rfl
end CompressionCP
section DilationDefs
universe w w₁ w₂ u v
variable {A : Type u} {H : Type v} [CStarAlgebra A]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
/-- Unbundled Stinespring dilation predicate `∀ a, V† ∘ π(a) ∘ V = Φ(a)`. -/
def IsStinespringDilation {K : Type w} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (Φ : A →ₗ[ℂ] (H →L[ℂ] H)) (π : A →⋆ₐ[ℂ] (K →L[ℂ] K))
    (V : H →L[ℂ] K) : Prop := ∀ a : A, V.adjoint.comp ((π a).comp V) = Φ a

/-- Pointwise equivalence for `CStarAlgebra.IsStinespringDilation`. -/
@[simp, grind =] theorem isStinespringDilation_iff {K : Type w} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] {Φ : A →ₗ[ℂ] (H →L[ℂ] H)}
    {π : A →⋆ₐ[ℂ] (K →L[ℂ] K)} {V : H →L[ℂ] K} :
    IsStinespringDilation Φ π V ↔ ∀ a : A, V.adjoint.comp ((π a).comp V) = Φ a := Iff.rfl

universe w' u' v' in
/-- A bundled **Stinespring dilation** `(K, π, V)` of `Φ : A →ₗ[ℂ] (H →L[ℂ] H)`. -/
structure StinespringDilation {A' : Type u'} {H' : Type v'}
    [CStarAlgebra A'] [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H']
    (Φ : A' →ₗ[ℂ] (H' →L[ℂ] H')) : Type (max (w' + 1) u' v') where
  /-- Underlying complex Hilbert space $\mathcal{K}$ of the dilation. -/
  Space : Type w'
  /-- Normed additive commutative group on `Space`. -/
  [instNormedAddCommGroup : NormedAddCommGroup Space]
  /-- Complex inner product on `Space`. -/
  [instInnerProductSpace : InnerProductSpace ℂ Space]
  /-- Completeness of `Space`. -/
  [instCompleteSpace : CompleteSpace Space]
  /-- Unital $\star$-representation. -/
  rep : A' →⋆ₐ[ℂ] (Space →L[ℂ] Space)
  /-- Bounded compression operator. -/
  op : H' →L[ℂ] Space
  /-- Compression identity $V^\dagger \circ \pi(a) \circ V = \Phi(a)$. -/
  compress_eq : ∀ a : A', op.adjoint.comp ((rep a).comp op) = Φ a
attribute [instance] StinespringDilation.instNormedAddCommGroup
  StinespringDilation.instInnerProductSpace StinespringDilation.instCompleteSpace

namespace StinespringDilation
variable {Φ : A →ₗ[ℂ] (H →L[ℂ] H)}
/-- Every bundled `StinespringDilation` satisfies `IsStinespringDilation`. -/
theorem isStinespringDilation (D : StinespringDilation.{w} Φ) :
    IsStinespringDilation Φ D.rep D.op := D.compress_eq

/-- Operator compression identity `D.op† ∘ D.rep a ∘ D.op = Φ a`. -/
@[simp, grind =] theorem op_adjoint_comp_rep_comp_op (D : StinespringDilation.{w} Φ) (a : A) :
    D.op.adjoint.comp ((D.rep a).comp D.op) = Φ a := D.compress_eq a

/-- Pointwise vector compression identity `D.op† (D.rep a (D.op ξ)) = Φ a ξ`. -/
@[simp] theorem op_adjoint_apply_rep_op (D : StinespringDilation.{w} Φ) (a : A) (ξ : H) :
    D.op.adjoint (D.rep a (D.op ξ)) = Φ a ξ := DFunLike.congr_fun (D.compress_eq a) ξ

/-- Evaluating the compression identity at `1 : A` gives `V† ∘ V = Φ(1)`. -/
@[simp] theorem op_adjoint_comp_self (D : StinespringDilation.{w} Φ) :
    D.op.adjoint.comp D.op = Φ 1 := by
  simpa [ContinuousLinearMap.one_def] using D.compress_eq 1

/-- Squared norm `‖D.op‖ ^ 2 = ‖Φ 1‖`. -/
theorem norm_op_sq (D : StinespringDilation.{w} Φ) :
    ‖D.op‖ ^ 2 = ‖Φ 1‖ := by
  rw [sq, ← ContinuousLinearMap.norm_adjoint_comp_self, D.op_adjoint_comp_self]

/-- `D.op` is isometric iff `Φ 1 = 1`. -/
theorem isometry_op_iff (D : StinespringDilation.{w} Φ) :
    Isometry D.op ↔ Φ 1 = 1 := by
  rw [ContinuousLinearMap.isometry_iff_adjoint_comp_self, D.op_adjoint_comp_self]

/-- Adjoint preservation `Φ (star a) = star (Φ a)`. -/
theorem map_star_eq (D : StinespringDilation.{w} Φ) (a : A) : Φ (star a) = star (Φ a) := by
  rw [← D.compress_eq (star a), ← D.compress_eq a, map_star]
  simp only [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_adjoint, ContinuousLinearMap.comp_assoc]
section Order
variable [PartialOrder A] [StarOrderedRing A]
/-- Any bundled Stinespring dilation upgrades `Φ` to a `CompletelyPositiveMap`. -/
def toCompletelyPositiveMap (D : StinespringDilation.{w} Φ) : A →CP (H →L[ℂ] H) where
  toLinearMap := Φ
  map_cstarMatrix_nonneg' k M hM := by
    have heq : M.map Φ = M.map (compressionCP D.rep.toNonUnitalStarAlgHom D.op) := by
      ext i j ξ; exact DFunLike.congr_fun (D.compress_eq (M i j)).symm ξ
    exact heq ▸ (compressionCP D.rep.toNonUnitalStarAlgHom D.op).map_cstarMatrix_nonneg' k M hM

/-- Underlying linear map of `StinespringDilation.toCompletelyPositiveMap`. -/
theorem toCompletelyPositiveMap_def (D : StinespringDilation.{w} Φ) :
    D.toCompletelyPositiveMap.toLinearMap = Φ := rfl

/-- Evaluation formula for `StinespringDilation.toCompletelyPositiveMap`. -/
@[simp, grind =] theorem toCompletelyPositiveMap_apply (D : StinespringDilation.{w} Φ) (a : A) :
    D.toCompletelyPositiveMap a = Φ a := rfl
end Order
/-- Generating submodule $\mathrm{span}_{\mathbb{C}}\{\pi(a) V \xi : a \in A, \xi \in H\}$. -/
def cyclicSubmodule (D : StinespringDilation.{w} Φ) : Submodule ℂ D.Space :=
  Submodule.span ℂ {η : D.Space | ∃ (a : A) (ξ : H), D.rep a (D.op ξ) = η}

/-- Definitional unfolding of `StinespringDilation.cyclicSubmodule`. -/
theorem cyclicSubmodule_def (D : StinespringDilation.{w} Φ) : D.cyclicSubmodule =
    Submodule.span ℂ {η : D.Space | ∃ (a : A) (ξ : H), D.rep a (D.op ξ) = η} := rfl

/-- Every vector `D.rep a (D.op ξ)` belongs to `D.cyclicSubmodule`. -/
theorem rep_op_mem_cyclicSubmodule (D : StinespringDilation.{w} Φ) (a : A) (ξ : H) :
    D.rep a (D.op ξ) ∈ D.cyclicSubmodule := Submodule.subset_span ⟨a, ξ, rfl⟩

/-- A Stinespring dilation `D` is **minimal** if `D.cyclicSubmodule` is dense in `D.Space`. -/
def IsMinimal (D : StinespringDilation.{w} Φ) : Prop := Dense (D.cyclicSubmodule : Set D.Space)

/-- Density of `D.cyclicSubmodule` equivalence for `StinespringDilation.IsMinimal`. -/
theorem isMinimal_iff_dense_cyclicSubmodule (D : StinespringDilation.{w} Φ) :
    D.IsMinimal ↔ Dense (D.cyclicSubmodule : Set D.Space) := Iff.rfl

/-- Span-density equivalence for `StinespringDilation.IsMinimal`. -/
@[simp, grind =] theorem isMinimal_iff (D : StinespringDilation.{w} Φ) :
    D.IsMinimal ↔ Dense (Submodule.span ℂ
      {η : D.Space | ∃ (a : A) (ξ : H), D.rep a (D.op ξ) = η} : Set D.Space) := Iff.rfl

/-- Algebraic tensor evaluation `A ⊗[ℂ] H →ₗ[ℂ] D.Space` sending `a ⊗ₜ ξ ↦ D.rep a (D.op ξ)`. -/
def evalTensor (D : StinespringDilation.{w} Φ) : (A ⊗[ℂ] H) →ₗ[ℂ] D.Space :=
  TensorProduct.lift { toFun a := ((D.rep a).comp D.op).toLinearMap, map_add' _ _ := by ext; simp,
                       map_smul' _ _ := by ext; simp }

/-- Evaluation of `StinespringDilation.evalTensor` on elementary tensors `a ⊗ₜ ξ`. -/
@[simp, grind =] theorem evalTensor_tmul (D : StinespringDilation.{w} Φ) (a : A) (ξ : H) :
    D.evalTensor (a ⊗ₜ[ℂ] ξ) = D.rep a (D.op ξ) := rfl

/-- The linear range of `D.evalTensor` coincides with `D.cyclicSubmodule`. -/
theorem range_evalTensor_eq_cyclicSubmodule (D : StinespringDilation.{w} Φ) :
    LinearMap.range D.evalTensor = D.cyclicSubmodule := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨z, rfl⟩; induction z using TensorProduct.inductionOn with
    | tmul a ξ => exact D.rep_op_mem_cyclicSubmodule a ξ
    | add _ _ hx hy => rw [map_add]; exact add_mem hx hy
  · rw [cyclicSubmodule, Submodule.span_le]; rintro _ ⟨a, ξ, rfl⟩; exact ⟨a ⊗ₜ[ℂ] ξ, rfl⟩

/-- Minimality is equivalent to dense range of `D.evalTensor`. -/
theorem isMinimal_iff_denseRange_evalTensor (D : StinespringDilation.{w} Φ) :
    D.IsMinimal ↔ DenseRange D.evalTensor := by
  rw [isMinimal_iff_dense_cyclicSubmodule, DenseRange, ← D.range_evalTensor_eq_cyclicSubmodule]
  rfl

/-- Inner product of elementary tensors under `D.evalTensor` depends only on `Φ`. -/
theorem inner_evalTensor_tmul (D : StinespringDilation.{w} Φ) (a b : A) (ξ η : H) :
    ⟪D.evalTensor (a ⊗ₜ[ℂ] ξ), D.evalTensor (b ⊗ₜ[ℂ] η)⟫_ℂ = ⟪ξ, Φ (star a * b) η⟫_ℂ := by
  simp only [evalTensor_tmul]
  rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.adjoint_inner_right,
    ← D.op_adjoint_apply_rep_op (star a * b) η, map_mul, map_star,
    ContinuousLinearMap.star_eq_adjoint, mul_apply_eq_comp]

private lemma norm_evalTensor_sum_sq (D : StinespringDilation.{w} Φ) {n : ℕ}
    (a : Fin n → A) (ξ : Fin n → H) :
    ‖D.evalTensor (∑ i : Fin n, a i ⊗ₜ[ℂ] ξ i)‖ ^ 2 =
      (∑ i : Fin n, ∑ j : Fin n, ⟪ξ i, Φ (star (a i) * a j) (ξ j)⟫_ℂ).re := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), map_sum, sum_inner]
  simp_rw [inner_sum, D.inner_evalTensor_tmul]; rfl

/-- Any two Stinespring dilations of `Φ` induce identical norms on `A ⊗[ℂ] H`. -/
theorem norm_evalTensor_eq (D₁ : StinespringDilation.{w₁} Φ) (D₂ : StinespringDilation.{w₂} Φ)
    (z : A ⊗[ℂ] H) : ‖D₁.evalTensor z‖ = ‖D₂.evalTensor z‖ := by
  obtain ⟨n, a, ξ, rfl⟩ := exists_fin_tmul z
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    ((D₁.norm_evalTensor_sum_sq a ξ).trans (D₂.norm_evalTensor_sum_sq a ξ).symm)

/-- Canonical surjective linear isometry intertwining any two minimal dilations of `Φ`. -/
def minimalEquiv {D₁ : StinespringDilation.{w₁} Φ} {D₂ : StinespringDilation.{w₂} Φ}
    (hD₁ : D₁.IsMinimal) (hD₂ : D₂.IsMinimal) : D₁.Space ≃ₗᵢ[ℂ] D₂.Space :=
  (LinearEquiv.refl ℂ (A ⊗[ℂ] H)).extendOfIsometry D₁.evalTensor D₂.evalTensor
    (D₁.isMinimal_iff_denseRange_evalTensor.mp hD₁)
    (D₂.isMinimal_iff_denseRange_evalTensor.mp hD₂) (fun z ↦ D₂.norm_evalTensor_eq D₁ z)

/-- Definitional unfolding of `StinespringDilation.minimalEquiv`. -/
theorem minimalEquiv_def {D₁ : StinespringDilation.{w₁} Φ} {D₂ : StinespringDilation.{w₂} Φ}
    (hD₁ : D₁.IsMinimal) (hD₂ : D₂.IsMinimal) : minimalEquiv hD₁ hD₂ =
      (LinearEquiv.refl ℂ (A ⊗[ℂ] H)).extendOfIsometry D₁.evalTensor D₂.evalTensor
        (D₁.isMinimal_iff_denseRange_evalTensor.mp hD₁)
        (D₂.isMinimal_iff_denseRange_evalTensor.mp hD₂) (D₂.norm_evalTensor_eq D₁) := rfl

/-- Action of `minimalEquiv` on generating vectors `D₁.rep a (D₁.op ξ)`. -/
@[grind =] theorem minimalEquiv_apply_rep_op {D₁ : StinespringDilation.{w₁} Φ}
    {D₂ : StinespringDilation.{w₂} Φ} (hD₁ : D₁.IsMinimal) (hD₂ : D₂.IsMinimal)
    (a : A) (ξ : H) : minimalEquiv hD₁ hD₂ (D₁.rep a (D₁.op ξ)) = D₂.rep a (D₂.op ξ) :=
  LinearEquiv.extendOfIsometry_eq _ _ _ _ _ _ (a ⊗ₜ[ℂ] ξ)

/-- `minimalEquiv` intertwines the compression operators `D₁.op` and `D₂.op`. -/
@[simp, grind =] theorem minimalEquiv_apply_op {D₁ : StinespringDilation.{w₁} Φ}
    {D₂ : StinespringDilation.{w₂} Φ} (hD₁ : D₁.IsMinimal) (hD₂ : D₂.IsMinimal) (ξ : H) :
    minimalEquiv hD₁ hD₂ (D₁.op ξ) = D₂.op ξ := by
  simpa [map_one] using minimalEquiv_apply_rep_op hD₁ hD₂ 1 ξ

/-- `minimalEquiv` intertwines the $\star$-representations `D₁.rep` and `D₂.rep`. -/
@[simp, grind =] theorem minimalEquiv_apply_rep {D₁ : StinespringDilation.{w₁} Φ}
    {D₂ : StinespringDilation.{w₂} Φ} (hD₁ : D₁.IsMinimal) (hD₂ : D₂.IsMinimal)
    (a : A) (η : D₁.Space) :
    minimalEquiv hD₁ hD₂ (D₁.rep a η) = D₂.rep a (minimalEquiv hD₁ hD₂ η) := by
  refine (D₁.isMinimal_iff_denseRange_evalTensor.mp hD₁).induction_on η
    (isClosed_eq (by fun_prop) (by fun_prop)) fun z ↦ ?_
  induction z using TensorProduct.inductionOn with
  | tmul _ _ =>
    simp only [evalTensor_tmul, ← mul_apply_eq_comp, ← map_mul, minimalEquiv_apply_rep_op]
  | add _ _ hx hy => simp only [map_add, hx, hy]

/-- The inverse of `minimalEquiv hD₁ hD₂` is `minimalEquiv hD₂ hD₁`. -/
@[simp] theorem minimalEquiv_symm {D₁ : StinespringDilation.{w₁} Φ}
    {D₂ : StinespringDilation.{w₂} Φ} (hD₁ : D₁.IsMinimal) (hD₂ : D₂.IsMinimal) :
    (minimalEquiv hD₁ hD₂).symm = minimalEquiv hD₂ hD₁ := by
  ext η; refine (D₂.isMinimal_iff_denseRange_evalTensor.mp hD₂).induction_on η
    (isClosed_eq (minimalEquiv hD₁ hD₂).symm.continuous
      (minimalEquiv hD₂ hD₁).continuous) fun z ↦ ?_
  induction z using TensorProduct.inductionOn with
  | tmul _ _ => apply (minimalEquiv hD₁ hD₂).injective; simp
  | add _ _ hx hy => simp only [map_add, hx, hy]

/-- `minimalEquiv hD hD` is the identity linear isometry equivalence on `D.Space`. -/
@[simp] theorem minimalEquiv_refl {D : StinespringDilation.{w} Φ} (hD : D.IsMinimal) :
    minimalEquiv hD hD = LinearIsometryEquiv.refl ℂ D.Space := by
  ext η; refine (D.isMinimal_iff_denseRange_evalTensor.mp hD).induction_on η
    (isClosed_eq (minimalEquiv hD hD).continuous continuous_id) fun z ↦ ?_
  induction z using TensorProduct.inductionOn with
  | tmul _ _ => simp
  | add _ _ hx hy => simp only [map_add, hx, hy]

/-- **Minimal Stinespring Unitary Uniqueness** (pointwise form). -/
theorem existsUnique_minimal_intertwiner {D₁ : StinespringDilation.{w₁} Φ}
    {D₂ : StinespringDilation.{w₂} Φ} (hD₁ : D₁.IsMinimal) (hD₂ : D₂.IsMinimal) :
    ∃! U : D₁.Space ≃ₗᵢ[ℂ] D₂.Space,
      (∀ ξ : H, U (D₁.op ξ) = D₂.op ξ) ∧
        ∀ (a : A) (η : D₁.Space), U (D₁.rep a η) = D₂.rep a (U η) := by
  refine ⟨minimalEquiv hD₁ hD₂,
    ⟨minimalEquiv_apply_op hD₁ hD₂, minimalEquiv_apply_rep hD₁ hD₂⟩, fun U ⟨hU_op, hU_rep⟩ ↦ ?_⟩
  ext η; refine (D₁.isMinimal_iff_denseRange_evalTensor.mp hD₁).induction_on η
    (isClosed_eq U.continuous (minimalEquiv hD₁ hD₂).continuous) fun z ↦ ?_
  induction z using TensorProduct.inductionOn with
  | tmul _ _ => simp only [evalTensor_tmul, hU_rep, hU_op, minimalEquiv_apply_rep_op]
  | add _ _ hx hy => simp only [map_add, hx, hy]

/-- **Minimal Stinespring Unitary Uniqueness** (operator-composition form). -/
theorem existsUnique_minimal_intertwiner_comp {D₁ : StinespringDilation.{w₁} Φ}
    {D₂ : StinespringDilation.{w₂} Φ} (hD₁ : D₁.IsMinimal) (hD₂ : D₂.IsMinimal) :
    ∃! U : D₁.Space ≃ₗᵢ[ℂ] D₂.Space,
      (U.toContinuousLinearEquiv : D₁.Space →L[ℂ] D₂.Space).comp D₁.op = D₂.op ∧
        ∀ a : A, (U.toContinuousLinearEquiv : D₁.Space →L[ℂ] D₂.Space).comp (D₁.rep a) =
          (D₂.rep a).comp (U.toContinuousLinearEquiv : D₁.Space →L[ℂ] D₂.Space) := by
  have heq (U : D₁.Space ≃ₗᵢ[ℂ] D₂.Space) :
      ((U.toContinuousLinearEquiv : D₁.Space →L[ℂ] D₂.Space).comp D₁.op = D₂.op ∧
        ∀ a : A, (U.toContinuousLinearEquiv : D₁.Space →L[ℂ] D₂.Space).comp (D₁.rep a) =
          (D₂.rep a).comp (U.toContinuousLinearEquiv : D₁.Space →L[ℂ] D₂.Space)) ↔
      ((∀ ξ : H, U (D₁.op ξ) = D₂.op ξ) ∧
        ∀ (a : A) (η : D₁.Space), U (D₁.rep a η) = D₂.rep a (U η)) := by
    simp [ContinuousLinearMap.ext_iff]
  simpa only [heq] using existsUnique_minimal_intertwiner hD₁ hD₂

private lemma inner_map_star_mul_self_sub (D : StinespringDilation.{w} Φ) (h1 : Φ 1 = 1)
    (a : A) (ξ : H) :
    ⟪ξ, (Φ (star a * a) - star (Φ a) * Φ a) ξ⟫_ℂ =
      (‖D.rep a (D.op ξ) - D.op (Φ a ξ)‖ : ℂ) ^ 2 := by
  have hop_adj : D.op.adjoint.comp D.op = 1 := D.op_adjoint_comp_self.trans h1
  have h_op : ⟪D.op (Φ a ξ), D.op (Φ a ξ)⟫_ℂ = ⟪Φ a ξ, Φ a ξ⟫_ℂ :=
    (ContinuousLinearMap.adjoint_inner_left _ _ _).symm.trans
      (congrArg (fun z ↦ ⟪z, Φ a ξ⟫_ℂ) (DFunLike.congr_fun hop_adj (Φ a ξ)))
  have h1_t : ⟪ξ, Φ (star a * a) ξ⟫_ℂ = ⟪D.rep a (D.op ξ), D.rep a (D.op ξ)⟫_ℂ := by
    rw [← D.compress_eq (star a * a), map_mul, map_star, ContinuousLinearMap.star_eq_adjoint]
    simp only [ContinuousLinearMap.comp_apply, mul_apply_eq_comp,
      ContinuousLinearMap.adjoint_inner_right]
  have h2_t : ⟪ξ, (star (Φ a) * Φ a) ξ⟫_ℂ = ⟪Φ a ξ, Φ a ξ⟫_ℂ := by
    rw [ContinuousLinearMap.star_eq_adjoint, mul_apply_eq_comp,
      ContinuousLinearMap.adjoint_inner_right]
  have hc1 : ⟪D.op (Φ a ξ), D.rep a (D.op ξ)⟫_ℂ = ⟪Φ a ξ, Φ a ξ⟫_ℂ :=
    (ContinuousLinearMap.adjoint_inner_right _ _ _).symm.trans
      (congrArg (inner ℂ (Φ a ξ)) (D.op_adjoint_apply_rep_op a ξ))
  have hc2 : ⟪D.rep a (D.op ξ), D.op (Φ a ξ)⟫_ℂ = ⟪Φ a ξ, Φ a ξ⟫_ℂ := by
    rw [← inner_conj_symm, hc1, inner_conj_symm]
  set u : D.Space := D.rep a (D.op ξ); set v : D.Space := D.op (Φ a ξ)
  have hnorm : (‖u - v‖ : ℂ) ^ 2 = ⟪u - v, u - v⟫_ℂ :=
    (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (u - v)).symm
  have hexp : ⟪u - v, u - v⟫_ℂ = ⟪u, u⟫_ℂ - ⟪u, v⟫_ℂ - ⟪v, u⟫_ℂ + ⟪v, v⟫_ℂ := by
    rw [inner_sub_left, inner_sub_right, inner_sub_right]; ring
  rw [hnorm, hexp, hc2, hc1, h_op, sub_apply, inner_sub_right, h1_t, h2_t]; ring

/-- For unital `Φ`, `Φ (star a * a) = star (Φ a) * Φ a` iff `D.rep a (D.op ξ) = D.op (Φ a ξ)`. -/
theorem map_star_mul_self_eq_iff_forall_rep_op_eq (D : StinespringDilation.{w} Φ)
    (h1 : Φ 1 = 1) (a : A) :
    Φ (star a * a) = star (Φ a) * Φ a ↔ ∀ ξ : H, D.rep a (D.op ξ) = D.op (Φ a ξ) := by
  refine ⟨fun h ξ ↦ ?_, fun h ↦ ?_⟩
  · have h0 := D.inner_map_star_mul_self_sub h1 a ξ
    rw [sub_eq_zero.mpr h, zero_apply, inner_zero_right, ← Complex.ofReal_pow] at h0
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (Complex.ofReal_eq_zero.mp h0.symm)))
  · refine sub_eq_zero.mp (ContinuousLinearMap.coe_inj.mp ?_)
    rw [ContinuousLinearMap.toLinearMap_zero, ← inner_map_self_eq_zero]; intro ξ
    have h0 := D.inner_map_star_mul_self_sub h1 a ξ; rw [h ξ, sub_self, norm_zero] at h0
    have hconj := congrArg (starRingEnd ℂ) h0; rw [inner_conj_symm] at hconj; simpa using hconj

/-- **Multiplicative Domain Range Criterion**: for unital `Φ` (`Φ 1 = 1`),
`Φ (star a * a) = star (Φ a) * Φ a ↔ ∀ ξ : H, D.rep a (D.op ξ) ∈ Set.range D.op`. -/
theorem map_star_mul_self_eq_iff_forall_mem_range (D : StinespringDilation.{w} Φ)
    (h1 : Φ 1 = 1) (a : A) :
    Φ (star a * a) = star (Φ a) * Φ a ↔ ∀ ξ : H, D.rep a (D.op ξ) ∈ Set.range D.op := by
  rw [D.map_star_mul_self_eq_iff_forall_rep_op_eq h1]
  refine ⟨fun h ξ ↦ ⟨Φ a ξ, (h ξ).symm⟩, fun h ξ ↦ ?_⟩
  obtain ⟨η, hη⟩ := h ξ
  have hop_adj : D.op.adjoint.comp D.op = 1 := D.op_adjoint_comp_self.trans h1
  have hΦa : Φ a ξ = η := by
    rw [← D.op_adjoint_apply_rep_op a ξ, ← hη]; exact DFunLike.congr_fun hop_adj η
  rw [hΦa, hη]

/-- **Choi's Bimodule Property**: if `Φ 1 = 1` and `Φ (star a * a) = star (Φ a) * Φ a`, then
`Φ (b * a) = Φ b * Φ a` for every `b : A`. -/
theorem map_mul_of_map_star_mul_self_eq (D : StinespringDilation.{w} Φ)
    (h1 : Φ 1 = 1) {a : A} (ha : Φ (star a * a) = star (Φ a) * Φ a) (b : A) :
    Φ (b * a) = Φ b * Φ a := by
  have hrep := (D.map_star_mul_self_eq_iff_forall_rep_op_eq h1 a).mp ha; ext ξ
  calc Φ (b * a) ξ = D.op.adjoint (D.rep b (D.rep a (D.op ξ))) := by
        rw [← D.op_adjoint_apply_rep_op (b * a) ξ, map_mul, mul_apply_eq_comp]
    _ = D.op.adjoint (D.rep b (D.op (Φ a ξ))) := by rw [hrep ξ]
    _ = (Φ b * Φ a) ξ := D.op_adjoint_apply_rep_op b (Φ a ξ)

/-- Right bimodule version: if `Φ 1 = 1` and `Φ (a * star a) = Φ a * star (Φ a)`, then
`Φ (a * b) = Φ a * Φ b` for every `b : A`. -/
theorem map_mul_right_of_map_mul_star_self_eq (D : StinespringDilation.{w} Φ)
    (h1 : Φ 1 = 1) {a : A} (ha : Φ (a * star a) = Φ a * star (Φ a)) (b : A) :
    Φ (a * b) = Φ a * Φ b := by
  have hstar_a : Φ (star (star a) * star a) = star (Φ (star a)) * Φ (star a) := by
    simpa [D.map_star_eq a] using ha
  simpa [← D.map_star_eq, star_mul] using
    congrArg star (D.map_mul_of_map_star_mul_self_eq h1 hstar_a (star b))

/-- For minimal `D` and unital `Φ`, `Set.range D.op = Set.univ` iff `Set.range D.op` is
`D.rep`-invariant. -/
theorem range_op_eq_univ_iff (D : StinespringDilation.{w} Φ) (hD : D.IsMinimal) (h1 : Φ 1 = 1) :
    Set.range D.op = Set.univ ↔ ∀ (a : A) (ξ : H), D.rep a (D.op ξ) ∈ Set.range D.op := by
  refine ⟨fun h a ξ ↦ h.symm ▸ Set.mem_univ _, fun hinv ↦ ?_⟩
  have hspan_le : (D.cyclicSubmodule : Set D.Space) ⊆ Set.range D.op := by
    change D.cyclicSubmodule ≤ LinearMap.range D.op.toLinearMap
    rw [cyclicSubmodule, Submodule.span_le]; rintro _ ⟨a, ξ, rfl⟩; exact hinv a ξ
  exact Set.eq_univ_of_univ_subset (hD.closure_eq ▸ closure_minimal hspan_le
    (D.isometry_op_iff.mpr h1).isClosedEmbedding.isClosed_range)

/-- **Stinespring $\star$-Homomorphism Rigidity** (`List.TFAE` on any minimal dilation `D` of a
unital map `Φ`). -/
theorem rigidity_tfae (D : StinespringDilation.{w} Φ) (hD : D.IsMinimal) (h1 : Φ 1 = 1) : List.TFAE
      [ ∃ ψ : A →⋆ₐ[ℂ] (H →L[ℂ] H), ∀ a : A, Φ a = ψ a,
        ∀ a b : A, Φ (a * b) = Φ a * Φ b,
        ∀ a : A, Φ (star a * a) = star (Φ a) * Φ a,
        ∀ (a : A) (ξ : H), D.rep a (D.op ξ) ∈ Set.range D.op,
        Set.range D.op = Set.univ ] := by
  tfae_have 1 → 2 := fun ⟨ψ, hψ⟩ a b ↦ by rw [hψ (a * b), hψ a, hψ b, map_mul]
  tfae_have 2 → 3 := fun hmul a ↦ by rw [hmul (star a) a, D.map_star_eq a]
  tfae_have 3 → 4 := fun hsq a ξ ↦ (D.map_star_mul_self_eq_iff_forall_mem_range h1 a).mp (hsq a) ξ
  tfae_have 4 ↔ 5 := (D.range_op_eq_univ_iff hD h1).symm
  tfae_have 4 → 2 := fun hinv a b ↦ D.map_mul_of_map_star_mul_self_eq h1
    ((D.map_star_mul_self_eq_iff_forall_mem_range h1 b).mpr (hinv b)) a
  tfae_have 2 → 1 := fun hmul ↦
    ⟨{ toFun := Φ, map_one' := h1, map_mul' := hmul, map_zero' := map_zero Φ,
       map_add' := map_add Φ, map_star' := D.map_star_eq,
       commutes' := fun c ↦ by rw [Algebra.algebraMap_eq_smul_one, map_smul, h1]; rfl },
     fun _ ↦ rfl⟩
  tfae_finish

/-- Equivalence between lifting `Φ` to `A →⋆ₐ[ℂ] (H →L[ℂ] H)` and `Set.range D.op = Set.univ`. -/
theorem exists_starAlgHom_iff_range_op_eq_univ (D : StinespringDilation.{w} Φ)
    (hD : D.IsMinimal) (h1 : Φ 1 = 1) :
    (∃ ψ : A →⋆ₐ[ℂ] (H →L[ℂ] H), ∀ a : A, Φ a = ψ a) ↔ Set.range D.op = Set.univ :=
  (D.rigidity_tfae hD h1).out 1 5

/-- Equivalence between lifting `Φ` to `A →⋆ₐ[ℂ] (H →L[ℂ] H)` and `D.rep`-invariance of
`Set.range D.op`. -/
theorem exists_starAlgHom_iff_forall_mem_range (D : StinespringDilation.{w} Φ)
    (hD : D.IsMinimal) (h1 : Φ 1 = 1) :
    (∃ ψ : A →⋆ₐ[ℂ] (H →L[ℂ] H), ∀ a : A, Φ a = ψ a) ↔
      ∀ (a : A) (ξ : H), D.rep a (D.op ξ) ∈ Set.range D.op :=
  (D.rigidity_tfae hD h1).out 1 4
end StinespringDilation
end DilationDefs
end CStarAlgebra

namespace CompletelyPositiveMap
section CanonicalDilation
universe w u v
variable {A : Type u} {H : Type v} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
/-- Sesquilinear Stinespring form on `A ⊗[ℂ] H` sending `(a ⊗ₜ ξ, b ⊗ₜ η)` to `⟪ξ, Φ(a* b) η⟫_ℂ`. -/
def stinespringForm (Φ : A →CP (H →L[ℂ] H)) : (A ⊗[ℂ] H) →ₗ⋆[ℂ] (A ⊗[ℂ] H) →ₗ[ℂ] ℂ :=
  TensorProduct.lift
    { toFun a :=
        { toFun ξ := TensorProduct.lift
            { toFun b := { toFun η := ⟪ξ, Φ (star a * b) η⟫_ℂ, map_add' _ _ := by simp,
                           map_smul' _ _ := by simp }
              map_add' _ _ := by ext; simp [mul_add]
              map_smul' _ _ := by ext; simp }
          map_add' _ _ := TensorProduct.ext' fun _ _ ↦ by simp
          map_smul' c ξ := TensorProduct.ext' fun b η ↦ by
            change ⟪c • ξ, Φ (star a * b) η⟫_ℂ = starRingEnd ℂ c * ⟪ξ, Φ (star a * b) η⟫_ℂ
            rw [inner_smul_left] }
      map_add' _ _ := LinearMap.ext fun _ ↦ TensorProduct.ext' fun _ _ ↦ by simp [star_add, add_mul]
      map_smul' c a := LinearMap.ext fun ξ ↦ TensorProduct.ext' fun b η ↦ by
        change ⟪ξ, Φ (star (c • a) * b) η⟫_ℂ = starRingEnd ℂ c * ⟪ξ, Φ (star a * b) η⟫_ℂ
        rw [star_smul, smul_mul_assoc, map_smul, smul_apply, inner_smul_right, RCLike.star_def] }

/-- Value of `stinespringForm Φ` on pure tensors `a ⊗ₜ ξ` and `b ⊗ₜ η`. -/
@[simp, grind =] theorem stinespringForm_tmul (Φ : A →CP (H →L[ℂ] H)) (a b : A) (ξ η : H) :
    stinespringForm Φ (a ⊗ₜ[ℂ] ξ) (b ⊗ₜ[ℂ] η) = ⟪ξ, Φ (star a * b) η⟫_ℂ := rfl

private lemma stinespringForm_sum_sum (Φ : A →CP (H →L[ℂ] H)) {m n : ℕ}
    (a : Fin m → A) (ξ : Fin m → H) (b : Fin n → A) (η : Fin n → H) :
    stinespringForm Φ (∑ i : Fin m, a i ⊗ₜ[ℂ] ξ i) (∑ j : Fin n, b j ⊗ₜ[ℂ] η j) =
      ∑ i : Fin m, ∑ j : Fin n, ⟪ξ i, Φ (star (a i) * b j) (η j)⟫_ℂ := by
  simp only [map_sum, LinearMap.sum_apply, stinespringForm_tmul]; exact Finset.sum_comm

private lemma re_sum_inner_nonneg_of_cstarMatrix_nonneg {n : ℕ}
    {M : CStarMatrix (Fin n) (Fin n) (H →L[ℂ] H)} (hM : 0 ≤ M) (ξ : Fin n → H) :
    0 ≤ (∑ i : Fin n, ∑ j : Fin n, ⟪ξ i, M i j (ξ j)⟫_ℂ).re := by
  obtain ⟨R, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hM
  have hterm (i j : Fin n) :
      ⟪ξ i, (star R * R) i j (ξ j)⟫_ℂ = ∑ r : Fin n, ⟪R r i (ξ i), R r j (ξ j)⟫_ℂ := by
    simp only [CStarMatrix.mul_apply, CStarMatrix.star_apply, sum_apply, inner_sum,
      mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_right]
  have hsum : (∑ i : Fin n, ∑ j : Fin n, ⟪ξ i, (star R * R) i j (ξ j)⟫_ℂ) =
      ∑ r : Fin n, ⟪∑ j : Fin n, R r j (ξ j), ∑ j : Fin n, R r j (ξ j)⟫_ℂ := by
    simp_rw [hterm]
    refine ((Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans Finset.sum_comm).trans
      (Finset.sum_congr rfl fun _ _ ↦ ?_)
    simp_rw [sum_inner, inner_sum]
  rw [hsum, Complex.re_sum]; exact Finset.sum_nonneg fun _ _ ↦ inner_self_nonneg (𝕜 := ℂ)

private lemma gram_cstarMatrix_nonneg {n : ℕ} (a : Fin n → A) (c : A) (hc : 0 ≤ c) :
    0 ≤ CStarMatrix.ofMatrix (Matrix.of fun i j : Fin n ↦ star (a i) * c * a j) := by
  obtain ⟨d, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hc
  rw [CStarMatrix.nonneg_iff_forall_sum_nonneg]; intro x
  have hsq : (∑ i : Fin n, ∑ j : Fin n, star (x i) *
        (CStarMatrix.ofMatrix (Matrix.of fun i j : Fin n ↦ star (a i) * (star d * d) * a j)) i j *
          x j) = star (∑ j : Fin n, d * a j * x j) * (∑ j : Fin n, d * a j * x j) := by
    simp only [CStarMatrix.ofMatrix_apply, Matrix.of_apply, star_sum, star_mul,
      Finset.sum_mul, Finset.mul_sum, mul_assoc]; exact Finset.sum_comm
  exact hsq ▸ star_mul_self_nonneg _

/-- Pre-Hilbert space synonym of `A ⊗[ℂ] H` equipped with `Φ.stinespringForm`. -/
@[nolint unusedArguments] def PreStinespringSpace (_Φ : A →CP (H →L[ℂ] H)) : Type (max u v) :=
  A ⊗[ℂ] H

/-- `AddCommGroup` on `Φ.PreStinespringSpace`. -/
instance instAddCommGroupPreStinespringSpace
    (Φ : A →CP (H →L[ℂ] H)) : AddCommGroup Φ.PreStinespringSpace :=
  inferInstanceAs (AddCommGroup (A ⊗[ℂ] H))

/-- `Module ℂ` on `Φ.PreStinespringSpace`. -/
instance instModulePreStinespringSpace
    (Φ : A →CP (H →L[ℂ] H)) : Module ℂ Φ.PreStinespringSpace :=
  inferInstanceAs (Module ℂ (A ⊗[ℂ] H))

/-- Identification `(A ⊗[ℂ] H) ≃ₗ[ℂ] Φ.PreStinespringSpace`. -/
def _root_.PaperLib.Analysis.CStarAlgebra.toPreStinespring
    (Φ : A →CP (H →L[ℂ] H)) : (A ⊗[ℂ] H) ≃ₗ[ℂ] Φ.PreStinespringSpace :=
  LinearEquiv.refl ℂ (A ⊗[ℂ] H)

/-- Definitional equation identifying `Φ.toPreStinespring` with the identity linear equivalence. -/
theorem toPreStinespring_def (Φ : A →CP (H →L[ℂ] H)) :
    (PaperLib.Analysis.CStarAlgebra.toPreStinespring Φ) = LinearEquiv.refl ℂ (A ⊗[ℂ] H) := rfl

/-- Adjoint preservation `Φ (star a) = star (Φ a)`. -/
theorem map_star_eq (Φ : A →CP (H →L[ℂ] H)) (a : A) : Φ (star a) = star (Φ a) :=
  Φ.toLinearMap.map_star_of_cstarMatrix_fin_two (Φ.map_cstarMatrix_nonneg' 2) a

/-- Pre-inner-product-space core on `Φ.PreStinespringSpace` induced by `Φ.stinespringForm`. -/
abbrev _root_.PaperLib.Analysis.CStarAlgebra.preStinespringCore (Φ : A →CP (H →L[ℂ] H)) :
    PreInnerProductSpace.Core ℂ Φ.PreStinespringSpace where
  inner z w := stinespringForm Φ ((PaperLib.Analysis.CStarAlgebra.toPreStinespring Φ).symm z)
    ((PaperLib.Analysis.CStarAlgebra.toPreStinespring Φ).symm w)
  conj_inner_symm z w := by
    induction
      (PaperLib.Analysis.CStarAlgebra.toPreStinespring Φ).symm w using TensorProduct.inductionOn
      with
    | tmul a ξ =>
      induction
        (PaperLib.Analysis.CStarAlgebra.toPreStinespring Φ).symm z using TensorProduct.inductionOn
        with
      | tmul b η =>
        simp only [stinespringForm_tmul, inner_conj_symm]
        rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
          ← Φ.map_star_eq, star_mul, star_star]
      | add _ _ hz₁ hz₂ => simp [hz₁, hz₂]
    | add _ _ hw₁ hw₂ => simp [hw₁, hw₂]
  re_inner_nonneg z := by
    obtain ⟨n, a, ξ, hz⟩ := exists_fin_tmul ((PaperLib.Analysis.CStarAlgebra.toPreStinespring
      Φ).symm z)
    rw [hz, stinespringForm_sum_sum]
    simpa only [mul_one, CStarMatrix.map_apply, CStarMatrix.ofMatrix_apply, Matrix.of_apply,
      RCLike.re_to_complex] using re_sum_inner_nonneg_of_cstarMatrix_nonneg
        (Φ.map_cstarMatrix_nonneg _ (gram_cstarMatrix_nonneg a 1 zero_le_one)) ξ
  add_left _ _ _ := by simp
  smul_left _ _ _ := by simp

/-- Definitional formula for the pre-inner product on `Φ.PreStinespringSpace`. -/
theorem preStinespringCore_inner_def (Φ : A →CP (H →L[ℂ] H)) (v w : Φ.PreStinespringSpace) :
    ((PaperLib.Analysis.CStarAlgebra.preStinespringCore Φ)).inner v w =
      stinespringForm Φ ((PaperLib.Analysis.CStarAlgebra.toPreStinespring Φ).symm v)
        ((PaperLib.Analysis.CStarAlgebra.toPreStinespring Φ).symm w) := rfl

/-- Seminormed additive commutative group instance on `Φ.PreStinespringSpace` induced by `Φ`. -/
instance instSeminormedAddCommGroupPreStinespringSpace (Φ : A →CP (H →L[ℂ] H)) :
    SeminormedAddCommGroup Φ.PreStinespringSpace :=
  InnerProductSpace.Core.toSeminormedAddCommGroup
    (c := PaperLib.Analysis.CStarAlgebra.preStinespringCore Φ)

/-- Pre-Hilbert `InnerProductSpace ℂ` instance on `Φ.PreStinespringSpace` induced by `Φ`. -/
instance instInnerProductSpacePreStinespringSpace (Φ : A →CP (H →L[ℂ] H)) :
    InnerProductSpace ℂ Φ.PreStinespringSpace := InnerProductSpace.ofCore
      (PaperLib.Analysis.CStarAlgebra.preStinespringCore Φ)

/-- Inner product of pure tensors inside `Φ.PreStinespringSpace`. -/
@[simp] theorem _root_.PaperLib.Analysis.CStarAlgebra.inner_toPreStinespring_tmul (Φ : A →CP (H
  →L[ℂ] H)) (a b : A) (ξ η : H) :
    ⟪(PaperLib.Analysis.CStarAlgebra.toPreStinespring Φ) (a ⊗ₜ[ℂ] ξ),
      (PaperLib.Analysis.CStarAlgebra.toPreStinespring Φ) (b ⊗ₜ[ℂ] η)⟫_ℂ =
      ⟪ξ, Φ (star a * b) η⟫_ℂ := rfl

/-- Canonical Stinespring Hilbert space $\mathcal{K}_\Phi$ (`Type (max u v)`). -/
abbrev StinespringSpace (Φ : A →CP (H →L[ℂ] H)) : Type (max u v) :=
  UniformSpace.Completion Φ.PreStinespringSpace

/-- Canonical $\mathbb{C}$-linear class map `(A ⊗[ℂ] H) →ₗ[ℂ] Φ.StinespringSpace`. -/
def toStinespringSpace (Φ : A →CP (H →L[ℂ] H)) : (A ⊗[ℂ] H) →ₗ[ℂ] Φ.StinespringSpace :=
  (UniformSpace.Completion.toComplL :
    Φ.PreStinespringSpace →L[ℂ] Φ.StinespringSpace).toLinearMap.comp
      (PaperLib.Analysis.CStarAlgebra.toPreStinespring Φ).toLinearMap

/-- Definitional formula for `Φ.toStinespringSpace` as the completion coercion of
`Φ.toPreStinespring`. -/
theorem toStinespringSpace_def (Φ : A →CP (H →L[ℂ] H)) (z : A ⊗[ℂ] H) :
    Φ.toStinespringSpace z = ((PaperLib.Analysis.CStarAlgebra.toPreStinespring Φ) z :
      Φ.StinespringSpace) := rfl

/-- Inner product of pure tensors inside the completed Stinespring space `Φ.StinespringSpace`. -/
@[simp, grind =] theorem inner_toStinespringSpace_tmul (Φ : A →CP (H →L[ℂ] H)) (a b : A) (ξ η : H) :
    ⟪Φ.toStinespringSpace (a ⊗ₜ[ℂ] ξ), Φ.toStinespringSpace (b ⊗ₜ[ℂ] η)⟫_ℂ =
      ⟪ξ, Φ (star a * b) η⟫_ℂ := by
  rw [toStinespringSpace_def, toStinespringSpace_def, UniformSpace.Completion.inner_coe]
  exact stinespringForm_tmul Φ a b ξ η

/-- The image of `A ⊗[ℂ] H` under `Φ.toStinespringSpace` is dense in `Φ.StinespringSpace`. -/
theorem denseRange_toStinespringSpace (Φ : A →CP (H →L[ℂ] H)) : DenseRange Φ.toStinespringSpace :=
  UniformSpace.Completion.denseRange_coe.comp
    (PaperLib.Analysis.CStarAlgebra.toPreStinespring Φ).surjective.denseRange
    (UniformSpace.Completion.continuous_coe Φ.PreStinespringSpace)

/-- Continuous left-multiplication operator `b ⊗ₜ ξ ↦ (x * b) ⊗ₜ ξ` on `Φ.PreStinespringSpace`. -/
def _root_.PaperLib.Analysis.CStarAlgebra.leftMulPreStinespring (Φ : A →CP (H →L[ℂ] H)) (x : A) :
    Φ.PreStinespringSpace →L[ℂ] Φ.PreStinespringSpace :=
  ((PaperLib.Analysis.CStarAlgebra.toPreStinespring Φ).toLinearMap.comp
    ((TensorProduct.map (LinearMap.mul ℂ A x) LinearMap.id).comp
      (PaperLib.Analysis.CStarAlgebra.toPreStinespring Φ).symm.toLinearMap)).mkContinuous ‖x‖ fun v
        ↦ by
    set w : Φ.PreStinespringSpace := (PaperLib.Analysis.CStarAlgebra.toPreStinespring Φ)
      (TensorProduct.map
        (LinearMap.mul ℂ A x) LinearMap.id ((PaperLib.Analysis.CStarAlgebra.toPreStinespring Φ).symm
        v))
    change ‖w‖ ≤ ‖x‖ * ‖v‖
    rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow,
      norm_sq_eq_re_inner (𝕜 := ℂ) (x := w), norm_sq_eq_re_inner (𝕜 := ℂ) (x := v)]
    obtain ⟨n, a, ξ, hz⟩ := exists_fin_tmul ((PaperLib.Analysis.CStarAlgebra.toPreStinespring
      Φ).symm v)
    have hmul : TensorProduct.map (LinearMap.mul ℂ A x) LinearMap.id
      ((PaperLib.Analysis.CStarAlgebra.toPreStinespring Φ).symm v) =
        ∑ i : Fin n, (x * a i) ⊗ₜ[ℂ] ξ i := by rw [hz, map_sum]; simp
    have hlhs : ⟪w, w⟫_ℂ =
        ∑ i : Fin n, ∑ j : Fin n, ⟪ξ i, Φ (star (a i) * (star x * x) * a j) (ξ j)⟫_ℂ := by
      change stinespringForm Φ
        (TensorProduct.map
          (LinearMap.mul ℂ A x) LinearMap.id ((PaperLib.Analysis.CStarAlgebra.toPreStinespring
          Φ).symm v))
        (TensorProduct.map
          (LinearMap.mul ℂ A x) LinearMap.id ((PaperLib.Analysis.CStarAlgebra.toPreStinespring
          Φ).symm v)) = _
      rw [hmul, stinespringForm_sum_sum]; simp_rw [star_mul, mul_assoc]
    have hrhs : ⟪v, v⟫_ℂ = ∑ i : Fin n, ∑ j : Fin n, ⟪ξ i, Φ (star (a i) * a j) (ξ j)⟫_ℂ := by
      change stinespringForm Φ ((PaperLib.Analysis.CStarAlgebra.toPreStinespring Φ).symm v)
        ((PaperLib.Analysis.CStarAlgebra.toPreStinespring Φ).symm v) = _
      rw [hz, stinespringForm_sum_sum]
    have hsub : 0 ≤ ‖x‖ ^ 2 • (1 : A) - star x * x := sub_nonneg.mpr (by
      rw [← Algebra.algebraMap_eq_smul_one]; exact CStarAlgebra.star_mul_le_algebraMap_norm_sq x)
    have hΦG := re_sum_inner_nonneg_of_cstarMatrix_nonneg (Φ.map_cstarMatrix_nonneg _
      (gram_cstarMatrix_nonneg a (‖x‖ ^ 2 • (1 : A) - star x * x) hsub)) ξ
    have hsum_eq : (∑ i : Fin n, ∑ j : Fin n, ⟪ξ i, (CStarMatrix.ofMatrix
          (Matrix.of fun i j : Fin n ↦ star (a i) * (‖x‖ ^ 2 • (1 : A) - star x * x) * a j)).map Φ
            i j (ξ j)⟫_ℂ) = ((‖x‖ ^ 2 : ℝ) : ℂ) * ⟪v, v⟫_ℂ - ⟪w, w⟫_ℂ := by
      rw [hlhs, hrhs, Finset.mul_sum]; simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
        simp [mul_sub, sub_mul, ← Complex.coe_smul]
    rw [hsum_eq] at hΦG
    simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero] at hΦG
    simpa only [RCLike.re_to_complex] using sub_nonneg.mp hΦG

/-- Definitional formula for left multiplication `Φ.leftMulPreStinespring x` on
`Φ.PreStinespringSpace`. -/
theorem leftMulPreStinespring_def (Φ : A →CP (H →L[ℂ] H)) (x : A) (v : Φ.PreStinespringSpace) :
    (PaperLib.Analysis.CStarAlgebra.leftMulPreStinespring Φ) x v =
      (PaperLib.Analysis.CStarAlgebra.toPreStinespring Φ)
      (TensorProduct.map
        (LinearMap.mul ℂ A x) LinearMap.id ((PaperLib.Analysis.CStarAlgebra.toPreStinespring Φ).symm
        v)) := rfl

/-- Action of `Φ.leftMulPreStinespring x` on a pure tensor `b ⊗ₜ ξ`. -/
@[simp, grind =] theorem leftMulPreStinespring_apply_tmul (Φ : A →CP (H →L[ℂ] H)) (x b : A)
    (ξ : H) : (PaperLib.Analysis.CStarAlgebra.leftMulPreStinespring Φ) x
      ((PaperLib.Analysis.CStarAlgebra.toPreStinespring Φ)
      (b ⊗ₜ[ℂ] ξ)) =
      (PaperLib.Analysis.CStarAlgebra.toPreStinespring Φ) ((x * b) ⊗ₜ[ℂ] ξ) := rfl

/-- Canonical unital $\star$-representation on `Φ.StinespringSpace`. -/
def stinespringRep (Φ : A →CP (H →L[ℂ] H)) :
    A →⋆ₐ[ℂ] (Φ.StinespringSpace →L[ℂ] Φ.StinespringSpace) where
  toFun x := ((PaperLib.Analysis.CStarAlgebra.leftMulPreStinespring Φ) x).completion
  map_one' := by
    ext w; refine UniformSpace.Completion.induction_on w (isClosed_eq (by fun_prop) (by fun_prop))
      fun v ↦ ?_
    rw [ContinuousLinearMap.completion_apply_coe, one_apply_eq_self]; congr 1
    rw [leftMulPreStinespring_def, show LinearMap.mul ℂ A 1 = LinearMap.id by ext; simp,
      TensorProduct.map_id,
        LinearMap.id_apply, (PaperLib.Analysis.CStarAlgebra.toPreStinespring Φ).apply_symm_apply]
  map_mul' x y := by
    ext w; refine UniformSpace.Completion.induction_on w (isClosed_eq (by fun_prop) (by fun_prop))
      fun v ↦ ?_
    change ((PaperLib.Analysis.CStarAlgebra.leftMulPreStinespring Φ) (x * y)).completion v =
      ((PaperLib.Analysis.CStarAlgebra.leftMulPreStinespring Φ) x).completion
        (((PaperLib.Analysis.CStarAlgebra.leftMulPreStinespring Φ) y).completion v)
    rw [ContinuousLinearMap.completion_apply_coe, ContinuousLinearMap.completion_apply_coe,
      ContinuousLinearMap.completion_apply_coe]; congr 1
    simp only [leftMulPreStinespring_def, LinearEquiv.symm_apply_apply]; congr 1
    rw [← LinearMap.comp_apply, ← TensorProduct.map_comp, LinearMap.comp_id,
      show LinearMap.mul ℂ A (x * y) = (LinearMap.mul ℂ A x).comp (LinearMap.mul ℂ A y) by
        ext; simp [mul_assoc]]
  map_zero' := by
    ext w; refine UniformSpace.Completion.induction_on w (isClosed_eq (by fun_prop) (by fun_prop))
      fun v ↦ ?_
    rw [ContinuousLinearMap.completion_apply_coe, zero_apply, ← UniformSpace.Completion.coe_zero]
    congr 1; simp [leftMulPreStinespring_def, show LinearMap.mul ℂ A 0 = 0 by ext; simp]
  map_add' x y := by
    ext w; refine UniformSpace.Completion.induction_on w (isClosed_eq (by fun_prop) (by fun_prop))
      fun v ↦ ?_
    rw [add_apply, ContinuousLinearMap.completion_apply_coe,
      ContinuousLinearMap.completion_apply_coe, ContinuousLinearMap.completion_apply_coe,
      ← UniformSpace.Completion.coe_add]; congr 1
    simp only [leftMulPreStinespring_def, ← map_add]; congr 1
    rw [show LinearMap.mul ℂ A (x + y) = LinearMap.mul ℂ A x + LinearMap.mul ℂ A y by ext; simp,
      TensorProduct.map_add_left, LinearMap.add_apply]
  commutes' c := by
    ext w; refine UniformSpace.Completion.induction_on w (isClosed_eq (by fun_prop) (by fun_prop))
      fun v ↦ ?_
    change ((PaperLib.Analysis.CStarAlgebra.leftMulPreStinespring Φ)
      (algebraMap ℂ A c)).completion v = c • (v : Φ.StinespringSpace)
    rw [Algebra.algebraMap_eq_smul_one, ContinuousLinearMap.completion_apply_coe,
      ← UniformSpace.Completion.coe_smul]; congr 1
    rw [leftMulPreStinespring_def, show LinearMap.mul ℂ A (c • 1) = c • LinearMap.id by ext; simp,
      TensorProduct.map_smul_left, TensorProduct.map_id, LinearMap.smul_apply, LinearMap.id_apply,
      map_smul, (PaperLib.Analysis.CStarAlgebra.toPreStinespring Φ).apply_symm_apply]
  map_star' x := by
    rw [ContinuousLinearMap.star_eq_adjoint]
    refine (ContinuousLinearMap.eq_adjoint_iff _ _).mpr fun w₁ w₂ ↦ ?_
    induction w₁, w₂ using UniformSpace.Completion.induction_on₂ with
    | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
    | ih v₁ v₂ =>
      simp only [ContinuousLinearMap.completion_apply_coe, UniformSpace.Completion.inner_coe]
      change stinespringForm Φ
        (TensorProduct.map (LinearMap.mul ℂ A (star x)) LinearMap.id
          ((PaperLib.Analysis.CStarAlgebra.toPreStinespring Φ).symm v₁))
        ((PaperLib.Analysis.CStarAlgebra.toPreStinespring Φ).symm v₂) = stinespringForm Φ
          ((PaperLib.Analysis.CStarAlgebra.toPreStinespring Φ).symm v₁)
          (TensorProduct.map
            (LinearMap.mul ℂ A x) LinearMap.id ((PaperLib.Analysis.CStarAlgebra.toPreStinespring
            Φ).symm v₂))
      induction
        (PaperLib.Analysis.CStarAlgebra.toPreStinespring Φ).symm v₁ using TensorProduct.inductionOn
        with
      | tmul _ _ =>
        induction
          (PaperLib.Analysis.CStarAlgebra.toPreStinespring Φ).symm v₂ using
          TensorProduct.inductionOn with
        | tmul _ _ => simp [star_mul, mul_assoc]
        | add _ _ hu₁ hu₂ => simp only [map_add, hu₁, hu₂]
      | add _ _ ht₁ ht₂ => simp only [map_add, LinearMap.add_apply, ht₁, ht₂]

/-- Definitional formula for `Φ.stinespringRep a` as the completion extension of
`Φ.leftMulPreStinespring a`. -/
theorem stinespringRep_def (Φ : A →CP (H →L[ℂ] H)) (a : A) :
    Φ.stinespringRep a = ((PaperLib.Analysis.CStarAlgebra.leftMulPreStinespring Φ) a).completion :=
      rfl

/-- Action of `Φ.stinespringRep a` on the class of a pure tensor `b ⊗ₜ ξ`. -/
@[simp, grind =] theorem stinespringRep_apply_toStinespringSpace_tmul (Φ : A →CP (H →L[ℂ] H))
    (a b : A) (ξ : H) : Φ.stinespringRep a (Φ.toStinespringSpace (b ⊗ₜ[ℂ] ξ)) =
      Φ.toStinespringSpace ((a * b) ⊗ₜ[ℂ] ξ) := by
  change ((PaperLib.Analysis.CStarAlgebra.leftMulPreStinespring Φ) a).completion
    ((PaperLib.Analysis.CStarAlgebra.toPreStinespring Φ)
    (b ⊗ₜ[ℂ] ξ)) = _
  rw [ContinuousLinearMap.completion_apply_coe]; rfl

/-- Canonical Stinespring compression operator $\xi \mapsto [1 \otimes \xi]$. -/
def _root_.PaperLib.Analysis.CStarAlgebra.stinespringOp (Φ : A →CP (H →L[ℂ] H)) : H
  →L[ℂ] Φ.StinespringSpace :=
  LinearMap.mkContinuous
    { toFun ξ := Φ.toStinespringSpace (1 ⊗ₜ[ℂ] ξ)
      map_add' _ _ := by rw [TensorProduct.tmul_add, map_add]
      map_smul' _ _ := by rw [TensorProduct.tmul_smul, map_smul]; rfl }
    √‖Φ 1‖ fun ξ ↦ by
      rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow,
        Real.sq_sqrt (norm_nonneg (Φ 1)), norm_sq_eq_re_inner (𝕜 := ℂ)]
      simp only [LinearMap.coe_mk, AddHom.coe_mk, inner_toStinespringSpace_tmul, star_one, one_mul]
      calc RCLike.re ⟪ξ, Φ 1 ξ⟫_ℂ ≤ ‖⟪ξ, Φ 1 ξ⟫_ℂ‖ := RCLike.re_le_norm _
        _ ≤ ‖ξ‖ * ‖Φ 1 ξ‖ := norm_inner_le_norm ξ (Φ 1 ξ)
        _ ≤ ‖ξ‖ * (‖Φ 1‖ * ‖ξ‖) := mul_le_mul_of_nonneg_left ((Φ 1).le_opNorm ξ) (norm_nonneg ξ)
        _ = ‖Φ 1‖ * ‖ξ‖ ^ 2 := by ring

/-- Evaluation formula `Φ.stinespringOp ξ = Φ.toStinespringSpace (1 ⊗ₜ ξ)`. -/
@[simp, grind =] theorem stinespringOp_apply (Φ : A →CP (H →L[ℂ] H)) (ξ : H) :
    (PaperLib.Analysis.CStarAlgebra.stinespringOp Φ) ξ = Φ.toStinespringSpace (1 ⊗ₜ[ℂ] ξ) := rfl

/-- Acting by `Φ.stinespringRep a` on `Φ.stinespringOp ξ` yields `[a ⊗ ξ]`. -/
@[grind =] theorem stinespringRep_apply_stinespringOp (Φ : A →CP (H →L[ℂ] H)) (a : A)
    (ξ : H) : Φ.stinespringRep a ((PaperLib.Analysis.CStarAlgebra.stinespringOp Φ) ξ)
      = Φ.toStinespringSpace (a ⊗ₜ[ℂ] ξ) := by
  rw [stinespringOp_apply, stinespringRep_apply_toStinespringSpace_tmul, mul_one]

/-- Compression identity `V_Φ† ∘ π_Φ(a) ∘ V_Φ = Φ(a)` for every `a : A`. -/
@[simp, grind =] theorem stinespringOp_adjoint_comp_stinespringRep_comp_stinespringOp
    (Φ : A →CP (H →L[ℂ] H)) (a : A) :
    (PaperLib.Analysis.CStarAlgebra.stinespringOp Φ).adjoint.comp
      ((Φ.stinespringRep a).comp (PaperLib.Analysis.CStarAlgebra.stinespringOp Φ)) = Φ a := by
  ext η; exact ext_inner_left ℂ fun ξ ↦ by
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.adjoint_inner_right, stinespringRep_apply_stinespringOp,
      stinespringOp_apply, inner_toStinespringSpace_tmul, star_one, one_mul]

/-- Canonical bundled **Stinespring dilation** `(Φ.StinespringSpace, Φ.stinespringRep,
Φ.stinespringOp)` in `Type (max u v)` for `Φ : A →CP (H →L[ℂ] H)`. -/
def stinespringDilation (Φ : A →CP (H →L[ℂ] H)) :
    CStarAlgebra.StinespringDilation.{max u v} Φ.toLinearMap where
  Space := Φ.StinespringSpace
  rep := Φ.stinespringRep
  op := (PaperLib.Analysis.CStarAlgebra.stinespringOp Φ)
  compress_eq := Φ.stinespringOp_adjoint_comp_stinespringRep_comp_stinespringOp

/-- Definitional field identities for the canonical dilation `Φ.stinespringDilation`. -/
theorem stinespringDilation_def (Φ : A →CP (H →L[ℂ] H)) :
    Φ.stinespringDilation.Space = Φ.StinespringSpace ∧
      Φ.stinespringDilation.rep = Φ.stinespringRep ∧
      Φ.stinespringDilation.op = (PaperLib.Analysis.CStarAlgebra.stinespringOp Φ) := ⟨rfl, rfl, rfl⟩

/-- The representation field of `Φ.stinespringDilation` is `Φ.stinespringRep`. -/
@[simp] theorem stinespringDilation_rep (Φ : A →CP (H →L[ℂ] H)) :
    Φ.stinespringDilation.rep = Φ.stinespringRep := rfl

/-- The compression operator field of `Φ.stinespringDilation` is `Φ.stinespringOp`. -/
@[simp] theorem stinespringDilation_op (Φ : A →CP (H →L[ℂ] H)) :
    Φ.stinespringDilation.op = (PaperLib.Analysis.CStarAlgebra.stinespringOp Φ) := rfl

/-- The tensor evaluation map of `Φ.stinespringDilation` coincides with `Φ.toStinespringSpace`. -/
@[simp] theorem evalTensor_stinespringDilation (Φ : A →CP (H →L[ℂ] H)) :
    Φ.stinespringDilation.evalTensor = Φ.toStinespringSpace :=
  TensorProduct.ext' (Φ.stinespringRep_apply_stinespringOp)

/-- `Φ.stinespringDilation` is minimal. -/
theorem isMinimal_stinespringDilation
    (Φ : A →CP (H →L[ℂ] H)) : Φ.stinespringDilation.IsMinimal :=
  Φ.stinespringDilation.isMinimal_iff_denseRange_evalTensor.mpr
    (Φ.evalTensor_stinespringDilation.symm ▸ Φ.denseRange_toStinespringSpace)

/-- Identity `V_Φ† ∘ V_Φ = Φ(1)`. -/
@[simp] theorem _root_.PaperLib.Analysis.CStarAlgebra.stinespringOp_adjoint_comp_self
    (Φ : A →CP (H →L[ℂ] H)) : (PaperLib.Analysis.CStarAlgebra.stinespringOp Φ).adjoint.comp
      (PaperLib.Analysis.CStarAlgebra.stinespringOp Φ) = Φ 1 :=
  Φ.stinespringDilation.op_adjoint_comp_self

/-- Squared norm `‖V_Φ‖ ^ 2 = ‖Φ 1‖`. -/
theorem _root_.PaperLib.Analysis.CStarAlgebra.norm_stinespringOp_sq (Φ : A →CP (H →L[ℂ] H)) :
    ‖(PaperLib.Analysis.CStarAlgebra.stinespringOp Φ)‖ ^ 2 = ‖Φ 1‖ :=
      Φ.stinespringDilation.norm_op_sq

/-- Squared norm `‖V_Φ‖ ^ 2 = ‖(PaperLib.Analysis.OperatorSpace.toContinuousLinearMap Φ)‖`. -/
theorem norm_stinespringOp_sq_eq_opNorm
    (Φ : A →CP (H →L[ℂ] H)) : ‖(PaperLib.Analysis.CStarAlgebra.stinespringOp Φ)‖ ^ 2
      = ‖(PaperLib.Analysis.OperatorSpace.toContinuousLinearMap Φ)‖ :=
  (PaperLib.Analysis.CStarAlgebra.norm_stinespringOp_sq
    Φ).trans (PaperLib.Analysis.OperatorSpace.norm_toContinuousLinearMap Φ).symm

/-- Norm `‖V_Φ‖ = √‖Φ 1‖`. -/
@[simp] theorem norm_stinespringOp (Φ : A →CP (H →L[ℂ] H)) :
    ‖(PaperLib.Analysis.CStarAlgebra.stinespringOp Φ)‖ = √‖Φ 1‖ :=
  (sq_eq_sq₀ (norm_nonneg (PaperLib.Analysis.CStarAlgebra.stinespringOp Φ))
    (Real.sqrt_nonneg ‖Φ 1‖)).mp
    ((PaperLib.Analysis.CStarAlgebra.norm_stinespringOp_sq Φ).trans (Real.sq_sqrt (norm_nonneg
      (Φ 1))).symm)

/-- `Φ.stinespringOp` is isometric iff `Φ 1 = 1`. -/
@[simp] theorem _root_.PaperLib.Analysis.CStarAlgebra.isometry_stinespringOp_iff
    (Φ : A →CP (H →L[ℂ] H)) : Isometry (PaperLib.Analysis.CStarAlgebra.stinespringOp Φ) ↔ Φ 1 = 1 :=
  Φ.stinespringDilation.isometry_op_iff

/-- Every minimal Stinespring dilation `D` of `Φ` is uniquely unitarily equivalent to
`Φ.stinespringDilation`. -/
theorem existsUnique_stinespring_intertwiner (Φ : A →CP (H →L[ℂ] H))
    {D : CStarAlgebra.StinespringDilation.{w} Φ.toLinearMap} (hD : D.IsMinimal) :
    ∃! U : Φ.StinespringSpace ≃ₗᵢ[ℂ] D.Space,
      (∀ ξ : H, U ((PaperLib.Analysis.CStarAlgebra.stinespringOp Φ) ξ) = D.op ξ) ∧
        ∀ (a : A) (η : Φ.StinespringSpace), U (Φ.stinespringRep a η) = D.rep a (U η) :=
  CStarAlgebra.StinespringDilation.existsUnique_minimal_intertwiner
    Φ.isMinimal_stinespringDilation hD

/-- **Stinespring Characterization of Complete Positivity**: `Ψ : A →ₗ[ℂ] (H →L[ℂ] H)` lifts to
`A →CP (H →L[ℂ] H)` iff it admits a Stinespring dilation in `Type (max u v)`. -/
theorem exists_completelyPositiveMap_iff_nonempty_stinespringDilation (Ψ : A →ₗ[ℂ] (H →L[ℂ] H)) :
    (∃ Φ : A →CP (H →L[ℂ] H), Φ.toLinearMap = Ψ) ↔
      Nonempty (CStarAlgebra.StinespringDilation.{max u v} Ψ) :=
  ⟨fun ⟨Φ, hΦ⟩ ↦ ⟨hΦ ▸ Φ.stinespringDilation⟩, fun ⟨D⟩ ↦ ⟨D.toCompletelyPositiveMap, rfl⟩⟩

/-- Range-invariance criterion for `Φ (star a * a) = star (Φ a) * Φ a`. -/
theorem map_star_mul_self_eq_iff_mem_range_stinespringOp (Φ : A →CP (H →L[ℂ] H)) (h1 : Φ 1 = 1)
    (a : A) : Φ (star a * a) = star (Φ a) * Φ a ↔
      ∀ ξ : H, Φ.stinespringRep a ((PaperLib.Analysis.CStarAlgebra.stinespringOp Φ) ξ) ∈ Set.range
        (PaperLib.Analysis.CStarAlgebra.stinespringOp Φ) :=
  Φ.stinespringDilation.map_star_mul_self_eq_iff_forall_mem_range h1 a

/-- Choi's left bimodule identity for unital `Φ`. -/
theorem map_mul_of_map_star_mul_self_eq
    (Φ : A →CP (H →L[ℂ] H)) (h1 : Φ 1 = 1) {a : A} (ha : Φ (star a * a) = star (Φ a) * Φ a)
    (b : A) : Φ (b * a) = Φ b * Φ a := Φ.stinespringDilation.map_mul_of_map_star_mul_self_eq h1 ha b

/-- Choi's right bimodule identity for unital `Φ`. -/
theorem map_mul_right_of_map_mul_star_self_eq
    (Φ : A →CP (H →L[ℂ] H)) (h1 : Φ 1 = 1) {a : A} (ha : Φ (a * star a) = Φ a * star (Φ a))
    (b : A) : Φ (a * b) = Φ a * Φ b :=
  Φ.stinespringDilation.map_mul_right_of_map_mul_star_self_eq h1 ha b

/-- Equivalence of `Φ (star a * a) = star (Φ a) * Φ a` and `∀ b, Φ (b * a) = Φ b * Φ a`. -/
theorem map_star_mul_self_eq_iff_forall_map_mul (Φ : A →CP (H →L[ℂ] H)) (h1 : Φ 1 = 1) (a : A) :
    Φ (star a * a) = star (Φ a) * Φ a ↔ ∀ b : A, Φ (b * a) = Φ b * Φ a :=
  ⟨fun ha ↦ Φ.map_mul_of_map_star_mul_self_eq h1 ha, fun h ↦ by rw [h (star a), Φ.map_star_eq a]⟩

/-- The **left multiplicative domain** `{a ∈ A | Φ (star a * a) = star (Φ a) * Φ a}` of unital `Φ`,
bundled as a `Subalgebra ℂ A`. -/
def multiplicativeDomain (Φ : A →CP (H →L[ℂ] H)) (h1 : Φ 1 = 1) : Subalgebra ℂ A where
  carrier := {a : A | Φ (star a * a) = star (Φ a) * Φ a}
  mul_mem' {a₁ a₂} ha₁ ha₂ := (Φ.map_star_mul_self_eq_iff_forall_map_mul h1 _).mpr fun b ↦ by
    rw [← mul_assoc, Φ.map_mul_of_map_star_mul_self_eq h1 ha₂ (b * a₁),
      Φ.map_mul_of_map_star_mul_self_eq h1 ha₁ b, mul_assoc,
      Φ.map_mul_of_map_star_mul_self_eq h1 ha₂ a₁]
  one_mem' := by change Φ (star 1 * 1) = star (Φ 1) * Φ 1; simp [h1]
  add_mem' {a₁ a₂} ha₁ ha₂ := (Φ.map_star_mul_self_eq_iff_forall_map_mul h1 _).mpr fun b ↦ by
    rw [mul_add, map_add, Φ.map_mul_of_map_star_mul_self_eq h1 ha₁ b,
      Φ.map_mul_of_map_star_mul_self_eq h1 ha₂ b, map_add, mul_add]
  zero_mem' := by change Φ (star 0 * 0) = star (Φ 0) * Φ 0; simp
  algebraMap_mem' c := by
    change Φ (star (algebraMap ℂ A c) * _) = _; simp [Algebra.algebraMap_eq_smul_one, h1]

/-- Underlying set of the left multiplicative domain `Φ.multiplicativeDomain h1`. -/
@[simp] theorem coe_multiplicativeDomain (Φ : A →CP (H →L[ℂ] H)) (h1 : Φ 1 = 1) :
    (Φ.multiplicativeDomain h1 : Set A) = {a : A | Φ (star a * a) = star (Φ a) * Φ a} := rfl

/-- Membership criterion for the left multiplicative domain `Φ.multiplicativeDomain h1`. -/
@[simp, grind =] theorem mem_multiplicativeDomain_iff (Φ : A →CP (H →L[ℂ] H)) (h1 : Φ 1 = 1)
    (a : A) : a ∈ Φ.multiplicativeDomain h1 ↔ Φ (star a * a) = star (Φ a) * Φ a := Iff.rfl

/-- Membership of `star a` in `Φ.multiplicativeDomain h1`. -/
theorem star_mem_multiplicativeDomain_iff (Φ : A →CP (H →L[ℂ] H)) (h1 : Φ 1 = 1) (a : A) :
    star a ∈ Φ.multiplicativeDomain h1 ↔ Φ (a * star a) = Φ a * star (Φ a) := by
  rw [mem_multiplicativeDomain_iff, star_star, Φ.map_star_eq a, star_star]

/-- The **two-sided $\star$-multiplicative domain** of unital `Φ`, bundled as a
`StarSubalgebra ℂ A`. -/
def starMultiplicativeDomain (Φ : A →CP (H →L[ℂ] H)) (h1 : Φ 1 = 1) : StarSubalgebra ℂ A where
  toSubalgebra :=
    { carrier := {a : A | Φ (star a * a) = star (Φ a) * Φ a ∧ Φ (a * star a) = Φ a * star (Φ a)}
      mul_mem' {a₁ a₂} h₁ h₂ := ⟨(Φ.multiplicativeDomain h1).mul_mem h₁.1 h₂.1,
        (Φ.star_mem_multiplicativeDomain_iff h1 _).mp <| star_mul a₁ a₂ ▸
          (Φ.multiplicativeDomain h1).mul_mem ((Φ.star_mem_multiplicativeDomain_iff h1 _).mpr h₂.2)
            ((Φ.star_mem_multiplicativeDomain_iff h1 _).mpr h₁.2)⟩
      one_mem' := ⟨(Φ.multiplicativeDomain h1).one_mem, by
        change Φ (1 * star 1) = Φ 1 * star (Φ 1); simp [h1]⟩
      add_mem' {a₁ a₂} h₁ h₂ := ⟨(Φ.multiplicativeDomain h1).add_mem h₁.1 h₂.1,
        (Φ.star_mem_multiplicativeDomain_iff h1 _).mp <| star_add a₁ a₂ ▸
          (Φ.multiplicativeDomain h1).add_mem ((Φ.star_mem_multiplicativeDomain_iff h1 _).mpr h₁.2)
            ((Φ.star_mem_multiplicativeDomain_iff h1 _).mpr h₂.2)⟩
      zero_mem' := ⟨(Φ.multiplicativeDomain h1).zero_mem, by
        change Φ (0 * star 0) = Φ 0 * star (Φ 0); simp⟩
      algebraMap_mem' c := ⟨(Φ.multiplicativeDomain h1).algebraMap_mem c,
        (Φ.star_mem_multiplicativeDomain_iff h1 _).mp <|
          by simpa [Algebra.algebraMap_eq_smul_one] using
            (Φ.multiplicativeDomain h1).algebraMap_mem (star c)⟩ }
  star_mem' {a} ha := ⟨by simpa [Φ.map_star_eq a] using ha.2, by simpa [Φ.map_star_eq a] using ha.1⟩

/-- Underlying set of the two-sided $\star$-multiplicative domain
`Φ.starMultiplicativeDomain h1`. -/
@[simp] theorem coe_starMultiplicativeDomain (Φ : A →CP (H →L[ℂ] H)) (h1 : Φ 1 = 1) :
    (Φ.starMultiplicativeDomain h1 : Set A) =
      {a : A | Φ (star a * a) = star (Φ a) * Φ a ∧ Φ (a * star a) = Φ a * star (Φ a)} := rfl

/-- Membership criterion for the two-sided $\star$-multiplicative domain
`Φ.starMultiplicativeDomain h1`. -/
@[simp, grind =] theorem mem_starMultiplicativeDomain_iff (Φ : A →CP (H →L[ℂ] H)) (h1 : Φ 1 = 1)
    (a : A) : a ∈ Φ.starMultiplicativeDomain h1 ↔
      Φ (star a * a) = star (Φ a) * Φ a ∧ Φ (a * star a) = Φ a * star (Φ a) := Iff.rfl

/-- **Stinespring $\star$-Homomorphism Rigidity** for `Φ.stinespringDilation`. -/
theorem stinespring_rigidity_tfae (Φ : A →CP (H →L[ℂ] H)) (h1 : Φ 1 = 1) : List.TFAE
    [∃ ψ : A →⋆ₐ[ℂ] (H →L[ℂ] H), ∀ a : A, Φ a = ψ a, ∀ a b : A, Φ (a * b) = Φ a * Φ b,
     ∀ a : A, Φ (star a * a) = star (Φ a) * Φ a,
     ∀ (a : A) (ξ : H), Φ.stinespringRep a ((PaperLib.Analysis.CStarAlgebra.stinespringOp Φ) ξ) ∈
       Set.range (PaperLib.Analysis.CStarAlgebra.stinespringOp Φ),
     Set.range (PaperLib.Analysis.CStarAlgebra.stinespringOp Φ) = Set.univ] :=
  Φ.stinespringDilation.rigidity_tfae Φ.isMinimal_stinespringDilation h1

/-- Unital `Φ : A →CP (H →L[ℂ] H)` is a $\star$-homomorphism iff
`Set.range Φ.stinespringOp = Set.univ`. -/
theorem exists_starAlgHom_iff_range_stinespringOp_eq_univ (Φ : A →CP (H →L[ℂ] H)) (h1 : Φ 1 = 1) :
    (∃ ψ
      : A
      →⋆ₐ[ℂ]
      (H →L[ℂ] H), ∀ a : A, Φ a = ψ a) ↔ Set.range (PaperLib.Analysis.CStarAlgebra.stinespringOp Φ)
      = Set.univ :=
  (Φ.stinespring_rigidity_tfae h1).out 1 5

/-- Unital `Φ : A →CP (H →L[ℂ] H)` is multiplicative iff `Set.range Φ.stinespringOp` is
`Φ.stinespringRep`-invariant. -/
theorem forall_map_mul_iff_mem_range_stinespringOp (Φ : A →CP (H →L[ℂ] H)) (h1 : Φ 1 = 1) :
    (∀ a b : A, Φ (a * b) = Φ a * Φ b) ↔
      ∀ (a : A) (ξ : H), Φ.stinespringRep a ((PaperLib.Analysis.CStarAlgebra.stinespringOp Φ) ξ) ∈
        Set.range (PaperLib.Analysis.CStarAlgebra.stinespringOp Φ) :=
  (Φ.stinespring_rigidity_tfae h1).out 2 4
end CanonicalDilation
end CompletelyPositiveMap

namespace CStarAlgebra
section Witnesses
private def euclideanDiagRep {n : ℕ} :
    (Fin n → ℂ) →⋆ₐ[ℂ] (EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) where
  toFun d := LinearMap.toContinuousLinearMap
    { toFun v := WithLp.toLp 2 (fun i : Fin n ↦ d i * v.ofLp i)
      map_add' _ _ := by ext i; simp [mul_add]
      map_smul' _ _ := by ext i; simp [mul_left_comm] }
  map_one' := by ext w i; simp
  map_mul' _ _ := by ext w i; simp [mul_assoc]
  map_zero' := by ext w i; simp
  map_add' _ _ := by ext w i; simp [add_mul]
  commutes' _ := by ext w i; simp [Algebra.algebraMap_eq_smul_one]
  map_star' d := by
    rw [ContinuousLinearMap.star_eq_adjoint]
    refine (ContinuousLinearMap.eq_adjoint_iff _ _).mpr fun u w ↦ ?_
    simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [mul_assoc, mul_comm, mul_left_comm]

private lemma euclideanDiagRep_ofLp_apply {n : ℕ} (d : Fin n → ℂ)
    (v : EuclideanSpace ℂ (Fin n)) (i : Fin n) : (euclideanDiagRep d v).ofLp i = d i * v.ofLp i :=
  rfl

private def prodIndicatorHom {n : ℕ} (sel : Fin n → Bool) : (ℂ × ℂ) →⋆ₐ[ℂ] (Fin n → ℂ) where
  toFun p i := if sel i then p.1 else p.2
  map_one' := by ext i; by_cases h : sel i <;> simp [h]
  map_mul' _ _ := by ext i; by_cases h : sel i <;> simp [h]
  map_zero' := by ext i; by_cases h : sel i <;> simp [h]
  map_add' _ _ := by ext i; by_cases h : sel i <;> simp [h]
  commutes' _ := by ext i; by_cases h : sel i <;> simp [h, Algebra.algebraMap_eq_smul_one]
  map_star' _ := by ext i; by_cases h : sel i <;> simp [h]

private lemma prodIndicatorHom_apply {n : ℕ} (sel : Fin n → Bool) (p : ℂ × ℂ)
    (i : Fin n) : prodIndicatorHom sel p i = if sel i then p.1 else p.2 := rfl

/-- Positive `[Nontrivial]` `Fin 2` witness: multiplicative unital CP map with minimal dilation. -/
theorem exists_minimal_unital_multiplicative_fin_two :
    ∃ (Φ : (ℂ × ℂ) →CP (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)))
      (D : StinespringDilation.{0} Φ.toLinearMap),
      Nontrivial D.Space ∧ Φ 1 = 1 ∧ D.IsMinimal ∧
        (∀ a b : ℂ × ℂ, Φ (a * b) = Φ a * Φ b) ∧ Set.range D.op = Set.univ := by
  let π := euclideanDiagRep.comp (prodIndicatorHom (fun i : Fin 2 ↦ i == 0))
  let id2 := ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin 2))
  let Φ := compressionCP π.toNonUnitalStarAlgHom id2
  let D : StinespringDilation.{0} Φ.toLinearMap := ⟨EuclideanSpace ℂ (Fin 2), π, id2, fun _ ↦ rfl⟩
  have hΦ : ∀ a : ℂ × ℂ, Φ a = π a := fun a ↦ by
    change id2.adjoint.comp ((π a).comp id2) = π a; simp [id2, ContinuousLinearMap.adjoint_id]
  have hmin : D.IsMinimal := by
    rw [StinespringDilation.isMinimal_iff, dense_iff_closure_eq]
    exact Set.eq_univ_of_univ_subset fun v _ ↦
      subset_closure (Submodule.subset_span ⟨1, v, by simp [D, id2]⟩)
  exact ⟨Φ, D, inferInstance, by rw [hΦ 1, map_one], hmin,
    fun a b ↦ by rw [hΦ, hΦ, hΦ, map_mul], Set.range_id⟩

/-- Negative `[Nontrivial]` `Fin 2` witness: non-minimal Stinespring dilation on `Fin 3`. -/
theorem exists_not_isMinimal_stinespringDilation_fin_two :
    ∃ (Φ : (ℂ × ℂ) →CP (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)))
      (D : StinespringDilation.{0} Φ.toLinearMap),
      Nontrivial D.Space ∧ Φ 1 = 1 ∧ ¬ D.IsMinimal := by
  let π := euclideanDiagRep.comp (prodIndicatorHom (fun i : Fin 3 ↦ i != 1))
  let V : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 3) :=
    LinearMap.toContinuousLinearMap
      { toFun v := WithLp.toLp 2 fun i ↦ if i = 0 then v.ofLp 0 else if i = 1 then v.ofLp 1 else 0
        map_add' _ _ := by ext i; fin_cases i <;> simp
        map_smul' _ _ := by ext i; fin_cases i <;> simp }
  have hV_iso : Isometry V := by
    rw [ContinuousLinearMap.isometry_iff_adjoint_comp_self]
    refine ContinuousLinearMap.ext fun w ↦ ext_inner_left ℂ fun v ↦ ?_
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right, one_apply_eq_self]
    simp [V, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three,
      Fin.sum_univ_two]
  let Φ := compressionCP π.toNonUnitalStarAlgHom V
  let D : StinespringDilation.{0} Φ.toLinearMap := ⟨EuclideanSpace ℂ (Fin 3), π, V, fun _ ↦ rfl⟩
  refine ⟨Φ, D, inferInstance, D.isometry_op_iff.mp hV_iso, fun hmin ↦ ?_⟩
  let proj2 : EuclideanSpace ℂ (Fin 3) →L[ℂ] ℂ := LinearMap.toContinuousLinearMap
    { toFun w := w.ofLp 2, map_add' _ _ := rfl, map_smul' _ _ := rfl }
  have hspan_le : (D.cyclicSubmodule : Set _) ⊆ (proj2.ker : Set (EuclideanSpace ℂ (Fin 3))) := by
    change D.cyclicSubmodule ≤ proj2.ker; rw [StinespringDilation.cyclicSubmodule_def,
      Submodule.span_le]; rintro _ ⟨p, v, rfl⟩; change ((π p) (V v)).ofLp 2 = 0
    simp [π, V, euclideanDiagRep_ofLp_apply, prodIndicatorHom_apply]
  let e2 : EuclideanSpace ℂ (Fin 3) := WithLp.toLp 2 (fun i : Fin 3 ↦ if i = 2 then 1 else 0)
  have he2 : proj2 e2 = 0 :=
    (hmin.closure_eq ▸ closure_minimal hspan_le proj2.isClosed_ker) (Set.mem_univ e2)
  exact one_ne_zero ((rfl : proj2 e2 = 1).symm.trans he2)

/-- Negative `[Nontrivial]` `Fin 2` witness: unital non-multiplicative CP map with
`Set.range Φ.stinespringOp ≠ Set.univ`. -/
theorem exists_unital_not_multiplicative_range_stinespringOp_ne_univ_fin_two :
    ∃ Φ : (ℂ × ℂ) →CP (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)),
      Φ 1 = 1 ∧ Isometry (PaperLib.Analysis.CStarAlgebra.stinespringOp Φ) ∧
        (∃ a
          b :
          ℂ × ℂ, Φ (a * b) ≠ Φ a * Φ b) ∧ Set.range (PaperLib.Analysis.CStarAlgebra.stinespringOp Φ)
          ≠ Set.univ := by
  let π := euclideanDiagRep.comp (prodIndicatorHom (fun i : Fin 3 ↦ i == 0))
  let s : ℂ := ((Real.sqrt 2)⁻¹ : ℝ)
  have hs_conj : starRingEnd ℂ s = s := Complex.conj_ofReal _
  have hs_sq : s * s = (2 : ℂ)⁻¹ := by
    rw [show s * s = (((Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ : ℝ) : ℂ) by simp [s],
      ← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; push_cast; rfl
  let V : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 3) :=
    LinearMap.toContinuousLinearMap
      { toFun v := WithLp.toLp 2 fun i ↦ if i = 0 ∨ i = 2 then s * v.ofLp 0 else v.ofLp 1
        map_add' _ _ := by ext i; fin_cases i <;> simp [mul_add]
        map_smul' _ _ := by ext i; fin_cases i <;> simp [mul_left_comm] }
  have hV_iso : Isometry V := by
    rw [ContinuousLinearMap.isometry_iff_adjoint_comp_self]
    refine ContinuousLinearMap.ext fun w ↦ ext_inner_left ℂ fun v ↦ ?_
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right, one_apply_eq_self]
    simp only [V, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three, Fin.sum_univ_two,
      Pi.star_apply, Fin.isValue, true_or, ↓reduceIte,
      show ¬((1 : Fin 3) = 0 ∨ (1 : Fin 3) = 2) by decide, or_true, RCLike.star_def, map_mul,
      hs_conj]
    linear_combination starRingEnd ℂ (v.ofLp 0) * w.ofLp 0 * (2 * hs_sq)
  let Φ := compressionCP π.toNonUnitalStarAlgHom V
  let D : StinespringDilation.{0} Φ.toLinearMap := ⟨EuclideanSpace ℂ (Fin 3), π, V, fun _ ↦ rfl⟩
  have h1 : Φ 1 = 1 := D.isometry_op_iff.mp hV_iso
  let e0 : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 fun i ↦ if i = 0 then 1 else 0
  have h10 : ⟪e0, Φ (1, 0) e0⟫_ℂ = (2 : ℂ)⁻¹ := by
    change ⟪e0, V.adjoint (π (1, 0) (V e0))⟫_ℂ = _; rw [ContinuousLinearMap.adjoint_inner_right]
    simp only [V, π, StarAlgHom.comp_apply, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
      AddHom.coe_mk, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three,
      Pi.star_apply, euclideanDiagRep_ofLp_apply, prodIndicatorHom_apply, e0, RCLike.star_def]
    norm_num; rw [hs_conj]; linear_combination hs_sq
  have h01_e0 : Φ (0, 1) e0 = (2 : ℂ)⁻¹ • e0 := by
    refine ext_inner_left ℂ fun u ↦ ?_
    change ⟪u, V.adjoint (π (0, 1) (V e0))⟫_ℂ = _
    rw [ContinuousLinearMap.adjoint_inner_right, inner_smul_right]
    simp only [V, π, StarAlgHom.comp_apply, LinearMap.coe_toContinuousLinearMap',
      LinearMap.coe_mk, AddHom.coe_mk, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
      Fin.sum_univ_three, Fin.sum_univ_two, Pi.star_apply, euclideanDiagRep_ofLp_apply,
      prodIndicatorHom_apply, e0, RCLike.star_def]
    norm_num; rw [hs_conj]; linear_combination starRingEnd ℂ (u.ofLp 0) * hs_sq
  have hnot_mul : ∃ a b : ℂ × ℂ, Φ (a * b) ≠ Φ a * Φ b := ⟨(1, 0), (0, 1), by
    rw [show ((1, 0) : ℂ × ℂ) * (0, 1) = 0 by ext <;> simp, map_zero]; intro hzero
    have happ := congrArg (fun T : _ →L[ℂ] _ ↦ ⟪e0, T e0⟫_ℂ) hzero.symm
    simp only [mul_apply_eq_comp, zero_apply, h01_e0, map_smul, inner_smul_right, h10,
      inner_zero_right] at happ; norm_num at happ⟩
  refine ⟨Φ, h1, (PaperLib.Analysis.CStarAlgebra.isometry_stinespringOp_iff Φ).mpr h1, hnot_mul,
    fun hrange ↦ ?_⟩
  obtain ⟨a, b, hab⟩ := hnot_mul
  obtain ⟨ψ, hψ⟩ := (Φ.exists_starAlgHom_iff_range_stinespringOp_eq_univ h1).mpr hrange
  exact hab (by rw [hψ (a * b), hψ a, hψ b, map_mul])

/-- Positive and negative `[Nontrivial]` `Fin 2` witnesses for `CStarAlgebra.IsStinespringDilation`
on `ℂ × ℂ` and `EuclideanSpace ℂ (Fin 2)`. -/
theorem exists_isStinespringDilation_and_not_isStinespringDilation_fin_two :
    ∃ (Φ : (ℂ × ℂ) →ₗ[ℂ] (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)))
      (π₁ π₂ : (ℂ × ℂ) →⋆ₐ[ℂ] (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)))
      (V : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)),
      IsStinespringDilation Φ π₁ V ∧ ¬ IsStinespringDilation Φ π₂ V := by
  let π₁ := euclideanDiagRep.comp (prodIndicatorHom (fun i : Fin 2 ↦ i == 0))
  let π₂ := euclideanDiagRep.comp (prodIndicatorHom (fun _ : Fin 2 ↦ true))
  let V := ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin 2))
  let Φ := compressionLinearMap π₁.toNonUnitalStarAlgHom V
  refine ⟨Φ, π₁, π₂, V, fun _ ↦ rfl, fun h ↦ ?_⟩
  let e1 : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 fun i ↦ if i = 1 then 1 else 0
  have h01 := congrArg (fun T : _ →L[ℂ] _ ↦ (T e1).ofLp 1) (h (1, 0))
  simp [Φ, V, π₁, π₂, e1, ContinuousLinearMap.adjoint_id, euclideanDiagRep_ofLp_apply,
    prodIndicatorHom_apply] at h01
end Witnesses
end CStarAlgebra
end
