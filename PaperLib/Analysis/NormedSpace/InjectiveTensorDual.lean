module

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import TauCeti.Analysis.Normed.Module.TensorProduct.IntegralBilinearForm

import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.Analysis.Normed.Module.Dual.LocalReflexivity

/-!
# Dual of Completed Injective Tensor Products with a Finite-Dimensional Factor

Let `E` and `F` be normed spaces over `𝕜`. The rank-one pairing `(φ, ψ) ↦ (x ⊗ₜ y ↦ φ x * ψ y)`
induces a contractive map `toDualCompletedInjectiveTensor` from `CompletedProjectiveTensor 𝕜
(StrongDual 𝕜 E) (StrongDual 𝕜 F)` to `StrongDual 𝕜 (CompletedInjectiveTensor 𝕜 E F)` for any
complete nontrivially normed field `𝕜`. Under `[RCLike 𝕜]` and `[FiniteDimensional 𝕜 F]`, without
completeness or finite-dimensionality of `E`, local reflexivity shows this map is a linear
isometric equivalence `dualInjectiveTensorEquiv` (Ryan, Theorem 5.3).

## Main declarations

* `PaperLib.CompletedProjectiveTensor.toDualCompletedInjectiveTensor`,
  `PaperLib.CompletedProjectiveTensor.norm_toDualCompletedInjectiveTensor_le`,
  `PaperLib.CompletedProjectiveTensor.toDualCompletedInjectiveTensor_coe_tmul`: canonical
  contraction `E* ⊗̂π F* →L[𝕜] (E ⊗̂ε F)*`, norm bound `≤ 1`, and pure-tensor action.
* `PaperLib.CompletedProjectiveTensor.norm_toDualCompletedInjectiveTensor`,
  `PaperLib.CompletedProjectiveTensor.surjective_toDualCompletedInjectiveTensor`,
  `PaperLib.CompletedProjectiveTensor.dualInjectiveTensorEquiv`,
  `PaperLib.CompletedProjectiveTensor.dualInjectiveTensorEquiv_def`,
  `PaperLib.CompletedProjectiveTensor.dualInjectiveTensorEquiv_coe_tmul`,
  `PaperLib.CompletedProjectiveTensor.norm_dualInjectiveTensorEquiv`: isometric equivalence
  `(E* ⊗̂π F*) ≃ₗᵢ[𝕜] (E ⊗̂ε F)*` when `[RCLike 𝕜]` and `[FiniteDimensional 𝕜 F]`.
* `PaperLib.CompletedProjectiveTensor.not_finiteDimensional_lp_one`,
  `PaperLib.CompletedProjectiveTensor.not_surjective_toDualCompletedInjectiveTensor_lp_one`:
  infinite-dimensionality of `ℓ¹` and sharpness of the finite-dimensionality hypothesis on `F`.

## References

* R. A. Ryan, *Introduction to Tensor Products of Banach Spaces*, Springer, 2002, Theorem 5.3.
* Stefano Ciaci, *On the transfinite symmetric strong diameter two property*, arXiv:2302.14414
  (2023) (source licensed under CC BY 4.0).
-/

public section

open scoped TensorProduct

open UniformSpace

namespace PaperLib.CompletedProjectiveTensor

open TauCeti (ProjectiveTensor CompletedInjectiveTensor InjectiveTensor IntegralBilinearForm)

/-! ### Canonical contraction into the dual of the completed injective tensor product -/

section Contraction

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]

variable (𝕜 E F) in
/-- Canonical contraction `E* ⊗̂π F* →L[𝕜] (E ⊗̂ε F)*` extending `φ ⊗ₜ ψ ↦ (x ⊗ₜ y ↦ φ x * ψ y)`. -/
noncomputable def toDualCompletedInjectiveTensor :
    TauCeti.CompletedProjectiveTensor 𝕜 (StrongDual 𝕜 E) (StrongDual 𝕜 F) →L[𝕜]
      StrongDual 𝕜 (CompletedInjectiveTensor 𝕜 E F) :=
  TauCeti.CompletedProjectiveTensor.liftIsometry 𝕜 (StrongDual 𝕜 E) (StrongDual 𝕜 F)
    (StrongDual 𝕜 (CompletedInjectiveTensor 𝕜 E F)) <|
    LinearMap.mkContinuous₂
      { toFun φ :=
          { toFun ψ :=
              (IntegralBilinearForm.liftIsometry 𝕜 E F
                (IntegralBilinearForm.smulRight φ ψ)).fromCompletion
            map_add' ψ₁ ψ₂ := CompletedInjectiveTensor.continuousLinearMap_ext fun x y ↦ by simp
            map_smul' c ψ := CompletedInjectiveTensor.continuousLinearMap_ext fun x y ↦ by
              simp [mul_left_comm] }
        map_add' φ₁ φ₂ := LinearMap.ext fun ψ ↦
          CompletedInjectiveTensor.continuousLinearMap_ext fun x y ↦ by simp [add_mul]
        map_smul' c φ := LinearMap.ext fun ψ ↦
          CompletedInjectiveTensor.continuousLinearMap_ext fun x y ↦ by simp [mul_assoc] }
      1 fun φ ψ ↦ by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, one_mul,
          ContinuousLinearMap.norm_fromCompletion, LinearIsometryEquiv.norm_map,
          IntegralBilinearForm.norm_smulRight]
        rfl

variable (𝕜 E F) in
/-- The canonical contraction into `(E ⊗̂ε F)*` has operator norm at most one. -/
theorem norm_toDualCompletedInjectiveTensor_le :
    ‖toDualCompletedInjectiveTensor 𝕜 E F‖ ≤ 1 := by
  let B := (TauCeti.CompletedProjectiveTensor.liftIsometry 𝕜 (StrongDual 𝕜 E) (StrongDual 𝕜 F)
    (StrongDual 𝕜 (CompletedInjectiveTensor 𝕜 E F))).symm (toDualCompletedInjectiveTensor 𝕜 E F)
  have hnorm : ‖toDualCompletedInjectiveTensor 𝕜 E F‖ = ‖B‖ := by simp [B]
  rw [hnorm]
  refine ContinuousLinearMap.opNorm_le_bound₂ _ zero_le_one fun φ ψ ↦ ?_
  have hB : B φ ψ = (IntegralBilinearForm.liftIsometry 𝕜 E F
      (IntegralBilinearForm.smulRight φ ψ)).fromCompletion :=
    CompletedInjectiveTensor.continuousLinearMap_ext fun x y ↦ by
      simp [B, toDualCompletedInjectiveTensor]
  rw [hB, ContinuousLinearMap.norm_fromCompletion, LinearIsometryEquiv.norm_map,
    IntegralBilinearForm.norm_smulRight, one_mul]

/-- On pure tensors, `toDualCompletedInjectiveTensor` evaluates `(φ ⊗ₜ ψ)` at `(x ⊗ₜ y)` as
`φ x * ψ y`. -/
@[simp]
theorem toDualCompletedInjectiveTensor_coe_tmul
    (φ : StrongDual 𝕜 E) (ψ : StrongDual 𝕜 F) (x : E) (y : F) :
    toDualCompletedInjectiveTensor 𝕜 E F
        (⟨φ ⊗ₜ ψ⟩ : ProjectiveTensor 𝕜 (StrongDual 𝕜 E) (StrongDual 𝕜 F))
        (⟨x ⊗ₜ y⟩ : InjectiveTensor 𝕜 E F) = φ x * ψ y := by
  simp [toDualCompletedInjectiveTensor]

end Contraction

/-! ### Isometric equivalence when the right factor is finite-dimensional -/

section DualEquiv

variable {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [FiniteDimensional 𝕜 F]

private lemma strongDual_sum_coord {n : ℕ} (b : Module.Basis (Fin n) 𝕜 F) (g : StrongDual 𝕜 F) :
    (∑ i, g (b i) • LinearMap.toContinuousLinearMap (b.coord i)) = g := by
  ext y
  simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply,
    LinearMap.coe_toContinuousLinearMap', Module.Basis.coord_apply, smul_eq_mul]
  calc ∑ i, g (b i) * b.repr y i
      = ∑ i, b.repr y i * g (b i) := Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    _ = g (∑ i, b.repr y i • b i) := by rw [map_sum]; simp [smul_eq_mul]
    _ = g y := by rw [b.sum_repr]

private lemma exists_sum_tmul_basis {n : ℕ} (b : Module.Basis (Fin n) 𝕜 F)
    (u : StrongDual 𝕜 E ⊗[𝕜] StrongDual 𝕜 F) :
    ∃ φ : Fin n → StrongDual 𝕜 E,
      u = ∑ i, φ i ⊗ₜ[𝕜] LinearMap.toContinuousLinearMap (b.coord i) := by
  induction u using TensorProduct.inductionOn with
  | tmul ψ g =>
    refine ⟨fun i ↦ g (b i) • ψ, ?_⟩
    conv_lhs => rw [← strongDual_sum_coord b g]
    simp [TensorProduct.tmul_sum, TensorProduct.smul_tmul]
  | add u₁ u₂ hu₁ hu₂ =>
    obtain ⟨φ₁, rfl⟩ := hu₁
    obtain ⟨φ₂, rfl⟩ := hu₂
    exact ⟨φ₁ + φ₂, by simp [TensorProduct.add_tmul, Finset.sum_add_distrib]⟩

private lemma norm_projectiveTensor_le_mul_toDual
    (u₀ : ProjectiveTensor 𝕜 (StrongDual 𝕜 E) (StrongDual 𝕜 F)) {ε : ℝ} (hε : 0 < ε) :
    ‖u₀‖ ≤ (1 + ε) * ‖toDualCompletedInjectiveTensor 𝕜 E F u₀‖ := by
  let b := Module.finBasis 𝕜 F
  let bDual : Fin (Module.finrank 𝕜 F) → StrongDual 𝕜 F :=
    fun i ↦ LinearMap.toContinuousLinearMap (b.coord i)
  obtain ⟨φ, hu₀⟩ := exists_sum_tmul_basis b u₀.toTensorProduct
  have hu₀_sum : u₀ =
      ∑ i, (⟨φ i ⊗ₜ bDual i⟩ : ProjectiveTensor 𝕜 (StrongDual 𝕜 E) (StrongDual 𝕜 F)) :=
    (ProjectiveTensor.linearEquiv 𝕜 _ _).injective <| by
      rw [map_sum]; simpa [bDual] using hu₀
  obtain ⟨L, hLnorm, hLu₀⟩ := exists_dual_vector'' 𝕜 u₀
  let B := (ProjectiveTensor.liftIsometry 𝕜 (StrongDual 𝕜 E) (StrongDual 𝕜 F) 𝕜).symm L
  have hBnorm : ‖B‖ ≤ 1 := by simpa [B] using hLnorm
  let W : Submodule 𝕜 (StrongDual 𝕜 (StrongDual 𝕜 E)) := LinearMap.range B.flip.toLinearMap
  have : FiniteDimensional 𝕜 W := Module.Finite.range B.flip.toLinearMap
  let G : Submodule 𝕜 (StrongDual 𝕜 E) := Submodule.span 𝕜 (Set.range φ)
  have : FiniteDimensional 𝕜 G := FiniteDimensional.span_of_finite 𝕜 (Set.finite_range φ)
  obtain ⟨S, hSnorm, hSG, -⟩ :=
    LinearIsometry.exists_continuousLinearMap_of_doubleDual W.subtypeₗᵢ G hε
  let BflipW : StrongDual 𝕜 F →L[𝕜] W :=
    B.flip.codRestrict W fun ψ ↦ LinearMap.mem_range_self B.flip.toLinearMap ψ
  let T : StrongDual 𝕜 F →L[𝕜] E := S.comp BflipW
  have hTnorm : ∀ ψ : StrongDual 𝕜 F, ‖T ψ‖ ≤ (1 + ε) * ‖ψ‖ := fun ψ ↦ by
    have hBψ : ‖BflipW ψ‖ ≤ ‖ψ‖ :=
      (B.flip.le_opNorm ψ).trans <|
        (mul_le_mul_of_nonneg_right (by simpa [ContinuousLinearMap.opNorm_flip] using hBnorm)
          (norm_nonneg _)).trans_eq (one_mul _)
    exact (hSnorm (BflipW ψ)).2.trans (mul_le_mul_of_nonneg_left hBψ (by positivity))
  have hTG : ∀ i, φ i (T (bDual i)) = B (φ i) (bDual i) := fun i ↦ by
    have h1 := hSG (BflipW (bDual i)) (φ i) (Submodule.subset_span ⟨i, rfl⟩)
    rw [Submodule.coe_subtypeₗᵢ, Submodule.coe_subtype] at h1
    change φ i (T (bDual i)) =
      (B.flip.codRestrict W (fun ψ ↦ LinearMap.mem_range_self B.flip.toLinearMap ψ) (bDual i) :
        StrongDual 𝕜 (StrongDual 𝕜 E)) (φ i) at h1
    rw [h1, ContinuousLinearMap.coe_codRestrict_apply, ContinuousLinearMap.flip_apply]
  let v : InjectiveTensor 𝕜 E F := ⟨∑ i, T (bDual i) ⊗ₜ[𝕜] b i⟩
  have hvnorm : ‖v‖ ≤ 1 + ε := by
    rw [InjectiveTensor.norm_def,
      TensorProduct.injectiveSeminorm_le_iff_forall_norm_le_one (by positivity)]
    intro f g hf hg
    have hfg : g (TensorProduct.contractStrongDual 𝕜 E F v.toTensorProduct f) = f (T g) := by
      calc g (TensorProduct.contractStrongDual 𝕜 E F (∑ i, T (bDual i) ⊗ₜ[𝕜] b i) f)
          = g (∑ i, f (T (bDual i)) • b i) := by simp [map_sum]
        _ = ∑ i, g (b i) * f (T (bDual i)) := by simp [map_sum, smul_eq_mul, mul_comm]
        _ = f (T (∑ i, g (b i) • bDual i)) := by simp [map_sum, smul_eq_mul]
        _ = f (T g) := by rw [strongDual_sum_coord b g]
    rw [hfg]
    calc ‖f (T g)‖ ≤ ‖f‖ * ‖T g‖ := f.le_opNorm _
      _ ≤ 1 * ((1 + ε) * 1) := by
          gcongr; exact (hTnorm g).trans (mul_le_mul_of_nonneg_left hg (by positivity))
      _ = 1 + ε := by ring
  have heval : toDualCompletedInjectiveTensor 𝕜 E F u₀ v = (‖u₀‖ : 𝕜) := by
    have hv0 : v = ∑ j, (⟨T (bDual j) ⊗ₜ[𝕜] b j⟩ : InjectiveTensor 𝕜 E F) :=
      (InjectiveTensor.linearEquiv 𝕜 _ _).injective <| by rw [map_sum]; simp [v]
    let toComplI : InjectiveTensor 𝕜 E F →L[𝕜] CompletedInjectiveTensor 𝕜 E F :=
      Completion.toComplL
    let toComplP : ProjectiveTensor 𝕜 (StrongDual 𝕜 E) (StrongDual 𝕜 F) →L[𝕜]
        TauCeti.CompletedProjectiveTensor 𝕜 (StrongDual 𝕜 E) (StrongDual 𝕜 F) :=
      Completion.toComplL
    have hv_sum : (v : CompletedInjectiveTensor 𝕜 E F) =
        ∑ j, ((⟨T (bDual j) ⊗ₜ b j⟩ : InjectiveTensor 𝕜 E F) :
          CompletedInjectiveTensor 𝕜 E F) := by
      simpa [toComplI, ← hv0] using map_sum toComplI
        (fun j ↦ (⟨T (bDual j) ⊗ₜ[𝕜] b j⟩ : InjectiveTensor 𝕜 E F)) Finset.univ
    have hu_sum : (u₀ : TauCeti.CompletedProjectiveTensor 𝕜 (StrongDual 𝕜 E) (StrongDual 𝕜 F)) =
        ∑ i, ((⟨φ i ⊗ₜ bDual i⟩ : ProjectiveTensor 𝕜 (StrongDual 𝕜 E) (StrongDual 𝕜 F)) :
          TauCeti.CompletedProjectiveTensor 𝕜 (StrongDual 𝕜 E) (StrongDual 𝕜 F)) := by
      simpa [toComplP, ← hu₀_sum] using map_sum toComplP
        (fun i ↦ (⟨φ i ⊗ₜ bDual i⟩ : ProjectiveTensor 𝕜 (StrongDual 𝕜 E) (StrongDual 𝕜 F)))
        Finset.univ
    rw [hu_sum, map_sum, FunLike.coe_sum, Finset.sum_apply, hv_sum]
    simp only [map_sum, toDualCompletedInjectiveTensor_coe_tmul]
    have hinner : ∀ i, (∑ j, φ i (T (bDual j)) * bDual i (b j)) = φ i (T (bDual i)) := fun i ↦ by
      rw [Finset.sum_eq_single i] <;> simp +contextual [bDual]
    simp_rw [hinner, hTG]
    have hB_sum : ∑ i, B (φ i) (bDual i) = L u₀ := by
      rw [hu₀_sum, map_sum]; exact Finset.sum_congr rfl fun i _ ↦ by simp [B]
    rw [hB_sum, hLu₀]
  calc ‖u₀‖ = ‖(‖u₀‖ : 𝕜)‖ := by rw [RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg u₀)]
    _ = ‖toDualCompletedInjectiveTensor 𝕜 E F u₀ v‖ := by rw [heval]
    _ ≤ ‖toDualCompletedInjectiveTensor 𝕜 E F u₀‖ *
          ‖(v : CompletedInjectiveTensor 𝕜 E F)‖ :=
        (toDualCompletedInjectiveTensor 𝕜 E F u₀).le_opNorm _
    _ = ‖toDualCompletedInjectiveTensor 𝕜 E F u₀‖ * ‖v‖ := by rw [Completion.norm_coe]
    _ ≤ (1 + ε) * ‖toDualCompletedInjectiveTensor 𝕜 E F u₀‖ :=
        (mul_le_mul_of_nonneg_left hvnorm (norm_nonneg _)).trans_eq (mul_comm _ _)

/-- When `F` is finite-dimensional over `𝕜`, `toDualCompletedInjectiveTensor 𝕜 E F` is an
isometry. -/
theorem norm_toDualCompletedInjectiveTensor
    (u : TauCeti.CompletedProjectiveTensor 𝕜 (StrongDual 𝕜 E) (StrongDual 𝕜 F)) :
    ‖toDualCompletedInjectiveTensor 𝕜 E F u‖ = ‖u‖ := by
  induction u using Completion.induction_on with
  | hp => exact isClosed_eq (toDualCompletedInjectiveTensor 𝕜 E F).continuous.norm continuous_norm
  | ih u₀ =>
    refine le_antisymm ?_ ?_
    · exact ((toDualCompletedInjectiveTensor 𝕜 E F).le_opNorm _).trans <|
        (mul_le_mul_of_nonneg_right (norm_toDualCompletedInjectiveTensor_le 𝕜 E F)
          (norm_nonneg _)).trans_eq (one_mul _)
    · rw [Completion.norm_coe]
      rcases (norm_nonneg (toDualCompletedInjectiveTensor 𝕜 E F u₀)).eq_or_lt with h0 | hpos
      · simpa [← h0] using norm_projectiveTensor_le_mul_toDual u₀ one_pos
      · refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
        have h := norm_projectiveTensor_le_mul_toDual u₀ (div_pos hδ hpos)
        calc ‖u₀‖ ≤ (1 + δ / ‖toDualCompletedInjectiveTensor 𝕜 E F u₀‖) *
              ‖toDualCompletedInjectiveTensor 𝕜 E F u₀‖ := h
          _ = ‖toDualCompletedInjectiveTensor 𝕜 E F u₀‖ + δ := by
              rw [add_mul, one_mul, div_mul_cancel₀ _ hpos.ne']

/-- When `F` is finite-dimensional over `𝕜`, `toDualCompletedInjectiveTensor 𝕜 E F` is
surjective. -/
theorem surjective_toDualCompletedInjectiveTensor :
    Function.Surjective (toDualCompletedInjectiveTensor 𝕜 E F) := by
  intro Λ
  let b := Module.finBasis 𝕜 F
  let bDual : Fin (Module.finrank 𝕜 F) → StrongDual 𝕜 F :=
    fun i ↦ LinearMap.toContinuousLinearMap (b.coord i)
  let slice (i : Fin (Module.finrank 𝕜 F)) : E →L[𝕜] CompletedInjectiveTensor 𝕜 E F :=
    Completion.toComplL.comp <| LinearMap.mkContinuous
      ({ toFun x := ⟨x ⊗ₜ b i⟩
         map_add' x₁ x₂ := by simp [TensorProduct.add_tmul]
         map_smul' c x := by simp [← TensorProduct.smul_tmul'] } :
        E →ₗ[𝕜] InjectiveTensor 𝕜 E F)
      ‖b i‖ fun x ↦ by simp [mul_comm]
  let ψ (i : Fin (Module.finrank 𝕜 F)) : StrongDual 𝕜 E := Λ.comp (slice i)
  refine ⟨∑ i, (⟨ψ i ⊗ₜ bDual i⟩ : ProjectiveTensor 𝕜 (StrongDual 𝕜 E) (StrongDual 𝕜 F)), ?_⟩
  apply CompletedInjectiveTensor.continuousLinearMap_ext
  intro x y
  simp only [map_sum, FunLike.coe_sum, Finset.sum_apply, toDualCompletedInjectiveTensor_coe_tmul]
  have hy : ∑ i, bDual i y • b i = y := b.sum_repr y
  have h1 : (∑ i, ψ i x * bDual i y) = ∑ i, Λ (bDual i y • ((⟨x ⊗ₜ b i⟩ :
      InjectiveTensor 𝕜 E F) : CompletedInjectiveTensor 𝕜 E F)) :=
    Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]; rfl
  rw [h1, ← map_sum]
  congr 1
  have hsum : (∑ i, bDual i y • (⟨x ⊗ₜ b i⟩ : InjectiveTensor 𝕜 E F)) = ⟨x ⊗ₜ y⟩ :=
    (InjectiveTensor.linearEquiv 𝕜 _ _).injective <| by
      rw [map_sum]; simp [← TensorProduct.tmul_smul, ← TensorProduct.tmul_sum, hy]
  let toComplI : InjectiveTensor 𝕜 E F →L[𝕜] CompletedInjectiveTensor 𝕜 E F := Completion.toComplL
  calc ∑ i, bDual i y • ((⟨x ⊗ₜ b i⟩ : InjectiveTensor 𝕜 E F) : CompletedInjectiveTensor 𝕜 E F)
      = ∑ i, toComplI (bDual i y • (⟨x ⊗ₜ b i⟩ : InjectiveTensor 𝕜 E F)) :=
        Finset.sum_congr rfl fun i _ ↦ by rw [map_smul]; rfl
    _ = toComplI (∑ i, bDual i y • (⟨x ⊗ₜ b i⟩ : InjectiveTensor 𝕜 E F)) :=
        (map_sum toComplI _ _).symm
    _ = (⟨x ⊗ₜ y⟩ : InjectiveTensor 𝕜 E F) := by rw [hsum]; rfl

variable (𝕜 E F) in
/-- **Ryan's duality theorem**: for normed spaces `E` and `F` over `𝕜` (`ℝ` or `ℂ`) with `F`
finite-dimensional (without completeness or finite-dimensionality of `E`), the canonical
contraction is a linear isometric equivalence `E* ⊗̂π F* ≃ₗᵢ[𝕜] (E ⊗̂ε F)*`. -/
@[expose] noncomputable def dualInjectiveTensorEquiv :
    TauCeti.CompletedProjectiveTensor 𝕜 (StrongDual 𝕜 E) (StrongDual 𝕜 F) ≃ₗᵢ[𝕜]
      StrongDual 𝕜 (CompletedInjectiveTensor 𝕜 E F) :=
  LinearIsometryEquiv.ofSurjective
    { toLinearMap := (toDualCompletedInjectiveTensor 𝕜 E F).toLinearMap
      norm_map' := norm_toDualCompletedInjectiveTensor }
    surjective_toDualCompletedInjectiveTensor

/-- `dualInjectiveTensorEquiv` agrees pointwise with `toDualCompletedInjectiveTensor`. -/
theorem dualInjectiveTensorEquiv_def
    (u : TauCeti.CompletedProjectiveTensor 𝕜 (StrongDual 𝕜 E) (StrongDual 𝕜 F)) :
    dualInjectiveTensorEquiv 𝕜 E F u = toDualCompletedInjectiveTensor 𝕜 E F u := rfl

/-- On pure tensors, `dualInjectiveTensorEquiv` evaluates `(φ ⊗ₜ ψ)` at `(x ⊗ₜ y)` as
`φ x * ψ y`. -/
@[simp]
theorem dualInjectiveTensorEquiv_coe_tmul
    (φ : StrongDual 𝕜 E) (ψ : StrongDual 𝕜 F) (x : E) (y : F) :
    dualInjectiveTensorEquiv 𝕜 E F
        (⟨φ ⊗ₜ ψ⟩ : ProjectiveTensor 𝕜 (StrongDual 𝕜 E) (StrongDual 𝕜 F))
        (⟨x ⊗ₜ y⟩ : InjectiveTensor 𝕜 E F) = φ x * ψ y := by
  rw [dualInjectiveTensorEquiv_def, toDualCompletedInjectiveTensor_coe_tmul]

/-- `dualInjectiveTensorEquiv` preserves norms. -/
theorem norm_dualInjectiveTensorEquiv
    (u : TauCeti.CompletedProjectiveTensor 𝕜 (StrongDual 𝕜 E) (StrongDual 𝕜 F)) :
    ‖dualInjectiveTensorEquiv 𝕜 E F u‖ = ‖u‖ :=
  (dualInjectiveTensorEquiv 𝕜 E F).norm_map u

end DualEquiv

/-! ### Sharpness of the finite-dimensionality hypothesis -/

section Sharpness

/-- The real sequence space `lp (fun _ : ℕ ↦ ℝ) 1` is not finite-dimensional. -/
theorem not_finiteDimensional_lp_one : ¬ FiniteDimensional ℝ (lp (fun _ : ℕ ↦ ℝ) 1) := by
  intro hfin
  let n := Module.finrank ℝ (lp (fun _ : ℕ ↦ ℝ) 1) + 1
  have hli : LinearIndependent ℝ
      (fun i : Fin n ↦ lp.single (E := fun _ : ℕ ↦ ℝ) 1 (i : ℕ) (1 : ℝ)) :=
    (lp.linearIndependent_single_one (ι := ℕ) (𝕜 := ℝ) (p := 1)).comp Fin.val Fin.val_injective
  have hle := hli.fintype_card_le_finrank
  rw [Fintype.card_fin] at hle
  omega

private lemma rademacher_sign_orthog (N : ℕ) (i j : Fin N) :
    (∑ σ : Fin N → Bool, (if σ i then (1 : ℝ) else -1) * (if σ j then 1 else -1)) =
      if i = j then (2 : ℝ) ^ N else 0 := by
  by_cases hij : i = j
  · subst hij
    have hsq : ∀ σ : Fin N → Bool,
        (if σ i then (1 : ℝ) else -1) * (if σ i then 1 else -1) = 1 := fun σ ↦ by
      cases σ i <;> norm_num
    simp [hsq]
  · simp only [hij, ↓reduceIte]
    let flip : (Fin N → Bool) → (Fin N → Bool) := fun σ ↦ Function.update σ i (!(σ i))
    have hinv : Function.Involutive flip := fun σ ↦ by
      ext k; by_cases hk : k = i <;> simp [flip, hk]
    have hsum_flip := Fintype.sum_bijective flip hinv.bijective
      (fun σ ↦ (if flip σ i then (1 : ℝ) else -1) * (if flip σ j then 1 else -1))
      (fun σ ↦ (if σ i then (1 : ℝ) else -1) * (if σ j then 1 else -1)) fun _ ↦ rfl
    have hneg : ∀ σ : Fin N → Bool,
        (if flip σ i then (1 : ℝ) else -1) * (if flip σ j then 1 else -1) =
          -((if σ i then (1 : ℝ) else -1) * (if σ j then 1 else -1)) := fun σ ↦ by
      simp only [flip, Function.update_self, Function.update_of_ne (Ne.symm hij)]
      cases σ i <;> cases σ j <;> norm_num
    simp_rw [hneg, Finset.sum_neg_distrib] at hsum_flip; linarith

private lemma lp_one_mul_summable (x y : lp (fun _ : ℕ ↦ ℝ) 1) :
    Summable fun n : ℕ ↦ x n * y n :=
  Summable.of_norm_bounded ((lp.hasSum_norm_one y).summable.mul_left ‖x‖) fun n ↦
    (norm_mul (x n) (y n)).trans_le <|
      mul_le_mul_of_nonneg_right (lp.norm_apply_le_norm (by norm_num) x n) (norm_nonneg _)

private noncomputable def lpOneDiagBil :
    lp (fun _ : ℕ ↦ ℝ) 1 →ₗ[ℝ] lp (fun _ : ℕ ↦ ℝ) 1 →ₗ[ℝ] ℝ where
  toFun x :=
    { toFun y := ∑' n : ℕ, x n * y n
      map_add' y₁ y₂ := by
        simpa [mul_add] using (lp_one_mul_summable x y₁).tsum_add (lp_one_mul_summable x y₂)
      map_smul' c y := by
        have h : (fun n : ℕ ↦ x n * (c • y) n) = fun n ↦ c * (x n * y n) := by ext n; simp; ring
        rw [RingHom.id_apply, tsum_congr (congrFun h)]
        exact (lp_one_mul_summable x y).tsum_mul_left c }
  map_add' x₁ x₂ := by
    ext y; simpa [add_mul] using (lp_one_mul_summable x₁ y).tsum_add (lp_one_mul_summable x₂ y)
  map_smul' c x := by
    ext y
    have h : (fun n : ℕ ↦ (c • x) n * y n) = fun n ↦ c * (x n * y n) := by ext n; simp; ring
    rw [RingHom.id_apply, LinearMap.smul_apply, smul_eq_mul, LinearMap.coe_mk, AddHom.coe_mk,
      tsum_congr (congrFun h)]
    exact (lp_one_mul_summable x y).tsum_mul_left c

private lemma lpOneDiagBil_bound (u : lp (fun _ : ℕ ↦ ℝ) 1 ⊗[ℝ] lp (fun _ : ℕ ↦ ℝ) 1) :
    ‖TensorProduct.lift lpOneDiagBil u‖ ≤
      TensorProduct.injectiveSeminorm ℝ (lp (fun _ : ℕ ↦ ℝ) 1) (lp (fun _ : ℕ ↦ ℝ) 1) u := by
  let S_bil (N : ℕ) : lp (fun _ : ℕ ↦ ℝ) 1 →ₗ[ℝ] lp (fun _ : ℕ ↦ ℝ) 1 →ₗ[ℝ] ℝ :=
    { toFun x :=
        { toFun y := ∑ n : Fin N, x n * y n
          map_add' y₁ y₂ := by simp [mul_add, Finset.sum_add_distrib]
          map_smul' c y := by simp [Finset.mul_sum, mul_left_comm] }
      map_add' x₁ x₂ := by ext y; simp [add_mul, Finset.sum_add_distrib]
      map_smul' c x := by ext y; simp [Finset.mul_sum, mul_assoc] }
  let S (N : ℕ) := TensorProduct.lift (S_bil N)
  have hS_tendsto :
      Filter.Tendsto (fun N ↦ S N u) Filter.atTop (nhds (TensorProduct.lift lpOneDiagBil u)) := by
    induction u using TensorProduct.inductionOn with
    | tmul x y =>
      have hhas : HasSum (fun n : ℕ ↦ x n * y n) (TensorProduct.lift lpOneDiagBil (x ⊗ₜ y)) := by
        simpa [lpOneDiagBil] using (lp_one_mul_summable x y).hasSum
      have hfn : (fun N ↦ S N (x ⊗ₜ y)) = fun N ↦ ∑ n ∈ Finset.range N, x n * y n :=
        funext fun N ↦ by simpa [S, S_bil] using Fin.sum_univ_eq_sum_range (fun n ↦ x n * y n) N
      simpa [hfn] using hhas.tendsto_sum_nat
    | add u₁ u₂ hu₁ hu₂ => simpa using hu₁.add hu₂
  have hS_bound : ∀ N, ‖S N u‖ ≤ TensorProduct.injectiveSeminorm ℝ
      (lp (fun _ : ℕ ↦ ℝ) 1) (lp (fun _ : ℕ ↦ ℝ) 1) u := fun N ↦ by
    let s : Bool → ℝ := fun b ↦ if b then 1 else -1
    let f (σ : Fin N → Bool) : StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 1) :=
      ∑ n : Fin N, s (σ n) • lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 1 n
    have hf_norm : ∀ σ, ‖f σ‖ ≤ 1 := fun σ ↦
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
        rw [one_mul, FunLike.coe_sum, Finset.sum_apply]
        calc ‖∑ n : Fin N, (s (σ n) • lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 1 n) x‖
            ≤ ∑ n : Fin N, ‖(s (σ n) • lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 1 n) x‖ := norm_sum_le _ _
          _ = ∑ n : Fin N, ‖x n‖ := Finset.sum_congr rfl fun n _ ↦ by
              have hs : |s (σ n)| = 1 := by cases σ n <;> norm_num [s]
              simp [hs, Real.norm_eq_abs]
          _ = ∑ n ∈ Finset.range N, ‖x n‖ := Fin.sum_univ_eq_sum_range (fun n ↦ ‖x n‖) N
          _ ≤ ∑' n : ℕ, ‖x n‖ :=
              (lp.hasSum_norm_one x).summable.sum_le_tsum _ fun _ _ ↦ norm_nonneg _
          _ = ‖x‖ := (lp.hasSum_norm_one x).tsum_eq
    have hsum_eq : ∀ w : lp (fun _ : ℕ ↦ ℝ) 1 ⊗[ℝ] lp (fun _ : ℕ ↦ ℝ) 1,
        (∑ σ : Fin N → Bool, f σ (TensorProduct.contractStrongDual ℝ _ _ w (f σ))) =
          (2 : ℝ) ^ N * S N w := fun w ↦ by
      induction w using TensorProduct.inductionOn with
      | tmul x y =>
        simp only [TensorProduct.contractStrongDual_tmul, map_smul, smul_eq_mul, S, S_bil,
          TensorProduct.lift.tmul, LinearMap.coe_mk, AddHom.coe_mk]
        have hrow : ∀ σ : Fin N → Bool, f σ x * f σ y =
            ∑ i : Fin N, ∑ j : Fin N, (x i * y j) * (s (σ i) * s (σ j)) := fun σ ↦ by
          simp only [f, FunLike.coe_sum, Finset.sum_apply, smul_apply, lp.evalCLM_apply,
            smul_eq_mul]
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
        simp_rw [hrow]; rw [Finset.sum_comm]
        calc ∑ i : Fin N, ∑ σ : Fin N → Bool, ∑ j : Fin N, (x i * y j) * (s (σ i) * s (σ j))
            = ∑ i : Fin N, ∑ j : Fin N,
                (x i * y j) * ∑ σ : Fin N → Bool, s (σ i) * s (σ j) :=
              Finset.sum_congr rfl fun i _ ↦ by
                rw [Finset.sum_comm]
                exact Finset.sum_congr rfl fun j _ ↦ (Finset.mul_sum _ _ _).symm
          _ = ∑ i : Fin N, ∑ j : Fin N, (x i * y j) * (if i = j then (2 : ℝ) ^ N else 0) :=
              Finset.sum_congr rfl fun i _ ↦
                Finset.sum_congr rfl fun j _ ↦ by rw [rademacher_sign_orthog]
          _ = (2 : ℝ) ^ N * ∑ i : Fin N, x i * y i := by simp [Finset.mul_sum, mul_comm]
      | add w₁ w₂ hw₁ hw₂ => simp [hw₁, hw₂, Finset.sum_add_distrib, mul_add]
    have h2 : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
    refine le_of_mul_le_mul_left ?_ h2
    calc (2 : ℝ) ^ N * ‖S N u‖
        = ‖(2 : ℝ) ^ N * S N u‖ := by rw [norm_mul, Real.norm_of_nonneg h2.le]
      _ = ‖∑ σ : Fin N → Bool, f σ (TensorProduct.contractStrongDual ℝ _ _ u (f σ))‖ := by
          rw [← hsum_eq u]
      _ ≤ ∑ σ : Fin N → Bool, ‖f σ (TensorProduct.contractStrongDual ℝ _ _ u (f σ))‖ :=
          norm_sum_le _ _
      _ ≤ (2 : ℝ) ^ N * TensorProduct.injectiveSeminorm ℝ _ _ u := by
          simpa using Finset.sum_le_sum fun σ (_ : σ ∈ Finset.univ) ↦
            (TensorProduct.injectiveSeminorm_le_iff_forall_norm_le_one (apply_nonneg _ u)).1
              le_rfl (f σ) (f σ) (hf_norm σ) (hf_norm σ)
  exact le_of_tendsto hS_tendsto.norm (Filter.Eventually.of_forall hS_bound)

private noncomputable def lpOneDiagFunctional :
    StrongDual ℝ (CompletedInjectiveTensor ℝ (lp (fun _ : ℕ ↦ ℝ) 1) (lp (fun _ : ℕ ↦ ℝ) 1)) :=
  (LinearMap.mkContinuous
    (TensorProduct.lift lpOneDiagBil ∘ₗ (InjectiveTensor.linearEquiv ℝ _ _).toLinearMap) 1
    fun u ↦ by
      simpa [InjectiveTensor.norm_def] using lpOneDiagBil_bound u.toTensorProduct).fromCompletion

private lemma lpOneDiagFunctional_single (n p : ℕ) :
    lpOneDiagFunctional (⟨lp.single 1 n (1 : ℝ) ⊗ₜ lp.single 1 p (1 : ℝ)⟩ :
      InjectiveTensor ℝ (lp (fun _ : ℕ ↦ ℝ) 1) (lp (fun _ : ℕ ↦ ℝ) 1)) =
      if n = p then 1 else 0 := by
  rw [lpOneDiagFunctional, ContinuousLinearMap.fromCompletion_apply_coe,
    LinearMap.mkContinuous_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    InjectiveTensor.linearEquiv_apply, TensorProduct.lift.tmul]
  change (∑' k : ℕ, (lp.single (E := fun _ : ℕ ↦ ℝ) 1 n (1 : ℝ)) k *
    (lp.single (E := fun _ : ℕ ↦ ℝ) 1 p (1 : ℝ)) k) = if n = p then 1 else 0
  by_cases hnp : n = p
  · subst hnp; simp only [↓reduceIte]
    rw [tsum_eq_single n]
    · simp
    · intro k hk; simp [hk]
  · simp only [hnp, ↓reduceIte]
    have h0 : ∀ k : ℕ, (lp.single (E := fun _ : ℕ ↦ ℝ) 1 n (1 : ℝ)) k *
        (lp.single (E := fun _ : ℕ ↦ ℝ) 1 p (1 : ℝ)) k = 0 := fun k ↦ by
      by_cases hkn : k = n
      · subst hkn; rw [lp.single_apply_ne (E := fun _ : ℕ ↦ ℝ) 1 p (1 : ℝ) hnp, mul_zero]
      · rw [lp.single_apply_ne (E := fun _ : ℕ ↦ ℝ) 1 n (1 : ℝ) hkn, zero_mul]
    simp_rw [h0, tsum_zero]

/-- Sharpness of `[FiniteDimensional 𝕜 F]`: when both factors are `lp (fun _ : ℕ ↦ ℝ) 1`,
`toDualCompletedInjectiveTensor` is not surjective. -/
theorem not_surjective_toDualCompletedInjectiveTensor_lp_one :
    ¬ Function.Surjective
      (toDualCompletedInjectiveTensor ℝ (lp (fun _ : ℕ ↦ ℝ) 1) (lp (fun _ : ℕ ↦ ℝ) 1)) := by
  classical
  let E := lp (fun _ : ℕ ↦ ℝ) 1
  intro hsurj
  obtain ⟨w, hw⟩ := hsurj lpOneDiagFunctional
  obtain ⟨w₀, hw₀⟩ := Metric.mem_closure_range_iff.1
    (Completion.denseRange_coe w) (1 / 4) (by norm_num)
  obtain ⟨m, φ, ψ, hw₀_sum⟩ := TensorProduct.exists_sum_tmul_eq w₀.toTensorProduct
  have hw₀_eq : w₀ = ∑ k : Fin m,
      (⟨φ k ⊗ₜ ψ k⟩ : ProjectiveTensor ℝ (StrongDual ℝ E) (StrongDual ℝ E)) :=
    (ProjectiveTensor.linearEquiv ℝ _ _).injective <| by rw [map_sum]; simpa using hw₀_sum
  let e : ℕ → E := fun n ↦ lp.single 1 n (1 : ℝ)
  have he_norm : ∀ n, ‖e n‖ = 1 := fun n ↦ by
    rw [show e n = lp.single 1 n (1 : ℝ) from rfl, lp.norm_single (by norm_num), norm_one]
  let a : ℕ → Fin m → ℝ := fun n k ↦ φ k (e n)
  have ha_mem : ∀ n, a n ∈ Metric.closedBall (0 : Fin m → ℝ) (∑ k : Fin m, ‖φ k‖ + 1) :=
    fun n ↦ by
      rw [Metric.mem_closedBall, dist_zero_right,
        pi_norm_le_iff_of_nonneg
          (add_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) zero_le_one)]
      intro k
      exact (((φ k).le_opNorm _).trans_eq (by rw [he_norm, mul_one])).trans <|
        le_add_of_le_of_nonneg (Finset.single_le_sum (f := fun j ↦ ‖φ j‖)
          (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ k)) zero_le_one
  obtain ⟨_, -, sub, hsub_mono, hsub_lim⟩ :=
    (isCompact_closedBall (0 : Fin m → ℝ) _).tendsto_subseq ha_mem
  let Cψ : ℝ := ∑ k : Fin m, ‖ψ k‖ + 1
  have hCψ : 0 < Cψ :=
    add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) zero_lt_one
  obtain ⟨K, hK⟩ := Metric.cauchySeq_iff.1 hsub_lim.cauchySeq (1 / (2 * Cψ)) (by positivity)
  let n := sub K; let p := sub (K + 1)
  have hnp : n ≠ p := (hsub_mono (Nat.lt_succ_self K)).ne
  have hdist : dist (a n) (a p) < 1 / (2 * Cψ) := hK K le_rfl (K + 1) (Nat.le_succ K)
  let cToCompl : ProjectiveTensor ℝ (StrongDual ℝ E) (StrongDual ℝ E) →L[ℝ]
      TauCeti.CompletedProjectiveTensor ℝ (StrongDual ℝ E) (StrongDual ℝ E) :=
    Completion.toComplL
  have hdiff_w₀ : dist
      (toDualCompletedInjectiveTensor ℝ E E w₀ (⟨e n ⊗ₜ e n⟩ : InjectiveTensor ℝ E E))
      (toDualCompletedInjectiveTensor ℝ E E w₀ (⟨e p ⊗ₜ e n⟩ : InjectiveTensor ℝ E E)) <
      1 / 2 := by
    have hval : ∀ r,
        toDualCompletedInjectiveTensor ℝ E E w₀ (⟨e r ⊗ₜ e n⟩ : InjectiveTensor ℝ E E) =
          ∑ k : Fin m, φ k (e r) * ψ k (e n) := fun r ↦ by
      have hw₀' : (w₀ : TauCeti.CompletedProjectiveTensor ℝ (StrongDual ℝ E) (StrongDual ℝ E)) =
          ∑ k : Fin m, ((⟨φ k ⊗ₜ ψ k⟩ : ProjectiveTensor ℝ _ _) :
            TauCeti.CompletedProjectiveTensor ℝ _ _) := by
        simpa [cToCompl, ← hw₀_eq] using map_sum cToCompl
          (fun k ↦ (⟨φ k ⊗ₜ ψ k⟩ : ProjectiveTensor ℝ (StrongDual ℝ E) (StrongDual ℝ E)))
          Finset.univ
      rw [hw₀', map_sum, FunLike.coe_sum, Finset.sum_apply]; simp
    rw [dist_eq_norm, hval n, hval p, ← Finset.sum_sub_distrib]
    calc ‖∑ k : Fin m, (φ k (e n) * ψ k (e n) - φ k (e p) * ψ k (e n))‖
        ≤ ∑ k : Fin m, ‖(φ k (e n) - φ k (e p)) * ψ k (e n)‖ := by
          simpa [sub_mul] using norm_sum_le Finset.univ
            fun k : Fin m ↦ (φ k (e n) - φ k (e p)) * ψ k (e n)
      _ ≤ ∑ k : Fin m, (1 / (2 * Cψ)) * ‖ψ k‖ := Finset.sum_le_sum fun k _ ↦ by
          rw [norm_mul]
          have h1 : ‖φ k (e n) - φ k (e p)‖ < 1 / (2 * Cψ) := by
            have := (norm_le_pi_norm (a n - a p) k).trans_lt (by simpa [dist_eq_norm] using hdist)
            simpa [a, Real.norm_eq_abs] using this
          exact mul_le_mul h1.le (((ψ k).le_opNorm _).trans_eq (by rw [he_norm, mul_one]))
            (norm_nonneg _) (by positivity)
      _ = (1 / (2 * Cψ)) * ∑ k : Fin m, ‖ψ k‖ := (Finset.mul_sum _ _ _).symm
      _ < (1 / (2 * Cψ)) * Cψ := by gcongr; linarith
      _ = 1 / 2 := by field_simp
  have herr : ∀ r, dist (lpOneDiagFunctional (⟨e r ⊗ₜ e n⟩ : InjectiveTensor ℝ E E))
      (toDualCompletedInjectiveTensor ℝ E E w₀ (⟨e r ⊗ₜ e n⟩ : InjectiveTensor ℝ E E)) <
      1 / 4 := fun r ↦ by
    rw [dist_eq_norm, ← hw, ← sub_apply, ← map_sub]
    calc ‖toDualCompletedInjectiveTensor ℝ E E (w - w₀) (⟨e r ⊗ₜ e n⟩ : InjectiveTensor ℝ E E)‖
        ≤ ‖toDualCompletedInjectiveTensor ℝ E E (w - w₀)‖ *
            ‖((⟨e r ⊗ₜ e n⟩ : InjectiveTensor ℝ E E) : CompletedInjectiveTensor ℝ E E)‖ :=
          (toDualCompletedInjectiveTensor ℝ E E (w - w₀)).le_opNorm _
      _ ≤ (1 * ‖w - w₀‖) * (1 * 1) := by
          gcongr
          · exact ((toDualCompletedInjectiveTensor ℝ E E).le_opNorm _).trans
              (mul_le_mul_of_nonneg_right (norm_toDualCompletedInjectiveTensor_le ℝ E E)
                (norm_nonneg _))
          · simp [Completion.norm_coe, he_norm]
      _ < 1 / 4 := by simpa [dist_eq_norm] using hw₀
  have h1 : dist (lpOneDiagFunctional (⟨e n ⊗ₜ e n⟩ : InjectiveTensor ℝ E E))
      (lpOneDiagFunctional (⟨e p ⊗ₜ e n⟩ : InjectiveTensor ℝ E E)) = 1 := by
    rw [dist_eq_norm]
    simp [e, lpOneDiagFunctional_single n n, lpOneDiagFunctional_single p n, hnp.symm]
  have htri₁ := dist_triangle (lpOneDiagFunctional (⟨e n ⊗ₜ e n⟩ : InjectiveTensor ℝ E E))
    (toDualCompletedInjectiveTensor ℝ E E w₀ (⟨e n ⊗ₜ e n⟩ : InjectiveTensor ℝ E E))
    (lpOneDiagFunctional (⟨e p ⊗ₜ e n⟩ : InjectiveTensor ℝ E E))
  have htri₂ := dist_triangle
    (toDualCompletedInjectiveTensor ℝ E E w₀ (⟨e n ⊗ₜ e n⟩ : InjectiveTensor ℝ E E))
    (toDualCompletedInjectiveTensor ℝ E E w₀ (⟨e p ⊗ₜ e n⟩ : InjectiveTensor ℝ E E))
    (lpOneDiagFunctional (⟨e p ⊗ₜ e n⟩ : InjectiveTensor ℝ E E))
  have herr_p := herr p; rw [dist_comm] at herr_p
  linarith [herr n, hdiff_w₀, herr_p, h1, htri₁, htri₂]

end Sharpness

end PaperLib.CompletedProjectiveTensor
