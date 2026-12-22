module

public import PaperLib.Analysis.OperatorSpace.PaulsenDilation
public import PaperLib.Analysis.OperatorSpace.WittstockExtension

/-!
# Haagerup–Paulsen–Wittstock Factorization Theorem

This module proves the Haagerup–Paulsen–Wittstock factorization theorem for completely bounded
linear maps defined on arbitrary operator subspaces `E : Submodule ℂ A` of unital C⋆-algebras
(`A : Type u`) into `H →L[ℂ] H` (`H : Type v`), combining Wittstock's complete contraction
extension theorem (`PaperLib.Analysis.OperatorSpace.WittstockExtension`) with Paulsen's
dilation theorem (`PaperLib.Analysis.OperatorSpace.PaulsenDilation`):

1. `CStarAlgebra.exists_haagerup_paulsen_wittstock`: for `[Nontrivial A]` and a complete
   contraction `φ : E →L[ℂ] (H →L[ℂ] H)`, `φ x = V₁† ∘ π(x) ∘ V₂` for a Hilbert space
   `K₀ : Type (max u v)`, unital `⋆`-representation `π : A →⋆ₐ[ℂ] (K₀ →L[ℂ] K₀)`, and linear
   isometries `V₁, V₂ : H →ₗᵢ[ℂ] K₀`.
2. `CStarAlgebra.exists_haagerup_paulsen_wittstock_contraction`: contractive form valid for every
   unital C⋆-algebra `A` (including subsingletons), yielding `‖V₁‖ ≤ 1` and `‖V₂‖ ≤ 1`.
3. `CStarAlgebra.exists_haagerup_paulsen_wittstock_cb` and
   `CStarAlgebra.exists_haagerup_paulsen_wittstock_cb_isometry`: scaled completely bounded forms
   with `‖V₁‖ ≤ √‖φ‖_cb`, `‖V₂‖ ≤ √‖φ‖_cb`, `‖V₁‖ * ‖V₂‖ ≤ ‖φ‖_cb` (general `A`), and
   isometric `V₁, V₂ : H →ₗᵢ[ℂ] K₀` with `φ x = (φ.ecbNorm.toReal : ℂ) • (V₁† ∘ π(x) ∘ V₂)`
   (`[Nontrivial A]`).

## Main declarations

* `CStarAlgebra.exists_haagerup_paulsen_wittstock`.
* `CStarAlgebra.exists_haagerup_paulsen_wittstock_contraction`.
* `CStarAlgebra.exists_haagerup_paulsen_wittstock_cb`.
* `CStarAlgebra.exists_haagerup_paulsen_wittstock_cb_isometry`.

## References

* Michael Hartz, John E. McCarthy, *From Clouâtre-Ostermann-Ransford to Okubo-Ando*,
  arXiv:2606.02922 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open scoped CStarAlgebra ComplexOrder ENNReal InnerProductSpace Matrix Topology

universe u v

namespace CStarAlgebra

section HaagerupPaulsenWittstock

/-- **Haagerup–Paulsen–Wittstock factorization theorem** (`[Paulsen02, Thm. 8.4]`, isometric
completely contractive form): for any nontrivial unital C⋆-algebra `A : Type u`, complex Hilbert
space `H : Type v`, `E : Submodule ℂ A`, and complete contraction `φ : E →L[ℂ] (H →L[ℂ] H)`, there
exist a complex Hilbert space `K₀ : Type (max u v)`, a unital `⋆`-representation
`π : A →⋆ₐ[ℂ] (K₀ →L[ℂ] K₀)`, and linear isometries `V₁ V₂ : H →ₗᵢ[ℂ] K₀` such that
`φ x = V₁.toContinuousLinearMap.adjoint ∘L π x.1 ∘L V₂.toContinuousLinearMap` for every
`x : E`. -/
theorem exists_haagerup_paulsen_wittstock {A : Type u} {H : Type v}
    [CStarAlgebra A] [OperatorSpace ℂ A] [CStarAlgebra.IsCStarOperatorSpace A]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial A]
    (E : Submodule ℂ A) (φ : E →L[ℂ] (H →L[ℂ] H)) (hφ : φ.IsCompleteContraction ℂ) :
    ∃ (K₀ : Type (max u v)) (_ : NormedAddCommGroup K₀) (_ : InnerProductSpace ℂ K₀)
      (_ : CompleteSpace K₀) (π : A →⋆ₐ[ℂ] (K₀ →L[ℂ] K₀)) (V₁ V₂ : H →ₗᵢ[ℂ] K₀),
      ∀ x : E,
        φ x = V₁.toContinuousLinearMap.adjoint.comp ((π x.val).comp V₂.toContinuousLinearMap) := by
  let _ : PartialOrder A := CStarAlgebra.spectralOrder A
  have _ : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
  obtain ⟨ψ, hψ_cc, hψ_ext⟩ := Submodule.exists_isCompleteContraction_extension_cstar E φ hφ
  obtain ⟨D⟩ := hψ_cc.exists_paulsenDilation
  let V₁ : H →ₗᵢ[ℂ] D.Space :=
    { toLinearMap := D.op₁.toLinearMap
      norm_map' := fun h ↦ D.isometry_op₁.norm_map_of_map_zero (map_zero D.op₁) h }
  let V₂ : H →ₗᵢ[ℂ] D.Space :=
    { toLinearMap := D.op₂.toLinearMap
      norm_map' := fun h ↦ D.isometry_op₂.norm_map_of_map_zero (map_zero D.op₂) h }
  have hV₁ : V₁.toContinuousLinearMap = D.op₁ := by ext; rfl
  have hV₂ : V₂.toContinuousLinearMap = D.op₂ := by ext; rfl
  refine ⟨D.Space, D.instNormedAddCommGroup, D.instInnerProductSpace, D.instCompleteSpace,
    D.rep, V₁, V₂, fun x ↦ ?_⟩
  rw [hV₁, hV₂, D.compress_eq x.val]
  exact (hψ_ext x).symm

/-- **Haagerup–Paulsen–Wittstock factorization theorem** (contractive form for arbitrary unital
C⋆-algebras including subsingletons). -/
theorem exists_haagerup_paulsen_wittstock_contraction {A : Type u} {H : Type v}
    [CStarAlgebra A] [OperatorSpace ℂ A] [CStarAlgebra.IsCStarOperatorSpace A]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (E : Submodule ℂ A) (φ : E →L[ℂ] (H →L[ℂ] H)) (hφ : φ.IsCompleteContraction ℂ) :
    ∃ (K₀ : Type (max u v)) (_ : NormedAddCommGroup K₀) (_ : InnerProductSpace ℂ K₀)
      (_ : CompleteSpace K₀) (π : A →⋆ₐ[ℂ] (K₀ →L[ℂ] K₀)) (V₁ V₂ : H →L[ℂ] K₀),
      ‖V₁‖ ≤ 1 ∧ ‖V₂‖ ≤ 1 ∧ ∀ x : E, φ x = V₁.adjoint.comp ((π x.val).comp V₂) := by
  by_cases hA : Nontrivial A
  · obtain ⟨K₀, _, _, _, π, V₁, V₂, hfac⟩ := exists_haagerup_paulsen_wittstock E φ hφ
    exact ⟨K₀, _, _, _, π, V₁.toContinuousLinearMap, V₂.toContinuousLinearMap,
      V₁.norm_toContinuousLinearMap_le, V₂.norm_toContinuousLinearMap_le, hfac⟩
  · have : Subsingleton A := not_nontrivial_iff_subsingleton.mp hA
    let K₀ : Type (max u v) := PiLp 2 (fun _ : PEmpty.{max u v + 1} ↦ ℂ)
    let π : A →⋆ₐ[ℂ] (K₀ →L[ℂ] K₀) :=
      { toFun := fun _ ↦ 0
        map_one' := Subsingleton.elim _ _
        map_mul' := fun _ _ ↦ by simp
        map_zero' := rfl
        map_add' := fun _ _ ↦ by simp
        commutes' := fun _ ↦ Subsingleton.elim _ _
        map_star' := fun _ ↦ (star_zero _).symm }
    refine ⟨K₀, inferInstance, inferInstance, inferInstance, π, 0, 0,
      by simp, by simp, fun x ↦ ?_⟩
    have hx : x = 0 := Subtype.ext (Subsingleton.elim x.val 0)
    simp [hx]

/-- **Haagerup–Paulsen–Wittstock factorization theorem** (completely bounded form for arbitrary
unital C⋆-algebras): any completely bounded map `φ : E →L[ℂ] (H →L[ℂ] H)` factors as
`φ x = V₁† ∘ π(x) ∘ V₂` with `‖V₁‖ ≤ √‖φ‖_cb`, `‖V₂‖ ≤ √‖φ‖_cb`, and `‖V₁‖ * ‖V₂‖ ≤ ‖φ‖_cb`. -/
theorem exists_haagerup_paulsen_wittstock_cb {A : Type u} {H : Type v}
    [CStarAlgebra A] [OperatorSpace ℂ A] [CStarAlgebra.IsCStarOperatorSpace A]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (E : Submodule ℂ A) (φ : E →L[ℂ] (H →L[ℂ] H)) (hφ : φ.IsCompletelyBounded ℂ) :
    ∃ (K₀ : Type (max u v)) (_ : NormedAddCommGroup K₀) (_ : InnerProductSpace ℂ K₀)
      (_ : CompleteSpace K₀) (π : A →⋆ₐ[ℂ] (K₀ →L[ℂ] K₀)) (V₁ V₂ : H →L[ℂ] K₀),
      ‖V₁‖ ≤ √φ.ecbNorm.toReal ∧ ‖V₂‖ ≤ √φ.ecbNorm.toReal ∧
        ‖V₁‖ * ‖V₂‖ ≤ φ.ecbNorm.toReal ∧ ∀ x : E, φ x = V₁.adjoint.comp ((π x.val).comp V₂) := by
  let M : ℝ := φ.ecbNorm.toReal
  have hM_nonneg : 0 ≤ M := ENNReal.toReal_nonneg
  rcases hM_nonneg.eq_or_lt with hM0 | hMpos
  · have hcb0 : φ.ecbNorm = 0 := (ENNReal.toReal_eq_zero_iff _).mp hM0.symm |>.resolve_right hφ.ne
    have hφ0 : φ = 0 := norm_eq_zero.mp <| le_antisymm
      (by simpa [hcb0] using ENNReal.toReal_mono hφ.ne φ.nnnorm_le_ecbNorm) (norm_nonneg _)
    let K₀ : Type (max u v) := PiLp 2 (fun _ : PEmpty.{max u v + 1} ↦ ℂ)
    by_cases hA : Nontrivial A
    · obtain ⟨K₀', _, _, _, π, _, _, _⟩ := exists_haagerup_paulsen_wittstock E
        (0 : E →L[ℂ] (H →L[ℂ] H)) ((ContinuousLinearMap.isCompleteContraction_iff _).mpr (by simp))
      exact ⟨K₀', _, _, _, π, 0, 0, by simp, by simp, by simp [← hM0, M],
        fun x ↦ by simp [hφ0]⟩
    · have : Subsingleton A := not_nontrivial_iff_subsingleton.mp hA
      let π : A →⋆ₐ[ℂ] (K₀ →L[ℂ] K₀) :=
        { toFun := fun _ ↦ 0, map_one' := Subsingleton.elim _ _, map_mul' := fun _ _ ↦ by simp,
          map_zero' := rfl, map_add' := fun _ _ ↦ by simp,
          commutes' := fun _ ↦ Subsingleton.elim _ _, map_star' := fun _ ↦ (star_zero _).symm }
      exact ⟨K₀, inferInstance, inferInstance, inferInstance, π, 0, 0,
        by simp, by simp, by simp [← hM0, M], fun x ↦ by simp [hφ0]⟩
  · let φ₁ : E →L[ℂ] (H →L[ℂ] H) := ((M⁻¹ : ℝ) : ℂ) • φ
    have hφ₁ : φ₁.IsCompleteContraction ℂ := by
      rw [ContinuousLinearMap.isCompleteContraction_iff, ContinuousLinearMap.ecbNorm_smul]
      have hnorm : (‖((M⁻¹ : ℝ) : ℂ)‖₊ : ℝ≥0∞) = ENNReal.ofReal M⁻¹ := by
        rw [← ENNReal.ofReal_coe_nnreal, coe_nnNorm, Complex.norm_real,
          Real.norm_of_nonneg (inv_nonneg.mpr hM_nonneg)]
      have hecb : φ.ecbNorm = ENNReal.ofReal M := (ENNReal.ofReal_toReal hφ.ne).symm
      rw [hnorm, hecb, ← ENNReal.ofReal_mul (inv_nonneg.mpr hM_nonneg), inv_mul_cancel₀ hMpos.ne',
        ENNReal.ofReal_one]
    obtain ⟨K₀, _, _, _, π, U₁, U₂, hU₁, hU₂, hfac⟩ :=
      exists_haagerup_paulsen_wittstock_contraction E φ₁ hφ₁
    let V₁ : H →L[ℂ] K₀ := ((√M : ℝ) : ℂ) • U₁
    let V₂ : H →L[ℂ] K₀ := ((√M : ℝ) : ℂ) • U₂
    have hV₁ : ‖V₁‖ ≤ √M := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg M)]
      exact mul_le_of_le_one_right (Real.sqrt_nonneg M) hU₁
    have hV₂ : ‖V₂‖ ≤ √M := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg M)]
      exact mul_le_of_le_one_right (Real.sqrt_nonneg M) hU₂
    refine ⟨K₀, _, _, _, π, V₁, V₂, hV₁, hV₂, ?_, fun x ↦ ?_⟩
    · calc ‖V₁‖ * ‖V₂‖ ≤ √M * √M := mul_le_mul hV₁ hV₂ (norm_nonneg _) (Real.sqrt_nonneg M)
        _ = M := Real.mul_self_sqrt hM_nonneg
    · have hV₁_adj : V₁.adjoint = ((√M : ℝ) : ℂ) • U₁.adjoint := by
        rw [show V₁ = ((√M : ℝ) : ℂ) • U₁ from rfl, LinearIsometryEquiv.map_smulₛₗ,
          starRingEnd_apply, RCLike.star_def, Complex.conj_ofReal]
      calc φ x = ((M : ℝ) : ℂ) • φ₁ x := by
            dsimp only [φ₁]
            rw [smul_apply, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hMpos.ne',
              Complex.ofReal_one, one_smul]
        _ = ((√M : ℝ) : ℂ) • (((√M : ℝ) : ℂ) • φ₁ x) := by
            rw [smul_smul, ← Complex.ofReal_mul, Real.mul_self_sqrt hM_nonneg]
        _ = V₁.adjoint.comp ((π x.val).comp V₂) := by
            ext v
            have hfx := DFunLike.congr_fun (hfac x) v
            have hcomp : U₁.adjoint (π x.val (U₂ v)) = φ₁ x v := hfx.symm
            rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hV₁_adj,
              show V₂ v = ((√M : ℝ) : ℂ) • U₂ v from rfl, map_smul, map_smul]
            simp only [smul_apply, hcomp]

/-- **Haagerup–Paulsen–Wittstock factorization theorem** (scaled isometry form for nontrivial
unital C⋆-algebras): for `[Nontrivial A]` and `φ.IsCompletelyBounded ℂ`, there exist a Hilbert
space `K₀ : Type (max u v)`, `π : A →⋆ₐ[ℂ] (K₀ →L[ℂ] K₀)`, and isometries `V₁, V₂ : H →ₗᵢ[ℂ] K₀`
with `φ x = (φ.ecbNorm.toReal : ℂ) • (V₁† ∘ π(x) ∘ V₂)`. -/
theorem exists_haagerup_paulsen_wittstock_cb_isometry {A : Type u} {H : Type v}
    [CStarAlgebra A] [OperatorSpace ℂ A] [CStarAlgebra.IsCStarOperatorSpace A]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial A]
    (E : Submodule ℂ A) (φ : E →L[ℂ] (H →L[ℂ] H)) (hφ : φ.IsCompletelyBounded ℂ) :
    ∃ (K₀ : Type (max u v)) (_ : NormedAddCommGroup K₀) (_ : InnerProductSpace ℂ K₀)
      (_ : CompleteSpace K₀) (π : A →⋆ₐ[ℂ] (K₀ →L[ℂ] K₀)) (V₁ V₂ : H →ₗᵢ[ℂ] K₀),
      ∀ x : E, φ x = (φ.ecbNorm.toReal : ℂ) •
        V₁.toContinuousLinearMap.adjoint.comp ((π x.val).comp V₂.toContinuousLinearMap) := by
  let M : ℝ := φ.ecbNorm.toReal
  have hM_nonneg : 0 ≤ M := ENNReal.toReal_nonneg
  rcases hM_nonneg.eq_or_lt with hM0 | hMpos
  · have hcb0 : φ.ecbNorm = 0 := (ENNReal.toReal_eq_zero_iff _).mp hM0.symm |>.resolve_right hφ.ne
    have hφ0 : φ = 0 := norm_eq_zero.mp <| le_antisymm
      (by simpa [hcb0] using ENNReal.toReal_mono hφ.ne φ.nnnorm_le_ecbNorm) (norm_nonneg _)
    obtain ⟨K₀, _, _, _, π, V₁, V₂, _⟩ := exists_haagerup_paulsen_wittstock E
      (0 : E →L[ℂ] (H →L[ℂ] H)) ((ContinuousLinearMap.isCompleteContraction_iff _).mpr (by simp))
    refine ⟨K₀, _, _, _, π, V₁, V₂, fun x ↦ ?_⟩
    simp [hφ0]
  · let φ₁ : E →L[ℂ] (H →L[ℂ] H) := ((M⁻¹ : ℝ) : ℂ) • φ
    have hφ₁ : φ₁.IsCompleteContraction ℂ := by
      rw [ContinuousLinearMap.isCompleteContraction_iff, ContinuousLinearMap.ecbNorm_smul]
      have hnorm : (‖((M⁻¹ : ℝ) : ℂ)‖₊ : ℝ≥0∞) = ENNReal.ofReal M⁻¹ := by
        rw [← ENNReal.ofReal_coe_nnreal, coe_nnNorm, Complex.norm_real,
          Real.norm_of_nonneg (inv_nonneg.mpr hM_nonneg)]
      have hecb : φ.ecbNorm = ENNReal.ofReal M := (ENNReal.ofReal_toReal hφ.ne).symm
      rw [hnorm, hecb, ← ENNReal.ofReal_mul (inv_nonneg.mpr hM_nonneg), inv_mul_cancel₀ hMpos.ne',
        ENNReal.ofReal_one]
    obtain ⟨K₀, _, _, _, π, V₁, V₂, hfac⟩ := exists_haagerup_paulsen_wittstock E φ₁ hφ₁
    refine ⟨K₀, _, _, _, π, V₁, V₂, fun x ↦ ?_⟩
    rw [← hfac x]
    dsimp only [φ₁]
    rw [smul_apply, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hMpos.ne',
      Complex.ofReal_one, one_smul]

end HaagerupPaulsenWittstock

end CStarAlgebra

end
