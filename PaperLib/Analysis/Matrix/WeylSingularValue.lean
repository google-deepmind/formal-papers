module

public import PaperLib.Analysis.Matrix.SingularSubspacePerturbation
public import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.EckartYoung
public import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.MinMax

/-!
# Weyl's Additive Singular Value Perturbation Inequality

This module establishes Weyl's additive singular value perturbation inequality for
finite-dimensional linear operators and real matrices: for `A B: E →ₗ[𝕜] F` and `i j: ℕ`,
`σ_{i + j}(A + B) ≤ σ_i(A) + σ_j(B)` (0-indexed), together with its matrix specialization
`Matrix.singularValue_add_le` and sharpness witnesses on `Matrix (Fin 2) (Fin 2) ℝ`.

## Main declarations

* `LinearMap.singularValues_add_le`: Weyl's additive singular value bound
  `(A + B).singularValues (i + j) ≤ A.singularValues i + B.singularValues j` for linear maps
  between finite-dimensional inner product spaces over `𝕜` (`[RCLike 𝕜]`).
* `Matrix.singularValue_add_le`: Weyl's additive singular value bound
  `(A + B).singularValue (i + j) ≤ A.singularValue i + B.singularValue j` for real matrices.
* `Matrix.singularValue_add_le_eq_fin_two`: equality witness on `Matrix (Fin 2) (Fin 2) ℝ`.
* `Matrix.not_singularValue_add_le_smaller_index_fin_two`: sharpness witness showing the index
  sum `i + j` cannot be improved to `i` or `j` individually.

* R. A. Horn and C. R. Johnson, *Topics in Matrix Analysis*, Cambridge University Press (1991),
  Theorem 3.3.16:
  - -> `LinearMap.singularValues_add_le`,
    `Matrix.singularValue_add_le`
  - -> `Matrix.singularValue_add_le_eq_fin_two`,
    `Matrix.not_singularValue_add_le_smaller_index_fin_two`

## References

* Mark Iwen, Felix Krahmer, *Fast Subspace Approximation via Greedy Least-Squares*,
  arXiv:1312.1413 (2013) (source licensed under CC-PDDC).
-/

public section

open scoped InnerProductSpace Matrix

namespace LinearMap

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]

omit [FiniteDimensional 𝕜 E] [FiniteDimensional 𝕜 F] in
private lemma nnnorm_comp_orthogonal_add_le
    (T₁ T₂ : E →L[𝕜] F) (V₁ V₂ : Submodule 𝕜 E) :
    ‖(T₁ + T₂) ∘L (V₁ ⊔ V₂)ᗮ.subtypeL‖₊ ≤
      ‖T₁ ∘L V₁ᗮ.subtypeL‖₊ + ‖T₂ ∘L V₂ᗮ.subtypeL‖₊ := by
  rw [← NNReal.coe_le_coe, NNReal.coe_add, coe_nnNorm, coe_nnNorm, coe_nnNorm]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
  have hx₁ : (x : E) ∈ V₁ᗮ :=
    Submodule.orthogonal_le (le_sup_left : V₁ ≤ V₁ ⊔ V₂) x.property
  have hx₂ : (x : E) ∈ V₂ᗮ :=
    Submodule.orthogonal_le (le_sup_right : V₂ ≤ V₁ ⊔ V₂) x.property
  have h1 : ‖T₁ (x : E)‖ ≤ ‖T₁ ∘L V₁ᗮ.subtypeL‖ * ‖x‖ := by
    simpa using (T₁ ∘L V₁ᗮ.subtypeL).le_opNorm ⟨(x : E), hx₁⟩
  have h2 : ‖T₂ (x : E)‖ ≤ ‖T₂ ∘L V₂ᗮ.subtypeL‖ * ‖x‖ := by
    simpa using (T₂ ∘L V₂ᗮ.subtypeL).le_opNorm ⟨(x : E), hx₂⟩
  calc
    ‖((T₁ + T₂) ∘L (V₁ ⊔ V₂)ᗮ.subtypeL) x‖
      = ‖T₁ (x : E) + T₂ (x : E)‖ := rfl
    _ ≤ ‖T₁ (x : E)‖ + ‖T₂ (x : E)‖ := norm_add_le _ _
    _ ≤ ‖T₁ ∘L V₁ᗮ.subtypeL‖ * ‖x‖ + ‖T₂ ∘L V₂ᗮ.subtypeL‖ * ‖x‖ := add_le_add h1 h2
    _ = (‖T₁ ∘L V₁ᗮ.subtypeL‖ + ‖T₂ ∘L V₂ᗮ.subtypeL‖) * ‖x‖ := by ring

/-- **Weyl's additive singular value perturbation inequality** for linear maps between
finite-dimensional inner product spaces (0-indexed):
`σ_{i + j}(A + B) ≤ σ_i(A) + σ_j(B)`. -/
theorem singularValues_add_le (A B : E →ₗ[𝕜] F) (i j : ℕ) :
    (A + B).singularValues (i + j) ≤ A.singularValues i + B.singularValues j := by
  have : CompleteSpace E := FiniteDimensional.completeSpace 𝕜 E
  let TA : E →L[𝕜] F := LinearMap.toContinuousLinearMap A
  let TB : E →L[𝕜] F := LinearMap.toContinuousLinearMap B
  have hTA : (TA : E →ₗ[𝕜] F) = A := rfl
  have hTB : (TB : E →ₗ[𝕜] F) = B := rfl
  have hTAB : ((TA + TB : E →L[𝕜] F) : E →ₗ[𝕜] F) = A + B := rfl
  rw [← hTAB, ← hTA, ← hTB,
    ← ContinuousLinearMap.singularValue_eq_linearMap_singularValues (TA + TB),
    ← ContinuousLinearMap.singularValue_eq_linearMap_singularValues TA,
    ← ContinuousLinearMap.singularValue_eq_linearMap_singularValues TB,
    ContinuousLinearMap.singularValue_eq_iInf_nnnorm_comp_orthogonal TA i,
    ContinuousLinearMap.singularValue_eq_iInf_nnnorm_comp_orthogonal TB j,
    ContinuousLinearMap.singularValue_eq_iInf_nnnorm_comp_orthogonal (TA + TB) (i + j),
    ← NNReal.coe_add, NNReal.coe_le_coe]
  have h1 : ∀ V₁ : {V : Submodule 𝕜 E // Module.rank 𝕜 V ≤ i},
      ∀ V₂ : {V : Submodule 𝕜 E // Module.rank 𝕜 V ≤ j},
        (⨅ V : {V : Submodule 𝕜 E // Module.rank 𝕜 V ≤ ((i + j : ℕ) : Cardinal)},
          ‖(TA + TB) ∘L V.valᗮ.subtypeL‖₊) ≤
          ‖TA ∘L V₁.valᗮ.subtypeL‖₊ + ‖TB ∘L V₂.valᗮ.subtypeL‖₊ := by
    intro V₁ V₂
    let U : Submodule 𝕜 E := (V₁ : Submodule 𝕜 E) ⊔ (V₂ : Submodule 𝕜 E)
    have hr₁ : Module.finrank 𝕜 (V₁ : Submodule 𝕜 E) ≤ i := by
      have h := V₁.property
      rw [← Module.finrank_eq_rank 𝕜 (V₁ : Submodule 𝕜 E)] at h
      exact Nat.cast_le.mp h
    have hr₂ : Module.finrank 𝕜 (V₂ : Submodule 𝕜 E) ≤ j := by
      have h := V₂.property
      rw [← Module.finrank_eq_rank 𝕜 (V₂ : Submodule 𝕜 E)] at h
      exact Nat.cast_le.mp h
    have hfin : Module.finrank 𝕜 U ≤ i + j := by
      have hsup := Submodule.finrank_sup_add_finrank_inf_eq
        (V₁ : Submodule 𝕜 E) (V₂ : Submodule 𝕜 E)
      dsimp only [U]
      omega
    have hrank : Module.rank 𝕜 U ≤ ((i + j : ℕ) : Cardinal) := by
      rw [← Module.finrank_eq_rank 𝕜 U]
      exact Nat.cast_le.mpr hfin
    refine (ciInf_le (OrderBot.bddBelow _) ⟨U, hrank⟩).trans ?_
    exact nnnorm_comp_orthogonal_add_le TA TB (V₁ : Submodule 𝕜 E) (V₂ : Submodule 𝕜 E)
  have : Nonempty {V : Submodule 𝕜 E // Module.rank 𝕜 V ≤ i} := ⟨⟨⊥, by simp⟩⟩
  have : Nonempty {V : Submodule 𝕜 E // Module.rank 𝕜 V ≤ j} := ⟨⟨⊥, by simp⟩⟩
  have h2 : ∀ V₁ : {V : Submodule 𝕜 E // Module.rank 𝕜 V ≤ i},
      (⨅ V : {V : Submodule 𝕜 E // Module.rank 𝕜 V ≤ ((i + j : ℕ) : Cardinal)},
        ‖(TA + TB) ∘L V.valᗮ.subtypeL‖₊) ≤
        ‖TA ∘L V₁.valᗮ.subtypeL‖₊ +
          (⨅ V₂ : {V : Submodule 𝕜 E // Module.rank 𝕜 V ≤ j},
            ‖TB ∘L V₂.valᗮ.subtypeL‖₊) := by
    intro V₁
    exact tsub_le_iff_left.mp (le_ciInf fun V₂ ↦ tsub_le_iff_left.mpr (h1 V₁ V₂))
  exact tsub_le_iff_right.mp (le_ciInf fun V₁ ↦ tsub_le_iff_right.mpr (h2 V₁))

end LinearMap

namespace Matrix

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]

/-- **Weyl's additive singular value perturbation inequality** for real matrices (0-indexed):
`σ_{i + j}(A + B) ≤ σ_i(A) + σ_j(B)`. -/
theorem singularValue_add_le (A B : Matrix m n ℝ) (i j : ℕ) :
    (A + B).singularValue (i + j) ≤ A.singularValue i + B.singularValue j := by
  simpa only [singularValue_def, map_add] using
    LinearMap.singularValues_add_le A.toEuclideanLin B.toEuclideanLin i j

section SharpnessWitnesses

private lemma singularValue_diagonal_fin_two (d : Fin 2 → ℝ) (π : Fin 2 ≃ Fin 2)
    (hπ : Antitone fun k : Fin 2 ↦ ‖d (π k)‖) (k : Fin 2) :
    (diagonal d).singularValue k = ‖d (π k)‖ := by
  rw [singularValue_def, toEuclideanLin_eq_toLin_orthonormal]
  exact Matrix.singularValues_toLin_diagonal (EuclideanSpace.basisFun (Fin 2) ℝ) d π hπ k

/-- Equality witness for `Matrix.singularValue_add_le` on `Matrix (Fin 2) (Fin 2) ℝ`:
for `A = diag(2, 0)` and `B = diag(0, 1)`, `σ_1(A + B) = 1 = σ_1(A) + σ_0(B)`. -/
theorem singularValue_add_le_eq_fin_two :
    let A : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![2, 0]
    let B : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![0, 1]
    (A + B).singularValue (1 + 0) = A.singularValue 1 + B.singularValue 0 := by
  intro A B
  have hAB : A + B = diagonal ![2, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, B, diagonal]
  have hAB1 : (A + B).singularValue 1 = 1 := by
    rw [hAB]
    simpa using singularValue_diagonal_fin_two (![2, 1] : Fin 2 → ℝ) (Equiv.refl (Fin 2))
      (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all) 1
  have hA1 : A.singularValue 1 = 0 := by
    simpa using singularValue_diagonal_fin_two (![2, 0] : Fin 2 → ℝ) (Equiv.refl (Fin 2))
      (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all) 1
  have hB0 : B.singularValue 0 = 1 := by
    let π : Fin 2 ≃ Fin 2 := Equiv.swap 0 1
    simpa [π] using singularValue_diagonal_fin_two (![0, 1] : Fin 2 → ℝ) π
      (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [π]) 0
  simp [hAB1, hA1, hB0]

/-- Sharpness witness showing the index sum `i + j` cannot be replaced by `max i j`:
for `A = diag(1, 0)` and `B = diag(0, 1)`, `σ_1(A + B) = 1 > 0 = σ_1(A) + σ_1(B)`. -/
theorem not_singularValue_add_le_smaller_index_fin_two :
    let A : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, 0]
    let B : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![0, 1]
    ¬ ((A + B).singularValue 1 ≤ A.singularValue 1 + B.singularValue 1) := by
  intro A B
  have hAB : A + B = diagonal ![1, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, B, diagonal]
  have hAB1 : (A + B).singularValue 1 = 1 := by
    rw [hAB]
    simpa using singularValue_diagonal_fin_two (![1, 1] : Fin 2 → ℝ) (Equiv.refl (Fin 2))
      (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all) 1
  have hA1 : A.singularValue 1 = 0 := by
    simpa using singularValue_diagonal_fin_two (![1, 0] : Fin 2 → ℝ) (Equiv.refl (Fin 2))
      (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all) 1
  have hB1 : B.singularValue 1 = 0 := by
    let π : Fin 2 ≃ Fin 2 := Equiv.swap 0 1
    simpa [π] using singularValue_diagonal_fin_two (![0, 1] : Fin 2 → ℝ) π
      (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [π]) 1
  rw [hAB1, hA1, hB1]
  norm_num

end SharpnessWitnesses

end Matrix
