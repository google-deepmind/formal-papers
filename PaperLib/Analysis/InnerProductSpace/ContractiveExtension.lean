module

public import Mathlib.Analysis.InnerProductSpace.GramMatrix

import PaperLib.Analysis.InnerProductSpace.DouglasFactorization

/-!
# Gram-Difference Contractive Extensions and Block-Operator Factorizations

Hilbert-space Gram-difference contractive linear extension theorems, finite `PiLp 2` block-operator
equivalences, and complex phase-rotation / AM–GM variational operator-norm identities.

For finite families `u : α → E` and `w : α → F` in complete Hilbert spaces over `𝕜` (`[RCLike 𝕜]`),
`(Matrix.gram 𝕜 u - Matrix.gram 𝕜 w).PosSemidef` is equivalent to
`∀ c, ‖∑ i, c i • w i‖ ≤ ‖∑ i, c i • u i‖` and to `∃ A : E →L[𝕜] F, ‖A‖ ≤ 1 ∧ ∀ i, A (u i) = w i`,
with a unique canonical extension vanishing on `(Submodule.span 𝕜 (Set.range u))ᗮ`. Specializing to
`PiLp 2 (fun _ : κ ↦ E)` yields Gram-difference criteria for contractive column (`κ × 1`), row
(`1 × κ`), and square (`κ × κ`) block operators (`piColOp`, `piRowOp`, `piBlockOp`). For complex
operators `M : E →L[ℂ] F`, we establish phase alignment, AM–GM norm balancing, and four variational
operator-norm identities.

## Main declarations

* `InnerProductSpace.star_dotProduct_gram_mulVec_self`,
  `InnerProductSpace.re_star_dotProduct_gram_mulVec_self`,
  `InnerProductSpace.gram_sub_posSemidef_tfae`,
  `InnerProductSpace.gram_sub_posSemidef_iff_forall_norm_sum_le`,
  `InnerProductSpace.gram_sub_posSemidef_iff_exists_contraction`,
  `InnerProductSpace.existsUnique_apply_eq_and_orthogonal_span_le_ker`
* `ContinuousLinearMap.piSingleCLM`, `ContinuousLinearMap.piColOp`,
  `ContinuousLinearMap.piRowOp`, `ContinuousLinearMap.piBlockOp`,
  `ContinuousLinearMap.piBlockEntry`, `ContinuousLinearMap.exists_piColOp_contraction_iff`,
  `ContinuousLinearMap.exists_col_contraction_iff`,
  `ContinuousLinearMap.exists_piBlockOp_contraction_iff`,
  `ContinuousLinearMap.exists_piRowOp_contraction_iff`,
  `ContinuousLinearMap.exists_piColOp_family_contraction_iff`
* `ContinuousLinearMap.exists_unit_phase_re_inner_eq_norm`,
  `ContinuousLinearMap.exists_balanced_norm_inner_le`,
  `ContinuousLinearMap.opNorm_eq_sSup_two_re_inner_sum_sq_le_one`,
  `ContinuousLinearMap.opNorm_eq_sSup_two_norm_inner_sum_sq_le_one`,
  `ContinuousLinearMap.opNorm_eq_sSup_two_norm_inner_half`,
  `ContinuousLinearMap.opNorm_eq_sSup_norm_inner_unit_ball`
* `InnerProductSpace.exists_gram_sub_posSemidef_fin_two`,
  `InnerProductSpace.exists_not_gram_sub_posSemidef_fin_two`

## References

* Francisco Escudero-Gutiérrez, *Understanding Christensen-Sinclair factorization via
  semidefinite programming*, arXiv:2407.13716 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open scoped ComplexOrder InnerProductSpace Matrix

/-! ### Gram-matrix quadratic form and contractive linear extension -/

namespace InnerProductSpace

section GramQuadraticForm
variable {𝕜 α E : Type*} [RCLike 𝕜] [Fintype α]
  [SeminormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- Quadratic-form evaluation of `Matrix.gram 𝕜 u` on a coefficient vector `c : α → 𝕜`. -/
theorem star_dotProduct_gram_mulVec_self (u : α → E) (c : α → 𝕜) :
    star c ⬝ᵥ (Matrix.gram 𝕜 u).mulVec c = ⟪∑ i, c i • u i, ∑ i, c i • u i⟫_𝕜 :=
  Matrix.star_dotProduct_gram_mulVec u c c

/-- The real part of `star c ⬝ᵥ (Matrix.gram 𝕜 u).mulVec c` equals `‖∑ i, c i • u i‖ ^ 2`. -/
theorem re_star_dotProduct_gram_mulVec_self (u : α → E) (c : α → 𝕜) :
    RCLike.re (star c ⬝ᵥ (Matrix.gram 𝕜 u).mulVec c) = ‖∑ i, c i • u i‖ ^ 2 := by
  rw [star_dotProduct_gram_mulVec_self, inner_self_eq_norm_sq]
end GramQuadraticForm

section FiniteSynthesis
variable {𝕜 α E : Type*} [RCLike 𝕜] [Fintype α]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

private def finiteSynthesisCLM (u : α → E) : EuclideanSpace 𝕜 α →L[𝕜] E :=
  ∑ i : α, (EuclideanSpace.proj i).smulRight (u i)

private theorem finiteSynthesisCLM_apply (u : α → E) (c : EuclideanSpace 𝕜 α) :
    finiteSynthesisCLM u c = ∑ i : α, c i • u i := by simp [finiteSynthesisCLM]

private theorem finiteSynthesisCLM_single [DecidableEq α] (u : α → E) (i : α) :
    finiteSynthesisCLM u (EuclideanSpace.single i (1 : 𝕜)) = u i := by
  rw [finiteSynthesisCLM_apply, Finset.sum_eq_single i]
  · simp
  · intro j _ hji; simp [EuclideanSpace.single, hji]
  · intro hi; exact absurd (Finset.mem_univ i) hi

private theorem comp_finiteSynthesisCLM_iff {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace 𝕜 F] (u : α → E) (w : α → F) (A : E →L[𝕜] F) :
    A ∘L finiteSynthesisCLM u = finiteSynthesisCLM w ↔ ∀ i : α, A (u i) = w i := by
  classical
  refine ⟨fun hAU i ↦ ?_, fun hA ↦ ?_⟩
  · have hi := DFunLike.congr_fun hAU (EuclideanSpace.single i (1 : 𝕜))
    rwa [ContinuousLinearMap.comp_apply, finiteSynthesisCLM_single, finiteSynthesisCLM_single] at hi
  · ext x
    simp only [ContinuousLinearMap.comp_apply, finiteSynthesisCLM_apply, map_sum, map_smul, hA]

private theorem range_finiteSynthesisCLM (u : α → E) :
    LinearMap.range ((finiteSynthesisCLM (𝕜 := 𝕜) u) : EuclideanSpace 𝕜 α →ₗ[𝕜] E) =
      Submodule.span 𝕜 (Set.range u) := by
  classical
  refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
  · rintro _ ⟨c, rfl⟩
    rw [ContinuousLinearMap.coe_coe, finiteSynthesisCLM_apply]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · rintro _ ⟨i, rfl⟩
    exact ⟨EuclideanSpace.single i (1 : 𝕜), finiteSynthesisCLM_single u i⟩

end FiniteSynthesis

section ContractiveExtension

variable {𝕜 α E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]

/-- **Gram-Difference Contractive Extension Theorem (`List.TFAE`).** For finite vector families
`u : α → E` and `w : α → F` in complete Hilbert spaces over `𝕜`, the following are equivalent:
1. `(Matrix.gram 𝕜 u - Matrix.gram 𝕜 w).PosSemidef`;
2. `∀ c : α → 𝕜, ‖∑ i, c i • w i‖ ≤ ‖∑ i, c i • u i‖`;
3. `∃ A : E →L[𝕜] F, ‖A‖ ≤ 1 ∧ ∀ i : α, A (u i) = w i`. -/
theorem gram_sub_posSemidef_tfae [Fintype α] (u : α → E) (w : α → F) :
    [(Matrix.gram 𝕜 u - Matrix.gram 𝕜 w).PosSemidef,
      ∀ c : α → 𝕜, ‖∑ i, c i • w i‖ ≤ ‖∑ i, c i • u i‖,
      ∃ A : E →L[𝕜] F, ‖A‖ ≤ 1 ∧ ∀ i : α, A (u i) = w i].TFAE := by
  tfae_have 1 ↔ 2 := by
    have hherm : (Matrix.gram 𝕜 u - Matrix.gram 𝕜 w).IsHermitian :=
      (Matrix.isHermitian_gram 𝕜 u).sub (Matrix.isHermitian_gram 𝕜 w)
    rw [Matrix.posSemidef_iff_dotProduct_mulVec, and_iff_right hherm]
    refine forall_congr' fun c ↦ ?_
    rw [Matrix.sub_mulVec, dotProduct_sub,
      star_dotProduct_gram_mulVec_self, star_dotProduct_gram_mulVec_self,
      inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, sub_nonneg,
      ← RCLike.ofReal_pow, ← RCLike.ofReal_pow, RCLike.ofReal_le_ofReal,
      sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
  tfae_have 2 ↔ 3 := by
    let U : EuclideanSpace 𝕜 α →L[𝕜] E := finiteSynthesisCLM u
    let W : EuclideanSpace 𝕜 α →L[𝕜] F := finiteSynthesisCLM w
    have hnorm_iff : (∀ c : α → 𝕜, ‖∑ i, c i • w i‖ ≤ ‖∑ i, c i • u i‖) ↔
        ∀ x : EuclideanSpace 𝕜 α, ‖W x‖ ≤ 1 * ‖U x‖ :=
      ⟨fun h x ↦ by simpa only [one_mul, U, W, finiteSynthesisCLM_apply] using h (WithLp.ofLp x),
       fun h c ↦ by simpa only [one_mul, U, W, finiteSynthesisCLM_apply] using h (WithLp.toLp 2 c)⟩
    have hdoug : (∀ x : EuclideanSpace 𝕜 α, ‖W x‖ ≤ 1 * ‖U x‖) ↔
        ∃ A : E →L[𝕜] F, A ∘L U = W ∧ ‖A‖ ≤ 1 :=
      (ContinuousLinearMap.douglas_domain_tfae W U zero_le_one).out 1 4
    rw [hnorm_iff, hdoug]
    exact exists_congr fun A ↦ by rw [and_comm, comp_finiteSynthesisCLM_iff]
  tfae_finish

/-- Positive semidefiniteness of `Matrix.gram 𝕜 u - Matrix.gram 𝕜 w` is equivalent to
`∀ c, ‖∑ i, c i • w i‖ ≤ ‖∑ i, c i • u i‖`. -/
theorem gram_sub_posSemidef_iff_forall_norm_sum_le [Fintype α] (u : α → E) (w : α → F) :
    (Matrix.gram 𝕜 u - Matrix.gram 𝕜 w).PosSemidef ↔
      ∀ c : α → 𝕜, ‖∑ i, c i • w i‖ ≤ ‖∑ i, c i • u i‖ :=
  (gram_sub_posSemidef_tfae u w).out 1 2

/-- Positive semidefiniteness of `Matrix.gram 𝕜 u - Matrix.gram 𝕜 w` is equivalent to the
existence of a contraction `A : E →L[𝕜] F` mapping `u i` to `w i` for all `i : α`. -/
theorem gram_sub_posSemidef_iff_exists_contraction [Finite α] (u : α → E) (w : α → F) :
    (Matrix.gram 𝕜 u - Matrix.gram 𝕜 w).PosSemidef ↔
      ∃ A : E →L[𝕜] F, ‖A‖ ≤ 1 ∧ ∀ i : α, A (u i) = w i := by
  have := Fintype.ofFinite α
  exact (gram_sub_posSemidef_tfae u w).out 1 3

/-- **Canonical Gram-Difference Contractive Extension Uniqueness.** Under
`(Matrix.gram 𝕜 u - Matrix.gram 𝕜 w).PosSemidef`, there exists a unique bounded operator
`A : E →L[𝕜] F` satisfying `∀ i, A (u i) = w i` and `(Submodule.span 𝕜 (Set.range u))ᗮ ≤ A.ker`,
and it satisfies `‖A‖ ≤ 1`. -/
theorem existsUnique_apply_eq_and_orthogonal_span_le_ker [Finite α] {u : α → E} {w : α → F}
    (h : (Matrix.gram 𝕜 u - Matrix.gram 𝕜 w).PosSemidef) :
    (∃! A : E →L[𝕜] F, (∀ i : α, A (u i) = w i) ∧
        (Submodule.span 𝕜 (Set.range u))ᗮ ≤ A.ker) ∧
      ∀ A : E →L[𝕜] F, (∀ i : α, A (u i) = w i) →
        (Submodule.span 𝕜 (Set.range u))ᗮ ≤ A.ker → ‖A‖ ≤ 1 := by
  have := Fintype.ofFinite α
  let U : EuclideanSpace 𝕜 α →L[𝕜] E := finiteSynthesisCLM u
  let W : EuclideanSpace 𝕜 α →L[𝕜] F := finiteSynthesisCLM w
  have hle : ∀ x : EuclideanSpace 𝕜 α, ‖W x‖ ≤ 1 * ‖U x‖ := fun x ↦ by
    simpa only [one_mul, U, W, finiteSynthesisCLM_apply] using
      (gram_sub_posSemidef_iff_forall_norm_sum_le u w).mp h (WithLp.ofLp x)
  have huniq := ContinuousLinearMap.existsUnique_comp_eq_and_orthogonal_range_le_ker
    (A := W) (B := U) zero_le_one hle
  rw [range_finiteSynthesisCLM u] at huniq
  refine ⟨?_, fun A hA hker ↦ huniq.2 A ((comp_finiteSynthesisCLM_iff u w A).mpr hA) hker⟩
  rcases huniq.1 with ⟨A₀, ⟨hA₀U, hA₀ker⟩, hA₀uniq⟩
  exact ⟨A₀, ⟨(comp_finiteSynthesisCLM_iff u w A₀).mp hA₀U, hA₀ker⟩, fun A ⟨hA, hker⟩ ↦
    hA₀uniq A ⟨(comp_finiteSynthesisCLM_iff u w A).mpr hA, hker⟩⟩

end ContractiveExtension

end InnerProductSpace

/-! ### Finite `PiLp 2` block operators and Gram-difference contraction equivalences -/

namespace ContinuousLinearMap

section PiBlockDefs

variable {𝕜 ι κ μ E F G : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
  [NormedAddCommGroup G] [InnerProductSpace 𝕜 G]

/-- Continuous linear inclusion of `E` into the `j`-th coordinate of `PiLp 2 (fun _ : κ ↦ E)`. -/
def piSingleCLM [DecidableEq κ] (j : κ) : E →L[𝕜] PiLp 2 (fun _ : κ ↦ E) :=
  (PiLp.continuousLinearEquiv 2 𝕜 (fun _ : κ ↦ E)).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.single 𝕜 (fun _ : κ ↦ E) j

/-- Definitional unfolding of `ContinuousLinearMap.piSingleCLM`. -/
theorem piSingleCLM_def [DecidableEq κ] (j : κ) :
    piSingleCLM (𝕜 := 𝕜) (E := E) j =
      (PiLp.continuousLinearEquiv 2 𝕜 (fun _ : κ ↦ E)).symm.toContinuousLinearMap ∘L
        ContinuousLinearMap.single 𝕜 (fun _ : κ ↦ E) j := rfl

@[simp, grind =] theorem piSingleCLM_apply [DecidableEq κ] (j : κ) (x : E) :
    piSingleCLM (𝕜 := 𝕜) j x = PiLp.single 2 j x := rfl

/-- Column operator `E →L[𝕜] PiLp 2 (fun _ : κ ↦ F)` assembling `A : κ → (E →L[𝕜] F)` via
`(piColOp A x) i = A i x`. -/
def piColOp (A : κ → (E →L[𝕜] F)) : E →L[𝕜] PiLp 2 (fun _ : κ ↦ F) :=
  (PiLp.continuousLinearEquiv 2 𝕜 (fun _ : κ ↦ F)).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.pi A

/-- Definitional unfolding of `ContinuousLinearMap.piColOp`. -/
theorem piColOp_def (A : κ → (E →L[𝕜] F)) :
    piColOp A = (PiLp.continuousLinearEquiv 2 𝕜 (fun _ : κ ↦ F)).symm.toContinuousLinearMap ∘L
      ContinuousLinearMap.pi A := rfl

@[simp, grind =] theorem piColOp_apply (A : κ → (E →L[𝕜] F)) (x : E) (i : κ) :
    piColOp A x i = A i x := rfl

@[simp, grind =] theorem proj_comp_piColOp (A : κ → (E →L[𝕜] F)) (i : κ) :
    PiLp.proj 2 (fun _ : κ ↦ F) i ∘L piColOp A = A i := by ext x; rfl

@[simp] theorem piColOp_proj_comp (T : E →L[𝕜] PiLp 2 (fun _ : κ ↦ F)) :
    piColOp (fun i ↦ PiLp.proj 2 (fun _ : κ ↦ F) i ∘L T) = T := by ext x i; rfl

/-- Row operator `PiLp 2 (fun _ : κ ↦ E) →L[𝕜] F` assembling `A : κ → (E →L[𝕜] F)` via
`piRowOp A x = ∑ j, A j (x j)`. -/
def piRowOp [Fintype κ] (A : κ → (E →L[𝕜] F)) : PiLp 2 (fun _ : κ ↦ E) →L[𝕜] F :=
  ∑ j : κ, A j ∘L PiLp.proj 2 (fun _ : κ ↦ E) j

/-- Definitional unfolding of `ContinuousLinearMap.piRowOp`. -/
theorem piRowOp_def [Fintype κ] (A : κ → (E →L[𝕜] F)) :
    piRowOp A = ∑ j : κ, A j ∘L PiLp.proj 2 (fun _ : κ ↦ E) j := rfl

@[simp, grind =] theorem piRowOp_apply [Fintype κ]
    (A : κ → (E →L[𝕜] F)) (x : PiLp 2 (fun _ : κ ↦ E)) :
    piRowOp A x = ∑ j : κ, A j (x j) := by simp [piRowOp]

@[grind =] theorem piRowOp_single [Fintype κ] [DecidableEq κ]
    (A : κ → (E →L[𝕜] F)) (j : κ) (x : E) :
    piRowOp A (PiLp.single 2 j x) = A j x := by
  rw [piRowOp_apply, Finset.sum_eq_single j]
  · simp
  · intro k _ hk; simp [hk]
  · intro hj; exact absurd (Finset.mem_univ j) hj

/-- Block operator `PiLp 2 (fun _ : κ ↦ E) →L[𝕜] PiLp 2 (fun _ : ι ↦ F)` assembled from
`A : ι → κ → (E →L[𝕜] F)` via `(piBlockOp A x) i = ∑ j, A i j (x j)`. -/
def piBlockOp [Fintype κ] (A : ι → κ → (E →L[𝕜] F)) :
    PiLp 2 (fun _ : κ ↦ E) →L[𝕜] PiLp 2 (fun _ : ι ↦ F) :=
  piColOp fun i ↦ piRowOp (A i)

/-- Definitional unfolding of `ContinuousLinearMap.piBlockOp`. -/
theorem piBlockOp_def [Fintype κ] (A : ι → κ → (E →L[𝕜] F)) :
    piBlockOp A = piColOp fun i ↦ piRowOp (A i) := rfl

@[simp, grind =] theorem piBlockOp_apply [Fintype κ]
    (A : ι → κ → (E →L[𝕜] F)) (x : PiLp 2 (fun _ : κ ↦ E)) (i : ι) :
    piBlockOp A x i = ∑ j : κ, A i j (x j) := by simp [piBlockOp]

@[grind =] theorem piBlockOp_single [Fintype κ] [DecidableEq κ]
    (A : ι → κ → (E →L[𝕜] F)) (j : κ) (x : E) (i : ι) :
    piBlockOp A (PiLp.single 2 j x) i = A i j x := by
  rw [piBlockOp_apply, Finset.sum_eq_single j]
  · simp
  · intro k _ hk; simp [hk]
  · intro hj; exact absurd (Finset.mem_univ j) hj

/-- The `(i, j)`-th block entry `E →L[𝕜] F` of
`T : PiLp 2 (fun _ : κ ↦ E) →L[𝕜] PiLp 2 (fun _ : ι ↦ F)`. -/
def piBlockEntry [DecidableEq κ]
    (T : PiLp 2 (fun _ : κ ↦ E) →L[𝕜] PiLp 2 (fun _ : ι ↦ F))
    (i : ι) (j : κ) : E →L[𝕜] F :=
  PiLp.proj 2 (fun _ : ι ↦ F) i ∘L T ∘L piSingleCLM (𝕜 := 𝕜) j

/-- Definitional unfolding of `ContinuousLinearMap.piBlockEntry`. -/
theorem piBlockEntry_def [DecidableEq κ]
    (T : PiLp 2 (fun _ : κ ↦ E) →L[𝕜] PiLp 2 (fun _ : ι ↦ F)) (i : ι) (j : κ) :
    piBlockEntry T i j = PiLp.proj 2 (fun _ : ι ↦ F) i ∘L T ∘L piSingleCLM (𝕜 := 𝕜) j := rfl

@[simp, grind =] theorem piBlockEntry_apply [DecidableEq κ]
    (T : PiLp 2 (fun _ : κ ↦ E) →L[𝕜] PiLp 2 (fun _ : ι ↦ F)) (i : ι) (j : κ) (x : E) :
    piBlockEntry T i j x = T (PiLp.single 2 j x) i := rfl

@[simp, grind =] theorem piBlockEntry_piBlockOp [Fintype κ] [DecidableEq κ]
    (A : ι → κ → (E →L[𝕜] F)) (i : ι) (j : κ) :
    piBlockEntry (piBlockOp A) i j = A i j := by
  ext x; rw [piBlockEntry_apply, piBlockOp_single]

private theorem piLp_sum_apply {η : Type*} (s : Finset η) (f : η → PiLp 2 (fun _ : κ ↦ E))
    (k : κ) : (∑ j ∈ s, f j) k = ∑ j ∈ s, f j k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private theorem piLp_eq_sum_single [Fintype κ] [DecidableEq κ] (x : PiLp 2 (fun _ : κ ↦ E)) :
    x = ∑ j : κ, PiLp.single 2 j (x j) := by
  ext k
  rw [piLp_sum_apply, Finset.sum_eq_single k]
  · simp
  · intro j _ hjk; simp [Ne.symm hjk]
  · intro hk; exact absurd (Finset.mem_univ k) hk

@[simp, grind =] theorem piBlockOp_piBlockEntry [Fintype κ] [DecidableEq κ]
    (T : PiLp 2 (fun _ : κ ↦ E) →L[𝕜] PiLp 2 (fun _ : ι ↦ F)) :
    piBlockOp (piBlockEntry T) = T := by
  ext x i
  rw [piBlockOp_apply]
  conv_rhs => rw [piLp_eq_sum_single x]
  rw [map_sum, piLp_sum_apply]; rfl

/-- Composition of block operators corresponds to block-matrix multiplication. -/
@[simp, grind =] theorem piBlockOp_comp [Fintype μ] [Fintype κ]
    (A : ι → μ → (F →L[𝕜] G)) (B : μ → κ → (E →L[𝕜] F)) :
    piBlockOp A ∘L piBlockOp B = piBlockOp fun i j ↦ ∑ m : μ, A i m ∘L B m j := by
  ext x i
  simp only [comp_apply, piBlockOp_apply, map_sum, sum_apply]
  rw [Finset.sum_comm]

end PiBlockDefs

section PiBlockContractions

variable {𝕜 κ α E F : Type*} [RCLike 𝕜] [Fintype κ]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]

/-- **Single-vector contractive column extension (operator form).** For `v : E` and `w : κ → F`,
`∑ k, ‖w k‖ ^ 2 ≤ ‖v‖ ^ 2` iff there exists a contraction `A : E →L[𝕜] PiLp 2 (fun _ : κ ↦ F)`
sending `v` to `WithLp.toLp 2 w`. -/
theorem exists_col_contraction_iff (v : E) (w : κ → F) :
    ∑ k : κ, ‖w k‖ ^ 2 ≤ ‖v‖ ^ 2 ↔
      ∃ A : E →L[𝕜] PiLp 2 (fun _ : κ ↦ F), ‖A‖ ≤ 1 ∧ A v = WithLp.toLp 2 w := by
  let u₁ : Unit → E := fun _ ↦ v
  let w₁ : Unit → PiLp 2 (fun _ : κ ↦ F) := fun _ ↦ WithLp.toLp 2 w
  have hgram : (∀ c : Unit → 𝕜, ‖∑ i, c i • w₁ i‖ ≤ ‖∑ i, c i • u₁ i‖) ↔
      ∑ k : κ, ‖w k‖ ^ 2 ≤ ‖v‖ ^ 2 := by
    refine ⟨fun h ↦ ?_, fun h c ↦ ?_⟩
    · have h1 := h (fun _ ↦ 1)
      simp only [Fintype.sum_unique, one_smul, u₁, w₁] at h1
      rwa [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), PiLp.norm_sq_eq_of_L2] at h1
    · simp only [Fintype.sum_unique, u₁, w₁, norm_smul]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      rwa [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), PiLp.norm_sq_eq_of_L2]
  have htfae : (∀ c : Unit → 𝕜, ‖∑ i, c i • w₁ i‖ ≤ ‖∑ i, c i • u₁ i‖) ↔
      ∃ A : E →L[𝕜] PiLp 2 (fun _ : κ ↦ F), ‖A‖ ≤ 1 ∧ ∀ i : Unit, A (u₁ i) = w₁ i :=
    (InnerProductSpace.gram_sub_posSemidef_tfae (𝕜 := 𝕜) u₁ w₁).out 2 3
  rw [← hgram, htfae]; simp [u₁, w₁]

/-- **Single-vector contractive column extension (family form).** For `v : E` and `w : κ → F`,
`∑ k, ‖w k‖ ^ 2 ≤ ‖v‖ ^ 2` iff there exists `A : κ → (E →L[𝕜] F)` with `‖piColOp A‖ ≤ 1` and
`∀ k, A k v = w k`. -/
theorem exists_piColOp_contraction_iff (v : E) (w : κ → F) :
    ∑ k : κ, ‖w k‖ ^ 2 ≤ ‖v‖ ^ 2 ↔
      ∃ A : κ → (E →L[𝕜] F), ‖piColOp A‖ ≤ 1 ∧ ∀ k : κ, A k v = w k := by
  rw [exists_col_contraction_iff (𝕜 := 𝕜) v w]
  refine ⟨?_, fun ⟨A, hAnorm, hAv⟩ ↦ ⟨piColOp A, hAnorm, by ext k; exact hAv k⟩⟩
  rintro ⟨T, hTnorm, hTv⟩
  refine ⟨fun k ↦ PiLp.proj 2 (fun _ : κ ↦ F) k ∘L T, by simpa using hTnorm, fun k ↦ ?_⟩
  simp only [comp_apply, PiLp.proj_apply, hTv]

omit [CompleteSpace E] in
private theorem inner_piLp_single_single [DecidableEq κ] (i j : κ) (x y : E) :
    ⟪(PiLp.single 2 i x : PiLp 2 (fun _ : κ ↦ E)), PiLp.single 2 j y⟫_𝕜 =
      if i = j then ⟪x, y⟫_𝕜 else 0 := by
  rw [PiLp.inner_apply]
  by_cases hij : i = j
  · subst hij
    rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hk; simp [hk]
    · intro h; exact absurd (Finset.mem_univ i) h
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hij)]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hk : k = i
    · subst hk; simp [hij]
    · simp [hk]

/-- **Square `κ × κ` block-contraction Gram-difference equivalence.** Given `u : α → E` and
`w : κ × κ × α → F`, there exists `A : κ → κ → (E →L[𝕜] F)` with `‖piBlockOp A‖ ≤ 1` and
`∀ i j q, A i j (u q) = w (i, j, q)` iff the `(κ × α) × (κ × α)` Gram-difference matrix is
positive semidefinite. -/
theorem exists_piBlockOp_contraction_iff [DecidableEq κ] [Finite α]
    (u : α → E) (w : κ × κ × α → F) :
    (∃ A : κ → κ → (E →L[𝕜] F), ‖piBlockOp A‖ ≤ 1 ∧ ∀ i j q, A i j (u q) = w (i, j, q)) ↔
      (Matrix.of fun p q : κ × α ↦
        (if p.1 = q.1 then ⟪u p.2, u q.2⟫_𝕜 else 0) -
          ∑ i : κ, ⟪w (i, p.1, p.2), w (i, q.1, q.2)⟫_𝕜).PosSemidef := by
  let U : κ × α → PiLp 2 (fun _ : κ ↦ E) := fun p ↦ PiLp.single 2 p.1 (u p.2)
  let W : κ × α → PiLp 2 (fun _ : κ ↦ F) := fun p ↦ WithLp.toLp 2 fun i ↦ w (i, p.1, p.2)
  have hmat : Matrix.gram 𝕜 U - Matrix.gram 𝕜 W = Matrix.of fun p q : κ × α ↦
      (if p.1 = q.1 then ⟪u p.2, u q.2⟫_𝕜 else 0) -
        ∑ i : κ, ⟪w (i, p.1, p.2), w (i, q.1, q.2)⟫_𝕜 := by
    ext p q
    simp only [Matrix.sub_apply, Matrix.gram_apply, Matrix.of_apply, U, W]
    rw [inner_piLp_single_single, PiLp.inner_apply]
  rw [← hmat, InnerProductSpace.gram_sub_posSemidef_iff_exists_contraction]
  refine ⟨?_, ?_⟩
  · rintro ⟨A, hAnorm, hA⟩
    exact ⟨piBlockOp A, hAnorm, fun p ↦ by ext i; rw [piBlockOp_single]; exact hA i p.1 p.2⟩
  · rintro ⟨T, hTnorm, hT⟩
    refine ⟨piBlockEntry T, by simpa using hTnorm, fun i j q ↦ ?_⟩
    simpa [U, W] using congr_arg (fun y : PiLp 2 (fun _ : κ ↦ F) ↦ y i) (hT (j, q))

/-- **Row `1 × κ` block-contraction Gram-difference equivalence.** Given `u : α → E` and
`w : κ × α → F`, there exists `A : κ → (E →L[𝕜] F)` with `‖piRowOp A‖ ≤ 1` and
`∀ k q, A k (u q) = w (k, q)` iff the `(κ × α) × (κ × α)` Gram-difference matrix is positive
semidefinite. -/
theorem exists_piRowOp_contraction_iff [DecidableEq κ] [Finite α]
    (u : α → E) (w : κ × α → F) :
    (∃ A : κ → (E →L[𝕜] F), ‖piRowOp A‖ ≤ 1 ∧ ∀ k q, A k (u q) = w (k, q)) ↔
      (Matrix.of fun p q : κ × α ↦
        (if p.1 = q.1 then ⟪u p.2, u q.2⟫_𝕜 else 0) - ⟪w p, w q⟫_𝕜).PosSemidef := by
  let U : κ × α → PiLp 2 (fun _ : κ ↦ E) := fun p ↦ PiLp.single 2 p.1 (u p.2)
  have hmat : Matrix.gram 𝕜 U - Matrix.gram 𝕜 w = Matrix.of fun p q : κ × α ↦
      (if p.1 = q.1 then ⟪u p.2, u q.2⟫_𝕜 else 0) - ⟪w p, w q⟫_𝕜 := by
    ext p q
    simp only [Matrix.sub_apply, Matrix.gram_apply, Matrix.of_apply, U]
    rw [inner_piLp_single_single]
  rw [← hmat, InnerProductSpace.gram_sub_posSemidef_iff_exists_contraction]
  refine ⟨?_, ?_⟩
  · rintro ⟨A, hAnorm, hA⟩
    exact ⟨piRowOp A, hAnorm, fun p ↦ by rw [piRowOp_single]; exact hA p.1 p.2⟩
  · rintro ⟨T, hTnorm, hT⟩
    refine ⟨fun k ↦ T ∘L piSingleCLM (𝕜 := 𝕜) k, ?_, fun k q ↦ hT (k, q)⟩
    have heq : piRowOp (fun k ↦ T ∘L piSingleCLM (𝕜 := 𝕜) k) = T := by
      ext x; rw [piRowOp_apply]; conv_rhs => rw [piLp_eq_sum_single x]
      rw [map_sum]; rfl
    rwa [heq]

/-- **Column `κ × 1` block-contraction Gram-difference equivalence.** Given `u : α → E` and
`w : κ × α → F`, there exists `A : κ → (E →L[𝕜] F)` with `‖piColOp A‖ ≤ 1` and
`∀ k q, A k (u q) = w (k, q)` iff the `α × α` Gram-difference matrix is positive semidefinite. -/
theorem exists_piColOp_family_contraction_iff [Finite α] (u : α → E) (w : κ × α → F) :
    (∃ A : κ → (E →L[𝕜] F), ‖piColOp A‖ ≤ 1 ∧ ∀ k q, A k (u q) = w (k, q)) ↔
      (Matrix.of fun q q' : α ↦
        ⟪u q, u q'⟫_𝕜 - ∑ k : κ, ⟪w (k, q), w (k, q')⟫_𝕜).PosSemidef := by
  let W : α → PiLp 2 (fun _ : κ ↦ F) := fun q ↦ WithLp.toLp 2 fun k ↦ w (k, q)
  have hmat : Matrix.gram 𝕜 u - Matrix.gram 𝕜 W = Matrix.of fun q q' : α ↦
      ⟪u q, u q'⟫_𝕜 - ∑ k : κ, ⟪w (k, q), w (k, q')⟫_𝕜 := by
    ext q q'; simp [Matrix.gram_apply, W, PiLp.inner_apply]
  rw [← hmat, InnerProductSpace.gram_sub_posSemidef_iff_exists_contraction]
  refine ⟨?_, ?_⟩
  · rintro ⟨A, hAnorm, hA⟩
    exact ⟨piColOp A, hAnorm, fun q ↦ by ext k; exact hA k q⟩
  · rintro ⟨T, hTnorm, hT⟩
    refine ⟨fun k ↦ PiLp.proj 2 (fun _ : κ ↦ F) k ∘L T, by simpa using hTnorm, fun k q ↦ ?_⟩
    simpa [W] using congr_arg (fun y : PiLp 2 (fun _ : κ ↦ F) ↦ y k) (hT q)

end PiBlockContractions

/-! ### Complex phase-rotation, AM–GM balancing, and variational operator-norm identities -/

section ComplexVariationalOpNorm

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- **Complex phase alignment.** For any `M : E →L[ℂ] F` and `u : F`, `v : E`, there exists
`θ : ℂ` with `‖θ‖ = 1`, `(⟪u, M (θ • v)⟫_ℂ).re = ‖⟪u, M v⟫_ℂ‖`, and `‖θ • v‖ = ‖v‖`. -/
theorem exists_unit_phase_re_inner_eq_norm (M : E →L[ℂ] F) (u : F) (v : E) :
    ∃ θ : ℂ, ‖θ‖ = 1 ∧ (⟪u, M (θ • v)⟫_ℂ).re = ‖⟪u, M v⟫_ℂ‖ ∧ ‖θ • v‖ = ‖v‖ := by
  by_cases h0 : ⟪u, M v⟫_ℂ = 0
  · exact ⟨1, by simp, by simp [h0], by simp⟩
  · let z : ℂ := ⟪u, M v⟫_ℂ
    let θ : ℂ := (‖z‖ : ℂ) / z
    have hnorm : ‖θ‖ = 1 := by
      simp only [θ, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_norm]
      exact div_self (norm_ne_zero_iff.mpr h0)
    refine ⟨θ, hnorm, ?_, by rw [norm_smul, hnorm, one_mul]⟩
    rw [map_smul, inner_smul_right]
    change (θ * z).re = ‖z‖
    rw [show θ * z = (‖z‖ : ℂ) from div_mul_cancel₀ _ h0, Complex.ofReal_re]

/-- **AM–GM norm balancing.** For any `M : E →L[ℂ] F` and `u : F`, `v : E` with
`‖u‖ ^ 2 + ‖v‖ ^ 2 ≤ 1`, there exist `u' : F`, `v' : E` with `‖u'‖ ^ 2 ≤ 1 / 2`,
`‖v'‖ ^ 2 ≤ 1 / 2`, and `‖⟪u, M v⟫_ℂ‖ ≤ ‖⟪u', M v'⟫_ℂ‖`. -/
theorem exists_balanced_norm_inner_le (M : E →L[ℂ] F) {u : F} {v : E}
    (huv : ‖u‖ ^ 2 + ‖v‖ ^ 2 ≤ 1) :
    ∃ (u' : F) (v' : E), ‖u'‖ ^ 2 ≤ 1 / 2 ∧ ‖v'‖ ^ 2 ≤ 1 / 2 ∧
      ‖⟪u, M v⟫_ℂ‖ ≤ ‖⟪u', M v'⟫_ℂ‖ := by
  by_cases hu : u = 0
  · exact ⟨0, 0, by norm_num, by norm_num, by simp [hu]⟩
  by_cases hv : v = 0
  · exact ⟨0, 0, by norm_num, by norm_num, by simp [hv]⟩
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let s : ℝ := (Real.sqrt 2)⁻¹
  have hs_nonneg : 0 ≤ s := by positivity
  have hs_sq : s ^ 2 = 1 / 2 := by
    rw [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), one_div]
  let u' : F := ((s / ‖u‖ : ℝ) : ℂ) • u
  let v' : E := ((s / ‖v‖ : ℝ) : ℂ) • v
  have hu'_norm : ‖u'‖ = s := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (div_nonneg hs_nonneg hu_pos.le),
      div_mul_cancel₀ _ hu_pos.ne']
  have hv'_norm : ‖v'‖ = s := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (div_nonneg hs_nonneg hv_pos.le),
      div_mul_cancel₀ _ hv_pos.ne']
  refine ⟨u', v', by rw [hu'_norm, hs_sq], by rw [hv'_norm, hs_sq], ?_⟩
  have hscale : 1 ≤ s ^ 2 / (‖u‖ * ‖v‖) := by
    rw [hs_sq, one_le_div (mul_pos hu_pos hv_pos)]
    nlinarith [sq_nonneg (‖u‖ - ‖v‖)]
  have hinner : ‖⟪u', M v'⟫_ℂ‖ = (s ^ 2 / (‖u‖ * ‖v‖)) * ‖⟪u, M v⟫_ℂ‖ := by
    simp only [u', v', map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
      norm_mul, Complex.norm_real, Real.norm_of_nonneg (div_nonneg hs_nonneg hu_pos.le),
      Real.norm_of_nonneg (div_nonneg hs_nonneg hv_pos.le)]
    ring
  rw [hinner]
  exact le_mul_of_one_le_left (norm_nonneg _) hscale

private lemma two_norm_inner_le_opNorm_of_sum_sq_le_one (M : E →L[ℂ] F)
    {u : F} {v : E} (huv : ‖u‖ ^ 2 + ‖v‖ ^ 2 ≤ 1) :
    2 * ‖⟪u, M v⟫_ℂ‖ ≤ ‖M‖ := by
  have h1 : ‖⟪u, M v⟫_ℂ‖ ≤ ‖M‖ * (‖u‖ * ‖v‖) := by
    calc ‖⟪u, M v⟫_ℂ‖ ≤ ‖u‖ * ‖M v‖ := norm_inner_le_norm u (M v)
      _ ≤ ‖u‖ * (‖M‖ * ‖v‖) := mul_le_mul_of_nonneg_left (M.le_opNorm v) (norm_nonneg u)
      _ = ‖M‖ * (‖u‖ * ‖v‖) := by ring
  have h2 : 2 * (‖u‖ * ‖v‖) ≤ 1 := by nlinarith [sq_nonneg (‖u‖ - ‖v‖)]
  nlinarith [norm_nonneg M]

/-- **Variational operator norm (unit-ball bilinear form).** For any `M : E →L[ℂ] F`,
`‖M‖ = sSup { r | ∃ u v, ‖u‖ ≤ 1 ∧ ‖v‖ ≤ 1 ∧ r = ‖⟪u, M v⟫_ℂ‖ }`. -/
theorem opNorm_eq_sSup_norm_inner_unit_ball (M : E →L[ℂ] F) :
    ‖M‖ = sSup {r : ℝ | ∃ (u : F) (v : E), ‖u‖ ≤ 1 ∧ ‖v‖ ≤ 1 ∧ r = ‖⟪u, M v⟫_ℂ‖} := by
  set S : Set ℝ := {r : ℝ | ∃ (u : F) (v : E), ‖u‖ ≤ 1 ∧ ‖v‖ ≤ 1 ∧ r = ‖⟪u, M v⟫_ℂ‖}
  have hne : S.Nonempty := ⟨0, 0, 0, by simp, by simp, by simp⟩
  have hle : ∀ r ∈ S, r ≤ ‖M‖ := by
    rintro _ ⟨u, v, hu, hv, rfl⟩
    calc ‖⟪u, M v⟫_ℂ‖ ≤ ‖u‖ * ‖M v‖ := norm_inner_le_norm u (M v)
      _ ≤ 1 * (‖M‖ * 1) := by
        gcongr; exact (M.le_opNorm v).trans (mul_le_mul_of_nonneg_left hv (norm_nonneg M))
      _ = ‖M‖ := by ring
  have hbdd : BddAbove S := ⟨‖M‖, hle⟩
  refine le_antisymm ?_ (csSup_le hne hle)
  refine opNorm_le_of_re_inner_le (le_csSup_of_le hbdd ⟨0, 0, by simp, by simp, by simp⟩ le_rfl)
    fun x y hx hy ↦ ?_
  calc (⟪M x, y⟫_ℂ).re = (⟪y, M x⟫_ℂ).re := by rw [← inner_conj_symm, Complex.conj_re]
    _ ≤ ‖⟪y, M x⟫_ℂ‖ := Complex.re_le_norm _
    _ ≤ sSup S := le_csSup hbdd ⟨y, x, hy.le, hx.le, rfl⟩

/-- **Variational operator norm (half-squared-norm ball).** For any `M : E →L[ℂ] F`,
`‖M‖ = sSup { r | ∃ u v, ‖u‖ ^ 2 ≤ 1 / 2 ∧ ‖v‖ ^ 2 ≤ 1 / 2 ∧ r = 2 * ‖⟪u, M v⟫_ℂ‖ }`. -/
theorem opNorm_eq_sSup_two_norm_inner_half (M : E →L[ℂ] F) :
    ‖M‖ = sSup {r : ℝ | ∃ (u : F) (v : E),
      ‖u‖ ^ 2 ≤ 1 / 2 ∧ ‖v‖ ^ 2 ≤ 1 / 2 ∧ r = 2 * ‖⟪u, M v⟫_ℂ‖} := by
  set S : Set ℝ := {r : ℝ | ∃ (u : F) (v : E),
    ‖u‖ ^ 2 ≤ 1 / 2 ∧ ‖v‖ ^ 2 ≤ 1 / 2 ∧ r = 2 * ‖⟪u, M v⟫_ℂ‖}
  have hle : ∀ r ∈ S, r ≤ ‖M‖ := fun _ ⟨_, _, hu, hv, hr⟩ ↦
    hr ▸ two_norm_inner_le_opNorm_of_sum_sq_le_one M (by linarith)
  have hbdd : BddAbove S := ⟨‖M‖, hle⟩
  refine le_antisymm ?_ (csSup_le ⟨0, 0, 0, by norm_num, by norm_num, by simp⟩ hle)
  rw [opNorm_eq_sSup_norm_inner_unit_ball]
  refine csSup_le ⟨0, 0, 0, by simp, by simp, by simp⟩ ?_
  rintro _ ⟨u, v, hu, hv, rfl⟩
  let s : ℝ := (Real.sqrt 2)⁻¹
  have hs_sq : s ^ 2 = 1 / 2 := by
    rw [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), one_div]
  let u' : F := (s : ℂ) • u
  let v' : E := (s : ℂ) • v
  have hu' : ‖u'‖ ^ 2 ≤ 1 / 2 := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity : 0 ≤ s), mul_pow, hs_sq]
    nlinarith [norm_nonneg u]
  have hv' : ‖v'‖ ^ 2 ≤ 1 / 2 := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity : 0 ≤ s), mul_pow, hs_sq]
    nlinarith [norm_nonneg v]
  have hval : 2 * ‖⟪u', M v'⟫_ℂ‖ = ‖⟪u, M v⟫_ℂ‖ := by
    simp only [u', v', map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
      norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity : 0 ≤ s)]
    calc 2 * (s * (s * ‖⟪u, M v⟫_ℂ‖)) = (2 * s ^ 2) * ‖⟪u, M v⟫_ℂ‖ := by ring
      _ = ‖⟪u, M v⟫_ℂ‖ := by rw [hs_sq]; ring
  exact hval ▸ le_csSup hbdd ⟨u', v', hu', hv', rfl⟩

/-- **Variational operator norm (unit-ball modulus form).** For any `M : E →L[ℂ] F`,
`‖M‖ = sSup { r | ∃ u v, ‖u‖ ^ 2 + ‖v‖ ^ 2 ≤ 1 ∧ r = 2 * ‖⟪u, M v⟫_ℂ‖ }`. -/
theorem opNorm_eq_sSup_two_norm_inner_sum_sq_le_one (M : E →L[ℂ] F) :
    ‖M‖ = sSup {r : ℝ | ∃ (u : F) (v : E), ‖u‖ ^ 2 + ‖v‖ ^ 2 ≤ 1 ∧ r = 2 * ‖⟪u, M v⟫_ℂ‖} := by
  set S : Set ℝ := {r : ℝ | ∃ (u : F) (v : E), ‖u‖ ^ 2 + ‖v‖ ^ 2 ≤ 1 ∧ r = 2 * ‖⟪u, M v⟫_ℂ‖}
  have hle : ∀ r ∈ S, r ≤ ‖M‖ := fun _ ⟨_, _, huv, hr⟩ ↦
    hr ▸ two_norm_inner_le_opNorm_of_sum_sq_le_one M huv
  refine le_antisymm ?_ (csSup_le ⟨0, 0, 0, by norm_num, by simp⟩ hle)
  rw [opNorm_eq_sSup_two_norm_inner_half]
  exact csSup_le ⟨0, 0, 0, by norm_num, by norm_num, by simp⟩ fun _ ⟨u, v, hu, hv, hr⟩ ↦
    hr ▸ le_csSup ⟨‖M‖, hle⟩ ⟨u, v, by linarith, rfl⟩

/-- **Variational operator norm (unit-ball real-part form).** For any `M : E →L[ℂ] F`,
`‖M‖ = sSup { r | ∃ u v, ‖u‖ ^ 2 + ‖v‖ ^ 2 ≤ 1 ∧ r = 2 * (⟪u, M v⟫_ℂ).re }`. -/
theorem opNorm_eq_sSup_two_re_inner_sum_sq_le_one (M : E →L[ℂ] F) :
    ‖M‖ = sSup {r : ℝ | ∃ (u : F) (v : E), ‖u‖ ^ 2 + ‖v‖ ^ 2 ≤ 1 ∧ r = 2 * (⟪u, M v⟫_ℂ).re} := by
  set S : Set ℝ := {r : ℝ | ∃ (u : F) (v : E), ‖u‖ ^ 2 + ‖v‖ ^ 2 ≤ 1 ∧ r = 2 * (⟪u, M v⟫_ℂ).re}
  have hle : ∀ r ∈ S, r ≤ ‖M‖ := fun _ ⟨u, v, huv, hr⟩ ↦ hr ▸
    (by linarith [Complex.re_le_norm ⟪u, M v⟫_ℂ, two_norm_inner_le_opNorm_of_sum_sq_le_one M huv])
  refine le_antisymm ?_ (csSup_le ⟨0, 0, 0, by norm_num, by simp⟩ hle)
  rw [opNorm_eq_sSup_two_norm_inner_sum_sq_le_one]
  refine csSup_le ⟨0, 0, 0, by norm_num, by simp⟩ ?_
  rintro _ ⟨u, v, huv, rfl⟩
  obtain ⟨θ, -, hre, hnorm⟩ := exists_unit_phase_re_inner_eq_norm M u v
  exact le_csSup ⟨‖M‖, hle⟩ ⟨u, θ • v, by rwa [hnorm], by rw [hre]⟩

end ComplexVariationalOpNorm

end ContinuousLinearMap

/-! ### Non-vacuity and obstruction witnesses on `EuclideanSpace 𝕜 (Fin 2)` -/

namespace InnerProductSpace

section Witnesses

variable {𝕜 : Type*} [RCLike 𝕜]

/-- Positive `Fin 2` witness: taking `u` to be the standard orthonormal basis of
`EuclideanSpace 𝕜 (Fin 2)` and `w = (2 : 𝕜)⁻¹ • u` yields a positive-semidefinite Gram difference
`Matrix.gram 𝕜 u - Matrix.gram 𝕜 w` and a contractive extension `A`. -/
theorem exists_gram_sub_posSemidef_fin_two :
    ∃ (u w : Fin 2 → EuclideanSpace 𝕜 (Fin 2)),
      (Matrix.gram 𝕜 u - Matrix.gram 𝕜 w).PosSemidef ∧
        ∃ A : EuclideanSpace 𝕜 (Fin 2) →L[𝕜] EuclideanSpace 𝕜 (Fin 2),
          ‖A‖ ≤ 1 ∧ ∀ i : Fin 2, A (u i) = w i := by
  let u : Fin 2 → EuclideanSpace 𝕜 (Fin 2) := fun i ↦ EuclideanSpace.single i (1 : 𝕜)
  let A : EuclideanSpace 𝕜 (Fin 2) →L[𝕜] EuclideanSpace 𝕜 (Fin 2) :=
    ((2 : 𝕜)⁻¹) • ContinuousLinearMap.id 𝕜 (EuclideanSpace 𝕜 (Fin 2))
  have hAnorm : ‖A‖ ≤ 1 := by
    have h2 : ‖(2 : 𝕜)⁻¹‖ = (2 : ℝ)⁻¹ := by
      rw [norm_inv, show (2 : 𝕜) = ((2 : ℕ) : 𝕜) by norm_num, RCLike.norm_natCast]; norm_num
    calc ‖A‖ = ‖(2 : 𝕜)⁻¹‖ * ‖ContinuousLinearMap.id 𝕜 (EuclideanSpace 𝕜 (Fin 2))‖ := norm_smul _ _
      _ ≤ (2 : ℝ)⁻¹ * 1 :=
        h2 ▸ mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le (by norm_num)
      _ ≤ 1 := by norm_num
  have hex : ∃ B : EuclideanSpace 𝕜 (Fin 2) →L[𝕜] EuclideanSpace 𝕜 (Fin 2),
      ‖B‖ ≤ 1 ∧ ∀ i : Fin 2, B (u i) = A (u i) := ⟨A, hAnorm, fun _ ↦ rfl⟩
  exact ⟨u, fun i ↦ A (u i), (gram_sub_posSemidef_iff_exists_contraction u _).mpr hex, hex⟩

/-- Negative `Fin 2` witness: taking `u` to be the standard orthonormal basis of
`EuclideanSpace 𝕜 (Fin 2)` and `w i = (2 : 𝕜) • u i` violates positive semidefiniteness of
`Matrix.gram 𝕜 u - Matrix.gram 𝕜 w` and admits no contractive extension `A`. -/
theorem exists_not_gram_sub_posSemidef_fin_two :
    ∃ (u w : Fin 2 → EuclideanSpace 𝕜 (Fin 2)),
      ¬ (Matrix.gram 𝕜 u - Matrix.gram 𝕜 w).PosSemidef ∧
        ¬ ∃ A : EuclideanSpace 𝕜 (Fin 2) →L[𝕜] EuclideanSpace 𝕜 (Fin 2),
          ‖A‖ ≤ 1 ∧ ∀ i : Fin 2, A (u i) = w i := by
  let u : Fin 2 → EuclideanSpace 𝕜 (Fin 2) := fun i ↦ EuclideanSpace.single i (1 : 𝕜)
  let w : Fin 2 → EuclideanSpace 𝕜 (Fin 2) := fun i ↦ (2 : 𝕜) • u i
  have hnot : ¬ (Matrix.gram 𝕜 u - Matrix.gram 𝕜 w).PosSemidef := by
    rw [gram_sub_posSemidef_iff_forall_norm_sum_le]
    intro h
    let c : Fin 2 → 𝕜 := Pi.single (0 : Fin 2) (1 : 𝕜)
    have h0 := h c
    have hsum (f : Fin 2 → EuclideanSpace 𝕜 (Fin 2)) : ∑ i : Fin 2, c i • f i = f 0 := by
      rw [Finset.sum_eq_single 0]
      · simp [c]
      · intro i _ hi; simp [c, Pi.single_eq_of_ne hi]
      · intro h0'; exact absurd (Finset.mem_univ 0) h0'
    rw [hsum u, hsum w, show w 0 = (2 : 𝕜) • u 0 from rfl, norm_smul] at h0
    have hu0 : ‖u 0‖ = 1 := by simp [u]
    have h2 : ‖(2 : 𝕜)‖ = 2 := by
      rw [show (2 : 𝕜) = ((2 : ℕ) : 𝕜) by norm_num, RCLike.norm_natCast]; norm_num
    rw [hu0, h2] at h0; linarith
  exact ⟨u, w, hnot, fun hex ↦ hnot ((gram_sub_posSemidef_iff_exists_contraction u w).mpr hex)⟩

end Witnesses

end InnerProductSpace
