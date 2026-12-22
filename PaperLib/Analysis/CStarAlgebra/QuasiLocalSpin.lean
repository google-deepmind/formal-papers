module

public import Mathlib.Algebra.Colimit.DirectLimit
public import PaperLib.Analysis.CStarAlgebra.QuasiLocalSpinExt
public import TauCeti.Analysis.CStarAlgebra.CStarMatrix
public import TauCeti.Analysis.CStarAlgebra.Completion
public import TauCeti.Analysis.CStarAlgebra.Matrix.Order
public import TauCeti.Analysis.CStarAlgebra.QuantumSpin.LocalAlgebra
public import TauCeti.Analysis.CStarAlgebra.State.Space

import Mathlib.Analysis.CStarAlgebra.Hom

/-!
# Quasi-Local Quantum Spin $C^*$-Algebras and Projective States

Constructs the unital quasi-local quantum spin $C^*$-algebra `CStarAlgebra.QuasiLocalSpin L S`
over an arbitrary site type `L` and finite single-site basis type `S` as the separated
$C^*$-completion of the algebraic direct limit `CStarAlgebra.QuasiLocalSpinAlg L S` of finite-region
matrix $C^*$-algebras `CStarMatrix (Λ → S) (Λ → S) ℂ` along tensor-unit inclusions
`CStarAlgebra.cstarSpinInclusion`, factoring onto the canonical carrier
`CStarAlgebra.QuasiLocalSpinAlgebra L S` in `PaperLib.Analysis.CStarAlgebra.QuasiLocalSpinExt`
when `Nonempty S`. Develops the normalized partial-trace conditional expectations
`CStarAlgebra.cstarSpinExpectation`, covariant site-embedding endomorphisms
`CStarAlgebra.quasiLocalSpinMap`, projective state extensions `CStarAlgebra.projectiveSpinState`,
canonical conditional-expectation extensions of local states `CStarAlgebra.localSpinStateExtend`,
and the local evaluation criterion for weak-* convergence on `TauCeti.stateSpace`.

## Main declarations

- **Local $C^*$-spin morphisms**: `cstarSpinInclusion`,
  `norm_cstarSpinInclusion`, `cstarSpinExpectation`, `cstarSpinExpectation_cstarSpinInclusion`.
- **Quasi-local $C^*$-algebra**: `QuasiLocalSpinAlg`, `QuasiLocalSpin`, `quasiLocalSpinEmbed`,
  `norm_quasiLocalSpinEmbed`, `commute_quasiLocalSpinEmbed_of_disjoint`,
  `dense_iUnion_range_quasiLocalSpinEmbed`, `dense_iUnion_range_quasiLocalSpinEmbed_of_exhausting`,
  `quasiLocalSpin_hom_ext`, `quasiLocalSpinLift`.
- **Covariant site embeddings**: `cstarSpinMapRegion`, `quasiLocalSpinMap`, `quasiLocalSpinMap_id`,
  `quasiLocalSpinMap_comp`, `quasiLocalSpinMap_isometry`.
- **Projective & extended states**: `IsProjectiveSpinStateSeq`, `projectiveSpinState`,
  `projectiveSpinState_mem_stateSpace`, `eq_projectiveSpinState_of_forall_embed`,
  `localSpinStateExtend`, `localSpinStateExtend_mem_stateSpace`,
  `tendsto_stateSpace_quasiLocalSpin_iff`.

## References

- O. Bratteli and D. W. Robinson, *Operator Algebras and Quantum Statistical Mechanics 2*,
  2nd ed., Springer, 1997, Section 6.2.1.
* Abdessatar Souissi, Amenallah Andolsi, *Dynamics of Matrix Product States in the Heisenberg
  Picture: Projectivity, Ergodicity, and Mixing*, arXiv:2503.06546 (2025) (source licensed under
  CC BY 4.0).
-/

public section
noncomputable section

open Filter UniformSpace
open scoped ComplexOrder Matrix Topology

universe u u' u'' v

namespace CStarAlgebra

/-! ### Section 1: Local $C^*$-Matrix Spin Algebras and Connecting Morphisms -/

section LocalMorphisms

section LocalInclusions

variable {L : Type u} {S : Type v} [DecidableEq L] [Fintype S] [DecidableEq S]

/-- Tensor-unit local $C^*$-algebra inclusion `A_Λ →⋆ₐ[ℂ] A_{Λ'}` (`x ↦ x ⊗ 1`) for
`Λ ⊆ Λ'`. -/
def cstarSpinInclusion {Λ Λ' : Finset L} (h : Λ ⊆ Λ') :
    CStarMatrix (Λ → S) (Λ → S) ℂ →⋆ₐ[ℂ] CStarMatrix (Λ' → S) (Λ' → S) ℂ :=
  (CStarMatrix.ofMatrixStarAlgEquiv.toStarAlgHom.comp (TauCeti.QuantumSpin.inclusion h)).comp
    CStarMatrix.ofMatrixStarAlgEquiv.symm.toStarAlgHom

/-- Definitional unfolding of `CStarAlgebra.cstarSpinInclusion`. -/
theorem cstarSpinInclusion_def {Λ Λ' : Finset L} (h : Λ ⊆ Λ') :
    cstarSpinInclusion (S := S) h =
      (CStarMatrix.ofMatrixStarAlgEquiv.toStarAlgHom.comp (TauCeti.QuantumSpin.inclusion h)).comp
        CStarMatrix.ofMatrixStarAlgEquiv.symm.toStarAlgHom := by
  rfl

/-- Evaluation of `CStarAlgebra.cstarSpinInclusion` via `CStarMatrix.ofMatrix`. -/
theorem cstarSpinInclusion_apply {Λ Λ' : Finset L} (h : Λ ⊆ Λ')
    (x : CStarMatrix (Λ → S) (Λ → S) ℂ) :
    cstarSpinInclusion h x =
      CStarMatrix.ofMatrix (TauCeti.QuantumSpin.inclusion h (CStarMatrix.ofMatrix.symm x)) := by
  rfl

@[simp]
theorem cstarSpinInclusion_ofMatrix {Λ Λ' : Finset L} (h : Λ ⊆ Λ')
    (M : Matrix (Λ → S) (Λ → S) ℂ) :
    cstarSpinInclusion h (CStarMatrix.ofMatrix M) =
      CStarMatrix.ofMatrix (TauCeti.QuantumSpin.inclusion h M) := by
  rfl

@[simp]
theorem ofMatrix_symm_cstarSpinInclusion {Λ Λ' : Finset L} (h : Λ ⊆ Λ')
    (x : CStarMatrix (Λ → S) (Λ → S) ℂ) :
    CStarMatrix.ofMatrix.symm (cstarSpinInclusion h x) =
      TauCeti.QuantumSpin.inclusion h (CStarMatrix.ofMatrix.symm x) := by
  rfl

@[simp]
theorem cstarSpinInclusion_self (Λ : Finset L) :
    cstarSpinInclusion (S := S) (subset_refl Λ) =
      StarAlgHom.id ℂ (CStarMatrix (Λ → S) (Λ → S) ℂ) := by
  ext x σ τ; simp [cstarSpinInclusion_apply]

@[simp]
theorem cstarSpinInclusion_cstarSpinInclusion {Λ Λ' Λ'' : Finset L}
    (h₁ : Λ ⊆ Λ') (h₂ : Λ' ⊆ Λ'') (x : CStarMatrix (Λ → S) (Λ → S) ℂ) :
    cstarSpinInclusion h₂ (cstarSpinInclusion h₁ x) =
      cstarSpinInclusion (h₁.trans h₂) x := by
  simp [cstarSpinInclusion_apply]

/-- Functoriality of `cstarSpinInclusion` under composition of region inclusions. -/
theorem cstarSpinInclusion_comp {Λ Λ' Λ'' : Finset L} (h₁ : Λ ⊆ Λ') (h₂ : Λ' ⊆ Λ'') :
    (cstarSpinInclusion (S := S) h₂).comp (cstarSpinInclusion h₁) =
      cstarSpinInclusion (h₁.trans h₂) :=
  StarAlgHom.ext (cstarSpinInclusion_cstarSpinInclusion h₁ h₂)

/-- For a nonempty single-site basis `S`, every local spin inclusion is injective. -/
theorem cstarSpinInclusion_injective [Nonempty S] {Λ Λ' : Finset L} (h : Λ ⊆ Λ') :
    Function.Injective (cstarSpinInclusion (S := S) h) := fun _ _ hxy ↦
  CStarMatrix.ofMatrix.symm.injective <| TauCeti.QuantumSpin.inclusion_injective h <|
    CStarMatrix.ofMatrix.injective hxy

/-- Every local spin inclusion is contractive in the $C^*$-operator norm. -/
theorem norm_cstarSpinInclusion_le {Λ Λ' : Finset L} (h : Λ ⊆ Λ')
    (x : CStarMatrix (Λ → S) (Λ → S) ℂ) :
    ‖cstarSpinInclusion h x‖ ≤ ‖x‖ :=
  NonUnitalStarAlgHom.norm_apply_le (cstarSpinInclusion h).toNonUnitalStarAlgHom x

/-- For a nonempty single-site basis `S`, every local spin inclusion preserves the operator norm. -/
theorem norm_cstarSpinInclusion [Nonempty S] {Λ Λ' : Finset L} (h : Λ ⊆ Λ')
    (x : CStarMatrix (Λ → S) (Λ → S) ℂ) :
    ‖cstarSpinInclusion h x‖ = ‖x‖ :=
  NonUnitalStarAlgHom.norm_map (cstarSpinInclusion h).toNonUnitalStarAlgHom
    (cstarSpinInclusion_injective h) x

end LocalInclusions

section LocalExpectations

variable {L : Type u} {S : Type v} [DecidableEq L] [Fintype S]

/-- Normalized partial-trace conditional expectation `A_{Λ'} →ₚ[ℂ] A_Λ` for `Λ ⊆ Λ'`. -/
def cstarSpinExpectation {Λ Λ' : Finset L} (h : Λ ⊆ Λ') :
    CStarMatrix (Λ' → S) (Λ' → S) ℂ →ₚ[ℂ] CStarMatrix (Λ → S) (Λ → S) ℂ :=
  PositiveLinearMap.mk₀
    (((CStarMatrix.ofMatrixₗ : Matrix (Λ → S) (Λ → S) ℂ ≃ₗ[ℂ]
        CStarMatrix (Λ → S) (Λ → S) ℂ).toLinearMap.comp
      (TauCeti.QuantumSpin.expectation (S := S) h)).comp
        (CStarMatrix.ofMatrixₗ : Matrix (Λ' → S) (Λ' → S) ℂ ≃ₗ[ℂ]
          CStarMatrix (Λ' → S) (Λ' → S) ℂ).symm.toLinearMap)
    (fun _ hx ↦ CStarMatrix.nonneg_iff_posSemidef.mpr
      ((CStarMatrix.nonneg_iff_posSemidef.mp hx).quantumSpinExpectation h))

/-- Definitional unfolding of `CStarAlgebra.cstarSpinExpectation`. -/
theorem cstarSpinExpectation_def {Λ Λ' : Finset L} (h : Λ ⊆ Λ') :
    cstarSpinExpectation (S := S) h =
      PositiveLinearMap.mk₀
        (((CStarMatrix.ofMatrixₗ : Matrix (Λ → S) (Λ → S) ℂ ≃ₗ[ℂ]
            CStarMatrix (Λ → S) (Λ → S) ℂ).toLinearMap.comp
          (TauCeti.QuantumSpin.expectation (S := S) h)).comp
            (CStarMatrix.ofMatrixₗ : Matrix (Λ' → S) (Λ' → S) ℂ ≃ₗ[ℂ]
              CStarMatrix (Λ' → S) (Λ' → S) ℂ).symm.toLinearMap)
        (fun _ hx ↦ CStarMatrix.nonneg_iff_posSemidef.mpr
          ((CStarMatrix.nonneg_iff_posSemidef.mp hx).quantumSpinExpectation h)) := by
  rfl

/-- Evaluation of `CStarAlgebra.cstarSpinExpectation` via `CStarMatrix.ofMatrix`. -/
theorem cstarSpinExpectation_apply {Λ Λ' : Finset L} (h : Λ ⊆ Λ')
    (x : CStarMatrix (Λ' → S) (Λ' → S) ℂ) :
    cstarSpinExpectation h x =
      CStarMatrix.ofMatrix (TauCeti.QuantumSpin.expectation h (CStarMatrix.ofMatrix.symm x)) := by
  rfl

@[simp]
theorem cstarSpinExpectation_ofMatrix {Λ Λ' : Finset L} (h : Λ ⊆ Λ')
    (M : Matrix (Λ' → S) (Λ' → S) ℂ) :
    cstarSpinExpectation h (CStarMatrix.ofMatrix M) =
      CStarMatrix.ofMatrix (TauCeti.QuantumSpin.expectation h M) := by
  rfl

@[simp]
theorem ofMatrix_symm_cstarSpinExpectation {Λ Λ' : Finset L} (h : Λ ⊆ Λ')
    (x : CStarMatrix (Λ' → S) (Λ' → S) ℂ) :
    CStarMatrix.ofMatrix.symm (cstarSpinExpectation h x) =
      TauCeti.QuantumSpin.expectation h (CStarMatrix.ofMatrix.symm x) := by
  rfl

@[simp]
theorem cstarSpinExpectation_self {Λ : Finset L} (x : CStarMatrix (Λ → S) (Λ → S) ℂ) :
    cstarSpinExpectation (subset_refl Λ) x = x := by
  simp [cstarSpinExpectation_apply]

@[simp]
theorem cstarSpinExpectation_cstarSpinExpectation {Λ Λ' Λ'' : Finset L} (h₁ : Λ ⊆ Λ')
    (h₂ : Λ' ⊆ Λ'') (x : CStarMatrix (Λ'' → S) (Λ'' → S) ℂ) :
    cstarSpinExpectation h₁ (cstarSpinExpectation h₂ x) =
      cstarSpinExpectation (h₁.trans h₂) x := by
  simp [cstarSpinExpectation_apply]

@[simp]
theorem cstarSpinExpectation_one [DecidableEq S] [Nonempty S] {Λ Λ' : Finset L} (h : Λ ⊆ Λ') :
    cstarSpinExpectation h (1 : CStarMatrix (Λ' → S) (Λ' → S) ℂ) = 1 := by
  apply CStarMatrix.ofMatrix.symm.injective
  rw [ofMatrix_symm_cstarSpinExpectation]
  exact TauCeti.QuantumSpin.expectation_one h

@[simp]
theorem cstarSpinExpectation_cstarSpinInclusion [DecidableEq S] [Nonempty S] {Λ Λ' : Finset L}
    (h : Λ ⊆ Λ') (x : CStarMatrix (Λ → S) (Λ → S) ℂ) :
    cstarSpinExpectation h (cstarSpinInclusion h x) = x := by
  simp [cstarSpinExpectation_apply]

/-- Conditional expectation onto an intermediate region `Λ ⊆ Λ' ⊆ Λ''` acts as the inclusion
`cstarSpinInclusion h₁` on observables localized in `Λ`. -/
theorem cstarSpinExpectation_cstarSpinInclusion_of_subset [DecidableEq S] [Nonempty S]
    {Λ Λ' Λ'' : Finset L} (h₁ : Λ ⊆ Λ') (h₂ : Λ' ⊆ Λ'') (h : Λ ⊆ Λ'')
    (x : CStarMatrix (Λ → S) (Λ → S) ℂ) :
    cstarSpinExpectation h₂ (cstarSpinInclusion h x) = cstarSpinInclusion h₁ x := by
  rw [show h = h₁.trans h₂ from rfl, ← cstarSpinInclusion_cstarSpinInclusion h₁ h₂,
    cstarSpinExpectation_cstarSpinInclusion]

end LocalExpectations
end LocalMorphisms

/-! ### Section 2: Algebraic Direct Limit and the Quasi-Local Spin $C^*$-Algebra -/

section QuasiLocalAlgebra

/-- The local spin $C^*$-algebras form a directed system indexed by `Finset L`. -/
instance instDirectedSystemCStarSpinInclusion (L : Type u) (S : Type v) [DecidableEq L]
    [Fintype S] [DecidableEq S] :
    DirectedSystem (fun Λ : Finset L ↦ CStarMatrix (Λ → S) (Λ → S) ℂ)
      (fun _ _ h ↦ ⇑(cstarSpinInclusion (S := S) h)) where
  map_self _ _ := by simp
  map_map _ _ _ h₁ h₂ x := cstarSpinInclusion_cstarSpinInclusion h₁ h₂ x

/-- Algebraic direct limit $\varinjlim_{\Lambda} \mathcal{A}_\Lambda$ of the local spin
matrix $C^*$-algebras over finite regions `Λ : Finset L`, prior to norm completion. -/
abbrev QuasiLocalSpinAlg (L : Type u) (S : Type v) [DecidableEq L] [Fintype S]
    [DecidableEq S] : Type (max u v) :=
  _root_.DirectLimit (fun Λ : Finset L ↦ CStarMatrix (Λ → S) (Λ → S) ℂ)
    (fun _ _ h ↦ cstarSpinInclusion (S := S) h)

section StageSeminorm

variable {L : Type u} {S : Type v} [DecidableEq L] [Fintype S] [DecidableEq S]

private noncomputable def spinStageSeminorm {Λ : Finset L}
    (x : CStarMatrix (Λ → S) (Λ → S) ℂ) : ℝ :=
  ⨅ Λ' : {Λ' : Finset L // Λ ⊆ Λ'}, ‖cstarSpinInclusion Λ'.property x‖

private lemma bddBelow_spinStageNorm {Λ : Finset L} (x : CStarMatrix (Λ → S) (Λ → S) ℂ) :
    BddBelow
      (Set.range fun Λ' : {Λ' : Finset L // Λ ⊆ Λ'} ↦ ‖cstarSpinInclusion Λ'.property x‖) :=
  ⟨0, by rintro _ ⟨_, rfl⟩; exact norm_nonneg _⟩

private lemma spinStageSeminorm_le_norm {Λ : Finset L}
    (x : CStarMatrix (Λ → S) (Λ → S) ℂ) :
    spinStageSeminorm x ≤ ‖x‖ := by
  simpa [spinStageSeminorm] using ciInf_le (bddBelow_spinStageNorm x) ⟨Λ, subset_refl Λ⟩

private lemma tendsto_spinStageNormNet {Λ : Finset L} (x : CStarMatrix (Λ → S) (Λ → S) ℂ) :
    Tendsto (fun Λ' : Finset L ↦ if h : Λ ⊆ Λ' then ‖cstarSpinInclusion h x‖ else 0)
      atTop (𝓝 (spinStageSeminorm x)) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  have : Nonempty {Λ' : Finset L // Λ ⊆ Λ'} := ⟨⟨Λ, subset_refl Λ⟩⟩
  obtain ⟨⟨Λ₀, hΛ₀⟩, hΛ₀_lt⟩ :=
    exists_lt_of_ciInf_lt (lt_add_of_pos_right (spinStageSeminorm x) hε)
  refine ⟨Λ₀, fun Λ' hΛ' ↦ ?_⟩
  have hsub : Λ ⊆ Λ' := hΛ₀.trans hΛ'
  have hlo : spinStageSeminorm x ≤ ‖cstarSpinInclusion hsub x‖ :=
    ciInf_le (bddBelow_spinStageNorm x) ⟨Λ', hsub⟩
  have hhi : ‖cstarSpinInclusion hsub x‖ ≤ ‖cstarSpinInclusion hΛ₀ x‖ := by
    rw [← cstarSpinInclusion_cstarSpinInclusion hΛ₀ hΛ' x]
    exact norm_cstarSpinInclusion_le hΛ' _
  simp only [hsub, ↓reduceDIte, Real.dist_eq]
  rw [abs_of_nonneg (sub_nonneg.mpr hlo)]; linarith

private lemma spinStageSeminorm_inclusion {Λ₁ Λ₂ : Finset L} (h : Λ₁ ⊆ Λ₂)
    (x : CStarMatrix (Λ₁ → S) (Λ₁ → S) ℂ) :
    spinStageSeminorm (cstarSpinInclusion h x) = spinStageSeminorm x :=
  tendsto_nhds_unique (tendsto_spinStageNormNet (cstarSpinInclusion h x)) <|
    (tendsto_spinStageNormNet x).congr' <|
      eventually_atTop.mpr ⟨Λ₂, fun _ h₂ ↦ by
        simp only [show Λ₂ ⊆ _ from h₂, h.trans h₂, ↓reduceDIte,
          cstarSpinInclusion_cstarSpinInclusion]⟩

private lemma spinStageSeminorm_zero (Λ : Finset L) :
    spinStageSeminorm (0 : CStarMatrix (Λ → S) (Λ → S) ℂ) = 0 :=
  tendsto_nhds_unique (tendsto_spinStageNormNet (0 : CStarMatrix (Λ → S) (Λ → S) ℂ)) <|
    tendsto_const_nhds.congr' <|
      eventually_atTop.mpr ⟨Λ, fun _ h ↦ by
        simp only [show Λ ⊆ _ from h, ↓reduceDIte, map_zero, norm_zero]⟩

end StageSeminorm

namespace QuasiLocalSpinAlg

/-- Canonical region inclusion
`CStarMatrix (Λ → S) (Λ → S) ℂ →⋆ₐ[ℂ] QuasiLocalSpinAlg L S`. -/
def ofRegion {L : Type u} {S : Type v} [DecidableEq L] [Fintype S] [DecidableEq S]
    (Λ : Finset L) :
    CStarMatrix (Λ → S) (Λ → S) ℂ →⋆ₐ[ℂ] QuasiLocalSpinAlg L S where
  __ := DirectLimit.Algebra.of (fun Δ : Finset L ↦ CStarMatrix (Δ → S) (Δ → S) ℂ)
    (fun _ _ h ↦ cstarSpinInclusion (S := S) h) Λ
  map_star' _ := rfl

@[simp]
theorem ofRegion_cstarSpinInclusion {L : Type u} {S : Type v} [DecidableEq L] [Fintype S]
    [DecidableEq S] {Λ Λ' : Finset L} (h : Λ ⊆ Λ')
    (x : CStarMatrix (Λ → S) (Λ → S) ℂ) :
    ofRegion Λ' (cstarSpinInclusion h x) = ofRegion Λ x :=
  (DirectLimit.Algebra.of_f (R := ℂ)
    (G := fun Δ : Finset L ↦ CStarMatrix (Δ → S) (Δ → S) ℂ)
    (f := fun _ _ h ↦ cstarSpinInclusion (S := S) h) h x)

/-- Underlying asymptotic $C^*$-seminorm function on `QuasiLocalSpinAlg L S`. -/
def algNorm {L : Type u} {S : Type v} [DecidableEq L] [Fintype S] [DecidableEq S] :
    QuasiLocalSpinAlg L S → ℝ :=
  DirectLimit.lift (fun _ _ h ↦ cstarSpinInclusion (S := S) h)
    (fun _ x ↦ spinStageSeminorm x)
    fun _ _ h x ↦ (spinStageSeminorm_inclusion h x).symm

/-- Asymptotic $C^*$-seminorm on `QuasiLocalSpinAlg L S`. -/
noncomputable instance instNorm (L : Type u) (S : Type v) [DecidableEq L] [Fintype S]
    [DecidableEq S] : Norm (QuasiLocalSpinAlg L S) where
  norm := algNorm

private lemma norm_mk_alg {L : Type u} {S : Type v} [DecidableEq L] [Fintype S]
    [DecidableEq S] (Λ : Finset L) (a : CStarMatrix (Λ → S) (Λ → S) ℂ) :
    ‖(⟦⟨Λ, a⟩⟧ : QuasiLocalSpinAlg L S)‖ = spinStageSeminorm a :=
  rfl

private lemma norm_zero_alg {L : Type u} {S : Type v} [DecidableEq L] [Fintype S]
    [DecidableEq S] : ‖(0 : QuasiLocalSpinAlg L S)‖ = 0 := by
  rw [DirectLimit.zero_def (f := fun _ _ h ↦ cstarSpinInclusion (S := S) h) (∅ : Finset L),
    norm_mk_alg]
  exact spinStageSeminorm_zero ∅

private lemma norm_add_le_alg {L : Type u} {S : Type v} [DecidableEq L] [Fintype S]
    [DecidableEq S] (x y : QuasiLocalSpinAlg L S) : ‖x + y‖ ≤ ‖x‖ + ‖y‖ := by
  induction x, y using DirectLimit.induction₂ with
  | ih Λ a b =>
    rw [DirectLimit.add_def, norm_mk_alg, norm_mk_alg, norm_mk_alg]
    exact le_of_tendsto_of_tendsto (tendsto_spinStageNormNet (a + b))
      ((tendsto_spinStageNormNet a).add (tendsto_spinStageNormNet b)) <|
      eventually_atTop.mpr ⟨Λ, fun _ h ↦ by
        simp only [show Λ ⊆ _ from h, ↓reduceDIte, map_add]
        exact norm_add_le _ _⟩

private lemma norm_neg_alg {L : Type u} {S : Type v} [DecidableEq L] [Fintype S]
    [DecidableEq S] (x : QuasiLocalSpinAlg L S) : ‖-x‖ = ‖x‖ := by
  induction x using DirectLimit.induction with
  | ih Λ a =>
    rw [DirectLimit.neg_def, norm_mk_alg, norm_mk_alg]
    exact tendsto_nhds_unique (tendsto_spinStageNormNet (-a)) <|
      (tendsto_spinStageNormNet a).congr' <|
        eventually_atTop.mpr ⟨Λ, fun _ h ↦ by
          simp only [show Λ ⊆ _ from h, ↓reduceDIte, map_neg, norm_neg]⟩

/-- Seminormed additive commutative group structure on `QuasiLocalSpinAlg L S`. -/
noncomputable instance instSeminormedAddCommGroup (L : Type u) (S : Type v) [DecidableEq L]
    [Fintype S] [DecidableEq S] : SeminormedAddCommGroup (QuasiLocalSpinAlg L S) where
  __ : AddCommGroup (QuasiLocalSpinAlg L S) := inferInstance
  __ : Norm (QuasiLocalSpinAlg L S) := inferInstance
  dist x y := ‖-x + y‖
  dist_eq _ _ := rfl
  dist_self x := by rw [neg_add_cancel, norm_zero_alg]
  dist_comm x y := by
    have h : -x + y = -(-y + x) := by abel
    rw [h, norm_neg_alg]
  dist_triangle x y z := by
    have h : -x + z = (-x + y) + (-y + z) := by abel
    rw [h]
    exact norm_add_le_alg (-x + y) (-y + z)
  edist_dist _ _ := ENNReal.coe_nnreal_eq _

/-- Seminormed ring structure on `QuasiLocalSpinAlg L S`. -/
noncomputable instance instSeminormedRing (L : Type u) (S : Type v) [DecidableEq L] [Fintype S]
    [DecidableEq S] : SeminormedRing (QuasiLocalSpinAlg L S) where
  __ : SeminormedAddCommGroup (QuasiLocalSpinAlg L S) := inferInstance
  __ : Ring (QuasiLocalSpinAlg L S) := inferInstance
  dist_eq _ _ := rfl
  norm_mul_le := DirectLimit.induction₂ _ fun Λ a b ↦ by
    rw [DirectLimit.mul_def, norm_mk_alg, norm_mk_alg, norm_mk_alg]
    exact le_of_tendsto_of_tendsto (tendsto_spinStageNormNet (a * b))
      ((tendsto_spinStageNormNet a).mul (tendsto_spinStageNormNet b)) <|
      eventually_atTop.mpr ⟨Λ, fun _ h ↦ by
        simp only [show Λ ⊆ _ from h, ↓reduceDIte, map_mul]
        exact norm_mul_le _ _⟩

/-- Complex normed space structure on `QuasiLocalSpinAlg L S`. -/
noncomputable instance instNormedSpace (L : Type u) (S : Type v) [DecidableEq L] [Fintype S]
    [DecidableEq S] : NormedSpace ℂ (QuasiLocalSpinAlg L S) where
  __ : Module ℂ (QuasiLocalSpinAlg L S) := inferInstance
  norm_smul_le c := DirectLimit.induction _ fun Λ a ↦ by
    rw [DirectLimit.smul_def, norm_mk_alg, norm_mk_alg]
    exact (tendsto_nhds_unique (tendsto_spinStageNormNet (c • a)) <|
      ((tendsto_spinStageNormNet a).const_mul ‖c‖).congr' <|
        eventually_atTop.mpr ⟨Λ, fun _ h ↦ by
          simp only [show Λ ⊆ _ from h, ↓reduceDIte, map_smul, norm_smul]⟩).le

/-- Uniform continuity of scalar multiplication on `QuasiLocalSpinAlg L S`. -/
instance instUniformContinuousConstSMul (L : Type u) (S : Type v) [DecidableEq L] [Fintype S]
    [DecidableEq S] : UniformContinuousConstSMul ℂ (QuasiLocalSpinAlg L S) where
  uniformContinuous_const_smul c := (LipschitzWith.of_dist_le_mul (K := ‖c‖₊) fun x y ↦ by
    rw [dist_eq_norm, dist_eq_norm, ← smul_sub]; exact norm_smul_le c (x - y)).uniformContinuous

/-- Isometric involution on `QuasiLocalSpinAlg L S`. -/
instance instNormedStarGroup (L : Type u) (S : Type v) [DecidableEq L] [Fintype S]
    [DecidableEq S] : NormedStarGroup (QuasiLocalSpinAlg L S) where
  norm_star_le := DirectLimit.induction _ fun Λ a ↦ by
    rw [DirectLimit.star_def, norm_mk_alg, norm_mk_alg]
    exact (tendsto_nhds_unique (tendsto_spinStageNormNet (star a)) <|
      (tendsto_spinStageNormNet a).congr' <|
        eventually_atTop.mpr ⟨Λ, fun _ h ↦ by
          simp only [show Λ ⊆ _ from h, ↓reduceDIte, map_star, norm_star]⟩).le

private lemma norm_star_mul_self {L : Type u} {S : Type v} [DecidableEq L] [Fintype S]
    [DecidableEq S] (x : QuasiLocalSpinAlg L S) :
    ‖star x * x‖ = ‖x‖ * ‖x‖ := by
  induction x using DirectLimit.induction with
  | ih Λ a =>
    rw [DirectLimit.star_def, DirectLimit.mul_def, norm_mk_alg, norm_mk_alg]
    exact tendsto_nhds_unique (tendsto_spinStageNormNet (star a * a)) <|
      ((tendsto_spinStageNormNet a).mul (tendsto_spinStageNormNet a)).congr' <|
        eventually_atTop.mpr ⟨Λ, fun _ h ↦ by
          simp only [show Λ ⊆ _ from h, ↓reduceDIte, map_mul, map_star,
            CStarRing.norm_star_mul_self]⟩

end QuasiLocalSpinAlg

/-- The unital quasi-local quantum spin $C^*$-algebra $\mathcal{A}_L$ over site type `L` and
finite single-site basis `S`, defined as the separated uniform completion of
`QuasiLocalSpinAlg L S` in its asymptotic $C^*$-seminorm. -/
abbrev QuasiLocalSpin (L : Type u) (S : Type v) [DecidableEq L] [Fintype S]
    [DecidableEq S] : Type (max u v) :=
  UniformSpace.Completion (QuasiLocalSpinAlg L S)

/-- Normed complex algebra structure on `QuasiLocalSpin L S`. -/
instance instNormedAlgebraQuasiLocalSpin (L : Type u) (S : Type v) [DecidableEq L] [Fintype S]
    [DecidableEq S] : NormedAlgebra ℂ (QuasiLocalSpin L S) where
  __ : Algebra ℂ (QuasiLocalSpin L S) := inferInstance
  norm_smul_le := norm_smul_le

/-- $C^*$-ring structure on `QuasiLocalSpin L S`. -/
instance instCStarRingQuasiLocalSpin (L : Type u) (S : Type v) [DecidableEq L] [Fintype S]
    [DecidableEq S] : CStarRing (QuasiLocalSpin L S) :=
  Completion.cstarRing fun x ↦ (QuasiLocalSpinAlg.norm_star_mul_self x).ge

/-- Complex $*$-module structure on `QuasiLocalSpin L S`. -/
instance instStarModuleQuasiLocalSpin (L : Type u) (S : Type v) [DecidableEq L] [Fintype S]
    [DecidableEq S] : StarModule ℂ (QuasiLocalSpin L S) where
  star_smul c x := by
    induction x using Completion.induction_on with
    | hp =>
      exact isClosed_eq (continuous_star.comp (continuous_const_smul c))
        ((continuous_const_smul (star c)).comp continuous_star)
    | ih a =>
      rw [← Completion.coe_smul, ← Completion.coe_star, ← Completion.coe_star,
        ← Completion.coe_smul, star_smul]

/-- Unital complex $C^*$-algebra structure on `QuasiLocalSpin L S`. -/
instance instCStarAlgebraQuasiLocalSpin (L : Type u) (S : Type v) [DecidableEq L] [Fintype S]
    [DecidableEq S] : CStarAlgebra (QuasiLocalSpin L S) where

/-- Spectral partial order on `QuasiLocalSpin L S`. -/
instance instPartialOrderQuasiLocalSpin (L : Type u) (S : Type v) [DecidableEq L] [Fintype S]
    [DecidableEq S] : PartialOrder (QuasiLocalSpin L S) :=
  CStarAlgebra.spectralOrder (QuasiLocalSpin L S)

/-- Spectral star-ordered ring structure on `QuasiLocalSpin L S`. -/
instance instStarOrderedRingQuasiLocalSpin (L : Type u) (S : Type v) [DecidableEq L]
    [Fintype S] [DecidableEq S] : StarOrderedRing (QuasiLocalSpin L S) :=
  CStarAlgebra.spectralOrderedRing (QuasiLocalSpin L S)

section EmbedAndCocone

variable {L : Type u} {S : Type v} [DecidableEq L] [Fintype S] [DecidableEq S]

private lemma completion_ext_un {Y : Type*} [UniformSpace Y] [T2Space Y] [CompleteSpace Y]
    {f : QuasiLocalSpinAlg L S → Y} (hf : UniformContinuous f)
    {op₁ : QuasiLocalSpin L S → QuasiLocalSpin L S} {op₂ : Y → Y}
    (h1 : Continuous op₁) (h2 : Continuous op₂)
    (hfg : ∀ u : QuasiLocalSpinAlg L S, Completion.extension f (op₁ u) = op₂ (f u))
    (x : QuasiLocalSpin L S) :
    Completion.extension f (op₁ x) = op₂ (Completion.extension f x) := by
  induction x using Completion.induction_on with
  | hp =>
    exact isClosed_eq (Completion.continuous_extension.comp h1)
      (h2.comp Completion.continuous_extension)
  | ih u => rw [hfg u, Completion.extension_coe hf]

private lemma completion_ext_bin {Y : Type*} [UniformSpace Y] [T2Space Y] [CompleteSpace Y]
    {f : QuasiLocalSpinAlg L S → Y} (hf : UniformContinuous f)
    {op₁ : QuasiLocalSpin L S → QuasiLocalSpin L S → QuasiLocalSpin L S}
    {op₂ : Y → Y → Y}
    (h1 : Continuous fun p : QuasiLocalSpin L S × QuasiLocalSpin L S ↦ op₁ p.1 p.2)
    (h2 : Continuous fun p : Y × Y ↦ op₂ p.1 p.2)
    (hfg : ∀ u v : QuasiLocalSpinAlg L S, Completion.extension f (op₁ u v) = op₂ (f u) (f v))
    (x y : QuasiLocalSpin L S) :
    Completion.extension f (op₁ x y) =
      op₂ (Completion.extension f x) (Completion.extension f y) := by
  induction x, y using Completion.induction_on₂ with
  | hp =>
    exact isClosed_eq (Completion.continuous_extension.comp h1)
      (h2.comp ((Completion.continuous_extension.comp continuous_fst).prodMk
        (Completion.continuous_extension.comp continuous_snd)))
  | ih u v => rw [hfg u v, Completion.extension_coe hf, Completion.extension_coe hf]

/-- Canonical unital $*$-homomorphism embedding the local matrix $C^*$-algebra of a finite region
`Λ : Finset L` into `QuasiLocalSpin L S`. -/
def quasiLocalSpinEmbed (Λ : Finset L) :
    CStarMatrix (Λ → S) (Λ → S) ℂ →⋆ₐ[ℂ] QuasiLocalSpin L S where
  toFun x := (QuasiLocalSpinAlg.ofRegion Λ x : QuasiLocalSpin L S)
  map_one' := by rw [map_one]; exact Completion.coe_one (α := QuasiLocalSpinAlg L S)
  map_mul' _ _ := by rw [map_mul]; exact Completion.coe_mul _ _
  map_zero' := by rw [map_zero]; exact Completion.coe_zero (α := QuasiLocalSpinAlg L S)
  map_add' _ _ := by rw [map_add]; exact Completion.coe_add _ _
  commutes' c := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, map_smul, map_one,
      Completion.coe_smul, Completion.coe_one (α := QuasiLocalSpinAlg L S)]
  map_star' _ := by rw [map_star]; exact Completion.coe_star _

/-- Definitional unfolding of `CStarAlgebra.quasiLocalSpinEmbed`. -/
theorem quasiLocalSpinEmbed_def (Λ : Finset L) (x : CStarMatrix (Λ → S) (Λ → S) ℂ) :
    quasiLocalSpinEmbed Λ x = (QuasiLocalSpinAlg.ofRegion Λ x : QuasiLocalSpin L S) := by
  rfl

@[simp]
theorem quasiLocalSpinEmbed_cstarSpinInclusion {Λ Λ' : Finset L} (h : Λ ⊆ Λ')
    (x : CStarMatrix (Λ → S) (Λ → S) ℂ) :
    quasiLocalSpinEmbed Λ' (cstarSpinInclusion h x) = quasiLocalSpinEmbed Λ x :=
  congrArg ((↑) : QuasiLocalSpinAlg L S → QuasiLocalSpin L S)
    (QuasiLocalSpinAlg.ofRegion_cstarSpinInclusion h x)

private lemma norm_quasiLocalSpinEmbed_eq_seminorm (Λ : Finset L)
    (x : CStarMatrix (Λ → S) (Λ → S) ℂ) :
    ‖quasiLocalSpinEmbed Λ x‖ = spinStageSeminorm x := by
  rw [quasiLocalSpinEmbed_def, Completion.norm_coe]
  exact QuasiLocalSpinAlg.norm_mk_alg Λ x

/-- Every local embedding `quasiLocalSpinEmbed Λ` is contractive. -/
theorem norm_quasiLocalSpinEmbed_le (Λ : Finset L) (x : CStarMatrix (Λ → S) (Λ → S) ℂ) :
    ‖quasiLocalSpinEmbed Λ x‖ ≤ ‖x‖ :=
  (norm_quasiLocalSpinEmbed_eq_seminorm Λ x).le.trans (spinStageSeminorm_le_norm x)

/-- For a nonempty single-site basis `S`, every local embedding preserves the operator norm. -/
@[simp]
theorem norm_quasiLocalSpinEmbed [Nonempty S] (Λ : Finset L)
    (x : CStarMatrix (Λ → S) (Λ → S) ℂ) :
    ‖quasiLocalSpinEmbed Λ x‖ = ‖x‖ := by
  rw [norm_quasiLocalSpinEmbed_eq_seminorm, spinStageSeminorm]
  have hconst : ∀ Λ' : {Λ' : Finset L // Λ ⊆ Λ'},
      ‖cstarSpinInclusion Λ'.property x‖ = ‖x‖ :=
    fun Λ' ↦ norm_cstarSpinInclusion Λ'.property x
  have : Nonempty {Λ' : Finset L // Λ ⊆ Λ'} := ⟨⟨Λ, subset_refl Λ⟩⟩
  simp_rw [hconst, ciInf_const]

/-- For a nonempty single-site basis `S`, every local embedding is an isometry. -/
theorem quasiLocalSpinEmbed_isometry [Nonempty S] (Λ : Finset L) :
    Isometry (quasiLocalSpinEmbed (L := L) (S := S) Λ) :=
  AddMonoidHomClass.isometry_of_norm (quasiLocalSpinEmbed Λ) (norm_quasiLocalSpinEmbed Λ)

/-- For a nonempty single-site basis `S`, every local embedding is injective. -/
theorem quasiLocalSpinEmbed_injective [Nonempty S] (Λ : Finset L) :
    Function.Injective (quasiLocalSpinEmbed (L := L) (S := S) Λ) :=
  (quasiLocalSpinEmbed_isometry Λ).injective

/-- Observables localized in disjoint finite regions commute in `QuasiLocalSpin L S`. -/
theorem commute_quasiLocalSpinEmbed_of_disjoint {Λ₁ Λ₂ : Finset L} (hd : Disjoint Λ₁ Λ₂)
    (x : CStarMatrix (Λ₁ → S) (Λ₁ → S) ℂ)
    (y : CStarMatrix (Λ₂ → S) (Λ₂ → S) ℂ) :
    Commute (quasiLocalSpinEmbed Λ₁ x) (quasiLocalSpinEmbed Λ₂ y) := by
  have h₁ : Λ₁ ⊆ Λ₁ ∪ Λ₂ := Finset.subset_union_left
  have h₂ : Λ₂ ⊆ Λ₁ ∪ Λ₂ := Finset.subset_union_right
  rw [← quasiLocalSpinEmbed_cstarSpinInclusion h₁ x,
    ← quasiLocalSpinEmbed_cstarSpinInclusion h₂ y]
  refine Commute.map ?_ (quasiLocalSpinEmbed (Λ₁ ∪ Λ₂))
  have hcomm := TauCeti.QuantumSpin.commute_inclusion_inclusion h₁ h₂ hd
    (CStarMatrix.ofMatrix.symm x) (CStarMatrix.ofMatrix.symm y)
  exact CStarMatrix.ofMatrix.symm.injective (by simpa [Commute, SemiconjBy] using hcomm)

/-- The union of all local subalgebras is norm-dense in `QuasiLocalSpin L S`. -/
theorem dense_iUnion_range_quasiLocalSpinEmbed :
    Dense (⋃ Λ : Finset L, Set.range (quasiLocalSpinEmbed (L := L) (S := S) Λ)) := by
  rw [show (⋃ Λ : Finset L, Set.range (quasiLocalSpinEmbed (L := L) (S := S) Λ)) =
      Set.range ((↑) : QuasiLocalSpinAlg L S → QuasiLocalSpin L S) from
    Set.ext fun _ ↦ by
      simp only [Set.mem_iUnion, Set.mem_range]
      exact ⟨fun ⟨Λ, x, hx⟩ ↦ ⟨QuasiLocalSpinAlg.ofRegion Λ x, hx⟩,
        fun ⟨w, hw⟩ ↦ by
          obtain ⟨Λ, x, rfl⟩ := DirectLimit.exists_eq_mk _ w; exact ⟨Λ, x, hw⟩⟩]
  exact Completion.denseRange_coe

private lemma exists_subset_of_exhausting {M : Type*} {Λ : ℕ → Finset M}
    (hcov : ∀ i : M, ∃ n : ℕ, i ∈ Λ n) (hmono : Monotone Λ) (Δ : Finset M) :
    ∃ n : ℕ, Δ ⊆ Λ n := by
  classical
  induction Δ using Finset.induction_on with
  | empty => exact ⟨0, Finset.empty_subset _⟩
  | insert i s _ ih =>
    obtain ⟨n₁, hi⟩ := hcov i
    obtain ⟨n₂, hs⟩ := ih
    refine ⟨max n₁ n₂, Finset.insert_subset_iff.mpr ⟨?_, ?_⟩⟩
    · exact hmono (le_max_left n₁ n₂) hi
    · exact hs.trans (hmono (le_max_right n₁ n₂))

/-- Along any monotone exhausting sequence `Λ : ℕ → Finset L` covering `L`, the union of the
local subalgebras `quasiLocalSpinEmbed (Λ n)` is norm-dense in `QuasiLocalSpin L S`. -/
theorem dense_iUnion_range_quasiLocalSpinEmbed_of_exhausting {Λ : ℕ → Finset L}
    (hcov : ∀ i : L, ∃ n : ℕ, i ∈ Λ n) (hmono : Monotone Λ) :
    Dense (⋃ n : ℕ, Set.range (quasiLocalSpinEmbed (L := L) (S := S) (Λ n))) := by
  have heq : (⋃ n : ℕ, Set.range (quasiLocalSpinEmbed (L := L) (S := S) (Λ n))) =
      ⋃ Δ : Finset L, Set.range (quasiLocalSpinEmbed (L := L) (S := S) Δ) := by
    ext z; simp only [Set.mem_iUnion, Set.mem_range]
    refine ⟨fun ⟨n, x, hx⟩ ↦ ⟨Λ n, x, hx⟩, fun ⟨Δ, x, hx⟩ ↦ ?_⟩
    obtain ⟨n, hΔ⟩ := exists_subset_of_exhausting hcov hmono Δ
    exact ⟨n, cstarSpinInclusion hΔ x, by rw [quasiLocalSpinEmbed_cstarSpinInclusion, hx]⟩
  rw [heq]
  exact dense_iUnion_range_quasiLocalSpinEmbed

/-- Unital $*$-homomorphisms out of `QuasiLocalSpin L S` into a unital $C^*$-algebra are uniquely
determined by their restrictions to finite regions. -/
theorem quasiLocalSpin_hom_ext {A : Type*} [CStarAlgebra A]
    {ψ₁ ψ₂ : QuasiLocalSpin L S →⋆ₐ[ℂ] A}
    (h : ∀ (Λ : Finset L) (x : CStarMatrix (Λ → S) (Λ → S) ℂ),
      ψ₁ (quasiLocalSpinEmbed Λ x) = ψ₂ (quasiLocalSpinEmbed Λ x)) :
    ψ₁ = ψ₂ := StarAlgHom.ext fun z ↦ by
  induction z using Completion.induction_on with
  | hp => exact isClosed_eq (map_continuous ψ₁) (map_continuous ψ₂)
  | ih w => obtain ⟨Λ, x, rfl⟩ := DirectLimit.exists_eq_mk _ w; exact h Λ x

section UniversalLift

variable {A : Type*} [CStarAlgebra A]
  (φ : ∀ Λ : Finset L, CStarMatrix (Λ → S) (Λ → S) ℂ →⋆ₐ[ℂ] A)
  (hφ : ∀ ⦃Λ Λ' : Finset L⦄ (h : Λ ⊆ Λ') (x : CStarMatrix (Λ → S) (Λ → S) ℂ),
    φ Λ' (cstarSpinInclusion h x) = φ Λ x)

private def quasiLocalSpinAlgLift : QuasiLocalSpinAlg L S →⋆ₐ[ℂ] A where
  __ := DirectLimit.Algebra.lift (fun Λ : Finset L ↦ CStarMatrix (Λ → S) (Λ → S) ℂ)
    (fun _ _ h ↦ cstarSpinInclusion h) A (fun Λ ↦ (φ Λ).toAlgHom) (fun _ _ h x ↦ hφ h x)
  map_star' := DirectLimit.lift_star (f := fun _ _ h ↦ cstarSpinInclusion h) φ
    fun _ _ h x ↦ (hφ h x).symm

private lemma lipschitzWith_quasiLocalSpinAlgLift :
    LipschitzWith 1 (quasiLocalSpinAlgLift φ hφ) := by
  refine LipschitzWith.of_dist_le_mul <| DirectLimit.induction₂ _ fun Λ a b ↦ ?_
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, ← map_sub, DirectLimit.sub_def,
    QuasiLocalSpinAlg.norm_mk_alg]
  change ‖φ Λ (a - b)‖ ≤ spinStageSeminorm (a - b)
  rw [spinStageSeminorm]
  have : Nonempty {Λ' : Finset L // Λ ⊆ Λ'} := ⟨⟨Λ, subset_refl Λ⟩⟩
  refine le_ciInf fun Λ' ↦ ?_
  rw [← hφ Λ'.property (a - b)]
  exact NonUnitalStarAlgHom.norm_apply_le (φ Λ'.val).toNonUnitalStarAlgHom _

/-- Universal cocone extension of a compatible family of unital $*$-homomorphisms out of all
finite-region matrix $C^*$-algebras to a unital $*$-homomorphism out of `QuasiLocalSpin L S`. -/
def quasiLocalSpinLift : QuasiLocalSpin L S →⋆ₐ[ℂ] A where
  toFun := Completion.extension (quasiLocalSpinAlgLift φ hφ)
  map_one' := by
    have huc := (lipschitzWith_quasiLocalSpinAlgLift φ hφ).uniformContinuous
    rw [← Completion.coe_one (α := QuasiLocalSpinAlg L S), Completion.extension_coe huc, map_one]
  map_zero' := by
    have huc := (lipschitzWith_quasiLocalSpinAlgLift φ hφ).uniformContinuous
    rw [← Completion.coe_zero (α := QuasiLocalSpinAlg L S),
      Completion.extension_coe huc, map_zero]
  map_add' x y := by
    have huc := (lipschitzWith_quasiLocalSpinAlgLift φ hφ).uniformContinuous
    exact completion_ext_bin huc continuous_add continuous_add
      (fun _ _ ↦ by rw [← Completion.coe_add, Completion.extension_coe huc, map_add]) x y
  map_mul' x y := by
    have huc := (lipschitzWith_quasiLocalSpinAlgLift φ hφ).uniformContinuous
    exact completion_ext_bin huc continuous_mul continuous_mul
      (fun _ _ ↦ by rw [← Completion.coe_mul, Completion.extension_coe huc, map_mul]) x y
  commutes' c := by
    have huc := (lipschitzWith_quasiLocalSpinAlgLift φ hφ).uniformContinuous
    rw [Algebra.algebraMap_eq_smul_one, ← Completion.coe_one (α := QuasiLocalSpinAlg L S),
      ← Completion.coe_smul, Completion.extension_coe huc, map_smul, map_one,
      Algebra.algebraMap_eq_smul_one]
  map_star' x := by
    have huc := (lipschitzWith_quasiLocalSpinAlgLift φ hφ).uniformContinuous
    exact completion_ext_un huc continuous_star continuous_star
      (fun _ ↦ by rw [← Completion.coe_star, Completion.extension_coe huc, map_star]) x

@[simp]
theorem quasiLocalSpinLift_embed (Λ : Finset L) (x : CStarMatrix (Λ → S) (Λ → S) ℂ) :
    quasiLocalSpinLift φ hφ (quasiLocalSpinEmbed Λ x) = φ Λ x :=
  Completion.extension_coe (lipschitzWith_quasiLocalSpinAlgLift φ hφ).uniformContinuous
    (QuasiLocalSpinAlg.ofRegion Λ x)

end UniversalLift
end EmbedAndCocone

/-- For a nonempty single-site basis `S`, the quasi-local spin $C^*$-algebra is nontrivial. -/
instance instNontrivialQuasiLocalSpin (L : Type u) (S : Type v) [DecidableEq L] [Fintype S]
    [DecidableEq S] [Nonempty S] : Nontrivial (QuasiLocalSpin L S) := by
  have hne : (1 : CStarMatrix ((∅ : Finset L) → S) ((∅ : Finset L) → S) ℂ) ≠ 0 := by
    let σ₀ : (∅ : Finset L) → S := fun i ↦ (Finset.notMem_empty i.val i.property).elim
    intro h10
    have h := congrArg (fun M : CStarMatrix _ _ ℂ ↦ M σ₀ σ₀) h10
    simp at h
  exact ⟨⟨quasiLocalSpinEmbed ∅ 1, quasiLocalSpinEmbed ∅ 0,
    fun h ↦ hne (quasiLocalSpinEmbed_injective ∅ h)⟩⟩

end QuasiLocalAlgebra

/-! ### Section 3: Covariant Site-Embedding Endomorphisms -/

section SiteEmbedding

variable {L : Type u} {L' : Type u'} {L'' : Type u''} {S : Type v}
  [DecidableEq L] [DecidableEq L'] [DecidableEq L''] [Fintype S] [DecidableEq S]

/-- Unital $*$-homomorphism `A_Λ →⋆ₐ[ℂ] A_{Λ.map f}` induced on local matrix algebras by
an injective site map `f : L ↪ L'`. -/
def cstarSpinMapRegion (f : L ↪ L') (Λ : Finset L) :
    CStarMatrix (Λ → S) (Λ → S) ℂ →⋆ₐ[ℂ]
      CStarMatrix (Λ.map f → S) (Λ.map f → S) ℂ :=
  (CStarMatrix.reindexₐ ℂ ℂ (siteMapConfigEquiv (S := S) f Λ)).toStarAlgHom

/-- Definitional unfolding of `CStarAlgebra.cstarSpinMapRegion`. -/
theorem cstarSpinMapRegion_def (f : L ↪ L') (Λ : Finset L) :
    cstarSpinMapRegion (S := S) f Λ =
      (CStarMatrix.reindexₐ ℂ ℂ (siteMapConfigEquiv (S := S) f Λ)).toStarAlgHom := by
  rfl

@[simp]
theorem cstarSpinMapRegion_apply (f : L ↪ L') (Λ : Finset L)
    (x : CStarMatrix (Λ → S) (Λ → S) ℂ) (σ τ : Λ.map f → S) :
    cstarSpinMapRegion f Λ x σ τ =
      x (fun i ↦ σ ⟨f i.val, Finset.mem_map_of_mem f i.property⟩)
        (fun i ↦ τ ⟨f i.val, Finset.mem_map_of_mem f i.property⟩) := by
  rfl

/-- Every local site-relabelling morphism `cstarSpinMapRegion f Λ` is injective. -/
theorem cstarSpinMapRegion_injective (f : L ↪ L') (Λ : Finset L) :
    Function.Injective (cstarSpinMapRegion (S := S) f Λ) :=
  (CStarMatrix.reindexₐ ℂ ℂ (siteMapConfigEquiv (S := S) f Λ)).injective

/-- Every local site-relabelling morphism `cstarSpinMapRegion f Λ` preserves the operator norm. -/
@[simp]
theorem norm_cstarSpinMapRegion (f : L ↪ L') (Λ : Finset L)
    (x : CStarMatrix (Λ → S) (Λ → S) ℂ) :
    ‖cstarSpinMapRegion f Λ x‖ = ‖x‖ :=
  NonUnitalStarAlgHom.norm_map (cstarSpinMapRegion f Λ).toNonUnitalStarAlgHom
    (cstarSpinMapRegion_injective f Λ) x

private lemma cstarSpinMapRegion_cstarSpinInclusion (f : L ↪ L') {Λ Λ' : Finset L}
    (h : Λ ⊆ Λ') (x : CStarMatrix (Λ → S) (Λ → S) ℂ) :
    cstarSpinMapRegion f Λ' (cstarSpinInclusion h x) =
      cstarSpinInclusion (Finset.map_subset_map.mpr h) (cstarSpinMapRegion f Λ x) := by
  apply CStarMatrix.ofMatrix.symm.injective
  have heq : ∀ (Δ : Finset L) (y : CStarMatrix (Δ → S) (Δ → S) ℂ),
      CStarMatrix.ofMatrix.symm (cstarSpinMapRegion f Δ y) =
        spinMapRegion f Δ (CStarMatrix.ofMatrix.symm y) := fun _ _ ↦ rfl
  rw [heq, ofMatrix_symm_cstarSpinInclusion, spinMapRegion_inclusion,
    ofMatrix_symm_cstarSpinInclusion, heq]

/-- Covariant unital $*$-homomorphism `QuasiLocalSpin L S →⋆ₐ[ℂ] QuasiLocalSpin L' S`
induced by an injective site map `f : L ↪ L'`. -/
def quasiLocalSpinMap (f : L ↪ L') : QuasiLocalSpin L S →⋆ₐ[ℂ] QuasiLocalSpin L' S :=
  quasiLocalSpinLift
    (fun Λ ↦ (quasiLocalSpinEmbed (Λ.map f)).comp (cstarSpinMapRegion f Λ))
    fun _ _ h x ↦ by
      simp only [StarAlgHom.comp_apply, cstarSpinMapRegion_cstarSpinInclusion,
        quasiLocalSpinEmbed_cstarSpinInclusion]

@[simp]
theorem quasiLocalSpinMap_embed (f : L ↪ L') (Λ : Finset L)
    (x : CStarMatrix (Λ → S) (Λ → S) ℂ) :
    quasiLocalSpinMap (S := S) f (quasiLocalSpinEmbed Λ x) =
      quasiLocalSpinEmbed (Λ.map f) (cstarSpinMapRegion f Λ x) :=
  quasiLocalSpinLift_embed _ _ Λ x

/-- For any injective site map `f : L ↪ L'`, `quasiLocalSpinMap f` is the universal cocone lift
of `(quasiLocalSpinEmbed (Λ.map f)).comp (cstarSpinMapRegion f Λ)`. -/
theorem quasiLocalSpinMap_def (f : L ↪ L') :
    quasiLocalSpinMap (S := S) f =
      quasiLocalSpinLift
        (fun Λ ↦ (quasiLocalSpinEmbed (Λ.map f)).comp (cstarSpinMapRegion f Λ))
        (fun _ _ h x ↦ by
          rw [StarAlgHom.comp_apply, StarAlgHom.comp_apply,
            ← quasiLocalSpinEmbed_cstarSpinInclusion (Finset.map_subset_map.mpr h),
            cstarSpinMapRegion_cstarSpinInclusion f h x]) :=
  quasiLocalSpin_hom_ext fun Λ x ↦ by
    rw [quasiLocalSpinMap_embed, quasiLocalSpinLift_embed, StarAlgHom.comp_apply]

/-- The identity site embedding induces the identity $*$-homomorphism on `QuasiLocalSpin L S`. -/
@[simp]
theorem quasiLocalSpinMap_id :
    quasiLocalSpinMap (S := S) (Function.Embedding.refl L) =
      StarAlgHom.id ℂ (QuasiLocalSpin L S) := by
  refine quasiLocalSpin_hom_ext fun Λ x ↦ ?_
  rw [quasiLocalSpinMap_embed]
  change quasiLocalSpinEmbed (Λ.map (.refl L)) (cstarSpinMapRegion (.refl L) Λ x) =
    quasiLocalSpinEmbed Λ x
  have hsub : Λ.map (Function.Embedding.refl L) ⊆ Λ := by simp
  rw [← quasiLocalSpinEmbed_cstarSpinInclusion hsub]
  congr 1
  apply CStarMatrix.ofMatrix.symm.injective
  ext σ τ
  change TauCeti.QuantumSpin.inclusion hsub
      (CStarMatrix.ofMatrix.symm (cstarSpinMapRegion (.refl L) Λ x)) σ τ =
    CStarMatrix.ofMatrix.symm x σ τ
  have hmem : ∀ i : Λ, (i : L) ∈ Λ.map (Function.Embedding.refl L) := fun i ↦ by simp [i.property]
  simp only [TauCeti.QuantumSpin.inclusion_apply, hmem, not_true_eq_false, IsEmpty.forall_iff,
    implies_true, ↓reduceIte]
  rfl

/-- Functoriality of `quasiLocalSpinMap` under composition of site embeddings. -/
theorem quasiLocalSpinMap_comp (f : L ↪ L') (g : L' ↪ L'') :
    (quasiLocalSpinMap (S := S) g).comp (quasiLocalSpinMap (S := S) f) =
      quasiLocalSpinMap (S := S) (f.trans g) := by
  refine quasiLocalSpin_hom_ext fun Λ x ↦ ?_
  simp only [StarAlgHom.comp_apply, quasiLocalSpinMap_embed]
  have hsub : (Λ.map f).map g ⊆ Λ.map (f.trans g) := by rw [Finset.map_map]
  rw [← quasiLocalSpinEmbed_cstarSpinInclusion hsub]
  congr 1
  ext σ τ
  change TauCeti.QuantumSpin.inclusion hsub
      (CStarMatrix.ofMatrix.symm
        (cstarSpinMapRegion g (Λ.map f) (cstarSpinMapRegion f Λ x))) σ τ =
    cstarSpinMapRegion (f.trans g) Λ x σ τ
  have hmem : ∀ k : Λ.map (f.trans g), (k : L'') ∈ (Λ.map f).map g := fun k ↦ by
    simp [Finset.map_map]
  simp only [TauCeti.QuantumSpin.inclusion_apply, hmem, not_true_eq_false, IsEmpty.forall_iff,
    implies_true, ↓reduceIte]
  rfl

/-- For a nonempty single-site basis `S`, every site embedding induces a norm-preserving
$*$-endomorphism on `QuasiLocalSpin`. -/
@[simp]
theorem norm_quasiLocalSpinMap [Nonempty S] (f : L ↪ L') (z : QuasiLocalSpin L S) :
    ‖quasiLocalSpinMap (S := S) f z‖ = ‖z‖ := by
  induction z using Completion.induction_on with
  | hp => exact isClosed_eq (continuous_norm.comp (map_continuous _)) continuous_norm
  | ih w =>
    obtain ⟨Λ, x, rfl⟩ := DirectLimit.exists_eq_mk _ w
    change ‖quasiLocalSpinMap (S := S) f (quasiLocalSpinEmbed Λ x)‖ =
      ‖quasiLocalSpinEmbed Λ x‖
    rw [quasiLocalSpinMap_embed, norm_quasiLocalSpinEmbed, norm_cstarSpinMapRegion,
      norm_quasiLocalSpinEmbed]

/-- For a nonempty single-site basis `S`, `quasiLocalSpinMap f` is an isometry. -/
theorem quasiLocalSpinMap_isometry [Nonempty S] (f : L ↪ L') :
    Isometry (quasiLocalSpinMap (S := S) f) :=
  AddMonoidHomClass.isometry_of_norm (quasiLocalSpinMap f) (norm_quasiLocalSpinMap f)

end SiteEmbedding

/-! ### Section 4: Projective States, Local State Extensions, and Weak-* Convergence -/

section States

variable {L : Type u} {S : Type v} [DecidableEq L] [Fintype S] [DecidableEq S]

section StateLiftHelper

private def liftCompatibleAlgFunctional
    (ψ : ∀ Δ : Finset L, CStarMatrix (Δ → S) (Δ → S) ℂ →ₗ[ℂ] ℂ)
    (hcompat : ∀ ⦃Δ₁ Δ₂ : Finset L⦄ (h : Δ₁ ⊆ Δ₂)
      (x : CStarMatrix (Δ₁ → S) (Δ₁ → S) ℂ),
      ψ Δ₂ (cstarSpinInclusion h x) = ψ Δ₁ x) :
    QuasiLocalSpinAlg L S →ₗ[ℂ] ℂ :=
  DirectLimit.Module.lift ℂ (Finset L) (fun Δ ↦ CStarMatrix (Δ → S) (Δ → S) ℂ)
    (fun _ _ h ↦ cstarSpinInclusion h) ψ fun _ _ h x ↦ hcompat h x

private lemma lipschitzWith_liftCompatibleAlgFunctional
    (ψ : ∀ Δ : Finset L, CStarMatrix (Δ → S) (Δ → S) ℂ →ₗ[ℂ] ℂ)
    (hcompat : ∀ ⦃Δ₁ Δ₂ : Finset L⦄ (h : Δ₁ ⊆ Δ₂)
      (x : CStarMatrix (Δ₁ → S) (Δ₁ → S) ℂ),
      ψ Δ₂ (cstarSpinInclusion h x) = ψ Δ₁ x)
    (hbound : ∀ (Δ : Finset L) (x : CStarMatrix (Δ → S) (Δ → S) ℂ),
      ‖ψ Δ x‖ ≤ ‖x‖) :
    LipschitzWith 1 (liftCompatibleAlgFunctional ψ hcompat) := by
  refine LipschitzWith.of_dist_le_mul <| DirectLimit.induction₂ _ fun Δ a b ↦ ?_
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, ← map_sub, DirectLimit.sub_def,
    QuasiLocalSpinAlg.norm_mk_alg]
  change ‖ψ Δ (a - b)‖ ≤ spinStageSeminorm (a - b)
  rw [spinStageSeminorm]
  have : Nonempty {Δ' : Finset L // Δ ⊆ Δ'} := ⟨⟨Δ, subset_refl Δ⟩⟩
  refine le_ciInf fun Δ' ↦ ?_
  rw [← hcompat Δ'.property (a - b)]
  exact hbound Δ'.val _

private def liftCompatibleStateFunctional
    (ψ : ∀ Δ : Finset L, CStarMatrix (Δ → S) (Δ → S) ℂ →ₗ[ℂ] ℂ)
    (hcompat : ∀ ⦃Δ₁ Δ₂ : Finset L⦄ (h : Δ₁ ⊆ Δ₂)
      (x : CStarMatrix (Δ₁ → S) (Δ₁ → S) ℂ),
      ψ Δ₂ (cstarSpinInclusion h x) = ψ Δ₁ x)
    (hbound : ∀ (Δ : Finset L) (x : CStarMatrix (Δ → S) (Δ → S) ℂ),
      ‖ψ Δ x‖ ≤ ‖x‖) :
    WeakDual ℂ (QuasiLocalSpin L S) :=
  let huc := (lipschitzWith_liftCompatibleAlgFunctional ψ hcompat hbound).uniformContinuous
  let fLin : QuasiLocalSpin L S →ₗ[ℂ] ℂ :=
    { toFun := Completion.extension (liftCompatibleAlgFunctional ψ hcompat)
      map_add' := fun x y ↦ completion_ext_bin huc continuous_add continuous_add
        (fun _ _ ↦ by rw [← Completion.coe_add, Completion.extension_coe huc, map_add]) x y
      map_smul' := fun c x ↦ completion_ext_un huc (continuous_const_smul c)
        (continuous_const_smul c)
        (fun _ ↦ by rw [← Completion.coe_smul, Completion.extension_coe huc, map_smul]) x }
  StrongDual.toWeakDual <| fLin.mkContinuous 1 fun z ↦ by
    change ‖Completion.extension (liftCompatibleAlgFunctional ψ hcompat) z‖ ≤ 1 * ‖z‖
    induction z using Completion.induction_on with
    | hp =>
      exact isClosed_le (continuous_norm.comp Completion.continuous_extension)
        (continuous_const.mul continuous_norm)
    | ih u =>
      rw [Completion.extension_coe huc, Completion.norm_coe, one_mul]
      simpa using (lipschitzWith_liftCompatibleAlgFunctional ψ hcompat hbound).dist_le_mul u 0

private lemma liftCompatibleStateFunctional_embed
    (ψ : ∀ Δ : Finset L, CStarMatrix (Δ → S) (Δ → S) ℂ →ₗ[ℂ] ℂ)
    (hcompat : ∀ ⦃Δ₁ Δ₂ : Finset L⦄ (h : Δ₁ ⊆ Δ₂)
      (x : CStarMatrix (Δ₁ → S) (Δ₁ → S) ℂ),
      ψ Δ₂ (cstarSpinInclusion h x) = ψ Δ₁ x)
    (hbound : ∀ (Δ : Finset L) (x : CStarMatrix (Δ → S) (Δ → S) ℂ),
      ‖ψ Δ x‖ ≤ ‖x‖)
    (Δ : Finset L) (x : CStarMatrix (Δ → S) (Δ → S) ℂ) :
    liftCompatibleStateFunctional ψ hcompat hbound (quasiLocalSpinEmbed Δ x) = ψ Δ x :=
  Completion.extension_coe
    (lipschitzWith_liftCompatibleAlgFunctional ψ hcompat hbound).uniformContinuous
    (QuasiLocalSpinAlg.ofRegion Δ x)

private lemma liftCompatibleStateFunctional_mem_stateSpace [Nonempty S]
    (ψ : ∀ Δ : Finset L, CStarMatrix (Δ → S) (Δ → S) ℂ →ₗ[ℂ] ℂ)
    (hcompat : ∀ ⦃Δ₁ Δ₂ : Finset L⦄ (h : Δ₁ ⊆ Δ₂)
      (x : CStarMatrix (Δ₁ → S) (Δ₁ → S) ℂ),
      ψ Δ₂ (cstarSpinInclusion h x) = ψ Δ₁ x)
    (hbound : ∀ (Δ : Finset L) (x : CStarMatrix (Δ → S) (Δ → S) ℂ),
      ‖ψ Δ x‖ ≤ ‖x‖)
    (hone : ψ ∅ 1 = 1) :
    liftCompatibleStateFunctional ψ hcompat hbound ∈
      TauCeti.stateSpace (QuasiLocalSpin L S) := by
  let ω := liftCompatibleStateFunctional ψ hcompat hbound
  have h1 : ω 1 = 1 := by
    rw [← map_one (quasiLocalSpinEmbed (L := L) (S := S) ∅),
      liftCompatibleStateFunctional_embed, hone]
  refine TauCeti.mem_stateSpace_iff_norm_eq_one_and_map_one.mpr ⟨le_antisymm ?_ ?_, h1⟩
  · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ ?_
    induction z using Completion.induction_on with
    | hp =>
      exact isClosed_le (continuous_norm.comp (WeakDual.toStrongDual ω).continuous)
        (continuous_const.mul continuous_norm)
    | ih u =>
      obtain ⟨Δ, a, rfl⟩ := DirectLimit.exists_eq_mk _ u
      change ‖ω (quasiLocalSpinEmbed Δ a)‖ ≤ 1 * ‖quasiLocalSpinEmbed Δ a‖
      rw [one_mul, liftCompatibleStateFunctional_embed, norm_quasiLocalSpinEmbed]
      exact hbound Δ a
  · have hle := (WeakDual.toStrongDual ω).le_opNorm (1 : QuasiLocalSpin L S)
    simpa [h1] using hle

end StateLiftHelper

/-- Projective compatibility of a sequence of local states `φ n` along a monotone chain of
finite regions `Λ : ℕ → Finset L`. -/
def IsProjectiveSpinStateSeq {Λ : ℕ → Finset L} (hmono : Monotone Λ)
    (φ : ∀ n : ℕ, WeakDual ℂ (CStarMatrix (Λ n → S) (Λ n → S) ℂ)) : Prop :=
  (∀ n : ℕ, φ n ∈ TauCeti.stateSpace (CStarMatrix (Λ n → S) (Λ n → S) ℂ)) ∧
    ∀ (n : ℕ) (x : CStarMatrix (Λ n → S) (Λ n → S) ℂ),
      φ (n + 1) (cstarSpinInclusion (hmono (Nat.le_succ n)) x) = φ n x

/-- Definitional unfolding of `CStarAlgebra.IsProjectiveSpinStateSeq`. -/
theorem isProjectiveSpinStateSeq_def {Λ : ℕ → Finset L} (hmono : Monotone Λ)
    (φ : ∀ n : ℕ, WeakDual ℂ (CStarMatrix (Λ n → S) (Λ n → S) ℂ)) :
    IsProjectiveSpinStateSeq hmono φ =
      ((∀ n : ℕ, φ n ∈ TauCeti.stateSpace (CStarMatrix (Λ n → S) (Λ n → S) ℂ)) ∧
        ∀ (n : ℕ) (x : CStarMatrix (Λ n → S) (Λ n → S) ℂ),
          φ (n + 1) (cstarSpinInclusion (hmono (Nat.le_succ n)) x) = φ n x) := by
  rfl

/-- Characterization of `IsProjectiveSpinStateSeq` in terms of local states and compatibility. -/
theorem isProjectiveSpinStateSeq_iff {Λ : ℕ → Finset L} (hmono : Monotone Λ)
    (φ : ∀ n : ℕ, WeakDual ℂ (CStarMatrix (Λ n → S) (Λ n → S) ℂ)) :
    IsProjectiveSpinStateSeq hmono φ ↔
      (∀ n : ℕ, φ n ∈ TauCeti.stateSpace (CStarMatrix (Λ n → S) (Λ n → S) ℂ)) ∧
        ∀ (n : ℕ) (x : CStarMatrix (Λ n → S) (Λ n → S) ℂ),
          φ (n + 1) (cstarSpinInclusion (hmono (Nat.le_succ n)) x) = φ n x := by
  rfl

/-- Multi-step compatibility of a projective spin state sequence for arbitrary `m ≤ n`. -/
theorem IsProjectiveSpinStateSeq.map_cstarSpinInclusion {Λ : ℕ → Finset L}
    {hmono : Monotone Λ}
    {φ : ∀ n : ℕ, WeakDual ℂ (CStarMatrix (Λ n → S) (Λ n → S) ℂ)}
    (hφ : IsProjectiveSpinStateSeq hmono φ) {m n : ℕ} (hmn : m ≤ n)
    (x : CStarMatrix (Λ m → S) (Λ m → S) ℂ) :
    φ n (cstarSpinInclusion (hmono hmn) x) = φ m x := by
  induction n with
  | zero =>
    obtain rfl := Nat.le_zero.mp hmn
    simp
  | succ n ih =>
    by_cases h : m = n + 1
    · subst h; simp
    · have hle : m ≤ n := Nat.le_of_lt_succ (lt_of_le_of_ne hmn h)
      rw [show hmono hmn = (hmono hle).trans (hmono (Nat.le_succ n)) from rfl,
        ← cstarSpinInclusion_cstarSpinInclusion (hmono hle) (hmono (Nat.le_succ n)),
        hφ.2 n _, ih hle]

section ProjectiveExtension

variable {Λ : ℕ → Finset L}
  {φ : ∀ n : ℕ, WeakDual ℂ (CStarMatrix (Λ n → S) (Λ n → S) ℂ)}

private def projStageFunctional (hmono : Monotone Λ) (hcov : ∀ i : L, ∃ n : ℕ, i ∈ Λ n)
    (φ : ∀ n : ℕ, WeakDual ℂ (CStarMatrix (Λ n → S) (Λ n → S) ℂ)) (Δ : Finset L) :
    CStarMatrix (Δ → S) (Δ → S) ℂ →ₗ[ℂ] ℂ := by
  classical
  let idx := Nat.find (exists_subset_of_exhausting hcov hmono Δ)
  have hidx : Δ ⊆ Λ idx := Nat.find_spec (exists_subset_of_exhausting hcov hmono Δ)
  exact (WeakDual.toStrongDual (φ idx)).toLinearMap.comp
    (cstarSpinInclusion hidx).toAlgHom.toLinearMap

private lemma projStageFunctional_eq_of_subset {hmono : Monotone Λ}
    (hcov : ∀ i : L, ∃ n : ℕ, i ∈ Λ n) (hφ : IsProjectiveSpinStateSeq hmono φ)
    {Δ : Finset L} {n : ℕ} (hΔ : Δ ⊆ Λ n) (x : CStarMatrix (Δ → S) (Δ → S) ℂ) :
    projStageFunctional hmono hcov φ Δ x = φ n (cstarSpinInclusion hΔ x) := by
  classical
  let idx := Nat.find (exists_subset_of_exhausting hcov hmono Δ)
  have hidx : Δ ⊆ Λ idx := Nat.find_spec (exists_subset_of_exhausting hcov hmono Δ)
  change φ idx (cstarSpinInclusion hidx x) = φ n (cstarSpinInclusion hΔ x)
  rw [← hφ.map_cstarSpinInclusion (le_max_left idx n),
    ← hφ.map_cstarSpinInclusion (le_max_right idx n),
    cstarSpinInclusion_cstarSpinInclusion, cstarSpinInclusion_cstarSpinInclusion]

private lemma projStageFunctional_compat {hmono : Monotone Λ}
    (hcov : ∀ i : L, ∃ n : ℕ, i ∈ Λ n) (hφ : IsProjectiveSpinStateSeq hmono φ)
    {Δ₁ Δ₂ : Finset L} (h : Δ₁ ⊆ Δ₂)
    (x : CStarMatrix (Δ₁ → S) (Δ₁ → S) ℂ) :
    projStageFunctional hmono hcov φ Δ₂ (cstarSpinInclusion h x) =
      projStageFunctional hmono hcov φ Δ₁ x := by
  obtain ⟨n, h₂⟩ := exists_subset_of_exhausting hcov hmono Δ₂
  rw [projStageFunctional_eq_of_subset hcov hφ h₂,
    projStageFunctional_eq_of_subset hcov hφ (h.trans h₂),
    cstarSpinInclusion_cstarSpinInclusion]

private lemma projStageFunctional_norm_le {hmono : Monotone Λ}
    (hcov : ∀ i : L, ∃ n : ℕ, i ∈ Λ n) (hφ : IsProjectiveSpinStateSeq hmono φ)
    (Δ : Finset L) (x : CStarMatrix (Δ → S) (Δ → S) ℂ) :
    ‖projStageFunctional hmono hcov φ Δ x‖ ≤ ‖x‖ := by
  obtain ⟨n, hΔ⟩ := exists_subset_of_exhausting hcov hmono Δ
  rw [projStageFunctional_eq_of_subset hcov hφ hΔ]
  exact (TauCeti.norm_apply_le_of_mem_stateSpace (hφ.1 n) _).trans
    (norm_cstarSpinInclusion_le hΔ x)

/-- Unique global state on `QuasiLocalSpin L S` extending a projective sequence of local states
along a monotone exhausting sequence of finite regions `Λ : ℕ → Finset L`. -/
def projectiveSpinState (hmono : Monotone Λ) (hcov : ∀ i : L, ∃ n : ℕ, i ∈ Λ n)
    (hφ : IsProjectiveSpinStateSeq hmono φ) : WeakDual ℂ (QuasiLocalSpin L S) :=
  liftCompatibleStateFunctional (projStageFunctional hmono hcov φ)
    (fun _ _ h x ↦ projStageFunctional_compat hcov hφ h x)
    (projStageFunctional_norm_le hcov hφ)

/-- Evaluation of `projectiveSpinState` on any region `Δ ⊆ Λ n` agrees with `φ n` composed with
`cstarSpinInclusion`. -/
theorem projectiveSpinState_embed_of_subset (hmono : Monotone Λ)
    (hcov : ∀ i : L, ∃ n : ℕ, i ∈ Λ n) (hφ : IsProjectiveSpinStateSeq hmono φ)
    {Δ : Finset L} {n : ℕ} (hΔ : Δ ⊆ Λ n) (x : CStarMatrix (Δ → S) (Δ → S) ℂ) :
    projectiveSpinState hmono hcov hφ (quasiLocalSpinEmbed Δ x) =
      φ n (cstarSpinInclusion hΔ x) := by
  change liftCompatibleStateFunctional _ _ _ (quasiLocalSpinEmbed Δ x) = _
  rw [liftCompatibleStateFunctional_embed, projStageFunctional_eq_of_subset hcov hφ hΔ]

@[simp]
theorem projectiveSpinState_embed (hmono : Monotone Λ) (hcov : ∀ i : L, ∃ n : ℕ, i ∈ Λ n)
    (hφ : IsProjectiveSpinStateSeq hmono φ) (n : ℕ)
    (x : CStarMatrix (Λ n → S) (Λ n → S) ℂ) :
    projectiveSpinState hmono hcov hφ (quasiLocalSpinEmbed (Λ n) x) = φ n x := by
  simpa using projectiveSpinState_embed_of_subset hmono hcov hφ (subset_refl (Λ n)) x

/-- For a nonempty single-site basis `S`, `projectiveSpinState` belongs to the state space
`TauCeti.stateSpace (QuasiLocalSpin L S)`. -/
theorem projectiveSpinState_mem_stateSpace [Nonempty S] (hmono : Monotone Λ)
    (hcov : ∀ i : L, ∃ n : ℕ, i ∈ Λ n) (hφ : IsProjectiveSpinStateSeq hmono φ) :
    projectiveSpinState hmono hcov hφ ∈ TauCeti.stateSpace (QuasiLocalSpin L S) := by
  refine liftCompatibleStateFunctional_mem_stateSpace _ _ _ ?_
  rw [projStageFunctional_eq_of_subset hcov hφ (Finset.empty_subset (Λ 0)), map_one]
  exact TauCeti.map_one_of_mem_stateSpace (hφ.1 0)

/-- Uniqueness of the global functional extending a projective sequence of local states along an
exhausting sequence of finite regions. -/
theorem eq_projectiveSpinState_of_forall_embed (hmono : Monotone Λ)
    (hcov : ∀ i : L, ∃ n : ℕ, i ∈ Λ n) (hφ : IsProjectiveSpinStateSeq hmono φ)
    {ω : WeakDual ℂ (QuasiLocalSpin L S)}
    (hω : ∀ (n : ℕ) (x : CStarMatrix (Λ n → S) (Λ n → S) ℂ),
      ω (quasiLocalSpinEmbed (Λ n) x) = φ n x) :
    ω = projectiveSpinState hmono hcov hφ := by
  refine DFunLike.ext _ _ fun z ↦ ?_
  induction z using Completion.induction_on with
  | hp =>
    exact isClosed_eq (WeakDual.toStrongDual ω).continuous
      (WeakDual.toStrongDual (projectiveSpinState hmono hcov hφ)).continuous
  | ih u =>
    obtain ⟨Δ, y, rfl⟩ := DirectLimit.exists_eq_mk _ u
    obtain ⟨n, hΔ⟩ := exists_subset_of_exhausting hcov hmono Δ
    change ω (quasiLocalSpinEmbed Δ y) =
      projectiveSpinState hmono hcov hφ (quasiLocalSpinEmbed Δ y)
    rw [← quasiLocalSpinEmbed_cstarSpinInclusion hΔ y, hω n _, projectiveSpinState_embed]

end ProjectiveExtension

section LocalStateExtension

open scoped Matrix.Norms.L2Operator MatrixOrder

private def toQuasiLocalSpinAlgebraHom [Nonempty S] :
    QuasiLocalSpin L S →⋆ₐ[ℂ] QuasiLocalSpinAlgebra L S :=
  quasiLocalSpinLift
    (fun Λ ↦ (embedLocalSpin Λ).comp CStarMatrix.ofMatrixStarAlgEquiv.symm.toStarAlgHom)
    fun _ _ h x ↦ by
      change embedLocalSpin _ (TauCeti.QuantumSpin.inclusion h (CStarMatrix.ofMatrix.symm x)) =
        embedLocalSpin _ (CStarMatrix.ofMatrix.symm x)
      rw [embedLocalSpin_inclusion]

private lemma toQuasiLocalSpinAlgebraHom_embed [Nonempty S] (Λ : Finset L)
    (x : CStarMatrix (Λ → S) (Λ → S) ℂ) :
    toQuasiLocalSpinAlgebraHom (quasiLocalSpinEmbed Λ x) =
      embedLocalSpin Λ (CStarMatrix.ofMatrix.symm x) := by
  simp only [toQuasiLocalSpinAlgebraHom, quasiLocalSpinLift_embed, StarAlgHom.comp_apply]
  rfl

/-- Canonical conditional-expectation extension of a local state `ω` on region `Λ` to a global
state on `QuasiLocalSpin L S` (extending outside `Λ` by the normalized tracial state). -/
def localSpinStateExtend [Nonempty S] (Λ : Finset L)
    (ω : WeakDual ℂ (CStarMatrix (Λ → S) (Λ → S) ℂ))
    (hω : ω ∈ TauCeti.stateSpace (CStarMatrix (Λ → S) (Λ → S) ℂ)) :
    WeakDual ℂ (QuasiLocalSpin L S) :=
  let ωM : WeakDual ℂ (Matrix (Λ → S) (Λ → S) ℂ) :=
    TauCeti.pullbackFunctional (Matrix (Λ → S) (Λ → S) ℂ)
      (CStarMatrix.ofMatrixStarAlgEquiv : Matrix (Λ → S) (Λ → S) ℂ ≃⋆ₐ[ℂ]
        CStarMatrix (Λ → S) (Λ → S) ℂ).toStarAlgHom ω
  have hωM : ωM ∈ TauCeti.stateSpace (Matrix (Λ → S) (Λ → S) ℂ) :=
    TauCeti.mapsTo_pullbackFunctional_stateSpace _ hω
  TauCeti.pullbackFunctional (QuasiLocalSpin L S) toQuasiLocalSpinAlgebraHom
    (extendSingleRegionState Λ ωM hωM)

/-- The canonical extension `localSpinStateExtend Λ ω hω` belongs to the global state space
`TauCeti.stateSpace (QuasiLocalSpin L S)`. -/
theorem localSpinStateExtend_mem_stateSpace [Nonempty S] (Λ : Finset L)
    (ω : WeakDual ℂ (CStarMatrix (Λ → S) (Λ → S) ℂ))
    (hω : ω ∈ TauCeti.stateSpace (CStarMatrix (Λ → S) (Λ → S) ℂ)) :
    localSpinStateExtend Λ ω hω ∈ TauCeti.stateSpace (QuasiLocalSpin L S) :=
  TauCeti.mapsTo_pullbackFunctional_stateSpace _
    (extendSingleRegionState_mem_stateSpace _ _ _)

/-- On any subregion `Δ ⊆ Λ`, `localSpinStateExtend Λ ω hω` agrees with `ω` composed with
`cstarSpinInclusion h`. -/
theorem localSpinStateExtend_embed_of_subset [Nonempty S] {Δ Λ : Finset L} (h : Δ ⊆ Λ)
    (ω : WeakDual ℂ (CStarMatrix (Λ → S) (Λ → S) ℂ))
    (hω : ω ∈ TauCeti.stateSpace (CStarMatrix (Λ → S) (Λ → S) ℂ))
    (x : CStarMatrix (Δ → S) (Δ → S) ℂ) :
    localSpinStateExtend Λ ω hω (quasiLocalSpinEmbed Δ x) = ω (cstarSpinInclusion h x) := by
  simp only [localSpinStateExtend, TauCeti.pullbackFunctional_apply,
    toQuasiLocalSpinAlgebraHom_embed]
  rw [extendSingleRegionState_embedLocalSpin_of_subset h, TauCeti.pullbackFunctional_apply]
  rfl

@[simp]
theorem localSpinStateExtend_embed_self [Nonempty S] (Λ : Finset L)
    (ω : WeakDual ℂ (CStarMatrix (Λ → S) (Λ → S) ℂ))
    (hω : ω ∈ TauCeti.stateSpace (CStarMatrix (Λ → S) (Λ → S) ℂ))
    (x : CStarMatrix (Λ → S) (Λ → S) ℂ) :
    localSpinStateExtend Λ ω hω (quasiLocalSpinEmbed Λ x) = ω x := by
  simpa using localSpinStateExtend_embed_of_subset (subset_refl Λ) ω hω x

end LocalStateExtension

/-- **Weak-* convergence criterion on `TauCeti.stateSpace (QuasiLocalSpin L S)`**: along any
monotone exhausting sequence of finite regions `Λ : ℕ → Finset L`, a sequence of states
converges weak-* to a state `ω` if and only if it converges pointwise on every local algebra
`A_{Λ N}`. -/
theorem tendsto_stateSpace_quasiLocalSpin_iff {Λ : ℕ → Finset L} (hmono : Monotone Λ)
    (hcov : ∀ i : L, ∃ n : ℕ, i ∈ Λ n)
    {ω_seq : ℕ → WeakDual ℂ (QuasiLocalSpin L S)}
    {ω : WeakDual ℂ (QuasiLocalSpin L S)}
    (hseq : ∀ k : ℕ, ω_seq k ∈ TauCeti.stateSpace (QuasiLocalSpin L S))
    (hω : ω ∈ TauCeti.stateSpace (QuasiLocalSpin L S)) :
    Tendsto ω_seq atTop (𝓝 ω) ↔
      ∀ (N : ℕ) (x : CStarMatrix (Λ N → S) (Λ N → S) ℂ),
        Tendsto (fun k ↦ ω_seq k (quasiLocalSpinEmbed (Λ N) x))
          atTop (𝓝 (ω (quasiLocalSpinEmbed (Λ N) x))) := by
  refine ⟨fun h N x ↦ ?_, fun hloc ↦ ?_⟩
  · exact ((WeakDual.continuous_eval continuous_id (quasiLocalSpinEmbed (Λ N) x)).tendsto ω).comp h
  refine WeakDual.tendsto_iff_forall_eval_tendsto.mpr fun z ↦ ?_
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hε3 : 0 < ε / 3 := by positivity
  obtain ⟨w, hzw, hw_mem⟩ := Metric.dense_iff.mp
    (dense_iUnion_range_quasiLocalSpinEmbed_of_exhausting (S := S) hcov hmono) z (ε / 3) hε3
  rcases Set.mem_iUnion.mp hw_mem with ⟨N, x, rfl⟩
  rw [Metric.mem_ball, dist_comm, dist_eq_norm] at hzw
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp (hloc N x) (ε / 3) hε3
  refine ⟨K, fun k hk ↦ ?_⟩
  have h1 : ‖ω_seq k z - ω_seq k (quasiLocalSpinEmbed (Λ N) x)‖ ≤
      ‖z - quasiLocalSpinEmbed (Λ N) x‖ := by
    rw [← map_sub (ω_seq k)]; exact TauCeti.norm_apply_le_of_mem_stateSpace (hseq k) _
  have h2 : ‖ω (quasiLocalSpinEmbed (Λ N) x) - ω z‖ ≤
      ‖z - quasiLocalSpinEmbed (Λ N) x‖ := by
    rw [← map_sub ω, norm_sub_rev]; exact TauCeti.norm_apply_le_of_mem_stateSpace hω _
  have h3 : ‖ω_seq k (quasiLocalSpinEmbed (Λ N) x) -
      ω (quasiLocalSpinEmbed (Λ N) x)‖ < ε / 3 := by
    simpa [dist_eq_norm] using hK k hk
  rw [dist_eq_norm]
  calc ‖ω_seq k z - ω z‖
      = ‖(ω_seq k z - ω_seq k (quasiLocalSpinEmbed (Λ N) x)) +
          (ω_seq k (quasiLocalSpinEmbed (Λ N) x) - ω (quasiLocalSpinEmbed (Λ N) x)) +
          (ω (quasiLocalSpinEmbed (Λ N) x) - ω z)‖ := by ring_nf
    _ ≤ ‖ω_seq k z - ω_seq k (quasiLocalSpinEmbed (Λ N) x)‖ +
          ‖ω_seq k (quasiLocalSpinEmbed (Λ N) x) - ω (quasiLocalSpinEmbed (Λ N) x)‖ +
          ‖ω (quasiLocalSpinEmbed (Λ N) x) - ω z‖ := norm_add₃_le
    _ < ε / 3 + ε / 3 + ε / 3 := by linarith
    _ = ε := by ring

end States

end CStarAlgebra
