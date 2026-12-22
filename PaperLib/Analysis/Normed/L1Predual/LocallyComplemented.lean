module

public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Analysis.Normed.Module.DoubleDual

import TauCeti.Analysis.Normed.Module.Dual.LocalReflexivity

/-!
# Locally Complemented Subspaces and the Dixmier Projection

This module formalizes *locally complemented subspaces* (also known as *ideals* in Banach space
theory) via the existence of local $(1 + \varepsilon)$-retractions on finite-dimensional ambient
subspaces, together with the canonical norm-$1$ Dixmier projection
`PaperLib.Analysis.Normed.L1Predual.dixmierProj: X*** →L[𝕜] X*`.

As a central application of the Principle of Local Reflexivity (`TauCeti`), every normed space
`E` sits as a locally complemented subspace inside its bidual `StrongDual ℝ (StrongDual ℝ E)` via
`NormedSpace.inclusionInDoubleDual`. We also include concrete `[Nontrivial]` positive and negative
witnesses (the first coordinate line in $\ell_\infty^2$ and the zero-sum hyperplane in $\ell_1^3$).

## Main definitions

* `PaperLib.Analysis.Normed.L1Predual.IsLocallyComplemented`: locally complemented real submodules
  (ideals).
* `PaperLib.Analysis.Normed.L1Predual.dixmierProj`: the canonical contractive Dixmier projection
  $X^{***} \to X^*$.

## Main results

* `PaperLib.Analysis.Normed.L1Predual.isLocallyComplemented_def`,
  `PaperLib.Analysis.Normed.L1Predual.isLocallyComplemented_iff_opNorm_le`,
  `PaperLib.Analysis.Normed.L1Predual.isLocallyComplemented_iff_linearMap`: equational,
  operator-norm, and linear-map characterizations of locally complemented submodules.
* `PaperLib.Analysis.Normed.L1Predual.isLocallyComplemented_top`,
  `PaperLib.Analysis.Normed.L1Predual.isLocallyComplemented_bot`,
  `PaperLib.Analysis.Normed.L1Predual.IsLocallyComplemented.of_retraction`,
  `PaperLib.Analysis.Normed.L1Predual.IsLocallyComplemented.map_linearIsometryEquiv_iff`: basic
  structural closure and equivalence invariance.
* `PaperLib.Analysis.Normed.L1Predual.dixmierProj_def`,
  `PaperLib.Analysis.Normed.L1Predual.dixmierProj_apply`,
  `PaperLib.Analysis.Normed.L1Predual.dixmierProj_inclusionInDoubleDual`,
  `PaperLib.Analysis.Normed.L1Predual.dixmierProj_comp_inclusionInDoubleDual`,
  `PaperLib.Analysis.Normed.L1Predual.norm_dixmierProj_apply_le`,
  `PaperLib.Analysis.Normed.L1Predual.norm_dixmierProj_le`,
  `PaperLib.Analysis.Normed.L1Predual.norm_dixmierProj_eq_of_nontrivial_dual`,
  `PaperLib.Analysis.Normed.L1Predual.norm_dixmierProj_eq`: projection and norm identities for the
  Dixmier projection.
* `PaperLib.Analysis.Normed.L1Predual.isLocallyComplemented_range_inclusionInDoubleDual`: local
  complementation of $E$ in its bidual $E^{**}$ from the Principle of Local Reflexivity.
* `PaperLib.Analysis.Normed.L1Predual.isLocallyComplemented_firstCoord_piLp_top`,
  `PaperLib.Analysis.Normed.L1Predual.not_isLocallyComplemented_ker_sum_piLp_one`:
  positive and negative `[Nontrivial]` witnesses in $\ell_\infty^2$ and $\ell_1^3$.

## Source correspondence

* —
  `PaperLib.Analysis.Normed.L1Predual.IsLocallyComplemented`,
  `PaperLib.Analysis.Normed.L1Predual.dixmierProj`,
  `PaperLib.Analysis.Normed.L1Predual.isLocallyComplemented_range_inclusionInDoubleDual`.
* —
  `PaperLib.Analysis.Normed.L1Predual.IsLocallyComplemented`,
  `PaperLib.Analysis.Normed.L1Predual.isLocallyComplemented_def`,
  `PaperLib.Analysis.Normed.L1Predual.isLocallyComplemented_iff_opNorm_le`,
  `PaperLib.Analysis.Normed.L1Predual.isLocallyComplemented_iff_linearMap`.
* — `PaperLib.Analysis.Normed.L1Predual.dixmierProj`,
  `PaperLib.Analysis.Normed.L1Predual.dixmierProj_inclusionInDoubleDual`,
  `PaperLib.Analysis.Normed.L1Predual.norm_dixmierProj_le`,
  `PaperLib.Analysis.Normed.L1Predual.norm_dixmierProj_eq`.
* —
  `PaperLib.Analysis.Normed.L1Predual.isLocallyComplemented_range_inclusionInDoubleDual`,
  `PaperLib.Analysis.Normed.L1Predual.isLocallyComplemented_firstCoord_piLp_top`,
  `PaperLib.Analysis.Normed.L1Predual.not_isLocallyComplemented_ker_sum_piLp_one`.

## References

* J. Dixmier, *Sur un théorème de Banach*, Duke Math. J. **15** (1948), 1057–1071,
  DOI: `10.1215/s0012-7094-48-01595-6`.
* J. Lindenstrauss, *Extension of compact operators*, Mem. Amer. Math. Soc. **48** (1964),
  DOI: `10.1090/memo/0048`.
* H. E. Lacey, *The Isometric Theory of Classical Banach Spaces*, Grundlehren **208**,
  Springer (1974), DOI: `10.1007/978-3-642-65762-7`.
* N. J. Kalton, *Locally complemented subspaces and $L_p$-spaces for $0 < p < 1$*,
  Math. Nachr. **115** (1984), 71–97, DOI: `10.1002/mana.19841150107`.
* P. Harmand, D. Werner, and W. Werner, *M-Ideals in Banach Spaces and Banach Algebras*,
  Lecture Notes in Math. **1547**, Springer (1993), DOI: `10.1007/bfb0084355`.
* Abraham Rueda Zoca, *A characterisation of $L_1$-preduals in terms of extending Lipschitz
  maps*, arXiv:2104.06738 (2021) (source licensed under CC BY 4.0).
-/

public section

open Metric NormedSpace Submodule
open scoped ENNReal

namespace PaperLib.Analysis.Normed.L1Predual

section DefinitionsAndAPI

variable {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]

/-- A real submodule `Y` of a seminormed space `X` is *locally complemented* (an *ideal* in `X`)
if for every finite-dimensional subspace `E ≤ X` and every `ε > 0`, there exists a continuous
linear map `T : E →L[ℝ] Y` fixing `E ∩ Y` (`(T e : X) = e` whenever `(e : X) ∈ Y`) with
`‖T e‖ ≤ (1 + ε) * ‖e‖` for all `e : E`. -/
@[expose] def IsLocallyComplemented (Y : Submodule ℝ X) : Prop :=
  ∀ (E : Submodule ℝ X), FiniteDimensional ℝ E → ∀ ε : ℝ, 0 < ε →
    ∃ T : E →L[ℝ] Y,
      (∀ e : E, (e : X) ∈ Y → (T e : X) = e) ∧
      ∀ e : E, ‖T e‖ ≤ (1 + ε) * ‖e‖

/-- Explicit equational unfolding of `PaperLib.Analysis.Normed.L1Predual.IsLocallyComplemented`. -/
lemma isLocallyComplemented_def (Y : Submodule ℝ X) :
    IsLocallyComplemented Y =
      (∀ (E : Submodule ℝ X), FiniteDimensional ℝ E → ∀ ε : ℝ, 0 < ε →
        ∃ T : E →L[ℝ] Y,
          (∀ e : E, (e : X) ∈ Y → (T e : X) = e) ∧
          ∀ e : E, ‖T e‖ ≤ (1 + ε) * ‖e‖) :=
  rfl

/-- Operator-norm characterization of `IsLocallyComplemented`: `Y` is locally complemented in `X`
if and only if for every finite-dimensional subspace `E ≤ X` and every `ε > 0` there exists
`T : E →L[ℝ] Y` fixing `E ∩ Y` with `‖T‖ ≤ 1 + ε`. -/
theorem isLocallyComplemented_iff_opNorm_le (Y : Submodule ℝ X) :
    IsLocallyComplemented Y ↔
      ∀ (E : Submodule ℝ X), FiniteDimensional ℝ E → ∀ ε : ℝ, 0 < ε →
        ∃ T : E →L[ℝ] Y,
          (∀ e : E, (e : X) ∈ Y → (T e : X) = e) ∧
          ‖T‖ ≤ 1 + ε := by
  constructor
  · intro hY E hE ε hε
    obtain ⟨T, hfix, hbound⟩ := hY E hE ε hε
    exact ⟨T, hfix, ContinuousLinearMap.opNorm_le_bound T (by linarith) hbound⟩
  · intro hY E hE ε hε
    obtain ⟨T, hfix, hnorm⟩ := hY E hE ε hε
    exact ⟨T, hfix,
      fun e ↦ (T.le_opNorm e).trans (mul_le_mul_of_nonneg_right hnorm (norm_nonneg e))⟩

/-- Algebraic linear-map characterization of `IsLocallyComplemented`, requiring only an unbundled
linear operator `T : E →ₗ[ℝ] Y` satisfying `‖T e‖ ≤ (1 + ε) * ‖e‖`. -/
theorem isLocallyComplemented_iff_linearMap (Y : Submodule ℝ X) :
    IsLocallyComplemented Y ↔
      ∀ (E : Submodule ℝ X), FiniteDimensional ℝ E → ∀ ε : ℝ, 0 < ε →
        ∃ T : E →ₗ[ℝ] Y,
          (∀ e : E, (e : X) ∈ Y → (T e : X) = e) ∧
          ∀ e : E, ‖T e‖ ≤ (1 + ε) * ‖e‖ := by
  constructor
  · intro hY E hE ε hε
    obtain ⟨T, hfix, hbound⟩ := hY E hE ε hε
    exact ⟨T.toLinearMap, hfix, hbound⟩
  · intro hY E hE ε hε
    obtain ⟨T, hfix, hbound⟩ := hY E hE ε hε
    exact ⟨T.mkContinuous (1 + ε) hbound, hfix, hbound⟩

/-- The whole space `⊤` is locally complemented in `X`. -/
theorem isLocallyComplemented_top : IsLocallyComplemented (⊤ : Submodule ℝ X) := by
  intro E _ ε hε
  refine ⟨E.subtypeL.codRestrict ⊤ (fun _ ↦ mem_top), fun _ _ ↦ rfl, fun e ↦ ?_⟩
  change ‖(e : X)‖ ≤ (1 + ε) * ‖e‖
  have he : (‖(e : X)‖ : ℝ) = ‖e‖ := rfl
  rw [he]
  exact le_mul_of_one_le_left (norm_nonneg e) (by linarith)

/-- The zero subspace `⊥` is locally complemented in `X`. -/
theorem isLocallyComplemented_bot : IsLocallyComplemented (⊥ : Submodule ℝ X) := by
  intro E _ ε hε
  refine ⟨0, fun e he ↦ ?_, fun e ↦ ?_⟩
  · rw [mem_bot] at he
    simp [he]
  · simp only [zero_apply, norm_zero]
    exact mul_nonneg (by linarith) (norm_nonneg e)

/-- Any submodule admitting a contractive continuous linear retraction `P : X →L[ℝ] Y` is locally
complemented in `X`. -/
theorem IsLocallyComplemented.of_retraction {Y : Submodule ℝ X}
    (P : X →L[ℝ] Y) (hfix : ∀ y : Y, P y = y) (hnorm : ‖P‖ ≤ 1) :
    IsLocallyComplemented Y := by
  intro E _ ε hε
  refine ⟨P.comp E.subtypeL, fun e he ↦ ?_, fun e ↦ ?_⟩
  · have hfix_e := congrArg Subtype.val (hfix ⟨e, he⟩)
    simpa only [ContinuousLinearMap.comp_apply, subtypeL_apply] using hfix_e
  · calc ‖P (E.subtypeL e)‖
      _ ≤ ‖P‖ * ‖(e : X)‖ := P.le_opNorm _
      _ ≤ 1 * ‖e‖ := mul_le_mul_of_nonneg_right hnorm (norm_nonneg e)
      _ ≤ (1 + ε) * ‖e‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg e)

private theorem isLocallyComplemented_of_map_linearIsometryEquiv {A B : Type*}
    [SeminormedAddCommGroup A] [NormedSpace ℝ A] [SeminormedAddCommGroup B] [NormedSpace ℝ B]
    (φ : A ≃ₗᵢ[ℝ] B) (W : Submodule ℝ A)
    (hW : IsLocallyComplemented (W.map φ.toLinearMap)) : IsLocallyComplemented W := by
  intro E hE ε hε
  let E' : Submodule ℝ B := E.map φ.toLinearMap
  have hE' : FiniteDimensional ℝ E' := Module.Finite.map E φ.toLinearMap
  obtain ⟨T, hTfix, hTbound⟩ := hW E' hE' ε hε
  let φE : E →L[ℝ] E' :=
    { toFun := fun x ↦ ⟨φ x.val, mem_map_of_mem x.property⟩
      map_add' := fun x y ↦ Subtype.ext (map_add φ x.val y.val)
      map_smul' := fun c x ↦ Subtype.ext (map_smul φ c x.val)
      cont := Continuous.subtype_mk (φ.continuous.comp continuous_subtypeVal) _ }
  have hback : ∀ z : W.map φ.toLinearMap, φ.symm z.val ∈ W := by
    rintro ⟨_, x, hxW, rfl⟩
    simpa using hxW
  let invW : (W.map φ.toLinearMap) →L[ℝ] W :=
    { toFun := fun z ↦ ⟨φ.symm z.val, hback z⟩
      map_add' := fun z₁ z₂ ↦ Subtype.ext (map_add φ.symm z₁.val z₂.val)
      map_smul' := fun c z ↦ Subtype.ext (map_smul φ.symm c z.val)
      cont := Continuous.subtype_mk (φ.symm.continuous.comp continuous_subtypeVal) _ }
  refine ⟨invW.comp (T.comp φE), fun x hx ↦ ?_, fun x ↦ ?_⟩
  · have hmem : (φE x : B) ∈ W.map φ.toLinearMap := mem_map_of_mem hx
    have hfix := hTfix (φE x) hmem
    change φ.symm (T (φE x) : B) = x
    rw [hfix]
    simp [φE]
  · have hnorm_inv : ‖invW (T (φE x))‖ = ‖T (φE x)‖ := φ.symm.norm_map _
    have hnorm_E : ‖φE x‖ = ‖x‖ := φ.norm_map _
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hnorm_inv]
    exact (hTbound (φE x)).trans_eq (by rw [hnorm_E])

/-- Local complementation is invariant under ambient linear isometry equivalences. -/
theorem IsLocallyComplemented.map_linearIsometryEquiv_iff {Z : Type*} [SeminormedAddCommGroup Z]
    [NormedSpace ℝ Z] (e : X ≃ₗᵢ[ℝ] Z) (Y : Submodule ℝ X) :
    IsLocallyComplemented (Y.map e.toLinearMap) ↔ IsLocallyComplemented Y := by
  refine ⟨isLocallyComplemented_of_map_linearIsometryEquiv e Y,
    fun hY ↦ isLocallyComplemented_of_map_linearIsometryEquiv e.symm (Y.map e.toLinearMap) ?_⟩
  have hmap : (Y.map e.toLinearMap).map e.symm.toLinearMap = Y := by
    ext x
    simp only [mem_map, LinearIsometryEquiv.coe_toLinearEquiv, LinearEquiv.coe_toLinearMap]
    constructor
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      simpa using hy
    · intro hx
      exact ⟨e x, ⟨x, hx, rfl⟩, by simp⟩
  rwa [hmap]

end DefinitionsAndAPI

section DixmierProjection

variable (𝕜 E : Type*) [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- The canonical Dixmier projection `π : E*** →L[𝕜] E*` defined by precomposition with the
canonical evaluation embedding `NormedSpace.inclusionInDoubleDual 𝕜 E : E →L[𝕜] E**`. -/
@[expose] noncomputable def dixmierProj :
    StrongDual 𝕜 (StrongDual 𝕜 (StrongDual 𝕜 E)) →L[𝕜] StrongDual 𝕜 E :=
  ContinuousLinearMap.precomp 𝕜 (NormedSpace.inclusionInDoubleDual 𝕜 E)

/-- Explicit unfolding of `PaperLib.Analysis.Normed.L1Predual.dixmierProj`. -/
lemma dixmierProj_def :
    dixmierProj 𝕜 E = ContinuousLinearMap.precomp 𝕜 (NormedSpace.inclusionInDoubleDual 𝕜 E) :=
  rfl

/-- Pointwise evaluation of the Dixmier projection `dixmierProj 𝕜 E Φ` at `x : E`. -/
@[simp, grind =]
lemma dixmierProj_apply (Φ : StrongDual 𝕜 (StrongDual 𝕜 (StrongDual 𝕜 E))) (x : E) :
    dixmierProj 𝕜 E Φ x = Φ (NormedSpace.inclusionInDoubleDual 𝕜 E x) :=
  rfl

/-- The Dixmier projection restricts to the identity on the canonical image of `E*` in `E***`. -/
@[simp]
theorem dixmierProj_inclusionInDoubleDual (f : StrongDual 𝕜 E) :
    dixmierProj 𝕜 E (NormedSpace.inclusionInDoubleDual 𝕜 (StrongDual 𝕜 E) f) = f := by
  ext x
  simp

/-- Composition identity `(dixmierProj 𝕜 E).comp (inclusionInDoubleDual 𝕜 E*) = .id`. -/
theorem dixmierProj_comp_inclusionInDoubleDual :
    (dixmierProj 𝕜 E).comp (NormedSpace.inclusionInDoubleDual 𝕜 (StrongDual 𝕜 E)) =
      ContinuousLinearMap.id 𝕜 (StrongDual 𝕜 E) := by
  ext f x
  simp

/-- Pointwise contractive bound: `‖dixmierProj 𝕜 E Φ‖ ≤ ‖Φ‖` for every `Φ : E***`. -/
theorem norm_dixmierProj_apply_le (Φ : StrongDual 𝕜 (StrongDual 𝕜 (StrongDual 𝕜 E))) :
    ‖dixmierProj 𝕜 E Φ‖ ≤ ‖Φ‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg Φ) fun x ↦ ?_
  calc ‖Φ (NormedSpace.inclusionInDoubleDual 𝕜 E x)‖
    _ ≤ ‖Φ‖ * ‖NormedSpace.inclusionInDoubleDual 𝕜 E x‖ := Φ.le_opNorm _
    _ ≤ ‖Φ‖ * ‖x‖ :=
      mul_le_mul_of_nonneg_left (NormedSpace.double_dual_bound 𝕜 E x) (norm_nonneg Φ)

/-- Operator-norm bound: the Dixmier projection is contractive (`‖dixmierProj 𝕜 E‖ ≤ 1`). -/
theorem norm_dixmierProj_le : ‖dixmierProj 𝕜 E‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun Φ ↦ by
    simpa only [one_mul] using norm_dixmierProj_apply_le 𝕜 E Φ

/-- Whenever `StrongDual 𝕜 E` is nontrivial, the Dixmier projection has exact operator norm
`1`. -/
theorem norm_dixmierProj_eq_of_nontrivial_dual [Nontrivial (StrongDual 𝕜 E)] :
    ‖dixmierProj 𝕜 E‖ = 1 := by
  refine le_antisymm (norm_dixmierProj_le 𝕜 E) ?_
  obtain ⟨f, hf_ne⟩ := exists_ne (0 : StrongDual 𝕜 E)
  have hf_pos : 0 < ‖f‖ := lt_of_le_of_ne (norm_nonneg f) fun h0 ↦
    hf_ne (ContinuousLinearMap.ext fun x ↦
      norm_le_zero_iff.mp (by simpa [← h0] using f.le_opNorm x))
  let Φ := NormedSpace.inclusionInDoubleDual 𝕜 (StrongDual 𝕜 E) f
  have hΦ_le : ‖Φ‖ ≤ ‖f‖ := NormedSpace.double_dual_bound 𝕜 (StrongDual 𝕜 E) f
  have hcomp : ‖f‖ = ‖dixmierProj 𝕜 E Φ‖ := by simp [Φ]
  have hle : ‖f‖ ≤ ‖dixmierProj 𝕜 E‖ * ‖f‖ := by
    calc ‖f‖
      _ = ‖dixmierProj 𝕜 E Φ‖ := hcomp
      _ ≤ ‖dixmierProj 𝕜 E‖ * ‖Φ‖ := (dixmierProj 𝕜 E).le_opNorm Φ
      _ ≤ ‖dixmierProj 𝕜 E‖ * ‖f‖ :=
        mul_le_mul_of_nonneg_left hΦ_le (norm_nonneg (dixmierProj 𝕜 E))
  exact le_of_mul_le_mul_right (by simpa only [one_mul] using hle) hf_pos

end DixmierProjection

section DixmierProjectionRCLike

/-- Over `ℝ` or `ℂ` on a nontrivial normed space, the Dixmier projection has exact operator norm
`1`. -/
theorem norm_dixmierProj_eq (𝕜 E : Type*) [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [Nontrivial E] :
    ‖dixmierProj 𝕜 E‖ = 1 := by
  obtain ⟨x, hx⟩ := exists_ne (0 : E)
  obtain ⟨f, -, hf_val⟩ := exists_dual_vector'' 𝕜 x
  have hne : f ≠ 0 := by
    intro h0
    rw [h0, zero_apply] at hf_val
    exact hx (norm_eq_zero.mp (by exact_mod_cast hf_val.symm))
  have _ : Nontrivial (StrongDual 𝕜 E) := ⟨⟨f, 0, hne⟩⟩
  exact norm_dixmierProj_eq_of_nontrivial_dual 𝕜 E

end DixmierProjectionRCLike

section LocalReflexivity

/-- Every real normed space `E` is locally complemented in its bidual
`StrongDual ℝ (StrongDual ℝ E)` via the canonical embedding `NormedSpace.inclusionInDoubleDual ℝ E`,
as a direct consequence of the Principle of Local Reflexivity
(`LinearIsometry.exists_continuousLinearMap_of_doubleDual`). -/
theorem isLocallyComplemented_range_inclusionInDoubleDual (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] :
    IsLocallyComplemented (LinearMap.range (inclusionInDoubleDual ℝ E :
      E →ₗ[ℝ] StrongDual ℝ (StrongDual ℝ E))) := by
  intro F _ ε hε
  obtain ⟨T₀, hbound, -, hlift⟩ :=
    LinearIsometry.exists_continuousLinearMap_of_doubleDual (𝕜 := ℝ) (E := E) (V := F)
      F.subtypeₗᵢ ⊥ hε
  refine ⟨(inclusionInDoubleDual ℝ E).codRestrict
      (LinearMap.range (inclusionInDoubleDual ℝ E : E →ₗ[ℝ] StrongDual ℝ (StrongDual ℝ E)))
      (fun x ↦ LinearMap.mem_range_self _ x) |>.comp T₀, fun e he ↦ ?_, fun e ↦ ?_⟩
  · rcases he with ⟨x, hx⟩
    have hTx : T₀ e = x := hlift e x (by simpa using hx.symm)
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_codRestrict_apply, hTx]
    exact hx
  · rw [ContinuousLinearMap.comp_apply]
    change ‖inclusionInDoubleDual ℝ E (T₀ e)‖ ≤ (1 + ε) * ‖e‖
    exact (double_dual_bound ℝ E (T₀ e)).trans (hbound e).2

end LocalReflexivity

section Witnesses

/-- Positive `[Nontrivial]` example: the canonical bidual range of `ℝ` inside its bidual
`StrongDual ℝ (StrongDual ℝ ℝ)` is nontrivial and locally complemented. -/
example :
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E)
      (Y : Submodule ℝ (StrongDual ℝ (StrongDual ℝ E))),
      Nontrivial Y ∧ IsLocallyComplemented Y := by
  let J := inclusionInDoubleDual ℝ ℝ
  let Y : Submodule ℝ (StrongDual ℝ (StrongDual ℝ ℝ)) := LinearMap.range (J : ℝ →ₗ[ℝ] _)
  refine ⟨ℝ, inferInstance, inferInstance, Y, ⟨⟨0, ⟨J 1, LinearMap.mem_range_self _ 1⟩, ?_⟩⟩,
    isLocallyComplemented_range_inclusionInDoubleDual ℝ⟩
  intro h
  have h1 := congrArg (fun z : Y ↦ z.val (ContinuousLinearMap.id ℝ ℝ)) h
  simp [J] at h1

/-- Positive finite-dimensional `[Nontrivial]` witness: the first-coordinate line in `ℓ_∞^2(ℝ)`
is nontrivial and locally complemented via the norm-1 coordinate projection. -/
theorem isLocallyComplemented_firstCoord_piLp_top :
    let Y : Submodule ℝ (PiLp ∞ (fun _ : Fin 2 ↦ ℝ)) :=
      Submodule.span ℝ ({WithLp.toLp ∞ ![1, 0]} : Set (PiLp ∞ (fun _ : Fin 2 ↦ ℝ)))
    Nontrivial Y ∧ IsLocallyComplemented Y := by
  intro Y
  let v₀ : PiLp ∞ (fun _ : Fin 2 ↦ ℝ) := WithLp.toLp ∞ ![1, 0]
  have hv₀ : v₀ ∈ Y := subset_span (Set.mem_singleton v₀)
  have hnt : Nontrivial Y := ⟨⟨0, ⟨v₀, hv₀⟩, fun h ↦ by
    have := congrArg (fun z : Y ↦ z.val.ofLp 0) h
    norm_num [v₀] at this⟩⟩
  let P : PiLp ∞ (fun _ : Fin 2 ↦ ℝ) →L[ℝ] Y :=
    { toFun := fun x ↦ ⟨x.ofLp 0 • v₀, Y.smul_mem (x.ofLp 0) hv₀⟩
      map_add' := fun x y ↦ Subtype.ext (by
        apply PiLp.ext
        intro i
        fin_cases i <;> simp [v₀, add_smul])
      map_smul' := fun c x ↦ Subtype.ext (by
        apply PiLp.ext
        intro i
        fin_cases i <;> simp [v₀, smul_smul])
      cont := Continuous.subtype_mk
        ((Continuous.smul (continuous_apply 0 |>.comp (PiLp.continuous_ofLp _ _))
          continuous_const)) _ }
  have hfix : ∀ y : Y, P y = y := by
    rintro ⟨y, hy⟩
    rw [mem_span_singleton] at hy
    rcases hy with ⟨c, rfl⟩
    apply Subtype.ext
    apply PiLp.ext
    intro i
    fin_cases i <;> simp [P, v₀]
  have hnorm : ‖P‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound P zero_le_one fun x ↦ ?_
    have hvnorm : ‖v₀‖ = 1 := by
      rw [PiLp.norm_eq_ciSup]
      refine le_antisymm ?_ ?_
      · refine ciSup_le fun i ↦ ?_
        fin_cases i <;> norm_num [v₀]
      · exact le_trans (by norm_num [v₀])
          (le_ciSup (Set.finite_range _).bddAbove (0 : Fin 2))
    change ‖x.ofLp 0 • v₀‖ ≤ 1 * ‖x‖
    rw [norm_smul, hvnorm, mul_one, one_mul]
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x 0
  exact ⟨hnt, IsLocallyComplemented.of_retraction P hfix hnorm⟩

/-- Negative `[Nontrivial]` witness: in `ℓ_1^3(ℝ)` (`PiLp 1 (fun _ : Fin 3 ↦ ℝ)`), the
two-dimensional zero-sum hyperplane `ker (x₀ + x₁ + x₂)` is nontrivial yet *not* locally
complemented, because every linear retraction onto it has norm at least `4 / 3`. -/
theorem not_isLocallyComplemented_ker_sum_piLp_one :
    let φ_base : (Fin 3 → ℝ) →ₗ[ℝ] ℝ :=
      { toFun := fun x ↦ x 0 + x 1 + x 2
        map_add' := fun x y ↦ by dsimp; ring
        map_smul' := fun r x ↦ by dsimp; ring }
    let M : Submodule ℝ (PiLp 1 (fun _ : Fin 3 ↦ ℝ)) :=
      LinearMap.ker (φ_base.comp (WithLp.linearEquiv 1 ℝ (Fin 3 → ℝ)).toLinearMap)
    Nontrivial M ∧ ¬ IsLocallyComplemented M := by
  intro φ_base M
  have hmem (u : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) : u ∈ M ↔ u.ofLp 0 + u.ofLp 1 + u.ofLp 2 = 0 :=
    Iff.rfl
  let v₀ : PiLp 1 (fun _ : Fin 3 ↦ ℝ) := WithLp.toLp 1 ![1, -1, 0]
  have hv₀M : v₀ ∈ M := by rw [hmem]; norm_num [v₀]
  have hnt : Nontrivial M := ⟨⟨0, ⟨v₀, hv₀M⟩, fun h ↦ by
    have := congrArg (fun z : M ↦ z.val.ofLp 0) h
    norm_num [v₀] at this⟩⟩
  refine ⟨hnt, fun hloc ↦ ?_⟩
  obtain ⟨P, hfix, hbound⟩ := hloc ⊤ inferInstance (1 / 6) (by norm_num)
  let e₀ : (⊤ : Submodule ℝ (PiLp 1 (fun _ : Fin 3 ↦ ℝ))) := ⟨WithLp.toLp 1 ![1, 0, 0], mem_top⟩
  let e₁ : (⊤ : Submodule ℝ (PiLp 1 (fun _ : Fin 3 ↦ ℝ))) := ⟨WithLp.toLp 1 ![0, 1, 0], mem_top⟩
  let e₂ : (⊤ : Submodule ℝ (PiLp 1 (fun _ : Fin 3 ↦ ℝ))) := ⟨WithLp.toLp 1 ![0, 0, 1], mem_top⟩
  have he₀ : ‖e₀‖ = 1 := by
    change ‖WithLp.toLp 1 (![1, 0, 0] : Fin 3 → ℝ)‖ = 1
    rw [PiLp.norm_eq_of_L1, Fin.sum_univ_three]
    norm_num
  have he₁ : ‖e₁‖ = 1 := by
    change ‖WithLp.toLp 1 (![0, 1, 0] : Fin 3 → ℝ)‖ = 1
    rw [PiLp.norm_eq_of_L1, Fin.sum_univ_three]
    norm_num
  have he₂ : ‖e₂‖ = 1 := by
    change ‖WithLp.toLp 1 (![0, 0, 1] : Fin 3 → ℝ)‖ = 1
    rw [PiLp.norm_eq_of_L1, Fin.sum_univ_three]
    norm_num
  have hdiff01 : (e₀ - e₁ : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) ∈ M := by
    rw [hmem]; norm_num [e₀, e₁]
  have hdiff02 : (e₀ - e₂ : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) ∈ M := by
    rw [hmem]; norm_num [e₀, e₂]
  have hP01 : (P e₀ : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) - (P e₁ : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) =
      (e₀ : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) - (e₁ : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) := by
    have h1 := hfix (e₀ - e₁) hdiff01
    simpa only [map_sub, Submodule.coe_sub] using h1
  have hP02 : (P e₀ : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) - (P e₂ : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) =
      (e₀ : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) - (e₂ : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) := by
    have h2 := hfix (e₀ - e₂) hdiff02
    simpa only [map_sub, Submodule.coe_sub] using h2
  set u₀ : PiLp 1 (fun _ : Fin 3 ↦ ℝ) := (P e₀).val
  set u₁ : PiLp 1 (fun _ : Fin 3 ↦ ℝ) := (P e₁).val
  set u₂ : PiLp 1 (fun _ : Fin 3 ↦ ℝ) := (P e₂).val
  set a := u₀.ofLp 0; set b := u₀.ofLp 1; set c := u₀.ofLp 2
  have habc : a + b + c = 0 := (hmem u₀).1 (P e₀).property
  have hu₁0 : u₁.ofLp 0 = a - 1 := by
    have := congrArg (fun z : PiLp 1 (fun _ : Fin 3 ↦ ℝ) ↦ z.ofLp 0) hP01
    change a - u₁.ofLp 0 = 1 - 0 at this; linarith
  have hu₁1 : u₁.ofLp 1 = b + 1 := by
    have := congrArg (fun z : PiLp 1 (fun _ : Fin 3 ↦ ℝ) ↦ z.ofLp 1) hP01
    change b - u₁.ofLp 1 = 0 - 1 at this; linarith
  have hu₁2 : u₁.ofLp 2 = c := by
    have := congrArg (fun z : PiLp 1 (fun _ : Fin 3 ↦ ℝ) ↦ z.ofLp 2) hP01
    change c - u₁.ofLp 2 = 0 - 0 at this; linarith
  have hu₂0 : u₂.ofLp 0 = a - 1 := by
    have := congrArg (fun z : PiLp 1 (fun _ : Fin 3 ↦ ℝ) ↦ z.ofLp 0) hP02
    change a - u₂.ofLp 0 = 1 - 0 at this; linarith
  have hu₂1 : u₂.ofLp 1 = b := by
    have := congrArg (fun z : PiLp 1 (fun _ : Fin 3 ↦ ℝ) ↦ z.ofLp 1) hP02
    change b - u₂.ofLp 1 = 0 - 0 at this; linarith
  have hu₂2 : u₂.ofLp 2 = c + 1 := by
    have := congrArg (fun z : PiLp 1 (fun _ : Fin 3 ↦ ℝ) ↦ z.ofLp 2) hP02
    change c - u₂.ofLp 2 = 0 - 1 at this; linarith
  have hnorm_sum : (4 : ℝ) ≤ ‖u₀‖ + ‖u₁‖ + ‖u₂‖ := by
    rw [PiLp.norm_eq_of_L1, PiLp.norm_eq_of_L1, PiLp.norm_eq_of_L1,
      Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, hu₁0, hu₁1, hu₁2, hu₂0, hu₂1, hu₂2]
    change 4 ≤ (|a| + |b| + |c|) + (|a - 1| + |b + 1| + |c|) + (|a - 1| + |b| + |c + 1|)
    linarith [le_abs_self a, neg_le_abs (a - 1), neg_le_abs b, le_abs_self (b + 1),
      neg_le_abs c, le_abs_self (c + 1)]
  have hb0 : ‖u₀‖ ≤ 1 + 1 / 6 := by simpa [u₀, he₀] using hbound e₀
  have hb1 : ‖u₁‖ ≤ 1 + 1 / 6 := by simpa [u₁, he₁] using hbound e₁
  have hb2 : ‖u₂‖ ≤ 1 + 1 / 6 := by simpa [u₂, he₂] using hbound e₂
  linarith

end Witnesses

end PaperLib.Analysis.Normed.L1Predual
