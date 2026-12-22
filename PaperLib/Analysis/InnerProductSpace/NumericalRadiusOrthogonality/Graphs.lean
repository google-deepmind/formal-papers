module

public import PaperLib.Analysis.InnerProductSpace.NumericalRadiusOrthogonality.Defs
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.LinearAlgebra.Projectivization.Basic

/-!
# Projective Numerical Radius Orthographs and Unitary/Matrix Graph Isomorphisms

This module defines the projective numerical radius orthograph `Γ(·, ⊥⊥_w)` and strong numerical
radius orthograph `Γ(·, ⊥⊥_w^s)` on bounded linear operators, self-adjoint operators, square
matrices, and Hermitian matrices, together with their non-invertible vertex subsets, unitary
conjugation graph isomorphisms (`LinearIsometryEquiv.numRadiusOrthographIso`,
`LinearIsometryEquiv.strongNumRadiusOrthographIso`, and self-adjoint counterparts), and isometric
`*`-algebraic matrix-to-operator graph isomorphisms via `Matrix.toEuclideanCLM`.

## Main declarations

- `ContinuousLinearMap.numRadiusOrthograph`,
  `ContinuousLinearMap.strongNumRadiusOrthograph`,
  `ContinuousLinearMap.numRadiusOrthographSelfAdjoint`,
  `ContinuousLinearMap.strongNumRadiusOrthographSelfAdjoint`,
  `ContinuousLinearMap.nonInvertibleProjSet`,
  `ContinuousLinearMap.nonInvertibleSelfAdjointProjSet`: projective operator orthographs and
  non-invertible vertex subsets, with `_adj_mk`, `_adj_iff_rep`, and `mem_*` APIs.
- `LinearIsometryEquiv.conjOpRingEquiv`, `LinearIsometryEquiv.conjOpLinearEquiv`,
  `LinearIsometryEquiv.conjSelfAdjointLinearEquiv`,
  `LinearIsometryEquiv.numRadiusOrthographIso`,
  `LinearIsometryEquiv.strongNumRadiusOrthographIso`,
  `LinearIsometryEquiv.numRadiusOrthographSelfAdjointIso`,
  `LinearIsometryEquiv.strongNumRadiusOrthographSelfAdjointIso`,
  `LinearIsometryEquiv.bijOn_nonInvertibleProjSet`,
  `LinearIsometryEquiv.bijOn_nonInvertibleSelfAdjointProjSet`: unitary conjugation equivalences
  and orthograph isomorphisms preserving non-invertible vertex subsets.
- `Matrix.toEuclideanCLMLinearEquiv`, `Matrix.numRadiusOrthograph`,
  `Matrix.strongNumRadiusOrthograph`, `Matrix.toEuclideanCLMSelfAdjointEquiv`,
  `Matrix.numRadiusOrthographHermitian`, `Matrix.strongNumRadiusOrthographHermitian`,
  `Matrix.nonInvertibleProjSet`, `Matrix.nonInvertibleHermitianProjSet`,
  `Matrix.numRadiusOrthographIso`, `Matrix.strongNumRadiusOrthographIso`,
  `Matrix.numRadiusOrthographHermitianIso`, `Matrix.strongNumRadiusOrthographHermitianIso`,
  `Matrix.bijOn_nonInvertibleProjSet`, `Matrix.bijOn_nonInvertibleHermitianProjSet`: matrix and
  Hermitian projective orthographs and isomorphisms onto Euclidean operator orthographs.

## References

* Shaoxing Sun, Jinchuan Hou, Xiaofei Qi, *Orthograph related to mutual (strong) numerical
  radius orthogonality on operator algebra*, arXiv:2610.33422 (2026) (source licensed under CC
  BY 4.0).
-/

public section

open scoped InnerProductSpace LinearAlgebra.Projectivization

private lemma proj_isUnit_smul_iff {R 𝕜 : Type*} [Ring R] [DivisionRing 𝕜] [Module 𝕜 R]
    [SMulCommClass 𝕜 R R] [IsScalarTower 𝕜 R R] {c : 𝕜} (hc : c ≠ 0) {a : R} :
    IsUnit (c • a) ↔ IsUnit a := by
  have fwd : ∀ {d : 𝕜} {x : R}, d ≠ 0 → IsUnit x → IsUnit (d • x) := by
    rintro d x hd ⟨u, rfl⟩
    refine ⟨⟨d • (u : R), d⁻¹ • ((u⁻¹ : Rˣ) : R), ?_, ?_⟩, rfl⟩
    · rw [smul_mul_assoc, mul_smul_comm, smul_smul, mul_inv_cancel₀ hd, one_smul, Units.mul_inv]
    · rw [smul_mul_assoc, mul_smul_comm, smul_smul, inv_mul_cancel₀ hd, one_smul, Units.inv_mul]
  refine ⟨fun h ↦ ?_, fwd hc⟩
  simpa [inv_smul_smul₀ hc] using fwd (inv_ne_zero hc) h

private lemma proj_mulEquiv_isUnit_iff {R S : Type*} [Monoid R] [Monoid S] (e : R ≃* S) {x : R} :
    IsUnit (e x) ↔ IsUnit x :=
  ⟨fun h ↦ by simpa using h.map e.symm.toMonoidHom, fun h ↦ h.map e.toMonoidHom⟩

private def projMutualAdj {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]
    (R : V → V → Prop)
    (hscale : ∀ (a : K) (u v : V), a ≠ 0 → (R (a • u) v ↔ R u v) ∧ (R u (a • v) ↔ R u v)) :
    ℙ K V → ℙ K V → Prop :=
  Projectivization.lift
    (fun A ↦ Projectivization.lift
      (fun B ↦ R A.val B.val ∧ R B.val A.val)
      (fun b₁ b₂ t ht ↦ propext <| by
        have ht0 : t ≠ 0 := fun h ↦ b₁.property (by simpa [h] using ht)
        have h1 := (hscale t A.val b₂.val ht0).2
        have h2 := (hscale t b₂.val A.val ht0).1
        rw [← ht] at h1 h2
        exact and_congr h1 h2))
    (fun a₁ a₂ t ht ↦ funext fun p ↦ propext <| by
      induction p using Projectivization.ind with | h B hB =>
      simp only [Projectivization.lift_mk]
      have ht0 : t ≠ 0 := fun h ↦ a₁.property (by simpa [h] using ht)
      have h1 := (hscale t a₂.val B ht0).1
      have h2 := (hscale t B a₂.val ht0).2
      rw [← ht] at h1 h2
      exact and_congr h1 h2)

private lemma projMutualAdj_mk {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]
    {R : V → V → Prop}
    {hscale : ∀ (a : K) (u v : V), a ≠ 0 → (R (a • u) v ↔ R u v) ∧ (R u (a • v) ↔ R u v)}
    {A B : V} (hA : A ≠ 0) (hB : B ≠ 0) :
    projMutualAdj R hscale (Projectivization.mk K A hA) (Projectivization.mk K B hB) ↔
      R A B ∧ R B A := by
  rfl

private lemma projMutualAdj_symm {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]
    {R : V → V → Prop}
    {hscale : ∀ (a : K) (u v : V), a ≠ 0 → (R (a • u) v ↔ R u v) ∧ (R u (a • v) ↔ R u v)}
    {p q : ℙ K V} (h : projMutualAdj R hscale p q) : projMutualAdj R hscale q p := by
  induction p using Projectivization.ind with | h A hA =>
  induction q using Projectivization.ind with | h B hB =>
  rw [projMutualAdj_mk] at h ⊢
  exact ⟨h.2, h.1⟩

private def projNonUnitSet {K R : Type*} [DivisionRing K] [Ring R] [Module K R]
    [SMulCommClass K R R] [IsScalarTower K R R] : Set (ℙ K R) :=
  {p | Projectivization.lift (fun A : {x : R // x ≠ 0} ↦ ¬ IsUnit A.val)
    (fun a₁ a₂ t ht ↦ propext <| by
      have ht0 : t ≠ 0 := fun h ↦ a₁.property (by simpa [h] using ht)
      have h1 := proj_isUnit_smul_iff ht0 (a := a₂.val)
      rw [← ht] at h1
      exact not_congr h1) p}

namespace ContinuousLinearMap

/-! ### Projective Operator Orthographs -/

section ProjectiveGraphs

variable (𝕜 E : Type*) [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- Projective numerical radius orthograph `Γ(ℬ(E), ⊥⊥_w)` on `ℙ 𝕜 (E →L[𝕜] E)`. -/
def numRadiusOrthograph : SimpleGraph (ℙ 𝕜 (E →L[𝕜] E)) where
  Adj p q := p ≠ q ∧ projMutualAdj (IsNumericalRadiusOrthogonal 𝕜)
    (fun _ _ _ ha ↦ ⟨isNumericalRadiusOrthogonal_smul_left_iff ha,
      isNumericalRadiusOrthogonal_smul_right_iff ha⟩) p q
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, projMutualAdj_symm h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Projective strong numerical radius orthograph `Γ(ℬ(E), ⊥⊥_w^s)` on `ℙ 𝕜 (E →L[𝕜] E)`. -/
def strongNumRadiusOrthograph : SimpleGraph (ℙ 𝕜 (E →L[𝕜] E)) where
  Adj p q := p ≠ q ∧ projMutualAdj IsStrongNumericalRadiusOrthogonal
    (fun _ _ _ ha ↦ ⟨isStrongNumericalRadiusOrthogonal_smul_left_iff ha,
      isStrongNumericalRadiusOrthogonal_smul_right_iff ha⟩) p q
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, projMutualAdj_symm h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- The set of projective rays of non-invertible bounded linear operators in `ℙ 𝕜 (E →L[𝕜] E)`. -/
def nonInvertibleProjSet : Set (ℙ 𝕜 (E →L[𝕜] E)) :=
  projNonUnitSet

variable {𝕜 E}

@[simp]
theorem numRadiusOrthograph_adj_mk {A B : E →L[𝕜] E} (hA : A ≠ 0) (hB : B ≠ 0) :
    (numRadiusOrthograph 𝕜 E).Adj
        (Projectivization.mk 𝕜 A hA) (Projectivization.mk 𝕜 B hB) ↔
      Projectivization.mk 𝕜 A hA ≠ Projectivization.mk 𝕜 B hB ∧
        IsNumericalRadiusOrthogonal 𝕜 A B ∧ IsNumericalRadiusOrthogonal 𝕜 B A := by
  exact and_congr_right fun _ ↦ projMutualAdj_mk hA hB

/-- Characterization of adjacency in `numRadiusOrthograph` via canonical representatives. -/
theorem numRadiusOrthograph_adj_iff_rep {p q : ℙ 𝕜 (E →L[𝕜] E)} :
    (numRadiusOrthograph 𝕜 E).Adj p q ↔
      p ≠ q ∧ IsNumericalRadiusOrthogonal 𝕜 p.rep q.rep ∧
        IsNumericalRadiusOrthogonal 𝕜 q.rep p.rep := by
  conv_lhs => rw [← p.mk_rep, ← q.mk_rep]
  rw [numRadiusOrthograph_adj_mk, Projectivization.mk_rep, Projectivization.mk_rep]

@[simp]
theorem strongNumRadiusOrthograph_adj_mk {A B : E →L[𝕜] E} (hA : A ≠ 0) (hB : B ≠ 0) :
    (strongNumRadiusOrthograph 𝕜 E).Adj
        (Projectivization.mk 𝕜 A hA) (Projectivization.mk 𝕜 B hB) ↔
      Projectivization.mk 𝕜 A hA ≠ Projectivization.mk 𝕜 B hB ∧
        IsStrongNumericalRadiusOrthogonal A B ∧ IsStrongNumericalRadiusOrthogonal B A := by
  exact and_congr_right fun _ ↦ projMutualAdj_mk hA hB

/-- Characterization of adjacency in `strongNumRadiusOrthograph` via representatives. -/
theorem strongNumRadiusOrthograph_adj_iff_rep {p q : ℙ 𝕜 (E →L[𝕜] E)} :
    (strongNumRadiusOrthograph 𝕜 E).Adj p q ↔
      p ≠ q ∧ IsStrongNumericalRadiusOrthogonal p.rep q.rep ∧
        IsStrongNumericalRadiusOrthogonal q.rep p.rep := by
  conv_lhs => rw [← p.mk_rep, ← q.mk_rep]
  rw [strongNumRadiusOrthograph_adj_mk, Projectivization.mk_rep, Projectivization.mk_rep]

@[simp]
theorem mem_nonInvertibleProjSet_mk {A : E →L[𝕜] E} (hA : A ≠ 0) :
    Projectivization.mk 𝕜 A hA ∈ nonInvertibleProjSet 𝕜 E ↔ ¬ IsUnit A := by
  rw [nonInvertibleProjSet, projNonUnitSet, Set.mem_ofPred_eq, Projectivization.lift_mk]

/-- Membership in `nonInvertibleProjSet` via canonical representatives. -/
theorem mem_nonInvertibleProjSet_iff_rep {p : ℙ 𝕜 (E →L[𝕜] E)} :
    p ∈ nonInvertibleProjSet 𝕜 E ↔ ¬ IsUnit p.rep := by
  conv_lhs => rw [← p.mk_rep]
  exact mem_nonInvertibleProjSet_mk _

variable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma isSelfAdjoint_smul_left_iff {r : ℝ} (hr : r ≠ 0)
    (A B : selfAdjoint (H →L[ℂ] H)) :
    (IsNumericalRadiusOrthogonal ℂ ((r • A : selfAdjoint (H →L[ℂ] H)) : H →L[ℂ] H)
        (B : H →L[ℂ] H) ↔
      IsNumericalRadiusOrthogonal ℂ (A : H →L[ℂ] H) (B : H →L[ℂ] H)) ∧
    (IsNumericalRadiusOrthogonal ℂ (A : H →L[ℂ] H)
        ((r • B : selfAdjoint (H →L[ℂ] H)) : H →L[ℂ] H) ↔
      IsNumericalRadiusOrthogonal ℂ (A : H →L[ℂ] H) (B : H →L[ℂ] H)) := by
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  rw [selfAdjoint.val_smul, RCLike.real_smul_eq_coe_smul (K := ℂ),
    selfAdjoint.val_smul, RCLike.real_smul_eq_coe_smul (K := ℂ)]
  exact ⟨isNumericalRadiusOrthogonal_smul_left_iff hrC,
    isNumericalRadiusOrthogonal_smul_right_iff hrC⟩

private lemma isSelfAdjoint_strong_smul_iff {r : ℝ} (hr : r ≠ 0)
    (A B : selfAdjoint (H →L[ℂ] H)) :
    (IsStrongNumericalRadiusOrthogonal ((r • A : selfAdjoint (H →L[ℂ] H)) : H →L[ℂ] H)
        (B : H →L[ℂ] H) ↔
      IsStrongNumericalRadiusOrthogonal (A : H →L[ℂ] H) (B : H →L[ℂ] H)) ∧
    (IsStrongNumericalRadiusOrthogonal (A : H →L[ℂ] H)
        ((r • B : selfAdjoint (H →L[ℂ] H)) : H →L[ℂ] H) ↔
      IsStrongNumericalRadiusOrthogonal (A : H →L[ℂ] H) (B : H →L[ℂ] H)) := by
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  rw [selfAdjoint.val_smul, RCLike.real_smul_eq_coe_smul (K := ℂ),
    selfAdjoint.val_smul, RCLike.real_smul_eq_coe_smul (K := ℂ)]
  exact ⟨isStrongNumericalRadiusOrthogonal_smul_left_iff hrC,
    isStrongNumericalRadiusOrthogonal_smul_right_iff hrC⟩

/-- Projective numerical radius orthograph `Γ(ℬ_s(H), ⊥⊥_w)` on `ℙ ℝ (selfAdjoint (H →L[ℂ] H))`. -/
noncomputable def numRadiusOrthographSelfAdjoint :
    SimpleGraph (ℙ ℝ (selfAdjoint (H →L[ℂ] H))) where
  Adj p q := p ≠ q ∧ projMutualAdj
    (fun A B : selfAdjoint (H →L[ℂ] H) ↦ IsNumericalRadiusOrthogonal ℂ (A : H →L[ℂ] H) B)
    (fun _ A B hr ↦ isSelfAdjoint_smul_left_iff H hr A B) p q
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, projMutualAdj_symm h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Projective strong numerical radius orthograph `Γ(ℬ_s(H), ⊥⊥_w^s)` on
`ℙ ℝ (selfAdjoint (H →L[ℂ] H))`. -/
noncomputable def strongNumRadiusOrthographSelfAdjoint :
    SimpleGraph (ℙ ℝ (selfAdjoint (H →L[ℂ] H))) where
  Adj p q := p ≠ q ∧ projMutualAdj
    (fun A B : selfAdjoint (H →L[ℂ] H) ↦ IsStrongNumericalRadiusOrthogonal (A : H →L[ℂ] H) B)
    (fun _ A B hr ↦ isSelfAdjoint_strong_smul_iff H hr A B) p q
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, projMutualAdj_symm h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- The set of projective rays of non-invertible self-adjoint operators in
`ℙ ℝ (selfAdjoint (H →L[ℂ] H))`. -/
noncomputable def nonInvertibleSelfAdjointProjSet : Set (ℙ ℝ (selfAdjoint (H →L[ℂ] H))) :=
  {p | Projectivization.lift
    (fun A : {x : selfAdjoint (H →L[ℂ] H) // x ≠ 0} ↦ ¬ IsUnit (A.val : H →L[ℂ] H))
    (fun a₁ a₂ t ht ↦ propext <| by
      have ht0 : t ≠ 0 := fun h ↦ a₁.property (by simpa [h] using ht)
      have h1 : IsUnit ((t • a₂.val : selfAdjoint (H →L[ℂ] H)) : H →L[ℂ] H) ↔
          IsUnit (a₂.val : H →L[ℂ] H) := by
        rw [selfAdjoint.val_smul, RCLike.real_smul_eq_coe_smul (K := ℂ)]
        exact proj_isUnit_smul_iff (Complex.ofReal_ne_zero.mpr ht0)
      rw [← ht] at h1
      exact not_congr h1) p}

variable {H}

@[simp]
theorem numRadiusOrthographSelfAdjoint_adj_mk {A B : selfAdjoint (H →L[ℂ] H)}
    (hA : A ≠ 0) (hB : B ≠ 0) :
    (numRadiusOrthographSelfAdjoint H).Adj
        (Projectivization.mk ℝ A hA) (Projectivization.mk ℝ B hB) ↔
      Projectivization.mk ℝ A hA ≠ Projectivization.mk ℝ B hB ∧
        IsNumericalRadiusOrthogonal ℂ (A : H →L[ℂ] H) B ∧
        IsNumericalRadiusOrthogonal ℂ (B : H →L[ℂ] H) A := by
  exact and_congr_right fun _ ↦ projMutualAdj_mk hA hB

/-- Characterization of adjacency in `numRadiusOrthographSelfAdjoint` via representatives. -/
theorem numRadiusOrthographSelfAdjoint_adj_iff_rep {p q : ℙ ℝ (selfAdjoint (H →L[ℂ] H))} :
    (numRadiusOrthographSelfAdjoint H).Adj p q ↔
      p ≠ q ∧ IsNumericalRadiusOrthogonal ℂ (p.rep : H →L[ℂ] H) q.rep ∧
        IsNumericalRadiusOrthogonal ℂ (q.rep : H →L[ℂ] H) p.rep := by
  conv_lhs => rw [← p.mk_rep, ← q.mk_rep]
  rw [numRadiusOrthographSelfAdjoint_adj_mk, Projectivization.mk_rep, Projectivization.mk_rep]

@[simp]
theorem strongNumRadiusOrthographSelfAdjoint_adj_mk {A B : selfAdjoint (H →L[ℂ] H)}
    (hA : A ≠ 0) (hB : B ≠ 0) :
    (strongNumRadiusOrthographSelfAdjoint H).Adj
        (Projectivization.mk ℝ A hA) (Projectivization.mk ℝ B hB) ↔
      Projectivization.mk ℝ A hA ≠ Projectivization.mk ℝ B hB ∧
        IsStrongNumericalRadiusOrthogonal (A : H →L[ℂ] H) B ∧
        IsStrongNumericalRadiusOrthogonal (B : H →L[ℂ] H) A := by
  exact and_congr_right fun _ ↦ projMutualAdj_mk hA hB

/-- Characterization of adjacency in `strongNumRadiusOrthographSelfAdjoint` via
representatives. -/
theorem strongNumRadiusOrthographSelfAdjoint_adj_iff_rep
    {p q : ℙ ℝ (selfAdjoint (H →L[ℂ] H))} :
    (strongNumRadiusOrthographSelfAdjoint H).Adj p q ↔
      p ≠ q ∧ IsStrongNumericalRadiusOrthogonal (p.rep : H →L[ℂ] H) q.rep ∧
        IsStrongNumericalRadiusOrthogonal (q.rep : H →L[ℂ] H) p.rep := by
  conv_lhs => rw [← p.mk_rep, ← q.mk_rep]
  rw [strongNumRadiusOrthographSelfAdjoint_adj_mk, Projectivization.mk_rep,
    Projectivization.mk_rep]

@[simp]
theorem mem_nonInvertibleSelfAdjointProjSet_mk {A : selfAdjoint (H →L[ℂ] H)} (hA : A ≠ 0) :
    Projectivization.mk ℝ A hA ∈ nonInvertibleSelfAdjointProjSet H ↔
      ¬ IsUnit (A : H →L[ℂ] H) := by
  rw [nonInvertibleSelfAdjointProjSet, Set.mem_ofPred_eq, Projectivization.lift_mk]

/-- Membership in `nonInvertibleSelfAdjointProjSet` via canonical representatives. -/
theorem mem_nonInvertibleSelfAdjointProjSet_iff_rep {p : ℙ ℝ (selfAdjoint (H →L[ℂ] H))} :
    p ∈ nonInvertibleSelfAdjointProjSet H ↔ ¬ IsUnit (p.rep : H →L[ℂ] H) := by
  conv_lhs => rw [← p.mk_rep]
  exact mem_nonInvertibleSelfAdjointProjSet_mk _

end ProjectiveGraphs

end ContinuousLinearMap

/-! ### Unitary Conjugation Graph Isomorphisms -/

namespace LinearIsometryEquiv

section UnitaryGraphIso

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

/-- Unitary conjugation as a ring equivalence `(E →L[𝕜] E) ≃+* (F →L[𝕜] F)`. -/
def conjOpRingEquiv (U : F ≃ₗᵢ[𝕜] E) : (E →L[𝕜] E) ≃+* (F →L[𝕜] F) where
  toFun T := (U.symm : E →L[𝕜] F) ∘L T ∘L (U : F →L[𝕜] E)
  invFun S := (U : F →L[𝕜] E) ∘L S ∘L (U.symm : E →L[𝕜] F)
  left_inv T := by ext x; simp
  right_inv S := by ext x; simp
  map_mul' S T := by
    ext x
    simp [ContinuousLinearMap.mul_def]
  map_add' S T := by
    ext x
    simp

/-- Unitary conjugation as a linear equivalence `(E →L[𝕜] E) ≃ₗ[𝕜] (F →L[𝕜] F)`. -/
def conjOpLinearEquiv (U : F ≃ₗᵢ[𝕜] E) : (E →L[𝕜] E) ≃ₗ[𝕜] (F →L[𝕜] F) where
  toFun T := U.conjOpRingEquiv T
  invFun S := U.conjOpRingEquiv.symm S
  left_inv := U.conjOpRingEquiv.left_inv
  right_inv := U.conjOpRingEquiv.right_inv
  map_add' := U.conjOpRingEquiv.map_add
  map_smul' c T := by ext x; simp [conjOpRingEquiv]

@[simp]
theorem conjOpLinearEquiv_apply (U : F ≃ₗᵢ[𝕜] E) (T : E →L[𝕜] E) :
    U.conjOpLinearEquiv T = (U.symm : E →L[𝕜] F) ∘L T ∘L (U : F →L[𝕜] E) := by
  rfl

@[simp]
theorem conjOpLinearEquiv_symm_apply (U : F ≃ₗᵢ[𝕜] E) (S : F →L[𝕜] F) :
    U.conjOpLinearEquiv.symm S = (U : F →L[𝕜] E) ∘L S ∘L (U.symm : E →L[𝕜] F) := by
  rfl

/-- Unitary conjugation induces a graph isomorphism of projective numerical radius orthographs. -/
def numRadiusOrthographIso (U : F ≃ₗᵢ[𝕜] E) :
    ContinuousLinearMap.numRadiusOrthograph 𝕜 E ≃g
      ContinuousLinearMap.numRadiusOrthograph 𝕜 F where
  toFun := Projectivization.map U.conjOpLinearEquiv.toLinearMap U.conjOpLinearEquiv.injective
  invFun := Projectivization.map U.conjOpLinearEquiv.symm.toLinearMap
    U.conjOpLinearEquiv.symm.injective
  left_inv p := by
    induction p using Projectivization.ind with | h A hA =>
    rw [Projectivization.map_mk, Projectivization.map_mk]
    have hinv : U.conjOpLinearEquiv.symm.toLinearMap (U.conjOpLinearEquiv.toLinearMap A) = A :=
      U.conjOpLinearEquiv.symm_apply_apply A
    simp_rw [hinv]
  right_inv q := by
    induction q using Projectivization.ind with | h B hB =>
    rw [Projectivization.map_mk, Projectivization.map_mk]
    have hinv : U.conjOpLinearEquiv.toLinearMap (U.conjOpLinearEquiv.symm.toLinearMap B) = B :=
      U.conjOpLinearEquiv.apply_symm_apply B
    simp_rw [hinv]
  map_rel_iff' {p q} := by
    induction p using Projectivization.ind with | h A hA =>
    induction q using Projectivization.ind with | h B hB =>
    have hinj := Projectivization.map_injective
      U.conjOpLinearEquiv.toLinearMap U.conjOpLinearEquiv.injective
    have hne : Projectivization.mk 𝕜 (U.conjOpLinearEquiv.toLinearMap A) _ ≠
          Projectivization.mk 𝕜 (U.conjOpLinearEquiv.toLinearMap B) _ ↔
        Projectivization.mk 𝕜 A hA ≠ Projectivization.mk 𝕜 B hB :=
      hinj.ne_iff (x := Projectivization.mk 𝕜 A hA) (y := Projectivization.mk 𝕜 B hB)
    change (ContinuousLinearMap.numRadiusOrthograph 𝕜 F).Adj
        (Projectivization.map U.conjOpLinearEquiv.toLinearMap U.conjOpLinearEquiv.injective
          (Projectivization.mk 𝕜 A hA))
        (Projectivization.map U.conjOpLinearEquiv.toLinearMap U.conjOpLinearEquiv.injective
          (Projectivization.mk 𝕜 B hB)) ↔
      (ContinuousLinearMap.numRadiusOrthograph 𝕜 E).Adj
        (Projectivization.mk 𝕜 A hA) (Projectivization.mk 𝕜 B hB)
    rw [Projectivization.map_mk, Projectivization.map_mk,
      ContinuousLinearMap.numRadiusOrthograph_adj_mk,
      ContinuousLinearMap.numRadiusOrthograph_adj_mk, hne]
    simp only [LinearEquiv.coe_toLinearMap, conjOpLinearEquiv_apply,
      ContinuousLinearMap.isNumericalRadiusOrthogonal_linearIsometryEquiv_conj_iff]

/-- Unitary conjugation induces a graph isomorphism of projective strong numerical radius
orthographs. -/
def strongNumRadiusOrthographIso (U : F ≃ₗᵢ[𝕜] E) :
    ContinuousLinearMap.strongNumRadiusOrthograph 𝕜 E ≃g
      ContinuousLinearMap.strongNumRadiusOrthograph 𝕜 F where
  toFun := Projectivization.map U.conjOpLinearEquiv.toLinearMap U.conjOpLinearEquiv.injective
  invFun := Projectivization.map U.conjOpLinearEquiv.symm.toLinearMap
    U.conjOpLinearEquiv.symm.injective
  left_inv p := by
    induction p using Projectivization.ind with | h A hA =>
    rw [Projectivization.map_mk, Projectivization.map_mk]
    have hinv : U.conjOpLinearEquiv.symm.toLinearMap (U.conjOpLinearEquiv.toLinearMap A) = A :=
      U.conjOpLinearEquiv.symm_apply_apply A
    simp_rw [hinv]
  right_inv q := by
    induction q using Projectivization.ind with | h B hB =>
    rw [Projectivization.map_mk, Projectivization.map_mk]
    have hinv : U.conjOpLinearEquiv.toLinearMap (U.conjOpLinearEquiv.symm.toLinearMap B) = B :=
      U.conjOpLinearEquiv.apply_symm_apply B
    simp_rw [hinv]
  map_rel_iff' {p q} := by
    induction p using Projectivization.ind with | h A hA =>
    induction q using Projectivization.ind with | h B hB =>
    have hinj := Projectivization.map_injective
      U.conjOpLinearEquiv.toLinearMap U.conjOpLinearEquiv.injective
    have hne : Projectivization.mk 𝕜 (U.conjOpLinearEquiv.toLinearMap A) _ ≠
          Projectivization.mk 𝕜 (U.conjOpLinearEquiv.toLinearMap B) _ ↔
        Projectivization.mk 𝕜 A hA ≠ Projectivization.mk 𝕜 B hB :=
      hinj.ne_iff (x := Projectivization.mk 𝕜 A hA) (y := Projectivization.mk 𝕜 B hB)
    change (ContinuousLinearMap.strongNumRadiusOrthograph 𝕜 F).Adj
        (Projectivization.map U.conjOpLinearEquiv.toLinearMap U.conjOpLinearEquiv.injective
          (Projectivization.mk 𝕜 A hA))
        (Projectivization.map U.conjOpLinearEquiv.toLinearMap U.conjOpLinearEquiv.injective
          (Projectivization.mk 𝕜 B hB)) ↔
      (ContinuousLinearMap.strongNumRadiusOrthograph 𝕜 E).Adj
        (Projectivization.mk 𝕜 A hA) (Projectivization.mk 𝕜 B hB)
    rw [Projectivization.map_mk, Projectivization.map_mk,
      ContinuousLinearMap.strongNumRadiusOrthograph_adj_mk,
      ContinuousLinearMap.strongNumRadiusOrthograph_adj_mk, hne]
    simp only [LinearEquiv.coe_toLinearMap, conjOpLinearEquiv_apply,
      ContinuousLinearMap.isStrongNumericalRadiusOrthogonal_linearIsometryEquiv_conj_iff]

/-- Unitary conjugation restricts to a bijection between non-invertible projective sets. -/
theorem bijOn_nonInvertibleProjSet (U : F ≃ₗᵢ[𝕜] E) :
    Set.BijOn (U.strongNumRadiusOrthographIso)
      (ContinuousLinearMap.nonInvertibleProjSet 𝕜 E)
      (ContinuousLinearMap.nonInvertibleProjSet 𝕜 F) := by
  refine ⟨fun p hp ↦ ?_, (U.strongNumRadiusOrthographIso).injective.injOn, fun q hq ↦ ?_⟩
  · induction p using Projectivization.ind with | h A hA =>
    change Projectivization.map U.conjOpLinearEquiv.toLinearMap U.conjOpLinearEquiv.injective
        (Projectivization.mk 𝕜 A hA) ∈ ContinuousLinearMap.nonInvertibleProjSet 𝕜 F
    change Projectivization.mk 𝕜 A hA ∈ ContinuousLinearMap.nonInvertibleProjSet 𝕜 E at hp
    rw [ContinuousLinearMap.mem_nonInvertibleProjSet_mk] at hp
    rw [Projectivization.map_mk, ContinuousLinearMap.mem_nonInvertibleProjSet_mk]
    exact mt (proj_mulEquiv_isUnit_iff U.conjOpRingEquiv.toMulEquiv (x := A)).mp hp
  · induction q using Projectivization.ind with | h B hB =>
    change Projectivization.mk 𝕜 B hB ∈ ContinuousLinearMap.nonInvertibleProjSet 𝕜 F at hq
    rw [ContinuousLinearMap.mem_nonInvertibleProjSet_mk] at hq
    have hB' : U.conjOpLinearEquiv.symm B ≠ 0 :=
      (LinearEquiv.map_ne_zero_iff U.conjOpLinearEquiv.symm).mpr hB
    refine ⟨Projectivization.mk 𝕜 (U.conjOpLinearEquiv.symm B) hB', ?_, ?_⟩
    · rw [ContinuousLinearMap.mem_nonInvertibleProjSet_mk]
      exact mt (proj_mulEquiv_isUnit_iff U.conjOpRingEquiv.symm.toMulEquiv (x := B)).mp hq
    · change Projectivization.map U.conjOpLinearEquiv.toLinearMap U.conjOpLinearEquiv.injective
          (Projectivization.mk 𝕜 (U.conjOpLinearEquiv.symm B) hB') = Projectivization.mk 𝕜 B hB
      rw [Projectivization.map_mk]
      have hinv : U.conjOpLinearEquiv.toLinearMap (U.conjOpLinearEquiv.symm B) = B :=
        U.conjOpLinearEquiv.apply_symm_apply B
      simp_rw [hinv]

end UnitaryGraphIso

section SelfAdjointGraphIso

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

private lemma adjoint_coe_eq_symm (U : F ≃ₗᵢ[ℂ] E) :
    (U : F →L[ℂ] E).adjoint = (U.symm : E →L[ℂ] F) := by
  apply ContinuousLinearMap.ext
  intro x
  apply ext_inner_left ℂ
  intro y
  rw [ContinuousLinearMap.adjoint_inner_right]
  simpa using U.inner_map_map y (U.symm x)

private lemma adjoint_conjOpLinearEquiv (U : F ≃ₗᵢ[ℂ] E) (T : E →L[ℂ] E) :
    (U.conjOpLinearEquiv T).adjoint = U.conjOpLinearEquiv T.adjoint := by
  rw [conjOpLinearEquiv_apply, ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_comp, adjoint_coe_eq_symm U, adjoint_coe_eq_symm U.symm]
  rfl

/-- Unitary conjugation restricts to an `ℝ`-linear equivalence on self-adjoint operators. -/
noncomputable def conjSelfAdjointLinearEquiv (U : F ≃ₗᵢ[ℂ] E) :
    selfAdjoint (E →L[ℂ] E) ≃ₗ[ℝ] selfAdjoint (F →L[ℂ] F) where
  toFun A := ⟨U.conjOpLinearEquiv A.val, by
    rw [selfAdjoint.mem_iff, ContinuousLinearMap.star_eq_adjoint,
      adjoint_conjOpLinearEquiv, ← ContinuousLinearMap.star_eq_adjoint, A.property.star_eq]⟩
  invFun B := ⟨U.symm.conjOpLinearEquiv B.val, by
    rw [selfAdjoint.mem_iff, ContinuousLinearMap.star_eq_adjoint,
      adjoint_conjOpLinearEquiv, ← ContinuousLinearMap.star_eq_adjoint, B.property.star_eq]⟩
  left_inv A := by ext x; simp [conjOpLinearEquiv_apply]
  right_inv B := by ext x; simp [conjOpLinearEquiv_apply]
  map_add' A B := by ext x; simp [conjOpLinearEquiv_apply]
  map_smul' r A := by
    ext x
    dsimp
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ), RCLike.real_smul_eq_coe_smul (K := ℂ)]
    simp [conjOpLinearEquiv_apply]

@[simp]
theorem conjSelfAdjointLinearEquiv_val (U : F ≃ₗᵢ[ℂ] E) (A : selfAdjoint (E →L[ℂ] E)) :
    (U.conjSelfAdjointLinearEquiv A : F →L[ℂ] F) = U.conjOpLinearEquiv A.val := by
  rfl

/-- Unitary conjugation induces a graph isomorphism of self-adjoint numerical radius orthographs. -/
noncomputable def numRadiusOrthographSelfAdjointIso (U : F ≃ₗᵢ[ℂ] E) :
    ContinuousLinearMap.numRadiusOrthographSelfAdjoint E ≃g
      ContinuousLinearMap.numRadiusOrthographSelfAdjoint F where
  toFun := Projectivization.map U.conjSelfAdjointLinearEquiv.toLinearMap
    U.conjSelfAdjointLinearEquiv.injective
  invFun := Projectivization.map U.conjSelfAdjointLinearEquiv.symm.toLinearMap
    U.conjSelfAdjointLinearEquiv.symm.injective
  left_inv p := by
    induction p using Projectivization.ind with | h A hA =>
    rw [Projectivization.map_mk, Projectivization.map_mk]
    have hinv : U.conjSelfAdjointLinearEquiv.symm.toLinearMap
        (U.conjSelfAdjointLinearEquiv.toLinearMap A) = A :=
      U.conjSelfAdjointLinearEquiv.symm_apply_apply A
    simp_rw [hinv]
  right_inv q := by
    induction q using Projectivization.ind with | h B hB =>
    rw [Projectivization.map_mk, Projectivization.map_mk]
    have hinv : U.conjSelfAdjointLinearEquiv.toLinearMap
        (U.conjSelfAdjointLinearEquiv.symm.toLinearMap B) = B :=
      U.conjSelfAdjointLinearEquiv.apply_symm_apply B
    simp_rw [hinv]
  map_rel_iff' {p q} := by
    induction p using Projectivization.ind with | h A hA =>
    induction q using Projectivization.ind with | h B hB =>
    have hinj := Projectivization.map_injective
      U.conjSelfAdjointLinearEquiv.toLinearMap U.conjSelfAdjointLinearEquiv.injective
    have hne : Projectivization.mk ℝ (U.conjSelfAdjointLinearEquiv.toLinearMap A) _ ≠
          Projectivization.mk ℝ (U.conjSelfAdjointLinearEquiv.toLinearMap B) _ ↔
        Projectivization.mk ℝ A hA ≠ Projectivization.mk ℝ B hB :=
      hinj.ne_iff (x := Projectivization.mk ℝ A hA) (y := Projectivization.mk ℝ B hB)
    change (ContinuousLinearMap.numRadiusOrthographSelfAdjoint F).Adj
        (Projectivization.map U.conjSelfAdjointLinearEquiv.toLinearMap
          U.conjSelfAdjointLinearEquiv.injective (Projectivization.mk ℝ A hA))
        (Projectivization.map U.conjSelfAdjointLinearEquiv.toLinearMap
          U.conjSelfAdjointLinearEquiv.injective (Projectivization.mk ℝ B hB)) ↔
      (ContinuousLinearMap.numRadiusOrthographSelfAdjoint E).Adj
        (Projectivization.mk ℝ A hA) (Projectivization.mk ℝ B hB)
    rw [Projectivization.map_mk, Projectivization.map_mk,
      ContinuousLinearMap.numRadiusOrthographSelfAdjoint_adj_mk,
      ContinuousLinearMap.numRadiusOrthographSelfAdjoint_adj_mk, hne]
    simp only [LinearEquiv.coe_toLinearMap, conjSelfAdjointLinearEquiv_val,
      conjOpLinearEquiv_apply,
      ContinuousLinearMap.isNumericalRadiusOrthogonal_linearIsometryEquiv_conj_iff]

/-- Unitary conjugation induces a graph isomorphism of self-adjoint strong numerical radius
orthographs. -/
noncomputable def strongNumRadiusOrthographSelfAdjointIso (U : F ≃ₗᵢ[ℂ] E) :
    ContinuousLinearMap.strongNumRadiusOrthographSelfAdjoint E ≃g
      ContinuousLinearMap.strongNumRadiusOrthographSelfAdjoint F where
  toFun := Projectivization.map U.conjSelfAdjointLinearEquiv.toLinearMap
    U.conjSelfAdjointLinearEquiv.injective
  invFun := Projectivization.map U.conjSelfAdjointLinearEquiv.symm.toLinearMap
    U.conjSelfAdjointLinearEquiv.symm.injective
  left_inv p := by
    induction p using Projectivization.ind with | h A hA =>
    rw [Projectivization.map_mk, Projectivization.map_mk]
    have hinv : U.conjSelfAdjointLinearEquiv.symm.toLinearMap
        (U.conjSelfAdjointLinearEquiv.toLinearMap A) = A :=
      U.conjSelfAdjointLinearEquiv.symm_apply_apply A
    simp_rw [hinv]
  right_inv q := by
    induction q using Projectivization.ind with | h B hB =>
    rw [Projectivization.map_mk, Projectivization.map_mk]
    have hinv : U.conjSelfAdjointLinearEquiv.toLinearMap
        (U.conjSelfAdjointLinearEquiv.symm.toLinearMap B) = B :=
      U.conjSelfAdjointLinearEquiv.apply_symm_apply B
    simp_rw [hinv]
  map_rel_iff' {p q} := by
    induction p using Projectivization.ind with | h A hA =>
    induction q using Projectivization.ind with | h B hB =>
    have hinj := Projectivization.map_injective
      U.conjSelfAdjointLinearEquiv.toLinearMap U.conjSelfAdjointLinearEquiv.injective
    have hne : Projectivization.mk ℝ (U.conjSelfAdjointLinearEquiv.toLinearMap A) _ ≠
          Projectivization.mk ℝ (U.conjSelfAdjointLinearEquiv.toLinearMap B) _ ↔
        Projectivization.mk ℝ A hA ≠ Projectivization.mk ℝ B hB :=
      hinj.ne_iff (x := Projectivization.mk ℝ A hA) (y := Projectivization.mk ℝ B hB)
    change (ContinuousLinearMap.strongNumRadiusOrthographSelfAdjoint F).Adj
        (Projectivization.map U.conjSelfAdjointLinearEquiv.toLinearMap
          U.conjSelfAdjointLinearEquiv.injective (Projectivization.mk ℝ A hA))
        (Projectivization.map U.conjSelfAdjointLinearEquiv.toLinearMap
          U.conjSelfAdjointLinearEquiv.injective (Projectivization.mk ℝ B hB)) ↔
      (ContinuousLinearMap.strongNumRadiusOrthographSelfAdjoint E).Adj
        (Projectivization.mk ℝ A hA) (Projectivization.mk ℝ B hB)
    rw [Projectivization.map_mk, Projectivization.map_mk,
      ContinuousLinearMap.strongNumRadiusOrthographSelfAdjoint_adj_mk,
      ContinuousLinearMap.strongNumRadiusOrthographSelfAdjoint_adj_mk, hne]
    simp only [LinearEquiv.coe_toLinearMap, conjSelfAdjointLinearEquiv_val,
      conjOpLinearEquiv_apply,
      ContinuousLinearMap.isStrongNumericalRadiusOrthogonal_linearIsometryEquiv_conj_iff]

/-- Unitary conjugation restricts to a bijection between self-adjoint non-invertible sets. -/
theorem bijOn_nonInvertibleSelfAdjointProjSet (U : F ≃ₗᵢ[ℂ] E) :
    Set.BijOn (U.strongNumRadiusOrthographSelfAdjointIso)
      (ContinuousLinearMap.nonInvertibleSelfAdjointProjSet E)
      (ContinuousLinearMap.nonInvertibleSelfAdjointProjSet F) := by
  refine ⟨fun p hp ↦ ?_, (U.strongNumRadiusOrthographSelfAdjointIso).injective.injOn,
    fun q hq ↦ ?_⟩
  · induction p using Projectivization.ind with | h A hA =>
    change Projectivization.map U.conjSelfAdjointLinearEquiv.toLinearMap
        U.conjSelfAdjointLinearEquiv.injective (Projectivization.mk ℝ A hA) ∈
      ContinuousLinearMap.nonInvertibleSelfAdjointProjSet F
    change Projectivization.mk ℝ A hA ∈
      ContinuousLinearMap.nonInvertibleSelfAdjointProjSet E at hp
    rw [ContinuousLinearMap.mem_nonInvertibleSelfAdjointProjSet_mk] at hp
    rw [Projectivization.map_mk, ContinuousLinearMap.mem_nonInvertibleSelfAdjointProjSet_mk,
      LinearEquiv.coe_toLinearMap, conjSelfAdjointLinearEquiv_val, conjOpLinearEquiv_apply]
    exact mt (proj_mulEquiv_isUnit_iff U.conjOpRingEquiv.toMulEquiv (x := A.val)).mp hp
  · induction q using Projectivization.ind with | h B hB =>
    change Projectivization.mk ℝ B hB ∈
      ContinuousLinearMap.nonInvertibleSelfAdjointProjSet F at hq
    rw [ContinuousLinearMap.mem_nonInvertibleSelfAdjointProjSet_mk] at hq
    have hB' : U.conjSelfAdjointLinearEquiv.symm B ≠ 0 :=
      (LinearEquiv.map_ne_zero_iff U.conjSelfAdjointLinearEquiv.symm).mpr hB
    refine ⟨Projectivization.mk ℝ (U.conjSelfAdjointLinearEquiv.symm B) hB', ?_, ?_⟩
    · rw [ContinuousLinearMap.mem_nonInvertibleSelfAdjointProjSet_mk]
      have hval : ((U.conjSelfAdjointLinearEquiv.symm B : selfAdjoint (E →L[ℂ] E)) :
          E →L[ℂ] E) = U.conjOpRingEquiv.symm B.val := by
        ext x
        simp [conjSelfAdjointLinearEquiv, conjOpRingEquiv, conjOpLinearEquiv_apply]
      rw [hval]
      exact mt (proj_mulEquiv_isUnit_iff U.conjOpRingEquiv.symm.toMulEquiv (x := B.val)).mp hq
    · change Projectivization.map U.conjSelfAdjointLinearEquiv.toLinearMap
          U.conjSelfAdjointLinearEquiv.injective
          (Projectivization.mk ℝ (U.conjSelfAdjointLinearEquiv.symm B) hB') =
        Projectivization.mk ℝ B hB
      rw [Projectivization.map_mk]
      have hinv : U.conjSelfAdjointLinearEquiv.toLinearMap (U.conjSelfAdjointLinearEquiv.symm B) =
          B :=
        U.conjSelfAdjointLinearEquiv.apply_symm_apply B
      simp_rw [hinv]

end SelfAdjointGraphIso

end LinearIsometryEquiv

/-! ### Matrix and Hermitian Projective Orthographs and Bridges -/

namespace Matrix

section MatrixGraphs

variable (𝕜 n : Type*) [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- `𝕜`-linear equivalence `Matrix n n 𝕜 ≃ₗ[𝕜] (EuclideanSpace 𝕜 n →L[𝕜] EuclideanSpace 𝕜 n)`
induced by `Matrix.toEuclideanCLM`. -/
noncomputable def toEuclideanCLMLinearEquiv :
    Matrix n n 𝕜 ≃ₗ[𝕜] (EuclideanSpace 𝕜 n →L[𝕜] EuclideanSpace 𝕜 n) :=
  (toEuclideanCLM (n := n) (𝕜 := 𝕜)).toAlgEquiv.toLinearEquiv

@[simp]
theorem toEuclideanCLMLinearEquiv_apply (A : Matrix n n 𝕜) :
    toEuclideanCLMLinearEquiv 𝕜 n A = toEuclideanCLM (𝕜 := 𝕜) A := by
  rfl

@[simp]
theorem toEuclideanCLMLinearEquiv_symm_apply
    (T : EuclideanSpace 𝕜 n →L[𝕜] EuclideanSpace 𝕜 n) :
    (toEuclideanCLMLinearEquiv 𝕜 n).symm T = (toEuclideanCLM (n := n) (𝕜 := 𝕜)).symm T := by
  rfl

/-- Projective matrix numerical radius orthograph `Γ(M_n(𝕜), ⊥⊥_w)`. -/
noncomputable def numRadiusOrthograph : SimpleGraph (ℙ 𝕜 (Matrix n n 𝕜)) :=
  (ContinuousLinearMap.numRadiusOrthograph 𝕜 (EuclideanSpace 𝕜 n)).comap
    (Projectivization.map (toEuclideanCLMLinearEquiv 𝕜 n).toLinearMap
      (toEuclideanCLMLinearEquiv 𝕜 n).injective)

/-- Projective matrix strong numerical radius orthograph `Γ(M_n(𝕜), ⊥⊥_w^s)`. -/
noncomputable def strongNumRadiusOrthograph : SimpleGraph (ℙ 𝕜 (Matrix n n 𝕜)) :=
  (ContinuousLinearMap.strongNumRadiusOrthograph 𝕜 (EuclideanSpace 𝕜 n)).comap
    (Projectivization.map (toEuclideanCLMLinearEquiv 𝕜 n).toLinearMap
      (toEuclideanCLMLinearEquiv 𝕜 n).injective)

/-- The set of projective rays of singular (non-invertible) matrices in `ℙ 𝕜 (Matrix n n 𝕜)`. -/
noncomputable def nonInvertibleProjSet : Set (ℙ 𝕜 (Matrix n n 𝕜)) :=
  (Projectivization.map (toEuclideanCLMLinearEquiv 𝕜 n).toLinearMap
      (toEuclideanCLMLinearEquiv 𝕜 n).injective) ⁻¹'
    ContinuousLinearMap.nonInvertibleProjSet 𝕜 (EuclideanSpace 𝕜 n)

variable {𝕜 n}

@[simp]
theorem numRadiusOrthograph_adj_mk {A B : Matrix n n 𝕜} (hA : A ≠ 0) (hB : B ≠ 0) :
    (numRadiusOrthograph 𝕜 n).Adj
        (Projectivization.mk 𝕜 A hA) (Projectivization.mk 𝕜 B hB) ↔
      Projectivization.mk 𝕜 A hA ≠ Projectivization.mk 𝕜 B hB ∧
        IsNumericalRadiusOrthogonal A B ∧ IsNumericalRadiusOrthogonal B A := by
  have hinj := Projectivization.map_injective
    (toEuclideanCLMLinearEquiv 𝕜 n).toLinearMap (toEuclideanCLMLinearEquiv 𝕜 n).injective
  have hne : Projectivization.mk 𝕜 ((toEuclideanCLMLinearEquiv 𝕜 n).toLinearMap A) _ ≠
        Projectivization.mk 𝕜 ((toEuclideanCLMLinearEquiv 𝕜 n).toLinearMap B) _ ↔
      Projectivization.mk 𝕜 A hA ≠ Projectivization.mk 𝕜 B hB :=
    hinj.ne_iff (x := Projectivization.mk 𝕜 A hA) (y := Projectivization.mk 𝕜 B hB)
  rw [numRadiusOrthograph, SimpleGraph.comap_adj, Projectivization.map_mk,
    Projectivization.map_mk, ContinuousLinearMap.numRadiusOrthograph_adj_mk, hne]
  simp

@[simp]
theorem strongNumRadiusOrthograph_adj_mk {A B : Matrix n n 𝕜} (hA : A ≠ 0) (hB : B ≠ 0) :
    (strongNumRadiusOrthograph 𝕜 n).Adj
        (Projectivization.mk 𝕜 A hA) (Projectivization.mk 𝕜 B hB) ↔
      Projectivization.mk 𝕜 A hA ≠ Projectivization.mk 𝕜 B hB ∧
        IsStrongNumericalRadiusOrthogonal A B ∧ IsStrongNumericalRadiusOrthogonal B A := by
  have hinj := Projectivization.map_injective
    (toEuclideanCLMLinearEquiv 𝕜 n).toLinearMap (toEuclideanCLMLinearEquiv 𝕜 n).injective
  have hne : Projectivization.mk 𝕜 ((toEuclideanCLMLinearEquiv 𝕜 n).toLinearMap A) _ ≠
        Projectivization.mk 𝕜 ((toEuclideanCLMLinearEquiv 𝕜 n).toLinearMap B) _ ↔
      Projectivization.mk 𝕜 A hA ≠ Projectivization.mk 𝕜 B hB :=
    hinj.ne_iff (x := Projectivization.mk 𝕜 A hA) (y := Projectivization.mk 𝕜 B hB)
  rw [strongNumRadiusOrthograph, SimpleGraph.comap_adj, Projectivization.map_mk,
    Projectivization.map_mk, ContinuousLinearMap.strongNumRadiusOrthograph_adj_mk, hne]
  simp

@[simp]
theorem mem_nonInvertibleProjSet_mk {A : Matrix n n 𝕜} (hA : A ≠ 0) :
    Projectivization.mk 𝕜 A hA ∈ nonInvertibleProjSet 𝕜 n ↔ ¬ IsUnit A := by
  rw [nonInvertibleProjSet, Set.mem_preimage, Projectivization.map_mk,
    ContinuousLinearMap.mem_nonInvertibleProjSet_mk, LinearEquiv.coe_toLinearMap,
    toEuclideanCLMLinearEquiv_apply]
  exact not_congr (proj_mulEquiv_isUnit_iff (toEuclideanCLM (n := n) (𝕜 := 𝕜)).toMulEquiv)

/-- Membership in `Matrix.nonInvertibleProjSet` via canonical representatives. -/
theorem mem_nonInvertibleProjSet_iff_rep {p : ℙ 𝕜 (Matrix n n 𝕜)} :
    p ∈ nonInvertibleProjSet 𝕜 n ↔ ¬ IsUnit p.rep := by
  conv_lhs => rw [← p.mk_rep]
  exact mem_nonInvertibleProjSet_mk _

variable (𝕜 n) in
/-- Isometric `*`-algebraic graph isomorphism between `Matrix.numRadiusOrthograph` and
`ContinuousLinearMap.numRadiusOrthograph` on `EuclideanSpace 𝕜 n`. -/
noncomputable def numRadiusOrthographIso :
    numRadiusOrthograph 𝕜 n ≃g
      ContinuousLinearMap.numRadiusOrthograph 𝕜 (EuclideanSpace 𝕜 n) where
  toFun := Projectivization.map (toEuclideanCLMLinearEquiv 𝕜 n).toLinearMap
    (toEuclideanCLMLinearEquiv 𝕜 n).injective
  invFun := Projectivization.map (toEuclideanCLMLinearEquiv 𝕜 n).symm.toLinearMap
    (toEuclideanCLMLinearEquiv 𝕜 n).symm.injective
  left_inv p := by
    induction p using Projectivization.ind with | h A hA =>
    rw [Projectivization.map_mk, Projectivization.map_mk]
    have hinv : (toEuclideanCLMLinearEquiv 𝕜 n).symm.toLinearMap
        ((toEuclideanCLMLinearEquiv 𝕜 n).toLinearMap A) = A :=
      (toEuclideanCLMLinearEquiv 𝕜 n).symm_apply_apply A
    simp_rw [hinv]
  right_inv q := by
    induction q using Projectivization.ind with | h B hB =>
    rw [Projectivization.map_mk, Projectivization.map_mk]
    have hinv : (toEuclideanCLMLinearEquiv 𝕜 n).toLinearMap
        ((toEuclideanCLMLinearEquiv 𝕜 n).symm.toLinearMap B) = B :=
      (toEuclideanCLMLinearEquiv 𝕜 n).apply_symm_apply B
    simp_rw [hinv]
  map_rel_iff' := by rfl

variable (𝕜 n) in
/-- Isometric `*`-algebraic graph isomorphism between `Matrix.strongNumRadiusOrthograph` and
`ContinuousLinearMap.strongNumRadiusOrthograph` on `EuclideanSpace 𝕜 n`. -/
noncomputable def strongNumRadiusOrthographIso :
    strongNumRadiusOrthograph 𝕜 n ≃g
      ContinuousLinearMap.strongNumRadiusOrthograph 𝕜 (EuclideanSpace 𝕜 n) where
  toFun := Projectivization.map (toEuclideanCLMLinearEquiv 𝕜 n).toLinearMap
    (toEuclideanCLMLinearEquiv 𝕜 n).injective
  invFun := Projectivization.map (toEuclideanCLMLinearEquiv 𝕜 n).symm.toLinearMap
    (toEuclideanCLMLinearEquiv 𝕜 n).symm.injective
  left_inv p := by
    induction p using Projectivization.ind with | h A hA =>
    rw [Projectivization.map_mk, Projectivization.map_mk]
    have hinv : (toEuclideanCLMLinearEquiv 𝕜 n).symm.toLinearMap
        ((toEuclideanCLMLinearEquiv 𝕜 n).toLinearMap A) = A :=
      (toEuclideanCLMLinearEquiv 𝕜 n).symm_apply_apply A
    simp_rw [hinv]
  right_inv q := by
    induction q using Projectivization.ind with | h B hB =>
    rw [Projectivization.map_mk, Projectivization.map_mk]
    have hinv : (toEuclideanCLMLinearEquiv 𝕜 n).toLinearMap
        ((toEuclideanCLMLinearEquiv 𝕜 n).symm.toLinearMap B) = B :=
      (toEuclideanCLMLinearEquiv 𝕜 n).apply_symm_apply B
    simp_rw [hinv]
  map_rel_iff' := by rfl

/-- `Matrix.strongNumRadiusOrthographIso` maps `Matrix.nonInvertibleProjSet` bijectively onto
`ContinuousLinearMap.nonInvertibleProjSet`. -/
theorem bijOn_nonInvertibleProjSet :
    Set.BijOn (strongNumRadiusOrthographIso 𝕜 n)
      (nonInvertibleProjSet 𝕜 n)
      (ContinuousLinearMap.nonInvertibleProjSet 𝕜 (EuclideanSpace 𝕜 n)) := by
  refine ⟨fun p hp ↦ hp, (strongNumRadiusOrthographIso 𝕜 n).injective.injOn, fun q hq ↦ ?_⟩
  refine ⟨(strongNumRadiusOrthographIso 𝕜 n).symm q, ?_,
    (strongNumRadiusOrthographIso 𝕜 n).apply_symm_apply q⟩
  change strongNumRadiusOrthographIso 𝕜 n ((strongNumRadiusOrthographIso 𝕜 n).symm q) ∈
    ContinuousLinearMap.nonInvertibleProjSet 𝕜 (EuclideanSpace 𝕜 n)
  rwa [(strongNumRadiusOrthographIso 𝕜 n).apply_symm_apply q]

end MatrixGraphs

section HermitianGraphs

variable {n : Type*} [Fintype n] [DecidableEq n]

variable (n) in
/-- Real-linear equivalence between Hermitian `n × n` matrices and self-adjoint operators on
`EuclideanSpace ℂ n`. -/
noncomputable def toEuclideanCLMSelfAdjointEquiv :
    selfAdjoint (Matrix n n ℂ) ≃ₗ[ℝ] selfAdjoint (EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n) where
  toFun A := ⟨toEuclideanCLM (𝕜 := ℂ) A.val, by
    rw [selfAdjoint.mem_iff, ← map_star, A.property.star_eq]⟩
  invFun B := ⟨(toEuclideanCLM (𝕜 := ℂ)).symm B.val, by
    rw [selfAdjoint.mem_iff, ← map_star, B.property.star_eq]⟩
  left_inv A := by ext i j; simp
  right_inv B := by ext x; simp
  map_add' A B := by ext i j; simp
  map_smul' r A := by
    ext x i
    dsimp
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ)]
    simp [toEuclideanCLM_apply, Matrix.smul_mulVec, Complex.real_smul]

@[simp]
theorem toEuclideanCLMSelfAdjointEquiv_val (A : selfAdjoint (Matrix n n ℂ)) :
    (toEuclideanCLMSelfAdjointEquiv n A : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n) =
      toEuclideanCLM (𝕜 := ℂ) A.val := by
  rfl

variable (n)

/-- Projective numerical radius orthograph `Γ(ℍ_n, ⊥⊥_w)` on `ℙ ℝ (selfAdjoint (Matrix n n ℂ))`. -/
noncomputable def numRadiusOrthographHermitian :
    SimpleGraph (ℙ ℝ (selfAdjoint (Matrix n n ℂ))) :=
  (ContinuousLinearMap.numRadiusOrthographSelfAdjoint (EuclideanSpace ℂ n)).comap
    (Projectivization.map (toEuclideanCLMSelfAdjointEquiv n).toLinearMap
      (toEuclideanCLMSelfAdjointEquiv n).injective)

/-- Projective strong numerical radius orthograph `Γ(ℍ_n, ⊥⊥_w^s)` on
`ℙ ℝ (selfAdjoint (Matrix n n ℂ))`. -/
noncomputable def strongNumRadiusOrthographHermitian :
    SimpleGraph (ℙ ℝ (selfAdjoint (Matrix n n ℂ))) :=
  (ContinuousLinearMap.strongNumRadiusOrthographSelfAdjoint (EuclideanSpace ℂ n)).comap
    (Projectivization.map (toEuclideanCLMSelfAdjointEquiv n).toLinearMap
      (toEuclideanCLMSelfAdjointEquiv n).injective)

/-- The set of projective rays of singular Hermitian matrices in
`ℙ ℝ (selfAdjoint (Matrix n n ℂ))`. -/
noncomputable def nonInvertibleHermitianProjSet : Set (ℙ ℝ (selfAdjoint (Matrix n n ℂ))) :=
  (Projectivization.map (toEuclideanCLMSelfAdjointEquiv n).toLinearMap
      (toEuclideanCLMSelfAdjointEquiv n).injective) ⁻¹'
    ContinuousLinearMap.nonInvertibleSelfAdjointProjSet (EuclideanSpace ℂ n)

variable {n}

@[simp]
theorem numRadiusOrthographHermitian_adj_mk {A B : selfAdjoint (Matrix n n ℂ)}
    (hA : A ≠ 0) (hB : B ≠ 0) :
    (numRadiusOrthographHermitian n).Adj
        (Projectivization.mk ℝ A hA) (Projectivization.mk ℝ B hB) ↔
      Projectivization.mk ℝ A hA ≠ Projectivization.mk ℝ B hB ∧
        IsNumericalRadiusOrthogonal A.val B.val ∧ IsNumericalRadiusOrthogonal B.val A.val := by
  have hinj := Projectivization.map_injective
    (toEuclideanCLMSelfAdjointEquiv n).toLinearMap (toEuclideanCLMSelfAdjointEquiv n).injective
  have hne : Projectivization.mk ℝ ((toEuclideanCLMSelfAdjointEquiv n).toLinearMap A) _ ≠
        Projectivization.mk ℝ ((toEuclideanCLMSelfAdjointEquiv n).toLinearMap B) _ ↔
      Projectivization.mk ℝ A hA ≠ Projectivization.mk ℝ B hB :=
    hinj.ne_iff (x := Projectivization.mk ℝ A hA) (y := Projectivization.mk ℝ B hB)
  rw [numRadiusOrthographHermitian, SimpleGraph.comap_adj, Projectivization.map_mk,
    Projectivization.map_mk, ContinuousLinearMap.numRadiusOrthographSelfAdjoint_adj_mk, hne]
  simp

@[simp]
theorem strongNumRadiusOrthographHermitian_adj_mk {A B : selfAdjoint (Matrix n n ℂ)}
    (hA : A ≠ 0) (hB : B ≠ 0) :
    (strongNumRadiusOrthographHermitian n).Adj
        (Projectivization.mk ℝ A hA) (Projectivization.mk ℝ B hB) ↔
      Projectivization.mk ℝ A hA ≠ Projectivization.mk ℝ B hB ∧
        IsStrongNumericalRadiusOrthogonal A.val B.val ∧
            IsStrongNumericalRadiusOrthogonal B.val A.val := by
  have hinj := Projectivization.map_injective
    (toEuclideanCLMSelfAdjointEquiv n).toLinearMap (toEuclideanCLMSelfAdjointEquiv n).injective
  have hne : Projectivization.mk ℝ ((toEuclideanCLMSelfAdjointEquiv n).toLinearMap A) _ ≠
        Projectivization.mk ℝ ((toEuclideanCLMSelfAdjointEquiv n).toLinearMap B) _ ↔
      Projectivization.mk ℝ A hA ≠ Projectivization.mk ℝ B hB :=
    hinj.ne_iff (x := Projectivization.mk ℝ A hA) (y := Projectivization.mk ℝ B hB)
  rw [strongNumRadiusOrthographHermitian, SimpleGraph.comap_adj, Projectivization.map_mk,
    Projectivization.map_mk, ContinuousLinearMap.strongNumRadiusOrthographSelfAdjoint_adj_mk, hne]
  simp

@[simp]
theorem mem_nonInvertibleHermitianProjSet_mk {A : selfAdjoint (Matrix n n ℂ)} (hA : A ≠ 0) :
    Projectivization.mk ℝ A hA ∈ nonInvertibleHermitianProjSet n ↔ ¬ IsUnit A.val := by
  rw [nonInvertibleHermitianProjSet, Set.mem_preimage, Projectivization.map_mk,
    ContinuousLinearMap.mem_nonInvertibleSelfAdjointProjSet_mk, LinearEquiv.coe_toLinearMap,
    toEuclideanCLMSelfAdjointEquiv_val]
  exact not_congr (proj_mulEquiv_isUnit_iff (toEuclideanCLM (n := n) (𝕜 := ℂ)).toMulEquiv)

variable (n) in
/-- Graph isomorphism between `Matrix.numRadiusOrthographHermitian n` and
`ContinuousLinearMap.numRadiusOrthographSelfAdjoint (EuclideanSpace ℂ n)`. -/
noncomputable def numRadiusOrthographHermitianIso :
    numRadiusOrthographHermitian n ≃g
      ContinuousLinearMap.numRadiusOrthographSelfAdjoint (EuclideanSpace ℂ n) where
  toFun := Projectivization.map (toEuclideanCLMSelfAdjointEquiv n).toLinearMap
    (toEuclideanCLMSelfAdjointEquiv n).injective
  invFun := Projectivization.map (toEuclideanCLMSelfAdjointEquiv n).symm.toLinearMap
    (toEuclideanCLMSelfAdjointEquiv n).symm.injective
  left_inv p := by
    induction p using Projectivization.ind with | h A hA =>
    rw [Projectivization.map_mk, Projectivization.map_mk]
    have hinv : (toEuclideanCLMSelfAdjointEquiv n).symm.toLinearMap
        ((toEuclideanCLMSelfAdjointEquiv n).toLinearMap A) = A :=
      (toEuclideanCLMSelfAdjointEquiv n).symm_apply_apply A
    simp_rw [hinv]
  right_inv q := by
    induction q using Projectivization.ind with | h B hB =>
    rw [Projectivization.map_mk, Projectivization.map_mk]
    have hinv : (toEuclideanCLMSelfAdjointEquiv n).toLinearMap
        ((toEuclideanCLMSelfAdjointEquiv n).symm.toLinearMap B) = B :=
      (toEuclideanCLMSelfAdjointEquiv n).apply_symm_apply B
    simp_rw [hinv]
  map_rel_iff' := by rfl

variable (n) in
/-- Graph isomorphism between `Matrix.strongNumRadiusOrthographHermitian n` and
`ContinuousLinearMap.strongNumRadiusOrthographSelfAdjoint (EuclideanSpace ℂ n)`. -/
noncomputable def strongNumRadiusOrthographHermitianIso :
    strongNumRadiusOrthographHermitian n ≃g
      ContinuousLinearMap.strongNumRadiusOrthographSelfAdjoint (EuclideanSpace ℂ n) where
  toFun := Projectivization.map (toEuclideanCLMSelfAdjointEquiv n).toLinearMap
    (toEuclideanCLMSelfAdjointEquiv n).injective
  invFun := Projectivization.map (toEuclideanCLMSelfAdjointEquiv n).symm.toLinearMap
    (toEuclideanCLMSelfAdjointEquiv n).symm.injective
  left_inv p := by
    induction p using Projectivization.ind with | h A hA =>
    rw [Projectivization.map_mk, Projectivization.map_mk]
    have hinv : (toEuclideanCLMSelfAdjointEquiv n).symm.toLinearMap
        ((toEuclideanCLMSelfAdjointEquiv n).toLinearMap A) = A :=
      (toEuclideanCLMSelfAdjointEquiv n).symm_apply_apply A
    simp_rw [hinv]
  right_inv q := by
    induction q using Projectivization.ind with | h B hB =>
    rw [Projectivization.map_mk, Projectivization.map_mk]
    have hinv : (toEuclideanCLMSelfAdjointEquiv n).toLinearMap
        ((toEuclideanCLMSelfAdjointEquiv n).symm.toLinearMap B) = B :=
      (toEuclideanCLMSelfAdjointEquiv n).apply_symm_apply B
    simp_rw [hinv]
  map_rel_iff' := by rfl

/-- `Matrix.strongNumRadiusOrthographHermitianIso` maps `Matrix.nonInvertibleHermitianProjSet`
bijectively onto `ContinuousLinearMap.nonInvertibleSelfAdjointProjSet`. -/
theorem bijOn_nonInvertibleHermitianProjSet :
    Set.BijOn (strongNumRadiusOrthographHermitianIso n)
      (nonInvertibleHermitianProjSet n)
      (ContinuousLinearMap.nonInvertibleSelfAdjointProjSet (EuclideanSpace ℂ n)) := by
  refine ⟨fun p hp ↦ hp, (strongNumRadiusOrthographHermitianIso n).injective.injOn,
    fun q hq ↦ ?_⟩
  refine ⟨(strongNumRadiusOrthographHermitianIso n).symm q, ?_,
    (strongNumRadiusOrthographHermitianIso n).apply_symm_apply q⟩
  change strongNumRadiusOrthographHermitianIso n
      ((strongNumRadiusOrthographHermitianIso n).symm q) ∈
    ContinuousLinearMap.nonInvertibleSelfAdjointProjSet (EuclideanSpace ℂ n)
  rwa [(strongNumRadiusOrthographHermitianIso n).apply_symm_apply q]

end HermitianGraphs

end Matrix
