/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Manifold.CourantAlgebroid.Basic

/-!
# Higher Courant Brackets on `TM ⊕ Λ^p T*M` and Exact Jacobiator Defect

On a `C^∞` real manifold `M` modeled on a finite-dimensional real normed space `E`, smooth global
sections `HigherCourant.Section I M p` (`𝔛(M) × Ω^p(M)`) of the higher generalized tangent bundle
`TM ⊕ Λ^p T*M` carry the higher Dorfman bracket (generalized Lie derivative) and its
antisymmetrization, the higher Courant bracket, established under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Higher Dorfman bracket**: `HigherCourant.dorfmanBracket` defined by
   `⟦(X, α), (Y, β)⟧_D = ([X, Y], L_X β - ι_Y dα)`, together with its anchor homomorphism
   `HigherCourant.anchor_dorfmanBracket`, right Leibniz rule
   `HigherCourant.dorfmanBracket_smul_right`, symmetric part
   `HigherCourant.dorfmanBracket_add_swap`, and left Loday–Jacobi identity
   `HigherCourant.dorfmanBracket_leibniz`.
2. **Higher Courant bracket and exact Jacobiator**: `HigherCourant.courantBracket` defined as the
   skew-symmetrization of `HigherCourant.dorfmanBracket`, its Cartan expansion
   `HigherCourant.courantBracket_eq`, and the exact Jacobiator formula
   `HigherCourant.jacobiator_eq` showing that `J(X, Y, Z)` lies in the image of the exterior
   differential lift `HigherCourant.diffLift` and is therefore closed
   (`HigherCourant.jacobiator_isClosed`).

## Main definitions

- `HigherCourant.Section`: smooth global sections `𝔛(M) × Ω^p(M)` of `TM ⊕ Λ^p T*M`.
- `HigherCourant.anchor`: generalized anchor projecting onto the vector-field component.
- `HigherCourant.toGeneralizedTangentSection`: canonical `C^∞(M, ℝ)`-linear equivalence between
  `Section I M 1` and `TauCeti.GeneralizedTangentSection I M`.
- `HigherCourant.diffLift`: exterior differential lift `α ↦ (0, dα)` into degree `p + 1`.
- `HigherCourant.dorfmanBracket`: higher Dorfman bracket on `Section I M p`.
- `HigherCourant.courantBracket`: antisymmetrized higher Courant bracket on `Section I M (p + 1)`.
- `HigherCourant.jacobiator`: Jacobiator of `HigherCourant.courantBracket`.

## Main results

- `HigherCourant.dorfmanBracket_one_eq`, `HigherCourant.anchor_dorfmanBracket`,
  `HigherCourant.dorfmanBracket_smul_right`, `HigherCourant.dorfmanBracket_add_swap`,
  `HigherCourant.dorfmanBracket_leibniz`.
- `HigherCourant.courantBracket_eq`, `HigherCourant.courantBracket_symm`,
  `HigherCourant.courantBracket_self`, `HigherCourant.anchor_courantBracket`.
- `HigherCourant.jacobiator_eq`, `HigherCourant.jacobiator_isClosed`.

## References

- T. J. Courant, *Dirac manifolds*, Trans. Amer. Math. Soc. **319** (1990), no. 2, 631–661,
  `doi:10.1090/s0002-9947-1990-0998124-1`.
- M. Gualtieri, *Generalized complex geometry*, Ann. of Math. (2) **174** (2011), no. 1, 75–123,
  `doi:10.4007/annals.2011.174.1.3`.
- M. Zambon, *$L_\infty$-algebras and higher analogues of Dirac structures and Courant algebroids*,
  J. Symplectic Geom. **10** (2012), no. 4, 563–599, `doi:10.4310/jsg.2012.v10.n4.a4`.
- I. Vaisman, *Lectures on the Geometry of Poisson Manifolds*, Birkhäuser, 1994,
  `doi:10.1007/978-3-0348-8495-2`.
- R. Bott and L. W. Tu, *Differential Forms in Algebraic Topology*, Springer, 1982,
  `doi:10.1007/978-1-4757-3951-0`.
* Rui Sun, *U-duality and Courant Algebroid in Exceptional Field Theory*, arXiv:2211.08286
  (2022) (source licensed under CC BY 4.0).

## Tags

higher Courant algebroid, higher Dorfman bracket, higher Courant bracket, Jacobiator,
generalized geometry, Cartan calculus
-/

public section

noncomputable section

open Manifold TauCeti
open scoped ContDiff Manifold Topology

namespace HigherCourant

section Carrier

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]

/-- Smooth global sections `𝔛(M) × Ω^p(M)` of the higher generalized tangent bundle
`TM ⊕ Λ^p T*M`. -/
abbrev Section (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I 1 M] (p : ℕ) : Type _ :=
  Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ × SmoothForm I M ℝ p

end Carrier

section CarrierAndLift

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

section SmoothOne

variable [IsManifold I 1 M]

/-- Generalized anchor `pr₁ : Γ(TM ⊕ Λ^p T*M) →ₗ[C^∞(M, ℝ)] 𝔛(M)` projecting onto the
vector-field component. -/
def anchor {p : ℕ} :
    Section I M p →ₗ[C^∞⟮I, M; ℝ⟯] Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
  LinearMap.fst C^∞⟮I, M; ℝ⟯ _ _

/-- Applying `HigherCourant.anchor` to `(X, α)` returns `X`. -/
@[simp, grind =] theorem anchor_apply {p : ℕ} (e : Section I M p) : anchor e = e.1 := by rfl

/-- Canonical `C^∞(M, ℝ)`-linear equivalence between degree-`1` higher sections `Section I M 1`
and `TauCeti.GeneralizedTangentSection I M`. -/
def toGeneralizedTangentSection :
    Section I M 1 ≃ₗ[C^∞⟮I, M; ℝ⟯] GeneralizedTangentSection I M :=
  LinearEquiv.refl C^∞⟮I, M; ℝ⟯ _

/-- `toGeneralizedTangentSection` acts as the identity on underlying pairs. -/
@[simp, grind =] theorem toGeneralizedTangentSection_apply (e : Section I M 1) :
    toGeneralizedTangentSection e = e := by rfl

end SmoothOne

section SmoothInfty

variable [IsManifold I ∞ M]

/-- Exterior differential lift `𝓓_p : Ω^p(M) →ₗ[ℝ] Γ(TM ⊕ Λ^{p+1} T*M)` sending `α` to
`(0, dα)`. -/
def diffLift {p : ℕ} : SmoothForm I M ℝ p →ₗ[ℝ] Section I M (p + 1) :=
  (LinearMap.inr ℝ _ _).comp (mextDerivₗ I p)

/-- Definitional formula `diffLift α = (0, dα)`. -/
theorem diffLift_def {p : ℕ} (α : SmoothForm I M ℝ p) :
    diffLift (I := I) α = (0, mextDerivₗ I p α) := by rfl

/-- Vector-field component of `diffLift α` vanishes. -/
@[simp, grind =] theorem diffLift_fst {p : ℕ} (α : SmoothForm I M ℝ p) :
    (diffLift (I := I) α).1 = 0 := by rfl

/-- Form component of `diffLift α` is `dα`. -/
@[simp, grind =] theorem diffLift_snd {p : ℕ} (α : SmoothForm I M ℝ p) :
    (diffLift (I := I) α).2 = mextDerivₗ I p α := by rfl

/-- The anchor of `diffLift α` vanishes. -/
@[grind =] theorem anchor_diffLift {p : ℕ} (α : SmoothForm I M ℝ p) :
    anchor (diffLift (I := I) α) = 0 := by rfl

private lemma lieDeriv_interior_exact_term {p : ℕ}
    (Z : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (η : SmoothForm I M ℝ p) :
    (2⁻¹ : ℝ) • mextDerivₗ I p (((2⁻¹ : ℝ) • mextDerivₗ I p η).interior Z) -
        SmoothForm.lieDeriv Z ((2⁻¹ : ℝ) • mextDerivₗ I p η) =
      -((4⁻¹ : ℝ) • mextDerivₗ I p (SmoothForm.lieDeriv Z η)) := by
  have hL : SmoothForm.lieDeriv Z (mextDerivₗ I p η) = mextDerivₗ I p (SmoothForm.lieDeriv Z η) :=
    (SmoothForm.mextDerivₗ_lieDeriv Z η).symm
  have hdi : mextDerivₗ I p ((mextDerivₗ I p η).interior Z) =
      mextDerivₗ I p (SmoothForm.lieDeriv Z η) := by
    cases p with
    | zero =>
      rw [← SmoothForm.lieDeriv_zero_eq_interior_mextDeriv]
    | succ q =>
      have hcart := SmoothForm.lieDeriv_eq_interior_mextDeriv_add Z η
      have hi : (mextDerivₗ I (q + 1) η).interior Z =
          SmoothForm.lieDeriv Z η - mextDerivₗ I q (η.interior Z) :=
        eq_sub_of_add_eq hcart.symm
      have hd2 : mextDerivₗ I (q + 1) (mextDerivₗ I q (η.interior Z)) = 0 :=
        LinearMap.congr_fun (mextDerivₗ_comp_mextDerivₗ I q) (η.interior Z)
      rw [hi, map_sub, hd2, sub_zero]
  simp only [map_smul, SmoothForm.interior_smul, hL, hdi, smul_smul]
  rw [← sub_smul, eq_neg_iff_add_eq_zero, ← add_smul]
  norm_num

end SmoothInfty

end CarrierAndLift

section BracketsAndJacobiator

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- Higher Dorfman bracket (generalized Lie derivative) on `Section I M p`:
`⟦(X, α), (Y, β)⟧_D = ([X, Y], L_X β - ι_Y dα)`. -/
def dorfmanBracket {p : ℕ} :
    Section I M p →ₗ[ℝ] Section I M p →ₗ[ℝ] Section I M p :=
  LinearMap.mk₂ ℝ
    (fun e₁ e₂ ↦ ((LieAlgebroid.tangent I M).bracket e₁.1 e₂.1,
      SmoothForm.lieDeriv e₁.1 e₂.2 - (mextDerivₗ I p e₁.2).interior e₂.1))
    (fun _ _ _ ↦ Prod.ext
      (by simp only [Prod.fst_add, map_add, LinearMap.add_apply])
      (by simp [SmoothForm.interior_add]; abel))
    (fun _ _ _ ↦ Prod.ext
      (by simp only [Prod.smul_fst, map_smul, LinearMap.smul_apply])
      (by simp [smul_sub]))
    (fun _ _ _ ↦ Prod.ext
      (by simp only [Prod.fst_add, map_add])
      (by simp only [Prod.fst_add, Prod.snd_add, map_add, SmoothForm.interior_add_field]; abel))
    (fun _ _ _ ↦ Prod.ext
      (by simp only [Prod.smul_fst, map_smul])
      (by simp only [Prod.smul_fst, Prod.smul_snd, map_smul,
        SmoothForm.interior_smul_field, smul_sub]))

private lemma tangent_bracket_skew
    (X Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    (LieAlgebroid.tangent I M).bracket X Y = -(LieAlgebroid.tangent I M).bracket Y X := by
  have hs := (congrArg (LieAlgebroid.tangent I M).sectionsEquiv <|
    lie_skew ((LieAlgebroid.tangent I M).sectionsEquiv.symm X)
      ((LieAlgebroid.tangent I M).sectionsEquiv.symm Y)).symm
  simpa only [map_neg, LieAlgebroid.sectionsEquiv_lie, LinearEquiv.apply_symm_apply] using hs

/-- Definitional expansion of `HigherCourant.dorfmanBracket`. -/
theorem dorfmanBracket_def {p : ℕ} (e₁ e₂ : Section I M p) :
    dorfmanBracket e₁ e₂ = ((LieAlgebroid.tangent I M).bracket e₁.1 e₂.1,
      SmoothForm.lieDeriv e₁.1 e₂.2 - (mextDerivₗ I p e₁.2).interior e₂.1) := by rfl

/-- Vector-field component of `HigherCourant.dorfmanBracket e₁ e₂`. -/
@[simp, grind =] theorem dorfmanBracket_fst {p : ℕ} (e₁ e₂ : Section I M p) :
    (dorfmanBracket e₁ e₂).1 = (LieAlgebroid.tangent I M).bracket e₁.1 e₂.1 := by rfl

/-- Form component of `HigherCourant.dorfmanBracket e₁ e₂`. -/
@[simp, grind =] theorem dorfmanBracket_snd {p : ℕ} (e₁ e₂ : Section I M p) :
    (dorfmanBracket e₁ e₂).2 =
      SmoothForm.lieDeriv e₁.1 e₂.2 - (mextDerivₗ I p e₁.2).interior e₂.1 := by rfl

/-- `HigherCourant.anchor` intertwines `HigherCourant.dorfmanBracket` with the Lie bracket of
vector fields. -/
@[grind =] theorem anchor_dorfmanBracket {p : ℕ} (e₁ e₂ : Section I M p) :
    anchor (dorfmanBracket e₁ e₂) =
      (LieAlgebroid.tangent I M).bracket (anchor e₁) (anchor e₂) := by rfl

/-- Degree-`1` `HigherCourant.dorfmanBracket` agrees with `TauCeti.dorfmanBracket`. -/
theorem dorfmanBracket_one_eq (e₁ e₂ : Section I M 1) :
    dorfmanBracket e₁ e₂ = TauCeti.dorfmanBracket e₁ e₂ := by
  refine Prod.ext ?_ ?_
  · rw [dorfmanBracket_fst, TauCeti.dorfmanBracket_fst]
  · rw [dorfmanBracket_snd, TauCeti.dorfmanBracket_snd]

/-- Right Leibniz rule for `HigherCourant.dorfmanBracket`:
`⟦e₁, f • e₂⟧_D = f • ⟦e₁, e₂⟧_D + (pr₁(e₁) f) • e₂`. -/
theorem dorfmanBracket_smul_right {p : ℕ} (e₁ e₂ : Section I M p) (f : C^∞⟮I, M; ℝ⟯) :
    dorfmanBracket e₁ (f • e₂) =
      f • dorfmanBracket e₁ e₂ + (vectorFieldDerivation (anchor e₁) f) • e₂ := by
  refine Prod.ext ?_ ?_
  · have htan : (LieAlgebroid.tangent I M).anchorDeriv e₁.1 f = vectorFieldDerivation e₁.1 f := by
      ext x
      rw [LieAlgebroid.anchorDeriv_apply, LieAlgebroid.tangent_anchor_apply,
        ContMDiffSection.vectorFieldDerivation_apply_apply]
    simp only [dorfmanBracket_fst, Prod.smul_fst, Prod.fst_add, anchor_apply,
      LieAlgebroid.bracket_smul_right, htan]
  · simp only [dorfmanBracket_snd, Prod.smul_fst, Prod.smul_snd, Prod.snd_add, anchor_apply,
      SmoothForm.lieDeriv_smul_contMDiffMap, SmoothForm.interior_smul_contMDiffMap_field, smul_sub]
    abel

/-- Symmetric part of `HigherCourant.dorfmanBracket` in positive form degree `p + 1`:
`⟦(X, α), (Y, β)⟧_D + ⟦(Y, β), (X, α)⟧_D = (0, d(ι_Y α + ι_X β))`. -/
theorem dorfmanBracket_add_swap {p : ℕ} (e₁ e₂ : Section I M (p + 1)) :
    dorfmanBracket e₁ e₂ + dorfmanBracket e₂ e₁ =
      diffLift (e₁.2.interior e₂.1 + e₂.2.interior e₁.1) := by
  refine Prod.ext ?_ ?_
  · rw [Prod.fst_add, dorfmanBracket_fst, dorfmanBracket_fst, diffLift_fst,
      tangent_bracket_skew e₂.1 e₁.1, add_neg_cancel]
  · rw [Prod.snd_add, dorfmanBracket_snd, dorfmanBracket_snd, diffLift_snd,
      SmoothForm.lieDeriv_eq_interior_mextDeriv_add e₁.1 e₂.2,
      SmoothForm.lieDeriv_eq_interior_mextDeriv_add e₂.1 e₁.2, map_add]
    abel

/-- Left Loday–Jacobi identity for `HigherCourant.dorfmanBracket` in all form degrees `p`:
`⟦e₁, ⟦e₂, e₃⟧_D⟧_D = ⟦⟦e₁, e₂⟧_D, e₃⟧_D + ⟦e₂, ⟦e₁, e₃⟧_D⟧_D`. -/
theorem dorfmanBracket_leibniz {p : ℕ} (e₁ e₂ e₃ : Section I M p) :
    dorfmanBracket e₁ (dorfmanBracket e₂ e₃) =
      dorfmanBracket (dorfmanBracket e₁ e₂) e₃ + dorfmanBracket e₂ (dorfmanBracket e₁ e₃) := by
  refine Prod.ext ?_ ?_
  · simp only [Prod.fst_add, dorfmanBracket_fst]
    exact (LieAlgebroid.tangent I M).bracket_bracket e₁.1 e₂.1 e₃.1
  · rcases e₁ with ⟨X, α⟩; rcases e₂ with ⟨Y, β⟩; rcases e₃ with ⟨Z, γ⟩
    have hd_iYdα : mextDerivₗ I p ((mextDerivₗ I p α).interior Y) =
        SmoothForm.lieDeriv Y (mextDerivₗ I p α) :=
      (SmoothForm.lieDeriv_eq_mextDeriv_interior_of_isClosed Y
        (SmoothForm.isClosed_mextDerivₗ α)).symm
    have hcomm_γ : SmoothForm.lieDeriv ((LieAlgebroid.tangent I M).bracket X Y) γ =
        SmoothForm.lieDeriv X (SmoothForm.lieDeriv Y γ) -
          SmoothForm.lieDeriv Y (SmoothForm.lieDeriv X γ) :=
      (SmoothForm.lieDeriv_lieDeriv_sub X Y γ).symm
    simp only [Prod.snd_add, dorfmanBracket_fst, dorfmanBracket_snd, map_sub,
      SmoothForm.interior_sub]
    rw [SmoothForm.mextDerivₗ_lieDeriv X β, hd_iYdα,
      SmoothForm.lieDeriv_interior X Z (mextDerivₗ I p β),
      SmoothForm.lieDeriv_interior Y Z (mextDerivₗ I p α), hcomm_γ]
    abel

/-- Higher Courant bracket on `Section I M (p + 1)`, defined as the antisymmetrization
`[e₁, e₂]_C = (1 / 2) • (⟦e₁, e₂⟧_D - ⟦e₂, e₁⟧_D)` of `HigherCourant.dorfmanBracket`. -/
def courantBracket {p : ℕ} :
    Section I M (p + 1) →ₗ[ℝ] Section I M (p + 1) →ₗ[ℝ] Section I M (p + 1) :=
  LinearMap.mk₂ ℝ
    (fun e₁ e₂ ↦ (2⁻¹ : ℝ) • (dorfmanBracket e₁ e₂ - dorfmanBracket e₂ e₁))
    (fun e₁ e₂ e₃ ↦ by simp only [map_add, LinearMap.add_apply, smul_sub, smul_add]; abel)
    (fun c e₁ e₂ ↦ by
      simp only [map_smul, LinearMap.smul_apply, smul_sub, smul_comm (2⁻¹ : ℝ) c])
    (fun e₁ e₂ e₃ ↦ by simp only [map_add, LinearMap.add_apply, smul_sub, smul_add]; abel)
    (fun c e₁ e₂ ↦ by
      simp only [map_smul, LinearMap.smul_apply, smul_sub, smul_comm (2⁻¹ : ℝ) c])

/-- Definitional expansion of `HigherCourant.courantBracket`. -/
theorem courantBracket_def {p : ℕ} (e₁ e₂ : Section I M (p + 1)) :
    courantBracket e₁ e₂ = (2⁻¹ : ℝ) • (dorfmanBracket e₁ e₂ - dorfmanBracket e₂ e₁) := by rfl

/-- Vector-field component of `HigherCourant.courantBracket e₁ e₂`. -/
@[simp, grind =] theorem courantBracket_fst {p : ℕ} (e₁ e₂ : Section I M (p + 1)) :
    (courantBracket e₁ e₂).1 = (LieAlgebroid.tangent I M).bracket e₁.1 e₂.1 := by
  rw [courantBracket_def, Prod.smul_fst, Prod.fst_sub, dorfmanBracket_fst, dorfmanBracket_fst,
    tangent_bracket_skew e₂.1 e₁.1, sub_neg_eq_add, ← two_smul ℝ, smul_smul,
    inv_mul_cancel₀ two_ne_zero, one_smul]

/-- Form component of `HigherCourant.courantBracket e₁ e₂`:
`pr₂([(X, α), (Y, β)]_C) = L_X β - L_Y α + (1 / 2) d(ι_Y α - ι_X β)`. -/
@[simp, grind =] theorem courantBracket_snd {p : ℕ} (e₁ e₂ : Section I M (p + 1)) :
    (courantBracket e₁ e₂).2 =
      SmoothForm.lieDeriv e₁.1 e₂.2 - SmoothForm.lieDeriv e₂.1 e₁.2 +
        (2⁻¹ : ℝ) • mextDerivₗ I p (e₁.2.interior e₂.1 - e₂.2.interior e₁.1) := by
  rw [courantBracket_def, Prod.smul_snd, Prod.snd_sub, dorfmanBracket_snd, dorfmanBracket_snd]
  have hid1 : (mextDerivₗ I (p + 1) e₂.2).interior e₁.1 =
      SmoothForm.lieDeriv e₁.1 e₂.2 - mextDerivₗ I p (e₂.2.interior e₁.1) :=
    eq_sub_of_add_eq (SmoothForm.lieDeriv_eq_interior_mextDeriv_add e₁.1 e₂.2).symm
  have hid2 : (mextDerivₗ I (p + 1) e₁.2).interior e₂.1 =
      SmoothForm.lieDeriv e₂.1 e₁.2 - mextDerivₗ I p (e₁.2.interior e₂.1) :=
    eq_sub_of_add_eq (SmoothForm.lieDeriv_eq_interior_mextDeriv_add e₂.1 e₁.2).symm
  rw [hid1, hid2, map_sub]
  have halg : (2⁻¹ : ℝ) • (SmoothForm.lieDeriv e₁.1 e₂.2 -
      (SmoothForm.lieDeriv e₂.1 e₁.2 - mextDerivₗ I p (e₁.2.interior e₂.1)) -
      (SmoothForm.lieDeriv e₂.1 e₁.2 -
        (SmoothForm.lieDeriv e₁.1 e₂.2 - mextDerivₗ I p (e₂.2.interior e₁.1)))) =
      (2⁻¹ : ℝ) • ((2 : ℝ) • (SmoothForm.lieDeriv e₁.1 e₂.2 - SmoothForm.lieDeriv e₂.1 e₁.2) +
        (mextDerivₗ I p (e₁.2.interior e₂.1) - mextDerivₗ I p (e₂.2.interior e₁.1))) := by
    congr 1; rw [two_smul]; abel
  rw [halg, smul_add, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]

/-- Explicit Cartan expansion of `HigherCourant.courantBracket`:
`[(X, α), (Y, β)]_C = ([X, Y], L_X β - L_Y α + (1 / 2) d(ι_Y α - ι_X β))`. -/
theorem courantBracket_eq {p : ℕ} (e₁ e₂ : Section I M (p + 1)) :
    courantBracket e₁ e₂ = ((LieAlgebroid.tangent I M).bracket e₁.1 e₂.1,
      SmoothForm.lieDeriv e₁.1 e₂.2 - SmoothForm.lieDeriv e₂.1 e₁.2 +
        (2⁻¹ : ℝ) • mextDerivₗ I p (e₁.2.interior e₂.1 - e₂.2.interior e₁.1)) :=
  Prod.ext (courantBracket_fst e₁ e₂) (courantBracket_snd e₁ e₂)

/-- Skew-symmetry `[e₁, e₂]_C = -[e₂, e₁]_C` of `HigherCourant.courantBracket`. -/
theorem courantBracket_symm {p : ℕ} (e₁ e₂ : Section I M (p + 1)) :
    courantBracket e₁ e₂ = -courantBracket e₂ e₁ := by
  rw [courantBracket_def, courantBracket_def, eq_neg_iff_add_eq_zero, ← smul_add,
    sub_add_sub_cancel, sub_self, smul_zero]

/-- Alternating property `[e, e]_C = 0` of `HigherCourant.courantBracket`. -/
@[simp] theorem courantBracket_self {p : ℕ} (e : Section I M (p + 1)) :
    courantBracket e e = 0 := by
  rw [courantBracket_def, sub_self, smul_zero]

/-- `HigherCourant.anchor` intertwines `HigherCourant.courantBracket` with the vector-field Lie
bracket. -/
@[grind =] theorem anchor_courantBracket {p : ℕ} (e₁ e₂ : Section I M (p + 1)) :
    anchor (courantBracket e₁ e₂) =
      (LieAlgebroid.tangent I M).bracket (anchor e₁) (anchor e₂) :=
  courantBracket_fst e₁ e₂

/-- Jacobiator `J(e₁, e₂, e₃) = [[e₁, e₂]_C, e₃]_C + [[e₂, e₃]_C, e₁]_C + [[e₃, e₁]_C, e₂]_C` of
the higher Courant bracket. -/
def jacobiator {p : ℕ} (e₁ e₂ e₃ : Section I M (p + 1)) : Section I M (p + 1) :=
  courantBracket (courantBracket e₁ e₂) e₃ +
    courantBracket (courantBracket e₂ e₃) e₁ +
    courantBracket (courantBracket e₃ e₁) e₂

/-- Definitional expansion of `HigherCourant.jacobiator`. -/
theorem jacobiator_def {p : ℕ} (e₁ e₂ e₃ : Section I M (p + 1)) :
    jacobiator e₁ e₂ e₃ =
      courantBracket (courantBracket e₁ e₂) e₃ +
        courantBracket (courantBracket e₂ e₃) e₁ +
        courantBracket (courantBracket e₃ e₁) e₂ := by rfl

private lemma interior_bracket_eq_lieDeriv_interior_sub {p : ℕ}
    (X Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (κ : SmoothForm I M ℝ (p + 1)) :
    -((2⁻¹ : ℝ) • κ.interior ((LieAlgebroid.tangent I M).bracket X Y)) +
        (2⁻¹ : ℝ) • (SmoothForm.lieDeriv Y κ).interior X -
        (2⁻¹ : ℝ) • (SmoothForm.lieDeriv X κ).interior Y +
        (4⁻¹ : ℝ) • SmoothForm.lieDeriv X (κ.interior Y) -
        (4⁻¹ : ℝ) • SmoothForm.lieDeriv Y (κ.interior X) =
      (4⁻¹ : ℝ) • ((SmoothForm.lieDeriv Y κ).interior X -
        (SmoothForm.lieDeriv X κ).interior Y) := by
  have h1 := SmoothForm.lieDeriv_interior X Y κ
  have h2 := SmoothForm.lieDeriv_interior Y X κ
  rw [h1, h2, tangent_bracket_skew Y X, SmoothForm.interior_neg_field]
  have hhalf : (2⁻¹ : ℝ) = (4⁻¹ : ℝ) + (4⁻¹ : ℝ) := by norm_num
  rw [hhalf]
  simp only [add_smul, smul_add, smul_neg, smul_sub]
  abel

private lemma courantBracket_nested_snd {p : ℕ}
    (a b c : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (α β γ : SmoothForm I M ℝ (p + 1)) :
    (courantBracket (courantBracket (a, α) (b, β)) (c, γ)).2 =
      SmoothForm.lieDeriv ((LieAlgebroid.tangent I M).bracket a b) γ -
        SmoothForm.lieDeriv c (SmoothForm.lieDeriv a β - SmoothForm.lieDeriv b α) +
        (2⁻¹ : ℝ) • mextDerivₗ I p
          ((SmoothForm.lieDeriv a β - SmoothForm.lieDeriv b α).interior c -
            γ.interior ((LieAlgebroid.tangent I M).bracket a b)) -
        (4⁻¹ : ℝ) • mextDerivₗ I p
          (SmoothForm.lieDeriv c (α.interior b - β.interior a)) := by
  rw [courantBracket_snd, courantBracket_fst, courantBracket_snd]
  dsimp only
  let om := SmoothForm.lieDeriv a β - SmoothForm.lieDeriv b α
  let η := α.interior b - β.interior a
  change SmoothForm.lieDeriv ((LieAlgebroid.tangent I M).bracket a b) γ -
      SmoothForm.lieDeriv c (om + (2⁻¹ : ℝ) • mextDerivₗ I p η) +
      (2⁻¹ : ℝ) • mextDerivₗ I p ((om + (2⁻¹ : ℝ) • mextDerivₗ I p η).interior c -
        γ.interior ((LieAlgebroid.tangent I M).bracket a b)) =
    SmoothForm.lieDeriv ((LieAlgebroid.tangent I M).bracket a b) γ -
      SmoothForm.lieDeriv c om +
      (2⁻¹ : ℝ) • mextDerivₗ I p (om.interior c -
        γ.interior ((LieAlgebroid.tangent I M).bracket a b)) -
      (4⁻¹ : ℝ) • mextDerivₗ I p (SmoothForm.lieDeriv c η)
  have hex := lieDeriv_interior_exact_term c η
  rw [(SmoothForm.lieDeriv c).map_add, SmoothForm.interior_add, add_sub_right_comm, map_add,
    smul_add, show SmoothForm.lieDeriv ((LieAlgebroid.tangent I M).bracket a b) γ -
        (SmoothForm.lieDeriv c om + SmoothForm.lieDeriv c ((2⁻¹ : ℝ) • mextDerivₗ I p η)) +
        ((2⁻¹ : ℝ) • mextDerivₗ I p (om.interior c -
          γ.interior ((LieAlgebroid.tangent I M).bracket a b)) +
          (2⁻¹ : ℝ) • mextDerivₗ I p (((2⁻¹ : ℝ) • mextDerivₗ I p η).interior c)) =
      SmoothForm.lieDeriv ((LieAlgebroid.tangent I M).bracket a b) γ -
        SmoothForm.lieDeriv c om +
        (2⁻¹ : ℝ) • mextDerivₗ I p (om.interior c -
          γ.interior ((LieAlgebroid.tangent I M).bracket a b)) +
        ((2⁻¹ : ℝ) • mextDerivₗ I p (((2⁻¹ : ℝ) • mextDerivₗ I p η).interior c) -
          SmoothForm.lieDeriv c ((2⁻¹ : ℝ) • mextDerivₗ I p η)) by abel,
    hex, ← sub_eq_add_neg]

/-- **Exact Higher Courant Jacobiator Identity**: for sections `e₁ = (x, λ)`, `e₂ = (y, μ)`, and
`e₃ = (z, κ)` of `TM ⊕ Λ^{p+1} T*M`, `J(e₁, e₂, e₃)` equals
`(0, (1 / 4) d((ι_x L_y - ι_y L_x)κ + (ι_y L_z - ι_z L_y)λ + (ι_z L_x - ι_x L_z)μ))`. -/
theorem jacobiator_eq {p : ℕ} (e₁ e₂ e₃ : Section I M (p + 1)) :
    jacobiator e₁ e₂ e₃ = diffLift ((4⁻¹ : ℝ) •
      ((SmoothForm.lieDeriv e₂.1 e₃.2).interior e₁.1 -
        (SmoothForm.lieDeriv e₁.1 e₃.2).interior e₂.1 +
      ((SmoothForm.lieDeriv e₃.1 e₁.2).interior e₂.1 -
        (SmoothForm.lieDeriv e₂.1 e₁.2).interior e₃.1) +
      ((SmoothForm.lieDeriv e₁.1 e₂.2).interior e₃.1 -
        (SmoothForm.lieDeriv e₃.1 e₂.2).interior e₁.1))) := by
  refine Prod.ext ?_ ?_
  · -- Step 1: vector-field component vanishes by skew-symmetry and the tangent Jacobi identity.
    simp only [jacobiator_def, Prod.fst_add, courantBracket_fst, diffLift_fst]
    have hj := (LieAlgebroid.tangent I M).bracket_bracket e₁.1 e₂.1 e₃.1
    rw [tangent_bracket_skew ((LieAlgebroid.tangent I M).bracket e₂.1 e₃.1) e₁.1,
      tangent_bracket_skew e₃.1 e₁.1, map_neg, LinearMap.neg_apply,
      tangent_bracket_skew ((LieAlgebroid.tangent I M).bracket e₁.1 e₃.1) e₂.1, neg_neg, hj]
    abel
  · -- Step 2: expand each nested Courant bracket and cancel non-exact Lie-derivative terms.
    rcases e₁ with ⟨x, lam⟩; rcases e₂ with ⟨y, mu⟩; rcases e₃ with ⟨z, kap⟩
    dsimp only
    rw [jacobiator_def, Prod.snd_add, Prod.snd_add, courantBracket_nested_snd x y z lam mu kap,
      courantBracket_nested_snd y z x mu kap lam, courantBracket_nested_snd z x y kap lam mu]
    have hLxy := (SmoothForm.lieDeriv_lieDeriv_sub x y kap).symm
    have hLyz := (SmoothForm.lieDeriv_lieDeriv_sub y z lam).symm
    have hLzx := (SmoothForm.lieDeriv_lieDeriv_sub z x mu).symm
    -- Step 3: group exact cyclic terms via `[L_X, ι_Y] = ι_{[X,Y]}`.
    rw [diffLift_snd, smul_add, smul_add,
      ← interior_bracket_eq_lieDeriv_interior_sub x y kap,
      ← interior_bracket_eq_lieDeriv_interior_sub y z lam,
      ← interior_bracket_eq_lieDeriv_interior_sub z x mu,
      hLxy, hLyz, hLzx]
    simp only [map_add, map_sub, map_neg, map_smul, SmoothForm.interior_sub, smul_sub]
    abel

/-- The form component of `HigherCourant.jacobiator e₁ e₂ e₃` is closed (`d(J(e₁, e₂, e₃).2) = 0`),
so `HigherCourant.jacobiator` vanishes up to an exact `(p + 1)`-form. -/
@[simp] theorem jacobiator_isClosed {p : ℕ} (e₁ e₂ e₃ : Section I M (p + 1)) :
    mextDerivₗ I (p + 1) (jacobiator e₁ e₂ e₃).2 = 0 := by
  rw [jacobiator_eq, diffLift_snd]
  exact LinearMap.congr_fun (mextDerivₗ_comp_mextDerivₗ I p) _

end BracketsAndJacobiator

end HigherCourant

end
