module

public import PaperLib.Geometry.Manifold.CourantAlgebroid.Basic

import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# Courant–Dorfman Calculus, `dH` Loday–Jacobiator Defect, and `B`-Field Covariance

Building on `PaperLib.Geometry.Manifold.CourantAlgebroid.Basic`, this module establishes the
Courant–Dorfman algebroid axioms, the exact `dH` Loday–Jacobiator defect, and `B`-field gauge
covariance:

1. **Symmetry, Leibniz rules, and metric invariance**: `TauCeti.twistedDorfmanBracket_add_swap`,
   `TauCeti.twistedDorfmanBracket_smul_right`, `TauCeti.twistedDorfmanBracket_smul_left`, and
   `TauCeti.vectorFieldDerivation_courantPairing`.
2. **Exact `dH` Loday–Jacobiator defect and sharp closedness criterion**:
   `TauCeti.twistedDorfmanBracket_jacobiator`, `TauCeti.twistedDorfmanBracket_leibniz_of_isClosed`,
   and `TauCeti.twistedDorfmanBracket_leibniz_iff_isClosed`.
3. **`B`-field flux shift and Dirac covariance**: `TauCeti.twistedDorfmanBracket_bFieldGauge`,
   `TauCeti.twistedDorfmanBracket_bFieldGauge_eq_iff`,
   `TauCeti.twistedDorfmanBracket_bFieldGauge_eq_iff_isClosed`, and
   `TauCeti.IsTwistedDiracSubalgebra.map_bFieldGauge`.

## Main declarations

- `TauCeti.twistedDorfmanBracket_add_swap`, `TauCeti.dorfmanBracket_add_swap`,
  `TauCeti.twistedDorfmanBracket_self`, `TauCeti.twistedDorfmanBracket_smul_right`,
  `TauCeti.twistedDorfmanBracket_smul_left`, `TauCeti.vectorFieldDerivation_courantPairing`.
- `TauCeti.twistedDorfmanBracket_jacobiator`, `TauCeti.twistedDorfmanBracket_leibniz_of_isClosed`,
  `TauCeti.twistedDorfmanBracket_leibniz_iff_isClosed`,
  `TauCeti.smoothForm_eq_zero_of_forall_interior_eq_zero`.
- `TauCeti.twistedDorfmanBracket_bFieldGauge`, `TauCeti.twistedDorfmanBracket_bFieldGauge_eq_iff`,
  `TauCeti.twistedDorfmanBracket_bFieldGauge_eq_iff_isClosed`,
  `TauCeti.IsTwistedDiracSubalgebra.map_bFieldGauge`.
-/

public section

noncomputable section

open Bundle Filter Manifold VectorField TauCeti
open scoped ContDiff Manifold Topology

/-! ### Courant–Dorfman axioms, `dH` Loday–Jacobiator defect, and `B`-field covariance -/

namespace TauCeti

section CourantDorfmanCalculus
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

private lemma tangent_anchorDeriv_eq_vectorFieldDerivation
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (f : C^∞⟮I, M; ℝ⟯) :
    (LieAlgebroid.tangent I M).anchorDeriv X f = vectorFieldDerivation X f := by
  ext x; rw [LieAlgebroid.anchorDeriv_apply, LieAlgebroid.tangent_anchor_apply,
    ContMDiffSection.vectorFieldDerivation_apply_apply]

/-- **Symmetric part of the `H`-twisted Dorfman bracket**: `⟦e₁, e₂⟧_H + ⟦e₂, e₁⟧_H = 𝓓⟨e₁, e₂⟩`. -/
theorem twistedDorfmanBracket_add_swap (H_flux : SmoothForm I M ℝ 3)
    (e₁ e₂ : GeneralizedTangentSection I M) :
    twistedDorfmanBracket H_flux e₁ e₂ + twistedDorfmanBracket H_flux e₂ e₁ =
      courantDiffLift (courantPairing e₁ e₂) := by
  refine Prod.ext ?_ ?_
  · have hskew := congrArg (LieAlgebroid.tangent I M).sectionsEquiv <|
      lie_skew ((LieAlgebroid.tangent I M).sectionsEquiv.symm e₁.1)
        ((LieAlgebroid.tangent I M).sectionsEquiv.symm e₂.1)
    simp only [map_neg, LieAlgebroid.sectionsEquiv_lie, LinearEquiv.apply_symm_apply] at hskew
    rw [Prod.fst_add, twistedDorfmanBracket_fst, twistedDorfmanBracket_fst, courantDiffLift_fst,
      ← hskew, neg_add_cancel]
  · have hpair : SmoothForm.ofFunction (courantPairing e₁ e₂) =
        e₁.2.interior e₂.1 + e₂.2.interior e₁.1 := by
      ext x v; rw [Subsingleton.elim v ![], SmoothForm.coe_ofFunction, RoughForm.ofFunction_apply,
        courantPairing_apply, SmoothForm.add_toRoughForm, Pi.add_apply,
        add_apply, SmoothForm.interior_apply, SmoothForm.interior_apply]
    rw [Prod.snd_add, twistedDorfmanBracket_snd, twistedDorfmanBracket_snd, courantDiffLift_snd,
      SmoothForm.lieDeriv_eq_interior_mextDeriv_add e₁.1 e₂.2,
      SmoothForm.lieDeriv_eq_interior_mextDeriv_add e₂.1 e₁.2,
      H_flux.interior_swap e₁.1 e₂.1, hpair, map_add]; abel

/-- Symmetric part of the untwisted Dorfman bracket: `⟦e₁, e₂⟧ + ⟦e₂, e₁⟧ = 𝓓⟨e₁, e₂⟩`. -/
theorem dorfmanBracket_add_swap (e₁ e₂ : GeneralizedTangentSection I M) :
    dorfmanBracket e₁ e₂ + dorfmanBracket e₂ e₁ = courantDiffLift (courantPairing e₁ e₂) := by
  rw [dorfmanBracket_def]; exact twistedDorfmanBracket_add_swap 0 e₁ e₂

/-- Self-bracket identity `⟦e, e⟧_H = (1 / 2) • 𝓓⟨e, e⟩`. -/
theorem twistedDorfmanBracket_self (H_flux : SmoothForm I M ℝ 3)
    (e : GeneralizedTangentSection I M) :
    twistedDorfmanBracket H_flux e e = (2⁻¹ : ℝ) • courantDiffLift (courantPairing e e) := by
  have h := twistedDorfmanBracket_add_swap H_flux e e
  rw [← two_smul ℝ (twistedDorfmanBracket H_flux e e)] at h
  rw [← h, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]

/-- **Right Leibniz rule** for `twistedDorfmanBracket`:
`⟦e₁, f • e₂⟧_H = f • ⟦e₁, e₂⟧_H + (pr₁(e₁) f) • e₂`. -/
theorem twistedDorfmanBracket_smul_right (H_flux : SmoothForm I M ℝ 3)
    (e₁ e₂ : GeneralizedTangentSection I M) (f : C^∞⟮I, M; ℝ⟯) :
    twistedDorfmanBracket H_flux e₁ (f • e₂) =
      f • twistedDorfmanBracket H_flux e₁ e₂ +
        (vectorFieldDerivation (courantAnchor e₁) f) • e₂ := by
  refine Prod.ext (by simp [tangent_anchorDeriv_eq_vectorFieldDerivation]) ?_
  simp only [twistedDorfmanBracket_snd, Prod.smul_fst, Prod.smul_snd, Prod.snd_add,
    courantAnchor_apply, SmoothForm.lieDeriv_smul_contMDiffMap,
    SmoothForm.interior_smul_contMDiffMap_field, smul_sub, smul_add]; abel

/-- Right Leibniz rule for `dorfmanBracket`. -/
theorem dorfmanBracket_smul_right (e₁ e₂ : GeneralizedTangentSection I M) (f : C^∞⟮I, M; ℝ⟯) :
    dorfmanBracket e₁ (f • e₂) =
      f • dorfmanBracket e₁ e₂ + (vectorFieldDerivation (courantAnchor e₁) f) • e₂ := by
  rw [dorfmanBracket_def]; exact twistedDorfmanBracket_smul_right 0 e₁ e₂ f

/-- **Left Leibniz rule** for `twistedDorfmanBracket`:
`⟦f • e₁, e₂⟧_H = f • ⟦e₁, e₂⟧_H - (pr₁(e₂) f) • e₁ + ⟨e₁, e₂⟩ • 𝓓 f`. -/
theorem twistedDorfmanBracket_smul_left (H_flux : SmoothForm I M ℝ 3) (f : C^∞⟮I, M; ℝ⟯)
    (e₁ e₂ : GeneralizedTangentSection I M) : twistedDorfmanBracket H_flux (f • e₁) e₂ =
      f • twistedDorfmanBracket H_flux e₁ e₂ -
        (vectorFieldDerivation (courantAnchor e₂) f) • e₁ +
        (courantPairing e₁ e₂) • courantDiffLift f := by
  rw [eq_sub_of_add_eq (twistedDorfmanBracket_add_swap H_flux (f • e₁) e₂),
    twistedDorfmanBracket_smul_right, LinearMap.map_smul, LinearMap.smul_apply, smul_eq_mul,
    courantDiffLift_mul, eq_sub_of_add_eq (twistedDorfmanBracket_add_swap H_flux e₁ e₂), smul_sub]
  abel

/-- Left Leibniz rule for `dorfmanBracket`. -/
theorem dorfmanBracket_smul_left (f : C^∞⟮I, M; ℝ⟯) (e₁ e₂ : GeneralizedTangentSection I M) :
    dorfmanBracket (f • e₁) e₂ =
      f • dorfmanBracket e₁ e₂ - (vectorFieldDerivation (courantAnchor e₂) f) • e₁ +
        (courantPairing e₁ e₂) • courantDiffLift f := by
  rw [dorfmanBracket_def]; exact twistedDorfmanBracket_smul_left 0 f e₁ e₂

/-- **Metric invariance** of `courantPairing` under `twistedDorfmanBracket`:
`pr₁(e₁)⟨e₂, e₃⟩ = ⟨⟦e₁, e₂⟧_H, e₃⟩ + ⟨e₂, ⟦e₁, e₃⟧_H⟩`. -/
theorem vectorFieldDerivation_courantPairing (H_flux : SmoothForm I M ℝ 3)
    (e₁ e₂ e₃ : GeneralizedTangentSection I M) :
    vectorFieldDerivation (courantAnchor e₁) (courantPairing e₂ e₃) =
      courantPairing (twistedDorfmanBracket H_flux e₁ e₂) e₃ +
        courantPairing e₂ (twistedDorfmanBracket H_flux e₁ e₃) := by
  ext x
  have heval_diff : ∀ (η : SmoothForm I M ℝ 1)
      (W : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯),
      MDifferentiableAt I 𝓘(ℝ, ℝ) (fun y ↦ η.val y ![W y]) x := fun η W ↦ by
    have ht : (fun y ↦ η.val y ![W y]) = fun y ↦ η.val y (fun _ ↦ W y) :=
      funext fun y ↦ congrArg (η.val y) (funext fun i ↦ by fin_cases i; rfl)
    rw [ht]; exact η.mdifferentiableAt_apply_vectorField
      (fun _ ↦ W.contMDiff.mdifferentiableAt (by simp))
  have hd_pair : mvfderiv I (courantPairing e₂ e₃) x (e₁.1 x) =
      mvfderiv I (fun y ↦ e₂.2.val y ![e₃.1 y]) x (e₁.1 x) +
        mvfderiv I (fun y ↦ e₃.2.val y ![e₂.1 y]) x (e₁.1 x) := by
    rw [show ⇑(courantPairing e₂ e₃) =
      (fun y ↦ e₂.2.val y ![e₃.1 y]) + (fun y ↦ e₃.2.val y ![e₂.1 y]) from
      funext (courantPairing_apply e₂ e₃)]
    exact congrArg (· (e₁.1 x)) (mvfderiv_add (heval_diff e₂.2 e₃.1) (heval_diff e₃.2 e₂.1))
  have hH_swap : H_flux.val x ![e₁.1 x, e₂.1 x, e₃.1 x] =
      -H_flux.val x ![e₁.1 x, e₃.1 x, e₂.1 x] := by
    have h := (H_flux.val x).map_swap ![e₁.1 x, e₃.1 x, e₂.1 x] (i := 1) (j := 2) (by decide)
    rwa [show ![e₁.1 x, e₃.1 x, e₂.1 x] ∘ Equiv.swap (1 : Fin 3) 2 = ![e₁.1 x, e₂.1 x, e₃.1 x] by
      ext i; fin_cases i <;> rfl] at h
  rw [ContMDiffSection.vectorFieldDerivation_apply_apply, courantAnchor_apply, hd_pair,
    ContMDiffMap.coe_add, Pi.add_apply, courantPairing_apply, courantPairing_apply,
    twistedDorfmanBracket_fst, twistedDorfmanBracket_fst, twistedDorfmanBracket_snd,
    twistedDorfmanBracket_snd, LieAlgebroid.tangent_bracket_apply,
    LieAlgebroid.tangent_bracket_apply, SmoothForm.add_toRoughForm, SmoothForm.add_toRoughForm,
    Submodule.coe_sub, Submodule.coe_sub, Pi.add_apply, Pi.add_apply, Pi.sub_apply, Pi.sub_apply,
    add_apply, add_apply, sub_apply, sub_apply,
    SmoothForm.interior_apply, SmoothForm.interior_apply, SmoothForm.interior_apply,
    SmoothForm.interior_apply, SmoothForm.interior_apply, SmoothForm.interior_apply,
    mextDerivₗ_apply, SmoothForm.lieDeriv_apply_one e₁.1 e₃.1 e₂.2 x,
    SmoothForm.lieDeriv_apply_one e₁.1 e₂.1 e₃.2 x]
  change mvfderiv I (fun y ↦ e₂.2.val y ![e₃.1 y]) x (e₁.1 x) +
      mvfderiv I (fun y ↦ e₃.2.val y ![e₂.1 y]) x (e₁.1 x) =
    (mvfderiv I (fun y ↦ e₂.2.val y ![e₃.1 y]) x (e₁.1 x) -
        e₂.2.val x ![mlieBracket I e₁.1 e₃.1 x] -
      mextDeriv e₁.2.val x ![e₂.1 x, e₃.1 x] + H_flux.val x ![e₁.1 x, e₂.1 x, e₃.1 x] +
      e₃.2.val x ![mlieBracket I e₁.1 e₂.1 x]) +
    (e₂.2.val x ![mlieBracket I e₁.1 e₃.1 x] +
      (mvfderiv I (fun y ↦ e₃.2.val y ![e₂.1 y]) x (e₁.1 x) -
        e₃.2.val x ![mlieBracket I e₁.1 e₂.1 x] -
        mextDeriv e₁.2.val x ![e₃.1 x, e₂.1 x] + H_flux.val x ![e₁.1 x, e₃.1 x, e₂.1 x]))
  rw [mextDeriv_apply_swap e₁.2.val x (e₂.1 x) (e₃.1 x), hH_swap]; ring

/-- Right bracket with a differential lift: `⟦e₁, 𝓓 f⟧_H = 𝓓(pr₁(e₁) f)`. -/
@[simp, grind =] theorem twistedDorfmanBracket_courantDiffLift_right
    (H_flux : SmoothForm I M ℝ 3) (e₁ : GeneralizedTangentSection I M) (f : C^∞⟮I, M; ℝ⟯) :
    twistedDorfmanBracket H_flux e₁ (courantDiffLift f) =
      courantDiffLift (vectorFieldDerivation (courantAnchor e₁) f) := by
  refine Prod.ext (by simp) ?_
  rw [twistedDorfmanBracket_snd, courantDiffLift_fst, courantDiffLift_snd, courantDiffLift_snd,
    SmoothForm.interior_zero_field, SmoothForm.interior_zero_field, sub_zero, add_zero,
    ← SmoothForm.mextDerivₗ_lieDeriv, SmoothForm.lieDeriv_zero_eq_interior_mextDeriv,
    courantAnchor_apply]
  congr 1; ext x v; rw [Subsingleton.elim v ![], SmoothForm.interior_apply,
    SmoothForm.coe_ofFunction, RoughForm.ofFunction_apply,
    ContMDiffSection.vectorFieldDerivation_apply_apply,
    ← SmoothForm.degreeOneEquiv_apply_apply_vec, SmoothForm.degreeOneEquiv_mextDeriv_ofFunction]

/-- Left bracket with a differential lift vanishes: `⟦𝓓 f, e₂⟧_H = 0`. -/
@[simp, grind =] theorem twistedDorfmanBracket_courantDiffLift_left
    (H_flux : SmoothForm I M ℝ 3) (f : C^∞⟮I, M; ℝ⟯) (e₂ : GeneralizedTangentSection I M) :
    twistedDorfmanBracket H_flux (courantDiffLift f) e₂ = 0 := by
  have hd2 : mextDerivₗ I 1 (mextDerivₗ I 0 (SmoothForm.ofFunction f)) = 0 :=
    LinearMap.congr_fun (mextDerivₗ_comp_mextDerivₗ I 0) (SmoothForm.ofFunction f)
  refine Prod.ext (by simp) ?_
  rw [twistedDorfmanBracket_snd, courantDiffLift_fst, courantDiffLift_snd,
    SmoothForm.lieDeriv_zero_field, hd2, SmoothForm.interior_zero, SmoothForm.interior_zero_field,
    SmoothForm.interior_zero, sub_zero, add_zero, Prod.snd_zero]

/-- Right untwisted Dorfman bracket with a differential lift: `⟦e₁, 𝓓 f⟧ = 𝓓(pr₁(e₁) f)`. -/
@[simp, grind =] theorem dorfmanBracket_courantDiffLift_right
    (e₁ : GeneralizedTangentSection I M) (f : C^∞⟮I, M; ℝ⟯) :
    dorfmanBracket e₁ (courantDiffLift f) =
      courantDiffLift (vectorFieldDerivation (courantAnchor e₁) f) := by
  rw [dorfmanBracket_def]; exact twistedDorfmanBracket_courantDiffLift_right 0 e₁ f

/-- Left untwisted Dorfman bracket with a differential lift vanishes: `⟦𝓓 f, e₂⟧ = 0`. -/
@[simp, grind =] theorem dorfmanBracket_courantDiffLift_left
    (f : C^∞⟮I, M; ℝ⟯) (e₂ : GeneralizedTangentSection I M) :
    dorfmanBracket (courantDiffLift f) e₂ = 0 := by
  rw [dorfmanBracket_def]; exact twistedDorfmanBracket_courantDiffLift_left 0 f e₂

private lemma flux_jacobiator_eq_mextDeriv_interior (H_flux : SmoothForm I M ℝ 3)
    (X Y Z : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    SmoothForm.lieDeriv X ((H_flux.interior Y).interior Z) +
      (H_flux.interior X).interior ((LieAlgebroid.tangent I M).bracket Y Z) +
      (mextDerivₗ I 1 ((H_flux.interior X).interior Y)).interior Z -
      (H_flux.interior ((LieAlgebroid.tangent I M).bracket X Y)).interior Z -
      SmoothForm.lieDeriv Y ((H_flux.interior X).interior Z) -
      (H_flux.interior Y).interior ((LieAlgebroid.tangent I M).bracket X Z) =
      (((mextDerivₗ I 3 H_flux).interior X).interior Y).interior Z := by
  have hLY : (SmoothForm.lieDeriv Y (H_flux.interior X)).interior Z =
      ((mextDerivₗ I 2 (H_flux.interior X)).interior Y).interior Z +
        (mextDerivₗ I 1 ((H_flux.interior X).interior Y)).interior Z := by
    rw [SmoothForm.lieDeriv_eq_interior_mextDeriv_add Y (H_flux.interior X),
      SmoothForm.interior_add]
  have hdHX : ((SmoothForm.lieDeriv X H_flux).interior Y).interior Z =
      (((mextDerivₗ I 3 H_flux).interior X).interior Y).interior Z +
        ((mextDerivₗ I 2 (H_flux.interior X)).interior Y).interior Z := by
    rw [SmoothForm.lieDeriv_eq_interior_mextDeriv_add X H_flux, SmoothForm.interior_add,
      SmoothForm.interior_add]
  have h2Z : (SmoothForm.lieDeriv X (H_flux.interior Y)).interior Z =
      (H_flux.interior ((LieAlgebroid.tangent I M).bracket X Y)).interior Z +
        ((SmoothForm.lieDeriv X H_flux).interior Y).interior Z := by
    rw [SmoothForm.lieDeriv_interior X Y H_flux, SmoothForm.interior_add]
  rw [SmoothForm.lieDeriv_interior X Z (H_flux.interior Y),
    SmoothForm.lieDeriv_interior Y Z (H_flux.interior X),
    eq_sub_of_add_eq' hLY.symm, eq_sub_of_add_eq' hdHX.symm, h2Z]; abel

/-- **Exact `dH` Loday–Jacobiator defect**:
`⟦e₁, ⟦e₂, e₃⟧_H⟧_H - ⟦⟦e₁, e₂⟧_H, e₃⟧_H - ⟦e₂, ⟦e₁, e₃⟧_H⟧_H = (0, ι_Z ι_Y ι_X (dH))`. -/
theorem twistedDorfmanBracket_jacobiator (H_flux : SmoothForm I M ℝ 3)
    (e₁ e₂ e₃ : GeneralizedTangentSection I M) :
    twistedDorfmanBracket H_flux e₁ (twistedDorfmanBracket H_flux e₂ e₃) -
      twistedDorfmanBracket H_flux (twistedDorfmanBracket H_flux e₁ e₂) e₃ -
      twistedDorfmanBracket H_flux e₂ (twistedDorfmanBracket H_flux e₁ e₃) =
      (0, (((mextDerivₗ I 3 H_flux).interior (courantAnchor e₁)).interior
        (courantAnchor e₂)).interior (courantAnchor e₃)) := by
  refine Prod.ext ?_ ?_
  · simp only [Prod.fst_sub, twistedDorfmanBracket_fst]
    rw [(LieAlgebroid.tangent I M).bracket_bracket]; abel
  · rcases e₁ with ⟨X, α⟩; rcases e₂ with ⟨Y, β⟩; rcases e₃ with ⟨Z, γ⟩
    have hd_iYdα : mextDerivₗ I 1 ((mextDerivₗ I 1 α).interior Y) =
        SmoothForm.lieDeriv Y (mextDerivₗ I 1 α) :=
      (SmoothForm.lieDeriv_eq_mextDeriv_interior_of_isClosed Y
        (SmoothForm.isClosed_mextDerivₗ α)).symm
    have hcomm_γ : SmoothForm.lieDeriv ((LieAlgebroid.tangent I M).bracket X Y) γ =
        SmoothForm.lieDeriv X (SmoothForm.lieDeriv Y γ) -
          SmoothForm.lieDeriv Y (SmoothForm.lieDeriv X γ) :=
      (SmoothForm.lieDeriv_lieDeriv_sub X Y γ).symm
    simp only [Prod.snd_sub, twistedDorfmanBracket_fst, twistedDorfmanBracket_snd,
      courantAnchor_apply, map_add, map_sub, SmoothForm.interior_add, SmoothForm.interior_sub]
    rw [SmoothForm.mextDerivₗ_lieDeriv X β, hd_iYdα,
      SmoothForm.lieDeriv_interior X Z (mextDerivₗ I 1 β),
      SmoothForm.lieDeriv_interior Y Z (mextDerivₗ I 1 α), hcomm_γ,
      ← flux_jacobiator_eq_mextDeriv_interior H_flux X Y Z]; abel

omit [FiniteDimensional ℝ E] in
/-- Pointwise evaluation of the `dH` Jacobiator defect 1-form on a tangent vector `v`:
`((ι_Z ι_Y ι_X dH)_x)(v) = (dH)_x(X(x), Y(x), Z(x), v)`. -/
@[grind =] theorem interior_three_mextDerivₗ_apply (H_flux : SmoothForm I M ℝ 3)
    (X Y Z : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) (v : TangentSpace I x) :
    ((((mextDerivₗ I 3 H_flux).interior X).interior Y).interior Z).val x ![v] =
      mextDeriv H_flux.val x ![X x, Y x, Z x, v] := by
  rw [SmoothForm.interior_apply, SmoothForm.interior_apply, SmoothForm.interior_apply,
    mextDerivₗ_apply]

/-- **Exact left Loday–Jacobi identity** for `twistedDorfmanBracket H_flux` whenever `H_flux` is
closed (`dH = 0`). -/
theorem twistedDorfmanBracket_leibniz_of_isClosed {H_flux : SmoothForm I M ℝ 3}
    (hH : H_flux.IsClosed) (e₁ e₂ e₃ : GeneralizedTangentSection I M) :
    twistedDorfmanBracket H_flux e₁ (twistedDorfmanBracket H_flux e₂ e₃) =
      twistedDorfmanBracket H_flux (twistedDorfmanBracket H_flux e₁ e₂) e₃ +
        twistedDorfmanBracket H_flux e₂ (twistedDorfmanBracket H_flux e₁ e₃) := by
  have hj := twistedDorfmanBracket_jacobiator H_flux e₁ e₂ e₃
  rw [(SmoothForm.isClosed_iff_mextDerivₗ_eq_zero H_flux).mp hH, SmoothForm.interior_zero,
    SmoothForm.interior_zero, SmoothForm.interior_zero,
    show ((0 : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯), (0 : SmoothForm I M ℝ 1)) = 0 from rfl,
    sub_sub, sub_eq_zero] at hj
  exact hj

/-- **Left Loday–Jacobi identity** for the untwisted Dorfman bracket `dorfmanBracket`. -/
theorem dorfmanBracket_leibniz (e₁ e₂ e₃ : GeneralizedTangentSection I M) :
    dorfmanBracket e₁ (dorfmanBracket e₂ e₃) =
      dorfmanBracket (dorfmanBracket e₁ e₂) e₃ + dorfmanBracket e₂ (dorfmanBracket e₁ e₃) := by
  rw [dorfmanBracket_def]
  exact twistedDorfmanBracket_leibniz_of_isClosed SmoothForm.isClosed_zero e₁ e₂ e₃

/-- On a Hausdorff finite-dimensional smooth manifold, a smooth `(k + 1)`-form whose interior
product with every smooth vector field vanishes is identically zero. -/
theorem smoothForm_eq_zero_of_forall_interior_eq_zero [T2Space M] {k : ℕ}
    {φ : SmoothForm I M ℝ (k + 1)}
    (h : ∀ X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯, φ.interior X = 0) : φ = 0 := by
  ext x v
  obtain ⟨X, hX, hXx⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ (v 0)
  let Xs : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ := ⟨X, hX⟩
  have hv : v = Matrix.vecCons (Xs x) (Fin.tail v) := by
    ext i; cases i using Fin.cases with
    | zero => exact hXx.symm
    | succ _ => rfl
  simpa only [SmoothForm.interior_apply, Submodule.coe_zero, Pi.zero_apply,
    FunLike.coe_zero, ← hv] using
    congrArg (fun (η : SmoothForm I M ℝ k) ↦ η.val x (Fin.tail v)) (h Xs)

/-- **Sharp Loday–Jacobiator `iff` on Hausdorff manifolds**: `twistedDorfmanBracket H_flux`
satisfies the left Loday–Jacobi identity if and only if `H_flux` is closed (`dH = 0`). -/
theorem twistedDorfmanBracket_leibniz_iff_isClosed [T2Space M] (H_flux : SmoothForm I M ℝ 3) :
    (∀ e₁ e₂ e₃ : GeneralizedTangentSection I M,
      twistedDorfmanBracket H_flux e₁ (twistedDorfmanBracket H_flux e₂ e₃) =
        twistedDorfmanBracket H_flux (twistedDorfmanBracket H_flux e₁ e₂) e₃ +
          twistedDorfmanBracket H_flux e₂ (twistedDorfmanBracket H_flux e₁ e₃)) ↔
      H_flux.IsClosed := by
  refine ⟨fun h ↦ ?_, fun hH e₁ e₂ e₃ ↦ twistedDorfmanBracket_leibniz_of_isClosed hH e₁ e₂ e₃⟩
  rw [SmoothForm.isClosed_iff_mextDerivₗ_eq_zero]
  apply smoothForm_eq_zero_of_forall_interior_eq_zero; intro X
  apply smoothForm_eq_zero_of_forall_interior_eq_zero; intro Y
  apply smoothForm_eq_zero_of_forall_interior_eq_zero; intro Z
  have hj := twistedDorfmanBracket_jacobiator H_flux (X, 0) (Y, 0) (Z, 0)
  rw [h (X, 0) (Y, 0) (Z, 0), sub_sub, sub_self] at hj
  simpa using (congrArg Prod.snd hj).symm

/-- **`B`-field flux shift formula**: `⟦e^B e₁, e^B e₂⟧_H = e^B ⟦e₁, e₂⟧_{H + dB}`. -/
theorem twistedDorfmanBracket_bFieldGauge (H_flux : SmoothForm I M ℝ 3)
    (B : SmoothForm I M ℝ 2) (e₁ e₂ : GeneralizedTangentSection I M) :
    twistedDorfmanBracket H_flux (bFieldGauge B e₁) (bFieldGauge B e₂) =
      bFieldGauge B (twistedDorfmanBracket (H_flux + mextDerivₗ I 2 B) e₁ e₂) := by
  refine Prod.ext (by simp) ?_
  have hd_iXB : mextDerivₗ I 1 (B.interior e₁.1) =
      SmoothForm.lieDeriv e₁.1 B - (mextDerivₗ I 2 B).interior e₁.1 :=
    eq_sub_of_add_eq' (SmoothForm.lieDeriv_eq_interior_mextDeriv_add e₁.1 B).symm
  simp only [twistedDorfmanBracket_fst, twistedDorfmanBracket_snd, bFieldGauge_fst,
    bFieldGauge_snd, map_add, SmoothForm.interior_add, SmoothForm.interior_sub, hd_iXB,
    SmoothForm.lieDeriv_interior e₁.1 e₂.1 B]; abel

/-- Untwisted `B`-field covariance: `⟦e^B e₁, e^B e₂⟧ = e^B ⟦e₁, e₂⟧_{dB}`. -/
theorem dorfmanBracket_bFieldGauge (B : SmoothForm I M ℝ 2)
    (e₁ e₂ : GeneralizedTangentSection I M) : dorfmanBracket (bFieldGauge B e₁) (bFieldGauge B e₂) =
      bFieldGauge B (twistedDorfmanBracket (mextDerivₗ I 2 B) e₁ e₂) := by
  simpa [dorfmanBracket_def] using twistedDorfmanBracket_bFieldGauge 0 B e₁ e₂

/-- `bFieldGauge B` is an automorphism of `twistedDorfmanBracket H_flux` if and only if
`ι_Y ι_X(dB) = 0` for all smooth vector fields `X, Y`. -/
theorem twistedDorfmanBracket_bFieldGauge_eq_iff (H_flux : SmoothForm I M ℝ 3)
    (B : SmoothForm I M ℝ 2) :
    (∀ e₁ e₂ : GeneralizedTangentSection I M,
      twistedDorfmanBracket H_flux (bFieldGauge B e₁) (bFieldGauge B e₂) =
        bFieldGauge B (twistedDorfmanBracket H_flux e₁ e₂)) ↔
      ∀ X Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯,
        ((mextDerivₗ I 2 B).interior X).interior Y = 0 := by
  refine ⟨fun h X Y ↦ ?_, fun h e₁ e₂ ↦ ?_⟩
  · have hXY := h (X, 0) (Y, 0)
    rw [twistedDorfmanBracket_bFieldGauge, ← bFieldGaugeEquiv_apply,
      ← bFieldGaugeEquiv_apply] at hXY
    have hsnd := congrArg Prod.snd ((bFieldGaugeEquiv B).injective hXY)
    simp only [twistedDorfmanBracket_snd, map_zero, SmoothForm.interior_zero, sub_zero, zero_add,
      SmoothForm.interior_add] at hsnd
    exact add_left_cancel (hsnd.trans (add_zero ((H_flux.interior X).interior Y)).symm)
  · rw [twistedDorfmanBracket_bFieldGauge]; congr 1
    exact Prod.ext (by simp) (by simp [SmoothForm.interior_add, h e₁.1 e₂.1])

/-- On a Hausdorff smooth manifold, `bFieldGauge B` is an automorphism of
`twistedDorfmanBracket H_flux` if and only if `B` is closed (`dB = 0`). -/
theorem twistedDorfmanBracket_bFieldGauge_eq_iff_isClosed [T2Space M]
    (H_flux : SmoothForm I M ℝ 3) (B : SmoothForm I M ℝ 2) :
    (∀ e₁ e₂ : GeneralizedTangentSection I M,
      twistedDorfmanBracket H_flux (bFieldGauge B e₁) (bFieldGauge B e₂) =
        bFieldGauge B (twistedDorfmanBracket H_flux e₁ e₂)) ↔ B.IsClosed := by
  rw [twistedDorfmanBracket_bFieldGauge_eq_iff, SmoothForm.isClosed_iff_mextDerivₗ_eq_zero]
  refine ⟨fun h ↦ ?_, fun h X Y ↦ by rw [h, SmoothForm.interior_zero, SmoothForm.interior_zero]⟩
  apply smoothForm_eq_zero_of_forall_interior_eq_zero; intro X
  apply smoothForm_eq_zero_of_forall_interior_eq_zero; intro Y
  exact h X Y

/-- `bFieldGauge B` maps `(H + dB)`-twisted Dirac subalgebras to `H`-twisted Dirac subalgebras. -/
theorem IsTwistedDiracSubalgebra.map_bFieldGauge {H_flux : SmoothForm I M ℝ 3}
    (B : SmoothForm I M ℝ 2) {L : Submodule C^∞⟮I, M; ℝ⟯ (GeneralizedTangentSection I M)}
    (hL : IsTwistedDiracSubalgebra (H_flux + mextDerivₗ I 2 B) L) :
    IsTwistedDiracSubalgebra H_flux (Submodule.map (bFieldGauge B) L) := by
  rw [isTwistedDiracSubalgebra_iff]
  refine ⟨?_, ?_⟩
  · rintro _ ⟨e₁, he₁, rfl⟩ _ ⟨e₂, he₂, rfl⟩
    rw [courantPairing_bFieldGauge]
    exact (isCourantIsotropic_iff L).mp hL.isCourantIsotropic e₁ he₁ e₂ he₂
  · rintro _ ⟨e₁, he₁, rfl⟩ _ ⟨e₂, he₂, rfl⟩
    rw [twistedDorfmanBracket_bFieldGauge]
    exact ⟨_, hL.mem_twistedDorfmanBracket he₁ he₂, rfl⟩

end CourantDorfmanCalculus

end TauCeti
