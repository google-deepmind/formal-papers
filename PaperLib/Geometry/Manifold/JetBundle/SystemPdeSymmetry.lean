module

public import PaperLib.Geometry.Manifold.JetBundle.SystemVectorField

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic.Ring

/-!
# Multi-Component PDE Prolongations, Characteristics, and Second-Order System Symmetries

Total derivative operators, first- and second-order Olver prolongations, evolutionary
characteristics, on-shell Lie point symmetry criteria, linear submodule structure, and coupled
parabolic benchmark witnesses for second-order systems of partial differential equations in `p`
independent variables and `q` dependent variables, following Olver (*Applications of Lie Groups to
Differential Equations*, 2nd ed., Springer, 1993, Chapter 2) under standard Lean axioms:

- Total derivative operators `sysTotalDeriv1` and `sysTotalDeriv2` on multi-component base and
  1-jet spaces, coordinate expansions, chain rules along multi-component fields (`sysJet1Ext`),
  and smoothness;
- First and second Olver prolongation coefficients `SystemPdeVectorField.prolong1` and `prolong2`,
  the prolonged second-jet action `prolong2Action`, evolutionary characteristics `characteristic`,
  invariant-surface condition `IsInvariantSurface`, closed-form generator values, and projectable
  simplifications (`prolong1_of_projectable`, `prolong2_of_projectable`);
- On-shell Lie point symmetry predicate `IsSystemPde2SymmetryOn`, algebraic equivalence with
  symmetric 2-jets `isSystemPde2SymmetryOn_iff_symmSysJet2`, linear closure, the bundled symmetry
  submodule `smoothSystemSymmetrySubmodule`, and positive/negative witnesses on the coupled
  linear heat-source system `coupledHeatSourcePde`.

## Main declarations

- `sysTotalDeriv1`, `sysTotalDeriv2`, `sysTotalDeriv1_eq_coord`, `sysTotalDeriv2_eq_coord`,
  `spatialPartial_comp_sysBase`, `spatialPartial_comp_sysJet1Ext`, `contDiff_sysTotalDeriv1`,
  `contDiff_sysTotalDeriv2`.
- `SystemPdeVectorField.prolong1`, `SystemPdeVectorField.prolong2`,
  `SystemPdeVectorField.prolong2Action`, `SystemPdeVectorField.characteristic`,
  `SystemPdeVectorField.IsInvariantSurface`, `SystemPdeVectorField.prolong1_eq_coord`,
  `SystemPdeVectorField.IsSmooth.prolong2_eq_totalDeriv`,
  `SystemPdeVectorField.prolong1_of_projectable`, `SystemPdeVectorField.prolong2_of_projectable`.
- `IsSystemPde2SymmetryOn`, `isSystemPde2SymmetryOn_iff_symmSysJet2`,
  `smoothSystemSymmetrySubmodule`.
- `coupledHeatSourcePde`, `isSystemPde2SymmetryOn_indepTrans_coupledHeatSource`,
  `isSystemPde2SymmetryOn_diagScale_coupledHeatSource`,
  `not_isSystemPde2SymmetryOn_depScale_zero_coupledHeatSource`.

## References

* Ahmed Abbas Jaber Al Furaiji, Ghorbanali Haghighatdoost, Mustafa Bazghandi, *Similarity
  Solutions for the Flux limited Keller Segel System with Time Varying Chemical Decay Rate*,
  arXiv:2605.21394 (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter Topology
open ContinuousLinearMap (comp_apply proj_apply coe_fst' coe_snd')
open scoped ContDiff

namespace Manifold

section SystemJetProjMaps
open ContinuousLinearMap (fst snd proj)

private abbrev sj1Base (p q : ℕ) : SystemJet1 p q →L[ℝ] ((Fin p → ℝ) × (Fin q → ℝ)) :=
  (fst ℝ (Fin p → ℝ) _).prod ((fst ℝ (Fin q → ℝ) _).comp (snd ℝ (Fin p → ℝ) _))

private abbrev sj1W1 (p q : ℕ) : SystemJet1 p q →L[ℝ] (Fin q → Fin p → ℝ) :=
  (snd ℝ (Fin q → ℝ) _).comp (snd ℝ (Fin p → ℝ) _)

private abbrev sj1W1Entry {p q : ℕ} (α : Fin q) (i : Fin p) : SystemJet1 p q →L[ℝ] ℝ :=
  (proj (R := ℝ) (φ := fun _ : Fin p ↦ ℝ) i).comp
    ((proj (R := ℝ) (φ := fun _ : Fin q ↦ Fin p → ℝ) α).comp (sj1W1 p q))

private abbrev sj1W1Col {p q : ℕ} (i : Fin p) : SystemJet1 p q →L[ℝ] (Fin q → ℝ) :=
  ContinuousLinearMap.pi fun α ↦ sj1W1Entry α i

private abbrev sj2ToSj1 (p q : ℕ) : SystemJet2 p q →L[ℝ] SystemJet1 p q :=
  (fst ℝ (Fin p → ℝ) _).prod (((fst ℝ (Fin q → ℝ) _).comp (snd ℝ (Fin p → ℝ) _)).prod
    (((fst ℝ (Fin q → Fin p → ℝ) _).comp (snd ℝ (Fin q → ℝ) _)).comp (snd ℝ (Fin p → ℝ) _)))

private abbrev sj2W0Coord {p q : ℕ} (α : Fin q) : SystemJet2 p q →L[ℝ] ℝ :=
  (proj (R := ℝ) (φ := fun _ : Fin q ↦ ℝ) α).comp
    ((snd ℝ (Fin p → ℝ) (Fin q → ℝ)).comp ((sj1Base p q).comp (sj2ToSj1 p q)))

private abbrev sj2W2 (p q : ℕ) : SystemJet2 p q →L[ℝ] (Fin q → Fin p → Fin p → ℝ) :=
  ((snd ℝ (Fin q → Fin p → ℝ) _).comp (snd ℝ (Fin q → ℝ) _)).comp (snd ℝ (Fin p → ℝ) _)

private abbrev sj2W2Entry {p q : ℕ} (α : Fin q) (i j : Fin p) : SystemJet2 p q →L[ℝ] ℝ :=
  (proj (R := ℝ) (φ := fun _ : Fin p ↦ ℝ) j).comp
    ((proj (R := ℝ) (φ := fun _ : Fin p ↦ Fin p → ℝ) i).comp
      ((proj (R := ℝ) (φ := fun _ : Fin q ↦ Fin p → Fin p → ℝ) α).comp (sj2W2 p q)))

private abbrev sj2W2Slice {p q : ℕ} (i : Fin p) : SystemJet2 p q →L[ℝ] (Fin q → Fin p → ℝ) :=
  ContinuousLinearMap.pi fun α ↦ ContinuousLinearMap.pi fun m ↦ sj2W2Entry α i m

private lemma decomp_fin_pi_rect {q p : ℕ} (M : Fin q → Fin p → ℝ) :
    M = ∑ α : Fin q, ∑ m : Fin p,
      M α m • (Pi.single α (Pi.single m (1 : ℝ) : Fin p → ℝ) : Fin q → Fin p → ℝ) := by
  ext β n
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
  rw [Finset.sum_eq_single β]
  · simp [Pi.single_apply]
  · intro α _ hα; simp [hα.symm]
  · intro hβ; exact (hβ (Finset.mem_univ β)).elim

end SystemJetProjMaps

/-! ### 1. Total derivative operators on multi-component jets -/
section SystemTotalDerivs
variable {p q : ℕ}

/-- First-order system total derivative
`D_i^{(1)} A(z, w, w₁) = dA_{(z, w)}(e_i, α ↦ w₁(α, i))`. -/
noncomputable def sysTotalDeriv1 (i : Fin p) (A : (Fin p → ℝ) × (Fin q → ℝ) → ℝ)
    (z : Fin p → ℝ) (w : Fin q → ℝ) (w₁ : Fin q → Fin p → ℝ) : ℝ :=
  fderiv ℝ A (z, w) (Pi.single i 1, fun α ↦ w₁ α i)

/-- Second-order system total derivative
`D_i^{(2)} B(z, w, w₁, w₂) = dB_{(z, w, w₁)}(e_i, (α ↦ w₁(α, i)), (α, m) ↦ w₂(α, i, m))`. -/
noncomputable def sysTotalDeriv2 (i : Fin p) (B : SystemJet1 p q → ℝ)
    (z : Fin p → ℝ) (w : Fin q → ℝ) (w₁ : Fin q → Fin p → ℝ)
    (w₂ : Fin q → Fin p → Fin p → ℝ) : ℝ :=
  fderiv ℝ B (z, w, w₁) (Pi.single i 1, (fun α ↦ w₁ α i), fun α m ↦ w₂ α i m)

section TotalBasicSimp
variable (i : Fin p) (c : ℝ) (A : (Fin p → ℝ) × (Fin q → ℝ) → ℝ) (B : SystemJet1 p q → ℝ)
  (z : Fin p → ℝ) (w : Fin q → ℝ) (w₁ : Fin q → Fin p → ℝ) (w₂ : Fin q → Fin p → Fin p → ℝ)

/-- Definitional unfolding of `sysTotalDeriv1`. -/
lemma sysTotalDeriv1_def :
    sysTotalDeriv1 i A z w w₁ = fderiv ℝ A (z, w) (Pi.single i 1, fun α ↦ w₁ α i) := by rfl

/-- Definitional unfolding of `sysTotalDeriv2`. -/
lemma sysTotalDeriv2_def :
    sysTotalDeriv2 i B z w w₁ w₂ =
      fderiv ℝ B (z, w, w₁) (Pi.single i 1, (fun α ↦ w₁ α i), fun α m ↦ w₂ α i m) := by rfl

/-- `sysTotalDeriv1` of `0` vanishes. -/
@[simp] lemma sysTotalDeriv1_zero :
    sysTotalDeriv1 i (0 : (Fin p → ℝ) × (Fin q → ℝ) → ℝ) z w w₁ = 0 := by
  simp [sysTotalDeriv1_def]

/-- `sysTotalDeriv1` of a constant function vanishes. -/
@[simp] lemma sysTotalDeriv1_const :
    sysTotalDeriv1 i (fun _ : (Fin p → ℝ) × (Fin q → ℝ) ↦ c) z w w₁ = 0 := by
  simp [sysTotalDeriv1_def]

/-- `sysTotalDeriv1` commutes with negation. -/
@[simp] lemma sysTotalDeriv1_neg :
    sysTotalDeriv1 i (fun r ↦ -A r) z w w₁ = -sysTotalDeriv1 i A z w w₁ := by
  simp [sysTotalDeriv1_def]

/-- `sysTotalDeriv1` commutes with scalar multiplication. -/
@[simp] lemma sysTotalDeriv1_smul :
    sysTotalDeriv1 i (fun r ↦ c * A r) z w w₁ = c * sysTotalDeriv1 i A z w w₁ := by
  simp only [sysTotalDeriv1_def, fderiv_const_mul_uncond, smul_apply, smul_eq_mul]

/-- `sysTotalDeriv2` of `0` vanishes. -/
@[simp] lemma sysTotalDeriv2_zero :
    sysTotalDeriv2 i (0 : SystemJet1 p q → ℝ) z w w₁ w₂ = 0 := by
  simp [sysTotalDeriv2_def]

/-- `sysTotalDeriv2` of a constant function vanishes. -/
@[simp] lemma sysTotalDeriv2_const :
    sysTotalDeriv2 i (fun _ : SystemJet1 p q ↦ c) z w w₁ w₂ = 0 := by
  simp [sysTotalDeriv2_def]

/-- `sysTotalDeriv2` commutes with negation. -/
@[simp] lemma sysTotalDeriv2_neg :
    sysTotalDeriv2 i (fun r ↦ -B r) z w w₁ w₂ = -sysTotalDeriv2 i B z w w₁ w₂ := by
  simp [sysTotalDeriv2_def]

/-- `sysTotalDeriv2` commutes with scalar multiplication. -/
@[simp] lemma sysTotalDeriv2_smul :
    sysTotalDeriv2 i (fun r ↦ c * B r) z w w₁ w₂ = c * sysTotalDeriv2 i B z w w₁ w₂ := by
  simp only [sysTotalDeriv2_def, fderiv_const_mul_uncond, smul_apply, smul_eq_mul]

end TotalBasicSimp

variable {A A₁ A₂ : (Fin p → ℝ) × (Fin q → ℝ) → ℝ} {B B₁ B₂ : SystemJet1 p q → ℝ}
  {z : Fin p → ℝ} {w : Fin q → ℝ} {w₁ : Fin q → Fin p → ℝ} {w₂ : Fin q → Fin p → Fin p → ℝ}

/-- Additivity of `sysTotalDeriv1` at a differentiable point. -/
lemma sysTotalDeriv1_add (i : Fin p) (h₁ : DifferentiableAt ℝ A₁ (z, w))
    (h₂ : DifferentiableAt ℝ A₂ (z, w)) :
    sysTotalDeriv1 i (fun r ↦ A₁ r + A₂ r) z w w₁ =
      sysTotalDeriv1 i A₁ z w w₁ + sysTotalDeriv1 i A₂ z w w₁ := by
  rw [sysTotalDeriv1_def, fderiv_fun_add h₁ h₂, add_apply]; rfl

/-- Subtraction rule for `sysTotalDeriv1` at a differentiable point. -/
lemma sysTotalDeriv1_sub (i : Fin p) (h₁ : DifferentiableAt ℝ A₁ (z, w))
    (h₂ : DifferentiableAt ℝ A₂ (z, w)) :
    sysTotalDeriv1 i (fun r ↦ A₁ r - A₂ r) z w w₁ =
      sysTotalDeriv1 i A₁ z w w₁ - sysTotalDeriv1 i A₂ z w w₁ := by
  rw [sysTotalDeriv1_def, fderiv_fun_sub h₁ h₂, sub_apply]; rfl

/-- Finite-sum linearity of `sysTotalDeriv1`. -/
lemma sysTotalDeriv1_sum {ι : Type*} (i : Fin p) (t : Finset ι)
    (F : ι → (Fin p → ℝ) × (Fin q → ℝ) → ℝ)
    (hF : ∀ a ∈ t, DifferentiableAt ℝ (F a) (z, w)) :
    sysTotalDeriv1 i (fun r ↦ ∑ a ∈ t, F a r) z w w₁ =
      ∑ a ∈ t, sysTotalDeriv1 i (F a) z w w₁ := by
  rw [sysTotalDeriv1_def, fderiv_fun_sum hF, sum_apply]; rfl

/-- Additivity of `sysTotalDeriv2` at a differentiable 1-jet. -/
lemma sysTotalDeriv2_add (i : Fin p) (h₁ : DifferentiableAt ℝ B₁ (z, w, w₁))
    (h₂ : DifferentiableAt ℝ B₂ (z, w, w₁)) :
    sysTotalDeriv2 i (fun r ↦ B₁ r + B₂ r) z w w₁ w₂ =
      sysTotalDeriv2 i B₁ z w w₁ w₂ + sysTotalDeriv2 i B₂ z w w₁ w₂ := by
  rw [sysTotalDeriv2_def, fderiv_fun_add h₁ h₂, add_apply]; rfl

/-- Subtraction rule for `sysTotalDeriv2` at a differentiable 1-jet. -/
lemma sysTotalDeriv2_sub (i : Fin p) (h₁ : DifferentiableAt ℝ B₁ (z, w, w₁))
    (h₂ : DifferentiableAt ℝ B₂ (z, w, w₁)) :
    sysTotalDeriv2 i (fun r ↦ B₁ r - B₂ r) z w w₁ w₂ =
      sysTotalDeriv2 i B₁ z w w₁ w₂ - sysTotalDeriv2 i B₂ z w w₁ w₂ := by
  rw [sysTotalDeriv2_def, fderiv_fun_sub h₁ h₂, sub_apply]; rfl

/-- Finite-sum linearity of `sysTotalDeriv2`. -/
lemma sysTotalDeriv2_sum {ι : Type*} (i : Fin p) (t : Finset ι)
    (F : ι → SystemJet1 p q → ℝ) (hF : ∀ a ∈ t, DifferentiableAt ℝ (F a) (z, w, w₁)) :
    sysTotalDeriv2 i (fun r ↦ ∑ a ∈ t, F a r) z w w₁ w₂ =
      ∑ a ∈ t, sysTotalDeriv2 i (F a) z w w₁ w₂ := by
  rw [sysTotalDeriv2_def, fderiv_fun_sum hF, sum_apply]; rfl

/-- Coordinate expansion `D_i^{(1)} A = ∂_{z^i} A + ∑ α, w₁(α, i) ∂_{w^α} A`. -/
theorem sysTotalDeriv1_eq_coord (i : Fin p) (hA : DifferentiableAt ℝ A (z, w)) :
    sysTotalDeriv1 i A z w w₁ =
      sysIndepPartial i A z w + ∑ α : Fin q, w₁ α i * sysDepPartial α A z w := by
  rw [sysTotalDeriv1_def, fderiv_eq_sysIndep_sysDep_sum hA]
  simp [Pi.single_apply, mul_comm]

/-- Coordinate expansion of `sysTotalDeriv2` along `(z, w, w₁)` axes. -/
theorem sysTotalDeriv2_eq_coord (i : Fin p) :
    sysTotalDeriv2 i B z w w₁ w₂ =
      fderiv ℝ B (z, w, w₁) (Pi.single i 1, 0, 0) +
        (∑ α : Fin q, w₁ α i * fderiv ℝ B (z, w, w₁) (0, Pi.single α 1, 0)) +
        ∑ α : Fin q, ∑ m : Fin p,
          w₂ α i m * fderiv ℝ B (z, w, w₁) (0, 0, Pi.single α (Pi.single m 1)) := by
  have hdec : (Pi.single i (1 : ℝ), (fun α ↦ w₁ α i), fun α m ↦ w₂ α i m) =
      ((Pi.single i (1 : ℝ), (0 : Fin q → ℝ), (0 : Fin q → Fin p → ℝ)) +
        ∑ α : Fin q, w₁ α i •
          ((0 : Fin p → ℝ), Pi.single α (1 : ℝ), (0 : Fin q → Fin p → ℝ))) +
        ∑ α : Fin q, ∑ m : Fin p, w₂ α i m •
          ((0 : Fin p → ℝ), (0 : Fin q → ℝ),
            (Pi.single α (Pi.single m (1 : ℝ) : Fin p → ℝ) : Fin q → Fin p → ℝ)) := by
    conv_lhs =>
      rw [decomp_fin_pi (fun α ↦ w₁ α i), decomp_fin_pi_rect (fun α m ↦ w₂ α i m)]
    ext a b <;> simp [Prod.fst_sum, Prod.snd_sum]
  rw [sysTotalDeriv2_def, hdec, map_add, map_add, map_sum, map_sum]
  simp only [map_sum, map_smul, smul_eq_mul]

/-- `sysTotalDeriv1` of a function depending only on `z` reduces to `spatialPartial`. -/
@[simp] lemma sysTotalDeriv1_fst_only (i : Fin p) {f : (Fin p → ℝ) → ℝ}
    (hf : DifferentiableAt ℝ f z) :
    sysTotalDeriv1 i (fun r : (Fin p → ℝ) × (Fin q → ℝ) ↦ f r.1) z w w₁ =
      spatialPartial i f z := by
  have hc : HasFDerivAt (fun r : (Fin p → ℝ) × (Fin q → ℝ) ↦ f r.1)
      ((fderiv ℝ f z).comp (ContinuousLinearMap.fst ℝ (Fin p → ℝ) (Fin q → ℝ))) (z, w) :=
    hf.hasFDerivAt.comp (z, w) (ContinuousLinearMap.fst ℝ (Fin p → ℝ) (Fin q → ℝ)).hasFDerivAt
  rw [sysTotalDeriv1_def, hc.fderiv, comp_apply, coe_fst', spatialPartial_eq_fderiv i hf]

/-- `sysTotalDeriv2` of a function depending only on `z` reduces to `spatialPartial`. -/
@[simp] lemma sysTotalDeriv2_fst_only (i : Fin p) {f : (Fin p → ℝ) → ℝ}
    (hf : DifferentiableAt ℝ f z) :
    sysTotalDeriv2 i (fun r : SystemJet1 p q ↦ f r.1) z w w₁ w₂ = spatialPartial i f z := by
  have hc : HasFDerivAt (fun r : SystemJet1 p q ↦ f r.1)
      ((fderiv ℝ f z).comp
        (ContinuousLinearMap.fst ℝ (Fin p → ℝ) ((Fin q → ℝ) × (Fin q → Fin p → ℝ))))
      (z, w, w₁) :=
    hf.hasFDerivAt.comp (z, w, w₁)
      (ContinuousLinearMap.fst ℝ (Fin p → ℝ) ((Fin q → ℝ) × (Fin q → Fin p → ℝ))).hasFDerivAt
  rw [sysTotalDeriv2_def, hc.fderiv, comp_apply, coe_fst', spatialPartial_eq_fderiv i hf]

private lemma hasDerivAt_spatialEval_scalar {u : (Fin p → ℝ) → ℝ} (hu : DifferentiableAt ℝ u z)
    (i : Fin p) :
    HasDerivAt (fun τ : ℝ ↦ u (z + τ • Pi.single i (1 : ℝ))) (spatialPartial i u z) 0 := by
  rw [spatialPartial_eq_fderiv i hu]
  exact hu.hasFDerivAt.comp_hasDerivAt_of_eq 0 (hasDerivAt_spatialLine i z) (by simp)

/-- Chain rule along a multi-component field `w`:
`∂_{z^i} A(z, w(z)) = D_i^{(1)} A(z, w(z), ∂w(z))`. -/
theorem spatialPartial_comp_sysBase (i : Fin p) {w : (Fin p → ℝ) → (Fin q → ℝ)}
    (hA : DifferentiableAt ℝ A (z, w z)) (hw : DifferentiableAt ℝ w z) :
    spatialPartial i (fun y ↦ A (y, w y)) z =
      sysTotalDeriv1 i A z (w z) (fun α m ↦ spatialPartial m (fun y ↦ w y α) z) := by
  have hdw : HasDerivAt (fun τ : ℝ ↦ w (z + τ • Pi.single i (1 : ℝ)))
      (fun α ↦ spatialPartial i (fun y ↦ w y α) z) 0 := by
    rw [hasDerivAt_pi]; intro α
    exact hasDerivAt_spatialEval_scalar
      (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin q ↦ ℝ) α).differentiableAt).comp
        z hw) i
  rw [spatialPartial_def, sysTotalDeriv1_def]
  exact (hA.hasFDerivAt.comp_hasDerivAt_of_eq 0
    ((hasDerivAt_spatialLine i z).prodMk hdw) (by simp)).deriv

/-- Chain rule along `sysJet1Ext w`:
`∂_{z^i} B(j¹w(z)) = D_i^{(2)} B(j²w(z))`. -/
theorem spatialPartial_comp_sysJet1Ext (i : Fin p) {w : (Fin p → ℝ) → (Fin q → ℝ)}
    (hB : DifferentiableAt ℝ B (sysJet1Ext w z)) (hw : ContDiffAt ℝ 2 w z) :
    spatialPartial i (fun y ↦ B (sysJet1Ext w y)) z =
      sysTotalDeriv2 i B z (w z) (fun α m ↦ spatialPartial m (fun y ↦ w y α) z)
        (fun α a b ↦ spatialPartial a (spatialPartial b (fun y ↦ w y α)) z) := by
  have hwα : ∀ α : Fin q, ContDiffAt ℝ 2 (fun y : Fin p → ℝ ↦ w y α) z := fun α ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin q ↦ ℝ) α).contDiff.contDiffAt.comp z hw
  have hdw0 : HasDerivAt (fun τ : ℝ ↦ w (z + τ • Pi.single i (1 : ℝ)))
      (fun α ↦ spatialPartial i (fun y ↦ w y α) z) 0 := by
    rw [hasDerivAt_pi]; intro α
    exact hasDerivAt_spatialEval_scalar ((hwα α).differentiableAt (by norm_num)) i
  have hdw1 : HasDerivAt
      (fun τ : ℝ ↦ fun α m ↦ spatialPartial m (fun y ↦ w y α) (z + τ • Pi.single i (1 : ℝ)))
      (fun α m ↦ spatialPartial i (spatialPartial m (fun y ↦ w y α)) z) 0 := by
    rw [hasDerivAt_pi]; intro α; rw [hasDerivAt_pi]; intro m
    exact hasDerivAt_spatialEval_scalar
      ((contDiffAt_spatialPartial (n := 1) m (hwα α)).differentiableAt (by norm_num)) i
  have hl : HasDerivAt (fun τ : ℝ ↦ sysJet1Ext w (z + τ • Pi.single i (1 : ℝ)))
      (Pi.single i 1, (fun α ↦ spatialPartial i (fun y ↦ w y α) z),
        fun α m ↦ spatialPartial i (spatialPartial m (fun y ↦ w y α)) z) 0 := by
    simpa only [sysJet1Ext_def] using
      (hasDerivAt_spatialLine i z).prodMk (hdw0.prodMk hdw1)
  rw [spatialPartial_def, sysTotalDeriv2_def, ← sysJet1Ext_def w z]
  exact (hB.hasFDerivAt.comp_hasDerivAt_of_eq 0 hl (by simp [sysJet1Ext_def])).deriv

/-- Smoothness (`C^∞`) of `sysTotalDeriv1 i A` on `SystemJet1 p q` when `A` is smooth. -/
theorem contDiff_sysTotalDeriv1 (i : Fin p) (hA : ContDiff ℝ ∞ A) :
    ContDiff ℝ ∞ (fun J : SystemJet1 p q ↦ sysTotalDeriv1 i A J.1 J.2.1 J.2.2) :=
  ((hA.fderiv_right (by simp)).comp (sj1Base p q).contDiff).clm_apply
    ((contDiff_const (c := (Pi.single i (1 : ℝ) : Fin p → ℝ))).prodMk (sj1W1Col i).contDiff)

/-- Smoothness (`C^∞`) of `sysTotalDeriv2 i B` on `SystemJet2 p q` when `B` is smooth. -/
theorem contDiff_sysTotalDeriv2 (i : Fin p) (hB : ContDiff ℝ ∞ B) :
    ContDiff ℝ ∞ (fun J : SystemJet2 p q ↦ sysTotalDeriv2 i B J.1 J.2.1 J.2.2.1 J.2.2.2) :=
  ((hB.fderiv_right (by simp)).comp (sj2ToSj1 p q).contDiff).clm_apply
    ((contDiff_const (c := (Pi.single i (1 : ℝ) : Fin p → ℝ))).prodMk
      (((sj1W1Col i).comp (sj2ToSj1 p q)).contDiff.prodMk (sj2W2Slice i).contDiff))

end SystemTotalDerivs

/-! ### 2. First and second Olver prolongations and characteristics -/
namespace SystemPdeVectorField
variable {p q : ℕ}

/-- First-order Olver prolongation coefficient
`η^{(1)}_{α, i}(z, w, w₁) = D_i^{(1)}(η^α) - ∑ m, w₁(α, m) D_i^{(1)}(ξ^m)`. -/
noncomputable def prolong1 (X : SystemPdeVectorField p q)
    (z : Fin p → ℝ) (w : Fin q → ℝ) (w₁ : Fin q → Fin p → ℝ)
    (α : Fin q) (i : Fin p) : ℝ :=
  sysTotalDeriv1 i (fun r ↦ X.eta r.1 r.2 α) z w w₁ -
    ∑ m : Fin p, w₁ α m * sysTotalDeriv1 i (fun r ↦ X.xi r.1 r.2 m) z w w₁

/-- Second-order Olver prolongation coefficient
`η^{(2)}_{α, i, j}(z, w, w₁, w₂) = D_i^{(2)}(η^{(1)}_{α, j}) - ∑ m, w₂(α, m, j) D_i^{(1)}(ξ^m)`.
-/
noncomputable def prolong2 (X : SystemPdeVectorField p q)
    (z : Fin p → ℝ) (w : Fin q → ℝ) (w₁ : Fin q → Fin p → ℝ)
    (w₂ : Fin q → Fin p → Fin p → ℝ) (α : Fin q) (i j : Fin p) : ℝ :=
  sysTotalDeriv2 i (fun r ↦ X.prolong1 r.1 r.2.1 r.2.2 α j) z w w₁ w₂ -
    ∑ m : Fin p, w₂ α m j * sysTotalDeriv1 i (fun r ↦ X.xi r.1 r.2 m) z w w₁

/-- Second prolongation action `X^{[2]}(H)` evaluated at a 2-jet `J : SystemJet2 p q`. -/
noncomputable def prolong2Action (X : SystemPdeVectorField p q) (H : SystemJet2 p q → ℝ)
    (J : SystemJet2 p q) : ℝ :=
  fderiv ℝ H J (X.xi J.1 J.2.1, X.eta J.1 J.2.1, X.prolong1 J.1 J.2.1 J.2.2.1,
    X.prolong2 J.1 J.2.1 J.2.2.1 J.2.2.2)

/-- Evolutionary characteristic `Q^α(z, w, w₁) = η^α(z, w) - ∑ m, ξ^m(z, w) w₁(α, m)`. -/
def characteristic (X : SystemPdeVectorField p q)
    (z : Fin p → ℝ) (w : Fin q → ℝ) (w₁ : Fin q → Fin p → ℝ) (α : Fin q) : ℝ :=
  X.eta z w α - ∑ m : Fin p, X.xi z w m * w₁ α m

/-- Invariant-surface condition `Q^α(z, w(z), ∂w(z)) = 0` for all `z : Fin p → ℝ` and
`α : Fin q`. -/
def IsInvariantSurface (X : SystemPdeVectorField p q)
    (w : (Fin p → ℝ) → (Fin q → ℝ)) : Prop :=
  ∀ z : Fin p → ℝ, ∀ α : Fin q,
    X.characteristic z (w z) (fun β m ↦ spatialPartial m (fun y ↦ w y β) z) α = 0

section ProlongAndCharBasic
variable (c : ℝ) (X Y : SystemPdeVectorField p q) (H : SystemJet2 p q → ℝ)
  (z : Fin p → ℝ) (w : Fin q → ℝ) (w₁ : Fin q → Fin p → ℝ) (w₂ : Fin q → Fin p → Fin p → ℝ)
  (α β : Fin q) (i j a : Fin p) (J : SystemJet2 p q) (g : (Fin p → ℝ) → (Fin q → ℝ))

/-- Definitional unfolding of `prolong1`. -/
lemma prolong1_def : X.prolong1 z w w₁ α i =
    sysTotalDeriv1 i (fun r ↦ X.eta r.1 r.2 α) z w w₁ -
      ∑ m : Fin p, w₁ α m * sysTotalDeriv1 i (fun r ↦ X.xi r.1 r.2 m) z w w₁ := by rfl

/-- Definitional unfolding of `prolong2`. -/
lemma prolong2_def : X.prolong2 z w w₁ w₂ α i j =
    sysTotalDeriv2 i (fun r ↦ X.prolong1 r.1 r.2.1 r.2.2 α j) z w w₁ w₂ -
      ∑ m : Fin p, w₂ α m j * sysTotalDeriv1 i (fun r ↦ X.xi r.1 r.2 m) z w w₁ := by rfl

/-- Definitional unfolding of `prolong2Action`. -/
lemma prolong2Action_def : X.prolong2Action H J =
    fderiv ℝ H J (X.xi J.1 J.2.1, X.eta J.1 J.2.1, X.prolong1 J.1 J.2.1 J.2.2.1,
      X.prolong2 J.1 J.2.1 J.2.2.1 J.2.2.2) := by rfl

/-- Definitional unfolding of `characteristic`. -/
lemma characteristic_def :
    X.characteristic z w w₁ α = X.eta z w α - ∑ m : Fin p, X.xi z w m * w₁ α m := by rfl

/-- Definitional unfolding of `IsInvariantSurface`. -/
lemma isInvariantSurface_def (w : (Fin p → ℝ) → (Fin q → ℝ)) :
    X.IsInvariantSurface w ↔
      ∀ z : Fin p → ℝ, ∀ α : Fin q,
        X.characteristic z (w z) (fun β m ↦ spatialPartial m (fun y ↦ w y β) z) α = 0 := by
  rfl

/-- Characterization of `IsInvariantSurface`. -/
@[simp, grind =] lemma isInvariantSurface_iff {w : (Fin p → ℝ) → (Fin q → ℝ)} :
    X.IsInvariantSurface w ↔
      ∀ z : Fin p → ℝ, ∀ α : Fin q,
        X.characteristic z (w z) (fun β m ↦ spatialPartial m (fun y ↦ w y β) z) α = 0 := by
  rfl

/-- Characteristic of `0` vanishes. -/
@[simp] lemma characteristic_zero : (0 : SystemPdeVectorField p q).characteristic z w w₁ α = 0 := by
  simp [characteristic_def]

/-- Additivity of `characteristic`. -/
@[simp] lemma characteristic_add :
    (X + Y).characteristic z w w₁ α =
      X.characteristic z w w₁ α + Y.characteristic z w w₁ α := by
  simp only [characteristic_def, add_eta, add_xi, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  ring

/-- Negation rule for `characteristic`. -/
@[simp] lemma characteristic_neg :
    (-X).characteristic z w w₁ α = -X.characteristic z w w₁ α := by
  simp only [characteristic_def, neg_eta, neg_xi, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]
  ring

/-- Subtraction rule for `characteristic`. -/
@[simp] lemma characteristic_sub :
    (X - Y).characteristic z w w₁ α =
      X.characteristic z w w₁ α - Y.characteristic z w w₁ α := by
  simp only [characteristic_def, sub_eta, sub_xi, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
  ring

/-- Scalar linearity of `characteristic`. -/
@[simp] lemma characteristic_smul :
    (c • X).characteristic z w w₁ α = c * X.characteristic z w w₁ α := by
  simp only [characteristic_def, smul_eta, smul_xi, Pi.smul_apply, smul_eq_mul]
  have hs : (∑ m : Fin p, c * X.xi z w m * w₁ α m) =
      c * ∑ m : Fin p, X.xi z w m * w₁ α m := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ ↦ by ring
  rw [hs]; ring

/-- Characteristic of `indepTrans q a`. -/
@[simp] lemma characteristic_indepTrans :
    (indepTrans q a).characteristic z w w₁ α = -w₁ α a := by
  simp [characteristic_def, Pi.single_apply]

/-- Characteristic of `depTrans p β`. -/
@[simp] lemma characteristic_depTrans :
    (depTrans p β).characteristic z w w₁ α = (Pi.single β (1 : ℝ) : Fin q → ℝ) α := by
  simp [characteristic_def]

/-- Characteristic of `depScale p β`. -/
@[simp] lemma characteristic_depScale :
    (depScale p β).characteristic z w w₁ α = w β * (Pi.single β (1 : ℝ) : Fin q → ℝ) α := by
  simp [characteristic_def]

/-- Characteristic of `fiberShift g`. -/
@[simp] lemma characteristic_fiberShift :
    (fiberShift g).characteristic z w w₁ α = g z α := by
  simp [characteristic_def]

/-- First prolongation of `0` vanishes. -/
@[simp] lemma prolong1_zero : (0 : SystemPdeVectorField p q).prolong1 z w w₁ α i = 0 := by
  simp [prolong1_def]

/-- Scalar multiplication rule for `prolong1`. -/
@[simp] lemma prolong1_smul : (c • X).prolong1 z w w₁ α i = c * X.prolong1 z w w₁ α i := by
  rw [prolong1_def, prolong1_def]
  simp only [smul_eta, smul_xi, Pi.smul_apply, smul_eq_mul, sysTotalDeriv1_smul]
  have hs : (∑ m : Fin p, w₁ α m * (c * sysTotalDeriv1 i (fun r ↦ X.xi r.1 r.2 m) z w w₁)) =
      c * ∑ m : Fin p, w₁ α m * sysTotalDeriv1 i (fun r ↦ X.xi r.1 r.2 m) z w w₁ := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ ↦ by ring
  rw [hs]; ring

/-- Negation rule for `prolong1`. -/
@[simp] lemma prolong1_neg : (-X).prolong1 z w w₁ α i = -X.prolong1 z w w₁ α i := by
  simpa using prolong1_smul (-1 : ℝ) X z w w₁ α i

/-- Second prolongation of `0` vanishes. -/
@[simp] lemma prolong2_zero : (0 : SystemPdeVectorField p q).prolong2 z w w₁ w₂ α i j = 0 := by
  simp [prolong2_def]

/-- Scalar multiplication rule for `prolong2`. -/
@[simp] lemma prolong2_smul :
    (c • X).prolong2 z w w₁ w₂ α i j = c * X.prolong2 z w w₁ w₂ α i j := by
  rw [prolong2_def, prolong2_def]
  simp only [prolong1_smul, sysTotalDeriv2_smul, smul_xi, Pi.smul_apply, smul_eq_mul,
    sysTotalDeriv1_smul]
  have hs : (∑ m : Fin p, w₂ α m j * (c * sysTotalDeriv1 i (fun r ↦ X.xi r.1 r.2 m) z w w₁)) =
      c * ∑ m : Fin p, w₂ α m j * sysTotalDeriv1 i (fun r ↦ X.xi r.1 r.2 m) z w w₁ := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ ↦ by ring
  rw [hs]; ring

/-- Negation rule for `prolong2`. -/
@[simp] lemma prolong2_neg : (-X).prolong2 z w w₁ w₂ α i j = -X.prolong2 z w w₁ w₂ α i j := by
  simpa using prolong2_smul (-1 : ℝ) X z w w₁ w₂ α i j

/-- `0` acts trivially under `prolong2Action`. -/
@[simp] lemma prolong2Action_zero_left :
    (0 : SystemPdeVectorField p q).prolong2Action H J = 0 := by
  have h1 : (0 : SystemPdeVectorField p q).prolong1 J.1 J.2.1 J.2.2.1 = 0 :=
    funext fun _ ↦ funext fun _ ↦ prolong1_zero ..
  have h2 : (0 : SystemPdeVectorField p q).prolong2 J.1 J.2.1 J.2.2.1 J.2.2.2 = 0 :=
    funext fun _ ↦ funext fun _ ↦ funext fun _ ↦ prolong2_zero ..
  rw [prolong2Action_def, zero_xi, zero_eta, h1, h2]; exact map_zero _

/-- Any prolonged vector field annihilates the zero function on 2-jets. -/
@[simp] lemma prolong2Action_zero_right :
    X.prolong2Action (0 : SystemJet2 p q → ℝ) J = 0 := by simp [prolong2Action_def]

/-- Any prolonged vector field annihilates constant functions on 2-jets. -/
@[simp] lemma prolong2Action_const : X.prolong2Action (fun _ : SystemJet2 p q ↦ c) J = 0 := by
  simp [prolong2Action_def]

/-- Left scalar linearity of `prolong2Action`. -/
@[simp] lemma prolong2Action_smul_left :
    (c • X).prolong2Action H J = c * X.prolong2Action H J := by
  have h1 : (c • X).prolong1 J.1 J.2.1 J.2.2.1 = c • X.prolong1 J.1 J.2.1 J.2.2.1 :=
    funext fun α ↦ funext fun i ↦ prolong1_smul c X J.1 J.2.1 J.2.2.1 α i
  have h2 : (c • X).prolong2 J.1 J.2.1 J.2.2.1 J.2.2.2 =
      c • X.prolong2 J.1 J.2.1 J.2.2.1 J.2.2.2 :=
    funext fun α ↦ funext fun i ↦ funext fun j ↦
      prolong2_smul c X J.1 J.2.1 J.2.2.1 J.2.2.2 α i j
  rw [prolong2Action_def, prolong2Action_def, smul_xi, smul_eta, h1, h2]
  change (fderiv ℝ H J) (c • (X.xi J.1 J.2.1, X.eta J.1 J.2.1, X.prolong1 J.1 J.2.1 J.2.2.1,
      X.prolong2 J.1 J.2.1 J.2.2.1 J.2.2.2)) = _
  rw [map_smul, smul_eq_mul]

/-- Right scalar linearity of `prolong2Action`. -/
@[simp] lemma prolong2Action_smul_right :
    X.prolong2Action (fun r ↦ c * H r) J = c * X.prolong2Action H J := by
  simp only [prolong2Action_def, fderiv_const_mul_uncond, smul_apply, smul_eq_mul]

/-- Left negation rule for `prolong2Action`. -/
@[simp] lemma prolong2Action_neg_left : (-X).prolong2Action H J = -X.prolong2Action H J := by
  simpa using prolong2Action_smul_left (-1 : ℝ) X H J

/-- First prolongation of `indepTrans` vanishes. -/
@[simp] lemma prolong1_indepTrans : (indepTrans q a).prolong1 z w w₁ α i = 0 := by
  simp [prolong1_def]

/-- Second prolongation of `indepTrans` vanishes. -/
@[simp] lemma prolong2_indepTrans : (indepTrans q a).prolong2 z w w₁ w₂ α i j = 0 := by
  simp [prolong2_def]

/-- First prolongation of `depTrans` vanishes. -/
@[simp] lemma prolong1_depTrans : (depTrans p β).prolong1 z w w₁ α i = 0 := by
  simp [prolong1_def]

/-- Second prolongation of `depTrans` vanishes. -/
@[simp] lemma prolong2_depTrans : (depTrans p β).prolong2 z w w₁ w₂ α i j = 0 := by
  simp [prolong2_def]

/-- First prolongation of `depScale p β`. -/
@[simp] lemma prolong1_depScale :
    (depScale p β).prolong1 z w w₁ α i = if α = β then w₁ β i else 0 := by
  rw [prolong1_def]
  have hxi : ∀ m : Fin p,
      (fun r : (Fin p → ℝ) × (Fin q → ℝ) ↦ (depScale p β).xi r.1 r.2 m) = 0 :=
    fun m ↦ funext fun r ↦ by simp
  simp only [hxi, sysTotalDeriv1_zero, mul_zero, Finset.sum_const_zero, sub_zero]
  by_cases hα : α = β
  · subst hα
    have heta : (fun r : (Fin p → ℝ) × (Fin q → ℝ) ↦ (depScale p α).eta r.1 r.2 α) =
        fun r ↦ r.2 α := funext fun r ↦ by simp
    simp only [↓reduceIte, heta]
    have hL : HasFDerivAt (fun r : (Fin p → ℝ) × (Fin q → ℝ) ↦ r.2 α)
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin q ↦ ℝ) α).comp
          (ContinuousLinearMap.snd ℝ (Fin p → ℝ) (Fin q → ℝ))) (z, w) :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin q ↦ ℝ) α).comp
        (ContinuousLinearMap.snd ℝ (Fin p → ℝ) (Fin q → ℝ))).hasFDerivAt
    rw [sysTotalDeriv1_def, hL.fderiv]; simp
  · have heta : (fun r : (Fin p → ℝ) × (Fin q → ℝ) ↦ (depScale p β).eta r.1 r.2 α) = 0 :=
      funext fun r ↦ by simp [Pi.single_eq_of_ne hα]
    simp only [hα, ↓reduceIte, heta, sysTotalDeriv1_zero]

/-- Second prolongation of `depScale p β`. -/
@[simp] lemma prolong2_depScale :
    (depScale p β).prolong2 z w w₁ w₂ α i j = if α = β then w₂ β i j else 0 := by
  rw [prolong2_def]
  have hxi : ∀ m : Fin p,
      (fun r : (Fin p → ℝ) × (Fin q → ℝ) ↦ (depScale p β).xi r.1 r.2 m) = 0 :=
    fun m ↦ funext fun r ↦ by simp
  simp only [hxi, sysTotalDeriv1_zero, mul_zero, Finset.sum_const_zero, sub_zero]
  by_cases hα : α = β
  · subst hα
    have hp1 : (fun r : SystemJet1 p q ↦ (depScale p α).prolong1 r.1 r.2.1 r.2.2 α j) =
        fun r ↦ sj1W1Entry α j r := funext fun r ↦ by simp [sj1W1Entry]
    simp only [↓reduceIte, hp1]
    rw [sysTotalDeriv2_def, (sj1W1Entry α j).hasFDerivAt.fderiv]; simp
  · have hp1 : (fun r : SystemJet1 p q ↦ (depScale p β).prolong1 r.1 r.2.1 r.2.2 α j) = 0 :=
      funext fun r ↦ by simp [hα]
    simp only [hα, ↓reduceIte, hp1, sysTotalDeriv2_zero]

/-- First prolongation of `fiberShift g` for a profile differentiable at `z`. -/
@[simp] lemma prolong1_fiberShift (hg : DifferentiableAt ℝ g z) :
    (fiberShift g).prolong1 z w w₁ α i = spatialPartial i (fun y ↦ g y α) z := by
  rw [prolong1_def]
  have hxi : ∀ m : Fin p,
      (fun r : (Fin p → ℝ) × (Fin q → ℝ) ↦ (fiberShift g).xi r.1 r.2 m) = 0 :=
    fun m ↦ funext fun r ↦ by simp
  have hgα : DifferentiableAt ℝ (fun y : Fin p → ℝ ↦ g y α) z :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin q ↦ ℝ) α).differentiableAt).comp z hg
  simp only [hxi, sysTotalDeriv1_zero, mul_zero, Finset.sum_const_zero, sub_zero, fiberShift_eta,
    sysTotalDeriv1_fst_only i hgα]

/-- Second prolongation of `fiberShift g` for a `C²` germ `g` at `z`. -/
@[simp] lemma prolong2_fiberShift (hg : ContDiffAt ℝ 2 g z) :
    (fiberShift g).prolong2 z w w₁ w₂ α i j =
      spatialPartial i (spatialPartial j (fun y ↦ g y α)) z := by
  rw [prolong2_def]
  have hxi : ∀ m : Fin p,
      (fun r : (Fin p → ℝ) × (Fin q → ℝ) ↦ (fiberShift g).xi r.1 r.2 m) = 0 :=
    fun m ↦ funext fun r ↦ by simp
  simp only [hxi, sysTotalDeriv1_zero, mul_zero, Finset.sum_const_zero, sub_zero]
  have hev_z : ∀ᶠ y : Fin p → ℝ in 𝓝 z, DifferentiableAt ℝ g y :=
    (hg.eventually (by norm_num)).mono fun y hy ↦ hy.differentiableAt (by norm_num)
  have hev_jet : (fun r : SystemJet1 p q ↦ (fiberShift g).prolong1 r.1 r.2.1 r.2.2 α j)
      =ᶠ[𝓝 (z, w, w₁)] fun r ↦ spatialPartial j (fun y ↦ g y α) r.1 :=
    (continuousAt_fst.eventually hev_z).mono fun r hr ↦
      prolong1_fiberShift r.1 r.2.1 r.2.2 α j g hr
  have hfderiv := hev_jet.fderiv_eq (𝕜 := ℝ)
  have hgα : ContDiffAt ℝ 2 (fun y : Fin p → ℝ ↦ g y α) z :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin q ↦ ℝ) α).contDiff.contDiffAt.comp z hg
  have hd_sp : DifferentiableAt ℝ (spatialPartial j (fun y ↦ g y α)) z :=
    (contDiffAt_spatialPartial (n := 1) j hgα).differentiableAt (by norm_num)
  rw [sysTotalDeriv2_def, hfderiv, ← sysTotalDeriv2_def, sysTotalDeriv2_fst_only i hd_sp]

end ProlongAndCharBasic

variable {X Y : SystemPdeVectorField p q}

/-- Smoothness (`C^∞`) of `prolong1` on `SystemJet1 p q` for a smooth point vector field. -/
lemma IsSmooth.contDiff_prolong1 (hX : X.IsSmooth) (α : Fin q) (i : Fin p) :
    ContDiff ℝ ∞ (fun J : SystemJet1 p q ↦ X.prolong1 J.1 J.2.1 J.2.2 α i) := by
  simp only [prolong1_def]
  refine (contDiff_sysTotalDeriv1 i (hX.contDiff_eta_coord α)).sub (ContDiff.sum fun m _ ↦ ?_)
  exact (sj1W1Entry α m).contDiff.mul (contDiff_sysTotalDeriv1 i (hX.contDiff_xi_coord m))

/-- Smoothness (`C^∞`) of `prolong2` on `SystemJet2 p q` for a smooth point vector field. -/
lemma IsSmooth.contDiff_prolong2 (hX : X.IsSmooth) (α : Fin q) (i j : Fin p) :
    ContDiff ℝ ∞ (fun J : SystemJet2 p q ↦ X.prolong2 J.1 J.2.1 J.2.2.1 J.2.2.2 α i j) := by
  simp only [prolong2_def]
  refine (contDiff_sysTotalDeriv2 i (hX.contDiff_prolong1 α j)).sub (ContDiff.sum fun m _ ↦ ?_)
  exact (sj2W2Entry α m j).contDiff.mul
    ((contDiff_sysTotalDeriv1 i (hX.contDiff_xi_coord m)).comp (sj2ToSj1 p q).contDiff)

private lemma sum_mul_sysTotalDeriv1_add (i : Fin p) (v : Fin p → ℝ)
    (hX : X.IsSmooth) (hY : Y.IsSmooth)
    (z : Fin p → ℝ) (w : Fin q → ℝ) (w₁ : Fin q → Fin p → ℝ) :
    (∑ m : Fin p, v m * sysTotalDeriv1 i
        (fun r : (Fin p → ℝ) × (Fin q → ℝ) ↦ X.xi r.1 r.2 m + Y.xi r.1 r.2 m) z w w₁) =
      (∑ m : Fin p, v m * sysTotalDeriv1 i (fun r ↦ X.xi r.1 r.2 m) z w w₁) +
        ∑ m : Fin p, v m * sysTotalDeriv1 i (fun r ↦ Y.xi r.1 r.2 m) z w w₁ := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [sysTotalDeriv1_add i ((hX.contDiff_xi_coord m).differentiable (by simp) (z, w))
    ((hY.contDiff_xi_coord m).differentiable (by simp) (z, w))]
  ring

/-- Additivity of `prolong1` on smooth point vector fields. -/
lemma IsSmooth.prolong1_add (hX : X.IsSmooth) (hY : Y.IsSmooth)
    (z : Fin p → ℝ) (w : Fin q → ℝ) (w₁ : Fin q → Fin p → ℝ) (α : Fin q) (i : Fin p) :
    (X + Y).prolong1 z w w₁ α i = X.prolong1 z w w₁ α i + Y.prolong1 z w w₁ α i := by
  simp only [prolong1_def, add_eta, add_xi, Pi.add_apply]
  rw [sysTotalDeriv1_add i ((hX.contDiff_eta_coord α).differentiable (by simp) (z, w))
      ((hY.contDiff_eta_coord α).differentiable (by simp) (z, w)),
    sum_mul_sysTotalDeriv1_add i (w₁ α) hX hY]
  ring

/-- Additivity of `prolong2` on smooth point vector fields. -/
lemma IsSmooth.prolong2_add (hX : X.IsSmooth) (hY : Y.IsSmooth)
    (z : Fin p → ℝ) (w : Fin q → ℝ) (w₁ : Fin q → Fin p → ℝ)
    (w₂ : Fin q → Fin p → Fin p → ℝ) (α : Fin q) (i j : Fin p) :
    (X + Y).prolong2 z w w₁ w₂ α i j =
      X.prolong2 z w w₁ w₂ α i j + Y.prolong2 z w w₁ w₂ α i j := by
  have heq : (fun r : SystemJet1 p q ↦ (X + Y).prolong1 r.1 r.2.1 r.2.2 α j) =
      fun r ↦ X.prolong1 r.1 r.2.1 r.2.2 α j + Y.prolong1 r.1 r.2.1 r.2.2 α j :=
    funext fun r ↦ hX.prolong1_add hY r.1 r.2.1 r.2.2 α j
  simp only [prolong2_def, heq, add_xi, Pi.add_apply]
  rw [sysTotalDeriv2_add i ((hX.contDiff_prolong1 α j).differentiable (by simp) (z, w, w₁))
      ((hY.contDiff_prolong1 α j).differentiable (by simp) (z, w, w₁)),
    sum_mul_sysTotalDeriv1_add i (fun m ↦ w₂ α m j) hX hY]
  ring

/-- Left additivity of `prolong2Action` on smooth point vector fields. -/
theorem IsSmooth.prolong2Action_add_left (hX : X.IsSmooth) (hY : Y.IsSmooth)
    (H : SystemJet2 p q → ℝ) (J : SystemJet2 p q) :
    (X + Y).prolong2Action H J = X.prolong2Action H J + Y.prolong2Action H J := by
  have h1 : (X + Y).prolong1 J.1 J.2.1 J.2.2.1 =
      X.prolong1 J.1 J.2.1 J.2.2.1 + Y.prolong1 J.1 J.2.1 J.2.2.1 :=
    funext fun α ↦ funext fun i ↦ hX.prolong1_add hY J.1 J.2.1 J.2.2.1 α i
  have h2 : (X + Y).prolong2 J.1 J.2.1 J.2.2.1 J.2.2.2 =
      X.prolong2 J.1 J.2.1 J.2.2.1 J.2.2.2 + Y.prolong2 J.1 J.2.1 J.2.2.1 J.2.2.2 :=
    funext fun α ↦ funext fun i ↦ funext fun j ↦
      hX.prolong2_add hY J.1 J.2.1 J.2.2.1 J.2.2.2 α i j
  rw [prolong2Action_def, prolong2Action_def, prolong2Action_def, add_xi, add_eta, h1, h2,
    ← Prod.mk_add_mk, ← Prod.mk_add_mk, ← Prod.mk_add_mk, map_add]

/-- Finite-sum linearity of `prolong2Action` in smooth point vector fields. -/
lemma prolong2Action_sum_left {ι : Type*} (t : Finset ι)
    (f : ι → SystemPdeVectorField p q) (hf : ∀ a ∈ t, (f a).IsSmooth)
    (H : SystemJet2 p q → ℝ) (J : SystemJet2 p q) :
    (∑ a ∈ t, f a).prolong2Action H J = ∑ a ∈ t, (f a).prolong2Action H J := by
  induction t using Finset.cons_induction with
  | empty => simp
  | cons a s _ ih =>
    rw [Finset.sum_cons, Finset.sum_cons]
    have hs : (∑ b ∈ s, f b).IsSmooth :=
      isSmooth_sum s f fun b hb ↦ hf b (Finset.mem_cons_of_mem hb)
    rw [(hf a (Finset.mem_cons_self a s)).prolong2Action_add_left hs H J,
      ih fun b hb ↦ hf b (Finset.mem_cons_of_mem hb)]

/-- Explicit coordinate formula for `prolong1`. -/
theorem prolong1_eq_coord (X : SystemPdeVectorField p q) (α : Fin q) (i : Fin p)
    {z : Fin p → ℝ} {w : Fin q → ℝ} (w₁ : Fin q → Fin p → ℝ)
    (heta : DifferentiableAt ℝ (fun r ↦ X.eta r.1 r.2 α) (z, w))
    (hxi : ∀ m, DifferentiableAt ℝ (fun r ↦ X.xi r.1 r.2 m) (z, w)) :
    X.prolong1 z w w₁ α i =
      sysIndepPartial i (fun r ↦ X.eta r.1 r.2 α) z w +
        (∑ β : Fin q, w₁ β i * sysDepPartial β (fun r ↦ X.eta r.1 r.2 α) z w) -
        ∑ m : Fin p, w₁ α m * (sysIndepPartial i (fun r ↦ X.xi r.1 r.2 m) z w +
          ∑ β : Fin q, w₁ β i * sysDepPartial β (fun r ↦ X.xi r.1 r.2 m) z w) := by
  rw [prolong1_def, sysTotalDeriv1_eq_coord i heta]
  congr 1; exact Finset.sum_congr rfl fun m _ ↦ by rw [sysTotalDeriv1_eq_coord i (hxi m)]

/-- Explicit recursive total-derivative expansion for `prolong2` of a smooth vector field. -/
theorem IsSmooth.prolong2_eq_totalDeriv (hX : X.IsSmooth)
    (z : Fin p → ℝ) (w : Fin q → ℝ) (w₁ : Fin q → Fin p → ℝ)
    (w₂ : Fin q → Fin p → Fin p → ℝ) (α : Fin q) (i j : Fin p) :
    X.prolong2 z w w₁ w₂ α i j =
      sysTotalDeriv2 i
          (fun r ↦ sysTotalDeriv1 j (fun s ↦ X.eta s.1 s.2 α) r.1 r.2.1 r.2.2)
          z w w₁ w₂ -
        (∑ m : Fin p, w₂ α i m * sysTotalDeriv1 j (fun r ↦ X.xi r.1 r.2 m) z w w₁) -
        (∑ m : Fin p, w₁ α m *
          sysTotalDeriv2 i
            (fun r ↦ sysTotalDeriv1 j (fun s ↦ X.xi s.1 s.2 m) r.1 r.2.1 r.2.2)
            z w w₁ w₂) -
        ∑ m : Fin p, w₂ α m j * sysTotalDeriv1 i (fun r ↦ X.xi r.1 r.2 m) z w w₁ := by
  have heq : (fun r : SystemJet1 p q ↦ X.prolong1 r.1 r.2.1 r.2.2 α j) =
      fun r ↦ sysTotalDeriv1 j (fun s ↦ X.eta s.1 s.2 α) r.1 r.2.1 r.2.2 -
        ∑ m : Fin p, r.2.2 α m * sysTotalDeriv1 j (fun s ↦ X.xi s.1 s.2 m) r.1 r.2.1 r.2.2 := by
    funext r; rfl
  have hDeta : DifferentiableAt ℝ
      (fun r : SystemJet1 p q ↦ sysTotalDeriv1 j (fun s ↦ X.eta s.1 s.2 α) r.1 r.2.1 r.2.2)
      (z, w, w₁) := (contDiff_sysTotalDeriv1 j (hX.contDiff_eta_coord α)).differentiable
    (by simp) _
  have hDxi : ∀ m : Fin p, DifferentiableAt ℝ
      (fun r : SystemJet1 p q ↦ sysTotalDeriv1 j (fun s ↦ X.xi s.1 s.2 m) r.1 r.2.1 r.2.2)
      (z, w, w₁) := fun m ↦ (contDiff_sysTotalDeriv1 j (hX.contDiff_xi_coord m)).differentiable
    (by simp) _
  have hterm : ∀ m : Fin p, DifferentiableAt ℝ (fun r : SystemJet1 p q ↦
      r.2.2 α m * sysTotalDeriv1 j (fun s ↦ X.xi s.1 s.2 m) r.1 r.2.1 r.2.2) (z, w, w₁) :=
    fun m ↦ (sj1W1Entry α m).differentiableAt.mul (hDxi m)
  rw [prolong2_def, heq, sysTotalDeriv2_sub i hDeta (DifferentiableAt.fun_sum fun m _ ↦ hterm m)]
  have hsum : sysTotalDeriv2 i (fun r : SystemJet1 p q ↦ ∑ m : Fin p,
      r.2.2 α m * sysTotalDeriv1 j (fun s ↦ X.xi s.1 s.2 m) r.1 r.2.1 r.2.2) z w w₁ w₂ =
      ∑ m : Fin p, (w₂ α i m * sysTotalDeriv1 j (fun r ↦ X.xi r.1 r.2 m) z w w₁ +
        w₁ α m * sysTotalDeriv2 i
          (fun r ↦ sysTotalDeriv1 j (fun s ↦ X.xi s.1 s.2 m) r.1 r.2.1 r.2.2) z w w₁ w₂) := by
    rw [sysTotalDeriv2_sum i Finset.univ _ fun m _ ↦ hterm m]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hm := (sj1W1Entry α m).hasFDerivAt (x := (z, w, w₁)).fun_mul (hDxi m).hasFDerivAt
    change (fderiv ℝ (fun r : SystemJet1 p q ↦ (sj1W1Entry α m) r *
        sysTotalDeriv1 j (fun s ↦ X.xi s.1 s.2 m) r.1 r.2.1 r.2.2) (z, w, w₁))
        (Pi.single i 1, (fun γ ↦ w₁ γ i), fun γ n ↦ w₂ γ i n) = _
    rw [hm.fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul, comp_apply, proj_apply, coe_snd',
      sysTotalDeriv2_def]
    ring
  rw [hsum, Finset.sum_add_distrib]; ring

private lemma projectable_sys_ξ_contDiff {ξ₀ : (Fin p → ℝ) → (Fin p → ℝ)}
    (hX : X.IsSmooth) (hproj : ∀ z w, X.xi z w = ξ₀ z) (m : Fin p) :
    ContDiff ℝ ∞ (fun y : Fin p → ℝ ↦ ξ₀ y m) := by
  have hxi_eq : (fun r : (Fin p → ℝ) × (Fin q → ℝ) ↦ X.xi r.1 r.2 m) = fun r ↦ ξ₀ r.1 m :=
    funext fun r ↦ congrFun (hproj r.1 r.2) m
  have hsm := hX.contDiff_xi_coord m
  simp_rw [hxi_eq] at hsm
  exact hsm.comp (contDiff_id.prodMk (contDiff_const (c := (0 : Fin q → ℝ))))

private lemma projectable_sys_D1 {ξ₀ : (Fin p → ℝ) → (Fin p → ℝ)}
    (hX : X.IsSmooth) (hproj : ∀ z w, X.xi z w = ξ₀ z) (a m : Fin p)
    (z : Fin p → ℝ) (w : Fin q → ℝ) (w₁ : Fin q → Fin p → ℝ) :
    sysTotalDeriv1 a (fun r : (Fin p → ℝ) × (Fin q → ℝ) ↦ X.xi r.1 r.2 m) z w w₁ =
      spatialPartial a (fun y ↦ ξ₀ y m) z := by
  have hxi_eq : (fun r : (Fin p → ℝ) × (Fin q → ℝ) ↦ X.xi r.1 r.2 m) = fun r ↦ ξ₀ r.1 m :=
    funext fun r ↦ congrFun (hproj r.1 r.2) m
  rw [hxi_eq]
  exact sysTotalDeriv1_fst_only a
    ((projectable_sys_ξ_contDiff hX hproj m).differentiable (by simp) z)

private lemma projectable_sys_D2 {ξ₀ : (Fin p → ℝ) → (Fin p → ℝ)}
    (hX : X.IsSmooth) (hproj : ∀ z w, X.xi z w = ξ₀ z) (a b m : Fin p)
    (z : Fin p → ℝ) (w : Fin q → ℝ) (w₁ : Fin q → Fin p → ℝ)
    (w₂ : Fin q → Fin p → Fin p → ℝ) :
    sysTotalDeriv2 a (fun r : SystemJet1 p q ↦
        sysTotalDeriv1 b (fun s : (Fin p → ℝ) × (Fin q → ℝ) ↦ X.xi s.1 s.2 m) r.1 r.2.1 r.2.2)
        z w w₁ w₂ =
      spatialPartial a (fun y ↦ spatialPartial b (fun v ↦ ξ₀ v m) y) z := by
  have hξ := projectable_sys_ξ_contDiff hX hproj m
  have heq : (fun r : SystemJet1 p q ↦
      sysTotalDeriv1 b (fun s : (Fin p → ℝ) × (Fin q → ℝ) ↦ X.xi s.1 s.2 m) r.1 r.2.1 r.2.2) =
      fun r ↦ spatialPartial b (fun v ↦ ξ₀ v m) r.1 :=
    funext fun r ↦ projectable_sys_D1 hX hproj b m r.1 r.2.1 r.2.2
  rw [heq]
  exact sysTotalDeriv2_fst_only a ((contDiff_spatialPartial b hξ).differentiable (by simp) z)

/-- Simplified first prolongation formula for a projectable vector field (`ξ(z, w) = ξ₀(z)`). -/
theorem prolong1_of_projectable (hX : X.IsSmooth) {ξ₀ : (Fin p → ℝ) → (Fin p → ℝ)}
    (hproj : ∀ z w, X.xi z w = ξ₀ z) (z : Fin p → ℝ) (w : Fin q → ℝ)
    (w₁ : Fin q → Fin p → ℝ) (α : Fin q) (i : Fin p) :
    X.prolong1 z w w₁ α i =
      sysIndepPartial i (fun r ↦ X.eta r.1 r.2 α) z w +
        (∑ β : Fin q, w₁ β i * sysDepPartial β (fun r ↦ X.eta r.1 r.2 α) z w) -
        ∑ m : Fin p, w₁ α m * spatialPartial i (fun y ↦ ξ₀ y m) z := by
  rw [prolong1_eq_coord X α i w₁ ((hX.contDiff_eta_coord α).differentiable (by simp) (z, w))
    fun m ↦ (hX.contDiff_xi_coord m).differentiable (by simp) (z, w)]
  congr 1
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hxi_eq : (fun r : (Fin p → ℝ) × (Fin q → ℝ) ↦ X.xi r.1 r.2 m) = fun r ↦ ξ₀ r.1 m :=
    funext fun r ↦ congrFun (hproj r.1 r.2) m
  rw [hxi_eq, sysIndepPartial_fst_only (g := fun y ↦ ξ₀ y m)]
  simp [sysDepPartial_fst_only (g := fun y ↦ ξ₀ y m)]

/-- Simplified second prolongation formula for a projectable vector field (`ξ(z, w) = ξ₀(z)`). -/
theorem prolong2_of_projectable (hX : X.IsSmooth) {ξ₀ : (Fin p → ℝ) → (Fin p → ℝ)}
    (hproj : ∀ z w, X.xi z w = ξ₀ z) (z : Fin p → ℝ) (w : Fin q → ℝ)
    (w₁ : Fin q → Fin p → ℝ) (w₂ : Fin q → Fin p → Fin p → ℝ)
    (α : Fin q) (i j : Fin p) :
    X.prolong2 z w w₁ w₂ α i j =
      sysTotalDeriv2 i
          (fun r ↦ sysTotalDeriv1 j (fun s ↦ X.eta s.1 s.2 α) r.1 r.2.1 r.2.2)
          z w w₁ w₂ -
        (∑ m : Fin p, w₂ α i m * spatialPartial j (fun y ↦ ξ₀ y m) z) -
        (∑ m : Fin p, w₁ α m *
          spatialPartial i (fun y ↦ spatialPartial j (fun v ↦ ξ₀ v m) y) z) -
        ∑ m : Fin p, w₂ α m j * spatialPartial i (fun y ↦ ξ₀ y m) z := by
  have h1 : ∀ a m,
      sysTotalDeriv1 a (fun s : (Fin p → ℝ) × (Fin q → ℝ) ↦ X.xi s.1 s.2 m) z w w₁ =
        spatialPartial a (fun y ↦ ξ₀ y m) z := fun a m ↦ projectable_sys_D1 hX hproj a m z w w₁
  have h2 : ∀ m, sysTotalDeriv2 i (fun r : SystemJet1 p q ↦
      sysTotalDeriv1 j (fun s : (Fin p → ℝ) × (Fin q → ℝ) ↦ X.xi s.1 s.2 m) r.1 r.2.1 r.2.2)
      z w w₁ w₂ =
      spatialPartial i (fun y ↦ spatialPartial j (fun v ↦ ξ₀ v m) y) z :=
    fun m ↦ projectable_sys_D2 hX hproj i j m z w w₁ w₂
  rw [hX.prolong2_eq_totalDeriv]; simp only [h1, h2]

end SystemPdeVectorField

/-! ### 3. On-shell Lie point symmetries of second-order PDE systems -/
section SystemPdeSymmetry
variable {p q s : ℕ}

/-- On-shell Lie point symmetry predicate for a second-order PDE system `Δ(j²w(z)) = 0` on
`Ω ⊆ (Fin p → ℝ) × (Fin q → ℝ)`: for every smooth multi-component field `w` and point `z` with
`(z, w(z)) ∈ Ω` and `Δ(j²w(z)) = 0`, every component `a : Fin s` satisfies
`X^{[2]}(Δ_a)(j²w(z)) = 0`. -/
def IsSystemPde2SymmetryOn (Ω : Set ((Fin p → ℝ) × (Fin q → ℝ)))
    (X : SystemPdeVectorField p q) (Δ : SystemJet2 p q → (Fin s → ℝ)) : Prop :=
  ∀ w : (Fin p → ℝ) → (Fin q → ℝ), ContDiff ℝ ∞ w → ∀ z : Fin p → ℝ, (z, w z) ∈ Ω →
    Δ (sysJet2Ext w z) = 0 →
      ∀ a : Fin s, X.prolong2Action (fun J ↦ Δ J a) (sysJet2Ext w z) = 0

/-- Definitional unfolding of `IsSystemPde2SymmetryOn`. -/
lemma isSystemPde2SymmetryOn_def (Ω : Set ((Fin p → ℝ) × (Fin q → ℝ)))
    (X : SystemPdeVectorField p q) (Δ : SystemJet2 p q → (Fin s → ℝ)) :
    IsSystemPde2SymmetryOn Ω X Δ ↔
      ∀ w : (Fin p → ℝ) → (Fin q → ℝ), ContDiff ℝ ∞ w → ∀ z : Fin p → ℝ, (z, w z) ∈ Ω →
        Δ (sysJet2Ext w z) = 0 →
          ∀ a : Fin s, X.prolong2Action (fun J ↦ Δ J a) (sysJet2Ext w z) = 0 := by rfl

/-- **Symmetric 2-jet characterization**: on-shell symmetry over all smooth fields `w` is
equivalent to vanishing of `X^{[2]}(Δ_a)` on all algebraic symmetric 2-jets over `Ω` in `{Δ = 0}`.
-/
theorem isSystemPde2SymmetryOn_iff_symmSysJet2 (Ω : Set ((Fin p → ℝ) × (Fin q → ℝ)))
    (X : SystemPdeVectorField p q) (Δ : SystemJet2 p q → (Fin s → ℝ)) :
    IsSystemPde2SymmetryOn Ω X Δ ↔
      ∀ z : Fin p → ℝ, ∀ w₀ : Fin q → ℝ, ∀ w₁ : Fin q → Fin p → ℝ,
        ∀ w₂ : Fin q → Fin p → Fin p → ℝ,
          (z, w₀) ∈ Ω → IsSymmSysJet2 w₂ → Δ (z, w₀, w₁, w₂) = 0 →
            ∀ a : Fin s, X.prolong2Action (fun J ↦ Δ J a) (z, w₀, w₁, w₂) = 0 := by
  constructor
  · intro h z w₀ w₁ w₂ hΩ hsym hΔ a
    obtain ⟨w, hw, hext⟩ := (exists_contDiff_sysJet2Ext_eq z w₀ w₁ w₂).mpr hsym
    have hw0 : w z = w₀ := by
      have := congrArg (fun J : SystemJet2 p q ↦ J.2.1) hext
      simpa [sysJet2Ext_def] using this
    rw [← hext]
    exact h w hw z (hw0 ▸ hΩ) (hext.symm ▸ hΔ) a
  · intro h w hw z hΩ hΔ a
    have hsym := isSymmSysJet2_sysJet2Ext ((hw.of_le (by simp)).contDiffAt (x := z))
    simp only [sysJet2Ext_def] at hsym
    rw [sysJet2Ext_def]
    exact h z (w z) (fun α i ↦ spatialPartial i (fun y ↦ w y α) z)
      (fun α i j ↦ spatialPartial i (spatialPartial j (fun y ↦ w y α)) z)
      hΩ hsym (by simpa only [sysJet2Ext_def] using hΔ) a

/-- `0` is an on-shell Lie point symmetry of any second-order PDE system. -/
@[simp] lemma isSystemPde2SymmetryOn_zero (Ω : Set ((Fin p → ℝ) × (Fin q → ℝ)))
    (Δ : SystemJet2 p q → (Fin s → ℝ)) :
    IsSystemPde2SymmetryOn Ω 0 Δ := fun _ _ _ _ _ _ ↦ by simp

/-- On-shell Lie point symmetries are closed under real scalar multiplication. -/
lemma IsSystemPde2SymmetryOn.smul {Ω : Set ((Fin p → ℝ) × (Fin q → ℝ))}
    {X : SystemPdeVectorField p q} {Δ : SystemJet2 p q → (Fin s → ℝ)}
    (hX : IsSystemPde2SymmetryOn Ω X Δ) (c : ℝ) :
    IsSystemPde2SymmetryOn Ω (c • X) Δ := fun w hw z hΩ hΔ a ↦ by
  simp only [SystemPdeVectorField.prolong2Action_smul_left, hX w hw z hΩ hΔ a, mul_zero]

/-- On-shell Lie point symmetries are closed under negation. -/
lemma IsSystemPde2SymmetryOn.neg {Ω : Set ((Fin p → ℝ) × (Fin q → ℝ))}
    {X : SystemPdeVectorField p q} {Δ : SystemJet2 p q → (Fin s → ℝ)}
    (hX : IsSystemPde2SymmetryOn Ω X Δ) :
    IsSystemPde2SymmetryOn Ω (-X) Δ := by simpa using hX.smul (-1 : ℝ)

/-- Smooth on-shell Lie point symmetries are closed under addition. -/
theorem IsSystemPde2SymmetryOn.add {Ω : Set ((Fin p → ℝ) × (Fin q → ℝ))}
    {X Y : SystemPdeVectorField p q} {Δ : SystemJet2 p q → (Fin s → ℝ)}
    (hX : IsSystemPde2SymmetryOn Ω X Δ) (hY : IsSystemPde2SymmetryOn Ω Y Δ)
    (hXs : X.IsSmooth) (hYs : Y.IsSmooth) :
    IsSystemPde2SymmetryOn Ω (X + Y) Δ := fun w hw z hΩ hΔ a ↦ by
  rw [hXs.prolong2Action_add_left hYs, hX w hw z hΩ hΔ a, hY w hw z hΩ hΔ a, add_zero]

/-- Smooth on-shell Lie point symmetries are closed under subtraction. -/
theorem IsSystemPde2SymmetryOn.sub {Ω : Set ((Fin p → ℝ) × (Fin q → ℝ))}
    {X Y : SystemPdeVectorField p q} {Δ : SystemJet2 p q → (Fin s → ℝ)}
    (hX : IsSystemPde2SymmetryOn Ω X Δ) (hY : IsSystemPde2SymmetryOn Ω Y Δ)
    (hXs : X.IsSmooth) (hYs : Y.IsSmooth) :
    IsSystemPde2SymmetryOn Ω (X - Y) Δ := by
  rw [sub_eq_add_neg]; exact hX.add hY.neg hXs hYs.neg

/-- Smooth on-shell Lie point symmetries are closed under finite sums. -/
theorem isSystemPde2SymmetryOn_sum {ι : Type*} (Ω : Set ((Fin p → ℝ) × (Fin q → ℝ)))
    (t : Finset ι) (f : ι → SystemPdeVectorField p q) {Δ : SystemJet2 p q → (Fin s → ℝ)}
    (hf : ∀ b ∈ t, IsSystemPde2SymmetryOn Ω (f b) Δ)
    (hs : ∀ b ∈ t, (f b).IsSmooth) :
    IsSystemPde2SymmetryOn Ω (∑ b ∈ t, f b) Δ := fun w hw z hΩ hΔ a ↦ by
  rw [SystemPdeVectorField.prolong2Action_sum_left t f hs]
  exact Finset.sum_eq_zero fun b hb ↦ hf b hb w hw z hΩ hΔ a

/-- `ℝ`-submodule of bundled smooth point symmetries of a second-order PDE system `Δ = 0` on `Ω`.
-/
def smoothSystemSymmetrySubmodule (Ω : Set ((Fin p → ℝ) × (Fin q → ℝ)))
    (Δ : SystemJet2 p q → (Fin s → ℝ)) :
    Submodule ℝ (SmoothSystemPdeVectorField p q) where
  carrier := {X | IsSystemPde2SymmetryOn Ω X.toVectorField Δ}
  zero_mem' := isSystemPde2SymmetryOn_zero Ω Δ
  add_mem' {X Y} hX hY := hX.add hY X.isSmooth Y.isSmooth
  smul_mem' c {_} hX := hX.smul c

/-- Membership in `smoothSystemSymmetrySubmodule` is `IsSystemPde2SymmetryOn` on the underlying
point vector field. -/
@[simp] lemma mem_smoothSystemSymmetrySubmodule (Ω : Set ((Fin p → ℝ) × (Fin q → ℝ)))
    (Δ : SystemJet2 p q → (Fin s → ℝ)) (X : SmoothSystemPdeVectorField p q) :
    X ∈ smoothSystemSymmetrySubmodule Ω Δ ↔
      IsSystemPde2SymmetryOn Ω X.toVectorField Δ := by rfl

end SystemPdeSymmetry

/-! ### 4. Benchmark witnesses on the coupled linear heat-source PDE system -/
section CoupledHeatSourceWitnesses

/-- The `(1+1)`-dimensional coupled heat-source PDE system `u_t - u_{xx} = 0`,
`v_t - v_{xx} - u = 0` on `SystemJet2 2 2`, with `z 0 = x`, `z 1 = t`, `w 0 = u`, and `w 1 = v`. -/
def coupledHeatSourcePde (J : SystemJet2 2 2) : Fin 2 → ℝ :=
  fun a ↦ if a = 0 then J.2.2.1 0 1 - J.2.2.2 0 0 0 else J.2.2.1 1 1 - J.2.2.2 1 0 0 - J.2.1 0

/-- Definitional unfolding of `coupledHeatSourcePde`. -/
lemma coupledHeatSourcePde_def (J : SystemJet2 2 2) :
    coupledHeatSourcePde J = fun a ↦
      if a = 0 then J.2.2.1 0 1 - J.2.2.2 0 0 0 else J.2.2.1 1 1 - J.2.2.2 1 0 0 - J.2.1 0 := by
  rfl

/-- First equation `u_t - u_{xx}` of `coupledHeatSourcePde`. -/
@[simp] lemma coupledHeatSourcePde_zero_apply (J : SystemJet2 2 2) :
    coupledHeatSourcePde J 0 = J.2.2.1 0 1 - J.2.2.2 0 0 0 := by rfl

/-- Second equation `v_t - v_{xx} - u` of `coupledHeatSourcePde`. -/
@[simp] lemma coupledHeatSourcePde_one_apply (J : SystemJet2 2 2) :
    coupledHeatSourcePde J 1 = J.2.2.1 1 1 - J.2.2.2 1 0 0 - J.2.1 0 := by rfl

private noncomputable def coupledHeatCLM0 : SystemJet2 2 2 →L[ℝ] ℝ :=
  (sj1W1Entry 0 1).comp (sj2ToSj1 2 2) - sj2W2Entry 0 0 0

private noncomputable def coupledHeatCLM1 : SystemJet2 2 2 →L[ℝ] ℝ :=
  (sj1W1Entry 1 1).comp (sj2ToSj1 2 2) - sj2W2Entry 1 0 0 - sj2W0Coord 0

private lemma prolong2Action_coupledHeat_zero (X : SystemPdeVectorField 2 2) (J : SystemJet2 2 2) :
    X.prolong2Action (fun K ↦ coupledHeatSourcePde K 0) J =
      X.prolong1 J.1 J.2.1 J.2.2.1 0 1 - X.prolong2 J.1 J.2.1 J.2.2.1 J.2.2.2 0 0 0 := by
  have hf : HasFDerivAt (fun K ↦ coupledHeatSourcePde K 0) coupledHeatCLM0 J :=
    coupledHeatCLM0.hasFDerivAt
  rw [SystemPdeVectorField.prolong2Action_def, hf.fderiv]
  simp [coupledHeatCLM0]

private lemma prolong2Action_coupledHeat_one (X : SystemPdeVectorField 2 2) (J : SystemJet2 2 2) :
    X.prolong2Action (fun K ↦ coupledHeatSourcePde K 1) J =
      X.prolong1 J.1 J.2.1 J.2.2.1 1 1 - X.prolong2 J.1 J.2.1 J.2.2.1 J.2.2.2 1 0 0 -
        X.eta J.1 J.2.1 0 := by
  have hf : HasFDerivAt (fun K ↦ coupledHeatSourcePde K 1) coupledHeatCLM1 J :=
    coupledHeatCLM1.hasFDerivAt
  rw [SystemPdeVectorField.prolong2Action_def, hf.fderiv]
  simp [coupledHeatCLM1]

/-- Positive witness: every independent translation `indepTrans 2 i` (`∂_x` and `∂_t`) is an
on-shell Lie point symmetry of `coupledHeatSourcePde`. -/
theorem isSystemPde2SymmetryOn_indepTrans_coupledHeatSource (i : Fin 2) :
    IsSystemPde2SymmetryOn (Set.univ : Set ((Fin 2 → ℝ) × (Fin 2 → ℝ)))
      (SystemPdeVectorField.indepTrans 2 i) coupledHeatSourcePde := by
  intro w _ z _ _ a
  match a with
  | 0 => rw [prolong2Action_coupledHeat_zero]; simp
  | 1 => rw [prolong2Action_coupledHeat_one]; simp

/-- Positive witness: diagonal amplitude scaling `u ∂_u + v ∂_v = depScale 2 0 + depScale 2 1`
is an on-shell Lie point symmetry of `coupledHeatSourcePde`. -/
theorem isSystemPde2SymmetryOn_diagScale_coupledHeatSource :
    IsSystemPde2SymmetryOn (Set.univ : Set ((Fin 2 → ℝ) × (Fin 2 → ℝ)))
      (SystemPdeVectorField.depScale 2 (0 : Fin 2) + SystemPdeVectorField.depScale 2 (1 : Fin 2))
      coupledHeatSourcePde := by
  intro w _ z _ hΔ a
  have hs0 := SystemPdeVectorField.isSmooth_depScale (p := 2) (0 : Fin 2)
  have hs1 := SystemPdeVectorField.isSmooth_depScale (p := 2) (1 : Fin 2)
  match a with
  | 0 =>
    rw [hs0.prolong2Action_add_left hs1, prolong2Action_coupledHeat_zero,
      prolong2Action_coupledHeat_zero]
    have h0 := congrFun hΔ 0
    simpa using h0
  | 1 =>
    rw [hs0.prolong2Action_add_left hs1, prolong2Action_coupledHeat_one,
      prolong2Action_coupledHeat_one]
    have h1 : (sysJet2Ext w z).2.2.1 1 1 - (sysJet2Ext w z).2.2.2 1 0 0 -
        (sysJet2Ext w z).2.1 0 = 0 := by simpa using congrFun hΔ 1
    have hpi : (Pi.single (1 : Fin 2) (1 : ℝ) : Fin 2 → ℝ) 0 = 0 := by simp
    simp only [SystemPdeVectorField.prolong1_depScale, SystemPdeVectorField.prolong2_depScale,
      SystemPdeVectorField.depScale_eta, Fin.isValue, one_ne_zero, ↓reduceIte, Pi.smul_apply,
      Pi.single_eq_same, smul_eq_mul, mul_one, hpi, mul_zero, sub_zero, zero_sub]
    rw [← h1]; ring

/-- Negative witness: uncoupled scaling `u ∂_u = depScale 2 0` breaks the coupling term `-u` in
`v_t - v_{xx} - u = 0` and is NOT an on-shell Lie point symmetry of `coupledHeatSourcePde`. -/
theorem not_isSystemPde2SymmetryOn_depScale_zero_coupledHeatSource :
    ¬ IsSystemPde2SymmetryOn (Set.univ : Set ((Fin 2 → ℝ) × (Fin 2 → ℝ)))
      (SystemPdeVectorField.depScale 2 (0 : Fin 2)) coupledHeatSourcePde := by
  rw [isSystemPde2SymmetryOn_iff_symmSysJet2]
  intro h
  let w₀ : Fin 2 → ℝ := fun α ↦ if α = 0 then 1 else 0
  let w₁ : Fin 2 → Fin 2 → ℝ := fun α i ↦ if α = 1 ∧ i = 1 then 1 else 0
  have hsym : IsSymmSysJet2 (0 : Fin 2 → Fin 2 → Fin 2 → ℝ) := isSymmSysJet2_iff.mpr fun _ _ _ ↦ rfl
  have hΔ : coupledHeatSourcePde (0, w₀, w₁, 0) = 0 := by
    funext a; fin_cases a <;> simp [w₀, w₁]
  have h1 := h 0 w₀ w₁ 0 (Set.mem_univ _) hsym hΔ 1
  rw [prolong2Action_coupledHeat_one] at h1
  simp [w₀, w₁] at h1

end CoupledHeatSourceWitnesses

end Manifold
