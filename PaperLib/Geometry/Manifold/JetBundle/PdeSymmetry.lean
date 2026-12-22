module

public import PaperLib.Geometry.Manifold.JetBundle.PdeVectorField

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic.Ring

/-!
# Third-Order Scalar PDE Prolongations and On-Shell Symmetry Criteria

Olver total derivatives `pdeTotalDeriv1`, `pdeTotalDeriv2`, `pdeTotalDeriv3`, third-order
prolongation coefficients `ScalarPdeVectorField.prolong1`, `prolong2`, `prolong3`, the prolonged
action `prolong3Action`, projectable simplifications, the on-shell symmetry predicate
`IsScalarPde3SymmetryOn`, its equivalence with vanishing on symmetric algebraic 3-jets
`isScalarPde3SymmetryOn_iff_symmJet3`, linear closure under smooth combinations, and benchmark
witnesses on the `(1+1)`-dimensional Airy equation `airyPde`.

## Main declarations

- `pdeTotalDeriv1`, `pdeTotalDeriv2`, `pdeTotalDeriv3`, `pdeTotalDeriv1_eq_coord`,
  `pdeTotalDeriv2_eq_coord`, `pdeTotalDeriv3_eq_coord`, `spatialPartial_comp_base`,
  `spatialPartial_comp_jet1Ext`, `spatialPartial_comp_jet2Ext`, `contDiff_pdeTotalDeriv1`,
  `contDiff_pdeTotalDeriv2`, `contDiff_pdeTotalDeriv3`.
- `ScalarPdeVectorField.prolong1`, `ScalarPdeVectorField.prolong2`,
  `ScalarPdeVectorField.prolong3`, `ScalarPdeVectorField.prolong3Action`,
  `ScalarPdeVectorField.prolong1_eq_coord`,
  `ScalarPdeVectorField.IsSmooth.prolong2_eq_totalDeriv`,
  `ScalarPdeVectorField.IsSmooth.prolong3_eq_totalDeriv`,
  `ScalarPdeVectorField.prolong1_of_projectable`,
  `ScalarPdeVectorField.prolong2_of_projectable`,
  `ScalarPdeVectorField.prolong3_of_projectable`.
- `IsScalarPde3SymmetryOn`, `isScalarPde3SymmetryOn_iff_symmJet3`, `IsScalarPde3SymmetryOn.add`,
  `IsScalarPde3SymmetryOn.smul`, `isScalarPde3SymmetryOn_sum`.
- `airyPde`, `isScalarPde3SymmetryOn_coordTrans_airy`,
  `isScalarPde3SymmetryOn_fieldScale_airy`, `not_isScalarPde3SymmetryOn_timeSq_airy`.

## References

* Andronikos Paliathanasis, *Lie symmetry analysis and similarity solutions for the Camassa-Choi
  equations*, arXiv:2101.11843 (2021) (source licensed under CC BY 4.0).
-/

public section

open Filter Topology
open ContinuousLinearMap (comp_apply proj_apply coe_fst' coe_snd')
open scoped ContDiff

namespace Manifold

section JetProjMaps
open ContinuousLinearMap (fst snd proj)

private abbrev j1Base (p : ℕ) : ((Fin p → ℝ) × ℝ × (Fin p → ℝ)) →L[ℝ] ((Fin p → ℝ) × ℝ) :=
  (fst ℝ (Fin p → ℝ) _).prod ((fst ℝ ℝ _).comp (snd ℝ (Fin p → ℝ) _))

private abbrev j1U1 (p : ℕ) : ((Fin p → ℝ) × ℝ × (Fin p → ℝ)) →L[ℝ] (Fin p → ℝ) :=
  (snd ℝ ℝ _).comp (snd ℝ (Fin p → ℝ) _)

private abbrev j1U1Coord {p : ℕ} (i : Fin p) : ((Fin p → ℝ) × ℝ × (Fin p → ℝ)) →L[ℝ] ℝ :=
  (proj (R := ℝ) (φ := fun _ : Fin p ↦ ℝ) i).comp (j1U1 p)

private abbrev j2ToJ1 (p : ℕ) :
    ((Fin p → ℝ) × ℝ × (Fin p → ℝ) × (Fin p → Fin p → ℝ)) →L[ℝ]
      ((Fin p → ℝ) × ℝ × (Fin p → ℝ)) :=
  (fst ℝ (Fin p → ℝ) _).prod (((fst ℝ ℝ _).comp (snd ℝ (Fin p → ℝ) _)).prod
    (((fst ℝ (Fin p → ℝ) _).comp (snd ℝ ℝ _)).comp (snd ℝ (Fin p → ℝ) _)))

private abbrev j2U2 (p : ℕ) :
    ((Fin p → ℝ) × ℝ × (Fin p → ℝ) × (Fin p → Fin p → ℝ)) →L[ℝ] (Fin p → Fin p → ℝ) :=
  ((snd ℝ (Fin p → ℝ) _).comp (snd ℝ ℝ _)).comp (snd ℝ (Fin p → ℝ) _)

private abbrev j2U2Row {p : ℕ} (i : Fin p) :
    ((Fin p → ℝ) × ℝ × (Fin p → ℝ) × (Fin p → Fin p → ℝ)) →L[ℝ] (Fin p → ℝ) :=
  (proj (R := ℝ) (φ := fun _ : Fin p ↦ Fin p → ℝ) i).comp (j2U2 p)

private abbrev j2U2Entry {p : ℕ} (i j : Fin p) :
    ((Fin p → ℝ) × ℝ × (Fin p → ℝ) × (Fin p → Fin p → ℝ)) →L[ℝ] ℝ :=
  (proj (R := ℝ) (φ := fun _ : Fin p ↦ ℝ) j).comp (j2U2Row i)

private abbrev j3ToJ2 (p : ℕ) :
    ((Fin p → ℝ) × ℝ × (Fin p → ℝ) × (Fin p → Fin p → ℝ) × (Fin p → Fin p → Fin p → ℝ)) →L[ℝ]
      ((Fin p → ℝ) × ℝ × (Fin p → ℝ) × (Fin p → Fin p → ℝ)) :=
  (fst ℝ (Fin p → ℝ) _).prod (((fst ℝ ℝ _).comp (snd ℝ (Fin p → ℝ) _)).prod
    (((fst ℝ (Fin p → ℝ) _).comp (snd ℝ ℝ _)).comp (snd ℝ (Fin p → ℝ) _) |>.prod
      ((((fst ℝ (Fin p → Fin p → ℝ) _).comp
        ((snd ℝ (Fin p → ℝ) _).comp (snd ℝ ℝ _))).comp (snd ℝ (Fin p → ℝ) _)))))

private abbrev j3U3 (p : ℕ) :
    ((Fin p → ℝ) × ℝ × (Fin p → ℝ) × (Fin p → Fin p → ℝ) × (Fin p → Fin p → Fin p → ℝ)) →L[ℝ]
      (Fin p → Fin p → Fin p → ℝ) :=
  (((snd ℝ (Fin p → Fin p → ℝ) _).comp
    ((snd ℝ (Fin p → ℝ) _).comp (snd ℝ ℝ _))).comp (snd ℝ (Fin p → ℝ) _))

private abbrev j3U3Slice {p : ℕ} (i : Fin p) :
    ((Fin p → ℝ) × ℝ × (Fin p → ℝ) × (Fin p → Fin p → ℝ) × (Fin p → Fin p → Fin p → ℝ)) →L[ℝ]
      (Fin p → Fin p → ℝ) :=
  (proj (R := ℝ) (φ := fun _ : Fin p ↦ Fin p → Fin p → ℝ) i).comp (j3U3 p)

private abbrev j3U3Entry {p : ℕ} (i j k : Fin p) :
    ((Fin p → ℝ) × ℝ × (Fin p → ℝ) × (Fin p → Fin p → ℝ) × (Fin p → Fin p → Fin p → ℝ)) →L[ℝ]
      ℝ :=
  (proj (R := ℝ) (φ := fun _ : Fin p ↦ ℝ) k).comp
    ((proj (R := ℝ) (φ := fun _ : Fin p ↦ Fin p → ℝ) j).comp (j3U3Slice i))

end JetProjMaps

/-! ### 1. Total derivatives on scalar jets -/
section PdeTotalDerivs
variable {p : ℕ}

/-- First-order total derivative `D_i^{(1)} A(z, u, u₁) = dA_{(z, u)}(e_i, u₁(i))`. -/
noncomputable def pdeTotalDeriv1 (i : Fin p) (A : (Fin p → ℝ) × ℝ → ℝ)
    (z : Fin p → ℝ) (u : ℝ) (u₁ : Fin p → ℝ) : ℝ :=
  fderiv ℝ A (z, u) (Pi.single i 1, u₁ i)

/-- Second-order total derivative `D_i^{(2)} B(z, u, u₁, u₂) = dB_{(z, u, u₁)}(e_i, u₁(i), u₂(i))`.
-/
noncomputable def pdeTotalDeriv2 (i : Fin p) (B : ScalarJet1 p → ℝ)
    (z : Fin p → ℝ) (u : ℝ) (u₁ : Fin p → ℝ) (u₂ : Fin p → Fin p → ℝ) : ℝ :=
  fderiv ℝ B (z, u, u₁) (Pi.single i 1, u₁ i, u₂ i)

/-- Third-order total derivative
`D_i^{(3)} C(z, u, u₁, u₂, u₃) = dC_{(z, u, u₁, u₂)}(e_i, u₁(i), u₂(i), u₃(i))`. -/
noncomputable def pdeTotalDeriv3 (i : Fin p) (C : ScalarJet2 p → ℝ)
    (z : Fin p → ℝ) (u : ℝ) (u₁ : Fin p → ℝ) (u₂ : Fin p → Fin p → ℝ)
    (u₃ : Fin p → Fin p → Fin p → ℝ) : ℝ :=
  fderiv ℝ C (z, u, u₁, u₂) (Pi.single i 1, u₁ i, u₂ i, u₃ i)

section TotalBasicSimp
variable (i : Fin p) (c : ℝ) (A : (Fin p → ℝ) × ℝ → ℝ) (B : ScalarJet1 p → ℝ)
  (C : ScalarJet2 p → ℝ) (z : Fin p → ℝ) (u : ℝ) (u₁ : Fin p → ℝ)
  (u₂ : Fin p → Fin p → ℝ) (u₃ : Fin p → Fin p → Fin p → ℝ)
lemma pdeTotalDeriv1_def :
    pdeTotalDeriv1 i A z u u₁ = fderiv ℝ A (z, u) (Pi.single i 1, u₁ i) := by rfl

lemma pdeTotalDeriv2_def :
    pdeTotalDeriv2 i B z u u₁ u₂ = fderiv ℝ B (z, u, u₁) (Pi.single i 1, u₁ i, u₂ i) := by rfl

lemma pdeTotalDeriv3_def :
    pdeTotalDeriv3 i C z u u₁ u₂ u₃ =
      fderiv ℝ C (z, u, u₁, u₂) (Pi.single i 1, u₁ i, u₂ i, u₃ i) := by rfl

@[simp] lemma pdeTotalDeriv1_zero :
    pdeTotalDeriv1 i (0 : (Fin p → ℝ) × ℝ → ℝ) z u u₁ = 0 := by simp [pdeTotalDeriv1_def]

@[simp] lemma pdeTotalDeriv1_const :
    pdeTotalDeriv1 i (fun _ : (Fin p → ℝ) × ℝ ↦ c) z u u₁ = 0 := by simp [pdeTotalDeriv1_def]

@[simp] lemma pdeTotalDeriv1_neg :
    pdeTotalDeriv1 i (fun q ↦ -A q) z u u₁ = -pdeTotalDeriv1 i A z u u₁ := by
  simp [pdeTotalDeriv1_def]

@[simp] lemma pdeTotalDeriv1_smul :
    pdeTotalDeriv1 i (fun q ↦ c * A q) z u u₁ = c * pdeTotalDeriv1 i A z u u₁ := by
  simp only [pdeTotalDeriv1_def, fderiv_const_mul_uncond, smul_apply, smul_eq_mul]

@[simp] lemma pdeTotalDeriv2_zero :
    pdeTotalDeriv2 i (0 : ScalarJet1 p → ℝ) z u u₁ u₂ = 0 := by simp [pdeTotalDeriv2_def]

@[simp] lemma pdeTotalDeriv2_const :
    pdeTotalDeriv2 i (fun _ : ScalarJet1 p ↦ c) z u u₁ u₂ = 0 := by simp [pdeTotalDeriv2_def]

@[simp] lemma pdeTotalDeriv2_neg :
    pdeTotalDeriv2 i (fun q ↦ -B q) z u u₁ u₂ = -pdeTotalDeriv2 i B z u u₁ u₂ := by
  simp [pdeTotalDeriv2_def]

@[simp] lemma pdeTotalDeriv2_smul :
    pdeTotalDeriv2 i (fun q ↦ c * B q) z u u₁ u₂ = c * pdeTotalDeriv2 i B z u u₁ u₂ := by
  simp only [pdeTotalDeriv2_def, fderiv_const_mul_uncond, smul_apply, smul_eq_mul]

@[simp] lemma pdeTotalDeriv3_zero :
    pdeTotalDeriv3 i (0 : ScalarJet2 p → ℝ) z u u₁ u₂ u₃ = 0 := by simp [pdeTotalDeriv3_def]

@[simp] lemma pdeTotalDeriv3_const :
    pdeTotalDeriv3 i (fun _ : ScalarJet2 p ↦ c) z u u₁ u₂ u₃ = 0 := by simp [pdeTotalDeriv3_def]

@[simp] lemma pdeTotalDeriv3_neg :
    pdeTotalDeriv3 i (fun q ↦ -C q) z u u₁ u₂ u₃ = -pdeTotalDeriv3 i C z u u₁ u₂ u₃ := by
  simp [pdeTotalDeriv3_def]

@[simp] lemma pdeTotalDeriv3_smul :
    pdeTotalDeriv3 i (fun q ↦ c * C q) z u u₁ u₂ u₃ = c * pdeTotalDeriv3 i C z u u₁ u₂ u₃ := by
  simp only [pdeTotalDeriv3_def, fderiv_const_mul_uncond, smul_apply, smul_eq_mul]
end TotalBasicSimp

variable {A A₁ A₂ : (Fin p → ℝ) × ℝ → ℝ} {B B₁ B₂ : ScalarJet1 p → ℝ}
  {C C₁ C₂ : ScalarJet2 p → ℝ} {z : Fin p → ℝ} {u : ℝ} {u₁ : Fin p → ℝ}
  {u₂ : Fin p → Fin p → ℝ} {u₃ : Fin p → Fin p → Fin p → ℝ}

lemma pdeTotalDeriv1_add (i : Fin p) (h₁ : DifferentiableAt ℝ A₁ (z, u))
    (h₂ : DifferentiableAt ℝ A₂ (z, u)) :
    pdeTotalDeriv1 i (fun q ↦ A₁ q + A₂ q) z u u₁ =
      pdeTotalDeriv1 i A₁ z u u₁ + pdeTotalDeriv1 i A₂ z u u₁ := by
  rw [pdeTotalDeriv1_def, fderiv_fun_add h₁ h₂, add_apply]; rfl

lemma pdeTotalDeriv1_sum {ι : Type*} (i : Fin p) (t : Finset ι)
    (F : ι → (Fin p → ℝ) × ℝ → ℝ) (hF : ∀ a ∈ t, DifferentiableAt ℝ (F a) (z, u)) :
    pdeTotalDeriv1 i (fun q ↦ ∑ a ∈ t, F a q) z u u₁ =
      ∑ a ∈ t, pdeTotalDeriv1 i (F a) z u u₁ := by
  rw [pdeTotalDeriv1_def, fderiv_fun_sum hF, sum_apply]; rfl

lemma pdeTotalDeriv2_add (i : Fin p) (h₁ : DifferentiableAt ℝ B₁ (z, u, u₁))
    (h₂ : DifferentiableAt ℝ B₂ (z, u, u₁)) :
    pdeTotalDeriv2 i (fun q ↦ B₁ q + B₂ q) z u u₁ u₂ =
      pdeTotalDeriv2 i B₁ z u u₁ u₂ + pdeTotalDeriv2 i B₂ z u u₁ u₂ := by
  rw [pdeTotalDeriv2_def, fderiv_fun_add h₁ h₂, add_apply]; rfl

lemma pdeTotalDeriv2_sub (i : Fin p) (h₁ : DifferentiableAt ℝ B₁ (z, u, u₁))
    (h₂ : DifferentiableAt ℝ B₂ (z, u, u₁)) :
    pdeTotalDeriv2 i (fun q ↦ B₁ q - B₂ q) z u u₁ u₂ =
      pdeTotalDeriv2 i B₁ z u u₁ u₂ - pdeTotalDeriv2 i B₂ z u u₁ u₂ := by
  rw [pdeTotalDeriv2_def, fderiv_fun_sub h₁ h₂, sub_apply]; rfl

lemma pdeTotalDeriv2_sum {ι : Type*} (i : Fin p) (t : Finset ι) (F : ι → ScalarJet1 p → ℝ)
    (hF : ∀ a ∈ t, DifferentiableAt ℝ (F a) (z, u, u₁)) :
    pdeTotalDeriv2 i (fun q ↦ ∑ a ∈ t, F a q) z u u₁ u₂ =
      ∑ a ∈ t, pdeTotalDeriv2 i (F a) z u u₁ u₂ := by
  rw [pdeTotalDeriv2_def, fderiv_fun_sum hF, sum_apply]; rfl

lemma pdeTotalDeriv3_add (i : Fin p) (h₁ : DifferentiableAt ℝ C₁ (z, u, u₁, u₂))
    (h₂ : DifferentiableAt ℝ C₂ (z, u, u₁, u₂)) :
    pdeTotalDeriv3 i (fun q ↦ C₁ q + C₂ q) z u u₁ u₂ u₃ =
      pdeTotalDeriv3 i C₁ z u u₁ u₂ u₃ + pdeTotalDeriv3 i C₂ z u u₁ u₂ u₃ := by
  rw [pdeTotalDeriv3_def, fderiv_fun_add h₁ h₂, add_apply]; rfl

lemma pdeTotalDeriv3_sub (i : Fin p) (h₁ : DifferentiableAt ℝ C₁ (z, u, u₁, u₂))
    (h₂ : DifferentiableAt ℝ C₂ (z, u, u₁, u₂)) :
    pdeTotalDeriv3 i (fun q ↦ C₁ q - C₂ q) z u u₁ u₂ u₃ =
      pdeTotalDeriv3 i C₁ z u u₁ u₂ u₃ - pdeTotalDeriv3 i C₂ z u u₁ u₂ u₃ := by
  rw [pdeTotalDeriv3_def, fderiv_fun_sub h₁ h₂, sub_apply]; rfl

lemma pdeTotalDeriv3_sum {ι : Type*} (i : Fin p) (t : Finset ι) (F : ι → ScalarJet2 p → ℝ)
    (hF : ∀ a ∈ t, DifferentiableAt ℝ (F a) (z, u, u₁, u₂)) :
    pdeTotalDeriv3 i (fun q ↦ ∑ a ∈ t, F a q) z u u₁ u₂ u₃ =
      ∑ a ∈ t, pdeTotalDeriv3 i (F a) z u u₁ u₂ u₃ := by
  rw [pdeTotalDeriv3_def, fderiv_fun_sum hF, sum_apply]; rfl

/-- Coordinate expansion `D_i^{(1)} A = ∂_{z^i} A + u₁(i) ∂_u A`. -/
theorem pdeTotalDeriv1_eq_coord (i : Fin p) (hA : DifferentiableAt ℝ A (z, u)) :
    pdeTotalDeriv1 i A z u u₁ = indepPartial i A z u + u₁ i * depPartial A z u := by
  rw [pdeTotalDeriv1_def, fderiv_eq_indep_dep_sum hA]; simp [Pi.single_apply, mul_comm]

/-- Coordinate expansion of `pdeTotalDeriv2` along `(z, u, u₁)` axes. -/
theorem pdeTotalDeriv2_eq_coord (i : Fin p) :
    pdeTotalDeriv2 i B z u u₁ u₂ =
      fderiv ℝ B (z, u, u₁) (Pi.single i 1, 0, 0) +
        u₁ i * fderiv ℝ B (z, u, u₁) (0, 1, 0) +
        ∑ m : Fin p, u₂ i m * fderiv ℝ B (z, u, u₁) (0, 0, Pi.single m 1) := by
  have hdec : (Pi.single i (1 : ℝ), u₁ i, u₂ i) =
      ((Pi.single i (1 : ℝ), (0 : ℝ), (0 : Fin p → ℝ)) +
        u₁ i • ((0 : Fin p → ℝ), (1 : ℝ), (0 : Fin p → ℝ))) +
        ∑ m : Fin p, u₂ i m • ((0 : Fin p → ℝ), (0 : ℝ), Pi.single m (1 : ℝ)) := by
    conv_lhs => rw [decomp_fin_pi (u₂ i)]
    ext m <;> simp [Prod.fst_sum, Prod.snd_sum]
  rw [pdeTotalDeriv2_def, hdec, map_add, map_add, map_smul, map_sum]
  simp only [map_smul, smul_eq_mul]

/-- Coordinate expansion of `pdeTotalDeriv3` along `(z, u, u₁, u₂)` axes. -/
theorem pdeTotalDeriv3_eq_coord (i : Fin p) :
    pdeTotalDeriv3 i C z u u₁ u₂ u₃ =
      fderiv ℝ C (z, u, u₁, u₂) (Pi.single i 1, 0, 0, 0) +
        u₁ i * fderiv ℝ C (z, u, u₁, u₂) (0, 1, 0, 0) +
        (∑ m : Fin p, u₂ i m * fderiv ℝ C (z, u, u₁, u₂) (0, 0, Pi.single m 1, 0)) +
        ∑ m : Fin p, ∑ n : Fin p, u₃ i m n *
          fderiv ℝ C (z, u, u₁, u₂) (0, 0, 0, Pi.single m (Pi.single n 1)) := by
  have hdec : (Pi.single i (1 : ℝ), u₁ i, u₂ i, u₃ i) =
      ((Pi.single i (1 : ℝ), (0 : ℝ), (0 : Fin p → ℝ), (0 : Fin p → Fin p → ℝ)) +
        u₁ i • ((0 : Fin p → ℝ), (1 : ℝ), (0 : Fin p → ℝ), (0 : Fin p → Fin p → ℝ))) +
        (∑ m : Fin p, u₂ i m •
          ((0 : Fin p → ℝ), (0 : ℝ), Pi.single m (1 : ℝ), (0 : Fin p → Fin p → ℝ))) +
        ∑ m : Fin p, ∑ n : Fin p, u₃ i m n •
          ((0 : Fin p → ℝ), (0 : ℝ), (0 : Fin p → ℝ),
            (Pi.single m (Pi.single n (1 : ℝ) : Fin p → ℝ) : Fin p → Fin p → ℝ)) := by
    conv_lhs => rw [decomp_fin_pi (u₂ i), decomp_fin_pi2 (u₃ i)]
    ext a b <;> simp [Prod.fst_sum, Prod.snd_sum]
  rw [pdeTotalDeriv3_def, hdec, map_add, map_add, map_add, map_smul, map_sum, map_sum]
  simp only [map_sum, map_smul, smul_eq_mul]

@[simp] lemma pdeTotalDeriv1_fst_only (i : Fin p) {f : (Fin p → ℝ) → ℝ}
    (hf : DifferentiableAt ℝ f z) :
    pdeTotalDeriv1 i (fun q : (Fin p → ℝ) × ℝ ↦ f q.1) z u u₁ = spatialPartial i f z := by
  have hc : HasFDerivAt (fun q : (Fin p → ℝ) × ℝ ↦ f q.1)
      ((fderiv ℝ f z).comp (ContinuousLinearMap.fst ℝ (Fin p → ℝ) ℝ)) (z, u) :=
    hf.hasFDerivAt.comp (z, u) (ContinuousLinearMap.fst ℝ (Fin p → ℝ) ℝ).hasFDerivAt
  rw [pdeTotalDeriv1_def, hc.fderiv, comp_apply, coe_fst', spatialPartial_eq_fderiv i hf]

@[simp] lemma pdeTotalDeriv2_fst_only (i : Fin p) {f : (Fin p → ℝ) → ℝ}
    (hf : DifferentiableAt ℝ f z) :
    pdeTotalDeriv2 i (fun q : ScalarJet1 p ↦ f q.1) z u u₁ u₂ = spatialPartial i f z := by
  have hc : HasFDerivAt (fun q : ScalarJet1 p ↦ f q.1)
      ((fderiv ℝ f z).comp (ContinuousLinearMap.fst ℝ (Fin p → ℝ) (ℝ × (Fin p → ℝ))))
      (z, u, u₁) :=
    hf.hasFDerivAt.comp (z, u, u₁)
      (ContinuousLinearMap.fst ℝ (Fin p → ℝ) (ℝ × (Fin p → ℝ))).hasFDerivAt
  rw [pdeTotalDeriv2_def, hc.fderiv, comp_apply, coe_fst', spatialPartial_eq_fderiv i hf]

@[simp] lemma pdeTotalDeriv3_fst_only (i : Fin p) {f : (Fin p → ℝ) → ℝ}
    (hf : DifferentiableAt ℝ f z) :
    pdeTotalDeriv3 i (fun q : ScalarJet2 p ↦ f q.1) z u u₁ u₂ u₃ = spatialPartial i f z := by
  have hc : HasFDerivAt (fun q : ScalarJet2 p ↦ f q.1)
      ((fderiv ℝ f z).comp
        (ContinuousLinearMap.fst ℝ (Fin p → ℝ) (ℝ × (Fin p → ℝ) × (Fin p → Fin p → ℝ))))
      (z, u, u₁, u₂) :=
    hf.hasFDerivAt.comp (z, u, u₁, u₂)
      (ContinuousLinearMap.fst ℝ (Fin p → ℝ)
        (ℝ × (Fin p → ℝ) × (Fin p → Fin p → ℝ))).hasFDerivAt
  rw [pdeTotalDeriv3_def, hc.fderiv, comp_apply, coe_fst', spatialPartial_eq_fderiv i hf]

private lemma hasDerivAt_spatialEval {w : (Fin p → ℝ) → ℝ} (hw : DifferentiableAt ℝ w z)
    (i : Fin p) :
    HasDerivAt (fun τ : ℝ ↦ w (z + τ • Pi.single i (1 : ℝ))) (spatialPartial i w z) 0 := by
  rw [spatialPartial_eq_fderiv i hw]
  exact hw.hasFDerivAt.comp_hasDerivAt_of_eq 0 (hasDerivAt_spatialLine i z) (by simp)

/-- Chain rule along a field `w`: `∂_{z^i} A(z, w(z)) = D_i^{(1)} A(z, w(z), ∂w(z))`. -/
theorem spatialPartial_comp_base (i : Fin p) {w : (Fin p → ℝ) → ℝ}
    (hA : DifferentiableAt ℝ A (z, w z)) (hw : DifferentiableAt ℝ w z) :
    spatialPartial i (fun y ↦ A (y, w y)) z =
      pdeTotalDeriv1 i A z (w z) (fun m ↦ spatialPartial m w z) := by
  rw [spatialPartial_def, pdeTotalDeriv1_def]
  exact (hA.hasFDerivAt.comp_hasDerivAt_of_eq 0
    ((hasDerivAt_spatialLine i z).prodMk (hasDerivAt_spatialEval hw i)) (by simp)).deriv

/-- Chain rule along `jet1Ext w`: `∂_{z^i} B(j¹w(z)) = D_i^{(2)} B(j²w(z))`. -/
theorem spatialPartial_comp_jet1Ext (i : Fin p) {w : (Fin p → ℝ) → ℝ}
    (hB : DifferentiableAt ℝ B (jet1Ext w z)) (hw : ContDiffAt ℝ 2 w z) :
    spatialPartial i (fun y ↦ B (jet1Ext w y)) z =
      pdeTotalDeriv2 i B z (w z) (fun m ↦ spatialPartial m w z)
        (fun a b ↦ spatialPartial a (spatialPartial b w) z) := by
  have hdu1 : HasDerivAt (fun τ : ℝ ↦ fun m ↦ spatialPartial m w (z + τ • Pi.single i (1 : ℝ)))
      (fun m ↦ spatialPartial i (spatialPartial m w) z) 0 := by
    rw [hasDerivAt_pi]; intro m
    exact hasDerivAt_spatialEval ((contDiffAt_spatialPartial (n := 1) m hw).differentiableAt
      (by norm_num)) i
  have hl : HasDerivAt (fun τ : ℝ ↦ jet1Ext w (z + τ • Pi.single i (1 : ℝ)))
      (Pi.single i 1, spatialPartial i w z, fun m ↦ spatialPartial i (spatialPartial m w) z) 0 := by
    simpa only [jet1Ext_def] using (hasDerivAt_spatialLine i z).prodMk
      ((hasDerivAt_spatialEval (hw.differentiableAt (by norm_num)) i).prodMk hdu1)
  rw [spatialPartial_def, pdeTotalDeriv2_def, ← jet1Ext_def w z]
  exact (hB.hasFDerivAt.comp_hasDerivAt_of_eq 0 hl (by simp [jet1Ext_def])).deriv

/-- Chain rule along `jet2Ext w`: `∂_{z^i} C(j²w(z)) = D_i^{(3)} C(j³w(z))`. -/
theorem spatialPartial_comp_jet2Ext (i : Fin p) {w : (Fin p → ℝ) → ℝ}
    (hC : DifferentiableAt ℝ C (jet2Ext w z)) (hw : ContDiffAt ℝ 3 w z) :
    spatialPartial i (fun y ↦ C (jet2Ext w y)) z =
      pdeTotalDeriv3 i C z (w z) (fun m ↦ spatialPartial m w z)
        (fun a b ↦ spatialPartial a (spatialPartial b w) z)
        (fun a b c ↦ spatialPartial a (spatialPartial b (spatialPartial c w)) z) := by
  have hw2 : ContDiffAt ℝ 2 w z := hw.of_le (by norm_num)
  have hdu1 : HasDerivAt (fun τ : ℝ ↦ fun m ↦ spatialPartial m w (z + τ • Pi.single i (1 : ℝ)))
      (fun m ↦ spatialPartial i (spatialPartial m w) z) 0 := by
    rw [hasDerivAt_pi]; intro m
    exact hasDerivAt_spatialEval ((contDiffAt_spatialPartial (n := 1) m hw2).differentiableAt
      (by norm_num)) i
  have hdu2 : HasDerivAt
      (fun τ : ℝ ↦ fun a b ↦ spatialPartial a (spatialPartial b w) (z + τ • Pi.single i (1 : ℝ)))
      (fun a b ↦ spatialPartial i (spatialPartial a (spatialPartial b w)) z) 0 := by
    rw [hasDerivAt_pi]; intro a; rw [hasDerivAt_pi]; intro b
    exact hasDerivAt_spatialEval ((contDiffAt_spatialPartial (n := 1) a
      (contDiffAt_spatialPartial (n := 2) b hw)).differentiableAt (by norm_num)) i
  have hl : HasDerivAt (fun τ : ℝ ↦ jet2Ext w (z + τ • Pi.single i (1 : ℝ)))
      (Pi.single i 1, spatialPartial i w z, (fun m ↦ spatialPartial i (spatialPartial m w) z),
        fun a b ↦ spatialPartial i (spatialPartial a (spatialPartial b w)) z) 0 := by
    simpa only [jet2Ext_def] using (hasDerivAt_spatialLine i z).prodMk
      ((hasDerivAt_spatialEval (hw2.differentiableAt (by norm_num)) i).prodMk
        (hdu1.prodMk hdu2))
  rw [spatialPartial_def, pdeTotalDeriv3_def, ← jet2Ext_def w z]
  exact (hC.hasFDerivAt.comp_hasDerivAt_of_eq 0 hl (by simp [jet2Ext_def])).deriv

/-- Smoothness (`C^∞`) of `pdeTotalDeriv1 i A` on `ScalarJet1 p` when `A` is smooth. -/
theorem contDiff_pdeTotalDeriv1 (i : Fin p) (hA : ContDiff ℝ ∞ A) :
    ContDiff ℝ ∞ (fun q : ScalarJet1 p ↦ pdeTotalDeriv1 i A q.1 q.2.1 q.2.2) :=
  ((hA.fderiv_right (by simp)).comp (j1Base p).contDiff).clm_apply
    ((contDiff_const (c := (Pi.single i (1 : ℝ) : Fin p → ℝ))).prodMk (j1U1Coord i).contDiff)

/-- Smoothness (`C^∞`) of `pdeTotalDeriv2 i B` on `ScalarJet2 p` when `B` is smooth. -/
theorem contDiff_pdeTotalDeriv2 (i : Fin p) (hB : ContDiff ℝ ∞ B) :
    ContDiff ℝ ∞ (fun q : ScalarJet2 p ↦ pdeTotalDeriv2 i B q.1 q.2.1 q.2.2.1 q.2.2.2) :=
  ((hB.fderiv_right (by simp)).comp (j2ToJ1 p).contDiff).clm_apply
    ((contDiff_const (c := (Pi.single i (1 : ℝ) : Fin p → ℝ))).prodMk
      (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin p ↦ ℝ) i).comp
        (j1U1 p |>.comp (j2ToJ1 p))).contDiff.prodMk (j2U2Row i).contDiff))

/-- Smoothness (`C^∞`) of `pdeTotalDeriv3 i C` on `ScalarJet3 p` when `C` is smooth. -/
theorem contDiff_pdeTotalDeriv3 (i : Fin p) (hC : ContDiff ℝ ∞ C) :
    ContDiff ℝ ∞ (fun q : ScalarJet3 p ↦
      pdeTotalDeriv3 i C q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2) :=
  ((hC.fderiv_right (by simp)).comp (j3ToJ2 p).contDiff).clm_apply
    ((contDiff_const (c := (Pi.single i (1 : ℝ) : Fin p → ℝ))).prodMk
      (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin p ↦ ℝ) i).comp
        (j1U1 p |>.comp (j2ToJ1 p |>.comp (j3ToJ2 p)))).contDiff.prodMk
        ((j2U2Row i |>.comp (j3ToJ2 p)).contDiff.prodMk (j3U3Slice i).contDiff)))

end PdeTotalDerivs

/-! ### 2. Olver prolongations up to order 3 -/
namespace ScalarPdeVectorField
variable {p : ℕ}

/-- First-order Olver prolongation coefficient
`η^{(1)}_i(z, u, u₁) = D_i^{(1)}(η) - ∑ m, u₁(m) D_i^{(1)}(ξ^m)`. -/
noncomputable def prolong1 (X : ScalarPdeVectorField p)
    (z : Fin p → ℝ) (u : ℝ) (u₁ : Fin p → ℝ) (i : Fin p) : ℝ :=
  pdeTotalDeriv1 i (fun q ↦ X.eta q.1 q.2) z u u₁ -
    ∑ m : Fin p, u₁ m * pdeTotalDeriv1 i (fun q ↦ X.xi q.1 q.2 m) z u u₁

/-- Second-order Olver prolongation coefficient
`η^{(2)}_{i j}(z, u, u₁, u₂) = D_i^{(2)}(η^{(1)}_j) - ∑ m, u₂(m, j) D_i^{(1)}(ξ^m)`. -/
noncomputable def prolong2 (X : ScalarPdeVectorField p)
    (z : Fin p → ℝ) (u : ℝ) (u₁ : Fin p → ℝ) (u₂ : Fin p → Fin p → ℝ) (i j : Fin p) : ℝ :=
  pdeTotalDeriv2 i (fun q ↦ X.prolong1 q.1 q.2.1 q.2.2 j) z u u₁ u₂ -
    ∑ m : Fin p, u₂ m j * pdeTotalDeriv1 i (fun q ↦ X.xi q.1 q.2 m) z u u₁

/-- Third-order Olver prolongation coefficient
`η^{(3)}_{i j k}(z, u, u₁, u₂, u₃) = D_i^{(3)}(η^{(2)}_{j k}) - ∑ m, u₃(m, j, k) D_i^{(1)}(ξ^m)`.
-/
noncomputable def prolong3 (X : ScalarPdeVectorField p)
    (z : Fin p → ℝ) (u : ℝ) (u₁ : Fin p → ℝ) (u₂ : Fin p → Fin p → ℝ)
    (u₃ : Fin p → Fin p → Fin p → ℝ) (i j k : Fin p) : ℝ :=
  pdeTotalDeriv3 i (fun q ↦ X.prolong2 q.1 q.2.1 q.2.2.1 q.2.2.2 j k) z u u₁ u₂ u₃ -
    ∑ m : Fin p, u₃ m j k * pdeTotalDeriv1 i (fun q ↦ X.xi q.1 q.2 m) z u u₁

/-- Third prolongation action `X^{[3]}(H)` evaluated at a 3-jet `q : ScalarJet3 p`. -/
noncomputable def prolong3Action (X : ScalarPdeVectorField p) (H : ScalarJet3 p → ℝ)
    (q : ScalarJet3 p) : ℝ :=
  fderiv ℝ H q (X.xi q.1 q.2.1, X.eta q.1 q.2.1, X.prolong1 q.1 q.2.1 q.2.2.1,
    X.prolong2 q.1 q.2.1 q.2.2.1 q.2.2.2.1, X.prolong3 q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2)

section ProlongBasic
variable (c : ℝ) (X : ScalarPdeVectorField p) (H : ScalarJet3 p → ℝ)
  (z : Fin p → ℝ) (u : ℝ) (u₁ : Fin p → ℝ) (u₂ : Fin p → Fin p → ℝ)
  (u₃ : Fin p → Fin p → Fin p → ℝ) (i j k a : Fin p) (q : ScalarJet3 p)

lemma prolong1_def : X.prolong1 z u u₁ i =
    pdeTotalDeriv1 i (fun q ↦ X.eta q.1 q.2) z u u₁ -
      ∑ m : Fin p, u₁ m * pdeTotalDeriv1 i (fun q ↦ X.xi q.1 q.2 m) z u u₁ := by rfl

lemma prolong2_def : X.prolong2 z u u₁ u₂ i j =
    pdeTotalDeriv2 i (fun q ↦ X.prolong1 q.1 q.2.1 q.2.2 j) z u u₁ u₂ -
      ∑ m : Fin p, u₂ m j * pdeTotalDeriv1 i (fun q ↦ X.xi q.1 q.2 m) z u u₁ := by rfl

lemma prolong3_def : X.prolong3 z u u₁ u₂ u₃ i j k =
    pdeTotalDeriv3 i (fun q ↦ X.prolong2 q.1 q.2.1 q.2.2.1 q.2.2.2 j k) z u u₁ u₂ u₃ -
      ∑ m : Fin p, u₃ m j k * pdeTotalDeriv1 i (fun q ↦ X.xi q.1 q.2 m) z u u₁ := by rfl

lemma prolong3Action_def : X.prolong3Action H q =
    fderiv ℝ H q (X.xi q.1 q.2.1, X.eta q.1 q.2.1, X.prolong1 q.1 q.2.1 q.2.2.1,
      X.prolong2 q.1 q.2.1 q.2.2.1 q.2.2.2.1,
      X.prolong3 q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2) := by rfl

@[simp] lemma prolong1_zero : (0 : ScalarPdeVectorField p).prolong1 z u u₁ i = 0 := by
  simp [prolong1_def]

@[simp] lemma prolong1_smul : (c • X).prolong1 z u u₁ i = c * X.prolong1 z u u₁ i := by
  rw [prolong1_def, prolong1_def]
  simp only [smul_eta, smul_xi, Pi.smul_apply, smul_eq_mul, pdeTotalDeriv1_smul]
  have hs : (∑ m : Fin p, u₁ m * (c * pdeTotalDeriv1 i (fun q ↦ X.xi q.1 q.2 m) z u u₁)) =
      c * ∑ m : Fin p, u₁ m * pdeTotalDeriv1 i (fun q ↦ X.xi q.1 q.2 m) z u u₁ := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ ↦ by ring
  rw [hs]; ring

@[simp] lemma prolong2_zero : (0 : ScalarPdeVectorField p).prolong2 z u u₁ u₂ i j = 0 := by
  simp [prolong2_def]

@[simp] lemma prolong2_smul : (c • X).prolong2 z u u₁ u₂ i j = c * X.prolong2 z u u₁ u₂ i j := by
  rw [prolong2_def, prolong2_def]
  simp only [prolong1_smul, pdeTotalDeriv2_smul, smul_xi, Pi.smul_apply, smul_eq_mul,
    pdeTotalDeriv1_smul]
  have hs : (∑ m : Fin p, u₂ m j * (c * pdeTotalDeriv1 i (fun q ↦ X.xi q.1 q.2 m) z u u₁)) =
      c * ∑ m : Fin p, u₂ m j * pdeTotalDeriv1 i (fun q ↦ X.xi q.1 q.2 m) z u u₁ := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ ↦ by ring
  rw [hs]; ring

@[simp] lemma prolong3_zero :
    (0 : ScalarPdeVectorField p).prolong3 z u u₁ u₂ u₃ i j k = 0 := by simp [prolong3_def]

@[simp] lemma prolong3_smul :
    (c • X).prolong3 z u u₁ u₂ u₃ i j k = c * X.prolong3 z u u₁ u₂ u₃ i j k := by
  rw [prolong3_def, prolong3_def]
  simp only [prolong2_smul, pdeTotalDeriv3_smul, smul_xi, Pi.smul_apply, smul_eq_mul,
    pdeTotalDeriv1_smul]
  have hs : (∑ m : Fin p, u₃ m j k * (c * pdeTotalDeriv1 i (fun q ↦ X.xi q.1 q.2 m) z u u₁)) =
      c * ∑ m : Fin p, u₃ m j k * pdeTotalDeriv1 i (fun q ↦ X.xi q.1 q.2 m) z u u₁ := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ ↦ by ring
  rw [hs]; ring

@[simp] lemma prolong3Action_zero_left :
    (0 : ScalarPdeVectorField p).prolong3Action H q = 0 := by
  have h1 : (0 : ScalarPdeVectorField p).prolong1 q.1 q.2.1 q.2.2.1 = 0 :=
    funext fun _ ↦ prolong1_zero ..
  have h2 : (0 : ScalarPdeVectorField p).prolong2 q.1 q.2.1 q.2.2.1 q.2.2.2.1 = 0 :=
    funext fun _ ↦ funext fun _ ↦ prolong2_zero ..
  have h3 : (0 : ScalarPdeVectorField p).prolong3 q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2 = 0 :=
    funext fun _ ↦ funext fun _ ↦ funext fun _ ↦ prolong3_zero ..
  rw [prolong3Action_def, zero_xi, zero_eta, h1, h2, h3]; exact map_zero _

@[simp] lemma prolong3Action_zero_right :
    X.prolong3Action (0 : ScalarJet3 p → ℝ) q = 0 := by simp [prolong3Action_def]

@[simp] lemma prolong3Action_const : X.prolong3Action (fun _ : ScalarJet3 p ↦ c) q = 0 := by
  simp [prolong3Action_def]

@[simp] lemma prolong3Action_smul_left :
    (c • X).prolong3Action H q = c * X.prolong3Action H q := by
  have h1 : (c • X).prolong1 q.1 q.2.1 q.2.2.1 = c • X.prolong1 q.1 q.2.1 q.2.2.1 :=
    funext fun i ↦ prolong1_smul c X q.1 q.2.1 q.2.2.1 i
  have h2 : (c • X).prolong2 q.1 q.2.1 q.2.2.1 q.2.2.2.1 =
      c • X.prolong2 q.1 q.2.1 q.2.2.1 q.2.2.2.1 :=
    funext fun i ↦ funext fun j ↦ prolong2_smul c X q.1 q.2.1 q.2.2.1 q.2.2.2.1 i j
  have h3 : (c • X).prolong3 q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2 =
      c • X.prolong3 q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2 :=
    funext fun i ↦ funext fun j ↦ funext fun k ↦
      prolong3_smul c X q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2 i j k
  rw [prolong3Action_def, prolong3Action_def, smul_xi, smul_eta, h1, h2, h3]
  change (fderiv ℝ H q) (c • (X.xi q.1 q.2.1, X.eta q.1 q.2.1, X.prolong1 q.1 q.2.1 q.2.2.1,
      X.prolong2 q.1 q.2.1 q.2.2.1 q.2.2.2.1,
      X.prolong3 q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2)) = _
  rw [map_smul, smul_eq_mul]

@[simp] lemma prolong3Action_smul_right :
    X.prolong3Action (fun r ↦ c * H r) q = c * X.prolong3Action H q := by
  simp only [prolong3Action_def, fderiv_const_mul_uncond, smul_apply, smul_eq_mul]

@[simp] lemma prolong3Action_neg_left : (-X).prolong3Action H q = -X.prolong3Action H q := by
  simpa using prolong3Action_smul_left (-1 : ℝ) X H q

@[simp] lemma prolong1_coordTrans : (coordTrans a).prolong1 z u u₁ i = 0 := by simp [prolong1_def]

@[simp] lemma prolong2_coordTrans : (coordTrans a).prolong2 z u u₁ u₂ i j = 0 := by
  simp [prolong2_def]

@[simp] lemma prolong3_coordTrans : (coordTrans a).prolong3 z u u₁ u₂ u₃ i j k = 0 := by
  simp [prolong3_def]

@[simp] lemma prolong1_fieldTrans : (fieldTrans p).prolong1 z u u₁ i = 0 := by simp [prolong1_def]

@[simp] lemma prolong2_fieldTrans : (fieldTrans p).prolong2 z u u₁ u₂ i j = 0 := by
  simp [prolong2_def]

@[simp] lemma prolong3_fieldTrans : (fieldTrans p).prolong3 z u u₁ u₂ u₃ i j k = 0 := by
  simp [prolong3_def]

@[simp] lemma prolong1_fieldScale : (fieldScale p).prolong1 z u u₁ i = u₁ i := by
  rw [prolong1_def]
  have h1 : (fun q : (Fin p → ℝ) × ℝ ↦ (fieldScale p).eta q.1 q.2) = fun q ↦ q.2 :=
    funext fun q ↦ fieldScale_eta q.1 q.2
  have h2 : ∀ m : Fin p, (fun q : (Fin p → ℝ) × ℝ ↦ (fieldScale p).xi q.1 q.2 m) = 0 :=
    fun m ↦ funext fun q ↦ by simp [fieldScale_xi]
  simp only [h1, h2, pdeTotalDeriv1_zero, mul_zero, Finset.sum_const_zero, sub_zero]
  rw [pdeTotalDeriv1_eq_coord i
    ((contDiff_snd (n := ∞) (E := Fin p → ℝ) (F := ℝ)).differentiable (by simp) (z, u))]
  simp

@[simp] lemma prolong2_fieldScale : (fieldScale p).prolong2 z u u₁ u₂ i j = u₂ i j := by
  rw [prolong2_def]
  have h2 : ∀ m : Fin p, (fun q : (Fin p → ℝ) × ℝ ↦ (fieldScale p).xi q.1 q.2 m) = 0 :=
    fun m ↦ funext fun q ↦ by simp [fieldScale_xi]
  simp only [prolong1_fieldScale, h2, pdeTotalDeriv1_zero, mul_zero, Finset.sum_const_zero,
    sub_zero]
  change (fderiv ℝ (fun q : ScalarJet1 p ↦ (j1U1Coord j) q) (z, u, u₁))
    (Pi.single i 1, u₁ i, u₂ i) = u₂ i j
  rw [(j1U1Coord j).hasFDerivAt.fderiv]; simp

@[simp] lemma prolong3_fieldScale : (fieldScale p).prolong3 z u u₁ u₂ u₃ i j k = u₃ i j k := by
  rw [prolong3_def]
  have h2 : ∀ m : Fin p, (fun q : (Fin p → ℝ) × ℝ ↦ (fieldScale p).xi q.1 q.2 m) = 0 :=
    fun m ↦ funext fun q ↦ by simp [fieldScale_xi]
  simp only [prolong2_fieldScale, h2, pdeTotalDeriv1_zero, mul_zero, Finset.sum_const_zero,
    sub_zero]
  change (fderiv ℝ (fun q : ScalarJet2 p ↦ (j2U2Entry j k) q) (z, u, u₁, u₂))
    (Pi.single i 1, u₁ i, u₂ i, u₃ i) = u₃ i j k
  rw [(j2U2Entry j k).hasFDerivAt.fderiv]; simp

end ProlongBasic

variable {X Y : ScalarPdeVectorField p}

lemma IsSmooth.contDiff_prolong1 (hX : X.IsSmooth) (i : Fin p) :
    ContDiff ℝ ∞ (fun q : ScalarJet1 p ↦ X.prolong1 q.1 q.2.1 q.2.2 i) := by
  simp only [prolong1_def]
  refine (contDiff_pdeTotalDeriv1 i hX.contDiff_eta).sub (ContDiff.sum fun m _ ↦ ?_)
  exact (j1U1Coord m).contDiff.mul (contDiff_pdeTotalDeriv1 i (hX.contDiff_xi_coord m))

lemma IsSmooth.contDiff_prolong2 (hX : X.IsSmooth) (i j : Fin p) :
    ContDiff ℝ ∞ (fun q : ScalarJet2 p ↦ X.prolong2 q.1 q.2.1 q.2.2.1 q.2.2.2 i j) := by
  simp only [prolong2_def]
  refine (contDiff_pdeTotalDeriv2 i (hX.contDiff_prolong1 j)).sub (ContDiff.sum fun m _ ↦ ?_)
  exact (j2U2Entry m j).contDiff.mul
    ((contDiff_pdeTotalDeriv1 i (hX.contDiff_xi_coord m)).comp (j2ToJ1 p).contDiff)

lemma IsSmooth.contDiff_prolong3 (hX : X.IsSmooth) (i j k : Fin p) :
    ContDiff ℝ ∞ (fun q : ScalarJet3 p ↦
      X.prolong3 q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2 i j k) := by
  simp only [prolong3_def]
  refine (contDiff_pdeTotalDeriv3 i (hX.contDiff_prolong2 j k)).sub (ContDiff.sum fun m _ ↦ ?_)
  exact (j3U3Entry m j k).contDiff.mul
    ((contDiff_pdeTotalDeriv1 i (hX.contDiff_xi_coord m)).comp
      ((j2ToJ1 p).comp (j3ToJ2 p)).contDiff)

private lemma sum_mul_totalDeriv1_add (i : Fin p) (w : Fin p → ℝ)
    (hX : X.IsSmooth) (hY : Y.IsSmooth) (z : Fin p → ℝ) (u : ℝ) (u₁ : Fin p → ℝ) :
    (∑ m : Fin p, w m * pdeTotalDeriv1 i
        (fun q : (Fin p → ℝ) × ℝ ↦ X.xi q.1 q.2 m + Y.xi q.1 q.2 m) z u u₁) =
      (∑ m : Fin p, w m * pdeTotalDeriv1 i (fun q ↦ X.xi q.1 q.2 m) z u u₁) +
      (∑ m : Fin p, w m * pdeTotalDeriv1 i (fun q ↦ Y.xi q.1 q.2 m) z u u₁) := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [pdeTotalDeriv1_add i ((hX.contDiff_xi_coord m).differentiable (by simp) (z, u))
    ((hY.contDiff_xi_coord m).differentiable (by simp) (z, u))]
  ring

lemma IsSmooth.prolong1_add (hX : X.IsSmooth) (hY : Y.IsSmooth)
    (z : Fin p → ℝ) (u : ℝ) (u₁ : Fin p → ℝ) (i : Fin p) :
    (X + Y).prolong1 z u u₁ i = X.prolong1 z u u₁ i + Y.prolong1 z u u₁ i := by
  simp only [prolong1_def, add_eta, add_xi, Pi.add_apply]
  rw [pdeTotalDeriv1_add i (hX.contDiff_eta.differentiable (by simp) (z, u))
      (hY.contDiff_eta.differentiable (by simp) (z, u)), sum_mul_totalDeriv1_add i u₁ hX hY]; ring

lemma IsSmooth.prolong2_add (hX : X.IsSmooth) (hY : Y.IsSmooth)
    (z : Fin p → ℝ) (u : ℝ) (u₁ : Fin p → ℝ) (u₂ : Fin p → Fin p → ℝ) (i j : Fin p) :
    (X + Y).prolong2 z u u₁ u₂ i j = X.prolong2 z u u₁ u₂ i j + Y.prolong2 z u u₁ u₂ i j := by
  have heq : (fun q : ScalarJet1 p ↦ (X + Y).prolong1 q.1 q.2.1 q.2.2 j) =
      fun q ↦ X.prolong1 q.1 q.2.1 q.2.2 j + Y.prolong1 q.1 q.2.1 q.2.2 j :=
    funext fun q ↦ hX.prolong1_add hY q.1 q.2.1 q.2.2 j
  simp only [prolong2_def, heq, add_xi, Pi.add_apply]
  rw [pdeTotalDeriv2_add i ((hX.contDiff_prolong1 j).differentiable (by simp) (z, u, u₁))
      ((hY.contDiff_prolong1 j).differentiable (by simp) (z, u, u₁)),
    sum_mul_totalDeriv1_add i (fun m ↦ u₂ m j) hX hY]; ring

lemma IsSmooth.prolong3_add (hX : X.IsSmooth) (hY : Y.IsSmooth)
    (z : Fin p → ℝ) (u : ℝ) (u₁ : Fin p → ℝ) (u₂ : Fin p → Fin p → ℝ)
    (u₃ : Fin p → Fin p → Fin p → ℝ) (i j k : Fin p) :
    (X + Y).prolong3 z u u₁ u₂ u₃ i j k =
      X.prolong3 z u u₁ u₂ u₃ i j k + Y.prolong3 z u u₁ u₂ u₃ i j k := by
  have heq : (fun q : ScalarJet2 p ↦ (X + Y).prolong2 q.1 q.2.1 q.2.2.1 q.2.2.2 j k) =
      fun q ↦ X.prolong2 q.1 q.2.1 q.2.2.1 q.2.2.2 j k +
        Y.prolong2 q.1 q.2.1 q.2.2.1 q.2.2.2 j k :=
    funext fun q ↦ hX.prolong2_add hY q.1 q.2.1 q.2.2.1 q.2.2.2 j k
  simp only [prolong3_def, heq, add_xi, Pi.add_apply]
  rw [pdeTotalDeriv3_add i ((hX.contDiff_prolong2 j k).differentiable (by simp) (z, u, u₁, u₂))
      ((hY.contDiff_prolong2 j k).differentiable (by simp) (z, u, u₁, u₂)),
    sum_mul_totalDeriv1_add i (fun m ↦ u₃ m j k) hX hY]; ring

theorem IsSmooth.prolong3Action_add_left (hX : X.IsSmooth) (hY : Y.IsSmooth)
    (H : ScalarJet3 p → ℝ) (q : ScalarJet3 p) :
    (X + Y).prolong3Action H q = X.prolong3Action H q + Y.prolong3Action H q := by
  have h1 : (X + Y).prolong1 q.1 q.2.1 q.2.2.1 =
      X.prolong1 q.1 q.2.1 q.2.2.1 + Y.prolong1 q.1 q.2.1 q.2.2.1 :=
    funext fun i ↦ hX.prolong1_add hY q.1 q.2.1 q.2.2.1 i
  have h2 : (X + Y).prolong2 q.1 q.2.1 q.2.2.1 q.2.2.2.1 =
      X.prolong2 q.1 q.2.1 q.2.2.1 q.2.2.2.1 + Y.prolong2 q.1 q.2.1 q.2.2.1 q.2.2.2.1 :=
    funext fun i ↦ funext fun j ↦ hX.prolong2_add hY q.1 q.2.1 q.2.2.1 q.2.2.2.1 i j
  have h3 : (X + Y).prolong3 q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2 =
      X.prolong3 q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2 +
        Y.prolong3 q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2 :=
    funext fun i ↦ funext fun j ↦ funext fun k ↦
      hX.prolong3_add hY q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2 i j k
  rw [prolong3Action_def, prolong3Action_def, prolong3Action_def, add_xi, add_eta, h1, h2, h3,
    ← Prod.mk_add_mk, ← Prod.mk_add_mk, ← Prod.mk_add_mk, ← Prod.mk_add_mk, map_add]

lemma prolong3Action_sum_left {ι : Type*} (t : Finset ι) (f : ι → ScalarPdeVectorField p)
    (hf : ∀ a ∈ t, (f a).IsSmooth) (H : ScalarJet3 p → ℝ) (q : ScalarJet3 p) :
    (∑ a ∈ t, f a).prolong3Action H q = ∑ a ∈ t, (f a).prolong3Action H q := by
  induction t using Finset.cons_induction with
  | empty => simp
  | cons a s _ ih =>
    rw [Finset.sum_cons, Finset.sum_cons]
    have hs : (∑ b ∈ s, f b).IsSmooth :=
      isSmooth_sum s f fun b hb ↦ hf b (Finset.mem_cons_of_mem hb)
    rw [(hf a (Finset.mem_cons_self a s)).prolong3Action_add_left hs H q,
      ih fun b hb ↦ hf b (Finset.mem_cons_of_mem hb)]

/-- Explicit coordinate formula for the first-order prolongation coefficient `prolong1`. -/
theorem prolong1_eq_coord (X : ScalarPdeVectorField p) (i : Fin p)
    {z : Fin p → ℝ} {u : ℝ} (u₁ : Fin p → ℝ)
    (heta : DifferentiableAt ℝ (fun q ↦ X.eta q.1 q.2) (z, u))
    (hxi : ∀ m, DifferentiableAt ℝ (fun q ↦ X.xi q.1 q.2 m) (z, u)) :
    X.prolong1 z u u₁ i =
      indepPartial i (fun q ↦ X.eta q.1 q.2) z u +
        u₁ i * depPartial (fun q ↦ X.eta q.1 q.2) z u -
        ∑ m : Fin p, u₁ m * (indepPartial i (fun q ↦ X.xi q.1 q.2 m) z u +
          u₁ i * depPartial (fun q ↦ X.xi q.1 q.2 m) z u) := by
  rw [prolong1_def, pdeTotalDeriv1_eq_coord i heta]
  congr 1; exact Finset.sum_congr rfl fun m _ ↦ by rw [pdeTotalDeriv1_eq_coord i (hxi m)]

/-- Explicit recursive total-derivative expansion for `prolong2` of a smooth vector field. -/
theorem IsSmooth.prolong2_eq_totalDeriv (hX : X.IsSmooth)
    (z : Fin p → ℝ) (u : ℝ) (u₁ : Fin p → ℝ) (u₂ : Fin p → Fin p → ℝ) (i j : Fin p) :
    X.prolong2 z u u₁ u₂ i j =
      pdeTotalDeriv2 i (fun q ↦ pdeTotalDeriv1 j (fun r ↦ X.eta r.1 r.2) q.1 q.2.1 q.2.2)
          z u u₁ u₂ -
        (∑ m : Fin p, u₂ i m * pdeTotalDeriv1 j (fun q ↦ X.xi q.1 q.2 m) z u u₁) -
        (∑ m : Fin p, u₁ m *
          pdeTotalDeriv2 i (fun q ↦ pdeTotalDeriv1 j (fun r ↦ X.xi r.1 r.2 m) q.1 q.2.1 q.2.2)
            z u u₁ u₂) -
        ∑ m : Fin p, u₂ m j * pdeTotalDeriv1 i (fun q ↦ X.xi q.1 q.2 m) z u u₁ := by
  have heq : (fun q : ScalarJet1 p ↦ X.prolong1 q.1 q.2.1 q.2.2 j) =
      fun q ↦ pdeTotalDeriv1 j (fun r ↦ X.eta r.1 r.2) q.1 q.2.1 q.2.2 -
        ∑ m : Fin p, q.2.2 m * pdeTotalDeriv1 j (fun r ↦ X.xi r.1 r.2 m) q.1 q.2.1 q.2.2 := by
    funext q; rfl
  have hDeta : DifferentiableAt ℝ
      (fun q : ScalarJet1 p ↦ pdeTotalDeriv1 j (fun r ↦ X.eta r.1 r.2) q.1 q.2.1 q.2.2)
      (z, u, u₁) := (contDiff_pdeTotalDeriv1 j hX.contDiff_eta).differentiable (by simp) _
  have hDxi : ∀ m : Fin p, DifferentiableAt ℝ
      (fun q : ScalarJet1 p ↦ pdeTotalDeriv1 j (fun r ↦ X.xi r.1 r.2 m) q.1 q.2.1 q.2.2)
      (z, u, u₁) := fun m ↦ (contDiff_pdeTotalDeriv1 j (hX.contDiff_xi_coord m)).differentiable
    (by simp) _
  have hterm : ∀ m : Fin p, DifferentiableAt ℝ (fun q : ScalarJet1 p ↦
      q.2.2 m * pdeTotalDeriv1 j (fun r ↦ X.xi r.1 r.2 m) q.1 q.2.1 q.2.2) (z, u, u₁) :=
    fun m ↦ (j1U1Coord m).differentiableAt.mul (hDxi m)
  rw [prolong2_def, heq, pdeTotalDeriv2_sub i hDeta (DifferentiableAt.fun_sum fun m _ ↦ hterm m)]
  have hsum : pdeTotalDeriv2 i (fun q : ScalarJet1 p ↦ ∑ m : Fin p,
      q.2.2 m * pdeTotalDeriv1 j (fun r ↦ X.xi r.1 r.2 m) q.1 q.2.1 q.2.2) z u u₁ u₂ =
      ∑ m : Fin p, (u₂ i m * pdeTotalDeriv1 j (fun q ↦ X.xi q.1 q.2 m) z u u₁ +
        u₁ m * pdeTotalDeriv2 i
          (fun q ↦ pdeTotalDeriv1 j (fun r ↦ X.xi r.1 r.2 m) q.1 q.2.1 q.2.2) z u u₁ u₂) := by
    rw [pdeTotalDeriv2_sum i Finset.univ _ fun m _ ↦ hterm m]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hm := (j1U1Coord m).hasFDerivAt (x := (z, u, u₁)).fun_mul (hDxi m).hasFDerivAt
    change (fderiv ℝ (fun q : ScalarJet1 p ↦ (j1U1Coord m) q *
        pdeTotalDeriv1 j (fun r ↦ X.xi r.1 r.2 m) q.1 q.2.1 q.2.2) (z, u, u₁))
        (Pi.single i 1, u₁ i, u₂ i) = _
    rw [hm.fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul, comp_apply, proj_apply, coe_snd',
      pdeTotalDeriv2_def]
    ring
  rw [hsum, Finset.sum_add_distrib]; ring

private lemma pdeTotalDeriv3_u2_mul_D1 (i a b c : Fin p)
    (hX : X.IsSmooth) (m : Fin p) (z : Fin p → ℝ) (u : ℝ) (u₁ : Fin p → ℝ)
    (u₂ : Fin p → Fin p → ℝ) (u₃ : Fin p → Fin p → Fin p → ℝ) :
    pdeTotalDeriv3 i (fun q : ScalarJet2 p ↦
        q.2.2.2 a b * pdeTotalDeriv1 c (fun s ↦ X.xi s.1 s.2 m) q.1 q.2.1 q.2.2.1)
        z u u₁ u₂ u₃ =
      u₃ i a b * pdeTotalDeriv1 c (fun s ↦ X.xi s.1 s.2 m) z u u₁ +
        u₂ a b * pdeTotalDeriv2 i
          (fun q ↦ pdeTotalDeriv1 c (fun s ↦ X.xi s.1 s.2 m) q.1 q.2.1 q.2.2) z u u₁ u₂ := by
  let f : ScalarJet1 p → ℝ := fun q ↦ pdeTotalDeriv1 c (fun s ↦ X.xi s.1 s.2 m) q.1 q.2.1 q.2.2
  have hD : ContDiff ℝ ∞ f := contDiff_pdeTotalDeriv1 c (hX.contDiff_xi_coord m)
  have hfc : HasFDerivAt (fun q : ScalarJet2 p ↦ f (j2ToJ1 p q))
      ((fderiv ℝ f (z, u, u₁)).comp (j2ToJ1 p)) (z, u, u₁, u₂) := by
    simpa [Function.comp_def] using
      (hD.differentiable (by simp) (z, u, u₁)).hasFDerivAt.comp (z, u, u₁, u₂)
        (j2ToJ1 p).hasFDerivAt
  have hprod := (j2U2Entry a b).hasFDerivAt (x := (z, u, u₁, u₂)).fun_mul hfc
  change (fderiv ℝ (fun q : ScalarJet2 p ↦ (j2U2Entry a b) q * f (j2ToJ1 p q))
      (z, u, u₁, u₂)) (Pi.single i 1, u₁ i, u₂ i, u₃ i) =
    u₃ i a b * f (z, u, u₁) + u₂ a b * pdeTotalDeriv2 i f z u u₁ u₂
  rw [hprod.fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul, comp_apply, proj_apply, coe_snd',
    pdeTotalDeriv2_def]
  change u₂ a b * (fderiv ℝ f (z, u, u₁)) (Pi.single i 1, u₁ i, u₂ i) +
      f (z, u, u₁) * u₃ i a b =
    u₃ i a b * f (z, u, u₁) + u₂ a b * (fderiv ℝ f (z, u, u₁)) (Pi.single i 1, u₁ i, u₂ i)
  ring

private lemma pdeTotalDeriv3_u1_mul_D2 (i j k : Fin p)
    (hX : X.IsSmooth) (m : Fin p) (z : Fin p → ℝ) (u : ℝ) (u₁ : Fin p → ℝ)
    (u₂ : Fin p → Fin p → ℝ) (u₃ : Fin p → Fin p → Fin p → ℝ) :
    pdeTotalDeriv3 i (fun q : ScalarJet2 p ↦ q.2.2.1 m *
        pdeTotalDeriv2 j (fun r ↦ pdeTotalDeriv1 k (fun s ↦ X.xi s.1 s.2 m) r.1 r.2.1 r.2.2)
          q.1 q.2.1 q.2.2.1 q.2.2.2) z u u₁ u₂ u₃ =
      u₂ i m * pdeTotalDeriv2 j
          (fun q ↦ pdeTotalDeriv1 k (fun s ↦ X.xi s.1 s.2 m) q.1 q.2.1 q.2.2) z u u₁ u₂ +
        u₁ m * pdeTotalDeriv3 i (fun q ↦ pdeTotalDeriv2 j
          (fun r ↦ pdeTotalDeriv1 k (fun s ↦ X.xi s.1 s.2 m) r.1 r.2.1 r.2.2)
            q.1 q.2.1 q.2.2.1 q.2.2.2) z u u₁ u₂ u₃ := by
  let g : ScalarJet2 p → ℝ := fun q ↦ pdeTotalDeriv2 j
    (fun r ↦ pdeTotalDeriv1 k (fun s ↦ X.xi s.1 s.2 m) r.1 r.2.1 r.2.2)
      q.1 q.2.1 q.2.2.1 q.2.2.2
  have hg : ContDiff ℝ ∞ g :=
    contDiff_pdeTotalDeriv2 j (contDiff_pdeTotalDeriv1 k (hX.contDiff_xi_coord m))
  have hL : HasFDerivAt (fun q : ScalarJet2 p ↦ ((j1U1Coord m).comp (j2ToJ1 p)) q)
      ((j1U1Coord m).comp (j2ToJ1 p)) (z, u, u₁, u₂) :=
    ((j1U1Coord m).comp (j2ToJ1 p)).hasFDerivAt
  have hprod := hL.fun_mul (hg.differentiable (by simp) (z, u, u₁, u₂)).hasFDerivAt
  change (fderiv ℝ (fun q : ScalarJet2 p ↦ ((j1U1Coord m).comp (j2ToJ1 p)) q * g q)
      (z, u, u₁, u₂)) (Pi.single i 1, u₁ i, u₂ i, u₃ i) = _
  rw [hprod.fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul, comp_apply, proj_apply, coe_snd',
    pdeTotalDeriv3_def]
  change u₁ m * (fderiv ℝ g (z, u, u₁, u₂)) (Pi.single i 1, u₁ i, u₂ i, u₃ i) +
      g (z, u, u₁, u₂) * u₂ i m = _
  ring

/-- Explicit recursive total-derivative expansion for `prolong3` of a smooth vector field. -/
theorem IsSmooth.prolong3_eq_totalDeriv (hX : X.IsSmooth) (z : Fin p → ℝ) (u : ℝ)
    (u₁ : Fin p → ℝ) (u₂ : Fin p → Fin p → ℝ) (u₃ : Fin p → Fin p → Fin p → ℝ)
    (i j k : Fin p) :
    X.prolong3 z u u₁ u₂ u₃ i j k =
      pdeTotalDeriv3 i (fun q ↦ pdeTotalDeriv2 j
          (fun r ↦ pdeTotalDeriv1 k (fun s ↦ X.eta s.1 s.2) r.1 r.2.1 r.2.2)
            q.1 q.2.1 q.2.2.1 q.2.2.2) z u u₁ u₂ u₃ -
        (∑ m : Fin p, u₃ i j m * pdeTotalDeriv1 k (fun s ↦ X.xi s.1 s.2 m) z u u₁) -
        (∑ m : Fin p, u₂ j m * pdeTotalDeriv2 i
          (fun q ↦ pdeTotalDeriv1 k (fun s ↦ X.xi s.1 s.2 m) q.1 q.2.1 q.2.2) z u u₁ u₂) -
        (∑ m : Fin p, u₂ i m * pdeTotalDeriv2 j
          (fun q ↦ pdeTotalDeriv1 k (fun s ↦ X.xi s.1 s.2 m) q.1 q.2.1 q.2.2) z u u₁ u₂) -
        (∑ m : Fin p, u₁ m * pdeTotalDeriv3 i (fun q ↦ pdeTotalDeriv2 j
          (fun r ↦ pdeTotalDeriv1 k (fun s ↦ X.xi s.1 s.2 m) r.1 r.2.1 r.2.2)
            q.1 q.2.1 q.2.2.1 q.2.2.2) z u u₁ u₂ u₃) -
        (∑ m : Fin p, u₃ i m k * pdeTotalDeriv1 j (fun s ↦ X.xi s.1 s.2 m) z u u₁) -
        (∑ m : Fin p, u₂ m k * pdeTotalDeriv2 i
          (fun q ↦ pdeTotalDeriv1 j (fun s ↦ X.xi s.1 s.2 m) q.1 q.2.1 q.2.2) z u u₁ u₂) -
        ∑ m : Fin p, u₃ m j k * pdeTotalDeriv1 i (fun s ↦ X.xi s.1 s.2 m) z u u₁ := by
  have heq : (fun q : ScalarJet2 p ↦ X.prolong2 q.1 q.2.1 q.2.2.1 q.2.2.2 j k) =
      fun q ↦ pdeTotalDeriv2 j (fun r ↦ pdeTotalDeriv1 k (fun s ↦ X.eta s.1 s.2) r.1 r.2.1 r.2.2)
          q.1 q.2.1 q.2.2.1 q.2.2.2 -
        (∑ m : Fin p, q.2.2.2 j m * pdeTotalDeriv1 k (fun s ↦ X.xi s.1 s.2 m) q.1 q.2.1 q.2.2.1) -
        (∑ m : Fin p, q.2.2.1 m * pdeTotalDeriv2 j
          (fun r ↦ pdeTotalDeriv1 k (fun s ↦ X.xi s.1 s.2 m) r.1 r.2.1 r.2.2)
            q.1 q.2.1 q.2.2.1 q.2.2.2) -
        ∑ m : Fin p, q.2.2.2 m k * pdeTotalDeriv1 j (fun s ↦ X.xi s.1 s.2 m) q.1 q.2.1 q.2.2.1 :=
    funext fun q ↦ hX.prolong2_eq_totalDeriv q.1 q.2.1 q.2.2.1 q.2.2.2 j k
  have hD1 : ∀ a m : Fin p, ContDiff ℝ ∞ (fun q : ScalarJet2 p ↦
      pdeTotalDeriv1 a (fun s ↦ X.xi s.1 s.2 m) q.1 q.2.1 q.2.2.1) := fun a m ↦
    (contDiff_pdeTotalDeriv1 a (hX.contDiff_xi_coord m)).comp (j2ToJ1 p).contDiff
  have hD2xi : ∀ m : Fin p, ContDiff ℝ ∞ (fun q : ScalarJet2 p ↦
      pdeTotalDeriv2 j (fun r ↦ pdeTotalDeriv1 k (fun s ↦ X.xi s.1 s.2 m) r.1 r.2.1 r.2.2)
        q.1 q.2.1 q.2.2.1 q.2.2.2) := fun m ↦
    contDiff_pdeTotalDeriv2 j (contDiff_pdeTotalDeriv1 k (hX.contDiff_xi_coord m))
  have hD2eta : ContDiff ℝ ∞ (fun q : ScalarJet2 p ↦
      pdeTotalDeriv2 j (fun r ↦ pdeTotalDeriv1 k (fun s ↦ X.eta s.1 s.2) r.1 r.2.1 r.2.2)
        q.1 q.2.1 q.2.2.1 q.2.2.2) :=
    contDiff_pdeTotalDeriv2 j (contDiff_pdeTotalDeriv1 k hX.contDiff_eta)
  have hT1 : ContDiff ℝ ∞ (fun q : ScalarJet2 p ↦ ∑ m : Fin p,
      q.2.2.2 j m * pdeTotalDeriv1 k (fun s ↦ X.xi s.1 s.2 m) q.1 q.2.1 q.2.2.1) :=
    ContDiff.sum fun m _ ↦ (j2U2Entry j m).contDiff.mul (hD1 k m)
  have hT2 : ContDiff ℝ ∞ (fun q : ScalarJet2 p ↦ ∑ m : Fin p, q.2.2.1 m * pdeTotalDeriv2 j
      (fun r ↦ pdeTotalDeriv1 k (fun s ↦ X.xi s.1 s.2 m) r.1 r.2.1 r.2.2)
        q.1 q.2.1 q.2.2.1 q.2.2.2) :=
    ContDiff.sum fun m _ ↦ ((j1U1Coord m).comp (j2ToJ1 p)).contDiff.mul (hD2xi m)
  have hT3 : ContDiff ℝ ∞ (fun q : ScalarJet2 p ↦ ∑ m : Fin p,
      q.2.2.2 m k * pdeTotalDeriv1 j (fun s ↦ X.xi s.1 s.2 m) q.1 q.2.1 q.2.2.1) :=
    ContDiff.sum fun m _ ↦ (j2U2Entry m k).contDiff.mul (hD1 j m)
  rw [prolong3_def, heq,
    pdeTotalDeriv3_sub i (((hD2eta.sub hT1).sub hT2).differentiable (by simp) _)
      (hT3.differentiable (by simp) _),
    pdeTotalDeriv3_sub i ((hD2eta.sub hT1).differentiable (by simp) _)
      (hT2.differentiable (by simp) _),
    pdeTotalDeriv3_sub i (hD2eta.differentiable (by simp) _) (hT1.differentiable (by simp) _)]
  have s1 : pdeTotalDeriv3 i (fun q : ScalarJet2 p ↦ ∑ m : Fin p,
      q.2.2.2 j m * pdeTotalDeriv1 k (fun s ↦ X.xi s.1 s.2 m) q.1 q.2.1 q.2.2.1) z u u₁ u₂ u₃ =
      (∑ m : Fin p, u₃ i j m * pdeTotalDeriv1 k (fun s ↦ X.xi s.1 s.2 m) z u u₁) +
      ∑ m : Fin p, u₂ j m * pdeTotalDeriv2 i
        (fun q ↦ pdeTotalDeriv1 k (fun s ↦ X.xi s.1 s.2 m) q.1 q.2.1 q.2.2) z u u₁ u₂ := by
    rw [pdeTotalDeriv3_sum i Finset.univ (fun m (q : ScalarJet2 p) ↦
        q.2.2.2 j m * pdeTotalDeriv1 k (fun s ↦ X.xi s.1 s.2 m) q.1 q.2.1 q.2.2.1)
        (fun m _ ↦ ((j2U2Entry j m).contDiff.mul (hD1 k m)).differentiable (by simp) _),
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun m _ ↦ pdeTotalDeriv3_u2_mul_D1 i j m k hX m z u u₁ u₂ u₃
  have s2 : pdeTotalDeriv3 i (fun q : ScalarJet2 p ↦ ∑ m : Fin p, q.2.2.1 m * pdeTotalDeriv2 j
      (fun r ↦ pdeTotalDeriv1 k (fun s ↦ X.xi s.1 s.2 m) r.1 r.2.1 r.2.2)
        q.1 q.2.1 q.2.2.1 q.2.2.2) z u u₁ u₂ u₃ =
      (∑ m : Fin p, u₂ i m * pdeTotalDeriv2 j
        (fun q ↦ pdeTotalDeriv1 k (fun s ↦ X.xi s.1 s.2 m) q.1 q.2.1 q.2.2) z u u₁ u₂) +
      ∑ m : Fin p, u₁ m * pdeTotalDeriv3 i (fun q ↦ pdeTotalDeriv2 j
        (fun r ↦ pdeTotalDeriv1 k (fun s ↦ X.xi s.1 s.2 m) r.1 r.2.1 r.2.2)
          q.1 q.2.1 q.2.2.1 q.2.2.2) z u u₁ u₂ u₃ := by
    rw [pdeTotalDeriv3_sum i Finset.univ (fun m (q : ScalarJet2 p) ↦ q.2.2.1 m *
        pdeTotalDeriv2 j (fun r ↦ pdeTotalDeriv1 k (fun s ↦ X.xi s.1 s.2 m) r.1 r.2.1 r.2.2)
          q.1 q.2.1 q.2.2.1 q.2.2.2)
        (fun m _ ↦ (((j1U1Coord m).comp (j2ToJ1 p)).contDiff.mul (hD2xi m)).differentiable
          (by simp) _),
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun m _ ↦ pdeTotalDeriv3_u1_mul_D2 i j k hX m z u u₁ u₂ u₃
  have s3 : pdeTotalDeriv3 i (fun q : ScalarJet2 p ↦ ∑ m : Fin p,
      q.2.2.2 m k * pdeTotalDeriv1 j (fun s ↦ X.xi s.1 s.2 m) q.1 q.2.1 q.2.2.1) z u u₁ u₂ u₃ =
      (∑ m : Fin p, u₃ i m k * pdeTotalDeriv1 j (fun s ↦ X.xi s.1 s.2 m) z u u₁) +
      ∑ m : Fin p, u₂ m k * pdeTotalDeriv2 i
        (fun q ↦ pdeTotalDeriv1 j (fun s ↦ X.xi s.1 s.2 m) q.1 q.2.1 q.2.2) z u u₁ u₂ := by
    rw [pdeTotalDeriv3_sum i Finset.univ (fun m (q : ScalarJet2 p) ↦
        q.2.2.2 m k * pdeTotalDeriv1 j (fun s ↦ X.xi s.1 s.2 m) q.1 q.2.1 q.2.2.1)
        (fun m _ ↦ ((j2U2Entry m k).contDiff.mul (hD1 j m)).differentiable (by simp) _),
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun m _ ↦ pdeTotalDeriv3_u2_mul_D1 i m k j hX m z u u₁ u₂ u₃
  rw [s1, s2, s3]; ring

private lemma projectable_ξ_contDiff {ξ₀ : (Fin p → ℝ) → (Fin p → ℝ)}
    (hX : X.IsSmooth) (hproj : ∀ z u, X.xi z u = ξ₀ z) (m : Fin p) :
    ContDiff ℝ ∞ (fun w : Fin p → ℝ ↦ ξ₀ w m) := by
  have hxi_eq : (fun q : (Fin p → ℝ) × ℝ ↦ X.xi q.1 q.2 m) = fun q ↦ ξ₀ q.1 m :=
    funext fun q ↦ congrFun (hproj q.1 q.2) m
  have hsm := hX.contDiff_xi_coord m
  simp_rw [hxi_eq] at hsm
  exact hsm.comp (contDiff_id.prodMk (contDiff_const (c := (0 : ℝ))))

private lemma projectable_D1 {ξ₀ : (Fin p → ℝ) → (Fin p → ℝ)}
    (hX : X.IsSmooth) (hproj : ∀ z u, X.xi z u = ξ₀ z) (a m : Fin p)
    (z : Fin p → ℝ) (u : ℝ) (u₁ : Fin p → ℝ) :
    pdeTotalDeriv1 a (fun q : (Fin p → ℝ) × ℝ ↦ X.xi q.1 q.2 m) z u u₁ =
      spatialPartial a (fun w ↦ ξ₀ w m) z := by
  have hxi_eq : (fun q : (Fin p → ℝ) × ℝ ↦ X.xi q.1 q.2 m) = fun q ↦ ξ₀ q.1 m :=
    funext fun q ↦ congrFun (hproj q.1 q.2) m
  rw [hxi_eq]
  exact pdeTotalDeriv1_fst_only a ((projectable_ξ_contDiff hX hproj m).differentiable (by simp) z)

private lemma projectable_D2 {ξ₀ : (Fin p → ℝ) → (Fin p → ℝ)}
    (hX : X.IsSmooth) (hproj : ∀ z u, X.xi z u = ξ₀ z) (a b m : Fin p)
    (z : Fin p → ℝ) (u : ℝ) (u₁ : Fin p → ℝ) (u₂ : Fin p → Fin p → ℝ) :
    pdeTotalDeriv2 a (fun q : ScalarJet1 p ↦
        pdeTotalDeriv1 b (fun r : (Fin p → ℝ) × ℝ ↦ X.xi r.1 r.2 m) q.1 q.2.1 q.2.2)
        z u u₁ u₂ =
      spatialPartial a (fun w ↦ spatialPartial b (fun y ↦ ξ₀ y m) w) z := by
  have hξ := projectable_ξ_contDiff hX hproj m
  have heq : (fun q : ScalarJet1 p ↦
      pdeTotalDeriv1 b (fun r : (Fin p → ℝ) × ℝ ↦ X.xi r.1 r.2 m) q.1 q.2.1 q.2.2) =
      fun q ↦ spatialPartial b (fun y ↦ ξ₀ y m) q.1 :=
    funext fun q ↦ projectable_D1 hX hproj b m q.1 q.2.1 q.2.2
  rw [heq]
  exact pdeTotalDeriv2_fst_only a ((contDiff_spatialPartial b hξ).differentiable (by simp) z)

/-- Simplified first prolongation formula for a projectable vector field (`ξ(z, u) = ξ₀(z)`). -/
theorem prolong1_of_projectable (hX : X.IsSmooth) {ξ₀ : (Fin p → ℝ) → (Fin p → ℝ)}
    (hproj : ∀ z u, X.xi z u = ξ₀ z) (z : Fin p → ℝ) (u : ℝ) (u₁ : Fin p → ℝ) (i : Fin p) :
    X.prolong1 z u u₁ i =
      indepPartial i (fun q ↦ X.eta q.1 q.2) z u +
        u₁ i * depPartial (fun q ↦ X.eta q.1 q.2) z u -
        ∑ m : Fin p, u₁ m * spatialPartial i (fun w ↦ ξ₀ w m) z := by
  rw [prolong1_eq_coord X i u₁ (hX.contDiff_eta.differentiable (by simp) (z, u))
    fun m ↦ (hX.contDiff_xi_coord m).differentiable (by simp) (z, u)]
  congr 1
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hxi_eq : (fun q : (Fin p → ℝ) × ℝ ↦ X.xi q.1 q.2 m) = fun q ↦ ξ₀ q.1 m :=
    funext fun q ↦ congrFun (hproj q.1 q.2) m
  rw [hxi_eq, indepPartial_fst_only (g := fun w ↦ ξ₀ w m),
    depPartial_fst_only (g := fun w ↦ ξ₀ w m), mul_zero, add_zero]

/-- Simplified second prolongation formula for a projectable vector field (`ξ(z, u) = ξ₀(z)`). -/
theorem prolong2_of_projectable (hX : X.IsSmooth) {ξ₀ : (Fin p → ℝ) → (Fin p → ℝ)}
    (hproj : ∀ z u, X.xi z u = ξ₀ z) (z : Fin p → ℝ) (u : ℝ) (u₁ : Fin p → ℝ)
    (u₂ : Fin p → Fin p → ℝ) (i j : Fin p) :
    X.prolong2 z u u₁ u₂ i j =
      pdeTotalDeriv2 i (fun q ↦ pdeTotalDeriv1 j (fun r ↦ X.eta r.1 r.2) q.1 q.2.1 q.2.2)
          z u u₁ u₂ -
        (∑ m : Fin p, u₂ i m * spatialPartial j (fun w ↦ ξ₀ w m) z) -
        (∑ m : Fin p, u₁ m * spatialPartial i (fun w ↦ spatialPartial j (fun y ↦ ξ₀ y m) w) z) -
        ∑ m : Fin p, u₂ m j * spatialPartial i (fun w ↦ ξ₀ w m) z := by
  have h1 : ∀ a m, pdeTotalDeriv1 a (fun s : (Fin p → ℝ) × ℝ ↦ X.xi s.1 s.2 m) z u u₁ =
      spatialPartial a (fun w ↦ ξ₀ w m) z := fun a m ↦ projectable_D1 hX hproj a m z u u₁
  have h2 : ∀ m, pdeTotalDeriv2 i (fun q : ScalarJet1 p ↦
      pdeTotalDeriv1 j (fun r : (Fin p → ℝ) × ℝ ↦ X.xi r.1 r.2 m) q.1 q.2.1 q.2.2) z u u₁ u₂ =
      spatialPartial i (fun w ↦ spatialPartial j (fun y ↦ ξ₀ y m) w) z := fun m ↦
    projectable_D2 hX hproj i j m z u u₁ u₂
  rw [hX.prolong2_eq_totalDeriv]; simp only [h1, h2]

/-- Simplified third prolongation formula for a projectable vector field (`ξ(z, u) = ξ₀(z)`). -/
theorem prolong3_of_projectable (hX : X.IsSmooth) {ξ₀ : (Fin p → ℝ) → (Fin p → ℝ)}
    (hproj : ∀ z u, X.xi z u = ξ₀ z) (z : Fin p → ℝ) (u : ℝ) (u₁ : Fin p → ℝ)
    (u₂ : Fin p → Fin p → ℝ) (u₃ : Fin p → Fin p → Fin p → ℝ) (i j k : Fin p) :
    X.prolong3 z u u₁ u₂ u₃ i j k =
      pdeTotalDeriv3 i (fun q ↦ pdeTotalDeriv2 j
          (fun r ↦ pdeTotalDeriv1 k (fun s ↦ X.eta s.1 s.2) r.1 r.2.1 r.2.2)
            q.1 q.2.1 q.2.2.1 q.2.2.2) z u u₁ u₂ u₃ -
        (∑ m : Fin p, u₃ i j m * spatialPartial k (fun w ↦ ξ₀ w m) z) -
        (∑ m : Fin p, u₂ j m * spatialPartial i (fun w ↦ spatialPartial k (fun y ↦ ξ₀ y m) w) z) -
        (∑ m : Fin p, u₂ i m * spatialPartial j (fun w ↦ spatialPartial k (fun y ↦ ξ₀ y m) w) z) -
        (∑ m : Fin p, u₁ m * spatialPartial i (fun w ↦ spatialPartial j
          (fun y ↦ spatialPartial k (fun v ↦ ξ₀ v m) y) w) z) -
        (∑ m : Fin p, u₃ i m k * spatialPartial j (fun w ↦ ξ₀ w m) z) -
        (∑ m : Fin p, u₂ m k * spatialPartial i (fun w ↦ spatialPartial j (fun y ↦ ξ₀ y m) w) z) -
        ∑ m : Fin p, u₃ m j k * spatialPartial i (fun w ↦ ξ₀ w m) z := by
  have h1 : ∀ a m, pdeTotalDeriv1 a (fun s : (Fin p → ℝ) × ℝ ↦ X.xi s.1 s.2 m) z u u₁ =
      spatialPartial a (fun w ↦ ξ₀ w m) z := fun a m ↦ projectable_D1 hX hproj a m z u u₁
  have h2 : ∀ a b m, pdeTotalDeriv2 a (fun q : ScalarJet1 p ↦
      pdeTotalDeriv1 b (fun s : (Fin p → ℝ) × ℝ ↦ X.xi s.1 s.2 m) q.1 q.2.1 q.2.2)
      z u u₁ u₂ =
      spatialPartial a (fun w ↦ spatialPartial b (fun y ↦ ξ₀ y m) w) z :=
    fun a b m ↦ projectable_D2 hX hproj a b m z u u₁ u₂
  have h3 : ∀ m : Fin p,
      pdeTotalDeriv3 i (fun q : ScalarJet2 p ↦ pdeTotalDeriv2 j
          (fun r : ScalarJet1 p ↦
            pdeTotalDeriv1 k (fun s : (Fin p → ℝ) × ℝ ↦ X.xi s.1 s.2 m) r.1 r.2.1 r.2.2)
            q.1 q.2.1 q.2.2.1 q.2.2.2) z u u₁ u₂ u₃ =
        spatialPartial i (fun w ↦ spatialPartial j
          (fun y ↦ spatialPartial k (fun v ↦ ξ₀ v m) y) w) z := fun m ↦ by
    have heq : (fun q : ScalarJet2 p ↦ pdeTotalDeriv2 j
        (fun r : ScalarJet1 p ↦
          pdeTotalDeriv1 k (fun s : (Fin p → ℝ) × ℝ ↦ X.xi s.1 s.2 m) r.1 r.2.1 r.2.2)
          q.1 q.2.1 q.2.2.1 q.2.2.2) =
        fun q ↦ spatialPartial j (fun y ↦ spatialPartial k (fun v ↦ ξ₀ v m) y) q.1 :=
      funext fun q ↦ projectable_D2 hX hproj j k m q.1 q.2.1 q.2.2.1 q.2.2.2
    rw [heq]
    exact pdeTotalDeriv3_fst_only i
      ((contDiff_spatialPartial j
        (contDiff_spatialPartial k (projectable_ξ_contDiff hX hproj m))).differentiable
          (by simp) z)
  rw [hX.prolong3_eq_totalDeriv]; simp only [h1, h2, h3]

end ScalarPdeVectorField

/-! ### 3. On-shell 3rd-order scalar PDE symmetries and Airy equation witnesses -/
section PdeSymmetry
variable {p : ℕ}

/-- On-shell Lie point symmetry predicate for a third-order scalar PDE `H(j³u(z)) = 0` on
`Ω ⊆ (Fin p → ℝ) × ℝ`: for every smooth field `u` and point `z` with `(z, u(z)) ∈ Ω`,
`H(j³u(z)) = 0` implies `X^{[3]}(H)(j³u(z)) = 0`. -/
def IsScalarPde3SymmetryOn (Ω : Set ((Fin p → ℝ) × ℝ)) (X : ScalarPdeVectorField p)
    (H : ScalarJet3 p → ℝ) : Prop :=
  ∀ u : (Fin p → ℝ) → ℝ, ContDiff ℝ ∞ u → ∀ z : Fin p → ℝ, (z, u z) ∈ Ω →
    H (jet3Ext u z) = 0 → X.prolong3Action H (jet3Ext u z) = 0

lemma isScalarPde3SymmetryOn_def (Ω : Set ((Fin p → ℝ) × ℝ)) (X : ScalarPdeVectorField p)
    (H : ScalarJet3 p → ℝ) :
    IsScalarPde3SymmetryOn Ω X H ↔
      ∀ u : (Fin p → ℝ) → ℝ, ContDiff ℝ ∞ u → ∀ z : Fin p → ℝ, (z, u z) ∈ Ω →
        H (jet3Ext u z) = 0 → X.prolong3Action H (jet3Ext u z) = 0 := by rfl

/-- **Symmetric 3-jet characterization**: on-shell symmetry over all smooth fields `u` is
equivalent to vanishing of `X^{[3]}(H)` on all algebraic symmetric 3-jets over `Ω` in `{H = 0}`. -/
theorem isScalarPde3SymmetryOn_iff_symmJet3 (Ω : Set ((Fin p → ℝ) × ℝ))
    (X : ScalarPdeVectorField p) (H : ScalarJet3 p → ℝ) :
    IsScalarPde3SymmetryOn Ω X H ↔
      ∀ z : Fin p → ℝ, ∀ u₀ : ℝ, ∀ u₁ : Fin p → ℝ,
        ∀ u₂ : Fin p → Fin p → ℝ, ∀ u₃ : Fin p → Fin p → Fin p → ℝ,
          (z, u₀) ∈ Ω → IsSymmJet3 u₂ u₃ → H (z, u₀, u₁, u₂, u₃) = 0 →
            X.prolong3Action H (z, u₀, u₁, u₂, u₃) = 0 := by
  constructor
  · intro h z u₀ u₁ u₂ u₃ hΩ hsym hH
    obtain ⟨u, hu, hext⟩ := (exists_contDiff_jet3Ext_eq z u₀ u₁ u₂ u₃).mpr hsym
    have hu0 : u z = u₀ := by
      have := congrArg (fun q : ScalarJet3 p ↦ q.2.1) hext
      simpa [jet3Ext_def] using this
    rw [← hext]; exact h u hu z (hu0 ▸ hΩ) (hext.symm ▸ hH)
  · intro h u hu z hΩ hH
    have hsym := isSymmJet3_jet3Ext ((hu.of_le (by simp)).contDiffAt (x := z))
    simp only [jet3Ext_def] at hsym
    rw [jet3Ext_def]
    exact h z (u z) (fun i ↦ spatialPartial i u z)
      (fun i j ↦ spatialPartial i (spatialPartial j u) z)
      (fun i j k ↦ spatialPartial i (spatialPartial j (spatialPartial k u)) z)
      hΩ hsym (by simpa only [jet3Ext_def] using hH)

@[simp] lemma isScalarPde3SymmetryOn_zero (Ω : Set ((Fin p → ℝ) × ℝ)) (H : ScalarJet3 p → ℝ) :
    IsScalarPde3SymmetryOn Ω 0 H := fun _ _ _ _ _ ↦ by simp

lemma IsScalarPde3SymmetryOn.smul {Ω : Set ((Fin p → ℝ) × ℝ)} {X : ScalarPdeVectorField p}
    {H : ScalarJet3 p → ℝ} (hX : IsScalarPde3SymmetryOn Ω X H) (c : ℝ) :
    IsScalarPde3SymmetryOn Ω (c • X) H := fun u hu z hΩ hH ↦ by
  simp only [ScalarPdeVectorField.prolong3Action_smul_left, hX u hu z hΩ hH, mul_zero]

lemma IsScalarPde3SymmetryOn.neg {Ω : Set ((Fin p → ℝ) × ℝ)} {X : ScalarPdeVectorField p}
    {H : ScalarJet3 p → ℝ} (hX : IsScalarPde3SymmetryOn Ω X H) :
    IsScalarPde3SymmetryOn Ω (-X) H := by simpa using hX.smul (-1 : ℝ)

theorem IsScalarPde3SymmetryOn.add {Ω : Set ((Fin p → ℝ) × ℝ)} {X Y : ScalarPdeVectorField p}
    {H : ScalarJet3 p → ℝ} (hX : IsScalarPde3SymmetryOn Ω X H) (hY : IsScalarPde3SymmetryOn Ω Y H)
    (hXs : X.IsSmooth) (hYs : Y.IsSmooth) :
    IsScalarPde3SymmetryOn Ω (X + Y) H := fun u hu z hΩ hH ↦ by
  rw [hXs.prolong3Action_add_left hYs, hX u hu z hΩ hH, hY u hu z hΩ hH, add_zero]

theorem IsScalarPde3SymmetryOn.sub {Ω : Set ((Fin p → ℝ) × ℝ)} {X Y : ScalarPdeVectorField p}
    {H : ScalarJet3 p → ℝ} (hX : IsScalarPde3SymmetryOn Ω X H) (hY : IsScalarPde3SymmetryOn Ω Y H)
    (hXs : X.IsSmooth) (hYs : Y.IsSmooth) :
    IsScalarPde3SymmetryOn Ω (X - Y) H := by
  rw [sub_eq_add_neg]; exact hX.add hY.neg hXs hYs.neg

theorem isScalarPde3SymmetryOn_sum {ι : Type*} (Ω : Set ((Fin p → ℝ) × ℝ))
    (t : Finset ι) (f : ι → ScalarPdeVectorField p) {H : ScalarJet3 p → ℝ}
    (hf : ∀ a ∈ t, IsScalarPde3SymmetryOn Ω (f a) H)
    (hs : ∀ a ∈ t, (f a).IsSmooth) :
    IsScalarPde3SymmetryOn Ω (∑ a ∈ t, f a) H := fun u hu z hΩ hH ↦ by
  rw [ScalarPdeVectorField.prolong3Action_sum_left t f hs]
  exact Finset.sum_eq_zero fun a ha ↦ hf a ha u hu z hΩ hH

end PdeSymmetry

/-! ### 4. Nontrivial benchmark witnesses on the 1+1D Airy equation -/
section AiryWitnesses

/-- The `(1+1)`-dimensional Airy equation `u_t + u_{xxx} = 0` on `ScalarJet3 2`, with `z 0 = x`
and `z 1 = t`. -/
def airyPde (q : ScalarJet3 2) : ℝ := q.2.2.1 1 + q.2.2.2.2 0 0 0

lemma airyPde_def (q : ScalarJet3 2) : airyPde q = q.2.2.1 1 + q.2.2.2.2 0 0 0 := by rfl

private noncomputable def airyLinCLM : ScalarJet3 2 →L[ℝ] ℝ :=
  ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).comp
    (j1U1 2 |>.comp (j2ToJ1 2 |>.comp (j3ToJ2 2)))) + j3U3Entry 0 0 0

private lemma prolong3Action_airyPde (X : ScalarPdeVectorField 2) (q : ScalarJet3 2) :
    X.prolong3Action airyPde q =
      X.prolong1 q.1 q.2.1 q.2.2.1 1 +
        X.prolong3 q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2 0 0 0 := by
  have hf : HasFDerivAt airyPde airyLinCLM q := airyLinCLM.hasFDerivAt
  rw [ScalarPdeVectorField.prolong3Action_def, hf.fderiv]
  simp [airyLinCLM]

/-- Positive witness: spatial translation `∂_x = coordTrans 0` is an on-shell Lie point symmetry
of the 1+1D Airy equation `u_t + u_{xxx} = 0`. -/
theorem isScalarPde3SymmetryOn_coordTrans_airy :
    IsScalarPde3SymmetryOn (Set.univ : Set ((Fin 2 → ℝ) × ℝ))
      (ScalarPdeVectorField.coordTrans (0 : Fin 2)) airyPde := fun u _ z _ _ ↦ by
  rw [prolong3Action_airyPde]; simp

/-- Positive witness: amplitude scaling `u ∂_u = fieldScale 2` is an on-shell Lie point symmetry
of the 1+1D Airy equation `u_t + u_{xxx} = 0`. -/
theorem isScalarPde3SymmetryOn_fieldScale_airy :
    IsScalarPde3SymmetryOn (Set.univ : Set ((Fin 2 → ℝ) × ℝ))
      (ScalarPdeVectorField.fieldScale 2) airyPde := fun u _ z _ hH ↦ by
  rw [prolong3Action_airyPde]; simpa [airyPde_def] using hH

/-- Negative witness: `t^2 ∂_u = (z 1)^2 ∂_u` is not an on-shell Lie point symmetry of the 1+1D
Airy equation `u_t + u_{xxx} = 0`. -/
theorem not_isScalarPde3SymmetryOn_timeSq_airy :
    ¬ IsScalarPde3SymmetryOn (Set.univ : Set ((Fin 2 → ℝ) × ℝ))
      ⟨fun _ _ ↦ 0, fun z _ ↦ (z 1) ^ 2⟩ airyPde := by
  intro h
  let X : ScalarPdeVectorField 2 := ⟨fun _ _ ↦ 0, fun z _ ↦ (z 1) ^ 2⟩
  let z₀ : Fin 2 → ℝ := fun k ↦ if k = 1 then 1 else 0
  have hjet : jet3Ext (0 : (Fin 2 → ℝ) → ℝ) z₀ =
      (z₀, 0, (fun _ ↦ 0), (fun _ _ ↦ 0), (fun _ _ _ ↦ 0)) := by
    rw [jet3Ext_def]
    refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ ?_)))
    · funext i; simp
    · funext i j; simp [show spatialPartial j (0 : (Fin 2 → ℝ) → ℝ) = 0 from
        funext fun w ↦ spatialPartial_zero j w]
    · funext i j k
      simp [show spatialPartial k (0 : (Fin 2 → ℝ) → ℝ) = 0 from
        funext fun w ↦ spatialPartial_zero k w,
        show spatialPartial j (0 : (Fin 2 → ℝ) → ℝ) = 0 from
        funext fun w ↦ spatialPartial_zero j w]
  have h0 := h (0 : (Fin 2 → ℝ) → ℝ) contDiff_const z₀ (Set.mem_univ _)
    (by rw [hjet]; simp [airyPde_def])
  rw [prolong3Action_airyPde, hjet] at h0
  have hsm : ContDiff ℝ ∞ (fun w : Fin 2 → ℝ ↦ (w 1) ^ 2) :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).contDiff).pow 2
  have hD1 : (fun q : (Fin 2 → ℝ) × ℝ ↦ X.eta q.1 q.2) = fun q ↦ (q.1 1) ^ 2 := rfl
  have hXxi : ∀ m : Fin 2, (fun q : (Fin 2 → ℝ) × ℝ ↦ X.xi q.1 q.2 m) = 0 := fun _ ↦ rfl
  have hp1 : X.prolong1 z₀ 0 (fun _ ↦ 0) 1 = 2 := by
    rw [ScalarPdeVectorField.prolong1_def]
    simp only [hXxi, pdeTotalDeriv1_zero, mul_zero, Finset.sum_const_zero, sub_zero, hD1,
      pdeTotalDeriv1_fst_only 1 (hsm.differentiable (by simp) z₀)]
    have h1 := spatialPartial_pow (p := 2) 1 2
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).differentiableAt
        (x := z₀))
    change spatialPartial 1 (fun w : Fin 2 → ℝ ↦ w 1 ^ 2) z₀ = 2
    rw [show (fun w : Fin 2 → ℝ ↦ w 1 ^ 2) =
      fun w ↦ (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1 w) ^ 2 from rfl, h1]
    have hcoord : spatialPartial 1
        (⇑(ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1)) z₀ = 1 :=
      spatialPartial_coord_self 1 z₀
    rw [hcoord]; simp [z₀]
  have hp3 : X.prolong3 z₀ 0 (fun _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ _ ↦ 0) 0 0 0 = 0 := by
    have hsp0 : ∀ y : Fin 2 → ℝ, spatialPartial 0 (fun w : Fin 2 → ℝ ↦ (w 1) ^ 2) y = 0 :=
      fun y ↦ by
        have h1 := spatialPartial_pow (p := 2) 0 2
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).differentiableAt
            (x := y))
        change spatialPartial 0 (fun w : Fin 2 → ℝ ↦ w 1 ^ 2) y = 0
        rw [show (fun w : Fin 2 → ℝ ↦ w 1 ^ 2) =
          fun w ↦ (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1 w) ^ 2 from rfl,
          h1]
        have hz : spatialPartial 0
            (⇑(ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1)) y = 0 := by
          change spatialPartial 0 (fun w : Fin 2 → ℝ ↦ w 1) y = 0
          simp [spatialPartial_coord]
        rw [hz]; ring
    have hp1_fn : (fun q : ScalarJet1 2 ↦ X.prolong1 q.1 q.2.1 q.2.2 0) = 0 := by
      funext q; rw [ScalarPdeVectorField.prolong1_def]
      simp only [hXxi, pdeTotalDeriv1_zero, mul_zero, Finset.sum_const_zero, sub_zero, hD1,
        pdeTotalDeriv1_fst_only 0 (hsm.differentiable (by simp) q.1), hsp0 q.1]
      rfl
    have hp2_fn : (fun q : ScalarJet2 2 ↦ X.prolong2 q.1 q.2.1 q.2.2.1 q.2.2.2 0 0) = 0 := by
      funext q; rw [ScalarPdeVectorField.prolong2_def]; simp [hXxi, hp1_fn]
    rw [ScalarPdeVectorField.prolong3_def]; simp [hXxi, hp2_fn]
  rw [hp1, hp3] at h0
  norm_num at h0

end AiryWitnesses

end Manifold
