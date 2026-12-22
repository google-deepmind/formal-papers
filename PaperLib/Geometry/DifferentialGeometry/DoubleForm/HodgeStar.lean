module

public import PaperLib.Geometry.DifferentialGeometry.DoubleForm.Basic
public import TauCeti.Analysis.InnerProductSpace.HodgeStar.Isometry
public import TauCeti.Analysis.InnerProductSpace.TensorProduct.Basic

import TauCeti.LinearAlgebra.ExteriorPower.WedgePairing

/-!
# Hodge Star Operators on Bi-Forms and Double Forms

Given finite-dimensional real inner product spaces `V` and `W` equipped with orientations `oV` and
`oW`, the pointwise Hodge star operators on `⋀[ℝ]^r V` and `⋀[ℝ]^s W` induce three linear
isometric equivalences on `(r, s)`-bi-forms `BiForm ℝ V W r s = (⋀[ℝ]^r V) ⊗[ℝ] (⋀[ℝ]^s W)`:

* `DifferentialGeometry.BiForm.hodgeStarLeft oV hr`: applies `oV.hodgeStar hr` on the left factor.
* `DifferentialGeometry.BiForm.hodgeStarRight oW hs`: applies `oW.hodgeStar hs` on the right
  factor.
* `DifferentialGeometry.BiForm.hodgeStar oV oW hr hs`: the total Hodge star
  `oV.hodgeStar hr ⊗ oW.hodgeStar hs`, commuting with factor transposition
  (`BiForm.swap_hodgeStar`) and satisfying the duality pairing `⟪⋆T₁, T₂⟫ = vol(T₁ ∧ T₂)`
  (`BiForm.inner_hodgeStar_apply`).

On double forms `DoubleForm ℝ V r s = BiForm ℝ V V r s`, reversing the orientation on `V` negates
both tensor factors simultaneously, so the total Hodge star
`DifferentialGeometry.DoubleForm.hodgeStar` is canonically independent of orientation
(`DoubleForm.hodgeStar_eq_biForm_hodgeStar`), commutes with `DoubleForm.transpose`
(`DoubleForm.hodgeStar_transpose`), preserves curvature structures
(`DoubleForm.IsCurvatureStructure.hodgeStar`), and is an isometric involution whenever `r + s` is
even (`DoubleForm.hodgeStar_hodgeStar_of_even`).

## Main definitions

* `DifferentialGeometry.BiForm.hodgeStarLeft`: left Hodge star on `BiForm ℝ V W r₁ s`.
* `DifferentialGeometry.BiForm.hodgeStarRight`: right Hodge star on `BiForm ℝ V W r s₁`.
* `DifferentialGeometry.BiForm.volumeEquiv`: volume trivialization on top-degree bi-forms.
* `DifferentialGeometry.BiForm.hodgeStar`: total Hodge star on `BiForm ℝ V W r₁ s₁`.
* `DifferentialGeometry.DoubleForm.hodgeStar`: canonical orientation-independent Hodge star on
  `DoubleForm ℝ V r₁ s₁`.

## Main results

* `Orientation.volumeEquiv_ofEq_wedge`: identifies `oV.volumeEquiv` after degree transport of a
  wedge with `exteriorPower.wedgePairing oV.volumeEquiv`.
* `DifferentialGeometry.BiForm.hodgeStar_eq_hodgeStarLeft_comp_hodgeStarRight`,
  `DifferentialGeometry.BiForm.hodgeStar_eq_hodgeStarRight_comp_hodgeStarLeft`,
  `DifferentialGeometry.BiForm.hodgeStarLeft_hodgeStarRight_comm`: factorization and commutation
  of the left and right Hodge stars.
* `DifferentialGeometry.BiForm.hodgeStar_hodgeStar`,
  `DifferentialGeometry.BiForm.hodgeStar_hodgeStar_of_even`: square formula
  `⋆⋆T = (-1) ^ (r₁ * r₂ + s₁ * s₂) • T` and involution in even total middle degree.
* `DifferentialGeometry.BiForm.inner_hodgeStar_apply`,
  `DifferentialGeometry.BiForm.volumeEquiv_wedge_hodgeStar`: wedge characterization
  `⟪⋆T₁, T₂⟫ = vol(T₁ ∧ T₂)` and `vol(T₁ ∧ ⋆T₂) = ⟪T₁, T₂⟫`.
* `DifferentialGeometry.DoubleForm.hodgeStar_eq_biForm_hodgeStar`: orientation-independence of
  `DoubleForm.hodgeStar`.
* `DifferentialGeometry.DoubleForm.hodgeStar_transpose`,
  `DifferentialGeometry.DoubleForm.IsCurvatureStructure.hodgeStar`: compatibility with
  transposition and preservation of curvature structures.

## References

* Brian Klatt, *A Generalization of Thorpe's Inequality*, arXiv:2106.13848 (2021) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open Module exteriorPower
open scoped TensorProduct RealInnerProductSpace

namespace Orientation

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {m : ℕ} [Fact (Module.finrank ℝ V = m)] (oV : Orientation ℝ V (Fin m))

/-- Applying `Orientation.volumeEquiv` after degree transport of a complementary-degree wedge
product equals `exteriorPower.wedgePairing oV.volumeEquiv`. -/
theorem volumeEquiv_ofEq_wedge {k l : ℕ} (hkl : k + l = Module.finrank ℝ V)
    (x : ⋀[ℝ]^k V) (y : ⋀[ℝ]^l V) :
    oV.volumeEquiv
        (LinearEquiv.ofEq (⋀[ℝ]^(k + l) V) (⋀[ℝ]^(Module.finrank ℝ V) V)
          (congrArg (fun d ↦ ⋀[ℝ]^d V) hkl) (exteriorPower.wedge ℝ V k l x y)) =
      exteriorPower.wedgePairing oV.volumeEquiv hkl x y := by
  have hcoe :
      ((LinearEquiv.ofEq (⋀[ℝ]^(k + l) V) (⋀[ℝ]^(Module.finrank ℝ V) V)
          (congrArg (fun d ↦ ⋀[ℝ]^d V) hkl)
          (exteriorPower.wedge ℝ V k l x y) : ⋀[ℝ]^(Module.finrank ℝ V) V) :
        ExteriorAlgebra ℝ V) =
        (x : ExteriorAlgebra ℝ V) * y := by
    have h1 : ∀ {d e : ℕ} (hde : d = e) (w : ⋀[ℝ]^d V),
        ((LinearEquiv.ofEq (⋀[ℝ]^d V) (⋀[ℝ]^e V) (congrArg (fun n ↦ ⋀[ℝ]^n V) hde) w :
            ⋀[ℝ]^e V) : ExteriorAlgebra ℝ V) = w := by
      rintro d e rfl w; rfl
    rw [h1 hkl, exteriorPower.coe_wedge]
  exact (exteriorPower.wedgePairing_apply_eq_of_coe_mul_eq oV.volumeEquiv hkl x y _
    hcoe.symm).symm

end Orientation

namespace DifferentialGeometry

namespace BiForm

section LeftHodgeStar

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {m : ℕ} [Fact (Module.finrank ℝ V = m)] [AddCommGroup W] [Module ℝ W]

/-- The left Hodge star on `(r₁, s)`-bi-forms, acting by `oV.hodgeStar hr` on the first exterior
power factor and the identity on the second. -/
def hodgeStarLeft (oV : Orientation ℝ V (Fin m)) {r₁ r₂ s : ℕ}
    (hr : r₁ + r₂ = Module.finrank ℝ V) :
    BiForm ℝ V W r₁ s ≃ₗ[ℝ] BiForm ℝ V W r₂ s :=
  TensorProduct.congr (oV.hodgeStar hr) (LinearEquiv.refl ℝ (⋀[ℝ]^s W))

/-- Definitional unfolding of `BiForm.hodgeStarLeft`. -/
theorem hodgeStarLeft_def (oV : Orientation ℝ V (Fin m)) {r₁ r₂ s : ℕ}
    (hr : r₁ + r₂ = Module.finrank ℝ V) :
    (hodgeStarLeft oV hr : BiForm ℝ V W r₁ s ≃ₗ[ℝ] BiForm ℝ V W r₂ s) =
      TensorProduct.congr (oV.hodgeStar hr) (LinearEquiv.refl ℝ (⋀[ℝ]^s W)) := by rfl

/-- Action of `BiForm.hodgeStarLeft` on a pure tensor. -/
@[simp, grind =]
theorem hodgeStarLeft_tmul (oV : Orientation ℝ V (Fin m)) {r₁ r₂ s : ℕ}
    (hr : r₁ + r₂ = Module.finrank ℝ V) (x : ⋀[ℝ]^r₁ V) (y : ⋀[ℝ]^s W) :
    hodgeStarLeft oV hr (x ⊗ₜ[ℝ] y) = oV.hodgeStar hr x ⊗ₜ[ℝ] y := by rfl

/-- Applying the left Hodge star twice scales by `(-1 : ℝ) ^ (r₁ * r₂)`. -/
theorem hodgeStarLeft_hodgeStarLeft (oV : Orientation ℝ V (Fin m)) {r₁ r₂ s : ℕ}
    (hr₁ : r₁ + r₂ = Module.finrank ℝ V) (hr₂ : r₂ + r₁ = Module.finrank ℝ V)
    (T : BiForm ℝ V W r₁ s) :
    hodgeStarLeft oV hr₂ (hodgeStarLeft oV hr₁ T) = (-1 : ℝ) ^ (r₁ * r₂) • T := by
  induction T using TensorProduct.inductionOn with
  | tmul x y =>
    rw [hodgeStarLeft_tmul, hodgeStarLeft_tmul, oV.hodgeStar_hodgeStar hr₁ hr₂,
      TensorProduct.smul_tmul']
  | add T₁ T₂ h₁ h₂ => simp only [map_add, smul_add, h₁, h₂]

/-- In an even left middle degree, `BiForm.hodgeStarLeft` is an involution. -/
@[simp]
theorem hodgeStarLeft_hodgeStarLeft_of_even (oV : Orientation ℝ V (Fin m)) {r s : ℕ}
    (hr : Even r) (hrr : r + r = Module.finrank ℝ V) (T : BiForm ℝ V W r s) :
    hodgeStarLeft oV hrr (hodgeStarLeft oV hrr T) = T := by
  rw [hodgeStarLeft_hodgeStarLeft, (hr.mul_right r).neg_one_pow, one_smul]

/-- Reversing the orientation on the left factor negates `BiForm.hodgeStarLeft`. -/
@[simp]
theorem hodgeStarLeft_neg_orientation (oV : Orientation ℝ V (Fin m)) {r₁ r₂ s : ℕ}
    (hr : r₁ + r₂ = Module.finrank ℝ V) (T : BiForm ℝ V W r₁ s) :
    hodgeStarLeft (-oV) hr T = -hodgeStarLeft oV hr T := by
  induction T using TensorProduct.inductionOn with
  | tmul x y =>
    rw [hodgeStarLeft_tmul, hodgeStarLeft_tmul, Orientation.hodgeStar_neg_orientation,
      TensorProduct.neg_tmul]
  | add T₁ T₂ h₁ h₂ => simp only [map_add, neg_add, h₁, h₂]

end LeftHodgeStar

section RightHodgeStar

variable {V W : Type*} [AddCommGroup V] [Module ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {n : ℕ} [Fact (Module.finrank ℝ W = n)]

/-- The right Hodge star on `(r, s₁)`-bi-forms, acting by the identity on the first exterior
power factor and `oW.hodgeStar hs` on the second. -/
def hodgeStarRight (oW : Orientation ℝ W (Fin n)) {r s₁ s₂ : ℕ}
    (hs : s₁ + s₂ = Module.finrank ℝ W) :
    BiForm ℝ V W r s₁ ≃ₗ[ℝ] BiForm ℝ V W r s₂ :=
  TensorProduct.congr (LinearEquiv.refl ℝ (⋀[ℝ]^r V)) (oW.hodgeStar hs)

/-- Definitional unfolding of `BiForm.hodgeStarRight`. -/
theorem hodgeStarRight_def (oW : Orientation ℝ W (Fin n)) {r s₁ s₂ : ℕ}
    (hs : s₁ + s₂ = Module.finrank ℝ W) :
    (hodgeStarRight oW hs : BiForm ℝ V W r s₁ ≃ₗ[ℝ] BiForm ℝ V W r s₂) =
      TensorProduct.congr (LinearEquiv.refl ℝ (⋀[ℝ]^r V)) (oW.hodgeStar hs) := by rfl

/-- Action of `BiForm.hodgeStarRight` on a pure tensor. -/
@[simp, grind =]
theorem hodgeStarRight_tmul (oW : Orientation ℝ W (Fin n)) {r s₁ s₂ : ℕ}
    (hs : s₁ + s₂ = Module.finrank ℝ W) (x : ⋀[ℝ]^r V) (y : ⋀[ℝ]^s₁ W) :
    hodgeStarRight oW hs (x ⊗ₜ[ℝ] y) = x ⊗ₜ[ℝ] oW.hodgeStar hs y := by rfl

/-- Applying the right Hodge star twice scales by `(-1 : ℝ) ^ (s₁ * s₂)`. -/
theorem hodgeStarRight_hodgeStarRight (oW : Orientation ℝ W (Fin n)) {r s₁ s₂ : ℕ}
    (hs₁ : s₁ + s₂ = Module.finrank ℝ W) (hs₂ : s₂ + s₁ = Module.finrank ℝ W)
    (T : BiForm ℝ V W r s₁) :
    hodgeStarRight oW hs₂ (hodgeStarRight oW hs₁ T) = (-1 : ℝ) ^ (s₁ * s₂) • T := by
  induction T using TensorProduct.inductionOn with
  | tmul x y =>
    rw [hodgeStarRight_tmul, hodgeStarRight_tmul, oW.hodgeStar_hodgeStar hs₁ hs₂,
      TensorProduct.tmul_smul]
  | add T₁ T₂ h₁ h₂ => simp only [map_add, smul_add, h₁, h₂]

/-- In an even right middle degree, `BiForm.hodgeStarRight` is an involution. -/
@[simp]
theorem hodgeStarRight_hodgeStarRight_of_even (oW : Orientation ℝ W (Fin n)) {r s : ℕ}
    (hs : Even s) (hss : s + s = Module.finrank ℝ W) (T : BiForm ℝ V W r s) :
    hodgeStarRight oW hss (hodgeStarRight oW hss T) = T := by
  rw [hodgeStarRight_hodgeStarRight, (hs.mul_right s).neg_one_pow, one_smul]

/-- Reversing the orientation on the right factor negates `BiForm.hodgeStarRight`. -/
@[simp]
theorem hodgeStarRight_neg_orientation (oW : Orientation ℝ W (Fin n)) {r s₁ s₂ : ℕ}
    (hs : s₁ + s₂ = Module.finrank ℝ W) (T : BiForm ℝ V W r s₁) :
    hodgeStarRight (-oW) hs T = -hodgeStarRight oW hs T := by
  induction T using TensorProduct.inductionOn with
  | tmul x y =>
    rw [hodgeStarRight_tmul, hodgeStarRight_tmul, Orientation.hodgeStar_neg_orientation,
      TensorProduct.tmul_neg]
  | add T₁ T₂ h₁ h₂ =>
    rw [map_add, map_add, h₁, h₂]
    abel

end RightHodgeStar

section SwapLeftRight

/-- `BiForm.swap` intertwines `BiForm.hodgeStarLeft` with `BiForm.hodgeStarRight`. -/
theorem swap_hodgeStarLeft {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {m : ℕ} [Fact (Module.finrank ℝ V = m)]
    [AddCommGroup W] [Module ℝ W] (oV : Orientation ℝ V (Fin m)) {r₁ r₂ s : ℕ}
    (hr : r₁ + r₂ = Module.finrank ℝ V) (T : BiForm ℝ V W r₁ s) :
    swap ℝ V W r₂ s (hodgeStarLeft oV hr T) = hodgeStarRight oV hr (swap ℝ V W r₁ s T) := by
  induction T using TensorProduct.inductionOn with
  | tmul x y => simp
  | add T₁ T₂ h₁ h₂ => simp only [map_add, h₁, h₂]

/-- `BiForm.swap` intertwines `BiForm.hodgeStarRight` with `BiForm.hodgeStarLeft`. -/
theorem swap_hodgeStarRight {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {n : ℕ} [Fact (Module.finrank ℝ W = n)] (oW : Orientation ℝ W (Fin n)) {r s₁ s₂ : ℕ}
    (hs : s₁ + s₂ = Module.finrank ℝ W) (T : BiForm ℝ V W r s₁) :
    swap ℝ V W r s₂ (hodgeStarRight oW hs T) = hodgeStarLeft oW hs (swap ℝ V W r s₁ T) := by
  induction T using TensorProduct.inductionOn with
  | tmul x y => simp
  | add T₁ T₂ h₁ h₂ => simp only [map_add, h₁, h₂]

end SwapLeftRight

section MetricLeftRight

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

/-- `BiForm.hodgeStarLeft` preserves the tensor inner product on bi-forms. -/
@[simp]
theorem inner_hodgeStarLeft_hodgeStarLeft {m : ℕ} [Fact (Module.finrank ℝ V = m)]
    (oV : Orientation ℝ V (Fin m)) {r₁ r₂ s : ℕ} (hr : r₁ + r₂ = Module.finrank ℝ V)
    (T₁ T₂ : BiForm ℝ V W r₁ s) :
    ⟪hodgeStarLeft oV hr T₁, hodgeStarLeft oV hr T₂⟫ = ⟪T₁, T₂⟫ := by
  induction T₁ using TensorProduct.inductionOn with
  | tmul x₁ y₁ =>
    induction T₂ using TensorProduct.inductionOn with
    | tmul x₂ y₂ =>
      rw [hodgeStarLeft_tmul, hodgeStarLeft_tmul, TensorProduct.inner_tmul,
        TensorProduct.inner_tmul, oV.inner_hodgeStar_hodgeStar]
    | add T₂ T₂' h₂ h₂' => simp only [map_add, inner_add_right, h₂, h₂']
  | add T₁ T₁' h₁ h₁' => simp only [map_add, inner_add_left, h₁, h₁']

/-- In an even left middle degree, `BiForm.hodgeStarLeft` is symmetric. -/
theorem isSymmetric_hodgeStarLeft_of_even {m : ℕ} [Fact (Module.finrank ℝ V = m)]
    (oV : Orientation ℝ V (Fin m)) {r s : ℕ} (hr : Even r)
    (hrr : r + r = Module.finrank ℝ V) :
    (hodgeStarLeft (W := W) (s := s) oV hrr :
        BiForm ℝ V W r s →ₗ[ℝ] BiForm ℝ V W r s).IsSymmetric :=
  fun T₁ T₂ ↦ by
    conv_lhs => rw [← hodgeStarLeft_hodgeStarLeft_of_even oV hr hrr T₂]
    exact inner_hodgeStarLeft_hodgeStarLeft oV hrr T₁ (hodgeStarLeft oV hrr T₂)

/-- `BiForm.hodgeStarRight` preserves the tensor inner product on bi-forms. -/
@[simp]
theorem inner_hodgeStarRight_hodgeStarRight {n : ℕ} [Fact (Module.finrank ℝ W = n)]
    (oW : Orientation ℝ W (Fin n)) {r s₁ s₂ : ℕ} (hs : s₁ + s₂ = Module.finrank ℝ W)
    (T₁ T₂ : BiForm ℝ V W r s₁) :
    ⟪hodgeStarRight oW hs T₁, hodgeStarRight oW hs T₂⟫ = ⟪T₁, T₂⟫ := by
  induction T₁ using TensorProduct.inductionOn with
  | tmul x₁ y₁ =>
    induction T₂ using TensorProduct.inductionOn with
    | tmul x₂ y₂ =>
      rw [hodgeStarRight_tmul, hodgeStarRight_tmul, TensorProduct.inner_tmul,
        TensorProduct.inner_tmul, oW.inner_hodgeStar_hodgeStar]
    | add T₂ T₂' h₂ h₂' => simp only [map_add, inner_add_right, h₂, h₂']
  | add T₁ T₁' h₁ h₁' => simp only [map_add, inner_add_left, h₁, h₁']

/-- In an even right middle degree, `BiForm.hodgeStarRight` is symmetric. -/
theorem isSymmetric_hodgeStarRight_of_even {n : ℕ} [Fact (Module.finrank ℝ W = n)]
    (oW : Orientation ℝ W (Fin n)) {r s : ℕ} (hs : Even s)
    (hss : s + s = Module.finrank ℝ W) :
    (hodgeStarRight (V := V) (r := r) oW hss :
        BiForm ℝ V W r s →ₗ[ℝ] BiForm ℝ V W r s).IsSymmetric :=
  fun T₁ T₂ ↦ by
    conv_lhs => rw [← hodgeStarRight_hodgeStarRight_of_even oW hs hss T₂]
    exact inner_hodgeStarRight_hodgeStarRight oW hss T₁ (hodgeStarRight oW hss T₂)

end MetricLeftRight

section TotalHodgeStar

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {m n : ℕ} [Fact (Module.finrank ℝ V = m)] [Fact (Module.finrank ℝ W = n)]

/-- The oriented volume trivialization on top-degree bi-forms
`BiForm ℝ V W (Module.finrank ℝ V) (Module.finrank ℝ W) ≃ₗ[ℝ] ℝ`. -/
def volumeEquiv (oV : Orientation ℝ V (Fin m)) (oW : Orientation ℝ W (Fin n)) :
    BiForm ℝ V W (Module.finrank ℝ V) (Module.finrank ℝ W) ≃ₗ[ℝ] ℝ :=
  (TensorProduct.congr oV.volumeEquiv oW.volumeEquiv).trans (TensorProduct.lid ℝ ℝ)

/-- Definitional unfolding of `BiForm.volumeEquiv`. -/
theorem volumeEquiv_def (oV : Orientation ℝ V (Fin m)) (oW : Orientation ℝ W (Fin n)) :
    volumeEquiv oV oW =
      (TensorProduct.congr oV.volumeEquiv oW.volumeEquiv).trans (TensorProduct.lid ℝ ℝ) := by
  rfl

/-- Action of `BiForm.volumeEquiv` on a pure tensor. -/
@[simp, grind =]
theorem volumeEquiv_tmul (oV : Orientation ℝ V (Fin m)) (oW : Orientation ℝ W (Fin n))
    (x : ⋀[ℝ]^(Module.finrank ℝ V) V) (y : ⋀[ℝ]^(Module.finrank ℝ W) W) :
    volumeEquiv oV oW (x ⊗ₜ[ℝ] y) = oV.volumeEquiv x * oW.volumeEquiv y := by
  simp [volumeEquiv_def]

/-- The total Hodge star on `(r₁, s₁)`-bi-forms, acting simultaneously on both exterior power
factors via `oV.hodgeStar hr` and `oW.hodgeStar hs`. -/
def hodgeStar (oV : Orientation ℝ V (Fin m)) (oW : Orientation ℝ W (Fin n))
    {r₁ r₂ s₁ s₂ : ℕ} (hr : r₁ + r₂ = Module.finrank ℝ V) (hs : s₁ + s₂ = Module.finrank ℝ W) :
    BiForm ℝ V W r₁ s₁ ≃ₗ[ℝ] BiForm ℝ V W r₂ s₂ :=
  TensorProduct.congr (oV.hodgeStar hr) (oW.hodgeStar hs)

/-- Definitional unfolding of `BiForm.hodgeStar`. -/
theorem hodgeStar_def (oV : Orientation ℝ V (Fin m)) (oW : Orientation ℝ W (Fin n))
    {r₁ r₂ s₁ s₂ : ℕ} (hr : r₁ + r₂ = Module.finrank ℝ V) (hs : s₁ + s₂ = Module.finrank ℝ W) :
    (hodgeStar oV oW hr hs : BiForm ℝ V W r₁ s₁ ≃ₗ[ℝ] BiForm ℝ V W r₂ s₂) =
      TensorProduct.congr (oV.hodgeStar hr) (oW.hodgeStar hs) := by rfl

/-- Action of `BiForm.hodgeStar` on a pure tensor. -/
@[simp, grind =]
theorem hodgeStar_tmul (oV : Orientation ℝ V (Fin m)) (oW : Orientation ℝ W (Fin n))
    {r₁ r₂ s₁ s₂ : ℕ} (hr : r₁ + r₂ = Module.finrank ℝ V) (hs : s₁ + s₂ = Module.finrank ℝ W)
    (x : ⋀[ℝ]^r₁ V) (y : ⋀[ℝ]^s₁ W) :
    hodgeStar oV oW hr hs (x ⊗ₜ[ℝ] y) = oV.hodgeStar hr x ⊗ₜ[ℝ] oW.hodgeStar hs y := by rfl

/-- Factorization of `BiForm.hodgeStar` as `hodgeStarLeft` after `hodgeStarRight`. -/
theorem hodgeStar_eq_hodgeStarLeft_comp_hodgeStarRight
    (oV : Orientation ℝ V (Fin m)) (oW : Orientation ℝ W (Fin n)) {r₁ r₂ s₁ s₂ : ℕ}
    (hr : r₁ + r₂ = Module.finrank ℝ V) (hs : s₁ + s₂ = Module.finrank ℝ W) :
    (hodgeStar oV oW hr hs : BiForm ℝ V W r₁ s₁ ≃ₗ[ℝ] BiForm ℝ V W r₂ s₂) =
      (hodgeStarRight oW hs).trans (hodgeStarLeft oV hr) := by
  refine LinearEquiv.ext fun T ↦ ?_
  induction T using TensorProduct.inductionOn with
  | tmul x y => simp
  | add T₁ T₂ h₁ h₂ => simp only [map_add, LinearEquiv.trans_apply, h₁, h₂]

/-- Factorization of `BiForm.hodgeStar` as `hodgeStarRight` after `hodgeStarLeft`. -/
theorem hodgeStar_eq_hodgeStarRight_comp_hodgeStarLeft
    (oV : Orientation ℝ V (Fin m)) (oW : Orientation ℝ W (Fin n)) {r₁ r₂ s₁ s₂ : ℕ}
    (hr : r₁ + r₂ = Module.finrank ℝ V) (hs : s₁ + s₂ = Module.finrank ℝ W) :
    (hodgeStar oV oW hr hs : BiForm ℝ V W r₁ s₁ ≃ₗ[ℝ] BiForm ℝ V W r₂ s₂) =
      (hodgeStarLeft oV hr).trans (hodgeStarRight oW hs) := by
  refine LinearEquiv.ext fun T ↦ ?_
  induction T using TensorProduct.inductionOn with
  | tmul x y => simp
  | add T₁ T₂ h₁ h₂ => simp only [map_add, LinearEquiv.trans_apply, h₁, h₂]

/-- The left and right Hodge star operators commute on bi-forms. -/
theorem hodgeStarLeft_hodgeStarRight_comm
    (oV : Orientation ℝ V (Fin m)) (oW : Orientation ℝ W (Fin n)) {r₁ r₂ s₁ s₂ : ℕ}
    (hr : r₁ + r₂ = Module.finrank ℝ V) (hs : s₁ + s₂ = Module.finrank ℝ W)
    (T : BiForm ℝ V W r₁ s₁) :
    hodgeStarLeft oV hr (hodgeStarRight oW hs T) =
      hodgeStarRight oW hs (hodgeStarLeft oV hr T) := by
  rw [← LinearEquiv.trans_apply, ← hodgeStar_eq_hodgeStarLeft_comp_hodgeStarRight,
    hodgeStar_eq_hodgeStarRight_comp_hodgeStarLeft, LinearEquiv.trans_apply]

/-- Applying the total Hodge star twice scales by `(-1 : ℝ) ^ (r₁ * r₂ + s₁ * s₂)`. -/
theorem hodgeStar_hodgeStar (oV : Orientation ℝ V (Fin m)) (oW : Orientation ℝ W (Fin n))
    {r₁ r₂ s₁ s₂ : ℕ} (hr₁ : r₁ + r₂ = Module.finrank ℝ V) (hr₂ : r₂ + r₁ = Module.finrank ℝ V)
    (hs₁ : s₁ + s₂ = Module.finrank ℝ W) (hs₂ : s₂ + s₁ = Module.finrank ℝ W)
    (T : BiForm ℝ V W r₁ s₁) :
    hodgeStar oV oW hr₂ hs₂ (hodgeStar oV oW hr₁ hs₁ T) =
      (-1 : ℝ) ^ (r₁ * r₂ + s₁ * s₂) • T := by
  induction T using TensorProduct.inductionOn with
  | tmul x y =>
    rw [hodgeStar_tmul, hodgeStar_tmul, oV.hodgeStar_hodgeStar hr₁ hr₂,
      oW.hodgeStar_hodgeStar hs₁ hs₂, ← TensorProduct.smul_tmul', TensorProduct.tmul_smul,
      smul_smul, ← pow_add]
  | add T₁ T₂ h₁ h₂ => simp only [map_add, smul_add, h₁, h₂]

/-- In middle degrees with `r + s` even, `BiForm.hodgeStar` is an involution. -/
@[simp]
theorem hodgeStar_hodgeStar_of_even (oV : Orientation ℝ V (Fin m)) (oW : Orientation ℝ W (Fin n))
    {r s : ℕ} (hrs : Even (r + s)) (hrr : r + r = Module.finrank ℝ V)
    (hss : s + s = Module.finrank ℝ W) (T : BiForm ℝ V W r s) :
    hodgeStar oV oW hrr hss (hodgeStar oV oW hrr hss T) = T := by
  have he : Even (r * r + s * s) := by
    simpa [Nat.even_add, Nat.even_mul] using hrs
  rw [hodgeStar_hodgeStar, he.neg_one_pow, one_smul]

/-- Reversing the orientation on the left factor negates `BiForm.hodgeStar`. -/
@[simp]
theorem hodgeStar_neg_orientation_left (oV : Orientation ℝ V (Fin m))
    (oW : Orientation ℝ W (Fin n)) {r₁ r₂ s₁ s₂ : ℕ}
    (hr : r₁ + r₂ = Module.finrank ℝ V) (hs : s₁ + s₂ = Module.finrank ℝ W)
    (T : BiForm ℝ V W r₁ s₁) :
    hodgeStar (-oV) oW hr hs T = -hodgeStar oV oW hr hs T := by
  induction T using TensorProduct.inductionOn with
  | tmul x y =>
    rw [hodgeStar_tmul, hodgeStar_tmul, Orientation.hodgeStar_neg_orientation,
      TensorProduct.neg_tmul]
  | add T₁ T₂ h₁ h₂ => simp only [map_add, neg_add, h₁, h₂]

/-- Reversing the orientation on the right factor negates `BiForm.hodgeStar`. -/
@[simp]
theorem hodgeStar_neg_orientation_right (oV : Orientation ℝ V (Fin m))
    (oW : Orientation ℝ W (Fin n)) {r₁ r₂ s₁ s₂ : ℕ}
    (hr : r₁ + r₂ = Module.finrank ℝ V) (hs : s₁ + s₂ = Module.finrank ℝ W)
    (T : BiForm ℝ V W r₁ s₁) :
    hodgeStar oV (-oW) hr hs T = -hodgeStar oV oW hr hs T := by
  induction T using TensorProduct.inductionOn with
  | tmul x y =>
    rw [hodgeStar_tmul, hodgeStar_tmul, Orientation.hodgeStar_neg_orientation,
      TensorProduct.tmul_neg]
  | add T₁ T₂ h₁ h₂ => simp only [map_add, neg_add, h₁, h₂]

/-- `BiForm.hodgeStar` preserves the tensor inner product on bi-forms. -/
@[simp]
theorem inner_hodgeStar_hodgeStar (oV : Orientation ℝ V (Fin m)) (oW : Orientation ℝ W (Fin n))
    {r₁ r₂ s₁ s₂ : ℕ} (hr : r₁ + r₂ = Module.finrank ℝ V) (hs : s₁ + s₂ = Module.finrank ℝ W)
    (T₁ T₂ : BiForm ℝ V W r₁ s₁) :
    ⟪hodgeStar oV oW hr hs T₁, hodgeStar oV oW hr hs T₂⟫ = ⟪T₁, T₂⟫ := by
  induction T₁ using TensorProduct.inductionOn with
  | tmul x₁ y₁ =>
    induction T₂ using TensorProduct.inductionOn with
    | tmul x₂ y₂ =>
      rw [hodgeStar_tmul, hodgeStar_tmul, TensorProduct.inner_tmul, TensorProduct.inner_tmul,
        oV.inner_hodgeStar_hodgeStar, oW.inner_hodgeStar_hodgeStar]
    | add T₂ T₂' h₂ h₂' => simp only [map_add, inner_add_right, h₂, h₂']
  | add T₁ T₁' h₁ h₁' => simp only [map_add, inner_add_left, h₁, h₁']

/-- In middle degrees with `r + s` even, `BiForm.hodgeStar` is symmetric. -/
theorem isSymmetric_hodgeStar_of_even (oV : Orientation ℝ V (Fin m))
    (oW : Orientation ℝ W (Fin n)) {r s : ℕ} (hrs : Even (r + s))
    (hrr : r + r = Module.finrank ℝ V) (hss : s + s = Module.finrank ℝ W) :
    (hodgeStar oV oW hrr hss : BiForm ℝ V W r s →ₗ[ℝ] BiForm ℝ V W r s).IsSymmetric :=
  fun T₁ T₂ ↦ by
    conv_lhs => rw [← hodgeStar_hodgeStar_of_even oV oW hrs hrr hss T₂]
    exact inner_hodgeStar_hodgeStar oV oW hrr hss T₁ (hodgeStar oV oW hrr hss T₂)

/-- `BiForm.swap` intertwines `BiForm.hodgeStar` with swapping the factors and orientations. -/
theorem swap_hodgeStar (oV : Orientation ℝ V (Fin m)) (oW : Orientation ℝ W (Fin n))
    {r₁ r₂ s₁ s₂ : ℕ} (hr : r₁ + r₂ = Module.finrank ℝ V) (hs : s₁ + s₂ = Module.finrank ℝ W)
    (T : BiForm ℝ V W r₁ s₁) :
    swap ℝ V W r₂ s₂ (hodgeStar oV oW hr hs T) =
      hodgeStar oW oV hs hr (swap ℝ V W r₁ s₁ T) := by
  induction T using TensorProduct.inductionOn with
  | tmul x y => simp
  | add T₁ T₂ h₁ h₂ => simp only [map_add, h₁, h₂]

/-- **Characterization of the bi-form Hodge star**: `⟪⋆T₁, T₂⟫ = vol(T₁ ∧ T₂)`. -/
theorem inner_hodgeStar_apply (oV : Orientation ℝ V (Fin m)) (oW : Orientation ℝ W (Fin n))
    {r₁ r₂ s₁ s₂ : ℕ} (hr : r₁ + r₂ = Module.finrank ℝ V) (hs : s₁ + s₂ = Module.finrank ℝ W)
    (T₁ : BiForm ℝ V W r₁ s₁) (T₂ : BiForm ℝ V W r₂ s₂) :
    ⟪hodgeStar oV oW hr hs T₁, T₂⟫ =
      volumeEquiv oV oW (ofEq hr hs (wedge ℝ V W r₁ s₁ r₂ s₂ T₁ T₂)) := by
  induction T₁ using TensorProduct.inductionOn with
  | tmul x₁ y₁ =>
    induction T₂ using TensorProduct.inductionOn with
    | tmul x₂ y₂ =>
      rw [hodgeStar_tmul, TensorProduct.inner_tmul, oV.inner_hodgeStar_apply,
        oW.inner_hodgeStar_apply, wedge_tmul, ofEq_tmul, volumeEquiv_tmul,
        oV.volumeEquiv_ofEq_wedge, oW.volumeEquiv_ofEq_wedge]
    | add T₂ T₂' h₂ h₂' =>
      simp only [inner_add_right, map_add, h₂, h₂']
  | add T₁ T₁' h₁ h₁' =>
    simp only [map_add, LinearMap.add_apply, inner_add_left, h₁, h₁']

/-- **Wedge characterization of the bi-form Hodge star**: `vol(T₁ ∧ ⋆T₂) = ⟪T₁, T₂⟫`. -/
theorem volumeEquiv_wedge_hodgeStar (oV : Orientation ℝ V (Fin m)) (oW : Orientation ℝ W (Fin n))
    {r₁ r₂ s₁ s₂ : ℕ} (hr : r₁ + r₂ = Module.finrank ℝ V) (hs : s₁ + s₂ = Module.finrank ℝ W)
    (T₁ T₂ : BiForm ℝ V W r₁ s₁) :
    volumeEquiv oV oW (ofEq hr hs (wedge ℝ V W r₁ s₁ r₂ s₂ T₁ (hodgeStar oV oW hr hs T₂))) =
      ⟪T₁, T₂⟫ := by
  rw [← inner_hodgeStar_apply, inner_hodgeStar_hodgeStar]

end TotalHodgeStar

end BiForm

namespace DoubleForm

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The canonical orientation-independent Hodge star on `(r₁, s₁)`-double forms on a
finite-dimensional real inner product space `V`. -/
def hodgeStar {r₁ r₂ s₁ s₂ : ℕ} (hr : r₁ + r₂ = Module.finrank ℝ V)
    (hs : s₁ + s₂ = Module.finrank ℝ V) :
    DoubleForm ℝ V r₁ s₁ ≃ₗ[ℝ] DoubleForm ℝ V r₂ s₂ :=
  let : Fact (Module.finrank ℝ V = Module.finrank ℝ V) := ⟨rfl⟩
  let o := (stdOrthonormalBasis ℝ V).toBasis.orientation
  BiForm.hodgeStar o o hr hs

/-- `DoubleForm.hodgeStar` agrees with `BiForm.hodgeStar o o` for every orientation `o` on `V`. -/
theorem hodgeStar_eq_biForm_hodgeStar {m : ℕ} [hm : Fact (Module.finrank ℝ V = m)]
    (o : Orientation ℝ V (Fin m)) {r₁ r₂ s₁ s₂ : ℕ}
    (hr : r₁ + r₂ = Module.finrank ℝ V) (hs : s₁ + s₂ = Module.finrank ℝ V) :
    hodgeStar hr hs = BiForm.hodgeStar o o hr hs := by
  cases hm with
  | mk hm' =>
    subst hm'
    let : Fact (Module.finrank ℝ V = Module.finrank ℝ V) := ⟨rfl⟩
    let oStd : Orientation ℝ V (Fin (Module.finrank ℝ V)) :=
      (stdOrthonormalBasis ℝ V).toBasis.orientation
    have hstd : (hodgeStar hr hs : DoubleForm ℝ V r₁ s₁ ≃ₗ[ℝ] DoubleForm ℝ V r₂ s₂) =
        BiForm.hodgeStar oStd oStd hr hs := by rfl
    rw [hstd]
    rcases Orientation.eq_or_eq_neg oStd o (Nat.card_fin _) with ho | ho
    · rw [ho]
    · rw [ho]
      ext T
      simp

/-- Action of `DoubleForm.hodgeStar` on a pure tensor with respect to any orientation `o`. -/
theorem hodgeStar_tmul {m : ℕ} [Fact (Module.finrank ℝ V = m)]
    (o : Orientation ℝ V (Fin m)) {r₁ r₂ s₁ s₂ : ℕ}
    (hr : r₁ + r₂ = Module.finrank ℝ V) (hs : s₁ + s₂ = Module.finrank ℝ V)
    (x : ⋀[ℝ]^r₁ V) (y : ⋀[ℝ]^s₁ V) :
    hodgeStar hr hs (x ⊗ₜ[ℝ] y) = o.hodgeStar hr x ⊗ₜ[ℝ] o.hodgeStar hs y := by
  rw [hodgeStar_eq_biForm_hodgeStar o hr hs, BiForm.hodgeStar_tmul]

/-- Applying `DoubleForm.hodgeStar` twice scales by `(-1 : ℝ) ^ (r₁ * r₂ + s₁ * s₂)`. -/
theorem hodgeStar_hodgeStar {r₁ r₂ s₁ s₂ : ℕ} (hr₁ : r₁ + r₂ = Module.finrank ℝ V)
    (hr₂ : r₂ + r₁ = Module.finrank ℝ V) (hs₁ : s₁ + s₂ = Module.finrank ℝ V)
    (hs₂ : s₂ + s₁ = Module.finrank ℝ V) (T : DoubleForm ℝ V r₁ s₁) :
    hodgeStar hr₂ hs₂ (hodgeStar hr₁ hs₁ T) = (-1 : ℝ) ^ (r₁ * r₂ + s₁ * s₂) • T := by
  let : Fact (Module.finrank ℝ V = Module.finrank ℝ V) := ⟨rfl⟩
  let o := (stdOrthonormalBasis ℝ V).toBasis.orientation
  rw [hodgeStar_eq_biForm_hodgeStar o hr₁ hs₁, hodgeStar_eq_biForm_hodgeStar o hr₂ hs₂,
    BiForm.hodgeStar_hodgeStar]

/-- In middle degrees with `r + s` even (for instance, on the diagonal `r = s`),
`DoubleForm.hodgeStar` is an involution. -/
@[simp]
theorem hodgeStar_hodgeStar_of_even {r s : ℕ} (hrs : Even (r + s))
    (hrr : r + r = Module.finrank ℝ V) (hss : s + s = Module.finrank ℝ V)
    (T : DoubleForm ℝ V r s) :
    hodgeStar hrr hss (hodgeStar hrr hss T) = T := by
  let : Fact (Module.finrank ℝ V = Module.finrank ℝ V) := ⟨rfl⟩
  let o := (stdOrthonormalBasis ℝ V).toBasis.orientation
  rw [hodgeStar_eq_biForm_hodgeStar o hrr hss, BiForm.hodgeStar_hodgeStar_of_even _ _ hrs]

/-- `DoubleForm.hodgeStar` commutes with `DoubleForm.transpose`. -/
theorem hodgeStar_transpose {r₁ r₂ s₁ s₂ : ℕ} (hr : r₁ + r₂ = Module.finrank ℝ V)
    (hs : s₁ + s₂ = Module.finrank ℝ V) (T : DoubleForm ℝ V r₁ s₁) :
    hodgeStar hs hr (transpose ℝ V r₁ s₁ T) = transpose ℝ V r₂ s₂ (hodgeStar hr hs T) := by
  let : Fact (Module.finrank ℝ V = Module.finrank ℝ V) := ⟨rfl⟩
  let o := (stdOrthonormalBasis ℝ V).toBasis.orientation
  rw [hodgeStar_eq_biForm_hodgeStar o hs hr, hodgeStar_eq_biForm_hodgeStar o hr hs,
    transpose_def, transpose_def, BiForm.swap_hodgeStar]

/-- `DoubleForm.hodgeStar` preserves the tensor inner product on double forms. -/
@[simp]
theorem inner_hodgeStar_hodgeStar {r₁ r₂ s₁ s₂ : ℕ} (hr : r₁ + r₂ = Module.finrank ℝ V)
    (hs : s₁ + s₂ = Module.finrank ℝ V) (T₁ T₂ : DoubleForm ℝ V r₁ s₁) :
    ⟪hodgeStar hr hs T₁, hodgeStar hr hs T₂⟫ = ⟪T₁, T₂⟫ := by
  let : Fact (Module.finrank ℝ V = Module.finrank ℝ V) := ⟨rfl⟩
  let o := (stdOrthonormalBasis ℝ V).toBasis.orientation
  rw [hodgeStar_eq_biForm_hodgeStar o hr hs, BiForm.inner_hodgeStar_hodgeStar]

/-- In middle degrees with `r + s` even, `DoubleForm.hodgeStar` is symmetric. -/
theorem isSymmetric_hodgeStar_of_even {r s : ℕ} (hrs : Even (r + s))
    (hrr : r + r = Module.finrank ℝ V) (hss : s + s = Module.finrank ℝ V) :
    (hodgeStar hrr hss : DoubleForm ℝ V r s →ₗ[ℝ] DoubleForm ℝ V r s).IsSymmetric :=
  fun T₁ T₂ ↦ by
    conv_lhs => rw [← hodgeStar_hodgeStar_of_even hrs hrr hss T₂]
    exact inner_hodgeStar_hodgeStar hrr hss T₁ (hodgeStar hrr hss T₂)

/-- `DoubleForm.hodgeStar` preserves curvature structures. -/
theorem IsCurvatureStructure.hodgeStar {r₁ r₂ : ℕ} (hr : r₁ + r₂ = Module.finrank ℝ V)
    {T : DoubleForm ℝ V r₁ r₁} (hT : T.IsCurvatureStructure) :
    (DoubleForm.hodgeStar hr hr T).IsCurvatureStructure := by
  rw [isCurvatureStructure_iff] at hT ⊢
  rw [← hodgeStar_transpose, hT]

end DoubleForm

end DifferentialGeometry
