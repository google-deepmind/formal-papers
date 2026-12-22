/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Geometry.Contact.ComplexAlmostContact
public import PaperLib.Geometry.Contact.ComplexHeisenberg
public import TauCeti.Geometry.Manifold.Riemannian.Pullback.Descent
public import TauCeti.NumberTheory.Zsqrtd.GaussianInt
public import TauCeti.Topology.Algebra.GroupAction.Quotient

import TauCeti.Geometry.Lie.InvariantVectorField.Basic
import TauCeti.Geometry.Manifold.Quotient.Section
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Basic

/-!
# Normal Complex Contact Metric Structure on `H_ℂ` and the Iwasawa Manifold

We construct the canonical left-invariant normal complex contact metric structure
`TauCeti.complexHeisenbergContact` on `TauCeti.ComplexHeisenberg`, verify its structural,
normality, left-invariance, and holomorphic sectional curvature properties, and descend both the
Riemannian metric and the normal complex contact metric structure to the compact Riemannian
quotient `TauCeti.IwasawaContactManifold = Γ \ H_ℂ` by `TauCeti.ComplexHeisenberg.gaussianLattice`.

## Main declarations

* `TauCeti.complexHeisenbergContact`: canonical left-invariant complex almost contact metric
  structure `(J, G, H, U, V, u, v)` on `ComplexHeisenberg` (`U = e₃`, `V = e₃*`, `J e₁ = -e₁*`,
  `J e₂ = -e₂*`, `G e₁ = -e₂`, `G e₁* = e₂*`), with `σ = 0`, `dσ = 0`, `∇ U = -G`, `∇ V = -H`,
  Korkmaz normality, and failure of Ishihara–Konishi normality (`S(e₁, e₃*) = 2 e₂* ≠ 0`,
  `T(e₁, e₃) = 2 e₂ ≠ 0`).
* `TauCeti.complexHeisenbergContact_leftInvariant`,
  `TauCeti.complexHeisenbergContact_holomorphicSectionalCurvature`: left-invariance and exact
  holomorphic sectional curvature `K(w, J w) = -4 ‖w_H‖² ‖w_V‖² / ‖w‖⁴`.
* `TauCeti.ComplexHeisenberg.gaussianLattice`, `TauCeti.IwasawaContactManifold`,
  `TauCeti.IwasawaContactManifold.riemannianMetric`,
  `TauCeti.IwasawaContactManifold.isLocalRiemannianIsometry_mk`, `TauCeti.iwasawaComplexContact`:
  lattice `Γ ≃* HeisenbergGroup GaussianInt` and compact smooth Riemannian quotient `Γ \ H_ℂ`
  (named `IwasawaContactManifold` to avoid colliding with TauCeti's complex threefold
  `TauCeti.IwasawaManifold` on `ℂ³`) with descended Korkmaz-normal complex contact metric
  structure, Ricci eigenvalues `(-4, -4, -4, -4, 4, 4)`, and scalar curvature `-8`.
-/

public section

open Bundle CovariantDerivative Filter Function Manifold Set Topology VectorField
open scoped ContDiff Manifold

noncomputable section

namespace TauCeti

open TauCeti.Manifold (ComplexAlmostContactMetricStructure wedgeForm_def)

local notation "E6" => EuclideanSpace ℝ (Fin 6)
local notation "I6" => 𝓘(ℝ, EuclideanSpace ℝ (Fin 6))

private theorem isComplexContactMetric_of_covDeriv {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
    [IsContMDiffRiemannianBundle I ∞ E (fun p : M ↦ TangentSpace I p)]
    (S : ComplexAlmostContactMetricStructure I M)
    (hU : ∀ p w, S.covDerivU p w = -S.G p w) (hV : ∀ p w, S.covDerivV p w = -S.H p w) :
    S.IsComplexContactMetric := by
  have hσ (p : M) (w : TangentSpace I p) : S.sigma p w = 0 := by
    rw [S.sigma_def, hU, inner_neg_left, S.inner_V_right, S.v_G, neg_zero]
  refine ⟨fun p w₁ w₂ ↦ ?_, fun p w₁ w₂ ↦ ?_⟩
  · rw [S.extDerivU_def, S.covDerivUForm_def, S.covDerivUForm_def, hU, hU, wedgeForm_def,
      hσ, hσ, inner_neg_right, inner_neg_right, S.inner_G_right p w₂ w₁,
      real_inner_comm (S.G p w₂) w₁]; ring
  · rw [S.extDerivV_def, S.covDerivVForm_def, S.covDerivVForm_def, hV, hV, wedgeForm_def,
      hσ, hσ, inner_neg_right, inner_neg_right, S.inner_H_right p w₂ w₁,
      real_inner_comm (S.H p w₂) w₁]; ring

section ComplexHeisenbergContact

open ComplexHeisenberg

local notation "∇" => leviCivitaConnection I6 ComplexHeisenberg

/-! ### Canonical normal complex contact metric structure on `ComplexHeisenberg` -/

private def JCoeff (a : E6) : E6 := WithLp.toLp 2 ![a 1, -a 0, a 3, -a 2, a 5, -a 4]

private def GCoeff (a : E6) : E6 := WithLp.toLp 2 ![a 2, -a 3, -a 0, a 1, 0, 0]

private theorem JCoeff_apply (a : E6) (i : Fin 6) :
    JCoeff a i = ![a 1, -a 0, a 3, -a 2, a 5, -a 4] i := rfl

private theorem GCoeff_apply (a : E6) (i : Fin 6) :
    GCoeff a i = ![a 2, -a 3, -a 0, a 1, 0, 0] i := rfl

private theorem coframe_eq_inner_frame (k : Fin 6) (p : ComplexHeisenberg) (v : TangentSpace I6 p) :
    coframe k p v = inner ℝ v (frame k p) := by rw [inner_eq_sum_coframe]; simp [coframe_frame]

private theorem coframe_leftInvariant (k : Fin 6) (a : E6) (p : ComplexHeisenberg) :
    coframe k p (leftInvariant a p) = (1 / 2 : ℝ) * a k := by fin_cases k <;> simp <;> ring

private theorem frame_eq_leftInvariant (k : Fin 6) (p : ComplexHeisenberg) :
    frame k p = leftInvariant ((2 : ℝ) • EuclideanSpace.single k 1) p := by
  conv_lhs => rw [← leftInvariant_of_coframe p (frame k p)]
  congr 1; ext j; simp [coframe_frame, PiLp.single_apply]

private def JLin (p : ComplexHeisenberg) : TangentSpace I6 p →ₗ[ℝ] TangentSpace I6 p where
  toFun v := coframe 1 p v • frame 0 p - coframe 0 p v • frame 1 p + coframe 3 p v • frame 2 p -
    coframe 2 p v • frame 3 p + coframe 5 p v • frame 4 p - coframe 4 p v • frame 5 p
  map_add' v w := by simp only [map_add, add_smul]; module
  map_smul' c v := by simp only [map_smul, smul_eq_mul, RingHom.id_apply, mul_smul]; module

private def GLin (p : ComplexHeisenberg) : TangentSpace I6 p →ₗ[ℝ] TangentSpace I6 p where
  toFun v := coframe 2 p v • frame 0 p - coframe 3 p v • frame 1 p -
    coframe 0 p v • frame 2 p + coframe 1 p v • frame 3 p
  map_add' v w := by simp only [map_add, add_smul]; module
  map_smul' c v := by simp only [map_smul, smul_eq_mul, RingHom.id_apply, mul_smul]; module

private theorem JLin_leftInvariant (a : E6) (p : ComplexHeisenberg) :
    JLin p (leftInvariant a p) = leftInvariant (JCoeff a) p := by
  conv_lhs => rw [← leftInvariant_of_coframe p (JLin p (leftInvariant a p))]
  congr 1; ext i
  simp only [JLin, LinearMap.coe_mk, AddHom.coe_mk, map_add, map_sub, map_smul, smul_eq_mul,
    coframe_leftInvariant, coframe_frame]
  fin_cases i <;> simp [JCoeff_apply]

private theorem GLin_leftInvariant (a : E6) (p : ComplexHeisenberg) :
    GLin p (leftInvariant a p) = leftInvariant (GCoeff a) p := by
  conv_lhs => rw [← leftInvariant_of_coframe p (GLin p (leftInvariant a p))]
  congr 1; ext i
  simp only [GLin, LinearMap.coe_mk, AddHom.coe_mk, map_add, map_sub, map_smul, smul_eq_mul,
    coframe_leftInvariant, coframe_frame]
  fin_cases i <;> simp [GCoeff_apply]

private theorem contMDiff_coframe_smul_frame (k j : Fin 6)
    {X : Π p : ComplexHeisenberg, TangentSpace I6 p}
    (hX : ContMDiff I6 ((I6).prod I6) ∞
      (fun p : ComplexHeisenberg ↦ (⟨p, X p⟩ : TangentBundle I6 ComplexHeisenberg))) :
    ContMDiff I6 ((I6).prod I6) ∞ (fun p : ComplexHeisenberg ↦
      (⟨p, coframe k p (X p) • frame j p⟩ : TangentBundle I6 ComplexHeisenberg)) := by
  have heq : (fun p : ComplexHeisenberg ↦ coframe k p (X p)) =
      fun p ↦ inner ℝ (X p) (frame k p) := funext fun p ↦ coframe_eq_inner_frame k p (X p)
  exact (heq.symm ▸ ContMDiff.inner_bundle (IB := I6) (F := E6)
    (E := fun p : ComplexHeisenberg ↦ TangentSpace I6 p) hX (contMDiff_frame k)).smul_section
    (contMDiff_frame j)

/-- The canonical left-invariant normal complex contact metric structure `(J, G, U)` on
`ComplexHeisenberg`, with `U = e₃`, `V = e₃*`, `J e₁ = -e₁*`, `J e₂ = -e₂*`, `G e₁ = -e₂`,
and `G e₁* = e₂*`. -/
def complexHeisenbergContact : ComplexAlmostContactMetricStructure I6 ComplexHeisenberg where
  J := JLin
  G := GLin
  U := e3
  contMDiff_J_apply _ hX :=
    have hs (k j : Fin 6) := contMDiff_coframe_smul_frame k j hX
    (((((hs 1 0).sub_section (hs 0 1)).add_section (hs 3 2)).sub_section
      (hs 2 3)).add_section (hs 5 4)).sub_section (hs 4 5)
  contMDiff_G_apply _ hX :=
    have hs (k j : Fin 6) := contMDiff_coframe_smul_frame k j hX
    (((hs 2 0).sub_section (hs 3 1)).sub_section (hs 0 2)).add_section (hs 1 3)
  contMDiff_U := by rw [← frame_four_eq_e3]; exact contMDiff_frame 4
  J_sq p w := by
    rw [← leftInvariant_of_coframe p w, JLin_leftInvariant, JLin_leftInvariant, ← leftInvariant_neg]
    congr 1; ext i; fin_cases i <;> simp [JCoeff_apply]
  inner_J_J p w₁ w₂ := by
    rw [← leftInvariant_of_coframe p w₁, ← leftInvariant_of_coframe p w₂,
      JLin_leftInvariant, JLin_leftInvariant, inner_leftInvariant, inner_leftInvariant]
    simp only [Fin.sum_univ_six, JCoeff_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]; ring
  inner_U_U p := by rw [← frame_four_eq_e3]; exact inner_frame 4 4 p
  G_sq p w := by
    have hnegJU : -JLin p (e3 p) = e3s p := by
      rw [← frame_four_eq_e3, ← frame_five_eq_e3s, frame_eq_leftInvariant, frame_eq_leftInvariant,
        JLin_leftInvariant, ← leftInvariant_neg]
      congr 1; ext i; fin_cases i <;> simp [JCoeff_apply]
    rw [hnegJU, ← frame_four_eq_e3, ← frame_five_eq_e3s, ← coframe_eq_inner_frame,
      ← coframe_eq_inner_frame, ← leftInvariant_of_coframe p w, GLin_leftInvariant,
      GLin_leftInvariant]
    apply (tangentSpaceCastModel I6 p).injective; ext i
    simp only [frame_four_eq_e3, frame_five_eq_e3s, map_add, map_neg, map_smul, PiLp.add_apply,
      PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul, tangentSpaceCastModel_e3,
      tangentSpaceCastModel_e3s]
    fin_cases i <;> simp [GCoeff_apply] <;> ring
  G_J p w := by
    rw [← leftInvariant_of_coframe p w, JLin_leftInvariant, GLin_leftInvariant,
      GLin_leftInvariant, JLin_leftInvariant, ← leftInvariant_neg]
    congr 1; ext i; fin_cases i <;> simp [GCoeff_apply, JCoeff_apply]
  G_U p := by
    rw [← frame_four_eq_e3, frame_eq_leftInvariant, GLin_leftInvariant, ← leftInvariant_zero]
    congr 1; ext i; fin_cases i <;> simp [GCoeff_apply]
  inner_G_right p w₁ w₂ := by
    rw [← leftInvariant_of_coframe p w₁, ← leftInvariant_of_coframe p w₂,
      GLin_leftInvariant, GLin_leftInvariant, inner_leftInvariant, inner_leftInvariant]
    simp only [Fin.sum_univ_six, GCoeff_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]; ring

/-- Action of `complexHeisenbergContact.J` on left-invariant vector fields. -/
theorem complexHeisenbergContact_J_leftInvariant (a : E6) (p : ComplexHeisenberg) :
    complexHeisenbergContact.J p (leftInvariant a p) =
      leftInvariant (WithLp.toLp 2 ![a 1, -a 0, a 3, -a 2, a 5, -a 4]) p := JLin_leftInvariant a p

/-- Action of `complexHeisenbergContact.G` on left-invariant vector fields. -/
theorem complexHeisenbergContact_G_leftInvariant (a : E6) (p : ComplexHeisenberg) :
    complexHeisenbergContact.G p (leftInvariant a p) =
      leftInvariant (WithLp.toLp 2 ![a 2, -a 3, -a 0, a 1, 0, 0]) p := GLin_leftInvariant a p

/-- Action of `complexHeisenbergContact.H` on left-invariant vector fields. -/
theorem complexHeisenbergContact_H_leftInvariant (a : E6) (p : ComplexHeisenberg) :
    complexHeisenbergContact.H p (leftInvariant a p) =
      leftInvariant (WithLp.toLp 2 ![a 3, a 2, -a 1, -a 0, 0, 0]) p := by
  rw [ComplexAlmostContactMetricStructure.H_apply, complexHeisenbergContact_J_leftInvariant,
    complexHeisenbergContact_G_leftInvariant]; congr 1; ext i; fin_cases i <;> simp

/-- The first Reeb vector field `U` of `complexHeisenbergContact` is `e₃`. -/
@[simp] theorem complexHeisenbergContact_U (p : ComplexHeisenberg) :
    complexHeisenbergContact.U p = e3 p := by rfl

/-- The second Reeb vector field `V` of `complexHeisenbergContact` is `e₃*`. -/
@[simp] theorem complexHeisenbergContact_V (p : ComplexHeisenberg) :
    complexHeisenbergContact.V p = e3s p := by
  rw [ComplexAlmostContactMetricStructure.V_def, complexHeisenbergContact_U, ← frame_four_eq_e3,
    ← frame_five_eq_e3s, frame_eq_leftInvariant, frame_eq_leftInvariant,
    complexHeisenbergContact_J_leftInvariant, ← leftInvariant_neg]
  congr 1; ext i; fin_cases i <;> simp

/-- The first contact `1`-form `u` of `complexHeisenbergContact` is `coframe 4`. -/
@[simp] theorem complexHeisenbergContact_u (p : ComplexHeisenberg) (w : TangentSpace I6 p) :
    complexHeisenbergContact.u p w = coframe 4 p w := by
  rw [ComplexAlmostContactMetricStructure.u_def, complexHeisenbergContact_U, ← frame_four_eq_e3,
    coframe_eq_inner_frame]

/-- The second contact `1`-form `v` of `complexHeisenbergContact` is `coframe 5`. -/
@[simp] theorem complexHeisenbergContact_v (p : ComplexHeisenberg) (w : TangentSpace I6 p) :
    complexHeisenbergContact.v p w = coframe 5 p w := by
  rw [ComplexAlmostContactMetricStructure.v_def, complexHeisenbergContact_V, ← frame_five_eq_e3s,
    coframe_eq_inner_frame]

/-- Action of `complexHeisenbergContact.J` on the global orthonormal frame. -/
theorem complexHeisenbergContact_J_frame (k : Fin 6) (p : ComplexHeisenberg) :
    complexHeisenbergContact.J p (frame k p) =
      match k with
      | 0 => -e1s p | 1 => e1 p | 2 => -e2s p | 3 => e2 p | 4 => -e3s p | 5 => e3 p := by
  fin_cases k <;>
    simp only [← frame_zero_eq_e1, ← frame_one_eq_e1s, ← frame_two_eq_e2, ← frame_three_eq_e2s,
      ← frame_four_eq_e3, ← frame_five_eq_e3s, frame_eq_leftInvariant,
      complexHeisenbergContact_J_leftInvariant, ← leftInvariant_neg] <;>
    congr 1 <;> (ext i; fin_cases i <;> simp)

/-- Action of `complexHeisenbergContact.G` on the global orthonormal frame. -/
theorem complexHeisenbergContact_G_frame (k : Fin 6) (p : ComplexHeisenberg) :
    complexHeisenbergContact.G p (frame k p) =
      match k with
      | 0 => -e2 p | 1 => e2s p | 2 => e1 p | 3 => -e1s p | 4 => 0 | 5 => 0 := by
  fin_cases k <;>
    simp only [← frame_zero_eq_e1, ← frame_one_eq_e1s, ← frame_two_eq_e2, ← frame_three_eq_e2s,
      frame_eq_leftInvariant, complexHeisenbergContact_G_leftInvariant,
      ← leftInvariant_neg, ← leftInvariant_zero] <;>
    congr 1 <;> (ext i; fin_cases i <;> simp)

/-- Action of `complexHeisenbergContact.H` on the global orthonormal frame. -/
theorem complexHeisenbergContact_H_frame (k : Fin 6) (p : ComplexHeisenberg) :
    complexHeisenbergContact.H p (frame k p) =
      match k with
      | 0 => -e2s p | 1 => -e2 p | 2 => e1s p | 3 => e1 p | 4 => 0 | 5 => 0 := by
  fin_cases k <;>
    simp only [← frame_zero_eq_e1, ← frame_one_eq_e1s, ← frame_two_eq_e2, ← frame_three_eq_e2s,
      frame_eq_leftInvariant, complexHeisenbergContact_H_leftInvariant,
      ← leftInvariant_neg, ← leftInvariant_zero] <;>
    congr 1 <;> (ext i; fin_cases i <;> simp)

local notation "Jf" => complexHeisenbergContact_J_frame
local notation "Gf" => complexHeisenbergContact_G_frame
local notation "Hf" => complexHeisenbergContact_H_frame

/-- `J e₁ = -e₁*` on `ComplexHeisenberg`. -/
@[simp] theorem complexHeisenbergContact_J_e1 (p : ComplexHeisenberg) :
    complexHeisenbergContact.J p (e1 p) = -e1s p := frame_zero_eq_e1 ▸ Jf 0 p

/-- `J e₁* = e₁` on `ComplexHeisenberg`. -/
@[simp] theorem complexHeisenbergContact_J_e1s (p : ComplexHeisenberg) :
    complexHeisenbergContact.J p (e1s p) = e1 p := frame_one_eq_e1s ▸ Jf 1 p

/-- `J e₂ = -e₂*` on `ComplexHeisenberg`. -/
@[simp] theorem complexHeisenbergContact_J_e2 (p : ComplexHeisenberg) :
    complexHeisenbergContact.J p (e2 p) = -e2s p := frame_two_eq_e2 ▸ Jf 2 p

/-- `J e₂* = e₂` on `ComplexHeisenberg`. -/
@[simp] theorem complexHeisenbergContact_J_e2s (p : ComplexHeisenberg) :
    complexHeisenbergContact.J p (e2s p) = e2 p := frame_three_eq_e2s ▸ Jf 3 p

/-- `J e₃ = -e₃*` on `ComplexHeisenberg`. -/
@[simp] theorem complexHeisenbergContact_J_e3 (p : ComplexHeisenberg) :
    complexHeisenbergContact.J p (e3 p) = -e3s p := frame_four_eq_e3 ▸ Jf 4 p

/-- `J e₃* = e₃` on `ComplexHeisenberg`. -/
@[simp] theorem complexHeisenbergContact_J_e3s (p : ComplexHeisenberg) :
    complexHeisenbergContact.J p (e3s p) = e3 p := frame_five_eq_e3s ▸ Jf 5 p

/-- `G e₁ = -e₂` on `ComplexHeisenberg`. -/
@[simp] theorem complexHeisenbergContact_G_e1 (p : ComplexHeisenberg) :
    complexHeisenbergContact.G p (e1 p) = -e2 p := frame_zero_eq_e1 ▸ Gf 0 p

/-- `G e₁* = e₂*` on `ComplexHeisenberg`. -/
@[simp] theorem complexHeisenbergContact_G_e1s (p : ComplexHeisenberg) :
    complexHeisenbergContact.G p (e1s p) = e2s p := frame_one_eq_e1s ▸ Gf 1 p

/-- `G e₂ = e₁` on `ComplexHeisenberg`. -/
@[simp] theorem complexHeisenbergContact_G_e2 (p : ComplexHeisenberg) :
    complexHeisenbergContact.G p (e2 p) = e1 p := frame_two_eq_e2 ▸ Gf 2 p

/-- `G e₂* = -e₁*` on `ComplexHeisenberg`. -/
@[simp] theorem complexHeisenbergContact_G_e2s (p : ComplexHeisenberg) :
    complexHeisenbergContact.G p (e2s p) = -e1s p := frame_three_eq_e2s ▸ Gf 3 p

/-- `G e₃ = 0` on `ComplexHeisenberg`. -/
@[simp] theorem complexHeisenbergContact_G_e3 (p : ComplexHeisenberg) :
    complexHeisenbergContact.G p (e3 p) = 0 := frame_four_eq_e3 ▸ Gf 4 p

/-- `G e₃* = 0` on `ComplexHeisenberg`. -/
@[simp] theorem complexHeisenbergContact_G_e3s (p : ComplexHeisenberg) :
    complexHeisenbergContact.G p (e3s p) = 0 := frame_five_eq_e3s ▸ Gf 5 p

/-- `H e₁ = -e₂*` on `ComplexHeisenberg`. -/
@[simp] theorem complexHeisenbergContact_H_e1 (p : ComplexHeisenberg) :
    complexHeisenbergContact.H p (e1 p) = -e2s p := frame_zero_eq_e1 ▸ Hf 0 p

/-- `H e₁* = -e₂` on `ComplexHeisenberg`. -/
@[simp] theorem complexHeisenbergContact_H_e1s (p : ComplexHeisenberg) :
    complexHeisenbergContact.H p (e1s p) = -e2 p := frame_one_eq_e1s ▸ Hf 1 p

/-- `H e₂ = e₁*` on `ComplexHeisenberg`. -/
@[simp] theorem complexHeisenbergContact_H_e2 (p : ComplexHeisenberg) :
    complexHeisenbergContact.H p (e2 p) = e1s p := frame_two_eq_e2 ▸ Hf 2 p

/-- `H e₂* = e₁` on `ComplexHeisenberg`. -/
@[simp] theorem complexHeisenbergContact_H_e2s (p : ComplexHeisenberg) :
    complexHeisenbergContact.H p (e2s p) = e1 p := frame_three_eq_e2s ▸ Hf 3 p

/-- `H e₃ = 0` on `ComplexHeisenberg`. -/
@[simp] theorem complexHeisenbergContact_H_e3 (p : ComplexHeisenberg) :
    complexHeisenbergContact.H p (e3 p) = 0 := frame_four_eq_e3 ▸ Hf 4 p

/-- `H e₃* = 0` on `ComplexHeisenberg`. -/
@[simp] theorem complexHeisenbergContact_H_e3s (p : ComplexHeisenberg) :
    complexHeisenbergContact.H p (e3s p) = 0 := frame_five_eq_e3s ▸ Hf 5 p

/-- Explicit frame formula for `complexHeisenbergContact.J`. -/
theorem complexHeisenbergContact_J_apply (p : ComplexHeisenberg) (w : TangentSpace I6 p) :
    complexHeisenbergContact.J p w =
      coframe 1 p w • frame 0 p - coframe 0 p w • frame 1 p + coframe 3 p w • frame 2 p -
        coframe 2 p w • frame 3 p + coframe 5 p w • frame 4 p - coframe 4 p w • frame 5 p := by rfl

/-- Explicit frame formula for `complexHeisenbergContact.G`. -/
theorem complexHeisenbergContact_G_apply (p : ComplexHeisenberg) (w : TangentSpace I6 p) :
    complexHeisenbergContact.G p w =
      coframe 2 p w • frame 0 p - coframe 3 p w • frame 1 p - coframe 0 p w • frame 2 p +
        coframe 1 p w • frame 3 p := by rfl

/-- Explicit frame formula for `complexHeisenbergContact.H`. -/
theorem complexHeisenbergContact_H_apply (p : ComplexHeisenberg) (w : TangentSpace I6 p) :
    complexHeisenbergContact.H p w =
      coframe 3 p w • frame 0 p + coframe 2 p w • frame 1 p - coframe 1 p w • frame 2 p -
        coframe 0 p w • frame 3 p := by
  rw [ComplexAlmostContactMetricStructure.H_apply, complexHeisenbergContact_J_apply]
  simp only [map_add, map_sub, map_smul, frame_zero_eq_e1, frame_one_eq_e1s, frame_two_eq_e2,
    frame_three_eq_e2s, frame_four_eq_e3, frame_five_eq_e3s, complexHeisenbergContact_G_e1,
    complexHeisenbergContact_G_e1s, complexHeisenbergContact_G_e2, complexHeisenbergContact_G_e2s,
    complexHeisenbergContact_G_e3, complexHeisenbergContact_G_e3s]; module

/-- Coordinate-basis formula for `complexHeisenbergContact.G`:
`G(v) = (v₂, -v₃, -v₀, v₁, x₂ v₂ + y₂ v₃, y₂ v₂ - x₂ v₃)`. -/
theorem tangentSpaceCastModel_complexHeisenbergContact_G (p : ComplexHeisenberg)
    (w : TangentSpace I6 p) :
    let v := tangentSpaceCastModel I6 p w
    tangentSpaceCastModel I6 p (complexHeisenbergContact.G p w) =
      WithLp.toLp 2 ![v 2, -v 3, -v 0, v 1, p.x2 * v 2 + p.y2 * v 3, p.y2 * v 2 - p.x2 * v 3] := by
  ext i; simp only [complexHeisenbergContact_G_apply, frame_zero_eq_e1, frame_one_eq_e1s,
    frame_two_eq_e2, frame_three_eq_e2s, map_add, map_sub, map_smul, PiLp.add_apply,
    PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, tangentSpaceCastModel_e1,
    tangentSpaceCastModel_e1s, tangentSpaceCastModel_e2, tangentSpaceCastModel_e2s]
  fin_cases i <;> simp <;> ring

/-- Coordinate-basis formula for `complexHeisenbergContact.H`:
`H(v) = (v₃, v₂, -v₁, -v₀, x₂ v₃ - y₂ v₂, y₂ v₃ + x₂ v₂)`. -/
theorem tangentSpaceCastModel_complexHeisenbergContact_H (p : ComplexHeisenberg)
    (w : TangentSpace I6 p) :
    let v := tangentSpaceCastModel I6 p w
    tangentSpaceCastModel I6 p (complexHeisenbergContact.H p w) =
      WithLp.toLp 2 ![v 3, v 2, -v 1, -v 0, p.x2 * v 3 - p.y2 * v 2, p.y2 * v 3 + p.x2 * v 2] := by
  ext i; simp only [complexHeisenbergContact_H_apply, frame_zero_eq_e1, frame_one_eq_e1s,
    frame_two_eq_e2, frame_three_eq_e2s, map_add, map_sub, map_smul, PiLp.add_apply,
    PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, tangentSpaceCastModel_e1,
    tangentSpaceCastModel_e1s, tangentSpaceCastModel_e2, tangentSpaceCastModel_e2s]
  fin_cases i <;> simp <;> ring

/-! ### Covariant derivatives, complex contact metric condition, and normality -/

/-- On `ComplexHeisenberg`, `∇_w U = -G w`. -/
@[simp] theorem complexHeisenbergContact_covDerivU (p : ComplexHeisenberg) (w : TangentSpace I6 p) :
    complexHeisenbergContact.covDerivU p w = -complexHeisenbergContact.G p w := by
  have hU : complexHeisenbergContact.U = leftInvariant ((2 : ℝ) • EuclideanSpace.single 4 1) :=
    funext fun q ↦ (congrFun frame_four_eq_e3.symm q).trans (frame_eq_leftInvariant 4 q)
  rw [← leftInvariant_of_coframe p w, ComplexAlmostContactMetricStructure.covDerivU_def, hU,
    leviCivitaConnection_leftInvariant, complexHeisenbergContact_G_leftInvariant,
    ← leftInvariant_neg]
  congr 1; ext i; fin_cases i <;> simp [connCoeff_zero, connCoeff_one, connCoeff_two,
    connCoeff_three, connCoeff_four, connCoeff_five] <;> ring

/-- On `ComplexHeisenberg`, `∇_w V = -H w`. -/
@[simp] theorem complexHeisenbergContact_covDerivV (p : ComplexHeisenberg) (w : TangentSpace I6 p) :
    complexHeisenbergContact.covDerivV p w = -complexHeisenbergContact.H p w := by
  have hV : complexHeisenbergContact.V = leftInvariant ((2 : ℝ) • EuclideanSpace.single 5 1) :=
    funext fun q ↦ (complexHeisenbergContact_V q).trans
      ((congrFun frame_five_eq_e3s.symm q).trans (frame_eq_leftInvariant 5 q))
  rw [← leftInvariant_of_coframe p w, ComplexAlmostContactMetricStructure.covDerivV_def, hV,
    leviCivitaConnection_leftInvariant, complexHeisenbergContact_H_leftInvariant,
    ← leftInvariant_neg]
  congr 1; ext i; fin_cases i <;> simp [connCoeff_zero, connCoeff_one, connCoeff_two,
    connCoeff_three, connCoeff_four, connCoeff_five] <;> ring

/-- The connection `1`-form `σ` of `complexHeisenbergContact` vanishes identically. -/
@[simp] theorem complexHeisenbergContact_sigma (p : ComplexHeisenberg) (w : TangentSpace I6 p) :
    complexHeisenbergContact.sigma p w = 0 := by
  rw [ComplexAlmostContactMetricStructure.sigma_def, complexHeisenbergContact_covDerivU,
    inner_neg_left, complexHeisenbergContact.inner_V_right, complexHeisenbergContact.v_G, neg_zero]

/-- The exterior derivative `dσ` vanishes identically on `ComplexHeisenberg`. -/
@[simp] theorem complexHeisenbergContact_extDerivSigma (p : ComplexHeisenberg)
    (w₁ w₂ : TangentSpace I6 p) : complexHeisenbergContact.extDerivSigma p w₁ w₂ = 0 := by
  rw [← leftInvariant_of_coframe p w₁, ← leftInvariant_of_coframe p w₂]
  have h := complexHeisenbergContact.two_mul_extDerivSigma_eq_deriv
    (contMDiff_leftInvariant (WithLp.toLp 2 fun k ↦ 2 * coframe k p w₁))
    (contMDiff_leftInvariant (WithLp.toLp 2 fun k ↦ 2 * coframe k p w₂)) p
  have hzero (a : E6) :
      (fun q : ComplexHeisenberg ↦ complexHeisenbergContact.sigma q (leftInvariant a q)) =
        fun _ ↦ 0 := funext fun q ↦ complexHeisenbergContact_sigma q _
  have hconst (v : TangentSpace I6 p) :
      mvfderiv I6 (fun _ : ComplexHeisenberg ↦ (0 : ℝ)) p v = 0 := by rw [mvfderiv_const]; rfl
  rw [hzero, hzero, complexHeisenbergContact_sigma, hconst, hconst] at h; linarith

/-- `complexHeisenbergContact` is a complex contact metric structure on `ComplexHeisenberg`. -/
instance instIsComplexContactMetricComplexHeisenbergContact :
    complexHeisenbergContact.IsComplexContactMetric :=
  isComplexContactMetric_of_covDeriv _ complexHeisenbergContact_covDerivU
    complexHeisenbergContact_covDerivV

/-- Explicit formula for `S`: `S(w₁, w₂) = -2 (v(w₂) H(w₁) - v(w₁) H(w₂))`. -/
theorem complexHeisenbergContact_ishiharaKonishiS (p : ComplexHeisenberg)
    (w₁ w₂ : TangentSpace I6 p) :
    complexHeisenbergContact.ishiharaKonishiS p w₁ w₂ =
      -(2 : ℝ) • (complexHeisenbergContact.v p w₂ • complexHeisenbergContact.H p w₁ -
        complexHeisenbergContact.v p w₁ • complexHeisenbergContact.H p w₂) := by
  rw [← leftInvariant_of_coframe p w₁, ← leftInvariant_of_coframe p w₂]
  set a : E6 := WithLp.toLp 2 fun k ↦ 2 * coframe k p w₁
  set b : E6 := WithLp.toLp 2 fun k ↦ 2 * coframe k p w₂
  rw [ComplexAlmostContactMetricStructure.ishiharaKonishiS_def,
    complexHeisenbergContact.nijenhuisG_eq_mlieBracket
      (contMDiff_leftInvariant a) (contMDiff_leftInvariant b) p]
  simp only [complexHeisenbergContact_sigma, zero_smul, sub_zero, add_zero,
    mlieBracket_leftInvariant, complexHeisenbergContact_G_leftInvariant,
    complexHeisenbergContact_H_leftInvariant, complexHeisenbergContact_U,
    complexHeisenbergContact_V, inner_leftInvariant]
  apply (tangentSpaceCastModel I6 p).injective; ext i
  simp only [map_add, map_sub, map_smul, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
    smul_eq_mul, complexHeisenbergContact_v, coframe_leftInvariant, tangentSpaceCastModel_e3,
    tangentSpaceCastModel_e3s, Fin.sum_univ_six, bracketCoeff_zero, bracketCoeff_one,
    bracketCoeff_two, bracketCoeff_three]
  fin_cases i <;> simp <;> ring

/-- Explicit formula for `T`: `T(w₁, w₂) = -2 (u(w₂) G(w₁) - u(w₁) G(w₂))`. -/
theorem complexHeisenbergContact_ishiharaKonishiT (p : ComplexHeisenberg)
    (w₁ w₂ : TangentSpace I6 p) :
    complexHeisenbergContact.ishiharaKonishiT p w₁ w₂ =
      -(2 : ℝ) • (complexHeisenbergContact.u p w₂ • complexHeisenbergContact.G p w₁ -
        complexHeisenbergContact.u p w₁ • complexHeisenbergContact.G p w₂) := by
  rw [← leftInvariant_of_coframe p w₁, ← leftInvariant_of_coframe p w₂]
  set a : E6 := WithLp.toLp 2 fun k ↦ 2 * coframe k p w₁
  set b : E6 := WithLp.toLp 2 fun k ↦ 2 * coframe k p w₂
  rw [ComplexAlmostContactMetricStructure.ishiharaKonishiT_def,
    complexHeisenbergContact.nijenhuisH_eq_mlieBracket
      (contMDiff_leftInvariant a) (contMDiff_leftInvariant b) p]
  simp only [complexHeisenbergContact_sigma, zero_smul, sub_zero, add_zero,
    mlieBracket_leftInvariant, complexHeisenbergContact_H_leftInvariant,
    complexHeisenbergContact_G_leftInvariant, complexHeisenbergContact_U,
    complexHeisenbergContact_V, inner_leftInvariant]
  apply (tangentSpaceCastModel I6 p).injective; ext i
  simp only [map_add, map_sub, map_smul, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
    smul_eq_mul, complexHeisenbergContact_u, coframe_leftInvariant, tangentSpaceCastModel_e3,
    tangentSpaceCastModel_e3s, Fin.sum_univ_six, bracketCoeff_zero, bracketCoeff_one,
    bracketCoeff_two, bracketCoeff_three]
  fin_cases i <;> simp <;> ring

/-- `complexHeisenbergContact` is normal in the sense of Korkmaz. -/
instance instIsKorkmazNormalComplexHeisenbergContact :
    complexHeisenbergContact.IsKorkmazNormal where
  ishiharaKonishiS_horiz p w₁ w₂ hw₁ hw₂ := by
    rw [complexHeisenbergContact_ishiharaKonishiS, hw₁.2, hw₂.2]; simp
  ishiharaKonishiT_horiz p w₁ w₂ hw₁ hw₂ := by
    rw [complexHeisenbergContact_ishiharaKonishiT, hw₁.1, hw₂.1]; simp
  ishiharaKonishiS_U p w := by
    rw [complexHeisenbergContact_ishiharaKonishiS, complexHeisenbergContact.v_U,
      complexHeisenbergContact.H_U]; simp
  ishiharaKonishiT_V p w := by
    rw [complexHeisenbergContact_ishiharaKonishiT, complexHeisenbergContact.u_V,
      complexHeisenbergContact.G_V]; simp

/-- Explicit nonvanishing witness `S(e₁, e₃*) = 2 e₂*` showing Ishihara–Konishi normality fails. -/
theorem complexHeisenbergContact_ishiharaKonishiS_e1_e3s (p : ComplexHeisenberg) :
    complexHeisenbergContact.ishiharaKonishiS p (e1 p) (e3s p) = (2 : ℝ) • e2s p := by
  rw [complexHeisenbergContact_ishiharaKonishiS, ← complexHeisenbergContact_V,
    complexHeisenbergContact.v_V, complexHeisenbergContact_V, complexHeisenbergContact_H_e1,
    complexHeisenbergContact_H_e3s]; module

/-- Explicit nonvanishing witness `T(e₁, e₃) = 2 e₂` showing Ishihara–Konishi normality fails. -/
theorem complexHeisenbergContact_ishiharaKonishiT_e1_e3 (p : ComplexHeisenberg) :
    complexHeisenbergContact.ishiharaKonishiT p (e1 p) (e3 p) = (2 : ℝ) • e2 p := by
  rw [complexHeisenbergContact_ishiharaKonishiT, ← complexHeisenbergContact_U,
    complexHeisenbergContact.u_U, complexHeisenbergContact_U, complexHeisenbergContact_G_e1,
    complexHeisenbergContact_G_e3]; module

/-- `ComplexHeisenberg` with `complexHeisenbergContact` is not Ishihara–Konishi normal. -/
theorem not_isIshiharaKonishiNormal_complexHeisenbergContact :
    ¬ complexHeisenbergContact.IsIshiharaKonishiNormal := by
  intro h; have hS := h.ishiharaKonishiS_eq_zero 1 (e1 1) (e3s 1)
  rw [complexHeisenbergContact_ishiharaKonishiS_e1_e3s] at hS
  have hinner := congrArg (fun v ↦ inner ℝ v (e2s 1)) hS
  rw [inner_smul_left, inner_zero_left, ← frame_three_eq_e2s, inner_frame] at hinner
  norm_num at hinner

/-! ### Left-invariance of the complex contact metric structure -/

/-- The differential of `toIsom g` maps `leftInvariant a p` to `leftInvariant a (toIsom g p)`. -/
theorem mfderiv_toIsom_leftInvariant (g p : ComplexHeisenberg) (a : E6) :
    mfderiv I6 I6 (toIsom g) p (leftInvariant a p) = leftInvariant a (toIsom g p) := by
  have h : (toIsom g : ComplexHeisenberg → ComplexHeisenberg) = (g * ·) := funext (toIsom_apply g)
  rw [h, leftInvariant_eq_mulInvariantVectorField, leftInvariant_eq_mulInvariantVectorField]
  exact _root_.mfderiv_mul_left_mulInvariantVectorField (I := I6) (G := ComplexHeisenberg) g p a

/-- The left-invariant coframe `coframe k` is invariant under left translation `toIsom g`. -/
@[simp] theorem coframe_mfderiv_toIsom (k : Fin 6) (g p : ComplexHeisenberg)
    (v : TangentSpace I6 p) :
    coframe k (toIsom g p) (mfderiv I6 I6 (toIsom g) p v) = coframe k p v := by
  conv_lhs => rw [← leftInvariant_of_coframe p v]
  rw [mfderiv_toIsom_leftInvariant, coframe_leftInvariant]; simp

/-- Left translation `toIsom g` maps `frame k p` to `frame k (toIsom g p)`. -/
@[simp] theorem mfderiv_toIsom_frame (k : Fin 6) (g p : ComplexHeisenberg) :
    mfderiv I6 I6 (toIsom g) p (frame k p) = frame k (toIsom g p) := by
  rw [frame_eq_leftInvariant, frame_eq_leftInvariant, mfderiv_toIsom_leftInvariant]

/-- Left translation `toIsom g` commutes with `complexHeisenbergContact.J`. -/
@[simp] theorem mfderiv_toIsom_J (g p : ComplexHeisenberg) (v : TangentSpace I6 p) :
    mfderiv I6 I6 (toIsom g) p (complexHeisenbergContact.J p v) =
      complexHeisenbergContact.J (toIsom g p) (mfderiv I6 I6 (toIsom g) p v) := by
  conv_lhs => rw [← leftInvariant_of_coframe p v]
  conv_rhs => rw [← leftInvariant_of_coframe p v]
  rw [complexHeisenbergContact_J_leftInvariant, mfderiv_toIsom_leftInvariant,
    mfderiv_toIsom_leftInvariant, complexHeisenbergContact_J_leftInvariant]

/-- Left translation `toIsom g` commutes with `complexHeisenbergContact.G`. -/
@[simp] theorem mfderiv_toIsom_G (g p : ComplexHeisenberg) (v : TangentSpace I6 p) :
    mfderiv I6 I6 (toIsom g) p (complexHeisenbergContact.G p v) =
      complexHeisenbergContact.G (toIsom g p) (mfderiv I6 I6 (toIsom g) p v) := by
  conv_lhs => rw [← leftInvariant_of_coframe p v]
  conv_rhs => rw [← leftInvariant_of_coframe p v]
  rw [complexHeisenbergContact_G_leftInvariant, mfderiv_toIsom_leftInvariant,
    mfderiv_toIsom_leftInvariant, complexHeisenbergContact_G_leftInvariant]

/-- Left translation `toIsom g` commutes with `complexHeisenbergContact.H`. -/
@[simp] theorem mfderiv_toIsom_H (g p : ComplexHeisenberg) (v : TangentSpace I6 p) :
    mfderiv I6 I6 (toIsom g) p (complexHeisenbergContact.H p v) =
      complexHeisenbergContact.H (toIsom g p) (mfderiv I6 I6 (toIsom g) p v) := by
  rw [ComplexAlmostContactMetricStructure.H_apply, ComplexAlmostContactMetricStructure.H_apply,
    mfderiv_toIsom_G, mfderiv_toIsom_J]

/-- Left translation `toIsom g` preserves `(U, V, u, v, J, G, H)` of `complexHeisenbergContact`. -/
theorem complexHeisenbergContact_leftInvariant (g p : ComplexHeisenberg) (v : TangentSpace I6 p) :
    mfderiv I6 I6 (toIsom g) p (complexHeisenbergContact.U p) =
      complexHeisenbergContact.U (toIsom g p) ∧
    mfderiv I6 I6 (toIsom g) p (complexHeisenbergContact.V p) =
      complexHeisenbergContact.V (toIsom g p) ∧
    complexHeisenbergContact.u (toIsom g p) (mfderiv I6 I6 (toIsom g) p v) =
      complexHeisenbergContact.u p v ∧
    complexHeisenbergContact.v (toIsom g p) (mfderiv I6 I6 (toIsom g) p v) =
      complexHeisenbergContact.v p v ∧
    mfderiv I6 I6 (toIsom g) p (complexHeisenbergContact.J p v) =
      complexHeisenbergContact.J (toIsom g p) (mfderiv I6 I6 (toIsom g) p v) ∧
    mfderiv I6 I6 (toIsom g) p (complexHeisenbergContact.G p v) =
      complexHeisenbergContact.G (toIsom g p) (mfderiv I6 I6 (toIsom g) p v) ∧
    mfderiv I6 I6 (toIsom g) p (complexHeisenbergContact.H p v) =
      complexHeisenbergContact.H (toIsom g p) (mfderiv I6 I6 (toIsom g) p v) :=
  ⟨by rw [complexHeisenbergContact_U, complexHeisenbergContact_U, ← frame_four_eq_e3]
      exact mfderiv_toIsom_frame 4 g p,
   by rw [complexHeisenbergContact_V, complexHeisenbergContact_V, ← frame_five_eq_e3s]
      exact mfderiv_toIsom_frame 5 g p,
   by rw [complexHeisenbergContact_u, complexHeisenbergContact_u, coframe_mfderiv_toIsom],
   by rw [complexHeisenbergContact_v, complexHeisenbergContact_v, coframe_mfderiv_toIsom],
   mfderiv_toIsom_J g p v, mfderiv_toIsom_G g p v, mfderiv_toIsom_H g p v⟩

/-! ### Exact holomorphic sectional curvature on `ComplexHeisenberg` -/

/-- Exact holomorphic sectional curvature formula on `ComplexHeisenberg`: for any tangent `w`,
`K(w, J w) = -4 (ω₀(w)² + ω₁(w)² + ω₂(w)² + ω₃(w)²) (ω₄(w)² + ω₅(w)²) / ‖w‖⁴`. -/
theorem complexHeisenbergContact_holomorphicSectionalCurvature (p : ComplexHeisenberg)
    (w : TangentSpace I6 p) :
    ∇.sectionalCurvature (isLeviCivitaConnection_leviCivitaConnection (I := I6)
        (M := ComplexHeisenberg)).isMetricCompatible p w (complexHeisenbergContact.J p w) =
      (-(4 : ℝ) * (coframe 0 p w ^ 2 + coframe 1 p w ^ 2 + coframe 2 p w ^ 2 + coframe 3 p w ^ 2) *
          (coframe 4 p w ^ 2 + coframe 5 p w ^ 2)) /
        (coframe 0 p w ^ 2 + coframe 1 p w ^ 2 + coframe 2 p w ^ 2 + coframe 3 p w ^ 2 +
          coframe 4 p w ^ 2 + coframe 5 p w ^ 2) ^ 2 := by
  rw [CovariantDerivative.sectionalCurvature_apply, Matrix.real_det_gram_fin_two]
  conv_lhs =>
    rw [← leftInvariant_of_coframe p w, complexHeisenbergContact_J_leftInvariant,
      curvatureTensor_leftInvariant, inner_leftInvariant, inner_leftInvariant,
      inner_leftInvariant, inner_leftInvariant]
  simp only [Fin.sum_univ_six, curvCoeff_def, PiLp.sub_apply, connCoeff_zero, connCoeff_one,
    connCoeff_two, connCoeff_three, connCoeff_four, connCoeff_five, bracketCoeff_zero,
    bracketCoeff_one, bracketCoeff_two, bracketCoeff_three, bracketCoeff_four, bracketCoeff_five,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; congr 1 <;> ring

/-- `K(w, J w) = 0` for every horizontal tangent vector `w` on `ComplexHeisenberg`. -/
theorem complexHeisenbergContact_holomorphicSectionalCurvature_horizontal (p : ComplexHeisenberg)
    (w : TangentSpace I6 p) (hw : complexHeisenbergContact.IsHorizontal p w) :
    ∇.sectionalCurvature (isLeviCivitaConnection_leviCivitaConnection (I := I6)
        (M := ComplexHeisenberg)).isMetricCompatible p w (complexHeisenbergContact.J p w) = 0 := by
  have h4 : coframe 4 p w = 0 := by simpa using hw.1
  have h5 : coframe 5 p w = 0 := by simpa using hw.2
  rw [complexHeisenbergContact_holomorphicSectionalCurvature, h4, h5]; norm_num

/-- `K(w, J w) = 0` for every vertical tangent vector `w` on `ComplexHeisenberg`. -/
theorem complexHeisenbergContact_holomorphicSectionalCurvature_vertical (p : ComplexHeisenberg)
    (w : TangentSpace I6 p) (h0 : coframe 0 p w = 0) (h1 : coframe 1 p w = 0)
    (h2 : coframe 2 p w = 0) (h3 : coframe 3 p w = 0) :
    ∇.sectionalCurvature (isLeviCivitaConnection_leviCivitaConnection (I := I6)
        (M := ComplexHeisenberg)).isMetricCompatible p w (complexHeisenbergContact.J p w) = 0 := by
  rw [complexHeisenbergContact_holomorphicSectionalCurvature, h0, h1, h2, h3]; norm_num

/-- On `e₁ + e₃`, `K(e₁ + e₃, J(e₁ + e₃)) = -1 ≠ 0` (refuting `K(X, J X) = 0` identically). -/
theorem complexHeisenbergContact_holomorphicSectionalCurvature_e1_add_e3 (p : ComplexHeisenberg) :
    ∇.sectionalCurvature (isLeviCivitaConnection_leviCivitaConnection (I := I6)
        (M := ComplexHeisenberg)).isMetricCompatible
      p (e1 p + e3 p) (complexHeisenbergContact.J p (e1 p + e3 p)) = -1 := by
  rw [complexHeisenbergContact_holomorphicSectionalCurvature, ← frame_zero_eq_e1,
    ← frame_four_eq_e3]; simp only [map_add, coframe_frame]; norm_num

end ComplexHeisenbergContact

/-! ### The Gaussian-integer lattice `Γ ⊆ ComplexHeisenberg` -/

namespace ComplexHeisenberg

/-- `ComplexHeisenberg` is locally compact (homeomorphic to `ℝ⁶`). -/
instance instLocallyCompactSpace : LocallyCompactSpace ComplexHeisenberg :=
  toEucDiffeomorph.toHomeomorph.isClosedEmbedding.locallyCompactSpace

/-- `ComplexHeisenberg` is second countable (homeomorphic to `ℝ⁶`). -/
instance instSecondCountableTopology : SecondCountableTopology ComplexHeisenberg :=
  toEucDiffeomorph.toHomeomorph.secondCountableTopology

private def gaussianLatticeHom : HeisenbergGroup GaussianInt →* ComplexHeisenberg :=
  toHeisenberg.symm.toMonoidHom.comp (HeisenbergGroup.map GaussianInt.toComplex)

private theorem gaussianLatticeHom_injective : Function.Injective gaussianLatticeHom :=
  toHeisenberg.symm.injective.comp fun a b h ↦ by
    rcases a with ⟨ax, ay, az⟩; rcases b with ⟨bx, by_, bz⟩
    simp only [HeisenbergGroup.map_apply, HeisenbergGroup.mk.injEq] at h
    exact HeisenbergGroup.ext (GaussianInt.toComplex_injective h.1)
      (GaussianInt.toComplex_injective h.2.1) (GaussianInt.toComplex_injective h.2.2)

private theorem gaussianLatticeHom_apply (h : HeisenbergGroup GaussianInt) :
    gaussianLatticeHom h = mk h.y.re h.y.im h.x.re h.x.im h.z.re h.z.im := by
  simp only [gaussianLatticeHom, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    HeisenbergGroup.map_apply]
  apply toEuc.injective; ext i; fin_cases i <;> simp

/-- The Gaussian-integer lattice `Γ = H(ℤ[i])` as a subgroup of `ComplexHeisenberg`, isomorphic to
`HeisenbergGroup GaussianInt` and consisting of points whose six real coordinates are integers. -/
def gaussianLattice : Subgroup ComplexHeisenberg := gaussianLatticeHom.range

/-- Construct a lattice element from six integer coordinates. -/
def gaussianLatticeMk (a b c d e f : ℤ) : gaussianLattice :=
  ⟨mk a b c d e f, ⟨⟨⟨c, d⟩, ⟨a, b⟩, ⟨e, f⟩⟩, gaussianLatticeHom_apply _⟩⟩

/-- Underlying point of `gaussianLatticeMk`. -/
@[simp] theorem gaussianLatticeMk_val (a b c d e f : ℤ) :
    (gaussianLatticeMk a b c d e f : ComplexHeisenberg) = mk a b c d e f := by rfl

/-- Membership criterion: `p ∈ gaussianLattice` iff all six real coordinates of `p` are integers. -/
theorem mem_gaussianLattice_iff (p : ComplexHeisenberg) :
    p ∈ gaussianLattice ↔ ∀ i : Fin 6, ∃ n : ℤ, toEuc p i = n := by
  refine ⟨fun ⟨h, hp⟩ i ↦ ?_, fun hp ↦ ?_⟩
  · subst hp
    exact ⟨![h.y.re, h.y.im, h.x.re, h.x.im, h.z.re, h.z.im] i,
      by rw [gaussianLatticeHom_apply]; fin_cases i <;> simp⟩
  · choose n hn using hp
    refine ⟨⟨⟨n 2, n 3⟩, ⟨n 0, n 1⟩, ⟨n 4, n 5⟩⟩, toEuc.injective ?_⟩
    rw [gaussianLatticeHom_apply]; ext i; fin_cases i <;> simp [← hn]

/-- The canonical group isomorphism `gaussianLattice ≃* HeisenbergGroup GaussianInt`. -/
def gaussianLatticeEquivHeisenberg : gaussianLattice ≃* HeisenbergGroup GaussianInt :=
  (MonoidHom.ofInjective gaussianLatticeHom_injective).symm

/-- The left-multiplication action of `gaussianLattice` on `ComplexHeisenberg` is smooth. -/
instance instContMDiffConstSMulGaussianLattice {n : ℕ∞ω} :
    ContMDiffConstSMul I6 n gaussianLattice ComplexHeisenberg where
  contMDiff_const_smul γ := (contMDiff_mul_left (I := I6) (n := ω) (a := γ.val)).of_le le_top

/-- The left-multiplication action of `gaussianLattice` on `ComplexHeisenberg` is continuous. -/
instance instContinuousConstSMulGaussianLattice :
    ContinuousConstSMul gaussianLattice ComplexHeisenberg where
  continuous_const_smul γ := (contMDiff_const_smul (I := I6) (n := 0) γ).continuous

/-- The left-multiplication action of `gaussianLattice` on `ComplexHeisenberg` is free. -/
instance instIsCancelSMulGaussianLattice :
    IsCancelSMul gaussianLattice ComplexHeisenberg where
  left_cancel' _ _ _ h := mul_left_cancel h
  right_cancel' _ _ _ h := Subtype.ext (mul_right_cancel h)

private theorem tendsto_gaussianLattice_coords :
    Tendsto (fun γ : gaussianLattice ↦ toEuc γ.val) cofinite (cocompact E6) := by
  rw [tendsto_cofinite_cocompact_iff]; intro K hK
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : E6)
  have hprod : (Set.pi Set.univ fun _ : Fin 6 ↦ (Finset.Icc (⌊-R⌋ : ℤ) ⌈R⌉ : Set ℤ)).Finite :=
    Set.Finite.pi fun _ ↦ Finset.finite_toSet _
  let f : gaussianLattice → (Fin 6 → ℤ) :=
    fun γ i ↦ Classical.choose ((mem_gaussianLattice_iff γ.val).mp γ.property i)
  have hf (γ : gaussianLattice) (i : Fin 6) : (f γ i : ℝ) = toEuc γ.val i :=
    (Classical.choose_spec ((mem_gaussianLattice_iff γ.val).mp γ.property i)).symm
  have hfinj : Function.Injective f := fun γ δ h ↦ by
    apply Subtype.ext; apply toEuc.injective; ext i; rw [← hf γ i, ← hf δ i, congrFun h i]
  refine (hprod.preimage hfinj.injOn).subset fun γ hγ i _ ↦ ?_
  have hi : |toEuc γ.val i| ≤ R :=
    (PiLp.norm_apply_le (toEuc γ.val) i).trans (by simpa [mem_closedBall_zero_iff] using hR hγ)
  rw [← hf γ i, abs_le] at hi
  exact Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨Int.floor_le_iff.mpr (by linarith),
    Int.le_ceil_iff.mpr (by linarith)⟩)

/-- The left-multiplication action of `gaussianLattice` on `ComplexHeisenberg` is properly
discontinuous. -/
instance instProperlyDiscontinuousSMulGaussianLattice :
    ProperlyDiscontinuousSMul gaussianLattice ComplexHeisenberg where
  finite_disjoint_inter_image {K L} hK hL := by
    have : IsTopologicalGroup ComplexHeisenberg := topologicalGroup_of_lieGroup (I := I6) (n := ω)
    let c : ComplexHeisenberg × ComplexHeisenberg → E6 := fun w ↦ toEuc (w.1 * w.2⁻¹)
    have hcont : Continuous c := by
      have hc : c = (toEucDiffeomorph.toHomeomorph : ComplexHeisenberg → E6) ∘
          fun w : ComplexHeisenberg × ComplexHeisenberg ↦ w.1 * w.2⁻¹ :=
        funext fun w ↦ (congrFun coe_toEucDiffeomorph (w.1 * w.2⁻¹)).symm
      rw [hc]
      exact toEucDiffeomorph.toHomeomorph.continuous.comp (continuous_fst.mul continuous_snd.inv)
    refine (tendsto_cofinite_cocompact_iff.mp tendsto_gaussianLattice_coords _
      ((hL.prod hK).image hcont)).subset fun γ ⟨_, ⟨p, hp, rfl⟩, hγp⟩ ↦
      ⟨(γ • p, p), ⟨hγp, hp⟩, by
        change toEuc ((γ.val * p) * p⁻¹) = toEuc γ.val; rw [mul_inv_cancel_right]⟩

/-- Every `gaussianLattice`-orbit meets the closed unit cube `[0, 1]⁶`. -/
theorem exists_gaussianLattice_smul_mem_unitCube (p : ComplexHeisenberg) :
    ∃ γ : gaussianLattice, ∀ i : Fin 6, toEuc (γ • p) i ∈ Icc (0 : ℝ) 1 := by
  let ax1 : ℤ := -⌊p.x1⌋; let ay1 : ℤ := -⌊p.y1⌋; let ax2 : ℤ := -⌊p.x2⌋; let ay2 : ℤ := -⌊p.y2⌋
  let t3 : ℝ := p.x3 + (ax2 : ℝ) * p.x1 - (ay2 : ℝ) * p.y1
  let s3 : ℝ := p.y3 + (ax2 : ℝ) * p.y1 + (ay2 : ℝ) * p.x1
  let γ := gaussianLatticeMk ax1 ay1 ax2 ay2 (-⌊t3⌋) (-⌊s3⌋)
  have hmem (r : ℝ) : ((-⌊r⌋ : ℤ) : ℝ) + r ∈ Icc (0 : ℝ) 1 :=
    ⟨by simp; linarith [Int.floor_le r], by simp; linarith [Int.lt_floor_add_one r]⟩
  refine ⟨γ, fun i ↦ ?_⟩
  have hsmul : γ • p = γ.val * p := rfl
  rw [hsmul]; fin_cases i
  · change toEuc (γ.val * p) 0 ∈ _; rw [toEuc_apply_zero, x1_mul]; simpa [γ, ax1] using hmem p.x1
  · change toEuc (γ.val * p) 1 ∈ _; rw [toEuc_apply_one, y1_mul]; simpa [γ, ay1] using hmem p.y1
  · change toEuc (γ.val * p) 2 ∈ _; rw [toEuc_apply_two, x2_mul]; simpa [γ, ax2] using hmem p.x2
  · change toEuc (γ.val * p) 3 ∈ _; rw [toEuc_apply_three, y2_mul]; simpa [γ, ay2] using hmem p.y2
  · change toEuc (γ.val * p) 4 ∈ _; rw [toEuc_apply_four, x3_mul]
    convert hmem t3 using 1; simp only [γ, gaussianLatticeMk_val, x3_mk, x2_mk, y2_mk, t3]; ring
  · change toEuc (γ.val * p) 5 ∈ _; rw [toEuc_apply_five, y3_mul]
    convert hmem s3 using 1; simp only [γ, gaussianLatticeMk_val, y3_mk, x2_mk, y2_mk, s3]; ring

end ComplexHeisenberg

/-! ### The compact Iwasawa manifold `Γ \ H_ℂ` with descended metric and contact structure -/

/-- The **Iwasawa manifold** `Γ \ H_ℂ` equipped with its smooth real `6`-manifold structure,
descended Riemannian metric, and descended normal complex contact metric structure from
`ComplexHeisenberg` (named `IwasawaContactManifold` to avoid colliding with TauCeti's complex
threefold `TauCeti.IwasawaManifold` on `ℂ³`). -/
abbrev IwasawaContactManifold : Type :=
  MulAction.orbitRel.Quotient ComplexHeisenberg.gaussianLattice ComplexHeisenberg

namespace IwasawaContactManifold

open ComplexHeisenberg

/-- The canonical quotient projection `H_ℂ → Γ \ H_ℂ`. -/
abbrev mk : ComplexHeisenberg → IwasawaContactManifold := Quotient.mk _

/-- `mk` is surjective. -/
theorem mk_surjective : Function.Surjective mk := Quotient.mk_surjective

/-- Fibre characterization of `mk : ComplexHeisenberg → IwasawaContactManifold`. -/
theorem mk_eq_mk_iff {p q : ComplexHeisenberg} :
    mk p = mk q ↔ ∃ γ : gaussianLattice, γ.val * q = p := by
  rw [mk, Quotient.eq, MulAction.orbitRel_apply, MulAction.mem_orbit_iff]; rfl

/-- `IwasawaContactManifold` is compact, since every `gaussianLattice`-orbit meets `[0, 1]⁶`. -/
instance instCompactSpace : CompactSpace IwasawaContactManifold := by
  let K0 : Set (Fin 6 → ℝ) := Set.pi Set.univ fun _ : Fin 6 ↦ Icc (0 : ℝ) 1
  let e : ComplexHeisenberg ≃ₜ (Fin 6 → ℝ) :=
    toEucDiffeomorph.toHomeomorph.trans (PiLp.homeomorph 2 (fun _ : Fin 6 ↦ ℝ))
  have hK : IsCompact (e ⁻¹' K0) := e.isCompact_preimage.2 (isCompact_univ_pi fun _ ↦ isCompact_Icc)
  exact TauCeti.MulAction.compactSpace_orbitRelQuotient_of_isCompact hK fun p ↦ by
    obtain ⟨γ, hγ⟩ := exists_gaussianLattice_smul_mem_unitCube p
    refine ⟨γ, fun i _ ↦ ?_⟩
    change toEucDiffeomorph (γ • p) i ∈ Icc (0 : ℝ) 1
    rw [congrArg (fun v : E6 ↦ v i) (congrFun coe_toEucDiffeomorph (γ • p))]; exact hγ i

/-- `IwasawaContactManifold` is nontrivial (e.g. `mk 1 ≠ mk (1/2, 0, ..., 0)`). -/
instance instNontrivial : Nontrivial IwasawaContactManifold := by
  refine ⟨⟨mk 1, mk (ComplexHeisenberg.mk (1 / 2) 0 0 0 0 0), fun h ↦ ?_⟩⟩
  obtain ⟨γ, hγ⟩ := mk_eq_mk_iff.mp h
  have hx := congrArg ComplexHeisenberg.x1 hγ; simp only [x1_mul, x1_mk, x1_one] at hx
  obtain ⟨n, hn⟩ := (mem_gaussianLattice_iff γ.val).mp γ.property 0
  rw [toEuc_apply_zero] at hn; rw [hn] at hx
  have h2 : (2 * n : ℤ) = -1 := by apply Int.cast_injective (α := ℝ); push_cast; linarith
  omega

/-- The quotient projection `mk` is a smooth local diffeomorphism. -/
theorem isLocalDiffeomorph_mk {n : ℕ∞ω} : IsLocalDiffeomorph I6 I6 n mk :=
  isLocalDiffeomorph_quotientMk

private def upMetric :
    ContMDiffRiemannianMetric I6 ∞ E6 (fun p : ComplexHeisenberg ↦ TangentSpace I6 p) :=
  ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle

private theorem upMetric_inner (p : ComplexHeisenberg) (v w : TangentSpace I6 p) :
    upMetric.inner p v w = inner ℝ v w := by
  rw [upMetric, ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle_inner]; rfl

private theorem deck_eq_toIsom (γ : gaussianLattice) :
    (fun x : ComplexHeisenberg ↦ γ • x) = (toIsom γ.val : ComplexHeisenberg → _) :=
  funext fun x ↦ (toIsom_apply γ.val x).symm

private theorem upMetric_deck_invariant (γ : gaussianLattice) (p : ComplexHeisenberg)
    (v w : TangentSpace I6 p) :
    upMetric.inner (γ • p) (mfderiv I6 I6 (γ • ·) p v) (mfderiv I6 I6 (γ • ·) p w) =
      upMetric.inner p v w := by
  rw [upMetric_inner, upMetric_inner]; have hpt : γ • p = toIsom γ.val p :=
      (toIsom_apply γ.val p).symm
  revert v w; rw [deck_eq_toIsom γ, hpt]; exact (ComplexHeisenberg.toIsom γ.val).inner_mfderiv p

/-- The descended smooth Riemannian metric on `IwasawaContactManifold`. -/
def riemannianMetric :
    ContMDiffRiemannianMetric I6 ∞ E6 (fun q : IwasawaContactManifold ↦ TangentSpace I6 q) :=
  upMetric.quotient upMetric_deck_invariant

/-- `IwasawaContactManifold` carries the descended Riemannian metric. -/
instance instRiemannianBundle :
    RiemannianBundle (fun q : IwasawaContactManifold ↦ TangentSpace I6 q) :=
  ⟨riemannianMetric.toRiemannianMetric⟩

/-- The descended Riemannian metric on `IwasawaContactManifold` is smooth. -/
instance instIsContMDiffRiemannianBundle :
    IsContMDiffRiemannianBundle I6 ∞ E6 (fun q : IwasawaContactManifold ↦ TangentSpace I6 q) :=
  Bundle.instIsContMDiffRiemannianBundle riemannianMetric

/-- The descended Riemannian metric on `IwasawaContactManifold` is continuous. -/
instance instIsContinuousRiemannianBundle :
    IsContinuousRiemannianBundle E6 (fun q : IwasawaContactManifold ↦ TangentSpace I6 q) :=
  Bundle.instIsContinuousRiemannianBundle riemannianMetric.toContinuousRiemannianMetric

/-- The quotient projection `mk` is a local Riemannian isometry. -/
theorem isLocalRiemannianIsometry_mk : IsLocalRiemannianIsometry I6 I6 mk where
  contMDiff := (isLocalDiffeomorph_mk (n := ∞)).contMDiff
  isInvertible_mfderiv p := (isLocalDiffeomorph_mk (n := ∞)).isInvertible_mfderiv (by simp) p
  inner_mfderiv p v w := by
    have hq := upMetric.quotient_inner_mfderiv upMetric_deck_invariant p v w
    rw [upMetric_inner] at hq
    exact (ContMDiffRiemannianMetric.inner_riemannianBundle riemannianMetric _ _ _).trans hq

private theorem mfderiv_mk_frame_invariant (k : Fin 6) (γ : gaussianLattice)
    (p : ComplexHeisenberg) :
    mfderiv I6 I6 mk (γ • p) (ComplexHeisenberg.frame k (γ • p)) ≍
      mfderiv I6 I6 mk p (ComplexHeisenberg.frame k p) := by
  have h1 := TauCeti.mfderiv_quotientMk_smul_apply (I := I6) (n := ∞) (G := gaussianLattice)
    (by simp) (isLocalRiemannianIsometry_mk.mdifferentiableAt (γ • p)) (ComplexHeisenberg.frame k p)
  have h2 : mfderiv I6 I6 (γ • · : ComplexHeisenberg → ComplexHeisenberg) p
      (ComplexHeisenberg.frame k p) = ComplexHeisenberg.frame k (γ • p) := by
    have hpt : γ • p = toIsom γ.val p := (toIsom_apply γ.val p).symm
    rw [deck_eq_toIsom γ, hpt]; exact mfderiv_toIsom_frame k γ.val p
  rw [h2] at h1; exact heq_of_eq h1

/-- Descended global orthonormal frame `{e₁, e₁*, e₂, e₂*, e₃, e₃*}` on `IwasawaContactManifold`. -/
def frame (k : Fin 6) : Π q : IwasawaContactManifold, TangentSpace I6 q :=
  TauCeti.MulAction.orbitRelQuotientRec (V := fun q : IwasawaContactManifold ↦ TangentSpace I6 q)
    (fun p ↦ mfderiv I6 I6 mk p (ComplexHeisenberg.frame k p)) (mfderiv_mk_frame_invariant k)

/-- The descended frame at `mk p` is `d(mk)_p (frame k p)`. -/
@[simp] theorem frame_mk (k : Fin 6) (p : ComplexHeisenberg) :
    frame k (mk p) = mfderiv I6 I6 mk p (ComplexHeisenberg.frame k p) :=
  TauCeti.MulAction.orbitRelQuotientRec_mk p

/-- Pullback of `frame k` along `mk` is `ComplexHeisenberg.frame k`. -/
theorem mpullback_frame (k : Fin 6) : mpullback I6 I6 mk (frame k) = ComplexHeisenberg.frame k :=
  funext fun p ↦ (isLocalRiemannianIsometry_mk.mpullback_apply_eq_iff _ _).2 (frame_mk k p)

/-- The descended frame `frame k` is smooth on `IwasawaContactManifold`. -/
theorem contMDiff_frame (k : Fin 6) :
    ContMDiff I6 ((I6).prod I6) ∞ (fun q : IwasawaContactManifold ↦
      (⟨q, frame k q⟩ : TangentBundle I6 IwasawaContactManifold)) :=
  (TauCeti.contMDiff_section_orbitRelQuotientRec_iff (I := I6) (n := ∞) (m := ∞)
    (G := gaussianLattice) (F := E6) (V := fun q : IwasawaContactManifold ↦ TangentSpace I6 q)
    (t := fun p ↦ mfderiv I6 I6 mk p (ComplexHeisenberg.frame k p))
    (ht := mfderiv_mk_frame_invariant k) le_rfl).2 <|
    (isLocalRiemannianIsometry_mk.contMDiff.contMDiff_tangentMap (m := ∞) (by simp)).comp
      (ComplexHeisenberg.contMDiff_frame k)

/-- The descended frame `{frame k q}` is orthonormal at every `q : IwasawaContactManifold`. -/
@[simp] theorem inner_frame (i j : Fin 6) (q : IwasawaContactManifold) :
    inner ℝ (frame i q) (frame j q) = if i = j then 1 else 0 := by
  obtain ⟨p, rfl⟩ := mk_surjective q
  rw [frame_mk, frame_mk, isLocalRiemannianIsometry_mk.inner_mfderiv, ComplexHeisenberg.inner_frame]

private def JLin (q : IwasawaContactManifold) : TangentSpace I6 q →ₗ[ℝ] TangentSpace I6 q where
  toFun v := inner ℝ v (frame 1 q) • frame 0 q - inner ℝ v (frame 0 q) • frame 1 q +
    inner ℝ v (frame 3 q) • frame 2 q - inner ℝ v (frame 2 q) • frame 3 q +
    inner ℝ v (frame 5 q) • frame 4 q - inner ℝ v (frame 4 q) • frame 5 q
  map_add' v w := by simp only [inner_add_left, add_smul]; module
  map_smul' c v := by
    simp only [inner_smul_left, RCLike.conj_to_real, RingHom.id_apply, mul_smul]; module

private def GLin (q : IwasawaContactManifold) : TangentSpace I6 q →ₗ[ℝ] TangentSpace I6 q where
  toFun v := inner ℝ v (frame 2 q) • frame 0 q - inner ℝ v (frame 3 q) • frame 1 q -
    inner ℝ v (frame 0 q) • frame 2 q + inner ℝ v (frame 1 q) • frame 3 q
  map_add' v w := by simp only [inner_add_left, add_smul]; module
  map_smul' c v := by
    simp only [inner_smul_left, RCLike.conj_to_real, RingHom.id_apply, mul_smul]; module

private theorem JLin_mfderiv_mk (p : ComplexHeisenberg) (v : TangentSpace I6 p) :
    JLin (mk p) (mfderiv I6 I6 mk p v) = mfderiv I6 I6 mk p (complexHeisenbergContact.J p v) := by
  simp only [JLin, LinearMap.coe_mk, AddHom.coe_mk, frame_mk,
    isLocalRiemannianIsometry_mk.inner_mfderiv, ← coframe_eq_inner_frame,
    complexHeisenbergContact_J_apply, map_add, map_sub, map_smul]

private theorem GLin_mfderiv_mk (p : ComplexHeisenberg) (v : TangentSpace I6 p) :
    GLin (mk p) (mfderiv I6 I6 mk p v) = mfderiv I6 I6 mk p (complexHeisenbergContact.G p v) := by
  simp only [GLin, LinearMap.coe_mk, AddHom.coe_mk, frame_mk,
    isLocalRiemannianIsometry_mk.inner_mfderiv, ← coframe_eq_inner_frame,
    complexHeisenbergContact_G_apply, map_add, map_sub, map_smul]

private theorem contMDiff_inner_smul_frame (k j : Fin 6)
    {X : Π q : IwasawaContactManifold, TangentSpace I6 q}
    (hX : ContMDiff I6 ((I6).prod I6) ∞ (fun q : IwasawaContactManifold ↦
      (⟨q, X q⟩ : TangentBundle I6 IwasawaContactManifold))) :
    ContMDiff I6 ((I6).prod I6) ∞ (fun q : IwasawaContactManifold ↦
      (⟨q, inner ℝ (X q) (frame k q) • frame j q⟩ : TangentBundle I6 IwasawaContactManifold)) :=
  (ContMDiff.inner_bundle (IB := I6) (F := E6)
    (E := fun q : IwasawaContactManifold ↦ TangentSpace I6 q) hX
    (IwasawaContactManifold.contMDiff_frame k)).smul_section
    (IwasawaContactManifold.contMDiff_frame j)

end IwasawaContactManifold

section IwasawaContactStructure

open ComplexHeisenberg IwasawaContactManifold
local notation "proj" => IwasawaContactManifold.mk

/-- The descended normal complex contact metric structure on `IwasawaContactManifold = Γ \ H_ℂ`. -/
def iwasawaComplexContact : ComplexAlmostContactMetricStructure I6 IwasawaContactManifold where
  J := IwasawaContactManifold.JLin
  G := IwasawaContactManifold.GLin
  U := IwasawaContactManifold.frame 4
  contMDiff_J_apply _ hX :=
    have hs (k j : Fin 6) := contMDiff_inner_smul_frame k j hX
    (((((hs 1 0).sub_section (hs 0 1)).add_section (hs 3 2)).sub_section
      (hs 2 3)).add_section (hs 5 4)).sub_section (hs 4 5)
  contMDiff_G_apply _ hX :=
    have hs (k j : Fin 6) := contMDiff_inner_smul_frame k j hX
    (((hs 2 0).sub_section (hs 3 1)).sub_section (hs 0 2)).add_section (hs 1 3)
  contMDiff_U := IwasawaContactManifold.contMDiff_frame 4
  J_sq q w := by
    obtain ⟨p, rfl⟩ := mk_surjective q
    obtain ⟨v, rfl⟩ := isLocalRiemannianIsometry_mk.mfderiv_surjective p w
    rw [JLin_mfderiv_mk, JLin_mfderiv_mk, complexHeisenbergContact.J_sq, map_neg]
  inner_J_J q w₁ w₂ := by
    obtain ⟨p, rfl⟩ := mk_surjective q
    obtain ⟨v₁, rfl⟩ := isLocalRiemannianIsometry_mk.mfderiv_surjective p w₁
    obtain ⟨v₂, rfl⟩ := isLocalRiemannianIsometry_mk.mfderiv_surjective p w₂
    rw [JLin_mfderiv_mk, JLin_mfderiv_mk, isLocalRiemannianIsometry_mk.inner_mfderiv,
      isLocalRiemannianIsometry_mk.inner_mfderiv, complexHeisenbergContact.inner_J_J]
  inner_U_U q := IwasawaContactManifold.inner_frame 4 4 q
  G_sq q w := by
    obtain ⟨p, rfl⟩ := mk_surjective q
    obtain ⟨v, rfl⟩ := isLocalRiemannianIsometry_mk.mfderiv_surjective p w
    rw [GLin_mfderiv_mk, GLin_mfderiv_mk, frame_mk, JLin_mfderiv_mk,
      ← map_neg (mfderiv I6 I6 proj p) v, ← map_neg (mfderiv I6 I6 proj p) _,
      isLocalRiemannianIsometry_mk.inner_mfderiv, isLocalRiemannianIsometry_mk.inner_mfderiv,
      frame_four_eq_e3, ← complexHeisenbergContact_U, complexHeisenbergContact.G_sq]
    simp [map_add, map_neg, map_smul]
  G_J q w := by
    obtain ⟨p, rfl⟩ := mk_surjective q
    obtain ⟨v, rfl⟩ := isLocalRiemannianIsometry_mk.mfderiv_surjective p w
    rw [JLin_mfderiv_mk, GLin_mfderiv_mk, GLin_mfderiv_mk, JLin_mfderiv_mk, ← map_neg,
      complexHeisenbergContact.G_J]
  G_U q := by
    obtain ⟨p, rfl⟩ := mk_surjective q
    rw [frame_mk, GLin_mfderiv_mk, frame_four_eq_e3, complexHeisenbergContact_G_e3, map_zero]
  inner_G_right q w₁ w₂ := by
    obtain ⟨p, rfl⟩ := mk_surjective q
    obtain ⟨v₁, rfl⟩ := isLocalRiemannianIsometry_mk.mfderiv_surjective p w₁
    obtain ⟨v₂, rfl⟩ := isLocalRiemannianIsometry_mk.mfderiv_surjective p w₂
    rw [GLin_mfderiv_mk, GLin_mfderiv_mk, isLocalRiemannianIsometry_mk.inner_mfderiv,
      isLocalRiemannianIsometry_mk.inner_mfderiv, complexHeisenbergContact.inner_G_right]

/-- The local isometry `mk` intertwines `iwasawaComplexContact.J`. -/
@[simp] theorem iwasawaComplexContact_J_mfderiv_mk (p : ComplexHeisenberg) (v : TangentSpace I6 p) :
    iwasawaComplexContact.J (proj p) (mfderiv I6 I6 proj p v) =
      mfderiv I6 I6 proj p (complexHeisenbergContact.J p v) := JLin_mfderiv_mk p v

/-- The local isometry `mk` intertwines `iwasawaComplexContact.G`. -/
@[simp] theorem iwasawaComplexContact_G_mfderiv_mk (p : ComplexHeisenberg) (v : TangentSpace I6 p) :
    iwasawaComplexContact.G (proj p) (mfderiv I6 I6 proj p v) =
      mfderiv I6 I6 proj p (complexHeisenbergContact.G p v) := GLin_mfderiv_mk p v

/-- The local isometry `mk` intertwines `iwasawaComplexContact.H`. -/
@[simp] theorem iwasawaComplexContact_H_mfderiv_mk (p : ComplexHeisenberg) (v : TangentSpace I6 p) :
    iwasawaComplexContact.H (proj p) (mfderiv I6 I6 proj p v) =
      mfderiv I6 I6 proj p (complexHeisenbergContact.H p v) := by
  rw [ComplexAlmostContactMetricStructure.H_apply, ComplexAlmostContactMetricStructure.H_apply,
    iwasawaComplexContact_J_mfderiv_mk, iwasawaComplexContact_G_mfderiv_mk]

/-- The first Reeb vector field `U` on `IwasawaContactManifold` is `frame 4`. -/
@[simp] theorem iwasawaComplexContact_U (q : IwasawaContactManifold) :
    iwasawaComplexContact.U q = IwasawaContactManifold.frame 4 q := by rfl

/-- The second Reeb vector field `V` on `IwasawaContactManifold` is `frame 5`. -/
@[simp] theorem iwasawaComplexContact_V (q : IwasawaContactManifold) :
    iwasawaComplexContact.V q = IwasawaContactManifold.frame 5 q := by
  obtain ⟨p, rfl⟩ := mk_surjective q
  rw [ComplexAlmostContactMetricStructure.V_def, iwasawaComplexContact_U, frame_mk,
    iwasawaComplexContact_J_mfderiv_mk, ← map_neg, frame_four_eq_e3,
    complexHeisenbergContact_J_e3, neg_neg, ← frame_five_eq_e3s, frame_mk]

/-- The local isometry `mk` intertwines `iwasawaComplexContact.u`. -/
@[simp] theorem iwasawaComplexContact_u_mfderiv_mk (p : ComplexHeisenberg) (v : TangentSpace I6 p) :
    iwasawaComplexContact.u (proj p) (mfderiv I6 I6 proj p v) = complexHeisenbergContact.u p v := by
  rw [ComplexAlmostContactMetricStructure.u_def, iwasawaComplexContact_U, frame_mk,
    isLocalRiemannianIsometry_mk.inner_mfderiv, ← coframe_eq_inner_frame,
    complexHeisenbergContact_u]

/-- The local isometry `mk` intertwines `iwasawaComplexContact.v`. -/
@[simp] theorem iwasawaComplexContact_v_mfderiv_mk (p : ComplexHeisenberg) (v : TangentSpace I6 p) :
    iwasawaComplexContact.v (proj p) (mfderiv I6 I6 proj p v) = complexHeisenbergContact.v p v := by
  rw [ComplexAlmostContactMetricStructure.v_def, iwasawaComplexContact_V, frame_mk,
    isLocalRiemannianIsometry_mk.inner_mfderiv, ← coframe_eq_inner_frame,
    complexHeisenbergContact_v]

private theorem U_mk (p : ComplexHeisenberg) :
    iwasawaComplexContact.U (proj p) = mfderiv I6 I6 proj p (complexHeisenbergContact.U p) := by
  rw [iwasawaComplexContact_U, frame_mk, frame_four_eq_e3, complexHeisenbergContact_U]

private theorem V_mk (p : ComplexHeisenberg) :
    iwasawaComplexContact.V (proj p) = mfderiv I6 I6 proj p (complexHeisenbergContact.V p) := by
  rw [iwasawaComplexContact_V, frame_mk, frame_five_eq_e3s, complexHeisenbergContact_V]

/-- On `IwasawaContactManifold`, `∇_w U = -G w`. -/
@[simp] theorem iwasawaComplexContact_covDerivU (q : IwasawaContactManifold)
    (w : TangentSpace I6 q) :
    iwasawaComplexContact.covDerivU q w = -iwasawaComplexContact.G q w := by
  obtain ⟨p, rfl⟩ := mk_surjective q
  obtain ⟨v, rfl⟩ := isLocalRiemannianIsometry_mk.mfderiv_surjective p w
  have hU : iwasawaComplexContact.U = IwasawaContactManifold.frame 4 :=
    funext iwasawaComplexContact_U
  rw [ComplexAlmostContactMetricStructure.covDerivU_def, hU]
  have hnat := isLocalRiemannianIsometry_mk.mfderiv_leviCivitaConnection_mpullback
    ((IwasawaContactManifold.contMDiff_frame 4).mdifferentiable (by simp) (proj p)) v
  rw [mpullback_frame, frame_four_eq_e3] at hnat; rw [← hnat]
  change mfderiv I6 I6 proj p (complexHeisenbergContact.covDerivU p v) = _
  rw [complexHeisenbergContact_covDerivU, map_neg, iwasawaComplexContact_G_mfderiv_mk]

/-- On `IwasawaContactManifold`, `∇_w V = -H w`. -/
@[simp] theorem iwasawaComplexContact_covDerivV (q : IwasawaContactManifold)
    (w : TangentSpace I6 q) :
    iwasawaComplexContact.covDerivV q w = -iwasawaComplexContact.H q w := by
  obtain ⟨p, rfl⟩ := mk_surjective q
  obtain ⟨v, rfl⟩ := isLocalRiemannianIsometry_mk.mfderiv_surjective p w
  have hV : iwasawaComplexContact.V = IwasawaContactManifold.frame 5 :=
    funext iwasawaComplexContact_V
  rw [ComplexAlmostContactMetricStructure.covDerivV_def, hV]
  have hnat := isLocalRiemannianIsometry_mk.mfderiv_leviCivitaConnection_mpullback
    ((IwasawaContactManifold.contMDiff_frame 5).mdifferentiable (by simp) (proj p)) v
  have hVup : ComplexHeisenberg.frame 5 = complexHeisenbergContact.V :=
    funext fun r ↦ frame_five_eq_e3s.symm ▸ (complexHeisenbergContact_V r).symm
  rw [mpullback_frame, hVup] at hnat; rw [← hnat]
  change mfderiv I6 I6 proj p (complexHeisenbergContact.covDerivV p v) = _
  rw [complexHeisenbergContact_covDerivV, map_neg, iwasawaComplexContact_H_mfderiv_mk]

/-- The connection `1`-form `σ` vanishes identically on `IwasawaContactManifold`. -/
@[simp] theorem iwasawaComplexContact_sigma (q : IwasawaContactManifold) (w : TangentSpace I6 q) :
    iwasawaComplexContact.sigma q w = 0 := by
  rw [ComplexAlmostContactMetricStructure.sigma_def, iwasawaComplexContact_covDerivU,
    inner_neg_left, iwasawaComplexContact.inner_V_right, iwasawaComplexContact.v_G, neg_zero]

/-- `IwasawaContactManifold` is a complex contact metric manifold. -/
instance instIsComplexContactMetricIwasawaComplexContact :
    iwasawaComplexContact.IsComplexContactMetric :=
  isComplexContactMetric_of_covDeriv _ iwasawaComplexContact_covDerivU
    iwasawaComplexContact_covDerivV

private theorem covDeriv_endo_mk
    {Fup : Π p : ComplexHeisenberg, TangentSpace I6 p →ₗ[ℝ] TangentSpace I6 p}
    {Fdn : Π q : IwasawaContactManifold, TangentSpace I6 q →ₗ[ℝ] TangentSpace I6 q}
    {Dup : Π p : ComplexHeisenberg, TangentSpace I6 p → TangentSpace I6 p → TangentSpace I6 p}
    {Ddn : Π q : IwasawaContactManifold, TangentSpace I6 q → TangentSpace I6 q → TangentSpace I6 q}
    (hF : ∀ p v, Fdn (proj p) (mfderiv I6 I6 proj p v) = mfderiv I6 I6 proj p (Fup p v))
    (hFsm : ∀ {Y : Π q : IwasawaContactManifold, TangentSpace I6 q},
      ContMDiff I6 ((I6).prod I6) ∞ (fun q ↦ (⟨q, Y q⟩ : TangentBundle I6 IwasawaContactManifold)) →
      ContMDiff I6 ((I6).prod I6) ∞
        (fun q ↦ (⟨q, Fdn q (Y q)⟩ : TangentBundle I6 IwasawaContactManifold)))
    (hDup : ∀ {X : Π p : ComplexHeisenberg, TangentSpace I6 p},
      ContMDiff I6 ((I6).prod I6) ∞ (fun p ↦ (⟨p, X p⟩ : TangentBundle I6 ComplexHeisenberg)) →
      ∀ p v, Dup p v (X p) = leviCivitaConnection I6 ComplexHeisenberg (fun r ↦ Fup r (X r)) p v -
        Fup p (leviCivitaConnection I6 ComplexHeisenberg X p v))
    (hDdn : ∀ {Y : Π q : IwasawaContactManifold, TangentSpace I6 q},
      ContMDiff I6 ((I6).prod I6) ∞ (fun q ↦ (⟨q, Y q⟩ : TangentBundle I6 IwasawaContactManifold)) →
      ∀ q w, Ddn q w (Y q) =
        leviCivitaConnection I6 IwasawaContactManifold (fun r ↦ Fdn r (Y r)) q w -
        Fdn q (leviCivitaConnection I6 IwasawaContactManifold Y q w))
    (p : ComplexHeisenberg) (v₁ v₂ : TangentSpace I6 p) :
    Ddn (proj p) (mfderiv I6 I6 proj p v₁) (mfderiv I6 I6 proj p v₂) =
      mfderiv I6 I6 proj p (Dup p v₁ v₂) := by
  obtain ⟨Y, hY, hYv₂, hYmk⟩ := isLocalRiemannianIsometry_mk.exists_contMDiff_mpullback_apply_eq v₂
  rw [← hYmk, hDdn hY (proj p), ← hYv₂, hDup (isLocalRiemannianIsometry_mk.contMDiff_mpullback hY)
    p v₁, map_sub, ← hF, isLocalRiemannianIsometry_mk.mfderiv_leviCivitaConnection_mpullback
      (hY.mdifferentiable (by simp) (proj p))]
  have hFY : (fun r ↦ Fup r (mpullback I6 I6 proj Y r)) =
      mpullback I6 I6 proj (fun q ↦ Fdn q (Y q)) := by
    funext r; symm; refine (isLocalRiemannianIsometry_mk.mpullback_apply_eq_iff _ _).2 ?_
    rw [← hF, isLocalRiemannianIsometry_mk.mfderiv_apply_mpullback]
  rw [hFY]; congr 1; exact (isLocalRiemannianIsometry_mk.mfderiv_leviCivitaConnection_mpullback
    ((hFsm hY).mdifferentiable (by simp) (proj p)) v₁).symm

/-- The local isometry `mk` intertwines the first Ishihara–Konishi tensor `S`. -/
theorem iwasawaComplexContact_ishiharaKonishiS_mfderiv_mk (p : ComplexHeisenberg)
    (v₁ v₂ : TangentSpace I6 p) :
    iwasawaComplexContact.ishiharaKonishiS (proj p)
        (mfderiv I6 I6 proj p v₁) (mfderiv I6 I6 proj p v₂) =
      mfderiv I6 I6 proj p (complexHeisenbergContact.ishiharaKonishiS p v₁ v₂) := by
  have hcG := covDeriv_endo_mk iwasawaComplexContact_G_mfderiv_mk
    (fun hY ↦ iwasawaComplexContact.contMDiff_G_apply hY)
    (fun hX ↦ complexHeisenbergContact.covDerivG_apply hX)
    (fun hY ↦ iwasawaComplexContact.covDerivG_apply hY) p
  rw [ComplexAlmostContactMetricStructure.ishiharaKonishiS_def,
    ComplexAlmostContactMetricStructure.ishiharaKonishiS_def,
    ComplexAlmostContactMetricStructure.nijenhuisG_def,
    ComplexAlmostContactMetricStructure.nijenhuisG_def]
  simp only [U_mk, V_mk, iwasawaComplexContact_G_mfderiv_mk, iwasawaComplexContact_H_mfderiv_mk,
    hcG, isLocalRiemannianIsometry_mk.inner_mfderiv, iwasawaComplexContact_v_mfderiv_mk,
    iwasawaComplexContact_sigma, complexHeisenbergContact_sigma, zero_smul, sub_zero, add_zero,
    map_add, map_sub, map_smul]

/-- The local isometry `mk` intertwines the second Ishihara–Konishi tensor `T`. -/
theorem iwasawaComplexContact_ishiharaKonishiT_mfderiv_mk (p : ComplexHeisenberg)
    (v₁ v₂ : TangentSpace I6 p) :
    iwasawaComplexContact.ishiharaKonishiT (proj p)
        (mfderiv I6 I6 proj p v₁) (mfderiv I6 I6 proj p v₂) =
      mfderiv I6 I6 proj p (complexHeisenbergContact.ishiharaKonishiT p v₁ v₂) := by
  have hcH := covDeriv_endo_mk iwasawaComplexContact_H_mfderiv_mk
    (fun hY ↦ iwasawaComplexContact.contMDiff_H_apply hY)
    (fun hX ↦ complexHeisenbergContact.covDerivH_apply hX)
    (fun hY ↦ iwasawaComplexContact.covDerivH_apply hY) p
  rw [ComplexAlmostContactMetricStructure.ishiharaKonishiT_def,
    ComplexAlmostContactMetricStructure.ishiharaKonishiT_def,
    ComplexAlmostContactMetricStructure.nijenhuisH_def,
    ComplexAlmostContactMetricStructure.nijenhuisH_def]
  simp only [U_mk, V_mk, iwasawaComplexContact_G_mfderiv_mk, iwasawaComplexContact_H_mfderiv_mk,
    hcH, isLocalRiemannianIsometry_mk.inner_mfderiv, iwasawaComplexContact_u_mfderiv_mk,
    iwasawaComplexContact_sigma, complexHeisenbergContact_sigma, zero_smul, sub_zero, add_zero,
    map_add, map_sub, map_smul]

/-- The compact Iwasawa manifold `IwasawaContactManifold` is Korkmaz-normal. -/
instance instIsKorkmazNormalIwasawaComplexContact :
    iwasawaComplexContact.IsKorkmazNormal where
  ishiharaKonishiS_horiz q w₁ w₂ hw₁ hw₂ := by
    obtain ⟨p, rfl⟩ := mk_surjective q
    obtain ⟨v₁, rfl⟩ := isLocalRiemannianIsometry_mk.mfderiv_surjective p w₁
    obtain ⟨v₂, rfl⟩ := isLocalRiemannianIsometry_mk.mfderiv_surjective p w₂
    rw [iwasawaComplexContact_ishiharaKonishiS_mfderiv_mk,
      instIsKorkmazNormalComplexHeisenbergContact.ishiharaKonishiS_horiz p v₁ v₂
        ⟨by simpa using hw₁.1, by simpa using hw₁.2⟩
        ⟨by simpa using hw₂.1, by simpa using hw₂.2⟩, map_zero]
  ishiharaKonishiT_horiz q w₁ w₂ hw₁ hw₂ := by
    obtain ⟨p, rfl⟩ := mk_surjective q
    obtain ⟨v₁, rfl⟩ := isLocalRiemannianIsometry_mk.mfderiv_surjective p w₁
    obtain ⟨v₂, rfl⟩ := isLocalRiemannianIsometry_mk.mfderiv_surjective p w₂
    rw [iwasawaComplexContact_ishiharaKonishiT_mfderiv_mk,
      instIsKorkmazNormalComplexHeisenbergContact.ishiharaKonishiT_horiz p v₁ v₂
        ⟨by simpa using hw₁.1, by simpa using hw₁.2⟩
        ⟨by simpa using hw₂.1, by simpa using hw₂.2⟩, map_zero]
  ishiharaKonishiS_U q w := by
    obtain ⟨p, rfl⟩ := mk_surjective q
    obtain ⟨v, rfl⟩ := isLocalRiemannianIsometry_mk.mfderiv_surjective p w
    rw [U_mk, iwasawaComplexContact_ishiharaKonishiS_mfderiv_mk,
      instIsKorkmazNormalComplexHeisenbergContact.ishiharaKonishiS_U, map_zero]
  ishiharaKonishiT_V q w := by
    obtain ⟨p, rfl⟩ := mk_surjective q
    obtain ⟨v, rfl⟩ := isLocalRiemannianIsometry_mk.mfderiv_surjective p w
    rw [V_mk, iwasawaComplexContact_ishiharaKonishiT_mfderiv_mk,
      instIsKorkmazNormalComplexHeisenbergContact.ishiharaKonishiT_V, map_zero]

/-- The compact Iwasawa manifold is not Ishihara–Konishi normal. -/
theorem not_isIshiharaKonishiNormal_iwasawaComplexContact :
    ¬ iwasawaComplexContact.IsIshiharaKonishiNormal := by
  intro h
  have hS := h.ishiharaKonishiS_eq_zero (proj 1)
    (IwasawaContactManifold.frame 0 (proj 1)) (IwasawaContactManifold.frame 5 (proj 1))
  rw [frame_mk, frame_mk, iwasawaComplexContact_ishiharaKonishiS_mfderiv_mk, frame_zero_eq_e1,
    frame_five_eq_e3s, complexHeisenbergContact_ishiharaKonishiS_e1_e3s, map_smul] at hS
  have hinner := congrArg (fun w ↦ inner ℝ w (IwasawaContactManifold.frame 3 (proj 1))) hS
  rw [inner_smul_left, inner_zero_left, frame_mk, frame_three_eq_e2s,
    isLocalRiemannianIsometry_mk.inner_mfderiv, ← frame_three_eq_e2s,
    ComplexHeisenberg.inner_frame] at hinner
  norm_num at hinner

/-- The Ricci tensor of `IwasawaContactManifold` on the descended orthonormal frame has eigenvalues
`-4` on `{e₁, e₁*, e₂, e₂*}` and `+4` on `{e₃, e₃*}`. -/
theorem IwasawaContactManifold.ricciTensor_frame (q : IwasawaContactManifold) (i j : Fin 6) :
    (leviCivitaConnection I6 IwasawaContactManifold).ricciTensor q (frame i q) (frame j q) =
      if i = j then (if i.val < 4 then (-4 : ℝ) else 4) else 0 := by
  obtain ⟨p, rfl⟩ := mk_surjective q
  rw [frame_mk, frame_mk, isLocalRiemannianIsometry_mk.ricciTensor_mfderiv,
    ComplexHeisenberg.ricciTensor_frame]

/-- The scalar curvature of `IwasawaContactManifold` is constantly `-8`. -/
@[simp] theorem IwasawaContactManifold.scalarCurvature_eq (q : IwasawaContactManifold) :
    (leviCivitaConnection I6 IwasawaContactManifold).scalarCurvature q = -8 := by
  obtain ⟨p, rfl⟩ := mk_surjective q
  rw [isLocalRiemannianIsometry_mk.scalarCurvature_map, ComplexHeisenberg.scalarCurvature_eq]

/-- Exact sectional curvatures of all descended frame `2`-planes on `IwasawaContactManifold`. -/
theorem IwasawaContactManifold.sectionalCurvature_frame (q : IwasawaContactManifold)
    (i j : Fin 6) (hij : i ≠ j) :
    (leviCivitaConnection I6 IwasawaContactManifold).sectionalCurvature
        (isLeviCivitaConnection_leviCivitaConnection (I := I6)
          (M := IwasawaContactManifold)).isMetricCompatible q (frame i q) (frame j q) =
      if i.val / 2 = j.val / 2 then (0 : ℝ) else if i.val < 4 ∧ j.val < 4 then -3 else 1 := by
  obtain ⟨p, rfl⟩ := mk_surjective q
  rw [frame_mk, frame_mk, isLocalRiemannianIsometry_mk.sectionalCurvature_mfderiv,
    ComplexHeisenberg.sectionalCurvature_frame p i j hij]

end IwasawaContactStructure

end TauCeti
