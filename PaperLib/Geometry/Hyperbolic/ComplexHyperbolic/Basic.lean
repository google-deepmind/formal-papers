/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Hyperbolic.SiegelSpace.Basic
public import PaperLib.Geometry.Hyperbolic.SiegelSpace.Metric
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Projectivization.Basic
public import TauCeti.GroupTheory.SpecificGroups.Heisenberg.Basic

import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Complex Hyperbolic Plane, Siegel Domain, Heisenberg Group, and Cygan Metric

This module formalizes the projective, Siegel domain, and horospherical models of the complex
hyperbolic plane $\mathbf{H}^2_{\mathbb{C}}$ associated with the signature-$(2, 1)$ Hermitian form
$J_{2,1}$ on $\mathbb{C}^{2,1}$, together with the three-dimensional Heisenberg group, canonical
bridges to `ComplexHyperbolic.SiegelSpace` and `TauCeti.HeisenbergGroup`, and the left-invariant
Korányi–Cygan metric.

## Main definitions

- `PaperLib.ComplexHyperbolic.J21`, `PaperLib.ComplexHyperbolic.hermForm`,
  `PaperLib.ComplexHyperbolic.hermQuad`, `PaperLib.ComplexHyperbolic.toSiegelVec`: anti-diagonal
  signature-$(2, 1)$ Hermitian matrix, sesquilinear form, real quadratic form on $\mathbb{C}^3$,
  and canonical linear equivalence to `ComplexHyperbolic.siegelForm` coordinates.
- `PaperLib.ComplexHyperbolic.IsNegativeLine`, `PaperLib.ComplexHyperbolic.IsNullLine`,
  `PaperLib.ComplexHyperbolic.Plane`, `PaperLib.ComplexHyperbolic.Boundary`,
  `PaperLib.ComplexHyperbolic.qInf`, `PaperLib.ComplexHyperbolic.qZero`,
  `PaperLib.ComplexHyperbolic.siegelDomainTwo`,
  `PaperLib.ComplexHyperbolic.siegelDomainTwoEquivSiegelDomain`,
  `PaperLib.ComplexHyperbolic.siegelDomainTwoEquivSiegelSpace`,
  `PaperLib.ComplexHyperbolic.affineLift`, `PaperLib.ComplexHyperbolic.siegelEquivPlane`:
  projective complex hyperbolic plane, ideal boundary, distinguished boundary points,
  left-half-space Siegel domain model, and equivalences with `ComplexHyperbolic.siegelDomain` and
  `ComplexHyperbolic.SiegelSpace`.
- `PaperLib.ComplexHyperbolic.Heisenberg`, `PaperLib.ComplexHyperbolic.instGroupHeisenberg`,
  `PaperLib.ComplexHyperbolic.Heisenberg.verticalSubgroup`,
  `PaperLib.ComplexHyperbolic.Heisenberg.proj`,
  `PaperLib.ComplexHyperbolic.Heisenberg.equivSiegelHeisenberg`,
  `PaperLib.ComplexHyperbolic.Heisenberg.equivTauCetiHeisenberg`: three-dimensional Heisenberg
  group, vertical central subgroup, horizontal projection, and canonical group isomorphisms with
  `ComplexHyperbolic.SiegelHeisenberg` and `TauCeti.HeisenbergGroup`.
- `PaperLib.ComplexHyperbolic.horoLift`, `PaperLib.ComplexHyperbolic.horoPlane`,
  `PaperLib.ComplexHyperbolic.horoBoundary`, `PaperLib.ComplexHyperbolic.horoBoundaryEquiv`,
  `PaperLib.ComplexHyperbolic.cyganGaugeSq`, `PaperLib.ComplexHyperbolic.cyganSqDist`,
  `PaperLib.ComplexHyperbolic.cyganDist`, `PaperLib.ComplexHyperbolic.siegelCyganSqDist`:
  horospherical coordinates, Korányi–Cygan gauge, Cygan metric, and extended Cygan squared
  distance.

## Main results

- `PaperLib.ComplexHyperbolic.J21_conjTranspose`, `PaperLib.ComplexHyperbolic.J21_transpose`,
  `PaperLib.ComplexHyperbolic.J21_mul_J21`, `PaperLib.ComplexHyperbolic.hermForm_conj_symm`,
  `PaperLib.ComplexHyperbolic.hermQuad_eq`, `PaperLib.ComplexHyperbolic.hermQuad_smul`,
  `PaperLib.ComplexHyperbolic.siegelForm_toSiegelVec`,
  `PaperLib.ComplexHyperbolic.siegelQuad_toSiegelVec`: basic algebraic identities for the
  signature-$(2, 1)$ Hermitian form and preservation under `toSiegelVec`.
- `PaperLib.ComplexHyperbolic.Heisenberg.mem_center_iff`,
  `PaperLib.ComplexHyperbolic.Heisenberg.proj_surjective`,
  `PaperLib.ComplexHyperbolic.Heisenberg.ker_proj`: central extension structure of the Heisenberg
  group.
- `PaperLib.ComplexHyperbolic.cyganSqDist_eq_two_mul_norm_hermForm`,
  `PaperLib.ComplexHyperbolic.siegelCyganSqDist_eq_two_mul_norm_hermForm_of_mul_eq_zero`:
  Hermitian pairing formulas for the Cygan and extended Cygan squared distances.
- `PaperLib.ComplexHyperbolic.cyganDist_symm`, `PaperLib.ComplexHyperbolic.cyganDist_eq_zero_iff`,
  `PaperLib.ComplexHyperbolic.cyganDist_mul_left`, `PaperLib.ComplexHyperbolic.cyganDist_triangle`:
  left-invariant metric axioms for the Cygan distance.

## References

- W. M. Goldman (1999), *Complex Hyperbolic Geometry*, Oxford University Press,
  ISBN `0-19-853793-X`.
- J. Cygan (1981), "Subadditivity of Homogeneous Norms on Certain Nilpotent Lie Groups",
  *Proc. Amer. Math. Soc.* 83(1), 69–70, DOI `10.1090/s0002-9939-1981-0619983-8`.
* Tiehong Zhao, *Generators for the Euclidean Picard Modular Groups*, arXiv:1006.3331 (2010)
  (source licensed under CC-PDDC).

## Tags

complex hyperbolic plane, Siegel domain, Heisenberg group, horospherical coordinates, Cygan metric
-/

public section

open scoped ComplexConjugate InnerProductSpace LinearAlgebra.Projectivization Matrix

open ComplexHyperbolic (siegelForm siegelForm_mk siegelQuad siegelQuad_def siegelDomain
  mem_siegelDomain_iff SiegelSpace SiegelHeisenberg)

namespace PaperLib.ComplexHyperbolic

/-! ### Signature-(2, 1) Hermitian Form on `ℂ^{2,1}` -/

section HermitianForm

/-- The anti-diagonal $3 \times 3$ Hermitian matrix $J_{2,1}$ defining the signature-$(2, 1)$
Hermitian form on $\mathbb{C}^3$. -/
@[expose] def J21 : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j ↦ if (i : ℕ) + (j : ℕ) = 2 then 1 else 0

theorem J21_def :
    J21 = Matrix.of fun i j : Fin 3 ↦ if (i : ℕ) + (j : ℕ) = 2 then (1 : ℂ) else 0 := rfl

@[simp, grind =] theorem J21_apply (i j : Fin 3) :
    J21 i j = if (i : ℕ) + (j : ℕ) = 2 then 1 else 0 := rfl

/-- $J_{2,1}$ is Hermitian: $J_{2,1}^* = J_{2,1}$. -/
@[simp] theorem J21_conjTranspose : J21ᴴ = J21 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [J21]

/-- $J_{2,1}$ is symmetric: $J_{2,1}^{\mathsf{T}} = J_{2,1}$. -/
@[simp] theorem J21_transpose : J21ᵀ = J21 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [J21]

/-- $J_{2,1}$ is involutive: $J_{2,1}^2 = I_3$. -/
@[simp] theorem J21_mul_J21 : J21 * J21 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [J21, Matrix.mul_apply, Fin.sum_univ_three]

/-- The $\mathbb{C}$-linear equivalence $\mathbb{C}^3 \simeq_{\mathbb{C}} \mathbb{C} \times
\mathbb{C} \times \mathbb{C}$ sending $z \mapsto (-z_0, z_1, z_2)$, bridging `hermForm` with
`siegelForm`. -/
def toSiegelVec : (Fin 3 → ℂ) ≃ₗ[ℂ] (ℂ × ℂ × ℂ) where
  toFun z := (-z 0, z 1, z 2)
  invFun p := ![-p.1, p.2.1, p.2.2]
  left_inv z := by ext i; fin_cases i <;> simp
  right_inv p := by simp
  map_add' z w := Prod.ext (by simp; ring) (by simp)
  map_smul' c z := by simp [smul_eq_mul]

theorem toSiegelVec_def (z : Fin 3 → ℂ) : toSiegelVec z = (-z 0, z 1, z 2) := (rfl)

@[simp, grind =] theorem toSiegelVec_apply (z : Fin 3 → ℂ) :
    toSiegelVec z = (-z 0, z 1, z 2) := (rfl)

@[simp, grind =] theorem toSiegelVec_symm_apply (p : ℂ × ℂ × ℂ) :
    toSiegelVec.symm p = ![-p.1, p.2.1, p.2.2] := (rfl)

/-- The signature-$(2, 1)$ Hermitian form $\langle z, w \rangle_{2,1} = z^{\mathsf{T}} J_{2,1}
\overline{w} = z_0 \overline{w_2} + z_1 \overline{w_1} + z_2 \overline{w_0}$ on $\mathbb{C}^3$,
factored through `ComplexHyperbolic.siegelForm` via `toSiegelVec`. -/
@[expose] noncomputable def hermForm (z w : Fin 3 → ℂ) : ℂ :=
  siegelForm (toSiegelVec w) (toSiegelVec z)

/-- Explicit coordinate expansion of `hermForm`. -/
@[grind =] theorem hermForm_apply (z w : Fin 3 → ℂ) :
    hermForm z w = z 0 * star (w 2) + z 1 * star (w 1) + z 2 * star (w 0) := by
  simp only [hermForm, toSiegelVec_apply, siegelForm_mk, RCLike.inner_apply, Complex.star_def,
    map_neg]
  ring

theorem hermForm_def (z w : Fin 3 → ℂ) :
    hermForm z w = z ⬝ᵥ (J21 *ᵥ star w) := by
  rw [hermForm_apply]
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three, J21_apply, Pi.star_apply]
  norm_num

/-- Conjugate symmetry of `hermForm`: $\langle w, z \rangle = \overline{\langle z, w \rangle}$. -/
theorem hermForm_conj_symm (z w : Fin 3 → ℂ) : hermForm w z = star (hermForm z w) :=
  ComplexHyperbolic.siegelForm_conj_symm (toSiegelVec w) (toSiegelVec z)

/-- $\mathbb{C}$-linearity of `hermForm` in its first argument. -/
@[simp] theorem hermForm_smul_left (c : ℂ) (z w : Fin 3 → ℂ) :
    hermForm (c • z) w = c * hermForm z w := by
  rw [hermForm, map_smul, ComplexHyperbolic.siegelForm_smul_right]
  rfl

/-- Conjugate-linearity of `hermForm` in its second argument. -/
@[simp] theorem hermForm_smul_right (c : ℂ) (z w : Fin 3 → ℂ) :
    hermForm z (c • w) = star c * hermForm z w := by
  rw [hermForm, map_smul, ComplexHyperbolic.siegelForm_smul_left]
  rfl

/-- Additivity of `hermForm` in its first argument. -/
@[simp] theorem hermForm_add_left (z₁ z₂ w : Fin 3 → ℂ) :
    hermForm (z₁ + z₂) w = hermForm z₁ w + hermForm z₂ w := by
  rw [hermForm, map_add, ComplexHyperbolic.siegelForm_add_right]
  rfl

/-- Additivity of `hermForm` in its second argument. -/
@[simp] theorem hermForm_add_right (z w₁ w₂ : Fin 3 → ℂ) :
    hermForm z (w₁ + w₂) = hermForm z w₁ + hermForm z w₂ := by
  rw [hermForm, map_add, ComplexHyperbolic.siegelForm_add_left]
  rfl

/-- The real Hermitian quadratic form $Q(z) = \mathrm{Re}\,\langle z, z \rangle$ on
$\mathbb{C}^{2,1}$, factored through `ComplexHyperbolic.siegelQuad` via `toSiegelVec`. -/
@[expose] noncomputable def hermQuad (z : Fin 3 → ℂ) : ℝ :=
  siegelQuad (toSiegelVec z)

theorem hermQuad_def (z : Fin 3 → ℂ) : hermQuad z = (hermForm z z).re :=
  siegelQuad_def (toSiegelVec z)

/-- The diagonal value $\langle z, z \rangle$ equals the real cast of `hermQuad z`. -/
theorem hermForm_self_eq_ofReal (z : Fin 3 → ℂ) : hermForm z z = (hermQuad z : ℂ) :=
  ComplexHyperbolic.siegelForm_self_eq_ofReal_siegelQuad (toSiegelVec z)

/-- The diagonal value $\langle z, z \rangle$ has zero imaginary part. -/
@[simp] theorem hermForm_self_im (z : Fin 3 → ℂ) : (hermForm z z).im = 0 := by
  rw [hermForm_self_eq_ofReal, Complex.ofReal_im]

/-- Explicit formula $Q(z) = 2\,\mathrm{Re}(z_0 \overline{z_2}) + \|z_1\|^2$. -/
theorem hermQuad_eq (z : Fin 3 → ℂ) :
    hermQuad z = 2 * (z 0 * star (z 2)).re + ‖z 1‖ ^ 2 := by
  rw [hermQuad, ComplexHyperbolic.siegelQuad_eq, toSiegelVec_apply]
  have hre : (star (-z 0) * z 2).re = -(z 0 * star (z 2)).re := by
    simp only [Complex.star_def, map_neg, neg_mul, Complex.neg_re, Complex.mul_re,
      Complex.conj_re, Complex.conj_im]
    ring
  rw [hre]
  ring

/-- Quadratic scaling $Q(c z) = \|c\|^2 Q(z)$ under scalar multiplication. -/
@[simp] theorem hermQuad_smul (c : ℂ) (z : Fin 3 → ℂ) :
    hermQuad (c • z) = ‖c‖ ^ 2 * hermQuad z := by
  have h : hermForm (c • z) (c • z) = ((‖c‖ ^ 2 : ℝ) : ℂ) * hermForm z z := by
    rw [hermForm_smul_left, hermForm_smul_right, ← mul_assoc, Complex.star_def,
      Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [hermQuad_def, hermQuad_def, h, Complex.re_ofReal_mul]

/-- `toSiegelVec` intertwines `siegelForm` and `hermForm` (with arguments swapped to match
linearity-in-the-first vs linearity-in-the-second conventions). -/
theorem siegelForm_toSiegelVec (z w : Fin 3 → ℂ) :
    siegelForm (toSiegelVec z) (toSiegelVec w) = hermForm w z := rfl

/-- `toSiegelVec` preserves the Hermitian quadratic form: `siegelQuad (toSiegelVec z) = hermQuad z`.
-/
theorem siegelQuad_toSiegelVec (z : Fin 3 → ℂ) :
    siegelQuad (toSiegelVec z) = hermQuad z := rfl

end HermitianForm

/-! ### Projective Complex Hyperbolic Plane, Ideal Boundary, and Siegel Domain -/

section ProjectiveModel

/-- A projective line $[z] \in \mathbb{P}(\mathbb{C}^3)$ is negative if $Q(z) < 0$. -/
@[expose] def IsNegativeLine (p : ℙ ℂ (Fin 3 → ℂ)) : Prop :=
  hermQuad p.rep < 0

theorem isNegativeLine_def (p : ℙ ℂ (Fin 3 → ℂ)) :
    IsNegativeLine p ↔ hermQuad p.rep < 0 := Iff.rfl

/-- Characterization of `IsNegativeLine` on a projective class `Projectivization.mk ℂ z hz`. -/
@[simp, grind =] theorem isNegativeLine_mk_iff (z : Fin 3 → ℂ) (hz : z ≠ 0) :
    IsNegativeLine (Projectivization.mk ℂ z hz) ↔ hermQuad z < 0 := by
  obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep ℂ z hz
  have hnorm : 0 < ‖(a : ℂ)‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr a.ne_zero)
  rw [isNegativeLine_def, ← ha, Units.smul_def, hermQuad_smul]
  exact mul_neg_iff.trans <| by
    constructor
    · rintro (⟨_, h⟩ | ⟨h, _⟩)
      · exact h
      · linarith
    · intro h; exact Or.inl ⟨hnorm, h⟩

/-- A line $p \in \mathbb{P}(\mathbb{C}^3)$ is negative iff every nonzero representative $z$ with
$[z] = p$ satisfies $Q(z) < 0$. -/
theorem isNegativeLine_iff_forall (p : ℙ ℂ (Fin 3 → ℂ)) :
    IsNegativeLine p ↔ ∀ (z : Fin 3 → ℂ) (hz : z ≠ 0),
      Projectivization.mk ℂ z hz = p → hermQuad z < 0 := by
  constructor
  · intro hp z hz hmk
    rw [← hmk] at hp
    exact (isNegativeLine_mk_iff z hz).mp hp
  · intro h
    exact h p.rep p.rep_ne_zero (Projectivization.mk_rep p)

/-- A projective line $[z] \in \mathbb{P}(\mathbb{C}^3)$ is null (isotropic) if $Q(z) = 0$. -/
@[expose] def IsNullLine (p : ℙ ℂ (Fin 3 → ℂ)) : Prop :=
  hermQuad p.rep = 0

theorem isNullLine_def (p : ℙ ℂ (Fin 3 → ℂ)) :
    IsNullLine p ↔ hermQuad p.rep = 0 := Iff.rfl

/-- Characterization of `IsNullLine` on a projective class `Projectivization.mk ℂ z hz`. -/
@[simp, grind =] theorem isNullLine_mk_iff (z : Fin 3 → ℂ) (hz : z ≠ 0) :
    IsNullLine (Projectivization.mk ℂ z hz) ↔ hermQuad z = 0 := by
  obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep ℂ z hz
  have hnorm : ‖(a : ℂ)‖ ^ 2 ≠ 0 := (sq_pos_of_pos (norm_pos_iff.mpr a.ne_zero)).ne'
  rw [isNullLine_def, ← ha, Units.smul_def, hermQuad_smul, mul_eq_zero]
  exact or_iff_right hnorm

/-- A line $p \in \mathbb{P}(\mathbb{C}^3)$ is null iff every nonzero representative $z$ with
$[z] = p$ satisfies $Q(z) = 0$. -/
theorem isNullLine_iff_forall (p : ℙ ℂ (Fin 3 → ℂ)) :
    IsNullLine p ↔ ∀ (z : Fin 3 → ℂ) (hz : z ≠ 0),
      Projectivization.mk ℂ z hz = p → hermQuad z = 0 := by
  constructor
  · intro hp z hz hmk
    rw [← hmk] at hp
    exact (isNullLine_mk_iff z hz).mp hp
  · intro h
    exact h p.rep p.rep_ne_zero (Projectivization.mk_rep p)

/-- The projective model of the complex hyperbolic plane $\mathbf{H}^2_{\mathbb{C}}$, consisting
of negative lines in $\mathbb{P}(\mathbb{C}^3)$. -/
abbrev Plane : Type := { p : ℙ ℂ (Fin 3 → ℂ) // IsNegativeLine p }

/-- The ideal boundary $\partial \mathbf{H}^2_{\mathbb{C}}$, consisting of null lines in
$\mathbb{P}(\mathbb{C}^3)$. -/
abbrev Boundary : Type := { p : ℙ ℂ (Fin 3 → ℂ) // IsNullLine p }

/-- Homogeneous lift $(1, 0, 0)^{\mathsf{T}}$ of the distinguished ideal boundary point
$q_\infty$. -/
@[expose] def qInfVec : Fin 3 → ℂ := ![1, 0, 0]

theorem qInfVec_def : qInfVec = ![1, 0, 0] := rfl

theorem qInfVec_ne_zero : qInfVec ≠ 0 := by
  intro h
  have h0 := congrFun h 0
  simp [qInfVec] at h0

@[simp] theorem hermQuad_qInfVec : hermQuad qInfVec = 0 := by
  simp [hermQuad_eq, qInfVec]

/-- Homogeneous lift $(0, 0, 1)^{\mathsf{T}}$ of the ideal boundary origin $q_0$. -/
@[expose] def qZeroVec : Fin 3 → ℂ := ![0, 0, 1]

theorem qZeroVec_def : qZeroVec = ![0, 0, 1] := rfl

theorem qZeroVec_ne_zero : qZeroVec ≠ 0 := by
  intro h
  have h2 := congrFun h 2
  simp [qZeroVec] at h2

@[simp] theorem hermQuad_qZeroVec : hermQuad qZeroVec = 0 := by
  simp [hermQuad_eq, qZeroVec]

/-- The distinguished ideal boundary point $q_\infty = [1 : 0 : 0] \in
\partial \mathbf{H}^2_{\mathbb{C}}$. -/
@[expose] noncomputable def qInf : Boundary :=
  ⟨Projectivization.mk ℂ qInfVec qInfVec_ne_zero,
    (isNullLine_mk_iff qInfVec qInfVec_ne_zero).mpr hermQuad_qInfVec⟩

theorem qInf_def :
    qInf = ⟨Projectivization.mk ℂ qInfVec qInfVec_ne_zero,
      (isNullLine_mk_iff qInfVec qInfVec_ne_zero).mpr hermQuad_qInfVec⟩ := rfl

/-- The ideal boundary origin $q_0 = [0 : 0 : 1] \in \partial \mathbf{H}^2_{\mathbb{C}}$. -/
@[expose] noncomputable def qZero : Boundary :=
  ⟨Projectivization.mk ℂ qZeroVec qZeroVec_ne_zero,
    (isNullLine_mk_iff qZeroVec qZeroVec_ne_zero).mpr hermQuad_qZeroVec⟩

theorem qZero_def :
    qZero = ⟨Projectivization.mk ℂ qZeroVec qZeroVec_ne_zero,
      (isNullLine_mk_iff qZeroVec qZeroVec_ne_zero).mpr hermQuad_qZeroVec⟩ := rfl

/-- The two distinguished ideal boundary points $q_\infty$ and $q_0$ are distinct. -/
theorem qInf_ne_qZero : qInf ≠ qZero := by
  intro h
  have hmk : Projectivization.mk ℂ qInfVec qInfVec_ne_zero =
      Projectivization.mk ℂ qZeroVec qZeroVec_ne_zero := congrArg Subtype.val h
  obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mp hmk
  have h0 := congrFun hc 0
  simp [qInfVec, qZeroVec] at h0

/-- The open two-dimensional Siegel domain $\{ (z_1, z_2) \in \mathbb{C}^2 \mid
2\,\mathrm{Re}(z_1) + \|z_2\|^2 < 0 \}$ in left-half-space convention, realized as the pullback
of `ComplexHyperbolic.siegelDomain ℂ` under $(z_1, z_2) \mapsto (-z_1, z_2)$. -/
@[expose] def siegelDomainTwo : Set (ℂ × ℂ) :=
  { z | (-z.1, z.2) ∈ siegelDomain (ℂ : Type) }

@[simp, grind =] theorem mem_siegelDomainTwo_iff {z : ℂ × ℂ} :
    z ∈ siegelDomainTwo ↔ 2 * z.1.re + ‖z.2‖ ^ 2 < 0 := by
  rw [siegelDomainTwo, Set.mem_ofPred_eq, mem_siegelDomain_iff, Complex.neg_re]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

theorem siegelDomainTwo_def : siegelDomainTwo = { z : ℂ × ℂ | 2 * z.1.re + ‖z.2‖ ^ 2 < 0 } := by
  ext z
  exact mem_siegelDomainTwo_iff

/-- Canonical bijection between `siegelDomainTwo` and `siegelDomain ℂ` sending
$(z_1, z_2) \mapsto (-z_1, z_2)$. -/
def siegelDomainTwoEquivSiegelDomain : ↥siegelDomainTwo ≃ ↥(siegelDomain (ℂ : Type)) where
  toFun z := ⟨(-z.val.1, z.val.2), z.property⟩
  invFun w := ⟨(-w.val.1, w.val.2), by
    simpa only [siegelDomainTwo, Set.mem_ofPred_eq, neg_neg] using w.property⟩
  left_inv z := Subtype.ext (Prod.ext (neg_neg z.val.1) rfl)
  right_inv w := Subtype.ext (Prod.ext (neg_neg w.val.1) rfl)

@[simp, grind =] theorem siegelDomainTwoEquivSiegelDomain_apply (z : ↥siegelDomainTwo) :
    (siegelDomainTwoEquivSiegelDomain z : ℂ × ℂ) = (-z.val.1, z.val.2) := (rfl)

@[simp, grind =] theorem siegelDomainTwoEquivSiegelDomain_symm_apply
    (w : ↥(siegelDomain (ℂ : Type))) :
    (siegelDomainTwoEquivSiegelDomain.symm w : ℂ × ℂ) = (-w.val.1, w.val.2) := (rfl)

/-- Canonical bijection between `siegelDomainTwo` and `SiegelSpace ℂ`. -/
def siegelDomainTwoEquivSiegelSpace : ↥siegelDomainTwo ≃ SiegelSpace ℂ where
  toFun z := SiegelSpace.ofDomain (siegelDomainTwoEquivSiegelDomain z)
  invFun p := siegelDomainTwoEquivSiegelDomain.symm p.toDomain
  left_inv z := by simp
  right_inv p := by cases p; simp

@[simp, grind =] theorem siegelDomainTwoEquivSiegelSpace_apply (z : ↥siegelDomainTwo) :
    (siegelDomainTwoEquivSiegelSpace z).toDomain.val = (-z.val.1, z.val.2) := (rfl)

@[simp, grind =] theorem siegelDomainTwoEquivSiegelSpace_symm_apply (p : SiegelSpace ℂ) :
    (siegelDomainTwoEquivSiegelSpace.symm p : ℂ × ℂ) = (-p.toDomain.val.1, p.toDomain.val.2) :=
        (rfl)

/-- Standard affine lift $\iota(z_1, z_2) = (z_1, z_2, 1)^{\mathsf{T}}$ into $\mathbb{C}^{2,1}$. -/
@[expose] def affineLift (z : ℂ × ℂ) : Fin 3 → ℂ := ![z.1, z.2, 1]

theorem affineLift_def (z : ℂ × ℂ) : affineLift z = ![z.1, z.2, 1] := rfl

@[simp, grind =] theorem affineLift_zero (z : ℂ × ℂ) : affineLift z 0 = z.1 := rfl

@[simp, grind =] theorem affineLift_one (z : ℂ × ℂ) : affineLift z 1 = z.2 := rfl

@[simp, grind =] theorem affineLift_two (z : ℂ × ℂ) : affineLift z 2 = 1 := rfl

theorem affineLift_ne_zero (z : ℂ × ℂ) : affineLift z ≠ 0 := by
  intro h
  have h2 := congrFun h 2
  simp [affineLift] at h2

/-- Evaluation of `hermQuad` on `affineLift z`: $Q(z_1, z_2, 1) = 2\,\mathrm{Re}(z_1) + \|z_2\|^2$.
-/
@[simp, grind =] theorem hermQuad_affineLift (z : ℂ × ℂ) :
    hermQuad (affineLift z) = 2 * z.1.re + ‖z.2‖ ^ 2 := by
  have hvec : toSiegelVec (affineLift z) = ComplexHyperbolic.siegelLift (-z.1, z.2) := by
    rw [ComplexHyperbolic.siegelLift_def]
    rfl
  rw [← siegelQuad_toSiegelVec, hvec, ComplexHyperbolic.siegelQuad_siegelLift,
    ComplexHyperbolic.horosphereHeight_mk, Complex.neg_re]
  ring

private lemma rep_two_ne_zero_of_isNegativeLine (p : Plane) : p.val.rep 2 ≠ 0 := by
  intro h2
  have hneg : hermQuad p.val.rep < 0 := p.property
  rw [hermQuad_eq, h2, star_zero, mul_zero, Complex.zero_re, mul_zero, zero_add] at hneg
  linarith [sq_nonneg ‖p.val.rep 1‖]

/-- Canonical bijection between the open Siegel domain `siegelDomainTwo` and the projective
complex hyperbolic plane `Plane`. -/
@[expose] noncomputable def siegelEquivPlane : ↥siegelDomainTwo ≃ Plane where
  toFun z := ⟨Projectivization.mk ℂ (affineLift z.val) (affineLift_ne_zero z.val), by
    rw [isNegativeLine_mk_iff, hermQuad_affineLift]
    exact mem_siegelDomainTwo_iff.mp z.property⟩
  invFun p := ⟨((p.val.rep 2)⁻¹ * p.val.rep 0, (p.val.rep 2)⁻¹ * p.val.rep 1), by
    have h2 : p.val.rep 2 ≠ 0 := rep_two_ne_zero_of_isNegativeLine p
    have hsmul : (p.val.rep 2)⁻¹ • p.val.rep =
        affineLift ((p.val.rep 2)⁻¹ * p.val.rep 0, (p.val.rep 2)⁻¹ * p.val.rep 1) := by
      ext i
      fin_cases i <;> simp [affineLift, inv_mul_cancel₀ h2]
    have hq : hermQuad (affineLift ((p.val.rep 2)⁻¹ * p.val.rep 0,
        (p.val.rep 2)⁻¹ * p.val.rep 1)) < 0 := by
      rw [← hsmul, hermQuad_smul]
      exact mul_neg_of_pos_of_neg (sq_pos_of_pos (norm_pos_iff.mpr (inv_ne_zero h2))) p.property
    simpa [mem_siegelDomainTwo_iff, hermQuad_affineLift] using hq⟩
  left_inv z := by
    obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep ℂ (affineLift z.val)
      (affineLift_ne_zero z.val)
    have h0 : (a : ℂ) * z.val.1 = (Projectivization.mk ℂ (affineLift z.val)
        (affineLift_ne_zero z.val)).rep 0 := by
      simpa [affineLift, Units.smul_def] using congrFun ha 0
    have h1 : (a : ℂ) * z.val.2 = (Projectivization.mk ℂ (affineLift z.val)
        (affineLift_ne_zero z.val)).rep 1 := by
      simpa [affineLift, Units.smul_def] using congrFun ha 1
    have h2 : (a : ℂ) = (Projectivization.mk ℂ (affineLift z.val)
        (affineLift_ne_zero z.val)).rep 2 := by
      simpa [affineLift, Units.smul_def] using congrFun ha 2
    apply Subtype.ext
    apply Prod.ext <;> dsimp only <;> rw [← h2]
    · rw [← h0, inv_mul_cancel_left₀ a.ne_zero]
    · rw [← h1, inv_mul_cancel_left₀ a.ne_zero]
  right_inv p := by
    have h2 : p.val.rep 2 ≠ 0 := rep_two_ne_zero_of_isNegativeLine p
    have hsmul : (p.val.rep 2)⁻¹ • p.val.rep =
        affineLift ((p.val.rep 2)⁻¹ * p.val.rep 0, (p.val.rep 2)⁻¹ * p.val.rep 1) := by
      ext i; fin_cases i <;> simp [affineLift, inv_mul_cancel₀ h2]
    apply Subtype.ext
    change Projectivization.mk ℂ
      (affineLift ((p.val.rep 2)⁻¹ * p.val.rep 0, (p.val.rep 2)⁻¹ * p.val.rep 1)) _ = p.val
    refine Eq.trans ?_ (Projectivization.mk_rep p.val)
    rw [Projectivization.mk_eq_mk_iff']
    exact ⟨(p.val.rep 2)⁻¹, hsmul⟩

@[simp, grind =] theorem siegelEquivPlane_apply_val (z : ↥siegelDomainTwo) :
    (siegelEquivPlane z).val =
        Projectivization.mk ℂ (affineLift z.val) (affineLift_ne_zero z.val) := rfl

@[simp, grind =] theorem siegelEquivPlane_symm_apply_val (p : Plane) :
    (siegelEquivPlane.symm p : ℂ × ℂ) =
      ((p.val.rep 2)⁻¹ * p.val.rep 0, (p.val.rep 2)⁻¹ * p.val.rep 1) := rfl

end ProjectiveModel

/-! ### Three-Dimensional Heisenberg Group -/

/-- The three-dimensional Heisenberg group $\mathcal{N} = \mathbb{C} \times \mathbb{R}$ with
multiplication $(\zeta_1, t_1) \cdot (\zeta_2, t_2) = (\zeta_1 + \zeta_2, t_1 + t_2 +
2\,\mathrm{Im}(\zeta_1 \overline{\zeta_2}))$. -/
@[ext] structure Heisenberg : Type where
  /-- Horizontal complex coordinate $\zeta \in \mathbb{C}$. -/
  zeta : ℂ
  /-- Vertical real central coordinate $t \in \mathbb{R}$. -/
  t : ℝ

namespace Heisenberg

/-- Identity element $(0, 0)$ of `Heisenberg`. -/
instance instOne : One Heisenberg := ⟨⟨0, 0⟩⟩

theorem one_def : (1 : Heisenberg) = ⟨0, 0⟩ := rfl

@[simp, grind =] theorem zeta_one : (1 : Heisenberg).zeta = 0 := rfl

@[simp, grind =] theorem t_one : (1 : Heisenberg).t = 0 := rfl

/-- Inversion $(\zeta, t)^{-1} = (-\zeta, -t)$ on `Heisenberg`. -/
instance instInv : Inv Heisenberg := ⟨fun h ↦ ⟨-h.zeta, -h.t⟩⟩

theorem inv_def (h : Heisenberg) : h⁻¹ = ⟨-h.zeta, -h.t⟩ := rfl

@[simp, grind =] theorem zeta_inv (h : Heisenberg) : h⁻¹.zeta = -h.zeta := rfl

@[simp, grind =] theorem t_inv (h : Heisenberg) : h⁻¹.t = -h.t := rfl

/-- Heisenberg group multiplication $(\zeta_1, t_1) \cdot (\zeta_2, t_2) = (\zeta_1 + \zeta_2,
t_1 + t_2 + 2\,\mathrm{Im}(\zeta_1 \overline{\zeta_2}))$. -/
instance instMul : Mul Heisenberg :=
  ⟨fun h₁ h₂ ↦ ⟨h₁.zeta + h₂.zeta, h₁.t + h₂.t + 2 * (h₁.zeta * star h₂.zeta).im⟩⟩

theorem mul_def (h₁ h₂ : Heisenberg) :
    h₁ * h₂ = ⟨h₁.zeta + h₂.zeta, h₁.t + h₂.t + 2 * (h₁.zeta * star h₂.zeta).im⟩ := rfl

@[simp, grind =] theorem zeta_mul (h₁ h₂ : Heisenberg) :
    (h₁ * h₂).zeta = h₁.zeta + h₂.zeta := rfl

@[simp, grind =] theorem t_mul (h₁ h₂ : Heisenberg) :
    (h₁ * h₂).t = h₁.t + h₂.t + 2 * (h₁.zeta * star h₂.zeta).im := rfl

/-- Canonical group isomorphism `Heisenberg ≃* SiegelHeisenberg ℂ` sending
$(\zeta, t) \mapsto (\zeta, -t / 2)$. -/
noncomputable def equivSiegelHeisenberg : Heisenberg ≃* SiegelHeisenberg ℂ where
  toFun h := ⟨h.zeta, -(h.t / 2)⟩
  invFun s := ⟨s.horiz, -(2 * s.vert)⟩
  left_inv h := Heisenberg.ext rfl (by ring)
  right_inv s := SiegelHeisenberg.ext rfl (by ring)
  map_mul' h₁ h₂ := SiegelHeisenberg.ext rfl (by
    simp only [t_mul, SiegelHeisenberg.vert_mul, RCLike.inner_apply, Complex.star_def,
      Complex.mul_im, Complex.conj_re, Complex.conj_im]
    ring)

@[simp, grind =] theorem equivSiegelHeisenberg_apply (h : Heisenberg) :
    equivSiegelHeisenberg h = ⟨h.zeta, -(h.t / 2)⟩ := (rfl)

@[simp, grind =] theorem equivSiegelHeisenberg_symm_apply (s : SiegelHeisenberg ℂ) :
    equivSiegelHeisenberg.symm s = ⟨s.horiz, -(2 * s.vert)⟩ := (rfl)

private lemma equivSiegelHeisenberg_one : equivSiegelHeisenberg 1 = 1 :=
  SiegelHeisenberg.ext rfl (by simp [equivSiegelHeisenberg_apply])

private lemma equivSiegelHeisenberg_inv (h : Heisenberg) :
    equivSiegelHeisenberg h⁻¹ = (equivSiegelHeisenberg h)⁻¹ :=
  SiegelHeisenberg.ext rfl (by simp [equivSiegelHeisenberg_apply]; ring)

end Heisenberg

/-- Group structure on `Heisenberg`, transferred from `SiegelHeisenberg ℂ`. -/
instance instGroupHeisenberg : Group Heisenberg where
  mul_assoc a b c := Heisenberg.equivSiegelHeisenberg.injective (by
    simp only [map_mul, mul_assoc])
  one_mul a := Heisenberg.equivSiegelHeisenberg.injective (by
    simp only [map_mul, Heisenberg.equivSiegelHeisenberg_one, one_mul])
  mul_one a := Heisenberg.equivSiegelHeisenberg.injective (by
    simp only [map_mul, Heisenberg.equivSiegelHeisenberg_one, mul_one])
  inv_mul_cancel a := Heisenberg.equivSiegelHeisenberg.injective (by
    simp only [map_mul, Heisenberg.equivSiegelHeisenberg_inv, Heisenberg.equivSiegelHeisenberg_one,
      inv_mul_cancel])

namespace Heisenberg

/-- Vertical subgroup $\{ (0, t) \mid t \in \mathbb{R} \}$ of `Heisenberg`. -/
@[expose] def verticalSubgroup : Subgroup Heisenberg where
  carrier := { h | h.zeta = 0 }
  one_mem' := rfl
  mul_mem' {a b} ha hb := by
    change (a * b).zeta = 0
    rw [zeta_mul, ha, hb, add_zero]
  inv_mem' {a} ha := by
    change a⁻¹.zeta = 0
    rw [zeta_inv, ha, neg_zero]

theorem verticalSubgroup_def :
    (verticalSubgroup : Set Heisenberg) = { h | h.zeta = 0 } := rfl

@[simp, grind =] theorem mem_verticalSubgroup_iff {h : Heisenberg} :
    h ∈ verticalSubgroup ↔ h.zeta = 0 := Iff.rfl

/-- Every element of `verticalSubgroup` is central in `Heisenberg`. -/
theorem verticalSubgroup_le_center : verticalSubgroup ≤ Subgroup.center Heisenberg := by
  intro h hh
  refine Subgroup.mem_center_iff.mpr fun g ↦ equivSiegelHeisenberg.injective ?_
  have hmem : equivSiegelHeisenberg h ∈ SiegelHeisenberg.verticalSubgroup ℂ :=
    SiegelHeisenberg.mem_verticalSubgroup_iff.mpr hh
  have hcenter := ComplexHyperbolic.SiegelHeisenberg.verticalSubgroup_le_center hmem
  simpa only [map_mul] using Subgroup.mem_center_iff.mp hcenter (equivSiegelHeisenberg g)

/-- The center of `Heisenberg` equals its vertical subgroup `{ h | h.zeta = 0 }`. -/
@[simp, grind =] theorem mem_center_iff {h : Heisenberg} :
    h ∈ Subgroup.center Heisenberg ↔ h.zeta = 0 := by
  refine ⟨fun hh ↦ ?_, fun h0 ↦ verticalSubgroup_le_center h0⟩
  have hc : equivSiegelHeisenberg h ∈ Subgroup.center (SiegelHeisenberg ℂ) :=
    Subgroup.mem_center_iff.mpr fun s ↦ by
      have hcomm := congrArg equivSiegelHeisenberg
        (Subgroup.mem_center_iff.mp hh (equivSiegelHeisenberg.symm s))
      simpa only [map_mul, MulEquiv.apply_symm_apply] using hcomm
  exact ComplexHyperbolic.SiegelHeisenberg.mem_center_iff.mp hc

/-- Horizontal projection $\pi : \mathcal{N} \to \mathbb{C}$ sending $(\zeta, t) \mapsto \zeta$
(as a group homomorphism into `Multiplicative ℂ`, matching `Heisenberg` as a multiplicative
group). -/
@[expose] def proj : Heisenberg →* Multiplicative ℂ where
  toFun h := Multiplicative.ofAdd h.zeta
  map_one' := rfl
  map_mul' _ _ := rfl

theorem proj_def (h : Heisenberg) : proj h = Multiplicative.ofAdd h.zeta := rfl

@[simp, grind =] theorem proj_apply (h : Heisenberg) :
    proj h = Multiplicative.ofAdd h.zeta := rfl

/-- The horizontal projection `Heisenberg.proj` is surjective. -/
theorem proj_surjective : Function.Surjective proj := fun w ↦
  ⟨⟨Multiplicative.toAdd w, 0⟩, rfl⟩

/-- The kernel of `Heisenberg.proj` is `Heisenberg.verticalSubgroup`. -/
theorem ker_proj : proj.ker = verticalSubgroup := by
  ext h
  simp [MonoidHom.mem_ker, proj_apply, mem_verticalSubgroup_iff]

/-- Canonical group isomorphism `Heisenberg ≃* TauCeti.HeisenbergGroup ℝ` sending
$(\zeta, t) \mapsto (\mathrm{Re}\,\zeta, \mathrm{Im}\,\zeta, \tfrac{1}{2}\mathrm{Re}\,\zeta
\cdot \mathrm{Im}\,\zeta - \tfrac{1}{4} t)$. -/
noncomputable def equivTauCetiHeisenberg : Heisenberg ≃* TauCeti.HeisenbergGroup ℝ where
  toFun h := ⟨h.zeta.re, h.zeta.im, h.zeta.re * h.zeta.im / 2 - h.t / 4⟩
  invFun g := ⟨⟨g.x, g.y⟩, 2 * g.x * g.y - 4 * g.z⟩
  left_inv h := Heisenberg.ext (Complex.eta h.zeta) (by ring)
  right_inv g := by
    ext
    · rfl
    · rfl
    · dsimp only; ring
  map_mul' h₁ h₂ := by
    ext
    · simp
    · simp
    · simp only [TauCeti.HeisenbergGroup.mul_z, zeta_mul, t_mul, Complex.add_re, Complex.add_im,
        Complex.star_def, Complex.mul_im, Complex.conj_re, Complex.conj_im]; ring

@[simp, grind =] theorem equivTauCetiHeisenberg_apply (h : Heisenberg) :
    equivTauCetiHeisenberg h =
      ⟨h.zeta.re, h.zeta.im, h.zeta.re * h.zeta.im / 2 - h.t / 4⟩ := (rfl)

@[simp, grind =] theorem equivTauCetiHeisenberg_symm_apply (g : TauCeti.HeisenbergGroup ℝ) :
    equivTauCetiHeisenberg.symm g = ⟨⟨g.x, g.y⟩, 2 * g.x * g.y - 4 * g.z⟩ := (rfl)

end Heisenberg

/-! ### Horospherical Coordinates -/

section HorosphericalCoordinates

/-- Horospherical lift into $\mathbb{C}^{2,1}$:
$\psi(\zeta, t, u) = \bigl(\tfrac{-(\|\zeta\|^2 + u) + i t}{2}, \zeta, 1\bigr)^{\mathsf{T}}$. -/
@[expose] noncomputable def horoLift (ζ : ℂ) (t u : ℝ) : Fin 3 → ℂ :=
  ![(-((‖ζ‖ ^ 2 + u : ℝ) : ℂ) + Complex.I * (t : ℂ)) / 2, ζ, 1]

theorem horoLift_def (ζ : ℂ) (t u : ℝ) :
    horoLift ζ t u = ![(-((‖ζ‖ ^ 2 + u : ℝ) : ℂ) + Complex.I * (t : ℂ)) / 2, ζ, 1] := rfl

@[simp, grind =] theorem horoLift_zero (ζ : ℂ) (t u : ℝ) :
    horoLift ζ t u 0 = (-((‖ζ‖ ^ 2 + u : ℝ) : ℂ) + Complex.I * (t : ℂ)) / 2 := rfl

@[simp, grind =] theorem horoLift_one (ζ : ℂ) (t u : ℝ) : horoLift ζ t u 1 = ζ := rfl

@[simp, grind =] theorem horoLift_two (ζ : ℂ) (t u : ℝ) : horoLift ζ t u 2 = 1 := rfl

theorem horoLift_ne_zero (ζ : ℂ) (t u : ℝ) : horoLift ζ t u ≠ 0 := by
  intro h
  have h2 := congrFun h 2
  simp [horoLift] at h2

/-- The Hermitian quadratic form evaluates to $-u$ on `horoLift ζ t u`. -/
@[simp, grind =] theorem hermQuad_horoLift (ζ : ℂ) (t u : ℝ) :
    hermQuad (horoLift ζ t u) = -u := by
  have hvec : toSiegelVec (horoLift ζ t u) =
      ComplexHyperbolic.siegelLift (-horoLift ζ t u 0, ζ) := by
    rw [ComplexHyperbolic.siegelLift_def]
    rfl
  rw [← siegelQuad_toSiegelVec, hvec, ComplexHyperbolic.siegelQuad_siegelLift,
    ComplexHyperbolic.horosphereHeight_mk, horoLift_zero]
  have hre : ((-((‖ζ‖ ^ 2 + u : ℝ) : ℂ) + Complex.I * (t : ℂ)) / 2).re =
      -(‖ζ‖ ^ 2 + u) / 2 := by
    rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.div_ofReal_re]
    simp only [Complex.add_re, Complex.neg_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      Complex.I_im, Complex.ofReal_im]
    ring
  rw [Complex.neg_re, hre]
  ring

/-- For height $u > 0$, the affine horospherical point lies in `siegelDomainTwo`. -/
theorem horoLift_mem_siegelDomainTwo {ζ : ℂ} {t u : ℝ} (hu : 0 < u) :
    (horoLift ζ t u 0, horoLift ζ t u 1) ∈ siegelDomainTwo := by
  have hq := hermQuad_horoLift ζ t u
  have haff : affineLift (horoLift ζ t u 0, horoLift ζ t u 1) = horoLift ζ t u := by
    ext i
    fin_cases i <;> rfl
  rw [mem_siegelDomainTwo_iff, ← hermQuad_affineLift, haff, hq]
  linarith

/-- Point of `Plane` with horospherical coordinates $(\zeta, t, u)$ for $u > 0$. -/
@[expose] noncomputable def horoPlane (ζ : ℂ) (t : ℝ) {u : ℝ} (hu : 0 < u) : Plane :=
  ⟨Projectivization.mk ℂ (horoLift ζ t u) (horoLift_ne_zero ζ t u), by
    rw [isNegativeLine_mk_iff, hermQuad_horoLift]
    linarith⟩

theorem horoPlane_def (ζ : ℂ) (t : ℝ) {u : ℝ} (hu : 0 < u) :
    (horoPlane ζ t hu).val = Projectivization.mk ℂ (horoLift ζ t u) (horoLift_ne_zero ζ t u) := rfl

/-- Boundary point in `Boundary` parametrized by `h : Heisenberg` at height $u = 0$. -/
@[expose] noncomputable def horoBoundary (h : Heisenberg) : Boundary :=
  ⟨Projectivization.mk ℂ (horoLift h.zeta h.t 0) (horoLift_ne_zero h.zeta h.t 0), by
    rw [isNullLine_mk_iff, hermQuad_horoLift, neg_zero]⟩

theorem horoBoundary_def (h : Heisenberg) :
    (horoBoundary h).val =
      Projectivization.mk ℂ (horoLift h.zeta h.t 0) (horoLift_ne_zero h.zeta h.t 0) := rfl

/-- Every point in the image of `horoBoundary` is distinct from `qInf`. -/
theorem horoBoundary_ne_qInf (h : Heisenberg) : horoBoundary h ≠ qInf := by
  intro heq
  have hmk : Projectivization.mk ℂ (horoLift h.zeta h.t 0) (horoLift_ne_zero h.zeta h.t 0) =
      Projectivization.mk ℂ qInfVec qInfVec_ne_zero := congrArg Subtype.val heq
  obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mp hmk
  have h2 := congrFun hc 2
  simp [horoLift, qInfVec] at h2

private lemma rep_two_ne_zero_of_ne_qInf {p : Boundary} (hp : p ≠ qInf) : p.val.rep 2 ≠ 0 := by
  intro h2
  have hnull : hermQuad p.val.rep = 0 := p.property
  rw [hermQuad_eq, h2, star_zero, mul_zero, Complex.zero_re, mul_zero, zero_add] at hnull
  have h1 : p.val.rep 1 = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hnull)
  apply hp; apply Subtype.ext
  rw [qInf_def, ← Projectivization.mk_rep p.val, Projectivization.mk_eq_mk_iff']
  refine ⟨p.val.rep 0, ?_⟩
  ext i; fin_cases i <;> simp [qInfVec, h1, h2]

/-- Canonical bijection `Heisenberg ≃ { p : Boundary // p ≠ qInf }` identifying the finite ideal
boundary $\partial \mathbf{H}^2_{\mathbb{C}} \setminus \{q_\infty\}$ with the Heisenberg group. -/
@[expose] noncomputable def horoBoundaryEquiv : Heisenberg ≃ { p : Boundary // p ≠ qInf } where
  toFun h := ⟨horoBoundary h, horoBoundary_ne_qInf h⟩
  invFun p :=
    ⟨(p.val.val.rep 2)⁻¹ * p.val.val.rep 1, 2 * ((p.val.val.rep 2)⁻¹ * p.val.val.rep 0).im⟩
  left_inv h := by
    obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep ℂ
      (horoLift h.zeta h.t 0) (horoLift_ne_zero h.zeta h.t 0)
    have h0 : (a : ℂ) * horoLift h.zeta h.t 0 0 = (horoBoundary h).val.rep 0 := by
      simpa [horoBoundary_def, Units.smul_def] using congrFun ha 0
    have h1 : (a : ℂ) * h.zeta = (horoBoundary h).val.rep 1 := by
      simpa [horoBoundary_def, horoLift, Units.smul_def] using congrFun ha 1
    have h2 : (a : ℂ) = (horoBoundary h).val.rep 2 := by
      simpa [horoBoundary_def, horoLift, Units.smul_def] using congrFun ha 2
    apply Heisenberg.ext
    · dsimp only; rw [← h2, ← h1, inv_mul_cancel_left₀ a.ne_zero]
    · dsimp only
      rw [← h2, ← h0, inv_mul_cancel_left₀ a.ne_zero, horoLift_zero,
        show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.div_ofReal_im]
      simp only [Complex.add_im, Complex.neg_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re,
        Complex.I_im, Complex.ofReal_re]
      ring
  right_inv p := by
    have h2 : p.val.val.rep 2 ≠ 0 := rep_two_ne_zero_of_ne_qInf p.property
    set w0 : ℂ := (p.val.val.rep 2)⁻¹ * p.val.val.rep 0
    set w1 : ℂ := (p.val.val.rep 2)⁻¹ * p.val.val.rep 1
    have hsmul : (p.val.val.rep 2)⁻¹ • p.val.val.rep = affineLift (w0, w1) := by
      ext i; fin_cases i <;> simp [affineLift, w0, w1, inv_mul_cancel₀ h2]
    have hq : hermQuad (affineLift (w0, w1)) = 0 := by
      rw [← hsmul, hermQuad_smul, p.val.property, mul_zero]
    have hre : 2 * w0.re + ‖w1‖ ^ 2 = 0 := by simpa [hermQuad_affineLift] using hq
    have hw0 : horoLift w1 (2 * w0.im) 0 0 = w0 := by
      apply Complex.ext
      · rw [horoLift_zero, show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.div_ofReal_re]
        simp only [Complex.add_re, Complex.neg_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
          Complex.I_im, Complex.ofReal_im, add_zero]; linarith
      · rw [horoLift_zero, show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.div_ofReal_im]
        simp only [Complex.add_im, Complex.neg_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re,
          Complex.I_im, Complex.ofReal_re]; ring
    have hvec : horoLift w1 (2 * w0.im) 0 = (p.val.val.rep 2)⁻¹ • p.val.val.rep := by
      rw [hsmul]; ext i; fin_cases i
      · simpa [affineLift] using hw0
      · rfl
      · rfl
    apply Subtype.ext; apply Subtype.ext
    change Projectivization.mk ℂ (horoLift w1 (2 * w0.im) 0) _ = p.val.val
    refine Eq.trans ?_ (Projectivization.mk_rep p.val.val)
    rw [Projectivization.mk_eq_mk_iff']
    exact ⟨(p.val.val.rep 2)⁻¹, hvec.symm⟩

@[simp, grind =] theorem horoBoundaryEquiv_apply (h : Heisenberg) :
    (horoBoundaryEquiv h).val = horoBoundary h := rfl

@[simp, grind =] theorem horoBoundaryEquiv_symm_apply (p : { p : Boundary // p ≠ qInf }) :
    horoBoundaryEquiv.symm p =
      ⟨(p.val.val.rep 2)⁻¹ * p.val.val.rep 1, 2 * ((p.val.val.rep 2)⁻¹ * p.val.val.rep 0).im⟩ := rfl

end HorosphericalCoordinates

/-! ### Cygan Gauge, Cygan Metric, and Extended Cygan Squared Distance -/

section CyganMetric

/-- The squared Cygan gauge $\|(|\zeta|^2 + i t)\| = \sqrt{|\zeta|^4 + t^2}$ on `Heisenberg`. -/
@[expose] noncomputable def cyganGaugeSq (h : Heisenberg) : ℝ :=
  ‖((‖h.zeta‖ ^ 2 : ℝ) : ℂ) + Complex.I * (h.t : ℂ)‖

theorem cyganGaugeSq_def (h : Heisenberg) :
    cyganGaugeSq h = ‖((‖h.zeta‖ ^ 2 : ℝ) : ℂ) + Complex.I * (h.t : ℂ)‖ := rfl

theorem cyganGaugeSq_nonneg (h : Heisenberg) : 0 ≤ cyganGaugeSq h := norm_nonneg _

/-- Explicit radical formula $\mathrm{cyganGaugeSq}(\zeta, t) = \sqrt{\|\zeta\|^4 + t^2}$. -/
theorem cyganGaugeSq_eq_sqrt (h : Heisenberg) :
    cyganGaugeSq h = √(‖h.zeta‖ ^ 4 + h.t ^ 2) := by
  rw [cyganGaugeSq_def, Complex.norm_eq_sqrt_sq_add_sq]
  congr 1
  simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re,
    Complex.mul_im, Complex.I_re, Complex.I_im]
  ring

@[simp, grind =] theorem cyganGaugeSq_one : cyganGaugeSq 1 = 0 := by
  simp [cyganGaugeSq_def]

@[simp, grind =] theorem cyganGaugeSq_inv (h : Heisenberg) :
    cyganGaugeSq h⁻¹ = cyganGaugeSq h := by
  simp [cyganGaugeSq_eq_sqrt]

@[simp, grind =] theorem cyganGaugeSq_eq_zero_iff {h : Heisenberg} :
    cyganGaugeSq h = 0 ↔ h = 1 := by
  rw [cyganGaugeSq_def, norm_eq_zero]
  constructor
  · intro h0
    have hre := congrArg Complex.re h0
    have him := congrArg Complex.im h0
    simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.zero_re,
      Complex.zero_im, zero_mul, sub_zero, add_zero, one_mul, zero_add] at hre him
    exact Heisenberg.ext (norm_eq_zero.mp (sq_eq_zero_iff.mp hre)) him
  · rintro rfl
    simp

/-- The squared Cygan distance $d_C(h_1, h_2)^2 = \mathrm{cyganGaugeSq}(h_1^{-1} h_2)$. -/
@[expose] noncomputable def cyganSqDist (h₁ h₂ : Heisenberg) : ℝ :=
  cyganGaugeSq (h₁⁻¹ * h₂)

theorem cyganSqDist_def (h₁ h₂ : Heisenberg) :
    cyganSqDist h₁ h₂ = cyganGaugeSq (h₁⁻¹ * h₂) := rfl

theorem cyganSqDist_nonneg (h₁ h₂ : Heisenberg) : 0 ≤ cyganSqDist h₁ h₂ :=
  cyganGaugeSq_nonneg _

/-- Explicit formula for `cyganSqDist`:
$d_C(h_1, h_2)^2 = \bigl\| \|\zeta_2 - \zeta_1\|^2 +
i \bigl(t_2 - t_1 - 2\,\mathrm{Im}(\zeta_1 \overline{\zeta_2})\bigr) \bigr\|$. -/
theorem cyganSqDist_eq (h₁ h₂ : Heisenberg) :
    cyganSqDist h₁ h₂ =
      ‖((‖h₂.zeta - h₁.zeta‖ ^ 2 : ℝ) : ℂ) +
        Complex.I * ((h₂.t - h₁.t - 2 * (h₁.zeta * star h₂.zeta).im : ℝ) : ℂ)‖ := by
  rw [cyganSqDist_def, cyganGaugeSq_def]
  congr 1
  · congr 2
    · rw [Heisenberg.zeta_mul, Heisenberg.zeta_inv, sub_eq_neg_add]
    · simp only [Heisenberg.t_mul, Heisenberg.t_inv, Heisenberg.zeta_inv, neg_mul, Complex.neg_im]
      ring_nf

private lemma neg_two_mul_hermForm_horoLift (p₁ p₂ : ℂ × ℝ × ℝ) :
    -2 * hermForm (horoLift p₁.1 p₁.2.1 p₁.2.2) (horoLift p₂.1 p₂.2.1 p₂.2.2) =
      ((‖p₂.1 - p₁.1‖ ^ 2 + p₁.2.2 + p₂.2.2 : ℝ) : ℂ) +
        Complex.I * ((p₂.2.1 - p₁.2.1 - 2 * (p₁.1 * star p₂.1).im : ℝ) : ℂ) := by
  apply Complex.ext <;>
  · rw [hermForm_apply, horoLift_zero, horoLift_zero, horoLift_one, horoLift_one, horoLift_two,
      horoLift_two]
    simp only [star_one, mul_one, one_mul, Complex.star_def, map_div₀, map_add, map_neg,
      map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat, Complex.sq_norm,
      Complex.normSq_apply]
    rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num]
    simp only [Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.add_re,
      Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.div_ofReal_re,
      Complex.div_ofReal_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.conj_re, Complex.conj_im]
    ring

/-- Relation between `cyganSqDist` and the Hermitian pairing on `horoLift`:
$d_C(h_1, h_2)^2 = 2\,\|\langle \psi(h_1, 0), \psi(h_2, 0) \rangle\|$. -/
theorem cyganSqDist_eq_two_mul_norm_hermForm (h₁ h₂ : Heisenberg) :
    cyganSqDist h₁ h₂ = 2 * ‖hermForm (horoLift h₁.zeta h₁.t 0) (horoLift h₂.zeta h₂.t 0)‖ := by
  have hkey := neg_two_mul_hermForm_horoLift (h₁.zeta, h₁.t, 0) (h₂.zeta, h₂.t, 0)
  simp only [add_zero] at hkey
  rw [cyganSqDist_eq, ← hkey, norm_mul, norm_neg, show ‖(2 : ℂ)‖ = 2 by norm_num]

/-- The Cygan metric $d_C(h_1, h_2) = \sqrt{\mathrm{cyganSqDist}(h_1, h_2)}$ on `Heisenberg`. -/
@[expose] noncomputable def cyganDist (h₁ h₂ : Heisenberg) : ℝ :=
  √(cyganSqDist h₁ h₂)

theorem cyganDist_def (h₁ h₂ : Heisenberg) : cyganDist h₁ h₂ = √(cyganSqDist h₁ h₂) := rfl

theorem cyganDist_nonneg (h₁ h₂ : Heisenberg) : 0 ≤ cyganDist h₁ h₂ := Real.sqrt_nonneg _

@[simp, grind =] theorem cyganDist_self (h : Heisenberg) : cyganDist h h = 0 := by
  simp [cyganDist_def, cyganSqDist_def]

/-- Symmetry of the Cygan distance: $d_C(h_1, h_2) = d_C(h_2, h_1)$. -/
theorem cyganDist_symm (h₁ h₂ : Heisenberg) : cyganDist h₁ h₂ = cyganDist h₂ h₁ := by
  rw [cyganDist_def, cyganDist_def, cyganSqDist_def, cyganSqDist_def,
    ← cyganGaugeSq_inv (h₁⁻¹ * h₂), mul_inv_rev, inv_inv]

/-- Definiteness of the Cygan distance: $d_C(h_1, h_2) = 0 \iff h_1 = h_2$. -/
@[simp, grind =] theorem cyganDist_eq_zero_iff {h₁ h₂ : Heisenberg} :
    cyganDist h₁ h₂ = 0 ↔ h₁ = h₂ := by
  rw [cyganDist_def, Real.sqrt_eq_zero (cyganSqDist_nonneg h₁ h₂), cyganSqDist_def,
    cyganGaugeSq_eq_zero_iff, inv_mul_eq_one]

/-- Left-invariance of the Cygan distance under left multiplication in `Heisenberg`. -/
@[simp] theorem cyganDist_mul_left (g h₁ h₂ : Heisenberg) :
    cyganDist (g * h₁) (g * h₂) = cyganDist h₁ h₂ := by
  rw [cyganDist_def, cyganDist_def, cyganSqDist_def, cyganSqDist_def]
  congr 2
  group

private lemma cyganGauge_mul_le (a b : Heisenberg) :
    √(cyganGaugeSq (a * b)) ≤ √(cyganGaugeSq a) + √(cyganGaugeSq b) := by
  let W : Heisenberg → ℂ := fun h ↦ ((‖h.zeta‖ ^ 2 : ℝ) : ℂ) + Complex.I * (h.t : ℂ)
  have hW_norm : ∀ h, ‖W h‖ = cyganGaugeSq h := fun _ ↦ rfl
  have hzeta_le : ∀ h, ‖h.zeta‖ ≤ √(cyganGaugeSq h) := fun h ↦ by
    rw [cyganGaugeSq_eq_sqrt]
    refine Real.le_sqrt_of_sq_le (Real.le_sqrt_of_sq_le ?_)
    have hpow : (‖h.zeta‖ ^ 2) ^ 2 = ‖h.zeta‖ ^ 4 := by ring
    linarith [hpow, sq_nonneg h.t]
  have hW_mul : W (a * b) = W a + W b + 2 * a.zeta * star b.zeta := by
    apply Complex.ext <;> dsimp only [W] <;>
    · simp only [Heisenberg.zeta_mul, Heisenberg.t_mul, Complex.sq_norm, Complex.normSq_apply,
        Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re,
        Complex.mul_im, Complex.I_re, Complex.I_im, Complex.star_def, Complex.conj_re,
        Complex.conj_im, Complex.re_ofNat, Complex.im_ofNat]
      ring
  have htri : cyganGaugeSq (a * b) ≤
      cyganGaugeSq a + cyganGaugeSq b + 2 * ‖a.zeta‖ * ‖b.zeta‖ := by
    have h1 := (norm_add_le (W a + W b) (2 * a.zeta * star b.zeta)).trans
      (add_le_add (norm_add_le (W a) (W b)) le_rfl)
    rw [← hW_mul, hW_norm, hW_norm, hW_norm, norm_mul, norm_mul, norm_star,
      show ‖(2 : ℂ)‖ = 2 by norm_num] at h1
    exact h1
  have hprod : ‖a.zeta‖ * ‖b.zeta‖ ≤ √(cyganGaugeSq a) * √(cyganGaugeSq b) :=
    mul_le_mul (hzeta_le a) (hzeta_le b) (norm_nonneg _) (Real.sqrt_nonneg _)
  have hsq : cyganGaugeSq (a * b) ≤ (√(cyganGaugeSq a) + √(cyganGaugeSq b)) ^ 2 := by
    rw [add_sq, Real.sq_sqrt (cyganGaugeSq_nonneg a), Real.sq_sqrt (cyganGaugeSq_nonneg b)]
    linarith
  exact Real.sqrt_le_iff.mpr ⟨add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), hsq⟩

/-- **Cygan triangle inequality**: $d_C(a, c) \le d_C(a, b) + d_C(b, c)$ for all
$a, b, c \in \mathcal{N}$. -/
theorem cyganDist_triangle (a b c : Heisenberg) :
    cyganDist a c ≤ cyganDist a b + cyganDist b c := by
  rw [cyganDist_def, cyganDist_def, cyganDist_def, cyganSqDist_def, cyganSqDist_def,
    cyganSqDist_def]
  have hmul : a⁻¹ * c = (a⁻¹ * b) * (b⁻¹ * c) := by group
  rw [hmul]
  exact cyganGauge_mul_le (a⁻¹ * b) (b⁻¹ * c)

/-- Extended Cygan squared distance $\tilde{\rho}_0^2$ on horospherical coordinates
$(\zeta, t, u) \in \mathbb{C} \times \mathbb{R} \times \mathbb{R}$, given by
$\bigl\| \|\zeta_2 - \zeta_1\|^2 + |u_1 - u_2| +
i \bigl(t_2 - t_1 - 2\,\mathrm{Im}(\zeta_1 \overline{\zeta_2})\bigr) \bigr\|$
(generalizing `cyganSqDist` at equal height $u_1 = u_2$). -/
@[expose] noncomputable def siegelCyganSqDist (p₁ p₂ : ℂ × ℝ × ℝ) : ℝ :=
  ‖((‖p₂.1 - p₁.1‖ ^ 2 + |p₁.2.2 - p₂.2.2| : ℝ) : ℂ) +
    Complex.I * ((p₂.2.1 - p₁.2.1 - 2 * (p₁.1 * star p₂.1).im : ℝ) : ℂ)‖

theorem siegelCyganSqDist_def (p₁ p₂ : ℂ × ℝ × ℝ) :
    siegelCyganSqDist p₁ p₂ =
      ‖((‖p₂.1 - p₁.1‖ ^ 2 + |p₁.2.2 - p₂.2.2| : ℝ) : ℂ) +
        Complex.I * ((p₂.2.1 - p₁.2.1 - 2 * (p₁.1 * star p₂.1).im : ℝ) : ℂ)‖ := rfl

theorem siegelCyganSqDist_nonneg (p₁ p₂ : ℂ × ℝ × ℝ) : 0 ≤ siegelCyganSqDist p₁ p₂ :=
  norm_nonneg _

@[simp, grind =] theorem siegelCyganSqDist_self (p : ℂ × ℝ × ℝ) :
    siegelCyganSqDist p p = 0 := by
  rw [siegelCyganSqDist_def]
  have him : (p.1 * star p.1).im = 0 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_im]
  rw [him]
  simp

/-- Symmetry of the extended Cygan squared distance. -/
theorem siegelCyganSqDist_symm (p₁ p₂ : ℂ × ℝ × ℝ) :
    siegelCyganSqDist p₁ p₂ = siegelCyganSqDist p₂ p₁ := by
  rw [siegelCyganSqDist_def, siegelCyganSqDist_def, ← norm_star]
  congr 1
  have hnorm : ‖p₂.1 - p₁.1‖ = ‖p₁.1 - p₂.1‖ := norm_sub_rev p₂.1 p₁.1
  have habs : |p₁.2.2 - p₂.2.2| = |p₂.2.2 - p₁.2.2| := abs_sub_comm p₁.2.2 p₂.2.2
  have him : (p₁.1 * star p₂.1).im = -(p₂.1 * star p₁.1).im := by
    simp only [Complex.star_def, Complex.mul_im, Complex.conj_re, Complex.conj_im]; ring
  rw [hnorm, habs, him]
  simp only [Complex.star_def, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

/-- At equal horospherical height $u$, `siegelCyganSqDist` reduces to `cyganSqDist`. -/
@[simp, grind =] theorem siegelCyganSqDist_same_height (h₁ h₂ : Heisenberg) (u : ℝ) :
    siegelCyganSqDist (h₁.zeta, h₁.t, u) (h₂.zeta, h₂.t, u) = cyganSqDist h₁ h₂ := by
  rw [siegelCyganSqDist_def, cyganSqDist_eq]
  simp

/-- For nonnegative horospherical heights $u_1, u_2 \ge 0$ with $u_1 u_2 = 0$,
`siegelCyganSqDist` equals $2\,\|\langle \psi(p_1), \psi(p_2) \rangle\|$. -/
theorem siegelCyganSqDist_eq_two_mul_norm_hermForm_of_mul_eq_zero {p₁ p₂ : ℂ × ℝ × ℝ}
    (hu₁ : 0 ≤ p₁.2.2) (hu₂ : 0 ≤ p₂.2.2) (hmul : p₁.2.2 * p₂.2.2 = 0) :
    siegelCyganSqDist p₁ p₂ =
      2 * ‖hermForm (horoLift p₁.1 p₁.2.1 p₁.2.2) (horoLift p₂.1 p₂.2.1 p₂.2.2)‖ := by
  have habs : |p₁.2.2 - p₂.2.2| = p₁.2.2 + p₂.2.2 := by
    rcases mul_eq_zero.mp hmul with h0 | h0
    · rw [h0, zero_sub, zero_add, abs_neg, abs_of_nonneg hu₂]
    · rw [h0, sub_zero, add_zero, abs_of_nonneg hu₁]
  have hkey := neg_two_mul_hermForm_horoLift p₁ p₂
  rw [add_assoc, ← habs] at hkey
  rw [siegelCyganSqDist_def, ← hkey, norm_mul, norm_neg, show ‖(2 : ℂ)‖ = 2 by norm_num]

end CyganMetric

end PaperLib.ComplexHyperbolic
