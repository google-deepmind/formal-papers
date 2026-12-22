/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.Homogeneous.Mautner
public import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.UnimodularLattice
public import Mathlib.Algebra.Module.ZLattice.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Topology
public import Mathlib.Topology.Algebra.Group.Matrix
public import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Dilation

import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.LinearAlgebra.Matrix.Basis
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Basic
import TauCeti.Topology.Algebra.Matrix.SpecialLinearGroup

/-!
# Planar Lattice Shapes, Modular Curve Projection, and Margulis's Banana Trick

In Lean with standard Lean axioms, this module develops planar lattice shapes in
`SL(2, ℝ) ⧸ Dynamics.specialLinearIntSubgroup 2`, their projection to the modular curve
`SL(2, ℤ) \ ℍ`, and Margulis's horospherical–diagonal density criterion ("banana trick"):
$\mathrm{GL}(2, \mathbb{R})$-equivariance of `gl2ToModularLattice`, intrinsic `planarLatticeShape`
with basis independence and homothety characterization, continuous surjection `toModularCurve`
with explicit complex coordinates, and density from forward `dilation` invariance plus the unit
`sl2UpperHorocycle` segment (with sharpness witnesses).

## Main definitions

- `Dynamics.gl2PosToSL2`, `Dynamics.gl2ToSL2`, `Dynamics.gl2ToModularLattice`: determinant
  normalizations of $\mathrm{GL}(2, \mathbb{R})$ into $\mathrm{SL}(2, \mathbb{R})$ and the
  planar modular quotient `SL(2, ℝ) ⧸ Dynamics.specialLinearIntSubgroup 2`.
- `Dynamics.basisToGL2`, `Dynamics.planarLatticeShape`, `Dynamics.mapPlanarLattice`,
  `Dynamics.gl2Lattice`: intrinsic shapes of discrete full-rank planar $\mathbb{Z}$-lattices and
  $\mathrm{GL}(2, \mathbb{R})$ pushforwards.
- `Dynamics.ModularCurveQuot`, `Dynamics.toModularCurve`: the modular curve quotient
  $\mathrm{SL}(2, \mathbb{Z}) \backslash \mathbb{H}$ and canonical projection from
  `SL(2, ℝ) ⧸ Dynamics.specialLinearIntSubgroup 2`.

## Main results

- `Dynamics.gl2ToModularLattice_toGL`, `Dynamics.gl2ToModularLattice_mul_int`,
  `Dynamics.gl2ToModularLattice_pos_smul`, `Dynamics.gl2ToModularLattice_units_smul`,
  `Dynamics.gl2ToModularLattice_pos_mul`, `Dynamics.continuous_gl2ToSL2`,
  `Dynamics.continuous_gl2ToModularLattice`: continuity and
  $\mathrm{GL}(2, \mathbb{R})$-equivariance of the modular lattice projection.
- `Dynamics.planarLatticeShape_eq_gl2ToModularLattice_basisToGL2`,
  `Dynamics.planarLatticeShape_mapPlanarLattice`, `Dynamics.planarLatticeShape_gl2Lattice`,
  `Dynamics.planarLatticeShape_eq_mk_iff`: basis independence, linear image equivariance, and the
  homothety characterization of planar lattice shapes.
- `Dynamics.toModularCurve_mk`, `Dynamics.continuous_toModularCurve`,
  `Dynamics.surjective_toModularCurve`, `Dynamics.coe_inv_smul_I`, `Dynamics.re_inv_smul_I`,
  `Dynamics.im_inv_smul_I`, `Dynamics.normSq_coe_inv_smul_I`: continuity, surjectivity, and
  explicit complex coordinates for the modular curve projection.
- `Dynamics.dilation_conj_sl2UpperHorocycle`,
  `Dynamics.eq_univ_of_isClosed_dilation_smul_of_unitInterval_horocycle`,
  `Dynamics.dense_of_closure_dilation_smul_of_unitInterval_horocycle`,
  `Dynamics.dense_of_dilation_smul_mem_closure_of_unitInterval_horocycle`,
  `Dynamics.not_dense_image_unitInterval_sl2UpperHorocycle`,
  `Dynamics.exists_isClosed_nonempty_dilation_invariant_ne_univ`: Margulis's horospherical–diagonal
  density criterion and sharpness witnesses for both hypotheses.

## References

- D. Y. Kleinbock and G. A. Margulis, *Flows on homogeneous spaces and Diophantine approximation
  on manifolds*, Ann. of Math. (2) **148** (1998), no. 1, 339–360,
  doi:10.2307/120997, MR1652916.
- M. Einsiedler and T. Ward, *Ergodic Theory with a View Towards Number Theory*, Graduate Texts
  in Mathematics **259**, Springer, 2011, ISBN 978-0-85729-020-5.
* Nguyen-Thi Dang, Nihar Gargava, Jialun Li, *Density of shapes of periodic tori in the cubic
  case*, arXiv:2502.12754 (2025) (source licensed under CC BY 4.0).
-/

public section
open Filter Function Matrix Set Topology
open scoped MatrixGroups Pointwise UpperHalfPlane
namespace Dynamics

/-! ### 1. Planar modular quotient and $\mathrm{GL}(2, \mathbb{R})$ normalization -/

section ModularQuotient
/-- Rescales a positive-determinant matrix `h ∈ GL(2, ℝ)` by `(det h)^{-1/2}` into `SL(2, ℝ)`. -/
noncomputable def gl2PosToSL2 (h : GL (Fin 2) ℝ) (hh : 0 < h.det.val) : SL(2, ℝ) :=
  ⟨(Real.sqrt h.det.val)⁻¹ • (h : Matrix (Fin 2) (Fin 2) ℝ), by
    rw [Matrix.det_smul, Fintype.card_fin, inv_pow, Real.sq_sqrt hh.le]
    exact inv_mul_cancel₀ hh.ne'⟩

lemma gl2PosToSL2_def (h : GL (Fin 2) ℝ) (hh : 0 < h.det.val) :
    (gl2PosToSL2 h hh : Matrix (Fin 2) (Fin 2) ℝ) =
      (Real.sqrt h.det.val)⁻¹ • (h : Matrix (Fin 2) (Fin 2) ℝ) := by rw [gl2PosToSL2]

@[simp, grind =] lemma gl2PosToSL2_apply (h : GL (Fin 2) ℝ) (hh : 0 < h.det.val) (i j : Fin 2) :
    gl2PosToSL2 h hh i j = (Real.sqrt h.det.val)⁻¹ * h i j := by rw [gl2PosToSL2]; rfl

private lemma gl2PosToSL2_congr {h₁ h₂ : GL (Fin 2) ℝ} (heq : h₁ = h₂)
    (hh₁ : 0 < h₁.det.val) (hh₂ : 0 < h₂.det.val) :
    gl2PosToSL2 h₁ hh₁ = gl2PosToSL2 h₂ hh₂ := by subst heq; rfl

/-- On `SL(2, ℝ)` embedded in `GL(2, ℝ)`, `gl2PosToSL2` is the identity. -/
@[simp, grind =] theorem gl2PosToSL2_toGL (s : SL(2, ℝ)) (hs : 0 < s.toGL.det.val) :
    gl2PosToSL2 s.toGL hs = s := by ext i j; simp [gl2PosToSL2_apply]

/-- `gl2PosToSL2` preserves multiplication of positive-determinant matrices. -/
theorem gl2PosToSL2_mul (h₁ h₂ : GL (Fin 2) ℝ) (hh₁ : 0 < h₁.det.val) (hh₂ : 0 < h₂.det.val)
    (hh₁₂ : 0 < (h₁ * h₂).det.val) :
    gl2PosToSL2 (h₁ * h₂) hh₁₂ = gl2PosToSL2 h₁ hh₁ * gl2PosToSL2 h₂ hh₂ := by
  ext i j; have hdet : (h₁ * h₂).det.val = h₁.det.val * h₂.det.val := by simp
  simp only [gl2PosToSL2_apply, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply,
    Fin.sum_univ_two, GeneralLinearGroup.coe_mul, hdet, Real.sqrt_mul hh₁.le, mul_inv]; ring

/-- Normalizes `g ∈ GL(2, ℝ)` into `SL(2, ℝ)` by flipping column sign when `det g < 0` and
scaling by `|det g|^{-1/2}`. -/
noncomputable def gl2ToSL2 (g : GL (Fin 2) ℝ) : SL(2, ℝ) :=
  ⟨(Real.sqrt |g.det.val|)⁻¹ • (if 0 < g.det.val then (g : Matrix (Fin 2) (Fin 2) ℝ)
      else (g : Matrix (Fin 2) (Fin 2) ℝ) * Matrix.diagonal ![1, -1]), by
    have hne : g.det.val ≠ 0 := g.det_ne_zero
    rw [Matrix.det_smul, Fintype.card_fin, inv_pow, Real.sq_sqrt (abs_nonneg _)]
    split_ifs with hpos
    · rw [abs_of_pos hpos]; exact inv_mul_cancel₀ hpos.ne'
    · have hneg : g.det.val < 0 := lt_of_le_of_ne (not_lt.mp hpos) hne
      have hne_mat : (g : Matrix (Fin 2) (Fin 2) ℝ).det ≠ 0 := g.det_ne_zero
      rw [abs_of_neg hneg, Matrix.det_mul, Matrix.det_diagonal, Fin.prod_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_neg,
        mul_one, GeneralLinearGroup.val_det_apply]; field_simp [hne_mat]⟩

lemma gl2ToSL2_def (g : GL (Fin 2) ℝ) :
    (gl2ToSL2 g : Matrix (Fin 2) (Fin 2) ℝ) =
      (Real.sqrt |g.det.val|)⁻¹ • (if 0 < g.det.val then (g : Matrix (Fin 2) (Fin 2) ℝ)
        else (g : Matrix (Fin 2) (Fin 2) ℝ) * Matrix.diagonal ![1, -1]) := by rw [gl2ToSL2]

/-- When `0 < det g`, `gl2ToSL2 g` agrees with `gl2PosToSL2 g`. -/
theorem gl2ToSL2_of_det_pos {g : GL (Fin 2) ℝ} (hg : 0 < g.det.val) :
    gl2ToSL2 g = gl2PosToSL2 g hg :=
  Subtype.ext (by rw [gl2ToSL2_def, gl2PosToSL2_def, ite_eq_left hg, abs_of_pos hg])

/-- On `SL(2, ℝ)`, `gl2ToSL2` is the identity. -/
@[simp, grind =] theorem gl2ToSL2_toGL (s : SL(2, ℝ)) : gl2ToSL2 s.toGL = s := by
  rw [gl2ToSL2_of_det_pos (by simp), gl2PosToSL2_toGL]

private lemma diag_flip_mul_self (R : Type*) [Ring R] :
    Matrix.diagonal ![(1 : R), -1] * Matrix.diagonal ![1, -1] = 1 := by
  rw [Matrix.diagonal_mul_diagonal]; ext i j; fin_cases i <;> fin_cases j <;> simp

private def flipGL2Int : GL (Fin 2) ℤ :=
  ⟨Matrix.diagonal ![1, -1], Matrix.diagonal ![1, -1],
    diag_flip_mul_self ℤ, diag_flip_mul_self ℤ⟩

private lemma coe_map_flipGL2Int :
    (Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ) flipGL2Int : Matrix (Fin 2) (Fin 2) ℝ) =
      Matrix.diagonal ![1, -1] := by ext i j; fin_cases i <;> fin_cases j <;> simp [flipGL2Int]

private lemma det_flipGL2Int : flipGL2Int.det = -1 := by ext; simp [flipGL2Int, Fin.prod_univ_two]

private lemma flipGL2Int_mul_self : flipGL2Int * flipGL2Int = 1 :=
  Units.ext (diag_flip_mul_self ℤ)

private lemma gl2ToSL2_mul_flip (g : GL (Fin 2) ℝ) :
    gl2ToSL2 (g * Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ) flipGL2Int) = gl2ToSL2 g := by
  have hdet : (g * Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ) flipGL2Int).det.val =
      -g.det.val := by simp [GeneralLinearGroup.map_det, det_flipGL2Int]
  apply Subtype.ext; rw [gl2ToSL2_def, gl2ToSL2_def, hdet, abs_neg]
  rcases (g.det.ne_zero : g.det.val ≠ 0).lt_or_gt with hneg | hpos
  · rw [ite_eq_left (neg_pos.mpr hneg), ite_eq_right hneg.not_gt, GeneralLinearGroup.coe_mul,
      coe_map_flipGL2Int]
  · rw [ite_eq_right (neg_neg_of_pos hpos).not_gt, ite_eq_left hpos, GeneralLinearGroup.coe_mul,
      coe_map_flipGL2Int, Matrix.mul_assoc, diag_flip_mul_self ℝ, Matrix.mul_one]

private noncomputable def gl2OrientPos (g : GL (Fin 2) ℝ) : GL (Fin 2) ℝ :=
  if 0 < g.det.val then g else g * Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ) flipGL2Int

private lemma det_gl2OrientPos_pos (g : GL (Fin 2) ℝ) : 0 < (gl2OrientPos g).det.val := by
  dsimp only [gl2OrientPos]; split_ifs with hpos
  · exact hpos
  · have hneg : g.det.val < 0 := lt_of_le_of_ne (not_lt.mp hpos) g.det_ne_zero
    have hd : (g * Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ) flipGL2Int).det.val =
        -g.det.val := by simp [GeneralLinearGroup.map_det, det_flipGL2Int]
    linarith

private lemma gl2ToSL2_eq_gl2PosToSL2_orient (g : GL (Fin 2) ℝ) :
    gl2ToSL2 g = gl2PosToSL2 (gl2OrientPos g) (det_gl2OrientPos_pos g) := by
  by_cases hpos : 0 < g.det.val
  · exact (gl2ToSL2_of_det_pos hpos).trans
      (gl2PosToSL2_congr (ite_eq_left hpos).symm hpos (det_gl2OrientPos_pos g))
  · have hEq : gl2OrientPos g = g * Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ) flipGL2Int :=
      ite_eq_right hpos
    have hg' : 0 < (g * Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ) flipGL2Int).det.val :=
      hEq ▸ det_gl2OrientPos_pos g
    exact (gl2ToSL2_mul_flip g).symm.trans
      ((gl2ToSL2_of_det_pos hg').trans (gl2PosToSL2_congr hEq.symm hg' (det_gl2OrientPos_pos g)))

/-- Positive scalar multiplication on `GL(2, ℝ)` leaves `gl2ToSL2` invariant. -/
theorem gl2ToSL2_pos_smul {c : ℝ} (hc : 0 < c) (g : GL (Fin 2) ℝ) :
    gl2ToSL2 (Units.mk0 c hc.ne' • g) = gl2ToSL2 g := by
  have hval : ((Units.mk0 c hc.ne' • g : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) =
      c • (g : Matrix (Fin 2) (Fin 2) ℝ) := rfl
  have hdet : (Units.mk0 c hc.ne' • g).det.val = c ^ 2 * g.det.val := by
    rw [GeneralLinearGroup.val_det_apply, hval, Matrix.det_smul, Fintype.card_fin]; rfl
  have hsign : (0 < (Units.mk0 c hc.ne' • g).det.val) ↔ 0 < g.det.val := by
    rw [hdet]; exact mul_pos_iff_of_pos_left (sq_pos_of_pos hc)
  have hsqrt : Real.sqrt |(Units.mk0 c hc.ne' • g).det.val| = c * Real.sqrt |g.det.val| := by
    rw [hdet, abs_mul, abs_of_pos (sq_pos_of_pos hc), Real.sqrt_mul (sq_nonneg c),
      Real.sqrt_sq hc.le]
  apply Subtype.ext; rw [gl2ToSL2_def, gl2ToSL2_def, hsqrt, hval]
  by_cases hg : 0 < g.det.val
  · rw [ite_eq_left (hsign.mpr hg), ite_eq_left hg, smul_smul]; congr 1; field_simp [hc.ne']
  · rw [ite_eq_right (hsign.not.mpr hg), ite_eq_right hg, Matrix.smul_mul, smul_smul]
    congr 1; field_simp [hc.ne']

/-- The unimodular normalization `gl2ToSL2 : GL(2, ℝ) → SL(2, ℝ)` is continuous. -/
@[fun_prop] theorem continuous_gl2ToSL2 : Continuous gl2ToSL2 := by
  refine (IsInducing.subtypeVal
      (t := {A : Matrix (Fin 2) (Fin 2) ℝ | A.det = 1})).continuous_iff.mpr
    (continuous_iff_continuousAt.mpr fun g₀ ↦ ?_)
  have hval : Continuous (fun g : GL (Fin 2) ℝ ↦ (g : Matrix (Fin 2) (Fin 2) ℝ)) :=
    Units.continuous_val
  have hdet_cont : Continuous (fun g : GL (Fin 2) ℝ ↦ g.det.val) :=
    Units.continuous_val.comp Matrix.GeneralLinearGroup.continuous_det
  have hbranch (R : Matrix (Fin 2) (Fin 2) ℝ) : ContinuousOn (fun g : GL (Fin 2) ℝ ↦
      (Real.sqrt |g.det.val|)⁻¹ • ((g : Matrix (Fin 2) (Fin 2) ℝ) * R)) {g | g.det.val ≠ 0} :=
    continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦
      (ContinuousOn.inv₀ (Real.continuous_sqrt.comp (continuous_abs.comp hdet_cont)).continuousOn
        fun _ hg ↦ Real.sqrt_ne_zero'.mpr (abs_pos.mpr hg)).mul
        (((continuous_apply_apply i j).comp
          (hval.mul (continuous_const : Continuous fun _ : GL (Fin 2) ℝ ↦ R))).continuousOn)
  rcases (g₀.det_ne_zero : g₀.det.val ≠ 0).lt_or_gt with hneg | hpos
  · have hopen : IsOpen {g : GL (Fin 2) ℝ | g.det.val < 0} := isOpen_Iio.preimage hdet_cont
    refine ((hbranch (Matrix.diagonal ![1, -1])).mono fun _ hg ↦ ne_of_lt hg).continuousAt
      (hopen.mem_nhds hneg) |>.congr_of_eventuallyEq ?_
    filter_upwards [hopen.mem_nhds hneg] with g hg
    change (gl2ToSL2 g : Matrix (Fin 2) (Fin 2) ℝ) = _; rw [gl2ToSL2_def, ite_eq_right hg.not_gt]
  · have hopen : IsOpen {g : GL (Fin 2) ℝ | 0 < g.det.val} := isOpen_Ioi.preimage hdet_cont
    refine ((hbranch 1).mono fun _ hg ↦ ne_of_gt hg).continuousAt
      (hopen.mem_nhds hpos) |>.congr_of_eventuallyEq ?_
    filter_upwards [hopen.mem_nhds hpos] with g hg
    change (gl2ToSL2 g : Matrix (Fin 2) (Fin 2) ℝ) = _
    rw [gl2ToSL2_def, ite_eq_left hg, Matrix.mul_one]

/-- Projects `g ∈ GL(2, ℝ)` to the unimodular lattice coset of `g ℤ²` in
`SL(2, ℝ) ⧸ specialLinearIntSubgroup 2`. -/
noncomputable def gl2ToModularLattice (g : GL (Fin 2) ℝ) :
    SL(2, ℝ) ⧸ specialLinearIntSubgroup 2 :=
  QuotientGroup.mk (gl2ToSL2 g)

lemma gl2ToModularLattice_def (g : GL (Fin 2) ℝ) :
    gl2ToModularLattice g = QuotientGroup.mk (gl2ToSL2 g) := by rw [gl2ToModularLattice]

/-- On `SL(2, ℝ)`, `gl2ToModularLattice` is the canonical quotient map `QuotientGroup.mk`. -/
@[simp, grind =] theorem gl2ToModularLattice_toGL (s : SL(2, ℝ)) :
    gl2ToModularLattice s.toGL = QuotientGroup.mk s := by
  rw [gl2ToModularLattice_def, gl2ToSL2_toGL]

private lemma gl2ToModularLattice_mul_sl2Int (g : GL (Fin 2) ℝ) (γ : SL(2, ℤ)) :
    gl2ToModularLattice (g * (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ).toGL) =
      gl2ToModularLattice g := by
  suffices ∀ h : GL (Fin 2) ℝ, 0 < h.det.val → ∀ σ : SL(2, ℤ),
      gl2ToModularLattice (h * (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) σ).toGL) =
        gl2ToModularLattice h by
    by_cases hpos : 0 < g.det.val
    · exact this g hpos γ
    · let σ : SL(2, ℤ) := ⟨flipGL2Int.val * (γ : Matrix (Fin 2) (Fin 2) ℤ) * flipGL2Int.val,
        by simp [flipGL2Int, Fin.prod_univ_two]⟩
      have hconj : (g * (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ).toGL) *
          Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ) flipGL2Int =
          gl2OrientPos g * (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) σ).toGL := by
        rw [gl2OrientPos, ite_eq_right hpos]; apply Units.ext
        have hmap_flip : (Int.castRingHom ℝ).mapMatrix flipGL2Int.val =
            Matrix.diagonal ![(1 : ℝ), -1] := coe_map_flipGL2Int
        simp only [GeneralLinearGroup.coe_mul, SpecialLinearGroup.coe_GL_coe_matrix,
          SpecialLinearGroup.map_apply_coe, ← RingHom.mapMatrix_apply, coe_map_flipGL2Int]
        have hσ_coe : (σ : Matrix (Fin 2) (Fin 2) ℤ) =
            flipGL2Int.val * (γ : Matrix (Fin 2) (Fin 2) ℤ) * flipGL2Int.val := rfl
        rw [hσ_coe, map_mul, map_mul, hmap_flip, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
        congr 1; nth_rw 1 [← Matrix.mul_one (g : Matrix (Fin 2) (Fin 2) ℝ)]
        rw [← diag_flip_mul_self ℝ]; simp only [Matrix.mul_assoc]
      rw [gl2ToModularLattice_def, ← gl2ToSL2_mul_flip (g * _), hconj, ← gl2ToModularLattice_def,
        this (gl2OrientPos g) (det_gl2OrientPos_pos g) σ, gl2ToModularLattice_def,
        gl2OrientPos, ite_eq_right hpos, gl2ToSL2_mul_flip, ← gl2ToModularLattice_def]
  intro h hh σ
  let σR := Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) σ
  have hhσ : 0 < (h * σR.toGL).det.val := by simpa using hh
  rw [gl2ToModularLattice_def, gl2ToModularLattice_def, gl2ToSL2_of_det_pos hhσ,
    gl2ToSL2_of_det_pos hh, gl2PosToSL2_mul h σR.toGL hh (by simp) hhσ,
    gl2PosToSL2_toGL, QuotientGroup.eq]
  exact (mem_specialLinearIntSubgroup_iff _).mpr ⟨σ⁻¹, by simp [σR]⟩

/-- Right multiplication by any `γ ∈ GL(2, ℤ)` preserves `gl2ToModularLattice`. -/
theorem gl2ToModularLattice_mul_int (g : GL (Fin 2) ℝ) (γ : GL (Fin 2) ℤ) :
    gl2ToModularLattice (g * Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ) γ) =
      gl2ToModularLattice g := by
  rcases Int.units_eq_one_or γ.det with hdet1 | hdet_neg1
  · let γ₀ : SL(2, ℤ) := ⟨γ.val, by simpa using congrArg Units.val hdet1⟩
    have hEq : Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ) γ =
        (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ₀).toGL := by ext i j; rfl
    rw [hEq]; exact gl2ToModularLattice_mul_sl2Int g γ₀
  · let γ' : GL (Fin 2) ℤ := γ * flipGL2Int
    have hdet' : γ'.det = 1 := by simp [γ', hdet_neg1, det_flipGL2Int]
    let γ₀ : SL(2, ℤ) := ⟨γ'.val, by simpa using congrArg Units.val hdet'⟩
    have hγ : γ = γ' * flipGL2Int := by simp [γ', mul_assoc, flipGL2Int_mul_self]
    have hEq : Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ) γ' =
        (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ₀).toGL := by ext i j; rfl
    rw [hγ, MonoidHom.map_mul, ← mul_assoc, gl2ToModularLattice_def, gl2ToSL2_mul_flip,
      ← gl2ToModularLattice_def, hEq]
    exact gl2ToModularLattice_mul_sl2Int g γ₀

/-- Positive scalar homothety leaves `gl2ToModularLattice` invariant. -/
theorem gl2ToModularLattice_pos_smul {c : ℝ} (hc : 0 < c) (g : GL (Fin 2) ℝ) :
    gl2ToModularLattice (Units.mk0 c hc.ne' • g) = gl2ToModularLattice g := by
  rw [gl2ToModularLattice_def, gl2ToSL2_pos_smul hc, ← gl2ToModularLattice_def]

/-- Arbitrary nonzero scalar homothety `u ∈ ℝˣ` leaves `gl2ToModularLattice` invariant. -/
theorem gl2ToModularLattice_units_smul (u : ℝˣ) (g : GL (Fin 2) ℝ) :
    gl2ToModularLattice (u • g) = gl2ToModularLattice g := by
  rcases (u.ne_zero : (u : ℝ) ≠ 0).lt_or_gt with hneg | hpos
  · have hc : 0 < -(u : ℝ) := neg_pos.mpr hneg
    let negOneInt : GL (Fin 2) ℤ := Matrix.GeneralLinearGroup.scalar (Fin 2) (-1 : ℤˣ)
    have hneg_map : (Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ) negOneInt :
        Matrix (Fin 2) (Fin 2) ℝ) = -1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [negOneInt]
    have hu : u • g = (Units.mk0 (-(u : ℝ)) hc.ne' • g) *
        Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ) negOneInt := by
      apply Units.ext
      change (u : ℝ) • (g : Matrix (Fin 2) (Fin 2) ℝ) =
        ((-(u : ℝ)) • (g : Matrix (Fin 2) (Fin 2) ℝ)) *
          (Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ) negOneInt : Matrix (Fin 2) (Fin 2) ℝ)
      rw [hneg_map]; simp
    rw [hu, gl2ToModularLattice_mul_int, gl2ToModularLattice_pos_smul hc]
  · rw [show u = Units.mk0 (u : ℝ) hpos.ne' from Units.ext rfl]
    exact gl2ToModularLattice_pos_smul hpos g

/-- Left multiplication by `h ∈ GL⁺(2, ℝ)` intertwines `gl2ToModularLattice` with
`gl2PosToSL2 h hh`. -/
theorem gl2ToModularLattice_pos_mul (h g : GL (Fin 2) ℝ) (hh : 0 < h.det.val) :
    gl2ToModularLattice (h * g) = gl2PosToSL2 h hh • gl2ToModularLattice g := by
  have horient : gl2OrientPos (h * g) = h * gl2OrientPos g := by
    dsimp only [gl2OrientPos]
    have hiff : (0 < (h * g).det.val) ↔ 0 < g.det.val := by
      simp only [map_mul, Units.val_mul]; exact mul_pos_iff_of_pos_left hh
    by_cases hg : 0 < g.det.val
    · rw [ite_eq_left (hiff.mpr hg), ite_eq_left hg]
    · rw [ite_eq_right (hiff.not.mpr hg), ite_eq_right hg, mul_assoc]
  rw [gl2ToModularLattice_def, gl2ToModularLattice_def, gl2ToSL2_eq_gl2PosToSL2_orient (h * g),
    gl2ToSL2_eq_gl2PosToSL2_orient g,
    gl2PosToSL2_congr horient (det_gl2OrientPos_pos _)
      (by simpa using mul_pos hh (det_gl2OrientPos_pos g)),
    gl2PosToSL2_mul h (gl2OrientPos g) hh (det_gl2OrientPos_pos g)]; rfl

/-- The projection `gl2ToModularLattice` is continuous. -/
@[fun_prop] theorem continuous_gl2ToModularLattice : Continuous gl2ToModularLattice :=
  QuotientGroup.continuous_mk.comp continuous_gl2ToSL2
end ModularQuotient

/-! ### 2. Intrinsic planar lattice shapes, homothety characterization, and linear images -/

section PlanarLatticeShape
/-- The invertible `2 × 2` real matrix whose columns are a `ℤ`-basis `b` of `Λ ≤ ℝ²`. -/
noncomputable def basisToGL2 {Λ : Submodule ℤ (Fin 2 → ℝ)} [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (b : Module.Basis (Fin 2) ℤ Λ) : GL (Fin 2) ℝ :=
  ⟨(Pi.basisFun ℝ (Fin 2)).toMatrix (b.ofZLatticeBasis ℝ Λ),
   (b.ofZLatticeBasis ℝ Λ).toMatrix (Pi.basisFun ℝ (Fin 2)),
   (Pi.basisFun ℝ (Fin 2)).toMatrix_mul_toMatrix_flip (b.ofZLatticeBasis ℝ Λ),
   (b.ofZLatticeBasis ℝ Λ).toMatrix_mul_toMatrix_flip (Pi.basisFun ℝ (Fin 2))⟩

lemma basisToGL2_def {Λ : Submodule ℤ (Fin 2 → ℝ)} [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (b : Module.Basis (Fin 2) ℤ Λ) :
    (basisToGL2 b : Matrix (Fin 2) (Fin 2) ℝ) =
      (Pi.basisFun ℝ (Fin 2)).toMatrix (b.ofZLatticeBasis ℝ Λ) := by rw [basisToGL2]

@[simp, grind =] lemma basisToGL2_apply {Λ : Submodule ℤ (Fin 2 → ℝ)} [DiscreteTopology Λ]
    [IsZLattice ℝ Λ] (b : Module.Basis (Fin 2) ℤ Λ) (i j : Fin 2) :
    basisToGL2 b i j = (b j : Fin 2 → ℝ) i := by
  rw [basisToGL2_def]; simp [Module.Basis.toMatrix_apply]

private lemma mem_lattice_iff_exists_mulVec_basisToGL2 {Λ : Submodule ℤ (Fin 2 → ℝ)}
    [DiscreteTopology Λ] [IsZLattice ℝ Λ] (b : Module.Basis (Fin 2) ℤ Λ) (v : Fin 2 → ℝ) :
    v ∈ Λ ↔ ∃ z : Fin 2 → ℤ, (basisToGL2 b : Matrix (Fin 2) (Fin 2) ℝ).mulVec
      (fun j ↦ (z j : ℝ)) = v := by
  constructor
  · intro hv; refine ⟨fun j ↦ b.repr ⟨v, hv⟩ j, ?_⟩
    ext i; have hi := congrArg (fun x : Λ ↦ (x : Fin 2 → ℝ) i) (b.sum_repr ⟨v, hv⟩)
    simp only [Fin.sum_univ_two, Submodule.coe_add, Submodule.coe_smul_of_tower, Pi.add_apply,
      zsmul_eq_mul, Pi.mul_apply, Pi.intCast_def, Matrix.mulVec, dotProduct,
      basisToGL2_apply] at hi ⊢; linarith
  · rintro ⟨z, rfl⟩
    convert Submodule.sum_mem Λ (fun j (_ : j ∈ Finset.univ) ↦ Submodule.smul_mem Λ (z j)
        (b j).property)
      using 1
    ext i; simp only [Matrix.mulVec, dotProduct, basisToGL2_apply, Fin.sum_univ_two, Pi.add_apply,
      zsmul_eq_mul, Pi.mul_apply, Pi.intCast_def]; ring

/-- The intrinsic shape `[Λ] ∈ SL(2, ℝ) ⧸ specialLinearIntSubgroup 2` of a discrete full
`ℤ`-lattice `Λ ≤ ℝ²`. -/
noncomputable def planarLatticeShape (Λ : Submodule ℤ (Fin 2 → ℝ)) [DiscreteTopology Λ]
    [IsZLattice ℝ Λ] : SL(2, ℝ) ⧸ specialLinearIntSubgroup 2 :=
  gl2ToModularLattice (basisToGL2 (IsZLattice.basis Λ))

lemma planarLatticeShape_def (Λ : Submodule ℤ (Fin 2 → ℝ)) [DiscreteTopology Λ]
    [IsZLattice ℝ Λ] :
    planarLatticeShape Λ = gl2ToModularLattice (basisToGL2 (IsZLattice.basis Λ)) := by
  rw [planarLatticeShape]

/-- **Basis independence of `planarLatticeShape`**: for every `ℤ`-basis `b` of `Λ`,
`planarLatticeShape Λ = gl2ToModularLattice (basisToGL2 b)`. -/
theorem planarLatticeShape_eq_gl2ToModularLattice_basisToGL2 {Λ : Submodule ℤ (Fin 2 → ℝ)}
    [DiscreteTopology Λ] [IsZLattice ℝ Λ] (b : Module.Basis (Fin 2) ℤ Λ) :
    planarLatticeShape Λ = gl2ToModularLattice (basisToGL2 b) := by
  let b₀ := IsZLattice.basis Λ
  let γ : GL (Fin 2) ℤ :=
    ⟨b₀.toMatrix b, b.toMatrix b₀, b₀.toMatrix_mul_toMatrix_flip b,
      b.toMatrix_mul_toMatrix_flip b₀⟩
  have hrel : basisToGL2 b =
      basisToGL2 b₀ * Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ) γ := by
    apply Units.ext; ext i j
    have hmul := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M i j)
      ((Pi.basisFun ℝ (Fin 2)).toMatrix_mul_toMatrix (b₀.ofZLatticeBasis ℝ Λ)
        (b.ofZLatticeBasis ℝ Λ))
    change (basisToGL2 b : Matrix (Fin 2) (Fin 2) ℝ) i j =
      ((basisToGL2 b₀ : Matrix (Fin 2) (Fin 2) ℝ) *
        (Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ) γ : Matrix (Fin 2) (Fin 2) ℝ)) i j
    rw [basisToGL2_def, basisToGL2_def]
    simpa [γ, Matrix.mul_apply, Module.Basis.toMatrix_apply] using hmul.symm
  rw [planarLatticeShape_def, hrel, gl2ToModularLattice_mul_int]

/-- Pushforward of a `ℤ`-submodule `Λ ≤ ℝ²` under `h ∈ GL(2, ℝ)`. -/
noncomputable def mapPlanarLattice (h : GL (Fin 2) ℝ) (Λ : Submodule ℤ (Fin 2 → ℝ)) :
    Submodule ℤ (Fin 2 → ℝ) :=
  Λ.map ((Matrix.GeneralLinearGroup.toLin h).toLinearEquiv.restrictScalars ℤ).toLinearMap

lemma mapPlanarLattice_def (h : GL (Fin 2) ℝ) (Λ : Submodule ℤ (Fin 2 → ℝ)) :
    mapPlanarLattice h Λ =
      Λ.map ((Matrix.GeneralLinearGroup.toLin h).toLinearEquiv.restrictScalars ℤ).toLinearMap := by
  rw [mapPlanarLattice]

@[simp, grind =] theorem mem_mapPlanarLattice_iff {h : GL (Fin 2) ℝ} {Λ : Submodule ℤ (Fin 2 → ℝ)}
    {v : Fin 2 → ℝ} :
    v ∈ mapPlanarLattice h Λ ↔ ∃ u ∈ Λ, (h : Matrix (Fin 2) (Fin 2) ℝ).mulVec u = v := by
  rw [mapPlanarLattice_def]; simp

/-- The image of a discrete `ℤ`-submodule `Λ ≤ ℝ²` under `h ∈ GL(2, ℝ)` is discrete. -/
instance instDiscreteTopologyMapPlanarLattice (h : GL (Fin 2) ℝ) (Λ : Submodule ℤ (Fin 2 → ℝ))
    [DiscreteTopology Λ] : DiscreteTopology (mapPlanarLattice h Λ) := by
  let e : (Fin 2 → ℝ) ≃L[ℝ] (Fin 2 → ℝ) :=
    ((Matrix.GeneralLinearGroup.toLin h).toLinearEquiv).toContinuousLinearEquiv
  have hEq : mapPlanarLattice h Λ = ZLattice.comap ℝ Λ e.symm.toLinearMap := by
    ext v; rw [mem_mapPlanarLattice_iff, ← SetLike.mem_coe, ZLattice.coe_comap, mem_preimage]
    exact ⟨by rintro ⟨u, hu, rfl⟩; exact (e.symm_apply_apply u).symm ▸ hu,
      fun hv ↦ ⟨e.symm v, hv, e.apply_symm_apply v⟩⟩
  rw [hEq]; infer_instance

/-- The image of a planar `ℤ`-lattice `Λ ≤ ℝ²` under `h ∈ GL(2, ℝ)` is a planar `ℤ`-lattice. -/
instance instIsZLatticeMapPlanarLattice (h : GL (Fin 2) ℝ) (Λ : Submodule ℤ (Fin 2 → ℝ))
    [DiscreteTopology Λ] [IsZLattice ℝ Λ] : IsZLattice ℝ (mapPlanarLattice h Λ) where
  span_top := by
    let f : (Fin 2 → ℝ) ≃ₗ[ℝ] (Fin 2 → ℝ) := (Matrix.GeneralLinearGroup.toLin h).toLinearEquiv
    have hcoe : (mapPlanarLattice h Λ : Set (Fin 2 → ℝ)) =
        f.toLinearMap '' (Λ : Set (Fin 2 → ℝ)) := by ext v; simp [mem_mapPlanarLattice_iff, f]
    rw [hcoe, ← Submodule.map_span, IsZLattice.span_top, Submodule.map_top, LinearEquiv.range]

/-- **Linear image equivariance of `planarLatticeShape`** under `h ∈ GL⁺(2, ℝ)`. -/
theorem planarLatticeShape_mapPlanarLattice (h : GL (Fin 2) ℝ) (hh : 0 < h.det.val)
    (Λ : Submodule ℤ (Fin 2 → ℝ)) [DiscreteTopology Λ] [IsZLattice ℝ Λ] :
    planarLatticeShape (mapPlanarLattice h Λ) = gl2PosToSL2 h hh • planarLatticeShape Λ := by
  let b := IsZLattice.basis Λ
  let f : (Fin 2 → ℝ) ≃ₗ[ℤ] (Fin 2 → ℝ) :=
    (Matrix.GeneralLinearGroup.toLin h).toLinearEquiv.restrictScalars ℤ
  let eSub : Λ ≃ₗ[ℤ] mapPlanarLattice h Λ := by
    dsimp only [mapPlanarLattice]; exact f.submoduleMap Λ
  let b' : Module.Basis (Fin 2) ℤ (mapPlanarLattice h Λ) := b.map eSub
  have hb' : basisToGL2 b' = h * basisToGL2 b := by
    ext i j; rw [basisToGL2_apply]
    change ((h : Matrix (Fin 2) (Fin 2) ℝ).mulVec (b j : Fin 2 → ℝ)) i =
      ((h : Matrix (Fin 2) (Fin 2) ℝ) * (basisToGL2 b : Matrix (Fin 2) (Fin 2) ℝ)) i j
    simp [Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_two, basisToGL2_apply]
  rw [planarLatticeShape_eq_gl2ToModularLattice_basisToGL2 b', hb', gl2ToModularLattice_pos_mul,
    planarLatticeShape_def]

/-- The full planar `ℤ`-lattice `g ℤ² ≤ ℝ²` spanned over `ℤ` by the columns of `g ∈ GL(2, ℝ)`. -/
noncomputable def gl2Lattice (g : GL (Fin 2) ℝ) : Submodule ℤ (Fin 2 → ℝ) :=
  Submodule.span ℤ
    (Set.range ((Pi.basisFun ℝ (Fin 2)).map (Matrix.GeneralLinearGroup.toLin g).toLinearEquiv))

lemma gl2Lattice_def (g : GL (Fin 2) ℝ) :
    gl2Lattice g = Submodule.span ℤ (Set.range ((Pi.basisFun ℝ (Fin 2)).map
      (Matrix.GeneralLinearGroup.toLin g).toLinearEquiv)) := by rw [gl2Lattice]

/-- `gl2Lattice g` agrees with `mapPlanarLattice g` applied to the standard `ℤ²` lattice. -/
theorem gl2Lattice_eq_mapPlanarLattice (g : GL (Fin 2) ℝ) :
    gl2Lattice g = mapPlanarLattice g (Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin 2)))) := by
  rw [gl2Lattice_def, mapPlanarLattice_def]
  exact (ZSpan.map (Pi.basisFun ℝ (Fin 2)) (Matrix.GeneralLinearGroup.toLin g).toLinearEquiv).symm

/-- Discrete subspace topology on `gl2Lattice g`. -/
instance instDiscreteTopologyGL2Lattice (g : GL (Fin 2) ℝ) :
    DiscreteTopology (gl2Lattice g) := by
  have : DiscreteTopology (Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin 2)))) :=
    ZSpan.discreteTopology_pi_basisFun
  rw [gl2Lattice_eq_mapPlanarLattice]; infer_instance

/-- `gl2Lattice g` is a full `ℤ`-lattice in `ℝ²`. -/
instance instIsZLatticeGL2Lattice (g : GL (Fin 2) ℝ) : IsZLattice ℝ (gl2Lattice g) where
  span_top := by rw [gl2Lattice_def]; exact ZSpan.span_top _

@[simp, grind =] theorem mem_gl2Lattice_iff {g : GL (Fin 2) ℝ} {v : Fin 2 → ℝ} :
    v ∈ gl2Lattice g ↔
      ∃ z : Fin 2 → ℤ, (g : Matrix (Fin 2) (Fin 2) ℝ).mulVec (fun i ↦ (z i : ℝ)) = v := by
  rw [gl2Lattice_eq_mapPlanarLattice, mem_mapPlanarLattice_iff]
  refine ⟨fun ⟨u, hu, hv⟩ ↦ ?_, fun ⟨z, hz⟩ ↦ ⟨fun i ↦ (z i : ℝ),
    ((Pi.basisFun ℝ (Fin 2)).mem_span_iff_repr_mem ℤ _).mpr fun i ↦ ⟨z i, by simp⟩, hz⟩⟩
  choose z hz using ((Pi.basisFun ℝ (Fin 2)).mem_span_iff_repr_mem ℤ u).mp hu
  exact ⟨z, hv ▸ congrArg _ (funext fun i ↦ by simpa using hz i)⟩

/-- The intrinsic shape of `gl2Lattice g` is `gl2ToModularLattice g`. -/
@[simp, grind =] theorem planarLatticeShape_gl2Lattice (g : GL (Fin 2) ℝ) :
    planarLatticeShape (gl2Lattice g) = gl2ToModularLattice g := by
  let b := (((Pi.basisFun ℝ (Fin 2)).map
    (Matrix.GeneralLinearGroup.toLin g).toLinearEquiv).restrictScalars ℤ).map
      (LinearEquiv.ofEq _ _ (gl2Lattice_def g).symm)
  have hb : basisToGL2 b = g := by ext i j; simp [b, basisToGL2_apply]
  rw [planarLatticeShape_eq_gl2ToModularLattice_basisToGL2 b, hb]

private lemma mulVec_map_intCast_bijective (γ : GL (Fin 2) ℤ) :
    Function.Bijective (fun z : Fin 2 → ℤ ↦ γ.val.mulVec z) := by
  refine ⟨fun z₁ z₂ h ↦ ?_, fun w ↦ ⟨(↑γ⁻¹ : Matrix (Fin 2) (Fin 2) ℤ).mulVec w, ?_⟩⟩
  · dsimp only at h
    calc z₁ = ((↑γ⁻¹ : Matrix (Fin 2) (Fin 2) ℤ) * γ.val).mulVec z₁ := by
            rw [Units.inv_mul, Matrix.one_mulVec]
      _ = (↑γ⁻¹ : Matrix (Fin 2) (Fin 2) ℤ).mulVec (γ.val.mulVec z₂) := by
            rw [← Matrix.mulVec_mulVec, h]
      _ = z₂ := by rw [Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec]
  · dsimp only; rw [Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec]

private lemma exists_mulVec_mul_int_iff (A : Matrix (Fin 2) (Fin 2) ℝ) (γ : GL (Fin 2) ℤ)
    (v : Fin 2 → ℝ) :
    (∃ z : Fin 2 → ℤ, (A * (Int.castRingHom ℝ).mapMatrix γ.val).mulVec (fun i ↦ (z i : ℝ)) = v) ↔
      ∃ z : Fin 2 → ℤ, A.mulVec (fun i ↦ (z i : ℝ)) = v := by
  have hcast : ∀ z : Fin 2 → ℤ, (fun i ↦ ((γ.val.mulVec z i : ℤ) : ℝ)) =
      ((Int.castRingHom ℝ).mapMatrix γ.val).mulVec (fun i ↦ (z i : ℝ)) :=
    fun z ↦ by ext i; simp [Matrix.mulVec, dotProduct]
  refine ⟨by rintro ⟨z, rfl⟩; exact ⟨γ.val.mulVec z, by rw [hcast, Matrix.mulVec_mulVec]⟩,
    fun ⟨z, hz⟩ ↦ ?_⟩
  obtain ⟨w, hw⟩ := (mulVec_map_intCast_bijective γ).2 z; dsimp only at hw
  exact ⟨w, by rw [← Matrix.mulVec_mulVec, ← hcast, hw, hz]⟩

private lemma planarLatticeShape_congr {Λ₁ Λ₂ : Submodule ℤ (Fin 2 → ℝ)} [DiscreteTopology Λ₁]
    [IsZLattice ℝ Λ₁] [DiscreteTopology Λ₂] [IsZLattice ℝ Λ₂] (h : Λ₁ = Λ₂) :
    planarLatticeShape Λ₁ = planarLatticeShape Λ₂ := by subst h; congr

/-- **Homothety characterization of planar lattice shapes**: `planarLatticeShape Λ =
QuotientGroup.mk s` iff `s ℤ² = c • Λ` for some `c > 0`. -/
theorem planarLatticeShape_eq_mk_iff (Λ : Submodule ℤ (Fin 2 → ℝ)) [DiscreteTopology Λ]
    [IsZLattice ℝ Λ] (s : SL(2, ℝ)) :
    planarLatticeShape Λ = QuotientGroup.mk s ↔
      ∃ c : ℝ, 0 < c ∧ ∀ v : Fin 2 → ℝ,
        (∃ z : Fin 2 → ℤ, s.val.mulVec (fun i ↦ (z i : ℝ)) = v) ↔
          v ∈ c • (Λ : Set (Fin 2 → ℝ)) := by
  constructor
  · intro hshape
    let b := IsZLattice.basis Λ; let gPos := gl2OrientPos (basisToGL2 b)
    have hgPos : 0 < gPos.det.val := det_gl2OrientPos_pos _
    have hgPos_lat : ∀ u : Fin 2 → ℝ,
        (∃ z : Fin 2 → ℤ, (gPos : Matrix (Fin 2) (Fin 2) ℝ).mulVec (fun i ↦ (z i : ℝ)) = u) ↔
          u ∈ Λ := fun u ↦ by
      rw [mem_lattice_iff_exists_mulVec_basisToGL2 b]; dsimp only [gPos, gl2OrientPos]
      split_ifs with hpos; · rfl
      exact exists_mulVec_mul_int_iff (basisToGL2 b) flipGL2Int u
    rw [planarLatticeShape_def, gl2ToModularLattice_def, gl2ToSL2_eq_gl2PosToSL2_orient,
      QuotientGroup.eq] at hshape
    rcases (mem_specialLinearIntSubgroup_iff _).mp hshape with ⟨γ, hγ⟩
    have hs_eq : (s : Matrix (Fin 2) (Fin 2) ℝ) =
        (gl2PosToSL2 gPos hgPos : Matrix (Fin 2) (Fin 2) ℝ) *
          (Int.castRingHom ℝ).mapMatrix (γ.toGL : Matrix (Fin 2) (Fin 2) ℤ) :=
      congrArg (fun M : SL(2, ℝ) ↦ (M : Matrix (Fin 2) (Fin 2) ℝ))
        (eq_mul_of_inv_mul_eq hγ.symm)
    let c : ℝ := (Real.sqrt gPos.det.val)⁻¹
    have hc : 0 < c := inv_pos.mpr (Real.sqrt_pos.mpr hgPos)
    have hcoe_pos : (gl2PosToSL2 gPos hgPos : Matrix (Fin 2) (Fin 2) ℝ) =
        c • (gPos : Matrix (Fin 2) (Fin 2) ℝ) := gl2PosToSL2_def gPos hgPos
    refine ⟨c, hc, fun v ↦ ?_⟩
    rw [Set.mem_smul_set_iff_inv_smul_mem₀ hc.ne', SetLike.mem_coe, ← hgPos_lat]
    have hsl_range : (∃ z : Fin 2 → ℤ, s.val.mulVec (fun i ↦ (z i : ℝ)) = v) ↔
        ∃ z : Fin 2 → ℤ, (gl2PosToSL2 gPos hgPos : Matrix (Fin 2) (Fin 2) ℝ).mulVec
          (fun i ↦ (z i : ℝ)) = v := by
      rw [hs_eq]; exact exists_mulVec_mul_int_iff _ γ.toGL v
    rw [hsl_range]
    exact ⟨fun ⟨z, hz⟩ ↦ ⟨z, by rw [← hz, hcoe_pos, Matrix.smul_mulVec, inv_smul_smul₀ hc.ne']⟩,
      fun ⟨z, hz⟩ ↦ ⟨z, by rw [hcoe_pos, Matrix.smul_mulVec, hz, smul_inv_smul₀ hc.ne']⟩⟩
  · rintro ⟨c, hc, hΛ⟩
    let g : GL (Fin 2) ℝ := Units.mk0 c⁻¹ (inv_ne_zero hc.ne') • s.toGL
    have hEq : Λ = gl2Lattice g := by
      ext u; rw [mem_gl2Lattice_iff]
      have hg_coe : (g : Matrix (Fin 2) (Fin 2) ℝ) = c⁻¹ • s.val := rfl
      rw [hg_coe]; refine ⟨fun hu ↦ ?_, fun ⟨z, hz⟩ ↦ ?_⟩
      · obtain ⟨z, hz⟩ := (hΛ (c • u)).mpr ⟨u, hu, rfl⟩
        exact ⟨z, by rw [Matrix.smul_mulVec, hz, inv_smul_smul₀ hc.ne']⟩
      · have hcu : s.val.mulVec (fun i ↦ (z i : ℝ)) = c • u := by
          rw [← hz, Matrix.smul_mulVec, smul_inv_smul₀ hc.ne']
        have hmem := (hΛ (c • u)).mp ⟨z, hcu⟩
        rwa [Set.mem_smul_set_iff_inv_smul_mem₀ hc.ne', inv_smul_smul₀ hc.ne'] at hmem
    rw [planarLatticeShape_congr hEq, planarLatticeShape_gl2Lattice,
      gl2ToModularLattice_pos_smul (inv_pos.mpr hc), gl2ToModularLattice_toGL]
end PlanarLatticeShape

/-! ### 3. Projection to the modular curve $\mathrm{SL}(2, \mathbb{Z}) \backslash \mathbb{H}$ -/

section ModularCurve
/-- The modular curve quotient $\mathrm{SL}(2, \mathbb{Z}) \backslash \mathbb{H}$. -/
abbrev ModularCurveQuot : Type := MulAction.orbitRel.Quotient SL(2, ℤ) ℍ

/-- For every `g ∈ SL(2, ℝ)`, the squared norm `g₀₀² + g₁₀²` of the first column is positive. -/
theorem firstCol_sq_add_sq_pos (g : SL(2, ℝ)) : 0 < g.val 0 0 ^ 2 + g.val 1 0 ^ 2 := by
  by_contra hle; push Not at hle
  have h0 : g.val 0 0 = 0 := by nlinarith [sq_nonneg (g.val 0 0), sq_nonneg (g.val 1 0)]
  have h1 : g.val 1 0 = 0 := by nlinarith [sq_nonneg (g.val 0 0), sq_nonneg (g.val 1 0)]
  have hdet := g.fin_two_mul_sub_mul_eq_one
  change g.val 0 0 * g.val 1 1 - g.val 0 1 * g.val 1 0 =
      1 at hdet; rw [h0, h1] at hdet; norm_num at hdet

/-- Explicit complex-coordinate formula for `g⁻¹ • UpperHalfPlane.I` (`g ∈ SL(2, ℝ)`). -/
theorem coe_inv_smul_I (g : SL(2, ℝ)) :
    ((g⁻¹ • UpperHalfPlane.I : ℍ) : ℂ) =
      (-(g.val 0 0 * g.val 0 1 + g.val 1 0 * g.val 1 1) + Complex.I) / (g.val 0 0 ^ 2 +
          g.val 1 0 ^ 2) := by
  have hdenom_real : ((g.val 0 0 : ℂ) ^ 2 + (g.val 1 0 : ℂ) ^ 2) ≠ 0 := by
    exact_mod_cast (firstCol_sq_add_sq_pos g).ne'
  have hdenom : (-(g.val 1 0 : ℂ)) * Complex.I + (g.val 0 0 : ℂ) ≠ 0 := by
    simpa only [UpperHalfPlane.denom, UpperHalfPlane.coe_I, SpecialLinearGroup.coe_GL_coe_matrix,
      SpecialLinearGroup.inv_apply_one_zero, SpecialLinearGroup.inv_apply_one_one,
      Complex.ofReal_neg] using UpperHalfPlane.denom_ne_zero g⁻¹.toGL UpperHalfPlane.I
  have hdet : (g.val 0 0 : ℂ) * g.val 1 1 - g.val 0 1 * g.val 1 0 = 1 := by
    exact_mod_cast g.fin_two_mul_sub_mul_eq_one
  rw [UpperHalfPlane.coe_specialLinearGroup_apply]
  simp only [Algebra.algebraMap_self, RingHom.id_apply, SpecialLinearGroup.inv_apply_zero_zero,
    SpecialLinearGroup.inv_apply_zero_one, SpecialLinearGroup.inv_apply_one_zero,
    SpecialLinearGroup.inv_apply_one_one, UpperHalfPlane.coe_I, Complex.ofReal_neg]
  change ((g.val 1 1 : ℂ) * Complex.I + -(g.val 0 1 : ℂ)) /
      (-(g.val 1 0 : ℂ) * Complex.I + (g.val 0 0 : ℂ)) =
    (-((g.val 0 0 : ℂ) * g.val 0 1 + (g.val 1 0 : ℂ) * g.val 1 1) + Complex.I) /
      ((g.val 0 0 : ℂ) ^ 2 + (g.val 1 0 : ℂ) ^ 2)
  rw [div_eq_div_iff hdenom hdenom_real]
  calc ((g.val 1 1 : ℂ) * Complex.I + -(g.val 0 1 : ℂ)) * ((g.val 0 0 : ℂ) ^ 2 +
      (g.val 1 0 : ℂ) ^ 2)
    _ = (-((g.val 0 0 : ℂ) * g.val 0 1 + (g.val 1 0 : ℂ) * g.val 1 1) +
          ((g.val 0 0 : ℂ) * g.val 1 1 - (g.val 0 1 : ℂ) * g.val 1 0) * Complex.I) *
        (-(g.val 1 0 : ℂ) * Complex.I + (g.val 0 0 : ℂ)) := by ring_nf; rw [Complex.I_sq]; ring
    _ = (-((g.val 0 0 : ℂ) * g.val 0 1 + (g.val 1 0 : ℂ) * g.val 1 1) + Complex.I) *
        (-(g.val 1 0 : ℂ) * Complex.I + (g.val 0 0 : ℂ)) := by rw [hdet, one_mul]

private lemma coe_inv_smul_I_rect (g : SL(2, ℝ)) :
    ((g⁻¹ • UpperHalfPlane.I : ℍ) : ℂ) =
      Complex.ofReal (-(g.val 0 0 * g.val 0 1 + g.val 1 0 * g.val 1 1) / (g.val 0 0 ^ 2 +
          g.val 1 0 ^ 2)) +
        Complex.ofReal (1 / (g.val 0 0 ^ 2 + g.val 1 0 ^ 2)) * Complex.I := by
  rw [coe_inv_smul_I]; push_cast; ring

/-- Real part of `g⁻¹ • UpperHalfPlane.I` for `g ∈ SL(2, ℝ)`. -/
theorem re_inv_smul_I (g : SL(2, ℝ)) :
    (g⁻¹ • UpperHalfPlane.I).re =
      -(g.val 0 0 * g.val 0 1 + g.val 1 0 * g.val 1 1) / (g.val 0 0 ^ 2 + g.val 1 0 ^ 2) := by
  rw [← UpperHalfPlane.coe_re, coe_inv_smul_I_rect]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.ofReal_im,
    Complex.I_im, mul_zero]; ring

/-- Imaginary part of `g⁻¹ • UpperHalfPlane.I` for `g ∈ SL(2, ℝ)`. -/
theorem im_inv_smul_I (g : SL(2, ℝ)) :
    (g⁻¹ • UpperHalfPlane.I).im = 1 / (g.val 0 0 ^ 2 + g.val 1 0 ^ 2) := by
  rw [← UpperHalfPlane.coe_im, coe_inv_smul_I_rect]
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im,
    Complex.I_re, mul_one, mul_zero, add_zero, zero_add]

/-- Squared complex modulus of `g⁻¹ • UpperHalfPlane.I` for `g ∈ SL(2, ℝ)`. -/
theorem normSq_coe_inv_smul_I (g : SL(2, ℝ)) :
    Complex.normSq ((g⁻¹ • UpperHalfPlane.I : ℍ) : ℂ) =
      (g.val 0 1 ^ 2 + g.val 1 1 ^ 2) / (g.val 0 0 ^ 2 + g.val 1 0 ^ 2) := by
  have hpos : (g.val 0 0 ^ 2 + g.val 1 0 ^ 2) ≠ 0 := (firstCol_sq_add_sq_pos g).ne'
  have hdet : g.val 0 0 * g.val 1 1 - g.val 0 1 * g.val 1 0 = 1 := g.fin_two_mul_sub_mul_eq_one
  rw [Complex.normSq_apply, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im, re_inv_smul_I,
    im_inv_smul_I]
  have hlagrange : (g.val 0 0 * g.val 0 1 + g.val 1 0 * g.val 1 1) ^ 2 + 1 =
      (g.val 0 0 ^ 2 + g.val 1 0 ^ 2) * (g.val 0 1 ^ 2 + g.val 1 1 ^ 2) := by
    linear_combination (g.val 0 0 * g.val 1 1 - g.val 0 1 * g.val 1 0 + 1) * (-hdet)
  field_simp [hpos]; linarith

@[fun_prop] private lemma continuous_inv_smul_I :
    Continuous (fun g : SL(2, ℝ) ↦ g⁻¹ • UpperHalfPlane.I) := by
  rw [UpperHalfPlane.isEmbedding_coe.continuous_iff]
  have hentry (i j : Fin 2) : Continuous (fun g : SL(2, ℝ) ↦ g.val i j) :=
    (continuous_apply_apply i j).comp continuous_subtypeVal
  have hEq : ((↑) : ℍ → ℂ) ∘ (fun g : SL(2, ℝ) ↦ g⁻¹ • UpperHalfPlane.I) = fun g : SL(2, ℝ) ↦
      (Complex.ofReal (-(g.val 0 0 * g.val 0 1 + g.val 1 0 * g.val 1 1)) + Complex.I) /
        Complex.ofReal (g.val 0 0 ^ 2 + g.val 1 0 ^ 2) := by
    ext g; simpa [Complex.ofReal_neg] using coe_inv_smul_I g
  rw [hEq]
  refine Continuous.div ?_ ?_ (fun g ↦ by exact_mod_cast (firstCol_sq_add_sq_pos g).ne')
  · exact (Complex.continuous_ofReal.comp
      (((hentry 0 0).mul (hentry 0 1)).add ((hentry 1 0).mul (hentry 1 1))).neg).add
      continuous_const
  · exact Complex.continuous_ofReal.comp (((hentry 0 0).pow 2).add ((hentry 1 0).pow 2))

/-- Canonical projection `[·]_ℍ : SL(2, ℝ) / SL(2, ℤ) → SL(2, ℤ) \ ℍ` sending `g SL(2, ℤ)` to
the `SL(2, ℤ)`-orbit of `g⁻¹ • I`. -/
noncomputable def toModularCurve :
    (SL(2, ℝ) ⧸ specialLinearIntSubgroup 2) → ModularCurveQuot :=
  Quotient.lift (fun g : SL(2, ℝ) ↦ (Quotient.mk'' (g⁻¹ • UpperHalfPlane.I) : ModularCurveQuot))
    (fun g₁ g₂ hrel ↦ by
      rcases (mem_specialLinearIntSubgroup_iff _).mp (QuotientGroup.leftRel_apply.mp hrel) with
        ⟨γ, hγ⟩
      have hg₂ : g₂ = g₁ * Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ :=
        eq_mul_of_inv_mul_eq hγ.symm
      have hg₂_inv : g₂⁻¹ = (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ⁻¹) * g₁⁻¹ := by
        rw [hg₂, _root_.mul_inv_rev, map_inv]
      have hsmul : (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ⁻¹) •
          (g₁⁻¹ • UpperHalfPlane.I) = γ⁻¹ • (g₁⁻¹ • UpperHalfPlane.I) := rfl
      exact @Quotient.sound ℍ (MulAction.orbitRel SL(2, ℤ) ℍ) _ _
        ⟨γ, by dsimp only; rw [hg₂_inv, mul_smul, hsmul, smul_inv_smul]⟩)

/-- Evaluation of `toModularCurve` on `QuotientGroup.mk g`. -/
@[simp, grind =] theorem toModularCurve_mk (g : SL(2, ℝ)) :
    toModularCurve (QuotientGroup.mk g) = Quotient.mk'' (g⁻¹ • UpperHalfPlane.I) := by
  rw [toModularCurve]; rfl

/-- The modular curve projection `toModularCurve` is continuous. -/
@[fun_prop] theorem continuous_toModularCurve : Continuous toModularCurve := by
  rw [(QuotientGroup.isQuotientMap_mk _).continuous_iff,
    show toModularCurve ∘ QuotientGroup.mk =
      fun g : SL(2, ℝ) ↦ (Quotient.mk'' (g⁻¹ • UpperHalfPlane.I) : ModularCurveQuot) from
      funext toModularCurve_mk]
  exact continuous_quotient_mk'.comp continuous_inv_smul_I

/-- The modular curve projection `toModularCurve` is surjective. -/
theorem surjective_toModularCurve : Function.Surjective toModularCurve := fun q ↦
  Quotient.inductionOn q fun z ↦ ⟨QuotientGroup.mk (UpperHalfPlane.toSL2R z)⁻¹, by
    rw [toModularCurve_mk, inv_inv, UpperHalfPlane.toSL2R_smul_I]⟩
end ModularCurve

/-! ### 4. Margulis's horospherical–diagonal density criterion and sharpness -/

section BananaTrick
/-- Conjugating `sl2UpperHorocycle s` by `dilation t` scales `s` by `exp t`. -/
theorem dilation_conj_sl2UpperHorocycle (t s : ℝ) :
    Matrix.SpecialLinearGroup.dilation t * sl2UpperHorocycle s *
      (Matrix.SpecialLinearGroup.dilation t)⁻¹ =
        sl2UpperHorocycle (Real.exp t * s) := by
  ext i j; rw [Matrix.SpecialLinearGroup.dilation_inv]; fin_cases i <;> fin_cases j
  · simp [Matrix.SpecialLinearGroup.dilation_conj_apply_zero_zero]
  · simp [Matrix.SpecialLinearGroup.dilation_conj_apply_zero_one]
  · simp [Matrix.SpecialLinearGroup.dilation_conj_apply_one_zero]
  · simp [Matrix.SpecialLinearGroup.dilation_conj_apply_one_one]

private lemma coe_dilation_mul_unipotent_mul_int (t s : ℝ) (γ : SL(2, ℤ)) :
    ((Matrix.SpecialLinearGroup.dilation t * sl2UpperHorocycle s *
        Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ) : Matrix (Fin 2) (Fin 2) ℝ) =
      Matrix.of ![![Real.exp (t / 2) * ((γ.val 0 0 : ℝ) + s * (γ.val 1 0 : ℝ)),
                    Real.exp (t / 2) * ((γ.val 0 1 : ℝ) + s * (γ.val 1 1 : ℝ))],
                  ![Real.exp (-(t / 2)) * (γ.val 1 0 : ℝ),
                    Real.exp (-(t / 2)) * (γ.val 1 1 : ℝ)]] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, vecMul, dotProduct, left_distrib, mul_assoc]

private lemma exists_banana_approx {Ω : Set (SL(2, ℝ) ⧸ specialLinearIntSubgroup 2)}
    (hΩ_dil : ∀ t : ℝ, 0 < t → ∀ x ∈ Ω, Matrix.SpecialLinearGroup.dilation t • x ∈ Ω)
    (hΩ_horo : ∀ s ∈ Set.Icc (0 : ℝ) 1, QuotientGroup.mk (sl2UpperHorocycle s) ∈ Ω)
    (W : SL(2, ℝ)) (hC : W.val 1 0 ≠ 0) (n : ℕ) :
    ∃ M : SL(2, ℝ), (QuotientGroup.mk M : SL(2, ℝ) ⧸ specialLinearIntSubgroup 2) ∈ Ω ∧
      M.val 0 0 = W.val 0 0 ∧ M.val 1 0 = W.val 1 0 ∧
      |M.val 1 1 - W.val 1 1| ≤ |W.val 1 0| / ((n : ℝ) + 2) := by
  -- Step 1: choose a large prime `P` and signed denominator `q = ±P` with `q / C > 1`.
  set A := W.val 0 0; set C := W.val 1 0; set D := W.val 1 1
  have hCabs : 0 < |C| := abs_pos.mpr hC
  obtain ⟨P, hP_ge, hP_prime⟩ := Nat.exists_infinite_primes (max (Nat.ceil |C| + 2) (n + 2))
  have hP_gt_C : |C| < (P : ℝ) := by
    have h1 : |C| ≤ (Nat.ceil |C| : ℝ) := Nat.le_ceil |C|
    have h2 : (Nat.ceil |C| : ℝ) + 2 ≤ (P : ℝ) := by
      exact_mod_cast le_trans (le_max_left _ _) hP_ge
    linarith
  have hP_ge_n : (n : ℝ) + 2 ≤ (P : ℝ) := by exact_mod_cast le_trans (le_max_right _ _) hP_ge
  have hP_pos : (0 : ℝ) < (P : ℝ) := by linarith
  let q : ℤ := if 0 < C then (P : ℤ) else -(P : ℤ)
  have hq_div_C : (q : ℝ) / C = (P : ℝ) / |C| := by
    dsimp only [q]; split_ifs with hpos
    · rw [abs_of_pos hpos, Int.cast_natCast]
    · rw [abs_of_neg (lt_of_le_of_ne (not_lt.mp hpos) hC), Int.cast_neg, Int.cast_natCast,
        div_neg, neg_div]
  have hq_abs : |(q : ℝ)| = (P : ℝ) := by
    dsimp only [q]; split_ifs <;> simp [abs_of_nonneg hP_pos.le]
  have hq_ne : (q : ℝ) ≠ 0 := fun h0 ↦ by rw [h0, abs_zero] at hq_abs; linarith
  have hqC_gt_one : 1 < (q : ℝ) / C := by rw [hq_div_C, one_lt_div hCabs]; exact hP_gt_C
  -- Step 2: pick `k` within `1` of `q D / C` coprime to `q`, and solve Bézout `p₀ k - r₀ q = 1`.
  let k₀ : ℤ := ⌊(q : ℝ) * D / C⌋; let k : ℤ := if (P : ℤ) ∣ k₀ then k₀ + 1 else k₀
  have hP_not_dvd_k : ¬ ((P : ℤ) ∣ k) := by
    dsimp only [k]; split_ifs with hdvd
    · exact fun hdvd1 ↦ hP_prime.not_dvd_one
        (Int.natCast_dvd_natCast.mp (by simpa using dvd_sub hdvd1 hdvd))
    · exact hdvd
  have hgcd : Int.gcd k q = 1 := by
    have hq_natAbs : q.natAbs = P := by dsimp only [q]; split_ifs <;> simp
    rw [Int.gcd_def, hq_natAbs, Nat.gcd_comm]
    exact hP_prime.coprime_iff_not_dvd.mpr fun hd ↦ hP_not_dvd_k (Int.ofNat_dvd_left.mpr hd)
  let p₀ : ℤ := Int.gcdA k q; let r₀ : ℤ := -Int.gcdB k q
  have hbezout : p₀ * k - r₀ * q = 1 := by
    have h := Int.gcd_eq_gcd_ab k q; rw [hgcd, Nat.cast_one] at h; dsimp only [p₀, r₀]; linarith
  -- Step 3: set dilation time `t > 0`, fractional horocycle shift `s ∈ [0, 1]`, and `γ ∈ SL(2, ℤ)`.
  let t : ℝ := 2 * Real.log ((q : ℝ) / C)
  have ht_pos : 0 < t := mul_pos two_pos (Real.log_pos hqC_gt_one)
  have hexp_pos : Real.exp (t / 2) = (q : ℝ) / C := by
    rw [show t / 2 = Real.log ((q : ℝ) / C) by dsimp only [t]; ring,
      Real.exp_log (zero_lt_one.trans hqC_gt_one)]
  have hexp_neg : Real.exp (-(t / 2)) = C / (q : ℝ) := by rw [Real.exp_neg, hexp_pos, inv_div]
  let x : ℝ := (A * C / (q : ℝ) - (p₀ : ℝ)) / (q : ℝ)
  let m : ℤ := ⌊x⌋; let s : ℝ := Int.fract x
  have hs_mem : s ∈ Set.Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg x, (Int.fract_lt_one x).le⟩
  have hms : (m : ℝ) + s = x := Int.floor_add_fract x
  let p : ℤ := p₀ + m * q; let r : ℤ := r₀ + m * k
  let γ : SL(2, ℤ) := ⟨Matrix.of ![![p, r], ![q, k]], by
    simp only [Matrix.det_fin_two_of]; dsimp only [p, r]; linear_combination hbezout⟩
  -- Step 4: form `M = dilation t * sl2UpperHorocycle s * γ` and verify entry approximations.
  let M : SL(2, ℝ) := Matrix.SpecialLinearGroup.dilation t * sl2UpperHorocycle s *
    Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ
  have hM_mem : (QuotientGroup.mk M : SL(2, ℝ) ⧸ specialLinearIntSubgroup 2) ∈ Ω := by
    have hM_coset : (QuotientGroup.mk M : SL(2, ℝ) ⧸ specialLinearIntSubgroup 2) =
        Matrix.SpecialLinearGroup.dilation t • QuotientGroup.mk (sl2UpperHorocycle s) := by
      change QuotientGroup.mk _ =
        QuotientGroup.mk (Matrix.SpecialLinearGroup.dilation t * sl2UpperHorocycle s)
      rw [QuotientGroup.eq]; refine (mem_specialLinearIntSubgroup_iff _).mpr ⟨γ⁻¹, ?_⟩
      dsimp only [M]; rw [_root_.mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one, ← map_inv]
    rw [hM_coset]; exact hΩ_dil t ht_pos _ (hΩ_horo s hs_mem)
  have hM_coe : (M : Matrix (Fin 2) (Fin 2) ℝ) = _ := coe_dilation_mul_unipotent_mul_int t s γ
  have hM00 : M.val 0 0 = A := by
    rw [hM_coe]; simp only [γ, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, hexp_pos]
    have hp_cast : (p : ℝ) + s * (q : ℝ) = (p₀ : ℝ) + x * (q : ℝ) := by
      rw [← hms]; dsimp only [p]; push_cast; ring
    rw [hp_cast]; dsimp only [x]; field_simp [hq_ne, hC]; ring
  have hM10 : M.val 1 0 = C := by
    rw [hM_coe]; simp only [γ, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, hexp_neg]; field_simp [hq_ne]
  have hM11 : M.val 1 1 = (C / (q : ℝ)) * (k : ℝ) := by
    rw [hM_coe]; simp only [γ, Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      hexp_neg]
  have hk_err : |(k : ℝ) - (q : ℝ) * D / C| ≤ 1 := by
    have hfl_le : (k₀ : ℝ) ≤ (q : ℝ) * D / C := Int.floor_le _
    have hlt_fl : (q : ℝ) * D / C < (k₀ : ℝ) + 1 := Int.lt_floor_add_one _
    dsimp only [k]; split_ifs
    · rw [Int.cast_add, Int.cast_one, abs_le]; exact ⟨by linarith, by linarith⟩
    · rw [abs_le]; exact ⟨by linarith, by linarith⟩
  have hM11_bound : |M.val 1 1 - D| ≤ |C| / ((n : ℝ) + 2) := by
    have hdiff : M.val 1 1 - D = (C / (q : ℝ)) * ((k : ℝ) - (q : ℝ) * D / C) := by
      rw [hM11]; field_simp [hq_ne, hC]
    rw [hdiff, abs_mul, abs_div, hq_abs]
    calc (|C| / (P : ℝ)) * |(k : ℝ) - (q : ℝ) * D / C|
      _ ≤ (|C| / (P : ℝ)) * 1 := by gcongr
      _ = |C| / (P : ℝ) := mul_one _
      _ ≤ |C| / ((n : ℝ) + 2) := div_le_div_of_nonneg_left hCabs.le (by positivity) hP_ge_n
  exact ⟨M, hM_mem, hM00, hM10, hM11_bound⟩

/-- **Margulis's banana trick (closed-set rigidity)**: if `Ω ⊆ SL(2, ℝ) / SL(2, ℤ)` is closed,
invariant under forward diagonal dilations `dilation t` (`t > 0`), and contains the unit upper
horocycle segment `{sl2UpperHorocycle s | s ∈ [0, 1]}`, then `Ω = Set.univ`. -/
theorem eq_univ_of_isClosed_dilation_smul_of_unitInterval_horocycle
    {Ω : Set (SL(2, ℝ) ⧸ specialLinearIntSubgroup 2)} (hΩ_closed : IsClosed Ω)
    (hΩ_dil : ∀ t : ℝ, 0 < t → ∀ x ∈ Ω, Matrix.SpecialLinearGroup.dilation t • x ∈ Ω)
    (hΩ_horo : ∀ s ∈ Set.Icc (0 : ℝ) 1, QuotientGroup.mk (sl2UpperHorocycle s) ∈ Ω) :
    Ω = Set.univ := by
  -- Step 1: handle `W 1 0 ≠ 0` by passing to the limit of `exists_banana_approx`.
  have hmem_of_ne : ∀ W : SL(2, ℝ), W.val 1 0 ≠ 0 →
      (QuotientGroup.mk W : SL(2, ℝ) ⧸ specialLinearIntSubgroup 2) ∈ Ω := fun W hC ↦ by
    choose M hM_mem hM00 hM10 hM11_bound using exists_banana_approx hΩ_dil hΩ_horo W hC
    have hbound_zero : Tendsto (fun n : ℕ ↦ |W.val 1 0| / ((n : ℝ) + 2)) atTop (𝓝 0) := by
      have h2 := (tendsto_one_div_add_atTop_nhds_zero_nat.comp
        (tendsto_add_atTop_nat 1)).const_mul |W.val 1 0|
      rw [mul_zero] at h2
      exact h2.congr fun n ↦ by simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]; ring
    have h11 : Tendsto (fun n : ℕ ↦ (M n).val 1 1) atTop (𝓝 (W.val 1 1)) :=
      tendsto_sub_nhds_zero_iff.mp <| squeeze_zero_norm
        (fun n ↦ by simpa only [Real.norm_eq_abs] using hM11_bound n) hbound_zero
    have h00 : Tendsto (fun n : ℕ ↦ (M n).val 0 0) atTop (𝓝 (W.val 0 0)) :=
      tendsto_const_nhds.congr fun n ↦ (hM00 n).symm
    have h10 : Tendsto (fun n : ℕ ↦ (M n).val 1 0) atTop (𝓝 (W.val 1 0)) :=
      tendsto_const_nhds.congr fun n ↦ (hM10 n).symm
    have h01 : Tendsto (fun n : ℕ ↦ (M n).val 0 1) atTop (𝓝 (W.val 0 1)) := by
      have hWdet : W.val 0 0 * W.val 1 1 - W.val 0 1 * W.val 1 0 = 1 := W.fin_two_mul_sub_mul_eq_one
      rw [show W.val 0 1 = (W.val 0 0 * W.val 1 1 - 1) / W.val 1 0 by field_simp [hC]; linarith]
      refine (((h11.const_mul (W.val 0 0)).sub tendsto_const_nhds).div_const (W.val 1 0)).congr
        fun n ↦ ?_
      have hMdet : (M n).val 0 0 * (M n).val 1 1 - (M n).val 0 1 * (M n).val 1 0 = 1 :=
        (M n).fin_two_mul_sub_mul_eq_one
      rw [hM00 n, hM10 n] at hMdet; field_simp [hC]; linarith
    have hM_tendsto : Tendsto M atTop (𝓝 W) :=
      Matrix.SpecialLinearGroup.tendsto_iff_tendsto_apply.mpr
        (Fin.forall_fin_two.mpr ⟨Fin.forall_fin_two.mpr ⟨h00, h01⟩,
          Fin.forall_fin_two.mpr ⟨h10, h11⟩⟩)
    exact hΩ_closed.mem_of_tendsto ((QuotientGroup.continuous_mk.tendsto W).comp hM_tendsto)
      (Eventually.of_forall hM_mem)
  -- Step 2: deduce membership for `W 1 0 = 0` by small lower-triangular perturbation.
  ext x; simp only [mem_univ, iff_true]; refine Quotient.inductionOn x fun W ↦ ?_
  by_cases hC : W.val 1 0 ≠ 0
  · exact hmem_of_ne W hC
  · push Not at hC
    have hWdet : W.val 0 0 * W.val 1 1 - W.val 0 1 * W.val 1 0 = 1 := W.fin_two_mul_sub_mul_eq_one
    rw [hC, mul_zero, sub_zero] at hWdet
    have hD : W.val 1 1 ≠ 0 := right_ne_zero_of_mul_eq_one hWdet
    let L : ℕ → SL(2, ℝ) := fun n ↦
      ⟨Matrix.of ![![1, 0], ![1 / ((n : ℝ) + 1), 1]], by simp [Matrix.det_fin_two_of]⟩
    have hWL_ne : ∀ n : ℕ, (W * L n).val 1 0 ≠ 0 := fun n ↦ by
      have hentry : (W * L n).val 1 0 = W.val 1 1 / ((n : ℝ) + 1) := by
        change (W.val * (L n).val) 1 0 = _
        simp [L, Matrix.mul_apply, Fin.sum_univ_two, hC, div_eq_mul_inv]
      rw [hentry]; exact div_ne_zero hD (by positivity)
    have hL_tendsto : Tendsto L atTop (𝓝 1) :=
      Matrix.SpecialLinearGroup.tendsto_iff_tendsto_apply.mpr <|
        Fin.forall_fin_two.mpr ⟨Fin.forall_fin_two.mpr ⟨tendsto_const_nhds, tendsto_const_nhds⟩,
          Fin.forall_fin_two.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat, tendsto_const_nhds⟩⟩
    have hWL_tendsto : Tendsto (fun n ↦ W * L n) atTop (𝓝 W) := by
      simpa using tendsto_const_nhds.mul hL_tendsto
    exact hΩ_closed.mem_of_tendsto ((QuotientGroup.continuous_mk.tendsto W).comp hWL_tendsto)
      (Eventually.of_forall fun n ↦ hmem_of_ne (W * L n) (hWL_ne n))

/-- **Margulis's banana trick (`Dense` corollary)**: any subset `S ⊆ SL(2, ℝ) / SL(2, ℤ)` whose
closure is forward `dilation`-invariant and contains the unit upper horocycle segment is dense. -/
theorem dense_of_closure_dilation_smul_of_unitInterval_horocycle
    {S : Set (SL(2, ℝ) ⧸ specialLinearIntSubgroup 2)}
    (h_dil : ∀ t : ℝ, 0 < t → ∀ x ∈ closure S,
      Matrix.SpecialLinearGroup.dilation t • x ∈ closure S)
    (h_horo : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      QuotientGroup.mk (sl2UpperHorocycle s) ∈ closure S) : Dense S :=
  dense_iff_closure_eq.mpr <|
    eq_univ_of_isClosed_dilation_smul_of_unitInterval_horocycle isClosed_closure h_dil h_horo

/-- **Subset-level banana trick**: if `dilation t • x ∈ closure S` for all `t > 0` and `x ∈ S`
and `closure S` contains the unit upper horocycle segment, then `S` is dense. -/
theorem dense_of_dilation_smul_mem_closure_of_unitInterval_horocycle
    {S : Set (SL(2, ℝ) ⧸ specialLinearIntSubgroup 2)}
    (h_dil : ∀ t : ℝ, 0 < t → ∀ x ∈ S, Matrix.SpecialLinearGroup.dilation t • x ∈ closure S)
    (h_horo : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      QuotientGroup.mk (sl2UpperHorocycle s) ∈ closure S) : Dense S :=
  dense_of_closure_dilation_smul_of_unitInterval_horocycle
    (fun t ht _ hx ↦ closure_minimal (fun y hy ↦ h_dil t ht y hy)
      (isClosed_closure.preimage (continuous_const_smul _)) hx) h_horo

/-- **Sharpness witness (omitting diagonal invariance)**: the unit upper-horocycle segment
`{sl2UpperHorocycle s SL(2, ℤ) | s ∈ [0, 1]}` is nonempty, compact, and closed, misses
`QuotientGroup.mk (dilation 2)`, and hence is not dense. -/
theorem not_dense_image_unitInterval_sl2UpperHorocycle :
    ((fun s : ℝ ↦ (QuotientGroup.mk (sl2UpperHorocycle s) :
      SL(2, ℝ) ⧸ specialLinearIntSubgroup 2)) '' Set.Icc (0 : ℝ) 1).Nonempty ∧
    IsCompact ((fun s : ℝ ↦ (QuotientGroup.mk (sl2UpperHorocycle s) :
      SL(2, ℝ) ⧸ specialLinearIntSubgroup 2)) '' Set.Icc (0 : ℝ) 1) ∧
    IsClosed ((fun s : ℝ ↦ (QuotientGroup.mk (sl2UpperHorocycle s) :
      SL(2, ℝ) ⧸ specialLinearIntSubgroup 2)) '' Set.Icc (0 : ℝ) 1) ∧
    (QuotientGroup.mk (Matrix.SpecialLinearGroup.dilation 2) :
      SL(2, ℝ) ⧸ specialLinearIntSubgroup 2) ∉
      ((fun s : ℝ ↦ (QuotientGroup.mk (sl2UpperHorocycle s) :
        SL(2, ℝ) ⧸ specialLinearIntSubgroup 2)) '' Set.Icc (0 : ℝ) 1) ∧
    ¬ Dense ((fun s : ℝ ↦ (QuotientGroup.mk (sl2UpperHorocycle s) :
      SL(2, ℝ) ⧸ specialLinearIntSubgroup 2)) '' Set.Icc (0 : ℝ) 1) := by
  set K : Set (SL(2, ℝ) ⧸ specialLinearIntSubgroup 2) :=
    (fun s : ℝ ↦ (QuotientGroup.mk (sl2UpperHorocycle s) :
      SL(2, ℝ) ⧸ specialLinearIntSubgroup 2)) '' Set.Icc (0 : ℝ) 1
  have hK_ne : K.Nonempty := ⟨_, 0, left_mem_Icc.mpr zero_le_one, rfl⟩
  have hK_comp : IsCompact K :=
    isCompact_Icc.image (QuotientGroup.continuous_mk.comp continuous_sl2UpperHorocycle)
  have hK_closed : IsClosed K := hK_comp.isClosed
  have h2_not : (QuotientGroup.mk (Matrix.SpecialLinearGroup.dilation 2) :
      SL(2, ℝ) ⧸ specialLinearIntSubgroup 2) ∉ K := by
    rintro ⟨s, -, hs⟩
    rcases (mem_specialLinearIntSubgroup_iff _).mp (QuotientGroup.eq.mp hs) with ⟨γ, hγ⟩
    have h11 := congrArg (fun M : SL(2, ℝ) ↦ M.val 1 1) hγ
    simp only [sl2UpperHorocycle_inv, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply,
      Fin.sum_univ_two, sl2UpperHorocycle_apply, Fin.isValue, one_ne_zero, ↓reduceIte,
      false_and, Matrix.SpecialLinearGroup.coe_dilation, Matrix.SpecialLinearGroup.map_apply_coe,
      Matrix.map_apply, Int.coe_castRingHom,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      zero_mul, one_mul, zero_add] at h11
    rw [show (-(2 / 2 : ℝ)) = -1 by norm_num] at h11
    have hexp_pos : (0 : ℝ) < Real.exp (-1) := Real.exp_pos (-1)
    have hexp_lt : Real.exp (-1) < 1 := by
      simpa only [Real.exp_zero] using Real.exp_lt_exp.mpr (by norm_num : (-1 : ℝ) < 0)
    rw [← h11] at hexp_pos hexp_lt
    have hz_pos : (0 : ℤ) < γ.val 1 1 := (Int.cast_lt (R := ℝ)).mp (by simpa using hexp_pos)
    have hz_lt : γ.val 1 1 < 1 := (Int.cast_lt (R := ℝ)).mp (by simpa using hexp_lt)
    omega
  refine ⟨hK_ne, hK_comp, hK_closed, h2_not, fun hdense ↦ h2_not ?_⟩
  rw [← hK_closed.closure_eq, hdense.closure_eq]; exact mem_univ _

private lemma cat_eig_matrix {φ : ℝ} (hφ_sq : φ ^ 2 = φ + 1) :
    Matrix.of ![![(2 : ℝ), 1], ![1, 1]] * Matrix.of ![![φ, -1], ![1, φ]] =
      Matrix.of ![![φ, -1], ![1, φ]] * Matrix.of ![![φ ^ 2, 0], ![0, 2 - φ]] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  · linear_combination -(φ + 1) * hφ_sq
  · ring
  · linear_combination -hφ_sq
  · linear_combination hφ_sq

/-- **Sharpness witness (omitting the horocycle segment)**: there exists a nonempty, compact,
closed, globally `dilation`-invariant proper subset `Ω` (the periodic geodesic orbit of
`[[2, 1], [1, 1]] ∈ SL(2, ℤ)`) missing `1 · SL(2, ℤ)`. -/
theorem exists_isClosed_nonempty_dilation_invariant_ne_univ :
    ∃ Ω : Set (SL(2, ℝ) ⧸ specialLinearIntSubgroup 2),
      IsCompact Ω ∧ IsClosed Ω ∧ Ω.Nonempty ∧
        (∀ t : ℝ, ∀ x ∈ Ω, Matrix.SpecialLinearGroup.dilation t • x ∈ Ω) ∧
        (QuotientGroup.mk 1 : SL(2, ℝ) ⧸ specialLinearIntSubgroup 2) ∉ Ω ∧ Ω ≠ Set.univ := by
  -- Step 1: diagonalize `[[2, 1], [1, 1]] ∈ SL(2, ℤ)` over the golden-ratio eigenbasis `B`.
  let φ : ℝ := (1 + Real.sqrt 5) / 2
  have hsqrt5_gt : (2 : ℝ) < Real.sqrt 5 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hsqrt5_lt : Real.sqrt 5 < 3 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hφ_sq : φ ^ 2 = φ + 1 := by
    dsimp only [φ]; ring_nf; rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]; ring
  have hφ_sq_gt2 : (2 : ℝ) < φ ^ 2 := by rw [hφ_sq]; dsimp only [φ]; linarith
  have hφ_sq_lt3 : φ ^ 2 < 3 := by rw [hφ_sq]; dsimp only [φ]; linarith
  have hφ_sq_pos : 0 < φ ^ 2 := by linarith
  let B : GL (Fin 2) ℝ := Matrix.GeneralLinearGroup.mkOfDetNeZero (Matrix.of ![![φ, -1], ![1, φ]])
    (by rw [Matrix.det_fin_two_of]; nlinarith)
  let T : ℝ := 2 * Real.log (φ ^ 2)
  have hT_pos : 0 < T := mul_pos two_pos (Real.log_pos (by linarith))
  have hexp_pos : Real.exp (T / 2) = φ ^ 2 := by
    rw [show T / 2 = Real.log (φ ^ 2) by dsimp only [T]; ring, Real.exp_log hφ_sq_pos]
  have hφ_inv : (φ ^ 2)⁻¹ = 2 - φ :=
    inv_eq_of_mul_eq_one_right (by linear_combination -(φ - 1) * hφ_sq)
  have hexp_neg : Real.exp (-(T / 2)) = 2 - φ := by rw [Real.exp_neg, hexp_pos, hφ_inv]
  let catSL2 : SL(2, ℤ) := ⟨Matrix.of ![![2, 1], ![1, 1]], by simp [Matrix.det_fin_two_of]⟩
  let catGL : GL (Fin 2) ℤ := catSL2.toGL
  have heig : Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ) catGL * B =
      B * (Matrix.SpecialLinearGroup.dilation T).toGL := by
    apply Units.ext
    have h1 : (Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ) catGL : Matrix (Fin 2) (Fin 2) ℝ) =
        Matrix.of ![![(2 : ℝ), 1], ![1, 1]] := by
      ext i j; change ((Int.castRingHom ℝ).mapMatrix (Matrix.of ![![(2 : ℤ), 1], ![1, 1]])) i j = _
      fin_cases i <;> fin_cases j <;> simp
    have h2 : ((Matrix.SpecialLinearGroup.dilation T).toGL : Matrix (Fin 2) (Fin 2) ℝ) =
        Matrix.of ![![φ ^ 2, 0], ![0, 2 - φ]] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [hexp_pos, hexp_neg]
    change (Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ) catGL : Matrix (Fin 2) (Fin 2) ℝ) *
      (B : Matrix (Fin 2) (Fin 2) ℝ) = (B : Matrix (Fin 2) (Fin 2) ℝ) *
        ((Matrix.SpecialLinearGroup.dilation T).toGL : Matrix (Fin 2) (Fin 2) ℝ)
    rw [h1, h2]; exact cat_eig_matrix hφ_sq
  -- Step 2: deduce `T`-periodicity of `x₀ = gl2ToModularLattice B⁻¹` under `dilation`.
  have hBinv : (Matrix.SpecialLinearGroup.dilation T).toGL * B⁻¹ =
      B⁻¹ * Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ) catGL := by
    calc (Matrix.SpecialLinearGroup.dilation T).toGL * B⁻¹
      _ = B⁻¹ * (B * (Matrix.SpecialLinearGroup.dilation T).toGL) * B⁻¹ := by
          rw [← mul_assoc, inv_mul_cancel, one_mul]
      _ = B⁻¹ * Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ) catGL := by
          rw [← heig, mul_assoc, mul_inv_cancel_right]
  let x₀ : SL(2, ℝ) ⧸ specialLinearIntSubgroup 2 := gl2ToModularLattice B⁻¹
  have hx₀_T : Matrix.SpecialLinearGroup.dilation T • x₀ = x₀ := by
    have hd : 0 < (Matrix.SpecialLinearGroup.dilation T).toGL.det.val := by simp
    calc Matrix.SpecialLinearGroup.dilation T • x₀
      _ = gl2PosToSL2 (Matrix.SpecialLinearGroup.dilation T).toGL hd • gl2ToModularLattice B⁻¹ :=
          by rw [gl2PosToSL2_toGL]
      _ = gl2ToModularLattice ((Matrix.SpecialLinearGroup.dilation T).toGL * B⁻¹) :=
          (gl2ToModularLattice_pos_mul _ _ hd).symm
      _ = x₀ := by rw [hBinv, gl2ToModularLattice_mul_int]
  have hx₀_zpow : ∀ k : ℤ, Matrix.SpecialLinearGroup.dilation (k * T) • x₀ = x₀ := fun k ↦ by
    induction k using Int.induction_on with
    | zero => simp
    | succ n ih =>
        rw [show (((n : ℤ) + 1 : ℤ) : ℝ) * T = ((n : ℤ) : ℝ) * T + T by push_cast; ring,
          Matrix.SpecialLinearGroup.dilation_add, mul_smul, hx₀_T, ih]
    | pred n ih =>
        rw [show ((-(n : ℤ) - 1 : ℤ) : ℝ) * T = ((-(n : ℤ) : ℤ) : ℝ) * T + (-T) by push_cast; ring,
          Matrix.SpecialLinearGroup.dilation_add, mul_smul,
          ← Matrix.SpecialLinearGroup.dilation_inv]
        nth_rw 1 [← hx₀_T]; rw [inv_smul_smul, ih]
  -- Step 3: form the compact periodic orbit `Ω` over `[0, T]` and exclude `1 · SL(2, ℤ)`.
  let Ω : Set (SL(2, ℝ) ⧸ specialLinearIntSubgroup 2) :=
    (fun t : ℝ ↦ Matrix.SpecialLinearGroup.dilation t • x₀) '' Set.Icc 0 T
  have hcont_dil : Continuous Matrix.SpecialLinearGroup.dilation := by
    refine (IsInducing.subtypeVal
        (t := {A : Matrix (Fin 2) (Fin 2) ℝ | A.det = 1})).continuous_iff.mpr
      (continuous_pi fun i ↦ continuous_pi fun j ↦ ?_)
    change Continuous fun a : ℝ ↦
      (Matrix.SpecialLinearGroup.dilation a : Matrix (Fin 2) (Fin 2) ℝ) i j
    fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue,
      Matrix.SpecialLinearGroup.coe_dilation, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one] <;> fun_prop
  have hΩ_comp : IsCompact Ω :=
    isCompact_Icc.image (hcont_dil.smul (continuous_const : Continuous fun _ : ℝ ↦ x₀))
  have hΩ_closed : IsClosed Ω := hΩ_comp.isClosed
  have hΩ_inv : ∀ t : ℝ, ∀ x ∈ Ω, Matrix.SpecialLinearGroup.dilation t • x ∈ Ω := by
    rintro t _ ⟨u, -, rfl⟩
    let k : ℤ := ⌊(t + u) / T⌋; let r : ℝ := t + u - k * T
    have hr0 : 0 ≤ r := by
      have h1 := (le_div_iff₀ hT_pos).mp (Int.floor_le ((t + u) / T)); dsimp only [r]; linarith
    have hrT : r ≤ T := by
      have h1 := (div_lt_iff₀ hT_pos).mp (Int.lt_floor_add_one ((t + u) / T))
      dsimp only [r]; linarith
    refine ⟨r, ⟨hr0, hrT⟩, ?_⟩; dsimp only
    rw [← mul_smul, ← Matrix.SpecialLinearGroup.dilation_add,
      show t + u = r + k * T by dsimp only [r]; ring, Matrix.SpecialLinearGroup.dilation_add,
      mul_smul, hx₀_zpow]
  have h1_notMem : (QuotientGroup.mk 1 : SL(2, ℝ) ⧸ specialLinearIntSubgroup 2) ∉ Ω := by
    rintro ⟨t, -, ht⟩
    have hfix : Matrix.SpecialLinearGroup.dilation T •
        (QuotientGroup.mk 1 : SL(2, ℝ) ⧸ specialLinearIntSubgroup 2) = QuotientGroup.mk 1 := by
      rw [← ht, ← mul_smul, ← Matrix.SpecialLinearGroup.dilation_add, add_comm,
        Matrix.SpecialLinearGroup.dilation_add, mul_smul, hx₀_T]
    change QuotientGroup.mk (Matrix.SpecialLinearGroup.dilation T * 1) = QuotientGroup.mk 1 at hfix
    rw [mul_one] at hfix
    rcases (mem_specialLinearIntSubgroup_iff _).mp (QuotientGroup.eq.mp hfix) with ⟨γ, hγ⟩
    have hγ_inv : Matrix.SpecialLinearGroup.dilation T =
        Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ⁻¹ := by
      rw [map_inv]; exact inv_eq_iff_eq_inv.mp (by simpa using hγ.symm)
    have h00 := congrArg (fun M : SL(2, ℝ) ↦ M.val 0 0) hγ_inv
    simp only [Matrix.SpecialLinearGroup.coe_dilation, Matrix.SpecialLinearGroup.map_apply_coe,
      Matrix.map_apply, Int.coe_castRingHom,
      Matrix.of_apply, Matrix.cons_val_zero, hexp_pos] at h00
    rw [h00] at hφ_sq_gt2 hφ_sq_lt3
    have hz_gt : (2 : ℤ) < (γ⁻¹).val 0 0 := (Int.cast_lt (R := ℝ)).mp (by simpa using hφ_sq_gt2)
    have hz_lt : (γ⁻¹).val 0 0 < 3 := (Int.cast_lt (R := ℝ)).mp (by simpa using hφ_sq_lt3)
    omega
  exact ⟨Ω, hΩ_comp, hΩ_closed, ⟨x₀, 0, ⟨le_rfl, hT_pos.le⟩, by simp⟩, hΩ_inv, h1_notMem,
    fun huniv ↦ h1_notMem (huniv ▸ mem_univ _)⟩
end BananaTrick

end Dynamics
