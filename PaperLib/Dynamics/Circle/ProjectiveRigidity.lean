/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.Circle.ProjectiveLine

import Mathlib.Analysis.Real.Cardinality
import Mathlib.Topology.Order.Monotone

/-!
# Rigidity of Projective Circle Actions of `PSL(2, ℝ)` (Matsumoto's Theorem)

This module proves the Bruhat decomposition and maximality of the upper-triangular Borel
subgroup in $\mathrm{PSL}(2, \mathbb{R})$, the existence of a global Borel-fixed point for any
circle action of $\mathrm{PSL}(2, \mathbb{R})$, and Matsumoto's conjugacy rigidity theorem for
nontrivial actions $\rho : \mathrm{PSL}(2, \mathbb{R}) \to \mathrm{Homeo}(\mathbb{S}^1)$ on
`UnitAddCircle` ($\mathbb{S}^1 = \mathbb{R}/\mathbb{Z}$). All results are proved unconditionally
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `Matrix.ProjectiveSpecialLinearGroup.borelSubgroup`: the Borel subgroup of `PSL(2, ℝ)`,
  defined as the stabilizer of `∞ : OnePoint ℝ`.
- `Matrix.ProjectiveSpecialLinearGroup.diagExpSL2`,
  `Matrix.ProjectiveSpecialLinearGroup.diagExpHom`: the hyperbolic diagonal one-parameter
  subgroup `diag(exp t, exp (-t))` in `SL(2, ℝ)` and `PSL(2, ℝ)`.
- `Matrix.ProjectiveSpecialLinearGroup.weylInvolution`: the quarter-turn Weyl involution
  `rotation (π / 2)` in `PSL(2, ℝ)`.

## Main results

- `Matrix.ProjectiveSpecialLinearGroup.borelSubgroup_def`,
  `Matrix.ProjectiveSpecialLinearGroup.mem_borelSubgroup_iff`,
  `Matrix.ProjectiveSpecialLinearGroup.diagExpHom_mem_borelSubgroup`,
  `Matrix.ProjectiveSpecialLinearGroup.diagExpHom_smul_coe`,
  `Matrix.ProjectiveSpecialLinearGroup.diagExpHom_conj_upperRightHom`,
  `Matrix.ProjectiveSpecialLinearGroup.weylInvolution_ne_one`,
  `Matrix.ProjectiveSpecialLinearGroup.weylInvolution_sq`,
  `Matrix.ProjectiveSpecialLinearGroup.weylInvolution_conj_diagExpHom`,
  `Matrix.ProjectiveSpecialLinearGroup.weylInvolution_smul_infty`,
  `Matrix.ProjectiveSpecialLinearGroup.weylInvolution_smul_zero`: algebraic and projective-line
  identities for the Borel subgroup, hyperbolic diagonal subgroup, and Weyl involution.
- `Matrix.ProjectiveSpecialLinearGroup.mem_borelSubgroup_iff_exists_diag_mul_upperRight`,
  `Matrix.ProjectiveSpecialLinearGroup.bruhat_factorization`,
  `Matrix.ProjectiveSpecialLinearGroup.borelSubgroup_maximal`: Borel factorization, Bruhat
  decomposition, and maximality of `borelSubgroup` in `PSL(2, ℝ)`.
- `Matrix.ProjectiveSpecialLinearGroup.isOrientationPreserving_of_hom`,
  `Matrix.ProjectiveSpecialLinearGroup.exists_borel_fixedPt`,
  `PaperLib.Matrix.ProjectiveSpecialLinearGroup.stabilizer_eq_borel_of_nontrivial`,
  `Matrix.ProjectiveSpecialLinearGroup.exists_conj_circleActionHom`,
  `Matrix.ProjectiveSpecialLinearGroup.exists_conj_circleActionHom_witness`: automatic
  orientation preservation, global Borel fixed point, exact Borel stabilizer characterization,
  Matsumoto's circle-action conjugacy rigidity theorem, and a concrete non-identity conjugate
  witness.

## References

- Shigenori Matsumoto, *Some remarks on foliated $S^1$ bundles*, Invent. Math. **90** (1987),
  343–358, doi:10.1007/bf01388709.
- Étienne Ghys, *Groups acting on the circle*, Enseign. Math. **47** (2001), 329–407,
  doi:10.5169/seals-65441.
- Andrés Navas, *Groups of Circle Diffeomorphisms*, University of Chicago Press, 2011,
  ISBN 978-0-226-56950-5, doi:10.7208/chicago/9780226569505.001.0001.
- Danny Calegari, *Foliations and the Geometry of 3-Manifolds*, Oxford University Press, 2007,
  ISBN 978-0-19-857008-0, doi:10.1093/oso/9780198570080.001.0001.
- Anatole Katok and Boris Hasselblatt, *Introduction to the Modern Theory of Dynamical Systems*,
  Cambridge University Press, 1995, ISBN 978-0-521-34187-5, doi:10.1017/cbo9780511809187.
* Shengkui Ye, Yanxin Zhao, *The group of quasi-isometries of the real line cannot act
  effectively on the line*, arXiv:2202.04911 (2022) (source licensed under CC BY 4.0).

## Tags

PSL(2, R), Borel subgroup, Bruhat decomposition, Matsumoto rigidity, circle homeomorphism
-/

public section

open Filter Function Matrix Set
open scoped MatrixGroups OnePoint Topology

namespace Matrix.ProjectiveSpecialLinearGroup

section BorelAndRigidity

/-- The Borel subgroup of `PSL(2, ℝ)`, defined as the stabilizer of `∞ : OnePoint ℝ`. -/
@[expose] noncomputable def borelSubgroup : Subgroup PSL(2, ℝ) :=
  MulAction.stabilizer PSL(2, ℝ) (∞ : OnePoint ℝ)

/-- Definitional unfolding of `borelSubgroup`. -/
theorem borelSubgroup_def :
    borelSubgroup = MulAction.stabilizer PSL(2, ℝ) (∞ : OnePoint ℝ) := rfl

/-- Membership characterization for `borelSubgroup`. -/
@[simp, grind =] theorem mem_borelSubgroup_iff {q : PSL(2, ℝ)} :
    q ∈ borelSubgroup ↔ q • (∞ : OnePoint ℝ) = ∞ := Iff.rfl

/-- Diagonal `SL(2, ℝ)` matrix `diag(exp x, exp (-x))`. -/
@[expose] noncomputable def diagExpSL2 (x : ℝ) : SL(2, ℝ) :=
  ⟨!![Real.exp x, 0; 0, Real.exp (-x)], by
    rw [Matrix.det_fin_two_of]; simp [← Real.exp_add]⟩

/-- Hyperbolic diagonal one-parameter subgroup `diag(exp t, exp (-t))` in `PSL(2, ℝ)`. -/
@[expose] noncomputable def diagExpHom : Multiplicative ℝ →* PSL(2, ℝ) where
  toFun t := (diagExpSL2 (Multiplicative.toAdd t) : PSL(2, ℝ))
  map_one' := by
    change (diagExpSL2 0 : PSL(2, ℝ)) = 1
    have h1 : diagExpSL2 0 = (1 : SL(2, ℝ)) := by
      apply Subtype.ext; ext i j
      fin_cases i <;> fin_cases j <;> simp [diagExpSL2]
    rw [h1, QuotientGroup.mk_one]
  map_mul' t₁ t₂ := by
    change (diagExpSL2 (Multiplicative.toAdd (t₁ * t₂)) : PSL(2, ℝ)) =
      (diagExpSL2 (Multiplicative.toAdd t₁) : PSL(2, ℝ)) *
      (diagExpSL2 (Multiplicative.toAdd t₂) : PSL(2, ℝ))
    rw [← QuotientGroup.mk_mul]
    congr 1
    apply Subtype.ext
    change (diagExpSL2 (Multiplicative.toAdd (t₁ * t₂)) : Matrix (Fin 2) (Fin 2) ℝ) =
      (diagExpSL2 (Multiplicative.toAdd t₁) : Matrix (Fin 2) (Fin 2) ℝ) *
      (diagExpSL2 (Multiplicative.toAdd t₂) : Matrix (Fin 2) (Fin 2) ℝ)
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [diagExpSL2, Matrix.mul_apply, Fin.sum_univ_two, ← Real.exp_add]
    ring

private lemma inv_diagExpHom (t : ℝ) :
    (diagExpHom (Multiplicative.ofAdd t))⁻¹ = diagExpHom (Multiplicative.ofAdd (-t)) := by
  rw [← map_inv]; rfl

/-- `diagExpHom t` fixes `∞ : OnePoint ℝ`. -/
theorem diagExpHom_mem_borelSubgroup (t : Multiplicative ℝ) :
    diagExpHom t ∈ borelSubgroup := by
  rw [mem_borelSubgroup_iff]
  change (diagExpSL2 (Multiplicative.toAdd t) : PSL(2, ℝ)) • (∞ : OnePoint ℝ) = ∞
  rw [OnePoint.pslMk_smul, OnePoint.smul_infty_eq_self_iff]
  rfl

/-- Action of `diagExpHom (ofAdd t)` on finite points `x : ℝ`. -/
theorem diagExpHom_smul_coe (t x : ℝ) :
    diagExpHom (Multiplicative.ofAdd t) • (x : OnePoint ℝ) =
      ((Real.exp (2 * t) * x : ℝ) : OnePoint ℝ) := by
  change (diagExpSL2 t : PSL(2, ℝ)) • (x : OnePoint ℝ) = _
  rw [OnePoint.pslMk_smul, OnePoint.smul_some_eq_ite]
  have hden : ((diagExpSL2 t : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 1 0 * x +
      ((diagExpSL2 t : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 1 1 = Real.exp (-t) := by
    change (diagExpSL2 t : Matrix (Fin 2) (Fin 2) ℝ) 1 0 * x +
      (diagExpSL2 t : Matrix (Fin 2) (Fin 2) ℝ) 1 1 = _
    simp [diagExpSL2]
  have hnum : ((diagExpSL2 t : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 0 0 * x +
      ((diagExpSL2 t : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 0 1 = Real.exp t * x := by
    change (diagExpSL2 t : Matrix (Fin 2) (Fin 2) ℝ) 0 0 * x +
      (diagExpSL2 t : Matrix (Fin 2) (Fin 2) ℝ) 0 1 = _
    simp [diagExpSL2]
  rw [hden, hnum]
  simp only [Real.exp_ne_zero, ↓reduceIte]
  congr 1
  rw [Real.exp_neg, div_inv_eq_mul, show 2 * t = t + t by ring, Real.exp_add]
  ring

/-- Conjugation of `upperRightHom x` by `diagExpHom (ofAdd t)` rescales `x` by `exp (2 * t)`. -/
theorem diagExpHom_conj_upperRightHom (t x : ℝ) :
    diagExpHom (Multiplicative.ofAdd t) * upperRightHom x *
        (diagExpHom (Multiplicative.ofAdd t))⁻¹ =
      upperRightHom (Real.exp (2 * t) * x) := by
  have h := mk_mul_upperRightHom_mul_inv (diagExpSL2 t) rfl x
  change diagExpHom (Multiplicative.ofAdd t) * upperRightHom x *
      (diagExpHom (Multiplicative.ofAdd t))⁻¹ =
    upperRightHom (Real.exp t ^ 2 * x) at h
  rw [h, ← Real.exp_natCast_mul]
  congr 2

private lemma upperRightHom_mul_diagExpHom (t s : ℝ) :
    upperRightHom s * diagExpHom (Multiplicative.ofAdd t) =
      diagExpHom (Multiplicative.ofAdd t) * upperRightHom (Real.exp (-(2 * t)) * s) := by
  have h := diagExpHom_conj_upperRightHom t (Real.exp (-(2 * t)) * s)
  rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at h
  calc upperRightHom s * diagExpHom (Multiplicative.ofAdd t)
    _ = (diagExpHom (Multiplicative.ofAdd t) * upperRightHom (Real.exp (-(2 * t)) * s) *
          (diagExpHom (Multiplicative.ofAdd t))⁻¹) * diagExpHom (Multiplicative.ofAdd t) := by
        rw [h]
    _ = diagExpHom (Multiplicative.ofAdd t) * upperRightHom (Real.exp (-(2 * t)) * s) := by
        group

/-- The quarter-turn involution `w = rotation (π / 2)` in `PSL(2, ℝ)`. -/
@[expose] noncomputable def weylInvolution : PSL(2, ℝ) :=
  (Matrix.SpecialLinearGroup.rotation (Real.pi / 2) : PSL(2, ℝ))

/-- `weylInvolution` is nontrivial. -/
theorem weylInvolution_ne_one : weylInvolution ≠ 1 := by
  intro h
  have hmk : (Matrix.SpecialLinearGroup.rotation (Real.pi / 2) : PSL(2, ℝ)) =
      ((1 : SL(2, ℝ)) : PSL(2, ℝ)) := h
  rw [mk_eq_mk_iff] at hmk
  have h00 : (Matrix.SpecialLinearGroup.rotation (Real.pi / 2) :
      Matrix (Fin 2) (Fin 2) ℝ) 0 0 = 0 := by
    simp [Matrix.SpecialLinearGroup.coe_rotation, Real.cos_pi_div_two]
  rcases hmk with hpos | hneg
  · have h0 := congr_arg (fun M : SL(2, ℝ) ↦ (M : Matrix (Fin 2) (Fin 2) ℝ) 0 0) hpos
    rw [h00] at h0; simp at h0
  · have h0 := congr_arg (fun M : SL(2, ℝ) ↦ (M : Matrix (Fin 2) (Fin 2) ℝ) 0 0) hneg
    rw [Matrix.SpecialLinearGroup.coe_neg, Matrix.neg_apply, h00] at h0; simp at h0

/-- `weylInvolution ^ 2 = 1`. -/
theorem weylInvolution_sq : weylInvolution ^ 2 = 1 := by
  rw [weylInvolution, sq, ← QuotientGroup.mk_mul]
  have hneg : Matrix.SpecialLinearGroup.rotation (Real.pi / 2) *
      Matrix.SpecialLinearGroup.rotation (Real.pi / 2) = (-1 : SL(2, ℝ)) := by
    apply Subtype.ext
    change (Matrix.SpecialLinearGroup.rotation (Real.pi / 2) : Matrix (Fin 2) (Fin 2) ℝ) *
      (Matrix.SpecialLinearGroup.rotation (Real.pi / 2) : Matrix (Fin 2) (Fin 2) ℝ) =
      ((-1 : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ)
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.SpecialLinearGroup.coe_rotation, Matrix.mul_apply, Fin.sum_univ_two,
        Real.cos_pi_div_two, Real.sin_pi_div_two]
  rw [hneg, mk_neg, QuotientGroup.mk_one]

/-- `weylInvolution` conjugates `diagExpHom (ofAdd t)` to its inverse. -/
theorem weylInvolution_conj_diagExpHom (t : ℝ) :
    weylInvolution * diagExpHom (Multiplicative.ofAdd t) * weylInvolution⁻¹ =
      (diagExpHom (Multiplicative.ofAdd t))⁻¹ := by
  have hwinv : weylInvolution⁻¹ = weylInvolution := by
    apply inv_eq_of_mul_eq_one_right
    simpa [sq] using weylInvolution_sq
  rw [hwinv, inv_diagExpHom]
  change ((Matrix.SpecialLinearGroup.rotation (Real.pi / 2) : PSL(2, ℝ)) *
      (diagExpSL2 t : PSL(2, ℝ)) *
      (Matrix.SpecialLinearGroup.rotation (Real.pi / 2) : PSL(2, ℝ))) =
    (diagExpSL2 (-t) : PSL(2, ℝ))
  rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, mk_eq_mk_iff]
  right
  apply Subtype.ext
  change (diagExpSL2 (-t) : Matrix (Fin 2) (Fin 2) ℝ) =
    -((Matrix.SpecialLinearGroup.rotation (Real.pi / 2) : Matrix (Fin 2) (Fin 2) ℝ) *
      (diagExpSL2 t : Matrix (Fin 2) (Fin 2) ℝ) *
      (Matrix.SpecialLinearGroup.rotation (Real.pi / 2) : Matrix (Fin 2) (Fin 2) ℝ))
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [diagExpSL2, Matrix.SpecialLinearGroup.coe_rotation,
      Real.cos_pi_div_two, Real.sin_pi_div_two]

/-- `weylInvolution` sends `∞` to `0` and `0` to `∞`. -/
theorem weylInvolution_smul_infty :
    weylInvolution • (∞ : OnePoint ℝ) = ((0 : ℝ) : OnePoint ℝ) := by
  rw [weylInvolution, OnePoint.pslMk_smul, OnePoint.smul_infty_eq_ite]
  simp [Matrix.SpecialLinearGroup.coe_rotation, Real.cos_pi_div_two, Real.sin_pi_div_two]

/-- `weylInvolution` sends `0` to `∞`. -/
theorem weylInvolution_smul_zero :
    weylInvolution • ((0 : ℝ) : OnePoint ℝ) = (∞ : OnePoint ℝ) := by
  rw [← weylInvolution_smul_infty, ← mul_smul, ← sq, weylInvolution_sq, one_smul]

/-- Every element of `borelSubgroup` factors as `diagExpHom (ofAdd t) * upperRightHom s`. -/
theorem mem_borelSubgroup_iff_exists_diag_mul_upperRight (q : PSL(2, ℝ)) :
    q ∈ borelSubgroup ↔
      ∃ t s : ℝ, q = diagExpHom (Multiplicative.ofAdd t) * upperRightHom s := by
  constructor
  · intro hq
    obtain ⟨A, rfl⟩ := QuotientGroup.mk_surjective q
    have h10 : (A : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = 0 :=
      (mk_smul_infty_eq_infty_iff A).mp hq
    have hdet := A.prop
    rw [Matrix.det_fin_two, h10, mul_zero, sub_zero] at hdet
    have ha0 : (A : Matrix (Fin 2) (Fin 2) ℝ) 0 0 ≠ 0 := left_ne_zero_of_mul_eq_one hdet
    -- Replace `A` by `-A` if needed so `A 0 0 > 0`.
    have hex : ∃ B : SL(2, ℝ), (B : PSL(2, ℝ)) = (A : PSL(2, ℝ)) ∧
        0 < (B : Matrix (Fin 2) (Fin 2) ℝ) 0 0 ∧ (B : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = 0 := by
      rcases lt_or_gt_of_ne ha0 with hlt | hgt
      · refine ⟨-A, mk_neg A, ?_, ?_⟩
        · simp [Matrix.SpecialLinearGroup.coe_neg]; linarith
        · simp [Matrix.SpecialLinearGroup.coe_neg, h10]
      · exact ⟨A, rfl, hgt, h10⟩
    obtain ⟨B, hBA, hB00, hB10⟩ := hex
    rw [← hBA]
    have hBdet := B.prop
    rw [Matrix.det_fin_two, hB10, mul_zero, sub_zero] at hBdet
    have hB11 : (B : Matrix (Fin 2) (Fin 2) ℝ) 1 1 = ((B : Matrix (Fin 2) (Fin 2) ℝ) 0 0)⁻¹ :=
      eq_inv_of_mul_eq_one_right hBdet
    refine ⟨Real.log ((B : Matrix (Fin 2) (Fin 2) ℝ) 0 0),
      ((B : Matrix (Fin 2) (Fin 2) ℝ) 0 0)⁻¹ * (B : Matrix (Fin 2) (Fin 2) ℝ) 0 1, ?_⟩
    rw [upperRightHom_apply]
    change (B : PSL(2, ℝ)) =
      (diagExpSL2 (Real.log ((B : Matrix (Fin 2) (Fin 2) ℝ) 0 0)) : PSL(2, ℝ)) * _
    rw [← QuotientGroup.mk_mul]
    congr 1
    apply Subtype.ext
    change (B : Matrix (Fin 2) (Fin 2) ℝ) =
      (diagExpSL2 (Real.log ((B : Matrix (Fin 2) (Fin 2) ℝ) 0 0)) : Matrix (Fin 2) (Fin 2) ℝ) *
      (Matrix.SpecialLinearGroup.transvection (by decide : (0 : Fin 2) ≠ 1)
        (((B : Matrix (Fin 2) (Fin 2) ℝ) 0 0)⁻¹ * (B : Matrix (Fin 2) (Fin 2) ℝ) 0 1) :
        Matrix (Fin 2) (Fin 2) ℝ)
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [diagExpSL2, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.SpecialLinearGroup.transvection_coe, Real.exp_log hB00, Real.exp_neg,
        hB10, hB11, mul_inv_cancel_left₀ hB00.ne']
  · rintro ⟨t, s, rfl⟩
    exact borelSubgroup.mul_mem (diagExpHom_mem_borelSubgroup _)
      (upperRightHom_smul_infty s)

/-- Bruhat cell factorization: every element `q ∉ borelSubgroup` lies in
`borelSubgroup * weylInvolution * borelSubgroup`. -/
theorem bruhat_factorization {q : PSL(2, ℝ)} (hq : q ∉ borelSubgroup) :
    ∃ x y t : ℝ,
      q = upperRightHom x * diagExpHom (Multiplicative.ofAdd t) *
        weylInvolution * upperRightHom y := by
  have hne : q • (∞ : OnePoint ℝ) ≠ ∞ := hq
  obtain ⟨x, hx⟩ := OnePoint.ne_infty_iff_exists.mp hne
  let q₁ : PSL(2, ℝ) := upperRightHom (-x) * q
  have hq₁_inf : q₁ • (∞ : OnePoint ℝ) = ((0 : ℝ) : OnePoint ℝ) := by
    rw [mul_smul, ← hx, upperRightHom_smul_coe]; simp
  have hq₁_inv_ne : q₁⁻¹ • (∞ : OnePoint ℝ) ≠ ∞ := by
    intro h
    have hact := congr_arg (fun ξ : OnePoint ℝ ↦ q₁ • ξ) h
    rw [smul_inv_smul, hq₁_inf] at hact
    exact (OnePoint.coe_ne_infty 0) hact.symm
  obtain ⟨y, hy⟩ := OnePoint.ne_infty_iff_exists.mp hq₁_inv_ne
  let q₂ : PSL(2, ℝ) := q₁ * upperRightHom y
  have hq₂_inf : q₂ • (∞ : OnePoint ℝ) = ((0 : ℝ) : OnePoint ℝ) := by
    rw [mul_smul, upperRightHom_smul_infty, hq₁_inf]
  have hq₂_zero : q₂ • ((0 : ℝ) : OnePoint ℝ) = (∞ : OnePoint ℝ) := by
    rw [mul_smul, upperRightHom_smul_coe, zero_add, hy, smul_inv_smul]
  -- `d := q₂ * weylInvolution⁻¹` fixes both `∞` and `0`, hence equals `diagExpHom (ofAdd t)`.
  let d : PSL(2, ℝ) := q₂ * weylInvolution⁻¹
  have hd_inf : d • (∞ : OnePoint ℝ) = ∞ := by
    rw [mul_smul]
    have hwinv : weylInvolution⁻¹ • (∞ : OnePoint ℝ) = ((0 : ℝ) : OnePoint ℝ) :=
      (eq_inv_smul_iff.mpr weylInvolution_smul_zero).symm
    rw [hwinv, hq₂_zero]
  have hd_zero : d • ((0 : ℝ) : OnePoint ℝ) = ((0 : ℝ) : OnePoint ℝ) := by
    rw [mul_smul]
    have hwinv : weylInvolution⁻¹ • ((0 : ℝ) : OnePoint ℝ) = (∞ : OnePoint ℝ) :=
      (eq_inv_smul_iff.mpr weylInvolution_smul_infty).symm
    rw [hwinv, hq₂_inf]
  obtain ⟨t, s, hd_eq⟩ := (mem_borelSubgroup_iff_exists_diag_mul_upperRight d).mp hd_inf
  have hs0 : s = 0 := by
    rw [hd_eq, mul_smul, upperRightHom_smul_coe, zero_add, diagExpHom_smul_coe] at hd_zero
    exact (mul_eq_zero.mp (OnePoint.coe_eq_coe.mp hd_zero)).resolve_left (Real.exp_ne_zero _)
  rw [hs0, AddChar.map_zero_eq_one, mul_one] at hd_eq
  refine ⟨x, -y, t, ?_⟩
  have hq₂_eq : q₂ = diagExpHom (Multiplicative.ofAdd t) * weylInvolution := by
    rw [← hd_eq]; dsimp only [d]; group
  have hq_eq : q = upperRightHom x * q₂ * upperRightHom (-y) := by
    dsimp only [q₂, q₁]
    have hux : upperRightHom x * upperRightHom (-x) = 1 := by
      rw [← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]
    have huy : upperRightHom y * upperRightHom (-y) = 1 := by
      rw [← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]
    calc q = (upperRightHom x * upperRightHom (-x)) * q *
          (upperRightHom y * upperRightHom (-y)) := by
          rw [hux, huy, one_mul, mul_one]
      _ = upperRightHom x * (upperRightHom (-x) * q * upperRightHom y) * upperRightHom (-y) := by
          group
  rw [hq_eq, hq₂_eq]
  group

/-- The Borel subgroup `borelSubgroup` is a maximal proper subgroup of `PSL(2, ℝ)`. -/
theorem borelSubgroup_maximal {H : Subgroup PSL(2, ℝ)} (hBH : borelSubgroup ≤ H)
    (hstrict : borelSubgroup ≠ H) : H = ⊤ := by
  have hex : ∃ q ∈ H, q ∉ borelSubgroup := by
    by_contra hall
    push Not at hall
    exact hstrict (le_antisymm hBH hall)
  obtain ⟨q₀, hq₀H, hq₀B⟩ := hex
  obtain ⟨x₀, y₀, t₀, hq₀_eq⟩ := bruhat_factorization hq₀B
  have hwH : weylInvolution ∈ H := by
    have hx₀ : upperRightHom x₀ ∈ H := hBH (upperRightHom_smul_infty x₀)
    have hy₀ : upperRightHom y₀ ∈ H := hBH (upperRightHom_smul_infty y₀)
    have ht₀ : diagExpHom (Multiplicative.ofAdd t₀) ∈ H := hBH (diagExpHom_mem_borelSubgroup _)
    have hprod : (diagExpHom (Multiplicative.ofAdd t₀))⁻¹ * (upperRightHom x₀)⁻¹ * q₀ *
        (upperRightHom y₀)⁻¹ ∈ H :=
      H.mul_mem (H.mul_mem (H.mul_mem (H.inv_mem ht₀) (H.inv_mem hx₀)) hq₀H) (H.inv_mem hy₀)
    rw [hq₀_eq] at hprod
    simpa [mul_assoc] using hprod
  rw [eq_top_iff]
  intro q _
  by_cases hqB : q ∈ borelSubgroup
  · exact hBH hqB
  · obtain ⟨x, y, t, rfl⟩ := bruhat_factorization hqB
    exact H.mul_mem (H.mul_mem (H.mul_mem (hBH (upperRightHom_smul_infty x))
      (hBH (diagExpHom_mem_borelSubgroup _))) hwH) (hBH (upperRightHom_smul_infty y))

/-- Every homomorphism `ρ : PSL(2, ℝ) →* (UnitAddCircle ≃ₜ UnitAddCircle)` lands inside the
orientation-preserving circle homeomorphisms. -/
theorem isOrientationPreserving_of_hom (ρ : PSL(2, ℝ) →* (UnitAddCircle ≃ₜ UnitAddCircle))
    (q : PSL(2, ℝ)) :
    Dynamics.IsOrientationPreservingCircleHomeo (ρ q) := by
  -- Define the orientation-sign homomorphism `(UnitAddCircle ≃ₜ UnitAddCircle) →* ℤˣ`.
  classical
  let sgn : (UnitAddCircle ≃ₜ UnitAddCircle) →* ℤˣ :=
    { toFun := fun f ↦ if Dynamics.HasDegPosOneLift f then (1 : ℤˣ) else (-1 : ℤˣ)
      map_one' := by
        have h1 : Dynamics.HasDegPosOneLift (1 : UnitAddCircle ≃ₜ UnitAddCircle) :=
          Dynamics.hasDegPosOneLift_refl
        simp only [h1, ↓reduceIte]
      map_mul' := fun f g ↦ by
        rcases Dynamics.hasDegPosOneLift_or_hasDegNegOneLift f with hf | hf <;>
        rcases Dynamics.hasDegPosOneLift_or_hasDegNegOneLift g with hg | hg
        · have hfg : Dynamics.HasDegPosOneLift (f * g) :=
            Dynamics.hasDegPosOneLift_trans hg hf
          simp only [hfg, hf, hg, ↓reduceIte, mul_one]
        · have hng : ¬ Dynamics.HasDegPosOneLift g := fun h ↦
            Dynamics.not_hasDegPosOneLift_and_hasDegNegOneLift g ⟨h, hg⟩
          have hfg : ¬ Dynamics.HasDegPosOneLift (f * g) := by
            intro h
            have h1 : Dynamics.HasDegPosOneLift (f⁻¹ * (f * g)) :=
              Dynamics.hasDegPosOneLift_trans h (Dynamics.hasDegPosOneLift_symm hf)
            rw [inv_mul_cancel_left] at h1
            exact hng h1
          simp only [hfg, hf, hng, ↓reduceIte, one_mul]
        · have hnf : ¬ Dynamics.HasDegPosOneLift f := fun h ↦
            Dynamics.not_hasDegPosOneLift_and_hasDegNegOneLift f ⟨h, hf⟩
          have hfg : ¬ Dynamics.HasDegPosOneLift (f * g) := by
            intro h
            have h1 : Dynamics.HasDegPosOneLift ((f * g) * g⁻¹) :=
              Dynamics.hasDegPosOneLift_trans (Dynamics.hasDegPosOneLift_symm hg) h
            rw [mul_inv_cancel_right] at h1
            exact hnf h1
          simp only [hfg, hnf, hg, ↓reduceIte, mul_one]
        · have hnf : ¬ Dynamics.HasDegPosOneLift f := fun h ↦
            Dynamics.not_hasDegPosOneLift_and_hasDegNegOneLift f ⟨h, hf⟩
          have hng : ¬ Dynamics.HasDegPosOneLift g := fun h ↦
            Dynamics.not_hasDegPosOneLift_and_hasDegNegOneLift g ⟨h, hg⟩
          -- Composition of two degree-(-1) circle homeomorphisms has degree (+1).
          rcases hf with ⟨F, hLF, hsaF, hperF⟩
          rcases hg with ⟨G, hLG, hsaG, hperG⟩
          have hfg : Dynamics.HasDegPosOneLift (f * g) := by
            refine ⟨G.trans F, ⟨(G.trans F).continuous, fun x ↦ ?_⟩,
              fun _ _ hxy ↦ hsaF (hsaG hxy), fun x ↦ ?_⟩
            · change ((F (G x) : ℝ) : UnitAddCircle) = f (g (x : UnitAddCircle))
              rw [← hLG.semiconj x, ← hLF.semiconj (G x)]
            · change F (G (x + 1)) = F (G x) + 1
              rw [hperG]
              have hstep := hperF (G x - 1)
              rw [sub_add_cancel] at hstep
              linarith
          simp only [hfg, hnf, hng, ↓reduceIte, mul_neg_one, neg_neg] }
  have : IsSimpleGroup PSL(2, ℝ) := Dynamics.UniversalCoverPSL2.isSimpleGroup_psl2Real
  have hsgn_eq : sgn.comp ρ = 1 := by
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (sgn.comp ρ).ker with hbot | htop
    · exfalso
      have hinj : Injective (sgn.comp ρ) := (MonoidHom.ker_eq_bot_iff _).mp hbot
      have hne_psl : upperRightHom (1 : ℝ) * weylInvolution ≠
          weylInvolution * upperRightHom (1 : ℝ) := by
        intro heq
        have hact := congr_arg (fun x : PSL(2, ℝ) ↦ x • (∞ : OnePoint ℝ)) heq
        rw [mul_smul, weylInvolution_smul_infty, upperRightHom_smul_coe,
          mul_smul, upperRightHom_smul_infty, weylInvolution_smul_infty] at hact
        have h10 : (0 : ℝ) + 1 = 0 := OnePoint.coe_eq_coe.mp hact
        linarith
      exact hne_psl (hinj (by rw [map_mul, map_mul, mul_comm]))
    · apply MonoidHom.ext; intro x
      exact MonoidHom.mem_ker.mp (htop ▸ Subgroup.mem_top x)
  have h1 : sgn (ρ q) = 1 := congr_arg (fun φ : PSL(2, ℝ) →* ℤˣ ↦ φ q) hsgn_eq
  have hpos : Dynamics.HasDegPosOneLift (ρ q) := by
    dsimp only [sgn, MonoidHom.coe_mk, OneHom.coe_mk] at h1
    split_ifs at h1 with hp
    · exact hp
    · exact absurd h1 (by decide)
  exact (Dynamics.hasDegPosOneLift_iff_isOrientationPreservingCircleHomeo (ρ q)).mp hpos

private lemma coe_int_unitAddCircle (k : ℤ) : ((k : ℝ) : UnitAddCircle) = 0 := by
  rw [QuotientAddGroup.eq_zero_iff]
  exact ⟨k, by simp⟩

private lemma coe_fract_out (z : UnitAddCircle) :
    ((Int.fract (Quotient.out z) : ℝ) : UnitAddCircle) = z := by
  have hout : ((Quotient.out z : ℝ) : UnitAddCircle) = z := QuotientAddGroup.out_eq' z
  rw [Int.fract, QuotientAddGroup.mk_sub, coe_int_unitAddCircle, sub_zero, hout]

private lemma fract_out_pos_of_ne_zero {z : UnitAddCircle} (hz : z ≠ 0) :
    0 < Int.fract (Quotient.out z) := by
  rcases eq_or_lt_of_le (Int.fract_nonneg (Quotient.out z)) with h0 | hpos
  · exfalso
    apply hz
    rw [← coe_fract_out z, ← h0]
    rfl
  · exact hpos

private lemma unitTranslationNumber_sq (F : Units CircleDeg1Lift) :
    CircleDeg1Lift.unitTranslationNumber (F ^ 2) =
      2 * CircleDeg1Lift.unitTranslationNumber F := by
  simpa using CircleDeg1Lift.isHomogeneousQuasimorphism_translationNumber.2 F 2

/-- Every element of `borelSubgroup` has a fixed point under any homomorphism
`ρ : PSL(2, ℝ) →* (UnitAddCircle ≃ₜ UnitAddCircle)`, and in fact the whole Borel subgroup
admits a global common fixed point. -/
theorem exists_borel_fixedPt (ρ : PSL(2, ℝ) →* (UnitAddCircle ≃ₜ UnitAddCircle)) :
    ∃ p₀ : UnitAddCircle, ∀ b ∈ borelSubgroup, ρ b p₀ = p₀ := by
  have horient : ∀ q : PSL(2, ℝ), Dynamics.IsOrientationPreservingCircleHomeo (ρ q) :=
    isOrientationPreserving_of_hom ρ
  -- Step 1: Every `upperRightHom s` has a fixed point under `ρ`.
  have hfix_N : ∀ s : ℝ, ∃ p : UnitAddCircle, ρ (upperRightHom s) p = p := by
    intro s
    obtain ⟨U, hU⟩ := (CircleDeg1Lift.mem_range_toUnitAddCircleHomeo_iff _).mpr
      (horient (upperRightHom s))
    obtain ⟨D, hD⟩ := (CircleDeg1Lift.mem_range_toUnitAddCircleHomeo_iff _).mpr
      (horient (diagExpHom (Multiplicative.ofAdd (Real.log 2 / 2))))
    have hconj : diagExpHom (Multiplicative.ofAdd (Real.log 2 / 2)) * upperRightHom s *
        (diagExpHom (Multiplicative.ofAdd (Real.log 2 / 2)))⁻¹ = upperRightHom s ^ 2 := by
      rw [diagExpHom_conj_upperRightHom, show 2 * (Real.log 2 / 2) = Real.log 2 by ring,
        Real.exp_log (by norm_num : (0 : ℝ) < 2), sq, ← AddChar.map_add_eq_mul, two_mul]
    have hker : (D * U * D⁻¹) * (U ^ 2)⁻¹ ∈ CircleDeg1Lift.toUnitAddCircleHomeo.ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, map_mul, map_mul, map_inv, map_pow, hD, hU,
        ← map_inv, ← map_mul, ← map_mul, ← map_pow, hconj, mul_inv_cancel]
    rw [CircleDeg1Lift.ker_toUnitAddCircleHomeo_eq_range_intShiftHom] at hker
    obtain ⟨m, hm⟩ := hker
    have heq : D * U * D⁻¹ = U ^ 2 * CircleDeg1Lift.intShiftHom m := by
      calc D * U * D⁻¹ = ((D * U * D⁻¹) * (U ^ 2)⁻¹) * U ^ 2 := by group
        _ = CircleDeg1Lift.intShiftHom m * U ^ 2 := by rw [hm]
        _ = U ^ 2 * CircleDeg1Lift.intShiftHom m :=
            (Subgroup.mem_center_iff.mp (CircleDeg1Lift.intShiftHom_mem_center m) (U ^ 2)).symm
    have htau_lhs : CircleDeg1Lift.unitTranslationNumber (D * U * D⁻¹) =
        CircleDeg1Lift.unitTranslationNumber U := by
      rw [CircleDeg1Lift.unitTranslationNumber_apply, Units.val_mul, Units.val_mul,
        CircleDeg1Lift.translationNumber_conj_eq D (U : CircleDeg1Lift)]
      rfl
    have htau_rhs : CircleDeg1Lift.unitTranslationNumber (U ^ 2 * CircleDeg1Lift.intShiftHom m) =
        2 * CircleDeg1Lift.unitTranslationNumber U + ((Multiplicative.toAdd m : ℤ) : ℝ) := by
      rw [Dynamics.unitTranslationNumber_mul_intShiftHom, unitTranslationNumber_sq]
    rw [heq, htau_rhs] at htau_lhs
    have htau_int : CircleDeg1Lift.unitTranslationNumber U = (-(Multiplicative.toAdd m) : ℤ) := by
      push_cast; linarith
    obtain ⟨x, hx⟩ := (CircleDeg1Lift.unitTranslationNumber_eq_int_iff U _).mp htau_int
    refine ⟨(x : UnitAddCircle), ?_⟩
    rw [← hU, CircleDeg1Lift.toUnitAddCircleHomeo_coe, hx, QuotientAddGroup.mk_add,
      coe_int_unitAddCircle, add_zero]
  -- Step 2: Every `diagExpHom (ofAdd t)` has a fixed point under `ρ`.
  have hfix_A : ∀ t : ℝ, ∃ p : UnitAddCircle,
      ρ (diagExpHom (Multiplicative.ofAdd t)) p = p := by
    intro t
    obtain ⟨D, hD⟩ := (CircleDeg1Lift.mem_range_toUnitAddCircleHomeo_iff _).mpr
      (horient (diagExpHom (Multiplicative.ofAdd (t / 2))))
    obtain ⟨W, hW⟩ := (CircleDeg1Lift.mem_range_toUnitAddCircleHomeo_iff _).mpr
      (horient weylInvolution)
    have hconj := weylInvolution_conj_diagExpHom (t / 2)
    have hker : (W * D * W⁻¹) * D ∈ CircleDeg1Lift.toUnitAddCircleHomeo.ker := by
      rw [MonoidHom.mem_ker, map_mul, map_mul, map_mul, map_inv, hW, hD,
        ← map_inv, ← map_mul, ← map_mul, hconj, map_inv, inv_mul_cancel]
    rw [CircleDeg1Lift.ker_toUnitAddCircleHomeo_eq_range_intShiftHom] at hker
    obtain ⟨m, hm⟩ := hker
    have heq : W * D * W⁻¹ = D⁻¹ * CircleDeg1Lift.intShiftHom m := by
      calc W * D * W⁻¹ = ((W * D * W⁻¹) * D) * D⁻¹ := by group
        _ = CircleDeg1Lift.intShiftHom m * D⁻¹ := by rw [hm]
        _ = D⁻¹ * CircleDeg1Lift.intShiftHom m :=
            (Subgroup.mem_center_iff.mp (CircleDeg1Lift.intShiftHom_mem_center m) D⁻¹).symm
    have htau_lhs : CircleDeg1Lift.unitTranslationNumber (W * D * W⁻¹) =
        CircleDeg1Lift.unitTranslationNumber D := by
      rw [CircleDeg1Lift.unitTranslationNumber_apply, Units.val_mul, Units.val_mul,
        CircleDeg1Lift.translationNumber_conj_eq W (D : CircleDeg1Lift)]
      rfl
    have htau_rhs : CircleDeg1Lift.unitTranslationNumber (D⁻¹ * CircleDeg1Lift.intShiftHom m) =
        -CircleDeg1Lift.unitTranslationNumber D + ((Multiplicative.toAdd m : ℤ) : ℝ) := by
      rw [Dynamics.unitTranslationNumber_mul_intShiftHom,
        CircleDeg1Lift.unitTranslationNumber_apply, CircleDeg1Lift.translationNumber_units_inv,
        ← CircleDeg1Lift.unitTranslationNumber_apply]
    rw [heq, htau_rhs] at htau_lhs
    have htau_sq : CircleDeg1Lift.unitTranslationNumber (D ^ 2) =
        ((Multiplicative.toAdd m : ℤ) : ℝ) := by
      rw [unitTranslationNumber_sq]; linarith
    obtain ⟨x, hx⟩ := (CircleDeg1Lift.unitTranslationNumber_eq_int_iff (D ^ 2) _).mp htau_sq
    have hD2 : CircleDeg1Lift.toUnitAddCircleHomeo (D ^ 2) =
        ρ (diagExpHom (Multiplicative.ofAdd t)) := by
      rw [map_pow, hD, ← map_pow, ← map_pow]
      congr 2
      exact Multiplicative.toAdd.injective (by simp; ring)
    refine ⟨(x : UnitAddCircle), ?_⟩
    rw [← hD2, CircleDeg1Lift.toUnitAddCircleHomeo_coe, hx, QuotientAddGroup.mk_add,
      coe_int_unitAddCircle, add_zero]
  -- Step 3: Common fixed point set `K_N = ⋂ s, Fix(ρ (upperRightHom s))` is nonempty and closed.
  let K_N : Set UnitAddCircle := {z : UnitAddCircle | ∀ s : ℝ, ρ (upperRightHom s) z = z}
  have hKN_closed : IsClosed K_N := by
    have heq : K_N = ⋂ s : ℝ, {z : UnitAddCircle | ρ (upperRightHom s) z = z} := by
      ext z; simp [K_N]
    rw [heq]
    exact isClosed_iInter fun s ↦ isClosed_eq (ρ (upperRightHom s)).continuous continuous_id
  have hKN_ne : K_N.Nonempty := by
    obtain ⟨p, _, hp⟩ := Dynamics.exists_common_fixedPt_of_comm_of_exists_fixedPt
      (f := fun s : ℝ ↦ ρ (upperRightHom s))
      (fun s ↦ horient (upperRightHom s))
      hfix_N
      (fun s₁ s₂ ↦ by
        rw [← ρ.map_mul, ← ρ.map_mul]
        congr 1
        rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul, add_comm])
      (K := Set.univ) ⟨0, trivial⟩ isClosed_univ (fun _ _ _ ↦ ⟨trivial, trivial⟩)
    exact ⟨p, hp⟩
  -- Step 4: `A = {diagExpHom (ofAdd t)}` preserves `K_N`, so `A` has a common fixed point in `K_N`.
  have hKN_inv_dir : ∀ t : ℝ, ∀ z ∈ K_N, ρ (diagExpHom (Multiplicative.ofAdd t)) z ∈ K_N := by
    intro t z hz s
    have hact := congr_arg (fun h : UnitAddCircle ≃ₜ UnitAddCircle ↦ h z)
      (congr_arg ρ (upperRightHom_mul_diagExpHom t s))
    rw [map_mul, map_mul] at hact
    change ρ (upperRightHom s) (ρ (diagExpHom (Multiplicative.ofAdd t)) z) =
      ρ (diagExpHom (Multiplicative.ofAdd t))
        (ρ (upperRightHom (Real.exp (-(2 * t)) * s)) z) at hact
    rw [hact, hz]
  have hKN_inv : ∀ t : ℝ, ∀ z ∈ K_N,
      ρ (diagExpHom (Multiplicative.ofAdd t)) z ∈ K_N ∧
      (ρ (diagExpHom (Multiplicative.ofAdd t))).symm z ∈ K_N := by
    intro t z hz
    refine ⟨hKN_inv_dir t z hz, ?_⟩
    have hsymm : (ρ (diagExpHom (Multiplicative.ofAdd t))).symm =
        ρ (diagExpHom (Multiplicative.ofAdd (-t))) := by
      change (ρ (diagExpHom (Multiplicative.ofAdd t)))⁻¹ = _
      rw [← map_inv, inv_diagExpHom]
    rw [hsymm]
    exact hKN_inv_dir (-t) z hz
  obtain ⟨p₀, hp₀_N, hp₀_A⟩ := Dynamics.exists_common_fixedPt_of_comm_of_exists_fixedPt
    (f := fun t : ℝ ↦ ρ (diagExpHom (Multiplicative.ofAdd t)))
    (fun t ↦ horient (diagExpHom (Multiplicative.ofAdd t)))
    hfix_A
    (fun t₁ t₂ ↦ by
      rw [← ρ.map_mul, ← ρ.map_mul]
      congr 1
      rw [← diagExpHom.map_mul, ← diagExpHom.map_mul]
      congr 1
      exact mul_comm _ _)
    hKN_ne hKN_closed hKN_inv
  refine ⟨p₀, fun b hb ↦ ?_⟩
  obtain ⟨t, s, rfl⟩ := (mem_borelSubgroup_iff_exists_diag_mul_upperRight b).mp hb
  rw [map_mul]
  change ρ (diagExpHom (Multiplicative.ofAdd t)) (ρ (upperRightHom s) p₀) = p₀
  rw [hp₀_N s, hp₀_A t]

end BorelAndRigidity

end Matrix.ProjectiveSpecialLinearGroup

section

open Matrix.ProjectiveSpecialLinearGroup

namespace PaperLib.Matrix.ProjectiveSpecialLinearGroup

/-- For a nontrivial homomorphism `ρ : PSL(2, ℝ) →* (UnitAddCircle ≃ₜ UnitAddCircle)`, the
stabilizer of any `borelSubgroup`-fixed point `p₀` is exactly `borelSubgroup`. -/
theorem stabilizer_eq_borel_of_nontrivial
    {ρ : PSL(2, ℝ) →* (UnitAddCircle ≃ₜ UnitAddCircle)} (hρ : ρ ≠ 1)
    {p₀ : UnitAddCircle} (hfix : ∀ b ∈ borelSubgroup, ρ b p₀ = p₀) :
    ∀ q : PSL(2, ℝ), ρ q p₀ = p₀ ↔ q ∈ borelSubgroup := by
  let S : Subgroup PSL(2, ℝ) :=
    { carrier := {q : PSL(2, ℝ) | ρ q p₀ = p₀}
      one_mem' := by simp
      mul_mem' := fun {a b} ha hb ↦ by
        change ρ (a * b) p₀ = p₀
        rw [map_mul]; change ρ a (ρ b p₀) = p₀; rw [hb, ha]
      inv_mem' := fun {a} ha ↦ by
        change ρ a⁻¹ p₀ = p₀
        rw [map_inv]
        exact (ρ a).injective
          (by change ρ a ((ρ a).symm p₀) = ρ a p₀; rw [Homeomorph.apply_symm_apply, ha]) }
  have hBS : borelSubgroup ≤ S := hfix
  by_cases heq : borelSubgroup = S
  · intro q; change q ∈ S ↔ q ∈ borelSubgroup; rw [heq]
  · exfalso
    have htop : S = ⊤ := borelSubgroup_maximal hBS heq
    -- Then `ρ weylInvolution` is an orientation-preserving circle homeo fixing `p₀` with
    -- square `1`, hence `1`, contradicting injectivity of `ρ`.
    have hw_fix : ρ weylInvolution p₀ = p₀ := by
      change weylInvolution ∈ S; rw [htop]; trivial
    have horient := isOrientationPreserving_of_hom ρ weylInvolution
    obtain ⟨W, ⟨hW, hWtau⟩, _⟩ :=
      Dynamics.existsUnique_lift_zero_translationNumber horient ⟨p₀, hw_fix⟩
    have hW2_ker : W ^ 2 ∈ CircleDeg1Lift.toUnitAddCircleHomeo.ker := by
      rw [MonoidHom.mem_ker, map_pow, hW, ← map_pow, weylInvolution_sq, map_one]
    rw [CircleDeg1Lift.ker_toUnitAddCircleHomeo_eq_range_intShiftHom] at hW2_ker
    obtain ⟨m, hm⟩ := hW2_ker
    have htau2 : CircleDeg1Lift.unitTranslationNumber (W ^ 2) = 0 := by
      rw [unitTranslationNumber_sq, hWtau, mul_zero]
    rw [← hm, show CircleDeg1Lift.unitTranslationNumber (CircleDeg1Lift.intShiftHom m) =
        ((Multiplicative.toAdd m : ℤ) : ℝ) by
        simpa using
          CircleDeg1Lift.unitTranslationNumber_intShiftHom (Multiplicative.toAdd m)] at htau2
    have hm0 : Multiplicative.toAdd m = 0 := by exact_mod_cast htau2
    have hW2_one : W ^ 2 = 1 := by
      rw [← hm, show m = 1 from Multiplicative.toAdd.injective hm0, map_one]
    have hW_one : W = 1 := by
      apply Units.ext; ext x
      have hstrict : StrictMono (W : CircleDeg1Lift) :=
        Monotone.strictMono_of_injective (fun _ _ h ↦ (W : CircleDeg1Lift).mono h)
          (CircleDeg1Lift.isUnit_iff_bijective.mp W.isUnit).1
      have h2x : (W : CircleDeg1Lift) ((W : CircleDeg1Lift) x) = x := by
        have hx2 := congr_arg (fun u : Units CircleDeg1Lift ↦ (u : CircleDeg1Lift) x) hW2_one
        simpa [sq, Units.val_mul, CircleDeg1Lift.mul_apply] using hx2
      rcases lt_trichotomy ((W : CircleDeg1Lift) x) x with hlt | hEq | hgt
      · exfalso; linarith [hstrict hlt]
      · exact hEq
      · exfalso; linarith [hstrict hgt]
    have hρw : ρ weylInvolution = 1 := by rw [← hW, hW_one, map_one]
    have : IsSimpleGroup PSL(2, ℝ) := Dynamics.UniversalCoverPSL2.isSimpleGroup_psl2Real
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal ρ.ker with hbot | htop_ker
    · have hinj : Injective ρ := (MonoidHom.ker_eq_bot_iff ρ).mp hbot
      exact weylInvolution_ne_one (hinj (by rw [hρw, map_one]))
    · apply hρ
      apply MonoidHom.ext; intro q
      exact MonoidHom.mem_ker.mp (htop_ker ▸ Subgroup.mem_top q)

end PaperLib.Matrix.ProjectiveSpecialLinearGroup

end

namespace Matrix.ProjectiveSpecialLinearGroup

section BorelAndRigidity

private lemma exists_lift_fixing_zero_of_fix {f : UnitAddCircle ≃ₜ UnitAddCircle}
    (hf : Dynamics.IsOrientationPreservingCircleHomeo f) (hfix : f 0 = 0) :
    ∃ F : Units CircleDeg1Lift,
      CircleDeg1Lift.toUnitAddCircleHomeo F = f ∧ (F : CircleDeg1Lift) 0 = 0 ∧
      StrictMono (F : CircleDeg1Lift) ∧
      ∀ t ∈ Ioo (0 : ℝ) 1, (F : CircleDeg1Lift) t ∈ Ioo (0 : ℝ) 1 := by
  obtain ⟨F, ⟨hF, hFtau⟩, _⟩ := Dynamics.existsUnique_lift_zero_translationNumber hf ⟨0, hfix⟩
  have hF0_coe : (((F : CircleDeg1Lift) 0 : ℝ) : UnitAddCircle) = 0 := by
    rw [← CircleDeg1Lift.toUnitAddCircleHomeo_coe, hF]; exact hfix
  rw [QuotientAddGroup.eq_zero_iff] at hF0_coe
  obtain ⟨k, hk⟩ := hF0_coe
  have hF0_eq : (F : CircleDeg1Lift) 0 = (k : ℝ) := by simpa using hk.symm
  have hk0 : k = 0 := by
    have htk := CircleDeg1Lift.unitTranslationNumber_eq_of_exists_map_eq_add_int (f := F) (k := k)
      ⟨0, by simp [hF0_eq]⟩
    rw [hFtau] at htk
    exact_mod_cast htk.symm
  have hF0 : (F : CircleDeg1Lift) 0 = 0 := by rw [hF0_eq, hk0, Int.cast_zero]
  have hstrict : StrictMono (F : CircleDeg1Lift) :=
    Monotone.strictMono_of_injective (fun _ _ h ↦ (F : CircleDeg1Lift).mono h)
      (CircleDeg1Lift.isUnit_iff_bijective.mp F.isUnit).1
  refine ⟨F, hF, hF0, hstrict, fun t ht ↦ ?_⟩
  have hF1 : (F : CircleDeg1Lift) 1 = 1 := by
    have h1 := (F : CircleDeg1Lift).map_add_one 0
    rwa [zero_add, hF0, zero_add] at h1
  exact ⟨hF0 ▸ hstrict ht.1, hF1 ▸ hstrict ht.2⟩

private lemma exists_borelOrbitMap_fix_zero
    {ρ' : PSL(2, ℝ) →* (UnitAddCircle ≃ₜ UnitAddCircle)}
    (hfix0 : ∀ b ∈ borelSubgroup, ρ' b 0 = 0)
    (hstab : ∀ q : PSL(2, ℝ), ρ' q 0 = 0 ↔ q ∈ borelSubgroup) :
    ∃ Φ : OnePoint ℝ → UnitAddCircle,
      (∀ (q : PSL(2, ℝ)) (ξ : OnePoint ℝ), Φ (q • ξ) = ρ' q (Φ ξ)) ∧
      Φ (∞ : OnePoint ℝ) = 0 ∧ Injective Φ := by
  let Φ : OnePoint ℝ → UnitAddCircle := fun ξ ↦
    ρ' (Classical.choose (MulAction.exists_smul_eq PSL(2, ℝ) (∞ : OnePoint ℝ) ξ)) 0
  have hΦ_smul_inf : ∀ q : PSL(2, ℝ), Φ (q • (∞ : OnePoint ℝ)) = ρ' q 0 := by
    intro q
    set q' := Classical.choose
      (MulAction.exists_smul_eq PSL(2, ℝ) (∞ : OnePoint ℝ) (q • (∞ : OnePoint ℝ)))
    have hq' : q' • (∞ : OnePoint ℝ) = q • (∞ : OnePoint ℝ) :=
      Classical.choose_spec
        (MulAction.exists_smul_eq PSL(2, ℝ) (∞ : OnePoint ℝ) (q • (∞ : OnePoint ℝ)))
    have hmem : q⁻¹ * q' ∈ borelSubgroup := by
      rw [mem_borelSubgroup_iff, mul_smul, hq', inv_smul_smul]
    have h0 := hfix0 _ hmem
    rw [map_mul, map_inv] at h0
    change (ρ' q).symm (ρ' q' 0) = 0 at h0
    have hres := congr_arg (ρ' q) h0
    rwa [Homeomorph.apply_symm_apply] at hres
  have hΦ_equiv : ∀ (q : PSL(2, ℝ)) (ξ : OnePoint ℝ), Φ (q • ξ) = ρ' q (Φ ξ) := by
    intro q ξ
    obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq PSL(2, ℝ) (∞ : OnePoint ℝ) ξ
    rw [← mul_smul, hΦ_smul_inf, hΦ_smul_inf, map_mul]
    rfl
  have hΦ_infty : Φ (∞ : OnePoint ℝ) = 0 := by
    simpa using hΦ_smul_inf 1
  have hΦ_inj : Injective Φ := by
    intro ξ₁ ξ₂ hξ
    obtain ⟨g₁, rfl⟩ := MulAction.exists_smul_eq PSL(2, ℝ) (∞ : OnePoint ℝ) ξ₁
    obtain ⟨g₂, rfl⟩ := MulAction.exists_smul_eq PSL(2, ℝ) (∞ : OnePoint ℝ) ξ₂
    rw [hΦ_smul_inf, hΦ_smul_inf] at hξ
    have hfix : ρ' (g₂⁻¹ * g₁) 0 = 0 := by
      rw [map_mul, map_inv]
      change (ρ' g₂).symm (ρ' g₁ 0) = 0
      rw [hξ]; exact (ρ' g₂).symm_apply_apply 0
    have hmem : g₂⁻¹ * g₁ ∈ borelSubgroup := (hstab _).mp hfix
    rw [mem_borelSubgroup_iff, mul_smul] at hmem
    have hres := congr_arg (fun ξ : OnePoint ℝ ↦ g₂ • ξ) hmem
    rwa [smul_inv_smul] at hres
  exact ⟨Φ, hΦ_equiv, hΦ_infty, hΦ_inj⟩

private lemma realChart_borel_equivariance
    {ρ' : PSL(2, ℝ) →* (UnitAddCircle ≃ₜ UnitAddCircle)}
    {Φ : OnePoint ℝ → UnitAddCircle}
    (hfix0 : ∀ b ∈ borelSubgroup, ρ' b 0 = 0)
    (hΦ_equiv : ∀ (q : PSL(2, ℝ)) (ξ : OnePoint ℝ), Φ (q • ξ) = ρ' q (Φ ξ))
    (hΦ_infty : Φ (∞ : OnePoint ℝ) = 0)
    (hΦ_inj : Injective Φ) :
    let f : ℝ → ℝ := fun x ↦ Int.fract (Quotient.out (Φ (x : OnePoint ℝ)))
    (∀ x : ℝ, (f x : UnitAddCircle) = Φ (x : OnePoint ℝ)) ∧
      (∀ x : ℝ, f x ∈ Ioo (0 : ℝ) 1) ∧ Injective f ∧
      ∀ b ∈ borelSubgroup, ∃ F : Units CircleDeg1Lift,
        CircleDeg1Lift.toUnitAddCircleHomeo F = ρ' b ∧ StrictMono (F : CircleDeg1Lift) ∧
        ∀ x y : ℝ, b • (x : OnePoint ℝ) = (y : OnePoint ℝ) → f y = (F : CircleDeg1Lift) (f x) := by
  intro f
  have hf_coe : ∀ x : ℝ, (f x : UnitAddCircle) = Φ (x : OnePoint ℝ) := fun x ↦ coe_fract_out _
  have hf_mem : ∀ x : ℝ, f x ∈ Ioo (0 : ℝ) 1 := by
    intro x
    refine ⟨fract_out_pos_of_ne_zero ?_, Int.fract_lt_one _⟩
    intro h0
    exact OnePoint.coe_ne_infty x (hΦ_inj (h0.trans hΦ_infty.symm))
  have hf_inj : Injective f := fun x y hxy ↦
    OnePoint.coe_eq_coe.mp (hΦ_inj (by rw [← hf_coe x, ← hf_coe y, hxy]))
  refine ⟨hf_coe, hf_mem, hf_inj, fun b hb ↦ ?_⟩
  obtain ⟨F, hF, _, hFstrict, hFIoo⟩ :=
    exists_lift_fixing_zero_of_fix (isOrientationPreserving_of_hom ρ' b) (hfix0 b hb)
  refine ⟨F, hF, hFstrict, fun x y hxy ↦ ?_⟩
  have hFfx_mem : (F : CircleDeg1Lift) (f x) ∈ Ioo (0 : ℝ) 1 := hFIoo (f x) (hf_mem x)
  have hcoe : (((F : CircleDeg1Lift) (f x) : ℝ) : UnitAddCircle) = (f y : UnitAddCircle) := by
    calc (((F : CircleDeg1Lift) (f x) : ℝ) : UnitAddCircle)
      _ = CircleDeg1Lift.toUnitAddCircleHomeo F (f x : UnitAddCircle) :=
          (CircleDeg1Lift.toUnitAddCircleHomeo_coe F (f x)).symm
      _ = ρ' b (Φ (x : OnePoint ℝ)) := by rw [hF, hf_coe x]
      _ = Φ (b • (x : OnePoint ℝ)) := (hΦ_equiv b (x : OnePoint ℝ)).symm
      _ = Φ (y : OnePoint ℝ) := by rw [hxy]
      _ = (f y : UnitAddCircle) := (hf_coe y).symm
  obtain ⟨k, hk⟩ := QuotientAddGroup.eq.mp hcoe.symm
  have hk_eq : (k : ℝ) = (F : CircleDeg1Lift) (f x) - f y := by
    have hk' : (k : ℝ) = -(f y) + (F : CircleDeg1Lift) (f x) := by simpa using hk
    linarith
  have hk_gt : (-1 : ℝ) < (k : ℝ) := by linarith [hFfx_mem.1, (hf_mem y).2]
  have hk_lt : (k : ℝ) < (1 : ℝ) := by linarith [hFfx_mem.2, (hf_mem y).1]
  have hk0 : k = 0 := by
    have h1 : (-1 : ℤ) < k := by exact_mod_cast hk_gt
    have h2 : k < (1 : ℤ) := by exact_mod_cast hk_lt
    omega
  rw [hk0, Int.cast_zero] at hk_eq
  linarith

private lemma realChart_strictMono_or_strictAnti
    {ρ' : PSL(2, ℝ) →* (UnitAddCircle ≃ₜ UnitAddCircle)} {f : ℝ → ℝ} (hf_inj : Injective f)
    (hf_borel : ∀ b ∈ borelSubgroup, ∃ F : Units CircleDeg1Lift,
      CircleDeg1Lift.toUnitAddCircleHomeo F = ρ' b ∧ StrictMono (F : CircleDeg1Lift) ∧
      ∀ x y : ℝ, b • (x : OnePoint ℝ) = (y : OnePoint ℝ) → f y = (F : CircleDeg1Lift) (f x)) :
    StrictMono f ∨ StrictAnti f := by
  have hne01 : f 0 ≠ f 1 := fun h ↦ (by norm_num : (0 : ℝ) ≠ 1) (hf_inj h)
  have hstep : ∀ {x y : ℝ}, x < y →
      (f 0 < f 1 → f x < f y) ∧ (f 1 < f 0 → f y < f x) := by
    intro x y hxy
    have hpos : 0 < y - x := sub_pos.mpr hxy
    let b : PSL(2, ℝ) :=
      upperRightHom x * diagExpHom (Multiplicative.ofAdd (Real.log (y - x) / 2))
    have hb : b ∈ borelSubgroup :=
      borelSubgroup.mul_mem (upperRightHom_smul_infty x) (diagExpHom_mem_borelSubgroup _)
    have hb0 : b • ((0 : ℝ) : OnePoint ℝ) = (x : OnePoint ℝ) := by
      rw [mul_smul, diagExpHom_smul_coe, mul_zero, upperRightHom_smul_coe, zero_add]
    have hb1 : b • ((1 : ℝ) : OnePoint ℝ) = (y : OnePoint ℝ) := by
      rw [mul_smul, diagExpHom_smul_coe, mul_one,
        show 2 * (Real.log (y - x) / 2) = Real.log (y - x) by ring, Real.exp_log hpos,
        upperRightHom_smul_coe]
      congr 1; ring
    obtain ⟨F, _, hFstrict, hFeq⟩ := hf_borel b hb
    have hfx : f x = (F : CircleDeg1Lift) (f 0) := hFeq 0 x hb0
    have hfy : f y = (F : CircleDeg1Lift) (f 1) := hFeq 1 y hb1
    exact ⟨fun h ↦ hfx ▸ hfy ▸ hFstrict h, fun h ↦ hfx ▸ hfy ▸ hFstrict h⟩
  rcases lt_or_gt_of_ne hne01 with hlt | hgt
  · exact Or.inl fun _ _ hxy ↦ (hstep hxy).1 hlt
  · exact Or.inr fun _ _ hxy ↦ (hstep hxy).2 hgt

private lemma realChart_continuous
    {ρ' : PSL(2, ℝ) →* (UnitAddCircle ≃ₜ UnitAddCircle)} {f : ℝ → ℝ}
    (hf_mono_or_anti : StrictMono f ∨ StrictAnti f)
    (hf_borel : ∀ b ∈ borelSubgroup, ∃ F : Units CircleDeg1Lift,
      CircleDeg1Lift.toUnitAddCircleHomeo F = ρ' b ∧ StrictMono (F : CircleDeg1Lift) ∧
      ∀ x y : ℝ, b • (x : OnePoint ℝ) = (y : OnePoint ℝ) → f y = (F : CircleDeg1Lift) (f x)) :
    Continuous f := by
  have hcountable : {x : ℝ | ¬ ContinuousAt f x}.Countable := by
    rcases hf_mono_or_anti with hsm | hsa
    · exact hsm.monotone.countable_not_continuousAt
    · exact hsa.antitone.countable_not_continuousAt
  have hex_cont : ∃ x₀ : ℝ, ContinuousAt f x₀ := by
    by_contra hall
    push Not at hall
    have huniv : ({x : ℝ | ¬ ContinuousAt f x} : Set ℝ) = Set.univ :=
      Set.eq_univ_iff_forall.mpr hall
    rw [huniv] at hcountable
    exact not_countable (Set.countable_univ_iff.mp hcountable)
  obtain ⟨x₀, hx₀⟩ := hex_cont
  rw [continuous_iff_continuousAt]
  intro x
  obtain ⟨F, _, _, hFeq⟩ := hf_borel (upperRightHom (x - x₀)) (upperRightHom_smul_infty _)
  have hfun : ∀ z : ℝ, f z = (F : CircleDeg1Lift) (f (z - (x - x₀))) := fun z ↦
    hFeq (z - (x - x₀)) z (by rw [upperRightHom_smul_coe]; congr 1; ring)
  have hF_cont : Continuous (F : CircleDeg1Lift) := CircleDeg1Lift.continuous_units F
  have hcomp : ContinuousAt (fun z : ℝ ↦ (F : CircleDeg1Lift) (f (z - (x - x₀)))) x := by
    have hsub : ContinuousAt (fun z : ℝ ↦ z - (x - x₀)) x :=
      continuousAt_id.sub continuousAt_const
    exact hF_cont.continuousAt.comp (hx₀.comp_of_eq hsub (by ring))
  exact hcomp.congr (Filter.Eventually.of_forall fun z ↦ (hfun z).symm)

private lemma realChart_limit_zero_or_one
    {g : ℝ → ℝ} {L : ℝ} {l : Filter ℝ} [l.NeBot]
    (hL : Tendsto g l (𝓝 L)) (hL0 : Tendsto (fun x ↦ (g x : UnitAddCircle)) l (𝓝 0))
    (hLIcc : L ∈ Icc (0 : ℝ) 1) : L = 0 ∨ L = 1 := by
  have hcoe0 : (L : UnitAddCircle) = 0 :=
    tendsto_nhds_unique ((QuotientAddGroup.continuous_mk.tendsto L).comp hL) hL0
  rw [QuotientAddGroup.eq_zero_iff] at hcoe0
  obtain ⟨k, hk⟩ := hcoe0
  have hkL : (k : ℝ) = L := by simpa using hk
  have hk0 : (0 : ℤ) ≤ k := by exact_mod_cast (hkL.symm ▸ hLIcc.1 : (0 : ℝ) ≤ (k : ℝ))
  have hk1 : k ≤ (1 : ℤ) := by exact_mod_cast (hkL.symm ▸ hLIcc.2 : (k : ℝ) ≤ (1 : ℝ))
  have hcases : k = 0 ∨ k = 1 := by omega
  rcases hcases with rfl | rfl
  · left; simpa using hkL.symm
  · right; simpa using hkL.symm

private lemma realChart_surj_Ioo_of_strictMono
    {g : ℝ → ℝ} (hsm : StrictMono g) (hg_cont : Continuous g)
    (hg_mem : ∀ x : ℝ, g x ∈ Ioo (0 : ℝ) 1)
    (hlim_pos : Tendsto (fun x : ℝ ↦ (g x : UnitAddCircle)) atTop (𝓝 0))
    (hlim_neg : Tendsto (fun x : ℝ ↦ (g x : UnitAddCircle)) atBot (𝓝 0)) :
    ∀ t ∈ Ioo (0 : ℝ) 1, ∃ x : ℝ, g x = t := by
  have hbdd_top : BddAbove (range g) := ⟨1, by rintro _ ⟨x, rfl⟩; exact (hg_mem x).2.le⟩
  have hbdd_bot : BddBelow (range g) := ⟨0, by rintro _ ⟨x, rfl⟩; exact (hg_mem x).1.le⟩
  have htop_lim : Tendsto g atTop (𝓝 (⨆ x, g x)) := tendsto_atTop_ciSup hsm.monotone hbdd_top
  have hbot_lim : Tendsto g atBot (𝓝 (⨅ x, g x)) := tendsto_atBot_ciInf hsm.monotone hbdd_bot
  have hsup_eq : ⨆ x, g x = 1 :=
    (realChart_limit_zero_or_one htop_lim hlim_pos
      ⟨(hg_mem 0).1.le.trans (le_ciSup hbdd_top 0), ciSup_le fun x ↦ (hg_mem x).2.le⟩).resolve_left
      (by linarith [(hg_mem 0).1, le_ciSup hbdd_top 0])
  have hinf_eq : ⨅ x, g x = 0 :=
    (realChart_limit_zero_or_one hbot_lim hlim_neg
      ⟨le_ciInf fun x ↦ (hg_mem x).1.le, (ciInf_le hbdd_bot 0).trans (hg_mem 0).2.le⟩).resolve_right
      (by linarith [(hg_mem 0).2, ciInf_le hbdd_bot 0])
  intro t ht
  rw [← hinf_eq] at ht; rw [← hsup_eq] at ht
  obtain ⟨x₁, hx₁⟩ := (htop_lim.eventually (Ioi_mem_nhds ht.2)).exists
  obtain ⟨x₂, hx₂⟩ := (hbot_lim.eventually (Iio_mem_nhds ht.1)).exists
  have hx21 : x₂ ≤ x₁ := by
    by_contra hlt; push Not at hlt; linarith [hsm hlt]
  obtain ⟨x, _, hx⟩ := intermediate_value_Icc hx21 hg_cont.continuousOn ⟨hx₂.le, hx₁.le⟩
  exact ⟨x, hx⟩

private lemma realChart_surj_Ioo
    {f : ℝ → ℝ} (hf_mono_or_anti : StrictMono f ∨ StrictAnti f) (hf_cont : Continuous f)
    (hf_mem : ∀ x : ℝ, f x ∈ Ioo (0 : ℝ) 1)
    (hlim_pos : Tendsto (fun x : ℝ ↦ (f x : UnitAddCircle)) atTop (𝓝 0))
    (hlim_neg : Tendsto (fun x : ℝ ↦ (f x : UnitAddCircle)) atBot (𝓝 0)) :
    ∀ t ∈ Ioo (0 : ℝ) 1, ∃ x : ℝ, f x = t := by
  rcases hf_mono_or_anti with hsm | hsa
  · exact realChart_surj_Ioo_of_strictMono hsm hf_cont hf_mem hlim_pos hlim_neg
  · -- Reflect `g x := 1 - f x` to reduce `StrictAnti` to the `StrictMono` case.
    let g : ℝ → ℝ := fun x ↦ 1 - f x
    have hg_coe : ∀ x : ℝ, (g x : UnitAddCircle) = -((f x : ℝ) : UnitAddCircle) := fun x ↦ by
      change ((1 - f x : ℝ) : UnitAddCircle) = -((f x : ℝ) : UnitAddCircle)
      rw [QuotientAddGroup.mk_sub, show ((1 : ℝ) : UnitAddCircle) = 0 from by simp, zero_sub]
    have hg_lim : ∀ {l : Filter ℝ},
        Tendsto (fun x : ℝ ↦ (f x : UnitAddCircle)) l (𝓝 0) →
        Tendsto (fun x : ℝ ↦ (g x : UnitAddCircle)) l (𝓝 0) := fun h ↦ by
      simpa only [hg_coe, neg_zero] using h.neg
    intro t ht
    obtain ⟨x, hx⟩ := realChart_surj_Ioo_of_strictMono
      (fun _ _ hxy ↦ sub_lt_sub_left (hsa hxy) 1) (continuous_const.sub hf_cont)
      (fun x ↦ ⟨sub_pos.mpr (hf_mem x).2, sub_lt_self 1 (hf_mem x).1⟩)
      (hg_lim hlim_pos) (hg_lim hlim_neg) (1 - t) ⟨sub_pos.mpr ht.2, sub_lt_self 1 ht.1⟩
    exact ⟨x, by linarith⟩

/-- **Matsumoto's rigidity theorem for circle actions of `PSL(2, ℝ)`**:
every nontrivial group homomorphism `ρ : PSL(2, ℝ) →* (UnitAddCircle ≃ₜ UnitAddCircle)` is
conjugate by a circle homeomorphism `h : UnitAddCircle ≃ₜ UnitAddCircle` to the canonical
projective action `Matrix.ProjectiveSpecialLinearGroup.circleActionHom`. -/
theorem exists_conj_circleActionHom
    (ρ : PSL(2, ℝ) →* (UnitAddCircle ≃ₜ UnitAddCircle)) (hρ : ρ ≠ 1) :
    ∃ h : UnitAddCircle ≃ₜ UnitAddCircle,
      ∀ q : PSL(2, ℝ), ρ q = h * circleActionHom q * h⁻¹ := by
  -- Step 1: Find a Borel-fixed point `p₀` and shift `ρ` by `-p₀` so that `p₀ = 0`.
  obtain ⟨p₀, hp₀⟩ := exists_borel_fixedPt ρ
  let shift : UnitAddCircle ≃ₜ UnitAddCircle := Homeomorph.addRight p₀
  let ρ' : PSL(2, ℝ) →* (UnitAddCircle ≃ₜ UnitAddCircle) :=
    { toFun := fun q ↦ shift⁻¹ * ρ q * shift
      map_one' := by simp
      map_mul' := fun a b ↦ by rw [map_mul]; group }
  have hρ'_ne : ρ' ≠ 1 := by
    intro h1
    apply hρ
    apply MonoidHom.ext; intro q
    have hq := congr_arg (fun φ : PSL(2, ℝ) →* (UnitAddCircle ≃ₜ UnitAddCircle) ↦ φ q) h1
    change shift⁻¹ * ρ q * shift = 1 at hq
    calc ρ q = shift * (shift⁻¹ * ρ q * shift) * shift⁻¹ := by group
      _ = shift * 1 * shift⁻¹ := by rw [hq]
      _ = 1 := by group
  have hρ'_fix0 : ∀ b ∈ borelSubgroup, ρ' b 0 = 0 := by
    intro b hb
    change shift.symm (ρ b (shift 0)) = 0
    have hs0 : shift 0 = p₀ := by simp [shift]
    rw [hs0, hp₀ b hb, ← hs0, Homeomorph.symm_apply_apply]
  have hstab : ∀ q : PSL(2, ℝ), ρ' q 0 = 0 ↔ q ∈ borelSubgroup :=
    PaperLib.Matrix.ProjectiveSpecialLinearGroup.stabilizer_eq_borel_of_nontrivial
      hρ'_ne hρ'_fix0
  -- Step 2: Construct the injective equivariant orbit map `Φ : OnePoint ℝ → UnitAddCircle`.
  obtain ⟨Φ, hΦ_equiv, hΦ_infty, hΦ_inj⟩ := exists_borelOrbitMap_fix_zero hρ'_fix0 hstab
  -- Step 3: Restrict `Φ` to `f : ℝ → (0, 1)`, prove strict monotonicity and continuity.
  let f : ℝ → ℝ := fun x ↦ Int.fract (Quotient.out (Φ (x : OnePoint ℝ)))
  obtain ⟨hf_coe, hf_mem, hf_inj, hf_borel⟩ :=
    realChart_borel_equivariance hρ'_fix0 hΦ_equiv hΦ_infty hΦ_inj
  have hf_mono_or_anti : StrictMono f ∨ StrictAnti f :=
    realChart_strictMono_or_strictAnti hf_inj hf_borel
  have hf_cont : Continuous f := realChart_continuous hf_mono_or_anti hf_borel
  -- Step 4: Deduce continuity and surjectivity of `Φ : OnePoint ℝ → UnitAddCircle`.
  have hΦ_cont_coe : ∀ x : ℝ, ContinuousAt Φ (x : OnePoint ℝ) := by
    intro x
    have hcomp : ContinuousAt (fun y : ℝ ↦ Φ (y : OnePoint ℝ)) x := by
      have heq : (fun y : ℝ ↦ Φ (y : OnePoint ℝ)) = fun y ↦ (f y : UnitAddCircle) :=
        funext fun y ↦ (hf_coe y).symm
      rw [heq]
      exact (QuotientAddGroup.continuous_mk.comp hf_cont).continuousAt
    exact (OnePoint.isOpenEmbedding_coe.continuousAt_iff (x := x)).mp hcomp
  have hΦ_cont : Continuous Φ := by
    rw [continuous_iff_continuousAt]
    intro ξ
    cases ξ with
    | coe x => exact hΦ_cont_coe x
    | infty =>
      let wHomeo : OnePoint ℝ ≃ₜ OnePoint ℝ :=
        Dynamics.unitAddCircleEquivOnePointReal.symm.trans
          ((circleActionHom weylInvolution).trans Dynamics.unitAddCircleEquivOnePointReal)
      have hw_apply : ∀ η : OnePoint ℝ, wHomeo η = weylInvolution • η := fun η ↦ by
        dsimp only [wHomeo, Homeomorph.trans_apply]
        rw [Dynamics.unitAddCircleEquivOnePointReal_circleActionHom, Homeomorph.apply_symm_apply]
      have hcomp : ContinuousAt (fun η : OnePoint ℝ ↦ (ρ' weylInvolution).symm (Φ (wHomeo η)))
          (∞ : OnePoint ℝ) := by
        have hw_inf : wHomeo (∞ : OnePoint ℝ) = ((0 : ℝ) : OnePoint ℝ) := by
          rw [hw_apply, weylInvolution_smul_infty]
        exact (ρ' weylInvolution).symm.continuous.continuousAt.comp
          ((hw_inf ▸ hΦ_cont_coe 0).comp wHomeo.continuous.continuousAt)
      refine hcomp.congr (Filter.Eventually.of_forall fun η ↦ ?_)
      dsimp only
      rw [hw_apply, hΦ_equiv, Homeomorph.symm_apply_apply]
  have hlim_pos : Tendsto (fun x : ℝ ↦ (f x : UnitAddCircle)) atTop (𝓝 (0 : UnitAddCircle)) := by
    have h1 : Tendsto (fun x : ℝ ↦ Φ (x : OnePoint ℝ)) atTop (𝓝 (Φ (∞ : OnePoint ℝ))) :=
      hΦ_cont.continuousAt.tendsto.comp
        ((OnePoint.tendsto_coe_infty (X := ℝ)).mono_left
          (by rw [coclosedCompact_eq_cocompact, cocompact_eq_atBot_atTop]; exact le_sup_right))
    rw [hΦ_infty] at h1
    exact h1.congr fun x ↦ (hf_coe x).symm
  have hlim_neg : Tendsto (fun x : ℝ ↦ (f x : UnitAddCircle)) atBot (𝓝 (0 : UnitAddCircle)) := by
    have h1 : Tendsto (fun x : ℝ ↦ Φ (x : OnePoint ℝ)) atBot (𝓝 (Φ (∞ : OnePoint ℝ))) :=
      hΦ_cont.continuousAt.tendsto.comp
        ((OnePoint.tendsto_coe_infty (X := ℝ)).mono_left
          (by rw [coclosedCompact_eq_cocompact, cocompact_eq_atBot_atTop]; exact le_sup_left))
    rw [hΦ_infty] at h1
    exact h1.congr fun x ↦ (hf_coe x).symm
  have hf_surj_Ioo : ∀ t ∈ Ioo (0 : ℝ) 1, ∃ x : ℝ, f x = t :=
    realChart_surj_Ioo hf_mono_or_anti hf_cont hf_mem hlim_pos hlim_neg
  have hΦ_surj : Surjective Φ := by
    intro z
    by_cases hz : z = 0
    · exact ⟨∞, hz ▸ hΦ_infty⟩
    · set t : ℝ := Int.fract (Quotient.out z)
      obtain ⟨x, hx⟩ := hf_surj_Ioo t ⟨fract_out_pos_of_ne_zero hz, Int.fract_lt_one _⟩
      have hfx : (f x : UnitAddCircle) = Φ (x : OnePoint ℝ) := hf_coe x
      exact ⟨(x : OnePoint ℝ), by rw [← hfx, hx, coe_fract_out]⟩
  -- Step 5: Upgrade `Φ` to a homeomorphism and conjugate `circleActionHom` via `shift ∘ Φ ∘ Θ`.
  let ΦHomeo : OnePoint ℝ ≃ₜ UnitAddCircle :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective Φ ⟨hΦ_inj, hΦ_surj⟩) hΦ_cont
  let h : UnitAddCircle ≃ₜ UnitAddCircle :=
    (Dynamics.unitAddCircleEquivOnePointReal.trans ΦHomeo).trans shift
  refine ⟨h, fun q ↦ ?_⟩
  ext z
  have h1 : h (circleActionHom q (h.symm z)) = ρ q z := by
    dsimp only [h, Homeomorph.trans_apply, Homeomorph.symm_trans_apply, ΦHomeo]
    change shift (Φ (Dynamics.unitAddCircleEquivOnePointReal
      (circleActionHom q (Dynamics.unitAddCircleEquivOnePointReal.symm
        (ΦHomeo.symm (shift.symm z)))))) = ρ q z
    rw [Dynamics.unitAddCircleEquivOnePointReal_circleActionHom, Homeomorph.apply_symm_apply,
      hΦ_equiv]
    have hΦinv : Φ (ΦHomeo.symm (shift.symm z)) = shift.symm z :=
      ΦHomeo.apply_symm_apply (shift.symm z)
    rw [hΦinv]
    change shift (shift.symm (ρ q (shift (shift.symm z)))) = ρ q z
    rw [Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply]
  exact h1.symm

/-- Concrete non-identity conjugate witness for `exists_conj_circleActionHom`: conjugating
`circleActionHom` by circle negation `Homeomorph.neg UnitAddCircle` produces a nontrivial action
that differs from `circleActionHom` (reversing rotation direction) yet satisfies the conjugacy
theorem. -/
theorem exists_conj_circleActionHom_witness :
    ∃ ρ : PSL(2, ℝ) →* (UnitAddCircle ≃ₜ UnitAddCircle),
      ρ ≠ 1 ∧ ρ ≠ circleActionHom ∧
        ∃ h : UnitAddCircle ≃ₜ UnitAddCircle, ∀ q, ρ q = h * circleActionHom q * h⁻¹ := by
  let σ : UnitAddCircle ≃ₜ UnitAddCircle := Homeomorph.neg UnitAddCircle
  let ρ : PSL(2, ℝ) →* (UnitAddCircle ≃ₜ UnitAddCircle) :=
    { toFun := fun q ↦ σ * circleActionHom q * σ⁻¹
      map_one' := by simp
      map_mul' := fun a b ↦ by rw [map_mul]; group }
  have hρ_ne1 : ρ ≠ 1 := by
    intro h1
    have hw := congr_arg
      (fun φ : PSL(2, ℝ) →* (UnitAddCircle ≃ₜ UnitAddCircle) ↦ φ weylInvolution) h1
    change σ * circleActionHom weylInvolution * σ⁻¹ = 1 at hw
    have hcw : circleActionHom weylInvolution = 1 := by
      calc circleActionHom weylInvolution
        _ = σ⁻¹ * (σ * circleActionHom weylInvolution * σ⁻¹) * σ := by group
        _ = 1 := by rw [hw]; group
    exact weylInvolution_ne_one (injective_circleActionHom (by rw [hcw, map_one]))
  have hρ_ne : ρ ≠ circleActionHom := by
    intro heq
    let r : PSL(2, ℝ) :=
      (Matrix.SpecialLinearGroup.rotation (-(Real.pi * (1 / 4 : ℝ))) : PSL(2, ℝ))
    have hr := congr_arg (fun φ : PSL(2, ℝ) →* (UnitAddCircle ≃ₜ UnitAddCircle) ↦ φ r 0) heq
    change -((circleActionHom r) (-(0 : UnitAddCircle))) = circleActionHom r 0 at hr
    rw [neg_zero] at hr
    have hact : circleActionHom r 0 = ((1 / 4 : ℝ) : UnitAddCircle) := by
      simpa [r] using circleActionHom_rotation (1 / 4 : ℝ) 0
    rw [hact] at hr
    have hsub : (1 / 4 : ℝ) + (1 / 4 : ℝ) ∈ AddSubgroup.zmultiples (1 : ℝ) := by
      have h0 : ((1 / 4 : ℝ) : UnitAddCircle) + ((1 / 4 : ℝ) : UnitAddCircle) = 0 := by
        calc ((1 / 4 : ℝ) : UnitAddCircle) + ((1 / 4 : ℝ) : UnitAddCircle)
          _ = -((1 / 4 : ℝ) : UnitAddCircle) + ((1 / 4 : ℝ) : UnitAddCircle) := by rw [hr]
          _ = 0 := neg_add_cancel _
      rw [← QuotientAddGroup.mk_add] at h0
      exact (QuotientAddGroup.eq_zero_iff _).mp h0
    obtain ⟨k, hk⟩ := hsub
    have hk' : (k : ℝ) = 1 / 2 := by
      have h12 : (k : ℝ) = 1 / 4 + 1 / 4 := by simpa using hk
      linarith
    have h0 : (0 : ℤ) < k := by exact_mod_cast (by linarith : (0 : ℝ) < (k : ℝ))
    have h1 : k < (1 : ℤ) := by exact_mod_cast (by linarith : (k : ℝ) < (1 : ℝ))
    omega
  exact ⟨ρ, hρ_ne1, hρ_ne, exists_conj_circleActionHom ρ hρ_ne1⟩

end BorelAndRigidity

end Matrix.ProjectiveSpecialLinearGroup
