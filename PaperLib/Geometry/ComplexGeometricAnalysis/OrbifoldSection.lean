/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.ComplexGeometricAnalysis.OrbifoldBound
public import PaperLib.Geometry.ComplexGeometricAnalysis.OrbifoldEuler
public import PaperLib.Geometry.ComplexGeometricAnalysis.OrbifoldCoker
public import PaperLib.Geometry.ComplexGeometricAnalysis.OrbifoldFiltration
public import PaperLib.Geometry.ComplexGeometricAnalysis.OrbifoldFrame
public import PaperLib.Geometry.ComplexGeometricAnalysis.OrbifoldSym
public import PaperLib.Geometry.ComplexGeometricAnalysis.OrbifoldDual
public import PaperLib.Geometry.ComplexGeometricAnalysis.OrbifoldTwisted
public import PaperLib.Geometry.ComplexGeometricAnalysis.OrbifoldCech
public import PaperLib.Geometry.ComplexGeometricAnalysis.OrbifoldComplex

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Saturation, Global Sections, Koszul Forms, and Frame Transition Symmetry

Establishes:
1. `X₂`-saturation of the orbifold filtration submodule `orbifoldSubmodule A n`.
2. Upper bounds `h⁰(H_n) ≤ dim_ℂ (H_n)_{d - 3}` and, when `(H_n)_{-1} = ⊥`,
   `dim_ℂ (H_n)_{d - 3} ≤ (d - 2)(2n + 1)(4n + d)`.
3. Defining polynomial `arrPoly A`, Koszul 1-form generators `alphaPoly`, transpose-multinomial
   frame symmetry `triMultinom_mul_coeff_linearSubst`, and Koszul frame monomials
   `frameAlphaMonom` / `stdAlphaMonom`.
-/

@[expose] public section

namespace Projectivization

open PaperLib.Geometry.ComplexGeometricAnalysis

/-! ### Part 1: `X₂`-saturation of `orbifoldSubmodule A n` -/

/-- Helper lemma transferring submodule membership across a graded piece cast. -/
theorem sub_castPiece_mem {M : GradedP2Module} (S : GradedP2Submodule M) {a b : ℤ}
    (h : a = b) {x : M.piece a} (hx : x ∈ S.sub a) : M.castPiece h x ∈ S.sub b := by
  subst h; exact hx

private lemma X_pow_dvd_of_X_pow_mul {i j : Fin 3} (hij : i ≠ j) (m r : ℕ) {p : Poly3}
    (h : MvPolynomial.X i ^ m ∣ MvPolynomial.X j ^ r * p) : MvPolynomial.X i ^ m ∣ p := by
  induction r with
  | zero => simpa using h
  | succ r ih =>
    apply ih
    rw [pow_succ', mul_assoc] at h
    exact X_pow_dvd_of_mul_X hij h

private lemma frameCoeff_actPow {a : Fin 3 → ℂ} (F : LinearFrame a) {n : ℕ}
    (j : Fin 3) (r : ℕ) (k : ℤ) (g : (E0 n).piece k) (idx : TriIndex (2 * n)) :
    frameCoeffOf F ((E0 n).actPow j r k g) idx =
      MvPolynomial.X j ^ r * frameCoeffOf F g idx := by
  have hcast : ∀ {u v : ℤ} (huv : u = v) (f : (E0 n).piece u),
      frameCoeffOf F ((E0 n).castPiece huv f) idx = frameCoeffOf F f idx := by
    intro u v huv; subst huv; intro _; rfl
  induction r with
  | zero =>
    rw [GradedP2Module.actPow_zero, hcast, pow_zero, one_mul]
  | succ r ih =>
    rw [GradedP2Module.actPow_succ, hcast, frameCoeffOf_act, ih, pow_succ']; ring

/-- Multiplication by `X₂^r` reflects membership in `orbifoldSubmodule A n`. -/
theorem orbifoldSubmodule_X2_saturated {d : ℕ} (A : LineArrangementForms d) (n : ℕ)
    (r : ℕ) (k : ℤ) (g : (E0 n).piece k)
    (h : (E0 n).actPow 2 r k g ∈ (orbifoldSubmodule A n).sub (k + r)) :
    g ∈ (orbifoldSubmodule A n).sub k := by
  rw [mem_orbifoldSubmodule_iff] at h ⊢
  intro i
  specialize h i
  let F : LinearFrame (A.forms i) := linearFrameWithX2 (A.not_Z i)
  have hF2 : F.form 2 = MvPolynomial.X 2 := linearFrameWithX2_form_two (A.not_Z i)
  have hsubX2 : linearSubst F.B (MvPolynomial.X 2) = MvPolynomial.X 2 := by
    conv_lhs => rw [← hF2]
    exact linearSubst_B_form F 2
  rw [mem_lineFiltrationSubmodule_iff_frame (A.ne_zero i) F (2 * n) 3 d] at h ⊢
  intro idx
  have hi := h idx
  rw [frameCoeff_actPow] at hi
  rw [form0_pow_dvd_iff F] at hi ⊢
  rw [map_mul, map_pow, hsubX2] at hi
  exact X_pow_dvd_of_X_pow_mul (by decide : (0 : Fin 3) ≠ 2) _ r hi

/-- Every graded piece `(orbifoldSubmodule A n).sub k` is finite-dimensional over `ℂ`. -/
theorem orbifoldSubmodule_piece_finiteDimensional {d : ℕ} (A : LineArrangementForms d)
    (n : ℕ) (k : ℤ) : FiniteDimensional ℂ ((orbifoldSubmodule A n).sub k) := inferInstance

/-! ### Part 2: Embedding `H⁰(H_n)` into `(H_n)_{d - 3}` and `O(n²)` bound -/

/-- Canonical map sending a degree-`0` global section to a Čech `0`-cocycle. -/
noncomputable def globalToH0 (M : GradedP2Module) : M.piece 0 →ₗ[ℂ] (cechComplex M).H0 where
  toFun g :=
    ⟨(GradedLoc.mk (T := step1 M 0) 0 (M.castPiece (by simp) g),
      GradedLoc.mk (T := step1 M 1) 0 (M.castPiece (by simp) g),
      GradedLoc.mk (T := step1 M 2) 0 (M.castPiece (by simp) g)), by
      change (res12' M 0 1 _ - res12 M 0 1 _, res12' M 0 2 _ - res12 M 0 2 _,
        res12' M 1 2 _ - res12 M 1 2 _) = (0, 0, 0)
      have h01 : res12' M 0 1 (GradedLoc.mk (T := step1 M 1) 0 (M.castPiece (by simp) g)) =
          res12 M 0 1 (GradedLoc.mk (T := step1 M 0) 0 (M.castPiece (by simp) g)) := by
        simp only [res12_mk, res12'_mk, GradedP2Module.actPow_zero, GradedP2Module.castPiece_trans]
      have h02 : res12' M 0 2 (GradedLoc.mk (T := step1 M 2) 0 (M.castPiece (by simp) g)) =
          res12 M 0 2 (GradedLoc.mk (T := step1 M 0) 0 (M.castPiece (by simp) g)) := by
        simp only [res12_mk, res12'_mk, GradedP2Module.actPow_zero, GradedP2Module.castPiece_trans]
      have h12 : res12' M 1 2 (GradedLoc.mk (T := step1 M 2) 0 (M.castPiece (by simp) g)) =
          res12 M 1 2 (GradedLoc.mk (T := step1 M 1) 0 (M.castPiece (by simp) g)) := by
        simp only [res12_mk, res12'_mk, GradedP2Module.actPow_zero, GradedP2Module.castPiece_trans]
      rw [h01, h02, h12, sub_self, sub_self, sub_self]⟩
  map_add' x y := Subtype.ext <| Prod.ext
    (by
      change GradedLoc.mk (T := step1 M 0) 0 _ =
        GradedLoc.mk (T := step1 M 0) 0 _ + GradedLoc.mk (T := step1 M 0) 0 _
      rw [GradedLoc.add_mk]; simp only [shiftTo_refl, map_add]; rfl)
    (Prod.ext
      (by
        change GradedLoc.mk (T := step1 M 1) 0 _ =
          GradedLoc.mk (T := step1 M 1) 0 _ + GradedLoc.mk (T := step1 M 1) 0 _
        rw [GradedLoc.add_mk]; simp only [shiftTo_refl, map_add]; rfl)
      (by
        change GradedLoc.mk (T := step1 M 2) 0 _ =
          GradedLoc.mk (T := step1 M 2) 0 _ + GradedLoc.mk (T := step1 M 2) 0 _
        rw [GradedLoc.add_mk]; simp only [shiftTo_refl, map_add]; rfl))
  map_smul' c x := Subtype.ext <| Prod.ext
    (by
      change GradedLoc.mk (T := step1 M 0) 0 _ = c • GradedLoc.mk (T := step1 M 0) 0 _
      rw [GradedLoc.smul_mk, map_smul])
    (Prod.ext
      (by
        change GradedLoc.mk (T := step1 M 1) 0 _ = c • GradedLoc.mk (T := step1 M 1) 0 _
        rw [GradedLoc.smul_mk, map_smul])
      (by
        change GradedLoc.mk (T := step1 M 2) 0 _ = c • GradedLoc.mk (T := step1 M 2) 0 _
        rw [GradedLoc.smul_mk, map_smul]))

/-- Value of `actPow` on `(orbifoldSubmodule A n).toModule`. -/
theorem sub_actPow_val {d : ℕ} (A : LineArrangementForms d) (n : ℕ)
    (j : Fin 3) (r : ℕ) (k : ℤ) (x : (orbifoldSubmodule A n).toModule.piece k) :
    ((orbifoldSubmodule A n).toModule.actPow j r k x).val = (E0 n).actPow j r k x.val :=
  (orbifoldSubmodule A n).inclusion.map_actPow j r k x

/-- Value of `castPiece` on `(orbifoldSubmodule A n).toModule`. -/
theorem sub_castPiece_val {d : ℕ} (A : LineArrangementForms d) (n : ℕ)
    {a b : ℤ} (h : a = b) (x : (orbifoldSubmodule A n).toModule.piece a) :
    ((orbifoldSubmodule A n).toModule.castPiece h x).val = (E0 n).castPiece h x.val := by
  subst h; rfl

/-- Value of `actHomog` on `(orbifoldSubmodule A n).toModule`. -/
theorem sub_actHomog_val {d : ℕ} (A : LineArrangementForms d) (n : ℕ)
    {deg : ℕ} {P : Poly3} (hP : P.IsHomogeneous deg) (k : ℤ)
    (x : (orbifoldSubmodule A n).toModule.piece k) :
    ((orbifoldSubmodule A n).toModule.actHomog deg P k x).val = (E0 n).actHomog deg P k x.val :=
  map_actHomog (orbifoldSubmodule A n).inclusion hP k x

private lemma res12_eq_poly_rel {d : ℕ} (A : LineArrangementForms d) (n : ℕ)
    (i j : Fin 3) (ri rj : ℕ)
    (fi : (orbifoldSubmodule A n).toModule.piece (ri * 1 : ℕ))
    (fj : (orbifoldSubmodule A n).toModule.piece (rj * 1 : ℕ))
    (h : res12' (orbifoldSubmodule A n).toModule i j
          (GradedLoc.mk (T := step1 _ j) rj fj) =
        res12 (orbifoldSubmodule A n).toModule i j
          (GradedLoc.mk (T := step1 _ i) ri fi))
    (idx : TriIndex (2 * n)) :
    MvPolynomial.X i ^ ri * (fj.val.val idx).val =
        MvPolynomial.X j ^ rj * (fi.val.val idx).val := by
  simp only [res12_mk, res12'_mk, GradedLoc.mk_eq_iff] at h
  rcases h with ⟨N, hNj, hNi, heq⟩
  have hval := congrArg (fun z : (orbifoldSubmodule A n).toModule.piece (N * 2 : ℕ) ↦
    (z.val.val idx).val) heq
  rw [shiftTo_apply, shiftTo_apply, iterStep_step2, iterStep_step2] at hval
  simp only [sub_castPiece_val, sub_actPow_val, E0_castPiece_val, E0_actPow_val] at hval
  have hcancel : (MvPolynomial.X i : Poly3) ^ (N - ri) * MvPolynomial.X j ^ (N - rj) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (MvPolynomial.X_ne_zero i))
      (pow_ne_zero _ (MvPolynomial.X_ne_zero j))
  apply mul_left_cancel₀ hcancel
  have hiN : (N - ri) + ri = N := Nat.sub_add_cancel hNi
  have hjN : (N - rj) + rj = N := Nat.sub_add_cancel hNj
  have hL : (MvPolynomial.X i : Poly3) ^ (N - ri) * MvPolynomial.X j ^ (N - rj) *
      (MvPolynomial.X i ^ ri * (fj.val.val idx).val) =
      MvPolynomial.X j ^ (N - rj) * (MvPolynomial.X i ^ (N - rj) *
        (MvPolynomial.X i ^ rj * (fj.val.val idx).val)) := by
    calc (MvPolynomial.X i : Poly3) ^ (N - ri) * MvPolynomial.X j ^ (N - rj) *
          (MvPolynomial.X i ^ ri * (fj.val.val idx).val)
        = (MvPolynomial.X i ^ (N - ri) * MvPolynomial.X i ^ ri) *
          MvPolynomial.X j ^ (N - rj) * (fj.val.val idx).val := by ring
      _ = MvPolynomial.X i ^ N * MvPolynomial.X j ^ (N - rj) * (fj.val.val idx).val := by
          rw [← pow_add, hiN]
      _ = MvPolynomial.X j ^ (N - rj) *
          ((MvPolynomial.X i ^ (N - rj) * MvPolynomial.X i ^ rj) * (fj.val.val idx).val) := by
          rw [← pow_add, hjN]; ring
      _ = _ := by ring
  have hR : (MvPolynomial.X i : Poly3) ^ (N - ri) * MvPolynomial.X j ^ (N - rj) *
      (MvPolynomial.X j ^ rj * (fi.val.val idx).val) =
      MvPolynomial.X j ^ (N - ri) * (MvPolynomial.X i ^ (N - ri) *
        (MvPolynomial.X j ^ ri * (fi.val.val idx).val)) := by
    calc (MvPolynomial.X i : Poly3) ^ (N - ri) * MvPolynomial.X j ^ (N - rj) *
          (MvPolynomial.X j ^ rj * (fi.val.val idx).val)
        = MvPolynomial.X i ^ (N - ri) *
          (MvPolynomial.X j ^ (N - rj) * MvPolynomial.X j ^ rj) * (fi.val.val idx).val := by ring
      _ = MvPolynomial.X i ^ (N - ri) * MvPolynomial.X j ^ N * (fi.val.val idx).val := by
          rw [← pow_add, hjN]
      _ = MvPolynomial.X i ^ (N - ri) *
          (MvPolynomial.X j ^ (N - ri) * MvPolynomial.X j ^ ri) * (fi.val.val idx).val := by
          rw [← pow_add, hiN]
      _ = _ := by ring
  rw [hL, hR]
  exact hval

private lemma globalToH0_orbifoldSubmodule_surjective {d : ℕ} (A : LineArrangementForms d)
    (n : ℕ) : Function.Surjective (globalToH0 (orbifoldSubmodule A n).toModule) := by
  let H := orbifoldSubmodule A n
  rintro ⟨⟨z0, z1, z2⟩, hz⟩
  induction z0 using Quotient.ind with | _ p0 =>
  induction z1 using Quotient.ind with | _ p1 =>
  induction z2 using Quotient.ind with | _ p2 =>
  rcases p0 with ⟨r0, f0⟩
  rcases p1 with ⟨r1, f1⟩
  rcases p2 with ⟨r2, f2⟩
  have hker : (cechComplex H.toModule).d0
      (GradedLoc.mk (T := step1 H.toModule 0) r0 f0,
       GradedLoc.mk (T := step1 H.toModule 1) r1 f1,
       GradedLoc.mk (T := step1 H.toModule 2) r2 f2) = (0, 0, 0) := hz
  have h02_eq : res12' H.toModule 0 2 (GradedLoc.mk (T := step1 H.toModule 2) r2 f2) =
      res12 H.toModule 0 2 (GradedLoc.mk (T := step1 H.toModule 0) r0 f0) :=
    sub_eq_zero.mp (congrArg (fun t ↦ t.2.1) hker)
  have h12_eq : res12' H.toModule 1 2 (GradedLoc.mk (T := step1 H.toModule 2) r2 f2) =
      res12 H.toModule 1 2 (GradedLoc.mk (T := step1 H.toModule 1) r1 f1) :=
    sub_eq_zero.mp (congrArg (fun t ↦ t.2.2) hker)
  have hrel02 : ∀ idx, MvPolynomial.X 0 ^ r0 * (f2.val.val idx).val =
      MvPolynomial.X 2 ^ r2 * (f0.val.val idx).val :=
    res12_eq_poly_rel A n 0 2 r0 r2 f0 f2 h02_eq
  have hrel12 : ∀ idx, MvPolynomial.X 1 ^ r1 * (f2.val.val idx).val =
      MvPolynomial.X 2 ^ r2 * (f1.val.val idx).val :=
    res12_eq_poly_rel A n 1 2 r1 r2 f1 f2 h12_eq
  have hdvd : ∀ idx, MvPolynomial.X 2 ^ r2 ∣ (f2.val.val idx).val := fun idx ↦
    X_pow_dvd_of_X_pow_mul (by decide : (2 : Fin 3) ≠ 0) r2 r0 ⟨(f0.val.val idx).val, hrel02 idx⟩
  let g_sym : (symAmbient n).piece 0 := fun idx ↦
    ⟨divXPow 2 r2 (f2.val.val idx).val, by
      have hhom : ((f2.val.val idx).val).IsHomogeneous (r2 + 4 * n) := by
        let p : Poly3 := (f2.val.val idx).val
        have hm : p ∈ homogSubmodule (((r2 * 1 : ℕ) : ℤ) + 2 * ((2 * n : ℕ) : ℤ)) :=
          (f2.val.val idx).property
        have hcast : ((r2 * 1 : ℕ) : ℤ) + 2 * ((2 * n : ℕ) : ℤ) = ((r2 + 4 * n : ℕ) : ℤ) := by
          push_cast; ring
        rw [hcast] at hm
        exact mem_homogSubmodule_iff_isHomogeneous.mp hm
      have hdiv := divXPow_isHomogeneous (i := 2) hhom (by omega : r2 ≤ r2 + 4 * n)
      have hdeg : r2 + 4 * n - r2 = 4 * n := by omega
      rw [hdeg] at hdiv
      have hcast0 : (0 : ℤ) + 2 * ((2 * n : ℕ) : ℤ) = ((4 * n : ℕ) : ℤ) := by push_cast; ring
      change divXPow 2 r2 (f2.val.val idx).val ∈ homogSubmodule ((0 : ℤ) + 2 * ((2 * n : ℕ) : ℤ))
      rw [hcast0]
      exact mem_homogSubmodule_iff_isHomogeneous.mpr hdiv⟩
  have hg_mul : ∀ idx, MvPolynomial.X 2 ^ r2 * (g_sym idx).val = (f2.val.val idx).val :=
    fun idx ↦ X_pow_mul_divXPow (hdvd idx)
  have hg_eul : ∀ (a b c : ℕ) (h : a + b + c + 1 = 2 * n),
      MvPolynomial.X 0 * (g_sym (mkTri (2 * n) (a + 1) b (by omega))).val +
      MvPolynomial.X 1 * (g_sym (mkTri (2 * n) a (b + 1) (by omega))).val +
      MvPolynomial.X 2 * (g_sym (mkTri (2 * n) a b (by omega))).val = 0 := by
    intro a b c h
    apply mul_left_cancel₀ (pow_ne_zero r2 (MvPolynomial.X_ne_zero 2))
    rw [mul_zero]
    calc MvPolynomial.X 2 ^ r2 *
          (MvPolynomial.X 0 * (g_sym (mkTri (2 * n) (a + 1) b (by omega))).val +
           MvPolynomial.X 1 * (g_sym (mkTri (2 * n) a (b + 1) (by omega))).val +
           MvPolynomial.X 2 * (g_sym (mkTri (2 * n) a b (by omega))).val)
        = MvPolynomial.X 0 * (MvPolynomial.X 2 ^ r2 *
            (g_sym (mkTri (2 * n) (a + 1) b (by omega))).val) +
          MvPolynomial.X 1 * (MvPolynomial.X 2 ^ r2 *
            (g_sym (mkTri (2 * n) a (b + 1) (by omega))).val) +
          MvPolynomial.X 2 * (MvPolynomial.X 2 ^ r2 *
            (g_sym (mkTri (2 * n) a b (by omega))).val) := by ring
      _ = MvPolynomial.X 0 * (f2.val.val (mkTri (2 * n) (a + 1) b (by omega))).val +
          MvPolynomial.X 1 * (f2.val.val (mkTri (2 * n) a (b + 1) (by omega))).val +
          MvPolynomial.X 2 * (f2.val.val (mkTri (2 * n) a b (by omega))).val := by
          rw [hg_mul, hg_mul, hg_mul]
      _ = 0 := E0_euler n _ f2.val a b c h
  let gE0 : (E0 n).piece 0 := ⟨g_sym, hg_eul⟩
  have hact2 : (E0 n).actPow 2 r2 0 gE0 = (E0 n).castPiece (by push_cast; omega) f2.val := by
    apply Subtype.ext; funext idx; apply Subtype.ext
    rw [E0_actPow_val, E0_castPiece_val]
    exact hg_mul idx
  have hg_mem : gE0 ∈ H.sub 0 := by
    apply orbifoldSubmodule_X2_saturated A n r2 0 gE0
    rw [hact2]
    exact sub_castPiece_mem H (by push_cast; omega) f2.property
  let gH : H.toModule.piece 0 := ⟨gE0, hg_mem⟩
  refine ⟨gH, Subtype.ext ?_⟩
  have hmk : ∀ (j : Fin 3) (rj : ℕ) (fj : H.toModule.piece (rj * 1 : ℕ))
      (hpoly : ∀ idx, MvPolynomial.X j ^ rj * (g_sym idx).val = (fj.val.val idx).val),
      GradedLoc.mk (T := step1 H.toModule j) 0 (H.toModule.castPiece (by simp) gH) =
        GradedLoc.mk (T := step1 H.toModule j) rj fj := by
    intro j rj fj hpoly
    rw [GradedLoc.mk_eq_iff]
    refine ⟨rj, Nat.zero_le rj, le_rfl, ?_⟩
    rw [shiftTo_refl, shiftTo_apply, iterStep_step1]
    apply Subtype.ext; apply Subtype.ext; funext idx; apply Subtype.ext
    dsimp only [H]
    simp only [sub_castPiece_val, sub_actPow_val, E0_castPiece_val, E0_actPow_val, Nat.sub_zero]
    exact hpoly idx
  refine Prod.ext (hmk 0 r0 f0 fun idx ↦ ?_)
    (Prod.ext (hmk 1 r1 f1 fun idx ↦ ?_) (hmk 2 r2 f2 hg_mul))
  · apply mul_left_cancel₀ (pow_ne_zero r2 (MvPolynomial.X_ne_zero 2))
    calc MvPolynomial.X 2 ^ r2 * (MvPolynomial.X 0 ^ r0 * (g_sym idx).val)
        = MvPolynomial.X 0 ^ r0 * (MvPolynomial.X 2 ^ r2 * (g_sym idx).val) := by ring
      _ = MvPolynomial.X 0 ^ r0 * (f2.val.val idx).val := by rw [hg_mul]
      _ = MvPolynomial.X 2 ^ r2 * (f0.val.val idx).val := hrel02 idx
  · apply mul_left_cancel₀ (pow_ne_zero r2 (MvPolynomial.X_ne_zero 2))
    calc MvPolynomial.X 2 ^ r2 * (MvPolynomial.X 1 ^ r1 * (g_sym idx).val)
        = MvPolynomial.X 1 ^ r1 * (MvPolynomial.X 2 ^ r2 * (g_sym idx).val) := by ring
      _ = MvPolynomial.X 1 ^ r1 * (f2.val.val idx).val := by rw [hg_mul]
      _ = MvPolynomial.X 2 ^ r2 * (f1.val.val idx).val := hrel12 idx

/-- `h⁰(H_n) ≤ dim_ℂ (H_n)_{d - 3}` via global section surjectivity and multiplication by
`X₂^{d - 3}`. -/
theorem finrank_H0_orbifoldSubmodule_le {d : ℕ} (A : LineArrangementForms d) (n : ℕ) :
    Module.finrank ℂ (cechComplex (orbifoldSubmodule A n).toModule).H0 ≤
      Module.finrank ℂ ((orbifoldSubmodule A n).sub ((d : ℤ) - 3)) := by
  let H := orbifoldSubmodule A n
  have _ : FiniteDimensional ℂ (H.sub 0) := orbifoldSubmodule_piece_finiteDimensional A n 0
  have _ : FiniteDimensional ℂ (H.sub ((d : ℤ) - 3)) :=
    orbifoldSubmodule_piece_finiteDimensional A n ((d : ℤ) - 3)
  have h0 : Module.finrank ℂ (cechComplex H.toModule).H0 ≤ Module.finrank ℂ (H.sub 0) :=
    LinearMap.finrank_le_finrank_of_surjective (globalToH0_orbifoldSubmodule_surjective A n)
  have hd : 3 ≤ d := A.hd
  let emb : H.toModule.piece 0 →ₗ[ℂ] H.toModule.piece ((d : ℤ) - 3) :=
    (H.toModule.castPiece (by omega : (0 : ℤ) + ((d - 3 : ℕ) : ℤ) = (d : ℤ) - 3)
      |>.toLinearMap).comp (H.toModule.actPow 2 (d - 3) 0)
  have hemb_inj : Function.Injective emb := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    apply Subtype.ext; apply Subtype.ext; funext idx; apply Subtype.ext
    have hval := congrArg (fun y : H.toModule.piece ((d : ℤ) - 3) ↦ (y.val.val idx).val) hx
    dsimp only [emb, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at hval
    rw [sub_castPiece_val, sub_actPow_val, E0_castPiece_val, E0_actPow_val] at hval
    exact (mul_eq_zero.mp hval).resolve_left (pow_ne_zero (d - 3) (MvPolynomial.X_ne_zero 2))
  exact h0.trans (LinearMap.finrank_le_finrank_of_injective hemb_inj)

/-- If `(H_n)_{-1} = ⊥`, then `dim_ℂ (H_n)_{d - 3} ≤ (d - 2)(2n + 1)(4n + d)`. -/
theorem finrank_orbifoldSubmodule_d_sub_3_le_of_neg_one_eq_bot {d : ℕ}
    (A : LineArrangementForms d) (n : ℕ)
    (hbot : (orbifoldSubmodule A n).sub (-1) = ⊥) :
    Module.finrank ℂ ((orbifoldSubmodule A n).sub ((d : ℤ) - 3)) ≤
      (d - 2) * (2 * n + 1) * (4 * n + d) := by
  let H := orbifoldSubmodule A n
  have hd : 3 ≤ d := A.hd
  let qmap : H.sub ((d : ℤ) - 3) →ₗ[ℂ]
      ((E0 n).piece ((d : ℤ) - 3) ⧸ E0MulX2PowRange n (d - 2) ((d : ℤ) - 3)) :=
    (E0MulX2PowRange n (d - 2) ((d : ℤ) - 3)).mkQ.comp (H.sub ((d : ℤ) - 3)).subtype
  have hq_inj : Function.Injective qmap := by
    rw [injective_iff_map_eq_zero]
    intro f hf
    dsimp only [qmap, LinearMap.comp_apply, Submodule.subtype_apply, Submodule.mkQ_apply] at hf
    rw [Submodule.Quotient.mk_eq_zero] at hf
    rcases hf with ⟨g, hg⟩
    dsimp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at hg
    have hdeg1 : ((d : ℤ) - 3) - ((d - 2 : ℕ) : ℤ) = -1 := by omega
    let g1 : (E0 n).piece (-1) := (E0 n).castPiece hdeg1 g
    have hdeg2 : (-1 : ℤ) + ((d - 2 : ℕ) : ℤ) = (d : ℤ) - 3 := by omega
    have hact_eq : (E0 n).castPiece hdeg2 ((E0 n).actPow 2 (d - 2) (-1) g1) = f.val := by
      dsimp only [g1]
      rw [GradedP2Module.castPiece_actPow, GradedP2Module.castPiece_trans]
      exact hg
    have hact_mem : (E0 n).actPow 2 (d - 2) (-1) g1 ∈ H.sub (-1 + ((d - 2 : ℕ) : ℤ)) := by
      have hback : (E0 n).castPiece hdeg2.symm f.val ∈ H.sub (-1 + ((d - 2 : ℕ) : ℤ)) :=
        sub_castPiece_mem H hdeg2.symm f.property
      rwa [← hact_eq, GradedP2Module.castPiece_trans, GradedP2Module.castPiece_refl] at hback
    have hg1_mem : g1 ∈ H.sub (-1) := orbifoldSubmodule_X2_saturated A n (d - 2) (-1) g1 hact_mem
    rw [hbot, Submodule.mem_bot] at hg1_mem
    apply Subtype.ext
    rw [← hact_eq, hg1_mem, map_zero, map_zero]; rfl
  exact (LinearMap.finrank_le_finrank_of_injective hq_inj).trans
    (finrank_E0_mod_X2_pow_d_le n d hd)

/-! ### Part 3: Arrangement polynomial, Koszul 1-forms, and frame transition symmetry -/

/-- The defining polynomial `∏_{i : Fin d} L_i` of the line arrangement `A`. -/
noncomputable def arrPoly {d : ℕ} (A : LineArrangementForms d) : Poly3 :=
  ∏ i : Fin d, A.linePoly i

theorem arrPoly_def {d : ℕ} (A : LineArrangementForms d) :
    arrPoly A = ∏ i : Fin d, A.linePoly i := rfl

/-- `arrPoly A` is homogeneous of degree `d`. -/
theorem arrPoly_isHomogeneous {d : ℕ} (A : LineArrangementForms d) :
    (arrPoly A).IsHomogeneous d := by
  have h : (∏ i : Fin d, A.linePoly i).IsHomogeneous (∑ _i : Fin d, (1 : ℕ)) :=
    MvPolynomial.IsHomogeneous.prod Finset.univ (fun i ↦ A.linePoly i) (fun _ ↦ 1)
      fun i _ ↦ linearFormPoly_isHomogeneous (A.forms i)
  simpa [arrPoly] using h

/-- `arrPoly A` is nonzero. -/
theorem arrPoly_ne_zero {d : ℕ} (A : LineArrangementForms d) : arrPoly A ≠ 0 := by
  rw [arrPoly, Finset.prod_ne_zero_iff]
  intro i _
  exact linearFormPoly_ne_zero (A.ne_zero i)

/-- Product of all lines of `A` except line `i`. -/
noncomputable def arrPolyRest {d : ℕ} (A : LineArrangementForms d) (i : Fin d) : Poly3 :=
  ∏ j ∈ Finset.univ.erase i, A.linePoly j

theorem arrPolyRest_def {d : ℕ} (A : LineArrangementForms d) (i : Fin d) :
    arrPolyRest A i = ∏ j ∈ Finset.univ.erase i, A.linePoly j := rfl

/-- `arrPolyRest A i` is homogeneous of degree `d - 1`. -/
theorem arrPolyRest_isHomogeneous {d : ℕ} (A : LineArrangementForms d) (i : Fin d) :
    (arrPolyRest A i).IsHomogeneous (d - 1) := by
  have h := MvPolynomial.IsHomogeneous.prod (Finset.univ.erase i) (fun j ↦ A.linePoly j)
    (fun _ ↦ 1) fun j _ ↦ linearFormPoly_isHomogeneous (A.forms j)
  simpa [arrPolyRest, Finset.card_erase_of_mem (Finset.mem_univ i)] using h

/-- Factorization `arrPoly A = A.linePoly i * arrPolyRest A i`. -/
theorem arrPoly_eq_mul_rest {d : ℕ} (A : LineArrangementForms d) (i : Fin d) :
    arrPoly A = A.linePoly i * arrPolyRest A i :=
  (Finset.mul_prod_erase Finset.univ (fun j ↦ A.linePoly j) (Finset.mem_univ i)).symm

/-- The Koszul 1-form generators `α_r(v) = (v × T)_r` in `SymPoly`. -/
noncomputable def alphaPoly (v : Fin 3 → Poly3) : Fin 3 → SymPoly
  | 0 => MvPolynomial.C (v 1) * MvPolynomial.X 2 - MvPolynomial.C (v 2) * MvPolynomial.X 1
  | 1 => MvPolynomial.C (v 2) * MvPolynomial.X 0 - MvPolynomial.C (v 0) * MvPolynomial.X 2
  | 2 => MvPolynomial.C (v 0) * MvPolynomial.X 1 - MvPolynomial.C (v 1) * MvPolynomial.X 0

@[simp] theorem alphaPoly_zero (v : Fin 3 → Poly3) :
    alphaPoly v 0 =
      MvPolynomial.C (v 1) * MvPolynomial.X 2 - MvPolynomial.C (v 2) * MvPolynomial.X 1 := rfl

@[simp] theorem alphaPoly_one (v : Fin 3 → Poly3) :
    alphaPoly v 1 =
      MvPolynomial.C (v 2) * MvPolynomial.X 0 - MvPolynomial.C (v 0) * MvPolynomial.X 2 := rfl

@[simp] theorem alphaPoly_two (v : Fin 3 → Poly3) :
    alphaPoly v 2 =
      MvPolynomial.C (v 0) * MvPolynomial.X 1 - MvPolynomial.C (v 1) * MvPolynomial.X 0 := rfl

/-- Each Koszul 1-form `alphaPoly v r` is homogeneous of degree `1` in `T`. -/
theorem alphaPoly_isHomogeneous (v : Fin 3 → Poly3) (r : Fin 3) :
    (alphaPoly v r).IsHomogeneous 1 := by
  have hCX : ∀ (p : Poly3) (j : Fin 3), (MvPolynomial.C p * MvPolynomial.X j).IsHomogeneous 1 :=
    fun p j ↦ by
      have h1 := MvPolynomial.isHomogeneous_C (Fin 3) p
      have h2 := MvPolynomial.isHomogeneous_X Poly3 j
      simpa using h1.mul h2
  fin_cases r
  · exact (hCX _ 2).sub (hCX _ 1)
  · exact (hCX _ 0).sub (hCX _ 2)
  · exact (hCX _ 1).sub (hCX _ 0)

private lemma symPoly_mul_coeff_mem_homogSubmodule {d₁ d₂ : ℤ} {P Q : SymPoly}
    (hP : ∀ e, P.coeff e ∈ homogSubmodule d₁) (hQ : ∀ e, Q.coeff e ∈ homogSubmodule d₂)
    (e : Fin 3 →₀ ℕ) : (P * Q).coeff e ∈ homogSubmodule (d₁ + d₂) := by
  rw [MvPolynomial.coeff_mul]
  refine Submodule.sum_mem _ fun x _ ↦ ?_
  by_cases h1 : d₁ < 0
  · have hz := eq_zero_of_mem_homogSubmodule_neg h1 (hP x.1)
    rw [hz, zero_mul]; exact Submodule.zero_mem _
  · by_cases h2 : d₂ < 0
    · have hz := eq_zero_of_mem_homogSubmodule_neg h2 (hQ x.2)
      rw [hz, mul_zero]; exact Submodule.zero_mem _
    · have hp1 : (P.coeff x.1).IsHomogeneous d₁.toNat :=
        mem_homogSubmodule_iff_isHomogeneous.mp (by rw [Int.toNat_of_nonneg (by omega)]; exact hP _)
      have hq2 : (Q.coeff x.2).IsHomogeneous d₂.toNat :=
        mem_homogSubmodule_iff_isHomogeneous.mp (by rw [Int.toNat_of_nonneg (by omega)]; exact hQ _)
      have hmul := hp1.mul hq2
      have hcast : ((d₁.toNat + d₂.toNat : ℕ) : ℤ) = d₁ + d₂ := by omega
      rw [← hcast]
      exact mem_homogSubmodule_iff_isHomogeneous.mpr hmul

private lemma symPoly_pow_coeff_mem_homogSubmodule {P : SymPoly}
    (hP : ∀ e, P.coeff e ∈ homogSubmodule 1) (k : ℕ) (e : Fin 3 →₀ ℕ) :
    (P ^ k).coeff e ∈ homogSubmodule k := by
  induction k generalizing e with
  | zero =>
    rw [pow_zero, MvPolynomial.coeff_one]
    split_ifs
    · exact mem_homogSubmodule_iff_isHomogeneous.mpr (MvPolynomial.isHomogeneous_one (Fin 3) ℂ)
    · exact Submodule.zero_mem _
  | succ k ih =>
    rw [pow_succ, Nat.cast_succ]
    exact symPoly_mul_coeff_mem_homogSubmodule ih hP e

private lemma alphaPoly_coeff_mem_homogSubmodule {v : Fin 3 → Poly3}
    (hv : ∀ j, (v j).IsHomogeneous 1) (r : Fin 3) (e : Fin 3 →₀ ℕ) :
    (alphaPoly v r).coeff e ∈ homogSubmodule 1 := by
  have hCX : ∀ (j k : Fin 3),
      (MvPolynomial.C (v j) * MvPolynomial.X k : SymPoly).coeff e ∈ homogSubmodule 1 := by
    intro j k
    rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
    split_ifs
    · rw [mul_one]; exact mem_homogSubmodule_iff_isHomogeneous.mpr (hv j)
    · rw [mul_zero]; exact Submodule.zero_mem _
  fin_cases r
  · change (alphaPoly v 0).coeff e ∈ homogSubmodule 1
    rw [alphaPoly_zero, AddMonoidAlgebra.coeff_sub, sub_apply]
    exact Submodule.sub_mem _ (hCX 1 2) (hCX 2 1)
  · change (alphaPoly v 1).coeff e ∈ homogSubmodule 1
    rw [alphaPoly_one, AddMonoidAlgebra.coeff_sub, sub_apply]
    exact Submodule.sub_mem _ (hCX 2 0) (hCX 0 2)
  · change (alphaPoly v 2).coeff e ∈ homogSubmodule 1
    rw [alphaPoly_two, AddMonoidAlgebra.coeff_sub, sub_apply]
    exact Submodule.sub_mem _ (hCX 0 1) (hCX 1 0)

/-- Each Koszul 1-form `alphaPoly v r` is annihilated by `eulerDeriv v`. -/
theorem eulerDeriv_alphaPoly (v : Fin 3 → Poly3) (r : Fin 3) :
    eulerDeriv v (alphaPoly v r) = 0 := by
  fin_cases r
  · simp [alphaPoly_zero, eulerDeriv_apply, MvPolynomial.pderiv_X]; ring
  · simp [alphaPoly_one, eulerDeriv_apply, MvPolynomial.pderiv_X]; ring
  · simp [alphaPoly_two, eulerDeriv_apply, MvPolynomial.pderiv_X]; ring

/-- Fundamental Koszul syzygy `v₀ α₀(v) + v₁ α₁(v) + v₂ α₂(v) = 0`. -/
theorem alphaPoly_syzygy (v : Fin 3 → Poly3) :
    MvPolynomial.C (v 0) * alphaPoly v 0 +
    MvPolynomial.C (v 1) * alphaPoly v 1 +
    MvPolynomial.C (v 2) * alphaPoly v 2 = 0 := by
  simp only [alphaPoly_zero, alphaPoly_one, alphaPoly_two]
  ring

/-- Cofactor identities `cof(M) = det(M) · B` for `3 × 3` inverse matrices `M * B = 1`. -/
theorem cofactor_eq_det_mul_inv {M B : Matrix (Fin 3) (Fin 3) ℂ}
    (hMB : M * B = 1) :
    (M 1 1 * M 2 2 - M 1 2 * M 2 1 = M.det * B 0 0) ∧
    (M 2 1 * M 0 2 - M 2 2 * M 0 1 = M.det * B 0 1) ∧
    (M 0 1 * M 1 2 - M 0 2 * M 1 1 = M.det * B 0 2) ∧
    (M 1 2 * M 2 0 - M 1 0 * M 2 2 = M.det * B 1 0) ∧
    (M 2 2 * M 0 0 - M 2 0 * M 0 2 = M.det * B 1 1) ∧
    (M 0 2 * M 1 0 - M 0 0 * M 1 2 = M.det * B 1 2) ∧
    (M 1 0 * M 2 1 - M 1 1 * M 2 0 = M.det * B 2 0) ∧
    (M 2 0 * M 0 1 - M 2 1 * M 0 0 = M.det * B 2 1) ∧
    (M 0 0 * M 1 1 - M 0 1 * M 1 0 = M.det * B 2 2) := by
  let C : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of
    ![![M 1 1 * M 2 2 - M 1 2 * M 2 1, M 2 1 * M 0 2 - M 2 2 * M 0 1,
        M 0 1 * M 1 2 - M 0 2 * M 1 1],
      ![M 1 2 * M 2 0 - M 1 0 * M 2 2, M 2 2 * M 0 0 - M 2 0 * M 0 2,
        M 0 2 * M 1 0 - M 0 0 * M 1 2],
      ![M 1 0 * M 2 1 - M 1 1 * M 2 0, M 2 0 * M 0 1 - M 2 1 * M 0 0,
        M 0 0 * M 1 1 - M 0 1 * M 1 0]]
  have hCM : C * M = M.det • (1 : Matrix (Fin 3) (Fin 3) ℂ) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [C, Matrix.mul_apply, Matrix.det_fin_three, Fin.sum_univ_three] <;> ring
  have hCB : C = M.det • B := by
    calc C = C * (M * B) := by rw [hMB, Matrix.mul_one]
      _ = (C * M) * B := (Matrix.mul_assoc C M B).symm
      _ = (M.det • (1 : Matrix (Fin 3) (Fin 3) ℂ)) * B := by rw [hCM]
      _ = M.det • B := by rw [Matrix.smul_mul, Matrix.one_mul]
  have hent : ∀ s r : Fin 3, C s r = M.det * B s r := fun s r ↦ by
    simpa [Matrix.smul_apply, smul_eq_mul] using
      congrArg (fun X : Matrix (Fin 3) (Fin 3) ℂ ↦ X s r) hCB
  exact ⟨hent 0 0, hent 0 1, hent 0 2, hent 1 0, hent 1 1, hent 1 2,
    hent 2 0, hent 2 1, hent 2 2⟩

/-- Frame transformation law for the Koszul 1-form generators `alphaPoly F.form r`. -/
theorem symSubst_M_alphaPoly {a : Fin 3 → ℂ} (F : LinearFrame a) (r : Fin 3) :
    symSubst F.M (alphaPoly F.form r) =
      MvPolynomial.C (MvPolynomial.C F.M.det) *
        (MvPolynomial.C (MvPolynomial.C (F.B 0 r)) * alphaPoly MvPolynomial.X 0 +
         MvPolynomial.C (MvPolynomial.C (F.B 1 r)) * alphaPoly MvPolynomial.X 1 +
         MvPolynomial.C (MvPolynomial.C (F.B 2 r)) * alphaPoly MvPolynomial.X 2) := by
  obtain ⟨c00, c01, c02, c10, c11, c12, c20, c21, c22⟩ := cofactor_eq_det_mul_inv F.mul_MB
  have hform : ∀ s : Fin 3, F.form s =
      MvPolynomial.C (F.M s 0) * MvPolynomial.X 0 +
      MvPolynomial.C (F.M s 1) * MvPolynomial.X 1 +
      MvPolynomial.C (F.M s 2) * MvPolynomial.X 2 := fun s ↦ by
    change linearFormPoly (F.M s) = _
    rw [linearFormPoly_def]
    simp only [Algebra.smul_def, MvPolynomial.algebraMap_eq]
  have hX : ∀ s : Fin 3, symSubst F.M (MvPolynomial.X s) =
      MvPolynomial.C (MvPolynomial.C (F.M s 0)) * MvPolynomial.X 0 +
      MvPolynomial.C (MvPolynomial.C (F.M s 1)) * MvPolynomial.X 1 +
      MvPolynomial.C (MvPolynomial.C (F.M s 2)) * MvPolynomial.X 2 :=
    fun s ↦ MvPolynomial.aeval_X _ s
  have hC : ∀ p : Poly3, symSubst F.M (MvPolynomial.C p) = MvPolynomial.C p :=
    fun p ↦ by rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, MvPolynomial.algebraMap_eq]
  have hmul : ∀ x y : ℂ, (MvPolynomial.C (MvPolynomial.C (x * y) : Poly3) : SymPoly) =
      MvPolynomial.C (MvPolynomial.C x) * MvPolynomial.C (MvPolynomial.C y) :=
    fun x y ↦ by rw [map_mul, map_mul]
  have hsub : ∀ x y : ℂ, (MvPolynomial.C (MvPolynomial.C (x - y) : Poly3) : SymPoly) =
      MvPolynomial.C (MvPolynomial.C x) - MvPolynomial.C (MvPolynomial.C y) :=
    fun x y ↦ by rw [map_sub, map_sub]
  fin_cases r
  · change symSubst F.M (alphaPoly F.form 0) =
      MvPolynomial.C (MvPolynomial.C F.M.det) *
        (MvPolynomial.C (MvPolynomial.C (F.B 0 0)) * alphaPoly MvPolynomial.X 0 +
         MvPolynomial.C (MvPolynomial.C (F.B 1 0)) * alphaPoly MvPolynomial.X 1 +
         MvPolynomial.C (MvPolynomial.C (F.B 2 0)) * alphaPoly MvPolynomial.X 2)
    simp only [alphaPoly_zero, alphaPoly_one, alphaPoly_two, map_sub, map_mul, hC, hX, hform,
      map_add]
    have e0 := congrArg (fun z : ℂ ↦ (MvPolynomial.C (MvPolynomial.C z) : SymPoly)) c00
    have e1 := congrArg (fun z : ℂ ↦ (MvPolynomial.C (MvPolynomial.C z) : SymPoly)) c10
    have e2 := congrArg (fun z : ℂ ↦ (MvPolynomial.C (MvPolynomial.C z) : SymPoly)) c20
    simp only [hmul, hsub] at e0 e1 e2
    conv_rhs =>
      rw [mul_add, mul_add, ← mul_assoc, ← mul_assoc, ← mul_assoc, ← e0, ← e1, ← e2]
    ring
  · change symSubst F.M (alphaPoly F.form 1) =
      MvPolynomial.C (MvPolynomial.C F.M.det) *
        (MvPolynomial.C (MvPolynomial.C (F.B 0 1)) * alphaPoly MvPolynomial.X 0 +
         MvPolynomial.C (MvPolynomial.C (F.B 1 1)) * alphaPoly MvPolynomial.X 1 +
         MvPolynomial.C (MvPolynomial.C (F.B 2 1)) * alphaPoly MvPolynomial.X 2)
    simp only [alphaPoly_zero, alphaPoly_one, alphaPoly_two, map_sub, map_mul, hC, hX, hform,
      map_add]
    have e0 := congrArg (fun z : ℂ ↦ (MvPolynomial.C (MvPolynomial.C z) : SymPoly)) c01
    have e1 := congrArg (fun z : ℂ ↦ (MvPolynomial.C (MvPolynomial.C z) : SymPoly)) c11
    have e2 := congrArg (fun z : ℂ ↦ (MvPolynomial.C (MvPolynomial.C z) : SymPoly)) c21
    simp only [hmul, hsub] at e0 e1 e2
    conv_rhs =>
      rw [mul_add, mul_add, ← mul_assoc, ← mul_assoc, ← mul_assoc, ← e0, ← e1, ← e2]
    ring
  · change symSubst F.M (alphaPoly F.form 2) =
      MvPolynomial.C (MvPolynomial.C F.M.det) *
        (MvPolynomial.C (MvPolynomial.C (F.B 0 2)) * alphaPoly MvPolynomial.X 0 +
         MvPolynomial.C (MvPolynomial.C (F.B 1 2)) * alphaPoly MvPolynomial.X 1 +
         MvPolynomial.C (MvPolynomial.C (F.B 2 2)) * alphaPoly MvPolynomial.X 2)
    simp only [alphaPoly_zero, alphaPoly_one, alphaPoly_two, map_sub, map_mul, hC, hX, hform,
      map_add]
    have e0 := congrArg (fun z : ℂ ↦ (MvPolynomial.C (MvPolynomial.C z) : SymPoly)) c02
    have e1 := congrArg (fun z : ℂ ↦ (MvPolynomial.C (MvPolynomial.C z) : SymPoly)) c12
    have e2 := congrArg (fun z : ℂ ↦ (MvPolynomial.C (MvPolynomial.C z) : SymPoly)) c22
    simp only [hmul, hsub] at e0 e1 e2
    conv_rhs =>
      rw [mul_add, mul_add, ← mul_assoc, ← mul_assoc, ← mul_assoc, ← e0, ← e1, ← e2]
    ring

private lemma triMultinom_eq_choose (N : ℕ) (idx : TriIndex N) :
    triMultinom N idx = N.choose (triA idx) * (N - triA idx).choose (triB idx) := rfl

private lemma triMultinom_mul_factorials (N : ℕ) (idx : TriIndex N) :
    triMultinom N idx * (triA idx).factorial * (triB idx).factorial * (triC idx).factorial =
      N.factorial := by
  have hsum := triA_add_triB_add_triC idx
  have h1 : N.choose (triA idx) * (triA idx).factorial * (N - triA idx).factorial = N.factorial :=
    Nat.choose_mul_factorial_mul_factorial (by omega)
  have h2 : (N - triA idx).choose (triB idx) * (triB idx).factorial *
      (N - triA idx - triB idx).factorial = (N - triA idx).factorial :=
    Nat.choose_mul_factorial_mul_factorial (by omega)
  have hc : N - triA idx - triB idx = triC idx := by omega
  rw [hc] at h2
  rw [triMultinom_eq_choose]
  calc N.choose (triA idx) * (N - triA idx).choose (triB idx) * (triA idx).factorial *
        (triB idx).factorial * (triC idx).factorial
      = N.choose (triA idx) * (triA idx).factorial *
        ((N - triA idx).choose (triB idx) * (triB idx).factorial * (triC idx).factorial) := by ring
    _ = N.choose (triA idx) * (triA idx).factorial * (N - triA idx).factorial := by rw [h2]
    _ = N.factorial := h1

private lemma coeff_linear_pow {R : Type*} [CommRing R] (a : Fin 3 → R) (N : ℕ)
    (e : Fin 3 →₀ ℕ) (he : e 0 + e 1 + e 2 = N) :
    ((MvPolynomial.C (a 0) * MvPolynomial.X (0 : Fin 3) +
      MvPolynomial.C (a 1) * MvPolynomial.X (1 : Fin 3) +
      MvPolynomial.C (a 2) * MvPolynomial.X (2 : Fin 3)) ^ N).coeff e =
      (triMultinom N (mkTri N (e 0) (e 1) (by omega)) : R) *
        (a 0 ^ e 0 * a 1 ^ e 1 * a 2 ^ e 2) := by
  induction N generalizing e with
  | zero =>
    have he0 : e = 0 := by ext j; fin_cases j <;> simp <;> omega
    subst he0
    simp [triMultinom_eq_choose, triA_mkTri, triB_mkTri]
  | succ N ih =>
    rw [pow_succ', add_mul, add_mul, AddMonoidAlgebra.coeff_add, add_apply,
      AddMonoidAlgebra.coeff_add, add_apply]
    have hstep : ∀ j : Fin 3,
        (MvPolynomial.C (a j) * MvPolynomial.X j *
          (MvPolynomial.C (a 0) * MvPolynomial.X (0 : Fin 3) +
           MvPolynomial.C (a 1) * MvPolynomial.X (1 : Fin 3) +
           MvPolynomial.C (a 2) * MvPolynomial.X (2 : Fin 3)) ^ N).coeff e =
        if h : 1 ≤ e j then
          a j * ((MvPolynomial.C (a 0) * MvPolynomial.X (0 : Fin 3) +
                  MvPolynomial.C (a 1) * MvPolynomial.X (1 : Fin 3) +
                  MvPolynomial.C (a 2) * MvPolynomial.X (2 : Fin 3)) ^ N).coeff
            (e - Finsupp.single j 1)
        else 0 := by
      intro j
      rw [mul_assoc, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X_mul']
      by_cases hj : j ∈ e.support
      · have h1 : 1 ≤ e j := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hj)
        simp only [hj, h1, ↓reduceDIte, ↓reduceIte]
      · have h1 : ¬ (1 ≤ e j) := by
          have := Finsupp.notMem_support_iff.mp hj; omega
        simp only [hj, h1, ↓reduceDIte, ↓reduceIte, mul_zero]
    rw [hstep 0, hstep 1, hstep 2]
    let m0 : ℕ := if h : 1 ≤ e 0 then triMultinom N (mkTri N (e 0 - 1) (e 1) (by omega)) else 0
    let m1 : ℕ := if h : 1 ≤ e 1 then triMultinom N (mkTri N (e 0) (e 1 - 1) (by omega)) else 0
    let m2 : ℕ := if h : 1 ≤ e 2 then triMultinom N (mkTri N (e 0) (e 1) (by omega)) else 0
    have h0 : (if h : 1 ≤ e 0 then
          a 0 * ((MvPolynomial.C (a 0) * MvPolynomial.X (0 : Fin 3) +
                  MvPolynomial.C (a 1) * MvPolynomial.X (1 : Fin 3) +
                  MvPolynomial.C (a 2) * MvPolynomial.X (2 : Fin 3)) ^ N).coeff
            (e - Finsupp.single (0 : Fin 3) 1)
        else 0) = (m0 : R) * (a 0 ^ e 0 * a 1 ^ e 1 * a 2 ^ e 2) := by
      by_cases h : 1 ≤ e 0
      · let e' : Fin 3 →₀ ℕ := e - Finsupp.single 0 1
        have hsum : e' 0 + e' 1 + e' 2 = N := by
          simp only [e', Finsupp.tsub_apply, Finsupp.single_apply, Fin.reduceEq, ↓reduceIte]
          omega
        simp only [h, ↓reduceDIte, m0]
        change a 0 * _ = _
        rw [ih e' hsum]
        simp only [e', Finsupp.tsub_apply, Finsupp.single_apply, Fin.reduceEq, ↓reduceIte,
          Nat.sub_zero]
        have hpow : a 0 * a 0 ^ (e 0 - 1) = a 0 ^ e 0 := by
          rw [← pow_succ', Nat.sub_add_cancel h]
        calc a 0 * ((triMultinom N (mkTri N (e 0 - 1) (e 1) (by omega)) : R) *
              (a 0 ^ (e 0 - 1) * a 1 ^ e 1 * a 2 ^ e 2))
            = (triMultinom N (mkTri N (e 0 - 1) (e 1) (by omega)) : R) *
              ((a 0 * a 0 ^ (e 0 - 1)) * a 1 ^ e 1 * a 2 ^ e 2) := by ring
          _ = _ := by rw [hpow]
      · simp only [h, ↓reduceDIte, m0, Nat.cast_zero, zero_mul]
    have h1 : (if h : 1 ≤ e 1 then
          a 1 * ((MvPolynomial.C (a 0) * MvPolynomial.X (0 : Fin 3) +
                  MvPolynomial.C (a 1) * MvPolynomial.X (1 : Fin 3) +
                  MvPolynomial.C (a 2) * MvPolynomial.X (2 : Fin 3)) ^ N).coeff
            (e - Finsupp.single (1 : Fin 3) 1)
        else 0) = (m1 : R) * (a 0 ^ e 0 * a 1 ^ e 1 * a 2 ^ e 2) := by
      by_cases h : 1 ≤ e 1
      · let e' : Fin 3 →₀ ℕ := e - Finsupp.single 1 1
        have hsum : e' 0 + e' 1 + e' 2 = N := by
          simp only [e', Finsupp.tsub_apply, Finsupp.single_apply, Fin.reduceEq, ↓reduceIte]
          omega
        simp only [h, ↓reduceDIte, m1]
        change a 1 * _ = _
        rw [ih e' hsum]
        simp only [e', Finsupp.tsub_apply, Finsupp.single_apply, Fin.reduceEq, ↓reduceIte,
          Nat.sub_zero]
        have hpow : a 1 * a 1 ^ (e 1 - 1) = a 1 ^ e 1 := by
          rw [← pow_succ', Nat.sub_add_cancel h]
        calc a 1 * ((triMultinom N (mkTri N (e 0) (e 1 - 1) (by omega)) : R) *
              (a 0 ^ e 0 * a 1 ^ (e 1 - 1) * a 2 ^ e 2))
            = (triMultinom N (mkTri N (e 0) (e 1 - 1) (by omega)) : R) *
              (a 0 ^ e 0 * (a 1 * a 1 ^ (e 1 - 1)) * a 2 ^ e 2) := by ring
          _ = _ := by rw [hpow]
      · simp only [h, ↓reduceDIte, m1, Nat.cast_zero, zero_mul]
    have h2 : (if h : 1 ≤ e 2 then
          a 2 * ((MvPolynomial.C (a 0) * MvPolynomial.X (0 : Fin 3) +
                  MvPolynomial.C (a 1) * MvPolynomial.X (1 : Fin 3) +
                  MvPolynomial.C (a 2) * MvPolynomial.X (2 : Fin 3)) ^ N).coeff
            (e - Finsupp.single (2 : Fin 3) 1)
        else 0) = (m2 : R) * (a 0 ^ e 0 * a 1 ^ e 1 * a 2 ^ e 2) := by
      by_cases h : 1 ≤ e 2
      · let e' : Fin 3 →₀ ℕ := e - Finsupp.single 2 1
        have hsum : e' 0 + e' 1 + e' 2 = N := by
          simp only [e', Finsupp.tsub_apply, Finsupp.single_apply, Fin.reduceEq, ↓reduceIte]
          omega
        simp only [h, ↓reduceDIte, m2]
        change a 2 * _ = _
        rw [ih e' hsum]
        simp only [e', Finsupp.tsub_apply, Finsupp.single_apply, Fin.reduceEq, ↓reduceIte,
          Nat.sub_zero]
        have hpow : a 2 * a 2 ^ (e 2 - 1) = a 2 ^ e 2 := by
          rw [← pow_succ', Nat.sub_add_cancel h]
        calc a 2 * ((triMultinom N (mkTri N (e 0) (e 1) (by omega)) : R) *
              (a 0 ^ e 0 * a 1 ^ e 1 * a 2 ^ (e 2 - 1)))
            = (triMultinom N (mkTri N (e 0) (e 1) (by omega)) : R) *
              (a 0 ^ e 0 * a 1 ^ e 1 * (a 2 * a 2 ^ (e 2 - 1))) := by ring
          _ = _ := by rw [hpow]
      · simp only [h, ↓reduceDIte, m2, Nat.cast_zero, zero_mul]
    have hpascal : m0 + m1 + m2 = triMultinom (N + 1) (mkTri (N + 1) (e 0) (e 1) (by omega)) := by
      have hfac_pos : 0 < (e 0).factorial * (e 1).factorial * (e 2).factorial :=
        Nat.mul_pos (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _))
          (Nat.factorial_pos _)
      apply Nat.eq_of_mul_eq_mul_right hfac_pos
      have hm0 : m0 * ((e 0).factorial * (e 1).factorial * (e 2).factorial) =
          e 0 * N.factorial := by
        by_cases h : 1 ≤ e 0
        · simp only [m0, h, ↓reduceDIte]
          have hmf := triMultinom_mul_factorials N (mkTri N (e 0 - 1) (e 1) (by omega))
          rw [triA_mkTri, triB_mkTri, triC_mkTri] at hmf
          have hc : N - (e 0 - 1) - e 1 = e 2 := by omega
          rw [hc] at hmf
          have hf0 : (e 0).factorial = e 0 * (e 0 - 1).factorial := by
            conv_lhs => rw [← Nat.sub_add_cancel h]
            rw [Nat.factorial_succ, Nat.sub_add_cancel h]
          rw [hf0]
          calc triMultinom N (mkTri N (e 0 - 1) (e 1) (by omega)) *
                (e 0 * (e 0 - 1).factorial * (e 1).factorial * (e 2).factorial)
              = e 0 * (triMultinom N (mkTri N (e 0 - 1) (e 1) (by omega)) *
                  (e 0 - 1).factorial * (e 1).factorial * (e 2).factorial) := by ring
            _ = e 0 * N.factorial := by rw [hmf]
        · have hz : e 0 = 0 := by omega
          simp [m0, hz]
      have hm1 : m1 * ((e 0).factorial * (e 1).factorial * (e 2).factorial) =
          e 1 * N.factorial := by
        by_cases h : 1 ≤ e 1
        · simp only [m1, h, ↓reduceDIte]
          have hmf := triMultinom_mul_factorials N (mkTri N (e 0) (e 1 - 1) (by omega))
          rw [triA_mkTri, triB_mkTri, triC_mkTri] at hmf
          have hc : N - e 0 - (e 1 - 1) = e 2 := by omega
          rw [hc] at hmf
          have hf1 : (e 1).factorial = e 1 * (e 1 - 1).factorial := by
            conv_lhs => rw [← Nat.sub_add_cancel h]
            rw [Nat.factorial_succ, Nat.sub_add_cancel h]
          rw [hf1]
          calc triMultinom N (mkTri N (e 0) (e 1 - 1) (by omega)) *
                ((e 0).factorial * (e 1 * (e 1 - 1).factorial) * (e 2).factorial)
              = e 1 * (triMultinom N (mkTri N (e 0) (e 1 - 1) (by omega)) *
                  (e 0).factorial * (e 1 - 1).factorial * (e 2).factorial) := by ring
            _ = e 1 * N.factorial := by rw [hmf]
        · have hz : e 1 = 0 := by omega
          simp [m1, hz]
      have hm2 : m2 * ((e 0).factorial * (e 1).factorial * (e 2).factorial) =
          e 2 * N.factorial := by
        by_cases h : 1 ≤ e 2
        · simp only [m2, h, ↓reduceDIte]
          have hmf := triMultinom_mul_factorials N (mkTri N (e 0) (e 1) (by omega))
          rw [triA_mkTri, triB_mkTri, triC_mkTri] at hmf
          have hc : N - e 0 - e 1 = e 2 - 1 := by omega
          rw [hc] at hmf
          have hf2 : (e 2).factorial = e 2 * (e 2 - 1).factorial := by
            conv_lhs => rw [← Nat.sub_add_cancel h]
            rw [Nat.factorial_succ, Nat.sub_add_cancel h]
          rw [hf2]
          calc triMultinom N (mkTri N (e 0) (e 1) (by omega)) *
                ((e 0).factorial * (e 1).factorial * (e 2 * (e 2 - 1).factorial))
              = e 2 * (triMultinom N (mkTri N (e 0) (e 1) (by omega)) *
                  (e 0).factorial * (e 1).factorial * (e 2 - 1).factorial) := by ring
            _ = e 2 * N.factorial := by rw [hmf]
        · have hz : e 2 = 0 := by omega
          simp [m2, hz]
      have htot := triMultinom_mul_factorials (N + 1) (mkTri (N + 1) (e 0) (e 1) (by omega))
      rw [triA_mkTri, triB_mkTri, triC_mkTri] at htot
      have hc : N + 1 - e 0 - e 1 = e 2 := by omega
      rw [hc] at htot
      calc (m0 + m1 + m2) * ((e 0).factorial * (e 1).factorial * (e 2).factorial)
          = m0 * ((e 0).factorial * (e 1).factorial * (e 2).factorial) +
            m1 * ((e 0).factorial * (e 1).factorial * (e 2).factorial) +
            m2 * ((e 0).factorial * (e 1).factorial * (e 2).factorial) := by ring
        _ = (e 0 + e 1 + e 2) * N.factorial := by rw [hm0, hm1, hm2]; ring
        _ = (N + 1) * N.factorial := by rw [he]
        _ = (N + 1).factorial := (Nat.factorial_succ N).symm
        _ = triMultinom (N + 1) (mkTri (N + 1) (e 0) (e 1) (by omega)) *
              ((e 0).factorial * (e 1).factorial * (e 2).factorial) := by
            rw [← htot]; ring
    rw [h0, h1, h2, ← hpascal]
    push_cast; ring

/-- Ring endomorphism of `SymPoly` swapping the `X` and `T` variables. -/
noncomputable def symSwap : SymPoly →+* SymPoly :=
  MvPolynomial.eval₂Hom
    (MvPolynomial.eval₂Hom (MvPolynomial.C.comp MvPolynomial.C) MvPolynomial.X)
    (fun i ↦ MvPolynomial.C (MvPolynomial.X i))

/-- Swapping `X` and `T` transposes the bi-indexed coefficients of a polynomial in `SymPoly`. -/
theorem symSwap_coeff (P : SymPoly) (e1 e2 : Fin 3 →₀ ℕ) :
    ((symSwap P).coeff e2).coeff e1 = (P.coeff e1).coeff e2 := by
  classical
  have hmon : ∀ (d1 d2 : Fin 3 →₀ ℕ) (c : ℂ),
      symSwap (MvPolynomial.monomial d1 (MvPolynomial.monomial d2 c)) =
        MvPolynomial.monomial d2 (MvPolynomial.monomial d1 c) := by
    intro d1 d2 c
    rw [MvPolynomial.monomial_eq, MvPolynomial.monomial_eq, map_mul,
      Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
      Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), map_prod]
    simp only [symSwap, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X', map_mul, map_pow,
      map_prod, RingHom.comp_apply]
    rw [MvPolynomial.monomial_eq, MvPolynomial.monomial_eq,
      Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
      Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), map_mul, map_prod]
    simp only [map_pow]
    ring
  conv_lhs => rw [P.as_sum, map_sum, MvPolynomial.coeff_sum, MvPolynomial.coeff_sum]
  conv_rhs => rw [P.as_sum, MvPolynomial.coeff_sum, MvPolynomial.coeff_sum]
  refine Finset.sum_congr rfl fun d1 _ ↦ ?_
  conv_lhs =>
    rw [(P.coeff d1).as_sum, map_sum, map_sum, MvPolynomial.coeff_sum, MvPolynomial.coeff_sum]
  conv_rhs => rw [(P.coeff d1).as_sum, map_sum, MvPolynomial.coeff_sum, MvPolynomial.coeff_sum]
  refine Finset.sum_congr rfl fun d2 _ ↦ ?_
  rw [hmon, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
  by_cases h1 : e1 = d1 <;> by_cases h2 : e2 = d2 <;> simp [h1, h2]

/-- `symSwap` is an involution on `SymPoly`. -/
theorem symSwap_symSwap (P : SymPoly) : symSwap (symSwap P) = P := by
  apply MvPolynomial.ext; intro e1
  apply MvPolynomial.ext; intro e2
  rw [symSwap_coeff, symSwap_coeff]

/-- Transpose-multinomial symmetry for linear substitution on monomials. -/
theorem triMultinom_mul_coeff_linearSubst (B : Matrix (Fin 3) (Fin 3) ℂ) (N : ℕ)
    (i j : TriIndex N) :
    (triMultinom N j : ℂ) *
        (linearSubst B (MvPolynomial.monomial (triExp N j) 1)).coeff (triExp N i) =
      (triMultinom N i : ℂ) *
        (linearSubst B.transpose (MvPolynomial.monomial (triExp N i) 1)).coeff (triExp N j) := by
  let L : Fin 3 → Poly3 := fun s ↦
    MvPolynomial.C (B s 0) * MvPolynomial.X 0 +
    MvPolynomial.C (B s 1) * MvPolynomial.X 1 +
    MvPolynomial.C (B s 2) * MvPolynomial.X 2
  let R : Fin 3 → Poly3 := fun r ↦
    MvPolynomial.C (B 0 r) * MvPolynomial.X 0 +
    MvPolynomial.C (B 1 r) * MvPolynomial.X 1 +
    MvPolynomial.C (B 2 r) * MvPolynomial.X 2
  let S : SymPoly :=
    MvPolynomial.C (L 0) * MvPolynomial.X 0 +
    MvPolynomial.C (L 1) * MvPolynomial.X 1 +
    MvPolynomial.C (L 2) * MvPolynomial.X 2
  let S' : SymPoly :=
    MvPolynomial.C (R 0) * MvPolynomial.X 0 +
    MvPolynomial.C (R 1) * MvPolynomial.X 1 +
    MvPolynomial.C (R 2) * MvPolynomial.X 2
  have hswap : symSwap S = S' := by
    simp only [S, S', L, R, symSwap, map_add, map_mul, MvPolynomial.eval₂Hom_C,
      MvPolynomial.eval₂Hom_X', RingHom.comp_apply]
    ring
  have hpow := symSwap_coeff (S ^ N) (triExp N j) (triExp N i)
  rw [map_pow, hswap] at hpow
  have hsum_j : triExp N j 0 + triExp N j 1 + triExp N j 2 = N := triExp_sum N j
  have hsum_i : triExp N i 0 + triExp N i 1 + triExp N i 2 = N := triExp_sum N i
  have hmk_j : mkTri N (triExp N j 0) (triExp N j 1) (by omega) = j := by
    apply Subtype.ext; apply Prod.ext <;> apply Fin.ext
    · exact (triA_mkTri N _ _ _).trans (triExp_zero N j)
    · exact (triB_mkTri N _ _ _).trans (triExp_one N j)
  have hmk_i : mkTri N (triExp N i 0) (triExp N i 1) (by omega) = i := by
    apply Subtype.ext; apply Prod.ext <;> apply Fin.ext
    · exact (triA_mkTri N _ _ _).trans (triExp_zero N i)
    · exact (triB_mkTri N _ _ _).trans (triExp_one N i)
  have hL : (S ^ N).coeff (triExp N j) =
      (triMultinom N j : ℂ) • linearSubst B (MvPolynomial.monomial (triExp N j) 1) := by
    rw [coeff_linear_pow L N (triExp N j) hsum_j, hmk_j]
    have hlin : linearSubst B (MvPolynomial.monomial (triExp N j) 1) =
        L 0 ^ triExp N j 0 * L 1 ^ triExp N j 1 * L 2 ^ triExp N j 2 := by
      rw [MvPolynomial.monomial_eq, MvPolynomial.C_1, one_mul,
        Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_three,
        map_mul, map_mul, map_pow, map_pow, map_pow]
      congr 1
      · congr 1
        · congr 1; rw [linearSubst_X, linearFormPoly_def]
          simp only [L, Algebra.smul_def, MvPolynomial.algebraMap_eq]
        · congr 1; rw [linearSubst_X, linearFormPoly_def]
          simp only [L, Algebra.smul_def, MvPolynomial.algebraMap_eq]
      · congr 1; rw [linearSubst_X, linearFormPoly_def]
        simp only [L, Algebra.smul_def, MvPolynomial.algebraMap_eq]
    rw [hlin, Algebra.smul_def, MvPolynomial.algebraMap_eq]; simp
  have hR : (S' ^ N).coeff (triExp N i) =
      (triMultinom N i : ℂ) •
        linearSubst B.transpose (MvPolynomial.monomial (triExp N i) 1) := by
    rw [coeff_linear_pow R N (triExp N i) hsum_i, hmk_i]
    have hlin : linearSubst B.transpose (MvPolynomial.monomial (triExp N i) 1) =
        R 0 ^ triExp N i 0 * R 1 ^ triExp N i 1 * R 2 ^ triExp N i 2 := by
      rw [MvPolynomial.monomial_eq, MvPolynomial.C_1, one_mul,
        Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_three,
        map_mul, map_mul, map_pow, map_pow, map_pow]
      congr 1
      · congr 1
        · congr 1; rw [linearSubst_X, linearFormPoly_def]
          simp only [R, Matrix.transpose_apply, Algebra.smul_def, MvPolynomial.algebraMap_eq]
        · congr 1; rw [linearSubst_X, linearFormPoly_def]
          simp only [R, Matrix.transpose_apply, Algebra.smul_def, MvPolynomial.algebraMap_eq]
      · congr 1; rw [linearSubst_X, linearFormPoly_def]
        simp only [R, Matrix.transpose_apply, Algebra.smul_def, MvPolynomial.algebraMap_eq]
    rw [hlin, Algebra.smul_def, MvPolynomial.algebraMap_eq]; simp
  rw [hL, hR, AddMonoidAlgebra.coeff_smul, smul_apply, AddMonoidAlgebra.coeff_smul,
    smul_apply, smul_eq_mul, smul_eq_mul] at hpow
  exact hpow.symm

/-- Action of a homogeneous polynomial on `twistedPoly m` is multiplication in `Poly3`. -/
theorem twistedPoly_actHomog_val (m : ℤ) {d : ℕ} {P : Poly3} (hP : P.IsHomogeneous d)
    (k : ℤ) (p : (twistedPoly m).piece k) :
    ((twistedPoly m).actHomog d P k p).val = P * p.val := by
  classical
  have hsum : ∀ s : Finset (Fin 3 →₀ ℕ),
      (∀ e ∈ s, e 0 + e 1 + e 2 = d) →
      ((twistedPoly m).actHomog d (∑ e ∈ s, MvPolynomial.monomial e (P.coeff e)) k p).val =
        (∑ e ∈ s, MvPolynomial.monomial e (P.coeff e)) * p.val := by
    intro s hs
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty, zero_mul]
      have h0 : (twistedPoly m).actHomog d 0 k p = 0 := by
        have := (twistedPoly m).actHomog_smul d 0 0 k p; simpa using this
      rw [h0]; rfl
    | insert e s hes ih =>
      rw [Finset.sum_insert hes, GradedP2Module.actHomog_add, add_mul]
      change ((twistedPoly m).actHomog d (MvPolynomial.monomial e (P.coeff e)) k p).val +
          ((twistedPoly m).actHomog d (∑ x ∈ s, MvPolynomial.monomial x (P.coeff x)) k p).val = _
      rw [ih (fun e' he' ↦ hs e' (Finset.mem_insert_of_mem he'))]
      congr 1
      have he : e 0 + e 1 + e 2 = d := hs e (Finset.mem_insert_self e s)
      have hm := congrArg Subtype.val
        (GradedP2Module.actHomog_monomial (twistedPoly m) d e (P.coeff e) he k p)
      have hcast : k + ((e 0 + e 1 + e 2 : ℕ) : ℤ) = k + (d : ℤ) := by rw [he]
      have h1 : (P.coeff e • (twistedPoly m).castPiece hcast
          ((twistedPoly m).actMonom (e 0) (e 1) (e 2) k p)).val =
          P.coeff e • ((twistedPoly m).castPiece hcast
            ((twistedPoly m).actMonom (e 0) (e 1) (e 2) k p)).val := rfl
      rw [hm, h1, twistedPoly_castPiece_val, twistedPoly_actMonom_val]
      rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
        Fin.prod_univ_three, Algebra.smul_def, MvPolynomial.algebraMap_eq]
      ring
  conv_lhs => rw [P.as_sum]
  conv_rhs => rw [P.as_sum]
  exact hsum P.support fun e he ↦ by
    have hdeg := hP (MvPolynomial.mem_support_iff.mp he)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_three] using hdeg

/-- Two homogeneous polynomials of degree `2 n` in `SymPoly` are equal if all `symCoeff`s agree. -/
theorem symPoly_eq_of_symCoeff_eq {n : ℕ} {P Q : SymPoly}
    (hP : P.IsHomogeneous (2 * n)) (hQ : Q.IsHomogeneous (2 * n))
    (h : ∀ idx : TriIndex (2 * n), symCoeff n P idx = symCoeff n Q idx) : P = Q := by
  apply MvPolynomial.ext
  intro e
  by_cases hsum : e 0 + e 1 + e 2 = 2 * n
  · let idx : TriIndex (2 * n) := mkTri (2 * n) (e 0) (e 1) (by omega)
    have heq : triExp (2 * n) idx = e := by
      ext j; fin_cases j
      · exact triExp_zero _ _
      · exact triExp_one _ _
      · change triExp (2 * n) idx 2 = e 2; rw [triExp_two]
        change 2 * n - triA idx - triB idx = e 2; dsimp only [idx]
        rw [triA_mkTri, triB_mkTri]; omega
    have hidx := h idx
    rw [symCoeff_def, symCoeff_def, heq] at hidx
    have hne : (triMultinom (2 * n) idx : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (triMultinom_pos (2 * n) idx).ne'
    have hmul := congrArg (fun p : Poly3 ↦ (triMultinom (2 * n) idx : ℂ) • p) hidx
    rwa [smul_smul, smul_smul, mul_inv_cancel₀ hne, one_smul, one_smul] at hmul
  · have hP0 : P.coeff e = 0 := by
      by_contra hne
      have hdeg := hP hne
      rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp),
        Fin.sum_univ_three] at hdeg
      simp at hdeg; omega
    have hQ0 : Q.coeff e = 0 := by
      by_contra hne
      have hdeg := hQ hne
      rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp),
        Fin.sum_univ_three] at hdeg
      simp at hdeg; omega
    rw [hP0, hQ0]

/-- `toSymPoly` recovers `symSubst F.M Q` from `ofFrameSymPoly F Q`. -/
theorem toSymPoly_ofFrameSymPoly {a : Fin 3 → ℂ} (F : LinearFrame a) {n : ℕ} {k : ℤ}
    (Q : SymPoly) (hQ_deg : Q.IsHomogeneous (2 * n))
    (hQ_coeff : ∀ e, Q.coeff e ∈ homogSubmodule (k + 4 * n))
    (hQ_eul : eulerDeriv F.form Q = 0) :
    toSymPoly (ofFrameSymPoly F Q hQ_deg hQ_coeff hQ_eul).val = symSubst F.M Q := by
  have hB : symSubst F.B (toSymPoly (ofFrameSymPoly F Q hQ_deg hQ_coeff hQ_eul).val) = Q := by
    apply symPoly_eq_of_symCoeff_eq (symSubst_isHomogeneous F.B (toSymPoly_isHomogeneous _)) hQ_deg
    intro idx
    rw [← frameCoeff_def, frameCoeff_ofFrameSymPoly]
  calc toSymPoly (ofFrameSymPoly F Q hQ_deg hQ_coeff hQ_eul).val
      = symSubst F.M (symSubst F.B (toSymPoly (ofFrameSymPoly F Q hQ_deg hQ_coeff hQ_eul).val)) :=
        (symSubst_M_B F _).symm
    _ = symSubst F.M Q := by rw [hB]

/-- `toSymPoly` is additive. -/
theorem toSymPoly_add {n : ℕ} {k : ℤ} (f g : (symAmbient n).piece k) :
    toSymPoly (f + g) = toSymPoly f + toSymPoly g := by
  apply symPoly_eq_of_symCoeff_eq (toSymPoly_isHomogeneous _)
    ((toSymPoly_isHomogeneous f).add (toSymPoly_isHomogeneous g))
  intro idx
  rw [symCoeff_toSymPoly, symCoeff_def, AddMonoidAlgebra.coeff_add, add_apply, smul_add,
    ← symCoeff_def, ← symCoeff_def, symCoeff_toSymPoly, symCoeff_toSymPoly]
  rfl

/-- `toSymPoly` commutes with scalar multiplication. -/
theorem toSymPoly_smul {n : ℕ} {k : ℤ} (c : ℂ) (f : (symAmbient n).piece k) :
    toSymPoly (c • f) = MvPolynomial.C (MvPolynomial.C c) * toSymPoly f := by
  have hhom : (MvPolynomial.C (MvPolynomial.C c : Poly3) * toSymPoly f).IsHomogeneous (2 * n) := by
    simpa using (MvPolynomial.isHomogeneous_C (Fin 3) (MvPolynomial.C c : Poly3)).mul
      (toSymPoly_isHomogeneous f)
  apply symPoly_eq_of_symCoeff_eq (toSymPoly_isHomogeneous _) hhom
  intro idx
  rw [symCoeff_toSymPoly, symCoeff_def, MvPolynomial.coeff_C_mul, ← mul_smul_comm,
    ← symCoeff_def, symCoeff_toSymPoly, ← MvPolynomial.algebraMap_eq, ← Algebra.smul_def]
  rfl

/-- `toSymPoly` commutes with finite sums. -/
theorem toSymPoly_sum {ι : Type*} (s : Finset ι) {n : ℕ} {k : ℤ}
    (f : ι → (symAmbient n).piece k) :
    toSymPoly (∑ i ∈ s, f i) = ∑ i ∈ s, toSymPoly (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    apply symPoly_eq_of_symCoeff_eq (toSymPoly_isHomogeneous _)
      (MvPolynomial.isHomogeneous_zero _ _ _)
    intro idx
    rw [symCoeff_toSymPoly, symCoeff_def, AddMonoidAlgebra.coeff_zero, zero_apply,
      smul_zero]
    rfl
  | insert i s his ih =>
    rw [Finset.sum_insert his, Finset.sum_insert his, toSymPoly_add, ih]

/-- `toSymPoly` sends the `E0 n` homogeneous polynomial action to multiplication by `C P`. -/
theorem toSymPoly_actHomog {n : ℕ} {deg : ℕ} {P : Poly3} (hP : P.IsHomogeneous deg)
    (k : ℤ) (f : (E0 n).piece k) :
    toSymPoly ((E0 n).actHomog deg P k f).val = MvPolynomial.C P * toSymPoly f.val := by
  have hhom : (MvPolynomial.C P * toSymPoly f.val).IsHomogeneous (2 * n) := by
    simpa using (MvPolynomial.isHomogeneous_C (Fin 3) P).mul (toSymPoly_isHomogeneous f.val)
  apply symPoly_eq_of_symCoeff_eq (toSymPoly_isHomogeneous _) hhom
  intro idx
  rw [symCoeff_toSymPoly, E0_actHomog_val n hP k f idx, symCoeff_def, MvPolynomial.coeff_C_mul,
    ← mul_smul_comm, ← symCoeff_def, symCoeff_toSymPoly]

/-- The standard identity linear frame on `ℂ³`. -/
noncomputable def unitFrame : LinearFrame ![1, 0, 0] where
  M := 1
  B := 1
  mul_MB := Matrix.one_mul 1
  mul_BM := Matrix.one_mul 1
  row0 := fun j ↦ by fin_cases j <;> simp [Matrix.one_apply]

private lemma unitFrame_form (j : Fin 3) : unitFrame.form j = MvPolynomial.X j := by
  change linearFormPoly (unitFrame.M j) = _
  rw [linearFormPoly_def]
  fin_cases j <;> simp [unitFrame]

/-- Monomial of degree `2 n` in the Koszul 1-form generators `alphaPoly v`. -/
noncomputable def alphaMonomPoly (v : Fin 3 → Poly3) (n : ℕ) (idx : TriIndex (2 * n)) :
    SymPoly :=
  alphaPoly v 0 ^ triA idx * alphaPoly v 1 ^ triB idx * alphaPoly v 2 ^ triC idx

/-- Definitional expansion of `alphaMonomPoly`. -/
@[simp] theorem alphaMonomPoly_def (v : Fin 3 → Poly3) (n : ℕ) (idx : TriIndex (2 * n)) :
    alphaMonomPoly v n idx =
      alphaPoly v 0 ^ triA idx * alphaPoly v 1 ^ triB idx * alphaPoly v 2 ^ triC idx := rfl

/-- `alphaMonomPoly v n idx` is homogeneous of degree `2 n` in `T`. -/
theorem alphaMonomPoly_isHomogeneous (v : Fin 3 → Poly3) (n : ℕ) (idx : TriIndex (2 * n)) :
    (alphaMonomPoly v n idx).IsHomogeneous (2 * n) := by
  have hsum := triA_add_triB_add_triC idx
  have h := (((alphaPoly_isHomogeneous v 0).pow (triA idx)).mul
    ((alphaPoly_isHomogeneous v 1).pow (triB idx))).mul
    ((alphaPoly_isHomogeneous v 2).pow (triC idx))
  simpa [alphaMonomPoly, hsum] using h

/-- All `T`-coefficients of `alphaMonomPoly v n idx` lie in `homogSubmodule (-2 n + 4 n)`. -/
theorem alphaMonomPoly_coeff_mem_homogSubmodule {v : Fin 3 → Poly3}
    (hv : ∀ j, (v j).IsHomogeneous 1) (n : ℕ) (idx : TriIndex (2 * n)) (e : Fin 3 →₀ ℕ) :
    (alphaMonomPoly v n idx).coeff e ∈ homogSubmodule ((-2 * (n : ℤ)) + 4 * (n : ℤ)) := by
  have h1 := symPoly_mul_coeff_mem_homogSubmodule
    (symPoly_mul_coeff_mem_homogSubmodule
      (symPoly_pow_coeff_mem_homogSubmodule (alphaPoly_coeff_mem_homogSubmodule hv 0) (triA idx))
      (symPoly_pow_coeff_mem_homogSubmodule (alphaPoly_coeff_mem_homogSubmodule hv 1) (triB idx)))
    (symPoly_pow_coeff_mem_homogSubmodule (alphaPoly_coeff_mem_homogSubmodule hv 2) (triC idx)) e
  have hsum : (triA idx : ℤ) + (triB idx : ℤ) + (triC idx : ℤ) =
      (-2 * (n : ℤ)) + 4 * (n : ℤ) := by
    have := triA_add_triB_add_triC idx
    omega
  rwa [hsum] at h1

/-- `alphaMonomPoly v n idx` is annihilated by the Euler derivation `eulerDeriv v`. -/
theorem eulerDeriv_alphaMonomPoly (v : Fin 3 → Poly3) (n : ℕ) (idx : TriIndex (2 * n)) :
    eulerDeriv v (alphaMonomPoly v n idx) = 0 := by
  simp only [alphaMonomPoly, eulerDeriv_mul, eulerDeriv_pow, eulerDeriv_alphaPoly,
    mul_zero, zero_mul, add_zero]

/-- The element of `(E0 n).piece (-2 n)` corresponding to `alphaMonomPoly F.form n idx` in
frame `F`. -/
noncomputable def frameAlphaMonom {a : Fin 3 → ℂ} (F : LinearFrame a) (n : ℕ)
    (idx : TriIndex (2 * n)) : (E0 n).piece (-2 * (n : ℤ)) :=
  ofFrameSymPoly F (alphaMonomPoly F.form n idx)
    (alphaMonomPoly_isHomogeneous F.form n idx)
    (alphaMonomPoly_coeff_mem_homogSubmodule (v := F.form)
      (fun r ↦ F.form_isHomogeneous r) n idx)
    (eulerDeriv_alphaMonomPoly F.form n idx)

/-- Frame coefficients of `frameAlphaMonom F n jdx` are `symCoeff` of `alphaMonomPoly`. -/
theorem frameCoeff_frameAlphaMonom {a : Fin 3 → ℂ} (F : LinearFrame a) (n : ℕ)
    (jdx kdx : TriIndex (2 * n)) :
    frameCoeff F (frameAlphaMonom F n jdx) kdx =
      symCoeff n (alphaMonomPoly F.form n jdx) kdx := by
  dsimp only [frameAlphaMonom]
  rw [frameCoeff_ofFrameSymPoly]

/-- The standard Koszul monomial element `frameAlphaMonom unitFrame n idx` in
`(E0 n).piece (-2 n)`. -/
noncomputable def stdAlphaMonom (n : ℕ) (idx : TriIndex (2 * n)) :
    (E0 n).piece (-2 * (n : ℤ)) :=
  frameAlphaMonom unitFrame n idx

/-- `toSymPoly` of `stdAlphaMonom n idx` is `alphaMonomPoly MvPolynomial.X n idx`. -/
theorem toSymPoly_stdAlphaMonom (n : ℕ) (idx : TriIndex (2 * n)) :
    toSymPoly (stdAlphaMonom n idx).val = alphaMonomPoly MvPolynomial.X n idx := by
  have hform : unitFrame.form = MvPolynomial.X := funext unitFrame_form
  dsimp only [stdAlphaMonom, frameAlphaMonom]
  rw [toSymPoly_ofFrameSymPoly, show unitFrame.M = 1 from rfl, symSubst_one, hform]

/-- Expresses `frameAlphaMonom F n jdx` as a linear combination of `stdAlphaMonom n idx`
weighted by `(det F.M)^{2n}` and the transpose substitution matrix `F.Bᵀ`. -/
theorem frameAlphaMonom_eq_sum_stdAlphaMonom {a : Fin 3 → ℂ} (F : LinearFrame a) (n : ℕ)
    (jdx : TriIndex (2 * n)) :
    frameAlphaMonom F n jdx =
      (F.M.det ^ (2 * n)) • ∑ idx : TriIndex (2 * n),
        ((linearSubst F.B.transpose (MvPolynomial.monomial (triExp (2 * n) jdx) 1)).coeff
          (triExp (2 * n) idx)) • stdAlphaMonom n idx := by
  classical
  let evalA : SymPoly →ₐ[Poly3] SymPoly := MvPolynomial.aeval (alphaPoly MvPolynomial.X)
  let embT : Poly3 →+* SymPoly := MvPolynomial.map MvPolynomial.C
  have hemb_X : ∀ r : Fin 3,
      evalA (embT (linearSubst F.B.transpose (MvPolynomial.X r))) =
        MvPolynomial.C (MvPolynomial.C (F.B 0 r)) * alphaPoly MvPolynomial.X 0 +
        MvPolynomial.C (MvPolynomial.C (F.B 1 r)) * alphaPoly MvPolynomial.X 1 +
        MvPolynomial.C (MvPolynomial.C (F.B 2 r)) * alphaPoly MvPolynomial.X 2 := by
    intro r
    have hlin : linearSubst F.B.transpose (MvPolynomial.X r) =
        MvPolynomial.C (F.B 0 r) * MvPolynomial.X 0 +
        MvPolynomial.C (F.B 1 r) * MvPolynomial.X 1 +
        MvPolynomial.C (F.B 2 r) * MvPolynomial.X 2 := by
      rw [linearSubst_X, linearFormPoly_def]
      simp only [Matrix.transpose_apply, Algebra.smul_def, MvPolynomial.algebraMap_eq]
    rw [hlin]
    simp only [embT, evalA, map_add, map_mul, MvPolynomial.map_C, MvPolynomial.map_X,
      MvPolynomial.aeval_C, MvPolynomial.aeval_X, MvPolynomial.algebraMap_eq]
  have hstep : ∀ r : Fin 3,
      symSubst F.M (alphaPoly F.form r) =
        MvPolynomial.C (MvPolynomial.C F.M.det) *
          evalA (embT (linearSubst F.B.transpose (MvPolynomial.X r))) := fun r ↦ by
    rw [symSubst_M_alphaPoly, hemb_X]
  have hprod : symSubst F.M (alphaMonomPoly F.form n jdx) =
      MvPolynomial.C (MvPolynomial.C (F.M.det ^ (2 * n))) *
        evalA (embT (linearSubst F.B.transpose
          (MvPolynomial.monomial (triExp (2 * n) jdx) 1))) := by
    have hsum := triA_add_triB_add_triC jdx
    have hmon : linearSubst F.B.transpose (MvPolynomial.monomial (triExp (2 * n) jdx) 1) =
        linearSubst F.B.transpose (MvPolynomial.X 0) ^ triA jdx *
        linearSubst F.B.transpose (MvPolynomial.X 1) ^ triB jdx *
        linearSubst F.B.transpose (MvPolynomial.X 2) ^ triC jdx := by
      rw [MvPolynomial.monomial_eq, MvPolynomial.C_1, one_mul,
        Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_three,
        triExp_zero, triExp_one, triExp_two, map_mul, map_mul, map_pow, map_pow, map_pow]
      rfl
    rw [alphaMonomPoly, map_mul, map_mul, map_pow, map_pow, map_pow, hstep 0, hstep 1, hstep 2,
      hmon, map_mul, map_mul, map_pow, map_pow, map_pow, map_mul, map_mul, map_pow, map_pow,
      map_pow, map_pow, map_pow]
    have hdet : (MvPolynomial.C (MvPolynomial.C F.M.det : Poly3) : SymPoly) ^ triA jdx *
        (MvPolynomial.C (MvPolynomial.C F.M.det : Poly3) : SymPoly) ^ triB jdx *
        (MvPolynomial.C (MvPolynomial.C F.M.det : Poly3) : SymPoly) ^ triC jdx =
        (MvPolynomial.C (MvPolynomial.C F.M.det : Poly3) : SymPoly) ^ (2 * n) := by
      rw [← pow_add, ← pow_add, hsum]
    calc (MvPolynomial.C (MvPolynomial.C F.M.det) *
            evalA (embT (linearSubst F.B.transpose (MvPolynomial.X 0)))) ^ triA jdx *
          (MvPolynomial.C (MvPolynomial.C F.M.det) *
            evalA (embT (linearSubst F.B.transpose (MvPolynomial.X 1)))) ^ triB jdx *
          (MvPolynomial.C (MvPolynomial.C F.M.det) *
            evalA (embT (linearSubst F.B.transpose (MvPolynomial.X 2)))) ^ triC jdx
        = ((MvPolynomial.C (MvPolynomial.C F.M.det : Poly3) : SymPoly) ^ triA jdx *
            (MvPolynomial.C (MvPolynomial.C F.M.det : Poly3) : SymPoly) ^ triB jdx *
            (MvPolynomial.C (MvPolynomial.C F.M.det : Poly3) : SymPoly) ^ triC jdx) *
          (evalA (embT (linearSubst F.B.transpose (MvPolynomial.X 0))) ^ triA jdx *
            evalA (embT (linearSubst F.B.transpose (MvPolynomial.X 1))) ^ triB jdx *
            evalA (embT (linearSubst F.B.transpose (MvPolynomial.X 2))) ^ triC jdx) := by ring
      _ = _ := by rw [hdet]
  have hhom_p : (linearSubst F.B.transpose
      (MvPolynomial.monomial (triExp (2 * n) jdx) 1)).IsHomogeneous (2 * n) := by
    apply linearSubst_isHomogeneous
    apply MvPolynomial.isHomogeneous_monomial
    rw [Finsupp.degree_eq_weight_one, Finsupp.weight_apply,
      Finsupp.sum_fintype _ _ (fun _ ↦ by simp), Fin.sum_univ_three]
    simpa [smul_eq_mul, mul_one] using triExp_sum (2 * n) jdx
  have hexpand : linearSubst F.B.transpose (MvPolynomial.monomial (triExp (2 * n) jdx) 1) =
      ∑ idx : TriIndex (2 * n),
        MvPolynomial.monomial (triExp (2 * n) idx)
          ((linearSubst F.B.transpose (MvPolynomial.monomial (triExp (2 * n) jdx) 1)).coeff
            (triExp (2 * n) idx)) := by
    apply MvPolynomial.ext
    intro e
    rw [MvPolynomial.coeff_sum]
    by_cases hsum : e 0 + e 1 + e 2 = 2 * n
    · let idx₀ : TriIndex (2 * n) := mkTri (2 * n) (e 0) (e 1) (by omega)
      have heq : triExp (2 * n) idx₀ = e := by
        ext t; fin_cases t
        · exact triExp_zero _ _
        · exact triExp_one _ _
        · change triExp (2 * n) idx₀ 2 = e 2; rw [triExp_two]
          change 2 * n - triA idx₀ - triB idx₀ = e 2; dsimp only [idx₀]
          rw [triA_mkTri, triB_mkTri]; omega
      rw [Finset.sum_eq_single idx₀]
      · simp [MvPolynomial.coeff_monomial, heq]
      · intro idx _ hne
        have hne' : e ≠ triExp (2 * n) idx := fun h ↦
          hne (triExp_injective (2 * n) (h.symm.trans heq.symm))
        simp only [MvPolynomial.coeff_monomial, hne', ↓reduceIte]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · have h0 : (linearSubst F.B.transpose
          (MvPolynomial.monomial (triExp (2 * n) jdx) 1)).coeff e = 0 := by
        by_contra hne
        have hd := hhom_p hne
        rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp),
          Fin.sum_univ_three] at hd
        simp at hd; omega
      rw [h0, Finset.sum_eq_zero]
      intro idx _
      have hne' : e ≠ triExp (2 * n) idx := fun h ↦ by
        subst h; exact hsum (triExp_sum (2 * n) idx)
      simp only [MvPolynomial.coeff_monomial, hne', ↓reduceIte]
  have heval_mon : ∀ (idx : TriIndex (2 * n)) (c : ℂ),
      evalA (embT (MvPolynomial.monomial (triExp (2 * n) idx) c)) =
        MvPolynomial.C (MvPolynomial.C c) * alphaMonomPoly MvPolynomial.X n idx := by
    intro idx c
    rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
      Fin.prod_univ_three, triExp_zero, triExp_one, triExp_two]
    simp only [embT, evalA, map_mul, map_pow, MvPolynomial.map_C, MvPolynomial.map_X,
      MvPolynomial.aeval_C, MvPolynomial.aeval_X, MvPolynomial.algebraMap_eq, alphaMonomPoly]
    rfl
  have hsym : toSymPoly (frameAlphaMonom F n jdx).val =
      toSymPoly ((F.M.det ^ (2 * n)) • ∑ idx : TriIndex (2 * n),
        ((linearSubst F.B.transpose (MvPolynomial.monomial (triExp (2 * n) jdx) 1)).coeff
          (triExp (2 * n) idx)) • stdAlphaMonom n idx).val := by
    conv_lhs =>
      dsimp only [frameAlphaMonom]
      rw [toSymPoly_ofFrameSymPoly, hprod, hexpand, map_sum, map_sum]
    have hsm : ((F.M.det ^ (2 * n)) • ∑ idx : TriIndex (2 * n),
        ((linearSubst F.B.transpose (MvPolynomial.monomial (triExp (2 * n) jdx) 1)).coeff
          (triExp (2 * n) idx)) • stdAlphaMonom n idx).val =
        (F.M.det ^ (2 * n)) • ∑ idx : TriIndex (2 * n),
          ((linearSubst F.B.transpose (MvPolynomial.monomial (triExp (2 * n) jdx) 1)).coeff
            (triExp (2 * n) idx)) • (stdAlphaMonom n idx).val := by
      have hsum_val : ∀ (s : Finset (TriIndex (2 * n)))
          (f : TriIndex (2 * n) → (E0 n).piece (-2 * (n : ℤ))),
          (∑ idx ∈ s, f idx).val = ∑ idx ∈ s, (f idx).val := by
        intro s f
        induction s using Finset.induction_on with
        | empty => rfl
        | insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha]
          exact congrArg (fun z ↦ (f a).val + z) ih
      exact congrArg (F.M.det ^ (2 * n) • ·) (hsum_val Finset.univ _)
    rw [hsm, toSymPoly_smul, toSymPoly_sum]
    congr 1
    refine Finset.sum_congr rfl fun idx _ ↦ ?_
    rw [heval_mon, toSymPoly_smul, toSymPoly_stdAlphaMonom]
  apply Subtype.ext; funext idx; apply Subtype.ext
  have := congrArg (fun P ↦ symCoeff n P idx) hsym
  rwa [symCoeff_toSymPoly, symCoeff_toSymPoly] at this

end Projectivization

end
