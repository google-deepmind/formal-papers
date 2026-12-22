module

public import PaperLib.NumberTheory.ModularForms.TraceKuznetsovCore.AtkinLehnerCosets
public import PaperLib.NumberTheory.ModularForms.TraceKuznetsovCore.ModularFunctionField
public import TauCeti.NumberTheory.ModularForms.AtkinLehner.Matrix
public import TauCeti.NumberTheory.ModularForms.AtkinLehner.Operator

import Mathlib.Analysis.Complex.UpperHalfPlane.FixedPoints
import Mathlib.Tactic.LinearCombination
import TauCeti.Analysis.Complex.Fuchsian.Arithmetic.Basic
import TauCeti.Analysis.Complex.Fuchsian.Arithmetic.Meromorphic
import TauCeti.Analysis.Complex.Fuchsian.Arithmetic.ModularInvariant
import TauCeti.Analysis.Complex.Fuchsian.Arithmetic.NielsenCore
import TauCeti.Analysis.Complex.Fuchsian.Compactification.Conj
import TauCeti.Analysis.Complex.Fuchsian.LevelOne.Basic
import TauCeti.Analysis.Complex.UpperHalfPlane.MoebiusAction
import TauCeti.Analysis.Complex.UpperHalfPlane.PSL.Action
import TauCeti.Analysis.Complex.UpperHalfPlane.Stabilizer
import TauCeti.GroupTheory.DoubleCoset.Orbits
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.GLPos.Basic
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Basic
import TauCeti.NumberTheory.BinaryQuadraticForm.ConjugacyClass
import TauCeti.NumberTheory.BinaryQuadraticForm.OfMatrix
import TauCeti.NumberTheory.BinaryQuadraticForm.Reduction
import TauCeti.NumberTheory.BinaryQuadraticForm.Root
import TauCeti.NumberTheory.Modular.Stabilizer
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Cusp.Count
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Elliptic.Gamma.Zero
import TauCeti.Topology.Compactification.OnePoint.ProjectiveLine

/-!
# Atkin--Lehner Involutions on $X_0(N)$ and Elliptic Fixed-Point Classification

For a squarefree level $N \ge 1$ and an exact divisor $d \parallel N$ with $d \neq 1$, constructs
the Atkin--Lehner biholomorphic involution $w_d$ on $X_0(N)$ and classifies its fixed points
under standard Lean axioms.

## Main definitions

* `PaperLib.ModularForm.atkinLehnerMatrixPSL`, `PaperLib.ModularForm.atkinLehnerPSL`,
  `PaperLib.ModularForm.atkinLehnerBiholomorph`: the Atkin--Lehner elements in
  $\mathrm{PSL}_2(\mathbb{R})$ and the biholomorphic involution $w_d$ on $X_0(N)$.
* `PaperLib.ModularForm.ALMatrix`: Atkin--Lehner matrices of determinant $d$ and level $N$ with
  positive lower-left entry.
* `PaperLib.ModularForm.alZeroRoot`: the unique upper half-plane fixed point of a trace-zero
  Atkin--Lehner matrix (`PaperLib.ModularForm.ALZeroMatrix`).

## Main results

* `PaperLib.ModularForm.atkinLehnerBiholomorph_involutive`,
  `PaperLib.ModularForm.atkinLehnerBiholomorph_ofCusp_ne`,
  `PaperLib.ModularForm.atkinLehnerBiholomorph_ne_refl`: involutivity, cusp non-fixity, and
  nontriviality of $w_d$.
* `PaperLib.ModularForm.atkinLehnerBiholomorph_ofQuotient_eq_self_iff`: matrix criterion for
  fixed interior orbits on $X_0(N)$.
* `PaperLib.ModularForm.cardStabilizer_ne_one_of_atkinLehner_trace_ne_zero`,
  `PaperLib.ModularForm.atkinLehner_orderTwo_fixed_iff`,
  `PaperLib.ModularForm.atkinLehner_orderThree_fixed_iff`: classification of fixed interior
  orbits into trace-zero matrices and order-$2$ ($d = 2$) or order-$3$ ($d = 3$) elliptic points.

## References

* G. Shimura, *Introduction to the Arithmetic Theory of Automorphic Functions*, Princeton
  University Press, 1971.
* F. Diamond and J. Shurman, *A First Course in Modular Forms*, Springer, 2005.
* M. Yamauchi, "On the traces of Hecke operators for a normalizer of $\Gamma_0(N)$", *J. Math.
  Kyoto Univ.*, 1973.
* N.-P. Skoruppa and D. Zagier, "Jacobi forms and a certain space of modular forms", *Invent.
  Math.*, 1988.
-/

public noncomputable section

open CongruenceSubgroup Matrix Matrix.SpecialLinearGroup MulAction OnePoint
  PaperLib.ModularCurve Set Subgroup Subgroup.CompactifiedQuotient TauCeti TauCeti.Fuchsian
  UpperHalfPlane
open scoped ContDiff Manifold MatrixGroups PaperLib.ModularCurve Pointwise TauCeti.ExactDivisor

namespace PaperLib.ModularForm

private lemma mapGL_mem_glPos (γ : SL(2, ℤ)) :
    mapGL ℝ γ ∈ Matrix.GLPos (Fin 2) ℝ := by
  rw [Matrix.mem_glpos, Matrix.GeneralLinearGroup.val_det_apply, mapGL_coe_matrix,
    ((Matrix.SpecialLinearGroup.map (algebraMap ℤ ℝ)) γ).prop]
  exact zero_lt_one

private lemma glPosToPSL2R_mapGL (γ : SL(2, ℤ)) :
    GLPos.toPSL ⟨mapGL ℝ γ, mapGL_mem_glPos γ⟩ = _root_.sl2zToPSL2R γ :=
  eq_of_smul_eq_smul (α := ℍ) fun τ ↦ by rw [GLPos.toPSL_smul, sl2zToPSL2R_smul]; rfl

private lemma glPosToPSL2R_scalar_eq_one {c : ℝ} (hc : 0 < c) :
    GLPos.toPSL ⟨Matrix.GeneralLinearGroup.scalar (Fin 2) (Units.mk0 c hc.ne'), by
      rw [Matrix.mem_glpos, Matrix.GeneralLinearGroup.val_det_apply,
        Matrix.GeneralLinearGroup.coe_scalar, Matrix.det_fin_two]
      simp only [Matrix.scalar_apply, Matrix.diagonal_apply, Fin.isValue, one_ne_zero, ↓reduceIte,
        mul_zero, sub_zero, Units.val_mk0]
      exact mul_self_pos.mpr hc.ne'⟩ = 1 :=
  eq_of_smul_eq_smul (α := ℍ) fun τ ↦ by
    rw [GLPos.toPSL_smul]
    change Matrix.GeneralLinearGroup.scalar (Fin 2) (Units.mk0 c hc.ne') • τ = 1 • τ
    rw [glScalar_smul, one_smul]

private def atkinLehnerGLPos {N d : ℕ} (hd : d ∥ N) {M : Matrix (Fin 2) (Fin 2) ℤ}
    (hM : IsAtkinLehnerMatrix N d M) : GL(2, ℝ)⁺ :=
  ⟨atkinLehnerGL hd.pos hM, (Matrix.mem_glpos _).mpr (val_det_atkinLehnerGL_pos hd.pos hM)⟩

private lemma atkinLehnerGLPos_coe {N d : ℕ} (hd : d ∥ N) {M : Matrix (Fin 2) (Fin 2) ℤ}
    (hM : IsAtkinLehnerMatrix N d M) :
    ((atkinLehnerGLPos hd hM : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) =
      M.map ((↑) : ℤ → ℝ) :=
  coe_atkinLehnerGL hd.pos hM

private lemma int_matrix_mul_eq_glPos_mul {A B C : GL(2, ℝ)⁺}
    {MA MB MC : Matrix (Fin 2) (Fin 2) ℤ}
    (hA : ((A : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) = MA.map ((↑) : ℤ → ℝ))
    (hB : ((B : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) = MB.map ((↑) : ℤ → ℝ))
    (hC : ((C : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) = MC.map ((↑) : ℤ → ℝ))
    (hmul : MA = MB * MC) : A = B * C := by
  refine Subtype.ext (Units.ext ?_)
  ext i j
  rw [hA, Submonoid.coe_mul, Units.val_mul, Matrix.mul_apply, hB, hC, Fin.sum_univ_two]
  have hij := congrArg (fun X : Matrix (Fin 2) (Fin 2) ℤ ↦ ((X i j : ℤ) : ℝ)) hmul
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Int.cast_add, Int.cast_mul] at hij
  simpa [Matrix.map_apply] using hij

private lemma mapGL_coe_int (γ : SL(2, ℤ)) :
    ((⟨mapGL ℝ γ, mapGL_mem_glPos γ⟩ : GL(2, ℝ)⁺) :
        GL (Fin 2) ℝ).val = (γ : Matrix (Fin 2) (Fin 2) ℤ).map ((↑) : ℤ → ℝ) := by
  ext i j
  simp [mapGL_coe_matrix, Matrix.SpecialLinearGroup.map_apply_coe]

/-! ### 1. The Atkin--Lehner involution on $X_0(N)$ and cusp non-fixity -/

section AtkinLehnerInvolution

/-- The `PSL(2, ℝ)` class of a given Atkin--Lehner matrix `M` for `d ∥ N`. -/
def atkinLehnerMatrixPSL {N d : ℕ} (hd : d ∥ N) {M : Matrix (Fin 2) (Fin 2) ℤ}
    (hM : IsAtkinLehnerMatrix N d M) : PSL(2, ℝ) :=
  GLPos.toPSL (atkinLehnerGLPos hd hM)

/-- The `PSL(2, ℝ)` class of an Atkin--Lehner matrix for an exact divisor `d ∥ N` ($N \ge 1$). -/
def atkinLehnerPSL {N d : ℕ} (hd : d ∥ N) : PSL(2, ℝ) :=
  atkinLehnerMatrixPSL hd (isAtkinLehnerMatrix_atkinLehnerMatrix hd)

/-- Action of `atkinLehnerMatrixPSL hd hM` on `ℍ` coincides with `TauCeti.atkinLehnerGL`. -/
theorem atkinLehnerMatrixPSL_smul {N d : ℕ} (hd : d ∥ N) {M : Matrix (Fin 2) (Fin 2) ℤ}
    (hM : IsAtkinLehnerMatrix N d M) (τ : ℍ) :
    atkinLehnerMatrixPSL hd hM • τ = TauCeti.atkinLehnerGL hd.pos hM • τ := by
  rw [atkinLehnerMatrixPSL, GLPos.toPSL_smul]
  rfl

/-- Action of `atkinLehnerPSL hd` on `ℍ` coincides with `TauCeti.atkinLehnerGL`. -/
theorem atkinLehnerPSL_smul {N d : ℕ} (hd : d ∥ N) (τ : ℍ) :
    atkinLehnerPSL hd • τ =
      TauCeti.atkinLehnerGL hd.pos (isAtkinLehnerMatrix_atkinLehnerMatrix hd) • τ :=
  atkinLehnerMatrixPSL_smul hd (isAtkinLehnerMatrix_atkinLehnerMatrix hd) τ

private lemma atkinLehnerPSL_of_matrix {N d : ℕ} (hd : d ∥ N)
    {M : Matrix (Fin 2) (Fin 2) ℤ} (hM : IsAtkinLehnerMatrix N d M) :
    ∃ γ ∈ Gamma0 N,
      atkinLehnerMatrixPSL hd hM = _root_.sl2zToPSL2R γ * atkinLehnerPSL hd := by
  obtain ⟨γ, hγ, hMeq⟩ := (isAtkinLehnerMatrix_atkinLehnerMatrix hd).exists_mem_Gamma0_eq_mul_left
    hd.pos.ne' hd.dvd hM
  have hGL := int_matrix_mul_eq_glPos_mul (atkinLehnerGLPos_coe hd hM) (mapGL_coe_int γ)
    (atkinLehnerGLPos_coe hd (isAtkinLehnerMatrix_atkinLehnerMatrix hd)) hMeq
  refine ⟨γ, hγ, ?_⟩
  rw [atkinLehnerMatrixPSL, hGL, map_mul, glPosToPSL2R_mapGL, atkinLehnerPSL,
    atkinLehnerMatrixPSL]

/-- Conjugation by `atkinLehnerPSL hd` preserves the image of `Γ₀(N)` in `PSL(2, ℝ)`. -/
theorem conjAct_atkinLehnerPSL_smul_gamma0PSL {N d : ℕ} (hd : d ∥ N) :
    ConjAct.toConjAct (atkinLehnerPSL hd) • ((Gamma0 N).map _root_.sl2zToPSL2R) =
      ((Gamma0 N).map _root_.sl2zToPSL2R) := by
  have hM := isAtkinLehnerMatrix_atkinLehnerMatrix hd
  let W : GL(2, ℝ)⁺ := atkinLehnerGLPos hd hM
  have hleft (γ : ↥(Gamma0 N)) :
      ∃ δ ∈ Gamma0 N, atkinLehnerPSL hd * _root_.sl2zToPSL2R (γ : SL(2, ℤ)) =
        _root_.sl2zToPSL2R δ * atkinLehnerPSL hd := by
    obtain ⟨δ, hδ, hmul⟩ := exists_mem_Gamma0_atkinLehnerGL_mul_mapGL hd.pos hd.dvd hM γ.property
    have hpsl := congrArg GLPos.toPSL (Subtype.ext hmul :
      W * ⟨mapGL ℝ (γ : SL(2, ℤ)), mapGL_mem_glPos _⟩ =
        ⟨mapGL ℝ δ, mapGL_mem_glPos δ⟩ * W)
    rw [map_mul, map_mul, glPosToPSL2R_mapGL, glPosToPSL2R_mapGL] at hpsl
    exact ⟨δ, hδ, hpsl⟩
  have hright (γ : ↥(Gamma0 N)) :
      ∃ δ ∈ Gamma0 N, _root_.sl2zToPSL2R (γ : SL(2, ℤ)) * atkinLehnerPSL hd =
        atkinLehnerPSL hd * _root_.sl2zToPSL2R δ := by
    obtain ⟨δ, hδ, hmul⟩ := exists_mem_Gamma0_mapGL_mul_atkinLehnerGL hd.pos hd.dvd hM γ.property
    have hpsl := congrArg GLPos.toPSL (Subtype.ext hmul :
      ⟨mapGL ℝ (γ : SL(2, ℤ)), mapGL_mem_glPos _⟩ * W =
        W * ⟨mapGL ℝ δ, mapGL_mem_glPos δ⟩)
    rw [map_mul, map_mul, glPosToPSL2R_mapGL, glPosToPSL2R_mapGL] at hpsl
    exact ⟨δ, hδ, hpsl⟩
  ext y
  simp only [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ConjAct.smul_def,
    ConjAct.ofConjAct_toConjAct, map_inv, inv_inv, Subgroup.mem_map]
  constructor
  · rintro ⟨σ, hσ, hσy⟩
    obtain ⟨δ, hδ, hmul⟩ := hleft ⟨σ, hσ⟩
    refine ⟨δ, hδ, ?_⟩
    have hy' : atkinLehnerPSL hd * _root_.sl2zToPSL2R σ * (atkinLehnerPSL hd)⁻¹ = y := by
      rw [hσy]; group
    rw [← hy', hmul]
    group
  · rintro ⟨σ, hσ, rfl⟩
    obtain ⟨δ, hδ, hmul⟩ := hright ⟨σ, hσ⟩
    refine ⟨δ, hδ, ?_⟩
    symm
    calc (atkinLehnerPSL hd)⁻¹ * _root_.sl2zToPSL2R σ * atkinLehnerPSL hd
        = (atkinLehnerPSL hd)⁻¹ * (_root_.sl2zToPSL2R σ * atkinLehnerPSL hd) := by rw [mul_assoc]
      _ = (atkinLehnerPSL hd)⁻¹ * (atkinLehnerPSL hd * _root_.sl2zToPSL2R δ) := by rw [hmul]
      _ = _root_.sl2zToPSL2R δ := by group

/-- The square of `atkinLehnerPSL hd` lies in `(Gamma0 N).map _root_.sl2zToPSL2R`. -/
theorem atkinLehnerPSL_sq_mem_gamma0PSL {N d : ℕ} (hd : d ∥ N) :
    atkinLehnerPSL hd ^ 2 ∈ (Gamma0 N).map _root_.sl2zToPSL2R := by
  have hM := isAtkinLehnerMatrix_atkinLehnerMatrix hd
  obtain ⟨γ, hγ, hsq⟩ := hM.exists_mem_Gamma0_mul_self
  have hdpos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd.pos
  have hW : atkinLehnerGL hd.pos hM * atkinLehnerGL hd.pos hM =
      Matrix.GeneralLinearGroup.scalar (Fin 2) (Units.mk0 (d : ℝ) hdpos.ne') * mapGL ℝ γ := by
    have hS_coe : ((Matrix.GeneralLinearGroup.scalar (Fin 2) (Units.mk0 (d : ℝ) hdpos.ne') :
        GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) = Matrix.diagonal (fun _ ↦ (d : ℝ)) := by
      rw [Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply]
      rfl
    refine Units.ext ?_
    ext i j
    have hij := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℤ ↦ ((A i j : ℤ) : ℝ)) hsq
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Int.cast_add, Int.cast_mul, Matrix.smul_apply,
      smul_eq_mul, Int.cast_natCast] at hij
    rw [Matrix.GeneralLinearGroup.coe_mul, Matrix.GeneralLinearGroup.coe_mul, coe_atkinLehnerGL,
      hS_coe, mapGL_coe_matrix]
    fin_cases i <;> fin_cases j <;>
      simpa [Matrix.SpecialLinearGroup.map_apply_coe, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.diagonal_apply] using hij
  let W := atkinLehnerGLPos hd hM
  let S : GL(2, ℝ)⁺ :=
    ⟨Matrix.GeneralLinearGroup.scalar (Fin 2) (Units.mk0 (d : ℝ) hdpos.ne'), by
      rw [Matrix.mem_glpos, Matrix.GeneralLinearGroup.val_det_apply,
        Matrix.GeneralLinearGroup.coe_scalar, Matrix.det_fin_two]
      simp only [Matrix.scalar_apply, Matrix.diagonal_apply, Fin.isValue, one_ne_zero, ↓reduceIte,
        mul_zero, sub_zero, Units.val_mk0]
      exact mul_self_pos.mpr hdpos.ne'⟩
  have hpsl := congrArg GLPos.toPSL (Subtype.ext hW : W * W = S * ⟨mapGL ℝ γ, mapGL_mem_glPos γ⟩)
  rw [map_mul, map_mul, glPosToPSL2R_scalar_eq_one hdpos, one_mul, glPosToPSL2R_mapGL, ← sq] at hpsl
  exact hpsl ▸ Subgroup.mem_map_of_mem _ hγ

/-- The Atkin--Lehner biholomorphic involution $w_d$ on $X_0(N)$. -/
def atkinLehnerBiholomorph {N d : ℕ} (hd : d ∥ N) :
    X0 N ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ X0 N :=
  conjBiholomorph (conjAct_atkinLehnerPSL_smul_gamma0PSL hd)

@[simp]
theorem atkinLehnerBiholomorph_ofQuotient_mk {N d : ℕ} (hd : d ∥ N) (z : ℍ) :
    atkinLehnerBiholomorph hd (.ofQuotient (Quotient.mk'' z)) =
      .ofQuotient (Quotient.mk'' (atkinLehnerPSL hd • z)) := by
  rw [atkinLehnerBiholomorph, coe_conjBiholomorph, compactifiedQuotientConj_ofQuotient,
    Quotient.mk''_eq_mk, quotientConjHomeomorph_mk, ← Quotient.mk''_eq_mk]

/-- The Atkin--Lehner automorphism $w_d$ maps every cusp of $X_0(N)$ to a cusp of $X_0(N)$. -/
theorem exists_ofCusp_eq_atkinLehnerBiholomorph_ofCusp {N d : ℕ} (hd : d ∥ N)
    (C : ((Gamma0 N).map _root_.sl2zToPSL2R).CuspOrbit) :
    ∃ C' : ((Gamma0 N).map _root_.sl2zToPSL2R).CuspOrbit,
      atkinLehnerBiholomorph hd (.ofCusp C) = .ofCusp C' :=
  ⟨_, by rw [atkinLehnerBiholomorph, coe_conjBiholomorph, compactifiedQuotientConj_ofCusp]⟩

/-- The Atkin--Lehner automorphism $w_d$ on $X_0(N)$ is an involution. -/
theorem atkinLehnerBiholomorph_involutive {N d : ℕ} (hd : d ∥ N) :
    Function.Involutive (atkinLehnerBiholomorph hd) := by
  intro x
  have hcomp :
      ⇑(atkinLehnerBiholomorph hd) ∘ ⇑(atkinLehnerBiholomorph hd) = id := by
    rw [atkinLehnerBiholomorph, coe_conjBiholomorph, compactifiedQuotientConj_comp]
    refine compactifiedQuotientConj_of_mem ?_ _
    simpa [sq] using atkinLehnerPSL_sq_mem_gamma0PSL hd
  exact congrFun hcomp x

private lemma atkinLehnerPSL_smul_sl2z_infty {N d : ℕ} (hd : d ∥ N) (γ : SL(2, ℤ)) :
    ∃ γ' : SL(2, ℤ),
      atkinLehnerPSL hd • (_root_.sl2zToPSL2R γ • (∞ : OnePoint ℝ)) =
        _root_.sl2zToPSL2R γ' • (∞ : OnePoint ℝ) ∧
      ∃ g : ℤ, 0 < g ∧
        g * γ' 1 0 = atkinLehnerMatrix N d 1 0 * γ 0 0 + atkinLehnerMatrix N d 1 1 * γ 1 0 ∧
        g * γ' 0 0 = atkinLehnerMatrix N d 0 0 * γ 0 0 + atkinLehnerMatrix N d 0 1 * γ 1 0 := by
  set M := atkinLehnerMatrix N d
  have hM := isAtkinLehnerMatrix_atkinLehnerMatrix hd
  set v0 : ℤ := M 0 0 * γ 0 0 + M 0 1 * γ 1 0
  set v1 : ℤ := M 1 0 * γ 0 0 + M 1 1 * γ 1 0
  have hv_ne : v0 ≠ 0 ∨ v1 ≠ 0 := by
    by_contra h0
    rw [not_or, not_not, not_not] at h0
    dsimp only [v0, v1] at h0
    have hdetγ := γ.det_coe
    rw [Matrix.det_fin_two] at hdetγ
    have hMdet' : M 0 0 * M 1 1 - M 0 1 * M 1 0 = d := by
      simpa [Matrix.det_fin_two] using hM.det_eq
    have h1 : (d : ℤ) * γ 0 0 = 0 := by
      linear_combination M 1 1 * h0.1 - M 0 1 * h0.2 - γ 0 0 * hMdet'
    have h2 : (d : ℤ) * γ 1 0 = 0 := by
      linear_combination -M 1 0 * h0.1 + M 0 0 * h0.2 - γ 1 0 * hMdet'
    have hd0 : (d : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hd.pos.ne'
    have hγ0 : γ 0 0 = 0 := (mul_eq_zero.mp h1).resolve_left hd0
    have hγ1 : γ 1 0 = 0 := (mul_eq_zero.mp h2).resolve_left hd0
    rw [hγ0, hγ1] at hdetγ
    norm_num at hdetγ
  set g : ℕ := Int.gcd v0 v1
  have hg_pos : 0 < g := Int.gcd_pos_iff.mpr hv_ne
  set u0 : ℤ := v0 / g
  set u1 : ℤ := v1 / g
  have hu0 : (g : ℤ) * u0 = v0 := Int.mul_ediv_cancel' (Int.gcd_dvd_left v0 v1)
  have hu1 : (g : ℤ) * u1 = v1 := Int.mul_ediv_cancel' (Int.gcd_dvd_right v0 v1)
  obtain ⟨y0, x0, hyx⟩ := Int.isCoprime_iff_gcd_eq_one.mpr (Int.gcd_div_gcd_div_gcd hg_pos)
  let γ' : SL(2, ℤ) := ⟨!![u0, -x0; u1, y0], by
    rw [Matrix.det_fin_two_of]
    linear_combination hyx⟩
  let wGL : GL(2, ℝ)⁺ := atkinLehnerGLPos hd hM
  let A : SL(2, ℝ) := GLPos.toSL wGL * Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ
  have hA_psl : (A : PSL(2, ℝ)) = atkinLehnerPSL hd * _root_.sl2zToPSL2R γ := by
    have hmul : (A : PSL(2, ℝ)) = (↑(GLPos.toSL wGL) : PSL(2, ℝ)) *
        (↑(Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ) : PSL(2, ℝ)) :=
      QuotientGroup.mk_mul _ _ _
    rw [hmul, ← GLPos.toPSL_apply wGL, ← sl2zToPSL2R_apply γ]
    rfl
  have hsqrt_pos : (0 : ℝ) < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd.pos)
  have hsGL_coe : (GLPos.toSL wGL : Matrix (Fin 2) (Fin 2) ℝ) =
      (Real.sqrt (d : ℝ))⁻¹ • M.map ((↑) : ℤ → ℝ) := by
    have hdetw : ((wGL : GL (Fin 2) ℝ).det : ℝ) = d := val_det_atkinLehnerGL hd.pos hM
    rw [GLPos.toSL_coe_matrix, Fintype.card_fin, Nat.cast_ofNat, ← one_div (2 : ℝ),
      ← Real.sqrt_eq_rpow, show ((wGL : GL (Fin 2) ℝ).det.val : ℝ) = d from hdetw,
      atkinLehnerGLPos_coe hd hM]
  have hA00 : A 0 0 = ((g : ℝ) / Real.sqrt (d : ℝ)) * (u0 : ℝ) := by
    change (GLPos.toSL wGL * Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ :
      Matrix (Fin 2) (Fin 2) ℝ) 0 0 = _
    rw [Matrix.mul_apply, Fin.sum_univ_two, hsGL_coe]
    simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
      Matrix.SpecialLinearGroup.map_apply_coe, Int.coe_castRingHom]
    have hv0_r : (g : ℝ) * (u0 : ℝ) = (M 0 0 : ℝ) * (γ 0 0 : ℝ) + (M 0 1 : ℝ) * (γ 1 0 : ℝ) := by
      exact_mod_cast hu0
    have hinv : (Real.sqrt (d : ℝ))⁻¹ * ((M 0 0 : ℝ) * γ 0 0 + M 0 1 * γ 1 0) =
        (g : ℝ) / Real.sqrt (d : ℝ) * u0 := by
      rw [← hv0_r]; ring
    linear_combination hinv
  have hA10 : A 1 0 = ((g : ℝ) / Real.sqrt (d : ℝ)) * (u1 : ℝ) := by
    change (GLPos.toSL wGL * Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ :
      Matrix (Fin 2) (Fin 2) ℝ) 1 0 = _
    rw [Matrix.mul_apply, Fin.sum_univ_two, hsGL_coe]
    simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
      Matrix.SpecialLinearGroup.map_apply_coe, Int.coe_castRingHom]
    have hv1_r : (g : ℝ) * (u1 : ℝ) = (M 1 0 : ℝ) * (γ 0 0 : ℝ) + (M 1 1 : ℝ) * (γ 1 0 : ℝ) := by
      exact_mod_cast hu1
    have hinv : (Real.sqrt (d : ℝ))⁻¹ * ((M 1 0 : ℝ) * γ 0 0 + M 1 1 * γ 1 0) =
        (g : ℝ) / Real.sqrt (d : ℝ) * u1 := by
      rw [← hv1_r]; ring
    linear_combination hinv
  have hgd_ne : ((g : ℝ) / Real.sqrt (d : ℝ)) ≠ 0 :=
    div_ne_zero (Nat.cast_ne_zero.mpr hg_pos.ne') hsqrt_pos.ne'
  refine ⟨γ', ?_, (g : ℤ), by exact_mod_cast hg_pos, ?_, ?_⟩
  · rw [← mul_smul, ← hA_psl, sl2zToPSL2R_apply]
    by_cases hu1z : u1 = 0
    · have hA10z : A 1 0 = 0 := by simp [hA10, hu1z]
      have hγ'1z : (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ' : SL(2, ℝ)) 1 0 = 0 := by
        change ((u1 : ℤ) : ℝ) = 0
        rw [hu1z, Int.cast_zero]
      rw [(Matrix.ProjectiveSpecialLinearGroup.mk_smul_infty_eq_infty_iff A).mpr hA10z,
        (Matrix.ProjectiveSpecialLinearGroup.mk_smul_infty_eq_infty_iff _).mpr hγ'1z]
    · have hu1r : (u1 : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hu1z
      have hA10ne : A 1 0 ≠ 0 := by rw [hA10]; exact mul_ne_zero hgd_ne hu1r
      have hγ'0r : (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ' : SL(2, ℝ)) 0 0 = u0 :=
        rfl
      have hγ'1r : (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ' : SL(2, ℝ)) 1 0 = u1 :=
        rfl
      have hγ'1ne : (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ' : SL(2, ℝ)) 1 0 ≠ 0 := by
        rwa [hγ'1r]
      have hL : (A : PSL(2, ℝ)) • (∞ : OnePoint ℝ) = (((u0 : ℝ) / (u1 : ℝ) : ℝ) : OnePoint ℝ) :=
        (Matrix.ProjectiveSpecialLinearGroup.mk_smul_infty_eq_coe_iff).mpr
          ⟨hA10ne, by rw [hA00, hA10]; field_simp [hgd_ne, hu1r]⟩
      have hR : ((Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ' : SL(2, ℝ)) : PSL(2, ℝ)) •
          (∞ : OnePoint ℝ) = (((u0 : ℝ) / (u1 : ℝ) : ℝ) : OnePoint ℝ) :=
        (Matrix.ProjectiveSpecialLinearGroup.mk_smul_infty_eq_coe_iff).mpr
          ⟨hγ'1ne, by rw [hγ'0r, hγ'1r]; field_simp [hu1r]⟩
      exact hL.trans hR.symm
  · simpa [γ'] using hu1
  · simpa [γ'] using hu0

/-- At squarefree level $N$, no nontrivial Atkin--Lehner involution $w_d$ ($d \parallel N$,
$d \ne 1$) fixes any cusp of $X_0(N)$. -/
theorem atkinLehnerBiholomorph_ofCusp_ne {N d : ℕ} [NeZero N] (hsq : Squarefree N)
    (hd : d ∥ N) (hd1 : d ≠ 1) (C : ((Gamma0 N).map _root_.sl2zToPSL2R).CuspOrbit) :
    atkinLehnerBiholomorph hd (.ofCusp C) ≠ .ofCusp C := by
  obtain ⟨γ, rfl⟩ := (Gamma0 N).cuspOrbitOfSL2Z_surjective C
  obtain ⟨γ', hsmul, g, _, hv1, hv0⟩ := atkinLehnerPSL_smul_sl2z_infty hd γ
  have hstep : atkinLehnerBiholomorph hd (.ofCusp ((Gamma0 N).cuspOrbitOfSL2Z γ)) =
      .ofCusp ((Gamma0 N).cuspOrbitOfSL2Z γ') := by
    rw [atkinLehnerBiholomorph, coe_conjBiholomorph, compactifiedQuotientConj_ofCusp]
    congr 1
    apply Subtype.ext
    change ((cuspOrbitConjEquiv _ ((Gamma0 N).cuspOrbitOfSL2Z γ) :
        ((Gamma0 N).map _root_.sl2zToPSL2R).CuspOrbit) :
          ((Gamma0 N).map _root_.sl2zToPSL2R).BoundaryOrbit) = _
    let cpt : ((Gamma0 N).map _root_.sl2zToPSL2R).cuspPoints :=
      ⟨_root_.sl2zToPSL2R γ • (∞ : OnePoint ℝ),
        mem_cuspPoints.mpr ((Gamma0 N).isCuspPoint_map_sl2zToPSL2R_smul_infty γ)⟩
    rw [show (Gamma0 N).cuspOrbitOfSL2Z γ = ((Gamma0 N).map _root_.sl2zToPSL2R).cuspOrbitMk cpt from
        Subtype.ext ((Subgroup.cuspOrbitOfSL2Z_val (Gamma0 N) γ).trans
          (Subgroup.cuspOrbitMk_val cpt).symm),
      cuspOrbitConjEquiv_cuspOrbitMk, cuspOrbitMk_val, Subgroup.cuspOrbitOfSL2Z_val,
      Quotient.mk''_eq_mk]
    exact congrArg (Quotient.mk _) hsmul
  rw [hstep]
  intro heq
  have hCeq : (Gamma0 N).cuspOrbitOfSL2Z γ' = (Gamma0 N).cuspOrbitOfSL2Z γ :=
    Subgroup.CompactifiedQuotient.ofCusp.inj heq
  have hgcd := (gamma0CuspLabel_eq_iff_gcd_eq_of_squarefree hsq γ' γ).mp
    ((gamma0CuspLabel_eq_iff γ' γ).mpr hCeq)
  obtain ⟨p, hp_prime, hp_dvd⟩ := Nat.exists_prime_and_dvd hd1
  have hp_sqf_d : ¬ p ^ 2 ∣ d := fun h ↦ by
    have hsqd : Squarefree d := fun x hx ↦ hsq x (hx.trans hd.dvd)
    exact hp_prime.not_isUnit (hsqd p (by simpa [sq] using h))
  have hM := isAtkinLehnerMatrix_atkinLehnerMatrix hd
  obtain ⟨a, b, c, d', hMeq, hred⟩ := hM.exists_entries hd.pos.ne' (Nat.mul_div_cancel' hd.dvd).symm
  set m := N / d
  have hpm : ¬ p ∣ m :=
    (hp_prime.coprime_iff_not_dvd.mp (hd.coprime.coprime_dvd_left hp_dvd))
  have hp_dvd_N : p ∣ N := hp_dvd.trans hd.dvd
  have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp_prime
  have hp_dvd_z : (p : ℤ) ∣ (d : ℤ) := Int.natCast_dvd_natCast.mpr hp_dvd
  have hpb : ¬ (p : ℤ) ∣ b := fun hpb ↦ by
    have h1 : (p : ℤ) ∣ 1 := by
      rw [← hred]
      exact dvd_sub (dvd_mul_of_dvd_left hp_dvd_z _)
        (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hpb _) _)
    exact hpz.not_isUnit (isUnit_of_dvd_one h1)
  have hpc : ¬ (p : ℤ) ∣ c := fun hpc ↦ by
    have h1 : (p : ℤ) ∣ 1 := by
      rw [← hred]
      exact dvd_sub (dvd_mul_of_dvd_left hp_dvd_z _)
        (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hpc _) _)
    exact hpz.not_isUnit (isUnit_of_dvd_one h1)
  have hpmz : ¬ (p : ℤ) ∣ (m : ℤ) := fun h ↦ hpm (Int.natCast_dvd_natCast.mp h)
  have hgcd_z : (p : ℤ) ∣ γ' 1 0 ↔ (p : ℤ) ∣ γ 1 0 := by
    constructor <;> intro hp'
    · have hp1 : p ∣ Int.gcd (γ' 1 0) N := Nat.dvd_gcd (Int.natCast_dvd.mp hp') hp_dvd_N
      rw [hgcd] at hp1
      exact Int.natCast_dvd.mpr (hp1.trans (Nat.gcd_dvd_left _ _))
    · have hp1 : p ∣ Int.gcd (γ 1 0) N := Nat.dvd_gcd (Int.natCast_dvd.mp hp') hp_dvd_N
      rw [← hgcd] at hp1
      exact Int.natCast_dvd.mpr (hp1.trans (Nat.gcd_dvd_left _ _))
  simp only [hMeq, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one] at hv0 hv1
  by_cases hpγ : (p : ℤ) ∣ γ 1 0
  · have hpγ' : (p : ℤ) ∣ γ' 1 0 := hgcd_z.mpr hpγ
    have hpg : (p : ℤ) ∣ g := by
      have hpv0 : (p : ℤ) ∣ g * γ' 0 0 := by
        rw [hv0]
        exact dvd_add (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hp_dvd_z _) _)
          (dvd_mul_of_dvd_right hpγ _)
      have hpv1 : (p : ℤ) ∣ g * γ' 1 0 := by
        rw [hv1]
        exact dvd_add (dvd_mul_of_dvd_left
          (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hp_dvd_z _) _) _)
          (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hp_dvd_z _) _)
      have hcopγ' : IsCoprime (γ' 0 0) (γ' 1 0) :=
        ⟨γ' 1 1, -(γ' 0 1), by
          have := γ'.det_coe
          rw [Matrix.det_fin_two] at this
          linear_combination this⟩
      obtain ⟨u, v, huv⟩ := hcopγ'
      obtain ⟨r0, hr0⟩ := hpv0
      obtain ⟨r1, hr1⟩ := hpv1
      exact ⟨u * r0 + v * r1, by linear_combination u * hr0 + v * hr1 - g * huv⟩
    have hdiv_sq : (p : ℤ) ^ 2 ∣ g * γ' 1 0 := by
      rw [sq]
      exact mul_dvd_mul hpg hpγ'
    rw [hv1] at hdiv_sq
    have hnot_factor : ¬ (p : ℤ) ∣ (m : ℤ) * c * γ 0 0 + d' * γ 1 0 := by
      intro hdvd_f
      have hsub : (p : ℤ) ∣ (m : ℤ) * c * γ 0 0 :=
        (dvd_add_left (dvd_mul_of_dvd_right hpγ _)).mp hdvd_f
      rcases hpz.dvd_or_dvd hsub with hmc | hγ0
      · rcases hpz.dvd_or_dvd hmc with hm' | hc'
        · exact hpmz hm'
        · exact hpc hc'
      · have h1 : (p : ℤ) ∣ 1 := by
          have := γ.det_coe
          rw [Matrix.det_fin_two] at this
          rw [← this]
          exact dvd_sub (dvd_mul_of_dvd_left hγ0 _) (dvd_mul_of_dvd_right hpγ _)
        exact hpz.not_isUnit (isUnit_of_dvd_one h1)
    have hdiv_d_mul : (p : ℤ) ^ 2 ∣ (d : ℤ) * ((m : ℤ) * c * γ 0 0 + d' * γ 1 0) := by
      have heq_fac : (d : ℤ) * m * c * γ 0 0 + (d : ℤ) * d' * γ 1 0 =
          (d : ℤ) * ((m : ℤ) * c * γ 0 0 + d' * γ 1 0) := by ring
      rwa [← heq_fac]
    obtain ⟨q, hq⟩ := hp_dvd_z
    rw [hq, sq, mul_assoc] at hdiv_d_mul
    have hq_div : (p : ℤ) ∣ q * ((m : ℤ) * c * γ 0 0 + d' * γ 1 0) :=
      (mul_dvd_mul_iff_left hpz.ne_zero).mp hdiv_d_mul
    have hpq : (p : ℤ) ∣ q := (hpz.dvd_or_dvd hq_div).resolve_right hnot_factor
    have hp2_d : (p : ℤ) ^ 2 ∣ (d : ℤ) := by
      rw [hq, sq]
      exact mul_dvd_mul_left _ hpq
    exact hp_sqf_d (Int.natCast_dvd_natCast.mp (by simpa [sq] using hp2_d))
  · have hpγ' : ¬ (p : ℤ) ∣ γ' 1 0 := mt hgcd_z.mp hpγ
    have hnot_g : ¬ (p : ℤ) ∣ g := by
      intro hpg
      have hpv0 : (p : ℤ) ∣ (d : ℤ) * a * γ 0 0 + b * γ 1 0 := by
        rw [← hv0]
        exact dvd_mul_of_dvd_left hpg _
      have hpbγ : (p : ℤ) ∣ b * γ 1 0 :=
        (dvd_add_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hp_dvd_z _) _)).mp hpv0
      rcases hpz.dvd_or_dvd hpbγ with hb' | hγ'
      · exact hpb hb'
      · exact hpγ hγ'
    have hpg_γ' : (p : ℤ) ∣ g * γ' 1 0 := by
      rw [hv1]
      exact dvd_add (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hp_dvd_z _) _) _)
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hp_dvd_z _) _)
    exact hpγ' ((hpz.dvd_or_dvd hpg_γ').resolve_left hnot_g)

/-- For squarefree level $N$ and $d \parallel N$ with $d \ne 1$, the Atkin--Lehner involution
$w_d$ is nontrivial on $X_0(N)$. -/
theorem atkinLehnerBiholomorph_ne_refl {N d : ℕ} [NeZero N] (hsq : Squarefree N)
    (hd : d ∥ N) (hd1 : d ≠ 1) :
    atkinLehnerBiholomorph hd ≠ Diffeomorph.refl 𝓘(ℂ) (X0 N) (⊤ : ℕ∞) := by
  intro h
  have hfix := DFunLike.congr_fun h (.ofCusp ((Gamma0 N).cuspOrbitOfSL2Z 1))
  exact atkinLehnerBiholomorph_ofCusp_ne hsq hd hd1 ((Gamma0 N).cuspOrbitOfSL2Z 1) hfix

end AtkinLehnerInvolution

/-! ### 2. Fixed interior orbits and elliptic classification -/

section FixedPointsClassification

/-- Atkin--Lehner matrices of determinant `d` and level `N` with positive lower-left entry,
indexed by `hd : d ∣ N`. -/
@[ext]
structure ALMatrix {N d : ℕ} (hd : d ∣ N) where
  /-- The underlying `2 × 2` integer matrix. -/
  val : Matrix (Fin 2) (Fin 2) ℤ
  /-- The Atkin--Lehner divisibility and determinant conditions. -/
  isAtkinLehner : IsAtkinLehnerMatrix N d val
  /-- Positivity of the lower-left entry (fixing sign in `PSL(2, ℝ)`). -/
  zero_lt_apply_one_zero : 0 < val 1 0

private lemma isAtkinLehnerMatrix_neg {N d : ℕ} {M : Matrix (Fin 2) (Fin 2) ℤ}
    (hM : IsAtkinLehnerMatrix N d M) : IsAtkinLehnerMatrix N d (-M) where
  dvd_apply_zero_zero := by simpa using dvd_neg.mpr hM.dvd_apply_zero_zero
  dvd_apply_one_zero := by simpa using dvd_neg.mpr hM.dvd_apply_one_zero
  dvd_apply_one_one := by simpa using dvd_neg.mpr hM.dvd_apply_one_one
  det_eq := by simpa [Matrix.det_fin_two] using hM.det_eq

private lemma atkinLehnerMatrixPSL_neg {N d : ℕ} (hd : d ∥ N) {M : Matrix (Fin 2) (Fin 2) ℤ}
    (hM : IsAtkinLehnerMatrix N d M) :
    atkinLehnerMatrixPSL hd (isAtkinLehnerMatrix_neg hM) = atkinLehnerMatrixPSL hd hM := by
  refine eq_of_smul_eq_smul (α := ℍ) fun τ ↦ ?_
  rw [atkinLehnerMatrixPSL, atkinLehnerMatrixPSL, GLPos.toPSL_smul, GLPos.toPSL_smul]
  refine UpperHalfPlane.smul_eq_smul_of_coe_eq_smul (c := -1) ?_ τ
  ext i j
  simp [atkinLehnerGLPos, coe_atkinLehnerGL]

private lemma atkinLehnerMatrixPSL_mul_left {N d : ℕ} (hd : d ∥ N) (γ : SL(2, ℤ))
    {M : Matrix (Fin 2) (Fin 2) ℤ} (hM : IsAtkinLehnerMatrix N d M)
    (hM' : IsAtkinLehnerMatrix N d ((γ : Matrix (Fin 2) (Fin 2) ℤ) * M)) :
    atkinLehnerMatrixPSL hd hM' = _root_.sl2zToPSL2R γ * atkinLehnerMatrixPSL hd hM := by
  have hGL := int_matrix_mul_eq_glPos_mul (atkinLehnerGLPos_coe hd hM') (mapGL_coe_int γ)
    (atkinLehnerGLPos_coe hd hM) rfl
  rw [atkinLehnerMatrixPSL, hGL, map_mul, glPosToPSL2R_mapGL, atkinLehnerMatrixPSL]

private lemma apply_one_zero_ne_zero_of_isAtkinLehnerMatrix {N d : ℕ} (hd : d ∥ N) (hd1 : d ≠ 1)
    {M : Matrix (Fin 2) (Fin 2) ℤ} (hM : IsAtkinLehnerMatrix N d M) : M 1 0 ≠ 0 := by
  intro h10
  have hdet : M 0 0 * M 1 1 = d := by
    have h := hM.det_eq
    rw [Matrix.det_fin_two, h10, mul_zero, sub_zero] at h
    exact h
  have hd2 : (d : ℤ) ^ 2 ∣ (d : ℤ) := by
    conv_rhs => rw [← hdet]
    rw [sq]
    exact mul_dvd_mul hM.dvd_apply_zero_zero hM.dvd_apply_one_one
  have hd2_nat : d ^ 2 ∣ d := Int.natCast_dvd_natCast.mp (by simpa [sq] using hd2)
  have hle : d ^ 2 ≤ d := Nat.le_of_dvd hd.pos hd2_nat
  have h2 : 2 ≤ d := by have := hd.pos; omega
  nlinarith

/-- An interior point `ofQuotient ⟦z⟧` of `X_0(N)` is fixed by `w_d` if and only if `z` is
fixed by some Atkin--Lehner matrix `M : ALMatrix hd.dvd`. -/
theorem atkinLehnerBiholomorph_ofQuotient_eq_self_iff {N d : ℕ} (hd : d ∥ N)
    (hd1 : d ≠ 1) (z : ℍ) :
    atkinLehnerBiholomorph hd (.ofQuotient (Quotient.mk'' z)) =
      .ofQuotient (Quotient.mk'' z) ↔
      ∃ M : ALMatrix hd.dvd, atkinLehnerMatrixPSL hd M.isAtkinLehner • z = z := by
  rw [atkinLehnerBiholomorph_ofQuotient_mk, Subgroup.CompactifiedQuotient.ofQuotient.injEq,
    Quotient.eq'', Subgroup.orbitRel_map_sl2zToPSL2R_iff]
  constructor
  · rintro ⟨γ, hγ, hfix⟩
    set M₀ : Matrix (Fin 2) (Fin 2) ℤ :=
      ((γ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) * atkinLehnerMatrix N d
    have hM₀ : IsAtkinLehnerMatrix N d M₀ :=
      (isAtkinLehnerMatrix_atkinLehnerMatrix hd).mul_left hd.dvd ((Gamma0 N).inv_mem hγ)
    have hPSL : atkinLehnerMatrixPSL hd hM₀ = _root_.sl2zToPSL2R γ⁻¹ * atkinLehnerPSL hd :=
      atkinLehnerMatrixPSL_mul_left hd γ⁻¹ (isAtkinLehnerMatrix_atkinLehnerMatrix hd) hM₀
    have hfix' : atkinLehnerMatrixPSL hd hM₀ • z = z := by
      rw [hPSL, mul_smul, sl2zToPSL2R_smul, inv_smul_eq_iff, hfix]
    have hne : M₀ 1 0 ≠ 0 := apply_one_zero_ne_zero_of_isAtkinLehnerMatrix hd hd1 hM₀
    rcases lt_or_gt_of_ne hne with hneg | hpos
    · refine ⟨⟨-M₀, isAtkinLehnerMatrix_neg hM₀, by simpa using neg_pos.mpr hneg⟩, ?_⟩
      rwa [atkinLehnerMatrixPSL_neg hd hM₀]
    · exact ⟨⟨M₀, hM₀, hpos⟩, hfix'⟩
  · rintro ⟨M, hfix⟩
    obtain ⟨γ, hγ, hPSL⟩ := atkinLehnerPSL_of_matrix hd M.isAtkinLehner
    refine ⟨γ⁻¹, (Gamma0 N).inv_mem hγ, ?_⟩
    rw [← sl2zToPSL2R_smul, map_inv, inv_smul_eq_iff, ← mul_smul, ← hPSL, hfix]

private lemma quadratic_eq_zero_of_atkinLehnerMatrixPSL_smul_eq {N d : ℕ} (hd : d ∥ N)
    {M : Matrix (Fin 2) (Fin 2) ℤ} (hM : IsAtkinLehnerMatrix N d M) {z : ℍ}
    (hz : atkinLehnerMatrixPSL hd hM • z = z) :
    (M 1 0 : ℂ) * ((z : ℂ) * z) + ((M 1 1 : ℂ) - M 0 0) * z - M 0 1 = 0 := by
  have hgl : atkinLehnerGL hd.pos hM • z = z := by
    have h := hz
    rw [atkinLehnerMatrixPSL, GLPos.toPSL_smul] at h
    exact h
  have hq := (UpperHalfPlane.gl_smul_eq_self_iff_quadratic (val_det_atkinLehnerGL_pos hd.pos hM)).mp
    hgl
  simp only [coe_atkinLehnerGL, Matrix.map_apply, Complex.ofReal_intCast] at hq
  linear_combination hq

private lemma trace_sq_lt_four_mul_of_smul_eq {N d : ℕ} (hd : d ∥ N)
    {M : Matrix (Fin 2) (Fin 2) ℤ} (hM : IsAtkinLehnerMatrix N d M) (h10 : M 1 0 ≠ 0) {z : ℍ}
    (hz : atkinLehnerMatrixPSL hd hM • z = z) :
    M.trace ^ 2 < 4 * (d : ℤ) := by
  have hq := quadratic_eq_zero_of_atkinLehnerMatrixPSL_smul_eq hd hM hz
  set a : ℝ := (M 1 0 : ℝ)
  set b : ℝ := (M 1 1 : ℝ) - (M 0 0 : ℝ)
  set c : ℝ := -(M 0 1 : ℝ)
  have ha0 : a ≠ 0 := Int.cast_ne_zero.mpr h10
  have him : a * (2 * z.re * z.im) + b * z.im = 0 := by
    have h := congrArg Complex.im hq
    simp only [Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.sub_re, Complex.intCast_im,
      Complex.intCast_re, zero_mul, add_zero, sub_zero, Complex.zero_im,
      UpperHalfPlane.coe_re, UpperHalfPlane.coe_im] at h
    dsimp only [a, b]
    linear_combination h
  have hlin : 2 * a * z.re + b = 0 := by
    have hfac : z.im * (2 * a * z.re + b) = 0 := by linear_combination him
    exact (mul_eq_zero.mp hfac).resolve_left z.im_ne_zero
  have hre : a * (z.re ^ 2 - z.im ^ 2) + b * z.re + c = 0 := by
    have h := congrArg Complex.re hq
    simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.sub_im,
      Complex.intCast_im, Complex.intCast_re, zero_mul, sub_zero, Complex.zero_re,
      UpperHalfPlane.coe_re, UpperHalfPlane.coe_im] at h
    dsimp only [a, b, c]
    linear_combination h
  have hdet_r : (M 0 0 : ℝ) * M 1 1 - M 0 1 * M 1 0 = d := by
    have h := hM.det_eq
    rw [Matrix.det_fin_two] at h
    exact_mod_cast h
  have htr_eq : (M.trace : ℝ) ^ 2 - 4 * (d : ℝ) = b ^ 2 - 4 * a * c := by
    rw [Matrix.trace_fin_two]
    dsimp only [a, b, c]
    push_cast
    linear_combination 4 * hdet_r
  have hneg : b ^ 2 - 4 * a * c = -(2 * a * z.im) ^ 2 := by
    linear_combination (2 * a * z.re + b) * hlin - 4 * a * hre
  have hlt_r : (M.trace : ℝ) ^ 2 < 4 * (d : ℝ) := by
    rw [← sub_neg, htr_eq, hneg, neg_lt_zero]
    exact sq_pos_of_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero ha0) z.im_ne_zero)
  exact_mod_cast hlt_r

private lemma trace_cases_of_smul_eq {N d : ℕ} (hd : d ∥ N) (hd1 : d ≠ 1)
    {M : Matrix (Fin 2) (Fin 2) ℤ} (hM : IsAtkinLehnerMatrix N d M) {z : ℍ}
    (hz : atkinLehnerMatrixPSL hd hM • z = z) :
    M.trace = 0 ∨ (d = 2 ∧ (M.trace = 2 ∨ M.trace = -2)) ∨
      (d = 3 ∧ (M.trace = 3 ∨ M.trace = -3)) := by
  have h10 := apply_one_zero_ne_zero_of_isAtkinLehnerMatrix hd hd1 hM
  have hlt := trace_sq_lt_four_mul_of_smul_eq hd hM h10 hz
  have hd_dvd : (d : ℤ) ∣ M.trace := by
    rw [Matrix.trace_fin_two]
    exact dvd_add hM.dvd_apply_zero_zero hM.dvd_apply_one_one
  obtain ⟨k, hk⟩ := hd_dvd
  rcases eq_or_ne k 0 with rfl | hk0
  · exact Or.inl (by simp [hk])
  · right
    rw [hk] at hlt
    have hk2 : 1 ≤ k ^ 2 := by
      have hcases : k ≤ -1 ∨ 1 ≤ k := by omega
      rcases hcases with h | h <;> nlinarith
    have hd_pos : 2 ≤ d := by have := hd.pos; omega
    have hdk : (d : ℤ) * k ^ 2 < 4 := by
      have hd_z : (0 : ℤ) < d := Int.natCast_pos.mpr hd.pos
      nlinarith
    have hd_lt : d < 4 := by
      have : (d : ℤ) < 4 := by nlinarith
      omega
    have hk_lt : k ^ 2 < 2 := by
      have : (2 : ℤ) ≤ d := by exact_mod_cast hd_pos
      nlinarith
    have hk_eq : k = 1 ∨ k = -1 := by
      have hle : k ^ 2 ≤ 1 := by omega
      have h1 : k ≤ 1 := by nlinarith
      have h2 : -1 ≤ k := by nlinarith
      omega
    rcases show d = 2 ∨ d = 3 by omega with rfl | rfl
    · left; refine ⟨rfl, ?_⟩
      rcases hk_eq with rfl | rfl <;> [left; right] <;> simp [hk]
    · right; refine ⟨rfl, ?_⟩
      rcases hk_eq with rfl | rfl <;> [left; right] <;> simp [hk]

/-- The unique fixed point in `ℍ` of a trace-zero Atkin--Lehner matrix `M : ALZeroMatrix hd`. -/
def alZeroRoot {N d : ℕ} (hd : d ∥ N) (M : ALZeroMatrix hd.dvd) : ℍ :=
  let _ : NeZero d := ⟨hd.pos.ne'⟩
  let _ : NeZero (4 * d) := ⟨Nat.mul_ne_zero (by decide) hd.pos.ne'⟩
  BinaryQuadraticForm.root (alZeroMatrixEquivPosDef hd.dvd M).val

/-- A trace-zero Atkin--Lehner matrix fixes `alZeroRoot hd M` in `PSL(2, ℝ)`. -/
theorem atkinLehnerMatrixPSL_smul_alZeroRoot {N d : ℕ} (hd : d ∥ N)
    (M : ALZeroMatrix hd.dvd) :
    atkinLehnerMatrixPSL hd M.isAtkinLehner • alZeroRoot hd M = alZeroRoot hd M := by
  have hd_inst : NeZero d := ⟨hd.pos.ne'⟩
  have h4d_inst : NeZero (4 * d) := ⟨Nat.mul_ne_zero (by decide) hd.pos.ne'⟩
  rw [atkinLehnerMatrixPSL, GLPos.toPSL_smul]
  change atkinLehnerGL hd.pos M.isAtkinLehner • alZeroRoot hd M = alZeroRoot hd M
  rw [UpperHalfPlane.gl_smul_eq_self_iff_quadratic
    (val_det_atkinLehnerGL_pos hd.pos M.isAtkinLehner)]
  have hroot := (BinaryQuadraticForm.eq_root_iff (alZeroMatrixEquivPosDef hd.dvd M).val
    (alZeroRoot hd M)).mp rfl
  rw [coe_alZeroMatrixEquivPosDef, BinaryQuadraticForm.ofMatrix_a,
    BinaryQuadraticForm.ofMatrix_b, BinaryQuadraticForm.ofMatrix_c] at hroot
  simp only [coe_atkinLehnerGL, Matrix.map_apply, Complex.ofReal_intCast]
  push_cast at hroot
  linear_combination hroot

/-- Any point of `ℍ` fixed by a trace-zero `ALMatrix` equals `alZeroRoot hd` of that matrix. -/
theorem alZeroRoot_eq_of_trace_eq_zero {N d : ℕ} (hd : d ∥ N) {M : ALMatrix hd.dvd}
    (htr : M.val.trace = 0) {z : ℍ} (hz : atkinLehnerMatrixPSL hd M.isAtkinLehner • z = z) :
    z = alZeroRoot hd ⟨M.val, M.isAtkinLehner, htr, M.zero_lt_apply_one_zero⟩ := by
  have hd_inst : NeZero d := ⟨hd.pos.ne'⟩
  have h4d_inst : NeZero (4 * d) := ⟨Nat.mul_ne_zero (by decide) hd.pos.ne'⟩
  let M0 : ALZeroMatrix hd.dvd := ⟨M.val, M.isAtkinLehner, htr, M.zero_lt_apply_one_zero⟩
  refine (BinaryQuadraticForm.eq_root_iff (alZeroMatrixEquivPosDef hd.dvd M0).val z).mpr ?_
  rw [coe_alZeroMatrixEquivPosDef, BinaryQuadraticForm.ofMatrix_a,
    BinaryQuadraticForm.ofMatrix_b, BinaryQuadraticForm.ofMatrix_c]
  have hq := quadratic_eq_zero_of_atkinLehnerMatrixPSL_smul_eq hd M.isAtkinLehner hz
  dsimp only [M0]
  push_cast
  linear_combination hq

/-- Distinct trace-zero Atkin--Lehner matrices determine distinct fixed points in `ℍ`. -/
theorem alZeroRoot_injective {N d : ℕ} (hd : d ∥ N) :
    Function.Injective (alZeroRoot hd) := by
  have hd_inst : NeZero d := ⟨hd.pos.ne'⟩
  have h4d_inst : NeZero (4 * d) := ⟨Nat.mul_ne_zero (by decide) hd.pos.ne'⟩
  intro M₁ M₂ h
  have h1 := BinaryQuadraticForm.root_injective h
  exact (alZeroMatrixEquivPosDef hd.dvd).injective (Subtype.ext h1)

/-- Conjugation of `M : ALZeroMatrix hd.dvd` by `g : ConjAct ↥(Gamma0 N)` corresponds to the
Möbius action of `g` on `alZeroRoot hd M`. -/
theorem alZeroRoot_smul {N d : ℕ} (hd : d ∥ N) (g : ConjAct ↥(Gamma0 N))
    (M : ALZeroMatrix hd.dvd) :
    alZeroRoot hd (let _ : NeZero d := ⟨hd.pos.ne'⟩; g • M) =
      ((ConjAct.ofConjAct g : ↥(Gamma0 N)) : SL(2, ℤ)) • alZeroRoot hd M := by
  have hd_inst : NeZero d := ⟨hd.pos.ne'⟩
  have h4d_inst : NeZero (4 * d) := ⟨Nat.mul_ne_zero (by decide) hd.pos.ne'⟩
  dsimp only [alZeroRoot]
  rw [alZeroMatrixEquivPosDef_smul]
  exact BinaryQuadraticForm.root_smul ((ConjAct.ofConjAct g : ↥(Gamma0 N)) : SL(2, ℤ))
    (alZeroMatrixEquivPosDef hd.dvd M).val

private lemma card_stabilizer_gamma0_eq_two_mul {N : ℕ} (z : ℍ) :
    Nat.card (stabilizer ↥(Gamma0 N) z) =
      2 * Nat.card (stabilizer ((Gamma0 N).map _root_.sl2zToPSL2R) z) := by
  have h := TauCeti.card_stabilizer_eq_card_ker_mul_card_stabilizer
    (_root_.sl2zToPSL2R.subgroupMap (Gamma0 N))
    (MonoidHom.subgroupMap_surjective _root_.sl2zToPSL2R (Gamma0 N)) z
    fun γ ↦ by
      change (_root_.sl2zToPSL2R (γ : SL(2, ℤ))) • z = (γ : SL(2, ℤ)) • z
      rw [sl2zToPSL2R_smul]
  have hker : (_root_.sl2zToPSL2R.subgroupMap (Gamma0 N)).ker =
      (Subgroup.center SL(2, ℤ)).subgroupOf (Gamma0 N) := by
    rw [Subgroup.ker_subgroupMap, _root_.sl2zToPSL2R_ker]
  have h2 : Nat.card ((Subgroup.center SL(2, ℤ)).subgroupOf (Gamma0 N)) = 2 :=
    (Matrix.SpecialLinearGroup.card_center_subgroupOf_eq_two_iff (Gamma0 N)).mpr
      (by rw [mem_Gamma0_iff_dvd]; simp)
  rwa [hker, h2] at h

/-- The `ConjAct ↥(Gamma0 N)` stabilizer cardinality of `M : ALZeroMatrix hd.dvd` is twice the
`Γ₀(N)/±1` stabilizer cardinality of `alZeroRoot hd M`. -/
theorem card_stabilizer_alZeroMatrix {N d : ℕ} (hd : d ∥ N) (M : ALZeroMatrix hd.dvd) :
    (let _ : NeZero d := ⟨hd.pos.ne'⟩;
      Nat.card (stabilizer (ConjAct ↥(Gamma0 N)) M)) =
      2 * Nat.card (stabilizer ((Gamma0 N).map _root_.sl2zToPSL2R) (alZeroRoot hd M)) := by
  have hd_inst : NeZero d := ⟨hd.pos.ne'⟩
  dsimp only
  have he : stabilizer (ConjAct ↥(Gamma0 N)) M ≃ stabilizer ↥(Gamma0 N) (alZeroRoot hd M) :=
    Equiv.ofBijective
      (fun g ↦ ⟨ConjAct.ofConjAct g.val, by
        rw [MulAction.mem_stabilizer_iff, Subgroup.smul_def, ← alZeroRoot_smul hd g.val M,
          MulAction.mem_stabilizer_iff.mp g.property]⟩)
      ⟨fun g₁ g₂ h ↦ Subtype.ext (ConjAct.ofConjAct.injective (Subtype.mk.inj h)),
       fun γ ↦ ⟨⟨ConjAct.toConjAct γ.val, by
          rw [MulAction.mem_stabilizer_iff]
          apply alZeroRoot_injective hd
          rw [alZeroRoot_smul hd, ConjAct.ofConjAct_toConjAct]
          exact MulAction.mem_stabilizer_iff.mp γ.property⟩,
        Subtype.ext (ConjAct.ofConjAct_toConjAct γ.val)⟩⟩
  rw [Nat.card_congr he, card_stabilizer_gamma0_eq_two_mul]

/-- The `Γ₀(N)/±1` stabilizer order at `alZeroRoot hd M` is `1`, `2`, or `3`. -/
theorem cardStabilizer_alZeroRoot_cases {N d : ℕ} (hd : d ∥ N)
    (M : ALZeroMatrix hd.dvd) :
    Nat.card (stabilizer ((Gamma0 N).map _root_.sl2zToPSL2R) (alZeroRoot hd M)) = 1 ∨
      Nat.card (stabilizer ((Gamma0 N).map _root_.sl2zToPSL2R) (alZeroRoot hd M)) = 2 ∨
      Nat.card (stabilizer ((Gamma0 N).map _root_.sl2zToPSL2R) (alZeroRoot hd M)) = 3 := by
  by_cases h1 : Nat.card (stabilizer ((Gamma0 N).map _root_.sl2zToPSL2R) (alZeroRoot hd M)) = 1
  · exact Or.inl h1
  · right
    rcases (Gamma0 N).exists_smul_eq_of_card_stabilizer_ne_one h1 with ⟨_, _, h2⟩ | ⟨_, _, h3⟩
    · exact Or.inl h2
    · exact Or.inr h3

/-- If an Atkin--Lehner matrix `M` of nonzero trace fixes `z : ℍ`, then `z` is elliptic for
`Γ₀(N)/±1`. -/
theorem cardStabilizer_ne_one_of_atkinLehner_trace_ne_zero {N d : ℕ} (hd : d ∥ N)
    (hd1 : d ≠ 1) {M : Matrix (Fin 2) (Fin 2) ℤ} (hM : IsAtkinLehnerMatrix N d M) {z : ℍ}
    (hz : atkinLehnerMatrixPSL hd hM • z = z) (htr : M.trace ≠ 0) :
    Nat.card (stabilizer ((Gamma0 N).map _root_.sl2zToPSL2R) z) ≠ 1 := by
  have htr_cases : (d = 2 ∧ (M.trace = 2 ∨ M.trace = -2)) ∨
      (d = 3 ∧ (M.trace = 3 ∨ M.trace = -3)) := by
    rcases trace_cases_of_smul_eq hd hd1 hM hz with h0 | h2 | h3
    · exact absurd h0 htr
    · exact Or.inl h2
    · exact Or.inr h3
  obtain ⟨δ, hδ, hsq⟩ := hM.exists_mem_Gamma0_mul_self
  have htr_sq : (M * M).trace = M.trace ^ 2 - 2 * M.det := by
    simp only [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.det_fin_two]
    ring
  have hδ_tr : (d : ℤ) * (δ : Matrix (Fin 2) (Fin 2) ℤ).trace = M.trace ^ 2 - 2 * (d : ℤ) := by
    have h := congrArg Matrix.trace hsq
    rw [Matrix.trace_smul, smul_eq_mul] at h
    rw [htr_sq, hM.det_eq] at h
    exact h.symm
  have hδ_tr_01 : (δ : Matrix (Fin 2) (Fin 2) ℤ).trace = 0 ∨
      (δ : Matrix (Fin 2) (Fin 2) ℤ).trace = 1 := by
    rcases htr_cases with ⟨rfl, htr2⟩ | ⟨rfl, htr3⟩
    · left; rcases htr2 with h | h <;> rw [h] at hδ_tr <;> omega
    · right; rcases htr3 with h | h <;> rw [h] at hδ_tr <;> omega
  have hδ_ne_center : δ ∉ Subgroup.center SL(2, ℤ) := by
    intro hc
    rw [mem_center_iff_eq_one_or_eq_neg_one] at hc
    rcases hc with rfl | rfl <;> simp at hδ_tr_01
  have hδ_psl : _root_.sl2zToPSL2R δ = (atkinLehnerMatrixPSL hd hM) ^ 2 := by
    refine eq_of_smul_eq_smul (α := ℍ) fun w ↦ ?_
    rw [sl2zToPSL2R_smul, sq, mul_smul, atkinLehnerMatrixPSL, GLPos.toPSL_smul,
      GLPos.toPSL_smul, ← mul_smul]
    symm
    refine UpperHalfPlane.smul_eq_smul_of_coe_eq_smul (c := (d : ℝ)) ?_ w
    ext i j
    have hij := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℤ ↦ ((A i j : ℤ) : ℝ)) hsq
    simp only [Matrix.smul_apply, smul_eq_mul, Int.cast_mul, Int.cast_natCast,
      Matrix.mul_apply, Fin.sum_univ_two, Int.cast_add] at hij
    simpa [atkinLehnerGLPos, Matrix.GeneralLinearGroup.coe_mul, coe_atkinLehnerGL, mapGL_coe_matrix,
      Matrix.SpecialLinearGroup.map_apply_coe, Matrix.mul_apply, Fin.sum_univ_two] using hij
  have hδ_fix : _root_.sl2zToPSL2R δ • z = z := by rw [hδ_psl, sq, mul_smul, hz, hz]
  have hδ_ne1 : _root_.sl2zToPSL2R δ ≠ 1 :=
    fun h1 ↦ hδ_ne_center ((_root_.sl2zToPSL2R_ker ▸ MonoidHom.mem_ker).mpr h1)
  intro hone
  have hmem : (⟨_root_.sl2zToPSL2R δ, Subgroup.mem_map_of_mem _ hδ⟩ :
      ↥((Gamma0 N).map _root_.sl2zToPSL2R)) ∈ stabilizer ((Gamma0 N).map _root_.sl2zToPSL2R) z :=
    hδ_fix
  rw [Subgroup.card_eq_one.mp hone, Subgroup.mem_bot] at hmem
  exact hδ_ne1 (congrArg Subtype.val hmem)

private def conjAtkinLehnerGL {N d : ℕ} (hd : d ∥ N) {M : Matrix (Fin 2) (Fin 2) ℤ}
    (hM : IsAtkinLehnerMatrix N d M) (α : SL(2, ℤ)) : GL (Fin 2) ℝ :=
  (mapGL ℝ α)⁻¹ * atkinLehnerGL hd.pos hM * mapGL ℝ α

private lemma conjAtkinLehnerGL_coe {N d : ℕ} (hd : d ∥ N) {M : Matrix (Fin 2) (Fin 2) ℤ}
    (hM : IsAtkinLehnerMatrix N d M) (α : SL(2, ℤ)) :
    (conjAtkinLehnerGL hd hM α : Matrix (Fin 2) (Fin 2) ℝ) =
      (((α⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) * M * α).map ((↑) : ℤ → ℝ) := by
  have hinv : (mapGL ℝ α)⁻¹ = mapGL ℝ α⁻¹ := (mapGL ℝ).map_inv α |>.symm
  ext i j
  simp only [conjAtkinLehnerGL, hinv, Matrix.GeneralLinearGroup.coe_mul, coe_atkinLehnerGL,
    mapGL_coe_matrix, Matrix.SpecialLinearGroup.map_apply_coe, Matrix.map_apply,
    algebraMap_int_eq, Int.coe_castRingHom, Matrix.mul_apply, Fin.sum_univ_two,
    Int.cast_add, Int.cast_mul]

private lemma sl2z_conj_trace_det (α : SL(2, ℤ)) (M : Matrix (Fin 2) (Fin 2) ℤ) :
    (((α⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) * M * α).trace = M.trace ∧
      (((α⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) * M * α).det = M.det := by
  have hααinv : (α : Matrix (Fin 2) (Fin 2) ℤ) * ((α⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) =
      1 := by
    rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one]
  constructor
  · rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc _ _ M, hααinv, Matrix.one_mul]
  · have hd1 : ((α⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ).det = 1 := α⁻¹.prop
    have hd2 : (α : Matrix (Fin 2) (Fin 2) ℤ).det = 1 := α.prop
    rw [Matrix.det_mul, Matrix.det_mul, hd1, hd2, one_mul, mul_one]

private lemma conjAtkinLehnerGL_det_pos {N d : ℕ} (hd : d ∥ N) {M : Matrix (Fin 2) (Fin 2) ℤ}
    (hM : IsAtkinLehnerMatrix N d M) (α : SL(2, ℤ)) :
    0 < (conjAtkinLehnerGL hd hM α : Matrix (Fin 2) (Fin 2) ℝ).det := by
  rw [conjAtkinLehnerGL_coe]
  set A : Matrix (Fin 2) (Fin 2) ℤ := ((α⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) * M * α
  have hdet : A.det = d := (sl2z_conj_trace_det α M).2.trans hM.det_eq
  have hdet_r : (A.map ((↑) : ℤ → ℝ)).det = (A.det : ℝ) := by
    simp only [Matrix.det_fin_two, Matrix.map_apply]
    push_cast
    ring
  rw [hdet_r, hdet]
  exact_mod_cast hd.pos

private lemma conjAtkinLehnerGL_smul_eq_iff {N d : ℕ} (hd : d ∥ N) {M : Matrix (Fin 2) (Fin 2) ℤ}
    (hM : IsAtkinLehnerMatrix N d M) (α : SL(2, ℤ)) (w : ℍ) :
    conjAtkinLehnerGL hd hM α • w = w ↔ atkinLehnerMatrixPSL hd hM • (α • w) = α • w := by
  have hgl : atkinLehnerMatrixPSL hd hM • (α • w) = α • w ↔
      atkinLehnerGL hd.pos hM • (α • w) = α • w := by
    rw [atkinLehnerMatrixPSL, GLPos.toPSL_smul]
    rfl
  rw [hgl, conjAtkinLehnerGL, mul_smul, mul_smul, SpecialLinearGroup.mapGL_smul, inv_smul_eq_iff,
    ← SpecialLinearGroup.mapGL_smul]

private lemma sl2z_conj_mul_trace (α K : SL(2, ℤ)) (M : Matrix (Fin 2) (Fin 2) ℤ) :
    (((α * K * α⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) * M).trace =
      ((K : Matrix (Fin 2) (Fin 2) ℤ) *
        (((α⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) * M * α)).trace := by
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
    Matrix.mul_assoc ((α : Matrix (Fin 2) (Fin 2) ℤ) * (K : Matrix (Fin 2) (Fin 2) ℤ)),
    Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]
  rw [Matrix.trace_mul_comm (K : Matrix (Fin 2) (Fin 2) ℤ)]
  simp only [Matrix.mul_assoc]

private lemma sl2z_conj_one_add_smul (α K : SL(2, ℤ)) (c : ℤ) :
    ((α⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) *
        (1 + c • ((α * K * α⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ)) * α =
      1 + c • (K : Matrix (Fin 2) (Fin 2) ℤ) := by
  have hinv : ((α⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) * α = 1 := by
    rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one]
  have hconj : ((α⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) *
      ((α * K * α⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) * α = K := by
    calc ((α⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) *
          ((α * K * α⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) * α
        = ((α⁻¹ * (α * K * α⁻¹) * α : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) := by
          simp only [Matrix.SpecialLinearGroup.coe_mul]
      _ = (K : Matrix (Fin 2) (Fin 2) ℤ) := by
          rw [show α⁻¹ * (α * K * α⁻¹) * α = K by group]
  calc ((α⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) *
        (1 + c • ((α * K * α⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ)) * α
      = ((α⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) * α +
          c • (((α⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) *
            ((α * K * α⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) * α) := by
          simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one,
            Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
    _ = 1 + c • (K : Matrix (Fin 2) (Fin 2) ℤ) := by rw [hinv, hconj]

private lemma atkinLehner_conj_fix {N d : ℕ} (hd : d ∥ N) {M : Matrix (Fin 2) (Fin 2) ℤ}
    (hM : IsAtkinLehnerMatrix N d M) {δ : SL(2, ℤ)} (hδ_mem : δ ∈ Gamma0 N) {z : ℍ}
    (hδ_fix : δ • z = z) (hz : atkinLehnerMatrixPSL hd hM • z = z) :
    atkinLehnerMatrixPSL hd (hM.mul_left hd.dvd hδ_mem) • z = z := by
  rw [atkinLehnerMatrixPSL_mul_left hd δ hM (hM.mul_left hd.dvd hδ_mem), mul_smul, hz,
    sl2zToPSL2R_smul, hδ_fix]

private lemma matrix_eq_of_smul_I_eq_I {N d : ℕ} (hd : d ∥ N) {M : Matrix (Fin 2) (Fin 2) ℤ}
    (hM : IsAtkinLehnerMatrix N d M) (α : SL(2, ℤ))
    (hz : atkinLehnerMatrixPSL hd hM • (α • UpperHalfPlane.I) = α • UpperHalfPlane.I) :
    let M' : Matrix (Fin 2) (Fin 2) ℤ := ((α⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) * M * α
    M' 0 0 = M' 1 1 ∧ M' 0 1 = -M' 1 0 := by
  intro M'
  have hfix := (conjAtkinLehnerGL_smul_eq_iff hd hM α UpperHalfPlane.I).mpr hz
  have hdet : 0 < (conjAtkinLehnerGL hd hM α).det.val := by
    rw [Matrix.GeneralLinearGroup.val_det_apply]
    exact conjAtkinLehnerGL_det_pos hd hM α
  obtain ⟨h1, h2⟩ := (UpperHalfPlane.gl_smul_I_eq_I_iff_of_pos hdet).mp hfix
  rw [conjAtkinLehnerGL_coe] at h1 h2
  simp only [Matrix.map_apply] at h1 h2
  have h2' : ((M' 0 1 : ℤ) : ℝ) = ((-M' 1 0 : ℤ) : ℝ) := by push_cast; exact h2
  exact ⟨@Int.cast_injective ℝ _ _ _ _ h1, @Int.cast_injective ℝ _ _ _ _ h2'⟩

private lemma rho_sq_add_rho_add_one : (ρ : ℂ) * ρ + ρ + 1 = 0 := by
  let K : SL(2, ℤ) := ModularGroup.T⁻¹ * ModularGroup.S
  have hρ_fix : K • ρ = ρ := ModularGroup.stabilizer_ρ.mpr (by simp [K])
  have hdet : 0 < (mapGL ℝ K : Matrix (Fin 2) (Fin 2) ℝ).det := by
    have h := (Matrix.mem_glpos _).mp (mapGL_mem_glPos K)
    rwa [Matrix.GeneralLinearGroup.val_det_apply] at h
  have hq := (UpperHalfPlane.gl_smul_eq_self_iff_quadratic hdet).mp
    (by rw [SpecialLinearGroup.mapGL_smul]; exact hρ_fix)
  simp only [mapGL_coe_matrix, Matrix.SpecialLinearGroup.map_apply_coe, Matrix.map_apply,
    algebraMap_int_eq, Int.coe_castRingHom, Complex.ofReal_intCast] at hq
  have h01 : (K : Matrix (Fin 2) (Fin 2) ℤ) 0 1 = -1 := by decide
  have h10 : (K : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = 1 := by decide
  have h00 : (K : Matrix (Fin 2) (Fin 2) ℤ) 0 0 = -1 := by decide
  have h11 : (K : Matrix (Fin 2) (Fin 2) ℤ) 1 1 = 0 := by decide
  rw [h01, h10, h00, h11] at hq
  push_cast at hq
  linear_combination hq

private lemma matrix_eq_of_smul_ρ_eq_ρ {N d : ℕ} (hd : d ∥ N) {M : Matrix (Fin 2) (Fin 2) ℤ}
    (hM : IsAtkinLehnerMatrix N d M) (α : SL(2, ℤ))
    (hz : atkinLehnerMatrixPSL hd hM • (α • ρ) = α • ρ) :
    let M' : Matrix (Fin 2) (Fin 2) ℤ := ((α⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) * M * α
    M' 1 1 = M' 0 0 + M' 1 0 ∧ M' 0 1 = -M' 1 0 := by
  intro M'
  have hq := (UpperHalfPlane.gl_smul_eq_self_iff_quadratic (conjAtkinLehnerGL_det_pos hd hM α)).mp
    ((conjAtkinLehnerGL_smul_eq_iff hd hM α ρ).mpr hz)
  rw [conjAtkinLehnerGL_coe] at hq
  simp only [Matrix.map_apply, Complex.ofReal_intCast] at hq
  have hlin : (((M' 1 1 - M' 0 0 - M' 1 0 : ℤ) : ℝ) : ℂ) * ρ +
      (((-(M' 0 1 + M' 1 0) : ℤ) : ℝ) : ℂ) = 0 := by
    push_cast
    linear_combination hq - (M' 1 0 : ℂ) * rho_sq_add_rho_add_one
  obtain ⟨h1, h2⟩ := (UpperHalfPlane.ofReal_mul_add_eq_zero_iff ρ).mp hlin
  have h1' : ((M' 1 1 - M' 0 0 - M' 1 0 : ℤ) : ℝ) = ((0 : ℤ) : ℝ) := by simpa using h1
  have h2' : ((-(M' 0 1 + M' 1 0) : ℤ) : ℝ) = ((0 : ℤ) : ℝ) := by simpa using h2
  have h1z : M' 1 1 - M' 0 0 - M' 1 0 = 0 := @Int.cast_injective ℝ _ _ _ _ h1'
  have h2z : -(M' 0 1 + M' 1 0) = 0 := @Int.cast_injective ℝ _ _ _ _ h2'
  exact ⟨by omega, by omega⟩

/-- An order-$2$ elliptic point of `X_0(N)` is fixed by `w_d` ($d \parallel N$, $d \ne 1$) iff
$d = 2$, and is never fixed by a trace-zero Atkin--Lehner matrix. -/
theorem atkinLehner_orderTwo_fixed_iff {N d : ℕ} (hd : d ∥ N) (hd1 : d ≠ 1) {z : ℍ}
    (hz : Nat.card (stabilizer ((Gamma0 N).map _root_.sl2zToPSL2R) z) = 2) :
    (atkinLehnerBiholomorph hd (.ofQuotient (Quotient.mk'' z)) =
      .ofQuotient (Quotient.mk'' z) ↔ d = 2) ∧
      ¬ ∃ M : ALZeroMatrix hd.dvd, alZeroRoot hd M = z := by
  have hz_ne1 : Nat.card (stabilizer ((Gamma0 N).map _root_.sl2zToPSL2R) z) ≠ 1 := by omega
  rcases (Gamma0 N).exists_smul_eq_of_card_stabilizer_ne_one hz_ne1 with
    ⟨α, rfl, _⟩ | ⟨α, _, h3⟩
  · have hδ_mem : α * ModularGroup.S * α⁻¹ ∈ Gamma0 N := by
      have hcard := (Gamma0 N).card_stabilizer_map_smul_I α
      rw [hz] at hcard
      split_ifs at hcard with hm
      · exact hm
      · omega
    let δ : SL(2, ℤ) := α * ModularGroup.S * α⁻¹
    have hS_fix : ModularGroup.S • UpperHalfPlane.I = UpperHalfPlane.I :=
      ModularGroup.stabilizer_I.mpr (by simp)
    have hδ_fix_I : δ • (α • UpperHalfPlane.I) = α • UpperHalfPlane.I := by
      simp only [δ, mul_smul, inv_smul_smul, hS_fix]
    have hδ_trace : ∀ M : Matrix (Fin 2) (Fin 2) ℤ,
        let M' := ((α⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) * M * α
        M' 0 0 = M' 1 1 → M' 0 1 = -M' 1 0 →
        ((δ : Matrix (Fin 2) (Fin 2) ℤ) * M).trace =
          -2 * (((α⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) * M * α) 1 0 := by
      intro M M' h1 h2
      have hS : (ModularGroup.S : Matrix (Fin 2) (Fin 2) ℤ) = !![0, -1; 1, 0] := rfl
      rw [sl2z_conj_mul_trace α ModularGroup.S M, Matrix.trace_fin_two, Matrix.mul_apply,
        Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two, hS]
      change _ = -2 * M' 1 0
      simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.empty_val', Matrix.cons_val_fin_one]
      dsimp only [M'] at *
      rw [← h1, h2]
      ring
    have hnot_al0 : ¬ ∃ M : ALZeroMatrix hd.dvd, alZeroRoot hd M = α • UpperHalfPlane.I := by
      rintro ⟨M, hM⟩
      have hfix : atkinLehnerMatrixPSL hd M.isAtkinLehner • (α • UpperHalfPlane.I) =
          α • UpperHalfPlane.I :=
        hM ▸ atkinLehnerMatrixPSL_smul_alZeroRoot hd M
      have hM' := matrix_eq_of_smul_I_eq_I hd M.isAtkinLehner α hfix
      set M' : Matrix (Fin 2) (Fin 2) ℤ :=
        ((α⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) * M.val * α
      have hconj_td := sl2z_conj_trace_det α M.val
      have h00 : M' 0 0 = 0 := by
        have ht : M'.trace = 0 := hconj_td.1.trans M.trace_eq_zero
        rw [Matrix.trace_fin_two] at ht
        linarith [hM'.1]
      have hδM_mem := M.isAtkinLehner.mul_left hd.dvd hδ_mem
      have hδM_fix := atkinLehner_conj_fix hd M.isAtkinLehner hδ_mem hδ_fix_I hfix
      have hδ_tr := hδ_trace M.val hM'.1 hM'.2
      have h10 : M' 1 0 ^ 2 = d := by
        have hd_eq : M'.det = d := hconj_td.2.trans M.isAtkinLehner.det_eq
        rw [Matrix.det_fin_two, h00, ← hM'.1, hM'.2] at hd_eq
        linarith
      rcases trace_cases_of_smul_eq hd hd1 hδM_mem hδM_fix with h0 | ⟨rfl, htr2⟩ | ⟨rfl, htr3⟩
      · rw [hδ_tr] at h0
        have hm0 : M' 1 0 = 0 := by change -2 * M' 1 0 = 0 at h0; omega
        rw [hm0, zero_pow (by decide)] at h10
        exact hd.pos.ne' (by exact_mod_cast h10.symm)
      · rw [hδ_tr] at htr2
        change -2 * M' 1 0 = 2 ∨ -2 * M' 1 0 = -2 at htr2
        have hpm : M' 1 0 = -1 ∨ M' 1 0 = 1 := by omega
        rcases hpm with h | h <;> rw [h] at h10 <;> norm_num at h10
      · rw [hδ_tr] at htr3
        change -2 * M' 1 0 = 3 ∨ -2 * M' 1 0 = -3 at htr3
        omega
    refine ⟨⟨fun hfix ↦ ?_, ?_⟩, hnot_al0⟩
    · obtain ⟨M, hfixM⟩ :=
        (atkinLehnerBiholomorph_ofQuotient_eq_self_iff hd hd1 (α • UpperHalfPlane.I)).mp hfix
      have hM' := matrix_eq_of_smul_I_eq_I hd M.isAtkinLehner α hfixM
      set M' : Matrix (Fin 2) (Fin 2) ℤ :=
        ((α⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) * M.val * α
      have hconj_td := sl2z_conj_trace_det α M.val
      have hM_tr : M.val.trace = 2 * M' 0 0 := by
        rw [← hconj_td.1, Matrix.trace_fin_two]
        change M' 0 0 + M' 1 1 = 2 * M' 0 0
        rw [← hM'.1]
        ring
      have hδM_mem := M.isAtkinLehner.mul_left hd.dvd hδ_mem
      have hδM_fix := atkinLehner_conj_fix hd M.isAtkinLehner hδ_mem hδ_fix_I hfixM
      have hδ_tr := hδ_trace M.val hM'.1 hM'.2
      have hdetM' : M' 0 0 ^ 2 + M' 1 0 ^ 2 = d := by
        have hd_eq : M'.det = d := hconj_td.2.trans M.isAtkinLehner.det_eq
        rw [Matrix.det_fin_two, ← hM'.1, hM'.2] at hd_eq
        linarith
      rcases trace_cases_of_smul_eq hd hd1 M.isAtkinLehner hfixM with h0 | ⟨rfl, _⟩ | ⟨rfl, hm⟩
      · have h00 : M' 0 0 = 0 := by omega
        rcases trace_cases_of_smul_eq hd hd1 hδM_mem hδM_fix with h0' | ⟨rfl, _⟩ | ⟨rfl, hm'⟩
        · have h10 : M' 1 0 = 0 := by
            rw [hδ_tr] at h0'
            change -2 * M' 1 0 = 0 at h0'
            omega
          rw [h00, h10] at hdetM'
          exact absurd hdetM' (by have := hd.pos; omega)
        · rfl
        · rw [hδ_tr] at hm'
          change -2 * M' 1 0 = 3 ∨ -2 * M' 1 0 = -3 at hm'
          omega
      · rfl
      · rw [hM_tr] at hm
        omega
    · rintro rfl
      rw [atkinLehnerBiholomorph_ofQuotient_eq_self_iff hd hd1]
      let M : Matrix (Fin 2) (Fin 2) ℤ := 1 + (δ : Matrix (Fin 2) (Fin 2) ℤ)
      have hδN := (mem_Gamma0_iff_dvd).mp hδ_mem
      have h2N : (2 : ℤ) ∣ (N : ℤ) := Int.natCast_dvd_natCast.mpr hd.dvd
      have hmod2 : ∀ a b c d' : ZMod 2, a * d' - b * c = 1 → c ^ 2 + d' ^ 2 = 0 →
          1 + (a * c + b * d') = 0 ∧ 1 + (-a * c - b * d') = 0 := by
        intro a b c d'; fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d' <;> decide
      have hS : (ModularGroup.S : Matrix (Fin 2) (Fin 2) ℤ) = !![0, -1; 1, 0] := rfl
      have hδ_conj : δ 1 0 = α 1 0 ^ 2 + α 1 1 ^ 2 ∧
          δ 0 0 = α 0 0 * α 1 0 + α 0 1 * α 1 1 ∧
          δ 1 1 = -(α 0 0 * α 1 0 + α 0 1 * α 1 1) := by
        have hδ_mat : (δ : Matrix (Fin 2) (Fin 2) ℤ) =
            (α : Matrix (Fin 2) (Fin 2) ℤ) * (ModularGroup.S : Matrix (Fin 2) (Fin 2) ℤ) *
              (α : Matrix (Fin 2) (Fin 2) ℤ).adjugate := by
          simp only [δ, Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv]
        have h_entry (i j : Fin 2) : (δ : Matrix (Fin 2) (Fin 2) ℤ) i j =
            ((α : Matrix (Fin 2) (Fin 2) ℤ) * (ModularGroup.S : Matrix (Fin 2) (Fin 2) ℤ) *
              (α : Matrix (Fin 2) (Fin 2) ℤ).adjugate) i j :=
          congrArg (fun X : Matrix (Fin 2) (Fin 2) ℤ ↦ X i j) hδ_mat
        refine ⟨?_, ?_, ?_⟩
        · rw [h_entry 1 0]
          simp [Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two]; ring
        · rw [h_entry 0 0]
          simp [Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two]; ring
        · rw [h_entry 1 1]
          simp [Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two]; ring
      have h2c : (((α 1 0 : ℤ) : ZMod 2) ^ 2 + ((α 1 1 : ℤ) : ZMod 2) ^ 2) = 0 := by
        have h2d : (2 : ℤ) ∣ δ 1 0 := h2N.trans hδN
        have h2z := (ZMod.intCast_zmod_eq_zero_iff_dvd (δ 1 0) 2).mpr (by exact_mod_cast h2d)
        rw [hδ_conj.1] at h2z
        exact_mod_cast h2z
      have hdet2 := intCast_fin_two_mul_sub_mul_eq_one (R := ZMod 2) α
      have hm2 := hmod2 _ _ _ _ hdet2 h2c
      have h00_2 : (2 : ℤ) ∣ M 0 0 := by
        change ((2 : ℕ) : ℤ) ∣ M 0 0
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        change ((1 + δ 0 0 : ℤ) : ZMod 2) = 0
        rw [hδ_conj.2.1]
        exact_mod_cast hm2.1
      have h11_2 : (2 : ℤ) ∣ M 1 1 := by
        change ((2 : ℕ) : ℤ) ∣ M 1 1
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        change ((1 + δ 1 1 : ℤ) : ZMod 2) = 0
        rw [hδ_conj.2.2]
        push_cast
        linear_combination hm2.2
      have hM_det : M.det = 2 := by
        have hδ_det : (δ : Matrix (Fin 2) (Fin 2) ℤ).det = 1 := δ.prop
        have hδ_tr : (δ : Matrix (Fin 2) (Fin 2) ℤ).trace = 0 := by
          rw [Matrix.trace_fin_two, hδ_conj.2.1, hδ_conj.2.2]; ring
        rw [Matrix.det_fin_two] at hδ_det ⊢
        rw [Matrix.trace_fin_two] at hδ_tr
        change (1 + δ 0 0) * (1 + δ 1 1) - (0 + δ 0 1) * (0 + δ 1 0) = 2
        linear_combination hδ_det + hδ_tr
      have hδN' : (N : ℤ) ∣ (δ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 := hδN
      have hAL : IsAtkinLehnerMatrix N 2 M :=
        ⟨h00_2,
         by change (N : ℤ) ∣ (0 + (δ : Matrix (Fin 2) (Fin 2) ℤ) 1 0); rw [zero_add]; exact hδN',
         h11_2, hM_det⟩
      have hM_conj : ((α⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) * M *
          (α : Matrix (Fin 2) (Fin 2) ℤ) = !![1, -1; 1, 1] := by
        have h := sl2z_conj_one_add_smul α ModularGroup.S 1
        simp only [one_smul] at h
        rw [h]
        ext i j; fin_cases i <;> fin_cases j <;> simp
      have hfix : atkinLehnerMatrixPSL hd hAL • (α • UpperHalfPlane.I) =
          α • UpperHalfPlane.I := by
        rw [← conjAtkinLehnerGL_smul_eq_iff]
        refine (UpperHalfPlane.gl_smul_I_eq_I_iff_of_pos (by
          rw [Matrix.GeneralLinearGroup.val_det_apply]
          exact conjAtkinLehnerGL_det_pos hd hAL α)).mpr ?_
        rw [conjAtkinLehnerGL_coe, hM_conj]
        simp
      rcases lt_or_gt_of_ne (apply_one_zero_ne_zero_of_isAtkinLehnerMatrix hd hd1 hAL) with
        hn | hp
      · exact ⟨⟨-M, isAtkinLehnerMatrix_neg hAL, neg_pos.mpr hn⟩,
          by rwa [atkinLehnerMatrixPSL_neg hd hAL]⟩
      · exact ⟨⟨M, hAL, hp⟩, hfix⟩
  · omega

/-- An order-$3$ elliptic point of `X_0(N)` is fixed by `w_d` ($d \parallel N$, $d \ne 1$) iff
$d = 3$, and is fixed by a trace-zero Atkin--Lehner matrix iff $d = 3$. -/
theorem atkinLehner_orderThree_fixed_iff {N d : ℕ} (hd : d ∥ N) (hd1 : d ≠ 1) {z : ℍ}
    (hz : Nat.card (stabilizer ((Gamma0 N).map _root_.sl2zToPSL2R) z) = 3) :
    (atkinLehnerBiholomorph hd (.ofQuotient (Quotient.mk'' z)) =
      .ofQuotient (Quotient.mk'' z) ↔ d = 3) ∧
      ((∃ M : ALZeroMatrix hd.dvd, alZeroRoot hd M = z) ↔ d = 3) := by
  have hz_ne1 : Nat.card (stabilizer ((Gamma0 N).map _root_.sl2zToPSL2R) z) ≠ 1 := by omega
  rcases (Gamma0 N).exists_smul_eq_of_card_stabilizer_ne_one hz_ne1 with
    ⟨α, _, h2⟩ | ⟨α, rfl, _⟩
  · omega
  · have hδ_mem : α * (ModularGroup.T⁻¹ * ModularGroup.S) * α⁻¹ ∈ Gamma0 N := by
      have hcard := (Gamma0 N).card_stabilizer_map_smul_ρ α
      rw [hz] at hcard
      split_ifs at hcard with hm
      · exact hm
      · omega
    let K : SL(2, ℤ) := ModularGroup.T⁻¹ * ModularGroup.S
    let δ : SL(2, ℤ) := α * K * α⁻¹
    have hδ_fix_ρ : δ • (α • ρ) = α • ρ := by
      have hK_fix : K • ρ = ρ := ModularGroup.stabilizer_ρ.mpr (by simp [K])
      simp only [δ, mul_smul, inv_smul_smul, hK_fix]
    have hK_TS : (K : Matrix (Fin 2) (Fin 2) ℤ) = !![-1, -1; 1, 0] := by decide
    have hK_TSinv : ((K⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = !![0, 1; -1, -1] := by
      decide
    have hfwd : atkinLehnerBiholomorph hd (.ofQuotient (Quotient.mk'' (α • ρ))) =
        .ofQuotient (Quotient.mk'' (α • ρ)) → d = 3 := by
      intro hfix
      obtain ⟨M, hfixM⟩ := (atkinLehnerBiholomorph_ofQuotient_eq_self_iff hd hd1 (α • ρ)).mp hfix
      have hM' := matrix_eq_of_smul_ρ_eq_ρ hd M.isAtkinLehner α hfixM
      set M' : Matrix (Fin 2) (Fin 2) ℤ :=
        ((α⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) * M.val * α
      have hconj_td := sl2z_conj_trace_det α M.val
      set p : ℤ := M' 0 0
      set r : ℤ := M' 1 0
      have hdet_eq : p ^ 2 + p * r + r ^ 2 = d := by
        have hd_eq : M'.det = d := hconj_td.2.trans M.isAtkinLehner.det_eq
        rw [Matrix.det_fin_two, hM'.1, hM'.2] at hd_eq
        linear_combination hd_eq
      have ht0 : M.val.trace = 2 * p + r := by
        rw [← hconj_td.1, Matrix.trace_fin_two]
        change M' 0 0 + M' 1 1 = 2 * p + r
        rw [hM'.1]
        ring
      have hδM_mem := M.isAtkinLehner.mul_left hd.dvd hδ_mem
      have ht1 : ((δ : Matrix (Fin 2) (Fin 2) ℤ) * M.val).trace = -p - 2 * r := by
        rw [sl2z_conj_mul_trace α K M.val, Matrix.trace_fin_two, Matrix.mul_apply,
          Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two, hK_TS]
        change (-1) * M' 0 0 + (-1) * M' 1 0 + (1 * M' 0 1 + 0 * M' 1 1) = -p - 2 * r
        rw [hM'.2]
        ring
      have ht2 : (((δ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) * M.val).trace = r - p := by
        have hδinv : (δ⁻¹ : SL(2, ℤ)) = α * K⁻¹ * α⁻¹ := by simp [δ, mul_assoc]
        rw [hδinv, sl2z_conj_mul_trace α K⁻¹ M.val, Matrix.trace_fin_two, Matrix.mul_apply,
          Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two, hK_TSinv]
        change 0 * M' 0 0 + 1 * M' 1 0 + ((-1) * M' 0 1 + (-1) * M' 1 1) = r - p
        rw [hM'.1, hM'.2]
        ring
      have hdvd0 : (d : ℤ) ∣ M.val.trace := by
        rw [Matrix.trace_fin_two]
        exact dvd_add M.isAtkinLehner.dvd_apply_zero_zero M.isAtkinLehner.dvd_apply_one_one
      have hdvd1 : (d : ℤ) ∣ ((δ : Matrix (Fin 2) (Fin 2) ℤ) * M.val).trace := by
        rw [Matrix.trace_fin_two]
        exact dvd_add hδM_mem.dvd_apply_zero_zero hδM_mem.dvd_apply_one_one
      obtain ⟨k₀, hk₀⟩ := hdvd0
      obtain ⟨k₁, hk₁⟩ := hdvd1
      have hsq_id : M.val.trace ^ 2 + ((δ : Matrix (Fin 2) (Fin 2) ℤ) * M.val).trace ^ 2 +
          (((δ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) * M.val).trace ^ 2 = 6 * (d : ℤ) := by
        rw [ht0, ht1, ht2]
        linear_combination 6 * hdet_eq
      have hsum_k : (((δ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) * M.val).trace =
          -(d : ℤ) * (k₀ + k₁) := by
        have h0 : M.val.trace + ((δ : Matrix (Fin 2) (Fin 2) ℤ) * M.val).trace +
            (((δ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) * M.val).trace = 0 := by
          rw [ht0, ht1, ht2]; ring
        linear_combination h0 - hk₀ - hk₁
      rw [hk₀, hk₁, hsum_k] at hsq_id
      have hdk : (d : ℤ) * (2 * (k₀ ^ 2 + k₀ * k₁ + k₁ ^ 2)) = 6 := by
        refine mul_left_cancel₀ (Int.natCast_ne_zero.mpr hd.pos.ne') ?_
        linear_combination hsq_id
      have hk_pos : 1 ≤ k₀ ^ 2 + k₀ * k₁ + k₁ ^ 2 := by
        by_contra hle
        have h0 : 2 * (k₀ ^ 2 + k₀ * k₁ + k₁ ^ 2) = 0 := by
          nlinarith [sq_nonneg (k₀ + k₁), sq_nonneg k₀, sq_nonneg k₁]
        rw [h0, mul_zero] at hdk
        norm_num at hdk
      have hd_le3 : d ≤ 3 := by
        have : 2 * (d : ℤ) ≤ 6 := by
          nlinarith [show (2 : ℤ) ≤ 2 * (k₀ ^ 2 + k₀ * k₁ + k₁ ^ 2) by omega]
        omega
      have hd_ne2 : d ≠ 2 := by
        rintro rfl
        omega
      have hd_pos := hd.pos
      omega
    have hbwd_al0 : d = 3 → ∃ M : ALZeroMatrix hd.dvd, alZeroRoot hd M = α • ρ := by
      rintro rfl
      let M : Matrix (Fin 2) (Fin 2) ℤ := 1 + (2 : ℤ) • (δ : Matrix (Fin 2) (Fin 2) ℤ)
      have hδN := (mem_Gamma0_iff_dvd).mp hδ_mem
      have h3N : (3 : ℤ) ∣ (N : ℤ) := Int.natCast_dvd_natCast.mpr hd.dvd
      have hδ_conj : δ 1 0 = α 1 0 ^ 2 - α 1 0 * α 1 1 + α 1 1 ^ 2 ∧
          δ 0 0 = -α 0 0 * α 1 1 + α 0 0 * α 1 0 + α 0 1 * α 1 1 ∧
          δ 1 1 = -(α 0 0 * α 1 0 + α 0 1 * α 1 1 - α 0 1 * α 1 0) := by
        have hδ_mat : (δ : Matrix (Fin 2) (Fin 2) ℤ) =
            (α : Matrix (Fin 2) (Fin 2) ℤ) * (K : Matrix (Fin 2) (Fin 2) ℤ) *
              ((α : Matrix (Fin 2) (Fin 2) ℤ).adjugate) := by
          simp only [δ, Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv]
        have h_entry (i j : Fin 2) : (δ : Matrix (Fin 2) (Fin 2) ℤ) i j =
            ((α : Matrix (Fin 2) (Fin 2) ℤ) * (K : Matrix (Fin 2) (Fin 2) ℤ) *
              (α : Matrix (Fin 2) (Fin 2) ℤ).adjugate) i j :=
          congrArg (fun X : Matrix (Fin 2) (Fin 2) ℤ ↦ X i j) hδ_mat
        refine ⟨?_, ?_, ?_⟩
        · rw [h_entry 1 0]
          simp [Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two, hK_TS]; ring
        · rw [h_entry 0 0]
          simp [Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two, hK_TS]; ring
        · rw [h_entry 1 1]
          simp [Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two, hK_TS]; ring
      have hmod3 : ∀ a b c d' : ZMod 3, a * d' - b * c = 1 → c ^ 2 - c * d' + d' ^ 2 = 0 →
          1 + 2 * (-a * d' + a * c + b * d') = 0 ∧
          1 + 2 * (-(a * c + b * d' - b * c)) = 0 := by
        intro a b c d'; fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d' <;> decide
      have h3c : (((α 1 0 : ℤ) : ZMod 3) ^ 2 - ((α 1 0 : ℤ) : ZMod 3) * ((α 1 1 : ℤ) : ZMod 3) +
          ((α 1 1 : ℤ) : ZMod 3) ^ 2) = 0 := by
        have h3d : (3 : ℤ) ∣ δ 1 0 := h3N.trans hδN
        have h3z := (ZMod.intCast_zmod_eq_zero_iff_dvd (δ 1 0) 3).mpr (by exact_mod_cast h3d)
        rw [hδ_conj.1] at h3z
        exact_mod_cast h3z
      have hdet3 := intCast_fin_two_mul_sub_mul_eq_one (R := ZMod 3) α
      have hm3 := hmod3 _ _ _ _ hdet3 h3c
      have h00_3 : (3 : ℤ) ∣ M 0 0 := by
        change ((3 : ℕ) : ℤ) ∣ M 0 0
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        change ((1 + 2 * δ 0 0 : ℤ) : ZMod 3) = 0
        rw [hδ_conj.2.1]
        exact_mod_cast hm3.1
      have h11_3 : (3 : ℤ) ∣ M 1 1 := by
        change ((3 : ℕ) : ℤ) ∣ M 1 1
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        change ((1 + 2 * δ 1 1 : ℤ) : ZMod 3) = 0
        rw [hδ_conj.2.2]
        exact_mod_cast hm3.2
      have hδ_tr : (δ : Matrix (Fin 2) (Fin 2) ℤ).trace = -1 := by
        rw [Matrix.trace_fin_two, hδ_conj.2.1, hδ_conj.2.2]
        have hdetα : α 0 0 * α 1 1 - α 0 1 * α 1 0 = 1 := by
          rw [← Matrix.det_fin_two]
          exact α.prop
        linear_combination -hdetα
      have hM_tr : M.trace = 0 := by
        rw [Matrix.trace_add, Matrix.trace_one, Matrix.trace_smul, smul_eq_mul]
        simp [hδ_tr]
      have hM_det : M.det = 3 := by
        have hδ_det : (δ : Matrix (Fin 2) (Fin 2) ℤ).det = 1 := δ.prop
        rw [Matrix.det_fin_two] at hδ_det ⊢
        rw [Matrix.trace_fin_two] at hδ_tr
        change (1 + 2 * δ 0 0) * (1 + 2 * δ 1 1) - (0 + 2 * δ 0 1) * (0 + 2 * δ 1 0) = 3
        linear_combination 4 * hδ_det + 2 * hδ_tr
      have hδN' : (N : ℤ) ∣ (δ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 := hδN
      have hAL : IsAtkinLehnerMatrix N 3 M :=
        ⟨h00_3, by
          change (N : ℤ) ∣ (0 + 2 * (δ : Matrix (Fin 2) (Fin 2) ℤ) 1 0)
          rw [zero_add]
          exact dvd_mul_of_dvd_right hδN' 2,
          h11_3, hM_det⟩
      have hM_conj : ((α⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) * M *
          (α : Matrix (Fin 2) (Fin 2) ℤ) = !![-1, -2; 2, 1] := by
        rw [sl2z_conj_one_add_smul α K 2]
        ext i j; fin_cases i <;> fin_cases j <;> simp [hK_TS]
      have hfix : atkinLehnerMatrixPSL hd hAL • (α • ρ) = α • ρ := by
        rw [← conjAtkinLehnerGL_smul_eq_iff]
        refine (UpperHalfPlane.gl_smul_eq_self_iff_quadratic
          (conjAtkinLehnerGL_det_pos hd hAL α)).mpr ?_
        rw [conjAtkinLehnerGL_coe, hM_conj]
        simp only [Matrix.map_apply, Complex.ofReal_intCast, Matrix.of_apply, Matrix.cons_val',
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
        linear_combination 2 * rho_sq_add_rho_add_one
      rcases lt_or_gt_of_ne (apply_one_zero_ne_zero_of_isAtkinLehnerMatrix hd hd1 hAL) with
        hn | hp
      · let M0 : ALMatrix hd.dvd := ⟨-M, isAtkinLehnerMatrix_neg hAL, neg_pos.mpr hn⟩
        have htr0 : M0.val.trace = 0 := by simp [M0, hM_tr]
        have hfix0 : atkinLehnerMatrixPSL hd M0.isAtkinLehner • (α • ρ) = α • ρ := by
          dsimp only [M0]
          rwa [atkinLehnerMatrixPSL_neg hd hAL]
        exact ⟨⟨M0.val, M0.isAtkinLehner, htr0, M0.zero_lt_apply_one_zero⟩,
          (alZeroRoot_eq_of_trace_eq_zero hd htr0 hfix0).symm⟩
      · let M0 : ALMatrix hd.dvd := ⟨M, hAL, hp⟩
        exact ⟨⟨M0.val, M0.isAtkinLehner, hM_tr, M0.zero_lt_apply_one_zero⟩,
          (alZeroRoot_eq_of_trace_eq_zero hd (M := M0) hM_tr hfix).symm⟩
    refine ⟨⟨hfwd, fun h3 ↦ ?_⟩,
      ⟨fun ⟨M, hM⟩ ↦ hfwd (by
          rw [atkinLehnerBiholomorph_ofQuotient_eq_self_iff hd hd1]
          exact ⟨⟨M.val, M.isAtkinLehner, M.zero_lt_apply_one_zero⟩,
            hM ▸ atkinLehnerMatrixPSL_smul_alZeroRoot hd M⟩),
       hbwd_al0⟩⟩
    obtain ⟨M, hM⟩ := hbwd_al0 h3
    rw [atkinLehnerBiholomorph_ofQuotient_eq_self_iff hd hd1]
    exact ⟨⟨M.val, M.isAtkinLehner, M.zero_lt_apply_one_zero⟩,
      hM ▸ atkinLehnerMatrixPSL_smul_alZeroRoot hd M⟩

end FixedPointsClassification

end PaperLib.ModularForm
