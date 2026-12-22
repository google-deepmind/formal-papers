/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.OperatorDilation.AglerDecomposition
public import PaperLib.Analysis.OperatorDilation.AglerMcCarthy
public import PaperLib.Analysis.SeveralComplexVariables.MonomialSeries.CauchyTaylor
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.ProdL2

import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.ConjSqrt
import TauCeti.Analysis.Complex.PowerSeries.Polydisc
import TauCeti.Analysis.Complex.TorusIntegral
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.PosSemidef.Basic

/-!
# Polydisc Agler Decompositions and Lurking-Isometry Colligation Realizations

Develops the operator-theoretic decomposition and colligation realization framework for holomorphic
contractions and the Schur--Agler class on the open unit polydisc `polydisc d` in `ℂ^d` under
standard Lean axioms:

1. **Schur class, polydisc power-series calculus, Schur--Agler class, and inner functions**:
   `IsSchurOn`, `polydiscCalc`, `IsSchurAgler`, `distinguishedTorus`, `torusMeasure`,
   `IsPolydiscInner`, and `IsOperatorInner`.
2. **Orthogonal decompositions, Agler decompositions, and colligation realizations**:
   `aglerTupleOp`, `OrthogonalDecomp`, `PolydiscAglerDecomp`, `colligationCLM`,
   `PolydiscRealization`, `PolydiscUnitaryRealization`, the contractive lurking-isometry
   realization, Halmos unitary enlargement (`0 < d`), the converse colligation construction,
   operator-inner tuple witnesses, and sharpness of `0 < d` at `d = 0`.

## Main declarations

* `OperatorDilation.IsSchurOn`, `OperatorDilation.polydiscCalc`, `OperatorDilation.IsSchurAgler`
* `OperatorDilation.distinguishedTorus`, `OperatorDilation.torusMeasure`,
  `OperatorDilation.IsPolydiscInner`, `OperatorDilation.IsOperatorInner`
* `OperatorDilation.aglerTupleOp`, `OperatorDilation.OrthogonalDecomp`,
  `OperatorDilation.PolydiscAglerDecomp`, `OperatorDilation.EnlargedModelSpace`
* `OperatorDilation.colligationCLM`, `OperatorDilation.PolydiscRealization`,
  `OperatorDilation.PolydiscUnitaryRealization`
* `OperatorDilation.PolydiscAglerDecomp.nonempty_polydiscRealization`,
  `OperatorDilation.PolydiscAglerDecomp.exists_enlarged_polydiscUnitaryRealization`,
  `OperatorDilation.PolydiscAglerDecomp.ofIsometryColligation`
* `OperatorDilation.isOperatorInner_aglerTupleOp`,
  `OperatorDilation.not_nonempty_polydiscAglerDecomp_zero_dim_zero`

Agler,
*Operator Theory: Advances and Applications* 48 (1990, 47--66; Agler and McCarthy, *Pick
Interpolation and Hilbert Function Spaces*, AMS, 2002, Chapter 11):
* `OperatorDilation.IsSchurOn`,
  `OperatorDilation.polydiscCalc`, `OperatorDilation.IsSchurAgler`,
  `OperatorDilation.distinguishedTorus`, `OperatorDilation.torusMeasure`,
  `OperatorDilation.IsPolydiscInner`, `OperatorDilation.IsOperatorInner`.
* `OperatorDilation.summable_polydiscCalc`,
  `OperatorDilation.hasSum_polydiscCalc`, `OperatorDilation.polydiscCalc_smul_one`,
  `OperatorDilation.polydiscCalc_conj_diagOp`, `OperatorDilation.IsSchurAgler.isSchurOn_polydisc`.
* `OperatorDilation.aglerTupleOp`,
  `OperatorDilation.OrthogonalDecomp`, `OperatorDilation.PolydiscAglerDecomp`,
  `OperatorDilation.colligationCLM`, `OperatorDilation.PolydiscRealization`,
  `OperatorDilation.PolydiscUnitaryRealization`.
*
  `OperatorDilation.PolydiscAglerDecomp.diag_eq`,
  `OperatorDilation.PolydiscAglerDecomp.isSchurOn`,
  `OperatorDilation.PolydiscRealization.transfer_eq`,
  `OperatorDilation.PolydiscAglerDecomp.nonempty_polydiscRealization`,
  `OperatorDilation.PolydiscAglerDecomp.exists_enlarged_polydiscUnitaryRealization`,
  `OperatorDilation.PolydiscAglerDecomp.ofIsometryColligation`.
* `OperatorDilation.isOperatorInner_aglerTupleOp`,
  `OperatorDilation.not_nonempty_polydiscAglerDecomp_zero_dim_zero`.

## References

* Jim Agler, Connor Evans, Zinaida Lykova, N. J. Young, *Boundary behavior of functions in the
  Schur-Agler class of the polydisc*, arXiv:2508.13742 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology ContinuousLinearMap
open scoped ComplexConjugate ENNReal InnerProduct InnerProductSpace Matrix.Norms.L2Operator

namespace OperatorDilation

universe u v

/-! ### Section 1: Schur Class, Polydisc Calculus, Schur--Agler Class, and Inner Functions -/

section SchurAndCalculus

variable {d n : ℕ} {U : Set (Fin d → ℂ)} {φ : (Fin d → ℂ) → ℂ}

/-- A function `φ : (Fin d → ℂ) → ℂ` belongs to the **Schur class** on `U` if `φ` is complex
differentiable on `U` and bounded in norm by `1` at every point of `U`. -/
def IsSchurOn {d : ℕ} (U : Set (Fin d → ℂ)) (φ : (Fin d → ℂ) → ℂ) : Prop :=
  DifferentiableOn ℂ φ U ∧ ∀ z ∈ U, ‖φ z‖ ≤ 1

/-- Definitional characterization of `OperatorDilation.IsSchurOn`. -/
theorem isSchurOn_def (U : Set (Fin d → ℂ)) (φ : (Fin d → ℂ) → ℂ) :
    IsSchurOn U φ ↔ DifferentiableOn ℂ φ U ∧ ∀ z ∈ U, ‖φ z‖ ≤ 1 := Iff.rfl

@[simp, grind =]
theorem isSchurOn_iff : IsSchurOn U φ ↔ DifferentiableOn ℂ φ U ∧ ∀ z ∈ U, ‖φ z‖ ≤ 1 := Iff.rfl

/-- A Schur function on `U` is complex differentiable on `U`. -/
theorem IsSchurOn.differentiableOn (hφ : IsSchurOn U φ) : DifferentiableOn ℂ φ U := hφ.1

/-- A Schur function on `U` has norm at most `1` at every point of `U`. -/
theorem IsSchurOn.norm_le_one (hφ : IsSchurOn U φ) {z : Fin d → ℂ} (hz : z ∈ U) :
    ‖φ z‖ ≤ 1 := hφ.2 z hz

private lemma isCompleteReinhardt_polydisc (d : ℕ) :
    Complex.IsCompleteReinhardt (polydisc d) := by
  rw [Complex.isCompleteReinhardt_iff]
  exact fun _ _ hz hw j ↦ (hw j).trans_lt (mem_polydisc.mp hz j)

private lemma opMonomial_succ' {m : ℕ} {R : Type*} [Monoid R] (X : Fin (m + 1) → R)
    (α : Fin (m + 1) → ℕ) :
    opMonomial X α = X 0 ^ α 0 * opMonomial (X ∘ Fin.succ) (α ∘ Fin.succ) := by
  rw [opMonomial_def, opMonomial_def, List.ofFn_succ, List.prod_cons]; rfl

private lemma opMonomial_const_one' {d : ℕ} {R : Type*} [Monoid R] (α : Fin d → ℕ) :
    opMonomial (fun _ : Fin d ↦ (1 : R)) α = 1 := by
  induction d with
  | zero => exact opMonomial_zero _ _
  | succ d ih => rw [opMonomial_succ', one_pow, one_mul]; exact ih (α ∘ Fin.succ)

/-- Operator-norm submultiplicativity for `opMonomial`:
`‖opMonomial T α‖ ≤ ∏ j, ‖T j‖ ^ α j`. -/
theorem norm_opMonomial_le {d : ℕ} {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (T : Fin d → (H →L[ℂ] H)) (α : Fin d → ℕ) :
    ‖opMonomial T α‖ ≤ ∏ j : Fin d, ‖T j‖ ^ α j := by
  have hpow : ∀ (A : H →L[ℂ] H) (k : ℕ), ‖A ^ k‖ ≤ ‖A‖ ^ k := fun A k ↦ by
    cases k with
    | zero => rw [pow_zero, pow_zero]; exact opNorm_le_bound _ zero_le_one fun _ ↦ by simp
    | succ k => exact norm_pow_le' _ (Nat.succ_pos k)
  induction d with
  | zero =>
    rw [opMonomial_zero, Finset.univ_eq_empty, Finset.prod_empty]
    exact opNorm_le_bound _ zero_le_one fun _ ↦ by simp
  | succ d ih =>
    rw [opMonomial_succ', Fin.prod_univ_succ]
    exact (norm_mul_le _ _).trans (mul_le_mul (hpow _ _) (ih _ _)
      (norm_nonneg _) (pow_nonneg (norm_nonneg _) _))

/-- Coordinatewise scalar homogeneity of `opMonomial`. -/
theorem opMonomial_smul {d : ℕ} {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (z : Fin d → ℂ) (T : Fin d → (H →L[ℂ] H)) (α : Fin d → ℕ) :
    opMonomial (fun j ↦ z j • T j) α = (∏ j : Fin d, z j ^ α j) • opMonomial T α := by
  induction d with
  | zero => simp [opMonomial_zero]
  | succ d ih =>
    rw [opMonomial_succ', Fin.prod_univ_succ, opMonomial_succ']
    change (z 0 • T 0) ^ α 0 * opMonomial (fun j ↦ (z ∘ Fin.succ) j • (T ∘ Fin.succ) j)
      (α ∘ Fin.succ) = _
    rw [ih _ _ (α ∘ Fin.succ), smul_pow, smul_mul_smul_comm]; rfl

/-- **Polydisc power-series calculus** `φ(T)` of a tuple `T : Fin d → (H →L[ℂ] H)` on a complex
normed space `H`, defined via origin Cauchy--Taylor coefficients and `opMonomial`. -/
def polydiscCalc {d : ℕ} {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (φ : (Fin d → ℂ) → ℂ) (T : Fin d → (H →L[ℂ] H)) : H →L[ℂ] H :=
  ∑' α : Fin d → ℕ, Complex.holomorphicTaylorCoeff φ 0 α • opMonomial T α

/-- Definitional formula for `OperatorDilation.polydiscCalc`. -/
theorem polydiscCalc_def {d : ℕ} {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (φ : (Fin d → ℂ) → ℂ) (T : Fin d → (H →L[ℂ] H)) :
    polydiscCalc φ T =
      ∑' α : Fin d → ℕ, Complex.holomorphicTaylorCoeff φ 0 α • opMonomial T α := rfl

/-- Absolute summability of the Taylor series defining `polydiscCalc φ T` whenever `φ` is complex
differentiable on `polydisc d` and every `T j` is a strict contraction (`‖T j‖ < 1`). -/
theorem summable_polydiscCalc {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (hφ : DifferentiableOn ℂ φ (polydisc d))
    {T : Fin d → (H →L[ℂ] H)} (hT : ∀ j, ‖T j‖ < 1) :
    Summable (fun α : Fin d → ℕ ↦ ‖Complex.holomorphicTaylorCoeff φ 0 α • opMonomial T α‖) := by
  by_cases hd : d = 0
  · subst hd; exact (hasSum_fintype _).summable
  have hd_pos : 0 < d := Nat.pos_of_ne_zero hd
  let s : ℝ := Finset.univ.sup' ⟨⟨0, hd_pos⟩, Finset.mem_univ _⟩ fun j ↦ ‖T j‖
  have hs0 : 0 ≤ s := (norm_nonneg _).trans
    (Finset.le_sup' (fun j ↦ ‖T j‖) (Finset.mem_univ ⟨0, hd_pos⟩))
  have hs1 : s < 1 := (Finset.sup'_lt_iff _).mpr fun j _ ↦ hT j
  let R : ℝ := (s + 1) / 2
  have hR_pos : 0 < R := by dsimp [R]; linarith
  have hsub : (Set.univ.pi fun _ : Fin d ↦ closedBall (0 : ℂ) R) ⊆ polydisc d :=
    fun z hz ↦ mem_polydisc.mpr fun j ↦
      (by simpa [mem_closedBall, dist_zero_right] using hz j trivial : ‖z j‖ ≤ R).trans_lt
        (by dsimp [R]; linarith)
  have hK : IsCompact (Set.univ.pi fun _ : Fin d ↦ sphere (0 : ℂ) R) :=
    isCompact_univ_pi fun _ ↦ isCompact_sphere 0 R
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn
    (hφ.continuousOn.mono ((pi_mono fun _ _ ↦ sphere_subset_closedBall).trans hsub))
  have hM0 : 0 ≤ M := (norm_nonneg _).trans
    (hM (fun _ ↦ (R : ℂ)) fun _ _ ↦ by simp [abs_of_pos hR_pos])
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun α ↦ ?_)
    ((TauCeti.hasSum_prod_geometric_of_norm_lt_one (r := fun _ : Fin d ↦ s / R) fun _ ↦ by
      rw [Real.norm_of_nonneg (div_nonneg hs0 hR_pos.le), div_lt_one hR_pos]
      dsimp [R]; linarith).summable.mul_left M)
  rw [norm_smul]
  have hc := Complex.norm_holomorphicTaylorCoeff_le (c := 0) (R := fun _ ↦ R)
    (isOpen_polydisc d) hφ (fun _ ↦ hR_pos) hsub hM α
  have hT_le : ‖opMonomial T α‖ ≤ ∏ j : Fin d, s ^ α j :=
    (norm_opMonomial_le T α).trans <| Finset.prod_le_prod₀ (fun _ _ ↦ pow_nonneg (norm_nonneg _) _)
      fun j _ ↦ pow_le_pow_left₀ (norm_nonneg _)
        (Finset.le_sup' (fun i ↦ ‖T i‖) (Finset.mem_univ j)) _
  calc ‖Complex.holomorphicTaylorCoeff φ 0 α‖ * ‖opMonomial T α‖
      ≤ (M * ∏ j : Fin d, R⁻¹ ^ α j) * ∏ j : Fin d, s ^ α j :=
        mul_le_mul hc hT_le (norm_nonneg _) (by positivity)
    _ = M * ∏ j : Fin d, (s / R) ^ α j := by
        rw [mul_assoc, ← Finset.prod_mul_distrib]
        exact congrArg (M * ·) (Finset.prod_congr rfl fun _ _ ↦ by
          rw [← mul_pow, div_eq_mul_inv, mul_comm])

/-- Unconditional convergence of `polydiscCalc φ T` when `φ` is holomorphic on `polydisc d` and
`∀ j, ‖T j‖ < 1`. -/
theorem hasSum_polydiscCalc {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    [CompleteSpace H] (hφ : DifferentiableOn ℂ φ (polydisc d))
    {T : Fin d → (H →L[ℂ] H)} (hT : ∀ j, ‖T j‖ < 1) :
    HasSum (fun α : Fin d → ℕ ↦ Complex.holomorphicTaylorCoeff φ 0 α • opMonomial T α)
      (polydiscCalc φ T) :=
  (summable_polydiscCalc hφ hT).of_norm.hasSum

/-- On scalar multiples `z j • 1` with `z ∈ polydisc d`, `polydiscCalc φ` evaluates to `φ z • 1`. -/
theorem polydiscCalc_smul_one {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (hφ : DifferentiableOn ℂ φ (polydisc d))
    {z : Fin d → ℂ} (hz : z ∈ polydisc d) :
    polydiscCalc φ (fun j ↦ z j • (1 : H →L[ℂ] H)) = φ z • 1 := by
  have hsum := Complex.hasSum_holomorphicTaylorCoeff_zero_of_isCompleteReinhardt
    (isOpen_polydisc d) (isCompleteReinhardt_polydisc d) hφ hz
  let L : ℂ →L[ℂ] (H →L[ℂ] H) := (1 : ℂ →L[ℂ] ℂ).smulRight (1 : H →L[ℂ] H)
  have hL : HasSum
      (fun α : Fin d → ℕ ↦
        Complex.holomorphicTaylorCoeff φ 0 α • opMonomial (fun j ↦ z j • (1 : H →L[ℂ] H)) α)
      (φ z • (1 : H →L[ℂ] H)) :=
    (L.hasSum hsum).congr_fun fun α ↦ by
      rw [opMonomial_smul, opMonomial_const_one', smul_smul, mul_comm]; rfl
  exact hL.tsum_eq

private lemma opMonomial_conj_diagOp {d n : ℕ} {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℂ H] (w : Fin d → Fin n → ℂ) (S : EuclideanSpace ℂ (Fin n) ≃L[ℂ] H)
    (α : Fin d → ℕ) :
    opMonomial (fun j ↦ S.toContinuousLinearMap ∘L diagOp (w j) ∘L S.symm.toContinuousLinearMap)
        α =
      S.toContinuousLinearMap ∘L diagOp (fun a ↦ ∏ j : Fin d, w j a ^ α j) ∘L
        S.symm.toContinuousLinearMap := by
  induction d with
  | zero =>
    rw [opMonomial_zero]; ext x
    have h1 : diagOp (fun _ : Fin n ↦ (1 : ℂ)) (S.symm x) = S.symm x := by
      ext a; simp [diagOp_apply]
    change x = S (diagOp (fun _ ↦ 1) (S.symm x)); rw [h1, S.apply_symm_apply]
  | succ d ih =>
    rw [opMonomial_succ']
    change (S.toContinuousLinearMap ∘L diagOp (w 0) ∘L S.symm.toContinuousLinearMap) ^ α 0 *
        opMonomial (fun j ↦ S.toContinuousLinearMap ∘L diagOp ((w ∘ Fin.succ) j) ∘L
          S.symm.toContinuousLinearMap) (α ∘ Fin.succ) = _
    rw [ih (w ∘ Fin.succ) (α ∘ Fin.succ)]
    have hpow : ∀ (k : ℕ) (u : Fin n → ℂ),
        ((S.toContinuousLinearMap ∘L diagOp (w 0) ∘L S.symm.toContinuousLinearMap) ^ k) *
          (S.toContinuousLinearMap ∘L diagOp u ∘L S.symm.toContinuousLinearMap) =
        S.toContinuousLinearMap ∘L diagOp (fun a ↦ w 0 a ^ k * u a) ∘L
          S.symm.toContinuousLinearMap := fun k u ↦ by
      induction k with
      | zero => simp
      | succ k ihk =>
        rw [pow_succ', mul_assoc, ihk]
        ext x
        change S (diagOp (w 0) (S.symm (S (diagOp (fun a ↦ w 0 a ^ k * u a) (S.symm x))))) =
          S (diagOp (fun a ↦ w 0 a ^ (k + 1) * u a) (S.symm x))
        rw [S.symm_apply_apply]; congr 1; ext a; simp [diagOp_apply]; ring
    simpa only [Fin.prod_univ_succ, Function.comp_apply] using
      hpow (α 0) (fun a ↦ ∏ j : Fin d, w j.succ a ^ α j.succ)

/-- Evaluation of `polydiscCalc φ` on a tuple of operators simultaneously similar via `S` to
`diagOp (w j)` with eigenvalues in `polydisc d`. -/
theorem polydiscCalc_conj_diagOp {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℂ H] (hφ : DifferentiableOn ℂ φ (polydisc d))
    {w : Fin d → Fin n → ℂ} (hw : ∀ j a, ‖w j a‖ < 1) (S : EuclideanSpace ℂ (Fin n) ≃L[ℂ] H) :
    polydiscCalc φ
        (fun j ↦ S.toContinuousLinearMap ∘L diagOp (w j) ∘L S.symm.toContinuousLinearMap) =
      S.toContinuousLinearMap ∘L diagOp (fun a ↦ φ (fun j ↦ w j a)) ∘L
        S.symm.toContinuousLinearMap := by
  have hpi : HasSum
      (fun α : Fin d → ℕ ↦ fun a : Fin n ↦
        Complex.holomorphicTaylorCoeff φ 0 α * ∏ j, w j a ^ α j)
      (fun a : Fin n ↦ φ (fun j ↦ w j a)) :=
    Pi.hasSum.mpr fun a ↦
      (Complex.hasSum_holomorphicTaylorCoeff_zero_of_isCompleteReinhardt
        (isOpen_polydisc d) (isCompleteReinhardt_polydisc d) hφ
        (mem_polydisc.mpr fun j ↦ hw j a)).congr_fun fun α ↦ mul_comm _ _
  let L : (Fin n → ℂ) →L[ℂ] (H →L[ℂ] H) := LinearMap.toContinuousLinearMap
    { toFun := fun u ↦ S.toContinuousLinearMap ∘L diagOp u ∘L S.symm.toContinuousLinearMap
      map_add' := fun u v ↦ by
        ext x; simp only [comp_apply, add_apply]; rw [← map_add]; congr 1; ext i; simp [add_mul]
      map_smul' := fun c u ↦ by
        ext x; simp only [comp_apply, smul_apply, RingHom.id_apply]; rw [← map_smul]; congr 1
        ext i; simp [mul_assoc] }
  have hL : HasSum
      (fun α : Fin d → ℕ ↦ Complex.holomorphicTaylorCoeff φ 0 α • opMonomial
        (fun j ↦ S.toContinuousLinearMap ∘L diagOp (w j) ∘L S.symm.toContinuousLinearMap) α)
      (S.toContinuousLinearMap ∘L diagOp (fun a ↦ φ (fun j ↦ w j a)) ∘L
        S.symm.toContinuousLinearMap) :=
    (L.hasSum hpi).congr_fun fun α ↦ by
      rw [opMonomial_conj_diagOp]; ext x
      change Complex.holomorphicTaylorCoeff φ 0 α •
          S (diagOp (fun a ↦ ∏ j, w j a ^ α j) (S.symm x)) =
        S (diagOp (fun a ↦ Complex.holomorphicTaylorCoeff φ 0 α * ∏ j, w j a ^ α j) (S.symm x))
      rw [← map_smul]; congr 1; ext a; simp [diagOp_apply, mul_assoc]
  exact hL.tsum_eq

/-- A function `φ : (Fin d → ℂ) → ℂ` belongs to the **Schur--Agler class** `IsSchurAgler.{u}` on
`polydisc d` if `φ` is complex differentiable on `polydisc d` and `‖polydiscCalc φ (r • T)‖ ≤ 1`
for every complex Hilbert space `H : Type u`, every commuting tuple of contractions `T` on `H`,
and every `r ∈ [0, 1)`. -/
def IsSchurAgler {d : ℕ} (φ : (Fin d → ℂ) → ℂ) : Prop :=
  DifferentiableOn ℂ φ (polydisc d) ∧
    ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (T : Fin d → (H →L[ℂ] H)),
      (∀ j, ‖T j‖ ≤ 1) → (∀ i j, T i ∘L T j = T j ∘L T i) →
      ∀ r ∈ Set.Ico (0 : ℝ) 1, ‖polydiscCalc φ (fun j ↦ (r : ℂ) • T j)‖ ≤ 1

/-- Definitional characterization of `OperatorDilation.IsSchurAgler`. -/
theorem isSchurAgler_def (φ : (Fin d → ℂ) → ℂ) :
    IsSchurAgler.{u} φ ↔ DifferentiableOn ℂ φ (polydisc d) ∧
      ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        (T : Fin d → (H →L[ℂ] H)), (∀ j, ‖T j‖ ≤ 1) → (∀ i j, T i ∘L T j = T j ∘L T i) →
        ∀ r ∈ Set.Ico (0 : ℝ) 1, ‖polydiscCalc φ (fun j ↦ (r : ℂ) • T j)‖ ≤ 1 := Iff.rfl

@[simp, grind =]
theorem isSchurAgler_iff :
    IsSchurAgler.{u} φ ↔ DifferentiableOn ℂ φ (polydisc d) ∧
      ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        (T : Fin d → (H →L[ℂ] H)), (∀ j, ‖T j‖ ≤ 1) → (∀ i j, T i ∘L T j = T j ∘L T i) →
        ∀ r ∈ Set.Ico (0 : ℝ) 1, ‖polydiscCalc φ (fun j ↦ (r : ℂ) • T j)‖ ≤ 1 := Iff.rfl

/-- Every Schur--Agler function is complex differentiable on `polydisc d`. -/
theorem IsSchurAgler.differentiableOn (hφ : IsSchurAgler.{u} φ) :
    DifferentiableOn ℂ φ (polydisc d) := hφ.1

/-- For `φ` in `IsSchurAgler.{u}` and commuting strict contractions `T` on `H : Type u`,
`‖polydiscCalc φ T‖ ≤ 1`. -/
theorem IsSchurAgler.norm_polydiscCalc_strict_le_one (hφ : IsSchurAgler.{u} φ) {H : Type u}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {T : Fin d → (H →L[ℂ] H)}
    (hT : ∀ j, ‖T j‖ < 1) (hcomm : ∀ i j, T i ∘L T j = T j ∘L T i) :
    ‖polydiscCalc φ T‖ ≤ 1 := by
  by_cases hd : d = 0
  · subst hd
    have h0 := hφ.2 H 0 (fun _ ↦ by simp) (fun _ _ ↦ rfl) 0 ⟨le_rfl, zero_lt_one⟩
    rwa [show (fun j : Fin 0 ↦ ((0 : ℝ) : ℂ) • (0 : Fin 0 → H →L[ℂ] H) j) = T from
      Subsingleton.elim _ _] at h0
  let ρ : ℝ := Finset.univ.sup' ⟨⟨0, Nat.pos_of_ne_zero hd⟩, Finset.mem_univ _⟩ fun j ↦ ‖T j‖
  have hρ0 : 0 ≤ ρ := (norm_nonneg _).trans
    (Finset.le_sup' (fun j ↦ ‖T j‖) (Finset.mem_univ ⟨0, Nat.pos_of_ne_zero hd⟩))
  have hρ1 : ρ < 1 := (Finset.sup'_lt_iff _).mpr fun j _ ↦ hT j
  have hTρ : ∀ j, ‖T j‖ ≤ ρ := fun j ↦ Finset.le_sup' (fun i ↦ ‖T i‖) (Finset.mem_univ j)
  rcases eq_or_lt_of_le hρ0 with h0 | hpos
  · have hTz : (fun j : Fin d ↦ ((0 : ℝ) : ℂ) • (0 : Fin d → H →L[ℂ] H) j) = T :=
      funext fun j ↦ by simp [norm_le_zero_iff.mp (h0 ▸ hTρ j)]
    exact hTz ▸ hφ.2 H 0 (fun _ ↦ by simp) (fun _ _ ↦ rfl) 0 ⟨le_rfl, zero_lt_one⟩
  · let T' : Fin d → (H →L[ℂ] H) := fun j ↦ ((ρ⁻¹ : ℝ) : ℂ) • T j
    have heq : (fun j ↦ (ρ : ℂ) • T' j) = T := funext fun j ↦ by
      dsimp only [T']
      rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hpos.ne', Complex.ofReal_one, one_smul]
    simpa only [heq] using hφ.2 H T' (fun j ↦ by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le)]
      exact (mul_le_mul_of_nonneg_left (hTρ j) (inv_nonneg.mpr hpos.le)).trans_eq
        (inv_mul_cancel₀ hpos.ne')) (fun i j ↦ by simp [T', hcomm i j]) ρ ⟨hpos.le, hρ1⟩

/-- Every Schur--Agler function belongs to the Schur class `IsSchurOn (polydisc d)`. -/
theorem IsSchurAgler.isSchurOn_polydisc (hφ : IsSchurAgler.{u} φ) :
    IsSchurOn (polydisc d) φ := by
  refine ⟨hφ.1, fun z hz ↦ ?_⟩
  let H : Type u := lp (fun _ : PUnit.{u + 1} ↦ ℂ) 2
  let e₀ : H := lp.single 2 PUnit.unit (1 : ℂ)
  have he₀ : ‖e₀‖ = 1 := by
    rw [lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2)]; simp
  let T : Fin d → (H →L[ℂ] H) := fun j ↦ z j • (1 : H →L[ℂ] H)
  have hr_bd : ∀ r ∈ Set.Ico (0 : ℝ) 1, ‖φ (fun j ↦ (r : ℂ) * z j)‖ ≤ 1 := fun r hr ↦ by
    have hrz : (fun j ↦ (r : ℂ) * z j) ∈ polydisc d := mem_polydisc.mpr fun j ↦ by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) hr.2.le).trans_lt (mem_polydisc.mp hz j)
    have hcalc : polydiscCalc φ (fun j ↦ (r : ℂ) • T j) =
        φ (fun j ↦ (r : ℂ) * z j) • (1 : H →L[ℂ] H) := by
      have hfun : (fun j ↦ (r : ℂ) • T j) = fun j ↦ ((r : ℂ) * z j) • (1 : H →L[ℂ] H) :=
        funext fun j ↦ smul_smul _ _ _
      exact hfun ▸ polydiscCalc_smul_one hφ.1 hrz
    have h1 := (polydiscCalc φ (fun j ↦ (r : ℂ) • T j)).le_opNorm e₀
    have h2 := hφ.2 H T (fun j ↦ opNorm_le_bound _ zero_le_one fun x ↦ by
      rw [one_mul]; change ‖z j • x‖ ≤ ‖x‖; rw [norm_smul]
      exact mul_le_of_le_one_left (norm_nonneg x) (mem_polydisc.mp hz j).le)
      (fun i j ↦ by ext x; simp [T, smul_smul, mul_comm]) r hr
    have h1' : ‖φ (fun j ↦ (r : ℂ) * z j)‖ = ‖(polydiscCalc φ (fun j ↦ (r : ℂ) • T j)) e₀‖ := by
      rw [hcalc]; change _ = ‖φ (fun j ↦ (r : ℂ) * z j) • e₀‖; rw [norm_smul, he₀, mul_one]
    rw [he₀, mul_one] at h1; exact h1'.symm ▸ h1.trans h2
  have hcont : ContinuousAt φ z := hφ.1.continuousOn.continuousAt ((isOpen_polydisc d).mem_nhds hz)
  have hpath : Continuous (fun r : ℝ ↦ fun j : Fin d ↦ (r : ℂ) * z j) :=
    continuous_pi fun j ↦ Complex.continuous_ofReal.mul continuous_const
  have htend : Tendsto (fun r : ℝ ↦ φ (fun j ↦ (r : ℂ) * z j)) (𝓝[<] 1) (𝓝 (φ z)) := by
    have hz1 : (fun j ↦ ((1 : ℝ) : ℂ) * z j) = z := by ext j; simp
    have hc : ContinuousAt (fun r : ℝ ↦ φ (fun j ↦ (r : ℂ) * z j)) 1 :=
      ContinuousAt.comp (hz1.symm ▸ hcont) hpath.continuousAt
    exact (hz1 ▸ hc.tendsto).mono_left nhdsWithin_le_nhds
  exact le_of_tendsto htend.norm (mem_of_superset (Ico_mem_nhdsLT zero_lt_one) hr_bd)

/-- The **distinguished boundary torus** `𝕋^d = {ζ : Fin d → ℂ | ∀ j, ‖ζ j‖ = 1}` of
`polydisc d`. -/
def distinguishedTorus (d : ℕ) : Set (Fin d → ℂ) := {ζ | ∀ j, ‖ζ j‖ = 1}

/-- Definitional formula for `OperatorDilation.distinguishedTorus`. -/
theorem distinguishedTorus_def (d : ℕ) :
    distinguishedTorus d = {ζ : Fin d → ℂ | ∀ j, ‖ζ j‖ = 1} := rfl

@[simp, grind =]
theorem mem_distinguishedTorus {ζ : Fin d → ℂ} :
    ζ ∈ distinguishedTorus d ↔ ∀ j, ‖ζ j‖ = 1 := Iff.rfl

/-- Pushforward measure on `Fin d → ℂ` of restricted Lebesgue measure on `[0, 2π]^d` under
`torusMap 0 1`, supported on `distinguishedTorus d`. -/
def torusMeasure (d : ℕ) : Measure (Fin d → ℂ) :=
  Measure.map (torusMap 0 1) (volume.restrict (Set.Icc (0 : Fin d → ℝ) (fun _ ↦ 2 * Real.pi)))

/-- Definitional formula for `OperatorDilation.torusMeasure`. -/
theorem torusMeasure_def (d : ℕ) :
    torusMeasure d =
      Measure.map (torusMap 0 1)
        (volume.restrict (Set.Icc (0 : Fin d → ℝ) (fun _ ↦ 2 * Real.pi))) := rfl

/-- Almost every point with respect to `torusMeasure d` belongs to `distinguishedTorus d`. -/
theorem ae_mem_distinguishedTorus (d : ℕ) :
    ∀ᵐ ζ ∂torusMeasure d, ζ ∈ distinguishedTorus d := by
  have hclosed : IsClosed (distinguishedTorus d) := by
    rw [show distinguishedTorus d = ⋂ j : Fin d, {ζ : Fin d → ℂ | ‖ζ j‖ = 1} by ext; simp]
    exact isClosed_iInter fun j ↦
      isClosed_eq (continuous_norm.comp (continuous_apply j)) continuous_const
  rw [ae_iff, torusMeasure_def]
  change (Measure.map (torusMap 0 1)
    (volume.restrict (Set.Icc (0 : Fin d → ℝ) (fun _ ↦ 2 * Real.pi))))
    (distinguishedTorus d)ᶜ = 0
  rw [Measure.map_apply (TauCeti.continuous_torusMap 0 1).measurable hclosed.measurableSet.compl]
  have hemp : torusMap 0 1 ⁻¹' (distinguishedTorus d)ᶜ = ∅ := by
    ext θ; simp only [mem_preimage, mem_compl_iff, mem_distinguishedTorus, mem_empty_iff_false,
      iff_false, not_not]
    exact fun j ↦ by
      simpa using TauCeti.norm_torusMap_apply_sub_center (c := 0) (R := 1) θ j zero_le_one
  simp [hemp]

/-- A function `φ : (Fin d → ℂ) → ℂ` is **inner** on `polydisc d` if `IsSchurOn (polydisc d) φ` and
for `torusMeasure d`-almost every `ζ`, the radial limit `lim_{r → 1⁻} φ(r • ζ)` exists and has
modulus `1`. -/
def IsPolydiscInner {d : ℕ} (φ : (Fin d → ℂ) → ℂ) : Prop :=
  IsSchurOn (polydisc d) φ ∧
    ∀ᵐ ζ ∂torusMeasure d, ∃ ω : ℂ, ‖ω‖ = 1 ∧
      Tendsto (fun r : ℝ ↦ φ ((r : ℂ) • ζ)) (𝓝[<] 1) (𝓝 ω)

/-- Definitional characterization of `OperatorDilation.IsPolydiscInner`. -/
theorem isPolydiscInner_def (φ : (Fin d → ℂ) → ℂ) :
    IsPolydiscInner φ ↔ IsSchurOn (polydisc d) φ ∧
      ∀ᵐ ζ ∂torusMeasure d, ∃ ω : ℂ, ‖ω‖ = 1 ∧
        Tendsto (fun r : ℝ ↦ φ ((r : ℂ) • ζ)) (𝓝[<] 1) (𝓝 ω) := Iff.rfl

@[simp, grind =]
theorem isPolydiscInner_iff :
    IsPolydiscInner φ ↔ IsSchurOn (polydisc d) φ ∧
      ∀ᵐ ζ ∂torusMeasure d, ∃ ω : ℂ, ‖ω‖ = 1 ∧
        Tendsto (fun r : ℝ ↦ φ ((r : ℂ) • ζ)) (𝓝[<] 1) (𝓝 ω) := Iff.rfl

/-- Every polydisc inner function belongs to the Schur class on `polydisc d`. -/
theorem IsPolydiscInner.isSchurOn (hφ : IsPolydiscInner φ) : IsSchurOn (polydisc d) φ := hφ.1

/-- An operator-valued map `I : (Fin d → ℂ) → (M →L[ℂ] M)` is **operator-inner** on `polydisc d`
if `I` is complex differentiable and contractive on `polydisc d`, and for `torusMeasure d`-almost
every `ζ` its strong radial limit as `r → 1⁻` is an isometry on `M`. -/
def IsOperatorInner {d : ℕ} {M : Type*} [NormedAddCommGroup M] [NormedSpace ℂ M]
    (I : (Fin d → ℂ) → (M →L[ℂ] M)) : Prop :=
  DifferentiableOn ℂ I (polydisc d) ∧ (∀ z ∈ polydisc d, ‖I z‖ ≤ 1) ∧
    ∀ᵐ ζ ∂torusMeasure d, ∃ L : M →L[ℂ] M, Isometry L ∧
      ∀ x : M, Tendsto (fun r : ℝ ↦ I ((r : ℂ) • ζ) x) (𝓝[<] 1) (𝓝 (L x))

/-- Definitional characterization of `OperatorDilation.IsOperatorInner`. -/
theorem isOperatorInner_def {M : Type*} [NormedAddCommGroup M] [NormedSpace ℂ M]
    (I : (Fin d → ℂ) → (M →L[ℂ] M)) :
    IsOperatorInner I ↔ DifferentiableOn ℂ I (polydisc d) ∧ (∀ z ∈ polydisc d, ‖I z‖ ≤ 1) ∧
      ∀ᵐ ζ ∂torusMeasure d, ∃ L : M →L[ℂ] M, Isometry L ∧
        ∀ x : M, Tendsto (fun r : ℝ ↦ I ((r : ℂ) • ζ) x) (𝓝[<] 1) (𝓝 (L x)) := Iff.rfl

@[simp, grind =]
theorem isOperatorInner_iff {M : Type*} [NormedAddCommGroup M] [NormedSpace ℂ M]
    {I : (Fin d → ℂ) → (M →L[ℂ] M)} :
    IsOperatorInner I ↔ DifferentiableOn ℂ I (polydisc d) ∧ (∀ z ∈ polydisc d, ‖I z‖ ≤ 1) ∧
      ∀ᵐ ζ ∂torusMeasure d, ∃ L : M →L[ℂ] M, Isometry L ∧
        ∀ x : M, Tendsto (fun r : ℝ ↦ I ((r : ℂ) • ζ) x) (𝓝[<] 1) (𝓝 (L x)) := Iff.rfl

end SchurAndCalculus

/-! ### Section 2: Orthogonal Decompositions, Agler Decompositions, and Colligations -/

section ModelsAndColligations

/-- Linear pencil `Z_T(z) = ∑ j : Fin d, z j • T j` associated with an operator tuple `T`. -/
def aglerTupleOp {d : ℕ} {M : Type*} [NormedAddCommGroup M] [NormedSpace ℂ M]
    (T : Fin d → (M →L[ℂ] M)) (z : Fin d → ℂ) : M →L[ℂ] M :=
  ∑ j : Fin d, z j • T j

section TupleAPI

variable {d : ℕ} {M : Type*} [NormedAddCommGroup M] [NormedSpace ℂ M] (T : Fin d → (M →L[ℂ] M))

/-- Definitional formula for `OperatorDilation.aglerTupleOp`. -/
theorem aglerTupleOp_def (z : Fin d → ℂ) : aglerTupleOp T z = ∑ j : Fin d, z j • T j := rfl

@[simp, grind =]
theorem aglerTupleOp_apply (z : Fin d → ℂ) (x : M) :
    aglerTupleOp T z x = ∑ j : Fin d, z j • T j x := by simp [aglerTupleOp_def]

@[simp]
theorem aglerTupleOp_zero : aglerTupleOp T 0 = 0 := by simp [aglerTupleOp_def]

/-- `aglerTupleOp T` is additive in `z`. -/
theorem aglerTupleOp_add (z w : Fin d → ℂ) :
    aglerTupleOp T (z + w) = aglerTupleOp T z + aglerTupleOp T w := by
  simp [aglerTupleOp_def, add_smul, Finset.sum_add_distrib]

/-- `aglerTupleOp T` is `ℂ`-homogeneous in `z`. -/
theorem aglerTupleOp_smul (c : ℂ) (z : Fin d → ℂ) :
    aglerTupleOp T (c • z) = c • aglerTupleOp T z := by
  simp [aglerTupleOp_def, smul_smul, Finset.smul_sum]

/-- Evaluating `aglerTupleOp T` at the constant-one tuple `(1, ..., 1)` sums `T`. -/
theorem aglerTupleOp_one : aglerTupleOp T 1 = ∑ j : Fin d, T j := by simp [aglerTupleOp_def]

private def aglerTupleOpCLM : (Fin d → ℂ) →L[ℂ] (M →L[ℂ] M) :=
  LinearMap.toContinuousLinearMap
    { toFun := aglerTupleOp T, map_add' := aglerTupleOp_add T, map_smul' := aglerTupleOp_smul T }

end TupleAPI

/-- An **orthogonal decomposition** of a complex Hilbert space `L` into `d` pairwise orthogonal
projections summing to the identity operator. -/
@[ext]
structure OrthogonalDecomp (d : ℕ) (L : Type*) [NormedAddCommGroup L]
    [InnerProductSpace ℂ L] [CompleteSpace L] where
  /-- Coordinate orthogonal projections `P_0, ..., P_{d-1}` on `L`. -/
  P : Fin d → (L →L[ℂ] L)
  /-- Each `P j` is self-adjoint (`star (P j) = P j`). -/
  isSelfAdjoint : ∀ j, IsSelfAdjoint (P j)
  /-- Each `P j` is idempotent (`P j ∘L P j = P j`). -/
  idem : ∀ j, P j ∘L P j = P j
  /-- Distinct coordinate projections have zero product. -/
  orthog : ∀ i j, i ≠ j → P i ∘L P j = 0
  /-- The coordinate projections sum to `1`. -/
  sum_eq_one : ∑ j, P j = 1

section OrthogonalDecompAPI

variable {d : ℕ} {L : Type*} [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]

/-- Each coordinate projection of an `OrthogonalDecomp` equals its Hilbert-space adjoint. -/
@[simp]
theorem OrthogonalDecomp.adjoint_eq (od : OrthogonalDecomp d L) (j : Fin d) :
    (od.P j)† = od.P j := od.isSelfAdjoint j

/-- Adjoint of `aglerTupleOp od.P z` for an `OrthogonalDecomp`. -/
theorem OrthogonalDecomp.adjoint_aglerTupleOp (od : OrthogonalDecomp d L) (z : Fin d → ℂ) :
    (aglerTupleOp od.P z)† = aglerTupleOp od.P (star z) := by
  rw [aglerTupleOp_def, aglerTupleOp_def, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [ContinuousLinearMap.adjoint.map_smulₛₗ, od.adjoint_eq]; rfl

/-- Product `(aglerTupleOp od.P μ)† ∘L aglerTupleOp od.P z` for an `OrthogonalDecomp`. -/
theorem OrthogonalDecomp.adjoint_aglerTupleOp_comp (od : OrthogonalDecomp d L) (μ z : Fin d → ℂ) :
    (aglerTupleOp od.P μ)† ∘L aglerTupleOp od.P z =
      ∑ j : Fin d, (star (μ j) * z j) • od.P j := by
  rw [od.adjoint_aglerTupleOp, aglerTupleOp_def, aglerTupleOp_def]
  ext x
  simp only [comp_apply, sum_apply, smul_apply, map_sum, map_smul, Pi.star_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single i]
  · have hi := congrArg (· x) (od.idem i)
    change od.P i (od.P i x) = od.P i x at hi
    rw [hi, smul_smul, mul_comm]
  · intro j _ hji
    have h0 := congrArg (· x) (od.orthog j i hji)
    change od.P j (od.P i x) = 0 at h0; rw [h0, smul_zero]
  · intro hi; exact absurd (Finset.mem_univ i) hi

private lemma OrthogonalDecomp.inner_proj_eq (od : OrthogonalDecomp d L) (j : Fin d) (x y : L) :
    ⟪od.P j x, y⟫_ℂ = ⟪od.P j x, od.P j y⟫_ℂ := by
  conv_lhs => rw [← congrArg (· x) (od.idem j)]
  change ⟪od.P j (od.P j x), y⟫_ℂ = _
  rw [← ContinuousLinearMap.adjoint_inner_right, od.adjoint_eq]

/-- Expansion of `⟪x, (1 - (aglerTupleOp od.P μ)† ∘L aglerTupleOp od.P z) y⟫_ℂ` along `od.P`. -/
theorem OrthogonalDecomp.inner_one_sub_aglerTupleOp (od : OrthogonalDecomp d L)
    (μ z : Fin d → ℂ) (x y : L) :
    ⟪x, (1 - (aglerTupleOp od.P μ)† ∘L aglerTupleOp od.P z) y⟫_ℂ =
      ∑ j : Fin d, (1 - star (μ j) * z j) * ⟪od.P j x, od.P j y⟫_ℂ := by
  have hdiff : (1 : L →L[ℂ] L) - (aglerTupleOp od.P μ)† ∘L aglerTupleOp od.P z =
      ∑ j : Fin d, (1 - star (μ j) * z j) • od.P j := by
    rw [od.adjoint_aglerTupleOp_comp, ← od.sum_eq_one, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [sub_smul, one_smul]
  rw [hdiff, sum_apply, inner_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [smul_apply, inner_smul_right, ← ContinuousLinearMap.adjoint_inner_left, od.adjoint_eq,
    od.inner_proj_eq]

/-- Orthogonal norm-square identity `‖x‖ ^ 2 = ∑ j, ‖od.P j x‖ ^ 2`. -/
theorem OrthogonalDecomp.norm_sq_eq_sum (od : OrthogonalDecomp d L) (x : L) :
    ‖x‖ ^ 2 = ∑ j : Fin d, ‖od.P j x‖ ^ 2 := by
  have h := congrArg Complex.re (od.inner_one_sub_aglerTupleOp 0 0 x x)
  simp only [aglerTupleOp_zero, map_zero, zero_comp, sub_zero, Pi.zero_apply, mul_zero,
    one_mul, re_sum] at h
  change (⟪x, x⟫_ℂ).re = ∑ i : Fin d, (⟪od.P i x, od.P i x⟫_ℂ).re at h
  rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) x]
  exact h.trans (Finset.sum_congr rfl fun j _ ↦
    (InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) (od.P j x)).symm)

/-- Exact norm-square formula `‖aglerTupleOp od.P z x‖ ^ 2 = ∑ j, ‖z j‖ ^ 2 * ‖od.P j x‖ ^ 2`. -/
theorem OrthogonalDecomp.norm_aglerTupleOp_apply_sq (od : OrthogonalDecomp d L)
    (z : Fin d → ℂ) (x : L) :
    ‖aglerTupleOp od.P z x‖ ^ 2 = ∑ j : Fin d, ‖z j‖ ^ 2 * ‖od.P j x‖ ^ 2 := by
  have h1 : ⟪aglerTupleOp od.P z x, aglerTupleOp od.P z x⟫_ℂ =
      ⟪x, ((aglerTupleOp od.P z)† ∘L aglerTupleOp od.P z) x⟫_ℂ := by
    rw [comp_apply, ContinuousLinearMap.adjoint_inner_right]
  rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ), RCLike.re_to_complex, h1,
    od.adjoint_aglerTupleOp_comp, sum_apply, inner_sum, re_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [smul_apply, inner_smul_right, ← ContinuousLinearMap.adjoint_inner_left, od.adjoint_eq,
    od.inner_proj_eq, show star (z j) * z j = ((‖z j‖ ^ 2 : ℝ) : ℂ) by
      simp [RCLike.star_def, RCLike.conj_mul], re_ofReal_mul]
  exact congrArg (‖z j‖ ^ 2 * ·) (InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) (od.P j x)).symm

/-- If `0 ≤ C` and `∀ j, ‖z j‖ ≤ C`, then `‖aglerTupleOp od.P z‖ ≤ C`. -/
theorem OrthogonalDecomp.norm_aglerTupleOp_le_of_forall (od : OrthogonalDecomp d L) {z : Fin d → ℂ}
    {C : ℝ} (hC : 0 ≤ C) (hz : ∀ j, ‖z j‖ ≤ C) : ‖aglerTupleOp od.P z‖ ≤ C :=
  opNorm_le_bound _ hC fun x ↦ (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _))).mp <| by
    rw [od.norm_aglerTupleOp_apply_sq, mul_pow, od.norm_sq_eq_sum, Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) (hz j) 2) (sq_nonneg _)

/-- Operator-norm bound `‖aglerTupleOp od.P z‖ ≤ ‖z‖` with respect to the `ℓ^∞` norm on
`Fin d → ℂ`. -/
theorem OrthogonalDecomp.norm_aglerTupleOp_le_norm (od : OrthogonalDecomp d L) (z : Fin d → ℂ) :
    ‖aglerTupleOp od.P z‖ ≤ ‖z‖ :=
  od.norm_aglerTupleOp_le_of_forall (norm_nonneg z) (norm_le_pi_norm z)

/-- For every `z ∈ polydisc d`, `aglerTupleOp od.P z` is a strict contraction (`‖Z(z)‖ < 1`). -/
theorem OrthogonalDecomp.norm_aglerTupleOp_lt_one (od : OrthogonalDecomp d L) {z : Fin d → ℂ}
    (hz : z ∈ polydisc d) : ‖aglerTupleOp od.P z‖ < 1 := by
  by_cases hd : d = 0
  · subst hd
    rw [show aglerTupleOp od.P z = 0 by simp [aglerTupleOp_def], norm_zero]; exact zero_lt_one
  let C : ℝ := Finset.univ.sup' ⟨⟨0, Nat.pos_of_ne_zero hd⟩, Finset.mem_univ _⟩ fun j ↦ ‖z j‖
  have hC0 : 0 ≤ C := (norm_nonneg _).trans
    (Finset.le_sup' (fun j ↦ ‖z j‖) (Finset.mem_univ ⟨0, Nat.pos_of_ne_zero hd⟩))
  exact (od.norm_aglerTupleOp_le_of_forall hC0 fun j ↦
    Finset.le_sup' (fun i ↦ ‖z i‖) (Finset.mem_univ j)).trans_lt
      ((Finset.sup'_lt_iff _).mpr fun j _ ↦ mem_polydisc.mp hz j)

/-- For `ζ ∈ distinguishedTorus d`, `aglerTupleOp od.P ζ` is a linear isometry on `L`. -/
theorem OrthogonalDecomp.isometry_aglerTupleOp_of_mem_distinguishedTorus (od : OrthogonalDecomp d L)
    {ζ : Fin d → ℂ} (hζ : ζ ∈ distinguishedTorus d) : Isometry (aglerTupleOp od.P ζ) :=
  AddMonoidHomClass.isometry_of_norm _ fun x ↦
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
      rw [od.norm_aglerTupleOp_apply_sq, od.norm_sq_eq_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [mem_distinguishedTorus.mp hζ j, one_pow, one_mul]

end OrthogonalDecompAPI

/-- Canonical coordinate `OrthogonalDecomp` on an `ℓ²`-direct sum `PiLp 2 H`. -/
def OrthogonalDecomp.piLp {d : ℕ} (H : Fin d → Type*) [∀ j, NormedAddCommGroup (H j)]
    [∀ j, InnerProductSpace ℂ (H j)] [∀ j, CompleteSpace (H j)] :
    OrthogonalDecomp d (PiLp 2 H) :=
  let P_fn : Fin d → (PiLp 2 H →L[ℂ] PiLp 2 H) := fun j ↦ LinearMap.mkContinuous
    { toFun := fun x ↦ WithLp.toLp 2 (Pi.single j (x j))
      map_add' := fun x y ↦ by ext i; simp [Pi.single_add]
      map_smul' := fun c x ↦ by ext i; simp [Pi.single_smul] }
    1 fun x ↦ by
      rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), PiLp.norm_sq_eq_of_L2,
        PiLp.norm_sq_eq_of_L2]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      by_cases hij : i = j
      · subst hij; simp
      · simp [Pi.single_eq_of_ne hij]
  { P := P_fn
    isSelfAdjoint := fun j ↦ by
      change (P_fn j)† = P_fn j
      refine ContinuousLinearMap.ext fun x ↦ ext_inner_right ℂ fun y ↦ ?_
      rw [ContinuousLinearMap.adjoint_inner_left, PiLp.inner_apply, PiLp.inner_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change ⟪x i, Pi.single j (y j) i⟫_ℂ = ⟪Pi.single j (x j) i, y i⟫_ℂ
      by_cases hij : i = j
      · subst hij; simp
      · simp [Pi.single_eq_of_ne hij]
    idem := fun j ↦ by
      ext x i
      change Pi.single j (Pi.single j (x j) j) i = Pi.single j (x j) i
      rw [Pi.single_eq_same]
    orthog := fun i j hij ↦ by
      ext x k
      change Pi.single i (Pi.single j (x j) i) k = 0
      rw [Pi.single_eq_of_ne hij, Pi.single_zero, Pi.zero_apply]
    sum_eq_one := by
      refine ContinuousLinearMap.ext fun x ↦ WithLp.ofLp_injective 2 <| funext fun i ↦ ?_
      have hsum : ∀ s : Finset (Fin d), (∑ j ∈ s, P_fn j x) i = ∑ j ∈ s, Pi.single j (x j) i :=
        fun s ↦ by
          induction s using Finset.cons_induction with
          | empty => simp
          | cons a s ha ih =>
            rw [Finset.sum_cons, Finset.sum_cons, PiLp.add_apply, ih]; rfl
      rw [sum_apply, hsum Finset.univ, Finset.sum_eq_single i
        (fun j _ hij ↦ Pi.single_eq_of_ne hij.symm _) (fun h ↦ absurd (Finset.mem_univ i) h),
        Pi.single_eq_same]; rfl }

@[simp, grind =]
theorem OrthogonalDecomp.piLp_P_apply {d : ℕ} {H : Fin d → Type*}
    [∀ j, NormedAddCommGroup (H j)] [∀ j, InnerProductSpace ℂ (H j)] [∀ j, CompleteSpace (H j)]
    (j : Fin d) (x : PiLp 2 H) (i : Fin d) :
    (OrthogonalDecomp.piLp H).P j x i = Pi.single j (x j) i := rfl

/-- An **Agler decomposition** (Agler model) of `φ : (Fin d → ℂ) → ℂ` on a complex Hilbert space
`L`, consisting of an `OrthogonalDecomp d L` and a holomorphic map `v : 𝔻^d → L` factoring
`1 - star (φ μ) * φ z` on `polydisc d × polydisc d`. -/
structure PolydiscAglerDecomp {d : ℕ} (φ : (Fin d → ℂ) → ℂ) (L : Type u)
    [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L] where
  /-- Coordinate orthogonal projections on `L`. -/
  decomp : OrthogonalDecomp d L
  /-- Holomorphic vector-valued map `v : (Fin d → ℂ) → L` on `polydisc d`. -/
  v : (Fin d → ℂ) → L
  /-- `v` is complex differentiable on `polydisc d`. -/
  differentiableOn_v : DifferentiableOn ℂ v (polydisc d)
  /-- Two-point Agler kernel identity on `polydisc d × polydisc d` (with `⟪·, ·⟫_ℂ`
  conjugate-linear in its first argument and linear in its second). -/
  model_eq : ∀ μ ∈ polydisc d, ∀ z ∈ polydisc d,
    1 - star (φ μ) * φ z =
      ⟪v μ, (1 - (aglerTupleOp decomp.P μ)† ∘L aglerTupleOp decomp.P z) (v z)⟫_ℂ

section PolydiscAglerDecompAPI

variable {d : ℕ} {φ : (Fin d → ℂ) → ℂ} {L : Type u}
variable [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]

/-- Coordinatewise Agler kernel sum for a `PolydiscAglerDecomp`. -/
theorem PolydiscAglerDecomp.kernel_sum_eq (m : PolydiscAglerDecomp φ L) {μ z : Fin d → ℂ}
    (hμ : μ ∈ polydisc d) (hz : z ∈ polydisc d) :
    1 - star (φ μ) * φ z =
      ∑ j : Fin d, (1 - star (μ j) * z j) * ⟪m.decomp.P j (m.v μ), m.decomp.P j (m.v z)⟫_ℂ :=
  (m.model_eq μ hμ z hz).trans (m.decomp.inner_one_sub_aglerTupleOp μ z (m.v μ) (m.v z))

/-- Diagonal identity `1 - ‖φ z‖ ^ 2 = ∑ j, (1 - ‖z j‖ ^ 2) * ‖m.decomp.P j (m.v z)‖ ^ 2` for
`z ∈ polydisc d`. -/
theorem PolydiscAglerDecomp.diag_eq (m : PolydiscAglerDecomp φ L) {z : Fin d → ℂ}
    (hz : z ∈ polydisc d) :
    1 - ‖φ z‖ ^ 2 = ∑ j : Fin d, (1 - ‖z j‖ ^ 2) * ‖m.decomp.P j (m.v z)‖ ^ 2 := by
  have h := congrArg Complex.re (m.kernel_sum_eq hz hz)
  have hnorm : ∀ c : ℂ, (1 - star c * c).re = 1 - ‖c‖ ^ 2 := fun c ↦ by
    have hc : star c * c = ((‖c‖ ^ 2 : ℝ) : ℂ) := by simp [RCLike.star_def, RCLike.conj_mul]
    rw [hc, sub_re, one_re, ofReal_re]
  rw [hnorm (φ z), re_sum] at h
  refine h.trans (Finset.sum_congr rfl fun j _ ↦ ?_)
  have hj : (1 : ℂ) - star (z j) * z j = ((1 - ‖z j‖ ^ 2 : ℝ) : ℂ) := by
    simp [RCLike.star_def, RCLike.conj_mul]
  rw [hj, re_ofReal_mul]
  exact congrArg ((1 - ‖z j‖ ^ 2) * ·)
    (InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) (m.decomp.P j (m.v z))).symm

/-- Single-coordinate energy bound `(1 - ‖z j‖ ^ 2) * ‖P j (v z)‖ ^ 2 ≤ 1 - ‖φ z‖ ^ 2` on
`polydisc d`. -/
theorem PolydiscAglerDecomp.norm_proj_sq_le (m : PolydiscAglerDecomp φ L) {z : Fin d → ℂ}
    (hz : z ∈ polydisc d) (j : Fin d) :
    (1 - ‖z j‖ ^ 2) * ‖m.decomp.P j (m.v z)‖ ^ 2 ≤ 1 - ‖φ z‖ ^ 2 := by
  rw [m.diag_eq hz]
  exact Finset.single_le_sum
    (f := fun i : Fin d ↦ (1 - ‖z i‖ ^ 2) * ‖m.decomp.P i (m.v z)‖ ^ 2)
    (fun i _ ↦ mul_nonneg (by
      have hi : ‖z i‖ ^ 2 ≤ 1 := sq_le_one_iff₀ (norm_nonneg _) |>.mpr (mem_polydisc.mp hz i).le
      linarith) (sq_nonneg _))
    (Finset.mem_univ j)

/-- Every function admitting a `PolydiscAglerDecomp` belongs to `IsSchurOn (polydisc d)`. -/
theorem PolydiscAglerDecomp.isSchurOn (m : PolydiscAglerDecomp φ L) :
    IsSchurOn (polydisc d) φ := by
  have hle : ∀ z ∈ polydisc d, ‖φ z‖ ≤ 1 := fun z hz ↦ by
    have h := m.diag_eq hz
    have hnn : 0 ≤ ∑ j : Fin d, (1 - ‖z j‖ ^ 2) * ‖m.decomp.P j (m.v z)‖ ^ 2 :=
      Finset.sum_nonneg fun j _ ↦ mul_nonneg (by
        have hj : ‖z j‖ ^ 2 ≤ 1 := sq_le_one_iff₀ (norm_nonneg _) |>.mpr (mem_polydisc.mp hz j).le
        linarith) (sq_nonneg _)
    exact (sq_le_one_iff₀ (norm_nonneg _)).mp (by linarith)
  refine ⟨?_, hle⟩
  by_cases hzero : ∀ μ ∈ polydisc d, φ μ = 0
  · exact (differentiableOn_const (0 : ℂ)).congr fun z hz ↦ hzero z hz
  · push Not at hzero
    obtain ⟨μ₀, hμ₀, hne⟩ := hzero
    have hstar : star (φ μ₀) ≠ 0 := star_ne_zero.mpr hne
    let A : L →L[ℂ] L := (aglerTupleOp m.decomp.P μ₀)†
    have hZ : DifferentiableOn ℂ
        (fun z : Fin d → ℂ ↦ (1 : L →L[ℂ] L) - A ∘L aglerTupleOpCLM m.decomp.P z) (polydisc d) :=
      ((differentiable_const _).sub
        ((ContinuousLinearMap.compL ℂ L L L A).differentiable.comp
          (aglerTupleOpCLM m.decomp.P).differentiable)).differentiableOn
    have hv' : DifferentiableOn ℂ
        (fun z : Fin d → ℂ ↦ (star (φ μ₀))⁻¹ *
          (1 - innerSL ℂ (m.v μ₀) ((1 - A ∘L aglerTupleOpCLM m.decomp.P z) (m.v z))))
        (polydisc d) :=
      ((differentiableOn_const (1 : ℂ)).sub
        ((innerSL ℂ (m.v μ₀)).differentiable.comp_differentiableOn
          (hZ.clm_apply m.differentiableOn_v))).const_mul _
    refine hv'.congr fun z hz ↦ ?_
    have hid : 1 - star (φ μ₀) * φ z =
        ⟪m.v μ₀, (1 - A ∘L aglerTupleOpCLM m.decomp.P z) (m.v z)⟫_ℂ := m.model_eq μ₀ hμ₀ z hz
    dsimp only [innerSL_apply_apply]; rw [← hid]; field_simp [hstar]; ring

end PolydiscAglerDecompAPI

private lemma withLp_fst_norm_le {A B : Type*} [NormedAddCommGroup A] [NormedAddCommGroup B]
    (p : WithLp 2 (A × B)) : ‖p.fst‖ ≤ ‖p‖ :=
  (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    have h := WithLp.prod_norm_sq_eq_of_L2 p; linarith [sq_nonneg ‖p.snd‖]

private lemma withLp_snd_norm_le {A B : Type*} [NormedAddCommGroup A] [NormedAddCommGroup B]
    (p : WithLp 2 (A × B)) : ‖p.snd‖ ≤ ‖p‖ :=
  (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    have h := WithLp.prod_norm_sq_eq_of_L2 p; linarith [sq_nonneg ‖p.fst‖]

private lemma withLp_toLp_norm_le_add {A B : Type*} [NormedAddCommGroup A] [NormedAddCommGroup B]
    (a : A) (b : B) : ‖WithLp.toLp 2 (a, b)‖ ≤ ‖a‖ + ‖b‖ :=
  (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp <| by
    have h := WithLp.prod_norm_sq_eq_of_L2 (WithLp.toLp 2 (a, b))
    change ‖WithLp.toLp 2 (a, b)‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 at h
    rw [h, add_sq]; linarith [mul_nonneg (norm_nonneg a) (norm_nonneg b)]

/-- Block **colligation operator** `(c, x) ↦ (a * c + ⟪β, x⟫_ℂ, c • γ + D x)` on
`WithLp 2 (ℂ × L)`. -/
def colligationCLM {L : Type*} [NormedAddCommGroup L] [InnerProductSpace ℂ L]
    (a : ℂ) (β γ : L) (D : L →L[ℂ] L) :
    WithLp 2 (ℂ × L) →L[ℂ] WithLp 2 (ℂ × L) :=
  LinearMap.mkContinuous
    { toFun := fun p ↦ WithLp.toLp 2 (a * p.fst + ⟪β, p.snd⟫_ℂ, p.fst • γ + D p.snd)
      map_add' := fun p q ↦ WithLp.ofLp_injective 2 <| Prod.ext
        (by dsimp; rw [mul_add, inner_add_right]; abel)
        (by dsimp; rw [add_smul, map_add]; abel)
      map_smul' := fun r p ↦ WithLp.ofLp_injective 2 <| Prod.ext
        (by dsimp; rw [inner_smul_right]; ring)
        (by dsimp; rw [smul_add, smul_smul, map_smul]) }
    (‖a‖ + ‖β‖ + ‖γ‖ + ‖D‖) fun p ↦ by
      have hp1 := withLp_fst_norm_le p
      have hp2 := withLp_snd_norm_le p
      refine (withLp_toLp_norm_le_add _ _).trans ?_
      have hu : ‖a * p.fst + ⟪β, p.snd⟫_ℂ‖ ≤ ‖a‖ * ‖p‖ + ‖β‖ * ‖p‖ :=
        (norm_add_le _ _).trans <| add_le_add
          ((norm_mul _ _).le.trans (mul_le_mul_of_nonneg_left hp1 (norm_nonneg _)))
          ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hp2 (norm_nonneg _)))
      have hw : ‖p.fst • γ + D p.snd‖ ≤ ‖γ‖ * ‖p‖ + ‖D‖ * ‖p‖ :=
        (norm_add_le _ _).trans <| add_le_add
          ((norm_smul _ _).le.trans
            ((mul_comm _ _).le.trans (mul_le_mul_of_nonneg_left hp1 (norm_nonneg _))))
          ((D.le_opNorm p.snd).trans (mul_le_mul_of_nonneg_left hp2 (norm_nonneg _)))
      linarith

/-- Evaluation formula for `OperatorDilation.colligationCLM`. -/
theorem colligationCLM_def {L : Type*} [NormedAddCommGroup L] [InnerProductSpace ℂ L]
    (a : ℂ) (β γ : L) (D : L →L[ℂ] L) (p : WithLp 2 (ℂ × L)) :
    colligationCLM a β γ D p =
      WithLp.toLp 2 (a * p.fst + ⟪β, p.snd⟫_ℂ, p.fst • γ + D p.snd) := rfl

@[simp, grind =]
theorem colligationCLM_apply_fst {L : Type*} [NormedAddCommGroup L] [InnerProductSpace ℂ L]
    (a : ℂ) (β γ : L) (D : L →L[ℂ] L) (p : WithLp 2 (ℂ × L)) :
    (colligationCLM a β γ D p).fst = a * p.fst + ⟪β, p.snd⟫_ℂ := rfl

@[simp, grind =]
theorem colligationCLM_apply_snd {L : Type*} [NormedAddCommGroup L] [InnerProductSpace ℂ L]
    (a : ℂ) (β γ : L) (D : L →L[ℂ] L) (p : WithLp 2 (ℂ × L)) :
    (colligationCLM a β γ D p).snd = p.fst • γ + D p.snd := rfl

private lemma exists_colligationCLM_eq {L : Type*} [NormedAddCommGroup L] [InnerProductSpace ℂ L]
    [CompleteSpace L] (V : WithLp 2 (ℂ × L) →L[ℂ] WithLp 2 (ℂ × L)) :
    ∃ (a : ℂ) (β γ : L) (D : L →L[ℂ] L), colligationCLM a β γ D = V := by
  let inl₂ : L →L[ℂ] WithLp 2 (ℂ × L) := LinearMap.mkContinuous
    { toFun := fun x ↦ WithLp.toLp 2 (0, x)
      map_add' := fun _ _ ↦ WithLp.ofLp_injective 2 (Prod.ext (add_zero 0).symm rfl)
      map_smul' := fun _ _ ↦ WithLp.ofLp_injective 2 (Prod.ext (smul_zero _).symm rfl) }
    1 fun x ↦ by
      rw [one_mul]
      exact (withLp_toLp_norm_le_add (0 : ℂ) x).trans_eq (by rw [norm_zero, zero_add])
  let fstL : WithLp 2 (ℂ × L) →L[ℂ] ℂ := LinearMap.mkContinuous
    { toFun := fun p ↦ p.fst, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    1 fun p ↦ by rw [one_mul]; exact withLp_fst_norm_le p
  let sndL : WithLp 2 (ℂ × L) →L[ℂ] L := LinearMap.mkContinuous
    { toFun := fun p ↦ p.snd, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    1 fun p ↦ by rw [one_mul]; exact withLp_snd_norm_le p
  let e₀ : WithLp 2 (ℂ × L) := WithLp.toLp 2 (1, 0)
  let β : L := (InnerProductSpace.toDual ℂ L).symm (fstL.comp (V.comp inl₂))
  refine ⟨(V e₀).fst, β, (V e₀).snd, sndL.comp (V.comp inl₂), ?_⟩
  ext p
  have hp : p = p.fst • e₀ + inl₂ p.snd := WithLp.ofLp_injective 2 <|
    Prod.ext (by change p.fst = p.fst * 1 + 0; ring)
      (by change p.snd = p.fst • (0 : L) + p.snd; simp)
  have hβ : ∀ x : L, ⟪β, x⟫_ℂ = (V (inl₂ x)).fst := fun x ↦ by
    change InnerProductSpace.toDual ℂ L β x = _; rw [LinearIsometryEquiv.apply_symm_apply]; rfl
  conv_rhs => rw [hp, map_add, map_smul]
  exact WithLp.ofLp_injective 2 <| Prod.ext
    (by change (V e₀).fst * p.fst + ⟪β, p.snd⟫_ℂ = p.fst * (V e₀).fst + (V (inl₂ p.snd)).fst
        rw [hβ, mul_comm]) rfl

/-- A **contractive colligation realization** of `model : PolydiscAglerDecomp φ L` on `L`. -/
structure PolydiscRealization {d : ℕ} {φ : (Fin d → ℂ) → ℂ} {L : Type u}
    [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
    (model : PolydiscAglerDecomp φ L) where
  /-- Feedthrough scalar `a ∈ ℂ`. -/
  a : ℂ
  /-- Output functional vector `β ∈ L`. -/
  β : L
  /-- Input state vector `γ ∈ L`. -/
  γ : L
  /-- State-feedback operator `D : L →L[ℂ] L`. -/
  D : L →L[ℂ] L
  /-- Contractivity of the block colligation on `WithLp 2 (ℂ × L)`. -/
  norm_colligationCLM_le_one : ‖colligationCLM a β γ D‖ ≤ 1
  /-- Colligation action along `polydisc d`. -/
  apply_model : ∀ z ∈ polydisc d,
    colligationCLM a β γ D
      (WithLp.toLp 2 (1, aglerTupleOp model.decomp.P z (model.v z))) =
      WithLp.toLp 2 (φ z, model.v z)

/-- A **unitary colligation realization** of `model : PolydiscAglerDecomp φ L` on `L`. -/
structure PolydiscUnitaryRealization {d : ℕ} {φ : (Fin d → ℂ) → ℂ} {L : Type u}
    [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
    (model : PolydiscAglerDecomp φ L) where
  /-- Feedthrough scalar `a ∈ ℂ`. -/
  a : ℂ
  /-- Output functional vector `β ∈ L`. -/
  β : L
  /-- Input state vector `γ ∈ L`. -/
  γ : L
  /-- State-feedback operator `D : L →L[ℂ] L`. -/
  D : L →L[ℂ] L
  /-- Isometricity of `colligationCLM a β γ D` on `WithLp 2 (ℂ × L)`. -/
  isometry_colligationCLM : Isometry (colligationCLM a β γ D)
  /-- Surjectivity of `colligationCLM a β γ D` on `WithLp 2 (ℂ × L)`. -/
  surjective_colligationCLM : Function.Surjective (colligationCLM a β γ D)
  /-- Colligation action along `polydisc d`. -/
  apply_model : ∀ z ∈ polydisc d,
    colligationCLM a β γ D
      (WithLp.toLp 2 (1, aglerTupleOp model.decomp.P z (model.v z))) =
      WithLp.toLp 2 (φ z, model.v z)

section RealizationAPI

variable {d : ℕ} {φ : (Fin d → ℂ) → ℂ} {L : Type u}
variable [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
variable {model : PolydiscAglerDecomp φ L}

/-- Bundled `LinearIsometryEquiv` associated with a `PolydiscUnitaryRealization`. -/
def PolydiscUnitaryRealization.toLinearIsometryEquiv (u : PolydiscUnitaryRealization model) :
    WithLp 2 (ℂ × L) ≃ₗᵢ[ℂ] WithLp 2 (ℂ × L) :=
  LinearIsometryEquiv.ofSurjective
    { toLinearMap := (colligationCLM u.a u.β u.γ u.D).toLinearMap
      norm_map' := u.isometry_colligationCLM.norm_map_of_map_zero (map_zero _) }
    u.surjective_colligationCLM

/-- Every `PolydiscUnitaryRealization` defines a contractive `PolydiscRealization`. -/
def PolydiscUnitaryRealization.toPolydiscRealization (u : PolydiscUnitaryRealization model) :
    PolydiscRealization model where
  a := u.a; β := u.β; γ := u.γ; D := u.D
  norm_colligationCLM_le_one := opNorm_le_bound _ zero_le_one fun p ↦ by
    rw [one_mul, u.isometry_colligationCLM.norm_map_of_map_zero (map_zero _) p]
  apply_model := u.apply_model

omit [CompleteSpace L] in
private lemma norm_D_le_of_norm_colligationCLM_le_one {a : ℂ} {β γ : L} {D : L →L[ℂ] L}
    (hV : ‖colligationCLM a β γ D‖ ≤ 1) : ‖D‖ ≤ 1 :=
  opNorm_le_bound _ zero_le_one fun x ↦ by
    rw [one_mul]
    let p : WithLp 2 (ℂ × L) := WithLp.toLp 2 (0, x)
    have hp : ‖p‖ = ‖x‖ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
      have h := WithLp.prod_norm_sq_eq_of_L2 p
      change ‖p‖ ^ 2 = ‖(0 : ℂ)‖ ^ 2 + ‖x‖ ^ 2 at h; simpa using h
    have hsnd : (colligationCLM a β γ D p).snd = D x := by simp [p]
    exact hsnd ▸ (withLp_snd_norm_le _).trans
      ((le_opNorm _ p).trans ((mul_le_of_le_one_left (norm_nonneg p) hV).trans_eq hp))

/-- In any `PolydiscRealization`, the feedback operator `D` is a contraction (`‖D‖ ≤ 1`). -/
theorem PolydiscRealization.norm_D_le_one (r : PolydiscRealization model) : ‖r.D‖ ≤ 1 :=
  norm_D_le_of_norm_colligationCLM_le_one r.norm_colligationCLM_le_one

/-- For `z ∈ polydisc d`, `r.D ∘L aglerTupleOp model.decomp.P z` has norm strictly below `1`. -/
theorem PolydiscRealization.norm_D_comp_aglerTupleOp_lt_one (r : PolydiscRealization model)
    {z : Fin d → ℂ} (hz : z ∈ polydisc d) :
    ‖r.D ∘L aglerTupleOp model.decomp.P z‖ < 1 :=
  (opNorm_comp_le _ _).trans_lt <|
    (mul_le_of_le_one_left (norm_nonneg _) r.norm_D_le_one).trans_lt
      (model.decomp.norm_aglerTupleOp_lt_one hz)

/-- For `z ∈ polydisc d`, `1 - r.D ∘L aglerTupleOp model.decomp.P z` is invertible in
`L →L[ℂ] L`. -/
theorem PolydiscRealization.isUnit_one_sub (r : PolydiscRealization model)
    {z : Fin d → ℂ} (hz : z ∈ polydisc d) :
    IsUnit ((1 : L →L[ℂ] L) - r.D ∘L aglerTupleOp model.decomp.P z) :=
  (Units.oneSub _ (r.norm_D_comp_aglerTupleOp_lt_one hz)).isUnit

/-- State-feedback equation `(1 - D ∘L Z(z)) (v z) = γ` on `polydisc d`. -/
theorem PolydiscRealization.one_sub_apply_v (r : PolydiscRealization model)
    {z : Fin d → ℂ} (hz : z ∈ polydisc d) :
    ((1 : L →L[ℂ] L) - r.D ∘L aglerTupleOp model.decomp.P z) (model.v z) = r.γ := by
  have hsnd := congrArg Prod.snd (congrArg WithLp.ofLp (r.apply_model z hz))
  change (1 : ℂ) • r.γ + r.D (aglerTupleOp model.decomp.P z (model.v z)) = model.v z at hsnd
  rw [one_smul] at hsnd
  exact sub_eq_of_eq_add hsnd.symm

/-- Resolvent formula `model.v z = Ring.inverse (1 - D ∘L Z(z)) γ` on `polydisc d`. -/
theorem PolydiscRealization.v_eq_inverse_apply (r : PolydiscRealization model)
    {z : Fin d → ℂ} (hz : z ∈ polydisc d) :
    model.v z = Ring.inverse ((1 : L →L[ℂ] L) - r.D ∘L aglerTupleOp model.decomp.P z) r.γ :=
  (congrArg (· (model.v z)) (Ring.inverse_mul_cancel _ (r.isUnit_one_sub hz))).symm.trans
    (congrArg (Ring.inverse ((1 : L →L[ℂ] L) - r.D ∘L aglerTupleOp model.decomp.P z) ·)
      (r.one_sub_apply_v hz))

/-- Transfer-function formula `φ z = a + ⟪β, Z(z) ((1 - D ∘L Z(z))⁻¹ γ)⟫_ℂ` on `polydisc d`. -/
theorem PolydiscRealization.transfer_eq (r : PolydiscRealization model)
    {z : Fin d → ℂ} (hz : z ∈ polydisc d) :
    φ z = r.a + ⟪r.β, aglerTupleOp model.decomp.P z
      (Ring.inverse ((1 : L →L[ℂ] L) - r.D ∘L aglerTupleOp model.decomp.P z) r.γ)⟫_ℂ := by
  have hfst := congrArg Prod.fst (congrArg WithLp.ofLp (r.apply_model z hz))
  change r.a * 1 + ⟪r.β, aglerTupleOp model.decomp.P z (model.v z)⟫_ℂ = φ z at hfst
  rw [mul_one, r.v_eq_inverse_apply hz] at hfst; exact hfst.symm

end RealizationAPI

private def lurkingEquivOfInnerEq {ι K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (ξ η : ι → K) (hinner : ∀ i j, ⟪ξ i, ξ j⟫_ℂ = ⟪η i, η j⟫_ℂ) :
    let F₁ : (ι →₀ ℂ) →ₗ[ℂ] K := Finsupp.linearCombination ℂ ξ
    let F₂ : (ι →₀ ℂ) →ₗ[ℂ] K := Finsupp.linearCombination ℂ η
    { U₀ : (LinearMap.range F₁).topologicalClosure ≃ₗᵢ[ℂ]
        (LinearMap.range F₂).topologicalClosure //
      ∀ i : ι, (U₀ ⟨ξ i, Submodule.le_topologicalClosure _
        ⟨Finsupp.single i 1, by simp [F₁]⟩⟩ : K) = η i } := by
  classical
  intro F₁ F₂
  let S₁ := (LinearMap.range F₁).topologicalClosure
  let S₂ := (LinearMap.range F₂).topologicalClosure
  let _ : CompleteSpace S₁ := (LinearMap.range F₁).isClosed_topologicalClosure.completeSpace_coe
  let _ : CompleteSpace S₂ := (LinearMap.range F₂).isClosed_topologicalClosure.completeSpace_coe
  have hF_norm : ∀ c : ι →₀ ℂ, ‖F₁ c‖ = ‖F₂ c‖ := fun c ↦
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
      rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ),
        InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ)]
      congr 1
      simp only [F₁, F₂, Finsupp.linearCombination_apply, Finsupp.sum, sum_inner, inner_sum,
        inner_smul_left, inner_smul_right, hinner]
  let pick : LinearMap.range F₁ → (ι →₀ ℂ) := fun y ↦ (LinearMap.mem_range.mp y.property).choose
  have hpick : ∀ y : LinearMap.range F₁, F₁ (pick y) = y :=
    fun y ↦ (LinearMap.mem_range.mp y.property).choose_spec
  have hF₂_eq : ∀ c₁ c₂, F₁ c₁ = F₁ c₂ → F₂ c₁ = F₂ c₂ := fun c₁ c₂ eq ↦ sub_eq_zero.mp <|
    norm_eq_zero.mp <| by rw [← map_sub, ← hF_norm, map_sub, eq, sub_self, norm_zero]
  let gPre : LinearMap.range F₁ →ₗ[ℂ] S₂ :=
    { toFun := fun y ↦ ⟨F₂ (pick y), Submodule.le_topologicalClosure _ ⟨pick y, rfl⟩⟩
      map_add' := fun y₁ y₂ ↦ Subtype.ext <| by
        change F₂ (pick (y₁ + y₂)) = F₂ (pick y₁) + F₂ (pick y₂); rw [← map_add]
        exact hF₂_eq _ _ (by rw [map_add, hpick, hpick, hpick, Submodule.coe_add])
      map_smul' := fun c y ↦ Subtype.ext <| by
        change F₂ (pick (c • y)) = c • F₂ (pick y); rw [← map_smul]
        exact hF₂_eq _ _ (by rw [map_smul, hpick, hpick, Submodule.coe_smul]) }
  let incl₁ : LinearMap.range F₁ →ₗ[ℂ] S₁ := Submodule.inclusion (Submodule.le_topologicalClosure _)
  have hd₁ : DenseRange incl₁ := fun ⟨x, hx⟩ ↦ by
    rw [Metric.mem_closure_iff]; intro ε hε
    obtain ⟨y, hy, hxy⟩ :=
      Metric.mem_closure_iff.mp (hx : x ∈ closure (LinearMap.range F₁ : Set K)) ε hε
    exact ⟨⟨y, Submodule.le_topologicalClosure _ hy⟩, ⟨⟨y, hy⟩, rfl⟩, hxy⟩
  have hnorm_g : ∀ y : LinearMap.range F₁, ‖gPre y‖ = ‖incl₁ y‖ := fun y ↦ by
    change ‖F₂ (pick y)‖ = ‖(y : K)‖; rw [← hF_norm, hpick y]
  let U₀_isom : S₁ →ₗᵢ[ℂ] S₂ := gPre.extendOfIsometry hd₁ hnorm_g
  have hU₀_c : ∀ c : ι →₀ ℂ,
      (U₀_isom ⟨F₁ c, Submodule.le_topologicalClosure _ ⟨c, rfl⟩⟩ : K) = F₂ c := fun c ↦
    (congr_arg Subtype.val (LinearMap.extendOfIsometry_eq gPre hd₁ hnorm_g
      ⟨F₁ c, ⟨c, rfl⟩⟩)).trans (hF₂_eq _ _ (hpick _))
  have hsurj : Function.Surjective U₀_isom := fun ⟨x, hx⟩ ↦ by
    change (⟨x, hx⟩ : S₂) ∈ Set.range U₀_isom
    rw [← U₀_isom.isometry.isClosedEmbedding.isClosed_range.closure_eq, Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨_, ⟨c, rfl⟩, hxy⟩ :=
      Metric.mem_closure_iff.mp (hx : x ∈ closure (LinearMap.range F₂ : Set K)) ε hε
    exact ⟨⟨F₂ c, Submodule.le_topologicalClosure _ ⟨c, rfl⟩⟩,
      ⟨⟨F₁ c, Submodule.le_topologicalClosure _ ⟨c, rfl⟩⟩, Subtype.ext (hU₀_c c)⟩, hxy⟩
  refine ⟨LinearIsometryEquiv.ofSurjective U₀_isom hsurj, fun i ↦ ?_⟩
  have h1 : F₁ (Finsupp.single i 1) = ξ i := by simp [F₁]
  have h2 : F₂ (Finsupp.single i 1) = η i := by simp [F₂]
  have hval := congr_arg Subtype.val (congr_fun
    (LinearIsometryEquiv.coe_ofSurjective U₀_isom hsurj)
    ⟨ξ i, Submodule.le_topologicalClosure _ ⟨Finsupp.single i 1, h1⟩⟩)
  refine hval.trans ?_
  have hc := hU₀_c (Finsupp.single i 1); simp only [h1, h2] at hc; exact hc

private lemma PolydiscAglerDecomp.lurking_inner_eq {d : ℕ} {φ : (Fin d → ℂ) → ℂ} {L : Type u}
    [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
    (m : PolydiscAglerDecomp φ L) (p q : polydisc d) :
    ⟪WithLp.toLp 2 ((1 : ℂ), aglerTupleOp m.decomp.P p.val (m.v p.val)),
      WithLp.toLp 2 ((1 : ℂ), aglerTupleOp m.decomp.P q.val (m.v q.val))⟫_ℂ =
    ⟪WithLp.toLp 2 (φ p.val, m.v p.val), WithLp.toLp 2 (φ q.val, m.v q.val)⟫_ℂ := by
  simp only [WithLp.prod_inner_apply, RCLike.inner_apply, map_one, mul_one]
  change 1 + ⟪aglerTupleOp m.decomp.P p.val (m.v p.val),
      aglerTupleOp m.decomp.P q.val (m.v q.val)⟫_ℂ =
    φ q.val * (starRingEnd ℂ) (φ p.val) + ⟪m.v p.val, m.v q.val⟫_ℂ
  rw [← ContinuousLinearMap.adjoint_inner_right, mul_comm (φ q.val)]
  have hid := m.model_eq p.val p.property q.val q.property
  change 1 - (starRingEnd ℂ) (φ p.val) * φ q.val =
    ⟪m.v p.val, m.v q.val -
      ((aglerTupleOp m.decomp.P p.val)†) (aglerTupleOp m.decomp.P q.val (m.v q.val))⟫_ℂ
      at hid
  rw [inner_sub_right] at hid; linear_combination hid

/-- **Contractive lurking-isometry realization theorem.** Every `m : PolydiscAglerDecomp φ L`
admits a contractive `PolydiscRealization m` on the **same** Hilbert space `L` (extending the
lurking isometry by `0` on `S₁ᗮ`). -/
theorem PolydiscAglerDecomp.nonempty_polydiscRealization {d : ℕ} {φ : (Fin d → ℂ) → ℂ}
    {L : Type u} [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
    (m : PolydiscAglerDecomp φ L) : Nonempty (PolydiscRealization m) := by
  let K := WithLp 2 (ℂ × L)
  let ξ : polydisc d → K := fun p ↦ WithLp.toLp 2 (1, aglerTupleOp m.decomp.P p.val (m.v p.val))
  let η : polydisc d → K := fun p ↦ WithLp.toLp 2 (φ p.val, m.v p.val)
  obtain ⟨U₀, hU₀⟩ := lurkingEquivOfInnerEq ξ η m.lurking_inner_eq
  let S₁ := (LinearMap.range (Finsupp.linearCombination ℂ ξ)).topologicalClosure
  let S₂ := (LinearMap.range (Finsupp.linearCombination ℂ η)).topologicalClosure
  let _ : CompleteSpace S₁ :=
    (LinearMap.range (Finsupp.linearCombination ℂ ξ)).isClosed_topologicalClosure.completeSpace_coe
  let V : K →L[ℂ] K :=
    S₂.subtypeL ∘L U₀.toContinuousLinearEquiv.toContinuousLinearMap ∘L S₁.orthogonalProjectionOnto
  have hV_norm : ‖V‖ ≤ 1 := opNorm_le_bound _ zero_le_one fun x ↦ by
    rw [one_mul]
    change ‖(U₀ (S₁.orthogonalProjectionOnto x) : K)‖ ≤ ‖x‖
    rw [Submodule.norm_coe, U₀.norm_map]
    change ‖S₁.starProjection x‖ ≤ ‖x‖
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
      have horth : ⟪S₁.starProjection x, x - S₁.starProjection x⟫_ℂ = 0 :=
        (S₁.sub_starProjection_mem_orthogonal x _ (S₁.starProjection_apply_mem x)).symm ▸ by simp
      have hdecomp : ‖x‖ ^ 2 = ‖S₁.starProjection x‖ ^ 2 + ‖x - S₁.starProjection x‖ ^ 2 := by
        conv_lhs => rw [show x = S₁.starProjection x + (x - S₁.starProjection x) by abel]
        simpa only [sq] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth
      linarith [sq_nonneg ‖x - S₁.starProjection x‖]
  obtain ⟨a, β, γ, D, hcoll⟩ := exists_colligationCLM_eq V
  refine ⟨⟨a, β, γ, D, hcoll ▸ hV_norm, fun z hz ↦ ?_⟩⟩
  rw [hcoll]
  have hmem : ξ ⟨z, hz⟩ ∈ S₁ := Submodule.le_topologicalClosure _
    ⟨Finsupp.single ⟨z, hz⟩ 1, by simp⟩
  have hproj : S₁.orthogonalProjectionOnto (ξ ⟨z, hz⟩) = ⟨ξ ⟨z, hz⟩, hmem⟩ :=
    Submodule.orthogonalProjectionOnto_mem_subspace_eq_self ⟨ξ ⟨z, hz⟩, hmem⟩
  change (U₀ (S₁.orthogonalProjectionOnto (ξ ⟨z, hz⟩)) : K) = η ⟨z, hz⟩
  rw [hproj]; exact hU₀ ⟨z, hz⟩

private def halmosBlockSwap {S₁ S₁p S₂ S₂p : Type*}
    [NormedAddCommGroup S₁] [InnerProductSpace ℂ S₁]
    [NormedAddCommGroup S₁p] [InnerProductSpace ℂ S₁p]
    [NormedAddCommGroup S₂] [InnerProductSpace ℂ S₂]
    [NormedAddCommGroup S₂p] [InnerProductSpace ℂ S₂p]
    (U₀ : S₁ ≃ₗᵢ[ℂ] S₂) :
    WithLp 2 (WithLp 2 (S₁ × S₁p) × WithLp 2 (S₂ × S₂p)) ≃ₗᵢ[ℂ]
      WithLp 2 (WithLp 2 (S₂ × S₂p) × WithLp 2 (S₁ × S₁p)) where
  toFun p := WithLp.toLp 2
    (WithLp.toLp 2 (U₀ p.fst.fst, p.snd.snd), WithLp.toLp 2 (U₀.symm p.snd.fst, p.fst.snd))
  invFun q := WithLp.toLp 2
    (WithLp.toLp 2 (U₀.symm q.fst.fst, q.snd.snd), WithLp.toLp 2 (U₀ q.snd.fst, q.fst.snd))
  left_inv p := WithLp.ofLp_injective 2 <| Prod.ext
    (WithLp.ofLp_injective 2 <| Prod.ext (U₀.symm_apply_apply _) rfl)
    (WithLp.ofLp_injective 2 <| Prod.ext (U₀.apply_symm_apply _) rfl)
  right_inv q := WithLp.ofLp_injective 2 <| Prod.ext
    (WithLp.ofLp_injective 2 <| Prod.ext (U₀.apply_symm_apply _) rfl)
    (WithLp.ofLp_injective 2 <| Prod.ext (U₀.symm_apply_apply _) rfl)
  map_add' _ _ := WithLp.ofLp_injective 2 <| Prod.ext
    (WithLp.ofLp_injective 2 <| Prod.ext (map_add U₀ _ _) rfl)
    (WithLp.ofLp_injective 2 <| Prod.ext (map_add U₀.symm _ _) rfl)
  map_smul' _ _ := WithLp.ofLp_injective 2 <| Prod.ext
    (WithLp.ofLp_injective 2 <| Prod.ext (map_smul U₀ _ _) rfl)
    (WithLp.ofLp_injective 2 <| Prod.ext (map_smul U₀.symm _ _) rfl)
  norm_map' p := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2,
      WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2,
      WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
    change ‖U₀ p.fst.fst‖ ^ 2 + ‖p.snd.snd‖ ^ 2 + (‖U₀.symm p.snd.fst‖ ^ 2 + ‖p.fst.snd‖ ^ 2) =
      ‖p.fst.fst‖ ^ 2 + ‖p.fst.snd‖ ^ 2 + (‖p.snd.fst‖ ^ 2 + ‖p.snd.snd‖ ^ 2)
    rw [U₀.norm_map, U₀.symm.norm_map]; ring

private def assocWithLpEquiv (A B C : Type*)
    [NormedAddCommGroup A] [InnerProductSpace ℂ A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B]
    [NormedAddCommGroup C] [InnerProductSpace ℂ C] :
    WithLp 2 (A × WithLp 2 (B × C)) ≃ₗᵢ[ℂ] WithLp 2 (WithLp 2 (A × B) × C) where
  toFun p := WithLp.toLp 2 (WithLp.toLp 2 (p.fst, p.snd.fst), p.snd.snd)
  invFun q := WithLp.toLp 2 (q.fst.fst, WithLp.toLp 2 (q.fst.snd, q.snd))
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' p := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2,
      WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
    change ‖p.fst‖ ^ 2 + ‖p.snd.fst‖ ^ 2 + ‖p.snd.snd‖ ^ 2 =
      ‖p.fst‖ ^ 2 + (‖p.snd.fst‖ ^ 2 + ‖p.snd.snd‖ ^ 2)
    ring

/-- Canonical enlarged state space `WithLp 2 (L × WithLp 2 (ℂ × L))` for Halmos unitary
realization of an Agler decomposition on `L`. -/
abbrev EnlargedModelSpace (L : Type u) := WithLp 2 (L × WithLp 2 (ℂ × L))

/-- **Halmos unitary enlargement of an Agler decomposition (`0 < d`).** Every
`m : PolydiscAglerDecomp φ L` embeds isometrically into `M := EnlargedModelSpace L` (putting the
defect summand `WithLp 2 (ℂ × L)` into coordinate `0`) with an enlarged decomposition
`m' : PolydiscAglerDecomp φ M` and a unitary realization `PolydiscUnitaryRealization m'`. -/
theorem PolydiscAglerDecomp.exists_enlarged_polydiscUnitaryRealization {d : ℕ} (hd : 0 < d)
    {φ : (Fin d → ℂ) → ℂ} {L : Type u} [NormedAddCommGroup L] [InnerProductSpace ℂ L]
    [CompleteSpace L] (m : PolydiscAglerDecomp φ L) :
    ∃ (ι : L →ₗᵢ[ℂ] EnlargedModelSpace L) (m' : PolydiscAglerDecomp φ (EnlargedModelSpace L)),
      (∀ z, m'.v z = ι (m.v z)) ∧ (∀ j x, m'.decomp.P j (ι x) = ι (m.decomp.P j x)) ∧
      Nonempty (PolydiscUnitaryRealization m') := by
  let K := WithLp 2 (ℂ × L); let M := EnlargedModelSpace L; let j₀ : Fin d := ⟨0, hd⟩
  let inlM : L →L[ℂ] M := LinearMap.mkContinuous
    { toFun := fun x ↦ WithLp.toLp 2 (x, 0)
      map_add' := fun _ _ ↦ WithLp.ofLp_injective 2 (Prod.ext rfl (add_zero 0).symm)
      map_smul' := fun _ _ ↦ WithLp.ofLp_injective 2 (Prod.ext rfl (smul_zero _).symm) }
    1 fun x ↦ by
      rw [one_mul]; exact (withLp_toLp_norm_le_add x (0 : K)).trans_eq (by rw [norm_zero, add_zero])
  let ι : L →ₗᵢ[ℂ] M :=
    { toLinearMap := inlM.toLinearMap
      norm_map' := fun x ↦ (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
        have h := WithLp.prod_norm_sq_eq_of_L2 (WithLp.toLp 2 (x, (0 : K)))
        change ‖WithLp.toLp 2 (x, (0 : K))‖ ^ 2 = ‖x‖ ^ 2 + ‖(0 : K)‖ ^ 2 at h
        rw [norm_zero, zero_pow two_ne_zero, add_zero] at h; exact h }
  let P' : Fin d → (M →L[ℂ] M) := fun j ↦ LinearMap.mkContinuous
    { toFun := fun p ↦ WithLp.toLp 2 (m.decomp.P j p.fst, if j = j₀ then p.snd else 0)
      map_add' := fun p q ↦ WithLp.ofLp_injective 2 <| Prod.ext (map_add _ _ _)
        (by split_ifs <;> [rfl; exact (add_zero 0).symm])
      map_smul' := fun c p ↦ WithLp.ofLp_injective 2 <| Prod.ext (map_smul _ _ _)
        (by split_ifs <;> [rfl; exact (smul_zero c).symm]) }
    (‖m.decomp.P j‖ + 1) fun p ↦ by
      refine (withLp_toLp_norm_le_add _ _).trans ?_
      have h1 : ‖m.decomp.P j p.fst‖ ≤ ‖m.decomp.P j‖ * ‖p‖ :=
        ((m.decomp.P j).le_opNorm p.fst).trans
          (mul_le_mul_of_nonneg_left (withLp_fst_norm_le p) (norm_nonneg _))
      have h2 : ‖if j = j₀ then p.snd else (0 : K)‖ ≤ 1 * ‖p‖ := by
        split_ifs
        · simpa using withLp_snd_norm_le p
        · rw [norm_zero, one_mul]; exact norm_nonneg p
      linarith
  let decomp' : OrthogonalDecomp d M :=
    { P := P'
      isSelfAdjoint := fun j ↦ by
        change (P' j)† = P' j
        refine ContinuousLinearMap.ext fun p ↦ ext_inner_right ℂ fun q ↦ ?_
        rw [ContinuousLinearMap.adjoint_inner_left, WithLp.prod_inner_apply,
          WithLp.prod_inner_apply]
        change ⟪p.fst, m.decomp.P j q.fst⟫_ℂ + ⟪p.snd, if j = j₀ then q.snd else 0⟫_ℂ =
          ⟪m.decomp.P j p.fst, q.fst⟫_ℂ + ⟪if j = j₀ then p.snd else 0, q.snd⟫_ℂ
        rw [← ContinuousLinearMap.adjoint_inner_left (m.decomp.P j), m.decomp.adjoint_eq]
        split_ifs <;> simp
      idem := fun j ↦ by
        ext p; refine WithLp.ofLp_injective 2 <| Prod.ext (congrArg (· p.fst) (m.decomp.idem j)) ?_
        change (if j = j₀ then (if j = j₀ then p.snd else 0) else 0) = if j = j₀ then p.snd else 0
        split_ifs <;> rfl
      orthog := fun i j hij ↦ by
        ext p
        refine WithLp.ofLp_injective 2 <| Prod.ext (congrArg (· p.fst) (m.decomp.orthog i j hij)) ?_
        change (if i = j₀ then (if j = j₀ then p.snd else 0) else 0) = 0
        by_cases hi : i = j₀
        · subst hi; simp [Ne.symm hij]
        · simp [hi]
      sum_eq_one := by
        ext p
        have hsum : ∀ s : Finset (Fin d), ∑ j ∈ s, P' j p =
            WithLp.toLp 2 (∑ j ∈ s, m.decomp.P j p.fst,
              ∑ j ∈ s, if j = j₀ then p.snd else (0 : K)) := fun s ↦ by
          induction s using Finset.cons_induction with
          | empty => rfl
          | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, Finset.sum_cons, ih]; rfl
        rw [sum_apply, hsum Finset.univ]
        refine WithLp.ofLp_injective 2 <| Prod.ext ?_ ?_
        · have h := congrArg (· p.fst) m.decomp.sum_eq_one
          rw [sum_apply] at h; exact h
        · change (∑ j : Fin d, if j = j₀ then p.snd else (0 : K)) = p.snd
          rw [Finset.sum_ite_eq' Finset.univ j₀, ite_eq_left_iff.mpr fun h ↦
            absurd (Finset.mem_univ j₀) h] }
  have hinter : ∀ j x, decomp'.P j (ι x) = ι (m.decomp.P j x) := fun j x ↦
    WithLp.ofLp_injective 2 <| Prod.ext rfl (by change (if j = j₀ then (0 : K) else 0) = 0; simp)
  have htuple : ∀ z x, aglerTupleOp decomp'.P z (ι x) = ι (aglerTupleOp m.decomp.P z x) :=
    fun z x ↦ by simp [aglerTupleOp_apply, hinter, map_sum, map_smul]
  let m' : PolydiscAglerDecomp φ M :=
    { decomp := decomp'
      v := fun z ↦ ι (m.v z)
      differentiableOn_v := inlM.differentiable.comp_differentiableOn m.differentiableOn_v
      model_eq := fun μ hμ z hz ↦ by
        rw [m.model_eq μ hμ z hz]
        change ⟪m.v μ, m.v z -
            ((aglerTupleOp m.decomp.P μ)†) (aglerTupleOp m.decomp.P z (m.v z))⟫_ℂ =
          ⟪ι (m.v μ), ι (m.v z) -
            ((aglerTupleOp decomp'.P μ)†) (aglerTupleOp decomp'.P z (ι (m.v z)))⟫_ℂ
        rw [inner_sub_right, inner_sub_right, ContinuousLinearMap.adjoint_inner_right,
          ContinuousLinearMap.adjoint_inner_right, htuple, htuple, ι.inner_map_map,
          ι.inner_map_map] }
  let ξ : polydisc d → K := fun p ↦ WithLp.toLp 2 (1, aglerTupleOp m.decomp.P p.val (m.v p.val))
  let η : polydisc d → K := fun p ↦ WithLp.toLp 2 (φ p.val, m.v p.val)
  obtain ⟨U₀, hU₀⟩ := lurkingEquivOfInnerEq ξ η m.lurking_inner_eq
  let S₁ := (LinearMap.range (Finsupp.linearCombination ℂ ξ)).topologicalClosure
  let S₂ := (LinearMap.range (Finsupp.linearCombination ℂ η)).topologicalClosure
  let _ : CompleteSpace S₁ :=
    (LinearMap.range (Finsupp.linearCombination ℂ ξ)).isClosed_topologicalClosure.completeSpace_coe
  let _ : CompleteSpace S₂ :=
    (LinearMap.range (Finsupp.linearCombination ℂ η)).isClosed_topologicalClosure.completeSpace_coe
  let _ : CompleteSpace S₁ᗮ := S₁.isClosed_orthogonal.completeSpace_coe
  let _ : CompleteSpace S₂ᗮ := S₂.isClosed_orthogonal.completeSpace_coe
  let W : WithLp 2 (K × K) ≃ₗᵢ[ℂ] WithLp 2 (K × K) :=
    (S₁.orthogonalDecomposition.withLpProdCongr 2 S₂.orthogonalDecomposition).trans
      ((halmosBlockSwap U₀).trans
        (S₂.orthogonalDecomposition.symm.withLpProdCongr 2 S₁.orthogonalDecomposition.symm))
  let eKM : WithLp 2 (ℂ × M) ≃ₗᵢ[ℂ] WithLp 2 (K × K) := assocWithLpEquiv ℂ L K
  let U_full : WithLp 2 (ℂ × M) ≃ₗᵢ[ℂ] WithLp 2 (ℂ × M) := eKM.trans (W.trans eKM.symm)
  obtain ⟨a, β, γ, D, hcoll⟩ :=
    exists_colligationCLM_eq U_full.toContinuousLinearEquiv.toContinuousLinearMap
  refine ⟨ι, m', fun _ ↦ rfl, hinter, ⟨⟨a, β, γ, D, hcoll ▸ U_full.isometry,
    hcoll ▸ U_full.surjective, fun z hz ↦ ?_⟩⟩⟩
  rw [hcoll]
  change U_full (WithLp.toLp 2 (1, aglerTupleOp m'.decomp.P z (m'.v z))) =
    WithLp.toLp 2 (φ z, m'.v z)
  have hin : eKM (WithLp.toLp 2 (1, aglerTupleOp m'.decomp.P z (m'.v z))) =
      WithLp.toLp 2 (ξ ⟨z, hz⟩, 0) := by
    change eKM (WithLp.toLp 2 (1, aglerTupleOp decomp'.P z (ι (m.v z)))) = _; rw [htuple]; rfl
  have hmem₁ : ξ ⟨z, hz⟩ ∈ S₁ := Submodule.le_topologicalClosure _
    ⟨Finsupp.single ⟨z, hz⟩ 1, by simp⟩
  have hmem₂ : η ⟨z, hz⟩ ∈ S₂ := Submodule.le_topologicalClosure _
    ⟨Finsupp.single ⟨z, hz⟩ 1, by simp⟩
  have hdec₁ : S₁.orthogonalDecomposition (ξ ⟨z, hz⟩) =
      WithLp.toLp 2 (⟨ξ ⟨z, hz⟩, hmem₁⟩, (0 : S₁ᗮ)) := S₁.orthogonalDecomposition.symm.injective <|
    (LinearIsometryEquiv.symm_apply_apply _ _).trans (add_zero (ξ ⟨z, hz⟩)).symm
  have hW : W (WithLp.toLp 2 (ξ ⟨z, hz⟩, 0)) = WithLp.toLp 2 (η ⟨z, hz⟩, 0) := by
    dsimp only [W, LinearIsometryEquiv.trans_apply]
    have hp : (S₁.orthogonalDecomposition.withLpProdCongr 2 S₂.orthogonalDecomposition)
        (WithLp.toLp 2 (ξ ⟨z, hz⟩, 0)) =
        WithLp.toLp 2 (WithLp.toLp 2 (⟨ξ ⟨z, hz⟩, hmem₁⟩, (0 : S₁ᗮ)),
          WithLp.toLp 2 ((0 : S₂), (0 : S₂ᗮ))) :=
      WithLp.ofLp_injective 2 <| Prod.ext hdec₁ (map_zero S₂.orthogonalDecomposition)
    rw [hp]
    have hsw : halmosBlockSwap U₀
        (WithLp.toLp 2 (WithLp.toLp 2 (⟨ξ ⟨z, hz⟩, hmem₁⟩, (0 : S₁ᗮ)),
          WithLp.toLp 2 ((0 : S₂), (0 : S₂ᗮ)))) =
        WithLp.toLp 2 (WithLp.toLp 2 (⟨η ⟨z, hz⟩, hmem₂⟩, (0 : S₂ᗮ)),
          WithLp.toLp 2 ((0 : S₁), (0 : S₁ᗮ))) :=
      WithLp.ofLp_injective 2 <| Prod.ext
        (WithLp.ofLp_injective 2 <| Prod.ext (Subtype.ext (hU₀ ⟨z, hz⟩)) rfl)
        (WithLp.ofLp_injective 2 <| Prod.ext (map_zero U₀.symm) rfl)
    rw [hsw]
    exact WithLp.ofLp_injective 2 <| Prod.ext (add_zero (η ⟨z, hz⟩))
      (map_zero S₁.orthogonalDecomposition.symm)
  change eKM.symm (W (eKM _)) = _; rw [hin, hW]; rfl

/-- **Converse colligation-to-model construction.** Any isometric block colligation
`colligationCLM a β γ D` on `WithLp 2 (ℂ × L)` with an `OrthogonalDecomp d L` defines a
`PolydiscAglerDecomp` of its transfer function
`z ↦ a + ⟪β, Z(z) (Ring.inverse (1 - D ∘L Z(z)) γ)⟫_ℂ` via
`v z := Ring.inverse (1 - D ∘L Z(z)) γ`. -/
def PolydiscAglerDecomp.ofIsometryColligation {d : ℕ} {L : Type u}
    [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
    (decomp : OrthogonalDecomp d L) (a : ℂ) (β γ : L) (D : L →L[ℂ] L)
    (hiso : Isometry (colligationCLM a β γ D)) :
    PolydiscAglerDecomp
      (fun z ↦ a + ⟪β, aglerTupleOp decomp.P z
        (Ring.inverse ((1 : L →L[ℂ] L) - D ∘L aglerTupleOp decomp.P z) γ)⟫_ℂ) L :=
  let v : (Fin d → ℂ) → L :=
    fun z ↦ Ring.inverse ((1 : L →L[ℂ] L) - D ∘L aglerTupleOp decomp.P z) γ
  { decomp := decomp
    v := v
    differentiableOn_v := by
      have hD_le : ‖D‖ ≤ 1 := norm_D_le_of_norm_colligationCLM_le_one <|
        opNorm_le_bound _ zero_le_one fun p ↦ by
          rw [one_mul, hiso.norm_map_of_map_zero (map_zero _) p]
      have hunit : ∀ z ∈ polydisc d,
          IsUnit ((1 : L →L[ℂ] L) - D ∘L aglerTupleOp decomp.P z) := fun z hz ↦
        (Units.oneSub _ <| (opNorm_comp_le _ _).trans_lt <|
          (mul_le_of_le_one_left (norm_nonneg _) hD_le).trans_lt
            (decomp.norm_aglerTupleOp_lt_one hz)).isUnit
      have h1 : DifferentiableOn ℂ
          (fun z : Fin d → ℂ ↦ (1 : L →L[ℂ] L) - D ∘L aglerTupleOpCLM decomp.P z) (polydisc d) :=
        ((differentiable_const _).sub
          ((ContinuousLinearMap.compL ℂ L L L D).differentiable.comp
            (aglerTupleOpCLM decomp.P).differentiable)).differentiableOn
      have hinv : DifferentiableOn ℂ
          (fun z : Fin d → ℂ ↦ Ring.inverse ((1 : L →L[ℂ] L) - D ∘L aglerTupleOp decomp.P z))
          (polydisc d) :=
        (differentiableOn_inverse (𝕜 := ℂ) (R := L →L[ℂ] L)).comp h1 fun z hz ↦ hunit z hz
      exact (ContinuousLinearMap.apply ℂ L γ).differentiable.comp_differentiableOn hinv
    model_eq := fun μ hμ z hz ↦ by
      have hD_le : ‖D‖ ≤ 1 := norm_D_le_of_norm_colligationCLM_le_one <|
        opNorm_le_bound _ zero_le_one fun p ↦ by
          rw [one_mul, hiso.norm_map_of_map_zero (map_zero _) p]
      have hunit : ∀ w ∈ polydisc d,
          IsUnit ((1 : L →L[ℂ] L) - D ∘L aglerTupleOp decomp.P w) := fun w hw ↦
        (Units.oneSub _ <| (opNorm_comp_le _ _).trans_lt <|
          (mul_le_of_le_one_left (norm_nonneg _) hD_le).trans_lt
            (decomp.norm_aglerTupleOp_lt_one hw)).isUnit
      have hv_eq : ∀ w ∈ polydisc d, (1 : ℂ) • γ + D (aglerTupleOp decomp.P w (v w)) = v w :=
        fun w hw ↦ by
          have hmul := congrArg (· γ) (Ring.mul_inverse_cancel _ (hunit w hw))
          change v w - D (aglerTupleOp decomp.P w (v w)) = γ at hmul
          rw [one_smul, ← hmul]; abel
      let V_isom : WithLp 2 (ℂ × L) →ₗᵢ[ℂ] WithLp 2 (ℂ × L) :=
        { toLinearMap := (colligationCLM a β γ D).toLinearMap
          norm_map' := hiso.norm_map_of_map_zero (map_zero _) }
      let ξ (w : Fin d → ℂ) : WithLp 2 (ℂ × L) :=
        WithLp.toLp 2 (1, aglerTupleOp decomp.P w (v w))
      let φ_fn (w : Fin d → ℂ) : ℂ := a + ⟪β, aglerTupleOp decomp.P w (v w)⟫_ℂ
      have hVξ : ∀ w ∈ polydisc d, V_isom (ξ w) = WithLp.toLp 2 (φ_fn w, v w) := fun w hw ↦
        WithLp.ofLp_injective 2 <| Prod.ext
          (by change a * 1 + ⟪β, aglerTupleOp decomp.P w (v w)⟫_ℂ = φ_fn w; rw [mul_one])
          (hv_eq w hw)
      have hip := V_isom.inner_map_map (ξ μ) (ξ z)
      rw [hVξ μ hμ, hVξ z hz] at hip
      simp only [ξ, WithLp.prod_inner_apply, RCLike.inner_apply, map_one, mul_one] at hip
      change φ_fn z * (starRingEnd ℂ) (φ_fn μ) + ⟪v μ, v z⟫_ℂ =
        1 + ⟪aglerTupleOp decomp.P μ (v μ), aglerTupleOp decomp.P z (v z)⟫_ℂ at hip
      rw [mul_comm (φ_fn z)] at hip
      change 1 - (starRingEnd ℂ) (φ_fn μ) * φ_fn z =
        ⟪v μ, v z - ((aglerTupleOp decomp.P μ)†) (aglerTupleOp decomp.P z (v z))⟫_ℂ
      rw [inner_sub_right, ContinuousLinearMap.adjoint_inner_right]
      linear_combination -hip }

/-- For any orthogonal projection decomposition `od : OrthogonalDecomp d L`, the linear operator
pencil `aglerTupleOp od.P` is operator-inner on `polydisc d`. -/
theorem isOperatorInner_aglerTupleOp {d : ℕ} {L : Type*} [NormedAddCommGroup L]
    [InnerProductSpace ℂ L] [CompleteSpace L] (od : OrthogonalDecomp d L) :
    IsOperatorInner (aglerTupleOp od.P) := by
  refine ⟨(aglerTupleOpCLM od.P).differentiable.differentiableOn,
    fun z hz ↦ (od.norm_aglerTupleOp_lt_one hz).le, ?_⟩
  refine (ae_mem_distinguishedTorus d).mono fun ζ hζ ↦
    ⟨aglerTupleOp od.P ζ, od.isometry_aglerTupleOp_of_mem_distinguishedTorus hζ, fun x ↦ ?_⟩
  have hcont : Continuous (fun r : ℝ ↦ (r : ℂ) • aglerTupleOp od.P ζ x) :=
    Complex.continuous_ofReal.smul continuous_const
  have ht : Tendsto (fun r : ℝ ↦ (r : ℂ) • aglerTupleOp od.P ζ x) (𝓝[<] 1)
      (𝓝 (((1 : ℝ) : ℂ) • aglerTupleOp od.P ζ x)) :=
    hcont.continuousWithinAt.tendsto
  rw [Complex.ofReal_one, one_smul] at ht
  exact ht.congr fun r ↦ by rw [aglerTupleOp_smul]; rfl

/-- **Sharpness of `0 < d` at `d = 0`.** On `polydisc 0`, the zero function belongs to
`IsSchurAgler.{u}` yet admits no `PolydiscAglerDecomp` on any Hilbert space `L`, because an
empty sum of projections on `L` forces `L` to be trivial and `1 - |φ(0)|^2 = 0`. -/
theorem not_nonempty_polydiscAglerDecomp_zero_dim_zero :
    IsSchurAgler.{u} (fun _ : Fin 0 → ℂ ↦ (0 : ℂ)) ∧
      ¬ ∃ (L : Type v) (_ : NormedAddCommGroup L) (_ : InnerProductSpace ℂ L)
        (_ : CompleteSpace L), Nonempty (PolydiscAglerDecomp (fun _ : Fin 0 → ℂ ↦ (0 : ℂ)) L) := by
  refine ⟨⟨differentiableOn_const 0, fun H _ _ _ T _ _ r _ ↦ ?_⟩, ?_⟩
  · have hT : (fun j : Fin 0 ↦ (r : ℂ) • T j) =
        fun j : Fin 0 ↦ (0 : Fin 0 → ℂ) j • (1 : H →L[ℂ] H) :=
      Subsingleton.elim _ _
    rw [hT, polydiscCalc_smul_one (differentiableOn_const 0) (zero_mem_polydisc 0), zero_smul,
      norm_zero]
    exact zero_le_one
  · rintro ⟨L, _, _, _, ⟨m⟩⟩
    have hsum := m.decomp.sum_eq_one
    simp only [Finset.univ_eq_empty, Finset.sum_empty] at hsum
    have hv0 : m.v 0 = 0 := by
      calc m.v 0 = (1 : L →L[ℂ] L) (m.v 0) := rfl
        _ = (0 : L →L[ℂ] L) (m.v 0) := by rw [← hsum]
        _ = 0 := rfl
    have hdiag := m.diag_eq (zero_mem_polydisc 0)
    simp only [norm_zero, zero_pow two_ne_zero, sub_zero, Finset.univ_eq_empty,
      Finset.sum_empty] at hdiag
    exact one_ne_zero hdiag

end ModelsAndColligations

end OperatorDilation
