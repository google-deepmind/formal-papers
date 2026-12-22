module

public import PaperLib.Optimization.Complementarity.PositivelyBounded
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.ODE.GlobalSolution

/-!
# Lyapunov Diagonal Stability and Global Asymptotic Stability of Lotka–Volterra Systems

This module develops Lyapunov diagonal stability of real matrices (Volterra 1931; Logofet 1993) and
the Takeuchi–Adachi theorem on uniqueness of linear complementarity equilibria and global
asymptotic stability of generalized Lotka–Volterra systems on the positive orthant (Takeuchi and
Adachi 1980; Takeuchi 1996), proved under standard Lean axioms.

## Main declarations

- `Matrix.IsLyapunovDiagStable`, `Matrix.isLyapunovDiagStable_def`,
  `Matrix.isLyapunovDiagStable_iff`: existence of positive diagonal weights `d > 0` making
  `-(diagonal d * M + Mᵀ * diagonal d)` positive definite.
- `Matrix.isLyapunovDiagStable_of_neg_add_transpose_posDef`,
  `Matrix.isLyapunovDiagStable_of_posDef_symm_part`, `Matrix.isLyapunovDiagStable_neg_one`:
  symmetric-part criteria and negative-identity base witness.
- `Matrix.IsLyapunovDiagStable.submatrix`, `Matrix.IsLyapunovDiagStable.neg_isPMatrix`,
  `Matrix.IsLyapunovDiagStable.diag_neg`, `Matrix.IsLyapunovDiagStable.existsUnique_isLCPSolution`,
  `Matrix.exists_not_isLyapunovDiagStable_of_diag_neg_fin_two`: principal submatrix inheritance,
  P-matrix inclusion for `-M`, negativity of diagonal entries, unique linear complementarity
  solvability, and a `2 × 2` sharpness counterexample with negative diagonal entries.
- `ODE.generalizedLotkaVolterraField`, `ODE.IsLotkaVolterraEquilibrium`,
  `ODE.IsNonInvadableLVEquilibrium`, `ODE.volterraLyapunovFun`: generalized Lotka–Volterra vector
  field, feasible and non-invadable linear complementarity equilibria, and the Volterra–Goh
  logarithmic Lyapunov function.
- `ODE.tendsto_lotkaVolterra_of_isLyapunovDiagStable`: Takeuchi–Adachi global convergence of every
  positive Lotka–Volterra trajectory on `[0, ∞)` to the non-invadable equilibrium.
- `ODE.lotkaVolterraSolution`, `ODE.lotkaVolterraSolution_zero`, `ODE.lotkaVolterraSolution_pos`,
  `ODE.hasDerivAt_lotkaVolterraSolution`, `ODE.eq_lotkaVolterraSolution_on_Ici`,
  `ODE.tendsto_lotkaVolterraSolution`: global forward positive solution, uniqueness on `[0, ∞)`,
  and global convergence to the unique non-invadable equilibrium.

## References

* Maxime Clenet, François Massol, Jamal Najim, *Impact of a block structure on the
  Lotka-Volterra model*, arXiv:2311.09470 (2023) (source licensed under CC BY 4.0).
-/

public section

open scoped Topology NNReal Matrix

/-! ### Lyapunov diagonal stability and P-matrix consequences -/

namespace Matrix

section DiagStable

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι]

/-- A real matrix `M` is **Lyapunov diagonally stable** if there exist strictly positive diagonal
weights `d : ι → ℝ` such that `-(diagonal d * M + Mᵀ * diagonal d)` is positive definite. -/
def IsLyapunovDiagStable (M : Matrix ι ι ℝ) : Prop :=
  ∃ d : ι → ℝ, (∀ i, 0 < d i) ∧ (-(diagonal d * M + Mᵀ * diagonal d)).PosDef

/-- Definitional expansion of `Matrix.IsLyapunovDiagStable`. -/
theorem isLyapunovDiagStable_def (M : Matrix ι ι ℝ) :
    M.IsLyapunovDiagStable ↔
      ∃ d : ι → ℝ, (∀ i, 0 < d i) ∧ (-(diagonal d * M + Mᵀ * diagonal d)).PosDef := by
  rfl

/-- Unfolding characterization of `Matrix.IsLyapunovDiagStable`. -/
@[simp, grind =]
theorem isLyapunovDiagStable_iff {M : Matrix ι ι ℝ} :
    M.IsLyapunovDiagStable ↔
      ∃ d : ι → ℝ, (∀ i, 0 < d i) ∧ (-(diagonal d * M + Mᵀ * diagonal d)).PosDef := by
  rfl

/-- Any matrix `M` for which `-(M + Mᵀ)` is positive definite is Lyapunov diagonally stable with
unit diagonal weights `d = 1`. -/
theorem isLyapunovDiagStable_of_neg_add_transpose_posDef {M : Matrix ι ι ℝ}
    (h : (-(M + Mᵀ)).PosDef) : M.IsLyapunovDiagStable := by
  refine ⟨fun _ ↦ 1, fun _ ↦ zero_lt_one, ?_⟩
  have hd : diagonal (fun _ : ι ↦ (1 : ℝ)) = 1 := diagonal_one
  rwa [hd, Matrix.one_mul, Matrix.mul_one]

/-- Any matrix `M` whose negated symmetric part `-M - Mᵀ` is positive definite is Lyapunov
diagonally stable. -/
theorem isLyapunovDiagStable_of_posDef_symm_part {M : Matrix ι ι ℝ}
    (h : (-M - Mᵀ).PosDef) : M.IsLyapunovDiagStable := by
  apply isLyapunovDiagStable_of_neg_add_transpose_posDef
  have heq : -(M + Mᵀ) = -M - Mᵀ := by ext i j; simp [sub_eq_add_neg, add_comm]
  rwa [heq]

/-- The negative identity matrix `-1` on any finite index type is Lyapunov diagonally stable. -/
theorem isLyapunovDiagStable_neg_one (n : Type*) [Fintype n] [DecidableEq n] :
    (-1 : Matrix n n ℝ).IsLyapunovDiagStable := by
  apply isLyapunovDiagStable_of_neg_add_transpose_posDef
  have heq : -((-1 : Matrix n n ℝ) + (-1)ᵀ) = diagonal (fun _ : n ↦ (2 : ℝ)) := by
    ext i j
    (by_cases hij : i = j <;> simp [hij]); norm_num
  rw [heq]
  exact PosDef.diagonal fun _ ↦ two_pos

private lemma dotProduct_neg_diag_symm (M : Matrix ι ι ℝ) (d x : ι → ℝ) :
    x ⬝ᵥ ((-(diagonal d * M + Mᵀ * diagonal d)) *ᵥ x) =
      -2 * ∑ i : ι, d i * x i * (M *ᵥ x) i := by
  have hentry : ∀ i j : ι,
      (-(diagonal d * M + Mᵀ * diagonal d)) i j = -(d i * M i j + M j i * d j) := fun i j ↦ by
    simp [diagonal_mul, mul_diagonal]
  have hlhs :
      x ⬝ᵥ ((-(diagonal d * M + Mᵀ * diagonal d)) *ᵥ x) =
        -(∑ i : ι, ∑ j : ι, d i * x i * (M i j * x j)) -
          ∑ i : ι, ∑ j : ι, d j * x j * (M j i * x i) := by
    simp only [dotProduct, mulVec, hentry, Finset.mul_sum]
    rw [← Finset.sum_neg_distrib, sub_eq_add_neg, ← Finset.sum_neg_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hlhs, Finset.sum_comm (f := fun i j ↦ d j * x j * (M j i * x i))]
  have hfac :
      (∑ i : ι, ∑ j : ι, d i * x i * (M i j * x j)) =
        ∑ i : ι, d i * x i * (M *ᵥ x) i := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [mulVec, dotProduct, Finset.mul_sum]
  rw [hfac]
  ring

/-- Principal submatrices along injective index maps preserve `Matrix.IsLyapunovDiagStable`. -/
theorem IsLyapunovDiagStable.submatrix [Fintype κ] [DecidableEq κ] {M : Matrix ι ι ℝ}
    (hM : M.IsLyapunovDiagStable) {e : κ → ι} (he : Function.Injective e) :
    (M.submatrix e e).IsLyapunovDiagStable := by
  obtain ⟨d, hd, hP⟩ := hM
  refine ⟨d ∘ e, fun k ↦ hd (e k), ?_⟩
  have hsub :
      -(diagonal (d ∘ e) * M.submatrix e e + (M.submatrix e e)ᵀ * diagonal (d ∘ e)) =
        (-(diagonal d * M + Mᵀ * diagonal d)).submatrix e e := by
    ext k l
    simp [diagonal_mul, mul_diagonal]
  rw [hsub]
  exact hP.submatrix he

/-- If `M` is Lyapunov diagonally stable, then `-M` is a P-matrix. -/
theorem IsLyapunovDiagStable.neg_isPMatrix {M : Matrix ι ι ℝ}
    (hM : M.IsLyapunovDiagStable) : (-M).IsPMatrix := by
  obtain ⟨d, hd, hP⟩ := hM
  refine isPMatrix_iff_forall_exists_mul_mulVec_pos.mpr fun x hx ↦ ?_
  have hquad : 0 < x ⬝ᵥ ((-(diagonal d * M + Mᵀ * diagonal d)) *ᵥ x) := by
    simpa using hP.re_dotProduct_pos hx
  rw [dotProduct_neg_diag_symm] at hquad
  have hsum :
      (0 : ℝ) < ∑ i : ι, 2 * d i * (x i * ((-M) *ᵥ x) i) := by
    have heq :
        (∑ i : ι, 2 * d i * (x i * ((-M) *ᵥ x) i)) =
          -2 * ∑ i : ι, d i * x i * (M *ᵥ x) i := by
      simp_rw [neg_mulVec, Pi.neg_apply]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    rwa [heq]
  by_contra hno
  push Not at hno
  have hle : (∑ i : ι, 2 * d i * (x i * ((-M) *ᵥ x) i)) ≤ 0 :=
    Finset.sum_nonpos fun i _ ↦ mul_nonpos_of_nonneg_of_nonpos (by linarith [hd i]) (hno i)
  linarith

/-- Every diagonal entry of a Lyapunov diagonally stable matrix is strictly negative. -/
theorem IsLyapunovDiagStable.diag_neg {M : Matrix ι ι ℝ}
    (hM : M.IsLyapunovDiagStable) (i : ι) : M i i < 0 := by
  have h := hM.neg_isPMatrix.diag_pos i
  simpa using h

/-- For every Lyapunov diagonally stable matrix `M` and vector `q : ι → ℝ`, the linear
complementarity problem `LCP(-M, q)` admits a unique solution. -/
theorem IsLyapunovDiagStable.existsUnique_isLCPSolution {M : Matrix ι ι ℝ}
    (hM : M.IsLyapunovDiagStable) (q : ι → ℝ) :
    ∃! x : ι → ℝ, Complementarity.IsLCPSolution (-M) q x :=
  hM.neg_isPMatrix.existsUnique_isLCPSolution q

/-- Sharpness witness on `Fin 2`: a `2 × 2` real matrix with strictly negative diagonal entries
need not be Lyapunov diagonally stable. -/
theorem exists_not_isLyapunovDiagStable_of_diag_neg_fin_two :
    ∃ M : Matrix (Fin 2) (Fin 2) ℝ, (∀ i, M i i < 0) ∧ ¬ M.IsLyapunovDiagStable := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(-1 : ℝ), 2], ![2, -1]]
  refine ⟨M, Fin.forall_fin_two.mpr ⟨by norm_num [M], by norm_num [M]⟩, fun hM ↦ ?_⟩
  have hdet : 0 < (-M).det := hM.neg_isPMatrix.det_pos
  rw [Matrix.det_fin_two] at hdet
  norm_num [M] at hdet

end DiagStable

end Matrix

/-! ### Generalized Lotka–Volterra vector field, equilibria, and Volterra Lyapunov function -/

namespace ODE

section Definitions

variable {ι : Type*} [Fintype ι]

/-- Generalized Lotka–Volterra vector field `y_i (r_i + (M y)_i)` with intrinsic growth rates
`r : ι → ℝ` and interaction matrix `M : Matrix ι ι ℝ`. -/
def generalizedLotkaVolterraField (r : ι → ℝ) (M : Matrix ι ι ℝ) (y : ι → ℝ) : ι → ℝ :=
  fun i ↦ y i * (r i + (M *ᵥ y) i)

/-- Definitional expansion of `ODE.generalizedLotkaVolterraField`. -/
theorem generalizedLotkaVolterraField_def (r : ι → ℝ) (M : Matrix ι ι ℝ) (y : ι → ℝ) :
    generalizedLotkaVolterraField r M y = fun i ↦ y i * (r i + (M *ᵥ y) i) := by
  rfl

/-- Coordinate evaluation of `ODE.generalizedLotkaVolterraField`. -/
@[simp, grind =]
theorem generalizedLotkaVolterraField_apply (r : ι → ℝ) (M : Matrix ι ι ℝ) (y : ι → ℝ) (i : ι) :
    generalizedLotkaVolterraField r M y i = y i * (r i + (M *ᵥ y) i) := by
  rfl

/-- A nonnegative state `y : ι → ℝ` is a **feasible Lotka–Volterra equilibrium** if every
coordinate of `generalizedLotkaVolterraField r M y` vanishes. -/
def IsLotkaVolterraEquilibrium (r : ι → ℝ) (M : Matrix ι ι ℝ) (y : ι → ℝ) : Prop :=
  (∀ i, 0 ≤ y i) ∧ ∀ i, generalizedLotkaVolterraField r M y i = 0

/-- Definitional expansion of `ODE.IsLotkaVolterraEquilibrium`. -/
theorem isLotkaVolterraEquilibrium_def (r : ι → ℝ) (M : Matrix ι ι ℝ) (y : ι → ℝ) :
    IsLotkaVolterraEquilibrium r M y ↔
      (∀ i, 0 ≤ y i) ∧ ∀ i, generalizedLotkaVolterraField r M y i = 0 := by
  rfl

/-- Unfolding characterization of `ODE.IsLotkaVolterraEquilibrium`. -/
@[simp, grind =]
theorem isLotkaVolterraEquilibrium_iff {r : ι → ℝ} {M : Matrix ι ι ℝ} {y : ι → ℝ} :
    IsLotkaVolterraEquilibrium r M y ↔
      (∀ i, 0 ≤ y i) ∧ ∀ i, y i * (r i + (M *ᵥ y) i) = 0 := by
  rfl

/-- A state `y : ι → ℝ` is a **non-invadable (saturated) Lotka–Volterra equilibrium** if `y`
solves the linear complementarity problem `LCP(-M, -r)`, so missing species have nonpositive
per-capita invasion rate `r i + (M *ᵥ y) i ≤ 0`. -/
def IsNonInvadableLVEquilibrium (r : ι → ℝ) (M : Matrix ι ι ℝ) (y : ι → ℝ) : Prop :=
  Complementarity.IsLCPSolution (-M) (-r) y

/-- Definitional expansion of `ODE.IsNonInvadableLVEquilibrium`. -/
theorem isNonInvadableLVEquilibrium_def (r : ι → ℝ) (M : Matrix ι ι ℝ) (y : ι → ℝ) :
    IsNonInvadableLVEquilibrium r M y ↔ Complementarity.IsLCPSolution (-M) (-r) y := by
  rfl

/-- Explicit complementarity inequalities characterizing `ODE.IsNonInvadableLVEquilibrium`. -/
@[simp, grind =]
theorem isNonInvadableLVEquilibrium_iff {r : ι → ℝ} {M : Matrix ι ι ℝ} {y : ι → ℝ} :
    IsNonInvadableLVEquilibrium r M y ↔
      (∀ i, 0 ≤ y i) ∧ (∀ i, r i + (M *ᵥ y) i ≤ 0) ∧ ∀ i, y i * (r i + (M *ᵥ y) i) = 0 := by
  rw [isNonInvadableLVEquilibrium_def, Complementarity.isLCPSolution_iff]
  refine and_congr_right fun _ ↦ and_congr ?_ ?_
  · refine forall_congr' fun i ↦ ?_
    simp only [Matrix.neg_mulVec, Pi.add_apply, Pi.neg_apply]
    constructor <;> intro h <;> linarith
  · refine forall_congr' fun i ↦ ?_
    simp only [Matrix.neg_mulVec, Pi.add_apply, Pi.neg_apply]
    have heq : y i * (-(M *ᵥ y) i + -r i) = -(y i * (r i + (M *ᵥ y) i)) := by ring
    rw [heq, neg_eq_zero]

/-- Every non-invadable Lotka–Volterra equilibrium is a feasible Lotka–Volterra equilibrium. -/
theorem IsNonInvadableLVEquilibrium.isLotkaVolterraEquilibrium
    {r : ι → ℝ} {M : Matrix ι ι ℝ} {y : ι → ℝ} (hy : IsNonInvadableLVEquilibrium r M y) :
    IsLotkaVolterraEquilibrium r M y := by
  obtain ⟨h1, _, h3⟩ := isNonInvadableLVEquilibrium_iff.mp hy
  exact isLotkaVolterraEquilibrium_iff.mpr ⟨h1, h3⟩

/-- The **Volterra–Goh logarithmic Lyapunov function** relative to positive weights `d` and a
nonnegative reference equilibrium `yStar`, reducing to `d i * y i` on boundary coordinates where
`yStar i = 0`. -/
noncomputable def volterraLyapunovFun (d yStar y : ι → ℝ) : ℝ :=
  ∑ i : ι, d i * ((y i - yStar i) -
    yStar i * Real.log (y i / (if yStar i = 0 then 1 else yStar i)))

/-- Definitional expansion of `ODE.volterraLyapunovFun`. -/
theorem volterraLyapunovFun_def (d yStar y : ι → ℝ) :
    volterraLyapunovFun d yStar y =
      ∑ i : ι, d i * ((y i - yStar i) -
        yStar i * Real.log (y i / (if yStar i = 0 then 1 else yStar i))) := by
  rfl

end Definitions

/-! ### Scalar Volterra integrand estimates, quadratic coercivity, and Barbalat vanishing -/

section LyapunovHelpers

private noncomputable def volterraTerm (a s : ℝ) : ℝ :=
  (s - a) - a * Real.log (s / (if a = 0 then 1 else a))

private lemma volterraTerm_nonneg {a s : ℝ} (ha : 0 ≤ a) (hs : 0 < s) :
    0 ≤ volterraTerm a s := by
  by_cases ha0 : a = 0
  · simp [volterraTerm, ha0, hs.le]
  · have hapos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
    simp only [volterraTerm, ha0, ↓reduceIte]
    have hlog := Real.log_le_sub_one_of_pos (div_pos hs hapos)
    have hmul : a * Real.log (s / a) ≤ a * (s / a - 1) :=
      mul_le_mul_of_nonneg_left hlog hapos.le
    have hdiv : a * (s / a - 1) = s - a := by field_simp
    linarith

private lemma volterraTerm_eq_zero_iff {a s : ℝ} (ha : 0 ≤ a) (hs : 0 < s) :
    volterraTerm a s = 0 ↔ s = a := by
  refine ⟨fun h0 ↦ ?_, fun hsa ↦ ?_⟩
  · by_cases ha0 : a = 0
    · simp [volterraTerm, ha0] at h0
      linarith
    · have hapos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      by_contra hne
      have hdiv_ne : s / a ≠ 1 := fun h1 ↦ hne ((div_eq_one_iff_eq ha0).mp h1)
      have hlt := Real.log_lt_sub_one_of_pos (div_pos hs hapos) hdiv_ne
      have hmul : a * Real.log (s / a) < a * (s / a - 1) :=
        mul_lt_mul_of_pos_left hlt hapos
      have hdiv : a * (s / a - 1) = s - a := by field_simp
      simp only [volterraTerm, ha0, ↓reduceIte] at h0
      linarith
  · subst hsa
    by_cases hs0 : s = 0
    · linarith
    · simp [volterraTerm, hs0]

private lemma le_two_mul_volterraTerm {a s : ℝ} (ha : 0 ≤ a) (hs : 0 < s) :
    s ≤ 2 * volterraTerm a s + 2 * a * (1 + Real.log 2) := by
  by_cases ha0 : a = 0
  · simp [volterraTerm, ha0]
    linarith
  · have hapos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
    have ht : 0 < s / (2 * a) := div_pos hs (mul_pos two_pos hapos)
    have hdecomp : s / a = 2 * (s / (2 * a)) := by field_simp
    have hlog : Real.log (s / a) ≤ Real.log 2 + s / (2 * a) := by
      rw [hdecomp, Real.log_mul two_ne_zero ht.ne']
      linarith [Real.log_le_sub_one_of_pos ht]
    have hmul : a * Real.log (s / a) ≤ a * Real.log 2 + s / 2 := by
      have hm := mul_le_mul_of_nonneg_left hlog hapos.le
      have hcancel : a * (Real.log 2 + s / (2 * a)) = a * Real.log 2 + s / 2 := by
        field_simp
      linarith
    simp only [volterraTerm, ha0, ↓reduceIte]
    linarith

/-- The Volterra–Goh Lyapunov function is nonnegative on the positive orthant whenever `d ≥ 0` and
`yStar ≥ 0`. -/
theorem volterraLyapunovFun_nonneg {ι : Type*} [Fintype ι] {d yStar y : ι → ℝ}
    (hd : ∀ i, 0 ≤ d i) (hyStar : ∀ i, 0 ≤ yStar i) (hy : ∀ i, 0 < y i) :
    0 ≤ volterraLyapunovFun d yStar y :=
  Finset.sum_nonneg fun i _ ↦ mul_nonneg (hd i) (volterraTerm_nonneg (hyStar i) (hy i))

/-- For strictly positive weights `d > 0`, nonnegative `yStar`, and strictly positive `y > 0`,
`volterraLyapunovFun d yStar y = 0` holds if and only if `y = yStar`. -/
theorem volterraLyapunovFun_eq_zero_iff {ι : Type*} [Fintype ι] {d yStar y : ι → ℝ}
    (hd : ∀ i, 0 < d i) (hyStar : ∀ i, 0 ≤ yStar i) (hy : ∀ i, 0 < y i) :
    volterraLyapunovFun d yStar y = 0 ↔ y = yStar := by
  change (∑ i : ι, d i * volterraTerm (yStar i) (y i)) = 0 ↔ y = yStar
  rw [Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
    mul_nonneg (hd i).le (volterraTerm_nonneg (hyStar i) (hy i))]
  refine ⟨fun h ↦ funext fun i ↦ ?_, fun h i _ ↦ ?_⟩
  · have hi := mul_eq_zero.mp (h i (Finset.mem_univ i))
    exact (volterraTerm_eq_zero_iff (hyStar i) (hy i)).mp (hi.resolve_left (hd i).ne')
  · subst h
    rw [(volterraTerm_eq_zero_iff (hyStar i) (hy i)).mpr rfl, mul_zero]

private lemma coord_le_of_volterraLyapunovFun_le {ι : Type*} [Fintype ι] {d yStar y : ι → ℝ}
    (hd : ∀ i, 0 < d i) (hyStar : ∀ i, 0 ≤ yStar i) (hy : ∀ i, 0 < y i) {V₀ : ℝ}
    (hV : volterraLyapunovFun d yStar y ≤ V₀) (i : ι) :
    y i ≤ 2 * (V₀ / d i + yStar i * (1 + Real.log 2)) := by
  have hsingle : d i * volterraTerm (yStar i) (y i) ≤ V₀ := by
    refine le_trans ?_ hV
    exact Finset.single_le_sum
      (fun j _ ↦ mul_nonneg (hd j).le (volterraTerm_nonneg (hyStar j) (hy j)))
      (Finset.mem_univ i)
  have hterm : volterraTerm (yStar i) (y i) ≤ V₀ / d i :=
    (le_div_iff₀ (hd i)).mpr (by linarith)
  linarith [le_two_mul_volterraTerm (hyStar i) (hy i)]

private lemma hasDerivWithinAt_volterraLyapunovFun {ι : Type*} [Fintype ι]
    (d yStar r : ι → ℝ) (M : Matrix ι ι ℝ) {y : ℝ → ι → ℝ} {S : Set ℝ} {t : ℝ}
    (hpos : ∀ i, 0 < y t i)
    (hderiv : HasDerivWithinAt y (generalizedLotkaVolterraField r M (y t)) S t) :
    HasDerivWithinAt (fun s ↦ volterraLyapunovFun d yStar (y s))
      (∑ i : ι, d i * (y t i - yStar i) * (r i + (M *ᵥ y t) i)) S t := by
  have hcoord := hasDerivWithinAt_pi.mp hderiv
  change HasDerivWithinAt
    (fun s ↦ ∑ i : ι, d i * volterraTerm (yStar i) (y s i)) _ S t
  refine HasDerivWithinAt.fun_sum fun i _ ↦ ?_
  let c : ℝ := if yStar i = 0 then 1 else yStar i
  have hc : c ≠ 0 := by
    dsimp [c]
    split_ifs with h0
    · exact one_ne_zero
    · exact h0
  have hdiv : HasDerivWithinAt (fun s ↦ y s i / c)
      (generalizedLotkaVolterraField r M (y t) i / c) S t :=
    (hcoord i).div_const c
  have hlog : HasDerivWithinAt (fun s ↦ Real.log (y s i / c))
      ((generalizedLotkaVolterraField r M (y t) i / c) / (y t i / c)) S t :=
    hdiv.log (div_ne_zero (hpos i).ne' hc)
  have hterm : HasDerivWithinAt (fun s ↦ volterraTerm (yStar i) (y s i))
      (generalizedLotkaVolterraField r M (y t) i -
        yStar i * ((generalizedLotkaVolterraField r M (y t) i / c) / (y t i / c))) S t :=
    ((hcoord i).sub_const (yStar i)).sub (hlog.const_mul (yStar i))
  have hval :
      d i * (generalizedLotkaVolterraField r M (y t) i -
          yStar i * ((generalizedLotkaVolterraField r M (y t) i / c) / (y t i / c))) =
        d i * (y t i - yStar i) * (r i + (M *ᵥ y t) i) := by
    rw [div_div_div_cancel_right₀ hc, generalizedLotkaVolterraField_apply,
      mul_div_cancel_left₀ _ (hpos i).ne']
    ring
  simpa only [hval] using hterm.const_mul (d i)

private lemma lyapunovDeriv_le_quadForm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {d yStar r : ι → ℝ} {M : Matrix ι ι ℝ} (hd : ∀ i, 0 < d i)
    (hyStar : Complementarity.IsLCPSolution (-M) (-r) yStar) {z : ι → ℝ} (hz : ∀ i, 0 < z i) :
    (∑ i : ι, d i * (z i - yStar i) * (r i + (M *ᵥ z) i)) ≤
      -(1 / 2 : ℝ) *
        ((z - yStar) ⬝ᵥ ((-(Matrix.diagonal d * M + Mᵀ * Matrix.diagonal d)) *ᵥ (z - yStar))) := by
  obtain ⟨_, hinv, hcomp⟩ := isNonInvadableLVEquilibrium_iff.mp hyStar
  have hsplit :
      (∑ i : ι, d i * (z i - yStar i) * (r i + (M *ᵥ z) i)) =
        (∑ i : ι, d i * (z i - yStar i) * (r i + (M *ᵥ yStar) i)) +
          ∑ i : ι, d i * (z i - yStar i) * (M *ᵥ (z - yStar)) i := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hm : (M *ᵥ z) i = (M *ᵥ yStar) i + (M *ᵥ (z - yStar)) i := by
      rw [Matrix.mulVec_sub, Pi.sub_apply]
      ring
    rw [hm]
    ring
  have hfirst : (∑ i : ι, d i * (z i - yStar i) * (r i + (M *ᵥ yStar) i)) ≤ 0 := by
    refine Finset.sum_nonpos fun i _ ↦ ?_
    have hi : (z i - yStar i) * (r i + (M *ᵥ yStar) i) = z i * (r i + (M *ᵥ yStar) i) := by
      calc (z i - yStar i) * (r i + (M *ᵥ yStar) i)
          = z i * (r i + (M *ᵥ yStar) i) - yStar i * (r i + (M *ᵥ yStar) i) := sub_mul _ _ _
        _ = z i * (r i + (M *ᵥ yStar) i) := by rw [hcomp i, sub_zero]
    rw [mul_assoc, hi]
    exact mul_nonpos_of_nonneg_of_nonpos (hd i).le
      (mul_nonpos_of_nonneg_of_nonpos (hz i).le (hinv i))
  rw [hsplit, Matrix.dotProduct_neg_diag_symm]
  have hsec :
      -(1 / 2 : ℝ) * (-2 * ∑ i : ι, d i * (z - yStar) i * (M *ᵥ (z - yStar)) i) =
        ∑ i : ι, d i * (z i - yStar i) * (M *ᵥ (z - yStar)) i := by
    simp only [Pi.sub_apply]
    ring
  linarith

private lemma posDef_exists_quadForm_lower_bound {ι : Type*} [Fintype ι]
    {P : Matrix ι ι ℝ} (hP : P.PosDef) :
    ∃ α : ℝ, 0 < α ∧ ∀ v : ι → ℝ, α * ∑ i : ι, (v i) ^ 2 ≤ v ⬝ᵥ (P *ᵥ v) := by
  classical
  by_cases hι : Nonempty ι
  · let S : Set (EuclideanSpace ℝ ι) := Metric.sphere 0 1
    obtain ⟨i₀⟩ := hι
    have hS_ne : S.Nonempty := by
      refine ⟨EuclideanSpace.single i₀ 1, ?_⟩
      simp [S]
    let q : EuclideanSpace ℝ ι → ℝ := fun w ↦ w.ofLp ⬝ᵥ (P *ᵥ w.ofLp)
    have hq_cont : Continuous q := by
      have hofLp : Continuous fun w : EuclideanSpace ℝ ι ↦ w.ofLp :=
        PiLp.continuous_ofLp 2 fun _ : ι ↦ ℝ
      refine continuous_finsetSum _ fun i _ ↦ ?_
      refine ((continuous_apply i).comp hofLp).mul (continuous_finsetSum _ fun j _ ↦ ?_)
      exact continuous_const.mul ((continuous_apply j).comp hofLp)
    obtain ⟨w₀, hw₀_mem, hw₀_min⟩ :=
      (isCompact_sphere (0 : EuclideanSpace ℝ ι) 1).exists_isMinOn hS_ne hq_cont.continuousOn
    have hw₀_norm : ‖w₀‖ = 1 := by simpa [S] using hw₀_mem
    have hw₀_ne : w₀.ofLp ≠ 0 := by
      intro h0
      have hw0 : w₀ = 0 := by ext i; exact congrFun h0 i
      simp [hw0] at hw₀_norm
    have hα_pos : 0 < q w₀ := by simpa [q] using hP.re_dotProduct_pos hw₀_ne
    refine ⟨q w₀, hα_pos, fun v ↦ ?_⟩
    by_cases hv : v = 0
    · simp [hv]
    · let w : EuclideanSpace ℝ ι := WithLp.toLp 2 v
      have hw_ne : w ≠ 0 := fun h0 ↦ hv (funext fun i ↦ congrFun (congrArg WithLp.ofLp h0) i)
      have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
      let u : EuclideanSpace ℝ ι := ‖w‖⁻¹ • w
      have hu_mem : u ∈ S := by
        simp [S, u, norm_smul, inv_mul_cancel₀ hw_pos.ne']
      have hmin : q w₀ ≤ q u := hw₀_min hu_mem
      have hqu : q u = (‖w‖⁻¹) ^ 2 * (v ⬝ᵥ (P *ᵥ v)) := by
        have hu_ofLp : u.ofLp = ‖w‖⁻¹ • v := rfl
        simp only [q, hu_ofLp, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
        ring
      rw [hqu] at hmin
      have hmul := mul_le_mul_of_nonneg_left hmin (sq_nonneg ‖w‖)
      have hcancel : ‖w‖ ^ 2 * ((‖w‖⁻¹) ^ 2 * (v ⬝ᵥ (P *ᵥ v))) = v ⬝ᵥ (P *ᵥ v) := by
        field_simp [hw_pos.ne']
      rw [hcancel, mul_comm (‖w‖ ^ 2), EuclideanSpace.real_norm_sq_eq] at hmul
      exact hmul
  · rw [not_nonempty_iff] at hι
    refine ⟨1, zero_lt_one, fun v ↦ ?_⟩
    simp [Subsingleton.elim v 0]

private lemma tendsto_zero_of_lipschitz_of_integral_bdd {g g' : ℝ → ℝ} {L B : ℝ}
    (hg_nonneg : ∀ t : ℝ, 0 ≤ t → 0 ≤ g t)
    (hg_deriv : ∀ t : ℝ, 0 ≤ t → HasDerivWithinAt g (g' t) (Set.Ici 0) t)
    (hg'_bdd : ∀ t : ℝ, 0 ≤ t → |g' t| ≤ L)
    (hint_bdd : ∀ T : ℝ, 0 ≤ T → ∫ s in (0 : ℝ)..T, g s ≤ B) :
    Filter.Tendsto g Filter.atTop (nhds 0) := by
  have hg_cont : ContinuousOn g (Set.Ici 0) := fun t ht ↦ (hg_deriv t ht).continuousWithinAt
  let gExt : ℝ → ℝ := fun s ↦ g (max s 0)
  have hgExt_cont : Continuous gExt :=
    hg_cont.comp_continuous (continuous_id.max continuous_const) fun s ↦ le_max_right s 0
  have hgExt_nonneg : ∀ s : ℝ, 0 ≤ gExt s := fun s ↦ hg_nonneg (max s 0) (le_max_right s 0)
  let F : ℝ → ℝ := fun T ↦ ∫ s in (0 : ℝ)..T, gExt s
  have hF_mono : Monotone F := fun a b hab ↦ by
    have hadj := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
      (hgExt_cont.intervalIntegrable 0 a) (hgExt_cont.intervalIntegrable a b)
    have hnonneg : 0 ≤ ∫ s in a..b, gExt s :=
      intervalIntegral.integral_nonneg hab fun s _ ↦ hgExt_nonneg s
    dsimp [F]
    linarith
  have hF_bdd : BddAbove (Set.range F) := by
    refine ⟨max B 0, ?_⟩
    rintro _ ⟨T, rfl⟩
    by_cases hT : 0 ≤ T
    · have heq : F T = ∫ s in (0 : ℝ)..T, g s := by
        refine intervalIntegral.integral_congr fun s hs ↦ ?_
        rw [Set.uIcc_of_le hT] at hs
        simp [gExt, max_eq_left hs.1]
      exact (heq ▸ hint_bdd T hT).trans (le_max_left B 0)
    · push Not at hT
      have hF0 : F 0 = 0 := by simp [F]
      exact (hF_mono hT.le).trans (hF0.le.trans (le_max_right B 0))
  have hF_lim : Filter.Tendsto F Filter.atTop (nhds (⨆ T, F T)) :=
    tendsto_atTop_ciSup hF_mono hF_bdd
  let K : ℝ := max L 1
  have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_right L 1)
  have hlip : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → |g s - g t| ≤ K * |s - t| := by
    intro s t hs ht
    simpa [Real.norm_eq_abs] using
      (convex_Ici (0 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le hg_deriv
        (fun τ hτ ↦ (Real.norm_eq_abs (g' τ)).symm ▸ (hg'_bdd τ hτ).trans (le_max_left L 1))
        ht hs
  rw [Metric.tendsto_atTop]
  intro ε hε
  let δ : ℝ := ε / (2 * K)
  have hδ_pos : 0 < δ := div_pos hε (mul_pos two_pos hK_pos)
  have hdiff_lim : Filter.Tendsto (fun t ↦ F (t + δ) - F t) Filter.atTop (nhds 0) := by
    have hshift : Filter.Tendsto (fun t : ℝ ↦ t + δ) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_add_const_right Filter.atTop δ Filter.tendsto_id
    simpa only [Function.comp_def, sub_self] using (hF_lim.comp hshift).sub hF_lim
  obtain ⟨T₁, hT₁⟩ := Metric.tendsto_atTop.mp hdiff_lim (δ * (ε / 2))
    (mul_pos hδ_pos (half_pos hε))
  refine ⟨max T₁ 0, fun t ht ↦ ?_⟩
  have ht0 : 0 ≤ t := (le_max_right T₁ 0).trans ht
  have ht1 : T₁ ≤ t := (le_max_left T₁ 0).trans ht
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hg_nonneg t ht0)]
  by_contra hge
  push Not at hge
  have hlower : ∀ s ∈ Set.Icc t (t + δ), ε / 2 ≤ gExt s := by
    intro s hs
    have hs0 : 0 ≤ s := ht0.trans hs.1
    have hgs : gExt s = g s := by simp [gExt, max_eq_left hs0]
    have hdiff := hlip s t hs0 ht0
    have habs : |s - t| ≤ δ := by
      rw [abs_of_nonneg (sub_nonneg.mpr hs.1)]
      linarith [hs.2]
    have hKδ : K * |s - t| ≤ ε / 2 := by
      calc K * |s - t| ≤ K * δ := mul_le_mul_of_nonneg_left habs hK_pos.le
        _ = ε / 2 := by dsimp [δ]; field_simp [hK_pos.ne']
    rw [hgs]
    linarith [(abs_sub_le_iff.mp hdiff).2]
  have hint_ge : δ * (ε / 2) ≤ F (t + δ) - F t := by
    have hadj := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
      (hgExt_cont.intervalIntegrable 0 t) (hgExt_cont.intervalIntegrable t (t + δ))
    have hsub : F (t + δ) - F t = ∫ s in t..(t + δ), gExt s := by dsimp [F]; linarith
    rw [hsub]
    have hconst : ∫ _ in t..(t + δ), (ε / 2) = δ * (ε / 2) := by
      simp [smul_eq_mul]
      ring
    rw [← hconst]
    exact intervalIntegral.integral_mono_on (by linarith [hδ_pos] : t ≤ t + δ)
      intervalIntegrable_const (hgExt_cont.intervalIntegrable t (t + δ)) hlower
  have hsmall := hT₁ t ht1
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by linarith [mul_pos hδ_pos (half_pos hε)])] at hsmall
  linarith

end LyapunovHelpers

/-! ### Takeuchi–Adachi global convergence theorem -/

section GlobalStability

/-- **Takeuchi–Adachi global asymptotic stability theorem**: if `M` is Lyapunov diagonally stable
and `yStar` solves `LCP(-M, -r)`, then every strictly positive trajectory `y` of the generalized
Lotka–Volterra system on `[0, ∞)` converges to `yStar` as `t → +∞`. -/
theorem tendsto_lotkaVolterra_of_isLyapunovDiagStable {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.IsLyapunovDiagStable) {r yStar : ι → ℝ}
    (hyStar : Complementarity.IsLCPSolution (-M) (-r) yStar) {y : ℝ → ι → ℝ}
    (hpos : ∀ t : ℝ, 0 ≤ t → ∀ i, 0 < y t i)
    (hderiv : ∀ t : ℝ, 0 ≤ t →
      HasDerivWithinAt y (generalizedLotkaVolterraField r M (y t)) (Set.Ici 0) t) :
    Filter.Tendsto y Filter.atTop (nhds yStar) := by
  obtain ⟨d, hd, hP⟩ := hM
  obtain ⟨α, hα_pos, hα_quad⟩ := posDef_exists_quadForm_lower_bound hP
  have hyStar_nn : ∀ i, 0 ≤ yStar i := (isNonInvadableLVEquilibrium_iff.mp hyStar).1
  let V : ℝ → ℝ := fun t ↦ volterraLyapunovFun d yStar (y t)
  let V' : ℝ → ℝ := fun t ↦ ∑ i : ι, d i * (y t i - yStar i) * (r i + (M *ᵥ y t) i)
  let g : ℝ → ℝ := fun t ↦ ∑ i : ι, (y t i - yStar i) ^ 2
  have hy_cont : ContinuousOn y (Set.Ici 0) := fun t ht ↦ (hderiv t ht).continuousWithinAt
  have hg_cont : ContinuousOn g (Set.Ici 0) :=
    continuousOn_finsetSum _ fun i _ ↦
      (((continuous_apply i).comp_continuousOn hy_cont).sub continuousOn_const).pow 2
  let gExt : ℝ → ℝ := fun s ↦ g (max s 0)
  have hgExt_cont : Continuous gExt :=
    hg_cont.comp_continuous (continuous_id.max continuous_const) fun s ↦ le_max_right s 0
  let W : ℝ → ℝ := fun t ↦ V t + (α / 2) * ∫ s in (0 : ℝ)..t, gExt s
  have hW_deriv : ∀ t : ℝ, 0 ≤ t →
      HasDerivWithinAt W (V' t + (α / 2) * g t) (Set.Ici 0) t := by
    intro t ht
    have hV_d := hasDerivWithinAt_volterraLyapunovFun d yStar r M (hpos t ht) (hderiv t ht)
    have hInt_d : HasDerivAt (fun τ ↦ ∫ s in (0 : ℝ)..τ, gExt s) (gExt t) t :=
      intervalIntegral.integral_hasDerivAt_right (hgExt_cont.intervalIntegrable 0 t)
        (hgExt_cont.stronglyMeasurableAtFilter _ _) hgExt_cont.continuousAt
    have hgExt_t : gExt t = g t := by simp [gExt, max_eq_left ht]
    exact hV_d.add ((hgExt_t ▸ hInt_d.hasDerivWithinAt).const_mul (α / 2))
  have hW_nonpos : ∀ t : ℝ, 0 ≤ t → V' t + (α / 2) * g t ≤ 0 := by
    intro t ht
    have h1 := lyapunovDeriv_le_quadForm hd hyStar (hpos t ht)
    have h2 := hα_quad (y t - yStar)
    simp only [Pi.sub_apply] at h2
    have hmul : -(1 / 2 : ℝ) *
        ((y t - yStar) ⬝ᵥ ((-(Matrix.diagonal d * M + Mᵀ * Matrix.diagonal d)) *ᵥ (y t - yStar))) ≤
        -(α / 2) * g t := by
      dsimp [g]
      linarith
    dsimp [V']
    linarith
  have hW_anti : AntitoneOn W (Set.Ici 0) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
      (fun t ht ↦ (hW_deriv t ht).continuousWithinAt)
      (fun t ht ↦ (hW_deriv t (interior_subset ht)).mono interior_subset)
      (fun t ht ↦ hW_nonpos t (interior_subset ht))
  have hW0 : W 0 = V 0 := by simp [W]
  have hV_le : ∀ t : ℝ, 0 ≤ t → V t ≤ V 0 := by
    intro t ht
    have hInt_nn : 0 ≤ ∫ s in (0 : ℝ)..t, gExt s :=
      intervalIntegral.integral_nonneg ht fun s _ ↦
        Finset.sum_nonneg fun i _ ↦ sq_nonneg _
    have hWt : W t ≤ V 0 := hW0 ▸ hW_anti (le_rfl : (0 : ℝ) ≤ 0) ht ht
    dsimp [W] at hWt
    linarith [mul_nonneg (half_pos hα_pos).le hInt_nn]
  have hInt_le : ∀ T : ℝ, 0 ≤ T → ∫ s in (0 : ℝ)..T, g s ≤ (2 / α) * V 0 := by
    intro T hT
    have heq : ∫ s in (0 : ℝ)..T, g s = ∫ s in (0 : ℝ)..T, gExt s := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [Set.uIcc_of_le hT] at hs
      simp [gExt, max_eq_left hs.1]
    have hVT_nn : 0 ≤ V T :=
      volterraLyapunovFun_nonneg (fun i ↦ (hd i).le) hyStar_nn (hpos T hT)
    have hWT : W T ≤ V 0 := hW0 ▸ hW_anti (le_rfl : (0 : ℝ) ≤ 0) hT hT
    dsimp [W] at hWT
    rw [heq]
    have hmul : (α / 2) * ∫ s in (0 : ℝ)..T, gExt s ≤ V 0 := by linarith
    have hdiv : ∫ s in (0 : ℝ)..T, gExt s ≤ V 0 / (α / 2) :=
      (le_div_iff₀ (half_pos hα_pos)).mpr (by linarith)
    have hval : V 0 / (α / 2) = (2 / α) * V 0 := by field_simp [hα_pos.ne']
    linarith
  let C : ℝ := 1 + ∑ i : ι, (2 * (V 0 / d i + yStar i * (1 + Real.log 2)) + yStar i)
  have hy_bdd : ∀ t : ℝ, 0 ≤ t → ∀ i : ι, y t i ≤ C ∧ yStar i ≤ C := by
    intro t ht i
    have hterm_nn : ∀ j : ι, 0 ≤ 2 * (V 0 / d j + yStar j * (1 + Real.log 2)) + yStar j := by
      intro j
      have hV0_nn : 0 ≤ V 0 :=
        volterraLyapunovFun_nonneg (fun k ↦ (hd k).le) hyStar_nn (hpos 0 le_rfl)
      have hlog2 : 0 ≤ 1 + Real.log 2 := by linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)]
      have hdj := hd j
      have hyj := hyStar_nn j
      positivity
    have hsum_le :
        2 * (V 0 / d i + yStar i * (1 + Real.log 2)) + yStar i ≤ C := by
      dsimp [C]
      linarith [Finset.single_le_sum (fun j _ ↦ hterm_nn j) (Finset.mem_univ i)]
    have hyi := coord_le_of_volterraLyapunovFun_le hd hyStar_nn (hpos t ht) (hV_le t ht) i
    have hV0_nn : 0 ≤ V 0 :=
      volterraLyapunovFun_nonneg (fun k ↦ (hd k).le) hyStar_nn (hpos 0 le_rfl)
    have hlog2 : 0 ≤ 1 + Real.log 2 := by linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)]
    have hpart_nn : 0 ≤ 2 * (V 0 / d i + yStar i * (1 + Real.log 2)) := by
      have hdi := hd i
      have hyi_nn := hyStar_nn i
      positivity
    exact ⟨by linarith [hyStar_nn i], by linarith⟩
  let g' : ℝ → ℝ := fun t ↦
    ∑ i : ι, 2 * (y t i - yStar i) * generalizedLotkaVolterraField r M (y t) i
  have hg_deriv : ∀ t : ℝ, 0 ≤ t → HasDerivWithinAt g (g' t) (Set.Ici 0) t := by
    intro t ht
    have hcoord := hasDerivWithinAt_pi.mp (hderiv t ht)
    refine HasDerivWithinAt.fun_sum fun i _ ↦ ?_
    have hsub := (hcoord i).sub_const (yStar i)
    have hmul := hsub.fun_mul hsub
    have hfn : (fun s ↦ (y s i - yStar i) ^ 2) =
        fun s ↦ (y s i - yStar i) * (y s i - yStar i) := by ext s; ring
    have hd_eq :
        generalizedLotkaVolterraField r M (y t) i * (y t i - yStar i) +
            (y t i - yStar i) * generalizedLotkaVolterraField r M (y t) i =
          2 * (y t i - yStar i) * generalizedLotkaVolterraField r M (y t) i := by ring
    rwa [← hfn, hd_eq] at hmul
  let L : ℝ := ∑ i : ι, 2 * C * (C * (|r i| + ∑ j : ι, |M i j| * C))
  have hg'_bdd : ∀ t : ℝ, 0 ≤ t → |g' t| ≤ L := by
    intro t ht
    have hC_nn : 0 ≤ C := by
      by_cases hι : Nonempty ι
      · obtain ⟨i₀⟩ := hι
        linarith [(hpos 0 le_rfl i₀).le, (hy_bdd 0 le_rfl i₀).1]
      · rw [not_nonempty_iff] at hι
        simp [C]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    obtain ⟨hyC, hysC⟩ := hy_bdd t ht i
    have hdiff_abs : |y t i - yStar i| ≤ C :=
      abs_le.mpr ⟨by linarith [(hpos t ht i).le], by linarith [hyStar_nn i]⟩
    have hy_abs : |y t i| ≤ C := by rw [abs_of_pos (hpos t ht i)]; exact hyC
    have hMy_abs : |(M *ᵥ y t) i| ≤ ∑ j : ι, |M i j| * C := by
      rw [Matrix.mulVec, dotProduct]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
      rw [abs_mul, abs_of_pos (hpos t ht j)]
      exact mul_le_mul_of_nonneg_left (hy_bdd t ht j).1 (abs_nonneg _)
    have hfield_abs :
        |generalizedLotkaVolterraField r M (y t) i| ≤ C * (|r i| + ∑ j : ι, |M i j| * C) := by
      rw [generalizedLotkaVolterraField_apply, abs_mul]
      refine mul_le_mul hy_abs ((abs_add_le _ _).trans (by linarith)) (abs_nonneg _) hC_nn
    rw [abs_mul, abs_mul, abs_of_nonneg (zero_le_two : (0 : ℝ) ≤ 2)]
    refine mul_le_mul ?_ hfield_abs (abs_nonneg _) (by positivity)
    exact mul_le_mul_of_nonneg_left hdiff_abs zero_le_two
  have hg_zero : Filter.Tendsto g Filter.atTop (nhds 0) :=
    tendsto_zero_of_lipschitz_of_integral_bdd
      (fun t _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hg_deriv hg'_bdd hInt_le
  rw [tendsto_pi_nhds]
  intro i
  have hsq_zero : Filter.Tendsto (fun t ↦ (y t i - yStar i) ^ 2) Filter.atTop (nhds 0) :=
    squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
      (Filter.Eventually.of_forall fun t ↦
        Finset.single_le_sum (fun j _ ↦ sq_nonneg (y t j - yStar j)) (Finset.mem_univ i))
      hg_zero
  have hrt : Filter.Tendsto (fun t ↦ Real.sqrt ((y t i - yStar i) ^ 2))
      Filter.atTop (nhds 0) := by
    simpa only [Function.comp_def, Real.sqrt_zero] using
      Real.continuous_sqrt.continuousAt.tendsto.comp hsq_zero
  have habs : Filter.Tendsto (fun t ↦ |y t i - yStar i|) Filter.atTop (nhds 0) := by
    simpa only [Real.sqrt_sq_eq_abs] using hrt
  rw [Metric.tendsto_atTop] at habs ⊢
  intro ε hε
  obtain ⟨T₀, hT₀⟩ := habs ε hε
  exact ⟨T₀, fun t ht ↦ by simpa [Real.dist_eq] using hT₀ t ht⟩

end GlobalStability

/-! ### Global forward positive solution via truncated log-coordinates -/

section GlobalSolution

private noncomputable def lvBoundConst {ι : Type*} [Fintype ι] (d yStar y₀ : ι → ℝ) : ℝ :=
  1 + ∑ i : ι,
    (2 * (max (volterraLyapunovFun d yStar y₀) 0 / d i + yStar i * (1 + Real.log 2)) + |y₀ i|)

private lemma lvBoundConst_pos {ι : Type*} [Fintype ι] {d yStar y₀ : ι → ℝ}
    (hd : ∀ i, 0 < d i) (hyStar : ∀ i, 0 ≤ yStar i) :
    0 < lvBoundConst d yStar y₀ := by
  have hlog2 : 0 ≤ 1 + Real.log 2 := by linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)]
  have hsum : 0 ≤ ∑ i : ι,
      (2 * (max (volterraLyapunovFun d yStar y₀) 0 / d i +
        yStar i * (1 + Real.log 2)) + |y₀ i|) :=
    Finset.sum_nonneg fun i _ ↦ by
      have hdi := hd i
      have hyi := hyStar i
      positivity
  dsimp [lvBoundConst]
  linarith

private lemma lt_lvBoundConst_of_le {ι : Type*} [Fintype ι] {d yStar y₀ z : ι → ℝ}
    (hd : ∀ i, 0 < d i) (hyStar : ∀ i, 0 ≤ yStar i) (hz : ∀ i, 0 < z i)
    (hV : volterraLyapunovFun d yStar z ≤ max (volterraLyapunovFun d yStar y₀) 0) (i : ι) :
    z i < lvBoundConst d yStar y₀ := by
  have hlog2 : 0 ≤ 1 + Real.log 2 := by linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)]
  have hzi := coord_le_of_volterraLyapunovFun_le hd hyStar hz hV i
  have hterm_nn : ∀ j : ι,
      0 ≤ 2 * (max (volterraLyapunovFun d yStar y₀) 0 / d j +
        yStar j * (1 + Real.log 2)) + |y₀ j| := fun j ↦ by
    have hdj := hd j
    have hyj := hyStar j
    positivity
  have hle := Finset.single_le_sum (fun j _ ↦ hterm_nn j) (Finset.mem_univ i)
  dsimp [lvBoundConst]
  linarith [abs_nonneg (y₀ i)]

private lemma init_lt_lvBoundConst {ι : Type*} [Fintype ι] {d yStar y₀ : ι → ℝ}
    (hd : ∀ i, 0 < d i) (hyStar : ∀ i, 0 ≤ yStar i) (i : ι) :
    y₀ i < lvBoundConst d yStar y₀ := by
  have hlog2 : 0 ≤ 1 + Real.log 2 := by linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)]
  have hterm_nn : ∀ j : ι,
      0 ≤ 2 * (max (volterraLyapunovFun d yStar y₀) 0 / d j +
        yStar j * (1 + Real.log 2)) + |y₀ j| := fun j ↦ by
    have hdj := hd j
    have hyj := hyStar j
    positivity
  have hle := Finset.single_le_sum (fun j _ ↦ hterm_nn j) (Finset.mem_univ i)
  have hpart_nn : 0 ≤ 2 * (max (volterraLyapunovFun d yStar y₀) 0 / d i +
      yStar i * (1 + Real.log 2)) := by
    have hdi := hd i
    have hyi := hyStar i
    positivity
  dsimp [lvBoundConst]
  linarith [le_abs_self (y₀ i)]

private noncomputable def truncLogField {ι : Type*} [Fintype ι]
    (r : ι → ℝ) (M : Matrix ι ι ℝ) (B : ℝ) (u : ι → ℝ) : ι → ℝ :=
  fun i ↦ r i + ∑ j : ι, M i j * min (Real.exp (u j)) B

private lemma lipschitzWith_min_exp {B : ℝ} (hB : 0 < B) :
    LipschitzWith ⟨B, hB.le⟩ (fun s : ℝ ↦ min (Real.exp s) B) := by
  refine LipschitzWith.of_dist_le_mul fun s₁ s₂ ↦ ?_
  have hmin_eq : ∀ s : ℝ, min (Real.exp s) B = Real.exp (min s (Real.log B)) := fun s ↦ by
    conv_lhs => rw [← Real.exp_log hB]
    exact (Real.exp_monotone.map_min).symm
  rw [hmin_eq s₁, hmin_eq s₂, Real.dist_eq, Real.dist_eq]
  have hmvt :
      |Real.exp (min s₁ (Real.log B)) - Real.exp (min s₂ (Real.log B))| ≤
        B * |min s₁ (Real.log B) - min s₂ (Real.log B)| := by
    simpa [Real.norm_eq_abs] using
      (convex_Iic (Real.log B)).norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun x _ ↦ (Real.hasDerivAt_exp x).hasDerivWithinAt)
        (fun x hx ↦ by
          rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos x)]
          exact (Real.exp_le_exp.mpr hx).trans (Real.exp_log hB).le)
        (min_le_right s₂ (Real.log B)) (min_le_right s₁ (Real.log B))
  have hmin_dist : |min s₁ (Real.log B) - min s₂ (Real.log B)| ≤ |s₁ - s₂| := by
    have habs := abs_sub_le_iff.mp (le_rfl : |s₁ - s₂| ≤ |s₁ - s₂|)
    rcases le_total s₁ (Real.log B) with h₁ | h₁ <;>
      rcases le_total s₂ (Real.log B) with h₂ | h₂ <;>
      simp only [min_eq_left, min_eq_right, *]
    · exact le_rfl
    · rw [abs_sub_le_iff]
      exact ⟨by linarith [habs.1], by linarith [habs.2]⟩
    · rw [abs_sub_le_iff]
      exact ⟨by linarith [habs.1], by linarith [habs.2]⟩
    · simp
  exact hmvt.trans (mul_le_mul_of_nonneg_left hmin_dist hB.le)

private noncomputable def truncLogLipConst {ι : Type*} [Fintype ι]
    (M : Matrix ι ι ℝ) {B : ℝ} (hB : 0 < B) : ℝ≥0 :=
  ⟨∑ i : ι, ∑ j : ι, |M i j| * B,
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ mul_nonneg (abs_nonneg _) hB.le⟩

private lemma lipschitzWith_truncLogField {ι : Type*} [Fintype ι]
    (r : ι → ℝ) (M : Matrix ι ι ℝ) {B : ℝ} (hB : 0 < B) :
    LipschitzWith (truncLogLipConst M hB) (truncLogField r M B) := by
  have hmin_lip := lipschitzWith_min_exp hB
  refine LipschitzWith.of_dist_le_mul fun u₁ u₂ ↦ ?_
  refine (dist_pi_le_iff
    (mul_nonneg (truncLogLipConst M hB).val_nonneg dist_nonneg)).mpr fun i ↦ ?_
  rw [Real.dist_eq, truncLogField, truncLogField, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
  have hrow :
      |∑ j : ι, (M i j * min (Real.exp (u₁ j)) B - M i j * min (Real.exp (u₂ j)) B)| ≤
        (∑ j : ι, |M i j| * B) * dist u₁ u₂ := by
    calc |∑ j : ι, (M i j * min (Real.exp (u₁ j)) B - M i j * min (Real.exp (u₂ j)) B)|
        ≤ ∑ j : ι, |M i j * (min (Real.exp (u₁ j)) B - min (Real.exp (u₂ j)) B)| := by
          simp_rw [← mul_sub]
          exact Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j : ι, |M i j| * (B * dist u₁ u₂) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [abs_mul]
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          have hj := hmin_lip.dist_le_mul (u₁ j) (u₂ j)
          rw [Real.dist_eq] at hj
          exact hj.trans (mul_le_mul_of_nonneg_left (dist_le_pi_dist u₁ u₂ j) hB.le)
      _ = (∑ j : ι, |M i j| * B) * dist u₁ u₂ := by
          simp_rw [← mul_assoc]
          exact (Finset.sum_mul _ _ _).symm
  refine hrow.trans (mul_le_mul_of_nonneg_right ?_ dist_nonneg)
  exact Finset.single_le_sum
    (fun k _ ↦ Finset.sum_nonneg fun _ _ ↦ mul_nonneg (abs_nonneg _) hB.le)
    (Finset.mem_univ i)

/-- **Global forward positive Lotka–Volterra solution** associated with a Lyapunov diagonally
stable interaction matrix `M`, growth vector `r`, and initial state `y₀`, constructed via a
Volterra-coercivity-truncated logarithmic flow so that strict positivity holds for all `t : ℝ` and
the exact Lotka–Volterra system is satisfied on `[0, ∞)` whenever `y₀ > 0`. -/
noncomputable def lotkaVolterraSolution {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.IsLyapunovDiagStable) (r : ι → ℝ) (y₀ : ι → ℝ) : ℝ → ι → ℝ :=
  let d := hM.choose
  let hd : ∀ i, 0 < d i := hM.choose_spec.1
  let yStar := (hM.existsUnique_isLCPSolution (-r)).choose
  let hyStar : ∀ i, 0 ≤ yStar i :=
    (isNonInvadableLVEquilibrium_iff.mp (hM.existsUnique_isLCPSolution (-r)).choose_spec.1).1
  let B := lvBoundConst d yStar y₀ + 1
  let hB : 0 < B := add_pos (lvBoundConst_pos hd hyStar) zero_lt_one
  let u := ODE.globalSolution (truncLogField r M B) (lipschitzWith_truncLogField r M hB)
    (fun i ↦ Real.log (y₀ i))
  fun t i ↦ Real.exp (u t i)

/-- At `t = 0`, `ODE.lotkaVolterraSolution` equals the strictly positive initial state `y₀`. -/
theorem lotkaVolterraSolution_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.IsLyapunovDiagStable) (r : ι → ℝ) {y₀ : ι → ℝ}
    (hy₀ : ∀ i, 0 < y₀ i) :
    lotkaVolterraSolution hM r y₀ 0 = y₀ := by
  ext i
  simp [lotkaVolterraSolution, ODE.globalSolution_zero, Real.exp_log (hy₀ i)]

/-- Every coordinate of `ODE.lotkaVolterraSolution` is strictly positive at every time `t : ℝ`. -/
theorem lotkaVolterraSolution_pos {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.IsLyapunovDiagStable) (r y₀ : ι → ℝ) (t : ℝ) (i : ι) :
    0 < lotkaVolterraSolution hM r y₀ t i :=
  Real.exp_pos _

private lemma lotkaVolterraSolution_le_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.IsLyapunovDiagStable) (r : ι → ℝ) {y₀ : ι → ℝ}
    (hy₀ : ∀ i, 0 < y₀ i) {t : ℝ} (ht : 0 ≤ t) (i : ι) :
    lotkaVolterraSolution hM r y₀ t i ≤
      lvBoundConst hM.choose (hM.existsUnique_isLCPSolution (-r)).choose y₀ + 1 / 2 := by
  let d := hM.choose
  have hd : ∀ j, 0 < d j := hM.choose_spec.1
  let yStar := (hM.existsUnique_isLCPSolution (-r)).choose
  have hyStar_lcp : Complementarity.IsLCPSolution (-M) (-r) yStar :=
    (hM.existsUnique_isLCPSolution (-r)).choose_spec.1
  have hyStar_nn : ∀ j, 0 ≤ yStar j := (isNonInvadableLVEquilibrium_iff.mp hyStar_lcp).1
  let C := lvBoundConst d yStar y₀
  let B := C + 1
  have hB : 0 < B := add_pos (lvBoundConst_pos hd hyStar_nn) zero_lt_one
  let u := ODE.globalSolution (truncLogField r M B) (lipschitzWith_truncLogField r M hB)
    (fun j ↦ Real.log (y₀ j))
  let y : ℝ → ι → ℝ := fun s j ↦ Real.exp (u s j)
  change y t i ≤ C + 1 / 2
  have hu_deriv : ∀ s : ℝ, HasDerivAt u (truncLogField r M B (u s)) s :=
    ODE.hasDerivAt_globalSolution _ _ _
  have hy_deriv_trunc : ∀ s : ℝ,
      HasDerivAt y (fun j ↦ y s j * truncLogField r M B (u s) j) s := fun s ↦
    hasDerivAt_pi.mpr fun j ↦ (hasDerivAt_pi.mp (hu_deriv s) j).exp
  have hy_cont : Continuous y :=
    continuous_pi fun j ↦ Real.continuous_exp.comp
      ((continuous_apply j).comp (ODE.continuous_globalSolution_apply _ _ _))
  have hy0 : y 0 = y₀ := lotkaVolterraSolution_zero hM r hy₀
  by_contra hbad
  push Not at hbad
  let F : Set ℝ := Set.Icc 0 t ∩ {s : ℝ | ∃ j : ι, C + 1 / 2 ≤ y s j}
  have hF_closed : IsClosed F := by
    have hset : {s : ℝ | ∃ j : ι, C + 1 / 2 ≤ y s j} =
        ⋃ j : ι, {s : ℝ | C + 1 / 2 ≤ y s j} := by ext s; simp
    dsimp only [F]
    rw [hset]
    exact isClosed_Icc.inter
      (isClosed_iUnion_of_finite fun j ↦
        isClosed_le continuous_const ((continuous_apply j).comp hy_cont))
  have hF_ne : F.Nonempty := ⟨t, ⟨ht, le_rfl⟩, i, hbad.le⟩
  have hF_bdd : BddBelow F := ⟨0, fun _ hs ↦ hs.1.1⟩
  let tStar : ℝ := sInf F
  have htStar_mem : tStar ∈ F := hF_closed.csInf_mem hF_ne hF_bdd
  obtain ⟨⟨htStar_nn, htStar_le⟩, j₀, hj₀_ge⟩ := htStar_mem
  have htStar_pos : 0 < tStar := by
    rcases eq_or_lt_of_le htStar_nn with h0 | hpos
    · exfalso
      rw [← h0, hy0] at hj₀_ge
      dsimp only [C] at hj₀_ge
      linarith [init_lt_lvBoundConst (y₀ := y₀) hd hyStar_nn j₀]
    · exact hpos
  have hbefore : ∀ s ∈ Set.Ico 0 tStar, ∀ j : ι, y s j ≤ C + 1 / 2 := by
    intro s hs j
    by_contra hgt
    push Not at hgt
    have hs_mem : s ∈ F := ⟨⟨hs.1, hs.2.le.trans htStar_le⟩, j, hgt.le⟩
    exact not_lt_of_ge (csInf_le hF_bdd hs_mem) hs.2
  have hat_tStar : ∀ j : ι, y tStar j ≤ C + 1 / 2 := by
    intro j
    let seq : ℕ → ℝ := fun n ↦ tStar - tStar / (n + 2 : ℝ)
    have hseq_mem : ∀ n : ℕ, seq n ∈ Set.Ico 0 tStar := fun n ↦ by
      have hn : (1 : ℝ) < (n + 2 : ℝ) := by exact_mod_cast (by omega : 1 < n + 2)
      have hdiv_pos : 0 < tStar / (n + 2 : ℝ) := div_pos htStar_pos (by linarith)
      have hdiv_lt : tStar / (n + 2 : ℝ) < tStar := div_lt_self htStar_pos hn
      exact ⟨by linarith, by linarith⟩
    have hseq_lim : Filter.Tendsto seq Filter.atTop (nhds tStar) := by
      have hzero : Filter.Tendsto (fun n : ℕ ↦ tStar / (n + 2 : ℝ)) Filter.atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop
          ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)
      simpa only [sub_zero] using tendsto_const_nhds.sub hzero
    exact le_of_tendsto (((continuous_apply j).comp hy_cont).continuousAt.tendsto.comp hseq_lim)
      (Filter.Eventually.of_forall fun n ↦ hbefore (seq n) (hseq_mem n) j)
  have hall_le : ∀ s ∈ Set.Icc 0 tStar, ∀ j : ι, y s j ≤ B := by
    intro s hs j
    rcases eq_or_lt_of_le hs.2 with rfl | hlt
    · dsimp [B]; linarith [hat_tStar j]
    · dsimp [B]; linarith [hbefore s ⟨hs.1, hlt⟩ j]
  have hy_lv_on : ∀ s ∈ Set.Icc 0 tStar,
      HasDerivWithinAt y (generalizedLotkaVolterraField r M (y s)) (Set.Icc 0 tStar) s := by
    intro s hs
    have hfield_eq : (fun j ↦ y s j * truncLogField r M B (u s) j) =
        generalizedLotkaVolterraField r M (y s) := by
      ext j
      simp only [truncLogField, generalizedLotkaVolterraField_apply, Matrix.mulVec, dotProduct]
      congr 2
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [min_eq_left (hall_le s hs k)]
    exact hfield_eq ▸ (hy_deriv_trunc s).hasDerivWithinAt
  let V : ℝ → ℝ := fun s ↦ volterraLyapunovFun d yStar (y s)
  let V' : ℝ → ℝ := fun s ↦ ∑ k : ι, d k * (y s k - yStar k) * (r k + (M *ᵥ y s) k)
  have hV_deriv : ∀ s ∈ Set.Icc 0 tStar, HasDerivWithinAt V (V' s) (Set.Icc 0 tStar) s :=
    fun s hs ↦ hasDerivWithinAt_volterraLyapunovFun d yStar r M (fun k ↦ Real.exp_pos _)
      (hy_lv_on s hs)
  have hV_anti : AntitoneOn V (Set.Icc 0 tStar) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 tStar)
      (fun s hs ↦ (hV_deriv s hs).continuousWithinAt)
      (fun s hs ↦ (hV_deriv s (interior_subset hs)).mono interior_subset)
      fun s hs ↦ ?_
    have h1 := lyapunovDeriv_le_quadForm hd hyStar_lcp (z := y s) fun _ ↦ Real.exp_pos _
    have hP : (-(Matrix.diagonal d * M + Mᵀ * Matrix.diagonal d)).PosDef := hM.choose_spec.2
    have h2 := hP.posSemidef.dotProduct_mulVec_nonneg (y s - yStar)
    rw [star_trivial] at h2
    dsimp [V']
    linarith
  have hVtStar : V tStar ≤ max (volterraLyapunovFun d yStar y₀) 0 := by
    have hle0 : V tStar ≤ V 0 :=
      hV_anti ⟨le_rfl, htStar_pos.le⟩ ⟨htStar_pos.le, le_rfl⟩ htStar_pos.le
    have hV0 : V 0 = volterraLyapunovFun d yStar y₀ := by simp [V, hy0]
    exact (hV0 ▸ hle0).trans (le_max_left _ _)
  have hlt := lt_lvBoundConst_of_le hd hyStar_nn (fun _ ↦ Real.exp_pos _) hVtStar j₀
  linarith

/-- For every strictly positive initial state `y₀ > 0` and every `t ≥ 0`,
`ODE.lotkaVolterraSolution` satisfies the two-sided Lotka–Volterra differential equation. -/
theorem hasDerivAt_lotkaVolterraSolution {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.IsLyapunovDiagStable) (r : ι → ℝ) {y₀ : ι → ℝ}
    (hy₀ : ∀ i, 0 < y₀ i) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (lotkaVolterraSolution hM r y₀)
      (generalizedLotkaVolterraField r M (lotkaVolterraSolution hM r y₀ t)) t := by
  let d := hM.choose
  have hd : ∀ j, 0 < d j := hM.choose_spec.1
  let yStar := (hM.existsUnique_isLCPSolution (-r)).choose
  have hyStar_nn : ∀ j, 0 ≤ yStar j :=
    (isNonInvadableLVEquilibrium_iff.mp (hM.existsUnique_isLCPSolution (-r)).choose_spec.1).1
  let B := lvBoundConst d yStar y₀ + 1
  have hB : 0 < B := add_pos (lvBoundConst_pos hd hyStar_nn) zero_lt_one
  let u := ODE.globalSolution (truncLogField r M B) (lipschitzWith_truncLogField r M hB)
    (fun j ↦ Real.log (y₀ j))
  have hu_deriv : HasDerivAt u (truncLogField r M B (u t)) t :=
    ODE.hasDerivAt_globalSolution _ _ _ t
  refine hasDerivAt_pi.mpr fun i ↦ ?_
  have hexp : HasDerivAt (fun s ↦ lotkaVolterraSolution hM r y₀ s i)
      (lotkaVolterraSolution hM r y₀ t i * truncLogField r M B (u t) i) t :=
    (hasDerivAt_pi.mp hu_deriv i).exp
  have hfield :
      lotkaVolterraSolution hM r y₀ t i * truncLogField r M B (u t) i =
        generalizedLotkaVolterraField r M (lotkaVolterraSolution hM r y₀ t) i := by
    simp only [truncLogField, generalizedLotkaVolterraField_apply, Matrix.mulVec, dotProduct]
    congr 2
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj_le : lotkaVolterraSolution hM r y₀ t j ≤ B := by
      have hhalf := lotkaVolterraSolution_le_bound hM r hy₀ ht j
      dsimp [B, d, yStar]
      linarith
    have heq : Real.exp (u t j) = lotkaVolterraSolution hM r y₀ t j := rfl
    rw [heq, min_eq_left hj_le]
  exact hfield ▸ hexp

/-- **Forward uniqueness on `[0, ∞)`**: any strictly positive Lotka–Volterra trajectory `z` on
`[0, ∞)` starting at `z 0 = y₀` coincides with `ODE.lotkaVolterraSolution hM r y₀` for all
`t ≥ 0`. -/
theorem eq_lotkaVolterraSolution_on_Ici {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.IsLyapunovDiagStable) (r : ι → ℝ) {y₀ : ι → ℝ} {z : ℝ → ι → ℝ}
    (hz0 : z 0 = y₀) (hz_pos : ∀ t : ℝ, 0 ≤ t → ∀ i, 0 < z t i)
    (hz_deriv : ∀ t : ℝ, 0 ≤ t →
      HasDerivWithinAt z (generalizedLotkaVolterraField r M (z t)) (Set.Ici 0) t)
    {t : ℝ} (ht : 0 ≤ t) :
    z t = lotkaVolterraSolution hM r y₀ t := by
  let d := hM.choose
  have hd : ∀ j, 0 < d j := hM.choose_spec.1
  let yStar := (hM.existsUnique_isLCPSolution (-r)).choose
  have hyStar_lcp : Complementarity.IsLCPSolution (-M) (-r) yStar :=
    (hM.existsUnique_isLCPSolution (-r)).choose_spec.1
  have hyStar_nn : ∀ j, 0 ≤ yStar j := (isNonInvadableLVEquilibrium_iff.mp hyStar_lcp).1
  let B := lvBoundConst d yStar y₀ + 1
  have hB : 0 < B := add_pos (lvBoundConst_pos hd hyStar_nn) zero_lt_one
  let V : ℝ → ℝ := fun s ↦ volterraLyapunovFun d yStar (z s)
  let V' : ℝ → ℝ := fun s ↦ ∑ k : ι, d k * (z s k - yStar k) * (r k + (M *ᵥ z s) k)
  have hV_deriv : ∀ s : ℝ, 0 ≤ s → HasDerivWithinAt V (V' s) (Set.Ici 0) s :=
    fun s hs ↦ hasDerivWithinAt_volterraLyapunovFun d yStar r M (hz_pos s hs) (hz_deriv s hs)
  have hV_anti : AntitoneOn V (Set.Ici 0) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
      (fun s hs ↦ (hV_deriv s hs).continuousWithinAt)
      (fun s hs ↦ (hV_deriv s (interior_subset hs)).mono interior_subset)
      fun s hs ↦ ?_
    have hs0 : 0 ≤ s := interior_subset hs
    have h1 := lyapunovDeriv_le_quadForm hd hyStar_lcp (hz_pos s hs0)
    have hP : (-(Matrix.diagonal d * M + Mᵀ * Matrix.diagonal d)).PosDef := hM.choose_spec.2
    have h2 := hP.posSemidef.dotProduct_mulVec_nonneg (z s - yStar)
    rw [star_trivial] at h2
    dsimp [V']
    linarith
  have hz_le_B : ∀ s : ℝ, 0 ≤ s → ∀ j : ι, z s j ≤ B := by
    intro s hs j
    have hVs : V s ≤ max (volterraLyapunovFun d yStar y₀) 0 := by
      have hle0 : V s ≤ V 0 := hV_anti (le_rfl : (0 : ℝ) ≤ 0) hs hs
      have hV0 : V 0 = volterraLyapunovFun d yStar y₀ := by simp [V, hz0]
      exact (hV0 ▸ hle0).trans (le_max_left _ _)
    have hlt := lt_lvBoundConst_of_le hd hyStar_nn (hz_pos s hs) hVs j
    dsimp [B]
    linarith
  let w : ℝ → ι → ℝ := fun s j ↦ Real.log (z s j)
  let u := ODE.globalSolution (truncLogField r M B) (lipschitzWith_truncLogField r M hB)
    (fun j ↦ Real.log (y₀ j))
  have hw_deriv : ∀ s : ℝ, 0 ≤ s →
      HasDerivWithinAt w (truncLogField r M B (w s)) (Set.Ici 0) s := by
    intro s hs
    refine hasDerivWithinAt_pi.mpr fun j ↦ ?_
    have hzj := hasDerivWithinAt_pi.mp (hz_deriv s hs) j
    have hlog := hzj.log (hz_pos s hs j).ne'
    have hval :
        generalizedLotkaVolterraField r M (z s) j / z s j = truncLogField r M B (w s) j := by
      rw [generalizedLotkaVolterraField_apply, mul_div_cancel_left₀ _ (hz_pos s hs j).ne']
      simp only [truncLogField, Matrix.mulVec, dotProduct, w]
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Real.exp_log (hz_pos s hs k), min_eq_left (hz_le_B s hs k)]
    exact hval ▸ hlog
  have hw_cont : ContinuousOn w (Set.Icc 0 t) :=
    fun s hs ↦ ((hw_deriv s hs.1).continuousWithinAt).mono Set.Icc_subset_Ici_self
  have hu_cont : ContinuousOn u (Set.Icc 0 t) :=
    (ODE.continuous_globalSolution_apply _ _ _).continuousOn
  have hw0 : dist (w 0) (u 0) ≤ 0 := by
    have heq : w 0 = u 0 := by
      ext j
      simp [w, u, hz0, ODE.globalSolution_zero]
    simp [heq]
  have hdist := dist_le_of_trajectories_ODE
    (v := fun _ ↦ truncLogField r M B)
    (fun _ ↦ lipschitzWith_truncLogField r M hB)
    hw_cont
    (fun s hs ↦ (hw_deriv s hs.1).mono (Set.Ici_subset_Ici.mpr hs.1))
    hu_cont
    (fun s _ ↦ (ODE.hasDerivAt_globalSolution _ _ _ s).hasDerivWithinAt)
    hw0 t ⟨ht, le_rfl⟩
  rw [zero_mul, dist_le_zero] at hdist
  ext i
  have hwi : Real.exp (w t i) = Real.exp (u t i) := congrArg Real.exp (congrFun hdist i)
  simpa [w, Real.exp_log (hz_pos t ht i), lotkaVolterraSolution, u, B, d, yStar] using hwi

/-- **Global asymptotic convergence of `ODE.lotkaVolterraSolution`**: for every strictly positive
initial state `y₀ > 0`, `ODE.lotkaVolterraSolution hM r y₀` converges as `t → +∞` to the unique
non-invadable equilibrium `yStar` solving `LCP(-M, -r)`. -/
theorem tendsto_lotkaVolterraSolution {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.IsLyapunovDiagStable) {r yStar : ι → ℝ}
    (hyStar : Complementarity.IsLCPSolution (-M) (-r) yStar) {y₀ : ι → ℝ}
    (hy₀ : ∀ i, 0 < y₀ i) :
    Filter.Tendsto (lotkaVolterraSolution hM r y₀) Filter.atTop (nhds yStar) :=
  tendsto_lotkaVolterra_of_isLyapunovDiagStable hM hyStar
    (fun t _ i ↦ lotkaVolterraSolution_pos hM r y₀ t i)
    (fun _ ht ↦ (hasDerivAt_lotkaVolterraSolution hM r hy₀ ht).hasDerivWithinAt)

end GlobalSolution

end ODE
