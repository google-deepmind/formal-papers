module

public import PaperLib.Optimization.Convex.TikhonovSpectral
public import Mathlib.Analysis.Real.Sqrt

import Mathlib.Tactic.Linarith
import Mathlib.Topology.Order.IntermediateValue

/-!
# Global Solution of Frobenius-Ball Constrained Least Squares and Right-Tikhonov MMSE

Global optimality, Lagrange multiplier existence/uniqueness, and right-multiplication Tikhonov/MMSE
duality building on `PaperLib.Optimization.Convex.TikhonovSpectral`:

1. **Global solution of Frobenius ball-constrained least squares**:
   - Slack regime (`‖A.pinv * W‖_F^2 ≤ P`): global optimality of `A.pinv * W`
     (`PaperLib.Optimization.isMinOn_ball_pinv_mul_of_norm_sq_le`), minimum-norm uniqueness
     (`PaperLib.Optimization.norm_sq_pinv_mul_le_of_isMinOn_ball`), boundary and full-column-rank
     uniqueness (`PaperLib.Optimization.eq_pinv_mul_of_isMinOn_ball_of_norm_sq_eq`,
     `PaperLib.Optimization.eq_pinv_mul_of_isMinOn_ball_of_mul_injective`), and nonsingular closed
     form (`PaperLib.Optimization.pinv_eq_inv_conjTranspose_mul`,
     `PaperLib.Optimization.pinv_mul_eq_inv_conjTranspose_mul`).
   - Active constraint regime (`0 < P < ‖A.pinv * W‖_F^2`): unique Lagrange multiplier
     `lam ∈ Set.Ioc 0 √(‖Aᴴ * W‖_F^2 / P)`
     (`PaperLib.Optimization.existsUnique_multiplier_frobeniusBall`,
     `PaperLib.Optimization.existsUnique_pos_multiplier_frobeniusBall`) and KKT unique global
     optimality on `{X | ‖X‖_F^2 ≤ P}`
     (`PaperLib.Optimization.isMinOn_ball_frobeniusTikhonovLeftSol`,
     `PaperLib.Optimization.eq_frobeniusTikhonovLeftSol_of_isMinOn_ball`,
     `PaperLib.Optimization.isMinOn_ball_iff_eq_frobeniusTikhonovLeftSol`).
2. **Right-multiplication Tikhonov / MMSE least squares**:
   - Objective `PaperLib.Optimization.frobeniusTikhonovRightObj`, closed-form solution
     `PaperLib.Optimization.frobeniusTikhonovRightSol`, positive definiteness and invertibility of
     `B * Bᴴ + sigmaSq I`, conjugate-transpose and push-through dualities, completing-the-square
     expansion (`PaperLib.Optimization.frobeniusTikhonovRightObj_eq_add`), unique unconstrained
     optimality for `0 < sigmaSq`, and slack/active Frobenius ball optimality
     (`PaperLib.Optimization.isMinOn_ball_mul_pinv_of_norm_sq_le`,
     `PaperLib.Optimization.isMinOn_ball_frobeniusTikhonovRightSol`,
     `PaperLib.Optimization.eq_frobeniusTikhonovRightSol_of_isMinOn_ball`).

## Main declarations

- `PaperLib.Optimization.frobenius_norm_mul_sub_sq_eq_pinv_add`,
  `PaperLib.Optimization.isMinOn_ball_pinv_mul_of_norm_sq_le`,
  `PaperLib.Optimization.norm_sq_pinv_mul_le_of_isMinOn_ball`,
  `PaperLib.Optimization.eq_pinv_mul_of_isMinOn_ball_of_norm_sq_eq`,
  `PaperLib.Optimization.eq_pinv_mul_of_isMinOn_ball_of_mul_injective`,
  `PaperLib.Optimization.pinv_eq_inv_conjTranspose_mul`,
  `PaperLib.Optimization.pinv_mul_eq_inv_conjTranspose_mul`,
  `PaperLib.Optimization.existsUnique_multiplier_frobeniusBall`,
  `PaperLib.Optimization.existsUnique_pos_multiplier_frobeniusBall`,
  `PaperLib.Optimization.isMinOn_ball_frobeniusTikhonovLeftSol`,
  `PaperLib.Optimization.eq_frobeniusTikhonovLeftSol_of_isMinOn_ball`,
  `PaperLib.Optimization.isMinOn_ball_iff_eq_frobeniusTikhonovLeftSol`.
- `PaperLib.Optimization.frobeniusTikhonovRightObj`,
  `PaperLib.Optimization.frobeniusTikhonovRightObj_def`,
  `PaperLib.Optimization.frobeniusTikhonovRightObj_zero_param`,
  `PaperLib.Optimization.frobeniusTikhonovRightObj_at_zero`,
  `PaperLib.Optimization.frobeniusTikhonovRightObj_zero_right`,
  `PaperLib.Optimization.frobeniusTikhonovRightSol`,
  `PaperLib.Optimization.frobeniusTikhonovRightSol_def`,
  `PaperLib.Optimization.frobeniusTikhonovRightSol_zero_left`,
  `PaperLib.Optimization.frobeniusTikhonovRightSol_zero_right`,
  `PaperLib.Optimization.frobeniusTikhonovRightSol_zero_param`,
  `PaperLib.Optimization.posDef_mul_conjTranspose_add_smul_one`,
  `PaperLib.Optimization.isUnit_mul_conjTranspose_add_smul_one`,
  `PaperLib.Optimization.frobeniusTikhonovRightObj_eq_left`,
  `PaperLib.Optimization.frobeniusTikhonovRightSol_eq_left`,
  `PaperLib.Optimization.stationary_eq_frobeniusTikhonovRightSol`,
  `PaperLib.Optimization.frobeniusTikhonovRightObj_eq_add`,
  `PaperLib.Optimization.isMinOn_univ_frobeniusTikhonovRightSol`,
  `PaperLib.Optimization.eq_frobeniusTikhonovRightSol_of_isMinOn`,
  `PaperLib.Optimization.isMinOn_ball_mul_pinv_of_norm_sq_le`,
  `PaperLib.Optimization.isMinOn_ball_frobeniusTikhonovRightSol`,
  `PaperLib.Optimization.eq_frobeniusTikhonovRightSol_of_isMinOn_ball`,
  `PaperLib.Optimization.frobeniusTikhonovLeftSol_eq_conjTranspose_mul_inv`.

## References

* Meng Hua, Chenghong Bian, Haotian Wu, Deniz Gündüz, *Realizing Fully-Connected Layers Over the
  Air via Reconfigurable Intelligent Surfaces*, arXiv:2505.01170 (2025) (source licensed under
  CC BY 4.0).
-/

public section

namespace PaperLib.Optimization

open Filter Matrix Set
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace Matrix
  Matrix.Norms.Frobenius Topology

private lemma re_frobenius_inner_conjTranspose {p q : Type*} [Fintype p] [Fintype q]
    (M N : Matrix p q ℂ) : RCLike.re ⟪Mᴴ, Nᴴ⟫_ℂ = RCLike.re ⟪M, N⟫_ℂ := by
  rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.trace_mul_comm, ← Matrix.frobenius_inner_eq_trace_conjTranspose_mul, inner_re_symm]

/-! ### 1. Global Solution of Frobenius Ball-Constrained Least Squares -/

section FrobeniusBall

variable {p m n : Type*} [Fintype p] [Fintype m] [Fintype n]

/-- Pythagorean residual decomposition `‖A * X - W‖_F^2 = ‖A * (A.pinv * W) - W‖_F^2 +
‖A * (X - A.pinv * W)‖_F^2`. -/
theorem frobenius_norm_mul_sub_sq_eq_pinv_add
    (A : Matrix p m ℂ) (W : Matrix p n ℂ) (X : Matrix m n ℂ) :
    ‖A * X - W‖ ^ 2 = ‖A * (A.pinv * W) - W‖ ^ 2 + ‖A * (X - A.pinv * W)‖ ^ 2 := by
  classical
  have hid := frobeniusTikhonovLeftObj_eq_add A W 0 (A.pinv * W) X
  have hstat : (Aᴴ * A + ((0 : ℝ) : ℂ) • (1 : Matrix m m ℂ)) * (A.pinv * W) - Aᴴ * W = 0 := by
    rw [Complex.ofReal_zero, zero_smul, add_zero, ← Matrix.mul_assoc,
      Matrix.conjTranspose_mul_self_mul_pinv, sub_self]
  rw [hstat, inner_zero_right, map_zero, mul_zero, add_zero] at hid
  simpa only [frobeniusTikhonovLeftObj_zero_param, zero_mul, add_zero] using hid

/-- Slack regime (`‖A.pinv * W‖_F^2 ≤ P`): `A.pinv * W` is a global minimizer of
`X ↦ ‖A * X - W‖_F^2` on `{X | ‖X‖_F^2 ≤ P}`. -/
theorem isMinOn_ball_pinv_mul_of_norm_sq_le
    (A : Matrix p m ℂ) (W : Matrix p n ℂ) {P : ℝ} (_ : ‖A.pinv * W‖ ^ 2 ≤ P) :
    IsMinOn (fun X : Matrix m n ℂ => ‖A * X - W‖ ^ 2) {X | ‖X‖ ^ 2 ≤ P} (A.pinv * W) := by
  intro X _
  change ‖A * (A.pinv * W) - W‖ ^ 2 ≤ ‖A * X - W‖ ^ 2
  rw [frobenius_norm_mul_sub_sq_eq_pinv_add A W X]
  exact le_add_of_nonneg_right (sq_nonneg _)

private lemma norm_sq_eq_pinv_mul_add_of_mul_eq
    (A : Matrix p m ℂ) (W : Matrix p n ℂ) {X : Matrix m n ℂ}
    (hAX : A * X = A * (A.pinv * W)) :
    ‖X‖ ^ 2 = ‖A.pinv * W‖ ^ 2 + ‖X - A.pinv * W‖ ^ 2 := by
  set Z := X - A.pinv * W
  have hX : X = A.pinv * W + Z := (add_sub_cancel (A.pinv * W) X).symm
  have hAZ : A * Z = 0 := by rw [Matrix.mul_sub, hAX, sub_self]
  have hpinvZ : A.pinvᴴ * Z = 0 := by
    calc A.pinvᴴ * Z = (A.pinv * A * A.pinv)ᴴ * Z := by rw [Matrix.pinv_mul_self_mul_pinv]
      _ = (A.pinvᴴ * (A.pinv * A)ᴴ) * Z := by rw [Matrix.conjTranspose_mul]
      _ = (A.pinvᴴ * (A.pinv * A)) * Z := by rw [(Matrix.isHermitian_pinv_mul A).eq]
      _ = A.pinvᴴ * (A.pinv * (A * Z)) := by
          rw [Matrix.mul_assoc A.pinvᴴ (A.pinv * A) Z, Matrix.mul_assoc A.pinv A Z]
      _ = 0 := by rw [hAZ, Matrix.mul_zero, Matrix.mul_zero]
  have hinner : ⟪A.pinv * W, Z⟫_ℂ = 0 := by
    have hmul0 : (A.pinv * W)ᴴ * Z = 0 := by
      rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, hpinvZ, Matrix.mul_zero]
    rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul, hmul0, Matrix.trace_zero]
  conv_lhs => rw [hX]
  rw [norm_add_sq (𝕜 := ℂ), hinner, map_zero, mul_zero, add_zero]

/-- Minimum-norm uniqueness in the slack regime (`‖A.pinv * W‖_F^2 ≤ P`): every global
minimizer `X` on `{Y | ‖Y‖_F^2 ≤ P}` satisfies `‖A.pinv * W‖_F^2 ≤ ‖X‖_F^2`, with equality
iff `X = A.pinv * W`. -/
theorem norm_sq_pinv_mul_le_of_isMinOn_ball
    (A : Matrix p m ℂ) (W : Matrix p n ℂ) {P : ℝ} (hP : ‖A.pinv * W‖ ^ 2 ≤ P)
    {X : Matrix m n ℂ}
    (hmin : IsMinOn (fun Y : Matrix m n ℂ => ‖A * Y - W‖ ^ 2) {Y | ‖Y‖ ^ 2 ≤ P} X) :
    ‖A.pinv * W‖ ^ 2 ≤ ‖X‖ ^ 2 ∧ (‖X‖ ^ 2 = ‖A.pinv * W‖ ^ 2 ↔ X = A.pinv * W) := by
  have hle : ‖A * X - W‖ ^ 2 ≤ ‖A * (A.pinv * W) - W‖ ^ 2 := hmin hP
  have hres0 : ‖A * (X - A.pinv * W)‖ ^ 2 = 0 := by
    have h1 := frobenius_norm_mul_sub_sq_eq_pinv_add A W X
    have h2 : 0 ≤ ‖A * (X - A.pinv * W)‖ ^ 2 := sq_nonneg _
    linarith
  have hAX : A * X = A * (A.pinv * W) := by
    have hsub : A * (X - A.pinv * W) = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hres0)
    rwa [Matrix.mul_sub, sub_eq_zero] at hsub
  have hnorm := norm_sq_eq_pinv_mul_add_of_mul_eq A W hAX
  refine ⟨by linarith [sq_nonneg ‖X - A.pinv * W‖], ?_⟩
  constructor
  · intro heq
    have hsq : ‖X - A.pinv * W‖ ^ 2 = 0 := by linarith
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))
  · rintro rfl; rfl

/-- Boundary uniqueness in the slack regime: when `‖A.pinv * W‖_F^2 = P`, `A.pinv * W` is the
unique global minimizer of `Y ↦ ‖A * Y - W‖_F^2` on `{Y | ‖Y‖_F^2 ≤ P}`. -/
theorem eq_pinv_mul_of_isMinOn_ball_of_norm_sq_eq
    (A : Matrix p m ℂ) (W : Matrix p n ℂ) {P : ℝ} (hP : ‖A.pinv * W‖ ^ 2 = P)
    {X : Matrix m n ℂ} (hX : X ∈ {Y : Matrix m n ℂ | ‖Y‖ ^ 2 ≤ P})
    (hmin : IsMinOn (fun Y : Matrix m n ℂ => ‖A * Y - W‖ ^ 2) {Y | ‖Y‖ ^ 2 ≤ P} X) :
    X = A.pinv * W := by
  obtain ⟨hle, hiff⟩ := norm_sq_pinv_mul_le_of_isMinOn_ball A W hP.le hmin
  exact hiff.mp (le_antisymm (hP ▸ hX) hle)

/-- Full-column-rank uniqueness in the slack regime: if `Y ↦ A * Y` is injective and
`‖A.pinv * W‖_F^2 ≤ P`, then `A.pinv * W` is the unique global minimizer on `{Y | ‖Y‖_F^2 ≤ P}`. -/
theorem eq_pinv_mul_of_isMinOn_ball_of_mul_injective
    (A : Matrix p m ℂ) (W : Matrix p n ℂ) {P : ℝ} (hP : ‖A.pinv * W‖ ^ 2 ≤ P)
    (hinj : Function.Injective (fun Y : Matrix m n ℂ => A * Y))
    {X : Matrix m n ℂ}
    (hmin : IsMinOn (fun Y : Matrix m n ℂ => ‖A * Y - W‖ ^ 2) {Y | ‖Y‖ ^ 2 ≤ P} X) :
    X = A.pinv * W := by
  have hle : ‖A * X - W‖ ^ 2 ≤ ‖A * (A.pinv * W) - W‖ ^ 2 := hmin hP
  have h1 := frobenius_norm_mul_sub_sq_eq_pinv_add A W X
  have h2 : 0 ≤ ‖A * (X - A.pinv * W)‖ ^ 2 := sq_nonneg _
  have hres0 : ‖A * (X - A.pinv * W)‖ ^ 2 = 0 := by linarith
  have hsub : A * (X - A.pinv * W) = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hres0)
  rw [Matrix.mul_sub, sub_eq_zero] at hsub
  exact hinj hsub

omit [Fintype n] in
/-- When `Aᴴ * A` is nonsingular (`IsUnit (Aᴴ * A)`), `A.pinv = (Aᴴ * A)⁻¹ * Aᴴ`. -/
theorem pinv_eq_inv_conjTranspose_mul [DecidableEq m]
    (A : Matrix p m ℂ) (hU : IsUnit (Aᴴ * A)) :
    A.pinv = (Aᴴ * A)⁻¹ * Aᴴ := by
  have hdet : IsUnit (Aᴴ * A).det := (Matrix.isUnit_iff_isUnit_det (Aᴴ * A)).mp hU
  have hGA : ((Aᴴ * A)⁻¹ * Aᴴ) * A = 1 := by
    rw [Matrix.mul_assoc ((Aᴴ * A)⁻¹) Aᴴ A, Matrix.nonsing_inv_mul (Aᴴ * A) hdet]
  have hHerm : (Aᴴ * A).IsHermitian := Matrix.isHermitian_conjTranspose_mul_self A
  refine (Matrix.pinv_eq_iff_isMoorePenroseInverse (A := A) (G := (Aᴴ * A)⁻¹ * Aᴴ)).mpr
    ⟨?_, ?_, ?_, ?_⟩
  · calc A * ((Aᴴ * A)⁻¹ * Aᴴ) * A = A * (((Aᴴ * A)⁻¹ * Aᴴ) * A) := Matrix.mul_assoc A _ A
      _ = A := by rw [hGA, Matrix.mul_one]
  · calc ((Aᴴ * A)⁻¹ * Aᴴ) * A * ((Aᴴ * A)⁻¹ * Aᴴ) =
          1 * ((Aᴴ * A)⁻¹ * Aᴴ) := by rw [hGA]
      _ = (Aᴴ * A)⁻¹ * Aᴴ := Matrix.one_mul _
  · have hinvHerm : ((Aᴴ * A)⁻¹).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_nonsing_inv (Aᴴ * A), hHerm.eq]
    have hprod : A * ((Aᴴ * A)⁻¹ * Aᴴ) = A * (Aᴴ * A)⁻¹ * Aᴴ :=
      (Matrix.mul_assoc A ((Aᴴ * A)⁻¹) Aᴴ).symm
    rw [hprod]; exact Matrix.isHermitian_mul_mul_conjTranspose A hinvHerm
  · rw [hGA]; exact Matrix.isHermitian_one

omit [Fintype n] in
/-- When `Aᴴ * A` is nonsingular (`IsUnit (Aᴴ * A)`), `A.pinv * W = (Aᴴ * A)⁻¹ * Aᴴ * W`. -/
theorem pinv_mul_eq_inv_conjTranspose_mul [DecidableEq m]
    (A : Matrix p m ℂ) (W : Matrix p n ℂ) (hU : IsUnit (Aᴴ * A)) :
    A.pinv * W = (Aᴴ * A)⁻¹ * Aᴴ * W := by rw [pinv_eq_inv_conjTranspose_mul A hU]

omit [Fintype n] in
private lemma conjTranspose_mul_ne_zero_of_pinv_mul_ne_zero
    (A : Matrix p m ℂ) (W : Matrix p n ℂ) (h : A.pinv * W ≠ 0) : Aᴴ * W ≠ 0 := by
  intro hAW; apply h
  have hpinv : A.pinv = A.pinv * A.pinvᴴ * Aᴴ := by
    calc A.pinv = A.pinv * A * A.pinv := (Matrix.pinv_mul_self_mul_pinv A).symm
      _ = A.pinv * (A * A.pinv) := Matrix.mul_assoc A.pinv A A.pinv
      _ = A.pinv * (A * A.pinv)ᴴ := by rw [(Matrix.isHermitian_mul_pinv A).eq]
      _ = A.pinv * A.pinvᴴ * Aᴴ := by rw [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [hpinv, Matrix.mul_assoc, Matrix.mul_assoc, hAW, Matrix.mul_zero, Matrix.mul_zero]

/-- Active constraint regime (`0 < P < ‖A.pinv * W‖_F^2`): unique Lagrange multiplier
`lam ∈ Set.Ioc 0 √(‖Aᴴ * W‖_F^2 / P)` solving `‖frobeniusTikhonovLeftSol A W lam‖_F^2 = P`. -/
theorem existsUnique_multiplier_frobeniusBall [DecidableEq m]
    (A : Matrix p m ℂ) (W : Matrix p n ℂ) {P : ℝ}
    (hP : 0 < P) (hP_lt : P < ‖A.pinv * W‖ ^ 2) :
    ∃! lam : ℝ, lam ∈ Set.Ioc 0 √(‖Aᴴ * W‖ ^ 2 / P) ∧
      ‖frobeniusTikhonovLeftSol A W lam‖ ^ 2 = P := by
  let f : ℝ → ℝ := fun lam => ‖frobeniusTikhonovLeftSol A W lam‖ ^ 2
  have hpinv_ne : A.pinv * W ≠ 0 := by
    intro h0; rw [h0, norm_zero, sq, mul_zero] at hP_lt; linarith
  have hAW : Aᴴ * W ≠ 0 := conjTranspose_mul_ne_zero_of_pinv_mul_ne_zero A W hpinv_ne
  let b : ℝ := √(‖Aᴴ * W‖ ^ 2 / P)
  have hb_pos : 0 < b := Real.sqrt_pos.mpr (div_pos (sq_pos_of_pos (norm_pos_iff.mpr hAW)) hP)
  have hfb : f b ≤ P := frobeniusTikhonovLeftSol_norm_sq_le_of_upperBound A W hP le_rfl hb_pos
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhdsWithin_iff.mp
    (tendsto_frobeniusTikhonovLeftSol_norm_sq_nhdsWithin_zero A W (Ioi_mem_nhds hP_lt))
  let a : ℝ := min (δ / 2) b
  have ha_pos : 0 < a := lt_min (half_pos hδ_pos) hb_pos
  have hfa : P ≤ f a := by
    refine le_of_lt (hδ ⟨?_, Set.mem_Ioi.mpr ha_pos⟩)
    rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_of_pos ha_pos]
    exact (min_le_left (δ / 2) b).trans_lt (half_lt_self hδ_pos)
  obtain ⟨lam, hlam_Icc, hlam_eq⟩ := intermediate_value_Icc' (min_le_right (δ / 2) b)
    ((continuousOn_frobeniusTikhonovLeftSol_norm_sq A W).mono
      (fun x hx => Set.mem_Ioi.mpr (ha_pos.trans_le hx.1))) ⟨hfb, hfa⟩
  have hlam_Ioc : lam ∈ Set.Ioc 0 b := ⟨ha_pos.trans_le hlam_Icc.1, hlam_Icc.2⟩
  refine ⟨lam, ⟨hlam_Ioc, hlam_eq⟩, fun lam' ⟨hlam'_Ioc, hlam'_eq⟩ =>
    (strictAntiOn_frobeniusTikhonovLeftSol_norm_sq A W hAW).injOn
      (Set.mem_Ioi.mpr hlam'_Ioc.1) (Set.mem_Ioi.mpr hlam_Ioc.1) (hlam'_eq.trans hlam_eq.symm)⟩

/-- Active constraint regime: unique positive Lagrange multiplier `0 < lam` solving
`‖frobeniusTikhonovLeftSol A W lam‖_F^2 = P` when `0 < P < ‖A.pinv * W‖_F^2`. -/
theorem existsUnique_pos_multiplier_frobeniusBall [DecidableEq m]
    (A : Matrix p m ℂ) (W : Matrix p n ℂ) {P : ℝ}
    (hP : 0 < P) (hP_lt : P < ‖A.pinv * W‖ ^ 2) :
    ∃! lam : ℝ, 0 < lam ∧ ‖frobeniusTikhonovLeftSol A W lam‖ ^ 2 = P := by
  obtain ⟨lam, ⟨hlam_Ioc, hlam_eq⟩, _⟩ := existsUnique_multiplier_frobeniusBall A W hP hP_lt
  refine ⟨lam, ⟨hlam_Ioc.1, hlam_eq⟩, fun lam' ⟨hlam'_pos, hlam'_eq⟩ => ?_⟩
  have hpinv_ne : A.pinv * W ≠ 0 := by
    intro h0; rw [h0, norm_zero, sq, mul_zero] at hP_lt; linarith
  exact (strictAntiOn_frobeniusTikhonovLeftSol_norm_sq A W
    (conjTranspose_mul_ne_zero_of_pinv_mul_ne_zero A W hpinv_ne)).injOn
    (Set.mem_Ioi.mpr hlam'_pos) (Set.mem_Ioi.mpr hlam_Ioc.1) (hlam'_eq.trans hlam_eq.symm)

private lemma frobenius_norm_mul_sub_sq_eq_of_ball_kkt [DecidableEq m]
    (A : Matrix p m ℂ) (W : Matrix p n ℂ) {lam P : ℝ}
    (hlam : 0 < lam) (hnorm : ‖frobeniusTikhonovLeftSol A W lam‖ ^ 2 = P) (X : Matrix m n ℂ) :
    ‖A * X - W‖ ^ 2 =
      ‖A * frobeniusTikhonovLeftSol A W lam - W‖ ^ 2 +
        (lam * (P - ‖X‖ ^ 2) +
          ‖A * (X - frobeniusTikhonovLeftSol A W lam)‖ ^ 2 +
          lam * ‖X - frobeniusTikhonovLeftSol A W lam‖ ^ 2) := by
  have hid := frobeniusTikhonovLeftObj_eq_add A W lam (frobeniusTikhonovLeftSol A W lam) X
  rw [stationary_eq_frobeniusTikhonovLeftSol A W hlam, sub_self, inner_zero_right, map_zero,
    mul_zero, add_zero, frobeniusTikhonovLeftObj_def, frobeniusTikhonovLeftObj_def, hnorm] at hid
  linarith

/-- KKT global optimality on the Frobenius ball: if `0 < lam` and
`‖frobeniusTikhonovLeftSol A W lam‖_F^2 = P`, then `frobeniusTikhonovLeftSol A W lam` minimizes
`X ↦ ‖A * X - W‖_F^2` on `{X | ‖X‖_F^2 ≤ P}`. -/
theorem isMinOn_ball_frobeniusTikhonovLeftSol [DecidableEq m]
    (A : Matrix p m ℂ) (W : Matrix p n ℂ) {lam P : ℝ}
    (hlam : 0 < lam) (hnorm : ‖frobeniusTikhonovLeftSol A W lam‖ ^ 2 = P) :
    IsMinOn (fun X : Matrix m n ℂ => ‖A * X - W‖ ^ 2) {X | ‖X‖ ^ 2 ≤ P}
      (frobeniusTikhonovLeftSol A W lam) := by
  intro X hX
  change ‖A * frobeniusTikhonovLeftSol A W lam - W‖ ^ 2 ≤ ‖A * X - W‖ ^ 2
  have h1 : 0 ≤ lam * (P - ‖X‖ ^ 2) := mul_nonneg hlam.le (sub_nonneg.mpr hX)
  have h2 : 0 ≤ ‖A * (X - frobeniusTikhonovLeftSol A W lam)‖ ^ 2 := sq_nonneg _
  have h3 : 0 ≤ lam * ‖X - frobeniusTikhonovLeftSol A W lam‖ ^ 2 := mul_nonneg hlam.le (sq_nonneg _)
  rw [frobenius_norm_mul_sub_sq_eq_of_ball_kkt A W hlam hnorm X]
  exact le_add_of_nonneg_right (add_nonneg (add_nonneg h1 h2) h3)

/-- KKT uniqueness on the Frobenius ball: if `0 < lam` and
`‖frobeniusTikhonovLeftSol A W lam‖_F^2 = P`, then `frobeniusTikhonovLeftSol A W lam` is the
unique global minimizer of `X ↦ ‖A * X - W‖_F^2` on `{X | ‖X‖_F^2 ≤ P}`. -/
theorem eq_frobeniusTikhonovLeftSol_of_isMinOn_ball [DecidableEq m]
    (A : Matrix p m ℂ) (W : Matrix p n ℂ) {lam P : ℝ}
    (hlam : 0 < lam) (hnorm : ‖frobeniusTikhonovLeftSol A W lam‖ ^ 2 = P)
    {X : Matrix m n ℂ} (hX : X ∈ {Y : Matrix m n ℂ | ‖Y‖ ^ 2 ≤ P})
    (hmin : IsMinOn (fun Y : Matrix m n ℂ => ‖A * Y - W‖ ^ 2) {Y | ‖Y‖ ^ 2 ≤ P} X) :
    X = frobeniusTikhonovLeftSol A W lam := by
  set X₀ := frobeniusTikhonovLeftSol A W lam
  have hle : ‖A * X - W‖ ^ 2 ≤ ‖A * X₀ - W‖ ^ 2 := hmin hnorm.le
  have hsum_le : ‖A * X₀ - W‖ ^ 2 +
      (lam * (P - ‖X‖ ^ 2) + ‖A * (X - X₀)‖ ^ 2 + lam * ‖X - X₀‖ ^ 2) ≤
      ‖A * X₀ - W‖ ^ 2 := (frobenius_norm_mul_sub_sq_eq_of_ball_kkt A W hlam hnorm X) ▸ hle
  have hnonpos : lam * (P - ‖X‖ ^ 2) + ‖A * (X - X₀)‖ ^ 2 + lam * ‖X - X₀‖ ^ 2 ≤ 0 := by
    linarith [hsum_le]
  have h1 : 0 ≤ lam * (P - ‖X‖ ^ 2) := mul_nonneg hlam.le (sub_nonneg.mpr hX)
  have h2 : 0 ≤ ‖A * (X - X₀)‖ ^ 2 := sq_nonneg _
  have h3 : 0 ≤ ‖X - X₀‖ ^ 2 := sq_nonneg _
  have hsq : ‖X - X₀‖ ^ 2 = 0 := by nlinarith
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))

/-- Characterization of global minimizers on `{X | ‖X‖_F^2 ≤ P}` in the active regime. -/
theorem isMinOn_ball_iff_eq_frobeniusTikhonovLeftSol [DecidableEq m]
    (A : Matrix p m ℂ) (W : Matrix p n ℂ) {lam P : ℝ}
    (hlam : 0 < lam) (hnorm : ‖frobeniusTikhonovLeftSol A W lam‖ ^ 2 = P)
    (X : Matrix m n ℂ) :
    (X ∈ {Y : Matrix m n ℂ | ‖Y‖ ^ 2 ≤ P} ∧
      IsMinOn (fun Y : Matrix m n ℂ => ‖A * Y - W‖ ^ 2) {Y | ‖Y‖ ^ 2 ≤ P} X) ↔
      X = frobeniusTikhonovLeftSol A W lam := by
  refine ⟨fun ⟨hX, hmin⟩ => eq_frobeniusTikhonovLeftSol_of_isMinOn_ball A W hlam hnorm hX hmin,
    fun h => ?_⟩
  subst h; exact ⟨hnorm.le, isMinOn_ball_frobeniusTikhonovLeftSol A W hlam hnorm⟩

end FrobeniusBall

/-! ### 2. Right-Multiplication Tikhonov / MMSE Least Squares -/

section RightTikhonov

/-- Right-multiplication Frobenius-norm Tikhonov / MMSE objective
`‖X * B - W‖_F^2 + sigmaSq * ‖X‖_F^2`. -/
noncomputable def frobeniusTikhonovRightObj {p m n : Type*} [Fintype p] [Fintype m] [Fintype n]
    (B : Matrix m n ℂ) (W : Matrix p n ℂ) (sigmaSq : ℝ) (X : Matrix p m ℂ) : ℝ :=
  ‖X * B - W‖ ^ 2 + sigmaSq * ‖X‖ ^ 2

/-- Definitional formula for `PaperLib.Optimization.frobeniusTikhonovRightObj`. -/
theorem frobeniusTikhonovRightObj_def {p m n : Type*} [Fintype p] [Fintype m] [Fintype n]
    (B : Matrix m n ℂ) (W : Matrix p n ℂ) (sigmaSq : ℝ) (X : Matrix p m ℂ) :
    frobeniusTikhonovRightObj B W sigmaSq X = ‖X * B - W‖ ^ 2 + sigmaSq * ‖X‖ ^ 2 := by rfl

/-- Evaluating `PaperLib.Optimization.frobeniusTikhonovRightObj` at `sigmaSq = 0` gives
`‖X * B - W‖_F^2`. -/
@[simp, grind =]
theorem frobeniusTikhonovRightObj_zero_param {p m n : Type*} [Fintype p] [Fintype m] [Fintype n]
    (B : Matrix m n ℂ) (W : Matrix p n ℂ) (X : Matrix p m ℂ) :
    frobeniusTikhonovRightObj B W 0 X = ‖X * B - W‖ ^ 2 := by simp [frobeniusTikhonovRightObj]

/-- Evaluating `PaperLib.Optimization.frobeniusTikhonovRightObj` at `X = 0` gives `‖W‖_F^2`. -/
@[simp, grind =]
theorem frobeniusTikhonovRightObj_at_zero {p m n : Type*} [Fintype p] [Fintype m] [Fintype n]
    (B : Matrix m n ℂ) (W : Matrix p n ℂ) (sigmaSq : ℝ) :
    frobeniusTikhonovRightObj B W sigmaSq 0 = ‖W‖ ^ 2 := by simp [frobeniusTikhonovRightObj]

/-- Evaluating `PaperLib.Optimization.frobeniusTikhonovRightObj` at `B = 0` gives
`‖W‖_F^2 + sigmaSq * ‖X‖_F^2`. -/
@[simp, grind =]
theorem frobeniusTikhonovRightObj_zero_right {p m n : Type*} [Fintype p] [Fintype m] [Fintype n]
    (W : Matrix p n ℂ) (sigmaSq : ℝ) (X : Matrix p m ℂ) :
    frobeniusTikhonovRightObj (0 : Matrix m n ℂ) W sigmaSq X = ‖W‖ ^ 2 + sigmaSq * ‖X‖ ^ 2 := by
  simp [frobeniusTikhonovRightObj]

/-- Closed-form right-multiplication Tikhonov / MMSE regularized matrix
`W * Bᴴ * (B * Bᴴ + (sigmaSq : ℂ) • (1 : Matrix m m ℂ))⁻¹`. -/
noncomputable def frobeniusTikhonovRightSol {p m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    (B : Matrix m n ℂ) (W : Matrix p n ℂ) (sigmaSq : ℝ) : Matrix p m ℂ :=
  W * Bᴴ * (B * Bᴴ + (sigmaSq : ℂ) • (1 : Matrix m m ℂ))⁻¹

/-- Definitional formula for `PaperLib.Optimization.frobeniusTikhonovRightSol`. -/
theorem frobeniusTikhonovRightSol_def {p m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    (B : Matrix m n ℂ) (W : Matrix p n ℂ) (sigmaSq : ℝ) :
    frobeniusTikhonovRightSol B W sigmaSq =
      W * Bᴴ * (B * Bᴴ + (sigmaSq : ℂ) • (1 : Matrix m m ℂ))⁻¹ := by rfl

/-- The right Tikhonov solution at `W = 0` is zero. -/
@[simp, grind =]
theorem frobeniusTikhonovRightSol_zero_left {p m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] (B : Matrix m n ℂ) (sigmaSq : ℝ) :
    frobeniusTikhonovRightSol B (0 : Matrix p n ℂ) sigmaSq = 0 := by
  simp [frobeniusTikhonovRightSol]

/-- The right Tikhonov solution at `B = 0` is zero. -/
@[simp, grind =]
theorem frobeniusTikhonovRightSol_zero_right {p m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] (W : Matrix p n ℂ) (sigmaSq : ℝ) :
    frobeniusTikhonovRightSol (0 : Matrix m n ℂ) W sigmaSq = 0 := by
  simp [frobeniusTikhonovRightSol]

/-- Evaluating `PaperLib.Optimization.frobeniusTikhonovRightSol` at `sigmaSq = 0` gives
`W * Bᴴ * (B * Bᴴ)⁻¹`. -/
@[simp, grind =]
theorem frobeniusTikhonovRightSol_zero_param {p m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] (B : Matrix m n ℂ) (W : Matrix p n ℂ) :
    frobeniusTikhonovRightSol B W 0 = W * Bᴴ * (B * Bᴴ)⁻¹ := by
  simp [frobeniusTikhonovRightSol]

/-- For `0 < sigmaSq`, `B * Bᴴ + (sigmaSq : 𝕜) • (1 : Matrix m m 𝕜)` is Hermitian positive
definite. -/
theorem posDef_mul_conjTranspose_add_smul_one {𝕜 m n : Type*} [RCLike 𝕜]
    [DecidableEq m] [Fintype n] (B : Matrix m n 𝕜) {sigmaSq : ℝ} (hsigma : 0 < sigmaSq) :
    (B * Bᴴ + (sigmaSq : 𝕜) • (1 : Matrix m m 𝕜)).PosDef := by
  simpa only [Matrix.conjTranspose_conjTranspose] using
    posDef_conjTranspose_mul_add_smul_one Bᴴ hsigma

/-- For `0 < sigmaSq`, `B * Bᴴ + (sigmaSq : 𝕜) • (1 : Matrix m m 𝕜)` is nonsingular (`IsUnit`). -/
theorem isUnit_mul_conjTranspose_add_smul_one {𝕜 m n : Type*} [RCLike 𝕜]
    [Fintype m] [DecidableEq m] [Fintype n]
    (B : Matrix m n 𝕜) {sigmaSq : ℝ} (hsigma : 0 < sigmaSq) :
    IsUnit (B * Bᴴ + (sigmaSq : 𝕜) • (1 : Matrix m m 𝕜)) :=
  (posDef_mul_conjTranspose_add_smul_one B hsigma).isUnit

/-- Conjugate-transpose duality between right and left Tikhonov objectives. -/
theorem frobeniusTikhonovRightObj_eq_left {p m n : Type*} [Fintype p] [Fintype m] [Fintype n]
    (B : Matrix m n ℂ) (W : Matrix p n ℂ) (sigmaSq : ℝ) (X : Matrix p m ℂ) :
    frobeniusTikhonovRightObj B W sigmaSq X = frobeniusTikhonovLeftObj Bᴴ Wᴴ sigmaSq Xᴴ := by
  rw [frobeniusTikhonovRightObj_def, frobeniusTikhonovLeftObj_def,
    ← Matrix.frobenius_norm_conjTranspose (X * B - W), ← Matrix.frobenius_norm_conjTranspose X,
    Matrix.conjTranspose_sub, Matrix.conjTranspose_mul]

/-- Conjugate-transpose duality between right and left Tikhonov solutions. -/
theorem frobeniusTikhonovRightSol_eq_left {p m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    (B : Matrix m n ℂ) (W : Matrix p n ℂ) (sigmaSq : ℝ) :
    frobeniusTikhonovRightSol B W sigmaSq = (frobeniusTikhonovLeftSol Bᴴ Wᴴ sigmaSq)ᴴ := by
  rw [frobeniusTikhonovRightSol_def, frobeniusTikhonovLeftSol_def,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.conjTranspose_nonsing_inv, Matrix.conjTranspose_add, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_conjTranspose,
    Matrix.conjTranspose_smul, Matrix.conjTranspose_one, RCLike.star_def, Complex.conj_ofReal,
    Matrix.mul_assoc]

/-- First-order normal equation
`frobeniusTikhonovRightSol B W sigmaSq * (B * Bᴴ + (sigmaSq : ℂ) • 1) = W * Bᴴ`
for `0 < sigmaSq`. -/
theorem stationary_eq_frobeniusTikhonovRightSol {p m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] (B : Matrix m n ℂ) (W : Matrix p n ℂ) {sigmaSq : ℝ} (hsigma : 0 < sigmaSq) :
    frobeniusTikhonovRightSol B W sigmaSq * (B * Bᴴ + (sigmaSq : ℂ) • (1 : Matrix m m ℂ)) =
      W * Bᴴ := by
  have hdet : IsUnit (B * Bᴴ + (sigmaSq : ℂ) • (1 : Matrix m m ℂ)).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_mul_conjTranspose_add_smul_one B hsigma)
  rw [frobeniusTikhonovRightSol_def, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet,
    Matrix.mul_one]

/-- Exact completing-the-square expansion of `PaperLib.Optimization.frobeniusTikhonovRightObj`
around any reference matrix `X₀ : Matrix p m ℂ`. -/
theorem frobeniusTikhonovRightObj_eq_add {p m n : Type*} [Fintype p] [Fintype m] [Fintype n]
    [DecidableEq m] (B : Matrix m n ℂ) (W : Matrix p n ℂ) (sigmaSq : ℝ) (X₀ X : Matrix p m ℂ) :
    frobeniusTikhonovRightObj B W sigmaSq X =
      frobeniusTikhonovRightObj B W sigmaSq X₀ +
        2 * RCLike.re
          (⟪X - X₀, X₀ * (B * Bᴴ + (sigmaSq : ℂ) • (1 : Matrix m m ℂ)) - W * Bᴴ⟫_ℂ) +
        (‖(X - X₀) * B‖ ^ 2 + sigmaSq * ‖X - X₀‖ ^ 2) := by
  rw [frobeniusTikhonovRightObj_eq_left, frobeniusTikhonovRightObj_eq_left,
    frobeniusTikhonovLeftObj_eq_add Bᴴ Wᴴ sigmaSq X₀ᴴ Xᴴ]
  have hre : RCLike.re
      (⟪Xᴴ - X₀ᴴ, (Bᴴᴴ * Bᴴ + (sigmaSq : ℂ) • (1 : Matrix m m ℂ)) * X₀ᴴ - Bᴴᴴ * Wᴴ⟫_ℂ) =
      RCLike.re
        (⟪X - X₀, X₀ * (B * Bᴴ + (sigmaSq : ℂ) • (1 : Matrix m m ℂ)) - W * Bᴴ⟫_ℂ) := by
    rw [← re_frobenius_inner_conjTranspose (X - X₀)
      (X₀ * (B * Bᴴ + (sigmaSq : ℂ) • (1 : Matrix m m ℂ)) - W * Bᴴ)]
    congr 2
    · rw [Matrix.conjTranspose_sub]
    · simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
        Matrix.conjTranspose_one, RCLike.star_def, Complex.conj_ofReal]
  have hnormB : ‖Bᴴ * (Xᴴ - X₀ᴴ)‖ ^ 2 = ‖(X - X₀) * B‖ ^ 2 := by
    rw [← Matrix.frobenius_norm_conjTranspose ((X - X₀) * B), Matrix.conjTranspose_mul,
      Matrix.conjTranspose_sub]
  have hnormX : ‖Xᴴ - X₀ᴴ‖ ^ 2 = ‖X - X₀‖ ^ 2 := by
    rw [← Matrix.frobenius_norm_conjTranspose (X - X₀), Matrix.conjTranspose_sub]
  rw [hre, hnormB, hnormX]

/-- Global unconstrained optimality of `PaperLib.Optimization.frobeniusTikhonovRightSol` on
`Set.univ` for `0 < sigmaSq`. -/
theorem isMinOn_univ_frobeniusTikhonovRightSol {p m n : Type*} [Fintype p] [Fintype m] [Fintype n]
    [DecidableEq m] (B : Matrix m n ℂ) (W : Matrix p n ℂ) {sigmaSq : ℝ} (hsigma : 0 < sigmaSq) :
    IsMinOn (frobeniusTikhonovRightObj B W sigmaSq) Set.univ
      (frobeniusTikhonovRightSol B W sigmaSq) := by
  intro X _
  change frobeniusTikhonovRightObj B W sigmaSq (frobeniusTikhonovRightSol B W sigmaSq) ≤
    frobeniusTikhonovRightObj B W sigmaSq X
  rw [frobeniusTikhonovRightObj_eq_left, frobeniusTikhonovRightSol_eq_left,
    Matrix.conjTranspose_conjTranspose, frobeniusTikhonovRightObj_eq_left]
  exact isMinOn_univ_frobeniusTikhonovLeftSol Bᴴ Wᴴ hsigma (Set.mem_univ Xᴴ)

/-- Uniqueness of the global unconstrained minimizer of
`PaperLib.Optimization.frobeniusTikhonovRightObj` for `0 < sigmaSq`. -/
theorem eq_frobeniusTikhonovRightSol_of_isMinOn {p m n : Type*} [Fintype p] [Fintype m] [Fintype n]
    [DecidableEq m] (B : Matrix m n ℂ) (W : Matrix p n ℂ) {sigmaSq : ℝ} (hsigma : 0 < sigmaSq)
    {X : Matrix p m ℂ} (hmin : IsMinOn (frobeniusTikhonovRightObj B W sigmaSq) Set.univ X) :
    X = frobeniusTikhonovRightSol B W sigmaSq := by
  have hminL : IsMinOn (frobeniusTikhonovLeftObj Bᴴ Wᴴ sigmaSq) Set.univ Xᴴ := by
    intro Y _
    have hY : frobeniusTikhonovRightObj B W sigmaSq X ≤
        frobeniusTikhonovRightObj B W sigmaSq Yᴴ := hmin (Set.mem_univ Yᴴ)
    rw [frobeniusTikhonovRightObj_eq_left, frobeniusTikhonovRightObj_eq_left,
      Matrix.conjTranspose_conjTranspose] at hY
    exact hY
  have heq := eq_frobeniusTikhonovLeftSol_of_isMinOn Bᴴ Wᴴ hsigma hminL
  rw [frobeniusTikhonovRightSol_eq_left, ← heq, Matrix.conjTranspose_conjTranspose]

/-- Right-multiplication slack regime (`‖W * B.pinv‖_F^2 ≤ P`): `W * B.pinv` minimizes
`X ↦ ‖X * B - W‖_F^2` on `{X | ‖X‖_F^2 ≤ P}`. -/
theorem isMinOn_ball_mul_pinv_of_norm_sq_le {p m n : Type*} [Fintype p] [Fintype m] [Fintype n]
    (B : Matrix m n ℂ) (W : Matrix p n ℂ) {P : ℝ} (hP : ‖W * B.pinv‖ ^ 2 ≤ P) :
    IsMinOn (fun X : Matrix p m ℂ => ‖X * B - W‖ ^ 2) {X | ‖X‖ ^ 2 ≤ P} (W * B.pinv) := by
  have hnorm_eq : ∀ Y : Matrix p m ℂ, ‖Y * B - W‖ ^ 2 = ‖Bᴴ * Yᴴ - Wᴴ‖ ^ 2 := fun Y => by
    rw [← Matrix.frobenius_norm_conjTranspose (Y * B - W), Matrix.conjTranspose_sub,
      Matrix.conjTranspose_mul]
  have hP' : ‖(Bᴴ).pinv * Wᴴ‖ ^ 2 ≤ P := by
    rwa [Matrix.pinv_conjTranspose, ← Matrix.conjTranspose_mul, Matrix.frobenius_norm_conjTranspose]
  have hmin := isMinOn_ball_pinv_mul_of_norm_sq_le Bᴴ Wᴴ hP'
  intro X hX
  change ‖(W * B.pinv) * B - W‖ ^ 2 ≤ ‖X * B - W‖ ^ 2
  rw [hnorm_eq, hnorm_eq, Matrix.conjTranspose_mul, ← Matrix.pinv_conjTranspose]
  exact hmin (by simpa only [Set.mem_ofPred_eq, Matrix.frobenius_norm_conjTranspose] using hX)

/-- Right-multiplication active KKT optimality: if `0 < sigmaSq` and
`‖frobeniusTikhonovRightSol B W sigmaSq‖_F^2 = P`, then `frobeniusTikhonovRightSol B W sigmaSq`
minimizes `X ↦ ‖X * B - W‖_F^2` on `{X | ‖X‖_F^2 ≤ P}`. -/
theorem isMinOn_ball_frobeniusTikhonovRightSol {p m n : Type*} [Fintype p] [Fintype m] [Fintype n]
    [DecidableEq m] (B : Matrix m n ℂ) (W : Matrix p n ℂ) {sigmaSq P : ℝ}
    (hsigma : 0 < sigmaSq) (hnorm : ‖frobeniusTikhonovRightSol B W sigmaSq‖ ^ 2 = P) :
    IsMinOn (fun X : Matrix p m ℂ => ‖X * B - W‖ ^ 2) {X | ‖X‖ ^ 2 ≤ P}
      (frobeniusTikhonovRightSol B W sigmaSq) := by
  have hnorm_eq : ∀ Y : Matrix p m ℂ, ‖Y * B - W‖ ^ 2 = ‖Bᴴ * Yᴴ - Wᴴ‖ ^ 2 := fun Y => by
    rw [← Matrix.frobenius_norm_conjTranspose (Y * B - W), Matrix.conjTranspose_sub,
      Matrix.conjTranspose_mul]
  have hnormL : ‖frobeniusTikhonovLeftSol Bᴴ Wᴴ sigmaSq‖ ^ 2 = P := by
    rwa [frobeniusTikhonovRightSol_eq_left, Matrix.frobenius_norm_conjTranspose] at hnorm
  have hmin := isMinOn_ball_frobeniusTikhonovLeftSol Bᴴ Wᴴ hsigma hnormL
  intro X hX
  change ‖frobeniusTikhonovRightSol B W sigmaSq * B - W‖ ^ 2 ≤ ‖X * B - W‖ ^ 2
  rw [hnorm_eq, hnorm_eq, frobeniusTikhonovRightSol_eq_left, Matrix.conjTranspose_conjTranspose]
  exact hmin (by simpa only [Set.mem_ofPred_eq, Matrix.frobenius_norm_conjTranspose] using hX)

/-- Right-multiplication active KKT uniqueness: if `0 < sigmaSq` and
`‖frobeniusTikhonovRightSol B W sigmaSq‖_F^2 = P`, then `frobeniusTikhonovRightSol B W sigmaSq`
is the unique global minimizer of `X ↦ ‖X * B - W‖_F^2` on `{X | ‖X‖_F^2 ≤ P}`. -/
theorem eq_frobeniusTikhonovRightSol_of_isMinOn_ball {p m n : Type*} [Fintype p] [Fintype m]
    [Fintype n] [DecidableEq m] (B : Matrix m n ℂ) (W : Matrix p n ℂ) {sigmaSq P : ℝ}
    (hsigma : 0 < sigmaSq) (hnorm : ‖frobeniusTikhonovRightSol B W sigmaSq‖ ^ 2 = P)
    {X : Matrix p m ℂ} (hX : X ∈ {Y : Matrix p m ℂ | ‖Y‖ ^ 2 ≤ P})
    (hmin : IsMinOn (fun Y : Matrix p m ℂ => ‖Y * B - W‖ ^ 2) {Y | ‖Y‖ ^ 2 ≤ P} X) :
    X = frobeniusTikhonovRightSol B W sigmaSq := by
  have hnorm_eq : ∀ Y : Matrix p m ℂ, ‖Y * B - W‖ ^ 2 = ‖Bᴴ * Yᴴ - Wᴴ‖ ^ 2 := fun Y => by
    rw [← Matrix.frobenius_norm_conjTranspose (Y * B - W), Matrix.conjTranspose_sub,
      Matrix.conjTranspose_mul]
  have hnormL : ‖frobeniusTikhonovLeftSol Bᴴ Wᴴ sigmaSq‖ ^ 2 = P := by
    rwa [frobeniusTikhonovRightSol_eq_left, Matrix.frobenius_norm_conjTranspose] at hnorm
  have hX' : Xᴴ ∈ {Y : Matrix m p ℂ | ‖Y‖ ^ 2 ≤ P} := by
    simpa only [Set.mem_ofPred_eq, Matrix.frobenius_norm_conjTranspose] using hX
  have hminL : IsMinOn (fun Y : Matrix m p ℂ => ‖Bᴴ * Y - Wᴴ‖ ^ 2) {Y | ‖Y‖ ^ 2 ≤ P} Xᴴ := by
    intro Y hY
    change ‖Bᴴ * Xᴴ - Wᴴ‖ ^ 2 ≤ ‖Bᴴ * Y - Wᴴ‖ ^ 2
    rw [← hnorm_eq X, ← Matrix.conjTranspose_conjTranspose Y, ← hnorm_eq Yᴴ]
    exact hmin (by simpa only [Set.mem_ofPred_eq, Matrix.frobenius_norm_conjTranspose] using hY)
  have heq := eq_frobeniusTikhonovLeftSol_of_isMinOn_ball Bᴴ Wᴴ hsigma hnormL hX' hminL
  rw [frobeniusTikhonovRightSol_eq_left, ← heq, Matrix.conjTranspose_conjTranspose]

/-- Push-through duality `frobeniusTikhonovLeftSol A W lam =
Aᴴ * (A * Aᴴ + (lam : ℂ) • 1)⁻¹ * W` for `0 < lam`. -/
theorem frobeniusTikhonovLeftSol_eq_conjTranspose_mul_inv {p m n : Type*}
    [Fintype p] [DecidableEq p] [Fintype m] [DecidableEq m]
    (A : Matrix p m ℂ) (W : Matrix p n ℂ) {lam : ℝ} (hlam : 0 < lam) :
    frobeniusTikhonovLeftSol A W lam =
      Aᴴ * (A * Aᴴ + (lam : ℂ) • (1 : Matrix p p ℂ))⁻¹ * W := by
  have hdetP : IsUnit (Aᴴ * A + (lam : ℂ) • (1 : Matrix m m ℂ)).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_conjTranspose_mul_add_smul_one A hlam)
  have hdetQ : IsUnit (A * Aᴴ + (lam : ℂ) • (1 : Matrix p p ℂ)).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_mul_conjTranspose_add_smul_one A hlam)
  have hinter : (Aᴴ * A + (lam : ℂ) • (1 : Matrix m m ℂ)) * Aᴴ =
      Aᴴ * (A * Aᴴ + (lam : ℂ) • (1 : Matrix p p ℂ)) := by
    simp [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc, Matrix.smul_mul, Matrix.mul_smul]
  have hker : (Aᴴ * A + (lam : ℂ) • (1 : Matrix m m ℂ))⁻¹ * Aᴴ =
      Aᴴ * (A * Aᴴ + (lam : ℂ) • (1 : Matrix p p ℂ))⁻¹ := by
    calc (Aᴴ * A + (lam : ℂ) • (1 : Matrix m m ℂ))⁻¹ * Aᴴ
        = (Aᴴ * A + (lam : ℂ) • (1 : Matrix m m ℂ))⁻¹ * Aᴴ *
            ((A * Aᴴ + (lam : ℂ) • (1 : Matrix p p ℂ)) *
              (A * Aᴴ + (lam : ℂ) • (1 : Matrix p p ℂ))⁻¹) := by
            rw [Matrix.mul_nonsing_inv _ hdetQ, Matrix.mul_one]
      _ = ((Aᴴ * A + (lam : ℂ) • (1 : Matrix m m ℂ))⁻¹ *
            (Aᴴ * A + (lam : ℂ) • (1 : Matrix m m ℂ))) * Aᴴ *
            (A * Aᴴ + (lam : ℂ) • (1 : Matrix p p ℂ))⁻¹ := by
            simp only [Matrix.mul_assoc, hinter]
      _ = Aᴴ * (A * Aᴴ + (lam : ℂ) • (1 : Matrix p p ℂ))⁻¹ := by
            rw [Matrix.nonsing_inv_mul _ hdetP, Matrix.one_mul]
  rw [frobeniusTikhonovLeftSol_def, hker]

end RightTikhonov

end PaperLib.Optimization
