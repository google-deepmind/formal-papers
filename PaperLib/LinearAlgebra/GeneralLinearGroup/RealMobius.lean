module

public import PaperLib.LinearAlgebra.GeneralLinearGroup.ProjectiveSpecialLinear
public import TauCeti.Topology.Compactification.OnePoint.ProjectiveLine

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Algebra.Field.LinearFractional

/-!
# Real Projective Line Action and Intrinsic Möbius Interval Calculus for `PSL(2, ℝ)`

This module connects the projective descent `glPosToPSL2R` and diagonal
scaling elements to the Möbius action on the projective line `OnePoint ℝ`, and develops both the
coordinate real Möbius calculus (`Real.mobiusFun`) and the intrinsic coordinate-free real Möbius
evaluation calculus (`Matrix.ProjectiveSpecialLinearGroup.evalReal`) on intervals under standard
Lean axioms:

- **`OnePoint` action bridges & scaling injectivity**: compatibility of `glPosToPSL2R` and
  `ofEntries` with the Möbius action on `OnePoint ℝ`, explicit action formulas and injectivity for
  `Matrix.ProjectiveSpecialLinearGroup.scaleDiag` and `Matrix.ProjGenLinGroup.scaleDiag`.
- **Coordinate real Möbius calculus (`Real.mobiusFun`)**: strict monotonicity, continuity, and
  half-open interval bijectivity of `x ↦ (a * x + b) / (c * x + d)` when `0 < a * d - b * c` and
  `c * x + d ≠ 0` on `[u, v]`, together with a concrete benchmark on `[0, 1) → [1, 3 / 2)`.
- **Intrinsic `PSL(2, ℝ)` real Möbius evaluation (`HasNoPoleAt`, `HasNoPoleOn`, `evalReal`)**:
  pole-avoidance predicates, real evaluation on `ℝ`, identity/scaling/translation/composition/
  inversion laws, agreement with `Real.mobiusFun` on `glPosToPSL2R (ofEntries a b c d hdet)`, and
  coordinate-free strict monotonicity, continuity, and `[u, v)` bijectivity on pole-free intervals,
  plus a concrete transpose product-reversal witness on `OnePoint ℝ`.

## Main declarations

* `OnePoint.glPosToPSL2R_smul`, `OnePoint.ofEntries_smul_coe_eq_ite`,
  `OnePoint.ofEntries_smul_infty_eq_ite`, `OnePoint.glPosToPSL2R_ofEntries_smul_coe_eq_ite`,
  `OnePoint.glPosToPSL2R_ofEntries_smul_infty_eq_ite`, `OnePoint.ofEntries_smul_coe_eq_mobiusFun`,
  `OnePoint.glPosToPSL2R_ofEntries_smul_coe_eq_mobiusFun`
* `Matrix.ProjectiveSpecialLinearGroup.scaleDiag_smul_coe`,
  `Matrix.ProjectiveSpecialLinearGroup.scaleDiag_smul_infty`,
  `Matrix.ProjectiveSpecialLinearGroup.scaleDiag_inj`,
  `Matrix.ProjectiveSpecialLinearGroup.scaleDiag_eq_one_iff`
* `Matrix.ProjGenLinGroup.scaleDiag_smul_coe`, `Matrix.ProjGenLinGroup.scaleDiag_smul_infty`,
  `Matrix.ProjGenLinGroup.scaleDiag_inj`, `Matrix.ProjGenLinGroup.scaleDiag_eq_one_iff`
* `Real.mobiusFun`, `Real.mobiusFun_def`, `Real.mobiusFun_apply`,
  `Real.strictMonoOn_mobiusFun_Icc`, `Real.strictMonoOn_mobiusFun_Ico`,
  `Real.continuousOn_mobiusFun_Icc`, `Real.continuousOn_mobiusFun_Ico`,
  `Real.bijOn_mobiusFun_Ico`, `Real.bijOn_mobiusFun_Ico_benchmark`
* `Matrix.ProjectiveSpecialLinearGroup.HasNoPoleAt`,
  `Matrix.ProjectiveSpecialLinearGroup.HasNoPoleOn`,
  `Matrix.ProjectiveSpecialLinearGroup.evalReal`,
  `Matrix.ProjectiveSpecialLinearGroup.coe_evalReal`,
  `Matrix.ProjectiveSpecialLinearGroup.evalReal_one`,
  `Matrix.ProjectiveSpecialLinearGroup.evalReal_scaleDiag`,
  `Matrix.ProjectiveSpecialLinearGroup.evalReal_upperRightHom`,
  `Matrix.ProjectiveSpecialLinearGroup.hasNoPoleAt_mul`,
  `Matrix.ProjectiveSpecialLinearGroup.evalReal_mul`,
  `Matrix.ProjectiveSpecialLinearGroup.hasNoPoleAt_inv_evalReal`,
  `Matrix.ProjectiveSpecialLinearGroup.evalReal_inv_evalReal`,
  `Matrix.ProjectiveSpecialLinearGroup.exists_eq_glPosToPSL2R_ofEntries`,
  `Matrix.ProjectiveSpecialLinearGroup.hasNoPoleAt_glPosToPSL2R_ofEntries_iff`,
  `Matrix.ProjectiveSpecialLinearGroup.evalReal_glPosToPSL2R_ofEntries`,
  `Matrix.ProjectiveSpecialLinearGroup.strictMonoOn_evalReal_Icc`,
  `Matrix.ProjectiveSpecialLinearGroup.continuousOn_evalReal_Icc`,
  `Matrix.ProjectiveSpecialLinearGroup.strictMonoOn_evalReal_Ico`,
  `Matrix.ProjectiveSpecialLinearGroup.continuousOn_evalReal_Ico`,
  `Matrix.ProjectiveSpecialLinearGroup.bijOn_evalReal_Ico`,
  `Matrix.ProjectiveSpecialLinearGroup.transpose_mul_ne_mul_transpose_scaleDiag_upperRightHom`

## References

* Alexey Teplinsky, *Linear-fractional rotational interval exchange transformations*,
  arXiv:2609.40261 (2026) (source licensed under CC BY 4.0).
-/

public section

open scoped MatrixGroups OnePoint

/-! ### 1. `OnePoint` Action Bridges and Scaling Injectivity -/

namespace OnePoint

/-- The `PSL(2, ℝ)` action of `Matrix.GLPos.toPSL g` on `OnePoint ℝ` agrees with the `GL(2, ℝ)`
Möbius action of `g`. -/
theorem glPosToPSL2R_smul (g : GL(2, ℝ)⁺) (c : OnePoint ℝ) :
    Matrix.GLPos.toPSL g • c = (g : GL (Fin 2) ℝ) • c := by
  rw [Matrix.GLPos.toPSL_apply, OnePoint.pslMk_smul]
  have hs_pos : 0 < (g : GL (Fin 2) ℝ).det.val ^ ((Fintype.card (Fin 2) : ℝ)⁻¹) :=
    Real.rpow_pos_of_pos g.property _
  let u : ℝˣ := Units.mk0 ((g : GL (Fin 2) ℝ).det.val ^ ((Fintype.card (Fin 2) : ℝ)⁻¹)) hs_pos.ne'
  have hmul : (g : GL (Fin 2) ℝ) =
      Matrix.GeneralLinearGroup.scalar (Fin 2) u *
        ((Matrix.GLPos.toSL g : SL(2, ℝ)) : GL (Fin 2) ℝ) := by
    apply Units.ext
    rw [Units.val_mul, Matrix.GeneralLinearGroup.coe_scalar,
      Matrix.SpecialLinearGroup.coe_GL_coe_matrix, Matrix.GLPos.toSL_coe_matrix]
    ext i j
    simp only [u, Matrix.scalar_apply, Matrix.diagonal_mul, Matrix.smul_apply, smul_eq_mul,
      Units.val_mk0]
    rw [← mul_assoc, mul_inv_cancel₀ hs_pos.ne', one_mul]
  rw [hmul, mul_smul, TauCeti.scalar_smul_onePoint_eq_self]

/-- The Möbius action of `ofEntries a b c d hdet` on an affine point `x : ℝ`. -/
theorem ofEntries_smul_coe_eq_ite (a b c d : ℝ) (hdet : 0 < a * d - b * c) (x : ℝ) :
    (Matrix.GeneralLinearGroup.ofEntries a b c d hdet : GL (Fin 2) ℝ) • (x : OnePoint ℝ) =
      if c * x + d = 0 then ∞ else (((a * x + b) / (c * x + d) : ℝ) : OnePoint ℝ) := by
  rw [OnePoint.smul_some_eq_ite]; simp

/-- The Möbius action of `ofEntries a b c d hdet` on `∞`. -/
theorem ofEntries_smul_infty_eq_ite (a b c d : ℝ) (hdet : 0 < a * d - b * c) :
    (Matrix.GeneralLinearGroup.ofEntries a b c d hdet : GL (Fin 2) ℝ) • (∞ : OnePoint ℝ) =
      if c = 0 then ∞ else ((a / c : ℝ) : OnePoint ℝ) := by
  rw [OnePoint.smul_infty_eq_ite]; simp

/-- The `PSL(2, ℝ)` action of `Matrix.GLPos.toPSL (ofEntries a b c d hdet)` on an affine point
`x : ℝ`. -/
theorem glPosToPSL2R_ofEntries_smul_coe_eq_ite (a b c d : ℝ) (hdet : 0 < a * d - b * c) (x : ℝ) :
    Matrix.GLPos.toPSL (Matrix.GeneralLinearGroup.ofEntries a b c d hdet) • (x : OnePoint ℝ) =
      if c * x + d = 0 then ∞ else (((a * x + b) / (c * x + d) : ℝ) : OnePoint ℝ) := by
  rw [glPosToPSL2R_smul, ofEntries_smul_coe_eq_ite]

/-- The `PSL(2, ℝ)` action of `Matrix.GLPos.toPSL (ofEntries a b c d hdet)` on `∞`. -/
theorem glPosToPSL2R_ofEntries_smul_infty_eq_ite (a b c d : ℝ) (hdet : 0 < a * d - b * c) :
    Matrix.GLPos.toPSL (Matrix.GeneralLinearGroup.ofEntries a b c d hdet) • (∞ : OnePoint ℝ) =
      if c = 0 then ∞ else ((a / c : ℝ) : OnePoint ℝ) := by
  rw [glPosToPSL2R_smul, ofEntries_smul_infty_eq_ite]

end OnePoint

namespace Matrix.ProjectiveSpecialLinearGroup

/-- Positive diagonal scaling `scaleDiag r` acts on `x : ℝ` in `OnePoint ℝ` by `r * x`. -/
@[simp] theorem scaleDiag_smul_coe (r : ℝ) (hr : 0 < r) (x : ℝ) :
    scaleDiag r hr • (x : OnePoint ℝ) = ((r * x : ℝ) : OnePoint ℝ) := by
  rw [scaleDiag_def, OnePoint.glPosToPSL2R_smul, GeneralLinearGroup.glPosScaleDiag_def,
    OnePoint.ofEntries_smul_coe_eq_ite]
  simp

/-- Positive diagonal scaling `scaleDiag r` fixes `∞` in `OnePoint ℝ`. -/
@[simp] theorem scaleDiag_smul_infty (r : ℝ) (hr : 0 < r) :
    scaleDiag r hr • (∞ : OnePoint ℝ) = ∞ := by
  rw [scaleDiag_def, OnePoint.glPosToPSL2R_smul, GeneralLinearGroup.glPosScaleDiag_def,
    OnePoint.ofEntries_smul_infty_eq_ite]
  simp

/-- Two positive diagonal scaling elements in `PSL(2, ℝ)` agree iff their scaling factors agree. -/
@[simp] theorem scaleDiag_inj {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    scaleDiag r hr = scaleDiag s hs ↔ r = s := by
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; rfl⟩
  have h1 := congrArg (· • ((1 : ℝ) : OnePoint ℝ)) h
  simpa using h1

/-- A positive diagonal scaling element in `PSL(2, ℝ)` equals `1` iff its scaling factor is `1`. -/
@[simp] theorem scaleDiag_eq_one_iff {r : ℝ} (hr : 0 < r) : scaleDiag r hr = 1 ↔ r = 1 := by
  rw [← scaleDiag_one, scaleDiag_inj hr zero_lt_one]

end Matrix.ProjectiveSpecialLinearGroup

namespace Matrix.ProjGenLinGroup

/-- Diagonal scaling `scaleDiag v` acts on `x : K` in `OnePoint K` by `v * x`. -/
@[simp] theorem scaleDiag_smul_coe {K : Type*} [Field K] [DecidableEq K] (v : K) (hv : v ≠ 0)
    (x : K) : scaleDiag v hv • (x : OnePoint K) = ((v * x : K) : OnePoint K) := by
  rw [scaleDiag_def, OnePoint.pglMk_smul, OnePoint.smul_some_eq_ite]; simp

/-- Diagonal scaling `scaleDiag v` fixes `∞` in `OnePoint K`. -/
@[simp] theorem scaleDiag_smul_infty {K : Type*} [Field K] [DecidableEq K] (v : K) (hv : v ≠ 0) :
    scaleDiag v hv • (∞ : OnePoint K) = ∞ := by
  rw [scaleDiag_def, OnePoint.pglMk_smul, OnePoint.smul_infty_eq_self_iff]; simp

/-- Two diagonal scaling elements in `PGL(2, K)` agree iff their scaling factors agree. -/
@[simp] theorem scaleDiag_inj {K : Type*} [Field K] {u v : K} (hu : u ≠ 0) (hv : v ≠ 0) :
    scaleDiag u hu = scaleDiag v hv ↔ u = v := by
  classical
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; rfl⟩
  have h1 := congrArg (· • ((1 : K) : OnePoint K)) h
  simpa using h1

/-- A diagonal scaling element in `PGL(2, K)` equals `1` iff its scaling factor is `1`. -/
@[simp] theorem scaleDiag_eq_one_iff {K : Type*} [Field K] {v : K} (hv : v ≠ 0) :
    scaleDiag v hv = 1 ↔ v = 1 := by
  rw [← scaleDiag_one, scaleDiag_inj hv one_ne_zero]

end Matrix.ProjGenLinGroup

/-! ### 2. Coordinate Real Möbius Calculus (`Real.mobiusFun`) -/

namespace Real

/-- The affine real Möbius transformation `x ↦ (a * x + b) / (c * x + d)`. -/
noncomputable def mobiusFun (a b c d x : ℝ) : ℝ := (a * x + b) / (c * x + d)

/-- Defining functional formula for `Real.mobiusFun`. -/
theorem mobiusFun_def (a b c d : ℝ) :
    mobiusFun a b c d = fun x ↦ (a * x + b) / (c * x + d) := by rfl

/-- Pointwise evaluation formula for `Real.mobiusFun`. -/
@[simp] theorem mobiusFun_apply (a b c d x : ℝ) :
    mobiusFun a b c d x = (a * x + b) / (c * x + d) := by rfl

private lemma denom_mul_denom_pos_of_forall_ne_zero {c d u v x y : ℝ}
    (hden : ∀ z ∈ Set.Icc u v, c * z + d ≠ 0) (hx : x ∈ Set.Icc u v) (hy : y ∈ Set.Icc u v) :
    0 < (c * y + d) * (c * x + d) := by
  have hne : (c * y + d) * (c * x + d) ≠ 0 := mul_ne_zero (hden y hy) (hden x hx)
  refine lt_of_le_of_ne (not_lt.mp fun hneg ↦ ?_) hne.symm
  have hmem0 : (0 : ℝ) ∈ Set.uIcc (c * x + d) (c * y + d) := by
    rcases mul_neg_iff.mp hneg with ⟨hy_pos, hx_neg⟩ | ⟨hy_neg, hx_pos⟩
    · exact Set.mem_uIcc_of_le hx_neg.le hy_pos.le
    · exact Set.mem_uIcc_of_ge hy_neg.le hx_pos.le
  have hcont : Continuous fun z : ℝ ↦ c * z + d :=
    (continuous_const.mul continuous_id).add continuous_const
  obtain ⟨z, hz_uIcc, hz0⟩ := intermediate_value_uIcc hcont.continuousOn hmem0
  exact hden z (Set.uIcc_subset_Icc hx hy hz_uIcc) hz0

/-- If `0 < a * d - b * c` and `c * x + d ≠ 0` on `[u, v]`, then `Real.mobiusFun a b c d` is
strictly increasing on `[u, v]`. -/
theorem strictMonoOn_mobiusFun_Icc {a b c d u v : ℝ} (hdet : 0 < a * d - b * c)
    (hden : ∀ x ∈ Set.Icc u v, c * x + d ≠ 0) :
    StrictMonoOn (mobiusFun a b c d) (Set.Icc u v) := by
  intro x hx y hy hxy
  have hprod : 0 < (c * y + d) * (c * x + d) :=
    denom_mul_denom_pos_of_forall_ne_zero hden hx hy
  have hdiff : mobiusFun a b c d y - mobiusFun a b c d x =
      (a * d - b * c) * (y - x) / ((c * y + d) * (c * x + d)) := by
    simpa [mobiusFun_apply] using TauCeti.moebius_sub_moebius (hden x hx) (hden y hy)
  have hpos : 0 < mobiusFun a b c d y - mobiusFun a b c d x := by
    rw [hdiff]; exact div_pos (mul_pos hdet (sub_pos.mpr hxy)) hprod
  linarith

/-- If `0 < a * d - b * c` and `c * x + d ≠ 0` on `[u, v]`, then `Real.mobiusFun a b c d` is
strictly increasing on `[u, v)`. -/
theorem strictMonoOn_mobiusFun_Ico {a b c d u v : ℝ} (hdet : 0 < a * d - b * c)
    (hden : ∀ x ∈ Set.Icc u v, c * x + d ≠ 0) :
    StrictMonoOn (mobiusFun a b c d) (Set.Ico u v) :=
  (strictMonoOn_mobiusFun_Icc hdet hden).mono Set.Ico_subset_Icc_self

/-- If `c * x + d ≠ 0` on `[u, v]`, then `Real.mobiusFun a b c d` is continuous on `[u, v]`. -/
theorem continuousOn_mobiusFun_Icc {a b c d u v : ℝ}
    (hden : ∀ x ∈ Set.Icc u v, c * x + d ≠ 0) :
    ContinuousOn (mobiusFun a b c d) (Set.Icc u v) := by
  have hnum : ContinuousOn (fun x : ℝ ↦ a * x + b) (Set.Icc u v) :=
    ((continuous_const.mul continuous_id).add continuous_const).continuousOn
  have hdenC : ContinuousOn (fun x : ℝ ↦ c * x + d) (Set.Icc u v) :=
    ((continuous_const.mul continuous_id).add continuous_const).continuousOn
  exact (hnum.div hdenC hden).congr fun _ _ ↦ mobiusFun_apply a b c d _

/-- If `c * x + d ≠ 0` on `[u, v]`, then `Real.mobiusFun a b c d` is continuous on `[u, v)`. -/
theorem continuousOn_mobiusFun_Ico {a b c d u v : ℝ}
    (hden : ∀ x ∈ Set.Icc u v, c * x + d ≠ 0) :
    ContinuousOn (mobiusFun a b c d) (Set.Ico u v) :=
  (continuousOn_mobiusFun_Icc hden).mono Set.Ico_subset_Icc_self

/-- When `u < v`, `0 < a * d - b * c`, and `c * x + d ≠ 0` throughout `[u, v]`,
`Real.mobiusFun a b c d` maps `[u, v)` bijectively onto
`[mobiusFun a b c d u, mobiusFun a b c d v)`. -/
theorem bijOn_mobiusFun_Ico {a b c d u v : ℝ} (hdet : 0 < a * d - b * c)
    (hden : ∀ x ∈ Set.Icc u v, c * x + d ≠ 0) (huv : u < v) :
    Set.BijOn (mobiusFun a b c d) (Set.Ico u v)
      (Set.Ico (mobiusFun a b c d u) (mobiusFun a b c d v)) := by
  have hmono := strictMonoOn_mobiusFun_Icc hdet hden
  have hu : u ∈ Set.Icc u v := ⟨le_rfl, huv.le⟩
  have hv : v ∈ Set.Icc u v := ⟨huv.le, le_rfl⟩
  refine ⟨fun x hx ↦ ?_, (strictMonoOn_mobiusFun_Ico hdet hden).injOn, fun y hy ↦ ?_⟩
  · have hx_cc : x ∈ Set.Icc u v := Set.Ico_subset_Icc_self hx
    exact ⟨hmono.monotoneOn hu hx_cc hx.1, hmono hx_cc hv hx.2⟩
  · have hmem : y ∈ Set.Icc (mobiusFun a b c d u) (mobiusFun a b c d v) :=
      Set.Ico_subset_Icc_self hy
    obtain ⟨x, hx_cc, hfx⟩ := intermediate_value_Icc huv.le (continuousOn_mobiusFun_Icc hden) hmem
    have hxv : x < v := lt_of_le_of_ne hx_cc.2 fun hEq ↦ by
      rw [← hfx, hEq] at hy; exact hy.2.false
    exact ⟨x, ⟨hx_cc.1, hxv⟩, hfx⟩

/-- Concrete half-open interval bijection benchmark for `Real.mobiusFun`: `x ↦ (2x + 1) / (x + 1)`
maps `[0, 1)` bijectively onto `[1, 3 / 2)`. -/
theorem bijOn_mobiusFun_Ico_benchmark :
    Set.BijOn (mobiusFun 2 1 1 1) (Set.Ico (0 : ℝ) 1) (Set.Ico (1 : ℝ) (3 / 2)) := by
  have hbij := bijOn_mobiusFun_Ico (a := 2) (b := 1) (c := 1) (d := 1) (u := 0) (v := 1)
    (by norm_num) (fun x hx ↦ by linarith [hx.1]) (by norm_num)
  have hu : mobiusFun 2 1 1 1 0 = 1 := by simp
  have hv : mobiusFun 2 1 1 1 1 = 3 / 2 := by simp; norm_num
  rwa [hu, hv] at hbij

end Real

namespace OnePoint

/-- When `c * x + d ≠ 0`, `ofEntries a b c d hdet` sends `(x : OnePoint ℝ)` to
`Real.mobiusFun a b c d x`. -/
theorem ofEntries_smul_coe_eq_mobiusFun {a b c d : ℝ} (hdet : 0 < a * d - b * c)
    {x : ℝ} (hx : c * x + d ≠ 0) :
    (Matrix.GeneralLinearGroup.ofEntries a b c d hdet : GL (Fin 2) ℝ) • (x : OnePoint ℝ) =
      ((Real.mobiusFun a b c d x : ℝ) : OnePoint ℝ) := by
  rw [ofEntries_smul_coe_eq_ite, ite_eq_right_iff.mpr fun h ↦ absurd h hx, Real.mobiusFun_apply]

/-- When `c * x + d ≠ 0`, `Matrix.GLPos.toPSL (ofEntries a b c d hdet)` sends `(x : OnePoint ℝ)` to
`Real.mobiusFun a b c d x`. -/
theorem glPosToPSL2R_ofEntries_smul_coe_eq_mobiusFun {a b c d : ℝ} (hdet : 0 < a * d - b * c)
    {x : ℝ} (hx : c * x + d ≠ 0) :
    Matrix.GLPos.toPSL (Matrix.GeneralLinearGroup.ofEntries a b c d hdet) • (x : OnePoint ℝ) =
      ((Real.mobiusFun a b c d x : ℝ) : OnePoint ℝ) := by
  rw [glPosToPSL2R_smul, ofEntries_smul_coe_eq_mobiusFun hdet hx]

end OnePoint

/-! ### 3. Intrinsic `PSL(2, ℝ)` Real Möbius Evaluation and Interval Calculus -/

namespace Matrix.ProjectiveSpecialLinearGroup

/-- Predicate asserting that `g : PSL(2, ℝ)` does not have a pole at `x : ℝ`, i.e. its Möbius
action sends `(x : OnePoint ℝ)` to an affine real point rather than `∞`. -/
def HasNoPoleAt (g : PSL(2, ℝ)) (x : ℝ) : Prop :=
  g • (x : OnePoint ℝ) ≠ ∞

/-- Defining equality for `Matrix.ProjectiveSpecialLinearGroup.HasNoPoleAt`. -/
theorem hasNoPoleAt_def (g : PSL(2, ℝ)) (x : ℝ) :
    HasNoPoleAt g x = (g • (x : OnePoint ℝ) ≠ ∞) := by rfl

/-- Unfolding characterization of `HasNoPoleAt g x` as `g • (x : OnePoint ℝ) ≠ ∞`. -/
theorem hasNoPoleAt_iff {g : PSL(2, ℝ)} {x : ℝ} :
    HasNoPoleAt g x ↔ g • (x : OnePoint ℝ) ≠ ∞ := Iff.rfl

/-- Predicate asserting that `g : PSL(2, ℝ)` has no pole at any point of `s : Set ℝ`. -/
def HasNoPoleOn (g : PSL(2, ℝ)) (s : Set ℝ) : Prop :=
  ∀ x ∈ s, HasNoPoleAt g x

/-- Defining equality for `Matrix.ProjectiveSpecialLinearGroup.HasNoPoleOn`. -/
theorem hasNoPoleOn_def (g : PSL(2, ℝ)) (s : Set ℝ) :
    HasNoPoleOn g s = ∀ x ∈ s, HasNoPoleAt g x := by rfl

/-- Unfolding characterization of `HasNoPoleOn g s`. -/
@[simp] theorem hasNoPoleOn_iff {g : PSL(2, ℝ)} {s : Set ℝ} :
    HasNoPoleOn g s ↔ ∀ x ∈ s, HasNoPoleAt g x := Iff.rfl

/-- Real evaluation of `g : PSL(2, ℝ)` at `x : ℝ`, extracting the affine image of
`g • (x : OnePoint ℝ)` when `HasNoPoleAt g x` holds (and returning `0` at a pole). -/
noncomputable def evalReal (g : PSL(2, ℝ)) (x : ℝ) : ℝ :=
  (g • (x : OnePoint ℝ)).elim 0 id

/-- Defining formula for `Matrix.ProjectiveSpecialLinearGroup.evalReal`. -/
theorem evalReal_def (g : PSL(2, ℝ)) (x : ℝ) :
    evalReal g x = (g • (x : OnePoint ℝ)).elim 0 id := by rfl

private lemma evalReal_eq_of_smul_eq_coe {g : PSL(2, ℝ)} {x y : ℝ}
    (h : g • (x : OnePoint ℝ) = (y : OnePoint ℝ)) : evalReal g x = y := by
  rw [evalReal_def, h]; rfl

/-- Away from a pole, coercing `evalReal g x` into `OnePoint ℝ` recovers `g • (x : OnePoint ℝ)`. -/
theorem coe_evalReal {g : PSL(2, ℝ)} {x : ℝ} (hx : HasNoPoleAt g x) :
    ((evalReal g x : ℝ) : OnePoint ℝ) = g • (x : OnePoint ℝ) := by
  rw [evalReal_def]
  rcases h : g • (x : OnePoint ℝ) with _ | y
  · exact absurd h (hasNoPoleAt_iff.mp hx)
  · rfl

/-- The identity element of `PSL(2, ℝ)` has no real poles. -/
@[simp] theorem hasNoPoleAt_one (x : ℝ) : HasNoPoleAt 1 x := by
  simp [hasNoPoleAt_iff]

/-- Evaluating `1 : PSL(2, ℝ)` on `ℝ` is the identity map. -/
@[simp] theorem evalReal_one (x : ℝ) : evalReal 1 x = x :=
  evalReal_eq_of_smul_eq_coe (one_smul _ _)

/-- Positive diagonal scaling `scaleDiag r hr` has no real poles. -/
@[simp] theorem hasNoPoleAt_scaleDiag (r : ℝ) (hr : 0 < r) (x : ℝ) :
    HasNoPoleAt (scaleDiag r hr) x := by
  simp [hasNoPoleAt_iff]

/-- Evaluating `scaleDiag r hr` at `x : ℝ` multiplies `x` by `r`. -/
@[simp] theorem evalReal_scaleDiag (r : ℝ) (hr : 0 < r) (x : ℝ) :
    evalReal (scaleDiag r hr) x = r * x :=
  evalReal_eq_of_smul_eq_coe (scaleDiag_smul_coe r hr x)

/-- Projective translation `upperRightHom t` has no real poles. -/
@[simp] theorem hasNoPoleAt_upperRightHom (t x : ℝ) : HasNoPoleAt (upperRightHom t) x := by
  simp [hasNoPoleAt_iff]

/-- Evaluating `upperRightHom t` at `x : ℝ` translates `x` by `t`. -/
@[simp] theorem evalReal_upperRightHom (t x : ℝ) : evalReal (upperRightHom t) x = x + t :=
  evalReal_eq_of_smul_eq_coe (upperRightHom_smul_coe t x)

/-- If `g₂` has no pole at `x` and `g₁` has no pole at `evalReal g₂ x`, then `g₁ * g₂` has no pole
at `x`. -/
theorem hasNoPoleAt_mul {g₁ g₂ : PSL(2, ℝ)} {x : ℝ}
    (hx₂ : HasNoPoleAt g₂ x) (hx₁ : HasNoPoleAt g₁ (evalReal g₂ x)) :
    HasNoPoleAt (g₁ * g₂) x := by
  rw [hasNoPoleAt_iff, mul_smul, ← coe_evalReal hx₂]
  exact hasNoPoleAt_iff.mp hx₁

/-- Away from poles, `evalReal` converts group multiplication in `PSL(2, ℝ)` into function
composition on `ℝ`. -/
theorem evalReal_mul {g₁ g₂ : PSL(2, ℝ)} {x : ℝ}
    (hx₂ : HasNoPoleAt g₂ x) (hx₁ : HasNoPoleAt g₁ (evalReal g₂ x)) :
    evalReal (g₁ * g₂) x = evalReal g₁ (evalReal g₂ x) := by
  apply OnePoint.coe_injective
  rw [coe_evalReal (hasNoPoleAt_mul hx₂ hx₁), mul_smul, ← coe_evalReal hx₂, ← coe_evalReal hx₁]

/-- If `g` has no pole at `x`, then `g⁻¹` has no pole at `evalReal g x`. -/
theorem hasNoPoleAt_inv_evalReal {g : PSL(2, ℝ)} {x : ℝ} (hx : HasNoPoleAt g x) :
    HasNoPoleAt g⁻¹ (evalReal g x) := by
  rw [hasNoPoleAt_iff, coe_evalReal hx, inv_smul_smul]
  exact OnePoint.coe_ne_infty x

/-- Away from a pole of `g` at `x`, `evalReal g⁻¹` inverts `evalReal g` at `x`. -/
theorem evalReal_inv_evalReal {g : PSL(2, ℝ)} {x : ℝ} (hx : HasNoPoleAt g x) :
    evalReal g⁻¹ (evalReal g x) = x :=
  evalReal_eq_of_smul_eq_coe <| by rw [coe_evalReal hx, inv_smul_smul]

/-- Every element of `PSL(2, ℝ)` is represented via `Matrix.GLPos.toPSL` by an explicit `ofEntries`
matrix with positive determinant. -/
theorem exists_eq_glPosToPSL2R_ofEntries (g : PSL(2, ℝ)) :
    ∃ (a b c d : ℝ) (hdet : 0 < a * d - b * c),
      g = Matrix.GLPos.toPSL (GeneralLinearGroup.ofEntries a b c d hdet) := by
  obtain ⟨M, rfl⟩ := Matrix.GLPos.toPSL_surjective g
  have hdet : 0 < (M : GL (Fin 2) ℝ) 0 0 * (M : GL (Fin 2) ℝ) 1 1 -
      (M : GL (Fin 2) ℝ) 0 1 * (M : GL (Fin 2) ℝ) 1 0 := by
    have hp : 0 < ((M : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ).det := by
      rw [← GeneralLinearGroup.val_det_apply]
      exact (Matrix.mem_glpos _).mp M.property
    rwa [Matrix.det_fin_two] at hp
  refine ⟨(M : GL (Fin 2) ℝ) 0 0, (M : GL (Fin 2) ℝ) 0 1,
    (M : GL (Fin 2) ℝ) 1 0, (M : GL (Fin 2) ℝ) 1 1, hdet, ?_⟩
  congr 1
  apply Subtype.ext; apply GeneralLinearGroup.ext; intro i j
  fin_cases i <;> fin_cases j <;> simp

/-- `Matrix.GLPos.toPSL (ofEntries a b c d hdet)` has no pole at `x` if and only if
`c * x + d ≠ 0`. -/
theorem hasNoPoleAt_glPosToPSL2R_ofEntries_iff {a b c d x : ℝ} (hdet : 0 < a * d - b * c) :
    HasNoPoleAt (Matrix.GLPos.toPSL (GeneralLinearGroup.ofEntries a b c d hdet)) x ↔
      c * x + d ≠ 0 := by
  rw [hasNoPoleAt_iff, OnePoint.glPosToPSL2R_ofEntries_smul_coe_eq_ite]
  split_ifs with h <;> simp [h]

/-- Away from its pole `c * x + d = 0`, `evalReal` on `Matrix.GLPos.toPSL (ofEntries a b c d hdet)`
agrees with `Real.mobiusFun a b c d x`. -/
theorem evalReal_glPosToPSL2R_ofEntries {a b c d x : ℝ} (hdet : 0 < a * d - b * c)
    (hx : c * x + d ≠ 0) :
    evalReal (Matrix.GLPos.toPSL (GeneralLinearGroup.ofEntries a b c d hdet)) x =
      Real.mobiusFun a b c d x :=
  evalReal_eq_of_smul_eq_coe (OnePoint.glPosToPSL2R_ofEntries_smul_coe_eq_mobiusFun hdet hx)

/-- If `g : PSL(2, ℝ)` has no poles on `[u, v]`, then `evalReal g` is strictly increasing on
`[u, v]`. -/
theorem strictMonoOn_evalReal_Icc {g : PSL(2, ℝ)} {u v : ℝ}
    (hno : HasNoPoleOn g (Set.Icc u v)) : StrictMonoOn (evalReal g) (Set.Icc u v) := by
  obtain ⟨a, b, c, d, hdet, rfl⟩ := exists_eq_glPosToPSL2R_ofEntries g
  have hden : ∀ x ∈ Set.Icc u v, c * x + d ≠ 0 := fun x hx ↦
    (hasNoPoleAt_glPosToPSL2R_ofEntries_iff hdet).mp (hno x hx)
  refine fun x hx y hy hxy ↦ ?_
  rw [evalReal_glPosToPSL2R_ofEntries hdet (hden x hx),
    evalReal_glPosToPSL2R_ofEntries hdet (hden y hy)]
  exact Real.strictMonoOn_mobiusFun_Icc hdet hden hx hy hxy

/-- If `g : PSL(2, ℝ)` has no poles on `[u, v]`, then `evalReal g` is continuous on `[u, v]`. -/
theorem continuousOn_evalReal_Icc {g : PSL(2, ℝ)} {u v : ℝ}
    (hno : HasNoPoleOn g (Set.Icc u v)) : ContinuousOn (evalReal g) (Set.Icc u v) := by
  obtain ⟨a, b, c, d, hdet, rfl⟩ := exists_eq_glPosToPSL2R_ofEntries g
  have hden : ∀ x ∈ Set.Icc u v, c * x + d ≠ 0 := fun x hx ↦
    (hasNoPoleAt_glPosToPSL2R_ofEntries_iff hdet).mp (hno x hx)
  exact (Real.continuousOn_mobiusFun_Icc hden).congr fun x hx ↦
    evalReal_glPosToPSL2R_ofEntries hdet (hden x hx)

/-- If `g : PSL(2, ℝ)` has no poles on `[u, v]`, then `evalReal g` is strictly increasing on
`[u, v)`. -/
theorem strictMonoOn_evalReal_Ico {g : PSL(2, ℝ)} {u v : ℝ}
    (hno : HasNoPoleOn g (Set.Icc u v)) : StrictMonoOn (evalReal g) (Set.Ico u v) :=
  (strictMonoOn_evalReal_Icc hno).mono Set.Ico_subset_Icc_self

/-- If `g : PSL(2, ℝ)` has no poles on `[u, v]`, then `evalReal g` is continuous on `[u, v)`. -/
theorem continuousOn_evalReal_Ico {g : PSL(2, ℝ)} {u v : ℝ}
    (hno : HasNoPoleOn g (Set.Icc u v)) : ContinuousOn (evalReal g) (Set.Ico u v) :=
  (continuousOn_evalReal_Icc hno).mono Set.Ico_subset_Icc_self

/-- If `g : PSL(2, ℝ)` has no poles on `[u, v]` and `u < v`, then `evalReal g` maps `[u, v)`
bijectively onto `[evalReal g u, evalReal g v)`. -/
theorem bijOn_evalReal_Ico {g : PSL(2, ℝ)} {u v : ℝ}
    (hno : HasNoPoleOn g (Set.Icc u v)) (huv : u < v) :
    Set.BijOn (evalReal g) (Set.Ico u v) (Set.Ico (evalReal g u) (evalReal g v)) := by
  obtain ⟨a, b, c, d, hdet, rfl⟩ := exists_eq_glPosToPSL2R_ofEntries g
  have hden : ∀ x ∈ Set.Icc u v, c * x + d ≠ 0 := fun x hx ↦
    (hasNoPoleAt_glPosToPSL2R_ofEntries_iff hdet).mp (hno x hx)
  have hu : evalReal (Matrix.GLPos.toPSL (GeneralLinearGroup.ofEntries a b c d hdet)) u =
      Real.mobiusFun a b c d u :=
    evalReal_glPosToPSL2R_ofEntries hdet (hden u ⟨le_rfl, huv.le⟩)
  have hv : evalReal (Matrix.GLPos.toPSL (GeneralLinearGroup.ofEntries a b c d hdet)) v =
      Real.mobiusFun a b c d v :=
    evalReal_glPosToPSL2R_ofEntries hdet (hden v ⟨huv.le, le_rfl⟩)
  rw [hu, hv]
  exact (Real.bijOn_mobiusFun_Ico hdet hden huv).congr fun x hx ↦
    (evalReal_glPosToPSL2R_ofEntries hdet (hden x (Set.Ico_subset_Icc_self hx))).symm

/-- Transposition strictly reverses product order on non-commuting elements of `PSL(2, ℝ)`:
`transpose (scaleDiag 2 * upperRightHom 1) ≠
  transpose (scaleDiag 2) * transpose (upperRightHom 1)`. -/
theorem transpose_mul_ne_mul_transpose_scaleDiag_upperRightHom :
    transpose (scaleDiag 2 (by norm_num) * upperRightHom (1 : ℝ)) ≠
      transpose (scaleDiag 2 (by norm_num)) * transpose (upperRightHom (1 : ℝ)) := by
  have hT_infty : transpose (upperRightHom (1 : ℝ)) • (∞ : OnePoint ℝ) =
      ((1 : ℝ) : OnePoint ℝ) := by
    rw [upperRightHom_apply, mk_transpose, OnePoint.pslMk_smul, OnePoint.smul_infty_eq_ite]
    let T := (SpecialLinearGroup.transvection (zero_ne_one' (Fin 2)) (1 : ℝ)).transpose
    have h10 : (T : GL (Fin 2) ℝ) 1 0 = 1 := by simp [T, SpecialLinearGroup.transvection_coe]
    have h00 : (T : GL (Fin 2) ℝ) 0 0 = 1 := by simp [T, SpecialLinearGroup.transvection_coe]
    rw [show (SpecialLinearGroup.transvection (zero_ne_one' (Fin 2)) (1 : ℝ)).transpose = T
      from rfl, h10, h00]; simp
  intro heq
  have hinfinity := congrArg (· • (∞ : OnePoint ℝ)) heq
  rw [transpose_mul, scaleDiag_transpose, mul_smul, mul_smul, scaleDiag_smul_infty, hT_infty,
    scaleDiag_smul_coe] at hinfinity
  have h12 : (1 : ℝ) = 2 * 1 := OnePoint.coe_injective hinfinity
  norm_num at h12

end Matrix.ProjectiveSpecialLinearGroup

end
