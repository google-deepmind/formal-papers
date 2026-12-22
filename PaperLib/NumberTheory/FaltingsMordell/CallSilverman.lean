/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import TauCeti.AlgebraicGeometry.EllipticCurve.CanonicalHeight.Basic

import Mathlib.LinearAlgebra.Quotient.Bilinear
import TauCeti.LinearAlgebra.Matrix.PosDef.Northcott
import TauCeti.LinearAlgebra.QuadraticForm.OfParallelogram

/-!
# Call–Silverman Dynamical Canonical Heights and Abelian Néron–Tate Averaging

This file develops the Call–Silverman telescoping construction of dynamical canonical heights for
arbitrary self-maps `φ : X → X` with real scaling factor `d > 1`, proves uniform convergence,
eigenfunction uniqueness, Northcott invariance, and preperiodic vanishing, and specializes the
theory to approximate-parallelogram heights on commutative groups `G`, producing the abelian
Néron–Tate quadratic height, bilinear pairing, torsion kernel characterization, Cauchy–Schwarz
inequality, and positive-definite Gram matrices modulo torsion.

## Main declarations

* `Height.IsQuasiScalingHeight`, `Height.dynamicalHeight`: `(φ, d)`-quasi-scaling heights and the
  telescoping Call–Silverman dynamical canonical height.
* `Height.summable_dynamicalHeight_term`, `Height.dynamicalHeight_partialSum_eq`,
  `Height.abs_div_pow_sub_dynamicalHeight_le`, `Height.tendstoUniformly_dynamicalHeight`:
  summability, partial-sum telescoping, explicit geometric error bound, and uniform convergence.
* `Height.dynamicalHeight_apply_map`, `Height.dynamicalHeight_iterate`,
  `Height.eq_dynamicalHeight_iff`, `Height.northcott_dynamicalHeight_iff`,
  `Height.dynamicalHeight_eq_zero_iff_exists_iterate_eq`: exact scaling, uniqueness, Northcott
  invariance, and preperiodic vanishing.
* `Height.IsApproxParallelogramHeight`, `Height.abelianCanonicalHeight`,
  `Height.abelianNeronTatePairing`, `Height.abelianCanonicalHeightQuadratic`,
  `Height.abelianNeronTateBilin`, `Height.abelianNeronTateModTorsion`: abelian Néron–Tate canonical
  height, `ℤ`-quadratic form, `ℤ`-bilinear pairing, and quotient pairing modulo torsion.
* `Height.abelianCanonicalHeight_naiveHeight_eq_canonicalHeight`: agreement with
  `WeierstrassCurve.Affine.Point.canonicalHeight` on elliptic curves.
* `Height.abelianNeronTatePairing_sq_le_of_bddBelow`,
  `Height.abelianNeronTatePairing_sq_le_of_northcott`,
  `Height.abelianCanonicalHeight_neg_sq_int_one_lt_zero`: Cauchy–Schwarz inequality and sharpness
  counterexample `h(x) = -x^2` on `ℤ`.
* `Height.abelianCanonicalHeight_eq_zero_iff_mem_torsion`, `Height.finite_torsion_of_northcott`,
  `Height.finite_quotient_torsion`, `Height.free_quotient_torsion`,
  `Height.abelianNeronTateGramMatrix`, `Height.posDef_abelianNeronTateGramMatrix`,
  `Height.det_abelianNeronTateGramMatrix_pos`: torsion kernel, finiteness of torsion, freeness of
  `G ⧸ Submodule.torsion ℤ G`, and positive-definite Gram matrix.

## References

* Simion Filip, Valentino Tosatti, *Canonical currents and heights for K3 surfaces*,
  arXiv:2103.02095 (2021) (source licensed under CC BY 4.0).
-/

public section

open Filter Topology
open scoped Matrix

namespace Height

/-! ### Dynamical canonical heights -/

section DynamicalHeight

variable {X : Type*}

/-- `h : X → ℝ` is `(φ, d)`-quasi-scaling if `1 < d` and `|h (φ x) - d * h x|` is bounded on `X`. -/
def IsQuasiScalingHeight (φ : X → X) (d : ℝ) (h : X → ℝ) : Prop :=
  1 < d ∧ ∃ C : ℝ, ∀ x : X, |h (φ x) - d * h x| ≤ C

/-- Characterization of `IsQuasiScalingHeight φ d h`. -/
@[grind =] theorem isQuasiScalingHeight_iff (φ : X → X) (d : ℝ) (h : X → ℝ) :
    IsQuasiScalingHeight φ d h ↔ 1 < d ∧ ∃ C : ℝ, ∀ x : X, |h (φ x) - d * h x| ≤ C := Iff.rfl

/-- Extract the strict inequality `1 < d` from `IsQuasiScalingHeight φ d h`. -/
theorem IsQuasiScalingHeight.one_lt {φ : X → X} {d : ℝ} {h : X → ℝ}
    (hh : IsQuasiScalingHeight φ d h) : 1 < d := hh.1

/-- Extract a nonnegative bound `C ≥ 0` on `|h (φ x) - d * h x|` from `IsQuasiScalingHeight`. -/
theorem IsQuasiScalingHeight.exists_abs_sub_le {φ : X → X} {d : ℝ} {h : X → ℝ}
    (hh : IsQuasiScalingHeight φ d h) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : X, |h (φ x) - d * h x| ≤ C := by
  obtain ⟨C, hC⟩ := hh.2
  exact ⟨max C 0, le_max_right C 0, fun x ↦ (hC x).trans (le_max_left C 0)⟩

/-- The Call–Silverman dynamical canonical height defined by the telescoping series
`h x + ∑' k : ℕ, (h (φ^[k + 1] x) - d * h (φ^[k] x)) / d ^ (k + 1)`. -/
noncomputable def dynamicalHeight (φ : X → X) (d : ℝ) (h : X → ℝ) (x : X) : ℝ :=
  h x + ∑' k : ℕ, (h (φ^[k + 1] x) - d * h (φ^[k] x)) / d ^ (k + 1)

/-- Unfolding equation for `dynamicalHeight`. -/
theorem dynamicalHeight_def (φ : X → X) (d : ℝ) (h : X → ℝ) (x : X) :
    dynamicalHeight φ d h x =
      h x + ∑' k : ℕ, (h (φ^[k + 1] x) - d * h (φ^[k] x)) / d ^ (k + 1) := by rfl

/-! ### Call–Silverman telescoping limit and uniqueness -/

private lemma hasSum_geom_majorant {d C : ℝ} (hd : 1 < d) :
    HasSum (fun k : ℕ ↦ C / d ^ (k + 1)) (C / (d - 1)) := by
  have hd0 : 0 < d := zero_lt_one.trans hd
  convert (hasSum_geometric_of_lt_one (inv_nonneg.mpr hd0.le)
    (inv_lt_one_of_one_lt₀ hd)).mul_left (C / d) using 1
  · ext k; rw [inv_pow, pow_succ]; ring
  · have : d - 1 ≠ 0 := sub_ne_zero.mpr hd.ne'
    have : d ≠ 0 := hd0.ne'
    field_simp

private lemma norm_dynamicalHeight_term_le {φ : X → X} {d C : ℝ} {h : X → ℝ}
    (hd : 1 < d) (hC : ∀ y : X, |h (φ y) - d * h y| ≤ C) (x : X) (k : ℕ) :
    ‖(h (φ^[k + 1] x) - d * h (φ^[k] x)) / d ^ (k + 1)‖ ≤ C / d ^ (k + 1) := by
  have hd0 : 0 < d := zero_lt_one.trans hd
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos hd0 (k + 1)),
    Function.iterate_succ_apply' φ k x]
  exact div_le_div_of_nonneg_right (hC (φ^[k] x)) (pow_pos hd0 (k + 1)).le

/-- If `1 < d` and `|h (φ y) - d * h y| ≤ C` for all `y : X`, the telescoping series defining
`dynamicalHeight φ d h x` is summable for every `x : X`. -/
theorem summable_dynamicalHeight_term_of_le {φ : X → X} {d C : ℝ} {h : X → ℝ}
    (hd : 1 < d) (hC : ∀ y : X, |h (φ y) - d * h y| ≤ C) (x : X) :
    Summable (fun k : ℕ ↦ (h (φ^[k + 1] x) - d * h (φ^[k] x)) / d ^ (k + 1)) :=
  (hasSum_geom_majorant hd).summable.of_norm_bounded (norm_dynamicalHeight_term_le hd hC x)

/-- Under `IsQuasiScalingHeight φ d h`, the telescoping series defining `dynamicalHeight φ d h x`
is summable for every `x : X`. -/
theorem summable_dynamicalHeight_term {φ : X → X} {d : ℝ} {h : X → ℝ}
    (hh : IsQuasiScalingHeight φ d h) (x : X) :
    Summable (fun k : ℕ ↦ (h (φ^[k + 1] x) - d * h (φ^[k] x)) / d ^ (k + 1)) := by
  obtain ⟨C, hC⟩ := hh.2
  exact summable_dynamicalHeight_term_of_le hh.1 hC x

/-- Finite partial-sum telescoping identity for the Call–Silverman series when `d ≠ 0`. -/
theorem dynamicalHeight_partialSum_eq (φ : X → X) {d : ℝ} (hd : d ≠ 0)
    (h : X → ℝ) (x : X) (n : ℕ) :
    h x + ∑ k ∈ Finset.range n, (h (φ^[k + 1] x) - d * h (φ^[k] x)) / d ^ (k + 1) =
      h (φ^[n] x) / d ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ← add_assoc, ih, pow_succ]
    have hdn : d ^ n ≠ 0 := pow_ne_zero n hd
    field_simp
    ring

/-- Explicit bound `|dynamicalHeight φ d h x - h x| ≤ C / (d - 1)` when `1 < d` and
`|h (φ y) - d * h y| ≤ C` on `X` (`0 ≤ C` follows automatically on any nonempty `X`). -/
theorem abs_dynamicalHeight_sub_le {φ : X → X} {d C : ℝ} {h : X → ℝ}
    (hd : 1 < d) (hC : ∀ y : X, |h (φ y) - d * h y| ≤ C) (x : X) :
    |dynamicalHeight φ d h x - h x| ≤ C / (d - 1) := by
  have hgeom := hasSum_geom_majorant (C := C) hd
  have hle := norm_dynamicalHeight_term_le hd hC x
  have hsum_norm := hgeom.summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle
  rw [dynamicalHeight_def, add_sub_cancel_left, ← Real.norm_eq_abs, ← hgeom.tsum_eq]
  exact (norm_tsum_le_tsum_norm hsum_norm).trans (hsum_norm.tsum_le_tsum hle hgeom.summable)

/-- Under `IsQuasiScalingHeight φ d h`, `dynamicalHeight φ d h` stays within a uniform bounded
distance of `h`. -/
theorem exists_abs_dynamicalHeight_sub_le {φ : X → X} {d : ℝ} {h : X → ℝ}
    (hh : IsQuasiScalingHeight φ d h) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x : X, |dynamicalHeight φ d h x - h x| ≤ M := by
  obtain ⟨C, hC0, hC⟩ := hh.exists_abs_sub_le
  exact ⟨C / (d - 1), div_nonneg hC0 (sub_nonneg.mpr hh.1.le), abs_dynamicalHeight_sub_le hh.1 hC⟩

/-- The dynamical canonical height transforms by exact multiplication by `d` along `φ`. -/
theorem dynamicalHeight_apply_map {φ : X → X} {d : ℝ} {h : X → ℝ}
    (hh : IsQuasiScalingHeight φ d h) (x : X) :
    dynamicalHeight φ d h (φ x) = d * dynamicalHeight φ d h x := by
  have hd : d ≠ 0 := (zero_lt_one.trans hh.1).ne'
  have hsum := summable_dynamicalHeight_term hh x
  have hshift :
      (∑' k : ℕ, (h (φ^[k + 1 + 1] x) - d * h (φ^[k + 1] x)) / d ^ (k + 1 + 1)) =
        (∑' k : ℕ, (h (φ^[k + 1] (φ x)) - d * h (φ^[k] (φ x))) / d ^ (k + 1)) / d := by
    rw [← tsum_div_const]
    congr 1 with k
    rw [Function.iterate_succ_apply φ (k + 1) x, Function.iterate_succ_apply φ k x,
      pow_succ, div_div]
  rw [dynamicalHeight_def φ d h x, hsum.tsum_eq_zero_add, hshift]
  simp only [zero_add, Function.iterate_one, Function.iterate_zero, id_eq, pow_one]
  rw [dynamicalHeight_def φ d h (φ x)]
  field_simp
  ring

/-- The dynamical canonical height scales by `d ^ n` along the `n`-fold iterate `φ^[n]`. -/
theorem dynamicalHeight_iterate {φ : X → X} {d : ℝ} {h : X → ℝ}
    (hh : IsQuasiScalingHeight φ d h) (n : ℕ) (x : X) :
    dynamicalHeight φ d h (φ^[n] x) = d ^ n * dynamicalHeight φ d h x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply' φ n x, dynamicalHeight_apply_map hh, ih, pow_succ', mul_assoc]

/-- Explicit geometric error bound between the normalized iterate `h (φ^[n] x) / d ^ n` and
`dynamicalHeight φ d h x`. -/
theorem abs_div_pow_sub_dynamicalHeight_le {φ : X → X} {d C : ℝ} {h : X → ℝ}
    (hd : 1 < d) (hC : ∀ y : X, |h (φ y) - d * h y| ≤ C) (x : X) (n : ℕ) :
    |h (φ^[n] x) / d ^ n - dynamicalHeight φ d h x| ≤ C / ((d - 1) * d ^ n) := by
  have hdn : 0 < d ^ n := pow_pos (zero_lt_one.trans hd) n
  have hrew : h (φ^[n] x) / d ^ n - dynamicalHeight φ d h x =
      (h (φ^[n] x) - dynamicalHeight φ d h (φ^[n] x)) / d ^ n := by
    rw [dynamicalHeight_iterate ⟨hd, C, hC⟩ n x, sub_div, mul_div_cancel_left₀ _ hdn.ne']
  rw [hrew, abs_div, abs_of_pos hdn, abs_sub_comm, ← div_div]
  exact div_le_div_of_nonneg_right (abs_dynamicalHeight_sub_le hd hC (φ^[n] x)) hdn.le

/-- The normalized iterates `x ↦ h (φ^[n] x) / d ^ n` converge uniformly on `X` to
`dynamicalHeight φ d h` as `n → ∞`. -/
theorem tendstoUniformly_dynamicalHeight {φ : X → X} {d : ℝ} {h : X → ℝ}
    (hh : IsQuasiScalingHeight φ d h) :
    TendstoUniformly (fun (n : ℕ) (x : X) ↦ h (φ^[n] x) / d ^ n)
      (dynamicalHeight φ d h) atTop := by
  obtain ⟨C, -, hC⟩ := hh.exists_abs_sub_le
  have hlim : Tendsto (fun n : ℕ ↦ C / (d - 1) / d ^ n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt hh.1)
  refine Metric.tendstoUniformly_iff.mpr fun ε hε ↦ ?_
  filter_upwards [hlim.eventually (gt_mem_nhds hε)] with n hn x
  rw [Real.dist_eq, abs_sub_comm]
  exact (abs_div_pow_sub_dynamicalHeight_le hh.1 hC x n).trans_lt (by simpa [div_div] using hn)

/-- Pointwise convergence `h (φ^[n] x) / d ^ n → dynamicalHeight φ d h x` as `n → ∞`. -/
theorem tendsto_dynamicalHeight {φ : X → X} {d : ℝ} {h : X → ℝ}
    (hh : IsQuasiScalingHeight φ d h) (x : X) :
    Tendsto (fun n : ℕ ↦ h (φ^[n] x) / d ^ n) atTop (𝓝 (dynamicalHeight φ d h x)) :=
  (tendstoUniformly_dynamicalHeight hh).tendsto_at x

/-- Uniqueness of the Call–Silverman dynamical canonical height: any function `H : X → ℝ` satisfying
`H (φ x) = d * H x` and `|H x - h x| ≤ M` on `X` equals `dynamicalHeight φ d h`. -/
theorem eq_dynamicalHeight_of_map_eq_and_bdd {φ : X → X} {d : ℝ} {h H : X → ℝ}
    (hh : IsQuasiScalingHeight φ d h) (hH : ∀ x : X, H (φ x) = d * H x)
    (hbdd : ∃ M : ℝ, ∀ x : X, |H x - h x| ≤ M) :
    H = dynamicalHeight φ d h := by
  obtain ⟨M, hM⟩ := hbdd
  have hiter (n : ℕ) (x : X) : H (φ^[n] x) = d ^ n * H x := by
    induction n with
    | zero => simp
    | succ n ih => rw [Function.iterate_succ_apply' φ n x, hH, ih, pow_succ', mul_assoc]
  funext x
  have hlim : Tendsto (fun n : ℕ ↦ M / d ^ n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt hh.1)
  have hzero : Tendsto (fun n : ℕ ↦ H x - h (φ^[n] x) / d ^ n) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n ↦ ?_) hlim
    have hdn : 0 < d ^ n := pow_pos (zero_lt_one.trans hh.1) n
    have hrew : H x - h (φ^[n] x) / d ^ n = (H (φ^[n] x) - h (φ^[n] x)) / d ^ n := by
      rw [hiter n x, sub_div, mul_div_cancel_left₀ _ hdn.ne']
    rw [Real.norm_eq_abs, hrew, abs_div, abs_of_pos hdn]
    exact div_le_div_of_nonneg_right (hM (φ^[n] x)) hdn.le
  exact sub_eq_zero.mp
    (tendsto_nhds_unique (tendsto_const_nhds.sub (tendsto_dynamicalHeight hh x)) hzero)

/-- Full characterization of `dynamicalHeight φ d h` as the unique `d`-eigenfunction of `φ` at
bounded distance from `h`. -/
theorem eq_dynamicalHeight_iff {φ : X → X} {d : ℝ} {h H : X → ℝ}
    (hh : IsQuasiScalingHeight φ d h) :
    H = dynamicalHeight φ d h ↔
      (∀ x : X, H (φ x) = d * H x) ∧ ∃ M : ℝ, ∀ x : X, |H x - h x| ≤ M := by
  refine ⟨fun hEq ↦ ?_, fun ⟨hH, hbdd⟩ ↦ eq_dynamicalHeight_of_map_eq_and_bdd hh hH hbdd⟩
  subst hEq
  obtain ⟨M, -, hM⟩ := exists_abs_dynamicalHeight_sub_le hh
  exact ⟨dynamicalHeight_apply_map hh, M, hM⟩

/-- If `h` is bounded below on `X`, then `dynamicalHeight φ d h` is nonnegative on `X`. -/
theorem dynamicalHeight_nonneg_of_bddBelow {φ : X → X} {d : ℝ} {h : X → ℝ}
    (hh : IsQuasiScalingHeight φ d h) (hbdd : BddBelow (Set.range h)) (x : X) :
    0 ≤ dynamicalHeight φ d h x := by
  obtain ⟨B₀, hB₀⟩ := hbdd
  have hlim : Tendsto (fun n : ℕ ↦ B₀ / d ^ n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt hh.1)
  refine le_of_tendsto_of_tendsto' hlim (tendsto_dynamicalHeight hh x) fun n ↦ ?_
  exact div_le_div_of_nonneg_right (hB₀ ⟨φ^[n] x, rfl⟩) (pow_pos (zero_lt_one.trans hh.1) n).le

/-- The dynamical canonical height has the Northcott property if and only if the base height `h`
has the Northcott property. -/
theorem northcott_dynamicalHeight_iff {φ : X → X} {d : ℝ} {h : X → ℝ}
    (hh : IsQuasiScalingHeight φ d h) :
    Northcott (dynamicalHeight φ d h) ↔ Northcott h := by
  obtain ⟨M, -, hM⟩ := exists_abs_dynamicalHeight_sub_le hh
  refine ⟨fun hN ↦ ⟨fun B ↦ (hN.finite_le (B + M)).subset fun x hx ↦ ?_⟩,
    fun hN ↦ ⟨fun B ↦ (hN.finite_le (B + M)).subset fun x hx ↦ ?_⟩⟩
  · simp only [Set.mem_ofPred_eq] at hx ⊢
    linarith [(abs_le.mp (hM x)).2]
  · simp only [Set.mem_ofPred_eq] at hx ⊢
    linarith [(abs_le.mp (hM x)).1]

/-- Every `φ`-preperiodic point `x` (satisfying `φ^[m] x = φ^[n] x` for some `m < n`) has
`dynamicalHeight φ d h x = 0`. -/
theorem dynamicalHeight_eq_zero_of_iterate_eq {φ : X → X} {d : ℝ} {h : X → ℝ}
    (hh : IsQuasiScalingHeight φ d h) {x : X} {m n : ℕ} (hmn : m < n)
    (heq : φ^[m] x = φ^[n] x) :
    dynamicalHeight φ d h x = 0 := by
  have h1 := congrArg (dynamicalHeight φ d h) heq
  rw [dynamicalHeight_iterate hh m x, dynamicalHeight_iterate hh n x] at h1
  nlinarith [pow_lt_pow_right₀ hh.1 hmn]

/-- Under `Northcott h`, `dynamicalHeight φ d h x = 0` if and only if `x` is `φ`-preperiodic. -/
theorem dynamicalHeight_eq_zero_iff_exists_iterate_eq {φ : X → X} {d : ℝ} {h : X → ℝ}
    (hh : IsQuasiScalingHeight φ d h) [Northcott h] (x : X) :
    dynamicalHeight φ d h x = 0 ↔ ∃ m n : ℕ, m < n ∧ φ^[m] x = φ^[n] x := by
  refine ⟨fun hx ↦ ?_, fun ⟨m, n, hmn, heq⟩ ↦ dynamicalHeight_eq_zero_of_iterate_eq hh hmn heq⟩
  have hN : Northcott (dynamicalHeight φ d h) :=
    (northcott_dynamicalHeight_iff hh).mpr inferInstance
  have hfin : (Set.range (fun k : ℕ ↦ φ^[k] x)).Finite := by
    refine (hN.finite_le 0).subset ?_
    rintro y ⟨k, rfl⟩
    simp [dynamicalHeight_iterate hh k x, hx]
  have : Finite (Set.range (fun k : ℕ ↦ φ^[k] x)) := hfin.to_subtype
  obtain ⟨a, b, hab, heq⟩ := Finite.exists_ne_map_eq_of_infinite
    (Set.rangeFactorization (fun k : ℕ ↦ φ^[k] x))
  have heq' : φ^[a] x = φ^[b] x := congrArg Subtype.val heq
  rcases hab.lt_or_gt with hlt | hgt
  · exact ⟨a, b, hlt, heq'⟩
  · exact ⟨b, a, hgt, heq'.symm⟩

end DynamicalHeight

/-! ### Abelian Néron–Tate averaging -/

section AbelianNeronTate

variable {G : Type*} [AddCommGroup G]

/-- A real-valued function `h : G → ℝ` on an additive commutative group satisfies the approximate
parallelogram law if `|h (x + y) + h (x - y) - 2 * (h x + h y)|` is uniformly bounded on
`G × G`. -/
def IsApproxParallelogramHeight (h : G → ℝ) : Prop :=
  ∃ C : ℝ, ∀ x y : G, |h (x + y) + h (x - y) - 2 * (h x + h y)| ≤ C

/-- Characterization of `IsApproxParallelogramHeight h`. -/
@[grind =] theorem isApproxParallelogramHeight_iff (h : G → ℝ) :
    IsApproxParallelogramHeight h ↔
      ∃ C : ℝ, ∀ x y : G, |h (x + y) + h (x - y) - 2 * (h x + h y)| ≤ C := Iff.rfl

/-- Any function satisfying the approximate parallelogram law is `([2], 4)`-quasi-scaling along the
doubling map `x ↦ 2 • x`. -/
theorem IsApproxParallelogramHeight.isQuasiScalingHeight_two_nsmul {h : G → ℝ}
    (hh : IsApproxParallelogramHeight h) :
    IsQuasiScalingHeight (fun x : G ↦ 2 • x) 4 h := by
  obtain ⟨C, hC⟩ := hh
  refine ⟨by norm_num, |C| + |h 0|, fun x ↦ ?_⟩
  have hx := hC x x
  rw [← two_nsmul, sub_self] at hx
  calc
    |h (2 • x) - 4 * h x| = |(h (2 • x) + h 0 - 2 * (h x + h x)) - h 0| := by ring_nf
    _ ≤ |h (2 • x) + h 0 - 2 * (h x + h x)| + |h 0| := abs_sub _ _
    _ ≤ |C| + |h 0| := add_le_add (hx.trans (le_abs_self C)) le_rfl

/-- The abelian Néron–Tate canonical height on `G` associated to `h : G → ℝ`, defined by
Call–Silverman dynamical averaging along `[2](x) = 2 • x` with scaling factor `4`. -/
noncomputable def abelianCanonicalHeight (h : G → ℝ) (x : G) : ℝ :=
  dynamicalHeight (fun z : G ↦ 2 • z) 4 h x

/-- Unfolding equation for `abelianCanonicalHeight`. -/
theorem abelianCanonicalHeight_def (h : G → ℝ) (x : G) :
    abelianCanonicalHeight h x = dynamicalHeight (fun z : G ↦ 2 • z) 4 h x := by rfl

/-- The abelian Néron–Tate bilinear pairing associated to `h : G → ℝ`, defined by polarizing
`abelianCanonicalHeight h`. -/
noncomputable def abelianNeronTatePairing (h : G → ℝ) (x y : G) : ℝ :=
  (abelianCanonicalHeight h (x + y) - abelianCanonicalHeight h x - abelianCanonicalHeight h y) / 2

/-- Unfolding equation for `abelianNeronTatePairing`. -/
theorem abelianNeronTatePairing_def (h : G → ℝ) (x y : G) :
    abelianNeronTatePairing h x y =
      (abelianCanonicalHeight h (x + y) -
        abelianCanonicalHeight h x - abelianCanonicalHeight h y) / 2 := by rfl

/-! ### Quadraticity, torsion kernel, and Gram matrix -/

private lemma iterate_two_nsmul (n : ℕ) (x : G) :
    (fun z : G ↦ 2 • z)^[n] x = (2 ^ n) • x := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', ih, ← mul_nsmul, pow_succ', mul_comm]

/-- Under `IsApproxParallelogramHeight h`, `abelianCanonicalHeight h` stays within a uniform
bounded distance of `h`. -/
theorem exists_abs_abelianCanonicalHeight_sub_le {h : G → ℝ} (hh : IsApproxParallelogramHeight h) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x : G, |abelianCanonicalHeight h x - h x| ≤ M :=
  exists_abs_dynamicalHeight_sub_le hh.isQuasiScalingHeight_two_nsmul

/-- Uniform convergence of `x ↦ h ((2 ^ n) • x) / 4 ^ n` on `G` to `abelianCanonicalHeight h`. -/
theorem tendstoUniformly_abelianCanonicalHeight {h : G → ℝ} (hh : IsApproxParallelogramHeight h) :
    TendstoUniformly (fun (n : ℕ) (x : G) ↦ h ((2 ^ n) • x) / 4 ^ n)
      (abelianCanonicalHeight h) atTop := by
  have hfun : abelianCanonicalHeight h = dynamicalHeight (fun z : G ↦ 2 • z) 4 h := by
    funext x; exact abelianCanonicalHeight_def h x
  rw [hfun]
  simpa only [iterate_two_nsmul] using
    tendstoUniformly_dynamicalHeight hh.isQuasiScalingHeight_two_nsmul

/-- Pointwise limit `h ((2 ^ n) • x) / 4 ^ n → abelianCanonicalHeight h x` as `n → ∞`. -/
theorem tendsto_abelianCanonicalHeight {h : G → ℝ} (hh : IsApproxParallelogramHeight h) (x : G) :
    Tendsto (fun n : ℕ ↦ h ((2 ^ n) • x) / 4 ^ n) atTop (𝓝 (abelianCanonicalHeight h x)) := by
  rw [abelianCanonicalHeight_def]
  simpa only [iterate_two_nsmul] using
    tendsto_dynamicalHeight hh.isQuasiScalingHeight_two_nsmul x

/-- `abelianCanonicalHeight h` has the Northcott property if and only if `h` does. -/
theorem northcott_abelianCanonicalHeight_iff {h : G → ℝ} (hh : IsApproxParallelogramHeight h) :
    Northcott (abelianCanonicalHeight h) ↔ Northcott h :=
  northcott_dynamicalHeight_iff hh.isQuasiScalingHeight_two_nsmul

/-- The abelian Néron–Tate canonical height satisfies the exact parallelogram law. -/
theorem abelianCanonicalHeight_parallelogram {h : G → ℝ} (hh : IsApproxParallelogramHeight h)
    (x y : G) :
    abelianCanonicalHeight h (x + y) + abelianCanonicalHeight h (x - y) =
      2 * abelianCanonicalHeight h x + 2 * abelianCanonicalHeight h y := by
  obtain ⟨C, hC⟩ := hh
  set f : G → ℕ → ℝ := fun z n ↦ h ((2 ^ n) • z) / 4 ^ n with hf
  have hlim (z : G) : Tendsto (f z) atTop (𝓝 (abelianCanonicalHeight h z)) :=
    tendsto_abelianCanonicalHeight ⟨C, hC⟩ z
  have hg : Tendsto (fun n ↦ f (x + y) n + f (x - y) n - (2 * f x n + 2 * f y n)) atTop
      (𝓝 (abelianCanonicalHeight h (x + y) + abelianCanonicalHeight h (x - y) -
        (2 * abelianCanonicalHeight h x + 2 * abelianCanonicalHeight h y))) :=
    ((hlim _).add (hlim _)).sub (((hlim _).const_mul 2).add ((hlim _).const_mul 2))
  have hlimC : Tendsto (fun n : ℕ ↦ C / 4 ^ n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 4))
  have hzero : Tendsto (fun n ↦ f (x + y) n + f (x - y) n - (2 * f x n + 2 * f y n))
      atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n ↦ ?_) hlimC
    have h4 : (0 : ℝ) < 4 ^ n := by positivity
    have hrew : f (x + y) n + f (x - y) n - (2 * f x n + 2 * f y n) =
        (h ((2 ^ n) • x + (2 ^ n) • y) + h ((2 ^ n) • x - (2 ^ n) • y) -
          2 * (h ((2 ^ n) • x) + h ((2 ^ n) • y))) / 4 ^ n := by
      simp only [hf, ← smul_add, ← smul_sub]
      field_simp
    rw [Real.norm_eq_abs, hrew, abs_div, abs_of_pos h4]
    exact div_le_div_of_nonneg_right (hC ((2 ^ n) • x) ((2 ^ n) • y)) h4.le
  linarith [tendsto_nhds_unique hg hzero]

/-- The abelian Néron–Tate canonical height vanishes at `0` unconditionally. -/
@[simp] theorem abelianCanonicalHeight_zero (h : G → ℝ) : abelianCanonicalHeight h 0 = 0 := by
  have hiter (k : ℕ) : (fun z : G ↦ 2 • z)^[k] (0 : G) = 0 := by
    rw [iterate_two_nsmul, smul_zero]
  have hterm (k : ℕ) :
      (h ((fun z : G ↦ 2 • z)^[k + 1] 0) - 4 * h ((fun z : G ↦ 2 • z)^[k] 0)) / 4 ^ (k + 1) =
        (-3 * h 0 / 4) * (4⁻¹ : ℝ) ^ k := by
    rw [hiter (k + 1), hiter k, inv_pow, pow_succ']
    ring
  rw [abelianCanonicalHeight_def, dynamicalHeight_def]
  simp_rw [hterm]
  rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  ring

private lemma abelianCanonicalHeight_parallelogram_nsmul {h : G → ℝ}
    (hh : IsApproxParallelogramHeight h) (x y : G) :
    abelianCanonicalHeight h (x + y) + abelianCanonicalHeight h (x - y) =
      2 • abelianCanonicalHeight h x + 2 • abelianCanonicalHeight h y := by
  rw [two_smul, two_smul]; linarith [abelianCanonicalHeight_parallelogram hh x y]

/-- The abelian Néron–Tate canonical height is even under negation. -/
theorem abelianCanonicalHeight_neg {h : G → ℝ} (hh : IsApproxParallelogramHeight h) (x : G) :
    abelianCanonicalHeight h (-x) = abelianCanonicalHeight h x :=
  TauCeti.QuadraticMap.map_neg_of_parallelogram (abelianCanonicalHeight_parallelogram_nsmul hh) x

/-- The abelian Néron–Tate canonical height scales by `m ^ 2` under integer multiples `m • x`. -/
theorem abelianCanonicalHeight_zsmul {h : G → ℝ} (hh : IsApproxParallelogramHeight h) (m : ℤ)
    (x : G) : abelianCanonicalHeight h (m • x) = (m : ℝ) ^ 2 * abelianCanonicalHeight h x := by
  rw [TauCeti.QuadraticMap.map_zsmul_of_parallelogram (abelianCanonicalHeight_zero h)
    (abelianCanonicalHeight_parallelogram_nsmul hh) m x]; ring

/-- The abelian Néron–Tate canonical height scales by `n ^ 2` under natural multiples `n • x`. -/
theorem abelianCanonicalHeight_nsmul {h : G → ℝ} (hh : IsApproxParallelogramHeight h) (n : ℕ)
    (x : G) : abelianCanonicalHeight h (n • x) = (n : ℝ) ^ 2 * abelianCanonicalHeight h x := by
  rw [← natCast_zsmul, abelianCanonicalHeight_zsmul hh]; push_cast; ring

/-- The abelian Néron–Tate canonical height packaged as a `ℤ`-quadratic form
`QuadraticMap ℤ G ℝ`. -/
noncomputable def abelianCanonicalHeightQuadratic {h : G → ℝ}
    (hh : IsApproxParallelogramHeight h) : QuadraticMap ℤ G ℝ :=
  TauCeti.QuadraticMap.ofParallelogram (smul_right_injective ℝ two_ne_zero)
    (abelianCanonicalHeight_parallelogram_nsmul hh)

/-- Evaluating `abelianCanonicalHeightQuadratic hh` at `x` returns `abelianCanonicalHeight h x`. -/
@[simp]
theorem abelianCanonicalHeightQuadratic_apply {h : G → ℝ} (hh : IsApproxParallelogramHeight h)
    (x : G) : abelianCanonicalHeightQuadratic hh x = abelianCanonicalHeight h x :=
  TauCeti.QuadraticMap.ofParallelogram_apply _ _ x

/-- The underlying function of `abelianCanonicalHeightQuadratic hh` is `abelianCanonicalHeight h`.
-/
@[simp] theorem coe_abelianCanonicalHeightQuadratic {h : G → ℝ}
    (hh : IsApproxParallelogramHeight h) :
    (abelianCanonicalHeightQuadratic hh : G → ℝ) = abelianCanonicalHeight h :=
  TauCeti.QuadraticMap.coe_ofParallelogram _ _

/-- The abelian Néron–Tate pairing packaged as a `ℤ`-bilinear form `LinearMap.BilinMap ℤ G ℝ`. -/
noncomputable def abelianNeronTateBilin {h : G → ℝ}
    (hh : IsApproxParallelogramHeight h) : LinearMap.BilinMap ℤ G ℝ :=
  QuadraticMap.associated' (abelianCanonicalHeightQuadratic hh)

/-- Evaluating `abelianNeronTateBilin hh` at `x, y` returns `abelianNeronTatePairing h x y`. -/
@[simp] theorem abelianNeronTateBilin_apply {h : G → ℝ} (hh : IsApproxParallelogramHeight h)
    (x y : G) :
    abelianNeronTateBilin hh x y = abelianNeronTatePairing h x y := by
  simp [abelianNeronTateBilin, abelianNeronTatePairing, QuadraticMap.associated_apply,
    inv_mul_eq_div]

/-- The abelian Néron–Tate pairing is symmetric. -/
theorem abelianNeronTatePairing_comm (h : G → ℝ) (x y : G) :
    abelianNeronTatePairing h x y = abelianNeronTatePairing h y x := by
  simp only [abelianNeronTatePairing, add_comm x y]; ring

/-- On the diagonal, the abelian Néron–Tate pairing recovers `abelianCanonicalHeight h`. -/
-- Note: `isApproxParallelogramHeight_iff` omits `@[simp]` so `abelianNeronTatePairing_self` stays
-- in `simpNF` without rewriting its `hh : IsApproxParallelogramHeight h` side condition.
@[simp]
theorem abelianNeronTatePairing_self {h : G → ℝ} (hh : IsApproxParallelogramHeight h) (x : G) :
    abelianNeronTatePairing h x x = abelianCanonicalHeight h x := by
  rw [← abelianNeronTateBilin_apply hh]
  exact (QuadraticMap.associated_eq_self_apply ℤ (abelianCanonicalHeightQuadratic hh) x).trans
    (abelianCanonicalHeightQuadratic_apply hh x)

/-- Every element of finite additive order has abelian canonical height zero. -/
theorem abelianCanonicalHeight_eq_zero_of_isOfFinAddOrder {h : G → ℝ}
    (hh : IsApproxParallelogramHeight h) {x : G} (hx : IsOfFinAddOrder x) :
    abelianCanonicalHeight h x = 0 := by
  have h1 := abelianCanonicalHeight_nsmul hh (addOrderOf x) x
  rw [addOrderOf_nsmul_eq_zero, abelianCanonicalHeight_zero] at h1
  exact (mul_eq_zero.mp h1.symm).resolve_left
    (pow_ne_zero 2 (Nat.cast_ne_zero.mpr hx.addOrderOf_pos.ne'))

/-- Every element of the `ℤ`-torsion submodule `Submodule.torsion ℤ G` has abelian canonical height
zero. -/
theorem abelianCanonicalHeight_eq_zero_of_mem_torsion {h : G → ℝ}
    (hh : IsApproxParallelogramHeight h) {x : G} (hx : x ∈ Submodule.torsion ℤ G) :
    abelianCanonicalHeight h x = 0 := by
  apply abelianCanonicalHeight_eq_zero_of_isOfFinAddOrder hh
  rwa [← AddCommGroup.mem_torsion, ← Submodule.torsion_int]

/-- The abelian Néron–Tate pairing vanishes when its left argument has finite additive order. -/
theorem abelianNeronTatePairing_eq_zero_of_isOfFinAddOrder_left {h : G → ℝ}
    (hh : IsApproxParallelogramHeight h) {x : G} (hx : IsOfFinAddOrder x) (y : G) :
    abelianNeronTatePairing h x y = 0 := by
  rw [← abelianNeronTateBilin_apply hh]
  simpa using ((((abelianNeronTateBilin hh).flip y).toAddMonoidHom.isOfFinAddOrder hx).eq_zero')

/-- The abelian Néron–Tate pairing vanishes when its right argument has finite additive order. -/
theorem abelianNeronTatePairing_eq_zero_of_isOfFinAddOrder_right {h : G → ℝ}
    (hh : IsApproxParallelogramHeight h) (x : G) {y : G} (hy : IsOfFinAddOrder y) :
    abelianNeronTatePairing h x y = 0 := by
  rw [abelianNeronTatePairing_comm,
    abelianNeronTatePairing_eq_zero_of_isOfFinAddOrder_left hh hy]

/-- `abelianNeronTatePairing` vanishes when its left argument lies in `Submodule.torsion ℤ G`. -/
theorem abelianNeronTatePairing_eq_zero_of_mem_torsion_left {h : G → ℝ}
    (hh : IsApproxParallelogramHeight h) {x : G} (hx : x ∈ Submodule.torsion ℤ G) (y : G) :
    abelianNeronTatePairing h x y = 0 := by
  apply abelianNeronTatePairing_eq_zero_of_isOfFinAddOrder_left hh _ y
  rwa [← AddCommGroup.mem_torsion, ← Submodule.torsion_int]

/-- `abelianNeronTatePairing` vanishes when its right argument lies in `Submodule.torsion ℤ G`. -/
theorem abelianNeronTatePairing_eq_zero_of_mem_torsion_right {h : G → ℝ}
    (hh : IsApproxParallelogramHeight h) (x : G) {y : G} (hy : y ∈ Submodule.torsion ℤ G) :
    abelianNeronTatePairing h x y = 0 := by
  rw [abelianNeronTatePairing_comm, abelianNeronTatePairing_eq_zero_of_mem_torsion_left hh hy]

/-- Reflexivity of `abelianNeronTateBilin hh`. -/
theorem isRefl_abelianNeronTateBilin {h : G → ℝ} (hh : IsApproxParallelogramHeight h) :
    (abelianNeronTateBilin hh).IsRefl := fun x y hxy ↦ by
  rw [abelianNeronTateBilin_apply, abelianNeronTatePairing_comm,
    ← abelianNeronTateBilin_apply hh, hxy]

/-- The `ℤ`-torsion submodule of `G` lies in the left kernel of `abelianNeronTateBilin hh`. -/
theorem torsion_le_ker_abelianNeronTateBilin {h : G → ℝ}
    (hh : IsApproxParallelogramHeight h) :
    Submodule.torsion ℤ G ≤ (abelianNeronTateBilin hh).ker := fun x hx ↦
  LinearMap.ext fun y ↦ by
    rw [abelianNeronTateBilin_apply, LinearMap.zero_apply]
    exact abelianNeronTatePairing_eq_zero_of_mem_torsion_left hh hx y

/-- The abelian Néron–Tate bilinear pairing descended to the torsion-free quotient
`G ⧸ Submodule.torsion ℤ G`. -/
noncomputable def abelianNeronTateModTorsion {h : G → ℝ}
    (hh : IsApproxParallelogramHeight h) :
    LinearMap.BilinMap ℤ (G ⧸ Submodule.torsion ℤ G) ℝ :=
  LinearMap.IsRefl.liftQ₂ (abelianNeronTateBilin hh) (Submodule.torsion ℤ G)
    (isRefl_abelianNeronTateBilin hh) (torsion_le_ker_abelianNeronTateBilin hh)

/-- Evaluating the descended pairing `abelianNeronTateModTorsion hh` on cosets recovers
`abelianNeronTatePairing h`. -/
@[simp] theorem abelianNeronTateModTorsion_mk {h : G → ℝ} (hh : IsApproxParallelogramHeight h)
    (x y : G) :
    abelianNeronTateModTorsion hh (Submodule.Quotient.mk x) (Submodule.Quotient.mk y) =
      abelianNeronTatePairing h x y := by
  simp [abelianNeronTateModTorsion]

/-- The descended Néron–Tate pairing on `G ⧸ Submodule.torsion ℤ G` is symmetric. -/
theorem abelianNeronTateModTorsion_comm {h : G → ℝ}
    (hh : IsApproxParallelogramHeight h) (u v : G ⧸ Submodule.torsion ℤ G) :
    abelianNeronTateModTorsion hh u v = abelianNeronTateModTorsion hh v u := by
  induction u using Submodule.Quotient.induction_on with
  | _ x =>
    induction v using Submodule.Quotient.induction_on with
    | _ y => simpa using abelianNeronTatePairing_comm h x y

/-! ### Nonnegativity and Cauchy–Schwarz inequality -/

/-- If `h` is bounded below on `G`, then `abelianCanonicalHeight h` is nonnegative on `G`. -/
theorem abelianCanonicalHeight_nonneg_of_bddBelow {h : G → ℝ}
    (hh : IsApproxParallelogramHeight h) (hbdd : BddBelow (Set.range h)) (x : G) :
    0 ≤ abelianCanonicalHeight h x :=
  dynamicalHeight_nonneg_of_bddBelow hh.isQuasiScalingHeight_two_nsmul hbdd x

/-- If `h` satisfies the Northcott property on `G`, then `abelianCanonicalHeight h` is nonnegative
on `G`. -/
theorem abelianCanonicalHeight_nonneg_of_northcott {h : G → ℝ}
    (hh : IsApproxParallelogramHeight h) [Northcott h] (x : G) :
    0 ≤ abelianCanonicalHeight h x := by
  obtain ⟨a, -, ha⟩ := Northcott.exists_min_image h Set.univ ⟨0, trivial⟩
  refine abelianCanonicalHeight_nonneg_of_bddBelow hh ⟨h a, ?_⟩ x
  rintro - ⟨y, rfl⟩
  exact ha y trivial

/-- Cauchy–Schwarz inequality for `abelianNeronTatePairing` whenever `abelianCanonicalHeight h`
is nonnegative on `G`. -/
theorem abelianNeronTatePairing_sq_le_of_nonneg {h : G → ℝ}
    (hh : IsApproxParallelogramHeight h) (hnonneg : ∀ z : G, 0 ≤ abelianCanonicalHeight h z)
    (x y : G) :
    (abelianNeronTatePairing h x y) ^ 2 ≤
      abelianCanonicalHeight h x * abelianCanonicalHeight h y := by
  set a := abelianCanonicalHeight h x
  set b := abelianNeronTatePairing h x y
  set c := abelianCanonicalHeight h y
  have hquad_int (p q : ℤ) :
      0 ≤ (p : ℝ) ^ 2 * a + 2 * (p : ℝ) * (q : ℝ) * b + (q : ℝ) ^ 2 * c := by
    have h0 := hnonneg (p • x + q • y)
    rw [← abelianNeronTatePairing_self hh (p • x + q • y), ← abelianNeronTateBilin_apply hh] at h0
    simp only [map_add, map_zsmul, LinearMap.add_apply, LinearMap.smul_apply, zsmul_eq_mul,
      abelianNeronTateBilin_apply, abelianNeronTatePairing_self hh,
      abelianNeronTatePairing_comm h y x] at h0
    linarith
  have hquad_rat (r : ℚ) : 0 ≤ (r : ℝ) ^ 2 * a + 2 * (r : ℝ) * b + c := by
    have hq : (0 : ℝ) < (r.den : ℝ) := Nat.cast_pos.mpr r.pos
    have h1 := hquad_int r.num r.den
    rw [show (r : ℝ) = (r.num : ℝ) / (r.den : ℝ) by exact_mod_cast (Rat.num_div_den r).symm,
      show ((r.num : ℝ) / (r.den : ℝ)) ^ 2 * a + 2 * ((r.num : ℝ) / (r.den : ℝ)) * b + c =
        ((r.num : ℝ) ^ 2 * a + 2 * (r.num : ℝ) * (r.den : ℝ) * b +
          ((r.den : ℤ) : ℝ) ^ 2 * c) / (r.den : ℝ) ^ 2 by push_cast; field_simp]
    exact div_nonneg h1 (sq_nonneg _)
  have hquad_real (t : ℝ) : 0 ≤ t ^ 2 * a + 2 * t * b + c :=
    Rat.denseRange_cast.induction_on t (isClosed_le continuous_const (by fun_prop)) hquad_rat
  rcases (hnonneg x).eq_or_lt with ha0 | hapos
  · have ha : a = 0 := ha0.symm
    have hb : b = 0 := by
      by_contra hne
      have ht := hquad_real (-(c + 1) / (2 * b))
      rw [ha, mul_zero, zero_add] at ht
      have hsimpl : 2 * (-(c + 1) / (2 * b)) * b + c = -1 := by field_simp; ring
      linarith
    simp [a, b, ha, hb]
  · have ht := mul_nonneg (hquad_real (-b / a)) hapos.le
    have ha' : a ≠ 0 := hapos.ne'
    have hsimpl : ((-b / a) ^ 2 * a + 2 * (-b / a) * b + c) * a = a * c - b ^ 2 := by
      field_simp; ring
    linarith

/-- Cauchy–Schwarz inequality for `abelianNeronTatePairing` when `h` is bounded below on `G`. -/
theorem abelianNeronTatePairing_sq_le_of_bddBelow {h : G → ℝ}
    (hh : IsApproxParallelogramHeight h) (hbdd : BddBelow (Set.range h)) (x y : G) :
    (abelianNeronTatePairing h x y) ^ 2 ≤
      abelianCanonicalHeight h x * abelianCanonicalHeight h y :=
  abelianNeronTatePairing_sq_le_of_nonneg hh (abelianCanonicalHeight_nonneg_of_bddBelow hh hbdd) x y

/-- Cauchy–Schwarz inequality for `abelianNeronTatePairing` when `h` satisfies the Northcott
property on `G`. -/
theorem abelianNeronTatePairing_sq_le_of_northcott {h : G → ℝ}
    (hh : IsApproxParallelogramHeight h) [Northcott h] (x y : G) :
    (abelianNeronTatePairing h x y) ^ 2 ≤
      abelianCanonicalHeight h x * abelianCanonicalHeight h y :=
  abelianNeronTatePairing_sq_le_of_nonneg hh (abelianCanonicalHeight_nonneg_of_northcott hh) x y

/-! ### Torsion characterization and positive-definite Gram matrix -/

/-- Under `Northcott h`, an element `x : G` has abelian canonical height zero if and only if `x` has
finite additive order. -/
theorem abelianCanonicalHeight_eq_zero_iff_isOfFinAddOrder {h : G → ℝ}
    (hh : IsApproxParallelogramHeight h) [Northcott h] (x : G) :
    abelianCanonicalHeight h x = 0 ↔ IsOfFinAddOrder x := by
  refine ⟨fun hx ↦ ?_, abelianCanonicalHeight_eq_zero_of_isOfFinAddOrder hh⟩
  have hN : Northcott (abelianCanonicalHeight h) :=
    (northcott_abelianCanonicalHeight_iff hh).mpr inferInstance
  refine finite_multiples.1 ((hN.finite_le 0).subset ?_)
  rintro y ⟨n, rfl⟩
  simp [abelianCanonicalHeight_nsmul hh n x, hx]

/-- Under `Northcott h`, an element `x : G` has abelian canonical height zero if and only if
`x ∈ Submodule.torsion ℤ G`. -/
theorem abelianCanonicalHeight_eq_zero_iff_mem_torsion {h : G → ℝ}
    (hh : IsApproxParallelogramHeight h) [Northcott h] (x : G) :
    abelianCanonicalHeight h x = 0 ↔ x ∈ Submodule.torsion ℤ G := by
  rw [abelianCanonicalHeight_eq_zero_iff_isOfFinAddOrder hh, ← AddCommGroup.mem_torsion,
    ← Submodule.torsion_int]
  rfl

/-- Under `Northcott h`, the descended Néron–Tate pairing on `G ⧸ Submodule.torsion ℤ G` vanishes
on the diagonal only at `0`. -/
@[simp] theorem abelianNeronTateModTorsion_self_eq_zero_iff {h : G → ℝ}
    (hh : IsApproxParallelogramHeight h) [Northcott h] (u : G ⧸ Submodule.torsion ℤ G) :
    abelianNeronTateModTorsion hh u u = 0 ↔ u = 0 := by
  induction u using Submodule.Quotient.induction_on with
  | _ x =>
    rw [abelianNeronTateModTorsion_mk, abelianNeronTatePairing_self hh,
      abelianCanonicalHeight_eq_zero_iff_mem_torsion hh, Submodule.Quotient.mk_eq_zero]

/-- Under `Northcott h`, the torsion submodule `Submodule.torsion ℤ G` is finite. -/
theorem finite_torsion_of_northcott {h : G → ℝ}
    (hh : IsApproxParallelogramHeight h) [Northcott h] :
    Finite (Submodule.torsion ℤ G) := by
  have hN : Northcott (abelianCanonicalHeight h) :=
    (northcott_abelianCanonicalHeight_iff hh).mpr inferInstance
  exact ((hN.finite_le 0).subset fun x hx ↦ by
    simp [abelianCanonicalHeight_eq_zero_of_mem_torsion hh hx]).to_subtype

/-- Under `Northcott h`, the quadratic form `u ↦ abelianNeronTateModTorsion hh u u` on the
torsion-free quotient `G ⧸ Submodule.torsion ℤ G` satisfies the Northcott property. -/
theorem northcott_abelianNeronTateModTorsion {h : G → ℝ}
    (hh : IsApproxParallelogramHeight h) [Northcott h] :
    Northcott (fun u : G ⧸ Submodule.torsion ℤ G ↦ abelianNeronTateModTorsion hh u u) where
  finite_le B := by
    have hN : Northcott (abelianCanonicalHeight h) :=
      (northcott_abelianCanonicalHeight_iff hh).mpr inferInstance
    refine ((hN.finite_le B).image
      (Submodule.Quotient.mk (p := Submodule.torsion ℤ G))).subset ?_
    intro u hu
    induction u using Submodule.Quotient.induction_on with
    | _ x => exact ⟨x, by simpa [abelianNeronTatePairing_self hh] using hu, rfl⟩

variable (G) in
/-- When `G` is a finitely generated additive commutative group, the torsion-free quotient
`G ⧸ Submodule.torsion ℤ G` is a finitely generated `ℤ`-module. -/
theorem finite_quotient_torsion [AddGroup.FG G] :
    Module.Finite ℤ (G ⧸ Submodule.torsion ℤ G) :=
  inferInstance

variable (G) in
/-- When `G` is a finitely generated additive commutative group, the torsion-free quotient
`G ⧸ Submodule.torsion ℤ G` is a free `ℤ`-module. -/
theorem free_quotient_torsion [AddGroup.FG G] :
    Module.Free ℤ (G ⧸ Submodule.torsion ℤ G) :=
  inferInstance

/-- The real Gram matrix of the descended Néron–Tate pairing `abelianNeronTateModTorsion hh` with
respect to a `ℤ`-basis `b` of `G ⧸ Submodule.torsion ℤ G`. -/
noncomputable def abelianNeronTateGramMatrix {h : G → ℝ}
    (hh : IsApproxParallelogramHeight h) {ι : Type*}
    (b : Module.Basis ι ℤ (G ⧸ Submodule.torsion ℤ G)) : Matrix ι ι ℝ :=
  LinearMap.toMatrix₂Aux ℤ b b (abelianNeronTateModTorsion hh)

/-- The `(i, j)`-entry of `abelianNeronTateGramMatrix hh b` is
`abelianNeronTateModTorsion hh (b i) (b j)`. -/
@[simp] theorem abelianNeronTateGramMatrix_apply {h : G → ℝ} (hh : IsApproxParallelogramHeight h)
    {ι : Type*}
    (b : Module.Basis ι ℤ (G ⧸ Submodule.torsion ℤ G)) (i j : ι) :
    abelianNeronTateGramMatrix hh b i j = abelianNeronTateModTorsion hh (b i) (b j) := by
  simp [abelianNeronTateGramMatrix]

/-- Evaluating the quadratic form of `abelianNeronTateGramMatrix hh b` on integer coordinate vectors
recovers `abelianNeronTateModTorsion hh`. -/
theorem abelianNeronTateGramMatrix_dotProduct_mulVec {h : G → ℝ}
    (hh : IsApproxParallelogramHeight h) {ι : Type*} [Fintype ι]
    (b : Module.Basis ι ℤ (G ⧸ Submodule.torsion ℤ G)) (z w : ι → ℤ) :
    (fun i ↦ (z i : ℝ)) ⬝ᵥ abelianNeronTateGramMatrix hh b *ᵥ (fun i ↦ (w i : ℝ)) =
      abelianNeronTateModTorsion hh (b.equivFun.symm z) (b.equivFun.symm w) := by
  classical
  rw [← LinearMap.sum_repr_mul_repr_mul b b (b.equivFun.symm z) (b.equivFun.symm w)]
  simp [Finsupp.sum_fintype, dotProduct, Matrix.mulVec, Finset.mul_sum,
    Finsupp.single_apply, mul_comm, mul_left_comm]

/-- The Gram matrix `abelianNeronTateGramMatrix hh b` is symmetric. -/
theorem isSymm_abelianNeronTateGramMatrix {h : G → ℝ}
    (hh : IsApproxParallelogramHeight h) {ι : Type*}
    (b : Module.Basis ι ℤ (G ⧸ Submodule.torsion ℤ G)) :
    (abelianNeronTateGramMatrix hh b).IsSymm := by
  ext i j
  simpa using abelianNeronTateModTorsion_comm hh (b j) (b i)

/-- Under `Northcott h`, for every finite `ℤ`-basis `b` of `G ⧸ Submodule.torsion ℤ G`, the real
Gram matrix `abelianNeronTateGramMatrix hh b` is positive-definite. -/
theorem posDef_abelianNeronTateGramMatrix {h : G → ℝ}
    (hh : IsApproxParallelogramHeight h) [Northcott h] {ι : Type*} [Finite ι]
    (b : Module.Basis ι ℤ (G ⧸ Submodule.torsion ℤ G)) :
    (abelianNeronTateGramMatrix hh b).PosDef := by
  let : Fintype ι := Fintype.ofFinite ι
  have hN := northcott_abelianNeronTateModTorsion hh
  apply (isSymm_abelianNeronTateGramMatrix hh b).posDef_of_northcott
  refine ⟨fun B ↦ ?_⟩
  simp_rw [abelianNeronTateGramMatrix_dotProduct_mulVec]
  exact (hN.finite_le B).preimage b.equivFun.symm.injective.injOn

/-- Under `Northcott h`, for every finite `ℤ`-basis `b` of `G ⧸ Submodule.torsion ℤ G`, the real
Gram matrix `abelianNeronTateGramMatrix hh b` has strictly positive determinant. -/
theorem det_abelianNeronTateGramMatrix_pos {h : G → ℝ}
    (hh : IsApproxParallelogramHeight h) [Northcott h] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℤ (G ⧸ Submodule.torsion ℤ G)) :
    0 < (abelianNeronTateGramMatrix hh b).det :=
  (posDef_abelianNeronTateGramMatrix hh b).det_pos

end AbelianNeronTate

/-! ### Elliptic curve canonical height specialization -/

section EllipticCurve

variable {F : Type*} [Field F] [AdmissibleAbsValues F] [DecidableEq F]
  (W : WeierstrassCurve.Affine F) [W.toAffine.IsElliptic]

/-- On an elliptic curve `W` over a field with admissible absolute values, the naive height
`WeierstrassCurve.Affine.Point.naiveHeight` satisfies `IsApproxParallelogramHeight`. -/
theorem isApproxParallelogramHeight_naiveHeight :
    IsApproxParallelogramHeight (WeierstrassCurve.Affine.Point.naiveHeight (W := W)) :=
  WeierstrassCurve.Affine.approx_parallelogram_law W

/-- On an elliptic curve `W`, `abelianCanonicalHeight` applied to `Point.naiveHeight` coincides
with `WeierstrassCurve.Affine.Point.canonicalHeight`. -/
theorem abelianCanonicalHeight_naiveHeight_eq_canonicalHeight (P : W.Point) :
    abelianCanonicalHeight (WeierstrassCurve.Affine.Point.naiveHeight (W := W)) P =
      P.canonicalHeight :=
  tendsto_nhds_unique (tendsto_abelianCanonicalHeight (isApproxParallelogramHeight_naiveHeight W) P)
    P.tendsto_naiveHeight_two_pow_nsmul_div_four_pow

end EllipticCurve

/-! ### Sharpness counterexample and `[Nontrivial]` witnesses on `ℤ` -/

section IntWitnesses

/-- The negative quadratic function `x ↦ -(x : ℝ) ^ 2` on `ℤ` satisfies the approximate (indeed
exact) parallelogram law. -/
theorem isApproxParallelogramHeight_neg_sq_int :
    IsApproxParallelogramHeight (fun x : ℤ ↦ -(x : ℝ) ^ 2) :=
  ⟨0, fun x y ↦ by push_cast; ring_nf; simp⟩

/-- Because `x ↦ -(x : ℝ) ^ 2` scales by `4` under doubling, its abelian canonical height on `ℤ`
equals `-(x : ℝ) ^ 2`. -/
theorem abelianCanonicalHeight_neg_sq_int (x : ℤ) :
    abelianCanonicalHeight (fun z : ℤ ↦ -(z : ℝ) ^ 2) x = -(x : ℝ) ^ 2 := by
  have hEq : (fun z : ℤ ↦ -(z : ℝ) ^ 2) =
      dynamicalHeight (fun z : ℤ ↦ 2 • z) 4 (fun z : ℤ ↦ -(z : ℝ) ^ 2) := by
    refine eq_dynamicalHeight_of_map_eq_and_bdd
      isApproxParallelogramHeight_neg_sq_int.isQuasiScalingHeight_two_nsmul
      (fun z ↦ ?_) ⟨0, fun z ↦ by simp⟩
    simp only [nsmul_eq_mul]
    push_cast
    ring
  exact (congrFun hEq x).symm

/-- At `x = 1 : ℤ`, the abelian canonical height of `z ↦ -(z : ℝ) ^ 2` equals `-1`. -/
@[simp] theorem abelianCanonicalHeight_neg_sq_int_one :
    abelianCanonicalHeight (fun z : ℤ ↦ -(z : ℝ) ^ 2) 1 = -1 := by
  rw [abelianCanonicalHeight_neg_sq_int]; norm_num

/-- Without boundedness below or the Northcott property, `z ↦ -(z : ℝ) ^ 2` on `ℤ` satisfies the
approximate parallelogram law yet has strictly negative canonical height at `1`. -/
theorem abelianCanonicalHeight_neg_sq_int_one_lt_zero :
    abelianCanonicalHeight (fun z : ℤ ↦ -(z : ℝ) ^ 2) 1 < 0 := by
  rw [abelianCanonicalHeight_neg_sq_int_one]; norm_num

/-- Positive `[Nontrivial]` witness on `ℤ` for `IsQuasiScalingHeight`: `x ↦ (x : ℝ) ^ 2` is
`(x ↦ 2 * x, 4)`-quasi-scaling. -/
theorem isQuasiScalingHeight_sq_int :
    IsQuasiScalingHeight (fun x : ℤ ↦ 2 * x) 4 (fun x : ℤ ↦ (x : ℝ) ^ 2) :=
  ⟨by norm_num, 0, fun x ↦ by push_cast; ring_nf; simp⟩

/-- Existential non-vacuity witness on `ℤ` for `IsQuasiScalingHeight`. -/
theorem exists_isQuasiScalingHeight_int :
    ∃ (φ : ℤ → ℤ) (d : ℝ) (h : ℤ → ℝ), IsQuasiScalingHeight φ d h :=
  ⟨_, _, _, isQuasiScalingHeight_sq_int⟩

/-- Negative `[Nontrivial]` witness on `ℤ` for `IsQuasiScalingHeight`: `x ↦ (x : ℝ) ^ 2` is not
`(id, 2)`-quasi-scaling. -/
theorem not_isQuasiScalingHeight_id_two_sq_int :
    ¬ IsQuasiScalingHeight (id : ℤ → ℤ) 2 (fun x : ℤ ↦ (x : ℝ) ^ 2) := by
  rintro ⟨-, C, hC⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (max C 0)
  have hx := hC n
  dsimp only [id_eq] at hx
  have h1 : |((n : ℤ) : ℝ) ^ 2 - 2 * ((n : ℤ) : ℝ) ^ 2| = (n : ℝ) ^ 2 := by
    push_cast
    rw [show (n : ℝ) ^ 2 - 2 * (n : ℝ) ^ 2 = -((n : ℝ) ^ 2) by ring, abs_neg,
      abs_of_nonneg (sq_nonneg _)]
  rw [h1] at hx
  have hn0 : (0 : ℝ) < n := (le_max_right C 0).trans_lt hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.succ_le_of_lt (Nat.cast_pos.mp hn0)
  nlinarith [le_max_left C 0]

/-- Existential non-tautology witness on `ℤ` for `IsQuasiScalingHeight`. -/
theorem exists_not_isQuasiScalingHeight_int :
    ∃ (φ : ℤ → ℤ) (d : ℝ) (h : ℤ → ℝ), ¬ IsQuasiScalingHeight φ d h :=
  ⟨_, _, _, not_isQuasiScalingHeight_id_two_sq_int⟩

/-- Positive `[Nontrivial]` witness on `ℤ` for `IsApproxParallelogramHeight`: `x ↦ (x : ℝ) ^ 2`. -/
theorem isApproxParallelogramHeight_sq_int :
    IsApproxParallelogramHeight (fun x : ℤ ↦ (x : ℝ) ^ 2) :=
  ⟨0, fun x y ↦ by push_cast; ring_nf; simp⟩

/-- Existential non-vacuity witness on `ℤ` for `IsApproxParallelogramHeight`. -/
theorem exists_isApproxParallelogramHeight_int : ∃ h : ℤ → ℝ, IsApproxParallelogramHeight h :=
  ⟨_, isApproxParallelogramHeight_sq_int⟩

/-- Negative `[Nontrivial]` witness on `ℤ` for `IsApproxParallelogramHeight`: the cubic function
`x ↦ (x : ℝ) ^ 3` violates the approximate parallelogram law. -/
theorem not_isApproxParallelogramHeight_cube_int :
    ¬ IsApproxParallelogramHeight (fun x : ℤ ↦ (x : ℝ) ^ 3) := by
  rintro ⟨C, hC⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (max C 0)
  have hx := hC n n
  dsimp only at hx
  have h1 : |((n + n : ℤ) : ℝ) ^ 3 + ((n - n : ℤ) : ℝ) ^ 3 -
      2 * (((n : ℤ) : ℝ) ^ 3 + ((n : ℤ) : ℝ) ^ 3)| = 4 * (n : ℝ) ^ 3 := by
    rw [show ((n + n : ℤ) : ℝ) ^ 3 + ((n - n : ℤ) : ℝ) ^ 3 -
        2 * (((n : ℤ) : ℝ) ^ 3 + ((n : ℤ) : ℝ) ^ 3) = 4 * (n : ℝ) ^ 3 by push_cast; ring,
      abs_of_nonneg (by positivity)]
  rw [h1] at hx
  have hn0 : (0 : ℝ) < n := (le_max_right C 0).trans_lt hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.succ_le_of_lt (Nat.cast_pos.mp hn0)
  have hsq : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
  nlinarith [le_max_left C 0]

/-- Existential non-tautology witness on `ℤ` for `IsApproxParallelogramHeight`. -/
theorem exists_not_isApproxParallelogramHeight_int :
    ∃ h : ℤ → ℝ, ¬ IsApproxParallelogramHeight h := ⟨_, not_isApproxParallelogramHeight_cube_int⟩

/-- The quadratic height `x ↦ (x : ℝ) ^ 2` on `ℤ` satisfies the Northcott property. -/
instance northcott_sq_int : Northcott (fun x : ℤ ↦ (x : ℝ) ^ 2) where
  finite_le B := by
    obtain ⟨N, hN⟩ := exists_nat_gt (max B 1)
    refine (Set.finite_Icc (-(N : ℤ)) (N : ℤ)).subset fun x hx ↦ ?_
    have hsq : (x : ℝ) ^ 2 ≤ (N : ℝ) ^ 2 := by
      have : (x : ℝ) ^ 2 ≤ B := hx
      nlinarith [le_max_left B 1, le_max_right B 1]
    exact abs_le.mp (by exact_mod_cast abs_le_of_sq_le_sq hsq (Nat.cast_nonneg N))

end IntWitnesses

end Height
