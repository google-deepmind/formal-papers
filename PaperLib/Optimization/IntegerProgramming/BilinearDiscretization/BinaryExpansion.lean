module

public import PaperLib.Optimization.IntegerProgramming.BlockFixing
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Continuous-Binary McCormick Envelopes, Dyadic Binary Expansions, and SOS1 Grid Discretizations

Mixed-integer linear programming (MILP) discretizations of bounded bilinear products `w = x * y`
over `ℝ`: exact four-inequality McCormick linearizations of continuous-binary products `v = x * z`,
conditional upper-bound tightening and finite-sum aggregation with fractional LP-relaxation
separation results, dyadic binary expansions over the uniform arithmetic-progression grid on
`[0, 1]` with unconditional binary uniqueness and bit-dependent product bounds, and special ordered
set of type 1 (SOS1) finite-grid representations with reciprocal bound tightening. All results are
proved under the standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), and concrete
non-vacuity and hypothesis-sharpness witnesses are verified internally as `private` theorems.

## Main definitions

- `PaperLib.Optimization.IsMcCormickBinaryProductOn`: two-sided McCormick linearization of a
  continuous-binary product `v = x * z` with `x ∈ [xL, xU]` and `z ∈ {0, 1}`.
- `PaperLib.Optimization.IsMcCormickBinaryProduct`: four-inequality McCormick linearization of a
  continuous-binary product `v = x * z` with `x ∈ [0, xU]` and `z ∈ {0, 1}`.
- `PaperLib.Optimization.dyadicBitWeight`: dyadic bit weight `2 ^ (-p)` for `0`-based index `p`.
- `PaperLib.Optimization.dyadicBinaryEval`: dyadic binary evaluation `∑ p : Fin n, 2 ^ (-p) * Z p`.
- `PaperLib.Optimization.dyadicGrid`: uniform arithmetic-progression grid
  `{k * 2 ^ (1 - n) | 0 ≤ k ≤ 2 ^ (n - 1)} ⊆ ℝ`.
- `PaperLib.Optimization.IsSOS1GridRep`: SOS1 finite-grid representation of `y : ℝ` over
  `ψ : μ → ℝ`.
- `PaperLib.Optimization.dyadicGridLevel`: strictly increasing enumeration of `dyadicGrid n`.

## Main results

- **Continuous-binary McCormick product system**:
  `PaperLib.Optimization.isMcCormickBinaryProductOn_iff`,
  `PaperLib.Optimization.isMcCormickBinaryProductOn_zero_iff`,
  `PaperLib.Optimization.IsMcCormickBinaryProductOn.mono_bounds`,
  `PaperLib.Optimization.isMcCormickBinaryProductOn_mul_self`,
  `PaperLib.Optimization.IsMcCormickBinaryProductOn.eq_mul`,
  `PaperLib.Optimization.IsMcCormickBinaryProductOn.mem_Icc_of_isBinary`,
  `PaperLib.Optimization.isMcCormickBinaryProductOn_iff_of_isBinary`,
  `PaperLib.Optimization.existsUnique_isMcCormickBinaryProductOn`,
  `PaperLib.Optimization.isMcCormickBinaryProduct_iff`,
  `PaperLib.Optimization.isMcCormickBinaryProduct_mul_self`,
  `PaperLib.Optimization.IsMcCormickBinaryProduct.mono_upper`,
  `PaperLib.Optimization.IsMcCormickBinaryProduct.eq_zero_of_zero`,
  `PaperLib.Optimization.IsMcCormickBinaryProduct.eq_of_one`,
  `PaperLib.Optimization.IsMcCormickBinaryProduct.eq_mul`,
  `PaperLib.Optimization.isMcCormickBinaryProduct_iff_eq_mul`,
  `PaperLib.Optimization.existsUnique_isMcCormickBinaryProduct`,
  `PaperLib.Optimization.IsMcCormickBinaryProduct.tightened_upper_of_imp`,
  `PaperLib.Optimization.exists_fractional_gt_mul_isMcCormickBinaryProduct`,
  `PaperLib.Optimization.sum_eq_sum_mul_of_isMcCormickBinaryProduct`,
  `PaperLib.Optimization.isMcCormickBinaryProduct_sum`,
  `PaperLib.Optimization.sum_le_mul_of_isMcCormickBinaryProduct`,
  `PaperLib.Optimization.sum_lower_bound_of_isMcCormickBinaryProduct`,
  `PaperLib.Optimization.exists_fractional_sum_gt_mul_isMcCormickBinaryProduct`.
- **Dyadic bit weights, binary evaluation, and arithmetic-progression grid**:
  `PaperLib.Optimization.dyadicBitWeight_eq_two_zpow_one_sub`,
  `PaperLib.Optimization.dyadicBinaryEval_succ`,
  `PaperLib.Optimization.dyadicBitWeight_le_dyadicBinaryEval_of_eq_one`,
  `PaperLib.Optimization.dyadicBinaryEval_eq_one_of_zero_eq_one`,
  `PaperLib.Optimization.dyadicBinaryEval_le_one_sub_of_zero_eq_zero`,
  `PaperLib.Optimization.mem_dyadicGrid_iff`,
  `PaperLib.Optimization.card_dyadicGrid`,
  `PaperLib.Optimization.dyadicBinaryEval_mem_dyadicGrid`,
  `PaperLib.Optimization.mem_dyadicGrid_iff_exists_dyadicBinaryEval`,
  `PaperLib.Optimization.existsUnique_isBinaryVec_dyadicBinaryEval`,
  `PaperLib.Optimization.existsUnique_isBinaryVec_le_one_dyadicBinaryEval`,
  `PaperLib.Optimization.dyadicBinaryEval_mul_eq_sum`,
  `PaperLib.Optimization.le_two_pow_mul_of_mul_le_of_eq_one`,
  `PaperLib.Optimization.mccormick_le_two_pow_mul`,
  `PaperLib.Optimization.two_pow_mul_lt_iff_lt_logb`.
- **SOS1 finite-grid representations and reciprocal tightening**:
  `PaperLib.Optimization.isSOS1GridRep_iff`,
  `PaperLib.Optimization.IsSOS1GridRep.exists_eq_one`,
  `PaperLib.Optimization.exists_isSOS1GridRep_iff_mem_image`,
  `PaperLib.Optimization.existsUnique_isSOS1GridRep_of_injective`,
  `PaperLib.Optimization.sos1_mul_eq_sum`,
  `PaperLib.Optimization.sos1_le_div_of_mul_le_of_eq_one`,
  `PaperLib.Optimization.sos1_mccormick_le_div_mul`,
  `PaperLib.Optimization.sos1_div_lt_iff`,
  `PaperLib.Optimization.exists_isSOS1GridRep_dyadicGridLevel_iff`.

## References

- G. P. McCormick, *Computability of global solutions to factorable nonconvex programs: Part I —
  Convex underestimating problems*, Mathematical Programming 10 (1976), 147–175,
  doi:10.1007/bf01580665.
- M. Tawarmalani and N. V. Sahinidis, *Convexification and Global Optimization in Continuous and
  Mixed-Integer Nonlinear Programming*, Springer (2002), doi:10.1007/978-1-4757-3532-1.
- A. Gupte, S. Ahmed, M. S. Cheon, and S. Dey, *Solving Mixed Integer Bilinear Problems Using MILP
  Formulations*, SIAM Journal on Optimization 23(2) (2013), 721–744, doi:10.1137/110836183.
- J. P. Vielma, *Mixed Integer Linear Programming Formulation Techniques*, SIAM Review 57(1)
  (2015), 3–57, doi:10.1137/130915303.
* Yifu Chen, Christos T. Maravelias, Xiaomin Zhang, *Tightening Discretization-based MILP Models
  for the Pooling Problem using Upper Bounds on Bilinear Terms*, arXiv:2207.03699 (2022) (source
  licensed under CC BY 4.0).
-/

public section

open Optimization

namespace PaperLib.Optimization

/-! ### Continuous-binary McCormick product linearization, tightening, and aggregation -/

section McCormickBinaryProduct

/-- Two-sided McCormick linearization of a continuous-binary product `v = x * z` with continuous
variable `x ∈ [xL, xU]` and binary variable `z ∈ {0, 1}`:
`xL * z ≤ v`, `v ≤ xU * z`, `x - xU * (1 - z) ≤ v`, and `v ≤ x - xL * (1 - z)`. -/
def IsMcCormickBinaryProductOn (xL xU x z v : ℝ) : Prop :=
  xL * z ≤ v ∧ v ≤ xU * z ∧ x - xU * (1 - z) ≤ v ∧ v ≤ x - xL * (1 - z)

lemma isMcCormickBinaryProductOn_def (xL xU x z v : ℝ) :
    IsMcCormickBinaryProductOn xL xU x z v =
      (xL * z ≤ v ∧ v ≤ xU * z ∧ x - xU * (1 - z) ≤ v ∧ v ≤ x - xL * (1 - z)) := by rfl

@[grind =]
lemma isMcCormickBinaryProductOn_iff {xL xU x z v : ℝ} :
    IsMcCormickBinaryProductOn xL xU x z v ↔
      xL * z ≤ v ∧ v ≤ xU * z ∧ x - xU * (1 - z) ≤ v ∧ v ≤ x - xL * (1 - z) := Iff.rfl

/-- Lower-scaled binary bound `xL * z ≤ v` from `IsMcCormickBinaryProductOn xL xU x z v`. -/
theorem IsMcCormickBinaryProductOn.mul_le {xL xU x z v : ℝ}
    (h : IsMcCormickBinaryProductOn xL xU x z v) : xL * z ≤ v :=
  h.1

/-- Upper-scaled binary bound `v ≤ xU * z` from `IsMcCormickBinaryProductOn xL xU x z v`. -/
theorem IsMcCormickBinaryProductOn.le_mul {xL xU x z v : ℝ}
    (h : IsMcCormickBinaryProductOn xL xU x z v) : v ≤ xU * z :=
  h.2.1

/-- Lower McCormick envelope `x - xU * (1 - z) ≤ v` from `IsMcCormickBinaryProductOn`. -/
theorem IsMcCormickBinaryProductOn.lower_bound {xL xU x z v : ℝ}
    (h : IsMcCormickBinaryProductOn xL xU x z v) : x - xU * (1 - z) ≤ v :=
  h.2.2.1

/-- Upper McCormick envelope `v ≤ x - xL * (1 - z)` from `IsMcCormickBinaryProductOn`. -/
theorem IsMcCormickBinaryProductOn.upper_bound {xL xU x z v : ℝ}
    (h : IsMcCormickBinaryProductOn xL xU x z v) : v ≤ x - xL * (1 - z) :=
  h.2.2.2

/-- Relaxing `[xL, xU]` to `[xL', xU']` preserves `IsMcCormickBinaryProductOn` whenever
`z ∈ [0, 1]`. -/
theorem IsMcCormickBinaryProductOn.mono_bounds {xL xU xL' xU' x z v : ℝ}
    (h : IsMcCormickBinaryProductOn xL xU x z v) (hz0 : 0 ≤ z) (hz1 : z ≤ 1)
    (hxL : xL' ≤ xL) (hxU : xU ≤ xU') :
    IsMcCormickBinaryProductOn xL' xU' x z v := by
  have h1z : 0 ≤ 1 - z := sub_nonneg.mpr hz1
  refine ⟨(mul_le_mul_of_nonneg_right hxL hz0).trans h.mul_le,
    h.le_mul.trans (mul_le_mul_of_nonneg_right hxU hz0), ?_, ?_⟩
  · linarith [h.lower_bound, mul_le_mul_of_nonneg_right hxU h1z]
  · linarith [h.upper_bound, mul_le_mul_of_nonneg_right hxL h1z]

/-- On `xL ≤ x ≤ xU` and `0 ≤ z ≤ 1`, the true product `v = x * z` satisfies
`IsMcCormickBinaryProductOn xL xU x z (x * z)`. -/
theorem isMcCormickBinaryProductOn_mul_self {xL xU x z : ℝ}
    (hxL : xL ≤ x) (hxU : x ≤ xU) (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    IsMcCormickBinaryProductOn xL xU x z (x * z) := by
  have h1z : 0 ≤ 1 - z := sub_nonneg.mpr hz1
  refine ⟨mul_le_mul_of_nonneg_right hxL hz0, mul_le_mul_of_nonneg_right hxU hz0, ?_, ?_⟩
  · have hprod : 0 ≤ (xU - x) * (1 - z) := mul_nonneg (sub_nonneg.mpr hxU) h1z
    linarith
  · have hprod : 0 ≤ (x - xL) * (1 - z) := mul_nonneg (sub_nonneg.mpr hxL) h1z
    linarith

/-- At `z = 0`, `IsMcCormickBinaryProductOn xL xU x z v` forces `v = 0`. -/
theorem IsMcCormickBinaryProductOn.eq_zero_of_zero {xL xU x z v : ℝ}
    (h : IsMcCormickBinaryProductOn xL xU x z v) (hz : z = 0) : v = 0 := by
  have h1 := h.mul_le
  have h2 := h.le_mul
  rw [hz, mul_zero] at h1 h2
  linarith

/-- At `z = 1`, `IsMcCormickBinaryProductOn xL xU x z v` forces `v = x`. -/
theorem IsMcCormickBinaryProductOn.eq_of_one {xL xU x z v : ℝ}
    (h : IsMcCormickBinaryProductOn xL xU x z v) (hz : z = 1) : v = x := by
  have h1 := h.lower_bound
  have h2 := h.upper_bound
  rw [hz, sub_self, mul_zero, sub_zero] at h1 h2
  linarith

/-- Unconditional binary soundness: if `IsMcCormickBinaryProductOn xL xU x z v` and `IsBinary z`,
then `v = x * z`. -/
theorem IsMcCormickBinaryProductOn.eq_mul {xL xU x z v : ℝ}
    (h : IsMcCormickBinaryProductOn xL xU x z v) (hz : IsBinary z) : v = x * z := by
  rcases (isBinary_iff z).mp hz with rfl | rfl
  · simp [h.eq_zero_of_zero rfl]
  · simp [h.eq_of_one rfl]

/-- For binary `z ∈ {0, 1}`, `IsMcCormickBinaryProductOn xL xU x z v` enforces `x ∈ [xL, xU]`. -/
theorem IsMcCormickBinaryProductOn.mem_Icc_of_isBinary {xL xU x z v : ℝ}
    (h : IsMcCormickBinaryProductOn xL xU x z v) (hz : IsBinary z) : x ∈ Set.Icc xL xU := by
  rw [isBinary_iff] at hz
  rw [isMcCormickBinaryProductOn_iff] at h
  rcases hz with rfl | rfl <;> exact ⟨by linarith, by linarith⟩

/-- For binary `z ∈ {0, 1}`, `IsMcCormickBinaryProductOn xL xU x z (x * z)` holds iff
`x ∈ [xL, xU]`. -/
theorem isMcCormickBinaryProductOn_mul_iff {xL xU x z : ℝ} (hz : IsBinary z) :
    IsMcCormickBinaryProductOn xL xU x z (x * z) ↔ x ∈ Set.Icc xL xU := by
  refine ⟨fun h ↦ h.mem_Icc_of_isBinary hz, fun ⟨hxL, hxU⟩ ↦
    isMcCormickBinaryProductOn_mul_self hxL hxU hz.nonneg hz.le_one⟩

/-- Exact characterization on binary `z ∈ {0, 1}`: `IsMcCormickBinaryProductOn xL xU x z v` holds
if and only if `v = x * z` and `x ∈ [xL, xU]`. -/
theorem isMcCormickBinaryProductOn_iff_of_isBinary {xL xU x z v : ℝ} (hz : IsBinary z) :
    IsMcCormickBinaryProductOn xL xU x z v ↔ v = x * z ∧ x ∈ Set.Icc xL xU := by
  refine ⟨fun h ↦ ⟨h.eq_mul hz, h.mem_Icc_of_isBinary hz⟩, ?_⟩
  rintro ⟨rfl, hx⟩
  exact (isMcCormickBinaryProductOn_mul_iff hz).mpr hx

/-- Uniqueness of `v` in `IsMcCormickBinaryProductOn` when `z` is binary. -/
theorem IsMcCormickBinaryProductOn.eq_of_isBinary {xL xU x z v₁ v₂ : ℝ}
    (h₁ : IsMcCormickBinaryProductOn xL xU x z v₁)
    (h₂ : IsMcCormickBinaryProductOn xL xU x z v₂)
    (hz : IsBinary z) : v₁ = v₂ :=
  (h₁.eq_mul hz).trans (h₂.eq_mul hz).symm

/-- For binary `z ∈ {0, 1}` and `x ∈ [xL, xU]`, there exists a unique `v` satisfying
`IsMcCormickBinaryProductOn xL xU x z v`. -/
theorem existsUnique_isMcCormickBinaryProductOn {xL xU x z : ℝ}
    (hz : IsBinary z) (hx : x ∈ Set.Icc xL xU) :
    ∃! v : ℝ, IsMcCormickBinaryProductOn xL xU x z v :=
  ⟨x * z, (isMcCormickBinaryProductOn_mul_iff hz).mpr hx, fun _ hv ↦ hv.eq_mul hz⟩

/-- Four-inequality McCormick linearization of a continuous-binary product `v = x * z` with
continuous variable `x ∈ [0, xU]` and binary variable `z ∈ {0, 1}`:
`0 ≤ v`, `v ≤ xU * z`, `v ≤ x`, and `x + xU * z - xU ≤ v`. -/
def IsMcCormickBinaryProduct (xU x z v : ℝ) : Prop :=
  0 ≤ v ∧ v ≤ xU * z ∧ v ≤ x ∧ x + xU * z - xU ≤ v

lemma isMcCormickBinaryProduct_def (xU x z v : ℝ) :
    IsMcCormickBinaryProduct xU x z v =
      (0 ≤ v ∧ v ≤ xU * z ∧ v ≤ x ∧ x + xU * z - xU ≤ v) := by rfl

@[grind =]
lemma isMcCormickBinaryProduct_iff {xU x z v : ℝ} :
    IsMcCormickBinaryProduct xU x z v ↔
      0 ≤ v ∧ v ≤ xU * z ∧ v ≤ x ∧ x + xU * z - xU ≤ v := Iff.rfl

/-- Specialization of `IsMcCormickBinaryProductOn` to `[0, xU]` coincides with
`IsMcCormickBinaryProduct`. -/
theorem isMcCormickBinaryProductOn_zero_iff (xU x z v : ℝ) :
    IsMcCormickBinaryProductOn 0 xU x z v ↔ IsMcCormickBinaryProduct xU x z v := by
  rw [isMcCormickBinaryProductOn_iff, isMcCormickBinaryProduct_iff]
  constructor <;> rintro ⟨h1, h2, h3, h4⟩ <;>
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- Nonnegativity `0 ≤ v` from `IsMcCormickBinaryProduct xU x z v`. -/
theorem IsMcCormickBinaryProduct.nonneg {xU x z v : ℝ}
    (h : IsMcCormickBinaryProduct xU x z v) : 0 ≤ v :=
  h.1

/-- Scaled binary upper bound `v ≤ xU * z` from `IsMcCormickBinaryProduct xU x z v`. -/
theorem IsMcCormickBinaryProduct.le_mul {xU x z v : ℝ}
    (h : IsMcCormickBinaryProduct xU x z v) : v ≤ xU * z :=
  h.2.1

/-- Continuous-factor upper bound `v ≤ x` from `IsMcCormickBinaryProduct xU x z v`. -/
theorem IsMcCormickBinaryProduct.le_left {xU x z v : ℝ}
    (h : IsMcCormickBinaryProduct xU x z v) : v ≤ x :=
  h.2.2.1

/-- McCormick lower envelope `x + xU * z - xU ≤ v` from `IsMcCormickBinaryProduct xU x z v`. -/
theorem IsMcCormickBinaryProduct.lower_bound {xU x z v : ℝ}
    (h : IsMcCormickBinaryProduct xU x z v) : x + xU * z - xU ≤ v :=
  h.2.2.2

/-- Increasing the upper bound `xU ≤ xU'` preserves `IsMcCormickBinaryProduct` whenever
`z ∈ [0, 1]`. -/
theorem IsMcCormickBinaryProduct.mono_upper {xU xU' x z v : ℝ}
    (h : IsMcCormickBinaryProduct xU x z v) (hz0 : 0 ≤ z) (hz1 : z ≤ 1) (hxU : xU ≤ xU') :
    IsMcCormickBinaryProduct xU' x z v :=
  (isMcCormickBinaryProductOn_zero_iff xU' x z v).mp
    (((isMcCormickBinaryProductOn_zero_iff xU x z v).mpr h).mono_bounds hz0 hz1 le_rfl hxU)

/-- On the continuous box `0 ≤ x ≤ xU` and `0 ≤ z ≤ 1`, the true product `v = x * z` satisfies
`IsMcCormickBinaryProduct xU x z (x * z)`. -/
theorem isMcCormickBinaryProduct_mul_self {xU x z : ℝ}
    (hx0 : 0 ≤ x) (hxU : x ≤ xU) (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    IsMcCormickBinaryProduct xU x z (x * z) :=
  (isMcCormickBinaryProductOn_zero_iff xU x z (x * z)).mp
    (isMcCormickBinaryProductOn_mul_self hx0 hxU hz0 hz1)

/-- Unconditional zero evaluation: if `IsMcCormickBinaryProduct xU x z v` and `z = 0`, then
`v = 0`. -/
theorem IsMcCormickBinaryProduct.eq_zero_of_zero {xU x z v : ℝ}
    (h : IsMcCormickBinaryProduct xU x z v) (hz : z = 0) : v = 0 :=
  ((isMcCormickBinaryProductOn_zero_iff xU x z v).mpr h).eq_zero_of_zero hz

/-- Unconditional unit evaluation: if `IsMcCormickBinaryProduct xU x z v` and `z = 1`, then
`v = x`. -/
theorem IsMcCormickBinaryProduct.eq_of_one {xU x z v : ℝ}
    (h : IsMcCormickBinaryProduct xU x z v) (hz : z = 1) : v = x :=
  ((isMcCormickBinaryProductOn_zero_iff xU x z v).mpr h).eq_of_one hz

/-- Unconditional binary soundness: if `IsMcCormickBinaryProduct xU x z v` and `IsBinary z`, then
`v = x * z`. -/
theorem IsMcCormickBinaryProduct.eq_mul {xU x z v : ℝ}
    (h : IsMcCormickBinaryProduct xU x z v) (hz : IsBinary z) : v = x * z :=
  ((isMcCormickBinaryProductOn_zero_iff xU x z v).mpr h).eq_mul hz

/-- Exactness of the continuous-binary McCormick system: for `0 ≤ x ≤ xU` and `IsBinary z`,
`IsMcCormickBinaryProduct xU x z v` holds if and only if `v = x * z`. -/
theorem isMcCormickBinaryProduct_iff_eq_mul {xU x z v : ℝ}
    (hx0 : 0 ≤ x) (hxU : x ≤ xU) (hz : IsBinary z) :
    IsMcCormickBinaryProduct xU x z v ↔ v = x * z :=
  ⟨fun h ↦ h.eq_mul hz, fun hv ↦ by
    rw [hv]
    exact isMcCormickBinaryProduct_mul_self hx0 hxU hz.nonneg hz.le_one⟩

/-- For any `0 ≤ x ≤ xU` and `IsBinary z`, `v = x * z` is the unique real scalar satisfying
`IsMcCormickBinaryProduct xU x z v`. -/
theorem existsUnique_isMcCormickBinaryProduct {xU x z : ℝ}
    (hx0 : 0 ≤ x) (hxU : x ≤ xU) (hz : IsBinary z) :
    ∃! v : ℝ, IsMcCormickBinaryProduct xU x z v :=
  ⟨x * z, isMcCormickBinaryProduct_mul_self hx0 hxU hz.nonneg hz.le_one,
    fun _ hv ↦ hv.eq_mul hz⟩

/-- Conditional upper-bound tightening: if `IsBinary z`, `z = 1 → x ≤ M`, and
`IsMcCormickBinaryProduct xU x z v`, then `v ≤ M * z`. -/
theorem IsMcCormickBinaryProduct.tightened_upper_of_imp {xU x z v M : ℝ}
    (hz : IsBinary z) (himp : z = 1 → x ≤ M) (h : IsMcCormickBinaryProduct xU x z v) :
    v ≤ M * z := by
  rcases (isBinary_iff z).mp hz with hz0 | hz1
  · rw [h.eq_zero_of_zero hz0, hz0, mul_zero]
  · rw [h.eq_of_one hz1, hz1, mul_one]
    exact himp hz1

/-- Strict LP-relaxation separation for conditional upper-bound tightening: for any fractional
`z ∈ (0, 1)` and `0 ≤ M < xU`, there exist `x ∈ [0, xU]` and `v` satisfying `(z = 1 → x ≤ M)` and
`IsMcCormickBinaryProduct xU x z v` yet violating the tightened bound (`M * z < v`). -/
theorem exists_fractional_gt_mul_isMcCormickBinaryProduct {xU M z : ℝ}
    (hz0 : 0 < z) (hz1 : z < 1) (hM0 : 0 ≤ M) (hMxU : M < xU) :
    ∃ x v : ℝ, 0 ≤ x ∧ x ≤ xU ∧ (z = 1 → x ≤ M) ∧
      IsMcCormickBinaryProduct xU x z v ∧ M * z < v := by
  have hxU0 : 0 ≤ xU := hM0.trans hMxU.le
  refine ⟨xU, xU * z, hxU0, le_rfl, fun hz_eq ↦ absurd hz_eq (ne_of_lt hz1),
    isMcCormickBinaryProduct_mul_self hxU0 le_rfl hz0.le hz1.le,
    mul_lt_mul_of_pos_right hMxU hz0⟩

section Aggregation

variable {ι : Type*} [Fintype ι]

/-- Summing componentwise McCormick binary products over a finite index type recovers the product
of the sum `(∑ i, x i) * z` whenever `IsBinary z`. -/
theorem sum_eq_sum_mul_of_isMcCormickBinaryProduct {γ z : ℝ} {x v : ι → ℝ}
    (hz : IsBinary z) (hmcc : ∀ i : ι, IsMcCormickBinaryProduct γ (x i) z (v i)) :
    ∑ i : ι, v i = (∑ i : ι, x i) * z := by
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ ↦ (hmcc i).eq_mul hz

/-- Finite-sum aggregation under a joint capacity bound `∑ i, x i ≤ γ`: for nonnegative `x` and
binary `z`, the sums `∑ i, x i` and `∑ i, v i` satisfy the aggregated McCormick system
`IsMcCormickBinaryProduct γ (∑ i, x i) z (∑ i, v i)`. -/
theorem isMcCormickBinaryProduct_sum {γ z : ℝ} {x v : ι → ℝ}
    (hx0 : ∀ i : ι, 0 ≤ x i) (hsum : ∑ i : ι, x i ≤ γ) (hz : IsBinary z)
    (hmcc : ∀ i : ι, IsMcCormickBinaryProduct γ (x i) z (v i)) :
    IsMcCormickBinaryProduct γ (∑ i : ι, x i) z (∑ i : ι, v i) := by
  rw [sum_eq_sum_mul_of_isMcCormickBinaryProduct hz hmcc]
  exact isMcCormickBinaryProduct_mul_self (Finset.sum_nonneg fun i _ ↦ hx0 i) hsum
    hz.nonneg hz.le_one

/-- Aggregated upper-bound tightening: under `∀ i, 0 ≤ x i`, `∑ i, x i ≤ γ`, and `IsBinary z`,
componentwise McCormick constraints `IsMcCormickBinaryProduct γ (x i) z (v i)` imply
`∑ i, v i ≤ γ * z`. -/
theorem sum_le_mul_of_isMcCormickBinaryProduct {γ z : ℝ} {x v : ι → ℝ}
    (hx0 : ∀ i : ι, 0 ≤ x i) (hsum : ∑ i : ι, x i ≤ γ) (hz : IsBinary z)
    (hmcc : ∀ i : ι, IsMcCormickBinaryProduct γ (x i) z (v i)) :
    ∑ i : ι, v i ≤ γ * z :=
  (isMcCormickBinaryProduct_sum hx0 hsum hz hmcc).le_mul

/-- Aggregated lower-bound tightening: under `∀ i, 0 ≤ x i`, `∑ i, x i ≤ γ`, and `IsBinary z`,
componentwise McCormick constraints `IsMcCormickBinaryProduct γ (x i) z (v i)` imply
`(∑ i, x i) + γ * z - γ ≤ ∑ i, v i`. -/
theorem sum_lower_bound_of_isMcCormickBinaryProduct {γ z : ℝ} {x v : ι → ℝ}
    (hx0 : ∀ i : ι, 0 ≤ x i) (hsum : ∑ i : ι, x i ≤ γ) (hz : IsBinary z)
    (hmcc : ∀ i : ι, IsMcCormickBinaryProduct γ (x i) z (v i)) :
    (∑ i : ι, x i) + γ * z - γ ≤ ∑ i : ι, v i :=
  (isMcCormickBinaryProduct_sum hx0 hsum hz hmcc).lower_bound

/-- Strict LP-relaxation separation for finite-sum aggregation: whenever `2 ≤ Fintype.card ι`,
`0 < γ`, and `0 < z < 1`, there exist `x, v : ι → ℝ` satisfying `∀ i, 0 ≤ x i`, `∑ i, x i ≤ γ`,
and `∀ i, IsMcCormickBinaryProduct γ (x i) z (v i)` while strictly violating the aggregated upper
bound (`γ * z < ∑ i, v i`). -/
theorem exists_fractional_sum_gt_mul_isMcCormickBinaryProduct {γ z : ℝ}
    (hcard : 2 ≤ Fintype.card ι) (hγ : 0 < γ) (hz0 : 0 < z) (hz1 : z < 1) :
    ∃ x v : ι → ℝ, (∀ i : ι, 0 ≤ x i) ∧ (∑ i : ι, x i ≤ γ) ∧
      (∀ i : ι, IsMcCormickBinaryProduct γ (x i) z (v i)) ∧ γ * z < ∑ i : ι, v i := by
  classical
  obtain ⟨a, b, hab⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card ι)
  let S : Finset ι := {a, b}
  have hScard : S.card = 2 := Finset.card_pair hab
  let v₀ : ℝ := min (γ * z) (γ / 2)
  refine ⟨fun i ↦ if i ∈ S then γ / 2 else 0, fun i ↦ if i ∈ S then v₀ else 0, ?_, ?_, ?_, ?_⟩
  · intro i
    dsimp only
    split_ifs <;> positivity
  · have hsum_x : (∑ i : ι, if i ∈ S then γ / 2 else 0) = γ := by
      rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, hScard, nsmul_eq_mul]
      ring
    exact hsum_x.le
  · intro i
    dsimp only
    have hγz_pos : 0 < γ * z := mul_pos hγ hz0
    have hγz_lt : γ * z < γ := by nlinarith
    split_ifs with hi
    · refine ⟨le_min hγz_pos.le (by positivity), min_le_left _ _, min_le_right _ _,
        le_min (by linarith) (by linarith)⟩
    · exact ⟨le_rfl, hγz_pos.le, le_rfl, by linarith⟩
  · have hsum_v : (∑ i : ι, if i ∈ S then v₀ else 0) = 2 * v₀ := by
      rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, hScard, nsmul_eq_mul]
      ring
    rw [hsum_v]
    rcases le_total (γ * z) (γ / 2) with hle | hle
    · have hv₀ : v₀ = γ * z := min_eq_left hle
      have hγz_pos : 0 < γ * z := mul_pos hγ hz0
      linarith
    · have hv₀ : v₀ = γ / 2 := min_eq_right hle
      have hγz_lt : γ * z < γ := by nlinarith
      linarith

end Aggregation

end McCormickBinaryProduct

/-! ### Dyadic binary expansion of `[0, 1]`, arithmetic-progression grid, and bit bounds -/

section DyadicBinaryExpansion

/-- Dyadic bit weight `2 ^ (-p)` (for `0`-based bit index `p : ℕ`), equal to `2 ^ (1 - (p + 1))`
under `1`-based bit indexing. -/
noncomputable def dyadicBitWeight (p : ℕ) : ℝ :=
  (2 : ℝ) ^ (-(p : ℤ))

lemma dyadicBitWeight_def (p : ℕ) : dyadicBitWeight p = (2 : ℝ) ^ (-(p : ℤ)) := by rfl

@[simp, grind =]
theorem dyadicBitWeight_zero : dyadicBitWeight 0 = 1 := by
  simp [dyadicBitWeight]

@[simp, grind =]
theorem dyadicBitWeight_one : dyadicBitWeight 1 = 1 / 2 := by
  norm_num [dyadicBitWeight]

/-- `dyadicBitWeight p` equals the reciprocal `((2 : ℝ) ^ p)⁻¹`. -/
theorem dyadicBitWeight_eq_inv_two_pow (p : ℕ) : dyadicBitWeight p = ((2 : ℝ) ^ p)⁻¹ := by
  rw [dyadicBitWeight_def, zpow_neg, zpow_natCast]

/-- Every dyadic bit weight `dyadicBitWeight p` is strictly positive. -/
theorem dyadicBitWeight_pos (p : ℕ) : 0 < dyadicBitWeight p := by
  rw [dyadicBitWeight_def]
  positivity

/-- Every dyadic bit weight `dyadicBitWeight p` is nonnegative. -/
theorem dyadicBitWeight_nonneg (p : ℕ) : 0 ≤ dyadicBitWeight p :=
  (dyadicBitWeight_pos p).le

/-- Every dyadic bit weight `dyadicBitWeight p` is at most `1`. -/
theorem dyadicBitWeight_le_one (p : ℕ) : dyadicBitWeight p ≤ 1 := by
  rw [dyadicBitWeight_def]
  exact zpow_le_one_of_nonpos₀ (by norm_num) (by omega)

/-- Halving recursion `dyadicBitWeight (p + 1) = dyadicBitWeight p / 2`. -/
theorem dyadicBitWeight_succ (p : ℕ) : dyadicBitWeight (p + 1) = dyadicBitWeight p / 2 := by
  rw [dyadicBitWeight_eq_inv_two_pow, dyadicBitWeight_eq_inv_two_pow, pow_succ]
  ring

/-- Equivalence with `1`-based exponentiation: `dyadicBitWeight p = 2 ^ (1 - (p + 1))`. -/
theorem dyadicBitWeight_eq_two_zpow_one_sub (p : ℕ) :
    dyadicBitWeight p = (2 : ℝ) ^ (1 - ((p + 1 : ℕ) : ℤ)) := by
  rw [dyadicBitWeight_def]
  congr 1
  push_cast
  omega

/-- Scaling `dyadicBitWeight p` by `2 ^ p` gives `1`. -/
theorem two_pow_mul_dyadicBitWeight_self (p : ℕ) : (2 : ℝ) ^ p * dyadicBitWeight p = 1 := by
  rw [dyadicBitWeight_eq_inv_two_pow, mul_inv_cancel₀ (by positivity)]

/-- Dyadic binary evaluation `∑ p : Fin n, 2 ^ (-p) * Z p` of an `n`-bit vector `Z : Fin n → ℝ`. -/
noncomputable def dyadicBinaryEval {n : ℕ} (Z : Fin n → ℝ) : ℝ :=
  ∑ p : Fin n, dyadicBitWeight p.val * Z p

lemma dyadicBinaryEval_def {n : ℕ} (Z : Fin n → ℝ) :
    dyadicBinaryEval Z = ∑ p : Fin n, dyadicBitWeight p.val * Z p := by rfl

@[simp, grind =]
theorem dyadicBinaryEval_zero (n : ℕ) : dyadicBinaryEval (0 : Fin n → ℝ) = 0 := by
  simp [dyadicBinaryEval]

/-- On `Fin 0`, `dyadicBinaryEval` vanishes identically. -/
theorem dyadicBinaryEval_empty (Z : Fin 0 → ℝ) : dyadicBinaryEval Z = 0 := by
  simp [dyadicBinaryEval]

/-- Recursive decomposition splitting off the leading bit `Z 0` of weight `1`:
`dyadicBinaryEval Z = Z 0 + (1 / 2) * dyadicBinaryEval (Z ∘ Fin.succ)`. -/
theorem dyadicBinaryEval_succ {n : ℕ} (Z : Fin (n + 1) → ℝ) :
    dyadicBinaryEval Z = Z 0 + (1 / 2 : ℝ) * dyadicBinaryEval (Z ∘ Fin.succ) := by
  rw [dyadicBinaryEval_def, Fin.sum_univ_succ, Fin.val_zero, dyadicBitWeight_zero, one_mul,
    dyadicBinaryEval_def, Finset.mul_sum]
  refine congrArg (Z 0 + ·) (Finset.sum_congr rfl fun j _ ↦ ?_)
  rw [Fin.val_succ, dyadicBitWeight_succ, Function.comp_apply]
  ring

/-- Evaluation on `Fin.cons z₀ Z` equals `z₀ + (1 / 2) * dyadicBinaryEval Z`. -/
theorem dyadicBinaryEval_cons {n : ℕ} (z₀ : ℝ) (Z : Fin n → ℝ) :
    dyadicBinaryEval (Fin.cons z₀ Z) = z₀ + (1 / 2 : ℝ) * dyadicBinaryEval Z :=
  dyadicBinaryEval_succ (Fin.cons z₀ Z)

/-- Nonnegativity of `dyadicBinaryEval Z` for componentwise nonnegative `Z`. -/
theorem dyadicBinaryEval_nonneg {n : ℕ} {Z : Fin n → ℝ} (hZ0 : ∀ p : Fin n, 0 ≤ Z p) :
    0 ≤ dyadicBinaryEval Z :=
  Finset.sum_nonneg fun p _ ↦ mul_nonneg (dyadicBitWeight_nonneg p.val) (hZ0 p)

/-- Active-bit lower bound: if `∀ q, 0 ≤ Z q` and `Z p = 1`, then
`dyadicBitWeight p.1 ≤ dyadicBinaryEval Z`. -/
theorem dyadicBitWeight_le_dyadicBinaryEval_of_eq_one {n : ℕ} {Z : Fin n → ℝ} {p : Fin n}
    (hZ0 : ∀ q : Fin n, 0 ≤ Z q) (hp : Z p = 1) :
    dyadicBitWeight p.val ≤ dyadicBinaryEval Z := by
  rw [dyadicBinaryEval_def]
  calc dyadicBitWeight p.val
      = dyadicBitWeight p.val * Z p := by rw [hp, mul_one]
    _ ≤ ∑ q : Fin n, dyadicBitWeight q.val * Z q :=
        Finset.single_le_sum (fun q _ ↦ mul_nonneg (dyadicBitWeight_nonneg q.val) (hZ0 q))
          (Finset.mem_univ p)

/-- Top-bit forcing: if `0 < n`, `∀ q, 0 ≤ Z q`, `dyadicBinaryEval Z ≤ 1`, and the leading bit
`Z ⟨0, hn⟩ = 1`, then `dyadicBinaryEval Z = 1` and all lower-order bits `Z q` (`q ≠ ⟨0, hn⟩`)
vanish. -/
theorem dyadicBinaryEval_eq_one_of_zero_eq_one {n : ℕ} {Z : Fin n → ℝ} (hn : 0 < n)
    (hZ0 : ∀ q : Fin n, 0 ≤ Z q) (hle1 : dyadicBinaryEval Z ≤ 1) (htop : Z ⟨0, hn⟩ = 1) :
    dyadicBinaryEval Z = 1 ∧ ∀ q : Fin n, q ≠ ⟨0, hn⟩ → Z q = 0 := by
  let p₀ : Fin n := ⟨0, hn⟩
  have hsplit : dyadicBinaryEval Z =
      1 + ∑ q ∈ Finset.univ.erase p₀, dyadicBitWeight q.val * Z q := by
    rw [dyadicBinaryEval_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ p₀)]
    have hp₀ : dyadicBitWeight p₀.val * Z p₀ = 1 := by
      change dyadicBitWeight 0 * Z ⟨0, hn⟩ = 1
      rw [dyadicBitWeight_zero, htop, one_mul]
    rw [hp₀]
  have hrest_nonneg : 0 ≤ ∑ q ∈ Finset.univ.erase p₀, dyadicBitWeight q.val * Z q :=
    Finset.sum_nonneg fun q _ ↦ mul_nonneg (dyadicBitWeight_nonneg q.val) (hZ0 q)
  have heval : dyadicBinaryEval Z = 1 := by linarith
  have hrest_zero : ∑ q ∈ Finset.univ.erase p₀, dyadicBitWeight q.val * Z q = 0 := by linarith
  refine ⟨heval, fun q hq ↦ ?_⟩
  have hmul_zero : dyadicBitWeight q.val * Z q = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun r _ ↦
      mul_nonneg (dyadicBitWeight_nonneg r.val) (hZ0 r)).mp hrest_zero q
      (Finset.mem_erase.mpr ⟨hq, Finset.mem_univ q⟩)
  exact (mul_eq_zero.mp hmul_zero).resolve_left (dyadicBitWeight_pos q.val).ne'

private lemma half_mul_two_zpow_one_sub (m : ℕ) :
    (1 / 2 : ℝ) * (2 : ℝ) ^ (1 - (m : ℤ)) = (2 : ℝ) ^ (1 - ((m + 1 : ℕ) : ℤ)) := by
  have hexp : (1 - ((m + 1 : ℕ) : ℤ)) = (1 - (m : ℤ)) - 1 := by push_cast; omega
  rw [hexp, zpow_sub_one₀ (by norm_num : (2 : ℝ) ≠ 0), inv_eq_one_div]
  ring

private lemma two_pow_mul_two_zpow_one_sub_succ (m : ℕ) :
    (2 : ℝ) ^ m * (2 : ℝ) ^ (1 - ((m + 1 : ℕ) : ℤ)) = 1 := by
  have hexp : (1 - ((m + 1 : ℕ) : ℤ)) = -(m : ℤ) := by push_cast; omega
  rw [hexp, ← zpow_natCast (2 : ℝ) m, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
    add_neg_cancel, zpow_zero]

private lemma isBinaryVec_cons_iff {m : ℕ} {z₀ : ℝ} {Z : Fin m → ℝ} :
    IsBinaryVec (Fin.cons z₀ Z) ↔ IsBinary z₀ ∧ IsBinaryVec Z := by
  rw [isBinaryVec_iff, Fin.forall_fin_succ, Fin.cons_zero]
  refine and_congr_right' ⟨fun h j ↦ by simpa [Fin.cons_succ] using h j,
    fun h j ↦ by simpa [Fin.cons_succ] using h j⟩

/-- Every binary vector `Z : Fin m → ℝ` evaluates to `(k : ℝ) * 2 ^ (1 - m)` for some natural
number `k < 2 ^ m`. -/
theorem exists_lt_two_pow_dyadicBinaryEval :
    ∀ {m : ℕ} {Z : Fin m → ℝ}, IsBinaryVec Z →
      ∃ k : ℕ, k < 2 ^ m ∧ dyadicBinaryEval Z = (k : ℝ) * (2 : ℝ) ^ (1 - (m : ℤ))
  | 0, Z, _ => ⟨0, by norm_num, by simp [dyadicBinaryEval_empty]⟩
  | m + 1, Z, hZ => by
    have htail : IsBinaryVec (Z ∘ Fin.succ) := isBinaryVec_comp Fin.succ hZ
    obtain ⟨k', hk', heq⟩ := exists_lt_two_pow_dyadicBinaryEval htail
    rw [dyadicBinaryEval_succ, heq]
    have hstep := half_mul_two_zpow_one_sub m
    rcases (isBinary_iff (Z 0)).mp (isBinaryVec_iff.mp hZ 0) with hz0 | hz1
    · refine ⟨k', lt_trans hk' (Nat.pow_lt_pow_right (by norm_num : 1 < 2) (Nat.lt_succ_self m)),
        ?_⟩
      rw [hz0, zero_add, ← mul_left_comm, hstep]
    · refine ⟨2 ^ m + k', by rw [pow_succ]; omega, ?_⟩
      have hone := two_pow_mul_two_zpow_one_sub_succ m
      rw [hz1, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, add_mul, hone, ← mul_left_comm, hstep]

/-- Bijective base-2 representation on `{0, 1}^m`: for every `m : ℕ` and `k < 2 ^ m`, there is a
unique binary vector `Z : Fin m → ℝ` such that `(k : ℝ) * 2 ^ (1 - m) = dyadicBinaryEval Z`. -/
theorem existsUnique_isBinaryVec_dyadicBinaryEval_of_lt_two_pow :
    ∀ {m k : ℕ}, k < 2 ^ m →
      ∃! Z : Fin m → ℝ, IsBinaryVec Z ∧ (k : ℝ) * (2 : ℝ) ^ (1 - (m : ℤ)) = dyadicBinaryEval Z
  | 0, k, hk => by
    obtain rfl : k = 0 := by simpa using hk
    refine ⟨0, ⟨isBinaryVec_zero, by simp [dyadicBinaryEval_empty]⟩, fun Z _ ↦ ?_⟩
    ext i
    exact i.elim0
  | m + 1, k, hk => by
    have hstep := half_mul_two_zpow_one_sub m
    have hone := two_pow_mul_two_zpow_one_sub_succ m
    have hpos_step : 0 < (2 : ℝ) ^ (1 - ((m + 1 : ℕ) : ℤ)) := by positivity
    by_cases hlt : k < 2 ^ m
    · obtain ⟨Zt, ⟨hZt_bin, hZt_eq⟩, hZt_uniq⟩ :=
        existsUnique_isBinaryVec_dyadicBinaryEval_of_lt_two_pow (m := m) hlt
      refine ⟨Fin.cons 0 Zt, ⟨isBinaryVec_cons_iff.mpr ⟨isBinary_zero, hZt_bin⟩, ?_⟩, ?_⟩
      · rw [dyadicBinaryEval_cons, zero_add, ← hZt_eq, ← mul_left_comm, hstep]
      · rintro Z' ⟨hZ'_bin, hZ'_eq⟩
        have htail_bin : IsBinaryVec (Z' ∘ Fin.succ) := isBinaryVec_comp Fin.succ hZ'_bin
        have hZ'0 : Z' 0 = 0 := by
          rcases (isBinary_iff (Z' 0)).mp (isBinaryVec_iff.mp hZ'_bin 0) with h0 | h1
          · exact h0
          · exfalso
            have hge1 : 1 ≤ dyadicBinaryEval Z' := by
              rw [dyadicBinaryEval_succ, h1]
              have hnn := dyadicBinaryEval_nonneg fun j ↦ (isBinaryVec_iff.mp htail_bin j).nonneg
              linarith
            have hlt_cast : (k : ℝ) < (2 : ℝ) ^ m := by exact_mod_cast hlt
            have hlt1 : (k : ℝ) * (2 : ℝ) ^ (1 - ((m + 1 : ℕ) : ℤ)) < 1 := by
              rw [← hone]
              exact mul_lt_mul_of_pos_right hlt_cast hpos_step
            linarith
        have htail_eq : (k : ℝ) * (2 : ℝ) ^ (1 - (m : ℤ)) = dyadicBinaryEval (Z' ∘ Fin.succ) := by
          rw [dyadicBinaryEval_succ, hZ'0, zero_add] at hZ'_eq
          have hmul : (1 / 2 : ℝ) * ((k : ℝ) * (2 : ℝ) ^ (1 - (m : ℤ))) =
              (1 / 2 : ℝ) * dyadicBinaryEval (Z' ∘ Fin.succ) := by
            calc (1 / 2 : ℝ) * ((k : ℝ) * (2 : ℝ) ^ (1 - (m : ℤ)))
                = (k : ℝ) * ((1 / 2 : ℝ) * (2 : ℝ) ^ (1 - (m : ℤ))) := by ring
              _ = (k : ℝ) * (2 : ℝ) ^ (1 - ((m + 1 : ℕ) : ℤ)) := by rw [hstep]
              _ = (1 / 2 : ℝ) * dyadicBinaryEval (Z' ∘ Fin.succ) := hZ'_eq
          linarith
        have htail_Z' : Z' ∘ Fin.succ = Zt := hZt_uniq (Z' ∘ Fin.succ) ⟨htail_bin, htail_eq⟩
        calc Z' = Fin.cons (Z' 0) (Z' ∘ Fin.succ) := (Fin.cons_self_tail Z').symm
          _ = Fin.cons 0 Zt := by rw [hZ'0, htail_Z']
    · have hge : 2 ^ m ≤ k := Nat.le_of_not_lt hlt
      have hk_sub : k - 2 ^ m < 2 ^ m := by
        rw [pow_succ] at hk
        omega
      obtain ⟨Zt, ⟨hZt_bin, hZt_eq⟩, hZt_uniq⟩ :=
        existsUnique_isBinaryVec_dyadicBinaryEval_of_lt_two_pow (m := m) hk_sub
      have hk_split : (k : ℝ) = (2 : ℝ) ^ m + ((k - 2 ^ m : ℕ) : ℝ) := by
        have hnat : k = 2 ^ m + (k - 2 ^ m) := (Nat.add_sub_of_le hge).symm
        exact_mod_cast hnat
      refine ⟨Fin.cons 1 Zt, ⟨isBinaryVec_cons_iff.mpr ⟨isBinary_one, hZt_bin⟩, ?_⟩, ?_⟩
      · rw [dyadicBinaryEval_cons, ← hZt_eq, hk_split, add_mul, hone, ← mul_left_comm, hstep]
      · rintro Z' ⟨hZ'_bin, hZ'_eq⟩
        have htail_bin : IsBinaryVec (Z' ∘ Fin.succ) := isBinaryVec_comp Fin.succ hZ'_bin
        have hZ'0 : Z' 0 = 1 := by
          rcases (isBinary_iff (Z' 0)).mp (isBinaryVec_iff.mp hZ'_bin 0) with h0 | h1
          · exfalso
            obtain ⟨k'', hk'', hk''_eq⟩ := exists_lt_two_pow_dyadicBinaryEval htail_bin
            have hk''_cast : (k'' : ℝ) < (2 : ℝ) ^ m := by exact_mod_cast hk''
            have heval_lt : dyadicBinaryEval Z' < 1 := by
              rw [dyadicBinaryEval_succ, h0, zero_add, hk''_eq, ← mul_left_comm, hstep, ← hone]
              exact mul_lt_mul_of_pos_right hk''_cast hpos_step
            have hge_cast : (2 : ℝ) ^ m ≤ (k : ℝ) := by exact_mod_cast hge
            have hge1 : 1 ≤ (k : ℝ) * (2 : ℝ) ^ (1 - ((m + 1 : ℕ) : ℤ)) := by
              rw [← hone]
              exact mul_le_mul_of_nonneg_right hge_cast hpos_step.le
            linarith
          · exact h1
        have htail_eq :
            ((k - 2 ^ m : ℕ) : ℝ) * (2 : ℝ) ^ (1 - (m : ℤ)) =
              dyadicBinaryEval (Z' ∘ Fin.succ) := by
          rw [dyadicBinaryEval_succ, hZ'0, hk_split, add_mul, hone] at hZ'_eq
          have hmul : (1 / 2 : ℝ) * (((k - 2 ^ m : ℕ) : ℝ) * (2 : ℝ) ^ (1 - (m : ℤ))) =
              (1 / 2 : ℝ) * dyadicBinaryEval (Z' ∘ Fin.succ) := by
            calc (1 / 2 : ℝ) * (((k - 2 ^ m : ℕ) : ℝ) * (2 : ℝ) ^ (1 - (m : ℤ)))
                = ((k - 2 ^ m : ℕ) : ℝ) * ((1 / 2 : ℝ) * (2 : ℝ) ^ (1 - (m : ℤ))) := by ring
              _ = ((k - 2 ^ m : ℕ) : ℝ) * (2 : ℝ) ^ (1 - ((m + 1 : ℕ) : ℤ)) := by rw [hstep]
              _ = (1 / 2 : ℝ) * dyadicBinaryEval (Z' ∘ Fin.succ) := by linarith
          linarith
        have htail_Z' : Z' ∘ Fin.succ = Zt := hZt_uniq (Z' ∘ Fin.succ) ⟨htail_bin, htail_eq⟩
        calc Z' = Fin.cons (Z' 0) (Z' ∘ Fin.succ) := (Fin.cons_self_tail Z').symm
          _ = Fin.cons 1 Zt := by rw [hZ'0, htail_Z']

/-- Tail upper bound when the leading bit vanishes: if `0 < n`, `IsBinaryVec Z`, and
`Z ⟨0, hn⟩ = 0`, then `dyadicBinaryEval Z ≤ 1 - 2 ^ (1 - n)`. -/
theorem dyadicBinaryEval_le_one_sub_of_zero_eq_zero {n : ℕ} {Z : Fin n → ℝ} (hn : 0 < n)
    (hZ : IsBinaryVec Z) (hz0 : Z ⟨0, hn⟩ = 0) :
    dyadicBinaryEval Z ≤ 1 - (2 : ℝ) ^ (1 - (n : ℤ)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, (Nat.sub_add_cancel hn).symm⟩
  have htail : IsBinaryVec (Z ∘ Fin.succ) := isBinaryVec_comp Fin.succ hZ
  obtain ⟨k', hk', heq⟩ := exists_lt_two_pow_dyadicBinaryEval htail
  have hk'_le : (k' : ℝ) ≤ (2 : ℝ) ^ m - 1 := by
    have hk'_nat : k' + 1 ≤ 2 ^ m := hk'
    have hcast : (k' : ℝ) + 1 ≤ (2 : ℝ) ^ m := by exact_mod_cast hk'_nat
    linarith
  have hstep := half_mul_two_zpow_one_sub m
  have hone := two_pow_mul_two_zpow_one_sub_succ m
  have hZ0 : Z 0 = 0 := hz0
  rw [dyadicBinaryEval_succ, hZ0, zero_add, heq, ← mul_left_comm, hstep]
  calc (k' : ℝ) * (2 : ℝ) ^ (1 - ((m + 1 : ℕ) : ℤ))
      ≤ ((2 : ℝ) ^ m - 1) * (2 : ℝ) ^ (1 - ((m + 1 : ℕ) : ℤ)) :=
        mul_le_mul_of_nonneg_right hk'_le (by positivity)
    _ = 1 - (2 : ℝ) ^ (1 - ((m + 1 : ℕ) : ℤ)) := by rw [sub_mul, hone, one_mul]

/-- Strict tail bound: if `0 < n`, `IsBinaryVec Z`, and `Z ⟨0, hn⟩ = 0`, then
`dyadicBinaryEval Z < 1`. -/
theorem dyadicBinaryEval_lt_one_of_zero_eq_zero {n : ℕ} {Z : Fin n → ℝ} (hn : 0 < n)
    (hZ : IsBinaryVec Z) (hz0 : Z ⟨0, hn⟩ = 0) :
    dyadicBinaryEval Z < 1 := by
  have hle := dyadicBinaryEval_le_one_sub_of_zero_eq_zero hn hZ hz0
  have hpos : 0 < (2 : ℝ) ^ (1 - (n : ℤ)) := by positivity
  linarith

/-- Uniform dyadic arithmetic-progression grid
`{k * 2 ^ (1 - n) | k ∈ {0, ..., 2 ^ (n - 1)}} ⊆ ℝ`. For `1 ≤ n`, this discretizes `[0, 1]` into
`2 ^ (n - 1) + 1` equally spaced levels of step size `2 ^ (1 - n)`. -/
noncomputable def dyadicGrid (n : ℕ) : Finset ℝ :=
  (Finset.range (2 ^ (n - 1) + 1)).image (fun k : ℕ ↦ (k : ℝ) * (2 : ℝ) ^ (1 - (n : ℤ)))

lemma dyadicGrid_def (n : ℕ) :
    dyadicGrid n =
      (Finset.range (2 ^ (n - 1) + 1)).image (fun k : ℕ ↦ (k : ℝ) * (2 : ℝ) ^ (1 - (n : ℤ))) := by
  rfl

@[grind =]
theorem mem_dyadicGrid_iff {n : ℕ} {r : ℝ} :
    r ∈ dyadicGrid n ↔ ∃ k : ℕ, k ≤ 2 ^ (n - 1) ∧ r = (k : ℝ) * (2 : ℝ) ^ (1 - (n : ℤ)) := by
  rw [dyadicGrid_def, Finset.mem_image]
  constructor
  · rintro ⟨k, hk, rfl⟩
    exact ⟨k, Nat.lt_succ_iff.mp (Finset.mem_range.mp hk), rfl⟩
  · rintro ⟨k, hk, rfl⟩
    exact ⟨k, Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hk), rfl⟩

/-- `0` belongs to `dyadicGrid n` for every `n : ℕ`. -/
theorem zero_mem_dyadicGrid (n : ℕ) : (0 : ℝ) ∈ dyadicGrid n :=
  mem_dyadicGrid_iff.mpr ⟨0, Nat.zero_le _, by simp⟩

/-- For `1 ≤ n`, `1` belongs to `dyadicGrid n`. -/
theorem one_mem_dyadicGrid {n : ℕ} (hn : 1 ≤ n) : (1 : ℝ) ∈ dyadicGrid n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, (Nat.sub_add_cancel hn).symm⟩
  refine mem_dyadicGrid_iff.mpr ⟨2 ^ m, le_rfl, ?_⟩
  rw [Nat.cast_pow, Nat.cast_ofNat]
  exact (two_pow_mul_two_zpow_one_sub_succ m).symm

/-- Every element of `dyadicGrid n` is nonnegative. -/
theorem dyadicGrid_nonneg {n : ℕ} {r : ℝ} (hr : r ∈ dyadicGrid n) : 0 ≤ r := by
  obtain ⟨k, _, rfl⟩ := mem_dyadicGrid_iff.mp hr
  positivity

/-- For `1 ≤ n`, every element of `dyadicGrid n` is at most `1`. -/
theorem dyadicGrid_le_one {n : ℕ} {r : ℝ} (hn : 1 ≤ n) (hr : r ∈ dyadicGrid n) : r ≤ 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, (Nat.sub_add_cancel hn).symm⟩
  obtain ⟨k, hk, rfl⟩ := mem_dyadicGrid_iff.mp hr
  rw [Nat.add_sub_cancel] at hk
  have hk_cast : (k : ℝ) ≤ (2 : ℝ) ^ m := by exact_mod_cast hk
  calc (k : ℝ) * (2 : ℝ) ^ (1 - ((m + 1 : ℕ) : ℤ))
      ≤ (2 : ℝ) ^ m * (2 : ℝ) ^ (1 - ((m + 1 : ℕ) : ℤ)) :=
        mul_le_mul_of_nonneg_right hk_cast (by positivity)
    _ = 1 := two_pow_mul_two_zpow_one_sub_succ m

/-- Exact cardinality of `dyadicGrid n`: `(dyadicGrid n).card = 2 ^ (n - 1) + 1`. -/
theorem card_dyadicGrid (n : ℕ) : (dyadicGrid n).card = 2 ^ (n - 1) + 1 := by
  rw [dyadicGrid_def, Finset.card_image_of_injective, Finset.card_range]
  intro a b hab
  have hpos : (2 : ℝ) ^ (1 - (n : ℤ)) ≠ 0 := by positivity
  exact Nat.cast_injective (mul_right_cancel₀ hpos hab)

/-- For `1 ≤ n`, if `IsBinaryVec Z` and `dyadicBinaryEval Z ≤ 1`, then
`dyadicBinaryEval Z ∈ dyadicGrid n`. -/
theorem dyadicBinaryEval_mem_dyadicGrid {n : ℕ} {Z : Fin n → ℝ} (hn : 1 ≤ n)
    (hZ : IsBinaryVec Z) (hle1 : dyadicBinaryEval Z ≤ 1) :
    dyadicBinaryEval Z ∈ dyadicGrid n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, (Nat.sub_add_cancel hn).symm⟩
  obtain ⟨k, _, heq⟩ := exists_lt_two_pow_dyadicBinaryEval hZ
  have hpos : 0 < (2 : ℝ) ^ (1 - ((m + 1 : ℕ) : ℤ)) := by positivity
  have hone := two_pow_mul_two_zpow_one_sub_succ m
  have hk_le : k ≤ 2 ^ m := by
    have hmul_le : (k : ℝ) * (2 : ℝ) ^ (1 - ((m + 1 : ℕ) : ℤ)) ≤
        (2 : ℝ) ^ m * (2 : ℝ) ^ (1 - ((m + 1 : ℕ) : ℤ)) := by
      rw [← heq, hone]
      exact hle1
    have hcast : (k : ℝ) ≤ (2 : ℝ) ^ m := le_of_mul_le_mul_right hmul_le hpos
    exact_mod_cast hcast
  exact mem_dyadicGrid_iff.mpr ⟨k, by simpa using hk_le, heq⟩

/-- If `1 ≤ n`, `y ∈ dyadicGrid n`, and `y = dyadicBinaryEval Z`, then `dyadicBinaryEval Z ≤ 1`
holds automatically. -/
theorem dyadicBinaryEval_le_one_of_mem_dyadicGrid {n : ℕ} {y : ℝ} {Z : Fin n → ℝ} (hn : 1 ≤ n)
    (hy : y ∈ dyadicGrid n) (heq : y = dyadicBinaryEval Z) :
    dyadicBinaryEval Z ≤ 1 :=
  heq ▸ dyadicGrid_le_one hn hy

/-- Unconditional binary uniqueness on `dyadicGrid n`: for `1 ≤ n` and `y ∈ dyadicGrid n`, there
exists a unique binary vector `Z : Fin n → ℝ` (across all of `{0, 1}^n`) satisfying
`y = dyadicBinaryEval Z`. -/
theorem existsUnique_isBinaryVec_dyadicBinaryEval {n : ℕ} {y : ℝ} (hn : 1 ≤ n)
    (hy : y ∈ dyadicGrid n) :
    ∃! Z : Fin n → ℝ, IsBinaryVec Z ∧ y = dyadicBinaryEval Z := by
  obtain ⟨k, hk, rfl⟩ := mem_dyadicGrid_iff.mp hy
  have hk_lt : k < 2 ^ n :=
    lt_of_le_of_lt hk (Nat.pow_lt_pow_right (by norm_num : 1 < 2) (by omega : n - 1 < n))
  exact existsUnique_isBinaryVec_dyadicBinaryEval_of_lt_two_pow hk_lt

/-- Constrained binary uniqueness on `dyadicGrid n`: for `1 ≤ n` and `y ∈ dyadicGrid n`, there
exists a unique `Z : Fin n → ℝ` satisfying `IsBinaryVec Z`, `dyadicBinaryEval Z ≤ 1`, and
`y = dyadicBinaryEval Z`. -/
theorem existsUnique_isBinaryVec_le_one_dyadicBinaryEval {n : ℕ} {y : ℝ} (hn : 1 ≤ n)
    (hy : y ∈ dyadicGrid n) :
    ∃! Z : Fin n → ℝ, IsBinaryVec Z ∧ dyadicBinaryEval Z ≤ 1 ∧ y = dyadicBinaryEval Z := by
  obtain ⟨Z, ⟨hZ, hZeq⟩, hZuniq⟩ := existsUnique_isBinaryVec_dyadicBinaryEval hn hy
  refine ⟨Z, ⟨hZ, dyadicBinaryEval_le_one_of_mem_dyadicGrid hn hy hZeq, hZeq⟩,
    fun Z' ⟨hZ', _, hZ'eq⟩ ↦ hZuniq Z' ⟨hZ', hZ'eq⟩⟩

/-- Exact binary-expansion characterization of `dyadicGrid n` (`1 ≤ n`): `y ∈ dyadicGrid n` if and
only if `y = dyadicBinaryEval Z` for some `Z : Fin n → ℝ` with `IsBinaryVec Z` and
`dyadicBinaryEval Z ≤ 1`. -/
theorem mem_dyadicGrid_iff_exists_dyadicBinaryEval {n : ℕ} {y : ℝ} (hn : 1 ≤ n) :
    y ∈ dyadicGrid n ↔
      ∃ Z : Fin n → ℝ, IsBinaryVec Z ∧ dyadicBinaryEval Z ≤ 1 ∧ y = dyadicBinaryEval Z := by
  constructor
  · intro hy
    exact (existsUnique_isBinaryVec_le_one_dyadicBinaryEval hn hy).exists
  · rintro ⟨Z, hZ, hle1, rfl⟩
    exact dyadicBinaryEval_mem_dyadicGrid hn hZ hle1

/-- Exact bilinear product reconstruction via dyadic McCormick auxiliaries: if `IsBinaryVec Z` and
`IsMcCormickBinaryProduct xU x (Z p) (v p)` holds for every bit `p : Fin n`, then
`∑ p, dyadicBitWeight p.1 * v p = x * dyadicBinaryEval Z`. -/
theorem dyadicBinaryEval_mul_eq_sum {n : ℕ} {xU x : ℝ} {Z v : Fin n → ℝ}
    (hZ : IsBinaryVec Z) (hmcc : ∀ p : Fin n, IsMcCormickBinaryProduct xU x (Z p) (v p)) :
    ∑ p : Fin n, dyadicBitWeight p.val * v p = x * dyadicBinaryEval Z := by
  rw [dyadicBinaryEval_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [(hmcc p).eq_mul (isBinaryVec_iff.mp hZ p)]
  ring

/-- Conditional `p`-dependent upper bound on `x`: if `0 ≤ x`, `∀ q, 0 ≤ Z q`,
`x * dyadicBinaryEval Z ≤ υ`, and bit `Z p = 1`, then `x ≤ 2 ^ p.1 * υ`. -/
theorem le_two_pow_mul_of_mul_le_of_eq_one {n : ℕ} {x υ : ℝ} {Z : Fin n → ℝ} {p : Fin n}
    (hx0 : 0 ≤ x) (hZ0 : ∀ q : Fin n, 0 ≤ Z q) (hprod : x * dyadicBinaryEval Z ≤ υ)
    (hp : Z p = 1) :
    x ≤ (2 : ℝ) ^ p.val * υ := by
  have hbit : dyadicBitWeight p.val ≤ dyadicBinaryEval Z :=
    dyadicBitWeight_le_dyadicBinaryEval_of_eq_one hZ0 hp
  have hmul : x * dyadicBitWeight p.val ≤ υ :=
    (mul_le_mul_of_nonneg_left hbit hx0).trans hprod
  calc x = x * ((2 : ℝ) ^ p.val * dyadicBitWeight p.val) := by
          rw [two_pow_mul_dyadicBitWeight_self, mul_one]
    _ = (2 : ℝ) ^ p.val * (x * dyadicBitWeight p.val) := by ring
    _ ≤ (2 : ℝ) ^ p.val * υ := mul_le_mul_of_nonneg_left hmul (by positivity)

/-- `p`-dependent McCormick upper-bound tightening: if `0 ≤ x`, `IsBinaryVec Z`,
`x * dyadicBinaryEval Z ≤ υ`, and `IsMcCormickBinaryProduct γ x (Z p) v`, then
`v ≤ 2 ^ p.1 * υ * Z p`. -/
theorem mccormick_le_two_pow_mul {n : ℕ} {γ x υ v : ℝ} {Z : Fin n → ℝ} {p : Fin n}
    (hx0 : 0 ≤ x) (hZ : IsBinaryVec Z) (hprod : x * dyadicBinaryEval Z ≤ υ)
    (hmcc : IsMcCormickBinaryProduct γ x (Z p) v) :
    v ≤ (2 : ℝ) ^ p.val * υ * Z p :=
  hmcc.tightened_upper_of_imp (isBinaryVec_iff.mp hZ p) fun hp1 ↦
    le_two_pow_mul_of_mul_le_of_eq_one hx0 (fun q ↦ (isBinaryVec_iff.mp hZ q).nonneg) hprod hp1

/-- Base-2 logarithmic tightness threshold: for `0 < υ` and `0 < γ`, the `p`-dependent bound
coefficient `2 ^ p * υ` is strictly tighter than `γ` if and only if
`(p + 1 : ℝ) < 1 + Real.logb 2 (γ / υ)`. -/
theorem two_pow_mul_lt_iff_lt_logb {υ γ : ℝ} (hυ : 0 < υ) (hγ : 0 < γ) (p : ℕ) :
    (2 : ℝ) ^ p * υ < γ ↔ ((p + 1 : ℕ) : ℝ) < 1 + Real.logb 2 (γ / υ) := by
  rw [← lt_div_iff₀ hυ, ← Real.rpow_natCast 2 p,
    ← Real.lt_logb_iff_rpow_lt (by norm_num : (1 : ℝ) < 2) (div_pos hγ hυ)]
  push_cast
  constructor <;> intro h <;> linarith

end DyadicBinaryExpansion

/-! ### SOS1 finite-grid representations and reciprocal bound tightening -/

section SOS1GridRep

variable {μ : Type*} [Fintype μ]

/-- Special ordered set of type 1 (SOS1) representation of a scalar `y : ℝ` over a finite grid
`ψ : μ → ℝ` via binary selector weights `Z' : μ → ℝ`:
`IsBinaryVec Z'`, `∑ m, Z' m = 1`, and `y = ∑ m, ψ m * Z' m`. -/
def IsSOS1GridRep (ψ : μ → ℝ) (Z' : μ → ℝ) (y : ℝ) : Prop :=
  IsBinaryVec Z' ∧ (∑ m : μ, Z' m = 1) ∧ y = ∑ m : μ, ψ m * Z' m

lemma isSOS1GridRep_def (ψ : μ → ℝ) (Z' : μ → ℝ) (y : ℝ) :
    IsSOS1GridRep ψ Z' y =
      (IsBinaryVec Z' ∧ (∑ m : μ, Z' m = 1) ∧ y = ∑ m : μ, ψ m * Z' m) := by rfl

@[grind =]
lemma isSOS1GridRep_iff {ψ : μ → ℝ} {Z' : μ → ℝ} {y : ℝ} :
    IsSOS1GridRep ψ Z' y ↔
      IsBinaryVec Z' ∧ (∑ m : μ, Z' m = 1) ∧ y = ∑ m : μ, ψ m * Z' m := Iff.rfl

/-- Extract `IsBinaryVec Z'` from `IsSOS1GridRep ψ Z' y`. -/
theorem IsSOS1GridRep.isBinaryVec {ψ Z' : μ → ℝ} {y : ℝ} (h : IsSOS1GridRep ψ Z' y) :
    IsBinaryVec Z' :=
  h.1

/-- Extract `∑ m, Z' m = 1` from `IsSOS1GridRep ψ Z' y`. -/
theorem IsSOS1GridRep.sum_eq_one {ψ Z' : μ → ℝ} {y : ℝ} (h : IsSOS1GridRep ψ Z' y) :
    ∑ m : μ, Z' m = 1 :=
  h.2.1

/-- Extract `y = ∑ m, ψ m * Z' m` from `IsSOS1GridRep ψ Z' y`. -/
theorem IsSOS1GridRep.eq_sum {ψ Z' : μ → ℝ} {y : ℝ} (h : IsSOS1GridRep ψ Z' y) :
    y = ∑ m : μ, ψ m * Z' m :=
  h.2.2

/-- Canonical indicator construction: for any grid `ψ : μ → ℝ` and index `m₀ : μ`, the Kronecker
selector `fun m ↦ if m = m₀ then 1 else 0` satisfies `IsSOS1GridRep ψ · (ψ m₀)`. -/
theorem isSOS1GridRep_ite [DecidableEq μ] (ψ : μ → ℝ) (m₀ : μ) :
    IsSOS1GridRep ψ (fun m ↦ if m = m₀ then (1 : ℝ) else 0) (ψ m₀) := by
  refine ⟨isBinaryVec_iff.mpr fun m ↦ isBinary_ite (m = m₀), ?_, ?_⟩
  · simp
  · simp [mul_ite]

/-- If `IsSOS1GridRep ψ Z' y` and `Z' m = 1`, then `Z' m' = 0` for all `m' ≠ m` and `y = ψ m`. -/
theorem IsSOS1GridRep.eq_zero_and_eq_of_eq_one {ψ Z' : μ → ℝ} {y : ℝ} {m : μ}
    (h : IsSOS1GridRep ψ Z' y) (hm : Z' m = 1) :
    (∀ m' : μ, m' ≠ m → Z' m' = 0) ∧ y = ψ m := by
  classical
  have hZ_nn : ∀ m' : μ, 0 ≤ Z' m' := fun m' ↦ (isBinaryVec_iff.mp h.isBinaryVec m').nonneg
  have hsplit : ∑ m' : μ, Z' m' = 1 + ∑ m' ∈ Finset.univ.erase m, Z' m' := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ m), hm]
  have hrest_zero : ∑ m' ∈ Finset.univ.erase m, Z' m' = 0 := by linarith [h.sum_eq_one]
  have hzero : ∀ m' : μ, m' ≠ m → Z' m' = 0 := fun m' hm' ↦
    (Finset.sum_eq_zero_iff_of_nonneg fun r _ ↦ hZ_nn r).mp hrest_zero m'
      (Finset.mem_erase.mpr ⟨hm', Finset.mem_univ m'⟩)
  refine ⟨hzero, ?_⟩
  rw [h.eq_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ m), hm, mul_one]
  have hy_rest : ∑ m' ∈ Finset.univ.erase m, ψ m' * Z' m' = 0 :=
    Finset.sum_eq_zero fun m' hm' ↦ by
      rw [hzero m' (Finset.mem_erase.mp hm').1, mul_zero]
  linarith

/-- Standard basis decomposition of an SOS1 grid representation: `IsSOS1GridRep ψ Z' y` implies the
existence of an active index `m : μ` with `Z' m = 1`, `Z' m' = 0` for `m' ≠ m`, and `y = ψ m`. -/
theorem IsSOS1GridRep.exists_eq_one {ψ Z' : μ → ℝ} {y : ℝ} (h : IsSOS1GridRep ψ Z' y) :
    ∃ m : μ, Z' m = 1 ∧ (∀ m' : μ, m' ≠ m → Z' m' = 0) ∧ y = ψ m := by
  have hex : ∃ m : μ, Z' m ≠ 0 := by
    by_contra h_all
    push Not at h_all
    have hsum0 : ∑ m : μ, Z' m = 0 := Finset.sum_eq_zero fun m _ ↦ h_all m
    linarith [h.sum_eq_one]
  obtain ⟨m, hm_ne⟩ := hex
  have hm1 : Z' m = 1 := (isBinaryVec_iff.mp h.isBinaryVec m).eq_one_of_ne_zero hm_ne
  obtain ⟨hzero, hy⟩ := h.eq_zero_and_eq_of_eq_one hm1
  exact ⟨m, hm1, hzero, hy⟩

/-- Exact image characterization: `y` admits an SOS1 representation `IsSOS1GridRep ψ Z' y` if and
only if `y ∈ Finset.univ.image ψ`. -/
theorem exists_isSOS1GridRep_iff_mem_image (ψ : μ → ℝ) (y : ℝ) :
    (∃ Z' : μ → ℝ, IsSOS1GridRep ψ Z' y) ↔ y ∈ Finset.univ.image ψ := by
  classical
  rw [Finset.mem_image]
  constructor
  · rintro ⟨Z', h⟩
    obtain ⟨m, _, _, rfl⟩ := h.exists_eq_one
    exact ⟨m, Finset.mem_univ m, rfl⟩
  · rintro ⟨m, _, rfl⟩
    exact ⟨fun m' ↦ if m' = m then 1 else 0, isSOS1GridRep_ite ψ m⟩

/-- When `ψ` is injective, any two SOS1 selector vectors representing the same `y` coincide. -/
theorem IsSOS1GridRep.eq_of_injective {ψ Z₁ Z₂ : μ → ℝ} {y : ℝ}
    (hinj : Function.Injective ψ) (h₁ : IsSOS1GridRep ψ Z₁ y) (h₂ : IsSOS1GridRep ψ Z₂ y) :
    Z₁ = Z₂ := by
  obtain ⟨m₁, hm₁, hz₁, hy₁⟩ := h₁.exists_eq_one
  obtain ⟨m₂, hm₂, hz₂, hy₂⟩ := h₂.exists_eq_one
  obtain rfl : m₁ = m₂ := hinj (hy₁.symm.trans hy₂)
  ext m
  by_cases hm : m = m₁
  · rw [hm, hm₁, hm₂]
  · rw [hz₁ m hm, hz₂ m hm]

/-- When `ψ` is injective and `y ∈ Finset.univ.image ψ`, there exists a unique selector vector
`Z' : μ → ℝ` satisfying `IsSOS1GridRep ψ Z' y`. -/
theorem existsUnique_isSOS1GridRep_of_injective {ψ : μ → ℝ} {y : ℝ}
    (hinj : Function.Injective ψ) (hy : y ∈ Finset.univ.image ψ) :
    ∃! Z' : μ → ℝ, IsSOS1GridRep ψ Z' y := by
  obtain ⟨Z', hZ'⟩ := (exists_isSOS1GridRep_iff_mem_image ψ y).mpr hy
  exact ⟨Z', hZ', fun Z'' hZ'' ↦ hZ''.eq_of_injective hinj hZ'⟩

/-- Exact bilinear product reconstruction via SOS1 McCormick auxiliaries: if `IsSOS1GridRep ψ Z' y`
and `IsMcCormickBinaryProduct xU x (Z' m) (v m)` holds for every `m : μ`, then
`∑ m, ψ m * v m = x * y`. -/
theorem sos1_mul_eq_sum {xU x y : ℝ} {ψ Z' v : μ → ℝ}
    (hsos : IsSOS1GridRep ψ Z' y)
    (hmcc : ∀ m : μ, IsMcCormickBinaryProduct xU x (Z' m) (v m)) :
    ∑ m : μ, ψ m * v m = x * y := by
  rw [hsos.eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [(hmcc m).eq_mul (isBinaryVec_iff.mp hsos.isBinaryVec m)]
  ring

/-- Conditional reciprocal flow bound under SOS1 selection: if `IsSOS1GridRep ψ Z' y`, `x * y ≤ υ`,
`0 < ψ m`, and `Z' m = 1`, then `x ≤ υ / ψ m`. -/
theorem sos1_le_div_of_mul_le_of_eq_one {x y υ : ℝ} {ψ Z' : μ → ℝ} {m : μ}
    (hsos : IsSOS1GridRep ψ Z' y) (hprod : x * y ≤ υ) (hψm : 0 < ψ m) (hm1 : Z' m = 1) :
    x ≤ υ / ψ m := by
  obtain ⟨_, hy⟩ := hsos.eq_zero_and_eq_of_eq_one hm1
  rw [hy] at hprod
  exact (le_div_iff₀ hψm).mpr hprod

/-- Reciprocal McCormick bound tightening for SOS1 discretizations: if `IsSOS1GridRep ψ Z' y`,
`x * y ≤ υ`, `0 < ψ m`, and `IsMcCormickBinaryProduct γ x (Z' m) v`, then
`v ≤ (υ / ψ m) * Z' m`. -/
theorem sos1_mccormick_le_div_mul {γ x y υ v : ℝ} {ψ Z' : μ → ℝ} {m : μ}
    (hsos : IsSOS1GridRep ψ Z' y) (hprod : x * y ≤ υ) (hψm : 0 < ψ m)
    (hmcc : IsMcCormickBinaryProduct γ x (Z' m) v) :
    v ≤ (υ / ψ m) * Z' m :=
  hmcc.tightened_upper_of_imp (isBinaryVec_iff.mp hsos.isBinaryVec m) fun hm1 ↦
    sos1_le_div_of_mul_le_of_eq_one hsos hprod hψm hm1

end SOS1GridRep

/-- Strictness threshold for SOS1 reciprocal bound tightening: for `0 < γ` and `0 < ψ m`, the
reciprocal upper-bound coefficient `υ / ψ m` is strictly tighter than `γ` if and only if
`υ / γ < ψ m`. -/
theorem sos1_div_lt_iff {μ : Type*} {γ υ : ℝ} {ψ : μ → ℝ} {m : μ} (hγ : 0 < γ) (hψm : 0 < ψ m) :
    υ / ψ m < γ ↔ υ / γ < ψ m := by
  rw [div_lt_iff₀ hψm, div_lt_iff₀ hγ, mul_comm]

section DyadicSOS1Bridge

/-- Indexed level map `Fin (2 ^ (n - 1) + 1) → ℝ` enumerating `dyadicGrid n` in strictly increasing
order. -/
noncomputable def dyadicGridLevel (n : ℕ) (k : Fin (2 ^ (n - 1) + 1)) : ℝ :=
  (k.val : ℝ) * (2 : ℝ) ^ (1 - (n : ℤ))

lemma dyadicGridLevel_def (n : ℕ) (k : Fin (2 ^ (n - 1) + 1)) :
    dyadicGridLevel n k = (k.val : ℝ) * (2 : ℝ) ^ (1 - (n : ℤ)) := by rfl

@[simp, grind =]
lemma dyadicGridLevel_apply (n : ℕ) (k : Fin (2 ^ (n - 1) + 1)) :
    dyadicGridLevel n k = (k.val : ℝ) * (2 : ℝ) ^ (1 - (n : ℤ)) := by rfl

/-- `dyadicGridLevel n` is strictly increasing. -/
theorem strictMono_dyadicGridLevel (n : ℕ) : StrictMono (dyadicGridLevel n) := by
  intro a b hab
  exact mul_lt_mul_of_pos_right (by exact_mod_cast hab) (by positivity)

/-- The image of `Finset.univ` under `dyadicGridLevel n` equals `dyadicGrid n`. -/
theorem image_dyadicGridLevel (n : ℕ) :
    Finset.univ.image (dyadicGridLevel n) = dyadicGrid n := by
  ext r
  rw [Finset.mem_image, mem_dyadicGrid_iff]
  constructor
  · rintro ⟨k, _, rfl⟩
    exact ⟨k.val, Nat.lt_succ_iff.mp k.isLt, rfl⟩
  · rintro ⟨k, hk, rfl⟩
    exact ⟨⟨k, Nat.lt_succ_iff.mpr hk⟩, Finset.mem_univ _, rfl⟩

/-- Equivalence between the SOS1 formulation over `dyadicGridLevel n` and membership in
`dyadicGrid n`. -/
theorem exists_isSOS1GridRep_dyadicGridLevel_iff (n : ℕ) (y : ℝ) :
    (∃ Z' : Fin (2 ^ (n - 1) + 1) → ℝ, IsSOS1GridRep (dyadicGridLevel n) Z' y) ↔
      y ∈ dyadicGrid n := by
  rw [exists_isSOS1GridRep_iff_mem_image, image_dyadicGridLevel]

end DyadicSOS1Bridge

/-! ### Non-vacuity and hypothesis-sharpness witnesses -/

section Witnesses

/-- Concrete `n = 4` dyadic bit-threshold witness (`γ = 4`, `υ = 11 / 5`): bit `p = 0` satisfies the
logarithmic tightness criterion `(0 + 1 : ℝ) < 1 + Real.logb 2 (4 / (11 / 5))` (yielding the
strictly tighter bound `11 / 5 < 4`), whereas bit `p = 1` violates it (`22 / 5 > 4`). -/
private theorem dyadic_bit_threshold_fin4_witness :
    ((0 + 1 : ℕ) : ℝ) < 1 + Real.logb 2 ((4 : ℝ) / (11 / 5)) ∧
      ¬ (((1 + 1 : ℕ) : ℝ) < 1 + Real.logb 2 ((4 : ℝ) / (11 / 5))) ∧
      (dyadicGrid 4).card = 9 := by
  refine ⟨?_, ?_, by norm_num [card_dyadicGrid]⟩
  · rw [← two_pow_mul_lt_iff_lt_logb (by norm_num) (by norm_num) 0]
    norm_num
  · rw [← two_pow_mul_lt_iff_lt_logb (by norm_num) (by norm_num) 1]
    norm_num

/-- Sharpness of `1 ≤ n` in `one_mem_dyadicGrid` and `dyadicGrid_le_one`: at `n = 0`,
`dyadicGrid 0 = {0, 2}`, so `1 ∉ dyadicGrid 0` and `2 ∈ dyadicGrid 0` exceeds `1`. -/
private theorem dyadicGrid_zero_sharpness_witness :
    (1 : ℝ) ∉ dyadicGrid 0 ∧ ((2 : ℝ) ∈ dyadicGrid 0 ∧ ¬ (2 : ℝ) ≤ 1) := by
  refine ⟨?_, ?_, by norm_num⟩
  · intro h1
    obtain ⟨k, hk, heq⟩ := mem_dyadicGrid_iff.mp h1
    have hk1 : k ≤ 1 := by simpa using hk
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk1 with rfl | rfl <;> norm_num at heq
  · exact mem_dyadicGrid_iff.mpr ⟨1, by norm_num, by norm_num⟩

/-- Sharpness of `Function.Injective ψ` in `existsUnique_isSOS1GridRep_of_injective`: for the
constant grid `ψ : Fin 2 → ℝ := fun _ ↦ 1 / 2`, two distinct binary selectors represent
`y = 1 / 2`. -/
private theorem sos1_non_injective_ambiguity_witness :
    ∃ Z₁ Z₂ : Fin 2 → ℝ, Z₁ ≠ Z₂ ∧
      IsSOS1GridRep (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) Z₁ (1 / 2) ∧
      IsSOS1GridRep (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) Z₂ (1 / 2) := by
  refine ⟨fun i ↦ if i = 0 then 1 else 0, fun i ↦ if i = 1 then 1 else 0, ?_,
    isSOS1GridRep_ite _ 0, isSOS1GridRep_ite _ 1⟩
  intro heq
  have h0 := congr_fun heq 0
  norm_num at h0

/-- Sharpness of `IsBinaryVec Z'` in `IsSOS1GridRep`: on the unit-interval relaxation
`IsUnitIntervalVec Z'` with `ψ = ![0, 1]`, the fractional selector `Z' = fun _ ↦ 1 / 2` satisfies
`∑ m, Z' m = 1` yet produces `∑ m, ψ m * Z' m = 1 / 2 ∉ Finset.univ.image ψ`. -/
private theorem sos1_unitInterval_fractional_witness :
    let ψ : Fin 2 → ℝ := fun i ↦ if i = 0 then 0 else 1
    let Z' : Fin 2 → ℝ := fun _ ↦ 1 / 2
    IsUnitIntervalVec Z' ∧ (∑ m : Fin 2, Z' m = 1) ∧
      (∑ m : Fin 2, ψ m * Z' m) ∉ Finset.univ.image ψ := by
  dsimp only
  refine ⟨isUnitIntervalVec_iff.mpr fun _ ↦ by norm_num, ?_, ?_⟩
  · rw [Fin.sum_univ_two]
    norm_num
  · rw [Fin.sum_univ_two, Finset.mem_image]
    rintro ⟨m, _, hm⟩
    fin_cases m <;> norm_num at hm

end Witnesses

end PaperLib.Optimization
