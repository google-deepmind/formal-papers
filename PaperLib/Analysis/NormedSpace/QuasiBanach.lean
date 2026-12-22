module

public import PaperLib.Analysis.UnconditionalBasisRigidity.QuasiNormed
public import Mathlib.Topology.MetricSpace.Contracting

import Mathlib.NumberTheory.Real.Irrational

/-!
# Quasi-Normed Spaces, Sequential Quasi-Completeness, and the Contraction Principle

This module develops pure quasi-norm predicates over `𝕜 ∈ {ℝ, ℂ}` directly on canonical Mathlib
vector spaces (`[AddCommGroup X] [Module 𝕜 X] [Norm X]`), sequential quasi-convergence and
quasi-completeness, exact bridges to `NormedSpace.IsQuasiNormedSpace` and Mathlib normed/Banach
spaces, the full-strength quasi-Banach contraction principle for arbitrary quasi-triangle modulus
`K ≥ 1` and every contraction factor `c ∈ [0, 1)` (no `K * c < 1` restriction), sharp single-factor
direct-regime *a priori* and *a posteriori* error bounds when `K * c < 1`, and the non-normable
`K = 2` quasi-Banach witness `NormedSpace.EllHalfTwo` ($\ell^{1/2}_2$).

## Main declarations

* `NormedSpace.IsQuasiNormFun`, `NormedSpace.IsQuasiNorm`: pure quasi-norm predicates over `𝕜` with
  modulus `K ≥ 1`, `_def`/`_iff` API, monotonicity, symmetry, `IsQuasiNormedSpace.isQuasiNorm`,
  `IsQuasiNorm.ofNormedSpace`, `not_isQuasiNormFun_zero`, `not_isQuasiNorm_of_lt_one`.
* `NormedSpace.IsQuasiNorm.norm_sub_le_sum_add`, `NormedSpace.IsQuasiNorm.norm_sub_le_sum`:
  iterated quasi-triangle inequalities for finite telescoping chains.
* `NormedSpace.QuasiTendsto`, `NormedSpace.IsQuasiCauchy`, `NormedSpace.IsQuasiComplete`:
  sequential quasi-convergence, quasi-Cauchy sequences, quasi-completeness, uniqueness
  `IsQuasiNorm.eq_of_quasiTendsto`, Cauchy criterion `QuasiTendsto.isQuasiCauchy`, uniform and
  normed bridges (`isQuasiComplete_iff_completeSpace`), `isQuasiComplete_real`,
  `not_isQuasiComplete_rat`.
* `NormedSpace.IsQuasiContractingWith`: quasi-contractions with factor `c ∈ [0, 1)`, bridge
  `isQuasiContractingWith_iff_contractingWith`, `IsQuasiContractingWith.iterate`, uniqueness,
  and sequential continuity `IsQuasiContractingWith.quasiTendsto_comp`.
* `NormedSpace.IsQuasiContractingWith.existsUnique_isFixedPt`, `.fixedPoint`,
  `.fixedPoints_eq_singleton`, `.norm_iterate_sub_fixedPoint_le`, `.quasiTendsto_iterate`:
  full-strength quasi-Banach contraction principle for arbitrary `K ≥ 1` and all `c ∈ [0, 1)`.
* `NormedSpace.IsQuasiContractingWith.apriori_norm_iterate_sub_fixedPoint_le`,
  `.norm_iterate_add_sub_one_sub_fixedPoint_le`, `.aposteriori_norm_iterate_sub_fixedPoint_le`:
  sharp direct-regime (`K * c < 1`) error bounds.
* `NormedSpace.EllHalfTwo`: $\ell^{1/2}_2$ with `‖(a, b)‖ = (√|a| + √|b|)²`,
  `isQuasiNorm_ellHalfTwo`, `not_isQuasiNorm_ellHalfTwo_of_lt_two`, `isQuasiComplete_ellHalfTwo`,
  and positive/negative contraction witnesses.

## References

* Jan Lang, Ales Nekvinda, *Embeddings between Lorenz sequence spaces are strictly singular*,
  arXiv:2104.00471 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Finset Function Set
open scoped NNReal Topology Uniformity

namespace NormedSpace

/-! ### Section 1: Pure quasi-norm predicates and iterated quasi-triangle inequality -/

section QuasiNormFun
variable (𝕜 : Type*) {X : Type*} [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X]

/-- Predicate asserting that `N : X → ℝ` is a `K`-quasi-norm on the `𝕜`-vector space `X`:
`1 ≤ K`, `N` is nonnegative, faithful (`N x = 0 ↔ x = 0`), `𝕜`-homogeneous
(`N (c • x) = ‖c‖ * N x`), and `K`-quasi-subadditive (`N (x + y) ≤ K * (N x + N y)`). -/
def IsQuasiNormFun (K : ℝ) (N : X → ℝ) : Prop :=
  1 ≤ K ∧ (∀ x : X, 0 ≤ N x) ∧ (∀ x : X, N x = 0 ↔ x = 0) ∧
    (∀ (c : 𝕜) (x : X), N (c • x) = ‖c‖ * N x) ∧ (∀ x y : X, N (x + y) ≤ K * (N x + N y))

theorem isQuasiNormFun_def (K : ℝ) (N : X → ℝ) :
    IsQuasiNormFun 𝕜 K N =
      (1 ≤ K ∧ (∀ x : X, 0 ≤ N x) ∧ (∀ x : X, N x = 0 ↔ x = 0) ∧
        (∀ (c : 𝕜) (x : X), N (c • x) = ‖c‖ * N x) ∧
        (∀ x y : X, N (x + y) ≤ K * (N x + N y))) := rfl

@[simp, grind =] theorem isQuasiNormFun_iff (K : ℝ) (N : X → ℝ) :
    IsQuasiNormFun 𝕜 K N ↔
      1 ≤ K ∧ (∀ x : X, 0 ≤ N x) ∧ (∀ x : X, N x = 0 ↔ x = 0) ∧
        (∀ (c : 𝕜) (x : X), N (c • x) = ‖c‖ * N x) ∧
        (∀ x y : X, N (x + y) ≤ K * (N x + N y)) := Iff.rfl

variable {𝕜} {K : ℝ} {N : X → ℝ}
theorem IsQuasiNormFun.one_le (h : IsQuasiNormFun 𝕜 K N) : 1 ≤ K := h.1

theorem IsQuasiNormFun.pos (h : IsQuasiNormFun 𝕜 K N) : 0 < K := lt_of_lt_of_le zero_lt_one h.1

theorem IsQuasiNormFun.nonneg (h : IsQuasiNormFun 𝕜 K N) (x : X) : 0 ≤ N x := h.2.1 x

theorem IsQuasiNormFun.eq_zero_iff (h : IsQuasiNormFun 𝕜 K N) (x : X) : N x = 0 ↔ x = 0 := h.2.2.1 x

theorem IsQuasiNormFun.map_zero (h : IsQuasiNormFun 𝕜 K N) : N 0 = 0 := (h.eq_zero_iff 0).mpr rfl

theorem IsQuasiNormFun.smul (h : IsQuasiNormFun 𝕜 K N) (c : 𝕜) (x : X) :
    N (c • x) = ‖c‖ * N x := h.2.2.2.1 c x

theorem IsQuasiNormFun.add_le (h : IsQuasiNormFun 𝕜 K N) (x y : X) :
    N (x + y) ≤ K * (N x + N y) := h.2.2.2.2 x y

theorem IsQuasiNormFun.pos_iff (h : IsQuasiNormFun 𝕜 K N) (x : X) : 0 < N x ↔ x ≠ 0 :=
  ⟨fun hp hx ↦ (hx ▸ hp).ne' h.map_zero,
    fun hx ↦ lt_of_le_of_ne (h.nonneg x) (Ne.symm (mt (h.eq_zero_iff x).mp hx))⟩

theorem IsQuasiNormFun.neg (h : IsQuasiNormFun 𝕜 K N) (x : X) : N (-x) = N x := by
  rw [← neg_one_smul 𝕜 x, h.smul, _root_.norm_neg, norm_one, one_mul]

theorem IsQuasiNormFun.sub_rev (h : IsQuasiNormFun 𝕜 K N) (x y : X) : N (x - y) = N (y - x) := by
  rw [← neg_sub y x, h.neg]

theorem IsQuasiNormFun.sub_le (h : IsQuasiNormFun 𝕜 K N) (x y : X) :
    N (x - y) ≤ K * (N x + N y) := by
  rw [sub_eq_add_neg]; simpa only [h.neg] using h.add_le x (-y)

/-- Monotonicity of `IsQuasiNormFun` in the quasi-triangle modulus `K`. -/
theorem IsQuasiNormFun.mono_const (h : IsQuasiNormFun 𝕜 K N) {K' : ℝ} (hK : K ≤ K') :
    IsQuasiNormFun 𝕜 K' N :=
  ⟨h.one_le.trans hK, h.nonneg, h.eq_zero_iff, h.smul, fun x y ↦
    (h.add_le x y).trans (mul_le_mul_of_nonneg_right hK (add_nonneg (h.nonneg x) (h.nonneg y)))⟩

/-- Negative witness: on any nontrivial `𝕜`-vector space, the zero functional is never a
quasi-norm for any modulus `K`. -/
theorem not_isQuasiNormFun_zero [Nontrivial X] (K : ℝ) :
    ¬ IsQuasiNormFun 𝕜 K (fun _ : X ↦ (0 : ℝ)) := by
  intro h; obtain ⟨v, hv⟩ := exists_ne (0 : X); exact hv ((h.eq_zero_iff v).mp rfl)
end QuasiNormFun

section QuasiNorm
variable (𝕜 X : Type*) [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X] [Norm X]

/-- Predicate asserting that `‖·‖` on the `𝕜`-vector space `X` is a `K`-quasi-norm
(`IsQuasiNormFun 𝕜 K norm`). Unlike `IsQuasiNormedSpace`, this carries no `UniformSpace` or
`Bornology` assumptions. -/
def IsQuasiNorm (K : ℝ) : Prop := IsQuasiNormFun 𝕜 K (norm : X → ℝ)

theorem isQuasiNorm_def (K : ℝ) :
    IsQuasiNorm 𝕜 X K = IsQuasiNormFun 𝕜 K (norm : X → ℝ) := rfl

@[simp, grind =] theorem isQuasiNorm_iff (K : ℝ) :
    IsQuasiNorm 𝕜 X K ↔
      1 ≤ K ∧ (∀ x : X, 0 ≤ ‖x‖) ∧ (∀ x : X, ‖x‖ = 0 ↔ x = 0) ∧
        (∀ (c : 𝕜) (x : X), ‖c • x‖ = ‖c‖ * ‖x‖) ∧
        (∀ x y : X, ‖x + y‖ ≤ K * (‖x‖ + ‖y‖)) := Iff.rfl

variable {𝕜 X} {K : ℝ}
theorem IsQuasiNorm.one_le (h : IsQuasiNorm 𝕜 X K) : 1 ≤ K := IsQuasiNormFun.one_le h

theorem IsQuasiNorm.pos (h : IsQuasiNorm 𝕜 X K) : 0 < K := IsQuasiNormFun.pos h

theorem IsQuasiNorm.norm_nonneg (h : IsQuasiNorm 𝕜 X K) (x : X) : 0 ≤ ‖x‖ :=
  IsQuasiNormFun.nonneg h x

theorem IsQuasiNorm.norm_eq_zero (h : IsQuasiNorm 𝕜 X K) (x : X) : ‖x‖ = 0 ↔ x = 0 :=
  IsQuasiNormFun.eq_zero_iff h x

theorem IsQuasiNorm.norm_zero (h : IsQuasiNorm 𝕜 X K) : ‖(0 : X)‖ = 0 := IsQuasiNormFun.map_zero h

theorem IsQuasiNorm.norm_pos_iff (h : IsQuasiNorm 𝕜 X K) (x : X) : 0 < ‖x‖ ↔ x ≠ 0 :=
  IsQuasiNormFun.pos_iff h x

theorem IsQuasiNorm.norm_smul (h : IsQuasiNorm 𝕜 X K) (c : 𝕜) (x : X) :
    ‖c • x‖ = ‖c‖ * ‖x‖ := IsQuasiNormFun.smul h c x

theorem IsQuasiNorm.norm_neg (h : IsQuasiNorm 𝕜 X K) (x : X) : ‖-x‖ = ‖x‖ := IsQuasiNormFun.neg h x

theorem IsQuasiNorm.norm_sub_rev (h : IsQuasiNorm 𝕜 X K) (x y : X) : ‖x - y‖ = ‖y - x‖ :=
  IsQuasiNormFun.sub_rev h x y

theorem IsQuasiNorm.norm_add_le (h : IsQuasiNorm 𝕜 X K) (x y : X) :
    ‖x + y‖ ≤ K * (‖x‖ + ‖y‖) := IsQuasiNormFun.add_le h x y

theorem IsQuasiNorm.norm_sub_le (h : IsQuasiNorm 𝕜 X K) (x y : X) :
    ‖x - y‖ ≤ K * (‖x‖ + ‖y‖) := IsQuasiNormFun.sub_le h x y

/-- Three-point quasi-triangle inequality: `‖x - z‖ ≤ K * (‖x - y‖ + ‖y - z‖)`. -/
theorem IsQuasiNorm.norm_sub_le_sub_add_sub (h : IsQuasiNorm 𝕜 X K) (x y z : X) :
    ‖x - z‖ ≤ K * (‖x - y‖ + ‖y - z‖) := by
  rw [show x - z = (x - y) + (y - z) by abel]; exact h.norm_add_le _ _

/-- Monotonicity of `IsQuasiNorm` in the quasi-triangle modulus `K`. -/
theorem IsQuasiNorm.mono_const (h : IsQuasiNorm 𝕜 X K) {K' : ℝ} (hK : K ≤ K') :
    IsQuasiNorm 𝕜 X K' := IsQuasiNormFun.mono_const h hK

/-- Negative witness: no space satisfies `IsQuasiNorm 𝕜 X K` for `K < 1`. -/
theorem not_isQuasiNorm_of_lt_one {K : ℝ} (hK : K < 1) : ¬ IsQuasiNorm 𝕜 X K :=
  fun h ↦ not_le_of_gt hK h.one_le

/-- Iterated quasi-triangle inequality with remainder:
`‖u n - p‖ ≤ (∑ j ∈ range m, K ^ (j + 1) * ‖u (n + j) - u (n + j + 1)‖) + K ^ m * ‖u (n + m) - p‖`.
-/
theorem IsQuasiNorm.norm_sub_le_sum_add (h : IsQuasiNorm 𝕜 X K) (u : ℕ → X) (p : X) (n m : ℕ) :
    ‖u n - p‖ ≤
      (∑ j ∈ Finset.range m, K ^ (j + 1) * ‖u (n + j) - u (n + j + 1)‖) +
        K ^ m * ‖u (n + m) - p‖ := by
  induction m generalizing n with
  | zero => simp
  | succ m ih =>
    have hK0 : 0 ≤ K := h.pos.le
    calc ‖u n - p‖
        ≤ K * (‖u n - u (n + 1)‖ + ‖u (n + 1) - p‖) := h.norm_sub_le_sub_add_sub _ _ _
      _ ≤ K * (‖u n - u (n + 1)‖ + ((∑ j ∈ Finset.range m,
            K ^ (j + 1) * ‖u (n + 1 + j) - u (n + 1 + j + 1)‖) +
            K ^ m * ‖u (n + 1 + m) - p‖)) := by gcongr; exact ih (n + 1)
      _ = (∑ j ∈ Finset.range (m + 1), K ^ (j + 1) * ‖u (n + j) - u (n + j + 1)‖) +
            K ^ (m + 1) * ‖u (n + (m + 1)) - p‖ := by
          rw [mul_add, mul_add, Finset.mul_sum, Finset.sum_range_succ']
          have hsum : ∑ j ∈ Finset.range m,
              K * (K ^ (j + 1) * ‖u (n + 1 + j) - u (n + 1 + j + 1)‖) =
              ∑ j ∈ Finset.range m,
                K ^ (j + 1 + 1) * ‖u (n + (j + 1)) - u (n + (j + 1) + 1)‖ := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [show n + 1 + j = n + (j + 1) by omega]; ring
          rw [hsum, show n + 1 + m = n + (m + 1) by omega, add_zero, pow_one]; ring

/-- Iterated quasi-triangle inequality along a finite chain:
`‖u n - u (n + m)‖ ≤ ∑ j ∈ range m, K ^ (j + 1) * ‖u (n + j) - u (n + j + 1)‖`. -/
theorem IsQuasiNorm.norm_sub_le_sum (h : IsQuasiNorm 𝕜 X K) (u : ℕ → X) (n m : ℕ) :
    ‖u n - u (n + m)‖ ≤
      ∑ j ∈ Finset.range m, K ^ (j + 1) * ‖u (n + j) - u (n + j + 1)‖ := by
  simpa only [sub_self, h.norm_zero, mul_zero, add_zero] using
    h.norm_sub_le_sum_add u (u (n + m)) n m

/-- Every `IsQuasiNormedSpace` (`PaperLib.Analysis.UnconditionalBasisRigidity.QuasiNormed`)
satisfies `IsQuasiNorm`. -/
theorem IsQuasiNormedSpace.isQuasiNorm [UniformSpace X] [Bornology X]
    (h : IsQuasiNormedSpace 𝕜 X K) : IsQuasiNorm 𝕜 X K :=
  ⟨h.one_le, h.norm_nonneg, h.norm_eq_zero, h.norm_smul, h.norm_add_le⟩
end QuasiNorm

/-- Every normed space over `𝕜 ∈ {ℝ, ℂ}` satisfies `IsQuasiNorm 𝕜 X 1`. -/
theorem IsQuasiNorm.ofNormedSpace (𝕜 X : Type*) [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] : IsQuasiNorm 𝕜 X 1 := (IsQuasiNormedSpace.ofNormedSpace 𝕜 X).isQuasiNorm

/-! ### Section 2: Sequential quasi-convergence, quasi-Cauchy sequences, and quasi-completeness -/

section SequentialQuasi
variable {X : Type*} [AddCommGroup X] [Norm X]

/-- Sequential convergence of `u : ℕ → X` to `l : X` in quasi-norm: `‖u n - l‖ → 0`. -/
def QuasiTendsto (u : ℕ → X) (l : X) : Prop :=
  Filter.Tendsto (fun n ↦ ‖u n - l‖) Filter.atTop (𝓝 0)

theorem quasiTendsto_def (u : ℕ → X) (l : X) :
    QuasiTendsto u l = Filter.Tendsto (fun n ↦ ‖u n - l‖) Filter.atTop (𝓝 0) := rfl

@[simp, grind =] theorem quasiTendsto_iff (u : ℕ → X) (l : X) :
    QuasiTendsto u l ↔ Filter.Tendsto (fun n ↦ ‖u n - l‖) Filter.atTop (𝓝 0) := Iff.rfl

/-- Unconditional `ε`-`N` characterization of `QuasiTendsto` via `|‖u n - l‖| < ε`. -/
theorem quasiTendsto_iff_forall_abs_lt {u : ℕ → X} {l : X} :
    QuasiTendsto u l ↔ ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, |‖u n - l‖| < ε := by
  rw [quasiTendsto_iff, Metric.tendsto_atTop]; simp only [Real.dist_0_eq_abs]

/-- `ε`-`N` characterization of `QuasiTendsto` assuming `‖·‖` is nonnegative. -/
theorem quasiTendsto_iff_forall_lt (hnn : ∀ x : X, 0 ≤ ‖x‖) {u : ℕ → X} {l : X} :
    QuasiTendsto u l ↔ ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ‖u n - l‖ < ε := by
  rw [quasiTendsto_iff_forall_abs_lt]
  exact forall_congr' fun _ ↦ imp_congr_right fun _ ↦ exists_congr fun _ ↦
    forall_congr' fun _ ↦ imp_congr_right fun _ ↦ by rw [abs_of_nonneg (hnn _)]

/-- Constant sequences quasi-converge to their value whenever `‖0‖ = 0`. -/
theorem QuasiTendsto.const (h0 : ‖(0 : X)‖ = 0) (x : X) : QuasiTendsto (fun _ ↦ x) x := by
  simp only [quasiTendsto_iff, sub_self, h0]; exact tendsto_const_nhds

/-- Composing a quasi-convergent sequence with a map tending to `∞` preserves the quasi-limit. -/
theorem QuasiTendsto.comp {u : ℕ → X} {l : X} (hu : QuasiTendsto u l) {φ : ℕ → ℕ}
    (hφ : Filter.Tendsto φ Filter.atTop Filter.atTop) : QuasiTendsto (u ∘ φ) l :=
  ((quasiTendsto_iff u l).mp hu).comp hφ

/-- Index-shifting preserves `QuasiTendsto`. -/
theorem QuasiTendsto.comp_add {u : ℕ → X} {l : X} (hu : QuasiTendsto u l) (k : ℕ) :
    QuasiTendsto (fun n ↦ u (n + k)) l := hu.comp (tendsto_add_atTop_nat k)

/-- Squeeze criterion for `QuasiTendsto`: if `0 ≤ ‖·‖` and `‖u n - l‖ ≤ f n → 0`, then
`QuasiTendsto u l`. -/
theorem QuasiTendsto.of_le_tendsto_zero (hnn : ∀ x : X, 0 ≤ ‖x‖) {u : ℕ → X} {l : X}
    {f : ℕ → ℝ} (hle : ∀ n, ‖u n - l‖ ≤ f n) (hf : Filter.Tendsto f Filter.atTop (𝓝 0)) :
    QuasiTendsto u l := squeeze_zero (fun n ↦ hnn (u n - l)) hle hf

/-- Predicate asserting that `u : ℕ → X` is quasi-Cauchy. -/
def IsQuasiCauchy (u : ℕ → X) : Prop :=
  ∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, ‖u m - u n‖ < ε

theorem isQuasiCauchy_def (u : ℕ → X) :
    IsQuasiCauchy u = (∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, ‖u m - u n‖ < ε) := rfl

@[simp, grind =] theorem isQuasiCauchy_iff (u : ℕ → X) :
    IsQuasiCauchy u ↔ ∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, ‖u m - u n‖ < ε := Iff.rfl

variable (X) in
/-- Sequential quasi-completeness: every quasi-Cauchy sequence in `X` quasi-converges in `X`. -/
def IsQuasiComplete : Prop := ∀ u : ℕ → X, IsQuasiCauchy u → ∃ l : X, QuasiTendsto u l

variable (X) in
theorem isQuasiComplete_def :
    IsQuasiComplete X = (∀ u : ℕ → X, IsQuasiCauchy u → ∃ l : X, QuasiTendsto u l) := rfl

variable (X) in
@[simp, grind =] theorem isQuasiComplete_iff :
    IsQuasiComplete X ↔ ∀ u : ℕ → X, IsQuasiCauchy u → ∃ l : X, QuasiTendsto u l := Iff.rfl
end SequentialQuasi

section QuasiNormSequential
variable {𝕜 X : Type*} [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X] [Norm X] {K : ℝ}

/-- `ε`-`N` characterization of `QuasiTendsto` under `IsQuasiNorm`. -/
theorem IsQuasiNorm.quasiTendsto_iff_forall_lt (h : IsQuasiNorm 𝕜 X K) {u : ℕ → X} {l : X} :
    QuasiTendsto u l ↔ ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ‖u n - l‖ < ε :=
  NormedSpace.quasiTendsto_iff_forall_lt h.norm_nonneg

private lemma mul_add_div_two_mul {K ε : ℝ} (hK : K ≠ 0) :
    K * (ε / (2 * K) + ε / (2 * K)) = ε := by field_simp; ring

/-- Uniqueness of quasi-limits under `IsQuasiNorm`. -/
theorem IsQuasiNorm.eq_of_quasiTendsto (h : IsQuasiNorm 𝕜 X K) {u : ℕ → X} {l₁ l₂ : X}
    (h₁ : QuasiTendsto u l₁) (h₂ : QuasiTendsto u l₂) : l₁ = l₂ := by
  have hzero : ‖l₁ - l₂‖ = 0 := by
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (h.norm_nonneg _)
    rw [zero_add]
    have hδ : 0 < ε / (2 * K) := div_pos hε (mul_pos two_pos h.pos)
    obtain ⟨N₁, hN₁⟩ := (h.quasiTendsto_iff_forall_lt.mp h₁) _ hδ
    obtain ⟨N₂, hN₂⟩ := (h.quasiTendsto_iff_forall_lt.mp h₂) _ hδ
    set N := max N₁ N₂
    calc ‖l₁ - l₂‖ ≤ K * (‖l₁ - u N‖ + ‖u N - l₂‖) := h.norm_sub_le_sub_add_sub l₁ (u N) l₂
      _ = K * (‖u N - l₁‖ + ‖u N - l₂‖) := by rw [h.norm_sub_rev l₁ (u N)]
      _ ≤ K * (ε / (2 * K) + ε / (2 * K)) := mul_le_mul_of_nonneg_left
          (add_le_add (hN₁ N (le_max_left _ _)).le (hN₂ N (le_max_right _ _)).le) h.pos.le
      _ = ε := mul_add_div_two_mul h.pos.ne'
  exact sub_eq_zero.mp ((h.norm_eq_zero (l₁ - l₂)).mp hzero)

/-- Every quasi-convergent sequence in a `K`-quasi-normed space is quasi-Cauchy. -/
theorem QuasiTendsto.isQuasiCauchy {u : ℕ → X} {l : X} (hu : QuasiTendsto u l)
    (h : IsQuasiNorm 𝕜 X K) : IsQuasiCauchy u := by
  intro ε hε
  obtain ⟨N, hN⟩ := (h.quasiTendsto_iff_forall_lt.mp hu) _ (div_pos hε (mul_pos two_pos h.pos))
  refine ⟨N, fun m hm n hn ↦ ?_⟩
  calc ‖u m - u n‖ ≤ K * (‖u m - l‖ + ‖l - u n‖) := h.norm_sub_le_sub_add_sub (u m) l (u n)
    _ = K * (‖u m - l‖ + ‖u n - l‖) := by rw [h.norm_sub_rev l (u n)]
    _ < K * (ε / (2 * K) + ε / (2 * K)) :=
        mul_lt_mul_of_pos_left (add_lt_add (hN m hm) (hN n hn)) h.pos
    _ = ε := mul_add_div_two_mul h.pos.ne'
end QuasiNormSequential

section UniformAndNormedBridges
variable {𝕜 X : Type*} [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X] [Norm X]
  [UniformSpace X] [Bornology X] {K : ℝ}

/-- On an `IsQuasiNormedSpace`, `QuasiTendsto` coincides with topological `Filter.Tendsto`. -/
theorem IsQuasiNormedSpace.quasiTendsto_iff_tendsto (h : IsQuasiNormedSpace 𝕜 X K)
    {u : ℕ → X} {l : X} : QuasiTendsto u l ↔ Filter.Tendsto u Filter.atTop (𝓝 l) :=
  h.tendsto_iff_norm_sub_tendsto.symm

/-- On an `IsQuasiNormedSpace`, `IsQuasiCauchy` coincides with uniform `CauchySeq`. -/
theorem IsQuasiNormedSpace.isQuasiCauchy_iff_cauchySeq (h : IsQuasiNormedSpace 𝕜 X K)
    {u : ℕ → X} : IsQuasiCauchy u ↔ CauchySeq u := by
  rw [isQuasiCauchy_iff, cauchySeq_iff_tendsto, (h.uniformity_hasBasis).tendsto_right_iff]
  refine forall_congr' fun ε ↦ imp_congr_right fun _ ↦ ?_
  rw [Filter.eventually_atTop]
  exact ⟨fun ⟨N, hN⟩ ↦ ⟨(N, N), fun ⟨m, n⟩ ⟨hm, hn⟩ ↦ hN m hm n hn⟩,
    fun ⟨⟨N₁, N₂⟩, hN⟩ ↦ ⟨max N₁ N₂, fun m hm n hn ↦
      hN (m, n) ⟨(le_max_left _ _).trans hm, (le_max_right _ _).trans hn⟩⟩⟩

/-- Every complete `IsQuasiNormedSpace` is sequentially quasi-complete (`IsQuasiComplete`). -/
theorem IsQuasiNormedSpace.isQuasiComplete_of_completeSpace (h : IsQuasiNormedSpace 𝕜 X K)
    [CompleteSpace X] : IsQuasiComplete X := fun u hu ↦
  let ⟨l, hl⟩ := cauchySeq_tendsto_of_complete ((h.isQuasiCauchy_iff_cauchySeq (u := u)).mp hu)
  ⟨l, h.quasiTendsto_iff_tendsto.mpr hl⟩
end UniformAndNormedBridges

section NormedGroupBridges
variable {X : Type*} [NormedAddCommGroup X]

/-- On a `NormedAddCommGroup`, `QuasiTendsto` coincides with `Filter.Tendsto`. -/
theorem quasiTendsto_iff_tendsto_normed {u : ℕ → X} {l : X} :
    QuasiTendsto u l ↔ Filter.Tendsto u Filter.atTop (𝓝 l) :=
  tendsto_iff_norm_sub_tendsto_zero.symm

/-- On a `NormedAddCommGroup`, `IsQuasiCauchy` coincides with `CauchySeq`. -/
theorem isQuasiCauchy_iff_cauchySeq_normed {u : ℕ → X} : IsQuasiCauchy u ↔ CauchySeq u := by
  rw [Metric.cauchySeq_iff, isQuasiCauchy_iff]; simp only [dist_eq_norm]

variable (X) in
/-- On a `NormedAddCommGroup`, `CompleteSpace X` is equivalent to `IsQuasiComplete X`. -/
theorem isQuasiComplete_iff_completeSpace : CompleteSpace X ↔ IsQuasiComplete X :=
  ⟨fun _ u hu ↦
    let ⟨l, hl⟩ :=
      cauchySeq_tendsto_of_complete ((isQuasiCauchy_iff_cauchySeq_normed (u := u)).mp hu)
    ⟨l, quasiTendsto_iff_tendsto_normed.mpr hl⟩,
   fun hcomp ↦ Metric.complete_of_cauchySeq_tendsto fun u hu ↦
    let ⟨l, hl⟩ := hcomp u (isQuasiCauchy_iff_cauchySeq_normed.mpr hu)
    ⟨l, quasiTendsto_iff_tendsto_normed.mp hl⟩⟩
end NormedGroupBridges

/-- Positive witness: `ℝ` is sequentially quasi-complete. -/
theorem isQuasiComplete_real : IsQuasiComplete ℝ :=
  (isQuasiComplete_iff_completeSpace ℝ).mp inferInstance

/-- Negative witness: the constant sequence `1 : ℝ` does not quasi-converge to `0`. -/
theorem not_quasiTendsto_const_one_zero : ¬ QuasiTendsto (fun _ : ℕ ↦ (1 : ℝ)) 0 := by
  intro h
  obtain ⟨N, hN⟩ := (quasiTendsto_iff_forall_lt _root_.norm_nonneg).mp h (1 / 2) (by norm_num)
  have h1 := hN N le_rfl; norm_num at h1

/-- Negative witness: `n ↦ (n : ℝ)` is not quasi-Cauchy. -/
theorem not_isQuasiCauchy_natCast_real : ¬ IsQuasiCauchy (fun n : ℕ ↦ (n : ℝ)) := by
  intro h; obtain ⟨N, hN⟩ := h 1 zero_lt_one
  have hstep := hN (N + 1) (Nat.le_succ N) N le_rfl; norm_num at hstep

/-- Negative witness: `ℚ` is not sequentially quasi-complete (approximating `√2`). -/
theorem not_isQuasiComplete_rat : ¬ IsQuasiComplete ℚ := by
  intro hcomp
  have hex : ∀ n : ℕ, ∃ q : ℚ, Real.sqrt 2 < (q : ℝ) ∧ (q : ℝ) < Real.sqrt 2 + 1 / (n + 1 : ℝ) :=
    fun n ↦ exists_rat_btwn (lt_add_of_pos_right _ (by positivity))
  choose q hq_lo hq_hi using hex
  have htend : Filter.Tendsto (fun n : ℕ ↦ (q n : ℝ)) Filter.atTop (𝓝 (Real.sqrt 2)) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [add_zero] using
        (tendsto_const_nhds (x := Real.sqrt 2)).add tendsto_one_div_add_atTop_nhds_zero_nat)
      (fun n ↦ (hq_lo n).le) (fun n ↦ (hq_hi n).le)
  have hqc : IsQuasiCauchy q := by
    rw [isQuasiCauchy_iff_cauchySeq_normed, Metric.cauchySeq_iff]
    intro ε hε; obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp htend.cauchySeq ε hε
    exact ⟨N, fun m hm n hn ↦ by simpa [Rat.dist_eq, Real.dist_eq] using hN m hm n hn⟩
  obtain ⟨l, hl⟩ := hcomp q hqc
  have hl' : Filter.Tendsto (fun n : ℕ ↦ (q n : ℝ)) Filter.atTop (𝓝 (l : ℝ)) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨N, hN⟩ := (quasiTendsto_iff_forall_lt _root_.norm_nonneg).mp hl ε hε
    exact ⟨N, fun n hn ↦ by
      simpa only [Real.dist_eq, ← Rat.cast_sub, ← Real.norm_eq_abs, Rat.norm_cast_real]
        using hN n hn⟩
  exact irrational_sqrt_two.ne_rat l (tendsto_nhds_unique hl' htend).symm

/-! ### Section 3: Quasi-Banach contraction principle (arbitrary `K ≥ 1`, all `c ∈ [0, 1)`) -/

section QuasiContraction
variable {X : Type*} [AddCommGroup X] [Norm X]

/-- Predicate asserting that `T : X → X` is a quasi-contraction with factor `c ∈ [0, 1)`:
`0 ≤ c`, `c < 1`, and `‖T x - T y‖ ≤ c * ‖x - y‖` for all `x, y : X`. -/
def IsQuasiContractingWith (c : ℝ) (T : X → X) : Prop :=
  0 ≤ c ∧ c < 1 ∧ ∀ x y : X, ‖T x - T y‖ ≤ c * ‖x - y‖

theorem isQuasiContractingWith_def (c : ℝ) (T : X → X) :
    IsQuasiContractingWith c T = (0 ≤ c ∧ c < 1 ∧ ∀ x y : X, ‖T x - T y‖ ≤ c * ‖x - y‖) := rfl

@[simp, grind =] theorem isQuasiContractingWith_iff (c : ℝ) (T : X → X) :
    IsQuasiContractingWith c T ↔ 0 ≤ c ∧ c < 1 ∧ ∀ x y : X, ‖T x - T y‖ ≤ c * ‖x - y‖ := Iff.rfl

variable {c : ℝ} {T : X → X}
theorem IsQuasiContractingWith.nonneg (hT : IsQuasiContractingWith c T) : 0 ≤ c := hT.1

theorem IsQuasiContractingWith.lt_one (hT : IsQuasiContractingWith c T) : c < 1 := hT.2.1

theorem IsQuasiContractingWith.norm_sub_le (hT : IsQuasiContractingWith c T) (x y : X) :
    ‖T x - T y‖ ≤ c * ‖x - y‖ := hT.2.2 x y

/-- Monotonicity of `IsQuasiContractingWith` in the contraction factor `c ∈ [0, 1)`. -/
theorem IsQuasiContractingWith.mono (hT : IsQuasiContractingWith c T) {c' : ℝ}
    (hc : c ≤ c') (hc' : c' < 1) (hnn : ∀ x : X, 0 ≤ ‖x‖) : IsQuasiContractingWith c' T :=
  ⟨hT.nonneg.trans hc, hc', fun x y ↦
    (hT.norm_sub_le x y).trans (mul_le_mul_of_nonneg_right hc (hnn _))⟩

/-- Contraction bound for iterates: `‖T^[n] x - T^[n] y‖ ≤ c ^ n * ‖x - y‖`. -/
theorem IsQuasiContractingWith.norm_iterate_sub_le (hT : IsQuasiContractingWith c T) (n : ℕ)
    (x y : X) : ‖T^[n] x - T^[n] y‖ ≤ c ^ n * ‖x - y‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', pow_succ']
    calc ‖T (T^[n] x) - T (T^[n] y)‖ ≤ c * ‖T^[n] x - T^[n] y‖ := hT.norm_sub_le _ _
      _ ≤ c * (c ^ n * ‖x - y‖) := mul_le_mul_of_nonneg_left ih hT.nonneg
      _ = c * c ^ n * ‖x - y‖ := (mul_assoc _ _ _).symm

/-- Any positive iterate `T^[m]` (`m > 0`) of a `c`-quasi-contraction is a
`c ^ m`-quasi-contraction. -/
theorem IsQuasiContractingWith.iterate (hT : IsQuasiContractingWith c T) {m : ℕ} (hm : 0 < m) :
    IsQuasiContractingWith (c ^ m) (T^[m]) :=
  ⟨pow_nonneg hT.nonneg m, pow_lt_one₀ hT.nonneg hT.lt_one hm.ne', hT.norm_iterate_sub_le m⟩

/-- Sequential continuity of a quasi-contraction when `‖·‖` is nonnegative. -/
theorem IsQuasiContractingWith.quasiTendsto_comp (hT : IsQuasiContractingWith c T)
    (hnn : ∀ x : X, 0 ≤ ‖x‖) {u : ℕ → X} {l : X} (hu : QuasiTendsto u l) :
    QuasiTendsto (fun n ↦ T (u n)) (T l) :=
  QuasiTendsto.of_le_tendsto_zero hnn (fun n ↦ hT.norm_sub_le (u n) l)
    (by simpa only [mul_zero] using tendsto_const_nhds.mul hu)

/-- Geometric decay toward any fixed point `p` of `T`. -/
theorem IsQuasiContractingWith.norm_iterate_sub_le_of_isFixedPt (hT : IsQuasiContractingWith c T)
    {p : X} (hp : Function.IsFixedPt T p) (x₀ : X) (n : ℕ) :
    ‖T^[n] x₀ - p‖ ≤ c ^ n * ‖x₀ - p‖ := by
  calc ‖T^[n] x₀ - p‖ = ‖T^[n] x₀ - T^[n] p‖ := by rw [(hp.iterate n).eq]
    _ ≤ c ^ n * ‖x₀ - p‖ := hT.norm_iterate_sub_le n x₀ p
end QuasiContraction

section QuasiContractionNormedBridge
variable {X : Type*} [NormedAddCommGroup X]

/-- On a `NormedAddCommGroup`, `IsQuasiContractingWith (c : ℝ) T` coincides with
`ContractingWith c T` for every `c : ℝ≥0`. -/
theorem isQuasiContractingWith_iff_contractingWith {c : ℝ≥0} {T : X → X} :
    IsQuasiContractingWith (c : ℝ) T ↔ ContractingWith c T := by
  rw [isQuasiContractingWith_iff, ContractingWith, lipschitzWith_iff_dist_le_mul]
  simp only [c.coe_nonneg, true_and, dist_eq_norm, NNReal.coe_lt_one]

/-- Real-parameter bridge: `IsQuasiContractingWith c T ↔ 0 ≤ c ∧ ContractingWith c.toNNReal T`. -/
theorem isQuasiContractingWith_real_iff_contractingWith {c : ℝ} {T : X → X} :
    IsQuasiContractingWith c T ↔ 0 ≤ c ∧ ContractingWith c.toNNReal T :=
  ⟨fun hT ↦ ⟨hT.nonneg, isQuasiContractingWith_iff_contractingWith.mp
      (by simpa only [Real.coe_toNNReal c hT.nonneg] using hT)⟩,
    fun ⟨hc, hT⟩ ↦ by simpa only [Real.coe_toNNReal c hc] using
      isQuasiContractingWith_iff_contractingWith.mpr hT⟩

/-- Existential contraction bridge on a `NormedAddCommGroup`. -/
theorem exists_isQuasiContractingWith_iff_exists_contractingWith {T : X → X} :
    (∃ c : ℝ, IsQuasiContractingWith c T) ↔ ∃ c : ℝ≥0, ContractingWith c T :=
  ⟨fun ⟨c, hT⟩ ↦ ⟨c.toNNReal, (isQuasiContractingWith_real_iff_contractingWith.mp hT).2⟩,
    fun ⟨c, hT⟩ ↦ ⟨c, isQuasiContractingWith_iff_contractingWith.mpr hT⟩⟩
end QuasiContractionNormedBridge

section QuasiBanachContractionPrinciple

variable {𝕜 X : Type*} [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X] [Norm X] {K c : ℝ} {T : X → X}

/-- Uniqueness of fixed points for a quasi-contraction in a `K`-quasi-normed space. -/
theorem IsQuasiContractingWith.eq_of_isFixedPt (hT : IsQuasiContractingWith c T)
    (hX : IsQuasiNorm 𝕜 X K) {x y : X} (hx : Function.IsFixedPt T x)
    (hy : Function.IsFixedPt T y) : x = y := by
  have hle : ‖x - y‖ ≤ c * ‖x - y‖ := by
    calc ‖x - y‖ = ‖T x - T y‖ := by rw [hx.eq, hy.eq]
      _ ≤ c * ‖x - y‖ := hT.norm_sub_le x y
  have h0 : ‖x - y‖ = 0 := by nlinarith [hT.lt_one, hX.norm_nonneg (x - y)]
  exact sub_eq_zero.mp ((hX.norm_eq_zero (x - y)).mp h0)

private lemma sum_quasi_iterate_le (hT : IsQuasiContractingWith c T)
    (hX : IsQuasiNorm 𝕜 X K) (hKc : K * c < 1) (x₀ : X) (n k : ℕ) :
    ∑ j ∈ Finset.range k, K ^ (j + 1) * ‖T^[n + j] x₀ - T^[n + j + 1] x₀‖ ≤
      K * c ^ n / (1 - K * c) * ‖T x₀ - x₀‖ := by
  have h1 : 0 < 1 - K * c := sub_pos.mpr hKc
  have hKc_nn : 0 ≤ K * c := mul_nonneg hX.pos.le hT.nonneg
  have hgeom : ∑ j ∈ Finset.range k, (K * c) ^ j ≤ 1 / (1 - K * c) := by
    rw [geom_sum_eq hKc.ne,
      show ((K * c) ^ k - 1) / (K * c - 1) = (1 - (K * c) ^ k) / (1 - K * c) by
        have : K * c - 1 ≠ 0 := by linarith
        have : 1 - K * c ≠ 0 := h1.ne'
        field_simp; ring]
    exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hKc_nn k]) h1.le
  calc ∑ j ∈ Finset.range k, K ^ (j + 1) * ‖T^[n + j] x₀ - T^[n + j + 1] x₀‖
      ≤ ∑ j ∈ Finset.range k, K ^ (j + 1) * (c ^ (n + j) * ‖T x₀ - x₀‖) := by
        refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_ (pow_nonneg hX.pos.le _)
        rw [Function.iterate_succ_apply, hX.norm_sub_rev (T^[n + j] x₀)]
        exact hT.norm_iterate_sub_le (n + j) (T x₀) x₀
    _ = K * c ^ n * ‖T x₀ - x₀‖ * ∑ j ∈ Finset.range k, (K * c) ^ j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ by rw [pow_succ', pow_add, mul_pow]; ring
    _ ≤ K * c ^ n * ‖T x₀ - x₀‖ * (1 / (1 - K * c)) :=
        mul_le_mul_of_nonneg_left hgeom
          (mul_nonneg (mul_nonneg hX.pos.le (pow_nonneg hT.nonneg n)) (hX.norm_nonneg _))
    _ = K * c ^ n / (1 - K * c) * ‖T x₀ - x₀‖ := by ring

/-- In the direct regime `K * c < 1`, the Picard orbit `n ↦ T^[n] x₀` is quasi-Cauchy. -/
theorem IsQuasiContractingWith.isQuasiCauchy_iterate_of_mul_lt_one
    (hT : IsQuasiContractingWith c T) (hX : IsQuasiNorm 𝕜 X K) (hKc : K * c < 1) (x₀ : X) :
    IsQuasiCauchy (fun n ↦ T^[n] x₀) := by
  have h1 : 0 < 1 - K * c := sub_pos.mpr hKc
  have htend :
      Filter.Tendsto (fun n : ℕ ↦ K * c ^ n / (1 - K * c) * ‖T x₀ - x₀‖) Filter.atTop (𝓝 0) := by
    have hmul := (tendsto_pow_atTop_nhds_zero_of_lt_one hT.nonneg hT.lt_one).const_mul
      (K / (1 - K * c) * ‖T x₀ - x₀‖)
    simp only [mul_zero] at hmul; exact hmul.congr fun n ↦ by ring
  intro ε hε; obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp htend) ε hε
  refine ⟨N, fun m hm n hn ↦ ?_⟩
  have hbound : ∀ a b : ℕ, N ≤ a → a ≤ b → ‖T^[a] x₀ - T^[b] x₀‖ < ε := by
    intro a b ha hab
    have hnn : 0 ≤ K * c ^ a / (1 - K * c) * ‖T x₀ - x₀‖ :=
      mul_nonneg (div_nonneg (mul_nonneg hX.pos.le (pow_nonneg hT.nonneg a)) h1.le)
        (hX.norm_nonneg _)
    have hlt : K * c ^ a / (1 - K * c) * ‖T x₀ - x₀‖ < ε := by
      simpa only [Real.dist_0_eq_abs, abs_of_nonneg hnn] using hN a ha
    have hdiff := (hX.norm_sub_le_sum (fun k ↦ T^[k] x₀) a (b - a)).trans
      (sum_quasi_iterate_le hT hX hKc x₀ a (b - a))
    rw [Nat.add_sub_cancel' hab] at hdiff; exact hdiff.trans_lt hlt
  rcases le_total m n with hmn | hnm
  · exact hbound m n hm hmn
  · rw [hX.norm_sub_rev]; exact hbound n m hn hnm

/-- **Quasi-Banach Contraction Principle** (arbitrary modulus `K ≥ 1`, full `c ∈ [0, 1)`):
every quasi-contraction `T : X → X` on a sequentially quasi-complete `K`-quasi-normed space has a
unique fixed point. No `K * c < 1` restriction is assumed. -/
theorem IsQuasiContractingWith.existsUnique_isFixedPt (hT : IsQuasiContractingWith c T)
    (hX : IsQuasiNorm 𝕜 X K) (hcomp : IsQuasiComplete X) :
    ∃! p : X, Function.IsFixedPt T p := by
  have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one hT.nonneg hT.lt_one
  obtain ⟨m₀, hm₀⟩ := (Metric.tendsto_atTop.mp hpow) (1 / K) (div_pos one_pos hX.pos)
  set m := max m₀ 1
  have hcm_lt : c ^ m < 1 / K := by
    simpa only [Real.dist_0_eq_abs, abs_of_nonneg (pow_nonneg hT.nonneg m)] using
      hm₀ m (le_max_left m₀ 1)
  have hKcm : K * c ^ m < 1 := by
    simpa only [mul_one_div_cancel hX.pos.ne'] using mul_lt_mul_of_pos_left hcm_lt hX.pos
  have hS : IsQuasiContractingWith (c ^ m) (T^[m]) :=
    hT.iterate (lt_of_lt_of_le zero_lt_one (le_max_right m₀ 1))
  obtain ⟨p, hp⟩ := hcomp _ (hS.isQuasiCauchy_iterate_of_mul_lt_one hX hKcm 0)
  have hp_comp : QuasiTendsto (fun j ↦ (T^[m])^[j + 1] (0 : X)) (T^[m] p) := by
    simpa only [Function.iterate_succ_apply'] using hS.quasiTendsto_comp hX.norm_nonneg hp
  have hSp : Function.IsFixedPt (T^[m]) p := hX.eq_of_quasiTendsto hp_comp (hp.comp_add 1)
  have hSTp : Function.IsFixedPt (T^[m]) (T p) := by
    change T^[m] (T p) = T p
    rw [← Function.iterate_succ_apply T m p, Function.iterate_succ_apply', hSp.eq]
  have hTp : Function.IsFixedPt T p := hS.eq_of_isFixedPt hX hSTp hSp
  exact ⟨p, hTp, fun y hy ↦ hT.eq_of_isFixedPt hX hy hTp⟩

/-- The unique fixed point of a quasi-contraction `T : X → X` on a sequentially quasi-complete
`K`-quasi-normed space (valid for arbitrary `K ≥ 1` and all `c ∈ [0, 1)`). -/
noncomputable def IsQuasiContractingWith.fixedPoint (hT : IsQuasiContractingWith c T)
    (hX : IsQuasiNorm 𝕜 X K) (hcomp : IsQuasiComplete X) : X :=
  Classical.choose (hT.existsUnique_isFixedPt hX hcomp)

theorem IsQuasiContractingWith.fixedPoint_def (hT : IsQuasiContractingWith c T)
    (hX : IsQuasiNorm 𝕜 X K) (hcomp : IsQuasiComplete X) :
    hT.fixedPoint hX hcomp = Classical.choose (hT.existsUnique_isFixedPt hX hcomp) := rfl

/-- `hT.fixedPoint hX hcomp` is a fixed point of `T`. -/
theorem IsQuasiContractingWith.isFixedPt_fixedPoint (hT : IsQuasiContractingWith c T)
    (hX : IsQuasiNorm 𝕜 X K) (hcomp : IsQuasiComplete X) :
    Function.IsFixedPt T (hT.fixedPoint hX hcomp) :=
  (Classical.choose_spec (hT.existsUnique_isFixedPt hX hcomp)).1

/-- Evaluating `T` at `hT.fixedPoint hX hcomp` returns `hT.fixedPoint hX hcomp`. -/
theorem IsQuasiContractingWith.map_fixedPoint (hT : IsQuasiContractingWith c T)
    (hX : IsQuasiNorm 𝕜 X K) (hcomp : IsQuasiComplete X) :
    T (hT.fixedPoint hX hcomp) = hT.fixedPoint hX hcomp := (hT.isFixedPt_fixedPoint hX hcomp).eq

/-- Uniqueness: every fixed point of `T` equals `hT.fixedPoint hX hcomp`. -/
theorem IsQuasiContractingWith.eq_fixedPoint_of_isFixedPt (hT : IsQuasiContractingWith c T)
    (hX : IsQuasiNorm 𝕜 X K) (hcomp : IsQuasiComplete X) {x : X}
    (hx : Function.IsFixedPt T x) : x = hT.fixedPoint hX hcomp :=
  (Classical.choose_spec (hT.existsUnique_isFixedPt hX hcomp)).2 x hx

/-- The fixed-point set of `T` is the singleton `{hT.fixedPoint hX hcomp}`. -/
theorem IsQuasiContractingWith.fixedPoints_eq_singleton (hT : IsQuasiContractingWith c T)
    (hX : IsQuasiNorm 𝕜 X K) (hcomp : IsQuasiComplete X) :
    Function.fixedPoints T = {hT.fixedPoint hX hcomp} := by
  ext x; simp only [Function.mem_fixedPoints, Set.mem_singleton_iff]
  exact ⟨fun hx ↦ hT.eq_fixedPoint_of_isFixedPt hX hcomp hx,
    fun hx ↦ hx ▸ hT.isFixedPt_fixedPoint hX hcomp⟩

/-- Geometric error decay `‖T^[n] x₀ - p‖ ≤ c ^ n * ‖x₀ - p‖` for arbitrary `K ≥ 1` and
`c ∈ [0, 1)`. -/
theorem IsQuasiContractingWith.norm_iterate_sub_fixedPoint_le (hT : IsQuasiContractingWith c T)
    (hX : IsQuasiNorm 𝕜 X K) (hcomp : IsQuasiComplete X) (x₀ : X) (n : ℕ) :
    ‖T^[n] x₀ - hT.fixedPoint hX hcomp‖ ≤ c ^ n * ‖x₀ - hT.fixedPoint hX hcomp‖ :=
  hT.norm_iterate_sub_le_of_isFixedPt (hT.isFixedPt_fixedPoint hX hcomp) x₀ n

/-- Convergence of Picard iterates `T^[n] x₀` to `hT.fixedPoint hX hcomp` in quasi-norm for every
initial point `x₀ : X`, arbitrary `K ≥ 1`, and all `c ∈ [0, 1)`. -/
theorem IsQuasiContractingWith.quasiTendsto_iterate (hT : IsQuasiContractingWith c T)
    (hX : IsQuasiNorm 𝕜 X K) (hcomp : IsQuasiComplete X) (x₀ : X) :
    QuasiTendsto (fun n ↦ T^[n] x₀) (hT.fixedPoint hX hcomp) := by
  refine QuasiTendsto.of_le_tendsto_zero hX.norm_nonneg
    (hT.norm_iterate_sub_fixedPoint_le hX hcomp x₀) ?_
  have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one hT.nonneg hT.lt_one
  simpa only [zero_mul] using hpow.mul_const (‖x₀ - hT.fixedPoint hX hcomp‖)

/-- Sharp single-factor *a priori* error estimate in the direct regime `K * c < 1` toward any
fixed point `p` (no completeness hypothesis required). -/
theorem IsQuasiContractingWith.apriori_norm_iterate_sub_le_of_isFixedPt
    (hT : IsQuasiContractingWith c T) (hX : IsQuasiNorm 𝕜 X K) (hKc : K * c < 1)
    {p : X} (hp : Function.IsFixedPt T p) (x₀ : X) (n : ℕ) :
    ‖T^[n] x₀ - p‖ ≤ K * c ^ n / (1 - K * c) * ‖T x₀ - x₀‖ := by
  have hKc_nn : 0 ≤ K * c := mul_nonneg hX.pos.le hT.nonneg
  have hstep : ∀ m : ℕ, ‖T^[n] x₀ - p‖ ≤
      K * c ^ n / (1 - K * c) * ‖T x₀ - x₀‖ + c ^ n * (K * c) ^ m * ‖x₀ - p‖ := fun m ↦ by
    have hrem : K ^ m * ‖T^[n + m] x₀ - p‖ ≤ c ^ n * (K * c) ^ m * ‖x₀ - p‖ := by
      calc K ^ m * ‖T^[n + m] x₀ - p‖
          ≤ K ^ m * (c ^ (n + m) * ‖x₀ - p‖) :=
            mul_le_mul_of_nonneg_left (hT.norm_iterate_sub_le_of_isFixedPt hp x₀ (n + m))
              (pow_nonneg hX.pos.le m)
        _ = c ^ n * (K * c) ^ m * ‖x₀ - p‖ := by rw [pow_add, mul_pow]; ring
    exact (hX.norm_sub_le_sum_add (fun j ↦ T^[j] x₀) p n m).trans
      (add_le_add (sum_quasi_iterate_le hT hX hKc x₀ n m) hrem)
  have hterm :
      Filter.Tendsto (fun m : ℕ ↦ c ^ n * (K * c) ^ m * ‖x₀ - p‖) Filter.atTop (𝓝 0) := by
    simpa only [mul_zero, zero_mul] using
      ((tendsto_pow_atTop_nhds_zero_of_lt_one hKc_nn hKc).const_mul (c ^ n)).mul_const ‖x₀ - p‖
  exact ge_of_tendsto (by simpa only [add_zero] using tendsto_const_nhds.add hterm)
    (Eventually.of_forall hstep)

/-- Sharp single-factor *a priori* error estimate in the direct regime `K * c < 1`:
`‖T^[n] x₀ - p‖ ≤ K * c ^ n / (1 - K * c) * ‖T x₀ - x₀‖`. -/
theorem IsQuasiContractingWith.apriori_norm_iterate_sub_fixedPoint_le
    (hT : IsQuasiContractingWith c T) (hX : IsQuasiNorm 𝕜 X K) (hcomp : IsQuasiComplete X)
    (hKc : K * c < 1) (x₀ : X) (n : ℕ) :
    ‖T^[n] x₀ - hT.fixedPoint hX hcomp‖ ≤ K * c ^ n / (1 - K * c) * ‖T x₀ - x₀‖ :=
  hT.apriori_norm_iterate_sub_le_of_isFixedPt hX hKc (hT.isFixedPt_fixedPoint hX hcomp) x₀ n

/-- Multi-step *a posteriori* error estimate in the direct regime `K * c < 1`: for all `n ≥ 1` and
`i : ℕ`, `‖T^[n + i - 1] x₀ - p‖ ≤ K * c ^ i / (1 - K * c) * ‖T^[n] x₀ - T^[n - 1] x₀‖`. -/
theorem IsQuasiContractingWith.norm_iterate_add_sub_one_sub_fixedPoint_le
    (hT : IsQuasiContractingWith c T) (hX : IsQuasiNorm 𝕜 X K) (hcomp : IsQuasiComplete X)
    (hKc : K * c < 1) (x₀ : X) {n : ℕ} (hn : 1 ≤ n) (i : ℕ) :
    ‖T^[n + i - 1] x₀ - hT.fixedPoint hX hcomp‖ ≤
      K * c ^ i / (1 - K * c) * ‖T^[n] x₀ - T^[n - 1] x₀‖ := by
  have h1 : i + (n - 1) = n + i - 1 := by omega
  have h2 : (n - 1).succ = n := Nat.sub_add_cancel hn
  have base := hT.apriori_norm_iterate_sub_fixedPoint_le hX hcomp hKc (T^[n - 1] x₀) i
  rwa [← Function.iterate_add_apply, h1, ← Function.iterate_succ_apply' T (n - 1) x₀, h2] at base

/-- Sharp single-factor *a posteriori* error estimate in the direct regime `K * c < 1`: for all
`n ≥ 1`, `‖T^[n] x₀ - p‖ ≤ K * c / (1 - K * c) * ‖T^[n] x₀ - T^[n - 1] x₀‖`. -/
theorem IsQuasiContractingWith.aposteriori_norm_iterate_sub_fixedPoint_le
    (hT : IsQuasiContractingWith c T) (hX : IsQuasiNorm 𝕜 X K) (hcomp : IsQuasiComplete X)
    (hKc : K * c < 1) (x₀ : X) {n : ℕ} (hn : 1 ≤ n) :
    ‖T^[n] x₀ - hT.fixedPoint hX hcomp‖ ≤
      K * c / (1 - K * c) * ‖T^[n] x₀ - T^[n - 1] x₀‖ := by
  simpa only [Nat.add_sub_cancel, pow_one] using
    hT.norm_iterate_add_sub_one_sub_fixedPoint_le hX hcomp hKc x₀ hn 1

/-- Negative witness: on any nontrivial `K`-quasi-normed space, `id` is not a quasi-contraction. -/
theorem not_isQuasiContractingWith_id [Nontrivial X] (hX : IsQuasiNorm 𝕜 X K) (c : ℝ) :
    ¬ IsQuasiContractingWith c (id : X → X) := by
  intro hT; obtain ⟨v, hv⟩ := exists_ne (0 : X)
  have hpos : 0 < ‖v‖ := (hX.norm_pos_iff v).mpr hv
  have hbound := hT.norm_sub_le v 0; simp only [id_eq, sub_zero] at hbound; nlinarith [hT.lt_one]

/-- Negative witness: on any nontrivial `K`-quasi-normed space, negation is not a contraction. -/
theorem not_isQuasiContractingWith_neg [Nontrivial X] (hX : IsQuasiNorm 𝕜 X K) (c : ℝ) :
    ¬ IsQuasiContractingWith c (fun x : X ↦ -x) := by
  intro hT; obtain ⟨v, hv⟩ := exists_ne (0 : X)
  have hpos : 0 < ‖v‖ := (hX.norm_pos_iff v).mpr hv
  have hbound := hT.norm_sub_le v 0; simp only [neg_zero, sub_zero, hX.norm_neg] at hbound
  nlinarith [hT.lt_one]

end QuasiBanachContractionPrinciple

/-! ### Section 4: Non-normable `K = 2` quasi-Banach space witness `EllHalfTwo` ($\ell^{1/2}_2$) -/

/-- The two-dimensional real quasi-Banach space $\ell^{1/2}_2 = (\mathbb{R}^2, \|\cdot\|_{1/2})$
equipped with `‖(a, b)‖ = (√|a| + √|b|)²` and optimal quasi-triangle modulus `K = 2`. -/
@[ext]
structure EllHalfTwo where
  /-- First real coordinate. -/
  fst : ℝ
  /-- Second real coordinate. -/
  snd : ℝ

namespace EllHalfTwo

/-- Zero vector `(0, 0)` of `EllHalfTwo`. -/
instance : Zero EllHalfTwo := ⟨⟨0, 0⟩⟩

/-- Coordinatewise addition on `EllHalfTwo`. -/
instance : Add EllHalfTwo := ⟨fun p q ↦ ⟨p.fst + q.fst, p.snd + q.snd⟩⟩

/-- Coordinatewise negation on `EllHalfTwo`. -/
instance : Neg EllHalfTwo := ⟨fun p ↦ ⟨-p.fst, -p.snd⟩⟩

/-- Coordinatewise subtraction on `EllHalfTwo`. -/
instance : Sub EllHalfTwo := ⟨fun p q ↦ ⟨p.fst - q.fst, p.snd - q.snd⟩⟩

/-- Coordinatewise real scalar multiplication on `EllHalfTwo`. -/
instance : SMul ℝ EllHalfTwo := ⟨fun c p ↦ ⟨c * p.fst, c * p.snd⟩⟩

/-- Additive commutative group structure on `EllHalfTwo`. -/
instance : AddCommGroup EllHalfTwo where
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc _ _ _ := by ext <;> exact add_assoc _ _ _
  zero_add _ := by ext <;> exact zero_add _
  add_zero _ := by ext <;> exact add_zero _
  add_comm _ _ := by ext <;> exact add_comm _ _
  neg_add_cancel _ := by ext <;> exact neg_add_cancel _
  sub_eq_add_neg _ _ := by ext <;> exact sub_eq_add_neg _ _

/-- Real vector space structure on `EllHalfTwo`. -/
instance : Module ℝ EllHalfTwo where
  one_smul _ := by ext <;> exact one_mul _
  mul_smul _ _ _ := by ext <;> exact mul_assoc _ _ _
  smul_zero _ := by ext <;> exact mul_zero _
  smul_add _ _ _ := by ext <;> exact mul_add _ _ _
  add_smul _ _ _ := by ext <;> exact add_mul _ _ _
  zero_smul _ := by ext <;> exact zero_mul _

@[simp, grind =] theorem zero_fst : (0 : EllHalfTwo).fst = 0 := rfl

@[simp, grind =] theorem zero_snd : (0 : EllHalfTwo).snd = 0 := rfl

@[simp, grind =] theorem add_fst (p q : EllHalfTwo) : (p + q).fst = p.fst + q.fst := rfl

@[simp, grind =] theorem add_snd (p q : EllHalfTwo) : (p + q).snd = p.snd + q.snd := rfl

@[simp, grind =] theorem neg_fst (p : EllHalfTwo) : (-p).fst = -p.fst := rfl

@[simp, grind =] theorem neg_snd (p : EllHalfTwo) : (-p).snd = -p.snd := rfl

@[simp, grind =] theorem sub_fst (p q : EllHalfTwo) : (p - q).fst = p.fst - q.fst := rfl

@[simp, grind =] theorem sub_snd (p q : EllHalfTwo) : (p - q).snd = p.snd - q.snd := rfl

@[simp, grind =] theorem smul_fst (c : ℝ) (p : EllHalfTwo) : (c • p).fst = c * p.fst := rfl

@[simp, grind =] theorem smul_snd (c : ℝ) (p : EllHalfTwo) : (c • p).snd = c * p.snd := rfl

/-- First standard basis vector `(1, 0)` of `EllHalfTwo`. -/
def e₁ : EllHalfTwo := ⟨1, 0⟩

/-- Second standard basis vector `(0, 1)` of `EllHalfTwo`. -/
def e₂ : EllHalfTwo := ⟨0, 1⟩

@[simp, grind =] theorem e₁_fst : e₁.fst = 1 := rfl

@[simp, grind =] theorem e₁_snd : e₁.snd = 0 := rfl

@[simp, grind =] theorem e₂_fst : e₂.fst = 0 := rfl

@[simp, grind =] theorem e₂_snd : e₂.snd = 1 := rfl

/-- `EllHalfTwo` is nontrivial (`e₁ ≠ 0`). -/
instance : Nontrivial EllHalfTwo := ⟨⟨e₁, 0, fun h ↦ one_ne_zero (congrArg fst h)⟩⟩

/-- The $\ell^{1/2}_2$ quasi-norm `‖p‖ = (√|p.fst| + √|p.snd|)²`. -/
noncomputable instance : Norm EllHalfTwo where
  norm p := (Real.sqrt |p.fst| + Real.sqrt |p.snd|) ^ 2

theorem norm_def (p : EllHalfTwo) : ‖p‖ = (Real.sqrt |p.fst| + Real.sqrt |p.snd|) ^ 2 := rfl

@[simp, grind =] theorem norm_zero : ‖(0 : EllHalfTwo)‖ = 0 := by simp [norm_def]

@[simp, grind =] theorem norm_e₁ : ‖e₁‖ = 1 := by simp [norm_def]

@[simp, grind =] theorem norm_e₂ : ‖e₂‖ = 1 := by simp [norm_def]

@[simp, grind =] theorem norm_e₁_add_e₂ : ‖e₁ + e₂‖ = 4 := by
  rw [norm_def, add_fst, add_snd, e₁_fst, e₁_snd, e₂_fst, e₂_snd]; norm_num

/-- First coordinate comparison: `|p.fst| ≤ ‖p‖`. -/
theorem abs_fst_le_norm (p : EllHalfTwo) : |p.fst| ≤ ‖p‖ := by
  rw [norm_def]
  nlinarith [Real.sqrt_nonneg |p.fst|, Real.sqrt_nonneg |p.snd|, Real.sq_sqrt (abs_nonneg p.fst)]

/-- Second coordinate comparison: `|p.snd| ≤ ‖p‖`. -/
theorem abs_snd_le_norm (p : EllHalfTwo) : |p.snd| ≤ ‖p‖ := by
  rw [norm_def]
  nlinarith [Real.sqrt_nonneg |p.fst|, Real.sqrt_nonneg |p.snd|, Real.sq_sqrt (abs_nonneg p.snd)]

/-- Upper comparison against the `ℓ¹` norm: `‖p‖ ≤ 2 * (|p.fst| + |p.snd|)`. -/
theorem norm_le_two_mul_add_abs (p : EllHalfTwo) : ‖p‖ ≤ 2 * (|p.fst| + |p.snd|) := by
  rw [norm_def]
  nlinarith [sq_nonneg (Real.sqrt |p.fst| - Real.sqrt |p.snd|),
    Real.sq_sqrt (abs_nonneg p.fst), Real.sq_sqrt (abs_nonneg p.snd)]

private lemma sqrt_abs_add_le (x y : ℝ) : Real.sqrt |x + y| ≤ Real.sqrt |x| + Real.sqrt |y| := by
  refine (Real.sqrt_le_sqrt (abs_add_le x y)).trans ?_
  rw [Real.sqrt_le_left (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
  nlinarith [Real.sq_sqrt (abs_nonneg x), Real.sq_sqrt (abs_nonneg y),
    mul_nonneg (Real.sqrt_nonneg |x|) (Real.sqrt_nonneg |y|)]

end EllHalfTwo

/-- `EllHalfTwo` ($\ell^{1/2}_2$) is a `2`-quasi-normed real vector space. -/
theorem isQuasiNorm_ellHalfTwo : IsQuasiNorm ℝ EllHalfTwo 2 := by
  refine ⟨by norm_num, fun p ↦ sq_nonneg _, fun p ↦ ?_, fun c p ↦ ?_, fun p q ↦ ?_⟩
  · rw [EllHalfTwo.norm_def, sq_eq_zero_iff]
    refine ⟨fun h ↦ ?_, by rintro rfl; simp⟩
    have h1 : Real.sqrt |p.fst| = 0 :=
      le_antisymm (by linarith [Real.sqrt_nonneg |p.snd|]) (Real.sqrt_nonneg _)
    have h2 : Real.sqrt |p.snd| = 0 :=
      le_antisymm (by linarith [Real.sqrt_nonneg |p.fst|]) (Real.sqrt_nonneg _)
    exact EllHalfTwo.ext (abs_eq_zero.mp ((Real.sqrt_eq_zero (abs_nonneg _)).mp h1))
      (abs_eq_zero.mp ((Real.sqrt_eq_zero (abs_nonneg _)).mp h2))
  · rw [EllHalfTwo.norm_def, EllHalfTwo.norm_def, EllHalfTwo.smul_fst, EllHalfTwo.smul_snd,
      abs_mul, abs_mul, Real.sqrt_mul (abs_nonneg c), Real.sqrt_mul (abs_nonneg c),
      ← mul_add, mul_pow, Real.sq_sqrt (abs_nonneg c), Real.norm_eq_abs]
  · rw [EllHalfTwo.norm_def, EllHalfTwo.norm_def, EllHalfTwo.norm_def,
      EllHalfTwo.add_fst, EllHalfTwo.add_snd]
    set s : ℝ := Real.sqrt |p.fst| + Real.sqrt |p.snd|
    set t : ℝ := Real.sqrt |q.fst| + Real.sqrt |q.snd|
    have hsum : Real.sqrt |p.fst + q.fst| + Real.sqrt |p.snd + q.snd| ≤ s + t := by
      linarith [EllHalfTwo.sqrt_abs_add_le p.fst q.fst, EllHalfTwo.sqrt_abs_add_le p.snd q.snd]
    have hsq1 : (Real.sqrt |p.fst + q.fst| + Real.sqrt |p.snd + q.snd|) ^ 2 ≤ (s + t) ^ 2 :=
      pow_le_pow_left₀ (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) hsum 2
    nlinarith [sq_nonneg (s - t)]

/-- Sharpness of `K = 2` on `EllHalfTwo`: no `K < 2` satisfies `IsQuasiNorm ℝ EllHalfTwo K`. -/
theorem not_isQuasiNorm_ellHalfTwo_of_lt_two {K : ℝ} (hK : K < 2) :
    ¬ IsQuasiNorm ℝ EllHalfTwo K := by
  intro h; have hle := h.norm_add_le EllHalfTwo.e₁ EllHalfTwo.e₂
  rw [EllHalfTwo.norm_e₁_add_e₂, EllHalfTwo.norm_e₁, EllHalfTwo.norm_e₂] at hle; linarith

/-- `EllHalfTwo` ($\ell^{1/2}_2$) is sequentially quasi-complete (`IsQuasiComplete`), hence a
genuine non-normable `K = 2` quasi-Banach space. -/
theorem isQuasiComplete_ellHalfTwo : IsQuasiComplete EllHalfTwo := by
  intro u hu
  have hc : ∀ (f : EllHalfTwo → ℝ), (∀ p, |f p| ≤ ‖p‖) → (∀ p q, f (p - q) = f p - f q) →
      CauchySeq (fun n ↦ f (u n)) := fun f hf hsub ↦ Metric.cauchySeq_iff.mpr fun ε hε ↦ by
    obtain ⟨N, hN⟩ := hu ε hε
    exact ⟨N, fun m hm n hn ↦ by
      rw [Real.dist_eq, ← hsub]; exact (hf (u m - u n)).trans_lt (hN m hm n hn)⟩
  obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete
    (hc EllHalfTwo.fst EllHalfTwo.abs_fst_le_norm EllHalfTwo.sub_fst)
  obtain ⟨b, hb⟩ := cauchySeq_tendsto_of_complete
    (hc EllHalfTwo.snd EllHalfTwo.abs_snd_le_norm EllHalfTwo.sub_snd)
  refine ⟨⟨a, b⟩, QuasiTendsto.of_le_tendsto_zero isQuasiNorm_ellHalfTwo.norm_nonneg
    (fun n ↦ EllHalfTwo.norm_le_two_mul_add_abs (u n - ⟨a, b⟩)) ?_⟩
  have ha' : Filter.Tendsto (fun n ↦ |(u n).fst - a|) Filter.atTop (𝓝 0) := by
    simpa only [Real.norm_eq_abs] using tendsto_iff_norm_sub_tendsto_zero.mp ha
  have hb' : Filter.Tendsto (fun n ↦ |(u n).snd - b|) Filter.atTop (𝓝 0) := by
    simpa only [Real.norm_eq_abs] using tendsto_iff_norm_sub_tendsto_zero.mp hb
  simpa only [add_zero, mul_zero, EllHalfTwo.sub_fst, EllHalfTwo.sub_snd] using
    (ha'.add hb').const_mul 2

private lemma isQuasiContractingWith_ellHalfTwo_affine {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) :
    IsQuasiContractingWith c (fun z : EllHalfTwo ↦ c • z + EllHalfTwo.e₁) := by
  refine ⟨hc0, hc1, fun x y ↦ ?_⟩
  rw [show (c • x + EllHalfTwo.e₁) - (c • y + EllHalfTwo.e₁) = c • (x - y) by module,
    isQuasiNorm_ellHalfTwo.norm_smul, Real.norm_eq_abs, abs_of_nonneg hc0]

/-- Direct-regime contraction witness on `EllHalfTwo` (`c = 1/4`, `K * c = 1/2 < 1`). -/
theorem isQuasiContractingWith_ellHalfTwo_quarter :
    IsQuasiContractingWith (1 / 4 : ℝ) (fun z : EllHalfTwo ↦ (1 / 4 : ℝ) • z + EllHalfTwo.e₁) :=
  isQuasiContractingWith_ellHalfTwo_affine (by norm_num) (by norm_num)

/-- Exact fixed point of `z ↦ (1 / 4) • z + e₁` in `EllHalfTwo` is `(4 / 3) • e₁`. -/
theorem fixedPoint_ellHalfTwo_quarter :
    isQuasiContractingWith_ellHalfTwo_quarter.fixedPoint
      isQuasiNorm_ellHalfTwo isQuasiComplete_ellHalfTwo = (4 / 3 : ℝ) • EllHalfTwo.e₁ :=
  (isQuasiContractingWith_ellHalfTwo_quarter.eq_fixedPoint_of_isFixedPt
    isQuasiNorm_ellHalfTwo isQuasiComplete_ellHalfTwo (by
      change (1 / 4 : ℝ) • ((4 / 3 : ℝ) • EllHalfTwo.e₁) + EllHalfTwo.e₁ = _
      ext <;> simp; norm_num)).symm

/-- Beyond-direct-regime contraction witness on `EllHalfTwo` (`c = 3/4`, `K * c = 3/2 > 1`),
exercising the full arbitrary-modulus contraction principle outside `K * c < 1`. -/
theorem isQuasiContractingWith_ellHalfTwo_three_fourths :
    IsQuasiContractingWith (3 / 4 : ℝ) (fun z : EllHalfTwo ↦ (3 / 4 : ℝ) • z + EllHalfTwo.e₁) :=
  isQuasiContractingWith_ellHalfTwo_affine (by norm_num) (by norm_num)

/-- Exact fixed point of `z ↦ (3 / 4) • z + e₁` in `EllHalfTwo` is `4 • e₁`
(outside the direct regime since `2 * (3 / 4) = 3 / 2 > 1`). -/
theorem fixedPoint_ellHalfTwo_three_fourths :
    isQuasiContractingWith_ellHalfTwo_three_fourths.fixedPoint
      isQuasiNorm_ellHalfTwo isQuasiComplete_ellHalfTwo = (4 : ℝ) • EllHalfTwo.e₁ :=
  (isQuasiContractingWith_ellHalfTwo_three_fourths.eq_fixedPoint_of_isFixedPt
    isQuasiNorm_ellHalfTwo isQuasiComplete_ellHalfTwo (by
      change (3 / 4 : ℝ) • ((4 : ℝ) • EllHalfTwo.e₁) + EllHalfTwo.e₁ = _
      ext <;> simp; norm_num)).symm

/-- Negative witness on `EllHalfTwo`: the identity map is not a quasi-contraction. -/
theorem not_isQuasiContractingWith_id_ellHalfTwo (c : ℝ) :
    ¬ IsQuasiContractingWith c (id : EllHalfTwo → EllHalfTwo) :=
  not_isQuasiContractingWith_id isQuasiNorm_ellHalfTwo c

/-- Negative witness on `EllHalfTwo`: the reflection `z ↦ -z` is not a quasi-contraction. -/
theorem not_isQuasiContractingWith_neg_ellHalfTwo (c : ℝ) :
    ¬ IsQuasiContractingWith c (fun z : EllHalfTwo ↦ -z) :=
  not_isQuasiContractingWith_neg isQuasiNorm_ellHalfTwo c

end NormedSpace
