module

public import PaperLib.NumericalAnalysis.TimeIntegration.NonuniformCaputoL1
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Fractional L1 Caputo Time-Stepping Operators, Discrete Coercivity, and Complementary Kernels

Reusable numerical-analysis theory for the L1 approximation of the Caputo fractional derivative
${}_C D_{t_{n_0}}^\beta$ ($\beta \in (0, 1)$) on arbitrary strictly increasing time grids
$t : \mathbb{N} \to \mathbb{R}$, building on the canonical definitions and properties in
`PaperLib.NumericalAnalysis.TimeIntegration.NonuniformCaputoL1`:

1. **Mesh steps and L1 quadrature weights** (`l1Step`, `l1MeshWeight`): wrappers around
   `gridStep` and `l1Kernel`, subinterval-average integral formula, diagonal closed form,
   positivity, reciprocal-Gamma bounds, and monotonicity.
2. **Discrete L1 Caputo operator and coercivity** (`l1CaputoDiff`): wrapper around
   `l1CaputoFrom`, linearity, prefix congruence, affine exactness, inner-product coercivity,
   Huang–An–Chen norm-Caputo inequality, and the Euclidean $\ell^2$ vector bound.
3. **Complementary discrete kernels** (`l1CompKernelP`, `l1CompKernelG`): Liao–McLean–Zhang /
   Chen–Huang–Stynes kernels, exact duality, two-sided discrete inversion, forward recurrence
   for $G_{n,j}$, and sharp pointwise kernel bounds.
4. **Barrier bounds, comparison, and Kopteva stability**: Chebyshev-integral lower bound
   $\mathcal{D}_N^\beta((t - t_{n_0})^\beta)^j \ge \Gamma(1 + \beta)$, global kernel sum bound,
   discrete comparison principle, Kopteva stability, and uniform-grid sharpness witnesses.

## Main declarations

- `NumericalAnalysis.l1Step`, `l1Step_def`, `l1Step_pos`, `l1MeshWeight`, `l1MeshWeight_def`,
  `l1MeshWeight_eq_integral`, `l1MeshWeight_self`, `l1MeshWeight_pos`, `l1MeshWeight_ge_div_gamma`,
  `l1MeshWeight_le_div_gamma`, `l1MeshWeight_lt_div_gamma`, `l1MeshWeight_mono`,
  `l1MeshWeight_strictMono`.
- `NumericalAnalysis.l1CaputoDiff`, `l1CaputoDiff_def`, `l1CaputoDiff_add`, `l1CaputoDiff_smul`,
  `l1CaputoDiff_sub`, `l1CaputoDiff_neg`, `l1CaputoDiff_const`, `l1CaputoDiff_congr`,
  `l1CaputoDiff_affine`, `inner_l1CaputoDiff_self_ge`, `l1CaputoDiff_norm_mul_norm_le`,
  `l1CaputoDiff_sqrt_sum_sq_le`.
- `NumericalAnalysis.l1CompKernelP`, `l1CompKernelP_self`, `l1CompKernelP_rec`,
  `l1CompKernelP_nonneg`, `l1CompKernelP_pos`, `sum_l1CompKernelP_mul_l1MeshWeight`,
  `l1CompKernelP_le`, `sum_l1CompKernelP_smul_l1CaputoDiff`,
  `sum_l1CompKernelP_mul_l1CaputoDiff`, `l1CaputoDiff_l1CompKernelP`,
  `l1CaputoDiff_sum_l1CompKernelP`.
- `NumericalAnalysis.l1CompKernelG`, `l1CompKernelG_def`, `l1CompKernelG_self`,
  `mul_l1CompKernelG_eq_l1CompKernelP`, `l1CaputoDiff_sum_l1CompKernelG`, `l1CompKernelG_rec`.
- `NumericalAnalysis.l1CaputoDiff_rpow_ge`, `sum_l1CompKernelP_le`, `le_of_l1CaputoDiff_le`,
  `kopteva_l1_stability_max`, `kopteva_l1_stability_of_nonneg`, `kopteva_l1_stability`,
  `kopteva_l1_stability_sub`.

## Formalization Notes

None.

## References

* Dakang Cen, Caixia Ou, Seakweng Vong, Zhibo Wang, *Some new numerical schemes for delay
  sub-diffusion equations via the idea of symmetry*, arXiv:2609.33406 (2026) (source licensed
  under CC BY 4.0).
-/

public section

open MeasureTheory Set
open scoped InnerProductSpace

namespace NumericalAnalysis

/-! ### Private Summation Helpers -/

section PrivateHelpers

private lemma sum_Icc_sub_pred {E : Type*} [AddCommGroup E] (f : ℕ → E) {n₀ n : ℕ}
    (hn : n₀ ≤ n) :
    ∑ k ∈ Finset.Icc (n₀ + 1) n, (f k - f (k - 1)) = f n - f n₀ := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ m _ ih =>
    have hIcc : Finset.Icc (n₀ + 1) (m + 1) = insert (m + 1) (Finset.Icc (n₀ + 1) m) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp), ih, Nat.add_sub_cancel]; abel

private lemma sum_Icc_Icc_swap {M : Type*} [AddCommMonoid M] (n₀ n : ℕ)
    (F : ℕ → ℕ → M) :
    ∑ j ∈ Finset.Icc (n₀ + 1) n, ∑ k ∈ Finset.Icc (n₀ + 1) j, F j k =
      ∑ k ∈ Finset.Icc (n₀ + 1) n, ∑ j ∈ Finset.Icc k n, F j k := by
  rw [Finset.sum_congr rfl fun j hj ↦ show ∑ k ∈ Finset.Icc (n₀ + 1) j, F j k =
      ∑ k ∈ Finset.Icc (n₀ + 1) n, if k ≤ j then F j k else 0 from by
    have := (Finset.mem_Icc.mp hj).2; rw [← Finset.sum_filter]
    exact Finset.sum_congr (by ext k; simp only [Finset.mem_filter, Finset.mem_Icc]; omega)
      fun _ _ ↦ rfl, Finset.sum_comm]
  exact (Finset.sum_congr rfl fun k hk ↦ show ∑ j ∈ Finset.Icc k n, F j k =
      ∑ j ∈ Finset.Icc (n₀ + 1) n, if k ≤ j then F j k else 0 from by
    have := (Finset.mem_Icc.mp hk).1; rw [← Finset.sum_filter]
    exact Finset.sum_congr (by ext j; simp only [Finset.mem_filter, Finset.mem_Icc]; omega)
      fun _ _ ↦ rfl).symm

end PrivateHelpers

/-! ### 1. Mesh Steps and L1 Quadrature Weights -/

section L1Weights

/-- Mesh step size $\rho_k = t_k - t_{k-1}$ for $k \in \mathbb{N}$ (returning $0$ at $k = 0$). -/
@[expose] def l1Step (t : ℕ → ℝ) (k : ℕ) : ℝ := gridStep t k

lemma l1Step_def (t : ℕ → ℝ) (k : ℕ) : l1Step t k = t k - t (k - 1) := rfl

@[simp, grind =]
lemma l1Step_zero (t : ℕ → ℝ) : l1Step t 0 = 0 := gridStep_zero t

@[simp, grind =]
lemma l1Step_succ (t : ℕ → ℝ) (k : ℕ) : l1Step t (k + 1) = t (k + 1) - t k := rfl

/-- Characterization of `StrictMonoOn t (Set.Ici n₀)` via `t m < t (m + 1)` for `m ≥ n₀`. -/
theorem strictMonoOn_Ici_iff_lt_succ {t : ℕ → ℝ} {n₀ : ℕ} :
    StrictMonoOn t (Set.Ici n₀) ↔ ∀ m, n₀ ≤ m → t m < t (m + 1) := by
  refine ⟨fun ht m hm ↦ ht (Set.mem_Ici.mpr hm) (Set.mem_Ici.mpr (Nat.le_succ_of_le hm))
    (Nat.lt_succ_self m), fun h a ha b hb hab ↦ ?_⟩
  have ha0 : n₀ ≤ a := Set.mem_Ici.mp ha
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hab
  clear hb hab
  induction d with
  | zero => exact h a ha0
  | succ d ih => exact lt_trans ih (h (a + d + 1) (by omega))

/-- Every mesh step `l1Step t k` for `n₀ < k` is strictly positive on a strictly increasing grid
on `Set.Ici n₀`. -/
theorem l1Step_pos {t : ℕ → ℝ} {n₀ k : ℕ} (ht : StrictMonoOn t (Set.Ici n₀))
    (hk : n₀ < k) :
    0 < l1Step t k :=
  gridStep_pos_on ht hk

/-- The L1 Caputo quadrature weight $A_{n-k}^{(n)}$ at time level $n$ and step index $k$:
$$A_{n-k}^{(n)} = \frac{(t_n - t_{k-1})^{1-\beta} - (t_n - t_k)^{1-\beta}}
  {\Gamma(2 - \beta)(t_k - t_{k-1})}.$$ -/
@[expose] noncomputable def l1MeshWeight (t : ℕ → ℝ) (β : ℝ) (n k : ℕ) : ℝ :=
  l1Kernel β t n k

lemma l1MeshWeight_def (t : ℕ → ℝ) (β : ℝ) (n k : ℕ) :
    l1MeshWeight t β n k = ((t n - t (k - 1)) ^ (1 - β) - (t n - t k) ^ (1 - β)) /
      (Real.Gamma (2 - β) * (t k - t (k - 1))) := by
  rw [l1MeshWeight, l1Kernel_def, rlKernel_def, rlKernel_def, gridStep_def,
    show (2 : ℝ) - β - 1 = 1 - β by ring, div_sub_div_same, div_div]

@[simp, grind =]
lemma l1MeshWeight_zero_right (t : ℕ → ℝ) (β : ℝ) (n : ℕ) : l1MeshWeight t β n 0 = 0 :=
  l1Kernel_zero_right β t n

/-- Integral representation of `l1MeshWeight` for `β < 1` and `n₀ < k`:
`l1MeshWeight t β n k = (1 / (Γ(1 - β) * (t k - t (k - 1)))) *`
`∫ z in t (k - 1)..t k, (t n - z) ^ (-β)`. -/
theorem l1MeshWeight_eq_integral {t : ℕ → ℝ} {β : ℝ} (hβ1 : β < 1) {n₀ k : ℕ}
    (_ht : StrictMonoOn t (Set.Ici n₀)) (_hk : n₀ < k) (n : ℕ) :
    l1MeshWeight t β n k = (1 / (Real.Gamma (1 - β) * (t k - t (k - 1)))) *
      ∫ z in t (k - 1)..t k, (t n - z) ^ (-β) := by
  rw [l1MeshWeight, l1Kernel_eq_integral hβ1 t n k, gridStep_def]
  simp_rw [rlKernel_def, show (1 : ℝ) - β - 1 = -β by ring, intervalIntegral.integral_div]
  rw [div_div]
  ring

/-- Closed-form diagonal L1 weight for `β < 1` and `t (n - 1) < t n`:
`l1MeshWeight t β n n = (t n - t (n - 1)) ^ (-β) / Real.Gamma (2 - β)`. -/
theorem l1MeshWeight_self {t : ℕ → ℝ} {β : ℝ} (hβ1 : β < 1) {n : ℕ}
    (htn : t (n - 1) < t n) :
    l1MeshWeight t β n n = (t n - t (n - 1)) ^ (-β) / Real.Gamma (2 - β) :=
  l1Kernel_diag_of_lt hβ1 htn

/-- Strict positivity of every L1 weight `l1MeshWeight t β n k` for `β < 1` and
`n₀ < k ≤ n`. -/
theorem l1MeshWeight_pos {t : ℕ → ℝ} {β : ℝ} (hβ1 : β < 1) {n₀ k n : ℕ}
    (ht : StrictMonoOn t (Set.Ici n₀)) (hk : n₀ < k) (hkn : k ≤ n) :
    0 < l1MeshWeight t β n k :=
  l1Kernel_pos_on hβ1 ht hk hkn

/-- Lower bound `(t n - t (k - 1)) ^ (-β) / Real.Gamma (1 - β) ≤ l1MeshWeight t β n k` for
`0 ≤ β < 1` and `n₀ < k ≤ n`. -/
theorem l1MeshWeight_ge_div_gamma {t : ℕ → ℝ} {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    {n₀ k n : ℕ} (ht : StrictMonoOn t (Set.Ici n₀)) (hk : n₀ < k) (hkn : k ≤ n) :
    (t n - t (k - 1)) ^ (-β) / Real.Gamma (1 - β) ≤ l1MeshWeight t β n k := by
  simpa only [l1MeshWeight, rlKernel_def, show (1 : ℝ) - β - 1 = -β by ring] using
    rlKernel_le_l1Kernel hβ0 hβ1 ht hk hkn

/-- Upper bound `l1MeshWeight t β n k ≤ (t n - t k) ^ (-β) / Real.Gamma (1 - β)` for
`0 ≤ β < 1` and `n₀ < k < n`. -/
theorem l1MeshWeight_le_div_gamma {t : ℕ → ℝ} {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    {n₀ k n : ℕ} (ht : StrictMonoOn t (Set.Ici n₀)) (hk : n₀ < k) (hkn : k < n) :
    l1MeshWeight t β n k ≤ (t n - t k) ^ (-β) / Real.Gamma (1 - β) := by
  simpa only [l1MeshWeight, rlKernel_def, show (1 : ℝ) - β - 1 = -β by ring] using
    l1Kernel_le_rlKernel hβ0 hβ1 ht hk hkn

/-- Strict upper bound `l1MeshWeight t β n k < (t n - t k) ^ (-β) / Real.Gamma (1 - β)` for
`0 < β < 1` and `n₀ < k < n`. -/
theorem l1MeshWeight_lt_div_gamma {t : ℕ → ℝ} {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    {n₀ k n : ℕ} (ht : StrictMonoOn t (Set.Ici n₀)) (hk : n₀ < k) (hkn : k < n) :
    l1MeshWeight t β n k < (t n - t k) ^ (-β) / Real.Gamma (1 - β) := by
  simpa only [l1MeshWeight, rlKernel_def, show (1 : ℝ) - β - 1 = -β by ring] using
    l1Kernel_lt_rlKernel hβ0 hβ1 ht hk hkn

/-- Monotonicity `l1MeshWeight t β n k ≤ l1MeshWeight t β n (k + 1)` for `0 ≤ β < 1`,
`n₀ < k`, `k + 1 ≤ n`. -/
theorem l1MeshWeight_mono {t : ℕ → ℝ} {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    {n₀ k n : ℕ} (ht : StrictMonoOn t (Set.Ici n₀)) (hk : n₀ < k) (hkn : k + 1 ≤ n) :
    l1MeshWeight t β n k ≤ l1MeshWeight t β n (k + 1) :=
  l1Kernel_mono_on hβ0 hβ1 ht hk hkn

/-- Strict monotonicity `l1MeshWeight t β n k < l1MeshWeight t β n (k + 1)` for `0 < β < 1`,
`n₀ < k`, `k + 1 ≤ n`. -/
theorem l1MeshWeight_strictMono {t : ℕ → ℝ} {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    {n₀ k n : ℕ} (ht : StrictMonoOn t (Set.Ici n₀)) (hk : n₀ < k) (hkn : k + 1 ≤ n) :
    l1MeshWeight t β n k < l1MeshWeight t β n (k + 1) :=
  l1Kernel_strictMono_on hβ0 hβ1 ht hk hkn

end L1Weights

/-! ### 2. Discrete L1 Caputo Operator and Coercivity Inequalities -/

section L1CaputoOperator

section ModuleE

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Discrete L1 Caputo fractional difference operator at grid node `n` starting from base index
`n₀`: $\mathcal{D}_N^\beta v^n = \sum_{k = n_0 + 1}^n A_{n-k}^{(n)} \cdot (v_k - v_{k-1})$. -/
@[expose] noncomputable def l1CaputoDiff
    (t : ℕ → ℝ) (β : ℝ) (n₀ : ℕ) (v : ℕ → E) (n : ℕ) : E :=
  l1CaputoFrom β t n₀ v n

lemma l1CaputoDiff_def (t : ℕ → ℝ) (β : ℝ) (n₀ : ℕ) (v : ℕ → E) (n : ℕ) :
    l1CaputoDiff t β n₀ v n =
      ∑ k ∈ Finset.Icc (n₀ + 1) n, l1MeshWeight t β n k • (v k - v (k - 1)) := rfl

@[simp, grind =]
lemma l1CaputoDiff_of_le (t : ℕ → ℝ) (β : ℝ) {n₀ n : ℕ} (hn : n ≤ n₀)
    (v : ℕ → E) :
    l1CaputoDiff t β n₀ v n = 0 :=
  l1CaputoFrom_of_le β t hn v

@[grind =]
lemma l1CaputoDiff_self (t : ℕ → ℝ) (β : ℝ) (n₀ : ℕ) (v : ℕ → E) :
    l1CaputoDiff t β n₀ v n₀ = 0 :=
  l1CaputoFrom_self β t n₀ v

@[simp, grind =]
lemma l1CaputoDiff_zero (t : ℕ → ℝ) (β : ℝ) (n₀ n : ℕ) :
    l1CaputoDiff t β n₀ (0 : ℕ → E) n = 0 :=
  l1CaputoFrom_zero β t n₀ n

/-- Additivity of `l1CaputoDiff`. -/
theorem l1CaputoDiff_add (t : ℕ → ℝ) (β : ℝ) (n₀ : ℕ) (v w : ℕ → E) (n : ℕ) :
    l1CaputoDiff t β n₀ (v + w) n = l1CaputoDiff t β n₀ v n + l1CaputoDiff t β n₀ w n :=
  l1CaputoFrom_add β t n₀ v w n

/-- Scalar homogeneity of `l1CaputoDiff`. -/
theorem l1CaputoDiff_smul (t : ℕ → ℝ) (β : ℝ) (n₀ : ℕ) (r : ℝ)
    (v : ℕ → E) (n : ℕ) :
    l1CaputoDiff t β n₀ (r • v) n = r • l1CaputoDiff t β n₀ v n :=
  l1CaputoFrom_smul β t n₀ r v n

/-- Negation linearity of `l1CaputoDiff`. -/
theorem l1CaputoDiff_neg (t : ℕ → ℝ) (β : ℝ) (n₀ : ℕ) (v : ℕ → E) (n : ℕ) :
    l1CaputoDiff t β n₀ (-v) n = -l1CaputoDiff t β n₀ v n :=
  l1CaputoFrom_neg β t n₀ v n

/-- Subtraction linearity of `l1CaputoDiff`. -/
theorem l1CaputoDiff_sub (t : ℕ → ℝ) (β : ℝ) (n₀ : ℕ) (v w : ℕ → E) (n : ℕ) :
    l1CaputoDiff t β n₀ (v - w) n = l1CaputoDiff t β n₀ v n - l1CaputoDiff t β n₀ w n :=
  l1CaputoFrom_sub β t n₀ v w n

/-- `l1CaputoDiff` annihilates constant sequences. -/
@[simp]
theorem l1CaputoDiff_const (t : ℕ → ℝ) (β : ℝ) (n₀ : ℕ) (c : E) (n : ℕ) :
    l1CaputoDiff t β n₀ (fun _ ↦ c) n = 0 :=
  l1CaputoFrom_const β t n₀ c n

/-- Prefix congruence: `l1CaputoDiff t β n₀ v n` depends only on `v` on `Finset.Icc n₀ n`. -/
theorem l1CaputoDiff_congr (t : ℕ → ℝ) (β : ℝ) {n₀ n : ℕ} {v w : ℕ → E}
    (hvw : ∀ k ∈ Finset.Icc n₀ n, v k = w k) :
    l1CaputoDiff t β n₀ v n = l1CaputoDiff t β n₀ w n :=
  l1CaputoFrom_congr β t hvw

end ModuleE

/-- Exact evaluation of `l1CaputoDiff` on affine functions `k ↦ c * t k + d` for `β < 1` and
`n₀ ≤ n`. -/
theorem l1CaputoDiff_affine {t : ℕ → ℝ} {β : ℝ} (hβ1 : β < 1) {n₀ n : ℕ}
    (hn : n₀ ≤ n) (c d : ℝ) :
    l1CaputoDiff t β n₀ (fun k ↦ c * t k + d) n =
      c * (t n - t n₀) ^ (1 - β) / Real.Gamma (2 - β) :=
  l1CaputoFrom_affine hβ1 hn c d

section Coercivity

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Alikhanov-type discrete coercivity of `l1CaputoDiff` in any real inner product space `H`:
$\frac{1}{2} \mathcal{D}_N^\beta (\|v\|^2)^n \le \langle \mathcal{D}_N^\beta v^n, v^n \rangle$. -/
theorem inner_l1CaputoDiff_self_ge {t : ℕ → ℝ} {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    {n₀ n : ℕ} (ht : StrictMonoOn t (Set.Ici n₀)) (v : ℕ → H) :
    (1 / 2 : ℝ) * l1CaputoDiff t β n₀ (fun k ↦ ‖v k‖ ^ 2) n ≤
      ⟪l1CaputoDiff t β n₀ v n, v n⟫_ℝ :=
  inner_l1CaputoFrom_self_ge hβ0 hβ1 ht v

/-- Huang–An–Chen (2022) norm-Caputo inequality in any real inner product space `H`:
`‖v n‖ * l1CaputoDiff t β n₀ (fun k ↦ ‖v k‖) n ≤`
`⟪l1CaputoDiff t β n₀ v n, v n⟫_ℝ`. -/
theorem l1CaputoDiff_norm_mul_norm_le {t : ℕ → ℝ} {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    {n₀ n : ℕ} (ht : StrictMonoOn t (Set.Ici n₀)) (v : ℕ → H) :
    ‖v n‖ * l1CaputoDiff t β n₀ (fun k ↦ ‖v k‖) n ≤
      ⟪l1CaputoDiff t β n₀ v n, v n⟫_ℝ :=
  l1CaputoFrom_norm_mul_norm_le hβ0 hβ1 ht v

end Coercivity

/-- Euclidean $\ell^2$ vector norm-Caputo inequality on finite index sets `s : Finset ι`:
`l1CaputoDiff t β n₀ (fun k ↦ Real.sqrt (∑ i ∈ s, u i k ^ 2)) n *`
`Real.sqrt (∑ i ∈ s, u i n ^ 2) ≤ ∑ i ∈ s, u i n * l1CaputoDiff t β n₀ (u i) n`. -/
theorem l1CaputoDiff_sqrt_sum_sq_le {t : ℕ → ℝ} {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    {n₀ : ℕ} (ht : StrictMonoOn t (Set.Ici n₀)) {ι : Type*} (s : Finset ι)
    (u : ι → ℕ → ℝ) (n : ℕ) :
    l1CaputoDiff t β n₀ (fun k ↦ Real.sqrt (∑ i ∈ s, u i k ^ 2)) n *
        Real.sqrt (∑ i ∈ s, u i n ^ 2) ≤
      ∑ i ∈ s, u i n * l1CaputoDiff t β n₀ (u i) n :=
  l1CaputoFrom_sqrt_sum_sq_le hβ0 hβ1 ht s u n

end L1CaputoOperator

/-! ### 3. Complementary Discrete Kernels `l1CompKernelP` and `l1CompKernelG` -/

section ComplementaryKernels

/-- Complementary discrete kernel $P_{n-j}^{(n)}$ (indexed by $(n, j)$ with base index $n_0$),
defined by downward recursion on $n - j$ so that $\sum_{j=k}^n P_{n-j}^{(n)} A_{j-k}^{(j)} = 1$. -/
@[expose] noncomputable def l1CompKernelP (t : ℕ → ℝ) (β : ℝ) (n₀ n j : ℕ) : ℝ :=
  if j ≤ n₀ ∨ n < j then 0
  else if j = n then (l1MeshWeight t β n n)⁻¹
  else (l1MeshWeight t β j j)⁻¹ * ∑ k ∈ (Finset.Ioc j n).attach,
    (l1MeshWeight t β k.val (j + 1) - l1MeshWeight t β k.val j) * l1CompKernelP t β n₀ n k.val
termination_by n - j
decreasing_by
  have hk_mem := Finset.mem_Ioc.mp k.property; omega

@[simp, grind =]
lemma l1CompKernelP_of_le (t : ℕ → ℝ) (β : ℝ) {n₀ n j : ℕ} (hj : j ≤ n₀) :
    l1CompKernelP t β n₀ n j = 0 := by rw [l1CompKernelP, ite_eq_left (Or.inl hj)]

@[simp, grind =]
lemma l1CompKernelP_of_lt (t : ℕ → ℝ) (β : ℝ) {n₀ n j : ℕ} (hn : n < j) :
    l1CompKernelP t β n₀ n j = 0 := by rw [l1CompKernelP, ite_eq_left (Or.inr hn)]

@[simp, grind =]
lemma l1CompKernelP_self (t : ℕ → ℝ) (β : ℝ) {n₀ n : ℕ} (hn : n₀ < n) :
    l1CompKernelP t β n₀ n n = (l1MeshWeight t β n n)⁻¹ := by
  rw [l1CompKernelP, ite_eq_right (by omega), ite_eq_left rfl]

/-- Downward recurrence for `l1CompKernelP` on `n₀ < j < n`. -/
theorem l1CompKernelP_rec (t : ℕ → ℝ) (β : ℝ) {n₀ j n : ℕ}
    (hj0 : n₀ < j) (hjn : j < n) :
    l1CompKernelP t β n₀ n j = (l1MeshWeight t β j j)⁻¹ * ∑ k ∈ Finset.Ioc j n,
      (l1MeshWeight t β k (j + 1) - l1MeshWeight t β k j) * l1CompKernelP t β n₀ n k := by
  conv_lhs => rw [l1CompKernelP]
  rw [ite_eq_right (by omega), ite_eq_right hjn.ne]
  congr 1
  exact Finset.sum_attach (Finset.Ioc j n)
    (fun k ↦ (l1MeshWeight t β k (j + 1) - l1MeshWeight t β k j) * l1CompKernelP t β n₀ n k)

/-- Nonnegativity of `l1CompKernelP` for `0 ≤ β < 1` on strictly monotone grids. -/
theorem l1CompKernelP_nonneg {t : ℕ → ℝ} {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    {n₀ n j : ℕ} (ht : StrictMonoOn t (Set.Ici n₀)) : 0 ≤ l1CompKernelP t β n₀ n j := by
  rcases le_or_gt j n₀ with hj0 | hj0
  · simp [hj0]
  · rcases lt_or_ge n j with hnj | hjn
    · simp [hnj]
    · obtain ⟨d, _⟩ := Nat.exists_eq_add_of_le hjn
      induction d using Nat.strong_induction_on generalizing j with
      | ind d ih =>
        rcases eq_or_lt_of_le hjn with rfl | hj_lt
        · rw [l1CompKernelP_self t β hj0]
          exact inv_nonneg.mpr (l1MeshWeight_pos hβ1 ht hj0 le_rfl).le
        · rw [l1CompKernelP_rec t β hj0 hj_lt]
          refine mul_nonneg (inv_nonneg.mpr (l1MeshWeight_pos hβ1 ht hj0 le_rfl).le)
            (Finset.sum_nonneg fun k hk ↦ ?_)
          have hk_mem := Finset.mem_Ioc.mp hk
          exact mul_nonneg (sub_nonneg.mpr (l1MeshWeight_mono hβ0 hβ1 ht hj0 hk_mem.1))
            (ih (n - k) (by omega) (hj0.trans hk_mem.1) hk_mem.2 (by omega))

/-- Strict positivity of `l1CompKernelP t β n₀ n j` for `0 < β < 1` and `n₀ < j ≤ n`. -/
theorem l1CompKernelP_pos {t : ℕ → ℝ} {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    {n₀ n j : ℕ} (ht : StrictMonoOn t (Set.Ici n₀)) (hj0 : n₀ < j) (hjn : j ≤ n) :
    0 < l1CompKernelP t β n₀ n j := by
  obtain ⟨d, _⟩ := Nat.exists_eq_add_of_le hjn
  induction d using Nat.strong_induction_on generalizing j with
  | ind d ih =>
    rcases eq_or_lt_of_le hjn with rfl | hj_lt
    · rw [l1CompKernelP_self t β hj0]; exact inv_pos.mpr (l1MeshWeight_pos hβ1 ht hj0 le_rfl)
    · rw [l1CompKernelP_rec t β hj0 hj_lt]
      refine mul_pos (inv_pos.mpr (l1MeshWeight_pos hβ1 ht hj0 le_rfl))
        (Finset.sum_pos (fun k hk ↦ ?_) ⟨n, Finset.mem_Ioc.mpr ⟨hj_lt, le_rfl⟩⟩)
      have hk_mem := Finset.mem_Ioc.mp hk
      exact mul_pos (sub_pos.mpr (l1MeshWeight_strictMono hβ0 hβ1 ht hj0 hk_mem.1))
        (ih (n - k) (by omega) (hj0.trans hk_mem.1) hk_mem.2 (by omega))

/-- Exact duality identity
`∑ j ∈ Finset.Icc k n, l1CompKernelP t β n₀ n j * l1MeshWeight t β j k = 1`
for `β < 1` and `n₀ < k ≤ n`. -/
theorem sum_l1CompKernelP_mul_l1MeshWeight {t : ℕ → ℝ} {β : ℝ} (hβ1 : β < 1)
    {n₀ k n : ℕ} (ht : StrictMonoOn t (Set.Ici n₀)) (hk0 : n₀ < k) (hkn : k ≤ n) :
    ∑ j ∈ Finset.Icc k n, l1CompKernelP t β n₀ n j * l1MeshWeight t β j k = 1 := by
  obtain ⟨d, _⟩ := Nat.exists_eq_add_of_le hkn
  induction d using Nat.strong_induction_on generalizing k with
  | ind d ih =>
    rcases eq_or_lt_of_le hkn with rfl | hk_lt
    · rw [Finset.Icc_self, Finset.sum_singleton, l1CompKernelP_self t β hk0,
        inv_mul_cancel₀ (l1MeshWeight_pos hβ1 ht hk0 le_rfl).ne']
    · have hih := ih (n - (k + 1)) (by omega) (Nat.lt_succ_of_lt hk0) hk_lt (by omega)
      have hmul : l1CompKernelP t β n₀ n k * l1MeshWeight t β k k = ∑ j ∈ Finset.Ioc k n,
          (l1MeshWeight t β j (k + 1) - l1MeshWeight t β j k) * l1CompKernelP t β n₀ n j := by
        rw [l1CompKernelP_rec t β hk0 hk_lt, mul_comm (l1MeshWeight t β k k)⁻¹ _, mul_assoc,
          inv_mul_cancel₀ (l1MeshWeight_pos hβ1 ht hk0 le_rfl).ne', mul_one]
      rw [show Finset.Ioc k n = Finset.Icc (k + 1) n by
          ext j; simp only [Finset.mem_Ioc, Finset.mem_Icc]; omega,
        show ∑ j ∈ Finset.Icc (k + 1) n,
            (l1MeshWeight t β j (k + 1) - l1MeshWeight t β j k) * l1CompKernelP t β n₀ n j =
          (∑ j ∈ Finset.Icc (k + 1) n,
              l1CompKernelP t β n₀ n j * l1MeshWeight t β j (k + 1)) -
            ∑ j ∈ Finset.Icc (k + 1) n,
              l1CompKernelP t β n₀ n j * l1MeshWeight t β j k from by
          rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
        hih] at hmul
      rw [show Finset.Icc k n = insert k (Finset.Icc (k + 1) n) by
          ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
        Finset.sum_insert (by simp only [Finset.mem_Icc, not_and, not_le]; omega)]
      linarith

/-- Sharp pointwise upper bound `l1CompKernelP t β n₀ n k ≤`
`Real.Gamma (2 - β) * (t k - t (k - 1)) ^ β` for `0 ≤ β < 1` and `n₀ < k ≤ n` (equality at
`k = n`). -/
theorem l1CompKernelP_le {t : ℕ → ℝ} {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    {n₀ k n : ℕ} (ht : StrictMonoOn t (Set.Ici n₀)) (hk0 : n₀ < k) (hkn : k ≤ n) :
    l1CompKernelP t β n₀ n k ≤ Real.Gamma (2 - β) * (t k - t (k - 1)) ^ β := by
  have hdual := sum_l1CompKernelP_mul_l1MeshWeight hβ1 ht hk0 hkn
  rw [show Finset.Icc k n = insert k (Finset.Ioc k n) by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ioc]; omega,
    Finset.sum_insert (by simp)] at hdual
  have htail :
      0 ≤ ∑ j ∈ Finset.Ioc k n, l1CompKernelP t β n₀ n j * l1MeshWeight t β j k :=
    Finset.sum_nonneg fun j hj ↦ mul_nonneg (l1CompKernelP_nonneg hβ0 hβ1 ht)
      (l1MeshWeight_pos hβ1 ht hk0 (Finset.mem_Ioc.mp hj).1.le).le
  have hstep : 0 < t k - t (k - 1) := l1Step_pos ht hk0
  rw [← show (l1MeshWeight t β k k)⁻¹ = Real.Gamma (2 - β) * (t k - t (k - 1)) ^ β from by
      rw [l1MeshWeight_self hβ1 (sub_pos.mp hstep), inv_div, div_eq_mul_inv,
        Real.rpow_neg hstep.le, inv_inv, mul_comm], ← one_div]
  exact (le_div_iff₀ (l1MeshWeight_pos hβ1 ht hk0 le_rfl)).mpr (by linarith)

/-- Exact discrete fractional inversion of `l1CaputoDiff` in any real module `E`:
`∑ j ∈ Finset.Icc (n₀ + 1) n, l1CompKernelP t β n₀ n j • l1CaputoDiff t β n₀ v j`
`= v n - v n₀`. -/
theorem sum_l1CompKernelP_smul_l1CaputoDiff {E : Type*} [AddCommGroup E] [Module ℝ E]
    {t : ℕ → ℝ} {β : ℝ} (hβ1 : β < 1) {n₀ n : ℕ} (ht : StrictMonoOn t (Set.Ici n₀))
    (hn : n₀ ≤ n) (v : ℕ → E) :
    ∑ j ∈ Finset.Icc (n₀ + 1) n, l1CompKernelP t β n₀ n j • l1CaputoDiff t β n₀ v j =
      v n - v n₀ := by
  simp only [l1CaputoDiff_def, Finset.smul_sum]
  rw [sum_Icc_Icc_swap n₀ n
      (fun j k ↦ l1CompKernelP t β n₀ n j • (l1MeshWeight t β j k • (v k - v (k - 1)))),
    Finset.sum_congr rfl fun k hk ↦ show
      ∑ j ∈ Finset.Icc k n,
          l1CompKernelP t β n₀ n j • (l1MeshWeight t β j k • (v k - v (k - 1))) =
        v k - v (k - 1) from by
      have hk_mem := Finset.mem_Icc.mp hk
      simp_rw [smul_smul, ← Finset.sum_smul]
      rw [sum_l1CompKernelP_mul_l1MeshWeight hβ1 ht hk_mem.1 hk_mem.2, one_smul]]
  exact sum_Icc_sub_pred v hn

/-- Scalar-valued discrete fractional inversion:
`∑ j ∈ Finset.Icc (n₀ + 1) n, l1CompKernelP t β n₀ n j * l1CaputoDiff t β n₀ v j`
`= v n - v n₀`. -/
theorem sum_l1CompKernelP_mul_l1CaputoDiff {t : ℕ → ℝ} {β : ℝ} (hβ1 : β < 1)
    {n₀ n : ℕ} (ht : StrictMonoOn t (Set.Ici n₀)) (hn : n₀ ≤ n) (v : ℕ → ℝ) :
    ∑ j ∈ Finset.Icc (n₀ + 1) n, l1CompKernelP t β n₀ n j * l1CaputoDiff t β n₀ v j =
      v n - v n₀ := sum_l1CompKernelP_smul_l1CaputoDiff hβ1 ht hn v

/-- Fundamental Kronecker-delta property of `l1CompKernelP`: for fixed `n₀ < j`,
`l1CaputoDiff t β n₀ (fun m ↦ l1CompKernelP t β n₀ m j) n = if n = j then 1 else 0`. -/
theorem l1CaputoDiff_l1CompKernelP {t : ℕ → ℝ} {β : ℝ} (hβ1 : β < 1) {n₀ j n : ℕ}
    (ht : StrictMonoOn t (Set.Ici n₀)) (hj : n₀ < j) (hn : n₀ < n) :
    l1CaputoDiff t β n₀ (fun m ↦ l1CompKernelP t β n₀ m j) n = if n = j then 1 else 0 := by
  let f : ℕ → ℝ := fun m ↦ l1CaputoDiff t β n₀ (fun k ↦ l1CompKernelP t β n₀ k j) m
  let g : ℕ → ℝ := fun m ↦ if m = j then 1 else 0
  have hsum_eq : ∀ m, n₀ < m →
      ∑ r ∈ Finset.Icc (n₀ + 1) m, l1CompKernelP t β n₀ m r * (f r - g r) = 0 :=
    fun m hm ↦ by
    have hf : ∑ r ∈ Finset.Icc (n₀ + 1) m, l1CompKernelP t β n₀ m r * f r =
        l1CompKernelP t β n₀ m j := by
      have h := sum_l1CompKernelP_mul_l1CaputoDiff hβ1 ht hm.le
        (fun k ↦ l1CompKernelP t β n₀ k j)
      rwa [l1CompKernelP_of_lt t β hj, sub_zero] at h
    have hg : ∑ r ∈ Finset.Icc (n₀ + 1) m, l1CompKernelP t β n₀ m r * g r =
        l1CompKernelP t β n₀ m j := by
      simp only [g, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_Icc]
      split_ifs with hj_mem
      · rfl
      · rw [l1CompKernelP_of_lt t β (by omega)]
    simp_rw [mul_sub, Finset.sum_sub_distrib, hf, hg, sub_self]
  have hzero : ∀ m, n₀ < m → f m - g m = 0 := fun m ↦ by
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro hm
      have hs := hsum_eq m hm
      rw [show Finset.Icc (n₀ + 1) m = insert m (Finset.Icc (n₀ + 1) (m - 1)) by
          ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
        Finset.sum_insert (by simp only [Finset.mem_Icc, not_and, not_le]; omega),
        Finset.sum_eq_zero fun r hr ↦ by
          have hr_mem := Finset.mem_Icc.mp hr; rw [ih r (by omega) (by omega), mul_zero],
        add_zero, l1CompKernelP_self t β hm] at hs
      exact (mul_eq_zero.mp hs).resolve_left (inv_ne_zero (l1MeshWeight_pos hβ1 ht hm le_rfl).ne')
  exact sub_eq_zero.mp (hzero n hn)

/-- Right inversion of `l1CaputoDiff` by `l1CompKernelP` for `β < 1` and `n₀ < n`. -/
theorem l1CaputoDiff_sum_l1CompKernelP {t : ℕ → ℝ} {β : ℝ} (hβ1 : β < 1) {n₀ n : ℕ}
    (ht : StrictMonoOn t (Set.Ici n₀)) (hn : n₀ < n) (f : ℕ → ℝ) :
    l1CaputoDiff t β n₀
        (fun m ↦ ∑ j ∈ Finset.Icc (n₀ + 1) m, l1CompKernelP t β n₀ m j * f j) n =
      f n := by
  have hcongr : ∀ m ∈ Finset.Icc n₀ n,
      (∑ j ∈ Finset.Icc (n₀ + 1) m, l1CompKernelP t β n₀ m j * f j) =
        ∑ j ∈ Finset.Icc (n₀ + 1) n, f j * l1CompKernelP t β n₀ m j := fun m hm ↦ by
    have := (Finset.mem_Icc.mp hm).2
    rw [Finset.sum_congr rfl fun j _ ↦ show f j * l1CompKernelP t β n₀ m j =
        if j ≤ m then l1CompKernelP t β n₀ m j * f j else 0 from by
      split_ifs with hjm
      · ring
      · rw [l1CompKernelP_of_lt t β (Nat.lt_of_not_ge hjm), mul_zero], ← Finset.sum_filter]
    exact Finset.sum_congr (by ext j; simp only [Finset.mem_filter, Finset.mem_Icc]; omega)
      fun _ _ ↦ rfl
  rw [l1CaputoDiff_congr t β hcongr]
  have hlin : l1CaputoDiff t β n₀
        (fun m ↦ ∑ j ∈ Finset.Icc (n₀ + 1) n, f j * l1CompKernelP t β n₀ m j) n =
      ∑ j ∈ Finset.Icc (n₀ + 1) n,
        f j * l1CaputoDiff t β n₀ (fun m ↦ l1CompKernelP t β n₀ m j) n := by
    simp only [l1CaputoDiff_def, smul_eq_mul, ← Finset.sum_sub_distrib, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hlin, Finset.sum_congr rfl fun j hj ↦ show
      f j * l1CaputoDiff t β n₀ (fun m ↦ l1CompKernelP t β n₀ m j) n =
        if j = n then f j else 0
    from by
      rw [l1CaputoDiff_l1CompKernelP hβ1 ht (Finset.mem_Icc.mp hj).1 hn]
      by_cases hjn : j = n
      · subst hjn; simp
      · simp [hjn, Ne.symm hjn], Finset.sum_ite_eq']
  simp only [Finset.mem_Icc, le_rfl, and_true, Nat.succ_le_iff, hn, ↓reduceIte]

/-- Normalized complementary kernel $G_{n,j}$ (Chen–Huang–Stynes), scaled so that
$P_{n-j}^{(n)} = \Gamma(2 - \beta) (t_n - t_{n-1})^\beta G_{n,j}$ and $G_{n,n} = 1$. -/
@[expose] noncomputable def l1CompKernelG (t : ℕ → ℝ) (β : ℝ) (n₀ n j : ℕ) : ℝ :=
  (Real.Gamma (2 - β) * (t n - t (n - 1)) ^ β)⁻¹ * l1CompKernelP t β n₀ n j

lemma l1CompKernelG_def (t : ℕ → ℝ) (β : ℝ) (n₀ n j : ℕ) :
    l1CompKernelG t β n₀ n j =
      (Real.Gamma (2 - β) * (t n - t (n - 1)) ^ β)⁻¹ * l1CompKernelP t β n₀ n j := rfl

@[simp, grind =]
lemma l1CompKernelG_of_le (t : ℕ → ℝ) (β : ℝ) {n₀ n j : ℕ} (hj : j ≤ n₀) :
    l1CompKernelG t β n₀ n j = 0 := by simp [l1CompKernelG, hj]

@[simp, grind =]
lemma l1CompKernelG_of_lt (t : ℕ → ℝ) (β : ℝ) {n₀ n j : ℕ} (hn : n < j) :
    l1CompKernelG t β n₀ n j = 0 := by simp [l1CompKernelG, hn]

/-- Normalization identity `l1CompKernelG t β n₀ n n = 1` for `β < 1` and `n₀ < n`. -/
theorem l1CompKernelG_self {t : ℕ → ℝ} {β : ℝ} (hβ1 : β < 1) {n₀ n : ℕ}
    (ht : StrictMonoOn t (Set.Ici n₀)) (hn : n₀ < n) :
    l1CompKernelG t β n₀ n n = 1 := by
  have hstep : 0 < t n - t (n - 1) := l1Step_pos ht hn
  have hG2 : 0 < Real.Gamma (2 - β) := Real.Gamma_pos_of_pos (by linarith)
  rw [l1CompKernelG_def, l1CompKernelP_self t β hn, l1MeshWeight_self hβ1 (sub_pos.mp hstep),
    inv_div, div_eq_mul_inv, Real.rpow_neg hstep.le, inv_inv]
  field_simp [hG2.ne', (Real.rpow_pos_of_pos hstep β).ne']

/-- Exact bridge `Real.Gamma (2 - β) * (t n - t (n - 1)) ^ β * l1CompKernelG t β n₀ n j =`
`l1CompKernelP t β n₀ n j`. -/
theorem mul_l1CompKernelG_eq_l1CompKernelP {t : ℕ → ℝ} {β : ℝ} (hβ1 : β < 1)
    {n₀ n j : ℕ} (ht : StrictMonoOn t (Set.Ici n₀)) :
    Real.Gamma (2 - β) * (t n - t (n - 1)) ^ β * l1CompKernelG t β n₀ n j =
      l1CompKernelP t β n₀ n j := by
  rcases le_or_gt n n₀ with hn | hn
  · have hP0 : l1CompKernelP t β n₀ n j = 0 := by
      rcases le_or_gt j n₀ with hj | hj
      · exact l1CompKernelP_of_le t β hj
      · exact l1CompKernelP_of_lt t β (hn.trans_lt hj)
    rw [l1CompKernelG_def, hP0, mul_zero, mul_zero]
  · have hne : Real.Gamma (2 - β) * (t n - t (n - 1)) ^ β ≠ 0 :=
      (mul_pos (Real.Gamma_pos_of_pos (by linarith))
        (Real.rpow_pos_of_pos (l1Step_pos ht hn) β)).ne'
    rw [l1CompKernelG_def, ← mul_assoc, mul_inv_cancel₀ hne, one_mul]

/-- Right inversion of `l1CaputoDiff` in normalized `l1CompKernelG` form for `β < 1` and
`n₀ < n`. -/
theorem l1CaputoDiff_sum_l1CompKernelG {t : ℕ → ℝ} {β : ℝ} (hβ1 : β < 1) {n₀ n : ℕ}
    (ht : StrictMonoOn t (Set.Ici n₀)) (hn : n₀ < n) (f : ℕ → ℝ) :
    l1CaputoDiff t β n₀
        (fun m ↦ Real.Gamma (2 - β) * (t m - t (m - 1)) ^ β *
          ∑ j ∈ Finset.Icc (n₀ + 1) m, l1CompKernelG t β n₀ m j * f j) n = f n := by
  have hcongr : ∀ m ∈ Finset.Icc n₀ n,
      Real.Gamma (2 - β) * (t m - t (m - 1)) ^ β *
          ∑ j ∈ Finset.Icc (n₀ + 1) m, l1CompKernelG t β n₀ m j * f j =
        ∑ j ∈ Finset.Icc (n₀ + 1) m, l1CompKernelP t β n₀ m j * f j := fun m _ ↦ by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by
      rw [← mul_assoc, mul_l1CompKernelG_eq_l1CompKernelP hβ1 ht]
  rw [l1CaputoDiff_congr t β hcongr]; exact l1CaputoDiff_sum_l1CompKernelP hβ1 ht hn f

/-- Corrected Chen–Huang–Stynes forward recurrence for `l1CompKernelG` for `β < 1` and
`n₀ < j < n`. -/
theorem l1CompKernelG_rec {t : ℕ → ℝ} {β : ℝ} (hβ1 : β < 1) {n₀ j n : ℕ}
    (ht : StrictMonoOn t (Set.Ici n₀)) (hj : n₀ < j) (hjn : j < n) :
    l1CompKernelG t β n₀ n j =
      Real.Gamma (2 - β) * ∑ k ∈ Finset.Ico 1 (n - j + 1),
        (t (n - k) - t (n - k - 1)) ^ β *
          (l1MeshWeight t β n (n - k + 1) - l1MeshWeight t β n (n - k)) *
          l1CompKernelG t β n₀ (n - k) j := by
  have hn : n₀ < n := hj.trans hjn
  have hstep : 0 < t n - t (n - 1) := l1Step_pos ht hn
  have hdelta := l1CaputoDiff_l1CompKernelP hβ1 ht hj hn
  rw [ite_eq_right hjn.ne'] at hdelta
  have habel := l1CaputoFrom_eq_sum β t hn (fun m ↦ l1CompKernelP t β n₀ m j)
  change l1CaputoDiff t β n₀ (fun m ↦ l1CompKernelP t β n₀ m j) n =
    l1MeshWeight t β n n * l1CompKernelP t β n₀ n j -
      l1MeshWeight t β n (n₀ + 1) * l1CompKernelP t β n₀ n₀ j -
      ∑ k ∈ Finset.Icc (n₀ + 1) (n - 1),
        (l1MeshWeight t β n (k + 1) - l1MeshWeight t β n k) * l1CompKernelP t β n₀ k j at habel
  rw [l1CompKernelP_of_lt t β hj, mul_zero, sub_zero] at habel
  have hIcc : Finset.Icc (n₀ + 1) (n - 1) = Finset.Icc (n₀ + 1) (j - 1) ∪ Finset.Ico j n := by
    ext m; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ico]; omega
  have hdisj : Disjoint (Finset.Icc (n₀ + 1) (j - 1)) (Finset.Ico j n) := by
    rw [Finset.disjoint_left]; intro m hm1 hm2
    simp only [Finset.mem_Icc, Finset.mem_Ico] at hm1 hm2; omega
  have hhead : ∑ m ∈ Finset.Icc (n₀ + 1) (j - 1),
      (l1MeshWeight t β n (m + 1) - l1MeshWeight t β n m) * l1CompKernelP t β n₀ m j = 0 :=
    Finset.sum_eq_zero fun m hm ↦ by
      rw [l1CompKernelP_of_lt t β (by have := (Finset.mem_Icc.mp hm).2; omega), mul_zero]
  rw [hdelta, hIcc, Finset.sum_union hdisj, hhead, zero_add] at habel
  have hWP : l1MeshWeight t β n n * l1CompKernelP t β n₀ n j =
      ∑ m ∈ Finset.Ico j n,
        (l1MeshWeight t β n (m + 1) - l1MeshWeight t β n m) * l1CompKernelP t β n₀ m j :=
    eq_of_sub_eq_zero habel.symm
  have hG_lhs :
      l1CompKernelG t β n₀ n j = l1MeshWeight t β n n * l1CompKernelP t β n₀ n j := by
    rw [l1CompKernelG_def, l1MeshWeight_self hβ1 (sub_pos.mp hstep), Real.rpow_neg hstep.le]
    field_simp [(Real.Gamma_pos_of_pos (show 0 < 2 - β by linarith)).ne',
      (Real.rpow_pos_of_pos hstep β).ne']
  rw [hG_lhs, hWP, Finset.mul_sum]
  refine Finset.sum_bij (fun m _ ↦ n - m)
    (fun m hm ↦ by simp only [Finset.mem_Ico] at hm ⊢; omega)
    (fun m₁ hm₁ m₂ hm₂ h ↦ by simp only [Finset.mem_Ico] at hm₁ hm₂; omega)
    (fun k hk ↦ ⟨n - k, by simp only [Finset.mem_Ico] at hk ⊢; omega, by
      simp only [Finset.mem_Ico] at hk; omega⟩) (fun m hm ↦ ?_)
  simp only [Finset.mem_Ico] at hm
  rw [show n - (n - m) = m by omega, ← mul_l1CompKernelG_eq_l1CompKernelP (t := t) (β := β)
    (n₀ := n₀) (n := m) (j := j) hβ1 ht]
  ring

end ComplementaryKernels

/-! ### 4. Barrier Bounds, Comparison Principle, and Kopteva Stability -/

section StabilityAndComparison

private lemma chebyshev_beta_subinterval {β a b : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (ha0 : 0 ≤ a) (hab : a < b) (hb1 : b ≤ 1) :
    ∫ u in a..b, u ^ (β - 1) * (1 - u) ^ (-β) ≤
      ((b - a)⁻¹ * ∫ u in a..b, (1 - u) ^ (-β)) * ∫ u in a..b, u ^ (β - 1) := by
  have hΓ1 : 0 < Real.Gamma (1 - β) := Real.Gamma_pos_of_pos (sub_pos.mpr hβ1)
  have hint_prod :
      IntervalIntegrable (fun u : ℝ ↦ u ^ (β - 1) * (1 - u) ^ (-β)) volume a b := by
    simpa only [show (1 - β) - 1 = -β by ring] using
      TauCeti.intervalIntegrable_rpow_mul_one_sub_rpow hβ0 (sub_pos.mpr hβ1)
  have hint_g : IntervalIntegrable (fun u : ℝ ↦ u ^ (β - 1)) volume a b :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have hint_f : IntervalIntegrable (fun u : ℝ ↦ (1 - u) ^ (-β)) volume a b := by
    simpa only [rlKernel_def, show (1 : ℝ) - β - 1 = -β by ring,
      div_mul_cancel₀ _ hΓ1.ne'] using
      (intervalIntegrable_rlKernel_sub (c := 1) (a := a) (b := b) hβ1).mul_const
        (Real.Gamma (1 - β))
  let Fbar : ℝ := (b - a)⁻¹ * ∫ u in a..b, (1 - u) ^ (-β)
  have hba_pos : 0 < b - a := sub_pos.mpr hab
  have h1a_pos : 0 < 1 - a := by linarith
  have hFbar_gt : (1 - a) ^ (-β) < Fbar := (lt_inv_mul_iff₀ hba_pos).mpr (by
    have hrl := rlKernel_mul_lt_integral hβ0 hβ1 (c := 1) hab hb1
    simp only [rlKernel_def, show (1 : ℝ) - β - 1 = -β by ring,
      intervalIntegral.integral_div] at hrl
    exact (div_lt_div_iff_of_pos_right hΓ1).mp (by simpa [mul_div_assoc] using hrl))
  have hFbar_pos : 0 < Fbar := lt_trans (Real.rpow_pos_of_pos h1a_pos _) hFbar_gt
  let c : ℝ := 1 - Fbar ^ (-1 / β)
  have hexp_neg : -1 / β < 0 := div_neg_of_neg_of_pos (by norm_num) hβ0
  have hac : a < c := by
    have hlt := Real.rpow_lt_rpow_of_neg (Real.rpow_pos_of_pos h1a_pos _) hFbar_gt hexp_neg
    rw [← Real.rpow_mul h1a_pos.le, show (-β) * (-1 / β) = 1 by field_simp [hβ0.ne'],
      Real.rpow_one] at hlt; dsimp only [c]; linarith
  have hcb : c < b := by
    rcases eq_or_lt_of_le hb1 with rfl | hb_lt
    · have hpow : 0 < Fbar ^ (-1 / β) := Real.rpow_pos_of_pos hFbar_pos _
      dsimp only [c]; linarith
    · have h1b_pos : 0 < 1 - b := sub_pos.mpr hb_lt
      have hFbar_lt : Fbar < (1 - b) ^ (-β) := (inv_mul_lt_iff₀ hba_pos).mpr (by
        have hrl := integral_rlKernel_lt_mul hβ0 hβ1 (c := 1) hab hb_lt
        simp only [rlKernel_def, show (1 : ℝ) - β - 1 = -β by ring,
          intervalIntegral.integral_div] at hrl
        exact (div_lt_div_iff_of_pos_right hΓ1).mp (by simpa [mul_div_assoc] using hrl))
      have hlt := Real.rpow_lt_rpow_of_neg hFbar_pos hFbar_lt hexp_neg
      rw [← Real.rpow_mul h1b_pos.le, show (-β) * (-1 / β) = 1 by field_simp [hβ0.ne'],
        Real.rpow_one] at hlt; dsimp only [c]; linarith
  have hfc : (1 - c) ^ (-β) = Fbar := by
    rw [show 1 - c = Fbar ^ (-1 / β) by simp [c], ← Real.rpow_mul hFbar_pos.le,
      show (-1 / β) * (-β) = 1 by field_simp [hβ0.ne'], Real.rpow_one]
  let Hfun : ℝ → ℝ := fun u ↦ ((1 - u) ^ (-β) - Fbar) * (u ^ (β - 1) - c ^ (β - 1))
  have hIoo_nonpos : ∫ u in a..b, Hfun u ≤ 0 := by
    rw [intervalIntegral.integral_of_le hab.le, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_nonpos measurableSet_Ioo fun u hu ↦ ?_
    rcases le_total u c with huc | hcu
    · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hfc ▸
        Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by linarith)))
        (sub_nonneg.mpr (Real.rpow_le_rpow_of_nonpos (ha0.trans_lt hu.1) huc (by linarith)))
    · exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (hfc ▸
        Real.rpow_le_rpow_of_nonpos (by linarith [hu.2, hb1]) (by linarith) (by linarith)))
        (sub_nonpos.mpr (Real.rpow_le_rpow_of_nonpos (ha0.trans_lt hac) hcu (by linarith)))
  rw [show Hfun = fun u ↦ u ^ (β - 1) * (1 - u) ^ (-β) - Fbar * u ^ (β - 1) -
      c ^ (β - 1) * ((1 - u) ^ (-β) - Fbar) by ext u; dsimp only [Hfun]; ring,
    intervalIntegral.integral_sub (hint_prod.sub (hint_g.const_mul Fbar))
      ((hint_f.sub intervalIntegrable_const).const_mul _),
    intervalIntegral.integral_sub hint_prod (hint_g.const_mul Fbar),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub hint_f intervalIntegrable_const,
    intervalIntegral.integral_const, smul_eq_mul,
    show (∫ u in a..b, (1 - u) ^ (-β)) - (b - a) * Fbar = 0 by
      dsimp only [Fbar]; rw [← mul_assoc, mul_inv_cancel₀ hba_pos.ne', one_mul, sub_self],
    mul_zero, sub_zero] at hIoo_nonpos
  linarith

/-- Lower bound on the L1 Caputo difference of the fractional power `k ↦ (t k - t n₀) ^ β`:
for `0 < β < 1`, strictly monotone `t` on `Set.Ici n₀`, and `n₀ < j`,
`Real.Gamma (1 + β) ≤ l1CaputoDiff t β n₀ (fun k ↦ (t k - t n₀) ^ β) j`. -/
theorem l1CaputoDiff_rpow_ge {t : ℕ → ℝ} {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    {n₀ j : ℕ} (ht : StrictMonoOn t (Set.Ici n₀)) (hj : n₀ < j) :
    Real.Gamma (1 + β) ≤ l1CaputoDiff t β n₀ (fun k ↦ (t k - t n₀) ^ β) j := by
  let T : ℝ := t j - t n₀
  have hT_pos : 0 < T := sub_pos.mpr (ht (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hj.le) hj)
  have h1β_pos : 0 < 1 - β := sub_pos.mpr hβ1
  have hG1 : 0 < Real.Gamma (1 - β) := Real.Gamma_pos_of_pos h1β_pos
  let s : ℕ → ℝ := fun k ↦ (t k - t n₀) / T
  have hsj : s j = 1 := by simp [s, T, div_self hT_pos.ne']
  have hterm : ∀ k ∈ Finset.Icc (n₀ + 1) j,
      (β / Real.Gamma (1 - β)) * ∫ u in s (k - 1)..s k, u ^ (β - 1) * (1 - u) ^ (-β) ≤
        l1MeshWeight t β j k * ((t k - t n₀) ^ β - (t (k - 1) - t n₀) ^ β) := fun k hk ↦ by
    have hk_mem := Finset.mem_Icc.mp hk
    have hk0 : n₀ < k := hk_mem.1; have hkj : k ≤ j := hk_mem.2
    have hk1_ge : n₀ ≤ k - 1 := by omega
    have hsk_nn : 0 ≤ s (k - 1) := div_nonneg (sub_nonneg.mpr
      (ht.monotoneOn (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hk1_ge) hk1_ge)) hT_pos.le
    have hsk_lt : s (k - 1) < s k := by
      have hstep : 0 < t k - t (k - 1) := l1Step_pos ht hk0
      dsimp only [s]; rw [div_lt_div_iff_of_pos_right hT_pos]; linarith
    have hsk_le1 : s k ≤ 1 := hsj ▸ div_le_div_of_nonneg_right (sub_le_sub_right
      (ht.monotoneOn (Set.mem_Ici.mpr hk0.le) (Set.mem_Ici.mpr (hk0.le.trans hkj)) hkj) (t n₀))
      hT_pos.le
    have h1s : ∀ m : ℕ, 1 - s m = (t j - t m) / T := fun m ↦ by
      have hT_eq : T = t j - t n₀ := rfl
      dsimp only [s]; rw [one_sub_div hT_pos.ne', hT_eq]; ring
    have hsk_eq : ∀ m : ℕ, n₀ ≤ m → (t m - t n₀) ^ β = T ^ β * s m ^ β :=
      fun m hm ↦ by
      rw [show t m - t n₀ = T * s m by dsimp only [s]; field_simp [hT_pos.ne'],
        Real.mul_rpow hT_pos.le (div_nonneg (sub_nonneg.mpr
          (ht.monotoneOn (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hm) hm)) hT_pos.le)]
    have hpow_j : ∀ m : ℕ, n₀ ≤ m → m ≤ j →
        (t j - t m) ^ (1 - β) = T ^ (1 - β) * (1 - s m) ^ (1 - β) := fun m hm hmj ↦ by
      rw [show t j - t m = T * (1 - s m) by rw [h1s m]; field_simp [hT_pos.ne'],
        Real.mul_rpow hT_pos.le (h1s m ▸ div_nonneg (sub_nonneg.mpr
          (ht.monotoneOn (Set.mem_Ici.mpr hm) (Set.mem_Ici.mpr hj.le) hmj)) hT_pos.le)]
    have hRHS_eq : l1MeshWeight t β j k * ((t k - t n₀) ^ β - (t (k - 1) - t n₀) ^ β) =
        (β / Real.Gamma (1 - β)) *
          (((s k - s (k - 1))⁻¹ * ∫ u in s (k - 1)..s k, (1 - u) ^ (-β)) *
            ∫ u in s (k - 1)..s k, u ^ (β - 1)) := by
      rw [l1MeshWeight_def, hpow_j (k - 1) hk1_ge (by omega), hpow_j k hk0.le hkj,
        hsk_eq k hk0.le, hsk_eq (k - 1) hk1_ge,
        intervalIntegral.integral_comp_sub_left (fun z : ℝ ↦ z ^ (-β)) 1,
        integral_rpow (Or.inl (by linarith : (-1 : ℝ) < -β)),
        integral_rpow (Or.inl (by linarith : (-1 : ℝ) < β - 1)),
        show (-β + 1 : ℝ) = 1 - β from by ring, show (β - 1 + 1 : ℝ) = β from by ring,
        show s k - s (k - 1) = (t k - t (k - 1)) / T from by dsimp only [s]; ring,
        show Real.Gamma (2 - β) = (1 - β) * Real.Gamma (1 - β) from by
          rw [show (2 : ℝ) - β = (1 - β) + 1 by ring, Real.Gamma_add_one h1β_pos.ne'],
        show T ^ (1 - β) = T * T ^ (-β) from by
          rw [show (1 : ℝ) - β = 1 + (-β) by ring, Real.rpow_add hT_pos, Real.rpow_one],
        show (T * T ^ (-β) * (1 - s (k - 1)) ^ (1 - β) -
              T * T ^ (-β) * (1 - s k) ^ (1 - β)) /
            ((1 - β) * Real.Gamma (1 - β) * (t k - t (k - 1))) *
            (T ^ β * s k ^ β - T ^ β * s (k - 1) ^ β) = (T ^ (-β) * T ^ β) *
            (β / Real.Gamma (1 - β)) *
            ((((t k - t (k - 1)) / T)⁻¹ * (((1 - s (k - 1)) ^ (1 - β) -
              (1 - s k) ^ (1 - β)) / (1 - β))) * ((s k ^ β - s (k - 1) ^ β) / β)) from by
          field_simp [hT_pos.ne', h1β_pos.ne', hG1.ne', hβ0.ne', (l1Step_pos ht hk0).ne'],
        show T ^ (-β) * T ^ β = 1 from by
          rw [← Real.rpow_add hT_pos, neg_add_cancel, Real.rpow_zero], one_mul]
    rw [hRHS_eq]
    exact mul_le_mul_of_nonneg_left (chebyshev_beta_subinterval hβ0 hβ1 hsk_nn hsk_lt hsk_le1)
      (div_nonneg hβ0.le hG1.le)
  have hsum_int : ∀ m : ℕ, n₀ ≤ m → m ≤ j →
      ∑ k ∈ Finset.Icc (n₀ + 1) m, ∫ u in s (k - 1)..s k, u ^ (β - 1) * (1 - u) ^ (-β) =
        ∫ u in (0 : ℝ)..s m, u ^ (β - 1) * (1 - u) ^ (-β) := fun m hm hmj ↦ by
    induction m, hm using Nat.le_induction with
    | base => simp [s]
    | succ m _ ih =>
      rw [show Finset.Icc (n₀ + 1) (m + 1) = insert (m + 1) (Finset.Icc (n₀ + 1) m) by
          ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
        Finset.sum_insert (by simp), ih (Nat.le_of_succ_le hmj), Nat.add_sub_cancel, add_comm]
      have hint_sub : ∀ u v : ℝ,
          IntervalIntegrable (fun z : ℝ ↦ z ^ (β - 1) * (1 - z) ^ (-β)) volume u v :=
        fun u v ↦ by
          simpa only [show (1 - β) - 1 = -β by ring] using
            TauCeti.intervalIntegrable_rpow_mul_one_sub_rpow hβ0 h1β_pos
      exact intervalIntegral.integral_add_adjacent_intervals
        (hint_sub 0 (s m)) (hint_sub (s m) (s (m + 1)))
  have hbeta : (β / Real.Gamma (1 - β)) * ∫ u in (0 : ℝ)..1, u ^ (β - 1) * (1 - u) ^ (-β) =
      Real.Gamma (1 + β) := by
    have hI := TauCeti.integral_rpow_mul_one_sub_rpow hβ0 h1β_pos
    simp only [show (1 - β) - 1 = -β by ring] at hI
    rw [hI, ProbabilityTheory.beta, show β + (1 - β) = 1 by ring, Real.Gamma_one, div_one,
      add_comm 1 β, Real.Gamma_add_one hβ0.ne']; field_simp [hG1.ne']
  have hle := Finset.sum_le_sum hterm
  rw [← Finset.mul_sum, hsum_int j hj.le le_rfl, hsj, hbeta] at hle
  simpa only [l1CaputoDiff_def, smul_eq_mul] using hle

/-- Global sum bound on the complementary kernel `l1CompKernelP`:
for `0 < β < 1`, strictly monotone `t` on `Set.Ici n₀`, and `n₀ ≤ n`,
`∑ j ∈ Finset.Icc (n₀ + 1) n, l1CompKernelP t β n₀ n j ≤`
`(t n - t n₀) ^ β / Real.Gamma (1 + β)`. -/
theorem sum_l1CompKernelP_le {t : ℕ → ℝ} {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    {n₀ n : ℕ} (ht : StrictMonoOn t (Set.Ici n₀)) (hn : n₀ ≤ n) :
    ∑ j ∈ Finset.Icc (n₀ + 1) n, l1CompKernelP t β n₀ n j ≤
      (t n - t n₀) ^ β / Real.Gamma (1 + β) := by
  have hG_pos : 0 < Real.Gamma (1 + β) := Real.Gamma_pos_of_pos (by linarith)
  have hinv := sum_l1CompKernelP_mul_l1CaputoDiff hβ1 ht hn (fun k ↦ (t k - t n₀) ^ β)
  rw [sub_self, Real.zero_rpow hβ0.ne', sub_zero] at hinv
  have hle :
      Real.Gamma (1 + β) * ∑ j ∈ Finset.Icc (n₀ + 1) n, l1CompKernelP t β n₀ n j ≤
      ∑ j ∈ Finset.Icc (n₀ + 1) n,
        l1CompKernelP t β n₀ n j * l1CaputoDiff t β n₀ (fun k ↦ (t k - t n₀) ^ β) j := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j hj ↦ ?_
    rw [mul_comm (Real.Gamma (1 + β))]
    exact mul_le_mul_of_nonneg_left (l1CaputoDiff_rpow_ge hβ0 hβ1 ht (Finset.mem_Icc.mp hj).1)
      (l1CompKernelP_nonneg hβ0.le hβ1 ht)
  rw [hinv] at hle
  exact (le_div_iff₀ hG_pos).mpr (by simpa [mul_comm] using hle)

/-- Discrete comparison principle for the L1 Caputo operator on strictly monotone grids:
if `v n₀ ≤ w n₀` and `l1CaputoDiff t β n₀ v j ≤ l1CaputoDiff t β n₀ w j` for all
`j ∈ Finset.Icc (n₀ + 1) n`, then `v n ≤ w n`. -/
theorem le_of_l1CaputoDiff_le {t : ℕ → ℝ} {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    {n₀ n : ℕ} (ht : StrictMonoOn t (Set.Ici n₀)) (hn : n₀ ≤ n) {v w : ℕ → ℝ}
    (hv0 : v n₀ ≤ w n₀) (hdiff : ∀ j ∈ Finset.Icc (n₀ + 1) n,
      l1CaputoDiff t β n₀ v j ≤ l1CaputoDiff t β n₀ w j) : v n ≤ w n := by
  have hv_eq := sum_l1CompKernelP_mul_l1CaputoDiff hβ1 ht hn v
  have hw_eq := sum_l1CompKernelP_mul_l1CaputoDiff hβ1 ht hn w
  have hsum_le :
      ∑ j ∈ Finset.Icc (n₀ + 1) n,
          l1CompKernelP t β n₀ n j * l1CaputoDiff t β n₀ v j ≤
      ∑ j ∈ Finset.Icc (n₀ + 1) n,
          l1CompKernelP t β n₀ n j * l1CaputoDiff t β n₀ w j :=
    Finset.sum_le_sum fun j hj ↦
      mul_le_mul_of_nonneg_left (hdiff j hj) (l1CompKernelP_nonneg hβ0 hβ1 ht)
  linarith

/-- One-sided Kopteva arbitrary-mesh barrier bound with `max 0` guard (valid for arbitrary signed
sequences `v` with `v n₀ = 0`). -/
theorem kopteva_l1_stability_max {t : ℕ → ℝ} {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    {n₀ n : ℕ} (ht : StrictMonoOn t (Set.Ici n₀)) (hn : n₀ < n) {v : ℕ → ℝ}
    (hv0 : v n₀ = 0) :
    v n ≤ Real.Gamma (1 - β) *
      max 0 ((Finset.Icc (n₀ + 1) n).sup' ⟨n, Finset.mem_Icc.mpr ⟨hn, le_rfl⟩⟩
        (fun j ↦ (t j - t n₀) ^ β * l1CaputoDiff t β n₀ v j)) := by
  let hne : (Finset.Icc (n₀ + 1) n).Nonempty := ⟨n, Finset.mem_Icc.mpr ⟨hn, le_rfl⟩⟩
  let M : ℝ := max 0 ((Finset.Icc (n₀ + 1) n).sup' hne
    (fun j ↦ (t j - t n₀) ^ β * l1CaputoDiff t β n₀ v j))
  have hG1 : 0 < Real.Gamma (1 - β) := Real.Gamma_pos_of_pos (sub_pos.mpr hβ1)
  let B : ℕ → ℝ := fun k ↦ if k ≤ n₀ then 0 else 1
  let w : ℕ → ℝ := fun k ↦ (Real.Gamma (1 - β) * M) * B k
  have hw_diff : ∀ j ∈ Finset.Icc (n₀ + 1) n,
      l1CaputoDiff t β n₀ v j ≤ l1CaputoDiff t β n₀ w j := fun j hj ↦ by
    have hj_pos : n₀ < j := (Finset.mem_Icc.mp hj).1
    have htj_pos : 0 < t j - t n₀ :=
      sub_pos.mpr (ht (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hj_pos.le) hj_pos)
    have hB_diff : l1CaputoDiff t β n₀ B j = l1MeshWeight t β j (n₀ + 1) := by
      rw [l1CaputoDiff_def, Finset.sum_congr rfl fun k hk ↦ show l1MeshWeight t β j k •
          (B k - B (k - 1)) = if k = n₀ + 1 then l1MeshWeight t β j (n₀ + 1) else 0 from by
        have hk_mem := Finset.mem_Icc.mp hk
        split_ifs with hkn0
        · subst hkn0; simp [B]
        · have h1 : ¬ k ≤ n₀ := by omega
          have h2 : ¬ k - 1 ≤ n₀ := by omega
          simp only [B, h1, h2, ↓reduceIte, sub_self, smul_zero], Finset.sum_ite_eq']
      simp [hj_pos]
    have hM_nn : 0 ≤ M := le_max_left 0 _
    have hB_ge : (t j - t n₀) ^ (-β) / Real.Gamma (1 - β) ≤ l1CaputoDiff t β n₀ B j := by
      simpa [hB_diff] using l1MeshWeight_ge_div_gamma hβ0 hβ1 ht (Nat.lt_succ_self n₀) hj_pos
    have hmul := mul_le_mul_of_nonneg_left hB_ge (mul_nonneg hG1.le hM_nn)
    rw [show (Real.Gamma (1 - β) * M) * ((t j - t n₀) ^ (-β) / Real.Gamma (1 - β)) =
        (t j - t n₀) ^ (-β) * M by field_simp [hG1.ne'],
      show (Real.Gamma (1 - β) * M) * l1CaputoDiff t β n₀ B j = l1CaputoDiff t β n₀ w j from
        (l1CaputoDiff_smul t β n₀ (Real.Gamma (1 - β) * M) B j).symm] at hmul
    exact ((Real.rpow_neg htj_pos.le β ▸
      (le_inv_mul_iff₀ (Real.rpow_pos_of_pos htj_pos β)).mpr
        ((Finset.le_sup' (fun k ↦ (t k - t n₀) ^ β * l1CaputoDiff t β n₀ v k) hj).trans
          (le_max_right _ _))) :
      l1CaputoDiff t β n₀ v j ≤ (t j - t n₀) ^ (-β) * M).trans hmul
  simpa [w, B, Nat.not_le_of_lt hn] using
    le_of_l1CaputoDiff_le hβ0 hβ1 ht hn.le (by simp [w, hv0, B]) hw_diff

/-- One-sided Kopteva arbitrary-mesh barrier stability when the L1 Caputo differences are
nonnegative on `Finset.Icc (n₀ + 1) n`. -/
theorem kopteva_l1_stability_of_nonneg {t : ℕ → ℝ} {β : ℝ} (hβ0 : 0 ≤ β)
    (hβ1 : β < 1) {n₀ n : ℕ} (ht : StrictMonoOn t (Set.Ici n₀)) (hn : n₀ < n)
    {v : ℕ → ℝ} (hv0 : v n₀ = 0)
    (hdiff_nn : ∀ j ∈ Finset.Icc (n₀ + 1) n, 0 ≤ l1CaputoDiff t β n₀ v j) :
    v n ≤ Real.Gamma (1 - β) *
      (Finset.Icc (n₀ + 1) n).sup' ⟨n, Finset.mem_Icc.mpr ⟨hn, le_rfl⟩⟩
        (fun j ↦ (t j - t n₀) ^ β * l1CaputoDiff t β n₀ v j) := by
  have hmem : n ∈ Finset.Icc (n₀ + 1) n := Finset.mem_Icc.mpr ⟨hn, le_rfl⟩
  have hsup_nn : 0 ≤ (Finset.Icc (n₀ + 1) n).sup' ⟨n, hmem⟩
      (fun j ↦ (t j - t n₀) ^ β * l1CaputoDiff t β n₀ v j) :=
    (mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr (ht.monotoneOn (Set.mem_Ici.mpr le_rfl)
      (Set.mem_Ici.mpr hn.le) hn.le)) β) (hdiff_nn n hmem)).trans
      (Finset.le_sup' (fun j ↦ (t j - t n₀) ^ β * l1CaputoDiff t β n₀ v j) hmem)
  simpa only [max_eq_right hsup_nn] using kopteva_l1_stability_max hβ0 hβ1 ht hn hv0

/-- Kopteva's arbitrary-mesh L1 stability estimate for general signed sequences `v` with
`v n₀ = 0`. -/
theorem kopteva_l1_stability {t : ℕ → ℝ} {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    {n₀ n : ℕ} (ht : StrictMonoOn t (Set.Ici n₀)) (hn : n₀ < n) {v : ℕ → ℝ}
    (hv0 : v n₀ = 0) :
    |v n| ≤ Real.Gamma (1 - β) *
      (Finset.Icc (n₀ + 1) n).sup' ⟨n, Finset.mem_Icc.mpr ⟨hn, le_rfl⟩⟩
        (fun j ↦ (t j - t n₀) ^ β * |l1CaputoDiff t β n₀ v j|) := by
  let hne : (Finset.Icc (n₀ + 1) n).Nonempty := ⟨n, Finset.mem_Icc.mpr ⟨hn, le_rfl⟩⟩
  let M : ℝ := (Finset.Icc (n₀ + 1) n).sup' hne
    (fun j ↦ (t j - t n₀) ^ β * |l1CaputoDiff t β n₀ v j|)
  have hM_nn : 0 ≤ M := (mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr (ht.monotoneOn
    (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hn.le) hn.le)) β) (abs_nonneg _)).trans
    (Finset.le_sup' (fun j ↦ (t j - t n₀) ^ β * |l1CaputoDiff t β n₀ v j|)
      (Finset.mem_Icc.mpr ⟨hn, le_rfl⟩))
  have hbound : ∀ u : ℕ → ℝ, u n₀ = 0 →
      (∀ j ∈ Finset.Icc (n₀ + 1) n,
        l1CaputoDiff t β n₀ u j ≤ |l1CaputoDiff t β n₀ v j|) →
      u n ≤ Real.Gamma (1 - β) * M := fun u hu0 hule ↦
    (kopteva_l1_stability_max hβ0 hβ1 ht hn hu0).trans (mul_le_mul_of_nonneg_left (max_le hM_nn
      (Finset.sup'_le hne _ fun j hj ↦ by
        have hj_pos : n₀ < j := (Finset.mem_Icc.mp hj).1
        exact (mul_le_mul_of_nonneg_left (hule j hj) (Real.rpow_nonneg (sub_nonneg.mpr
          (ht.monotoneOn (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hj_pos.le) hj_pos.le)) β)).trans
          (Finset.le_sup' (fun k ↦ (t k - t n₀) ^ β * |l1CaputoDiff t β n₀ v k|) hj)))
      (Real.Gamma_pos_of_pos (sub_pos.mpr hβ1)).le)
  rw [abs_le]
  refine ⟨?_, hbound v hv0 fun j _ ↦ le_abs_self _⟩
  simpa using neg_le_neg (hbound (-v) (by simp [hv0]) fun j _ ↦ by
    rw [l1CaputoDiff_neg]; exact neg_le_abs _)

/-- Offset form of Kopteva's stability estimate for arbitrary `v : ℕ → ℝ` without requiring
`v n₀ = 0`. -/
theorem kopteva_l1_stability_sub {t : ℕ → ℝ} {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    {n₀ n : ℕ} (ht : StrictMonoOn t (Set.Ici n₀)) (hn : n₀ < n) (v : ℕ → ℝ) :
    |v n - v n₀| ≤ Real.Gamma (1 - β) *
      (Finset.Icc (n₀ + 1) n).sup' ⟨n, Finset.mem_Icc.mpr ⟨hn, le_rfl⟩⟩
        (fun j ↦ (t j - t n₀) ^ β * |l1CaputoDiff t β n₀ v j|) := by
  have hcongr : ∀ j ∈ Finset.Icc (n₀ + 1) n,
      l1CaputoDiff t β n₀ (fun k ↦ v k - v n₀) j = l1CaputoDiff t β n₀ v j :=
    fun j _ ↦ by
    have hsub := l1CaputoDiff_sub t β n₀ v (fun _ ↦ v n₀) j
    rwa [l1CaputoDiff_const, sub_zero] at hsub
  refine (kopteva_l1_stability hβ0 hβ1 ht hn
    (v := fun k ↦ v k - v n₀) (sub_self _)).trans_eq ?_
  congr 1
  refine le_antisymm (Finset.sup'_le _ _ fun j hj ↦ ?_) (Finset.sup'_le _ _ fun j hj ↦ ?_)
  · rw [hcongr j hj]
    exact Finset.le_sup' (fun k ↦ (t k - t n₀) ^ β * |l1CaputoDiff t β n₀ v k|) hj
  · rw [← hcongr j hj]
    exact Finset.le_sup'
      (fun k ↦ (t k - t n₀) ^ β * |l1CaputoDiff t β n₀ (fun m ↦ v m - v n₀) k|) hj

end StabilityAndComparison

/-! ### 5. Concrete Uniform-Grid Evaluations and Sharpness Witnesses -/

section ConcreteWitnesses

/-- Concrete uniform-grid (`t k = k`, `β = 1 / 2`, `n₀ = 0`) witness demonstrating positivity of
`l1MeshWeight`, diagonal sharpness and off-diagonal strictness of `l1CompKernelP_le`, and signed
necessity of `max 0` / `|·|` in Kopteva's stability estimate. -/
example :
    let t : ℕ → ℝ := Nat.cast
    let β : ℝ := 1 / 2
    0 < l1MeshWeight t β 2 1 ∧
      l1CompKernelP t β 0 2 2 = Real.Gamma (2 - β) * (t 2 - t 1) ^ β ∧
      l1CompKernelP t β 0 2 1 < Real.Gamma (2 - β) * (t 1 - t 0) ^ β ∧
      (let v : ℕ → ℝ := fun k ↦ if k = 0 then 0 else -1
       Real.Gamma (1 - β) * (t 1 - t 0) ^ β * l1CaputoDiff t β 0 v 1 < v 1 ∧
         |v 1| ≤ Real.Gamma (1 - β) * (t 1 - t 0) ^ β * |l1CaputoDiff t β 0 v 1|) := by
  intro t β
  have ht : StrictMonoOn t (Set.Ici 0) := fun _ _ _ _ hab ↦ Nat.cast_lt.mpr hab
  have hβ1 : β < 1 := by norm_num [β]
  have hG2 : Real.Gamma (2 - β) = (1 - β) * Real.Gamma (1 - β) := by
    rw [show (2 : ℝ) - β = (1 - β) + 1 by ring, Real.Gamma_add_one (by norm_num [β])]
  have hG2_pos : 0 < Real.Gamma (2 - β) := Real.Gamma_pos_of_pos (by norm_num [β])
  have hw_diag : ∀ m : ℕ, 0 < m → l1MeshWeight t β m m = (Real.Gamma (2 - β))⁻¹ :=
    fun m hm ↦ by
    have hlt : t (m - 1) < t m := ht (Set.mem_Ici.mpr (Nat.zero_le _))
      (Set.mem_Ici.mpr (Nat.zero_le _)) (Nat.sub_lt hm Nat.one_pos)
    rw [l1MeshWeight_self hβ1 hlt, show t m - t (m - 1) = 1 by
      simp only [t, Nat.cast_sub hm, Nat.cast_one]; ring, Real.one_rpow, one_div]
  have hw11 : l1MeshWeight t β 1 1 = (Real.Gamma (2 - β))⁻¹ := hw_diag 1 Nat.one_pos
  have hw22 : l1MeshWeight t β 2 2 = (Real.Gamma (2 - β))⁻¹ := hw_diag 2 (by decide)
  have hw21 : l1MeshWeight t β 2 1 = (Real.sqrt 2 - 1) / Real.Gamma (2 - β) := by
    rw [l1MeshWeight_def]; simp only [t, Nat.cast_ofNat, Nat.cast_one, Nat.sub_self, Nat.cast_zero,
      sub_zero, show (2 : ℝ) - 1 = 1 by norm_num, mul_one]
    rw [show (1 : ℝ) - β = 1 / 2 by norm_num [β], Real.one_rpow, ← Real.sqrt_eq_rpow]
  have hP21_lt : l1CompKernelP t β 0 2 1 < Real.Gamma (2 - β) * (t 1 - t 0) ^ β := by
    rw [l1CompKernelP_rec t β (by decide) (by decide), show Finset.Ioc 1 2 = {2} by ext k; simp,
      Finset.sum_singleton, l1CompKernelP_self t β (by decide), hw11, hw22, hw21, inv_inv,
      show t 1 - t 0 = 1 by norm_num [t], Real.one_rpow, mul_one,
      show Real.Gamma (2 - β) *
          (((Real.Gamma (2 - β))⁻¹ - (Real.sqrt 2 - 1) / Real.Gamma (2 - β)) *
          Real.Gamma (2 - β)) = (2 - Real.sqrt 2) * Real.Gamma (2 - β) by
        field_simp [hG2_pos.ne']; ring]
    have hsqrt2 : (1 : ℝ) < Real.sqrt 2 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
    nlinarith
  refine ⟨l1MeshWeight_pos hβ1 ht (by decide) (by decide),
    by rw [l1CompKernelP_self t β (by decide), hw22, inv_inv]; norm_num [t], hP21_lt, ?_⟩
  intro v
  have hv_diff : l1CaputoDiff t β 0 v 1 = -((Real.Gamma (2 - β))⁻¹) := by
    simp [l1CaputoDiff_def, v, hw11]
  have hGhalf : 0 < Real.Gamma (1 / 2) := Real.Gamma_pos_of_pos (by norm_num)
  rw [hv_diff, show (t 1 - t 0) ^ β = 1 by norm_num [t], mul_one, hG2,
    show (1 : ℝ) - β = 1 / 2 by norm_num [β],
    show Real.Gamma (1 / 2) * -((1 / 2 * Real.Gamma (1 / 2))⁻¹) = -2 by field_simp [hGhalf.ne'],
    show Real.Gamma (1 / 2) * |-((1 / 2 * Real.Gamma (1 / 2))⁻¹)| = 2 by
      rw [abs_neg, abs_of_pos (inv_pos.mpr (by positivity))]; field_simp [hGhalf.ne']]
  norm_num [v]

end ConcreteWitnesses

end NumericalAnalysis
