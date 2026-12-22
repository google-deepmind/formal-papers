/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Calculus.BorelLemma
public import PaperLib.Geometry.Euclidean.WaveFront.CurveFlatness
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Topology.OpenPartialHomeomorph.Composition
import TauCeti.Analysis.Calculus.IteratedDeriv.Leibniz
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompLinear

/-!
# Planar Curve Cusps: Taylor Bridge, Predicates, and Jet Necessity

Foundations for local smooth $\mathcal{A}$-equivalence of low-order planar curve singularities,
preparing the full finite-jet normal-form classifications in
`PaperLib.Geometry.WaveFront.CuspNormalForm`:

1. **Taylor-sequence bridge and germ shift**: `WaveFront.taylorCoeff`, `WaveFront.seqMul`,
   `WaveFront.seqPow`, `WaveFront.taylorCoeff_mul`, `WaveFront.taylorCoeff_pow`,
   `WaveFront.taylorCoeff_comp_eq_sum`, `WaveFront.taylorCoeff_comp_pow`,
   `WaveFront.seqPow_succ_shift`, `WaveFront.isFlatDerivAt_sub_of_taylorCoeff_eq`, and
   `WaveFront.isCurveCrEquivAt_shift`.
2. **Singularity predicates and $5$-jet invariant**: `WaveFront.IsRegularCurveAt`,
   `WaveFront.IsCusp32At`, `WaveFront.IsCusp43At`, `WaveFront.IsCusp52At`,
   `WaveFront.IsCusp53At`, and `WaveFront.cusp52JetInvariant`, with congruence and
   reparametrization invariance.
3. **Regular curve recognition and cusp jet necessity**:
   `WaveFront.isRegularCurveAt_iff_isCurveAEquivAt`, `WaveFront.IsCusp32At.jet_nec`,
   `WaveFront.IsCusp43At.jet_nec`, `WaveFront.IsCusp52At.jet_nec`, and
   `WaveFront.IsCusp53At.jet_nec`.

## Main declarations

* `WaveFront.taylorCoeff`, `WaveFront.seqMul`, `WaveFront.seqPow`,
  `WaveFront.taylorCoeff_mul`, `WaveFront.taylorCoeff_pow`, `WaveFront.taylorCoeff_comp_eq_sum`,
  `WaveFront.taylorCoeff_comp_pow`, `WaveFront.seqPow_succ_shift`,
  `WaveFront.isCurveCrEquivAt_shift`.
* `WaveFront.IsRegularCurveAt`, `WaveFront.IsCusp32At`, `WaveFront.IsCusp43At`,
  `WaveFront.IsCusp52At`, `WaveFront.IsCusp53At`, `WaveFront.cusp52JetInvariant`.
* `WaveFront.isRegularCurveAt_iff_isCurveAEquivAt`, `WaveFront.IsCusp32At.jet_nec`,
  `WaveFront.IsCusp43At.jet_nec`, `WaveFront.IsCusp52At.jet_nec`, `WaveFront.IsCusp53At.jet_nec`.

## References

* Michał Zwierzyński, *Singularities of the Wigner Caustic and the Centre Symmetry Set of
  Frontal Curves in the Euclidean Plane*, arXiv:2609.14653 (2026) (source licensed under CC BY
  4.0).
-/

public section

noncomputable section

open Filter Set Topology WithLp
open scoped ContDiff Nat

namespace WaveFront

export PaperLib.WaveFront (
  curveDet2 curveDet2_def curveDet2_apply curveDet2_self curveDet2_antisymm
  curveDet2_add_left curveDet2_add_right curveDet2_sub_left curveDet2_sub_right
  curveDet2_smul_left curveDet2_smul_right curveDet2_toLp curveDet2_linearMap
  continuousLinearEquivOfCurveDet2NeZero continuousLinearEquivOfCurveDet2NeZero_apply
  toContinuousLinearMap_continuousLinearEquivOfCurveDet2NeZero
  IsCurveCrEquivAt isCurveCrEquivAt_def isCurveCrEquivAt_iff
  IsCurveAEquivAt isCurveAEquivAt_def isCurveAEquivAt_iff
  IsCurveCrEquivAt.refl IsCurveCrEquivAt.symm IsCurveCrEquivAt.trans
  IsCurveCrEquivAt.of_le IsCurveCrEquivAt.congr_left IsCurveCrEquivAt.congr_right
  IsCurveCrEquivAt.of_maps IsCurveCrEquivAt.exists_diffeo_data IsCurveCrEquivAt.contDiffAt_left
  IsCurveAEquivAt.refl IsCurveAEquivAt.symm IsCurveAEquivAt.trans
  IsCurveAEquivAt.congr_left IsCurveAEquivAt.congr_right
  IsCurveAEquivAt.isCurveCrEquivAt_one IsCurveAEquivAt.of_maps IsCurveAEquivAt.contDiffAt_left
  cuspModel cuspModel_def cuspModel_apply_zero cuspModel_apply_one
  cuspFiveFourPlusModel cuspFiveFourPlusModel_def
  cuspFiveFourPlusModel_apply_zero cuspFiveFourPlusModel_apply_one
  cuspFiveFourMinusModel cuspFiveFourMinusModel_def
  cuspFiveFourMinusModel_apply_zero cuspFiveFourMinusModel_apply_one
  contDiff_cuspModel contDiff_cuspFiveFourPlusModel contDiff_cuspFiveFourMinusModel
  exists_contDiffAt_pow_reparam
  exists_contDiffAt_isFlatDerivAt_comp_eq exists_contDiff_isFlatDerivAt_comp_eq
  isCurveAEquivAt_of_flat_perturbation_snd isCurveAEquivAt_of_flat_perturbation_fst
  not_isCurveCrEquivAt_one_cusp32_immersion isCurveAEquivAt_cusp32_add_expNegInvGlue
)

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-! ### 1. Taylor-sequence bridge, Borel matching, and germ shift -/

section TaylorBridge

/-- Normalized $k$-th Taylor coefficient $\frac{1}{k!} f^{(k)}(0)$ of $f : \mathbb{R} \to
\mathbb{R}$ at $0$. -/
def taylorCoeff (f : ℝ → ℝ) (k : ℕ) : ℝ := (k ! : ℝ)⁻¹ * iteratedDeriv k f 0

/-- Definitional unfolding of `WaveFront.taylorCoeff`. -/
theorem taylorCoeff_def (f : ℝ → ℝ) :
    taylorCoeff f = fun k : ℕ ↦ (k ! : ℝ)⁻¹ * iteratedDeriv k f 0 :=
  funext fun _ ↦ by rw [taylorCoeff]

/-- Evaluation of `WaveFront.taylorCoeff`. -/
@[simp, grind =]
theorem taylorCoeff_apply (f : ℝ → ℝ) (k : ℕ) :
    taylorCoeff f k = (k ! : ℝ)⁻¹ * iteratedDeriv k f 0 := by rw [taylorCoeff]

/-- Cauchy product $\sum_{i=0}^k a_i b_{k - i}$ of real sequences. -/
def seqMul (a b : ℕ → ℝ) (k : ℕ) : ℝ := ∑ i ∈ Finset.range (k + 1), a i * b (k - i)

/-- Definitional unfolding of `WaveFront.seqMul`. -/
theorem seqMul_def (a b : ℕ → ℝ) :
    seqMul a b = fun k : ℕ ↦ ∑ i ∈ Finset.range (k + 1), a i * b (k - i) :=
  funext fun _ ↦ by rw [seqMul]

/-- Evaluation of `WaveFront.seqMul`. -/
@[simp, grind =]
theorem seqMul_apply (a b : ℕ → ℝ) (k : ℕ) :
    seqMul a b k = ∑ i ∈ Finset.range (k + 1), a i * b (k - i) := by rw [seqMul]

/-- Formal Cauchy power $a^{*m}$ of a real sequence $a : \mathbb{N} \to \mathbb{R}$. -/
def seqPow (a : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, k => if k = 0 then 1 else 0
  | m + 1, k => seqMul a (seqPow a m) k

/-- Definitional unfolding of `WaveFront.seqPow` at exponent $0$. -/
theorem seqPow_zero_def (a : ℕ → ℝ) : seqPow a 0 = fun k ↦ if k = 0 then 1 else 0 :=
  funext fun _ ↦ by rw [seqPow]

/-- Definitional unfolding of `WaveFront.seqPow` at a successor exponent. -/
theorem seqPow_succ_def (a : ℕ → ℝ) (m : ℕ) : seqPow a (m + 1) = seqMul a (seqPow a m) :=
  funext fun _ ↦ by rw [seqPow]

/-- Evaluation of `WaveFront.seqPow` at exponent $0$. -/
@[simp, grind =]
theorem seqPow_zero_apply (a : ℕ → ℝ) (k : ℕ) :
    seqPow a 0 k = if k = 0 then 1 else 0 := by rw [seqPow]

/-- Evaluation of `WaveFront.seqPow` at a successor exponent. -/
@[simp, grind =]
theorem seqPow_succ_apply (a : ℕ → ℝ) (m k : ℕ) :
    seqPow a (m + 1) k = seqMul a (seqPow a m) k := by rw [seqPow]

/-- Sub-diagonal vanishing of formal sequence powers when $a_0 = 0$: `seqPow a m k = 0` for all
$k < m$. -/
theorem seqPow_eq_zero_of_lt {a : ℕ → ℝ} (ha0 : a 0 = 0) :
    ∀ {m k : ℕ}, k < m → seqPow a m k = 0
  | 0, _, hk => absurd hk (Nat.not_lt_zero _)
  | m + 1, k, hk => by
    rw [seqPow_succ_apply, seqMul_apply]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hi' : i < k + 1 := Finset.mem_range.mp hi
    rcases eq_or_ne i 0 with rfl | hi0
    · simp [ha0]
    · rw [seqPow_eq_zero_of_lt ha0 (by omega : k - i < m), mul_zero]

/-- Diagonal entry of formal sequence powers when $a_0 = 0$: `seqPow a m m = a 1 ^ m`. -/
theorem seqPow_self {a : ℕ → ℝ} (ha0 : a 0 = 0) : ∀ m : ℕ, seqPow a m m = a 1 ^ m
  | 0 => by simp
  | m + 1 => by
    rw [seqPow_succ_apply, seqMul_apply, Finset.sum_eq_single 1]
    · rw [Nat.add_sub_cancel, seqPow_self ha0 m, pow_succ']
    · intro i hi hi1
      have hi' : i < m + 2 := Finset.mem_range.mp hi
      rcases eq_or_ne i 0 with rfl | hi0
      · simp [ha0]
      · rw [seqPow_eq_zero_of_lt ha0 (by omega : m + 1 - i < m), mul_zero]
    · exact fun hmem ↦ absurd (Finset.mem_range.mpr (by omega)) hmem

private lemma seqPow_congr_le {a b : ℕ → ℝ} (ha0 : a 0 = 0) (hb0 : b 0 = 0) :
    ∀ {m r : ℕ}, (∀ j ≤ r + 1, a j = b j) → seqPow a m (m + r) = seqPow b m (m + r)
  | 0, _, _ => by simp
  | m + 1, r, h => by
    rw [seqPow_succ_apply, seqPow_succ_apply, seqMul_apply, seqMul_apply]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi' : i < m + 1 + r + 1 := Finset.mem_range.mp hi
    rcases eq_or_ne i 0 with rfl | hi0
    · simp [ha0, hb0]
    · by_cases hir : i ≤ r + 1
      · rw [h i hir, show m + 1 + r - i = m + (r + 1 - i) by omega,
          seqPow_congr_le ha0 hb0 (m := m) (r := r + 1 - i) (fun j hj ↦ h j (by omega))]
      · rw [seqPow_eq_zero_of_lt ha0 (by omega : m + 1 + r - i < m),
          seqPow_eq_zero_of_lt hb0 (by omega : m + 1 + r - i < m), mul_zero, mul_zero]

/-- **Linearization of formal powers along shifted indices**: when $s_0 = 0$ and $s_1 = 1$,
`seqPow s p (p + n + 1)` separates linearly into $p\, s_{n+2}$ plus a polynomial in
$(s_0, \dots, s_{n+1})$. -/
theorem seqPow_succ_shift {s : ℕ → ℝ} (hs0 : s 0 = 0) (hs1 : s 1 = 1) :
    ∀ (p n : ℕ), seqPow s p (p + n + 1) =
      (p : ℝ) * s (n + 2) + seqPow (fun j ↦ if j ≤ n + 1 then s j else 0) p (p + n + 1)
  | 0, _ => by simp
  | p + 1, n => by
    let t : ℕ → ℝ := fun j ↦ if j ≤ n + 1 then s j else 0
    have ht0 : t 0 = 0 := by simp [t, hs0]
    have ht1 : t 1 = 1 := by simp [t, hs1]
    have hsplit (f : ℕ → ℝ) (hf0 : f 0 = 0) : seqPow f (p + 1) (p + 1 + n + 1) =
        f 1 * seqPow f p (p + n + 1) + f (n + 2) * seqPow f p p +
          ∑ i ∈ Finset.Ico 2 (n + 2), f i * seqPow f p (p + 1 + n + 1 - i) := by
      rw [seqPow_succ_apply, seqMul_apply]
      have hsub : ∑ i ∈ Finset.range (p + 1 + n + 1 + 1), f i * seqPow f p (p + 1 + n + 1 - i) =
          ∑ i ∈ Finset.Ico 1 (n + 3), f i * seqPow f p (p + 1 + n + 1 - i) := by
        refine (Finset.sum_subset (fun i hi ↦ Finset.mem_range.mpr
          (by rw [Finset.mem_Ico] at hi; omega)) fun i hi hnot ↦ ?_).symm
        rw [Finset.mem_range] at hi; rw [Finset.mem_Ico, not_and, not_lt] at hnot
        rcases eq_or_ne i 0 with rfl | hi0
        · simp [hf0]
        · have := hnot (by omega)
          rw [seqPow_eq_zero_of_lt hf0 (by omega : p + 1 + n + 1 - i < p), mul_zero]
      rw [hsub, Finset.sum_Ico_succ_top (by omega), Finset.sum_eq_sum_Ico_succ_bot (by omega),
        show p + 1 + n + 1 - 1 = p + n + 1 by omega, show p + 1 + n + 1 - (n + 2) = p by omega]
      ring
    have hcongr : ∑ i ∈ Finset.Ico 2 (n + 2), s i * seqPow s p (p + 1 + n + 1 - i) =
        ∑ i ∈ Finset.Ico 2 (n + 2), t i * seqPow t p (p + 1 + n + 1 - i) :=
      Finset.sum_congr rfl fun i hi ↦ by
        rw [Finset.mem_Ico] at hi
        rw [show t i = s i by simp [t, (by omega : i ≤ n + 1)],
          show p + 1 + n + 1 - i = p + (n + 2 - i) by omega,
          seqPow_congr_le hs0 ht0 (fun j hj ↦ by simp [t, (by omega : j ≤ n + 1)])]
    rw [hsplit s hs0, hsplit t ht0, hs1, ht1, one_mul, one_mul, show t (n + 2) = 0 by simp [t],
      zero_mul, add_zero, seqPow_self hs0 p, hs1, one_pow, mul_one,
      seqPow_succ_shift hs0 hs1 p n, hcongr]
    push_cast; ring

/-- Taylor coefficient of a scalar multiple at $0$. -/
theorem taylorCoeff_const_mul (f : ℝ → ℝ) (c : ℝ) (k : ℕ) :
    taylorCoeff (fun t ↦ c * f t) k = c * taylorCoeff f k := by
  simp only [taylorCoeff_apply, iteratedDeriv_const_mul_field]; ring

/-- Taylor coefficient of a sum of locally $C^k$ functions at $0$. -/
theorem taylorCoeff_add {f g : ℝ → ℝ} {k : ℕ}
    (hf : ContDiffAt ℝ k f 0) (hg : ContDiffAt ℝ k g 0) :
    taylorCoeff (fun t ↦ f t + g t) k = taylorCoeff f k + taylorCoeff g k := by
  change (k ! : ℝ)⁻¹ * iteratedDeriv k (f + g) 0 = _
  rw [iteratedDeriv_add hf hg, taylorCoeff_apply, taylorCoeff_apply]; ring

/-- Taylor coefficient of a difference of locally $C^k$ functions at $0$. -/
theorem taylorCoeff_sub {f g : ℝ → ℝ} {k : ℕ}
    (hf : ContDiffAt ℝ k f 0) (hg : ContDiffAt ℝ k g 0) :
    taylorCoeff (fun t ↦ f t - g t) k = taylorCoeff f k - taylorCoeff g k := by
  change (k ! : ℝ)⁻¹ * iteratedDeriv k (f - g) 0 = _
  rw [iteratedDeriv_sub hf hg, taylorCoeff_apply, taylorCoeff_apply]; ring

/-- Taylor coefficient of the monomial $t \mapsto t^m$ at $0$. -/
theorem taylorCoeff_pow_nat (m k : ℕ) :
    taylorCoeff (fun t : ℝ ↦ t ^ m) k = if k = m then 1 else 0 := by
  rw [taylorCoeff_apply, iteratedDeriv_fun_pow_zero]
  split_ifs with h
  · subst h; simp [Nat.factorial_ne_zero]
  · simp

/-- Multiplying by $t^p$ shifts Taylor coefficients up by $p$. -/
theorem taylorCoeff_pow_mul_add (p i : ℕ) {g : ℝ → ℝ} (hg : ContDiffAt ℝ (p + i) g 0) :
    taylorCoeff (fun t ↦ t ^ p * g t) (p + i) = taylorCoeff g i := by
  simpa only [sub_zero, smul_eq_mul, taylorCoeff_apply] using
    TauCeti.inv_factorial_smul_iteratedDeriv_pow_sub_smul (a := (0 : ℝ)) p i hg

/-- Multiplying by $t^p$ kills all Taylor coefficients of order $k < p$. -/
theorem taylorCoeff_pow_mul_lt {p k : ℕ} (hk : k < p) {g : ℝ → ℝ} (hg : ContDiffAt ℝ k g 0) :
    taylorCoeff (fun t ↦ t ^ p * g t) k = 0 := by
  rw [taylorCoeff_apply]; change (k ! : ℝ)⁻¹ * iteratedDeriv k ((fun t : ℝ ↦ t ^ p) * g) 0 = 0
  rw [iteratedDeriv_mul (by fun_prop) hg, Finset.sum_eq_zero fun i hi ↦ by
    have hi' : i < k + 1 := Finset.mem_range.mp hi
    rw [iteratedDeriv_fun_pow_zero, ite_eq_right_iff.mpr (by omega), Nat.cast_zero, mul_zero,
      zero_mul], mul_zero]

/-- **Taylor product rule**: `taylorCoeff` converts pointwise products into Cauchy products
`WaveFront.seqMul`. -/
theorem taylorCoeff_mul {f g : ℝ → ℝ} {k : ℕ}
    (hf : ContDiffAt ℝ k f 0) (hg : ContDiffAt ℝ k g 0) :
    taylorCoeff (fun t ↦ f t * g t) k = seqMul (taylorCoeff f) (taylorCoeff g) k := by
  rw [taylorCoeff_apply, seqMul_apply]; change (k ! : ℝ)⁻¹ * iteratedDeriv k (f * g) 0 = _
  rw [iteratedDeriv_mul hf hg, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have h1 : (i ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr i.factorial_ne_zero
  have h2 : ((k - i)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (k - i).factorial_ne_zero
  have hk : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have hchoose : (k.choose i : ℝ) = (k ! : ℝ) / ((i ! : ℝ) * ((k - i)! : ℝ)) := by
    field_simp; exact_mod_cast Nat.choose_mul_factorial_mul_factorial hik
  rw [taylorCoeff_apply, taylorCoeff_apply, hchoose]; field_simp

/-- **Taylor power rule**: `taylorCoeff` converts pointwise $m$-th powers into formal sequence
powers `WaveFront.seqPow`. -/
theorem taylorCoeff_pow {f : ℝ → ℝ} {k : ℕ} (hf : ContDiffAt ℝ k f 0) :
    ∀ m : ℕ, taylorCoeff (fun t ↦ f t ^ m) k = seqPow (taylorCoeff f) m k
  | 0 => by
    simp only [pow_zero, seqPow_zero_apply, taylorCoeff_apply]
    rcases k with _ | j <;> simp [iteratedDeriv_zero, iteratedDeriv_succ']
  | m + 1 => by
    rw [show (fun t : ℝ ↦ f t ^ (m + 1)) = fun t ↦ f t * f t ^ m from funext fun _ ↦ pow_succ' _ _,
      taylorCoeff_mul hf (hf.pow m), seqPow_succ_apply]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi' : i < k + 1 := Finset.mem_range.mp hi
    rw [taylorCoeff_pow (hf.of_le (by exact_mod_cast (by omega : k - i ≤ k))) m]

/-- **Taylor composition formula**: for smooth $\gamma, \sigma$ with $\sigma(0) = 0$, the $k$-th
Taylor coefficient of $\gamma \circ \sigma$ at $0$ expands as
$\sum_{m=0}^k \mathrm{taylorCoeff}(\gamma, m)\,\mathrm{seqPow}(\mathrm{taylorCoeff}\,\sigma, m, k)$.
-/
theorem taylorCoeff_comp_eq_sum {γ σ : ℝ → ℝ} (hγ : ContDiffAt ℝ ∞ γ 0)
    (hσ : ContDiffAt ℝ ∞ σ 0) (hσ0 : σ 0 = 0) (k : ℕ) :
    taylorCoeff (fun t ↦ γ (σ t)) k =
      ∑ m ∈ Finset.range (k + 1), taylorCoeff γ m * seqPow (taylorCoeff σ) m k := by
  let P : ℝ → ℝ := fun s ↦ ∑ m ∈ Finset.range (k + 1), taylorCoeff γ m * s ^ m
  have hP_cd : ContDiff ℝ ∞ P := ContDiff.sum fun _ _ ↦ contDiff_const.mul (contDiff_id.pow _)
  have hP_deriv : ∀ n < k + 1, iteratedDeriv n P 0 = iteratedDeriv n γ 0 := fun n hn ↦ by
    have hsum : iteratedDeriv n P 0 =
        ∑ m ∈ Finset.range (k + 1), taylorCoeff γ m * iteratedDeriv n (fun s : ℝ ↦ s ^ m) 0 := by
      dsimp only [P]
      rw [iteratedDeriv_fun_sum (fun _ _ ↦ (contDiff_const.mul (contDiff_id.pow _)).contDiffAt)]
      exact Finset.sum_congr rfl fun m _ ↦ iteratedDeriv_const_mul_field (taylorCoeff γ m) _
    rw [hsum, Finset.sum_eq_single n]
    · rw [iteratedDeriv_fun_pow_zero, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), taylorCoeff_apply]
      field_simp [Nat.cast_ne_zero.mpr n.factorial_ne_zero]
    · intro j _ hjn
      rw [iteratedDeriv_fun_pow_zero, ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hjn),
        Nat.cast_zero, mul_zero]
    · exact fun hn_mem ↦ absurd (Finset.mem_range.mpr hn) hn_mem
  have hh_van : ∀ n < k + 1, iteratedDeriv n (fun s ↦ γ s - P s) 0 = 0 := fun n hn ↦ by
    change iteratedDeriv n (γ - P) 0 = 0
    rw [iteratedDeriv_sub (hγ.of_le (by simp)) (hP_cd.contDiffAt.of_le (by simp)),
      hP_deriv n hn, sub_self]
  obtain ⟨r, _, hr_fac, _, _⟩ :=
    ContDiff.exists_contDiffAt_eq_pow_mul_real (hγ.sub hP_cd.contDiffAt) hh_van
  obtain ⟨u, hu_cd, hu_eq, _, _⟩ := ContDiff.exists_contDiffAt_eq_pow_mul_real hσ (m := 1)
    (fun n hn ↦ by cases n with | zero => simpa [iteratedDeriv_zero] using hσ0 | succ => omega)
  have htend : Tendsto σ (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ)) := by simpa [hσ0] using hσ.continuousAt.tendsto
  have hcomp_eq : (fun t ↦ γ (σ t) - P (σ t)) =ᶠ[𝓝 (0 : ℝ)]
      fun t ↦ t ^ (k + 1) * (u t ^ (k + 1) * r (σ t)) := by
    filter_upwards [htend.eventually hr_fac, hu_eq] with t ht htu
    rw [ht, htu, pow_one, mul_pow]; ring
  have hk_le : ((k : ℕ) : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
  have hsub_zero : iteratedDeriv k (fun t ↦ γ (σ t) - P (σ t)) 0 = 0 := by
    rw [hcomp_eq.iteratedDeriv_eq k]
    have htc := taylorCoeff_pow_mul_lt (Nat.lt_succ_self k)
      (((hu_cd.pow (k + 1)).mul ((hσ0.symm ▸ (by assumption : ContDiffAt ℝ ∞ r 0)).comp 0
        hσ)).of_le hk_le)
    rw [taylorCoeff_apply, mul_eq_zero] at htc
    exact htc.resolve_left (inv_ne_zero (Nat.cast_ne_zero.mpr k.factorial_ne_zero))
  have hsub := taylorCoeff_sub (f := fun t ↦ γ (σ t)) (g := fun t ↦ P (σ t))
    (((hσ0.symm ▸ hγ).comp 0 hσ).of_le hk_le) ((hP_cd.contDiffAt.comp 0 hσ).of_le hk_le)
  rw [taylorCoeff_apply, hsub_zero, mul_zero] at hsub
  rw [show taylorCoeff (fun t ↦ γ (σ t)) k = taylorCoeff (fun t ↦ P (σ t)) k by linarith,
    show (fun t ↦ P (σ t)) = fun t ↦ ∑ m ∈ Finset.range (k + 1), taylorCoeff γ m * σ t ^ m
      from funext fun _ ↦ by simp [P],
    taylorCoeff_apply, iteratedDeriv_fun_sum
      (fun _ _ ↦ (contDiffAt_const.mul ((hσ.of_le hk_le).pow _))), Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [iteratedDeriv_const_mul_field, ← mul_assoc, mul_comm (k ! : ℝ)⁻¹, mul_assoc]
  congr 1; simpa only [taylorCoeff_apply] using taylorCoeff_pow (hσ.of_le hk_le) m

private lemma seqPow_indicator {p : ℕ} (hp : 1 ≤ p) :
    ∀ (m k : ℕ), seqPow (fun j ↦ if j = p then (1 : ℝ) else 0) m k = if k = m * p then 1 else 0
  | 0, k => by simp
  | m + 1, k => by
    rw [seqPow_succ_apply, seqMul_apply]; simp_rw [seqPow_indicator hp m]
    by_cases hpk : p ≤ k
    · rw [Finset.sum_eq_single p]
      · simp only [↓reduceIte, one_mul]
        split_ifs with h1 h2 h2 <;> try rfl
        · exact absurd (by rw [Nat.succ_mul]; omega) h2
        · exact absurd (by rw [Nat.succ_mul] at h2; omega) h1
      · intro i _ hip; simp [hip]
      · exact fun h ↦ absurd (Finset.mem_range.mpr (by omega)) h
    · have hne : k ≠ (m + 1) * p := by nlinarith
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne)]
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hi' : i < k + 1 := Finset.mem_range.mp hi
      rw [ite_eq_right_iff.mpr (by omega), zero_mul]

/-- **Taylor composition with monomials**: for $p \ge 1$ and smooth $g$, the $k$-th Taylor
coefficient of $t \mapsto g(t^p)$ at $0$ is `taylorCoeff g (k / p)` when $p \mid k$, and $0$
otherwise. -/
theorem taylorCoeff_comp_pow {g : ℝ → ℝ} (hg : ContDiffAt ℝ ∞ g 0) {p : ℕ} (hp : 1 ≤ p)
    (k : ℕ) :
    taylorCoeff (fun t ↦ g (t ^ p)) k = if p ∣ k then taylorCoeff g (k / p) else 0 := by
  have hp0 : p ≠ 0 := by omega
  have hpow : ContDiffAt ℝ ∞ (fun t : ℝ ↦ t ^ p) 0 := contDiffAt_id.pow p
  rw [taylorCoeff_comp_eq_sum hg hpow (zero_pow hp0) k,
    show taylorCoeff (fun t : ℝ ↦ t ^ p) = fun j ↦ if j = p then (1 : ℝ) else 0
      from funext (taylorCoeff_pow_nat p)]
  simp_rw [seqPow_indicator hp]
  split_ifs with hdiv
  · obtain ⟨m, hm⟩ := hdiv
    rw [show k / p = m by rw [hm, Nat.mul_div_cancel_left _ hp], Finset.sum_eq_single m]
    · simp [hm, mul_comm]
    · intro j _ hjm
      have hne : k ≠ j * p := fun h ↦ hjm (mul_left_cancel₀ hp0 (by linarith)).symm
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne), mul_zero]
    · exact fun hm_mem ↦ absurd (Finset.mem_range.mpr (by nlinarith)) hm_mem
  · refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hne : k ≠ j * p := fun heq ↦ hdiv ⟨j, by rw [heq, mul_comm]⟩
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne), mul_zero]

/-- If two smooth functions at $0$ have identical Taylor coefficients of every order at $0$, their
difference is flat at $0$. -/
theorem isFlatDerivAt_sub_of_taylorCoeff_eq {f g : ℝ → ℝ}
    (hf : ContDiffAt ℝ ∞ f 0) (hg : ContDiffAt ℝ ∞ g 0)
    (heq : ∀ k : ℕ, taylorCoeff f k = taylorCoeff g k) :
    ContDiff.IsFlatDerivAt (fun t ↦ f t - g t) 0 := by
  rw [ContDiff.isFlatDerivAt_iff]; intro k; change iteratedDeriv k (f - g) 0 = 0
  rw [iteratedDeriv_sub (hf.of_le (WithTop.coe_le_coe.mpr le_top))
    (hg.of_le (WithTop.coe_le_coe.mpr le_top))]
  have hk := heq k; simp only [taylorCoeff_apply] at hk
  linarith [mul_left_cancel₀ (inv_ne_zero (Nat.cast_ne_zero.mpr k.factorial_ne_zero)) hk]

/-- Translating both source and target maps $(f, t_0) \mapsto (t \mapsto f(t_0 + t) - f(t_0), 0)$
is a $C^r$ $\mathcal{A}$-equivalence for every smoothness order $r$. -/
theorem isCurveCrEquivAt_shift (r : WithTop ℕ∞) (f : ℝ → ℝ²) (t₀ : ℝ) :
    IsCurveCrEquivAt r f (fun t ↦ f (t₀ + t) - f t₀) t₀ 0 := by
  rw [isCurveCrEquivAt_iff]
  refine ⟨(Homeomorph.subRight t₀).toOpenPartialHomeomorph,
    (Homeomorph.subRight (f t₀)).toOpenPartialHomeomorph, mem_univ t₀, sub_self t₀,
    (contDiff_id.sub contDiff_const).contDiffAt, (contDiff_id.add contDiff_const).contDiffAt,
    mem_univ (f t₀), by simp, (contDiff_id.sub contDiff_const).contDiffAt,
    (contDiff_id.add contDiff_const).contDiffAt, Eventually.of_forall fun _ ↦ by simp⟩

/-- Translation equivalence at the origin for continuous curves. -/
theorem isCurveCrEquivAt_shift_iff {r : WithTop ℕ∞} {f g : ℝ → ℝ²} {t₀ t₂ : ℝ}
    (hf : ContinuousAt f t₀) :
    IsCurveCrEquivAt r f g t₀ t₂ ↔ IsCurveCrEquivAt r (fun t ↦ f (t₀ + t) - f t₀) g 0 t₂ := by
  have hs := isCurveCrEquivAt_shift r f t₀
  have hf0 : ContinuousAt (fun t ↦ f (t₀ + t) - f t₀) 0 :=
    (hf.comp_of_eq (continuousAt_const.add continuousAt_id) (add_zero t₀)).sub continuousAt_const
  exact ⟨fun h ↦ (hs.symm hf).trans hf0 h, fun h ↦ hs.trans hf h⟩

/-- Smooth ($r = \infty$) specialization of `WaveFront.isCurveCrEquivAt_shift`. -/
theorem isCurveAEquivAt_shift (f : ℝ → ℝ²) (t₀ : ℝ) :
    IsCurveAEquivAt f (fun t ↦ f (t₀ + t) - f t₀) t₀ 0 :=
  isCurveAEquivAt_def _ _ _ _ |>.mpr (isCurveCrEquivAt_shift ∞ f t₀)

/-- Smooth ($r = \infty$) specialization of `WaveFront.isCurveCrEquivAt_shift_iff`. -/
theorem isCurveAEquivAt_shift_iff {f g : ℝ → ℝ²} {t₀ t₂ : ℝ} (hf : ContinuousAt f t₀) :
    IsCurveAEquivAt f g t₀ t₂ ↔ IsCurveAEquivAt (fun t ↦ f (t₀ + t) - f t₀) g 0 t₂ := by
  rw [isCurveAEquivAt_def, isCurveAEquivAt_def]; exact isCurveCrEquivAt_shift_iff hf

private lemma exists_localInverse_of_deriv_ne_zero {r : WithTop ℕ∞} (hr : 1 ≤ r)
    {σ : ℝ → ℝ} {t₀ : ℝ} (hσ : ContDiffAt ℝ r σ t₀) (hσ' : deriv σ t₀ ≠ 0) :
    ∃ σ_oph : OpenPartialHomeomorph ℝ ℝ,
      t₀ ∈ σ_oph.source ∧ σ_oph t₀ = σ t₀ ∧ (∀ t, σ_oph t = σ t) ∧
      ContDiffAt ℝ r σ_oph t₀ ∧ ContDiffAt ℝ r σ_oph.symm (σ t₀) ∧
      deriv σ_oph.symm (σ t₀) ≠ 0 := by
  have hr0 : r ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hr)
  let Lσ : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 (deriv σ t₀) hσ')
  have hσ_da : DifferentiableAt ℝ σ t₀ := (hσ.of_le hr).differentiableAt one_ne_zero
  have hσ_fd : HasFDerivAt σ (Lσ : ℝ →L[ℝ] ℝ) t₀ := hσ_da.hasDerivAt.hasFDerivAt.congr_fderiv
    (by ext; simp [Lσ, ContinuousLinearEquiv.unitsEquivAut_apply])
  let σ_oph := hσ.toOpenPartialHomeomorph σ hσ_fd hr0
  have hmem := hσ.mem_toOpenPartialHomeomorph_source hσ_fd hr0
  have hsymm : ContDiffAt ℝ r σ_oph.symm (σ t₀) := hσ.to_localInverse hσ_fd hr0
  have h_id : (σ_oph.symm ∘ σ) =ᶠ[𝓝 t₀] id := by
    filter_upwards [σ_oph.open_source.mem_nhds hmem] with t ht; exact σ_oph.left_inv ht
  have hmul : deriv σ_oph.symm (σ t₀) * deriv σ t₀ = 1 := by
    have hd := h_id.deriv_eq; rw [deriv_id] at hd
    rw [(((hsymm.of_le hr).differentiableAt one_ne_zero).hasDerivAt.comp t₀
      hσ_da.hasDerivAt).deriv] at hd; exact hd
  exact ⟨σ_oph, hmem, rfl, fun _ ↦ rfl, hσ, hsymm, left_ne_zero_of_mul_eq_one hmul⟩

/-- Precomposing the left curve by a local $C^r$ diffeomorphism ($r \ge 1$) preserves local $C^r$
$\mathcal{A}$-equivalence without any continuity assumption on $f$. -/
theorem IsCurveCrEquivAt.comp_reparam_iff {r : WithTop ℕ∞} (hr : 1 ≤ r)
    {f g : ℝ → ℝ²} {σ : ℝ → ℝ} {t₀ t₂ : ℝ}
    (hσ : ContDiffAt ℝ r σ t₀) (hσ' : deriv σ t₀ ≠ 0) :
    IsCurveCrEquivAt r (f ∘ σ) g t₀ t₂ ↔ IsCurveCrEquivAt r f g (σ t₀) t₂ := by
  obtain ⟨σ_oph, hmem_src, hσ_eq, hσ_fun, hσ_cd, hσ_symm, _⟩ :=
    exists_localInverse_of_deriv_ne_zero hr hσ hσ'
  let σ_inv : OpenPartialHomeomorph ℝ ℝ := σ_oph.symm
  have hmem_tgt : σ t₀ ∈ σ_oph.target := hσ_eq ▸ σ_oph.map_source hmem_src
  have hinv_eq : σ_inv (σ t₀) = t₀ := hσ_eq ▸ σ_oph.left_inv hmem_src
  constructor
  · intro h; rw [isCurveCrEquivAt_iff] at h ⊢
    obtain ⟨τ, Ψ, ht₀, hτt, hτ, hτs, hft₀, hΨft, hΨ, hΨs, heq⟩ := h
    have hτ' : ContDiffAt ℝ r (τ : ℝ → ℝ) (σ_inv (σ t₀)) := by rwa [hinv_eq]
    have hσ'' : ContDiffAt ℝ r (σ_inv.symm : ℝ → ℝ) (τ.symm t₂) := by
      have hleft : τ.symm t₂ = t₀ := hτt ▸ τ.left_inv ht₀
      rw [hleft]; exact hσ_cd
    refine ⟨σ_inv.trans τ, Ψ, ⟨hmem_tgt, by simpa [hinv_eq] using ht₀⟩,
      by simp [hinv_eq, hτt], hτ'.comp (σ t₀) hσ_symm, hσ''.comp t₂ hτs, hft₀, hΨft, hΨ, hΨs, ?_⟩
    filter_upwards [(σ_inv.continuousAt hmem_tgt).tendsto.eventually (hinv_eq ▸ heq),
      σ_oph.open_target.mem_nhds hmem_tgt] with s hs_eq hs_tgt
    change Ψ (f s) = g (τ (σ_inv s))
    conv_lhs => rw [← show σ (σ_inv s) = s by rw [← hσ_fun]; exact σ_oph.right_inv hs_tgt]
    exact hs_eq
  · intro h; rw [isCurveCrEquivAt_iff] at h ⊢
    obtain ⟨τ, Ψ, hσt₀, hτt, hτ, hτs, hft₀, hΨft, hΨ, hΨs, heq⟩ := h
    have hτ' : ContDiffAt ℝ r (τ : ℝ → ℝ) (σ_oph t₀) := by rwa [hσ_eq]
    have hσ_symm' : ContDiffAt ℝ r (σ_oph.symm : ℝ → ℝ) (τ.symm t₂) := by
      have hleft : τ.symm t₂ = σ t₀ := hτt ▸ τ.left_inv hσt₀
      rw [hleft]; exact hσ_symm
    refine ⟨σ_oph.trans τ, Ψ, ⟨hmem_src, by simpa [hσ_eq] using hσt₀⟩,
      by simp [hσ_eq, hτt], hτ'.comp t₀ hσ_cd, hσ_symm'.comp t₂ hτs, hft₀, hΨft, hΨ, hΨs, ?_⟩
    filter_upwards [hσ.continuousAt.tendsto.eventually heq] with t ht
    simpa only [OpenPartialHomeomorph.trans_apply, hσ_fun, Function.comp_apply] using ht

/-- Smooth ($r = \infty$) specialization of `WaveFront.IsCurveCrEquivAt.comp_reparam_iff`. -/
theorem IsCurveAEquivAt.comp_reparam_iff {f g : ℝ → ℝ²} {σ : ℝ → ℝ} {t₀ t₂ : ℝ}
    (hσ : ContDiffAt ℝ ∞ σ t₀) (hσ' : deriv σ t₀ ≠ 0) :
    IsCurveAEquivAt (f ∘ σ) g t₀ t₂ ↔ IsCurveAEquivAt f g (σ t₀) t₂ := by
  rw [isCurveAEquivAt_def, isCurveAEquivAt_def]
  exact IsCurveCrEquivAt.comp_reparam_iff (by simp) hσ hσ'

end TaylorBridge


/-! ### 2. Curve singularity predicates, 5-jet invariant, and invariance API -/

section Predicates

/-- A planar curve $f : \mathbb{R} \to \mathbb{R}^2$ is **regular** at $t_0$ if it is $C^\infty$
at $t_0$ with nonvanishing velocity $f'(t_0) \neq 0$. -/
def IsRegularCurveAt (f : ℝ → ℝ²) (t₀ : ℝ) : Prop :=
  ContDiffAt ℝ ∞ f t₀ ∧ deriv f t₀ ≠ 0

/-- Definitional unfolding of `WaveFront.IsRegularCurveAt`. -/
theorem isRegularCurveAt_def (f : ℝ → ℝ²) (t₀ : ℝ) :
    IsRegularCurveAt f t₀ ↔ ContDiffAt ℝ ∞ f t₀ ∧ deriv f t₀ ≠ 0 := by
  rw [IsRegularCurveAt]

/-- Simp characterization of `WaveFront.IsRegularCurveAt`. -/
@[simp, grind =]
theorem isRegularCurveAt_iff (f : ℝ → ℝ²) (t₀ : ℝ) :
    IsRegularCurveAt f t₀ ↔ ContDiffAt ℝ ∞ f t₀ ∧ deriv f t₀ ≠ 0 := by
  rw [IsRegularCurveAt]

/-- Smoothness at $t_0$ extracted from `WaveFront.IsRegularCurveAt`. -/
theorem IsRegularCurveAt.contDiffAt {f : ℝ → ℝ²} {t₀ : ℝ} (h : IsRegularCurveAt f t₀) :
    ContDiffAt ℝ ∞ f t₀ := h.1

/-- Nonvanishing velocity at $t_0$ extracted from `WaveFront.IsRegularCurveAt`. -/
theorem IsRegularCurveAt.deriv_ne_zero {f : ℝ → ℝ²} {t₀ : ℝ} (h : IsRegularCurveAt f t₀) :
    deriv f t₀ ≠ 0 := h.2

/-- Regularity is invariant under replacing $f$ by an eventually equal curve near $t_0$. -/
theorem IsRegularCurveAt.congr_eventuallyEq {f f' : ℝ → ℝ²} {t₀ : ℝ}
    (hff' : f' =ᶠ[𝓝 t₀] f) (h : IsRegularCurveAt f t₀) : IsRegularCurveAt f' t₀ :=
  ⟨h.1.congr_of_eventuallyEq hff', by rw [hff'.deriv_eq]; exact h.2⟩

/-- Regularity is invariant under local smooth reparametrization. -/
theorem IsRegularCurveAt.comp_reparam {f : ℝ → ℝ²} {σ : ℝ → ℝ} {t₀ : ℝ}
    (hσ : ContDiffAt ℝ ∞ σ t₀) (hσ' : deriv σ t₀ ≠ 0) :
    IsRegularCurveAt (f ∘ σ) t₀ ↔ IsRegularCurveAt f (σ t₀) := by
  obtain ⟨σ_oph, hmem, hσ_eq, hσ_fun, _, hσ_symm, _⟩ :=
    exists_localInverse_of_deriv_ne_zero (by simp : (1 : WithTop ℕ∞) ≤ ∞) hσ hσ'
  have hσ_da : DifferentiableAt ℝ σ t₀ := (hσ.of_le (by simp)).differentiableAt one_ne_zero
  constructor
  · intro ⟨hfs, hfs'⟩
    have hf_cd : ContDiffAt ℝ ∞ f (σ t₀) := by
      have hfs' : ContDiffAt ℝ ∞ (f ∘ σ) (σ_oph.symm (σ t₀)) := by
        rwa [← hσ_eq, σ_oph.left_inv hmem]
      refine (hfs'.comp (σ t₀) hσ_symm).congr_of_eventuallyEq ?_
      filter_upwards [σ_oph.open_target.mem_nhds (hσ_eq ▸ σ_oph.map_source hmem)] with s hs
      change f s = f (σ (σ_oph.symm s)); rw [← hσ_fun, σ_oph.right_inv hs]
    have hch : deriv (f ∘ σ) t₀ = deriv σ t₀ • deriv f (σ t₀) :=
      (((hf_cd.of_le (by simp)).differentiableAt one_ne_zero).hasDerivAt.scomp t₀
        hσ_da.hasDerivAt).deriv
    exact ⟨hf_cd, fun hf0 ↦ hfs' (by rw [hch, hf0, smul_zero])⟩
  · intro ⟨hf, hf'⟩
    have hch : deriv (f ∘ σ) t₀ = deriv σ t₀ • deriv f (σ t₀) :=
      (((hf.of_le (by simp)).differentiableAt one_ne_zero).hasDerivAt.scomp t₀
        hσ_da.hasDerivAt).deriv
    exact ⟨hf.comp t₀ hσ, by rw [hch]; exact smul_ne_zero hσ' hf'⟩

/-- Ordinary $(2, 3)$-cusp predicate: $(f, t_0)$ is locally smoothly $\mathcal{A}$-equivalent to
$t \mapsto (t^2, t^3)$ at $0$. -/
def IsCusp32At (f : ℝ → ℝ²) (t₀ : ℝ) : Prop := IsCurveAEquivAt f (cuspModel 2 3) t₀ 0

/-- Definitional unfolding of `WaveFront.IsCusp32At`. -/
theorem isCusp32At_def (f : ℝ → ℝ²) (t₀ : ℝ) :
    IsCusp32At f t₀ ↔ IsCurveAEquivAt f (cuspModel 2 3) t₀ 0 := by rw [IsCusp32At]

/-- Simp characterization of `WaveFront.IsCusp32At`. -/
@[simp, grind =]
theorem isCusp32At_iff_exists (f : ℝ → ℝ²) (t₀ : ℝ) :
    IsCusp32At f t₀ ↔
      ∃ (σ : OpenPartialHomeomorph ℝ ℝ) (Ψ : OpenPartialHomeomorph ℝ² ℝ²),
        t₀ ∈ σ.source ∧ σ t₀ = 0 ∧ ContDiffAt ℝ ∞ σ t₀ ∧ ContDiffAt ℝ ∞ σ.symm 0 ∧
        f t₀ ∈ Ψ.source ∧ Ψ (f t₀) = cuspModel 2 3 0 ∧ ContDiffAt ℝ ∞ Ψ (f t₀) ∧
          ContDiffAt ℝ ∞ Ψ.symm (cuspModel 2 3 0) ∧
        ∀ᶠ t in 𝓝 t₀, Ψ (f t) = cuspModel 2 3 (σ t) := by rw [IsCusp32At, isCurveAEquivAt_iff]

/-- $(3, 4)$-cusp predicate: $(f, t_0)$ is locally smoothly $\mathcal{A}$-equivalent to
$t \mapsto (t^3, t^4)$ at $0$. -/
def IsCusp43At (f : ℝ → ℝ²) (t₀ : ℝ) : Prop := IsCurveAEquivAt f (cuspModel 3 4) t₀ 0

/-- Definitional unfolding of `WaveFront.IsCusp43At`. -/
theorem isCusp43At_def (f : ℝ → ℝ²) (t₀ : ℝ) :
    IsCusp43At f t₀ ↔ IsCurveAEquivAt f (cuspModel 3 4) t₀ 0 := by rw [IsCusp43At]

/-- Simp characterization of `WaveFront.IsCusp43At`. -/
@[simp, grind =]
theorem isCusp43At_iff_exists (f : ℝ → ℝ²) (t₀ : ℝ) :
    IsCusp43At f t₀ ↔
      ∃ (σ : OpenPartialHomeomorph ℝ ℝ) (Ψ : OpenPartialHomeomorph ℝ² ℝ²),
        t₀ ∈ σ.source ∧ σ t₀ = 0 ∧ ContDiffAt ℝ ∞ σ t₀ ∧ ContDiffAt ℝ ∞ σ.symm 0 ∧
        f t₀ ∈ Ψ.source ∧ Ψ (f t₀) = cuspModel 3 4 0 ∧ ContDiffAt ℝ ∞ Ψ (f t₀) ∧
          ContDiffAt ℝ ∞ Ψ.symm (cuspModel 3 4 0) ∧
        ∀ᶠ t in 𝓝 t₀, Ψ (f t) = cuspModel 3 4 (σ t) := by rw [IsCusp43At, isCurveAEquivAt_iff]

/-- $(2, 5)$-cusp (rhamphoid cusp) predicate: $(f, t_0)$ is locally smoothly
$\mathcal{A}$-equivalent to $t \mapsto (t^2, t^5)$ at $0$. -/
def IsCusp52At (f : ℝ → ℝ²) (t₀ : ℝ) : Prop := IsCurveAEquivAt f (cuspModel 2 5) t₀ 0

/-- Definitional unfolding of `WaveFront.IsCusp52At`. -/
theorem isCusp52At_def (f : ℝ → ℝ²) (t₀ : ℝ) :
    IsCusp52At f t₀ ↔ IsCurveAEquivAt f (cuspModel 2 5) t₀ 0 := by rw [IsCusp52At]

/-- Simp characterization of `WaveFront.IsCusp52At`. -/
@[simp, grind =]
theorem isCusp52At_iff_exists (f : ℝ → ℝ²) (t₀ : ℝ) :
    IsCusp52At f t₀ ↔
      ∃ (σ : OpenPartialHomeomorph ℝ ℝ) (Ψ : OpenPartialHomeomorph ℝ² ℝ²),
        t₀ ∈ σ.source ∧ σ t₀ = 0 ∧ ContDiffAt ℝ ∞ σ t₀ ∧ ContDiffAt ℝ ∞ σ.symm 0 ∧
        f t₀ ∈ Ψ.source ∧ Ψ (f t₀) = cuspModel 2 5 0 ∧ ContDiffAt ℝ ∞ Ψ (f t₀) ∧
          ContDiffAt ℝ ∞ Ψ.symm (cuspModel 2 5 0) ∧
        ∀ᶠ t in 𝓝 t₀, Ψ (f t) = cuspModel 2 5 (σ t) := by rw [IsCusp52At, isCurveAEquivAt_iff]

/-- $(3, 5)$-cusp predicate: $(f, t_0)$ is locally smoothly $\mathcal{A}$-equivalent to
$t \mapsto (t^3, t^5)$ at $0$. -/
def IsCusp53At (f : ℝ → ℝ²) (t₀ : ℝ) : Prop := IsCurveAEquivAt f (cuspModel 3 5) t₀ 0

/-- Definitional unfolding of `WaveFront.IsCusp53At`. -/
theorem isCusp53At_def (f : ℝ → ℝ²) (t₀ : ℝ) :
    IsCusp53At f t₀ ↔ IsCurveAEquivAt f (cuspModel 3 5) t₀ 0 := by rw [IsCusp53At]

/-- Simp characterization of `WaveFront.IsCusp53At`. -/
@[simp, grind =]
theorem isCusp53At_iff_exists (f : ℝ → ℝ²) (t₀ : ℝ) :
    IsCusp53At f t₀ ↔
      ∃ (σ : OpenPartialHomeomorph ℝ ℝ) (Ψ : OpenPartialHomeomorph ℝ² ℝ²),
        t₀ ∈ σ.source ∧ σ t₀ = 0 ∧ ContDiffAt ℝ ∞ σ t₀ ∧ ContDiffAt ℝ ∞ σ.symm 0 ∧
        f t₀ ∈ Ψ.source ∧ Ψ (f t₀) = cuspModel 3 5 0 ∧ ContDiffAt ℝ ∞ Ψ (f t₀) ∧
          ContDiffAt ℝ ∞ Ψ.symm (cuspModel 3 5 0) ∧
        ∀ᶠ t in 𝓝 t₀, Ψ (f t) = cuspModel 3 5 (σ t) := by rw [IsCusp53At, isCurveAEquivAt_iff]

/-- Relative $5$-jet invariant distinguishing $(2, 5)$-cusps from $(t^2, t^4)$ when $f'(t_0) = 0$,
$f''(t_0) \neq 0$, and $\det(f''(t_0), f'''(t_0)) = 0$:
$$3 \det(f''(t_0), f^{(5)}(t_0)) - 10 \det(f'''(t_0), f^{(4)}(t_0)).$$ -/
def cusp52JetInvariant (f : ℝ → ℝ²) (t₀ : ℝ) : ℝ :=
  3 * curveDet2 (iteratedDeriv 2 f t₀) (iteratedDeriv 5 f t₀) -
    10 * curveDet2 (iteratedDeriv 3 f t₀) (iteratedDeriv 4 f t₀)

/-- Definitional unfolding of `WaveFront.cusp52JetInvariant`. -/
theorem cusp52JetInvariant_def (f : ℝ → ℝ²) (t₀ : ℝ) :
    cusp52JetInvariant f t₀ =
      3 * curveDet2 (iteratedDeriv 2 f t₀) (iteratedDeriv 5 f t₀) -
        10 * curveDet2 (iteratedDeriv 3 f t₀) (iteratedDeriv 4 f t₀) := by rw [cusp52JetInvariant]

/-- Evaluation of `WaveFront.cusp52JetInvariant`. -/
@[simp, grind =]
theorem cusp52JetInvariant_apply (f : ℝ → ℝ²) (t₀ : ℝ) :
    cusp52JetInvariant f t₀ =
      3 * curveDet2 (iteratedDeriv 2 f t₀) (iteratedDeriv 5 f t₀) -
        10 * curveDet2 (iteratedDeriv 3 f t₀) (iteratedDeriv 4 f t₀) := by rw [cusp52JetInvariant]

private lemma deriv_eq_zero_of_isCurveAEquivAt_cuspModel {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q)
    {f : ℝ → ℝ²} {t₀ : ℝ} (h : IsCurveAEquivAt f (cuspModel p q) t₀ 0) :
    deriv f t₀ = 0 := by
  by_contra hne
  have hf_da := differentiableAt_of_deriv_ne_zero hne
  obtain ⟨σ, _, L, _, hσt, hσ, _, _, _, _, _, _, hΨ', heq⟩ :=
    h.isCurveCrEquivAt_one.exists_diffeo_data le_rfl
  have hcusp_d : HasDerivAt (cuspModel p q) 0 0 := by
    have hsplit : cuspModel p q =
        fun t : ℝ ↦ t ^ p • toLp 2 ![(1 : ℝ), 0] + t ^ q • toLp 2 ![(0 : ℝ), 1] := by
      ext t i; fin_cases i <;> simp [cuspModel_apply_zero, cuspModel_apply_one]
    have hp0 : HasDerivAt (fun t : ℝ ↦ t ^ p) 0 0 := by
      simpa [zero_pow (by omega : p - 1 ≠ 0)] using hasDerivAt_pow p (0 : ℝ)
    have hq0 : HasDerivAt (fun t : ℝ ↦ t ^ q) 0 0 := by
      simpa [zero_pow (by omega : q - 1 ≠ 0)] using hasDerivAt_pow q (0 : ℝ)
    rw [hsplit]
    simpa using (hp0.smul_const (toLp 2 ![(1 : ℝ), 0])).fun_add
      (hq0.smul_const (toLp 2 ![(0 : ℝ), 1]))
  have hrhs : HasDerivAt (fun t ↦ cuspModel p q (σ t)) 0 t₀ := by
    have hd := (hσt ▸ hcusp_d).scomp t₀ (hσ.differentiableAt one_ne_zero).hasDerivAt
    rw [smul_zero] at hd; exact hd
  have hzero : L (deriv f t₀) = 0 :=
    ((hΨ'.comp_hasDerivAt t₀ hf_da.hasDerivAt).congr_of_eventuallyEq
      (Filter.EventuallyEq.symm heq)).unique hrhs
  exact hne (L.injective (by simpa using hzero))

/-- A continuous $(2, 3)$-cusp germ at $t_0$ is $C^\infty$ at $t_0$. -/
theorem IsCusp32At.contDiffAt {f : ℝ → ℝ²} {t₀ : ℝ}
    (hf : ContinuousAt f t₀) (h : IsCusp32At f t₀) : ContDiffAt ℝ ∞ f t₀ :=
  h.contDiffAt_left hf (contDiff_cuspModel 2 3).contDiffAt

/-- Velocity vanishes at a $(2, 3)$-cusp point. -/
theorem IsCusp32At.deriv_eq_zero {f : ℝ → ℝ²} {t₀ : ℝ} (h : IsCusp32At f t₀) : deriv f t₀ = 0 :=
  deriv_eq_zero_of_isCurveAEquivAt_cuspModel (by decide) (by decide) h

/-- Local congruence of `WaveFront.IsCusp32At`. -/
theorem IsCusp32At.congr_eventuallyEq {f f' : ℝ → ℝ²} {t₀ : ℝ}
    (hff' : f' =ᶠ[𝓝 t₀] f) (h : IsCusp32At f t₀) : IsCusp32At f' t₀ := h.congr_left hff'

/-- Local smooth reparametrization invariance of `WaveFront.IsCusp32At`. -/
theorem IsCusp32At.comp_reparam {f : ℝ → ℝ²} {σ : ℝ → ℝ} {t₀ : ℝ} (hσ : ContDiffAt ℝ ∞ σ t₀)
    (hσ' : deriv σ t₀ ≠ 0) : IsCusp32At (f ∘ σ) t₀ ↔ IsCusp32At f (σ t₀) :=
  IsCurveAEquivAt.comp_reparam_iff hσ hσ'

/-- A continuous $(3, 4)$-cusp germ at $t_0$ is $C^\infty$ at $t_0$. -/
theorem IsCusp43At.contDiffAt {f : ℝ → ℝ²} {t₀ : ℝ}
    (hf : ContinuousAt f t₀) (h : IsCusp43At f t₀) : ContDiffAt ℝ ∞ f t₀ :=
  h.contDiffAt_left hf (contDiff_cuspModel 3 4).contDiffAt

/-- Velocity vanishes at a $(3, 4)$-cusp point. -/
theorem IsCusp43At.deriv_eq_zero {f : ℝ → ℝ²} {t₀ : ℝ} (h : IsCusp43At f t₀) : deriv f t₀ = 0 :=
  deriv_eq_zero_of_isCurveAEquivAt_cuspModel (by decide) (by decide) h

/-- Local congruence of `WaveFront.IsCusp43At`. -/
theorem IsCusp43At.congr_eventuallyEq {f f' : ℝ → ℝ²} {t₀ : ℝ}
    (hff' : f' =ᶠ[𝓝 t₀] f) (h : IsCusp43At f t₀) : IsCusp43At f' t₀ := h.congr_left hff'

/-- Local smooth reparametrization invariance of `WaveFront.IsCusp43At`. -/
theorem IsCusp43At.comp_reparam {f : ℝ → ℝ²} {σ : ℝ → ℝ} {t₀ : ℝ} (hσ : ContDiffAt ℝ ∞ σ t₀)
    (hσ' : deriv σ t₀ ≠ 0) : IsCusp43At (f ∘ σ) t₀ ↔ IsCusp43At f (σ t₀) :=
  IsCurveAEquivAt.comp_reparam_iff hσ hσ'

/-- A continuous $(2, 5)$-cusp germ at $t_0$ is $C^\infty$ at $t_0$. -/
theorem IsCusp52At.contDiffAt {f : ℝ → ℝ²} {t₀ : ℝ}
    (hf : ContinuousAt f t₀) (h : IsCusp52At f t₀) : ContDiffAt ℝ ∞ f t₀ :=
  h.contDiffAt_left hf (contDiff_cuspModel 2 5).contDiffAt

/-- Velocity vanishes at a $(2, 5)$-cusp point. -/
theorem IsCusp52At.deriv_eq_zero {f : ℝ → ℝ²} {t₀ : ℝ} (h : IsCusp52At f t₀) : deriv f t₀ = 0 :=
  deriv_eq_zero_of_isCurveAEquivAt_cuspModel (by decide) (by decide) h

/-- Local congruence of `WaveFront.IsCusp52At`. -/
theorem IsCusp52At.congr_eventuallyEq {f f' : ℝ → ℝ²} {t₀ : ℝ}
    (hff' : f' =ᶠ[𝓝 t₀] f) (h : IsCusp52At f t₀) : IsCusp52At f' t₀ := h.congr_left hff'

/-- Local smooth reparametrization invariance of `WaveFront.IsCusp52At`. -/
theorem IsCusp52At.comp_reparam {f : ℝ → ℝ²} {σ : ℝ → ℝ} {t₀ : ℝ} (hσ : ContDiffAt ℝ ∞ σ t₀)
    (hσ' : deriv σ t₀ ≠ 0) : IsCusp52At (f ∘ σ) t₀ ↔ IsCusp52At f (σ t₀) :=
  IsCurveAEquivAt.comp_reparam_iff hσ hσ'

/-- A continuous $(3, 5)$-cusp germ at $t_0$ is $C^\infty$ at $t_0$. -/
theorem IsCusp53At.contDiffAt {f : ℝ → ℝ²} {t₀ : ℝ}
    (hf : ContinuousAt f t₀) (h : IsCusp53At f t₀) : ContDiffAt ℝ ∞ f t₀ :=
  h.contDiffAt_left hf (contDiff_cuspModel 3 5).contDiffAt

/-- Velocity vanishes at a $(3, 5)$-cusp point. -/
theorem IsCusp53At.deriv_eq_zero {f : ℝ → ℝ²} {t₀ : ℝ} (h : IsCusp53At f t₀) : deriv f t₀ = 0 :=
  deriv_eq_zero_of_isCurveAEquivAt_cuspModel (by decide) (by decide) h

/-- Local congruence of `WaveFront.IsCusp53At`. -/
theorem IsCusp53At.congr_eventuallyEq {f f' : ℝ → ℝ²} {t₀ : ℝ}
    (hff' : f' =ᶠ[𝓝 t₀] f) (h : IsCusp53At f t₀) : IsCusp53At f' t₀ := h.congr_left hff'

/-- Local smooth reparametrization invariance of `WaveFront.IsCusp53At`. -/
theorem IsCusp53At.comp_reparam {f : ℝ → ℝ²} {σ : ℝ → ℝ} {t₀ : ℝ} (hσ : ContDiffAt ℝ ∞ σ t₀)
    (hσ' : deriv σ t₀ ≠ 0) : IsCusp53At (f ∘ σ) t₀ ↔ IsCusp53At f (σ t₀) :=
  IsCurveAEquivAt.comp_reparam_iff hσ hσ'

end Predicates

/-! ### 3. Jet calculus, regular curve characterization, and necessity -/

section JetCalculusAndNecessity

private lemma shift_contDiffAt {f : ℝ → ℝ²} {t₀ : ℝ} (hf : ContDiffAt ℝ ∞ f t₀) :
    ContDiffAt ℝ ∞ (fun t ↦ f (t₀ + t) - f t₀) 0 :=
  ((by simpa using hf : ContDiffAt ℝ ∞ f (t₀ + 0)).comp 0
    (contDiffAt_const.add contDiffAt_id)).sub contDiffAt_const

private lemma iteratedDeriv_shift_zero (f : ℝ → ℝ²) (t₀ : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    iteratedDeriv k (fun t ↦ f (t₀ + t) - f t₀) 0 = iteratedDeriv k f t₀ := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hd : deriv (fun t ↦ f (t₀ + t) - f t₀) = deriv (fun t ↦ f (t₀ + t)) :=
    funext fun _ ↦ deriv_sub_const (f t₀)
  rw [iteratedDeriv_eq_iterate, Function.iterate_succ_apply, hd, ← Function.iterate_succ_apply,
    ← iteratedDeriv_eq_iterate, iteratedDeriv_comp_const_add]
  dsimp only; rw [add_zero]

private lemma iteratedDeriv_eq_zero_of_isLittleO {k : ℕ} {r : ℝ → ℝ²}
    (hr : ContDiffAt ℝ ∞ r 0) (hro : r =o[𝓝 (0 : ℝ)] fun t ↦ t ^ k) :
    ∀ j ≤ k, iteratedDeriv j r 0 = 0 := by
  intro j hj
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    obtain ⟨g, hg_cd, hg_eq, hg0, _⟩ :=
      ContDiff.exists_contDiffAt_eq_pow_mul_zero' hr (fun i hi ↦ ih i hi (hi.le.trans hj))
    have hpow_O : (fun t : ℝ ↦ t ^ k) =O[𝓝 (0 : ℝ)] fun t : ℝ ↦ t ^ j := by
      refine Asymptotics.isBigO_iff.mpr ⟨1, ?_⟩
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) one_pos] with t ht
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
      simpa [Real.norm_eq_abs, abs_pow] using pow_le_pow_of_le_one (abs_nonneg t) ht.le hj
    let x : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
    have hx_tend : Tendsto x atTop (𝓝 (0 : ℝ)) := by
      simpa only [x, one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    have hg_zero : Tendsto (fun n ↦ g (x n)) atTop (𝓝 (0 : ℝ²)) := by
      rw [Metric.tendsto_nhds]; intro ε hε
      filter_upwards [hx_tend.eventually (hg_eq.and
        ((Asymptotics.isLittleO_iff.mp (hro.trans_isBigO hpow_O)) (half_pos hε)))] with
        n ⟨hn_eq, hn_lt⟩
      have hpos : 0 < |x n ^ j| := abs_pos.mpr (pow_ne_zero j (inv_ne_zero (by positivity)))
      have h1 : |x n ^ j| * ‖g (x n)‖ ≤ (ε / 2) * |x n ^ j| := by
        simpa [hn_eq, norm_smul, Real.norm_eq_abs] using hn_lt
      rw [dist_zero_right]
      exact (le_of_mul_le_mul_right (by linarith) hpos).trans_lt (half_lt_self hε)
    have hg0_zero : g 0 = 0 := tendsto_nhds_unique (hg_cd.continuousAt.tendsto.comp hx_tend) hg_zero
    rw [hg0] at hg0_zero
    exact (smul_eq_zero.mp hg0_zero).resolve_left
      (inv_ne_zero (Nat.cast_ne_zero.mpr j.factorial_ne_zero))

private lemma iteratedDeriv_eq_of_sub_isLittleO {k : ℕ} {f p : ℝ → ℝ²}
    (hf : ContDiffAt ℝ ∞ f 0) (hp : ContDiffAt ℝ ∞ p 0)
    (hlo : (fun t ↦ f t - p t) =o[𝓝 (0 : ℝ)] fun t ↦ t ^ k) :
    ∀ j ≤ k, iteratedDeriv j f 0 = iteratedDeriv j p 0 := fun j hj ↦ by
  have hj0 := iteratedDeriv_eq_zero_of_isLittleO (hf.sub hp) hlo j hj
  change iteratedDeriv j (f - p) 0 = 0 at hj0
  rw [iteratedDeriv_sub (hf.of_le (WithTop.coe_le_coe.mpr le_top))
    (hp.of_le (WithTop.coe_le_coe.mpr le_top))] at hj0
  exact sub_eq_zero.mp hj0

private lemma norm_toLp_fin2_le (a b : ℝ) : ‖toLp 2 ![a, b]‖ ≤ |a| + |b| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
  calc √(a ^ 2 + b ^ 2) ≤ √((|a| + |b|) ^ 2) :=
        Real.sqrt_le_sqrt (by nlinarith [sq_abs a, sq_abs b, abs_nonneg a, abs_nonneg b])
    _ = |a| + |b| := Real.sqrt_sq (by positivity)

private lemma exists_fderiv_taylor_bounds {Ψ : ℝ² → ℝ²} {L : ℝ² →L[ℝ] ℝ²}
    (hΨ : ContDiffAt ℝ ∞ Ψ 0) (hΨ0 : Ψ 0 = 0) (hΨ' : HasFDerivAt Ψ L 0) :
    ∃ (M δ : ℝ), 0 < M ∧ 0 < δ ∧
      (∀ q : ℝ², ‖q‖ < δ → ‖Ψ q - L q‖ ≤ M * ‖q‖ ^ 2) ∧
      (∀ x y : ℝ, |x| + |y| < δ →
        ‖Ψ (toLp 2 ![x, y]) - Ψ (toLp 2 ![x, 0]) - y • L (toLp 2 ![0, 1])‖ ≤
          M * (|x| + |y|) * |y|) := by
  obtain ⟨U, hU_nhds, hU_cd⟩ :=
    hΨ.contDiffOn (m := ((2 : ℕ) : ℕ∞ω)) (by simp) (by intro h; norm_cast at h)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU_nhds
  let δ : ℝ := ε / 2
  have hδ : 0 < δ := by positivity
  have hB2 : ContDiffOn ℝ 2 Ψ (Metric.ball (0 : ℝ²) ε) := hU_cd.mono hball
  have hfd1 : ContDiffOn ℝ 1 (fderiv ℝ Ψ) (Metric.ball (0 : ℝ²) ε) :=
    hB2.fderiv_of_isOpen Metric.isOpen_ball (by norm_num)
  have hfd2 : ContDiffOn ℝ 0 (fderiv ℝ (fderiv ℝ Ψ)) (Metric.ball (0 : ℝ²) ε) :=
    hfd1.fderiv_of_isOpen Metric.isOpen_ball le_rfl
  let F₂ : ℝ² → (ℝ² →L[ℝ] ℝ² →L[ℝ] ℝ²) := fderiv ℝ (fderiv ℝ Ψ)
  have hcont2 : ContinuousOn F₂ (Metric.closedBall (0 : ℝ²) δ) :=
    hfd2.continuousOn.mono (Metric.closedBall_subset_ball (half_lt_self hε))
  obtain ⟨M₀, hM₀⟩ :=
    IsCompact.exists_bound_of_continuousOn (f := F₂) (isCompact_closedBall (0 : ℝ²) δ) hcont2
  let M : ℝ := max M₀ 1
  have hlip : ∀ z : ℝ², ‖z‖ < δ → ‖fderiv ℝ Ψ z - L‖ ≤ M * ‖z‖ := fun z hz ↦ by
    have hmv := (convex_ball (0 : ℝ²) δ).norm_image_sub_le_of_norm_fderiv_le
      (fun w hw ↦ ((hfd1.contDiffAt (Metric.isOpen_ball.mem_nhds
        ((Metric.mem_ball.mp hw).trans (half_lt_self hε)))).differentiableAt one_ne_zero))
      (fun w hw ↦ (hM₀ w (Metric.ball_subset_closedBall hw)).trans (le_max_left M₀ 1))
      (Metric.mem_ball_self hδ) (Metric.mem_ball.mpr (by rwa [dist_zero_right]))
    rw [hΨ'.fderiv, sub_zero] at hmv; exact hmv
  have hseg : ∀ p₀ v : ℝ², ‖p₀‖ + ‖v‖ < δ →
      ‖Ψ (p₀ + v) - Ψ p₀ - L v‖ ≤ M * (‖p₀‖ + ‖v‖) * ‖v‖ := fun p₀ v hpv ↦ by
    let g : ℝ → ℝ² := fun u ↦ Ψ (p₀ + u • v) - u • L v
    have hnu : ∀ u ∈ Icc (0 : ℝ) 1, ‖p₀ + u • v‖ ≤ ‖p₀‖ + ‖v‖ := fun u hu ↦
      (norm_add_le _ _).trans (add_le_add_right (by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hu.1]
        exact mul_le_of_le_one_left (norm_nonneg _) hu.2) _)
    have hg_deriv : ∀ u ∈ Icc (0 : ℝ) 1,
        HasDerivWithinAt g ((fderiv ℝ Ψ (p₀ + u • v) - L) v) (Icc (0 : ℝ) 1) u := fun u hu ↦ by
      have hda : DifferentiableAt ℝ Ψ (p₀ + u • v) :=
        (hB2.differentiableOn (by norm_num)).differentiableAt (Metric.isOpen_ball.mem_nhds
          (Metric.mem_ball.mpr (by rw [dist_zero_right]; exact
            ((hnu u hu).trans_lt hpv).trans (half_lt_self hε))))
      have harg : HasDerivAt (fun s : ℝ ↦ p₀ + s • v) v u := by
        simpa using (hasDerivAt_const u p₀).fun_add ((hasDerivAt_id u).smul_const v)
      have h1 := hda.hasFDerivAt.comp_hasDerivAt u harg
      have h2 : HasDerivAt (fun s : ℝ ↦ s • L v) (L v) u := by
        simpa using (hasDerivAt_id u).smul_const (L v)
      exact (h1.fun_sub h2).hasDerivWithinAt
    have hbd : ∀ u ∈ Ico (0 : ℝ) 1,
        ‖(fderiv ℝ Ψ (p₀ + u • v) - L) v‖ ≤ M * (‖p₀‖ + ‖v‖) * ‖v‖ := fun u hu ↦
      calc ‖(fderiv ℝ Ψ (p₀ + u • v) - L) v‖
          ≤ ‖fderiv ℝ Ψ (p₀ + u • v) - L‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ (M * ‖p₀ + u • v‖) * ‖v‖ := mul_le_mul_of_nonneg_right
            (hlip _ ((hnu u ⟨hu.1, hu.2.le⟩).trans_lt hpv)) (norm_nonneg _)
        _ ≤ (M * (‖p₀‖ + ‖v‖)) * ‖v‖ := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hnu u ⟨hu.1, hu.2.le⟩) (by positivity)) (norm_nonneg _)
    rw [show Ψ (p₀ + v) - Ψ p₀ - L v = g 1 - g 0 by simp [g]; abel]
    exact norm_image_sub_le_of_norm_deriv_le_segment_01' hg_deriv hbd
  refine ⟨M, δ, lt_of_lt_of_le zero_lt_one (le_max_right M₀ 1), hδ, ?_, ?_⟩
  · intro q hq; have h := hseg 0 q (by rwa [norm_zero, zero_add])
    rwa [zero_add, hΨ0, sub_zero, norm_zero, zero_add, mul_assoc, ← sq] at h
  · intro x y hxy
    have hp₀ : ‖toLp 2 ![x, (0 : ℝ)]‖ = |x| := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [Real.sqrt_sq_eq_abs]
    have he₁ : ‖y • toLp 2 ![(0 : ℝ), 1]‖ = |y| := by
      rw [norm_smul, Real.norm_eq_abs, EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp
    have hsum : toLp 2 ![x, (0 : ℝ)] + y • toLp 2 ![(0 : ℝ), 1] = toLp 2 ![x, y] := by
      ext i; fin_cases i <;> simp
    have h := hseg (toLp 2 ![x, 0]) (y • toLp 2 ![0, 1]) (by rwa [hp₀, he₁])
    rwa [hsum, hp₀, he₁, map_smul] at h

private lemma cusp52JetInvariant_linearMap (L : ℝ² →L[ℝ] ℝ²) (γ : ℝ → ℝ²)
    (hγ : ContDiffAt ℝ ∞ γ 0) :
    cusp52JetInvariant (L ∘ γ) 0 = LinearMap.det L.toLinearMap * cusp52JetInvariant γ 0 := by
  have hL := curveDet2_linearMap L.toLinearMap
  simp only [cusp52JetInvariant_apply,
    L.iteratedDeriv_comp_left hγ (by simp : ((2 : ℕ) : WithTop ℕ∞) ≤ ∞),
    L.iteratedDeriv_comp_left hγ (by simp : ((3 : ℕ) : WithTop ℕ∞) ≤ ∞),
    L.iteratedDeriv_comp_left hγ (by simp : ((4 : ℕ) : WithTop ℕ∞) ≤ ∞),
    L.iteratedDeriv_comp_left hγ (by simp : ((5 : ℕ) : WithTop ℕ∞) ≤ ∞)]
  change 3 * curveDet2 (L.toLinearMap _) (L.toLinearMap _) -
      10 * curveDet2 (L.toLinearMap _) (L.toLinearMap _) = _
  rw [hL, hL]; ring

private lemma cusp52JetInvariant_comp {γ : ℝ → ℝ²} {σ : ℝ → ℝ}
    (hγ : ContDiffAt ℝ ∞ γ 0) (hγ0 : γ 0 = 0) (hγ1 : deriv γ 0 = 0)
    (hσ : ContDiffAt ℝ ∞ σ 0) (hσ0 : σ 0 = 0)
    (hdet23 : curveDet2 (iteratedDeriv 2 γ 0) (iteratedDeriv 3 γ 0) = 0) :
    cusp52JetInvariant (γ ∘ σ) 0 = (deriv σ 0) ^ 7 * cusp52JetInvariant γ 0 := by
  let g₀ : ℝ → ℝ := EuclideanSpace.proj (0 : Fin 2) ∘ γ
  let g₁ : ℝ → ℝ := EuclideanSpace.proj (1 : Fin 2) ∘ γ
  have hg₀ : ContDiffAt ℝ ∞ g₀ 0 := (EuclideanSpace.proj (0 : Fin 2)).contDiff.contDiffAt.comp 0 hγ
  have hg₁ : ContDiffAt ℝ ∞ g₁ 0 := (EuclideanSpace.proj (1 : Fin 2)).contDiff.contDiffAt.comp 0 hγ
  have hcomp_cd : ContDiffAt ℝ ∞ (γ ∘ σ) 0 := (by rwa [hσ0] : ContDiffAt ℝ ∞ γ (σ 0)).comp 0 hσ
  have hcoord (psi : ℝ → ℝ²) (hpsi : ContDiffAt ℝ ∞ psi 0) (i : Fin 2) (k : ℕ) :
      iteratedDeriv k psi 0 i = (k ! : ℝ) * taylorCoeff (EuclideanSpace.proj i ∘ psi) k := by
    have h := (EuclideanSpace.proj i).iteratedDeriv_comp_left hpsi
      (by simp : ((k : ℕ) : WithTop ℕ∞) ≤ ∞)
    have hfac : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
    rw [taylorCoeff_apply]; change iteratedDeriv k psi 0 i =
      (k ! : ℝ) * ((k ! : ℝ)⁻¹ * iteratedDeriv k (EuclideanSpace.proj i ∘ psi) 0)
    rw [h]; field_simp; rfl
  have hg₀0 : taylorCoeff g₀ 0 = 0 := by simp [g₀, hγ0, iteratedDeriv_zero]
  have hg₁0 : taylorCoeff g₁ 0 = 0 := by simp [g₁, hγ0, iteratedDeriv_zero]
  have hg₀1 : taylorCoeff g₀ 1 = 0 := by
    have h := hcoord γ hγ 0 1; rw [iteratedDeriv_one, hγ1] at h; simpa [g₀] using h.symm
  have hg₁1 : taylorCoeff g₁ 1 = 0 := by
    have h := hcoord γ hγ 1 1; rw [iteratedDeriv_one, hγ1] at h; simpa [g₁] using h.symm
  have hs0 : taylorCoeff σ 0 = 0 := by simpa [iteratedDeriv_zero] using hσ0
  have hs1 : taylorCoeff σ 1 = deriv σ 0 := by simp [iteratedDeriv_one]
  have hγ₀_eq : EuclideanSpace.proj (0 : Fin 2) ∘ γ = g₀ := rfl
  have hγ₁_eq : EuclideanSpace.proj (1 : Fin 2) ∘ γ = g₁ := rfl
  simp only [cusp52JetInvariant_apply, curveDet2_apply, hcoord γ hγ,
    hcoord (γ ∘ σ) hcomp_cd, hγ₀_eq, hγ₁_eq] at hdet23 ⊢
  change 3 * _ - 10 * _ = _
  rw [show EuclideanSpace.proj (0 : Fin 2) ∘ (γ ∘ σ) = fun s ↦ g₀ (σ s) from rfl,
    show EuclideanSpace.proj (1 : Fin 2) ∘ (γ ∘ σ) = fun s ↦ g₁ (σ s) from rfl]
  rw [taylorCoeff_comp_eq_sum hg₀ hσ hσ0 2, taylorCoeff_comp_eq_sum hg₁ hσ hσ0 2,
    taylorCoeff_comp_eq_sum hg₀ hσ hσ0 3, taylorCoeff_comp_eq_sum hg₁ hσ hσ0 3,
    taylorCoeff_comp_eq_sum hg₀ hσ hσ0 4, taylorCoeff_comp_eq_sum hg₁ hσ hσ0 4,
    taylorCoeff_comp_eq_sum hg₀ hσ hσ0 5, taylorCoeff_comp_eq_sum hg₁ hσ hσ0 5]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, hg₀0, hg₁0, hg₀1, hg₁1,
    zero_mul, add_zero, seqPow_succ_apply, seqPow_zero_apply, seqMul_apply, hs0, hs1]
  simp only [taylorCoeff_apply] at hdet23 ⊢; norm_num at hdet23 ⊢
  linear_combination
    (70 * deriv σ 0 ^ 4 * iteratedDeriv 3 σ 0 - 105 * deriv σ 0 ^ 3 * iteratedDeriv 2 σ 0 ^ 2) *
      hdet23

private lemma contDiffAt_toLp_fin2 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : E → ℝ} {x : E} (ha : ContDiffAt ℝ ∞ a x) (hb : ContDiffAt ℝ ∞ b x) :
    ContDiffAt ℝ ∞ (fun q ↦ toLp 2 ![a q, b q]) x := by
  rw [show (fun q ↦ toLp 2 ![a q, b q]) =
      fun q ↦ a q • toLp 2 ![(1 : ℝ), 0] + b q • toLp 2 ![(0 : ℝ), 1] by
    ext q i; fin_cases i <;> simp]
  exact (ha.smul contDiffAt_const).add (hb.smul contDiffAt_const)

private lemma hasFDerivAt_toLp_fin2 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : E → ℝ} {da db : E →L[ℝ] ℝ} {x : E}
    (ha : HasFDerivAt a da x) (hb : HasFDerivAt b db x) :
    HasFDerivAt (fun q ↦ toLp 2 ![a q, b q])
      (da.smulRight (toLp 2 ![(1 : ℝ), 0]) + db.smulRight (toLp 2 ![(0 : ℝ), 1])) x := by
  rw [show (fun q ↦ toLp 2 ![a q, b q]) =
      fun q ↦ a q • toLp 2 ![(1 : ℝ), 0] + b q • toLp 2 ![(0 : ℝ), 1] by
    ext q i; fin_cases i <;> simp]
  exact (ha.smul_const _).add (hb.smul_const _)

private lemma curveDet2_basis_ne_zero (L : ℝ² ≃L[ℝ] ℝ²) :
    curveDet2 (L (toLp 2 ![1, 0])) (L (toLp 2 ![0, 1])) ≠ 0 := by
  have h1 : LinearMap.det L.symm.toLinearMap *
      curveDet2 (L (toLp 2 ![1, 0])) (L (toLp 2 ![0, 1])) = 1 := by
    rw [← curveDet2_linearMap]; simp [curveDet2_apply]
  exact right_ne_zero_of_mul_eq_one h1

private lemma linearEquivOfVec_exists (v₁ : ℝ²) (hv₁ : v₁ ≠ 0) :
    ∃ L : ℝ² ≃L[ℝ] ℝ², L (toLp 2 ![1, 0]) = v₁ := by
  let v₂ : ℝ² := toLp 2 ![-v₁ 1, v₁ 0]
  have hdet : curveDet2 v₁ v₂ ≠ 0 := by
    rw [curveDet2_apply]
    have hpos : 0 < v₁ 0 ^ 2 + v₁ 1 ^ 2 := by
      by_contra hle; push Not at hle
      have h0 : v₁ 0 = 0 := by nlinarith [sq_nonneg (v₁ 0), sq_nonneg (v₁ 1)]
      have h1 : v₁ 1 = 0 := by nlinarith [sq_nonneg (v₁ 0), sq_nonneg (v₁ 1)]
      exact hv₁ (by ext i; fin_cases i <;> simp [h0, h1])
    simpa [v₂, sq] using hpos.ne'
  let A₀ : ℝ² →L[ℝ] ℝ² := (EuclideanSpace.proj (0 : Fin 2) : ℝ² →L[ℝ] ℝ).smulRight v₁ +
    (EuclideanSpace.proj (1 : Fin 2) : ℝ² →L[ℝ] ℝ).smulRight v₂
  exact ⟨continuousLinearEquivOfCurveDet2NeZero A₀ (by simpa [A₀] using hdet),
    by simp [continuousLinearEquivOfCurveDet2NeZero_apply, A₀]⟩

/-- **Regular curve classification**: a continuous planar curve germ $(f, t_0)$ is regular at $t_0$
if and only if it is locally smoothly $\mathcal{A}$-equivalent to the standard line immersion
$t \mapsto (t, 0)$ at $0$. -/
theorem isRegularCurveAt_iff_isCurveAEquivAt {f : ℝ → ℝ²} {t₀ : ℝ} (hf : ContinuousAt f t₀) :
    IsRegularCurveAt f t₀ ↔ IsCurveAEquivAt f (fun t ↦ toLp 2 ![t, 0]) t₀ 0 := by
  let g : ℝ → ℝ² := fun t ↦ toLp 2 ![t, 0]
  have hg_cd : ContDiffAt ℝ ∞ g 0 := contDiffAt_toLp_fin2 contDiffAt_id contDiffAt_const
  constructor
  · intro ⟨hf_cd, hf_d⟩
    let f₀ : ℝ → ℝ² := fun t ↦ f (t₀ + t) - f t₀
    have hf₀_cd : ContDiffAt ℝ ∞ f₀ 0 := shift_contDiffAt hf_cd
    have hv₁ : deriv f₀ 0 ≠ 0 := by
      have hd := iteratedDeriv_shift_zero f t₀ le_rfl
      rw [iteratedDeriv_one] at hd; simpa [f₀, hd] using hf_d
    obtain ⟨L, hL1⟩ := linearEquivOfVec_exists (deriv f₀ 0) hv₁
    let π₀ : ℝ² →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
    let π₁ : ℝ² →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2)
    let h : ℝ → ℝ² := L.symm ∘ f₀
    let X : ℝ → ℝ := fun t ↦ h t 0
    have hh_cd : ContDiffAt ℝ ∞ h 0 := L.symm.contDiff.contDiffAt.comp 0 hf₀_cd
    have hX_cd : ContDiffAt ℝ ∞ X 0 := π₀.contDiff.contDiffAt.comp 0 hh_cd
    have hX_da : HasDerivAt X 1 0 := by
      have hd : HasDerivAt h (toLp 2 ![1, 0]) 0 := by
        rw [← L.symm_apply_eq.mpr hL1.symm]
        exact L.symm.hasFDerivAt.comp_hasDerivAt 0
          ((hf₀_cd.of_le (by simp)).differentiableAt one_ne_zero).hasDerivAt
      simpa [X, π₀, Function.comp_def] using π₀.hasFDerivAt.comp_hasDerivAt 0 hd
    obtain ⟨X_oph, hmem, hX_eq, hX_fun, _, hτ_cd, hτ'⟩ := exists_localInverse_of_deriv_ne_zero
      (by simp : (1 : WithTop ℕ∞) ≤ ∞) hX_cd (by rw [hX_da.deriv]; exact one_ne_zero)
    let τ : ℝ → ℝ := X_oph.symm
    have hX0 : X 0 = 0 := by simp [X, h, f₀]
    rw [hX0] at hX_eq hτ_cd hτ'
    have hτ0 : τ 0 = 0 := by simpa [τ, hX_eq] using X_oph.left_inv hmem
    let Z : ℝ → ℝ := (fun t ↦ h t 1) ∘ τ
    have hZ_cd : ContDiffAt ℝ ∞ Z 0 :=
      (hτ0.symm ▸ (π₁.contDiff.contDiffAt.comp 0 hh_cd)).comp 0 hτ_cd
    let Ψ : ℝ² → ℝ² := fun q ↦ toLp 2 ![π₀ q, π₁ q - Z (π₀ q)]
    have hΨ_cd : ContDiffAt ℝ ∞ Ψ 0 := contDiffAt_toLp_fin2 π₀.contDiff.contDiffAt
      (π₁.contDiff.contDiffAt.sub ((by simpa [π₀] using hZ_cd :
        ContDiffAt ℝ ∞ Z (π₀ 0)).comp (0 : ℝ²) π₀.contDiff.contDiffAt))
    let B := π₀.smulRight (toLp 2 ![(1 : ℝ), 0]) +
      (π₁ - deriv Z 0 • π₀).smulRight (toLp 2 ![(0 : ℝ), 1])
    let LΨ := continuousLinearEquivOfCurveDet2NeZero B (by simp [B, π₀, π₁, curveDet2_apply])
    have hLΨ : HasFDerivAt Ψ (LΨ : ℝ² →L[ℝ] ℝ²) 0 := by
      have hZ_da := ((hZ_cd.of_le (by simp)).differentiableAt one_ne_zero).hasDerivAt
      have hZq : HasFDerivAt (fun q : ℝ² ↦ Z (π₀ q)) (deriv Z 0 • π₀) 0 := by
        simpa [smul_eq_mul, π₀, Function.comp_def] using
          hZ_da.comp_hasFDerivAt (0 : ℝ²) π₀.hasFDerivAt
      simpa [B, LΨ, continuousLinearEquivOfCurveDet2NeZero_apply] using
        hasFDerivAt_toLp_fin2 π₀.hasFDerivAt (π₁.hasFDerivAt.sub hZq)
    have hht0 : h (τ 0) = 0 := by simp [hτ0, h, f₀]
    have heq_τ : Ψ ∘ (h ∘ τ) =ᶠ[𝓝 0] g := by
      filter_upwards [X_oph.open_target.mem_nhds (hX_eq ▸ X_oph.map_source hmem)] with s hs
      have hXs : X (τ s) = s := by
        change X (X_oph.symm s) = s; rw [← hX_fun]; exact X_oph.right_inv hs
      ext i; fin_cases i <;> simp [Ψ, Z, X, hXs, π₀, π₁, g]
    have h_τg : IsCurveAEquivAt (h ∘ τ) g 0 0 :=
      IsCurveAEquivAt.of_maps rfl contDiffAt_id (by simp)
        (by rw [Function.comp_apply, hht0]; ext i; fin_cases i <;>
          simp [Ψ, π₀, π₁, Z, hτ0, h, f₀, g])
        (by change ContDiffAt ℝ ∞ Ψ (h (τ 0)); rw [hht0]; exact hΨ_cd)
        LΨ (by change HasFDerivAt Ψ (LΨ : ℝ² →L[ℝ] ℝ²) (h (τ 0)); rw [hht0]; exact hLΨ) heq_τ
    have h_hg : IsCurveAEquivAt h g 0 0 := by
      have hcomp := (IsCurveAEquivAt.comp_reparam_iff hτ_cd hτ').mp h_τg
      change IsCurveAEquivAt h g (τ 0) 0 at hcomp; rwa [hτ0] at hcomp
    have hf₀_h : IsCurveAEquivAt f₀ h 0 0 :=
      IsCurveAEquivAt.of_maps rfl contDiffAt_id (by simp) (by simp [h, f₀])
        L.symm.contDiff.contDiffAt L.symm L.symm.hasFDerivAt (Eventually.of_forall fun _ ↦ rfl)
    exact (isCurveAEquivAt_shift f t₀).trans hf_cd.continuousAt
      (hf₀_h.trans hf₀_cd.continuousAt h_hg)
  · intro h
    have hf_cd : ContDiffAt ℝ ∞ f t₀ := h.contDiffAt_left hf hg_cd
    obtain ⟨σ, _, L, _, hσt, hσ, _, hσ', _, _, _, _, hΨ', heq⟩ :=
      h.isCurveCrEquivAt_one.exists_diffeo_data le_rfl
    have hg_da : HasDerivAt g (toLp 2 ![(1 : ℝ), 0]) 0 := by
      rw [show g = fun t : ℝ ↦ t • toLp 2 ![(1 : ℝ), 0] by ext t i; fin_cases i <;> simp [g]]
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const (toLp 2 ![(1 : ℝ), 0])
    have heq_d := ((hΨ'.comp_hasDerivAt t₀
      ((hf_cd.of_le (by simp)).differentiableAt one_ne_zero).hasDerivAt).congr_of_eventuallyEq
      (Filter.EventuallyEq.symm heq)).unique
      ((hσt ▸ hg_da).scomp t₀ (hσ.differentiableAt one_ne_zero).hasDerivAt)
    refine ⟨hf_cd, fun hf0 ↦ hσ' ?_⟩
    rw [hf0, map_zero] at heq_d; simpa using congr_arg (fun v : ℝ² ↦ v 0) heq_d.symm

/-- Forward implication of `WaveFront.isRegularCurveAt_iff_isCurveAEquivAt` without needing a
separate `ContinuousAt` hypothesis. -/
theorem IsRegularCurveAt.isCurveAEquivAt {f : ℝ → ℝ²} {t₀ : ℝ} (h : IsRegularCurveAt f t₀) :
    IsCurveAEquivAt f (fun t ↦ toLp 2 ![t, 0]) t₀ 0 :=
  (isRegularCurveAt_iff_isCurveAEquivAt h.1.continuousAt).mp h

private lemma exists_shifted_normal_data {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    {f : ℝ → ℝ²} {t₀ : ℝ} (hf : ContDiffAt ℝ ∞ f t₀) (h : IsCurveAEquivAt f (cuspModel p q) t₀ 0) :
    ∃ (σ : ℝ → ℝ) (Ψ : ℝ² → ℝ²) (L : ℝ² ≃L[ℝ] ℝ²),
      σ 0 = 0 ∧ ContDiffAt ℝ ∞ σ 0 ∧ deriv σ 0 ≠ 0 ∧
      Ψ 0 = 0 ∧ ContDiffAt ℝ ∞ Ψ 0 ∧ HasFDerivAt Ψ (L : ℝ² →L[ℝ] ℝ²) 0 ∧
      ∀ᶠ t in 𝓝 (0 : ℝ), f (t₀ + t) - f t₀ = Ψ (cuspModel p q (σ t)) := by
  let f₀ : ℝ → ℝ² := fun t ↦ f (t₀ + t) - f t₀
  have hsymm :=
    ((isCurveAEquivAt_shift_iff hf.continuousAt).mp h).symm (shift_contDiffAt hf).continuousAt
  rw [isCurveAEquivAt_def] at hsymm
  obtain ⟨τ, Ψ, L, ht₀, hτt, hτ, hτs, _, _, hΨ0, hΨ, _, hΨ', heq⟩ :=
    hsymm.exists_diffeo_data (by simp)
  have h0_cusp : cuspModel p q 0 = 0 := by
    ext i; fin_cases i <;> simp [cuspModel_apply_zero, cuspModel_apply_one,
      zero_pow (by omega : p ≠ 0), zero_pow (by omega : q ≠ 0)]
  rw [h0_cusp] at hΨ0 hΨ hΨ'
  let σ : ℝ → ℝ := τ.symm
  have hσ0 : σ 0 = 0 := by simpa [σ, hτt] using τ.left_inv ht₀
  have hmem_tgt : (0 : ℝ) ∈ τ.target := hτt ▸ τ.map_source ht₀
  have hσ' : deriv σ 0 ≠ 0 := by
    have hτ_id : (τ ∘ σ) =ᶠ[𝓝 (0 : ℝ)] id := by
      filter_upwards [τ.open_target.mem_nhds hmem_tgt] with t ht; exact τ.right_inv ht
    have hτ_da : DifferentiableAt ℝ (τ : ℝ → ℝ) (σ 0) :=
      hσ0.symm ▸ (hτ.of_le (by simp)).differentiableAt one_ne_zero
    have hd := hτ_id.deriv_eq; rw [deriv_id] at hd
    rw [deriv_comp 0 hτ_da ((hτs.of_le (by simp)).differentiableAt one_ne_zero), hσ0] at hd
    exact right_ne_zero_of_mul_eq_one hd
  have hpull : ∀ᶠ t in 𝓝 (0 : ℝ), Ψ (cuspModel p q (σ t)) = f₀ (τ (σ t)) :=
    (by simpa [σ, hσ0] using hτs.continuousAt.tendsto : Tendsto σ (𝓝 (0 : ℝ)) (𝓝 0)).eventually heq
  refine ⟨σ, Ψ, L, hσ0, hτs, hσ', by simpa [f₀] using hΨ0, hΨ, hΨ', ?_⟩
  filter_upwards [hpull, τ.open_target.mem_nhds hmem_tgt] with t ht hmem; rw [ht, τ.right_inv hmem]

private lemma iteratedDeriv_fun_add {a b : ℝ → ℝ²} (ha : ContDiffAt ℝ ∞ a 0)
    (hb : ContDiffAt ℝ ∞ b 0) (k : ℕ) :
    iteratedDeriv k (fun t ↦ a t + b t) 0 = iteratedDeriv k a 0 + iteratedDeriv k b 0 :=
  iteratedDeriv_add (ha.of_le (WithTop.coe_le_coe.mpr le_top))
    (hb.of_le (WithTop.coe_le_coe.mpr le_top))

private lemma iteratedDeriv_smul_const {g : ℝ → ℝ} (hg : ContDiffAt ℝ ∞ g 0) (v : ℝ²) (k : ℕ) :
    iteratedDeriv k (fun t ↦ g t • v) 0 = (iteratedDeriv k g 0) • v := by
  let S : ℝ →L[ℝ] ℝ² := ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) v
  simpa [S, Function.comp_def] using
    (S.iteratedDeriv_comp_left hg (by simp : ((k : ℕ) : WithTop ℕ∞) ≤ ∞))

private lemma iteratedDeriv_pow_smul_zero (m k : ℕ) (v : ℝ²) :
    iteratedDeriv k (fun s : ℝ ↦ s ^ m • v) 0 = if k = m then (m ! : ℝ) • v else 0 := by
  have hp : ContDiffAt ℝ ∞ (fun s : ℝ ↦ s ^ m) 0 := contDiffAt_id.pow m
  rw [iteratedDeriv_smul_const hp v k, iteratedDeriv_fun_pow_zero]; split_ifs <;> simp

private lemma curveDet2_smul_add_smul_ne_zero {v₁ v₂ : ℝ²} (hdet : curveDet2 v₁ v₂ ≠ 0)
    {a b c : ℝ} (ha : a ≠ 0) (hc : c ≠ 0) : curveDet2 (a • v₁) (b • v₁ + c • v₂) ≠ 0 := by
  rw [curveDet2_add_right, curveDet2_smul_left, curveDet2_smul_right, curveDet2_self,
    mul_zero, mul_zero, zero_add, curveDet2_smul_left, curveDet2_smul_right]
  exact mul_ne_zero ha (mul_ne_zero hc hdet)

private lemma iteratedDeriv_pow_comp_vanish {σ : ℝ → ℝ} (hσ : ContDiffAt ℝ ∞ σ 0) (hσ0 : σ 0 = 0)
    {m k : ℕ} (hk : k < m) : iteratedDeriv k (fun t ↦ σ t ^ m) 0 = 0 := by
  have htc := taylorCoeff_pow (hσ.of_le (by simp : ((k : ℕ) : WithTop ℕ∞) ≤ ∞)) m (k := k)
  rw [seqPow_eq_zero_of_lt (by simpa [iteratedDeriv_zero] using hσ0) hk,
    taylorCoeff_apply, mul_eq_zero] at htc
  exact htc.resolve_left (inv_ne_zero (Nat.cast_ne_zero.mpr k.factorial_ne_zero))

private lemma iteratedDeriv_pow_comp_self {σ : ℝ → ℝ} (hσ : ContDiffAt ℝ ∞ σ 0) (hσ0 : σ 0 = 0)
    (m : ℕ) : iteratedDeriv m (fun t ↦ σ t ^ m) 0 = (m ! : ℝ) * (deriv σ 0) ^ m := by
  have htc := taylorCoeff_pow (hσ.of_le (by simp : ((m : ℕ) : WithTop ℕ∞) ≤ ∞)) m (k := m)
  rw [seqPow_self (by simpa [iteratedDeriv_zero] using hσ0) m,
    show taylorCoeff σ 1 = deriv σ 0 by simp [iteratedDeriv_one], taylorCoeff_apply] at htc
  have hfac : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
  field_simp at htc ⊢; linarith

private lemma exists_abs_comp_le_mul_abs {σ : ℝ → ℝ} (hσ : ContDiffAt ℝ ∞ σ 0) (hσ0 : σ 0 = 0) :
    ∃ C > (0 : ℝ), ∀ᶠ t in 𝓝 (0 : ℝ), |σ t| ≤ C * |t| := by
  obtain ⟨u, hu_cd, hu_eq, _, _⟩ := ContDiff.exists_contDiffAt_eq_pow_mul_real hσ (m := 1)
    (fun n hn ↦ by cases n with | zero => simpa [iteratedDeriv_zero] using hσ0 | succ => omega)
  refine ⟨|u 0| + 1, by positivity, ?_⟩
  filter_upwards [hu_eq, Metric.tendsto_nhds.mp hu_cd.continuousAt.tendsto 1 one_pos] with t ht htu
  rw [Real.dist_eq] at htu
  rw [ht, pow_one, abs_mul, mul_comm |t|]
  exact mul_le_mul_of_nonneg_right (by linarith [abs_sub_abs_le_abs_sub (u t) (u 0)]) (abs_nonneg _)

private lemma isLittleO_abs_pow_succ (k : ℕ) :
    (fun t : ℝ ↦ |t| ^ (k + 1)) =o[𝓝 (0 : ℝ)] fun t : ℝ ↦ t ^ k := by
  rw [Asymptotics.isLittleO_iff]; intro ε hε
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hε] with t ht
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
  rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (abs_nonneg t) (k + 1)), pow_succ,
    Real.norm_eq_abs, abs_pow]
  exact (mul_le_mul_of_nonneg_left ht.le (pow_nonneg (abs_nonneg _) k)).trans_eq (mul_comm _ _)

private lemma cusp3q_nec {q : ℕ} (hq : q = 4 ∨ q = 5) {f : ℝ → ℝ²} {t₀ : ℝ}
    (hf : ContDiffAt ℝ ∞ f t₀) (h : IsCurveAEquivAt f (cuspModel 3 q) t₀ 0) :
    deriv f t₀ = 0 ∧ iteratedDeriv 2 f t₀ = 0 ∧ iteratedDeriv 3 f t₀ ≠ 0 ∧
      (q = 4 → curveDet2 (iteratedDeriv 3 f t₀) (iteratedDeriv 4 f t₀) ≠ 0) ∧
      (q = 5 → curveDet2 (iteratedDeriv 3 f t₀) (iteratedDeriv 4 f t₀) = 0 ∧
        curveDet2 (iteratedDeriv 3 f t₀) (iteratedDeriv 5 f t₀) ≠ 0) := by
  obtain ⟨σ, Ψ, L, hσ0, hσ, hσ', hΨ0, hΨ, hΨ', heq⟩ :=
    exists_shifted_normal_data (by decide) (by omega) hf h
  let f₀ : ℝ → ℝ² := fun t ↦ f (t₀ + t) - f t₀
  let v₁ : ℝ² := L (toLp 2 ![1, 0])
  let v₂ : ℝ² := L (toLp 2 ![0, 1])
  have hdet : curveDet2 v₁ v₂ ≠ 0 := curveDet2_basis_ne_zero L
  have hv₁ : v₁ ≠ 0 := fun h0 ↦ hdet (by simp [h0, curveDet2_apply])
  let p : ℝ → ℝ² := fun t ↦ (σ t ^ 3) • v₁ + (σ t ^ q) • v₂
  obtain ⟨M, δ, _, hδ, hquad, _⟩ := exists_fderiv_taylor_bounds hΨ hΨ0 hΨ'
  obtain ⟨C, _, hσ_bd⟩ := exists_abs_comp_le_mul_abs hσ hσ0
  have ht_abs : Tendsto (fun t ↦ |σ t|) (𝓝 (0 : ℝ)) (𝓝 0) := by
    simpa [hσ0, Function.comp_def] using
      (continuous_abs.continuousAt (x := σ 0)).tendsto.comp hσ.continuousAt.tendsto
  have hcusp_small : ∀ᶠ t in 𝓝 (0 : ℝ), ‖cuspModel 3 q (σ t)‖ < δ := by
    have h0 : cuspModel 3 q 0 = 0 := by
      ext i; fin_cases i <;>
        simp [cuspModel_apply_zero, cuspModel_apply_one, zero_pow (by omega : q ≠ 0)]
    have htend : Tendsto (fun t ↦ cuspModel 3 q (σ t)) (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ²)) := by
      simpa [h0, hσ0, Function.comp_def] using
        ((contDiff_cuspModel 3 q).continuous.continuousAt (x := σ 0)).tendsto.comp
          hσ.continuousAt.tendsto
    filter_upwards [Metric.tendsto_nhds.mp htend δ hδ] with t ht; simpa [dist_zero_right] using ht
  have hbigO : (fun t ↦ f₀ t - p t) =O[𝓝 (0 : ℝ)] fun t : ℝ ↦ |t| ^ 6 := by
    refine Asymptotics.isBigO_iff.mpr ⟨4 * M * C ^ 6, ?_⟩
    filter_upwards [heq, Metric.tendsto_nhds.mp ht_abs 1 one_pos, hσ_bd, hcusp_small] with
      t hft h1 hC' hδ'
    have h1' : |σ t| ≤ 1 := by simpa [Real.dist_eq] using h1.le
    have hLp : L (cuspModel 3 q (σ t)) = p t := by
      rw [show cuspModel 3 q (σ t) = (σ t ^ 3) • toLp 2 ![1, 0] + (σ t ^ q) • toLp 2 ![0, 1] by
        ext i; fin_cases i <;> simp [cuspModel_apply_zero, cuspModel_apply_one],
        map_add, map_smul, map_smul]
    have hnorm_c : ‖cuspModel 3 q (σ t)‖ ≤ 2 * (C * |t|) ^ 3 := by
      rw [show cuspModel 3 q (σ t) = toLp 2 ![σ t ^ 3, σ t ^ q] by
        ext i; fin_cases i <;> simp [cuspModel_apply_zero, cuspModel_apply_one]]
      have hle : ‖toLp 2 ![σ t ^ 3, σ t ^ q]‖ ≤ |σ t| ^ 3 + |σ t| ^ q :=
        (norm_toLp_fin2_le _ _).trans_eq (by rw [abs_pow, abs_pow])
      have hq3 : |σ t| ^ q ≤ |σ t| ^ 3 := pow_le_pow_of_le_one (abs_nonneg _) h1' (by omega)
      calc ‖toLp 2 ![σ t ^ 3, σ t ^ q]‖ ≤ 2 * |σ t| ^ 3 := by linarith
        _ ≤ 2 * (C * |t|) ^ 3 := by gcongr
    change f₀ t = Ψ (cuspModel 3 q (σ t)) at hft; rw [hft, ← hLp]
    calc ‖Ψ (cuspModel 3 q (σ t)) - L (cuspModel 3 q (σ t))‖
        ≤ M * ‖cuspModel 3 q (σ t)‖ ^ 2 := hquad _ hδ'
      _ ≤ M * (2 * (C * |t|) ^ 3) ^ 2 := by gcongr
      _ = 4 * M * C ^ 6 * ‖|t| ^ 6‖ := by
          rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (abs_nonneg t) 6)]; ring
  have hjet := iteratedDeriv_eq_of_sub_isLittleO (shift_contDiffAt hf)
    (((hσ.pow 3).smul contDiffAt_const).add ((hσ.pow q).smul contDiffAt_const))
    (hbigO.trans_isLittleO (isLittleO_abs_pow_succ 5))
  have hf_eval (j : ℕ) (hj1 : 1 ≤ j) (hj5 : j ≤ 5) :
      iteratedDeriv j f t₀ =
        iteratedDeriv j (fun t ↦ σ t ^ 3) 0 • v₁ + iteratedDeriv j (fun t ↦ σ t ^ q) 0 • v₂ := by
    rw [← iteratedDeriv_shift_zero f t₀ hj1, hjet j hj5]
    have ha : ContDiffAt ℝ ∞ (fun t ↦ σ t ^ 3 • v₁) 0 := (hσ.pow 3).smul contDiffAt_const
    have hb : ContDiffAt ℝ ∞ (fun t ↦ σ t ^ q • v₂) 0 := (hσ.pow q).smul contDiffAt_const
    simpa [p] using (iteratedDeriv_fun_add ha hb j).trans (by
      rw [iteratedDeriv_smul_const (hσ.pow 3) v₁ j, iteratedDeriv_smul_const (hσ.pow q) v₂ j])
  have hd3 : iteratedDeriv 3 f t₀ = (6 * deriv σ 0 ^ 3) • v₁ := by
    rw [hf_eval 3 (by decide) (by decide), iteratedDeriv_pow_comp_self hσ hσ0 3,
      iteratedDeriv_pow_comp_vanish hσ hσ0 (by omega : 3 < q), zero_smul, add_zero]; norm_num
  refine ⟨?_, ?_,
    by rw [hd3]; exact smul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 3 hσ')) hv₁, ?_, ?_⟩
  · rw [← iteratedDeriv_one, hf_eval 1 (by decide) (by decide),
      iteratedDeriv_pow_comp_vanish hσ hσ0 (by omega : 1 < 3),
      iteratedDeriv_pow_comp_vanish hσ hσ0 (by omega : 1 < q)]; simp
  · rw [hf_eval 2 (by decide) (by decide),
      iteratedDeriv_pow_comp_vanish hσ hσ0 (by omega : 2 < 3),
      iteratedDeriv_pow_comp_vanish hσ hσ0 (by omega : 2 < q)]; simp
  · rintro rfl
    have hd4 : iteratedDeriv 4 f t₀ =
        iteratedDeriv 4 (fun t ↦ σ t ^ 3) 0 • v₁ + (24 * deriv σ 0 ^ 4) • v₂ := by
      rw [hf_eval 4 (by decide) (by decide), iteratedDeriv_pow_comp_self hσ hσ0 4]; norm_num
    rw [hd3, hd4]
    exact curveDet2_smul_add_smul_ne_zero hdet (mul_ne_zero (by norm_num) (pow_ne_zero 3 hσ'))
      (mul_ne_zero (by norm_num) (pow_ne_zero 4 hσ'))
  · rintro rfl
    have hd4 : iteratedDeriv 4 f t₀ = iteratedDeriv 4 (fun t ↦ σ t ^ 3) 0 • v₁ := by
      rw [hf_eval 4 (by decide) (by decide),
        iteratedDeriv_pow_comp_vanish hσ hσ0 (by omega : 4 < 5), zero_smul, add_zero]
    have hd5 : iteratedDeriv 5 f t₀ =
        iteratedDeriv 5 (fun t ↦ σ t ^ 3) 0 • v₁ + (120 * deriv σ 0 ^ 5) • v₂ := by
      rw [hf_eval 5 (by decide) (by decide), iteratedDeriv_pow_comp_self hσ hσ0 5]; norm_num
    refine ⟨by rw [hd3, hd4, curveDet2_smul_left, curveDet2_smul_right, curveDet2_self]; simp, ?_⟩
    rw [hd3, hd5]
    exact curveDet2_smul_add_smul_ne_zero hdet (mul_ne_zero (by norm_num) (pow_ne_zero 3 hσ'))
      (mul_ne_zero (by norm_num) (pow_ne_zero 5 hσ'))

private lemma psi_quad_remainder {Ψ : ℝ² → ℝ²} {L : ℝ² ≃L[ℝ] ℝ²}
    (hΨ0 : Ψ 0 = 0) (hΨ : ContDiffAt ℝ ∞ Ψ 0) (hΨ' : HasFDerivAt Ψ (L : ℝ² →L[ℝ] ℝ²) 0) :
    let v₁ := L (toLp 2 ![1, 0])
    let w₂ := (2 : ℝ)⁻¹ • iteratedDeriv 2 (fun x : ℝ ↦ Ψ (toLp 2 ![x, 0])) 0
    ∃ C₁ > (0 : ℝ), ∀ᶠ x in 𝓝 (0 : ℝ),
      ‖Ψ (toLp 2 ![x, 0]) - (x • v₁ + x ^ 2 • w₂)‖ ≤ C₁ * |x| ^ 3 := by
  intro v₁ w₂
  have h0_pt : toLp 2 ![(0 : ℝ), 0] = (0 : ℝ²) := by ext i; fin_cases i <;> simp
  let psi : ℝ → ℝ² := fun x ↦ Ψ (toLp 2 ![x, 0])
  have hpsi_cd : ContDiffAt ℝ ∞ psi 0 :=
    (h0_pt ▸ hΨ).comp 0 (contDiffAt_toLp_fin2 contDiffAt_id contDiffAt_const)
  have hpsi1 : deriv psi 0 = v₁ := by
    have hda : HasDerivAt (fun x : ℝ ↦ toLp 2 ![x, 0]) (toLp 2 ![1, 0]) 0 := by
      rw [show (fun x : ℝ ↦ toLp 2 ![x, 0]) = fun x ↦ x • toLp 2 ![(1 : ℝ), 0] by
        ext x i; fin_cases i <;> simp]
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const (toLp 2 ![(1 : ℝ), 0])
    have hcomp := (h0_pt ▸ hΨ').comp_hasDerivAt 0 hda
    simpa [psi, v₁, Function.comp_def] using hcomp.deriv
  let rpsi : ℝ → ℝ² := fun x ↦ psi x - (x ^ 1 • v₁ + x ^ 2 • w₂)
  have ha : ContDiffAt ℝ ∞ (fun x : ℝ ↦ x ^ 1 • v₁) 0 := (contDiffAt_id.pow 1).smul contDiffAt_const
  have hb : ContDiffAt ℝ ∞ (fun x : ℝ ↦ x ^ 2 • w₂) 0 := (contDiffAt_id.pow 2).smul contDiffAt_const
  have hrpsi_van : ∀ k < 3, iteratedDeriv k rpsi 0 = 0 := fun k hk ↦ by
    have hk_le : ((k : ℕ) : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
    change iteratedDeriv k (psi - (fun x : ℝ ↦ x ^ 1 • v₁ + x ^ 2 • w₂)) 0 = 0
    rw [iteratedDeriv_sub (hpsi_cd.of_le hk_le) ((ha.add hb).of_le hk_le),
      iteratedDeriv_fun_add ha hb k, iteratedDeriv_pow_smul_zero, iteratedDeriv_pow_smul_zero]
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
    · simp [iteratedDeriv_zero, psi, h0_pt, hΨ0]
    · simp [iteratedDeriv_one, hpsi1]
    · simp only [↓reduceIte, w₂, smul_smul]; norm_num; dsimp only [psi]; exact sub_self _
  obtain ⟨g, hg_cd, hg_eq, _, _⟩ :=
    ContDiff.exists_contDiffAt_eq_pow_mul_zero' (hpsi_cd.sub (ha.add hb)) hrpsi_van
  refine ⟨‖g 0‖ + 1, by positivity, ?_⟩
  filter_upwards [hg_eq, Metric.tendsto_nhds.mp hg_cd.continuousAt.tendsto 1 one_pos] with x hx hgx
  have hgn : ‖g x‖ ≤ ‖g 0‖ + 1 := by
    have h1 : ‖g x‖ ≤ ‖g x - g 0‖ + ‖g 0‖ := by simpa using norm_add_le (g x - g 0) (g 0)
    rw [← dist_eq_norm] at h1; linarith
  have hx' : psi x - (x • v₁ + x ^ 2 • w₂) = x ^ 3 • g x := by simpa [rpsi, pow_one] using hx
  rw [show Ψ (toLp 2 ![x, 0]) = psi x from rfl, hx', norm_smul, Real.norm_eq_abs, abs_pow]
  exact (mul_le_mul_of_nonneg_left hgn (by positivity)).trans_eq (mul_comm _ _)

private lemma cusp2q_nec {q : ℕ} (hq : q = 3 ∨ q = 5) {f : ℝ → ℝ²} {t₀ : ℝ}
    (hf : ContDiffAt ℝ ∞ f t₀) (h : IsCurveAEquivAt f (cuspModel 2 q) t₀ 0) :
    deriv f t₀ = 0 ∧ iteratedDeriv 2 f t₀ ≠ 0 ∧
      (q = 3 → curveDet2 (iteratedDeriv 2 f t₀) (iteratedDeriv 3 f t₀) ≠ 0) ∧
      (q = 5 → curveDet2 (iteratedDeriv 2 f t₀) (iteratedDeriv 3 f t₀) = 0 ∧
        cusp52JetInvariant f t₀ ≠ 0) := by
  obtain ⟨σ, Ψ, L, hσ0, hσ, hσ', hΨ0, hΨ, hΨ', heq⟩ :=
    exists_shifted_normal_data (by decide) (by omega) hf h
  let f₀ : ℝ → ℝ² := fun t ↦ f (t₀ + t) - f t₀
  let v₁ : ℝ² := L (toLp 2 ![1, 0])
  let v₂ : ℝ² := L (toLp 2 ![0, 1])
  have hdet : curveDet2 v₁ v₂ ≠ 0 := curveDet2_basis_ne_zero L
  have hv₁ : v₁ ≠ 0 := fun h0 ↦ hdet (by simp [h0, curveDet2_apply])
  let w₂ : ℝ² := (2 : ℝ)⁻¹ • iteratedDeriv 2 (fun x : ℝ ↦ Ψ (toLp 2 ![x, 0])) 0
  obtain ⟨C₁, hC₁, hrpsi_bd⟩ := psi_quad_remainder hΨ0 hΨ hΨ'
  obtain ⟨M, δ, hM, hδ, _, hslice⟩ := exists_fderiv_taylor_bounds hΨ hΨ0 hΨ'
  obtain ⟨C, _, hσ_bd⟩ := exists_abs_comp_le_mul_abs hσ hσ0
  let γ : ℝ → ℝ² := fun s ↦ s ^ 2 • v₁ + s ^ 4 • w₂ + s ^ q • v₂
  have hγ_cd : ContDiff ℝ ∞ γ :=
    (((contDiff_id.pow 2).smul contDiff_const).add ((contDiff_id.pow 4).smul contDiff_const)).add
      ((contDiff_id.pow q).smul contDiff_const)
  have ht_abs : Tendsto (fun t ↦ |σ t|) (𝓝 (0 : ℝ)) (𝓝 0) := by
    simpa [hσ0, Function.comp_def] using
      (continuous_abs.continuousAt (x := σ 0)).tendsto.comp hσ.continuousAt.tendsto
  have hrpsi_pull := ((continuous_pow 2).continuousAt.comp hσ.continuousAt).tendsto.eventually
    (by simpa [hσ0] using hrpsi_bd)
  have hbigO : (fun t ↦ f₀ t - (γ ∘ σ) t) =O[𝓝 (0 : ℝ)] fun t : ℝ ↦ |t| ^ (q + 1) := by
    refine Asymptotics.isBigO_iff.mpr ⟨(2 * M + C₁) * C ^ (q + 1), ?_⟩
    filter_upwards [heq, Metric.tendsto_nhds.mp ht_abs 1 one_pos,
      Metric.tendsto_nhds.mp ht_abs (min (δ / 3) 1) (by positivity), hσ_bd, hrpsi_pull] with
      t hft h1 h2 hC' hrpsi'
    rw [Real.dist_eq, sub_zero, abs_abs] at h1 h2
    have hp2 : |σ t| ^ 2 ≤ |σ t| := by nlinarith [abs_nonneg (σ t)]
    have hpq : |σ t| ^ q ≤ |σ t| :=
      (pow_le_pow_of_le_one (abs_nonneg _) h1.le (by omega : 1 ≤ q)).trans (by simp)
    have hδ' : |σ t ^ 2| + |σ t ^ q| < δ := by
      rw [abs_pow, abs_pow]; linarith [h2.trans_le (min_le_left _ _)]
    have hsplit : f₀ t - (γ ∘ σ) t =
        (Ψ (toLp 2 ![σ t ^ 2, σ t ^ q]) - Ψ (toLp 2 ![σ t ^ 2, 0]) - (σ t ^ q) • v₂) +
          (Ψ (toLp 2 ![σ t ^ 2, 0]) - (σ t ^ 2 • v₁ + (σ t ^ 2) ^ 2 • w₂)) := by
      change f₀ t = Ψ (cuspModel 2 q (σ t)) at hft
      rw [hft, show cuspModel 2 q (σ t) = toLp 2 ![σ t ^ 2, σ t ^ q] by
        ext i; fin_cases i <;> simp [cuspModel_apply_zero, cuspModel_apply_one]]
      simp only [γ, Function.comp_apply, show (σ t ^ 2) ^ 2 = σ t ^ 4 by ring]; abel
    have h1_bd : (|σ t ^ 2| + |σ t ^ q|) * |σ t ^ q| ≤ 2 * |σ t| ^ (q + 1) := by
      rw [abs_pow, abs_pow]
      calc (|σ t| ^ 2 + |σ t| ^ q) * |σ t| ^ q ≤ (2 * |σ t|) * |σ t| ^ q :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = 2 * |σ t| ^ (q + 1) := by rw [pow_succ']; ring
    have h2_bd : |σ t ^ 2| ^ 3 ≤ |σ t| ^ (q + 1) := by
      rw [abs_pow, ← pow_mul]; exact pow_le_pow_of_le_one (abs_nonneg _) h1.le (by omega)
    have hpowC : |σ t| ^ (q + 1) ≤ C ^ (q + 1) * |t| ^ (q + 1) := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hC' (q + 1)
    rw [hsplit]
    calc ‖_ + _‖ ≤ ‖Ψ (toLp 2 ![σ t ^ 2, σ t ^ q]) - Ψ (toLp 2 ![σ t ^ 2, 0]) - (σ t ^ q) • v₂‖ +
            ‖Ψ (toLp 2 ![σ t ^ 2, 0]) - (σ t ^ 2 • v₁ + (σ t ^ 2) ^ 2 • w₂)‖ := norm_add_le _ _
      _ ≤ M * (|σ t ^ 2| + |σ t ^ q|) * |σ t ^ q| + C₁ * |σ t ^ 2| ^ 3 :=
            add_le_add (hslice _ _ hδ') hrpsi'
      _ ≤ M * (2 * |σ t| ^ (q + 1)) + C₁ * |σ t| ^ (q + 1) :=
            add_le_add (by rw [mul_assoc M]; exact mul_le_mul_of_nonneg_left h1_bd hM.le)
              (mul_le_mul_of_nonneg_left h2_bd hC₁.le)
      _ ≤ (2 * M + C₁) * C ^ (q + 1) * ‖|t| ^ (q + 1)‖ := by
          rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (abs_nonneg t) (q + 1))]
          calc M * (2 * |σ t| ^ (q + 1)) + C₁ * |σ t| ^ (q + 1)
              = (2 * M + C₁) * |σ t| ^ (q + 1) := by ring
            _ ≤ (2 * M + C₁) * (C ^ (q + 1) * |t| ^ (q + 1)) :=
                mul_le_mul_of_nonneg_left hpowC (by positivity)
            _ = _ := by ring
  have hjet := iteratedDeriv_eq_of_sub_isLittleO (shift_contDiffAt hf)
    ((by rw [hσ0]; exact hγ_cd.contDiffAt : ContDiffAt ℝ ∞ γ (σ 0)).comp 0 hσ)
    (hbigO.trans_isLittleO (isLittleO_abs_pow_succ q))
  have hf_eval (j : ℕ) (hj1 : 1 ≤ j) (hjq : j ≤ q) :
      iteratedDeriv j f t₀ =
        iteratedDeriv j (fun t ↦ σ t ^ 2) 0 • v₁ + iteratedDeriv j (fun t ↦ σ t ^ 4) 0 • w₂ +
          iteratedDeriv j (fun t ↦ σ t ^ q) 0 • v₂ := by
    rw [← iteratedDeriv_shift_zero f t₀ hj1, hjet j hjq]
    have ha : ContDiffAt ℝ ∞ (fun t ↦ σ t ^ 2 • v₁) 0 := (hσ.pow 2).smul contDiffAt_const
    have hb : ContDiffAt ℝ ∞ (fun t ↦ σ t ^ 4 • w₂) 0 := (hσ.pow 4).smul contDiffAt_const
    have hc : ContDiffAt ℝ ∞ (fun t ↦ σ t ^ q • v₂) 0 := (hσ.pow q).smul contDiffAt_const
    simpa [γ, Function.comp_def] using (iteratedDeriv_fun_add (ha.add hb) hc j).trans (by
      rw [iteratedDeriv_fun_add ha hb j, iteratedDeriv_smul_const (hσ.pow 2),
        iteratedDeriv_smul_const (hσ.pow 4), iteratedDeriv_smul_const (hσ.pow q)])
  have hd2 : iteratedDeriv 2 f t₀ = (2 * deriv σ 0 ^ 2) • v₁ := by
    rw [hf_eval 2 (by decide) (by omega), iteratedDeriv_pow_comp_self hσ hσ0 2,
      iteratedDeriv_pow_comp_vanish hσ hσ0 (by omega : 2 < 4),
      iteratedDeriv_pow_comp_vanish hσ hσ0 (by omega : 2 < q)]; simp
  refine ⟨?_,
    by rw [hd2]; exact smul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hσ')) hv₁, ?_, ?_⟩
  · rw [← iteratedDeriv_one, hf_eval 1 (by decide) (by omega),
      iteratedDeriv_pow_comp_vanish hσ hσ0 (by omega : 1 < 2),
      iteratedDeriv_pow_comp_vanish hσ hσ0 (by omega : 1 < 4),
      iteratedDeriv_pow_comp_vanish hσ hσ0 (by omega : 1 < q)]; simp
  · rintro rfl
    have hd3 : iteratedDeriv 3 f t₀ =
        iteratedDeriv 3 (fun t ↦ σ t ^ 2) 0 • v₁ + (6 * deriv σ 0 ^ 3) • v₂ := by
      rw [hf_eval 3 (by decide) (by decide),
        iteratedDeriv_pow_comp_vanish hσ hσ0 (by omega : 3 < 4),
        iteratedDeriv_pow_comp_self hσ hσ0 3, zero_smul, add_zero]; norm_num
    rw [hd2, hd3]
    exact curveDet2_smul_add_smul_ne_zero hdet (mul_ne_zero (by norm_num) (pow_ne_zero 2 hσ'))
      (mul_ne_zero (by norm_num) (pow_ne_zero 3 hσ'))
  · rintro rfl
    have hd3 : iteratedDeriv 3 f t₀ = iteratedDeriv 3 (fun t ↦ σ t ^ 2) 0 • v₁ := by
      rw [hf_eval 3 (by decide) (by decide),
        iteratedDeriv_pow_comp_vanish hσ hσ0 (by omega : 3 < 4),
        iteratedDeriv_pow_comp_vanish hσ hσ0 (by omega : 3 < 5)]; simp
    refine ⟨by rw [hd2, hd3, curveDet2_smul_left, curveDet2_smul_right, curveDet2_self]; simp, ?_⟩
    have hinv_eq : cusp52JetInvariant f t₀ = cusp52JetInvariant (γ ∘ σ) 0 := by
      simp only [cusp52JetInvariant_apply, ← iteratedDeriv_shift_zero f t₀ (by decide : 1 ≤ 2),
        ← iteratedDeriv_shift_zero f t₀ (by decide : 1 ≤ 3),
        ← iteratedDeriv_shift_zero f t₀ (by decide : 1 ≤ 4),
        ← iteratedDeriv_shift_zero f t₀ (by decide : 1 ≤ 5),
        hjet 2 (by decide), hjet 3 (by decide), hjet 4 (by decide), hjet 5 (by decide)]
    have ha : ContDiffAt ℝ ∞ (fun s : ℝ ↦ s ^ 2 • v₁) 0 :=
      (contDiffAt_id.pow 2).smul contDiffAt_const
    have hb : ContDiffAt ℝ ∞ (fun s : ℝ ↦ s ^ 4 • w₂) 0 :=
      (contDiffAt_id.pow 4).smul contDiffAt_const
    have hc : ContDiffAt ℝ ∞ (fun s : ℝ ↦ s ^ 5 • v₂) 0 :=
      (contDiffAt_id.pow 5).smul contDiffAt_const
    have hγ1 : deriv γ 0 = 0 := by
      have hz := ((hasDerivAt_pow 2 (0 : ℝ)).smul_const v₁).fun_add
        ((hasDerivAt_pow 4 (0 : ℝ)).smul_const w₂) |>.fun_add
        ((hasDerivAt_pow 5 (0 : ℝ)).smul_const v₂)
      simpa [γ] using hz.deriv
    have hγ_d (k : ℕ) : iteratedDeriv k γ 0 = iteratedDeriv k (fun s : ℝ ↦ s ^ 2 • v₁) 0 +
        iteratedDeriv k (fun s : ℝ ↦ s ^ 4 • w₂) 0 +
        iteratedDeriv k (fun s : ℝ ↦ s ^ 5 • v₂) 0 := by
      simpa [γ] using (iteratedDeriv_fun_add (ha.add hb) hc k).trans
        (congrArg (· + _) (iteratedDeriv_fun_add ha hb k))
    have hγ2 : iteratedDeriv 2 γ 0 = (2 : ℝ) • v₁ := by simp [hγ_d 2, iteratedDeriv_pow_smul_zero]
    have hγ3 : iteratedDeriv 3 γ 0 = 0 := by simp [hγ_d 3, iteratedDeriv_pow_smul_zero]
    have hγ5 : iteratedDeriv 5 γ 0 = (120 : ℝ) • v₂ := by
      simp [hγ_d 5, iteratedDeriv_pow_smul_zero]; norm_num
    have hγ_inv : cusp52JetInvariant γ 0 = 720 * curveDet2 v₁ v₂ := by
      rw [cusp52JetInvariant_apply, hγ2, hγ3, hγ5, curveDet2_smul_left, curveDet2_smul_right,
        curveDet2_apply]; simp; ring
    rw [hinv_eq, cusp52JetInvariant_comp hγ_cd.contDiffAt (by simp [γ]) hγ1 hσ hσ0
      (by rw [hγ3, curveDet2_apply]; simp), hγ_inv]
    exact mul_ne_zero (pow_ne_zero 7 hσ') (mul_ne_zero (by norm_num) hdet)

/-- Necessary jet conditions for a continuous $(2, 3)$-cusp germ at $t_0$. -/
theorem IsCusp32At.jet_nec {f : ℝ → ℝ²} {t₀ : ℝ} (hf : ContinuousAt f t₀) (h : IsCusp32At f t₀) :
    ContDiffAt ℝ ∞ f t₀ ∧ deriv f t₀ = 0 ∧ iteratedDeriv 2 f t₀ ≠ 0 ∧
      curveDet2 (iteratedDeriv 2 f t₀) (iteratedDeriv 3 f t₀) ≠ 0 := by
  have hcd := h.contDiffAt hf; obtain ⟨a, b, c, _⟩ := cusp2q_nec (Or.inl rfl) hcd h
  exact ⟨hcd, a, b, c rfl⟩

/-- Necessary jet conditions for a continuous $(3, 4)$-cusp germ at $t_0$. -/
theorem IsCusp43At.jet_nec {f : ℝ → ℝ²} {t₀ : ℝ} (hf : ContinuousAt f t₀) (h : IsCusp43At f t₀) :
    ContDiffAt ℝ ∞ f t₀ ∧ deriv f t₀ = 0 ∧ iteratedDeriv 2 f t₀ = 0 ∧
      iteratedDeriv 3 f t₀ ≠ 0 ∧ curveDet2 (iteratedDeriv 3 f t₀) (iteratedDeriv 4 f t₀) ≠ 0 := by
  have hcd := h.contDiffAt hf; obtain ⟨a, b, c, d, _⟩ := cusp3q_nec (Or.inl rfl) hcd h
  exact ⟨hcd, a, b, c, d rfl⟩

/-- Necessary jet conditions for a continuous $(2, 5)$-cusp germ at $t_0$. -/
theorem IsCusp52At.jet_nec {f : ℝ → ℝ²} {t₀ : ℝ} (hf : ContinuousAt f t₀) (h : IsCusp52At f t₀) :
    ContDiffAt ℝ ∞ f t₀ ∧ deriv f t₀ = 0 ∧ iteratedDeriv 2 f t₀ ≠ 0 ∧
      curveDet2 (iteratedDeriv 2 f t₀) (iteratedDeriv 3 f t₀) = 0 ∧
      cusp52JetInvariant f t₀ ≠ 0 := by
  have hcd := h.contDiffAt hf; obtain ⟨a, b, _, d⟩ := cusp2q_nec (Or.inr rfl) hcd h
  exact ⟨hcd, a, b, d rfl⟩

/-- Necessary jet conditions for a continuous $(3, 5)$-cusp germ at $t_0$. -/
theorem IsCusp53At.jet_nec {f : ℝ → ℝ²} {t₀ : ℝ} (hf : ContinuousAt f t₀) (h : IsCusp53At f t₀) :
    ContDiffAt ℝ ∞ f t₀ ∧ deriv f t₀ = 0 ∧ iteratedDeriv 2 f t₀ = 0 ∧
      iteratedDeriv 3 f t₀ ≠ 0 ∧ curveDet2 (iteratedDeriv 3 f t₀) (iteratedDeriv 4 f t₀) = 0 ∧
      curveDet2 (iteratedDeriv 3 f t₀) (iteratedDeriv 5 f t₀) ≠ 0 := by
  have hcd := h.contDiffAt hf; obtain ⟨a, b, c, _, e⟩ := cusp3q_nec (Or.inr rfl) hcd h
  exact ⟨hcd, a, b, c, e rfl⟩

end JetCalculusAndNecessity

end WaveFront
