/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.SpecialFunctions.SimplexBeta.ArrangementBeta

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Real Arrangement Master Function, Chamber Beta Integrals, and Complex Compatibility

This module develops the real-valued one-dimensional arrangement master function
$\Phi_{\mathbb{R}}(t) = \prod_{k=0}^{n-1} |t - z_k|^{a_k}$, the real chamber logarithmic Beta
integrals $B^{\mathbb{R}}_{j, r}$, and the pairwise configuration product
$\prod_{j \ne l} |z_j - z_l|^{a_l}$ for real exponents $a_k > 1$. It proves continuity and
differentiability of $|u|^a$ and $|u|^a / u$, verifies compatibility with
`Complex.regArrangementBetaEntry` for unit ray branches via integration by parts, and deduces the
real Stokes row-sum identity.

## Main declarations

* `Real.arrangementMasterFn`, `Real.arrangementBetaEntry`, `Real.arrangementPairProd`: real
  arrangement master function, chamber Beta integral, and pairwise power product.
* `Real.arrangementPairProd_pos`, `Real.continuous_arrangementMasterFn`,
  `Real.continuous_arrangementMasterFn_div`, `Real.arrangement_hasDerivAt_abs_rpow`,
  `Real.arrangement_hasDerivAt_abs_rpow_div`,
  `Real.hasDerivAt_arrangementMasterFn`: positivity, global continuity, and global
  differentiability of real power kernels for $a_k > 1$ (and $a_k > 2$).
* `Complex.regArrangementBetaEntry_ofReal_eq`, `Complex.arrangementPairProd_ofReal_eq`,
  `Real.sum_arrangementBetaEntry_eq_zero`: real-complex compatibility for $a_k > 1$ with unit ray
  branches, and the real Stokes row-sum identity.

## References

* Alexander Varchenko, *Determinant of $\mathbb F_p$-hypergeometric solutions under ample
  reduction*, arXiv:2010.11275 (2020) (source licensed under CC BY 4.0).
-/

public section

open Finset MeasureTheory Set

/-! ### 1. Real Arrangement Master Function, Beta Entries, and Regularity -/

namespace Real

/-- Real arrangement master function $\Phi_{\mathbb{R}}(t) = \prod_{k=0}^{n-1} |t - z_k|^{a_k}$
for configuration $z : \mathrm{Fin}\,n \to \mathbb{R}$ and exponents
$a : \mathrm{Fin}\,n \to \mathbb{R}$. -/
noncomputable def arrangementMasterFn {n : ℕ} (z a : Fin n → ℝ) (t : ℝ) : ℝ :=
  ∏ k : Fin n, |t - z k| ^ a k

theorem arrangementMasterFn_def {n : ℕ} (z a : Fin n → ℝ) :
    arrangementMasterFn z a = fun t : ℝ ↦ ∏ k : Fin n, |t - z k| ^ a k := by
  rfl

theorem arrangementMasterFn_apply {n : ℕ} (z a : Fin n → ℝ) (t : ℝ) :
    arrangementMasterFn z a t = ∏ k : Fin n, |t - z k| ^ a k := by
  rfl

/-- Real chamber logarithmic Beta integral
$a_r \int_{z_j}^{z_{j+1}} \Phi_{\mathbb{R}}(t) / (t - z_r)\,dt$. -/
noncomputable def arrangementBetaEntry {n : ℕ} (z a : Fin n → ℝ) (j : Fin (n - 1))
    (r : Fin n) : ℝ :=
  a r * ∫ t in z ⟨j.val, by omega⟩..z ⟨j.val + 1, by omega⟩,
    arrangementMasterFn z a t / (t - z r)

theorem arrangementBetaEntry_def {n : ℕ} (z a : Fin n → ℝ) :
    arrangementBetaEntry z a = fun (j : Fin (n - 1)) (r : Fin n) ↦
      a r * ∫ t in z ⟨j.val, by omega⟩..z ⟨j.val + 1, by omega⟩,
        arrangementMasterFn z a t / (t - z r) := by
  rfl

theorem arrangementBetaEntry_apply {n : ℕ} (z a : Fin n → ℝ) (j : Fin (n - 1))
    (r : Fin n) :
    arrangementBetaEntry z a j r =
      a r * ∫ t in z ⟨j.val, by omega⟩..z ⟨j.val + 1, by omega⟩,
        arrangementMasterFn z a t / (t - z r) := by
  rfl

/-- Pairwise absolute-difference power product
$\prod_{j=0}^{n-1} \prod_{l \ne j} |z_j - z_l|^{a_l}$. -/
noncomputable def arrangementPairProd {n : ℕ} (z a : Fin n → ℝ) : ℝ :=
  ∏ j : Fin n, ∏ l ∈ Finset.univ.erase j, |z j - z l| ^ a l

theorem arrangementPairProd_def {n : ℕ} (z a : Fin n → ℝ) :
    arrangementPairProd z a = ∏ j : Fin n, ∏ l ∈ Finset.univ.erase j, |z j - z l| ^ a l := by
  rfl

/-- For any strictly increasing configuration $z_0 < \dots < z_{n-1}$, `Real.arrangementPairProd`
is strictly positive. -/
theorem arrangementPairProd_pos {n : ℕ} {z : Fin n → ℝ} (hz : StrictMono z) (a : Fin n → ℝ) :
    0 < arrangementPairProd z a := by
  refine Finset.prod_pos fun j _ ↦ Finset.prod_pos fun l hl ↦ ?_
  have hne : z j - z l ≠ 0 := sub_ne_zero.mpr (hz.injective.ne (Finset.ne_of_mem_erase hl).symm)
  exact Real.rpow_pos_of_pos (abs_pos.mpr hne) _

@[simp]
theorem arrangementMasterFn_zero {n : ℕ} (z : Fin n → ℝ) (t : ℝ) :
    arrangementMasterFn z 0 t = 1 := by
  simp [arrangementMasterFn]

@[simp]
theorem arrangementBetaEntry_zero {n : ℕ} (z : Fin n → ℝ) (j : Fin (n - 1)) (r : Fin n) :
    arrangementBetaEntry z 0 j r = 0 := by
  simp [arrangementBetaEntry]

@[simp]
theorem arrangementPairProd_zero {n : ℕ} (z : Fin n → ℝ) :
    arrangementPairProd z 0 = 1 := by
  simp [arrangementPairProd]

private lemma continuous_finset_prod_real {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun t : ℝ ↦ ∏ i ∈ s, f i t) := by
  induction s using Finset.cons_induction with
  | empty => simpa using continuous_const
  | cons a s ha ih =>
    simp_rw [Finset.prod_cons]
    exact (hf a (Finset.mem_cons_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))

private lemma continuous_abs_rpow {a : ℝ} (ha : 0 < a) :
    Continuous (fun u : ℝ ↦ |u| ^ a) :=
  continuous_abs.rpow_const fun _ ↦ Or.inr ha.le

private lemma abs_rpow_div_eq_if {a u : ℝ} (ha : 1 < a) :
    |u| ^ a / u = if u ≤ 0 then -((-u) ^ (a - 1)) else u ^ (a - 1) := by
  rcases lt_trichotomy u 0 with hlt | rfl | hgt
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt.le h, abs_of_neg hlt]
    have hpos : 0 < -u := neg_pos.mpr hlt
    conv_lhs => rw [show a = (a - 1) + 1 by ring, Real.rpow_add hpos, Real.rpow_one]
    field_simp [hlt.ne]
  · have ha1 : a - 1 ≠ 0 := sub_ne_zero.mpr ha.ne'
    simp [Real.zero_rpow ha1]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hgt.not_ge, abs_of_pos hgt]
    conv_lhs => rw [show a = (a - 1) + 1 by ring, Real.rpow_add hgt, Real.rpow_one]
    field_simp [hgt.ne']

private lemma continuous_abs_rpow_div {a : ℝ} (ha : 1 < a) :
    Continuous (fun u : ℝ ↦ |u| ^ a / u) := by
  have h_eq : (fun u : ℝ ↦ |u| ^ a / u) =
      fun u : ℝ ↦ if u ≤ 0 then -((-u) ^ (a - 1)) else u ^ (a - 1) := by
    funext u
    exact abs_rpow_div_eq_if ha
  rw [h_eq]
  refine Continuous.if_le ?_ ?_ continuous_id continuous_const fun u hu ↦ ?_
  · exact (continuous_neg.rpow_const fun _ ↦ Or.inr (by linarith)).neg
  · exact continuous_id.rpow_const fun _ ↦ Or.inr (by linarith)
  · have ha1 : a - 1 ≠ 0 := sub_ne_zero.mpr ha.ne'
    simp [hu, Real.zero_rpow ha1]

private lemma arrangementMasterFn_div_eq_prod {n : ℕ} (z a : Fin n → ℝ) (r : Fin n) (t : ℝ) :
    arrangementMasterFn z a t / (t - z r) =
      ∏ k : Fin n, if k = r then |t - z k| ^ a k / (t - z k) else |t - z k| ^ a k := by
  rw [arrangementMasterFn_apply, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r), ite_eq_left rfl]
  have htail :
      ∏ k ∈ Finset.univ.erase r,
          (if k = r then |t - z k| ^ a k / (t - z k) else |t - z k| ^ a k) =
        ∏ k ∈ Finset.univ.erase r, |t - z k| ^ a k := by
    refine Finset.prod_congr rfl fun k hk ↦ ?_
    rw [ite_eq_right (Finset.ne_of_mem_erase hk)]
  rw [htail]
  ring

/-- Global continuity of `Real.arrangementMasterFn` when all exponents satisfy $0 < a_k$. -/
theorem continuous_arrangementMasterFn {n : ℕ} (z : Fin n → ℝ) {a : Fin n → ℝ}
    (ha : ∀ k, 0 < a k) : Continuous (arrangementMasterFn z a) := by
  rw [arrangementMasterFn_def]
  refine continuous_finset_prod_real Finset.univ fun k _ ↦ ?_
  exact (continuous_abs_rpow (ha k)).comp (continuous_id.sub continuous_const)

/-- Global continuity of $t \mapsto \Phi_{\mathbb{R}}(t) / (t - z_r)$ when all exponents satisfy
$1 < a_k$. -/
theorem continuous_arrangementMasterFn_div {n : ℕ} (z : Fin n → ℝ) {a : Fin n → ℝ}
    (ha : ∀ k, 1 < a k) (r : Fin n) :
    Continuous (fun t : ℝ ↦ arrangementMasterFn z a t / (t - z r)) := by
  simp_rw [arrangementMasterFn_div_eq_prod]
  refine continuous_finset_prod_real Finset.univ fun k _ ↦ ?_
  split_ifs with hkr
  · exact (continuous_abs_rpow_div (ha k)).comp (continuous_id.sub continuous_const)
  · exact (continuous_abs_rpow (by linarith [ha k])).comp (continuous_id.sub continuous_const)

/-- Global derivative of $x \mapsto |x|^a$ on $\mathbb{R}$ for $1 < a$. -/
theorem arrangement_hasDerivAt_abs_rpow {a : ℝ} (ha : 1 < a) (u : ℝ) :
    HasDerivAt (fun x : ℝ ↦ |x| ^ a) (a * (|u| ^ a / u)) u := by
  rcases lt_trichotomy u 0 with hlt | rfl | hgt
  · have hsub : (fun x : ℝ ↦ |x| ^ a) =ᶠ[nhds u] fun x : ℝ ↦ (-x) ^ a := by
      filter_upwards [eventually_lt_nhds hlt] with x hx
      rw [abs_of_neg hx]
    have hd : HasDerivAt (fun x : ℝ ↦ (-x) ^ a) (-1 * a * (-u) ^ (a - 1)) u :=
      (hasDerivAt_neg u).rpow_const (p := a) (Or.inl (neg_pos.mpr hlt).ne')
    refine (hd.congr_of_eventuallyEq hsub).congr_deriv ?_
    rw [abs_of_neg hlt]
    conv_rhs => rw [show a = (a - 1) + 1 by ring, Real.rpow_add (neg_pos.mpr hlt), Real.rpow_one]
    field_simp [hlt.ne]
    ring
  · have ha1 : 0 < a - 1 := by linarith
    have ha0 : a ≠ 0 := by linarith
    simp only [abs_zero, Real.zero_rpow ha0, div_zero, mul_zero]
    rw [hasDerivAt_iff_tendsto_slope_zero]
    have hslope : (fun t : ℝ ↦ t⁻¹ • (|0 + t| ^ a - |0| ^ a)) =ᶠ[nhdsWithin 0 {0}ᶜ]
        fun t : ℝ ↦ (if 0 < t then 1 else -1) * |t| ^ (a - 1) := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      have htne : t ≠ 0 := ht
      simp only [zero_add, abs_zero, Real.zero_rpow ha0, sub_zero, smul_eq_mul]
      rcases lt_or_gt_of_ne htne with hneg | hpos
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hneg.not_gt, abs_of_neg hneg]
        conv_lhs =>
          rw [show a = (a - 1) + 1 by ring, Real.rpow_add (neg_pos.mpr hneg), Real.rpow_one]
        field_simp [htne]
      · rw [ite_eq_left hpos, abs_of_pos hpos]
        conv_lhs => rw [show a = (a - 1) + 1 by ring, Real.rpow_add hpos, Real.rpow_one]
        field_simp [htne]
    refine Filter.Tendsto.congr' hslope.symm ?_
    rw [Metric.tendsto_nhds]
    intro ε hε
    have htend : Filter.Tendsto (fun t : ℝ ↦ |t| ^ (a - 1)) (nhds 0) (nhds 0) := by
      have hc := (continuous_abs_rpow ha1).tendsto 0
      simpa [Real.zero_rpow ha1.ne'] using hc
    filter_upwards [(htend.mono_left nhdsWithin_le_nhds).eventually
      (Metric.ball_mem_nhds 0 hε)] with t ht
    rw [Real.dist_eq, sub_zero] at ht ⊢
    calc
      |(if 0 < t then (1 : ℝ) else -1) * |t| ^ (a - 1)| =
          |(if 0 < t then (1 : ℝ) else -1)| * |(|t| ^ (a - 1))| := abs_mul _ _
      _ = 1 * |(|t| ^ (a - 1))| := by split_ifs <;> simp
      _ < ε := by simpa using ht
  · have hsub : (fun x : ℝ ↦ |x| ^ a) =ᶠ[nhds u] fun x : ℝ ↦ x ^ a := by
      filter_upwards [eventually_gt_nhds hgt] with x hx
      rw [abs_of_pos hx]
    have hd : HasDerivAt (fun x : ℝ ↦ x ^ a) (a * u ^ (a - 1)) u :=
      Real.hasDerivAt_rpow_const (Or.inl hgt.ne')
    refine (hd.congr_of_eventuallyEq hsub).congr_deriv ?_
    have hpow : u ^ a = u ^ (a - 1) * u := by
      conv_lhs => rw [show a = (a - 1) + 1 by ring, Real.rpow_add hgt, Real.rpow_one]
    rw [abs_of_pos hgt, hpow]
    field_simp [hgt.ne']

/-- Global derivative of $x \mapsto |x|^a / x$ on $\mathbb{R}$ for $2 < a$. -/
theorem arrangement_hasDerivAt_abs_rpow_div {a : ℝ} (ha : 2 < a) (u : ℝ) :
    HasDerivAt (fun x : ℝ ↦ |x| ^ a / x) ((a - 1) * |u| ^ (a - 2)) u := by
  have ha1 : 1 < a := by linarith
  have ha2 : 0 < a - 2 := by linarith
  rcases lt_trichotomy u 0 with hlt | rfl | hgt
  · have hsub : (fun x : ℝ ↦ |x| ^ a / x) =ᶠ[nhds u] fun x : ℝ ↦ -((-x) ^ (a - 1)) := by
      filter_upwards [eventually_lt_nhds hlt] with x hx
      rw [abs_rpow_div_eq_if ha1, ite_eq_left_iff.mpr fun h ↦ absurd hx.le h]
    have hd : HasDerivAt (fun x : ℝ ↦ -((-x) ^ (a - 1)))
        (-(-1 * (a - 1) * (-u) ^ (a - 1 - 1))) u :=
      ((hasDerivAt_neg u).rpow_const (p := a - 1) (Or.inl (neg_pos.mpr hlt).ne')).neg
    refine (hd.congr_of_eventuallyEq hsub).congr_deriv ?_
    rw [abs_of_neg hlt]
    ring_nf
  · simp only [abs_zero, Real.zero_rpow ha2.ne', mul_zero]
    rw [hasDerivAt_iff_tendsto_slope_zero]
    have hslope : (fun t : ℝ ↦ t⁻¹ • (|0 + t| ^ a / (0 + t) - |0| ^ a / 0)) =ᶠ[nhdsWithin 0 {0}ᶜ]
        fun t : ℝ ↦ |t| ^ (a - 2) := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      have htne : t ≠ 0 := ht
      simp only [zero_add, div_zero, sub_zero, smul_eq_mul]
      have hpos : 0 < |t| := abs_pos.mpr htne
      conv_lhs => rw [show a = (a - 2) + 2 by ring, Real.rpow_add hpos, Real.rpow_two, sq_abs]
      field_simp [htne]
    refine Filter.Tendsto.congr' hslope.symm ?_
    have hc := (continuous_abs_rpow ha2).tendsto 0
    simpa [Real.zero_rpow ha2.ne'] using hc.mono_left nhdsWithin_le_nhds
  · have hsub : (fun x : ℝ ↦ |x| ^ a / x) =ᶠ[nhds u] fun x : ℝ ↦ x ^ (a - 1) := by
      filter_upwards [eventually_gt_nhds hgt] with x hx
      rw [abs_rpow_div_eq_if ha1, ite_eq_right_iff.mpr fun h ↦ absurd h hx.not_ge]
    have hd : HasDerivAt (fun x : ℝ ↦ x ^ (a - 1)) ((a - 1) * u ^ (a - 1 - 1)) u :=
      Real.hasDerivAt_rpow_const (Or.inl hgt.ne')
    refine (hd.congr_of_eventuallyEq hsub).congr_deriv ?_
    rw [abs_of_pos hgt]
    ring_nf

/-- Derivative of `Real.arrangementMasterFn` away from all configuration points $z_k$ when
$1 < a_k$. -/
theorem hasDerivAt_arrangementMasterFn {n : ℕ} (z : Fin n → ℝ) {a : Fin n → ℝ}
    (ha : ∀ k, 1 < a k) (t : ℝ) (ht : ∀ k, t ≠ z k) :
    HasDerivAt (arrangementMasterFn z a)
      (∑ k : Fin n, a k * arrangementMasterFn z a t / (t - z k)) t := by
  have h_each : ∀ k ∈ Finset.univ,
      HasDerivAt (fun s : ℝ ↦ |s - z k| ^ a k)
        (a k * (|t - z k| ^ a k / (t - z k))) t := by
    intro k _
    refine ((arrangement_hasDerivAt_abs_rpow (ha k) (t - z k)).comp t
      ((hasDerivAt_id t).sub (hasDerivAt_const t (z k)))).congr_deriv ?_
    simp
  have hprod := HasDerivAt.fun_finsetProd h_each
  refine hprod.congr_deriv ?_
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [smul_eq_mul]
  rw [arrangementMasterFn_apply, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
  have htz : t - z k ≠ 0 := sub_ne_zero.mpr (ht k)
  field_simp [htz]

end Real

/-! ### 2. Complex-to-Real Compatibility and Real Stokes Identity -/

namespace Complex

private lemma intervalIntegrable_finset_sum_real {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    {a b : ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun t : ℝ ↦ ∑ i ∈ s, f i t) volume a b := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons x s hx ih =>
    simp_rw [Finset.sum_cons]
    exact (hf x (Finset.mem_cons_self x s)).add
      (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))

private lemma arrangementMasterFn_ofReal_eqOn {n : ℕ} {z : Fin n → ℝ} (hz : StrictMono z)
    (a : Fin n → ℝ) (j : Fin (n - 1)) :
    let j₀ : Fin n := ⟨j.val, by omega⟩
    let j₁ : Fin n := ⟨j.val + 1, by omega⟩
    ∀ t ∈ Ioo (z j₀) (z j₁),
      arrangementMasterFn z (fun k ↦ (a k : ℂ)) 1 1 t =
        (Real.arrangementMasterFn z a t : ℂ) := by
  intro j₀ j₁ t ht
  rw [arrangementMasterFn_apply, Real.arrangementMasterFn_apply, Complex.ofReal_prod]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  have hne : t ≠ z k := by
    intro htk
    rcases le_or_gt k j₀ with hkj | hjk
    · have := hz.monotone hkj; linarith [ht.1]
    · have h1k : j₁ ≤ k := Fin.le_def.mpr (Nat.succ_le_of_lt (Fin.lt_def.mp hjk))
      have := hz.monotone h1k; linarith [ht.2]
  rcases lt_or_gt_of_ne (sub_ne_zero.mpr hne) with hneg | hpos
  · rw [rayPowerBranch_of_neg hneg, Pi.one_apply, one_mul,
      ← Complex.ofReal_cpow (neg_pos.mpr hneg).le]
    congr 1
    rw [abs_of_neg hneg]
  · rw [rayPowerBranch_of_pos hpos, Pi.one_apply, one_mul, ← Complex.ofReal_cpow hpos.le]
    congr 1
    rw [abs_of_pos hpos]

/-- For real exponents $a_k > 1$ and unit branch factors $c_- = c_+ = 1$,
`Complex.regArrangementBetaEntry` coincides with `(Real.arrangementBetaEntry z a j r : ℂ)`. -/
theorem regArrangementBetaEntry_ofReal_eq {n : ℕ} {z : Fin n → ℝ} (hz : StrictMono z)
    {a : Fin n → ℝ} (ha : ∀ k, 1 < a k) (j : Fin (n - 1)) (r : Fin n) :
    regArrangementBetaEntry z (fun k ↦ (a k : ℂ)) 1 1 j r =
      (Real.arrangementBetaEntry z a j r : ℂ) := by
  let j₀ : Fin n := ⟨j.val, by omega⟩
  let j₁ : Fin n := ⟨j.val + 1, by omega⟩
  have hzab : z j₀ < z j₁ := hz (by simp [j₀, j₁, Fin.lt_def])
  have hΦ : ∀ t ∈ Ioo (z j₀) (z j₁),
      arrangementMasterFn z (fun k ↦ (a k : ℂ)) 1 1 t =
        (Real.arrangementMasterFn z a t : ℂ) :=
    arrangementMasterFn_ofReal_eqOn hz a j
  have hcont_Φ : Continuous (Real.arrangementMasterFn z a) :=
    Real.continuous_arrangementMasterFn z fun k ↦ by linarith [ha k]
  have hint_plain :
      ∫ t in z j₀..z j₁, arrangementMasterFn z (fun k ↦ (a k : ℂ)) 1 1 t =
        ((∫ t in z j₀..z j₁, Real.arrangementMasterFn z a t : ℝ) : ℂ) := by
    rw [intervalIntegral.integral_congr_Ioo_of_le hzab.le hΦ]
    simpa only [Complex.ofRealCLM_apply] using
      Complex.ofRealCLM.intervalIntegral_comp_comm (hcont_Φ.intervalIntegrable _ _)
  have hint_div (k : Fin n) :
      ∫ t in z j₀..z j₁, arrangementMasterFn z (fun m ↦ (a m : ℂ)) 1 1 t / ((t - z k : ℝ) : ℂ) =
        ((∫ t in z j₀..z j₁, Real.arrangementMasterFn z a t / (t - z k) : ℝ) : ℂ) := by
    rw [intervalIntegral.integral_congr_Ioo_of_le hzab.le fun t ht ↦ ?_]
    · simpa only [Complex.ofRealCLM_apply] using
        Complex.ofRealCLM.intervalIntegral_comp_comm
          ((Real.continuous_arrangementMasterFn_div z ha k).intervalIntegrable _ _)
    · rw [hΦ t ht]
      push_cast
      rfl
  have hint_mul_div (c : ℝ) {k : Fin n} (hk₀ : k.val ≠ j.val) (hk₁ : k.val ≠ j.val + 1) :
      ∫ t in z j₀..z j₁, arrangementMasterFn z (fun m ↦ (a m : ℂ)) 1 1 t *
          ((t - c : ℝ) : ℂ) / ((t - z k : ℝ) : ℂ) =
        ((∫ t in z j₀..z j₁, Real.arrangementMasterFn z a t * (t - c) / (t - z k) : ℝ) : ℂ) := by
    have hint_real : IntervalIntegrable
        (fun t : ℝ ↦ Real.arrangementMasterFn z a t * (t - c) / (t - z k))
        volume (z j₀) (z j₁) := by
      have hcont_k : ContinuousOn (fun t : ℝ ↦ (t - c) / (t - z k)) (uIcc (z j₀) (z j₁)) := by
        rw [uIcc_of_le hzab.le]
        refine (continuous_id.sub continuous_const).continuousOn.div
          (continuous_id.sub continuous_const).continuousOn fun t ht ↦ sub_ne_zero.mpr ?_
        intro htk
        rcases lt_or_gt_of_ne (show k ≠ j₀ by simp [Fin.ext_iff, j₀, hk₀]) with hlt | hgt
        · linarith [hz hlt, ht.1]
        · have h1k : j₁ < k := Fin.lt_def.mpr <| by
            have hgt' : j₀.val < k.val := Fin.lt_def.mp hgt
            change j.val + 1 < k.val
            change j.val < k.val at hgt'
            omega
          linarith [hz h1k, ht.2]
      exact ((hcont_Φ.intervalIntegrable _ _).mul_continuousOn hcont_k).congr fun t _ ↦ by ring
    rw [intervalIntegral.integral_congr_Ioo_of_le hzab.le fun t ht ↦ ?_]
    · simpa only [Complex.ofRealCLM_apply] using
        Complex.ofRealCLM.intervalIntegral_comp_comm hint_real
    · rw [hΦ t ht]
      push_cast
      ring
  by_cases hr : r.val ≠ j.val ∧ r.val ≠ j.val + 1
  · rw [regArrangementBetaEntry_of_ne z _ 1 1 j hr.1 hr.2, arrangementBetaEntry_apply,
      Real.arrangementBetaEntry_apply]
    change (a r : ℂ) * _ = _
    rw [hint_div r, Complex.ofReal_mul]
  · have hibp (c : Fin n) (hc : c = j₀ ∨ c = j₁) :
        (∫ t in z j₀..z j₁, Real.arrangementMasterFn z a t) +
          ∑ k ∈ Finset.univ, a k * ∫ t in z j₀..z j₁,
            Real.arrangementMasterFn z a t * (t - z c) / (t - z k) = 0 := by
      let F : ℝ → ℝ := fun t ↦ (t - z c) * Real.arrangementMasterFn z a t
      let F' : ℝ → ℝ := fun t ↦ Real.arrangementMasterFn z a t +
        ∑ k : Fin n, a k * (Real.arrangementMasterFn z a t * (t - z c) / (t - z k))
      have hcont_F : ContinuousOn F (Icc (z j₀) (z j₁)) :=
        ((continuous_id.sub continuous_const).mul hcont_Φ).continuousOn
      have hderiv_F : ∀ t ∈ Ioo (z j₀) (z j₁), HasDerivAt F (F' t) t := by
        intro t ht
        have htz : ∀ k : Fin n, t ≠ z k := by
          intro k htk
          rcases le_or_gt k j₀ with hkj | hjk
          · linarith [hz.monotone hkj, ht.1]
          · have h1k : j₁ ≤ k := Fin.le_def.mpr (Nat.succ_le_of_lt (Fin.lt_def.mp hjk))
            linarith [hz.monotone h1k, ht.2]
        have hd := ((hasDerivAt_id t).sub (hasDerivAt_const t (z c))).mul
          (Real.hasDerivAt_arrangementMasterFn z ha t htz)
        refine hd.congr_deriv ?_
        dsimp only [F']
        simp only [sub_zero, one_mul, Pi.sub_apply, id_eq]
        rw [Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        ring
      have hint_sum : ∀ k ∈ Finset.univ, IntervalIntegrable
          (fun t : ℝ ↦ a k * (Real.arrangementMasterFn z a t * (t - z c) / (t - z k)))
          volume (z j₀) (z j₁) := fun k _ ↦ by
        have hcont_k : Continuous
            (fun t : ℝ ↦ a k * ((Real.arrangementMasterFn z a t / (t - z k)) * (t - z c))) :=
          continuous_const.mul ((Real.continuous_arrangementMasterFn_div z ha k).mul
            (continuous_id.sub continuous_const))
        exact (hcont_k.intervalIntegrable _ _).congr fun t _ ↦ by ring
      have hint_F' : IntervalIntegrable F' volume (z j₀) (z j₁) :=
        (hcont_Φ.intervalIntegrable _ _).add
          (intervalIntegrable_finset_sum_real Finset.univ hint_sum)
      have hftc :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hzab.le hcont_F hderiv_F hint_F'
      have hFb : F (z j₁) = 0 := by
        rcases hc with rfl | rfl
        · have hj₁_pos : 0 < a j₁ := by linarith [ha j₁]
          dsimp only [F]
          rw [Real.arrangementMasterFn_apply, Finset.prod_eq_zero (Finset.mem_univ j₁)]
          · ring
          · simp [Real.zero_rpow hj₁_pos.ne']
        · simp [F]
      have hFa : F (z j₀) = 0 := by
        rcases hc with rfl | rfl
        · simp [F]
        · have hj₀_pos : 0 < a j₀ := by linarith [ha j₀]
          dsimp only [F]
          rw [Real.arrangementMasterFn_apply, Finset.prod_eq_zero (Finset.mem_univ j₀)]
          · ring
          · simp [Real.zero_rpow hj₀_pos.ne']
      rw [hFb, hFa, sub_zero] at hftc
      dsimp only [F'] at hftc
      rw [intervalIntegral.integral_add (hcont_Φ.intervalIntegrable _ _)
        (intervalIntegrable_finset_sum_real Finset.univ hint_sum),
        intervalIntegral.integral_finsetSum hint_sum] at hftc
      rw [← hftc]
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      exact (intervalIntegral.integral_const_mul _ _).symm
    have hj₀₁_ne : j₀ ≠ j₁ := by simp [j₀, j₁, Fin.ext_iff]
    have hterm_self (c : Fin n) (hc : c = j₀ ∨ c = j₁) :
        ∫ t in z j₀..z j₁, Real.arrangementMasterFn z a t * (t - z c) / (t - z c) =
          ∫ t in z j₀..z j₁, Real.arrangementMasterFn z a t := by
      refine intervalIntegral.integral_congr_Ioo_of_le hzab.le fun t ht ↦ ?_
      have htc : t - z c ≠ 0 := by rcases hc with rfl | rfl <;> linarith [ht.1, ht.2]
      field_simp [htc]
    have hz_ne : z j₁ - z j₀ ≠ 0 := sub_ne_zero.mpr hzab.ne'
    by_cases hr₁ : r.val = j.val + 1
    · have hibp0 := hibp j₀ (Or.inl rfl)
      have hterm0 : ∫ t in z j₀..z j₁, Real.arrangementMasterFn z a t * (t - z j₀) / (t - z j₀) =
          ∫ t in z j₀..z j₁, Real.arrangementMasterFn z a t := hterm_self j₀ (Or.inl rfl)
      have hterm1 : ∫ t in z j₀..z j₁, Real.arrangementMasterFn z a t * (t - z j₀) / (t - z j₁) =
          (∫ t in z j₀..z j₁, Real.arrangementMasterFn z a t) +
            (z j₁ - z j₀) * ∫ t in z j₀..z j₁, Real.arrangementMasterFn z a t / (t - z j₁) := by
        have hint_div1 : IntervalIntegrable
            (fun t : ℝ ↦ (z j₁ - z j₀) * (Real.arrangementMasterFn z a t / (t - z j₁)))
            volume (z j₀) (z j₁) :=
          (Real.continuous_arrangementMasterFn_div z ha j₁).intervalIntegrable _ _ |>.const_mul _
        rw [← intervalIntegral.integral_const_mul,
          ← intervalIntegral.integral_add (hcont_Φ.intervalIntegrable _ _) hint_div1]
        refine intervalIntegral.integral_congr_Ioo_of_le hzab.le fun t ht ↦ ?_
        have htz1 : t - z j₁ ≠ 0 := sub_ne_zero.mpr ht.2.ne
        field_simp [htz1]
        ring
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀),
        ← Finset.add_sum_erase (Finset.univ.erase j₀) _
          (Finset.mem_erase.mpr ⟨hj₀₁_ne.symm, Finset.mem_univ j₁⟩),
        hterm0, hterm1] at hibp0
      have h_rel :
          (1 + a j₀ + a j₁) * (∫ t in z j₀..z j₁, Real.arrangementMasterFn z a t) +
            ∑ k ∈ (Finset.univ.erase j₀).erase j₁, a k * ∫ t in z j₀..z j₁,
              Real.arrangementMasterFn z a t * (t - z j₀) / (t - z k) =
          -((z j₁ - z j₀) *
            (a j₁ * ∫ t in z j₀..z j₁, Real.arrangementMasterFn z a t / (t - z j₁))) := by
        linarith
      conv_lhs => rw [regArrangementBetaEntry_of_eq_succ z _ 1 1 j hr₁]
      rw [Real.arrangementBetaEntry_apply]
      conv_rhs => rw [show r = j₁ from Fin.ext hr₁]
      dsimp only
      rw [hint_plain]
      have hsum_c :
          ∑ k ∈ (Finset.univ.erase j₀).erase j₁, (a k : ℂ) *
              ∫ t in z j₀..z j₁, arrangementMasterFn z (fun m ↦ (a m : ℂ)) 1 1 t *
                ((t - z j₀ : ℝ) : ℂ) / ((t - z k : ℝ) : ℂ) =
            ((∑ k ∈ (Finset.univ.erase j₀).erase j₁, a k * ∫ t in z j₀..z j₁,
              Real.arrangementMasterFn z a t * (t - z j₀) / (t - z k) : ℝ) : ℂ) := by
        rw [Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [Finset.mem_erase, Finset.mem_erase] at hk
        have hk₀ : k.val ≠ j.val := fun h ↦ hk.2.1 (Fin.ext h)
        have hk₁ : k.val ≠ j.val + 1 := fun h ↦ hk.1 (Fin.ext h)
        rw [hint_mul_div (z j₀) hk₀ hk₁, Complex.ofReal_mul]
      rw [hsum_c]
      change -(((z j₁ - z j₀ : ℝ) : ℂ)⁻¹) * _ = _
      rw [show -(((z j₁ - z j₀ : ℝ) : ℂ)⁻¹) *
            ((1 + (a j₀ : ℂ) + (a j₁ : ℂ)) *
              ((∫ t in z j₀..z j₁, Real.arrangementMasterFn z a t : ℝ) : ℂ) +
              ((∑ k ∈ (Finset.univ.erase j₀).erase j₁, a k * ∫ t in z j₀..z j₁,
                Real.arrangementMasterFn z a t * (t - z j₀) / (t - z k) : ℝ) : ℂ)) =
          ((-(z j₁ - z j₀)⁻¹ *
            ((1 + a j₀ + a j₁) * (∫ t in z j₀..z j₁, Real.arrangementMasterFn z a t) +
              ∑ k ∈ (Finset.univ.erase j₀).erase j₁, a k * ∫ t in z j₀..z j₁,
                Real.arrangementMasterFn z a t * (t - z j₀) / (t - z k)) : ℝ) : ℂ) by
        push_cast; ring, h_rel]
      congr 1
      field_simp [hz_ne]
      rfl
    · have hr₀ : r.val = j.val := by tauto
      have hibp1 := hibp j₁ (Or.inr rfl)
      have hterm1 : ∫ t in z j₀..z j₁, Real.arrangementMasterFn z a t * (t - z j₁) / (t - z j₁) =
          ∫ t in z j₀..z j₁, Real.arrangementMasterFn z a t := hterm_self j₁ (Or.inr rfl)
      have hterm0 : ∫ t in z j₀..z j₁, Real.arrangementMasterFn z a t * (t - z j₁) / (t - z j₀) =
          (∫ t in z j₀..z j₁, Real.arrangementMasterFn z a t) -
            (z j₁ - z j₀) * ∫ t in z j₀..z j₁, Real.arrangementMasterFn z a t / (t - z j₀) := by
        have hint_div0 : IntervalIntegrable
            (fun t : ℝ ↦ (z j₁ - z j₀) * (Real.arrangementMasterFn z a t / (t - z j₀)))
            volume (z j₀) (z j₁) :=
          (Real.continuous_arrangementMasterFn_div z ha j₀).intervalIntegrable _ _ |>.const_mul _
        rw [← intervalIntegral.integral_const_mul,
          ← intervalIntegral.integral_sub (hcont_Φ.intervalIntegrable _ _) hint_div0]
        refine intervalIntegral.integral_congr_Ioo_of_le hzab.le fun t ht ↦ ?_
        have htz0 : t - z j₀ ≠ 0 := sub_ne_zero.mpr ht.1.ne'
        field_simp [htz0]
        ring
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀),
        ← Finset.add_sum_erase (Finset.univ.erase j₀) _
          (Finset.mem_erase.mpr ⟨hj₀₁_ne.symm, Finset.mem_univ j₁⟩),
        hterm0, hterm1] at hibp1
      have h_rel :
          (1 + a j₀ + a j₁) * (∫ t in z j₀..z j₁, Real.arrangementMasterFn z a t) +
            ∑ k ∈ (Finset.univ.erase j₀).erase j₁, a k * ∫ t in z j₀..z j₁,
              Real.arrangementMasterFn z a t * (t - z j₁) / (t - z k) =
          (z j₁ - z j₀) *
            (a j₀ * ∫ t in z j₀..z j₁, Real.arrangementMasterFn z a t / (t - z j₀)) := by
        linarith
      conv_lhs => rw [regArrangementBetaEntry_of_eq z _ 1 1 j hr₀]
      rw [Real.arrangementBetaEntry_apply]
      conv_rhs => rw [show r = j₀ from Fin.ext hr₀]
      dsimp only
      rw [hint_plain]
      have hsum_c :
          ∑ k ∈ (Finset.univ.erase j₀).erase j₁, (a k : ℂ) *
              ∫ t in z j₀..z j₁, arrangementMasterFn z (fun m ↦ (a m : ℂ)) 1 1 t *
                ((t - z j₁ : ℝ) : ℂ) / ((t - z k : ℝ) : ℂ) =
            ((∑ k ∈ (Finset.univ.erase j₀).erase j₁, a k * ∫ t in z j₀..z j₁,
              Real.arrangementMasterFn z a t * (t - z j₁) / (t - z k) : ℝ) : ℂ) := by
        rw [Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [Finset.mem_erase, Finset.mem_erase] at hk
        have hk₀ : k.val ≠ j.val := fun h ↦ hk.2.1 (Fin.ext h)
        have hk₁ : k.val ≠ j.val + 1 := fun h ↦ hk.1 (Fin.ext h)
        rw [hint_mul_div (z j₁) hk₀ hk₁, Complex.ofReal_mul]
      rw [hsum_c]
      rw [show (((z j₁ - z j₀ : ℝ) : ℂ)⁻¹) *
            ((1 + (a j₀ : ℂ) + (a j₁ : ℂ)) *
              ((∫ t in z j₀..z j₁, Real.arrangementMasterFn z a t : ℝ) : ℂ) +
              ((∑ k ∈ (Finset.univ.erase j₀).erase j₁, a k * ∫ t in z j₀..z j₁,
                Real.arrangementMasterFn z a t * (t - z j₁) / (t - z k) : ℝ) : ℂ)) =
          (((z j₁ - z j₀)⁻¹ *
            ((1 + a j₀ + a j₁) * (∫ t in z j₀..z j₁, Real.arrangementMasterFn z a t) +
              ∑ k ∈ (Finset.univ.erase j₀).erase j₁, a k * ∫ t in z j₀..z j₁,
                Real.arrangementMasterFn z a t * (t - z j₁) / (t - z k)) : ℝ) : ℂ) by
        push_cast; ring, h_rel]
      congr 1
      field_simp [hz_ne]
      rfl

/-- Compatibility between `Complex.rayPowerBranch` with unit branch factors and
`Real.arrangementPairProd`. -/
theorem arrangementPairProd_ofReal_eq {n : ℕ} {z : Fin n → ℝ} (hz : StrictMono z)
    (a : Fin n → ℝ) :
    (∏ j : Fin n, ∏ l ∈ Finset.univ.erase j,
        rayPowerBranch (a l : ℂ) 1 1 (z j - z l)) =
      (Real.arrangementPairProd z a : ℂ) := by
  rw [Real.arrangementPairProd_def, Complex.ofReal_prod]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [Complex.ofReal_prod]
  refine Finset.prod_congr rfl fun l hl ↦ ?_
  have hne : z j - z l ≠ 0 := sub_ne_zero.mpr (hz.injective.ne (Finset.ne_of_mem_erase hl).symm)
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · rw [rayPowerBranch_of_neg hneg, one_mul, abs_of_neg hneg]
    exact (Complex.ofReal_cpow (neg_pos.mpr hneg).le _).symm
  · rw [rayPowerBranch_of_pos hpos, one_mul, abs_of_pos hpos]
    exact (Complex.ofReal_cpow hpos.le _).symm

end Complex

namespace Real

/-- **Real Stokes row-sum identity**: for strictly increasing $z_0 < \dots < z_{n-1}$ and
exponents $a_k > 1$, the sum of the real chamber Beta entries across all $n$ indices vanishes:
$\sum_{r=0}^{n-1} B^{\mathbb{R}}_{j, r} = 0$. -/
theorem sum_arrangementBetaEntry_eq_zero {n : ℕ} {z : Fin n → ℝ} (hz : StrictMono z)
    {a : Fin n → ℝ} (ha : ∀ k, 1 < a k) (j : Fin (n - 1)) :
    ∑ r : Fin n, arrangementBetaEntry z a j r = 0 := by
  have hα : ∀ k : Fin n, -1 < ((a k : ℂ)).re := fun k ↦ by
    simp only [Complex.ofReal_re]
    linarith [ha k]
  have hsum := Complex.sum_regArrangementBetaEntry_eq_zero hz hα 1 1 j
  have hcast : (∑ r : Fin n, (arrangementBetaEntry z a j r : ℂ)) = 0 := by
    refine Eq.trans ?_ hsum
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    exact (Complex.regArrangementBetaEntry_ofReal_eq hz ha j r).symm
  rw [← Complex.ofReal_sum] at hcast
  exact Complex.ofReal_injective hcast

end Real
end
