module

public import PaperLib.Dynamics.HyperbolicMarkovCoding.BranchEntropy
public import PaperLib.Dynamics.HyperbolicMarkovCoding.SinaiReduction

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Transfer Operator Bounds and Birkhoff Inequalities for Markov Shifts

Elementary real inequalities for Birkhoff cone contraction together with continuity,
monotonicity, matrix comparison, and one-step Hölder norm bounds for the branch transfer
operator `Dynamics.sftBranchTransferOp`.

## Main declarations
- `Dynamics.birkhoff_ratio_bound`, `Dynamics.birkhoff_log_contraction`: scalar Birkhoff
  projective contraction estimates.
- `Dynamics.continuous_sftBranchTransferOp`: continuity preservation for `sftBranchTransferOp`.
- `Dynamics.sftBranchTransferOp_iterate_vecMul_bounds`: two-sided transition-matrix iterate
  comparison for `sftBranchTransferOp`.
- `Dynamics.isOneSidedHolder_sftBranchTransferOp`: one-step Hölder norm boundedness of
  `sftBranchTransferOp` with exponential Hölder weight.
-/

@[expose] public section

open Filter Finset Set Topology
open scoped Matrix

namespace Dynamics

/-! ### Elementary Real and Birkhoff Contraction Inequalities -/

lemma exp_sub_one_le_mul_exp (t : ℝ) : Real.exp t - 1 ≤ t * Real.exp t := by
  have h1 : 1 - t ≤ Real.exp (-t) := by linarith [Real.add_one_le_exp (-t)]
  have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos t).le
  rw [Real.exp_neg, inv_mul_cancel₀ (Real.exp_pos t).ne', sub_mul, one_mul] at h2
  linarith

lemma abs_exp_sub_exp_le {B u v : ℝ} (hu : |u| ≤ B) (hv : |v| ≤ B) :
    |Real.exp u - Real.exp v| ≤ Real.exp B * |u - v| := by
  have hstep : ∀ {x y : ℝ}, y ≤ x → x ≤ B → Real.exp x - Real.exp y ≤ Real.exp B * (x - y) := by
    intro x y hyx hxB
    have h1 : Real.exp (x - y) - 1 ≤ (x - y) * Real.exp (x - y) :=
      exp_sub_one_le_mul_exp (x - y)
    have h2 : Real.exp x - Real.exp y = Real.exp y * (Real.exp (x - y) - 1) := by
      rw [mul_sub, mul_one, ← Real.exp_add, add_sub_cancel]
    have h3 : Real.exp y * ((x - y) * Real.exp (x - y)) = Real.exp x * (x - y) := by
      rw [← mul_assoc, mul_comm (Real.exp y), mul_assoc, ← Real.exp_add, add_sub_cancel, mul_comm]
    calc Real.exp x - Real.exp y
        = Real.exp y * (Real.exp (x - y) - 1) := h2
      _ ≤ Real.exp y * ((x - y) * Real.exp (x - y)) :=
          mul_le_mul_of_nonneg_left h1 (Real.exp_pos y).le
      _ = Real.exp x * (x - y) := h3
      _ ≤ Real.exp B * (x - y) :=
          mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hxB) (sub_nonneg.mpr hyx)
  rcases le_total v u with hvu | huv
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr hvu)),
      abs_of_nonneg (sub_nonneg.mpr hvu)]
    exact hstep hvu ((le_abs_self u).trans hu)
  · rw [abs_sub_comm, abs_sub_comm u v,
      abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr huv)),
      abs_of_nonneg (sub_nonneg.mpr huv)]
    exact hstep huv ((le_abs_self v).trans hv)

lemma birkhoff_ratio_bound {r M p : ℝ} (hr : 1 < r) (hM : 1 ≤ M) (hp : 0 < p) :
    ((r + p) / (1 + p)) / ((r + M * p) / (1 + M * p)) ≤
      ((Real.sqrt (r * M) + 1) / (Real.sqrt M + Real.sqrt r)) ^ 2 := by
  have hr0 : 0 < r := zero_lt_one.trans hr
  have hM0 : 0 < M := zero_lt_one.trans_le hM
  have h1p : 0 < 1 + p := by linarith
  have h1Mp : 0 < 1 + M * p := by nlinarith
  have hrMp : 0 < r + M * p := by nlinarith
  have hsM : 0 < Real.sqrt M := Real.sqrt_pos.mpr hM0
  have hsr : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr0
  have hsum : 0 < Real.sqrt M + Real.sqrt r := add_pos hsM hsr
  have hden_ge : (Real.sqrt M + Real.sqrt r) ^ 2 * p ≤ r + (M + r) * p + M * p ^ 2 := by
    have hsq : 0 ≤ (Real.sqrt r - Real.sqrt M * p) ^ 2 := sq_nonneg _
    have hsr2 : Real.sqrt r ^ 2 = r := Real.sq_sqrt hr0.le
    have hsM2 : Real.sqrt M ^ 2 = M := Real.sq_sqrt hM0.le
    nlinarith
  have hnum_nn : 0 ≤ (r - 1) * (M - 1) * p :=
    mul_nonneg (mul_nonneg (by linarith) (by linarith)) hp.le
  have hden_pos : 0 < (Real.sqrt M + Real.sqrt r) ^ 2 * p := mul_pos (sq_pos_of_pos hsum) hp
  have hfrac : (r - 1) * (M - 1) * p / (r + (M + r) * p + M * p ^ 2) ≤
      (r - 1) * (M - 1) * p / ((Real.sqrt M + Real.sqrt r) ^ 2 * p) :=
    div_le_div_of_nonneg_left hnum_nn hden_pos hden_ge
  have hlhs : ((r + p) / (1 + p)) / ((r + M * p) / (1 + M * p)) =
      1 + (r - 1) * (M - 1) * p / (r + (M + r) * p + M * p ^ 2) := by
    have hprod : (r + M * p) * (1 + p) = r + (M + r) * p + M * p ^ 2 := by ring
    rw [div_div_div_comm, ← hprod]
    field_simp [h1p.ne', hrMp.ne']
    ring
  have hrhs : 1 + (r - 1) * (M - 1) * p / ((Real.sqrt M + Real.sqrt r) ^ 2 * p) =
      ((Real.sqrt (r * M) + 1) / (Real.sqrt M + Real.sqrt r)) ^ 2 := by
    rw [mul_div_mul_right _ _ hp.ne', div_pow, one_add_div (sq_pos_of_pos hsum).ne']
    congr 1
    rw [Real.sqrt_mul hr0.le M]
    have hsr2 : Real.sqrt r ^ 2 = r := Real.sq_sqrt hr0.le
    have hsM2 : Real.sqrt M ^ 2 = M := Real.sq_sqrt hM0.le
    nlinarith
  linarith

lemma birkhoff_log_contraction {Δ u : ℝ} (hΔ : 0 ≤ Δ) (hu : 0 ≤ u) :
    2 * Real.log ((Real.exp ((u + Δ) / 2) + 1) / (Real.exp (Δ / 2) + Real.exp (u / 2))) ≤
      ((Real.exp (Δ / 2) - 1) / (Real.exp (Δ / 2) + 1)) * u := by
  let d : ℝ := Δ / 4
  let s : ℝ := u / 2
  have hd : 0 ≤ d := by positivity
  have hs : 0 ≤ s := by positivity
  have h2d : 2 * d = Δ / 2 := by dsimp [d]; ring
  have hlam_eq : (Real.exp (Δ / 2) - 1) / (Real.exp (Δ / 2) + 1) =
      (Real.exp (2 * d) - 1) / (Real.exp (2 * d) + 1) := by rw [h2d]
  let g : ℝ → ℝ := fun t ↦
    Real.log (Real.exp (t + 2 * d) + 1) - Real.log (Real.exp (2 * d) + Real.exp t)
  have hg0 : g 0 = 0 := by
    dsimp [g]; rw [zero_add, Real.exp_zero, add_comm (Real.exp (2 * d)) 1, sub_self]
  have hgs : g s =
      Real.log ((Real.exp ((u + Δ) / 2) + 1) / (Real.exp (Δ / 2) + Real.exp (u / 2))) := by
    dsimp [g]
    rw [← Real.log_div (by positivity) (by positivity)]
    congr 1; rw [h2d]; congr 1; dsimp [s]; ring_nf
  suffices hbound : g s ≤ ((Real.exp (2 * d) - 1) / (Real.exp (2 * d) + 1)) * s by
    rw [← hgs, hlam_eq]; dsimp [s] at hbound; linarith
  rcases eq_or_lt_of_le hs with hs0 | hs_pos
  · rw [← hs0, hg0, mul_zero]
  have hderiv : ∀ t ∈ Icc (0 : ℝ) s,
      HasDerivAt g (Real.exp (t + 2 * d) / (Real.exp (t + 2 * d) + 1) -
        Real.exp t / (Real.exp (2 * d) + Real.exp t)) t := fun t _ ↦ by
    have h1 : HasDerivAt (fun x ↦ Real.exp (x + 2 * d) + 1) (Real.exp (t + 2 * d)) t := by
      simpa using ((hasDerivAt_id t).add_const (2 * d)).exp.add_const (1 : ℝ)
    have h2 : HasDerivAt (fun x ↦ Real.exp (2 * d) + Real.exp x) (Real.exp t) t := by
      simpa using (Real.hasDerivAt_exp t).const_add (Real.exp (2 * d))
    exact (h1.log (by positivity)).sub (h2.log (by positivity))
  have hcont : ContinuousOn g (Icc 0 s) := fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt
  obtain ⟨c, _, hslope⟩ := exists_hasDerivAt_eq_slope g _ hs_pos hcont fun t ht ↦
    hderiv t (Ioo_subset_Icc_self ht)
  rw [hg0, sub_zero, sub_zero, eq_div_iff hs_pos.ne'] at hslope
  rw [← hslope]
  refine mul_le_mul_of_nonneg_right ?_ hs_pos.le
  have hexp_pos : 0 < Real.exp c := Real.exp_pos c
  have he2d_pos : 0 < Real.exp (2 * d) := Real.exp_pos (2 * d)
  have hec2d : Real.exp (c + 2 * d) = Real.exp c * Real.exp (2 * d) := Real.exp_add c (2 * d)
  have hdiff_eq : Real.exp (c + 2 * d) / (Real.exp (c + 2 * d) + 1) -
      Real.exp c / (Real.exp (2 * d) + Real.exp c) =
      Real.exp c * (Real.exp (2 * d) ^ 2 - 1) /
        ((Real.exp (c + 2 * d) + 1) * (Real.exp (2 * d) + Real.exp c)) := by
    rw [hec2d]; field_simp [show Real.exp c * Real.exp (2 * d) + 1 ≠ 0 by positivity,
      show Real.exp (2 * d) + Real.exp c ≠ 0 by positivity]; ring
  rw [hdiff_eq]
  have hden_ge : Real.exp c * (Real.exp (2 * d) + 1) ^ 2 ≤
      (Real.exp (c + 2 * d) + 1) * (Real.exp (2 * d) + Real.exp c) := by
    rw [hec2d]
    have hsq : 0 ≤ (Real.exp c - 1) ^ 2 := sq_nonneg _
    nlinarith
  have hnum_nn : 0 ≤ Real.exp c * (Real.exp (2 * d) ^ 2 - 1) := by
    have h1 : (1 : ℝ) ≤ Real.exp (2 * d) := Real.one_le_exp (by linarith)
    exact mul_nonneg hexp_pos.le (by nlinarith)
  calc Real.exp c * (Real.exp (2 * d) ^ 2 - 1) /
        ((Real.exp (c + 2 * d) + 1) * (Real.exp (2 * d) + Real.exp c))
      ≤ Real.exp c * (Real.exp (2 * d) ^ 2 - 1) /
          (Real.exp c * (Real.exp (2 * d) + 1) ^ 2) :=
        div_le_div_of_nonneg_left hnum_nn (by positivity) hden_ge
    _ = (Real.exp (2 * d) - 1) / (Real.exp (2 * d) + 1) := by
        have hpos : Real.exp (2 * d) + 1 ≠ 0 := by positivity
        field_simp [hexp_pos.ne', hpos]; ring

lemma birkhoff_factor_mem_Ioo {D : ℝ} (hD : 0 < D) :
    (Real.exp (D / 2) - 1) / (Real.exp (D / 2) + 1) ∈ Set.Ioo (0 : ℝ) 1 := by
  have h1 : 1 < Real.exp (D / 2) := Real.one_lt_exp_iff.mpr (by linarith)
  exact ⟨div_pos (by linarith) (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩

/-! ### Clopen Cylinders, Hölder Bounds, and Branch Transfer Operator -/

section TopologyAndOperator

variable {ι : Type*}

lemma isOneSidedHolder_of_bounds {T : ι → ι → Prop} {ρ : ℝ} (hρ0 : 0 < ρ)
    {f : OneSidedMarkovSpace T → ℝ} {S H : ℝ} (hS0 : 0 ≤ S) (hH0 : 0 ≤ H)
    (hS : ∀ x, |f x| ≤ S)
    (hH : ∀ n : ℕ, ∀ x y : OneSidedMarkovSpace T,
      OneSidedAgreesUpTo n x y → |f x - f y| ≤ H * ρ ^ n) :
    IsOneSidedHolder ρ f ∧ oneSidedSupNorm f ≤ S ∧ oneSidedHolderSeminorm ρ f ≤ H ∧
      oneSidedHolderNorm ρ f ≤ S + H := by
  have hsup_le : oneSidedSupNorm f ≤ S := Real.sSup_le (by rintro _ ⟨x, rfl⟩; exact hS x) hS0
  have hvar_div : ∀ n : ℕ, oneSidedVar n f / ρ ^ n ≤ H := fun n ↦
    (div_le_iff₀ (pow_pos hρ0 n)).mpr <|
      Real.sSup_le (by rintro _ ⟨x, y, hxy, rfl⟩; exact hH n x y hxy)
        (mul_nonneg hH0 (pow_nonneg hρ0.le n))
  have hsemi_le : oneSidedHolderSeminorm ρ f ≤ H :=
    Real.sSup_le (by rintro _ ⟨n, rfl⟩; exact hvar_div n) hH0
  refine ⟨⟨hρ0, ⟨S, by rintro _ ⟨x, rfl⟩; exact hS x⟩, ⟨H, by rintro _ ⟨n, rfl⟩; exact hvar_div n⟩⟩,
    hsup_le, hsemi_le, ?_⟩
  rw [oneSidedHolderNorm_def]
  exact add_le_add hsup_le hsemi_le

lemma isClopen_oneSidedCylinder [TopologicalSpace ι] [DiscreteTopology ι]
    (T : ι → ι → Prop) {n : ℕ} (w : Fin n → ι) : IsClopen (oneSidedCylinder T w) := by
  rw [show oneSidedCylinder T w =
      ⋂ j : Fin n, (fun x : OneSidedMarkovSpace T ↦ x.val j.val) ⁻¹' {w j} by ext x; simp]
  exact isClopen_iInter_of_finite fun j ↦
    (isClopen_discrete {w j}).preimage ((continuous_apply j.val).comp continuous_subtypeVal)

lemma isClopen_twoSidedSymmCylinder [TopologicalSpace ι] [DiscreteTopology ι]
    (T : ι → ι → Prop) (N : ℕ) (w : Fin (2 * N + 1) → ι) :
    IsClopen (twoSidedSymmCylinder T N w) := by
  rw [show twoSidedSymmCylinder T N w =
      ⋂ j : Fin (2 * N + 1),
        (fun ω : TwoSidedMarkovSpace T ↦ ω.val (-(N : ℤ) + (j.val : ℤ))) ⁻¹' {w j} by ext ω; simp]
  exact isClopen_iInter_of_finite fun j ↦
    (isClopen_discrete {w j}).preimage
      ((continuous_apply (-(N : ℤ) + (j.val : ℤ))).comp continuous_subtypeVal)

lemma isClopen_oneSidedBranchDomain [TopologicalSpace ι] [DiscreteTopology ι]
    (T : ι → ι → Prop) (a : ι) : IsClopen (oneSidedBranchDomain T a) := by
  rw [show oneSidedBranchDomain T a =
      (fun x : OneSidedMarkovSpace T ↦ x.val 0) ⁻¹' {b : ι | T a b} by ext x; rfl]
  exact (isClopen_discrete _).preimage ((continuous_apply 0).comp continuous_subtypeVal)

lemma continuous_oneSidedInverseBranch [TopologicalSpace ι] [DiscreteTopology ι]
    (T : ι → ι → Prop) (a : ι) : Continuous (oneSidedInverseBranch T a) := by
  classical
  refine continuous_induced_rng.mpr (continuous_pi fun n ↦ ?_)
  have hcl := isClopen_oneSidedBranchDomain T a
  have hfr : frontier {x : OneSidedMarkovSpace T | x ∈ oneSidedBranchDomain T a} = ∅ :=
    hcl.frontier_eq
  have hite {f : OneSidedMarkovSpace T → ι} (hf : Continuous f)
      (h : ∀ x ∈ oneSidedBranchDomain T a, (oneSidedInverseBranch T a x).val n = f x) :
      Continuous fun x : OneSidedMarkovSpace T ↦ (oneSidedInverseBranch T a x).val n := by
    rw [show (fun x ↦ (oneSidedInverseBranch T a x).val n) = fun x ↦
        if x ∈ oneSidedBranchDomain T a then f x else x.val n from funext fun x ↦ by
      by_cases hx : x ∈ oneSidedBranchDomain T a
      · rw [ite_eq_left hx, h x hx]
      · rw [ite_eq_right hx, oneSidedInverseBranch_of_notMem hx]]
    refine continuous_if (fun x hx ↦ ?_) hf.continuousOn
      ((continuous_apply n).comp continuous_subtypeVal).continuousOn
    rw [hfr] at hx
    exact False.elim hx
  cases n with
  | zero =>
    exact hite continuous_const fun _ hx ↦ by
      rw [oneSidedInverseBranch_of_mem hx, oneSidedMarkovCons_val_zero]
  | succ k =>
    exact hite ((continuous_apply k).comp continuous_subtypeVal) fun _ hx ↦ by
      rw [oneSidedInverseBranch_of_mem hx, oneSidedMarkovCons_val_succ]; rfl

lemma continuous_branchWeight [TopologicalSpace ι] [DiscreteTopology ι]
    {T : ι → ι → Prop} {g : OneSidedMarkovSpace T → ℝ} (hg : Continuous g) (a : ι) :
    Continuous (branchWeight T g a) := by
  classical
  have hcl := isClopen_oneSidedBranchDomain T a
  have hfr : frontier {x : OneSidedMarkovSpace T | x ∈ oneSidedBranchDomain T a} = ∅ :=
    hcl.frontier_eq
  rw [show branchWeight T g a = fun x ↦
      if x ∈ oneSidedBranchDomain T a then g (oneSidedInverseBranch T a x) else 0 from
    funext fun x ↦ by
      by_cases hx : x ∈ oneSidedBranchDomain T a
      · rw [ite_eq_left hx, branchWeight_of_mem hx]
      · rw [ite_eq_right hx, branchWeight_of_notMem hx]]
  refine continuous_if (fun x hx ↦ ?_)
    (hg.comp (continuous_oneSidedInverseBranch T a)).continuousOn continuousOn_const
  rw [hfr] at hx
  exact False.elim hx

lemma continuous_sftBranchTransferOp [Fintype ι] [TopologicalSpace ι] [DiscreteTopology ι]
    {T : ι → ι → Prop} {g φ : OneSidedMarkovSpace T → ℝ} (hg : Continuous g) (hφ : Continuous φ) :
    Continuous (sftBranchTransferOp T g φ) := by
  classical
  rw [show sftBranchTransferOp T g φ =
      fun x ↦ ∑ a : ι, branchWeight T g a x * φ (oneSidedInverseBranch T a x) from
    funext fun x ↦ sftBranchTransferOp_def T g φ x]
  suffices ∀ s : Finset ι,
      Continuous fun x ↦ ∑ a ∈ s, branchWeight T g a x * φ (oneSidedInverseBranch T a x) from
    this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact Continuous.add
      (Continuous.mul (continuous_branchWeight hg a)
        (hφ.comp (continuous_oneSidedInverseBranch T a))) ih

lemma continuous_indicator_of_isClopen {X : Type*} [TopologicalSpace X] {s : Set X}
    (hs : IsClopen s) : Continuous (s.indicator (fun _ : X ↦ (1 : ℝ))) := by
  classical
  rw [show s.indicator (fun _ : X ↦ (1 : ℝ)) = fun x ↦ if x ∈ s then (1 : ℝ) else 0 from
    funext fun x ↦ by by_cases hx : x ∈ s <;> simp [hx]]
  refine continuous_if (fun x hx ↦ ?_) continuousOn_const continuousOn_const
  simp [hs.frontier_eq] at hx

lemma sftBranchTransferOp_add [Fintype ι] (T : ι → ι → Prop)
    (g φ₁ φ₂ : OneSidedMarkovSpace T → ℝ) (x : OneSidedMarkovSpace T) :
    sftBranchTransferOp T g (φ₁ + φ₂) x =
      sftBranchTransferOp T g φ₁ x + sftBranchTransferOp T g φ₂ x := by
  simp only [sftBranchTransferOp_def, Pi.add_apply, mul_add, Finset.sum_add_distrib]

lemma sftBranchTransferOp_smul [Fintype ι] (T : ι → ι → Prop)
    (g : OneSidedMarkovSpace T → ℝ) (c : ℝ) (φ : OneSidedMarkovSpace T → ℝ)
    (x : OneSidedMarkovSpace T) :
    sftBranchTransferOp T g (c • φ) x = c * sftBranchTransferOp T g φ x := by
  simp only [sftBranchTransferOp_def, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

lemma sftBranchTransferOp_sub [Fintype ι] (T : ι → ι → Prop)
    (g φ₁ φ₂ : OneSidedMarkovSpace T → ℝ) (x : OneSidedMarkovSpace T) :
    sftBranchTransferOp T g (φ₁ - φ₂) x =
      sftBranchTransferOp T g φ₁ x - sftBranchTransferOp T g φ₂ x := by
  simp only [sftBranchTransferOp_def, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

lemma sftBranchTransferOp_zero [Fintype ι] (T : ι → ι → Prop)
    (g : OneSidedMarkovSpace T → ℝ) (x : OneSidedMarkovSpace T) :
    sftBranchTransferOp T g 0 x = 0 := by
  simp [sftBranchTransferOp_def]

lemma sftBranchTransferOp_mono [Fintype ι] {T : ι → ι → Prop}
    {g φ₁ φ₂ : OneSidedMarkovSpace T → ℝ} (hg : ∀ y, 0 ≤ g y) (h : ∀ y, φ₁ y ≤ φ₂ y)
    (x : OneSidedMarkovSpace T) :
    sftBranchTransferOp T g φ₁ x ≤ sftBranchTransferOp T g φ₂ x := by
  simp only [sftBranchTransferOp_def]
  exact Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left (h _) (branchWeight_nonneg hg a x)

lemma sftBranchTransferOp_nonneg [Fintype ι] {T : ι → ι → Prop}
    {g φ : OneSidedMarkovSpace T → ℝ} (hg : ∀ y, 0 ≤ g y) (h : ∀ y, 0 ≤ φ y)
    (x : OneSidedMarkovSpace T) : 0 ≤ sftBranchTransferOp T g φ x :=
  (sftBranchTransferOp_zero T g x).symm ▸ sftBranchTransferOp_mono hg h x

lemma sftBranchTransferOp_iterate_add [Fintype ι] (T : ι → ι → Prop)
    (g φ₁ φ₂ : OneSidedMarkovSpace T → ℝ) (n : ℕ) (x : OneSidedMarkovSpace T) :
    (sftBranchTransferOp T g)^[n] (φ₁ + φ₂) x =
      (sftBranchTransferOp T g)^[n] φ₁ x + (sftBranchTransferOp T g)^[n] φ₂ x := by
  induction n generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply',
      show (sftBranchTransferOp T g)^[k] (φ₁ + φ₂) =
        (sftBranchTransferOp T g)^[k] φ₁ + (sftBranchTransferOp T g)^[k] φ₂ from funext ih,
      sftBranchTransferOp_add]

lemma sftBranchTransferOp_iterate_smul [Fintype ι] (T : ι → ι → Prop)
    (g : OneSidedMarkovSpace T → ℝ) (c : ℝ) (φ : OneSidedMarkovSpace T → ℝ) (n : ℕ)
    (x : OneSidedMarkovSpace T) :
    (sftBranchTransferOp T g)^[n] (c • φ) x = c * (sftBranchTransferOp T g)^[n] φ x := by
  induction n generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      show (sftBranchTransferOp T g)^[k] (c • φ) =
        c • (sftBranchTransferOp T g)^[k] φ from funext ih,
      sftBranchTransferOp_smul]

lemma sftBranchTransferOp_iterate_sub [Fintype ι] (T : ι → ι → Prop)
    (g φ₁ φ₂ : OneSidedMarkovSpace T → ℝ) (n : ℕ) (x : OneSidedMarkovSpace T) :
    (sftBranchTransferOp T g)^[n] (φ₁ - φ₂) x =
      (sftBranchTransferOp T g)^[n] φ₁ x - (sftBranchTransferOp T g)^[n] φ₂ x := by
  induction n generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply',
      show (sftBranchTransferOp T g)^[k] (φ₁ - φ₂) =
        (sftBranchTransferOp T g)^[k] φ₁ - (sftBranchTransferOp T g)^[k] φ₂ from funext ih,
      sftBranchTransferOp_sub]

lemma sftBranchTransferOp_iterate_zero [Fintype ι] (T : ι → ι → Prop)
    (g : OneSidedMarkovSpace T → ℝ) (n : ℕ) (x : OneSidedMarkovSpace T) :
    (sftBranchTransferOp T g)^[n] 0 x = 0 := by
  induction n generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply',
      show (sftBranchTransferOp T g)^[k] 0 = 0 from funext ih, sftBranchTransferOp_zero]

lemma sftBranchTransferOp_iterate_mono [Fintype ι] {T : ι → ι → Prop}
    {g φ₁ φ₂ : OneSidedMarkovSpace T → ℝ} (hg : ∀ y, 0 ≤ g y) (h : ∀ y, φ₁ y ≤ φ₂ y)
    (n : ℕ) (x : OneSidedMarkovSpace T) :
    (sftBranchTransferOp T g)^[n] φ₁ x ≤ (sftBranchTransferOp T g)^[n] φ₂ x := by
  induction n generalizing x with
  | zero => exact h x
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact sftBranchTransferOp_mono hg ih x

lemma oneSidedAgreesUpTo_oneSidedInverseBranch {T : ι → ι → Prop} {n : ℕ} (hn : 1 ≤ n)
    {x y : OneSidedMarkovSpace T} (hxy : OneSidedAgreesUpTo n x y) {a : ι}
    (hx : x ∈ oneSidedBranchDomain T a) :
    y ∈ oneSidedBranchDomain T a ∧
      OneSidedAgreesUpTo (n + 1) (oneSidedInverseBranch T a x) (oneSidedInverseBranch T a y) := by
  have h0 : x.val 0 = y.val 0 := hxy 0 (by omega)
  have hy : y ∈ oneSidedBranchDomain T a := by
    rw [mem_oneSidedBranchDomain_iff, ← h0]; exact mem_oneSidedBranchDomain_iff.mp hx
  refine ⟨hy, fun k hk ↦ ?_⟩
  rw [oneSidedInverseBranch_of_mem hx, oneSidedInverseBranch_of_mem hy]
  cases k with
  | zero => simp
  | succ j => simp [hxy j (by omega)]

lemma exists_oneSided_val_zero [Finite ι] {T : ι → ι → Prop}
    (hirr : (Matrix.transitionMatrix ℝ T).IsIrreducible) (b : ι) :
    ∃ z : OneSidedMarkovSpace T, z.val 0 = b := by
  let _ : TopologicalSpace ι := ⊥
  obtain ⟨_, ω, _, _, hω⟩ := exists_isPeriodicPt_mem_markovWordCylinder_of_isIrreducible hirr 0
    (isMarkovWord_zero T (fun _ : Fin 1 ↦ b))
  refine ⟨twoSidedToOneSided T ω, ?_⟩
  simpa using hω 0

private lemma vecMul_transitionMatrix_nonneg [Fintype ι] (T : ι → ι → Prop) {u : ι → ℝ}
    (hu : ∀ b, 0 ≤ u b) (b : ι) : 0 ≤ (u ᵥ* Matrix.transitionMatrix ℝ T) b :=
  Finset.sum_nonneg fun a _ ↦ mul_nonneg (hu a) (Matrix.transitionMatrix_nonneg ℝ T a b)

lemma sftBranchTransferOp_iterate_vecMul_bounds [Fintype ι] [DecidableEq ι] {T : ι → ι → Prop}
    {ψ f : OneSidedMarkovSpace T → ℝ} {B : ℝ} (hB : ∀ y, |ψ y| ≤ B)
    {vlo vhi : ι → ℝ} (hvlo : ∀ b, 0 ≤ vlo b) (hvhi : ∀ b, 0 ≤ vhi b)
    (hlo : ∀ y, vlo (y.val 0) ≤ f y) (hhi : ∀ y, f y ≤ vhi (y.val 0)) (k : ℕ)
    (x : OneSidedMarkovSpace T) :
    Real.exp (-(k : ℝ) * B) * (vlo ᵥ* Matrix.transitionMatrix ℝ T ^ k) (x.val 0) ≤
        (sftBranchTransferOp T (fun y ↦ Real.exp (ψ y)))^[k] f x ∧
      (sftBranchTransferOp T (fun y ↦ Real.exp (ψ y)))^[k] f x ≤
        Real.exp ((k : ℝ) * B) * (vhi ᵥ* Matrix.transitionMatrix ℝ T ^ k) (x.val 0) := by
  classical
  let M := Matrix.transitionMatrix ℝ T
  let L := sftBranchTransferOp T (fun y ↦ Real.exp (ψ y))
  have hstep_lo : ∀ (g : OneSidedMarkovSpace T → ℝ) (u : ι → ℝ),
      (∀ b, 0 ≤ u b) → (∀ y, u (y.val 0) ≤ g y) → ∀ z,
        Real.exp (-B) * (u ᵥ* M) (z.val 0) ≤ L g z := fun g u hu hgu z ↦ by
    rw [show (u ᵥ* M) (z.val 0) = ∑ a : ι, u a * Matrix.transitionMatrix ℝ T a (z.val 0) from rfl,
      Finset.mul_sum]
    simp only [L, sftBranchTransferOp_def]
    refine Finset.sum_le_sum fun a _ ↦ ?_
    by_cases hz : z ∈ oneSidedBranchDomain T a
    · rw [branchWeight_of_mem hz,
        Matrix.transitionMatrix_apply_of ℝ (mem_oneSidedBranchDomain_iff.mp hz), mul_one]
      have hψlo : Real.exp (-B) ≤ Real.exp (ψ (oneSidedInverseBranch T a z)) :=
        Real.exp_le_exp.mpr (neg_le_of_abs_le (hB _))
      have hglo : u a ≤ g (oneSidedInverseBranch T a z) := by
        have h0 : (oneSidedInverseBranch T a z).val 0 = a := by
          rw [oneSidedInverseBranch_of_mem hz, oneSidedMarkovCons_val_zero]
        simpa [h0] using hgu (oneSidedInverseBranch T a z)
      exact mul_le_mul hψlo hglo (hu a) (Real.exp_pos _).le
    · rw [branchWeight_of_notMem hz, zero_mul,
        Matrix.transitionMatrix_apply_of_not ℝ (show ¬ T a (z.val 0) from hz), mul_zero, mul_zero]
  have hstep_hi : ∀ (g : OneSidedMarkovSpace T → ℝ) (u : ι → ℝ),
      (∀ b, 0 ≤ u b) → (∀ y, g y ≤ u (y.val 0)) → ∀ z,
        L g z ≤ Real.exp B * (u ᵥ* M) (z.val 0) := fun g u hu hgu z ↦ by
    rw [show (u ᵥ* M) (z.val 0) = ∑ a : ι, u a * Matrix.transitionMatrix ℝ T a (z.val 0) from rfl,
      Finset.mul_sum]
    simp only [L, sftBranchTransferOp_def]
    refine Finset.sum_le_sum fun a _ ↦ ?_
    by_cases hz : z ∈ oneSidedBranchDomain T a
    · rw [branchWeight_of_mem hz,
        Matrix.transitionMatrix_apply_of ℝ (mem_oneSidedBranchDomain_iff.mp hz), mul_one]
      have hψhi : Real.exp (ψ (oneSidedInverseBranch T a z)) ≤ Real.exp B :=
        Real.exp_le_exp.mpr ((le_abs_self _).trans (hB _))
      have hghi : g (oneSidedInverseBranch T a z) ≤ u a := by
        have h0 : (oneSidedInverseBranch T a z).val 0 = a := by
          rw [oneSidedInverseBranch_of_mem hz, oneSidedMarkovCons_val_zero]
        simpa [h0] using hgu (oneSidedInverseBranch T a z)
      exact (mul_le_mul_of_nonneg_left hghi (Real.exp_pos _).le).trans
        (mul_le_mul_of_nonneg_right hψhi (hu a))
    · rw [branchWeight_of_notMem hz, zero_mul,
        Matrix.transitionMatrix_apply_of_not ℝ (show ¬ T a (z.val 0) from hz), mul_zero, mul_zero]
  have hpow_nn : ∀ {u : ι → ℝ}, (∀ b, 0 ≤ u b) → ∀ m b, 0 ≤ (u ᵥ* M ^ m) b := by
    intro u hu m
    induction m with
    | zero => simpa using hu
    | succ r ih =>
      intro b
      rw [pow_succ, ← Matrix.vecMul_vecMul]
      exact vecMul_transitionMatrix_nonneg T ih b
  induction k generalizing x with
  | zero =>
    simp only [Nat.cast_zero, neg_zero, zero_mul, Real.exp_zero, one_mul, pow_zero,
      Matrix.vecMul_one, Function.iterate_zero_apply]
    exact ⟨hlo x, hhi x⟩
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    have hlo_m := hstep_lo (L^[m] f) (Real.exp (-(m : ℝ) * B) • (vlo ᵥ* M ^ m))
      (fun b ↦ mul_nonneg (Real.exp_pos _).le (hpow_nn hvlo m b))
      (fun y ↦ (ih y).1) x
    have hhi_m := hstep_hi (L^[m] f) (Real.exp ((m : ℝ) * B) • (vhi ᵥ* M ^ m))
      (fun b ↦ mul_nonneg (Real.exp_pos _).le (hpow_nn hvhi m b))
      (fun y ↦ (ih y).2) x
    rw [Matrix.smul_vecMul, Pi.smul_apply, smul_eq_mul, Matrix.vecMul_vecMul, ← pow_succ,
      ← mul_assoc, ← Real.exp_add] at hlo_m hhi_m
    refine ⟨(le_of_eq ?_).trans hlo_m, hhi_m.trans (le_of_eq ?_)⟩
    · congr 2; push_cast; ring
    · congr 2; push_cast; ring

lemma isOneSidedHolder_sftBranchTransferOp [Fintype ι] {T : ι → ι → Prop}
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) {ψ : OneSidedMarkovSpace T → ℝ}
    (hψ : IsOneSidedHolder ρ ψ) {g : OneSidedMarkovSpace T → ℝ} (hg : IsOneSidedHolder ρ g) :
    IsOneSidedHolder ρ (sftBranchTransferOp T (fun y ↦ Real.exp (ψ y)) g) ∧
      oneSidedHolderNorm ρ (sftBranchTransferOp T (fun y ↦ Real.exp (ψ y)) g) ≤
        ((Fintype.card ι : ℝ) * Real.exp (oneSidedSupNorm ψ) *
          (3 + oneSidedHolderSeminorm ρ ψ) + 1) * oneSidedHolderNorm ρ g := by
  let Bψ := oneSidedSupNorm ψ
  let Aψ := oneSidedHolderSeminorm ρ ψ
  let S := (Fintype.card ι : ℝ) * Real.exp Bψ * oneSidedSupNorm g
  let H := (Fintype.card ι : ℝ) * Real.exp Bψ * ((2 + Aψ) * oneSidedSupNorm g +
    oneSidedHolderSeminorm ρ g)
  have hS0 : 0 ≤ S := by positivity [oneSidedSupNorm_nonneg g]
  have hH0 : 0 ≤ H := by
    have := oneSidedSupNorm_nonneg g; have := oneSidedHolderSeminorm_nonneg hρ0 g
    have := oneSidedHolderSeminorm_nonneg hρ0 ψ; positivity
  have hS : ∀ x, |sftBranchTransferOp T (fun y ↦ Real.exp (ψ y)) g x| ≤ S := fun x ↦ by
    rw [sftBranchTransferOp_def]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ a : ι, |branchWeight T (fun y ↦ Real.exp (ψ y)) a x * g (oneSidedInverseBranch T a x)|
        ≤ ∑ _a : ι, Real.exp Bψ * oneSidedSupNorm g := Finset.sum_le_sum fun a _ ↦ by
          by_cases hx : x ∈ oneSidedBranchDomain T a
          · rw [branchWeight_of_mem hx, abs_mul, abs_of_pos (Real.exp_pos _)]
            exact mul_le_mul (Real.exp_le_exp.mpr ((le_abs_self _).trans
              (abs_apply_le_oneSidedSupNorm hψ _))) (abs_apply_le_oneSidedSupNorm hg _)
              (abs_nonneg _) (Real.exp_pos _).le
          · rw [branchWeight_of_notMem hx, zero_mul, abs_zero]
            exact mul_nonneg (Real.exp_pos _).le (oneSidedSupNorm_nonneg g)
      _ = S := by simp [S, mul_assoc]
  have hH : ∀ n : ℕ, ∀ x y : OneSidedMarkovSpace T, OneSidedAgreesUpTo n x y →
      |sftBranchTransferOp T (fun z ↦ Real.exp (ψ z)) g x -
        sftBranchTransferOp T (fun z ↦ Real.exp (ψ z)) g y| ≤ H * ρ ^ n := fun n x y hxy ↦ by
    cases n with
    | zero =>
      rw [pow_zero, mul_one]
      have htri : |sftBranchTransferOp T (fun z ↦ Real.exp (ψ z)) g x -
          sftBranchTransferOp T (fun z ↦ Real.exp (ψ z)) g y| ≤ 2 * S := by
        linarith [abs_sub (sftBranchTransferOp T (fun z ↦ Real.exp (ψ z)) g x)
          (sftBranchTransferOp T (fun z ↦ Real.exp (ψ z)) g y), hS x, hS y]
      have h2S : 2 * S ≤ H := by
        dsimp [S, H]
        have h1 : 0 ≤ (Fintype.card ι : ℝ) * Real.exp Bψ := by positivity
        have h2 : 0 ≤ Aψ * oneSidedSupNorm g + oneSidedHolderSeminorm ρ g :=
          add_nonneg (mul_nonneg (oneSidedHolderSeminorm_nonneg hρ0 ψ) (oneSidedSupNorm_nonneg g))
            (oneSidedHolderSeminorm_nonneg hρ0 g)
        nlinarith
      exact htri.trans h2S
    | succ m =>
      rw [sftBranchTransferOp_def, sftBranchTransferOp_def, ← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hterm : ∀ a : ι,
          |branchWeight T (fun z ↦ Real.exp (ψ z)) a x * g (oneSidedInverseBranch T a x) -
            branchWeight T (fun z ↦ Real.exp (ψ z)) a y * g (oneSidedInverseBranch T a y)| ≤
            Real.exp Bψ * (Aψ * oneSidedSupNorm g + oneSidedHolderSeminorm ρ g) * ρ ^ (m + 1) := by
        intro a
        by_cases hx : x ∈ oneSidedBranchDomain T a
        · obtain ⟨hy, hxy'⟩ := oneSidedAgreesUpTo_oneSidedInverseBranch (Nat.succ_pos m) hxy hx
          rw [branchWeight_of_mem hx, branchWeight_of_mem hy]
          set x' := oneSidedInverseBranch T a x
          set y' := oneSidedInverseBranch T a y
          rw [show Real.exp (ψ x') * g x' - Real.exp (ψ y') * g y' =
              (Real.exp (ψ x') - Real.exp (ψ y')) * g x' +
                Real.exp (ψ y') * (g x' - g y') by ring]
          refine (abs_add_le _ _).trans ?_
          have hpow : ρ ^ (m + 2) ≤ ρ ^ (m + 1) := by
            rw [pow_succ]; nlinarith [pow_nonneg hρ0.le (m + 1)]
          have h1 : |(Real.exp (ψ x') - Real.exp (ψ y')) * g x'| ≤
              Real.exp Bψ * Aψ * oneSidedSupNorm g * ρ ^ (m + 1) := by
            rw [abs_mul]
            calc |Real.exp (ψ x') - Real.exp (ψ y')| * |g x'|
                ≤ (Real.exp Bψ * |ψ x' - ψ y'|) * oneSidedSupNorm g :=
                  mul_le_mul (abs_exp_sub_exp_le (abs_apply_le_oneSidedSupNorm hψ x')
                    (abs_apply_le_oneSidedSupNorm hψ y')) (abs_apply_le_oneSidedSupNorm hg x')
                    (abs_nonneg _) (by positivity)
              _ ≤ (Real.exp Bψ * (Aψ * ρ ^ (m + 2))) * oneSidedSupNorm g := by
                  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
                    (abs_sub_le_oneSidedHolderSeminorm_mul_pow hψ hxy') (Real.exp_pos _).le)
                    (oneSidedSupNorm_nonneg g)
              _ ≤ (Real.exp Bψ * (Aψ * ρ ^ (m + 1))) * oneSidedSupNorm g := by
                  have hAψ_nn : 0 ≤ Aψ := oneSidedHolderSeminorm_nonneg hρ0 ψ
                  have hsup_nn : 0 ≤ oneSidedSupNorm g := oneSidedSupNorm_nonneg g
                  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
                    (mul_le_mul_of_nonneg_left hpow hAψ_nn) (Real.exp_pos _).le) hsup_nn
              _ = Real.exp Bψ * Aψ * oneSidedSupNorm g * ρ ^ (m + 1) := by ring
          have h2 : |Real.exp (ψ y') * (g x' - g y')| ≤
              Real.exp Bψ * oneSidedHolderSeminorm ρ g * ρ ^ (m + 1) := by
            rw [abs_mul, abs_of_pos (Real.exp_pos _)]
            calc Real.exp (ψ y') * |g x' - g y'|
                ≤ Real.exp Bψ * (oneSidedHolderSeminorm ρ g * ρ ^ (m + 2)) :=
                  mul_le_mul (Real.exp_le_exp.mpr ((le_abs_self _).trans
                    (abs_apply_le_oneSidedSupNorm hψ y')))
                    (abs_sub_le_oneSidedHolderSeminorm_mul_pow hg hxy')
                    (abs_nonneg _) (Real.exp_pos _).le
              _ ≤ Real.exp Bψ * (oneSidedHolderSeminorm ρ g * ρ ^ (m + 1)) :=
                  mul_le_mul_of_nonneg_left
                    (mul_le_mul_of_nonneg_left hpow (oneSidedHolderSeminorm_nonneg hρ0 g))
                    (Real.exp_pos _).le
              _ = Real.exp Bψ * oneSidedHolderSeminorm ρ g * ρ ^ (m + 1) := by ring
          linarith
        · have hy : y ∉ oneSidedBranchDomain T a := fun hy ↦
            hx ((oneSidedAgreesUpTo_oneSidedInverseBranch (Nat.succ_pos m)
              (fun k hk ↦ (hxy k hk).symm) hy).1)
          rw [branchWeight_of_notMem hx, branchWeight_of_notMem hy, zero_mul, zero_mul, sub_self,
            abs_zero]
          have := oneSidedHolderSeminorm_nonneg hρ0 ψ
          have := oneSidedHolderSeminorm_nonneg hρ0 g
          have := oneSidedSupNorm_nonneg g
          positivity
      calc ∑ a : ι,
              |branchWeight T (fun z ↦ Real.exp (ψ z)) a x * g (oneSidedInverseBranch T a x) -
                branchWeight T (fun z ↦ Real.exp (ψ z)) a y * g (oneSidedInverseBranch T a y)|
          ≤ ∑ _a : ι, Real.exp Bψ * (Aψ * oneSidedSupNorm g + oneSidedHolderSeminorm ρ g) *
              ρ ^ (m + 1) := Finset.sum_le_sum fun a _ ↦ hterm a
        _ = (Fintype.card ι : ℝ) * Real.exp Bψ *
              (Aψ * oneSidedSupNorm g + oneSidedHolderSeminorm ρ g) * ρ ^ (m + 1) := by
            simp [mul_assoc]
        _ ≤ H * ρ ^ (m + 1) := by
            refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hρ0.le _)
            dsimp [H]
            have h1 : 0 ≤ (Fintype.card ι : ℝ) * Real.exp Bψ := by positivity
            have h2 : 0 ≤ oneSidedSupNorm g := oneSidedSupNorm_nonneg g
            nlinarith
  obtain ⟨hhol, _, _, hnorm⟩ := isOneSidedHolder_of_bounds hρ0 hS0 hH0 hS hH
  refine ⟨hhol, hnorm.trans ?_⟩
  rw [oneSidedHolderNorm_def]
  have h1 : 0 ≤ (Fintype.card ι : ℝ) * Real.exp (oneSidedSupNorm ψ) := by positivity
  have h2 : 0 ≤ oneSidedSupNorm g := oneSidedSupNorm_nonneg g
  have h3 : 0 ≤ oneSidedHolderSeminorm ρ g := oneSidedHolderSeminorm_nonneg hρ0 g
  have h4 : 0 ≤ oneSidedHolderSeminorm ρ ψ := oneSidedHolderSeminorm_nonneg hρ0 ψ
  have h5 : 0 ≤ (Fintype.card ι : ℝ) * Real.exp (oneSidedSupNorm ψ) *
      oneSidedHolderSeminorm ρ ψ := mul_nonneg h1 h4
  dsimp [S, H, Bψ, Aψ]
  nlinarith

end TopologyAndOperator

end Dynamics
