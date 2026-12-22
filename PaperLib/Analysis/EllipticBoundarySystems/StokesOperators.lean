/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauCeti.Analysis.Sobolev.Wkp.LineDeriv.Assembly
public import TauCeti.Analysis.Sobolev.Wkp.LineDeriv.Basic
public import TauCeti.Analysis.Sobolev.Wkp.LineDeriv.Classical
public import TauCeti.Analysis.Sobolev.Wkp.LineDeriv.Contraction
public import TauCeti.Analysis.Sobolev.Wkp.LineDeriv.Examples
public import TauCeti.Analysis.Sobolev.Wkp.LineDeriv.Iterated
public import TauCeti.Analysis.Sobolev.Wkp.LineDeriv.Seminorm
public import TauCeti.Analysis.Sobolev.W1p.DifferenceQuotient
public import TauCeti.Analysis.Sobolev.Trace.Kernel
import Mathlib.Analysis.Normed.Operator.Banach
import TauCeti.Analysis.Sobolev.Leibniz

/-!
# Sobolev multipliers, derivative operators, and half-space IBP for Stokes regularity

This module provides (under standard Lean axioms) Sobolev-space and half-space integration-by-parts
building blocks
for higher elliptic regularity of the mixed Dirichlet--Neumann Stokes system:

1. Bounded `C^m` multipliers (`IsBoundedContDiff`, `wkpBoundedSMulL`) and continuous directional
   weak-derivative and orthonormal-basis reassembly operators on `W^{k,2}(Ω)` (`wkpLineDerivL`,
   `exists_wkp_reassemble_bound`) via the closed graph theorem.
2. The product Gauss--Green formula on `H = normalHalfSpace a`, the tangential difference-quotient
   `L²` bound on `W^{1,2}(H)` (without zero boundary values), and the elementary Neumann traction
   difference-quotient estimate avoiding fractional Sobolev spaces.
-/

public section

noncomputable section

open MeasureTheory Set TopologicalSpace Filter Topology
open scoped ContDiff Distributions Gradient ENNReal InnerProductSpace LineDeriv

namespace TauCeti.PDE

/-! ### Section 1: Bounded `C^m` multipliers and Sobolev derivative/reassembly operators -/

section BoundedContDiff

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A scalar function `ψ : F → ℝ` is `C^m` with globally bounded derivatives of all orders `≤ m`,
defined recursively by directional differentiation. -/
def IsBoundedContDiff : ℕ → (F → ℝ) → Prop
  | 0, ψ => Continuous ψ ∧ ∃ M : ℝ, ∀ x : F, |ψ x| ≤ M
  | m + 1, ψ => ContDiff ℝ (m + 1) ψ ∧ (∃ M : ℝ, ∀ x : F, |ψ x| ≤ M) ∧
      ∀ v : F, IsBoundedContDiff m (fun x => fderiv ℝ ψ x v)

theorem IsBoundedContDiff.continuous {m : ℕ} {ψ : F → ℝ} (h : IsBoundedContDiff m ψ) :
    Continuous ψ := by
  cases m with
  | zero => exact h.1
  | succ m => exact h.1.continuous

theorem IsBoundedContDiff.bounded {m : ℕ} {ψ : F → ℝ} (h : IsBoundedContDiff m ψ) :
    ∃ M : ℝ, ∀ x : F, |ψ x| ≤ M := by
  cases m with
  | zero => exact h.2
  | succ m => exact h.2.1

theorem IsBoundedContDiff.contDiff {m : ℕ} {ψ : F → ℝ} (h : IsBoundedContDiff m ψ) :
    ContDiff ℝ m ψ := by
  cases m with
  | zero => exact contDiff_zero.2 h.1
  | succ m => exact h.1

theorem IsBoundedContDiff.deriv {m : ℕ} {ψ : F → ℝ} (h : IsBoundedContDiff (m + 1) ψ) (v : F) :
    IsBoundedContDiff m (fun x => fderiv ℝ ψ x v) :=
  h.2.2 v

theorem IsBoundedContDiff.of_le {m n : ℕ} (hmn : m ≤ n) {ψ : F → ℝ} (h : IsBoundedContDiff n ψ) :
    IsBoundedContDiff m ψ := by
  induction m generalizing n ψ with
  | zero => exact ⟨h.continuous, h.bounded⟩
  | succ m ih =>
    cases n with
    | zero => omega
    | succ n =>
      exact ⟨h.1.of_le (by exact_mod_cast hmn), h.2.1,
        fun v => ih (Nat.le_of_succ_le_succ hmn) (h.2.2 v)⟩

@[simp]
theorem IsBoundedContDiff.const (m : ℕ) (c : ℝ) : IsBoundedContDiff m (fun _ : F => c) := by
  induction m generalizing c with
  | zero => exact ⟨continuous_const, |c|, fun _ => le_rfl⟩
  | succ m ih =>
    refine ⟨contDiff_const, ⟨|c|, fun _ => le_rfl⟩, fun v => ?_⟩
    simpa [fderiv_const] using ih 0

theorem IsBoundedContDiff.neg {m : ℕ} {ψ : F → ℝ} (h : IsBoundedContDiff m ψ) :
    IsBoundedContDiff m (fun x => -ψ x) := by
  induction m generalizing ψ with
  | zero =>
    obtain ⟨M, hM⟩ := h.2
    exact ⟨h.1.neg, M, fun x => by simpa [abs_neg] using hM x⟩
  | succ m ih =>
    obtain ⟨M, hM⟩ := h.2.1
    refine ⟨h.1.neg, ⟨M, fun x => by simpa [abs_neg] using hM x⟩, fun v => ?_⟩
    have hEq : (fun x => fderiv ℝ (fun y => -ψ y) x v) = fun x => -fderiv ℝ ψ x v := by
      ext x
      rw [fderiv_fun_neg]
      rfl
    rw [hEq]
    exact ih (h.2.2 v)

theorem IsBoundedContDiff.add {m : ℕ} {ψ φ : F → ℝ}
    (hψ : IsBoundedContDiff m ψ) (hφ : IsBoundedContDiff m φ) :
    IsBoundedContDiff m (fun x => ψ x + φ x) := by
  induction m generalizing ψ φ with
  | zero =>
    obtain ⟨M₁, hM₁⟩ := hψ.2
    obtain ⟨M₂, hM₂⟩ := hφ.2
    exact ⟨hψ.1.add hφ.1, M₁ + M₂, fun x => (abs_add_le _ _).trans (add_le_add (hM₁ x) (hM₂ x))⟩
  | succ m ih =>
    obtain ⟨M₁, hM₁⟩ := hψ.2.1
    obtain ⟨M₂, hM₂⟩ := hφ.2.1
    refine ⟨hψ.1.add hφ.1,
      ⟨M₁ + M₂, fun x => (abs_add_le _ _).trans (add_le_add (hM₁ x) (hM₂ x))⟩, fun v => ?_⟩
    have hEq : (fun x => fderiv ℝ (fun y => ψ y + φ y) x v) =
        fun x => fderiv ℝ ψ x v + fderiv ℝ φ x v := by
      ext x
      have hd₁ : DifferentiableAt ℝ ψ x :=
        (hψ.1.differentiable (by simp)).differentiableAt
      have hd₂ : DifferentiableAt ℝ φ x :=
        (hφ.1.differentiable (by simp)).differentiableAt
      rw [fderiv_fun_add hd₁ hd₂, add_apply]
    rw [hEq]
    exact ih (hψ.2.2 v) (hφ.2.2 v)

theorem IsBoundedContDiff.sub {m : ℕ} {ψ φ : F → ℝ}
    (hψ : IsBoundedContDiff m ψ) (hφ : IsBoundedContDiff m φ) :
    IsBoundedContDiff m (fun x => ψ x - φ x) := by
  simpa [sub_eq_add_neg] using hψ.add hφ.neg

theorem IsBoundedContDiff.mul {m : ℕ} {ψ φ : F → ℝ}
    (hψ : IsBoundedContDiff m ψ) (hφ : IsBoundedContDiff m φ) :
    IsBoundedContDiff m (fun x => ψ x * φ x) := by
  induction m generalizing ψ φ with
  | zero =>
    obtain ⟨M₁, hM₁⟩ := hψ.2
    obtain ⟨M₂, hM₂⟩ := hφ.2
    refine ⟨hψ.1.mul hφ.1, max M₁ 0 * max M₂ 0, fun x => ?_⟩
    rw [abs_mul]
    exact mul_le_mul ((hM₁ x).trans (le_max_left _ _)) ((hM₂ x).trans (le_max_left _ _))
      (abs_nonneg _) (le_max_right _ _)
  | succ m ih =>
    obtain ⟨M₁, hM₁⟩ := hψ.2.1
    obtain ⟨M₂, hM₂⟩ := hφ.2.1
    refine ⟨hψ.1.mul hφ.1, ⟨max M₁ 0 * max M₂ 0, fun x => ?_⟩, fun v => ?_⟩
    · rw [abs_mul]
      exact mul_le_mul ((hM₁ x).trans (le_max_left _ _)) ((hM₂ x).trans (le_max_left _ _))
        (abs_nonneg _) (le_max_right _ _)
    · have hEq : (fun x => fderiv ℝ (fun y => ψ y * φ y) x v) =
          fun x => fderiv ℝ ψ x v * φ x + ψ x * fderiv ℝ φ x v := by
        ext x
        have hd₁ : DifferentiableAt ℝ ψ x :=
          (hψ.1.differentiable (by simp)).differentiableAt
        have hd₂ : DifferentiableAt ℝ φ x :=
          (hφ.1.differentiable (by simp)).differentiableAt
        rw [fderiv_fun_mul hd₁ hd₂]
        simp only [add_apply, smul_apply, smul_eq_mul]
        ring
      rw [hEq]
      exact (ih (hψ.2.2 v) (hφ.of_le (Nat.le_succ m))).add
        (ih (hψ.of_le (Nat.le_succ m)) (hφ.2.2 v))

theorem IsBoundedContDiff.smul {m : ℕ} (c : ℝ) {ψ : F → ℝ} (hψ : IsBoundedContDiff m ψ) :
    IsBoundedContDiff m (fun x => c * ψ x) :=
  (IsBoundedContDiff.const m c).mul hψ

theorem IsBoundedContDiff.inv_of_pos {m : ℕ} {ψ : F → ℝ} {c : ℝ} (hc : 0 < c)
    (hψ : IsBoundedContDiff m ψ) (hge : ∀ x, c ≤ ψ x) :
    IsBoundedContDiff m (fun x => (ψ x)⁻¹) := by
  induction m generalizing ψ with
  | zero =>
    refine ⟨hψ.1.inv₀ fun x => (hc.trans_le (hge x)).ne', c⁻¹, fun x => ?_⟩
    have hpos : 0 < ψ x := hc.trans_le (hge x)
    rw [abs_of_pos (inv_pos.2 hpos)]
    exact inv_anti₀ hc (hge x)
  | succ m ih =>
    refine ⟨hψ.1.inv fun x => (hc.trans_le (hge x)).ne', ⟨c⁻¹, fun x => ?_⟩, fun v => ?_⟩
    · have hpos : 0 < ψ x := hc.trans_le (hge x)
      rw [abs_of_pos (inv_pos.2 hpos)]
      exact inv_anti₀ hc (hge x)
    · have hEq : (fun x => fderiv ℝ (fun y => (ψ y)⁻¹) x v) =
          fun x => -(((ψ x)⁻¹ * (ψ x)⁻¹) * fderiv ℝ ψ x v) := by
        ext x
        have hd : DifferentiableAt ℝ ψ x :=
          (hψ.1.differentiable (by simp)).differentiableAt
        have hne : ψ x ≠ 0 := (hc.trans_le (hge x)).ne'
        have h1 : HasFDerivAt (fun y => (ψ y)⁻¹) ((-(ψ x ^ 2)⁻¹) • fderiv ℝ ψ x) x :=
          (hasDerivAt_inv hne).comp_hasFDerivAt x hd.hasFDerivAt
        rw [h1.fderiv]
        simp only [smul_apply, smul_eq_mul, sq, mul_inv]
        ring
      rw [hEq]
      have hinv := ih (hψ.of_le (Nat.le_succ m)) hge
      exact ((hinv.mul hinv).mul (hψ.2.2 v)).neg

theorem IsBoundedContDiff.sqrt_of_pos {m : ℕ} {ψ : F → ℝ} {c : ℝ} (hc : 0 < c)
    (hψ : IsBoundedContDiff m ψ) (hge : ∀ x, c ≤ ψ x) :
    IsBoundedContDiff m (fun x => Real.sqrt (ψ x)) := by
  induction m generalizing ψ with
  | zero =>
    obtain ⟨M, hM⟩ := hψ.2
    refine ⟨hψ.1.sqrt, Real.sqrt (max M 0), fun x => ?_⟩
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_sqrt ((le_abs_self _).trans ((hM x).trans (le_max_left _ _)))
  | succ m ih =>
    obtain ⟨M, hM⟩ := hψ.2.1
    refine ⟨hψ.1.sqrt fun x => (hc.trans_le (hge x)).ne', ⟨Real.sqrt (max M 0), fun x => ?_⟩,
      fun v => ?_⟩
    · rw [abs_of_nonneg (Real.sqrt_nonneg _)]
      exact Real.sqrt_le_sqrt ((le_abs_self _).trans ((hM x).trans (le_max_left _ _)))
    · have hEq : (fun x => fderiv ℝ (fun y => Real.sqrt (ψ y)) x v) =
          fun x => (2⁻¹ : ℝ) * ((Real.sqrt (ψ x))⁻¹ * fderiv ℝ ψ x v) := by
        ext x
        have hd : DifferentiableAt ℝ ψ x :=
          (hψ.1.differentiable (by simp)).differentiableAt
        have hne : ψ x ≠ 0 := (hc.trans_le (hge x)).ne'
        have h1 : HasFDerivAt (fun y => Real.sqrt (ψ y))
            ((1 / (2 * Real.sqrt (ψ x))) • fderiv ℝ ψ x) x :=
          (Real.hasDerivAt_sqrt hne).comp_hasFDerivAt x hd.hasFDerivAt
        rw [h1.fderiv]
        simp only [smul_apply, smul_eq_mul, one_div, mul_inv]
        ring
      rw [hEq]
      have hsq : IsBoundedContDiff m (fun x => Real.sqrt (ψ x)) :=
        ih (hψ.of_le (Nat.le_succ m)) hge
      have hsq_inv : IsBoundedContDiff m (fun x => (Real.sqrt (ψ x))⁻¹) :=
        hsq.inv_of_pos (Real.sqrt_pos.2 hc) fun x => Real.sqrt_le_sqrt (hge x)
      exact (hsq_inv.mul (hψ.2.2 v)).smul (2⁻¹ : ℝ)

theorem IsBoundedContDiff.of_hasCompactSupport {m : ℕ} {ψ : F → ℝ}
    (hψ : ContDiff ℝ m ψ) (hcpt : HasCompactSupport ψ) :
    IsBoundedContDiff m ψ := by
  induction m generalizing ψ with
  | zero =>
    have hcont : Continuous ψ := contDiff_zero.1 hψ
    obtain ⟨M, hM⟩ := hcpt.exists_bound_of_continuous hcont
    exact ⟨hcont, M, fun x => by simpa [Real.norm_eq_abs] using hM x⟩
  | succ m ih =>
    have hcont : Continuous ψ := hψ.continuous
    obtain ⟨M, hM⟩ := hcpt.exists_bound_of_continuous hcont
    refine ⟨hψ, ⟨M, fun x => by simpa [Real.norm_eq_abs] using hM x⟩, fun v => ?_⟩
    have hdf : ContDiff ℝ m (fun x => fderiv ℝ ψ x v) :=
      (hψ.fderiv_right (m := m) (by simp)).clm_apply contDiff_const
    exact ih hdf (hcpt.fderiv_apply (𝕜 := ℝ) v)

theorem IsBoundedContDiff.comp_clm {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {m : ℕ} {ψ : F → ℝ} (L : G →L[ℝ] F) (hψ : IsBoundedContDiff m ψ) :
    IsBoundedContDiff m (fun x : G => ψ (L x)) := by
  induction m generalizing ψ with
  | zero =>
    obtain ⟨M, hM⟩ := hψ.2
    exact ⟨hψ.1.comp L.continuous, M, fun x => hM (L x)⟩
  | succ m ih =>
    obtain ⟨M, hM⟩ := hψ.2.1
    refine ⟨hψ.1.comp L.contDiff, ⟨M, fun x => hM (L x)⟩, fun v => ?_⟩
    have hEq : (fun x : G => fderiv ℝ (fun y => ψ (L y)) x v) =
        fun x : G => fderiv ℝ ψ (L x) (L v) := by
      ext x
      have hd : DifferentiableAt ℝ ψ (L x) :=
        (hψ.1.differentiable (by simp)).differentiableAt
      have h1 : HasFDerivAt (fun y : G => ψ (L y)) ((fderiv ℝ ψ (L x)).comp L) x :=
        (hd.hasFDerivAt).comp x L.hasFDerivAt
      rw [h1.fderiv, ContinuousLinearMap.comp_apply]
    rw [hEq]
    exact ih (hψ.2.2 (L v))

end BoundedContDiff

section WkpOperators

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F] {Ω : Opens F}

/-- The weak line derivative `HasWeakLineDerivOn` is a closed relation on `L²(Ω) × L²(Ω)`. -/
theorem isClosed_hasWeakLineDerivOn_lp (v : F) :
    IsClosed {p : Lp ℝ 2 (volume.restrict (Ω : Set F)) × Lp ℝ 2 (volume.restrict (Ω : Set F)) |
      HasWeakLineDerivOn volume Ω (p.1 : F → ℝ) (p.2 : F → ℝ) v} := by
  have hchar :
      {p : Lp ℝ 2 (volume.restrict (Ω : Set F)) × Lp ℝ 2 (volume.restrict (Ω : Set F)) |
        HasWeakLineDerivOn volume Ω (p.1 : F → ℝ) (p.2 : F → ℝ) v} =
      ⋂ φ : 𝓓(Ω, ℝ),
        {p : Lp ℝ 2 (volume.restrict (Ω : Set F)) × Lp ℝ 2 (volume.restrict (Ω : Set F)) |
          ∫ x, lineDeriv ℝ (φ : F → ℝ) x v * p.1 x = -∫ x, (φ : F → ℝ) x * p.2 x} := by
    ext ⟨u, g⟩
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, hasWeakLineDerivOn_iff_testFunction, smul_eq_mul]
    exact ⟨fun h φ => h.2.2.2 φ, fun h =>
      ⟨inferInstance, Lp.locallyIntegrableOn u Fact.out, Lp.locallyIntegrableOn g Fact.out, h⟩⟩
  rw [hchar]
  refine isClosed_iInter fun φ => ?_
  have hφ_ld : (fun x => lineDeriv ℝ (φ : F → ℝ) x v) = fun x => fderiv ℝ (φ : F → ℝ) x v := by
    ext x
    exact ((φ.contDiff.differentiable (by simp)).differentiableAt).lineDeriv_eq_fderiv
  have hφ_mem : MemLp (φ : F → ℝ) 2 (volume.restrict (Ω : Set F)) :=
    (φ.contDiff.continuous.memLp_of_hasCompactSupport φ.hasCompactSupport).restrict _
  have hdφ_mem : MemLp (fun x => lineDeriv ℝ (φ : F → ℝ) x v) 2 (volume.restrict (Ω : Set F)) := by
    rw [hφ_ld]
    exact (((φ.contDiff.continuous_fderiv (by simp)).clm_apply
      continuous_const).memLp_of_hasCompactSupport
      (φ.hasCompactSupport.fderiv_apply (𝕜 := ℝ) v)).restrict _
  let L₁ : Lp ℝ 2 (volume.restrict (Ω : Set F)) →L[ℝ] ℝ :=
    (ContinuousLinearMap.mul ℝ ℝ).lpPairing (volume.restrict (Ω : Set F)) 2 2 (hdφ_mem.toLp _)
  let L₂ : Lp ℝ 2 (volume.restrict (Ω : Set F)) →L[ℝ] ℝ :=
    (ContinuousLinearMap.mul ℝ ℝ).lpPairing (volume.restrict (Ω : Set F)) 2 2 (hφ_mem.toLp _)
  have hL₁ : ∀ u : Lp ℝ 2 (volume.restrict (Ω : Set F)),
      ∫ x, lineDeriv ℝ (φ : F → ℝ) x v * u x = L₁ u := fun u => by
    have hsupp : ∀ x, x ∉ (Ω : Set F) → lineDeriv ℝ (φ : F → ℝ) x v * u x = 0 := fun x hx => by
      have h0 : fderiv ℝ (φ : F → ℝ) x v = 0 := by
        have hnot : x ∉ tsupport (fun y => fderiv ℝ (φ : F → ℝ) y v) :=
          fun hm => hx (φ.tsupport_subset (tsupport_fderiv_apply_subset ℝ v hm))
        exact image_eq_zero_of_notMem_tsupport (f := fun y => fderiv ℝ (φ : F → ℝ) y v) hnot
      rw [congrFun hφ_ld x, h0, zero_mul]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hsupp]
    simp only [L₁, ContinuousLinearMap.lpPairing_eq_integral, ContinuousLinearMap.mul_apply']
    refine integral_congr_ae ?_
    filter_upwards [hdφ_mem.coeFn_toLp] with x hx
    rw [hx]
  have hL₂ : ∀ g : Lp ℝ 2 (volume.restrict (Ω : Set F)),
      ∫ x, (φ : F → ℝ) x * g x = L₂ g := fun g => by
    have hsupp : ∀ x, x ∉ (Ω : Set F) → (φ : F → ℝ) x * g x = 0 := fun x hx => by
      have h0 : (φ : F → ℝ) x = 0 :=
        image_eq_zero_of_notMem_tsupport (fun hm => hx (φ.tsupport_subset hm))
      rw [h0, zero_mul]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hsupp]
    simp only [L₂, ContinuousLinearMap.lpPairing_eq_integral, ContinuousLinearMap.mul_apply']
    refine integral_congr_ae ?_
    filter_upwards [hφ_mem.coeFn_toLp] with x hx
    rw [hx]
  simp_rw [hL₁, hL₂]
  exact isClosed_eq (L₁.continuous.comp continuous_fst) (L₂.continuous.comp continuous_snd).neg

private def wkpLineDerivRaw (k : ℕ) (v : F) (u : Wkp volume Ω 2 (k + 1)) : Wkp volume Ω 2 k :=
  (Wkp.exists_hasWeakLineDerivOn_value k u v).choose

private theorem hasWeakLineDerivOn_wkpLineDerivRaw (k : ℕ) (v : F) (u : Wkp volume Ω 2 (k + 1)) :
    HasWeakLineDerivOn volume Ω (Wkp.value (k + 1) u)
      (Wkp.value k (wkpLineDerivRaw (Ω := Ω) k v u)) v :=
  (Wkp.exists_hasWeakLineDerivOn_value k u v).choose_spec

private def wkpLineDerivLin (k : ℕ) (v : F) :
    Wkp volume Ω 2 (k + 1) →ₗ[ℝ] Wkp volume Ω 2 k where
  toFun := wkpLineDerivRaw k v
  map_add' u₁ u₂ := by
    refine Wkp.ext k (Lp.ext ?_)
    have hsum : HasWeakLineDerivOn volume Ω (Wkp.value (k + 1) (u₁ + u₂))
        (Wkp.value k (wkpLineDerivRaw k v u₁ + wkpLineDerivRaw k v u₂)) v := by
      refine (((hasWeakLineDerivOn_wkpLineDerivRaw k v u₁).add
        (hasWeakLineDerivOn_wkpLineDerivRaw k v u₂)).congr_ae ?_).congr_ae_deriv ?_
      · rw [Wkp.value_add]; exact (Lp.coeFn_add _ _).symm
      · rw [Wkp.value_add]; exact (Lp.coeFn_add _ _).symm
    exact (hasWeakLineDerivOn_wkpLineDerivRaw k v (u₁ + u₂)).ae_eq hsum
  map_smul' c u := by
    refine Wkp.ext k (Lp.ext ?_)
    have hsm : HasWeakLineDerivOn volume Ω (Wkp.value (k + 1) (c • u))
        (Wkp.value k (c • wkpLineDerivRaw k v u)) v := by
      refine (((hasWeakLineDerivOn_wkpLineDerivRaw k v u).const_smul c).congr_ae ?_).congr_ae_deriv
        ?_
      · rw [Wkp.value_smul]; exact (Lp.coeFn_smul c _).symm
      · rw [Wkp.value_smul]; exact (Lp.coeFn_smul c _).symm
    exact (hasWeakLineDerivOn_wkpLineDerivRaw k v (c • u)).ae_eq hsm

/-- Directional weak derivative as a continuous linear map `W^{k+1,2}(Ω) →L[ℝ] W^{k,2}(Ω)`. -/
def wkpLineDerivL (k : ℕ) (v : F) : Wkp volume Ω 2 (k + 1) →L[ℝ] Wkp volume Ω 2 k :=
  ContinuousLinearMap.ofSeqClosedGraph (g := wkpLineDerivLin (Ω := Ω) k v) fun u x y hu hy => by
    have hval_u : Tendsto (fun n => Wkp.value (k + 1) (u n)) atTop (𝓝 (Wkp.value (k + 1) x)) := by
      simp_rw [← Wkp.valueL_apply]
      exact ((Wkp.valueL (mu := volume) (Omega := Ω) (p := 2) (k + 1)).continuous.tendsto x).comp hu
    have hval_y : Tendsto (fun n => Wkp.value k (wkpLineDerivLin (Ω := Ω) k v (u n))) atTop
        (𝓝 (Wkp.value k y)) := by
      simp_rw [← Wkp.valueL_apply]
      exact ((Wkp.valueL (mu := volume) (Omega := Ω) (p := 2) k).continuous.tendsto y).comp hy
    have hmem : HasWeakLineDerivOn volume Ω (Wkp.value (k + 1) x) (Wkp.value k y) v :=
      (isClosed_hasWeakLineDerivOn_lp (Ω := Ω) v).mem_of_tendsto (hval_u.prodMk_nhds hval_y)
        (Eventually.of_forall fun n => hasWeakLineDerivOn_wkpLineDerivRaw k v (u n))
    exact Wkp.ext k (Lp.ext (hmem.ae_eq (hasWeakLineDerivOn_wkpLineDerivRaw k v x)))

theorem hasWeakLineDerivOn_wkpLineDerivL (k : ℕ) (v : F) (u : Wkp volume Ω 2 (k + 1)) :
    HasWeakLineDerivOn volume Ω (Wkp.value (k + 1) u)
      (Wkp.value k (wkpLineDerivL (Ω := Ω) k v u)) v := by
  have heq : wkpLineDerivL (Ω := Ω) k v u = wkpLineDerivRaw (Ω := Ω) k v u :=
    congrFun (ContinuousLinearMap.coeFn_ofSeqClosedGraph ..) u
  rw [heq]
  exact hasWeakLineDerivOn_wkpLineDerivRaw (Ω := Ω) k v u

theorem eq_wkpLineDerivL_of_hasWeakLineDerivOn {k : ℕ} {v : F}
    {u : Wkp volume Ω 2 (k + 1)} {d : Wkp volume Ω 2 k}
    (hd : HasWeakLineDerivOn volume Ω (Wkp.value (k + 1) u) (Wkp.value k d) v) :
    d = wkpLineDerivL (Ω := Ω) k v u :=
  Wkp.ext k (Lp.ext (hd.ae_eq (hasWeakLineDerivOn_wkpLineDerivL k v u)))

theorem wkpLineDerivL_lowerOrder (k : ℕ) (v : F) (u : Wkp volume Ω 2 (k + 2)) :
    Wkp.lowerOrder k (wkpLineDerivL (Ω := Ω) (k + 1) v u) =
      wkpLineDerivL (Ω := Ω) k v (Wkp.lowerOrder (k + 1) u) := by
  refine eq_wkpLineDerivL_of_hasWeakLineDerivOn ?_
  simpa only [← Wkp.value_succ] using hasWeakLineDerivOn_wkpLineDerivL (Ω := Ω) (k + 1) v u

theorem wkpLineDerivL_zero_ae (v : F) (u : Wkp volume Ω 2 1) :
    (wkpLineDerivL (Ω := Ω) 0 v u : F → ℝ) =ᵐ[volume.restrict (Ω : Set F)]
      fun x => ⟪W1p.gradient u x, v⟫_ℝ := by
  have h1 := hasWeakLineDerivOn_wkpLineDerivL (Ω := Ω) 0 v u
  have h2 : HasWeakLineDerivOn volume Ω (W1p.value u) (fun x => ⟪W1p.gradient u x, v⟫_ℝ) v := by
    simpa only [innerSL_apply_apply] using (W1p.hasWeakFDerivOn u).hasWeakLineDerivOn v
  have hval : Wkp.value 1 u = W1p.value u := Wkp.value_one u
  rw [Wkp.value_zero, hval] at h1
  exact h1.ae_eq h2

/-- Norm-controlled basis reassembly: if `u ∈ L²(Ω)` has weak derivatives along an orthonormal
basis `b` in `W^{k,2}(Ω)`, then `u` lifts to `W^{k+1,2}(Ω)` with norm controlled uniformly by
`‖u‖ + ∑ i, ‖d i‖`. -/
theorem exists_wkp_reassemble_bound {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ F) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (u : Lp ℝ 2 (volume.restrict (Ω : Set F))) (d : ι → Wkp volume Ω 2 k),
        (∀ i, HasWeakLineDerivOn volume Ω (u : F → ℝ) (Wkp.value k (d i) : F → ℝ) (b i)) →
        ∃ w : Wkp volume Ω 2 (k + 1),
          Wkp.value (k + 1) w = u ∧ ‖w‖ ≤ C * (‖u‖ + ∑ i, ‖d i‖) := by
  let S : Submodule ℝ (Lp ℝ 2 (volume.restrict (Ω : Set F)) × (ι → Wkp volume Ω 2 k)) :=
    { carrier := {p | ∀ i, HasWeakLineDerivOn volume Ω (p.1 : F → ℝ)
        (Wkp.value k (p.2 i) : F → ℝ) (b i)}
      add_mem' := fun {p q} hp hq i => by
        refine ((hp i).add (hq i)).congr_ae (Lp.coeFn_add p.1 q.1).symm |>.congr_ae_deriv ?_
        have hEq : Wkp.value k ((p + q).2 i) = Wkp.value k (p.2 i) + Wkp.value k (q.2 i) := by
          exact Wkp.value_add k (p.2 i) (q.2 i)
        rw [hEq]
        exact (Lp.coeFn_add _ _).symm
      zero_mem' := fun i => by
        refine ((hasWeakLineDerivOn_const (μ := volume) (Ω := Ω) (v := b i) (0 : ℝ)).congr_ae
          (Lp.coeFn_zero ℝ 2 _).symm).congr_ae_deriv ?_
        have hEq : Wkp.value k ((0 : Lp ℝ 2 (volume.restrict (Ω : Set F)) ×
            (ι → Wkp volume Ω 2 k)).2 i) = 0 := by
          rw [← Wkp.valueL_apply]
          exact map_zero (Wkp.valueL (mu := volume) (Omega := Ω) (p := 2) k)
        rw [hEq]
        exact (Lp.coeFn_zero ℝ 2 _).symm
      smul_mem' := fun c {p} hp i => by
        refine ((hp i).const_smul c).congr_ae (Lp.coeFn_smul c p.1).symm |>.congr_ae_deriv ?_
        have hEq : Wkp.value k ((c • p).2 i) = c • Wkp.value k (p.2 i) :=
          Wkp.value_smul k c (p.2 i)
        rw [hEq]
        exact (Lp.coeFn_smul c _).symm }
  have hS_closed : IsClosed (S.carrier) := by
    have hEq : S.carrier = ⋂ i : ι,
        (fun p : Lp ℝ 2 (volume.restrict (Ω : Set F)) × (ι → Wkp volume Ω 2 k) =>
          (p.1, Wkp.value k (p.2 i))) ⁻¹'
        {q : Lp ℝ 2 (volume.restrict (Ω : Set F)) × Lp ℝ 2 (volume.restrict (Ω : Set F)) |
          HasWeakLineDerivOn volume Ω (q.1 : F → ℝ) (q.2 : F → ℝ) (b i)} := by
      ext p; simp [S]
    rw [hEq]
    refine isClosed_iInter fun i => (isClosed_hasWeakLineDerivOn_lp (Ω := Ω) (b i)).preimage ?_
    have hc : Continuous fun p : Lp ℝ 2 (volume.restrict (Ω : Set F)) × (ι → Wkp volume Ω 2 k) =>
        Wkp.value k (p.2 i) := by
      simp_rw [← Wkp.valueL_apply]
      exact (Wkp.valueL (mu := volume) (Omega := Ω) (p := 2) k).continuous.comp
        ((continuous_apply i).comp continuous_snd)
    exact continuous_fst.prodMk hc
  let _ : CompleteSpace S := hS_closed.completeSpace_coe
  let raw : S → Wkp volume Ω 2 (k + 1) := fun p =>
    (Wkp.exists_value_eq_of_forall_hasWeakLineDerivOn b p.val.1 k fun i => ⟨p.val.2 i,
      p.property i⟩).choose
  have hraw : ∀ p : S, Wkp.value (k + 1) (raw p) = p.val.1 := fun p =>
    (Wkp.exists_value_eq_of_forall_hasWeakLineDerivOn b p.val.1 k fun i =>
      ⟨p.val.2 i, p.property i⟩).choose_spec
  let lin : S →ₗ[ℝ] Wkp volume Ω 2 (k + 1) :=
    { toFun := raw
      map_add' := fun p q => Wkp.ext (k + 1) (by rw [Wkp.value_add, hraw, hraw, hraw]; rfl)
      map_smul' := fun c p => Wkp.ext (k + 1) (by rw [Wkp.value_smul, hraw, hraw]; rfl) }
  let T : S →L[ℝ] Wkp volume Ω 2 (k + 1) :=
    ContinuousLinearMap.ofSeqClosedGraph (g := lin) fun u x y hu hy => by
      have h1 : Tendsto (fun n => Wkp.value (k + 1) (lin (u n))) atTop
          (𝓝 (Wkp.value (k + 1) y)) := by
        simp_rw [← Wkp.valueL_apply]
        exact ((Wkp.valueL (mu := volume) (Omega := Ω) (p := 2) (k + 1)).continuous.tendsto y).comp
          hy
      have h2 : Tendsto (fun n => (u n).val.1) atTop (𝓝 x.val.1) :=
        (continuous_fst.comp continuous_subtypeVal).continuousAt.tendsto.comp hu
      have hEq : (fun n => Wkp.value (k + 1) (lin (u n))) = fun n => (u n).val.1 :=
        funext fun n => hraw (u n)
      rw [hEq] at h1
      exact Wkp.ext (k + 1) ((tendsto_nhds_unique h1 h2).trans (hraw x).symm)
  refine ⟨‖T‖ + 1, by positivity, fun u d hd => ?_⟩
  let p : S := ⟨(u, d), hd⟩
  refine ⟨T p, ?_, ?_⟩
  · have heq : T p = raw p := congrFun (ContinuousLinearMap.coeFn_ofSeqClosedGraph ..) p
    rw [heq]
    exact hraw p
  · have hnorm_p : ‖p‖ ≤ ‖u‖ + ∑ i, ‖d i‖ := by
      change max ‖u‖ ‖d‖ ≤ ‖u‖ + ∑ i, ‖d i‖
      refine max_le (le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => norm_nonneg _)) ?_
      refine le_add_of_nonneg_of_le (norm_nonneg u) ?_
      rw [pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun i _ => norm_nonneg _)]
      intro i
      exact Finset.single_le_sum (fun j _ => norm_nonneg (d j)) (Finset.mem_univ i)
    calc ‖T p‖ ≤ ‖T‖ * ‖p‖ := T.le_opNorm p
      _ ≤ (‖T‖ + 1) * (‖u‖ + ∑ i, ‖d i‖) :=
        mul_le_mul (by linarith) hnorm_p (norm_nonneg p) (by positivity)

/-- Existence of the product `ψ u` in `W^{m,2}(Ω)` for `IsBoundedContDiff m ψ`. -/
theorem exists_value_ae_eq_mul_of_isBoundedContDiff (m : ℕ) {ψ : F → ℝ}
    (hψ : IsBoundedContDiff m ψ) (u : Wkp volume Ω 2 m) :
    ∃ w : Wkp volume Ω 2 m,
      (Wkp.value m w : F → ℝ) =ᵐ[volume.restrict (Ω : Set F)] fun x => ψ x * Wkp.value m u x := by
  have hLp : ∀ {φ : F → ℝ}, IsBoundedContDiff 0 φ → ∀ f : Lp ℝ 2 (volume.restrict (Ω : Set F)),
      ∃ g : Lp ℝ 2 (volume.restrict (Ω : Set F)),
        (g : F → ℝ) =ᵐ[volume.restrict (Ω : Set F)] fun x => φ x * f x := fun {φ} hφ f => by
    obtain ⟨M, hM⟩ := hφ.2
    have hmem_top : MemLp φ ∞ (volume.restrict (Ω : Set F)) :=
      memLp_top_of_bound hφ.1.aestronglyMeasurable M
        (Eventually.of_forall fun x => by simpa [Real.norm_eq_abs] using hM x)
    have hmem : MemLp (fun x => φ x * f x) 2 (volume.restrict (Ω : Set F)) :=
      hmem_top.fun_mul (Lp.memLp f)
    exact ⟨hmem.toLp _, hmem.coeFn_toLp⟩
  induction m generalizing ψ with
  | zero => simpa only [Wkp.value_zero] using hLp hψ (Wkp.value 0 u)
  | succ m ih =>
    obtain ⟨g, hg⟩ := hLp (hψ.of_le (Nat.zero_le _)) (Wkp.value (m + 1) u)
    set b := stdOrthonormalBasis ℝ F
    refine (Wkp.exists_value_eq_of_forall_hasWeakLineDerivOn b g m fun i => ?_).imp
      fun w (hw : Wkp.value (m + 1) w = g) => hw ▸ hg
    obtain ⟨d, hd⟩ := Wkp.exists_hasWeakLineDerivOn_value m u (b i)
    obtain ⟨w₁, hw₁⟩ := ih (hψ.of_le (Nat.le_succ m)) d
    obtain ⟨w₂, hw₂⟩ := ih (hψ.deriv (b i)) (Wkp.lowerOrder m u)
    refine ⟨w₁ + w₂, (((hd.contDiffOn_smul_of_ne_zero (hψ.contDiff.contDiffOn) (by simp)).congr_ae
      ?_).congr_ae_deriv ?_)⟩
    · filter_upwards [hg] with x hx
      rw [hx, smul_eq_mul]
    · filter_upwards [Wkp.value_add m w₁ w₂ ▸ Lp.coeFn_add (Wkp.value m w₁) (Wkp.value m w₂),
        hw₁, hw₂] with x hx h₁ h₂
      rw [hx, Pi.add_apply, h₁, h₂, ← Wkp.value_succ, smul_eq_mul, smul_eq_mul]

private def wkpBoundedSMulRaw (m : ℕ) {ψ : F → ℝ} (hψ : IsBoundedContDiff m ψ)
    (u : Wkp volume Ω 2 m) : Wkp volume Ω 2 m :=
  (exists_value_ae_eq_mul_of_isBoundedContDiff (Ω := Ω) m hψ u).choose

private theorem value_wkpBoundedSMulRaw_ae (m : ℕ) {ψ : F → ℝ} (hψ : IsBoundedContDiff m ψ)
    (u : Wkp volume Ω 2 m) :
    (Wkp.value m (wkpBoundedSMulRaw (Ω := Ω) m hψ u) : F → ℝ) =ᵐ[volume.restrict (Ω : Set F)]
      fun x => ψ x * Wkp.value m u x :=
  (exists_value_ae_eq_mul_of_isBoundedContDiff (Ω := Ω) m hψ u).choose_spec

private def wkpBoundedSMulLin (m : ℕ) {ψ : F → ℝ} (hψ : IsBoundedContDiff m ψ) :
    Wkp volume Ω 2 m →ₗ[ℝ] Wkp volume Ω 2 m where
  toFun := wkpBoundedSMulRaw m hψ
  map_add' u v := Wkp.ext m (Lp.ext <| by
    filter_upwards [value_wkpBoundedSMulRaw_ae m hψ (u + v), value_wkpBoundedSMulRaw_ae m hψ u,
      value_wkpBoundedSMulRaw_ae m hψ v,
      Wkp.value_add m (wkpBoundedSMulRaw m hψ u) (wkpBoundedSMulRaw m hψ v) ▸
        Lp.coeFn_add (Wkp.value m (wkpBoundedSMulRaw m hψ u))
          (Wkp.value m (wkpBoundedSMulRaw m hψ v)),
      Wkp.value_add m u v ▸ Lp.coeFn_add (Wkp.value m u) (Wkp.value m v)]
      with x h1 h2 h3 h4 h5
    rw [h1, h4, Pi.add_apply, h2, h3, h5, Pi.add_apply, mul_add])
  map_smul' c u := Wkp.ext m (Lp.ext <| by
    rw [RingHom.id_apply]
    filter_upwards [value_wkpBoundedSMulRaw_ae m hψ (c • u), value_wkpBoundedSMulRaw_ae m hψ u,
      Wkp.value_smul m c (wkpBoundedSMulRaw m hψ u) ▸
        Lp.coeFn_smul c (Wkp.value m (wkpBoundedSMulRaw m hψ u)),
      Wkp.value_smul m c u ▸ Lp.coeFn_smul c (Wkp.value m u)] with x h1 h2 h3 h4
    rw [h1, h3, Pi.smul_apply, h2, h4, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_left_comm])

/-- Multiplication by a globally bounded `C^m` function as a continuous linear endomorphism of
`W^{m,2}(Ω)`. -/
def wkpBoundedSMulL (m : ℕ) {ψ : F → ℝ} (hψ : IsBoundedContDiff m ψ) :
    Wkp volume Ω 2 m →L[ℝ] Wkp volume Ω 2 m :=
  ContinuousLinearMap.ofSeqClosedGraph (g := wkpBoundedSMulLin (Ω := Ω) m hψ) fun u x y hu hy => by
    obtain ⟨M, hM⟩ := hψ.bounded
    have hval_lim : Tendsto (fun n => Wkp.value m (wkpBoundedSMulLin (Ω := Ω) m hψ (u n))) atTop
        (𝓝 (Wkp.value m (wkpBoundedSMulLin (Ω := Ω) m hψ x))) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have hlim : Tendsto (fun n => max M 0 * ‖u n - x‖) atTop (𝓝 (max M 0 * 0)) :=
        (tendsto_iff_norm_sub_tendsto_zero.1 hu).const_mul _
      rw [mul_zero] at hlim
      refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hlim
      have hsub : Wkp.value m (wkpBoundedSMulLin (Ω := Ω) m hψ (u n)) -
          Wkp.value m (wkpBoundedSMulLin (Ω := Ω) m hψ x) =
          Wkp.value m (wkpBoundedSMulRaw (Ω := Ω) m hψ (u n - x)) := by
        simp only [← Wkp.valueL_apply, ← map_sub]
        rfl
      rw [hsub]
      have hle : ‖Wkp.value m (wkpBoundedSMulRaw (Ω := Ω) m hψ (u n - x))‖ ≤
          max M 0 * ‖Wkp.value m (u n - x)‖ := by
        refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
        filter_upwards [value_wkpBoundedSMulRaw_ae (Ω := Ω) m hψ (u n - x)] with z hz
        rw [hz, norm_mul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right ((hM z).trans (le_max_left _ _)) (norm_nonneg _)
      exact hle.trans (mul_le_mul_of_nonneg_left (Wkp.norm_value_le m _) (le_max_right _ _))
    have hy' : Tendsto (fun n => Wkp.value m (wkpBoundedSMulLin (Ω := Ω) m hψ (u n))) atTop
        (𝓝 (Wkp.value m y)) := by
      simp_rw [← Wkp.valueL_apply]
      exact ((Wkp.valueL (mu := volume) (Omega := Ω) (p := 2) m).continuous.tendsto y).comp hy
    exact Wkp.ext m (tendsto_nhds_unique hy' hval_lim)

theorem value_wkpBoundedSMulL_ae (m : ℕ) {ψ : F → ℝ} (hψ : IsBoundedContDiff m ψ)
    (u : Wkp volume Ω 2 m) :
    (Wkp.value m (wkpBoundedSMulL (Ω := Ω) m hψ u) : F → ℝ) =ᵐ[volume.restrict (Ω : Set F)]
      fun x => ψ x * Wkp.value m u x := by
  have heq : wkpBoundedSMulL (Ω := Ω) m hψ u = wkpBoundedSMulRaw (Ω := Ω) m hψ u :=
    congrFun (ContinuousLinearMap.coeFn_ofSeqClosedGraph ..) u
  rw [heq]
  exact value_wkpBoundedSMulRaw_ae (Ω := Ω) m hψ u

theorem lowerOrder_wkpBoundedSMulL (m : ℕ) {ψ : F → ℝ} (hψ : IsBoundedContDiff (m + 1) ψ)
    (u : Wkp volume Ω 2 (m + 1)) :
    Wkp.lowerOrder m (wkpBoundedSMulL (Ω := Ω) (m + 1) hψ u) =
      wkpBoundedSMulL (Ω := Ω) m (hψ.of_le (Nat.le_succ m)) (Wkp.lowerOrder m u) := by
  refine Wkp.ext m (Lp.ext ?_)
  filter_upwards [Wkp.value_succ m (wkpBoundedSMulL (Ω := Ω) (m + 1) hψ u) ▸
      value_wkpBoundedSMulL_ae (Ω := Ω) (m + 1) hψ u,
    value_wkpBoundedSMulL_ae (Ω := Ω) m (hψ.of_le (Nat.le_succ m)) (Wkp.lowerOrder m u)]
    with x h1 h2
  rw [h1, h2, ← Wkp.value_succ]

end WkpOperators

/-! ### Section 2: Half-space Gauss--Green and tangential difference-quotient estimates -/

section HalfSpaceIBP

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- MapsTo witness for tangential translations on `normalHalfSpace 0`. -/
theorem mapsTo_tangential_normalHalfSpace (τ : E) (t : ℝ) :
    MapsTo (· + t • WithLp.toLp 2 ((0 : ℝ), τ))
      (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E)))
      (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))) := by
  intro x hx
  rw [SetLike.mem_coe, mem_normalHalfSpace] at hx ⊢
  simpa using hx

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem preimage_tangential_normalHalfSpace (τ : E) (t : ℝ) (x : WithLp 2 (ℝ × E))
    (hx : x + t • WithLp.toLp 2 ((0 : ℝ), τ) ∈ normalHalfSpace (E := E) 0) :
    x ∈ normalHalfSpace (E := E) 0 := by
  rw [mem_normalHalfSpace] at hx ⊢
  simpa using hx

/-- Tangential translation is measure-preserving on `normalHalfSpace 0`. -/
theorem measurePreserving_tangential_normalHalfSpace (τ : E) (t : ℝ) :
    MeasurePreserving (MeasurableEquiv.addRight (WithLp.toLp 2 ((0 : ℝ), t • τ)))
      (volume.restrict (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))))
      (volume.restrict (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E)))) := by
  let H : Opens (WithLp 2 (ℝ × E)) := normalHalfSpace (E := E) 0
  let v : WithLp 2 (ℝ × E) := WithLp.toLp 2 ((0 : ℝ), t • τ)
  have hmem : ∀ x : WithLp 2 (ℝ × E),
      x + v ∈ (H : Set (WithLp 2 (ℝ × E))) ↔ x ∈ (H : Set (WithLp 2 (ℝ × E))) := fun x => by
    simp [H, mem_normalHalfSpace, v]
  refine ⟨(MeasurableEquiv.addRight v).measurable, ?_⟩
  ext s hs
  rw [Measure.map_apply (MeasurableEquiv.addRight v).measurable hs,
    Measure.restrict_apply ((MeasurableEquiv.addRight v).measurable hs),
    Measure.restrict_apply hs]
  have heq : (MeasurableEquiv.addRight v ⁻¹' s) ∩ (H : Set (WithLp 2 (ℝ × E))) =
      (· + v) ⁻¹' (s ∩ (H : Set (WithLp 2 (ℝ × E)))) := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_preimage, MeasurableEquiv.coe_addRight, hmem]
  rw [heq, ← Measure.map_apply (measurable_add_const v) (hs.inter H.isOpen.measurableSet),
    (measurePreserving_add_right (volume : Measure (WithLp 2 (ℝ × E))) v).map_eq]

/-- The tangential difference quotient on `L²(H)`. -/
def lpTangentialDiffQuot (τ : E) (h : ℝ)
    (f : Lp ℝ 2 (volume.restrict (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))))) :
    Lp ℝ 2 (volume.restrict (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E)))) :=
  have hcomp : MemLp (fun x => f (x + WithLp.toLp 2 ((0 : ℝ), h • τ))) 2
      (volume.restrict (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E)))) :=
    (Lp.memLp f).comp_measurePreserving (measurePreserving_tangential_normalHalfSpace τ h)
  h⁻¹ • (hcomp.toLp _ - f)

theorem coeFn_lpTangentialDiffQuot_ae (τ : E) (h : ℝ)
    (f : Lp ℝ 2 (volume.restrict (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))))) :
    (lpTangentialDiffQuot τ h f : WithLp 2 (ℝ × E) → ℝ) =ᵐ[
      volume.restrict (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E)))]
      fun x => h⁻¹ * (f (x + WithLp.toLp 2 ((0 : ℝ), h • τ)) - f x) := by
  dsimp only [lpTangentialDiffQuot]
  set hcomp : MemLp (fun x => f (x + WithLp.toLp 2 ((0 : ℝ), h • τ))) 2
      (volume.restrict (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E)))) :=
    (Lp.memLp f).comp_measurePreserving (measurePreserving_tangential_normalHalfSpace τ h)
  filter_upwards [Lp.coeFn_smul h⁻¹ (hcomp.toLp _ - f), Lp.coeFn_sub (hcomp.toLp _) f,
    hcomp.coeFn_toLp] with x h1 h2 h3
  rw [h1, Pi.smul_apply, h2, Pi.sub_apply, h3, smul_eq_mul]

@[simp]
theorem lpTangentialDiffQuot_zero_step (τ : E)
    (f : Lp ℝ 2 (volume.restrict (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))))) :
    lpTangentialDiffQuot τ 0 f = 0 := by
  simp [lpTangentialDiffQuot]

@[simp]
theorem lpTangentialDiffQuot_zero (τ : E) (h : ℝ) :
    lpTangentialDiffQuot τ h
      (0 : Lp ℝ 2 (volume.restrict (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))))) = 0 := by
  apply Lp.ext
  have hmp := measurePreserving_tangential_normalHalfSpace τ h
  filter_upwards [coeFn_lpTangentialDiffQuot_ae τ h 0,
    Lp.coeFn_zero ℝ 2 (volume.restrict (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E)))),
    hmp.quasiMeasurePreserving.ae_eq_comp
      (Lp.coeFn_zero ℝ 2 (volume.restrict (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E)))))]
    with x hx hz1 hz2
  have hz2' : (0 : Lp ℝ 2 (volume.restrict (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E)))))
      (x + WithLp.toLp 2 ((0 : ℝ), h • τ)) = 0 := hz2
  rw [hx, hz1, hz2']
  simp

/-- Discrete integration by parts on `H` for tangential difference quotients in `L²(H)`. -/
theorem setIntegral_mul_lpTangentialDiffQuot (τ : E) (h : ℝ)
    (f g : Lp ℝ 2 (volume.restrict (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))))) :
    ∫ x in normalHalfSpace (E := E) 0, f x * lpTangentialDiffQuot τ (-h) g x =
      -∫ x in normalHalfSpace (E := E) 0, lpTangentialDiffQuot τ h f x * g x := by
  rcases eq_or_ne h 0 with rfl | hh
  · have h0L : ∫ x in normalHalfSpace (E := E) 0, f x * lpTangentialDiffQuot τ (-0) g x = 0 := by
      have hae : (fun x => f x * lpTangentialDiffQuot τ (-0) g x) =ᵐ[
          volume.restrict (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E)))]
          fun _ => (0 : ℝ) := by
        filter_upwards [coeFn_lpTangentialDiffQuot_ae τ (-0) g] with x hx
        rw [hx, neg_zero, inv_zero, zero_mul, mul_zero]
      rw [integral_congr_ae hae, integral_zero]
    have h0R : ∫ x in normalHalfSpace (E := E) 0, lpTangentialDiffQuot τ 0 f x * g x = 0 := by
      have hae : (fun x => lpTangentialDiffQuot τ 0 f x * g x) =ᵐ[
          volume.restrict (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E)))]
          fun _ => (0 : ℝ) := by
        filter_upwards [coeFn_lpTangentialDiffQuot_ae τ 0 f] with x hx
        rw [hx, inv_zero, zero_mul, zero_mul]
      rw [integral_congr_ae hae, integral_zero]
    rw [h0L, h0R, neg_zero]
  let v := WithLp.toLp 2 ((0 : ℝ), h • τ)
  have hnegv : WithLp.toLp 2 ((0 : ℝ), (-h) • τ) = -v := by
    apply WithLp.ofLp_injective; simp [v, neg_smul]
  have hmp := measurePreserving_tangential_normalHalfSpace τ h
  have hmp_neg := measurePreserving_tangential_normalHalfSpace τ (-h)
  have hint_fg : Integrable (fun x => f x * g x)
      (volume.restrict (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E)))) :=
    (Lp.memLp f).integrable_mul (Lp.memLp g)
  have hint_fg_neg : Integrable (fun x => f x * g (x + (-v)))
      (volume.restrict (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E)))) := by
    have hg_neg : MemLp (fun x => g (x + (-v))) 2
        (volume.restrict (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E)))) := by
      simpa only [Function.comp_def, MeasurableEquiv.coe_addRight, hnegv] using
        (Lp.memLp g).comp_measurePreserving hmp_neg
    exact (Lp.memLp f).integrable_mul hg_neg
  have hint_f_pos_g : Integrable (fun x => f (x + v) * g x)
      (volume.restrict (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E)))) :=
    ((Lp.memLp f).comp_measurePreserving hmp).integrable_mul (Lp.memLp g)
  have hshift : ∫ x in (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))),
        f x * g (x + (-v)) =
      ∫ x in (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))), f (x + v) * g x := by
    have h := hmp.integral_comp' (g := fun x => f x * g (x + (-v)))
    simpa only [MeasurableEquiv.coe_addRight, v, add_neg_cancel_right] using h.symm
  have hL : ∫ x in (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))),
        f x * lpTangentialDiffQuot τ (-h) g x =
      (-h)⁻¹ * ((∫ x in (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))),
          f x * g (x + (-v))) -
        ∫ x in (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))), f x * g x) := by
    rw [← integral_sub hint_fg_neg hint_fg, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_lpTangentialDiffQuot_ae τ (-h) g] with x hx
    rw [hx, hnegv]; ring
  have hR : ∫ x in (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))),
        lpTangentialDiffQuot τ h f x * g x =
      h⁻¹ * ((∫ x in (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))), f (x + v) * g x) -
        ∫ x in (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))), f x * g x) := by
    rw [← integral_sub hint_f_pos_g hint_fg, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_lpTangentialDiffQuot_ae τ h f] with x hx
    rw [hx]; ring
  rw [hL, hR, hshift, inv_neg]
  ring

/-- Tangential difference-quotient bound on `W^{1,2}(H)` (without zero boundary values), obtained
by even reflection across `{t = 0}`. -/
theorem norm_value_tangential_differenceQuotient_le (τ : E) (t : ℝ)
    (u : W1p (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) 0) 2) :
    ‖W1p.value (W1p.differenceQuotient le_rfl (WithLp.toLp 2 ((0 : ℝ), τ)) t
      (mapsTo_tangential_normalHalfSpace τ t) u)‖ ≤
      2 * ‖τ‖ * ‖W1p.gradient u‖ := by
  let H : Opens (WithLp 2 (ℝ × E)) := normalHalfSpace (E := E) 0
  let v := WithLp.toLp 2 ((0 : ℝ), τ)
  let U : W1p (volume : Measure (WithLp 2 (ℝ × E))) ⊤ 2 := W1p.extendByReflectionL 0 u
  have hH_meas : MeasurableSet (H : Set (WithLp 2 (ℝ × E))) := H.isOpen.measurableSet
  have hvalU : W1p.value U =ᵐ[volume.restrict (H : Set (WithLp 2 (ℝ × E)))] W1p.value u := by
    filter_upwards [ae_restrict_of_ae (W1p.value_extendByReflectionL_ae 0 u),
      ae_restrict_mem hH_meas] with x hx hxH
    have href : normalReflection E 0 x ∉ (H : Set (WithLp 2 (ℝ × E))) := by
      rw [SetLike.mem_coe, mem_normalHalfSpace] at hxH ⊢
      rw [normalReflection_apply]
      change 0 < x.fst at hxH
      change ¬ (0 < 2 * 0 - x.fst)
      linarith
    rw [hx, indicator_of_mem hxH, indicator_of_notMem href, add_zero]
  let DU := W1p.differenceQuotient le_rfl v t (Set.mapsTo_univ (· + t • v) _) U
  let Du := W1p.differenceQuotient le_rfl v t (mapsTo_tangential_normalHalfSpace τ t) u
  have hDU_norm : ‖W1p.value DU‖ ≤ ‖v‖ * ‖W1p.gradient U‖ :=
    W1p.norm_value_differenceQuotient_le ENNReal.ofNat_ne_top v t U
  have hv_norm : ‖v‖ = ‖τ‖ := by simp [v]
  have hDu_le_DU : ‖W1p.value Du‖ ≤ ‖W1p.value DU‖ := by
    have hsmul : t • v = WithLp.toLp 2 ((0 : ℝ), t • τ) := by
      apply WithLp.ofLp_injective; simp [v]
    have hmp := measurePreserving_tangential_normalHalfSpace τ t
    have hae : (W1p.value Du : WithLp 2 (ℝ × E) → ℝ) =ᵐ[volume.restrict (H : Set _)]
        (W1p.value DU : WithLp 2 (ℝ × E) → ℝ) := by
      filter_upwards [W1p.value_differenceQuotient_ae le_rfl v t
          (mapsTo_tangential_normalHalfSpace τ t) u,
        ae_restrict_of_ae_restrict_of_subset
          (SetLike.coe_subset_coe.mpr (le_top : H ≤ ⊤))
          (W1p.value_differenceQuotient_ae le_rfl v t (Set.mapsTo_univ (· + t • v) _) U),
        hvalU, hmp.quasiMeasurePreserving.ae_eq_comp hvalU] with x h1 h2 h3 h4
      rw [h1, h2, h3, hsmul]
      simp only [Function.comp_apply, MeasurableEquiv.coe_addRight] at h4
      rw [h4]
    rw [Lp.norm_def, Lp.norm_def]
    refine ENNReal.toReal_mono (Lp.eLpNorm_ne_top _) ?_
    calc eLpNorm (W1p.value Du : WithLp 2 (ℝ × E) → ℝ) 2 (volume.restrict (H : Set _))
        = eLpNorm (W1p.value DU : WithLp 2 (ℝ × E) → ℝ) 2 (volume.restrict (H : Set _)) :=
          eLpNorm_congr_ae hae
      _ ≤ eLpNorm (W1p.value DU : WithLp 2 (ℝ × E) → ℝ) 2
          (volume.restrict ((⊤ : Opens (WithLp 2 (ℝ × E))) : Set _)) :=
          eLpNorm_mono_measure _
            (Measure.restrict_mono (SetLike.coe_subset_coe.mpr (le_top : H ≤ ⊤)) le_rfl)
  have hgradU_le : ‖W1p.gradient U‖ ≤ 2 * ‖W1p.gradient u‖ := by
    have hgrad_ae := W1p.gradient_extendByReflectionL_ae 0 u
    have htop : volume.restrict ((⊤ : Opens (WithLp 2 (ℝ × E))) : Set (WithLp 2 (ℝ × E))) =
        volume := by simp
    have h1 : MemLp (fun x => (H : Set (WithLp 2 (ℝ × E))).indicator (W1p.gradient u) x)
        2 volume :=
      (memLp_indicator_iff_restrict hH_meas.nullMeasurableSet).2 (Lp.memLp (W1p.gradient u))
    have href_mp : MeasurePreserving (normalReflection E 0) volume volume :=
      measurePreserving_normalReflection 0
    have h1_ref : AEStronglyMeasurable
        (fun x => (H : Set (WithLp 2 (ℝ × E))).indicator (W1p.gradient u) (normalReflection E 0 x))
        volume :=
      (h1.comp_measurePreserving href_mp).aestronglyMeasurable
    have h2_aesm : AEStronglyMeasurable (fun x => normalLinearReflection E
        ((H : Set (WithLp 2 (ℝ × E))).indicator (W1p.gradient u) (normalReflection E 0 x)))
        volume :=
      (normalLinearReflection E).continuous.comp_aestronglyMeasurable h1_ref
    have hnormU : eLpNorm (W1p.gradient U : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E)) 2
        (volume.restrict ((⊤ : Opens (WithLp 2 (ℝ × E))) : Set (WithLp 2 (ℝ × E)))) =
        eLpNorm (W1p.gradient U : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E)) 2 volume := by
      congr 1
    rw [Lp.norm_def, hnormU, eLpNorm_congr_ae hgrad_ae]
    have htri := eLpNorm_add_le
      (f := fun x => (H : Set (WithLp 2 (ℝ × E))).indicator (W1p.gradient u) x)
      (g := fun x => normalLinearReflection E
        ((H : Set (WithLp 2 (ℝ × E))).indicator (W1p.gradient u) (normalReflection E 0 x)))
      (p := 2) (μ := volume) (by norm_num)
    have he1 : eLpNorm (fun x => (H : Set (WithLp 2 (ℝ × E))).indicator (W1p.gradient u) x) 2
        volume = eLpNorm (W1p.gradient u : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E)) 2
          (volume.restrict (H : Set _)) :=
      eLpNorm_indicator_eq_eLpNorm_restrict hH_meas.nullMeasurableSet
    have he2 : eLpNorm (fun x => normalLinearReflection E
        ((H : Set (WithLp 2 (ℝ × E))).indicator (W1p.gradient u) (normalReflection E 0 x)))
        2 volume =
        eLpNorm (W1p.gradient u : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E)) 2
          (volume.restrict (H : Set _)) := by
      have hiso : eLpNorm (fun x => normalLinearReflection E
          ((H : Set (WithLp 2 (ℝ × E))).indicator (W1p.gradient u) (normalReflection E 0 x)))
          2 volume =
          eLpNorm (fun x => (H : Set (WithLp 2 (ℝ × E))).indicator (W1p.gradient u)
            (normalReflection E 0 x)) 2 volume :=
        eLpNorm_congr_norm_ae h2_aesm h1_ref
          (Eventually.of_forall fun x => (normalLinearReflection E).norm_map _)
      rw [hiso,
        show (fun x => (H : Set (WithLp 2 (ℝ × E))).indicator (W1p.gradient u)
          (normalReflection E 0 x)) =
          (fun x => (H : Set (WithLp 2 (ℝ × E))).indicator (W1p.gradient u) x) ∘
            normalReflection E 0 from rfl,
        eLpNorm_comp_measurePreserving h1.aestronglyMeasurable href_mp, he1]
    have hsum_le : eLpNorm (fun x => (H : Set _).indicator (W1p.gradient u) x +
        normalLinearReflection E ((H : Set _).indicator (W1p.gradient u) (normalReflection E 0 x)))
        2 volume ≤
        2 * eLpNorm (W1p.gradient u : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E)) 2
          (volume.restrict (H : Set _)) := by
      calc _ ≤ _ := htri
        _ = eLpNorm (W1p.gradient u : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E)) 2
              (volume.restrict (H : Set _)) +
            eLpNorm (W1p.gradient u : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E)) 2
              (volume.restrict (H : Set _)) := by rw [he1, he2]
        _ = 2 * eLpNorm (W1p.gradient u : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E)) 2
              (volume.restrict (H : Set _)) := by rw [two_mul]
    calc (eLpNorm _ 2 volume).toReal
        ≤ (2 * eLpNorm (W1p.gradient u : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E)) 2
            (volume.restrict (H : Set _))).toReal :=
          ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) (Lp.eLpNorm_ne_top _)) hsum_le
      _ = 2 * ‖W1p.gradient u‖ := by
          rw [ENNReal.toReal_mul, ← Lp.norm_def]; simp
  calc ‖W1p.value Du‖ ≤ ‖W1p.value DU‖ := hDu_le_DU
    _ ≤ ‖v‖ * ‖W1p.gradient U‖ := hDU_norm
    _ = ‖τ‖ * ‖W1p.gradient U‖ := by rw [hv_norm]
    _ ≤ ‖τ‖ * (2 * ‖W1p.gradient u‖) := mul_le_mul_of_nonneg_left hgradU_le (norm_nonneg τ)
    _ = 2 * ‖τ‖ * ‖W1p.gradient u‖ := by ring

private theorem setIntegral_halfSpace_product_ibp_testFunction (a : ℝ)
    (u : W1p (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) a) 2)
    (v : WithLp 2 (ℝ × E)) (ψ : 𝓓((⊤ : Opens (WithLp 2 (ℝ × E))), ℝ)) :
    ∫ x in normalHalfSpace (E := E) a,
        (⟪v, W1p.gradient u x⟫_ℝ *
            W1p.value (W1p.restrictL (le_top : normalHalfSpace (E := E) a ≤ ⊤)
              (W1p.ofTestFunctionₗ volume ⊤ 2 ψ)) x +
          W1p.value u x *
            ⟪v, W1p.gradient (W1p.restrictL (le_top : normalHalfSpace (E := E) a ≤ ⊤)
              (W1p.ofTestFunctionₗ volume ⊤ 2 ψ)) x⟫_ℝ) =
      -(v.fst * ∫ y : E, W1p.halfSpaceTrace ENNReal.ofNat_ne_top a u y *
        W1p.hyperplaneTrace ENNReal.ofNat_ne_top a (W1p.ofTestFunctionₗ volume ⊤ 2 ψ) y) := by
  let μH : Measure (WithLp 2 (ℝ × E)) :=
    volume.restrict (normalHalfSpace (E := E) a : Set (WithLp 2 (ℝ × E)))
  have hψ1 : ContDiff ℝ 1 (ψ : WithLp 2 (ℝ × E) → ℝ) := ψ.contDiff.of_le (by simp)
  have hgg := W1p.setIntegral_fderiv_mul_value_add_mul_inner_gradient ENNReal.ofNat_ne_top a u
    hψ1 ψ.hasCompactSupport v
  have hrv : (W1p.value (W1p.restrictL (le_top : normalHalfSpace (E := E) a ≤ ⊤)
      (W1p.ofTestFunctionₗ volume ⊤ 2 ψ)) : WithLp 2 (ℝ × E) → ℝ) =ᵐ[μH]
      (ψ : WithLp 2 (ℝ × E) → ℝ) :=
    (W1p.value_restrictL_ae (le_top : normalHalfSpace (E := E) a ≤ ⊤)
      (W1p.ofTestFunctionₗ volume ⊤ 2 ψ)).trans
      (ae_restrict_of_ae (W1p.value_ofTestFunctionₗ_top_ae (mu := volume) (p := 2) ψ))
  have hrg : (W1p.gradient (W1p.restrictL (le_top : normalHalfSpace (E := E) a ≤ ⊤)
      (W1p.ofTestFunctionₗ volume ⊤ 2 ψ)) : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E)) =ᵐ[μH]
      fun x => gradient (ψ : WithLp 2 (ℝ × E) → ℝ) x :=
    (W1p.gradient_restrictL_ae (le_top : normalHalfSpace (E := E) a ≤ ⊤)
      (W1p.ofTestFunctionₗ volume ⊤ 2 ψ)).trans
      (ae_restrict_of_ae (W1p.gradient_ofTestFunctionₗ_top_ae (mu := volume) (p := 2) ψ))
  have hLHS : ∫ x in normalHalfSpace (E := E) a,
      (⟪v, W1p.gradient u x⟫_ℝ * W1p.value (W1p.restrictL (le_top : normalHalfSpace (E := E) a ≤ ⊤)
        (W1p.ofTestFunctionₗ volume ⊤ 2 ψ)) x +
      W1p.value u x * ⟪v, W1p.gradient (W1p.restrictL (le_top : normalHalfSpace (E := E) a ≤ ⊤)
        (W1p.ofTestFunctionₗ volume ⊤ 2 ψ)) x⟫_ℝ) =
      ∫ x in normalHalfSpace (E := E) a, (fderiv ℝ (ψ : WithLp 2 (ℝ × E) → ℝ) x v * W1p.value u x +
        (ψ : WithLp 2 (ℝ × E) → ℝ) x * ⟪v, W1p.gradient u x⟫_ℝ) := by
    refine integral_congr_ae ?_
    filter_upwards [hrv, hrg] with x h1 h2
    rw [h1, h2, real_inner_comm (gradient (ψ : WithLp 2 (ℝ × E) → ℝ) x) v, inner_gradient_left]
    ring
  have hRHS : ∫ y : E, W1p.halfSpaceTrace ENNReal.ofNat_ne_top a u y *
      W1p.hyperplaneTrace ENNReal.ofNat_ne_top a (W1p.ofTestFunctionₗ volume ⊤ 2 ψ) y =
      ∫ y : E, W1p.halfSpaceTrace ENNReal.ofNat_ne_top a u y *
        (ψ : WithLp 2 (ℝ × E) → ℝ) (WithLp.toLp 2 (a, y)) := by
    refine integral_congr_ae ?_
    filter_upwards [W1p.hyperplaneTrace_ofTestFunction_apply_ae (p := 2) ENNReal.ofNat_ne_top a ψ]
      with y hy
    rw [hy]
  rw [hLHS, hRHS]
  exact hgg

/-- **Product Gauss--Green formula on a half-space** for two `W^{1,2}(H)` functions:
`∫_H (⟪v, ∇u⟫ · w + u · ⟪v, ∇w⟫) = -v.fst * ∫_E (Tr u)(y) (Tr w)(y) dy`. -/
theorem setIntegral_halfSpace_product_ibp (a : ℝ)
    (u w : W1p (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) a) 2)
    (v : WithLp 2 (ℝ × E)) :
    ∫ x in normalHalfSpace (E := E) a,
        (⟪v, W1p.gradient u x⟫_ℝ * W1p.value w x + W1p.value u x * ⟪v, W1p.gradient w x⟫_ℝ) =
      -(v.fst * ∫ y : E, W1p.halfSpaceTrace ENNReal.ofNat_ne_top a u y *
        W1p.halfSpaceTrace ENNReal.ofNat_ne_top a w y) := by
  suffices htop : ∀ W' : W1p (volume : Measure (WithLp 2 (ℝ × E))) ⊤ 2,
      ∫ x in normalHalfSpace (E := E) a,
        (⟪v, W1p.gradient u x⟫_ℝ *
            W1p.value (W1p.restrictL (le_top : normalHalfSpace (E := E) a ≤ ⊤) W') x +
          W1p.value u x *
            ⟪v, W1p.gradient (W1p.restrictL (le_top : normalHalfSpace (E := E) a ≤ ⊤) W') x⟫_ℝ) =
      -(v.fst * ∫ y : E, W1p.halfSpaceTrace ENNReal.ofNat_ne_top a u y *
        W1p.hyperplaneTrace ENNReal.ofNat_ne_top a W' y) by
    simpa only [W1p.restrictL_extendByReflectionL, ← W1p.halfSpaceTrace_apply] using
      htop (W1p.extendByReflectionL a w)
  intro W'
  let μH : Measure (WithLp 2 (ℝ × E)) :=
    volume.restrict (normalHalfSpace (E := E) a : Set (WithLp 2 (ℝ × E)))
  let gv : Lp ℝ 2 μH := (innerSL ℝ v).compLpL 2 μH (W1p.gradient u)
  let L₁ : W1p (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) a) 2 →L[ℝ] ℝ :=
    (innerSL ℝ gv).comp
      (W1p.value (mu := volume) (Omega := normalHalfSpace (E := E) a) (p := 2)) +
    (innerSL ℝ (W1p.value u)).comp
      (((innerSL ℝ v).compLpL 2 μH).comp
        (W1p.gradient (mu := volume) (Omega := normalHalfSpace (E := E) a) (p := 2)))
  have hL₁ : ∀ z : W1p (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) a) 2,
      ∫ x in normalHalfSpace (E := E) a, (⟪v, W1p.gradient u x⟫_ℝ * W1p.value z x +
        W1p.value u x * ⟪v, W1p.gradient z x⟫_ℝ) = L₁ z := fun z => by
    have hLz : L₁ z = ⟪gv, W1p.value z⟫_ℝ +
        ⟪W1p.value u, ((innerSL ℝ v).compLpL 2 μH) (W1p.gradient z)⟫_ℝ := by
      simp only [L₁, add_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply]
    have hint1 : Integrable (fun x => W1p.value z x * gv x) μH :=
      (Lp.memLp (W1p.value z)).integrable_mul (Lp.memLp gv)
    have hint2 : Integrable
        (fun x => (((innerSL ℝ v).compLpL 2 μH) (W1p.gradient z)) x * W1p.value u x) μH :=
      (Lp.memLp _).integrable_mul (Lp.memLp (W1p.value u))
    rw [hLz, L2.inner_def, L2.inner_def]
    simp only [RCLike.inner_apply, conj_trivial]
    rw [← integral_add hint1 hint2]
    refine integral_congr_ae ?_
    filter_upwards [(innerSL ℝ v).coeFn_compLpL (μ := μH) (W1p.gradient u),
      (innerSL ℝ v).coeFn_compLpL (μ := μH) (W1p.gradient z)] with x hx1 hx2
    have hx1' : gv x = ⟪v, W1p.gradient u x⟫_ℝ := hx1
    have hx2' : (((innerSL ℝ v).compLpL 2 μH) (W1p.gradient z)) x = ⟪v, W1p.gradient z x⟫_ℝ := hx2
    rw [hx1', hx2']
    ring
  let L₂ : W1p (volume : Measure (WithLp 2 (ℝ × E))) ⊤ 2 →L[ℝ] ℝ :=
    (-v.fst) • ((innerSL ℝ (W1p.halfSpaceTrace ENNReal.ofNat_ne_top a u)).comp
      (W1p.hyperplaneTrace ENNReal.ofNat_ne_top a))
  have hL₂ : ∀ W₀ : W1p (volume : Measure (WithLp 2 (ℝ × E))) ⊤ 2,
      -(v.fst * ∫ y : E, W1p.halfSpaceTrace ENNReal.ofNat_ne_top a u y *
        W1p.hyperplaneTrace ENNReal.ofNat_ne_top a W₀ y) = L₂ W₀ := fun W₀ => by
    have hL₂' : L₂ W₀ = (-v.fst) * ⟪W1p.halfSpaceTrace ENNReal.ofNat_ne_top a u,
        W1p.hyperplaneTrace ENNReal.ofNat_ne_top a W₀⟫_ℝ := by
      simp only [L₂, smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply, smul_eq_mul]
    rw [hL₂', L2.inner_def]
    simp only [RCLike.inner_apply, conj_trivial, neg_mul]
    congr 2
    refine integral_congr_ae (.of_forall fun y => mul_comm _ _)
  have hEq : L₁.comp (W1p.restrictL (le_top : normalHalfSpace (E := E) a ≤ ⊤)) = L₂ := by
    ext W₀
    refine (W1p.denseRange_ofTestFunctionₗ_top (mu := volume) (p := 2)
      ENNReal.ofNat_ne_top).induction_on W₀
      (isClosed_eq (L₁.comp (W1p.restrictL (le_top : normalHalfSpace (E := E) a ≤ ⊤))).continuous
        L₂.continuous)
      fun ψ =>
        (hL₁ _).symm.trans ((setIntegral_halfSpace_product_ibp_testFunction a u v ψ).trans (hL₂ _))
  exact (hL₁ _).trans ((congrArg (fun T => T W') hEq).trans (hL₂ _).symm)

/-- **Elementary Neumann boundary traction difference-quotient bound** on `H = normalHalfSpace 0`:
for any `g, w ∈ H¹(H)`, tangential direction `τ ∈ E`, and step `h ∈ ℝ`,
`|∫_E (Tr g) · (Tr (D_τ^{-h} w))| ≤ 4 ‖τ‖ ‖∇g‖_{L²(H)} ‖∇w‖_{L²(H)}`. -/
theorem abs_integral_halfSpaceTrace_mul_differenceQuotient_le (τ : E) (h : ℝ)
    (g w : W1p (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) 0) 2) :
    |∫ y : E, W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0 g y *
        W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0
          (W1p.differenceQuotient le_rfl (WithLp.toLp 2 ((0 : ℝ), τ)) (-h)
            (mapsTo_tangential_normalHalfSpace τ (-h)) w) y| ≤
      4 * ‖τ‖ * ‖W1p.gradient g‖ * ‖W1p.gradient w‖ := by
  let μH : Measure (WithLp 2 (ℝ × E)) :=
    volume.restrict (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E)))
  let e₀ : WithLp 2 (ℝ × E) := WithLp.toLp 2 (1, (0 : E))
  let Dw := W1p.differenceQuotient le_rfl (WithLp.toLp 2 ((0 : ℝ), τ)) (-h)
    (mapsTo_tangential_normalHalfSpace τ (-h)) w
  let Dg := W1p.differenceQuotient le_rfl (WithLp.toLp 2 ((0 : ℝ), τ)) h
    (mapsTo_tangential_normalHalfSpace τ h) g
  have hibp := setIntegral_halfSpace_product_ibp 0 g Dw e₀
  have he0_fst : e₀.fst = 1 := rfl
  rw [he0_fst, one_mul] at hibp
  have he0_norm : ‖e₀‖ = 1 := by simp [e₀]
  let dtg : Lp ℝ 2 μH := (innerSL ℝ e₀).compLpL 2 μH (W1p.gradient g)
  let dtDw : Lp ℝ 2 μH := (innerSL ℝ e₀).compLpL 2 μH (W1p.gradient Dw)
  let dtw : Lp ℝ 2 μH := (innerSL ℝ e₀).compLpL 2 μH (W1p.gradient w)
  have htr_eq : ∫ y : E, W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0 g y *
      W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0 Dw y =
      -((∫ x in normalHalfSpace (E := E) 0, ⟪e₀, W1p.gradient g x⟫_ℝ * W1p.value Dw x) +
        (∫ x in normalHalfSpace (E := E) 0, W1p.value g x * ⟪e₀, W1p.gradient Dw x⟫_ℝ)) := by
    have hdg_lp : MemLp (fun x => ⟪e₀, W1p.gradient g x⟫_ℝ) 2 μH :=
      (Lp.memLp dtg).ae_eq ((innerSL ℝ e₀).coeFn_compLpL (μ := μH) (W1p.gradient g))
    have hdDw_lp : MemLp (fun x => ⟪e₀, W1p.gradient Dw x⟫_ℝ) 2 μH :=
      (Lp.memLp dtDw).ae_eq ((innerSL ℝ e₀).coeFn_compLpL (μ := μH) (W1p.gradient Dw))
    have hi1 : Integrable (fun x => ⟪e₀, W1p.gradient g x⟫_ℝ * W1p.value Dw x) μH :=
      hdg_lp.integrable_mul (Lp.memLp (W1p.value Dw))
    have hi2 : Integrable (fun x => W1p.value g x * ⟪e₀, W1p.gradient Dw x⟫_ℝ) μH :=
      (Lp.memLp (W1p.value g)).integrable_mul hdDw_lp
    rw [← integral_add hi1 hi2, hibp, neg_neg]
  have hterm2 : ∫ x in normalHalfSpace (E := E) 0, W1p.value g x * ⟪e₀, W1p.gradient Dw x⟫_ℝ =
      -∫ x in normalHalfSpace (E := E) 0, W1p.value Dg x * dtw x := by
    have h1 : ∫ x in normalHalfSpace (E := E) 0, W1p.value g x * ⟪e₀, W1p.gradient Dw x⟫_ℝ =
        ∫ x in normalHalfSpace (E := E) 0, W1p.value g x * lpTangentialDiffQuot τ (-h) dtw x := by
      have hmp_neg := measurePreserving_tangential_normalHalfSpace τ (-h)
      have hsmul_eq : (-h) • WithLp.toLp 2 ((0 : ℝ), τ) = WithLp.toLp 2 ((0 : ℝ), (-h) • τ) := by
        apply WithLp.ofLp_injective; simp
      refine integral_congr_ae ?_
      filter_upwards [W1p.gradient_differenceQuotient_ae le_rfl (WithLp.toLp 2 ((0 : ℝ), τ)) (-h)
          (mapsTo_tangential_normalHalfSpace τ (-h)) w,
        coeFn_lpTangentialDiffQuot_ae τ (-h) dtw,
        (innerSL ℝ e₀).coeFn_compLpL (μ := μH) (W1p.gradient w),
        hmp_neg.quasiMeasurePreserving.ae_eq_comp
          ((innerSL ℝ e₀).coeFn_compLpL (μ := μH) (W1p.gradient w))] with x hgd hdq htw htw_s
      simp only [innerSL_apply_apply] at htw
      simp only [Function.comp_apply, MeasurableEquiv.coe_addRight, innerSL_apply_apply] at htw_s
      rw [hgd, hdq, hsmul_eq, inner_smul_right, inner_sub_right, htw, htw_s]
    have h2 : ∫ x in normalHalfSpace (E := E) 0, lpTangentialDiffQuot τ h (W1p.value g) x * dtw x =
        ∫ x in normalHalfSpace (E := E) 0, W1p.value Dg x * dtw x := by
      have hsmul_eq : h • WithLp.toLp 2 ((0 : ℝ), τ) = WithLp.toLp 2 ((0 : ℝ), h • τ) := by
        apply WithLp.ofLp_injective; simp
      refine integral_congr_ae ?_
      filter_upwards [coeFn_lpTangentialDiffQuot_ae τ h (W1p.value g),
        W1p.value_differenceQuotient_ae le_rfl (WithLp.toLp 2 ((0 : ℝ), τ)) h
          (mapsTo_tangential_normalHalfSpace τ h) g] with x h1 h2
      rw [h1, h2, hsmul_eq]
    rw [h1, setIntegral_mul_lpTangentialDiffQuot τ h (W1p.value g) dtw, h2]
  have hterm1 : ∫ x in normalHalfSpace (E := E) 0, ⟪e₀, W1p.gradient g x⟫_ℝ * W1p.value Dw x =
      ∫ x in normalHalfSpace (E := E) 0, dtg x * W1p.value Dw x := by
    refine integral_congr_ae ?_
    filter_upwards [(innerSL ℝ e₀).coeFn_compLpL (μ := μH) (W1p.gradient g)] with x hx
    rw [show dtg x = ⟪e₀, W1p.gradient g x⟫_ℝ from hx]
  have hnorm_tg : ‖dtg‖ ≤ ‖W1p.gradient g‖ := by
    calc ‖dtg‖ ≤ ‖(innerSL ℝ e₀).compLpL 2 μH‖ * ‖W1p.gradient g‖ :=
          ((innerSL ℝ e₀).compLpL 2 μH).le_opNorm (W1p.gradient g)
      _ ≤ ‖innerSL ℝ e₀‖ * ‖W1p.gradient g‖ :=
          mul_le_mul_of_nonneg_right (ContinuousLinearMap.norm_compLpL_le _) (norm_nonneg _)
      _ = ‖W1p.gradient g‖ := by rw [innerSL_apply_norm, he0_norm, one_mul]
  have hnorm_tw : ‖dtw‖ ≤ ‖W1p.gradient w‖ := by
    calc ‖dtw‖ ≤ ‖(innerSL ℝ e₀).compLpL 2 μH‖ * ‖W1p.gradient w‖ :=
          ((innerSL ℝ e₀).compLpL 2 μH).le_opNorm (W1p.gradient w)
      _ ≤ ‖innerSL ℝ e₀‖ * ‖W1p.gradient w‖ :=
          mul_le_mul_of_nonneg_right (ContinuousLinearMap.norm_compLpL_le _) (norm_nonneg _)
      _ = ‖W1p.gradient w‖ := by rw [innerSL_apply_norm, he0_norm, one_mul]
  have hcs1 : |∫ x in normalHalfSpace (E := E) 0, dtg x * W1p.value Dw x| ≤
      ‖dtg‖ * ‖W1p.value Dw‖ := by
    have h := abs_real_inner_le_norm (W1p.value Dw) dtg
    rw [L2.inner_def, mul_comm] at h
    simpa only [RCLike.inner_apply, conj_trivial] using h
  have hcs2 : |∫ x in normalHalfSpace (E := E) 0, W1p.value Dg x * dtw x| ≤
      ‖W1p.value Dg‖ * ‖dtw‖ := by
    have h := abs_real_inner_le_norm dtw (W1p.value Dg)
    rw [L2.inner_def, mul_comm] at h
    simpa only [RCLike.inner_apply, conj_trivial] using h
  have hDw : ‖W1p.value Dw‖ ≤ 2 * ‖τ‖ * ‖W1p.gradient w‖ :=
    norm_value_tangential_differenceQuotient_le τ (-h) w
  have hDg : ‖W1p.value Dg‖ ≤ 2 * ‖τ‖ * ‖W1p.gradient g‖ :=
    norm_value_tangential_differenceQuotient_le τ h g
  rw [htr_eq, hterm1, hterm2, abs_neg]
  calc |(∫ x in normalHalfSpace (E := E) 0, dtg x * W1p.value Dw x) +
          -(∫ x in normalHalfSpace (E := E) 0, W1p.value Dg x * dtw x)|
      ≤ |∫ x in normalHalfSpace (E := E) 0, dtg x * W1p.value Dw x| +
          |∫ x in normalHalfSpace (E := E) 0, W1p.value Dg x * dtw x| := by
        simpa [abs_neg] using abs_add_le
          (∫ x in normalHalfSpace (E := E) 0, dtg x * W1p.value Dw x)
          (-(∫ x in normalHalfSpace (E := E) 0, W1p.value Dg x * dtw x))
    _ ≤ ‖dtg‖ * ‖W1p.value Dw‖ + ‖W1p.value Dg‖ * ‖dtw‖ := add_le_add hcs1 hcs2
    _ ≤ ‖W1p.gradient g‖ * (2 * ‖τ‖ * ‖W1p.gradient w‖) +
          (2 * ‖τ‖ * ‖W1p.gradient g‖) * ‖W1p.gradient w‖ := by
        exact add_le_add
          (mul_le_mul hnorm_tg hDw (norm_nonneg _) (norm_nonneg _))
          (mul_le_mul hDg hnorm_tw (norm_nonneg _) (by positivity))
    _ = 4 * ‖τ‖ * ‖W1p.gradient g‖ * ‖W1p.gradient w‖ := by ring

end HalfSpaceIBP

end TauCeti.PDE

end
