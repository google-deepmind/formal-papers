/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.TwoPointBVP.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Canonical Boundary Basis and Green's Functions for Two-Point BVPs

Domain-agnostic Green's function theory for $n$-th order scalar linear two-point boundary value
problems $(L + M) u = \sigma$, $B u = h$ on compact intervals $[a, b]$ ($a < b$, $0 < n$).

## Main declarations

* Canonical boundary basis: `ODE.omegaBasis`, `ODE.contDiff_omegaBasis`,
  `ODE.isHomDiffSol_omegaBasis`, `ODE.evalWithin_omegaBasis`, `ODE.eval_omegaBasis`,
  `ODE.isLinearBVPSol_omegaBasis`, `ODE.linearCombination_omegaBasis_eqOn`.
* Scalar Cauchy kernel and explicit Green's function: `ODE.cauchyGreenKernel`,
  `ODE.continuous_cauchyGreenKernel`, `ODE.continuous_iteratedDeriv_cauchyGreenKernel`,
  `ODE.contDiff_cauchyGreenKernel_left`, `ODE.apply_cauchyGreenKernel`,
  `ODE.iteratedDeriv_cauchyGreenKernel_self_lt`, `ODE.iteratedDeriv_cauchyGreenKernel_self_top`,
  `ODE.twoPointGreen`, `ODE.continuousOn_twoPointGreen_lower`,
  `ODE.continuousOn_twoPointGreen_upper`, `ODE.continuousOn_twoPointGreen_of_two_le`.
* Characterization, uniqueness, and integral representation: `ODE.IsTwoPointGreen`,
  `ODE.isTwoPointGreen_twoPointGreen`, `ODE.IsTwoPointGreen.eqOn_twoPointGreen`,
  `ODE.existsUnique_twoPointGreen_iff_existsUnique_omega`,
  `ODE.contDiffOn_integral_twoPointGreen`, `ODE.integral_twoPointGreen_isLinearBVPSol`,
  `ODE.integral_isTwoPointGreen_isLinearBVPSol`, `ODE.integral_add_omegaBasis_isLinearBVPSol`.
* Concrete witness: `ODE.dirichletGreen`, `ODE.twoPointGreen_dirichlet_eq`,
  `ODE.isTwoPointGreen_dirichletGreen`.

## References

* Alberto Cabada, Lucía López-Somoza, Mouhcine Yousfi, *Green's function related to a n order
  linear differential equation coupled to arbitrary linear non local boundary conditions*,
  arXiv:2107.05006 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ContDiff Interval Matrix Topology

namespace ODE

private lemma continuous_fintype_sum {α E ι : Type*} [TopologicalSpace α]
    [TopologicalSpace E] [AddCommMonoid E] [ContinuousAdd E] [Fintype ι] (f : ι → α → E)
    (hf : ∀ i, Continuous (f i)) :
    Continuous (fun t ↦ ∑ i : ι, f i t) := by
  classical
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert j s hj ih =>
    simp_rw [Finset.sum_insert hj]
    exact (hf j).add ih

private lemma intervalIntegral_fintype_sum {ι : Type*} [Fintype ι] {f : ι → ℝ → ℝ}
    (a b : ℝ) (hf : ∀ i, IntervalIntegrable (f i) volume a b) :
    (∫ s in a..b, ∑ i : ι, f i s) = ∑ i : ι, ∫ s in a..b, f i s := by
  classical
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    simp_rw [Finset.sum_insert hj]
    have h := intervalIntegral.integral_add (hf j) (IntervalIntegrable.sum s fun i _ ↦ hf i)
    simpa [Finset.sum_apply, ih] using h

private lemma eval_sum_smul {a b : ℝ} {n : ℕ} (B : TwoPointBC a b n)
    (c : Fin n → ℝ) (f : Fin n → ℝ → ℝ) (hf : ∀ k, ContDiff ℝ n (f k)) :
    B.eval (fun t ↦ ∑ k : Fin n, c k * f k t) = ∑ k : Fin n, c k • B.eval (f k) := by
  have hfn : (fun t ↦ ∑ k : Fin n, c k * f k t) = ∑ k : Fin n, c k • f k := by
    ext t
    simp [Finset.sum_apply, smul_eq_mul]
  rw [hfn, B.eval_sum Finset.univ (fun k ↦ c k • f k)
    (fun k _ ↦ ((hf k).const_smul (c k)).contDiffAt)
    (fun k _ ↦ ((hf k).const_smul (c k)).contDiffAt)]
  refine Finset.sum_congr rfl fun k _ ↦ B.eval_smul (c k) (f k)

private lemma evalWithin_sum_smul {a b : ℝ} {n : ℕ} (hab : a < b) (B : TwoPointBC a b n)
    (c : Fin n → ℝ) (f : Fin n → ℝ → ℝ) (hf : ∀ k, ContDiffOn ℝ n (f k) (Set.Icc a b)) :
    B.evalWithin (fun t ↦ ∑ k : Fin n, c k * f k t) =
      ∑ k : Fin n, c k • B.evalWithin (f k) := by
  have hfn : (fun t ↦ ∑ k : Fin n, c k * f k t) = ∑ k : Fin n, c k • f k := by
    ext t
    simp [Finset.sum_apply, smul_eq_mul]
  rw [hfn, B.evalWithin_sum hab Finset.univ (fun k ↦ c k • f k)
    fun k _ ↦ (hf k).const_smul (c k)]
  refine Finset.sum_congr rfl fun k _ ↦ B.evalWithin_smul (c k) (f k)

/-! ### 1. Canonical Boundary Basis -/

section OmegaBasis

variable {a b : ℝ} {n : ℕ}

/-- The $i$-th canonical boundary basis function ($0 \le i < n$) for `(L, M, B)` on `[a, b]`,
defined via the inverse of the characteristic boundary matrix
`(B_r(ivpBasis L M c))_{r, c}` applied to `Pi.single i 1`. -/
noncomputable def omegaBasis (L : LinearDiffOp a b n) (M : ℝ) (B : TwoPointBC a b n)
    (i : Fin n) : ℝ → ℝ :=
  fun t ↦ ∑ k : Fin n,
    ((Matrix.of fun r c : Fin n ↦ B.eval (ivpBasis L M c) r)⁻¹ *ᵥ Pi.single i 1) k *
      ivpBasis L M k t

/-- Definitional formula for `ODE.omegaBasis`. -/
theorem omegaBasis_def (L : LinearDiffOp a b n) (M : ℝ) (B : TwoPointBC a b n) (i : Fin n) :
    omegaBasis L M B i = fun t ↦ ∑ k : Fin n,
      ((Matrix.of fun r c : Fin n ↦ B.eval (ivpBasis L M c) r)⁻¹ *ᵥ Pi.single i 1) k *
        ivpBasis L M k t :=
  rfl

/-- Pointwise evaluation of `ODE.omegaBasis`. -/
@[simp, grind =]
theorem omegaBasis_apply (L : LinearDiffOp a b n) (M : ℝ) (B : TwoPointBC a b n)
    (i : Fin n) (t : ℝ) :
    omegaBasis L M B i t = ∑ k : Fin n,
      ((Matrix.of fun r c : Fin n ↦ B.eval (ivpBasis L M c) r)⁻¹ *ᵥ Pi.single i 1) k *
        ivpBasis L M k t :=
  rfl

/-- Global $C^n(\mathbb{R}, \mathbb{R})$ regularity of `ODE.omegaBasis`. -/
theorem contDiff_omegaBasis (L : LinearDiffOp a b n) (M : ℝ) (B : TwoPointBC a b n) (i : Fin n) :
    ContDiff ℝ n (omegaBasis L M B i) :=
  ContDiff.sum fun k _ ↦ contDiff_const.mul (contDiff_ivpBasis L M k)

/-- Each canonical boundary basis function `ODE.omegaBasis L M B i` is a homogeneous solution on
`[a, b]`. -/
theorem isHomDiffSol_omegaBasis (L : LinearDiffOp a b n) (M : ℝ) (B : TwoPointBC a b n)
    (i : Fin n) :
    IsHomDiffSol L M (omegaBasis L M B i) := by
  have hsum : omegaBasis L M B i = ∑ k : Fin n,
      ((Matrix.of fun r c : Fin n ↦ B.eval (ivpBasis L M c) r)⁻¹ *ᵥ Pi.single i 1) k •
        ivpBasis L M k := by
    ext t
    simp [Finset.sum_apply, smul_eq_mul]
  rw [hsum]
  exact isHomDiffSol_sum Finset.univ _ fun k _ ↦
    isHomDiffSol_smul _ (isHomDiffSol_ivpBasis L M k)

/-- Under `ODE.HomBVPUnique L M B`, `B.eval (omegaBasis L M B i) = Pi.single i 1`. -/
theorem eval_omegaBasis {L : LinearDiffOp a b n} {M : ℝ} {B : TwoPointBC a b n}
    (huniq : HomBVPUnique L M B) (i : Fin n) :
    B.eval (omegaBasis L M B i) = Pi.single i 1 := by
  let ΦB : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun r c : Fin n ↦ B.eval (ivpBasis L M c) r
  have hdet : ΦB.det ≠ 0 := (homBVPUnique_iff_det_ne_zero L M B).mp huniq
  have hunit : IsUnit ΦB.det := isUnit_iff_ne_zero.mpr hdet
  let w : Fin n → ℝ := ΦB⁻¹ *ᵥ Pi.single i 1
  change B.eval (fun t ↦ ∑ k : Fin n, w k * ivpBasis L M k t) = Pi.single i 1
  rw [eval_sum_smul B w (ivpBasis L M) (contDiff_ivpBasis L M)]
  have hmul : (∑ k : Fin n, w k • B.eval (ivpBasis L M k)) = ΦB *ᵥ w := by
    ext r
    simp [ΦB, Matrix.mulVec, dotProduct, mul_comm]
  rw [hmul]
  simp only [w, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv ΦB hunit, Matrix.one_mulVec]

/-- Under `ODE.HomBVPUnique L M B`, `B.evalWithin (omegaBasis L M B i) = Pi.single i 1`. -/
@[simp, grind =]
theorem evalWithin_omegaBasis {L : LinearDiffOp a b n} {M : ℝ} {B : TwoPointBC a b n}
    (huniq : HomBVPUnique L M B) (i : Fin n) :
    B.evalWithin (omegaBasis L M B i) = Pi.single i 1 := by
  rw [B.evalWithin_eq_eval L.hab ((contDiff_omegaBasis L M B i).contDiffAt (x := a))
    ((contDiff_omegaBasis L M B i).contDiffAt (x := b)), eval_omegaBasis huniq i]

/-- Under `ODE.HomBVPUnique L M B`, `ODE.omegaBasis L M B i` solves the homogeneous ODE with unit
$i$-th boundary condition `Pi.single i 1`. -/
theorem isLinearBVPSol_omegaBasis {L : LinearDiffOp a b n} {M : ℝ} {B : TwoPointBC a b n}
    (huniq : HomBVPUnique L M B) (i : Fin n) :
    IsLinearBVPSol L M B 0 (Pi.single i 1) (omegaBasis L M B i) :=
  ⟨(isHomDiffSol_omegaBasis L M B i).1, fun t ht ↦ (isHomDiffSol_omegaBasis L M B i).2 t ht,
    evalWithin_omegaBasis huniq i⟩

/-- Expansion of any homogeneous solution `u` on `[a, b]` in the canonical boundary basis
`ODE.omegaBasis L M B` under `ODE.HomBVPUnique L M B`. -/
theorem linearCombination_omegaBasis_eqOn {L : LinearDiffOp a b n} {M : ℝ}
    {B : TwoPointBC a b n} (huniq : HomBVPUnique L M B) {u : ℝ → ℝ}
    (hu : IsHomDiffSol L M u) :
    Set.EqOn u (∑ i : Fin n, B.evalWithin u i • omegaBasis L M B i) (Set.Icc a b) := by
  let v : ℝ → ℝ := ∑ i : Fin n, B.evalWithin u i • omegaBasis L M B i
  have hv_sol : IsHomDiffSol L M v :=
    isHomDiffSol_sum Finset.univ _ fun i _ ↦
      isHomDiffSol_smul (B.evalWithin u i) (isHomDiffSol_omegaBasis L M B i)
  have hv_bc : B.evalWithin v = B.evalWithin u := by
    have hv_fn : v = fun t ↦ ∑ i : Fin n, B.evalWithin u i * omegaBasis L M B i t := by
      ext t
      simp [v, Finset.sum_apply, smul_eq_mul]
    rw [hv_fn, evalWithin_sum_smul L.hab B _ (omegaBasis L M B)
      fun i ↦ (contDiff_omegaBasis L M B i).contDiffOn]
    ext r
    simp [evalWithin_omegaBasis huniq, Pi.single_apply]
  have huv_sol : IsHomDiffSol L M (u - v) := isHomDiffSol_sub hu hv_sol
  have huv_bc : B.evalWithin (u - v) = 0 := by
    rw [B.evalWithin_sub L.hab hu.1 hv_sol.1, hv_bc, sub_self]
  have hzero := (homBVPUnique_iff L M B).mp huniq (u - v) huv_sol huv_bc
  intro t ht
  exact sub_eq_zero.mp (hzero ht)

end OmegaBasis

/-! ### 2. Scalar Cauchy Kernel and Explicit Two-Point Green's Function -/

section CauchyAndGreen

variable {a b : ℝ} {n : ℕ}

/-- Scalar Cauchy kernel $C_M(t, s)$ of $(L + M)$ on $\mathbb{R} \times \mathbb{R}$, defined as the
global homogeneous initial-value solution starting at $t_0 = s$ with Cauchy data
$e_{n-1} = (0, \dots, 0, 1)^T$. -/
noncomputable def cauchyGreenKernel (L : LinearDiffOp a b n) (M : ℝ) (t s : ℝ) : ℝ :=
  ivpSol L M 0 s (Pi.single ⟨n - 1, Nat.sub_lt L.hn Nat.one_pos⟩ 1) t

/-- Definitional formula for `ODE.cauchyGreenKernel`. -/
theorem cauchyGreenKernel_def (L : LinearDiffOp a b n) (M : ℝ) (t s : ℝ) :
    cauchyGreenKernel L M t s =
      ivpSol L M 0 s (Pi.single ⟨n - 1, Nat.sub_lt L.hn Nat.one_pos⟩ 1) t :=
  rfl

private lemma iteratedDeriv_cauchyGreenKernel_lt (L : LinearDiffOp a b n) (M : ℝ)
    {j : ℕ} (hj : j < n) (t s : ℝ) :
    iteratedDeriv j (fun τ ↦ cauchyGreenKernel L M τ s) t =
      (TauCeti.dysonSeriesLeft (companionOp L M) t
        (TauCeti.dysonSeries (-companionOp L M) s
          (Pi.single ⟨n - 1, Nat.sub_lt L.hn Nat.one_pos⟩ 1))) ⟨j, hj⟩ := by
  have h := iteratedDeriv_ivpSol_lt L M continuous_zero s
    (Pi.single ⟨n - 1, Nat.sub_lt L.hn Nat.one_pos⟩ 1) hj t
  simpa only [cauchyGreenKernel, Pi.zero_apply, zero_smul, map_zero,
    intervalIntegral.integral_zero, add_zero] using h

/-- Joint continuity of `(t, s) ↦ iteratedDeriv j (fun τ ↦ cauchyGreenKernel L M τ s) t` on
`ℝ × ℝ` for every `0 ≤ j ≤ n`. -/
theorem continuous_iteratedDeriv_cauchyGreenKernel (L : LinearDiffOp a b n) (M : ℝ)
    {j : ℕ} (hj : j ≤ n) :
    Continuous (fun p : ℝ × ℝ ↦ iteratedDeriv j (fun τ ↦ cauchyGreenKernel L M τ p.2) p.1) := by
  let eLast : Fin n → ℝ := Pi.single ⟨n - 1, Nat.sub_lt L.hn Nat.one_pos⟩ 1
  have hlt_cont : ∀ k : ℕ, (hk : k < n) →
      Continuous (fun p : ℝ × ℝ ↦ iteratedDeriv k (fun τ ↦ cauchyGreenKernel L M τ p.2) p.1) := by
    intro k hk
    have hfun : (fun p : ℝ × ℝ ↦ iteratedDeriv k (fun τ ↦ cauchyGreenKernel L M τ p.2) p.1) =
        fun p : ℝ × ℝ ↦ (TauCeti.dysonSeriesLeft (companionOp L M) p.1
          (TauCeti.dysonSeries (-companionOp L M) p.2 eLast)) ⟨k, hk⟩ :=
      funext fun p ↦ iteratedDeriv_cauchyGreenKernel_lt L M hk p.1 p.2
    rw [hfun]
    have hL : Continuous (fun p : ℝ × ℝ ↦ TauCeti.dysonSeriesLeft (companionOp L M) p.1) :=
      (TauCeti.continuous_dysonSeriesLeft (continuous_companionOp L M)).comp continuous_fst
    have hR : Continuous (fun p : ℝ × ℝ ↦ TauCeti.dysonSeries (-companionOp L M) p.2 eLast) :=
      ((TauCeti.continuous_dysonSeries (continuous_companionOp L M).neg).comp
        continuous_snd).clm_apply continuous_const
    exact (continuous_apply ⟨k, hk⟩).comp (hL.clm_apply hR)
  rcases lt_or_eq_of_le hj with hjlt | hjn
  · exact hlt_cont j hjlt
  · rw [hjn]
    have hfun : (fun p : ℝ × ℝ ↦ iteratedDeriv n (fun τ ↦ cauchyGreenKernel L M τ p.2) p.1) =
        fun p : ℝ × ℝ ↦
          -∑ k : Fin n, L.coeff k (Set.projIcc a b L.hab.le p.1) *
            iteratedDeriv k (fun τ ↦ cauchyGreenKernel L M τ p.2) p.1 -
          M * iteratedDeriv 0 (fun τ ↦ cauchyGreenKernel L M τ p.2) p.1 := by
      ext p
      have htop := iteratedDeriv_ivpSol_top L M continuous_zero p.2 eLast p.1
      simpa [cauchyGreenKernel] using htop
    rw [hfun]
    have hsum : Continuous (fun p : ℝ × ℝ ↦ ∑ k : Fin n,
        L.coeff k (Set.projIcc a b L.hab.le p.1) *
          iteratedDeriv k (fun τ ↦ cauchyGreenKernel L M τ p.2) p.1) :=
      continuous_fintype_sum _ fun k ↦
        (((L.coeff k).continuous.comp continuous_projIcc).comp continuous_fst).mul
          (hlt_cont k.val k.isLt)
    exact hsum.neg.sub (continuous_const.mul (hlt_cont 0 L.hn))

/-- Joint continuity of `(t, s) ↦ cauchyGreenKernel L M t s` on `ℝ × ℝ`. -/
theorem continuous_cauchyGreenKernel (L : LinearDiffOp a b n) (M : ℝ) :
    Continuous (fun p : ℝ × ℝ ↦ cauchyGreenKernel L M p.1 p.2) := by
  simpa using continuous_iteratedDeriv_cauchyGreenKernel L M (Nat.zero_le n)

/-- Global $C^n(\mathbb{R}, \mathbb{R})$ regularity of `t ↦ cauchyGreenKernel L M t s`. -/
theorem contDiff_cauchyGreenKernel_left (L : LinearDiffOp a b n) (M : ℝ) (s : ℝ) :
    ContDiff ℝ n (fun τ ↦ cauchyGreenKernel L M τ s) :=
  contDiff_ivpSol L M continuous_zero s _

/-- `t ↦ cauchyGreenKernel L M t s` solves `(L + M) u = 0` globally on `ℝ`. -/
theorem apply_cauchyGreenKernel (L : LinearDiffOp a b n) (M : ℝ) (t s : ℝ) :
    L.apply (fun τ ↦ cauchyGreenKernel L M τ s) t + M * cauchyGreenKernel L M t s = 0 :=
  apply_ivpSol L M continuous_zero s _ t

/-- `t ↦ cauchyGreenKernel L M t s` is a homogeneous solution of `(L + M) u = 0` on `[a, b]`. -/
theorem isHomDiffSol_cauchyGreenKernel_left (L : LinearDiffOp a b n) (M : ℝ) (s : ℝ) :
    IsHomDiffSol L M (fun τ ↦ cauchyGreenKernel L M τ s) :=
  isHomDiffSol_of_contDiff (contDiff_cauchyGreenKernel_left L M s) fun t _ ↦
    apply_cauchyGreenKernel L M t s

/-- Vanishing of lower-order diagonal derivatives `iteratedDeriv j (cauchyGreenKernel L M · s) s`
for `j < n - 1`. -/
@[simp]
theorem iteratedDeriv_cauchyGreenKernel_self_lt (L : LinearDiffOp a b n) (M : ℝ)
    {j : ℕ} (hj : j < n - 1) (s : ℝ) :
    iteratedDeriv j (fun τ ↦ cauchyGreenKernel L M τ s) s = 0 := by
  let j' : Fin n := ⟨j, by omega⟩
  have h := iteratedDeriv_ivpSol_initial L M continuous_zero s
    (Pi.single ⟨n - 1, Nat.sub_lt L.hn Nat.one_pos⟩ 1) j'
  have hne : j' ≠ ⟨n - 1, Nat.sub_lt L.hn Nat.one_pos⟩ := by
    intro heq
    have hval := congrArg Fin.val heq
    dsimp [j'] at hval
    omega
  simpa [cauchyGreenKernel, j', Pi.single_apply, hne] using h

/-- Unit jump diagonal derivative `iteratedDeriv (n - 1) (cauchyGreenKernel L M · s) s = 1`. -/
@[simp]
theorem iteratedDeriv_cauchyGreenKernel_self_top (L : LinearDiffOp a b n) (M : ℝ) (s : ℝ) :
    iteratedDeriv (n - 1) (fun τ ↦ cauchyGreenKernel L M τ s) s = 1 := by
  let j' : Fin n := ⟨n - 1, Nat.sub_lt L.hn Nat.one_pos⟩
  have h := iteratedDeriv_ivpSol_initial L M continuous_zero s (Pi.single j' 1) j'
  simpa [cauchyGreenKernel, j'] using h

/-- Explicit two-point Green's function $g_M(t, s)$ for `(L, M, B)` on `[a, b]`, defined via
`ODE.cauchyGreenKernel` and `ODE.omegaBasis`. -/
noncomputable def twoPointGreen (L : LinearDiffOp a b n) (M : ℝ) (B : TwoPointBC a b n)
    (t s : ℝ) : ℝ :=
  (if s ≤ t then cauchyGreenKernel L M t s else 0) -
    ∑ k : Fin n,
      (∑ j : Fin n, B.beta k j * iteratedDeriv j (fun τ ↦ cauchyGreenKernel L M τ s) b) *
        omegaBasis L M B k t

/-- Definitional formula for `ODE.twoPointGreen`. -/
theorem twoPointGreen_def (L : LinearDiffOp a b n) (M : ℝ) (B : TwoPointBC a b n)
    (t s : ℝ) :
    twoPointGreen L M B t s =
      (if s ≤ t then cauchyGreenKernel L M t s else 0) -
        ∑ k : Fin n,
          (∑ j : Fin n, B.beta k j * iteratedDeriv j (fun τ ↦ cauchyGreenKernel L M τ s) b) *
            omegaBasis L M B k t :=
  rfl

private noncomputable def twoPointGreenMinus (L : LinearDiffOp a b n) (M : ℝ)
    (B : TwoPointBC a b n) (t s : ℝ) : ℝ :=
  -∑ k : Fin n,
    (∑ j : Fin n, B.beta k j * iteratedDeriv j (fun τ ↦ cauchyGreenKernel L M τ s) b) *
      omegaBasis L M B k t

private noncomputable def twoPointGreenPlus (L : LinearDiffOp a b n) (M : ℝ)
    (B : TwoPointBC a b n) (t s : ℝ) : ℝ :=
  cauchyGreenKernel L M t s + twoPointGreenMinus L M B t s

private lemma twoPointGreen_eq_plus_of_le (L : LinearDiffOp a b n) (M : ℝ)
    (B : TwoPointBC a b n) {t s : ℝ} (h : s ≤ t) :
    twoPointGreen L M B t s = twoPointGreenPlus L M B t s := by
  simp [twoPointGreen, twoPointGreenPlus, twoPointGreenMinus, h, sub_eq_add_neg]

private lemma twoPointGreen_eq_minus_of_lt (L : LinearDiffOp a b n) (M : ℝ)
    (B : TwoPointBC a b n) {t s : ℝ} (h : t < s) :
    twoPointGreen L M B t s = twoPointGreenMinus L M B t s := by
  simp [twoPointGreen, twoPointGreenMinus, not_le.mpr h]

private lemma twoPointGreen_eq_minus_of_le_of_two_le (L : LinearDiffOp a b n) (M : ℝ)
    (B : TwoPointBC a b n) (hn : 2 ≤ n) {t s : ℝ} (h : t ≤ s) :
    twoPointGreen L M B t s = twoPointGreenMinus L M B t s := by
  rcases eq_or_lt_of_le h with rfl | hlt
  · have h0 : 0 < n - 1 := by omega
    have hC : cauchyGreenKernel L M t t = 0 := by
      simpa using iteratedDeriv_cauchyGreenKernel_self_lt L M h0 t
    rw [twoPointGreen_eq_plus_of_le L M B le_rfl, twoPointGreenPlus, hC, zero_add]
  · exact twoPointGreen_eq_minus_of_lt L M B hlt

private lemma continuous_twoPointGreenMinus (L : LinearDiffOp a b n) (M : ℝ)
    (B : TwoPointBC a b n) :
    Continuous (Function.uncurry (twoPointGreenMinus L M B)) := by
  refine Continuous.neg (continuous_fintype_sum _ fun k ↦ ?_)
  have h1 : Continuous (fun p : ℝ × ℝ ↦
      ∑ j : Fin n, B.beta k j * iteratedDeriv j (fun τ ↦ cauchyGreenKernel L M τ p.2) b) := by
    refine continuous_fintype_sum _ fun j ↦ continuous_const.mul ?_
    exact (continuous_iteratedDeriv_cauchyGreenKernel L M j.isLt.le).comp
      (continuous_const.prodMk continuous_snd)
  have h2 : Continuous (fun p : ℝ × ℝ ↦ omegaBasis L M B k p.1) :=
    (contDiff_omegaBasis L M B k).continuous.comp continuous_fst
  exact h1.mul h2

private lemma continuous_twoPointGreenPlus (L : LinearDiffOp a b n) (M : ℝ)
    (B : TwoPointBC a b n) :
    Continuous (Function.uncurry (twoPointGreenPlus L M B)) :=
  (continuous_cauchyGreenKernel L M).add (continuous_twoPointGreenMinus L M B)

private lemma contDiff_twoPointGreenMinus_left (L : LinearDiffOp a b n) (M : ℝ)
    (B : TwoPointBC a b n) (s : ℝ) :
    ContDiff ℝ n (fun t ↦ twoPointGreenMinus L M B t s) :=
  (ContDiff.sum fun k _ ↦ contDiff_const.mul (contDiff_omegaBasis L M B k)).neg

private lemma isHomDiffSol_twoPointGreenMinus (L : LinearDiffOp a b n) (M : ℝ)
    (B : TwoPointBC a b n) (s : ℝ) :
    IsHomDiffSol L M (fun t ↦ twoPointGreenMinus L M B t s) := by
  let c : Fin n → ℝ := fun k ↦
    ∑ j : Fin n, B.beta k j * iteratedDeriv j (fun τ ↦ cauchyGreenKernel L M τ s) b
  have hsum : (fun t ↦ twoPointGreenMinus L M B t s) = -∑ k : Fin n, c k • omegaBasis L M B k := by
    ext t
    simp [twoPointGreenMinus, c, Finset.sum_apply, smul_eq_mul]
  rw [hsum]
  exact isHomDiffSol_neg (isHomDiffSol_sum Finset.univ _
    fun k _ ↦ isHomDiffSol_smul (c k) (isHomDiffSol_omegaBasis L M B k))

private lemma eval_twoPointGreenMinus {L : LinearDiffOp a b n} {M : ℝ}
    {B : TwoPointBC a b n} (huniq : HomBVPUnique L M B) (s : ℝ) (i : Fin n) :
    B.eval (fun t ↦ twoPointGreenMinus L M B t s) i =
      -∑ j : Fin n, B.beta i j * iteratedDeriv j (fun τ ↦ cauchyGreenKernel L M τ s) b := by
  let c : Fin n → ℝ := fun k ↦
    ∑ j : Fin n, B.beta k j * iteratedDeriv j (fun τ ↦ cauchyGreenKernel L M τ s) b
  have hfn :
      (fun t ↦ twoPointGreenMinus L M B t s) = -fun t ↦ ∑ k : Fin n, c k * omegaBasis L M B k t :=
    rfl
  rw [hfn, B.eval_neg, eval_sum_smul B c (omegaBasis L M B) (contDiff_omegaBasis L M B)]
  simp [eval_omegaBasis huniq, Pi.single_apply, c]

/-- Joint continuity of `ODE.twoPointGreen` on the closed lower triangle
`{(t, s) ∈ [a, b] × [a, b] | s ≤ t}` for all `0 < n`. -/
theorem continuousOn_twoPointGreen_lower (L : LinearDiffOp a b n) (M : ℝ)
    (B : TwoPointBC a b n) :
    ContinuousOn (Function.uncurry (twoPointGreen L M B))
      {p : ℝ × ℝ | p.1 ∈ Set.Icc a b ∧ p.2 ∈ Set.Icc a b ∧ p.2 ≤ p.1} :=
  (continuous_twoPointGreenPlus L M B).continuousOn.congr
    fun _ hp ↦ twoPointGreen_eq_plus_of_le L M B hp.2.2

/-- Joint continuity of `ODE.twoPointGreen` on the strict upper triangle
`{(t, s) ∈ [a, b] × [a, b] | t < s}` for all `0 < n`. -/
theorem continuousOn_twoPointGreen_upper (L : LinearDiffOp a b n) (M : ℝ)
    (B : TwoPointBC a b n) :
    ContinuousOn (Function.uncurry (twoPointGreen L M B))
      {p : ℝ × ℝ | p.1 ∈ Set.Icc a b ∧ p.2 ∈ Set.Icc a b ∧ p.1 < p.2} :=
  (continuous_twoPointGreenMinus L M B).continuousOn.congr
    fun _ hp ↦ twoPointGreen_eq_minus_of_lt L M B hp.2.2

/-- Joint continuity of `ODE.twoPointGreen` on `[a, b] × [a, b]` when `2 ≤ n`. -/
theorem continuousOn_twoPointGreen_of_two_le (L : LinearDiffOp a b n) (M : ℝ)
    (B : TwoPointBC a b n) (hn : 2 ≤ n) :
    ContinuousOn (Function.uncurry (twoPointGreen L M B)) (Set.Icc a b ×ˢ Set.Icc a b) := by
  let F₁ : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 ≤ p.1}
  let F₂ : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 ≤ p.2}
  have hF₁ : IsClosed F₁ := isClosed_le continuous_snd continuous_fst
  have hF₂ : IsClosed F₂ := isClosed_le continuous_fst continuous_snd
  have hc₁ : ContinuousOn (Function.uncurry (twoPointGreen L M B)) F₁ :=
    (continuous_twoPointGreenPlus L M B).continuousOn.congr
      fun _ hp ↦ twoPointGreen_eq_plus_of_le L M B hp
  have hc₂ : ContinuousOn (Function.uncurry (twoPointGreen L M B)) F₂ :=
    (continuous_twoPointGreenMinus L M B).continuousOn.congr
      fun _ hp ↦ twoPointGreen_eq_minus_of_le_of_two_le L M B hn hp
  have huniv : ContinuousOn (Function.uncurry (twoPointGreen L M B)) Set.univ := by
    have hun : (Set.univ : Set (ℝ × ℝ)) = F₁ ∪ F₂ := by
      ext p
      simp [F₁, F₂, le_total]
    rw [hun]
    exact hc₁.union_of_isClosed hc₂ hF₁ hF₂
  exact huniv.mono (Set.subset_univ _)

end CauchyAndGreen

/-! ### 3. Green's Function Characterization, Uniqueness, and Integral Representation -/

section CharacterizationAndRepresentation

variable {a b : ℝ} {n : ℕ}

/-- Characterization of a Green's function `g : ℝ → ℝ → ℝ` for `(L, M, B)` on `[a, b]`:
joint continuity on the lower and strict upper triangles (and on all of `[a, b] × [a, b]` when
`2 ≤ n`), together with left/right $C^n$ homogeneous branches on `[a, s]` and `[s, b]` for every
interior point `s ∈ (a, b)` matching up to order `n - 2`, having unit jump at order `n - 1`, and
satisfying the homogeneous boundary conditions. -/
structure IsTwoPointGreen (L : LinearDiffOp a b n) (M : ℝ) (B : TwoPointBC a b n)
    (g : ℝ → ℝ → ℝ) : Prop where
  continuousOn_lower :
    ContinuousOn (Function.uncurry g)
      {p : ℝ × ℝ | p.1 ∈ Set.Icc a b ∧ p.2 ∈ Set.Icc a b ∧ p.2 ≤ p.1}
  continuousOn_upper :
    ContinuousOn (Function.uncurry g)
      {p : ℝ × ℝ | p.1 ∈ Set.Icc a b ∧ p.2 ∈ Set.Icc a b ∧ p.1 < p.2}
  continuousOn_of_two_le :
    2 ≤ n → ContinuousOn (Function.uncurry g) (Set.Icc a b ×ˢ Set.Icc a b)
  contDiffOn_right :
    ∀ s ∈ Set.Ioo a b, ContDiffOn ℝ n (fun t ↦ g t s) (Set.Icc s b)
  applyWithin_right :
    ∀ s ∈ Set.Ioo a b, ∀ t ∈ Set.Icc s b,
      L.applyWithin (fun τ ↦ g τ s) (Set.Icc s b) t + M * g t s = 0
  exists_leftBranch :
    ∀ s ∈ Set.Ioo a b,
      ∃ gMinus : ℝ → ℝ,
        ContDiffOn ℝ n gMinus (Set.Icc a s) ∧
        Set.EqOn (fun t ↦ g t s) gMinus (Set.Ico a s) ∧
        (∀ t ∈ Set.Icc a s, L.applyWithin gMinus (Set.Icc a s) t + M * gMinus t = 0) ∧
        (∀ j : ℕ, j < n - 1 →
          iteratedDerivWithin j (fun t ↦ g t s) (Set.Icc s b) s =
            iteratedDerivWithin j gMinus (Set.Icc a s) s) ∧
        (iteratedDerivWithin (n - 1) (fun t ↦ g t s) (Set.Icc s b) s -
          iteratedDerivWithin (n - 1) gMinus (Set.Icc a s) s = 1) ∧
        (∀ i : Fin n,
          ∑ j : Fin n,
            (B.alpha i j * iteratedDerivWithin j gMinus (Set.Icc a s) a +
             B.beta i j * iteratedDerivWithin j (fun t ↦ g t s) (Set.Icc s b) b) = 0)

private lemma iteratedDerivWithin_eqOn_of_inter_open {S₁ S₂ U : Set ℝ} (hU : IsOpen U)
    (hinter : S₁ ∩ U = S₂ ∩ U) (f : ℝ → ℝ) (k : ℕ) :
    Set.EqOn (iteratedDerivWithin k f S₁) (iteratedDerivWithin k f S₂) (S₁ ∩ U) := by
  induction k with
  | zero =>
    intro x _
    simp [iteratedDerivWithin_zero]
  | succ k ih =>
    intro x hx
    have hx₂ : x ∈ S₂ ∩ U := hinter ▸ hx
    have hset : S₁ =ᶠ[𝓝 x] S₂ :=
      Filter.eventuallyEqSet_iff.mpr (eventually_of_mem (hU.mem_nhds hx.2) fun y hy ↦
        ⟨fun hy₁ ↦ ((Set.ext_iff.mp hinter y).mp ⟨hy₁, hy⟩).1,
         fun hy₂ ↦ ((Set.ext_iff.mp hinter y).mpr ⟨hy₂, hy⟩).1⟩)
    have hev : iteratedDerivWithin k f S₁ =ᶠ[𝓝[S₂] x] iteratedDerivWithin k f S₂ :=
      eventually_of_mem (inter_mem_nhdsWithin S₂ (hU.mem_nhds hx₂.2))
        fun y hy ↦ ih (hinter.symm ▸ hy)
    rw [iteratedDerivWithin_succ, iteratedDerivWithin_succ, derivWithin_congr_set hset]
    exact hev.derivWithin_eq (ih hx)

private lemma iteratedDerivWithin_Icc_left_eq {a b : ℝ} (hab : a < b) {s : ℝ}
    (hs : s ∈ Set.Ioo a b) {h : ℝ → ℝ} (hh : ContDiffOn ℝ n h (Set.Icc a b))
    {t : ℝ} (ht : t ∈ Set.Icc a s) {j : ℕ} (hj : j ≤ n) :
    iteratedDerivWithin j h (Set.Icc a s) t = iteratedDerivWithin j h (Set.Icc a b) t := by
  rcases eq_or_lt_of_le ht.2 with hts | hts
  · rw [hts]
    have hAt : ContDiffAt ℝ n h s := hh.contDiffAt (Icc_mem_nhds hs.1 hs.2)
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hs.1)
        (hAt.of_le (by exact_mod_cast hj)) (right_mem_Icc.mpr hs.1.le),
      iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hab)
        (hAt.of_le (by exact_mod_cast hj)) (Ioo_subset_Icc_self hs)]
  · have hinter : Set.Icc a s ∩ Set.Iio s = Set.Icc a b ∩ Set.Iio s := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_Iio]
      exact ⟨fun ⟨⟨h1, _⟩, h3⟩ ↦ ⟨⟨h1, h3.le.trans hs.2.le⟩, h3⟩,
        fun ⟨⟨h1, _⟩, h3⟩ ↦ ⟨⟨h1, h3.le⟩, h3⟩⟩
    exact iteratedDerivWithin_eqOn_of_inter_open isOpen_Iio hinter h j ⟨ht, hts⟩

private lemma iteratedDerivWithin_Icc_right_eq {a b : ℝ} (hab : a < b) {s : ℝ}
    (hs : s ∈ Set.Ioo a b) {h : ℝ → ℝ} (hh : ContDiffOn ℝ n h (Set.Icc a b))
    {t : ℝ} (ht : t ∈ Set.Icc s b) {j : ℕ} (hj : j ≤ n) :
    iteratedDerivWithin j h (Set.Icc s b) t = iteratedDerivWithin j h (Set.Icc a b) t := by
  rcases eq_or_lt_of_le ht.1 with hst | hst
  · rw [← hst]
    have hAt : ContDiffAt ℝ n h s := hh.contDiffAt (Icc_mem_nhds hs.1 hs.2)
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hs.2)
        (hAt.of_le (by exact_mod_cast hj)) (left_mem_Icc.mpr hs.2.le),
      iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hab)
        (hAt.of_le (by exact_mod_cast hj)) (Ioo_subset_Icc_self hs)]
  · have hinter : Set.Icc s b ∩ Set.Ioi s = Set.Icc a b ∩ Set.Ioi s := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_Ioi]
      exact ⟨fun ⟨⟨_, h2⟩, h3⟩ ↦ ⟨⟨hs.1.le.trans h3.le, h2⟩, h3⟩,
        fun ⟨⟨_, h2⟩, h3⟩ ↦ ⟨⟨h3.le, h2⟩, h3⟩⟩
    exact iteratedDerivWithin_eqOn_of_inter_open isOpen_Ioi hinter h j ⟨ht, hst⟩

private lemma applyWithin_Icc_left_eq {L : LinearDiffOp a b n} {s : ℝ} (hs : s ∈ Set.Ioo a b)
    {h : ℝ → ℝ} (hh : ContDiffOn ℝ n h (Set.Icc a b)) {t : ℝ} (ht : t ∈ Set.Icc a s) :
    L.applyWithin h (Set.Icc a s) t = L.applyWithin h (Set.Icc a b) t := by
  rw [L.applyWithin_def, L.applyWithin_def,
    iteratedDerivWithin_Icc_left_eq L.hab hs hh ht le_rfl]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [iteratedDerivWithin_Icc_left_eq L.hab hs hh ht j.isLt.le]

private lemma applyWithin_Icc_right_eq {L : LinearDiffOp a b n} {s : ℝ} (hs : s ∈ Set.Ioo a b)
    {h : ℝ → ℝ} (hh : ContDiffOn ℝ n h (Set.Icc a b)) {t : ℝ} (ht : t ∈ Set.Icc s b) :
    L.applyWithin h (Set.Icc s b) t = L.applyWithin h (Set.Icc a b) t := by
  rw [L.applyWithin_def, L.applyWithin_def,
    iteratedDerivWithin_Icc_right_eq L.hab hs hh ht le_rfl]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [iteratedDerivWithin_Icc_right_eq L.hab hs hh ht j.isLt.le]

private lemma bc_twoPointGreenMinus_add_cauchy {L : LinearDiffOp a b n} {M : ℝ}
    {B : TwoPointBC a b n} (huniq : HomBVPUnique L M B) {s : ℝ} (hs : s ∈ Set.Ioo a b)
    (i : Fin n) :
    (∑ j : Fin n,
      (B.alpha i j * iteratedDerivWithin j (fun t ↦ twoPointGreenMinus L M B t s) (Set.Icc a s) a +
       B.beta i j *
         iteratedDerivWithin j (fun t ↦ twoPointGreen L M B t s) (Set.Icc s b) b)) = 0 := by
  let C_s : ℝ → ℝ := fun τ ↦ cauchyGreenKernel L M τ s
  let gMinus : ℝ → ℝ := fun t ↦ twoPointGreenMinus L M B t s
  let gPlus : ℝ → ℝ := fun t ↦ twoPointGreenPlus L M B t s
  have hcdC : ContDiff ℝ n C_s := contDiff_cauchyGreenKernel_left L M s
  have hcdM : ContDiff ℝ n gMinus := contDiff_twoPointGreenMinus_left L M B s
  have hcdP : ContDiff ℝ n gPlus := hcdC.add hcdM
  have heqR : Set.EqOn (fun t ↦ twoPointGreen L M B t s) gPlus (Set.Icc s b) :=
    fun t ht ↦ twoPointGreen_eq_plus_of_le L M B ht.1
  have hderivM : ∀ j : Fin n, iteratedDerivWithin j gMinus (Set.Icc a s) a =
      iteratedDeriv j gMinus a := fun j ↦
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hs.1)
      (hcdM.contDiffAt.of_le (Nat.cast_le.mpr j.isLt.le)) (left_mem_Icc.mpr hs.1.le)
  have hderivP : ∀ j : Fin n,
      iteratedDerivWithin j (fun t ↦ twoPointGreen L M B t s) (Set.Icc s b) b =
        iteratedDeriv j C_s b + iteratedDeriv j gMinus b := by
    intro j
    have hjle : (j : ℕ∞ω) ≤ n := Nat.cast_le.mpr j.isLt.le
    rw [iteratedDerivWithin_congr heqR (right_mem_Icc.mpr hs.2.le),
      iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hs.2)
        (hcdP.contDiffAt.of_le hjle) (right_mem_Icc.mpr hs.2.le)]
    have hplus_eq : gPlus = C_s + gMinus := rfl
    rw [hplus_eq, iteratedDeriv_add (hcdC.contDiffAt.of_le hjle) (hcdM.contDiffAt.of_le hjle)]
  have hsum_eq : (∑ j : Fin n, (B.alpha i j * iteratedDerivWithin j gMinus (Set.Icc a s) a +
      B.beta i j * iteratedDerivWithin j (fun t ↦ twoPointGreen L M B t s) (Set.Icc s b) b)) =
      B.eval gMinus i + ∑ j : Fin n, B.beta i j * iteratedDeriv j C_s b := by
    rw [B.eval_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hderivM j, hderivP j]
    ring
  rw [hsum_eq, eval_twoPointGreenMinus huniq s i]
  ring

/-- Congruence of `ODE.IsTwoPointGreen` for kernels agreeing on `[a, b] × [a, b]`. -/
theorem IsTwoPointGreen.congr {L : LinearDiffOp a b n} {M : ℝ} {B : TwoPointBC a b n}
    {g₁ g₂ : ℝ → ℝ → ℝ} (hg₁ : IsTwoPointGreen L M B g₁)
    (heq : ∀ t ∈ Set.Icc a b, ∀ s ∈ Set.Icc a b, g₁ t s = g₂ t s) :
    IsTwoPointGreen L M B g₂ where
  continuousOn_lower :=
    hg₁.continuousOn_lower.congr fun p hp ↦ (heq p.1 hp.1 p.2 hp.2.1).symm
  continuousOn_upper :=
    hg₁.continuousOn_upper.congr fun p hp ↦ (heq p.1 hp.1 p.2 hp.2.1).symm
  continuousOn_of_two_le hn :=
    hg₁.continuousOn_of_two_le hn |>.congr fun p hp ↦ (heq p.1 hp.1 p.2 hp.2).symm
  contDiffOn_right s hs := by
    have hsub : Set.Icc s b ⊆ Set.Icc a b := Set.Icc_subset_Icc_left hs.1.le
    exact (hg₁.contDiffOn_right s hs).congr
      fun t ht ↦ (heq t (hsub ht) s (Ioo_subset_Icc_self hs)).symm
  applyWithin_right s hs t ht := by
    have hsub : Set.Icc s b ⊆ Set.Icc a b := Set.Icc_subset_Icc_left hs.1.le
    have hcon : Set.EqOn (fun τ ↦ g₂ τ s) (fun τ ↦ g₁ τ s) (Set.Icc s b) :=
      fun τ hτ ↦ (heq τ (hsub hτ) s (Ioo_subset_Icc_self hs)).symm
    rw [L.applyWithin_congr hcon ht, ← heq t (hsub ht) s (Ioo_subset_Icc_self hs)]
    exact hg₁.applyWithin_right s hs t ht
  exists_leftBranch s hs := by
    obtain ⟨gMinus, hcd, hIco, hode, hmatch, hjump, hbc⟩ := hg₁.exists_leftBranch s hs
    have hsubR : Set.Icc s b ⊆ Set.Icc a b := Set.Icc_subset_Icc_left hs.1.le
    have hconR : Set.EqOn (fun τ ↦ g₂ τ s) (fun τ ↦ g₁ τ s) (Set.Icc s b) :=
      fun τ hτ ↦ (heq τ (hsubR hτ) s (Ioo_subset_Icc_self hs)).symm
    have hcb : ∀ j : Fin n,
        iteratedDerivWithin j (fun t ↦ g₂ t s) (Set.Icc s b) b =
          iteratedDerivWithin j (fun t ↦ g₁ t s) (Set.Icc s b) b :=
      fun j ↦ iteratedDerivWithin_congr hconR (right_mem_Icc.mpr hs.2.le)
    refine ⟨gMinus, hcd, fun t ht ↦ ?_, hode, fun j hj ↦ ?_, ?_, fun i ↦ ?_⟩
    · dsimp only
      rw [← heq t (Ico_subset_Icc_self (Ico_subset_Ico_right hs.2.le ht)) s
        (Ioo_subset_Icc_self hs)]
      exact hIco ht
    · rw [iteratedDerivWithin_congr hconR (left_mem_Icc.mpr hs.2.le)]
      exact hmatch j hj
    · rw [iteratedDerivWithin_congr hconR (left_mem_Icc.mpr hs.2.le)]
      exact hjump
    · simp_rw [hcb]
      exact hbc i

/-- Under `ODE.HomBVPUnique L M B`, the explicit Green's function `ODE.twoPointGreen L M B`
satisfies `ODE.IsTwoPointGreen L M B`. -/
theorem isTwoPointGreen_twoPointGreen {L : LinearDiffOp a b n} {M : ℝ}
    {B : TwoPointBC a b n} (huniq : HomBVPUnique L M B) :
    IsTwoPointGreen L M B (twoPointGreen L M B) := by
  refine ⟨continuousOn_twoPointGreen_lower L M B, continuousOn_twoPointGreen_upper L M B,
    continuousOn_twoPointGreen_of_two_le L M B, ?_, ?_, ?_⟩
  · intro s hs
    have hcd : ContDiff ℝ n (fun t ↦ twoPointGreenPlus L M B t s) :=
      (contDiff_cauchyGreenKernel_left L M s).add (contDiff_twoPointGreenMinus_left L M B s)
    exact hcd.contDiffOn.congr fun t ht ↦ twoPointGreen_eq_plus_of_le L M B ht.1
  · intro s hs t ht
    let gPlus : ℝ → ℝ := fun τ ↦ twoPointGreenPlus L M B τ s
    have hcd : ContDiff ℝ n gPlus :=
      (contDiff_cauchyGreenKernel_left L M s).add (contDiff_twoPointGreenMinus_left L M B s)
    have heq : Set.EqOn (fun τ ↦ twoPointGreen L M B τ s) gPlus (Set.Icc s b) :=
      fun τ hτ ↦ twoPointGreen_eq_plus_of_le L M B hτ.1
    have hval : twoPointGreen L M B t s = gPlus t := heq ht
    rw [L.applyWithin_congr heq ht, hval,
      L.applyWithin_eq_apply (uniqueDiffOn_Icc hs.2) ht hcd.contDiffAt]
    let gMinus : ℝ → ℝ := fun τ ↦ twoPointGreenMinus L M B τ s
    have hcdM : ContDiff ℝ n gMinus := contDiff_twoPointGreenMinus_left L M B s
    have hplus_eq : gPlus = (fun τ ↦ cauchyGreenKernel L M τ s) + gMinus := rfl
    rw [hplus_eq, L.apply_add (contDiff_cauchyGreenKernel_left L M s).contDiffAt hcdM.contDiffAt,
      Pi.add_apply, mul_add]
    have hC := apply_cauchyGreenKernel L M t s
    have htIcc : t ∈ Set.Icc a b := ⟨hs.1.le.trans ht.1, ht.2⟩
    have hgM : L.apply gMinus t + M * gMinus t = 0 := by
      rw [← L.applyWithin_eq_apply (uniqueDiffOn_Icc L.hab) htIcc hcdM.contDiffAt]
      exact (isHomDiffSol_twoPointGreenMinus L M B s).2 t htIcc
    linarith
  · intro s hs
    let C_s : ℝ → ℝ := fun τ ↦ cauchyGreenKernel L M τ s
    let gMinus : ℝ → ℝ := fun t ↦ twoPointGreenMinus L M B t s
    let gPlus : ℝ → ℝ := fun t ↦ twoPointGreenPlus L M B t s
    have hcdC : ContDiff ℝ n C_s := contDiff_cauchyGreenKernel_left L M s
    have hcdM : ContDiff ℝ n gMinus := contDiff_twoPointGreenMinus_left L M B s
    have hcdP : ContDiff ℝ n gPlus := hcdC.add hcdM
    have heqR : Set.EqOn (fun t ↦ twoPointGreen L M B t s) gPlus (Set.Icc s b) :=
      fun t ht ↦ twoPointGreen_eq_plus_of_le L M B ht.1
    refine ⟨gMinus, hcdM.contDiffOn, fun t ht ↦ twoPointGreen_eq_minus_of_lt L M B ht.2,
      fun t ht ↦ ?_, fun j hj ↦ ?_, ?_, fun i ↦ bc_twoPointGreenMinus_add_cauchy huniq hs i⟩
    · have htIcc : t ∈ Set.Icc a b := ⟨ht.1, ht.2.trans hs.2.le⟩
      rw [L.applyWithin_eq_apply (uniqueDiffOn_Icc hs.1) ht hcdM.contDiffAt,
        ← L.applyWithin_eq_apply (uniqueDiffOn_Icc L.hab) htIcc hcdM.contDiffAt]
      exact (isHomDiffSol_twoPointGreenMinus L M B s).2 t htIcc
    · have hjle : (j : ℕ∞ω) ≤ n := by exact_mod_cast (by omega : j ≤ n)
      rw [iteratedDerivWithin_congr heqR (left_mem_Icc.mpr hs.2.le),
        iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hs.2)
          (hcdP.contDiffAt.of_le hjle) (left_mem_Icc.mpr hs.2.le),
        iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hs.1)
          (hcdM.contDiffAt.of_le hjle) (right_mem_Icc.mpr hs.1.le)]
      have hplus_eq : gPlus = C_s + gMinus := rfl
      rw [hplus_eq, iteratedDeriv_add (hcdC.contDiffAt.of_le hjle) (hcdM.contDiffAt.of_le hjle),
        iteratedDeriv_cauchyGreenKernel_self_lt L M hj s, zero_add]
    · have hnle : ((n - 1 : ℕ) : ℕ∞ω) ≤ n := by exact_mod_cast Nat.sub_le n 1
      rw [iteratedDerivWithin_congr heqR (left_mem_Icc.mpr hs.2.le),
        iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hs.2)
          (hcdP.contDiffAt.of_le hnle) (left_mem_Icc.mpr hs.2.le),
        iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hs.1)
          (hcdM.contDiffAt.of_le hnle) (right_mem_Icc.mpr hs.1.le)]
      have hplus_eq : gPlus = C_s + gMinus := rfl
      rw [hplus_eq, iteratedDeriv_add (hcdC.contDiffAt.of_le hnle) (hcdM.contDiffAt.of_le hnle),
        iteratedDeriv_cauchyGreenKernel_self_top L M s]
      ring

private lemma eq_of_continuousOn_of_seq {f₁ f₂ : ℝ × ℝ → ℝ} {T : Set (ℝ × ℝ)}
    (hf₁ : ContinuousOn f₁ T) (hf₂ : ContinuousOn f₂ T) {p : ℝ × ℝ} (hp : p ∈ T)
    (u : ℕ → ℝ × ℝ) (hu_mem : ∀ k, u k ∈ T) (hu_eq : ∀ k, f₁ (u k) = f₂ (u k))
    (hu_lim : Tendsto u atTop (𝓝 p)) : f₁ p = f₂ p := by
  have hu_within : Tendsto u atTop (𝓝[T] p) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hu_lim (Eventually.of_forall hu_mem)
  have h1 : Tendsto (f₁ ∘ u) atTop (𝓝 (f₁ p)) := (hf₁ p hp).tendsto.comp hu_within
  have h2 : Tendsto (f₂ ∘ u) atTop (𝓝 (f₂ p)) := (hf₂ p hp).tendsto.comp hu_within
  rw [show f₁ ∘ u = f₂ ∘ u from funext hu_eq] at h1
  exact tendsto_nhds_unique h1 h2

/-- **Uniqueness of Green's functions on `[a, b] × [a, b]`.** Under `ODE.HomBVPUnique L M B`, any
function `g` satisfying `ODE.IsTwoPointGreen L M B g` agrees with `ODE.twoPointGreen L M B` at
every point `(t, s) ∈ [a, b] × [a, b]`. -/
theorem IsTwoPointGreen.eqOn_twoPointGreen {L : LinearDiffOp a b n} {M : ℝ}
    {B : TwoPointBC a b n} {g : ℝ → ℝ → ℝ} (hg : IsTwoPointGreen L M B g)
    (huniq : HomBVPUnique L M B) :
    ∀ t ∈ Set.Icc a b, ∀ s ∈ Set.Icc a b, g t s = twoPointGreen L M B t s := by
  have hIoo : ∀ s ∈ Set.Ioo a b, ∀ t ∈ Set.Icc a b, g t s = twoPointGreen L M B t s := by
    intro s hs
    obtain ⟨gMinus, hcdM, hIco, hodeM, hmatch, hjump, hbc⟩ := hg.exists_leftBranch s hs
    have hcdP := hg.contDiffOn_right s hs
    have hodeP := hg.applyWithin_right s hs
    let GMinus : ℝ → ℝ := fun t ↦ twoPointGreenMinus L M B t s
    let GPlus : ℝ → ℝ := fun t ↦ twoPointGreenPlus L M B t s
    have hcdGM : ContDiff ℝ n GMinus := contDiff_twoPointGreenMinus_left L M B s
    have hcdGP : ContDiff ℝ n GPlus := (contDiff_cauchyGreenKernel_left L M s).add hcdGM
    let HMinus : ℝ → ℝ := fun t ↦ gMinus t - GMinus t
    let HPlus : ℝ → ℝ := fun t ↦ g t s - GPlus t
    have hcdHM : ContDiffOn ℝ n HMinus (Set.Icc a s) := hcdM.sub hcdGM.contDiffOn
    have hcdHP : ContDiffOn ℝ n HPlus (Set.Icc s b) := hcdP.sub hcdGP.contDiffOn
    have hg2 := isTwoPointGreen_twoPointGreen huniq
    have heqGR : Set.EqOn (fun t ↦ twoPointGreen L M B t s) GPlus (Set.Icc s b) :=
      fun t ht ↦ twoPointGreen_eq_plus_of_le L M B ht.1
    have hodeGM : ∀ t ∈ Set.Icc a s, L.applyWithin GMinus (Set.Icc a s) t + M * GMinus t = 0 := by
      intro t ht
      have htIcc : t ∈ Set.Icc a b := ⟨ht.1, ht.2.trans hs.2.le⟩
      rw [L.applyWithin_eq_apply (uniqueDiffOn_Icc hs.1) ht hcdGM.contDiffAt,
        ← L.applyWithin_eq_apply (uniqueDiffOn_Icc L.hab) htIcc hcdGM.contDiffAt]
      exact (isHomDiffSol_twoPointGreenMinus L M B s).2 t htIcc
    have hodeGP : ∀ t ∈ Set.Icc s b, L.applyWithin GPlus (Set.Icc s b) t + M * GPlus t = 0 := by
      intro t ht
      rw [← L.applyWithin_congr heqGR ht, ← heqGR ht]
      exact hg2.applyWithin_right s hs t ht
    have hodeHM : ∀ t ∈ Set.Icc a s, L.applyWithin HMinus (Set.Icc a s) t + M * HMinus t = 0 := by
      intro t ht
      have hsub : HMinus = gMinus - GMinus := rfl
      rw [hsub, L.applyWithin_sub ht (uniqueDiffOn_Icc hs.1) (hcdM t ht) (hcdGM.contDiffOn t ht)]
      simp only [Pi.sub_apply, mul_sub]
      linarith [hodeM t ht, hodeGM t ht]
    have hodeHP : ∀ t ∈ Set.Icc s b, L.applyWithin HPlus (Set.Icc s b) t + M * HPlus t = 0 := by
      intro t ht
      have hsub : HPlus = (fun τ ↦ g τ s) - GPlus := rfl
      rw [hsub, L.applyWithin_sub ht (uniqueDiffOn_Icc hs.2) (hcdP t ht) (hcdGP.contDiffOn t ht)]
      simp only [Pi.sub_apply, mul_sub]
      linarith [hodeP t ht, hodeGP t ht]
    have hmatchH : ∀ j : Fin n,
        iteratedDerivWithin j HPlus (Set.Icc s b) s =
          iteratedDerivWithin j HMinus (Set.Icc a s) s := by
      intro j
      have hjle : (j : ℕ∞ω) ≤ n := Nat.cast_le.mpr j.isLt.le
      have hsubP : HPlus = (fun τ ↦ g τ s) - GPlus := rfl
      have hsubM : HMinus = gMinus - GMinus := rfl
      rw [hsubP, hsubM,
        iteratedDerivWithin_sub (left_mem_Icc.mpr hs.2.le) (uniqueDiffOn_Icc hs.2)
          ((hcdP s (left_mem_Icc.mpr hs.2.le)).of_le hjle)
          ((hcdGP.contDiffOn s (left_mem_Icc.mpr hs.2.le)).of_le hjle),
        iteratedDerivWithin_sub (right_mem_Icc.mpr hs.1.le) (uniqueDiffOn_Icc hs.1)
          ((hcdM s (right_mem_Icc.mpr hs.1.le)).of_le hjle)
          ((hcdGM.contDiffOn s (right_mem_Icc.mpr hs.1.le)).of_le hjle),
        iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hs.2)
          (hcdGP.contDiffAt.of_le hjle) (left_mem_Icc.mpr hs.2.le),
        iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hs.1)
          (hcdGM.contDiffAt.of_le hjle) (right_mem_Icc.mpr hs.1.le)]
      have hGP_eq : GPlus = (fun τ ↦ cauchyGreenKernel L M τ s) + GMinus := rfl
      rw [hGP_eq, iteratedDeriv_add ((contDiff_cauchyGreenKernel_left L M s).contDiffAt.of_le hjle)
        (hcdGM.contDiffAt.of_le hjle)]
      have hle : j.val ≤ n - 1 := Nat.le_pred_of_lt j.isLt
      rcases lt_or_eq_of_le hle with hjlt | hjeq
      · rw [hmatch j.val hjlt, iteratedDeriv_cauchyGreenKernel_self_lt L M hjlt s, zero_add]
      · rw [hjeq, iteratedDeriv_cauchyGreenKernel_self_top L M s]
        linarith
    let y₀ : Fin n → ℝ := fun j ↦ iteratedDerivWithin j HPlus (Set.Icc s b) s
    let H : ℝ → ℝ := ivpSol L M 0 s y₀
    have hcdH : ContDiff ℝ n H := contDiff_ivpSol L M continuous_zero s y₀
    have hH_left : Set.EqOn HMinus H (Set.Icc a s) := by
      refine eqOn_ivpSol_of_contDiffOn L M continuous_zero hs.1 hcdHM hodeHM
        (right_mem_Icc.mpr hs.1.le) fun j ↦ ?_
      rw [← hmatchH j]
    have hH_right : Set.EqOn HPlus H (Set.Icc s b) :=
      eqOn_ivpSol_of_contDiffOn L M continuous_zero hs.2 hcdHP hodeHP
        (left_mem_Icc.mpr hs.2.le) fun _ ↦ rfl
    have hH_sol : IsHomDiffSol L M H :=
      isHomDiffSol_of_contDiff hcdH fun t _ ↦ apply_ivpSol L M continuous_zero s y₀ t
    have hH_bc : B.evalWithin H = 0 := by
      ext i
      rw [B.evalWithin_eq_eval L.hab (hcdH.contDiffAt (x := a)) (hcdH.contDiffAt (x := b)),
        B.eval_apply]
      have ha_eq : ∀ j : Fin n,
          iteratedDeriv j H a = iteratedDerivWithin j HMinus (Set.Icc a s) a := by
        intro j
        rw [← iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hs.1)
          (hcdH.contDiffAt.of_le (Nat.cast_le.mpr j.isLt.le)) (left_mem_Icc.mpr hs.1.le)]
        exact iteratedDerivWithin_congr hH_left.symm (left_mem_Icc.mpr hs.1.le)
      have hb_eq : ∀ j : Fin n,
          iteratedDeriv j H b = iteratedDerivWithin j HPlus (Set.Icc s b) b := by
        intro j
        rw [← iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hs.2)
          (hcdH.contDiffAt.of_le (Nat.cast_le.mpr j.isLt.le)) (right_mem_Icc.mpr hs.2.le)]
        exact iteratedDerivWithin_congr hH_right.symm (right_mem_Icc.mpr hs.2.le)
      simp_rw [ha_eq, hb_eq]
      have hsub_a : ∀ j : Fin n, iteratedDerivWithin j HMinus (Set.Icc a s) a =
          iteratedDerivWithin j gMinus (Set.Icc a s) a -
            iteratedDerivWithin j GMinus (Set.Icc a s) a := by
        intro j
        have hsubM : HMinus = gMinus - GMinus := rfl
        rw [hsubM]
        exact iteratedDerivWithin_sub (left_mem_Icc.mpr hs.1.le) (uniqueDiffOn_Icc hs.1)
          ((hcdM a (left_mem_Icc.mpr hs.1.le)).of_le (Nat.cast_le.mpr j.isLt.le))
          ((hcdGM.contDiffOn a (left_mem_Icc.mpr hs.1.le)).of_le (Nat.cast_le.mpr j.isLt.le))
      have hsub_b : ∀ j : Fin n, iteratedDerivWithin j HPlus (Set.Icc s b) b =
          iteratedDerivWithin j (fun t ↦ g t s) (Set.Icc s b) b -
            iteratedDerivWithin j (fun t ↦ twoPointGreen L M B t s) (Set.Icc s b) b := by
        intro j
        have hsubP : HPlus = (fun τ ↦ g τ s) - GPlus := rfl
        rw [iteratedDerivWithin_congr heqGR (right_mem_Icc.mpr hs.2.le), hsubP]
        exact iteratedDerivWithin_sub (right_mem_Icc.mpr hs.2.le) (uniqueDiffOn_Icc hs.2)
          ((hcdP b (right_mem_Icc.mpr hs.2.le)).of_le (Nat.cast_le.mpr j.isLt.le))
          ((hcdGP.contDiffOn b (right_mem_Icc.mpr hs.2.le)).of_le (Nat.cast_le.mpr j.isLt.le))
      simp_rw [hsub_a, hsub_b]
      have hbc2 := bc_twoPointGreenMinus_add_cauchy huniq hs i
      calc ∑ j : Fin n,
              (B.alpha i j * (iteratedDerivWithin j gMinus (Set.Icc a s) a -
                iteratedDerivWithin j GMinus (Set.Icc a s) a) +
               B.beta i j * (iteratedDerivWithin j (fun t ↦ g t s) (Set.Icc s b) b -
                iteratedDerivWithin j (fun t ↦ twoPointGreen L M B t s) (Set.Icc s b) b))
          = (∑ j : Fin n, (B.alpha i j * iteratedDerivWithin j gMinus (Set.Icc a s) a +
              B.beta i j * iteratedDerivWithin j (fun t ↦ g t s) (Set.Icc s b) b)) -
            (∑ j : Fin n, (B.alpha i j * iteratedDerivWithin j GMinus (Set.Icc a s) a +
              B.beta i j * iteratedDerivWithin j (fun t ↦ twoPointGreen L M B t s)
                (Set.Icc s b) b)) := by
              rw [← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun j _ ↦ by ring
        _ = 0 - 0 := by rw [hbc i, hbc2]
        _ = 0 := sub_zero 0
    have hH_zero : Set.EqOn H 0 (Set.Icc a b) :=
      (homBVPUnique_iff L M B).mp huniq H hH_sol hH_bc
    intro t ht
    rcases le_total s t with hst | hts
    · have htR : t ∈ Set.Icc s b := ⟨hst, ht.2⟩
      have h0 : HPlus t = 0 := (hH_right htR).trans (hH_zero ht)
      have hsub : g t s = GPlus t := sub_eq_zero.mp h0
      rw [hsub, twoPointGreen_eq_plus_of_le L M B hst]
    · rcases eq_or_lt_of_le hts with hst' | hlt
      · rw [hst']
        have hsR : s ∈ Set.Icc s b := ⟨le_rfl, hs.2.le⟩
        have h0 : HPlus s = 0 := (hH_right hsR).trans (hH_zero (Ioo_subset_Icc_self hs))
        have hsub : g s s = GPlus s := sub_eq_zero.mp h0
        rw [hsub, twoPointGreen_eq_plus_of_le L M B le_rfl]
      · have htL : t ∈ Set.Icc a s := ⟨ht.1, hlt.le⟩
        have h0 : HMinus t = 0 := (hH_left htL).trans (hH_zero ht)
        have hsub : gMinus t = GMinus t := sub_eq_zero.mp h0
        have hgt : g t s = gMinus t := hIco ⟨ht.1, hlt⟩
        rw [hgt, hsub, twoPointGreen_eq_minus_of_lt L M B hlt]
  let LTri : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 ∈ Set.Icc a b ∧ p.2 ∈ Set.Icc a b ∧ p.2 ≤ p.1}
  let UTri : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 ∈ Set.Icc a b ∧ p.2 ∈ Set.Icc a b ∧ p.1 < p.2}
  let ε : ℕ → ℝ := fun k ↦ (1 : ℝ) / ((k : ℝ) + 2)
  have hε0 : ∀ k, 0 < ε k := fun k ↦ by positivity
  have hε1 : ∀ k, ε k < 1 := fun k ↦ (div_lt_one (by positivity)).mpr (by linarith)
  have hconv : ∀ {x y : ℝ}, x < y → ∀ k : ℕ, (1 - ε k) * x + ε k * y ∈ Set.Ioo x y :=
    fun hxy k ↦ ⟨by nlinarith [hε0 k, hε1 k], by nlinarith [hε0 k, hε1 k]⟩
  have hconv' : ∀ {x y : ℝ}, x < y → ∀ k : ℕ, (1 - ε k) * y + ε k * x ∈ Set.Ioo x y :=
    fun hxy k ↦ ⟨by nlinarith [hε0 k, hε1 k], by nlinarith [hε0 k, hε1 k]⟩
  have hlim : ∀ x y : ℝ, Tendsto (fun k : ℕ ↦ (1 - ε k) * x + ε k * y) atTop (𝓝 x) := fun x y ↦ by
    have hε' : Tendsto ε atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa using (((tendsto_const_nhds (x := (1 : ℝ))).sub hε').mul_const x).add
      (hε'.mul_const y)
  intro t ht s hs
  rcases (lt_or_ge t s).symm with hst | hts
  · have hp : (t, s) ∈ LTri := ⟨ht, hs, hst⟩
    rcases eq_or_lt_of_le hs.1 with has' | has
    · subst s
      rcases eq_or_lt_of_le hst with hat' | hat
      · subst t
        refine eq_of_continuousOn_of_seq hg.continuousOn_lower
          (continuousOn_twoPointGreen_lower L M B) hp
          (fun k ↦ ((1 - ε k) * a + ε k * b, (1 - ε k) * a + ε k * b))
          (fun k ↦ ⟨Ioo_subset_Icc_self (hconv L.hab k),
            Ioo_subset_Icc_self (hconv L.hab k), le_rfl⟩)
          (fun k ↦ hIoo _ (hconv L.hab k) _ (Ioo_subset_Icc_self (hconv L.hab k)))
          ((hlim a b).prodMk_nhds (hlim a b))
      · refine eq_of_continuousOn_of_seq hg.continuousOn_lower
          (continuousOn_twoPointGreen_lower L M B) hp (fun k ↦ (t, (1 - ε k) * a + ε k * t))
          (fun k ↦ ⟨ht, Set.Icc_subset_Icc_right ht.2 (Ioo_subset_Icc_self (hconv hat k)),
            (hconv hat k).2.le⟩)
          (fun k ↦ hIoo _ (Set.Ioo_subset_Ioo_right ht.2 (hconv hat k)) t ht)
          (tendsto_const_nhds.prodMk_nhds (hlim a t))
    · rcases eq_or_lt_of_le hs.2 with hsb' | hsb
      · subst s
        have htb : t = b := le_antisymm ht.2 hst
        subst t
        refine eq_of_continuousOn_of_seq hg.continuousOn_lower
          (continuousOn_twoPointGreen_lower L M B) hp (fun k ↦ (b, (1 - ε k) * b + ε k * a))
          (fun k ↦ ⟨right_mem_Icc.mpr L.hab.le, Ioo_subset_Icc_self (hconv' L.hab k),
            (hconv' L.hab k).2.le⟩)
          (fun k ↦ hIoo _ (hconv' L.hab k) b (right_mem_Icc.mpr L.hab.le))
          (tendsto_const_nhds.prodMk_nhds (hlim b a))
      · exact hIoo s ⟨has, hsb⟩ t ht
  · have hp : (t, s) ∈ UTri := ⟨ht, hs, hts⟩
    rcases eq_or_lt_of_le hs.2 with hsb' | hsb
    · subst s
      refine eq_of_continuousOn_of_seq hg.continuousOn_upper
        (continuousOn_twoPointGreen_upper L M B) hp (fun k ↦ (t, (1 - ε k) * b + ε k * t))
        (fun k ↦ ⟨ht, Set.Icc_subset_Icc_left ht.1 (Ioo_subset_Icc_self (hconv' hts k)),
          (hconv' hts k).1⟩)
        (fun k ↦ hIoo _ (Set.Ioo_subset_Ioo_left ht.1 (hconv' hts k)) t ht)
        (tendsto_const_nhds.prodMk_nhds (hlim b t))
    · exact hIoo s ⟨ht.1.trans_lt hts, hsb⟩ t ht

private lemma isTwoPointGreen_add_hom {L : LinearDiffOp a b n} {M : ℝ}
    {B : TwoPointBC a b n} {g : ℝ → ℝ → ℝ} (hg : IsTwoPointGreen L M B g)
    {h : ℝ → ℝ} (hh_sol : IsHomDiffSol L M h) (hh_bc : B.evalWithin h = 0) :
    IsTwoPointGreen L M B (fun t s ↦ g t s + h t) := by
  have hh_cont : ContinuousOn h (Set.Icc a b) := hh_sol.1.continuousOn
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hg.continuousOn_lower.add (hh_cont.comp continuousOn_fst fun p hp ↦ hp.1)
  · exact hg.continuousOn_upper.add (hh_cont.comp continuousOn_fst fun p hp ↦ hp.1)
  · intro hn2
    exact (hg.continuousOn_of_two_le hn2).add (hh_cont.comp continuousOn_fst fun p hp ↦ hp.1)
  · intro s hs
    exact (hg.contDiffOn_right s hs).add (hh_sol.1.mono (Set.Icc_subset_Icc_left hs.1.le))
  · intro s hs t ht
    have hsub : Set.Icc s b ⊆ Set.Icc a b := Set.Icc_subset_Icc_left hs.1.le
    have hsum : (fun τ ↦ g τ s + h τ) = (fun τ ↦ g τ s) + h := rfl
    rw [hsum, L.applyWithin_add ht (uniqueDiffOn_Icc hs.2)
      (hg.contDiffOn_right s hs t ht) ((hh_sol.1.mono hsub) t ht)]
    have hode_g := hg.applyWithin_right s hs t ht
    have hode_h : L.applyWithin h (Set.Icc s b) t + M * h t = 0 := by
      rw [applyWithin_Icc_right_eq hs hh_sol.1 ht]
      exact hh_sol.2 t (hsub ht)
    change L.applyWithin (fun τ ↦ g τ s) (Set.Icc s b) t + L.applyWithin h (Set.Icc s b) t +
      M * (g t s + h t) = 0
    linarith
  · intro s hs
    obtain ⟨gMinus, hcdM, hIco, hodeM, hmatch, hjump, hbc⟩ := hg.exists_leftBranch s hs
    have hsubL : Set.Icc a s ⊆ Set.Icc a b := Set.Icc_subset_Icc_right hs.2.le
    have hsubR : Set.Icc s b ⊆ Set.Icc a b := Set.Icc_subset_Icc_left hs.1.le
    have hcdP := hg.contDiffOn_right s hs
    have hsumR : (fun t ↦ g t s + h t) = (fun t ↦ g t s) + h := rfl
    have hsumL : (fun t ↦ gMinus t + h t) = gMinus + h := rfl
    refine ⟨fun t ↦ gMinus t + h t, hcdM.add (hh_sol.1.mono hsubL), fun t ht ↦ ?_,
      fun t ht ↦ ?_, fun j hj ↦ ?_, ?_, fun i ↦ ?_⟩
    · simp [hIco ht]
    · rw [hsumL, L.applyWithin_add ht (uniqueDiffOn_Icc hs.1) (hcdM t ht)
        ((hh_sol.1.mono hsubL) t ht)]
      have hode_h : L.applyWithin h (Set.Icc a s) t + M * h t = 0 := by
        rw [applyWithin_Icc_left_eq hs hh_sol.1 ht]
        exact hh_sol.2 t (hsubL ht)
      have h1 := hodeM t ht
      change L.applyWithin gMinus (Set.Icc a s) t + L.applyWithin h (Set.Icc a s) t +
        M * (gMinus t + h t) = 0
      linarith
    · have hjle : (j : ℕ∞ω) ≤ n := by exact_mod_cast (by omega : j ≤ n)
      have hAt : ContDiffAt ℝ n h s := hh_sol.1.contDiffAt (Icc_mem_nhds hs.1 hs.2)
      rw [hsumR, hsumL,
        iteratedDerivWithin_add (left_mem_Icc.mpr hs.2.le) (uniqueDiffOn_Icc hs.2)
          ((hcdP s (left_mem_Icc.mpr hs.2.le)).of_le hjle) (hAt.contDiffWithinAt.of_le hjle),
        iteratedDerivWithin_add (right_mem_Icc.mpr hs.1.le) (uniqueDiffOn_Icc hs.1)
          ((hcdM s (right_mem_Icc.mpr hs.1.le)).of_le hjle) (hAt.contDiffWithinAt.of_le hjle),
        iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hs.2)
          (hAt.of_le hjle) (left_mem_Icc.mpr hs.2.le),
        iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hs.1)
          (hAt.of_le hjle) (right_mem_Icc.mpr hs.1.le),
        hmatch j hj]
    · have hnle : ((n - 1 : ℕ) : ℕ∞ω) ≤ n := by exact_mod_cast Nat.sub_le n 1
      have hAt : ContDiffAt ℝ n h s := hh_sol.1.contDiffAt (Icc_mem_nhds hs.1 hs.2)
      rw [hsumR, hsumL,
        iteratedDerivWithin_add (left_mem_Icc.mpr hs.2.le) (uniqueDiffOn_Icc hs.2)
          ((hcdP s (left_mem_Icc.mpr hs.2.le)).of_le hnle) (hAt.contDiffWithinAt.of_le hnle),
        iteratedDerivWithin_add (right_mem_Icc.mpr hs.1.le) (uniqueDiffOn_Icc hs.1)
          ((hcdM s (right_mem_Icc.mpr hs.1.le)).of_le hnle) (hAt.contDiffWithinAt.of_le hnle),
        iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hs.2)
          (hAt.of_le hnle) (left_mem_Icc.mpr hs.2.le),
        iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hs.1)
          (hAt.of_le hnle) (right_mem_Icc.mpr hs.1.le)]
      linarith [hjump]
    · have hda : ∀ j : Fin n, iteratedDerivWithin j (gMinus + h) (Set.Icc a s) a =
          iteratedDerivWithin j gMinus (Set.Icc a s) a +
            iteratedDerivWithin j h (Set.Icc a b) a := by
        intro j
        have hjle : (j : ℕ∞ω) ≤ n := Nat.cast_le.mpr j.isLt.le
        rw [iteratedDerivWithin_add (left_mem_Icc.mpr hs.1.le) (uniqueDiffOn_Icc hs.1)
          ((hcdM a (left_mem_Icc.mpr hs.1.le)).of_le hjle)
          (((hh_sol.1.mono hsubL) a (left_mem_Icc.mpr hs.1.le)).of_le hjle),
          iteratedDerivWithin_Icc_left_eq L.hab hs hh_sol.1
            (left_mem_Icc.mpr hs.1.le) j.isLt.le]
      have hdb : ∀ j : Fin n, iteratedDerivWithin j ((fun t ↦ g t s) + h) (Set.Icc s b) b =
          iteratedDerivWithin j (fun t ↦ g t s) (Set.Icc s b) b +
            iteratedDerivWithin j h (Set.Icc a b) b := by
        intro j
        have hjle : (j : ℕ∞ω) ≤ n := Nat.cast_le.mpr j.isLt.le
        rw [iteratedDerivWithin_add (right_mem_Icc.mpr hs.2.le) (uniqueDiffOn_Icc hs.2)
          ((hcdP b (right_mem_Icc.mpr hs.2.le)).of_le hjle)
          (((hh_sol.1.mono hsubR) b (right_mem_Icc.mpr hs.2.le)).of_le hjle),
          iteratedDerivWithin_Icc_right_eq L.hab hs hh_sol.1
            (right_mem_Icc.mpr hs.2.le) j.isLt.le]
      rw [hsumR, hsumL]
      simp_rw [hda, hdb]
      have hbi : B.evalWithin h i = 0 := by rw [hh_bc, Pi.zero_apply]
      rw [B.evalWithin_apply] at hbi
      calc ∑ j : Fin n,
              (B.alpha i j * (iteratedDerivWithin j gMinus (Set.Icc a s) a +
                iteratedDerivWithin j h (Set.Icc a b) a) +
               B.beta i j * (iteratedDerivWithin j (fun t ↦ g t s) (Set.Icc s b) b +
                iteratedDerivWithin j h (Set.Icc a b) b))
          = (∑ j : Fin n, (B.alpha i j * iteratedDerivWithin j gMinus (Set.Icc a s) a +
              B.beta i j * iteratedDerivWithin j (fun t ↦ g t s) (Set.Icc s b) b)) +
            (∑ j : Fin n, (B.alpha i j * iteratedDerivWithin j h (Set.Icc a b) a +
              B.beta i j * iteratedDerivWithin j h (Set.Icc a b) b)) := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun j _ ↦ by ring
        _ = 0 + 0 := by rw [hbc i, hbi]
        _ = 0 := add_zero 0

/-- Equivalence between `ODE.HomBVPUnique L M B` and existence and uniqueness (on `[a, b]`) of a
canonical boundary basis. -/
theorem homBVPUnique_iff_existsUnique_omega (L : LinearDiffOp a b n) (M : ℝ)
    (B : TwoPointBC a b n) :
    HomBVPUnique L M B ↔
      ((∃ f : Fin n → ℝ → ℝ,
        ∀ i : Fin n, IsLinearBVPSol L M B 0 (Pi.single i 1) (f i)) ∧
       (∀ f₁ f₂ : Fin n → ℝ → ℝ,
        (∀ i : Fin n, IsLinearBVPSol L M B 0 (Pi.single i 1) (f₁ i)) →
        (∀ i : Fin n, IsLinearBVPSol L M B 0 (Pi.single i 1) (f₂ i)) →
        ∀ i : Fin n, Set.EqOn (f₁ i) (f₂ i) (Set.Icc a b))) := by
  constructor
  · intro huniq
    refine ⟨⟨omegaBasis L M B, isLinearBVPSol_omegaBasis huniq⟩, fun f₁ f₂ h₁ h₂ i ↦ ?_⟩
    have hsub := huniq (f₁ i - f₂ i) (isLinearBVPSol_sub (h₁ i) (h₂ i))
    intro t ht
    exact sub_eq_zero.mp (hsub ht)
  · rintro ⟨⟨f, hf⟩, _⟩
    have hf_sol : ∀ k : Fin n, IsHomDiffSol L M (f k) := fun k ↦ ⟨(hf k).1, (hf k).2.1⟩
    have hf_bc : ∀ k : Fin n, B.evalWithin (f k) = Pi.single k 1 := fun k ↦ (hf k).2.2
    have hf_li : LinearIndependent ℝ (fun k : Fin n ↦ (Set.Icc a b).domRestrict (f k)) := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have hEqOn : Set.EqOn (∑ k : Fin n, c k • f k) 0 (Set.Icc a b) := by
        intro t ht
        simpa [Set.domRestrict_apply] using congrFun hc ⟨t, ht⟩
      have hbc : B.evalWithin (∑ k : Fin n, c k • f k) = 0 := by
        rw [B.evalWithin_congr L.hab hEqOn, B.evalWithin_zero]
      rw [B.evalWithin_sum L.hab Finset.univ (fun k ↦ c k • f k)
        fun k _ ↦ (hf_sol k).1.const_smul (c k)] at hbc
      intro i
      have hi := congrFun hbc i
      simp only [Finset.sum_apply, B.evalWithin_smul, Pi.smul_apply, hf_bc,
        smul_eq_mul, Pi.zero_apply] at hi
      simpa [Pi.single_apply] using hi
    have hmat : (Matrix.of fun i k : Fin n ↦ B.evalWithin (f k) i) = 1 := by
      ext i k
      simp [hf_bc k, Matrix.one_apply, Pi.single_apply]
    have hdet : (Matrix.of fun i k : Fin n ↦ B.evalWithin (f k) i).det ≠ 0 := by
      rw [hmat, Matrix.det_one]
      exact one_ne_zero
    rw [det_ne_zero_iff_of_basis L M B hf_sol hf_li] at hdet
    exact (homBVPUnique_iff_det_ne_zero L M B).mpr hdet

/-- Equivalence between `ODE.HomBVPUnique L M B` and existence and uniqueness (on `[a, b] × [a, b]`)
of a Green's function `ODE.IsTwoPointGreen L M B`. -/
theorem homBVPUnique_iff_existsUnique_twoPointGreen (L : LinearDiffOp a b n) (M : ℝ)
    (B : TwoPointBC a b n) :
    HomBVPUnique L M B ↔
      ((∃ g : ℝ → ℝ → ℝ, IsTwoPointGreen L M B g) ∧
       (∀ g₁ g₂ : ℝ → ℝ → ℝ, IsTwoPointGreen L M B g₁ → IsTwoPointGreen L M B g₂ →
        ∀ t ∈ Set.Icc a b, ∀ s ∈ Set.Icc a b, g₁ t s = g₂ t s)) := by
  constructor
  · intro huniq
    refine ⟨⟨twoPointGreen L M B, isTwoPointGreen_twoPointGreen huniq⟩,
      fun g₁ g₂ hg₁ hg₂ t ht s hs ↦ ?_⟩
    exact (hg₁.eqOn_twoPointGreen huniq t ht s hs).trans
      (hg₂.eqOn_twoPointGreen huniq t ht s hs).symm
  · rintro ⟨⟨g, hg⟩, hg_uniq⟩
    rw [homBVPUnique_iff]
    intro h hh_sol hh_bc
    have hgTilde := isTwoPointGreen_add_hom hg hh_sol hh_bc
    have hm : (a + b) / 2 ∈ Set.Icc a b := ⟨by linarith [L.hab], by linarith [L.hab]⟩
    intro t ht
    have heq := hg_uniq _ g hgTilde hg t ht ((a + b) / 2) hm
    exact add_left_cancel (heq.trans (add_zero _).symm)

/-- Equivalence between existence and uniqueness of a Green's function `ODE.IsTwoPointGreen L M B`
and existence and uniqueness of a canonical boundary basis. -/
theorem existsUnique_twoPointGreen_iff_existsUnique_omega
    (L : LinearDiffOp a b n) (M : ℝ) (B : TwoPointBC a b n) :
    ((∃ g : ℝ → ℝ → ℝ, IsTwoPointGreen L M B g) ∧
      (∀ g₁ g₂ : ℝ → ℝ → ℝ, IsTwoPointGreen L M B g₁ → IsTwoPointGreen L M B g₂ →
        ∀ t ∈ Set.Icc a b, ∀ s ∈ Set.Icc a b, g₁ t s = g₂ t s)) ↔
    ((∃ f : Fin n → ℝ → ℝ,
      ∀ i : Fin n, IsLinearBVPSol L M B 0 (Pi.single i 1) (f i)) ∧
      (∀ f₁ f₂ : Fin n → ℝ → ℝ,
        (∀ i : Fin n, IsLinearBVPSol L M B 0 (Pi.single i 1) (f₁ i)) →
        (∀ i : Fin n, IsLinearBVPSol L M B 0 (Pi.single i 1) (f₂ i)) →
        ∀ i : Fin n, Set.EqOn (f₁ i) (f₂ i) (Set.Icc a b))) :=
  (homBVPUnique_iff_existsUnique_twoPointGreen L M B).symm.trans
    (homBVPUnique_iff_existsUnique_omega L M B)

private lemma isLinearBVPSol_congr {L : LinearDiffOp a b n} {M : ℝ} {B : TwoPointBC a b n}
    {σ : C(Set.Icc a b, ℝ)} {h : Fin n → ℝ} {u v : ℝ → ℝ}
    (hu : IsLinearBVPSol L M B σ h u) (huv : Set.EqOn u v (Set.Icc a b)) :
    IsLinearBVPSol L M B σ h v := by
  refine ⟨hu.1.congr huv.symm, fun t ht ↦ ?_, ?_⟩
  · rw [L.applyWithin_congr huv.symm ht, ← huv ht]
    exact hu.2.1 t ht
  · rw [B.evalWithin_congr L.hab huv.symm, hu.2.2]

private lemma eqOn_ivpSol_sub_integral_twoPointGreen (L : LinearDiffOp a b n) (M : ℝ)
    (B : TwoPointBC a b n) (σ : C(Set.Icc a b, ℝ)) :
    let w : ℝ → ℝ := ivpSol L M (fun s ↦ σ (Set.projIcc a b L.hab.le s)) a 0
    Set.EqOn (fun t ↦ w t - ∑ k : Fin n, B.eval w k * omegaBasis L M B k t)
      (fun t ↦ ∫ s in a..b, twoPointGreen L M B t s * σ (Set.projIcc a b L.hab.le s))
      (Set.Icc a b) := by
  intro w
  let σ_ext : ℝ → ℝ := fun s ↦ σ (Set.projIcc a b L.hab.le s)
  have hσ_ext : Continuous σ_ext := σ.continuous.comp continuous_projIcc
  have hw_deriv : ∀ j : Fin n, ∀ t : ℝ,
      iteratedDeriv j w t =
        ∫ s in a..t, iteratedDeriv j (fun τ ↦ cauchyGreenKernel L M τ s) t * σ_ext s := by
    intro j t
    rw [iteratedDeriv_ivpSol_lt L M hσ_ext a 0 j.isLt t]
    simp only [map_zero, zero_add]
    let eLast : Fin n → ℝ := Pi.single ⟨n - 1, Nat.sub_lt L.hn Nat.one_pos⟩ 1
    let proj_j : (Fin n → ℝ) →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
      { toFun := fun y ↦ y j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    let T : (Fin n → ℝ) →L[ℝ] ℝ := proj_j.comp (TauCeti.dysonSeriesLeft (companionOp L M) t)
    have hint : IntervalIntegrable
        (fun s ↦ TauCeti.dysonSeries (-companionOp L M) s (σ_ext s • eLast)) volume a t :=
      ((TauCeti.continuous_dysonSeries (continuous_companionOp L M).neg).clm_apply
        (hσ_ext.smul continuous_const)).intervalIntegrable a t
    have hcomm := T.intervalIntegral_comp_comm hint
    have hT_eq : ∀ s : ℝ, T (TauCeti.dysonSeries (-companionOp L M) s (σ_ext s • eLast)) =
        iteratedDeriv j (fun τ ↦ cauchyGreenKernel L M τ s) t * σ_ext s := fun s ↦ by
      rw [(TauCeti.dysonSeries (-companionOp L M) s).map_smul (σ_ext s) eLast, T.map_smul,
        smul_eq_mul, mul_comm]
      exact congrArg (· * σ_ext s) (iteratedDeriv_cauchyGreenKernel_lt L M j.isLt t s).symm
    change T (∫ s in a..t, TauCeti.dysonSeries (-companionOp L M) s (σ_ext s • eLast)) = _
    rw [← hcomm]
    exact intervalIntegral.integral_congr fun s _ ↦ hT_eq s
  have hw_eval : ∀ k : Fin n, B.eval w k =
      ∑ j : Fin n, B.beta k j *
        ∫ s in a..b, iteratedDeriv j (fun τ ↦ cauchyGreenKernel L M τ s) b * σ_ext s := fun k ↦ by
    rw [B.eval_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have ha0 : iteratedDeriv j w a = 0 := by
      simpa [w] using iteratedDeriv_ivpSol_initial L M hσ_ext a 0 j
    rw [ha0, mul_zero, zero_add, hw_deriv j b]
  intro t ht
  change w t - ∑ k : Fin n, B.eval w k * omegaBasis L M B k t =
    ∫ s in a..b, twoPointGreen L M B t s * σ_ext s
  have hker_cont : ∀ j : Fin n,
      Continuous (fun s ↦ iteratedDeriv j (fun τ ↦ cauchyGreenKernel L M τ s) b * σ_ext s) :=
    fun j ↦ ((continuous_iteratedDeriv_cauchyGreenKernel L M j.isLt.le).comp
      (continuous_const.prodMk continuous_id)).mul hσ_ext
  have hsplit1 : IntervalIntegrable
      (fun s ↦ (if s ≤ t then cauchyGreenKernel L M t s else 0) * σ_ext s) volume a t := by
    have hc : IntervalIntegrable (fun s ↦ cauchyGreenKernel L M t s * σ_ext s) volume a t :=
      (((continuous_cauchyGreenKernel L M).comp
        (continuous_const.prodMk continuous_id)).mul hσ_ext).intervalIntegrable a t
    refine ⟨hc.1.congr_fun (fun s hs ↦ by simp [hs.2]) measurableSet_Ioc, ?_⟩
    rw [Set.Ioc_eq_empty ht.1.not_gt]
    exact integrableOn_empty
  have hsplit2 : IntervalIntegrable
      (fun s ↦ (if s ≤ t then cauchyGreenKernel L M t s else 0) * σ_ext s) volume t b := by
    refine ⟨integrableOn_zero.congr_fun (fun s hs ↦ by simp [not_le.mpr hs.1])
      measurableSet_Ioc, ?_⟩
    rw [Set.Ioc_eq_empty ht.2.not_gt]
    exact integrableOn_empty
  have hint1 : IntervalIntegrable
      (fun s ↦ (if s ≤ t then cauchyGreenKernel L M t s else 0) * σ_ext s) volume a b :=
    hsplit1.trans hsplit2
  have hint2 : IntervalIntegrable (fun s ↦ (∑ k : Fin n,
      (∑ j : Fin n, B.beta k j * iteratedDeriv j (fun τ ↦ cauchyGreenKernel L M τ s) b) *
        omegaBasis L M B k t) * σ_ext s) volume a b := by
    refine Continuous.intervalIntegrable ?_ a b
    refine Continuous.mul (continuous_fintype_sum _ fun k ↦ Continuous.mul ?_ continuous_const)
      hσ_ext
    refine continuous_fintype_sum _ fun j ↦ continuous_const.mul ?_
    exact (continuous_iteratedDeriv_cauchyGreenKernel L M j.isLt.le).comp
      (continuous_const.prodMk continuous_id)
  have hfirst : (∫ s in a..b, (if s ≤ t then cauchyGreenKernel L M t s else 0) * σ_ext s) =
      w t := by
    rw [← intervalIntegral.integral_add_adjacent_intervals hsplit1 hsplit2]
    have hI1 : (∫ s in a..t, (if s ≤ t then cauchyGreenKernel L M t s else 0) * σ_ext s) =
        ∫ s in a..t, cauchyGreenKernel L M t s * σ_ext s := by
      refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun s hs ↦ ?_)
      rw [Set.uIoc_of_le ht.1] at hs
      simp [hs.2]
    have hI2 : (∫ s in t..b, (if s ≤ t then cauchyGreenKernel L M t s else 0) * σ_ext s) = 0 := by
      convert intervalIntegral.integral_zero (a := t) (b := b) using 1
      refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun s hs ↦ ?_)
      rw [Set.uIoc_of_le ht.2] at hs
      simp [not_le.mpr hs.1]
    rw [hI1, hI2, add_zero]
    simpa using (hw_deriv ⟨0, L.hn⟩ t).symm
  have hsecond : (∫ s in a..b, (∑ k : Fin n,
      (∑ j : Fin n, B.beta k j * iteratedDeriv j (fun τ ↦ cauchyGreenKernel L M τ s) b) *
        omegaBasis L M B k t) * σ_ext s) =
      ∑ k : Fin n, B.eval w k * omegaBasis L M B k t := by
    have hrew : (fun s ↦ (∑ k : Fin n,
        (∑ j : Fin n, B.beta k j * iteratedDeriv j (fun τ ↦ cauchyGreenKernel L M τ s) b) *
          omegaBasis L M B k t) * σ_ext s) =
        fun s ↦ ∑ k : Fin n, ∑ j : Fin n,
          (B.beta k j * omegaBasis L M B k t) *
            (iteratedDeriv j (fun τ ↦ cauchyGreenKernel L M τ s) b * σ_ext s) := by
      ext s
      simp_rw [Finset.sum_mul, mul_assoc]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hrew, intervalIntegral_fintype_sum
      (f := fun k s ↦ ∑ j : Fin n, (B.beta k j * omegaBasis L M B k t) *
        (iteratedDeriv j (fun τ ↦ cauchyGreenKernel L M τ s) b * σ_ext s)) a b
      (fun k ↦ Continuous.intervalIntegrable (continuous_fintype_sum _ fun j ↦
        continuous_const.mul (hker_cont j)) a b)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [intervalIntegral_fintype_sum
      (f := fun j s ↦ (B.beta k j * omegaBasis L M B k t) *
        (iteratedDeriv j (fun τ ↦ cauchyGreenKernel L M τ s) b * σ_ext s)) a b
      (fun j ↦ (continuous_const.mul (hker_cont j)).intervalIntegrable a b),
      hw_eval k, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [intervalIntegral.integral_const_mul]
    ring
  have hsub_fn : (fun s ↦ twoPointGreen L M B t s * σ_ext s) =
      (fun s ↦ (if s ≤ t then cauchyGreenKernel L M t s else 0) * σ_ext s) -
      (fun s ↦ (∑ k : Fin n,
        (∑ j : Fin n, B.beta k j * iteratedDeriv j (fun τ ↦ cauchyGreenKernel L M τ s) b) *
          omegaBasis L M B k t) * σ_ext s) := by
    ext s
    simp [twoPointGreen, sub_mul]
  rw [hsub_fn]
  change _ = ∫ s in a..b,
    ((fun s ↦ (if s ≤ t then cauchyGreenKernel L M t s else 0) * σ_ext s) s -
     (fun s ↦ (∑ k : Fin n,
       (∑ j : Fin n, B.beta k j * iteratedDeriv j (fun τ ↦ cauchyGreenKernel L M τ s) b) *
         omegaBasis L M B k t) * σ_ext s) s)
  rw [intervalIntegral.integral_sub hint1 hint2, hfirst, hsecond]

/-- **Regularity of the two-point Green integral.** For any `σ ∈ C([a, b], ℝ)`, the Green
integral `t ↦ ∫ s in a..b, twoPointGreen L M B t s * σ (Set.projIcc a b L.hab.le s)` belongs to
`C^n([a, b], ℝ)` unconditionally (even without assuming `HomBVPUnique L M B`). -/
theorem contDiffOn_integral_twoPointGreen (L : LinearDiffOp a b n) (M : ℝ)
    (B : TwoPointBC a b n) (σ : C(Set.Icc a b, ℝ)) :
    ContDiffOn ℝ n
      (fun t ↦ ∫ s in a..b, twoPointGreen L M B t s * σ (Set.projIcc a b L.hab.le s))
      (Set.Icc a b) := by
  have hσ_ext : Continuous (fun s ↦ σ (Set.projIcc a b L.hab.le s)) :=
    σ.continuous.comp continuous_projIcc
  let w : ℝ → ℝ := ivpSol L M (fun s ↦ σ (Set.projIcc a b L.hab.le s)) a 0
  have hw_cd : ContDiff ℝ n w := contDiff_ivpSol L M hσ_ext a 0
  have hS_cd : ContDiff ℝ n (fun t ↦ ∑ k : Fin n, B.eval w k * omegaBasis L M B k t) :=
    ContDiff.sum fun k _ ↦ contDiff_const.mul (contDiff_omegaBasis L M B k)
  exact (hw_cd.sub hS_cd).contDiffOn.congr
    (eqOn_ivpSol_sub_integral_twoPointGreen L M B σ).symm

/-- **Green's integral representation for semi-homogeneous two-point BVPs.** Under
`ODE.HomBVPUnique L M B`, for every forcing `σ ∈ C([a, b], ℝ)`, the Green integral
`v t = ∫ s in a..b, twoPointGreen L M B t s * σ (Set.projIcc a b L.hab.le s)` solves
`(L + M) v = σ` on `[a, b]` with homogeneous boundary condition `B v = 0`. -/
theorem integral_twoPointGreen_isLinearBVPSol {L : LinearDiffOp a b n} {M : ℝ}
    {B : TwoPointBC a b n} (huniq : HomBVPUnique L M B) (σ : C(Set.Icc a b, ℝ)) :
    IsLinearBVPSol L M B σ 0
      (fun t ↦ ∫ s in a..b, twoPointGreen L M B t s * σ (Set.projIcc a b L.hab.le s)) := by
  let σ_ext : ℝ → ℝ := fun s ↦ σ (Set.projIcc a b L.hab.le s)
  have hσ_ext : Continuous σ_ext := σ.continuous.comp continuous_projIcc
  let w : ℝ → ℝ := ivpSol L M σ_ext a 0
  have hw_cd : ContDiff ℝ n w := contDiff_ivpSol L M hσ_ext a 0
  let u : ℝ → ℝ := fun t ↦ w t - ∑ k : Fin n, B.eval w k * omegaBasis L M B k t
  have hu_sol : IsLinearBVPSol L M B σ 0 u := by
    let S : ℝ → ℝ := fun t ↦ ∑ k : Fin n, B.eval w k * omegaBasis L M B k t
    have hS_eq : S = ∑ k : Fin n, B.eval w k • omegaBasis L M B k := by
      ext t; simp [S, Finset.sum_apply, smul_eq_mul]
    have hS_cd : ContDiff ℝ n S :=
      ContDiff.sum fun k _ ↦ contDiff_const.mul (contDiff_omegaBasis L M B k)
    have hu_cd : ContDiff ℝ n u := hw_cd.sub hS_cd
    refine isLinearBVPSol_of_contDiff hu_cd (fun t ht ↦ ?_) ?_
    · have hS_sol : IsHomDiffSol L M S := by
        rw [hS_eq]
        exact isHomDiffSol_sum Finset.univ _
          fun k _ ↦ isHomDiffSol_smul (B.eval w k) (isHomDiffSol_omegaBasis L M B k)
      have hS_ode : L.apply S t + M * S t = 0 := by
        rw [← L.applyWithin_eq_apply (uniqueDiffOn_Icc L.hab) ht hS_cd.contDiffAt]
        exact hS_sol.2 t ht
      have hw_ode : L.apply w t + M * w t = σ ⟨t, ht⟩ := by
        simpa [w, σ_ext, Set.projIcc_of_mem L.hab.le ht] using apply_ivpSol L M hσ_ext a 0 t
      have hu_eq : u = w - S := rfl
      rw [hu_eq, L.apply_sub hw_cd.contDiffAt hS_cd.contDiffAt, Pi.sub_apply, mul_sub]
      linarith
    · have hu_eq : u = w - S := rfl
      rw [hu_eq, B.eval_sub (hw_cd.contDiffAt (x := a)) (hS_cd.contDiffAt (x := a))
          (hw_cd.contDiffAt (x := b)) (hS_cd.contDiffAt (x := b)),
        eval_sum_smul B (B.eval w) (omegaBasis L M B) (contDiff_omegaBasis L M B)]
      ext i
      simp [eval_omegaBasis huniq, Pi.single_apply]
  exact isLinearBVPSol_congr hu_sol (eqOn_ivpSol_sub_integral_twoPointGreen L M B σ)

/-- **Green's integral representation for any Green's function.** Under `ODE.HomBVPUnique L M B`,
for any `g` satisfying `ODE.IsTwoPointGreen L M B g` and any forcing `σ ∈ C([a, b], ℝ)`,
`v t = ∫ s in a..b, g t s * σ (Set.projIcc a b L.hab.le s)` satisfies
`ODE.IsLinearBVPSol L M B σ 0 v`. -/
theorem integral_isTwoPointGreen_isLinearBVPSol {L : LinearDiffOp a b n} {M : ℝ}
    {B : TwoPointBC a b n} (huniq : HomBVPUnique L M B) {g : ℝ → ℝ → ℝ}
    (hg : IsTwoPointGreen L M B g) (σ : C(Set.Icc a b, ℝ)) :
    IsLinearBVPSol L M B σ 0
      (fun t ↦ ∫ s in a..b, g t s * σ (Set.projIcc a b L.hab.le s)) := by
  refine isLinearBVPSol_congr (integral_twoPointGreen_isLinearBVPSol huniq σ) fun t ht ↦ ?_
  refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun s hs ↦ ?_)
  rw [Set.uIoc_of_le L.hab.le] at hs
  rw [hg.eqOn_twoPointGreen huniq t ht s (Set.Ioc_subset_Icc_self hs)]

/-- **Full inhomogeneous BVP representation formula.** Under `ODE.HomBVPUnique L M B`, for every
forcing `σ ∈ C([a, b], ℝ)` and boundary vector `h : Fin n → ℝ`, the unique solution of
`(L + M) u = σ`, `B u = h` on `[a, b]` is
`u t = (∫ s in a..b, twoPointGreen L M B t s * σ (Set.projIcc a b L.hab.le s)) +`
`∑ i, h i * omegaBasis L M B i t`. -/
theorem integral_add_omegaBasis_isLinearBVPSol {L : LinearDiffOp a b n} {M : ℝ}
    {B : TwoPointBC a b n} (huniq : HomBVPUnique L M B) (σ : C(Set.Icc a b, ℝ))
    (h : Fin n → ℝ) :
    IsLinearBVPSol L M B σ h
      (fun t ↦ (∫ s in a..b, twoPointGreen L M B t s * σ (Set.projIcc a b L.hab.le s)) +
        ∑ i : Fin n, h i * omegaBasis L M B i t) := by
  let v : ℝ → ℝ := fun t ↦ ∫ s in a..b, twoPointGreen L M B t s * σ (Set.projIcc a b L.hab.le s)
  have hv := integral_twoPointGreen_isLinearBVPSol huniq σ
  let S : ℝ → ℝ := fun t ↦ ∑ i : Fin n, h i * omegaBasis L M B i t
  have hS_eq : S = ∑ i : Fin n, h i • omegaBasis L M B i := by
    ext t
    simp [S, Finset.sum_apply, smul_eq_mul]
  have hS_sol : IsHomDiffSol L M S := by
    rw [hS_eq]
    exact isHomDiffSol_sum Finset.univ _
      fun i _ ↦ isHomDiffSol_smul (h i) (isHomDiffSol_omegaBasis L M B i)
  have hS_bc : B.evalWithin S = h := by
    rw [evalWithin_sum_smul L.hab B h (omegaBasis L M B)
      fun i ↦ (contDiff_omegaBasis L M B i).contDiffOn]
    ext r
    simp [evalWithin_omegaBasis huniq, Pi.single_apply]
  refine ⟨hv.1.add hS_sol.1, fun t ht ↦ ?_, ?_⟩
  · have hsum : (fun t ↦ v t + S t) = v + S := rfl
    rw [hsum, L.applyWithin_add ht (uniqueDiffOn_Icc L.hab) (hv.1 t ht) (hS_sol.1 t ht),
      Pi.add_apply, mul_add]
    linarith [hv.2.1 t ht, hS_sol.2 t ht]
  · have hsum : (fun t ↦ v t + S t) = v + S := rfl
    rw [hsum, B.evalWithin_add L.hab hv.1 hS_sol.1, hv.2.2, hS_bc, zero_add]

/-- Uniqueness of the Green integral representation: under `ODE.HomBVPUnique L M B`, any solution
`u` of `ODE.IsLinearBVPSol L M B σ 0 u` agrees on `[a, b]` with the Green integral against
`ODE.twoPointGreen L M B`. -/
theorem eqOn_integral_twoPointGreen_of_isLinearBVPSol {L : LinearDiffOp a b n} {M : ℝ}
    {B : TwoPointBC a b n} (huniq : HomBVPUnique L M B) {σ : C(Set.Icc a b, ℝ)}
    {u : ℝ → ℝ} (hu : IsLinearBVPSol L M B σ 0 u) :
    Set.EqOn u
      (fun t ↦ ∫ s in a..b, twoPointGreen L M B t s * σ (Set.projIcc a b L.hab.le s))
      (Set.Icc a b) := by
  have hsub := huniq _ (isLinearBVPSol_sub hu (integral_twoPointGreen_isLinearBVPSol huniq σ))
  intro t ht
  exact sub_eq_zero.mp (hsub ht)

/-- Uniqueness of the Green integral representation for any `ODE.IsTwoPointGreen L M B g`. -/
theorem eqOn_integral_isTwoPointGreen_of_isLinearBVPSol {L : LinearDiffOp a b n} {M : ℝ}
    {B : TwoPointBC a b n} (huniq : HomBVPUnique L M B) {g : ℝ → ℝ → ℝ}
    (hg : IsTwoPointGreen L M B g) {σ : C(Set.Icc a b, ℝ)} {u : ℝ → ℝ}
    (hu : IsLinearBVPSol L M B σ 0 u) :
    Set.EqOn u (fun t ↦ ∫ s in a..b, g t s * σ (Set.projIcc a b L.hab.le s)) (Set.Icc a b) := by
  have hsub := huniq _ (isLinearBVPSol_sub hu (integral_isTwoPointGreen_isLinearBVPSol huniq hg σ))
  intro t ht
  exact sub_eq_zero.mp (hsub ht)

end CharacterizationAndRepresentation

/-! ### 4. Concrete Second-Order Dirichlet Green's Function Witness -/

section Witnesses

/-- Closed-form Green's function for the second-order Dirichlet problem $u'' = \sigma$,
$u(0) = u(1) = 0$ on `[0, 1]`. -/
noncomputable def dirichletGreen (t s : ℝ) : ℝ :=
  (if s ≤ t then t - s else 0) - (1 - s) * t

/-- Definitional formula for `ODE.dirichletGreen`. -/
theorem dirichletGreen_def (t s : ℝ) :
    dirichletGreen t s = (if s ≤ t then t - s else 0) - (1 - s) * t :=
  rfl

/-- Evaluation of `ODE.twoPointGreen` for `dirichletOp 0 1 zero_lt_one` and `dirichletBC 0 1` on
`[0, 1] × [0, 1]`. -/
theorem twoPointGreen_dirichlet_eq :
    ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ s ∈ Set.Icc (0 : ℝ) 1,
      twoPointGreen (dirichletOp 0 1 zero_lt_one) 0 (dirichletBC 0 1) t s =
        (if s ≤ t then t - s else 0) - (1 - s) * t := by
  let L := dirichletOp 0 1 zero_lt_one
  let B := dirichletBC 0 1
  have huniq : HomBVPUnique L 0 B := homBVPUnique_dirichlet zero_lt_one
  have hC : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ τ ∈ Set.Icc (0 : ℝ) 1,
      cauchyGreenKernel L 0 τ s = τ - s := by
    intro s hs
    let φ : ℝ → ℝ := fun τ ↦ τ - s
    have hφ_cd : ContDiff ℝ 2 φ := contDiff_id.sub contDiff_const
    have hφ_eq : Set.EqOn φ (fun τ ↦ cauchyGreenKernel L 0 τ s) (Set.Icc 0 1) := by
      refine eqOn_ivpSol_of_contDiffOn L 0 continuous_zero zero_lt_one
        hφ_cd.contDiffOn (fun τ hτ ↦ ?_) hs (fun j ↦ ?_)
      · rw [L.applyWithin_eq_apply (uniqueDiffOn_Icc zero_lt_one) hτ hφ_cd.contDiffAt, L.apply_def]
        have hd : deriv φ = fun _ : ℝ ↦ (1 : ℝ) := funext fun _ ↦ by simp [φ]
        have h2 : iteratedDeriv 2 φ τ = 0 := by rw [iteratedDeriv_succ, iteratedDeriv_one, hd]; simp
        dsimp only [L]; simp [h2]
      · rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one)
          (hφ_cd.contDiffAt.of_le (Nat.cast_le.mpr j.isLt.le)) hs]
        fin_cases j <;> simp [φ]
    exact fun τ hτ ↦ (hφ_eq hτ).symm
  have hω₁ : ∀ t ∈ Set.Icc (0 : ℝ) 1, omegaBasis L 0 B 1 t = t := by
    let ψ : ℝ → ℝ := fun t ↦ t
    have hψ_cd : ContDiff ℝ 2 ψ := contDiff_id
    have hψ_sol : IsHomDiffSol L 0 ψ := by
      refine isHomDiffSol_of_contDiff hψ_cd fun τ _ ↦ ?_
      have h2 : iteratedDeriv 2 ψ τ = 0 := by rw [iteratedDeriv_succ, iteratedDeriv_one]; simp [ψ]
      dsimp only [L]; simp [LinearDiffOp.apply_def, h2]
    have hψ_bc : B.evalWithin ψ = Pi.single 1 1 := by
      rw [B.evalWithin_eq_eval zero_lt_one hψ_cd.contDiffAt hψ_cd.contDiffAt]
      ext i; dsimp only [B]; fin_cases i <;> simp [TwoPointBC.eval_apply, ψ]
    intro t ht
    have h1 := linearCombination_omegaBasis_eqOn huniq hψ_sol ht
    simp only [Fin.sum_univ_two, Fin.isValue, hψ_bc, Pi.single_apply, Fin.reduceEq, ↓reduceIte,
      zero_smul, one_smul] at h1
    simpa using h1.symm
  have hB0 : ∀ j : Fin 2, B.beta 0 j = 0 := fun j ↦ by dsimp only [B]; fin_cases j <;> simp
  have hB1 : B.beta 1 0 = 1 ∧ B.beta 1 1 = 0 := by dsimp only [B]; simp
  intro t ht s hs
  rw [twoPointGreen_def]
  have hCts : cauchyGreenKernel L 0 t s = t - s := hC s hs t ht
  have hC1s : cauchyGreenKernel L 0 1 s = 1 - s := hC s hs 1 (right_mem_Icc.mpr zero_le_one)
  have hsum : (∑ k : Fin 2,
      (∑ j : Fin 2, B.beta k j * iteratedDeriv j (fun τ ↦ cauchyGreenKernel L 0 τ s) 1) *
        omegaBasis L 0 B k t) = (1 - s) * t := by
    rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [hB0, hB1, zero_mul, add_zero, zero_add, one_mul, Fin.val_zero,
      iteratedDeriv_zero, hC1s, hω₁ t ht]
  rw [hCts, hsum]

/-- `ODE.dirichletGreen` is a Green's function for `dirichletOp 0 1 zero_lt_one` and
`dirichletBC 0 1` on `[0, 1]`. -/
theorem isTwoPointGreen_dirichletGreen :
    IsTwoPointGreen (dirichletOp 0 1 zero_lt_one) 0 (dirichletBC 0 1) dirichletGreen :=
  (isTwoPointGreen_twoPointGreen (homBVPUnique_dirichlet zero_lt_one)).congr
    twoPointGreen_dirichlet_eq

end Witnesses

end ODE
