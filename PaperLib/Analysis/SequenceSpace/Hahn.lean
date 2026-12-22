/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Noncompactness.Operator
public import PaperLib.Analysis.SequenceSpace.BKSpace

import Mathlib.Analysis.PSeries

/-!
# Generalized Hahn Sequence Spaces and Hausdorff Measure of Noncompactness

Develops the forward difference operator `SequenceSpace.forwardDiff`, the generalized Hahn
sequence space `SequenceSpace.GenHahnSpace` over `[RCLike 𝕜]` for weights `d : ℕ → 𝕜` bounded
below in norm (`∃ c : ℝ, 0 < c ∧ ∀ n, c ≤ ‖d n‖`), its isometric equivalence
`SequenceSpace.GenHahnSpace.toLpEquiv` with $\ell^1(\mathbb{N}, \mathbb{K})$, its BK-space
structure and AK-property under monotone or bounded weights (with separation witnesses), and exact
tail-limit formulas for the Hausdorff measure of noncompactness in `lp` ($1 \le p < \infty$),
`GenHahnSpace`, and `C(X, GenHahnSpace d hd)` for compact `X`.

## Main declarations

* `SequenceSpace.forwardDiff`, `forwardDiff_def`, `forwardDiff_apply`, `forwardDiff_zero`,
  `forwardDiff_neg`, `forwardDiff_add`, `forwardDiff_sub`, `forwardDiff_smul`,
  `sum_forwardDiff_eq_sub`, `sum_forwardDiff_add_eq_sub`.
* `SequenceSpace.MemGenHahn`, `memGenHahn_def`, `MemGenHahn.of_monotone`,
  `MemGenHahn.of_bddAbove`, `SequenceSpace.exists_pos_le_norm_of_monotone`,
  `SequenceSpace.GenHahnSpace`, `GenHahnSpace.norm_def`, `GenHahnSpace.norm_apply_le`,
  `GenHahnSpace.toLpEquiv`, `GenHahnSpace.instCompleteSpace`, `GenHahnSpace.toSeqLM`,
  `GenHahnSpace.isBKSpace`.
* `GenHahnSpace.unitVec`, `GenHahnSpace.seqSection`, `GenHahnSpace.norm_sub_seqSection`,
  `GenHahnSpace.isAKSpace_of_monotone`, `GenHahnSpace.isAKSpace_of_bddAbove`,
  `GenHahnSpace.exists_not_isAKSpace`, `GenHahnSpace.exists_unbounded_eval_of_not_bddBelow`,
  `GenHahnSpace.exists_norm_sub_seqSection_ne_tail`.
* `lp.hausdorffNoncompactness_eq_limsup`, `lp.hausdorffNoncompactness_eq_tendsto`,
  `lp.hausdorffNoncompactness_one_eq_tendsto`, `GenHahnSpace.hausdorffNoncompactness_eq_tendsto`,
  `GenHahnSpace.hausdorffNoncompactness_eq_iInf`,
  `GenHahnSpace.hausdorffNoncompactness_eq_limUnder`,
  `GenHahnSpace.tendsto_iSup_tail_continuousMap`.

## References

* Khurshida Parvin, Bipan Hazarika, Awad A. Bakery, *Solvability of Infinite Systems of
  Nonlinear Caputo Fractional Differential equations in generalized Hahn Sequence Space*,
  arXiv:2509.06959 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Set Topology
open scoped ENNReal

namespace SequenceSpace

/-! ### Section 1: Forward difference operator -/

section ForwardDiff

/-- The forward difference operator `(Δ x)_n = x_n - x_{n + 1}` on sequences. -/
def forwardDiff {G : Type*} [Sub G] (x : ℕ → G) (n : ℕ) : G := x n - x (n + 1)

/-- Definitional unfolding of `forwardDiff`. -/
theorem forwardDiff_def {G : Type*} [Sub G] (x : ℕ → G) :
    forwardDiff x = fun n ↦ x n - x (n + 1) := (rfl)

@[simp, grind =]
theorem forwardDiff_apply {G : Type*} [Sub G] (x : ℕ → G) (n : ℕ) :
    forwardDiff x n = x n - x (n + 1) := (rfl)

@[simp, grind =]
theorem forwardDiff_zero {G : Type*} [AddGroup G] : forwardDiff (0 : ℕ → G) = 0 := by ext n; simp

@[simp, grind =]
theorem forwardDiff_neg {G : Type*} [AddCommGroup G] (x : ℕ → G) :
    forwardDiff (-x) = -forwardDiff x := by ext n; simp only [forwardDiff_apply, Pi.neg_apply]; abel

@[simp, grind =] theorem forwardDiff_add {G : Type*} [AddCommGroup G] (x y : ℕ → G) :
    forwardDiff (x + y) = forwardDiff x + forwardDiff y := by
  ext n; simp only [forwardDiff_apply, Pi.add_apply]; abel

@[simp, grind =] theorem forwardDiff_sub {G : Type*} [AddCommGroup G] (x y : ℕ → G) :
    forwardDiff (x - y) = forwardDiff x - forwardDiff y := by
  ext n; simp only [forwardDiff_apply, Pi.sub_apply]; abel

@[simp, grind =] theorem forwardDiff_smul {R G : Type*} [AddGroup G] [DistribSMul R G] (c : R)
    (x : ℕ → G) : forwardDiff (c • x) = c • forwardDiff x := by ext n; simp [smul_sub]

/-- Telescoping sum of forward differences: `∑ k < n, Δ x_k = x_0 - x_n`. -/
theorem sum_forwardDiff_eq_sub {G : Type*} [AddCommGroup G] (x : ℕ → G) (n : ℕ) :
    ∑ k ∈ Finset.range n, forwardDiff x k = x 0 - x n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih, forwardDiff_apply, sub_add_sub_cancel]

/-- Shifted telescoping sum of forward differences: `∑ k < N, Δ x_{n + k} = x_n - x_{n + N}`. -/
theorem sum_forwardDiff_add_eq_sub {G : Type*} [AddCommGroup G] (x : ℕ → G) (n N : ℕ) :
    ∑ k ∈ Finset.range N, forwardDiff x (n + k) = x n - x (n + N) := by
  simpa only [forwardDiff_apply, add_zero, add_assoc] using
    sum_forwardDiff_eq_sub (fun k ↦ x (n + k)) N

end ForwardDiff

/-! ### Section 2: Generalized Hahn membership predicate -/

section MemGenHahn

variable {𝕜 : Type*} [RCLike 𝕜]

/-- Membership in the generalized Hahn sequence space `h_d`: null sequences whose weighted forward
differences `‖d n‖ * ‖forwardDiff x n‖` are summable. -/
def MemGenHahn (d : ℕ → 𝕜) (x : ℕ → 𝕜) : Prop :=
  MemC0Seq x ∧ Summable fun n ↦ ‖d n‖ * ‖forwardDiff x n‖

/-- Definitional unfolding of `MemGenHahn`. -/
theorem memGenHahn_def (d x : ℕ → 𝕜) :
    MemGenHahn d x ↔ MemC0Seq x ∧ Summable fun n ↦ ‖d n‖ * ‖forwardDiff x n‖ := Iff.rfl

/-- The zero sequence lies in `MemGenHahn d`. -/
theorem memGenHahn_zero (d : ℕ → 𝕜) : MemGenHahn d 0 :=
  ⟨(memC0Seq_def _).2 tendsto_const_nhds, by simp⟩

/-- `MemGenHahn d` is closed under negation. -/
theorem MemGenHahn.neg {d x : ℕ → 𝕜} (hx : MemGenHahn d x) : MemGenHahn d (-x) :=
  ⟨(memC0Seq_def _).2 (by simpa only [neg_zero] using
      (show Tendsto (-x) atTop (𝓝 (-0)) from ((memC0Seq_def _).1 hx.1).neg)),
    by simpa only [forwardDiff_neg, Pi.neg_apply, norm_neg] using hx.2⟩

/-- `MemGenHahn d` is closed under pointwise addition. -/
theorem MemGenHahn.add {d x y : ℕ → 𝕜} (hx : MemGenHahn d x) (hy : MemGenHahn d y) :
    MemGenHahn d (x + y) := by
  refine ⟨(memC0Seq_def _).2 (by simpa only [add_zero] using
    (show Tendsto (x + y) atTop (𝓝 (0 + 0)) from
      ((memC0Seq_def _).1 hx.1).add ((memC0Seq_def _).1 hy.1))),
    (hx.2.add hy.2).of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦ ?_⟩
  rw [forwardDiff_add, Pi.add_apply, ← mul_add]
  exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (norm_nonneg _)

/-- `MemGenHahn d` is closed under pointwise subtraction. -/
theorem MemGenHahn.sub {d x y : ℕ → 𝕜} (hx : MemGenHahn d x) (hy : MemGenHahn d y) :
    MemGenHahn d (x - y) := by simpa only [sub_eq_add_neg] using hx.add hy.neg

/-- `MemGenHahn d` is closed under scalar multiplication. -/
theorem MemGenHahn.smul {d : ℕ → 𝕜} (c : 𝕜) {x : ℕ → 𝕜} (hx : MemGenHahn d x) :
    MemGenHahn d (c • x) := by
  refine ⟨(memC0Seq_def _).2 (by simpa only [smul_zero] using
    (show Tendsto (c • x) atTop (𝓝 (c • 0)) from ((memC0Seq_def _).1 hx.1).const_smul c)), ?_⟩
  rw [show (fun n ↦ ‖d n‖ * ‖forwardDiff (c • x) n‖) = fun n ↦ ‖c‖ * (‖d n‖ * ‖forwardDiff x n‖)
    from funext fun n ↦ by rw [forwardDiff_smul, Pi.smul_apply, smul_eq_mul, norm_mul,
      mul_left_comm]]
  exact hx.2.mul_left ‖c‖

/-- Every finitely supported sequence belongs to `MemGenHahn d`. -/
theorem MemFinSeq.memGenHahn (d : ℕ → 𝕜) {x : ℕ → 𝕜} (hx : MemFinSeq x) : MemGenHahn d x := by
  refine ⟨hx.memL1Seq.memCSSeq.memC0Seq, ?_⟩
  classical
  have hx' : (Function.support x).Finite := (memFinSeq_def _).1 hx
  have hsub : (Function.support fun n ↦ ‖d n‖ * ‖forwardDiff x n‖).Finite :=
    (hx'.union (hx'.preimage (add_left_injective 1).injOn)).subset fun n hn ↦ by
      rw [Function.mem_support] at hn; by_contra hne
      simp only [Set.mem_union, Set.mem_preimage, Function.mem_support, not_or, not_not] at hne
      exact hn (by simp [forwardDiff_apply, hne.1, hne.2])
  exact summable_of_ne_finset_zero (s := hsub.toFinset) fun n hn ↦ by
    by_contra hne; exact hn (hsub.mem_toFinset.2 hne)

/-- If the weights are monotone nondecreasing in norm, every null sequence in the weighted
`ℓ¹(d)` space belongs to `MemGenHahn d`. -/
theorem MemGenHahn.of_monotone {d : ℕ → 𝕜} (hm : Monotone fun n ↦ ‖d n‖) {x : ℕ → 𝕜}
    (hx0 : MemC0Seq x) (hx1 : Summable fun n ↦ ‖d n‖ * ‖x n‖) : MemGenHahn d x := by
  refine ⟨hx0, (hx1.add ((summable_nat_add_iff 1).2 hx1)).of_nonneg_of_le (fun _ ↦ by positivity)
    fun n ↦ ?_⟩
  calc ‖d n‖ * ‖forwardDiff x n‖ ≤ ‖d n‖ * ‖x n‖ + ‖d n‖ * ‖x (n + 1)‖ := by
        rw [← mul_add]; exact mul_le_mul_of_nonneg_left (norm_sub_le _ _) (norm_nonneg _)
    _ ≤ ‖d n‖ * ‖x n‖ + ‖d (n + 1)‖ * ‖x (n + 1)‖ :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_right (hm (Nat.le_succ n)) (norm_nonneg _))

/-- If the weights are bounded above in norm, every null sequence of bounded variation (`bv₀`)
belongs to `MemGenHahn d`. -/
theorem MemGenHahn.of_bddAbove {d : ℕ → 𝕜} (hbdd : BddAbove (Set.range fun n ↦ ‖d n‖))
    {x : ℕ → 𝕜} (hx0 : MemC0Seq x) (hx1 : Summable fun n ↦ ‖forwardDiff x n‖) :
    MemGenHahn d x :=
  let ⟨M, hM⟩ := hbdd
  ⟨hx0, (hx1.mul_left M).of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦
    mul_le_mul_of_nonneg_right (hM ⟨n, rfl⟩) (norm_nonneg _)⟩

end MemGenHahn

/-- An increasing weight sequence whose initial term is nonzero satisfies a uniform positive norm
lower bound. -/
theorem exists_pos_le_norm_of_monotone {𝕜 : Type*} [NormedAddCommGroup 𝕜] {d : ℕ → 𝕜}
    (hm : Monotone fun n ↦ ‖d n‖) (hd0 : d 0 ≠ 0) : ∃ c : ℝ, 0 < c ∧ ∀ n, c ≤ ‖d n‖ :=
  ⟨‖d 0‖, norm_pos_iff.mpr hd0, fun n ↦ hm (Nat.zero_le n)⟩

/-! ### Section 3: The Banach BK-space `GenHahnSpace d hd` -/

/-- The generalized Hahn Banach space `h_d` of null sequences `x : ℕ → 𝕜` such that
`∑' n, ‖d n‖ * ‖forwardDiff x n‖ < ∞`, for weights `d : ℕ → 𝕜` uniformly bounded below in norm. -/
@[ext]
structure GenHahnSpace {𝕜 : Type*} [RCLike 𝕜] (d : ℕ → 𝕜)
    (hd : ∃ c : ℝ, 0 < c ∧ ∀ n, c ≤ ‖d n‖) where
  /-- The underlying scalar sequence. -/
  toSeq : ℕ → 𝕜
  /-- Null-sequence condition `toSeq ∈ c₀`. -/
  memC0 : MemC0Seq toSeq
  /-- Summability of weighted forward differences `‖d n‖ * ‖forwardDiff toSeq n‖`. -/
  summable_weightedDiff : Summable fun n ↦ ‖d n‖ * ‖forwardDiff toSeq n‖

namespace GenHahnSpace

section AlgebraAndNorm

variable {𝕜 : Type*} [RCLike 𝕜] {d : ℕ → 𝕜} {hd : ∃ c : ℝ, 0 < c ∧ ∀ n, c ≤ ‖d n‖}

/-- Coercion viewing `x : GenHahnSpace d hd` as a scalar sequence `ℕ → 𝕜`. -/
instance instCoeFun : CoeFun (GenHahnSpace d hd) (fun _ ↦ ℕ → 𝕜) := ⟨GenHahnSpace.toSeq⟩

@[simp] theorem coe_mk (f : ℕ → 𝕜) (hf0 : MemC0Seq f)
    (hf1 : Summable fun n ↦ ‖d n‖ * ‖forwardDiff f n‖) :
    ((⟨f, hf0, hf1⟩ : GenHahnSpace d hd) : ℕ → 𝕜) = f := (rfl)

/-- The `MemGenHahn d` witness attached to every element of `GenHahnSpace d hd`. -/
theorem memGenHahn (x : GenHahnSpace d hd) : MemGenHahn d x := ⟨x.memC0, x.summable_weightedDiff⟩

/-- Zero element of `GenHahnSpace d hd`. -/
instance instZero : Zero (GenHahnSpace d hd) := ⟨⟨0, (memGenHahn_zero d).1, (memGenHahn_zero d).2⟩⟩

/-- Pointwise addition on `GenHahnSpace d hd`. -/
instance instAdd : Add (GenHahnSpace d hd) :=
  ⟨fun x y ↦ ⟨x + y, (x.memGenHahn.add y.memGenHahn).1, (x.memGenHahn.add y.memGenHahn).2⟩⟩

/-- Pointwise negation on `GenHahnSpace d hd`. -/
instance instNeg : Neg (GenHahnSpace d hd) := ⟨fun x ↦ ⟨-x, x.memGenHahn.neg.1, x.memGenHahn.neg.2⟩⟩

/-- Pointwise subtraction on `GenHahnSpace d hd`. -/
instance instSub : Sub (GenHahnSpace d hd) :=
  ⟨fun x y ↦ ⟨x - y, (x.memGenHahn.sub y.memGenHahn).1, (x.memGenHahn.sub y.memGenHahn).2⟩⟩

/-- Pointwise scalar multiplication on `GenHahnSpace d hd`. -/
instance instSMul : SMul 𝕜 (GenHahnSpace d hd) :=
  ⟨fun c x ↦ ⟨c • x, (x.memGenHahn.smul c).1, (x.memGenHahn.smul c).2⟩⟩

@[simp] theorem zero_apply (n : ℕ) : (0 : GenHahnSpace d hd) n = 0 := (rfl)

@[simp] theorem add_apply (x y : GenHahnSpace d hd) (n : ℕ) : (x + y) n = x n + y n := (rfl)

@[simp] theorem neg_apply (x : GenHahnSpace d hd) (n : ℕ) : (-x) n = -x n := (rfl)

@[simp] theorem sub_apply (x y : GenHahnSpace d hd) (n : ℕ) : (x - y) n = x n - y n := (rfl)

@[simp] theorem smul_apply (c : 𝕜) (x : GenHahnSpace d hd) (n : ℕ) : (c • x) n = c * x n := (rfl)

/-- Additive commutative group structure on `GenHahnSpace d hd`. -/
instance instAddCommGroup : AddCommGroup (GenHahnSpace d hd) where
  add_assoc x y z := GenHahnSpace.ext (funext fun n ↦ add_assoc (x n) (y n) (z n))
  zero_add x := GenHahnSpace.ext (funext fun n ↦ zero_add (x n))
  add_zero x := GenHahnSpace.ext (funext fun n ↦ add_zero (x n))
  add_comm x y := GenHahnSpace.ext (funext fun n ↦ add_comm (x n) (y n))
  neg_add_cancel x := GenHahnSpace.ext (funext fun n ↦ neg_add_cancel (x n))
  sub_eq_add_neg x y := GenHahnSpace.ext (funext fun n ↦ sub_eq_add_neg (x n) (y n))
  nsmul := nsmulRec; zsmul := zsmulRec

/-- `𝕜`-module structure on `GenHahnSpace d hd`. -/
instance instModule : Module 𝕜 (GenHahnSpace d hd) where
  one_smul x := GenHahnSpace.ext (funext fun n ↦ one_mul (x n))
  mul_smul a b x := GenHahnSpace.ext (funext fun n ↦ mul_assoc a b (x n))
  smul_zero a := GenHahnSpace.ext (funext fun _ ↦ mul_zero a)
  smul_add a x y := GenHahnSpace.ext (funext fun n ↦ mul_add a (x n) (y n))
  add_smul a b x := GenHahnSpace.ext (funext fun n ↦ add_mul a b (x n))
  zero_smul x := GenHahnSpace.ext (funext fun n ↦ zero_mul (x n))

@[simp] theorem finset_sum_apply {ι : Type*} (s : Finset ι) (f : ι → GenHahnSpace d hd)
    (n : ℕ) : (∑ i ∈ s, f i) n = ∑ i ∈ s, f i n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, add_apply, ih]

/-- The generalized Hahn norm `‖x‖ = ∑' n, ‖d n‖ * ‖forwardDiff x n‖`. -/
noncomputable instance instNorm : Norm (GenHahnSpace d hd) :=
  ⟨fun x ↦ ∑' n, ‖d n‖ * ‖forwardDiff x n‖⟩

/-- Definitional formula for the norm on `GenHahnSpace d hd`. -/
theorem norm_def (x : GenHahnSpace d hd) : ‖x‖ = ∑' n, ‖d n‖ * ‖forwardDiff x n‖ := (rfl)

/-- Every `x : GenHahnSpace d hd` has summable forward-difference norms. -/
theorem summable_norm_forwardDiff (x : GenHahnSpace d hd) : Summable fun n ↦ ‖forwardDiff x n‖ := by
  have ⟨c, hc0, hc⟩ := hd
  refine (x.summable_weightedDiff.mul_left c⁻¹).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_
  calc ‖forwardDiff x n‖ = c⁻¹ * (c * ‖forwardDiff x n‖) := by
        rw [← mul_assoc, inv_mul_cancel₀ hc0.ne', one_mul]
    _ ≤ c⁻¹ * (‖d n‖ * ‖forwardDiff x n‖) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (hc n) (norm_nonneg _)) (inv_nonneg.2 hc0.le)

/-- Every coordinate `x n` of `x : GenHahnSpace d hd` is the sum `∑' k, forwardDiff x (n + k)`. -/
theorem hasSum_forwardDiff (x : GenHahnSpace d hd) (n : ℕ) :
    HasSum (fun k ↦ forwardDiff x (n + k)) (x n) := by
  have hsum : Summable fun k ↦ forwardDiff x (n + k) :=
    ((summable_nat_add_iff n).2 x.summable_norm_forwardDiff.of_norm).congr fun k ↦ by rw [add_comm]
  have ht2 : Tendsto (fun N ↦ ∑ k ∈ Finset.range N, forwardDiff x (n + k)) atTop (𝓝 (x n)) := by
    simp_rw [sum_forwardDiff_add_eq_sub]
    have hx0 : Tendsto (fun N ↦ x (n + N)) atTop (𝓝 0) := ((memC0Seq_def _).1 x.memC0).comp
      (tendsto_atTop_atTop.2 fun b ↦ ⟨b, fun N hN ↦ le_trans hN (Nat.le_add_left N n)⟩)
    simpa only [sub_zero] using (tendsto_const_nhds (x := x n)).sub hx0
  exact (tendsto_nhds_unique hsum.hasSum.tendsto_sum_nat ht2) ▸ hsum.hasSum

/-- Coordinate representation `x n = ∑' k, forwardDiff x (n + k)` in `GenHahnSpace d hd`. -/
theorem eq_tsum_forwardDiff (x : GenHahnSpace d hd) (n : ℕ) :
    x n = ∑' k, forwardDiff x (n + k) := (x.hasSum_forwardDiff n).tsum_eq.symm

/-- Every weighted tail sum `∑' k, ‖d (n + k)‖ * ‖forwardDiff x (n + k)‖` is bounded by `‖x‖`. -/
theorem tail_le_norm (x : GenHahnSpace d hd) (n : ℕ) :
    ∑' k, ‖d (n + k)‖ * ‖forwardDiff x (n + k)‖ ≤ ‖x‖ := by
  rw [norm_def, ← x.summable_weightedDiff.sum_add_tsum_nat_add n]
  have h0 : 0 ≤ ∑ k ∈ Finset.range n, ‖d k‖ * ‖forwardDiff x k‖ :=
    Finset.sum_nonneg fun _ _ ↦ by positivity
  simp_rw [add_comm n]; linarith

/-- Coordinate bound by the tail weighted difference sum:
`‖x n‖ ≤ c⁻¹ * ∑' k, ‖d (n + k)‖ * ‖forwardDiff x (n + k)‖`. -/
theorem norm_apply_le_tail {c : ℝ} (hc0 : 0 < c) (hc : ∀ k, c ≤ ‖d k‖)
    (x : GenHahnSpace d hd) (n : ℕ) :
    ‖x n‖ ≤ c⁻¹ * ∑' k, ‖d (n + k)‖ * ‖forwardDiff x (n + k)‖ := by
  have hs1 : Summable fun k ↦ ‖forwardDiff x (n + k)‖ :=
    ((summable_nat_add_iff n).2 x.summable_norm_forwardDiff).congr fun k ↦ by rw [add_comm]
  have hs2 : Summable fun k ↦ c⁻¹ * (‖d (n + k)‖ * ‖forwardDiff x (n + k)‖) :=
    (((summable_nat_add_iff n).2 x.summable_weightedDiff).congr fun k ↦ by
      rw [add_comm]).mul_left c⁻¹
  calc ‖x n‖ = ‖∑' k, forwardDiff x (n + k)‖ := by rw [x.eq_tsum_forwardDiff n]
    _ ≤ ∑' k, ‖forwardDiff x (n + k)‖ := norm_tsum_le_tsum_norm hs1
    _ ≤ ∑' k, c⁻¹ * (‖d (n + k)‖ * ‖forwardDiff x (n + k)‖) := hs1.tsum_le_tsum (fun k ↦ by
        calc ‖forwardDiff x (n + k)‖ = c⁻¹ * (c * ‖forwardDiff x (n + k)‖) := by
              rw [← mul_assoc, inv_mul_cancel₀ hc0.ne', one_mul]
          _ ≤ c⁻¹ * (‖d (n + k)‖ * ‖forwardDiff x (n + k)‖) := mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right (hc _) (norm_nonneg _)) (inv_nonneg.2 hc0.le)) hs2
    _ = c⁻¹ * ∑' k, ‖d (n + k)‖ * ‖forwardDiff x (n + k)‖ := tsum_mul_left

/-- Uniform coordinate evaluation bound `‖x n‖ ≤ c⁻¹ * ‖x‖` in `GenHahnSpace d hd`. -/
theorem norm_apply_le {c : ℝ} (hc0 : 0 < c) (hc : ∀ k, c ≤ ‖d k‖)
    (x : GenHahnSpace d hd) (n : ℕ) : ‖x n‖ ≤ c⁻¹ * ‖x‖ :=
  (x.norm_apply_le_tail hc0 hc n).trans
    (mul_le_mul_of_nonneg_left (x.tail_le_norm n) (inv_nonneg.2 hc0.le))

/-- Diamond-free `NormedAddCommGroup` structure on `GenHahnSpace d hd`. -/
noncomputable instance instNormedAddCommGroup : NormedAddCommGroup (GenHahnSpace d hd) where
  dist x y := ‖x - y‖
  edist x y := ENNReal.ofReal ‖x - y‖
  dist_self x := by rw [sub_self, norm_def]; simp
  dist_comm x y := by
    rw [← neg_sub y x, norm_def, norm_def]; exact tsum_congr fun n ↦ by
      rw [show (⇑(-(y - x)) : ℕ → 𝕜) = -⇑(y - x) from rfl, forwardDiff_neg, Pi.neg_apply,
        norm_neg]
  dist_triangle x y z := by
    rw [show x - z = (x - y) + (y - z) by abel, norm_def, norm_def, norm_def,
      ← (x - y).summable_weightedDiff.tsum_add (y - z).summable_weightedDiff]
    refine ((x - y) + (y - z)).summable_weightedDiff.tsum_le_tsum (fun n ↦ ?_)
      ((x - y).summable_weightedDiff.add (y - z).summable_weightedDiff)
    rw [show (⇑((x - y) + (y - z)) : ℕ → 𝕜) = ⇑(x - y) + ⇑(y - z) from rfl,
      forwardDiff_add, Pi.add_apply, ← mul_add]
    exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (norm_nonneg _)
  edist_dist _ _ := rfl
  eq_of_dist_eq_zero {x y} h := by
    have ⟨c, hc0, hc⟩ := hd
    exact sub_eq_zero.1 (GenHahnSpace.ext (funext fun n ↦ norm_eq_zero.1 (le_antisymm
      (by simpa only [h, mul_zero] using (x - y).norm_apply_le hc0 hc n) (norm_nonneg _))))
  dist_eq x y := by
    rw [show x - y = -(-x + y) by abel, norm_def, norm_def]; exact tsum_congr fun n ↦ by
      rw [show (⇑(-(-x + y)) : ℕ → 𝕜) = -⇑(-x + y) from rfl, forwardDiff_neg, Pi.neg_apply,
        norm_neg]

/-- Diamond-free `NormedSpace 𝕜` structure on `GenHahnSpace d hd`. -/
noncomputable instance instNormedSpace : NormedSpace 𝕜 (GenHahnSpace d hd) where
  norm_smul_le c x := by
    rw [norm_def, norm_def, ← tsum_mul_left]; refine le_of_eq (tsum_congr fun n ↦ ?_)
    rw [show (⇑(c • x) : ℕ → 𝕜) = c • (⇑x : ℕ → 𝕜) from rfl, forwardDiff_smul, Pi.smul_apply,
      smul_eq_mul, norm_mul, mul_left_comm]

end AlgebraAndNorm

section IsometryAndBK

variable {𝕜 : Type*} [RCLike 𝕜]

/-- Canonical isometric linear equivalence between `GenHahnSpace d hd` and `ℓ¹(ℕ, 𝕜)`,
sending `x ↦ (d n * forwardDiff x n)_n` with inverse `y ↦ (∑' k, y (n + k) / d (n + k))_n`. -/
noncomputable def toLpEquiv (d : ℕ → 𝕜) (hd : ∃ c : ℝ, 0 < c ∧ ∀ n, c ≤ ‖d n‖) :
    GenHahnSpace d hd ≃ₗᵢ[𝕜] lp (fun _ : ℕ ↦ 𝕜) 1 := by
  have hsum_div (y : lp (fun _ : ℕ ↦ 𝕜) 1) (n : ℕ) : Summable fun k ↦ y (n + k) / d (n + k) := by
    have ⟨c, hc0, hc⟩ := hd
    have htail : Summable fun k ↦ c⁻¹ * ‖y (n + k)‖ := (((summable_nat_add_iff n).2
      (lp.hasSum_norm_one y).summable).congr fun k ↦ by rw [add_comm]).mul_left c⁻¹
    exact (htail.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k ↦ by
      rw [norm_div, div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_right (inv_anti₀ hc0 (hc _)) (norm_nonneg _)).of_norm
  have hmem (y : lp (fun _ : ℕ ↦ 𝕜) 1) : MemGenHahn d (fun n ↦ ∑' k, y (n + k) / d (n + k)) := by
    have ⟨c, hc0, hc⟩ := hd
    let z : ℕ → 𝕜 := fun n ↦ ∑' k, y (n + k) / d (n + k)
    have hy : Summable fun k ↦ ‖y k‖ := (lp.hasSum_norm_one y).summable
    have htail_lim : Tendsto (fun n ↦ c⁻¹ * ∑' k, ‖y (n + k)‖) atTop (𝓝 0) := by
      have h : Tendsto (fun n ↦ ∑' k, ‖y (n + k)‖) atTop (𝓝 0) := by
        simpa only [add_comm] using tendsto_sum_nat_add (fun k ↦ ‖y k‖)
      simpa only [mul_zero] using h.const_mul c⁻¹
    have hz_c0 : MemC0Seq z := by
      rw [memC0Seq_def, tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) htail_lim
      have htail : Summable fun k ↦ c⁻¹ * ‖y (n + k)‖ :=
        (((summable_nat_add_iff n).2 hy).congr fun k ↦ by rw [add_comm]).mul_left c⁻¹
      calc ‖z n‖ ≤ ∑' k, ‖y (n + k) / d (n + k)‖ := norm_tsum_le_tsum_norm (hsum_div y n).norm
        _ ≤ ∑' k, c⁻¹ * ‖y (n + k)‖ := (hsum_div y n).norm.tsum_le_tsum (fun k ↦ by
            rw [norm_div, div_eq_inv_mul]
            exact mul_le_mul_of_nonneg_right (inv_anti₀ hc0 (hc _)) (norm_nonneg _)) htail
        _ = c⁻¹ * ∑' k, ‖y (n + k)‖ := tsum_mul_left
    refine ⟨hz_c0, hy.congr fun n ↦ ?_⟩
    have hz_diff : forwardDiff z n = y n / d n := by
      rw [forwardDiff_apply]; dsimp only [z]
      rw [(hsum_div y n).tsum_eq_zero_add, add_zero, show (∑' k, y (n + (k + 1)) / d (n + (k + 1)))
        = ∑' k, y (n + 1 + k) / d (n + 1 + k) from tsum_congr fun k ↦ by
          rw [add_assoc, add_comm k 1, ← add_assoc], add_sub_cancel_right]
    rw [hz_diff, norm_div,
      mul_div_cancel₀ _ (norm_ne_zero_iff.2 (norm_pos_iff.1 (hc0.trans_le (hc n))))]
  exact
    { toFun x := ⟨fun n ↦ d n * forwardDiff x n, (memℓp_gen_iff (by norm_num :
        (0 : ℝ) < (1 : ℝ≥0∞).toReal)).2 <| by simpa using x.summable_weightedDiff⟩
      invFun y := ⟨fun n ↦ ∑' k, y (n + k) / d (n + k), (hmem y).1, (hmem y).2⟩
      left_inv x := by
        ext n; change (∑' k, (d (n + k) * forwardDiff x (n + k)) / d (n + k)) = x n
        have ⟨_, hc0, hc⟩ := hd
        rw [show (fun k ↦ (d (n + k) * forwardDiff x (n + k)) / d (n + k)) = fun k ↦
          forwardDiff x (n + k) from funext fun k ↦ mul_div_cancel_left₀ _
            (norm_pos_iff.1 (hc0.trans_le (hc _))), ← x.eq_tsum_forwardDiff n]
      right_inv y := by
        ext n; change d n * forwardDiff (fun m ↦ ∑' k, y (m + k) / d (m + k)) n = y n
        have ⟨_, hc0, hc⟩ := hd
        rw [forwardDiff_apply, (hsum_div y n).tsum_eq_zero_add, add_zero,
          show (∑' k, y (n + (k + 1)) / d (n + (k + 1))) = ∑' k, y (n + 1 + k) / d (n + 1 + k)
            from tsum_congr fun k ↦ by rw [add_assoc, add_comm k 1, ← add_assoc],
          add_sub_cancel_right, mul_div_cancel₀ _ (norm_pos_iff.1 (hc0.trans_le (hc n)))]
      map_add' x y := by ext n; simp only [FunLike.coe_add, Pi.add_apply, lp.coe_mk,
        show (⇑(x + y) : ℕ → 𝕜) = ⇑x + ⇑y from rfl, forwardDiff_add, mul_add]
      map_smul' c x := by ext n; simp only [RingHom.id_apply, FunLike.coe_smul, Pi.smul_apply,
        lp.coe_mk, smul_eq_mul, show (⇑(c • x) : ℕ → 𝕜) = c • (⇑x : ℕ → 𝕜) from rfl,
        forwardDiff_smul]; ring
      norm_map' x := by
        rw [lp.norm_eq_tsum_rpow (by norm_num), norm_def]
        simp only [ENNReal.toReal_one, Real.rpow_one, div_one]
        exact tsum_congr fun n ↦ norm_mul (d n) (forwardDiff x n) }

@[simp] theorem toLpEquiv_apply {d : ℕ → 𝕜} {hd : ∃ c : ℝ, 0 < c ∧ ∀ n, c ≤ ‖d n‖}
    (x : GenHahnSpace d hd) (n : ℕ) : (toLpEquiv d hd x) n = d n * forwardDiff x n := (rfl)

@[simp] theorem toLpEquiv_symm_apply {d : ℕ → 𝕜} {hd : ∃ c : ℝ, 0 < c ∧ ∀ n, c ≤ ‖d n‖}
    (y : lp (fun _ : ℕ ↦ 𝕜) 1) (n : ℕ) :
    (toLpEquiv d hd).symm y n = ∑' k, y (n + k) / d (n + k) := (rfl)

/-- Completeness of `GenHahnSpace d hd`, transported along `toLpEquiv`. -/
instance instCompleteSpace (d : ℕ → 𝕜) (hd : ∃ c : ℝ, 0 < c ∧ ∀ n, c ≤ ‖d n‖) :
    CompleteSpace (GenHahnSpace d hd) :=
  (toLpEquiv d hd).toIsometryEquiv.completeSpace_iff.2 inferInstance

/-- Canonical linear injection embedding `GenHahnSpace d hd` into `ℕ → 𝕜`. -/
def toSeqLM (d : ℕ → 𝕜) (hd : ∃ c : ℝ, 0 < c ∧ ∀ n, c ≤ ‖d n‖) :
    GenHahnSpace d hd →ₗ[𝕜] (ℕ → 𝕜) where
  toFun x := x; map_add' _ _ := rfl; map_smul' _ _ := rfl

@[simp] theorem toSeqLM_apply {d : ℕ → 𝕜} {hd : ∃ c : ℝ, 0 < c ∧ ∀ n, c ≤ ‖d n‖}
    (x : GenHahnSpace d hd) (n : ℕ) : toSeqLM d hd x n = x n := (rfl)

/-- `toSeqLM d hd` is injective. -/
theorem toSeqLM_injective (d : ℕ → 𝕜) (hd : ∃ c : ℝ, 0 < c ∧ ∀ n, c ≤ ‖d n‖) :
    Function.Injective (toSeqLM d hd) := fun _ _ h ↦ GenHahnSpace.ext h

/-- The range of `toSeqLM d hd` is precisely `{x | MemGenHahn d x}`. -/
theorem range_toSeqLM (d : ℕ → 𝕜) (hd : ∃ c : ℝ, 0 < c ∧ ∀ n, c ≤ ‖d n‖) :
    Set.range (toSeqLM d hd) = {x | MemGenHahn d x} := by
  ext x; exact ⟨by rintro ⟨f, rfl⟩; exact f.memGenHahn, fun hx ↦ ⟨⟨x, hx.1, hx.2⟩, rfl⟩⟩

/-- `GenHahnSpace d hd` is a BK-space under `toSeqLM d hd`. -/
theorem isBKSpace (d : ℕ → 𝕜) (hd : ∃ c : ℝ, 0 < c ∧ ∀ n, c ≤ ‖d n‖) :
    IsBKSpace (toSeqLM d hd) where
  injective := toSeqLM_injective d hd
  continuous_coord k := by
    have ⟨c, hc0, hc⟩ := hd
    exact (LinearMap.mkContinuous ((LinearMap.proj k).comp (toSeqLM d hd)) c⁻¹
      fun x ↦ x.norm_apply_le hc0 hc k).continuous

end IsometryAndBK

/-! ### Section 4: Unit vectors, coordinate sections, AK-property, and separation witnesses -/

section AKProperty

variable {𝕜 : Type*} [RCLike 𝕜]

/-- The `k`-th standard unit coordinate vector `e⁽ᵏ⁾` in `GenHahnSpace d hd`. -/
def unitVec (d : ℕ → 𝕜) (hd : ∃ c : ℝ, 0 < c ∧ ∀ n, c ≤ ‖d n‖) (k : ℕ) : GenHahnSpace d hd :=
  ⟨unitSeq k, (memFinSeq_unitSeq k |>.memGenHahn d).1, (memFinSeq_unitSeq k |>.memGenHahn d).2⟩

@[simp] theorem unitVec_apply {d : ℕ → 𝕜} {hd : ∃ c : ℝ, 0 < c ∧ ∀ n, c ≤ ‖d n‖} (k n : ℕ) :
    unitVec d hd k n = unitSeq k n := (rfl)

@[simp] theorem toSeqLM_unitVec (d : ℕ → 𝕜) (hd : ∃ c : ℝ, 0 < c ∧ ∀ n, c ≤ ‖d n‖) (k : ℕ) :
    toSeqLM d hd (unitVec d hd k) = unitSeq k := (rfl)

/-- The `k`-th coordinate section `x^[k]` of `x : GenHahnSpace d hd`, retaining indices `≤ k`. -/
def seqSection {d : ℕ → 𝕜} {hd : ∃ c : ℝ, 0 < c ∧ ∀ n, c ≤ ‖d n‖}
    (x : GenHahnSpace d hd) (k : ℕ) : GenHahnSpace d hd := by
  have hfin : MemFinSeq (SequenceSpace.seqSection (x : ℕ → 𝕜) k) := by
    rw [memFinSeq_def]; exact (Set.finite_Iic k).subset fun j hj ↦ by
      by_contra hnot; exact hj (seqSection_apply_of_gt (x : ℕ → 𝕜) (Nat.lt_of_not_le hnot))
  exact ⟨SequenceSpace.seqSection x k, (hfin.memGenHahn d).1, (hfin.memGenHahn d).2⟩

@[simp] theorem seqSection_apply {d : ℕ → 𝕜} {hd : ∃ c : ℝ, 0 < c ∧ ∀ n, c ≤ ‖d n‖}
    (x : GenHahnSpace d hd) (k n : ℕ) :
    x.seqSection k n = SequenceSpace.seqSection x k n := (rfl)

/-- `x.seqSection k` is the finite linear combination `∑ j < k + 1, x j • unitVec d hd j`. -/
theorem seqSection_eq_sum_unitVec {d : ℕ → 𝕜} {hd : ∃ c : ℝ, 0 < c ∧ ∀ n, c ≤ ‖d n‖}
    (x : GenHahnSpace d hd) (k : ℕ) :
    x.seqSection k = ∑ j ∈ Finset.range (k + 1), x j • unitVec d hd j := by
  ext n
  change SequenceSpace.seqSection x k n = (∑ j ∈ Finset.range (k + 1), x j • unitVec d hd j) n
  rw [finset_sum_apply]
  by_cases hnk : n ≤ k
  · rw [seqSection_apply_of_le _ hnk, Finset.sum_eq_single n]
    · simp [unitSeq_self]
    · intro j _ hjn; simp [unitSeq_ne hjn.symm]
    · intro hn; exact (hn (Finset.mem_range.2 (Nat.lt_succ_of_le hnk))).elim
  · rw [seqSection_apply_of_gt _ (Nat.lt_of_not_le hnk), Finset.sum_eq_zero]
    intro j hj; have hnj : n ≠ j := by have := Finset.mem_range.1 hj; omega
    simp [unitSeq_ne hnj]

private lemma forwardDiff_sub_seqSection_eq {d : ℕ → 𝕜} {hd : ∃ c : ℝ, 0 < c ∧ ∀ n, c ≤ ‖d n‖}
    (x : GenHahnSpace d hd) (k n : ℕ) :
    ‖forwardDiff (⇑(x - x.seqSection k)) n‖ =
      if n < k then 0 else if n = k then ‖x (k + 1)‖ else ‖forwardDiff x n‖ := by
  rw [forwardDiff_apply, sub_apply, sub_apply, seqSection_apply, seqSection_apply]
  rcases lt_trichotomy n k with hlt | rfl | hgt
  · rw [ite_eq_left hlt, seqSection_apply_of_le _ hlt.le, seqSection_apply_of_le _ hlt,
      sub_self, sub_self, sub_self, norm_zero]
  · rw [ite_eq_right (lt_irrefl n), ite_eq_left rfl, seqSection_apply_of_le _ le_rfl,
      seqSection_apply_of_gt _ (Nat.lt_succ_self n), sub_self, sub_zero, zero_sub, norm_neg]
  · rw [ite_eq_right hgt.not_gt, ite_eq_right hgt.ne', seqSection_apply_of_gt _ hgt,
      seqSection_apply_of_gt _ (hgt.trans (Nat.lt_succ_self n)), sub_zero, sub_zero,
      forwardDiff_apply]

/-- Exact norm of a coordinate-section remainder, exposing the boundary term
`‖d k‖ * ‖x (k + 1)‖`. -/
theorem norm_sub_seqSection {d : ℕ → 𝕜} {hd : ∃ c : ℝ, 0 < c ∧ ∀ n, c ≤ ‖d n‖}
    (x : GenHahnSpace d hd) (k : ℕ) :
    ‖x - x.seqSection k‖ =
      ‖d k‖ * ‖x (k + 1)‖ + ∑' n, ‖d (n + (k + 1))‖ * ‖forwardDiff x (n + (k + 1))‖ := by
  rw [norm_def, ← (x - x.seqSection k).summable_weightedDiff.sum_add_tsum_nat_add (k + 1)]
  have hprefix : ∑ n ∈ Finset.range (k + 1), ‖d n‖ * ‖forwardDiff (⇑(x - x.seqSection k)) n‖ =
      ‖d k‖ * ‖x (k + 1)‖ := by
    rw [Finset.sum_range_succ, Finset.sum_eq_zero, zero_add, forwardDiff_sub_seqSection_eq,
      ite_eq_right (lt_irrefl k), ite_eq_left rfl]
    intro n hn; rw [forwardDiff_sub_seqSection_eq, ite_eq_left (Finset.mem_range.1 hn), mul_zero]
  have htail : (∑' n, ‖d (n + (k + 1))‖ * ‖forwardDiff (⇑(x - x.seqSection k)) (n + (k + 1))‖) =
      ∑' n, ‖d (n + (k + 1))‖ * ‖forwardDiff x (n + (k + 1))‖ := tsum_congr fun n ↦ by
    rw [forwardDiff_sub_seqSection_eq, ite_eq_right (by omega), ite_eq_right (by omega)]
  rw [hprefix, htail]

private lemma tendsto_tail_add_one (f : ℕ → ℝ) : Tendsto (fun k ↦ ∑' n, f (n + (k + 1))) atTop
    (𝓝 0) :=
  ((tendsto_sum_nat_add f).comp (tendsto_add_atTop_nat 1)).congr fun k ↦
    tsum_congr fun n ↦ by rw [add_comm]

private theorem isAKSpace_of_tendsto_seqSection {d : ℕ → 𝕜}
    {hd : ∃ c : ℝ, 0 < c ∧ ∀ n, c ≤ ‖d n‖}
    (hlim : ∀ x : GenHahnSpace d hd, Tendsto (fun k ↦ ‖x - x.seqSection k‖) atTop (𝓝 0)) :
    IsAKSpace (toSeqLM d hd) where
  isBKSpace := isBKSpace d hd
  unitSeq_mem_range k := ⟨unitVec d hd k, toSeqLM_unitVec d hd k⟩
  tendsto_section x e he := by
    have heb : ∀ k, e k = unitVec d hd k := fun k ↦ toSeqLM_injective d hd (by rw [he k]; rfl)
    have hfun : (fun k ↦ ∑ j ∈ Finset.range (k + 1), (toSeqLM d hd x j) • e j) =
        fun k ↦ x.seqSection k := by
      ext k n; simp_rw [heb, toSeqLM_apply, ← seqSection_eq_sum_unitVec]
    rw [← tendsto_add_atTop_iff_nat 1, hfun, tendsto_iff_norm_sub_tendsto_zero]
    simpa only [norm_sub_rev] using hlim x

/-- When the weight norms `n ↦ ‖d n‖` are monotone nondecreasing, `GenHahnSpace d hd` has the
AK-property. -/
theorem isAKSpace_of_monotone {d : ℕ → 𝕜} {hd : ∃ c : ℝ, 0 < c ∧ ∀ n, c ≤ ‖d n‖}
    (hm : Monotone fun n ↦ ‖d n‖) : IsAKSpace (toSeqLM d hd) := by
  refine isAKSpace_of_tendsto_seqSection fun x ↦ squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
    (by simpa only [mul_zero] using
      (tendsto_tail_add_one fun n ↦ ‖d n‖ * ‖forwardDiff x n‖).const_mul 2)
  rw [norm_sub_seqSection]
  have hs1 : Summable fun n ↦ ‖forwardDiff x (k + 1 + n)‖ :=
    ((summable_nat_add_iff (k + 1)).2 x.summable_norm_forwardDiff).congr fun n ↦ by rw [add_comm]
  have hs2 : Summable fun n ↦ ‖d (k + 1 + n)‖ * ‖forwardDiff x (k + 1 + n)‖ :=
    ((summable_nat_add_iff (k + 1)).2 x.summable_weightedDiff).congr fun n ↦ by rw [add_comm]
  have hbd : ‖d k‖ * ‖x (k + 1)‖ ≤ ∑' n, ‖d (n + (k + 1))‖ * ‖forwardDiff x (n + (k + 1))‖ :=
    calc ‖d k‖ * ‖x (k + 1)‖ = ‖d k‖ * ‖∑' n, forwardDiff x (k + 1 + n)‖ := by
          rw [x.eq_tsum_forwardDiff (k + 1)]
      _ ≤ ‖d k‖ * ∑' n, ‖forwardDiff x (k + 1 + n)‖ :=
          mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm hs1) (norm_nonneg _)
      _ = ∑' n, ‖d k‖ * ‖forwardDiff x (k + 1 + n)‖ := tsum_mul_left.symm
      _ ≤ ∑' n, ‖d (k + 1 + n)‖ * ‖forwardDiff x (k + 1 + n)‖ := (hs1.mul_left ‖d k‖).tsum_le_tsum
          (fun n ↦ mul_le_mul_of_nonneg_right (hm (by omega)) (norm_nonneg _)) hs2
      _ = ∑' n, ‖d (n + (k + 1))‖ * ‖forwardDiff x (n + (k + 1))‖ := by simp_rw [add_comm (k + 1)]
  linarith

/-- When the weight norms `n ↦ ‖d n‖` are bounded above, `GenHahnSpace d hd` has the AK-property.
-/
theorem isAKSpace_of_bddAbove {d : ℕ → 𝕜} {hd : ∃ c : ℝ, 0 < c ∧ ∀ n, c ≤ ‖d n‖}
    (hbdd : BddAbove (Set.range fun n ↦ ‖d n‖)) : IsAKSpace (toSeqLM d hd) := by
  obtain ⟨M, hM⟩ := hbdd
  refine isAKSpace_of_tendsto_seqSection fun x ↦ ?_
  have hx : Tendsto (fun k ↦ ‖x (k + 1)‖) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, norm_zero] using
      (((memC0Seq_def _).1 x.memC0).comp (tendsto_add_atTop_nat 1)).norm
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) (by
    simpa only [mul_zero, add_zero] using
      (hx.const_mul M).add (tendsto_tail_add_one fun n ↦ ‖d n‖ * ‖forwardDiff x n‖))
  rw [norm_sub_seqSection]
  exact add_le_add (mul_le_mul_of_nonneg_right (hM ⟨k, rfl⟩) (norm_nonneg _)) le_rfl

end AKProperty

section Witnesses

/-- Separation witness: the AK-property can fail for oscillating weights `d` satisfying `hd`,
specifically `d n = if Even n then 4 ^ (n / 2) else 1`. -/
theorem exists_not_isAKSpace {𝕜 : Type*} [RCLike 𝕜] :
    ∃ (d : ℕ → 𝕜) (hd : ∃ c : ℝ, 0 < c ∧ ∀ n, c ≤ ‖d n‖), ¬ IsAKSpace (toSeqLM d hd) := by
  let d : ℕ → 𝕜 := fun n ↦ if Even n then (4 : 𝕜) ^ (n / 2) else 1
  have hd : ∃ c : ℝ, 0 < c ∧ ∀ n, c ≤ ‖d n‖ := ⟨1, zero_lt_one, fun n ↦ by
    dsimp only [d]; split_ifs
    · rw [norm_pow, RCLike.norm_ofNat]; exact one_le_pow₀ (by norm_num)
    · simp⟩
  let xSeq : ℕ → 𝕜 := fun n ↦ ((2 : 𝕜) ^ (n / 2))⁻¹
  have hx0 : MemC0Seq xSeq := by
    rw [memC0Seq_def, tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) (by
      simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one
        (by norm_num : (0 : ℝ) ≤ 3 / 4) (by norm_num : (3 / 4 : ℝ) < 1)).const_mul 2)
    dsimp only [xSeq]; rw [norm_inv, norm_pow, RCLike.norm_ofNat, ← inv_pow]
    rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
    · simp only [Nat.mul_div_right _ (by norm_num : 0 < 2)]
      calc ((2 : ℝ)⁻¹) ^ m ≤ (3 / 4 : ℝ) ^ (2 * m) := by
            rw [pow_mul]; exact pow_le_pow_left₀ (by norm_num) (by norm_num) m
        _ ≤ 2 * (3 / 4 : ℝ) ^ (2 * m) := le_mul_of_one_le_left (by positivity) (by norm_num)
    · rw [show (2 * m + 1) / 2 = m by omega]
      calc ((2 : ℝ)⁻¹) ^ m ≤ (3 / 4 : ℝ) ^ (2 * m) := by
            rw [pow_mul]; exact pow_le_pow_left₀ (by norm_num) (by norm_num) m
        _ ≤ 2 * (3 / 4 : ℝ) ^ (2 * m + 1) := by
            rw [pow_succ, mul_left_comm]
            exact le_mul_of_one_le_right (pow_nonneg (by norm_num) _)
              (by norm_num : (1 : ℝ) ≤ 2 * (3 / 4))
  have hxSum : Summable fun n ↦ ‖d n‖ * ‖forwardDiff xSeq n‖ := by
    refine (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 3 / 4)
      (by norm_num : (3 / 4 : ℝ) < 1)).of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦ ?_
    rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
    · simp only [forwardDiff_apply, xSeq, show (2 * m) / 2 = m by omega,
        show (2 * m + 1) / 2 = m by omega, sub_self, norm_zero, mul_zero]
      exact pow_nonneg (by norm_num) _
    · have hsub : ((2 : 𝕜) ^ m)⁻¹ - ((2 : 𝕜) ^ (m + 1))⁻¹ = ((2 : 𝕜) ^ (m + 1))⁻¹ := by
        rw [pow_succ, mul_inv, mul_comm ((2 : 𝕜) ^ m)⁻¹ _, show ((2 : 𝕜) ^ m)⁻¹ -
          (2 : 𝕜)⁻¹ * ((2 : 𝕜) ^ m)⁻¹ = (1 - (2 : 𝕜)⁻¹) * ((2 : 𝕜) ^ m)⁻¹ by ring]; norm_num
      simp only [d, ite_eq_right (by simp : ¬ Even (2 * m + 1)), norm_one, one_mul,
        forwardDiff_apply, xSeq, show (2 * m + 1) / 2 = m by omega,
        show (2 * m + 1 + 1) / 2 = m + 1 by omega, hsub, norm_inv, norm_pow, RCLike.norm_ofNat]
      calc ((2 : ℝ) ^ (m + 1))⁻¹ = ((2 : ℝ)⁻¹) ^ (m + 1) := (inv_pow _ _).symm
        _ = ((2 : ℝ)⁻¹) ^ m * (2 : ℝ)⁻¹ := pow_succ _ m
        _ ≤ ((3 / 4 : ℝ) ^ 2) ^ m * (3 / 4 : ℝ) := mul_le_mul
            (pow_le_pow_left₀ (by norm_num) (by norm_num) m) (by norm_num) (by norm_num)
            (by positivity)
        _ = (3 / 4 : ℝ) ^ (2 * m + 1) := by rw [← pow_mul, ← pow_succ]
  let x : GenHahnSpace d hd := ⟨xSeq, hx0, hxSum⟩
  refine ⟨d, hd, fun hAK ↦ ?_⟩
  have ht_sub : Tendsto (fun m ↦ ‖x - ∑ j ∈ Finset.range (2 * m + 1),
      (toSeqLM d hd x j) • unitVec d hd j‖) atTop (𝓝 0) := by
    have h0 : Tendsto (fun n ↦ ‖x - ∑ j ∈ Finset.range n, (toSeqLM d hd x j) • unitVec d hd j‖)
        atTop (𝓝 0) := by
      simpa only [norm_sub_rev] using tendsto_iff_norm_sub_tendsto_zero.1
        (hAK.tendsto_section x (unitVec d hd) (toSeqLM_unitVec d hd))
    exact h0.comp (tendsto_atTop_atTop.2 fun b ↦ ⟨b, fun m hm ↦ by omega⟩)
  have hge (m : ℕ) : (1 : ℝ) ≤
      ‖x - ∑ j ∈ Finset.range (2 * m + 1), (toSeqLM d hd x j) • unitVec d hd j‖ := by
    rw [show ∑ j ∈ Finset.range (2 * m + 1), (toSeqLM d hd x j) • unitVec d hd j =
        x.seqSection (2 * m) from (x.seqSection_eq_sum_unitVec (2 * m)).symm,
      x.norm_sub_seqSection (2 * m)]
    have hbd : ‖d (2 * m)‖ * ‖x (2 * m + 1)‖ = (2 : ℝ) ^ m := by
      change ‖d (2 * m)‖ * ‖xSeq (2 * m + 1)‖ = (2 : ℝ) ^ m
      simp only [d, ite_eq_left (even_two_mul m), Nat.mul_div_right _ (by norm_num : 0 < 2),
        xSeq, show (2 * m + 1) / 2 = m by omega, norm_inv, norm_pow, RCLike.norm_ofNat]
      rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul, mul_comm 2 m, pow_mul, sq,
        mul_assoc, mul_inv_cancel₀ (pow_ne_zero m two_ne_zero), mul_one]
    have htail0 : 0 ≤ ∑' n, ‖d (n + (2 * m + 1))‖ * ‖forwardDiff x (n + (2 * m + 1))‖ :=
      tsum_nonneg fun _ ↦ by positivity
    linarith [one_le_pow₀ (n := m) (by norm_num : (1 : ℝ) ≤ 2), hbd, htail0]
  linarith [ge_of_tendsto ht_sub (Eventually.of_forall hge)]

/-- Separation witness without uniform lower bound `hd`: for `d n = (n + 1 : ℝ)⁻¹`, the finite
harmonic-tail family `x^(N)` lies in `MemGenHahn d` with uniformly bounded weighted difference
seminorms and is Cauchy, yet `(x^(N)) 0 → ∞` and no element of `MemGenHahn d` is a limit. -/
theorem exists_unbounded_eval_of_not_bddBelow :
    let d : ℕ → ℝ := fun n ↦ (n + 1 : ℝ)⁻¹
    ∃ (x : ℕ → ℕ → ℝ) (C : ℝ),
      (∀ N, MemGenHahn d (x N)) ∧ (∀ N, ∑' n, ‖d n‖ * ‖forwardDiff (x N) n‖ ≤ C) ∧
      Tendsto (fun N ↦ x N 0) atTop atTop ∧
      (∀ ε > 0, ∃ K, ∀ M ≥ K, ∀ N ≥ K, ∑' n, ‖d n‖ * ‖forwardDiff (x M - x N) n‖ < ε) ∧
      ¬ ∃ y : ℕ → ℝ, MemGenHahn d y ∧
        Tendsto (fun N ↦ ∑' n, ‖d n‖ * ‖forwardDiff (y - x N) n‖) atTop (𝓝 0) := by
  intro d
  let x : ℕ → ℕ → ℝ := fun N k ↦ ∑ j ∈ Finset.Ico k N, (j + 1 : ℝ)⁻¹
  have hx_fin (N : ℕ) : MemFinSeq (x N) := by
    rw [memFinSeq_def]; refine (Finset.finite_toSet (Finset.range N)).subset fun k hk ↦ ?_
    rw [Function.mem_support] at hk; rw [Finset.mem_coe, Finset.mem_range]
    by_contra hle; exact hk (Finset.sum_eq_zero fun j hj ↦ by have := Finset.mem_Ico.1 hj; omega)
  have hx_diff (N n : ℕ) : forwardDiff (x N) n = if n < N then (n + 1 : ℝ)⁻¹ else 0 := by
    rw [forwardDiff_apply]; dsimp only [x]; split_ifs with hn
    · rw [Finset.sum_eq_sum_Ico_succ_bot hn, add_sub_cancel_right]
    · rw [Finset.Ico_eq_empty (by omega), Finset.Ico_eq_empty (by omega), Finset.sum_empty,
        sub_zero]
  have hsq : Summable fun n : ℕ ↦ ((n + 1 : ℝ)⁻¹) ^ 2 := ((summable_nat_add_iff 1).2
    ((Real.summable_one_div_nat_pow (p := 2)).2 (by norm_num))).congr fun n ↦ by
      push_cast; rw [one_div, inv_pow]
  refine ⟨x, ∑' n : ℕ, ((n + 1 : ℝ)⁻¹) ^ 2, fun N ↦ (hx_fin N).memGenHahn d, fun N ↦ ?_, ?_,
    ?_, ?_⟩
  · refine ((hx_fin N).memGenHahn d).2.tsum_le_tsum (fun n ↦ ?_) hsq
    rw [hx_diff N n]; split_ifs
    · rw [Real.norm_of_nonneg (by positivity), sq]
    · rw [norm_zero, mul_zero]; positivity
  · simpa only [one_div, show (fun N ↦ x N 0) = fun N ↦ ∑ j ∈ Finset.range N, (j + 1 : ℝ)⁻¹ by
      ext N; simp [x, Nat.Ico_zero_eq_range]] using Real.tendsto_sum_range_one_div_nat_succ_atTop
  · intro ε hε
    obtain ⟨K, hK⟩ := Metric.tendsto_atTop.1 (show Tendsto (fun K : ℕ ↦
      ∑' k : ℕ, (((k + K : ℕ) + 1 : ℝ)⁻¹) ^ 2) atTop (𝓝 0) from by
        simpa only [Nat.cast_add, add_assoc] using tendsto_sum_nat_add fun n : ℕ ↦
          ((n + 1 : ℝ)⁻¹) ^ 2) ε hε
    refine ⟨K, fun M hKM N hKN ↦ ?_⟩
    have hsum_MN : Summable fun n ↦ ‖d n‖ * ‖forwardDiff (x M - x N) n‖ :=
      (((hx_fin M).memGenHahn d).sub ((hx_fin N).memGenHahn d)).2
    have hsplit := hsum_MN.sum_add_tsum_nat_add K
    have hpref : ∑ n ∈ Finset.range K, ‖d n‖ * ‖forwardDiff (x M - x N) n‖ = 0 :=
      Finset.sum_eq_zero fun n hn ↦ by
        have hnK : n < K := Finset.mem_range.1 hn
        rw [forwardDiff_sub, Pi.sub_apply, hx_diff M n, hx_diff N n,
          ite_eq_left (hnK.trans_le hKM), ite_eq_left (hnK.trans_le hKN), sub_self, norm_zero,
          mul_zero]
    have htail_le : ∑' k, ‖d (k + K)‖ * ‖forwardDiff (x M - x N) (k + K)‖ ≤
        ∑' k, (((k + K : ℕ) + 1 : ℝ)⁻¹) ^ 2 := by
      refine ((summable_nat_add_iff K).2 hsum_MN).tsum_le_tsum (fun k ↦ ?_)
        (by simpa only [Nat.cast_add, add_assoc] using (summable_nat_add_iff K).2 hsq)
      have hd0 : 0 ≤ ((k + K : ℕ) + 1 : ℝ)⁻¹ := by positivity
      have hdiff_le : ‖forwardDiff (x M - x N) (k + K)‖ ≤ ((k + K : ℕ) + 1 : ℝ)⁻¹ := by
        rw [forwardDiff_sub, Pi.sub_apply, hx_diff M (k + K), hx_diff N (k + K)]
        split_ifs <;> simp only [sub_self, sub_zero, zero_sub, norm_zero, norm_neg,
          Real.norm_of_nonneg hd0, hd0, le_rfl]
      rw [show ‖d (k + K)‖ = ((k + K : ℕ) + 1 : ℝ)⁻¹ by simpa [d] using Real.norm_of_nonneg hd0,
        sq]
      exact mul_le_mul_of_nonneg_left hdiff_le hd0
    have hK0 := hK K le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg fun _ ↦ sq_nonneg _)] at hK0; linarith
  · rintro ⟨y, hy, hlim⟩
    have hdiff_eq (n : ℕ) : forwardDiff y n = (n + 1 : ℝ)⁻¹ := by
      have ht_n : Tendsto (fun N ↦ ‖d n‖ * ‖forwardDiff (y - x N) n‖) atTop (𝓝 0) :=
        squeeze_zero (fun _ ↦ by positivity)
          (fun N ↦ (hy.sub ((hx_fin N).memGenHahn d)).2.le_tsum n fun _ _ ↦ by positivity) hlim
      have hd_pos : 0 < ‖d n‖ := by
        have : 0 < (n + 1 : ℝ)⁻¹ := by positivity
        simpa [d, Real.norm_of_nonneg this.le] using this
      have ht_diff : Tendsto (fun N ↦ ‖forwardDiff y n - forwardDiff (x N) n‖) atTop (𝓝 0) := by
        simpa only [mul_zero] using (ht_n.const_mul ‖d n‖⁻¹).congr fun N ↦ by
          rw [← mul_assoc, inv_mul_cancel₀ hd_pos.ne', one_mul, forwardDiff_sub, Pi.sub_apply]
      exact sub_eq_zero.1 (norm_eq_zero.1 (tendsto_nhds_unique tendsto_const_nhds
        (ht_diff.congr' (by filter_upwards [eventually_gt_atTop n] with N hN; rw [hx_diff N n,
          ite_eq_left hN]))))
    have hy_sum (N : ℕ) : y 0 - y N = ∑ n ∈ Finset.range N, (n + 1 : ℝ)⁻¹ := by
      rw [← sum_forwardDiff_eq_sub y N]; exact Finset.sum_congr rfl fun n _ ↦ hdiff_eq n
    have hy_lim : Tendsto (fun N ↦ y 0 - y N) atTop (𝓝 (y 0)) := by
      simpa only [sub_zero] using (tendsto_const_nhds (x := y 0)).sub ((memC0Seq_def y).1 hy.1)
    have hdiv : Tendsto (fun N ↦ ∑ n ∈ Finset.range N, (n + 1 : ℝ)⁻¹) atTop atTop := by
      simpa only [one_div] using Real.tendsto_sum_range_one_div_nat_succ_atTop
    exact not_tendsto_nhds_of_tendsto_atTop (hdiv.congr fun N ↦ (hy_sum N).symm) (y 0) hy_lim

/-- Coordinate-truncation boundary gap witness: for `d n = (n + 1 : ℝ)` and `m = e⁽ᵏ⁺¹⁾`,
`‖m - m.seqSection k‖` includes the nonzero boundary term `‖d k‖ * ‖m (k + 1)‖` and therefore
differs from the pure tail sum `∑' n, ‖d (n + (k + 1))‖ * ‖forwardDiff m (n + (k + 1))‖`. -/
theorem exists_norm_sub_seqSection_ne_tail (k : ℕ) :
    ∃ (d : ℕ → ℝ) (hd : ∃ c : ℝ, 0 < c ∧ ∀ n, c ≤ ‖d n‖) (m : GenHahnSpace d hd),
      (∀ n, d n = (n : ℝ) + 1) ∧ (m : ℕ → ℝ) = unitSeq (k + 1) ∧
      ‖m - m.seqSection k‖ =
        ‖d k‖ * ‖m (k + 1)‖ + ∑' n, ‖d (n + (k + 1))‖ * ‖forwardDiff m (n + (k + 1))‖ ∧
      ‖m - m.seqSection k‖ ≠ ∑' n, ‖d (n + (k + 1))‖ * ‖forwardDiff m (n + (k + 1))‖ := by
  let d : ℕ → ℝ := fun n ↦ (n : ℝ) + 1
  have hd : ∃ c : ℝ, 0 < c ∧ ∀ n, c ≤ ‖d n‖ := ⟨1, zero_lt_one, fun n ↦ by
    rw [Real.norm_of_nonneg (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]⟩
  let m : GenHahnSpace d hd := unitVec d hd (k + 1)
  have hbd : ‖d k‖ * ‖m (k + 1)‖ = (k : ℝ) + 1 := by
    rw [Real.norm_of_nonneg (by positivity), show m (k + 1) = 1 from unitSeq_self (k + 1),
      norm_one, mul_one]
  exact ⟨d, hd, m, fun _ ↦ rfl, rfl, m.norm_sub_seqSection k,
    by rw [m.norm_sub_seqSection k, hbd]; linarith [Nat.cast_nonneg (α := ℝ) k]⟩

end Witnesses

end GenHahnSpace

end SequenceSpace

/-! ### Section 5: Hausdorff measure of noncompactness in `lp` (`1 ≤ p < ∞`) -/

namespace lp

section HausdorffMNC

variable {𝕜 : Type*} [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)]

private lemma id_sub_unconditionalBasis_proj_apply (hp : p ≠ ⊤) (k : ℕ)
    (x : lp (fun _ : ℕ ↦ 𝕜) p) (n : ℕ) :
    ((ContinuousLinearMap.id 𝕜 (lp (fun _ : ℕ ↦ 𝕜) p) -
      (unconditionalBasis (ι := ℕ) (𝕜 := 𝕜) hp).toSchauderBasis.proj k) x) n =
      if k ≤ n then x n else 0 := by
  rw [sub_apply, ContinuousLinearMap.id_apply, UnconditionalSchauderBasis.toSchauderBasis_proj]
  simp only [FunLike.coe_sub, Pi.sub_apply, unconditionalBasis_proj_apply, Finset.mem_range]
  by_cases hkn : k ≤ n
  · rw [ite_eq_left hkn, ite_eq_right (not_lt.2 hkn), sub_zero]
  · rw [ite_eq_right hkn, ite_eq_left (Nat.lt_of_not_le hkn), sub_self]

/-- On `lp (fun _ : ℕ ↦ 𝕜) p` (`1 ≤ p < ∞`), every complementary Schauder projection `I - P_k`
is a contraction. -/
theorem norm_id_sub_unconditionalBasis_proj_le_one (hp : p ≠ ⊤) (k : ℕ) :
    ‖ContinuousLinearMap.id 𝕜 (lp (fun _ : ℕ ↦ 𝕜) p) -
      (unconditionalBasis (ι := ℕ) (𝕜 := 𝕜) hp).toSchauderBasis.proj k‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  rw [one_mul]; refine lp.norm_mono (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne' fun n ↦ ?_
  rw [id_sub_unconditionalBasis_proj_apply]; split_ifs <;> simp

/-- Exact tail formula for the remainder norm `‖x - P_k x‖` in `lp (fun _ : ℕ ↦ 𝕜) p`
(`1 ≤ p < ∞`). -/
theorem norm_sub_unconditionalBasis_proj (hp : p ≠ ⊤) (k : ℕ) (x : lp (fun _ : ℕ ↦ 𝕜) p) :
    ‖x - (unconditionalBasis (ι := ℕ) (𝕜 := 𝕜) hp).toSchauderBasis.proj k x‖ =
      (∑' n, ‖x (n + k)‖ ^ p.toReal) ^ (1 / p.toReal) := by
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne' hp
  let y : lp (fun _ : ℕ ↦ 𝕜) p := (ContinuousLinearMap.id 𝕜 (lp (fun _ : ℕ ↦ 𝕜) p) -
    (unconditionalBasis (ι := ℕ) (𝕜 := 𝕜) hp).toSchauderBasis.proj k) x
  rw [show x - (unconditionalBasis (ι := ℕ) (𝕜 := 𝕜) hp).toSchauderBasis.proj k x = y from rfl,
    lp.norm_eq_tsum_rpow hp_pos y, ← ((lp.memℓp y).summable hp_pos).sum_add_tsum_nat_add k]
  have hpref : ∑ n ∈ Finset.range k, ‖y n‖ ^ p.toReal = 0 := Finset.sum_eq_zero fun n hn ↦ by
    dsimp only [y]; rw [id_sub_unconditionalBasis_proj_apply,
      ite_eq_right (not_le.2 (Finset.mem_range.1 hn))]; simp [hp_pos.ne']
  have htail : (∑' n, ‖y (n + k)‖ ^ p.toReal) = ∑' n, ‖x (n + k)‖ ^ p.toReal := tsum_congr fun n ↦
    by dsimp only [y]; rw [id_sub_unconditionalBasis_proj_apply, ite_eq_left (Nat.le_add_left k n)]
  rw [hpref, zero_add, htail]

/-- Identification of the Schauder projection remainder supremum on `lp (fun _ : ℕ ↦ 𝕜) p` with the
explicit `tsum` tail supremum. -/
theorem projRemainderSup_unconditionalBasis_eq (hp : p ≠ ⊤) (k : ℕ)
    (A : Set (lp (fun _ : ℕ ↦ 𝕜) p)) :
    NormedSpace.projRemainderSup ((unconditionalBasis (ι := ℕ) (𝕜 := 𝕜) hp).toSchauderBasis.proj k)
      A = sSup ((fun x : lp (fun _ : ℕ ↦ 𝕜) p ↦
        (∑' n, ‖x (n + k)‖ ^ p.toReal) ^ (1 / p.toReal)) '' A) := by
  rw [NormedSpace.projRemainderSup_def]; congr 1; ext r; simp only [Set.mem_image]
  exact ⟨fun ⟨x, hx, h⟩ ↦ ⟨x, hx, (norm_sub_unconditionalBasis_proj hp k x).symm.trans h⟩,
    fun ⟨x, hx, h⟩ ↦ ⟨x, hx, (norm_sub_unconditionalBasis_proj hp k x).trans h⟩⟩

/-- On `lp (fun _ : ℕ ↦ 𝕜) p` (`1 ≤ p < ∞`), the sequence of projection remainder suprema of a
bounded set is antitone. -/
theorem antitone_projRemainderSup (hp : p ≠ ⊤) {A : Set (lp (fun _ : ℕ ↦ 𝕜) p)}
    (hA : Bornology.IsBounded A) : Antitone (fun k ↦ NormedSpace.projRemainderSup
      ((unconditionalBasis (ι := ℕ) (𝕜 := 𝕜) hp).toSchauderBasis.proj k) A) := fun m n hmn ↦
  NormedSpace.projRemainderSup_le _ (NormedSpace.projRemainderSup_nonneg _ _) fun x hx ↦ by
    refine le_trans (lp.norm_mono (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne' fun j ↦ ?_)
      (NormedSpace.le_projRemainderSup _ hA hx)
    change ‖((ContinuousLinearMap.id 𝕜 (lp (fun _ : ℕ ↦ 𝕜) p) -
        (unconditionalBasis (ι := ℕ) (𝕜 := 𝕜) hp).toSchauderBasis.proj n) x) j‖ ≤
      ‖((ContinuousLinearMap.id 𝕜 (lp (fun _ : ℕ ↦ 𝕜) p) -
        (unconditionalBasis (ι := ℕ) (𝕜 := 𝕜) hp).toSchauderBasis.proj m) x) j‖
    rw [id_sub_unconditionalBasis_proj_apply, id_sub_unconditionalBasis_proj_apply]
    split_ifs with h1 h2 <;> [exact le_rfl; exact absurd (hmn.trans h1) h2; simp; simp]

/-- Exact `limsup` formula for the Hausdorff measure of noncompactness in `lp (fun _ : ℕ ↦ 𝕜) p`
(`1 ≤ p < ∞`) via the canonical Schauder projection remainder suprema. -/
theorem hausdorffNoncompactness_eq_limsup_projRemainderSup (hp : p ≠ ⊤)
    {A : Set (lp (fun _ : ℕ ↦ 𝕜) p)} (hA : Bornology.IsBounded A) :
    Metric.hausdorffNoncompactness A = limsup (fun k ↦ NormedSpace.projRemainderSup
      ((unconditionalBasis (ι := ℕ) (𝕜 := 𝕜) hp).toSchauderBasis.proj k) A) atTop :=
  (unconditionalBasis (ι := ℕ) (𝕜 := 𝕜) hp).toSchauderBasis
    |>.hausdorffNoncompactness_eq_limsup_projRemainderSup_of_norm_id_sub_proj_le_one
      (norm_id_sub_unconditionalBasis_proj_le_one hp) hA

/-- In `lp (fun _ : ℕ ↦ 𝕜) p` (`1 ≤ p < ∞`), the projection remainder suprema of a bounded set
converge monotonically to its Hausdorff measure of noncompactness. -/
theorem tendsto_projRemainderSup_hausdorffNoncompactness (hp : p ≠ ⊤)
    {A : Set (lp (fun _ : ℕ ↦ 𝕜) p)} (hA : Bornology.IsBounded A) :
    Tendsto (fun k ↦ NormedSpace.projRemainderSup ((unconditionalBasis (ι := ℕ) (𝕜 := 𝕜)
      hp).toSchauderBasis.proj k) A) atTop (𝓝 (Metric.hausdorffNoncompactness A)) := by
  let b := (unconditionalBasis (ι := ℕ) (𝕜 := 𝕜) hp).toSchauderBasis
  have heq : (⨅ k, NormedSpace.projRemainderSup (b.proj k) A) = Metric.hausdorffNoncompactness A :=
    le_antisymm ((b.sInf_projRemainderSup_le_limsup hA).trans_eq
      (hausdorffNoncompactness_eq_limsup_projRemainderSup hp hA).symm)
      (b.hausdorffNoncompactness_le_sInf_projRemainderSup hA)
  exact heq ▸ tendsto_atTop_ciInf (antitone_projRemainderSup hp hA)
    (b.bddBelow_range_projRemainderSup A)

/-- Exact `limsup` tail formula for the Hausdorff measure of noncompactness in
`lp (fun _ : ℕ ↦ 𝕜) p` (`1 ≤ p < ∞`). -/
theorem hausdorffNoncompactness_eq_limsup (hp : p ≠ ⊤) {A : Set (lp (fun _ : ℕ ↦ 𝕜) p)}
    (hA : Bornology.IsBounded A) :
    Metric.hausdorffNoncompactness A = limsup (fun k ↦ sSup ((fun x : lp (fun _ : ℕ ↦ 𝕜) p ↦
      (∑' n, ‖x (n + k)‖ ^ p.toReal) ^ (1 / p.toReal)) '' A)) atTop := by
  simpa only [projRemainderSup_unconditionalBasis_eq] using
    hausdorffNoncompactness_eq_limsup_projRemainderSup hp hA

/-- Exact tail limit formula for the Hausdorff measure of noncompactness in
`lp (fun _ : ℕ ↦ 𝕜) p` (`1 ≤ p < ∞`). -/
theorem hausdorffNoncompactness_eq_tendsto (hp : p ≠ ⊤) {A : Set (lp (fun _ : ℕ ↦ 𝕜) p)}
    (hA : Bornology.IsBounded A) :
    Tendsto (fun k ↦ sSup ((fun x : lp (fun _ : ℕ ↦ 𝕜) p ↦
        (∑' n, ‖x (n + k)‖ ^ p.toReal) ^ (1 / p.toReal)) '' A))
      atTop (𝓝 (Metric.hausdorffNoncompactness A)) := by
  simpa only [projRemainderSup_unconditionalBasis_eq] using
    tendsto_projRemainderSup_hausdorffNoncompactness hp hA

/-- Exact tail limit formula for the Hausdorff measure of noncompactness in `ℓ¹(ℕ, 𝕜)`. -/
theorem hausdorffNoncompactness_one_eq_tendsto {A : Set (lp (fun _ : ℕ ↦ 𝕜) 1)}
    (hA : Bornology.IsBounded A) :
    Tendsto (fun k ↦ sSup ((fun x : lp (fun _ : ℕ ↦ 𝕜) 1 ↦ ∑' n, ‖x (n + k)‖) '' A))
      atTop (𝓝 (Metric.hausdorffNoncompactness A)) := by
  simpa only [ENNReal.toReal_one, Real.rpow_one, div_one] using
    hausdorffNoncompactness_eq_tendsto (𝕜 := 𝕜) (p := 1) ENNReal.one_ne_top hA

end HausdorffMNC

end lp

/-! ### Section 6: Hausdorff measure of noncompactness in `GenHahnSpace` -/

namespace SequenceSpace.GenHahnSpace

section HausdorffMNC

variable {𝕜 : Type*} [RCLike 𝕜] {d : ℕ → 𝕜} {hd : ∃ c : ℝ, 0 < c ∧ ∀ n, c ≤ ‖d n‖}

private lemma tail_eq_toLpEquiv (x : GenHahnSpace d hd) (k : ℕ) :
    (∑' n, ‖d (n + k)‖ * ‖forwardDiff x (n + k)‖) = ∑' n, ‖(toLpEquiv d hd x) (n + k)‖ :=
  tsum_congr fun n ↦ by rw [toLpEquiv_apply, norm_mul]

private lemma sSup_tail_eq_toLpEquiv (A : Set (GenHahnSpace d hd)) (k : ℕ) :
    sSup ((fun x : GenHahnSpace d hd ↦ ∑' n, ‖d (n + k)‖ * ‖forwardDiff x (n + k)‖) '' A) =
      sSup ((fun y : lp (fun _ : ℕ ↦ 𝕜) 1 ↦ ∑' n, ‖y (n + k)‖) '' (toLpEquiv d hd '' A)) := by
  congr 1; ext r; simp only [Set.mem_image]
  exact ⟨fun ⟨x, hx, h⟩ ↦ ⟨toLpEquiv d hd x, ⟨x, hx, rfl⟩, (tail_eq_toLpEquiv x k).symm.trans h⟩,
    fun ⟨_, ⟨x, hx, rfl⟩, h⟩ ↦ ⟨x, hx, (tail_eq_toLpEquiv x k).trans h⟩⟩

/-- Exact tail limit formula for the Hausdorff measure of noncompactness in `GenHahnSpace d hd`:
for any bounded `A : Set (GenHahnSpace d hd)`,
`sSup ((fun x ↦ ∑' n, ‖d (n + k)‖ * ‖forwardDiff x (n + k)‖) '' A) → χ(A)` as `k → ∞`. -/
theorem hausdorffNoncompactness_eq_tendsto {A : Set (GenHahnSpace d hd)}
    (hA : Bornology.IsBounded A) :
    Tendsto (fun k ↦ sSup ((fun x : GenHahnSpace d hd ↦
      ∑' n, ‖d (n + k)‖ * ‖forwardDiff x (n + k)‖) '' A))
      atTop (𝓝 (Metric.hausdorffNoncompactness A)) := by
  have hchi : Metric.hausdorffNoncompactness (toLpEquiv d hd '' A) =
      Metric.hausdorffNoncompactness A :=
    (toLpEquiv d hd).toIsometryEquiv.hausdorffNoncompactness_image A
  have ht := lp.hausdorffNoncompactness_one_eq_tendsto (𝕜 := 𝕜)
    ((toLpEquiv d hd).isometry.lipschitzWith.isBounded_image hA)
  rw [hchi] at ht; exact ht.congr fun k ↦ (sSup_tail_eq_toLpEquiv A k).symm

/-- Infimum formula for the Hausdorff measure of noncompactness in `GenHahnSpace d hd`. -/
theorem hausdorffNoncompactness_eq_iInf {A : Set (GenHahnSpace d hd)}
    (hA : Bornology.IsBounded A) : Metric.hausdorffNoncompactness A =
    ⨅ k, sSup ((fun x : GenHahnSpace d hd ↦ ∑' n, ‖d (n + k)‖ * ‖forwardDiff x (n + k)‖) '' A) := by
  have hant : Antitone (fun k ↦ sSup ((fun x : GenHahnSpace d hd ↦
      ∑' n, ‖d (n + k)‖ * ‖forwardDiff x (n + k)‖) '' A)) := by
    have h := lp.antitone_projRemainderSup (𝕜 := 𝕜) (p := 1) ENNReal.one_ne_top
      ((toLpEquiv d hd).isometry.lipschitzWith.isBounded_image hA)
    simpa only [lp.projRemainderSup_unconditionalBasis_eq, ENNReal.toReal_one, Real.rpow_one,
      div_one, ← sSup_tail_eq_toLpEquiv A] using h
  have hbdd : BddBelow (Set.range fun k ↦ sSup ((fun x : GenHahnSpace d hd ↦
      ∑' n, ‖d (n + k)‖ * ‖forwardDiff x (n + k)‖) '' A)) :=
    ⟨0, fun _ ⟨_, hk⟩ ↦ hk ▸ Real.sSup_nonneg fun _ ⟨_, _, h⟩ ↦
      h ▸ tsum_nonneg fun _ ↦ by positivity⟩
  exact tendsto_nhds_unique (hausdorffNoncompactness_eq_tendsto hA) (tendsto_atTop_ciInf hant hbdd)

/-- Limit formula (`limUnder`) for the Hausdorff measure of noncompactness in `GenHahnSpace d hd`.
-/
theorem hausdorffNoncompactness_eq_limUnder {A : Set (GenHahnSpace d hd)}
    (hA : Bornology.IsBounded A) :
    Metric.hausdorffNoncompactness A = limUnder atTop (fun k ↦ sSup ((fun x : GenHahnSpace d hd ↦
      ∑' n, ‖d (n + k)‖ * ‖forwardDiff x (n + k)‖) '' A)) :=
  (hausdorffNoncompactness_eq_tendsto hA).limUnder_eq.symm

/-- Uniform tail decay for continuous maps `f : C(X, GenHahnSpace d hd)` on any compact space
`X`: `⨆ t : X, ∑' n, ‖d (n + k)‖ * ‖forwardDiff (f t) (n + k)‖ → 0` as `k → ∞`. -/
theorem tendsto_iSup_tail_continuousMap {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (f : C(X, GenHahnSpace d hd)) :
    Tendsto (fun k ↦ ⨆ t : X, ∑' n, ‖d (n + k)‖ * ‖forwardDiff (f t) (n + k)‖) atTop (𝓝 0) := by
  have hcpct : IsCompact (Set.range f) := isCompact_range f.continuous
  have ht := hausdorffNoncompactness_eq_tendsto (A := Set.range f) hcpct.isBounded
  rw [Metric.hausdorffNoncompactness_eq_zero_of_totallyBounded hcpct.totallyBounded] at ht
  refine ht.congr fun k ↦ ?_; rw [iSup, ← Set.range_comp']

end HausdorffMNC

end SequenceSpace.GenHahnSpace
