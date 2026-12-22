module

public import Mathlib.Analysis.Normed.Lp.PiLp

import PaperLib.Analysis.BanachLocalTheory.BanachMazur
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Directional Gradient of the `ℓ_q` Squared Norm and Deterministic Greedy Maurey Approximation

This module formalizes Ivanov's `2`-uniform smoothness inequality in finite-dimensional real `ℓ_q`
spaces (`2 ≤ q`), the deterministic greedy Maurey empirical approximation algorithm in `ℓ_q` and
`ℓ_∞^N`, and explicit `[Nontrivial]` witnesses:

1. **Directional gradient of `‖·‖_q²` and `2`-uniform smoothness (`PiLp`)**:
   For `u, v : PiLp (ENNReal.ofReal q) (fun _ : ι ↦ ℝ)`, define the directional gradient
   `PiLp.sqNormGrad u v`, establish right-linearity (`PiLp.sqNormGrad_zero_left`,
   `PiLp.sqNormGrad_zero_right`, `PiLp.sqNormGrad_add_right`, `PiLp.sqNormGrad_smul_right`,
   `PiLp.sqNormGrad_sum_right`), and prove Ivanov's `2`-uniform smoothness bound
   `PiLp.norm_add_sq_le_sqNormGrad` (`2 ≤ q`):
   `‖u + v‖ ^ 2 ≤ ‖u‖ ^ 2 + PiLp.sqNormGrad u v + (q - 1) * ‖v‖ ^ 2`.
   The proof splits on linear dependence (`∃ c, u = c • v`), avoiding any boundary singularity
   at `0`: in the independent case `u + t • v ≠ 0` everywhere on `ℝ`, so `t ↦ ‖u + t • v‖ ^ 2`
   is twice differentiable everywhere on `ℝ` with second derivative at most `2 * (q - 1) * ‖v‖ ^ 2`
   via Hölder's inequality (`q / (q - 2)` and `q / 2` for `q > 2`).
2. **Deterministic greedy Maurey step and sequence in `ℓ_q` (`2 ≤ q`)**:
   Given a finite dictionary `t : Fin m → PiLp (ENNReal.ofReal q) (fun _ : ι ↦ ℝ)` (`[NeZero m]`)
   and target `z`, `PiLp.greedyPiLpNext t z u` selects an index minimizing
   `k ↦ PiLp.sqNormGrad u (t k - z) + (q - 1) * ‖t k - z‖ ^ 2`, generating a deterministic
   sequence `PiLp.greedyPiLpSeq t z : ℕ → Fin m`, `d`-step tuple `PiLp.greedyPiLpIndex t z d`,
   and empirical average `PiLp.greedyPiLpAvg t z d` satisfying
   `‖greedyPiLpAvg t z d - z‖ ^ 2 ≤ ((q - 1) / d) * ∑ k, w k * ‖t k - z‖ ^ 2`
   and `‖greedyPiLpAvg t z d - z‖ ≤ 2 * R * √((q - 1) / d)` whenever `z ∈ conv(t)` and
   `∀ k, ‖t k‖ ≤ R`.
3. **Transfer to `ℓ_∞^N` via `q = max 2 (Real.log N)`**:
   Transferring along `PiLp.idCLE ℝ (Fin N) ∞ (ENNReal.ofReal q)` yields
   `PiLp.greedyTopIndices` and `PiLp.greedyTopAvg`, with explicit bounds
   `2 * R * √(N / d)` (`N < 8`) and `2 * R * exp 1 * √((log N - 1) / d)` (`8 ≤ N`), as well as
   the unified `N = n.choose 2` (`2 ≤ n`) strict bound
   `‖greedyTopAvg t z d - z‖ < 2 * R * √(2 * exp 1 ^ 2 * log n) / √d`.
4. **Nontrivial witnesses**:
   Active `[Nontrivial]` witnesses verifying `PiLp.norm_add_sq_le_sqNormGrad` on
   `PiLp 3 (fun _ : Fin 2 ↦ ℝ)` for linearly independent non-orthogonal vectors, and
   `PiLp.greedyTopAvg` approximation on `PiLp ∞ (fun _ : Fin 3 ↦ ℝ)`.

## Main declarations

- `PiLp.sqNormGrad`, `PiLp.sqNormGrad_def`, `PiLp.sqNormGrad_zero_left`,
  `PiLp.sqNormGrad_zero_right`, `PiLp.sqNormGrad_add_right`, `PiLp.sqNormGrad_smul_right`,
  `PiLp.sqNormGrad_neg_right`, `PiLp.sqNormGrad_sub_right`, `PiLp.sqNormGrad_sum_right`,
  `PiLp.sqNormGrad_self`, `PiLp.sqNormGrad_smul_left_self`, `PiLp.norm_add_sq_le_sqNormGrad`:
  directional gradient of `‖·‖_q²` and `2`-uniform smoothness inequality (`2 ≤ q`).
- `PiLp.greedyPiLpNext`, `PiLp.greedyPiLpNext_spec`, `PiLp.greedyPiLpSeq`,
  `PiLp.greedyPiLpSeq_zero`, `PiLp.greedyPiLpSeq_eq`, `PiLp.greedyPiLpIndex`,
  `PiLp.greedyPiLpIndex_def`, `PiLp.greedyPiLpIndex_apply`, `PiLp.greedyPiLpAvg`,
  `PiLp.greedyPiLpAvg_def`, `PiLp.greedyPiLpAvg_sub_norm_sq_le`,
  `PiLp.norm_greedyPiLpAvg_sub_le_of_norm_le`: deterministic greedy Maurey algorithm in `ℓ_q`.
- `PiLp.greedyTopIndices`, `PiLp.greedyTopIndices_def`, `PiLp.greedyTopAvg`,
  `PiLp.greedyTopAvg_def`, `PiLp.norm_greedyTopAvg_sub_le_of_lt`,
  `PiLp.norm_greedyTopAvg_sub_le_of_le`, `PiLp.norm_greedyTopAvg_sub_le`,
  `PiLp.norm_greedyTopAvg_sub_choose_two_lt`: transfer to `ℓ_∞^N` and `N = n.choose 2`.
- `PiLp.ivanov_smoothness_piLp_three_witness`, `PiLp.greedyTopAvg_fin_three_witness`:
  nontrivial witnesses.

## References

* Alexandros Eskenazis, *$\varepsilon$-isometric dimension reduction for incompressible subsets
  of $\ell_p$*, arXiv:2109.06602 (2021) (source licensed under CC BY 4.0).
-/

public section

open Finset Real
open scoped BigOperators ENNReal Topology

namespace PiLp

section SqNormGrad

variable {ι : Type*} [Fintype ι] {q : ℝ}

/-- Directional derivative of `u ↦ ‖u‖ ^ 2` along `v` in `PiLp (ENNReal.ofReal q) (fun _ : ι ↦ ℝ)`,
defined as `0` when `u = 0` and
`2 * ‖u‖ ^ (2 - q) * ∑ i : ι, |u.ofLp i| ^ (q - 2) * (u.ofLp i * v.ofLp i)` otherwise. -/
noncomputable def sqNormGrad
    (u v : PiLp (ENNReal.ofReal q) (fun _ : ι ↦ ℝ)) : ℝ := by
  classical
  exact if u = 0 then 0
    else 2 * ‖u‖ ^ (2 - q) * ∑ i : ι, |u.ofLp i| ^ (q - 2) * (u.ofLp i * v.ofLp i)

/-- Defining formula for `PiLp.sqNormGrad`. -/
theorem sqNormGrad_def (u v : PiLp (ENNReal.ofReal q) (fun _ : ι ↦ ℝ)) :
    sqNormGrad u v = by
      classical
      exact if u = 0 then 0
        else 2 * ‖u‖ ^ (2 - q) * ∑ i : ι, |u.ofLp i| ^ (q - 2) * (u.ofLp i * v.ofLp i) := by
  classical rfl

/-- Evaluating `PiLp.sqNormGrad` at `u = 0` gives `0`. -/
@[simp, grind =]
theorem sqNormGrad_zero_left (v : PiLp (ENNReal.ofReal q) (fun _ : ι ↦ ℝ)) :
    sqNormGrad (0 : PiLp (ENNReal.ofReal q) (fun _ : ι ↦ ℝ)) v = 0 := by
  classical
  simp [sqNormGrad_def]

/-- Evaluating `PiLp.sqNormGrad` in direction `v = 0` gives `0`. -/
@[simp, grind =]
theorem sqNormGrad_zero_right (u : PiLp (ENNReal.ofReal q) (fun _ : ι ↦ ℝ)) :
    sqNormGrad u (0 : PiLp (ENNReal.ofReal q) (fun _ : ι ↦ ℝ)) = 0 := by
  classical
  rw [sqNormGrad_def]
  split_ifs <;> simp

/-- Additivity of `PiLp.sqNormGrad` in its second argument. -/
theorem sqNormGrad_add_right (u v₁ v₂ : PiLp (ENNReal.ofReal q) (fun _ : ι ↦ ℝ)) :
    sqNormGrad u (v₁ + v₂) = sqNormGrad u v₁ + sqNormGrad u v₂ := by
  classical
  simp only [sqNormGrad_def]
  split_ifs with hu
  · simp
  · have hsum :
        ∑ i : ι, |u.ofLp i| ^ (q - 2) * (u.ofLp i * (v₁ + v₂).ofLp i) =
          (∑ i : ι, |u.ofLp i| ^ (q - 2) * (u.ofLp i * v₁.ofLp i)) +
            (∑ i : ι, |u.ofLp i| ^ (q - 2) * (u.ofLp i * v₂.ofLp i)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change |u.ofLp i| ^ (q - 2) * (u.ofLp i * (v₁.ofLp i + v₂.ofLp i)) = _
      ring
    rw [hsum, mul_add]

/-- Scalar homogeneity of `PiLp.sqNormGrad` in its second argument. -/
theorem sqNormGrad_smul_right (u : PiLp (ENNReal.ofReal q) (fun _ : ι ↦ ℝ)) (c : ℝ)
    (v : PiLp (ENNReal.ofReal q) (fun _ : ι ↦ ℝ)) :
    sqNormGrad u (c • v) = c * sqNormGrad u v := by
  classical
  simp only [sqNormGrad_def]
  split_ifs with hu
  · simp
  · have hsum :
        ∑ i : ι, |u.ofLp i| ^ (q - 2) * (u.ofLp i * (c • v).ofLp i) =
          c * ∑ i : ι, |u.ofLp i| ^ (q - 2) * (u.ofLp i * v.ofLp i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change |u.ofLp i| ^ (q - 2) * (u.ofLp i * (c * v.ofLp i)) = _
      ring
    rw [hsum]
    ring

/-- Negation of the direction argument in `PiLp.sqNormGrad`. -/
theorem sqNormGrad_neg_right (u v : PiLp (ENNReal.ofReal q) (fun _ : ι ↦ ℝ)) :
    sqNormGrad u (-v) = -sqNormGrad u v := by
  simpa [neg_one_smul] using sqNormGrad_smul_right u (-1) v

/-- Subtraction in the direction argument of `PiLp.sqNormGrad`. -/
theorem sqNormGrad_sub_right (u v₁ v₂ : PiLp (ENNReal.ofReal q) (fun _ : ι ↦ ℝ)) :
    sqNormGrad u (v₁ - v₂) = sqNormGrad u v₁ - sqNormGrad u v₂ := by
  rw [sub_eq_add_neg, sqNormGrad_add_right, sqNormGrad_neg_right, sub_eq_add_neg]

/-- Linearity of `PiLp.sqNormGrad` over finite sums in its second argument. -/
theorem sqNormGrad_sum_right {κ : Type*} (u : PiLp (ENNReal.ofReal q) (fun _ : ι ↦ ℝ))
    (s : Finset κ) (v : κ → PiLp (ENNReal.ofReal q) (fun _ : ι ↦ ℝ)) :
    sqNormGrad u (∑ k ∈ s, v k) = ∑ k ∈ s, sqNormGrad u (v k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, sqNormGrad_add_right, ih]

private lemma abs_rpow_sub_two_mul_sq {x : ℝ} (hq : 0 < q) :
    |x| ^ (q - 2) * (x * x) = |x| ^ q := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [hq.ne']
  · have hax : 0 < |x| := abs_pos.2 hx
    rw [← sq, ← sq_abs x, ← Real.rpow_natCast |x| 2, ← Real.rpow_add hax]
    norm_num

private lemma norm_piLp_ofReal_rpow_eq_sum (hq : 0 < q)
    (u : PiLp (ENNReal.ofReal q) (fun _ : ι ↦ ℝ)) :
    ‖u‖ ^ q = ∑ i : ι, |u.ofLp i| ^ q := by
  have hto : (ENNReal.ofReal q).toReal = q := ENNReal.toReal_ofReal hq.le
  have hp_pos : 0 < (ENNReal.ofReal q).toReal := by rwa [hto]
  rw [PiLp.norm_eq_sum hp_pos, hto]
  simp only [Real.norm_eq_abs]
  change ((∑ i : ι, |u.ofLp i| ^ q) ^ (1 / q)) ^ q = _
  rw [one_div, Real.rpow_inv_rpow (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
    hq.ne']

/-- Euler homogeneity identity `sqNormGrad u u = 2 * ‖u‖ ^ 2` for `0 < q`. -/
theorem sqNormGrad_self (hq : 0 < q) (u : PiLp (ENNReal.ofReal q) (fun _ : ι ↦ ℝ)) :
    sqNormGrad u u = 2 * ‖u‖ ^ 2 := by
  classical
  have hto : (ENNReal.ofReal q).toReal = q := ENNReal.toReal_ofReal hq.le
  have hp_pos : 0 < (ENNReal.ofReal q).toReal := by rwa [hto]
  rw [sqNormGrad_def]
  split_ifs with hu
  · have hnorm0 : ‖(0 : PiLp (ENNReal.ofReal q) (fun _ : ι ↦ ℝ))‖ = 0 := by
      rw [PiLp.norm_eq_sum hp_pos, hto]
      simp [Real.zero_rpow hq.ne', Real.zero_rpow (inv_ne_zero hq.ne')]
    simp [hu, hnorm0]
  · have hsum : ∑ i : ι, |u.ofLp i| ^ (q - 2) * (u.ofLp i * u.ofLp i) = ‖u‖ ^ q := by
      rw [norm_piLp_ofReal_rpow_eq_sum hq u]
      exact Finset.sum_congr rfl fun i _ ↦ abs_rpow_sub_two_mul_sq hq
    rw [hsum]
    have hnorm_pos : 0 < ‖u‖ := by
      by_contra hle
      push Not at hle
      have hnorm0 : ‖u‖ = 0 := le_antisymm hle <| by
        rw [PiLp.norm_eq_sum hp_pos]
        exact Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) _
      have hpow0 : ‖u‖ ^ q = 0 := by rw [hnorm0, Real.zero_rpow hq.ne']
      rw [norm_piLp_ofReal_rpow_eq_sum hq u] at hpow0
      have hall : ∀ i ∈ Finset.univ, |u.ofLp i| ^ q = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
          Real.rpow_nonneg (abs_nonneg _) _).1 hpow0
      apply hu
      ext i
      have hi := hall i (Finset.mem_univ i)
      rw [Real.rpow_eq_zero (abs_nonneg _) hq.ne', abs_eq_zero] at hi
      exact hi
    rw [mul_assoc, ← Real.rpow_add hnorm_pos, sub_add_cancel, Real.rpow_two]

/-- Directional gradient along a scalar multiple `c • v` in the base argument (`2 ≤ q`). -/
theorem sqNormGrad_smul_left_self (hq : 2 ≤ q) (c : ℝ)
    (v : PiLp (ENNReal.ofReal q) (fun _ : ι ↦ ℝ)) :
    sqNormGrad (c • v) v = 2 * c * ‖v‖ ^ 2 := by
  classical
  have : Fact (1 ≤ ENNReal.ofReal q) := ⟨ENNReal.one_le_ofReal.2 (by linarith)⟩
  have hq0 : 0 < q := by linarith
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  have hcv : c • v ≠ 0 := smul_ne_zero hc hv
  have hnorm_v : 0 < ‖v‖ := norm_pos_iff.2 hv
  have hnorm_cv : ‖c • v‖ = |c| * ‖v‖ := norm_smul c v
  have hac : 0 < |c| := abs_pos.2 hc
  rw [sqNormGrad_def]
  split_ifs
  · contradiction
  rw [hnorm_cv]
  have hsum :
      ∑ i : ι, |(c • v).ofLp i| ^ (q - 2) * ((c • v).ofLp i * v.ofLp i) =
        |c| ^ (q - 2) * c * ‖v‖ ^ q := by
    rw [norm_piLp_ofReal_rpow_eq_sum hq0 v, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change |c * v.ofLp i| ^ (q - 2) * (c * v.ofLp i * v.ofLp i) =
      |c| ^ (q - 2) * c * |v.ofLp i| ^ q
    rw [abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _),
      ← abs_rpow_sub_two_mul_sq hq0]
    ring
  rw [hsum, Real.mul_rpow (abs_nonneg _) (norm_nonneg _)]
  calc 2 * (|c| ^ (2 - q) * ‖v‖ ^ (2 - q)) * (|c| ^ (q - 2) * c * ‖v‖ ^ q)
      = 2 * ((|c| ^ (2 - q) * |c| ^ (q - 2)) * c) * (‖v‖ ^ (2 - q) * ‖v‖ ^ q) := by ring
    _ = 2 * (|c| ^ ((2 - q) + (q - 2)) * c) * ‖v‖ ^ ((2 - q) + q) := by
        rw [← Real.rpow_add hac, ← Real.rpow_add hnorm_v]
    _ = 2 * c * ‖v‖ ^ 2 := by norm_num

private lemma hasDerivAt_abs_rpow (hq : 2 ≤ q) (s : ℝ) :
    HasDerivAt (fun x : ℝ ↦ |x| ^ q) (q * |s| ^ (q - 2) * s) s := by
  rcases lt_trichotomy s 0 with hs | rfl | hs
  · have hev : (fun x : ℝ ↦ |x| ^ q) =ᶠ[𝓝 s] fun x : ℝ ↦ (-x) ^ q :=
      (eventually_lt_nhds hs).mono fun x hx ↦ by dsimp only; rw [abs_of_neg hx]
    have hd : HasDerivAt (fun x : ℝ ↦ (-x) ^ q) ((-1) * q * (-s) ^ (q - 1)) s :=
      (hasDerivAt_neg s).rpow_const (Or.inl (neg_pos.2 hs).ne')
    refine hd.congr_of_eventuallyEq hev |>.congr_deriv ?_
    rw [abs_of_neg hs, show q - 1 = (q - 2) + 1 by ring, Real.rpow_add_one (neg_pos.2 hs).ne']
    ring
  · simp only [abs_zero, mul_zero]
    rw [hasDerivAt_iff_tendsto]
    have hq1 : 0 < q - 1 := by linarith
    have hq0 : q ≠ 0 := by linarith
    have heq : (fun x' : ℝ ↦ ‖x' - 0‖⁻¹ * ‖|x'| ^ q - |0| ^ q - (x' - 0) • (0 : ℝ)‖) =
        fun x' : ℝ ↦ |x'| ^ (q - 1) := by
      ext x'
      simp only [sub_zero, smul_zero, Real.norm_eq_abs, abs_zero, Real.zero_rpow hq0]
      rcases eq_or_ne x' 0 with rfl | hx'
      · simp [hq1.ne']
      · have hax' : 0 < |x'| := abs_pos.2 hx'
        rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _), ← Real.rpow_neg_one |x'|,
          ← Real.rpow_add hax', neg_add_eq_sub]
    rw [heq]
    have hcont : ContinuousAt (fun x' : ℝ ↦ |x'| ^ (q - 1)) 0 :=
      continuousAt_id.abs.rpow_const (Or.inr hq1.le)
    simpa [hq1.ne'] using hcont.tendsto
  · have hev : (fun x : ℝ ↦ |x| ^ q) =ᶠ[𝓝 s] fun x : ℝ ↦ x ^ q :=
      (eventually_gt_nhds hs).mono fun x hx ↦ by dsimp only; rw [abs_of_pos hx]
    have hd : HasDerivAt (fun x : ℝ ↦ x ^ q) (q * s ^ (q - 1)) s := by
      simpa using (hasDerivAt_id s).rpow_const (Or.inl hs.ne')
    refine hd.congr_of_eventuallyEq hev |>.congr_deriv ?_
    rw [abs_of_pos hs, mul_assoc, show q - 1 = (q - 2) + 1 by ring, Real.rpow_add_one hs.ne']

private lemma hasDerivAt_abs_rpow_sub_two_mul (hq : 2 ≤ q) (s : ℝ) :
    HasDerivAt (fun x : ℝ ↦ |x| ^ (q - 2) * x) ((q - 1) * |s| ^ (q - 2)) s := by
  rcases hq.eq_or_lt with rfl | hq_lt
  · have hd : HasDerivAt (fun x : ℝ ↦ x) 1 s := hasDerivAt_id s
    convert hd using 1
    · ext x; simp
    · norm_num
  · rcases lt_trichotomy s 0 with hs | rfl | hs
    · have hev : (fun x : ℝ ↦ |x| ^ (q - 2) * x) =ᶠ[𝓝 s] fun x : ℝ ↦ -((-x) ^ (q - 1)) :=
        (eventually_lt_nhds hs).mono fun x hx ↦ by
          dsimp only
          have hax : 0 < -x := neg_pos.2 hx
          rw [abs_of_neg hx, show q - 1 = (q - 2) + 1 by ring, Real.rpow_add_one hax.ne']
          ring
      have hd :
          HasDerivAt (fun x : ℝ ↦ -((-x) ^ (q - 1))) (-((-1) * (q - 1) * (-s) ^ (q - 2))) s := by
        have h1 : HasDerivAt (fun x : ℝ ↦ (-x) ^ (q - 1))
            ((-1) * (q - 1) * (-s) ^ ((q - 1) - 1)) s :=
          (hasDerivAt_neg s).rpow_const (Or.inl (neg_pos.2 hs).ne')
        convert h1.fun_neg using 1
        rw [show (q - 1) - 1 = q - 2 by ring]
      refine hd.congr_of_eventuallyEq hev |>.congr_deriv ?_
      rw [abs_of_neg hs]
      ring
    · have hq2 : 0 < q - 2 := sub_pos.2 hq_lt
      simp only [abs_zero, Real.zero_rpow hq2.ne', mul_zero]
      rw [hasDerivAt_iff_tendsto]
      have heq :
          (fun x' : ℝ ↦ ‖x' - 0‖⁻¹ * ‖|x'| ^ (q - 2) * x' - |0| ^ (q - 2) * 0 -
            (x' - 0) • (0 : ℝ)‖) = fun x' : ℝ ↦ |x'| ^ (q - 2) := by
        ext x'
        simp only [sub_zero, mul_zero, smul_zero, Real.norm_eq_abs]
        rcases eq_or_ne x' 0 with rfl | hx'
        · simp [hq2.ne']
        · rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
            mul_comm |x'|⁻¹ _, mul_assoc, mul_inv_cancel₀ (abs_pos.2 hx').ne', mul_one]
      rw [heq]
      have hcont : ContinuousAt (fun x' : ℝ ↦ |x'| ^ (q - 2)) 0 :=
        continuousAt_id.abs.rpow_const (Or.inr hq2.le)
      simpa [hq2.ne'] using hcont.tendsto
    · have hev : (fun x : ℝ ↦ |x| ^ (q - 2) * x) =ᶠ[𝓝 s] fun x : ℝ ↦ x ^ (q - 1) :=
        (eventually_gt_nhds hs).mono fun x hx ↦ by
          dsimp only
          rw [abs_of_pos hx, show q - 1 = (q - 2) + 1 by ring, Real.rpow_add_one hx.ne']
      have hd : HasDerivAt (fun x : ℝ ↦ x ^ (q - 1)) ((q - 1) * s ^ (q - 2)) s := by
        have h1 : HasDerivAt (fun x : ℝ ↦ x ^ (q - 1)) ((q - 1) * s ^ ((q - 1) - 1)) s := by
          simpa using (hasDerivAt_id s).rpow_const (Or.inl hs.ne')
        simpa [show (q - 1) - 1 = q - 2 by ring] using h1
      refine hd.congr_of_eventuallyEq hev |>.congr_deriv ?_
      rw [abs_of_pos hs]

private lemma sum_abs_rpow_sub_two_mul_sq_le (hq : 2 ≤ q)
    (x v : ι → ℝ) :
    ∑ i : ι, |x i| ^ (q - 2) * (v i) ^ 2 ≤
      (∑ i : ι, |x i| ^ q) ^ ((q - 2) / q) * (∑ i : ι, |v i| ^ q) ^ (2 / q) := by
  rcases hq.eq_or_lt with rfl | hq_lt
  · simp only [sub_self, Real.rpow_zero, one_mul, zero_div]
    rw [show (2 : ℝ) / 2 = 1 by norm_num, Real.rpow_one]
    exact (Finset.sum_congr rfl fun i _ ↦ by rw [← sq_abs, Real.rpow_two]).le
  · have hq_pos : 0 < q := by linarith
    have hq2_pos : 0 < q - 2 := sub_pos.2 hq_lt
    let p₁ : ℝ := q / (q - 2)
    let p₂ : ℝ := q / 2
    have hp₁ : 1 < p₁ := (one_lt_div hq2_pos).2 (by linarith)
    have hp₁₂ : p₁.HolderConjugate p₂ := Real.holderConjugate_iff.2 ⟨hp₁, by
      dsimp [p₁, p₂]
      field_simp [hq_pos.ne', hq2_pos.ne']
      ring⟩
    have hholder := Real.inner_le_Lp_mul_Lq_of_nonneg Finset.univ hp₁₂
      (f := fun i : ι ↦ |x i| ^ (q - 2)) (g := fun i : ι ↦ (v i) ^ 2)
      (fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) (fun _ _ ↦ sq_nonneg _)
    have hsum1 : ∑ i : ι, (|x i| ^ (q - 2)) ^ p₁ = ∑ i : ι, |x i| ^ q := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Real.rpow_mul (abs_nonneg _)]
      dsimp [p₁]
      rw [mul_div_cancel₀ _ hq2_pos.ne']
    have hsum2 : ∑ i : ι, ((v i) ^ 2) ^ p₂ = ∑ i : ι, |v i| ^ q := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← sq_abs (v i), ← Real.rpow_natCast |v i| 2, ← Real.rpow_mul (abs_nonneg _)]
      dsimp [p₂]
      rw [show (2 : ℝ) * (q / 2) = q by ring]
    rw [hsum1, hsum2] at hholder
    simpa [p₁, p₂, one_div_div] using hholder

/-- **Ivanov's `2`-uniform smoothness inequality** in `PiLp (ENNReal.ofReal q) (fun _ : ι ↦ ℝ)`
for `2 ≤ q`: `‖u + v‖ ^ 2 ≤ ‖u‖ ^ 2 + PiLp.sqNormGrad u v + (q - 1) * ‖v‖ ^ 2`. -/
theorem norm_add_sq_le_sqNormGrad (hq : 2 ≤ q)
    (u v : PiLp (ENNReal.ofReal q) (fun _ : ι ↦ ℝ)) :
    ‖u + v‖ ^ 2 ≤ ‖u‖ ^ 2 + sqNormGrad u v + (q - 1) * ‖v‖ ^ 2 := by
  have : Fact (1 ≤ ENNReal.ofReal q) := ⟨ENNReal.one_le_ofReal.2 (by linarith)⟩
  have hq0 : 0 < q := by linarith
  by_cases hdep : ∃ c : ℝ, u = c • v
  · obtain ⟨c, rfl⟩ := hdep
    rw [show c • v + v = (c + 1) • v by rw [add_smul, one_smul],
      norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow,
      sq_abs, sq_abs, sqNormGrad_smul_left_self hq]
    have hq2 : 0 ≤ (q - 2) * ‖v‖ ^ 2 := mul_nonneg (sub_nonneg.2 hq) (sq_nonneg _)
    linarith
  · have hne : ∀ t : ℝ, u + t • v ≠ 0 := by
      intro t ht
      apply hdep
      refine ⟨-t, ?_⟩
      rw [neg_smul, ← add_eq_zero_iff_eq_neg]
      exact ht
    let f : ℝ → ℝ := fun t ↦ ∑ i : ι, |u.ofLp i + t * v.ofLp i| ^ q
    let f' : ℝ → ℝ := fun t ↦
      ∑ i : ι, q * |u.ofLp i + t * v.ofLp i| ^ (q - 2) * (u.ofLp i + t * v.ofLp i) * v.ofLp i
    let f'' : ℝ → ℝ := fun t ↦
      ∑ i : ι, q * (q - 1) * |u.ofLp i + t * v.ofLp i| ^ (q - 2) * (v.ofLp i) ^ 2
    have hf_pos : ∀ t : ℝ, 0 < f t := by
      intro t
      have hsum_eq : f t = ‖u + t • v‖ ^ q := by
        rw [norm_piLp_ofReal_rpow_eq_sum hq0 (u + t • v)]
        exact Finset.sum_congr rfl fun i _ ↦ rfl
      rw [hsum_eq]
      exact Real.rpow_pos_of_pos (norm_pos_iff.2 (hne t)) _
    have hf_deriv : ∀ t : ℝ, HasDerivAt f (f' t) t := by
      intro t
      refine HasDerivAt.fun_sum fun i _ ↦ ?_
      have hl : HasDerivAt (fun s : ℝ ↦ u.ofLp i + s * v.ofLp i) (v.ofLp i) t := by
        have h1 := (hasDerivAt_const t (u.ofLp i)).fun_add
          ((hasDerivAt_id t).mul_const (v.ofLp i))
        simpa [one_mul] using h1
      have hc := (hasDerivAt_abs_rpow hq (u.ofLp i + t * v.ofLp i)).comp t hl
      simpa [Function.comp_def, mul_assoc] using hc
    have hf'_deriv : ∀ t : ℝ, HasDerivAt f' (f'' t) t := by
      intro t
      refine HasDerivAt.fun_sum fun i _ ↦ ?_
      have hl : HasDerivAt (fun s : ℝ ↦ u.ofLp i + s * v.ofLp i) (v.ofLp i) t := by
        have h1 := (hasDerivAt_const t (u.ofLp i)).fun_add
          ((hasDerivAt_id t).mul_const (v.ofLp i))
        simpa [one_mul] using h1
      have hd1 := (hasDerivAt_abs_rpow_sub_two_mul hq (u.ofLp i + t * v.ofLp i)).comp t hl
      have hd2 := ((hd1.const_mul q).mul_const (v.ofLp i))
      convert hd2 using 1
      · ext s; dsimp [Function.comp_def]; ring
      · ring
    let F : ℝ → ℝ := fun t ↦ (f t) ^ (2 / q)
    let F' : ℝ → ℝ := fun t ↦ (2 / q) * (f t) ^ (2 / q - 1) * f' t
    let F'' : ℝ → ℝ := fun t ↦
      (2 / q) * ((f' t * (2 / q - 1) * (f t) ^ (2 / q - 2)) * f' t +
        (f t) ^ (2 / q - 1) * f'' t)
    have hF_deriv : ∀ t : ℝ, HasDerivAt F (F' t) t := by
      intro t
      have hd := (hf_deriv t).rpow_const (Or.inl (hf_pos t).ne') (p := 2 / q)
      convert hd using 1
      dsimp [F']
      ring
    have hF'_deriv : ∀ t : ℝ, HasDerivAt F' (F'' t) t := by
      intro t
      have hpow :
          HasDerivAt (fun s : ℝ ↦ (f s) ^ (2 / q - 1))
            (f' t * (2 / q - 1) * (f t) ^ (2 / q - 2)) t := by
        convert (hf_deriv t).rpow_const (Or.inl (hf_pos t).ne') (p := 2 / q - 1) using 1
        rw [show 2 / q - 1 - 1 = 2 / q - 2 by ring]
      have hmul := (hpow.fun_mul (hf'_deriv t)).const_mul (2 / q)
      convert hmul using 1
      ext s; dsimp [F']; ring
    have hF_eq_norm_sq : ∀ t : ℝ, F t = ‖u + t • v‖ ^ 2 := by
      intro t
      dsimp [F]
      have hsum_eq : f t = ‖u + t • v‖ ^ q := by
        rw [norm_piLp_ofReal_rpow_eq_sum hq0 (u + t • v)]
        exact Finset.sum_congr rfl fun i _ ↦ rfl
      rw [hsum_eq, ← Real.rpow_mul (norm_nonneg _), mul_div_cancel₀ _ hq0.ne', Real.rpow_two]
    have hF'_zero : F' 0 = sqNormGrad u v := by
      classical
      have hu0 : u ≠ 0 := by simpa using hne 0
      rw [sqNormGrad_def]
      split_ifs
      · contradiction
      dsimp [F', f, f']
      have h0 : ∑ i : ι, |u.ofLp i + 0 * v.ofLp i| ^ q = ‖u‖ ^ q := by
        rw [norm_piLp_ofReal_rpow_eq_sum hq0 u]
        simp
      have h1 :
          ∑ i : ι, q * |u.ofLp i + 0 * v.ofLp i| ^ (q - 2) *
            (u.ofLp i + 0 * v.ofLp i) * v.ofLp i =
            q * ∑ i : ι, |u.ofLp i| ^ (q - 2) * (u.ofLp i * v.ofLp i) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [zero_mul, add_zero]
        ring
      rw [h0, h1, ← Real.rpow_mul (norm_nonneg _)]
      have hexp : q * (2 / q - 1) = 2 - q := by
        field_simp [hq0.ne']
      rw [hexp]
      field_simp [hq0.ne']
    have hF''_le : ∀ t : ℝ, F'' t ≤ 2 * (q - 1) * ‖v‖ ^ 2 := by
      intro t
      dsimp [F'']
      have hft_pos : 0 < f t := hf_pos t
      have hfirst : (2 / q) * ((f' t * (2 / q - 1) * (f t) ^ (2 / q - 2)) * f' t) ≤ 0 := by
        have h2q_nn : 0 ≤ 2 / q := by positivity
        have h2q1_np : 2 / q - 1 ≤ 0 := by
          rw [sub_nonpos, div_le_one hq0]
          exact hq
        have hpow_nn : 0 ≤ (f t) ^ (2 / q - 2) := Real.rpow_nonneg hft_pos.le _
        have hsq_nn : 0 ≤ f' t * f' t := mul_self_nonneg _
        have hA : (2 / q) * (2 / q - 1) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h2q_nn h2q1_np
        have hB : 0 ≤ (f t) ^ (2 / q - 2) * (f' t * f' t) := mul_nonneg hpow_nn hsq_nn
        have hrew : (2 / q) * ((f' t * (2 / q - 1) * (f t) ^ (2 / q - 2)) * f' t) =
            ((2 / q) * (2 / q - 1)) * ((f t) ^ (2 / q - 2) * (f' t * f' t)) := by ring
        rw [hrew]
        exact mul_nonpos_of_nonpos_of_nonneg hA hB
      have hf''_rewrite :
          f'' t = q * (q - 1) * ∑ i : ι, |u.ofLp i + t * v.ofLp i| ^ (q - 2) * (v.ofLp i) ^ 2 := by
        dsimp [f'']
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
      have hholder := sum_abs_rpow_sub_two_mul_sq_le hq
        (fun i ↦ u.ofLp i + t * v.ofLp i) (fun i ↦ v.ofLp i)
      have hv_sum : (∑ i : ι, |v.ofLp i| ^ q) ^ (2 / q) = ‖v‖ ^ 2 := by
        rw [← norm_piLp_ofReal_rpow_eq_sum hq0 v, ← Real.rpow_mul (norm_nonneg _),
          mul_div_cancel₀ _ hq0.ne', Real.rpow_two]
      rw [hv_sum] at hholder
      have hsecond : (2 / q) * ((f t) ^ (2 / q - 1) * f'' t) ≤ 2 * (q - 1) * ‖v‖ ^ 2 := by
        rw [hf''_rewrite]
        have hcoef_nn : 0 ≤ (2 / q) * (f t) ^ (2 / q - 1) * (q * (q - 1)) := by
          have h1 : 0 ≤ q - 1 := by linarith
          positivity [Real.rpow_nonneg hft_pos.le (2 / q - 1)]
        calc (2 / q) * ((f t) ^ (2 / q - 1) *
              (q * (q - 1) * ∑ i : ι, |u.ofLp i + t * v.ofLp i| ^ (q - 2) * (v.ofLp i) ^ 2))
            = ((2 / q) * (f t) ^ (2 / q - 1) * (q * (q - 1))) *
                ∑ i : ι, |u.ofLp i + t * v.ofLp i| ^ (q - 2) * (v.ofLp i) ^ 2 := by ring
          _ ≤ ((2 / q) * (f t) ^ (2 / q - 1) * (q * (q - 1))) *
                ((f t) ^ ((q - 2) / q) * ‖v‖ ^ 2) :=
              mul_le_mul_of_nonneg_left hholder hcoef_nn
          _ = 2 * (q - 1) * ((f t) ^ (2 / q - 1) * (f t) ^ ((q - 2) / q)) * ‖v‖ ^ 2 := by
              field_simp [hq0.ne']
          _ = 2 * (q - 1) * ‖v‖ ^ 2 := by
              rw [← Real.rpow_add hft_pos,
                show (2 / q - 1) + (q - 2) / q = 0 by field_simp [hq0.ne']; ring,
                Real.rpow_zero, mul_one]
      linarith [show F'' t = (2 / q) * ((f' t * (2 / q - 1) * (f t) ^ (2 / q - 2)) * f' t) +
        (2 / q) * ((f t) ^ (2 / q - 1) * f'' t) by dsimp [F'']; ring]
    let g : ℝ → ℝ := fun t ↦ F t - F 0 - F' 0 * t - (q - 1) * ‖v‖ ^ 2 * t ^ 2
    let g' : ℝ → ℝ := fun t ↦ F' t - F' 0 - 2 * (q - 1) * ‖v‖ ^ 2 * t
    have hg_deriv : ∀ t : ℝ, HasDerivAt g (g' t) t := by
      intro t
      have ht2 : HasDerivAt (fun s : ℝ ↦ (q - 1) * ‖v‖ ^ 2 * s ^ 2)
          (2 * (q - 1) * ‖v‖ ^ 2 * t) t := by
        convert ((hasDerivAt_pow 2 t).const_mul ((q - 1) * ‖v‖ ^ 2)) using 1
        ring
      have hlin : HasDerivAt (fun s : ℝ ↦ F 0 + F' 0 * s) (F' 0) t := by
        have h1 := (hasDerivAt_const t (F 0)).fun_add ((hasDerivAt_id t).const_mul (F' 0))
        simpa [mul_one] using h1
      have hd := ((hF_deriv t).fun_sub hlin).fun_sub ht2
      convert hd using 1
      ext s; dsimp [g]; ring
    have hg'_deriv : ∀ t : ℝ, HasDerivAt g' (F'' t - 2 * (q - 1) * ‖v‖ ^ 2) t := by
      intro t
      have hlin : HasDerivAt (fun s : ℝ ↦ F' 0 + 2 * (q - 1) * ‖v‖ ^ 2 * s)
          (2 * (q - 1) * ‖v‖ ^ 2) t := by
        have h1 := (hasDerivAt_const t (F' 0)).fun_add
          ((hasDerivAt_id t).const_mul (2 * (q - 1) * ‖v‖ ^ 2))
        simpa [mul_one] using h1
      convert (hF'_deriv t).fun_sub hlin using 1
      ext s; dsimp [g']; ring
    have hg'_anti : Antitone g' :=
      antitone_of_hasDerivAt_nonpos hg'_deriv fun t ↦ sub_nonpos.2 (hF''_le t)
    have hg'_nonpos : ∀ t ∈ Set.Icc (0 : ℝ) 1, g' t ≤ 0 := by
      intro t ht
      have hg'0 : g' 0 = 0 := by dsimp [g']; ring
      exact (hg'_anti ht.1).trans_eq hg'0
    have hg_cont : ContinuousOn g (Set.Icc (0 : ℝ) 1) :=
      fun t _ ↦ (hg_deriv t).continuousAt.continuousWithinAt
    have hg_anti : AntitoneOn g (Set.Icc (0 : ℝ) 1) :=
      antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 1) hg_cont
        (fun t _ ↦ (hg_deriv t).hasDerivWithinAt)
        (fun t ht ↦ hg'_nonpos t (interior_subset ht))
    have hg_le : g 1 ≤ g 0 := hg_anti (Set.left_mem_Icc.2 zero_le_one)
      (Set.right_mem_Icc.2 zero_le_one) zero_le_one
    have hg0 : g 0 = 0 := by dsimp [g]; ring
    have hF1 : F 1 = ‖u + v‖ ^ 2 := by simpa using hF_eq_norm_sq 1
    have hF0 : F 0 = ‖u‖ ^ 2 := by simpa using hF_eq_norm_sq 0
    rw [hg0] at hg_le
    dsimp [g] at hg_le
    rw [hF1, hF0, hF'_zero] at hg_le
    linarith

end SqNormGrad

end PiLp

namespace PiLp

section GreedyPiLp

variable {ι : Type*} [Fintype ι] {q : ℝ} {m : ℕ} [NeZero m]

/-- One greedy Maurey selection step in `PiLp (ENNReal.ofReal q) (fun _ : ι ↦ ℝ)`, choosing an
index `k : Fin m` minimizing `PiLp.sqNormGrad u (t k - z) + (q - 1) * ‖t k - z‖ ^ 2`. -/
noncomputable def greedyPiLpNext
    (t : Fin m → PiLp (ENNReal.ofReal q) (fun _ : ι ↦ ℝ))
    (z u : PiLp (ENNReal.ofReal q) (fun _ : ι ↦ ℝ)) : Fin m :=
  (Finset.univ.exists_min_image
    (fun k : Fin m ↦ PiLp.sqNormGrad u (t k - z) + (q - 1) * ‖t k - z‖ ^ 2)
    Finset.univ_nonempty).choose

/-- Minimizing specification of `PiLp.greedyPiLpNext`. -/
theorem greedyPiLpNext_spec
    (t : Fin m → PiLp (ENNReal.ofReal q) (fun _ : ι ↦ ℝ))
    (z u : PiLp (ENNReal.ofReal q) (fun _ : ι ↦ ℝ)) (k : Fin m) :
    PiLp.sqNormGrad u (t (greedyPiLpNext t z u) - z) +
        (q - 1) * ‖t (greedyPiLpNext t z u) - z‖ ^ 2 ≤
      PiLp.sqNormGrad u (t k - z) + (q - 1) * ‖t k - z‖ ^ 2 :=
  (Finset.univ.exists_min_image
    (fun j : Fin m ↦ PiLp.sqNormGrad u (t j - z) + (q - 1) * ‖t j - z‖ ^ 2)
    Finset.univ_nonempty).choose_spec.2 k (Finset.mem_univ k)

private noncomputable def greedyPiLpState
    (t : Fin m → PiLp (ENNReal.ofReal q) (fun _ : ι ↦ ℝ))
    (z : PiLp (ENNReal.ofReal q) (fun _ : ι ↦ ℝ)) :
    ℕ → PiLp (ENNReal.ofReal q) (fun _ : ι ↦ ℝ)
  | 0 => 0
  | s + 1 => greedyPiLpState t z s + (t (greedyPiLpNext t z (greedyPiLpState t z s)) - z)

/-- Infinite deterministic greedy Maurey index sequence `ℕ → Fin m` in
`PiLp (ENNReal.ofReal q) (fun _ : ι ↦ ℝ)`. -/
noncomputable def greedyPiLpSeq
    (t : Fin m → PiLp (ENNReal.ofReal q) (fun _ : ι ↦ ℝ))
    (z : PiLp (ENNReal.ofReal q) (fun _ : ι ↦ ℝ)) (s : ℕ) : Fin m :=
  greedyPiLpNext t z (greedyPiLpState t z s)

private lemma greedyPiLpState_eq_sum_sub (t : Fin m → PiLp (ENNReal.ofReal q) (fun _ : ι ↦ ℝ))
    (z : PiLp (ENNReal.ofReal q) (fun _ : ι ↦ ℝ)) (s : ℕ) :
    greedyPiLpState t z s = (∑ r ∈ Finset.range s, t (greedyPiLpSeq t z r)) - (s : ℝ) • z := by
  induction s with
  | zero => simp [greedyPiLpState]
  | succ s ih =>
    rw [greedyPiLpState]
    change greedyPiLpState t z s + (t (greedyPiLpSeq t z s) - z) = _
    rw [ih, Finset.sum_range_succ, Nat.cast_succ, add_smul, one_smul]
    abel

/-- Initial step of `PiLp.greedyPiLpSeq`. -/
theorem greedyPiLpSeq_zero
    (t : Fin m → PiLp (ENNReal.ofReal q) (fun _ : ι ↦ ℝ))
    (z : PiLp (ENNReal.ofReal q) (fun _ : ι ↦ ℝ)) :
    greedyPiLpSeq t z 0 = greedyPiLpNext t z 0 := by
  rfl

/-- Recursive characterization of `PiLp.greedyPiLpSeq` at step `s` in terms of the partial
residual `(∑ r ∈ Finset.range s, t (greedyPiLpSeq t z r)) - (s : ℝ) • z`. -/
theorem greedyPiLpSeq_eq
    (t : Fin m → PiLp (ENNReal.ofReal q) (fun _ : ι ↦ ℝ))
    (z : PiLp (ENNReal.ofReal q) (fun _ : ι ↦ ℝ)) (s : ℕ) :
    greedyPiLpSeq t z s =
      greedyPiLpNext t z ((∑ r ∈ Finset.range s, t (greedyPiLpSeq t z r)) - (s : ℝ) • z) := by
  rw [greedyPiLpSeq, greedyPiLpState_eq_sum_sub]

/-- `d`-step deterministic greedy Maurey index tuple `Fin d → Fin m` in
`PiLp (ENNReal.ofReal q) (fun _ : ι ↦ ℝ)`. -/
noncomputable def greedyPiLpIndex
    (t : Fin m → PiLp (ENNReal.ofReal q) (fun _ : ι ↦ ℝ))
    (z : PiLp (ENNReal.ofReal q) (fun _ : ι ↦ ℝ)) (d : ℕ) : Fin d → Fin m :=
  fun s ↦ greedyPiLpSeq t z s.val

/-- Defining formula for `PiLp.greedyPiLpIndex`. -/
theorem greedyPiLpIndex_def
    (t : Fin m → PiLp (ENNReal.ofReal q) (fun _ : ι ↦ ℝ))
    (z : PiLp (ENNReal.ofReal q) (fun _ : ι ↦ ℝ)) (d : ℕ) :
    greedyPiLpIndex t z d = fun s ↦ greedyPiLpSeq t z s.val := by
  rfl

/-- Evaluation of `PiLp.greedyPiLpIndex` at step `s : Fin d`. -/
@[simp, grind =]
theorem greedyPiLpIndex_apply
    (t : Fin m → PiLp (ENNReal.ofReal q) (fun _ : ι ↦ ℝ))
    (z : PiLp (ENNReal.ofReal q) (fun _ : ι ↦ ℝ)) (d : ℕ) (s : Fin d) :
    greedyPiLpIndex t z d s = greedyPiLpSeq t z s.val := by
  rfl

/-- `d`-step deterministic greedy Maurey empirical average in
`PiLp (ENNReal.ofReal q) (fun _ : ι ↦ ℝ)`. -/
noncomputable def greedyPiLpAvg
    (t : Fin m → PiLp (ENNReal.ofReal q) (fun _ : ι ↦ ℝ))
    (z : PiLp (ENNReal.ofReal q) (fun _ : ι ↦ ℝ)) (d : ℕ) :
    PiLp (ENNReal.ofReal q) (fun _ : ι ↦ ℝ) :=
  (d : ℝ)⁻¹ • ∑ s : Fin d, t (greedyPiLpIndex t z d s)

/-- Defining formula for `PiLp.greedyPiLpAvg`. -/
theorem greedyPiLpAvg_def
    (t : Fin m → PiLp (ENNReal.ofReal q) (fun _ : ι ↦ ℝ))
    (z : PiLp (ENNReal.ofReal q) (fun _ : ι ↦ ℝ)) (d : ℕ) :
    greedyPiLpAvg t z d = (d : ℝ)⁻¹ • ∑ s : Fin d, t (greedyPiLpIndex t z d s) := by
  rfl

private lemma greedyPiLpState_norm_sq_le
    {t : Fin m → PiLp (ENNReal.ofReal q) (fun _ : ι ↦ ℝ)}
    {z : PiLp (ENNReal.ofReal q) (fun _ : ι ↦ ℝ)}
    {w : Fin m → ℝ} (hw₀ : ∀ k, 0 ≤ w k) (hw₁ : ∑ k : Fin m, w k = 1)
    (hz : z = ∑ k : Fin m, w k • t k) (hq : 2 ≤ q) (s : ℕ) :
    ‖greedyPiLpState t z s‖ ^ 2 ≤ (s : ℝ) * (q - 1) * ∑ k : Fin m, w k * ‖t k - z‖ ^ 2 := by
  have : Fact (1 ≤ ENNReal.ofReal q) := ⟨ENNReal.one_le_ofReal.2 (by linarith)⟩
  induction s with
  | zero => simp [greedyPiLpState]
  | succ s ih =>
    let u := greedyPiLpState t z s
    let k₀ := greedyPiLpNext t z u
    have hstep : ‖greedyPiLpState t z (s + 1)‖ ^ 2 ≤
        ‖u‖ ^ 2 + PiLp.sqNormGrad u (t k₀ - z) + (q - 1) * ‖t k₀ - z‖ ^ 2 :=
      PiLp.norm_add_sq_le_sqNormGrad hq u (t k₀ - z)
    have hmin_le : ∀ k : Fin m,
        w k * (PiLp.sqNormGrad u (t k₀ - z) + (q - 1) * ‖t k₀ - z‖ ^ 2) ≤
          w k * (PiLp.sqNormGrad u (t k - z) + (q - 1) * ‖t k - z‖ ^ 2) := fun k ↦
      mul_le_mul_of_nonneg_left (greedyPiLpNext_spec t z u k) (hw₀ k)
    have hsum_min :
        PiLp.sqNormGrad u (t k₀ - z) + (q - 1) * ‖t k₀ - z‖ ^ 2 ≤
          ∑ k : Fin m, w k * (PiLp.sqNormGrad u (t k - z) + (q - 1) * ‖t k - z‖ ^ 2) := by
      have hlhs :
          ∑ k : Fin m, w k * (PiLp.sqNormGrad u (t k₀ - z) + (q - 1) * ‖t k₀ - z‖ ^ 2) =
            PiLp.sqNormGrad u (t k₀ - z) + (q - 1) * ‖t k₀ - z‖ ^ 2 := by
        rw [← Finset.sum_mul, hw₁, one_mul]
      exact hlhs ▸ Finset.sum_le_sum fun k _ ↦ hmin_le k
    have hgrad_zero : ∑ k : Fin m, w k * PiLp.sqNormGrad u (t k - z) = 0 := by
      have hlin :
          ∑ k : Fin m, w k * PiLp.sqNormGrad u (t k - z) =
            PiLp.sqNormGrad u (∑ k : Fin m, w k • (t k - z)) := by
        rw [PiLp.sqNormGrad_sum_right]
        exact Finset.sum_congr rfl fun k _ ↦ (PiLp.sqNormGrad_smul_right u (w k) (t k - z)).symm
      have hcenter : ∑ k : Fin m, w k • (t k - z) = 0 := by
        simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hw₁, one_smul, ← hz,
          sub_self]
      rw [hlin, hcenter, PiLp.sqNormGrad_zero_right]
    have hrhs :
        ∑ k : Fin m, w k * (PiLp.sqNormGrad u (t k - z) + (q - 1) * ‖t k - z‖ ^ 2) =
          (q - 1) * ∑ k : Fin m, w k * ‖t k - z‖ ^ 2 := by
      calc ∑ k : Fin m, w k * (PiLp.sqNormGrad u (t k - z) + (q - 1) * ‖t k - z‖ ^ 2)
          = (∑ k : Fin m, w k * PiLp.sqNormGrad u (t k - z)) +
              (q - 1) * ∑ k : Fin m, w k * ‖t k - z‖ ^ 2 := by
            rw [Finset.mul_sum, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun k _ ↦ by ring
        _ = (q - 1) * ∑ k : Fin m, w k * ‖t k - z‖ ^ 2 := by rw [hgrad_zero, zero_add]
    rw [hrhs] at hsum_min
    have hnext : ‖greedyPiLpState t z (s + 1)‖ ^ 2 ≤
        ‖u‖ ^ 2 + (q - 1) * ∑ k : Fin m, w k * ‖t k - z‖ ^ 2 := by
      linarith
    push_cast
    linarith

/-- **Variance/convexity rate for deterministic greedy Maurey approximation in `ℓ_q`** (`2 ≤ q`):
for any convex combination `z = ∑ k, w k • t k` (`w ≥ 0`, `∑ w = 1`) and `0 < d`,
`‖greedyPiLpAvg t z d - z‖ ^ 2 ≤ ((q - 1) / d) * ∑ k, w k * ‖t k - z‖ ^ 2`. -/
theorem greedyPiLpAvg_sub_norm_sq_le
    {t : Fin m → PiLp (ENNReal.ofReal q) (fun _ : ι ↦ ℝ)}
    {z : PiLp (ENNReal.ofReal q) (fun _ : ι ↦ ℝ)}
    {w : Fin m → ℝ} (hw₀ : ∀ k, 0 ≤ w k) (hw₁ : ∑ k : Fin m, w k = 1)
    (hz : z = ∑ k : Fin m, w k • t k) (hq : 2 ≤ q) {d : ℕ} (hd : 0 < d) :
    ‖greedyPiLpAvg t z d - z‖ ^ 2 ≤ ((q - 1) / d) * ∑ k : Fin m, w k * ‖t k - z‖ ^ 2 := by
  have : Fact (1 ≤ ENNReal.ofReal q) := ⟨ENNReal.one_le_ofReal.2 (by linarith)⟩
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.2 hd
  have hsum_eq :
      ∑ s : Fin d, t (greedyPiLpIndex t z d s) = ∑ r ∈ Finset.range d, t (greedyPiLpSeq t z r) := by
    simp only [greedyPiLpIndex_apply]
    exact Fin.sum_univ_eq_sum_range (fun r ↦ t (greedyPiLpSeq t z r)) d
  have hdiff : greedyPiLpAvg t z d - z = (d : ℝ)⁻¹ • greedyPiLpState t z d := by
    rw [greedyPiLpAvg_def, hsum_eq, greedyPiLpState_eq_sum_sub, smul_sub, smul_smul,
      inv_mul_cancel₀ hd_pos.ne', one_smul]
  rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hd_pos), mul_pow]
  have hbd := greedyPiLpState_norm_sq_le hw₀ hw₁ hz hq d
  calc ((d : ℝ)⁻¹) ^ 2 * ‖greedyPiLpState t z d‖ ^ 2
      = ((d : ℝ) ^ 2)⁻¹ * ‖greedyPiLpState t z d‖ ^ 2 := by rw [inv_pow]
    _ ≤ ((d : ℝ) ^ 2)⁻¹ * ((d : ℝ) * (q - 1) * ∑ k : Fin m, w k * ‖t k - z‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hbd (by positivity)
    _ = ((q - 1) / d) * ∑ k : Fin m, w k * ‖t k - z‖ ^ 2 := by
        field_simp [hd_pos.ne']

/-- **Radius-bounded deterministic greedy Maurey rate in `ℓ_q`** (`2 ≤ q`): if `z = ∑ k, w k • t k`
with `w ≥ 0`, `∑ w = 1`, `∀ k, ‖t k‖ ≤ R`, and `0 < d`, then
`‖greedyPiLpAvg t z d - z‖ ≤ 2 * R * √((q - 1) / d)`. -/
theorem norm_greedyPiLpAvg_sub_le_of_norm_le
    {t : Fin m → PiLp (ENNReal.ofReal q) (fun _ : ι ↦ ℝ)}
    {z : PiLp (ENNReal.ofReal q) (fun _ : ι ↦ ℝ)}
    {w : Fin m → ℝ} (hw₀ : ∀ k, 0 ≤ w k) (hw₁ : ∑ k : Fin m, w k = 1)
    (hz : z = ∑ k : Fin m, w k • t k) {R : ℝ} (ht : ∀ k, ‖t k‖ ≤ R)
    (hq : 2 ≤ q) {d : ℕ} (hd : 0 < d) :
    ‖greedyPiLpAvg t z d - z‖ ≤ 2 * R * √((q - 1) / d) := by
  have : Fact (1 ≤ ENNReal.ofReal q) := ⟨ENNReal.one_le_ofReal.2 (by linarith)⟩
  have hR : 0 ≤ R := (norm_nonneg (t 0)).trans (ht 0)
  have hz_norm : ‖z‖ ≤ R := by
    rw [hz]
    calc ‖∑ k : Fin m, w k • t k‖
        ≤ ∑ k : Fin m, ‖w k • t k‖ := norm_sum_le _ _
      _ = ∑ k : Fin m, w k * ‖t k‖ := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hw₀ k)]
      _ ≤ ∑ k : Fin m, w k * R :=
          Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (ht k) (hw₀ k)
      _ = R := by rw [← Finset.sum_mul, hw₁, one_mul]
  have hdiff_le : ∀ k : Fin m, ‖t k - z‖ ^ 2 ≤ 4 * R ^ 2 := fun k ↦ by
    have h1 : ‖t k - z‖ ≤ 2 * R := (norm_sub_le _ _).trans (by linarith [ht k, hz_norm])
    have h2 : ‖t k - z‖ ^ 2 ≤ (2 * R) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h1 2
    linarith
  have hvar : ∑ k : Fin m, w k * ‖t k - z‖ ^ 2 ≤ 4 * R ^ 2 := by
    calc ∑ k : Fin m, w k * ‖t k - z‖ ^ 2
        ≤ ∑ k : Fin m, w k * (4 * R ^ 2) :=
          Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hdiff_le k) (hw₀ k)
      _ = 4 * R ^ 2 := by rw [← Finset.sum_mul, hw₁, one_mul]
  have hq1_nn : 0 ≤ (q - 1) / (d : ℝ) := by
    have : 0 ≤ q - 1 := by linarith
    positivity
  have hsq : ‖greedyPiLpAvg t z d - z‖ ^ 2 ≤ (2 * R * √((q - 1) / d)) ^ 2 := by
    calc ‖greedyPiLpAvg t z d - z‖ ^ 2
        ≤ ((q - 1) / d) * ∑ k : Fin m, w k * ‖t k - z‖ ^ 2 :=
          greedyPiLpAvg_sub_norm_sq_le hw₀ hw₁ hz hq hd
      _ ≤ ((q - 1) / d) * (4 * R ^ 2) :=
          mul_le_mul_of_nonneg_left hvar hq1_nn
      _ = (2 * R) ^ 2 * (√((q - 1) / d)) ^ 2 := by
          rw [Real.sq_sqrt hq1_nn]; ring
      _ = (2 * R * √((q - 1) / d)) ^ 2 := by ring
  have hsqrt := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (by positivity)] at hsqrt

end GreedyPiLp

section GreedyTop

variable {N m : ℕ} [NeZero m]

private def toPiLp (q : ℝ) (u : PiLp ∞ (fun _ : Fin N ↦ ℝ)) :
    PiLp (ENNReal.ofReal q) (fun _ : Fin N ↦ ℝ) :=
  WithLp.toLp (ENNReal.ofReal q) (WithLp.ofLp u)

/-- `d`-step deterministic greedy Maurey index tuple in `PiLp ∞ (fun _ : Fin N ↦ ℝ)`, computed
by transferring to `PiLp (ENNReal.ofReal (max 2 (Real.log N))) (fun _ : Fin N ↦ ℝ)`. -/
noncomputable def greedyTopIndices
    (t : Fin m → PiLp ∞ (fun _ : Fin N ↦ ℝ))
    (z : PiLp ∞ (fun _ : Fin N ↦ ℝ)) (d : ℕ) : Fin d → Fin m :=
  greedyPiLpIndex (fun k ↦ toPiLp (max 2 (Real.log N)) (t k))
    (toPiLp (max 2 (Real.log N)) z) d

/-- Defining formula for `PiLp.greedyTopIndices`. -/
theorem greedyTopIndices_def
    (t : Fin m → PiLp ∞ (fun _ : Fin N ↦ ℝ))
    (z : PiLp ∞ (fun _ : Fin N ↦ ℝ)) (d : ℕ) :
    greedyTopIndices t z d =
      greedyPiLpIndex
        (fun k ↦ WithLp.toLp (ENNReal.ofReal (max 2 (Real.log N))) (WithLp.ofLp (t k)))
        (WithLp.toLp (ENNReal.ofReal (max 2 (Real.log N))) (WithLp.ofLp z)) d := by
  rfl

/-- `d`-step deterministic greedy Maurey empirical average in `PiLp ∞ (fun _ : Fin N ↦ ℝ)`. -/
noncomputable def greedyTopAvg
    (t : Fin m → PiLp ∞ (fun _ : Fin N ↦ ℝ))
    (z : PiLp ∞ (fun _ : Fin N ↦ ℝ)) (d : ℕ) : PiLp ∞ (fun _ : Fin N ↦ ℝ) :=
  (d : ℝ)⁻¹ • ∑ s : Fin d, t (greedyTopIndices t z d s)

/-- Defining formula for `PiLp.greedyTopAvg`. -/
theorem greedyTopAvg_def
    (t : Fin m → PiLp ∞ (fun _ : Fin N ↦ ℝ))
    (z : PiLp ∞ (fun _ : Fin N ↦ ℝ)) (d : ℕ) :
    greedyTopAvg t z d = (d : ℝ)⁻¹ • ∑ s : Fin d, t (greedyTopIndices t z d s) := by
  rfl

private lemma two_lt_log_of_eight_le {N : ℕ} (hN : 8 ≤ N) : 2 < Real.log N := by
  have hexp : Real.exp 2 < (8 : ℝ) := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    have hlt := Real.exp_one_lt_d9
    nlinarith [Real.exp_pos 1]
  have h8 : (8 : ℝ) ≤ N := by exact_mod_cast hN
  rw [Real.lt_log_iff_exp_lt (by linarith)]
  exact hexp.trans_le h8

private lemma log_lt_two_of_pos_of_lt_eight {N : ℕ} (hN0 : 0 < N) (hN : N < 8) :
    Real.log N < 2 := by
  have hN7 : (N : ℝ) ≤ 7 := by exact_mod_cast Nat.le_pred_of_lt hN
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.2 hN0
  have hexp : (7 : ℝ) < Real.exp 2 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    have hgt := Real.exp_one_gt_d9
    nlinarith
  rw [Real.log_lt_iff_lt_exp hN_pos]
  exact hN7.trans_lt hexp

private lemma norm_greedyTopAvg_sub_transfer
    {t : Fin m → PiLp ∞ (fun _ : Fin N ↦ ℝ)}
    {z : PiLp ∞ (fun _ : Fin N ↦ ℝ)}
    {w : Fin m → ℝ} (hw₀ : ∀ k, 0 ≤ w k) (hw₁ : ∑ k : Fin m, w k = 1)
    (hz : z = ∑ k : Fin m, w k • t k) {R : ℝ} (ht : ∀ k, ‖t k‖ ≤ R)
    {d : ℕ} (hd : 0 < d) (hN0 : 0 < N) :
    let q : ℝ := max 2 (Real.log N)
    ‖greedyTopAvg t z d - z‖ ≤ 2 * ((N : ℝ) ^ (1 / q) * R) * √((q - 1) / d) := by
  let q : ℝ := max 2 (Real.log N)
  have hq : 2 ≤ q := le_max_left 2 (Real.log N)
  have hq0 : 0 < q := by linarith
  have : Fact (1 ≤ ENNReal.ofReal q) := ⟨ENNReal.one_le_ofReal.2 (by linarith)⟩
  have : Nonempty (Fin N) := Fin.pos_iff_nonempty.1 hN0
  let e : PiLp ∞ (fun _ : Fin N ↦ ℝ) ≃L[ℝ] PiLp (ENNReal.ofReal q) (fun _ : Fin N ↦ ℝ) :=
    PiLp.idCLE ℝ (Fin N) ∞ (ENNReal.ofReal q)
  have he_apply : ∀ u : PiLp ∞ (fun _ : Fin N ↦ ℝ), e u = toPiLp q u := fun u ↦ by
    ext i
    simp [e, toPiLp]
  have hq_lt_top : ENNReal.ofReal q < ∞ := ENNReal.ofReal_lt_top
  have he_norm : ‖(e : PiLp ∞ (fun _ : Fin N ↦ ℝ) →L[ℝ]
      PiLp (ENNReal.ofReal q) (fun _ : Fin N ↦ ℝ))‖ = (N : ℝ) ^ (1 / q) := by
    dsimp only [e]
    rw [PiLp.coe_idCLE, PiLp.norm_idCLM_of_lt hq_lt_top, Fintype.card_fin, ENNReal.inv_top,
      ENNReal.toReal_zero, sub_zero, ENNReal.toReal_inv, ENNReal.toReal_ofReal hq0.le, one_div]
  have he_symm_norm : ‖(e.symm : PiLp (ENNReal.ofReal q) (fun _ : Fin N ↦ ℝ) →L[ℝ]
      PiLp ∞ (fun _ : Fin N ↦ ℝ))‖ = 1 := by
    dsimp only [e]
    rw [PiLp.idCLE_symm, PiLp.coe_idCLE]
    exact PiLp.norm_idCLM_of_le le_top
  have h_idx : greedyTopIndices t z d = greedyPiLpIndex (fun k ↦ e (t k)) (e z) d := by
    have hfun : (fun k ↦ toPiLp q (t k)) = fun k ↦ e (t k) := funext fun k ↦ (he_apply (t k)).symm
    have hz_eq : toPiLp q z = e z := (he_apply z).symm
    rw [greedyTopIndices, hfun, hz_eq]
  have h_e_avg : e (greedyTopAvg t z d) = greedyPiLpAvg (fun k ↦ e (t k)) (e z) d := by
    rw [greedyTopAvg_def, map_smul, map_sum, greedyPiLpAvg_def, h_idx]
  have h_diff_norm : ‖greedyTopAvg t z d - z‖ ≤
      ‖greedyPiLpAvg (fun k ↦ e (t k)) (e z) d - e z‖ := by
    have heq : greedyTopAvg t z d - z =
        e.symm (greedyPiLpAvg (fun k ↦ e (t k)) (e z) d - e z) := by
      rw [← h_e_avg, ← map_sub, e.symm_apply_apply]
    rw [heq]
    calc ‖e.symm (greedyPiLpAvg (fun k ↦ e (t k)) (e z) d - e z)‖
        ≤ ‖(e.symm : PiLp (ENNReal.ofReal q) (fun _ : Fin N ↦ ℝ) →L[ℝ]
            PiLp ∞ (fun _ : Fin N ↦ ℝ))‖ *
            ‖greedyPiLpAvg (fun k ↦ e (t k)) (e z) d - e z‖ :=
          ContinuousLinearMap.le_opNorm
            (e.symm : PiLp (ENNReal.ofReal q) (fun _ : Fin N ↦ ℝ) →L[ℝ]
              PiLp ∞ (fun _ : Fin N ↦ ℝ)) _
      _ = ‖greedyPiLpAvg (fun k ↦ e (t k)) (e z) d - e z‖ := by rw [he_symm_norm, one_mul]
  have hez : e z = ∑ k : Fin m, w k • e (t k) := by
    rw [hz, map_sum]
    exact Finset.sum_congr rfl fun k _ ↦ map_smul e (w k) (t k)
  have het : ∀ k : Fin m, ‖e (t k)‖ ≤ (N : ℝ) ^ (1 / q) * R := fun k ↦ by
    calc ‖e (t k)‖
        ≤ ‖(e : PiLp ∞ (fun _ : Fin N ↦ ℝ) →L[ℝ]
            PiLp (ENNReal.ofReal q) (fun _ : Fin N ↦ ℝ))‖ * ‖t k‖ :=
          ContinuousLinearMap.le_opNorm
            (e : PiLp ∞ (fun _ : Fin N ↦ ℝ) →L[ℝ]
              PiLp (ENNReal.ofReal q) (fun _ : Fin N ↦ ℝ)) _
      _ = (N : ℝ) ^ (1 / q) * ‖t k‖ := by rw [he_norm]
      _ ≤ (N : ℝ) ^ (1 / q) * R :=
          mul_le_mul_of_nonneg_left (ht k) (Real.rpow_nonneg (Nat.cast_nonneg N) _)
  exact h_diff_norm.trans (norm_greedyPiLpAvg_sub_le_of_norm_le hw₀ hw₁ hez het hq hd)

/-- **Greedy Maurey `ℓ_∞^N` approximation rate for `N < 8`**:
when `N < 8`, `z = ∑ k, w k • t k` (`w ≥ 0`, `∑ w = 1`), `∀ k, ‖t k‖ ≤ R`, and `0 < d`,
`‖greedyTopAvg t z d - z‖ ≤ 2 * R * √((N : ℝ) / d)`. -/
theorem norm_greedyTopAvg_sub_le_of_lt
    {t : Fin m → PiLp ∞ (fun _ : Fin N ↦ ℝ)}
    {z : PiLp ∞ (fun _ : Fin N ↦ ℝ)}
    {w : Fin m → ℝ} (hw₀ : ∀ k, 0 ≤ w k) (hw₁ : ∑ k : Fin m, w k = 1)
    (hz : z = ∑ k : Fin m, w k • t k) {R : ℝ} (ht : ∀ k, ‖t k‖ ≤ R)
    (hN : N < 8) {d : ℕ} (hd : 0 < d) :
    ‖greedyTopAvg t z d - z‖ ≤ 2 * R * √((N : ℝ) / d) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN0
  · have hzero : greedyTopAvg t z d - z = 0 := Subsingleton.elim _ _
    have hR : 0 ≤ R := (norm_nonneg (t 0)).trans (ht 0)
    simp [hzero]
  · have hlog : Real.log N < 2 := log_lt_two_of_pos_of_lt_eight hN0 hN
    have hq_eq : max 2 (Real.log N) = 2 := max_eq_left hlog.le
    have hbd := norm_greedyTopAvg_sub_transfer hw₀ hw₁ hz ht hd hN0
    dsimp only at hbd
    rw [hq_eq] at hbd
    have hrpow : (N : ℝ) ^ (1 / (2 : ℝ)) = √N := (Real.sqrt_eq_rpow (N : ℝ)).symm
    have hd_nn : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    rw [hrpow, show (2 : ℝ) - 1 = 1 by norm_num] at hbd
    calc ‖greedyTopAvg t z d - z‖
        ≤ 2 * (√N * R) * √(1 / (d : ℝ)) := hbd
      _ = 2 * R * (√N * √(1 / (d : ℝ))) := by ring
      _ = 2 * R * √((N : ℝ) / d) := by
          rw [← Real.sqrt_mul (Nat.cast_nonneg N), mul_one_div]

/-- **Greedy Maurey `ℓ_∞^N` approximation rate for `8 ≤ N`**:
when `8 ≤ N`, `z = ∑ k, w k • t k` (`w ≥ 0`, `∑ w = 1`), `∀ k, ‖t k‖ ≤ R`, and `0 < d`,
`‖greedyTopAvg t z d - z‖ ≤ 2 * R * Real.exp 1 * √((Real.log N - 1) / d)`. -/
theorem norm_greedyTopAvg_sub_le_of_le
    {t : Fin m → PiLp ∞ (fun _ : Fin N ↦ ℝ)}
    {z : PiLp ∞ (fun _ : Fin N ↦ ℝ)}
    {w : Fin m → ℝ} (hw₀ : ∀ k, 0 ≤ w k) (hw₁ : ∑ k : Fin m, w k = 1)
    (hz : z = ∑ k : Fin m, w k • t k) {R : ℝ} (ht : ∀ k, ‖t k‖ ≤ R)
    (hN : 8 ≤ N) {d : ℕ} (hd : 0 < d) :
    ‖greedyTopAvg t z d - z‖ ≤ 2 * R * Real.exp 1 * √((Real.log N - 1) / d) := by
  have hN0 : 0 < N := by omega
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.2 hN0
  have hlog : 2 < Real.log N := two_lt_log_of_eight_le hN
  have hq_eq : max 2 (Real.log N) = Real.log N := max_eq_right hlog.le
  have hexp_eq : (N : ℝ) ^ (1 / Real.log N) = Real.exp 1 := by
    rw [Real.rpow_def_of_pos hN_pos, mul_one_div_cancel (by linarith)]
  have hbd := norm_greedyTopAvg_sub_transfer hw₀ hw₁ hz ht hd hN0
  dsimp only at hbd
  rw [hq_eq, hexp_eq] at hbd
  linarith

/-- **Unified deterministic greedy Maurey `ℓ_∞^N` approximation rate**:
for `z = ∑ k, w k • t k` (`w ≥ 0`, `∑ w = 1`), `∀ k, ‖t k‖ ≤ R`, and `0 < d`,
`‖greedyTopAvg t z d - z‖ ≤ 2 * R * √(N / d)` when `N < 8` and
`‖greedyTopAvg t z d - z‖ ≤ 2 * R * exp 1 * √((log N - 1) / d)` when `8 ≤ N`. -/
theorem norm_greedyTopAvg_sub_le
    {t : Fin m → PiLp ∞ (fun _ : Fin N ↦ ℝ)}
    {z : PiLp ∞ (fun _ : Fin N ↦ ℝ)}
    {w : Fin m → ℝ} (hw₀ : ∀ k, 0 ≤ w k) (hw₁ : ∑ k : Fin m, w k = 1)
    (hz : z = ∑ k : Fin m, w k • t k) {R : ℝ} (ht : ∀ k, ‖t k‖ ≤ R)
    {d : ℕ} (hd : 0 < d) :
    ‖greedyTopAvg t z d - z‖ ≤
      if N < 8 then 2 * R * √((N : ℝ) / d)
      else 2 * R * Real.exp 1 * √((Real.log N - 1) / d) := by
  split_ifs with hN
  · exact norm_greedyTopAvg_sub_le_of_lt hw₀ hw₁ hz ht hN hd
  · exact norm_greedyTopAvg_sub_le_of_le hw₀ hw₁ hz ht (Nat.le_of_not_lt hN) hd

/-- **Strict `N = n.choose 2` greedy Maurey `ℓ_∞^N` approximation rate**: for `2 ≤ n`,
`N = n.choose 2`, `0 < R`, `0 < d`, `z = ∑ k, w k • t k` (`w ≥ 0`, `∑ w = 1`), and `∀ k, ‖t k‖ ≤ R`,
`‖greedyTopAvg t z d - z‖ < 2 * R * √(2 * Real.exp 1 ^ 2 * Real.log n) / √d`. -/
theorem norm_greedyTopAvg_sub_choose_two_lt
    {n : ℕ} (hn : 2 ≤ n)
    {t : Fin m → PiLp ∞ (fun _ : Fin (n.choose 2) ↦ ℝ)}
    {z : PiLp ∞ (fun _ : Fin (n.choose 2) ↦ ℝ)}
    {w : Fin m → ℝ} (hw₀ : ∀ k, 0 ≤ w k) (hw₁ : ∑ k : Fin m, w k = 1)
    (hz : z = ∑ k : Fin m, w k • t k) {R : ℝ} (hR : 0 < R) (ht : ∀ k, ‖t k‖ ≤ R)
    {d : ℕ} (hd : 0 < d) :
    ‖greedyTopAvg t z d - z‖ < 2 * R * √(2 * Real.exp 1 ^ 2 * Real.log n) / √d := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.2 hd
  have hsqrt_d : 0 < √d := Real.sqrt_pos.2 hd_pos
  have hn_ge2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog2 : 0.69 < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have hlog_n : 0.69 < Real.log n := hlog2.trans_le (Real.log_le_log (by norm_num) hn_ge2)
  have hexp_gt : 2.7 < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have hexp_sq_gt : 7 < Real.exp 1 ^ 2 := by nlinarith
  by_cases hN : n.choose 2 < 8
  · have hle := norm_greedyTopAvg_sub_le_of_lt hw₀ hw₁ hz ht hN hd
    rw [Real.sqrt_div (Nat.cast_nonneg _)] at hle
    have hN_lt : (n.choose 2 : ℝ) < 8 := by exact_mod_cast hN
    have hrad : (n.choose 2 : ℝ) < 2 * Real.exp 1 ^ 2 * Real.log n := by nlinarith
    have hsqrt_lt : √(n.choose 2 : ℝ) < √(2 * Real.exp 1 ^ 2 * Real.log n) :=
      Real.sqrt_lt_sqrt (Nat.cast_nonneg _) hrad
    have hgoal : 2 * R * (√(n.choose 2 : ℝ) / √d) <
        2 * R * √(2 * Real.exp 1 ^ 2 * Real.log n) / √d := by
      rw [mul_div_assoc']
      exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hsqrt_lt (by linarith)) hsqrt_d
    exact hle.trans_lt hgoal
  · have hN_ge8 : 8 ≤ n.choose 2 := Nat.le_of_not_lt hN
    have hle := norm_greedyTopAvg_sub_le_of_le hw₀ hw₁ hz ht hN_ge8 hd
    have hlogN : 2 < Real.log (n.choose 2 : ℝ) := two_lt_log_of_eight_le hN_ge8
    have hlogN_sub_pos : 0 < Real.log (n.choose 2 : ℝ) - 1 := by linarith
    rw [Real.sqrt_div hlogN_sub_pos.le] at hle
    have hN_pos : 0 < n.choose 2 := by omega
    have hchoose_lt : (n.choose 2 : ℝ) < (n : ℝ) ^ 2 := by
      rw [Nat.choose_two_right]
      have hcast : ((n * (n - 1) / 2 : ℕ) : ℝ) ≤ (n * (n - 1) : ℕ) / 2 := by
        exact_mod_cast Nat.cast_div_le
      have hsub : ((n * (n - 1) : ℕ) : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
        rw [Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one]
      have hmul : (n : ℝ) * ((n : ℝ) - 1) < (n : ℝ) ^ 2 := by nlinarith
      linarith
    have hlog_lt : Real.log (n.choose 2 : ℝ) < 2 * Real.log n := by
      calc Real.log (n.choose 2 : ℝ)
          < Real.log ((n : ℝ) ^ 2) :=
            Real.log_lt_log (Nat.cast_pos.2 hN_pos) hchoose_lt
        _ = 2 * Real.log n := by rw [Real.log_pow]; norm_num
    have hrad : Real.exp 1 ^ 2 * (Real.log (n.choose 2 : ℝ) - 1) <
        2 * Real.exp 1 ^ 2 * Real.log n := by
      have hexp_sq_pos : 0 < Real.exp 1 ^ 2 := by positivity
      nlinarith
    have hsqrt_eq : Real.exp 1 * √(Real.log (n.choose 2 : ℝ) - 1) =
        √(Real.exp 1 ^ 2 * (Real.log (n.choose 2 : ℝ) - 1)) := by
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Real.exp_pos 1).le]
    have hsqrt_lt : Real.exp 1 * √(Real.log (n.choose 2 : ℝ) - 1) <
        √(2 * Real.exp 1 ^ 2 * Real.log n) := by
      rw [hsqrt_eq]
      exact Real.sqrt_lt_sqrt (mul_nonneg (sq_nonneg _) hlogN_sub_pos.le) hrad
    have hgoal :
        2 * R * Real.exp 1 * (√(Real.log (n.choose 2 : ℝ) - 1) / √d) <
          2 * R * √(2 * Real.exp 1 ^ 2 * Real.log n) / √d := by
      calc 2 * R * Real.exp 1 * (√(Real.log (n.choose 2 : ℝ) - 1) / √d)
          = 2 * R * (Real.exp 1 * √(Real.log (n.choose 2 : ℝ) - 1)) / √d := by ring
        _ < 2 * R * √(2 * Real.exp 1 ^ 2 * Real.log n) / √d :=
            div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hsqrt_lt (by linarith)) hsqrt_d
    exact hle.trans_lt hgoal

end GreedyTop

section Witnesses

/-- **Nontrivial witness for Ivanov's `2`-uniform smoothness inequality** in
`PiLp 3 (fun _ : Fin 2 ↦ ℝ)` (and `PiLp (ENNReal.ofReal 3) (fun _ : Fin 2 ↦ ℝ)`):
`u = ![1, 0]` and `v = ![1, 1]` are linearly independent, non-orthogonal (`∑ i, u i * v i = 1 ≠ 0`),
have nonzero directional gradient `PiLp.sqNormGrad u' v' = 2`, and satisfy
`‖u + v‖ ^ 2 ≤ ‖u‖ ^ 2 + PiLp.sqNormGrad u' v' + (3 - 1) * ‖v‖ ^ 2`. -/
theorem ivanov_smoothness_piLp_three_witness :
    Nontrivial (PiLp 3 (fun _ : Fin 2 ↦ ℝ)) ∧
    let u : PiLp 3 (fun _ : Fin 2 ↦ ℝ) := WithLp.toLp 3 ![1, 0]
    let v : PiLp 3 (fun _ : Fin 2 ↦ ℝ) := WithLp.toLp 3 ![1, 1]
    let u' : PiLp (ENNReal.ofReal 3) (fun _ : Fin 2 ↦ ℝ) := WithLp.toLp (ENNReal.ofReal 3) ![1, 0]
    let v' : PiLp (ENNReal.ofReal 3) (fun _ : Fin 2 ↦ ℝ) := WithLp.toLp (ENNReal.ofReal 3) ![1, 1]
    LinearIndependent ℝ ![u, v] ∧
      (∑ i : Fin 2, u i * v i ≠ 0) ∧
      PiLp.sqNormGrad u' v' = 2 ∧
      ‖u + v‖ ^ 2 ≤ ‖u‖ ^ 2 + PiLp.sqNormGrad u' v' + (3 - 1) * ‖v‖ ^ 2 := by
  refine ⟨inferInstance, ?_⟩
  dsimp only
  let u : PiLp 3 (fun _ : Fin 2 ↦ ℝ) := WithLp.toLp 3 ![1, 0]
  let v : PiLp 3 (fun _ : Fin 2 ↦ ℝ) := WithLp.toLp 3 ![1, 1]
  let u' : PiLp (ENNReal.ofReal 3) (fun _ : Fin 2 ↦ ℝ) := WithLp.toLp (ENNReal.ofReal 3) ![1, 0]
  let v' : PiLp (ENNReal.ofReal 3) (fun _ : Fin 2 ↦ ℝ) := WithLp.toLp (ENNReal.ofReal 3) ![1, 1]
  have hlin : LinearIndependent ℝ ![u, v] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have h0 := congrArg (fun x : PiLp 3 (fun _ : Fin 2 ↦ ℝ) ↦ x 0) hc
    have h1 := congrArg (fun x : PiLp 3 (fun _ : Fin 2 ↦ ℝ) ↦ x 1) hc
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply, u, v] at h0 h1
    norm_num at h0 h1
    fin_cases i <;> simp <;> linarith
  have hnonorth : ∑ i : Fin 2, u i * v i ≠ 0 := by
    simp [Fin.sum_univ_two, u, v]
  have hu_norm : ‖u'‖ = 1 := by
    rw [PiLp.norm_eq_sum (by simp)]
    simp [Fin.sum_univ_two, u']
  have hgrad : PiLp.sqNormGrad u' v' = 2 := by
    have hu'0 : u' ≠ 0 := by
      intro h
      have := congrArg (fun x : PiLp (ENNReal.ofReal 3) (fun _ : Fin 2 ↦ ℝ) ↦ x 0) h
      simp [u'] at this
    classical
    rw [PiLp.sqNormGrad_def]
    split_ifs
    · contradiction
    rw [hu_norm, Real.one_rpow, Fin.sum_univ_two]
    simp [u', v']
  have hnorm_eq : ∀ x : Fin 2 → ℝ,
      ‖WithLp.toLp 3 x‖ = ‖WithLp.toLp (ENNReal.ofReal 3) x‖ := fun x ↦ by
    have hp : 0 < (3 : ℝ≥0∞).toReal := by simp
    have hq : 0 < (ENNReal.ofReal 3).toReal := by simp
    rw [PiLp.norm_eq_sum hp, PiLp.norm_eq_sum hq]
    simp
  have hineq := PiLp.norm_add_sq_le_sqNormGrad (q := 3) (by norm_num) u' v'
  have hu_eq : ‖u‖ = ‖u'‖ := hnorm_eq ![1, 0]
  have hv_eq : ‖v‖ = ‖v'‖ := hnorm_eq ![1, 1]
  have huv_eq : ‖u + v‖ = ‖u' + v'‖ := by
    change ‖WithLp.toLp 3 ![1, 0] + WithLp.toLp 3 ![1, 1]‖ =
      ‖WithLp.toLp (ENNReal.ofReal 3) ![1, 0] + WithLp.toLp (ENNReal.ofReal 3) ![1, 1]‖
    rw [← WithLp.toLp_add, ← WithLp.toLp_add]
    exact hnorm_eq (![1, 0] + ![1, 1])
  refine ⟨hlin, hnonorth, hgrad, ?_⟩
  rw [hu_eq, hv_eq, huv_eq]
  exact hineq

/-- **Nontrivial witness for deterministic greedy Maurey approximation** in
`PiLp ∞ (fun _ : Fin 3 ↦ ℝ)` (`3 = Nat.choose 3 2`):
taking the standard basis `t = ![e₀, e₁, e₂]` and interior convex combination
`z = (1 / 2) • e₀ + (1 / 3) • e₁ + (1 / 6) • e₂` at `d = 108` gives
`‖greedyTopAvg t z 108 - z‖ ≤ 1 / 3 < ‖z‖` and verifies the strict `Nat.choose 3 2` bound. -/
theorem greedyTopAvg_fin_three_witness :
    Nontrivial (PiLp ∞ (fun _ : Fin 3 ↦ ℝ)) ∧
    let t : Fin 3 → PiLp ∞ (fun _ : Fin 3 ↦ ℝ) :=
      ![WithLp.toLp ∞ ![1, 0, 0], WithLp.toLp ∞ ![0, 1, 0], WithLp.toLp ∞ ![0, 0, 1]]
    let w : Fin 3 → ℝ := ![1 / 2, 1 / 3, 1 / 6]
    let z : PiLp ∞ (fun _ : Fin 3 ↦ ℝ) := WithLp.toLp ∞ ![1 / 2, 1 / 3, 1 / 6]
    (∀ k, 0 ≤ w k) ∧ ∑ k : Fin 3, w k = 1 ∧ z = ∑ k : Fin 3, w k • t k ∧
      (∀ k, ‖t k‖ ≤ 1) ∧ z ≠ 0 ∧
      ‖greedyTopAvg t z 108 - z‖ ≤ 1 / 3 ∧
      ‖greedyTopAvg t z 108 - z‖ < ‖z‖ ∧
      ‖greedyTopAvg t z 108 - z‖ < 2 * 1 * √(2 * Real.exp 1 ^ 2 * Real.log 3) / √108 := by
  refine ⟨inferInstance, ?_⟩
  intro t w z
  have hw₀ : ∀ k : Fin 3, 0 ≤ w k := fun k ↦ by fin_cases k <;> norm_num [w]
  have hw₁ : ∑ k : Fin 3, w k = 1 := by
    simp only [Fin.sum_univ_three, w]
    norm_num
  have hz : z = ∑ k : Fin 3, w k • t k := by
    ext i
    simp only [Fin.sum_univ_three, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, z, w, t]
    fin_cases i <;> norm_num
  have ht : ∀ k : Fin 3, ‖t k‖ ≤ 1 := fun k ↦ by
    rw [PiLp.norm_eq_ciSup]
    refine ciSup_le fun i ↦ ?_
    fin_cases k <;> fin_cases i <;> norm_num [t]
  have hz_norm : ‖z‖ = 1 / 2 := by
    rw [PiLp.norm_eq_ciSup]
    refine le_antisymm (ciSup_le fun i ↦ ?_) ?_
    · fin_cases i <;> norm_num [z]
    · exact le_ciSup_of_le (Finite.bddAbove_range _) 0 (by norm_num [z])
  have hz_ne : z ≠ 0 := by
    intro h
    rw [h, norm_zero] at hz_norm
    norm_num at hz_norm
  have hbd := norm_greedyTopAvg_sub_le_of_lt hw₀ hw₁ hz ht (by norm_num) (by norm_num : 0 < 108)
  have h13 : ‖greedyTopAvg t z 108 - z‖ ≤ 1 / 3 := by
    refine hbd.trans_eq ?_
    rw [show ((3 : ℕ) : ℝ) / ((108 : ℕ) : ℝ) = (1 / 6) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  have hlt_z : ‖greedyTopAvg t z 108 - z‖ < ‖z‖ := by
    rw [hz_norm]
    linarith
  have hcast : ∀ {N : ℕ} (hN : N = Nat.choose 3 2)
      (t' : Fin 3 → PiLp ∞ (fun _ : Fin N ↦ ℝ)) (z' : PiLp ∞ (fun _ : Fin N ↦ ℝ)),
      z' = ∑ k, w k • t' k → (∀ k, ‖t' k‖ ≤ 1) →
      ‖greedyTopAvg t' z' 108 - z'‖ < 2 * 1 * √(2 * Real.exp 1 ^ 2 * Real.log 3) / √108 := by
    intro N hN
    subst hN
    intro t' z' hz' ht'
    simpa using norm_greedyTopAvg_sub_choose_two_lt (n := 3) (by norm_num) hw₀ hw₁ hz'
      (by norm_num) ht' (by norm_num : 0 < 108)
  have hchoose := hcast (N := 3) (by decide) t z hz ht
  refine ⟨hw₀, hw₁, hz, ht, hz_ne, h13, hlt_z, hchoose⟩

end Witnesses

end PiLp
