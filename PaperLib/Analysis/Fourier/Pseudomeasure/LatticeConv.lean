/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Fourier.Pseudomeasure.Defs

import Mathlib.MeasureTheory.Function.Holder
import TauCeti.Algebra.Module.ZLattice.Summable
import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreserving.Equiv
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

/-!
# Three-Dimensional Lattice Convolution Decay and Bilinear Pseudomeasure Products

This module establishes the three-dimensional $\ell^\infty$-shell dyadic bounds and discrete
lattice convolution decay $\sum_{j \in \mathbb{Z}^3 \setminus \{0, k\}} |j|^{-2} |k - j|^{-2}
\le c |k|^{-1}$ on `Fin 3 → ℤ`, embeds $PM^2(\mathbb{T}^3)$ into $L^2(\mathbb{T}^3)$ via the
Plancherel--Riesz--Fischer Hilbert basis on `TwoPiTorus d`, proves the $L^1(\mathbb{T}^d)$
product discrete Fourier convolution formula, and constructs the zero-mean product and
divergence-free convective Leray bilinear operators on $PM^2_0(\mathbb{T}^3; \mathbb{C}^3)$.

## Main declarations

* `Fourier.intCubeThree`, `Fourier.intShellThree`, `Fourier.intBallThree`: cubic $\ell^\infty$
  boxes, $\ell^\infty$ shells, and punctured balls in `Fin 3 → ℤ`, with shell cardinalities,
  prefix $|j|^{-2}$ bounds, and $|j|^{-4}$ tail bounds.
* `Fourier.summable_inv_norm_intVec_sq_mul_sub_sq`,
  `Fourier.summable_ite_inv_norm_intVec_sq_mul_sub_sq`,
  `Fourier.tsum_subtype_eq_tsum_ite_inv_norm_intVec_sq`, `Fourier.latticeConvThreeConst`,
  `Fourier.tsum_inv_norm_intVec_sq_mul_sub_sq_le`,
  `Fourier.exists_tsum_inv_norm_intVec_sq_mul_sub_sq_le`: three-dimensional discrete convolution
  summability and $O(|k|^{-1})$ decay on $\mathbb{Z}^3 \setminus \{0, k\}$.
* `Fourier.twoPiFourierBasis`, `Fourier.summable_norm_fourierCoeff_sq_of_memPseudomeasure`,
  `Fourier.Pseudomeasure.toL2`, `Fourier.ZeroMeanPM.toL2`: Fourier `HilbertBasis` on
  `Lp ℂ 2 (twoPiHaarMeasure d)`, $\ell^2(\mathbb{Z}^3)$ summability of $PM^a(\mathbb{T}^3; E)$ for
  $a > 3/2$, $L^2(\mathbb{T}^3)$ realization of `Pseudomeasure 3 ℂ 2` and `ZeroMeanPM 3 ℂ 2`, and
  $L^1$ product discrete convolution.
* `Fourier.zeroMeanPMCoord`, `Fourier.pmTwoProductDist`, `Fourier.pmTwoProductZeroMean`,
  `Fourier.periodicVecOfCoords`, `Fourier.pmTwoTensorDiv`, `Fourier.pmTwoConvectiveLeray`:
  coordinate projections, bilinear $PM^2_0 \times PM^2_0$ product distributions, and the
  convective Leray operator $\mathbb{P}\,\mathrm{div}(F \otimes G)$ with Fourier symbol, reality
  preservation, divergence-freeness, and Euclidean mode bounds.

## References

* David M. Ambrose, Milton C. Lopes Filho, Helena J. Nussenzveig Lopes, *Improved regularity and
  analyticity of Cannone-Karch solutions of the three-dimensional Navier-Stokes equations on the
  torus*, arXiv:2402.01038 (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set Topology
open scoped ComplexConjugate ENNReal InnerProductSpace NNReal Real

namespace Fourier

private def subtypeSetEquiv {α : Type*} (p : α → Prop) : {x : α // p x} ≃ ↑{x : α | p x} :=
  ⟨fun x ↦ ⟨x.val, x.property⟩, fun x ↦ ⟨x.val, x.property⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

private theorem summable_subtype_iff_ite {α β : Type*} [AddCommMonoid β] [TopologicalSpace β]
    (p : α → Prop) [DecidablePred p] (f : α → β) :
    (Summable fun x : {x : α // p x} ↦ f x.val) ↔ Summable fun x : α ↦ if p x then f x else 0 :=
  ((subtypeSetEquiv p).summable_iff (f := fun y : ↑{x | p x} ↦ f y.val)).symm.trans <|
    summable_subtype_iff_indicator.trans <|
      summable_congr fun x ↦ by by_cases hx : p x <;> simp [hx]

private theorem tsum_subtype_eq_tsum_ite {α β : Type*} [AddCommMonoid β] [TopologicalSpace β]
    (p : α → Prop) [DecidablePred p] (f : α → β) :
    (∑' x : {x : α // p x}, f x.val) = ∑' x : α, if p x then f x else 0 :=
  (((subtypeSetEquiv p).tsum_eq (fun y : ↑{x : α | p x} ↦ f y.val)).symm).trans <|
    (tsum_subtype {x : α | p x} f).trans <| tsum_congr fun x ↦ by by_cases hx : p x <;> simp [hx]

/-! ### 1. Three-Dimensional $\ell^\infty$-Shells, Prefix Balls, and Fourth-Power Tail Bounds -/

private def natSupThree (j : Fin 3 → ℤ) : ℕ := Finset.univ.sup fun i : Fin 3 ↦ (j i).natAbs

private theorem natAbs_cast_eq_norm (z : ℤ) : ((z.natAbs : ℕ) : ℝ) = ‖z‖ := by
  rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs, Int.norm_eq_abs]

private theorem cast_natSupThree_eq_norm (j : Fin 3 → ℤ) : (natSupThree j : ℝ) = ‖j‖ := by
  apply le_antisymm
  · obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      fun i : Fin 3 ↦ (j i).natAbs
    exact ((congrArg (Nat.cast (R := ℝ)) hi).trans (natAbs_cast_eq_norm (j i))).trans_le
      (norm_le_pi_norm j i)
  · refine (pi_norm_le_iff_of_nonneg (Nat.cast_nonneg _)).2 fun i ↦ ?_
    have hle := Finset.le_sup (f := fun r : Fin 3 ↦ (j r).natAbs) (Finset.mem_univ i)
    exact (natAbs_cast_eq_norm (j i)).symm.trans_le (by exact_mod_cast hle)

private theorem natSupThree_eq_zero_iff {j : Fin 3 → ℤ} : natSupThree j = 0 ↔ j = 0 := by
  rw [← Nat.cast_eq_zero (R := ℝ), cast_natSupThree_eq_norm, norm_eq_zero]

/-- Closed cubic $\ell^\infty$-box $\{-n, \dots, n\}^3 \subset \mathbb{Z}^3$. -/
def intCubeThree (n : ℕ) : Finset (Fin 3 → ℤ) :=
  Fintype.piFinset fun _ : Fin 3 ↦ Finset.Icc (-(n : ℤ)) (n : ℤ)

theorem intCubeThree_def (n : ℕ) :
    intCubeThree n = Fintype.piFinset fun _ : Fin 3 ↦ Finset.Icc (-(n : ℤ)) (n : ℤ) := by rfl

@[simp, grind =] theorem mem_intCubeThree {n : ℕ} {j : Fin 3 → ℤ} :
    j ∈ intCubeThree n ↔ ‖j‖ ≤ (n : ℝ) := by
  rw [intCubeThree_def, Fintype.mem_piFinset, pi_norm_le_iff_of_nonneg (Nat.cast_nonneg n)]
  refine forall_congr' fun i ↦ ?_; rw [Finset.mem_Icc, Int.norm_eq_abs, abs_le]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩,
    fun ⟨h1, h2⟩ ↦ ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩⟩

private theorem mem_intCubeThree_iff_natSupThree {n : ℕ} {j : Fin 3 → ℤ} :
    j ∈ intCubeThree n ↔ natSupThree j ≤ n := by
  rw [mem_intCubeThree, ← cast_natSupThree_eq_norm, Nat.cast_le]

/-- Exact cardinality $(2n + 1)^3$ of `intCubeThree n`. -/
theorem card_intCubeThree (n : ℕ) : (intCubeThree n).card = (2 * n + 1) ^ 3 := by
  rw [intCubeThree_def, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, Int.card_Icc]; congr 1; omega

/-- Cubic $\ell^\infty$-shell $S_n = \{j \in \mathbb{Z}^3 : \|j\|_\infty = n\}$. -/
def intShellThree (n : ℕ) : Finset (Fin 3 → ℤ) :=
  if n = 0 then {0} else intCubeThree n \ intCubeThree (n - 1)

theorem intShellThree_def (n : ℕ) :
    intShellThree n = if n = 0 then {0} else intCubeThree n \ intCubeThree (n - 1) := by rfl

@[simp, grind =] theorem mem_intShellThree {n : ℕ} {j : Fin 3 → ℤ} :
    j ∈ intShellThree n ↔ ‖j‖ = (n : ℝ) := by
  rw [← cast_natSupThree_eq_norm, Nat.cast_inj, intShellThree_def]
  split_ifs with hn
  · subst hn; simp [natSupThree_eq_zero_iff]
  · rw [Finset.mem_sdiff, mem_intCubeThree_iff_natSupThree, mem_intCubeThree_iff_natSupThree]; omega

private theorem mem_intShellThree_iff_natSupThree {n : ℕ} {j : Fin 3 → ℤ} :
    j ∈ intShellThree n ↔ natSupThree j = n := by
  rw [mem_intShellThree, ← cast_natSupThree_eq_norm, Nat.cast_inj]

private theorem disjoint_intShellThree {m n : ℕ} (hmn : m ≠ n) :
    Disjoint (intShellThree m) (intShellThree n) :=
  Finset.disjoint_left.2 fun _ hm hn ↦
    hmn ((mem_intShellThree_iff_natSupThree.1 hm).symm.trans
      (mem_intShellThree_iff_natSupThree.1 hn))

/-- Exact cardinality $24 n^2 + 2$ of `intShellThree n` for $n \ge 1$. -/
theorem card_intShellThree {n : ℕ} (hn : 1 ≤ n) : (intShellThree n).card = 24 * n ^ 2 + 2 := by
  have hn0 : n ≠ 0 := by omega
  have hsub : intCubeThree (n - 1) ⊆ intCubeThree n := fun j hj ↦ by
    rw [mem_intCubeThree_iff_natSupThree] at hj ⊢; omega
  rw [intShellThree_def]; simp only [hn0, ↓reduceIte]
  rw [Finset.card_sdiff, Finset.inter_eq_left.2 hsub, card_intCubeThree, card_intCubeThree]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := Nat.exists_eq_add_of_le' hn
  rw [Nat.add_sub_cancel]; exact Nat.sub_eq_of_eq_add (by ring)

/-- Quadratic upper bound $|S_n| \le 26 n^2$ on `intShellThree n` for $n \ge 1$. -/
theorem card_intShellThree_le {n : ℕ} (hn : 1 ≤ n) :
    ((intShellThree n).card : ℝ) ≤ 26 * (n : ℝ) ^ 2 := by
  rw [card_intShellThree hn]; push_cast; nlinarith [show (1 : ℝ) ≤ n by exact_mod_cast hn]

/-- Euclidean norm sandwich $n \le |j| \le \sqrt{3}\,n$ on `intShellThree n`. -/
theorem norm_intVec_mem_intShellThree {n : ℕ} {j : Fin 3 → ℤ} (hj : j ∈ intShellThree n) :
    (n : ℝ) ≤ ‖intVec j‖ ∧ ‖intVec j‖ ≤ √3 * (n : ℝ) := by
  have hnorm : ‖j‖ = (n : ℝ) := mem_intShellThree.1 hj
  exact ⟨hnorm ▸ norm_pi_le_norm_intVec j,
    (norm_intVec_le_sqrt_card_mul_norm j).trans_eq (by rw [hnorm]; norm_num)⟩

/-- Punctured closed Euclidean lattice ball $\{j \in \mathbb{Z}^3 \setminus \{0\} : |j| \le R\}$. -/
def intBallThree (R : ℝ) : Finset (Fin 3 → ℤ) :=
  ((intCubeThree ⌊R⌋₊).erase 0).filter fun j ↦ ‖intVec j‖ ≤ R

theorem intBallThree_def (R : ℝ) :
    intBallThree R = ((intCubeThree ⌊R⌋₊).erase 0).filter fun j ↦ ‖intVec j‖ ≤ R := by rfl

@[simp, grind =] theorem mem_intBallThree {R : ℝ} {j : Fin 3 → ℤ} :
    j ∈ intBallThree R ↔ j ≠ 0 ∧ ‖intVec j‖ ≤ R := by
  rw [intBallThree_def, Finset.mem_filter, Finset.mem_erase, mem_intCubeThree_iff_natSupThree]
  exact ⟨fun ⟨⟨hne, _⟩, hle⟩ ↦ ⟨hne, hle⟩, fun ⟨hne, hle⟩ ↦ ⟨⟨hne, Nat.le_floor <|
    (cast_natSupThree_eq_norm j).trans_le ((norm_pi_le_norm_intVec j).trans hle)⟩, hle⟩⟩

/-- Prefix sum bound $\sum_{j \in B_R} |j|^{-2} \le 26 R$ for $R \ge 0$. -/
theorem sum_intBallThree_inv_norm_intVec_sq_le {R : ℝ} (hR : 0 ≤ R) :
    (∑ j ∈ intBallThree R, 1 / ‖intVec j‖ ^ 2) ≤ 26 * R := by
  set N := ⌊R⌋₊
  have hsub : intBallThree R ⊆ (Finset.Icc 1 N).biUnion intShellThree := fun j hj ↦ by
    obtain ⟨hne, hle⟩ := mem_intBallThree.1 hj; rw [Finset.mem_biUnion]
    have h0 : natSupThree j ≠ 0 := mt natSupThree_eq_zero_iff.1 hne
    exact ⟨natSupThree j, Finset.mem_Icc.2 ⟨by omega, Nat.le_floor <|
      (cast_natSupThree_eq_norm j).trans_le ((norm_pi_le_norm_intVec j).trans hle)⟩,
      mem_intShellThree_iff_natSupThree.2 rfl⟩
  calc ∑ j ∈ intBallThree R, 1 / ‖intVec j‖ ^ 2
      ≤ ∑ j ∈ (Finset.Icc 1 N).biUnion intShellThree, 1 / ‖intVec j‖ ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
    _ = ∑ n ∈ Finset.Icc 1 N, ∑ j ∈ intShellThree n, 1 / ‖intVec j‖ ^ 2 :=
        Finset.sum_biUnion fun m _ n _ hmn ↦ disjoint_intShellThree hmn
    _ ≤ ∑ _n ∈ Finset.Icc 1 N, (26 : ℝ) := Finset.sum_le_sum fun n hn ↦ by
        have hn1 : 1 ≤ n := (Finset.mem_Icc.1 hn).1
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
        calc ∑ j ∈ intShellThree n, 1 / ‖intVec j‖ ^ 2
            ≤ ∑ _j ∈ intShellThree n, 1 / (n : ℝ) ^ 2 := Finset.sum_le_sum fun j hj ↦
              one_div_le_one_div_of_le (sq_pos_of_pos hn_pos)
                (pow_le_pow_left₀ hn_pos.le (norm_intVec_mem_intShellThree hj).1 2)
          _ ≤ (26 * (n : ℝ) ^ 2) * (1 / (n : ℝ) ^ 2) := by
              simpa using mul_le_mul_of_nonneg_right (card_intShellThree_le hn1) (by positivity)
          _ = 26 := by field_simp [hn_pos.ne']
    _ = 26 * (N : ℝ) := by simp [Nat.card_Icc, mul_comm]
    _ ≤ 26 * R := mul_le_mul_of_nonneg_left (Nat.floor_le hR) (by positivity)

private theorem sum_range_inv_sq_le {M : ℕ} (hM : 1 ≤ M) (d : ℕ) :
    (∑ k ∈ Finset.range d, 1 / ((M + 1 + k : ℕ) : ℝ) ^ 2) ≤
      1 / (M : ℝ) - 1 / ((M + d : ℕ) : ℝ) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Finset.sum_range_succ]
    have h1 : (0 : ℝ) < ((M + d : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < M + d)
    have hstep : 1 / ((M + 1 + d : ℕ) : ℝ) ^ 2 ≤
        1 / ((M + d : ℕ) : ℝ) - 1 / ((M + (d + 1) : ℕ) : ℝ) := by
      have heq : ((M + (d + 1) : ℕ) : ℝ) = ((M + d : ℕ) : ℝ) + 1 := by push_cast; ring
      have heq2 : ((M + 1 + d : ℕ) : ℝ) = ((M + d : ℕ) : ℝ) + 1 := by push_cast; ring
      rw [heq, heq2, div_sub_div _ _ h1.ne' (by linarith), one_mul, mul_one, add_sub_cancel_left]
      exact one_div_le_one_div_of_le (mul_pos h1 (by linarith)) (by nlinarith)
    linarith

private theorem sum_shell_inv_norm_intVec_pow_four_le {n : ℕ} (hn : 1 ≤ n) :
    (∑ j ∈ intShellThree n, 1 / ‖intVec j‖ ^ 4) ≤ 26 * (1 / (n : ℝ) ^ 2) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  calc ∑ j ∈ intShellThree n, 1 / ‖intVec j‖ ^ 4
      ≤ ∑ _j ∈ intShellThree n, 1 / (n : ℝ) ^ 4 := Finset.sum_le_sum fun j hj ↦
        one_div_le_one_div_of_le (pow_pos hn_pos 4)
          (pow_le_pow_left₀ hn_pos.le (norm_intVec_mem_intShellThree hj).1 4)
    _ ≤ (26 * (n : ℝ) ^ 2) * (1 / (n : ℝ) ^ 4) := by
        simpa using mul_le_mul_of_nonneg_right (card_intShellThree_le hn) (by positivity)
    _ = 26 * (1 / (n : ℝ) ^ 2) := by field_simp [hn_pos.ne']

private theorem sum_inv_norm_intVec_pow_four_le_of_lb {s : Finset (Fin 3 → ℤ)} {M : ℕ}
    (hM : 1 ≤ M) (hs : ∀ j ∈ s, M + 1 ≤ natSupThree j) :
    (∑ j ∈ s, 1 / ‖intVec j‖ ^ 4) ≤ 26 / (M : ℝ) := by
  set d := s.sup natSupThree + 1 - (M + 1)
  let emb : ℕ ↪ ℕ := ⟨fun k ↦ M + 1 + k, add_right_injective (M + 1)⟩
  have hsub : s ⊆ ((Finset.range d).map emb).biUnion intShellThree := fun j hj ↦ by
    rw [Finset.mem_biUnion]
    have hlb := hs j hj; have hub := Finset.le_sup (f := natSupThree) hj
    exact ⟨natSupThree j, Finset.mem_map.2 ⟨natSupThree j - (M + 1),
      Finset.mem_range.2 (by omega), by dsimp [emb]; omega⟩,
      mem_intShellThree_iff_natSupThree.2 rfl⟩
  calc ∑ j ∈ s, 1 / ‖intVec j‖ ^ 4
      ≤ ∑ j ∈ ((Finset.range d).map emb).biUnion intShellThree, 1 / ‖intVec j‖ ^ 4 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
    _ = ∑ n ∈ (Finset.range d).map emb, ∑ j ∈ intShellThree n, 1 / ‖intVec j‖ ^ 4 :=
        Finset.sum_biUnion fun m _ n _ hmn ↦ disjoint_intShellThree hmn
    _ ≤ ∑ n ∈ (Finset.range d).map emb, 26 * (1 / (n : ℝ) ^ 2) :=
        Finset.sum_le_sum fun n hn ↦ by
          obtain ⟨k, -, rfl⟩ := Finset.mem_map.1 hn
          exact sum_shell_inv_norm_intVec_pow_four_le (by dsimp [emb]; omega)
    _ = 26 * ∑ k ∈ Finset.range d, 1 / ((M + 1 + k : ℕ) : ℝ) ^ 2 := by
        rw [Finset.sum_map, Finset.mul_sum]; rfl
    _ ≤ 26 * (1 / (M : ℝ) - 1 / ((M + d : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left (sum_range_inv_sq_le hM d) (by positivity)
    _ ≤ 26 / (M : ℝ) := by
        have hd_nn : (0 : ℝ) ≤ 1 / ((M + d : ℕ) : ℝ) := one_div_nonneg.2 (Nat.cast_nonneg _)
        have hr : 26 * (1 / (M : ℝ) - 1 / ((M + d : ℕ) : ℝ)) =
            26 / (M : ℝ) - 26 * (1 / ((M + d : ℕ) : ℝ)) := by ring
        linarith

private theorem finset_sum_inv_norm_intVec_pow_four_le (s : Finset (Fin 3 → ℤ)) :
    (∑ j ∈ s, 1 / ‖intVec j‖ ^ 4) ≤ 52 := by
  set s' := s.erase 0
  have heq : ∑ j ∈ s, 1 / ‖intVec j‖ ^ 4 = ∑ j ∈ s', 1 / ‖intVec j‖ ^ 4 := by
    by_cases h0 : (0 : Fin 3 → ℤ) ∈ s
    · rw [← Finset.add_sum_erase s _ h0]; simp [s']
    · simp [s', Finset.erase_eq_of_notMem h0]
  have hsub : s' ⊆ (s' \ intShellThree 1) ∪ intShellThree 1 := fun j hj ↦ by
    by_cases h1 : j ∈ intShellThree 1
    · exact Finset.mem_union_right _ h1
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.2 ⟨hj, h1⟩)
  have h1 : (∑ j ∈ s' \ intShellThree 1, 1 / ‖intVec j‖ ^ 4) ≤ 26 / ((1 : ℕ) : ℝ) :=
    sum_inv_norm_intVec_pow_four_le_of_lb (s := s' \ intShellThree 1) le_rfl fun j hj ↦ by
      obtain ⟨hj0, hj1⟩ := Finset.mem_sdiff.1 hj
      have hne0 := mt natSupThree_eq_zero_iff.1 (Finset.mem_erase.1 hj0).1
      have hne1 := mt mem_intShellThree_iff_natSupThree.2 hj1
      omega
  have h2 := sum_shell_inv_norm_intVec_pow_four_le le_rfl
  have hunion : (∑ j ∈ s', 1 / ‖intVec j‖ ^ 4) ≤
      (∑ j ∈ s' \ intShellThree 1, 1 / ‖intVec j‖ ^ 4) +
        ∑ j ∈ intShellThree 1, 1 / ‖intVec j‖ ^ 4 :=
    (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity).trans_eq
      (Finset.sum_union Finset.sdiff_disjoint)
  rw [heq]; linarith

/-- Summability of $j \mapsto |j|^{-4}$ over $\mathbb{Z}^3$. -/
theorem summable_inv_norm_intVec_pow_four : Summable fun j : Fin 3 → ℤ ↦ 1 / ‖intVec j‖ ^ 4 :=
  summable_of_sum_le (fun _ ↦ by positivity) finset_sum_inv_norm_intVec_pow_four_le

/-- Summability of $j \mapsto |j|^{-4}$ over $\mathbb{Z}^3 \setminus \{0\}$. -/
theorem summable_subtype_inv_norm_intVec_pow_four :
    Summable fun j : {j : Fin 3 → ℤ // j ≠ 0} ↦ 1 / ‖intVec j.val‖ ^ 4 :=
  summable_inv_norm_intVec_pow_four.subtype _

/-- Fourth-power lattice sum bound $\sum_{j \in \mathbb{Z}^3 \setminus \{0\}} |j|^{-4} \le 52$. -/
theorem tsum_inv_norm_intVec_pow_four_le :
    (∑' j : {j : Fin 3 → ℤ // j ≠ 0}, 1 / ‖intVec j.val‖ ^ 4) ≤ 52 := by
  refine Real.tsum_le_of_sum_le (fun _ ↦ by positivity) fun s ↦ ?_
  let emb : {j : Fin 3 → ℤ // j ≠ 0} ↪ (Fin 3 → ℤ) := ⟨Subtype.val, Subtype.val_injective⟩
  exact ((Finset.sum_map s emb fun j : Fin 3 → ℤ ↦ 1 / ‖intVec j‖ ^ 4).symm).trans_le
    (finset_sum_inv_norm_intVec_pow_four_le _)

/-- Summability of the fourth-power lattice tail over $\{j \in \mathbb{Z}^3 : |j| > \rho\}$. -/
theorem summable_inv_norm_intVec_pow_four_gt (ρ : ℝ) :
    Summable fun j : {j : Fin 3 → ℤ // ρ < ‖intVec j‖} ↦ 1 / ‖intVec j.val‖ ^ 4 :=
  summable_inv_norm_intVec_pow_four.subtype _

/-- Fourth-power lattice tail bound $\sum_{|j| > \rho} |j|^{-4} \le 208 / \rho$ for $\rho > 0$. -/
theorem tsum_inv_norm_intVec_pow_four_gt_le {ρ : ℝ} (hρ : 0 < ρ) :
    (∑' j : {j : Fin 3 → ℤ // ρ < ‖intVec j‖}, 1 / ‖intVec j.val‖ ^ 4) ≤ 208 / ρ := by
  by_cases hρ4 : ρ ≤ 4
  · have hmaj (j : Fin 3 → ℤ) :
        (if ρ < ‖intVec j‖ then 1 / ‖intVec j‖ ^ 4 else 0) ≤ 1 / ‖intVec j‖ ^ 4 := by
      split_ifs
      · exact le_rfl
      · positivity
    calc (∑' j : {j : Fin 3 → ℤ // ρ < ‖intVec j‖}, 1 / ‖intVec j.val‖ ^ 4)
        ≤ ∑' j : Fin 3 → ℤ, 1 / ‖intVec j‖ ^ 4 := by
          rw [tsum_subtype_eq_tsum_ite (fun j : Fin 3 → ℤ ↦ ρ < ‖intVec j‖)
            (fun j ↦ 1 / ‖intVec j‖ ^ 4)]
          exact Summable.tsum_le_tsum hmaj
            (Summable.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity) hmaj
              summable_inv_norm_intVec_pow_four) summable_inv_norm_intVec_pow_four
      _ ≤ 52 := Real.tsum_le_of_sum_le (fun _ ↦ by positivity)
          finset_sum_inv_norm_intVec_pow_four_le
      _ ≤ 208 / ρ := by rw [le_div_iff₀ hρ]; linarith
  · push Not at hρ4; set M := ⌊ρ / 2⌋₊
    have hM1 : 1 ≤ M := by have : 2 ≤ M := Nat.le_floor (by linarith); omega
    have hM_gt : ρ / 4 < (M : ℝ) := by linarith [Nat.sub_one_lt_floor (ρ / 2)]
    refine Real.tsum_le_of_sum_le (fun _ ↦ by positivity) fun s ↦ ?_
    let valEmb : {j : Fin 3 → ℤ // ρ < ‖intVec j‖} ↪ (Fin 3 → ℤ) :=
      ⟨Subtype.val, Subtype.val_injective⟩
    have hlb (j : Fin 3 → ℤ) (hj : j ∈ s.map valEmb) : M + 1 ≤ natSupThree j := by
      obtain ⟨⟨j, hjρ⟩, -, rfl⟩ := Finset.mem_map.1 hj
      have hsqrt3 : √3 < 2 := (Real.sqrt_lt_sqrt (by positivity) (by norm_num)).trans_eq
        (Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 2))
      have hj_gt : ρ < 2 * (natSupThree j : ℝ) := hjρ.trans_le <|
        (norm_intVec_le_sqrt_card_mul_norm j).trans <|
          (cast_natSupThree_eq_norm j ▸ mul_le_mul_of_nonneg_right hsqrt3.le (Nat.cast_nonneg _))
      exact_mod_cast (by linarith [Nat.floor_le (by positivity : 0 ≤ ρ / 2)] :
        (M : ℝ) < (natSupThree j : ℝ))
    calc ∑ j ∈ s, 1 / ‖intVec j.val‖ ^ 4
        = ∑ j ∈ s.map valEmb, 1 / ‖intVec j‖ ^ 4 :=
          (Finset.sum_map s valEmb fun j : Fin 3 → ℤ ↦ 1 / ‖intVec j‖ ^ 4).symm
      _ ≤ 26 / (M : ℝ) := sum_inv_norm_intVec_pow_four_le_of_lb hM1 hlb
      _ ≤ 26 / (ρ / 4) := div_le_div_of_nonneg_left (by positivity) (by positivity) hM_gt.le
      _ ≤ 208 / ρ := by rw [div_le_div_iff₀ (by positivity) hρ]; linarith

private theorem tsum_ite_inv_norm_intVec_pow_four_gt_le {ρ : ℝ} (hρ : 0 < ρ) :
    (∑' j : Fin 3 → ℤ, if ρ < ‖intVec j‖ then 1 / ‖intVec j‖ ^ 4 else 0) ≤ 208 / ρ := by
  rw [← tsum_subtype_eq_tsum_ite (fun j : Fin 3 → ℤ ↦ ρ < ‖intVec j‖)
    (fun j ↦ 1 / ‖intVec j‖ ^ 4)]
  exact tsum_inv_norm_intVec_pow_four_gt_le hρ

/-! ### 2. Three-Dimensional Lattice Convolution Decay Theorem -/

private theorem inv_sq_mul_inv_sq_le_half_pow_four (a b : ℝ) :
    1 / (a ^ 2 * b ^ 2) ≤ (1 / 2) * (1 / a ^ 4 + 1 / b ^ 4) := by
  have h := two_mul_le_add_sq (1 / a ^ 2) (1 / b ^ 2)
  calc 1 / (a ^ 2 * b ^ 2) = (1 / a ^ 2) * (1 / b ^ 2) := (one_div_mul_one_div (a ^ 2) (b ^ 2)).symm
    _ ≤ (1 / 2) * ((1 / a ^ 2) ^ 2 + (1 / b ^ 2) ^ 2) := by linarith
    _ = (1 / 2) * (1 / a ^ 4 + 1 / b ^ 4) := by ring

/-- Indicator summability of $|j|^{-2} |k - j|^{-2}$ on $\mathbb{Z}^3 \setminus \{0, k\}$. -/
theorem summable_ite_inv_norm_intVec_sq_mul_sub_sq (k : Fin 3 → ℤ) :
    Summable fun j : Fin 3 → ℤ ↦
      if j ≠ 0 ∧ j ≠ k then 1 / (‖intVec j‖ ^ 2 * ‖intVec (k - j)‖ ^ 2) else 0 := by
  have hsub : Summable fun j : Fin 3 → ℤ ↦ 1 / ‖intVec (k - j)‖ ^ 4 :=
    (Equiv.subLeft k).summable_iff.2 summable_inv_norm_intVec_pow_four
  refine Summable.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity) (fun j ↦ ?_)
    ((summable_inv_norm_intVec_pow_four.add hsub).mul_left (1 / 2))
  split_ifs
  · exact inv_sq_mul_inv_sq_le_half_pow_four ‖intVec j‖ ‖intVec (k - j)‖
  · positivity

/-- Subtype summability of $|j|^{-2} |k - j|^{-2}$ over $\mathbb{Z}^3 \setminus \{0, k\}$. -/
theorem summable_inv_norm_intVec_sq_mul_sub_sq (k : Fin 3 → ℤ) :
    Summable fun j : {j : Fin 3 → ℤ // j ≠ 0 ∧ j ≠ k} ↦
      1 / (‖intVec j.val‖ ^ 2 * ‖intVec (k - j.val)‖ ^ 2) :=
  (summable_subtype_iff_ite (fun j : Fin 3 → ℤ ↦ j ≠ 0 ∧ j ≠ k)
    (fun j ↦ 1 / (‖intVec j‖ ^ 2 * ‖intVec (k - j)‖ ^ 2))).2
    (summable_ite_inv_norm_intVec_sq_mul_sub_sq k)

/-- Equality of the subtype and indicator series of $|j|^{-2} |k - j|^{-2}$ over
$\mathbb{Z}^3 \setminus \{0, k\}$. -/
theorem tsum_subtype_eq_tsum_ite_inv_norm_intVec_sq (k : Fin 3 → ℤ) :
    (∑' j : {j : Fin 3 → ℤ // j ≠ 0 ∧ j ≠ k},
      1 / (‖intVec j.val‖ ^ 2 * ‖intVec (k - j.val)‖ ^ 2)) =
    ∑' j : Fin 3 → ℤ,
      if j ≠ 0 ∧ j ≠ k then 1 / (‖intVec j‖ ^ 2 * ‖intVec (k - j)‖ ^ 2) else 0 :=
  tsum_subtype_eq_tsum_ite (fun j : Fin 3 → ℤ ↦ j ≠ 0 ∧ j ≠ k)
    (fun j ↦ 1 / (‖intVec j‖ ^ 2 * ‖intVec (k - j)‖ ^ 2))

/-- Explicit absolute constant $c = 524 > 0$ in the three-dimensional lattice convolution bound. -/
def latticeConvThreeConst : ℝ := 524

theorem latticeConvThreeConst_def : latticeConvThreeConst = 524 := by rfl

/-- Positivity of `latticeConvThreeConst`. -/
theorem latticeConvThreeConst_pos : 0 < latticeConvThreeConst := by
  rw [latticeConvThreeConst_def]; norm_num

private def convNearTerm (k j : Fin 3 → ℤ) : ℝ :=
  if j ≠ 0 ∧ ‖intVec j‖ ≤ ‖intVec k‖ / 2 then (4 / ‖intVec k‖ ^ 2) * (1 / ‖intVec j‖ ^ 2) else 0

private def convFarTerm (k j : Fin 3 → ℤ) : ℝ :=
  if ‖intVec k‖ / 2 < ‖intVec j‖ then 1 / ‖intVec j‖ ^ 4 else 0

private theorem convNearTerm_nonneg (k j : Fin 3 → ℤ) : 0 ≤ convNearTerm k j := by
  unfold convNearTerm; split_ifs <;> positivity

private theorem convFarTerm_nonneg (k j : Fin 3 → ℤ) : 0 ≤ convFarTerm k j := by
  unfold convFarTerm; split_ifs <;> positivity

private theorem le_convNearTerm_of_le {k j : Fin 3 → ℤ} (hk : k ≠ 0) (hj0 : j ≠ 0)
    (hjR : ‖intVec j‖ ≤ ‖intVec k‖ / 2) :
    1 / (‖intVec j‖ ^ 2 * ‖intVec (k - j)‖ ^ 2) ≤ convNearTerm k j := by
  have hk_pos : 0 < ‖intVec k‖ := norm_intVec_pos_of_ne_zero hk
  have htri : ‖intVec k‖ ≤ ‖intVec (k - j)‖ + ‖intVec j‖ := by
    simpa [intVec_sub] using norm_le_norm_sub_add (intVec k) (intVec j)
  have hsq_inv : 1 / ‖intVec (k - j)‖ ^ 2 ≤ 4 / ‖intVec k‖ ^ 2 :=
    (one_div_le_one_div_of_le (sq_pos_of_pos (half_pos hk_pos))
      (pow_le_pow_left₀ (by positivity) (by linarith) 2)).trans_eq
      (by field_simp [hk_pos.ne']; ring)
  rw [← one_div_mul_one_div, mul_comm,
    show convNearTerm k j = (4 / ‖intVec k‖ ^ 2) * (1 / ‖intVec j‖ ^ 2) from
      ite_eq_left_iff.2 fun h ↦ absurd ⟨hj0, hjR⟩ h]
  exact mul_le_mul_of_nonneg_right hsq_inv (by positivity)

private theorem conv_ite_le_majorant {k : Fin 3 → ℤ} (hk : k ≠ 0) (j : Fin 3 → ℤ) :
    (if j ≠ 0 ∧ j ≠ k then 1 / (‖intVec j‖ ^ 2 * ‖intVec (k - j)‖ ^ 2) else 0) ≤
      convNearTerm k j + convNearTerm k (k - j) +
        (1 / 2) * convFarTerm k j + (1 / 2) * convFarTerm k (k - j) := by
  have hn1 := convNearTerm_nonneg k j; have hn2 := convNearTerm_nonneg k (k - j)
  have hn3 := convFarTerm_nonneg k j; have hn4 := convFarTerm_nonneg k (k - j)
  split_ifs with hj
  · obtain ⟨hj0, hjk⟩ := hj
    by_cases hjR : ‖intVec j‖ ≤ ‖intVec k‖ / 2
    · linarith [le_convNearTerm_of_le hk hj0 hjR]
    · by_cases hkjR : ‖intVec (k - j)‖ ≤ ‖intVec k‖ / 2
      · have hsym := le_convNearTerm_of_le hk (sub_ne_zero.2 hjk.symm) hkjR
        rw [sub_sub_cancel, mul_comm (‖intVec (k - j)‖ ^ 2)] at hsym; linarith
      · push Not at hjR hkjR
        have hle34 : 1 / (‖intVec j‖ ^ 2 * ‖intVec (k - j)‖ ^ 2) ≤
            (1 / 2) * convFarTerm k j + (1 / 2) * convFarTerm k (k - j) := by
          rw [convFarTerm, convFarTerm]; simp only [hjR, hkjR, ↓reduceIte, ← mul_add]
          exact inv_sq_mul_inv_sq_le_half_pow_four ‖intVec j‖ ‖intVec (k - j)‖
        linarith
  · linarith

private theorem summable_convNearTerm (k : Fin 3 → ℤ) : Summable (convNearTerm k) :=
  summable_of_ne_finset_zero (s := intBallThree (‖intVec k‖ / 2)) fun _ hj ↦
    ite_eq_right_iff.2 fun h ↦ absurd (mem_intBallThree.2 h) hj

private theorem tsum_convNearTerm_le {k : Fin 3 → ℤ} (hk : k ≠ 0) :
    (∑' j, convNearTerm k j) ≤ 52 / ‖intVec k‖ := by
  have hk_pos : 0 < ‖intVec k‖ := norm_intVec_pos_of_ne_zero hk
  rw [tsum_eq_sum (f := convNearTerm k) (s := intBallThree (‖intVec k‖ / 2)) fun _ hj ↦
    ite_eq_right_iff.2 fun h ↦ absurd (mem_intBallThree.2 h) hj]
  calc ∑ j ∈ intBallThree (‖intVec k‖ / 2), convNearTerm k j
      = (4 / ‖intVec k‖ ^ 2) * ∑ j ∈ intBallThree (‖intVec k‖ / 2), 1 / ‖intVec j‖ ^ 2 := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ hj ↦
          ite_eq_left_iff.2 fun h ↦ absurd (mem_intBallThree.1 hj) h
    _ ≤ (4 / ‖intVec k‖ ^ 2) * (26 * (‖intVec k‖ / 2)) :=
        mul_le_mul_of_nonneg_left
          (sum_intBallThree_inv_norm_intVec_sq_le (half_pos hk_pos).le) (by positivity)
    _ = 52 / ‖intVec k‖ := by field_simp [hk_pos.ne']; ring

/-- **Three-Dimensional Lattice Convolution Decay** (indicator form). -/
theorem tsum_ite_inv_norm_intVec_sq_mul_sub_sq_le {k : Fin 3 → ℤ} (hk : k ≠ 0) :
    (∑' j : Fin 3 → ℤ,
      if j ≠ 0 ∧ j ≠ k then 1 / (‖intVec j‖ ^ 2 * ‖intVec (k - j)‖ ^ 2) else 0) ≤
    latticeConvThreeConst / ‖intVec k‖ := by
  have hk_pos : 0 < ‖intVec k‖ := norm_intVec_pos_of_ne_zero hk
  have hh₁_sum : Summable (convNearTerm k) := summable_convNearTerm k
  have hh₂_sum : Summable (fun j ↦ convNearTerm k (k - j)) :=
    (Equiv.subLeft k).summable_iff.2 hh₁_sum
  have hh₃_sum : Summable (convFarTerm k) :=
    Summable.of_nonneg_of_le (convFarTerm_nonneg k) (fun _ ↦ by
      unfold convFarTerm; split_ifs
      · exact le_rfl
      · positivity) summable_inv_norm_intVec_pow_four
  have hh₄_sum : Summable (fun j ↦ convFarTerm k (k - j)) :=
    (Equiv.subLeft k).summable_iff.2 hh₃_sum
  have htsum₁ : (∑' j, convNearTerm k j) ≤ 52 / ‖intVec k‖ := tsum_convNearTerm_le hk
  have htsum₂ : (∑' j, convNearTerm k (k - j)) ≤ 52 / ‖intVec k‖ :=
    ((Equiv.subLeft k).tsum_eq (convNearTerm k)).trans_le htsum₁
  have htsum₃ : (∑' j, convFarTerm k j) ≤ 416 / ‖intVec k‖ :=
    (tsum_ite_inv_norm_intVec_pow_four_gt_le (half_pos hk_pos)).trans_eq
      (by field_simp [hk_pos.ne']; ring)
  have htsum₄ : (∑' j, convFarTerm k (k - j)) ≤ 416 / ‖intVec k‖ :=
    ((Equiv.subLeft k).tsum_eq (convFarTerm k)).trans_le htsum₃
  have hs12 := hh₁_sum.add hh₂_sum; have hs123 := hs12.add (hh₃_sum.mul_left (1 / 2))
  have hle := Summable.tsum_le_tsum (conv_ite_le_majorant hk)
    (summable_ite_inv_norm_intVec_sq_mul_sub_sq k) (hs123.add (hh₄_sum.mul_left (1 / 2)))
  have heq : (∑' j, (convNearTerm k j + convNearTerm k (k - j) +
        (1 / 2) * convFarTerm k j + (1 / 2) * convFarTerm k (k - j))) =
      (∑' j, convNearTerm k j) + (∑' j, convNearTerm k (k - j)) +
        (1 / 2) * (∑' j, convFarTerm k j) + (1 / 2) * (∑' j, convFarTerm k (k - j)) :=
    (hs123.tsum_add (hh₄_sum.mul_left (1 / 2))).trans (congrArg₂ (· + ·)
      ((hs12.tsum_add (hh₃_sum.mul_left (1 / 2))).trans
        (congrArg₂ (· + ·) (hh₁_sum.tsum_add hh₂_sum) tsum_mul_left)) tsum_mul_left)
  refine (hle.trans_eq heq).trans ?_; rw [latticeConvThreeConst_def]
  have hr : 52 / ‖intVec k‖ + 52 / ‖intVec k‖ +
      (1 / 2) * (416 / ‖intVec k‖) + (1 / 2) * (416 / ‖intVec k‖) = 520 / ‖intVec k‖ := by ring
  linarith [hr ▸ div_le_div_of_nonneg_right (by norm_num : (520 : ℝ) ≤ 524) hk_pos.le]

/-- **Three-Dimensional Lattice Convolution Decay** (subtype form). -/
theorem tsum_inv_norm_intVec_sq_mul_sub_sq_le {k : Fin 3 → ℤ} (hk : k ≠ 0) :
    (∑' j : {j : Fin 3 → ℤ // j ≠ 0 ∧ j ≠ k},
      1 / (‖intVec j.val‖ ^ 2 * ‖intVec (k - j.val)‖ ^ 2)) ≤
    latticeConvThreeConst / ‖intVec k‖ :=
  (tsum_subtype_eq_tsum_ite_inv_norm_intVec_sq k).trans_le
    (tsum_ite_inv_norm_intVec_sq_mul_sub_sq_le hk)

/-- Existential form of the three-dimensional lattice convolution decay bound. -/
theorem exists_tsum_inv_norm_intVec_sq_mul_sub_sq_le :
    ∃ c : ℝ, 0 < c ∧ ∀ k : Fin 3 → ℤ, k ≠ 0 →
      (∑' j : {j : Fin 3 → ℤ // j ≠ 0 ∧ j ≠ k},
        1 / (‖intVec j.val‖ ^ 2 * ‖intVec (k - j.val)‖ ^ 2)) ≤ c / ‖intVec k‖ :=
  ⟨latticeConvThreeConst, latticeConvThreeConst_pos,
    fun _ hk ↦ tsum_inv_norm_intVec_sq_mul_sub_sq_le hk⟩

/-! ### 3. $L^2(\mathbb{T}^d)$ Fourier Basis, $PM^2(\mathbb{T}^3) \hookrightarrow
L^2(\mathbb{T}^3)$, and $L^1$ Product Convolution -/

private abbrev unitTorusPiMeasure (d : ℕ) : Measure (UnitAddTorus (Fin d)) :=
  Measure.pi fun _ : Fin d ↦ (AddCircle.haarAddCircle : Measure UnitAddCircle)

private theorem measurePreserving_twoPiToUnit_pi (d : ℕ) :
    MeasurePreserving (twoPiToUnit d) (twoPiHaarMeasure d) (unitTorusPiMeasure d) := by
  simpa only [TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle] using measurePreserving_twoPiToUnit d

private theorem measurePreserving_twoPiToUnit_symm_pi (d : ℕ) :
    MeasurePreserving (twoPiToUnit d).symm (unitTorusPiMeasure d) (twoPiHaarMeasure d) :=
  MeasurePreserving.symm (twoPiToUnit d).toHomeomorph.toMeasurableEquiv
    (measurePreserving_twoPiToUnit_pi d)

private def twoPiLpEquiv (d : ℕ) :
    Lp ℂ 2 (unitTorusPiMeasure d) ≃ₗᵢ[ℂ] Lp ℂ 2 (twoPiHaarMeasure d) :=
  MeasureTheory.Lp.compMeasurePreservingₗᵢEquiv ℂ
    (measurePreserving_twoPiToUnit_pi d) (measurePreserving_twoPiToUnit_symm_pi d)
    (Filter.EventuallyEq.of_eq (funext fun y ↦ (twoPiToUnit d).apply_symm_apply y))

/-- Orthonormal Fourier `HilbertBasis` $\{e_k\}_{k \in \mathbb{Z}^d}$ of
$L^2(\mathbb{T}^d, \mu_{\mathbb{T}^d})$. -/
def twoPiFourierBasis (d : ℕ) : HilbertBasis (Fin d → ℤ) ℂ (Lp ℂ 2 (twoPiHaarMeasure d)) :=
  HilbertBasis.ofRepr ((twoPiLpEquiv d).symm.trans (UnitAddTorus.mFourierBasis (d := Fin d)).repr)

@[simp] theorem twoPiFourierBasis_apply (d : ℕ) (k : Fin d → ℤ) :
    twoPiFourierBasis d k = ContinuousMap.toLp 2 (twoPiHaarMeasure d) ℂ (twoPiChar k) := by
  rw [← (twoPiFourierBasis d).repr_symm_single k, twoPiFourierBasis]
  change twoPiLpEquiv d ((UnitAddTorus.mFourierBasis (d := Fin d)).repr.symm (lp.single 2 k 1)) = _
  rw [HilbertBasis.repr_symm_single, UnitAddTorus.coe_mFourierBasis, twoPiLpEquiv,
    MeasureTheory.Lp.compMeasurePreservingₗᵢEquiv_apply]
  let φ : C(TwoPiTorus d, UnitAddTorus (Fin d)) := ⟨twoPiToUnit d, (twoPiToUnit d).continuous⟩
  have hchar : (UnitAddTorus.mFourier k).comp φ = twoPiChar k := by
    ext x; exact (twoPiChar_eq_mFourier_comp k x).symm
  rw [← hchar]; exact MeasureTheory.Lp.compMeasurePreserving_toLp (p := 2) (𝕜 := ℂ)
    (UnitAddTorus.mFourier k) φ (measurePreserving_twoPiToUnit_pi d)

/-- Almost-everywhere agreement of `twoPiFourierBasis d k` with `twoPiChar k`. -/
theorem coeFn_twoPiFourierBasis (d : ℕ) (k : Fin d → ℤ) :
    (twoPiFourierBasis d k : TwoPiTorus d → ℂ) =ᵐ[twoPiHaarMeasure d] twoPiChar k := by
  rw [twoPiFourierBasis_apply]; exact ContinuousMap.coeFn_toLp (twoPiHaarMeasure d) (twoPiChar k)

/-- `twoPiFourierBasis` coordinates equal classical Fourier integrals against `twoPiChar (-k)`. -/
theorem twoPiFourierBasis_repr (d : ℕ) (f : Lp ℂ 2 (twoPiHaarMeasure d)) (k : Fin d → ℤ) :
    (twoPiFourierBasis d).repr f k = ∫ x, twoPiChar (-k) x * f x ∂(twoPiHaarMeasure d) := by
  rw [HilbertBasis.repr_apply_apply, L2.inner_def]; refine integral_congr_ae ?_
  filter_upwards [coeFn_twoPiFourierBasis d k] with x hx
  rw [RCLike.inner_apply, hx, twoPiChar_neg, mul_comm]

/-- Every $L^2(\mathbb{T}^d)$ function is Bochner-integrable wrt `twoPiHaarMeasure d`. -/
theorem integrable_of_L2 {d : ℕ} (f : Lp ℂ 2 (twoPiHaarMeasure d)) :
    Integrable f (twoPiHaarMeasure d) := (Lp.memLp f).integrable one_le_two

/-- Pointwise product integrability $f g \in L^1(\mathbb{T}^d)$ for $f, g \in L^2(\mathbb{T}^d)$. -/
theorem integrable_mul_of_L2 {d : ℕ} (f g : Lp ℂ 2 (twoPiHaarMeasure d)) :
    Integrable (fun x : TwoPiTorus d ↦ f x * g x) (twoPiHaarMeasure d) :=
  (Lp.memLp f).integrable_mul (Lp.memLp g)

/-- Cauchy--Schwarz $L^1$ norm bound $\|f g\|_{L^1(\mathbb{T}^d)} \le \|f\|_{L^2} \|g\|_{L^2}$. -/
theorem integral_norm_mul_le_of_L2 {d : ℕ} (f g : Lp ℂ 2 (twoPiHaarMeasure d)) :
    (∫ x, ‖f x * g x‖ ∂(twoPiHaarMeasure d)) ≤ ‖f‖ * ‖g‖ := by
  let fg : Lp ℂ 1 (twoPiHaarMeasure d) := f • g
  have hcoe : (fg : TwoPiTorus d → ℂ) =ᵐ[twoPiHaarMeasure d] fun x ↦ f x * g x := by
    filter_upwards [Lp.coeFn_lpSMul (r := 1) f g] with x hx
    simpa [Pi.smul_apply', smul_eq_mul] using hx
  exact (integral_congr_ae (hcoe.mono fun x hx ↦ by dsimp only at hx ⊢; rw [hx])).symm.trans_le
    ((L1.norm_eq_integral_norm fg).symm ▸ Lp.norm_smul_le f g)

private theorem hasSum_fourierCoeff_L2_mul_sub {d : ℕ} (f g : Lp ℂ 2 (twoPiHaarMeasure d))
    (k : Fin d → ℤ) :
    HasSum (fun ℓ : Fin d → ℤ ↦
        (twoPiFourierBasis d).repr f ℓ * (twoPiFourierBasis d).repr g (k - ℓ))
      (∫ x, twoPiChar (-k) x * (f x * g x) ∂(twoPiHaarMeasure d)) := by
  let χ : Lp ℂ ∞ (twoPiHaarMeasure d) := ContinuousMap.toLp ∞ (twoPiHaarMeasure d) ℂ (twoPiChar k)
  let h : Lp ℂ 2 (twoPiHaarMeasure d) := χ • star g
  have hh : (h : TwoPiTorus d → ℂ) =ᵐ[twoPiHaarMeasure d] fun x ↦ twoPiChar k x * conj (g x) := by
    filter_upwards [Lp.coeFn_lpSMul (r := 2) χ (star g),
      ContinuousMap.coeFn_toLp (p := ∞) (𝕜 := ℂ) (twoPiHaarMeasure d) (twoPiChar k),
      Lp.coeFn_star g] with x h1 h2 h3
    rw [h1, Pi.smul_apply', h2, h3, Pi.star_apply, RCLike.star_def, smul_eq_mul]
  have hinner_hf : ⟪h, f⟫_ℂ = ∫ x, twoPiChar (-k) x * (f x * g x) ∂(twoPiHaarMeasure d) := by
    rw [L2.inner_def]; refine integral_congr_ae (hh.mono fun x hx ↦ ?_)
    dsimp only at hx ⊢; rw [RCLike.inner_apply, hx, map_mul, conj_conj, ← twoPiChar_neg]; ring
  have hinner_hb (ℓ : Fin d → ℤ) :
      ⟪h, twoPiFourierBasis d ℓ⟫_ℂ = (twoPiFourierBasis d).repr g (k - ℓ) := by
    rw [L2.inner_def, twoPiFourierBasis_repr]; refine integral_congr_ae ?_
    filter_upwards [hh, coeFn_twoPiFourierBasis d ℓ] with x hx hℓ
    have hadd : twoPiChar (-k) x * twoPiChar ℓ x = twoPiChar (-(k - ℓ)) x := by
      rw [← twoPiChar_add]; congr 2; abel
    rw [RCLike.inner_apply, hx, hℓ, map_mul, conj_conj, ← twoPiChar_neg]
    exact (by ring : twoPiChar ℓ x * (twoPiChar (-k) x * g x) =
      (twoPiChar (-k) x * twoPiChar ℓ x) * g x).trans (by rw [hadd])
  rw [← hinner_hf]
  refine ((twoPiFourierBasis d).hasSum_inner_mul_inner h f).congr_fun fun ℓ ↦ ?_
  rw [hinner_hb ℓ, ← HilbertBasis.repr_apply_apply, mul_comm]

/-- Absolute summability of the discrete Fourier convolution of $f, g \in L^2(\mathbb{T}^d)$. -/
theorem summable_fourierCoeff_L2_mul_sub {d : ℕ} (f g : Lp ℂ 2 (twoPiHaarMeasure d))
    (k : Fin d → ℤ) :
    Summable fun ℓ : Fin d → ℤ ↦
      ‖(twoPiFourierBasis d).repr f ℓ * (twoPiFourierBasis d).repr g (k - ℓ)‖ :=
  summable_norm_iff.2 (hasSum_fourierCoeff_L2_mul_sub f g k).summable

/-- **$L^1(\mathbb{T}^d)$ Product Fourier Convolution Formula** for $f, g \in L^2(\mathbb{T}^d)$. -/
theorem integral_twoPiChar_neg_mul_mul_eq_tsum {d : ℕ} (f g : Lp ℂ 2 (twoPiHaarMeasure d))
    (k : Fin d → ℤ) :
    (∫ x, twoPiChar (-k) x * (f x * g x) ∂(twoPiHaarMeasure d)) =
      ∑' ℓ : Fin d → ℤ,
        (twoPiFourierBasis d).repr f ℓ * (twoPiFourierBasis d).repr g (k - ℓ) :=
  (hasSum_fourierCoeff_L2_mul_sub f g k).tsum_eq.symm

/-- **Square-summability of Fourier coefficients on $PM^a(\mathbb{T}^3; E)$ for $a > 3/2$**. -/
theorem summable_norm_fourierCoeff_sq_of_memPseudomeasure {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {a : ℝ} (ha : 3 / 2 < a) {u : PeriodicDist 3 E}
    (hu : MemPseudomeasure a u) :
    Summable fun k : Fin 3 → ℤ ↦ ‖fourierCoeffDist u k‖ ^ 2 := by
  obtain ⟨M, hM⟩ := hu; set C := max M 0
  have hrpow : Summable fun k : Fin 3 → ℤ ↦ C ^ 2 * ‖k‖ ^ (-2 * a) :=
    (TauCeti.summable_pi_int_norm_rpow (d := Fin 3) (-2 * a) (by simp; linarith)).mul_left (C ^ 2)
  refine Summable.of_norm_bounded_eventually hrpow ?_
  filter_upwards [(Set.finite_singleton (0 : Fin 3 → ℤ)).compl_mem_cofinite] with k hk
  have hk_ne : k ≠ 0 := by simpa using hk
  have hv_pos : 0 < ‖intVec k‖ := norm_intVec_pos_of_ne_zero hk_ne
  have hnorm_le : ‖fourierCoeffDist u k‖ ≤ C * ‖intVec k‖ ^ (-a) := by
    rw [Real.rpow_neg hv_pos.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hv_pos a),
      mul_comm]
    exact (hM ⟨k, rfl⟩).trans (le_max_left M 0)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  calc ‖fourierCoeffDist u k‖ ^ 2
      ≤ (C * ‖intVec k‖ ^ (-a)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
    _ = C ^ 2 * ‖intVec k‖ ^ (-2 * a) := by
        rw [mul_pow, ← Real.rpow_natCast (‖intVec k‖ ^ (-a)) 2,
          ← Real.rpow_mul hv_pos.le]; ring_nf
    _ ≤ C ^ 2 * ‖k‖ ^ (-2 * a) :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos (norm_pos_iff.2 hk_ne) (norm_pi_le_norm_intVec k)
            (by linarith)) (sq_nonneg C)

/-- Specialization of `summable_norm_fourierCoeff_sq_of_memPseudomeasure` to `a = 2`. -/
theorem summable_norm_fourierCoeff_sq_of_memPseudomeasure_two {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {u : PeriodicDist 3 E} (hu : MemPseudomeasure 2 u) :
    Summable fun k : Fin 3 → ℤ ↦ ‖fourierCoeffDist u k‖ ^ 2 :=
  summable_norm_fourierCoeff_sq_of_memPseudomeasure (by norm_num) hu

/-- Square-summability of the Fourier coefficients of `f : Pseudomeasure 3 E 2`. -/
theorem Pseudomeasure.summable_norm_fourierCoeff_sq {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] (f : Pseudomeasure 3 E 2) :
    Summable fun k : Fin 3 → ℤ ↦ ‖fourierCoeffDist f.toDist k‖ ^ 2 :=
  summable_norm_fourierCoeff_sq_of_memPseudomeasure_two f.mem_pm

/-- Quantitative $\ell^2(\mathbb{Z}^3)$ Fourier bound for $f \in PM^2(\mathbb{T}^3; E)$. -/
theorem Pseudomeasure.tsum_norm_fourierCoeff_sq_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] (f : Pseudomeasure 3 E 2) :
    (∑' k : Fin 3 → ℤ, ‖fourierCoeffDist f.toDist k‖ ^ 2) ≤
      (1 + ∑' k : {k : Fin 3 → ℤ // k ≠ 0}, 1 / ‖intVec k.val‖ ^ 4) * ‖f‖ ^ 2 := by
  classical
  have hsplit := f.summable_norm_fourierCoeff_sq.tsum_eq_add_tsum_ite (0 : Fin 3 → ℤ)
  have h0 := pow_le_pow_left₀ (norm_nonneg _) (Pseudomeasure.norm_fourierCoeff_zero_le_norm f) 2
  have hne_eq : (∑' k : Fin 3 → ℤ, if k = 0 then 0 else ‖fourierCoeffDist f.toDist k‖ ^ 2) =
      ∑' k : {k : Fin 3 → ℤ // k ≠ 0}, ‖fourierCoeffDist f.toDist k.val‖ ^ 2 := by
    rw [tsum_subtype_eq_tsum_ite (fun k : Fin 3 → ℤ ↦ k ≠ 0)
      (fun k ↦ ‖fourierCoeffDist f.toDist k‖ ^ 2)]
    exact tsum_congr fun k ↦ by by_cases hk : k = 0 <;> simp [hk]
  have hne_le : (∑' k : {k : Fin 3 → ℤ // k ≠ 0}, ‖fourierCoeffDist f.toDist k.val‖ ^ 2) ≤
      (∑' k : {k : Fin 3 → ℤ // k ≠ 0}, 1 / ‖intVec k.val‖ ^ 4) * ‖f‖ ^ 2 := by
    rw [← tsum_mul_right]
    refine Summable.tsum_le_tsum (fun k ↦ ?_) (f.summable_norm_fourierCoeff_sq.subtype _)
      (summable_subtype_inv_norm_intVec_pow_four.mul_right (‖f‖ ^ 2))
    have hpos : 0 < ‖intVec k.val‖ := norm_intVec_pos_of_ne_zero k.property
    have hpt : ‖fourierCoeffDist f.toDist k.val‖ ≤ ‖f‖ / ‖intVec k.val‖ ^ 2 := by
      rw [le_div_iff₀ (sq_pos_of_pos hpos), mul_comm]
      simpa [Real.rpow_two] using Pseudomeasure.mul_norm_fourierCoeff_le_norm f k.val
    exact (pow_le_pow_left₀ (norm_nonneg _) hpt 2).trans_eq (by field_simp [hpos.ne'])
  rw [hsplit, hne_eq, add_mul, one_mul]; exact add_le_add h0 hne_le

private def fourierCoeffLp2 (f : Pseudomeasure 3 ℂ 2) : lp (fun _ : Fin 3 → ℤ ↦ ℂ) 2 :=
  ⟨fourierCoeffDist f.toDist, memℓp_gen <| by
    simpa [Real.rpow_two] using f.summable_norm_fourierCoeff_sq⟩

/-- Canonical Plancherel--Riesz--Fischer realization of `f : Pseudomeasure 3 ℂ 2` in $L^2$. -/
def Pseudomeasure.toL2 (f : Pseudomeasure 3 ℂ 2) : Lp ℂ 2 (twoPiHaarMeasure 3) :=
  (twoPiFourierBasis 3).repr.symm (fourierCoeffLp2 f)

@[simp] theorem Pseudomeasure.twoPiFourierBasis_repr_toL2 (f : Pseudomeasure 3 ℂ 2)
    (k : Fin 3 → ℤ) : (twoPiFourierBasis 3).repr f.toL2 k = fourierCoeffDist f.toDist k := by
  rw [Pseudomeasure.toL2, LinearIsometryEquiv.apply_symm_apply]; rfl

/-- Bochner integrability of `f.toL2` on `TwoPiTorus 3` for `f : Pseudomeasure 3 ℂ 2`. -/
theorem Pseudomeasure.integrable_toL2 (f : Pseudomeasure 3 ℂ 2) :
    Integrable f.toL2 (twoPiHaarMeasure 3) := integrable_of_L2 f.toL2

/-- Every `f : Pseudomeasure 3 ℂ 2` is genuinely represented as a distribution by `f.toL2`. -/
@[simp] theorem Pseudomeasure.ofIntegrableFun_toL2 (f : Pseudomeasure 3 ℂ 2)
    (hf : Integrable f.toL2 (twoPiHaarMeasure 3)) :
    PeriodicDist.ofIntegrableFun hf = f.toDist := by
  refine PeriodicDist.ext_fourierCoeff fun k ↦ ?_; rw [fourierCoeffDist_ofIntegrableFun]
  simpa only [smul_eq_mul, ← twoPiFourierBasis_repr] using f.twoPiFourierBasis_repr_toL2 k

/-- Plancherel norm identity for `f : Pseudomeasure 3 ℂ 2`. -/
theorem Pseudomeasure.norm_toL2_sq_eq_tsum (f : Pseudomeasure 3 ℂ 2) :
    ‖f.toL2‖ ^ 2 = ∑' k : Fin 3 → ℤ, ‖fourierCoeffDist f.toDist k‖ ^ 2 := by
  rw [Pseudomeasure.toL2, LinearIsometryEquiv.norm_map]
  simpa [fourierCoeffLp2, Real.rpow_two] using
    lp.norm_rpow_eq_tsum (p := 2) (by simp) (fourierCoeffLp2 f)

/-- Uniqueness of `f.toL2` in `Lp ℂ 2 (twoPiHaarMeasure 3)` representing `f.toDist`. -/
theorem Pseudomeasure.eq_toL2_of_ofIntegrableFun_eq (f : Pseudomeasure 3 ℂ 2)
    {g : Lp ℂ 2 (twoPiHaarMeasure 3)} (hg : Integrable g (twoPiHaarMeasure 3))
    (h : PeriodicDist.ofIntegrableFun hg = f.toDist) : g = f.toL2 := by
  apply (twoPiFourierBasis 3).repr.injective; ext k
  rw [f.twoPiFourierBasis_repr_toL2, twoPiFourierBasis_repr, ← h, fourierCoeffDist_ofIntegrableFun]
  simp [smul_eq_mul]

/-- Pointwise product integrability of `f.toL2 * g.toL2` for `f, g : Pseudomeasure 3 ℂ 2`. -/
theorem Pseudomeasure.integrable_toL2_mul (f g : Pseudomeasure 3 ℂ 2) :
    Integrable (fun x : TwoPiTorus 3 ↦ f.toL2 x * g.toL2 x) (twoPiHaarMeasure 3) :=
  integrable_mul_of_L2 f.toL2 g.toL2

/-- Summability of the discrete Fourier convolution of `f, g : Pseudomeasure 3 ℂ 2`. -/
theorem Pseudomeasure.summable_fourierCoeffDist_mul_sub (f g : Pseudomeasure 3 ℂ 2)
    (k : Fin 3 → ℤ) :
    Summable fun ℓ : Fin 3 → ℤ ↦
      fourierCoeffDist f.toDist ℓ * fourierCoeffDist g.toDist (k - ℓ) := by
  simpa only [f.twoPiFourierBasis_repr_toL2, g.twoPiFourierBasis_repr_toL2] using
    (summable_fourierCoeff_L2_mul_sub f.toL2 g.toL2 k).of_norm

/-- Absolute summability of the discrete Fourier convolution of `f, g : Pseudomeasure 3 ℂ 2`. -/
theorem Pseudomeasure.summable_norm_fourierCoeffDist_mul_sub (f g : Pseudomeasure 3 ℂ 2)
    (k : Fin 3 → ℤ) :
    Summable fun ℓ : Fin 3 → ℤ ↦
      ‖fourierCoeffDist f.toDist ℓ‖ * ‖fourierCoeffDist g.toDist (k - ℓ)‖ := by
  simpa only [norm_mul] using (f.summable_fourierCoeffDist_mul_sub g k).norm

/-- Distributional Fourier coefficients of `f.toL2 * g.toL2` equal discrete convolution. -/
theorem Pseudomeasure.fourierCoeffDist_ofIntegrableFun_toL2_mul (f g : Pseudomeasure 3 ℂ 2)
    (hfg : Integrable (fun x : TwoPiTorus 3 ↦ f.toL2 x * g.toL2 x) (twoPiHaarMeasure 3))
    (k : Fin 3 → ℤ) :
    fourierCoeffDist (PeriodicDist.ofIntegrableFun hfg) k =
      ∑' ℓ : Fin 3 → ℤ, fourierCoeffDist f.toDist ℓ * fourierCoeffDist g.toDist (k - ℓ) := by
  rw [fourierCoeffDist_ofIntegrableFun]
  simpa only [smul_eq_mul, f.twoPiFourierBasis_repr_toL2, g.twoPiFourierBasis_repr_toL2] using
    integral_twoPiChar_neg_mul_mul_eq_tsum f.toL2 g.toL2 k

/-- Canonical $L^2(\mathbb{T}^3)$ realization of `f : ZeroMeanPM 3 ℂ 2`. -/
def ZeroMeanPM.toL2 (f : ZeroMeanPM 3 ℂ 2) : Lp ℂ 2 (twoPiHaarMeasure 3) :=
  f.toPseudomeasure.toL2

theorem ZeroMeanPM.toL2_def (f : ZeroMeanPM 3 ℂ 2) : f.toL2 = f.toPseudomeasure.toL2 := by rfl

/-- Bochner integrability of `f.toL2` on `TwoPiTorus 3` for `f : ZeroMeanPM 3 ℂ 2`. -/
theorem ZeroMeanPM.integrable_toL2 (f : ZeroMeanPM 3 ℂ 2) :
    Integrable f.toL2 (twoPiHaarMeasure 3) := f.toPseudomeasure.integrable_toL2

/-- Every `f : ZeroMeanPM 3 ℂ 2` is genuinely represented as a periodic distribution by `f.toL2`. -/
@[simp] theorem ZeroMeanPM.ofIntegrableFun_toL2 (f : ZeroMeanPM 3 ℂ 2)
    (hf : Integrable f.toL2 (twoPiHaarMeasure 3)) :
    PeriodicDist.ofIntegrableFun hf = f.toDist := f.toPseudomeasure.ofIntegrableFun_toL2 hf

/-- Plancherel norm identity for `f : ZeroMeanPM 3 ℂ 2`. -/
theorem ZeroMeanPM.norm_toL2_sq_eq_tsum (f : ZeroMeanPM 3 ℂ 2) :
    ‖f.toL2‖ ^ 2 = ∑' k : Fin 3 → ℤ, ‖fourierCoeffDist f.toDist k‖ ^ 2 :=
  f.toPseudomeasure.norm_toL2_sq_eq_tsum

/-! ### 4. Bilinear Product and Convective Leray Operators on $PM^2_0(\mathbb{T}^3)$ -/

/-- Coordinate projection `F_i : ZeroMeanPM 3 ℂ a` of `F : ZeroMeanPM 3 (CVec 3) a`. -/
def zeroMeanPMCoord {a : ℝ} (i : Fin 3) (F : ZeroMeanPM 3 (CVec 3) a) : ZeroMeanPM 3 ℂ a where
  toDist := F.toDist.mapCLM (EuclideanSpace.proj i)
  mean_zero := by simp [F.mean_zero]
  mem_pm := by
    obtain ⟨M, hM⟩ := F.mem_pm; refine ⟨M, ?_⟩
    rintro _ ⟨k, rfl⟩; dsimp only; rw [fourierCoeffDist_mapCLM]
    exact (mul_le_mul_of_nonneg_left (PiLp.norm_apply_le (fourierCoeffDist F.toDist k) i)
      (Real.rpow_nonneg (norm_nonneg (intVec k)) a)).trans (hM ⟨k, rfl⟩)

theorem zeroMeanPMCoord_def {a : ℝ} (i : Fin 3) (F : ZeroMeanPM 3 (CVec 3) a) :
    (zeroMeanPMCoord i F).toDist = F.toDist.mapCLM (EuclideanSpace.proj i) := by rfl

@[simp] theorem toDist_zeroMeanPMCoord {a : ℝ} (i : Fin 3) (F : ZeroMeanPM 3 (CVec 3) a) :
    (zeroMeanPMCoord i F).toDist = F.toDist.mapCLM (EuclideanSpace.proj i) := by rfl

@[grind =] theorem fourierCoeffDist_zeroMeanPMCoord {a : ℝ} (i : Fin 3)
    (F : ZeroMeanPM 3 (CVec 3) a) (k : Fin 3 → ℤ) :
    fourierCoeffDist (zeroMeanPMCoord i F).toDist k = (fourierCoeffDist F.toDist k).ofLp i := by rfl

@[simp] theorem zeroMeanPMCoord_zero {a : ℝ} (i : Fin 3) :
    zeroMeanPMCoord i (0 : ZeroMeanPM 3 (CVec 3) a) = 0 := by
  ext1; exact PeriodicDist.ext_fourierCoeff fun _ ↦ by simp

@[simp] theorem zeroMeanPMCoord_add {a : ℝ} (i : Fin 3) (F G : ZeroMeanPM 3 (CVec 3) a) :
    zeroMeanPMCoord i (F + G) = zeroMeanPMCoord i F + zeroMeanPMCoord i G := by
  ext1; exact PeriodicDist.ext_fourierCoeff fun _ ↦ by simp

@[simp] theorem zeroMeanPMCoord_sub {a : ℝ} (i : Fin 3) (F G : ZeroMeanPM 3 (CVec 3) a) :
    zeroMeanPMCoord i (F - G) = zeroMeanPMCoord i F - zeroMeanPMCoord i G := by
  ext1; exact PeriodicDist.ext_fourierCoeff fun _ ↦ by simp

/-- Coordinate projection on `ZeroMeanPM 3 (CVec 3) a` is norm-nonexpansive. -/
theorem norm_zeroMeanPMCoord_le {a : ℝ} (i : Fin 3) (F : ZeroMeanPM 3 (CVec 3) a) :
    ‖zeroMeanPMCoord i F‖ ≤ ‖F‖ :=
  (norm_zeroMeanPM_le_iff (norm_nonneg F)).2 fun k hk ↦ by
    rw [fourierCoeffDist_zeroMeanPMCoord]
    exact (mul_le_mul_of_nonneg_left (PiLp.norm_apply_le (fourierCoeffDist F.toDist k) i)
      (Real.rpow_nonneg (norm_nonneg (intVec k)) a)).trans (mul_norm_fourierCoeff_le_norm F hk)

/-- Periodic distribution represented by the $L^1(\mathbb{T}^3)$ pointwise product `f.toL2 * g.toL2`
of `f, g : ZeroMeanPM 3 ℂ 2`. -/
def pmTwoProductDist (f g : ZeroMeanPM 3 ℂ 2) : PeriodicDist 3 ℂ :=
  PeriodicDist.ofIntegrableFun
    (Pseudomeasure.integrable_toL2_mul f.toPseudomeasure g.toPseudomeasure)

theorem pmTwoProductDist_def (f g : ZeroMeanPM 3 ℂ 2) :
    pmTwoProductDist f g = PeriodicDist.ofIntegrableFun
      (Pseudomeasure.integrable_toL2_mul f.toPseudomeasure g.toPseudomeasure) := by rfl

@[simp, grind =] theorem fourierCoeffDist_pmTwoProductDist (f g : ZeroMeanPM 3 ℂ 2)
    (k : Fin 3 → ℤ) :
    fourierCoeffDist (pmTwoProductDist f g) k =
      ∑' ℓ : Fin 3 → ℤ, fourierCoeffDist f.toDist ℓ * fourierCoeffDist g.toDist (k - ℓ) :=
  Pseudomeasure.fourierCoeffDist_ofIntegrableFun_toL2_mul f.toPseudomeasure g.toPseudomeasure _ k

@[simp] theorem pmTwoProductDist_zero_left (g : ZeroMeanPM 3 ℂ 2) :
    pmTwoProductDist 0 g = 0 := PeriodicDist.ext_fourierCoeff fun _ ↦ by simp

@[simp] theorem pmTwoProductDist_zero_right (f : ZeroMeanPM 3 ℂ 2) :
    pmTwoProductDist f 0 = 0 := PeriodicDist.ext_fourierCoeff fun _ ↦ by simp

theorem pmTwoProductDist_add_left (f₁ f₂ g : ZeroMeanPM 3 ℂ 2) :
    pmTwoProductDist (f₁ + f₂) g = pmTwoProductDist f₁ g + pmTwoProductDist f₂ g :=
  PeriodicDist.ext_fourierCoeff fun k ↦ by
    simp only [fourierCoeffDist_pmTwoProductDist, ZeroMeanPM.toDist_add, fourierCoeffDist_add,
      add_mul]
    exact (f₁.toPseudomeasure.summable_fourierCoeffDist_mul_sub g.toPseudomeasure k).tsum_add
      (f₂.toPseudomeasure.summable_fourierCoeffDist_mul_sub g.toPseudomeasure k)

theorem pmTwoProductDist_add_right (f g₁ g₂ : ZeroMeanPM 3 ℂ 2) :
    pmTwoProductDist f (g₁ + g₂) = pmTwoProductDist f g₁ + pmTwoProductDist f g₂ :=
  PeriodicDist.ext_fourierCoeff fun k ↦ by
    simp only [fourierCoeffDist_pmTwoProductDist, ZeroMeanPM.toDist_add, fourierCoeffDist_add,
      mul_add]
    exact (f.toPseudomeasure.summable_fourierCoeffDist_mul_sub g₁.toPseudomeasure k).tsum_add
      (f.toPseudomeasure.summable_fourierCoeffDist_mul_sub g₂.toPseudomeasure k)

theorem pmTwoProductDist_sub_left (f₁ f₂ g : ZeroMeanPM 3 ℂ 2) :
    pmTwoProductDist (f₁ - f₂) g = pmTwoProductDist f₁ g - pmTwoProductDist f₂ g :=
  PeriodicDist.ext_fourierCoeff fun k ↦ by
    simp only [fourierCoeffDist_pmTwoProductDist, ZeroMeanPM.toDist_sub, fourierCoeffDist_sub,
      sub_mul]
    exact (f₁.toPseudomeasure.summable_fourierCoeffDist_mul_sub g.toPseudomeasure k).tsum_sub
      (f₂.toPseudomeasure.summable_fourierCoeffDist_mul_sub g.toPseudomeasure k)

theorem pmTwoProductDist_sub_right (f g₁ g₂ : ZeroMeanPM 3 ℂ 2) :
    pmTwoProductDist f (g₁ - g₂) = pmTwoProductDist f g₁ - pmTwoProductDist f g₂ :=
  PeriodicDist.ext_fourierCoeff fun k ↦ by
    simp only [fourierCoeffDist_pmTwoProductDist, ZeroMeanPM.toDist_sub, fourierCoeffDist_sub,
      mul_sub]
    exact (f.toPseudomeasure.summable_fourierCoeffDist_mul_sub g₁.toPseudomeasure k).tsum_sub
      (f.toPseudomeasure.summable_fourierCoeffDist_mul_sub g₂.toPseudomeasure k)

/-- Absolute summability of the punctured convolution series for `f, g : ZeroMeanPM 3 ℂ 2`. -/
theorem summable_norm_fourierCoeffDist_mul_sub_subtype (f g : ZeroMeanPM 3 ℂ 2) (k : Fin 3 → ℤ) :
    Summable fun ℓ : {ℓ : Fin 3 → ℤ // ℓ ≠ 0 ∧ ℓ ≠ k} ↦
      ‖fourierCoeffDist f.toDist ℓ.val‖ * ‖fourierCoeffDist g.toDist (k - ℓ.val)‖ :=
  (f.toPseudomeasure.summable_norm_fourierCoeffDist_mul_sub g.toPseudomeasure k).subtype _

/-- Punctured discrete convolution formula for `fourierCoeffDist (pmTwoProductDist f g) k`. -/
theorem fourierCoeffDist_pmTwoProductDist_eq_tsum_subtype (f g : ZeroMeanPM 3 ℂ 2)
    (k : Fin 3 → ℤ) :
    fourierCoeffDist (pmTwoProductDist f g) k =
      ∑' ℓ : {ℓ : Fin 3 → ℤ // ℓ ≠ 0 ∧ ℓ ≠ k},
        fourierCoeffDist f.toDist ℓ.val * fourierCoeffDist g.toDist (k - ℓ.val) := by
  rw [fourierCoeffDist_pmTwoProductDist, tsum_subtype_eq_tsum_ite
    (fun ℓ : Fin 3 → ℤ ↦ ℓ ≠ 0 ∧ ℓ ≠ k)
    (fun ℓ ↦ fourierCoeffDist f.toDist ℓ * fourierCoeffDist g.toDist (k - ℓ))]
  refine tsum_congr fun ℓ ↦ ?_
  by_cases h0 : ℓ = 0
  · subst h0; simp [f.mean_zero]
  · by_cases hk : ℓ = k
    · subst hk; simp [g.mean_zero]
    · simp [h0, hk]

private theorem norm_pmTwoProductDist_le_tsum (f g : ZeroMeanPM 3 ℂ 2) (k : Fin 3 → ℤ) :
    ‖fourierCoeffDist (pmTwoProductDist f g) k‖ ≤
      ∑' ℓ : {ℓ : Fin 3 → ℤ // ℓ ≠ 0 ∧ ℓ ≠ k},
        ‖fourierCoeffDist f.toDist ℓ.val‖ * ‖fourierCoeffDist g.toDist (k - ℓ.val)‖ := by
  rw [fourierCoeffDist_pmTwoProductDist_eq_tsum_subtype]
  have hsn : Summable fun ℓ : {ℓ : Fin 3 → ℤ // ℓ ≠ 0 ∧ ℓ ≠ k} ↦
      ‖fourierCoeffDist f.toDist ℓ.val * fourierCoeffDist g.toDist (k - ℓ.val)‖ :=
    (summable_norm_fourierCoeffDist_mul_sub_subtype f g k).congr fun _ ↦ (norm_mul _ _).symm
  exact (norm_tsum_le_tsum_norm hsn).trans_eq (tsum_congr fun _ ↦ norm_mul _ _)

private theorem tsum_norm_fourierCoeffDist_mul_sub_subtype_le (f g : ZeroMeanPM 3 ℂ 2)
    {k : Fin 3 → ℤ} (hk : k ≠ 0) :
    (∑' ℓ : {ℓ : Fin 3 → ℤ // ℓ ≠ 0 ∧ ℓ ≠ k},
      ‖fourierCoeffDist f.toDist ℓ.val‖ * ‖fourierCoeffDist g.toDist (k - ℓ.val)‖) ≤
    latticeConvThreeConst / ‖intVec k‖ * ‖f‖ * ‖g‖ := by
  have hle := Summable.tsum_le_tsum (fun ℓ ↦ by
      have hℓ0 : ℓ.val ≠ 0 := ℓ.property.1
      have hkℓ0 : k - ℓ.val ≠ 0 := sub_ne_zero.2 ℓ.property.2.symm
      have hp1 : 0 < ‖intVec ℓ.val‖ ^ 2 := sq_pos_of_pos (norm_intVec_pos_of_ne_zero hℓ0)
      have hp2 : 0 < ‖intVec (k - ℓ.val)‖ ^ 2 := sq_pos_of_pos (norm_intVec_pos_of_ne_zero hkℓ0)
      have hfℓ : ‖fourierCoeffDist f.toDist ℓ.val‖ ≤ ‖f‖ / ‖intVec ℓ.val‖ ^ 2 := by
        rw [le_div_iff₀ hp1, mul_comm, ← Real.rpow_two]; exact mul_norm_fourierCoeff_le_norm f hℓ0
      have hgℓ : ‖fourierCoeffDist g.toDist (k - ℓ.val)‖ ≤ ‖g‖ / ‖intVec (k - ℓ.val)‖ ^ 2 := by
        rw [le_div_iff₀ hp2, mul_comm, ← Real.rpow_two]; exact mul_norm_fourierCoeff_le_norm g hkℓ0
      exact (mul_le_mul hfℓ hgℓ (norm_nonneg _) (by positivity)).trans_eq (by ring))
    (summable_norm_fourierCoeffDist_mul_sub_subtype f g k)
    ((summable_inv_norm_intVec_sq_mul_sub_sq k).mul_left (‖f‖ * ‖g‖))
  exact (hle.trans_eq tsum_mul_left).trans
    ((mul_le_mul_of_nonneg_left (tsum_inv_norm_intVec_sq_mul_sub_sq_le hk)
      (by positivity)).trans_eq (by ring))

/-- **Zero-mean bilinear $PM^2_0 \times PM^2_0 \to PM^1_0$ Fourier bound** for `k ≠ 0`. -/
theorem norm_fourierCoeffDist_pmTwoProductDist_le (f g : ZeroMeanPM 3 ℂ 2) {k : Fin 3 → ℤ}
    (hk : k ≠ 0) :
    ‖fourierCoeffDist (pmTwoProductDist f g) k‖ ≤
      latticeConvThreeConst / ‖intVec k‖ * ‖f‖ * ‖g‖ :=
  (norm_pmTwoProductDist_le_tsum f g k).trans (tsum_norm_fourierCoeffDist_mul_sub_subtype_le f g hk)

/-- Zero-mean projection of `pmTwoProductDist f g` into `ZeroMeanPM 3 ℂ 1`. -/
def pmTwoProductZeroMean (f g : ZeroMeanPM 3 ℂ 2) : ZeroMeanPM 3 ℂ 1 :=
  ZeroMeanPM.ofBoundedCoeffs (M := latticeConvThreeConst * ‖f‖ * ‖g‖) zero_le_one
    (fun k ↦ if k = 0 then 0 else fourierCoeffDist (pmTwoProductDist f g) k) (by simp)
    fun k hk ↦ by
      simp only [hk, ↓reduceIte, Real.rpow_one]
      have hk_pos : 0 < ‖intVec k‖ := norm_intVec_pos_of_ne_zero hk
      exact (mul_le_mul_of_nonneg_left (norm_fourierCoeffDist_pmTwoProductDist_le f g hk)
        hk_pos.le).trans_eq (by field_simp [hk_pos.ne'])

/-- Norm bound `‖pmTwoProductZeroMean f g‖ ≤ latticeConvThreeConst * ‖f‖ * ‖g‖`. -/
theorem norm_pmTwoProductZeroMean_le (f g : ZeroMeanPM 3 ℂ 2) :
    ‖pmTwoProductZeroMean f g‖ ≤ latticeConvThreeConst * ‖f‖ * ‖g‖ := by
  rw [pmTwoProductZeroMean]
  exact ZeroMeanPM.norm_ofBoundedCoeffs_le zero_le_one
    (mul_nonneg (mul_nonneg latticeConvThreeConst_pos.le (norm_nonneg f)) (norm_nonneg g)) _ _ _

/-- Assembly of $m$ scalar periodic distributions into `PeriodicDist d (CVec m)`. -/
def periodicVecOfCoords {d m : ℕ} (u : Fin m → PeriodicDist d ℂ) : PeriodicDist d (CVec m) :=
  ∑ i : Fin m, (u i).mapCLM ((ContinuousLinearMap.id ℂ ℂ).smulRight (EuclideanSpace.single i 1))

theorem periodicVecOfCoords_def {d m : ℕ} (u : Fin m → PeriodicDist d ℂ) :
    periodicVecOfCoords u = ∑ i : Fin m,
      (u i).mapCLM ((ContinuousLinearMap.id ℂ ℂ).smulRight (EuclideanSpace.single i 1)) := by rfl

@[simp, grind =] theorem periodicVecOfCoords_apply_ofLp {d m : ℕ} (u : Fin m → PeriodicDist d ℂ)
    (φ : SmoothTwoPiFun d) (i : Fin m) :
    (periodicVecOfCoords u φ).ofLp i = u i φ := by
  change EuclideanSpace.proj i (periodicVecOfCoords u φ) = u i φ
  rw [periodicVecOfCoords_def, PeriodicDist.sum_apply, map_sum,
    Finset.sum_eq_single i (fun r _ hr ↦ ?_) (by simp)]
  · change (u i φ • EuclideanSpace.single i (1 : ℂ)).ofLp i = u i φ; simp
  · change (u r φ • EuclideanSpace.single r (1 : ℂ)).ofLp i = 0; simp [hr.symm]

@[simp, grind =] theorem fourierCoeffDist_periodicVecOfCoords_ofLp {d m : ℕ}
    (u : Fin m → PeriodicDist d ℂ) (k : Fin d → ℤ) (i : Fin m) :
    (fourierCoeffDist (periodicVecOfCoords u) k).ofLp i = fourierCoeffDist (u i) k :=
  periodicVecOfCoords_apply_ofLp u (twoPiCharSmooth (-k)) i

/-- Distributional tensor divergence $\mathrm{div}(F \otimes G)$ on `ZeroMeanPM 3 (CVec 3) 2`,
with $m$-th coordinate $\sum_{j=1}^3 \partial_j (F_m G_j)$. -/
def pmTwoTensorDiv (F G : ZeroMeanPM 3 (CVec 3) 2) : PeriodicDist 3 (CVec 3) :=
  periodicVecOfCoords fun m : Fin 3 ↦
    ∑ j : Fin 3,
      periodicPartialDeriv j (pmTwoProductDist (zeroMeanPMCoord m F) (zeroMeanPMCoord j G))

theorem pmTwoTensorDiv_def (F G : ZeroMeanPM 3 (CVec 3) 2) :
    pmTwoTensorDiv F G = periodicVecOfCoords fun m : Fin 3 ↦
      ∑ j : Fin 3,
        periodicPartialDeriv j (pmTwoProductDist (zeroMeanPMCoord m F) (zeroMeanPMCoord j G)) := by
  rfl

@[simp] theorem fourierCoeffDist_pmTwoTensorDiv_ofLp (F G : ZeroMeanPM 3 (CVec 3) 2)
    (k : Fin 3 → ℤ) (m : Fin 3) :
    (fourierCoeffDist (pmTwoTensorDiv F G) k).ofLp m =
      I * ∑ j : Fin 3, (k j : ℂ) *
        fourierCoeffDist (pmTwoProductDist (zeroMeanPMCoord m F) (zeroMeanPMCoord j G)) k := by
  rw [pmTwoTensorDiv_def, fourierCoeffDist_periodicVecOfCoords_ofLp, fourierCoeffDist_sum,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [fourierCoeffDist_periodicPartialDeriv, fourierCoeffDist_pmTwoProductDist, smul_eq_mul,
      mul_assoc]

/-- **Divergence-free convective Leray operator** $\mathbb{P}\,\mathrm{div}(F \otimes G)$ on
`ZeroMeanPM 3 (CVec 3) 2`, constructed genuinely as `periodicLerayProj (pmTwoTensorDiv F G)`. -/
def pmTwoConvectiveLeray (F G : ZeroMeanPM 3 (CVec 3) 2) : PeriodicDist 3 (CVec 3) :=
  periodicLerayProj (pmTwoTensorDiv F G)

theorem pmTwoConvectiveLeray_def (F G : ZeroMeanPM 3 (CVec 3) 2) :
    pmTwoConvectiveLeray F G = periodicLerayProj (pmTwoTensorDiv F G) := by rfl

@[simp] theorem fourierCoeffDist_pmTwoConvectiveLeray_zero (F G : ZeroMeanPM 3 (CVec 3) 2) :
    fourierCoeffDist (pmTwoConvectiveLeray F G) 0 = 0 := by simp [pmTwoConvectiveLeray_def]

@[simp] theorem pmTwoConvectiveLeray_zero_left (G : ZeroMeanPM 3 (CVec 3) 2) :
    pmTwoConvectiveLeray 0 G = 0 :=
  PeriodicDist.ext_fourierCoeff fun k ↦ by
    rw [pmTwoConvectiveLeray_def, fourierCoeffDist_periodicLerayProj, fourierCoeffDist_zero]
    convert map_zero (periodicLeraySymbol k); ext m; simp

@[simp] theorem pmTwoConvectiveLeray_zero_right (F : ZeroMeanPM 3 (CVec 3) 2) :
    pmTwoConvectiveLeray F 0 = 0 :=
  PeriodicDist.ext_fourierCoeff fun k ↦ by
    rw [pmTwoConvectiveLeray_def, fourierCoeffDist_periodicLerayProj, fourierCoeffDist_zero]
    convert map_zero (periodicLeraySymbol k); ext m; simp

theorem pmTwoConvectiveLeray_add_left (F₁ F₂ G : ZeroMeanPM 3 (CVec 3) 2) :
    pmTwoConvectiveLeray (F₁ + F₂) G =
      pmTwoConvectiveLeray F₁ G + pmTwoConvectiveLeray F₂ G :=
  PeriodicDist.ext_fourierCoeff fun k ↦ by
    simp only [pmTwoConvectiveLeray_def, fourierCoeffDist_add, fourierCoeffDist_periodicLerayProj,
      ← map_add]; congr 1; ext m
    simp only [PiLp.add_apply, fourierCoeffDist_pmTwoTensorDiv_ofLp, zeroMeanPMCoord_add,
      pmTwoProductDist_add_left, fourierCoeffDist_add, mul_add, Finset.sum_add_distrib]

theorem pmTwoConvectiveLeray_add_right (F G₁ G₂ : ZeroMeanPM 3 (CVec 3) 2) :
    pmTwoConvectiveLeray F (G₁ + G₂) =
      pmTwoConvectiveLeray F G₁ + pmTwoConvectiveLeray F G₂ :=
  PeriodicDist.ext_fourierCoeff fun k ↦ by
    simp only [pmTwoConvectiveLeray_def, fourierCoeffDist_add, fourierCoeffDist_periodicLerayProj,
      ← map_add]; congr 1; ext m
    simp only [PiLp.add_apply, fourierCoeffDist_pmTwoTensorDiv_ofLp, zeroMeanPMCoord_add,
      pmTwoProductDist_add_right, fourierCoeffDist_add, mul_add, Finset.sum_add_distrib]

theorem pmTwoConvectiveLeray_sub_left (F₁ F₂ G : ZeroMeanPM 3 (CVec 3) 2) :
    pmTwoConvectiveLeray (F₁ - F₂) G =
      pmTwoConvectiveLeray F₁ G - pmTwoConvectiveLeray F₂ G :=
  PeriodicDist.ext_fourierCoeff fun k ↦ by
    simp only [pmTwoConvectiveLeray_def, fourierCoeffDist_sub, fourierCoeffDist_periodicLerayProj,
      ← map_sub]; congr 1; ext m
    simp only [PiLp.sub_apply, fourierCoeffDist_pmTwoTensorDiv_ofLp, zeroMeanPMCoord_sub,
      pmTwoProductDist_sub_left, fourierCoeffDist_sub, mul_sub, Finset.sum_sub_distrib]

theorem pmTwoConvectiveLeray_sub_right (F G₁ G₂ : ZeroMeanPM 3 (CVec 3) 2) :
    pmTwoConvectiveLeray F (G₁ - G₂) =
      pmTwoConvectiveLeray F G₁ - pmTwoConvectiveLeray F G₂ :=
  PeriodicDist.ext_fourierCoeff fun k ↦ by
    simp only [pmTwoConvectiveLeray_def, fourierCoeffDist_sub, fourierCoeffDist_periodicLerayProj,
      ← map_sub]; congr 1; ext m
    simp only [PiLp.sub_apply, fourierCoeffDist_pmTwoTensorDiv_ofLp, zeroMeanPMCoord_sub,
      pmTwoProductDist_sub_right, fourierCoeffDist_sub, mul_sub, Finset.sum_sub_distrib]

/-- Exact nonzero-frequency Fourier formula for `pmTwoConvectiveLeray F G` in `CVec 3`. -/
theorem fourierCoeffDist_pmTwoConvectiveLeray_of_ne_zero (F G : ZeroMeanPM 3 (CVec 3) 2)
    {k : Fin 3 → ℤ} (hk : k ≠ 0) :
    fourierCoeffDist (pmTwoConvectiveLeray F G) k =
      I • WithLp.toLp 2 fun m : Fin 3 ↦
        (∑ j : Fin 3, (k j : ℂ) *
            fourierCoeffDist (pmTwoProductDist (zeroMeanPMCoord m F) (zeroMeanPMCoord j G)) k) -
          ∑ i : Fin 3, ∑ j : Fin 3,
            ((k m : ℂ) * (k i : ℂ) * (k j : ℂ) / (‖intVec k‖ ^ 2 : ℂ)) *
              fourierCoeffDist (pmTwoProductDist (zeroMeanPMCoord i F)
                (zeroMeanPMCoord j G)) k := by
  rw [pmTwoConvectiveLeray_def, fourierCoeffDist_periodicLerayProj,
    periodicLeraySymbol_of_ne_zero hk]; ext m
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, fourierCoeffDist_pmTwoTensorDiv_ofLp,
    mul_sub]
  congr 1; simp only [Fin.sum_univ_three, div_eq_mul_inv]; ring

/-- Coordinate evaluation of `fourierCoeffDist (pmTwoConvectiveLeray F G) k` for `k ≠ 0`. -/
theorem fourierCoeffDist_pmTwoConvectiveLeray_apply_of_ne_zero (F G : ZeroMeanPM 3 (CVec 3) 2)
    {k : Fin 3 → ℤ} (hk : k ≠ 0) (m : Fin 3) :
    (fourierCoeffDist (pmTwoConvectiveLeray F G) k).ofLp m =
      I * ((∑ j : Fin 3, (k j : ℂ) *
          fourierCoeffDist (pmTwoProductDist (zeroMeanPMCoord m F) (zeroMeanPMCoord j G)) k) -
        ∑ i : Fin 3, ∑ j : Fin 3,
          ((k m : ℂ) * (k i : ℂ) * (k j : ℂ) / (‖intVec k‖ ^ 2 : ℂ)) *
            fourierCoeffDist (pmTwoProductDist (zeroMeanPMCoord i F) (zeroMeanPMCoord j G)) k) := by
  rw [fourierCoeffDist_pmTwoConvectiveLeray_of_ne_zero F G hk, PiLp.smul_apply, smul_eq_mul]

/-- **Reality preservation for `pmTwoConvectiveLeray`**: if `F` and `G` satisfy `IsRealVecDist`,
then so does `pmTwoConvectiveLeray F G`. -/
theorem isRealVecDist_pmTwoConvectiveLeray {F G : ZeroMeanPM 3 (CVec 3) 2}
    (hF : IsRealVecDist F.toDist) (hG : IsRealVecDist G.toDist) :
    IsRealVecDist (pmTwoConvectiveLeray F G) := by
  rw [pmTwoConvectiveLeray_def]; refine isRealVecDist_periodicLerayProj fun k m ↦ ?_
  have hprod (j : Fin 3) :
      fourierCoeffDist (pmTwoProductDist (zeroMeanPMCoord m F) (zeroMeanPMCoord j G)) (-k) =
        conj (fourierCoeffDist (pmTwoProductDist (zeroMeanPMCoord m F)
          (zeroMeanPMCoord j G)) k) := by
    rw [fourierCoeffDist_pmTwoProductDist, fourierCoeffDist_pmTwoProductDist]
    change (∑' ℓ : Fin 3 → ℤ, _) = Complex.conjCLE (∑' ℓ : Fin 3 → ℤ, _)
    rw [Complex.conjCLE.map_tsum, ← (Equiv.neg (Fin 3 → ℤ)).tsum_eq]; refine tsum_congr fun ℓ ↦ ?_
    have hsub : -k - -ℓ = -(k - ℓ) := by abel
    simp only [Equiv.neg_apply, Complex.conjCLE_apply, fourierCoeffDist_zeroMeanPMCoord, hsub,
      hF ℓ m, hG (k - ℓ) j, map_mul]
  rw [fourierCoeffDist_pmTwoTensorDiv_ofLp, fourierCoeffDist_pmTwoTensorDiv_ofLp]
  simp only [Pi.neg_apply, Int.cast_neg, hprod, map_mul, conj_I, map_sum, map_intCast,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- **Divergence-freeness of `pmTwoConvectiveLeray`**. -/
theorem isDivergenceFree_pmTwoConvectiveLeray (F G : ZeroMeanPM 3 (CVec 3) 2) :
    IsDivergenceFree (pmTwoConvectiveLeray F G) := isDivergenceFree_periodicLerayProj _

/-- Summability of the coordinatewise punctured discrete convolution of Euclidean component norms
for `F, G : ZeroMeanPM 3 (CVec 3) 2`. -/
theorem summable_norm_ofLp_fourierCoeffDist_mul_sub (F G : ZeroMeanPM 3 (CVec 3) 2)
    (i j : Fin 3) (k : Fin 3 → ℤ) :
    Summable fun ℓ : {ℓ : Fin 3 → ℤ // ℓ ≠ 0 ∧ ℓ ≠ k} ↦
      ‖(fourierCoeffDist F.toDist ℓ.val).ofLp i‖ *
        ‖(fourierCoeffDist G.toDist (k - ℓ.val)).ofLp j‖ :=
  summable_norm_fourierCoeffDist_mul_sub_subtype (zeroMeanPMCoord i F) (zeroMeanPMCoord j G) k

/-- **Pointwise Euclidean mode bound for `pmTwoConvectiveLeray`** in terms of the punctured
coordinatewise discrete convolutions of `F` and `G`. -/
theorem norm_fourierCoeffDist_pmTwoConvectiveLeray_le (F G : ZeroMeanPM 3 (CVec 3) 2)
    (k : Fin 3 → ℤ) :
    ‖fourierCoeffDist (pmTwoConvectiveLeray F G) k‖ ≤
      2 * ‖intVec k‖ * ∑ i : Fin 3, ∑ j : Fin 3,
        ∑' ℓ : {ℓ : Fin 3 → ℤ // ℓ ≠ 0 ∧ ℓ ≠ k},
          ‖(fourierCoeffDist F.toDist ℓ.val).ofLp i‖ *
            ‖(fourierCoeffDist G.toDist (k - ℓ.val)).ofLp j‖ := by
  rw [pmTwoConvectiveLeray_def, fourierCoeffDist_periodicLerayProj]
  set w := fourierCoeffDist (pmTwoTensorDiv F G) k
  have hl1 : ‖w‖ ≤ ∑ i : Fin 3, ‖w.ofLp i‖ := by
    have hsq : ‖w‖ ^ 2 ≤ (∑ i : Fin 3, ‖w.ofLp i‖) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_three]
      nlinarith [norm_nonneg (w.ofLp 0), norm_nonneg (w.ofLp 1), norm_nonneg (w.ofLp 2)]
    exact (abs_le_of_sq_le_sq' hsq (Finset.sum_nonneg fun i _ ↦ norm_nonneg _)).2
  have hcoord (i : Fin 3) : ‖w.ofLp i‖ ≤ ‖intVec k‖ * ∑ j : Fin 3,
      ∑' ℓ : {ℓ : Fin 3 → ℤ // ℓ ≠ 0 ∧ ℓ ≠ k},
        ‖(fourierCoeffDist F.toDist ℓ.val).ofLp i‖ *
          ‖(fourierCoeffDist G.toDist (k - ℓ.val)).ofLp j‖ := by
    rw [show w.ofLp i = (fourierCoeffDist (pmTwoTensorDiv F G) k).ofLp i from rfl,
      fourierCoeffDist_pmTwoTensorDiv_ofLp, norm_mul, norm_I, one_mul, Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    rw [norm_mul, Complex.norm_intCast, ← Int.norm_eq_abs]
    have hkj : ‖k j‖ ≤ ‖intVec k‖ := (norm_le_pi_norm k j).trans (norm_pi_le_norm_intVec k)
    have htsum := norm_pmTwoProductDist_le_tsum (zeroMeanPMCoord i F) (zeroMeanPMCoord j G) k
    simpa only [fourierCoeffDist_zeroMeanPMCoord] using
      mul_le_mul hkj htsum (norm_nonneg _) (norm_nonneg (intVec k))
  have hnonneg : 0 ≤ ‖intVec k‖ * ∑ i : Fin 3, ∑ j : Fin 3,
      ∑' ℓ : {ℓ : Fin 3 → ℤ // ℓ ≠ 0 ∧ ℓ ≠ k},
        ‖(fourierCoeffDist F.toDist ℓ.val).ofLp i‖ *
          ‖(fourierCoeffDist G.toDist (k - ℓ.val)).ofLp j‖ :=
    mul_nonneg (norm_nonneg _) (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      tsum_nonneg fun _ ↦ by positivity)
  exact (((norm_periodicLeraySymbol_apply_le k w).trans hl1).trans
    ((Finset.sum_le_sum fun i _ ↦ hcoord i).trans_eq (Finset.mul_sum _ _ _).symm)).trans
    (by linarith)

/-- Uniform $PM^0_0(\mathbb{T}^3; \mathbb{C}^3)$ Fourier bound for `pmTwoConvectiveLeray`:
`‖fourierCoeffDist (pmTwoConvectiveLeray F G) k‖ ≤ 18 * latticeConvThreeConst * ‖F‖ * ‖G‖`. -/
theorem norm_fourierCoeffDist_pmTwoConvectiveLeray_le_mul_norm
    (F G : ZeroMeanPM 3 (CVec 3) 2) (k : Fin 3 → ℤ) :
    ‖fourierCoeffDist (pmTwoConvectiveLeray F G) k‖ ≤
      18 * latticeConvThreeConst * ‖F‖ * ‖G‖ := by
  by_cases hk : k = 0
  · subst hk; rw [fourierCoeffDist_pmTwoConvectiveLeray_zero, norm_zero]
    exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity) latticeConvThreeConst_pos.le)
      (norm_nonneg F)) (norm_nonneg G)
  have hk_pos : 0 < ‖intVec k‖ := norm_intVec_pos_of_ne_zero hk
  have hij (i j : Fin 3) :
      (∑' ℓ : {ℓ : Fin 3 → ℤ // ℓ ≠ 0 ∧ ℓ ≠ k},
        ‖(fourierCoeffDist F.toDist ℓ.val).ofLp i‖ *
          ‖(fourierCoeffDist G.toDist (k - ℓ.val)).ofLp j‖) ≤
        latticeConvThreeConst / ‖intVec k‖ * ‖F‖ * ‖G‖ := by
    have h1 := tsum_norm_fourierCoeffDist_mul_sub_subtype_le
      (zeroMeanPMCoord i F) (zeroMeanPMCoord j G) hk
    have hdiv_nn := div_nonneg latticeConvThreeConst_pos.le hk_pos.le
    simpa only [fourierCoeffDist_zeroMeanPMCoord] using h1.trans <|
      mul_le_mul (mul_le_mul_of_nonneg_left (norm_zeroMeanPMCoord_le i F) hdiv_nn)
        (norm_zeroMeanPMCoord_le j G) (norm_nonneg _) (mul_nonneg hdiv_nn (norm_nonneg F))
  refine (norm_fourierCoeffDist_pmTwoConvectiveLeray_le F G k).trans ?_
  refine (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hij i j) (by positivity)).trans_eq ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hk_pos.ne']; ring

end Fourier
