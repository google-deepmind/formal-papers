module

public import PaperLib.Algebra.MVAlgebra.Free

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Integer Affine Truncations and Piecewise-Linear Łojasiewicz Zero-Locus Bounds

This module proves that every unit-interval truncation `h.sharp` of an integer affine linear form
`h : McNaughton.IntAffineForm n` is realized by an element of the free MV-algebra
`MVAlgebra.FreeMVAlgebra (Fin n)`, and establishes the piecewise-linear Łojasiewicz zero-locus
bound `Z(f) ⊆ Z(g) ↔ ∃ m : ℕ, mvLe g (mvNSMul m f)` via affine Farkas' lemma on rational
polyhedral linearity cells.

## Main declarations

- `McNaughton.IntAffineForm.exists_freeMV_evalCube_eq_sharp`,
  `McNaughton.IntAffineForm.ofSharp_mem_range_toMcNaughtonFun`: every truncated integer affine form
  `h.sharp` lies in the image of `FreeMVAlgebra.toMcNaughtonFun n`.
- `MVAlgebra.FreeMVAlgebra.exists_mvLe_mvNSMul_of_zeroLocus_subset`,
  `MVAlgebra.FreeMVAlgebra.zeroLocus_subset_iff_exists_mvLe_mvNSMul`: piecewise-linear Łojasiewicz
  zero-locus characterization `Z(f) ⊆ Z(g) ↔ ∃ m, mvLe g (mvNSMul m f)`.
-/

@[expose] public section

open McNaughton

/-! ### Section 1: Truncated Integer Affine Forms Lie in the Free MV-Algebra -/

section AffineFormRealization

/-- Łukasiewicz decomposition identity for unit-interval truncations: for all `r, t : ℝ` with
`0 ≤ t ≤ 1`, `clamp01 (r + t) = min (clamp01 r + max (clamp01 (r + 1) + t - 1) 0) 1`. -/
private lemma sharp_add_unit_eq (r t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    max 0 (min 1 (r + t)) =
      min (max 0 (min 1 r) + max ((max 0 (min 1 (r + 1)) + t) - 1) 0) 1 := by
  rcases le_total r (-1) with hr1 | hr1
  · have hrt : r + t ≤ 0 := by linarith
    have hr1' : r + 1 ≤ 0 := by linarith
    have hr0 : r ≤ 0 := by linarith
    rw [min_eq_right (hrt.trans zero_le_one), max_eq_left hrt,
      min_eq_right (hr0.trans zero_le_one), max_eq_left hr0,
      min_eq_right (hr1'.trans zero_le_one), max_eq_left hr1']
    simp only [zero_add]
    rw [max_eq_right (by linarith : t - 1 ≤ 0), min_eq_left zero_le_one]
  · rcases le_total r 0 with hr0 | hr0
    · have hr1_lo : 0 ≤ r + 1 := by linarith
      have hr1_hi : r + 1 ≤ 1 := by linarith
      have hrt1 : r + t ≤ 1 := by linarith
      rw [min_eq_right (hr0.trans zero_le_one), max_eq_left hr0,
        min_eq_right hr1_hi, max_eq_right hr1_lo, zero_add,
        show r + 1 + t - 1 = r + t by ring,
        min_eq_right hrt1, min_eq_left (max_le hrt1 zero_le_one), max_comm]
    · rcases le_total r 1 with hr1' | hr1'
      · have hr1_ge : 1 ≤ r + 1 := by linarith
        have hrt0 : 0 ≤ r + t := by linarith
        rw [min_eq_right hr1', max_eq_right hr0,
          min_eq_left hr1_ge, max_eq_right zero_le_one,
          show 1 + t - 1 = t by ring, max_eq_left ht0,
          max_eq_right (le_min zero_le_one hrt0), min_comm]
      · have hr1_ge : 1 ≤ r + 1 := by linarith
        have hrt_ge : 1 ≤ r + t := by linarith
        rw [min_eq_left hr1', max_eq_right zero_le_one,
          min_eq_left hr1_ge, max_eq_right zero_le_one,
          show 1 + t - 1 = t by ring, max_eq_left ht0,
          min_eq_left hrt_ge, max_eq_right zero_le_one,
          min_eq_right (by linarith : 1 ≤ 1 + t)]

/-- Negation identity for unit-interval truncation: `1 - clamp01 r = clamp01 (1 - r)`. -/
private lemma sharp_oneSub_eq (r : ℝ) :
    1 - max 0 (min 1 r) = max 0 (min 1 (1 - r)) := by
  rcases le_total r 0 with hr0 | hr0
  · rw [min_eq_right (hr0.trans zero_le_one), max_eq_left hr0, sub_zero,
      min_eq_left (by linarith : 1 ≤ 1 - r), max_eq_right zero_le_one]
  · rcases le_total r 1 with hr1 | hr1
    · rw [min_eq_right hr1, max_eq_right hr0,
        min_eq_right (by linarith : 1 - r ≤ 1), max_eq_right (by linarith : 0 ≤ 1 - r)]
    · rw [min_eq_left hr1, max_eq_right zero_le_one, sub_self,
        min_eq_right (by linarith : 1 - r ≤ 1), max_eq_left (by linarith : 1 - r ≤ 0)]

/-- L1 norm `∑ i, (h.coeffs i).natAbs` of the linear coefficients of an `IntAffineForm n`. -/
private def l1Norm {n : ℕ} (h : IntAffineForm n) : ℕ :=
  ∑ i : Fin n, (h.coeffs i).natAbs

private lemma exists_freeMV_evalCube_eq_sharp_aux {n : ℕ} :
    ∀ (k : ℕ) (h : IntAffineForm n), l1Norm h = k →
      ∃ f : MVAlgebra.FreeMVAlgebra (Fin n),
        ∀ x : Fin n → unitInterval,
          ((f.evalCube x : unitInterval) : ℝ) = h.sharp (fun i ↦ (x i : ℝ))
  | 0, h, hk => by
    have hcoeff : ∀ i : Fin n, h.coeffs i = 0 := by
      intro i
      have hi : (h.coeffs i).natAbs = 0 := by
        have hle := Finset.single_le_sum (f := fun j : Fin n ↦ (h.coeffs j).natAbs)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
        change ∑ j : Fin n, (h.coeffs j).natAbs = 0 at hk
        omega
      exact Int.natAbs_eq_zero.mp hi
    by_cases hc : h.const ≤ 0
    · refine ⟨MVAlgebra.mvZero, fun x ↦ ?_⟩
      rw [MVAlgebra.FreeMVAlgebra.evalCube_mvZero, coe_mvZero_icc, IntAffineForm.sharp_apply,
        IntAffineForm.evalReal_def]
      have hsum : ∑ i : Fin n, (h.coeffs i : ℝ) * (x i : ℝ) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by simp [hcoeff i]
      rw [hsum, add_zero]
      have hcr : (h.const : ℝ) ≤ 0 := Int.cast_nonpos.mpr hc
      rw [min_eq_right (hcr.trans zero_le_one), max_eq_left hcr]
    · refine ⟨MVAlgebra.mvOne, fun x ↦ ?_⟩
      rw [MVAlgebra.FreeMVAlgebra.evalCube_mvOne, coe_mvOne_icc, IntAffineForm.sharp_apply,
        IntAffineForm.evalReal_def]
      have hsum : ∑ i : Fin n, (h.coeffs i : ℝ) * (x i : ℝ) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by simp [hcoeff i]
      rw [hsum, add_zero]
      have hcr : (1 : ℝ) ≤ (h.const : ℝ) := by exact_mod_cast (by omega : (1 : ℤ) ≤ h.const)
      rw [min_eq_left hcr, max_eq_right zero_le_one]
  | k + 1, h, hk => by
    have hex : ∃ i : Fin n, h.coeffs i ≠ 0 := by
      by_contra hall
      push Not at hall
      have h0 : l1Norm h = 0 := Finset.sum_eq_zero fun i _ ↦ by simp [hall i]
      omega
    obtain ⟨i₀, hi₀⟩ := hex
    rcases lt_or_gt_of_ne hi₀ with hneg | hpos
    · -- `h.coeffs i₀ < 0`: negate via `h.oneSub` which has `coeffs i₀ > 0` and same `l1Norm`
      let g : IntAffineForm n := h.oneSub
      have hg_pos : 0 < g.coeffs i₀ := by simp [g]; omega
      let g' : IntAffineForm n := g.sub (IntAffineForm.varForm i₀)
      let g'1 : IntAffineForm n := g'.add IntAffineForm.one
      have hl1_g' : l1Norm g' = k := by
        have hsum_split : l1Norm h = (h.coeffs i₀).natAbs +
            ∑ j ∈ Finset.univ.erase i₀, (h.coeffs j).natAbs :=
          (Finset.add_sum_erase _ _ (Finset.mem_univ i₀)).symm
        have hsum_g' : l1Norm g' = (g'.coeffs i₀).natAbs +
            ∑ j ∈ Finset.univ.erase i₀, (g'.coeffs j).natAbs :=
          (Finset.add_sum_erase _ _ (Finset.mem_univ i₀)).symm
        have herase : ∑ j ∈ Finset.univ.erase i₀, (g'.coeffs j).natAbs =
            ∑ j ∈ Finset.univ.erase i₀, (h.coeffs j).natAbs := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hjne : j ≠ i₀ := Finset.ne_of_mem_erase hj
          simp [g', g, Pi.single_eq_of_ne hjne]
        have hi_g' : g'.coeffs i₀ = -h.coeffs i₀ - 1 := by simp [g', g]
        rw [hsum_g', herase, hi_g']
        rw [hsum_split] at hk
        omega
      have hl1_g'1 : l1Norm g'1 = k := by
        have : g'1.coeffs = g'.coeffs := by ext j; simp [g'1]
        simpa [l1Norm, this] using hl1_g'
      obtain ⟨f₀, hf₀⟩ := exists_freeMV_evalCube_eq_sharp_aux k g' hl1_g'
      obtain ⟨f₁, hf₁⟩ := exists_freeMV_evalCube_eq_sharp_aux k g'1 hl1_g'1
      refine ⟨MVAlgebra.mvNeg (MVAlgebra.mvAdd f₀
        (MVAlgebra.mvMul f₁ (MVAlgebra.FreeMVAlgebra.var i₀))), fun x ↦ ?_⟩
      rw [MVAlgebra.FreeMVAlgebra.evalCube_mvNeg, coe_mvNeg_icc,
        MVAlgebra.FreeMVAlgebra.evalCube_mvAdd, coe_mvAdd_icc,
        MVAlgebra.FreeMVAlgebra.evalCube_mvMul, coe_mvMul_icc,
        MVAlgebra.FreeMVAlgebra.evalCube_var, hf₀ x, hf₁ x]
      have hgeval : g.evalReal (fun i ↦ (x i : ℝ)) =
          g'.evalReal (fun i ↦ (x i : ℝ)) + (x i₀ : ℝ) := by
        simp [g']
      have hg1eval : g'1.evalReal (fun i ↦ (x i : ℝ)) =
          g'.evalReal (fun i ↦ (x i : ℝ)) + 1 := by
        simp [g'1]
      rw [IntAffineForm.sharp_apply, IntAffineForm.sharp_apply, hg1eval]
      have hstep := sharp_add_unit_eq (g'.evalReal (fun i ↦ (x i : ℝ))) (x i₀ : ℝ)
        (x i₀).property.1 (x i₀).property.2
      rw [← hgeval] at hstep
      change 1 - min _ 1 = _
      rw [← hstep]
      have hone : g.evalReal (fun i ↦ (x i : ℝ)) = 1 - h.evalReal (fun i ↦ (x i : ℝ)) := by
        simp [g]
      rw [hone, sharp_oneSub_eq, IntAffineForm.sharp_apply]
      ring_nf
    · -- `h.coeffs i₀ > 0`: reduce directly
      let h' : IntAffineForm n := h.sub (IntAffineForm.varForm i₀)
      let h'1 : IntAffineForm n := h'.add IntAffineForm.one
      have hl1_h' : l1Norm h' = k := by
        have hsum_split : l1Norm h = (h.coeffs i₀).natAbs +
            ∑ j ∈ Finset.univ.erase i₀, (h.coeffs j).natAbs :=
          (Finset.add_sum_erase _ _ (Finset.mem_univ i₀)).symm
        have hsum_h' : l1Norm h' = (h'.coeffs i₀).natAbs +
            ∑ j ∈ Finset.univ.erase i₀, (h'.coeffs j).natAbs :=
          (Finset.add_sum_erase _ _ (Finset.mem_univ i₀)).symm
        have herase : ∑ j ∈ Finset.univ.erase i₀, (h'.coeffs j).natAbs =
            ∑ j ∈ Finset.univ.erase i₀, (h.coeffs j).natAbs := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hjne : j ≠ i₀ := Finset.ne_of_mem_erase hj
          simp [h', Pi.single_eq_of_ne hjne]
        have hi_h' : h'.coeffs i₀ = h.coeffs i₀ - 1 := by simp [h']
        rw [hsum_h', herase, hi_h']
        rw [hsum_split] at hk
        omega
      have hl1_h'1 : l1Norm h'1 = k := by
        have : h'1.coeffs = h'.coeffs := by ext j; simp [h'1]
        simpa [l1Norm, this] using hl1_h'
      obtain ⟨f₀, hf₀⟩ := exists_freeMV_evalCube_eq_sharp_aux k h' hl1_h'
      obtain ⟨f₁, hf₁⟩ := exists_freeMV_evalCube_eq_sharp_aux k h'1 hl1_h'1
      refine ⟨MVAlgebra.mvAdd f₀ (MVAlgebra.mvMul f₁ (MVAlgebra.FreeMVAlgebra.var i₀)), fun x ↦ ?_⟩
      rw [MVAlgebra.FreeMVAlgebra.evalCube_mvAdd, coe_mvAdd_icc,
        MVAlgebra.FreeMVAlgebra.evalCube_mvMul, coe_mvMul_icc,
        MVAlgebra.FreeMVAlgebra.evalCube_var, hf₀ x, hf₁ x]
      have hheval : h.evalReal (fun i ↦ (x i : ℝ)) =
          h'.evalReal (fun i ↦ (x i : ℝ)) + (x i₀ : ℝ) := by
        simp [h']
      have hh1eval : h'1.evalReal (fun i ↦ (x i : ℝ)) =
          h'.evalReal (fun i ↦ (x i : ℝ)) + 1 := by
        simp [h'1]
      rw [IntAffineForm.sharp_apply, IntAffineForm.sharp_apply, hh1eval,
        IntAffineForm.sharp_apply, hheval]
      exact (sharp_add_unit_eq (h'.evalReal (fun i ↦ (x i : ℝ))) (x i₀ : ℝ)
        (x i₀).property.1 (x i₀).property.2).symm

/-- Every unit-interval truncation `h.sharp` of an integer affine linear form `h : IntAffineForm n`
is realized as the evaluation `f.evalCube` of an element `f : MVAlgebra.FreeMVAlgebra (Fin n)`. -/
theorem McNaughton.IntAffineForm.exists_freeMV_evalCube_eq_sharp {n : ℕ} (h : IntAffineForm n) :
    ∃ f : MVAlgebra.FreeMVAlgebra (Fin n),
      ∀ x : Fin n → unitInterval,
        ((f.evalCube x : unitInterval) : ℝ) = h.sharp (fun i ↦ (x i : ℝ)) :=
  exists_freeMV_evalCube_eq_sharp_aux (l1Norm h) h rfl

/-- Every bundled integer affine truncation `McNaughtonFun.ofSharp h` lies in the range of
`FreeMVAlgebra.toMcNaughtonFun n`. -/
theorem McNaughton.IntAffineForm.ofSharp_mem_range_toMcNaughtonFun {n : ℕ} (h : IntAffineForm n) :
    ∃ f : MVAlgebra.FreeMVAlgebra (Fin n),
      MVAlgebra.FreeMVAlgebra.toMcNaughtonFun n f = McNaughtonFun.ofSharp h := by
  obtain ⟨f, hf⟩ := h.exists_freeMV_evalCube_eq_sharp
  refine ⟨f, McNaughtonFun.ext fun x ↦ Subtype.ext ?_⟩
  rw [MVAlgebra.FreeMVAlgebra.toMcNaughtonFun_apply, McNaughtonFun.coe_ofSharp_apply, hf x]

end AffineFormRealization

/-! ### Section 2: Affine Farkas Lemma and Piecewise-Linear Łojasiewicz Zero-Locus Bound -/

section LojasiewiczBound

private structure RealAffineForm (n : ℕ) where
  const : ℝ
  coeffs : Fin n → ℝ

private def RealAffineForm.eval {n : ℕ} (f : RealAffineForm n) (x : Fin n → ℝ) : ℝ :=
  f.const + ∑ i : Fin n, f.coeffs i * x i

private def RealAffineForm.ofInt {n : ℕ} (h : IntAffineForm n) : RealAffineForm n where
  const := (h.const : ℝ)
  coeffs i := (h.coeffs i : ℝ)

private lemma RealAffineForm.eval_ofInt {n : ℕ} (h : IntAffineForm n) (x : Fin n → ℝ) :
    (RealAffineForm.ofInt h).eval x = h.evalReal x := rfl

private def RealAffineForm.tail {n : ℕ} (f : RealAffineForm (n + 1)) : RealAffineForm n where
  const := f.const
  coeffs i := f.coeffs i.succ

private def RealAffineForm.scale {n : ℕ} (c : ℝ) (f : RealAffineForm n) : RealAffineForm n where
  const := c * f.const
  coeffs i := c * f.coeffs i

private def RealAffineForm.add {n : ℕ} (f g : RealAffineForm n) : RealAffineForm n where
  const := f.const + g.const
  coeffs i := f.coeffs i + g.coeffs i

private lemma RealAffineForm.eval_split {n : ℕ} (f : RealAffineForm (n + 1))
    (t : ℝ) (y : Fin n → ℝ) :
    f.eval (Fin.cons t y) = f.coeffs 0 * t + f.tail.eval y := by
  simp only [eval, tail, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
  ring

private lemma RealAffineForm.eval_scale {n : ℕ} (c : ℝ) (f : RealAffineForm n) (x : Fin n → ℝ) :
    (f.scale c).eval x = c * f.eval x := by
  simp only [eval, scale, mul_add, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma RealAffineForm.eval_add {n : ℕ} (f g : RealAffineForm n) (x : Fin n → ℝ) :
    (f.add g).eval x = f.eval x + g.eval x := by
  simp only [eval, add]
  have hsum : ∑ i : Fin n, (f.coeffs i + g.coeffs i) * x i =
      ∑ i : Fin n, (f.coeffs i * x i + g.coeffs i * x i) :=
    Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsum, Finset.sum_add_distrib]
  ring

private lemma exists_max_real : ∀ (l : List ℝ), l ≠ [] →
    ∃ m ∈ l, ∀ x ∈ l, x ≤ m
  | [], h => absurd rfl h
  | [a], _ => ⟨a, by simp, by simp⟩
  | a :: b :: t, _ => by
    obtain ⟨m, hm_mem, hm_max⟩ := exists_max_real (b :: t) (List.cons_ne_nil _ _)
    rcases le_total a m with hle | hle
    · refine ⟨m, List.mem_cons_of_mem _ hm_mem, fun x hx ↦ ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact hle
      · exact hm_max x hx'
    · refine ⟨a, List.mem_cons_self, fun x hx ↦ ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact le_rfl
      · exact (hm_max x hx').trans hle

private lemma exists_min_real : ∀ (l : List ℝ), l ≠ [] →
    ∃ m ∈ l, ∀ x ∈ l, m ≤ x
  | [], h => absurd rfl h
  | [a], _ => ⟨a, by simp, by simp⟩
  | a :: b :: t, _ => by
    obtain ⟨m, hm_mem, hm_min⟩ := exists_min_real (b :: t) (List.cons_ne_nil _ _)
    rcases le_total a m with hle | hle
    · refine ⟨a, List.mem_cons_self, fun x hx ↦ ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact le_rfl
      · exact hle.trans (hm_min x hx')
    · refine ⟨m, List.mem_cons_of_mem _ hm_mem, fun x hx ↦ ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact hle
      · exact hm_min x hx'

private lemma exists_real_between_lists (lows highs : List ℝ)
    (hcompat : ∀ l ∈ lows, ∀ u ∈ highs, l ≤ u) :
    ∃ t : ℝ, (∀ l ∈ lows, l ≤ t) ∧ (∀ u ∈ highs, t ≤ u) := by
  by_cases hlow : lows = []
  · subst hlow
    by_cases hhigh : highs = []
    · subst hhigh; exact ⟨0, by simp, by simp⟩
    · obtain ⟨u₀, _, hu₀⟩ := exists_min_real highs hhigh
      exact ⟨u₀, by simp, hu₀⟩
  · obtain ⟨l₀, hl₀_mem, hl₀⟩ := exists_max_real lows hlow
    exact ⟨l₀, hl₀, fun u hu ↦ hcompat l₀ hl₀_mem u hu⟩

/-- Affine Farkas' lemma for a list of weak real affine inequalities (proved by Fourier–Motzkin
elimination on `n`): if `{x : Fin n → ℝ | ∀ f ∈ cs, 0 ≤ f.eval x}` is empty, then there exist
nonnegative weights `w` indexed by `Fin cs.length` and `ε > 0` such that
`∑ k, w k * (cs[k]).eval x = -ε` (in particular, `≤ -1` for all `x`). -/
private lemma affine_farkas_infeasible :
    ∀ {n : ℕ} (cs : List (RealAffineForm n)),
      (¬ ∃ x : Fin n → ℝ, ∀ f ∈ cs, 0 ≤ f.eval x) →
      ∃ w : Fin cs.length → ℝ, (∀ k, 0 ≤ w k) ∧
        ∀ x : Fin n → ℝ, ∑ k : Fin cs.length, w k * (cs.get k).eval x ≤ -1
  | 0, cs, hinfeas => by
    have hex : ∃ k : Fin cs.length, (cs.get k).const < 0 := by
      by_contra hall
      push Not at hall
      refine hinfeas ⟨Fin.elim0, fun f hf ↦ ?_⟩
      obtain ⟨k, rfl⟩ := List.mem_iff_get.mp hf
      simp only [RealAffineForm.eval, Fin.sum_univ_zero, add_zero]
      exact hall k
    obtain ⟨k₀, hk₀⟩ := hex
    let c := -(cs.get k₀).const
    have hc : 0 < c := neg_pos.mpr hk₀
    refine ⟨fun k ↦ if k = k₀ then c⁻¹ else 0, fun k ↦ by
      dsimp only
      split_ifs
      · exact inv_nonneg.mpr hc.le
      · exact le_rfl, fun x ↦ ?_⟩
    rw [Finset.sum_eq_single k₀]
    · simp only [↓reduceIte, RealAffineForm.eval, Fin.sum_univ_zero, add_zero]
      have : c⁻¹ * (cs.get k₀).const = -1 := by
        dsimp only [c]
        have hne : (cs.get k₀).const ≠ 0 := hk₀.ne
        field_simp
      rw [this]
    · intro k _ hkne; simp [hkne]
    · intro h; exact absurd (Finset.mem_univ k₀) h
  | n + 1, cs, hinfeas => by
    classical
    let idx := List.finRange cs.length
    let zeroIdx := idx.filter fun k ↦ (cs.get k).coeffs 0 = 0
    let posIdx := idx.filter fun k ↦ 0 < (cs.get k).coeffs 0
    let negIdx := idx.filter fun k ↦ (cs.get k).coeffs 0 < 0
    let pairIdx := posIdx.flatMap fun i ↦ negIdx.map fun j ↦ (i, j)
    let combineForm (i j : Fin cs.length) : RealAffineForm n :=
      ((cs.get i).tail.scale (-(cs.get j).coeffs 0)).add
        ((cs.get j).tail.scale ((cs.get i).coeffs 0))
    let proj : List (RealAffineForm n) :=
      zeroIdx.map (fun k ↦ (cs.get k).tail) ++
        pairIdx.map (fun p ↦ combineForm p.1 p.2)
    have hproj_infeas : ¬ ∃ y : Fin n → ℝ, ∀ f ∈ proj, 0 ≤ f.eval y := by
      rintro ⟨y, hy⟩
      let lows := posIdx.map fun i ↦ -((cs.get i).tail.eval y) / (cs.get i).coeffs 0
      let highs := negIdx.map fun j ↦ -((cs.get j).tail.eval y) / (cs.get j).coeffs 0
      have hcompat : ∀ l ∈ lows, ∀ u ∈ highs, l ≤ u := by
        intro l hl u hu
        rcases List.mem_map.mp hl with ⟨i, hi, rfl⟩
        rcases List.mem_map.mp hu with ⟨j, hj, rfl⟩
        have hipos : 0 < (cs.get i).coeffs 0 := of_decide_eq_true (List.mem_filter.mp hi).2
        have hjneg : (cs.get j).coeffs 0 < 0 := of_decide_eq_true (List.mem_filter.mp hj).2
        have hjpos : 0 < -(cs.get j).coeffs 0 := neg_pos.mpr hjneg
        have hp_mem : (i, j) ∈ pairIdx :=
          List.mem_flatMap.mpr ⟨i, hi, List.mem_map.mpr ⟨j, hj, rfl⟩⟩
        have hc := hy (combineForm i j)
          (List.mem_append_right _ (List.mem_map.mpr ⟨(i, j), hp_mem, rfl⟩))
        rw [RealAffineForm.eval_add, RealAffineForm.eval_scale, RealAffineForm.eval_scale] at hc
        have hden : 0 < (cs.get i).coeffs 0 * (-(cs.get j).coeffs 0) := mul_pos hipos hjpos
        have hdiff : -((cs.get j).tail.eval y) / (cs.get j).coeffs 0 -
            (-((cs.get i).tail.eval y) / (cs.get i).coeffs 0) =
            (-(cs.get j).coeffs 0 * (cs.get i).tail.eval y +
              (cs.get i).coeffs 0 * (cs.get j).tail.eval y) /
              ((cs.get i).coeffs 0 * (-(cs.get j).coeffs 0)) := by
          have hine : (cs.get i).coeffs 0 ≠ 0 := hipos.ne'
          have hjne : (cs.get j).coeffs 0 ≠ 0 := hjneg.ne
          field_simp
          ring
        exact sub_nonneg.mp (hdiff ▸ div_nonneg hc hden.le)
      obtain ⟨t, hlow_t, hhigh_t⟩ := exists_real_between_lists lows highs hcompat
      refine hinfeas ⟨Fin.cons t y, fun f hf ↦ ?_⟩
      obtain ⟨k, rfl⟩ := List.mem_iff_get.mp hf
      rw [RealAffineForm.eval_split]
      rcases lt_trichotomy ((cs.get k).coeffs 0) 0 with hneg | hzero | hpos
      · have hk : k ∈ negIdx := List.mem_filter.mpr ⟨List.mem_finRange k, decide_eq_true hneg⟩
        have ht := hhigh_t _ (List.mem_map.mpr ⟨k, hk, rfl⟩)
        have hpos_neg : 0 < -(cs.get k).coeffs 0 := neg_pos.mpr hneg
        have h1 := mul_le_mul_of_nonneg_right ht hpos_neg.le
        have hcancel : -((cs.get k).tail.eval y) / (cs.get k).coeffs 0 * (-(cs.get k).coeffs 0) =
            (cs.get k).tail.eval y := by
          have hne : (cs.get k).coeffs 0 ≠ 0 := hneg.ne
          field_simp
        linarith
      · have hk : k ∈ zeroIdx := List.mem_filter.mpr ⟨List.mem_finRange k, decide_eq_true hzero⟩
        have h0 := hy (cs.get k).tail
          (List.mem_append_left _ (List.mem_map.mpr ⟨k, hk, rfl⟩))
        rw [hzero, zero_mul, zero_add]
        exact h0
      · have hk : k ∈ posIdx := List.mem_filter.mpr ⟨List.mem_finRange k, decide_eq_true hpos⟩
        have ht := hlow_t _ (List.mem_map.mpr ⟨k, hk, rfl⟩)
        have h1 := mul_le_mul_of_nonneg_right ht hpos.le
        rw [div_mul_cancel₀ _ hpos.ne'] at h1
        linarith
    obtain ⟨wp, hwp_nonneg, hwp_sum⟩ := affine_farkas_infeasible proj hproj_infeas
    -- Split `wp` into weights `wz` on `zeroIdx` and `wpr` on `pairIdx`
    let mZ := zeroIdx.length
    let mP := pairIdx.length
    have hlen : proj.length = mZ + mP := by simp [proj, mZ, mP]
    let wz (a : Fin mZ) : ℝ := wp (Fin.cast hlen.symm (Fin.castAdd mP a))
    let wpr (b : Fin mP) : ℝ := wp (Fin.cast hlen.symm (Fin.natAdd mZ b))
    have hwz_nonneg : ∀ a, 0 ≤ wz a := fun a ↦ hwp_nonneg _
    have hwpr_nonneg : ∀ b, 0 ≤ wpr b := fun b ↦ hwp_nonneg _
    -- Accumulate weights back onto `k : Fin cs.length`
    let w (k : Fin cs.length) : ℝ :=
      (∑ a : Fin mZ, if zeroIdx.get a = k then wz a else 0) +
      (∑ b : Fin mP, if (pairIdx.get b).1 = k then
        wpr b * (-(cs.get (pairIdx.get b).2).coeffs 0) else 0) +
      (∑ b : Fin mP, if (pairIdx.get b).2 = k then
        wpr b * (cs.get (pairIdx.get b).1).coeffs 0 else 0)
    have hw_nonneg : ∀ k, 0 ≤ w k := by
      intro k
      refine add_nonneg (add_nonneg ?_ ?_) ?_
      · exact Finset.sum_nonneg fun a _ ↦ by split_ifs; exacts [hwz_nonneg a, le_rfl]
      · refine Finset.sum_nonneg fun b _ ↦ ?_
        split_ifs
        · have hmem : pairIdx.get b ∈ pairIdx := List.get_mem pairIdx b
          rcases List.mem_flatMap.mp hmem with ⟨i, _, hb'⟩
          rcases List.mem_map.mp hb' with ⟨j, hj, hp_eq⟩
          have hjneg : (cs.get j).coeffs 0 < 0 := of_decide_eq_true (List.mem_filter.mp hj).2
          have h2 : (pairIdx.get b).2 = j := by rw [← hp_eq]
          rw [h2]
          exact mul_nonneg (hwpr_nonneg b) (neg_nonneg.mpr hjneg.le)
        · exact le_rfl
      · refine Finset.sum_nonneg fun b _ ↦ ?_
        split_ifs
        · have hmem : pairIdx.get b ∈ pairIdx := List.get_mem pairIdx b
          rcases List.mem_flatMap.mp hmem with ⟨i, hi, hb'⟩
          rcases List.mem_map.mp hb' with ⟨j, _, hp_eq⟩
          have hipos : 0 < (cs.get i).coeffs 0 := of_decide_eq_true (List.mem_filter.mp hi).2
          have h1 : (pairIdx.get b).1 = i := by rw [← hp_eq]
          rw [h1]
          exact mul_nonneg (hwpr_nonneg b) hipos.le
        · exact le_rfl
    refine ⟨w, hw_nonneg, fun x ↦ ?_⟩
    let y : Fin n → ℝ := fun i ↦ x i.succ
    have hx_eq : x = Fin.cons (x 0) y := by
      ext i; cases i using Fin.cases <;> rfl
    have hsum_eq : ∑ k : Fin cs.length, w k * (cs.get k).eval x =
        ∑ q : Fin proj.length, wp q * (proj.get q).eval y := by
      -- First rewrite RHS as sum over `mZ` + sum over `mP`
      have hrhs : ∑ q : Fin proj.length, wp q * (proj.get q).eval y =
          (∑ a : Fin mZ, wz a * (cs.get (zeroIdx.get a)).tail.eval y) +
          (∑ b : Fin mP, wpr b * (combineForm (pairIdx.get b).1 (pairIdx.get b).2).eval y) := by
        rw [← Equiv.sum_comp (finCongr hlen.symm), Fin.sum_univ_add]
        congr 1
        · refine Finset.sum_congr rfl fun a _ ↦ ?_
          congr 1
          have hget : proj.get ((finCongr hlen.symm) (Fin.castAdd mP a)) =
              (cs.get (zeroIdx.get a)).tail := by
            simp [proj, mZ, List.get_eq_getElem]
          rw [hget]
        · refine Finset.sum_congr rfl fun b _ ↦ ?_
          congr 1
          have hget : proj.get ((finCongr hlen.symm) (Fin.natAdd mZ b)) =
              combineForm (pairIdx.get b).1 (pairIdx.get b).2 := by
            simp [proj, mZ, mP, List.get_eq_getElem, List.getElem_append_right]
          rw [hget]
      rw [hrhs]
      -- Expand LHS by swapping sums
      simp only [w, add_mul, Finset.sum_add_distrib, Finset.sum_mul]
      have h1 : ∑ k : Fin cs.length,
            ∑ a : Fin mZ, (if zeroIdx.get a = k then wz a else 0) * (cs.get k).eval x =
          ∑ a : Fin mZ, wz a * (cs.get (zeroIdx.get a)).tail.eval y := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.sum_eq_single (zeroIdx.get a)]
        · simp only [↓reduceIte]
          have ha_mem : zeroIdx.get a ∈ zeroIdx := List.get_mem zeroIdx a
          have ha0 : (cs.get (zeroIdx.get a)).coeffs 0 = 0 :=
            of_decide_eq_true (List.mem_filter.mp ha_mem).2
          rw [hx_eq, RealAffineForm.eval_split, ha0, zero_mul, zero_add]
        · intro k _ hne; simp only [hne.symm, ↓reduceIte, zero_mul]
        · intro h; exact absurd (Finset.mem_univ _) h
      have h2 : ∑ k : Fin cs.length,
            ∑ b : Fin mP, (if (pairIdx.get b).1 = k then
              wpr b * (-(cs.get (pairIdx.get b).2).coeffs 0) else 0) * (cs.get k).eval x =
          ∑ b : Fin mP, wpr b * (-(cs.get (pairIdx.get b).2).coeffs 0) *
            (cs.get (pairIdx.get b).1).eval x := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [Finset.sum_eq_single (pairIdx.get b).1]
        · simp
        · intro k _ hne; simp only [hne.symm, ↓reduceIte, zero_mul]
        · intro h; exact absurd (Finset.mem_univ _) h
      have h3 : ∑ k : Fin cs.length,
            ∑ b : Fin mP, (if (pairIdx.get b).2 = k then
              wpr b * (cs.get (pairIdx.get b).1).coeffs 0 else 0) * (cs.get k).eval x =
          ∑ b : Fin mP, wpr b * (cs.get (pairIdx.get b).1).coeffs 0 *
            (cs.get (pairIdx.get b).2).eval x := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [Finset.sum_eq_single (pairIdx.get b).2]
        · simp
        · intro k _ hne; simp only [hne.symm, ↓reduceIte, zero_mul]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [h1, h2, h3, add_assoc, ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [hx_eq, RealAffineForm.eval_split, RealAffineForm.eval_split,
        RealAffineForm.eval_add, RealAffineForm.eval_scale, RealAffineForm.eval_scale]
      ring
    rw [hsum_eq]
    exact hwp_sum y

/-- Rational-polyhedral Łojasiewicz bound on a single compact polyhedron `PolyhedronOfForms S`:
if `hf, hg : IntAffineForm n` satisfy `0 ≤ hf` on `P` and `∀ x ∈ P, hf x = 0 → hg x ≤ 0`, then
there exists `m : ℕ` with `hg x ≤ m * hf x` for all `x ∈ P`. -/
private lemma exists_nat_mul_le_on_polyhedron {n : ℕ} (S : Finset (IntAffineForm n))
    (hf hg : IntAffineForm n)
    (hf0 : ∀ x ∈ PolyhedronOfForms S, 0 ≤ hf.evalReal x)
    (hsub : ∀ x ∈ PolyhedronOfForms S, hf.evalReal x = 0 → hg.evalReal x ≤ 0) :
    ∃ m : ℕ, ∀ x ∈ PolyhedronOfForms S, hg.evalReal x ≤ (m : ℝ) * hf.evalReal x := by
  classical
  -- If `PolyhedronOfForms S` is empty, `m = 0` works vacuously.
  by_cases hP : (PolyhedronOfForms S).Nonempty
  · -- Collect the affine constraints `c ≥ 0` defining `PolyhedronOfForms S`:
    -- `x_i ≥ 0`, `1 - x_i ≥ 0`, `-s(x) ≥ 0` for `s ∈ S`.
    let cubeLo : List (RealAffineForm n) :=
      (List.finRange n).map fun i ↦ RealAffineForm.ofInt (IntAffineForm.varForm i)
    let cubeHi : List (RealAffineForm n) :=
      (List.finRange n).map fun i ↦ RealAffineForm.ofInt (IntAffineForm.varForm i).oneSub
    let sList : List (RealAffineForm n) :=
      S.toList.map fun s ↦ RealAffineForm.ofInt s.neg
    let pCs : List (RealAffineForm n) := cubeLo ++ cubeHi ++ sList
    have hpCs_iff : ∀ x : Fin n → ℝ,
        (∀ c ∈ pCs, 0 ≤ c.eval x) ↔ x ∈ PolyhedronOfForms S := by
      intro x
      simp only [pCs, cubeLo, cubeHi, sList, List.mem_append, List.mem_map, List.mem_finRange,
        Finset.mem_toList, true_and, mem_polyhedronOfForms_iff, mem_unitCube_iff]
      constructor
      · intro h
        refine ⟨fun i ↦ ⟨?_, ?_⟩, fun s hs ↦ ?_⟩
        · have := h _ (Or.inl (Or.inl ⟨i, rfl⟩))
          simpa [RealAffineForm.eval_ofInt] using this
        · have := h _ (Or.inl (Or.inr ⟨i, rfl⟩))
          rw [RealAffineForm.eval_ofInt, IntAffineForm.evalReal_oneSub,
            IntAffineForm.evalReal_varForm] at this
          linarith
        · have := h _ (Or.inr ⟨s, hs, rfl⟩)
          rw [RealAffineForm.eval_ofInt, IntAffineForm.evalReal_neg] at this
          linarith
      · rintro ⟨hx, hS⟩ c ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨s, hs, rfl⟩)
        · simpa [RealAffineForm.eval_ofInt] using (hx i).1
        · rw [RealAffineForm.eval_ofInt, IntAffineForm.evalReal_oneSub,
            IntAffineForm.evalReal_varForm]
          linarith [(hx i).2]
        · rw [RealAffineForm.eval_ofInt, IntAffineForm.evalReal_neg]
          linarith [hS s hs]
    -- Homogenize in `n + 1` variables `(t, y)` via
    -- `hom f (t, y) = f.const * t + ∑ f.coeffs i * y i`.
    -- On `t ≥ 0` and `c_hom(t, y) ≥ 0` (`c ∈ pCs`), `t = 0` forces `y = 0` (so `hg_hom = 0 < 1`),
    -- while `t > 0` gives `x = y / t ∈ P`, `hf(x) = 0`, `hg(x) ≥ 1 / t > 0`, contradicting `hsub`.
    let hom (f : RealAffineForm n) : RealAffineForm (n + 1) :=
      ⟨0, Fin.cons f.const f.coeffs⟩
    have heval_hom (f : RealAffineForm n) (t : ℝ) (y : Fin n → ℝ) :
        (hom f).eval (Fin.cons t y) = f.const * t + ∑ i : Fin n, f.coeffs i * y i := by
      simp [hom, RealAffineForm.eval, Fin.sum_univ_succ]
    have heval_hom_smul (f : RealAffineForm n) (R : ℝ) (x : Fin n → ℝ) :
        (hom f).eval (Fin.cons R (fun i ↦ R * x i)) = R * f.eval x := by
      rw [heval_hom, RealAffineForm.eval, mul_add, Finset.mul_sum]
      congr 1
      · ring
      · exact Finset.sum_congr rfl fun _ _ ↦ by ring
    let c_hg : RealAffineForm (n + 1) :=
      ⟨-1, (hom (RealAffineForm.ofInt hg)).coeffs⟩
    let c_hf : RealAffineForm (n + 1) :=
      hom (RealAffineForm.ofInt hf.neg)
    let c_t : RealAffineForm (n + 1) :=
      ⟨0, Fin.cons 1 (fun _ ↦ 0)⟩
    let allCs : List (RealAffineForm (n + 1)) :=
      c_hg :: c_hf :: c_t :: pCs.map hom
    have hinfeas : ¬ ∃ z : Fin (n + 1) → ℝ, ∀ c ∈ allCs, 0 ≤ c.eval z := by
      rintro ⟨z, hz⟩
      let t := z 0
      let y : Fin n → ℝ := fun i ↦ z i.succ
      have hz_eq : z = Fin.cons t y := by ext i; cases i using Fin.cases <;> rfl
      have ht0 : 0 ≤ t := by
        have h := hz c_t (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
        rw [hz_eq] at h
        simpa [c_t, RealAffineForm.eval, Fin.sum_univ_succ] using h
      have hhg : 1 ≤ (hom (RealAffineForm.ofInt hg)).eval (Fin.cons t y) := by
        have h := hz c_hg List.mem_cons_self
        rw [hz_eq] at h
        simp only [c_hg, hom, RealAffineForm.eval, zero_add] at h ⊢
        linarith
      have hhf : (hom (RealAffineForm.ofInt hf)).eval (Fin.cons t y) ≤ 0 := by
        have h := hz c_hf (List.mem_cons_of_mem _ List.mem_cons_self)
        rw [hz_eq, heval_hom] at h
        rw [heval_hom]
        simp only [RealAffineForm.ofInt, IntAffineForm.neg_const, IntAffineForm.neg_coeffs,
          Pi.neg_apply, Int.cast_neg, neg_mul, Finset.sum_neg_distrib] at h ⊢
        linarith
      rcases eq_or_lt_of_le ht0 with ht_eq | ht_pos
      · have hy0 : ∀ i : Fin n, y i = 0 := by
          intro i
          have hlo := hz (hom (RealAffineForm.ofInt (IntAffineForm.varForm i)))
            (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
              (List.mem_map.mpr ⟨_, List.mem_append_left _ (List.mem_append_left _
                (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)), rfl⟩))))
          have hhi := hz (hom (RealAffineForm.ofInt (IntAffineForm.varForm i).oneSub))
            (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
              (List.mem_map.mpr ⟨_, List.mem_append_left _ (List.mem_append_right _
                (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)), rfl⟩))))
          rw [hz_eq, heval_hom] at hlo hhi
          simp only [RealAffineForm.ofInt, IntAffineForm.varForm_const,
            IntAffineForm.varForm_coeffs, IntAffineForm.oneSub_const, IntAffineForm.oneSub_coeffs,
            Pi.neg_apply, Int.cast_zero, zero_mul, zero_add, sub_zero, Int.cast_one, one_mul,
            Int.cast_neg, neg_mul, Finset.sum_neg_distrib] at hlo hhi
          have hsum : ∑ j : Fin n, (((Pi.single i (1 : ℤ) : Fin n → ℤ) j) : ℝ) * y j = y i := by
            simp [Pi.single_apply]
          rw [hsum] at hlo hhi
          linarith
        rw [heval_hom, ← ht_eq, mul_zero, zero_add] at hhg
        have hsum0 : ∑ i : Fin n, ((RealAffineForm.ofInt hg).coeffs i) * y i = 0 :=
          Finset.sum_eq_zero fun i _ ↦ by rw [hy0 i, mul_zero]
        rw [hsum0] at hhg
        linarith
      · let x : Fin n → ℝ := fun i ↦ y i / t
        have hy_eq : y = fun i ↦ t * x i := funext fun i ↦ (mul_div_cancel₀ (y i) ht_pos.ne').symm
        have hxP : x ∈ PolyhedronOfForms S := by
          rw [← hpCs_iff]
          intro c hc
          have hch := hz (hom c) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨c, hc, rfl⟩))))
          rw [hz_eq, hy_eq, heval_hom_smul] at hch
          exact nonneg_of_mul_nonneg_right hch ht_pos
        rw [hy_eq, heval_hom_smul, RealAffineForm.eval_ofInt] at hhf hhg
        have hfx_le : hf.evalReal x ≤ 0 := nonpos_of_mul_nonpos_right hhf ht_pos
        have hfx_eq : hf.evalReal x = 0 := le_antisymm hfx_le (hf0 x hxP)
        have hgx_le : hg.evalReal x ≤ 0 := hsub x hxP hfx_eq
        have hgx_pos : 0 < hg.evalReal x := by
          have : 0 < t * hg.evalReal x := by linarith
          exact pos_of_mul_pos_right this ht_pos.le
        linarith
    obtain ⟨w, hw_nonneg, hw_sum⟩ := affine_farkas_infeasible allCs hinfeas
    have hlen : 3 ≤ allCs.length := by simp [allCs]
    let i0 : Fin allCs.length := ⟨0, by omega⟩
    let i1 : Fin allCs.length := ⟨1, by omega⟩
    let i2 : Fin allCs.length := ⟨2, by omega⟩
    -- Evaluate `hw_sum` at `0` to show `w i0 ≥ 1`
    have hw0_ge_one : 1 ≤ w i0 := by
      have h0 := hw_sum 0
      have hev0 : ∀ k : Fin allCs.length, (allCs.get k).eval 0 = if k = i0 then -1 else 0 := by
        intro k
        rcases k with ⟨j, hj⟩
        match j with
        | 0 => simp [i0, allCs, c_hg, RealAffineForm.eval]
        | 1 => simp [i0, allCs, c_hf, hom, RealAffineForm.eval]
        | 2 => simp [i0, allCs, c_t, RealAffineForm.eval]
        | j + 3 =>
          have hne : (⟨j + 3, hj⟩ : Fin allCs.length) ≠ i0 := by intro h; simp [i0] at h
          simp only [hne, ↓reduceIte]
          have hget : allCs.get ⟨j + 3, hj⟩ =
              hom (pCs.get ⟨j, by simp [allCs] at hj; omega⟩) := by
            simp [allCs, List.get_eq_getElem]
          rw [hget]
          simp [hom, RealAffineForm.eval]
      simp only [hev0, mul_ite, mul_neg, mul_one, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte] at h0
      linarith
    have hw0_pos : 0 < w i0 := by linarith
    refine ⟨⌈w i1 / w i0⌉₊, fun x hxP ↦ ?_⟩
    -- For every `R > 0`, plug `z_R = Fin.cons R (fun i ↦ R * x i)` into `hw_sum`.
    have hlin : w i0 * hg.evalReal x ≤ w i1 * hf.evalReal x := by
      by_contra hgt
      push Not at hgt
      set δ := w i0 * hg.evalReal x - w i1 * hf.evalReal x
      have hδ : 0 < δ := sub_pos.mpr hgt
      let R : ℝ := w i0 / δ
      have hR : 0 < R := div_pos hw0_pos hδ
      have hsumR := hw_sum (Fin.cons R (fun i ↦ R * x i))
      -- Bound each term in `hsumR` from below
      have hterm_ge : ∀ k : Fin allCs.length,
          (if k = i0 then w i0 * (R * hg.evalReal x - 1)
           else if k = i1 then w i1 * (-(R * hf.evalReal x))
           else 0) ≤ w k * (allCs.get k).eval (Fin.cons R (fun i ↦ R * x i)) := by
        intro k
        rcases k with ⟨j, hj⟩
        match j with
        | 0 =>
          have hk : (⟨0, hj⟩ : Fin allCs.length) = i0 := rfl
          simp only [hk, ↓reduceIte]
          have hev : (allCs.get i0).eval (Fin.cons R (fun i ↦ R * x i)) =
              R * hg.evalReal x - 1 := by
            have hh := heval_hom_smul (RealAffineForm.ofInt hg) R x
            rw [RealAffineForm.eval_ofInt] at hh
            have hget0 : allCs.get i0 = c_hg := rfl
            rw [hget0]
            simp only [c_hg, hom, RealAffineForm.eval, zero_add] at hh ⊢
            linarith
          rw [hev]
        | 1 =>
          have h10 : i1 ≠ i0 := by intro h; simp [i0, i1] at h
          have hk1 : (⟨1, hj⟩ : Fin allCs.length) = i1 := rfl
          simp only [hk1, h10, ↓reduceIte]
          have hev : (allCs.get i1).eval (Fin.cons R (fun i ↦ R * x i)) =
              -(R * hf.evalReal x) := by
            have hh := heval_hom_smul (RealAffineForm.ofInt hf.neg) R x
            simpa [allCs, i1, c_hf, RealAffineForm.eval_ofInt, IntAffineForm.evalReal_neg] using hh
          rw [hev]
        | 2 =>
          have hk0 : (⟨2, hj⟩ : Fin allCs.length) ≠ i0 := by intro h; simp [i0] at h
          have hk1 : (⟨2, hj⟩ : Fin allCs.length) ≠ i1 := by intro h; simp [i1] at h
          simp only [hk0, hk1, ↓reduceIte]
          have hev : (allCs.get ⟨2, hj⟩).eval (Fin.cons R (fun i ↦ R * x i)) = R := by
            simp [allCs, c_t, RealAffineForm.eval, Fin.sum_univ_succ]
          rw [hev]
          exact mul_nonneg (hw_nonneg _) hR.le
        | j + 3 =>
          have hk0 : (⟨j + 3, hj⟩ : Fin allCs.length) ≠ i0 := by intro h; simp [i0] at h
          have hk1 : (⟨j + 3, hj⟩ : Fin allCs.length) ≠ i1 := by intro h; simp [i1] at h
          simp only [hk0, hk1, ↓reduceIte]
          have hget : allCs.get ⟨j + 3, hj⟩ =
              hom (pCs.get ⟨j, by simp [allCs] at hj; omega⟩) := by
            simp [allCs, List.get_eq_getElem]
          rw [hget, heval_hom_smul]
          have hc0 : 0 ≤ (pCs.get ⟨j, by simp [allCs] at hj; omega⟩).eval x :=
            (hpCs_iff x).mpr hxP _ (List.get_mem pCs _)
          exact mul_nonneg (hw_nonneg _) (mul_nonneg hR.le hc0)
      have hlower : w i0 * (R * hg.evalReal x - 1) + w i1 * (-(R * hf.evalReal x)) ≤
          ∑ k : Fin allCs.length, w k * (allCs.get k).eval (Fin.cons R (fun i ↦ R * x i)) := by
        have hsum_ge := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) ↦ hterm_ge k
        have h01 : i0 ≠ i1 := by intro h; simp [i0, i1] at h
        have hlhs : ∑ k : Fin allCs.length,
              (if k = i0 then w i0 * (R * hg.evalReal x - 1)
               else if k = i1 then w i1 * (-(R * hf.evalReal x))
               else 0) =
            w i0 * (R * hg.evalReal x - 1) + w i1 * (-(R * hf.evalReal x)) := by
          rw [Finset.sum_eq_add i0 i1 h01]
          · simp [h01.symm]
          · rintro k _ ⟨hk0, hk1⟩; simp [hk0, hk1]
          · intro h; exact absurd (Finset.mem_univ i0) h
          · intro h; exact absurd (Finset.mem_univ i1) h
        linarith
      have hcalc : w i0 * (R * hg.evalReal x - 1) + w i1 * (-(R * hf.evalReal x)) = 0 := by
        have hRδ : R * δ = w i0 := div_mul_cancel₀ (w i0) hδ.ne'
        dsimp only [δ] at hRδ
        linarith
      linarith
    have hdiv : hg.evalReal x ≤ (w i1 / w i0) * hf.evalReal x := by
      have := (le_div_iff₀ hw0_pos).mpr (by linarith : hg.evalReal x * w i0 ≤ w i1 * hf.evalReal x)
      linarith [show w i1 * hf.evalReal x / w i0 = (w i1 / w i0) * hf.evalReal x by ring]
    exact hdiv.trans (mul_le_mul_of_nonneg_right (Nat.le_ceil _) (hf0 x hxP))
  · exact ⟨0, fun x hx ↦ False.elim (hP ⟨x, hx⟩)⟩

/-- Helper: every `f : FreeMVAlgebra (Fin n)` admits a real McNaughton function `τ` on `unitCube n`
agreeing with `f.evalCube`. -/
private lemma exists_isMcNaughtonWithConstituents_evalCube {n : ℕ}
    (f : MVAlgebra.FreeMVAlgebra (Fin n)) :
    ∃ (H : Finset (IntAffineForm n)) (τ : (Fin n → ℝ) → ℝ),
      IsMcNaughtonWithConstituents H τ ∧
      ∀ x : Fin n → unitInterval, ((f.evalCube x : unitInterval) : ℝ) = τ (fun i ↦ (x i : ℝ)) := by
  obtain ⟨τ, ⟨H, hH⟩, hτ⟩ := (MVAlgebra.FreeMVAlgebra.toMcNaughtonFun n f).isMcNaughton'
  refine ⟨H, τ, hH, fun x ↦ ?_⟩
  have hx := hτ x
  rwa [McNaughtonFun.toFun_eq_coe, MVAlgebra.FreeMVAlgebra.toMcNaughtonFun_apply] at hx

/-- Helper: `((MVAlgebra.mvNSMul m a : unitInterval) : ℝ) = min (m * a) 1`. -/
private lemma coe_mvNSMul_unitInterval (m : ℕ) (a : unitInterval) :
    ((MVAlgebra.mvNSMul m a : unitInterval) : ℝ) = min ((m : ℝ) * (a : ℝ)) 1 := by
  induction m with
  | zero =>
    rw [MVAlgebra.mvNSMul_zero, coe_mvZero_icc, Nat.cast_zero, zero_mul, min_eq_left zero_le_one]
  | succ m ih =>
    rw [MVAlgebra.mvNSMul_succ, coe_mvAdd_icc, ih, Nat.cast_succ, add_mul, one_mul]
    change min (min ((m : ℝ) * (a : ℝ)) 1 + (a : ℝ)) 1 = min ((m : ℝ) * (a : ℝ) + (a : ℝ)) 1
    have ha : (0 : ℝ) ≤ (a : ℝ) := a.property.1
    rcases le_total ((m : ℝ) * (a : ℝ)) 1 with hle | hle
    · rw [min_eq_left hle]
    · rw [min_eq_right hle, min_eq_right (by linarith : (1 : ℝ) ≤ 1 + (a : ℝ)),
        min_eq_right (by linarith : (1 : ℝ) ≤ (m : ℝ) * (a : ℝ) + (a : ℝ))]

namespace MVAlgebra.FreeMVAlgebra

/-- **Piecewise-linear Łojasiewicz zero-locus bound**: for `f, g : FreeMVAlgebra (Fin n)`, if the
zero locus of `f` on `[0, 1]^n` is contained in the zero locus of `g`, then there exists `m : ℕ`
such that `mvLe g (mvNSMul m f)`. -/
theorem exists_mvLe_mvNSMul_of_zeroLocus_subset {n : ℕ} {f g : FreeMVAlgebra (Fin n)}
    (hsub : {x : Fin n → unitInterval | evalCube f x = MVAlgebra.mvZero} ⊆
      {x : Fin n → unitInterval | evalCube g x = MVAlgebra.mvZero}) :
    ∃ m : ℕ, MVAlgebra.mvLe g (MVAlgebra.mvNSMul m f) := by
  classical
  obtain ⟨Hf, τf, hτf, hfeq⟩ := exists_isMcNaughtonWithConstituents_evalCube f
  obtain ⟨Hg, τg, hτg, hgeq⟩ := exists_isMcNaughtonWithConstituents_evalCube g
  obtain ⟨cellsF, hcovF, hlinF⟩ := hτf.exists_polyhedral_cover
  obtain ⟨cellsG, hcovG, hlinG⟩ := hτg.exists_polyhedral_cover
  -- On every pair `(Sf, Sg) ∈ cellsF ×ˢ cellsG`, both `τf` and `τg` are affine on
  -- `PolyhedronOfForms (Sf ∪ Sg)`, so `exists_nat_mul_le_on_polyhedron` gives a local bound `m`.
  have hcell : ∀ p ∈ cellsF ×ˢ cellsG, ∃ m : ℕ,
      ∀ x ∈ PolyhedronOfForms (p.1 ∪ p.2), τg x ≤ (m : ℝ) * τf x := by
    intro p hp
    rcases Finset.mem_product.mp hp with ⟨hSf, hSg⟩
    obtain ⟨hf, _, hfeq_cell⟩ := hlinF p.1 hSf
    obtain ⟨hg, _, hgeq_cell⟩ := hlinG p.2 hSg
    have hP_sub_F : PolyhedronOfForms (p.1 ∪ p.2) ⊆ PolyhedronOfForms p.1 := by
      rw [PolyhedronOfForms.union]; exact Set.inter_subset_left
    have hP_sub_G : PolyhedronOfForms (p.1 ∪ p.2) ⊆ PolyhedronOfForms p.2 := by
      rw [PolyhedronOfForms.union]; exact Set.inter_subset_right
    have hf0 : ∀ x ∈ PolyhedronOfForms (p.1 ∪ p.2), 0 ≤ hf.evalReal x := fun x hx ↦ by
      rw [← hfeq_cell x (hP_sub_F hx)]
      exact (hτf.2.1 x hx.1).1
    have hzero : ∀ x ∈ PolyhedronOfForms (p.1 ∪ p.2), hf.evalReal x = 0 → hg.evalReal x ≤ 0 := by
      intro x hx hfx0
      let xu : Fin n → unitInterval := fun i ↦ ⟨x i, hx.1 i⟩
      have hfx : evalCube f xu = MVAlgebra.mvZero := by
        apply Subtype.ext
        rw [hfeq xu, coe_mvZero_icc]
        exact (hfeq_cell x (hP_sub_F hx)).trans hfx0
      have hgx : evalCube g xu = MVAlgebra.mvZero := hsub hfx
      have hgx_real : τg x = 0 := by
        have := congrArg Subtype.val hgx
        rwa [hgeq xu, coe_mvZero_icc] at this
      rw [← hgeq_cell x (hP_sub_G hx), hgx_real]
    obtain ⟨m, hm⟩ := exists_nat_mul_le_on_polyhedron (p.1 ∪ p.2) hf hg hf0 hzero
    refine ⟨m, fun x hx ↦ ?_⟩
    rw [hfeq_cell x (hP_sub_F hx), hgeq_cell x (hP_sub_G hx)]
    exact hm x hx
  choose mCell hmCell using hcell
  let M : ℕ := (cellsF ×ˢ cellsG).attach.sup fun p ↦ mCell p.val p.property
  refine ⟨M, mvLe_iff_evalCube_le.mpr fun x ↦ ?_⟩
  rw [evalCube_mvNSMul, Subtype.mk_le_mk, coe_mvNSMul_unitInterval, le_min_iff]
  refine ⟨?_, (evalCube g x).property.2⟩
  let xr : Fin n → ℝ := fun i ↦ (x i : ℝ)
  have hxr_cube : xr ∈ unitCube n := fun i ↦ (x i).property
  have hxrF : xr ∈ ⋃ S ∈ cellsF, PolyhedronOfForms S := hcovF.symm ▸ hxr_cube
  have hxrG : xr ∈ ⋃ S ∈ cellsG, PolyhedronOfForms S := hcovG.symm ▸ hxr_cube
  rcases Set.mem_iUnion₂.mp hxrF with ⟨Sf, hSf, hxSf⟩
  rcases Set.mem_iUnion₂.mp hxrG with ⟨Sg, hSg, hxSg⟩
  have hp_mem : (Sf, Sg) ∈ cellsF ×ˢ cellsG := Finset.mem_product.mpr ⟨hSf, hSg⟩
  have hxr_inter : xr ∈ PolyhedronOfForms (Sf ∪ Sg) := by
    rw [PolyhedronOfForms.union]; exact ⟨hxSf, hxSg⟩
  have hle_local : τg xr ≤ (mCell (Sf, Sg) hp_mem : ℝ) * τf xr :=
    hmCell (Sf, Sg) hp_mem xr hxr_inter
  have hm_le_M : (mCell (Sf, Sg) hp_mem : ℝ) ≤ (M : ℝ) := by
    exact_mod_cast (Finset.le_sup (f :=
        fun p : {p // p ∈ cellsF ×ˢ cellsG} ↦ mCell p.val p.property)
      (Finset.mem_attach _ ⟨(Sf, Sg), hp_mem⟩))
  rw [hgeq x, hfeq x]
  exact hle_local.trans (mul_le_mul_of_nonneg_right hm_le_M (hτf.2.1 xr hxr_cube).1)

/-- Full equivalence characterizing zero-locus inclusion on `[0, 1]^n` in terms of iterated
Łukasiewicz dominance in `FreeMVAlgebra (Fin n)`:
`{x | evalCube f x = 0} ⊆ {x | evalCube g x = 0} ↔ ∃ m : ℕ, mvLe g (mvNSMul m f)`. -/
theorem zeroLocus_subset_iff_exists_mvLe_mvNSMul {n : ℕ} (f g : FreeMVAlgebra (Fin n)) :
    {x : Fin n → unitInterval | evalCube f x = MVAlgebra.mvZero} ⊆
      {x : Fin n → unitInterval | evalCube g x = MVAlgebra.mvZero} ↔
      ∃ m : ℕ, MVAlgebra.mvLe g (MVAlgebra.mvNSMul m f) := by
  refine ⟨exists_mvLe_mvNSMul_of_zeroLocus_subset, ?_⟩
  rintro ⟨m, hm⟩ x hfx
  have hle := mvLe_iff_evalCube_le.mp hm x
  rw [evalCube_mvNSMul, hfx, MVAlgebra.mvNSMul_mvZero] at hle
  exact le_antisymm hle (mvLe_icc_iff.mp (MVAlgebra.zero_mvLe _))

end MVAlgebra.FreeMVAlgebra

end LojasiewiczBound

