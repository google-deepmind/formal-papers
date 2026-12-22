/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumericalAnalysis.NeuralNetwork.ReluArithmetic

/-!
# ReLU Comparator, Bubble-Sort, and Median Networks

This module constructs adjacent compare-and-swap and odd-sample median networks with ReLU
activation (`NeuralNetwork.relu`) and establishes their exact realization, depth, hidden-width,
parameter-count, and majority-interval stability bounds.

## Main declarations

- `NeuralNetwork.compareSwapVec`: adjacent compare-and-swap map on `Fin M → ℝ`.
- `NeuralNetwork.ANN.compareSwapRelu`, `NeuralNetwork.ANN.realizeAt_compareSwapRelu`:
  depth-`2` ReLU comparator network of hidden width `2 * M + 2` realizing `compareSwapVec`.
- `NeuralNetwork.ANN.medianRelu`, `NeuralNetwork.ANN.length_medianRelu`,
  `NeuralNetwork.ANN.maxHiddenWidth_medianRelu_le`, `NeuralNetwork.ANN.paramCount_medianRelu_le`:
  `(2 * k + 1)`-input ReLU bubble-sort median network of depth `k * (2 * k + 1) + 1`, hidden
  width `≤ 4 * k + 4`, and parameter count `≤ 64 * (k + 1) ^ 4`.
- `NeuralNetwork.ANN.realizeAt_medianRelu_mem_Icc`,
  `NeuralNetwork.ANN.abs_realizeAt_medianRelu_le`,
  `NeuralNetwork.ANN.abs_realizeAt_medianRelu_sub_le`: majority-interval, global bound, and
  majority error bounds for `ANN.medianRelu k`.

## References

- D. Yarotsky, *Error bounds for approximations with deep ReLU networks*,
  Neural Networks 94 (2017), 103–114.
- J. Lu, Z. Shen, H. Yang, S. Zhang, *Deep network approximation for smooth functions*,
  SIAM J. Math. Anal. 53 (2021), 5465–5506.
* Jifan Zhang, Miklos Racz, Suqi Liu, *Toward a Unified Statistical Theory of Multi-View
  Pretraining for Neural Knowledge Graph Learning*, arXiv:2607.26346 (2026) (source licensed
  under CC BY 4.0).
-/

public section

noncomputable section

open scoped Matrix BigOperators

namespace NeuralNetwork

/-- Adjacent compare-and-swap operator on `ℝ^M`, replacing coordinates `(i, i + 1)` by
`(min (v i) (v (i + 1)), max (v i) (v (i + 1)))` and leaving all other coordinates unchanged. -/
def compareSwapVec {M : ℕ} (i : Fin M) (hi : i.val + 1 < M) (v : Fin M → ℝ) : Fin M → ℝ :=
  fun j ↦ if j = i then min (v i) (v ⟨i.val + 1, hi⟩)
    else if j = ⟨i.val + 1, hi⟩ then max (v i) (v ⟨i.val + 1, hi⟩) else v j

lemma compareSwapVec_def {M : ℕ} (i : Fin M) (hi : i.val + 1 < M) (v : Fin M → ℝ) :
    compareSwapVec i hi v = fun j ↦
      if j = i then min (v i) (v ⟨i.val + 1, hi⟩)
      else if j = ⟨i.val + 1, hi⟩ then max (v i) (v ⟨i.val + 1, hi⟩) else v j := by
  unfold compareSwapVec; rfl

private lemma compareSwapVec_exists_perm {M : ℕ} (i : Fin M) (hi : i.val + 1 < M)
    (v : Fin M → ℝ) : ∃ σ : Equiv.Perm (Fin M), compareSwapVec i hi v = v ∘ σ := by
  let i' : Fin M := ⟨i.val + 1, hi⟩
  rcases le_total (v i) (v i') with hle | hle
  · refine ⟨1, funext fun j ↦ ?_⟩
    simp only [compareSwapVec_def, Equiv.Perm.coe_one, Function.comp_id]
    split_ifs with h1 h2
    · subst h1; exact min_eq_left hle
    · subst h2; exact max_eq_right hle
    · rfl
  · refine ⟨Equiv.swap i i', funext fun j ↦ ?_⟩
    simp only [compareSwapVec_def, Function.comp_apply]
    split_ifs with h1 h2
    · subst h1; rw [Equiv.swap_apply_left]; exact min_eq_right hle
    · subst h2; rw [Equiv.swap_apply_right]; exact max_eq_left hle
    · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]

private lemma relu_min_identity (a b : ℝ) : relu a - relu (-a) - relu (a - b) = min a b := by
  rw [relu_sub_relu_neg, relu_def]; rcases le_total a b with h | h
  · rw [max_eq_right (by linarith), min_eq_left h]; ring
  · rw [max_eq_left (by linarith), min_eq_right h]; ring

private lemma relu_max_identity (a b : ℝ) : relu a - relu (-a) + relu (b - a) = max a b := by
  rw [relu_sub_relu_neg, relu_def]; rcases le_total a b with h | h
  · rw [max_eq_left (by linarith), max_eq_right h]; ring
  · rw [max_eq_right (by linarith), max_eq_left h]; ring

namespace ANN

private def compareSwapChain (M : ℕ) (i : Fin M) (hi : i.val + 1 < M) : ANNChain M M :=
  let i' : Fin M := ⟨i.val + 1, hi⟩
  let L₁ : AffineLayer M ((M + M) + 2) :=
    { weight := Matrix.of fun row col ↦ Fin.addCases
        (Fin.addCases
          (fun a ↦ if a = col then 1 else 0)
          (fun a ↦ if a = col then -1 else 0))
        (fun b ↦ if b = (0 : Fin 2) then
            (if col = i then 1 else 0) - (if col = i' then 1 else 0)
          else (if col = i' then 1 else 0) - (if col = i then 1 else 0)) row
      bias := 0 }
  let L₂ : AffineLayer ((M + M) + 2) M :=
    { weight := Matrix.of fun out row ↦
        if out = i then Fin.addCases
          (Fin.addCases (fun a ↦ if a = i then 1 else 0) (fun a ↦ if a = i then -1 else 0))
          (fun b ↦ if b = (0 : Fin 2) then -1 else 0) row
        else if out = i' then Fin.addCases
          (Fin.addCases (fun a ↦ if a = i then 1 else 0) (fun a ↦ if a = i then -1 else 0))
          (fun b ↦ if b = (0 : Fin 2) then 0 else 1) row
        else Fin.addCases
          (Fin.addCases
            (fun a ↦ if a = out then 1 else 0)
            (fun a ↦ if a = out then -1 else 0))
          (fun _ ↦ 0) row
      bias := 0 }
  ANNChain.cons L₁ (ANNChain.single L₂)

/-- Depth-2 ReLU network `ℝ^M → ℝ^M` of hidden width `2 * M + 2` swapping coordinates `(i, i + 1)`
into `(min (v i) (v (i + 1)), max (v i) (v (i + 1)))` and preserving all other coordinates. -/
def compareSwapRelu (M : ℕ) (i : Fin M) (hi : i.val + 1 < M) : ANN :=
  ANN.mk M M (compareSwapChain M i hi)

@[simp, grind =] lemma inDim_compareSwapRelu (M : ℕ) (i : Fin M) (hi : i.val + 1 < M) :
    (compareSwapRelu M i hi).inDim = M := by unfold compareSwapRelu; rfl

@[simp, grind =] lemma outDim_compareSwapRelu (M : ℕ) (i : Fin M) (hi : i.val + 1 < M) :
    (compareSwapRelu M i hi).outDim = M := by unfold compareSwapRelu; rfl

@[simp, grind =] lemma length_compareSwapRelu (M : ℕ) (i : Fin M) (hi : i.val + 1 < M) :
    (compareSwapRelu M i hi).length = 2 := by unfold compareSwapRelu compareSwapChain; rfl

lemma maxHiddenWidth_compareSwapRelu (M : ℕ) (i : Fin M) (hi : i.val + 1 < M) :
    (compareSwapRelu M i hi).maxHiddenWidth = 2 * M + 2 := by
  rw [maxHiddenWidth_def, length_compareSwapRelu, show Finset.Ico 1 2 = {1} by decide,
    Finset.sup_singleton]
  change (M + M) + 2 = 2 * M + 2; omega

private lemma realize_compareSwapChain (M : ℕ) (i : Fin M) (hi : i.val + 1 < M) (v : Fin M → ℝ) :
    (compareSwapChain M i hi).realize relu v = compareSwapVec i hi v := by
  let i' : Fin M := ⟨i.val + 1, hi⟩
  ext out
  rw [compareSwapChain, ANNChain.realize_cons, ANNChain.realize_single, compareSwapVec_def]
  simp only [AffineLayer.eval_def, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.add_apply,
    Pi.zero_apply, add_zero, multidimAct_apply, Fin.sum_univ_add, Fin.addCases_left,
    Fin.addCases_right]
  have hs1 : ∀ q : Fin M, ∑ col : Fin M, (if q = col then (1 : ℝ) else 0) * v col = v q :=
    fun q ↦ by simp [Finset.sum_ite_eq]
  have hs2 : ∀ q : Fin M, ∑ col : Fin M, (if q = col then (-1 : ℝ) else 0) * v col = -v q :=
    fun q ↦ by simp [Finset.sum_ite_eq]
  have hd : ∀ p q : Fin M,
      ∑ col : Fin M, ((if col = p then (1 : ℝ) else 0) - (if col = q then 1 else 0)) * v col =
        v p - v q := fun p q ↦ by simp [sub_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq']
  have h1 : ∀ a : Fin M,
      (∑ x : Fin M, (if x = a then (1 : ℝ) else 0) * relu (v x)) +
      (∑ x : Fin M, (if x = a then (-1 : ℝ) else 0) * relu (-v x)) =
        relu (v a) - relu (-v a) := fun a ↦ by simp [sub_eq_add_neg]
  simp only [hs1, hs2]
  by_cases hoi : out = i
  · subst hoi
    have hne : (out : Fin M) ≠ i' := fun h ↦ by
      have := congrArg Fin.val h; dsimp [i'] at this; omega
    simp only [↓reduceIte, h1 out, Fin.sum_univ_two, one_ne_zero, hd]
    linarith [relu_min_identity (v out) (v i')]
  · by_cases hoi' : out = i'
    · subst hoi'; dsimp only [i'] at hoi ⊢
      simp only [hoi, ↓reduceIte, h1 i, Fin.sum_univ_two, one_ne_zero, hd]
      linarith [relu_max_identity (v i) (v ⟨i.val + 1, hi⟩)]
    · dsimp only [i'] at hoi'
      simp only [hoi, hoi', ↓reduceIte, h1 out, zero_mul, Finset.sum_const_zero, add_zero]
      linarith [relu_sub_relu_neg (v out)]

/-- Realization of `ANN.compareSwapRelu M i hi` under `relu` equals `compareSwapVec i hi`. -/
@[simp, grind =]
theorem realizeAt_compareSwapRelu (M : ℕ) (i : Fin M) (hi : i.val + 1 < M) (v : Fin M → ℝ) :
    (compareSwapRelu M i hi).realizeAt relu (inDim_compareSwapRelu M i hi)
      (outDim_compareSwapRelu M i hi) v = compareSwapVec i hi v :=
  realize_compareSwapChain M i hi v

private def bubbleSweepChain (M : ℕ) : (L : ℕ) → L < M → ANNChain M M
  | 0, _ => ANNChain.single ⟨1, 0⟩
  | r + 1, hr => (compareSwapChain M ⟨r, by omega⟩ hr).comp (bubbleSweepChain M r (by omega))

private lemma length_bubbleSweepChain (M : ℕ) :
    ∀ (L : ℕ) (hL : L < M), (bubbleSweepChain M L hL).length = L + 1
  | 0, _ => rfl
  | r + 1, hr => by
    rw [bubbleSweepChain, ANNChain.length_comp, length_bubbleSweepChain M r]
    change 2 + (r + 1) - 1 = r + 1 + 1; omega

private lemma maxHiddenWidth_bubbleSweepChain_le (M : ℕ) :
    ∀ (L : ℕ) (hL : L < M),
      (ANN.mk M M (bubbleSweepChain M L hL)).maxHiddenWidth ≤ 2 * M + 2
  | 0, _ => by simp [bubbleSweepChain]
  | r + 1, hr => by
    have hcomp : ANN.mk M M (bubbleSweepChain M (r + 1) hr) =
        (compareSwapRelu M ⟨r, by omega⟩ hr).comp
          (ANN.mk M M (bubbleSweepChain M r (by omega)))
          (inDim_compareSwapRelu M ⟨r, by omega⟩ hr) := rfl
    rw [hcomp, maxHiddenWidth_comp, maxHiddenWidth_compareSwapRelu]
    exact max_le le_rfl (maxHiddenWidth_bubbleSweepChain_le M r (by omega))

private lemma bubbleSweepChain_spec (M : ℕ) :
    ∀ (L : ℕ) (hL : L < M) (v : Fin M → ℝ),
      let w := (bubbleSweepChain M L hL).realize relu v
      (∃ σ : Equiv.Perm (Fin M), w = v ∘ σ) ∧
      (∀ q : Fin M, L < q.val → w q = v q) ∧
      (∀ B : ℝ, (∀ j : Fin M, j.val ≤ L → v j ≤ B) → ∀ j : Fin M, j.val ≤ L → w j ≤ B) ∧
      (∀ j : Fin M, j.val ≤ L → w j ≤ w ⟨L, hL⟩)
  | 0, h0, v => by
    have hw : (bubbleSweepChain M 0 h0).realize relu v = v := by
      simp [bubbleSweepChain, AffineLayer.eval_def]
    refine ⟨⟨1, by simp [hw]⟩, fun q _ ↦ by rw [hw], fun B hB j hj ↦ by rw [hw]; exact hB j hj,
      fun j hj ↦ by rw [hw, Fin.ext (by dsimp; omega : j.val = (⟨0, h0⟩ : Fin M).val)]⟩
  | r + 1, hr, v => by
    obtain ⟨⟨σ₀, hσ₀⟩, hhi₀, hbd₀, hmax₀⟩ := bubbleSweepChain_spec M r (by omega) v
    set u := (bubbleSweepChain M r (by omega)).realize relu v
    have hw_eq : (bubbleSweepChain M (r + 1) hr).realize relu v =
        compareSwapVec ⟨r, by omega⟩ hr u := by
      rw [bubbleSweepChain, ANNChain.realize_comp, realize_compareSwapChain]
    obtain ⟨σ₁, hσ₁⟩ := compareSwapVec_exists_perm ⟨r, by omega⟩ hr u
    refine ⟨⟨σ₀ * σ₁, by rw [hw_eq, hσ₁, hσ₀]; rfl⟩, fun q hq ↦ ?_, fun B hB j hj ↦ ?_,
      fun j hj ↦ ?_⟩
    · have h1 : q ≠ ⟨r, by omega⟩ := fun h ↦ by
        have := congrArg Fin.val h; dsimp at this; omega
      have h2 : q ≠ ⟨r + 1, hr⟩ := fun h ↦ by
        have := congrArg Fin.val h; dsimp at this; omega
      rw [congrFun hw_eq q, compareSwapVec_def]; simp [h1, h2, hhi₀ q (by omega)]
    · have huB : ∀ l : Fin M, l.val ≤ r → u l ≤ B := hbd₀ B (fun l hl ↦ hB l (by omega))
      have hur1 : u ⟨r + 1, hr⟩ ≤ B := by
        rw [hhi₀ ⟨r + 1, hr⟩ (by simp)]; exact hB ⟨r + 1, hr⟩ le_rfl
      rw [congrFun hw_eq j, compareSwapVec_def]; dsimp only; split_ifs with hj1 hj2
      · exact (min_le_left _ _).trans (huB ⟨r, by omega⟩ le_rfl)
      · exact max_le (huB ⟨r, by omega⟩ le_rfl) hur1
      · exact huB j (by have : j.val ≠ r + 1 := fun h ↦ hj2 (Fin.ext h); omega)
    · have hne : (⟨r + 1, hr⟩ : Fin M) ≠ ⟨r, by omega⟩ := fun h ↦ by
        have := congrArg Fin.val h; dsimp at this; omega
      rw [congrFun hw_eq ⟨r + 1, hr⟩, congrFun hw_eq j, compareSwapVec_def]
      simp only [hne, ↓reduceIte]; split_ifs with hj1 hj2
      · exact min_le_max
      · exact le_rfl
      · exact (hmax₀ j (by have : j.val ≠ r + 1 := fun h ↦ hj2 (Fin.ext h); omega)).trans
          (le_max_left _ _)

private def bubbleSortChain (M : ℕ) : (n : ℕ) → n < M → ANNChain M M
  | 0, _ => ANNChain.single ⟨1, 0⟩
  | n + 1, hn => (bubbleSortChain M n (by omega)).comp (bubbleSweepChain M (n + 1) hn)

private lemma length_bubbleSortChain (M : ℕ) :
    ∀ (n : ℕ) (hn : n < M), 2 * (bubbleSortChain M n hn).length = n * (n + 1) + 2
  | 0, _ => rfl
  | n + 1, hn => by
    have ih := length_bubbleSortChain M n (by omega)
    have h1 := (bubbleSortChain M n (by omega)).one_le_length
    have hlen : (bubbleSortChain M (n + 1) hn).length =
        (bubbleSortChain M n (by omega)).length + (n + 1) := by
      rw [bubbleSortChain, ANNChain.length_comp, length_bubbleSweepChain]; omega
    rw [hlen]; nlinarith

private lemma maxHiddenWidth_bubbleSortChain_le (M : ℕ) :
    ∀ (n : ℕ) (hn : n < M), (ANN.mk M M (bubbleSortChain M n hn)).maxHiddenWidth ≤ 2 * M + 2
  | 0, _ => by simp [bubbleSortChain]
  | n + 1, hn => by
    have hcomp : ANN.mk M M (bubbleSortChain M (n + 1) hn) =
        (ANN.mk M M (bubbleSortChain M n (by omega))).comp
          (ANN.mk M M (bubbleSweepChain M (n + 1) hn)) rfl := rfl
    rw [hcomp, maxHiddenWidth_comp]
    exact max_le (maxHiddenWidth_bubbleSortChain_le M n (by omega))
      (maxHiddenWidth_bubbleSweepChain_le M (n + 1) hn)

private lemma bubbleSortChain_spec (M : ℕ) :
    ∀ (n : ℕ) (hn : n < M) (v : Fin M → ℝ),
      let w := (bubbleSortChain M n hn).realize relu v
      (∃ σ : Equiv.Perm (Fin M), w = v ∘ σ) ∧
      (∀ q : Fin M, n < q.val → w q = v q) ∧
      (∀ B : ℝ, (∀ j : Fin M, j.val ≤ n → v j ≤ B) → ∀ j : Fin M, j.val ≤ n → w j ≤ B) ∧
      (∀ i j : Fin M, i ≤ j → j.val ≤ n → w i ≤ w j)
  | 0, _, v => by
    have hw : (bubbleSortChain M 0 ‹_›).realize relu v = v := by
      simp [bubbleSortChain, AffineLayer.eval_def]
    refine ⟨⟨1, by simp [hw]⟩, fun q _ ↦ by rw [hw], fun B hB j hj ↦ by rw [hw]; exact hB j hj,
      fun i j hij hj0 ↦ by
        rw [Fin.ext (by have : i.val ≤ j.val := hij; omega : i.val = j.val)]⟩
  | n + 1, hn, v => by
    obtain ⟨⟨σ₁, hσ₁⟩, hhi₁, hbd₁, hmax₁⟩ := bubbleSweepChain_spec M (n + 1) hn v
    set u := (bubbleSweepChain M (n + 1) hn).realize relu v
    obtain ⟨⟨σ₂, hσ₂⟩, hhi₂, hbd₂, hmono₂⟩ := bubbleSortChain_spec M n (by omega) u
    have hw_eq : (bubbleSortChain M (n + 1) hn).realize relu v =
        (bubbleSortChain M n (by omega)).realize relu u := by
      rw [bubbleSortChain, ANNChain.realize_comp]
    refine ⟨⟨σ₁ * σ₂, by rw [hw_eq, hσ₂, hσ₁]; rfl⟩,
      fun q hq ↦ by rw [hw_eq, hhi₂ q (by omega), hhi₁ q hq], fun B hB j hj ↦ ?_,
      fun i j hij hj ↦ ?_⟩
    · rw [hw_eq]; by_cases hjn : j.val ≤ n
      · exact hbd₂ B (fun l hl ↦ hbd₁ B hB l (by omega)) j hjn
      · rw [Fin.ext (by dsimp; omega : j.val = (⟨n + 1, hn⟩ : Fin M).val),
          hhi₂ ⟨n + 1, hn⟩ (by simp)]
        exact hbd₁ B hB ⟨n + 1, hn⟩ le_rfl
    · rw [hw_eq]; by_cases hjn : j.val ≤ n
      · exact hmono₂ i j hij hjn
      · rw [Fin.ext (by dsimp; omega : j.val = (⟨n + 1, hn⟩ : Fin M).val),
          hhi₂ ⟨n + 1, hn⟩ (by simp)]
        by_cases hin : i.val ≤ n
        · exact hbd₂ (u ⟨n + 1, hn⟩) (fun l hl ↦ hmax₁ l (by omega)) i hin
        · have hij' : i.val ≤ j.val := hij
          rw [Fin.ext (by dsimp; omega : i.val = (⟨n + 1, hn⟩ : Fin M).val),
            hhi₂ ⟨n + 1, hn⟩ (by simp)]

private def medianProjLayer (k : ℕ) : AffineLayer (2 * k + 1) 1 where
  weight := Matrix.of fun _ j ↦ if j.val = k then 1 else 0
  bias := 0

/-- ReLU median network on `2 * k + 1` scalar inputs (`inDim = 2 * k + 1`, `outDim = 1`), sorting
all `2 * k + 1` coordinates via adjacent compare-and-swaps and projecting coordinate `k`. -/
def medianRelu (k : ℕ) : ANN :=
  ANN.mk (2 * k + 1) 1
    ((ANNChain.single (medianProjLayer k)).comp
      (bubbleSortChain (2 * k + 1) (2 * k) (by omega)))

@[simp, grind =] lemma inDim_medianRelu (k : ℕ) : (medianRelu k).inDim = 2 * k + 1 := by
  unfold medianRelu; rfl

@[simp, grind =] lemma outDim_medianRelu (k : ℕ) : (medianRelu k).outDim = 1 := by
  unfold medianRelu; rfl

/-- Exact depth of `ANN.medianRelu k`: `k * (2 * k + 1) + 1`. -/
@[simp, grind =]
theorem length_medianRelu (k : ℕ) : (medianRelu k).length = k * (2 * k + 1) + 1 := by
  have h1 := (bubbleSortChain (2 * k + 1) (2 * k) (by omega)).one_le_length
  have h2 := length_bubbleSortChain (2 * k + 1) (2 * k) (by omega)
  have hlen : (medianRelu k).length =
      (bubbleSortChain (2 * k + 1) (2 * k) (by omega)).length := by
    unfold medianRelu; simp only [length_mk, ANNChain.length_comp, ANNChain.length_single]; omega
  rw [hlen]; linarith

/-- Maximum hidden width of `ANN.medianRelu k` is at most `4 * k + 4`. -/
theorem maxHiddenWidth_medianRelu_le (k : ℕ) :
    (medianRelu k).maxHiddenWidth ≤ 4 * k + 4 := by
  have hcomp : medianRelu k =
      (ANN.single (medianProjLayer k)).comp
        (ANN.mk (2 * k + 1) (2 * k + 1) (bubbleSortChain (2 * k + 1) (2 * k) (by omega)))
        (inDim_single (medianProjLayer k)) := rfl
  rw [hcomp, maxHiddenWidth_comp, maxHiddenWidth_single, zero_max]
  exact (maxHiddenWidth_bubbleSortChain_le (2 * k + 1) (2 * k) (by omega)).trans (by omega)

/-- Parameter count of `ANN.medianRelu k` is at most `64 * (k + 1) ^ 4`. -/
theorem paramCount_medianRelu_le (k : ℕ) :
    (medianRelu k).paramCount ≤ 64 * (k + 1) ^ 4 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have hpc : (medianRelu 0).paramCount = 2 := by unfold medianRelu; rfl
    rw [hpc]; norm_num
  · have hhid : (medianRelu k).hiddenLength = k * (2 * k + 1) := by
      rw [hiddenLength_def, length_medianRelu]; omega
    have hgen := (medianRelu k).paramCount_le_of_maxHiddenWidth (outDim_medianRelu k)
      (by rw [hhid]; nlinarith)
    rw [inDim_medianRelu, hhid] at hgen
    set W := (medianRelu k).maxHiddenWidth
    have hW : W ≤ 4 * (k + 1) := (maxHiddenWidth_medianRelu_le k).trans (by omega)
    have hWsq : W ^ 2 ≤ 16 * (k + 1) ^ 2 := (Nat.pow_le_pow_left hW 2).trans_eq (by ring)
    have h2 : (W ^ 2 + W) * (k * (2 * k + 1) - 1) ≤ 40 * (k + 1) ^ 4 :=
      (Nat.mul_le_mul (by nlinarith : W ^ 2 + W ≤ 20 * (k + 1) ^ 2)
        ((Nat.sub_le _ 1).trans (by nlinarith : k * (2 * k + 1) ≤ 2 * (k + 1) ^ 2))).trans_eq
        (by ring)
    have : 1 ≤ (k + 1) ^ 2 := by nlinarith
    nlinarith

/-- **Majority-interval property of `ANN.medianRelu k`**: if at least `k + 1` coordinates of
`v : Fin (2 * k + 1) → ℝ` are `≥ lo` and at least `k + 1` coordinates are `≤ hi`, then the
median output lies in `[lo, hi]`. -/
theorem realizeAt_medianRelu_mem_Icc {k : ℕ} {lo hi : ℝ} (v : Fin (2 * k + 1) → ℝ)
    (hlo : k + 1 ≤ (Finset.univ.filter fun j : Fin (2 * k + 1) ↦ lo ≤ v j).card)
    (hhi : k + 1 ≤ (Finset.univ.filter fun j : Fin (2 * k + 1) ↦ v j ≤ hi).card) :
    (medianRelu k).realizeAt relu (inDim_medianRelu k) (outDim_medianRelu k) v 0 ∈
      Set.Icc lo hi := by
  obtain ⟨⟨σ, hσ⟩, _, _, hmono⟩ := bubbleSortChain_spec (2 * k + 1) (2 * k) (by omega) v
  set w := (bubbleSortChain (2 * k + 1) (2 * k) (by omega)).realize relu v
  have heval : (medianRelu k).realizeAt relu (inDim_medianRelu k) (outDim_medianRelu k) v 0 =
      w ⟨k, by omega⟩ := by
    unfold medianRelu
    simp only [realizeAt_def, castVec_rfl, realize_mk, ANNChain.realize_comp,
      ANNChain.realize_single, medianProjLayer, AffineLayer.eval_def, Matrix.mulVec, dotProduct,
      Matrix.of_apply, add_zero]
    rw [Finset.sum_eq_single ⟨k, by omega⟩]
    · simp [w]
    · intro j _ hj; simp [show j.val ≠ k from fun h ↦ hj (Fin.ext h)]
    · intro hk; exact (hk (Finset.mem_univ _)).elim
  rw [heval]
  have hcard_perm : ∀ (P : ℝ → Prop) [DecidablePred P],
      (Finset.univ.filter fun j : Fin (2 * k + 1) ↦ P (w j)).card =
        (Finset.univ.filter fun j : Fin (2 * k + 1) ↦ P (v j)).card := fun P _ ↦ by
    rw [hσ]; exact Finset.card_bij (fun j _ ↦ σ j)
      (fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩)
      (fun _ _ _ _ h ↦ σ.injective h)
      (fun j hj ↦ ⟨σ.symm j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        simpa using (Finset.mem_filter.mp hj).2⟩, σ.apply_symm_apply j⟩)
  constructor
  · by_contra! hlt
    let pref := Finset.univ.image
      (fun r : Fin (k + 1) ↦ (⟨r.val, by omega⟩ : Fin (2 * k + 1)))
    have hpref : pref.card = k + 1 := by
      dsimp only [pref]; rw [Finset.card_image_of_injective _
        (fun _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))]; simp
    let S := Finset.univ.filter (fun j : Fin (2 * k + 1) ↦ lo ≤ w j)
    have hS : k + 1 ≤ S.card := by simpa [S, hcard_perm (fun t ↦ lo ≤ t)] using hlo
    have hdisj : Disjoint pref S := Finset.disjoint_left.mpr fun j hp hS' ↦ by
      rcases Finset.mem_image.mp hp with ⟨r, _, rfl⟩
      linarith [hmono ⟨r.val, by omega⟩ ⟨k, by omega⟩ (by change r.val ≤ k; omega) (by omega),
        (Finset.mem_filter.mp hS').2]
    have hle_u : (pref ∪ S).card ≤ 2 * k + 1 := by simpa using Finset.card_le_univ (pref ∪ S)
    have := Finset.card_union_of_disjoint hdisj; omega
  · by_contra! hgt
    let suff := Finset.univ.image
      (fun r : Fin (k + 1) ↦ (⟨k + r.val, by omega⟩ : Fin (2 * k + 1)))
    have hsuff : suff.card = k + 1 := by
      dsimp only [suff]; rw [Finset.card_image_of_injective _ (fun _ _ h ↦ by
        have := congrArg Fin.val h; dsimp at this; exact Fin.ext (by omega))]; simp
    let S := Finset.univ.filter (fun j : Fin (2 * k + 1) ↦ w j ≤ hi)
    have hS : k + 1 ≤ S.card := by simpa [S, hcard_perm (fun t ↦ t ≤ hi)] using hhi
    have hdisj : Disjoint suff S := Finset.disjoint_left.mpr fun j hs hS' ↦ by
      rcases Finset.mem_image.mp hs with ⟨r, _, rfl⟩
      linarith [hmono ⟨k, by omega⟩ ⟨k + r.val, by omega⟩
        (by change k ≤ k + r.val; omega) (by omega), (Finset.mem_filter.mp hS').2]
    have hle_u : (suff ∪ S).card ≤ 2 * k + 1 := by simpa using Finset.card_le_univ (suff ∪ S)
    have := Finset.card_union_of_disjoint hdisj; omega

/-- Global bound for `ANN.medianRelu k`: if `∀ j, |v j| ≤ B`, then the median has `|·| ≤ B`. -/
theorem abs_realizeAt_medianRelu_le {k : ℕ} {B : ℝ} (v : Fin (2 * k + 1) → ℝ)
    (hv : ∀ j, |v j| ≤ B) :
    |(medianRelu k).realizeAt relu (inDim_medianRelu k) (outDim_medianRelu k) v 0| ≤ B :=
  abs_le.mpr (realizeAt_medianRelu_mem_Icc v
    (by rw [Finset.filter_true_of_mem (fun j _ ↦ (abs_le.mp (hv j)).1)]; simp; omega)
    (by rw [Finset.filter_true_of_mem (fun j _ ↦ (abs_le.mp (hv j)).2)]; simp; omega))

/-- Majority error bound for `ANN.medianRelu k`: if at least `k + 1` coordinates satisfy
`|v j - y| ≤ ε`, then the median output approximates `y` within `ε`. -/
theorem abs_realizeAt_medianRelu_sub_le {k : ℕ} {y ε : ℝ} (v : Fin (2 * k + 1) → ℝ)
    (hgood : k + 1 ≤ (Finset.univ.filter fun j : Fin (2 * k + 1) ↦ |v j - y| ≤ ε).card) :
    |(medianRelu k).realizeAt relu (inDim_medianRelu k) (outDim_medianRelu k) v 0 - y| ≤ ε := by
  have hmem := realizeAt_medianRelu_mem_Icc (lo := y - ε) (hi := y + ε) v
    (hgood.trans (Finset.card_le_card fun j hj ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      linarith [(abs_le.mp hj).1]))
    (hgood.trans (Finset.card_le_card fun j hj ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      linarith [(abs_le.mp hj).2]))
  exact abs_sub_le_iff.mpr ⟨by linarith [hmem.2], by linarith [hmem.1]⟩

end ANN

end NeuralNetwork
