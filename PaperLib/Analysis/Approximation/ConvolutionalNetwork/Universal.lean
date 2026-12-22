module

public import PaperLib.Analysis.Approximation.ConvolutionalNetwork.Basic
public import PaperLib.Analysis.Approximation.BarronRidge
public import Mathlib.MeasureTheory.Function.LpSpace.Basic

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.MeasureTheory.Function.ContinuousMapDense

/-!
# Universal Approximation Theorems for Expansive Deep Convolutional Neural Networks

Establishes Zhou's (2020) universal approximation theory for 1-D expansive deep convolutional
neural networks (`ConvolutionalNetwork.EDCNN`) on `EuclideanSpace ℝ (Fin d)` with fixed filter
order `s` (`2 ≤ s ≤ d`) and growing depth `L`:

1. Real univariate polynomial factorization into quadratic and linear factors
   (`Polynomial.exists_list_prod_natDegree_le_two`) via the fundamental theorem of algebra over `ℂ`
   (`Irreducible.natDegree_le_two`).
2. Exact realization of arbitrary finite ReLU ridge sums and shallow ReLU ridge networks on
   compact subsets of `ℝ^d` (`EDCNN.exists_eval_eq_sum_relu_of_isCompact`,
   `EDCNN.exists_eval_eq_reluRidgeNet_of_isCompact`) using a block-offset polynomial encoding,
   degree-`≤ 2` polynomial factorization into convolutional layers, and a uniform intermediate-layer
   positive bias shift.
3. Uniform compact universal approximation (`EDCNN.exists_eval_abs_sub_lt_of_isCompact`,
   `EDCNN.exists_seq_mem_hypothesisSpace_tendsto`) and `L²(μ)` density for compactly supported and
   bounded-target finite Borel measures (`EDCNN.exists_eval_integral_sq_lt_of_memLp`,
   `EDCNN.exists_eval_clip_integral_sq_lt_of_memLp`).
4. Concrete non-vacuity witnesses on the unit square `[0, 1]^2` (`d = 2, s = 2`) and a negative
   sharpness counterexample showing that filter order `s = 0` cannot approximate coupled
   coordinates at any depth.

## Main declarations

* `Polynomial.exists_list_prod_natDegree_le_two`: every real polynomial factors as a list of
  real polynomials of natural degree at most `2`.
* `ConvolutionalNetwork.EDCNN.exists_eval_eq_sum_relu_of_isCompact`,
  `ConvolutionalNetwork.EDCNN.exists_eval_eq_reluRidgeNet_of_isCompact`: exact realization of
  finite ReLU ridge networks on compact sets by `EDCNN`s (`1 ≤ d`, `2 ≤ s`).
* `ConvolutionalNetwork.EDCNN.exists_eval_abs_sub_lt_of_isCompact`,
  `ConvolutionalNetwork.EDCNN.exists_seq_mem_hypothesisSpace_tendsto`: uniform approximation and
  hypothesis-space convergence on compact `K ⊆ EuclideanSpace ℝ (Fin d)` for `2 ≤ s ≤ d`.
* `ConvolutionalNetwork.EDCNN.exists_eval_integral_sq_lt_of_memLp`,
  `ConvolutionalNetwork.EDCNN.exists_eval_clip_integral_sq_lt_of_memLp`: `L²(μ)` universal
  approximation for finite Borel measures.
* `ConvolutionalNetwork.EDCNN.witness_approx_prod_unitSquare`,
  `ConvolutionalNetwork.EDCNN.witness_integral_sq_approx_unitSquare`,
  `ConvolutionalNetwork.EDCNN.witness_not_approx_prod_filterOrder_zero`: concrete positive and
  `s = 0` sharpness witnesses.

## References

* Shao-Bo Lin, Kaidong Wang, Yao Wang, Ding-Xuan Zhou, *Universal Consistency of Deep
  Convolutional Neural Networks*, arXiv:2106.12498 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

/-! ### 1. Real Polynomial Degree-`≤ 2` Factorization -/

namespace Polynomial

/-- Every real univariate polynomial `p : Polynomial ℝ` factors as a list product of real
polynomials of natural degree at most `2`, with factor count at most `max p.natDegree 1`. -/
theorem exists_list_prod_natDegree_le_two (p : Polynomial ℝ) :
    ∃ factors : List (Polynomial ℝ),
      factors.prod = p ∧
      factors.length ≤ max p.natDegree 1 ∧
      ∀ q ∈ factors, q.natDegree ≤ 2 := by
  suffices h : ∀ n : ℕ, ∀ p : Polynomial ℝ, p.natDegree ≤ n →
      ∃ factors : List (Polynomial ℝ),
        factors.prod = p ∧
        factors.length ≤ max p.natDegree 1 ∧
        ∀ q ∈ factors, q.natDegree ≤ 2 from h p.natDegree p le_rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro p hpn
    by_cases hdeg : p.natDegree ≤ 2
    · refine ⟨[p], List.prod_singleton, by simp, ?_⟩
      intro q hq
      rw [List.mem_singleton] at hq
      subst hq
      exact hdeg
    · have hgt : 2 < p.natDegree := lt_of_not_ge hdeg
      have hp0 : p ≠ 0 := fun hzero ↦ by rw [hzero, natDegree_zero] at hgt; omega
      have hp_unit : ¬ IsUnit p := fun hu ↦ by
        have h0 := natDegree_eq_zero_of_isUnit hu; omega
      have hp_nirr : ¬ Irreducible p := fun hirr ↦ absurd hirr.natDegree_le_two hdeg
      obtain ⟨a, b, rfl, ha_unit, hb_unit⟩ :
          ∃ a b : Polynomial ℝ, p = a * b ∧ ¬ IsUnit a ∧ ¬ IsUnit b := by
        by_contra hcon; push Not at hcon
        exact hp_nirr (irreducible_iff.mpr ⟨hp_unit, fun a b hab ↦ by
          by_contra hor; push Not at hor; exact absurd (hcon a b hab hor.1) hor.2⟩)
      have hpos : ∀ q : Polynomial ℝ, q ≠ 0 → ¬ IsUnit q → 1 ≤ q.natDegree := fun q hq0 hqu ↦ by
        by_contra hq_le
        have hq_eq : q = C (q.coeff 0) := eq_C_of_natDegree_eq_zero (by omega)
        have hc0 : q.coeff 0 ≠ 0 := fun hc ↦ hq0 (by rw [hq_eq, hc, map_zero])
        exact hqu (hq_eq ▸ isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc0))
      have ha0 : a ≠ 0 := fun h ↦ hp0 (by simp [h])
      have hb0 : b ≠ 0 := fun h ↦ hp0 (by simp [h])
      have ha_pos := hpos a ha0 ha_unit
      have hb_pos := hpos b hb0 hb_unit
      have hmul_deg : (a * b).natDegree = a.natDegree + b.natDegree := natDegree_mul ha0 hb0
      obtain ⟨fa, hfa_prod, hfa_len, hfa_deg⟩ := ih a.natDegree (by omega) a le_rfl
      obtain ⟨fb, hfb_prod, hfb_len, hfb_deg⟩ := ih b.natDegree (by omega) b le_rfl
      refine ⟨fa ++ fb, by rw [List.prod_append, hfa_prod, hfb_prod], ?_, ?_⟩
      · simp only [List.length_append]
        rw [max_eq_left ha_pos] at hfa_len
        rw [max_eq_left hb_pos] at hfb_len
        rw [hmul_deg]
        exact (Nat.add_le_add hfa_len hfb_len).trans (le_max_left _ _)
      · intro q hq
        rcases List.mem_append.mp hq with hqa | hqb
        · exact hfa_deg q hqa
        · exact hfb_deg q hqb

end Polynomial

/-! ### 2. Linear Convolution Chain, Block-Offset Ridge Encoding, and Shift Trick -/

namespace ConvolutionalNetwork

namespace EDCNN

open scoped RealInnerProductSpace

private lemma vecToPoly_comp_cast {m n : ℕ} (h : m = n) (u : Fin n → ℝ) :
    vecToPoly (u ∘ Fin.cast h) = vecToPoly u := by
  subst h
  rfl

private lemma filterToPoly_coeff_filter {s : ℕ} (W : Polynomial ℝ) (hW : W.natDegree ≤ s) :
    filterToPoly (fun r : Fin (s + 1) ↦ W.coeff r.val) = W := by
  rw [filterToPoly_def,
    Fin.sum_univ_eq_sum_range (fun r ↦ Polynomial.C (W.coeff r) * Polynomial.X ^ r) (s + 1)]
  exact (W.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le hW)).symm

private def linearConvChain {d s : ℕ} (w : ℕ → Fin (s + 1) → ℝ) (v : Fin d → ℝ) :
    (k : ℕ) → Fin (d + k * s) → ℝ
  | 0 => v ∘ Fin.cast (by simp)
  | k + 1 => fun j ↦
      expansiveConv (w k) (linearConvChain w v k)
        (j.cast (by rw [Nat.succ_mul, Nat.add_assoc]))

private lemma vecToPoly_linearConvChain {d s : ℕ} (w : ℕ → Fin (s + 1) → ℝ) (v : Fin d → ℝ)
    (k : ℕ) :
    vecToPoly (linearConvChain w v k) =
      (∏ r ∈ Finset.range k, filterToPoly (w r)) * vecToPoly v := by
  induction k with
  | zero =>
    simp only [Finset.prod_range_zero, one_mul]
    exact vecToPoly_comp_cast (by simp) v
  | succ k ih =>
    have hcomp : linearConvChain w v (k + 1) =
        expansiveConv (w k) (linearConvChain w v k) ∘
          Fin.cast (by rw [Nat.succ_mul, Nat.add_assoc]) := rfl
    rw [hcomp, vecToPoly_comp_cast, vecToPoly_expansiveConv, ih, Finset.prod_range_succ]
    ring

private def encodeRidgePoly {d M : ℕ} (a : Fin M → EuclideanSpace ℝ (Fin d)) : Polynomial ℝ :=
  ∑ m : Fin M, Polynomial.X ^ (m.val * d) *
    ∑ ℓ : Fin d, Polynomial.C ((a m).ofLp ℓ) * Polynomial.X ^ (d - 1 - ℓ.val)

private lemma coeff_encodeRidgePoly_mul_vecToPoly {d M : ℕ} (hd : 1 ≤ d)
    (a : Fin M → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) (m : Fin M) :
    (encodeRidgePoly a * vecToPoly x.ofLp).coeff (m.val * d + (d - 1)) = ⟪a m, x⟫ := by
  classical
  rw [encodeRidgePoly, vecToPoly_def, Finset.sum_mul]
  simp_rw [Finset.mul_sum, Finset.sum_mul, Polynomial.finsetSum_coeff]
  have hterm : ∀ (m' : Fin M) (ℓ k : Fin d),
      (Polynomial.X ^ (m'.val * d) *
        (Polynomial.C ((a m').ofLp ℓ) * Polynomial.X ^ (d - 1 - ℓ.val)) *
        (Polynomial.C (x.ofLp k) * Polynomial.X ^ k.val)).coeff (m.val * d + (d - 1)) =
      if m' = m ∧ k = ℓ then (a m').ofLp ℓ * x.ofLp k else 0 := by
    intro m' ℓ k
    have hpoly : Polynomial.X ^ (m'.val * d) *
          (Polynomial.C ((a m').ofLp ℓ) * Polynomial.X ^ (d - 1 - ℓ.val)) *
          (Polynomial.C (x.ofLp k) * Polynomial.X ^ k.val) =
        Polynomial.C ((a m').ofLp ℓ * x.ofLp k) *
          Polynomial.X ^ (m'.val * d + (d - 1 - ℓ.val) + k.val) := by
      rw [Polynomial.C_mul, pow_add, pow_add]
      ring
    rw [hpoly, Polynomial.coeff_C_mul_X_pow]
    have hidx : (m.val * d + (d - 1) = m'.val * d + (d - 1 - ℓ.val) + k.val) ↔
        (m' = m ∧ k = ℓ) := by
      constructor
      · intro heq
        have hℓ := ℓ.isLt
        have hk := k.isLt
        rcases lt_trichotomy m'.val m.val with hlt | heqm | hgt
        · have hle : (m'.val + 1) * d ≤ m.val * d := Nat.mul_le_mul_right d hlt
          rw [Nat.succ_mul] at hle
          omega
        · refine ⟨Fin.ext heqm, Fin.ext ?_⟩
          rw [heqm] at heq
          omega
        · have hle : (m.val + 1) * d ≤ m'.val * d := Nat.mul_le_mul_right d hgt
          rw [Nat.succ_mul] at hle
          omega
      · rintro ⟨rfl, rfl⟩
        have hk' := k.isLt
        omega
    split_ifs with h1 h2 h2
    · rfl
    · exact False.elim (h2 (hidx.mp h1))
    · exact False.elim (h1 (hidx.mpr h2))
    · rfl
  simp_rw [hterm]
  have hcollapse : ∀ m' : Fin M,
      (∑ k : Fin d, ∑ ℓ : Fin d, if m' = m ∧ k = ℓ then (a m').ofLp ℓ * x.ofLp k else 0) =
      if m' = m then ∑ ℓ : Fin d, (a m).ofLp ℓ * x.ofLp ℓ else 0 := by
    intro m'
    by_cases hm : m' = m
    · subst hm
      simp only [true_and, ↓reduceIte]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
      simp [Finset.sum_ite_eq']
    · simp only [hm, false_and, ↓reduceIte, Finset.sum_const_zero]
  have hsum : (∑ m' : Fin M, ∑ k : Fin d, ∑ ℓ : Fin d,
      if m' = m ∧ k = ℓ then (a m').ofLp ℓ * x.ofLp k else 0) =
      ∑ m' : Fin M, if m' = m then ∑ ℓ : Fin d, (a m).ofLp ℓ * x.ofLp ℓ else 0 :=
    Finset.sum_congr rfl fun m' _ ↦ hcollapse m'
  rw [hsum]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  rw [RCLike.inner_apply, conj_trivial, mul_comm]

private lemma abs_expansiveConv_le {D s : ℕ} (w : Fin (s + 1) → ℝ) (v : Fin D → ℝ)
    {M : ℝ} (hM : 0 ≤ M) (hv : ∀ ℓ, |v ℓ| ≤ M) (j : Fin (D + s)) :
    |expansiveConv w v j| ≤ (D : ℝ) * (∑ r : Fin (s + 1), |w r|) * M := by
  rw [expansiveConv_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hsumw : 0 ≤ ∑ r : Fin (s + 1), |w r| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hterm : ∀ ℓ : Fin D,
      |if h : ℓ.val ≤ j.val ∧ j.val - ℓ.val ≤ s then
        w ⟨j.val - ℓ.val, by omega⟩ * v ℓ else 0| ≤
      (∑ r : Fin (s + 1), |w r|) * M := by
    intro ℓ
    split_ifs with h
    · rw [abs_mul]
      refine mul_le_mul ?_ (hv ℓ) (abs_nonneg _) hsumw
      exact Finset.single_le_sum (fun r _ ↦ abs_nonneg (w r)) (Finset.mem_univ _)
    · rw [abs_zero]
      exact mul_nonneg hsumw hM
  exact (Finset.sum_le_sum fun ℓ _ ↦ hterm ℓ).trans_eq (by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc])

private def linBound (d s : ℕ) (R : ℝ) (w : ℕ → Fin (s + 1) → ℝ) : ℕ → ℝ
  | 0 => max 0 R
  | k + 1 => ((d + k * s : ℕ) : ℝ) * (∑ r : Fin (s + 1), |w k r|) * linBound d s R w k

private lemma linBound_nonneg (d s : ℕ) (R : ℝ) (w : ℕ → Fin (s + 1) → ℝ) (k : ℕ) :
    0 ≤ linBound d s R w k := by
  induction k with
  | zero => exact le_max_left 0 R
  | succ k ih =>
    rw [linBound]
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
      (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)) ih

private lemma abs_linearConvChain_le {d s : ℕ} (R : ℝ) (w : ℕ → Fin (s + 1) → ℝ)
    {x : EuclideanSpace ℝ (Fin d)} (hx : ‖x‖ ≤ R) (k : ℕ) (j : Fin (d + k * s)) :
    |linearConvChain w x.ofLp k j| ≤ linBound d s R w k := by
  induction k with
  | zero =>
    change |(x.ofLp ∘ Fin.cast (by simp)) j| ≤ max 0 R
    have hcoord : |x.ofLp (j.cast (by simp))| ≤ ‖x‖ := PiLp.norm_apply_le x (j.cast (by simp))
    exact hcoord.trans (hx.trans (le_max_right 0 R))
  | succ k ih =>
    change |expansiveConv (w k) (linearConvChain w x.ofLp k)
        (j.cast (by rw [Nat.succ_mul, Nat.add_assoc]))| ≤
      ((d + k * s : ℕ) : ℝ) * (∑ r : Fin (s + 1), |w k r|) * linBound d s R w k
    exact abs_expansiveConv_le (w k) (linearConvChain w x.ofLp k)
      (linBound_nonneg d s R w k) ih _

private def shiftState (d s : ℕ) (R : ℝ) (w : ℕ → Fin (s + 1) → ℝ) :
    (k : ℕ) → Fin (d + k * s) → ℝ
  | 0 => 0
  | k + 1 =>
      let prev : Fin (d + (k + 1) * s) → ℝ := fun j ↦
        expansiveConv (w k) (shiftState d s R w k)
          (j.cast (by rw [Nat.succ_mul, Nat.add_assoc]))
      let C : ℝ := linBound d s R w (k + 1) + ∑ j : Fin (d + (k + 1) * s), |prev j|
      fun j ↦ prev j + C

private def shiftBias (d s : ℕ) (R : ℝ) (w : ℕ → Fin (s + 1) → ℝ) (k : ℕ) :
    Fin (d + (k + 1) * s) → ℝ :=
  fun _ ↦
    linBound d s R w (k + 1) +
      ∑ j' : Fin (d + (k + 1) * s),
        |expansiveConv (w k) (shiftState d s R w k)
          (j'.cast (by rw [Nat.succ_mul, Nat.add_assoc]))|

private lemma shiftState_succ (d s : ℕ) (R : ℝ) (w : ℕ → Fin (s + 1) → ℝ) (k : ℕ)
    (j : Fin (d + (k + 1) * s)) :
    shiftState d s R w (k + 1) j =
      expansiveConv (w k) (shiftState d s R w k)
        (j.cast (by rw [Nat.succ_mul, Nat.add_assoc])) + shiftBias d s R w k j := rfl

private lemma zero_le_linearConvChain_add_shiftState {d s : ℕ} (R : ℝ)
    (w : ℕ → Fin (s + 1) → ℝ) {x : EuclideanSpace ℝ (Fin d)} (hx : ‖x‖ ≤ R) (k : ℕ)
    (j : Fin (d + (k + 1) * s)) :
    0 ≤ linearConvChain w x.ofLp (k + 1) j + shiftState d s R w (k + 1) j := by
  rw [shiftState_succ, shiftBias]
  set prev : Fin (d + (k + 1) * s) → ℝ := fun j' ↦
    expansiveConv (w k) (shiftState d s R w k)
      (j'.cast (by rw [Nat.succ_mul, Nat.add_assoc]))
  have h1 : |linearConvChain w x.ofLp (k + 1) j| ≤ linBound d s R w (k + 1) :=
    abs_linearConvChain_le R w hx (k + 1) j
  have h2 : |prev j| ≤ ∑ j' : Fin (d + (k + 1) * s), |prev j'| :=
    Finset.single_le_sum (fun j' _ ↦ abs_nonneg (prev j')) (Finset.mem_univ j)
  have h3 : -(linearConvChain w x.ofLp (k + 1) j + prev j) ≤
      |linearConvChain w x.ofLp (k + 1) j| + |prev j| :=
    (neg_le_abs _).trans (abs_add_le _ _)
  linarith

private lemma list_prod_getElem_prefix {α : Type*} [CommMonoid α] (l : List α) :
    (∏ k ∈ Finset.range l.length, if hk : k < l.length then l[k] else 1) = l.prod := by
  induction l with
  | nil => simp
  | cons a t ih =>
    change (∏ k ∈ Finset.range (t.length + 1),
        if hk : k < t.length + 1 then (a :: t)[k] else 1) = (a :: t).prod
    rw [Finset.prod_range_succ', mul_comm, List.prod_cons]
    simp only [Nat.zero_lt_succ, ↓reduceDIte, List.getElem_cons_zero]
    congr 1
    refine (Finset.prod_congr rfl fun k hk ↦ ?_).trans ih
    have hk' : k < t.length := Finset.mem_range.mp hk
    simp [hk']

private lemma prod_padded_list {L₀ : ℕ} (factors : List (Polynomial ℝ))
    (hlen : factors.length ≤ L₀) :
    (∏ k ∈ Finset.range L₀, if hk : k < factors.length then factors[k] else 1) =
      factors.prod := by
  have hL : L₀ = factors.length + (L₀ - factors.length) := (Nat.add_sub_of_le hlen).symm
  conv_lhs => rw [hL, Finset.prod_range_add]
  have htail : (∏ k ∈ Finset.range (L₀ - factors.length),
      if hk : factors.length + k < factors.length then factors[factors.length + k] else 1) = 1 :=
    Finset.prod_eq_one fun k _ ↦ by simp [Nat.not_lt.mpr (Nat.le_add_right _ _)]
  rw [htail, mul_one]
  exact list_prod_getElem_prefix factors

private lemma hiddenState_cast_val {d L s : ℕ} (θ : Params d L s)
    (x : EuclideanSpace ℝ (Fin d)) {a b : Fin (L + 1)} (hab : a = b)
    (j : Fin (d + a.val * s)) :
    hiddenState θ x a j = hiddenState θ x b (j.cast (by rw [hab])) := by
  subst hab
  rfl

private def shiftParams {d s : ℕ} (L' : ℕ) (R : ℝ) (w : ℕ → Fin (s + 1) → ℝ)
    (bFinal outW : Fin (d + (L' + 1) * s) → ℝ) : Params d (L' + 1) s where
  filters k := w k.val
  biases := Fin.lastCases (motive := fun k : Fin (L' + 1) ↦ Fin (d + (k.val + 1) * s) → ℝ)
    (fun j ↦ bFinal j -
      expansiveConv (w L') (shiftState d s R w L')
        (j.cast (by rw [Fin.val_last, Nat.succ_mul, Nat.add_assoc])))
    (fun k' ↦ shiftBias d s R w k'.val)
  outWeights := outW

private lemma hiddenState_shiftParams_le {d s : ℕ} (L' : ℕ) {R : ℝ}
    (w : ℕ → Fin (s + 1) → ℝ) (bFinal outW : Fin (d + (L' + 1) * s) → ℝ)
    {x : EuclideanSpace ℝ (Fin d)} (hx : ‖x‖ ≤ R) (k : ℕ) (hk : k ≤ L') :
    hiddenState (shiftParams L' R w bFinal outW) x ⟨k, by omega⟩ =
      linearConvChain w x.ofLp k + shiftState d s R w k := by
  let θ := shiftParams L' R w bFinal outW
  induction k with
  | zero =>
    have hz : (⟨0, by omega⟩ : Fin (L' + 2)) = 0 := rfl
    funext j
    rw [hiddenState_cast_val θ x hz, hiddenState_zero]
    simp [linearConvChain, shiftState]
  | succ k ih =>
    let k' : Fin L' := ⟨k, by omega⟩
    have hsucc : (⟨k + 1, by omega⟩ : Fin (L' + 2)) = k'.castSucc.succ := by ext; rfl
    have hprev_eq : hiddenState θ x k'.castSucc.castSucc =
        linearConvChain w x.ofLp k + shiftState d s R w k := by
      have hcast : (k'.castSucc.castSucc : Fin (L' + 2)) = ⟨k, by omega⟩ := by ext; rfl
      funext i
      rw [hiddenState_cast_val θ x hcast]
      exact congrFun (ih (by omega)) i
    funext j
    rw [hiddenState_cast_val θ x hsucc, hiddenState_succ]
    dsimp only
    have hf : θ.filters k'.castSucc = w k := rfl
    have hb : ∀ j' : Fin (d + (k'.castSucc.val + 1) * s),
        θ.biases k'.castSucc j' = shiftBias d s R w k j := fun j' ↦ by
      dsimp only [θ, shiftParams]
      rw [Fin.lastCases_castSucc k']
      simp [shiftBias, k']
    rw [hf, hb, hprev_eq, expansiveConv_add_right]
    simp only [Pi.add_apply, Fin.cast_cast]
    have hlin : ∀ h, expansiveConv (w k) (linearConvChain w x.ofLp k) (j.cast h) =
        linearConvChain w x.ofLp (k + 1) j := fun _ ↦
      congrArg (expansiveConv (w k) (linearConvChain w x.ofLp k)) (Fin.ext rfl)
    have hsh : ∀ h, expansiveConv (w k) (shiftState d s R w k) (j.cast h) =
        expansiveConv (w k) (shiftState d s R w k)
          (j.cast (by rw [Nat.succ_mul, Nat.add_assoc])) := fun _ ↦
      congrArg (expansiveConv (w k) (shiftState d s R w k)) (Fin.ext rfl)
    rw [hlin, hsh]
    have hsh2 : expansiveConv (w k) (shiftState d s R w k)
          (j.cast (by rw [Nat.succ_mul, Nat.add_assoc])) + shiftBias d s R w k j =
        shiftState d s R w (k + 1) j := rfl
    rw [add_assoc, hsh2]
    exact max_eq_right (zero_le_linearConvChain_add_shiftState R w hx k j)

private lemma eval_shiftParams {d s : ℕ} (L' : ℕ) {R : ℝ} (w : ℕ → Fin (s + 1) → ℝ)
    (bFinal outW : Fin (d + (L' + 1) * s) → ℝ) {x : EuclideanSpace ℝ (Fin d)} (hx : ‖x‖ ≤ R) :
    eval (shiftParams L' R w bFinal outW) x =
      ∑ j : Fin (d + (L' + 1) * s),
        outW j * max 0 (linearConvChain w x.ofLp (L' + 1) j + bFinal j) := by
  let θ := shiftParams L' R w bFinal outW
  have hlast_succ : (Fin.last (L' + 1) : Fin (L' + 2)) = (Fin.last L').succ := by ext; simp
  have hprev_last : hiddenState θ x (Fin.last L').castSucc =
      linearConvChain w x.ofLp L' + shiftState d s R w L' := by
    have hcast : ((Fin.last L').castSucc : Fin (L' + 2)) = ⟨L', by omega⟩ := by ext; simp
    funext i
    rw [hiddenState_cast_val θ x hcast]
    exact congrFun (hiddenState_shiftParams_le L' w bFinal outW hx L' le_rfl) i
  have hhid_last : ∀ j : Fin (d + (L' + 1) * s),
      hiddenState θ x (Fin.last (L' + 1)) j =
        max 0 (linearConvChain w x.ofLp (L' + 1) j + bFinal j) := fun j ↦ by
    rw [hiddenState_cast_val θ x hlast_succ, hiddenState_succ]
    dsimp only
    have hf : θ.filters (Fin.last L') = w L' := by simp [θ, shiftParams]
    have hb : ∀ j' : Fin (d + ((Fin.last L').val + 1) * s),
        θ.biases (Fin.last L') j' =
          bFinal (j'.cast (by simp [Fin.val_last])) -
            expansiveConv (w L') (shiftState d s R w L')
              (j'.cast (by rw [Fin.val_last, Nat.succ_mul, Nat.add_assoc])) := fun j' ↦ by
      simp [θ, shiftParams, Fin.lastCases_last]
    rw [hf, hb, hprev_last, expansiveConv_add_right]
    simp only [Pi.add_apply, Fin.cast_cast]
    have hlin : ∀ h, expansiveConv (w L') (linearConvChain w x.ofLp L') (j.cast h) =
        linearConvChain w x.ofLp (L' + 1) j := fun _ ↦
      congrArg (expansiveConv (w L') (linearConvChain w x.ofLp L')) (Fin.ext rfl)
    have hsh : ∀ h1 h2,
        expansiveConv (w L') (shiftState d s R w L') (j.cast h1) =
        expansiveConv (w L') (shiftState d s R w L') (j.cast h2) := fun _ _ ↦
      congrArg (expansiveConv (w L') (shiftState d s R w L')) (Fin.ext rfl)
    have hbf : ∀ h, bFinal (j.cast h) = bFinal j := fun _ ↦ congrArg bFinal (Fin.ext rfl)
    rw [hlin, hbf, hsh _ (by rw [Nat.succ_mul, Nat.add_assoc])]
    ring_nf
  change eval θ x = _
  rw [eval_def]
  simp_rw [hhid_last]
  rfl

/-- **Exact realization of finite ReLU ridge sums on compact sets by `EDCNN`s**: for `1 ≤ d`,
`2 ≤ s`, compact `K ⊆ EuclideanSpace ℝ (Fin d)`, and any finite sum
`∑ m : Fin M, c m * max 0 (⟪a m, x⟫ + b m)`, there exist depth `L₀ ≥ 1` and parameters
`θ : Params d L₀ s` whose evaluation agrees identically with the ridge sum on `K`. -/
theorem exists_eval_eq_sum_relu_of_isCompact {d s M : ℕ} (hd : 1 ≤ d) (hs : 2 ≤ s)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K) (c b : Fin M → ℝ)
    (a : Fin M → EuclideanSpace ℝ (Fin d)) :
    ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∃ θ : Params d L₀ s,
      ∀ x ∈ K, eval θ x = ∑ m : Fin M, c m * max 0 (⟪a m, x⟫ + b m) := by
  obtain ⟨factors, hprod, _, hdeg⟩ :=
    Polynomial.exists_list_prod_natDegree_le_two (encodeRidgePoly a)
  let L₀ : ℕ := max factors.length (max 1 (M * d))
  have hlen : factors.length ≤ L₀ := le_max_left _ _
  have hL₀ : 1 ≤ L₀ := (le_max_left 1 (M * d)).trans (le_max_right _ _)
  have hMd : M * d ≤ L₀ := (le_max_right 1 (M * d)).trans (le_max_right _ _)
  obtain ⟨L', hLL'⟩ : ∃ L' : ℕ, L₀ = L' + 1 := ⟨L₀ - 1, (Nat.sub_add_cancel hL₀).symm⟩
  let W : ℕ → Polynomial ℝ := fun k ↦ if hk : k < factors.length then factors[k] else 1
  have hW_deg : ∀ k : ℕ, (W k).natDegree ≤ s := fun k ↦ by
    by_cases hk : k < factors.length
    · simp only [W, hk, ↓reduceDIte]
      exact (hdeg factors[k] (List.getElem_mem hk)).trans hs
    · simp only [W, hk, ↓reduceDIte, Polynomial.natDegree_one]
      exact Nat.zero_le s
  let w : ℕ → Fin (s + 1) → ℝ := fun k r ↦ (W k).coeff r.val
  have hw_poly : ∀ k : ℕ, filterToPoly (w k) = W k := fun k ↦
    filterToPoly_coeff_filter (W k) (hW_deg k)
  have hprod_W : (∏ k ∈ Finset.range (L' + 1), filterToPoly (w k)) = encodeRidgePoly a := by
    simp_rw [hw_poly]
    rw [← hLL', ← hprod]
    exact prod_padded_list factors hlen
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin d))
  have hK_norm : ∀ x ∈ K, ‖x‖ ≤ R := fun x hx ↦ by
    simpa [Metric.mem_closedBall, dist_zero_right] using hR hx
  have hjm_lt : ∀ m : Fin M, m.val * d + (d - 1) < d + (L' + 1) * s := fun m ↦ by
    have hm := m.isLt
    have hm1 : (m.val + 1) * d ≤ M * d := Nat.mul_le_mul_right d hm
    rw [Nat.succ_mul] at hm1
    have hL1 : M * d ≤ (L' + 1) * s :=
      (hLL' ▸ hMd).trans (Nat.le_mul_of_pos_right (L' + 1) (by omega))
    omega
  let idx : Fin M → Fin (d + (L' + 1) * s) := fun m ↦ ⟨m.val * d + (d - 1), hjm_lt m⟩
  have hidx_inj : Function.Injective idx := fun m₁ m₂ heq ↦ by
    have hv := congrArg Fin.val heq
    dsimp only [idx] at hv
    exact Fin.ext (Nat.eq_of_mul_eq_mul_right hd (by omega))
  let bFinal : Fin (d + (L' + 1) * s) → ℝ := fun j ↦ ∑ m : Fin M, if idx m = j then b m else 0
  let outW : Fin (d + (L' + 1) * s) → ℝ := fun j ↦ ∑ m : Fin M, if idx m = j then c m else 0
  refine ⟨L' + 1, by omega, shiftParams L' R w bFinal outW, fun x hx ↦ ?_⟩
  rw [eval_shiftParams L' w bFinal outW (hK_norm x hx)]
  have hsum_j : (∑ j : Fin (d + (L' + 1) * s),
        (∑ m : Fin M, if idx m = j then c m else 0) *
          max 0 (linearConvChain w x.ofLp (L' + 1) j + bFinal j)) =
      ∑ m : Fin M, c m * max 0 (linearConvChain w x.ofLp (L' + 1) (idx m) + bFinal (idx m)) := by
    calc
      (∑ j : Fin (d + (L' + 1) * s), (∑ m : Fin M, if idx m = j then c m else 0) *
            max 0 (linearConvChain w x.ofLp (L' + 1) j + bFinal j))
        = ∑ j : Fin (d + (L' + 1) * s), ∑ m : Fin M, if idx m = j then
            c m * max 0 (linearConvChain w x.ofLp (L' + 1) j + bFinal j) else 0 :=
          Finset.sum_congr rfl fun j _ ↦ by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun m _ ↦ by split_ifs <;> ring
      _ = ∑ m : Fin M, ∑ j : Fin (d + (L' + 1) * s), if idx m = j then
            c m * max 0 (linearConvChain w x.ofLp (L' + 1) j + bFinal j) else 0 := Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun m _ ↦ by simp [Finset.sum_ite_eq]
  rw [hsum_j]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hb_at : bFinal (idx m) = b m := by simp [bFinal, hidx_inj.eq_iff, Finset.sum_ite_eq']
  have hlin_at : linearConvChain w x.ofLp (L' + 1) (idx m) = ⟪a m, x⟫ := by
    have hc1 : (vecToPoly (linearConvChain w x.ofLp (L' + 1))).coeff (m.val * d + (d - 1)) =
        linearConvChain w x.ofLp (L' + 1) (idx m) := by
      rw [coeff_vecToPoly]; simp [idx, hjm_lt m]
    rw [← hc1, vecToPoly_linearConvChain, hprod_W, coeff_encodeRidgePoly_mul_vecToPoly hd a x m]
  rw [hb_at, hlin_at]

/-- **Exact realization of shallow ReLU ridge networks on compact sets by `EDCNN`s**: for `1 ≤ d`,
`2 ≤ s`, compact `K ⊆ EuclideanSpace ℝ (Fin d)`, and any shallow ReLU ridge network
`Real.reluRidgeNet c a b bias`, there exist depth `L₀ ≥ 1` and `θ : Params d L₀ s` with
`eval θ x = Real.reluRidgeNet c a b bias x` for all `x ∈ K`. -/
theorem exists_eval_eq_reluRidgeNet_of_isCompact {d s N : ℕ} (hd : 1 ≤ d) (hs : 2 ≤ s)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K) (c : Fin N → ℝ)
    (a : Fin N → EuclideanSpace ℝ (Fin d)) (b : Fin N → ℝ) (bias : ℝ) :
    ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∃ θ : Params d L₀ s,
      ∀ x ∈ K, eval θ x = Real.reluRidgeNet c a b bias x := by
  obtain ⟨L₀, hL₀, θ, hθ⟩ := exists_eval_eq_sum_relu_of_isCompact hd hs hK
    (Fin.snoc c bias) (Fin.snoc b 1) (Fin.snoc a 0)
  refine ⟨L₀, hL₀, θ, fun x hx ↦ ?_⟩
  rw [hθ x hx, Fin.sum_univ_castSucc, Real.reluRidgeNet_def]
  simp only [Fin.snoc_castSucc, Fin.snoc_last, inner_zero_left, zero_add, max_eq_right zero_le_one,
    mul_one, Real.relu_def]
  rw [add_comm]

/-! ### 3. Universal Approximation Theorems for `EDCNN`s -/

/-- **Uniform compact universal approximation theorem for `EDCNN`s**: for `2 ≤ s ≤ d`, compact
`K ⊆ EuclideanSpace ℝ (Fin d)`, continuous `f` on `K`, and `0 < ε`, there exists `L₀ ≥ 1` such
that for every depth `L ≥ L₀`, some `θ : Params d L s` approximates `f` uniformly within `ε` on
`K`. -/
theorem exists_eval_abs_sub_lt_of_isCompact {d s : ℕ} (hs : 2 ≤ s) (hsd : s ≤ d)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContinuousOn f K) {ε : ℝ} (hε : 0 < ε) :
    ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L ≥ L₀, ∃ θ : Params d L s, ∀ x ∈ K, |f x - eval θ x| < ε := by
  have hd : 1 ≤ d := by omega
  obtain ⟨N, c, a, b, bias, hridge⟩ :=
    Real.exists_reluRidgeNet_euclidean_abs_sub_lt_of_isCompact hK hf hε
  obtain ⟨L₀, hL₀, θ₀, hθ₀⟩ :=
    exists_eval_eq_reluRidgeNet_of_isCompact hd hs hK c a b bias
  refine ⟨L₀, hL₀, fun L hL ↦ ?_⟩
  obtain ⟨θ, hθ⟩ := mem_hypothesisSpace_iff.mp
    (hypothesisSpace_mono hL₀ hL (eval_mem_hypothesisSpace θ₀))
  refine ⟨θ, fun x hx ↦ ?_⟩
  have hval : eval θ x = Real.reluRidgeNet c a b bias x := by
    rw [hθ, hθ₀ x hx]
  rw [hval]
  exact hridge x hx

/-- **Sequential uniform convergence in `EDCNN` hypothesis spaces**: under `2 ≤ s ≤ d` and
`ContinuousOn f K` on compact `K`, there is a sequence `h L ∈ hypothesisSpace d L s` (`L ≥ 1`)
whose uniform error `sSup ((fun x ↦ |f x - h L x|) '' K)` converges to `0` as `L → ∞`. -/
theorem exists_seq_mem_hypothesisSpace_tendsto {d s : ℕ} (hs : 2 ≤ s) (hsd : s ≤ d)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContinuousOn f K) :
    ∃ h : ℕ → EuclideanSpace ℝ (Fin d) → ℝ,
      (∀ L ≥ 1, h L ∈ hypothesisSpace d L s) ∧
      Filter.Tendsto (fun L ↦ sSup ((fun x ↦ |f x - h L x|) '' K)) Filter.atTop (nhds 0) := by
  by_cases hKne : K.Nonempty
  · have hchoose : ∀ n : ℕ, ∃ L₀ : ℕ, 1 ≤ L₀ ∧
        ∀ L ≥ L₀, ∃ θ : Params d L s, ∀ x ∈ K, |f x - eval θ x| < 1 / ((n : ℝ) + 1) :=
      fun n ↦ exists_eval_abs_sub_lt_of_isCompact hs hsd hK hf (by positivity)
    let getDepth : ℕ → ℕ := fun n ↦ Classical.choose (hchoose n)
    let Lseq : ℕ → ℕ := Nat.rec (getDepth 0) fun n prev ↦ max (prev + 1) (getDepth (n + 1))
    have hLseq_strict : StrictMono Lseq := strictMono_nat_of_lt_succ fun n ↦
      lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
    have hLseq_pos : ∀ n : ℕ, 1 ≤ Lseq n := fun n ↦
      (Classical.choose_spec (hchoose 0)).1.trans (hLseq_strict.monotone (Nat.zero_le n))
    have hg_ex : ∀ n : ℕ, ∃ θ : Params d (Lseq n) s,
        ∀ x ∈ K, |f x - eval θ x| < 1 / ((n : ℝ) + 1) := fun n ↦
      (Classical.choose_spec (hchoose n)).2 (Lseq n) (by
        cases n with | zero => exact le_rfl | succ n => exact le_max_right _ _)
    let gseq : ℕ → EuclideanSpace ℝ (Fin d) → ℝ := fun n ↦ eval (Classical.choose (hg_ex n))
    let idxOf : ℕ → ℕ :=
      Nat.rec 0 fun L prev ↦ if Lseq (prev + 1) ≤ L + 1 then prev + 1 else prev
    have hidx_zero : ∀ L : ℕ, L < Lseq 0 → idxOf L = 0 := by
      intro L
      induction L with
      | zero => intro _; rfl
      | succ L ih =>
        intro hlt
        change (if Lseq (idxOf L + 1) ≤ L + 1 then idxOf L + 1 else idxOf L) = 0
        rw [ih (Nat.lt_of_succ_lt hlt)]
        simp [Nat.not_le.mpr (lt_of_lt_of_le hlt (hLseq_strict Nat.zero_lt_one).le)]
    have hidx_le : ∀ L : ℕ, Lseq 0 ≤ L → Lseq (idxOf L) ≤ L := by
      intro L
      induction L with
      | zero => intro h0; have := hLseq_pos 0; omega
      | succ L ih =>
        intro hle
        change Lseq (if Lseq (idxOf L + 1) ≤ L + 1 then idxOf L + 1 else idxOf L) ≤ L + 1
        split_ifs with hcond
        · exact hcond
        · rcases le_or_gt (Lseq 0) L with hL0 | hL0
          · exact (ih hL0).trans (Nat.le_succ L)
          · rw [hidx_zero L hL0]; exact hle
    have hle_idx : ∀ L n : ℕ, Lseq n ≤ L → n ≤ idxOf L := by
      intro L
      induction L with
      | zero => intro n hn; have := hLseq_pos n; omega
      | succ L ih =>
        intro n hn
        cases n with
        | zero => exact Nat.zero_le _
        | succ n =>
          have ihn : n ≤ idxOf L := ih n (by
            have hlt : Lseq n < Lseq (n + 1) := hLseq_strict (Nat.lt_succ_self n)
            omega)
          change n + 1 ≤ if Lseq (idxOf L + 1) ≤ L + 1 then idxOf L + 1 else idxOf L
          split_ifs with hcond
          · exact Nat.add_le_add_right ihn 1
          · rcases lt_or_ge (idxOf L) (n + 1) with hlt | hle
            · have heq : idxOf L = n := by omega
              rw [heq] at hcond; exact False.elim (hcond hn)
            · exact hle
    let h : ℕ → EuclideanSpace ℝ (Fin d) → ℝ := fun (L : ℕ) ↦
      @ite _ (Lseq 0 ≤ L) (Nat.decLe (Lseq 0) L) (gseq (idxOf L)) 0
    refine ⟨h, fun L _ ↦ ?_, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
    · rcases le_or_gt (Lseq 0) L with h0 | hlt
      · rw [show h L = gseq (idxOf L) from by simp [h, h0]]
        exact hypothesisSpace_mono (hLseq_pos (idxOf L)) (hidx_le L h0)
          (eval_mem_hypothesisSpace (Classical.choose (hg_ex (idxOf L))))
      · have hnot : ¬ Lseq 0 ≤ L := Nat.not_le_of_gt hlt
        rw [show h L = 0 from by simp [h, hnot]]
        exact zero_mem_hypothesisSpace d L s
    · obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
      refine ⟨Lseq N, fun L hL ↦ ?_⟩
      have h0 : Lseq 0 ≤ L := (hLseq_strict.monotone (Nat.zero_le N)).trans hL
      have hNm : N ≤ idxOf L := hle_idx L N hL
      have hh_eq : h L = gseq (idxOf L) := by simp [h, h0]
      have hpt : ∀ x ∈ K, |f x - h L x| ≤ 1 / ((N : ℝ) + 1) := fun x hx ↦ by
        rw [hh_eq]
        exact (Classical.choose_spec (hg_ex (idxOf L)) x hx).le.trans
          (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hNm 1))
      have himg_ne : ((fun x ↦ |f x - h L x|) '' K).Nonempty := hKne.image _
      have himg_bdd : BddAbove ((fun x ↦ |f x - h L x|) '' K) :=
        ⟨1 / ((N : ℝ) + 1), by rintro y ⟨x, hx, rfl⟩; exact hpt x hx⟩
      obtain ⟨x₀, hx₀⟩ := hKne
      have hnonneg : 0 ≤ sSup ((fun x ↦ |f x - h L x|) '' K) :=
        (abs_nonneg _).trans (le_csSup himg_bdd ⟨x₀, hx₀, rfl⟩)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]
      exact (csSup_le himg_ne (by rintro y ⟨x, hx, rfl⟩; exact hpt x hx)).trans_lt hN
  · rw [Set.not_nonempty_iff_eq_empty] at hKne
    refine ⟨fun _ _ ↦ 0, fun L _ ↦ zero_mem_hypothesisSpace d L s, ?_⟩
    simp [hKne]

private lemma integral_sq_sub_le_of_ae_abs_le_euclid {d : ℕ}
    {μ : MeasureTheory.Measure (EuclideanSpace ℝ (Fin d))} [MeasureTheory.IsFiniteMeasure μ]
    {K : Set (EuclideanSpace ℝ (Fin d))} (hsupp : μ Kᶜ = 0)
    {g₁ g₂ : EuclideanSpace ℝ (Fin d) → ℝ} (hg₁ : Continuous g₁) (hg₂ : Continuous g₂)
    {C : ℝ} (hbd : ∀ x ∈ K, |g₁ x - g₂ x| ≤ C) :
    MeasureTheory.Integrable (fun x ↦ (g₁ x - g₂ x) ^ 2) μ ∧
      ∫ x, (g₁ x - g₂ x) ^ 2 ∂μ ≤ C ^ 2 * μ.real Set.univ := by
  have hae : ∀ᵐ x ∂μ, x ∈ K := MeasureTheory.ae_iff.mpr hsupp
  have hpt : ∀ᵐ x ∂μ, (g₁ x - g₂ x) ^ 2 ≤ C ^ 2 := by
    filter_upwards [hae] with x hx
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hbd x hx) 2
  have hmeas : MeasureTheory.AEStronglyMeasurable (fun x ↦ (g₁ x - g₂ x) ^ 2) μ :=
    ((continuous_pow 2).comp (hg₁.sub hg₂)).aestronglyMeasurable
  have hint : MeasureTheory.Integrable (fun x ↦ (g₁ x - g₂ x) ^ 2) μ :=
    (MeasureTheory.integrable_const (C ^ 2)).mono' hmeas <| by
      filter_upwards [hpt] with x hx
      rwa [Real.norm_of_nonneg (sq_nonneg _)]
  have hle : ∫ x, (g₁ x - g₂ x) ^ 2 ∂μ ≤ C ^ 2 * μ.real Set.univ :=
    (MeasureTheory.integral_mono_ae hint (MeasureTheory.integrable_const (C ^ 2)) hpt).trans_eq
      (by rw [MeasureTheory.integral_const, smul_eq_mul, mul_comm])
  exact ⟨hint, hle⟩

/-- **`L²(μ)` universal approximation theorem for `EDCNN`s** on compactly supported finite Borel
measures: for `2 ≤ s ≤ d`, compact `K ⊆ EuclideanSpace ℝ (Fin d)`, finite Borel measure `μ` with
`μ Kᶜ = 0`, `f` in `ℒ²(μ)`, and `0 < ε`, there exists `L₀ ≥ 1` such that every depth `L ≥ L₀`
contains an `EDCNN` approximating `f` within `ε` in squared `L²(μ)` integral. -/
theorem exists_eval_integral_sq_lt_of_memLp {d s : ℕ} (hs : 2 ≤ s) (hsd : s ≤ d)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K)
    {μ : MeasureTheory.Measure (EuclideanSpace ℝ (Fin d))} [MeasureTheory.IsFiniteMeasure μ]
    (hsupp : μ Kᶜ = 0) {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : MeasureTheory.MemLp f 2 μ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L ≥ L₀, ∃ θ : Params d L s,
      ∫ x, (f x - eval θ x) ^ 2 ∂μ < ε := by
  have hf' : MeasureTheory.MemLp f (ENNReal.ofReal 2) μ := by simpa using hf
  obtain ⟨g, hg_int, hg_mem⟩ := hf'.exists_boundedContinuous_integral_rpow_sub_le
    (p := 2) (by norm_num) (by positivity : 0 < ε / 4)
  have hg_mem2 : MeasureTheory.MemLp g 2 μ := by simpa using hg_mem
  have hfg_int : MeasureTheory.Integrable (fun x ↦ (f x - g x) ^ 2) μ :=
    (hf.sub hg_mem2).integrable_sq
  have hfg_bd : ∫ x, (f x - g x) ^ 2 ∂μ ≤ ε / 4 := by
    simpa [Real.norm_eq_abs, sq_abs] using hg_int
  set M : ℝ := μ.real Set.univ
  have hM : 0 ≤ M := MeasureTheory.measureReal_nonneg
  set δ : ℝ := Real.sqrt (ε / (4 * (M + 1)))
  have hδpos : 0 < δ := Real.sqrt_pos.mpr (div_pos hε (by linarith))
  obtain ⟨L₀, hL₀, happrox⟩ :=
    exists_eval_abs_sub_lt_of_isCompact hs hsd hK g.continuous.continuousOn hδpos
  refine ⟨L₀, hL₀, fun L hL ↦ ?_⟩
  obtain ⟨θ, hθ⟩ := happrox L hL
  obtain ⟨hgθ_int, hgθ_bd⟩ := integral_sq_sub_le_of_ae_abs_le_euclid hsupp
    g.continuous (continuous_eval θ) (fun x hx ↦ (hθ x hx).le)
  have hdom_int : MeasureTheory.Integrable
      (fun x ↦ 2 * (f x - g x) ^ 2 + 2 * (g x - eval θ x) ^ 2) μ :=
    (hfg_int.const_mul 2).add (hgθ_int.const_mul 2)
  have hpt_le : ∀ x, (f x - eval θ x) ^ 2 ≤ 2 * (f x - g x) ^ 2 + 2 * (g x - eval θ x) ^ 2 :=
    fun x ↦ by nlinarith [sq_nonneg ((f x - g x) - (g x - eval θ x))]
  have hfθ_meas : MeasureTheory.AEStronglyMeasurable (fun x ↦ (f x - eval θ x) ^ 2) μ :=
    ((hf.aestronglyMeasurable.sub (continuous_eval θ).aestronglyMeasurable).pow 2)
  have hfθ_int : MeasureTheory.Integrable (fun x ↦ (f x - eval θ x) ^ 2) μ :=
    hdom_int.mono' hfθ_meas (Filter.Eventually.of_forall fun x ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hpt_le x)
  have hδ_sq : δ ^ 2 * M < ε / 4 := by
    rw [Real.sq_sqrt (div_pos hε (by linarith)).le, div_mul_eq_mul_div,
      div_lt_iff₀ (by linarith)]
    nlinarith
  refine ⟨θ, ?_⟩
  calc
    ∫ x, (f x - eval θ x) ^ 2 ∂μ
      ≤ ∫ x, (2 * (f x - g x) ^ 2 + 2 * (g x - eval θ x) ^ 2) ∂μ :=
        MeasureTheory.integral_mono hfθ_int hdom_int hpt_le
    _ = 2 * (∫ x, (f x - g x) ^ 2 ∂μ) + 2 * (∫ x, (g x - eval θ x) ^ 2 ∂μ) := by
        rw [MeasureTheory.integral_add (hfg_int.const_mul 2) (hgθ_int.const_mul 2),
          MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
    _ < 2 * (ε / 4) + 2 * (ε / 4) := by linarith
    _ = ε := by ring

/-- **`L²(μ)` universal approximation with output clipping** for arbitrary (not necessarily
compactly supported) finite Borel measures: if `2 ≤ s ≤ d`, `0 < M`, `|f x| ≤ M` `μ`-a.e., and
`f` is in `ℒ²(μ)`, then clipped `EDCNN`s `x ↦ max (-M) (min M (eval θ x))` approximate `f` in
`L²(μ)` arbitrarily closely for all sufficiently large `L`. -/
theorem exists_eval_clip_integral_sq_lt_of_memLp {d s : ℕ} (hs : 2 ≤ s) (hsd : s ≤ d)
    {μ : MeasureTheory.Measure (EuclideanSpace ℝ (Fin d))} [MeasureTheory.IsFiniteMeasure μ]
    {M : ℝ} (hM : 0 < M) {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : MeasureTheory.MemLp f 2 μ)
    (hfb : ∀ᵐ x ∂μ, |f x| ≤ M) {ε : ℝ} (hε : 0 < ε) :
    ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L ≥ L₀, ∃ θ : Params d L s,
      ∫ x, (f x - max (-M) (min M (eval θ x))) ^ 2 ∂μ < ε := by
  have hcompl_tendsto :
      Filter.Tendsto (fun R : ℕ ↦ μ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R)ᶜ)
        Filter.atTop (nhds 0) := by
    have hUnion : (⋃ R : ℕ, Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R) = Set.univ := by
      ext x; simp
    have hmono : Monotone (fun R : ℕ ↦ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R) :=
      fun _ _ h ↦ Metric.closedBall_subset_closedBall (Nat.cast_le.mpr h)
    have ht := MeasureTheory.tendsto_measure_iUnion_atTop (μ := μ) hmono
    rw [hUnion] at ht
    have hcompl : ∀ R : ℕ, μ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R)ᶜ =
        μ Set.univ - μ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R) := fun R ↦
      MeasureTheory.measure_compl measurableSet_closedBall (MeasureTheory.measure_ne_top μ _)
    simp_rw [hcompl]
    simpa [tsub_self] using ENNReal.Tendsto.sub tendsto_const_nhds ht
      (Or.inl (MeasureTheory.measure_ne_top μ Set.univ))
  obtain ⟨R, hR⟩ := (ENNReal.tendsto_atTop_zero.mp hcompl_tendsto)
    (ENNReal.ofReal (ε / (8 * M ^ 2))) (ENNReal.ofReal_pos.mpr (div_pos hε (by positivity)))
  have hRK := hR R le_rfl
  let K : Set (EuclideanSpace ℝ (Fin d)) := Metric.closedBall 0 R
  have hsupp : (μ.restrict K) Kᶜ = 0 := by
    rw [MeasureTheory.Measure.restrict_apply measurableSet_closedBall.compl, Set.compl_inter_self,
      MeasureTheory.measure_empty]
  have hfK : MeasureTheory.MemLp f 2 (μ.restrict K) := hf.restrict K
  obtain ⟨L₀, hL₀, happrox⟩ :=
    exists_eval_integral_sq_lt_of_memLp hs hsd (isCompact_closedBall 0 R) hsupp hfK (half_pos hε)
  refine ⟨L₀, hL₀, fun L hL ↦ ?_⟩
  obtain ⟨θ, hθ⟩ := happrox L hL
  let clip : ℝ → ℝ := fun t ↦ max (-M) (min M t)
  have hclip_le : ∀ t : ℝ, |clip t| ≤ M := fun t ↦
    abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hdiff_int : MeasureTheory.Integrable (fun x ↦ (f x - clip (eval θ x)) ^ 2) μ :=
    (hf.sub (MeasureTheory.MemLp.of_bound
      (continuous_const.max (continuous_const.min (continuous_eval θ))).aestronglyMeasurable M
      (Filter.Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hclip_le (eval θ x)))
    ).integrable_sq
  have hK_bound : ∀ᵐ x ∂(μ.restrict K), (f x - clip (eval θ x)) ^ 2 ≤ (f x - eval θ x) ^ 2 := by
    filter_upwards [hfb.filter_mono MeasureTheory.ae_restrict_le] with x hfx
    rw [← sq_abs (f x - clip (eval θ x)), ← sq_abs (f x - eval θ x)]
    have hclip_fx : clip (f x) = f x := by
      rcases abs_le.mp hfx with ⟨hl, hr⟩; simp [clip, min_eq_right hr, max_eq_right hl]
    have hmin : |min M (f x) - min M (eval θ x)| ≤ |f x - eval θ x| := by
      simpa [sub_self, abs_zero] using abs_min_sub_min_le_max M (f x) M (eval θ x)
    have hmax : |clip (f x) - clip (eval θ x)| ≤ |min M (f x) - min M (eval θ x)| := by
      simpa [sub_self, abs_zero] using
        abs_max_sub_max_le_max (-M) (min M (f x)) (-M) (min M (eval θ x))
    exact pow_le_pow_left₀ (abs_nonneg _) (by simpa [hclip_fx] using hmax.trans hmin) 2
  have hK_int : ∫ x in K, (f x - clip (eval θ x)) ^ 2 ∂μ < ε / 2 := by
    have hcont := continuous_eval θ
    have hmemK : MeasureTheory.MemLp (eval θ) 2 (μ.restrict K) :=
      (isCompact_closedBall 0 R).exists_bound_of_continuousOn hcont.continuousOn |>.elim fun C hC ↦
        MeasureTheory.MemLp.of_bound hcont.aestronglyMeasurable C
          (MeasureTheory.ae_restrict_of_forall_mem measurableSet_closedBall hC)
    exact (MeasureTheory.integral_mono_ae hdiff_int.restrict (hfK.sub hmemK).integrable_sq
      hK_bound).trans_lt hθ
  have hKc_bound : ∀ᵐ x ∂(μ.restrict Kᶜ), (f x - clip (eval θ x)) ^ 2 ≤ (2 * M) ^ 2 := by
    filter_upwards [hfb.filter_mono MeasureTheory.ae_restrict_le] with x hfx
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _)
      ((abs_sub _ _).trans (by linarith [hfx, hclip_le (eval θ x)])) 2
  have hKc_int : ∫ x in Kᶜ, (f x - clip (eval θ x)) ^ 2 ∂μ ≤ (2 * M) ^ 2 * μ.real Kᶜ :=
    (MeasureTheory.integral_mono_ae hdiff_int.restrict (MeasureTheory.integrable_const _)
      hKc_bound).trans_eq (by
        rw [MeasureTheory.integral_const, smul_eq_mul, mul_comm,
          MeasureTheory.measureReal_restrict_apply_univ])
  have hKc_lt : (2 * M) ^ 2 * μ.real Kᶜ ≤ ε / 2 := by
    have hμ_le : μ.real Kᶜ ≤ ε / (8 * M ^ 2) := by
      rw [MeasureTheory.measureReal_def, ← ENNReal.toReal_ofReal (div_pos hε (by positivity)).le]
      exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hRK
    calc
      (2 * M) ^ 2 * μ.real Kᶜ ≤ (2 * M) ^ 2 * (ε / (8 * M ^ 2)) :=
        mul_le_mul_of_nonneg_left hμ_le (sq_nonneg _)
      _ = ε / 2 := by field_simp [hM.ne']; ring
  have hsplit := (MeasureTheory.integral_add_compl (s := K) measurableSet_closedBall hdiff_int).symm
  refine ⟨θ, ?_⟩
  linarith

/-! ### 4. Non-Vacuity and Sharpness Witnesses -/

private def unitSquare : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | ∀ i : Fin 2, x.ofLp i ∈ Set.Icc (0 : ℝ) 1}

private lemma measurableSet_unitSquare : MeasurableSet unitSquare := by
  rw [show unitSquare = ⋂ i : Fin 2, (fun x : EuclideanSpace ℝ (Fin 2) ↦ x.ofLp i) ⁻¹'
      Set.Icc (0 : ℝ) 1 by ext x; simp [unitSquare]]
  exact MeasurableSet.iInter fun i ↦
    measurableSet_Icc.preimage (PiLp.continuous_apply 2 _ i).measurable

private lemma isCompact_unitSquare : IsCompact unitSquare := by
  have hclosed : IsClosed unitSquare := by
    rw [show unitSquare = ⋂ i : Fin 2, (fun x : EuclideanSpace ℝ (Fin 2) ↦ x.ofLp i) ⁻¹'
        Set.Icc (0 : ℝ) 1 by ext x; simp [unitSquare]]
    exact isClosed_iInter fun i ↦ isClosed_Icc.preimage (PiLp.continuous_apply 2 _ i)
  have hsub : unitSquare ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2 := fun x hx ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    refine le_of_sq_le_sq ?_ (by norm_num)
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    have h0 : ‖x.ofLp 0‖ ^ 2 ≤ 1 := by
      rw [Real.norm_eq_abs, sq_abs]; nlinarith [(hx 0).1, (hx 0).2]
    have h1 : ‖x.ofLp 1‖ ^ 2 ≤ 1 := by
      rw [Real.norm_eq_abs, sq_abs]; nlinarith [(hx 1).1, (hx 1).2]
    linarith
  exact (isCompact_closedBall 0 2).of_isClosed_subset hclosed hsub

/-- **Non-vacuity witness on `[0, 1]^2` (`d = 2, s = 2`)**: the coupled bilinear function
`x ↦ x.ofLp 0 * x.ofLp 1` is approximated uniformly within `1 / 10` on the unit square
`[0, 1]^2 ⊆ EuclideanSpace ℝ (Fin 2)` by `EDCNN`s of filter order `s = 2` for all sufficiently
large depth `L ≥ L₀`. -/
theorem witness_approx_prod_unitSquare :
    let K : Set (EuclideanSpace ℝ (Fin 2)) := {x | ∀ i : Fin 2, x.ofLp i ∈ Set.Icc (0 : ℝ) 1}
    ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L ≥ L₀, ∃ θ : Params 2 L 2,
      ∀ x ∈ K, |x.ofLp 0 * x.ofLp 1 - eval θ x| < 1 / 10 :=
  exists_eval_abs_sub_lt_of_isCompact (d := 2) (s := 2) le_rfl le_rfl isCompact_unitSquare
    ((PiLp.continuous_apply 2 _ 0).mul (PiLp.continuous_apply 2 _ 1)).continuousOn (by norm_num)

/-- **Non-vacuity `L²(μ)` witness on `[0, 1]^2` (`d = 2, s = 2`)**: with Lebesgue measure
restricted to the unit square `[0, 1]^2 ⊆ EuclideanSpace ℝ (Fin 2)`, `x ↦ x.ofLp 0 * x.ofLp 1`
is approximated within `1 / 10` in squared `L²` error for all sufficiently large `L ≥ L₀`. -/
theorem witness_integral_sq_approx_unitSquare :
    let K : Set (EuclideanSpace ℝ (Fin 2)) := {x | ∀ i : Fin 2, x.ofLp i ∈ Set.Icc (0 : ℝ) 1}
    let μ : MeasureTheory.Measure (EuclideanSpace ℝ (Fin 2)) := MeasureTheory.volume.restrict K
    ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L ≥ L₀, ∃ θ : Params 2 L 2,
      ∫ x, (x.ofLp 0 * x.ofLp 1 - eval θ x) ^ 2 ∂μ < 1 / 10 := by
  have hfin : MeasureTheory.IsFiniteMeasure (MeasureTheory.volume.restrict unitSquare) :=
    ⟨by rw [MeasureTheory.Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
        exact isCompact_unitSquare.measure_lt_top⟩
  have hsupp : (MeasureTheory.volume.restrict unitSquare) unitSquareᶜ = 0 := by
    rw [MeasureTheory.Measure.restrict_apply measurableSet_unitSquare.compl, Set.compl_inter_self,
      MeasureTheory.measure_empty]
  have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ x.ofLp 0 * x.ofLp 1) :=
    (PiLp.continuous_apply 2 _ 0).mul (PiLp.continuous_apply 2 _ 1)
  obtain ⟨C, hC⟩ := isCompact_unitSquare.exists_bound_of_continuousOn hcont.continuousOn
  have hmem : MeasureTheory.MemLp (fun x : EuclideanSpace ℝ (Fin 2) ↦ x.ofLp 0 * x.ofLp 1) 2
      (MeasureTheory.volume.restrict unitSquare) :=
    MeasureTheory.MemLp.of_bound hcont.aestronglyMeasurable C
      (MeasureTheory.ae_restrict_of_forall_mem measurableSet_unitSquare hC)
  exact exists_eval_integral_sq_lt_of_memLp (d := 2) (s := 2) le_rfl le_rfl
    isCompact_unitSquare hsupp hmem (by norm_num)

private lemma hiddenState_filterOrder_zero_depends_only_on_coord {d L : ℕ}
    (θ : Params d L 0) (k : Fin (L + 1)) (j : Fin (d + k.val * 0))
    (hj : j.val < d) {x y : EuclideanSpace ℝ (Fin d)}
    (hxy : x.ofLp ⟨j.val, hj⟩ = y.ofLp ⟨j.val, hj⟩) :
    hiddenState θ x k j = hiddenState θ y k j := by
  induction k using Fin.induction with
  | zero =>
    simp only [hiddenState_zero, Function.comp_apply]
    exact (congrArg x.ofLp (Fin.ext rfl)).trans (hxy.trans (congrArg y.ofLp (Fin.ext rfl)))
  | succ k ih =>
    simp only [hiddenState_succ]
    congr 2
    have hconv : ∀ u : EuclideanSpace ℝ (Fin d),
        expansiveConv (θ.filters k) (hiddenState θ u k.castSucc) (j.cast (by simp)) =
        θ.filters k 0 * hiddenState θ u k.castSucc ⟨j.val, by simp [hj]⟩ := fun u ↦ by
      rw [expansiveConv_apply]; simp only [Fin.val_cast]
      have huniq : ∀ ℓ : Fin (d + k.castSucc.val * 0),
          (if h : ℓ.val ≤ j.val ∧ j.val - ℓ.val ≤ 0 then
            θ.filters k ⟨j.val - ℓ.val, by omega⟩ * hiddenState θ u k.castSucc ℓ else 0) =
          if ℓ.val = j.val then θ.filters k 0 * hiddenState θ u k.castSucc ℓ else 0 := fun ℓ ↦ by
        split_ifs with h1 h2 h2
        · have heq : j.val - ℓ.val = 0 := by omega
          congr 2; ext; exact heq
        · exfalso; omega
        · exfalso; omega
        · rfl
      simp_rw [huniq]
      rw [Finset.sum_eq_single ⟨j.val, by simp [hj]⟩]
      · simp
      · intro ℓ _ hne; have hne' : ℓ.val ≠ j.val := fun h ↦ hne (Fin.ext h); simp [hne']
      · simp
    rw [hconv x, hconv y, ih ⟨j.val, by simp [hj]⟩ hj hxy]

/-- **Sharpness witness for `2 ≤ s` (failure of universality at `s = 0`)**: when `s = 0`, every
`expansiveConv` is coordinatewise scalar multiplication, so every `EDCNN` function on
`EuclideanSpace ℝ (Fin 2)` splits as a sum of single-coordinate functions and has vanishing mixed
second difference `eval θ (1, 1) - eval θ (1, 0) - eval θ (0, 1) + eval θ (0, 0) = 0`. Hence no
depth `L` can approximate `x ↦ x.ofLp 0 * x.ofLp 1` within `< 1 / 4` on `[0, 1]^2`. -/
theorem witness_not_approx_prod_filterOrder_zero :
    let K : Set (EuclideanSpace ℝ (Fin 2)) := {x | ∀ i : Fin 2, x.ofLp i ∈ Set.Icc (0 : ℝ) 1}
    ¬ ∃ (L : ℕ) (θ : Params 2 L 0), ∀ x ∈ K, |x.ofLp 0 * x.ofLp 1 - eval θ x| < 1 / 4 := by
  rintro K ⟨L, θ, hθ⟩
  let p₁₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
  let p₁₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let p₀₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  let p₀₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 0]
  have hmix : eval θ p₁₁ - eval θ p₁₀ - eval θ p₀₁ + eval θ p₀₀ = 0 := by
    simp only [eval_def]
    rw [show (∑ j : Fin (2 + L * 0), θ.outWeights j * hiddenState θ p₁₁ (Fin.last L) j) -
        (∑ j : Fin (2 + L * 0), θ.outWeights j * hiddenState θ p₁₀ (Fin.last L) j) -
        (∑ j : Fin (2 + L * 0), θ.outWeights j * hiddenState θ p₀₁ (Fin.last L) j) +
        (∑ j : Fin (2 + L * 0), θ.outWeights j * hiddenState θ p₀₀ (Fin.last L) j) =
        ∑ j : Fin (2 + L * 0), θ.outWeights j *
          (hiddenState θ p₁₁ (Fin.last L) j - hiddenState θ p₁₀ (Fin.last L) j -
            hiddenState θ p₀₁ (Fin.last L) j + hiddenState θ p₀₀ (Fin.last L) j) by
      simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by ring]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hj : j.val < 2 := by have := j.isLt; omega
    rcases (by omega : j.val = 0 ∨ j.val = 1) with h0 | h1
    · have ha : hiddenState θ p₁₁ (Fin.last L) j = hiddenState θ p₁₀ (Fin.last L) j :=
        hiddenState_filterOrder_zero_depends_only_on_coord θ (Fin.last L) j hj
          (by simp [p₁₁, p₁₀, h0])
      have hb : hiddenState θ p₀₁ (Fin.last L) j = hiddenState θ p₀₀ (Fin.last L) j :=
        hiddenState_filterOrder_zero_depends_only_on_coord θ (Fin.last L) j hj
          (by simp [p₀₁, p₀₀, h0])
      rw [ha, hb]; ring
    · have ha : hiddenState θ p₁₁ (Fin.last L) j = hiddenState θ p₀₁ (Fin.last L) j :=
        hiddenState_filterOrder_zero_depends_only_on_coord θ (Fin.last L) j hj
          (by simp [p₁₁, p₀₁, h1])
      have hb : hiddenState θ p₁₀ (Fin.last L) j = hiddenState θ p₀₀ (Fin.last L) j :=
        hiddenState_filterOrder_zero_depends_only_on_coord θ (Fin.last L) j hj
          (by simp [p₁₀, p₀₀, h1])
      rw [ha, hb]; ring
  have e₁₁ := hθ p₁₁ (fun i ↦ by fin_cases i <;> simp [p₁₁])
  have e₁₀ := hθ p₁₀ (fun i ↦ by fin_cases i <;> simp [p₁₀])
  have e₀₁ := hθ p₀₁ (fun i ↦ by fin_cases i <;> simp [p₀₁])
  have e₀₀ := hθ p₀₀ (fun i ↦ by fin_cases i <;> simp [p₀₀])
  simp only [p₁₁, p₁₀, p₀₁, p₀₀, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one,
    mul_zero] at e₁₁ e₁₀ e₀₁ e₀₀
  rw [abs_lt] at e₁₁ e₁₀ e₀₁ e₀₀
  linarith

end EDCNN

end ConvolutionalNetwork
