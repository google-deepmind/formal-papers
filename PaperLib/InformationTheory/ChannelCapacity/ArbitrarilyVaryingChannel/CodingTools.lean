module

public import PaperLib.InformationTheory.ChannelCapacity.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Empirical Types, Sanov Type-Class Bounds, Concentration, and Hamming Packings

Reusable finite-alphabet coding and concentration tools for arbitrarily varying channels:
1. **Empirical counts and types**: coordinate frequency counts `empiricalCount`, empirical
   $n$-types `empiricalType`, joint empirical $n$-types `empiricalJointType`, and marginal
   identities `map_fst_empiricalJointType` and `map_snd_empiricalJointType`.
2. **Polynomial type counting**: the upper bound $(n + 1)^{|\alpha|}$ on the number of empirical
   $n$-types on a finite alphabet $\alpha$.
3. **Joint mutual information and Sanov type-class bound**: base-$2$ joint mutual information
   `jointMutualInfoReal` on `PMF (X × Y)`, agreement with `channelMutualInfo` on
   `channelJointPMF`, continuity in $\ell_1$ distance, and the elementary Sanov type-class
   probability bound $\sum_{x : \widehat{P}_{x, y} = P} p^{\otimes n}(x) \le 2^{-n I(P)}$.
4. **Independent Chebyshev concentration**: variance-based tail bound for sums of independent
   $[0, 1]$-valued random variables under `PMF.pi`.
5. **Hamming ball volume bound and greedy packing**: binomial upper bound on binary Hamming balls
   and existence of binary codes in `Fin m → Bool` with pairwise Hamming distance $> m / 4$ and
   cardinality at least $(27 / 16)^{\lfloor m / 4 \rfloor}$.
6. **Exponential Markov (Chernoff) bound**: upper-tail bound for sums of i.i.d. $[0, 1]$-valued
   random variables under `PMF.pi`.

## Main declarations

- `PaperLib.InformationTheory.empiricalCount`, `PaperLib.InformationTheory.sum_empiricalCount`,
  `PaperLib.InformationTheory.empiricalType`, `PaperLib.InformationTheory.empiricalJointType`,
  `PaperLib.InformationTheory.map_fst_empiricalJointType`,
  `PaperLib.InformationTheory.map_snd_empiricalJointType`.
- `PaperLib.InformationTheory.card_range_empiricalType_le`.
- `PaperLib.InformationTheory.jointMutualInfoReal`,
  `PaperLib.InformationTheory.jointMutualInfoVec`,
  `PaperLib.InformationTheory.jointMutualInfoReal_channelJointPMF`,
  `PaperLib.InformationTheory.continuous_jointMutualInfoReal`,
  `PaperLib.InformationTheory.exists_delta_abs_jointMutualInfoReal_sub_lt`,
  `PaperLib.InformationTheory.tendsto_jointMutualInfoReal_of_tendsto_pmfL1Dist`,
  `PaperLib.InformationTheory.sum_pi_eq_empiricalJointType_le`.
- `PaperLib.InformationTheory.pi_sum_le_one_sub_prob_le_chebyshev`.
- `PaperLib.InformationTheory.hammingBallVolume_two_le`,
  `PaperLib.InformationTheory.exists_hamming_code_card_ge`.
- `PaperLib.InformationTheory.pi_sum_ge_prob_le_chernoff`.
- `PaperLib.InformationTheory.exists_empiricalJointType_bool_separation`.

## References

* Holger Boche, Rafael F. Schaefer, H. Vincent Poor, Frank H. P. Fitzek, *On the Need of
  Neuromorphic Twins to Detect Denial-of-Service Attacks on Communication Networks*,
  arXiv:2210.16690 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open Filter MeasureTheory ProbabilityTheory Set InformationTheory

namespace PaperLib.InformationTheory

/-! ### Empirical counts and empirical $n$-types -/

section EmpiricalTypes

/-- Number of coordinates `i : Fin n` where `x i = a`. -/
def empiricalCount {n : ℕ} {α : Type*} [DecidableEq α] (x : Fin n → α) (a : α) : ℕ :=
  (Finset.univ.filter fun i ↦ x i = a).card

/-- Definitional unfolding of `empiricalCount`. -/
lemma empiricalCount_def {n : ℕ} {α : Type*} [DecidableEq α] (x : Fin n → α) (a : α) :
    empiricalCount x a = (Finset.univ.filter fun i ↦ x i = a).card := by rfl

/-- Every empirical count on a length-`n` tuple is at most `n`. -/
@[simp] theorem empiricalCount_le {n : ℕ} {α : Type*} [DecidableEq α] (x : Fin n → α)
    (a : α) : empiricalCount x a ≤ n :=
  (Finset.card_le_univ _).trans_eq (Finset.card_fin n)

/-- Empirical counts across a finite alphabet `α` sum to the sequence length `n`. -/
lemma sum_empiricalCount {n : ℕ} {α : Type*} [Fintype α] [DecidableEq α] (x : Fin n → α) :
    ∑ a : α, empiricalCount x a = n := by
  simp_rw [empiricalCount_def, Finset.card_filter]
  rw [Finset.sum_comm]
  simp

/-- Grouping a coordinate sum `∑ i, g (x i)` by empirical counts over `α`. -/
theorem sum_comp_eq_sum_empiricalCount {n : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (x : Fin n → α) (g : α → ℝ) :
    ∑ i : Fin n, g (x i) = ∑ a : α, (empiricalCount x a : ℝ) * g a := by
  have h1 : ∀ i : Fin n, g (x i) = ∑ a : α, if x i = a then g a else 0 := fun i ↦ by
    rw [← Finset.sum_filter,
      show (Finset.univ.filter fun a : α ↦ x i = a) = {x i} by ext a; simp [eq_comm],
      Finset.sum_singleton]
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  simp [empiricalCount_def, Finset.sum_ite]

/-- Positivity of `empiricalCount x a` is equivalent to `a` appearing in `x`. -/
theorem empiricalCount_pos_iff {n : ℕ} {α : Type*} [DecidableEq α] (x : Fin n → α) (a : α) :
    0 < empiricalCount x a ↔ ∃ i : Fin n, x i = a := by
  rw [empiricalCount_def, Finset.card_pos]
  exact ⟨fun ⟨i, hi⟩ ↦ ⟨i, (Finset.mem_filter.mp hi).2⟩,
    fun ⟨i, hi⟩ ↦ ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩⟩

/-- Empirical probability distribution (`n`-type) $\widehat{P}_x \in \mathrm{PMF}\,\alpha$ of a
nonempty tuple `x : Fin n → α` (`[NeZero n]`). -/
def empiricalType {n : ℕ} [NeZero n] {α : Type*} [Fintype α] [DecidableEq α] (x : Fin n → α) :
    PMF α :=
  PMF.ofFintype (fun a ↦ (empiricalCount x a : ℝ≥0∞) / (n : ℝ≥0∞)) (by
    simp_rw [div_eq_mul_inv]
    rw [← Finset.sum_mul, ← Nat.cast_sum, sum_empiricalCount,
      ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (NeZero.ne n)) (ENNReal.natCast_ne_top n)])

/-- Definitional unfolding of `empiricalType`. -/
lemma empiricalType_def {n : ℕ} [NeZero n] {α : Type*} [Fintype α] [DecidableEq α]
    (x : Fin n → α) :
    empiricalType x = PMF.ofFintype (fun a ↦ (empiricalCount x a : ℝ≥0∞) / (n : ℝ≥0∞)) (by
      simp_rw [div_eq_mul_inv]
      rw [← Finset.sum_mul, ← Nat.cast_sum, sum_empiricalCount,
        ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (NeZero.ne n))
          (ENNReal.natCast_ne_top n)]) := by rfl

/-- Pointwise evaluation of `empiricalType x` at `a`. -/
@[simp, grind =] theorem empiricalType_apply {n : ℕ} [NeZero n] {α : Type*} [Fintype α]
    [DecidableEq α] (x : Fin n → α) (a : α) :
    empiricalType x a = (empiricalCount x a : ℝ≥0∞) / (n : ℝ≥0∞) := by rfl

/-- Real-valued pointwise evaluation `(empiricalType x a).toReal = empiricalCount x a / n`. -/
theorem toReal_empiricalType_apply {n : ℕ} [NeZero n] {α : Type*} [Fintype α]
    [DecidableEq α] (x : Fin n → α) (a : α) :
    (empiricalType x a).toReal = (empiricalCount x a : ℝ) / (n : ℝ) := by
  rw [empiricalType_apply, ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast]

/-- Two tuples of length `n` have the same empirical type iff all their symbol counts agree. -/
theorem empiricalType_eq_iff {n : ℕ} [NeZero n] {α : Type*} [Fintype α] [DecidableEq α]
    (x y : Fin n → α) :
    empiricalType x = empiricalType y ↔ ∀ a : α, empiricalCount x a = empiricalCount y a := by
  refine ⟨fun h a ↦ ?_, fun h ↦ PMF.ext fun a ↦ by simp [empiricalType_apply, h a]⟩
  have htr : (empiricalType x a).toReal = (empiricalType y a).toReal := by rw [h]
  rw [toReal_empiricalType_apply, toReal_empiricalType_apply] at htr
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  exact Nat.cast_injective ((div_left_inj₀ hn).mp htr)

/-- Rewriting a coordinate sum `∑ i, g (x i)` as `n` times the expectation under `empiricalType x`.
-/
theorem sum_comp_eq_mul_sum_empiricalType {n : ℕ} [NeZero n] {α : Type*} [Fintype α]
    [DecidableEq α] (x : Fin n → α) (g : α → ℝ) :
    ∑ i : Fin n, g (x i) = (n : ℝ) * ∑ a : α, (empiricalType x a).toReal * g a := by
  rw [sum_comp_eq_sum_empiricalCount, Finset.mul_sum]
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [toReal_empiricalType_apply, ← mul_assoc, mul_div_cancel₀ _ hn]

/-- Joint empirical probability distribution $\widehat{P}_{x, y} \in \mathrm{PMF}(\alpha \times
\beta)$ of two length-`n` sequences `x : Fin n → α` and `y : Fin n → β`. -/
def empiricalJointType {n : ℕ} [NeZero n] {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (x : Fin n → α) (y : Fin n → β) : PMF (α × β) :=
  empiricalType (fun i ↦ (x i, y i))

/-- Definitional unfolding of `empiricalJointType`. -/
lemma empiricalJointType_def {n : ℕ} [NeZero n] {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (x : Fin n → α) (y : Fin n → β) :
    empiricalJointType x y = empiricalType (fun i ↦ (x i, y i)) := by rfl

/-- Pointwise evaluation of `empiricalJointType x y` at `(a, b)`. -/
@[simp, grind =] theorem empiricalJointType_apply {n : ℕ} [NeZero n] {α β : Type*} [Fintype α]
    [Fintype β] [DecidableEq α] [DecidableEq β] (x : Fin n → α) (y : Fin n → β) (p : α × β) :
    empiricalJointType x y p =
      (empiricalCount (fun i ↦ (x i, y i)) p : ℝ≥0∞) / (n : ℝ≥0∞) := by rfl

/-- Real-valued pointwise evaluation of `empiricalJointType x y`. -/
theorem toReal_empiricalJointType_apply {n : ℕ} [NeZero n] {α β : Type*}
    [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] (x : Fin n → α) (y : Fin n → β)
    (p : α × β) :
    (empiricalJointType x y p).toReal =
      (empiricalCount (fun i ↦ (x i, y i)) p : ℝ) / (n : ℝ) :=
  toReal_empiricalType_apply (fun i ↦ (x i, y i)) p

/-- First marginal of `empiricalJointType x y` equals `empiricalType x`. -/
@[simp, grind =] theorem map_fst_empiricalJointType {n : ℕ} [NeZero n] {α β : Type*} [Fintype α]
    [Fintype β] [DecidableEq α] [DecidableEq β] (x : Fin n → α) (y : Fin n → β) :
    (empiricalJointType x y).map Prod.fst = empiricalType x := by
  ext a
  rw [PMF.map_fst_apply_fintype, empiricalType_apply]
  simp_rw [empiricalJointType_apply, div_eq_mul_inv]
  rw [← Finset.sum_mul, ← Nat.cast_sum]
  congr 2
  simp_rw [empiricalCount_def, Finset.card_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hxa : x i = a <;> simp [hxa]

/-- Second marginal of `empiricalJointType x y` equals `empiricalType y`. -/
@[simp, grind =] theorem map_snd_empiricalJointType {n : ℕ} [NeZero n] {α β : Type*} [Fintype α]
    [Fintype β] [DecidableEq α] [DecidableEq β] (x : Fin n → α) (y : Fin n → β) :
    (empiricalJointType x y).map Prod.snd = empiricalType y := by
  ext b
  rw [PMF.map_snd_apply_fintype, empiricalType_apply]
  simp_rw [empiricalJointType_apply, div_eq_mul_inv]
  rw [← Finset.sum_mul, ← Nat.cast_sum]
  congr 2
  simp_rw [empiricalCount_def, Finset.card_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hyb : y i = b <;> simp [hyb]

end EmpiricalTypes

/-! ### Polynomial bound on the number of $n$-types -/

section TypeCounting

/-- **Polynomial type-counting bound**: the number of distinct empirical $n$-types on a finite
alphabet `α` is at most `(n + 1) ^ Fintype.card α`. -/
theorem card_range_empiricalType_le {n : ℕ} [NeZero n] {α : Type*} [Fintype α] [DecidableEq α] :
    (@Finset.image (Fin n → α) (PMF α) (Classical.decEq _) (empiricalType (n := n) (α := α))
      Finset.univ).card ≤ (n + 1) ^ Fintype.card α := by
  classical
  let S : Finset (PMF α) := Finset.univ.image (empiricalType (n := n) (α := α))
  let countVec : (Fin n → α) → (α → Fin (n + 1)) := fun x a ↦
    ⟨empiricalCount x a, Nat.lt_succ_of_le (empiricalCount_le x a)⟩
  let g : PMF α → (α → Fin (n + 1)) := fun P ↦
    if h : P ∈ S then countVec (Classical.choose (Finset.mem_image.mp h))
    else fun _ ↦ ⟨0, Nat.succ_pos n⟩
  have hinj : Set.InjOn g (S : Set (PMF α)) := by
    intro P₁ hP₁ P₂ hP₂ heq
    have h1 : P₁ ∈ S := Finset.mem_coe.mp hP₁
    have h2 : P₂ ∈ S := Finset.mem_coe.mp hP₂
    simp only [g, dite_eq_left h1, dite_eq_left h2] at heq
    set x₁ := Classical.choose (Finset.mem_image.mp h1)
    set x₂ := Classical.choose (Finset.mem_image.mp h2)
    have hx₁ : empiricalType x₁ = P₁ := (Classical.choose_spec (Finset.mem_image.mp h1)).2
    have hx₂ : empiricalType x₂ = P₂ := (Classical.choose_spec (Finset.mem_image.mp h2)).2
    have hcnt : ∀ a : α, empiricalCount x₁ a = empiricalCount x₂ a := fun a ↦
      congrArg Fin.val (congrFun heq a)
    exact hx₁.symm.trans (((empiricalType_eq_iff x₁ x₂).mpr hcnt).trans hx₂)
  calc S.card
      ≤ (Finset.univ : Finset (α → Fin (n + 1))).card :=
        Finset.card_le_card_of_injOn g (fun _ _ ↦ Finset.mem_univ _) hinj
    _ = (n + 1) ^ Fintype.card α := by
        rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin]

end TypeCounting

/-! ### Joint mutual information and Sanov type-class probability bound -/

section JointMutualInfoAndSanov

/-- Base-$2$ joint mutual information (in bits)
$I(P) = (H_{\mathbb{R}}(P_X) + H_{\mathbb{R}}(P_Y) - H_{\mathbb{R}}(P)) / \log 2$
of a bipartite probability mass function `P : PMF (X × Y)` on finite alphabets `X` and `Y`. -/
def jointMutualInfoReal {X Y : Type*} [Fintype X] [Fintype Y] (P : PMF (X × Y)) : ℝ :=
  (pmfShannonEntropyReal (P.map Prod.fst) + pmfShannonEntropyReal (P.map Prod.snd) -
    pmfShannonEntropyReal P) / Real.log 2

/-- Definitional unfolding of `jointMutualInfoReal`. -/
lemma jointMutualInfoReal_def {X Y : Type*} [Fintype X] [Fintype Y] (P : PMF (X × Y)) :
    jointMutualInfoReal P =
      (pmfShannonEntropyReal (P.map Prod.fst) + pmfShannonEntropyReal (P.map Prod.snd) -
        pmfShannonEntropyReal P) / Real.log 2 := by rfl

/-- On a channel joint law `channelJointPMF p W`, `jointMutualInfoReal` agrees with
`channelMutualInfo p W`. -/
theorem jointMutualInfoReal_channelJointPMF {X Y : Type*} [Fintype X] [Fintype Y] (p : PMF X)
    (W : DiscreteChannel X Y) :
    jointMutualInfoReal (channelJointPMF p W) = channelMutualInfo p W := by
  rw [jointMutualInfoReal_def, map_fst_channelJointPMF, map_snd_channelJointPMF,
    pmfShannonEntropyReal_channelJointPMF, channelMutualInfo_def]
  congr 1; ring

/-- Coordinate-sum expansion of `jointMutualInfoReal P` in terms of `Real.negMulLog`. -/
lemma jointMutualInfoReal_eq_sum_negMulLog {X Y : Type*} [Fintype X] [Fintype Y]
    (P : PMF (X × Y)) :
    jointMutualInfoReal P =
      ((∑ x : X, Real.negMulLog (∑ y : Y, (P (x, y)).toReal)) +
        (∑ y : Y, Real.negMulLog (∑ x : X, (P (x, y)).toReal)) -
        (∑ z : X × Y, Real.negMulLog (P z).toReal)) / Real.log 2 := by
  rw [jointMutualInfoReal_def, pmfShannonEntropyReal_def, pmfShannonEntropyReal_def,
    pmfShannonEntropyReal_def]
  congr 2; congr 1
  · refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [PMF.map_fst_apply_fintype, ENNReal.toReal_sum fun y _ ↦ P.apply_ne_top (x, y)]
  · refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [PMF.map_snd_apply_fintype, ENNReal.toReal_sum fun x _ ↦ P.apply_ne_top (x, y)]

/-- Nonnegativity of `jointMutualInfoReal P` for every `P : PMF (X × Y)`. -/
theorem jointMutualInfoReal_nonneg {X Y : Type*} [Fintype X] [Fintype Y] (P : PMF (X × Y)) :
    0 ≤ jointMutualInfoReal P := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let px : X → ℝ := fun x ↦ (P.map Prod.fst x).toReal
  let py : Y → ℝ := fun y ↦ (P.map Prod.snd y).toReal
  have hpx_eq : ∀ x : X, px x = ∑ y : Y, (P (x, y)).toReal := fun x ↦ by
    dsimp [px]; rw [PMF.map_fst_apply_fintype, ENNReal.toReal_sum fun y _ ↦ P.apply_ne_top (x, y)]
  have hpy_eq : ∀ y : Y, py y = ∑ x : X, (P (x, y)).toReal := fun y ↦ by
    dsimp [py]; rw [PMF.map_snd_apply_fintype, ENNReal.toReal_sum fun x _ ↦ P.apply_ne_top (x, y)]
  have hsupp : ∀ z : X × Y, px z.1 * py z.2 = 0 → (P z).toReal = 0 := by
    rintro ⟨x, y⟩ h0
    have hle_x : (P (x, y)).toReal ≤ px x := by
      rw [hpx_eq]
      exact Finset.single_le_sum (f := fun y' ↦ (P (x, y')).toReal)
        (fun _ _ ↦ ENNReal.toReal_nonneg) (Finset.mem_univ y)
    have hle_y : (P (x, y)).toReal ≤ py y := by
      rw [hpy_eq]
      exact Finset.single_le_sum (f := fun x' ↦ (P (x', y)).toReal)
        (fun _ _ ↦ ENNReal.toReal_nonneg) (Finset.mem_univ x)
    rcases mul_eq_zero.mp h0 with hx | hy
    · exact le_antisymm (hle_x.trans_eq hx) ENNReal.toReal_nonneg
    · exact le_antisymm (hle_y.trans_eq hy) ENNReal.toReal_nonneg
  have hprod_sum : (∑ z : X × Y, px z.1 * py z.2) = 1 := by
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    have hx1 : ∑ x : X, px x = 1 := (P.map Prod.fst).sum_toReal_eq_one
    have hy1 : ∑ y : Y, py y = 1 := (P.map Prod.snd).sum_toReal_eq_one
    rw [hx1, hy1, mul_one]
  have hkl_nn :
      0 ≤ discreteKLDiv (fun z : X × Y ↦ (P z).toReal) (fun z : X × Y ↦ px z.1 * py z.2) :=
    discreteKLDiv_nonneg (fun _ ↦ ENNReal.toReal_nonneg)
      (fun _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
      P.sum_toReal_eq_one hprod_sum hsupp
  have hkl_eq : discreteKLDiv (fun z : X × Y ↦ (P z).toReal) (fun z : X × Y ↦ px z.1 * py z.2) =
      pmfShannonEntropyReal (P.map Prod.fst) + pmfShannonEntropyReal (P.map Prod.snd) -
        pmfShannonEntropyReal P := by
    rw [discreteKLDiv_eq_sum]
    have hterm : ∀ z : X × Y,
        (P z).toReal * Real.log ((P z).toReal / (px z.1 * py z.2)) =
          -(P z).toReal * Real.log (px z.1) + -(P z).toReal * Real.log (py z.2) -
            Real.negMulLog (P z).toReal := fun z ↦ by
      rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := P z)) with hp0 | hp_pos
      · simp [← hp0]
      · have hprod_ne : px z.1 * py z.2 ≠ 0 := mt (hsupp z) hp_pos.ne'
        rcases mul_ne_zero_iff.mp hprod_ne with ⟨hx_ne, hy_ne⟩
        have hx_pos : 0 < px z.1 := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hx_ne)
        have hy_pos : 0 < py z.2 := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hy_ne)
        rw [Real.log_div hp_pos.ne' hprod_ne, Real.log_mul hx_pos.ne' hy_pos.ne',
          Real.negMulLog_def]
        ring
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← pmfShannonEntropyReal_def]
    congr 2
    · rw [Fintype.sum_prod_type, pmfShannonEntropyReal_def]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      dsimp only
      rw [← Finset.sum_mul, Finset.sum_neg_distrib, ← hpx_eq x, Real.negMulLog_def]
    · rw [Fintype.sum_prod_type, Finset.sum_comm, pmfShannonEntropyReal_def]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      dsimp only
      rw [← Finset.sum_mul, Finset.sum_neg_distrib, ← hpy_eq y, Real.negMulLog_def]
  rw [jointMutualInfoReal_def, ← hkl_eq]
  exact div_nonneg hkl_nn hlog2.le

/-- Joint mutual information functional on real weight tables `w : X × Y → ℝ`. -/
def jointMutualInfoVec {X Y : Type*} [Fintype X] [Fintype Y] (w : X × Y → ℝ) : ℝ :=
  ((∑ x : X, Real.negMulLog (∑ y : Y, w (x, y))) +
    (∑ y : Y, Real.negMulLog (∑ x : X, w (x, y))) -
    (∑ z : X × Y, Real.negMulLog (w z))) / Real.log 2

/-- Definitional unfolding of `jointMutualInfoVec`. -/
lemma jointMutualInfoVec_def {X Y : Type*} [Fintype X] [Fintype Y] (w : X × Y → ℝ) :
    jointMutualInfoVec w =
      ((∑ x : X, Real.negMulLog (∑ y : Y, w (x, y))) +
        (∑ y : Y, Real.negMulLog (∑ x : X, w (x, y))) -
        (∑ z : X × Y, Real.negMulLog (w z))) / Real.log 2 := by rfl

/-- Evaluation of `jointMutualInfoVec` at `(fun z ↦ (P z).toReal)` equals `jointMutualInfoReal P`.
-/
lemma jointMutualInfoVec_toReal {X Y : Type*} [Fintype X] [Fintype Y] (P : PMF (X × Y)) :
    jointMutualInfoVec (fun z ↦ (P z).toReal) = jointMutualInfoReal P :=
  (jointMutualInfoReal_eq_sum_negMulLog P).symm

/-- Continuity of the joint mutual information functional `jointMutualInfoVec` on `(X × Y) → ℝ`. -/
theorem continuous_jointMutualInfoReal {X Y : Type*} [Fintype X] [Fintype Y] :
    Continuous (jointMutualInfoVec (X := X) (Y := Y)) := by
  rw [funext jointMutualInfoVec_def]
  fun_prop

/-- Epsilon-delta continuity of `jointMutualInfoReal` with respect to `pmfL1Dist`. -/
theorem exists_delta_abs_jointMutualInfoReal_sub_lt {X Y : Type*} [Fintype X] [Fintype Y]
    (P₀ : PMF (X × Y)) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ P : PMF (X × Y), pmfL1Dist P P₀ < δ →
      |jointMutualInfoReal P - jointMutualInfoReal P₀| < ε := by
  have hca : ContinuousAt (jointMutualInfoVec (X := X) (Y := Y)) (fun z ↦ (P₀ z).toReal) :=
    continuous_jointMutualInfoReal.continuousAt
  obtain ⟨δ, hδ, hcont⟩ := Metric.continuousAt_iff.mp hca ε hε
  refine ⟨δ, hδ, fun P hL1 ↦ ?_⟩
  rw [← jointMutualInfoVec_toReal P, ← jointMutualInfoVec_toReal P₀]
  refine hcont ((dist_pi_lt_iff hδ).mpr fun z ↦ ?_)
  rw [Real.dist_eq]
  exact (Finset.single_le_sum (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ z)).trans_lt hL1

/-- Sequential/filter continuity of `jointMutualInfoReal` under `pmfL1Dist` convergence. -/
theorem tendsto_jointMutualInfoReal_of_tendsto_pmfL1Dist {X Y : Type*} [Fintype X] [Fintype Y]
    {ι : Type*} {l : Filter ι} {P : ι → PMF (X × Y)} {P₀ : PMF (X × Y)}
    (h : Filter.Tendsto (fun i ↦ pmfL1Dist (P i) P₀) l (nhds 0)) :
    Filter.Tendsto (fun i ↦ jointMutualInfoReal (P i)) l (nhds (jointMutualInfoReal P₀)) := by
  rw [Metric.tendsto_nhds] at h ⊢
  intro ε hε
  obtain ⟨δ, hδ, hbound⟩ := exists_delta_abs_jointMutualInfoReal_sub_lt P₀ hε
  filter_upwards [h δ hδ] with i hi
  rw [Real.dist_eq]
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (pmfL1Dist_nonneg (P i) P₀)] at hi
  exact hbound (P i) hi

private noncomputable def sanovCondKernel {X Y : Type*} [Fintype X]
    (P : PMF (X × Y)) (y₀ : Y) (x₀ : X) : ℝ :=
  if (P.map Prod.snd y₀).toReal = 0 then 1 / (Fintype.card X : ℝ)
  else (P (x₀, y₀)).toReal / (P.map Prod.snd y₀).toReal

private lemma sanovCondKernel_nonneg {X Y : Type*} [Fintype X]
    (P : PMF (X × Y)) (y₀ : Y) (x₀ : X) : 0 ≤ sanovCondKernel P y₀ x₀ := by
  dsimp [sanovCondKernel]; split_ifs
  · positivity
  · exact div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg

private lemma sum_sanovCondKernel {X Y : Type*} [Fintype X] [Nonempty X]
    (P : PMF (X × Y)) (y₀ : Y) : ∑ x₀ : X, sanovCondKernel P y₀ x₀ = 1 := by
  dsimp [sanovCondKernel]; split_ifs with h0
  · have hcard : (Fintype.card X : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
    simp [hcard]
  · rw [← Finset.sum_div,
      ← ENNReal.toReal_sum fun x₀ _ ↦ P.apply_ne_top (x₀, y₀),
      ← PMF.map_snd_apply_fintype, div_self h0]

private lemma sanov_kl_marginal_identity {X : Type*} [Fintype X] (q p : PMF X)
    (hsupp : ∀ a : X, (p a).toReal = 0 → (q a).toReal = 0) :
    discreteKLDiv (fun a : X ↦ (q a).toReal) (fun a : X ↦ (p a).toReal) =
      -pmfShannonEntropyReal q - ∑ a : X, (q a).toReal * Real.log (p a).toReal := by
  rw [discreteKLDiv_eq_sum, pmfShannonEntropyReal_def, ← Finset.sum_neg_distrib,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := q a)) with ha0 | ha_pos
  · rw [← ha0]; simp
  · have hpa_pos : 0 < (p a).toReal :=
      lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm (mt (hsupp a) ha_pos.ne'))
    rw [Real.log_div ha_pos.ne' hpa_pos.ne', Real.negMulLog_def]; ring

private lemma sanov_pointwise_le {n : ℕ} [NeZero n] {X Y : Type*} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] (p : PMF X) (y : Fin n → Y) (P : PMF (X × Y))
    (hPy : P.map Prod.snd = empiricalType y) {x : Fin n → X} (hx : empiricalJointType x y = P) :
    (PMF.pi (fun _ : Fin n ↦ p) x).toReal ≤
      (2 : ℝ) ^ (-(n : ℝ) * jointMutualInfoReal P) *
        (∏ i : Fin n, sanovCondKernel P (y i) (x i)) := by
  have h2pow_pos : 0 < (2 : ℝ) ^ (-(n : ℝ) * jointMutualInfoReal P) :=
    Real.rpow_pos_of_pos (by norm_num) _
  rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := PMF.pi (fun _ : Fin n ↦ p) x)) with
    hpi0 | hpi_pos
  · rw [← hpi0]
    exact mul_nonneg h2pow_pos.le
      (Finset.prod_nonneg fun i _ ↦ sanovCondKernel_nonneg P (y i) (x i))
  · have hp_xi_pos : ∀ i : Fin n, 0 < (p (x i)).toReal := fun i ↦ by
      by_contra hle; push Not at hle
      have hp0 : (p (x i)).toReal = 0 := le_antisymm hle ENNReal.toReal_nonneg
      have hprod0 : (PMF.pi (fun _ : Fin n ↦ p) x).toReal = 0 := by
        rw [PMF.pi_apply, ENNReal.toReal_prod]
        exact Finset.prod_eq_zero (Finset.mem_univ i) hp0
      linarith
    have hPx : P.map Prod.fst = empiricalType x := by rw [← hx, map_fst_empiricalJointType]
    have hsupp_x : ∀ a : X, (p a).toReal = 0 → (P.map Prod.fst a).toReal = 0 := fun a hpa ↦ by
      by_contra hne
      have hcnt_pos : 0 < empiricalCount x a := by
        rw [hPx, toReal_empiricalType_apply] at hne
        by_contra hc0
        have hc : empiricalCount x a = 0 := Nat.eq_zero_of_not_pos hc0
        simp [hc] at hne
      obtain ⟨i, hi⟩ := (empiricalCount_pos_iff x a).mp hcnt_pos
      exact (hp_xi_pos i).ne' (hi ▸ hpa)
    have hPxy_pos : ∀ i : Fin n, 0 < (P (x i, y i)).toReal := fun i ↦ by
      rw [← hx, toReal_empiricalJointType_apply]
      have hcnt_pos : 0 < empiricalCount (fun j ↦ (x j, y j)) (x i, y i) :=
        (empiricalCount_pos_iff (fun j ↦ (x j, y j)) (x i, y i)).mpr ⟨i, rfl⟩
      exact div_pos (Nat.cast_pos.mpr hcnt_pos) (Nat.cast_pos.mpr (NeZero.pos n))
    have hPy_pos : ∀ i : Fin n, 0 < (P.map Prod.snd (y i)).toReal := fun i ↦ by
      rw [hPy, toReal_empiricalType_apply]
      have hcnt_pos : 0 < empiricalCount y (y i) :=
        (empiricalCount_pos_iff y (y i)).mpr ⟨i, rfl⟩
      exact div_pos (Nat.cast_pos.mpr hcnt_pos) (Nat.cast_pos.mpr (NeZero.pos n))
    have hr_eq : ∀ i : Fin n,
        sanovCondKernel P (y i) (x i) = (P (x i, y i)).toReal / (P.map Prod.snd (y i)).toReal :=
      fun i ↦ by dsimp [sanovCondKernel]; rw [ite_eq_right (hPy_pos i).ne']
    have hr_pos : ∀ i : Fin n, 0 < sanovCondKernel P (y i) (x i) := fun i ↦ by
      rw [hr_eq i]; exact div_pos (hPxy_pos i) (hPy_pos i)
    have hrhs_pos : 0 < (2 : ℝ) ^ (-(n : ℝ) * jointMutualInfoReal P) *
        (∏ i : Fin n, sanovCondKernel P (y i) (x i)) :=
      mul_pos h2pow_pos (Finset.prod_pos fun i _ ↦ hr_pos i)
    rw [← Real.log_le_log_iff hpi_pos hrhs_pos]
    have hlog_lhs : Real.log (PMF.pi (fun _ : Fin n ↦ p) x).toReal =
        (n : ℝ) * ∑ a : X, (P.map Prod.fst a).toReal * Real.log (p a).toReal := by
      rw [PMF.pi_apply, ENNReal.toReal_prod, Real.log_prod fun i _ ↦ (hp_xi_pos i).ne',
        sum_comp_eq_mul_sum_empiricalType x (fun a ↦ Real.log (p a).toReal), hPx]
    have hlog_r : Real.log (∏ i : Fin n, sanovCondKernel P (y i) (x i)) =
        (n : ℝ) * (pmfShannonEntropyReal (P.map Prod.snd) - pmfShannonEntropyReal P) := by
      rw [Real.log_prod fun i _ ↦ (hr_pos i).ne']
      have hterm_r : ∀ i : Fin n, Real.log (sanovCondKernel P (y i) (x i)) =
          Real.log (P (x i, y i)).toReal - Real.log (P.map Prod.snd (y i)).toReal := fun i ↦ by
        rw [hr_eq i, Real.log_div (hPxy_pos i).ne' (hPy_pos i).ne']
      simp_rw [hterm_r, Finset.sum_sub_distrib]
      have hsum_xy : ∑ i : Fin n, Real.log (P (x i, y i)).toReal =
          -(n : ℝ) * pmfShannonEntropyReal P := by
        rw [sum_comp_eq_mul_sum_empiricalType (fun i ↦ (x i, y i))
          (fun z ↦ Real.log (P z).toReal)]
        change (n : ℝ) * ∑ z : X × Y, (empiricalJointType x y z).toReal * Real.log (P z).toReal = _
        rw [hx, pmfShannonEntropyReal_def, neg_mul, neg_mul_eq_mul_neg]
        congr 1; rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun z _ ↦ ?_
        rw [Real.negMulLog_def]; ring
      have hsum_y : ∑ i : Fin n, Real.log (P.map Prod.snd (y i)).toReal =
          -(n : ℝ) * pmfShannonEntropyReal (P.map Prod.snd) := by
        rw [sum_comp_eq_mul_sum_empiricalType y (fun b ↦ Real.log (P.map Prod.snd b).toReal),
          ← hPy, pmfShannonEntropyReal_def, neg_mul, neg_mul_eq_mul_neg]
        congr 1; rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [Real.negMulLog_def]; ring
      rw [hsum_xy, hsum_y]; ring
    have hlog2_ne : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
    have hlog_pow : Real.log ((2 : ℝ) ^ (-(n : ℝ) * jointMutualInfoReal P)) =
        -(n : ℝ) * (pmfShannonEntropyReal (P.map Prod.fst) +
          pmfShannonEntropyReal (P.map Prod.snd) - pmfShannonEntropyReal P) := by
      rw [Real.log_rpow (by norm_num), jointMutualInfoReal_def, mul_assoc,
        div_mul_cancel₀ _ hlog2_ne]
    have hkl_nn : 0 ≤ discreteKLDiv (fun a : X ↦ (P.map Prod.fst a).toReal)
        (fun a : X ↦ (p a).toReal) :=
      discreteKLDiv_nonneg (fun _ ↦ ENNReal.toReal_nonneg) (fun _ ↦ ENNReal.toReal_nonneg)
        (P.map Prod.fst).sum_toReal_eq_one p.sum_toReal_eq_one hsupp_x
    have hkl_id := sanov_kl_marginal_identity (P.map Prod.fst) p hsupp_x
    rw [Real.log_mul h2pow_pos.ne' (Finset.prod_pos fun i _ ↦ hr_pos i).ne',
      hlog_pow, hlog_r, hlog_lhs]
    have hdiff : -(n : ℝ) * (pmfShannonEntropyReal (P.map Prod.fst) +
          pmfShannonEntropyReal (P.map Prod.snd) - pmfShannonEntropyReal P) +
        (n : ℝ) * (pmfShannonEntropyReal (P.map Prod.snd) - pmfShannonEntropyReal P) -
        (n : ℝ) * ∑ a : X, (P.map Prod.fst a).toReal * Real.log (p a).toReal =
        (n : ℝ) * discreteKLDiv (fun a : X ↦ (P.map Prod.fst a).toReal)
          (fun a : X ↦ (p a).toReal) := by
      rw [hkl_id]; ring
    linarith [mul_nonneg (Nat.cast_nonneg n) hkl_nn]

/-- **Sanov type-class probability upper bound**: for any input distribution `p : PMF X`,
output sequence `y : Fin n → Y`, and joint distribution `P : PMF (X × Y)`, the total product
probability of input sequences `x : Fin n → X` having joint empirical type `P` with `y` is at
most `2 ^ (-n * jointMutualInfoReal P)`. -/
theorem sum_pi_eq_empiricalJointType_le {n : ℕ} [NeZero n] {X Y : Type*} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] [Nonempty X] (p : PMF X) (y : Fin n → Y) (P : PMF (X × Y)) :
    (∑ x : Fin n → X,
      @ite ℝ (empiricalJointType x y = P) (Classical.propDecidable _)
        (PMF.pi (fun _ : Fin n ↦ p) x).toReal 0) ≤
      (2 : ℝ) ^ (-(n : ℝ) * jointMutualInfoReal P) := by
  classical
  have h2pow_pos : 0 < (2 : ℝ) ^ (-(n : ℝ) * jointMutualInfoReal P) :=
    Real.rpow_pos_of_pos (by norm_num) _
  by_cases hex : ∃ x₀ : Fin n → X, empiricalJointType x₀ y = P
  · obtain ⟨x₀, hx₀⟩ := hex
    have hPy : P.map Prod.snd = empiricalType y := by
      rw [← hx₀, map_snd_empiricalJointType]
    have hsum_r_pi : (∑ x : Fin n → X, ∏ i : Fin n, sanovCondKernel P (y i) (x i)) = 1 := by
      rw [← Fintype.prod_sum]
      exact Finset.prod_eq_one fun i _ ↦ sum_sanovCondKernel P (y i)
    calc (∑ x : Fin n → X,
          @ite ℝ (empiricalJointType x y = P) (Classical.propDecidable _)
            (PMF.pi (fun _ : Fin n ↦ p) x).toReal 0)
        ≤ ∑ x : Fin n → X,
            (2 : ℝ) ^ (-(n : ℝ) * jointMutualInfoReal P) *
              (∏ i : Fin n, sanovCondKernel P (y i) (x i)) := by
          refine Finset.sum_le_sum fun x _ ↦ ?_
          split_ifs with hx
          · exact sanov_pointwise_le p y P hPy hx
          · exact mul_nonneg h2pow_pos.le
              (Finset.prod_nonneg fun i _ ↦ sanovCondKernel_nonneg P (y i) (x i))
      _ = (2 : ℝ) ^ (-(n : ℝ) * jointMutualInfoReal P) *
            ∑ x : Fin n → X, ∏ i : Fin n, sanovCondKernel P (y i) (x i) := by
          rw [← Finset.mul_sum]
      _ = (2 : ℝ) ^ (-(n : ℝ) * jointMutualInfoReal P) := by
          rw [hsum_r_pi, mul_one]
  · have hzero : ∀ x : Fin n → X,
        @ite ℝ (empiricalJointType x y = P) (Classical.propDecidable _)
          (PMF.pi (fun _ : Fin n ↦ p) x).toReal 0 = 0 := fun x ↦ by
      split_ifs with hx
      · exact False.elim (hex ⟨x, hx⟩)
      · rfl
    simp_rw [hzero, Finset.sum_const_zero]
    exact h2pow_pos.le

end JointMutualInfoAndSanov

/-! ### Independent bounded-variable Chebyshev concentration on `PMF.pi` -/

section ProductConcentration

/-- Expectation of a coordinatewise product under an independent finite product `PMF.pi μ`. -/
theorem sum_toReal_pi_mul_prod {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*}
    [∀ i, Fintype (α i)] (μ : ∀ i, PMF (α i)) (h : ∀ i, α i → ℝ) :
    (∑ w : ∀ i, α i, (PMF.pi μ w).toReal * ∏ i : ι, h i (w i)) =
      ∏ i : ι, ∑ a : α i, (μ i a).toReal * h i a := by
  have hterm : ∀ w : ∀ i, α i,
      (PMF.pi μ w).toReal * (∏ i : ι, h i (w i)) =
        ∏ i : ι, (μ i (w i)).toReal * h i (w i) := fun w ↦ by
    rw [PMF.pi_apply, ENNReal.toReal_prod, Finset.prod_mul_distrib]
  simp_rw [hterm]
  exact (Fintype.prod_sum fun i a ↦ (μ i a).toReal * h i a).symm

private lemma sum_toReal_pi_mul_coord {ι : Type*} [Fintype ι] [DecidableEq ι] {α : Type*}
    [Fintype α] (μ : ι → PMF α) (i : ι) (h : α → ℝ) :
    (∑ w : ι → α, (PMF.pi μ w).toReal * h (w i)) = ∑ a : α, (μ i a).toReal * h a := by
  let H : ι → α → ℝ := fun k a ↦ if k = i then h a else 1
  have hprod : ∀ w : ι → α, (∏ k : ι, H k (w k)) = h (w i) := fun w ↦ by
    simp [H]
  have hrhs : (∏ k : ι, ∑ a : α, (μ k a).toReal * H k a) = ∑ a : α, (μ i a).toReal * h a := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    have hi : (∑ a : α, (μ i a).toReal * H i a) = ∑ a : α, (μ i a).toReal * h a := by
      simp [H]
    have hrest : (∏ k ∈ Finset.univ.erase i, ∑ a : α, (μ k a).toReal * H k a) = 1 :=
      Finset.prod_eq_one fun k hk ↦ by
        have hki : k ≠ i := (Finset.mem_erase.mp hk).1
        simp [H, hki, (μ k).sum_toReal_eq_one]
    rw [hi, hrest, mul_one]
  calc (∑ w : ι → α, (PMF.pi μ w).toReal * h (w i))
      = ∑ w : ι → α, (PMF.pi μ w).toReal * ∏ k : ι, H k (w k) :=
        Finset.sum_congr rfl fun w _ ↦ by rw [hprod]
    _ = ∏ k : ι, ∑ a : α, (μ k a).toReal * H k a := sum_toReal_pi_mul_prod μ H
    _ = ∑ a : α, (μ i a).toReal * h a := hrhs

private lemma sum_toReal_pi_mul_two_coords {ι : Type*} [Fintype ι] [DecidableEq ι] {α : Type*}
    [Fintype α] (μ : ι → PMF α) {i j : ι} (hij : i ≠ j) (h₁ h₂ : α → ℝ) :
    (∑ w : ι → α, (PMF.pi μ w).toReal * (h₁ (w i) * h₂ (w j))) =
      (∑ a : α, (μ i a).toReal * h₁ a) * (∑ b : α, (μ j b).toReal * h₂ b) := by
  let H : ι → α → ℝ := fun k a ↦ if k = i then h₁ a else if k = j then h₂ a else 1
  have hprod : ∀ w : ι → α, (∏ k : ι, H k (w k)) = h₁ (w i) * h₂ (w j) := fun w ↦ by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    have hi : H i (w i) = h₁ (w i) := by simp [H]
    have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
    rw [← Finset.mul_prod_erase (Finset.univ.erase i) _ hj_mem]
    have hj : H j (w j) = h₂ (w j) := by simp [H, hij.symm]
    have hrest : (∏ k ∈ (Finset.univ.erase i).erase j, H k (w k)) = 1 :=
      Finset.prod_eq_one fun k hk ↦ by
        have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
        have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
        simp [H, hki, hkj]
    rw [hi, hj, hrest, mul_one]
  have hrhs : (∏ k : ι, ∑ a : α, (μ k a).toReal * H k a) =
      (∑ a : α, (μ i a).toReal * h₁ a) * (∑ b : α, (μ j b).toReal * h₂ b) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    have hi : (∑ a : α, (μ i a).toReal * H i a) = ∑ a : α, (μ i a).toReal * h₁ a := by
      simp [H]
    have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
    rw [← Finset.mul_prod_erase (Finset.univ.erase i) _ hj_mem]
    have hj : (∑ a : α, (μ j a).toReal * H j a) = ∑ b : α, (μ j b).toReal * h₂ b := by
      simp [H, hij.symm]
    have hrest : (∏ k ∈ (Finset.univ.erase i).erase j, ∑ a : α, (μ k a).toReal * H k a) = 1 :=
      Finset.prod_eq_one fun k hk ↦ by
        have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
        have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
        simp [H, hki, hkj, (μ k).sum_toReal_eq_one]
    rw [hi, hj, hrest, mul_one]
  calc (∑ w : ι → α, (PMF.pi μ w).toReal * (h₁ (w i) * h₂ (w j)))
      = ∑ w : ι → α, (PMF.pi μ w).toReal * ∏ k : ι, H k (w k) :=
        Finset.sum_congr rfl fun w _ ↦ by rw [hprod]
    _ = ∏ k : ι, ∑ a : α, (μ k a).toReal * H k a := sum_toReal_pi_mul_prod μ H
    _ = (∑ a : α, (μ i a).toReal * h₁ a) * (∑ b : α, (μ j b).toReal * h₂ b) := hrhs

/-- **Chebyshev tail bound for independent `[0, 1]` random variables**: for `0 < m`, `p₀ < q₀`,
and coordinate functions `f i : α → ℝ` taking values in `[0, 1]` with `μ i`-expectation at most
`p₀`, the `PMF.pi μ`-probability that `∑ i, f i (w i) ≥ m * q₀` is at most
`1 / (4 * m * (q₀ - p₀) ^ 2)`. -/
theorem pi_sum_le_one_sub_prob_le_chebyshev {m : ℕ} (hm : 0 < m) {α : Type*} [Fintype α]
    (μ : Fin m → PMF α) (f : Fin m → α → ℝ) (hf0 : ∀ i a, 0 ≤ f i a)
    (hf1 : ∀ i a, f i a ≤ 1) {p₀ q₀ : ℝ} (hpq : p₀ < q₀)
    (hmean : ∀ i, ∑ a : α, (μ i a).toReal * f i a ≤ p₀) :
    (∑ w : Fin m → α, if (m : ℝ) * q₀ ≤ ∑ i : Fin m, f i (w i) then
      (PMF.pi μ w).toReal else 0) ≤
      1 / (4 * (m : ℝ) * (q₀ - p₀) ^ 2) := by
  let e : Fin m → ℝ := fun i ↦ ∑ a : α, (μ i a).toReal * f i a
  let g : Fin m → α → ℝ := fun i a ↦ f i a - e i
  have hg_mean : ∀ i : Fin m, ∑ a : α, (μ i a).toReal * g i a = 0 := fun i ↦ by
    have h1 : ∀ a : α, (μ i a).toReal * g i a =
        (μ i a).toReal * f i a - e i * (μ i a).toReal := fun a ↦ by
      dsimp [g]; ring
    simp_rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum, (μ i).sum_toReal_eq_one, mul_one]
    exact sub_self (e i)
  have hg_var : ∀ i : Fin m, ∑ a : α, (μ i a).toReal * (g i a) ^ 2 ≤ 1 / 4 := fun i ↦ by
    have h1 : ∀ a : α, (μ i a).toReal * (g i a) ^ 2 =
        (μ i a).toReal * (f i a) ^ 2 - 2 * e i * ((μ i a).toReal * f i a) +
          (e i) ^ 2 * (μ i a).toReal := fun a ↦ by
      dsimp [g]; ring
    have hsq_le : ∑ a : α, (μ i a).toReal * (f i a) ^ 2 ≤ e i := by
      refine Finset.sum_le_sum fun a _ ↦ ?_
      have hfa : (f i a) ^ 2 ≤ f i a := by nlinarith [hf0 i a, hf1 i a]
      exact mul_le_mul_of_nonneg_left hfa ENNReal.toReal_nonneg
    have hid : ∑ a : α, (μ i a).toReal * (g i a) ^ 2 =
        (∑ a : α, (μ i a).toReal * (f i a) ^ 2) - (e i) ^ 2 := by
      simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        (μ i).sum_toReal_eq_one, mul_one]
      dsimp [e]; ring
    rw [hid]
    nlinarith [sq_nonneg (e i - 1 / 2)]
  have hexp_sq :
      (∑ w : Fin m → α, (PMF.pi μ w).toReal * (∑ i : Fin m, g i (w i)) ^ 2) ≤ (m : ℝ) / 4 := by
    have hexpand : ∀ w : Fin m → α,
        (PMF.pi μ w).toReal * (∑ i : Fin m, g i (w i)) ^ 2 =
          ∑ i : Fin m, ∑ j : Fin m, (PMF.pi μ w).toReal * (g i (w i) * g j (w j)) := fun w ↦ by
      rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum _ _ _
    simp_rw [hexpand]
    rw [Finset.sum_comm]
    have hdiag : ∀ i : Fin m,
        (∑ w : Fin m → α, ∑ j : Fin m, (PMF.pi μ w).toReal * (g i (w i) * g j (w j))) ≤ 1 / 4 := by
      intro i
      rw [Finset.sum_comm, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
      have hself : (∑ w : Fin m → α, (PMF.pi μ w).toReal * (g i (w i) * g i (w i))) =
          ∑ a : α, (μ i a).toReal * (g i a) ^ 2 := by
        have h := sum_toReal_pi_mul_coord μ i (fun a ↦ (g i a) ^ 2)
        simpa only [sq] using h
      have hoff : (∑ j ∈ Finset.univ.erase i,
          ∑ w : Fin m → α, (PMF.pi μ w).toReal * (g i (w i) * g j (w j))) = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by
          have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
          rw [sum_toReal_pi_mul_two_coords μ hij (g i) (g j), hg_mean i, zero_mul]
      rw [hself, hoff, add_zero]
      exact hg_var i
    calc (∑ i : Fin m, ∑ w : Fin m → α, ∑ j : Fin m,
          (PMF.pi μ w).toReal * (g i (w i) * g j (w j)))
        ≤ ∑ _i : Fin m, (1 / 4 : ℝ) := Finset.sum_le_sum fun i _ ↦ hdiag i
      _ = (m : ℝ) / 4 := by simp [div_eq_mul_inv]
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hqp_pos : 0 < q₀ - p₀ := sub_pos.mpr hpq
  have hthresh_pos : 0 < (m : ℝ) * (q₀ - p₀) := mul_pos hm_pos hqp_pos
  have hsq_pos : 0 < ((m : ℝ) * (q₀ - p₀)) ^ 2 := sq_pos_of_pos hthresh_pos
  have he_sum : ∑ i : Fin m, e i ≤ (m : ℝ) * p₀ :=
    (Finset.sum_le_sum fun i _ ↦ hmean i).trans_eq (by simp)
  have hmarkov :
      (∑ w : Fin m → α, if (m : ℝ) * q₀ ≤ ∑ i : Fin m, f i (w i) then
        (PMF.pi μ w).toReal else 0) * ((m : ℝ) * (q₀ - p₀)) ^ 2 ≤ (m : ℝ) / 4 := by
    rw [Finset.sum_mul]
    refine (Finset.sum_le_sum fun w _ ↦ ?_).trans hexp_sq
    by_cases hw : (m : ℝ) * q₀ ≤ ∑ i : Fin m, f i (w i)
    · simp only [hw, ↓reduceIte]
      have hg_ge : (m : ℝ) * (q₀ - p₀) ≤ ∑ i : Fin m, g i (w i) := by
        have hsum_g : ∑ i : Fin m, g i (w i) =
            (∑ i : Fin m, f i (w i)) - ∑ i : Fin m, e i := by
          simp only [g, Finset.sum_sub_distrib]
        linarith
      have hsq_le : ((m : ℝ) * (q₀ - p₀)) ^ 2 ≤ (∑ i : Fin m, g i (w i)) ^ 2 :=
        pow_le_pow_left₀ hthresh_pos.le hg_ge 2
      exact mul_le_mul_of_nonneg_left hsq_le ENNReal.toReal_nonneg
    · simp only [hw, ↓reduceIte, zero_mul]
      exact mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)
  have hdiv := (le_div_iff₀ hsq_pos).mpr hmarkov
  refine hdiv.trans_eq ?_
  have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
  have hqp_ne : q₀ - p₀ ≠ 0 := hqp_pos.ne'
  field_simp [hm_ne, hqp_ne]

/-! ### Hamming ball bound and greedy maximal packing on `Fin m → Bool` -/

/-- Upper bound on the binary closed Hamming ball volume: for `r ≤ m`,
`hammingBallVolume 2 m r ≤ (4 / 3) ^ m * 3 ^ r`. -/
theorem hammingBallVolume_two_le (m r : ℕ) (hrm : r ≤ m) :
    (TauCeti.hammingBallVolume 2 m r : ℝ) ≤ (4 / 3 : ℝ) ^ m * (3 : ℝ) ^ r := by
  have hbinom : (4 / 3 : ℝ) ^ m =
      ∑ j ∈ Finset.range (m + 1), (m.choose j : ℝ) * (1 / 3 : ℝ) ^ j := by
    have h43 : (4 / 3 : ℝ) = 1 / 3 + 1 := by norm_num
    rw [h43, add_pow]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [mul_comm]
  have hsub : Finset.range (r + 1) ⊆ Finset.range (m + 1) :=
    Finset.range_mono (Nat.succ_le_succ hrm)
  have hpart : (∑ j ∈ Finset.range (r + 1), (m.choose j : ℝ) * (1 / 3 : ℝ) ^ j) ≤
      (4 / 3 : ℝ) ^ m := by
    rw [hbinom]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ ↦ by positivity
  have hlow : (1 / 3 : ℝ) ^ r * (TauCeti.hammingBallVolume 2 m r : ℝ) ≤
      ∑ j ∈ Finset.range (r + 1), (m.choose j : ℝ) * (1 / 3 : ℝ) ^ j := by
    rw [TauCeti.hammingBallVolume_def]
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    have hjr : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hpow : (1 / 3 : ℝ) ^ r ≤ (1 / 3 : ℝ) ^ j :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hjr
    simp only [one_pow, mul_one]
    calc (1 / 3 : ℝ) ^ r * (m.choose j : ℝ)
        = (m.choose j : ℝ) * (1 / 3 : ℝ) ^ r := mul_comm _ _
      _ ≤ (m.choose j : ℝ) * (1 / 3 : ℝ) ^ j :=
          mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg _)
  have hmul := mul_le_mul_of_nonneg_left (hlow.trans hpart)
    (pow_nonneg (by norm_num : (0 : ℝ) ≤ 3) r)
  have hcancel : (3 : ℝ) ^ r * (1 / 3 : ℝ) ^ r = 1 := by
    rw [← mul_pow]; norm_num
  calc (TauCeti.hammingBallVolume 2 m r : ℝ)
      = ((3 : ℝ) ^ r * (1 / 3 : ℝ) ^ r) * (TauCeti.hammingBallVolume 2 m r : ℝ) := by
        rw [hcancel, one_mul]
    _ = (3 : ℝ) ^ r * ((1 / 3 : ℝ) ^ r * (TauCeti.hammingBallVolume 2 m r : ℝ)) := by ring
    _ ≤ (3 : ℝ) ^ r * (4 / 3 : ℝ) ^ m := hmul
    _ = (4 / 3 : ℝ) ^ m * (3 : ℝ) ^ r := mul_comm _ _

/-- **Greedy binary Hamming packing bound**: for every length `m : ℕ`, there exists a binary code
`C : Finset (Fin m → Bool)` with pairwise Hamming distance strictly greater than `m / 4` and
cardinality at least `(27 / 16) ^ (m / 4)`. -/
theorem exists_hamming_code_card_ge (m : ℕ) :
    ∃ C : Finset (Fin m → Bool),
      (∀ u ∈ C, ∀ v ∈ C, u ≠ v → m / 4 < hammingDist u v) ∧
      (27 / 16 : ℝ) ^ (m / 4) ≤ (C.card : ℝ) := by
  classical
  obtain ⟨S, _, hsep, _, hgilb⟩ := TauCeti.exists_code_gilbert_bound (ι := Fin m) (α := Bool)
    (d := m / 4 + 1) (Nat.le_add_left 1 _)
  let hfin : S.Finite := Set.toFinite S
  let C : Finset (Fin m → Bool) := hfin.toFinset
  have hC_mem : ∀ u : Fin m → Bool, u ∈ C ↔ u ∈ S := fun u ↦ hfin.mem_toFinset
  have hC_card : C.card = Nat.card S := (Set.ncard_eq_toFinset_card S hfin).symm.trans
    (Nat.card_coe_set_eq S).symm
  refine ⟨C, fun u hu v hv huv ↦ ?_, ?_⟩
  · exact Nat.lt_of_succ_le (hsep u ((hC_mem u).mp hu) v ((hC_mem v).mp hv) huv)
  · simp only [Fintype.card_bool, Fintype.card_fin, Nat.add_sub_cancel] at hgilb
    rw [← hC_card] at hgilb
    have hgilb_r :
        (2 : ℝ) ^ m ≤ (C.card : ℝ) * (TauCeti.hammingBallVolume 2 m (m / 4) : ℝ) := by
      exact_mod_cast hgilb
    have hball :
        (TauCeti.hammingBallVolume 2 m (m / 4) : ℝ) ≤ (4 / 3 : ℝ) ^ m * (3 : ℝ) ^ (m / 4) :=
      hammingBallVolume_two_le m (m / 4) (Nat.div_le_self m 4)
    have hprod_le : (2 : ℝ) ^ m ≤ (C.card : ℝ) * ((4 / 3 : ℝ) ^ m * (3 : ℝ) ^ (m / 4)) :=
      hgilb_r.trans (mul_le_mul_of_nonneg_left hball (Nat.cast_nonneg _))
    have h2_eq : (2 : ℝ) ^ m = (4 / 3 : ℝ) ^ m * (3 / 2 : ℝ) ^ m := by
      rw [← mul_pow]; norm_num
    have h43_pos : (0 : ℝ) < (4 / 3 : ℝ) ^ m := pow_pos (by norm_num) m
    have h32_le : (3 / 2 : ℝ) ^ m ≤ (C.card : ℝ) * (3 : ℝ) ^ (m / 4) := by
      have hmul : (4 / 3 : ℝ) ^ m * (3 / 2 : ℝ) ^ m ≤
          (4 / 3 : ℝ) ^ m * ((C.card : ℝ) * (3 : ℝ) ^ (m / 4)) := by
        linarith [h2_eq, hprod_le]
      exact le_of_mul_le_mul_left hmul h43_pos
    have h4r_le : 4 * (m / 4) ≤ m := Nat.mul_div_le m 4
    have hpow_ge : (3 / 2 : ℝ) ^ (4 * (m / 4)) ≤ (3 / 2 : ℝ) ^ m :=
      pow_le_pow_right₀ (by norm_num) h4r_le
    have h3_pos : (0 : ℝ) < (3 : ℝ) ^ (m / 4) := pow_pos (by norm_num) (m / 4)
    have h2716 : (27 / 16 : ℝ) ^ (m / 4) * (3 : ℝ) ^ (m / 4) = (3 / 2 : ℝ) ^ (4 * (m / 4)) := by
      rw [← mul_pow, pow_mul]; norm_num
    have hmul_le : (27 / 16 : ℝ) ^ (m / 4) * (3 : ℝ) ^ (m / 4) ≤
        (C.card : ℝ) * (3 : ℝ) ^ (m / 4) := by
      linarith [h2716, hpow_ge, h32_le]
    exact le_of_mul_le_mul_right hmul_le h3_pos

/-! ### Exponential Markov (Chernoff) bound for independent `[0, 1]` variables on `PMF.pi` -/

private lemma exp_le_one_add_two_mul_of_mem_Icc {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    Real.exp z ≤ 1 + 2 * z := by
  have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ))
    (sub_nonneg.mpr hz1) hz0 (sub_add_cancel 1 z)
  simp only [smul_eq_mul, mul_zero, zero_add, mul_one, Real.exp_zero] at hconv
  nlinarith [Real.exp_one_lt_three]

/-- **Exponential Markov (Chernoff) upper-tail bound**: for `μ : PMF α` and `Z : α → ℝ` taking
values in `[0, 1]` with `∑ a, (μ a).toReal * Z a ≤ ε`, the i.i.d. product probability under
`PMF.pi (fun _ : Fin K ↦ μ)` that `∑ j : Fin K, Z (w j) ≥ K * δ` is at most
`Real.exp (-K * (δ - 2 * ε))`. -/
theorem pi_sum_ge_prob_le_chernoff {K : ℕ} {α : Type*} [Fintype α] (μ : PMF α) (Z : α → ℝ)
    (hZ0 : ∀ a, 0 ≤ Z a) (hZ1 : ∀ a, Z a ≤ 1) {ε δ : ℝ}
    (hmean : ∑ a : α, (μ a).toReal * Z a ≤ ε) :
    (∑ w : Fin K → α, if (K : ℝ) * δ ≤ ∑ j : Fin K, Z (w j) then
      (PMF.pi (fun _ : Fin K ↦ μ) w).toReal else 0) ≤
      Real.exp (-(K : ℝ) * (δ - 2 * ε)) := by
  have hmgf_one : (∑ a : α, (μ a).toReal * Real.exp (Z a)) ≤ Real.exp (2 * ε) := by
    have h1 : (∑ a : α, (μ a).toReal * Real.exp (Z a)) ≤
        ∑ a : α, (μ a).toReal * (1 + 2 * Z a) :=
      Finset.sum_le_sum fun a _ ↦
        mul_le_mul_of_nonneg_left (exp_le_one_add_two_mul_of_mem_Icc (hZ0 a) (hZ1 a))
          ENNReal.toReal_nonneg
    have h2 : (∑ a : α, (μ a).toReal * (1 + 2 * Z a)) =
        1 + 2 * (∑ a : α, (μ a).toReal * Z a) := by
      have hterm : ∀ a : α, (μ a).toReal * (1 + 2 * Z a) =
          (μ a).toReal + 2 * ((μ a).toReal * Z a) := fun a ↦ by ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, μ.sum_toReal_eq_one]
    calc (∑ a : α, (μ a).toReal * Real.exp (Z a))
        ≤ 1 + 2 * (∑ a : α, (μ a).toReal * Z a) := h1.trans_eq h2
      _ ≤ 2 * ε + 1 := by linarith
      _ ≤ Real.exp (2 * ε) := Real.add_one_le_exp (2 * ε)
  have hmgf_nn : 0 ≤ ∑ a : α, (μ a).toReal * Real.exp (Z a) :=
    Finset.sum_nonneg fun a _ ↦ mul_nonneg ENNReal.toReal_nonneg (Real.exp_pos _).le
  have hmgf_pi :
      (∑ w : Fin K → α, (PMF.pi (fun _ : Fin K ↦ μ) w).toReal *
        Real.exp (∑ j : Fin K, Z (w j))) ≤ Real.exp ((K : ℝ) * (2 * ε)) := by
    have hprod_exp : ∀ w : Fin K → α,
        Real.exp (∑ j : Fin K, Z (w j)) = ∏ j : Fin K, Real.exp (Z (w j)) := fun w ↦
      Real.exp_sum Finset.univ (fun j ↦ Z (w j))
    simp_rw [hprod_exp]
    rw [sum_toReal_pi_mul_prod (fun _ : Fin K ↦ μ) (fun _ a ↦ Real.exp (Z a)),
      Finset.prod_const, Finset.card_fin, Real.exp_natCast_mul]
    exact pow_le_pow_left₀ hmgf_nn hmgf_one K
  have hmarkov :
      (∑ w : Fin K → α, if (K : ℝ) * δ ≤ ∑ j : Fin K, Z (w j) then
        (PMF.pi (fun _ : Fin K ↦ μ) w).toReal else 0) * Real.exp ((K : ℝ) * δ) ≤
        Real.exp ((K : ℝ) * (2 * ε)) := by
    rw [Finset.sum_mul]
    refine (Finset.sum_le_sum fun w _ ↦ ?_).trans hmgf_pi
    by_cases hw : (K : ℝ) * δ ≤ ∑ j : Fin K, Z (w j)
    · simp only [hw, ↓reduceIte]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hw) ENNReal.toReal_nonneg
    · simp only [hw, ↓reduceIte, zero_mul]
      exact mul_nonneg ENNReal.toReal_nonneg (Real.exp_pos _).le
  have hmul := mul_le_mul_of_nonneg_right hmarkov (Real.exp_pos (-(K : ℝ) * δ)).le
  rw [mul_assoc, ← Real.exp_add, show (K : ℝ) * δ + -(K : ℝ) * δ = 0 by ring,
    Real.exp_zero, mul_one, ← Real.exp_add] at hmul
  exact hmul.trans_eq (by congr 1; ring)

end ProductConcentration

/-! ### Non-vacuity and separation witnesses -/

section Witnesses

/-- Diagonal vs. uniform-product empirical joint types on `Bool` separate positive mutual
information ($I = 1$ bit) from zero mutual information ($I = 0$ bits). -/
theorem exists_empiricalJointType_bool_separation :
    ∃ (x₁ y₁ : Fin 2 → Bool) (x₂ y₂ : Fin 4 → Bool),
      jointMutualInfoReal (empiricalJointType x₁ y₁) = 1 ∧
      jointMutualInfoReal (empiricalJointType x₂ y₂) = 0 := by
  let x₁ : Fin 2 → Bool := ![true, false]
  let y₁ : Fin 2 → Bool := ![true, false]
  let x₂ : Fin 4 → Bool := ![true, true, false, false]
  let y₂ : Fin 4 → Bool := ![true, false, true, false]
  have hlog2 : Real.log (2 : ℝ) ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have hlog_half : Real.log (1 / 2 : ℝ) = -Real.log 2 := by rw [one_div, Real.log_inv]
  have hlog_quarter : Real.log (1 / 4 : ℝ) = -2 * Real.log 2 := by
    rw [one_div, Real.log_inv, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; ring
  have h1 : jointMutualInfoReal (empiricalJointType x₁ y₁) = 1 := by
    rw [jointMutualInfoReal_eq_sum_negMulLog]
    simp only [Fintype.sum_bool, Fintype.sum_prod_type, toReal_empiricalJointType_apply]
    have c_tt : empiricalCount (fun i : Fin 2 ↦ (x₁ i, y₁ i)) (true, true) = 1 := by decide
    have c_tf : empiricalCount (fun i : Fin 2 ↦ (x₁ i, y₁ i)) (true, false) = 0 := by decide
    have c_ft : empiricalCount (fun i : Fin 2 ↦ (x₁ i, y₁ i)) (false, true) = 0 := by decide
    have c_ff : empiricalCount (fun i : Fin 2 ↦ (x₁ i, y₁ i)) (false, false) = 1 := by decide
    rw [c_tt, c_tf, c_ft, c_ff]
    norm_num [Real.negMulLog_def, hlog_half]
    field_simp [hlog2]; ring
  have h2 : jointMutualInfoReal (empiricalJointType x₂ y₂) = 0 := by
    rw [jointMutualInfoReal_eq_sum_negMulLog]
    simp only [Fintype.sum_bool, Fintype.sum_prod_type, toReal_empiricalJointType_apply]
    have c_tt : empiricalCount (fun i : Fin 4 ↦ (x₂ i, y₂ i)) (true, true) = 1 := by decide
    have c_tf : empiricalCount (fun i : Fin 4 ↦ (x₂ i, y₂ i)) (true, false) = 1 := by decide
    have c_ft : empiricalCount (fun i : Fin 4 ↦ (x₂ i, y₂ i)) (false, true) = 1 := by decide
    have c_ff : empiricalCount (fun i : Fin 4 ↦ (x₂ i, y₂ i)) (false, false) = 1 := by decide
    rw [c_tt, c_tf, c_ft, c_ff]
    norm_num [Real.negMulLog_def, hlog_half, hlog_quarter]
    ring
  exact ⟨x₁, y₁, x₂, y₂, h1, h2⟩

/-- Non-vacuity witness on `Fin 4 → Bool` and `Bool` for greedy Hamming packing, Chebyshev
concentration, and Chernoff upper-tail bounds. -/
private theorem exists_bool_hamming_and_tail_witness :
    (∃ C : Finset (Fin 4 → Bool),
      (∀ u ∈ C, ∀ v ∈ C, u ≠ v → 1 < hammingDist u v) ∧ 2 ≤ C.card) ∧
    (∃ (μ : PMF Bool) (f : Bool → ℝ),
      (∀ b, 0 ≤ f b) ∧ (∀ b, f b ≤ 1) ∧
      (∑ b : Bool, (μ b).toReal * f b ≤ 1 / 8) ∧
      (∑ w : Fin 8 → Bool, if (8 : ℝ) * (1 / 2) ≤ ∑ j : Fin 8, f (w j) then
        (PMF.pi (fun _ : Fin 8 ↦ μ) w).toReal else 0) ≤ Real.exp (-2) ∧
      (∑ w : Fin 8 → Bool, if (8 : ℝ) * (1 / 2) ≤ ∑ j : Fin 8, f (w j) then
        (PMF.pi (fun _ : Fin 8 ↦ μ) w).toReal else 0) ≤ 2 / 9) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨C, hsep, hcard⟩ := exists_hamming_code_card_ge 4
    refine ⟨C, fun u hu v hv huv ↦ by simpa using hsep u hu v hv huv, ?_⟩
    have hpow : (27 / 16 : ℝ) ^ (4 / 4) = 27 / 16 := by norm_num
    rw [hpow] at hcard
    have hgt : (1 : ℝ) < (C.card : ℝ) := by linarith
    exact by exact_mod_cast hgt
  · let μ : PMF Bool := PMF.uniformFintype Bool
    let f : Bool → ℝ := fun b ↦ if b then 1 / 4 else 0
    have hf0 : ∀ b, 0 ≤ f b := fun b ↦ by cases b <;> simp [f]
    have hf1 : ∀ b, f b ≤ 1 := fun b ↦ by cases b <;> norm_num [f]
    have hmean : ∑ b : Bool, (μ b).toReal * f b ≤ 1 / 8 := by
      rw [Fintype.sum_bool]
      simp only [μ, f, PMF.uniformFintype_apply, Fintype.card_bool, Nat.cast_ofNat, ↓reduceIte,
        Bool.false_eq_true, mul_zero, add_zero, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
      norm_num
    refine ⟨μ, f, hf0, hf1, hmean,
      (pi_sum_ge_prob_le_chernoff μ f hf0 hf1 hmean).trans_eq (by congr 1; norm_num),
      (pi_sum_le_one_sub_prob_le_chebyshev (by omega : 0 < 8) (fun _ ↦ μ) (fun _ ↦ f)
        (fun _ ↦ hf0) (fun _ ↦ hf1) (by norm_num : (1 / 8 : ℝ) < 1 / 2)
        (fun _ ↦ hmean)).trans_eq (by norm_num)⟩

end Witnesses

end PaperLib.InformationTheory

end
