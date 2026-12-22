module

public import PaperLib.InformationTheory.Coding.PolarCode.OneStepPolarization

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Arıkan's Channel Polarization Theorem and Fast Bhattacharyya Polarization

This module establishes Arıkan's channel polarization theorem and fast exponential polarization of
the Bhattacharyya parameter for binary-input discrete memoryless channels. Decomposing the
depth-$(n + 1)$ synthetic channels `polarizedSubchannel V (n + 1)` into their upper and lower
halves identifies them up to output-alphabet bijection with
`polarizedSubchannel (polarizeMinus V) n` and `polarizedSubchannel (polarizePlus V) n`. Iterating
the one-step geometric potential contraction from `OneStepPolarization` yields exponential decay of
the average polarization potential and capacity polarization to $I(V)$ and $1 - I(V)$ for every
margin $\delta \in (0, 1)$. Combining Doob's maximal inequality on the binary Bhattacharyya tree,
super-exponential decay along non-hitting paths tracked by `Nat.popcount`, and a second-moment
Chebyshev bound on binary weights yields fast Bhattacharyya polarization at threshold $4^{-n}$.

All theorems are proved under standard Lean axioms.

## Main declarations

* `InformationTheory.polarUpperIndex`, `InformationTheory.polarLowerIndex`,
  `InformationTheory.polarUpperIndex_val`, `InformationTheory.polarLowerIndex_val`,
  `InformationTheory.sum_fin_two_pow_succ`, `InformationTheory.prod_fin_two_pow_succ`:
  upper-half and lower-half index embeddings into `Fin (2 ^ (n + 1))` and sum/product splitting.
* `InformationTheory.polarUpperOutputEquiv`, `InformationTheory.polarLowerOutputEquiv`,
  `InformationTheory.toReal_polarizedSubchannel_polarUpperIndex`,
  `InformationTheory.toReal_polarizedSubchannel_polarLowerIndex`,
  `InformationTheory.symCapacity_polarizedSubchannel_polarUpperIndex`,
  `InformationTheory.symCapacity_polarizedSubchannel_polarLowerIndex`,
  `InformationTheory.bhattacharyyaCoeff_polarizedSubchannel_polarUpperIndex`,
  `InformationTheory.bhattacharyyaCoeff_polarizedSubchannel_polarLowerIndex`,
  `InformationTheory.polarPotential_polarizedSubchannel_polarUpperIndex`,
  `InformationTheory.polarPotential_polarizedSubchannel_polarLowerIndex`,
  `InformationTheory.symCapacity_polarizedSubchannel_zero`,
  `InformationTheory.bhattacharyyaCoeff_polarizedSubchannel_zero`,
  `InformationTheory.polarPotential_polarizedSubchannel_zero`:
  recursive tree decomposition of `polarizedSubchannel` and base-case identities.
* `InformationTheory.mean_polarPotential_polarizedSubchannel_le`,
  `InformationTheory.tendsto_unpolarizedIndices_fraction`,
  `InformationTheory.tendsto_goodPolarIndices_fraction`,
  `InformationTheory.tendsto_badPolarIndices_fraction`:
  $n$-step geometric potential contraction and Arıkan's capacity polarization theorem.
* `InformationTheory.tendsto_bhattacharyyaGoodIndices_fraction`:
  fast Bhattacharyya polarization theorem at threshold $4^{-n}$.
* `InformationTheory.exists_binarySymmetricChannel_polarization_witness`:
  concrete non-trivial witness on the binary symmetric channel with crossover probability $1/4$.

## References

* Jincheng Dai, Jinnan Piao, Kai Niu, *Progressive Rate-Filling: A Framework for Agile
  Construction of Multilevel Polar-Coded Modulation*, arXiv:2011.10308 (2020) (source licensed
  under CC BY 4.0).
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open Filter Finset MeasureTheory ProbabilityTheory

namespace InformationTheory

/-! ### Recursive tree decomposition of `polarizedSubchannel V (n + 1)` -/

section RecursiveTreeDecomposition

/-- Upper-half index embedding `r ↦ ⟨r.val, ...⟩` from `Fin (2 ^ n)` into
`Fin (2 ^ (n + 1))`. -/
def polarUpperIndex (n : ℕ) (r : Fin (2 ^ n)) : Fin (2 ^ (n + 1)) :=
  ⟨r.val, by have := r.isLt; have := Nat.pow_succ 2 n; omega⟩

/-- Lower-half index embedding `r ↦ ⟨2 ^ n + r.val, ...⟩` from `Fin (2 ^ n)` into
`Fin (2 ^ (n + 1))`. -/
def polarLowerIndex (n : ℕ) (r : Fin (2 ^ n)) : Fin (2 ^ (n + 1)) :=
  ⟨2 ^ n + r.val, by have := r.isLt; have := Nat.pow_succ 2 n; omega⟩

/-- The underlying natural number of `polarUpperIndex n r` equals `r.val`. -/
@[simp]
theorem polarUpperIndex_val (n : ℕ) (r : Fin (2 ^ n)) :
    (polarUpperIndex n r).val = r.val := (rfl)

/-- The underlying natural number of `polarLowerIndex n r` equals `2 ^ n + r.val`. -/
@[simp]
theorem polarLowerIndex_val (n : ℕ) (r : Fin (2 ^ n)) :
    (polarLowerIndex n r).val = 2 ^ n + r.val := (rfl)

private lemma twoProdFinEquiv_zero_eq (n : ℕ) (r : Fin (2 ^ n)) :
    twoProdFinEquiv n (0, r) = polarUpperIndex n r := by
  ext; rw [twoProdFinEquiv_apply, polarUpperIndex_val]; simp

private lemma twoProdFinEquiv_one_eq (n : ℕ) (r : Fin (2 ^ n)) :
    twoProdFinEquiv n (1, r) = polarLowerIndex n r := by
  ext; rw [twoProdFinEquiv_apply, polarLowerIndex_val]; simp

/-- Sum over `Fin (2 ^ (n + 1))` splits into upper-half and lower-half sums over
`Fin (2 ^ n)`. -/
theorem sum_fin_two_pow_succ {M : Type*} [AddCommMonoid M] (n : ℕ)
    (f : Fin (2 ^ (n + 1)) → M) :
    (∑ i : Fin (2 ^ (n + 1)), f i) =
      ∑ r : Fin (2 ^ n), (f (polarUpperIndex n r) + f (polarLowerIndex n r)) := by
  rw [← (twoProdFinEquiv n).sum_comp, Fintype.sum_prod_type]
  have huniv : (Finset.univ : Finset (Fin 2)) = {0, 1} := rfl
  rw [huniv, Finset.sum_pair (by decide : (0 : Fin 2) ≠ 1), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [twoProdFinEquiv_zero_eq, twoProdFinEquiv_one_eq]

/-- Product over `Fin (2 ^ (n + 1))` splits into upper-half and lower-half products over
`Fin (2 ^ n)`. -/
theorem prod_fin_two_pow_succ {M : Type*} [CommMonoid M] (n : ℕ)
    (f : Fin (2 ^ (n + 1)) → M) :
    (∏ i : Fin (2 ^ (n + 1)), f i) =
      ∏ r : Fin (2 ^ n), (f (polarUpperIndex n r) * f (polarLowerIndex n r)) := by
  rw [← (twoProdFinEquiv n).prod_comp, Fintype.prod_prod_type]
  have huniv : (Finset.univ : Finset (Fin 2)) = {0, 1} := rfl
  rw [huniv, Finset.prod_pair (by decide : (0 : Fin 2) ≠ 1), ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun r _ ↦ ?_
  rw [twoProdFinEquiv_zero_eq, twoProdFinEquiv_one_eq]

private def appendTwoPow {α : Type*} (n : ℕ) (u₀ u₁ : Fin (2 ^ n) → α) :
    Fin (2 ^ (n + 1)) → α :=
  fun i ↦ if h : i.val < 2 ^ n then u₀ ⟨i.val, h⟩
    else u₁ ⟨i.val - 2 ^ n, by have := i.isLt; have := Nat.pow_succ 2 n; omega⟩

private lemma appendTwoPow_apply_lt {α : Type*} (n : ℕ) (u₀ u₁ : Fin (2 ^ n) → α)
    (i : Fin (2 ^ (n + 1))) (hi : i.val < 2 ^ n) :
    appendTwoPow n u₀ u₁ i = u₀ ⟨i.val, hi⟩ := by
  simp [appendTwoPow, hi]

private lemma appendTwoPow_apply_ge {α : Type*} (n : ℕ) (u₀ u₁ : Fin (2 ^ n) → α)
    (i : Fin (2 ^ (n + 1))) (hi : ¬ i.val < 2 ^ n) :
    appendTwoPow n u₀ u₁ i =
      u₁ ⟨i.val - 2 ^ n, by have := i.isLt; have := Nat.pow_succ 2 n; omega⟩ := by
  simp [appendTwoPow, hi]

private lemma appendTwoPow_polarUpperIndex {α : Type*} (n : ℕ) (u₀ u₁ : Fin (2 ^ n) → α)
    (r : Fin (2 ^ n)) : appendTwoPow n u₀ u₁ (polarUpperIndex n r) = u₀ r := by
  rw [appendTwoPow_apply_lt n u₀ u₁ _ r.isLt]; rfl

private lemma appendTwoPow_polarLowerIndex {α : Type*} (n : ℕ) (u₀ u₁ : Fin (2 ^ n) → α)
    (r : Fin (2 ^ n)) : appendTwoPow n u₀ u₁ (polarLowerIndex n r) = u₁ r := by
  have hnot : ¬ (polarLowerIndex n r).val < 2 ^ n := by rw [polarLowerIndex_val]; omega
  rw [appendTwoPow_apply_ge n u₀ u₁ _ hnot]
  congr 1; ext; simp [polarLowerIndex_val]

private lemma polarTransformMatrix_succ_twoProd (n : ℕ) (a b : Fin 2)
    (s r' : Fin (2 ^ n)) :
    polarTransformMatrix (n + 1) (twoProdFinEquiv n (a, s)) (twoProdFinEquiv n (b, r')) =
      arikanKernel a b * polarTransformMatrix n s r' := by
  have h := congrFun (congrFun (polarTransformMatrix_succ_submatrix_twoProdFinEquiv n) (a, s))
    (b, r')
  simpa [Matrix.submatrix_apply, Matrix.kroneckerMap_apply] using h

private lemma vecMul_appendTwoPow_polarTransformMatrix_upper (n : ℕ)
    (u₀ u₁ : Fin (2 ^ n) → ZMod 2) (r' : Fin (2 ^ n)) :
    Matrix.vecMul (appendTwoPow n u₀ u₁) (polarTransformMatrix (n + 1)) (polarUpperIndex n r') =
      Matrix.vecMul u₀ (polarTransformMatrix n) r' +
        Matrix.vecMul u₁ (polarTransformMatrix n) r' := by
  rw [Matrix.vecMul, dotProduct, sum_fin_two_pow_succ, Matrix.vecMul, dotProduct,
    Matrix.vecMul, dotProduct, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [appendTwoPow_polarUpperIndex, appendTwoPow_polarLowerIndex,
    ← twoProdFinEquiv_zero_eq n s, ← twoProdFinEquiv_one_eq n s, ← twoProdFinEquiv_zero_eq n r',
    polarTransformMatrix_succ_twoProd, polarTransformMatrix_succ_twoProd,
    arikanKernel_zero_zero, arikanKernel_one_zero]
  ring

private lemma vecMul_appendTwoPow_polarTransformMatrix_lower (n : ℕ)
    (u₀ u₁ : Fin (2 ^ n) → ZMod 2) (r' : Fin (2 ^ n)) :
    Matrix.vecMul (appendTwoPow n u₀ u₁) (polarTransformMatrix (n + 1)) (polarLowerIndex n r') =
      Matrix.vecMul u₁ (polarTransformMatrix n) r' := by
  rw [Matrix.vecMul, dotProduct, sum_fin_two_pow_succ, Matrix.vecMul, dotProduct]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [appendTwoPow_polarUpperIndex, appendTwoPow_polarLowerIndex,
    ← twoProdFinEquiv_zero_eq n s, ← twoProdFinEquiv_one_eq n s, ← twoProdFinEquiv_one_eq n r',
    polarTransformMatrix_succ_twoProd, polarTransformMatrix_succ_twoProd,
    arikanKernel_zero_one, arikanKernel_one_one]
  ring

private def splitTwoPowOutputEquiv (Z : Type*) (n : ℕ) :
    (Fin (2 ^ (n + 1)) → Z) ≃ (Fin (2 ^ n) → Z × Z) where
  toFun z r' := (z (polarUpperIndex n r'), z (polarLowerIndex n r'))
  invFun w := appendTwoPow n (fun r' ↦ (w r').1) (fun r' ↦ (w r').2)
  left_inv z := by
    ext i; dsimp
    by_cases h : i.val < 2 ^ n
    · rw [appendTwoPow_apply_lt n _ _ i h]; rfl
    · rw [appendTwoPow_apply_ge n _ _ i h]; congr 1; ext; rw [polarLowerIndex_val]; dsimp; omega
  right_inv w := by
    ext r' <;> dsimp
    · exact appendTwoPow_polarUpperIndex n _ _ r'
    · exact appendTwoPow_polarLowerIndex n _ _ r'

/-- Upper-half output equivalence between `polarizedSubchannel V (n + 1) (polarUpperIndex n r)`
and `polarizedSubchannel (polarizeMinus V) n r`. -/
def polarUpperOutputEquiv (Z : Type*) (n : ℕ) (r : Fin (2 ^ n)) :
    ((Fin (2 ^ (n + 1)) → Z) × (Fin (polarUpperIndex n r).val → ZMod 2)) ≃
      ((Fin (2 ^ n) → Z × Z) × (Fin r.val → ZMod 2)) :=
  Equiv.prodCongr (splitTwoPowOutputEquiv Z n)
    (Equiv.arrowCongr (finCongr (polarUpperIndex_val n r)) (Equiv.refl (ZMod 2)))

private def upperSuffixSplitEquiv (n : ℕ) (r : Fin (2 ^ n)) :
    ((Fin (2 ^ n - (r.val + 1)) → ZMod 2) × (Fin (2 ^ n) → ZMod 2)) ≃
      (Fin (2 ^ (n + 1) - ((polarUpperIndex n r).val + 1)) → ZMod 2) where
  toFun p j :=
    if h : j.val < 2 ^ n - (r.val + 1) then p.1 ⟨j.val, h⟩
    else p.2 ⟨j.val - (2 ^ n - (r.val + 1)), by
      have := j.isLt; have := r.isLt; have := Nat.pow_succ 2 n
      have := polarUpperIndex_val n r; omega⟩
  invFun q :=
    (fun a ↦ q ⟨a.val, by
        have := a.isLt; have := r.isLt; have := Nat.pow_succ 2 n
        have := polarUpperIndex_val n r; omega⟩,
      fun b ↦ q ⟨(2 ^ n - (r.val + 1)) + b.val, by
        have := b.isLt; have := r.isLt; have := Nat.pow_succ 2 n
        have := polarUpperIndex_val n r; omega⟩)
  left_inv p := by
    refine Prod.ext (funext fun a ↦ ?_) (funext fun b ↦ ?_)
    · simp [a.isLt]
    · simp only [show ¬ (2 ^ n - (r.val + 1)) + b.val < 2 ^ n - (r.val + 1) by omega, ↓reduceDIte]
      exact congrArg p.2 (Fin.ext (Nat.add_sub_cancel_left _ _))
  right_inv q := by
    ext j; dsimp
    split_ifs with h
    · rfl
    · refine congrArg q (Fin.ext ?_); dsimp; omega

private lemma assemblePolarInput_polarUpperIndex (n : ℕ) (r : Fin (2 ^ n))
    (uPre : Fin (polarUpperIndex n r).val → ZMod 2) (ui : ZMod 2)
    (uSuf₀ : Fin (2 ^ n - (r.val + 1)) → ZMod 2) (u₁ : Fin (2 ^ n) → ZMod 2) :
    assemblePolarInput (polarUpperIndex n r) uPre ui (upperSuffixSplitEquiv n r (uSuf₀, u₁)) =
      appendTwoPow n
        (assemblePolarInput r
          (Equiv.arrowCongr (finCongr (polarUpperIndex_val n r)) (Equiv.refl (ZMod 2)) uPre)
          ui uSuf₀)
        u₁ := by
  ext i
  by_cases h1 : i.val < r.val
  · have h1' : i.val < (polarUpperIndex n r).val := by rw [polarUpperIndex_val]; exact h1
    have h2 : i.val < 2 ^ n := by have := r.isLt; omega
    rw [assemblePolarInput_apply_lt (polarUpperIndex n r) _ _ _ i h1',
      appendTwoPow_apply_lt n _ _ i h2, assemblePolarInput_apply_lt r _ _ _ ⟨i.val, h2⟩ h1]
    rfl
  · by_cases heq : i.val = r.val
    · have heq' : i.val = (polarUpperIndex n r).val := by rw [polarUpperIndex_val]; exact heq
      have h2 : i.val < 2 ^ n := by have := r.isLt; omega
      rw [assemblePolarInput_apply_eq (polarUpperIndex n r) _ _ _ i heq',
        appendTwoPow_apply_lt n _ _ i h2, assemblePolarInput_apply_eq r _ _ _ ⟨i.val, h2⟩ heq]
    · have hgt' : (polarUpperIndex n r).val < i.val := by rw [polarUpperIndex_val]; omega
      rw [assemblePolarInput_apply_gt (polarUpperIndex n r) _ _ _ i hgt']
      by_cases h2 : i.val < 2 ^ n
      · have h3 : i.val - (r.val + 1) < 2 ^ n - (r.val + 1) := by omega
        rw [appendTwoPow_apply_lt n _ _ i h2, assemblePolarInput_apply_gt r _ _ _ ⟨i.val, h2⟩
          (show r.val < i.val by omega)]
        simp only [upperSuffixSplitEquiv, Equiv.coe_fn_mk, polarUpperIndex_val, h3, ↓reduceDIte]
      · have h3 : ¬ i.val - ((polarUpperIndex n r).val + 1) < 2 ^ n - (r.val + 1) := by
          rw [polarUpperIndex_val]; omega
        rw [appendTwoPow_apply_ge n _ _ i h2]
        simp only [upperSuffixSplitEquiv, Equiv.coe_fn_mk, h3, ↓reduceDIte]
        refine congrArg u₁ (Fin.ext ?_)
        have := polarUpperIndex_val n r; have := r.isLt; dsimp; omega

/-- **Upper-Half Inductive Step for `polarizedSubchannel`**: for every $r \in \mathrm{Fin}\,2^n$,
`polarizedSubchannel V (n + 1) (polarUpperIndex n r)` has the exact same transition probabilities
under `polarUpperOutputEquiv Z n r` as `polarizedSubchannel (polarizeMinus V) n r`. -/
theorem toReal_polarizedSubchannel_polarUpperIndex {Z : Type*}
    (V : DiscreteChannel (ZMod 2) Z) (n : ℕ) (r : Fin (2 ^ n)) (ui : ZMod 2)
    (z : Fin (2 ^ (n + 1)) → Z) (uPre : Fin (polarUpperIndex n r).val → ZMod 2) :
    (polarizedSubchannel V (n + 1) (polarUpperIndex n r) ui (z, uPre)).toReal =
      (polarizedSubchannel (polarizeMinus V) n r ui
        (polarUpperOutputEquiv Z n r (z, uPre))).toReal := by
  have hup :
      polarUpperOutputEquiv Z n r (z, uPre) =
        (splitTwoPowOutputEquiv Z n z,
          Equiv.arrowCongr (finCongr (polarUpperIndex_val n r)) (Equiv.refl (ZMod 2)) uPre) := rfl
  rw [hup, toReal_polarizedSubchannel_apply, toReal_polarizedSubchannel_apply,
    ← (upperSuffixSplitEquiv n r).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun uSuf₀ _ ↦ ?_
  simp_rw [assemblePolarInput_polarUpperIndex]
  have hpow_split :
      (1 / (2 : ℝ) ^ (2 ^ (n + 1) - 1)) =
        (1 / (2 : ℝ) ^ (2 ^ n - 1)) * (1 / (2 : ℝ) ^ (2 ^ n)) := by
    have hexp : (2 ^ n - 1) + 2 ^ n = 2 ^ (n + 1) - 1 := by
      have : 0 < 2 ^ n := by positivity
      have := Nat.pow_succ 2 n; omega
    rw [one_div, one_div, one_div, ← mul_inv, ← pow_add, hexp]
  simp_rw [hpow_split, prod_fin_two_pow_succ, vecMul_appendTwoPow_polarTransformMatrix_upper,
    vecMul_appendTwoPow_polarTransformMatrix_lower, mul_assoc]
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  congr 1
  rw [← (polarEncodeEquiv n).symm.sum_comp]
  have hre : ∀ v₁ : Fin (2 ^ n) → ZMod 2,
      Matrix.vecMul ((polarEncodeEquiv n).symm v₁) (polarTransformMatrix n) = v₁ := fun v₁ ↦ by
    rw [← polarEncodeEquiv_apply, (polarEncodeEquiv n).apply_symm_apply]
  simp_rw [hre]
  have hhalf_prod : (1 / (2 : ℝ) ^ (2 ^ n)) = ∏ _r' : Fin (2 ^ n), (1 / 2 : ℝ) := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, one_div, one_div, inv_pow]
  rw [hhalf_prod, Finset.mul_sum]
  simp_rw [← Finset.prod_mul_distrib]
  have hps := (Fintype.prod_sum fun (r' : Fin (2 ^ n)) (v : ZMod 2) ↦
    (1 / 2 : ℝ) *
      ((V (Matrix.vecMul (assemblePolarInput r
          (Equiv.arrowCongr (finCongr (polarUpperIndex_val n r)) (Equiv.refl (ZMod 2)) uPre)
          ui uSuf₀) (polarTransformMatrix n) r' + v) (z (polarUpperIndex n r'))).toReal *
        (V v (z (polarLowerIndex n r'))).toReal)).symm
  rw [hps]
  refine Finset.prod_congr rfl fun r' _ ↦ ?_
  rw [← Finset.mul_sum, ← toReal_polarizeMinus_apply]; rfl

private def lowerPrefixSplitEquiv (n : ℕ) (r : Fin (2 ^ n)) :
    (Fin (polarLowerIndex n r).val → ZMod 2) ≃
      (Fin (2 ^ n) → ZMod 2) × (Fin r.val → ZMod 2) where
  toFun uPre :=
    (fun i ↦ uPre ⟨i.val, by rw [polarLowerIndex_val]; omega⟩,
      fun j ↦ uPre ⟨2 ^ n + j.val, by rw [polarLowerIndex_val]; omega⟩)
  invFun p k :=
    if h : k.val < 2 ^ n then p.1 ⟨k.val, h⟩
    else p.2 ⟨k.val - 2 ^ n, by have := k.isLt; have := polarLowerIndex_val n r; omega⟩
  left_inv uPre := by
    ext k; dsimp
    split_ifs with h
    · rfl
    · refine congrArg uPre (Fin.ext ?_); dsimp; omega
  right_inv p := by
    refine Prod.ext (funext fun i ↦ ?_) (funext fun j ↦ ?_)
    · simp [i.isLt]
    · simp only [show ¬ 2 ^ n + j.val < 2 ^ n by omega, ↓reduceDIte]
      exact congrArg p.2 (Fin.ext (Nat.add_sub_cancel_left _ _))

/-- Lower-half output equivalence between `polarizedSubchannel V (n + 1) (polarLowerIndex n r)`
and `polarizedSubchannel (polarizePlus V) n r`. -/
def polarLowerOutputEquiv (Z : Type*) (n : ℕ) (r : Fin (2 ^ n)) :
    ((Fin (2 ^ (n + 1)) → Z) × (Fin (polarLowerIndex n r).val → ZMod 2)) ≃
      ((Fin (2 ^ n) → (Z × Z) × ZMod 2) × (Fin r.val → ZMod 2)) where
  toFun p :=
    (fun r' ↦ (splitTwoPowOutputEquiv Z n p.1 r',
      polarEncodeEquiv n (lowerPrefixSplitEquiv n r p.2).1 r'),
      (lowerPrefixSplitEquiv n r p.2).2)
  invFun q :=
    ((splitTwoPowOutputEquiv Z n).symm (fun r' ↦ (q.1 r').1),
      (lowerPrefixSplitEquiv n r).symm
        ((polarEncodeEquiv n).symm (fun r' ↦ (q.1 r').2), q.2))
  left_inv p := by
    refine Prod.ext ((splitTwoPowOutputEquiv Z n).left_inv p.1) ?_
    change (lowerPrefixSplitEquiv n r).symm
        ((polarEncodeEquiv n).symm (polarEncodeEquiv n (lowerPrefixSplitEquiv n r p.2).1),
          (lowerPrefixSplitEquiv n r p.2).2) = p.2
    rw [Equiv.symm_apply_apply (polarEncodeEquiv n), Prod.mk.eta,
      Equiv.symm_apply_apply (lowerPrefixSplitEquiv n r)]
  right_inv q := by
    refine Prod.ext (funext fun r' ↦ Prod.ext ?_ ?_) ?_
    · change (splitTwoPowOutputEquiv Z n)
          ((splitTwoPowOutputEquiv Z n).symm (fun s ↦ (q.1 s).1)) r' = (q.1 r').1
      rw [Equiv.apply_symm_apply]
    · change polarEncodeEquiv n ((lowerPrefixSplitEquiv n r) ((lowerPrefixSplitEquiv n r).symm
          ((polarEncodeEquiv n).symm (fun s ↦ (q.1 s).2), q.2))).1 r' = (q.1 r').2
      rw [Equiv.apply_symm_apply (lowerPrefixSplitEquiv n r)]
      exact congrFun ((polarEncodeEquiv n).right_inv (fun s ↦ (q.1 s).2)) r'
    · change ((lowerPrefixSplitEquiv n r) ((lowerPrefixSplitEquiv n r).symm
          ((polarEncodeEquiv n).symm (fun s ↦ (q.1 s).2), q.2))).2 = q.2
      rw [Equiv.apply_symm_apply (lowerPrefixSplitEquiv n r)]

private def lowerSuffixEquiv (n : ℕ) (r : Fin (2 ^ n)) :
    (Fin (2 ^ n - (r.val + 1)) → ZMod 2) ≃
      (Fin (2 ^ (n + 1) - ((polarLowerIndex n r).val + 1)) → ZMod 2) :=
  Equiv.arrowCongr (finCongr (by rw [polarLowerIndex_val, Nat.pow_succ]; omega))
    (Equiv.refl (ZMod 2))

private lemma assemblePolarInput_polarLowerIndex (n : ℕ) (r : Fin (2 ^ n))
    (uPre : Fin (polarLowerIndex n r).val → ZMod 2) (ui : ZMod 2)
    (uSuf₁ : Fin (2 ^ n - (r.val + 1)) → ZMod 2) :
    assemblePolarInput (polarLowerIndex n r) uPre ui (lowerSuffixEquiv n r uSuf₁) =
      appendTwoPow n (lowerPrefixSplitEquiv n r uPre).1
        (assemblePolarInput r (lowerPrefixSplitEquiv n r uPre).2 ui uSuf₁) := by
  ext i
  by_cases h1 : i.val < 2 ^ n
  · have h1' : i.val < (polarLowerIndex n r).val := by rw [polarLowerIndex_val]; omega
    rw [assemblePolarInput_apply_lt (polarLowerIndex n r) _ _ _ i h1',
      appendTwoPow_apply_lt n _ _ i h1]; rfl
  · by_cases h2 : i.val < 2 ^ n + r.val
    · have h2' : i.val < (polarLowerIndex n r).val := by rw [polarLowerIndex_val]; exact h2
      rw [assemblePolarInput_apply_lt (polarLowerIndex n r) _ _ _ i h2',
        appendTwoPow_apply_ge n _ _ i h1,
        assemblePolarInput_apply_lt r _ _ _ ⟨i.val - 2 ^ n, by omega⟩
          (show i.val - 2 ^ n < r.val by omega)]
      exact congrArg uPre (Fin.ext (by dsimp; omega))
    · by_cases h3 : i.val = 2 ^ n + r.val
      · have h3' : i.val = (polarLowerIndex n r).val := by rw [polarLowerIndex_val]; exact h3
        rw [assemblePolarInput_apply_eq (polarLowerIndex n r) _ _ _ i h3',
          appendTwoPow_apply_ge n _ _ i h1,
          assemblePolarInput_apply_eq r _ _ _ ⟨i.val - 2 ^ n, by omega⟩
            (show i.val - 2 ^ n = r.val by omega)]
      · have hgt' : (polarLowerIndex n r).val < i.val := by rw [polarLowerIndex_val]; omega
        rw [assemblePolarInput_apply_gt (polarLowerIndex n r) _ _ _ i hgt',
          appendTwoPow_apply_ge n _ _ i h1,
          assemblePolarInput_apply_gt r _ _ _ ⟨i.val - 2 ^ n, by omega⟩
            (show r.val < i.val - 2 ^ n by omega)]
        dsimp [lowerSuffixEquiv, finCongr]
        refine congrArg uSuf₁ (Fin.ext ?_)
        have := polarLowerIndex_val n r; dsimp; omega

/-- **Lower-Half Inductive Step for `polarizedSubchannel`**: for every $r \in \mathrm{Fin}\,2^n$,
`polarizedSubchannel V (n + 1) (polarLowerIndex n r)` has the exact same transition probabilities
under `polarLowerOutputEquiv Z n r` as `polarizedSubchannel (polarizePlus V) n r`. -/
theorem toReal_polarizedSubchannel_polarLowerIndex {Z : Type*}
    (V : DiscreteChannel (ZMod 2) Z) (n : ℕ) (r : Fin (2 ^ n)) (ui : ZMod 2)
    (z : Fin (2 ^ (n + 1)) → Z) (uPre : Fin (polarLowerIndex n r).val → ZMod 2) :
    (polarizedSubchannel V (n + 1) (polarLowerIndex n r) ui (z, uPre)).toReal =
      (polarizedSubchannel (polarizePlus V) n r ui
        (polarLowerOutputEquiv Z n r (z, uPre))).toReal := by
  have hlo :
      polarLowerOutputEquiv Z n r (z, uPre) =
        (fun s ↦ (splitTwoPowOutputEquiv Z n z s,
          polarEncodeEquiv n (lowerPrefixSplitEquiv n r uPre).1 s),
          (lowerPrefixSplitEquiv n r uPre).2) := rfl
  rw [hlo, toReal_polarizedSubchannel_apply, toReal_polarizedSubchannel_apply,
    ← (lowerSuffixEquiv n r).sum_comp]
  refine Finset.sum_congr rfl fun uSuf₁ _ ↦ ?_
  simp_rw [assemblePolarInput_polarLowerIndex]
  have hpow_split :
      (1 / (2 : ℝ) ^ (2 ^ (n + 1) - 1)) =
        (1 / (2 : ℝ) ^ (2 ^ n - 1)) * ∏ _r' : Fin (2 ^ n), (1 / 2 : ℝ) := by
    have hexp : (2 ^ n - 1) + 2 ^ n = 2 ^ (n + 1) - 1 := by
      have : 0 < 2 ^ n := by positivity
      have := Nat.pow_succ 2 n; omega
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, one_div, one_div, one_div, inv_pow,
      ← mul_inv, ← pow_add, hexp]
  rw [hpow_split, prod_fin_two_pow_succ, mul_assoc]
  congr 1
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun r' _ ↦ ?_
  rw [vecMul_appendTwoPow_polarTransformMatrix_upper,
    vecMul_appendTwoPow_polarTransformMatrix_lower]
  have hterm := toReal_polarizePlus_apply V
    (Matrix.vecMul (assemblePolarInput r (lowerPrefixSplitEquiv n r uPre).2 ui uSuf₁)
      (polarTransformMatrix n) r')
    (z (polarUpperIndex n r')) (z (polarLowerIndex n r'))
    (polarEncodeEquiv n (lowerPrefixSplitEquiv n r uPre).1 r')
  rw [polarEncodeEquiv_apply] at hterm
  change (1 / 2 : ℝ) *
      ((V (Matrix.vecMul (lowerPrefixSplitEquiv n r uPre).1 (polarTransformMatrix n) r' +
          Matrix.vecMul (assemblePolarInput r (lowerPrefixSplitEquiv n r uPre).2 ui uSuf₁)
            (polarTransformMatrix n) r') (z (polarUpperIndex n r'))).toReal *
        (V (Matrix.vecMul (assemblePolarInput r (lowerPrefixSplitEquiv n r uPre).2 ui uSuf₁)
            (polarTransformMatrix n) r') (z (polarLowerIndex n r'))).toReal) = _
  rw [← hterm, polarEncodeEquiv_apply]; rfl

private lemma symCapacity_congr_toReal {Z₁ Z₂ : Type*} [Fintype Z₁] [Fintype Z₂]
    (V₁ : DiscreteChannel (ZMod 2) Z₁) (V₂ : DiscreteChannel (ZMod 2) Z₂)
    (e : Z₁ ≃ Z₂) (h : ∀ u z₁, (V₁ u z₁).toReal = (V₂ u (e z₁)).toReal) :
    symCapacity V₁ = symCapacity V₂ := by
  rw [binary_symCapacity_eq_sum, binary_symCapacity_eq_sum, ← e.sum_comp]
  exact Finset.sum_congr rfl fun z₁ _ ↦ by rw [h 0 z₁, h 1 z₁]

private def polarZeroOutputEquiv (Z : Type*) :
    ((Fin (2 ^ 0) → Z) × (Fin (⟨0, by decide⟩ : Fin (2 ^ 0)).val → ZMod 2)) ≃ Z where
  toFun p := p.1 ⟨0, by decide⟩
  invFun z := (fun _ ↦ z, fun j ↦ (Fin.elim0 (j.cast rfl) : ZMod 2))
  left_inv := fun ⟨z, uPre⟩ ↦ Prod.ext
    (funext fun j ↦ by
      have hj : j = ⟨0, by decide⟩ := Fin.ext (by have := j.isLt; omega)
      rw [hj])
    (funext fun j ↦ Fin.elim0 (j.cast rfl))
  right_inv _ := rfl

private lemma toReal_polarizedSubchannel_zero_equiv {Z : Type*}
    (V : DiscreteChannel (ZMod 2) Z) (ui : ZMod 2)
    (p : (Fin (2 ^ 0) → Z) × (Fin (⟨0, by decide⟩ : Fin (2 ^ 0)).val → ZMod 2)) :
    (polarizedSubchannel V 0 ⟨0, by decide⟩ ui p).toReal =
      (V ui (polarZeroOutputEquiv Z p)).toReal := by
  rcases p with ⟨z, uPre⟩
  have _ : IsEmpty (Fin (2 ^ 0 - 1)) := ⟨fun j ↦ by have := j.isLt; simp at this⟩
  have _ : Unique (Fin (2 ^ 0 - 1) → ZMod 2) := Pi.uniqueOfIsEmpty _
  rw [toReal_polarizedSubchannel_apply,
    Fintype.sum_subsingleton _ (0 : Fin (2 ^ 0 - 1) → ZMod 2),
    show (2 : ℝ) ^ (2 ^ 0 - 1) = 1 by norm_num, one_div_one, one_mul,
    Finset.prod_eq_single ⟨0, by decide⟩]
  · rw [polarTransformMatrix_zero, Matrix.vecMul_one,
      assemblePolarInput_apply_eq ⟨0, by decide⟩ uPre ui 0 ⟨0, by decide⟩ rfl]; rfl
  · intro k _ hk; exact False.elim (hk (Fin.ext (by have := k.isLt; omega)))
  · intro hk; exact False.elim (hk (Finset.mem_univ _))

variable {Z : Type*} [Fintype Z]

/-- Upper-half inductive identity for symmetric capacity:
$I(V_{2^{n+1}}^{(0, r)}) = I((V^-)_{2^n}^{(r)})$. -/
theorem symCapacity_polarizedSubchannel_polarUpperIndex (V : DiscreteChannel (ZMod 2) Z)
    (n : ℕ) (r : Fin (2 ^ n)) :
    symCapacity (polarizedSubchannel V (n + 1) (polarUpperIndex n r)) =
      symCapacity (polarizedSubchannel (polarizeMinus V) n r) :=
  symCapacity_congr_toReal _ _ (polarUpperOutputEquiv Z n r) fun ui ⟨z, uPre⟩ ↦
    toReal_polarizedSubchannel_polarUpperIndex V n r ui z uPre

/-- Lower-half inductive identity for symmetric capacity:
$I(V_{2^{n+1}}^{(1, r)}) = I((V^+)_{2^n}^{(r)})$. -/
theorem symCapacity_polarizedSubchannel_polarLowerIndex (V : DiscreteChannel (ZMod 2) Z)
    (n : ℕ) (r : Fin (2 ^ n)) :
    symCapacity (polarizedSubchannel V (n + 1) (polarLowerIndex n r)) =
      symCapacity (polarizedSubchannel (polarizePlus V) n r) :=
  symCapacity_congr_toReal _ _ (polarLowerOutputEquiv Z n r) fun ui ⟨z, uPre⟩ ↦
    toReal_polarizedSubchannel_polarLowerIndex V n r ui z uPre

/-- Upper-half inductive identity for the Bhattacharyya coefficient:
$Z(V_{2^{n+1}}^{(0, r)}) = Z((V^-)_{2^n}^{(r)})$. -/
theorem bhattacharyyaCoeff_polarizedSubchannel_polarUpperIndex (V : DiscreteChannel (ZMod 2) Z)
    (n : ℕ) (r : Fin (2 ^ n)) :
    bhattacharyyaCoeff (polarizedSubchannel V (n + 1) (polarUpperIndex n r)) 0 1 =
      bhattacharyyaCoeff (polarizedSubchannel (polarizeMinus V) n r) 0 1 :=
  bhattacharyyaCoeff_congr _ _ (polarUpperOutputEquiv Z n r) (fun ui ⟨z, uPre⟩ ↦
    toReal_polarizedSubchannel_polarUpperIndex V n r ui z uPre) 0 1

/-- Lower-half inductive identity for the Bhattacharyya coefficient:
$Z(V_{2^{n+1}}^{(1, r)}) = Z((V^+)_{2^n}^{(r)})$. -/
theorem bhattacharyyaCoeff_polarizedSubchannel_polarLowerIndex (V : DiscreteChannel (ZMod 2) Z)
    (n : ℕ) (r : Fin (2 ^ n)) :
    bhattacharyyaCoeff (polarizedSubchannel V (n + 1) (polarLowerIndex n r)) 0 1 =
      bhattacharyyaCoeff (polarizedSubchannel (polarizePlus V) n r) 0 1 :=
  bhattacharyyaCoeff_congr _ _ (polarLowerOutputEquiv Z n r) (fun ui ⟨z, uPre⟩ ↦
    toReal_polarizedSubchannel_polarLowerIndex V n r ui z uPre) 0 1

/-- Upper-half inductive identity for `polarPotential`:
$\Psi(V_{2^{n+1}}^{(0, r)}) = \Psi((V^-)_{2^n}^{(r)})$. -/
theorem polarPotential_polarizedSubchannel_polarUpperIndex (V : DiscreteChannel (ZMod 2) Z)
    (n : ℕ) (r : Fin (2 ^ n)) :
    polarPotential (polarizedSubchannel V (n + 1) (polarUpperIndex n r)) =
      polarPotential (polarizedSubchannel (polarizeMinus V) n r) :=
  polarPotential_congr _ _ (polarUpperOutputEquiv Z n r) fun ui ⟨z, uPre⟩ ↦
    toReal_polarizedSubchannel_polarUpperIndex V n r ui z uPre

/-- Lower-half inductive identity for `polarPotential`:
$\Psi(V_{2^{n+1}}^{(1, r)}) = \Psi((V^+)_{2^n}^{(r)})$. -/
theorem polarPotential_polarizedSubchannel_polarLowerIndex (V : DiscreteChannel (ZMod 2) Z)
    (n : ℕ) (r : Fin (2 ^ n)) :
    polarPotential (polarizedSubchannel V (n + 1) (polarLowerIndex n r)) =
      polarPotential (polarizedSubchannel (polarizePlus V) n r) :=
  polarPotential_congr _ _ (polarLowerOutputEquiv Z n r) fun ui ⟨z, uPre⟩ ↦
    toReal_polarizedSubchannel_polarLowerIndex V n r ui z uPre

/-- At block-length $N = 2^0 = 1$, `polarizedSubchannel V 0 i` has the same symmetric capacity
as $V$. -/
theorem symCapacity_polarizedSubchannel_zero (V : DiscreteChannel (ZMod 2) Z)
    (i : Fin (2 ^ 0)) : symCapacity (polarizedSubchannel V 0 i) = symCapacity V := by
  have hi : i = ⟨0, by decide⟩ := Fin.ext (by have := i.isLt; omega)
  subst hi
  exact symCapacity_congr_toReal _ _ (polarZeroOutputEquiv Z)
    (toReal_polarizedSubchannel_zero_equiv V)

/-- At block-length $N = 2^0 = 1$, `polarizedSubchannel V 0 i` has the same Bhattacharyya
coefficient as $V$. -/
theorem bhattacharyyaCoeff_polarizedSubchannel_zero (V : DiscreteChannel (ZMod 2) Z)
    (i : Fin (2 ^ 0)) :
    bhattacharyyaCoeff (polarizedSubchannel V 0 i) 0 1 = bhattacharyyaCoeff V 0 1 := by
  have hi : i = ⟨0, by decide⟩ := Fin.ext (by have := i.isLt; omega)
  subst hi
  exact bhattacharyyaCoeff_congr _ _ (polarZeroOutputEquiv Z)
    (toReal_polarizedSubchannel_zero_equiv V) 0 1

/-- At block-length $N = 2^0 = 1$, `polarizedSubchannel V 0 i` has the same polarization potential
as $V$. -/
theorem polarPotential_polarizedSubchannel_zero (V : DiscreteChannel (ZMod 2) Z)
    (i : Fin (2 ^ 0)) : polarPotential (polarizedSubchannel V 0 i) = polarPotential V := by
  have hi : i = ⟨0, by decide⟩ := Fin.ext (by have := i.isLt; omega)
  subst hi
  exact polarPotential_congr _ _ (polarZeroOutputEquiv Z)
    (toReal_polarizedSubchannel_zero_equiv V)

end RecursiveTreeDecomposition

/-! ### Arıkan's channel polarization theorem -/

section CapacityPolarization

/-- **$n$-Step Geometric Contraction of the Average Polarization Potential**: for every
binary-input discrete memoryless channel $V$ and polarization depth $n \in \mathbb{N}$,
$\frac{1}{2^n} \sum_{i \in \mathrm{Fin}\,2^n} \Psi(V_{2^n}^{(i)}) \le
\bigl(\frac{1999}{2000}\bigr)^n \Psi(V)$. -/
theorem mean_polarPotential_polarizedSubchannel_le :
    ∀ (n : ℕ) {Z : Type*} [Fintype Z] (V : DiscreteChannel (ZMod 2) Z),
      (1 / (2 : ℝ) ^ n) * (∑ i : Fin (2 ^ n), polarPotential (polarizedSubchannel V n i)) ≤
        (1999 / 2000 : ℝ) ^ n * polarPotential V
  | 0, Z, _, V => by
    rw [show (2 : ℝ) ^ 0 = 1 by norm_num, one_div_one, one_mul,
      show (1999 / 2000 : ℝ) ^ 0 = 1 by norm_num, one_mul,
      Finset.sum_eq_single ⟨0, by decide⟩]
    · exact (polarPotential_polarizedSubchannel_zero V ⟨0, by decide⟩).le
    · intro i _ hi; exact False.elim (hi (Fin.ext (by have := i.isLt; omega)))
    · intro h; exact False.elim (h (Finset.mem_univ _))
  | n + 1, Z, _, V => by
    rw [sum_fin_two_pow_succ, Finset.sum_add_distrib]
    simp_rw [polarPotential_polarizedSubchannel_polarUpperIndex,
      polarPotential_polarizedSubchannel_polarLowerIndex]
    have hpow : (1 / (2 : ℝ) ^ (n + 1)) = (1 / 2 : ℝ) * (1 / (2 : ℝ) ^ n) := by
      rw [pow_succ', one_div, one_div, one_div, mul_inv]
    rw [hpow, mul_assoc, mul_add]
    have ihM := mean_polarPotential_polarizedSubchannel_le n (polarizeMinus V)
    have ihP := mean_polarPotential_polarizedSubchannel_le n (polarizePlus V)
    have h1 := polarPotential_one_step_contraction V
    calc
      (1 / 2 : ℝ) *
          ((1 / (2 : ℝ) ^ n) *
              (∑ r : Fin (2 ^ n), polarPotential (polarizedSubchannel (polarizeMinus V) n r)) +
            (1 / (2 : ℝ) ^ n) *
              (∑ r : Fin (2 ^ n), polarPotential (polarizedSubchannel (polarizePlus V) n r))) ≤
          (1999 / 2000 : ℝ) ^ n *
            ((polarPotential (polarizeMinus V) + polarPotential (polarizePlus V)) / 2) := by
        linarith
      _ ≤ (1999 / 2000 : ℝ) ^ n * ((1999 / 2000 : ℝ) * polarPotential V) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (1999 / 2000 : ℝ) ^ (n + 1) * polarPotential V := by rw [pow_succ]; ring

variable {Z : Type*} [Fintype Z]

private lemma card_filter_symCapacity_Icc_div_le (V : DiscreteChannel (ZMod 2) Z) (n : ℕ)
    {a b : ℝ} (ha : 0 < a) (hb : b < 1) :
    ((Finset.univ.filter fun i : Fin (2 ^ n) ↦
        a ≤ symCapacity (polarizedSubchannel V n i) ∧
          symCapacity (polarizedSubchannel V n i) ≤ b).card : ℝ) / (2 : ℝ) ^ n ≤
      (2 / (a * (1 - b) * Real.log 2)) * (1999 / 2000 : ℝ) ^ n * polarPotential V := by
  let S := Finset.univ.filter fun i : Fin (2 ^ n) ↦
    a ≤ symCapacity (polarizedSubchannel V n i) ∧ symCapacity (polarizedSubchannel V n i) ≤ b
  have hab_pos : 0 < a * (1 - b) := mul_pos ha (sub_pos.mpr hb)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hmarkov :
      (S.card : ℝ) * (a * (1 - b)) ≤
        (2 / Real.log 2) * ∑ i : Fin (2 ^ n), polarPotential (polarizedSubchannel V n i) := by
    calc
      (S.card : ℝ) * (a * (1 - b)) = ∑ _i ∈ S, a * (1 - b) := by
        rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ i ∈ S, symCapacity (polarizedSubchannel V n i) *
            (1 - symCapacity (polarizedSubchannel V n i)) := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        rcases (Finset.mem_filter.mp hi).2 with ⟨h1, h2⟩
        exact mul_le_mul h1 (sub_le_sub_left h2 1) (sub_nonneg.mpr hb.le) (symCapacity_nonneg _)
      _ ≤ ∑ i : Fin (2 ^ n), symCapacity (polarizedSubchannel V n i) *
            (1 - symCapacity (polarizedSubchannel V n i)) :=
        Finset.sum_le_univ_sum_of_nonneg fun _ ↦
          mul_nonneg (symCapacity_nonneg _) (sub_nonneg.mpr (symCapacity_le_one _))
      _ ≤ (2 / Real.log 2) * ∑ i : Fin (2 ^ n), polarPotential (polarizedSubchannel V n i) := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun i _ ↦ symCapacity_mul_one_sub_le_polarPotential _
  have hmean := mean_polarPotential_polarizedSubchannel_le n V
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  rw [div_le_iff₀ hpow_pos]
  have hmul : (S.card : ℝ) * (a * (1 - b)) ≤
      (2 / Real.log 2) * ((1999 / 2000 : ℝ) ^ n * polarPotential V * (2 : ℝ) ^ n) := by
    refine hmarkov.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have h' := mul_le_mul_of_nonneg_right hmean hpow_pos.le
    have hcancel : (1 / (2 : ℝ) ^ n) *
        (∑ i : Fin (2 ^ n), polarPotential (polarizedSubchannel V n i)) * (2 : ℝ) ^ n =
        ∑ i : Fin (2 ^ n), polarPotential (polarizedSubchannel V n i) := by
      field_simp [hpow_pos.ne']
    linarith
  have hdiv := (le_div_iff₀ hab_pos).mpr hmul
  refine hdiv.trans_eq ?_
  field_simp [hab_pos.ne', hlog2.ne']

private lemma tendsto_card_filter_symCapacity_Icc_zero (V : DiscreteChannel (ZMod 2) Z)
    {a b : ℝ} (ha : 0 < a) (hb : b < 1) :
    Tendsto
      (fun n : ℕ ↦
        ((Finset.univ.filter fun i : Fin (2 ^ n) ↦
          a ≤ symCapacity (polarizedSubchannel V n i) ∧
            symCapacity (polarizedSubchannel V n i) ≤ b).card : ℝ) / (2 : ℝ) ^ n)
      atTop (𝓝 0) := by
  refine squeeze_zero (fun n ↦ by positivity)
    (fun n ↦ card_filter_symCapacity_Icc_div_le V n ha hb) ?_
  have hlim : Tendsto (fun n : ℕ ↦ (1999 / 2000 : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  simpa using (hlim.const_mul (2 / (a * (1 - b) * Real.log 2))).mul_const (polarPotential V)

/-- For any $\delta > 0$, the fraction of unpolarized indices
$|\{i \in \mathrm{Fin}\,2^n \mid \delta \le I(V_{2^n}^{(i)}) \le 1 - \delta\}| / 2^n$
converges to $0$ as $n \to \infty$. -/
theorem tendsto_unpolarizedIndices_fraction (V : DiscreteChannel (ZMod 2) Z)
    {δ : ℝ} (hδ0 : 0 < δ) :
    Tendsto (fun n : ℕ ↦ ((unpolarizedIndices V n δ).card : ℝ) / (2 : ℝ) ^ n)
      atTop (𝓝 0) := by
  have heq : ∀ n : ℕ, unpolarizedIndices V n δ =
      Finset.univ.filter fun i : Fin (2 ^ n) ↦
        δ ≤ symCapacity (polarizedSubchannel V n i) ∧
          symCapacity (polarizedSubchannel V n i) ≤ 1 - δ := fun n ↦ by
    ext i; simp [mem_unpolarizedIndices_iff]
  simp_rw [heq]
  exact tendsto_card_filter_symCapacity_Icc_zero V hδ0 (sub_lt_self 1 hδ0)

/-- **Arıkan's Channel Polarization Theorem — Good Subchannel Fraction**:
for any binary-input discrete memoryless channel $V$ and any $\delta \in (0, 1)$, the fraction of
good polarized subchannels $\{i \in \mathrm{Fin}\,2^n \mid 1 - \delta < I(V_{2^n}^{(i)})\}$
converges to the symmetric capacity $I(V)$ as $n \to \infty$:
$\lim_{n \to \infty} \frac{|\{i \mid 1 - \delta < I(V_{2^n}^{(i)})\}|}{2^n} = I(V)$. -/
theorem tendsto_goodPolarIndices_fraction (V : DiscreteChannel (ZMod 2) Z)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    Tendsto (fun n : ℕ ↦ ((goodPolarIndices V n δ).card : ℝ) / (2 : ℝ) ^ n)
      atTop (𝓝 (symCapacity V)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let η : ℝ := min (min δ (1 - δ)) (ε / 2)
  have hη_pos : 0 < η := lt_min (lt_min hδ0 (sub_pos.mpr hδ1)) (half_pos hε)
  have hη_le_δ : η ≤ δ := (min_le_left _ _).trans (min_le_left _ _)
  have hη_le_1sub : η ≤ 1 - δ := (min_le_left _ _).trans (min_le_right _ _)
  have hη_le_ε : η ≤ ε / 2 := min_le_right _ _
  have hlim := tendsto_unpolarizedIndices_fraction V hη_pos
  rw [Metric.tendsto_atTop] at hlim
  rcases hlim (ε / 2) (half_pos hε) with ⟨N₀, hN₀⟩
  refine ⟨N₀, fun n hn ↦ ?_⟩
  let S := goodPolarIndices V n δ
  let Gη := goodPolarIndices V n η
  let Uη := unpolarizedIndices V n η
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hU_small : (Uη.card : ℝ) / (2 : ℝ) ^ n < ε / 2 := by
    have h := hN₀ n hn
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h
  have hG_sub_S : Gη ⊆ S := fun i hi ↦ by
    rw [mem_goodPolarIndices_iff] at hi ⊢; linarith
  have hS_sub : S ⊆ Gη ∪ Uη := fun i hi ↦ by
    by_cases hiG : i ∈ Gη
    · exact Finset.mem_union_left _ hiG
    · refine Finset.mem_union_right _ ?_
      rw [mem_goodPolarIndices_iff] at hi hiG
      rw [mem_unpolarizedIndices_iff]
      exact ⟨by linarith, le_of_not_gt hiG⟩
  have hS_le : (S.card : ℝ) ≤ (Gη.card : ℝ) + (Uη.card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hS_sub).trans (Finset.card_union_le Gη Uη)
  have hG_le_S : (Gη.card : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast Finset.card_le_card hG_sub_S
  have hG_upper : (Gη.card : ℝ) / (2 : ℝ) ^ n - symCapacity V ≤ η := by
    have hsum : (Gη.card : ℝ) * (1 - η) ≤ (2 : ℝ) ^ n * symCapacity V := by
      calc
        (Gη.card : ℝ) * (1 - η) = ∑ _i ∈ Gη, (1 - η) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ i ∈ Gη, symCapacity (polarizedSubchannel V n i) :=
          Finset.sum_le_sum fun i hi ↦ (mem_goodPolarIndices_iff.mp hi).le
        _ ≤ ∑ i : Fin (2 ^ n), symCapacity (polarizedSubchannel V n i) :=
          Finset.sum_le_univ_sum_of_nonneg fun _ ↦ symCapacity_nonneg _
        _ = (2 : ℝ) ^ n * symCapacity V := sum_polarizedSubchannel_symCapacity_eq V n
    have hdiv : ((Gη.card : ℝ) / (2 : ℝ) ^ n) * (1 - η) ≤ symCapacity V := by
      have h := div_le_div_of_nonneg_right hsum hpow_pos.le
      rw [mul_div_cancel_left₀ _ hpow_pos.ne'] at h
      linarith [show ((Gη.card : ℝ) / (2 : ℝ) ^ n) * (1 - η) =
        ((Gη.card : ℝ) * (1 - η)) / (2 : ℝ) ^ n by ring]
    have hG_le_one : (Gη.card : ℝ) / (2 : ℝ) ^ n ≤ 1 := by
      rw [div_le_one hpow_pos]
      exact_mod_cast (Finset.card_le_univ Gη).trans_eq (Fintype.card_fin (2 ^ n))
    nlinarith
  have hG_lower :
      symCapacity V - ((Gη.card : ℝ) / (2 : ℝ) ^ n + (Uη.card : ℝ) / (2 : ℝ) ^ n) ≤ η := by
    have hpart :
        (∑ i : Fin (2 ^ n), symCapacity (polarizedSubchannel V n i)) ≤
          (Gη.card : ℝ) + (Uη.card : ℝ) + (2 : ℝ) ^ n * η := by
      have hpt : ∀ i : Fin (2 ^ n),
          symCapacity (polarizedSubchannel V n i) ≤
            (if i ∈ Gη then 1 else 0) + (if i ∈ Uη then 1 else 0) + η := fun i ↦ by
        by_cases hiG : i ∈ Gη
        · simp only [hiG, ↓reduceIte]
          have : (0 : ℝ) ≤ if i ∈ Uη then 1 else 0 := by split_ifs <;> norm_num
          linarith [symCapacity_le_one (polarizedSubchannel V n i)]
        · by_cases hiU : i ∈ Uη
          · simp only [hiG, hiU, ↓reduceIte, zero_add]
            linarith [symCapacity_le_one (polarizedSubchannel V n i)]
          · simp only [hiG, hiU, ↓reduceIte, add_zero]
            rw [mem_goodPolarIndices_iff, not_lt] at hiG
            rw [mem_unpolarizedIndices_iff, not_and_or, not_le, not_le] at hiU
            rcases hiU with hlt | hgt
            · linarith
            · exact absurd hiG (not_le.mpr hgt)
      refine (Finset.sum_le_sum fun i _ ↦ hpt i).trans_eq ?_
      simp only [Finset.sum_add_distrib, Finset.sum_boole, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
      simp
    rw [← mean_polarizedSubchannel_symCapacity_eq V n]
    have hdiv := div_le_div_of_nonneg_right hpart hpow_pos.le
    have hRHS : ((Gη.card : ℝ) + (Uη.card : ℝ) + (2 : ℝ) ^ n * η) / (2 : ℝ) ^ n =
        (Gη.card : ℝ) / (2 : ℝ) ^ n + (Uη.card : ℝ) / (2 : ℝ) ^ n + η := by
      field_simp [hpow_pos.ne']
    linarith [show (∑ i : Fin (2 ^ n), symCapacity (polarizedSubchannel V n i)) / (2 : ℝ) ^ n =
      (1 / (2 : ℝ) ^ n) * ∑ i : Fin (2 ^ n), symCapacity (polarizedSubchannel V n i) by ring]
  have hS_div_le : (S.card : ℝ) / (2 : ℝ) ^ n ≤
      (Gη.card : ℝ) / (2 : ℝ) ^ n + (Uη.card : ℝ) / (2 : ℝ) ^ n := by
    rw [← add_div]; exact div_le_div_of_nonneg_right hS_le hpow_pos.le
  have hG_div_le : (Gη.card : ℝ) / (2 : ℝ) ^ n ≤ (S.card : ℝ) / (2 : ℝ) ^ n :=
    div_le_div_of_nonneg_right hG_le_S hpow_pos.le
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- **Arıkan's Channel Polarization Theorem — Bad Subchannel Fraction**:
for any binary-input discrete memoryless channel $V$ and any $\delta \in (0, 1)$, the fraction of
bad polarized subchannels $\{i \in \mathrm{Fin}\,2^n \mid I(V_{2^n}^{(i)}) < \delta\}$ converges
to $1 - I(V)$ as $n \to \infty$:
$\lim_{n \to \infty} \frac{|\{i \mid I(V_{2^n}^{(i)}) < \delta\}|}{2^n} = 1 - I(V)$. -/
theorem tendsto_badPolarIndices_fraction (V : DiscreteChannel (ZMod 2) Z)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    Tendsto (fun n : ℕ ↦ ((badPolarIndices V n δ).card : ℝ) / (2 : ℝ) ^ n)
      atTop (𝓝 (1 - symCapacity V)) := by
  have hgood := tendsto_goodPolarIndices_fraction V (sub_pos.mpr hδ1) (sub_lt_self 1 hδ0)
  have hunpol := tendsto_card_filter_symCapacity_Icc_zero V hδ0 hδ1
  have hcompl : ∀ n : ℕ,
      ((badPolarIndices V n δ).card : ℝ) / (2 : ℝ) ^ n =
        1 - ((goodPolarIndices V n (1 - δ)).card : ℝ) / (2 : ℝ) ^ n -
          ((Finset.univ.filter fun i : Fin (2 ^ n) ↦
            δ ≤ symCapacity (polarizedSubchannel V n i) ∧
              symCapacity (polarizedSubchannel V n i) ≤ δ).card : ℝ) / (2 : ℝ) ^ n := fun n ↦ by
    let B := badPolarIndices V n δ
    let G := goodPolarIndices V n (1 - δ)
    let E := Finset.univ.filter fun i : Fin (2 ^ n) ↦
      δ ≤ symCapacity (polarizedSubchannel V n i) ∧
        symCapacity (polarizedSubchannel V n i) ≤ δ
    have hdisj1 : Disjoint B G := Finset.disjoint_left.mpr fun i hiB hiG ↦ by
      linarith [mem_badPolarIndices_iff.mp hiB, mem_goodPolarIndices_iff.mp hiG]
    have hdisj2 : Disjoint (B ∪ G) E := Finset.disjoint_left.mpr fun i hiBG hiE ↦ by
      rcases (Finset.mem_filter.mp hiE).2 with ⟨hE1, hE2⟩
      rcases Finset.mem_union.mp hiBG with hiB | hiG
      · linarith [mem_badPolarIndices_iff.mp hiB]
      · linarith [mem_goodPolarIndices_iff.mp hiG]
    have hunion : (B ∪ G) ∪ E = Finset.univ := by
      ext i
      simp only [Finset.mem_union, Finset.mem_univ, iff_true, B, G, E,
        mem_badPolarIndices_iff, mem_goodPolarIndices_iff, Finset.mem_filter, true_and]
      rcases lt_trichotomy (symCapacity (polarizedSubchannel V n i)) δ with hlt | heq | hgt
      · exact Or.inl (Or.inl hlt)
      · exact Or.inr ⟨heq.ge, heq.le⟩
      · exact Or.inl (Or.inr (by linarith))
    have hcard : (B.card : ℝ) + (G.card : ℝ) + (E.card : ℝ) = (2 : ℝ) ^ n := by
      have hc := congrArg Finset.card hunion
      rw [Finset.card_union_of_disjoint hdisj2, Finset.card_union_of_disjoint hdisj1,
        Finset.card_univ, Fintype.card_fin] at hc
      exact_mod_cast hc
    have h1pow : (1 : ℝ) = ((B.card : ℝ) + (G.card : ℝ) + (E.card : ℝ)) / (2 : ℝ) ^ n := by
      rw [hcard, div_self (by positivity)]
    nth_rw 1 [h1pow]; ring
  simp_rw [hcompl]
  simpa using (tendsto_const_nhds.sub hgood).sub hunpol

end CapacityPolarization

/-! ### Fast Bhattacharyya polarization theorem ($Z < 4^{-n}$) -/

section FastBhattacharyyaPolarization

private def hitsBhattacharyyaTree :
    ∀ (m : ℕ) {Z : Type*} [Fintype Z], DiscreteChannel (ZMod 2) Z →
      Fin (2 ^ m) → ℝ → Prop
  | 0, _, _, U, _, lam => lam ≤ bhattacharyyaCoeff U 0 1
  | m + 1, _, _, U, i, lam =>
      lam ≤ bhattacharyyaCoeff U 0 1 ∨
        if h : i.val < 2 ^ m then
          hitsBhattacharyyaTree m (polarizeMinus U) ⟨i.val, h⟩ lam
        else
          hitsBhattacharyyaTree m (polarizePlus U)
            ⟨i.val - 2 ^ m, by have := i.isLt; have := Nat.pow_succ 2 m; omega⟩ lam

private lemma bhattacharyyaCoeff_lt_of_not_hitsBhattacharyyaTree {m : ℕ} {Z : Type*} [Fintype Z]
    {U : DiscreteChannel (ZMod 2) Z} {i : Fin (2 ^ m)} {lam : ℝ}
    (h : ¬ hitsBhattacharyyaTree m U i lam) : bhattacharyyaCoeff U 0 1 < lam := by
  cases m with
  | zero => exact lt_of_not_ge h
  | succ m => rw [hitsBhattacharyyaTree, not_or] at h; exact lt_of_not_ge h.1

private lemma hitsBhattacharyyaTree_polarUpperIndex {m : ℕ} {Z : Type*} [Fintype Z]
    (U : DiscreteChannel (ZMod 2) Z) (r : Fin (2 ^ m)) (lam : ℝ) :
    hitsBhattacharyyaTree (m + 1) U (polarUpperIndex m r) lam ↔
      lam ≤ bhattacharyyaCoeff U 0 1 ∨ hitsBhattacharyyaTree m (polarizeMinus U) r lam := by
  rw [hitsBhattacharyyaTree]; simp

private lemma hitsBhattacharyyaTree_polarLowerIndex {m : ℕ} {Z : Type*} [Fintype Z]
    (U : DiscreteChannel (ZMod 2) Z) (r : Fin (2 ^ m)) (lam : ℝ) :
    hitsBhattacharyyaTree (m + 1) U (polarLowerIndex m r) lam ↔
      lam ≤ bhattacharyyaCoeff U 0 1 ∨ hitsBhattacharyyaTree m (polarizePlus U) r lam := by
  rw [hitsBhattacharyyaTree]
  simp only [polarLowerIndex_val, show ¬ 2 ^ m + r.val < 2 ^ m by omega, ↓reduceDIte]
  have hsub : (⟨2 ^ m + r.val - 2 ^ m, by have := r.isLt; omega⟩ : Fin (2 ^ m)) = r :=
    Fin.ext (Nat.add_sub_cancel_left _ _)
  rw [hsub]

private lemma doob_bhattacharyyaTree :
    ∀ (m : ℕ) {Z : Type*} [Fintype Z] (U : DiscreteChannel (ZMod 2) Z) {lam : ℝ},
      0 ≤ lam →
      lam * (∑ i : Fin (2 ^ m),
          by classical exact if hitsBhattacharyyaTree m U i lam then (1 : ℝ) else 0) ≤
        (2 : ℝ) ^ m * bhattacharyyaCoeff U 0 1
  | 0, Z, _, U, lam, hlam => by
    classical
    rw [Finset.sum_eq_single ⟨0, by decide⟩, show (2 : ℝ) ^ 0 = 1 by norm_num, one_mul]
    · split_ifs with h
      · rw [hitsBhattacharyyaTree] at h; linarith
      · rw [mul_zero]; exact bhattacharyyaCoeff_nonneg U 0 1
    · intro i _ hi; exact False.elim (hi (Fin.ext (by have := i.isLt; omega)))
    · intro h; exact False.elim (h (Finset.mem_univ _))
  | m + 1, Z, _, U, lam, hlam => by
    classical
    by_cases htop : lam ≤ bhattacharyyaCoeff U 0 1
    · have hle :
          (∑ i : Fin (2 ^ (m + 1)),
              if hitsBhattacharyyaTree (m + 1) U i lam then (1 : ℝ) else 0) ≤
            (2 : ℝ) ^ (m + 1) := by
        calc
          _ ≤ ∑ _i : Fin (2 ^ (m + 1)), (1 : ℝ) :=
            Finset.sum_le_sum fun _ _ ↦ by split_ifs <;> norm_num
          _ = (2 : ℝ) ^ (m + 1) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
              Nat.cast_pow, Nat.cast_ofNat]
      calc
        lam * _ ≤ lam * (2 : ℝ) ^ (m + 1) := mul_le_mul_of_nonneg_left hle hlam
        _ ≤ bhattacharyyaCoeff U 0 1 * (2 : ℝ) ^ (m + 1) :=
          mul_le_mul_of_nonneg_right htop (by positivity)
        _ = (2 : ℝ) ^ (m + 1) * bhattacharyyaCoeff U 0 1 := mul_comm _ _
    · rw [sum_fin_two_pow_succ, Finset.sum_add_distrib, mul_add]
      have hup : ∀ r : Fin (2 ^ m),
          (if hitsBhattacharyyaTree (m + 1) U (polarUpperIndex m r) lam then (1 : ℝ) else 0) =
            if hitsBhattacharyyaTree m (polarizeMinus U) r lam then (1 : ℝ) else 0 := fun r ↦ by
        simp [hitsBhattacharyyaTree_polarUpperIndex, htop]
      have hlo : ∀ r : Fin (2 ^ m),
          (if hitsBhattacharyyaTree (m + 1) U (polarLowerIndex m r) lam then (1 : ℝ) else 0) =
            if hitsBhattacharyyaTree m (polarizePlus U) r lam then (1 : ℝ) else 0 := fun r ↦ by
        simp [hitsBhattacharyyaTree_polarLowerIndex, htop]
      simp_rw [hup, hlo]
      have ihM := doob_bhattacharyyaTree m (polarizeMinus U) hlam
      have ihP := doob_bhattacharyyaTree m (polarizePlus U) hlam
      calc
        _ ≤ (2 : ℝ) ^ m * bhattacharyyaCoeff (polarizeMinus U) 0 1 +
              (2 : ℝ) ^ m * bhattacharyyaCoeff (polarizePlus U) 0 1 := add_le_add ihM ihP
        _ = (2 : ℝ) ^ (m + 1) *
            ((bhattacharyyaCoeff (polarizeMinus U) 0 1 +
              bhattacharyyaCoeff (polarizePlus U) 0 1) / 2) := by rw [pow_succ]; ring
        _ ≤ (2 : ℝ) ^ (m + 1) * bhattacharyyaCoeff U 0 1 :=
          mul_le_mul_of_nonneg_left (bhattacharyyaCoeff_one_step_mean_le U) (by positivity)

private lemma popcount_le_of_lt_two_pow {m k : ℕ} (hk : k < 2 ^ m) : k.popcount ≤ m := by
  have h := Nat.popcount_two_pow_sub_one_sub hk; omega

private lemma popcount_polarLowerIndex (m : ℕ) (r : Fin (2 ^ m)) :
    (polarLowerIndex m r).val.popcount = r.val.popcount + 1 := by
  rw [polarLowerIndex_val]
  have hland : 2 ^ m &&& r.val = 0 := by
    apply Nat.eq_of_testBit_eq; intro k
    rw [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit]
    by_cases hk : m = k
    · subst hk; simp [Nat.testBit_eq_false_of_lt r.isLt]
    · simp [hk]
  rw [Nat.popcount_add_eq_iff_land_eq_zero.mpr hland, Nat.popcount_two_pow, add_comm]

private lemma bhattacharyyaCoeff_le_of_not_hitsBhattacharyyaTree :
    ∀ (m : ℕ) {Z : Type*} [Fintype Z] (U : DiscreteChannel (ZMod 2) Z) (i : Fin (2 ^ m))
      {c : ℝ}, 4 ≤ c →
      bhattacharyyaCoeff U 0 1 ≤ (2 : ℝ) ^ (-c) →
      ¬ hitsBhattacharyyaTree m U i (1 / 16 : ℝ) →
      bhattacharyyaCoeff (polarizedSubchannel U m i) 0 1 ≤
        (2 : ℝ) ^ (-(c * (2 : ℝ) ^ i.val.popcount * (3 / 4 : ℝ) ^ (m - i.val.popcount)))
  | 0, Z, _, U, i, c, _hc, hZ, _hnot => by
    have hi : i.val = 0 := by have := i.isLt; omega
    rw [bhattacharyyaCoeff_polarizedSubchannel_zero, hi, Nat.popcount_zero, Nat.sub_zero,
      pow_zero, pow_zero, mul_one, mul_one]
    exact hZ
  | m + 1, Z, _, U, i, c, hc, hZ, hnot => by
    by_cases hlt : i.val < 2 ^ m
    · let r : Fin (2 ^ m) := ⟨i.val, hlt⟩
      have hi : i = polarUpperIndex m r := Fin.ext rfl
      rw [hi] at hnot ⊢
      rw [bhattacharyyaCoeff_polarizedSubchannel_polarUpperIndex]
      rw [hitsBhattacharyyaTree_polarUpperIndex, not_or] at hnot
      have hZM_le_4 : bhattacharyyaCoeff (polarizeMinus U) 0 1 ≤ (2 : ℝ) ^ (-(4 : ℝ)) := by
        rw [show (2 : ℝ) ^ (-(4 : ℝ)) = (1 / 16 : ℝ) by norm_num]
        exact (bhattacharyyaCoeff_lt_of_not_hitsBhattacharyyaTree hnot.2).le
      have hZM_le_34 : bhattacharyyaCoeff (polarizeMinus U) 0 1 ≤ (2 : ℝ) ^ (-((3 / 4 : ℝ) * c)) :=
        calc
          bhattacharyyaCoeff (polarizeMinus U) 0 1 ≤ 2 * bhattacharyyaCoeff U 0 1 :=
            bhattacharyyaCoeff_polarizeMinus_le_two_mul U
          _ ≤ (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ (-c) := by
            rw [Real.rpow_one]; exact mul_le_mul_of_nonneg_left hZ (by norm_num)
          _ = (2 : ℝ) ^ ((1 : ℝ) + (-c)) := by rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
          _ ≤ (2 : ℝ) ^ (-((3 / 4 : ℝ) * c)) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      let c' : ℝ := max 4 ((3 / 4 : ℝ) * c)
      have hZM_le : bhattacharyyaCoeff (polarizeMinus U) 0 1 ≤ (2 : ℝ) ^ (-c') := by
        dsimp [c']
        rcases le_total 4 ((3 / 4 : ℝ) * c) with h | h
        · rw [max_eq_right h]; exact hZM_le_34
        · rw [max_eq_left h]; exact hZM_le_4
      have ih := bhattacharyyaCoeff_le_of_not_hitsBhattacharyyaTree m (polarizeMinus U) r
        (le_max_left _ _) hZM_le hnot.2
      refine ih.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
      have hp_le : r.val.popcount ≤ m := popcount_le_of_lt_two_pow r.isLt
      rw [show m + 1 - (polarUpperIndex m r).val.popcount = (m - r.val.popcount) + 1 by
        rw [polarUpperIndex_val]; omega, polarUpperIndex_val, pow_succ]
      have h34_le : (3 / 4 : ℝ) * c ≤ c' := le_max_right _ _
      have hpos : 0 ≤ (2 : ℝ) ^ r.val.popcount * (3 / 4 : ℝ) ^ (m - r.val.popcount) := by
        positivity
      nlinarith
    · let r : Fin (2 ^ m) := ⟨i.val - 2 ^ m, by have := i.isLt; have := Nat.pow_succ 2 m; omega⟩
      have hi : i = polarLowerIndex m r := Fin.ext (by rw [polarLowerIndex_val]; dsimp [r]; omega)
      rw [hi] at hnot ⊢
      rw [bhattacharyyaCoeff_polarizedSubchannel_polarLowerIndex]
      rw [hitsBhattacharyyaTree_polarLowerIndex, not_or] at hnot
      have hZP_le : bhattacharyyaCoeff (polarizePlus U) 0 1 ≤ (2 : ℝ) ^ (-(2 * c)) := by
        rw [bhattacharyyaCoeff_polarizePlus_eq_sq]
        calc
          bhattacharyyaCoeff U 0 1 ^ 2 ≤ ((2 : ℝ) ^ (-c)) ^ 2 :=
            pow_le_pow_left₀ (bhattacharyyaCoeff_nonneg U 0 1) hZ 2
          _ = (2 : ℝ) ^ (-c * (2 : ℝ)) := by
            rw [← Real.rpow_natCast ((2 : ℝ) ^ (-c)) 2, ← Real.rpow_mul (by norm_num)]; norm_num
          _ = (2 : ℝ) ^ (-(2 * c)) := by ring_nf
      have ih := bhattacharyyaCoeff_le_of_not_hitsBhattacharyyaTree m (polarizePlus U) r
        (by linarith) hZP_le hnot.2
      refine ih.trans_eq ?_
      congr 1
      rw [popcount_polarLowerIndex, show m + 1 - (r.val.popcount + 1) = m - r.val.popcount by omega,
        pow_succ]
      ring

private lemma eleven_tenths_pow_le_two_pow_mul_three_fourths_pow {m p : ℕ}
    (hp : p ≤ m) (hmp : 2 * m ≤ 5 * p) :
    (11 / 10 : ℝ) ^ m ≤ (2 : ℝ) ^ p * (3 / 4 : ℝ) ^ (m - p) := by
  have hpow5 : ((11 / 10 : ℝ) ^ m) ^ 5 ≤ ((2 : ℝ) ^ p * (3 / 4 : ℝ) ^ (m - p)) ^ 5 := by
    have h1 : ((11 / 10 : ℝ) ^ m) ^ 5 ≤ ((2 : ℝ) ^ 2 * (3 / 4 : ℝ) ^ 3) ^ m := by
      rw [← pow_mul, mul_comm m 5, pow_mul]
      exact pow_le_pow_left₀ (by positivity) (by norm_num) m
    refine h1.trans ?_
    set d : ℕ := 5 * p - 2 * m
    have h2m : 2 * m + d = 5 * p := by omega
    have h3m : 5 * (m - p) + d = 3 * m := by omega
    calc
      ((2 : ℝ) ^ 2 * (3 / 4 : ℝ) ^ 3) ^ m = (2 : ℝ) ^ (2 * m) * (3 / 4 : ℝ) ^ (3 * m) := by
        rw [mul_pow, ← pow_mul, ← pow_mul]
      _ = (2 : ℝ) ^ (2 * m) * ((3 / 4 : ℝ) ^ (5 * (m - p)) * (3 / 4 : ℝ) ^ d) := by
        rw [← pow_add, h3m]
      _ ≤ (2 : ℝ) ^ (2 * m) * ((3 / 4 : ℝ) ^ (5 * (m - p)) * (2 : ℝ) ^ d) := by
        have hd : (3 / 4 : ℝ) ^ d ≤ (2 : ℝ) ^ d :=
          pow_le_pow_left₀ (by norm_num) (by norm_num) d
        gcongr
      _ = (2 : ℝ) ^ (2 * m + d) * (3 / 4 : ℝ) ^ (5 * (m - p)) := by rw [pow_add]; ring
      _ = ((2 : ℝ) ^ p * (3 / 4 : ℝ) ^ (m - p)) ^ 5 := by
        rw [h2m, mul_pow, ← pow_mul, ← pow_mul, mul_comm p 5, mul_comm (m - p) 5]
  exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 5 ≠ 0)).mp hpow5

private lemma sum_popcount_centered_sq :
    ∀ m : ℕ, ∑ i : Fin (2 ^ m), (2 * (i.val.popcount : ℝ) - (m : ℝ)) ^ 2 = (m : ℝ) * (2 : ℝ) ^ m
  | 0 => by
    rw [Finset.sum_eq_single ⟨0, by decide⟩]
    · simp
    · intro i _ hi; exact False.elim (hi (Fin.ext (by have := i.isLt; omega)))
    · intro h; exact False.elim (h (Finset.mem_univ _))
  | m + 1 => by
    rw [sum_fin_two_pow_succ]
    have hstep : ∀ r : Fin (2 ^ m),
        (2 * ((polarUpperIndex m r).val.popcount : ℝ) - ((m + 1 : ℕ) : ℝ)) ^ 2 +
          (2 * ((polarLowerIndex m r).val.popcount : ℝ) - ((m + 1 : ℕ) : ℝ)) ^ 2 =
          2 * (2 * (r.val.popcount : ℝ) - (m : ℝ)) ^ 2 + 2 := fun r ↦ by
      rw [polarUpperIndex_val, popcount_polarLowerIndex]; push_cast; ring
    simp_rw [hstep]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_popcount_centered_sq m, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, pow_succ]
    push_cast; ring

private lemma popcount_tail_fraction_le (m : ℕ) :
    ((Finset.univ.filter fun i : Fin (2 ^ m) ↦ 5 * i.val.popcount < 2 * m).card : ℝ) /
        (2 : ℝ) ^ m ≤
      25 / (m : ℝ) := by
  by_cases hm : m = 0
  · subst hm
    have hempty : (Finset.univ.filter fun i : Fin (2 ^ 0) ↦ 5 * i.val.popcount < 2 * 0) = ∅ := by
      ext i; simp
    rw [hempty]; simp
  · have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
    let B := Finset.univ.filter fun i : Fin (2 ^ m) ↦ 5 * i.val.popcount < 2 * m
    have hB_le : (B.card : ℝ) * ((m : ℝ) ^ 2 / 25) ≤ (m : ℝ) * (2 : ℝ) ^ m := by
      calc
        (B.card : ℝ) * ((m : ℝ) ^ 2 / 25) = ∑ _i ∈ B, ((m : ℝ) ^ 2 / 25) := by
          rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ i ∈ B, (2 * (i.val.popcount : ℝ) - (m : ℝ)) ^ 2 := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          have hlt : (5 * i.val.popcount : ℝ) < 2 * (m : ℝ) := by
            exact_mod_cast (Finset.mem_filter.mp hi).2
          have hdiff : (m : ℝ) / 5 ≤ (m : ℝ) - 2 * (i.val.popcount : ℝ) := by linarith
          nlinarith
        _ ≤ ∑ i : Fin (2 ^ m), (2 * (i.val.popcount : ℝ) - (m : ℝ)) ^ 2 :=
          Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
        _ = (m : ℝ) * (2 : ℝ) ^ m := sum_popcount_centered_sq m
    rw [div_le_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ m) hm_pos]
    nlinarith

private lemma bhattacharyyaGoodIndices_fraction_ge_single {Z : Type*} [Fintype Z]
    (U : DiscreteChannel (ZMod 2) Z) (m : ℕ) {τ : ℝ}
    (hτ : (2 : ℝ) ^ (-(4 * (11 / 10 : ℝ) ^ m)) < τ) :
    max 0 (1 - 16 * bhattacharyyaCoeff U 0 1 - 25 / (m : ℝ)) ≤
      ((bhattacharyyaGoodIndices U m τ).card : ℝ) / (2 : ℝ) ^ m := by
  classical
  refine max_le (by positivity) ?_
  let G := bhattacharyyaGoodIndices U m τ
  let B := Finset.univ.filter fun i : Fin (2 ^ m) ↦ 5 * i.val.popcount < 2 * m
  have hpt : ∀ i : Fin (2 ^ m),
      (1 : ℝ) ≤ (if i ∈ G then 1 else 0) +
        (if hitsBhattacharyyaTree m U i (1 / 16 : ℝ) then 1 else 0) +
        (if i ∈ B then 1 else 0) := fun i ↦ by
    by_cases hiG : i ∈ G
    · simp only [hiG, ↓reduceIte]
      have h1 : (0 : ℝ) ≤ if hitsBhattacharyyaTree m U i (1 / 16 : ℝ) then 1 else 0 := by
        split_ifs <;> norm_num
      have h2 : (0 : ℝ) ≤ if i ∈ B then 1 else 0 := by split_ifs <;> norm_num
      linarith
    · by_cases hhit : hitsBhattacharyyaTree m U i (1 / 16 : ℝ)
      · simp only [hiG, hhit, ↓reduceIte]
        have h2 : (0 : ℝ) ≤ if i ∈ B then 1 else 0 := by split_ifs <;> norm_num
        linarith
      · by_cases hiB : i ∈ B
        · simp only [hiG, hhit, hiB, ↓reduceIte]; norm_num
        · exfalso; apply hiG
          rw [mem_bhattacharyyaGoodIndices_iff]
          have hmp : 2 * m ≤ 5 * i.val.popcount := by
            simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hiB; exact hiB
          have hZU : bhattacharyyaCoeff U 0 1 ≤ (2 : ℝ) ^ (-(4 : ℝ)) := by
            rw [show (2 : ℝ) ^ (-(4 : ℝ)) = (1 / 16 : ℝ) by norm_num]
            exact (bhattacharyyaCoeff_lt_of_not_hitsBhattacharyyaTree hhit).le
          have hdecay := bhattacharyyaCoeff_le_of_not_hitsBhattacharyyaTree m U i le_rfl hZU hhit
          have hexp := eleven_tenths_pow_le_two_pow_mul_three_fourths_pow
            (popcount_le_of_lt_two_pow i.isLt) hmp
          exact (hdecay.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num)
            (by linarith))).trans_lt hτ
  have hsum :
      (2 : ℝ) ^ m ≤ (G.card : ℝ) +
        (∑ i : Fin (2 ^ m), if hitsBhattacharyyaTree m U i (1 / 16 : ℝ) then (1 : ℝ) else 0) +
        (B.card : ℝ) := by
    have h := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hpt i
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat] at h
    have hGsum : (∑ i : Fin (2 ^ m), if i ∈ G then (1 : ℝ) else 0) = (G.card : ℝ) := by
      simp
    have hBsum : (∑ i : Fin (2 ^ m), if i ∈ B then (1 : ℝ) else 0) = (B.card : ℝ) := by
      simp
    linarith
  have hdoob := doob_bhattacharyyaTree m U (by norm_num : (0 : ℝ) ≤ 1 / 16)
  have hBtail := popcount_tail_fraction_le m
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have hdiv := div_le_div_of_nonneg_right hsum hpow_pos.le
  rw [div_self hpow_pos.ne', add_div, add_div] at hdiv
  have hhit_div :
      (∑ i : Fin (2 ^ m), if hitsBhattacharyyaTree m U i (1 / 16 : ℝ) then (1 : ℝ) else 0) /
          (2 : ℝ) ^ m ≤
        16 * bhattacharyyaCoeff U 0 1 := by
    rw [div_le_iff₀ hpow_pos]; linarith
  linarith

private lemma card_bhattacharyyaGoodIndices_eq_sum {W : Type*} [Fintype W]
    (U : DiscreteChannel (ZMod 2) W) (d : ℕ) (τ : ℝ) :
    ((bhattacharyyaGoodIndices U d τ).card : ℝ) =
      ∑ i : Fin (2 ^ d),
        by classical exact
          if bhattacharyyaCoeff (polarizedSubchannel U d i) 0 1 < τ then 1 else 0 := by
  classical
  rw [Finset.sum_boole]
  congr 1; congr 1
  ext i; simp [mem_bhattacharyyaGoodIndices_iff]

private lemma bhattacharyyaGoodIndices_fraction_add_ge :
    ∀ (k : ℕ) {Z : Type*} [Fintype Z] (V : DiscreteChannel (ZMod 2) Z) (m : ℕ) {τ : ℝ},
      (2 : ℝ) ^ (-(4 * (11 / 10 : ℝ) ^ m)) < τ →
      (1 / (2 : ℝ) ^ k) * ∑ j : Fin (2 ^ k),
          max 0 (1 - 16 * bhattacharyyaCoeff (polarizedSubchannel V k j) 0 1 - 25 / (m : ℝ)) ≤
        ((bhattacharyyaGoodIndices V (k + m) τ).card : ℝ) / (2 : ℝ) ^ (k + m)
  | 0, Z, _, V, m, τ, hτ => by
    rw [zero_add, pow_zero, one_div_one, one_mul, Finset.sum_eq_single ⟨0, by decide⟩]
    · rw [bhattacharyyaCoeff_polarizedSubchannel_zero]
      exact bhattacharyyaGoodIndices_fraction_ge_single V m hτ
    · intro j _ hj; exact False.elim (hj (Fin.ext (by have := j.isLt; omega)))
    · intro h; exact False.elim (h (Finset.mem_univ _))
  | k + 1, Z, _, V, m, τ, hτ => by
    classical
    have hcard_split :
        ((bhattacharyyaGoodIndices V (k + 1 + m) τ).card : ℝ) =
          ((bhattacharyyaGoodIndices (polarizeMinus V) (k + m) τ).card : ℝ) +
            ((bhattacharyyaGoodIndices (polarizePlus V) (k + m) τ).card : ℝ) := by
      rw [show k + 1 + m = (k + m) + 1 by omega,
        card_bhattacharyyaGoodIndices_eq_sum V ((k + m) + 1) τ,
        card_bhattacharyyaGoodIndices_eq_sum (polarizeMinus V) (k + m) τ,
        card_bhattacharyyaGoodIndices_eq_sum (polarizePlus V) (k + m) τ,
        sum_fin_two_pow_succ, Finset.sum_add_distrib]
      simp_rw [bhattacharyyaCoeff_polarizedSubchannel_polarUpperIndex,
        bhattacharyyaCoeff_polarizedSubchannel_polarLowerIndex]
    rw [hcard_split, sum_fin_two_pow_succ, Finset.sum_add_distrib]
    simp_rw [bhattacharyyaCoeff_polarizedSubchannel_polarUpperIndex,
      bhattacharyyaCoeff_polarizedSubchannel_polarLowerIndex]
    have ihM := bhattacharyyaGoodIndices_fraction_add_ge k (polarizeMinus V) m hτ
    have ihP := bhattacharyyaGoodIndices_fraction_add_ge k (polarizePlus V) m hτ
    have hpowL : (1 / (2 : ℝ) ^ (k + 1)) = (1 / 2 : ℝ) * (1 / (2 : ℝ) ^ k) := by
      rw [pow_succ', one_div, one_div, one_div, mul_inv]
    have hpowR : (2 : ℝ) ^ (k + 1 + m) = 2 * (2 : ℝ) ^ (k + m) := by
      rw [show k + 1 + m = (k + m) + 1 by omega, pow_succ']
    rw [hpowL, mul_assoc, mul_add, hpowR, add_div, div_mul_eq_div_div_swap,
      div_mul_eq_div_div_swap]
    linarith

private lemma nat_lt_eleven_tenths_pow {m : ℕ} (hm : 48 ≤ m) :
    (m : ℝ) < (11 / 10 : ℝ) ^ m := by
  induction m, hm using Nat.le_induction with
  | base =>
    have h48 : (2 : ℝ) ^ 6 < ((11 / 10 : ℝ) ^ 8) ^ 6 :=
      pow_lt_pow_left₀ (by norm_num) (by norm_num) (by decide)
    rw [← pow_mul] at h48
    linarith [show (48 : ℝ) < (2 : ℝ) ^ 6 by norm_num]
  | succ m hm ih =>
    have hm10 : (10 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 10 ≤ m)
    calc
      ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
      _ ≤ (11 / 10 : ℝ) * (m : ℝ) := by linarith
      _ < (11 / 10 : ℝ) * (11 / 10 : ℝ) ^ m := mul_lt_mul_of_pos_left ih (by norm_num)
      _ = (11 / 10 : ℝ) ^ (m + 1) := by rw [pow_succ']

/-- **Fast Bhattacharyya Polarization Theorem ($Z < 4^{-n}$)**:
for every binary-input discrete memoryless channel $V$, the fraction of polarized subchannels
whose Bhattacharyya coefficient is strictly below $4^{-n}$ converges to the symmetric capacity
$I(V)$ as $n \to \infty$:
$\lim_{n \to \infty} \frac{|\{i \in \mathrm{Fin}\,2^n \mid Z(V_{2^n}^{(i)}) < 4^{-n}\}|}{2^n} =
I(V)$. -/
theorem tendsto_bhattacharyyaGoodIndices_fraction {Z : Type*} [Fintype Z]
    (V : DiscreteChannel (ZMod 2) Z) :
    Tendsto
      (fun n : ℕ ↦
        ((bhattacharyyaGoodIndices V n ((4 : ℝ) ^ n)⁻¹).card : ℝ) / (2 : ℝ) ^ n)
      atTop (𝓝 (symCapacity V)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlim_up := tendsto_goodPolarIndices_fraction V (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1)
  rw [Metric.tendsto_atTop] at hlim_up
  rcases hlim_up ε hε with ⟨N_up1, hN_up1⟩
  have hpow4_zero : Tendsto (fun n : ℕ ↦ (2 / Real.log 2) * ((4 : ℝ) ^ n)⁻¹) atTop (𝓝 0) := by
    simpa [inv_pow] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (4 : ℝ)⁻¹ < 1)).const_mul
        (2 / Real.log 2)
  rw [Metric.tendsto_atTop] at hpow4_zero
  rcases hpow4_zero (1 / 2) (by norm_num) with ⟨N_up2, hN_up2⟩
  let δ : ℝ := min (1 / 2) ((ε / 64) ^ 2 / 2)
  have hδ0 : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ1 : δ < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hlim_lo := tendsto_goodPolarIndices_fraction V hδ0 hδ1
  rw [Metric.tendsto_atTop] at hlim_lo
  rcases hlim_lo (ε / 4) (by positivity) with ⟨N_k, hN_k⟩
  obtain ⟨N_m, hN_m⟩ := exists_nat_gt (100 / ε)
  refine ⟨max (max N_up1 N_up2) (2 * max (max N_k N_m) 48), fun n hn ↦ ?_⟩
  have hn_up1 : N_up1 ≤ n := (le_max_left _ _).trans ((le_max_left _ _).trans hn)
  have hn_up2 : N_up2 ≤ n := (le_max_right _ _).trans ((le_max_left _ _).trans hn)
  have hn_lo : 2 * max (max N_k N_m) 48 ≤ n := (le_max_right _ _).trans hn
  have hupper :
      ((bhattacharyyaGoodIndices V n ((4 : ℝ) ^ n)⁻¹).card : ℝ) / (2 : ℝ) ^ n <
        symCapacity V + ε := by
    have hsmall : (2 / Real.log 2) * ((4 : ℝ) ^ n)⁻¹ < 1 / 2 := by
      have h := hN_up2 n hn_up2
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h
    have hsub : bhattacharyyaGoodIndices V n ((4 : ℝ) ^ n)⁻¹ ⊆ goodPolarIndices V n (1 / 2) := by
      intro i hi
      rw [mem_bhattacharyyaGoodIndices_iff] at hi
      rw [mem_goodPolarIndices_iff]
      have hcap := one_sub_symCapacity_le_bhattacharyyaCoeff (polarizedSubchannel V n i)
      have hmul := mul_lt_mul_of_pos_left hi (by positivity : (0 : ℝ) < 2 / Real.log 2)
      linarith
    have hcard_le :
        ((bhattacharyyaGoodIndices V n ((4 : ℝ) ^ n)⁻¹).card : ℝ) / (2 : ℝ) ^ n ≤
          ((goodPolarIndices V n (1 / 2)).card : ℝ) / (2 : ℝ) ^ n :=
      div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsub) (by positivity)
    have hdist := hN_up1 n hn_up1
    rw [Real.dist_eq, abs_lt] at hdist
    linarith
  have hlower :
      symCapacity V - ε <
        ((bhattacharyyaGoodIndices V n ((4 : ℝ) ^ n)⁻¹).card : ℝ) / (2 : ℝ) ^ n := by
    set k : ℕ := n / 2
    set m : ℕ := n - n / 2
    have hkm : k + m = n := by omega
    have hk_ge : N_k ≤ k := by omega
    have hm_ge_m : N_m ≤ m := by omega
    have hm_ge_48 : 48 ≤ m := by omega
    have hτ : (2 : ℝ) ^ (-(4 * (11 / 10 : ℝ) ^ m)) < ((4 : ℝ) ^ n)⁻¹ := by
      have hm_lt := nat_lt_eleven_tenths_pow hm_ge_48
      have hle : (n : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast (by omega : n ≤ 2 * m)
      rw [show ((4 : ℝ) ^ n)⁻¹ = (2 : ℝ) ^ (-(2 * (n : ℝ))) by
        rw [Real.rpow_neg (by norm_num), show (2 * (n : ℝ)) = ((2 * n : ℕ) : ℝ) by push_cast; ring,
          Real.rpow_natCast, pow_mul, show (2 : ℝ) ^ 2 = 4 by norm_num]]
      exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
    have hsplit := bhattacharyyaGoodIndices_fraction_add_ge k V m hτ
    rw [hkm] at hsplit
    let G := goodPolarIndices V k δ
    have hG_sum :
        (1 / (2 : ℝ) ^ k) * ∑ j ∈ G,
            max 0 (1 - 16 * bhattacharyyaCoeff (polarizedSubchannel V k j) 0 1 - 25 / (m : ℝ)) ≤
          ((bhattacharyyaGoodIndices V n ((4 : ℝ) ^ n)⁻¹).card : ℝ) / (2 : ℝ) ^ n :=
      (mul_le_mul_of_nonneg_left
        (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ le_max_left _ _) (by positivity)).trans hsplit
    have h25m : 25 / (m : ℝ) < ε / 4 := by
      have hm_gt : 100 / ε < (m : ℝ) := hN_m.trans_le (by exact_mod_cast hm_ge_m)
      have hm_pos : (0 : ℝ) < (m : ℝ) := (by positivity : (0 : ℝ) < 100 / ε).trans hm_gt
      rw [div_lt_div_iff₀ hm_pos (by norm_num)]
      have h100 : 100 < (m : ℝ) * ε := (div_lt_iff₀ hε).mp hm_gt
      linarith
    have hsqrt_le : Real.sqrt (2 * δ) ≤ ε / 64 := by
      rw [Real.sqrt_le_iff]
      exact ⟨by positivity, by linarith [min_le_right (1 / 2 : ℝ) ((ε / 64) ^ 2 / 2)]⟩
    have hterm : ∀ j ∈ G,
        1 - ε / 2 ≤
          max 0 (1 - 16 * bhattacharyyaCoeff (polarizedSubchannel V k j) 0 1 - 25 / (m : ℝ)) := by
      intro j hj
      have hjcap : 1 - δ < symCapacity (polarizedSubchannel V k j) :=
        mem_goodPolarIndices_iff.mp hj
      have hZj : bhattacharyyaCoeff (polarizedSubchannel V k j) 0 1 ≤ ε / 64 :=
        (bhattacharyyaCoeff_le_sqrt_two_mul_one_sub_symCapacity _).trans
          ((Real.sqrt_le_sqrt (by linarith)).trans hsqrt_le)
      exact (by linarith : 1 - ε / 2 ≤
        1 - 16 * bhattacharyyaCoeff (polarizedSubchannel V k j) 0 1 - 25 / (m : ℝ)).trans
        (le_max_right _ _)
    have hG_lb : ((G.card : ℝ) / (2 : ℝ) ^ k) * (1 - ε / 2) ≤
        ((bhattacharyyaGoodIndices V n ((4 : ℝ) ^ n)⁻¹).card : ℝ) / (2 : ℝ) ^ n := by
      refine le_trans ?_ hG_sum
      have hsum_lb : (G.card : ℝ) * (1 - ε / 2) ≤
          ∑ j ∈ G, max 0 (1 - 16 * bhattacharyyaCoeff (polarizedSubchannel V k j) 0 1 -
            25 / (m : ℝ)) := by
        calc
          (G.card : ℝ) * (1 - ε / 2) = ∑ _j ∈ G, (1 - ε / 2) := by
            rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ _ := Finset.sum_le_sum hterm
      have hmul := mul_le_mul_of_nonneg_left hsum_lb (by positivity : (0 : ℝ) ≤ 1 / (2 : ℝ) ^ k)
      linarith [show (1 / (2 : ℝ) ^ k) * ((G.card : ℝ) * (1 - ε / 2)) =
        ((G.card : ℝ) / (2 : ℝ) ^ k) * (1 - ε / 2) by ring]
    have hG_dist := hN_k k hk_ge
    rw [Real.dist_eq, abs_lt] at hG_dist
    have hG_le_one : (G.card : ℝ) / (2 : ℝ) ^ k ≤ 1 := by
      rw [div_le_one (by positivity : (0 : ℝ) < (2 : ℝ) ^ k)]
      exact_mod_cast (Finset.card_le_univ G).trans_eq (Fintype.card_fin (2 ^ k))
    nlinarith
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

end FastBhattacharyyaPolarization

/-! ### Concrete witness on `BSC(1/4)` -/

section PolarizationBSCWitness

/-- Concrete non-trivial witness of Arıkan's capacity polarization and fast Bhattacharyya
polarization on `BSC(1/4)` (transported to input alphabet `ZMod 2`): witnessing strict
interior symmetric capacity $0 < I(V) < 1$ together with convergence of good capacity indices
(at $\delta = 1/4$), bad capacity indices (at $\delta = 1/4$), and fast Bhattacharyya indices
($Z < 4^{-n}$) to $I(V)$, $1 - I(V)$, and $I(V)$ respectively. -/
theorem exists_binarySymmetricChannel_polarization_witness :
    ∃ V : DiscreteChannel (ZMod 2) Bool,
      0 < symCapacity V ∧
      symCapacity V < 1 ∧
      Tendsto (fun n : ℕ ↦ ((goodPolarIndices V n (1 / 4)).card : ℝ) / (2 : ℝ) ^ n)
        atTop (𝓝 (symCapacity V)) ∧
      Tendsto (fun n : ℕ ↦ ((badPolarIndices V n (1 / 4)).card : ℝ) / (2 : ℝ) ^ n)
        atTop (𝓝 (1 - symCapacity V)) ∧
      Tendsto
        (fun n : ℕ ↦
          ((bhattacharyyaGoodIndices V n ((4 : ℝ) ^ n)⁻¹).card : ℝ) / (2 : ℝ) ^ n)
        atTop (𝓝 (symCapacity V)) := by
  let e : ZMod 2 ≃ Bool :=
    { toFun := fun b ↦ b.val == 1
      invFun := fun b ↦ if b then 1 else 0
      left_inv := fun b ↦ by fin_cases b <;> rfl
      right_inv := fun b ↦ by cases b <;> rfl }
  let W := binarySymmetricChannel (1 / 4 : ℝ) (by norm_num) (by norm_num)
  let V : DiscreteChannel (ZMod 2) Bool := fun b ↦ W (e b)
  have hcap_eq : symCapacity V = 1 - Real.qaryEntropyBase 2 (1 / 4 : ℝ) := by
    have hV : V = fun b ↦ (W (e b)).map (Equiv.refl Bool) := by
      funext b; simp [V, PMF.map_id]
    rw [hV, symCapacity_congr W e (Equiv.refl Bool), symCapacity_binarySymmetricChannel]
  have hcap_pos : 0 < symCapacity V := by
    rw [hcap_eq, sub_pos]
    exact Real.qaryEntropyBase_lt_one (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hcap_lt_one : symCapacity V < 1 := by
    rw [hcap_eq, sub_lt_self_iff]
    exact Real.qaryEntropyBase_pos (by norm_num) (by norm_num) (by norm_num)
  exact ⟨V, hcap_pos, hcap_lt_one,
    tendsto_goodPolarIndices_fraction V (by norm_num) (by norm_num),
    tendsto_badPolarIndices_fraction V (by norm_num) (by norm_num),
    tendsto_bhattacharyyaGoodIndices_fraction V⟩

end PolarizationBSCWitness

end InformationTheory
