module

public import PaperLib.NumericalAnalysis.NeuralNetwork.SparseReluClass

import Mathlib.Data.Set.Card

/-!
# Explicit Sparse Feedforward ReLU Simplicial Hat Networks

This module constructs explicit sparse feedforward ReLU networks (`simplicialHatGridANN`) realizing
clamped Freudenthal–Kuhn simplicial hat basis functions centered at Cartesian grid multi-indices on
`[-γ, γ]^d`, establishing exact depth, hidden-width (`≤ 2 * d`), sparse parameter-count
(`≤ 16 * d^2 + L`), and entry-magnitude bounds under standard Lean axioms.

## Main declarations

- **Clamped grid coordinates (`namespace NeuralNetwork`)**:
  `clampedGridCoord`, `clampedGridCoord_def`, `clampedGridCoord_mem_Icc`,
  `abs_sub_uniformGridCoord_le_of_abs_lt_one`.
- **Explicit sparse ReLU simplicial hat networks (`namespace NeuralNetwork`)**:
  `simplicialHatGridANN`, `inDim_simplicialHatGridANN`, `outDim_simplicialHatGridANN`,
  `length_simplicialHatGridANN`, `maxHiddenWidth_simplicialHatGridANN_le`,
  `nonzeroParamCount_simplicialHatGridANN_le`, `maxAbsParam_simplicialHatGridANN_le`,
  `realizeEuclidScalar_simplicialHatGridANN`.

## References

* Adrien Weihs, Jingmin Sun, Zecheng Zhang, Hayden Schaeffer, *A Deep Learning Framework for
  Multi-Operator Learning: Architectures and Approximation Theory*, arXiv:2510.25379 (2025)
  (source licensed under CC BY 4.0).
-/

public section

namespace NeuralNetwork

/-! ### Clamped Normalized Grid Coordinates -/

/-- Normalized grid coordinate `min(N - 1, max(0, (t + γ) * (N / (2γ)) - 1/2))` clamped to
`[0, N - 1]`. -/
noncomputable def clampedGridCoord (γ : ℝ) (N : ℕ) (t : ℝ) : ℝ :=
  ((N : ℝ) - 1) - relu (((N : ℝ) - 1) - relu (t * ((N : ℝ) / (2 * γ)) + ((N : ℝ) - 1) / 2))

lemma clampedGridCoord_def (γ : ℝ) (N : ℕ) (t : ℝ) :
    clampedGridCoord γ N t =
      ((N : ℝ) - 1) -
        relu (((N : ℝ) - 1) - relu (t * ((N : ℝ) / (2 * γ)) + ((N : ℝ) - 1) / 2)) := by rfl

/-- For `1 ≤ N`, `clampedGridCoord γ N t` always lies in `[0, N - 1]`. -/
theorem clampedGridCoord_mem_Icc (γ : ℝ) {N : ℕ} (hN : 1 ≤ N) (t : ℝ) :
    clampedGridCoord γ N t ∈ Set.Icc (0 : ℝ) ((N : ℝ) - 1) := by
  set M : ℝ := (N : ℝ) - 1
  set a : ℝ := relu (t * ((N : ℝ) / (2 * γ)) + ((N : ℝ) - 1) / 2)
  have hM : 0 ≤ M := by
    have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    dsimp [M]; linarith
  have ha : 0 ≤ a := relu_nonneg _
  have hMa : relu (M - a) ≤ M := by
    rw [relu_def, max_le_iff]; exact ⟨by linarith, hM⟩
  have h0 : 0 ≤ relu (M - a) := relu_nonneg _
  rw [clampedGridCoord_def, Set.mem_Icc]
  change 0 ≤ M - relu (M - a) ∧ M - relu (M - a) ≤ M
  exact ⟨by linarith, by linarith⟩

/-- Any point `t ∈ [-γ, γ]` whose clamped grid coordinate lies within `< 1` of grid index `j` is at
physical distance at most `3 * γ / N` from the `j`-th cell center `uniformGridCoord γ N j`. -/
theorem abs_sub_uniformGridCoord_le_of_abs_lt_one {γ : ℝ} (hγ : 0 < γ) {N : ℕ}
    (hN : 1 ≤ N) {t : ℝ} (ht : t ∈ Set.Icc (-γ) γ) (j : Fin N)
    (hdist : |clampedGridCoord γ N t - (j : ℝ)| < 1) :
    |t - uniformGridCoord γ N j| ≤ 3 * γ / (N : ℝ) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  set M : ℝ := (N : ℝ) - 1
  set u : ℝ := t * ((N : ℝ) / (2 * γ)) + ((N : ℝ) - 1) / 2
  have hM : 0 ≤ M := by
    have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    dsimp [M]; linarith
  have hu_lo : -1 / 2 ≤ u := by
    have hmul : (-γ) * ((N : ℝ) / (2 * γ)) ≤ t * ((N : ℝ) / (2 * γ)) :=
      mul_le_mul_of_nonneg_right ht.1 (by positivity)
    have hsimp : (-γ) * ((N : ℝ) / (2 * γ)) = -(N : ℝ) / 2 := by field_simp
    dsimp [u]; linarith
  have hu_hi : u ≤ M + 1 / 2 := by
    have hmul : t * ((N : ℝ) / (2 * γ)) ≤ γ * ((N : ℝ) / (2 * γ)) :=
      mul_le_mul_of_nonneg_right ht.2 (by positivity)
    have hsimp : γ * ((N : ℝ) / (2 * γ)) = (N : ℝ) / 2 := by field_simp
    dsimp [u, M]; linarith
  have hclamp : |clampedGridCoord γ N t - u| ≤ 1 / 2 := by
    have hc : clampedGridCoord γ N t = M - relu (M - relu u) := by rfl
    rw [hc]
    rcases le_or_gt u 0 with hu0 | hu0
    · rw [relu_eq_zero_of_nonpos hu0, sub_zero, relu_eq_self_of_nonneg hM, sub_self, zero_sub,
        abs_neg, abs_of_nonpos hu0]
      linarith
    · rw [relu_eq_self_of_nonneg hu0.le]
      rcases le_or_gt u M with huM | huM
      · rw [relu_eq_self_of_nonneg (by linarith), sub_sub_cancel, sub_self, abs_zero]
        norm_num
      · rw [relu_eq_zero_of_nonpos (by linarith), sub_zero, abs_of_nonpos (by linarith)]
        linarith
  have huj : |u - (j : ℝ)| ≤ 3 / 2 := by
    calc |u - (j : ℝ)|
        = |(u - clampedGridCoord γ N t) + (clampedGridCoord γ N t - (j : ℝ))| := by ring_nf
      _ ≤ |u - clampedGridCoord γ N t| + |clampedGridCoord γ N t - (j : ℝ)| := abs_add_le _ _
      _ = |clampedGridCoord γ N t - u| + |clampedGridCoord γ N t - (j : ℝ)| := by
          rw [abs_sub_comm]
      _ ≤ 1 / 2 + 1 := add_le_add hclamp hdist.le
      _ = 3 / 2 := by norm_num
  have hdiff : t - uniformGridCoord γ N j = (u - (j : ℝ)) * (2 * γ / (N : ℝ)) := by
    rw [uniformGridCoord_def]; dsimp [u]; field_simp; ring
  rw [hdiff, abs_mul, abs_of_pos (by positivity : 0 < 2 * γ / (N : ℝ))]
  calc |u - (j : ℝ)| * (2 * γ / (N : ℝ))
      ≤ (3 / 2) * (2 * γ / (N : ℝ)) := mul_le_mul_of_nonneg_right huj (by positivity)
    _ = 3 * γ / (N : ℝ) := by ring

/-! ### Explicit Sparse Feedforward ReLU Hat Networks -/

section HatNetwork

private lemma zero_le_fold_max {α : Type*} [Fintype α] (f : α → ℝ) :
    0 ≤ Finset.univ.fold max 0 f :=
  ((Finset.fold_max_le (c := Finset.univ.fold max 0 f)).mp le_rfl).1

private lemma le_fold_max_univ {α : Type*} [Fintype α] (f : α → ℝ) (a : α) :
    f a ≤ Finset.univ.fold max 0 f :=
  ((Finset.fold_max_le (c := Finset.univ.fold max 0 f)).mp le_rfl).2 a (Finset.mem_univ a)

private lemma nonzeroCount_id₁ : (⟨1, 0⟩ : AffineLayer 1 1).nonzeroCount ≤ 1 := by
  rw [AffineLayer.nonzeroCount_def]
  dsimp only
  have hw : Set.ncard {ij : Fin 1 × Fin 1 | (1 : Matrix (Fin 1) (Fin 1) ℝ) ij.1 ij.2 ≠ 0} ≤
      Set.ncard (Set.univ : Set (Fin 1 × Fin 1)) := Set.ncard_le_ncard (Set.subset_univ _)
  have hb : {i : Fin 1 | (0 : Fin 1 → ℝ) i ≠ 0} = ∅ := by ext i; simp
  rw [hb, Set.ncard_empty, add_zero]
  simpa [Set.ncard_univ] using hw

private noncomputable def onesPadChain : ℕ → ANNChain 1 1
  | 0 => ANNChain.single ⟨1, 0⟩
  | p + 1 => ANNChain.cons ⟨1, 0⟩ (onesPadChain p)

private lemma length_onesPadChain : ∀ p, (onesPadChain p).length = p + 1
  | 0 => rfl
  | p + 1 => by simp [onesPadChain, length_onesPadChain p]

private lemma realize_onesPadChain : ∀ (p : ℕ) (x : Fin 1 → ℝ),
    0 ≤ x 0 → (onesPadChain p).realize relu x = x
  | 0, x, _ => by ext i; fin_cases i; simp [onesPadChain]
  | p + 1, x, hx => by
    have hev : (⟨1, 0⟩ : AffineLayer 1 1).eval x = x := by ext i; fin_cases i; simp
    have hact : multidimAct relu x = x := by
      ext i; fin_cases i; exact relu_eq_self_of_nonneg hx
    simp only [onesPadChain, ANNChain.realize_cons, hev, hact]
    exact realize_onesPadChain p x hx

private lemma dimAt_onesPadChain_le : ∀ p k, (onesPadChain p).dimAt k ≤ 1
  | 0, 0 => le_rfl
  | 0, 1 => le_rfl
  | 0, _ + 2 => Nat.zero_le _
  | _ + 1, 0 => le_rfl
  | p + 1, k + 1 => dimAt_onesPadChain_le p k

private lemma nonzeroParamCount_onesPadChain :
    ∀ p, (onesPadChain p).nonzeroParamCount ≤ p + 1
  | 0 => by
    rw [onesPadChain, ANNChain.nonzeroParamCount_single,
      ← AffineLayer.nonzeroCount_eq_nonzeroParamCount]
    exact nonzeroCount_id₁
  | p + 1 => by
    have h := nonzeroCount_id₁
    have ih := nonzeroParamCount_onesPadChain p
    rw [onesPadChain, ANNChain.nonzeroParamCount_cons,
      ← AffineLayer.nonzeroCount_eq_nonzeroParamCount]
    omega

private lemma maxAbsEntry_id₁ : (⟨1, 0⟩ : AffineLayer 1 1).maxAbsEntry ≤ 1 := by
  rw [AffineLayer.maxAbsEntry_le_iff]
  refine ⟨zero_le_one, fun i j ↦ ?_, fun _ ↦ by simp⟩
  fin_cases i; fin_cases j; simp

private lemma maxAbsParam_onesPadChain : ∀ p, (onesPadChain p).maxAbsParam ≤ 1
  | 0 => by
    rw [onesPadChain, ANNChain.maxAbsParam_single]
    exact maxAbsEntry_id₁
  | p + 1 => by
    rw [onesPadChain, ANNChain.maxAbsParam_cons, max_le_iff]
    exact ⟨maxAbsEntry_id₁, maxAbsParam_onesPadChain p⟩

private noncomputable def maxStepA (r : ℕ) : AffineLayer (r + 2) (r + 2) where
  weight := Matrix.of fun i j ↦
    if i.val = 0 then (if j.val = 0 then 1 else 0)
    else if i.val = 1 then (if j.val = 1 then 1 else if j.val = 0 then -1 else 0)
    else (if j.val = i.val then 1 else 0)
  bias := 0

private noncomputable def maxStepB (r : ℕ) : AffineLayer (r + 2) (r + 1) where
  weight := Matrix.of fun i j ↦
    if i.val = 0 then (if j.val = 0 ∨ j.val = 1 then 1 else 0)
    else (if j.val = i.val + 1 then 1 else 0)
  bias := 0

private noncomputable def twinLayer {m n : ℕ} (L : AffineLayer m n) :
    AffineLayer (m + m) (n + n) where
  weight := Matrix.of fun i j ↦
    Fin.addCases
      (fun i₁ ↦ Fin.addCases (fun j₁ ↦ L.weight i₁ j₁) (fun _ ↦ 0) j)
      (fun i₂ ↦ Fin.addCases (fun _ ↦ 0) (fun j₂ ↦ L.weight i₂ j₂) j)
      i
  bias := Fin.append L.bias L.bias

private lemma eval_twinLayer {m n : ℕ} (L : AffineLayer m n) (x₁ x₂ : Fin m → ℝ) :
    (twinLayer L).eval (Fin.append x₁ x₂) = Fin.append (L.eval x₁) (L.eval x₂) := by
  ext i
  refine Fin.addCases (fun i₁ ↦ ?_) (fun i₂ ↦ ?_) i
  · simp only [Fin.append_left, AffineLayer.eval_apply, twinLayer, Matrix.mulVec, dotProduct,
      Fin.sum_univ_add, Matrix.of_apply, Fin.addCases_left, Fin.addCases_right, Fin.append_right,
      zero_mul, Finset.sum_const_zero, add_zero]
  · simp only [Fin.append_right, AffineLayer.eval_apply, twinLayer, Matrix.mulVec, dotProduct,
      Fin.sum_univ_add, Matrix.of_apply, Fin.addCases_left, Fin.addCases_right, Fin.append_left,
      zero_mul, Finset.sum_const_zero, zero_add]

private lemma nonzeroCount_twinLayer_three_mul {m n : ℕ} (hm : 0 < m) (L : AffineLayer m n)
    (hrow : ∀ i : Fin n, ∃ j₁ j₂ : Fin m, ∀ j : Fin m, j ≠ j₁ → j ≠ j₂ → L.weight i j = 0) :
    (twinLayer L).nonzeroCount ≤ 3 * (n + n) := by
  refine (twinLayer L).nonzeroCount_le_three_mul (by omega) fun i ↦ ?_
  refine Fin.addCases (fun i₁ ↦ ?_) (fun i₂ ↦ ?_) i
  · obtain ⟨j₁, j₂, hj⟩ := hrow i₁
    refine ⟨Fin.castAdd m j₁, Fin.castAdd m j₂, fun j ↦ ?_⟩
    refine Fin.addCases (fun k₁ h1 h2 ↦ ?_) (fun k₂ _ _ ↦ ?_) j
    · simp only [twinLayer, Matrix.of_apply, Fin.addCases_left]
      exact hj k₁ (fun h ↦ h1 (congrArg (Fin.castAdd m) h))
        (fun h ↦ h2 (congrArg (Fin.castAdd m) h))
    · simp only [twinLayer, Matrix.of_apply, Fin.addCases_left, Fin.addCases_right]
  · obtain ⟨j₁, j₂, hj⟩ := hrow i₂
    refine ⟨Fin.natAdd m j₁, Fin.natAdd m j₂, fun j ↦ ?_⟩
    refine Fin.addCases (fun k₁ _ _ ↦ ?_) (fun k₂ h1 h2 ↦ ?_) j
    · simp only [twinLayer, Matrix.of_apply, Fin.addCases_right, Fin.addCases_left]
    · simp only [twinLayer, Matrix.of_apply, Fin.addCases_right]
      exact hj k₂ (fun h ↦ h1 (congrArg (Fin.natAdd m) h))
        (fun h ↦ h2 (congrArg (Fin.natAdd m) h))

private lemma maxAbsEntry_twinLayer_le {m n : ℕ} (L : AffineLayer m n) {κ : ℝ}
    (hL : L.maxAbsEntry ≤ κ) : (twinLayer L).maxAbsEntry ≤ κ := by
  obtain ⟨h0, hw, hb⟩ := (L.maxAbsEntry_le_iff κ).mp hL
  rw [AffineLayer.maxAbsEntry_le_iff]
  refine ⟨h0, fun i j ↦ ?_, fun i ↦ ?_⟩
  · refine Fin.addCases (fun i₁ ↦ ?_) (fun i₂ ↦ ?_) i
    · refine Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) j
      · simp only [twinLayer, Matrix.of_apply, Fin.addCases_left]; exact hw i₁ j₁
      · simp only [twinLayer, Matrix.of_apply, Fin.addCases_left, Fin.addCases_right, abs_zero]
        exact h0
    · refine Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) j
      · simp only [twinLayer, Matrix.of_apply, Fin.addCases_right, Fin.addCases_left, abs_zero]
        exact h0
      · simp only [twinLayer, Matrix.of_apply, Fin.addCases_right]; exact hw i₂ j₂
  · refine Fin.addCases (fun i₁ ↦ ?_) (fun i₂ ↦ ?_) i
    · simp only [twinLayer, Fin.append_left]; exact hb i₁
    · simp only [twinLayer, Fin.append_right]; exact hb i₂

private lemma row_sparse_maxStepA (r : ℕ) :
    ∀ i : Fin (r + 2), ∃ j₁ j₂ : Fin (r + 2),
      ∀ j : Fin (r + 2), j ≠ j₁ → j ≠ j₂ → (maxStepA r).weight i j = 0 := by
  intro i
  dsimp [maxStepA]
  split_ifs with h0 h1
  · refine ⟨0, 0, fun j hj _ ↦ ?_⟩
    have : j.val ≠ 0 := fun h ↦ hj (Fin.ext h); simp [this]
  · refine ⟨1, 0, fun j hj1 hj0 ↦ ?_⟩
    have h1' : j.val ≠ 1 := fun h ↦ hj1 (Fin.ext h)
    have h0' : j.val ≠ 0 := fun h ↦ hj0 (Fin.ext h)
    simp [h1', h0']
  · refine ⟨i, i, fun j hj _ ↦ ?_⟩
    have : j.val ≠ i.val := fun h ↦ hj (Fin.ext h); simp [this]

private lemma row_sparse_maxStepB (r : ℕ) :
    ∀ i : Fin (r + 1), ∃ j₁ j₂ : Fin (r + 2),
      ∀ j : Fin (r + 2), j ≠ j₁ → j ≠ j₂ → (maxStepB r).weight i j = 0 := by
  intro i
  dsimp [maxStepB]
  split_ifs with h0
  · refine ⟨0, 1, fun j hj0 hj1 ↦ ?_⟩
    have h0' : j.val ≠ 0 := fun h ↦ hj0 (Fin.ext h)
    have h1' : j.val ≠ 1 := fun h ↦ hj1 (Fin.ext h)
    simp [h0', h1']
  · refine ⟨⟨i.val + 1, by omega⟩, ⟨i.val + 1, by omega⟩, fun j hj _ ↦ ?_⟩
    have : j.val ≠ i.val + 1 := fun h ↦ hj (Fin.ext h); simp [this]

private lemma maxAbsEntry_maxStepA (r : ℕ) : (maxStepA r).maxAbsEntry ≤ 1 := by
  rw [AffineLayer.maxAbsEntry_le_iff]
  refine ⟨zero_le_one, fun _ _ ↦ ?_, fun _ ↦ by simp [maxStepA]⟩
  dsimp [maxStepA]; repeat' split_ifs
  all_goals norm_num

private lemma maxAbsEntry_maxStepB (r : ℕ) : (maxStepB r).maxAbsEntry ≤ 1 := by
  rw [AffineLayer.maxAbsEntry_le_iff]
  refine ⟨zero_le_one, fun _ _ ↦ ?_, fun _ ↦ by simp [maxStepB]⟩
  dsimp [maxStepB]; repeat' split_ifs
  all_goals norm_num

private lemma fold_max_maxStep {r : ℕ} (v : Fin (r + 2) → ℝ) (hv : ∀ i, 0 ≤ v i) :
    let w := multidimAct relu ((maxStepB r).eval (multidimAct relu ((maxStepA r).eval v)))
    (∀ i, 0 ≤ w i) ∧ Finset.univ.fold max 0 w = Finset.univ.fold max 0 v := by
  set w1 := multidimAct relu ((maxStepA r).eval v)
  set w2 := multidimAct relu ((maxStepB r).eval w1)
  refine ⟨fun _ ↦ relu_nonneg _, ?_⟩
  have h1lt : 1 < r + 2 := Nat.one_lt_succ_succ r
  have h1val : (1 : Fin (r + 2)).val = 1 := Nat.mod_eq_of_lt h1lt
  have h01 : (0 : Fin (r + 2)) ≠ 1 := by
    intro h; have hval := congrArg Fin.val h
    simp at hval
  have hw1 : ∀ k : Fin (r + 2),
      w1 k = if k.val = 0 then v 0 else if k.val = 1 then relu (v 1 - v 0) else v k := by
    intro k
    change relu ((maxStepA r).weight.mulVec v k + 0) = _
    rw [add_zero]; dsimp only [maxStepA, Matrix.mulVec, dotProduct, Matrix.of_apply]
    split_ifs with h0 h1
    · have hk0 : k = 0 := Fin.ext h0
      subst hk0
      rw [Finset.sum_eq_single 0]
      · simp [relu_eq_self_of_nonneg (hv 0)]
      · intro j _ hj; have : j.val ≠ 0 := fun h ↦ hj (Fin.ext h); simp [this]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · rw [← Finset.sum_subset (Finset.subset_univ ({0, 1} : Finset (Fin (r + 2))))]
      · rw [Finset.sum_pair h01]
        simp only [Fin.val_zero, h1val, zero_ne_one, ↓reduceIte, one_mul, neg_one_mul]
        exact congrArg relu (by ring)
      · intro j _ hj
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
        have hj0 : j.val ≠ 0 := fun h ↦ hj.1 (Fin.ext h)
        have hj1 : j.val ≠ 1 := fun h ↦ hj.2 (Fin.ext (h.trans h1val.symm))
        simp [hj0, hj1]
    · rw [Finset.sum_eq_single k]
      · simp [relu_eq_self_of_nonneg (hv k)]
      · intro j _ hj; have : j.val ≠ k.val := fun h ↦ hj (Fin.ext h); simp [this]
      · intro h; exact (h (Finset.mem_univ _)).elim
  have hw2 : ∀ t : Fin (r + 1),
      w2 t = if t.val = 0 then max (v 0) (v 1) else v ⟨t.val + 1, by omega⟩ := by
    intro t
    change relu ((maxStepB r).weight.mulVec w1 t + 0) = _
    rw [add_zero]; dsimp only [maxStepB, Matrix.mulVec, dotProduct, Matrix.of_apply]
    split_ifs with ht0
    · rw [← Finset.sum_subset (Finset.subset_univ ({0, 1} : Finset (Fin (r + 2))))]
      · rw [Finset.sum_pair h01]
        have hw1_0 : w1 0 = v 0 := by simp [hw1 0]
        have hw1_1 : w1 1 = relu (v 1 - v 0) := by
          rw [hw1 1]; simp
        simp only [Fin.val_zero, h1val, one_ne_zero, zero_ne_one, or_false, false_or,
          ↓reduceIte, one_mul, hw1_0, hw1_1]
        have hsum : v 0 + relu (v 1 - v 0) = max (v 0) (v 1) := by
          rcases le_total (v 0) (v 1) with hab | hab
          · rw [relu_eq_self_of_nonneg (by linarith), max_eq_right hab]; ring
          · rw [relu_eq_zero_of_nonpos (by linarith), max_eq_left hab, add_zero]
        rw [hsum]
        exact relu_eq_self_of_nonneg (le_trans (hv 0) (le_max_left _ _))
      · intro j _ hj
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
        have hj0 : j.val ≠ 0 := fun h ↦ hj.1 (Fin.ext h)
        have hj1 : j.val ≠ 1 := fun h ↦ hj.2 (Fin.ext (h.trans h1val.symm))
        simp [hj0, hj1]
    · let idx : Fin (r + 2) := ⟨t.val + 1, by omega⟩
      rw [Finset.sum_eq_single idx]
      · have hne0 : idx.val ≠ 0 := by dsimp [idx]; omega
        have hne1 : idx.val ≠ 1 := by dsimp [idx]; omega
        have hw1_idx : w1 idx = v idx := by simp [hw1 idx, hne0, hne1]
        simp only [idx, ↓reduceIte, one_mul]
        change relu (w1 idx) = v idx
        rw [hw1_idx, relu_eq_self_of_nonneg (hv idx)]
      · intro j _ hj
        have : j.val ≠ t.val + 1 := fun h ↦ hj (Fin.ext h)
        simp [this]
      · intro h; exact (h (Finset.mem_univ _)).elim
  let g : Fin (r + 1) → ℝ := fun t ↦
    if t.val = 0 then max (v 0) (v 1) else v ⟨t.val + 1, by omega⟩
  have hw2_eq : w2 = g := funext hw2
  rw [hw2_eq]
  apply le_antisymm
  · rw [Finset.fold_max_le]
    refine ⟨zero_le_fold_max v, fun t _ ↦ ?_⟩
    dsimp only [g]
    split_ifs
    · exact max_le (le_fold_max_univ v 0) (le_fold_max_univ v 1)
    · exact le_fold_max_univ v ⟨t.val + 1, by omega⟩
  · rw [Finset.fold_max_le]
    refine ⟨zero_le_fold_max g, fun s _ ↦ ?_⟩
    have hg0 : g 0 = max (v 0) (v 1) := rfl
    rcases s with ⟨_ | _ | k, hs⟩
    · exact le_trans (le_max_left _ _) (hg0 ▸ le_fold_max_univ g 0)
    · have hv1 : v ⟨1, hs⟩ = v 1 := congrArg v (Fin.ext h1val.symm)
      rw [hv1]
      exact le_trans (le_max_right _ _) (hg0 ▸ le_fold_max_univ g 0)
    · have hgk : g ⟨k + 1, by omega⟩ = v ⟨k + 2, hs⟩ := rfl
      exact hgk ▸ le_fold_max_univ g ⟨k + 1, by omega⟩

private noncomputable def hatLayer1 (d : ℕ) (γ : ℝ) (N : ℕ) : AffineLayer d d where
  weight := Matrix.diagonal fun _ ↦ (N : ℝ) / (2 * γ)
  bias := fun _ ↦ ((N : ℝ) - 1) / 2

private noncomputable def hatLayer2 (d N : ℕ) : AffineLayer d d where
  weight := Matrix.diagonal fun _ ↦ -1
  bias := fun _ ↦ (N : ℝ) - 1

private noncomputable def hatLayer3 (d N : ℕ) (m : Fin d → Fin N) :
    AffineLayer d (d + d) where
  weight := Matrix.of fun i j ↦
    Fin.addCases
      (fun i₁ ↦ if j = i₁ then -1 else 0)
      (fun i₂ ↦ if j = i₂ then 1 else 0)
      i
  bias := Fin.append (fun i₁ ↦ (N : ℝ) - 1 - (m i₁ : ℝ))
    (fun i₂ ↦ -((N : ℝ) - 1 - (m i₂ : ℝ)))

private noncomputable def hatReadoutLayer : AffineLayer 2 1 where
  weight := Matrix.of fun _ _ ↦ -1
  bias := fun _ ↦ 1

private noncomputable def parMaxChain : (r : ℕ) → ℕ → ANNChain ((r + 1) + (r + 1)) 1
  | 0, pad => ANNChain.cons hatReadoutLayer (onesPadChain pad)
  | r + 1, pad =>
    ANNChain.cons (twinLayer (maxStepA r))
      (ANNChain.cons (twinLayer (maxStepB r)) (parMaxChain r pad))

private lemma length_parMaxChain : ∀ r pad, (parMaxChain r pad).length = 2 * r + 2 + pad
  | 0, pad => by simp only [parMaxChain, ANNChain.length_cons, length_onesPadChain]; omega
  | r + 1, pad => by
    simp only [parMaxChain, ANNChain.length_cons, length_parMaxChain r pad]; omega

private lemma dimAt_parMaxChain_le : ∀ r pad k, (parMaxChain r pad).dimAt k ≤ 2 * (r + 1)
  | 0, _, 0 => le_rfl
  | 0, pad, k + 1 => le_trans (dimAt_onesPadChain_le pad k) (by omega)
  | r + 1, _, 0 => by simp [parMaxChain]; omega
  | r + 1, _, 1 => by simp [parMaxChain]; omega
  | r + 1, pad, k + 2 => by
    simp only [parMaxChain, ANNChain.dimAt_cons_succ]
    exact le_trans (dimAt_parMaxChain_le r pad k) (by omega)

private lemma nonzeroParamCount_parMaxChain :
    ∀ r pad, (parMaxChain r pad).nonzeroParamCount ≤ 6 * r * (r + 2) + pad + 4
  | 0, pad => by
    have hr : hatReadoutLayer.nonzeroCount ≤ 3 := by
      simpa using hatReadoutLayer.nonzeroCount_le_paramCount
    have ho := nonzeroParamCount_onesPadChain pad
    simp only [parMaxChain, ANNChain.nonzeroParamCount_cons,
      ← AffineLayer.nonzeroCount_eq_nonzeroParamCount]
    omega
  | r + 1, pad => by
    have hA := nonzeroCount_twinLayer_three_mul (by omega) (maxStepA r) (row_sparse_maxStepA r)
    have hB := nonzeroCount_twinLayer_three_mul (by omega) (maxStepB r) (row_sparse_maxStepB r)
    have ih := nonzeroParamCount_parMaxChain r pad
    simp only [parMaxChain, ANNChain.nonzeroParamCount_cons,
      ← AffineLayer.nonzeroCount_eq_nonzeroParamCount]
    nlinarith

private lemma maxAbsParam_parMaxChain : ∀ r pad, (parMaxChain r pad).maxAbsParam ≤ 1
  | 0, pad => by
    rw [parMaxChain, ANNChain.maxAbsParam_cons, max_le_iff]
    refine ⟨?_, maxAbsParam_onesPadChain pad⟩
    rw [AffineLayer.maxAbsEntry_le_iff]
    exact ⟨zero_le_one, fun _ _ ↦ by simp [hatReadoutLayer], fun _ ↦ by simp [hatReadoutLayer]⟩
  | r + 1, pad => by
    rw [parMaxChain, ANNChain.maxAbsParam_cons, ANNChain.maxAbsParam_cons, max_le_iff, max_le_iff]
    exact ⟨maxAbsEntry_twinLayer_le (maxStepA r) (maxAbsEntry_maxStepA r),
      maxAbsEntry_twinLayer_le (maxStepB r) (maxAbsEntry_maxStepB r),
      maxAbsParam_parMaxChain r pad⟩

private lemma fold_max_fin_one (v : Fin 1 → ℝ) (hv : 0 ≤ v 0) :
    Finset.univ.fold max 0 v = v 0 := by
  apply le_antisymm
  · rw [Finset.fold_max_le]
    exact ⟨hv, fun i _ ↦ by fin_cases i; exact le_rfl⟩
  · exact le_fold_max_univ v 0

private lemma realize_parMaxChain :
    ∀ (r pad : ℕ) (v₁ v₂ : Fin (r + 1) → ℝ),
      (∀ i, 0 ≤ v₁ i) → (∀ i, 0 ≤ v₂ i) →
      (parMaxChain r pad).realize relu (Fin.append v₁ v₂) 0 =
        relu (1 - Finset.univ.fold max 0 v₁ - Finset.univ.fold max 0 v₂)
  | 0, pad, v₁, v₂, hv₁, hv₂ => by
    have hf₁ := fold_max_fin_one v₁ (hv₁ 0)
    have hf₂ := fold_max_fin_one v₂ (hv₂ 0)
    have hev : hatReadoutLayer.eval (Fin.append v₁ v₂) = fun _ ↦ 1 - v₁ 0 - v₂ 0 := by
      ext i; fin_cases i
      simp only [AffineLayer.eval_apply, hatReadoutLayer, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two, Matrix.of_apply, neg_one_mul]
      have h0 : Fin.append v₁ v₂ 0 = v₁ 0 := Fin.append_left v₁ v₂ 0
      have h1 : Fin.append v₁ v₂ 1 = v₂ 0 := Fin.append_right v₁ v₂ 0
      rw [h0, h1]; ring
    simp only [parMaxChain, ANNChain.realize_cons, hev]
    rw [realize_onesPadChain pad _ (relu_nonneg _), hf₁, hf₂]
    rfl
  | r + 1, pad, v₁, v₂, hv₁, hv₂ => by
    simp only [parMaxChain, ANNChain.realize_cons, eval_twinLayer, multidimAct_append]
    obtain ⟨hw₁, hf₁⟩ := fold_max_maxStep v₁ hv₁
    obtain ⟨hw₂, hf₂⟩ := fold_max_maxStep v₂ hv₂
    rw [realize_parMaxChain r pad _ _ hw₁ hw₂, hf₁, hf₂]

/-- Explicit sparse ReLU network realizing the clamped Freudenthal–Kuhn simplicial hat basis
function centered at multi-index `m : Fin d → Fin N` on `[-γ, γ]^d`, with `pad` trailing scalar
identity layers. -/
noncomputable def simplicialHatGridANN (d : ℕ) (hd : 1 ≤ d) (γ : ℝ) (N : ℕ)
    (m : Fin d → Fin N) (pad : ℕ) : ANN :=
  ⟨d, 1, ANNChain.cons (hatLayer1 d γ N)
    (ANNChain.cons (hatLayer2 d N)
      (ANNChain.cons (hatLayer3 d N m)
        ((parMaxChain (d - 1) pad).cast (by omega) rfl)))⟩

@[simp, grind =]
lemma inDim_simplicialHatGridANN (d : ℕ) (hd : 1 ≤ d) (γ : ℝ) (N : ℕ)
    (m : Fin d → Fin N) (pad : ℕ) :
    (simplicialHatGridANN d hd γ N m pad).inDim = d := by rfl

@[simp, grind =]
lemma outDim_simplicialHatGridANN (d : ℕ) (hd : 1 ≤ d) (γ : ℝ) (N : ℕ)
    (m : Fin d → Fin N) (pad : ℕ) :
    (simplicialHatGridANN d hd γ N m pad).outDim = 1 := by rfl

/-- Exact depth `2 * d + 3 + pad` of `simplicialHatGridANN`. -/
theorem length_simplicialHatGridANN (d : ℕ) (hd : 1 ≤ d) (γ : ℝ) (N : ℕ)
    (m : Fin d → Fin N) (pad : ℕ) :
    (simplicialHatGridANN d hd γ N m pad).length = 2 * d + 3 + pad := by
  simp only [simplicialHatGridANN, ANN.length_mk, ANNChain.length_cons, ANNChain.length_cast,
    length_parMaxChain]
  omega

/-- The hidden width of `simplicialHatGridANN` is bounded above by `2 * d`. -/
theorem maxHiddenWidth_simplicialHatGridANN_le (d : ℕ) (hd : 1 ≤ d) (γ : ℝ) (N : ℕ)
    (m : Fin d → Fin N) (pad : ℕ) :
    (simplicialHatGridANN d hd γ N m pad).maxHiddenWidth ≤ 2 * d := by
  rw [ANN.maxHiddenWidth_le_iff]
  intro k hk1 _
  match k with
  | 0 => omega
  | 1 => simp only [simplicialHatGridANN, ANN.dimAt_mk, ANNChain.dimAt_cons_succ,
      ANNChain.dimAt_zero]; omega
  | 2 => simp only [simplicialHatGridANN, ANN.dimAt_mk, ANNChain.dimAt_cons_succ,
      ANNChain.dimAt_zero]; omega
  | k' + 3 =>
    simp only [simplicialHatGridANN, ANN.dimAt_mk, ANNChain.dimAt_cons_succ, ANNChain.dimAt_cast]
    exact le_trans (dimAt_parMaxChain_le (d - 1) pad k') (by omega)

/-- The sparse parameter count of `simplicialHatGridANN` is bounded above by
`16 * d^2 + (2 * d + 3 + pad)`. -/
theorem nonzeroParamCount_simplicialHatGridANN_le (d : ℕ) (hd : 1 ≤ d) (γ : ℝ) (N : ℕ)
    (m : Fin d → Fin N) (pad : ℕ) :
    (simplicialHatGridANN d hd γ N m pad).nonzeroParamCount ≤
      16 * d ^ 2 + (2 * d + 3 + pad) := by
  have h1 : (hatLayer1 d γ N).nonzeroCount ≤ 3 * d := by
    refine (hatLayer1 d γ N).nonzeroCount_le_three_mul (by omega) fun i ↦
      ⟨i, i, fun j hj _ ↦ ?_⟩
    exact Matrix.diagonal_apply_ne _ (Ne.symm hj)
  have h2 : (hatLayer2 d N).nonzeroCount ≤ 3 * d := by
    refine (hatLayer2 d N).nonzeroCount_le_three_mul (by omega) fun i ↦
      ⟨i, i, fun j hj _ ↦ ?_⟩
    exact Matrix.diagonal_apply_ne _ (Ne.symm hj)
  have h3 : (hatLayer3 d N m).nonzeroCount ≤ 3 * (d + d) := by
    refine (hatLayer3 d N m).nonzeroCount_le_three_mul (by omega) fun i ↦ ?_
    refine Fin.addCases
      (fun i₁ ↦ ⟨i₁, i₁, fun j hj _ ↦ by
        simp only [hatLayer3, Matrix.of_apply, Fin.addCases_left, hj, ↓reduceIte]⟩)
      (fun i₂ ↦ ⟨i₂, i₂, fun j hj _ ↦ by
        simp only [hatLayer3, Matrix.of_apply, Fin.addCases_right, hj, ↓reduceIte]⟩) i
  have hp := nonzeroParamCount_parMaxChain (d - 1) pad
  have hr : d - 1 + 1 = d := Nat.sub_add_cancel hd
  simp only [simplicialHatGridANN, ANN.nonzeroParamCount_mk, ANNChain.nonzeroParamCount_cons,
    ANNChain.nonzeroParamCount_cast, ← AffineLayer.nonzeroCount_eq_nonzeroParamCount]
  nlinarith

/-- Entrywise parameter magnitude bound for `simplicialHatGridANN`. -/
theorem maxAbsParam_simplicialHatGridANN_le (d : ℕ) (hd : 1 ≤ d) {γ : ℝ} (hγ : 0 < γ)
    {N : ℕ} (hN : 1 ≤ N) (m : Fin d → Fin N) (pad : ℕ) :
    (simplicialHatGridANN d hd γ N m pad).maxAbsParam ≤
      max 1 (max ((N : ℝ) - 1) ((N : ℝ) / (2 * γ))) := by
  set κ := max (1 : ℝ) (max ((N : ℝ) - 1) ((N : ℝ) / (2 * γ)))
  have h1_le : 1 ≤ κ := le_max_left _ _
  have hN1_nonneg : 0 ≤ (N : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hN1_le : (N : ℝ) - 1 ≤ κ := le_trans (le_max_left _ _) (le_max_right _ _)
  have hdiv_le : (N : ℝ) / (2 * γ) ≤ κ := le_trans (le_max_right _ _) (le_max_right _ _)
  have h0_le : 0 ≤ κ := le_trans zero_le_one h1_le
  simp only [simplicialHatGridANN, ANN.maxAbsParam_mk, ANNChain.maxAbsParam_cons,
    ANNChain.maxAbsParam_cast, max_le_iff]
  refine ⟨?_, ?_, ?_, le_trans (maxAbsParam_parMaxChain (d - 1) pad) h1_le⟩
  · rw [AffineLayer.maxAbsEntry_le_iff]
    refine ⟨h0_le, fun i j ↦ ?_, fun _ ↦ ?_⟩
    · dsimp only [hatLayer1]
      by_cases hij : i = j
      · subst hij; simp only [Matrix.diagonal_apply_eq]
        rw [abs_of_nonneg (by positivity)]; exact hdiv_le
      · simp [Matrix.diagonal_apply_ne _ hij, h0_le]
    · dsimp only [hatLayer1]
      rw [abs_of_nonneg (by linarith)]; linarith
  · rw [AffineLayer.maxAbsEntry_le_iff]
    refine ⟨h0_le, fun i j ↦ ?_, fun _ ↦ ?_⟩
    · dsimp only [hatLayer2]
      by_cases hij : i = j
      · subst hij; simpa using h1_le
      · simp [Matrix.diagonal_apply_ne _ hij, h0_le]
    · dsimp only [hatLayer2]; rw [abs_of_nonneg hN1_nonneg]; exact hN1_le
  · rw [AffineLayer.maxAbsEntry_le_iff]
    refine ⟨h0_le, fun i j ↦ ?_, fun i ↦ ?_⟩
    · refine Fin.addCases (fun i₁ ↦ ?_) (fun i₂ ↦ ?_) i
      · dsimp only [hatLayer3]; rw [Matrix.of_apply, Fin.addCases_left]
        split_ifs <;> simp [h0_le, h1_le]
      · dsimp only [hatLayer3]; rw [Matrix.of_apply, Fin.addCases_right]
        split_ifs <;> simp [h0_le, h1_le]
    · dsimp only [hatLayer3]
      refine Fin.addCases (fun i₁ ↦ ?_) (fun i₂ ↦ ?_) i
      · rw [Fin.append_left]
        have hm_hi : (m i₁ : ℝ) ≤ (N : ℝ) - 1 := by
          have : (m i₁ : ℕ) + 1 ≤ N := (m i₁).isLt
          have : (m i₁ : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast this
          linarith
        have hm_lo : 0 ≤ (m i₁ : ℝ) := Nat.cast_nonneg _
        rw [abs_of_nonneg (by linarith)]; linarith
      · rw [Fin.append_right, abs_neg]
        have hm_hi : (m i₂ : ℝ) ≤ (N : ℝ) - 1 := by
          have : (m i₂ : ℕ) + 1 ≤ N := (m i₂).isLt
          have : (m i₂ : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast this
          linarith
        have hm_lo : 0 ≤ (m i₂ : ℝ) := Nat.cast_nonneg _
        rw [abs_of_nonneg (by linarith)]; linarith

private lemma realize_cast_eq {m : ℕ} (hm : m = m) (hn : 1 = 1) (c : ANNChain m 1)
    (w : Fin m → ℝ) : (c.cast hm hn).realize relu w = c.realize relu w := by
  have hm' : hm = rfl := Subsingleton.elim _ _
  have hn' : hn = rfl := Subsingleton.elim _ _
  subst hm'; subst hn'
  rw [ANNChain.cast_rfl]

/-- Exact Euclidean scalar realization of `simplicialHatGridANN` as the clamped Freudenthal–Kuhn
simplicial hat function centered at `m`. -/
theorem realizeEuclidScalar_simplicialHatGridANN (d : ℕ) (hd : 1 ≤ d) (γ : ℝ) (N : ℕ)
    (m : Fin d → Fin N) (pad : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    (simplicialHatGridANN d hd γ N m pad).realizeEuclidScalar relu
        (inDim_simplicialHatGridANN d hd γ N m pad)
        (outDim_simplicialHatGridANN d hd γ N m pad) x =
      simplicialHat (fun i ↦ clampedGridCoord γ N (x i) - (m i : ℝ)) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (by omega : d ≠ 0)
  rw [ANN.realizeEuclidScalar_apply]
  dsimp only [simplicialHatGridANN]
  have hin' : inDim_simplicialHatGridANN (r + 1) hd γ N m pad = rfl := Subsingleton.elim _ _
  have hout' : outDim_simplicialHatGridANN (r + 1) hd γ N m pad = rfl := Subsingleton.elim _ _
  rw [hin', hout', ANN.realizeAt_rfl]
  simp only [ANN.realize_mk, ANNChain.realize_cons]
  change ((parMaxChain r pad).cast _ _).realize relu _ 0 = _
  rw [realize_cast_eq]
  set s1 := multidimAct relu ((hatLayer1 (r + 1) γ N).eval x.ofLp)
  set s2 := multidimAct relu ((hatLayer2 (r + 1) N).eval s1)
  have hs1 : ∀ i : Fin (r + 1),
      s1 i = relu (x i * ((N : ℝ) / (2 * γ)) + ((N : ℝ) - 1) / 2) := by
    intro i
    simp only [s1, multidimAct_apply, AffineLayer.eval_apply, hatLayer1, Matrix.mulVec_diagonal]
    exact congrArg relu (by ring)
  have hs2 : ∀ i : Fin (r + 1),
      ((N : ℝ) - 1) - s2 i = clampedGridCoord γ N (x i) := by
    intro i
    simp only [s2, multidimAct_apply, AffineLayer.eval_apply, hatLayer2, Matrix.mulVec_diagonal,
      hs1 i, clampedGridCoord_def]
    ring_nf
  have hs3 : multidimAct relu ((hatLayer3 (r + 1) N m).eval s2) =
      Fin.append (fun i ↦ relu (clampedGridCoord γ N (x i) - (m i : ℝ)))
        (fun i ↦ relu (-(clampedGridCoord γ N (x i) - (m i : ℝ)))) := by
    ext i
    refine Fin.addCases (fun i₁ ↦ ?_) (fun i₂ ↦ ?_) i
    · rw [Fin.append_left, multidimAct_apply, AffineLayer.eval_apply]
      dsimp only [hatLayer3]
      rw [Fin.append_left]
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Fin.addCases_left, ite_mul,
        neg_one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [← hs2 i₁]; exact congrArg relu (by ring)
    · rw [Fin.append_right, multidimAct_apply, AffineLayer.eval_apply]
      dsimp only [hatLayer3]
      rw [Fin.append_right]
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Fin.addCases_right, ite_mul,
        one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [← hs2 i₂]; exact congrArg relu (by ring)
  rw [hs3, realize_parMaxChain r pad _ _ (fun _ ↦ relu_nonneg _) (fun _ ↦ relu_nonneg _),
    simplicialHat_def]

end HatNetwork

end NeuralNetwork
