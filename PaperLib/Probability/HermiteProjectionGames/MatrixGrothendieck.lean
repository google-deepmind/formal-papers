module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.Matrix.Grothendieck

/-!
# Matrix Cut Value, SDP Value, and the Real Grothendieck Constant

This file defines the classical `±1` cut value `Matrix.cutVal`, the unit-sphere Hilbert-space SDP
value `Matrix.sdpVal`, and the real Grothendieck constant `Real.grothendieckConstant` (`K_G`), and
proves `Matrix.abs_sum_sum_mul_mul_le_cutVal`, `Matrix.sdpVal_eq_innerProductSup`,
`1 ≤ Real.grothendieckConstant ≤ 8`, and the rectangular matrix Grothendieck inequality
`Real.rect_matrix_sdpVal_le_grothendieckConstant_mul_cutVal`.

## Main declarations

* `Matrix.cutVal`: classical `±1` cut supremum of a finite real matrix.
* `Matrix.sdpVal`: unit-sphere Hilbert-space SDP supremum of a finite real matrix.
* `Matrix.abs_sum_sum_mul_mul_le_cutVal`: multilinearity bound on `[-1, 1]`.
* `Matrix.sdpVal_eq_innerProductSup`: identification of `Matrix.sdpVal` with
  `Matrix.innerProductSup`.
* `Real.grothendieckConstant`: the real Grothendieck constant `K_G`.
* `Real.one_le_grothendieckConstant`, `Real.grothendieckConstant_le_eight`: `1 ≤ K_G ≤ 8`.
* `Real.rect_matrix_sdpVal_le_grothendieckConstant_mul_cutVal`: rectangular Grothendieck inequality.

## References

* Chris Jones, Giulio Malavolta, *The Grothendieck Constant is Strictly Larger than Davie-Reeds'
  Bound*, arXiv:2603.30039 (2026) (source licensed under CC BY 4.0).
-/

public section

open scoped RealInnerProductSpace

namespace Matrix

variable {m n : ℕ}

/-- The classical `±1` cut value of a finite real matrix `A`:
`sup { ∑ i, ∑ j, A i j * x i * y j | x i, y j ∈ {±1} }`. -/
@[expose] noncomputable def cutVal (A : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  sSup { r : ℝ | ∃ (x : Fin m → ℝ) (y : Fin n → ℝ),
    (∀ i, x i = 1 ∨ x i = -1) ∧ (∀ j, y j = 1 ∨ y j = -1) ∧
      ∑ i, ∑ j, A i j * x i * y j = r }

/-- Unfolding lemma for `Matrix.cutVal`. -/
theorem cutVal_def (A : Matrix (Fin m) (Fin n) ℝ) :
    A.cutVal = sSup { r : ℝ | ∃ (x : Fin m → ℝ) (y : Fin n → ℝ),
      (∀ i, x i = 1 ∨ x i = -1) ∧ (∀ j, y j = 1 ∨ y j = -1) ∧
        ∑ i, ∑ j, A i j * x i * y j = r } :=
  rfl

@[simp]
theorem cutVal_zero : (0 : Matrix (Fin m) (Fin n) ℝ).cutVal = 0 := by
  rw [cutVal_def]
  have hset : { r : ℝ | ∃ (x : Fin m → ℝ) (y : Fin n → ℝ),
      (∀ i, x i = 1 ∨ x i = -1) ∧ (∀ j, y j = 1 ∨ y j = -1) ∧
        ∑ i, ∑ j, (0 : Matrix (Fin m) (Fin n) ℝ) i j * x i * y j = r } = {0} := by
    ext r
    simp only [Matrix.zero_apply, zero_mul, Finset.sum_const_zero, Set.mem_ofPred_eq,
      Set.mem_singleton_iff]
    exact ⟨fun ⟨_, _, _, _, hr⟩ ↦ hr.symm,
      fun hr ↦ ⟨fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ Or.inl rfl, fun _ ↦ Or.inl rfl, hr.symm⟩⟩
  rw [hset, csSup_singleton]

/-- The set of `±1` cut values defining `A.cutVal` is nonempty. -/
theorem cutVal_set_nonempty (A : Matrix (Fin m) (Fin n) ℝ) :
    { r : ℝ | ∃ (x : Fin m → ℝ) (y : Fin n → ℝ),
      (∀ i, x i = 1 ∨ x i = -1) ∧ (∀ j, y j = 1 ∨ y j = -1) ∧
        ∑ i, ∑ j, A i j * x i * y j = r }.Nonempty :=
  ⟨_, fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ Or.inl rfl, fun _ ↦ Or.inl rfl, rfl⟩

private theorem abs_sum_sum_mul_mul_le_sum_abs (A : Matrix (Fin m) (Fin n) ℝ)
    {x : Fin m → ℝ} {y : Fin n → ℝ} (hx : ∀ i, |x i| ≤ 1) (hy : ∀ j, |y j| ≤ 1) :
    |∑ i, ∑ j, A i j * x i * y j| ≤ ∑ i, ∑ j, |A i j| := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun i _ ↦
    (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun j _ ↦ ?_
  rw [abs_mul, abs_mul]
  have h1 : |A i j| * |x i| ≤ |A i j| := mul_le_of_le_one_right (abs_nonneg _) (hx i)
  exact (mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (hy j)).trans h1

/-- The set of `±1` cut values defining `A.cutVal` is bounded above. -/
theorem bddAbove_cutVal_set (A : Matrix (Fin m) (Fin n) ℝ) :
    BddAbove { r : ℝ | ∃ (x : Fin m → ℝ) (y : Fin n → ℝ),
      (∀ i, x i = 1 ∨ x i = -1) ∧ (∀ j, y j = 1 ∨ y j = -1) ∧
        ∑ i, ∑ j, A i j * x i * y j = r } := by
  refine ⟨∑ i, ∑ j, |A i j|, ?_⟩
  rintro r ⟨x, y, hx, hy, rfl⟩
  have hx' : ∀ i, |x i| ≤ 1 := fun i ↦ by rcases hx i with h | h <;> simp [h]
  have hy' : ∀ j, |y j| ≤ 1 := fun j ↦ by rcases hy j with h | h <;> simp [h]
  exact (le_abs_self _).trans (abs_sum_sum_mul_mul_le_sum_abs A hx' hy')

/-- Any `±1` assignment achieves at most `A.cutVal`. -/
theorem sum_sum_mul_mul_le_cutVal (A : Matrix (Fin m) (Fin n) ℝ)
    {x : Fin m → ℝ} {y : Fin n → ℝ} (hx : ∀ i, x i = 1 ∨ x i = -1)
    (hy : ∀ j, y j = 1 ∨ y j = -1) :
    ∑ i, ∑ j, A i j * x i * y j ≤ A.cutVal :=
  le_csSup (bddAbove_cutVal_set A) ⟨x, y, hx, hy, rfl⟩

/-- By multilinearity on `[-1, 1]`, every pair of bounded vectors `|x i| ≤ 1, |y j| ≤ 1`
satisfies `|∑ i, ∑ j, A i j * x i * y j| ≤ A.cutVal`. -/
theorem abs_sum_sum_mul_mul_le_cutVal (A : Matrix (Fin m) (Fin n) ℝ)
    {x : Fin m → ℝ} {y : Fin n → ℝ} (hx : ∀ i, |x i| ≤ 1) (hy : ∀ j, |y j| ≤ 1) :
    |∑ i, ∑ j, A i j * x i * y j| ≤ A.cutVal := by
  have hupper : ∀ (u : Fin m → ℝ) (v : Fin n → ℝ),
      (∀ i, |u i| ≤ 1) → (∀ j, |v j| ≤ 1) → ∑ i, ∑ j, A i j * u i * v j ≤ A.cutVal := by
    intro u v hu hv
    let c : Fin m → ℝ := fun i ↦ ∑ j, A i j * v j
    let u' : Fin m → ℝ := fun i ↦ if 0 ≤ c i then 1 else -1
    have hu' : ∀ i, u' i = 1 ∨ u' i = -1 := fun i ↦ by
      by_cases hi : 0 ≤ c i <;> simp [u', hi]
    have h1 : ∑ i, ∑ j, A i j * u i * v j ≤ ∑ i, ∑ j, A i j * u' i * v j := by
      have hL : ∑ i, ∑ j, A i j * u i * v j = ∑ i, c i * u i :=
        Finset.sum_congr rfl fun i _ ↦ by
          simp only [c, Finset.sum_mul]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
      have hR : ∑ i, ∑ j, A i j * u' i * v j = ∑ i, c i * u' i :=
        Finset.sum_congr rfl fun i _ ↦ by
          simp only [c, Finset.sum_mul]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hL, hR]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      by_cases hi : 0 ≤ c i
      · simp only [u', hi, ↓reduceIte, mul_one]
        exact mul_le_of_le_one_right hi (le_trans (le_abs_self _) (hu i))
      · simp only [u', hi, ↓reduceIte, mul_neg, mul_one]
        have hneg : -u i ≤ 1 := neg_le.mp (neg_le_of_abs_le (hu i))
        nlinarith
    let d : Fin n → ℝ := fun j ↦ ∑ i, A i j * u' i
    let v' : Fin n → ℝ := fun j ↦ if 0 ≤ d j then 1 else -1
    have hv' : ∀ j, v' j = 1 ∨ v' j = -1 := fun j ↦ by
      by_cases hj : 0 ≤ d j <;> simp [v', hj]
    have h2 : ∑ i, ∑ j, A i j * u' i * v j ≤ ∑ i, ∑ j, A i j * u' i * v' j := by
      have hL : ∑ i, ∑ j, A i j * u' i * v j = ∑ j, d j * v j := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ ↦ by simp only [d, Finset.sum_mul]
      have hR : ∑ i, ∑ j, A i j * u' i * v' j = ∑ j, d j * v' j := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ ↦ by simp only [d, Finset.sum_mul]
      rw [hL, hR]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      by_cases hj : 0 ≤ d j
      · simp only [v', hj, ↓reduceIte, mul_one]
        exact mul_le_of_le_one_right hj (le_trans (le_abs_self _) (hv j))
      · simp only [v', hj, ↓reduceIte, mul_neg, mul_one]
        have hneg : -v j ≤ 1 := neg_le.mp (neg_le_of_abs_le (hv j))
        nlinarith
    exact h1.trans (h2.trans (sum_sum_mul_mul_le_cutVal A hu' hv'))
  refine abs_le.mpr ⟨?_, hupper x y hx hy⟩
  have hneg := hupper (fun i ↦ -x i) y (fun i ↦ by simpa using hx i) hy
  have hsum : ∑ i, ∑ j, A i j * (-x i) * y j = -(∑ i, ∑ j, A i j * x i * y j) := by
    simp [Finset.sum_neg_distrib]
  linarith

/-- The matrix cut value is always nonnegative. -/
theorem cutVal_nonneg (A : Matrix (Fin m) (Fin n) ℝ) : 0 ≤ A.cutVal := by
  simpa using abs_sum_sum_mul_mul_le_cutVal A (x := 0) (y := 0) (by simp) (by simp)

/-- The unit-sphere Hilbert-space SDP value of a finite real matrix `A`:
`sup { ∑ i, ∑ j, A i j * ⟪u i, v j⟫ | d ∈ ℕ, ‖u i‖ = 1, ‖v j‖ = 1 }`. -/
@[expose] noncomputable def sdpVal (A : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  sSup { r : ℝ | ∃ (d : ℕ) (u : Fin m → EuclideanSpace ℝ (Fin d))
    (v : Fin n → EuclideanSpace ℝ (Fin d)),
    (∀ i, ‖u i‖ = 1) ∧ (∀ j, ‖v j‖ = 1) ∧ (∑ i, ∑ j, A i j * ⟪u i, v j⟫) = r }

/-- The set of unit-sphere inner-product values defining `A.sdpVal` is nonempty. -/
theorem sdpVal_set_nonempty (A : Matrix (Fin m) (Fin n) ℝ) :
    { r : ℝ | ∃ (d : ℕ) (u : Fin m → EuclideanSpace ℝ (Fin d))
      (v : Fin n → EuclideanSpace ℝ (Fin d)),
      (∀ i, ‖u i‖ = 1) ∧ (∀ j, ‖v j‖ = 1) ∧ (∑ i, ∑ j, A i j * ⟪u i, v j⟫) = r }.Nonempty := by
  let e : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.basisFun (Fin 1) ℝ 0
  have he : ‖e‖ = 1 := (EuclideanSpace.basisFun (Fin 1) ℝ).norm_eq_one 0
  exact ⟨_, 1, fun _ ↦ e, fun _ ↦ e, fun _ ↦ he, fun _ ↦ he, rfl⟩

/-- The set of unit-sphere inner-product values defining `A.sdpVal` is bounded above. -/
theorem bddAbove_sdpVal_set (A : Matrix (Fin m) (Fin n) ℝ) :
    BddAbove { r : ℝ | ∃ (d : ℕ) (u : Fin m → EuclideanSpace ℝ (Fin d))
      (v : Fin n → EuclideanSpace ℝ (Fin d)),
      (∀ i, ‖u i‖ = 1) ∧ (∀ j, ‖v j‖ = 1) ∧ (∑ i, ∑ j, A i j * ⟪u i, v j⟫) = r } := by
  refine ⟨A.innerProductSup, ?_⟩
  rintro r ⟨d, u, v, hu, hv, rfl⟩
  exact (le_abs_self _).trans <|
    A.abs_sum_sum_mul_inner_le_innerProductSup (fun i ↦ (hu i).le) (fun j ↦ (hv j).le)

/-- `A.sdpVal` agrees with `A.innerProductSup`. -/
theorem sdpVal_eq_innerProductSup (A : Matrix (Fin m) (Fin n) ℝ) :
    A.sdpVal = A.innerProductSup := by
  refine le_antisymm (csSup_le (sdpVal_set_nonempty A) ?_) (innerProductSup_le_iff.2 ?_)
  · rintro r ⟨d, u, v, hu, hv, rfl⟩
    exact (le_abs_self _).trans <|
      A.abs_sum_sum_mul_inner_le_innerProductSup (fun i ↦ (hu i).le) (fun j ↦ (hv j).le)
  · intro u v hu hv
    set s := ∑ i, ∑ j, A i j * ⟪u i, v j⟫
    let σ : ℝ := if 0 ≤ s then 1 else -1
    have hσ : σ ^ 2 = 1 := by by_cases hs : 0 ≤ s <;> simp [σ, hs]
    let k : ℕ := Fintype.card (Fin m ⊕ Fin n)
    let e : Fin k ≃ (Fin m ⊕ Fin n) := (Fintype.equivFin (Fin m ⊕ Fin n)).symm
    let u' : Fin m → EuclideanSpace ℝ (Fin (k + 2)) := fun i ↦ WithLp.toLp 2 fun r : Fin (k + 2) ↦
      if h : r.val < k then σ * u i (e ⟨r.val, h⟩)
      else if r.val = k then √(1 - ‖u i‖ ^ 2)
      else 0
    let v' : Fin n → EuclideanSpace ℝ (Fin (k + 2)) := fun j ↦ WithLp.toLp 2 fun r : Fin (k + 2) ↦
      if h : r.val < k then v j (e ⟨r.val, h⟩)
      else if r.val = k + 1 then √(1 - ‖v j‖ ^ 2)
      else 0
    have hsum_split : ∀ f : Fin (k + 2) → ℝ,
        ∑ r : Fin (k + 2), f r = (∑ r : Fin k, f r.castSucc.castSucc) +
          f ⟨k, by omega⟩ + f ⟨k + 1, by omega⟩ := fun f ↦ by
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
      rfl
    have hu'_norm : ∀ i, ‖u' i‖ = 1 := fun i ↦ by
      rw [EuclideanSpace.norm_eq]
      have hsq : ∑ r : Fin (k + 2), ‖u' i r‖ ^ 2 = 1 := by
        simp only [Real.norm_eq_abs, sq_abs]
        rw [hsum_split]
        have h0 : ∑ r : Fin k, (u' i r.castSucc.castSucc) ^ 2 = ‖u i‖ ^ 2 := by
          have hk : ∑ r : Fin k, (u' i r.castSucc.castSucc) ^ 2 =
              ∑ r : Fin k, (u i (e r)) ^ 2 := by
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            simp only [u', Fin.val_castSucc, r.isLt, ↓reduceDIte, mul_pow, hσ, one_mul]
          rw [hk, Fintype.sum_equiv e _ (fun a ↦ (u i a) ^ 2) (fun _ ↦ rfl),
            EuclideanSpace.real_norm_sq_eq]
        have hk1 : (u' i ⟨k, by omega⟩) ^ 2 = 1 - ‖u i‖ ^ 2 := by
          simp only [u', Nat.lt_irrefl, ↓reduceDIte]
          exact Real.sq_sqrt (sub_nonneg.2 ((sq_le_one_iff₀ (norm_nonneg _)).2 (hu i)))
        have hk2 : (u' i ⟨k + 1, by omega⟩) ^ 2 = 0 := by
          simp [u', show ¬(k + 1 < k) by omega]
        rw [h0, hk1, hk2]
        ring
      rw [hsq, Real.sqrt_one]
    have hv'_norm : ∀ j, ‖v' j‖ = 1 := fun j ↦ by
      rw [EuclideanSpace.norm_eq]
      have hsq : ∑ r : Fin (k + 2), ‖v' j r‖ ^ 2 = 1 := by
        simp only [Real.norm_eq_abs, sq_abs]
        rw [hsum_split]
        have h0 : ∑ r : Fin k, (v' j r.castSucc.castSucc) ^ 2 = ‖v j‖ ^ 2 := by
          have hk : ∑ r : Fin k, (v' j r.castSucc.castSucc) ^ 2 =
              ∑ r : Fin k, (v j (e r)) ^ 2 := by
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            simp only [v', Fin.val_castSucc, r.isLt, ↓reduceDIte]
          rw [hk, Fintype.sum_equiv e _ (fun a ↦ (v j a) ^ 2) (fun _ ↦ rfl),
            EuclideanSpace.real_norm_sq_eq]
        have hk1 : (v' j ⟨k, by omega⟩) ^ 2 = 0 := by
          simp [v']
        have hk2 : (v' j ⟨k + 1, by omega⟩) ^ 2 = 1 - ‖v j‖ ^ 2 := by
          simp only [v', show ¬(k + 1 < k) by omega, ↓reduceDIte]
          exact Real.sq_sqrt (sub_nonneg.2 ((sq_le_one_iff₀ (norm_nonneg _)).2 (hv j)))
        rw [h0, hk1, hk2]
        ring
      rw [hsq, Real.sqrt_one]
    have hinner : ∀ i j, ⟪u' i, v' j⟫ = σ * ⟪u i, v j⟫ := fun i j ↦ by
      rw [PiLp.inner_apply]
      simp only [RCLike.inner_apply, conj_trivial]
      rw [hsum_split]
      have h0 : ∑ r : Fin k, v' j r.castSucc.castSucc * u' i r.castSucc.castSucc =
          σ * ⟪u i, v j⟫ := by
        have hk : ∑ r : Fin k, v' j r.castSucc.castSucc * u' i r.castSucc.castSucc =
            σ * ∑ r : Fin k, v j (e r) * u i (e r) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          simp only [u', v', Fin.val_castSucc, r.isLt, ↓reduceDIte]
          ring
        rw [hk, Fintype.sum_equiv e _ (fun a ↦ v j a * u i a) (fun _ ↦ rfl), PiLp.inner_apply]
        simp [RCLike.inner_apply, conj_trivial]
      have hk1 : v' j ⟨k, by omega⟩ * u' i ⟨k, by omega⟩ = 0 := by
        simp [v']
      have hk2 : v' j ⟨k + 1, by omega⟩ * u' i ⟨k + 1, by omega⟩ = 0 := by
        simp [u', show ¬(k + 1 < k) by omega]
      rw [h0, hk1, hk2, add_zero, add_zero]
    have hsum_eq : ∑ i, ∑ j, A i j * ⟪u' i, v' j⟫ = |s| := by
      have hmul : ∑ i, ∑ j, A i j * ⟪u' i, v' j⟫ = σ * s := by
        simp only [s, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hinner i j]
        ring
      rw [hmul]
      by_cases hs : 0 ≤ s
      · simp [σ, hs, abs_of_nonneg hs]
      · simp [σ, hs, abs_of_neg (lt_of_not_ge hs)]
    exact hsum_eq ▸ le_csSup (bddAbove_sdpVal_set A) ⟨k + 2, u', v', hu'_norm, hv'_norm, rfl⟩

/-- Grothendieck's inequality with constant `8` for `Matrix.sdpVal`. -/
theorem sdpVal_le_eight_mul_cutVal (A : Matrix (Fin m) (Fin n) ℝ) :
    A.sdpVal ≤ 8 * A.cutVal := by
  rw [sdpVal_eq_innerProductSup]
  exact A.innerProductSup_le_eight_mul fun s t hs ht ↦ A.abs_sum_sum_mul_mul_le_cutVal hs ht

/-- The matrix SDP value is always nonnegative. -/
theorem sdpVal_nonneg (A : Matrix (Fin m) (Fin n) ℝ) : 0 ≤ A.sdpVal := by
  rw [sdpVal_eq_innerProductSup]
  exact A.innerProductSup_nonneg

/-- Any matrix with `A.cutVal = 0` has `A.sdpVal = 0`. -/
theorem sdpVal_eq_zero_of_cutVal_eq_zero (A : Matrix (Fin m) (Fin n) ℝ) (h : A.cutVal = 0) :
    A.sdpVal = 0 := by
  have h1 := A.sdpVal_le_eight_mul_cutVal
  have h2 := A.sdpVal_nonneg
  linarith

end Matrix

namespace Real

open Matrix

/-- The real Grothendieck constant `K_G`, defined as the supremum over all `n ∈ ℕ` and
`A : Matrix (Fin n) (Fin n) ℝ` with `A.cutVal > 0` of `A.sdpVal / A.cutVal`. -/
@[expose] noncomputable def grothendieckConstant : ℝ :=
  sSup { r : ℝ | ∃ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ),
    0 < A.cutVal ∧ r = A.sdpVal / A.cutVal }

private theorem one_mem_grothendieckConstant_set :
    (1 : ℝ) ∈ { r : ℝ | ∃ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ),
      0 < A.cutVal ∧ r = A.sdpVal / A.cutVal } := by
  let A : Matrix (Fin 1) (Fin 1) ℝ := 1
  have hcut : A.cutVal = 1 := by
    refine le_antisymm (csSup_le (Matrix.cutVal_set_nonempty A) ?_) ?_
    · rintro r ⟨x, y, hx, hy, rfl⟩
      simp only [A, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
        Matrix.one_apply_eq, one_mul]
      rcases hx 0 with h1 | h1 <;> rcases hy 0 with h2 | h2 <;> norm_num [h1, h2]
    · simpa [A] using A.sum_sum_mul_mul_le_cutVal (x := fun _ ↦ 1) (y := fun _ ↦ 1)
        (fun _ ↦ Or.inl rfl) (fun _ ↦ Or.inl rfl)
  have hsdp : A.sdpVal = 1 := by
    refine le_antisymm ?_ ?_
    · rw [Matrix.sdpVal_eq_innerProductSup]
      exact (A.innerProductSup_le_sum_sum_abs).trans_eq (by simp [A])
    · let e : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.basisFun (Fin 1) ℝ 0
      have he : ‖e‖ = 1 := (EuclideanSpace.basisFun (Fin 1) ℝ).norm_eq_one 0
      have h : (∑ i : Fin 1, ∑ j : Fin 1, A i j * ⟪e, e⟫) ≤ A.sdpVal :=
        le_csSup (Matrix.bddAbove_sdpVal_set A)
          ⟨1, fun _ ↦ e, fun _ ↦ e, fun _ ↦ he, fun _ ↦ he, rfl⟩
      simpa [A, real_inner_self_eq_norm_sq, he] using h
  exact ⟨1, A, by linarith, by rw [hsdp, hcut, div_one]⟩

/-- The set of ratios `A.sdpVal / A.cutVal` defining `grothendieckConstant` is nonempty. -/
theorem grothendieckConstant_set_nonempty :
    { r : ℝ | ∃ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ),
      0 < A.cutVal ∧ r = A.sdpVal / A.cutVal }.Nonempty :=
  ⟨1, one_mem_grothendieckConstant_set⟩

private theorem bddAbove_grothendieckConstant_set :
    BddAbove { r : ℝ | ∃ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ),
      0 < A.cutVal ∧ r = A.sdpVal / A.cutVal } := by
  refine ⟨8, ?_⟩
  rintro r ⟨n, A, hcut, rfl⟩
  exact (div_le_iff₀ hcut).2 A.sdpVal_le_eight_mul_cutVal

/-- The real Grothendieck constant satisfies `1 ≤ K_G`. -/
theorem one_le_grothendieckConstant : 1 ≤ grothendieckConstant :=
  le_csSup bddAbove_grothendieckConstant_set one_mem_grothendieckConstant_set

/-- The real Grothendieck constant satisfies `K_G ≤ 8`. -/
theorem grothendieckConstant_le_eight : grothendieckConstant ≤ 8 :=
  csSup_le grothendieckConstant_set_nonempty fun _r ⟨_, A, hcut, hr⟩ ↦
    hr ▸ (div_le_iff₀ hcut).2 A.sdpVal_le_eight_mul_cutVal

/-- For every square real matrix `A`, `A.sdpVal ≤ grothendieckConstant * A.cutVal`. -/
theorem matrix_sdpVal_le_grothendieckConstant_mul_cutVal {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    A.sdpVal ≤ grothendieckConstant * A.cutVal := by
  rcases eq_or_lt_of_le A.cutVal_nonneg with h0 | hpos
  · rw [A.sdpVal_eq_zero_of_cutVal_eq_zero h0.symm, ← h0, mul_zero]
  · rw [← div_le_iff₀ hpos]
    exact le_csSup bddAbove_grothendieckConstant_set ⟨n, A, hpos, rfl⟩

private theorem sum_fin_dite_eq {N k : ℕ} (hk : k ≤ N) (f : Fin k → ℝ) :
    (∑ i : Fin N, if hi : i.val < k then f ⟨i.val, hi⟩ else 0) = ∑ i : Fin k, f i := by
  let g : Fin N → ℝ := fun i ↦ if hi : i.val < k then f ⟨i.val, hi⟩ else 0
  have h1 : ∑ i : Fin N, g i = ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ i.val < k), g i := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : i.val < k <;> simp [g, hi]
  rw [h1]
  refine Finset.sum_bij (fun i hi ↦ ⟨i.val, (Finset.mem_filter.1 hi).2⟩)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
    (fun j _ ↦ ⟨⟨j.val, lt_of_lt_of_le j.isLt hk⟩,
      Finset.mem_filter.2 ⟨Finset.mem_univ _, j.isLt⟩, rfl⟩)
    (fun i hi ↦ by simp [g, (Finset.mem_filter.1 hi).2])

/-- Rectangular Grothendieck inequality: for any `m × r` real matrix `M`,
`M.sdpVal ≤ grothendieckConstant * M.cutVal`. -/
theorem rect_matrix_sdpVal_le_grothendieckConstant_mul_cutVal {m r : ℕ}
    (M : Matrix (Fin m) (Fin r) ℝ) :
    M.sdpVal ≤ grothendieckConstant * M.cutVal := by
  let N := max m r
  let M' : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun i j : Fin N ↦
    if hi : i.val < m then if hj : j.val < r then M ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0 else 0
  have hm : m ≤ N := le_max_left m r
  have hr : r ≤ N := le_max_right m r
  have hcut : M'.cutVal ≤ M.cutVal := by
    refine csSup_le (Matrix.cutVal_set_nonempty M') ?_
    rintro t ⟨x, y, hx, hy, rfl⟩
    let x' : Fin m → ℝ := fun i ↦ x ⟨i.val, lt_of_lt_of_le i.isLt hm⟩
    let y' : Fin r → ℝ := fun j ↦ y ⟨j.val, lt_of_lt_of_le j.isLt hr⟩
    have hsum : ∑ i : Fin N, ∑ j : Fin N, M' i j * x i * y j =
        ∑ i : Fin m, ∑ j : Fin r, M i j * x' i * y' j := by
      have h1 : ∀ i : Fin N, (∑ j : Fin N, M' i j * x i * y j) =
          if hi : i.val < m then ∑ j : Fin r, M ⟨i.val, hi⟩ j * x i * y' j else 0 := by
        intro i
        by_cases hi : i.val < m
        · simp only [hi, ↓reduceDIte]
          have hsub : ∀ j : Fin N, M' i j * x i * y j =
              if hj : j.val < r then M ⟨i.val, hi⟩ ⟨j.val, hj⟩ * x i * y' ⟨j.val, hj⟩ else 0 := by
            intro j
            by_cases hj : j.val < r <;> simp [M', hi, hj, y']
          simp_rw [hsub]
          exact sum_fin_dite_eq hr (fun j : Fin r ↦ M ⟨i.val, hi⟩ j * x i * y' j)
        · simp [M', hi]
      simp_rw [h1]
      exact sum_fin_dite_eq hm (fun i : Fin m ↦ ∑ j : Fin r, M i j * x' i * y' j)
    rw [hsum]
    exact M.sum_sum_mul_mul_le_cutVal (fun i ↦ hx _) (fun j ↦ hy _)
  have hsdp : M.sdpVal ≤ M'.sdpVal := by
    refine csSup_le (Matrix.sdpVal_set_nonempty M) ?_
    rintro t ⟨d, u, v, hu, hv, rfl⟩
    let e0 : EuclideanSpace ℝ (Fin (d + 1)) := EuclideanSpace.basisFun (Fin (d + 1)) ℝ 0
    have he0 : ‖e0‖ = 1 := (EuclideanSpace.basisFun (Fin (d + 1)) ℝ).norm_eq_one 0
    let emb : EuclideanSpace ℝ (Fin d) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + 1)) :=
      { toFun := fun w ↦ WithLp.toLp 2 fun k : Fin (d + 1) ↦
          if hk : k.val < d then w ⟨k.val, hk⟩ else 0
        map_add' := fun w₁ w₂ ↦ by ext k; by_cases hk : k.val < d <;> simp [hk]
        map_smul' := fun a w ↦ by ext k; by_cases hk : k.val < d <;> simp [hk]
        norm_map' := fun w ↦ by
          rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_castSucc]
          simp }
    let u' : Fin N → EuclideanSpace ℝ (Fin (d + 1)) := fun i ↦
      if hi : i.val < m then emb (u ⟨i.val, hi⟩) else e0
    let v' : Fin N → EuclideanSpace ℝ (Fin (d + 1)) := fun j ↦
      if hj : j.val < r then emb (v ⟨j.val, hj⟩) else e0
    have hu' : ∀ i, ‖u' i‖ = 1 := fun i ↦ by
      by_cases hi : i.val < m
      · simp [u', hi, emb.norm_map, hu]
      · simp [u', hi, he0]
    have hv' : ∀ j, ‖v' j‖ = 1 := fun j ↦ by
      by_cases hj : j.val < r
      · simp [v', hj, emb.norm_map, hv]
      · simp [v', hj, he0]
    have hsum : (∑ i : Fin N, ∑ j : Fin N, M' i j * ⟪u' i, v' j⟫) =
        ∑ i : Fin m, ∑ j : Fin r, M i j * ⟪u i, v j⟫ := by
      have h1 : ∀ i : Fin N, (∑ j : Fin N, M' i j * ⟪u' i, v' j⟫) =
          if hi : i.val < m then ∑ j : Fin r, M ⟨i.val, hi⟩ j * ⟪u ⟨i.val, hi⟩, v j⟫ else 0 := by
        intro i
        by_cases hi : i.val < m
        · simp only [hi, ↓reduceDIte]
          have hsub : ∀ j : Fin N,
              M' i j * ⟪u' i, v' j⟫ =
                if hj : j.val < r then M ⟨i.val, hi⟩ ⟨j.val, hj⟩ * ⟪u ⟨i.val, hi⟩, v ⟨j.val,
                  hj⟩⟫ else 0 := by
            intro j
            by_cases hj : j.val < r
            · simp [M', u', v', hi, hj, emb.inner_map_map]
            · simp [M', hi, hj]
          simp_rw [hsub]
          exact sum_fin_dite_eq hr (fun j : Fin r ↦ M ⟨i.val, hi⟩ j * ⟪u ⟨i.val, hi⟩, v j⟫)
        · simp [M', hi]
      simp_rw [h1]
      exact sum_fin_dite_eq hm (fun i : Fin m ↦ ∑ j : Fin r, M i j * ⟪u i, v j⟫)
    rw [← hsum]
    exact le_csSup (Matrix.bddAbove_sdpVal_set M') ⟨d + 1, u', v', hu', hv', rfl⟩
  exact hsdp.trans ((matrix_sdpVal_le_grothendieckConstant_mul_cutVal M').trans
    (mul_le_mul_of_nonneg_left hcut (zero_le_one.trans one_le_grothendieckConstant)))

end Real
