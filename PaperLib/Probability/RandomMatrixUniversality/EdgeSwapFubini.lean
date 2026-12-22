module

public import PaperLib.Probability.RandomMatrixUniversality.EdgeGaussModel
public import PaperLib.Probability.RandomMatrix.EdgeSwapBounds

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Fubini 3rd-Order Decoupling, Stability Transfer, and Borel Good-Rest Sets

Probabilistic and measure-theoretic complements to `EdgeSwapBounds` for the single-step
generalized Wigner edge Green-function comparison:

1. **Resolvent stability transfer** (`norm_resolvent_sub_le_of_elementary`): `≤ 32 * |r|` block
   entry perturbation bound under an elementary perturbation supported on `{a, b}` (`‖B‖_∞ ≤ 1`).
2. **Deterministic worst-case and exact two-step Fubini bounds for `swapLeadRe` / `swapLeadIm`**:
   - `abs_swapLead_le_of_entry_bound`: pointwise bound `≤ C * N * M_A ^ 2 / η` from entry bounds.
   - `abs_integral_swapLead_le`: exact two-step Fubini expectation bound under `E.piMeas`, killing
     all centered random entries in rows `a` and `b` and leaving only deterministic
     `v_a k = (E.B + E.M₂) k a` and `v_b l = (E.B + E.M₂) l b` via `‖(A⁽ᵃᵇ⁾ - z)⁻¹‖ ≤ 1 / η`.
3. **Borel-measurable 1- and 2-coordinate good-rest events** (`goodRest1`, `goodRest2`):
   witness extraction, measurability, and Chebyshev complement bounds
   `μ.real (goodRest)ᶜ ≤ 2 * μ.real Sᶜ`.
-/

noncomputable section

open Complex Finset Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open PaperLib.Probability.RandomMatrix
open scoped BigOperators ComplexConjugate ContDiff ENNReal Matrix Matrix.Norms.L2Operator NNReal
  Topology

namespace ProbabilityTheory

public section

/-! ### Section 1: Resolvent Stability Transfer and Worst-Case `swapLead` Bound -/

/-- Block resolvent transfer under an elementary perturbation supported on `{a, b}`: if
`‖(A - z • 1)⁻¹ i j‖ ≤ 2` on `{a, b}`, `‖B i j‖ ≤ 1`, and `|r| ≤ 1 / 16`, then
`‖((A + r • B) - z • 1)⁻¹ i j - (A - z • 1)⁻¹ i j‖ ≤ 32 * |r|` on `{a, b}`. -/
theorem norm_resolvent_sub_le_of_elementary {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) (a b : n)
    (hBsupp : ∀ i j : n, B i j ≠ 0 → (i = a ∨ i = b) ∧ (j = a ∨ j = b))
    (hBnorm : ∀ i j : n, ‖B i j‖ ≤ 1)
    {z : ℂ} (hz : z.im ≠ 0)
    (hG0 : ∀ i ∈ ({a, b} : Finset n), ∀ j ∈ ({a, b} : Finset n),
      ‖(A - z • 1)⁻¹ i j‖ ≤ 2)
    {r : ℝ} (hr : |r| ≤ 1 / 16) :
    ∀ i ∈ ({a, b} : Finset n), ∀ j ∈ ({a, b} : Finset n),
      ‖((A + r • B) - z • 1)⁻¹ i j - (A - z • 1)⁻¹ i j‖ ≤ 32 * |r| := by
  have hAr : (A + r • B).IsHermitian := by
    have hrB : (r • B).IsHermitian := by
      ext i j; simp [Matrix.conjTranspose_apply, Complex.real_smul, hB.apply]
    exact hA.add hrB
  set G0 := (A - z • 1)⁻¹
  set Gr := (A + r • B - z • 1)⁻¹
  have hGr_bd : ∀ i ∈ ({a, b} : Finset n), ∀ j ∈ ({a, b} : Finset n), ‖Gr i j‖ ≤ 4 := by
    have h := norm_perturbedResolvent_block_le_of_elementary hA hB a b hBsupp hBnorm hz
      (by simpa [Matrix.perturbedResolvent_def] using hG0) hr
    simpa [Matrix.perturbedResolvent_def, Gr] using h
  have hu0 := (Matrix.isUnit_iff_isUnit_det _).mp
    (hA.isUnit_sub_smul_one_of_im_ne_zero (by simpa using hz))
  have hur := (Matrix.isUnit_iff_isUnit_det _).mp
    (hAr.isUnit_sub_smul_one_of_im_ne_zero (by simpa using hz))
  have hdiff : Gr - G0 = -((r : ℂ) • (G0 * B * Gr)) := by
    have h1 : G0 * (A - z • 1) = 1 := Matrix.nonsing_inv_mul _ hu0
    have h2 : (A + r • B - z • 1) * Gr = 1 := Matrix.mul_nonsing_inv _ hur
    have hrB : r • B = (r : ℂ) • B := by ext i j; simp [Complex.real_smul]
    have h3 : Gr = G0 - (r : ℂ) • (G0 * B * Gr) := by
      calc Gr = 1 * Gr := (Matrix.one_mul _).symm
        _ = G0 * (A - z • 1) * Gr := by rw [h1]
        _ = G0 * ((A + r • B - z • 1) - (r : ℂ) • B) * Gr := by congr 2; rw [hrB]; abel
        _ = G0 * ((A + r • B - z • 1) * Gr) - (r : ℂ) • (G0 * B * Gr) := by
              simp [mul_sub, sub_mul, Matrix.mul_assoc]
        _ = G0 - (r : ℂ) • (G0 * B * Gr) := by rw [h2, Matrix.mul_one]
    conv_lhs => rw [h3]
    abel
  set S : Finset n := {a, b}
  have hcard : S.card ≤ 2 := Finset.card_le_two
  intro i hi j hj
  have hentry := congrFun (congrFun hdiff i) j
  simp only [Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul] at hentry
  rw [hentry, norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg r)
  rw [Matrix.mul_assoc, Matrix.mul_apply]
  have hrow : ∑ k : n, G0 i k * (B * Gr) k j = ∑ k ∈ S, G0 i k * (B * Gr) k j := by
    refine (Finset.sum_subset (Finset.subset_univ S) fun k _ hk ↦ ?_).symm
    have hBk : (B * Gr) k j = 0 := by
      rw [Matrix.mul_apply]
      exact Finset.sum_eq_zero fun l _ ↦ by
        by_cases hBkl : B k l = 0
        · simp [hBkl]
        · exfalso; simp only [S, Finset.mem_insert, Finset.mem_singleton] at hk
          exact hk (hBsupp k l hBkl).1
    rw [hBk, mul_zero]
  rw [hrow]
  refine (norm_sum_le S _).trans ?_
  calc ∑ k ∈ S, ‖G0 i k * (B * Gr) k j‖
      ≤ ∑ _k ∈ S, (2 * (2 * 4) : ℝ) := by
        refine Finset.sum_le_sum fun k hk ↦ ?_
        rw [norm_mul]
        refine mul_le_mul (hG0 i hi k hk) ?_ (norm_nonneg _) (by norm_num)
        rw [Matrix.mul_apply]
        have hcol : ∑ l : n, B k l * Gr l j = ∑ l ∈ S, B k l * Gr l j := by
          refine (Finset.sum_subset (Finset.subset_univ S) fun l _ hl ↦ ?_).symm
          by_cases hBkl : B k l = 0
          · simp [hBkl]
          · exfalso; simp only [S, Finset.mem_insert, Finset.mem_singleton] at hl
            exact hl (hBsupp k l hBkl).2
        rw [hcol]
        refine (norm_sum_le S _).trans ?_
        calc ∑ l ∈ S, ‖B k l * Gr l j‖
            ≤ ∑ _l ∈ S, (4 : ℝ) := Finset.sum_le_sum fun l hl ↦ by
              rw [norm_mul]
              exact (mul_le_mul (hBnorm k l) (hGr_bd l hl j hj) (norm_nonneg _) zero_le_one).trans
                (by norm_num)
          _ = (S.card : ℝ) * 4 := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ 2 * 4 := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by norm_num)
    _ = (S.card : ℝ) * 16 := by rw [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ 2 * 16 := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by norm_num)
    _ = 32 := by norm_num

private lemma norm_star_dotProduct_inv_mulVec_le {m : Type*} [Fintype m] [DecidableEq m]
    {M : Matrix m m ℂ} (hM : M.IsHermitian) {z : ℂ} (hz : 0 < z.im) (u v : m → ℂ) :
    ‖star u ⬝ᵥ ((M - z • 1)⁻¹ *ᵥ v)‖ ≤
      Real.sqrt (∑ k : m, ‖u k‖ ^ 2) * Real.sqrt (∑ l : m, ‖v l‖ ^ 2) / z.im := by
  let eu : EuclideanSpace ℂ m := WithLp.toLp 2 u
  let ev : EuclideanSpace ℂ m := WithLp.toLp 2 v
  let R : Matrix m m ℂ := (M - z • 1)⁻¹
  have hinner : star u ⬝ᵥ (R *ᵥ v) = @inner ℂ _ _ eu (Matrix.toEuclideanCLM (n := m) (𝕜 := ℂ) R ev)
      := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [eu, ev, Matrix.ofLp_toEuclideanCLM, dotProduct, Pi.star_apply, Complex.star_def]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mul_comm]
  have hcs : ‖star u ⬝ᵥ (R *ᵥ v)‖ ≤
      ‖eu‖ * ‖Matrix.toEuclideanCLM (n := m) (𝕜 := ℂ) R ev‖ := by
    rw [hinner]
    exact norm_inner_le_norm eu (Matrix.toEuclideanCLM (n := m) (𝕜 := ℂ) R ev)
  have hR_op : ‖R‖ ≤ (z.im)⁻¹ := by
    have h := hM.l2_opNorm_inv_sub_smul_one_le (z := z) (by simpa using hz.ne')
    simpa [R, abs_of_pos hz] using h
  have hRev : ‖Matrix.toEuclideanCLM (n := m) (𝕜 := ℂ) R ev‖ ≤ (z.im)⁻¹ * ‖ev‖ := by
    have h1 := (Matrix.toEuclideanCLM (n := m) (𝕜 := ℂ) R).le_opNorm ev
    rw [Matrix.l2_opNorm_toEuclideanCLM] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right hR_op (norm_nonneg ev))
  have heu : ‖eu‖ = Real.sqrt (∑ k : m, ‖u k‖ ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg eu), EuclideanSpace.norm_sq_eq]
  have hev : ‖ev‖ = Real.sqrt (∑ l : m, ‖v l‖ ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg ev), EuclideanSpace.norm_sq_eq]
  calc ‖star u ⬝ᵥ (R *ᵥ v)‖
      ≤ ‖eu‖ * ((z.im)⁻¹ * ‖ev‖) := hcs.trans (mul_le_mul_of_nonneg_left hRev (norm_nonneg eu))
    _ = Real.sqrt (∑ k : m, ‖u k‖ ^ 2) * Real.sqrt (∑ l : m, ‖v l‖ ^ 2) / z.im := by
        rw [heu, hev, div_eq_mul_inv]; ring

/-- Worst-case deterministic entrywise bound on `swapLeadRe` and `swapLeadIm`. -/
theorem abs_swapLead_le_of_entry_bound {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) (E₁ E₂ : ℝ) {η : ℝ} (hη : 0 < η) (a b : n)
    (c₁ c₂ : ℂ) {M_A : ℝ} (_hMA : 0 ≤ M_A) (hA_bd : ∀ i j : n, ‖A i j‖ ≤ M_A) :
    |swapLeadRe A E₁ E₂ η a b c₁ c₂| ≤
      edgeCutoffDerivMax * (‖c₁‖ + ‖c₂‖) * ((Fintype.card n : ℝ) * M_A ^ 2 / η) ∧
    |swapLeadIm A E₁ E₂ η a b c₁ c₂| ≤
      edgeCutoffDerivMax * (‖c₁‖ + ‖c₂‖) * ((Fintype.card n : ℝ) * M_A ^ 2 / η) := by
  have hQ_bd (E : ℝ) (p q : n) :
      ‖swapQuad A ((E : ℂ) + (η : ℂ) * I) p q‖ ≤ (Fintype.card n : ℝ) * M_A ^ 2 / η := by
    set z : ℂ := (E : ℂ) + (η : ℂ) * I
    have hz : 0 < z.im := by simp [z, hη]
    let u : {x : n // x ≠ p ∧ x ≠ q} → ℂ := fun k ↦ A k.val p
    let v : {x : n // x ≠ p ∧ x ≠ q} → ℂ := fun l ↦ A l.val q
    have hq_eq : swapQuad A z p q = star u ⬝ᵥ ((twoMinor A p q - z • 1)⁻¹ *ᵥ v) := by
      rw [swapQuad_def, dotProduct]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      have hstar : star (u k) = A p k.val := hA.apply p k.val
      rw [Pi.star_apply, hstar]; ring
    have hu_sq : ∑ k : {x : n // x ≠ p ∧ x ≠ q}, ‖u k‖ ^ 2 ≤ (Fintype.card n : ℝ) * M_A ^ 2 := by
      calc ∑ k : {x : n // x ≠ p ∧ x ≠ q}, ‖u k‖ ^ 2
          ≤ ∑ _k : {x : n // x ≠ p ∧ x ≠ q}, M_A ^ 2 :=
            Finset.sum_le_sum fun k _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hA_bd k.val p) 2
        _ = (Fintype.card {x : n // x ≠ p ∧ x ≠ q} : ℝ) * M_A ^ 2 := by simp
        _ ≤ (Fintype.card n : ℝ) * M_A ^ 2 := mul_le_mul_of_nonneg_right
            (Nat.cast_le.mpr (Fintype.card_subtype_le _)) (sq_nonneg _)
    have hv_sq : ∑ l : {x : n // x ≠ p ∧ x ≠ q}, ‖v l‖ ^ 2 ≤ (Fintype.card n : ℝ) * M_A ^ 2 := by
      calc ∑ l : {x : n // x ≠ p ∧ x ≠ q}, ‖v l‖ ^ 2
          ≤ ∑ _l : {x : n // x ≠ p ∧ x ≠ q}, M_A ^ 2 :=
            Finset.sum_le_sum fun l _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hA_bd l.val q) 2
        _ = (Fintype.card {x : n // x ≠ p ∧ x ≠ q} : ℝ) * M_A ^ 2 := by simp
        _ ≤ (Fintype.card n : ℝ) * M_A ^ 2 := mul_le_mul_of_nonneg_right
            (Nat.cast_le.mpr (Fintype.card_subtype_le _)) (sq_nonneg _)
    rw [hq_eq]
    have h1 := norm_star_dotProduct_inv_mulVec_le (isHermitian_twoMinor hA p q) hz u v
    have hzim : z.im = η := by simp [z]
    rw [hzim] at h1
    refine h1.trans (div_le_div_of_nonneg_right ?_ hη.le)
    calc Real.sqrt (∑ k, ‖u k‖ ^ 2) * Real.sqrt (∑ l, ‖v l‖ ^ 2)
        ≤ Real.sqrt ((Fintype.card n : ℝ) * M_A ^ 2) *
            Real.sqrt ((Fintype.card n : ℝ) * M_A ^ 2) :=
          mul_le_mul (Real.sqrt_le_sqrt hu_sq) (Real.sqrt_le_sqrt hv_sq)
            (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      _ = (Fintype.card n : ℝ) * M_A ^ 2 := Real.mul_self_sqrt (by positivity)
  have hφ' := (abs_iteratedDeriv_edgeCutoff_le (smoothedCount (twoMinor A a b) E₁ E₂ η)).1
  have h2pi : 2 / Real.pi ≤ 1 := (div_le_one Real.pi_pos).mpr Real.two_le_pi
  have hMpos : 0 ≤ edgeCutoffDerivMax := edgeCutoffDerivMax_pos.le
  set B : ℝ := (Fintype.card n : ℝ) * M_A ^ 2 / η
  have hBnn : 0 ≤ B := by positivity
  refine ⟨?_, ?_⟩
  · rw [swapLeadRe_def, abs_mul, abs_mul, abs_neg, abs_of_pos (one_div_pos.mpr Real.pi_pos)]
    have hdiff : |(c₂ * (swapQuad A ((E₂ : ℂ) + (η : ℂ) * I) b a +
          swapQuad A ((E₂ : ℂ) + (η : ℂ) * I) a b)).im -
        (c₁ * (swapQuad A ((E₁ : ℂ) + (η : ℂ) * I) b a +
          swapQuad A ((E₁ : ℂ) + (η : ℂ) * I) a b)).im| ≤
        2 * (‖c₁‖ + ‖c₂‖) * B := by
      have hE (E : ℝ) (c : ℂ) : |(c * (swapQuad A ((E : ℂ) + (η : ℂ) * I) b a +
            swapQuad A ((E : ℂ) + (η : ℂ) * I) a b)).im| ≤ 2 * ‖c‖ * B := by
        calc _ ≤ ‖c * (swapQuad A ((E : ℂ) + (η : ℂ) * I) b a +
                swapQuad A ((E : ℂ) + (η : ℂ) * I) a b)‖ := Complex.abs_im_le_norm _
          _ = ‖c‖ * ‖swapQuad A ((E : ℂ) + (η : ℂ) * I) b a +
                swapQuad A ((E : ℂ) + (η : ℂ) * I) a b‖ := norm_mul _ _
          _ ≤ ‖c‖ * (B + B) := mul_le_mul_of_nonneg_left
                ((norm_add_le _ _).trans (add_le_add (hQ_bd E b a) (hQ_bd E a b))) (norm_nonneg c)
          _ = 2 * ‖c‖ * B := by ring
      exact (abs_sub _ _).trans (by linarith [hE E₂ c₂, hE E₁ c₁])
    calc _ ≤ (1 / Real.pi) * edgeCutoffDerivMax * (2 * (‖c₁‖ + ‖c₂‖) * B) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hφ' (by positivity)) hdiff (abs_nonneg _)
            (by positivity)
      _ = (2 / Real.pi) * (edgeCutoffDerivMax * (‖c₁‖ + ‖c₂‖) * B) := by ring
      _ ≤ 1 * (edgeCutoffDerivMax * (‖c₁‖ + ‖c₂‖) * B) :=
          mul_le_mul_of_nonneg_right h2pi (by positivity)
      _ = edgeCutoffDerivMax * (‖c₁‖ + ‖c₂‖) * B := one_mul _
  · rw [swapLeadIm_def, abs_mul, abs_mul, abs_neg, abs_of_pos (one_div_pos.mpr Real.pi_pos)]
    have hdiff : |(c₂ * I * (swapQuad A ((E₂ : ℂ) + (η : ℂ) * I) b a -
          swapQuad A ((E₂ : ℂ) + (η : ℂ) * I) a b)).im -
        (c₁ * I * (swapQuad A ((E₁ : ℂ) + (η : ℂ) * I) b a -
          swapQuad A ((E₁ : ℂ) + (η : ℂ) * I) a b)).im| ≤
        2 * (‖c₁‖ + ‖c₂‖) * B := by
      have hE (E : ℝ) (c : ℂ) : |(c * I * (swapQuad A ((E : ℂ) + (η : ℂ) * I) b a -
            swapQuad A ((E : ℂ) + (η : ℂ) * I) a b)).im| ≤ 2 * ‖c‖ * B := by
        calc _ ≤ ‖c * I * (swapQuad A ((E : ℂ) + (η : ℂ) * I) b a -
                swapQuad A ((E : ℂ) + (η : ℂ) * I) a b)‖ := Complex.abs_im_le_norm _
          _ = ‖c‖ * ‖swapQuad A ((E : ℂ) + (η : ℂ) * I) b a -
                swapQuad A ((E : ℂ) + (η : ℂ) * I) a b‖ := by
                rw [norm_mul, norm_mul, Complex.norm_I, mul_one]
          _ ≤ ‖c‖ * (B + B) := mul_le_mul_of_nonneg_left
                ((norm_sub_le _ _).trans (add_le_add (hQ_bd E b a) (hQ_bd E a b))) (norm_nonneg c)
          _ = 2 * ‖c‖ * B := by ring
      exact (abs_sub _ _).trans (by linarith [hE E₂ c₂, hE E₁ c₁])
    calc _ ≤ (1 / Real.pi) * edgeCutoffDerivMax * (2 * (‖c₁‖ + ‖c₂‖) * B) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hφ' (by positivity)) hdiff (abs_nonneg _)
            (by positivity)
      _ = (2 / Real.pi) * (edgeCutoffDerivMax * (‖c₁‖ + ‖c₂‖) * B) := by ring
      _ ≤ 1 * (edgeCutoffDerivMax * (‖c₁‖ + ‖c₂‖) * B) :=
          mul_le_mul_of_nonneg_right h2pi (by positivity)
      _ = edgeCutoffDerivMax * (‖c₁‖ + ‖c₂‖) * B := one_mul _

/-! ### Section 2: Exact Two-Step Fubini Decoupling for `swapLeadRe` / `swapLeadIm` -/

private lemma continuous_inv_sub_smul_one_of_herm {m α : Type*} [Fintype m] [DecidableEq m]
    [TopologicalSpace α] {M : α → Matrix m m ℂ} (hM_cont : Continuous M)
    (hM_herm : ∀ x, (M x).IsHermitian) {z : α → ℂ} (hz_cont : Continuous z)
    (hz_im : ∀ x, (z x).im ≠ 0) :
    Continuous (fun x ↦ (M x - z x • (1 : Matrix m m ℂ))⁻¹) := by
  have hsub : Continuous (fun x ↦ M x - z x • (1 : Matrix m m ℂ)) :=
    hM_cont.sub (hz_cont.smul continuous_const)
  have hne : ∀ x, (M x - z x • (1 : Matrix m m ℂ)).det ≠ 0 := fun x ↦
    isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp
      ((hM_herm x).isUnit_sub_smul_one_of_im_ne_zero (by simpa using hz_im x)))
  have hinv_eq : (fun x ↦ (M x - z x • (1 : Matrix m m ℂ))⁻¹) =
      fun x ↦ (M x - z x • (1 : Matrix m m ℂ)).det⁻¹ •
        (M x - z x • (1 : Matrix m m ℂ)).adjugate := by
    funext x; rw [Matrix.inv_def, Ring.inverse_eq_inv']
  rw [hinv_eq]
  exact ((hsub.matrix_det).inv₀ hne).smul hsub.matrix_adjugate

private lemma continuous_smoothedCount_of_herm {m α : Type*} [Fintype m] [DecidableEq m]
    [TopologicalSpace α] {M : α → Matrix m m ℂ} (hM_cont : Continuous M)
    (hM_herm : ∀ x, (M x).IsHermitian) (E₁ E₂ : ℝ) {η : ℝ} (hη : η ≠ 0) :
    Continuous (fun x ↦ smoothedCount (M x) E₁ E₂ η) := by
  have hz_cont : Continuous (fun p : α × ℝ ↦ (p.2 : ℂ) + (η : ℂ) * I) :=
    (Complex.continuous_ofReal.comp continuous_snd).add continuous_const
  have hjoint : Continuous (fun p : α × ℝ ↦
      (((M p.1 - ((p.2 : ℂ) + (η : ℂ) * I) • (1 : Matrix m m ℂ))⁻¹).trace).im) := by
    have hinv := continuous_inv_sub_smul_one_of_herm (hM_cont.comp continuous_fst)
      (fun p ↦ hM_herm p.1) hz_cont (fun p ↦ by simp [hη])
    exact Complex.continuous_im.comp hinv.matrix_trace
  simp_rw [smoothedCount_def]
  exact continuous_const.mul (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    hjoint E₁ E₂)

private lemma continuous_zeroPair {N : ℕ} (a b : Fin N) :
    Continuous (fun g : Fin N × Fin N → ℝ ↦ zeroPair g a b) := by
  rw [continuous_pi_iff]
  intro p
  by_cases h1 : p = (a, b)
  · subst h1; simpa using continuous_const
  · by_cases h2 : p = (b, a)
    · subst h2; simpa using continuous_const
    · have heq : (fun g : Fin N × Fin N → ℝ ↦ zeroPair g a b p) = fun g ↦ g p :=
        funext fun g ↦ zeroPair_apply_of_ne g h1 h2
      rw [heq]; exact continuous_apply p

private lemma integrable_ofReal_of_ae_abs_le {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {M : ℝ} (hM : ∀ᵐ x ∂μ, |x| ≤ M) :
    Integrable (fun x : ℝ ↦ (x : ℂ)) μ := by
  have h1 : Integrable (fun x : ℝ ↦ x) μ :=
    Integrable.of_bound continuous_id.aestronglyMeasurable M
      (by filter_upwards [hM] with x hx; simpa [Real.norm_eq_abs] using hx)
  exact Complex.ofRealCLM.integrable_comp h1

private lemma integrable_finset_sum_c {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℂ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    have heq : (fun x ↦ ∑ i ∈ insert a t, f i x) = fun x ↦ f a x + ∑ i ∈ t, f i x :=
      funext fun x ↦ Finset.sum_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_c {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℂ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    have hft : ∀ i ∈ t, Integrable (f i) μ := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hint_t : Integrable (fun x ↦ ∑ i ∈ t, f i x) μ := integrable_finset_sum_c t hft
    have heq : (fun x ↦ ∑ i ∈ insert a t, f i x) = fun x ↦ f a x + ∑ i ∈ t, f i x :=
      funext fun x ↦ Finset.sum_insert ha
    rw [heq, integral_add (hf a (Finset.mem_insert_self a t)) hint_t, ih hft, Finset.sum_insert ha]

private lemma hermOfCoord_zeroPair_update_eval {N : ℕ} (g : Fin N × Fin N → ℝ)
    {a b i j : Fin N} (hij : i ≠ j) (hnot : ¬ ((i = a ∧ j = b) ∨ (i = b ∧ j = a)))
    (w : ℝ × ℝ) :
    hermOfCoord (zeroPair (Function.update (Function.update g (i, j) w.1) (j, i) w.2) a b) i j =
      if i < j then (w.1 : ℂ) + (w.2 : ℂ) * I else (w.2 : ℂ) - (w.1 : ℂ) * I := by
  have hij_p : (i, j) ≠ (j, i) := fun h ↦ hij (Prod.mk.inj h).1
  rw [hermOfCoord_zeroPair_apply, ite_eq_right hnot, hermOfCoord_def]
  by_cases hlt : i < j
  · simp only [hlt, ↓reduceIte, Function.update_of_ne hij_p, Function.update_self]
    apply Complex.ext <;> simp
  · simp only [hlt, hij, ↓reduceIte, Function.update_of_ne hij_p, Function.update_self]
    apply Complex.ext <;> simp

private lemma integrable_and_integral_zero_hermOfCoord_update {N : ℕ} (g : Fin N × Fin N → ℝ)
    {a b i j : Fin N} (hij : i ≠ j) (hnot : ¬ ((i = a ∧ j = b) ∨ (i = b ∧ j = a)))
    {ν₁ ν₂ : Measure ℝ} [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂]
    {M : ℝ} (hM1 : ∀ᵐ x ∂ν₁, |x| ≤ M) (hM2 : ∀ᵐ y ∂ν₂, |y| ≤ M)
    (hz1 : ∫ x : ℝ, x ∂ν₁ = 0) (hz2 : ∫ y : ℝ, y ∂ν₂ = 0) :
    Integrable (fun w : ℝ × ℝ ↦ hermOfCoord
        (zeroPair (Function.update (Function.update g (i, j) w.1) (j, i) w.2) a b) i j)
      (ν₁.prod ν₂) ∧
    ∫ w : ℝ × ℝ, hermOfCoord
        (zeroPair (Function.update (Function.update g (i, j) w.1) (j, i) w.2) a b) i j
      ∂(ν₁.prod ν₂) = 0 := by
  have heval := hermOfCoord_zeroPair_update_eval g hij hnot
  simp_rw [heval]
  have hr1 : Integrable (fun x : ℝ ↦ x) ν₁ :=
    Integrable.of_bound continuous_id.aestronglyMeasurable M
      (by filter_upwards [hM1] with x hx; simpa [Real.norm_eq_abs] using hx)
  have hr2 : Integrable (fun y : ℝ ↦ y) ν₂ :=
    Integrable.of_bound continuous_id.aestronglyMeasurable M
      (by filter_upwards [hM2] with y hy; simpa [Real.norm_eq_abs] using hy)
  have hint1 : Integrable (fun x : ℝ ↦ (x : ℂ)) ν₁ := integrable_ofReal_of_ae_abs_le hM1
  have hint2 : Integrable (fun y : ℝ ↦ (y : ℂ)) ν₂ := integrable_ofReal_of_ae_abs_le hM2
  have hiz1 : ∫ x : ℝ, (x : ℂ) ∂ν₁ = 0 := by
    simpa [hz1] using Complex.ofRealCLM.integral_comp_comm hr1
  have hiz2 : ∫ y : ℝ, (y : ℂ) ∂ν₂ = 0 := by
    simpa [hz2] using Complex.ofRealCLM.integral_comp_comm hr2
  have hfst : Integrable (fun w : ℝ × ℝ ↦ (w.1 : ℂ)) (ν₁.prod ν₂) := hint1.comp_fst ν₂
  have hsnd : Integrable (fun w : ℝ × ℝ ↦ (w.2 : ℂ)) (ν₁.prod ν₂) := hint2.comp_snd ν₁
  have hifst : ∫ w : ℝ × ℝ, (w.1 : ℂ) ∂(ν₁.prod ν₂) = 0 := by
    rw [integral_prod _ hfst]
    simp [hiz1]
  have hisnd : ∫ w : ℝ × ℝ, (w.2 : ℂ) ∂(ν₁.prod ν₂) = 0 := by
    rw [integral_prod _ hsnd]
    simp [hiz2]
  split_ifs
  · refine ⟨hfst.add (hsnd.mul_const I), ?_⟩
    rw [integral_add hfst (hsnd.mul_const I), integral_mul_const, hifst, hisnd]; simp
  · refine ⟨hsnd.sub (hfst.mul_const I), ?_⟩
    rw [integral_sub hsnd (hfst.mul_const I), integral_mul_const, hisnd, hifst]; simp

private lemma decouple_swapQuad_integral {N : ℕ} (ν : Fin N × Fin N → Measure ℝ)
    [∀ p, IsProbabilityMeasure (ν p)] (D : Matrix (Fin N) (Fin N) ℂ) (hD : D.IsHermitian)
    {M_cut : ℝ} (hMcut_nn : 0 ≤ M_cut) (hν_bdd : ∀ p, ∀ᵐ x ∂(ν p), |x| ≤ M_cut)
    (hν_zero : ∀ p, ∫ x : ℝ, x ∂(ν p) = 0)
    {a b p q : Fin N} (hab : a ≠ b) (hpq : p = a ∧ q = b ∨ p = b ∧ q = a)
    (E₁ E₂ E_val : ℝ) {η : ℝ} (hη : 0 < η) :
    let mat : (Fin N × Fin N → ℝ) → Matrix (Fin N) (Fin N) ℂ := fun g ↦ hermOfCoord g + D
    let φ : (Fin N × Fin N → ℝ) → ℝ := fun g ↦
      deriv gueEdgeCut (smoothedCount (twoMinor (mat (zeroPair g a b)) a b) E₁ E₂ η)
    let z : ℂ := (E_val : ℂ) + (η : ℂ) * I
    let R_a : ℝ := Real.sqrt (∑ k : {x : Fin N // x ≠ a ∧ x ≠ b}, ‖D k.val a‖ ^ 2)
    let R_b : ℝ := Real.sqrt (∑ l : {x : Fin N // x ≠ a ∧ x ≠ b}, ‖D l.val b‖ ^ 2)
    Integrable (fun g ↦ (φ g : ℂ) * swapQuad (mat (zeroPair g a b)) z p q) (Measure.pi ν) ∧
    ‖∫ g, (φ g : ℂ) * swapQuad (mat (zeroPair g a b)) z p q ∂(Measure.pi ν)‖ ≤
      edgeCutoffDerivMax * (R_a * R_b / η) := by
  intro mat φ z R_a R_b
  have hne_pq : p ≠ q := by rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exacts [hab, hab.symm]
  have hz : 0 < z.im := by simp [z, hη]
  have hmat_herm (g : Fin N × Fin N → ℝ) : (mat g).IsHermitian :=
    (isHermitian_hermOfCoord g).add hD
  have hcoord_ae : ∀ᵐ g ∂(Measure.pi ν), ∀ r : Fin N × Fin N, |g r| ≤ M_cut :=
    ae_all_iff.mpr fun r ↦ (MeasureTheory.measurePreserving_eval ν r).quasiMeasurePreserving.ae
      (hν_bdd r)
  set M_D : ℝ := Finset.univ.sup' ⟨(a, a), Finset.mem_univ _⟩
    fun r : Fin N × Fin N ↦ ‖D r.1 r.2‖
  have hMD_ge (i j : Fin N) : ‖D i j‖ ≤ M_D :=
    Finset.le_sup' (fun r : Fin N × Fin N ↦ ‖D r.1 r.2‖) (Finset.mem_univ (i, j))
  have hMD_nn : 0 ≤ M_D := (norm_nonneg _).trans (hMD_ge a a)
  set M_A : ℝ := 2 * M_cut + M_D
  have hMA_nn : 0 ≤ M_A := by positivity
  have hmat_ae_bd : ∀ᵐ g ∂(Measure.pi ν), ∀ i j : Fin N, ‖mat (zeroPair g a b) i j‖ ≤ M_A := by
    filter_upwards [hcoord_ae] with g hg i j
    dsimp only [mat]
    rw [Matrix.add_apply]
    refine (norm_add_le _ _).trans (add_le_add ?_ (hMD_ge i j))
    rw [hermOfCoord_zeroPair_apply]
    split_ifs
    · rw [norm_zero]; positivity
    · rw [hermOfCoord_def]
      split_ifs
      · have h1 := Complex.norm_le_abs_re_add_abs_im ⟨g (i, j), g (j, i)⟩
        dsimp only at h1; linarith [hg (i, j), hg (j, i)]
      · have h1 := Complex.norm_le_abs_re_add_abs_im ⟨g (i, i), 0⟩
        dsimp only at h1; rw [abs_zero] at h1; linarith [hg (i, i)]
      · have h1 := Complex.norm_le_abs_re_add_abs_im ⟨g (j, i), -g (i, j)⟩
        dsimp only at h1; rw [abs_neg] at h1; linarith [hg (j, i), hg (i, j)]
  have hmat_cont : Continuous (fun g : Fin N × Fin N → ℝ ↦ mat (zeroPair g a b)) :=
    ((continuous_hermOfCoord N).comp (continuous_zeroPair a b)).add continuous_const
  have htwo_cont : Continuous (fun g : Fin N × Fin N → ℝ ↦ twoMinor (mat (zeroPair g a b)) a b) :=
    continuous_pi fun i ↦ continuous_pi fun j ↦ by
      have h : Continuous (fun g : Fin N × Fin N → ℝ ↦ mat (zeroPair g a b) i.val j.val) :=
        (continuous_apply j.val).comp ((continuous_apply i.val).comp hmat_cont)
      simpa only [twoMinor_apply] using h
  have htwo_pq_cont :
      Continuous (fun g : Fin N × Fin N → ℝ ↦ twoMinor (mat (zeroPair g a b)) p q) :=
    continuous_pi fun i ↦ continuous_pi fun j ↦ by
      have h : Continuous (fun g : Fin N × Fin N → ℝ ↦ mat (zeroPair g a b) i.val j.val) :=
        (continuous_apply j.val).comp ((continuous_apply i.val).comp hmat_cont)
      simpa only [twoMinor_apply] using h
  have htwo_pq_eq (g : Fin N × Fin N → ℝ) :
      twoMinor (mat (zeroPair g a b)) p q =
        (twoMinor (mat (zeroPair g a b)) a b).submatrix
          (fun x : {x : Fin N // x ≠ p ∧ x ≠ q} ↦ ⟨x.val, by
            rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exacts [x.property, ⟨x.property.2,
                x.property.1⟩]⟩)
          (fun x : {x : Fin N // x ≠ p ∧ x ≠ q} ↦ ⟨x.val, by
            rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exacts [x.property, ⟨x.property.2,
                x.property.1⟩]⟩) := by
    ext i j; simp [twoMinor_apply]
  have hφ_cont : Continuous φ :=
    (contDiff_gueEdgeCut.continuous_deriv (by simp)).comp (continuous_smoothedCount_of_herm
      htwo_cont (fun g ↦ isHermitian_twoMinor (hmat_herm (zeroPair g a b)) a b) E₁ E₂ hη.ne')
  have hR_cont : Continuous
      (fun g : Fin N × Fin N → ℝ ↦ (twoMinor (mat (zeroPair g a b)) p q - z • 1)⁻¹) :=
    continuous_inv_sub_smul_one_of_herm htwo_pq_cont
      (fun g ↦ isHermitian_twoMinor (hmat_herm (zeroPair g a b)) p q) continuous_const
      (fun _ ↦ hz.ne')
  have hR_bd (g : Fin N × Fin N → ℝ) (k l : {x : Fin N // x ≠ p ∧ x ≠ q}) :
      ‖(twoMinor (mat (zeroPair g a b)) p q - z • 1)⁻¹ k l‖ ≤ 1 / η := by
    let ek : {x : Fin N // x ≠ p ∧ x ≠ q} → ℂ := Pi.single k 1
    let el : {x : Fin N // x ≠ p ∧ x ≠ q} → ℂ := Pi.single l 1
    have hentry : (twoMinor (mat (zeroPair g a b)) p q - z • 1)⁻¹ k l =
        star ek ⬝ᵥ ((twoMinor (mat (zeroPair g a b)) p q - z • 1)⁻¹ *ᵥ el) := by
      simp [ek, el, dotProduct, Matrix.mulVec, Pi.single_apply]
    rw [hentry]
    have h1 := norm_star_dotProduct_inv_mulVec_le
      (isHermitian_twoMinor (hmat_herm (zeroPair g a b)) p q) hz ek el
    have hzim : z.im = η := by simp [z]
    have hsk : ∑ x : {x : Fin N // x ≠ p ∧ x ≠ q}, ‖ek x‖ ^ 2 = 1 := by
      simp [ek, Pi.single_apply, apply_ite norm]
    have hsl : ∑ x : {x : Fin N // x ≠ p ∧ x ≠ q}, ‖el x‖ ^ 2 = 1 := by
      simp [el, Pi.single_apply, apply_ite norm]
    simpa [hzim, hsk, hsl] using h1
  have hφ_bd (g : Fin N × Fin N → ℝ) : |φ g| ≤ edgeCutoffDerivMax :=
    (abs_iteratedDeriv_edgeCutoff_le _).1
  have hterm_int (k l : {x : Fin N // x ≠ p ∧ x ≠ q}) :
      Integrable (fun g ↦ (φ g : ℂ) * (mat (zeroPair g a b) p k.val *
        (twoMinor (mat (zeroPair g a b)) p q - z • 1)⁻¹ k l *
        mat (zeroPair g a b) l.val q)) (Measure.pi ν) := by
    have hcont : Continuous (fun g ↦ (φ g : ℂ) * (mat (zeroPair g a b) p k.val *
        (twoMinor (mat (zeroPair g a b)) p q - z • 1)⁻¹ k l *
        mat (zeroPair g a b) l.val q)) :=
      (Complex.continuous_ofReal.comp hφ_cont).mul
        ((((continuous_apply k.val).comp ((continuous_apply p).comp hmat_cont)).mul
          ((continuous_apply l).comp ((continuous_apply k).comp hR_cont))).mul
          ((continuous_apply q).comp ((continuous_apply l.val).comp hmat_cont)))
    refine Integrable.of_bound hcont.aestronglyMeasurable
      (edgeCutoffDerivMax * (M_A * (1 / η) * M_A)) ?_
    filter_upwards [hmat_ae_bd] with g hg
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul (hφ_bd g)
      (mul_le_mul (mul_le_mul (hg p k.val) (hR_bd g k l) (norm_nonneg _) hMA_nn)
        (hg l.val q) (norm_nonneg _) (by positivity))
      (by positivity) edgeCutoffDerivMax_pos.le
  have hterm_det_int (k l : {x : Fin N // x ≠ p ∧ x ≠ q}) :
      Integrable (fun g ↦ (φ g : ℂ) * (D p k.val *
        (twoMinor (mat (zeroPair g a b)) p q - z • 1)⁻¹ k l * D l.val q)) (Measure.pi ν) := by
    have hcont : Continuous (fun g ↦ (φ g : ℂ) * (D p k.val *
        (twoMinor (mat (zeroPair g a b)) p q - z • 1)⁻¹ k l * D l.val q)) :=
      (Complex.continuous_ofReal.comp hφ_cont).mul
        ((continuous_const.mul ((continuous_apply l).comp ((continuous_apply k).comp hR_cont))).mul
          continuous_const)
    refine Integrable.of_bound hcont.aestronglyMeasurable
      (edgeCutoffDerivMax * (M_D * (1 / η) * M_D)) (Eventually.of_forall fun g ↦ ?_)
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul (hφ_bd g)
      (mul_le_mul (mul_le_mul (hMD_ge p k.val) (hR_bd g k l) (norm_nonneg _) hMD_nn)
        (hMD_ge l.val q) (norm_nonneg _) (by positivity))
      (by positivity) edgeCutoffDerivMax_pos.le
  have hupd_twoMinor (g : Fin N × Fin N → ℝ) {r c : Fin N} (hr : r = a ∨ r = b)
      (hc : c ≠ a ∧ c ≠ b) (x y : ℝ) :
      twoMinor (mat (zeroPair (Function.update (Function.update g (r, c) x) (c, r) y) a b)) a b =
        twoMinor (mat (zeroPair g a b)) a b := by
    ext i j
    simp only [twoMinor_apply, mat, Matrix.add_apply]
    congr 1
    rw [hermOfCoord_zeroPair_apply, hermOfCoord_zeroPair_apply]
    have hi : i.val ≠ r := by rcases hr with rfl | rfl; exacts [i.property.1, i.property.2]
    have hj : j.val ≠ r := by rcases hr with rfl | rfl; exacts [j.property.1, j.property.2]
    have h1 : (i.val, j.val) ≠ (r, c) := fun h ↦ hi (Prod.mk.inj h).1
    have h2 : (i.val, j.val) ≠ (c, r) := fun h ↦ hj (Prod.mk.inj h).2
    have h3 : (j.val, i.val) ≠ (r, c) := fun h ↦ hj (Prod.mk.inj h).1
    have h4 : (j.val, i.val) ≠ (c, r) := fun h ↦ hi (Prod.mk.inj h).2
    have h5 : (i.val, i.val) ≠ (r, c) := fun h ↦ hi (Prod.mk.inj h).1
    have h6 : (i.val, i.val) ≠ (c, r) := fun h ↦ hi (Prod.mk.inj h).2
    split_ifs
    · rfl
    · rw [hermOfCoord_def, hermOfCoord_def]
      split_ifs
      · simp [Function.update_of_ne h2, Function.update_of_ne h1,
          Function.update_of_ne h4, Function.update_of_ne h3]
      · simp [Function.update_of_ne h6, Function.update_of_ne h5]
      · simp [Function.update_of_ne h2, Function.update_of_ne h1,
          Function.update_of_ne h4, Function.update_of_ne h3]
  have hupd_twoMinor_pq (g : Fin N × Fin N → ℝ) {r c : Fin N} (hr : r = a ∨ r = b)
      (hc : c ≠ a ∧ c ≠ b) (x y : ℝ) :
      twoMinor (mat (zeroPair (Function.update (Function.update g (r, c) x) (c, r) y) a b)) p q =
        twoMinor (mat (zeroPair g a b)) p q := by
    rw [htwo_pq_eq, htwo_pq_eq, hupd_twoMinor g hr hc x y]
  have hupd_φ (g : Fin N × Fin N → ℝ) {r c : Fin N} (hr : r = a ∨ r = b)
      (hc : c ≠ a ∧ c ≠ b) (x y : ℝ) :
      φ (Function.update (Function.update g (r, c) x) (c, r) y) = φ g := by
    dsimp only [φ]; rw [hupd_twoMinor g hr hc x y]
  have hp_ab : p = a ∨ p = b := by rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  have hq_ab : q = a ∨ q = b := by rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  have hterm_eq (k l : {x : Fin N // x ≠ p ∧ x ≠ q}) :
      ∫ g, (φ g : ℂ) * (mat (zeroPair g a b) p k.val *
          (twoMinor (mat (zeroPair g a b)) p q - z • 1)⁻¹ k l *
          mat (zeroPair g a b) l.val q) ∂(Measure.pi ν) =
      ∫ g, (φ g : ℂ) * (D p k.val *
          (twoMinor (mat (zeroPair g a b)) p q - z • 1)⁻¹ k l * D l.val q) ∂(Measure.pi ν) := by
    have hk_ab : k.val ≠ a ∧ k.val ≠ b := by
      rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exacts [k.property, ⟨k.property.2, k.property.1⟩]
    have hl_ab : l.val ≠ a ∧ l.val ≠ b := by
      rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exacts [l.property, ⟨l.property.2, l.property.1⟩]
    have hpk_ne : (p, k.val) ≠ (k.val, p) := fun h ↦ k.property.1 (Prod.mk.inj h).1.symm
    have hupd_self1 : Function.update (Function.update ν (p, k.val) (ν (p, k.val)))
        (k.val, p) (ν (k.val, p)) = ν := by
      rw [Function.update_eq_self, Function.update_eq_self]
    have hstep1 :
        ∫ g, (φ g : ℂ) * (mat (zeroPair g a b) p k.val *
            (twoMinor (mat (zeroPair g a b)) p q - z • 1)⁻¹ k l *
            mat (zeroPair g a b) l.val q) ∂(Measure.pi ν) =
        ∫ g, (φ g : ℂ) * (D p k.val *
            (twoMinor (mat (zeroPair g a b)) p q - z • 1)⁻¹ k l *
            mat (zeroPair g a b) l.val q) ∂(Measure.pi ν) := by
      have hf1 : Integrable (fun g ↦ (φ g : ℂ) * (mat (zeroPair g a b) p k.val *
          (twoMinor (mat (zeroPair g a b)) p q - z • 1)⁻¹ k l *
          mat (zeroPair g a b) l.val q))
          (Measure.pi (Function.update (Function.update ν (p, k.val) (ν (p, k.val)))
            (k.val, p) (ν (k.val, p)))) := by
        rw [hupd_self1]; exact hterm_int k l
      conv_lhs => rw [← hupd_self1]
      rw [integral_pi_update_update_eq ν hpk_ne (ν (p, k.val)) (ν (k.val, p)) hf1]
      refine integral_congr_ae (Eventually.of_forall fun g ↦ ?_)
      have hconst_lq (w : ℝ × ℝ) :
          mat (zeroPair (Function.update (Function.update g (p, k.val) w.1) (k.val, p) w.2) a b)
            l.val q = mat (zeroPair g a b) l.val q := by
        simp only [mat, Matrix.add_apply]
        congr 1
        rw [hermOfCoord_zeroPair_apply, hermOfCoord_zeroPair_apply]
        have h1 : (l.val, q) ≠ (p, k.val) := fun h ↦ l.property.1 (Prod.mk.inj h).1
        have h2 : (l.val, q) ≠ (k.val, p) := fun h ↦ hne_pq.symm (Prod.mk.inj h).2
        have h3 : (q, l.val) ≠ (p, k.val) := fun h ↦ hne_pq.symm (Prod.mk.inj h).1
        have h4 : (q, l.val) ≠ (k.val, p) := fun h ↦ l.property.1 (Prod.mk.inj h).2
        split_ifs
        · rfl
        · rw [hermOfCoord_def, hermOfCoord_def]
          split_ifs with hlt heq
          · simp [Function.update_of_ne h2, Function.update_of_ne h1,
              Function.update_of_ne h4, Function.update_of_ne h3]
          · exact absurd heq l.property.2
          · simp [Function.update_of_ne h2, Function.update_of_ne h1,
              Function.update_of_ne h4, Function.update_of_ne h3]
      set C_g : ℂ := (φ g : ℂ) * ((twoMinor (mat (zeroPair g a b)) p q - z • 1)⁻¹ k l *
        mat (zeroPair g a b) l.val q)
      have hre (w : ℝ × ℝ) :
          (φ (Function.update (Function.update g (p, k.val) w.1) (k.val, p) w.2) : ℂ) *
            (mat (zeroPair (Function.update (Function.update g (p, k.val) w.1) (k.val, p) w.2) a b)
              p k.val *
            (twoMinor (mat (zeroPair (Function.update (Function.update g (p, k.val) w.1)
              (k.val, p) w.2) a b)) p q - z • 1)⁻¹ k l *
            mat (zeroPair (Function.update (Function.update g (p, k.val) w.1) (k.val, p) w.2) a b)
              l.val q) =
          C_g * (hermOfCoord (zeroPair (Function.update (Function.update g (p, k.val) w.1)
            (k.val, p) w.2) a b) p k.val + D p k.val) := by
        rw [hupd_φ g hp_ab hk_ab w.1 w.2, hupd_twoMinor_pq g hp_ab hk_ab w.1 w.2, hconst_lq w]
        simp only [mat, Matrix.add_apply, C_g]; ring
      simp_rw [hre]
      rw [integral_const_mul]
      have hnot_ab : ¬ ((p = a ∧ k.val = b) ∨ (p = b ∧ k.val = a)) := by
        rintro (⟨_, h⟩ | ⟨_, h⟩); exacts [hk_ab.2 h, hk_ab.1 h]
      have hzero := integrable_and_integral_zero_hermOfCoord_update g k.property.1.symm hnot_ab
        (hν_bdd (p, k.val)) (hν_bdd (k.val, p)) (hν_zero (p, k.val)) (hν_zero (k.val, p))
      rw [integral_add hzero.1 (integrable_const _), hzero.2, zero_add, integral_const,
        Measure.real_def, measure_univ, ENNReal.toReal_one, one_smul]
      dsimp only [C_g]; ring
    have hlq_ne : (l.val, q) ≠ (q, l.val) := fun h ↦ l.property.2 (Prod.mk.inj h).1
    have hupd_self2 : Function.update (Function.update ν (l.val, q) (ν (l.val, q)))
        (q, l.val) (ν (q, l.val)) = ν := by
      rw [Function.update_eq_self, Function.update_eq_self]
    have hmid_int : Integrable (fun g ↦ (φ g : ℂ) * (D p k.val *
        (twoMinor (mat (zeroPair g a b)) p q - z • 1)⁻¹ k l *
        mat (zeroPair g a b) l.val q)) (Measure.pi ν) := by
      have hcont : Continuous (fun g ↦ (φ g : ℂ) * (D p k.val *
          (twoMinor (mat (zeroPair g a b)) p q - z • 1)⁻¹ k l *
          mat (zeroPair g a b) l.val q)) :=
        (Complex.continuous_ofReal.comp hφ_cont).mul
          ((continuous_const.mul
            ((continuous_apply l).comp ((continuous_apply k).comp hR_cont))).mul
            ((continuous_apply q).comp ((continuous_apply l.val).comp hmat_cont)))
      refine Integrable.of_bound hcont.aestronglyMeasurable
        (edgeCutoffDerivMax * (M_D * (1 / η) * M_A)) ?_
      filter_upwards [hmat_ae_bd] with g hg
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul (hφ_bd g)
        (mul_le_mul (mul_le_mul (hMD_ge p k.val) (hR_bd g k l) (norm_nonneg _) hMD_nn)
          (hg l.val q) (norm_nonneg _) (by positivity))
        (by positivity) edgeCutoffDerivMax_pos.le
    rw [hstep1]
    have hf2 : Integrable (fun g ↦ (φ g : ℂ) * (D p k.val *
        (twoMinor (mat (zeroPair g a b)) p q - z • 1)⁻¹ k l *
        mat (zeroPair g a b) l.val q))
        (Measure.pi (Function.update (Function.update ν (l.val, q) (ν (l.val, q)))
          (q, l.val) (ν (q, l.val)))) := by
      rw [hupd_self2]; exact hmid_int
    conv_lhs => rw [← hupd_self2]
    rw [integral_pi_update_update_eq ν hlq_ne (ν (l.val, q)) (ν (q, l.val)) hf2]
    refine integral_congr_ae (Eventually.of_forall fun g ↦ ?_)
    have hswap_upd (w : ℝ × ℝ) :
        Function.update (Function.update g (l.val, q) w.1) (q, l.val) w.2 =
          Function.update (Function.update g (q, l.val) w.2) (l.val, q) w.1 :=
      Function.update_comm hlq_ne w.1 w.2 g
    set D_g : ℂ := (φ g : ℂ) * (D p k.val * (twoMinor (mat (zeroPair g a b)) p q - z • 1)⁻¹ k l)
    have hre2 (w : ℝ × ℝ) :
        (φ (Function.update (Function.update g (l.val, q) w.1) (q, l.val) w.2) : ℂ) *
          (D p k.val *
          (twoMinor (mat (zeroPair (Function.update (Function.update g (l.val, q) w.1)
            (q, l.val) w.2) a b)) p q - z • 1)⁻¹ k l *
          mat (zeroPair (Function.update (Function.update g (l.val, q) w.1) (q, l.val) w.2) a b)
            l.val q) =
        D_g * (hermOfCoord (zeroPair (Function.update (Function.update g (l.val, q) w.1)
          (q, l.val) w.2) a b) l.val q + D l.val q) := by
      rw [hswap_upd w, hupd_φ g hq_ab hl_ab w.2 w.1, hupd_twoMinor_pq g hq_ab hl_ab w.2 w.1,
        ← hswap_upd w]
      simp only [mat, Matrix.add_apply, D_g]; ring
    simp_rw [hre2]
    rw [integral_const_mul]
    have hnot_ab2 : ¬ ((l.val = a ∧ q = b) ∨ (l.val = b ∧ q = a)) := by
      rintro (⟨h, _⟩ | ⟨h, _⟩); exacts [hl_ab.1 h, hl_ab.2 h]
    have hzero2 := integrable_and_integral_zero_hermOfCoord_update g l.property.2 hnot_ab2
      (hν_bdd (l.val, q)) (hν_bdd (q, l.val)) (hν_zero (l.val, q)) (hν_zero (q, l.val))
    rw [integral_add hzero2.1 (integrable_const _), hzero2.2, zero_add, integral_const,
      Measure.real_def, measure_univ, ENNReal.toReal_one, one_smul]
    dsimp only [D_g]; ring
  have hsum_eq : (fun g ↦ (φ g : ℂ) * swapQuad (mat (zeroPair g a b)) z p q) =
      fun g ↦ ∑ k : {x : Fin N // x ≠ p ∧ x ≠ q}, ∑ l : {x : Fin N // x ≠ p ∧ x ≠ q},
        (φ g : ℂ) * (mat (zeroPair g a b) p k.val *
          (twoMinor (mat (zeroPair g a b)) p q - z • 1)⁻¹ k l *
          mat (zeroPair g a b) l.val q) := by
    funext g; simp only [swapQuad_def, Finset.mul_sum]
  have hint_all : Integrable
      (fun g ↦ (φ g : ℂ) * swapQuad (mat (zeroPair g a b)) z p q) (Measure.pi ν) := by
    rw [hsum_eq]
    exact integrable_finset_sum_c _ fun k _ ↦ integrable_finset_sum_c _ fun l _ ↦ hterm_int k l
  refine ⟨hint_all, ?_⟩
  have hint_det_all : ∫ g, (φ g : ℂ) * swapQuad (mat (zeroPair g a b)) z p q ∂(Measure.pi ν) =
      ∫ g, (φ g : ℂ) * (∑ k : {x : Fin N // x ≠ p ∧ x ≠ q}, ∑ l : {x : Fin N // x ≠ p ∧ x ≠ q},
        D p k.val * (twoMinor (mat (zeroPair g a b)) p q - z • 1)⁻¹ k l * D l.val q) ∂(Measure.pi ν)
      := by
    rw [hsum_eq,
      integral_finset_sum_c _ (fun k _ ↦ integrable_finset_sum_c _ fun l _ ↦ hterm_int k l)]
    have h1 : ∀ k, ∫ g, ∑ l : {x : Fin N // x ≠ p ∧ x ≠ q}, (φ g : ℂ) *
          (mat (zeroPair g a b) p k.val *
            (twoMinor (mat (zeroPair g a b)) p q - z • 1)⁻¹ k l *
            mat (zeroPair g a b) l.val q) ∂(Measure.pi ν) =
        ∑ l : {x : Fin N // x ≠ p ∧ x ≠ q}, ∫ g, (φ g : ℂ) * (D p k.val *
          (twoMinor (mat (zeroPair g a b)) p q - z • 1)⁻¹ k l * D l.val q) ∂(Measure.pi ν) :=
      fun k ↦ by
        rw [integral_finset_sum_c _ (fun l _ ↦ hterm_int k l)]
        exact Finset.sum_congr rfl fun l _ ↦ hterm_eq k l
    simp_rw [h1]
    have h2 : ∀ k, ∑ l : {x : Fin N // x ≠ p ∧ x ≠ q}, ∫ g, (φ g : ℂ) * (D p k.val *
          (twoMinor (mat (zeroPair g a b)) p q - z • 1)⁻¹ k l * D l.val q) ∂(Measure.pi ν) =
        ∫ g, ∑ l : {x : Fin N // x ≠ p ∧ x ≠ q}, (φ g : ℂ) * (D p k.val *
          (twoMinor (mat (zeroPair g a b)) p q - z • 1)⁻¹ k l * D l.val q) ∂(Measure.pi ν) :=
      fun k ↦ (integral_finset_sum_c _ (fun l _ ↦ hterm_det_int k l)).symm
    simp_rw [h2]
    rw [← integral_finset_sum_c _ (fun k _ ↦ integrable_finset_sum_c _ fun l _ ↦ hterm_det_int k l)]
    refine integral_congr_ae (Eventually.of_forall fun g ↦ ?_)
    simp only [Finset.mul_sum]
  rw [hint_det_all]
  have hpt_bd (g : Fin N × Fin N → ℝ) :
      ‖(φ g : ℂ) * (∑ k : {x : Fin N // x ≠ p ∧ x ≠ q}, ∑ l : {x : Fin N // x ≠ p ∧ x ≠ q},
        D p k.val * (twoMinor (mat (zeroPair g a b)) p q - z • 1)⁻¹ k l * D l.val q)‖ ≤
      edgeCutoffDerivMax * (R_a * R_b / η) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    refine mul_le_mul (hφ_bd g) ?_ (norm_nonneg _) edgeCutoffDerivMax_pos.le
    let u : {x : Fin N // x ≠ p ∧ x ≠ q} → ℂ := fun k ↦ D k.val p
    let v : {x : Fin N // x ≠ p ∧ x ≠ q} → ℂ := fun l ↦ D l.val q
    have hquad : ∑ k : {x : Fin N // x ≠ p ∧ x ≠ q}, ∑ l : {x : Fin N // x ≠ p ∧ x ≠ q},
          D p k.val * (twoMinor (mat (zeroPair g a b)) p q - z • 1)⁻¹ k l * D l.val q =
        star u ⬝ᵥ ((twoMinor (mat (zeroPair g a b)) p q - z • 1)⁻¹ *ᵥ v) := by
      rw [dotProduct]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      have hst : star (u k) = D p k.val := hD.apply p k.val
      rw [Pi.star_apply, hst]; ring
    rw [hquad]
    have h1 := norm_star_dotProduct_inv_mulVec_le
      (isHermitian_twoMinor (hmat_herm (zeroPair g a b)) p q) hz u v
    have hzim : z.im = η := by simp [z]
    rw [hzim] at h1
    refine h1.trans_eq ?_
    let e : {x : Fin N // x ≠ p ∧ x ≠ q} ≃ {x : Fin N // x ≠ a ∧ x ≠ b} :=
      { toFun := fun x ↦ ⟨x.val, by
          rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exacts [x.property, ⟨x.property.2,
              x.property.1⟩]⟩
        invFun := fun x ↦ ⟨x.val, by
          rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exacts [x.property, ⟨x.property.2,
              x.property.1⟩]⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    have hsum_e (c : Fin N) :
        ∑ k : {x : Fin N // x ≠ p ∧ x ≠ q}, ‖D k.val c‖ ^ 2 =
          ∑ x : {x : Fin N // x ≠ a ∧ x ≠ b}, ‖D x.val c‖ ^ 2 :=
      Equiv.sum_comp e (fun x ↦ ‖D x.val c‖ ^ 2)
    rcases hpq with ⟨hp, hq⟩ | ⟨hp, hq⟩
    · dsimp only [u, v, R_a, R_b]
      simp_rw [hp, hq, hsum_e]
    · dsimp only [u, v, R_a, R_b]
      simp_rw [hp, hq, hsum_e]
      rw [mul_comm]
  calc ‖∫ g, (φ g : ℂ) * _ ∂(Measure.pi ν)‖
      ≤ ∫ g, ‖(φ g : ℂ) * _‖ ∂(Measure.pi ν) := norm_integral_le_integral_norm _
    _ ≤ ∫ _g, edgeCutoffDerivMax * (R_a * R_b / η) ∂(Measure.pi ν) :=
        integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
          (integrable_const _) (Eventually.of_forall hpt_bd)
    _ = edgeCutoffDerivMax * (R_a * R_b / η) := by
        rw [integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one, one_smul]

/-- Exact two-step Fubini expectation bound for `swapLeadRe` and `swapLeadIm` under `E.piMeas`:
all centered random entries in rows `a` and `b` decouple and vanish, leaving only the deterministic
vectors `v_a k = (E.B + E.M₂) k a` and `v_b l = (E.B + E.M₂) l b`. -/
theorem abs_integral_swapLead_le {N : ℕ} {c₁ c₂ c₃ ε C_B C_M C_v C_4 : ℝ}
    (E : EdgeEnsembleHyp N c₁ c₂ c₃ ε C_B C_M C_v C_4)
    {a b : Fin N} (hab : a ≠ b) (E₁ E₂ : ℝ) {η : ℝ} (hη : 0 < η) (c₁' c₂' : ℂ) :
    let R_a : ℝ := Real.sqrt (∑ k : {x : Fin N // x ≠ a ∧ x ≠ b}, ‖(E.B + E.M₂) k.val a‖ ^ 2)
    let R_b : ℝ := Real.sqrt (∑ l : {x : Fin N // x ≠ a ∧ x ≠ b}, ‖(E.B + E.M₂) l.val b‖ ^ 2)
    |∫ g, swapLeadRe (E.mat (zeroPair g a b)) E₁ E₂ η a b c₁' c₂' ∂E.piMeas| ≤
      edgeCutoffDerivMax * (‖c₁'‖ + ‖c₂'‖) * (R_a * R_b / η) ∧
    |∫ g, swapLeadIm (E.mat (zeroPair g a b)) E₁ E₂ η a b c₁' c₂' ∂E.piMeas| ≤
      edgeCutoffDerivMax * (‖c₁'‖ + ‖c₂'‖) * (R_a * R_b / η) := by
  intro R_a R_b
  set M_cut : ℝ := Finset.univ.sup' ⟨(a, a), Finset.mem_univ _⟩
    fun p : Fin N × Fin N ↦ 2 * stage2Cutoff N ε p
  have hMcut_ge (p : Fin N × Fin N) : 2 * stage2Cutoff N ε p ≤ M_cut :=
    Finset.le_sup' (fun p ↦ 2 * stage2Cutoff N ε p) (Finset.mem_univ p)
  have hMcut_nn : 0 ≤ M_cut := by
    have h0 : 0 ≤ 2 * stage2Cutoff N ε (a, a) := by
      rw [stage2Cutoff_def]; split_ifs <;> positivity
    exact h0.trans (hMcut_ge (a, a))
  have hν_bdd (p : Fin N × Fin N) : ∀ᵐ x ∂(E.ν p), |x| ≤ M_cut := by
    by_cases hpB : p ∈ blockCoords E.T
    · filter_upwards [E.hν_block p hpB] with x hx; rw [hx, abs_zero]; exact hMcut_nn
    · filter_upwards [E.hν_bdd p hpB] with x hx; exact hx.trans (hMcut_ge p)
  have hD_herm : (E.B + E.M₂).IsHermitian := E.hB_herm.add E.hM₂_herm
  have hmat_eq : ∀ g, E.mat g = hermOfCoord g + (E.B + E.M₂) := fun g ↦ E.mat_def g
  simp_rw [hmat_eq, EdgeEnsembleHyp.piMeas_def]
  set φ : (Fin N × Fin N → ℝ) → ℝ := fun g ↦
    deriv gueEdgeCut (smoothedCount (twoMinor (hermOfCoord (zeroPair g a b) + (E.B + E.M₂)) a b)
      E₁ E₂ η)
  have h1ab := @decouple_swapQuad_integral N E.ν E.hν_prob (E.B + E.M₂) hD_herm M_cut hMcut_nn
    hν_bdd E.hν_zero a b a b hab (Or.inl ⟨rfl, rfl⟩) E₁ E₂ E₁ η hη
  have h1ba := @decouple_swapQuad_integral N E.ν E.hν_prob (E.B + E.M₂) hD_herm M_cut hMcut_nn
    hν_bdd E.hν_zero a b b a hab (Or.inr ⟨rfl, rfl⟩) E₁ E₂ E₁ η hη
  have h2ab := @decouple_swapQuad_integral N E.ν E.hν_prob (E.B + E.M₂) hD_herm M_cut hMcut_nn
    hν_bdd E.hν_zero a b a b hab (Or.inl ⟨rfl, rfl⟩) E₁ E₂ E₂ η hη
  have h2ba := @decouple_swapQuad_integral N E.ν E.hν_prob (E.B + E.M₂) hD_herm M_cut hMcut_nn
    hν_bdd E.hν_zero a b b a hab (Or.inr ⟨rfl, rfl⟩) E₁ E₂ E₂ η hη
  have h2pi : 2 / Real.pi ≤ 1 := (div_le_one Real.pi_pos).mpr Real.two_le_pi
  have hcombine (σ : ℂ) (hσ : ‖σ‖ = 1) (sgn : ℂ) (hsgn : ‖sgn‖ = 1) :
      |∫ g, -(1 / Real.pi) * φ g *
          ((c₂' * σ * (swapQuad (hermOfCoord (zeroPair g a b) + (E.B + E.M₂))
              ((E₂ : ℂ) + (η : ℂ) * I) b a +
            sgn * swapQuad (hermOfCoord (zeroPair g a b) + (E.B + E.M₂))
              ((E₂ : ℂ) + (η : ℂ) * I) a b)).im -
          (c₁' * σ * (swapQuad (hermOfCoord (zeroPair g a b) + (E.B + E.M₂))
              ((E₁ : ℂ) + (η : ℂ) * I) b a +
            sgn * swapQuad (hermOfCoord (zeroPair g a b) + (E.B + E.M₂))
              ((E₁ : ℂ) + (η : ℂ) * I) a b)).im)
        ∂(Measure.pi E.ν)| ≤
      edgeCutoffDerivMax * (‖c₁'‖ + ‖c₂'‖) * (R_a * R_b / η) := by
    let F₂ : (Fin N × Fin N → ℝ) → ℂ := fun g ↦
      (c₂' * σ) * ((φ g : ℂ) * swapQuad (hermOfCoord (zeroPair g a b) + (E.B + E.M₂))
        ((E₂ : ℂ) + (η : ℂ) * I) b a) +
      (c₂' * σ * sgn) * ((φ g : ℂ) * swapQuad (hermOfCoord (zeroPair g a b) + (E.B + E.M₂))
        ((E₂ : ℂ) + (η : ℂ) * I) a b)
    let F₁ : (Fin N × Fin N → ℝ) → ℂ := fun g ↦
      (c₁' * σ) * ((φ g : ℂ) * swapQuad (hermOfCoord (zeroPair g a b) + (E.B + E.M₂))
        ((E₁ : ℂ) + (η : ℂ) * I) b a) +
      (c₁' * σ * sgn) * ((φ g : ℂ) * swapQuad (hermOfCoord (zeroPair g a b) + (E.B + E.M₂))
        ((E₁ : ℂ) + (η : ℂ) * I) a b)
    have hF₂_int : Integrable F₂ (Measure.pi E.ν) := (h2ba.1.const_mul _).add (h2ab.1.const_mul _)
    have hF₁_int : Integrable F₁ (Measure.pi E.ν) := (h1ba.1.const_mul _).add (h1ab.1.const_mul _)
    have hrewrite (g : Fin N × Fin N → ℝ) :
        -(1 / Real.pi) * φ g *
          ((c₂' * σ * (swapQuad (hermOfCoord (zeroPair g a b) + (E.B + E.M₂))
              ((E₂ : ℂ) + (η : ℂ) * I) b a +
            sgn * swapQuad (hermOfCoord (zeroPair g a b) + (E.B + E.M₂))
              ((E₂ : ℂ) + (η : ℂ) * I) a b)).im -
          (c₁' * σ * (swapQuad (hermOfCoord (zeroPair g a b) + (E.B + E.M₂))
              ((E₁ : ℂ) + (η : ℂ) * I) b a +
            sgn * swapQuad (hermOfCoord (zeroPair g a b) + (E.B + E.M₂))
              ((E₁ : ℂ) + (η : ℂ) * I) a b)).im) =
        -(1 / Real.pi) * ((F₂ g - F₁ g).im) := by
      have h2 : (F₂ g).im = φ g * (c₂' * σ *
          (swapQuad (hermOfCoord (zeroPair g a b) + (E.B + E.M₂))
              ((E₂ : ℂ) + (η : ℂ) * I) b a +
            sgn * swapQuad (hermOfCoord (zeroPair g a b) + (E.B + E.M₂))
              ((E₂ : ℂ) + (η : ℂ) * I) a b)).im := by
        have : F₂ g = (φ g : ℂ) * (c₂' * σ *
            (swapQuad (hermOfCoord (zeroPair g a b) + (E.B + E.M₂))
                ((E₂ : ℂ) + (η : ℂ) * I) b a +
              sgn * swapQuad (hermOfCoord (zeroPair g a b) + (E.B + E.M₂))
                ((E₂ : ℂ) + (η : ℂ) * I) a b)) := by dsimp only [F₂]; ring
        rw [this, Complex.im_ofReal_mul]
      have h1 : (F₁ g).im = φ g * (c₁' * σ *
          (swapQuad (hermOfCoord (zeroPair g a b) + (E.B + E.M₂))
              ((E₁ : ℂ) + (η : ℂ) * I) b a +
            sgn * swapQuad (hermOfCoord (zeroPair g a b) + (E.B + E.M₂))
              ((E₁ : ℂ) + (η : ℂ) * I) a b)).im := by
        have : F₁ g = (φ g : ℂ) * (c₁' * σ *
            (swapQuad (hermOfCoord (zeroPair g a b) + (E.B + E.M₂))
                ((E₁ : ℂ) + (η : ℂ) * I) b a +
              sgn * swapQuad (hermOfCoord (zeroPair g a b) + (E.B + E.M₂))
                ((E₁ : ℂ) + (η : ℂ) * I) a b)) := by dsimp only [F₁]; ring
        rw [this, Complex.im_ofReal_mul]
      rw [Complex.sub_im, h2, h1]; ring
    simp_rw [hrewrite]
    rw [integral_const_mul, abs_mul, abs_neg, abs_of_pos (one_div_pos.mpr Real.pi_pos)]
    have him_comm : ∫ g, (F₂ g - F₁ g).im ∂(Measure.pi E.ν) =
        (∫ g, (F₂ g - F₁ g) ∂(Measure.pi E.ν)).im :=
      Complex.imCLM.integral_comp_comm (hF₂_int.sub hF₁_int)
    rw [him_comm]
    have hnorm_F₂ : ‖∫ g, F₂ g ∂(Measure.pi E.ν)‖ ≤
        2 * ‖c₂'‖ * (edgeCutoffDerivMax * (R_a * R_b / η)) := by
      rw [integral_add (h2ba.1.const_mul _) (h2ab.1.const_mul _),
        integral_const_mul, integral_const_mul]
      calc _ ≤ ‖(c₂' * σ) * ∫ g, (φ g : ℂ) * swapQuad (hermOfCoord (zeroPair g a b) +
              (E.B + E.M₂)) ((E₂ : ℂ) + (η : ℂ) * I) b a ∂(Measure.pi E.ν)‖ +
            ‖(c₂' * σ * sgn) * ∫ g, (φ g : ℂ) * swapQuad (hermOfCoord (zeroPair g a b) +
              (E.B + E.M₂)) ((E₂ : ℂ) + (η : ℂ) * I) a b ∂(Measure.pi E.ν)‖ := norm_add_le _ _
        _ = ‖c₂' * σ‖ * ‖∫ g, (φ g : ℂ) * swapQuad (hermOfCoord (zeroPair g a b) +
              (E.B + E.M₂)) ((E₂ : ℂ) + (η : ℂ) * I) b a ∂(Measure.pi E.ν)‖ +
            ‖c₂' * σ * sgn‖ * ‖∫ g, (φ g : ℂ) * swapQuad (hermOfCoord (zeroPair g a b) +
              (E.B + E.M₂)) ((E₂ : ℂ) + (η : ℂ) * I) a b ∂(Measure.pi E.ν)‖ := by
            rw [norm_mul (c₂' * σ), norm_mul (c₂' * σ * sgn)]
        _ ≤ ‖c₂'‖ * (edgeCutoffDerivMax * (R_a * R_b / η)) +
            ‖c₂'‖ * (edgeCutoffDerivMax * (R_a * R_b / η)) := by
            rw [norm_mul, norm_mul, norm_mul, hσ, hsgn, mul_one, mul_one]
            exact add_le_add (mul_le_mul_of_nonneg_left h2ba.2 (norm_nonneg _))
              (mul_le_mul_of_nonneg_left h2ab.2 (norm_nonneg _))
        _ = 2 * ‖c₂'‖ * (edgeCutoffDerivMax * (R_a * R_b / η)) := by ring
    have hnorm_F₁ : ‖∫ g, F₁ g ∂(Measure.pi E.ν)‖ ≤
        2 * ‖c₁'‖ * (edgeCutoffDerivMax * (R_a * R_b / η)) := by
      rw [integral_add (h1ba.1.const_mul _) (h1ab.1.const_mul _),
        integral_const_mul, integral_const_mul]
      calc _ ≤ ‖(c₁' * σ) * ∫ g, (φ g : ℂ) * swapQuad (hermOfCoord (zeroPair g a b) +
              (E.B + E.M₂)) ((E₁ : ℂ) + (η : ℂ) * I) b a ∂(Measure.pi E.ν)‖ +
            ‖(c₁' * σ * sgn) * ∫ g, (φ g : ℂ) * swapQuad (hermOfCoord (zeroPair g a b) +
              (E.B + E.M₂)) ((E₁ : ℂ) + (η : ℂ) * I) a b ∂(Measure.pi E.ν)‖ := norm_add_le _ _
        _ = ‖c₁' * σ‖ * ‖∫ g, (φ g : ℂ) * swapQuad (hermOfCoord (zeroPair g a b) +
              (E.B + E.M₂)) ((E₁ : ℂ) + (η : ℂ) * I) b a ∂(Measure.pi E.ν)‖ +
            ‖c₁' * σ * sgn‖ * ‖∫ g, (φ g : ℂ) * swapQuad (hermOfCoord (zeroPair g a b) +
              (E.B + E.M₂)) ((E₁ : ℂ) + (η : ℂ) * I) a b ∂(Measure.pi E.ν)‖ := by
            rw [norm_mul (c₁' * σ), norm_mul (c₁' * σ * sgn)]
        _ ≤ ‖c₁'‖ * (edgeCutoffDerivMax * (R_a * R_b / η)) +
            ‖c₁'‖ * (edgeCutoffDerivMax * (R_a * R_b / η)) := by
            rw [norm_mul, norm_mul, norm_mul, hσ, hsgn, mul_one, mul_one]
            exact add_le_add (mul_le_mul_of_nonneg_left h1ba.2 (norm_nonneg _))
              (mul_le_mul_of_nonneg_left h1ab.2 (norm_nonneg _))
        _ = 2 * ‖c₁'‖ * (edgeCutoffDerivMax * (R_a * R_b / η)) := by ring
    have hsub_n : |(∫ g, (F₂ g - F₁ g) ∂(Measure.pi E.ν)).im| ≤
        2 * (‖c₁'‖ + ‖c₂'‖) * (edgeCutoffDerivMax * (R_a * R_b / η)) := by
      calc _ ≤ ‖∫ g, (F₂ g - F₁ g) ∂(Measure.pi E.ν)‖ := Complex.abs_im_le_norm _
        _ = ‖(∫ g, F₂ g ∂(Measure.pi E.ν)) - (∫ g, F₁ g ∂(Measure.pi E.ν))‖ := by
            rw [integral_sub hF₂_int hF₁_int]
        _ ≤ ‖∫ g, F₂ g ∂(Measure.pi E.ν)‖ + ‖∫ g, F₁ g ∂(Measure.pi E.ν)‖ := norm_sub_le _ _
        _ ≤ 2 * (‖c₁'‖ + ‖c₂'‖) * (edgeCutoffDerivMax * (R_a * R_b / η)) := by linarith
    have hnn : 0 ≤ edgeCutoffDerivMax * (‖c₁'‖ + ‖c₂'‖) * (R_a * R_b / η) := by
      have hMpos := edgeCutoffDerivMax_pos.le; positivity
    calc (1 / Real.pi) * |(∫ g, (F₂ g - F₁ g) ∂(Measure.pi E.ν)).im|
        ≤ (1 / Real.pi) * (2 * (‖c₁'‖ + ‖c₂'‖) * (edgeCutoffDerivMax * (R_a * R_b / η))) :=
          mul_le_mul_of_nonneg_left hsub_n (by positivity)
      _ = (2 / Real.pi) * (edgeCutoffDerivMax * (‖c₁'‖ + ‖c₂'‖) * (R_a * R_b / η)) := by ring
      _ ≤ 1 * (edgeCutoffDerivMax * (‖c₁'‖ + ‖c₂'‖) * (R_a * R_b / η)) :=
          mul_le_mul_of_nonneg_right h2pi hnn
      _ = edgeCutoffDerivMax * (‖c₁'‖ + ‖c₂'‖) * (R_a * R_b / η) := one_mul _
  refine ⟨?_, ?_⟩
  · simpa [swapLeadRe_def, φ] using hcombine 1 (by simp) 1 (by simp)
  · simpa [swapLeadIm_def, φ, sub_eq_add_neg] using hcombine I Complex.norm_I (-1) (by simp)

/-! ### Section 3: Borel-Measurable 1- and 2-Coordinate Good-Rest Sets -/

/-- Borel-measurable 1-coordinate good-rest event: configurations `g` admitting a positive-measure
set of bounded replacements `|x| ≤ r₀` at coordinate `p` landing in `S`. -/
def goodRest1 {ι : Type*} [DecidableEq ι] (p : ι) (ν : Measure ℝ) (r₀ : ℝ)
    (S : Set (ι → ℝ)) : Set (ι → ℝ) :=
  {g | 0 < ν.real {x : ℝ | |x| ≤ r₀ ∧ Function.update g p x ∈ S}}

/-- Definitional expansion of `goodRest1`. -/
theorem goodRest1_def {ι : Type*} [DecidableEq ι] (p : ι) (ν : Measure ℝ) (r₀ : ℝ)
    (S : Set (ι → ℝ)) :
    goodRest1 p ν r₀ S =
      {g | 0 < ν.real {x : ℝ | |x| ≤ r₀ ∧ Function.update g p x ∈ S}} := by rfl

/-- Any `g ∈ goodRest1 p ν r₀ S` admits a witness `x` with `|x| ≤ r₀` and
`Function.update g p x ∈ S`. -/
theorem exists_mem_of_mem_goodRest1 {ι : Type*} [DecidableEq ι] {p : ι} {ν : Measure ℝ} {r₀ : ℝ}
    {S : Set (ι → ℝ)} {g : ι → ℝ} (hg : g ∈ goodRest1 p ν r₀ S) :
    ∃ x : ℝ, |x| ≤ r₀ ∧ Function.update g p x ∈ S := by
  by_contra hne
  push Not at hne
  have hemp : {x : ℝ | |x| ≤ r₀ ∧ Function.update g p x ∈ S} = ∅ := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    exact hne x
  rw [goodRest1_def, Set.mem_ofPred_eq, hemp, measureReal_empty] at hg
  exact lt_irrefl 0 hg

/-- `goodRest1 p ν r₀ S` is measurable whenever `S` is measurable and `ν` is a probability
measure. -/
theorem measurableSet_goodRest1 {ι : Type*} [DecidableEq ι]
    (p : ι) (ν : Measure ℝ) [IsProbabilityMeasure ν] (r₀ : ℝ)
    {S : Set (ι → ℝ)} (hS : MeasurableSet S) :
    MeasurableSet (goodRest1 p ν r₀ S) := by
  have hmeas_upd : Measurable (fun w : (ι → ℝ) × ℝ ↦ Function.update w.1 p w.2) :=
    measurable_pi_iff.mpr fun i ↦ by
      by_cases hi : i = p
      · subst hi; simp only [Function.update_self]; exact measurable_snd
      · simp only [Function.update_of_ne hi]; exact (measurable_pi_apply i).comp measurable_fst
  have hset : MeasurableSet {w : (ι → ℝ) × ℝ | |w.2| ≤ r₀ ∧ Function.update w.1 p w.2 ∈ S} :=
    (measurableSet_le (continuous_abs.measurable.comp measurable_snd) measurable_const).inter
      (hS.preimage hmeas_upd)
  have hmeas_lin : Measurable (fun g : ι → ℝ ↦
      ∫⁻ x : ℝ, {w : (ι → ℝ) × ℝ | |w.2| ≤ r₀ ∧ Function.update w.1 p w.2 ∈ S}.indicator 1 (g, x)
        ∂ν) :=
    Measurable.lintegral_prod_right' (measurable_const.indicator hset)
  have heq : goodRest1 p ν r₀ S =
      (fun g : ι → ℝ ↦ (∫⁻ x : ℝ,
        {w : (ι → ℝ) × ℝ | |w.2| ≤ r₀ ∧ Function.update w.1 p w.2 ∈ S}.indicator 1 (g, x)
          ∂ν).toReal) ⁻¹' Set.Ioi 0 := by
    ext g
    rw [goodRest1_def, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Ioi, Measure.real_def]
    have hind : (fun x : ℝ ↦
        {w : (ι → ℝ) × ℝ | |w.2| ≤ r₀ ∧ Function.update w.1 p w.2 ∈ S}.indicator
          (1 : (ι → ℝ) × ℝ → ℝ≥0∞) (g, x)) =
        {x : ℝ | |x| ≤ r₀ ∧ Function.update g p x ∈ S}.indicator 1 := by
      funext x
      by_cases hx : |x| ≤ r₀ ∧ Function.update g p x ∈ S
      · rw [Set.indicator_of_mem (show (g, x) ∈ {w : (ι → ℝ) × ℝ |
            |w.2| ≤ r₀ ∧ Function.update w.1 p w.2 ∈ S} from hx),
          Set.indicator_of_mem (show x ∈ {x : ℝ |
            |x| ≤ r₀ ∧ Function.update g p x ∈ S} from hx)]; rfl
      · rw [Set.indicator_of_notMem (show (g, x) ∉ {w : (ι → ℝ) × ℝ |
            |w.2| ≤ r₀ ∧ Function.update w.1 p w.2 ∈ S} from hx),
          Set.indicator_of_notMem (show x ∉ {x : ℝ |
            |x| ≤ r₀ ∧ Function.update g p x ∈ S} from hx)]
    have hslice : MeasurableSet {x : ℝ | |x| ≤ r₀ ∧ Function.update g p x ∈ S} :=
      (measurableSet_le continuous_abs.measurable measurable_const).inter
        (hS.preimage (hmeas_upd.comp (measurable_const.prodMk measurable_id)))
    rw [hind, lintegral_indicator_one hslice]
  rw [heq]
  exact measurableSet_Ioi.preimage (ENNReal.measurable_toReal.comp hmeas_lin)

/-- Chebyshev-type complement bound for `goodRest1`: if `ν.real {x | |x| ≤ r₀} ≥ 1 / 2`, then
`(Measure.pi μ).real (goodRest1 p (μ p) r₀ S)ᶜ ≤ 2 * (Measure.pi μ).real Sᶜ`. -/
theorem measureReal_goodRest1_compl_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : ι → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)] (p : ι) {r₀ : ℝ}
    (hr₀ : (1 / 2 : ℝ) ≤ (μ p).real {x : ℝ | |x| ≤ r₀})
    {S : Set (ι → ℝ)} (hS : MeasurableSet S) :
    (Measure.pi μ).real (goodRest1 p (μ p) r₀ S)ᶜ ≤ 2 * (Measure.pi μ).real Sᶜ := by
  have hmeas_upd : Measurable (fun w : (ι → ℝ) × ℝ ↦ Function.update w.1 p w.2) :=
    measurable_pi_iff.mpr fun i ↦ by
      by_cases hi : i = p
      · subst hi; simp only [Function.update_self]; exact measurable_snd
      · simp only [Function.update_of_ne hi]; exact (measurable_pi_apply i).comp measurable_fst
  have hSc_pre : MeasurableSet {w : (ι → ℝ) × ℝ | Function.update w.1 p w.2 ∈ Sᶜ} :=
    hS.compl.preimage hmeas_upd
  have hB_enn : ENNReal.ofReal (1 / 2) ≤ μ p {x : ℝ | |x| ≤ r₀} := by
    rw [Measure.real_def] at hr₀
    calc ENNReal.ofReal (1 / 2) ≤ ENNReal.ofReal ((μ p {x : ℝ | |x| ≤ r₀}).toReal) :=
          ENNReal.ofReal_le_ofReal hr₀
      _ = μ p {x : ℝ | |x| ≤ r₀} := ENNReal.ofReal_toReal (measure_ne_top _ _)
  have hstep : ENNReal.ofReal (1 / 2) * Measure.pi μ (goodRest1 p (μ p) r₀ S)ᶜ ≤
      Measure.pi μ Sᶜ := by
    have hpt (g : ι → ℝ) :
        (goodRest1 p (μ p) r₀ S)ᶜ.indicator (fun _ ↦ ENNReal.ofReal (1 / 2)) g ≤
        ∫⁻ x : ℝ, {w : (ι → ℝ) × ℝ | Function.update w.1 p w.2 ∈ Sᶜ}.indicator 1 (g, x)
          ∂(μ p) := by
      by_cases hg : g ∈ (goodRest1 p (μ p) r₀ S)ᶜ
      · rw [Set.indicator_of_mem hg]
        have hzero : μ p {x : ℝ | |x| ≤ r₀ ∧ Function.update g p x ∈ S} = 0 := by
          rw [Set.mem_compl_iff, goodRest1_def, Set.mem_ofPred_eq, not_lt] at hg
          have h0 : (μ p).real {x : ℝ | |x| ≤ r₀ ∧ Function.update g p x ∈ S} = 0 :=
            le_antisymm hg measureReal_nonneg
          rw [Measure.real_def, ENNReal.toReal_eq_zero_iff] at h0
          exact h0.resolve_right (measure_ne_top _ _)
        have hsub : {x : ℝ | |x| ≤ r₀} ⊆
            {x : ℝ | |x| ≤ r₀ ∧ Function.update g p x ∈ S} ∪
              {x : ℝ | Function.update g p x ∈ Sᶜ} := fun x hx ↦ by
          by_cases hxs : Function.update g p x ∈ S
          · exact Or.inl ⟨hx, hxs⟩
          · exact Or.inr hxs
        have hslice : MeasurableSet {x : ℝ | Function.update g p x ∈ Sᶜ} :=
          hS.compl.preimage (hmeas_upd.comp (measurable_const.prodMk measurable_id))
        have hind : (fun x : ℝ ↦ {w : (ι → ℝ) × ℝ | Function.update w.1 p w.2 ∈ Sᶜ}.indicator
            (1 : (ι → ℝ) × ℝ → ℝ≥0∞) (g, x)) =
            {x : ℝ | Function.update g p x ∈ Sᶜ}.indicator 1 := by
          funext x
          by_cases hx : Function.update g p x ∈ Sᶜ
          · rw [Set.indicator_of_mem (show (g, x) ∈ {w : (ι → ℝ) × ℝ |
                Function.update w.1 p w.2 ∈ Sᶜ} from hx),
              Set.indicator_of_mem (show x ∈ {x : ℝ |
                Function.update g p x ∈ Sᶜ} from hx)]; rfl
          · rw [Set.indicator_of_notMem (show (g, x) ∉ {w : (ι → ℝ) × ℝ |
                Function.update w.1 p w.2 ∈ Sᶜ} from hx),
              Set.indicator_of_notMem (show x ∉ {x : ℝ |
                Function.update g p x ∈ Sᶜ} from hx)]
        rw [hind, lintegral_indicator_one hslice]
        calc ENNReal.ofReal (1 / 2) ≤ μ p {x : ℝ | |x| ≤ r₀} := hB_enn
          _ ≤ μ p ({x : ℝ | |x| ≤ r₀ ∧ Function.update g p x ∈ S} ∪
                {x : ℝ | Function.update g p x ∈ Sᶜ}) := measure_mono hsub
          _ ≤ μ p {x : ℝ | |x| ≤ r₀ ∧ Function.update g p x ∈ S} +
                μ p {x : ℝ | Function.update g p x ∈ Sᶜ} := measure_union_le _ _
          _ = μ p {x : ℝ | Function.update g p x ∈ Sᶜ} := by rw [hzero, zero_add]
      · rw [Set.indicator_of_notMem hg]; exact bot_le
    have hton : ∫⁻ g, ∫⁻ x : ℝ,
          {w : (ι → ℝ) × ℝ | Function.update w.1 p w.2 ∈ Sᶜ}.indicator 1 (g, x) ∂(μ p)
          ∂(Measure.pi μ) = Measure.pi μ Sᶜ := by
      have hprod := lintegral_prod (μ := Measure.pi μ) (ν := μ p)
        ({w : (ι → ℝ) × ℝ | Function.update w.1 p w.2 ∈ Sᶜ}.indicator (1 : (ι → ℝ) × ℝ → ℝ≥0∞))
        (measurable_const.indicator hSc_pre).aemeasurable
      rw [← hprod, lintegral_indicator_one hSc_pre]
      have hmap := map_update_prod_pi_eq μ p (μ p)
      rw [Function.update_eq_self] at hmap
      conv_rhs => rw [← hmap, Measure.map_apply hmeas_upd hS.compl]
      rfl
    have hG_m := (measurableSet_goodRest1 p (μ p) r₀ hS).compl
    calc ENNReal.ofReal (1 / 2) * Measure.pi μ (goodRest1 p (μ p) r₀ S)ᶜ
        = ∫⁻ g, (goodRest1 p (μ p) r₀ S)ᶜ.indicator (fun _ ↦ ENNReal.ofReal (1 / 2)) g
            ∂(Measure.pi μ) := by rw [lintegral_indicator_const hG_m]
      _ ≤ ∫⁻ g, ∫⁻ x : ℝ,
            {w : (ι → ℝ) × ℝ | Function.update w.1 p w.2 ∈ Sᶜ}.indicator 1 (g, x) ∂(μ p)
            ∂(Measure.pi μ) := lintegral_mono hpt
      _ = Measure.pi μ Sᶜ := hton
  have hreal := ENNReal.toReal_mono (measure_ne_top _ _) hstep
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num)] at hreal
  rw [Measure.real_def, Measure.real_def]
  linarith

/-- Borel-measurable 2-coordinate good-rest event for distinct coordinates `p ≠ q`. -/
def goodRest2 {ι : Type*} [DecidableEq ι] (p q : ι) (ν₁ ν₂ : Measure ℝ) (r₀ : ℝ)
    (S : Set (ι → ℝ)) : Set (ι → ℝ) :=
  {g | 0 < (ν₁.prod ν₂).real {w : ℝ × ℝ | |w.1| ≤ r₀ ∧ |w.2| ≤ r₀ ∧
    Function.update (Function.update g p w.1) q w.2 ∈ S}}

/-- Definitional expansion of `goodRest2`. -/
theorem goodRest2_def {ι : Type*} [DecidableEq ι] (p q : ι) (ν₁ ν₂ : Measure ℝ) (r₀ : ℝ)
    (S : Set (ι → ℝ)) :
    goodRest2 p q ν₁ ν₂ r₀ S =
      {g | 0 < (ν₁.prod ν₂).real {w : ℝ × ℝ | |w.1| ≤ r₀ ∧ |w.2| ≤ r₀ ∧
        Function.update (Function.update g p w.1) q w.2 ∈ S}} := by rfl

/-- Any `g ∈ goodRest2 p q ν₁ ν₂ r₀ S` admits witnesses `x, y` with `|x| ≤ r₀`, `|y| ≤ r₀`, and
`Function.update (Function.update g p x) q y ∈ S`. -/
theorem exists_mem_of_mem_goodRest2 {ι : Type*} [DecidableEq ι] {p q : ι} {ν₁ ν₂ : Measure ℝ}
    {r₀ : ℝ} {S : Set (ι → ℝ)} {g : ι → ℝ} (hg : g ∈ goodRest2 p q ν₁ ν₂ r₀ S) :
    ∃ x y : ℝ, |x| ≤ r₀ ∧ |y| ≤ r₀ ∧ Function.update (Function.update g p x) q y ∈ S := by
  by_contra hne
  push Not at hne
  have hemp : {w : ℝ × ℝ | |w.1| ≤ r₀ ∧ |w.2| ≤ r₀ ∧
      Function.update (Function.update g p w.1) q w.2 ∈ S} = ∅ := by
    ext ⟨x, y⟩
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    exact hne x y
  rw [goodRest2_def, Set.mem_ofPred_eq, hemp, measureReal_empty] at hg
  exact lt_irrefl 0 hg

/-- `goodRest2 p q ν₁ ν₂ r₀ S` is measurable whenever `S` is measurable and `ν₁, ν₂` are
probability measures. -/
theorem measurableSet_goodRest2 {ι : Type*} [DecidableEq ι]
    (p q : ι) (ν₁ ν₂ : Measure ℝ) [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂] (r₀ : ℝ)
    {S : Set (ι → ℝ)} (hS : MeasurableSet S) :
    MeasurableSet (goodRest2 p q ν₁ ν₂ r₀ S) := by
  have hmeas_upd : Measurable (fun u : (ι → ℝ) × ℝ × ℝ ↦
      Function.update (Function.update u.1 p u.2.1) q u.2.2) :=
    measurable_pi_iff.mpr fun i ↦ by
      by_cases hq : i = q
      · subst hq; simp only [Function.update_self]; exact measurable_snd.comp measurable_snd
      · simp only [Function.update_of_ne hq]
        by_cases hp : i = p
        · subst hp; simp only [Function.update_self]; exact measurable_fst.comp measurable_snd
        · simp only [Function.update_of_ne hp]; exact (measurable_pi_apply i).comp measurable_fst
  have hset : MeasurableSet {u : (ι → ℝ) × ℝ × ℝ | |u.2.1| ≤ r₀ ∧ |u.2.2| ≤ r₀ ∧
      Function.update (Function.update u.1 p u.2.1) q u.2.2 ∈ S} :=
    (measurableSet_le (continuous_abs.measurable.comp (measurable_fst.comp measurable_snd))
        measurable_const).inter
      ((measurableSet_le (continuous_abs.measurable.comp (measurable_snd.comp measurable_snd))
        measurable_const).inter (hS.preimage hmeas_upd))
  have hmeas_lin : Measurable (fun g : ι → ℝ ↦
      ∫⁻ w : ℝ × ℝ, {u : (ι → ℝ) × ℝ × ℝ | |u.2.1| ≤ r₀ ∧ |u.2.2| ≤ r₀ ∧
        Function.update (Function.update u.1 p u.2.1) q u.2.2 ∈ S}.indicator 1 (g, w)
        ∂(ν₁.prod ν₂)) :=
    Measurable.lintegral_prod_right' (measurable_const.indicator hset)
  have heq : goodRest2 p q ν₁ ν₂ r₀ S =
      (fun g : ι → ℝ ↦ (∫⁻ w : ℝ × ℝ, {u : (ι → ℝ) × ℝ × ℝ | |u.2.1| ≤ r₀ ∧ |u.2.2| ≤ r₀ ∧
        Function.update (Function.update u.1 p u.2.1) q u.2.2 ∈ S}.indicator 1 (g, w)
        ∂(ν₁.prod ν₂)).toReal) ⁻¹' Set.Ioi 0 := by
    ext g
    rw [goodRest2_def, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Ioi, Measure.real_def]
    have hind : (fun w : ℝ × ℝ ↦ {u : (ι → ℝ) × ℝ × ℝ | |u.2.1| ≤ r₀ ∧ |u.2.2| ≤ r₀ ∧
        Function.update (Function.update u.1 p u.2.1) q u.2.2 ∈ S}.indicator
          (1 : (ι → ℝ) × ℝ × ℝ → ℝ≥0∞) (g, w)) =
        {w : ℝ × ℝ | |w.1| ≤ r₀ ∧ |w.2| ≤ r₀ ∧
          Function.update (Function.update g p w.1) q w.2 ∈ S}.indicator 1 := by
      funext w
      by_cases hw : |w.1| ≤ r₀ ∧ |w.2| ≤ r₀ ∧ Function.update (Function.update g p w.1) q w.2 ∈ S
      · rw [Set.indicator_of_mem (show (g, w) ∈ {u : (ι → ℝ) × ℝ × ℝ |
            |u.2.1| ≤ r₀ ∧ |u.2.2| ≤ r₀ ∧
            Function.update (Function.update u.1 p u.2.1) q u.2.2 ∈ S} from hw),
          Set.indicator_of_mem (show w ∈ {w : ℝ × ℝ | |w.1| ≤ r₀ ∧ |w.2| ≤ r₀ ∧
            Function.update (Function.update g p w.1) q w.2 ∈ S} from hw)]; rfl
      · rw [Set.indicator_of_notMem (show (g, w) ∉ {u : (ι → ℝ) × ℝ × ℝ |
            |u.2.1| ≤ r₀ ∧ |u.2.2| ≤ r₀ ∧
            Function.update (Function.update u.1 p u.2.1) q u.2.2 ∈ S} from hw),
          Set.indicator_of_notMem (show w ∉ {w : ℝ × ℝ | |w.1| ≤ r₀ ∧ |w.2| ≤ r₀ ∧
            Function.update (Function.update g p w.1) q w.2 ∈ S} from hw)]
    have hslice : MeasurableSet {w : ℝ × ℝ | |w.1| ≤ r₀ ∧ |w.2| ≤ r₀ ∧
        Function.update (Function.update g p w.1) q w.2 ∈ S} :=
      (measurableSet_le (continuous_abs.measurable.comp measurable_fst) measurable_const).inter
        ((measurableSet_le (continuous_abs.measurable.comp measurable_snd) measurable_const).inter
          (hS.preimage (hmeas_upd.comp (measurable_const.prodMk measurable_id))))
    rw [hind, lintegral_indicator_one hslice]
  rw [heq]
  exact measurableSet_Ioi.preimage (ENNReal.measurable_toReal.comp hmeas_lin)

/-- Chebyshev-type complement bound for `goodRest2`: if `((μ p).prod (μ q)).real {w | |w.1| ≤ r₀ ∧
|w.2| ≤ r₀} ≥ 1 / 2` (`p ≠ q`), then
`(Measure.pi μ).real (goodRest2 p q (μ p) (μ q) r₀ S)ᶜ ≤ 2 * (Measure.pi μ).real Sᶜ`. -/
theorem measureReal_goodRest2_compl_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : ι → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)] {p q : ι} (hpq : p ≠ q) {r₀ : ℝ}
    (hr₀ : (1 / 2 : ℝ) ≤ ((μ p).prod (μ q)).real {w : ℝ × ℝ | |w.1| ≤ r₀ ∧ |w.2| ≤ r₀})
    {S : Set (ι → ℝ)} (hS : MeasurableSet S) :
    (Measure.pi μ).real (goodRest2 p q (μ p) (μ q) r₀ S)ᶜ ≤ 2 * (Measure.pi μ).real Sᶜ := by
  have hmeas_upd : Measurable (fun u : (ι → ℝ) × ℝ × ℝ ↦
      Function.update (Function.update u.1 p u.2.1) q u.2.2) :=
    measurable_pi_iff.mpr fun i ↦ by
      by_cases hq : i = q
      · subst hq; simp only [Function.update_self]; exact measurable_snd.comp measurable_snd
      · simp only [Function.update_of_ne hq]
        by_cases hp : i = p
        · subst hp; simp only [Function.update_self]; exact measurable_fst.comp measurable_snd
        · simp only [Function.update_of_ne hp]; exact (measurable_pi_apply i).comp measurable_fst
  have hSc_pre : MeasurableSet
      {u : (ι → ℝ) × ℝ × ℝ | Function.update (Function.update u.1 p u.2.1) q u.2.2 ∈ Sᶜ} :=
    hS.compl.preimage hmeas_upd
  have hB_enn :
      ENNReal.ofReal (1 / 2) ≤ ((μ p).prod (μ q)) {w : ℝ × ℝ | |w.1| ≤ r₀ ∧ |w.2| ≤ r₀} := by
    rw [Measure.real_def] at hr₀
    calc ENNReal.ofReal (1 / 2) ≤
          ENNReal.ofReal
            ((((μ p).prod (μ q)) {w : ℝ × ℝ | |w.1| ≤ r₀ ∧ |w.2| ≤ r₀}).toReal) :=
            ENNReal.ofReal_le_ofReal hr₀
      _ = ((μ p).prod (μ q)) {w : ℝ × ℝ | |w.1| ≤ r₀ ∧ |w.2| ≤ r₀} :=
            ENNReal.ofReal_toReal (measure_ne_top _ _)
  have hstep : ENNReal.ofReal (1 / 2) * Measure.pi μ (goodRest2 p q (μ p) (μ q) r₀ S)ᶜ ≤
      Measure.pi μ Sᶜ := by
    have hpt (g : ι → ℝ) :
        (goodRest2 p q (μ p) (μ q) r₀ S)ᶜ.indicator (fun _ ↦ ENNReal.ofReal (1 / 2)) g ≤
        ∫⁻ w : ℝ × ℝ, {u : (ι → ℝ) × ℝ × ℝ |
          Function.update (Function.update u.1 p u.2.1) q u.2.2 ∈ Sᶜ}.indicator 1 (g, w)
          ∂((μ p).prod (μ q)) := by
      by_cases hg : g ∈ (goodRest2 p q (μ p) (μ q) r₀ S)ᶜ
      · rw [Set.indicator_of_mem hg]
        have hzero : ((μ p).prod (μ q)) {w : ℝ × ℝ | |w.1| ≤ r₀ ∧ |w.2| ≤ r₀ ∧
            Function.update (Function.update g p w.1) q w.2 ∈ S} = 0 := by
          rw [Set.mem_compl_iff, goodRest2_def, Set.mem_ofPred_eq, not_lt] at hg
          have h0 : ((μ p).prod (μ q)).real {w : ℝ × ℝ | |w.1| ≤ r₀ ∧ |w.2| ≤ r₀ ∧
              Function.update (Function.update g p w.1) q w.2 ∈ S} = 0 :=
            le_antisymm hg measureReal_nonneg
          rw [Measure.real_def, ENNReal.toReal_eq_zero_iff] at h0
          exact h0.resolve_right (measure_ne_top _ _)
        have hsub : {w : ℝ × ℝ | |w.1| ≤ r₀ ∧ |w.2| ≤ r₀} ⊆
            {w : ℝ × ℝ | |w.1| ≤ r₀ ∧ |w.2| ≤ r₀ ∧
              Function.update (Function.update g p w.1) q w.2 ∈ S} ∪
              {w : ℝ × ℝ | Function.update (Function.update g p w.1) q w.2 ∈ Sᶜ} := fun w hw ↦ by
          by_cases hws : Function.update (Function.update g p w.1) q w.2 ∈ S
          · exact Or.inl ⟨hw.1, hw.2, hws⟩
          · exact Or.inr hws
        have hslice : MeasurableSet
            {w : ℝ × ℝ | Function.update (Function.update g p w.1) q w.2 ∈ Sᶜ} :=
          hS.compl.preimage (hmeas_upd.comp (measurable_const.prodMk measurable_id))
        have hind : (fun w : ℝ × ℝ ↦ {u : (ι → ℝ) × ℝ × ℝ |
            Function.update (Function.update u.1 p u.2.1) q u.2.2 ∈ Sᶜ}.indicator
              (1 : (ι → ℝ) × ℝ × ℝ → ℝ≥0∞) (g, w)) =
            {w : ℝ × ℝ | Function.update (Function.update g p w.1) q w.2 ∈ Sᶜ}.indicator 1 := by
          funext w
          by_cases hw : Function.update (Function.update g p w.1) q w.2 ∈ Sᶜ
          · rw [Set.indicator_of_mem (show (g, w) ∈ {u : (ι → ℝ) × ℝ × ℝ |
                Function.update (Function.update u.1 p u.2.1) q u.2.2 ∈ Sᶜ} from hw),
              Set.indicator_of_mem (show w ∈ {w : ℝ × ℝ |
                Function.update (Function.update g p w.1) q w.2 ∈ Sᶜ} from hw)]; rfl
          · rw [Set.indicator_of_notMem (show (g, w) ∉ {u : (ι → ℝ) × ℝ × ℝ |
                Function.update (Function.update u.1 p u.2.1) q u.2.2 ∈ Sᶜ} from hw),
              Set.indicator_of_notMem (show w ∉ {w : ℝ × ℝ |
                Function.update (Function.update g p w.1) q w.2 ∈ Sᶜ} from hw)]
        rw [hind, lintegral_indicator_one hslice]
        calc ENNReal.ofReal (1 / 2)
            ≤ ((μ p).prod (μ q)) {w : ℝ × ℝ | |w.1| ≤ r₀ ∧ |w.2| ≤ r₀} := hB_enn
          _ ≤ ((μ p).prod (μ q)) ({w : ℝ × ℝ | |w.1| ≤ r₀ ∧ |w.2| ≤ r₀ ∧
                Function.update (Function.update g p w.1) q w.2 ∈ S} ∪
                {w : ℝ × ℝ | Function.update (Function.update g p w.1) q w.2 ∈ Sᶜ}) :=
              measure_mono hsub
          _ ≤ ((μ p).prod (μ q)) {w : ℝ × ℝ | |w.1| ≤ r₀ ∧ |w.2| ≤ r₀ ∧
                Function.update (Function.update g p w.1) q w.2 ∈ S} +
              ((μ p).prod (μ q)) {w : ℝ × ℝ | Function.update (Function.update g p w.1) q w.2 ∈ Sᶜ}
              := measure_union_le _ _
          _ = ((μ p).prod (μ q)) {w : ℝ × ℝ | Function.update (Function.update g p w.1) q w.2 ∈ Sᶜ}
              := by rw [hzero, zero_add]
      · rw [Set.indicator_of_notMem hg]; exact bot_le
    have hton : ∫⁻ g, ∫⁻ w : ℝ × ℝ, {u : (ι → ℝ) × ℝ × ℝ |
          Function.update (Function.update u.1 p u.2.1) q u.2.2 ∈ Sᶜ}.indicator 1 (g, w)
          ∂((μ p).prod (μ q)) ∂(Measure.pi μ) = Measure.pi μ Sᶜ := by
      have hprod := lintegral_prod (μ := Measure.pi μ) (ν := (μ p).prod (μ q))
        ({u : (ι → ℝ) × ℝ × ℝ |
          Function.update (Function.update u.1 p u.2.1) q u.2.2 ∈ Sᶜ}.indicator
            (1 : (ι → ℝ) × ℝ × ℝ → ℝ≥0∞))
        (measurable_const.indicator hSc_pre).aemeasurable
      rw [← hprod, lintegral_indicator_one hSc_pre]
      have hmap := map_update_update_prod_pi_eq μ hpq (μ p) (μ q)
      have hupd : Function.update (Function.update μ p (μ p)) q (μ q) = μ := by
        rw [Function.update_eq_self, Function.update_eq_self]
      rw [hupd] at hmap
      conv_rhs => rw [← hmap, Measure.map_apply hmeas_upd hS.compl]
      rfl
    have hG_m := (measurableSet_goodRest2 p q (μ p) (μ q) r₀ hS).compl
    calc ENNReal.ofReal (1 / 2) * Measure.pi μ (goodRest2 p q (μ p) (μ q) r₀ S)ᶜ
        = ∫⁻ g, (goodRest2 p q (μ p) (μ q) r₀ S)ᶜ.indicator (fun _ ↦ ENNReal.ofReal (1 / 2)) g
            ∂(Measure.pi μ) := by rw [lintegral_indicator_const hG_m]
      _ ≤ ∫⁻ g, ∫⁻ w : ℝ × ℝ, {u : (ι → ℝ) × ℝ × ℝ |
            Function.update (Function.update u.1 p u.2.1) q u.2.2 ∈ Sᶜ}.indicator 1 (g, w)
            ∂((μ p).prod (μ q)) ∂(Measure.pi μ) := lintegral_mono hpt
      _ = Measure.pi μ Sᶜ := hton
  have hreal := ENNReal.toReal_mono (measure_ne_top _ _) hstep
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num)] at hreal
  rw [Measure.real_def, Measure.real_def]
  linarith

end

end ProbabilityTheory
