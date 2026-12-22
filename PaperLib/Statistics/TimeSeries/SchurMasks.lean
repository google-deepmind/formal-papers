module

public import PaperLib.Probability.Tightness
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.LinearAlgebra.Matrix.Hadamard

/-!
# Shifted Block-Diagonal Schur Masks, Quadratic Forms, and Uniform Lipschitz Tightness

This module develops matrix-analysis and probability infrastructure for:

1. Fejér-type shifted block-diagonal Schur masks (`ProbabilityTheory.blockAvgMask`), their
   exact decomposition as averages of block-diagonal projection masks, and the resulting $L^2$
   operator-norm contraction under Hadamard multiplication
   (`ProbabilityTheory.l2OpNorm_hadamard_blockAvgMask_le`).
2. Strictly sub-diagonal dyadic Schur masks (`ProbabilityTheory.strictSubDiagMask`) and their
   logarithmic $L^2$ operator-norm bound
   (`ProbabilityTheory.l2OpNorm_hadamard_strictSubDiagMask_le`).
3. Real quadratic forms (`ProbabilityTheory.realQuadForm`) and $L^2$ operator-norm bilinear and
   perturbation bounds (`ProbabilityTheory.abs_bilinearForm_le`,
   `ProbabilityTheory.abs_realQuadForm_sub_le`, `ProbabilityTheory.abs_apply_le_l2OpNorm`).
4. Uniform convergence in probability over compact metric parameter spaces for Lipschitz-tight
   random functions (`ProbabilityTheory.tendstoInMeasure_iSup_of_lipschitz_tight`,
   `ProbabilityTheory.tendstoInMeasure_iSup_sub_of_lipschitz_tight`), following Davidson (1994),
   Theorems 21.9–21.10.

## Main declarations

- `ProbabilityTheory.blockAvgMask`, `ProbabilityTheory.l2OpNorm_hadamard_blockAvgMask_le`:
  Fejér-type shifted block-diagonal Schur mask and its Hadamard operator-norm contraction.
- `ProbabilityTheory.strictSubDiagMask`,
  `ProbabilityTheory.l2OpNorm_hadamard_strictSubDiagMask_le`: dyadic lower-triangular Schur
  mask and its logarithmic Hadamard operator-norm bound.
- `ProbabilityTheory.realQuadForm`, `ProbabilityTheory.abs_bilinearForm_le`,
  `ProbabilityTheory.abs_realQuadForm_sub_le`, `ProbabilityTheory.abs_apply_le_l2OpNorm`:
  quadratic forms and operator-norm perturbation estimates.
- `ProbabilityTheory.tendstoInMeasure_iSup_of_lipschitz_tight`,
  `ProbabilityTheory.tendstoInMeasure_iSup_sub_of_lipschitz_tight`: uniform convergence in
  probability over compact metric spaces via tightness of Lipschitz moduli.

## References

* P. Yaskov, *A LLN for quadratic forms of stationary sequences*, Probability and Mathematical
  Statistics 38 (2018), no. 2, 293–299.
* J. Davidson, *Stochastic Limit Theory*, Oxford University Press, 1994, Theorems 21.9–21.10.
* Yifu Tang, Claudia Kirch, Jeong Eun Lee, Renate Meyer, *Posterior consistency for the spectral
  density of non-Gaussian stationary time series*, arXiv:2103.01357 (2021) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

open Filter Function MeasureTheory
open scoped ENNReal Matrix NNReal ProbabilityTheory RealInnerProductSpace Topology

namespace ProbabilityTheory

/-! ### Section 1: Shifted Block-Diagonal Schur Masks and Operator-Norm Bounds -/

section SchurMasks

open scoped Matrix.Norms.L2Operator

/-- Fejér-type shifted block-diagonal Schur mask on `Fin n × Fin n` with bandwidth `q`:
`blockAvgMask q n i j = max (1 - |i - j| / q) 0` for `0 < q`, and `0` when `q = 0`. -/
noncomputable def blockAvgMask (q n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j : Fin n ↦
    if q = 0 then 0 else max (1 - (|(i.val : ℤ) - (j.val : ℤ)| : ℝ) / (q : ℝ)) 0

/-- Definitional expansion of `blockAvgMask`. -/
theorem blockAvgMask_def (q n : ℕ) :
    blockAvgMask q n = Matrix.of fun i j : Fin n ↦
      if q = 0 then 0 else max (1 - (|(i.val : ℤ) - (j.val : ℤ)| : ℝ) / (q : ℝ)) 0 := rfl

/-- Entrywise evaluation of `blockAvgMask`. -/
@[simp, grind =]
lemma blockAvgMask_apply (q n : ℕ) (i j : Fin n) :
    blockAvgMask q n i j =
      if q = 0 then 0 else max (1 - (|(i.val : ℤ) - (j.val : ℤ)| : ℝ) / (q : ℝ)) 0 := rfl

/-- Entries of `blockAvgMask` are non-negative. -/
lemma blockAvgMask_nonneg (q n : ℕ) (i j : Fin n) : 0 ≤ blockAvgMask q n i j := by
  by_cases hq : q = 0 <;> simp [hq]

/-- Entries of `blockAvgMask` are bounded above by `1`. -/
lemma blockAvgMask_le_one (q n : ℕ) (i j : Fin n) : blockAvgMask q n i j ≤ 1 := by
  by_cases hq : q = 0
  · simp [hq]
  · simp only [blockAvgMask_apply, hq, ↓reduceIte, max_le_iff, zero_le_one, and_true]
    have hnn : (0 : ℝ) ≤ (|(i.val : ℤ) - (j.val : ℤ)| : ℝ) / (q : ℝ) := by positivity
    linarith

/-- Off-band entries (`q ≤ |i - j|`) of `blockAvgMask` vanish. -/
lemma blockAvgMask_eq_zero_of_le {q n : ℕ} (hq : 0 < q) {i j : Fin n}
    (hij : q ≤ Int.natAbs ((i.val : ℤ) - (j.val : ℤ))) :
    blockAvgMask q n i j = 0 := by
  simp only [blockAvgMask_apply, hq.ne', ↓reduceIte, max_eq_right_iff, sub_nonpos]
  have h1 : (q : ℝ) ≤ (|(i.val : ℤ) - (j.val : ℤ)| : ℝ) := by
    rw [← Int.cast_sub, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    exact Nat.cast_le.mpr hij
  exact (one_le_div (Nat.cast_pos.mpr hq)).mpr h1

private noncomputable def optionMask {n : ℕ} (φ ψ : Fin n → Option ℕ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j : Fin n ↦ if (φ i).isSome ∧ φ i = ψ j then 1 else 0

private lemma l2OpNorm_hadamard_optionMask_le {n : ℕ}
    (φ ψ : Fin n → Option ℕ) (A : Matrix (Fin n) (Fin n) ℝ) :
    ‖A ⊙ optionMask φ ψ‖ ≤ ‖A‖ := by
  rw [Matrix.cstar_norm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) fun x ↦ ?_
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  let S : Finset ℕ := Finset.univ.image fun i ↦ (φ i).getD 0
  let xb : ℕ → EuclideanSpace ℝ (Fin n) := fun b ↦
    WithLp.toLp 2 fun j : Fin n ↦ if ψ j = some b then x j else 0
  have hrow : ∀ i : Fin n, ((A ⊙ optionMask φ ψ) *ᵥ WithLp.ofLp x) i =
      match φ i with
      | none => 0
      | some b => (A *ᵥ WithLp.ofLp (xb b)) i := fun i ↦ by
    simp only [Matrix.mulVec, dotProduct, Matrix.hadamard_apply, optionMask, Matrix.of_apply]
    cases hφ : φ i with
    | none => simp
    | some b =>
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hj : ψ j = some b <;> simp [xb, hj, eq_comm]
  rw [show ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (A ⊙ optionMask φ ψ) x‖ ^ 2 =
      ∑ i : Fin n, (((A ⊙ optionMask φ ψ) *ᵥ WithLp.ofLp x) i) ^ 2 by
    simp [EuclideanSpace.norm_sq_eq]]
  let I : Finset (Fin n) := Finset.univ.filter fun i ↦ (φ i).isSome
  have hsplit_I : ∑ i : Fin n, (((A ⊙ optionMask φ ψ) *ᵥ WithLp.ofLp x) i) ^ 2 =
      ∑ i ∈ I, (((A ⊙ optionMask φ ψ) *ᵥ WithLp.ofLp x) i) ^ 2 := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i ↦ (φ i).isSome)]
    have hzero : ∑ i ∈ Finset.univ.filter (fun i ↦ ¬ (φ i).isSome),
        (((A ⊙ optionMask φ ψ) *ᵥ WithLp.ofLp x) i) ^ 2 = 0 := Finset.sum_eq_zero fun i hi ↦ by
      rw [hrow i, Option.not_isSome_iff_eq_none.mp (Finset.mem_filter.mp hi).2, sq_eq_zero_iff]
    rw [hzero, add_zero]
  have hfib : ∑ i ∈ I, (((A ⊙ optionMask φ ψ) *ᵥ WithLp.ofLp x) i) ^ 2 =
      ∑ b ∈ S, ∑ i ∈ I.filter (fun i ↦ (φ i).getD 0 = b),
        ((A *ᵥ WithLp.ofLp (xb b)) i) ^ 2 := by
    let g : Fin n → ℝ := fun i ↦ (((A ⊙ optionMask φ ψ) *ᵥ WithLp.ofLp x) i) ^ 2
    rw [← Finset.sum_fiberwise_of_maps_to
      (fun i _ ↦ Finset.mem_image_of_mem (fun i ↦ (φ i).getD 0) (Finset.mem_univ i)) g]
    refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun i hi ↦ ?_
    obtain ⟨hiI, hib⟩ := Finset.mem_filter.mp hi
    obtain ⟨b', hb'⟩ := Option.isSome_iff_exists.mp (Finset.mem_filter.mp hiI).2
    have hbb' : b' = b := by simpa [hb'] using hib
    simp only [g, hrow i, hb', hbb']
  have hle_blocks : ∑ b ∈ S, ∑ i ∈ I.filter (fun i ↦ (φ i).getD 0 = b),
      ((A *ᵥ WithLp.ofLp (xb b)) i) ^ 2 ≤ ∑ b ∈ S, (‖A‖ * ‖xb b‖) ^ 2 := by
    refine Finset.sum_le_sum fun b _ ↦ (Finset.sum_le_sum_of_subset_of_nonneg
      (fun (i : Fin n) _ ↦ Finset.mem_univ i) fun _ _ _ ↦ sq_nonneg _).trans ?_
    have hclm := (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) A).le_opNorm (xb b)
    rw [← Matrix.cstar_norm_def A] at hclm
    rw [show ∑ i : Fin n, ((A *ᵥ WithLp.ofLp (xb b)) i) ^ 2 =
        ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) A (xb b)‖ ^ 2 by
      simp [EuclideanSpace.norm_sq_eq]]
    exact sq_le_sq'
      (by linarith [norm_nonneg (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) A (xb b))]) hclm
  have hsum_xb : ∑ b ∈ S, (‖A‖ * ‖xb b‖) ^ 2 ≤ (‖A‖ * ‖x‖) ^ 2 := by
    simp_rw [mul_pow, ← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    simp_rw [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
    dsimp only [xb, WithLp.ofLp_toLp]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    cases hj : ψ j with
    | none => simp only [reduceCtorEq, ↓reduceIte, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, Finset.sum_const_zero]; exact sq_nonneg _
    | some b₀ =>
      by_cases hb₀ : b₀ ∈ S
      · rw [Finset.sum_eq_single b₀ (fun b _ hne ↦ by simp [hne.symm])
          (fun hnot ↦ (hnot hb₀).elim)]; simp
      · rw [Finset.sum_eq_zero fun b hb ↦ by
          have hne : b₀ ≠ b := fun heq ↦ hb₀ (heq ▸ hb); simp [hne]]
        exact sq_nonneg _
  linarith [hsplit_I, hfib, hle_blocks, hsum_xb]

private lemma div_eq_add_div_iff {q : ℕ} (hq : 0 < q) (u d : ℕ) :
    u / q = (u + d) / q ↔ u % q + d < q := by
  constructor
  · intro h
    have heq : q * (u / q) + (u % q + d) = q * (u / q) + (u + d) % q := by
      calc q * (u / q) + (u % q + d) = (q * (u / q) + u % q) + d := by ring
        _ = u + d := by rw [Nat.div_add_mod]
        _ = q * ((u + d) / q) + (u + d) % q := (Nat.div_add_mod (u + d) q).symm
        _ = q * (u / q) + (u + d) % q := by rw [← h]
    rw [Nat.add_left_cancel heq]; exact Nat.mod_lt (u + d) hq
  · intro h
    symm
    calc (u + d) / q = ((q * (u / q) + u % q) + d) / q := by rw [Nat.div_add_mod]
      _ = (q * (u / q) + (u % q + d)) / q := by ring_nf
      _ = u / q + (u % q + d) / q := Nat.mul_add_div hq _ _
      _ = u / q := by rw [Nat.div_eq_of_lt h, add_zero]

private lemma card_div_eq_sub_abs {q : ℕ} (hq : 0 < q) (i j : ℕ) :
    (Finset.univ.filter fun r : Fin q ↦ (i + r.val) / q = (j + r.val) / q).card =
      q - Int.natAbs ((i : ℤ) - (j : ℤ)) := by
  wlog hij : i ≤ j
  · have hswap : (Finset.univ.filter fun r : Fin q ↦ (i + r.val) / q = (j + r.val) / q) =
        Finset.univ.filter fun r : Fin q ↦ (j + r.val) / q = (i + r.val) / q := by
          ext r; simp [eq_comm]
    have hcomm : Int.natAbs ((i : ℤ) - (j : ℤ)) = Int.natAbs ((j : ℤ) - (i : ℤ)) := by omega
    rw [hswap, hcomm]; exact this hq j i (le_of_not_ge hij)
  obtain ⟨d, rfl⟩ := Nat.le.dest hij
  have habs : Int.natAbs (((i : ℤ) - ((i + d : ℕ) : ℤ))) = d := by omega
  rw [habs]
  have : NeZero q := ⟨hq.ne'⟩
  let e : Fin q ≃ Fin q := Equiv.addLeft (⟨i % q, Nat.mod_lt i hq⟩ : Fin q)
  have he_val : ∀ r : Fin q, (e r).val = (i + r.val) % q := fun r ↦ by
    change (i % q + r.val) % q = (i + r.val) % q; simp [Nat.add_mod]
  have hcard1 : (Finset.univ.filter fun r : Fin q ↦ (i + r.val) / q = (i + d + r.val) / q).card =
      (Finset.univ.filter fun s : Fin q ↦ s.val < q - d).card := by
    refine Finset.card_bij (fun r _ ↦ e r) (fun r hr ↦ ?_)
      (fun r₁ _ r₂ _ h ↦ e.injective h) (fun s hs ↦ ?_)
    · rw [Finset.mem_filter] at hr ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      have hmod := (div_eq_add_div_iff hq (i + r.val) d).mp
        (by simpa [Nat.add_right_comm] using hr.2)
      rw [he_val r]; omega
    · rw [Finset.mem_filter] at hs
      refine ⟨e.symm s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e.apply_symm_apply s⟩
      have hmod : (i + (e.symm s).val) % q + d < q := by
        have hv := he_val (e.symm s); rw [e.apply_symm_apply] at hv; omega
      simpa [Nat.add_right_comm] using (div_eq_add_div_iff hq (i + (e.symm s).val) d).mpr hmod
  rw [hcard1]
  have himg : (Finset.univ.filter fun s : Fin q ↦ s.val < q - d).image Fin.val =
      Finset.range (q - d) := by
    ext x
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
    exact ⟨fun ⟨s, hs, hx⟩ ↦ hx ▸ hs, fun hx ↦ ⟨⟨x, lt_of_lt_of_le hx (Nat.sub_le q d)⟩, hx, rfl⟩⟩
  rw [← Finset.card_image_of_injective _ Fin.val_injective, himg, Finset.card_range]

/-- **Schur Operator-Norm Contraction for `blockAvgMask`.**
Hadamard multiplication by `blockAvgMask q n` is an $L^2$ operator-norm contraction:
`‖A ⊙ blockAvgMask q n‖ ≤ ‖A‖` for all `q, n : ℕ` and `A : Matrix (Fin n) (Fin n) ℝ`. -/
theorem l2OpNorm_hadamard_blockAvgMask_le (q n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) :
    ‖A ⊙ blockAvgMask q n‖ ≤ ‖A‖ := by
  by_cases hq : q = 0
  · have hzero : A ⊙ blockAvgMask q n = 0 := by ext i j; simp [hq]
    rw [hzero, norm_zero]; exact norm_nonneg A
  · have hq_pos : 0 < q := Nat.pos_of_ne_zero hq
    let maskR : Fin q → Matrix (Fin n) (Fin n) ℝ := fun r ↦
      optionMask (fun i ↦ some ((i.val + r.val) / q)) (fun j ↦ some ((j.val + r.val) / q))
    have hdecomp : blockAvgMask q n = (1 / (q : ℝ)) • ∑ r : Fin q, maskR r := by
      ext i j
      simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, maskR, optionMask,
        Matrix.of_apply, Option.isSome_some, true_and, Option.some.injEq]
      rw [show (∑ r : Fin q, if (i.val + r.val) / q = (j.val + r.val) / q then (1 : ℝ) else 0) =
          ((q - Int.natAbs ((i.val : ℤ) - (j.val : ℤ)) : ℕ) : ℝ) by
        rw [← Finset.sum_filter]; simp [card_div_eq_sub_abs hq_pos i.val j.val], blockAvgMask_apply]
      split_ifs
      have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq
      rw [← Int.cast_sub, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
      by_cases hij : Int.natAbs ((i.val : ℤ) - (j.val : ℤ)) ≤ q
      · rw [Nat.cast_sub hij, max_eq_left (by
          rw [sub_nonneg, div_le_one (Nat.cast_pos.mpr hq_pos)]; exact Nat.cast_le.mpr hij)]
        field_simp
      · push Not at hij
        rw [Nat.sub_eq_zero_of_le hij.le, Nat.cast_zero, mul_zero, max_eq_right
          (by rw [sub_nonpos, one_le_div (Nat.cast_pos.mpr hq_pos)]; exact Nat.cast_le.mpr hij.le)]
    have hhad : A ⊙ blockAvgMask q n = (1 / (q : ℝ)) • ∑ r : Fin q, (A ⊙ maskR r) := by
      ext i j; simp only [Matrix.hadamard_apply, hdecomp, Matrix.smul_apply, Matrix.sum_apply,
        smul_eq_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ ↦ by ring
    rw [hhad, norm_smul, Real.norm_of_nonneg (by positivity)]
    calc (1 / (q : ℝ)) * ‖∑ r : Fin q, (A ⊙ maskR r)‖
        ≤ (1 / (q : ℝ)) * ∑ r : Fin q, ‖A ⊙ maskR r‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
      _ ≤ (1 / (q : ℝ)) * ∑ _ : Fin q, ‖A‖ := mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun r _ ↦ l2OpNorm_hadamard_optionMask_le _ _ A) (by positivity)
      _ = ‖A‖ := by simp [Finset.sum_const]; field_simp

private lemma nat_bit_unique {a b p₁ p₂ : ℕ}
    (h1 : (b / 2 ^ p₁) % 2 = 0 ∧ a / 2 ^ p₁ = b / 2 ^ p₁ + 1)
    (h2 : (b / 2 ^ p₂) % 2 = 0 ∧ a / 2 ^ p₂ = b / 2 ^ p₂ + 1) : p₁ = p₂ := by
  by_contra hne
  wlog hlt : p₁ < p₂
  · exact this h2 h1 (Ne.symm hne) (lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm hne))
  have hsucc : a / 2 ^ (p₁ + 1) = b / 2 ^ (p₁ + 1) := by
    rw [pow_succ, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, h1.2]; omega
  obtain ⟨k, hk⟩ := Nat.pow_dvd_pow 2 hlt
  simp only [Nat.succ_eq_add_one] at hk
  have h22 := h2.2
  rw [hk, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, hsucc] at h22; omega

private lemma nat_lt_iff_exists_bit {a b P : ℕ} (ha : a < 2 ^ P) (hb : b < 2 ^ P) :
    b < a ↔ ∃ p : ℕ, p < P ∧ (b / 2 ^ p) % 2 = 0 ∧ a / 2 ^ p = b / 2 ^ p + 1 := by
  constructor
  · intro hba
    let S : Finset ℕ := (Finset.range P).filter fun p ↦ a / 2 ^ p ≠ b / 2 ^ p
    have h0 : 0 ∈ S := by
      rcases eq_or_ne P 0 with rfl | hP
      · simp at ha; omega
      · exact Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (Nat.pos_of_ne_zero hP), by simpa using hba.ne'⟩
    let p := S.max' ⟨0, h0⟩
    have hp_mem := Finset.mem_filter.mp (S.max'_mem ⟨0, h0⟩)
    have hpP : p < P := Finset.mem_range.mp hp_mem.1
    have hp_ne : a / 2 ^ p ≠ b / 2 ^ p := hp_mem.2
    have hsucc_eq : a / 2 ^ (p + 1) = b / 2 ^ (p + 1) := by
      by_cases hlt : p + 1 < P
      · by_contra hne
        have hle := S.le_max' (p + 1) (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, hne⟩)
        omega
      · have hpow : 2 ^ P ≤ 2 ^ (p + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
        rw [Nat.div_eq_of_lt (lt_of_lt_of_le ha hpow), Nat.div_eq_of_lt (lt_of_lt_of_le hb hpow)]
    have hle_div : b / 2 ^ p ≤ a / 2 ^ p := Nat.div_le_div_right hba.le
    have ha_div : a / 2 ^ p = 2 * (a / 2 ^ (p + 1)) + (a / 2 ^ p) % 2 := by
      rw [pow_succ, ← Nat.div_div_eq_div_mul]; exact (Nat.div_add_mod _ 2).symm
    have hb_div : b / 2 ^ p = 2 * (b / 2 ^ (p + 1)) + (b / 2 ^ p) % 2 := by
      rw [pow_succ, ← Nat.div_div_eq_div_mul]; exact (Nat.div_add_mod _ 2).symm
    have hmod_a : (a / 2 ^ p) % 2 < 2 := Nat.mod_lt _ (by norm_num)
    have hmod_b : (b / 2 ^ p) % 2 < 2 := Nat.mod_lt _ (by norm_num)
    exact ⟨p, hpP, by omega, by omega⟩
  · rintro ⟨p, _, _, hab1⟩
    have hpow_pos : 0 < 2 ^ p := pow_pos (by norm_num) p
    calc b = 2 ^ p * (b / 2 ^ p) + b % 2 ^ p := (Nat.div_add_mod b (2 ^ p)).symm
      _ < 2 ^ p * (b / 2 ^ p) + 2 ^ p := add_lt_add_right (Nat.mod_lt b hpow_pos) _
      _ = 2 ^ p * (a / 2 ^ p) := by rw [hab1]; ring
      _ ≤ 2 ^ p * (a / 2 ^ p) + a % 2 ^ p := Nat.le_add_right _ _
      _ = a := Nat.div_add_mod a (2 ^ p)

/-- Strictly sub-diagonal binary mask on `Fin n × Fin n` with offset `d : ℤ`:
`strictSubDiagMask n d k l = 1` if `(l : ℤ) + d < (k : ℤ)`, and `0` otherwise. -/
noncomputable def strictSubDiagMask (n : ℕ) (d : ℤ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun k l : Fin n ↦ if (l.val : ℤ) + d < (k.val : ℤ) then 1 else 0

@[simp, grind =]
lemma strictSubDiagMask_apply (n : ℕ) (d : ℤ) (k l : Fin n) :
    strictSubDiagMask n d k l = if (l.val : ℤ) + d < (k.val : ℤ) then 1 else 0 := rfl

/-- Logarithmic $L^2$ operator-norm bound for Hadamard multiplication by `strictSubDiagMask`:
`‖A ⊙ strictSubDiagMask n d‖ ≤ (Nat.log 2 (2 * n + 2 * d.natAbs + 1) + 1) * ‖A‖`. -/
theorem l2OpNorm_hadamard_strictSubDiagMask_le (n : ℕ) (d : ℤ)
    (A : Matrix (Fin n) (Fin n) ℝ) :
    ‖A ⊙ strictSubDiagMask n d‖ ≤
      ((Nat.log 2 (2 * n + 2 * d.natAbs + 1) + 1 : ℕ) : ℝ) * ‖A‖ := by
  let P : ℕ := Nat.log 2 (2 * n + 2 * d.natAbs + 1) + 1
  have hlt_pow : 2 * n + 2 * d.natAbs + 1 < 2 ^ P := Nat.lt_pow_succ_log_self (by norm_num) _
  let C₀ : ℕ := n + d.natAbs
  let bitMask : ℕ → Matrix (Fin n) (Fin n) ℝ := fun p ↦
    optionMask (fun k : Fin n ↦ some ((k.val + C₀) / 2 ^ p)) fun l : Fin n ↦
      let b := (l.val + C₀ : ℤ) + d
      if (b.toNat / 2 ^ p) % 2 = 0 then some (b.toNat / 2 ^ p + 1) else none
  have hdecomp : strictSubDiagMask n d = ∑ p ∈ Finset.range P, bitMask p := by
    ext k l
    simp only [strictSubDiagMask, Matrix.of_apply, Matrix.sum_apply, bitMask, optionMask,
      Option.isSome_some, true_and]
    let a : ℕ := k.val + C₀
    let bZ : ℤ := (l.val + C₀ : ℤ) + d
    have hbZ_nn : 0 ≤ bZ := by omega
    let b : ℕ := bZ.toNat
    have ha_lt : a < 2 ^ P := by omega
    have hb_lt : b < 2 ^ P := by omega
    have hlt_iff : (l.val : ℤ) + d < (k.val : ℤ) ↔ b < a := by omega
    split_ifs with hkl
    · obtain ⟨p₀, hp₀P, hp₀1, hp₀2⟩ := (nat_lt_iff_exists_bit ha_lt hb_lt).mp (hlt_iff.mp hkl)
      symm
      rw [Finset.sum_eq_single p₀]
      · simp [a, b, bZ, hp₀1, hp₀2]
      · intro p _ hne
        by_cases hmod : (b / 2 ^ p) % 2 = 0
        · have hne_div : a / 2 ^ p ≠ b / 2 ^ p + 1 :=
            fun h ↦ hne (nat_bit_unique ⟨hmod, h⟩ ⟨hp₀1, hp₀2⟩)
          simp [a, b, bZ, hmod, hne_div]
        · simp [b, bZ, hmod]
      · intro hnot; exact (hnot (Finset.mem_range.mpr hp₀P)).elim
    · symm
      refine Finset.sum_eq_zero fun p hp ↦ ?_
      have hnot : ¬ (b < a) := fun h ↦ hkl (hlt_iff.mpr h)
      by_cases hmod : (b / 2 ^ p) % 2 = 0
      · have hne_div : a / 2 ^ p ≠ b / 2 ^ p + 1 :=
          fun h ↦ hnot ((nat_lt_iff_exists_bit ha_lt hb_lt).mpr
            ⟨p, Finset.mem_range.mp hp, hmod, h⟩)
        simp [a, b, bZ, hmod, hne_div]
      · simp [b, bZ, hmod]
  have hhad : A ⊙ strictSubDiagMask n d = ∑ p ∈ Finset.range P, (A ⊙ bitMask p) := by
    ext k l; simp only [Matrix.hadamard_apply, hdecomp, Matrix.sum_apply, Finset.mul_sum]
  rw [hhad]
  calc ‖∑ p ∈ Finset.range P, (A ⊙ bitMask p)‖
      ≤ ∑ p ∈ Finset.range P, ‖A ⊙ bitMask p‖ := norm_sum_le _ _
    _ ≤ ∑ _ ∈ Finset.range P, ‖A‖ :=
        Finset.sum_le_sum fun p _ ↦ l2OpNorm_hadamard_optionMask_le _ _ A
    _ = (P : ℝ) * ‖A‖ := by simp [Finset.sum_const]

/-- Quadratic form `∑ i j, A i j * x i * x j` associated with a real matrix `A` and vector `x`. -/
def realQuadForm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, A i j * x i * x j

/-- Definitional expansion of `realQuadForm`. -/
theorem realQuadForm_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    realQuadForm A x = ∑ i : Fin n, ∑ j : Fin n, A i j * x i * x j := rfl

@[simp, grind =]
lemma realQuadForm_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    realQuadForm A x = ∑ i : Fin n, ∑ j : Fin n, A i j * x i * x j := rfl

/-- Bilinear form bound in terms of the $L^2$ operator norm `‖A‖`. -/
theorem abs_bilinearForm_le {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (x y : Fin n → ℝ) :
    |∑ i : Fin n, ∑ j : Fin n, A i j * x i * y j| ≤
      ‖A‖ * Real.sqrt (∑ i : Fin n, (x i) ^ 2) * Real.sqrt (∑ i : Fin n, (y i) ^ 2) := by
  let u : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 x
  let v : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 y
  have hinner : (∑ i : Fin n, ∑ j : Fin n, A i j * x i * y j) =
      ⟪u, Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) A v⟫ := by
    rw [Matrix.inner_toEuclideanCLM]
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, u, v]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hu : ‖u‖ = Real.sqrt (∑ i : Fin n, (x i) ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg u), EuclideanSpace.norm_sq_eq]; simp [u]
  have hv : ‖v‖ = Real.sqrt (∑ i : Fin n, (y i) ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg v), EuclideanSpace.norm_sq_eq]; simp [v]
  have hop := (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) A).le_opNorm v
  rw [← Matrix.cstar_norm_def A] at hop
  rw [hinner]
  calc |⟪u, Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) A v⟫|
      ≤ ‖u‖ * ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) A v‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖u‖ * (‖A‖ * ‖v‖) := mul_le_mul_of_nonneg_left hop (norm_nonneg u)
    _ = ‖A‖ * Real.sqrt (∑ i : Fin n, (x i) ^ 2) * Real.sqrt (∑ i : Fin n, (y i) ^ 2) := by
        rw [hu, hv]; ring

/-- Quadratic form perturbation bound in terms of the $L^2$ operator norm `‖A‖`. -/
theorem abs_realQuadForm_sub_le {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (x y : Fin n → ℝ) :
    |realQuadForm A x - realQuadForm A y| ≤
      ‖A‖ * Real.sqrt (∑ i : Fin n, (x i - y i) ^ 2) *
        (Real.sqrt (∑ i : Fin n, (x i) ^ 2) + Real.sqrt (∑ i : Fin n, (y i) ^ 2)) := by
  rw [show realQuadForm A x - realQuadForm A y =
      (∑ i : Fin n, ∑ j : Fin n, A i j * (x i - y i) * x j) +
        (∑ i : Fin n, ∑ j : Fin n, A i j * y i * (x j - y j)) by
    simp only [realQuadForm, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring]
  have h1 := abs_bilinearForm_le A (fun i ↦ x i - y i) x
  have h2 := abs_bilinearForm_le A y (fun j ↦ x j - y j)
  calc |(∑ i : Fin n, ∑ j : Fin n, A i j * (x i - y i) * x j) +
        (∑ i : Fin n, ∑ j : Fin n, A i j * y i * (x j - y j))|
      ≤ |∑ i : Fin n, ∑ j : Fin n, A i j * (x i - y i) * x j| +
          |∑ i : Fin n, ∑ j : Fin n, A i j * y i * (x j - y j)| := abs_add_le _ _
    _ ≤ ‖A‖ * Real.sqrt (∑ i : Fin n, (x i - y i) ^ 2) *
          (Real.sqrt (∑ i : Fin n, (x i) ^ 2) + Real.sqrt (∑ i : Fin n, (y i) ^ 2)) := by
        linarith

/-- Entrywise bound by the $L^2$ operator norm: `|A i j| ≤ ‖A‖`. -/
theorem abs_apply_le_l2OpNorm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    |A i j| ≤ ‖A‖ := by
  let ei : Fin n → ℝ := Pi.single i 1
  let ej : Fin n → ℝ := Pi.single j 1
  have hij : A i j = ∑ r : Fin n, ∑ s : Fin n, A r s * ei r * ej s := by
    rw [Finset.sum_eq_single i (fun r _ hr ↦ by simp [ei, hr])
      (fun hi ↦ (hi (Finset.mem_univ i)).elim),
      Finset.sum_eq_single j (fun s _ hs ↦ by simp [ej, hs])
        (fun hj ↦ (hj (Finset.mem_univ j)).elim)]
    simp [ei, ej]
  have hle := abs_bilinearForm_le A ei ej
  have hsi : Real.sqrt (∑ r : Fin n, (ei r) ^ 2) = 1 := by
    rw [Finset.sum_eq_single i (fun r _ hr ↦ by simp [ei, hr])
      (fun hi ↦ (hi (Finset.mem_univ i)).elim)]; simp [ei]
  have hsj : Real.sqrt (∑ s : Fin n, (ej s) ^ 2) = 1 := by
    rw [Finset.sum_eq_single j (fun s _ hs ↦ by simp [ej, hs])
      (fun hj ↦ (hj (Finset.mem_univ j)).elim)]; simp [ej]
  rw [← hij, hsi, hsj, mul_one, mul_one] at hle; exact hle

end SchurMasks

/-! ### Section 2: Uniform Convergence in Probability via Lipschitz Tightness -/

section UniformConvergenceInMeasure

private lemma tendsto_finset_sum_ennreal {ι α : Type*} {l : Filter α} (s : Finset ι)
    (f : ι → α → ℝ≥0∞) (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 0)) :
    Tendsto (fun a ↦ ∑ i ∈ s, f i a) l (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    simpa only [add_zero] using
      (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- **Uniform convergence in probability over compact metric spaces via Lipschitz tightness.**
Let `Θ` be a compact metric space and `Q : ℕ → Θ → Ω → E` be a sequence of random functions
converging in `μ`-measure to `0` at every `θ : Θ`. If `‖Q n θ₁ ω - Q n θ₂ ω‖ ≤ L n ω * dist θ₁ θ₂`
with `IsTightFamily μ atTop L`, then `⨆ θ : Θ, ‖Q n θ ω‖` converges to `0` in `μ`-measure. -/
theorem tendstoInMeasure_iSup_of_lipschitz_tight
    {Ω Θ E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [MetricSpace Θ] [CompactSpace Θ] [NormedAddCommGroup E]
    (Q : ℕ → Θ → Ω → E)
    (h_pt : ∀ θ : Θ, TendstoInMeasure μ (fun n ω ↦ Q n θ ω) atTop (0 : Ω → E))
    {L : ℕ → Ω → ℝ} (h_tight : IsTightFamily μ atTop L)
    (h_lip : ∀ n : ℕ, ∀ θ₁ θ₂ : Θ, ∀ ω : Ω, ‖Q n θ₁ ω - Q n θ₂ ω‖ ≤ L n ω * dist θ₁ θ₂) :
    TendstoInMeasure μ (fun n ω ↦ ⨆ θ : Θ, ‖Q n θ ω‖) atTop (0 : Ω → ℝ) := by
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  rw [ENNReal.tendsto_nhds_zero]
  intro η hη
  rcases isEmpty_or_nonempty Θ with hΘ | hΘ
  · exact Eventually.of_forall fun n ↦ by simp [not_le.mpr hε]
  · obtain ⟨M, hM_nn, hM_ev⟩ :=
      (isTightFamily_iff_ennreal μ atTop L).mp h_tight (η / 2) (ENNReal.div_pos hη.ne' (by simp))
    let δ : ℝ := ε / (2 * (M + 1))
    have hδ_pos : 0 < δ := by positivity
    obtain ⟨F₀, hF₀_fin, hF₀⟩ :=
      Metric.totallyBounded_iff.mp (isCompact_univ (X := Θ)).totallyBounded δ hδ_pos
    let F : Finset Θ := hF₀_fin.toFinset
    have hcov : ∀ θ : Θ, ∃ θ₀ ∈ F, dist θ θ₀ < δ := fun θ ↦ by
      have hmem := hF₀ (Set.mem_univ θ)
      simp only [Set.mem_iUnion, exists_prop, Metric.mem_ball] at hmem
      obtain ⟨θ₀, hθ₀, hdist⟩ := hmem
      exact ⟨θ₀, hF₀_fin.mem_toFinset.mpr hθ₀, hdist⟩
    have hsub : ∀ n : ℕ, {ω | ε ≤ ‖(⨆ θ : Θ, ‖Q n θ ω‖) - (0 : Ω → ℝ) ω‖} ⊆
        {ω | M < |L n ω|} ∪ ⋃ θ₀ ∈ F, {ω | ε / 3 ≤ ‖Q n θ₀ ω - (0 : Ω → E) ω‖} :=
      fun n ω hω ↦ by
        by_contra hnot
        simp only [Set.mem_union, Set.mem_iUnion, exists_prop, Set.mem_ofPred_eq, not_or, not_lt,
          not_exists, not_and, not_le, Pi.zero_apply, sub_zero, Real.norm_eq_abs] at hnot hω
        have hsup_le : ⨆ θ : Θ, ‖Q n θ ω‖ ≤ 5 * ε / 6 := by
          refine ciSup_le fun θ ↦ ?_
          obtain ⟨θ₀, hθ₀, hdist⟩ := hcov θ
          have htri : ‖Q n θ ω‖ ≤ ‖Q n θ₀ ω‖ + ‖Q n θ ω - Q n θ₀ ω‖ := by
            calc ‖Q n θ ω‖ = ‖Q n θ₀ ω + (Q n θ ω - Q n θ₀ ω)‖ := by simp
              _ ≤ ‖Q n θ₀ ω‖ + ‖Q n θ ω - Q n θ₀ ω‖ := norm_add_le _ _
          have hL_le : L n ω * dist θ θ₀ ≤ M * δ :=
            mul_le_mul ((le_abs_self _).trans hnot.1) hdist.le dist_nonneg hM_nn
          have hMδ : M * δ < ε / 2 := by
            rw [show M * δ = (M / (M + 1)) * (ε / 2) by simp [δ]; field_simp]
            exact (mul_lt_mul_of_pos_right
              ((div_lt_one (by positivity)).mpr (lt_add_one M)) (by positivity)).trans_eq
              (one_mul _)
          linarith [hnot.2 θ₀ hθ₀, h_lip n θ θ₀ ω]
        have hsup_nn : 0 ≤ ⨆ θ : Θ, ‖Q n θ ω‖ := Real.iSup_nonneg fun _ ↦ norm_nonneg _
        rw [abs_of_nonneg hsup_nn] at hω; linarith
    have hsum_tend :
        Tendsto (fun n ↦ ∑ θ₀ ∈ F, μ {ω | ε / 3 ≤ ‖Q n θ₀ ω - (0 : Ω → E) ω‖}) atTop (𝓝 0) :=
      tendsto_finset_sum_ennreal F _ fun θ₀ _ ↦ (tendstoInMeasure_iff_norm.mp (h_pt θ₀)) (ε / 3)
        (by positivity)
    have hsum_ev : ∀ᶠ n in atTop,
        ∑ θ₀ ∈ F, μ {ω | ε / 3 ≤ ‖Q n θ₀ ω - (0 : Ω → E) ω‖} ≤ η / 2 :=
      (ENNReal.tendsto_nhds_zero.mp hsum_tend) (η / 2) (ENNReal.div_pos hη.ne' (by simp))
    refine (hM_ev.and hsum_ev).mono fun n ⟨hMn, hFn⟩ ↦ ?_
    calc μ {ω | ε ≤ ‖(⨆ θ : Θ, ‖Q n θ ω‖) - (0 : Ω → ℝ) ω‖}
        ≤ μ ({ω | M < |L n ω|} ∪ ⋃ θ₀ ∈ F, {ω | ε / 3 ≤ ‖Q n θ₀ ω - (0 : Ω → E) ω‖}) :=
          measure_mono (hsub n)
      _ ≤ μ {ω | M < |L n ω|} + μ (⋃ θ₀ ∈ F, {ω | ε / 3 ≤ ‖Q n θ₀ ω - (0 : Ω → E) ω‖}) :=
          measure_union_le _ _
      _ ≤ μ {ω | M < |L n ω|} + ∑ θ₀ ∈ F, μ {ω | ε / 3 ≤ ‖Q n θ₀ ω - (0 : Ω → E) ω‖} :=
          add_le_add_right (measure_biUnion_finset_le _ _) _
      _ ≤ η / 2 + η / 2 := add_le_add (by simpa [Real.norm_eq_abs] using hMn) hFn
      _ = η := ENNReal.add_halves η

/-- **Uniform convergence in probability to a continuous limit over compact metric spaces.**
If `Q n θ → q θ` in `μ`-measure for every `θ : Θ` with `q : Θ → E` continuous on compact `Θ`,
and `‖Q n θ₁ ω - Q n θ₂ ω‖ ≤ L n ω * dist θ₁ θ₂` with `IsTightFamily μ atTop L`, then
`⨆ θ : Θ, ‖Q n θ ω - q θ‖` converges to `0` in `μ`-measure. -/
theorem tendstoInMeasure_iSup_sub_of_lipschitz_tight
    {Ω Θ E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [MetricSpace Θ] [CompactSpace Θ] [NormedAddCommGroup E]
    (Q : ℕ → Θ → Ω → E) (q : Θ → E) (hq : Continuous q)
    (h_pt : ∀ θ : Θ, TendstoInMeasure μ (fun n ω ↦ Q n θ ω) atTop (fun _ ↦ q θ))
    {L : ℕ → Ω → ℝ} (h_tight : IsTightFamily μ atTop L)
    (h_lip : ∀ n : ℕ, ∀ θ₁ θ₂ : Θ, ∀ ω : Ω, ‖Q n θ₁ ω - Q n θ₂ ω‖ ≤ L n ω * dist θ₁ θ₂) :
    TendstoInMeasure μ (fun n ω ↦ ⨆ θ : Θ, ‖Q n θ ω - q θ‖) atTop (0 : Ω → ℝ) := by
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  rw [ENNReal.tendsto_nhds_zero]
  intro η hη
  rcases isEmpty_or_nonempty Θ with hΘ | hΘ
  · exact Eventually.of_forall fun n ↦ by simp [not_le.mpr hε]
  · obtain ⟨M, hM_nn, hM_ev⟩ :=
      (isTightFamily_iff_ennreal μ atTop L).mp h_tight (η / 2) (ENNReal.div_pos hη.ne' (by simp))
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.uniformContinuous_iff.mp
      (CompactSpace.uniformContinuous_of_continuous hq) (ε / 3) (by positivity)
    let δ : ℝ := min δ₁ (ε / (3 * (M + 1)))
    have hδ_pos : 0 < δ := lt_min hδ₁_pos (by positivity)
    obtain ⟨F₀, hF₀_fin, hF₀⟩ :=
      Metric.totallyBounded_iff.mp (isCompact_univ (X := Θ)).totallyBounded δ hδ_pos
    let F : Finset Θ := hF₀_fin.toFinset
    have hcov : ∀ θ : Θ, ∃ θ₀ ∈ F, dist θ θ₀ < δ := fun θ ↦ by
      have hmem := hF₀ (Set.mem_univ θ)
      simp only [Set.mem_iUnion, exists_prop, Metric.mem_ball] at hmem
      obtain ⟨θ₀, hθ₀, hdist⟩ := hmem
      exact ⟨θ₀, hF₀_fin.mem_toFinset.mpr hθ₀, hdist⟩
    have hsub : ∀ n : ℕ, {ω | ε ≤ ‖(⨆ θ : Θ, ‖Q n θ ω - q θ‖) - (0 : Ω → ℝ) ω‖} ⊆
        {ω | M < |L n ω|} ∪ ⋃ θ₀ ∈ F, {ω | ε / 4 ≤ ‖Q n θ₀ ω - q θ₀‖} := fun n ω hω ↦ by
      by_contra hnot
      simp only [Set.mem_union, Set.mem_iUnion, exists_prop, Set.mem_ofPred_eq, not_or, not_lt,
        not_exists, not_and, not_le, Pi.zero_apply, sub_zero, Real.norm_eq_abs] at hnot hω
      have hsup_le : ⨆ θ : Θ, ‖Q n θ ω - q θ‖ ≤ 11 * ε / 12 := by
        refine ciSup_le fun θ ↦ ?_
        obtain ⟨θ₀, hθ₀, hdist⟩ := hcov θ
        have htri1 := norm_add_le ((Q n θ₀ ω - q θ₀) + (Q n θ ω - Q n θ₀ ω)) (q θ₀ - q θ)
        have htri2 := norm_add_le (Q n θ₀ ω - q θ₀) (Q n θ ω - Q n θ₀ ω)
        have htri : ‖Q n θ ω - q θ‖ ≤
            ‖Q n θ₀ ω - q θ₀‖ + ‖Q n θ ω - Q n θ₀ ω‖ + ‖q θ₀ - q θ‖ := by
          have heq : (Q n θ₀ ω - q θ₀) + (Q n θ ω - Q n θ₀ ω) + (q θ₀ - q θ) =
              Q n θ ω - q θ := by abel
          rw [heq] at htri1; linarith
        have hL_le : L n ω * dist θ θ₀ ≤ M * δ :=
          mul_le_mul ((le_abs_self _).trans hnot.1) hdist.le dist_nonneg hM_nn
        have hMδ : M * δ < ε / 3 := by
          calc M * δ ≤ M * (ε / (3 * (M + 1))) :=
                mul_le_mul_of_nonneg_left (min_le_right _ _) hM_nn
            _ = (M / (M + 1)) * (ε / 3) := by field_simp
            _ < 1 * (ε / 3) := mul_lt_mul_of_pos_right
                ((div_lt_one (by positivity)).mpr (lt_add_one M)) (by positivity)
            _ = ε / 3 := one_mul _
        have hq_lt : ‖q θ₀ - q θ‖ < ε / 3 := by
          rw [← dist_eq_norm]
          exact hδ₁ (by rw [dist_comm]; exact hdist.trans_le (min_le_left _ _))
        linarith [hnot.2 θ₀ hθ₀, h_lip n θ θ₀ ω]
      have hsup_nn : 0 ≤ ⨆ θ : Θ, ‖Q n θ ω - q θ‖ := Real.iSup_nonneg fun _ ↦ norm_nonneg _
      rw [abs_of_nonneg hsup_nn] at hω; linarith
    have hsum_tend :
        Tendsto (fun n ↦ ∑ θ₀ ∈ F, μ {ω | ε / 4 ≤ ‖Q n θ₀ ω - q θ₀‖}) atTop (𝓝 0) :=
      tendsto_finset_sum_ennreal F _ fun θ₀ _ ↦ (tendstoInMeasure_iff_norm.mp (h_pt θ₀)) (ε / 4)
        (by positivity)
    have hsum_ev : ∀ᶠ n in atTop,
        ∑ θ₀ ∈ F, μ {ω | ε / 4 ≤ ‖Q n θ₀ ω - q θ₀‖} ≤ η / 2 :=
      (ENNReal.tendsto_nhds_zero.mp hsum_tend) (η / 2) (ENNReal.div_pos hη.ne' (by simp))
    refine (hM_ev.and hsum_ev).mono fun n ⟨hMn, hFn⟩ ↦ ?_
    calc μ {ω | ε ≤ ‖(⨆ θ : Θ, ‖Q n θ ω - q θ‖) - (0 : Ω → ℝ) ω‖}
        ≤ μ ({ω | M < |L n ω|} ∪ ⋃ θ₀ ∈ F, {ω | ε / 4 ≤ ‖Q n θ₀ ω - q θ₀‖}) :=
          measure_mono (hsub n)
      _ ≤ μ {ω | M < |L n ω|} + μ (⋃ θ₀ ∈ F, {ω | ε / 4 ≤ ‖Q n θ₀ ω - q θ₀‖}) :=
          measure_union_le _ _
      _ ≤ μ {ω | M < |L n ω|} + ∑ θ₀ ∈ F, μ {ω | ε / 4 ≤ ‖Q n θ₀ ω - q θ₀‖} :=
          add_le_add_right (measure_biUnion_finset_le _ _) _
      _ ≤ η / 2 + η / 2 := add_le_add (by simpa [Real.norm_eq_abs] using hMn) hFn
      _ = η := ENNReal.add_halves η

end UniformConvergenceInMeasure

end ProbabilityTheory
