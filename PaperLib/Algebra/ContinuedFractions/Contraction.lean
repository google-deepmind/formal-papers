module

public import PaperLib.Algebra.ContinuedFractions.Equivalence
public import PaperLib.Algebra.ContinuedFractions.Evaluation
public import PaperLib.Algebra.ContinuedFractions.ReducedMatrix
public import Mathlib.Data.List.Intervals

import Mathlib.Algebra.ContinuedFractions.Computation.ApproximationCorollaries

/-!
# Möbius Actions, Block Transfer Matrices, and Seidel Contraction of Continued Fractions

Develops the fractional-linear (Möbius) action of `2 × 2` matrices, block transfer matrices
`M_{[m, n]}` and `1`-indexed block continuants `p_{[m, n]}`, `q_{[m, n]}`, Plücker splitting
identities, and Seidel's contraction along `(n_k)`, its integer gauge form, and convergence.

## Main declarations

- `mobius`, `cfBlockMatrix`, `cfBlockDen`, `cfBlockNum`, `cfFullMatrix`: Möbius action and block
  transfer matrices and continuants.
- `cfNumSeqInt_contraction_identity`, `cfDenSeq_contraction_identity`,
  `cfBlockDen_contraction_identity`: Plücker determinant splitting identities.
- `contraction`, `intContraction`, `nums_contraction`, `dens_contraction`, `convs_contraction`,
  `convs'_contraction`, `tendsto_convs_contraction`, `contractionReal`: Seidel's contraction.

## References

* Slade Sanderson, *Superoptimal continued fractions*, arXiv:2508.19743 (2025) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

open Filter Set Topology
open scoped Matrix

namespace GenContFract

/-! ### 1. Fractional-Linear (Möbius) Matrix Action -/

section Mobius

section Field
variable {K : Type*} [Field K]

/-- Fractional-linear (Möbius) action of `M : Matrix (Fin 2) (Fin 2) K`, totalized to `0` at the
pole `M 1 0 * x + M 1 1 = 0`. -/
def mobius (M : Matrix (Fin 2) (Fin 2) K) (x : K) : K :=
  (M 0 0 * x + M 0 1) / (M 1 0 * x + M 1 1)

theorem mobius_def (M : Matrix (Fin 2) (Fin 2) K) (x : K) :
    mobius M x = (M 0 0 * x + M 0 1) / (M 1 0 * x + M 1 1) := rfl
@[simp, grind =] theorem mobius_one (x : K) :
    mobius (1 : Matrix (Fin 2) (Fin 2) K) x = x := by simp [mobius]
@[simp, grind =] theorem mobius_zero (M : Matrix (Fin 2) (Fin 2) K) :
    mobius M 0 = M 0 1 / M 1 1 := by simp [mobius]
@[simp] theorem mobius_neg (M : Matrix (Fin 2) (Fin 2) K) (x : K) :
    mobius (-M) x = mobius M x := by
  simp only [mobius, Matrix.neg_apply, neg_mul]; rw [← neg_add, ← neg_add, neg_div_neg_eq]

/-- Nonzero scalar multiplication of a `2 × 2` matrix preserves its Möbius action. -/
theorem mobius_smul {c : K} (hc : c ≠ 0) (M : Matrix (Fin 2) (Fin 2) K) (x : K) :
    mobius (c • M) x = mobius M x := by
  simp only [mobius, Matrix.smul_apply, smul_eq_mul]
  rw [show c * M 0 0 * x + c * M 0 1 = c * (M 0 0 * x + M 0 1) by ring,
    show c * M 1 0 * x + c * M 1 1 = c * (M 1 0 * x + M 1 1) by ring, mul_div_mul_left _ _ hc]
/-- Field homomorphisms commute with `mobius`. -/
theorem mobius_map {L : Type*} [Field L] (f : K →+* L)
    (M : Matrix (Fin 2) (Fin 2) K) (x : K) :
    mobius (M.map f) (f x) = f (mobius M x) := by simp [mobius]
private lemma mobius_mul_denom_eq (M N : Matrix (Fin 2) (Fin 2) K) (x : K)
    (hN : N 1 0 * x + N 1 1 ≠ 0) :
    M 1 0 * mobius N x + M 1 1 = ((M * N) 1 0 * x + (M * N) 1 1) / (N 1 0 * x + N 1 1) := by
  rw [mobius_def]; simp only [Matrix.mul_apply, Fin.sum_univ_two]
  rw [mul_div_assoc', div_add' _ _ _ hN]; congr 1; ring
/-- Avoiding poles at `x` under `N` and `mobius N x` under `M` avoids a pole at `x` under
`M * N`. -/
theorem mobius_denom_mul_ne_zero {M N : Matrix (Fin 2) (Fin 2) K} {x : K}
    (hN : N 1 0 * x + N 1 1 ≠ 0) (hM : M 1 0 * mobius N x + M 1 1 ≠ 0) :
    (M * N) 1 0 * x + (M * N) 1 1 ≠ 0 := fun hMN ↦ by
  have h := mobius_mul_denom_eq M N x hN; rw [hMN, zero_div] at h; exact hM h
/-- Multiplicativity `mobius (M * N) x = mobius M (mobius N x)` away from poles. -/
theorem mobius_mul (M N : Matrix (Fin 2) (Fin 2) K) {x : K}
    (hN : N 1 0 * x + N 1 1 ≠ 0) (hMN : (M * N) 1 0 * x + (M * N) 1 1 ≠ 0) :
    mobius (M * N) x = mobius M (mobius N x) := by
  have hM : M 1 0 * mobius N x + M 1 1 ≠ 0 := by
    rw [mobius_mul_denom_eq M N x hN]; exact div_ne_zero hMN hN
  rw [mobius_def, mobius_def, mobius_def]
  simp only [Matrix.mul_apply, Fin.sum_univ_two] at hMN ⊢
  have hN' : x * N 1 0 + N 1 1 ≠ 0 := by rwa [mul_comm]
  have hMN' : (M 1 0 * N 0 0 + M 1 1 * N 1 0) * x + (M 1 0 * N 0 1 + M 1 1 * N 1 1) ≠ 0 := hMN
  field_simp [hN, hN', hMN']; ring
/-- Multiplicativity of `mobius` assuming nonvanishing denominators at `x` and `mobius N x`. -/
theorem mobius_mul_of_ne_zero (M N : Matrix (Fin 2) (Fin 2) K) {x : K}
    (hN : N 1 0 * x + N 1 1 ≠ 0) (hM : M 1 0 * mobius N x + M 1 1 ≠ 0) :
    mobius (M * N) x = mobius M (mobius N x) :=
  mobius_mul M N hN (mobius_denom_mul_ne_zero hN hM)
/-- When `M.det ≠ 0`, `M.adjugate` and `M⁻¹` induce the same Möbius action. -/
theorem mobius_adjugate_eq_inv {M : Matrix (Fin 2) (Fin 2) K} (hdet : M.det ≠ 0) (x : K) :
    mobius M.adjugate x = mobius M⁻¹ x := by
  rw [Matrix.nonsing_inv_apply _ (isUnit_iff_ne_zero.mpr hdet)]
  exact (mobius_smul (Units.ne_zero _) M.adjugate x).symm
/-- Left inverse cancellation `mobius M⁻¹ (mobius M x) = x` for nonsingular `M`. -/
theorem mobius_inv_mobius {M : Matrix (Fin 2) (Fin 2) K} (hdet : M.det ≠ 0) {x : K}
    (hx : M 1 0 * x + M 1 1 ≠ 0) : mobius M⁻¹ (mobius M x) = x := by
  have hmul : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M (isUnit_iff_ne_zero.mpr hdet)
  rw [← mobius_mul M⁻¹ M hx (by simp [hmul]), hmul, mobius_one]
/-- Right inverse cancellation `mobius M (mobius M⁻¹ x) = x` for nonsingular `M`. -/
theorem mobius_mobius_inv {M : Matrix (Fin 2) (Fin 2) K} (hdet : M.det ≠ 0) {x : K}
    (hx : M⁻¹ 1 0 * x + M⁻¹ 1 1 ≠ 0) : mobius M (mobius M⁻¹ x) = x := by
  have hmul : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr hdet)
  rw [← mobius_mul M M⁻¹ hx (by simp [hmul]), hmul, mobius_one]
@[simp] theorem mobius_cfStepMatrix (a x : K) :
    mobius (cfStepMatrix a) x = gaussBranch a x := by
  rw [mobius_def, gaussBranch_eq_inv]; simp [add_comm]
/-- Away from `0`, `(cfStepMatrix a)⁻¹` acts via `mobius` as `x ↦ x⁻¹ - a`. -/
theorem mobius_cfStepMatrix_inv (a : K) {x : K} (hx : x ≠ 0) :
    mobius (cfStepMatrix a)⁻¹ x = x⁻¹ - a := by
  rw [← mobius_adjugate_eq_inv (by simp), mobius_def, Matrix.adjugate_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    cfStepMatrix_one_one, cfStepMatrix_zero_one, cfStepMatrix_one_zero, cfStepMatrix_zero_zero,
    neg_mul]
  field_simp [hx]; ring

@[simp] theorem mobius_translationMatrix (a x : K) :
    mobius (Matrix.of fun i j : Fin 2 ↦ match i, j with
      | 0, 0 => 1 | 0, 1 => a | 1, 0 => 0 | 1, 1 => 1) x = a + x := by
  simp [mobius, add_comm]

@[simp] theorem mobius_translationMatrix_inv (a x : K) :
    mobius (Matrix.of fun i j : Fin 2 ↦ match i, j with
      | 0, 0 => 1 | 0, 1 => a | 1, 0 => 0 | 1, 1 => 1)⁻¹ x = x - a := by
  let T : Matrix (Fin 2) (Fin 2) K :=
    Matrix.of fun i j ↦ match i, j with | 0, 0 => 1 | 0, 1 => a | 1, 0 => 0 | 1, 1 => 1
  have hdet : T.det ≠ 0 := by rw [Matrix.det_fin_two]; simp [T]
  rw [← mobius_adjugate_eq_inv hdet, mobius_def, Matrix.adjugate_fin_two]
  simp [T, sub_eq_add_neg]

end Field

section OrderedField
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Every entry of `cfMatrixProd l` is nonnegative when all entries of `l` are nonnegative. -/
theorem cfMatrixProd_nonneg :
    ∀ {l : List K}, (∀ b ∈ l, 0 ≤ b) → ∀ i j : Fin 2, 0 ≤ cfMatrixProd l i j
  | [], _, i, j => by fin_cases i <;> fin_cases j <;> simp
  | b :: rest, h, i, j => by
    have hb : 0 ≤ b := h b List.mem_cons_self
    have ih := cfMatrixProd_nonneg fun x hx ↦ h x (List.mem_cons_of_mem b hx)
    have hS : ∀ r c, 0 ≤ cfStepMatrix b r c := fun r c ↦ by
      fin_cases r <;> fin_cases c <;> simp [hb]
    rw [cfMatrixProd_cons, Matrix.mul_apply]
    exact Finset.sum_nonneg fun r _ ↦ mul_nonneg (hS i r) (ih r j)

/-- For strictly positive `l` and `t ≥ 0`, `mobius (cfMatrixProd l) t = l.foldr gaussBranch t`. -/
theorem mobius_cfMatrixProd_eq_foldr :
    ∀ {l : List K} {t : K}, (∀ b ∈ l, 0 < b) → 0 ≤ t →
      mobius (cfMatrixProd l) t = l.foldr gaussBranch t
  | [], _, _, _ => by simp
  | b :: rest, t, h, ht => by
    have hr : ∀ x ∈ rest, 0 < x := fun x hx ↦ h x (List.mem_cons_of_mem b hx)
    have hnn : ∀ x ∈ rest, 0 ≤ x := fun x hx ↦ (hr x hx).le
    have h11 : 0 < cfMatrixProd rest 1 1 := by
      rw [cfMatrixProd_one_one]; exact continuant_pos_of_pos hr
    have h10 := cfMatrixProd_nonneg hnn 1 0
    have h01 := cfMatrixProd_nonneg hnn 0 1
    have h00 := cfMatrixProd_nonneg hnn 0 0
    have hN : cfMatrixProd rest 1 0 * t + cfMatrixProd rest 1 1 ≠ 0 := by positivity
    have hmob_nn : 0 ≤ mobius (cfMatrixProd rest) t := by rw [mobius_def]; positivity
    have hM : cfStepMatrix b 1 0 * mobius (cfMatrixProd rest) t + cfStepMatrix b 1 1 ≠ 0 := by
      have hb : 0 < b := h b List.mem_cons_self
      simp only [cfStepMatrix_one_zero, cfStepMatrix_one_one, one_mul]; positivity
    rw [cfMatrixProd_cons, mobius_mul_of_ne_zero (cfStepMatrix b) (cfMatrixProd rest) hN hM,
      mobius_cfStepMatrix, mobius_cfMatrixProd_eq_foldr hr ht, List.foldr_cons]

/-- For strictly positive `l` and `t ≥ 0`, `(cfMatrixProd l)ᵀ` acts via `mobius` as
`l.reverse.foldr gaussBranch t`. -/
theorem mobius_transpose_cfMatrixProd_eq_foldr {l : List K} (hl : ∀ b ∈ l, 0 < b)
    {t : K} (ht : 0 ≤ t) : mobius (cfMatrixProd l)ᵀ t = l.reverse.foldr gaussBranch t := by
  rw [transpose_cfMatrixProd]
  exact mobius_cfMatrixProd_eq_foldr (fun b hb ↦ hl b (List.mem_reverse.mp hb)) ht

end OrderedField

section Irrationality

/-- Any nonsingular rational matrix avoids a real Möbius pole at every irrational `x : ℝ`. -/
theorem mobius_denom_ne_zero_of_irrational {M : Matrix (Fin 2) (Fin 2) ℚ} (hdet : M.det ≠ 0)
    {x : ℝ} (hx : Irrational x) :
    (M.map (Rat.cast : ℚ → ℝ)) 1 0 * x + (M.map (Rat.cast : ℚ → ℝ)) 1 1 ≠ 0 := by
  simp only [Matrix.map_apply]; intro h0
  rcases eq_or_ne (M 1 0) 0 with h10 | h10
  · have h11 : M 1 1 = 0 := by
      rw [h10, Rat.cast_zero, zero_mul, zero_add] at h0; exact Rat.cast_eq_zero.mp h0
    apply hdet; rw [Matrix.det_fin_two, h10, h11]; simp
  · apply hx.ne_rat (-M 1 1 / M 1 0)
    have h10R : (M 1 0 : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr h10
    push_cast; field_simp [h10R]; linarith

/-- Any nonsingular rational matrix preserves irrationality under `mobius`. -/
theorem irrational_mobius_of_det_ne_zero {M : Matrix (Fin 2) (Fin 2) ℚ} (hdet : M.det ≠ 0)
    {x : ℝ} (hx : Irrational x) : Irrational (mobius (M.map (Rat.cast : ℚ → ℝ)) x) := by
  rintro ⟨r, hr⟩
  have hden := mobius_denom_ne_zero_of_irrational hdet hx
  rw [mobius_def] at hr; simp only [Matrix.map_apply] at hr hden
  have hr' : (r : ℝ) * ((M 1 0 : ℝ) * x + (M 1 1 : ℝ)) = (M 0 0 : ℝ) * x + (M 0 1 : ℝ) :=
    ((div_eq_iff hden).mp hr.symm).symm
  have heq : ((M 0 0 - r * M 1 0 : ℚ) : ℝ) * x = ((r * M 1 1 - M 0 1 : ℚ) : ℝ) := by
    push_cast; linarith
  rcases eq_or_ne (M 0 0 - r * M 1 0) 0 with hcoef | hcoef
  · have hrhs : r * M 1 1 - M 0 1 = 0 := by
      rw [hcoef, Rat.cast_zero, zero_mul] at heq; exact Rat.cast_eq_zero.mp heq.symm
    apply hdet
    have h00 : M 0 0 = r * M 1 0 := sub_eq_zero.mp hcoef
    have h01 : M 0 1 = r * M 1 1 := (sub_eq_zero.mp hrhs).symm
    rw [Matrix.det_fin_two, h00, h01]; ring
  · apply hx.ne_rat ((r * M 1 1 - M 0 1) / (M 0 0 - r * M 1 0))
    have hcR : (M 0 0 : ℝ) - r * M 1 0 ≠ 0 := by
      exact_mod_cast (Rat.cast_ne_zero (α := ℝ)).mpr hcoef
    push_cast; exact eq_div_of_mul_eq hcR (by push_cast at heq; linarith)

private lemma intMatrix_ratCast_aux (M : Matrix (Fin 2) (Fin 2) ℤ) (hdet : M.det ≠ 0) :
    (M.map (Int.cast : ℤ → ℚ)).map (Rat.cast : ℚ → ℝ) = M.map (Int.cast : ℤ → ℝ) ∧
      (M.map (Int.cast : ℤ → ℚ)).det ≠ 0 := by
  refine ⟨by ext i j; simp, ?_⟩
  have hd : (M.map (Int.cast : ℤ → ℚ)).det = (M.det : ℚ) := by
    simpa using (RingHom.map_det (Int.castRingHom ℚ) M).symm
  rw [hd]; exact Int.cast_ne_zero.mpr hdet
/-- Integer specialization: an integer matrix with `M.det ≠ 0` avoids poles at irrationals. -/
theorem mobius_int_denom_ne_zero_of_irrational {M : Matrix (Fin 2) (Fin 2) ℤ} (hdet : M.det ≠ 0)
    {x : ℝ} (hx : Irrational x) :
    (M.map (Int.cast : ℤ → ℝ)) 1 0 * x + (M.map (Int.cast : ℤ → ℝ)) 1 1 ≠ 0 := by
  obtain ⟨hmap, hdetQ⟩ := intMatrix_ratCast_aux M hdet
  rw [← hmap]; exact mobius_denom_ne_zero_of_irrational hdetQ hx
/-- Integer specialization: an integer matrix with `M.det ≠ 0` preserves irrationality. -/
theorem irrational_mobius_int_of_det_ne_zero {M : Matrix (Fin 2) (Fin 2) ℤ} (hdet : M.det ≠ 0)
    {x : ℝ} (hx : Irrational x) : Irrational (mobius (M.map (Int.cast : ℤ → ℝ)) x) := by
  obtain ⟨hmap, hdetQ⟩ := intMatrix_ratCast_aux M hdet
  rw [← hmap]; exact irrational_mobius_of_det_ne_zero hdetQ hx
end Irrationality

end Mobius

/-! ### 2. Block Transfer Matrices, Block Continuants, and Full Prefix Matrices -/

section BlockMatrices

section Semiring
variable {R : Type*} [Semiring R]

/-- Block transfer matrix `M_{[m, n]}(a) = M(a m) * ⋯ * M(a n)`, equal to `1` when `n < m`. -/
def cfBlockMatrix (a : ℕ → R) (m n : ℕ) : Matrix (Fin 2) (Fin 2) R :=
  cfMatrixProd ((List.Ico m (n + 1)).map a)

theorem cfBlockMatrix_def (a : ℕ → R) (m n : ℕ) :
    cfBlockMatrix a m n = cfMatrixProd ((List.Ico m (n + 1)).map a) := rfl
@[simp, grind =] theorem cfBlockMatrix_eq_one_of_lt {a : ℕ → R} {m n : ℕ} (h : n < m) :
    cfBlockMatrix a m n = 1 := by
  rw [cfBlockMatrix_def, List.Ico.eq_nil_of_le (by omega), List.map_nil, cfMatrixProd_nil]
@[simp, grind =] theorem cfBlockMatrix_self (a : ℕ → R) (m : ℕ) :
    cfBlockMatrix a m m = cfStepMatrix (a m) := by
  rw [cfBlockMatrix_def, List.Ico.succ_singleton, List.map_singleton, cfMatrixProd_singleton]
@[simp, grind =] theorem cfBlockMatrix_one_one (a : ℕ → R) (m n : ℕ) :
    cfBlockMatrix a m n 1 1 = continuant ((List.Ico m (n + 1)).map a) := by
  rw [cfBlockMatrix_def, cfMatrixProd_one_one]

/-- `(0, 1)` entry of `cfBlockMatrix a m n` when `m ≤ n`. -/
theorem cfBlockMatrix_zero_one_of_le (a : ℕ → R) {m n : ℕ} (h : m ≤ n) :
    cfBlockMatrix a m n 0 1 = continuant ((List.Ico (m + 1) (n + 1)).map a) := by
  rw [cfBlockMatrix_def, List.Ico.eq_cons (by omega), List.map_cons, cfMatrixProd_zero_one]
theorem cfBlockMatrix_zero_one_of_lt {a : ℕ → R} {m n : ℕ} (h : n < m) :
    cfBlockMatrix a m n 0 1 = 0 := by simp [h]
theorem cfBlockMatrix_one_zero {a : ℕ → R} {m n : ℕ} (hmn : m ≤ n) :
    cfBlockMatrix a m n 1 0 = continuant ((List.Ico m n).map a) := by
  rcases eq_or_lt_of_le hmn with rfl | hlt
  · rw [cfBlockMatrix_self, cfStepMatrix_one_zero, List.Ico.self_empty, List.map_nil,
      continuant_nil]
  · rw [cfBlockMatrix_def, List.Ico.succ_top (by omega : m ≤ n), List.map_append,
      List.map_singleton, cfMatrixProd_one_zero]
theorem cfBlockMatrix_zero_zero {a : ℕ → R} {m n : ℕ} (hmn : m ≤ n) :
    cfBlockMatrix a m n 0 0 =
      if m = n then 0 else continuant ((List.Ico (m + 1) n).map a) := by
  rcases eq_or_lt_of_le hmn with rfl | hlt
  · simp
  · simp only [hlt.ne, ↓reduceIte]
    rw [cfBlockMatrix_def, List.Ico.succ_top (by omega : m ≤ n),
      List.Ico.eq_cons (by omega : m < n), List.cons_append, List.map_cons, List.map_append,
      List.map_singleton, ← List.cons_append, cfMatrixProd_zero_zero]
/-- Block concatenation `M_{[m, k]}(a) * M_{[k + 1, n]}(a) = M_{[m, n]}(a)`. -/
theorem cfBlockMatrix_mul_cfBlockMatrix (a : ℕ → R) {m k n : ℕ} (hmk : m ≤ k + 1) (hkn : k ≤ n) :
    cfBlockMatrix a m k * cfBlockMatrix a (k + 1) n = cfBlockMatrix a m n := by
  rw [cfBlockMatrix_def, cfBlockMatrix_def, cfBlockMatrix_def, ← cfMatrixProd_append,
    ← List.map_append, List.Ico.append_consecutive hmk (by omega)]
/-- Right-end step multiplication `M_{[m, n]}(a) * M(a (n + 1)) = M_{[m, n + 1]}(a)`. -/
theorem cfBlockMatrix_succ_right (a : ℕ → R) {m n : ℕ} (hmn : m ≤ n + 1) :
    cfBlockMatrix a m n * cfStepMatrix (a (n + 1)) = cfBlockMatrix a m (n + 1) := by
  simpa only [cfBlockMatrix_self] using
    cfBlockMatrix_mul_cfBlockMatrix a (k := n) hmn (Nat.le_succ n)
/-- Index-shift invariance of `cfBlockMatrix`. -/
theorem cfBlockMatrix_shift (a : ℕ → R) (d m n : ℕ) :
    cfBlockMatrix (fun i ↦ a (d + i)) m n = cfBlockMatrix a (d + m) (d + n) := by
  have hmap : (List.Ico m (n + 1)).map (fun i ↦ a (d + i)) =
      ((List.Ico m (n + 1)).map (d + ·)).map a := by rw [List.map_map]; rfl
  rw [cfBlockMatrix_def, cfBlockMatrix_def, hmap, List.Ico.map_add, add_comm m d,
    add_comm (n + 1) d, Nat.add_assoc d n 1]
private lemma map_cfMatrixProd {S : Type*} [Semiring S] (f : R →+* S) (l : List R) :
    (cfMatrixProd l).map f = cfMatrixProd (l.map f) := by
  induction l with
  | nil => ext i j; fin_cases i <;> fin_cases j <;> simp
  | cons x rest ih =>
    have hs : (cfStepMatrix x).map f = cfStepMatrix (f x) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp
    rw [cfMatrixProd_cons, Matrix.map_mul, ih, hs, List.map_cons, cfMatrixProd_cons]

theorem map_cfBlockMatrix {S : Type*} [Semiring S] (f : R →+* S) (a : ℕ → R) (m n : ℕ) :
    (cfBlockMatrix a m n).map f = cfBlockMatrix (fun i ↦ f (a i)) m n := by
  rw [cfBlockMatrix_def, cfBlockMatrix_def, map_cfMatrixProd]
  simp only [List.map_map, Function.comp_def]
end Semiring

section CommSemiring
variable {R : Type*} [CommSemiring R]

theorem transpose_cfBlockMatrix (a : ℕ → R) (m n : ℕ) :
    (cfBlockMatrix a m n)ᵀ = cfMatrixProd ((List.Ico m (n + 1)).map a).reverse := by
  rw [cfBlockMatrix_def]; exact transpose_cfMatrixProd ((List.Ico m (n + 1)).map a)

end CommSemiring

section NatBlock
variable (a : ℕ → ℕ)

/-- Block continuant denominator `q_{[m, n]}(a) = continuant [a m, …, a n] : ℕ`. -/
def cfBlockDen (m n : ℕ) : ℕ := continuant ((List.Ico m (n + 1)).map a)
theorem cfBlockDen_def (m n : ℕ) : cfBlockDen a m n = continuant ((List.Ico m (n + 1)).map a) := rfl

/-- Block continuant numerator `p_{[m, n]}(a) : ℕ`, equal to `0` for `n < m` and
`q_{[m + 1, n]}(a)` for `m ≤ n`. -/
def cfBlockNum (m n : ℕ) : ℕ := if n < m then 0 else cfBlockDen a (m + 1) n
theorem cfBlockNum_def (m n : ℕ) :
    cfBlockNum a m n = if n < m then 0 else cfBlockDen a (m + 1) n := rfl
@[simp, grind =] theorem cfBlockDen_eq_one_of_lt {m n : ℕ} (h : n < m) : cfBlockDen a m n = 1 := by
  rw [cfBlockDen_def, List.Ico.eq_nil_of_le (by omega), List.map_nil, continuant_nil]
@[simp, grind =] theorem cfBlockDen_self (m : ℕ) : cfBlockDen a m m = a m := by
  rw [cfBlockDen_def, List.Ico.succ_singleton, List.map_singleton, continuant_singleton]
@[simp, grind =] theorem cfBlockNum_eq_zero_of_lt {m n : ℕ} (h : n < m) : cfBlockNum a m n = 0 := by
  simp [cfBlockNum_def, h]
@[simp, grind =] theorem cfBlockNum_eq_cfBlockDen {m n : ℕ} (h : m ≤ n) :
    cfBlockNum a m n = cfBlockDen a (m + 1) n := by simp [cfBlockNum_def, h]
@[grind =] theorem cfBlockNum_self (m : ℕ) : cfBlockNum a m m = 1 := by
  rw [cfBlockNum_eq_cfBlockDen a le_rfl, cfBlockDen_eq_one_of_lt a (Nat.lt_succ_self m)]
theorem cfBlockDen_shift (d m n : ℕ) :
    cfBlockDen (fun i ↦ a (d + i)) m n = cfBlockDen a (d + m) (d + n) := by
  have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℕ ↦ M 1 1) (cfBlockMatrix_shift a d m n)
  simpa only [cfBlockMatrix_one_one, ← cfBlockDen_def] using h
@[simp, grind =] theorem cfBlockDen_one_eq_cfDenSeq (n : ℕ) : cfBlockDen a 1 n = cfDenSeq a n := by
  rw [cfBlockDen_def, cfDenSeq_eq_continuant]
  have hIco : List.Ico 1 (n + 1) = (List.range n).map (1 + ·) := by
    rw [← List.Ico.zero_bot, List.Ico.map_add, Nat.zero_add, Nat.add_comm n 1]
  rw [hIco, List.map_map]; congr 1; ext i; simp [add_comm]
@[simp, grind =] theorem cfBlockNum_one_eq_cfNumSeqInt (n : ℕ) :
    (cfBlockNum a 1 n : ℤ) = cfNumSeqInt 0 a n := by
  cases n with
  | zero => simp
  | succ k =>
    have h1 : cfDen (fun j ↦ a (j + 1 + 1)) k = cfDenSeq (fun j ↦ a (1 + j)) k := by
      rw [cfDenSeq_def]; congr 1; funext j; congr 1; omega
    rw [cfBlockNum_eq_cfBlockDen a (Nat.succ_le_succ (Nat.zero_le k)),
      cfNumSeqInt_def, zero_mul, zero_add, cfNum_succ_eq_cfDen_shift, h1,
      ← cfBlockDen_one_eq_cfDenSeq, cfBlockDen_shift, Nat.add_comm 1 k]
theorem cfBlockDen_natCast {R : Type*} [Semiring R] (m n : ℕ) :
    (cfBlockDen a m n : R) = continuant ((List.Ico m (n + 1)).map fun i ↦ (a i : R)) := by
  rw [cfBlockDen_def]
  simpa [Function.comp_def] using map_continuant (Nat.castRingHom R) ((List.Ico m (n + 1)).map a)
theorem cfBlockMatrix_natCast_one_one {R : Type*} [Semiring R] (m n : ℕ) :
    cfBlockMatrix (fun i ↦ (a i : R)) m n 1 1 = (cfBlockDen a m n : R) := by
  rw [cfBlockMatrix_one_one, cfBlockDen_natCast]
theorem cfBlockMatrix_natCast_zero_one {R : Type*} [Semiring R] (m n : ℕ) :
    cfBlockMatrix (fun i ↦ (a i : R)) m n 0 1 = (cfBlockNum a m n : R) := by
  rcases lt_or_ge n m with h | h
  · simp [h]
  · rw [cfBlockMatrix_zero_one_of_le _ h, cfBlockNum_eq_cfBlockDen a h, cfBlockDen_natCast]

/-- Positivity lower bound `1 ≤ cfBlockDen a m n` when `1 ≤ a j` on `[m, n]`. -/
theorem one_le_cfBlockDen {a : ℕ → ℕ} {m n : ℕ} (ha : ∀ j, m ≤ j → j ≤ n → 1 ≤ a j) :
    1 ≤ cfBlockDen a m n := by
  rw [cfBlockDen_def]
  exact one_le_continuant fun b hb ↦ by
    rcases List.mem_map.mp hb with ⟨j, hj, rfl⟩
    rw [List.Ico.mem] at hj; exact ha j hj.1 (by omega)

theorem cfBlockDen_pos {a : ℕ → ℕ} {m n : ℕ} (ha : ∀ j, m ≤ j → j ≤ n → 1 ≤ a j) :
    0 < cfBlockDen a m n := one_le_cfBlockDen ha

end NatBlock

section CommRing
variable {R : Type*} [CommRing R]

/-- Determinant of the block transfer matrix: `det M_{[m, n]}(a) = (-1) ^ (n + 1 - m)`. -/
@[simp] theorem det_cfBlockMatrix (a : ℕ → R) (m n : ℕ) :
    (cfBlockMatrix a m n).det = (-1 : R) ^ (n + 1 - m) := by
  rw [cfBlockMatrix_def, det_cfMatrixProd, List.length_map, List.Ico.length]

/-- Full prefix transfer matrix `M_{[0, n]}(a₀, a)` encoding `a₀` and `a 1, …, a n`. -/
def cfFullMatrix (a₀ : R) (a : ℕ → R) (n : ℕ) : Matrix (Fin 2) (Fin 2) R :=
  (Matrix.of fun i j : Fin 2 ↦
    match i, j with | 0, 0 => 1 | 0, 1 => a₀ | 1, 0 => 0 | 1, 1 => 1) * cfBlockMatrix a 1 n

theorem cfFullMatrix_def (a₀ : R) (a : ℕ → R) (n : ℕ) :
    cfFullMatrix a₀ a n =
      (Matrix.of fun i j : Fin 2 ↦
        match i, j with | 0, 0 => 1 | 0, 1 => a₀ | 1, 0 => 0 | 1, 1 => 1) *
          cfBlockMatrix a 1 n := rfl

@[simp, grind =] theorem cfFullMatrix_zero (a₀ : R) (a : ℕ → R) :
    cfFullMatrix a₀ a 0 =
      Matrix.of fun i j : Fin 2 ↦
        match i, j with | 0, 0 => 1 | 0, 1 => a₀ | 1, 0 => 0 | 1, 1 => 1 := by
  rw [cfFullMatrix_def, cfBlockMatrix_eq_one_of_lt Nat.zero_lt_one, Matrix.mul_one]

/-- Splitting identity `cfFullMatrix a₀ a m * cfBlockMatrix a (m + 1) n = cfFullMatrix a₀ a n`. -/
theorem cfFullMatrix_mul_cfBlockMatrix (a₀ : R) (a : ℕ → R) {m n : ℕ} (hmn : m ≤ n) :
    cfFullMatrix a₀ a m * cfBlockMatrix a (m + 1) n = cfFullMatrix a₀ a n := by
  rw [cfFullMatrix_def, cfFullMatrix_def, Matrix.mul_assoc,
    cfBlockMatrix_mul_cfBlockMatrix a (by omega) hmn]

/-- Determinant of the full prefix matrix: `det (cfFullMatrix a₀ a n) = (-1) ^ n`. -/
@[simp] theorem det_cfFullMatrix (a₀ : R) (a : ℕ → R) (n : ℕ) :
    (cfFullMatrix a₀ a n).det = (-1 : R) ^ n := by
  rw [cfFullMatrix_def, Matrix.det_mul, Matrix.det_fin_two, det_cfBlockMatrix]
  simp

end CommRing

section FullEntries

@[simp] theorem cfFullMatrix_zero_one (a₀ : ℤ) (a : ℕ → ℕ) (n : ℕ) :
    cfFullMatrix a₀ (fun i ↦ (a i : ℤ)) n 0 1 = cfNumSeqInt a₀ a n := by
  rw [cfFullMatrix_def, Matrix.mul_apply, Fin.sum_univ_two]
  simp only [Matrix.of_apply, one_mul, cfBlockMatrix_natCast_zero_one,
    cfBlockMatrix_natCast_one_one, cfBlockNum_one_eq_cfNumSeqInt, cfBlockDen_one_eq_cfDenSeq,
    cfNumSeqInt_def]
  simp [add_comm]
@[simp] theorem cfFullMatrix_one_one (a₀ : ℤ) (a : ℕ → ℕ) (n : ℕ) :
    cfFullMatrix a₀ (fun i ↦ (a i : ℤ)) n 1 1 = (cfDenSeq a n : ℤ) := by
  rw [cfFullMatrix_def, Matrix.mul_apply, Fin.sum_univ_two]
  simp only [Matrix.of_apply, zero_mul, one_mul, zero_add, cfBlockMatrix_natCast_one_one,
    cfBlockDen_one_eq_cfDenSeq]
theorem cfFullMatrix_zero_zero (a₀ : ℤ) (a : ℕ → ℕ) {n : ℕ} (hn : 1 ≤ n) :
    cfFullMatrix a₀ (fun i ↦ (a i : ℤ)) n 0 0 = cfNumSeqInt a₀ a (n - 1) := by
  rw [cfFullMatrix_def, Matrix.mul_apply, Fin.sum_univ_two]
  simp only [Matrix.of_apply, one_mul, cfBlockMatrix_zero_zero hn, cfBlockMatrix_one_zero hn]
  rcases eq_or_lt_of_le hn with rfl | hlt
  · simp
  · simp only [hlt.ne, ↓reduceIte]
    have h1 : continuant ((List.Ico 2 n).map fun i ↦ (a i : ℤ)) =
        (cfBlockNum a 1 (n - 1) : ℤ) := by
      rw [cfBlockNum_eq_cfBlockDen a (by omega : 1 ≤ n - 1), cfBlockDen_natCast,
        show n - 1 + 1 = n by omega]
    have h2 : continuant ((List.Ico 1 n).map fun i ↦ (a i : ℤ)) = (cfBlockDen a 1 (n - 1) : ℤ) := by
      rw [cfBlockDen_natCast, show n - 1 + 1 = n by omega]
    rw [h1, h2, cfBlockNum_one_eq_cfNumSeqInt, cfBlockDen_one_eq_cfDenSeq, cfNumSeqInt_def,
      cfNumSeqInt_def]
    simp [add_comm]
theorem cfFullMatrix_one_zero (a₀ : ℤ) (a : ℕ → ℕ) {n : ℕ} (hn : 1 ≤ n) :
    cfFullMatrix a₀ (fun i ↦ (a i : ℤ)) n 1 0 = (cfDenSeq a (n - 1) : ℤ) := by
  rw [cfFullMatrix_def, Matrix.mul_apply, Fin.sum_univ_two]
  simp only [Matrix.of_apply, zero_mul, one_mul, zero_add, cfBlockMatrix_one_zero hn]
  rw [← cfBlockDen_one_eq_cfDenSeq a (n - 1), cfBlockDen_natCast, show n - 1 + 1 = n by omega]

end FullEntries

end BlockMatrices

/-! ### 3. Plücker Splitting Identities and Real Continued-Fraction Bridges -/

section PluckerAndBridges

private def det2 {R : Type*} [Ring R] (u v : Fin 2 → R) : R := u 0 * v 1 - u 1 * v 0
private def col1 {R : Type*} (M : Matrix (Fin 2) (Fin 2) R) : Fin 2 → R := fun i ↦ M i 1
private lemma det2_plucker {R : Type*} [CommRing R] (u v w : Fin 2 → R) :
    det2 u v • w = det2 u w • v - det2 v w • u := by
  ext i; fin_cases i <;> simp [det2] <;> ring
private lemma det2_col1_mul {R : Type*} [CommRing R] (A B : Matrix (Fin 2) (Fin 2) R) :
    det2 (col1 A) (col1 (A * B)) = -A.det * B 0 1 := by
  simp only [det2, col1, Matrix.mul_apply, Fin.sum_univ_two, Matrix.det_fin_two]; ring

private lemma plucker_transfer (a : ℕ → ℕ) (M : ℕ → Matrix (Fin 2) (Fin 2) ℤ)
    {d r s t : ℕ} (hdr : d ≤ r + 1) (hrs : r < s) (hst : s < t)
    (hMs : M r * cfBlockMatrix (fun i ↦ (a i : ℤ)) (r + 1) s = M s)
    (hMt1 : M r * cfBlockMatrix (fun i ↦ (a i : ℤ)) (r + 1) t = M t)
    (hMt2 : M s * cfBlockMatrix (fun i ↦ (a i : ℤ)) (s + 1) t = M t)
    (hdetr : (M r).det = (-1 : ℤ) ^ (r + 1 - d))
    (hdets : (M s).det = (-1 : ℤ) ^ (s + 1 - d)) :
    (cfBlockDen a (r + 2) s : ℤ) • col1 (M t) =
      (cfBlockDen a (r + 2) t : ℤ) • col1 (M s) +
        (-1 : ℤ) ^ (s - r + 1) • ((cfBlockDen a (s + 2) t : ℤ) • col1 (M r)) := by
  have hrs_det : det2 (col1 (M r)) (col1 (M s)) =
      (-1 : ℤ) ^ (r + 2 - d) * (cfBlockDen a (r + 2) s : ℤ) := by
    rw [← hMs, det2_col1_mul, hdetr, cfBlockMatrix_natCast_zero_one,
      cfBlockNum_eq_cfBlockDen a hrs, show r + 2 - d = (r + 1 - d) + 1 by omega, pow_succ]; ring
  have hrt_det : det2 (col1 (M r)) (col1 (M t)) =
      (-1 : ℤ) ^ (r + 2 - d) * (cfBlockDen a (r + 2) t : ℤ) := by
    rw [← hMt1, det2_col1_mul, hdetr, cfBlockMatrix_natCast_zero_one,
      cfBlockNum_eq_cfBlockDen a (hrs.trans hst),
      show r + 2 - d = (r + 1 - d) + 1 by omega, pow_succ]; ring
  have hst_det : det2 (col1 (M s)) (col1 (M t)) =
      (-1 : ℤ) ^ (s + 2 - d) * (cfBlockDen a (s + 2) t : ℤ) := by
    rw [← hMt2, det2_col1_mul, hdets, cfBlockMatrix_natCast_zero_one,
      cfBlockNum_eq_cfBlockDen a hst, show s + 2 - d = (s + 1 - d) + 1 by omega, pow_succ]; ring
  have hpl := congrArg (((-1 : ℤ) ^ (r + 2 - d)) • ·)
    (det2_plucker (col1 (M r)) (col1 (M s)) (col1 (M t)))
  rw [smul_sub, ← mul_smul, ← mul_smul, ← mul_smul, hrs_det, hrt_det, hst_det,
    ← mul_assoc, ← mul_assoc, ← mul_assoc, ← pow_add, ← pow_add] at hpl
  have heven1 : (-1 : ℤ) ^ (r + 2 - d + (r + 2 - d)) = 1 := by
    rw [show r + 2 - d + (r + 2 - d) = 2 * (r + 2 - d) by omega, pow_mul]; norm_num
  have heven2 : (-1 : ℤ) ^ (r + 2 - d + (s + 2 - d)) = -((-1 : ℤ) ^ (s - r + 1)) := by
    have hpow : (-1 : ℤ) ^ (r + 2 - d + (s + 2 - d)) = (-1 : ℤ) ^ (s - r) := by
      rw [show r + 2 - d + (s + 2 - d) = s - r + 2 * (r + 2 - d) by omega, pow_add, pow_mul]
      norm_num
    rw [hpow, pow_succ]; ring
  rw [heven1, one_mul, one_mul, heven2, neg_mul, neg_smul, sub_neg_eq_add, mul_smul] at hpl
  exact hpl

private lemma plucker_cfFullMatrix (a₀ : ℤ) (a : ℕ → ℕ) {r s t : ℕ} (hrs : r < s) (hst : s < t) :
    (cfBlockDen a (r + 2) s : ℤ) • col1 (cfFullMatrix a₀ (fun i ↦ (a i : ℤ)) t) =
      (cfBlockDen a (r + 2) t : ℤ) • col1 (cfFullMatrix a₀ (fun i ↦ (a i : ℤ)) s) +
        (-1 : ℤ) ^ (s - r + 1) •
          ((cfBlockDen a (s + 2) t : ℤ) • col1 (cfFullMatrix a₀ (fun i ↦ (a i : ℤ)) r)) :=
  plucker_transfer a (cfFullMatrix a₀ fun i ↦ (a i : ℤ)) (d := 1) (Nat.le_add_left 1 r) hrs hst
    (cfFullMatrix_mul_cfBlockMatrix a₀ _ hrs.le)
    (cfFullMatrix_mul_cfBlockMatrix a₀ _ (hrs.trans hst).le)
    (cfFullMatrix_mul_cfBlockMatrix a₀ _ hst.le)
    (by rw [det_cfFullMatrix, Nat.add_sub_cancel])
    (by rw [det_cfFullMatrix, Nat.add_sub_cancel])

/-- Three-index Plücker contraction identity for `cfNumSeqInt`. -/
theorem cfNumSeqInt_contraction_identity (a₀ : ℤ) (a : ℕ → ℕ) {r s t : ℕ}
    (hrs : r < s) (hst : s < t) :
    (cfBlockDen a (r + 2) s : ℤ) * cfNumSeqInt a₀ a t =
      (cfBlockDen a (r + 2) t : ℤ) * cfNumSeqInt a₀ a s +
        (-1 : ℤ) ^ (s - r + 1) * (cfBlockDen a (s + 2) t : ℤ) * cfNumSeqInt a₀ a r := by
  simpa [col1, smul_eq_mul, mul_assoc] using congrFun (plucker_cfFullMatrix a₀ a hrs hst) 0

/-- Three-index Plücker contraction identity for `cfDenSeq`. -/
theorem cfDenSeq_contraction_identity (a : ℕ → ℕ) {r s t : ℕ} (hrs : r < s) (hst : s < t) :
    (cfBlockDen a (r + 2) s : ℤ) * (cfDenSeq a t : ℤ) =
      (cfBlockDen a (r + 2) t : ℤ) * (cfDenSeq a s : ℤ) +
        (-1 : ℤ) ^ (s - r + 1) * (cfBlockDen a (s + 2) t : ℤ) * (cfDenSeq a r : ℤ) := by
  simpa [col1, smul_eq_mul, mul_assoc] using congrFun (plucker_cfFullMatrix 0 a hrs hst) 1

/-- Base Plücker identity (`q_s * p_t = q_t * p_s + (-1) ^ s * q_{[s + 2, t]}`) for `s < t`. -/
theorem cfDenSeq_mul_cfNumSeqInt_sub_eq_cfBlockDen (a₀ : ℤ) (a : ℕ → ℕ) {s t : ℕ} (hst : s < t) :
    (cfDenSeq a s : ℤ) * cfNumSeqInt a₀ a t =
      (cfDenSeq a t : ℤ) * cfNumSeqInt a₀ a s + (-1 : ℤ) ^ s * (cfBlockDen a (s + 2) t : ℤ) := by
  let aZ : ℕ → ℤ := fun i ↦ (a i : ℤ)
  have hmul := cfFullMatrix_mul_cfBlockMatrix a₀ aZ hst.le
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ ↦ M 0 1) hmul
  have h11 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ ↦ M 1 1) hmul
  dsimp only [aZ] at h01 h11
  simp only [Matrix.mul_apply, Fin.sum_univ_two, cfFullMatrix_zero_one, cfFullMatrix_one_one,
    cfBlockMatrix_natCast_zero_one, cfBlockMatrix_natCast_one_one,
    cfBlockNum_eq_cfBlockDen a hst] at h01 h11
  have hdet := det_cfFullMatrix a₀ aZ s
  rcases s with _ | m
  · have h00 : cfFullMatrix a₀ (fun i ↦ (a i : ℤ)) 0 0 0 = 1 := by simp
    have h10 : cfFullMatrix a₀ (fun i ↦ (a i : ℤ)) 0 1 0 = 0 := by simp
    rw [h00] at h01; rw [h10] at h11
    simp only [Nat.succ_eq_add_one, one_mul, zero_mul, zero_add, cfDenSeq_zero,
      Nat.cast_one] at h01 h11
    simp only [cfDenSeq_zero, Nat.cast_one, one_mul, pow_zero]
    rw [← h01, ← h11, cfNumSeqInt_zero]; ring
  · have h00 := cfFullMatrix_zero_zero a₀ a (Nat.succ_pos m)
    have h10 := cfFullMatrix_one_zero a₀ a (Nat.succ_pos m)
    rw [Nat.succ_sub_one] at h00 h10
    rw [Nat.succ_eq_add_one] at h00 h10
    dsimp only [aZ] at hdet
    rw [Matrix.det_fin_two, h00, h10, cfFullMatrix_zero_one, cfFullMatrix_one_one] at hdet
    rw [h00] at h01; rw [h10] at h11
    simp only [Nat.succ_eq_add_one] at h01 h11 hdet
    rw [← h01, ← h11, ← hdet]; ring

/-- Block-denominator Plücker splitting identity for `m ≤ r + 1` and `r < s < t`. -/
theorem cfBlockDen_contraction_identity (a : ℕ → ℕ) {m r s t : ℕ}
    (hmr : m ≤ r + 1) (hrs : r < s) (hst : s < t) :
    (cfBlockDen a (r + 2) s : ℤ) * (cfBlockDen a m t : ℤ) =
      (cfBlockDen a (r + 2) t : ℤ) * (cfBlockDen a m s : ℤ) +
        (-1 : ℤ) ^ (s - r + 1) * (cfBlockDen a (s + 2) t : ℤ) * (cfBlockDen a m r : ℤ) := by
  let aZ : ℕ → ℤ := fun i ↦ (a i : ℤ)
  have h := plucker_transfer a (cfBlockMatrix aZ m) hmr hrs hst
    (cfBlockMatrix_mul_cfBlockMatrix aZ hmr hrs.le)
    (cfBlockMatrix_mul_cfBlockMatrix aZ hmr (hrs.trans hst).le)
    (cfBlockMatrix_mul_cfBlockMatrix aZ (by omega) hst.le)
    (det_cfBlockMatrix aZ m r) (det_cfBlockMatrix aZ m s)
  have h1 := congrFun h 1
  simp only [Pi.add_apply, Pi.smul_apply, col1, smul_eq_mul, aZ,
    cfBlockMatrix_natCast_one_one] at h1
  simpa only [mul_assoc] using h1

/-- For irrational `x : ℝ`, `(GenContFract.of x).nums k = cfNumSeqInt ⌊x⌋ (cfPartQuotNat x) k`. -/
theorem genContFract_of_nums_eq_cfNumSeqInt {x : ℝ} (hx : Irrational x) (k : ℕ) :
    (GenContFract.of x).nums k = (cfNumSeqInt ⌊x⌋ (Dynamics.cfPartQuotNat x) k : ℝ) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    have hcast : ∀ j, (Dynamics.cfPartQuotNat x (j + 1) : ℝ) =
        (Dynamics.cfPartQuot x (j + 1) : ℝ) := fun j ↦ by
      rw [Dynamics.cfPartQuotNat_def, ← Int.cast_natCast,
        Int.toNat_of_nonneg (by linarith [Dynamics.one_le_cfPartQuot_succ hx j])]
    rcases k with _ | _ | k
    · simp [zeroth_num_eq_h, of_h_eq_floor]
    · rw [first_num_eq (Dynamics.genContFract_of_s_get? hx 0), of_h_eq_floor, cfNumSeqInt_one]
      push_cast; rw [hcast 0]; ring
    · rw [nums_recurrence (Dynamics.genContFract_of_s_get? hx (k + 1))
        (ih k (by omega)) (ih (k + 1) (by omega)), cfNumSeqInt_add_two]
      dsimp only; push_cast; rw [hcast (k + 1), one_mul]

/-- For irrational `x : ℝ`, `(GenContFract.of x).dens k = cfDenSeq (cfPartQuotNat x) k`. -/
theorem genContFract_of_dens_eq_cfDenSeq {x : ℝ} (hx : Irrational x) (k : ℕ) :
    (GenContFract.of x).dens k = (cfDenSeq (Dynamics.cfPartQuotNat x) k : ℝ) := by
  rw [Dynamics.genContFract_of_dens_eq_convDen hx k, Dynamics.convDen_def, cfDenSeq_def]

/-- For irrational `x : ℝ`, `x.convergent k` equals `cfNumSeqInt ⌊x⌋ (cfPartQuotNat x) k /
cfDenSeq (cfPartQuotNat x) k`. -/
theorem convergent_eq_cfNumSeqInt_div_cfDenSeq_cfPartQuotNat {x : ℝ} (hx : Irrational x) (k : ℕ) :
    x.convergent k =
      (cfNumSeqInt ⌊x⌋ (Dynamics.cfPartQuotNat x) k : ℚ) /
        (cfDenSeq (Dynamics.cfPartQuotNat x) k : ℚ) := by
  apply Rat.cast_injective (α := ℝ)
  rw [← Real.convs_eq_convergent, conv_eq_num_div_den, genContFract_of_nums_eq_cfNumSeqInt hx k,
    genContFract_of_dens_eq_cfDenSeq hx k]
  push_cast; rfl

/-- On `[0, 1)`, `cfBlockMatrix (cfDigit x) 1 n` maps `gaussMap^[n] x` back to `x`. -/
theorem mobius_cfBlockMatrix_cfDigit_gaussMap {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) {n : ℕ}
    (hd : ∀ j, 1 ≤ j → j ≤ n → 1 ≤ cfDigit x j) :
    mobius (cfBlockMatrix (fun i ↦ (cfDigit x i : ℝ)) 1 n) (gaussMap^[n] x) = x := by
  rw [cfBlockMatrix_def]
  have hIco : List.Ico 1 (n + 1) = (List.range n).map (1 + ·) := by
    rw [← List.Ico.zero_bot, List.Ico.map_add, Nat.zero_add, Nat.add_comm n 1]
  rw [hIco, List.map_map]
  have hcomp : ((fun i ↦ (cfDigit x i : ℝ)) ∘ (1 + ·)) = fun i ↦ (cfDigit x (i + 1) : ℝ) := by
    ext i; simp [add_comm]
  rw [hcomp]
  have hpos : ∀ b ∈ (List.range n).map (fun i ↦ (cfDigit x (i + 1) : ℝ)), 0 < b := fun _ hb ↦ by
    rcases List.mem_map.mp hb with ⟨i, hi, rfl⟩
    exact Nat.cast_pos.mpr (hd (i + 1) (by omega) (by have := List.mem_range.mp hi; omega))
  rw [mobius_cfMatrixProd_eq_foldr hpos (iterate_gaussMap_mem_Ico hx n).1]
  exact (eq_foldr_gaussBranch_cfDigit hx n).symm

/-- On `[0, 1)`, `(cfBlockMatrix (cfDigit x) 1 n)⁻¹` maps `x` to `gaussMap^[n] x`. -/
theorem mobius_inv_cfBlockMatrix_cfDigit {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) {n : ℕ}
    (hd : ∀ j, 1 ≤ j → j ≤ n → 1 ≤ cfDigit x j) :
    mobius (cfBlockMatrix (fun i ↦ (cfDigit x i : ℝ)) 1 n)⁻¹ x = gaussMap^[n] x := by
  let M := cfBlockMatrix (fun i ↦ (cfDigit x i : ℝ)) 1 n
  have hdet : M.det ≠ 0 := by
    rw [det_cfBlockMatrix]; exact pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
  have h10 : 0 ≤ M 1 0 := cfMatrixProd_nonneg (fun _ hb ↦ by
    rcases List.mem_map.mp hb with ⟨j, _, rfl⟩; exact Nat.cast_nonneg _) 1 0
  have h11 : 0 < M 1 1 := by
    simp only [M, cfBlockMatrix_natCast_one_one]
    exact Nat.cast_pos.mpr (cfBlockDen_pos fun j h1 h2 ↦ hd j h1 h2)
  have ht : 0 ≤ gaussMap^[n] x := (iterate_gaussMap_mem_Ico hx n).1
  have hden : M 1 0 * gaussMap^[n] x + M 1 1 ≠ 0 := by positivity
  have hfg := mobius_cfBlockMatrix_cfDigit_gaussMap hx hd
  change mobius M⁻¹ x = gaussMap^[n] x
  conv_lhs => arg 2; rw [← hfg]
  exact mobius_inv_mobius hdet hden

/-- For irrational `x : ℝ`, `cfFullMatrix ⌊x⌋ (cfPartQuotNat x) n` maps `gaussMap^[n] (fract x)`
to `x`. -/
theorem mobius_cfFullMatrix_gaussMap {x : ℝ} (hx : Irrational x) (n : ℕ) :
    mobius (cfFullMatrix (⌊x⌋ : ℝ) (fun i ↦ (Dynamics.cfPartQuotNat x i : ℝ)) n)
      (gaussMap^[n] (Int.fract x)) = x := by
  let y := Int.fract x
  have hy : y ∈ Ico (0 : ℝ) 1 := ⟨Int.fract_nonneg x, Int.fract_lt_one x⟩
  have hdig : ∀ k, Dynamics.cfPartQuotNat x (k + 1) = cfDigit y (k + 1) := fun k ↦ by
    rw [Dynamics.cfPartQuotNat_succ, cfDigit_succ]
  have hd : ∀ j, 1 ≤ j → j ≤ n → 1 ≤ cfDigit y j := fun j hj _ ↦ by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hj
    rw [← hdig k]; exact Dynamics.one_le_cfPartQuotNat_succ hx k
  have hM : cfBlockMatrix (fun i ↦ (Dynamics.cfPartQuotNat x i : ℝ)) 1 n =
      cfBlockMatrix (fun i ↦ (cfDigit y i : ℝ)) 1 n := by
    rw [cfBlockMatrix_def, cfBlockMatrix_def]; congr 1
    refine List.map_congr_left fun i hi ↦ ?_
    rw [List.Ico.mem] at hi
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hi.1; rw [hdig k]
  let B := cfBlockMatrix (fun i ↦ (cfDigit y i : ℝ)) 1 n
  have hB10 : 0 ≤ B 1 0 := cfMatrixProd_nonneg (fun _ hb ↦ by
    rcases List.mem_map.mp hb with ⟨j, _, rfl⟩; exact Nat.cast_nonneg _) 1 0
  have hB11 : 0 < B 1 1 := by
    simp only [B, cfBlockMatrix_natCast_one_one]
    exact Nat.cast_pos.mpr (cfBlockDen_pos fun j h1 h2 ↦ hd j h1 h2)
  have ht : 0 ≤ gaussMap^[n] y := (iterate_gaussMap_mem_Ico hy n).1
  rw [cfFullMatrix_def, hM, mobius_mul_of_ne_zero _ B (by positivity) (by simp),
    mobius_cfBlockMatrix_cfDigit_gaussMap hy hd, mobius_translationMatrix, Int.floor_add_fract]

/-- For irrational `x : ℝ`, `(cfFullMatrix ⌊x⌋ (cfPartQuotNat x) n)⁻¹` maps `x` to
`gaussMap^[n] (fract x)`. -/
theorem mobius_inv_cfFullMatrix {x : ℝ} (hx : Irrational x) (n : ℕ) :
    mobius (cfFullMatrix (⌊x⌋ : ℝ) (fun i ↦ (Dynamics.cfPartQuotNat x i : ℝ)) n)⁻¹ x =
      gaussMap^[n] (Int.fract x) := by
  let M := cfFullMatrix (⌊x⌋ : ℝ) (fun i ↦ (Dynamics.cfPartQuotNat x i : ℝ)) n
  have hdet : M.det ≠ 0 := by
    rw [det_cfFullMatrix]; exact pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
  have hM : M = (cfFullMatrix ⌊x⌋ (fun i ↦ (Dynamics.cfPartQuotNat x i : ℤ)) n).map
      (Int.cast : ℤ → ℝ) := by
    have hmap : (Matrix.of fun i j : Fin 2 ↦ match i, j with
          | 0, 0 => (1 : ℝ) | 0, 1 => (⌊x⌋ : ℝ) | 1, 0 => 0 | 1, 1 => 1) =
        (Matrix.of fun i j : Fin 2 ↦ match i, j with
          | 0, 0 => (1 : ℤ) | 0, 1 => ⌊x⌋ | 1, 0 => 0 | 1, 1 => 1).map (Int.castRingHom ℝ) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp
    have hblock : cfBlockMatrix (fun i ↦ (Dynamics.cfPartQuotNat x i : ℝ)) 1 n =
        (cfBlockMatrix (fun i ↦ (Dynamics.cfPartQuotNat x i : ℤ)) 1 n).map
          (Int.castRingHom ℝ) := by
      simpa using (map_cfBlockMatrix (Int.castRingHom ℝ)
        (fun i ↦ (Dynamics.cfPartQuotNat x i : ℤ)) 1 n).symm
    dsimp only [M]; rw [cfFullMatrix_def, cfFullMatrix_def, hmap, hblock, ← Matrix.map_mul]; rfl
  have hden : M 1 0 * gaussMap^[n] (Int.fract x) + M 1 1 ≠ 0 := by
    have hZdet : (cfFullMatrix ⌊x⌋ (fun i ↦ (Dynamics.cfPartQuotNat x i : ℤ)) n).det ≠ 0 := by
      rw [det_cfFullMatrix]; exact pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
    have hit : Irrational (gaussMap^[n] (Int.fract x)) := by
      rw [← Dynamics.fract_cfIter x n, Int.fract]
      exact (Dynamics.irrational_cfIter hx n).sub_intCast _
    rw [hM]; exact mobius_int_denom_ne_zero_of_irrational hZdet hit
  have hfg := mobius_cfFullMatrix_gaussMap hx n
  change mobius M⁻¹ x = gaussMap^[n] (Int.fract x)
  conv_lhs => arg 2; rw [← hfg]
  exact mobius_inv_mobius hdet hden

end PluckerAndBridges

/-! ### 4. Seidel Contraction and Integer-Normalized Equivalent GCF -/

section ContractionDef

/-- Span denominator `q_{[n_{k-1} + 2, n_k]}(a)` (`q_{[1, n 0]}(a)` at `k = 0`). -/
def contractionSpanDen (a : ℕ → ℕ) (n : ℕ → ℕ) : ℕ → ℕ
  | 0 => cfBlockDen a 1 (n 0)
  | k + 1 => cfBlockDen a (n k + 2) (n (k + 1))
theorem contractionSpanDen_def (a : ℕ → ℕ) (n : ℕ → ℕ) (k : ℕ) :
    contractionSpanDen a n k = match k with
      | 0 => cfBlockDen a 1 (n 0)
      | k' + 1 => cfBlockDen a (n k' + 2) (n (k' + 1)) := by cases k <;> rfl
@[simp, grind =] theorem contractionSpanDen_zero (a : ℕ → ℕ) (n : ℕ → ℕ) :
    contractionSpanDen a n 0 = cfBlockDen a 1 (n 0) := rfl
@[simp, grind =] theorem contractionSpanDen_succ (a : ℕ → ℕ) (n : ℕ → ℕ) (k : ℕ) :
    contractionSpanDen a n (k + 1) = cfBlockDen a (n k + 2) (n (k + 1)) := rfl
theorem one_le_contractionSpanDen {a : ℕ → ℕ} {n : ℕ → ℕ} {k : ℕ}
    (ha : ∀ j, 1 ≤ j → j ≤ n k → 1 ≤ a j) : 1 ≤ contractionSpanDen a n k := by
  cases k with
  | zero => exact one_le_cfBlockDen fun j h1 h2 ↦ ha j h1 h2
  | succ m => exact one_le_cfBlockDen fun j h1 h2 ↦ ha j (by omega) h2
theorem contractionSpanDen_pos {a : ℕ → ℕ} {n : ℕ → ℕ} {k : ℕ}
    (ha : ∀ j, 1 ≤ j → j ≤ n k → 1 ≤ a j) : 0 < contractionSpanDen a n k :=
  one_le_contractionSpanDen ha

/-- Partial numerator `α_k` of Seidel's contraction along `n : ℕ → ℕ` over a field `K`. -/
def contractionPartNum (K : Type*) [Field K] (a : ℕ → ℕ) (n : ℕ → ℕ) : ℕ → K
  | 0 => (-1 : K) ^ n 0 / (contractionSpanDen a n 0 : K)
  | k + 1 => (-1 : K) ^ (n (k + 1) - n k + 1) * (contractionSpanDen a n k : K) /
      (contractionSpanDen a n (k + 1) : K)
theorem contractionPartNum_def (K : Type*) [Field K] (a : ℕ → ℕ) (n : ℕ → ℕ) (k : ℕ) :
    contractionPartNum K a n k = match k with
      | 0 => (-1 : K) ^ n 0 / (contractionSpanDen a n 0 : K)
      | k' + 1 => (-1 : K) ^ (n (k' + 1) - n k' + 1) * (contractionSpanDen a n k' : K) /
          (contractionSpanDen a n (k' + 1) : K) := by cases k <;> rfl
@[simp, grind =] theorem contractionPartNum_zero (K : Type*) [Field K] (a : ℕ → ℕ) (n : ℕ → ℕ) :
    contractionPartNum K a n 0 = (-1 : K) ^ n 0 / (contractionSpanDen a n 0 : K) := rfl
@[simp, grind =] theorem contractionPartNum_succ (K : Type*) [Field K] (a : ℕ → ℕ) (n : ℕ → ℕ)
    (k : ℕ) :
    contractionPartNum K a n (k + 1) = (-1 : K) ^ (n (k + 1) - n k + 1) *
      (contractionSpanDen a n k : K) / (contractionSpanDen a n (k + 1) : K) := rfl

/-- Partial denominator `β_k` of Seidel's contraction of `[a₀; a 1, a 2, …]` along `n`, with
`β_0 = p_{n_0}(a₀, a) / q_{n_0}(a)` using the full integer-headed numerator `cfNumSeqInt`. -/
def contractionPartDen (K : Type*) [Field K] (a₀ : ℤ) (a : ℕ → ℕ) (n : ℕ → ℕ) : ℕ → K
  | 0 => (cfNumSeqInt a₀ a (n 0) : K) / (contractionSpanDen a n 0 : K)
  | 1 => (cfBlockDen a 1 (n 1) : K) / (contractionSpanDen a n 1 : K)
  | k + 2 => (cfBlockDen a (n k + 2) (n (k + 2)) : K) / (contractionSpanDen a n (k + 2) : K)
theorem contractionPartDen_def (K : Type*) [Field K] (a₀ : ℤ) (a : ℕ → ℕ) (n : ℕ → ℕ) (k : ℕ) :
    contractionPartDen K a₀ a n k = match k with
      | 0 => (cfNumSeqInt a₀ a (n 0) : K) / (contractionSpanDen a n 0 : K)
      | 1 => (cfBlockDen a 1 (n 1) : K) / (contractionSpanDen a n 1 : K)
      | k' + 2 =>
        (cfBlockDen a (n k' + 2) (n (k' + 2)) : K) / (contractionSpanDen a n (k' + 2) : K) := by
  rcases k with _ | _ | _ <;> rfl
@[simp, grind =] theorem contractionPartDen_zero (K : Type*) [Field K] (a₀ : ℤ) (a : ℕ → ℕ)
    (n : ℕ → ℕ) :
    contractionPartDen K a₀ a n 0 =
      (cfNumSeqInt a₀ a (n 0) : K) / (contractionSpanDen a n 0 : K) := rfl
@[simp, grind =] theorem contractionPartDen_one (K : Type*) [Field K] (a₀ : ℤ) (a : ℕ → ℕ)
    (n : ℕ → ℕ) :
    contractionPartDen K a₀ a n 1 =
      (cfBlockDen a 1 (n 1) : K) / (contractionSpanDen a n 1 : K) := rfl
@[simp, grind =] theorem contractionPartDen_add_two (K : Type*) [Field K] (a₀ : ℤ) (a : ℕ → ℕ)
    (n : ℕ → ℕ) (k : ℕ) : contractionPartDen K a₀ a n (k + 2) =
      (cfBlockDen a (n k + 2) (n (k + 2)) : K) / (contractionSpanDen a n (k + 2) : K) := rfl

/-- **Seidel's contraction** `[β_0; α_0 / β_1, α_1 / β_2, …]` of `[a₀; a 1, a 2, …]` along `n`. -/
def contraction (K : Type*) [Field K] (a₀ : ℤ) (a : ℕ → ℕ) (n : ℕ → ℕ) : GenContFract K :=
  ⟨contractionPartDen K a₀ a n 0,
    Stream'.Seq.ofStream fun k ↦ ⟨contractionPartNum K a n k, contractionPartDen K a₀ a n (k + 1)⟩⟩
theorem contraction_def (K : Type*) [Field K] (a₀ : ℤ) (a : ℕ → ℕ) (n : ℕ → ℕ) :
    contraction K a₀ a n = ⟨contractionPartDen K a₀ a n 0,
      Stream'.Seq.ofStream fun k ↦
        ⟨contractionPartNum K a n k, contractionPartDen K a₀ a n (k + 1)⟩⟩ := rfl
@[simp, grind =] theorem contraction_h (K : Type*) [Field K] (a₀ : ℤ) (a : ℕ → ℕ) (n : ℕ → ℕ) :
    (contraction K a₀ a n).h = contractionPartDen K a₀ a n 0 := rfl
@[simp] theorem not_terminatedAt_contraction (K : Type*) [Field K] (a₀ : ℤ) (a : ℕ → ℕ)
    (n : ℕ → ℕ) (k : ℕ) : ¬(contraction K a₀ a n).TerminatedAt k := fun h ↦ by
  change (Stream'.Seq.ofStream _).get? k = none at h; cases h
@[simp] theorem not_terminates_contraction (K : Type*) [Field K] (a₀ : ℤ) (a : ℕ → ℕ)
    (n : ℕ → ℕ) : ¬(contraction K a₀ a n).Terminates := fun ⟨k, hk⟩ ↦
  not_terminatedAt_contraction K a₀ a n k hk
@[simp, grind =] theorem contraction_s_get? (K : Type*) [Field K] (a₀ : ℤ) (a : ℕ → ℕ)
    (n : ℕ → ℕ) (k : ℕ) : (contraction K a₀ a n).s.get? k =
      some ⟨contractionPartNum K a n k, contractionPartDen K a₀ a n (k + 1)⟩ := rfl
@[simp, grind =] theorem contraction_partNums_get? (K : Type*) [Field K] (a₀ : ℤ) (a : ℕ → ℕ)
    (n : ℕ → ℕ) (k : ℕ) :
    (contraction K a₀ a n).partNums.get? k = some (contractionPartNum K a n k) := by
  simp [partNums, Stream'.Seq.map_get?]
@[simp, grind =] theorem contraction_partDens_get? (K : Type*) [Field K] (a₀ : ℤ) (a : ℕ → ℕ)
    (n : ℕ → ℕ) (k : ℕ) :
    (contraction K a₀ a n).partDens.get? k = some (contractionPartDen K a₀ a n (k + 1)) := by
  simp [partDens, Stream'.Seq.map_get?]
@[simp] theorem contractionPartNum_ratCast {K : Type*} [Field K] [CharZero K] (a : ℕ → ℕ)
    (n : ℕ → ℕ) (k : ℕ) :
    ((contractionPartNum ℚ a n k : ℚ) : K) = contractionPartNum K a n k := by
  cases k <;> simp [contractionPartNum_zero, contractionPartNum_succ]
@[simp] theorem contractionPartDen_ratCast {K : Type*} [Field K] [CharZero K] (a₀ : ℤ) (a : ℕ → ℕ)
    (n : ℕ → ℕ) (k : ℕ) :
    ((contractionPartDen ℚ a₀ a n k : ℚ) : K) = contractionPartDen K a₀ a n k := by
  rcases k with _ | _ | k <;> simp

section Ordered
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Every partial numerator `α_k` of `contraction` is nonzero when `1 ≤ a j` for `1 ≤ j`. -/
theorem contractionPartNum_ne_zero {a : ℕ → ℕ} {n : ℕ → ℕ} (k : ℕ)
    (ha : ∀ j, 1 ≤ j → 1 ≤ a j) : contractionPartNum K a n k ≠ 0 := by
  cases k with
  | zero =>
    have h0 : (0 : K) < contractionSpanDen a n 0 :=
      Nat.cast_pos.mpr (contractionSpanDen_pos fun j h _ ↦ ha j h)
    rw [contractionPartNum_zero]; exact div_ne_zero (pow_ne_zero _ (by norm_num)) h0.ne'
  | succ m =>
    have hk : (0 : K) < contractionSpanDen a n (m + 1) :=
      Nat.cast_pos.mpr (contractionSpanDen_pos fun j h _ ↦ ha j h)
    have hm : (0 : K) < contractionSpanDen a n m :=
      Nat.cast_pos.mpr (contractionSpanDen_pos fun j h _ ↦ ha j h)
    rw [contractionPartNum_succ]
    exact div_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) hm.ne') hk.ne'

/-- Every positive-index partial denominator `β_{k + 1}` of `contraction` is strictly positive. -/
theorem contractionPartDen_pos_succ (a₀ : ℤ) {a : ℕ → ℕ} {n : ℕ → ℕ} (k : ℕ)
    (ha : ∀ j, 1 ≤ j → j ≤ n (k + 1) → 1 ≤ a j) :
    0 < contractionPartDen K a₀ a n (k + 1) := by
  cases k with
  | zero =>
    exact div_pos (Nat.cast_pos.mpr (cfBlockDen_pos fun j h1 h2 ↦ ha j h1 h2))
      (Nat.cast_pos.mpr (contractionSpanDen_pos ha))
  | succ m =>
    exact div_pos (Nat.cast_pos.mpr (cfBlockDen_pos fun j _ h2 ↦ ha j (by omega) h2))
      (Nat.cast_pos.mpr (contractionSpanDen_pos ha))

theorem contractionPartDen_ne_zero_succ (a₀ : ℤ) {a : ℕ → ℕ} {n : ℕ → ℕ} (k : ℕ)
    (ha : ∀ j, 1 ≤ j → j ≤ n (k + 1) → 1 ≤ a j) :
    contractionPartDen K a₀ a n (k + 1) ≠ 0 := (contractionPartDen_pos_succ a₀ k ha).ne'

end Ordered

@[simp] theorem contractionPartNum_id (K : Type*) [Field K] (a : ℕ → ℕ) (k : ℕ) :
    contractionPartNum K a id k = 1 := by
  cases k with
  | zero => simp [contractionPartNum_zero]
  | succ m =>
    rw [contractionPartNum_succ, contractionSpanDen_succ]
    rcases m with _ | m'
    · simp
    · simp only [id_eq, show m' + 1 + 1 - (m' + 1) + 1 = 2 by omega, contractionSpanDen_succ]
      rw [cfBlockDen_eq_one_of_lt a (by omega : m' + 1 < m' + 2),
        cfBlockDen_eq_one_of_lt a (by omega : m' + 1 + 1 < m' + 3)]; norm_num

theorem contractionPartDen_id_zero (K : Type*) [Field K] (a₀ : ℤ) (a : ℕ → ℕ) :
    contractionPartDen K a₀ a id 0 = (a₀ : K) := by simp [contractionPartDen_zero]

@[simp] theorem contractionPartDen_id_succ (K : Type*) [Field K] (a₀ : ℤ) (a : ℕ → ℕ) (k : ℕ) :
    contractionPartDen K a₀ a id (k + 1) = (a (k + 1) : K) := by
  cases k with
  | zero =>
    rw [contractionPartDen_one, contractionSpanDen_succ]; simp [id_eq]
  | succ m =>
    rw [contractionPartDen_add_two, contractionSpanDen_succ]
    simp only [id_eq]
    rw [cfBlockDen_self, cfBlockDen_eq_one_of_lt a (by omega : m + 2 < m + 3)]
    simp

/-- Contracting along `id` recovers the original simple continued fraction `[a₀; a 1, a 2, …]`. -/
theorem contraction_id (K : Type*) [Field K] (a₀ : ℤ) (a : ℕ → ℕ) :
    contraction K a₀ a id = ⟨(a₀ : K), Stream'.Seq.ofStream fun k ↦ ⟨1, (a (k + 1) : K)⟩⟩ := by
  refine GenContFract.ext (by simp) (Subtype.ext (funext fun k ↦ ?_))
  change (contraction K a₀ a id).s.get? k = some (⟨1, (a (k + 1) : K)⟩ : Pair K)
  rw [contraction_s_get?, contractionPartNum_id, contractionPartDen_id_succ]

/-- Scaling sequence clearing denominators of `(α_k, β_{k + 1})` in `contraction`. -/
def intContractionScale (K : Type*) [Field K] (a : ℕ → ℕ) (n : ℕ → ℕ) : ℕ → K
  | 0 => (contractionSpanDen a n 0 : K) * (contractionSpanDen a n 1 : K)
  | k + 1 => (contractionSpanDen a n (k + 2) : K)

theorem intContractionScale_def (K : Type*) [Field K] (a : ℕ → ℕ) (n : ℕ → ℕ) (k : ℕ) :
    intContractionScale K a n k = match k with
      | 0 => (contractionSpanDen a n 0 : K) * (contractionSpanDen a n 1 : K)
      | k' + 1 => (contractionSpanDen a n (k' + 2) : K) := by cases k <;> rfl
@[simp, grind =] theorem intContractionScale_zero (K : Type*) [Field K] (a : ℕ → ℕ) (n : ℕ → ℕ) :
    intContractionScale K a n 0 =
      (contractionSpanDen a n 0 : K) * (contractionSpanDen a n 1 : K) := rfl
@[simp, grind =] theorem intContractionScale_succ (K : Type*) [Field K] (a : ℕ → ℕ) (n : ℕ → ℕ)
    (k : ℕ) : intContractionScale K a n (k + 1) = (contractionSpanDen a n (k + 2) : K) := rfl

theorem intContractionScale_ne_zero {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {a : ℕ → ℕ} (ha : ∀ j, 1 ≤ j → 1 ≤ a j) (n : ℕ → ℕ) (k : ℕ) :
    intContractionScale K a n k ≠ 0 := by
  cases k with
  | zero =>
    exact mul_ne_zero (Nat.cast_pos.mpr (contractionSpanDen_pos fun j hj _ ↦ ha j hj)).ne'
      (Nat.cast_pos.mpr (contractionSpanDen_pos fun j hj _ ↦ ha j hj)).ne'
  | succ m => exact (Nat.cast_pos.mpr (contractionSpanDen_pos fun j hj _ ↦ ha j hj)).ne'

/-- Integer-entry equivalence normalization of `contraction K a₀ a n`. -/
def intContraction (K : Type*) [Field K] (a₀ : ℤ) (a : ℕ → ℕ) (n : ℕ → ℕ) : GenContFract K :=
  (contraction K a₀ a n).equivTransform (intContractionScale K a n)

theorem intContraction_def (K : Type*) [Field K] (a₀ : ℤ) (a : ℕ → ℕ) (n : ℕ → ℕ) :
    intContraction K a₀ a n =
      (contraction K a₀ a n).equivTransform (intContractionScale K a n) := rfl
@[simp, grind =] theorem intContraction_h (K : Type*) [Field K] (a₀ : ℤ) (a : ℕ → ℕ) (n : ℕ → ℕ) :
    (intContraction K a₀ a n).h = contractionPartDen K a₀ a n 0 := by simp [intContraction_def]

/-- Index-`0` partial numerator of `intContraction` is an integer. -/
theorem partNum_intContraction_zero {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (a₀ : ℤ) {a : ℕ → ℕ} {n : ℕ → ℕ} (ha : ∀ j, 1 ≤ j → j ≤ n 0 → 1 ≤ a j) :
    (intContraction K a₀ a n).partNums.get? 0 =
      some (((-1 : ℤ) ^ n 0 * (contractionSpanDen a n 1 : ℤ) : ℤ) : K) := by
  have h0 : (contractionSpanDen a n 0 : K) ≠ 0 := (Nat.cast_pos.mpr (contractionSpanDen_pos ha)).ne'
  rw [intContraction_def, partNum_equivTransform_zero, contraction_partNums_get?, Option.map_some]
  congr 1; rw [intContractionScale_zero, contractionPartNum_zero]; field_simp [h0]; push_cast; ring
/-- Index-`1` partial numerator of `intContraction` is an integer. -/
theorem partNum_intContraction_one {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (a₀ : ℤ) {a : ℕ → ℕ} {n : ℕ → ℕ} (ha : ∀ j, 1 ≤ j → j ≤ n 1 → 1 ≤ a j) :
    (intContraction K a₀ a n).partNums.get? 1 =
      some (((-1 : ℤ) ^ (n 1 - n 0 + 1) * (contractionSpanDen a n 0 : ℤ) ^ 2 *
        (contractionSpanDen a n 2 : ℤ) : ℤ) : K) := by
  have h1 : (contractionSpanDen a n 1 : K) ≠ 0 := (Nat.cast_pos.mpr (contractionSpanDen_pos ha)).ne'
  rw [intContraction_def, partNum_equivTransform_succ, contraction_partNums_get?, Option.map_some]
  congr 1; rw [intContractionScale_succ, intContractionScale_zero, contractionPartNum_succ]
  field_simp [h1]; push_cast; ring
/-- Index-`(k + 2)` partial numerator of `intContraction` is an integer. -/
theorem partNum_intContraction_add_two {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (a₀ : ℤ) {a : ℕ → ℕ} {n : ℕ → ℕ} (k : ℕ)
    (ha : ∀ j, 1 ≤ j → j ≤ n (k + 2) → 1 ≤ a j) :
    (intContraction K a₀ a n).partNums.get? (k + 2) =
      some (((-1 : ℤ) ^ (n (k + 2) - n (k + 1) + 1) * (contractionSpanDen a n (k + 1) : ℤ) *
        (contractionSpanDen a n (k + 3) : ℤ) : ℤ) : K) := by
  have hk2 : (contractionSpanDen a n (k + 2) : K) ≠ 0 :=
    (Nat.cast_pos.mpr (contractionSpanDen_pos ha)).ne'
  rw [intContraction_def, partNum_equivTransform_succ, contraction_partNums_get?, Option.map_some]
  congr 1; rw [intContractionScale_succ, intContractionScale_succ, contractionPartNum_succ]
  field_simp [hk2]; push_cast; ring
/-- Index-`0` partial denominator of `intContraction` is a positive integer. -/
theorem partDen_intContraction_zero {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (a₀ : ℤ) {a : ℕ → ℕ} {n : ℕ → ℕ} (ha : ∀ j, 1 ≤ j → j ≤ n 1 → 1 ≤ a j) :
    (intContraction K a₀ a n).partDens.get? 0 =
      some ((contractionSpanDen a n 0 * cfBlockDen a 1 (n 1) : ℕ) : K) := by
  have h1 : (contractionSpanDen a n 1 : K) ≠ 0 := (Nat.cast_pos.mpr (contractionSpanDen_pos ha)).ne'
  rw [intContraction_def, partDen_equivTransform_zero, contraction_partDens_get?, Option.map_some]
  congr 1; rw [intContractionScale_zero, contractionPartDen_one]; field_simp [h1]; push_cast; ring
/-- Index-`(k + 1)` partial denominator of `intContraction` is a positive integer. -/
theorem partDen_intContraction_succ {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (a₀ : ℤ) {a : ℕ → ℕ} {n : ℕ → ℕ} (k : ℕ)
    (ha : ∀ j, 1 ≤ j → j ≤ n (k + 2) → 1 ≤ a j) :
    (intContraction K a₀ a n).partDens.get? (k + 1) =
      some (cfBlockDen a (n k + 2) (n (k + 2)) : K) := by
  have hk2 : (contractionSpanDen a n (k + 2) : K) ≠ 0 :=
    (Nat.cast_pos.mpr (contractionSpanDen_pos ha)).ne'
  rw [intContraction_def, partDen_equivTransform_succ, contraction_partDens_get?, Option.map_some]
  congr 1; rw [intContractionScale_succ, contractionPartDen_add_two]; field_simp [hk2]
/-- The integer-normalized contraction `intContraction` has the same `convs` as `contraction`. -/
theorem convs_intContraction {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (a₀ : ℤ) {a : ℕ → ℕ} (ha : ∀ j, 1 ≤ j → 1 ≤ a j) (n : ℕ → ℕ) :
    (intContraction K a₀ a n).convs = (contraction K a₀ a n).convs :=
  convs_equivTransform_eq (intContractionScale_ne_zero ha n)
/-- The integer-normalized contraction `intContraction` has the same `convs'` as `contraction`. -/
theorem convs'_intContraction {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (a₀ : ℤ) {a : ℕ → ℕ} (ha : ∀ j, 1 ≤ j → 1 ≤ a j) (n : ℕ → ℕ) :
    (intContraction K a₀ a n).convs' = (contraction K a₀ a n).convs' :=
  convs'_equivTransform_eq (intContractionScale_ne_zero ha n)

end ContractionDef

/-! ### 5. Seidel's Contraction Theorem and Convergence -/

section SeidelTheorem

private lemma drop_contraction_s {K : Type*} [Field K] (a₀ : ℤ) (a : ℕ → ℕ) (n : ℕ → ℕ) (j : ℕ) :
    (contraction K a₀ a n).s.drop j =
      Stream'.Seq.ofStream fun i ↦
        ⟨contractionPartNum K a n (j + i), contractionPartDen K a₀ a n (j + i + 1)⟩ := by
  refine Subtype.ext (funext fun m ↦ ?_)
  change ((contraction K a₀ a n).s.drop j).get? m =
    some ⟨contractionPartNum K a n (j + m), contractionPartDen K a₀ a n (j + m + 1)⟩
  rw [Stream'.Seq.drop_get?, contraction_s_get?, add_assoc]

section OrderedField
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

private lemma nums_dens_contraction_aux (a₀ : ℤ) {a : ℕ → ℕ} {n : ℕ → ℕ}
    (hn : StrictMono n) {k : ℕ} (ha : ∀ j, 1 ≤ j → j ≤ n k → 1 ≤ a j) :
    (contraction K a₀ a n).nums k =
        (cfNumSeqInt a₀ a (n k) : K) / (contractionSpanDen a n k : K) ∧
      (contraction K a₀ a n).dens k =
        (cfDenSeq a (n k) : K) / (contractionSpanDen a n k : K) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    have hspan : ∀ m ≤ k, (contractionSpanDen a n m : K) ≠ 0 := fun m hm ↦
      (Nat.cast_pos.mpr (contractionSpanDen_pos fun j h1 h2 ↦
        ha j h1 (h2.trans (hn.monotone hm)))).ne'
    rcases k with _ | _ | m
    · refine ⟨by simp, ?_⟩
      have hq0 : (cfDenSeq a (n 0) : K) ≠ 0 := by simpa using hspan 0 le_rfl
      rw [zeroth_den_eq_one, contractionSpanDen_zero, cfBlockDen_one_eq_cfDenSeq]
      exact (div_self hq0).symm
    · have hid := cfDenSeq_mul_cfNumSeqInt_sub_eq_cfBlockDen a₀ a (hn zero_lt_one)
      have hidK : (cfDenSeq a (n 0) : K) * (cfNumSeqInt a₀ a (n 1) : K) =
          (cfDenSeq a (n 1) : K) * (cfNumSeqInt a₀ a (n 0) : K) +
            (-1 : K) ^ n 0 * (contractionSpanDen a n 1 : K) := by
        simpa [contractionSpanDen_succ] using congrArg (Int.cast : ℤ → K) hid
      have hs0 := hspan 0 (by omega)
      have hs1 := hspan 1 le_rfl
      refine ⟨?_, ?_⟩
      · rw [first_num_eq (contraction_s_get? K a₀ a n 0), contraction_h, contractionPartDen_one,
          contractionPartDen_zero, contractionPartNum_zero, cfBlockDen_one_eq_cfDenSeq]
        have hq0' : (cfDenSeq a (n 0) : K) = contractionSpanDen a n 0 := by simp
        rw [hq0'] at hidK
        field_simp [hs0, hs1]; linear_combination -hidK
      · rw [first_den_eq (contraction_s_get? K a₀ a n 0), contractionPartDen_one,
          cfBlockDen_one_eq_cfDenSeq]
    · obtain ⟨ihA0, ihB0⟩ := ih m (by omega) fun j h1 h2 ↦
        ha j h1 (h2.trans (hn.monotone (by omega : m ≤ m + 2)))
      obtain ⟨ihA1, ihB1⟩ := ih (m + 1) (by omega) fun j h1 h2 ↦
        ha j h1 (h2.trans (hn.monotone (by omega : m + 1 ≤ m + 2)))
      have hnum_rec := nums_recurrence (contraction_s_get? K a₀ a n (m + 1)) ihA0 ihA1
      have hden_rec := dens_recurrence (contraction_s_get? K a₀ a n (m + 1)) ihB0 ihB1
      dsimp only at hnum_rec hden_rec
      rw [contractionPartDen_add_two, contractionPartNum_succ] at hnum_rec hden_rec
      have hrst1 : n m < n (m + 1) := hn (Nat.lt_succ_self m)
      have hrst2 : n (m + 1) < n (m + 2) := hn (Nat.lt_succ_self (m + 1))
      have hidA := congrArg (Int.cast : ℤ → K) (cfNumSeqInt_contraction_identity a₀ a hrst1 hrst2)
      have hidB := congrArg (Int.cast : ℤ → K) (cfDenSeq_contraction_identity a hrst1 hrst2)
      simp only [Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
        Int.cast_natCast, ← contractionSpanDen_succ, pow_succ] at hidA hidB
      have hm0 := hspan m (by omega)
      have hm1 := hspan (m + 1) (by omega)
      have hm2 := hspan (m + 2) le_rfl
      refine ⟨?_, ?_⟩
      · rw [hnum_rec]; field_simp [hm0, hm1, hm2]; linear_combination -hidA
      · rw [hden_rec]; field_simp [hm0, hm1, hm2]; linear_combination -hidB

/-- **Seidel's numerator formula**. -/
theorem nums_contraction (a₀ : ℤ) {a : ℕ → ℕ} {n : ℕ → ℕ} (hn : StrictMono n) {k : ℕ}
    (ha : ∀ j, 1 ≤ j → j ≤ n k → 1 ≤ a j) :
    (contraction K a₀ a n).nums k =
      (cfNumSeqInt a₀ a (n k) : K) / (contractionSpanDen a n k : K) :=
  (nums_dens_contraction_aux a₀ hn ha).1

/-- **Seidel's denominator formula**. -/
theorem dens_contraction (a₀ : ℤ) {a : ℕ → ℕ} {n : ℕ → ℕ} (hn : StrictMono n) {k : ℕ}
    (ha : ∀ j, 1 ≤ j → j ≤ n k → 1 ≤ a j) :
    (contraction K a₀ a n).dens k =
      (cfDenSeq a (n k) : K) / (contractionSpanDen a n k : K) :=
  (nums_dens_contraction_aux a₀ hn ha).2

/-- Every denominator continuant of `contraction` is strictly positive. -/
theorem dens_contraction_pos (a₀ : ℤ) {a : ℕ → ℕ} {n : ℕ → ℕ} (hn : StrictMono n) {k : ℕ}
    (ha : ∀ j, 1 ≤ j → j ≤ n k → 1 ≤ a j) : 0 < (contraction K a₀ a n).dens k := by
  rw [dens_contraction a₀ hn ha]
  exact div_pos (Nat.cast_pos.mpr (cfDenSeq_pos ha)) (Nat.cast_pos.mpr (contractionSpanDen_pos ha))

/-- **Seidel's theorem (recursive convergents)**:
`(contraction K a₀ a n).convs k = p_{n k}(a₀, a) / q_{n k}(a)`. -/
theorem convs_contraction (a₀ : ℤ) {a : ℕ → ℕ} {n : ℕ → ℕ} (hn : StrictMono n) {k : ℕ}
    (ha : ∀ j, 1 ≤ j → j ≤ n k → 1 ≤ a j) :
    (contraction K a₀ a n).convs k = (cfNumSeqInt a₀ a (n k) : K) / (cfDenSeq a (n k) : K) := by
  have hspan : (contractionSpanDen a n k : K) ≠ 0 :=
    (Nat.cast_pos.mpr (contractionSpanDen_pos ha)).ne'
  rw [conv_eq_num_div_den, nums_contraction a₀ hn ha, dens_contraction a₀ hn ha,
    div_div_div_cancel_right₀ hspan]

private lemma plucker_step_contraction (a : ℕ → ℕ) {n : ℕ → ℕ} (hn : StrictMono n) {k m : ℕ}
    (hmk : m + 1 < k) (ha : ∀ j, 1 ≤ j → j ≤ n k → 1 ≤ a j) :
    let d : ℕ := match m with | 0 => 1 | m' + 1 => n m' + 2
    (cfBlockDen a d (n (m + 1)) : K) / (contractionSpanDen a n (m + 1) : K) +
        ((-1 : K) ^ (n (m + 1) - n m + 1) * (contractionSpanDen a n m : K) /
          (contractionSpanDen a n (m + 1) : K)) /
          ((cfBlockDen a (n m + 2) (n k) : K) / (cfBlockDen a (n (m + 1) + 2) (n k) : K)) =
      (cfBlockDen a d (n k) : K) / (cfBlockDen a (n m + 2) (n k) : K) := by
  intro d
  have h1 : (0 : K) < cfBlockDen a (n m + 2) (n k) :=
    Nat.cast_pos.mpr (cfBlockDen_pos fun i _ h2 ↦ ha i (by omega) h2)
  have h2 : (0 : K) < cfBlockDen a (n (m + 1) + 2) (n k) :=
    Nat.cast_pos.mpr (cfBlockDen_pos fun i _ h2 ↦ ha i (by omega) h2)
  have h3 : (0 : K) < contractionSpanDen a n (m + 1) :=
    Nat.cast_pos.mpr (contractionSpanDen_pos fun i h1 h2 ↦
      ha i h1 (h2.trans (hn.monotone (by omega : m + 1 ≤ k))))
  have hdm : d ≤ n m + 1 := by
    cases m with
    | zero => exact Nat.le_add_left 1 (n 0)
    | succ m' =>
      have := hn (Nat.lt_succ_self m'); simp only [Nat.succ_eq_add_one] at this; dsimp [d]; omega
  have hpl := congrArg (Int.cast : ℤ → K)
    (cfBlockDen_contraction_identity a hdm (hn (Nat.lt_succ_self m)) (hn hmk))
  simp only [Nat.succ_eq_add_one, Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_neg,
    Int.cast_one, Int.cast_natCast] at hpl
  have hspan_d : (contractionSpanDen a n m : K) = (cfBlockDen a d (n m) : K) := by
    cases m <;> simp [d]
  rw [hspan_d]; field_simp [h1.ne', h2.ne', h3.ne']
  rw [← contractionSpanDen_succ, pow_succ] at hpl; linear_combination -hpl

private lemma convs'Aux_tail_contraction (a₀ : ℤ) {a : ℕ → ℕ} {n : ℕ → ℕ}
    (hn : StrictMono n) {k : ℕ} (ha : ∀ j, 1 ≤ j → j ≤ n k → 1 ≤ a j) :
    ∀ r j : ℕ, 1 ≤ j → j + r = k →
      let num : K := match j with
        | 0 => 0 | 1 => (cfBlockDen a 1 (n k) : K) | m + 2 => (cfBlockDen a (n m + 2) (n k) : K)
      contractionPartDen K a₀ a n j + convs'Aux ((contraction K a₀ a n).s.drop j) r =
        num / (cfBlockDen a (n (j - 1) + 2) (n k) : K) := by
  intro r; induction r with
  | zero =>
    intro j hj hjk; subst hjk
    rcases j with _ | _ | m <;> [omega; simp [convs'Aux]; simp [convs'Aux]]
  | succ r ih =>
    intro j hj hjk
    have hdrop_head : ((contraction K a₀ a n).s.drop j).head =
        some ⟨contractionPartNum K a n j, contractionPartDen K a₀ a n (j + 1)⟩ := by
      rw [Stream'.Seq.head_dropn, contraction_s_get?]
    have hdrop_tail : ((contraction K a₀ a n).s.drop j).tail =
        (contraction K a₀ a n).s.drop (j + 1) := by
      rw [drop_contraction_s, drop_contraction_s]
      refine Subtype.ext (funext fun m ↦ ?_)
      change ((Stream'.Seq.ofStream fun i ↦ (⟨contractionPartNum K a n (j + i),
          contractionPartDen K a₀ a n (j + i + 1)⟩ : Pair K)).tail).get? m =
        some ⟨contractionPartNum K a n (j + 1 + m), contractionPartDen K a₀ a n (j + 1 + m + 1)⟩
      rw [Stream'.Seq.get?_tail]
      change some (⟨contractionPartNum K a n (j + (m + 1)),
          contractionPartDen K a₀ a n (j + (m + 1) + 1)⟩ : Pair K) = _
      rw [Nat.add_comm m 1, ← Nat.add_assoc j 1 m]
    rw [convs'Aux_succ_some hdrop_head, hdrop_tail]
    have ih_next := ih (j + 1) (by omega) (by omega)
    dsimp only at ih_next
    rcases j with _ | m
    · omega
    · rw [Nat.add_sub_cancel] at ih_next ⊢; rw [ih_next]
      have hstep := plucker_step_contraction (K := K) a hn (m := m) (by omega) ha
      cases m with
      | zero => simpa [contractionPartDen_one, contractionPartNum_succ] using hstep
      | succ m' => simpa [contractionPartDen_add_two, contractionPartNum_succ] using hstep

/-- **Seidel's theorem (direct evaluation)**. -/
theorem convs'_contraction (a₀ : ℤ) {a : ℕ → ℕ} {n : ℕ → ℕ} (hn : StrictMono n) {k : ℕ}
    (ha : ∀ j, 1 ≤ j → j ≤ n k → 1 ≤ a j) :
    (contraction K a₀ a n).convs' k = (cfNumSeqInt a₀ a (n k) : K) / (cfDenSeq a (n k) : K) := by
  cases k with
  | zero => simp [convs', convs'Aux]
  | succ m =>
    have htail := convs'Aux_tail_contraction (K := K) a₀ hn ha m 1 le_rfl (by omega)
    dsimp only at htail; simp only [Nat.sub_self] at htail
    have hhead : (contraction K a₀ a n).s.head =
        some ⟨contractionPartNum K a n 0, contractionPartDen K a₀ a n 1⟩ := by
      change (contraction K a₀ a n).s.get? 0 = _; exact contraction_s_get? K a₀ a n 0
    have htail_eq : (contraction K a₀ a n).s.tail = (contraction K a₀ a n).s.drop 1 := by
      rw [drop_contraction_s]; refine Subtype.ext (funext fun j ↦ ?_)
      change (contraction K a₀ a n).s.tail.get? j =
        some ⟨contractionPartNum K a n (1 + j), contractionPartDen K a₀ a n (1 + j + 1)⟩
      rw [Stream'.Seq.get?_tail, contraction_s_get?, add_comm j 1]
    rw [convs', convs'Aux_succ_some hhead, htail_eq, htail, contraction_h,
      contractionPartDen_zero, contractionPartNum_zero, contractionSpanDen_zero]
    have hq0 : (0 : K) < cfBlockDen a 1 (n 0) := Nat.cast_pos.mpr (cfBlockDen_pos fun j h1 h2 ↦
      ha j h1 (h2.trans (hn.monotone (Nat.zero_le (m + 1)))))
    have hqm1 : (0 : K) < cfBlockDen a 1 (n (m + 1)) :=
      Nat.cast_pos.mpr (cfBlockDen_pos fun j h1 h2 ↦ ha j h1 h2)
    have hspan : (0 : K) < cfBlockDen a (n 0 + 2) (n (m + 1)) :=
      Nat.cast_pos.mpr (cfBlockDen_pos fun j _ h2 ↦ ha j (by omega) h2)
    have hid := congrArg (Int.cast : ℤ → K)
      (cfDenSeq_mul_cfNumSeqInt_sub_eq_cfBlockDen a₀ a (hn (Nat.succ_pos m)))
    simp only [Nat.succ_eq_add_one, Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_neg,
      Int.cast_one, Int.cast_natCast] at hid
    have hq0' : (cfBlockDen a 1 (n 0) : K) = cfDenSeq a (n 0) := by simp
    have hqm1' : (cfBlockDen a 1 (n (m + 1)) : K) = cfDenSeq a (n (m + 1)) := by simp
    rw [hq0'] at hq0 ⊢; rw [hqm1'] at hqm1 ⊢
    field_simp [hq0.ne', hqm1.ne', hspan.ne']; linear_combination -hid

/-- Equivalence of recursive (`convs`) and direct (`convs'`) evaluation of `contraction`. -/
theorem convs_contraction_eq_convs' (a₀ : ℤ) {a : ℕ → ℕ} {n : ℕ → ℕ} (hn : StrictMono n) {k : ℕ}
    (ha : ∀ j, 1 ≤ j → j ≤ n k → 1 ≤ a j) :
    (contraction K a₀ a n).convs k = (contraction K a₀ a n).convs' k :=
  (convs_contraction a₀ hn ha).trans (convs'_contraction a₀ hn ha).symm

end OrderedField

section RealConvergence

theorem convs_contraction_eq_finEvalInt (a₀ : ℤ) {a : ℕ → ℕ} {n : ℕ → ℕ} (hn : StrictMono n)
    {k : ℕ} (ha : ∀ j, 1 ≤ j → j ≤ n k → 1 ≤ a j) :
    (contraction ℝ a₀ a n).convs k = finEvalInt a₀ a (n k) := by
  rw [convs_contraction a₀ hn ha, finEvalInt_eq_div a₀ ha]
theorem convs'_contraction_eq_finEvalInt (a₀ : ℤ) {a : ℕ → ℕ} {n : ℕ → ℕ} (hn : StrictMono n)
    {k : ℕ} (ha : ∀ j, 1 ≤ j → j ≤ n k → 1 ≤ a j) :
    (contraction ℝ a₀ a n).convs' k = finEvalInt a₀ a (n k) := by
  rw [convs'_contraction a₀ hn ha, finEvalInt_eq_div a₀ ha]
/-- **Seidel's convergence theorem (recursive convergents)**. -/
theorem tendsto_convs_contraction (a₀ : ℤ) {a : ℕ → ℕ} (ha : ∀ i, 1 ≤ i → 1 ≤ a i)
    {n : ℕ → ℕ} (hn : StrictMono n) :
    Tendsto (contraction ℝ a₀ a n).convs atTop (𝓝 (infEvalInt a₀ a)) := by
  rw [show (contraction ℝ a₀ a n).convs = fun k ↦ finEvalInt a₀ a (n k) from
    funext fun k ↦ convs_contraction_eq_finEvalInt a₀ hn fun j hj _ ↦ ha j hj]
  exact (tendsto_finEvalInt a₀ ha).comp hn.tendsto_atTop
/-- **Seidel's convergence theorem (direct evaluation)**. -/
theorem tendsto_convs'_contraction (a₀ : ℤ) {a : ℕ → ℕ} (ha : ∀ i, 1 ≤ i → 1 ≤ a i)
    {n : ℕ → ℕ} (hn : StrictMono n) :
    Tendsto (contraction ℝ a₀ a n).convs' atTop (𝓝 (infEvalInt a₀ a)) := by
  rw [show (contraction ℝ a₀ a n).convs' = fun k ↦ finEvalInt a₀ a (n k) from
    funext fun k ↦ convs'_contraction_eq_finEvalInt a₀ hn fun j hj _ ↦ ha j hj]
  exact (tendsto_finEvalInt a₀ ha).comp hn.tendsto_atTop

/-- Seidel's contraction of an arbitrary real number `x : ℝ` along `n : ℕ → ℕ`. -/
noncomputable def contractionReal (K : Type*) [Field K] (x : ℝ) (n : ℕ → ℕ) : GenContFract K :=
  contraction K ⌊x⌋ (Dynamics.cfPartQuotNat x) n
theorem contractionReal_def (K : Type*) [Field K] (x : ℝ) (n : ℕ → ℕ) :
    contractionReal K x n = contraction K ⌊x⌋ (Dynamics.cfPartQuotNat x) n := rfl

private lemma one_le_cfPartQuotNat_of_one_le {x : ℝ} (hx : Irrational x) {j : ℕ} (hj : 1 ≤ j) :
    1 ≤ Dynamics.cfPartQuotNat x j := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hj
  exact Dynamics.one_le_cfPartQuotNat_succ hx m

/-- Rational `convs` of `contractionReal ℚ x n` equals `x.convergent (n k)` for irrational `x`. -/
theorem convs_contractionReal_rat {x : ℝ} (hx : Irrational x) {n : ℕ → ℕ} (hn : StrictMono n)
    (k : ℕ) : (contractionReal ℚ x n).convs k = x.convergent (n k) := by
  rw [contractionReal_def,
    convs_contraction ⌊x⌋ hn fun j hj _ ↦ one_le_cfPartQuotNat_of_one_le hx hj,
    ← convergent_eq_cfNumSeqInt_div_cfDenSeq_cfPartQuotNat hx (n k)]
/-- Real `convs` of `contractionReal ℝ x n` equals `(GenContFract.of x).convs (n k)`. -/
theorem convs_contractionReal {x : ℝ} (hx : Irrational x) {n : ℕ → ℕ} (hn : StrictMono n) (k : ℕ) :
    (contractionReal ℝ x n).convs k = (GenContFract.of x).convs (n k) := by
  rw [contractionReal_def,
    convs_contraction ⌊x⌋ hn fun j hj _ ↦ one_le_cfPartQuotNat_of_one_le hx hj,
    conv_eq_num_div_den, genContFract_of_nums_eq_cfNumSeqInt hx (n k),
    genContFract_of_dens_eq_cfDenSeq hx (n k)]
/-- Direct `convs'` of `contractionReal ℝ x n` equals `(GenContFract.of x).convs (n k)`. -/
theorem convs'_contractionReal {x : ℝ} (hx : Irrational x) {n : ℕ → ℕ} (hn : StrictMono n) (k : ℕ) :
    (contractionReal ℝ x n).convs' k = (GenContFract.of x).convs (n k) := by
  rw [contractionReal_def,
    convs'_contraction ⌊x⌋ hn fun j hj _ ↦ one_le_cfPartQuotNat_of_one_le hx hj,
    conv_eq_num_div_den, genContFract_of_nums_eq_cfNumSeqInt hx (n k),
    genContFract_of_dens_eq_cfDenSeq hx (n k)]

/-- For irrational `x : ℝ` and `StrictMono n`, `(contractionReal ℝ x n).convs` converges to `x`. -/
theorem tendsto_convs_contractionReal {x : ℝ} (hx : Irrational x) {n : ℕ → ℕ} (hn : StrictMono n) :
    Tendsto (contractionReal ℝ x n).convs atTop (𝓝 x) := by
  rw [show (contractionReal ℝ x n).convs = fun k ↦ (GenContFract.of x).convs (n k) from
    funext (convs_contractionReal hx hn)]
  exact (GenContFract.of_convergence x).comp hn.tendsto_atTop

/-- For irrational `x : ℝ` and `StrictMono n`, `(contractionReal ℝ x n).convs'` converges to
`x`. -/
theorem tendsto_convs'_contractionReal {x : ℝ} (hx : Irrational x) {n : ℕ → ℕ}
    (hn : StrictMono n) : Tendsto (contractionReal ℝ x n).convs' atTop (𝓝 x) := by
  rw [show (contractionReal ℝ x n).convs' = fun k ↦ (GenContFract.of x).convs (n k) from
    funext (convs'_contractionReal hx hn)]
  exact (GenContFract.of_convergence x).comp hn.tendsto_atTop

end RealConvergence

end SeidelTheorem

/-! ### 6. Domain-Authentic Witnesses and Sharpness Counterexamples -/

section Witnesses

private lemma infEvalInt_one_two_eq_sqrt_two : infEvalInt 1 (fun _ ↦ 2) = √2 := by
  let a : ℕ → ℕ := fun _ ↦ 2
  have ha : ∀ i, 1 ≤ i → 1 ≤ a i := fun _ _ ↦ by norm_num [a]
  have hy_pos : 0 < infEvalInt 0 a := infEvalInt_zero_pos ha
  have hy_rec : infEvalInt 0 a = (2 + infEvalInt 0 a)⁻¹ := by
    simpa [a, gaussBranch_eq_inv] using infEvalInt_zero_eq_gaussBranch ha
  have hmul : infEvalInt 0 a * (2 + infEvalInt 0 a) = 1 :=
    (congrArg (· * (2 + infEvalInt 0 a)) hy_rec).trans (inv_mul_cancel₀ (by linarith))
  have hsq : (infEvalInt 0 a + 1) ^ 2 = 2 := by linarith
  have heq : infEvalInt 0 a + 1 = √2 := by
    rw [← Real.sqrt_sq (by linarith : 0 ≤ infEvalInt 0 a + 1), hsq]
  rw [infEvalInt_eq_add 1 ha, Int.cast_one]; linarith

/-- Concrete contraction witness on `√2 = [1; 2, 2, …]` along `n_k = 2 * k`, verifying explicit
rational and integer-normalized coefficients, exact convergents (`1, 7 / 5, 41 / 29`), and limit
`√2`. -/
theorem contraction_sqrt_two_even_witness :
    let a : ℕ → ℕ := fun _ ↦ 2
    let n : ℕ → ℕ := fun k ↦ 2 * k
    contractionPartDen ℚ 1 a n 0 = 1 ∧ contractionPartNum ℚ a n 0 = 1 ∧
      contractionPartDen ℚ 1 a n 1 = 5 / 2 ∧ contractionPartNum ℚ a n 1 = -1 / 2 ∧
      contractionPartDen ℚ 1 a n 2 = 6 ∧
      (contraction ℚ 1 a n).convs 0 = 1 ∧ (contraction ℚ 1 a n).convs 1 = 7 / 5 ∧
      (contraction ℚ 1 a n).convs 2 = 41 / 29 ∧ (contraction ℚ 1 a n).convs' 2 = 41 / 29 ∧
      (intContraction ℚ 1 a n).partNums.get? 0 = some 2 ∧
      (intContraction ℚ 1 a n).partDens.get? 0 = some 5 ∧
      (intContraction ℚ 1 a n).partNums.get? 1 = some (-2) ∧
      (intContraction ℚ 1 a n).partDens.get? 1 = some 12 ∧
      (intContraction ℚ 1 a n).convs 2 = 41 / 29 ∧
      Tendsto (contraction ℝ 1 a n).convs atTop (𝓝 √2) := by
  let a : ℕ → ℕ := fun _ ↦ 2
  let n : ℕ → ℕ := fun k ↦ 2 * k
  have ha : ∀ i, 1 ≤ i → 1 ≤ a i := fun _ _ ↦ by norm_num [a]
  have hn : StrictMono n := fun i j hij ↦ by dsimp [n]; omega
  have h10 : cfBlockDen a 1 0 = 1 := by simp
  have h12 : cfBlockDen a 1 2 = 5 := by
    rw [cfBlockDen_def, show List.Ico 1 3 = [1, 2] by decide]; simp [a]
  have h22 : cfBlockDen a 2 2 = 2 := by simp [a]
  have h24 : cfBlockDen a 2 4 = 12 := by
    rw [cfBlockDen_def, show List.Ico 2 5 = [2, 3, 4] by decide]; simp [a]
  have h44 : cfBlockDen a 4 4 = 2 := by simp [a]
  have hpn0 : cfNumSeqInt 1 a 0 = 1 := by simp
  have hpn2 : cfNumSeqInt 1 a 2 = 7 := by simp [a]
  have hqn2 : cfDenSeq a 2 = 5 := by simp [a]
  have hpn4 : cfNumSeqInt 1 a 4 = 41 := by rw [cfNumSeqInt_add_two, cfNumSeqInt_add_two]; simp [a]
  have hqn4 : cfDenSeq a 4 = 29 := by rw [cfDenSeq_add_two, cfDenSeq_add_two]; simp [a]
  refine ⟨by norm_num [n], by norm_num [n], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [contractionPartDen_one, contractionSpanDen_succ]; norm_num [n, h12, h22]
  · rw [contractionPartNum_succ, contractionSpanDen_zero, contractionSpanDen_succ]
    norm_num [n, h10, h22]
  · rw [contractionPartDen_add_two, contractionSpanDen_succ]
    change (cfBlockDen a 2 4 : ℚ) / (cfBlockDen a 4 4 : ℚ) = 6
    rw [h24, h44]; norm_num
  · rw [convs_contraction 1 hn fun j hj _ ↦ ha j hj]; simp [n, hpn0]
  · rw [convs_contraction 1 hn fun j hj _ ↦ ha j hj]; norm_num [n, hpn2, hqn2]
  · rw [convs_contraction 1 hn fun j hj _ ↦ ha j hj]; norm_num [n, hpn4, hqn4]
  · rw [convs'_contraction 1 hn fun j hj _ ↦ ha j hj]; norm_num [n, hpn4, hqn4]
  · have h := partNum_intContraction_zero (K := ℚ) 1 (n := n) fun j hj _ ↦ ha j hj
    norm_num [n, contractionSpanDen_succ, h22] at h; exact h
  · simpa [n, h10, h12] using
      partDen_intContraction_zero (K := ℚ) 1 (n := n) fun j hj _ ↦ ha j hj
  · have h := partNum_intContraction_one (K := ℚ) 1 (n := n) fun j hj _ ↦ ha j hj
    norm_num [n, contractionSpanDen_zero, contractionSpanDen_succ, h10, h44] at h; exact h
  · simpa [n, h24] using partDen_intContraction_succ (K := ℚ) 1 (n := n) 0 fun j hj _ ↦ ha j hj
  · rw [convs_intContraction 1 ha n, convs_contraction 1 hn fun j hj _ ↦ ha j hj]
    norm_num [n, hpn4, hqn4]
  · simpa [a, infEvalInt_one_two_eq_sqrt_two] using tendsto_convs_contraction 1 ha hn

/-- **Nonzero-head normalization sharpness**: when `a₀ ≠ 0` (`a₀ = 1` on `√2`), replacing the
leading partial denominator `p_{n_0}(x) / q_{n_0}(x)` with `p_{[1, n_0]} / q_{[1, n_0]}` shifts
every convergent by `-1` (`0, 2 / 5, 12 / 29`) and converges to `√2 - 1`. -/
theorem contraction_nonzero_head_sharpness_witness :
    let a : ℕ → ℕ := fun _ ↦ 2
    let n : ℕ → ℕ := fun k ↦ 2 * k
    let buggyGCF : GenContFract ℝ :=
      ⟨(cfBlockNum a 1 (n 0) : ℝ) / cfBlockDen a 1 (n 0), (contraction ℝ 1 a n).s⟩
    (cfBlockNum a 1 0 : ℚ) / cfBlockDen a 1 0 ≠ (cfNumSeqInt 1 a 0 : ℚ) / cfDenSeq a 0 ∧
      (cfBlockNum a 1 1 : ℚ) / cfBlockDen a 1 1 ≠ (cfNumSeqInt 1 a 1 : ℚ) / cfDenSeq a 1 ∧
      buggyGCF.convs 0 = 0 ∧ buggyGCF.convs 1 = 2 / 5 ∧ buggyGCF.convs 2 = 12 / 29 ∧
      Tendsto buggyGCF.convs atTop (𝓝 (√2 - 1)) := by
  let a : ℕ → ℕ := fun _ ↦ 2
  let n : ℕ → ℕ := fun k ↦ 2 * k
  let buggyGCF : GenContFract ℝ :=
    ⟨(cfBlockNum a 1 (n 0) : ℝ) / cfBlockDen a 1 (n 0), (contraction ℝ 1 a n).s⟩
  have ha : ∀ i, 1 ≤ i → 1 ≤ a i := fun _ _ ↦ by norm_num [a]
  have hn : StrictMono n := fun i j hij ↦ by dsimp [n]; omega
  have hshift : ∀ k, buggyGCF.convs k = (contraction ℝ 1 a n).convs k - 1 := fun k ↦ by
    have hcon : buggyGCF.h = (contraction ℝ 1 a n).h - 1 := by simp [buggyGCF, n]
    have hdiff_num : ∀ m, buggyGCF.nums m = (contraction ℝ 1 a n).nums m -
        (contraction ℝ 1 a n).dens m ∧ buggyGCF.dens m = (contraction ℝ 1 a n).dens m := fun m ↦ by
      induction m using Nat.strong_induction_on with
      | ind m ih =>
        match m with
        | 0 => simp [hcon]
        | 1 =>
          have hb1 := first_num_eq (show buggyGCF.s.get? 0 = _ from contraction_s_get? ℝ 1 a n 0)
          have hc1 := first_num_eq (contraction_s_get? ℝ 1 a n 0)
          have hbd1 := first_den_eq (show buggyGCF.s.get? 0 = _ from contraction_s_get? ℝ 1 a n 0)
          have hcd1 := first_den_eq (contraction_s_get? ℝ 1 a n 0)
          exact ⟨by rw [hb1, hc1, hcd1, hcon]; ring, by rw [hbd1, hcd1]⟩
        | m' + 2 =>
          obtain ⟨ihA0, ihB0⟩ := ih m' (by omega)
          obtain ⟨ihA1, ihB1⟩ := ih (m' + 1) (by omega)
          have hb2 := nums_recurrence
            (show buggyGCF.s.get? (m' + 1) = _ from contraction_s_get? ℝ 1 a n (m' + 1)) ihA0 ihA1
          have hc2 := nums_recurrence (contraction_s_get? ℝ 1 a n (m' + 1)) rfl rfl
          have hbd2 := dens_recurrence
            (show buggyGCF.s.get? (m' + 1) = _ from contraction_s_get? ℝ 1 a n (m' + 1)) ihB0 ihB1
          have hcd2 := dens_recurrence (contraction_s_get? ℝ 1 a n (m' + 1)) rfl rfl
          exact ⟨by rw [hb2, hc2, hcd2]; ring, by rw [hbd2, hcd2]⟩
    obtain ⟨hnum, hden⟩ := hdiff_num k
    have hdpos : 0 < (contraction ℝ 1 a n).dens k :=
      dens_contraction_pos 1 hn fun j hj _ ↦ ha j hj
    rw [conv_eq_num_div_den, conv_eq_num_div_den, hnum, hden, sub_div, div_self hdpos.ne']
  have h0 : (contraction ℝ 1 a n).convs 0 = 1 := by
    rw [convs_contraction 1 hn fun j hj _ ↦ ha j hj]; simp [n]
  have h1 : (contraction ℝ 1 a n).convs 1 = 7 / 5 := by
    rw [convs_contraction 1 hn fun j hj _ ↦ ha j hj]; norm_num [n, a]
  have h2 : (contraction ℝ 1 a n).convs 2 = 41 / 29 := by
    rw [convs_contraction 1 hn fun j hj _ ↦ ha j hj, show n 2 = 4 by dsimp [n],
      cfNumSeqInt_add_two, cfNumSeqInt_add_two, cfDenSeq_add_two, cfDenSeq_add_two]
    norm_num [a]
  have htend : Tendsto (contraction ℝ 1 a n).convs atTop (𝓝 √2) := by
    simpa [a, infEvalInt_one_two_eq_sqrt_two] using tendsto_convs_contraction 1 ha hn
  refine ⟨by norm_num, by norm_num [a], by rw [hshift 0, h0]; norm_num,
    by rw [hshift 1, h1]; norm_num, by rw [hshift 2, h2]; norm_num, ?_⟩
  rw [show buggyGCF.convs = fun k ↦ (contraction ℝ 1 a n).convs k - 1 from funext hshift]
  exact htend.sub_const 1

/-- Sharpness witness showing that dropping `StrictMono n` breaks Seidel's convergent formula. -/
theorem contraction_strictMono_sharpness_witness :
    let a : ℕ → ℕ := fun _ ↦ 1
    let n : ℕ → ℕ := fun | 0 => 1 | k + 1 => k + 1
    ¬StrictMono n ∧
      (contraction ℚ 0 a n).convs 1 ≠ (cfNumSeqInt 0 a (n 1) : ℚ) / cfDenSeq a (n 1) := by
  let a : ℕ → ℕ := fun _ ↦ 1
  let n : ℕ → ℕ := fun | 0 => 1 | k + 1 => k + 1
  have hnsm : ¬StrictMono n := fun h ↦ (h zero_lt_one).ne (by simp [n])
  have hconv : (contraction ℚ 0 a n).convs 1 = 0 := by
    rw [conv_eq_num_div_den, first_num_eq (contraction_s_get? ℚ 0 a n 0),
      first_den_eq (contraction_s_get? ℚ 0 a n 0), contraction_h]
    norm_num [n, a, cfBlockDen_eq_one_of_lt a (by omega : 1 < 3)]
  refine ⟨hnsm, ?_⟩
  rw [hconv]; norm_num [n, a]

/-- Möbius block-matrix evaluation witness on `[0; 1, 2, 3] = 7 / 10`. -/
theorem mobius_cfBlockMatrix_witness :
    let a : ℕ → ℚ := fun | 1 => 1 | 2 => 2 | 3 => 3 | _ => 1
    cfBlockMatrix a 1 3 = (Matrix.of fun i j : Fin 2 ↦ match i, j with
      | 0, 0 => 2 | 0, 1 => 7 | 1, 0 => 3 | 1, 1 => 10) ∧
      (cfBlockMatrix a 1 3).det = -1 ∧ mobius (cfBlockMatrix a 1 3) 0 = 7 / 10 ∧
      mobius (cfBlockMatrix a 1 3)⁻¹ (7 / 10) = 0 := by
  let a : ℕ → ℚ := fun | 1 => 1 | 2 => 2 | 3 => 3 | _ => 1
  have hM : cfBlockMatrix a 1 3 = (Matrix.of fun i j : Fin 2 ↦ match i, j with
      | 0, 0 => 2 | 0, 1 => 7 | 1, 0 => 3 | 1, 1 => 10) := by
    rw [cfBlockMatrix_def, show List.Ico 1 4 = [1, 2, 3] by decide,
      List.map_cons, List.map_cons, List.map_singleton,
      cfMatrixProd_cons, cfMatrixProd_cons, cfMatrixProd_singleton]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [a, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hdet : (cfBlockMatrix a 1 3).det = -1 := by rw [det_cfBlockMatrix]; norm_num
  have hmob : mobius (cfBlockMatrix a 1 3) 0 = 7 / 10 := by rw [hM, mobius_zero]; norm_num
  have hinv : mobius (cfBlockMatrix a 1 3)⁻¹ (7 / 10) = 0 := by
    rw [← hmob]; exact mobius_inv_mobius (by rw [hdet]; norm_num) (by rw [hM]; norm_num)
  exact ⟨hM, hdet, hmob, hinv⟩

end Witnesses

end GenContFract
