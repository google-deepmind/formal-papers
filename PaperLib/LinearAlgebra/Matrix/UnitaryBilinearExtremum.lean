module

public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.IsDiag
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Order.Partition.Finpartition
public import PaperLib.NumericalAnalysis.LinearAlgebra.PivotedQR
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Extremal Values of Complex Bilinear Forms over Unitary Matrix Subgroups

This module establishes tight upper bounds and attainability results for the squared modulus
$\lvert u \cdot (U v) \rvert^2$ of complex bilinear forms over three nested classes of unitary
matrices on any finite index type $\iota$, under standard Lean axioms:

1. **Diagonal unitary matrices**:
   $\lvert u \cdot (U v) \rvert^2 \le \left(\sum_i \lvert u_i v_i \rvert\right)^2$, attained by
   componentwise phase alignment (`Matrix.norm_sq_dotProduct_mulVec_le_of_isDiag_unitary`,
   `Matrix.exists_isDiag_unitary_dotProduct_mulVec_eq`).
2. **Full unitary group $\mathrm{U}(\iota)$**:
   $\lvert u \cdot (U v) \rvert^2 \le \left(\sum_i \lvert u_i \rvert^2\right)
   \left(\sum_i \lvert v_i \rvert^2\right)$, attained via diagonal phase alignment composed with
   a real Householder reflection (`Matrix.norm_sq_dotProduct_mulVec_le_of_mem_unitaryGroup`,
   `Matrix.exists_mem_unitaryGroup_dotProduct_mulVec_eq`).
3. **Block-diagonal unitary matrices**: for a finite partition $P$ of $\iota$,
   $\lvert u \cdot (U v) \rvert^2 \le \left(\sum_{S \in P}
   \sqrt{\sum_{i \in S} \lvert u_i \rvert^2} \sqrt{\sum_{i \in S} \lvert v_i \rvert^2}\right)^2$,
   attained by applying the full unitary construction independently on each block $S \in P$
   (`Matrix.IsBlockUnitary`, `Matrix.norm_sq_dotProduct_mulVec_le_of_isBlockUnitary`,
   `Matrix.exists_isBlockUnitary_norm_sq_dotProduct_mulVec_eq`).

## References

* Matteo Nerini, Bruno Clerckx, *Dual-Polarized Beyond Diagonal RIS*, arXiv:2412.16097 (2024)
  (source licensed under CC BY 4.0).
-/

public section

namespace Matrix

open scoped ComplexConjugate

private theorem star_diagonal_eq {ι : Type*} [DecidableEq ι] (d : ι → ℂ) :
    star (Matrix.diagonal d) = Matrix.diagonal (star d) := by
  ext i j
  by_cases h : i = j
  · subst h; simp
  · simp [Matrix.diagonal_apply_ne _ h, Matrix.diagonal_apply_ne _ (Ne.symm h)]

/-- A diagonal complex matrix whose diagonal entries all have unit modulus belongs to the
unitary group. -/
theorem diagonal_mem_unitaryGroup {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ι → ℂ}
    (hd : ∀ i : ι, ‖d i‖ = 1) :
    Matrix.diagonal d ∈ Matrix.unitaryGroup ι ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', star_diagonal_eq, Matrix.diagonal_mul_diagonal]
  have h1 : (fun i : ι ↦ star d i * d i) = fun _ ↦ (1 : ℂ) := by
    funext i
    rw [Pi.star_apply, Complex.star_def, RCLike.conj_mul, hd i]
    norm_num
  rw [h1, Matrix.diagonal_one]

/-- Every diagonal entry of a diagonal unitary complex matrix has modulus `1`. -/
theorem norm_diag_eq_one_of_isDiag_mem_unitaryGroup {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hdiag : U.IsDiag) (hU : U ∈ Matrix.unitaryGroup ι ℂ) (i : ι) :
    ‖U i i‖ = 1 := by
  have hU' : star U * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  have hd : Matrix.diagonal (Matrix.diag U) = U := Matrix.IsDiag.diagonal_diag hdiag
  have hii := congr_fun (congr_fun hU' i) i
  rw [← hd, star_diagonal_eq, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq,
    Matrix.one_apply_eq] at hii
  have hnorm : ‖(star (Matrix.diag U) i) * Matrix.diag U i‖ = 1 := by
    rw [hii, norm_one]
  simp only [Pi.star_apply, Matrix.diag_apply, norm_mul, norm_star] at hnorm
  nlinarith [norm_nonneg (U i i)]

/-- Upper bound for `‖u ⬝ᵥ U.mulVec v‖ ^ 2` when `U` is a diagonal unitary matrix. -/
theorem norm_sq_dotProduct_mulVec_le_of_isDiag_unitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u v : ι → ℂ) {U : Matrix ι ι ℂ} (hdiag : U.IsDiag) (hU : U ∈ Matrix.unitaryGroup ι ℂ) :
    ‖u ⬝ᵥ U.mulVec v‖ ^ 2 ≤ (∑ i : ι, ‖u i * v i‖) ^ 2 := by
  have hd : Matrix.diagonal (Matrix.diag U) = U := Matrix.IsDiag.diagonal_diag hdiag
  rw [← hd]
  have hle : ‖u ⬝ᵥ (Matrix.diagonal (Matrix.diag U)).mulVec v‖ ≤ ∑ i : ι, ‖u i * v i‖ := by
    simp only [dotProduct, Matrix.mulVec_diagonal]
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi : ‖U i i‖ = 1 := norm_diag_eq_one_of_isDiag_mem_unitaryGroup hdiag hU i
    calc
      ‖u i * (Matrix.diag U i * v i)‖ = ‖(u i * v i) * U i i‖ := by
        congr 1; simp only [Matrix.diag_apply]; ring
      _ = ‖u i * v i‖ * ‖U i i‖ := norm_mul _ _
      _ = ‖u i * v i‖ := by rw [hi, mul_one]
  exact pow_le_pow_left₀ (norm_nonneg _) hle 2

private noncomputable def phaseAlign (z : ℂ) : ℂ :=
  if z = 0 then 1 else star z / (‖z‖ : ℂ)

private theorem norm_phaseAlign (z : ℂ) : ‖phaseAlign z‖ = 1 := by
  rw [phaseAlign]
  split_ifs with hz
  · exact norm_one
  · rw [norm_div, norm_star, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg z)]
    exact div_self (norm_ne_zero_iff.mpr hz)

private theorem phaseAlign_mul_self (z : ℂ) : phaseAlign z * z = (‖z‖ : ℂ) := by
  rw [phaseAlign]
  split_ifs with hz
  · simp [hz]
  · have hnorm : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
    rw [div_mul_eq_mul_div, Complex.star_def, RCLike.conj_mul, sq]
    exact mul_div_cancel_right₀ _ hnorm

/-- Existence of a diagonal unitary matrix aligning component phases so that
`u ⬝ᵥ U.mulVec v = ∑ i : ι, ‖u i * v i‖`. -/
theorem exists_isDiag_unitary_dotProduct_mulVec_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u v : ι → ℂ) :
    ∃ U : Matrix ι ι ℂ, U.IsDiag ∧ U ∈ Matrix.unitaryGroup ι ℂ ∧
      u ⬝ᵥ U.mulVec v = ((∑ i : ι, ‖u i * v i‖ : ℝ) : ℂ) := by
  let d : ι → ℂ := fun i ↦ phaseAlign (u i * v i)
  refine ⟨Matrix.diagonal d, Matrix.isDiag_diagonal d,
    diagonal_mem_unitaryGroup fun i ↦ norm_phaseAlign _, ?_⟩
  simp only [dotProduct, Matrix.mulVec_diagonal]
  rw [Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  calc
    u i * (d i * v i) = phaseAlign (u i * v i) * (u i * v i) := by ring
    _ = (‖u i * v i‖ : ℂ) := phaseAlign_mul_self (u i * v i)

/-- Existence of a diagonal unitary matrix attaining
`‖u ⬝ᵥ U.mulVec v‖ ^ 2 = (∑ i : ι, ‖u i * v i‖) ^ 2`. -/
theorem exists_isDiag_unitary_norm_sq_dotProduct_mulVec_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u v : ι → ℂ) :
    ∃ U : Matrix ι ι ℂ, U.IsDiag ∧ U ∈ Matrix.unitaryGroup ι ℂ ∧
      ‖u ⬝ᵥ U.mulVec v‖ ^ 2 = (∑ i : ι, ‖u i * v i‖) ^ 2 := by
  rcases exists_isDiag_unitary_dotProduct_mulVec_eq u v with ⟨U, hdiag, hU, hdot⟩
  refine ⟨U, hdiag, hU, ?_⟩
  rw [hdot, Complex.norm_real, Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)]

/-! ## Section 2: Full Unitary Group -/

/-- Cauchy–Schwarz upper bound for `‖u ⬝ᵥ U.mulVec v‖ ^ 2` over the unitary group. -/
theorem norm_sq_dotProduct_mulVec_le_of_mem_unitaryGroup {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u v : ι → ℂ) {U : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ) :
    ‖u ⬝ᵥ U.mulVec v‖ ^ 2 ≤ (∑ i : ι, ‖u i‖ ^ 2) * (∑ i : ι, ‖v i‖ ^ 2) := by
  rw [← sum_norm_sq_mulVec_of_mem_unitaryGroup hU v]
  have h1 : ‖u ⬝ᵥ U.mulVec v‖ ≤ ∑ i : ι, ‖u i‖ * ‖U.mulVec v i‖ := by
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    exact Finset.sum_congr rfl fun i _ ↦ norm_mul (u i) (U.mulVec v i)
  have h2 : ‖u ⬝ᵥ U.mulVec v‖ ^ 2 ≤ (∑ i : ι, ‖u i‖ * ‖U.mulVec v i‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) h1 2
  exact h2.trans
    (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i ↦ ‖u i‖) (fun i ↦ ‖U.mulVec v i‖))

private noncomputable def realHouseholder {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w : ι → ℝ) : Matrix ι ι ℂ :=
  let S : ℝ := ∑ i : ι, w i ^ 2
  if S = 0 then 1
  else Matrix.of fun i j ↦
    ((if i = j then (1 : ℝ) else 0) - 2 / S * (w i * w j) : ℝ)

private theorem realHouseholder_mem_unitaryGroup {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w : ι → ℝ) : realHouseholder w ∈ Matrix.unitaryGroup ι ℂ := by
  dsimp [realHouseholder]
  split_ifs with hS
  · exact Submonoid.one_mem _
  · rw [Matrix.mem_unitaryGroup_iff']
    ext i j
    simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.of_apply, Matrix.one_apply]
    have hconj : ∀ a b : ι,
        star (((if a = b then (1 : ℝ) else 0) - 2 / (∑ i : ι, w i ^ 2) * (w a * w b) : ℝ) : ℂ) =
        (((if b = a then (1 : ℝ) else 0) - 2 / (∑ i : ι, w i ^ 2) * (w b * w a) : ℝ) : ℂ) := by
      intro a b
      rw [Complex.star_def, Complex.conj_ofReal]
      congr 1
      by_cases hab : a = b
      · subst hab; ring
      · have hba : b ≠ a := Ne.symm hab
        rw [ite_eq_right_iff.mpr fun h ↦ (hab h).elim,
          ite_eq_right_iff.mpr fun h ↦ (hba h).elim]
        ring
    simp_rw [hconj, ← Complex.ofReal_mul, ← Complex.ofReal_sum]
    set S : ℝ := ∑ i : ι, w i ^ 2
    have hsum : (∑ k : ι,
        ((if i = k then (1 : ℝ) else 0) - 2 / S * (w i * w k)) *
        ((if k = j then (1 : ℝ) else 0) - 2 / S * (w k * w j))) =
        (if i = j then (1 : ℝ) else 0) := by
      have hexp : ∀ k : ι,
          ((if i = k then (1 : ℝ) else 0) - 2 / S * (w i * w k)) *
          ((if k = j then (1 : ℝ) else 0) - 2 / S * (w k * w j)) =
          (if i = k then (if k = j then (1 : ℝ) else 0) else 0) -
          (if i = k then 2 / S * (w k * w j) else 0) -
          (if k = j then 2 / S * (w i * w k) else 0) +
          (4 / S ^ 2 * (w i * w j)) * w k ^ 2 := by
        intro k; split_ifs <;> ring
      simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      simp only [Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      have hS2 : 4 / S ^ 2 * (w i * w j) * S = 4 / S * (w i * w j) := by field_simp [hS]
      rw [hS2]; ring
    rw [hsum]
    split_ifs <;> simp

private theorem realHouseholder_mulVec_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {a b : ι → ℝ} (ha : ∑ i : ι, a i ^ 2 = 1) (hb : ∑ i : ι, b i ^ 2 = 1) :
    (realHouseholder (fun i ↦ a i - b i)).mulVec (fun i ↦ (b i : ℂ)) =
      fun i ↦ (a i : ℂ) := by
  set w : ι → ℝ := fun i ↦ a i - b i
  set S : ℝ := ∑ i : ι, w i ^ 2
  have hrel : 2 * (∑ i : ι, w i * b i) + S = 0 := by
    have hpt : (∑ i : ι, (2 * (w i * b i) + w i ^ 2)) =
        (∑ i : ι, a i ^ 2) - ∑ i : ι, b i ^ 2 := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp [w]; ring
    rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hpt
    linarith [hpt, ha, hb]
  funext i
  change (if S = 0 then (1 : Matrix ι ι ℂ)
    else Matrix.of fun i j ↦
      (((if i = j then (1 : ℝ) else 0) - 2 / S * (w i * w j) : ℝ) : ℂ)).mulVec
      (fun k ↦ (b k : ℂ)) i = (a i : ℂ)
  split_ifs with hS
  · rw [Matrix.one_mulVec]
    have hwnonneg : ∀ k ∈ (Finset.univ : Finset ι), 0 ≤ w k ^ 2 := fun k _ ↦ sq_nonneg (w k)
    have hw0 : w i ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg hwnonneg).mp hS i (Finset.mem_univ i)
    rw [sub_eq_zero.mp (sq_eq_zero_iff.mp hw0)]
  · simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, ← Complex.ofReal_mul,
      ← Complex.ofReal_sum]
    congr 1
    have hexp : ∀ j : ι,
        ((if i = j then (1 : ℝ) else 0) - 2 / S * (w i * w j)) * b j =
        (if i = j then b j else 0) - (2 / S * w i) * (w j * b j) := by
      intro j; split_ifs <;> ring
    simp_rw [hexp]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    have hwb : ∑ j : ι, w j * b j = -S / 2 := by linarith [hrel]
    rw [hwb]
    have hcancel : 2 / S * w i * (-S / 2) = -w i := by field_simp [hS]
    rw [hcancel]
    dsimp [w]; ring

/-- Existence of a unitary matrix `U ∈ Matrix.unitaryGroup ι ℂ` realizing
`u ⬝ᵥ U.mulVec v = Real.sqrt ((∑ i : ι, ‖u i‖ ^ 2) * (∑ i : ι, ‖v i‖ ^ 2))`. -/
theorem exists_mem_unitaryGroup_dotProduct_mulVec_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u v : ι → ℂ) :
    ∃ U : Matrix ι ι ℂ, U ∈ Matrix.unitaryGroup ι ℂ ∧
      u ⬝ᵥ U.mulVec v =
        ((Real.sqrt ((∑ i : ι, ‖u i‖ ^ 2) * (∑ i : ι, ‖v i‖ ^ 2)) : ℝ) : ℂ) := by
  by_cases h0 : (∑ i : ι, ‖u i‖ ^ 2) * (∑ i : ι, ‖v i‖ ^ 2) = 0
  · refine ⟨1, Submonoid.one_mem _, ?_⟩
    have hle := norm_sq_dotProduct_mulVec_le_of_mem_unitaryGroup u v
      (Submonoid.one_mem (Matrix.unitaryGroup ι ℂ))
    rw [h0] at hle
    have hnorm0 : ‖u ⬝ᵥ (1 : Matrix ι ι ℂ).mulVec v‖ = 0 := by
      nlinarith [norm_nonneg (u ⬝ᵥ (1 : Matrix ι ι ℂ).mulVec v)]
    rw [norm_eq_zero.mp hnorm0, h0, Real.sqrt_zero, Complex.ofReal_zero]
  · have hu0 : (∑ i : ι, ‖u i‖ ^ 2) ≠ 0 := left_ne_zero_of_mul h0
    have hv0 : (∑ i : ι, ‖v i‖ ^ 2) ≠ 0 := right_ne_zero_of_mul h0
    have hupos : 0 < ∑ i : ι, ‖u i‖ ^ 2 :=
      lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Ne.symm hu0)
    have hvpos : 0 < ∑ i : ι, ‖v i‖ ^ 2 :=
      lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Ne.symm hv0)
    set ru : ℝ := Real.sqrt (∑ i : ι, ‖u i‖ ^ 2)
    set rv : ℝ := Real.sqrt (∑ i : ι, ‖v i‖ ^ 2)
    have hru : 0 < ru := Real.sqrt_pos.mpr hupos
    have hrv : 0 < rv := Real.sqrt_pos.mpr hvpos
    let a : ι → ℝ := fun i ↦ ‖u i‖ / ru
    let b : ι → ℝ := fun i ↦ ‖v i‖ / rv
    have ha : ∑ i : ι, a i ^ 2 = 1 := by
      have h1 : (∑ i : ι, a i ^ 2) = (∑ i : ι, ‖u i‖ ^ 2) / ru ^ 2 := by
        dsimp [a]
        simp_rw [div_pow, div_eq_mul_inv, ← Finset.sum_mul]
      rw [h1, Real.sq_sqrt (le_of_lt hupos), div_self hu0]
    have hb : ∑ i : ι, b i ^ 2 = 1 := by
      have h1 : (∑ i : ι, b i ^ 2) = (∑ i : ι, ‖v i‖ ^ 2) / rv ^ 2 := by
        dsimp [b]
        simp_rw [div_pow, div_eq_mul_inv, ← Finset.sum_mul]
      rw [h1, Real.sq_sqrt (le_of_lt hvpos), div_self hv0]
    let du : ι → ℂ := fun i ↦ phaseAlign (u i)
    let dv : ι → ℂ := fun i ↦ phaseAlign (v i)
    let H : Matrix ι ι ℂ := realHouseholder (fun i ↦ a i - b i)
    let U : Matrix ι ι ℂ := Matrix.diagonal du * (H * Matrix.diagonal dv)
    have hU : U ∈ Matrix.unitaryGroup ι ℂ :=
      Submonoid.mul_mem _ (diagonal_mem_unitaryGroup fun i ↦ norm_phaseAlign _)
        (Submonoid.mul_mem _ (realHouseholder_mem_unitaryGroup _)
          (diagonal_mem_unitaryGroup fun i ↦ norm_phaseAlign _))
    refine ⟨U, hU, ?_⟩
    have hdv : (Matrix.diagonal dv).mulVec v = (rv : ℂ) • (fun i : ι ↦ (b i : ℂ)) := by
      funext i
      simp only [Matrix.mulVec_diagonal, dv, phaseAlign_mul_self, Pi.smul_apply, smul_eq_mul, b]
      rw [← Complex.ofReal_mul, mul_div_cancel₀ _ (ne_of_gt hrv)]
    have hHv : (H * Matrix.diagonal dv).mulVec v = (rv : ℂ) • (fun i : ι ↦ (a i : ℂ)) := by
      rw [← Matrix.mulVec_mulVec, hdv, Matrix.mulVec_smul, realHouseholder_mulVec_eq ha hb]
    have hUv : U.mulVec v = fun i : ι ↦ du i * ((rv : ℂ) * (a i : ℂ)) := by
      dsimp [U]
      rw [← Matrix.mulVec_mulVec, hHv]
      funext i
      simp [Matrix.mulVec_diagonal]
    have hdot : u ⬝ᵥ U.mulVec v = ((ru * rv : ℝ) : ℂ) := by
      rw [hUv]
      simp only [dotProduct]
      have hterm : ∀ i : ι,
          u i * (du i * ((rv : ℂ) * (a i : ℂ))) = (((ru * rv) * a i ^ 2 : ℝ) : ℂ) := by
        intro i
        have hdui : u i * du i = ((ru * a i : ℝ) : ℂ) := by
          dsimp [du, a]
          rw [mul_comm (u i), phaseAlign_mul_self]
          congr 1
          exact (mul_div_cancel₀ _ (ne_of_gt hru)).symm
        calc
          u i * (du i * ((rv : ℂ) * (a i : ℂ))) =
              (u i * du i) * ((rv : ℂ) * (a i : ℂ)) := by ring
          _ = ((ru * a i : ℝ) : ℂ) * ((rv : ℂ) * (a i : ℂ)) := by rw [hdui]
          _ = (((ru * rv) * a i ^ 2 : ℝ) : ℂ) := by
            push_cast
            ring
      simp_rw [hterm, ← Complex.ofReal_sum, ← Finset.mul_sum, ha, mul_one]
    rw [hdot]
    congr 1
    rw [Real.sqrt_mul (le_of_lt hupos)]

/-- Existence of a unitary matrix attaining the Cauchy–Schwarz upper bound
`‖u ⬝ᵥ U.mulVec v‖ ^ 2 = (∑ i : ι, ‖u i‖ ^ 2) * (∑ i : ι, ‖v i‖ ^ 2)`. -/
theorem exists_mem_unitaryGroup_norm_sq_dotProduct_mulVec_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u v : ι → ℂ) :
    ∃ U : Matrix ι ι ℂ, U ∈ Matrix.unitaryGroup ι ℂ ∧
      ‖u ⬝ᵥ U.mulVec v‖ ^ 2 = (∑ i : ι, ‖u i‖ ^ 2) * (∑ i : ι, ‖v i‖ ^ 2) := by
  rcases exists_mem_unitaryGroup_dotProduct_mulVec_eq u v with ⟨U, hU, hdot⟩
  refine ⟨U, hU, ?_⟩
  have hnonneg : 0 ≤ (∑ i : ι, ‖u i‖ ^ 2) * (∑ i : ι, ‖v i‖ ^ 2) :=
    mul_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  rw [hdot, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hnonneg]

/-! ## Section 3: Block-Diagonal Unitary Matrices -/

/-- A unitary matrix `U` is block-diagonal with respect to a partition `P` of `Finset.univ` if
`U i j = 0` whenever `i` and `j` do not belong to a common part `S ∈ P.parts`. -/
@[expose]
def IsBlockUnitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : Finpartition (Finset.univ : Finset ι)) (U : Matrix ι ι ℂ) : Prop :=
  U ∈ Matrix.unitaryGroup ι ℂ ∧
    ∀ i j : ι, (¬ ∃ S ∈ P.parts, i ∈ S ∧ j ∈ S) → U i j = 0

/-- Definitional unfolding lemma for `Matrix.IsBlockUnitary`. -/
theorem isBlockUnitary_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : Finpartition (Finset.univ : Finset ι)) (U : Matrix ι ι ℂ) :
    IsBlockUnitary P U = (U ∈ Matrix.unitaryGroup ι ℂ ∧
      ∀ i j : ι, (¬ ∃ S ∈ P.parts, i ∈ S ∧ j ∈ S) → U i j = 0) := rfl

/-- Characterization of `Matrix.IsBlockUnitary`. -/
@[simp]
theorem isBlockUnitary_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Finpartition (Finset.univ : Finset ι)} {U : Matrix ι ι ℂ} :
    IsBlockUnitary P U ↔ U ∈ Matrix.unitaryGroup ι ℂ ∧
      ∀ i j : ι, (¬ ∃ S ∈ P.parts, i ∈ S ∧ j ∈ S) → U i j = 0 := Iff.rfl

private theorem eq_of_mem_parts_of_mem {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Finpartition (Finset.univ : Finset ι)} {S₁ S₂ : Finset ι}
    (hS₁ : S₁ ∈ P.parts) (hS₂ : S₂ ∈ P.parts) {i : ι} (hi₁ : i ∈ S₁) (hi₂ : i ∈ S₂) :
    S₁ = S₂ := by
  by_contra hne
  exact Finset.disjoint_left.mp (P.disjoint hS₁ hS₂ hne) hi₁ hi₂

private theorem isBlockUnitary_eq_zero_of_mem_of_notMem {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Finpartition (Finset.univ : Finset ι)} {U : Matrix ι ι ℂ} (hU : IsBlockUnitary P U)
    {S : Finset ι} (hS : S ∈ P.parts) {i j : ι} (hi : i ∈ S) (hj : j ∉ S) :
    U i j = 0 := by
  refine hU.2 i j ?_
  rintro ⟨S', hS', hi', hj'⟩
  exact hj (eq_of_mem_parts_of_mem hS hS' hi hi' ▸ hj')

private theorem isBlockUnitary_sum_block {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Finpartition (Finset.univ : Finset ι)} {U : Matrix ι ι ℂ} (hU : IsBlockUnitary P U)
    (u v : ι → ℂ) {S : Finset ι} (hS : S ∈ P.parts) :
    (∑ i ∈ S, u i * U.mulVec v i) =
      (fun x : ↥S ↦ u x.val) ⬝ᵥ (U.submatrix Subtype.val Subtype.val).mulVec (fun x : ↥S ↦ v x.val)
        := by
  have hcoe1 : (∑ a : ↥S, u a.val * U.mulVec v a.val) = ∑ i ∈ S, u i * U.mulVec v i :=
    Finset.sum_coe_sort S fun i ↦ u i * U.mulVec v i
  rw [← hcoe1]
  simp only [dotProduct, Matrix.mulVec, Matrix.submatrix_apply]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  congr 1
  have hcoe2 : (∑ j : ↥S, U a.val j.val * v j.val) = ∑ j ∈ S, U a.val j * v j :=
    Finset.sum_coe_sort S fun j ↦ U a.val j * v j
  rw [hcoe2]
  refine (Finset.sum_subset (Finset.subset_univ S) fun j _ hj ↦ ?_).symm
  simp [isBlockUnitary_eq_zero_of_mem_of_notMem hU hS a.property hj]

private theorem isBlockUnitary_submatrix_mem_unitaryGroup {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Finpartition (Finset.univ : Finset ι)} {U : Matrix ι ι ℂ} (hU : IsBlockUnitary P U)
    {S : Finset ι} (hS : S ∈ P.parts) :
    U.submatrix (Subtype.val : ↥S → ι) Subtype.val ∈ Matrix.unitaryGroup ↥S ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  ext a b
  simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.submatrix_apply, Matrix.one_apply]
  have hcoe : (∑ c : ↥S, star (U c.val a.val) * U c.val b.val) =
      ∑ k ∈ S, star (U k a.val) * U k b.val :=
    Finset.sum_coe_sort S fun k ↦ star (U k a.val) * U k b.val
  have hsum : (∑ c : ↥S, star (U c.val a.val) * U c.val b.val) =
      ∑ k : ι, star (U k a.val) * U k b.val := by
    rw [hcoe]
    refine Finset.sum_subset (Finset.subset_univ S) fun k _ hk ↦ ?_
    have hka : U k a.val = 0 := by
      refine hU.2 k a.val ?_
      rintro ⟨S', hS', hk', ha'⟩
      exact hk (eq_of_mem_parts_of_mem hS hS' a.property ha' ▸ hk')
    simp [hka]
  have hUU : (star U * U) a.val b.val = (1 : Matrix ι ι ℂ) a.val b.val :=
    congr_fun (congr_fun (Matrix.mem_unitaryGroup_iff'.mp hU.1) a.val) b.val
  simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply] at hUU
  rw [hsum, hUU]
  by_cases hab : a = b
  · subst hab; simp
  · have hval : a.val ≠ b.val := fun h ↦ hab (Subtype.ext h)
    simp [hab, hval]

/-- Upper bound for `‖u ⬝ᵥ U.mulVec v‖ ^ 2` when `U` is a block-diagonal unitary matrix with
respect to a partition `P` of `Finset.univ`. -/
theorem norm_sq_dotProduct_mulVec_le_of_isBlockUnitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : Finpartition (Finset.univ : Finset ι)) (u v : ι → ℂ) {U : Matrix ι ι ℂ}
    (hU : IsBlockUnitary P U) :
    ‖u ⬝ᵥ U.mulVec v‖ ^ 2 ≤
      (∑ S ∈ P.parts, Real.sqrt (∑ i ∈ S, ‖u i‖ ^ 2) * Real.sqrt (∑ i ∈ S, ‖v i‖ ^ 2)) ^ 2 := by
  have hsplit : u ⬝ᵥ U.mulVec v = ∑ S ∈ P.parts, ∑ i ∈ S, u i * U.mulVec v i := by
    simp only [dotProduct]
    conv_lhs => rw [← P.biUnion_parts]
    rw [Finset.sum_biUnion P.disjoint]
    simp only [id_eq]
  have hblock_le : ∀ S ∈ P.parts,
      ‖∑ i ∈ S, u i * U.mulVec v i‖ ≤
        Real.sqrt (∑ i ∈ S, ‖u i‖ ^ 2) * Real.sqrt (∑ i ∈ S, ‖v i‖ ^ 2) := by
    intro S hS
    rw [isBlockUnitary_sum_block hU u v hS]
    have hsq := norm_sq_dotProduct_mulVec_le_of_mem_unitaryGroup
      (fun x : ↥S ↦ u x.val) (fun x : ↥S ↦ v x.val)
      (isBlockUnitary_submatrix_mem_unitaryGroup hU hS)
    have hsumU : (∑ x : ↥S, ‖u x.val‖ ^ 2) = ∑ i ∈ S, ‖u i‖ ^ 2 :=
      Finset.sum_coe_sort S fun i ↦ ‖u i‖ ^ 2
    have hsumV : (∑ x : ↥S, ‖v x.val‖ ^ 2) = ∑ i ∈ S, ‖v i‖ ^ 2 :=
      Finset.sum_coe_sort S fun i ↦ ‖v i‖ ^ 2
    rw [hsumU, hsumV] at hsq
    rw [← Real.sqrt_mul (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    have hprod_nonneg : 0 ≤ (∑ i ∈ S, ‖u i‖ ^ 2) * (∑ i ∈ S, ‖v i‖ ^ 2) :=
      mul_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    nlinarith [norm_nonneg ((fun x : ↥S ↦ u x.val) ⬝ᵥ
      (U.submatrix Subtype.val Subtype.val).mulVec (fun x : ↥S ↦ v x.val)),
      Real.sqrt_nonneg ((∑ i ∈ S, ‖u i‖ ^ 2) * (∑ i ∈ S, ‖v i‖ ^ 2)), Real.sq_sqrt hprod_nonneg]
  have hle : ‖u ⬝ᵥ U.mulVec v‖ ≤
      ∑ S ∈ P.parts, Real.sqrt (∑ i ∈ S, ‖u i‖ ^ 2) * Real.sqrt (∑ i ∈ S, ‖v i‖ ^ 2) := by
    rw [hsplit]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum hblock_le)
  exact pow_le_pow_left₀ (norm_nonneg _) hle 2

/-- Existence of a block-diagonal unitary matrix with respect to a partition `P` of `Finset.univ`
attaining `‖u ⬝ᵥ U.mulVec v‖ ^ 2 =
(∑ S ∈ P.parts, Real.sqrt (∑ i ∈ S, ‖u i‖ ^ 2) * Real.sqrt (∑ i ∈ S, ‖v i‖ ^ 2)) ^ 2`. -/
theorem exists_isBlockUnitary_norm_sq_dotProduct_mulVec_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : Finpartition (Finset.univ : Finset ι)) (u v : ι → ℂ) :
    ∃ U : Matrix ι ι ℂ, IsBlockUnitary P U ∧
      ‖u ⬝ᵥ U.mulVec v‖ ^ 2 =
        (∑ S ∈ P.parts, Real.sqrt (∑ i ∈ S, ‖u i‖ ^ 2) * Real.sqrt (∑ i ∈ S, ‖v i‖ ^ 2)) ^ 2 := by
  let blockU (S : Finset ι) : Matrix ↥S ↥S ℂ :=
    Classical.choose (exists_mem_unitaryGroup_dotProduct_mulVec_eq
      (fun x : ↥S ↦ u x.val) (fun x : ↥S ↦ v x.val))
  have hblockSpec (S : Finset ι) :=
    Classical.choose_spec (exists_mem_unitaryGroup_dotProduct_mulVec_eq
      (fun x : ↥S ↦ u x.val) (fun x : ↥S ↦ v x.val))
  let U : Matrix ι ι ℂ := Matrix.of fun i j : ι ↦
    ∑ S ∈ P.parts, if hi : i ∈ S then if hj : j ∈ S then blockU S ⟨i, hi⟩ ⟨j, hj⟩ else 0 else 0
  have hU_entry : ∀ {S : Finset ι} (_ : S ∈ P.parts) {i j : ι} (hi : i ∈ S) (hj : j ∈ S),
      U i j = blockU S ⟨i, hi⟩ ⟨j, hj⟩ := by
    intro S hS i j hi hj
    simp only [U, Matrix.of_apply]
    rw [Finset.sum_eq_single S]
    · simp [hi, hj]
    · intro S' hS' hne
      have hni : i ∉ S' := fun hi' ↦ hne (eq_of_mem_parts_of_mem hS' hS hi' hi)
      simp [hni]
    · intro hnot
      exact (hnot hS).elim
  have hU_zero : ∀ i j : ι, (¬ ∃ S ∈ P.parts, i ∈ S ∧ j ∈ S) → U i j = 0 := by
    intro i j hno
    simp only [U, Matrix.of_apply]
    refine Finset.sum_eq_zero fun S hS ↦ ?_
    split_ifs with hi hj
    · exact (hno ⟨S, hS, hi, hj⟩).elim
    all_goals rfl
  have hU_off :
      ∀ {S : Finset ι} (_ : S ∈ P.parts) {a b : ι} (_ : a ∉ S) (_ : b ∈ S), U a b = 0 := by
    intro S hS a b ha hb
    refine hU_zero a b ?_
    rintro ⟨S', hS', ha', hb'⟩
    exact ha (eq_of_mem_parts_of_mem hS hS' hb hb' ▸ ha')
  have hexPart : ∀ a : ι, ∃ S ∈ P.parts, a ∈ S := fun a ↦ by
    have : a ∈ P.parts.biUnion id := by rw [P.biUnion_parts]; exact Finset.mem_univ a
    simpa using Finset.mem_biUnion.mp this
  have hU_unitary : U ∈ Matrix.unitaryGroup ι ℂ := by
    rw [Matrix.mem_unitaryGroup_iff']
    ext i j
    simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply]
    obtain ⟨Si, hSi, hiSi⟩ := hexPart i
    obtain ⟨Sj, hSj, hjSj⟩ := hexPart j
    by_cases hSij : Si = Sj
    · subst hSij
      have hsum : (∑ k : ι, star (U k i) * U k j) =
          ∑ c : ↥Si, star (blockU Si c ⟨i, hiSi⟩) * blockU Si c ⟨j, hjSj⟩ := by
        have hcongr : (∑ c : ↥Si, star (U c.val i) * U c.val j) =
            ∑ c : ↥Si, star (blockU Si c ⟨i, hiSi⟩) * blockU Si c ⟨j, hjSj⟩ := by
          refine Finset.sum_congr rfl fun c _ ↦ ?_
          rw [hU_entry hSi c.property hiSi, hU_entry hSi c.property hjSj]
        rw [← hcongr, Finset.sum_coe_sort Si fun k ↦ star (U k i) * U k j]
        symm
        refine Finset.sum_subset (Finset.subset_univ Si) fun k _ hk ↦ ?_
        simp [Or.inl (hU_off hSi hk hiSi)]
      have hsub : (star (blockU Si) * blockU Si) ⟨i, hiSi⟩ ⟨j, hjSj⟩ =
          (1 : Matrix ↥Si ↥Si ℂ) ⟨i, hiSi⟩ ⟨j, hjSj⟩ :=
        congr_fun (congr_fun (Matrix.mem_unitaryGroup_iff'.mp (hblockSpec Si).1) ⟨i, hiSi⟩)
          ⟨j, hjSj⟩
      simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply] at hsub
      rw [hsum, hsub]
      by_cases hij : i = j
      · subst hij; simp
      · have hne : (⟨i, hiSi⟩ : ↥Si) ≠ ⟨j, hjSj⟩ := fun h ↦ hij (congr_arg Subtype.val h)
        simp [hij, hne]
    · have hij : i ≠ j := fun h ↦ hSij (eq_of_mem_parts_of_mem hSi hSj hiSi (h ▸ hjSj))
      rw [ite_eq_right_iff.mpr fun h ↦ (hij h).elim]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      by_cases hkSi : k ∈ Si
      · have hkSj : k ∉ Sj := fun hkSj ↦ hSij (eq_of_mem_parts_of_mem hSi hSj hkSi hkSj)
        simp [Or.inr (hU_off hSj hkSj hjSj)]
      · simp [Or.inl (hU_off hSi hkSi hiSi)]
  have hBlock : IsBlockUnitary P U := ⟨hU_unitary, hU_zero⟩
  refine ⟨U, hBlock, ?_⟩
  have hdot : u ⬝ᵥ U.mulVec v =
      ((∑ S ∈ P.parts,
        Real.sqrt (∑ i ∈ S, ‖u i‖ ^ 2) * Real.sqrt (∑ i ∈ S, ‖v i‖ ^ 2) : ℝ) : ℂ) := by
    simp only [dotProduct]
    conv_lhs => rw [← P.biUnion_parts]
    rw [Finset.sum_biUnion P.disjoint, Complex.ofReal_sum]
    simp only [id_eq]
    refine Finset.sum_congr rfl fun S hS ↦ ?_
    rw [isBlockUnitary_sum_block hBlock u v hS]
    have hsubEq : U.submatrix (Subtype.val : ↥S → ι) Subtype.val = blockU S := by
      ext a b
      exact hU_entry hS a.property b.property
    rw [hsubEq, (hblockSpec S).2]
    congr 1
    rw [Finset.sum_coe_sort S fun i ↦ ‖u i‖ ^ 2, Finset.sum_coe_sort S fun i ↦ ‖v i‖ ^ 2,
      Real.sqrt_mul (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  have hnonneg : 0 ≤ ∑ S ∈ P.parts,
      Real.sqrt (∑ i ∈ S, ‖u i‖ ^ 2) * Real.sqrt (∑ i ∈ S, ‖v i‖ ^ 2) :=
    Finset.sum_nonneg fun _ _ ↦ mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  rw [hdot, Complex.norm_real, Real.norm_of_nonneg hnonneg]

end Matrix
