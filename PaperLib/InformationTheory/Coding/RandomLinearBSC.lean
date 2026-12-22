module

public import PaperLib.InformationTheory.Coding.CoveringRate
public import PaperLib.InformationTheory.Coding.GallagerEnsemble
public import PaperLib.InformationTheory.Coding.SpherePacking
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import TauCeti.InformationTheory.Coding.Matrix
public import TauCeti.InformationTheory.Hamming

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import TauCeti.InformationTheory.Coding.Elementary.MinimumDistance

/-!
# Elias Random Linear Coding Theorem for the Binary Symmetric Channel

This module proves Elias's random linear coding theorem for the binary symmetric channel
$\mathrm{BSC}(p)$ with crossover probability $p \in (0, 1/2)$ using uniform random binary
parity-check matrices and minimum-weight coset-leader decoding:

1. **Bernoulli product weights and Chernoff tail bound**: exact unit normalization of the BSC
   noise distribution on $\mathbb{F}_2^n$ (`sum_hammingNorm_bernoulli_weight_eq_one`), the
   strictly sub-unit Chernoff base $\beta(p, \delta) \in (0, 1)$ (`bscChernoffBase_mem_Ioo`),
   and the exponential upper-tail bound on words of weight exceeding $(p + \delta) n$
   (`sum_bscProb_hammingNorm_gt_le`).
2. **Exact linear-equation counts for random finite-field matrices**: exact cardinalities of the
   fibers $\{P \in F^{\rho \times \iota} : y^{\mathsf{T}} P = 0\}$ and
   $\{P \in F^{\rho \times \iota} : P u = 0\}$ for nonzero vectors
   (`natCard_matrix_vecMul_eq_zero`, `natCard_matrix_mulVec_eq_zero`) and the rank-deficiency
   counting upper bound `natCard_matrix_rank_lt_le`.
3. **Elias's coding theorem for the BSC**: for every $p \in (0, 1/2)$ and $\varepsilon > 0$,
   there exist $\eta > 0$ and $N_0 \in \mathbb{N}$ such that for every blocklength $n \ge N_0$
   there is a full-rank parity-check matrix $P \in \mathbb{F}_2^{m \times n}$ with
   $m < n (H_2(p) + \varepsilon)$ (rate $k/n > 1 - H_2(p) - \varepsilon$) whose coset-leader
   decoding error probability on $\mathrm{BSC}(p)$ is strictly less than $2^{-n\eta}$
   (`exists_parityCheckMatrix_bscCosetLeader_error_lt`,
   `exists_linearCode_bscCosetLeader_error_lt`), together with a concrete witness on the
   $[3, 1, 3]_2$ repetition code (`exists_parityCheckMatrix_repetition_fin_three_bscCosetLeader`).

## Main declarations
* `InformationTheory.sum_hammingNorm_bernoulli_weight_eq_one`,
  `InformationTheory.bscChernoffBase_mem_Ioo`,
  `InformationTheory.sum_bscProb_hammingNorm_gt_le`.
* `InformationTheory.natCard_matrix_vecMul_eq_zero`,
  `InformationTheory.natCard_matrix_mulVec_eq_zero`,
  `InformationTheory.natCard_matrix_rank_lt_le`.
* `InformationTheory.exists_parityCheckMatrix_bscCosetLeader_error_lt`,
  `InformationTheory.exists_linearCode_bscCosetLeader_error_lt`,
  `InformationTheory.exists_parityCheckMatrix_repetition_fin_three_bscCosetLeader`.

## References

* Chunxuan Ye, Prakash Narayan, *Secret Key and Private Key Constructions for Simple
  Multiterminal Source Models*, arXiv:1008.2122 (2010) (source licensed under CC BY 3.0).
-/

public section

open Filter Finset Function Matrix Set TauCeti
open scoped Topology

namespace InformationTheory

/-! ### 1. Bernoulli Product Weights and Chernoff Upper-Tail Bound -/

section ChernoffTail

private noncomputable def bscNoiseWeight {n : ℕ} (p : ℝ) (v : Fin n → ZMod 2) : ℝ :=
  p ^ hammingNorm v * (1 - p) ^ (n - hammingNorm v)

private lemma bscNoiseWeight_nonneg {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (v : Fin n → ZMod 2) : 0 ≤ bscNoiseWeight p v := by
  dsimp [bscNoiseWeight]
  exact mul_nonneg (pow_nonneg hp0 _) (pow_nonneg (sub_nonneg.mpr hp1) _)

private lemma sum_prod_ite_zmod2 (n : ℕ) (a b : ℝ) :
    ∑ v : Fin n → ZMod 2, ∏ i : Fin n, (if v i = 0 then a else b) = (a + b) ^ n := by
  have hps : ∏ _i : Fin n, ∑ x : ZMod 2, (if x = 0 then a else b) =
      ∑ v : Fin n → ZMod 2, ∏ i : Fin n, (if v i = 0 then a else b) := by
    simpa using (Fintype.prod_sum (fun (_ : Fin n) (x : ZMod 2) ↦ if x = 0 then a else b))
  rw [← hps, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1
  have hsum : ∑ x : ZMod 2, (if x = 0 then a else b) = a + b := by
    have h01 : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
    rw [h01, Finset.sum_insert (by decide : (0 : ZMod 2) ∉ ({1} : Finset (ZMod 2))),
      Finset.sum_singleton]
    simp
  exact hsum

/-- Normalization identity for independent Bernoulli weights on `Fin n → ZMod 2`:
`∑ v, p ^ hammingNorm v * (1 - p) ^ (n - hammingNorm v) = 1`. -/
theorem sum_hammingNorm_bernoulli_weight_eq_one (n : ℕ) (p : ℝ) :
    ∑ v : Fin n → ZMod 2, p ^ hammingNorm v * (1 - p) ^ (n - hammingNorm v) = 1 := by
  have hterm : ∀ v : Fin n → ZMod 2,
      p ^ hammingNorm v * (1 - p) ^ (n - hammingNorm v) =
        ∏ i : Fin n, (if v i = 0 then 1 - p else p) := fun v ↦ by
    rw [TauCeti.prod_ite_eq_zero_eq_pow_mul_pow_hammingNorm v (1 - p) p, Fintype.card_fin,
      mul_comm]
  simp_rw [hterm, sum_prod_ite_zmod2]
  rw [sub_add_cancel, one_pow]

/-- For `0 < p`, `0 < δ`, and `p + δ < 1`, the Chernoff exponent base
`(p / (p + δ)) ^ (p + δ) * ((1 - p) / (1 - p - δ)) ^ (1 - p - δ)` lies strictly in `(0, 1)`. -/
theorem bscChernoffBase_mem_Ioo {p δ : ℝ} (hp0 : 0 < p) (hδ0 : 0 < δ) (hpδ1 : p + δ < 1) :
    (p / (p + δ)) ^ (p + δ) * ((1 - p) / (1 - p - δ)) ^ (1 - p - δ) ∈ Set.Ioo (0 : ℝ) 1 := by
  set q : ℝ := p + δ
  have hq0 : 0 < q := by linarith
  have hq1 : 0 < 1 - q := by linarith
  have hp1 : 0 < 1 - p := by linarith
  have h1q_eq : 1 - p - δ = 1 - q := by ring
  rw [h1q_eq]
  have hpos : 0 < (p / q) ^ q * ((1 - p) / (1 - q)) ^ (1 - q) :=
    mul_pos (Real.rpow_pos_of_pos (div_pos hp0 hq0) q)
      (Real.rpow_pos_of_pos (div_pos hp1 hq1) (1 - q))
  refine ⟨hpos, ?_⟩
  rw [← Real.exp_log hpos, Real.exp_lt_one_iff,
    Real.log_mul (Real.rpow_pos_of_pos (div_pos hp0 hq0) q).ne'
      (Real.rpow_pos_of_pos (div_pos hp1 hq1) (1 - q)).ne',
    Real.log_rpow (div_pos hp0 hq0), Real.log_rpow (div_pos hp1 hq1)]
  have hne1 : p / q ≠ 1 := by
    rw [ne_eq, div_eq_one_iff_eq hq0.ne']; linarith
  have hne2 : (1 - p) / (1 - q) ≠ 1 := by
    rw [ne_eq, div_eq_one_iff_eq hq1.ne']; linarith
  have hlog1 : Real.log (p / q) < p / q - 1 :=
    Real.log_lt_sub_one_of_pos (div_pos hp0 hq0) hne1
  have hlog2 : Real.log ((1 - p) / (1 - q)) < (1 - p) / (1 - q) - 1 :=
    Real.log_lt_sub_one_of_pos (div_pos hp1 hq1) hne2
  have hm1 : q * Real.log (p / q) < q * (p / q - 1) := mul_lt_mul_of_pos_left hlog1 hq0
  have hm2 : (1 - q) * Real.log ((1 - p) / (1 - q)) < (1 - q) * ((1 - p) / (1 - q) - 1) :=
    mul_lt_mul_of_pos_left hlog2 hq1
  have hlin : q * (p / q - 1) + (1 - q) * ((1 - p) / (1 - q) - 1) = 0 := by
    field_simp [hq0.ne', hq1.ne']; ring
  linarith

/-- **Chernoff upper-tail bound for binary Hamming weight**: for `0 < p`, `0 < δ`, `p + δ < 1`,
and any blocklength `n`, the BSC probability that a binary word `v : Fin n → ZMod 2` has weight
strictly exceeding `(p + δ) * n` is bounded above by `β ^ n` where
`β = (p / (p + δ)) ^ (p + δ) * ((1 - p) / (1 - p - δ)) ^ (1 - p - δ)`. -/
theorem sum_bscProb_hammingNorm_gt_le {p δ : ℝ} (hp0 : 0 < p) (hδ0 : 0 < δ) (hpδ1 : p + δ < 1)
    (n : ℕ) :
    ∑ v : Fin n → ZMod 2,
      (if (p + δ) * (n : ℝ) < (hammingNorm v : ℝ) then
        p ^ hammingNorm v * (1 - p) ^ (n - hammingNorm v)
      else 0) ≤
      ((p / (p + δ)) ^ (p + δ) * ((1 - p) / (1 - p - δ)) ^ (1 - p - δ)) ^ n := by
  set q : ℝ := p + δ
  have hq0 : 0 < q := by linarith
  have hq1 : 0 < 1 - q := by linarith
  have hp1_pos : 0 < 1 - p := by linarith
  have hp_le_one : p ≤ 1 := by linarith
  have h1q_eq : 1 - p - δ = 1 - q := by ring
  rw [h1q_eq]
  set lam : ℝ := (q * (1 - p)) / (p * (1 - q))
  have hlam_pos : 0 < lam := by positivity
  have hlam_gt_one : 1 < lam := by
    rw [one_lt_div (mul_pos hp0 hq1)]
    nlinarith
  have hmgf_base : 1 - p + lam * p = (1 - p) / (1 - q) := by
    dsimp [lam]; field_simp [hp0.ne', hq1.ne']; ring
  have hbeta_eq : (lam ^ (-q) * (1 - p + lam * p)) ^ n =
      ((p / q) ^ q * ((1 - p) / (1 - q)) ^ (1 - q)) ^ n := by
    congr 1
    have hlam_pow : lam ^ (-q) = (p / q) ^ q * ((1 - q) / (1 - p)) ^ q := by
      have hinv : lam⁻¹ = (p / q) * ((1 - q) / (1 - p)) := by
        dsimp [lam]; field_simp [hp0.ne', hq0.ne', hp1_pos.ne', hq1.ne']
      rw [Real.rpow_neg hlam_pos.le, ← Real.inv_rpow hlam_pos.le, hinv,
        Real.mul_rpow (div_nonneg hp0.le hq0.le) (div_nonneg hq1.le hp1_pos.le)]
    rw [hlam_pow, hmgf_base, mul_assoc]
    congr 1
    set r : ℝ := (1 - p) / (1 - q)
    have hr_pos : 0 < r := div_pos hp1_pos hq1
    have h1q_div : (1 - q) / (1 - p) = r⁻¹ := by
      dsimp [r]; field_simp [hp1_pos.ne', hq1.ne']
    rw [h1q_div, Real.inv_rpow hr_pos.le, ← Real.rpow_neg hr_pos.le]
    calc r ^ (-q) * r = r ^ (-q) * r ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = r ^ (-q + 1) := (Real.rpow_add hr_pos _ _).symm
      _ = r ^ (1 - q) := by congr 1; ring
  have hsum_mgf : ∑ v : Fin n → ZMod 2,
      (lam ^ (-q)) ^ n *
        (lam ^ hammingNorm v * (p ^ hammingNorm v * (1 - p) ^ (n - hammingNorm v))) =
      (lam ^ (-q) * (1 - p + lam * p)) ^ n := by
    have hterm : ∀ v : Fin n → ZMod 2,
        lam ^ hammingNorm v * (p ^ hammingNorm v * (1 - p) ^ (n - hammingNorm v)) =
          ∏ i : Fin n, (if v i = 0 then 1 - p else lam * p) := fun v ↦ by
      rw [TauCeti.prod_ite_eq_zero_eq_pow_mul_pow_hammingNorm v (1 - p) (lam * p),
        Fintype.card_fin, mul_pow]
      ring
    simp_rw [← Finset.mul_sum, hterm, sum_prod_ite_zmod2, mul_pow]
  rw [← hbeta_eq, ← hsum_mgf]
  refine Finset.sum_le_sum fun v _ ↦ ?_
  by_cases hgt : q * (n : ℝ) < (hammingNorm v : ℝ)
  · simp only [hgt, ↓reduceIte]
    have hpow_ge : 1 ≤ (lam ^ (-q)) ^ n * lam ^ hammingNorm v := by
      rw [← Real.rpow_natCast (lam ^ (-q)), ← Real.rpow_mul hlam_pos.le,
        ← Real.rpow_natCast lam, ← Real.rpow_add hlam_pos]
      exact Real.one_le_rpow hlam_gt_one.le (by linarith)
    have hw_nn : 0 ≤ p ^ hammingNorm v * (1 - p) ^ (n - hammingNorm v) :=
      bscNoiseWeight_nonneg hp0.le hp_le_one v
    calc p ^ hammingNorm v * (1 - p) ^ (n - hammingNorm v)
        = 1 * (p ^ hammingNorm v * (1 - p) ^ (n - hammingNorm v)) := (one_mul _).symm
      _ ≤ ((lam ^ (-q)) ^ n * lam ^ hammingNorm v) *
            (p ^ hammingNorm v * (1 - p) ^ (n - hammingNorm v)) :=
          mul_le_mul_of_nonneg_right hpow_ge hw_nn
      _ = (lam ^ (-q)) ^ n *
            (lam ^ hammingNorm v * (p ^ hammingNorm v * (1 - p) ^ (n - hammingNorm v))) := by
          ring
  · simp only [hgt, ↓reduceIte]
    positivity

end ChernoffTail

/-! ### 2. Linear-Equation and Rank-Deficiency Counts for Finite-Field Matrices -/

section MatrixCounts

variable {F ρ ι : Type*} [Field F] [Fintype F] [Fintype ρ] [Fintype ι]

/-- For a nonzero row vector `y : ρ → F`, the number of matrices `P : Matrix ρ ι F` satisfying
`y ᵥ* P = 0` equals `|F| ^ ((|ρ| - 1) * |ι|)`. -/
theorem natCard_matrix_vecMul_eq_zero {y : ρ → F} (hy : y ≠ 0) :
    Nat.card {P : Matrix ρ ι F // y ᵥ* P = 0} =
      Fintype.card F ^ ((Fintype.card ρ - 1) * Fintype.card ι) := by
  classical
  have hex : ∃ i₀ : ρ, y i₀ ≠ 0 := Function.ne_iff.mp hy
  obtain ⟨i₀, hi₀⟩ := hex
  let rest := {i : ρ // i ≠ i₀}
  have hrest_card : Fintype.card rest = Fintype.card ρ - 1 := by
    have hc := Fintype.card_subtype_compl (fun i : ρ ↦ i = i₀)
    simp only [Fintype.card_unique] at hc
    exact hc
  let e : {P : Matrix ρ ι F // y ᵥ* P = 0} ≃ (rest → ι → F) :=
    { toFun := fun P r j ↦ P.val r.val j
      invFun := fun Q ↦
        ⟨Matrix.of fun i j ↦
            if h : i = i₀ then -(y i₀)⁻¹ * ∑ r : rest, y r.val * Q r j else Q ⟨i, h⟩ j,
          by
            ext j
            simp only [Matrix.vecMul, dotProduct, Matrix.of_apply, Pi.zero_apply]
            have hsplit : ∑ i : ρ, y i *
                (if h : i = i₀ then -(y i₀)⁻¹ * ∑ r : rest, y r.val * Q r j else Q ⟨i, h⟩ j) =
                y i₀ * (-(y i₀)⁻¹ * ∑ r : rest, y r.val * Q r j) +
                  ∑ r : rest, y r.val * Q r j := by
              rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀),
                dite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
              congr 1
              refine (Finset.sum_bij (fun (r : rest) _ ↦ r.val)
                (fun r _ ↦ Finset.mem_erase.mpr ⟨r.property, Finset.mem_univ _⟩)
                (fun _ _ _ _ h ↦ Subtype.ext h)
                (fun i hi ↦ ⟨⟨i, (Finset.mem_erase.mp hi).1⟩, Finset.mem_univ _, rfl⟩)
                (fun r _ ↦ ?_)).symm
              rw [dite_eq_right r.property]
            rw [hsplit]
            have hcancel : y i₀ * (-(y i₀)⁻¹ * ∑ r : rest, y r.val * Q r j) =
                -∑ r : rest, y r.val * Q r j := by
              calc y i₀ * (-(y i₀)⁻¹ * ∑ r : rest, y r.val * Q r j)
                  = -(y i₀ * (y i₀)⁻¹) * ∑ r : rest, y r.val * Q r j := by ring
                _ = -1 * ∑ r : rest, y r.val * Q r j := by rw [mul_inv_cancel₀ hi₀]
                _ = -∑ r : rest, y r.val * Q r j := by ring
            rw [hcancel, neg_add_cancel]⟩
      left_inv := fun P ↦ by
        ext i j
        change (if h : i = i₀ then -(y i₀)⁻¹ * ∑ r : rest, y r.val * P.val r.val j
          else P.val (⟨i, h⟩ : rest).val j) = P.val i j
        by_cases h : i = i₀
        · subst h
          rw [dite_eq_left_iff.mpr (fun hne ↦ absurd rfl hne)]
          have hrow : y i * P.val i j + ∑ r : rest, y r.val * P.val r.val j = 0 := by
            have hj := congrFun P.property j
            simp only [Matrix.vecMul, dotProduct, Pi.zero_apply] at hj
            rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)] at hj
            have hrest_eq : ∑ x ∈ Finset.univ.erase i, y x * P.val x j =
                ∑ r : rest, y r.val * P.val r.val j :=
              (Finset.sum_bij (fun (r : rest) _ ↦ r.val)
                (fun r _ ↦ Finset.mem_erase.mpr ⟨r.property, Finset.mem_univ _⟩)
                (fun _ _ _ _ heq ↦ Subtype.ext heq)
                (fun k hk ↦ ⟨⟨k, (Finset.mem_erase.mp hk).1⟩, Finset.mem_univ _, rfl⟩)
                (fun _ _ ↦ rfl)).symm
            rw [hrest_eq] at hj
            exact hj
          have hsolve : ∑ r : rest, y r.val * P.val r.val j = -(y i * P.val i j) :=
            eq_neg_of_add_eq_zero_right hrow
          rw [hsolve]
          calc -(y i)⁻¹ * -(y i * P.val i j) = ((y i)⁻¹ * y i) * P.val i j := by ring
            _ = P.val i j := by rw [inv_mul_cancel₀ hi₀, one_mul]
        · rw [dite_eq_right h]
      right_inv := fun Q ↦ by
        ext r j
        change (if h : r.val = i₀ then -(y i₀)⁻¹ * ∑ s : rest, y s.val * Q s j
          else Q ⟨r.val, h⟩ j) = Q r j
        rw [dite_eq_right r.property] }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fun, hrest_card,
    ← pow_mul, mul_comm]

/-- For a nonzero column vector `u : ι → F`, the number of matrices `P : Matrix ρ ι F` satisfying
`P *ᵥ u = 0` equals `|F| ^ (|ρ| * (|ι| - 1))`. -/
theorem natCard_matrix_mulVec_eq_zero {u : ι → F} (hu : u ≠ 0) :
    Nat.card {P : Matrix ρ ι F // P *ᵥ u = 0} =
      Fintype.card F ^ (Fintype.card ρ * (Fintype.card ι - 1)) := by
  have et : {P : Matrix ρ ι F // P *ᵥ u = 0} ≃ {Q : Matrix ι ρ F // u ᵥ* Q = 0} :=
    { toFun := fun P ↦ ⟨P.valᵀ, by rw [Matrix.vecMul_transpose]; exact P.property⟩
      invFun := fun Q ↦ ⟨Q.valᵀ, by rw [← Matrix.vecMul_transpose]; exact Q.property⟩
      left_inv := fun P ↦ Subtype.ext (Matrix.transpose_transpose P.val)
      right_inv := fun Q ↦ Subtype.ext (Matrix.transpose_transpose Q.val) }
  rw [Nat.card_congr et, natCard_matrix_vecMul_eq_zero hu, mul_comm]

end MatrixCounts

section MatrixRankCount

/-- For finite dimensions `m, n : ℕ`, the number of matrices `P : Matrix (Fin m) (Fin n) F` of
rank strictly less than `m` is at most `(|F| ^ m - 1) * |F| ^ ((m - 1) * n)`. -/
theorem natCard_matrix_rank_lt_le (F : Type*) [Field F] [Fintype F] (m n : ℕ) :
    Nat.card {P : Matrix (Fin m) (Fin n) F // P.rank < m} ≤
      (Fintype.card F ^ m - 1) * Fintype.card F ^ ((m - 1) * n) := by
  classical
  have hiff : ∀ P : Matrix (Fin m) (Fin n) F,
      P.rank < m ↔ ∃ y : Fin m → F, y ≠ 0 ∧ y ᵥ* P = 0 := by
    intro P
    have htr : Pᵀ.rank = P.rank := Matrix.rank_transpose P
    have hrn := LinearMap.finrank_range_add_finrank_ker Pᵀ.mulVecLin
    rw [Module.finrank_pi, Fintype.card_fin] at hrn
    have hrange : Module.finrank F (LinearMap.range Pᵀ.mulVecLin) = P.rank := by
      rw [Matrix.finrank_range_mulVecLin, htr]
    rw [hrange] at hrn
    constructor
    · intro hlt
      have hpos : 0 < Module.finrank F (LinearMap.ker Pᵀ.mulVecLin) := by omega
      have hne : LinearMap.ker Pᵀ.mulVecLin ≠ ⊥ := fun hbot ↦ by
        rw [hbot, finrank_bot] at hpos; exact lt_irrefl 0 hpos
      obtain ⟨y, hyK, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
      refine ⟨y, hy0, ?_⟩
      rw [← Matrix.mulVec_transpose]
      exact LinearMap.mem_ker.mp hyK
    · rintro ⟨y, hy0, hyP⟩
      have hyK : y ∈ LinearMap.ker Pᵀ.mulVecLin := by
        rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_transpose]
        exact hyP
      have hpos : 0 < Module.finrank F (LinearMap.ker Pᵀ.mulVecLin) :=
        Module.finrank_pos_iff_exists_ne_zero.mpr
          ⟨⟨y, hyK⟩, fun h0 ↦ hy0 (congrArg Subtype.val h0)⟩
      omega
  let Y : Finset (Fin m → F) := Finset.univ.erase 0
  have hsub : Finset.univ.filter (fun P : Matrix (Fin m) (Fin n) F ↦ P.rank < m) ⊆
      Y.biUnion fun y ↦ Finset.univ.filter (fun P : Matrix (Fin m) (Fin n) F ↦ y ᵥ* P = 0) := by
    intro P hP
    obtain ⟨y, hy0, hyP⟩ := (hiff P).mp (Finset.mem_filter.mp hP).2
    exact Finset.mem_biUnion.mpr
      ⟨y, Finset.mem_erase.mpr ⟨hy0, Finset.mem_univ y⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ P, hyP⟩⟩
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  calc #(Finset.univ.filter fun P : Matrix (Fin m) (Fin n) F ↦ P.rank < m)
      ≤ #(Y.biUnion fun y ↦ Finset.univ.filter fun P : Matrix (Fin m) (Fin n) F ↦ y ᵥ* P = 0) :=
        Finset.card_le_card hsub
    _ ≤ ∑ y ∈ Y, #(Finset.univ.filter fun P : Matrix (Fin m) (Fin n) F ↦ y ᵥ* P = 0) :=
        Finset.card_biUnion_le
    _ = ∑ _y ∈ Y, Fintype.card F ^ ((m - 1) * n) := by
        refine Finset.sum_congr rfl fun y hy ↦ ?_
        have hy0 : y ≠ 0 := (Finset.mem_erase.mp hy).1
        have hc := natCard_matrix_vecMul_eq_zero (ι := Fin n) hy0
        rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Fintype.card_fin,
          Fintype.card_fin] at hc
        exact hc
    _ = (Fintype.card F ^ m - 1) * Fintype.card F ^ ((m - 1) * n) := by
        rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
          Fintype.card_fun, Fintype.card_fin, smul_eq_mul]

end MatrixRankCount

/-! ### 3. Elias Random Linear Coding Theorem on the Binary Symmetric Channel -/

section EliasTheorem

private def badWord {m n : ℕ} (P : Matrix (Fin m) (Fin n) (ZMod 2)) (r : ℕ)
    (v : Fin n → ZMod 2) : Prop :=
  r < hammingNorm v ∨ ∃ v' : Fin n → ZMod 2, v' ≠ v ∧ hammingNorm v' ≤ r ∧ P *ᵥ (v' - v) = 0

private lemma badWord_of_cosetLeader_ne {m n : ℕ} (P : Matrix (Fin m) (Fin n) (ZMod 2)) (r : ℕ)
    {dec : ((Fin n → ZMod 2) ⧸ P.checkedBy) → (Fin n → ZMod 2)}
    (hdec : ∀ u, Submodule.Quotient.mk (dec u) = u ∧ P.checkedBy.IsCosetLeader (dec u))
    {v : Fin n → ZMod 2} (herr : dec (Submodule.Quotient.mk v) ≠ v) :
    badWord P r v := by
  by_cases hwt : r < hammingNorm v
  · exact Or.inl hwt
  · push Not at hwt
    right
    set v' : Fin n → ZMod 2 := dec (Submodule.Quotient.mk v)
    obtain ⟨hmk, hcl⟩ := hdec (Submodule.Quotient.mk v)
    have hsub_mem : v - v' ∈ P.checkedBy := (Submodule.Quotient.eq P.checkedBy).mp hmk.symm
    have hsub_mem' : v' - v ∈ P.checkedBy := (Submodule.Quotient.eq P.checkedBy).mp hmk
    have hle_wt : hammingNorm v' ≤ hammingNorm v := by
      have h1 := (TauCeti.LinearCode.isCosetLeader_iff.mp hcl) (v - v') hsub_mem
      have hsum : v' + (v - v') = v := add_sub_cancel v' v
      rwa [hsum] at h1
    exact ⟨v', herr, hle_wt.trans hwt, Matrix.mem_checkedBy_iff.mp hsub_mem'⟩

private noncomputable def errUpper {m n : ℕ} (P : Matrix (Fin m) (Fin n) (ZMod 2)) (r : ℕ)
    (p : ℝ) : ℝ := by
  classical
  exact ∑ v : Fin n → ZMod 2, if badWord P r v then bscNoiseWeight p v else 0

private lemma errUpper_nonneg {m n : ℕ} (P : Matrix (Fin m) (Fin n) (ZMod 2)) (r : ℕ)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : 0 ≤ errUpper P r p := by
  classical
  rw [errUpper]
  refine Finset.sum_nonneg fun v _ ↦ ?_
  split_ifs
  · exact bscNoiseWeight_nonneg hp0 hp1 v
  · exact le_rfl

private lemma cosetLeader_error_le_errUpper {m n : ℕ} (P : Matrix (Fin m) (Fin n) (ZMod 2))
    (r : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {dec : ((Fin n → ZMod 2) ⧸ P.checkedBy) → (Fin n → ZMod 2)}
    (hdec : ∀ u, Submodule.Quotient.mk (dec u) = u ∧ P.checkedBy.IsCosetLeader (dec u)) :
    ∑ v : Fin n → ZMod 2,
      (if dec (Submodule.Quotient.mk v) ≠ v then
        p ^ hammingNorm v * (1 - p) ^ (n - hammingNorm v)
      else 0) ≤ errUpper P r p := by
  classical
  rw [errUpper]
  refine Finset.sum_le_sum fun v _ ↦ ?_
  by_cases herr : dec (Submodule.Quotient.mk v) ≠ v
  · have hbw : badWord P r v := badWord_of_cosetLeader_ne P r hdec herr
    have hif1 : (if dec (Submodule.Quotient.mk v) ≠ v then
        p ^ hammingNorm v * (1 - p) ^ (n - hammingNorm v) else 0) = bscNoiseWeight p v := by
      rw [ite_eq_left herr]; rfl
    have hif2 : (if badWord P r v then bscNoiseWeight p v else 0) = bscNoiseWeight p v :=
      ite_eq_left hbw
    rw [hif1, hif2]
  · rw [ite_eq_right herr]
    split_ifs
    · exact bscNoiseWeight_nonneg hp0 hp1 v
    · exact le_rfl

private lemma card_matrix_zmod2 (m n : ℕ) :
    (Fintype.card (Matrix (Fin m) (Fin n) (ZMod 2)) : ℝ) = (2 : ℝ) ^ (m * n) := by
  have hc : Fintype.card (Matrix (Fin m) (Fin n) (ZMod 2)) = 2 ^ (m * n) := by
    rw [Fintype.card_congr (Matrix.of : (Fin m → Fin n → ZMod 2) ≃ _).symm, Fintype.card_fun,
      Fintype.card_fun, ZMod.card, Fintype.card_fin, Fintype.card_fin, ← pow_mul, mul_comm]
  exact_mod_cast hc

private lemma sum_errUpper_le {m n : ℕ} {p δ : ℝ} (hp0 : 0 < p) (hδ0 : 0 < δ)
    (hpδ1 : p + δ < 1) :
    ∑ P : Matrix (Fin m) (Fin n) (ZMod 2), errUpper P ⌊(p + δ) * (n : ℝ)⌋₊ p ≤
      (2 : ℝ) ^ (m * n) *
        (((p / (p + δ)) ^ (p + δ) * ((1 - p) / (1 - p - δ)) ^ (1 - p - δ)) ^ n +
          (hammingBallVolume 2 n ⌊(p + δ) * (n : ℝ)⌋₊ : ℝ) / (2 : ℝ) ^ m) := by
  classical
  set r : ℕ := ⌊(p + δ) * (n : ℝ)⌋₊
  have hp1 : p ≤ 1 := by linarith
  have hterm_le : ∀ (P : Matrix (Fin m) (Fin n) (ZMod 2)) (v : Fin n → ZMod 2),
      (if badWord P r v then bscNoiseWeight p v else 0) ≤
        (if r < hammingNorm v then bscNoiseWeight p v else 0) +
          bscNoiseWeight p v *
            ∑ v' ∈ Finset.univ.filter (fun v' : Fin n → ZMod 2 ↦ v' ≠ v ∧ hammingNorm v' ≤ r),
              (if P *ᵥ (v' - v) = 0 then (1 : ℝ) else 0) := by
    intro P v
    have hw_nn : 0 ≤ bscNoiseWeight p v := bscNoiseWeight_nonneg hp0.le hp1 v
    by_cases hbad : badWord P r v
    · simp only [hbad, ↓reduceIte]
      rcases hbad with hwt | ⟨v₀, hv₀_ne, hv₀_r, hv₀_ker⟩
      · simp only [hwt, ↓reduceIte]
        have hsum_nn : 0 ≤ bscNoiseWeight p v *
            ∑ v' ∈ Finset.univ.filter (fun v' : Fin n → ZMod 2 ↦ v' ≠ v ∧ hammingNorm v' ≤ r),
              (if P *ᵥ (v' - v) = 0 then (1 : ℝ) else 0) :=
          mul_nonneg hw_nn (Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num)
        linarith
      · have hfirst_nn : 0 ≤ (if r < hammingNorm v then bscNoiseWeight p v else 0) := by
          split_ifs
          · exact hw_nn
          · exact le_rfl
        have hv₀_mem : v₀ ∈
            Finset.univ.filter (fun v' : Fin n → ZMod 2 ↦ v' ≠ v ∧ hammingNorm v' ≤ r) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ v₀, hv₀_ne, hv₀_r⟩
        have h1_le : (1 : ℝ) ≤
            ∑ v' ∈ Finset.univ.filter (fun v' : Fin n → ZMod 2 ↦ v' ≠ v ∧ hammingNorm v' ≤ r),
              (if P *ᵥ (v' - v) = 0 then (1 : ℝ) else 0) := by
          have hs := Finset.single_le_sum
            (f := fun v' : Fin n → ZMod 2 ↦ if P *ᵥ (v' - v) = 0 then (1 : ℝ) else 0)
            (fun _ _ ↦ by split_ifs <;> norm_num) hv₀_mem
          simpa [hv₀_ker] using hs
        nlinarith
    · simp only [hbad, ↓reduceIte]
      have hfirst_nn : 0 ≤ (if r < hammingNorm v then bscNoiseWeight p v else 0) := by
        split_ifs
        · exact hw_nn
        · exact le_rfl
      have hsum_nn : 0 ≤ bscNoiseWeight p v *
          ∑ v' ∈ Finset.univ.filter (fun v' : Fin n → ZMod 2 ↦ v' ≠ v ∧ hammingNorm v' ≤ r),
            (if P *ᵥ (v' - v) = 0 then (1 : ℝ) else 0) :=
        mul_nonneg hw_nn (Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num)
      linarith
  have hsum_P_ker : ∀ {v v' : Fin n → ZMod 2}, v' ≠ v →
      (∑ P : Matrix (Fin m) (Fin n) (ZMod 2), if P *ᵥ (v' - v) = 0 then (1 : ℝ) else 0) =
        (2 : ℝ) ^ (m * (n - 1)) := by
    intro v v' hne
    have hsub_ne : v' - v ≠ 0 := sub_ne_zero.mpr hne
    have hc := natCard_matrix_mulVec_eq_zero (ρ := Fin m) hsub_ne
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, ZMod.card, Fintype.card_fin,
      Fintype.card_fin] at hc
    rw [Finset.sum_boole]
    exact_mod_cast hc
  have hcard_ball_le : ∀ v : Fin n → ZMod 2,
      (#(Finset.univ.filter fun v' : Fin n → ZMod 2 ↦ v' ≠ v ∧ hammingNorm v' ≤ r) : ℝ) ≤
        (hammingBallVolume 2 n r : ℝ) := by
    intro v
    have hsub : (Finset.univ.filter fun v' : Fin n → ZMod 2 ↦ v' ≠ v ∧ hammingNorm v' ≤ r) ⊆
        hammingBall (0 : Fin n → ZMod 2) r := fun v' hv' ↦
      mem_hammingBall.mpr (by rw [hammingDist_zero_left]; exact (Finset.mem_filter.mp hv').2.2)
    have hcard := (Finset.card_le_card hsub).trans_eq (card_hammingBall (0 : Fin n → ZMod 2) r)
    rw [ZMod.card, Fintype.card_fin] at hcard
    exact_mod_cast hcard
  have hfloor_lt : ∀ v : Fin n → ZMod 2,
      (r < hammingNorm v) ↔ ((p + δ) * (n : ℝ) < (hammingNorm v : ℝ)) := fun v ↦
    Nat.floor_lt (n := hammingNorm v)
      (mul_nonneg (add_pos hp0 hδ0).le (Nat.cast_nonneg n))
  have htail_sum : ∑ v : Fin n → ZMod 2, (if r < hammingNorm v then bscNoiseWeight p v else 0) ≤
      ((p / (p + δ)) ^ (p + δ) * ((1 - p) / (1 - p - δ)) ^ (1 - p - δ)) ^ n := by
    have hcongr : (∑ v : Fin n → ZMod 2, if r < hammingNorm v then bscNoiseWeight p v else 0) =
        ∑ v : Fin n → ZMod 2,
          (if (p + δ) * (n : ℝ) < (hammingNorm v : ℝ) then
            p ^ hammingNorm v * (1 - p) ^ (n - hammingNorm v)
          else 0) :=
      Finset.sum_congr rfl fun v _ ↦ by simp only [hfloor_lt v, bscNoiseWeight]
    rw [hcongr]
    exact sum_bscProb_hammingNorm_gt_le hp0 hδ0 hpδ1 n
  have hpow_mat_card : (Fintype.card (Matrix (Fin m) (Fin n) (ZMod 2)) : ℝ) = (2 : ℝ) ^ (m * n) :=
    card_matrix_zmod2 m n
  rcases Nat.eq_zero_or_pos n with rfl | hn0
  · have hzero : ∀ P : Matrix (Fin m) (Fin 0) (ZMod 2), errUpper P r p = 0 := by
      intro P
      classical
      rw [errUpper]
      refine Finset.sum_eq_zero fun v _ ↦ ?_
      have hnbad : ¬ badWord P r v := by
        rintro (hwt | ⟨v', hv'_ne, _⟩)
        · have hv0 : hammingNorm v = 0 := by simp [hammingNorm]
          omega
        · exact hv'_ne (Subsingleton.elim v' v)
      rw [ite_eq_right hnbad]
    simp only [hzero, Finset.sum_const_zero, mul_zero, pow_zero]
    positivity
  have hpow_div : (2 : ℝ) ^ (m * (n - 1)) ≤ (2 : ℝ) ^ (m * n) / (2 : ℝ) ^ m := by
    have hmn_eq : m * n = m * (n - 1) + m := by
      calc m * n = m * ((n - 1) + 1) := by rw [Nat.sub_add_cancel hn0]
        _ = m * (n - 1) + m := by ring
    rw [hmn_eq, pow_add, mul_div_cancel_right₀ _ (by positivity)]
  have hw_sum : ∑ v : Fin n → ZMod 2, bscNoiseWeight p v = 1 :=
    sum_hammingNorm_bernoulli_weight_eq_one n p
  calc ∑ P : Matrix (Fin m) (Fin n) (ZMod 2), errUpper P r p
      ≤ ∑ P : Matrix (Fin m) (Fin n) (ZMod 2), ∑ v : Fin n → ZMod 2,
          ((if r < hammingNorm v then bscNoiseWeight p v else 0) +
            bscNoiseWeight p v *
              ∑ v' ∈ Finset.univ.filter (fun v' : Fin n → ZMod 2 ↦ v' ≠ v ∧ hammingNorm v' ≤ r),
                (if P *ᵥ (v' - v) = 0 then (1 : ℝ) else 0)) := by
        refine Finset.sum_le_sum fun P _ ↦ ?_
        rw [errUpper]
        exact Finset.sum_le_sum fun v _ ↦ hterm_le P v
    _ = ∑ v : Fin n → ZMod 2, ∑ P : Matrix (Fin m) (Fin n) (ZMod 2),
          ((if r < hammingNorm v then bscNoiseWeight p v else 0) +
            bscNoiseWeight p v *
              ∑ v' ∈ Finset.univ.filter (fun v' : Fin n → ZMod 2 ↦ v' ≠ v ∧ hammingNorm v' ≤ r),
                (if P *ᵥ (v' - v) = 0 then (1 : ℝ) else 0)) := Finset.sum_comm
    _ = ∑ v : Fin n → ZMod 2,
          ((2 : ℝ) ^ (m * n) * (if r < hammingNorm v then bscNoiseWeight p v else 0) +
            bscNoiseWeight p v *
              ∑ v' ∈ Finset.univ.filter (fun v' : Fin n → ZMod 2 ↦ v' ≠ v ∧ hammingNorm v' ≤ r),
                ∑ P : Matrix (Fin m) (Fin n) (ZMod 2),
                  (if P *ᵥ (v' - v) = 0 then (1 : ℝ) else 0)) := by
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          hpow_mat_card]
        congr 1
        simp_rw [← Finset.mul_sum]
        congr 1
        exact Finset.sum_comm
    _ = ∑ v : Fin n → ZMod 2,
          ((2 : ℝ) ^ (m * n) * (if r < hammingNorm v then bscNoiseWeight p v else 0) +
            bscNoiseWeight p v *
              (#(Finset.univ.filter fun v' : Fin n → ZMod 2 ↦ v' ≠ v ∧ hammingNorm v' ≤ r) : ℝ) *
                (2 : ℝ) ^ (m * (n - 1))) := by
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        congr 1
        let S : Finset (Fin n → ZMod 2) :=
          Finset.univ.filter fun v' : Fin n → ZMod 2 ↦ v' ≠ v ∧ hammingNorm v' ≤ r
        have hinner : ∑ v' ∈ S, ∑ P : Matrix (Fin m) (Fin n) (ZMod 2),
              (if P *ᵥ (v' - v) = 0 then (1 : ℝ) else 0) =
            (#S : ℝ) * (2 : ℝ) ^ (m * (n - 1)) := by
          calc ∑ v' ∈ S, ∑ P : Matrix (Fin m) (Fin n) (ZMod 2),
                (if P *ᵥ (v' - v) = 0 then (1 : ℝ) else 0)
              = ∑ _v' ∈ S, (2 : ℝ) ^ (m * (n - 1)) := by
                refine Finset.sum_congr rfl fun v' hv' ↦ ?_
                exact hsum_P_ker (Finset.mem_filter.mp hv').2.1
            _ = (#S : ℝ) * (2 : ℝ) ^ (m * (n - 1)) := by
                rw [Finset.sum_const, nsmul_eq_mul]
        change bscNoiseWeight p v * (∑ v' ∈ S, ∑ P : Matrix (Fin m) (Fin n) (ZMod 2),
          (if P *ᵥ (v' - v) = 0 then (1 : ℝ) else 0)) =
          bscNoiseWeight p v * (#S : ℝ) * (2 : ℝ) ^ (m * (n - 1))
        rw [hinner]
        ring
    _ ≤ ∑ v : Fin n → ZMod 2,
          ((2 : ℝ) ^ (m * n) * (if r < hammingNorm v then bscNoiseWeight p v else 0) +
            bscNoiseWeight p v * (hammingBallVolume 2 n r : ℝ) *
              ((2 : ℝ) ^ (m * n) / (2 : ℝ) ^ m)) := by
        refine Finset.sum_le_sum fun v _ ↦ ?_
        have hw_nn : 0 ≤ bscNoiseWeight p v := bscNoiseWeight_nonneg hp0.le hp1 v
        have h1 : bscNoiseWeight p v *
            (#(Finset.univ.filter fun v' : Fin n → ZMod 2 ↦ v' ≠ v ∧ hammingNorm v' ≤ r) : ℝ) *
            (2 : ℝ) ^ (m * (n - 1)) ≤
            bscNoiseWeight p v * (hammingBallVolume 2 n r : ℝ) *
              ((2 : ℝ) ^ (m * n) / (2 : ℝ) ^ m) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (hcard_ball_le v) hw_nn) hpow_div
            (by positivity) (mul_nonneg hw_nn (Nat.cast_nonneg _))
        exact add_le_add_right h1 _
    _ = (2 : ℝ) ^ (m * n) *
          (∑ v : Fin n → ZMod 2, (if r < hammingNorm v then bscNoiseWeight p v else 0)) +
          (∑ v : Fin n → ZMod 2, bscNoiseWeight p v) * (hammingBallVolume 2 n r : ℝ) *
            ((2 : ℝ) ^ (m * n) / (2 : ℝ) ^ m) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.sum_mul]
    _ ≤ (2 : ℝ) ^ (m * n) *
          (((p / (p + δ)) ^ (p + δ) * ((1 - p) / (1 - p - δ)) ^ (1 - p - δ)) ^ n +
            (hammingBallVolume 2 n r : ℝ) / (2 : ℝ) ^ m) := by
        rw [hw_sum, one_mul]
        have hfirst : (2 : ℝ) ^ (m * n) *
            (∑ v : Fin n → ZMod 2, (if r < hammingNorm v then bscNoiseWeight p v else 0)) ≤
            (2 : ℝ) ^ (m * n) *
              ((p / (p + δ)) ^ (p + δ) * ((1 - p) / (1 - p - δ)) ^ (1 - p - δ)) ^ n :=
          mul_le_mul_of_nonneg_left htail_sum (by positivity)
        have hsecond : (hammingBallVolume 2 n r : ℝ) * ((2 : ℝ) ^ (m * n) / (2 : ℝ) ^ m) =
            (2 : ℝ) ^ (m * n) * ((hammingBallVolume 2 n r : ℝ) / (2 : ℝ) ^ m) := by ring
        linarith

private lemma eventually_pow_lt_div_eight {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1) :
    ∃ c > 0, ∃ N : ℕ, ∀ n ≥ N, b ^ n < (2 : ℝ) ^ (-(n : ℝ) * c) / 8 := by
  have hlog_neg : Real.logb 2 b < 0 := Real.logb_neg (by norm_num) hb0 hb1
  set c : ℝ := -(Real.logb 2 b) / 2
  have hc0 : 0 < c := by dsimp [c]; linarith
  have hratio : b * (2 : ℝ) ^ c < 1 := by
    have hb_eq : b = (2 : ℝ) ^ (Real.logb 2 b) :=
      (Real.rpow_logb (by norm_num) (by norm_num) hb0).symm
    rw [hb_eq, ← Real.rpow_add (by norm_num)]
    apply Real.rpow_lt_one_of_one_lt_of_neg (by norm_num)
    dsimp [c]; linarith
  have htend : Tendsto (fun n : ℕ ↦ (b * (2 : ℝ) ^ c) ^ n) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hratio
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp htend) (1 / 8) (by norm_num)
  refine ⟨c, hc0, N, fun n hn ↦ ?_⟩
  have hbound : (b * (2 : ℝ) ^ c) ^ n < 1 / 8 := by
    have hd := hN n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg (by positivity) n)] at hd
    exact hd
  have hrpow_pos : 0 < (2 : ℝ) ^ ((n : ℝ) * c) := Real.rpow_pos_of_pos (by norm_num) _
  have hmul_eq : b ^ n * (2 : ℝ) ^ ((n : ℝ) * c) = (b * (2 : ℝ) ^ c) ^ n := by
    rw [mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ c), ← Real.rpow_mul (by norm_num)]
    congr 2; rw [mul_comm]
  have hdiv_eq : (2 : ℝ) ^ (-(n : ℝ) * c) / 8 = (1 / 8) / (2 : ℝ) ^ ((n : ℝ) * c) := by
    rw [neg_mul, Real.rpow_neg (by norm_num), div_eq_mul_inv, div_eq_mul_inv]
    ring
  rw [hdiv_eq, lt_div_iff₀ hrpow_pos, hmul_eq]
  exact hbound

private lemma eventually_sub_pow_lt_one_third {n_min : ℝ} (hc : 0 < n_min) :
    ∃ N : ℕ, ∀ n ≥ N, (2 : ℝ) ^ (-(n : ℝ) * n_min) < 1 / 3 := by
  have h2c : (2 : ℝ) ^ (-n_min) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have htend : Tendsto (fun n : ℕ ↦ ((2 : ℝ) ^ (-n_min)) ^ n) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) h2c
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp htend) (1 / 3) (by norm_num)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hbound : ((2 : ℝ) ^ (-n_min)) ^ n < 1 / 3 := by
    have hd := hN n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg (by positivity) n)] at hd
    exact hd
  have heq : (2 : ℝ) ^ (-(n : ℝ) * n_min) = ((2 : ℝ) ^ (-n_min)) ^ n := by
    rw [← Real.rpow_natCast ((2 : ℝ) ^ (-n_min)), ← Real.rpow_mul (by norm_num)]
    congr 1; ring
  rw [heq]
  exact hbound

/-- **Elias Random Linear Coding Theorem on the Binary Symmetric Channel**: for every crossover
probability `p ∈ (0, 1 / 2)` and rate gap `ε > 0`, there exist an error exponent `η > 0` and a
blocklength threshold `N₀` such that for all `n ≥ N₀` there exist `m < n` and a full-rank binary
parity-check matrix `P : Matrix (Fin m) (Fin n) (ZMod 2)` (`P.rank = m`) with
`m < n * (Real.qaryEntropyBase 2 p + ε)` such that every minimum-weight coset-leader decoder
`dec : ((Fin n → ZMod 2) ⧸ P.checkedBy) → (Fin n → ZMod 2)` has BSC error probability strictly
less than `2 ^ (-n * η)`. -/
theorem exists_parityCheckMatrix_bscCosetLeader_error_lt {p ε : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2)
    (hε : 0 < ε) :
    ∃ η > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀,
      ∃ (m : ℕ) (P : Matrix (Fin m) (Fin n) (ZMod 2)),
        m < n ∧ P.rank = m ∧ (m : ℝ) < (n : ℝ) * (Real.qaryEntropyBase 2 p + ε) ∧
        ∀ dec : ((Fin n → ZMod 2) ⧸ P.checkedBy) → (Fin n → ZMod 2),
          (∀ u, Submodule.Quotient.mk (dec u) = u ∧ P.checkedBy.IsCosetLeader (dec u)) →
            ∑ v : Fin n → ZMod 2,
              (if dec (Submodule.Quotient.mk v) ≠ v then
                p ^ hammingNorm v * (1 - p) ^ (n - hammingNorm v)
              else 0) < (2 : ℝ) ^ (-(n : ℝ) * η) := by
  have hH_lt_one : Real.qaryEntropyBase 2 p < 1 := by
    have h := Real.qaryEntropyBase_lt_one (q := 2) (by decide) hp0.le (by linarith) (by linarith)
    simpa using h
  set ε' : ℝ := min ε ((1 - Real.qaryEntropyBase 2 p) / 2)
  have hε'_pos : 0 < ε' := lt_min hε (by linarith)
  have hε'_le : ε' ≤ ε := min_le_left _ _
  have hH_add_lt : Real.qaryEntropyBase 2 p + ε' < 1 := by
    have h1 : ε' ≤ (1 - Real.qaryEntropyBase 2 p) / 2 := min_le_right _ _
    linarith
  have hcont : ContinuousAt (Real.qaryEntropyBase 2) p :=
    (Real.qaryEntropyBase_continuous 2).continuousAt
  obtain ⟨δ₀, hδ₀_pos, hδ₀_ball⟩ := Metric.continuousAt_iff.mp hcont (ε' / 4) (by positivity)
  set δ : ℝ := min (δ₀ / 2) ((1 / 2 - p) / 2)
  have hδ_pos : 0 < δ := lt_min (by positivity) (by linarith)
  have hpδ_lt_half : p + δ < 1 / 2 := by
    have h1 : δ ≤ (1 / 2 - p) / 2 := min_le_right _ _
    linarith
  have hpδ_lt_one : p + δ < 1 := by linarith
  have hH_close : Real.qaryEntropyBase 2 (p + δ) < Real.qaryEntropyBase 2 p + ε' / 4 := by
    have h1 : δ ≤ δ₀ / 2 := min_le_left _ _
    have hdist : dist (p + δ) p < δ₀ := by
      rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hδ_pos]
      linarith
    have hfd := hδ₀_ball hdist
    rw [Real.dist_eq, abs_lt] at hfd
    linarith
  set α : ℝ := Real.qaryEntropyBase 2 (p + δ) + ε' / 2
  have hα_lt_target : α < Real.qaryEntropyBase 2 p + ε' := by dsimp [α]; linarith
  have hα_lt_one : α < 1 := lt_trans hα_lt_target hH_add_lt
  have hα_pos : 0 < α := by
    have hH2 : 0 ≤ Real.qaryEntropyBase 2 (p + δ) :=
      Real.qaryEntropyBase_nonneg 2 (by linarith) (by linarith)
    dsimp [α]; linarith
  set β : ℝ := (p / (p + δ)) ^ (p + δ) * ((1 - p) / (1 - p - δ)) ^ (1 - p - δ)
  have hβ_mem : β ∈ Set.Ioo (0 : ℝ) 1 := bscChernoffBase_mem_Ioo hp0 hδ_pos hpδ_lt_one
  obtain ⟨c₁, hc₁_pos, N₁, hN₁⟩ := eventually_pow_lt_div_eight hβ_mem.1 hβ_mem.2
  set η : ℝ := min c₁ (min (ε' / 4) ((1 - α) / 2))
  have hη_pos : 0 < η := lt_min hc₁_pos (lt_min (by positivity) (by linarith))
  have hη_le_c1 : η ≤ c₁ := min_le_left _ _
  have hη_le_e4 : η ≤ ε' / 4 := (min_le_right _ _).trans (min_le_left _ _)
  obtain ⟨N₂, hN₂⟩ := eventually_sub_pow_lt_one_third (by linarith : 0 < (1 - α) / 2)
  set N₃ : ℕ := Nat.ceil (12 / ε') + Nat.ceil (2 / (1 - α)) + 4
  set N₀ : ℕ := max N₁ (max N₂ N₃)
  refine ⟨η, hη_pos, N₀, fun n hn ↦ ?_⟩
  have hn1 : N₁ ≤ n := le_trans (le_max_left _ _) hn
  have hn2 : N₂ ≤ n := le_trans ((le_max_left _ _).trans (le_max_right _ _)) hn
  have hn3 : N₃ ≤ n := le_trans ((le_max_right _ _).trans (le_max_right _ _)) hn
  have hn_pos : 0 < n := by omega
  have hnR_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  set m : ℕ := ⌈α * (n : ℝ)⌉₊
  have hm_ge_one : 1 ≤ m := Nat.one_le_ceil_iff.mpr (mul_pos hα_pos hnR_pos)
  have hm_ge_real : α * (n : ℝ) ≤ (m : ℝ) := Nat.le_ceil _
  have hm_lt_real : (m : ℝ) < α * (n : ℝ) + 1 :=
    Nat.ceil_lt_add_one (mul_nonneg hα_pos.le hnR_pos.le)
  have hm_lt_target : (m : ℝ) < (n : ℝ) * (Real.qaryEntropyBase 2 p + ε) := by
    have h1_lt : (1 : ℝ) ≤ (n : ℝ) * (ε' / 4) := by
      have hceil : 12 / ε' ≤ (Nat.ceil (12 / ε') : ℝ) := Nat.le_ceil _
      have hn_ge : 12 / ε' ≤ (n : ℝ) :=
        hceil.trans (by exact_mod_cast (by omega : Nat.ceil (12 / ε') ≤ n))
      have h4_le : 4 / ε' ≤ (n : ℝ) := by
        have h12_eq : 12 / ε' = 4 / ε' + 8 / ε' := by ring
        have h8_pos : 0 < 8 / ε' := by positivity
        linarith
      calc (1 : ℝ) = (4 / ε') * (ε' / 4) := by field_simp [hε'_pos.ne']
        _ ≤ (n : ℝ) * (ε' / 4) := mul_le_mul_of_nonneg_right h4_le (by positivity)
    have hlt_eps' : (m : ℝ) < (n : ℝ) * (Real.qaryEntropyBase 2 p + ε') := by
      dsimp [α] at hm_lt_real
      nlinarith
    have hle_eps : (n : ℝ) * (Real.qaryEntropyBase 2 p + ε') ≤
        (n : ℝ) * (Real.qaryEntropyBase 2 p + ε) :=
      mul_le_mul_of_nonneg_left (add_le_add_right hε'_le _) hnR_pos.le
    exact lt_of_lt_of_le hlt_eps' hle_eps
  have hm_sub_n : (1 - α) / 2 * (n : ℝ) ≤ (n : ℝ) - (m : ℝ) := by
    have h1_le : (1 : ℝ) ≤ (1 - α) / 2 * (n : ℝ) := by
      have hceil : 2 / (1 - α) ≤ (Nat.ceil (2 / (1 - α)) : ℝ) := Nat.le_ceil _
      have hn_ge : 2 / (1 - α) ≤ (n : ℝ) :=
        hceil.trans (by exact_mod_cast (by omega : Nat.ceil (2 / (1 - α)) ≤ n))
      have h1a : 0 < 1 - α := by linarith
      calc (1 : ℝ) = (1 - α) / 2 * (2 / (1 - α)) := by field_simp [h1a.ne']
        _ ≤ (1 - α) / 2 * (n : ℝ) := mul_le_mul_of_nonneg_left hn_ge (by positivity)
    linarith
  have hm_lt_n : m < n := by
    have hgap_pos : (0 : ℝ) < (1 - α) / 2 * (n : ℝ) := mul_pos (by linarith) hnR_pos
    exact_mod_cast (show (m : ℝ) < (n : ℝ) by linarith)
  have hrank_prob : (Nat.card {P : Matrix (Fin m) (Fin n) (ZMod 2) // P.rank < m} : ℝ) /
      (2 : ℝ) ^ (m * n) < 1 / 3 := by
    have hc := Nat.cast_le (α := ℝ) |>.mpr (natCard_matrix_rank_lt_le (ZMod 2) m n)
    rw [ZMod.card] at hc
    have hc' : (Nat.card {P : Matrix (Fin m) (Fin n) (ZMod 2) // P.rank < m} : ℝ) ≤
        (2 : ℝ) ^ m * (2 : ℝ) ^ ((m - 1) * n) := by
      have hsub_le : ((2 ^ m - 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ m := by
        exact_mod_cast Nat.sub_le (2 ^ m) 1
      have hmul : ((2 ^ m - 1 : ℕ) : ℝ) * ((2 ^ ((m - 1) * n) : ℕ) : ℝ) ≤
          (2 : ℝ) ^ m * (2 : ℝ) ^ ((m - 1) * n) := by
        have h2pow : ((2 ^ ((m - 1) * n) : ℕ) : ℝ) = (2 : ℝ) ^ ((m - 1) * n) := by
          push_cast; rfl
        rw [h2pow]
        gcongr
      refine hc.trans ?_
      rw [Nat.cast_mul]
      exact hmul
    have hpow_ratio : (2 : ℝ) ^ m * (2 : ℝ) ^ ((m - 1) * n) / (2 : ℝ) ^ (m * n) =
        (2 : ℝ) ^ (-((n : ℝ) - (m : ℝ))) := by
      have hmn_eq : m * n = (m - 1) * n + n := by
        calc m * n = ((m - 1) + 1) * n := by rw [Nat.sub_add_cancel hm_ge_one]
          _ = (m - 1) * n + n := by ring
      rw [hmn_eq, pow_add, ← Real.rpow_natCast (2 : ℝ) m, ← Real.rpow_natCast (2 : ℝ) n,
        ← Real.rpow_natCast (2 : ℝ) ((m - 1) * n)]
      have hpos1' : (0 : ℝ) < (2 : ℝ) ^ (((m - 1) * n : ℕ) : ℝ) := by positivity
      have hdiv_eq : ((2 : ℝ) ^ (m : ℝ) * (2 : ℝ) ^ (((m - 1) * n : ℕ) : ℝ)) /
          ((2 : ℝ) ^ (((m - 1) * n : ℕ) : ℝ) * (2 : ℝ) ^ (n : ℝ)) =
          (2 : ℝ) ^ (m : ℝ) / (2 : ℝ) ^ (n : ℝ) := by
        field_simp [hpos1'.ne']
      rw [hdiv_eq, ← Real.rpow_sub (by norm_num)]
      congr 1; ring
    have hle_exp : (2 : ℝ) ^ (-((n : ℝ) - (m : ℝ))) ≤ (2 : ℝ) ^ (-(n : ℝ) * ((1 - α) / 2)) := by
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      linarith
    have hdiv_le : (Nat.card {P : Matrix (Fin m) (Fin n) (ZMod 2) // P.rank < m} : ℝ) /
        (2 : ℝ) ^ (m * n) ≤ (2 : ℝ) ^ (-(n : ℝ) * ((1 - α) / 2)) :=
      (div_le_div_of_nonneg_right hc' (by positivity)).trans (by rw [hpow_ratio]; exact hle_exp)
    exact lt_of_le_of_lt hdiv_le (hN₂ n hn2)
  set r : ℕ := ⌊(p + δ) * (n : ℝ)⌋₊
  have hvol_le : (hammingBallVolume 2 n r : ℝ) / (2 : ℝ) ^ m ≤
      (2 : ℝ) ^ (-(n : ℝ) * η) / 8 := by
    have hpδ_mem : p + δ ∈ Set.Icc (0 : ℝ) (1 - 1 / (2 : ℝ)) :=
      ⟨by linarith, by linarith⟩
    have hball := TauCeti.hammingBallVolume_floor_le_rpow_qaryEntropyBase
      (q := 2) (n := n) (ρ := p + δ) (by decide) hn_pos hpδ_mem
    have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
    have hball_div : (hammingBallVolume 2 n r : ℝ) / (2 : ℝ) ^ m ≤
        (2 : ℝ) ^ ((n : ℝ) * Real.qaryEntropyBase 2 (p + δ)) / (2 : ℝ) ^ (m : ℝ) := by
      have hle' : (hammingBallVolume 2 n r : ℝ) ≤
          (2 : ℝ) ^ ((n : ℝ) * Real.qaryEntropyBase 2 (p + δ)) := by
        simpa [r] using hball
      rw [Real.rpow_natCast (2 : ℝ) m]
      exact div_le_div_of_nonneg_right hle' h2m_pos.le
    have hexp_diff : (2 : ℝ) ^ ((n : ℝ) * Real.qaryEntropyBase 2 (p + δ)) / (2 : ℝ) ^ (m : ℝ) ≤
        (2 : ℝ) ^ (-(n : ℝ) * (ε' / 2)) := by
      rw [← Real.rpow_sub (by norm_num)]
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      dsimp [α] at hm_ge_real
      linarith
    have hsplit_e2 : -(n : ℝ) * (ε' / 2) = -(n : ℝ) * (ε' / 4) - (n : ℝ) * (ε' / 4) := by ring
    have hdrop_e4 : (2 : ℝ) ^ (-(n : ℝ) * (ε' / 4) - (n : ℝ) * (ε' / 4)) ≤
        (2 : ℝ) ^ (-(n : ℝ) * η) / 8 := by
      rw [Real.rpow_sub (by norm_num)]
      have hnum : (2 : ℝ) ^ (-(n : ℝ) * (ε' / 4)) ≤ (2 : ℝ) ^ (-(n : ℝ) * η) := by
        refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
        nlinarith
      have hden : (8 : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * (ε' / 4)) := by
        have h3_le : (3 : ℝ) ≤ (n : ℝ) * (ε' / 4) := by
          have hceil : 12 / ε' ≤ (Nat.ceil (12 / ε') : ℝ) := Nat.le_ceil _
          have hn_ge : 12 / ε' ≤ (n : ℝ) :=
            hceil.trans (by exact_mod_cast (by omega : Nat.ceil (12 / ε') ≤ n))
          have hmul3 : (12 / ε') * (ε' / 4) = (3 : ℝ) := by
            field_simp [hε'_pos.ne']
            norm_num
          calc (3 : ℝ) = (12 / ε') * (ε' / 4) := hmul3.symm
            _ ≤ (n : ℝ) * (ε' / 4) := mul_le_mul_of_nonneg_right hn_ge (by positivity)
        calc (8 : ℝ) = (2 : ℝ) ^ (3 : ℝ) := by norm_num
          _ ≤ (2 : ℝ) ^ ((n : ℝ) * (ε' / 4)) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) h3_le
      have hden_pos : (0 : ℝ) < (2 : ℝ) ^ ((n : ℝ) * (ε' / 4)) := by positivity
      calc (2 : ℝ) ^ (-(n : ℝ) * (ε' / 4)) / (2 : ℝ) ^ ((n : ℝ) * (ε' / 4))
          ≤ (2 : ℝ) ^ (-(n : ℝ) * η) / (2 : ℝ) ^ ((n : ℝ) * (ε' / 4)) :=
            div_le_div_of_nonneg_right hnum hden_pos.le
        _ ≤ (2 : ℝ) ^ (-(n : ℝ) * η) / 8 :=
            div_le_div_of_nonneg_left (by positivity) (by norm_num) hden
    exact hball_div.trans (hexp_diff.trans (by rw [hsplit_e2]; exact hdrop_e4))
  have hbeta_le : β ^ n < (2 : ℝ) ^ (-(n : ℝ) * η) / 8 := by
    have hc := hN₁ n hn1
    have hmono : (2 : ℝ) ^ (-(n : ℝ) * c₁) ≤ (2 : ℝ) ^ (-(n : ℝ) * η) := by
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      nlinarith
    exact hc.trans_le (div_le_div_of_nonneg_right hmono (by norm_num))
  have herr_sum : ∑ P : Matrix (Fin m) (Fin n) (ZMod 2), errUpper P r p <
      (2 : ℝ) ^ (m * n) * ((2 : ℝ) ^ (-(n : ℝ) * η) / 3) := by
    have h1 := sum_errUpper_le (m := m) (n := n) hp0 hδ_pos hpδ_lt_one
    have h2 : β ^ n + (hammingBallVolume 2 n r : ℝ) / (2 : ℝ) ^ m <
        (2 : ℝ) ^ (-(n : ℝ) * η) / 3 := by
      have hrpos : 0 < (2 : ℝ) ^ (-(n : ℝ) * η) := by positivity
      linarith
    have hmul := mul_lt_mul_of_pos_left h2 (by positivity : 0 < (2 : ℝ) ^ (m * n))
    exact h1.trans_lt hmul
  have hex_good : ∃ P : Matrix (Fin m) (Fin n) (ZMod 2),
      ¬ P.rank < m ∧ ¬ (2 : ℝ) ^ (-(n : ℝ) * η) ≤ errUpper P r p := by
    by_contra hnone
    push Not at hnone
    have hbad_sum : (2 : ℝ) ^ (m * n) ≤
        (#(Finset.univ.filter fun P : Matrix (Fin m) (Fin n) (ZMod 2) ↦ P.rank < m) : ℝ) +
          (∑ P : Matrix (Fin m) (Fin n) (ZMod 2), errUpper P r p) / (2 : ℝ) ^ (-(n : ℝ) * η) := by
      have hcard_tot : (Fintype.card (Matrix (Fin m) (Fin n) (ZMod 2)) : ℝ) = (2 : ℝ) ^ (m * n) :=
        card_matrix_zmod2 m n
      have hterm : ∀ P : Matrix (Fin m) (Fin n) (ZMod 2),
          (1 : ℝ) ≤ (if P.rank < m then (1 : ℝ) else 0) +
            errUpper P r p * ((2 : ℝ) ^ (-(n : ℝ) * η))⁻¹ := by
        intro P
        by_cases hrk : P.rank < m
        · simp only [hrk, ↓reduceIte]
          have hnn : 0 ≤ errUpper P r p * ((2 : ℝ) ^ (-(n : ℝ) * η))⁻¹ :=
            mul_nonneg (errUpper_nonneg P r hp0.le (by linarith)) (by positivity)
          linarith
        · have hmP : m ≤ P.rank := Nat.le_of_not_lt hrk
          have herr_ge := hnone P hmP
          simp only [hrk, ↓reduceIte, zero_add, ← div_eq_mul_inv]
          exact (one_le_div (by positivity)).mpr herr_ge
      have hsum_ge : (2 : ℝ) ^ (m * n) ≤
          ∑ P : Matrix (Fin m) (Fin n) (ZMod 2),
            ((if P.rank < m then (1 : ℝ) else 0) +
              errUpper P r p * ((2 : ℝ) ^ (-(n : ℝ) * η))⁻¹) := by
        calc (2 : ℝ) ^ (m * n) = ∑ _P : Matrix (Fin m) (Fin n) (ZMod 2), (1 : ℝ) := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, hcard_tot]
          _ ≤ _ := Finset.sum_le_sum fun P _ ↦ hterm P
      rw [Finset.sum_add_distrib, Finset.sum_boole, ← Finset.sum_mul, ← div_eq_mul_inv] at hsum_ge
      exact hsum_ge
    have hrk_lt :
        (#(Finset.univ.filter fun P : Matrix (Fin m) (Fin n) (ZMod 2) ↦ P.rank < m) : ℝ) <
          (2 : ℝ) ^ (m * n) / 3 := by
      have h := hrank_prob
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at h
      rw [div_lt_iff₀ (by positivity)] at h
      linarith
    have herr_lt : (∑ P : Matrix (Fin m) (Fin n) (ZMod 2), errUpper P r p) /
        (2 : ℝ) ^ (-(n : ℝ) * η) < (2 : ℝ) ^ (m * n) / 3 := by
      rw [div_lt_iff₀ (by positivity)]
      linarith
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (m * n) := by positivity
    linarith
  obtain ⟨P, hrank_ge, herr_lt⟩ := hex_good
  have hrank_le : P.rank ≤ m := Matrix.rank_le_height P
  have hrank_eq : P.rank = m := by omega
  push Not at herr_lt
  refine ⟨m, P, hm_lt_n, hrank_eq, hm_lt_target, fun dec hdec ↦ ?_⟩
  exact lt_of_le_of_lt (cosetLeader_error_le_errUpper P r hp0.le (by linarith) hdec) herr_lt

/-- **Elias Random Linear Coding Theorem (linear-code form)**: for `p ∈ (0, 1/2)` and `ε > 0`,
for all sufficiently large blocklengths `n`, there exists a linear code `C ≤ Fin n → ZMod 2` of
rate `dim C / n > 1 - H_2(p) - ε` whose coset-leader decoding error probability on `BSC(p)` is
strictly less than `2 ^ (-n * η)`. -/
theorem exists_linearCode_bscCosetLeader_error_lt {p ε : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2)
    (hε : 0 < ε) :
    ∃ η > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀,
      ∃ C : LinearCode (ZMod 2) (Fin n),
        (1 - Real.qaryEntropyBase 2 p - ε) * (n : ℝ) < (Module.finrank (ZMod 2) C : ℝ) ∧
        ∀ dec : ((Fin n → ZMod 2) ⧸ C) → (Fin n → ZMod 2),
          (∀ u, Submodule.Quotient.mk (dec u) = u ∧ C.IsCosetLeader (dec u)) →
            ∑ v : Fin n → ZMod 2,
              (if dec (Submodule.Quotient.mk v) ≠ v then
                p ^ hammingNorm v * (1 - p) ^ (n - hammingNorm v)
              else 0) < (2 : ℝ) ^ (-(n : ℝ) * η) := by
  obtain ⟨η, hη_pos, N₀, hN₀⟩ := exists_parityCheckMatrix_bscCosetLeader_error_lt hp0 hp1 hε
  refine ⟨η, hη_pos, N₀, fun n hn ↦ ?_⟩
  obtain ⟨m, P, hm_lt_n, hrank_eq, hm_lt_target, hdec⟩ := hN₀ n hn
  refine ⟨P.checkedBy, ?_, hdec⟩
  have hfin : Module.finrank (ZMod 2) P.checkedBy = n - m := by
    rw [Matrix.finrank_checkedBy, Fintype.card_fin, hrank_eq]
  rw [hfin, Nat.cast_sub hm_lt_n.le]
  linarith

/-- Concrete non-vacuous witness: the `[3, 1, 3]_2` repetition code presented as `P.checkedBy`
has a full-rank `2 × 3` binary parity-check matrix and exact coset-leader decoding error
probability `5/32` (`< 1/2`) on `BSC(1/4)`. -/
theorem exists_parityCheckMatrix_repetition_fin_three_bscCosetLeader :
    ∃ P : Matrix (Fin 2) (Fin 3) (ZMod 2),
      P.rank = 2 ∧ P.checkedBy = repetitionCode (ZMod 2) (Fin 3) ∧
      ∀ dec : ((Fin 3 → ZMod 2) ⧸ P.checkedBy) → (Fin 3 → ZMod 2),
        (∀ u, Submodule.Quotient.mk (dec u) = u ∧ P.checkedBy.IsCosetLeader (dec u)) →
          ∑ v : Fin 3 → ZMod 2,
            (if dec (Submodule.Quotient.mk v) ≠ v then
              (1 / 4 : ℝ) ^ hammingNorm v * (1 - (1 / 4 : ℝ)) ^ (3 - hammingNorm v)
            else 0) = 5 / 32 := by
  let P : Matrix (Fin 2) (Fin 3) (ZMod 2) := Matrix.of fun i j ↦
    if i.val = 0 then (if j.val = 2 then 0 else 1) else (if j.val = 0 then 0 else 1)
  have hcode : P.checkedBy = repetitionCode (ZMod 2) (Fin 3) := by
    ext x
    rw [Matrix.mem_checkedBy_iff, mem_repetitionCode]
    constructor
    · intro hx
      have h0 := congrFun hx 0
      have h1 := congrFun hx 1
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Pi.zero_apply, P,
        Matrix.of_apply] at h0 h1
      have h0' : x 0 + x 1 = 0 := by simpa using h0
      have h1' : x 1 + x 2 = 0 := by simpa using h1
      have hx10 : x 1 = x 0 := by
        have h := add_eq_zero_iff_eq_neg.mp h0'
        rw [CharTwo.neg_eq] at h
        exact h.symm
      have hx21 : x 2 = x 1 := by
        have h := add_eq_zero_iff_eq_neg.mp h1'
        rw [CharTwo.neg_eq] at h
        exact h.symm
      refine ⟨x 0, funext fun j ↦ ?_⟩
      fin_cases j
      · rfl
      · exact hx10.symm
      · exact (hx21.trans hx10).symm
    · rintro ⟨a, rfl⟩
      ext i
      fin_cases i <;>
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, P, CharTwo.add_self_eq_zero]
  have hrank : P.rank = 2 := by
    have hfin := Matrix.finrank_checkedBy P
    rw [hcode, Fintype.card_fin] at hfin
    have hrep_dim : Module.finrank (ZMod 2) (repetitionCode (ZMod 2) (Fin 3)) = 1 := by
      let e : ZMod 2 ≃ₗ[ZMod 2] repetitionCode (ZMod 2) (Fin 3) :=
        { toFun := fun a ↦
            ⟨Function.const (Fin 3) a, (TauCeti.mem_repetitionCode (ZMod 2) (Fin 3)).mpr ⟨a, rfl⟩⟩
          invFun := fun x ↦ x.val 0
          map_add' := fun a b ↦ Subtype.ext (funext fun _ ↦ rfl)
          map_smul' := fun c a ↦ Subtype.ext (funext fun _ ↦ rfl)
          left_inv := fun _ ↦ rfl
          right_inv := fun x ↦ Subtype.ext (by
            obtain ⟨a, ha⟩ := (TauCeti.mem_repetitionCode (ZMod 2) (Fin 3)).mp x.property
            ext j
            simp [← ha]) }
      rw [← e.finrank_eq, Module.finrank_self]
    have hle := Matrix.rank_le_height P
    omega
  refine ⟨P, hrank, hcode, fun dec hdec ↦ ?_⟩
  have heq : ∑ v : Fin 3 → ZMod 2,
      (if dec (Submodule.Quotient.mk v) ≠ v then
        (1 / 4 : ℝ) ^ hammingNorm v * (1 - (1 / 4 : ℝ)) ^ (3 - hammingNorm v)
      else 0) =
      ∑ v : Fin 3 → ZMod 2,
        (if 1 < hammingNorm v then
          (1 / 4 : ℝ) ^ hammingNorm v * (1 - (1 / 4 : ℝ)) ^ (3 - hammingNorm v)
        else 0) := by
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    have hiff : dec (Submodule.Quotient.mk v) ≠ v ↔ 1 < hammingNorm v := by
      constructor
      · intro herr
        by_contra hle
        push Not at hle
        obtain ⟨hmk, hcl⟩ := hdec (Submodule.Quotient.mk v)
        have hsub : dec (Submodule.Quotient.mk v) - v ∈ P.checkedBy :=
          (Submodule.Quotient.eq P.checkedBy).mp hmk
        have hsub' : v - dec (Submodule.Quotient.mk v) ∈ P.checkedBy :=
          (Submodule.Quotient.eq P.checkedBy).mp hmk.symm
        have hwt_dec : hammingNorm (dec (Submodule.Quotient.mk v)) ≤ hammingNorm v := by
          have h1 := (TauCeti.LinearCode.isCosetLeader_iff.mp hcl)
            (v - dec (Submodule.Quotient.mk v)) hsub'
          have hsum : dec (Submodule.Quotient.mk v) + (v - dec (Submodule.Quotient.mk v)) = v :=
            add_sub_cancel _ _
          rwa [hsum] at h1
        have hmd : 2 * 1 + 1 ≤ (P.checkedBy : Set (Fin 3 → ZMod 2)).hammingMinDist := by
          rw [hcode, hammingMinDist_repetitionCode, Fintype.card_fin]
        exact herr (TauCeti.LinearCode.eq_of_sub_mem_of_hammingNorm_le hmd hle hsub hwt_dec)
      · intro hwt_gt heq_v
        have hcl : P.checkedBy.IsCosetLeader v := by
          have h := (hdec (Submodule.Quotient.mk v)).2
          rwa [heq_v] at h
        let ones : Fin 3 → ZMod 2 := Function.const (Fin 3) 1
        have hones_mem : ones ∈ P.checkedBy := by
          rw [hcode, TauCeti.mem_repetitionCode]
          exact ⟨1, rfl⟩
        have hwt_comp : hammingNorm (v + ones) = 3 - hammingNorm v := by
          have hfilt : (Finset.univ.filter fun j : Fin 3 ↦ (v + ones) j ≠ 0) =
              (Finset.univ.filter fun j : Fin 3 ↦ v j ≠ 0)ᶜ := by
            ext j
            rw [Finset.mem_compl, Finset.mem_filter, Finset.mem_filter]
            simp only [Finset.mem_univ, true_and, Pi.add_apply, ones, Function.const_apply]
            have hx : ∀ a : ZMod 2, (a + 1 ≠ 0) ↔ ¬(a ≠ 0) := by decide
            exact hx (v j)
          have hle3 : hammingNorm v ≤ 3 :=
            (Finset.card_filter_le _ _).trans_eq (Fintype.card_fin 3)
          change (Finset.univ.filter fun j : Fin 3 ↦ (v + ones) j ≠ 0).card =
            3 - (Finset.univ.filter fun j : Fin 3 ↦ v j ≠ 0).card
          rw [hfilt, Finset.card_compl, Fintype.card_fin]
        have hle_wt : hammingNorm v ≤ hammingNorm (v + ones) :=
          (TauCeti.LinearCode.isCosetLeader_iff.mp hcl) ones hones_mem
        omega
    simp only [hiff]
  have hsum_val : (∑ v : Fin 3 → ZMod 2,
      (if 1 < hammingNorm v then
        (1 / 4 : ℝ) ^ hammingNorm v * (1 - (1 / 4 : ℝ)) ^ (3 - hammingNorm v)
      else 0)) = 5 / 32 := by
    have hsplit : (∑ v : Fin 3 → ZMod 2,
        (if 1 < hammingNorm v then
          (1 / 4 : ℝ) ^ hammingNorm v * (1 - (1 / 4 : ℝ)) ^ (3 - hammingNorm v)
        else 0)) =
        1 - ∑ v : Fin 3 → ZMod 2,
          (if hammingNorm v ≤ 1 then
            (1 / 4 : ℝ) ^ hammingNorm v * (1 - (1 / 4 : ℝ)) ^ (3 - hammingNorm v)
          else 0) := by
      have htot := sum_hammingNorm_bernoulli_weight_eq_one 3 (1 / 4 : ℝ)
      have hadd : ∑ v : Fin 3 → ZMod 2,
          ((if 1 < hammingNorm v then
              (1 / 4 : ℝ) ^ hammingNorm v * (1 - (1 / 4 : ℝ)) ^ (3 - hammingNorm v)
            else 0) +
           (if hammingNorm v ≤ 1 then
              (1 / 4 : ℝ) ^ hammingNorm v * (1 - (1 / 4 : ℝ)) ^ (3 - hammingNorm v)
            else 0)) = 1 := by
        rw [Finset.sum_add_distrib]
        calc (∑ v : Fin 3 → ZMod 2,
              if 1 < hammingNorm v then
                (1 / 4 : ℝ) ^ hammingNorm v * (1 - (1 / 4 : ℝ)) ^ (3 - hammingNorm v)
              else 0) +
            (∑ v : Fin 3 → ZMod 2,
              if hammingNorm v ≤ 1 then
                (1 / 4 : ℝ) ^ hammingNorm v * (1 - (1 / 4 : ℝ)) ^ (3 - hammingNorm v)
              else 0)
            = ∑ v : Fin 3 → ZMod 2,
                ((if 1 < hammingNorm v then
                    (1 / 4 : ℝ) ^ hammingNorm v * (1 - (1 / 4 : ℝ)) ^ (3 - hammingNorm v)
                  else 0) +
                 (if hammingNorm v ≤ 1 then
                    (1 / 4 : ℝ) ^ hammingNorm v * (1 - (1 / 4 : ℝ)) ^ (3 - hammingNorm v)
                  else 0)) := (Finset.sum_add_distrib).symm
          _ = ∑ v : Fin 3 → ZMod 2,
                (1 / 4 : ℝ) ^ hammingNorm v * (1 - (1 / 4 : ℝ)) ^ (3 - hammingNorm v) := by
              refine Finset.sum_congr rfl fun v _ ↦ ?_
              by_cases h : 1 < hammingNorm v
              · have hnot : ¬ hammingNorm v ≤ 1 := by omega
                simp [h, hnot]
              · have hle : hammingNorm v ≤ 1 := by omega
                simp [h, hle]
          _ = 1 := htot
      rw [Finset.sum_add_distrib] at hadd
      linarith
    rw [hsplit]
    have hball_sum : (∑ v : Fin 3 → ZMod 2,
        (if hammingNorm v ≤ 1 then
          (1 / 4 : ℝ) ^ hammingNorm v * (1 - (1 / 4 : ℝ)) ^ (3 - hammingNorm v)
        else 0)) = 27 / 32 := by
      let b0 : Fin 3 → ZMod 2 := 0
      let b10 : Fin 3 → ZMod 2 := Pi.single 0 1
      let b11 : Fin 3 → ZMod 2 := Pi.single 1 1
      let b12 : Fin 3 → ZMod 2 := Pi.single 2 1
      have hwt0 : hammingNorm b0 = 0 := by simp [b0]
      have hwt_single : ∀ i : Fin 3,
          hammingNorm (Pi.single i (1 : ZMod 2) : Fin 3 → ZMod 2) = 1 := by
        intro i
        rw [hammingNorm]
        have hf : (Finset.univ.filter fun j : Fin 3 ↦
            (Pi.single i (1 : ZMod 2) : Fin 3 → ZMod 2) j ≠ 0) = {i} := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
            Pi.single_apply]
          by_cases hji : j = i
          · subst hji; simp
          · simp [hji]
        rw [hf, Finset.card_singleton]
      have hsub : (Finset.univ.filter fun v : Fin 3 → ZMod 2 ↦ hammingNorm v ≤ 1) =
          {b0, b10, b11, b12} := by
        ext v
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · intro hv
          by_cases hv0 : v = 0
          · exact Or.inl hv0
          · have hpos : 0 < hammingNorm v := hammingNorm_pos_iff.mpr hv0
            have hwt1 : hammingNorm v = 1 := by omega
            have hne : (Finset.univ.filter fun i : Fin 3 ↦ v i ≠ 0).card = 1 := hwt1
            obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp hne
            have hvi₀ : v = Pi.single i₀ 1 := by
              ext j
              by_cases hj : j = i₀
              · subst hj
                have hjmem : j ∈ Finset.univ.filter fun i : Fin 3 ↦ v i ≠ 0 := by
                  rw [hi₀]; exact Finset.mem_singleton_self j
                have hne0 : v j ≠ 0 := (Finset.mem_filter.mp hjmem).2
                have hvj1 : v j = 1 := by
                  generalize v j = c at hne0 ⊢
                  fin_cases c
                  · exact absurd rfl hne0
                  · rfl
                simp [hvj1]
              · have hjnot : j ∉ Finset.univ.filter fun i : Fin 3 ↦ v i ≠ 0 := by
                  rw [hi₀]; exact Finset.notMem_singleton.mpr hj
                have hvj0 : v j = 0 := by
                  by_contra hne0
                  exact hjnot (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne0⟩)
                simp [hj, hvj0]
            fin_cases i₀
            · exact Or.inr (Or.inl hvi₀)
            · exact Or.inr (Or.inr (Or.inl hvi₀))
            · exact Or.inr (Or.inr (Or.inr hvi₀))
        · rintro (rfl | rfl | rfl | rfl)
          · simp [hwt0]
          · simp [b10, hwt_single 0]
          · simp [b11, hwt_single 1]
          · simp [b12, hwt_single 2]
      rw [← Finset.sum_filter, hsub]
      have h0_not : b0 ∉ ({b10, b11, b12} : Finset (Fin 3 → ZMod 2)) := by
        intro h
        rcases Finset.mem_insert.mp h with h0 | h
        · have hz : (0 : ZMod 2) = 1 := by simpa [b0, b10] using congrFun h0 0
          exact zero_ne_one hz
        rcases Finset.mem_insert.mp h with h1 | h2
        · have hz : (0 : ZMod 2) = 1 := by simpa [b0, b11] using congrFun h1 1
          exact zero_ne_one hz
        · have hz : (0 : ZMod 2) = 1 := by
            simpa [b0, b12] using congrFun (Finset.mem_singleton.mp h2) 2
          exact zero_ne_one hz
      have h10_not : b10 ∉ ({b11, b12} : Finset (Fin 3 → ZMod 2)) := by
        intro h
        rcases Finset.mem_insert.mp h with h1 | h2
        · have hz : (1 : ZMod 2) = 0 := by simpa [b10, b11] using congrFun h1 0
          exact one_ne_zero hz
        · have hz : (1 : ZMod 2) = 0 := by
            simpa [b10, b12] using congrFun (Finset.mem_singleton.mp h2) 0
          exact one_ne_zero hz
      have h11_not : b11 ∉ ({b12} : Finset (Fin 3 → ZMod 2)) := by
        intro h
        have hz : (1 : ZMod 2) = 0 := by
          simpa [b11, b12] using congrFun (Finset.mem_singleton.mp h) 1
        exact one_ne_zero hz
      rw [Finset.sum_insert h0_not, Finset.sum_insert h10_not, Finset.sum_insert h11_not,
        Finset.sum_singleton, hwt0, hwt_single 0, hwt_single 1, hwt_single 2]
      norm_num
    rw [hball_sum]
    norm_num
  exact heq.trans hsum_val

end EliasTheorem

end InformationTheory

