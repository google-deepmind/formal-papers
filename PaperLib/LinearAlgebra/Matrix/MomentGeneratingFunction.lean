module

public import PaperLib.LinearAlgebra.Matrix.Metzler
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Complex.Basic

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Topology.Algebra.Polynomial

/-!
# Matrix Moment Generating Functions and Spectral Poles

This module develops the polynomial representation, analytic-continuation identity, and pole-to-
spectrum theorem for matrix moment generating functions `B(z) = α (z C) (I - z C)⁻¹ 1` associated
to a row vector `α : ι → ℝ` and a finite square matrix `C : Matrix ι ι ℝ`:

1. **Matrix moment sequences and nonnegativity**: `Matrix.momentSeq` (`b_k = α C^k 1`),
   definitional and base-case identities (`Matrix.momentSeq_def`, `Matrix.momentSeq_zero`), and
   nonnegativity for entrywise nonnegative matrices (`Matrix.momentSeq_nonneg`,
   `Matrix.momentSeq_nonneg_of_forall`).
2. **Polynomial numerator and denominator**: `Matrix.resolventGfNum` and `Matrix.resolventGfDen`
   (`det(I - X C)` in `ℂ[X]`), together with complex evaluation formulas
   (`Matrix.resolventGfDen_eval`, `Matrix.resolventGfDen_eval_zero`,
   `Matrix.resolventGfDen_ne_zero`, `Matrix.resolventGfNum_eval`,
   `Matrix.resolventGfNum_eval_zero`).
3. **Analytic-continuation identity**: `Matrix.resolventGf_identity_on_domain` and
   `Matrix.resolventGf_eq_div_on_domain`, showing that if `B` is analytic on a preconnected
   domain `U ⊆ ℂ` containing `0` and agrees with `∑_{k=1}^∞ (α C^k 1) z^k` near `0`, then
   `det(I - z C) * B(z) = (resolventGfNum α C).eval z` on all of `U`.
4. **Spectral poles**: `Matrix.resolventGfPole_mem_spectrum` (every isolated pole `w` of `B` is
   nonzero and satisfies `w⁻¹ ∈ spectrum ℂ (C.map Complex.ofReal)`).

## References

* Oscar Peralta, *Rational arrival processes with strictly positive densities need not be
  Markovian*, arXiv:2603.28047 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace Matrix

open scoped Matrix Topology
open Filter

/-! ### 1. Matrix moment sequences and nonnegativity -/

section Moments

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The `k`-th matrix moment `b_k = α C^k 1` associated to a row vector `α : ι → ℝ` and a
square matrix `C : Matrix ι ι ℝ`. -/
@[expose] noncomputable def momentSeq (α : ι → ℝ) (C : Matrix ι ι ℝ) (k : ℕ) : ℝ :=
  α ⬝ᵥ ((C ^ k) *ᵥ fun _ ↦ (1 : ℝ))

/-- Definitional expansion of `Matrix.momentSeq`. -/
theorem momentSeq_def (α : ι → ℝ) (C : Matrix ι ι ℝ) (k : ℕ) :
    momentSeq α C k = α ⬝ᵥ ((C ^ k) *ᵥ fun _ ↦ (1 : ℝ)) :=
  rfl

/-- At `k = 0`, `momentSeq α C 0` reduces to the row sum `α ⬝ᵥ (fun _ ↦ 1)`. -/
theorem momentSeq_zero (α : ι → ℝ) (C : Matrix ι ι ℝ) :
    momentSeq α C 0 = α ⬝ᵥ fun _ ↦ (1 : ℝ) := by
  rw [momentSeq_def, pow_zero, Matrix.one_mulVec]

/-- Matrix moments `α C^k 1` are nonnegative whenever `α` has nonnegative entries and `C` is
entrywise nonnegative. -/
theorem momentSeq_nonneg {α : ι → ℝ} {C : Matrix ι ι ℝ}
    (hα : ∀ i, 0 ≤ α i) (hC : C.IsEntrywiseNonneg) (k : ℕ) :
    0 ≤ momentSeq α C k := by
  rw [momentSeq_def]
  refine Finset.sum_nonneg fun i _ ↦ mul_nonneg (hα i) ?_
  exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (hC.pow k i j) zero_le_one

/-- Matrix moments `α C^k 1` are nonnegative whenever every entry of `α` and `C` is
nonnegative. -/
theorem momentSeq_nonneg_of_forall {α : ι → ℝ} {C : Matrix ι ι ℝ}
    (hα : ∀ i, 0 ≤ α i) (hC : ∀ i j, 0 ≤ C i j) (k : ℕ) :
    0 ≤ momentSeq α C k :=
  momentSeq_nonneg hα ((isEntrywiseNonneg_iff).mpr hC) k

end Moments

/-! ### 2. Polynomial numerator and denominator of the resolvent generating function -/

section PolynomialFormulas

private noncomputable def matrixOfPoly {ι : Type*}
    (C : Matrix ι ι ℝ) : Matrix ι ι (Polynomial ℂ) :=
  C.map (fun x : ℝ ↦ (Polynomial.C : ℂ →+* Polynomial ℂ) (x : ℂ))

private noncomputable def resolventPoly {ι : Type*} [DecidableEq ι]
    (C : Matrix ι ι ℝ) : Matrix ι ι (Polynomial ℂ) :=
  (1 : Matrix ι ι (Polynomial ℂ)) - (Polynomial.X : Polynomial ℂ) • matrixOfPoly C

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Numerator polynomial `α ((I - X C).adjugate (X C)) 1` in `ℂ[X]` for the matrix resolvent
generating function `B(z) = α (z C) (I - z C)⁻¹ 1`. -/
noncomputable def resolventGfNum (α : ι → ℝ) (C : Matrix ι ι ℝ) : Polynomial ℂ :=
  (fun i ↦ (Polynomial.C : ℂ →+* Polynomial ℂ) (α i : ℂ)) ⬝ᵥ
    (((resolventPoly C).adjugate *
      ((Polynomial.X : Polynomial ℂ) • matrixOfPoly C)) *ᵥ fun _ ↦ (1 : Polynomial ℂ))

/-- Denominator polynomial `det(I - X C)` in `ℂ[X]` for the matrix resolvent generating
function `B(z) = α (z C) (I - z C)⁻¹ 1`. -/
noncomputable def resolventGfDen (C : Matrix ι ι ℝ) : Polynomial ℂ :=
  (resolventPoly C).det

/-- Evaluation of `resolventGfDen C` at `z : ℂ` equals `det(I - z C)`. -/
@[simp]
theorem resolventGfDen_eval (C : Matrix ι ι ℝ) (z : ℂ) :
    (resolventGfDen C).eval z = (1 - z • C.map Complex.ofReal).det := by
  rw [resolventGfDen, ← Polynomial.coe_evalRingHom, RingHom.map_det]
  congr 1
  ext i j
  by_cases hij : i = j <;> simp [resolventPoly, matrixOfPoly, hij] <;> ring

/-- Evaluating `resolventGfDen C` at `z = 0` gives `1`. -/
theorem resolventGfDen_eval_zero (C : Matrix ι ι ℝ) :
    (resolventGfDen C).eval 0 = 1 := by
  simp

/-- The denominator polynomial `resolventGfDen C` is nonzero in `ℂ[X]`. -/
theorem resolventGfDen_ne_zero (C : Matrix ι ι ℝ) :
    resolventGfDen C ≠ 0 := by
  intro h
  have h0 := congrArg (fun p : Polynomial ℂ ↦ p.eval 0) h
  simp at h0

/-- Evaluation of `resolventGfNum α C` at `z : ℂ` equals
`α ((I - z C).adjugate (z C)) 1`. -/
@[simp]
theorem resolventGfNum_eval (α : ι → ℝ) (C : Matrix ι ι ℝ) (z : ℂ) :
    (resolventGfNum α C).eval z =
      (fun i ↦ (α i : ℂ)) ⬝ᵥ
        (((1 - z • C.map Complex.ofReal).adjugate * (z • C.map Complex.ofReal)) *ᵥ
          fun _ ↦ (1 : ℂ)) := by
  let ev := Polynomial.evalRingHom z
  have hmap : ev.mapMatrix (resolventPoly C) = 1 - z • C.map Complex.ofReal := by
    ext i j
    by_cases hij : i = j <;> simp [ev, resolventPoly, matrixOfPoly, hij] <;> ring
  have hadj :
      ev.mapMatrix (resolventPoly C).adjugate =
        (1 - z • C.map Complex.ofReal).adjugate := by
    rw [RingHom.map_adjugate, hmap]
  change ev (resolventGfNum α C) = _
  simp only [resolventGfNum, dotProduct, Matrix.mulVec, Matrix.mul_apply, map_sum, map_mul,
    Matrix.smul_apply, smul_eq_mul, mul_one]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 1
  · simp [ev]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hadj_ir := congrFun (congrFun hadj i) r
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply] at hadj_ir
  rw [hadj_ir]
  simp [ev, matrixOfPoly]

/-- Evaluating `resolventGfNum α C` at `z = 0` gives `0`. -/
theorem resolventGfNum_eval_zero (α : ι → ℝ) (C : Matrix ι ι ℝ) :
    (resolventGfNum α C).eval 0 = 0 := by
  simp

end PolynomialFormulas

/-! ### 3. Analytic-continuation identity on preconnected domains -/

section AnalyticIdentity

private theorem polynomial_analyticOnNhd (p : Polynomial ℂ) (s : Set ℂ) :
    AnalyticOnNhd ℂ (fun z : ℂ ↦ p.eval z) s := by
  refine p.induction_on' (fun p q hp hq ↦ ?_) (fun n a ↦ ?_)
  · have hadd : (fun z : ℂ ↦ (p + q).eval z) = fun z ↦ p.eval z + q.eval z :=
      funext fun z ↦ Polynomial.eval_add
    rw [hadd]
    exact fun z hz ↦ (hp z hz).add (hq z hz)
  · have hmon : (fun z : ℂ ↦ (Polynomial.monomial n a).eval z) = fun z ↦ a * z ^ n :=
      funext fun z ↦ Polynomial.eval_monomial
    rw [hmon]
    exact fun _ _ ↦ analyticAt_const.mul (analyticAt_id.pow n)

private theorem tendsto_finset_sum_aux {β : Type*} (s : Finset β) {f : β → ℕ → ℂ} {L : β → ℂ}
    (hf : ∀ b ∈ s, Tendsto (f b) atTop (𝓝 (L b))) :
    Tendsto (fun n ↦ ∑ b ∈ s, f b n) atTop (𝓝 (∑ b ∈ s, L b)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert b s hb ih =>
    simp only [Finset.sum_insert hb]
    exact (hf b (Finset.mem_insert_self b s)).add
      (ih fun c hc ↦ hf c (Finset.mem_insert_of_mem hc))

private theorem one_sub_mul_geom_sum_matrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (N : ℕ) :
    (1 - A) * (∑ k ∈ Finset.range N, A ^ k) = 1 - A ^ N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, mul_add, ih, pow_succ']
    noncomm_ring

private theorem norm_pow_matrix_entry_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C : Matrix ι ι ℂ) (M : ℝ) (hM : ∀ i j, ‖C i j‖ ≤ M) (hM0 : 0 ≤ M) :
    ∀ (k : ℕ) (i j : ι), ‖(C ^ k) i j‖ ≤ ((Fintype.card ι : ℝ) * M) ^ k := by
  intro k
  induction k with
  | zero =>
    intro i j
    by_cases hij : i = j <;> simp [hij]
  | succ k ih =>
    intro i j
    rw [pow_succ', Matrix.mul_apply, pow_succ']
    calc ‖∑ r : ι, C i r * (C ^ k) r j‖
        ≤ ∑ r : ι, ‖C i r * (C ^ k) r j‖ := norm_sum_le _ _
      _ = ∑ r : ι, ‖C i r‖ * ‖(C ^ k) r j‖ := by
          refine Finset.sum_congr rfl fun r _ ↦ norm_mul _ _
      _ ≤ ∑ _r : ι, M * ((Fintype.card ι : ℝ) * M) ^ k := by
          refine Finset.sum_le_sum fun r _ ↦ mul_le_mul (hM i r) (ih r j) (norm_nonneg _) hM0
      _ = (Fintype.card ι : ℝ) * M * ((Fintype.card ι : ℝ) * M) ^ k := by
          simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]

private theorem tendsto_pow_smul_matrix_entry_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C : Matrix ι ι ℂ) {z : ℂ}
    (hz : ‖z‖ * ((Fintype.card ι : ℝ) * (∑ i : ι, ∑ j : ι, ‖C i j‖) + 1) < 1)
    (i j : ι) :
    Tendsto (fun N : ℕ ↦ (((z • C) ^ N) i j)) atTop (𝓝 0) := by
  let S : ℝ := ∑ a : ι, ∑ b : ι, ‖C a b‖
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun a _ ↦ Finset.sum_nonneg fun b _ ↦ norm_nonneg _
  have hC_le : ∀ a b, ‖C a b‖ ≤ S := fun a b ↦ by
    have hb : ‖C a b‖ ≤ ∑ b' : ι, ‖C a b'‖ :=
      Finset.single_le_sum (fun b' _ ↦ norm_nonneg _) (Finset.mem_univ b)
    exact hb.trans (Finset.single_le_sum
      (fun a' _ ↦ Finset.sum_nonneg fun b' _ ↦ norm_nonneg _) (Finset.mem_univ a))
  let q : ℝ := ‖z‖ * ((Fintype.card ι : ℝ) * S)
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q < 1 := by
    have hle : (Fintype.card ι : ℝ) * S ≤ (Fintype.card ι : ℝ) * S + 1 := by linarith
    have hmul : ‖z‖ * ((Fintype.card ι : ℝ) * S) ≤
        ‖z‖ * ((Fintype.card ι : ℝ) * S + 1) :=
      mul_le_mul_of_nonneg_left hle (norm_nonneg _)
    linarith
  have hpow : ∀ N : ℕ, ‖((z • C) ^ N) i j‖ ≤ q ^ N := by
    intro N
    have hsmul : (z • C) ^ N = z ^ N • (C ^ N) := by
      induction N with
      | zero => simp
      | succ N ih =>
        rw [pow_succ (z • C) N, ih, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
          ← pow_succ z N, ← pow_succ C N]
    rw [hsmul, Matrix.smul_apply, smul_eq_mul, norm_mul, norm_pow]
    have hCpow := norm_pow_matrix_entry_le C S hC_le hS0 N i j
    calc ‖z‖ ^ N * ‖(C ^ N) i j‖
        ≤ ‖z‖ ^ N * ((Fintype.card ι : ℝ) * S) ^ N :=
          mul_le_mul_of_nonneg_left hCpow (pow_nonneg (norm_nonneg _) _)
      _ = q ^ N := by rw [← mul_pow]
  have hq_lim : Tendsto (fun N : ℕ ↦ q ^ N) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1
  exact tendsto_zero_iff_norm_tendsto_zero.mpr
    (squeeze_zero (fun _ ↦ norm_nonneg _) hpow hq_lim)

/-- Analytic-continuation identity: if `B` is analytic on a preconnected set `U ⊆ ℂ` containing
`0` and agrees with `∑_{k=1}^∞ (α C^k 1) z^k` on some open disk around `0`, then
`det(I - z C) * B(z) = (resolventGfNum α C).eval z` for every `z ∈ U`. -/
theorem resolventGf_identity_on_domain {ι : Type*} [Fintype ι] [DecidableEq ι]
    (α : ι → ℝ) (C : Matrix ι ι ℝ)
    {U : Set ℂ} (hU_conn : IsPreconnected U) (h0 : (0 : ℂ) ∈ U)
    {B : ℂ → ℂ} (hB_ana : AnalyticOnNhd ℂ B U)
    (hB_series : ∃ r : ℝ, 0 < r ∧ ∀ z : ℂ, ‖z‖ < r →
      HasSum (fun k : ℕ ↦ (momentSeq α C (k + 1) : ℂ) * z ^ (k + 1)) (B z)) :
    ∀ z ∈ U, (resolventGfDen C).eval z * B z = (resolventGfNum α C).eval z := by
  obtain ⟨r, hr0, hr_sum⟩ := hB_series
  let Cℂ : Matrix ι ι ℂ := C.map Complex.ofReal
  let αℂ : ι → ℂ := fun i ↦ (α i : ℂ)
  let oneℂ : ι → ℂ := fun _ ↦ 1
  let K : ℝ := (Fintype.card ι : ℝ) * (∑ i : ι, ∑ j : ι, ‖Cℂ i j‖) + 1
  have hK : 0 < K := by positivity
  let δ : ℝ := min r (K⁻¹)
  have hδ : 0 < δ := lt_min hr0 (inv_pos.mpr hK)
  have hlocal : ∀ z : ℂ, ‖z‖ < δ →
      (resolventGfDen C).eval z * B z = (resolventGfNum α C).eval z := by
    intro z hz
    have hzr : ‖z‖ < r := lt_of_lt_of_le hz (min_le_left _ _)
    have hzinv : ‖z‖ < K⁻¹ := lt_of_lt_of_le hz (min_le_right _ _)
    have hzK : ‖z‖ * K < 1 := by
      calc ‖z‖ * K < K⁻¹ * K := mul_lt_mul_of_pos_right hzinv hK
        _ = 1 := inv_mul_cancel₀ hK.ne'
    have hsum := hr_sum z hzr
    have hlhs_tend :
        Tendsto (fun N : ℕ ↦ (resolventGfDen C).eval z *
          ∑ k ∈ Finset.range N, (momentSeq α C (k + 1) : ℂ) * z ^ (k + 1))
          atTop (𝓝 ((resolventGfDen C).eval z * B z)) :=
      hsum.tendsto_sum_nat.const_mul _
    have halg : ∀ N : ℕ,
        (resolventGfDen C).eval z *
            ∑ k ∈ Finset.range N, (momentSeq α C (k + 1) : ℂ) * z ^ (k + 1) =
          (resolventGfNum α C).eval z -
            αℂ ⬝ᵥ (((1 - z • Cℂ).adjugate * (z • Cℂ) ^ (N + 1)) *ᵥ oneℂ) := by
      intro N
      let A : Matrix ι ι ℂ := z • Cℂ
      have hgeom : (1 - A) * (∑ k ∈ Finset.range N, A ^ k) = 1 - A ^ N :=
        one_sub_mul_geom_sum_matrix A N
      have hdet_mul :
          (1 - A).det • (∑ k ∈ Finset.range N, A ^ k) =
            (1 - A).adjugate - (1 - A).adjugate * A ^ N := by
        calc (1 - A).det • (∑ k ∈ Finset.range N, A ^ k)
            = ((1 - A).det • (1 : Matrix ι ι ℂ)) * (∑ k ∈ Finset.range N, A ^ k) := by
              rw [Matrix.smul_mul, Matrix.one_mul]
          _ = ((1 - A).adjugate * (1 - A)) * (∑ k ∈ Finset.range N, A ^ k) := by
              rw [Matrix.adjugate_mul]
          _ = (1 - A).adjugate * ((1 - A) * (∑ k ∈ Finset.range N, A ^ k)) := by
              rw [Matrix.mul_assoc]
          _ = (1 - A).adjugate * (1 - A ^ N) := by rw [hgeom]
          _ = (1 - A).adjugate - (1 - A).adjugate * A ^ N := by
              rw [Matrix.mul_sub, Matrix.mul_one]
      have hdet_mul_A :
          (1 - A).det • (∑ k ∈ Finset.range N, A ^ (k + 1)) =
            (1 - A).adjugate * A - (1 - A).adjugate * A ^ (N + 1) := by
        have hsumA :
            (∑ k ∈ Finset.range N, A ^ k) * A = ∑ k ∈ Finset.range N, A ^ (k + 1) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ ↦ (pow_succ A k).symm
        calc (1 - A).det • (∑ k ∈ Finset.range N, A ^ (k + 1))
            = (1 - A).det • ((∑ k ∈ Finset.range N, A ^ k) * A) := by rw [hsumA]
          _ = ((1 - A).det • (∑ k ∈ Finset.range N, A ^ k)) * A := by rw [Matrix.smul_mul]
          _ = ((1 - A).adjugate - (1 - A).adjugate * A ^ N) * A := by rw [hdet_mul]
          _ = (1 - A).adjugate * A - (1 - A).adjugate * A ^ (N + 1) := by
              rw [Matrix.sub_mul, Matrix.mul_assoc, ← pow_succ]
      have hdot := congrArg (fun M : Matrix ι ι ℂ ↦ αℂ ⬝ᵥ (M *ᵥ oneℂ)) hdet_mul_A
      have hterm : ∀ k : ℕ,
          αℂ ⬝ᵥ ((A ^ (k + 1)) *ᵥ oneℂ) =
            (momentSeq α C (k + 1) : ℂ) * z ^ (k + 1) := by
        intro k
        have hApow : A ^ (k + 1) = z ^ (k + 1) • ((C ^ (k + 1)).map Complex.ofReal) := by
          have h1 : A ^ (k + 1) = z ^ (k + 1) • Cℂ ^ (k + 1) := by
            induction (k + 1) with
            | zero => simp
            | succ m ih =>
              rw [pow_succ (z • Cℂ) m, ih, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
                ← pow_succ z m, ← pow_succ Cℂ m]
          have h2 : Cℂ ^ (k + 1) = (C ^ (k + 1)).map Complex.ofReal := by
            induction (k + 1) with
            | zero =>
              ext i j
              by_cases hij : i = j <;> simp [hij]
            | succ m ih =>
              rw [pow_succ, pow_succ, ih]
              ext i j
              simp [Cℂ, Matrix.mul_apply]
          rw [h1, h2]
        rw [hApow, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, mul_comm]
        congr 1
        simp only [momentSeq_def, dotProduct, Matrix.mulVec, mul_one,
          Complex.ofReal_sum, Complex.ofReal_mul, αℂ, oneℂ, Matrix.map_apply]
      have hlhs_eq :
          αℂ ⬝ᵥ (((1 - A).det • (∑ k ∈ Finset.range N, A ^ (k + 1))) *ᵥ oneℂ) =
            (resolventGfDen C).eval z *
              ∑ k ∈ Finset.range N, (momentSeq α C (k + 1) : ℂ) * z ^ (k + 1) := by
        rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, resolventGfDen_eval]
        congr 1
        rw [Matrix.sum_mulVec, dotProduct_sum]
        refine Finset.sum_congr rfl fun k _ ↦ hterm k
      have hrhs_eq :
          αℂ ⬝ᵥ (((1 - A).adjugate * A - (1 - A).adjugate * A ^ (N + 1)) *ᵥ oneℂ) =
            (resolventGfNum α C).eval z -
              αℂ ⬝ᵥ (((1 - A).adjugate * A ^ (N + 1)) *ᵥ oneℂ) := by
        rw [Matrix.sub_mulVec, dotProduct_sub, resolventGfNum_eval]
      rw [hlhs_eq, hrhs_eq] at hdot
      exact hdot
    have hrhs_tend :
        Tendsto (fun N : ℕ ↦ (resolventGfNum α C).eval z -
          αℂ ⬝ᵥ (((1 - z • Cℂ).adjugate * (z • Cℂ) ^ (N + 1)) *ᵥ oneℂ))
          atTop (𝓝 ((resolventGfNum α C).eval z)) := by
      have herr : Tendsto (fun N : ℕ ↦
          αℂ ⬝ᵥ (((1 - z • Cℂ).adjugate * (z • Cℂ) ^ (N + 1)) *ᵥ oneℂ)) atTop (𝓝 0) := by
        simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, mul_one, oneℂ]
        have hzero : (0 : ℂ) = ∑ _i : ι, (0 : ℂ) := by simp
        rw [hzero]
        refine tendsto_finset_sum_aux Finset.univ fun i _ ↦ ?_
        rw [← mul_zero (αℂ i)]
        refine tendsto_const_nhds.mul ?_
        have hzero2 : (0 : ℂ) = ∑ _j : ι, (0 : ℂ) := by simp
        rw [hzero2]
        refine tendsto_finset_sum_aux Finset.univ fun j _ ↦ ?_
        rw [hzero2]
        refine tendsto_finset_sum_aux Finset.univ fun r _ ↦ ?_
        rw [← mul_zero ((1 - z • Cℂ).adjugate i r)]
        refine tendsto_const_nhds.mul ?_
        have htr := tendsto_pow_smul_matrix_entry_zero Cℂ hzK r j
        exact htr.comp (tendsto_add_atTop_nat 1)
      simpa using tendsto_const_nhds.sub herr
    simp_rw [halg] at hlhs_tend
    exact tendsto_nhds_unique hlhs_tend hrhs_tend
  let f : ℂ → ℂ := fun z ↦ (resolventGfDen C).eval z * B z - (resolventGfNum α C).eval z
  have hf_ana : AnalyticOnNhd ℂ f U :=
    ((polynomial_analyticOnNhd (resolventGfDen C) U).mul hB_ana).sub
      (polynomial_analyticOnNhd (resolventGfNum α C) U)
  have hf_ev : f =ᶠ[𝓝 0] 0 := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hδ] with z hz
    simp only [Metric.mem_ball, dist_zero_right] at hz
    dsimp [f]
    rw [hlocal z hz, sub_self]
  have hf_eq := hf_ana.eqOn_zero_of_preconnected_of_eventuallyEq_zero hU_conn h0 hf_ev
  intro z hzU
  exact sub_eq_zero.mp (hf_eq hzU)

/-- Rational expression for an analytic continuation `B` of `∑_{k=1}^∞ (α C^k 1) z^k` away
from the roots of `det(I - z C)`. -/
theorem resolventGf_eq_div_on_domain {ι : Type*} [Fintype ι] [DecidableEq ι]
    (α : ι → ℝ) (C : Matrix ι ι ℝ)
    {U : Set ℂ} (hU_conn : IsPreconnected U) (h0 : (0 : ℂ) ∈ U)
    {B : ℂ → ℂ} (hB_ana : AnalyticOnNhd ℂ B U)
    (hB_series : ∃ r : ℝ, 0 < r ∧ ∀ z : ℂ, ‖z‖ < r →
      HasSum (fun k : ℕ ↦ (momentSeq α C (k + 1) : ℂ) * z ^ (k + 1)) (B z))
    {z : ℂ} (hzU : z ∈ U) (hden : (resolventGfDen C).eval z ≠ 0) :
    B z = (resolventGfNum α C).eval z / (resolventGfDen C).eval z := by
  have hid := resolventGf_identity_on_domain α C hU_conn h0 hB_ana hB_series z hzU
  exact (eq_div_iff hden).mpr (by rw [mul_comm]; exact hid)

end AnalyticIdentity

/-! ### 4. Spectral characterization of isolated poles -/

section SpectralPoles

/-- Every isolated pole `w` of an analytic continuation `B` of `∑_{k=1}^∞ (α C^k 1) z^k` on a
preconnected domain `U ∋ 0` is nonzero and satisfies `w⁻¹ ∈ spectrum ℂ (C.map Complex.ofReal)`. -/
theorem resolventGfPole_mem_spectrum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (α : ι → ℝ) (C : Matrix ι ι ℝ)
    {U : Set ℂ} (hU_conn : IsPreconnected U) (h0 : (0 : ℂ) ∈ U)
    {B : ℂ → ℂ} (hB_ana : AnalyticOnNhd ℂ B U)
    (hB_series : ∃ r : ℝ, 0 < r ∧ ∀ z : ℂ, ‖z‖ < r →
      HasSum (fun k : ℕ ↦ (momentSeq α C (k + 1) : ℂ) * z ^ (k + 1)) (B z))
    {w : ℂ} (hw_punct : ∃ δ : ℝ, 0 < δ ∧ Metric.ball w δ \ {w} ⊆ U)
    (hw_pole : Tendsto (fun z : ℂ ↦ ‖B z‖) (𝓝[≠] w) atTop) :
    w ≠ 0 ∧ w⁻¹ ∈ spectrum ℂ (C.map Complex.ofReal) := by
  have hQ_zero : (resolventGfDen C).eval w = 0 := by
    by_contra hQw
    obtain ⟨δ, hδ0, hball⟩ := hw_punct
    have hcont : ContinuousAt
        (fun z : ℂ ↦ (resolventGfNum α C).eval z / (resolventGfDen C).eval z) w :=
      (Polynomial.continuous (resolventGfNum α C)).continuousAt.div
        (Polynomial.continuous (resolventGfDen C)).continuousAt hQw
    have hev_ne : ∀ᶠ z in 𝓝[≠] w, (resolventGfDen C).eval z ≠ 0 := by
      have hopen : IsOpen {z : ℂ | (resolventGfDen C).eval z ≠ 0} :=
        isOpen_ne_fun (Polynomial.continuous (resolventGfDen C)) continuous_const
      exact nhdsWithin_le_nhds (hopen.mem_nhds hQw)
    have hev_ball : ∀ᶠ z in 𝓝[≠] w, z ∈ Metric.ball w δ \ {w} := by
      refine eventually_nhdsWithin_iff.mpr ?_
      filter_upwards [Metric.ball_mem_nhds w hδ0] with z hz hne
      exact ⟨hz, hne⟩
    have hev_eq : ∀ᶠ z in 𝓝[≠] w,
        ‖B z‖ = ‖(resolventGfNum α C).eval z / (resolventGfDen C).eval z‖ := by
      filter_upwards [hev_ne, hev_ball] with z hQz hzm
      rw [resolventGf_eq_div_on_domain α C hU_conn h0 hB_ana hB_series (hball hzm) hQz]
    have hlim :
        Tendsto (fun z : ℂ ↦ ‖B z‖) (𝓝[≠] w)
          (𝓝 ‖(resolventGfNum α C).eval w / (resolventGfDen C).eval w‖) :=
      (hcont.norm.tendsto.mono_left nhdsWithin_le_nhds).congr' (hev_eq.mono fun _ h ↦ h.symm)
    exact not_tendsto_nhds_of_tendsto_atTop hw_pole _ hlim
  have hw0 : w ≠ 0 := by
    intro h0w
    rw [h0w, resolventGfDen_eval_zero] at hQ_zero
    exact one_ne_zero hQ_zero
  refine ⟨hw0, ?_⟩
  rw [resolventGfDen_eval] at hQ_zero
  have hfactor : 1 - w • C.map Complex.ofReal = w • (w⁻¹ • 1 - C.map Complex.ofReal) := by
    rw [smul_sub, smul_smul, mul_inv_cancel₀ hw0, one_smul]
  rw [hfactor, Matrix.det_smul, mul_eq_zero] at hQ_zero
  have hdet0 : (w⁻¹ • (1 : Matrix ι ι ℂ) - C.map Complex.ofReal).det = 0 := by
    rcases hQ_zero with hpow | hdet
    · exact (pow_ne_zero _ hw0 hpow).elim
    · exact hdet
  rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, Matrix.isUnit_iff_isUnit_det]
  simp only [hdet0, isUnit_zero_iff]
  exact zero_ne_one

end SpectralPoles

end Matrix

end
