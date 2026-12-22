module

public import PaperLib.Combinatorics.SimpleGraph.DiscrepancyMatrix
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import PaperLib.LinearAlgebra.Matrix.SpectralPart
import PaperLib.Optimization.Conic.FrobeniusRoundingSDP
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Sparse and Medium Density Lower Bounds for Positive Discrepancy

Quantitative lower bounds on `SimpleGraph.positiveDiscrepancy` in the sparse
($1 \le \bar{d}(G) \le |V|^{2/3}$) and medium ($|V|^{2/3} \le \bar{d}(G) \le |V|^{4/5}$) regimes,
proved unconditionally under standard Lean axioms via Frobenius-regularized SDP duality and
negative-eigenvalue spectral moment bounds.

## Main results

- `PaperLib.SimpleGraph.positiveDiscrepancy_sparse_branch_bound`: `c * d ^ (1 / 2) * |V|` lower
  bound for `1 ≤ d ≤ |V| ^ (2 / 3)`.
- `PaperLib.SimpleGraph.positiveDiscrepancy_medium_branch_bound`: `c * |V| ^ 2 / d` lower bound
  for `|V| ^ (2 / 3) ≤ d ≤ |V| ^ (4 / 5)`.

## References

* E. Räty, B. Sudakov, and I. Tomon, *Positive discrepancy, MaxCut, and eigenvalues of graphs*,
  Trans. Amer. Math. Soc. 379 (2026), 2111–2140, Theorem 1.2.
* M. X. Goemans and D. P. Williamson, *Improved approximation algorithms for maximum cut and
  satisfiability problems using semidefinite programming*, J. Assoc. Comput. Mach. 42 (1995),
  no. 6, 1115–1145.
* Leyou Xu, Bo Zhou, *Positive discrepancy of graphs far from Turán graphs*, arXiv:2610.02681
  (2026) (source licensed under CC BY 4.0).
-/

public section

open scoped BigOperators Finset Matrix

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

universe u

section SpectralFilter

private lemma trace_transpose_mul_eq {U : Type*} [Fintype U] (A B : Matrix U U ℝ) :
    (Aᵀ * B).trace = ∑ i, ∑ j, A i j * B i j := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
  exact Finset.sum_comm

private lemma trace_transpose_mul_self_nonneg {U : Type*} [Fintype U] (A : Matrix U U ℝ) :
    0 ≤ (Aᵀ * A).trace := (trace_transpose_mul_eq A A).symm ▸
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _

private lemma trace_transpose_mul_le_sqrt_mul_sqrt {U : Type*} [Fintype U] (A B : Matrix U U ℝ) :
    (Aᵀ * B).trace ≤ Real.sqrt (Aᵀ * A).trace * Real.sqrt (Bᵀ * B).trace := by
  have htr (X Y : Matrix U U ℝ) : (Xᵀ * Y).trace = ∑ p : U × U, X p.1 p.2 * Y p.1 p.2 := by
    rw [trace_transpose_mul_eq, Fintype.sum_prod_type]
  have hsq (X : Matrix U U ℝ) : (Xᵀ * X).trace = ∑ p : U × U, X p.1 p.2 ^ 2 := by
    simpa only [sq] using htr X X
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun p : U × U ↦ A p.1 p.2) (fun p : U × U ↦ B p.1 p.2)
  rw [← htr A B, ← hsq A, ← hsq B] at hcs
  rw [← Real.sqrt_mul (trace_transpose_mul_self_nonneg A)]; exact Real.le_sqrt_of_sq_le hcs

private lemma herm_transpose_eq {U : Type*} {H : Matrix U U ℝ} (hH : H.IsHermitian) :
    Hᵀ = H := by
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hH.eq

variable {U : Type*} [Fintype U] [DecidableEq U]

private noncomputable def specFilter {H : Matrix U U ℝ} (hH : H.IsHermitian) (f : ℝ → ℝ) :
    Matrix U U ℝ := (hH.eigenvectorUnitary : Matrix U U ℝ) *
  Matrix.diagonal (fun i ↦ f (hH.eigenvalues i)) * (hH.eigenvectorUnitary : Matrix U U ℝ)ᵀ

private lemma eigenvectorUnitary_t_mul {H : Matrix U U ℝ} (hH : H.IsHermitian) :
    (hH.eigenvectorUnitary : Matrix U U ℝ)ᵀ * (hH.eigenvectorUnitary : Matrix U U ℝ) = 1 := by
  simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
    Unitary.coe_star_mul_self hH.eigenvectorUnitary

private lemma eigenvectorUnitary_mul_t {H : Matrix U U ℝ} (hH : H.IsHermitian) :
    (hH.eigenvectorUnitary : Matrix U U ℝ) * (hH.eigenvectorUnitary : Matrix U U ℝ)ᵀ = 1 := by
  simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
    Unitary.coe_mul_star_self hH.eigenvectorUnitary

private lemma specFilter_id {H : Matrix U U ℝ} (hH : H.IsHermitian) : specFilter hH id = H := by
  simpa [specFilter, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
    RCLike.ofReal_real_eq_id, Unitary.conjStarAlgAut_apply] using hH.spectral_theorem.symm

private lemma specFilter_transpose {H : Matrix U U ℝ} (hH : H.IsHermitian) (f : ℝ → ℝ) :
    (specFilter hH f)ᵀ = specFilter hH f := by simp [specFilter, Matrix.mul_assoc]

private lemma specFilter_posSemidef {H : Matrix U U ℝ} (hH : H.IsHermitian) (f : ℝ → ℝ)
    (hf : ∀ i, 0 ≤ f (hH.eigenvalues i)) : (specFilter hH f).PosSemidef := by
  let D := Matrix.diagonal fun i ↦ Real.sqrt (f (hH.eigenvalues i))
  refine (?_ : (D * (hH.eigenvectorUnitary : Matrix U U ℝ)ᵀ)ᴴ * _ = specFilter hH f) ▸
    Matrix.posSemidef_conjTranspose_mul_self _
  have hDt : Dᵀ = D := Matrix.diagonal_transpose _
  simp only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
    Matrix.transpose_transpose, hDt, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc D D, show D * D = Matrix.diagonal fun i ↦ f (hH.eigenvalues i) by
    rw [Matrix.diagonal_mul_diagonal]; congr 1; ext i; exact Real.mul_self_sqrt (hf i),
    ← Matrix.mul_assoc]; rfl

private lemma specFilter_mul {H : Matrix U U ℝ} (hH : H.IsHermitian) (f g : ℝ → ℝ) :
    specFilter hH f * specFilter hH g = specFilter hH (fun t ↦ f t * g t) := by
  let Ue := (hH.eigenvectorUnitary : Matrix U U ℝ)
  change (Ue * _ * Ueᵀ) * (Ue * _ * Ueᵀ) = Ue * _ * Ueᵀ
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Ueᵀ Ue, eigenvectorUnitary_t_mul hH, Matrix.one_mul,
    ← Matrix.mul_assoc _ _ Ueᵀ, Matrix.diagonal_mul_diagonal, ← Matrix.mul_assoc]

private lemma specFilter_sq {H : Matrix U U ℝ} (hH : H.IsHermitian) (f : ℝ → ℝ) :
    specFilter hH f * specFilter hH f = specFilter hH (fun t ↦ f t ^ 2) := by
  rw [specFilter_mul]; exact congrArg (specFilter hH) (by ext t; ring)

private lemma specFilter_cube {H : Matrix U U ℝ} (hH : H.IsHermitian) (f : ℝ → ℝ) :
    specFilter hH f * specFilter hH f * specFilter hH f = specFilter hH (fun t ↦ f t ^ 3) := by
  rw [specFilter_mul, specFilter_mul]; exact congrArg (specFilter hH) (by ext t; ring)

private lemma specFilter_add {H : Matrix U U ℝ} (hH : H.IsHermitian) (f g : ℝ → ℝ) :
    specFilter hH f + specFilter hH g = specFilter hH (fun t ↦ f t + g t) := by
  simp only [specFilter, ← Matrix.mul_add, ← Matrix.add_mul]; congr 2; ext i j
  by_cases hij : i = j <;> simp [hij]

private lemma specFilter_sub {H : Matrix U U ℝ} (hH : H.IsHermitian) (f g : ℝ → ℝ) :
    specFilter hH f - specFilter hH g = specFilter hH (fun t ↦ f t - g t) := by
  simp only [specFilter, ← Matrix.mul_sub, ← Matrix.sub_mul]; congr 2; ext i j
  by_cases hij : i = j <;> simp [hij]

private lemma specFilter_const {H : Matrix U U ℝ} (hH : H.IsHermitian) (c : ℝ) :
    specFilter hH (fun _ ↦ c) = c • (1 : Matrix U U ℝ) := by
  rw [specFilter, show Matrix.diagonal (fun _ : U ↦ c) = c • (1 : Matrix U U ℝ) by
    ext i j; by_cases hij : i = j <;> simp [hij], Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_one, eigenvectorUnitary_mul_t hH]

private lemma specFilter_trace {H : Matrix U U ℝ} (hH : H.IsHermitian) (f : ℝ → ℝ) :
    (specFilter hH f).trace = ∑ i, f (hH.eigenvalues i) := by
  rw [specFilter, Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc,
    eigenvectorUnitary_t_mul hH, Matrix.mul_one, Matrix.trace_diagonal]

private lemma specFilter_congr {H : Matrix U U ℝ} (hH : H.IsHermitian) {f g : ℝ → ℝ}
    (hfg : ∀ i, f (hH.eigenvalues i) = g (hH.eigenvalues i)) :
    specFilter hH f = specFilter hH g := by
  simp only [specFilter]; congr 2; ext i j; by_cases hij : i = j <;> simp [hij, hfg]

private lemma trace_sq_eq_sum_eig {H : Matrix U U ℝ} (hH : H.IsHermitian) :
    (Hᵀ * H).trace = ∑ i, hH.eigenvalues i ^ 2 := by
  conv_lhs => rw [herm_transpose_eq hH, ← specFilter_id hH, specFilter_sq hH id, specFilter_trace]
  rfl

private lemma trace_cube_eq_sum_eig {H : Matrix U U ℝ} (hH : H.IsHermitian) :
    (H * H * H).trace = ∑ i, hH.eigenvalues i ^ 3 := by
  conv_lhs => rw [← specFilter_id hH, specFilter_cube hH id, specFilter_trace]
  rfl

omit [DecidableEq U] in
private lemma trace_mul_sq_le_young {T P : Matrix U U ℝ} (hT : T.PosSemidef) (hP : P.PosSemidef) :
    (T * (P * P)).trace ≤ (1 / 3 : ℝ) * (T * T * T).trace + (2 / 3 : ℝ) * (P * P * P).trace := by
  classical
  let UT := (hT.1.eigenvectorUnitary : Matrix U U ℝ); let τ := hT.1.eigenvalues
  let UP := (hP.1.eigenvectorUnitary : Matrix U U ℝ); let π := hP.1.eigenvalues
  let Q : Matrix U U ℝ := UTᵀ * UP
  have hQ1 : Q * Qᵀ = 1 := by
    dsimp only [Q]
    rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc,
      ← Matrix.mul_assoc UP UPᵀ, eigenvectorUnitary_mul_t hP.1, Matrix.one_mul,
      eigenvectorUnitary_t_mul hT.1]
  have hQ2 : Qᵀ * Q = 1 := by
    dsimp only [Q]
    rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc,
      ← Matrix.mul_assoc UT UTᵀ, eigenvectorUnitary_mul_t hT.1, Matrix.one_mul,
      eigenvectorUnitary_t_mul hP.1]
  have hrow (i : U) : ∑ j, Q i j ^ 2 = 1 := by
    simpa [Matrix.mul_apply, Matrix.transpose_apply, sq] using congrFun (congrFun hQ1 i) i
  have hcol (j : U) : ∑ i, Q i j ^ 2 = 1 := by
    simpa [Matrix.mul_apply, Matrix.transpose_apply, sq] using congrFun (congrFun hQ2 j) j
  have htr_TPP : (T * (P * P)).trace = ∑ i, ∑ j, Q i j ^ 2 * (τ i * π j ^ 2) := by
    have hP2 : P * P = specFilter hP.1 (fun t ↦ t ^ 2) := by
      conv_lhs => rw [← specFilter_id hP.1, specFilter_sq hP.1 id]
      rfl
    have hT2 : T * (P * P) = UT * (Matrix.diagonal τ * Q *
        Matrix.diagonal (fun j ↦ π j ^ 2) * UPᵀ) := by
      conv_lhs => rw [← specFilter_id hT.1, hP2]
      simp only [specFilter, UT, UP, τ, π, Q, id_eq, Matrix.mul_assoc]
    rw [hT2, Matrix.trace_mul_comm, Matrix.mul_assoc (Matrix.diagonal τ * Q * _),
      show UPᵀ * UT = Qᵀ by simp only [Q, Matrix.transpose_mul, Matrix.transpose_transpose]]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.diagonal_apply,
      Matrix.transpose_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_eq_single j (fun _ _ h ↦ by simp [h]) (fun h ↦ absurd (Finset.mem_univ j) h)]
    simp only [↓reduceIte]; ring
  rw [htr_TPP, trace_cube_eq_sum_eig hT.1, trace_cube_eq_sum_eig hP.1]
  have hpt (i j : U) : Q i j ^ 2 * (τ i * π j ^ 2) ≤
      Q i j ^ 2 * ((1 / 3 : ℝ) * τ i ^ 3) + Q i j ^ 2 * ((2 / 3 : ℝ) * π j ^ 3) := by
    have hineq : τ i * π j ^ 2 ≤ 1 / 3 * τ i ^ 3 + 2 / 3 * π j ^ 3 := by
      have hpos : 0 ≤ τ i + 2 * π j := by
        linarith only [hT.eigenvalues_nonneg i, hP.eigenvalues_nonneg j]
      nlinarith only [mul_nonneg hpos (sq_nonneg (τ i - π j))]
    exact (mul_le_mul_of_nonneg_left hineq (sq_nonneg _)).trans_eq (by ring)
  refine (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hpt i j).trans_eq ?_
  simp_rw [Finset.sum_add_distrib]
  rw [show ∑ i, ∑ j, Q i j ^ 2 * ((1 / 3 : ℝ) * τ i ^ 3) = (1 / 3 : ℝ) * ∑ i, τ i ^ 3 by
      simp_rw [← Finset.sum_mul, hrow, one_mul, ← Finset.mul_sum],
    show ∑ i, ∑ j, Q i j ^ 2 * ((2 / 3 : ℝ) * π j ^ 3) = (2 / 3 : ℝ) * ∑ j, π j ^ 3 by
      rw [Finset.sum_comm]; simp_rw [← Finset.sum_mul, hcol, one_mul, ← Finset.mul_sum]]

private lemma trace_posPart_le_of_le_posSemidef {T M : Matrix U U ℝ} (hT : T.PosSemidef)
    (hM : M.IsHermitian) (hTM : (T - M).PosSemidef) :
    let P := specFilter hM (fun t ↦ if 0 < t then t else 0)
    P.trace ≤ T.trace ∧ (Pᵀ * P).trace ≤ (Tᵀ * T).trace ∧
      (P * P * P).trace ≤ (T * T * T).trace := by
  intro P; have hPp : P.PosSemidef := specFilter_posSemidef hM _ fun _ ↦ by split_ifs <;> linarith
  have hMZ (f : ℝ → ℝ) (hf0 : ∀ t, 0 ≤ f t) (hs : ∀ t ≤ 0, f t = 0) :
      (P * specFilter hM f).trace ≤ (T * specFilter hM f).trace := by
    have hd := Matrix.trace_mul_nonneg_of_posSemidef hTM
      (specFilter_posSemidef hM f fun _ ↦ hf0 _)
    rw [Matrix.sub_mul, Matrix.trace_sub, sub_nonneg] at hd
    have hMP : M * specFilter hM f = P * specFilter hM f := by
      conv_lhs => lhs; rw [← specFilter_id hM]
      dsimp only [P]
      rw [specFilter_mul, specFilter_mul]
      exact specFilter_congr hM fun i ↦ by
        by_cases hi : 0 < hM.eigenvalues i
        · simp [hi]
        · simp [hi, hs _ (le_of_not_gt hi)]
    rwa [hMP] at hd
  refine ⟨?_, ?_, ?_⟩
  · let I := specFilter hM (fun t ↦ if 0 < t then (1 : ℝ) else 0)
    have hTI := Matrix.trace_mul_nonneg_of_posSemidef hT (show (1 - I).PosSemidef by
      rw [← one_smul ℝ (1 : Matrix U U ℝ), ← specFilter_const hM 1, specFilter_sub]
      exact specFilter_posSemidef hM _ fun _ ↦ by split_ifs <;> linarith)
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.trace_sub, sub_nonneg] at hTI
    have hle := hMZ (fun t ↦ if 0 < t then (1 : ℝ) else 0)
      (fun _ ↦ by split_ifs <;> norm_num) (fun _ ht ↦ by simp [not_lt.mpr ht])
    have hPI : P * I = P := by
      dsimp only [P, I]; rw [specFilter_mul]
      exact specFilter_congr hM fun _ ↦ by split_ifs <;> simp
    rw [hPI] at hle; exact hle.trans hTI
  · have hle' : (Pᵀ * P).trace ≤ (Tᵀ * P).trace := by
      rw [specFilter_transpose hM _, herm_transpose_eq hT.1]
      exact hMZ _ (fun _ ↦ by split_ifs <;> linarith) (fun _ ht ↦ by simp [not_lt.mpr ht])
    have hPP := trace_transpose_mul_self_nonneg P; have hTT := trace_transpose_mul_self_nonneg T
    have hsq := pow_le_pow_left₀ hPP (hle'.trans (trace_transpose_mul_le_sqrt_mul_sqrt T P)) 2
    rw [mul_pow, Real.sq_sqrt hTT, Real.sq_sqrt hPP] at hsq
    rcases hPP.eq_or_lt with h0 | hp <;>
      [exact h0 ▸ hTT; exact le_of_mul_le_mul_right (by simpa [sq] using hsq) hp]
  · have hle := hMZ (fun t ↦ if 0 < t then t ^ 2 else 0) (fun _ ↦ by split_ifs <;> positivity)
      (fun _ ht ↦ by simp [not_lt.mpr ht])
    have hP2 : specFilter hM (fun t ↦ if 0 < t then t ^ 2 else 0) = P * P := by
      dsimp only [P]; rw [specFilter_sq]
      exact specFilter_congr hM fun _ ↦ by split_ifs <;> simp
    rw [hP2, ← Matrix.mul_assoc] at hle; linarith only [hle, trace_mul_sq_le_young hT hPp]

private lemma trace_shift_posSemidef_bounds {t₀ : ℝ} (ht₀ : 0 ≤ t₀) {R : Matrix U U ℝ}
    (hR : R.PosSemidef) : let T := t₀ • (1 : Matrix U U ℝ) + R
    T.PosSemidef ∧ T.trace ≤ (Fintype.card U : ℝ) * t₀ +
        Real.sqrt (Fintype.card U : ℝ) * Real.sqrt ((Rᵀ * R).trace) ∧
      (Tᵀ * T).trace ≤ 2 * (Fintype.card U : ℝ) * t₀ ^ 2 + 2 * (Rᵀ * R).trace ∧
      (T * T * T).trace ≤ 4 * (Fintype.card U : ℝ) * t₀ ^ 3 +
        4 * (Rᵀ * R).trace * Real.sqrt ((Rᵀ * R).trace) := by
  intro T; set ρ := hR.1.eigenvalues; have hR_sq := trace_sq_eq_sum_eig hR.1
  have hT_psd := (Matrix.PosSemidef.one.smul ht₀).add hR
  have hT_filt : specFilter hR.1 (fun r ↦ t₀ + r) = T := by rw [show (fun r ↦ t₀ + r) =
    (fun r ↦ (fun _ ↦ t₀) r + id r) from rfl, ← specFilter_add, specFilter_const, specFilter_id]
  refine ⟨hT_psd, ?_, ?_, ?_⟩
  · have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset U) (fun _ ↦ 1) ρ
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hcs
    rw [← hR_sq] at hcs
    rw [← hT_filt, specFilter_trace, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, ← Real.sqrt_mul (Nat.cast_nonneg _)]
    linarith only [Real.le_sqrt_of_sq_le hcs]
  · rw [show Tᵀ = T from herm_transpose_eq hT_psd.1, ← hT_filt, specFilter_mul, specFilter_trace]
    refine (Finset.sum_le_sum fun i _ ↦ (by nlinarith only [sq_nonneg (t₀ - ρ i)] :
      (t₀ + ρ i) * (t₀ + ρ i) ≤ 2 * t₀ ^ 2 + 2 * ρ i ^ 2)).trans_eq ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ← Finset.mul_sum, hR_sq]; ring
  · rw [← hT_filt, specFilter_mul, specFilter_mul, specFilter_trace]
    have hsum3 : ∑ i, ρ i ^ 3 ≤ (Rᵀ * R).trace * Real.sqrt ((Rᵀ * R).trace) := by
      rw [hR_sq, Finset.sum_mul]; exact Finset.sum_le_sum fun i _ ↦ (pow_succ (ρ i) 2).symm ▸
        mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le (Finset.single_le_sum
          (f := fun j ↦ ρ j ^ 2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i))) (sq_nonneg _)
    have hpt (i : U) : (t₀ + ρ i) * (t₀ + ρ i) * (t₀ + ρ i) ≤ 4 * t₀ ^ 3 + 4 * ρ i ^ 3 := by
      have h0 : 0 ≤ t₀ + ρ i := by linarith only [ht₀, hR.eigenvalues_nonneg i]
      nlinarith only [mul_nonneg h0 (sq_nonneg (t₀ - ρ i))]
    have hs := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hpt i
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ← Finset.mul_sum] at hs; linarith only [hs, hsum3]

private lemma neg_eig_cauchy_schwarz {M : Matrix U U ℝ} (hM : M.IsHermitian) (htr : M.trace = 0) :
    let P := specFilter hM (fun t ↦ if 0 < t then t else 0)
    ((Mᵀ * M).trace - (Pᵀ * P).trace) ^ 2 ≤
      P.trace * ((P * P * P).trace - (M * M * M).trace) := by
  intro P; set μ := hM.eigenvalues; let a (i : U) := if μ i < 0 then Real.sqrt (-μ i) else 0
  let b (i : U) := if μ i < 0 then (-μ i) * Real.sqrt (-μ i) else 0
  have hM0 : ∑ i, μ i = 0 := by
    change ∑ i, id (hM.eigenvalues i) = 0
    rw [← specFilter_trace hM id, specFilter_id hM, htr]
  have hpt (i : U) : a i * b i = μ i ^ 2 - (if 0 < μ i then μ i else 0) ^ 2 ∧
      a i ^ 2 = (if 0 < μ i then μ i else 0) - μ i ∧
      b i ^ 2 = (if 0 < μ i then μ i else 0) ^ 3 - μ i ^ 3 := by
    dsimp [a, b]; by_cases h : μ i < 0
    · have hs := Real.sq_sqrt (neg_pos.mpr h).le
      have hs' := Real.mul_self_sqrt (neg_pos.mpr h).le
      refine ⟨?_, ?_, ?_⟩ <;> simp only [h, ↓reduceIte, not_lt.mpr h.le]
      · rw [mul_left_comm, hs']; ring
      · rw [hs]; ring
      · rw [mul_pow, hs]; ring
    · by_cases h0 : 0 < μ i
      · simp [h, h0]
      · have hzero : μ i = 0 := le_antisymm (not_lt.mp h0) (not_lt.mp h)
        simp [hzero]
  have hl : ∑ i, a i * b i = (Mᵀ * M).trace - (Pᵀ * P).trace := by
    rw [trace_sq_eq_sum_eig hM, show (Pᵀ * P).trace = ∑ i, (if 0 < μ i then μ i else 0) ^ 2 by
      dsimp [P]; rw [specFilter_transpose hM _, specFilter_sq hM _, specFilter_trace],
      ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ ↦ (hpt i).1
  have hr1 : ∑ i, a i ^ 2 = P.trace := by
    calc ∑ i, a i ^ 2 = ∑ i, ((if 0 < μ i then μ i else 0) - μ i) :=
        Finset.sum_congr rfl fun i _ ↦ (hpt i).2.1
      _ = (∑ i, if 0 < μ i then μ i else 0) - ∑ i, μ i := by rw [Finset.sum_sub_distrib]
      _ = P.trace := by
        rw [hM0, sub_zero]
        exact (specFilter_trace hM (fun t ↦ if 0 < t then t else 0)).symm
  have hr2 : ∑ i, b i ^ 2 = (P * P * P).trace - (M * M * M).trace := by
    rw [show (P * P * P).trace = ∑ i, (if 0 < μ i then μ i else 0) ^ 3 by
      dsimp [P]; rw [specFilter_cube hM _, specFilter_trace], trace_cube_eq_sum_eig hM,
      ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ ↦ (hpt i).2.2
  simpa only [hl, hr1, hr2] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a b

end SpectralFilter

section PruningAndMatrices

private lemma sum_ite_adj_eq_degree {W : Type*} [Fintype W] (H : SimpleGraph W)
    [DecidableRel H.Adj] (u : W) : ∑ v : W, (if H.Adj u v then (1 : ℝ) else 0) = H.degree u := by
  rw [← card_neighborFinset_eq_degree, show H.neighborFinset u = Finset.univ.filter (H.Adj u) by
    ext; simp [H.mem_neighborFinset], Finset.card_filter]; simp

private lemma sum_subtype_eq {W : Type*} {S : Finset W} [Fintype ↥(S : Set W)] (f : W → ℝ) :
    ∑ x : ↥(S : Set W), f x.val = ∑ x ∈ S, f x :=
        Finset.sum_bij (fun x _ ↦ x.val) (fun x _ ↦ x.property)
  (fun _ _ _ _ h ↦ Subtype.ext h) (fun y hy ↦ ⟨⟨y, hy⟩, Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)

private lemma card_subtype_le {W : Type*} [Fintype W] (S : Finset W) [Fintype ↥(S : Set W)] :
    (Fintype.card ↥(S : Set W) : ℝ) ≤ (Fintype.card W : ℝ) :=
  Nat.cast_le.mpr (Fintype.card_le_of_injective Subtype.val Subtype.val_injective)

private lemma induce_degree_le {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) [DecidableRel (G.induce (S : Set V)).Adj] (u : ↥(S : Set V)) :
    (G.induce (S : Set V)).degree u ≤ G.degree u.val := by
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
  exact Finset.card_le_card_of_injOn Subtype.val (fun _ hw ↦ (G.mem_neighborFinset _ _).mpr
    (((G.induce (S : Set V)).mem_neighborFinset _ _).mp hw)) (fun _ _ _ _ h ↦ Subtype.ext h)

private lemma allOnes_posSemidef {W : Type*} [Finite W] :
    (Matrix.of (fun _ _ : W ↦ (1 : ℝ))).PosSemidef := by
  classical
  let instFin : Fintype W := Fintype.ofFinite W
  exact (show Matrix.of (fun _ _ : W ↦ (1 : ℝ)) =
    Matrix.vecMulVec (fun _ ↦ 1) (star fun _ ↦ 1) by
      ext; simp [Matrix.vecMulVec]) ▸ Matrix.posSemidef_vecMulVec_self_star _

private lemma discrepancy_submatrix_eq {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (U_fin : Finset V) :
    (discrepancyMatrix G).submatrix (Subtype.val : ↥(U_fin : Set V) → V) Subtype.val =
      (G.induce (U_fin : Set V)).adjMatrix ℝ + G.globalEdgeDensity • 1 -
        G.globalEdgeDensity • Matrix.of (fun _ _ ↦ (1 : ℝ)) := by
  ext a b; simp only [Matrix.submatrix_apply, Matrix.sub_apply, Matrix.add_apply,
    adjMatrix_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply, smul_eq_mul]
  by_cases hab : a = b
  · subst hab; simp only [discrepancyMatrix_apply_self, ↓reduceIte, mul_one]
    simp
  · simp only [discrepancyMatrix_apply_ne G (Subtype.val_injective.ne hab), hab, ↓reduceIte,
      mul_zero, add_zero, mul_one]
    rfl

private lemma discrepancy_submatrix_cube_lower {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (U_fin : Finset V)
    (hdeg_le : ∀ u, ((G.induce (U_fin : Set V)).degree u : ℝ) ≤ 16 * G.averageDegree)
    (hp_div : G.globalEdgeDensity ≤ 2 * G.averageDegree / (Fintype.card V : ℝ))
    (hd1 : 1 ≤ G.averageDegree) (hn_pos : (0 : ℝ) < (Fintype.card V : ℝ)) :
    let M_U : Matrix ↥(U_fin : Set V) ↥(U_fin : Set V) ℝ :=
      (discrepancyMatrix G).submatrix Subtype.val Subtype.val;
    -(M_U * M_U * M_U).trace ≤ 1742 * G.averageDegree ^ 3 := by
  intro M_U; let U := ↥(U_fin : Set V); let G_U := G.induce (U_fin : Set V)
  let d := G.averageDegree; let p := G.globalEdgeDensity; have hp0 := G.globalEdgeDensity_nonneg
  let B (i j : U) : ℝ := (if G_U.Adj i j then 1 else 0) + if i = j then p else 0
  have hB0 (i j : U) : 0 ≤ B i j := by dsimp [B]; split_ifs <;> linarith [hp0]
  have hMB (i j : U) : M_U i j = B i j - p := by
    by_cases hij : i = j
    · subst hij
      have hno : ¬G_U.Adj i i := G_U.loopless.irrefl i
      simp only [M_U, Matrix.submatrix_apply, discrepancyMatrix_apply_self, B,
        ite_eq_right_iff.mpr fun h ↦ absurd h hno, ↓reduceIte, zero_add, sub_self]
    · simp only [M_U, Matrix.submatrix_apply,
        discrepancyMatrix_apply_ne G (Subtype.val_injective.ne hij), B, hij, ↓reduceIte, add_zero]
      rfl
  have hrow (j : U) : ∑ k : U, B j k ≤ 16 * d + 1 := by
    simp only [B, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
      sum_ite_adj_eq_degree]; linarith only [hdeg_le j, G.globalEdgeDensity_le_one]
  let m : ℝ := (Fintype.card U : ℝ)
  have hS2 : ∑ i : U, ∑ j : U, ∑ k : U, B i j * B j k ≤ m * (16 * d + 1) ^ 2 := by
    rw [Finset.sum_comm]
    calc ∑ j : U, ∑ i : U, ∑ k : U, B i j * B j k
      _ ≤ ∑ _j : U, (16 * d + 1) ^ 2 := Finset.sum_le_sum fun j _ ↦ by
        simp_rw [show ∀ i, B i j = B j i from fun i ↦ by
          simp only [B]; rw [if_congr (G_U.adj_comm i j) rfl rfl, if_congr eq_comm rfl rfl],
          ← Finset.mul_sum, ← Finset.sum_mul, ← sq]
        exact pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ hB0 j _) (hrow j) 2
      _ = m * (16 * d + 1) ^ 2 := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; rfl
  have htrM : ∑ i : U, ∑ k : U, ∑ j : U, (-p * (B i j * B j k + B j k * B k i +
      B k i * B i j) - p ^ 3) ≤ (M_U * M_U * M_U).trace := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun j _ ↦
      ?_ ; rw [hMB, hMB, hMB]; have := hB0 i j; have := hB0 j k; have := hB0 k i
    linarith only [show 0 ≤ B i j * B j k * B k i + p ^ 2 * (B i j + B j k + B k i) by positivity]
  simp_rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Finset.mul_sum, Finset.sum_add_distrib] at htrM
  have hS_1 : ∑ i : U, ∑ k : U, ∑ j : U, B i j * B j k ≤ m * (16 * d + 1) ^ 2 :=
    (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans_le hS2
  have hS_2 : ∑ i : U, ∑ k : U, ∑ j : U, B j k * B k i ≤ m * (16 * d + 1) ^ 2 := by
    rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm, Finset.sum_comm,
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm]
    exact hS2
  have hS_3 : ∑ i : U, ∑ k : U, ∑ j : U, B k i * B i j ≤ m * (16 * d + 1) ^ 2 :=
    Finset.sum_comm.trans_le hS2
  have hsum_le := mul_le_mul_of_nonneg_left (add_le_add (add_le_add hS_1 hS_2) hS_3) hp0
  have hpm : p * m ≤ 2 * d := (mul_le_mul hp_div (card_subtype_le U_fin) (Nat.cast_nonneg _)
    (by positivity)).trans_eq (div_mul_cancel₀ _ hn_pos.ne')
  have ht1 : 3 * p * (m * (16 * d + 1) ^ 2) ≤ 1734 * d ^ 3 := by
    have h3pm : 3 * p * m ≤ 6 * d := by linarith only [hpm]
    have h17d : (16 * d + 1) ^ 2 ≤ (17 * d) ^ 2 :=
      pow_le_pow_left₀ (by linarith only [hd1]) (by linarith only [hd1] : 16 * d + 1 ≤ 17 * d) 2
    calc 3 * p * (m * (16 * d + 1) ^ 2)
        = (3 * p * m) * (16 * d + 1) ^ 2 := by ring
      _ ≤ (6 * d) * (17 * d) ^ 2 :=
          mul_le_mul h3pm h17d (sq_nonneg _) (by linarith only [hd1])
      _ = 1734 * d ^ 3 := by ring
  have ht2 : m * (m * (m * p ^ 3)) ≤ 8 * d ^ 3 := (by ring : m * (m * (m * p ^ 3)) =
    (p * m) ^ 3).symm ▸ (pow_le_pow_left₀ (mul_nonneg hp0 (Nat.cast_nonneg _)) hpm 3).trans_eq
    (by ring)
  change -p * _ - m * (m * (m * p ^ 3)) ≤ _ at htrM
  change -(M_U * M_U * M_U).trace ≤ 1742 * d ^ 3
  linarith only [htrM, hsum_le, ht1, ht2]

private lemma eigenvalue_adjMatrix_le_of_degree_le {V : Type u} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] {D : ℝ} (hdeg : ∀ v, (H.degree v : ℝ) ≤ D)
    (hH : (H.adjMatrix ℝ).IsHermitian) (i : V) : hH.eigenvalues i ≤ D := by
  let v := ⇑(hH.eigenvectorBasis i)
  have hv : ∑ a, v a ^ 2 = 1 := by
    have h1 := hH.eigenvectorBasis.inner_eq_one i
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct] at h1
    simpa only [sq] using h1
  have hr : ∑ a, ∑ b, (if H.Adj a b then v a ^ 2 else 0) = ∑ a, (H.degree a : ℝ) * v a ^ 2 := by
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← sum_ite_adj_eq_degree H a, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
  have hc : ∑ a, ∑ b, (if H.Adj a b then v b ^ 2 else 0) = ∑ a, (H.degree a : ℝ) * v a ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_) |>.trans hr
    simp only [H.adj_comm]
  have h2ab : 2 * ∑ a, ∑ b, (if H.Adj a b then v a * v b else 0) ≤
      ∑ a, ∑ b, (if H.Adj a b then v a ^ 2 else 0) +
        ∑ a, ∑ b, (if H.Adj a b then v b ^ 2 else 0) := by
    simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ ?_
    split_ifs
    · linarith only [sq_nonneg (v a - v b)]
    · norm_num
  have hdv : ∑ a, (H.degree a : ℝ) * v a ^ 2 ≤ D := by
    calc ∑ a, (H.degree a : ℝ) * v a ^ 2
      _ ≤ ∑ a, D * v a ^ 2 := Finset.sum_le_sum fun a _ ↦
        mul_le_mul_of_nonneg_right (hdeg a) (sq_nonneg _)
      _ = D * ∑ a, v a ^ 2 := (Finset.mul_sum ..).symm
      _ = D := by rw [hv, mul_one]
  rw [show hH.eigenvalues i = v ⬝ᵥ (H.adjMatrix ℝ *ᵥ v) by simpa [v] using hH.eigenvalues_eq i,
    H.dotProduct_mulVec_adjMatrix]
  linarith only [hr, hc, h2ab, hdv]

private noncomputable def eps16 : ℝ :=
  800 * Real.pi * (1 / 10 ^ 16 : ℝ) + 4 * Real.sqrt (Real.pi * (1 / 10 ^ 16 : ℝ))

private lemma eps16_nonneg : 0 ≤ eps16 := by dsimp [eps16]; positivity

private lemma inv16_bounds :
    2768 * eps16 < 1 / 256 ∧ 4 * (800 * Real.pi * (1 / 10 ^ 16 : ℝ)) ^ 3 +
      64 * Real.pi * (1 / 10 ^ 16 : ℝ) ≤ 1 ∧ 16 * Real.pi * (1 / 10 ^ 16 : ℝ) ≤ 1 ∧
      2 * (800 * Real.pi * (1 / 10 ^ 16 : ℝ)) ^ 2 +
        32 * Real.pi * (1 / 10 ^ 16 : ℝ) ≤ 1 / 16 := by
  have hpi := Real.pi_lt_four
  have h800 : 800 * Real.pi * (1 / 10 ^ 16 : ℝ) ≤ 3200 / 10 ^ 16 := by linarith only [hpi]
  have hs : Real.sqrt (Real.pi * (1 / 10 ^ 16 : ℝ)) ≤ 2 / 10 ^ 8 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith only [hpi]⟩
  have h2 : (800 * Real.pi * (1 / 10 ^ 16 : ℝ)) ^ 2 ≤ 1 / 10 ^ 24 :=
    (pow_le_pow_left₀ (by positivity) h800 2).trans (by norm_num)
  have h3 : (800 * Real.pi * (1 / 10 ^ 16 : ℝ)) ^ 3 ≤ 1 / 8 :=
    (pow_le_pow_left₀ (by positivity) h800 3).trans (by norm_num)
  refine ⟨by dsimp [eps16]; linarith only [h800, hs], ?_, ?_, ?_⟩ <;> linarith only [hpi, h2, h3]

end PruningAndMatrices

section SparseAndMedium

private lemma pruning_branch_dichotomy {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hV : 1024 ≤ Fintype.card V) {α B₃ : ℝ}
    (hα1 : 1 ≤ α) (hαd : α ≤ G.averageDegree)
    (hd_le : G.averageDegree ≤ (Fintype.card V : ℝ) ^ (4 / 5 : ℝ))
    (hα_sq : (Fintype.card V : ℝ) * α ^ 2 ≤ G.averageDegree * (Fintype.card V : ℝ))
    (hB₃_small : eps16 * (α * (Fintype.card V : ℝ)) * (B₃ + 1742 * G.averageDegree ^ 3) <
      (1 / 256 : ℝ) * (G.averageDegree ^ 2 * (Fintype.card V : ℝ) ^ 2)) :
    (1 / 10 ^ 16 : ℝ) * α * (Fintype.card V : ℝ) ≤ G.positiveDiscrepancy ∨
      ∃ (U_fin : Finset V) (R_U : Matrix ↥(U_fin : Set V) ↥(U_fin : Set V) ℝ),
        let hM := (isHermitian_discrepancyMatrix G).submatrix (Subtype.val : ↥(U_fin : Set V) → V)
        let P := specFilter hM (fun t ↦ if 0 < t then t else 0)
        R_U.PosSemidef ∧ G.globalEdgeDensity ≤ 2 * G.averageDegree / (Fintype.card V : ℝ) ∧
        (∀ u, ((G.induce (U_fin : Set V)).degree u : ℝ) ≤ 16 * G.averageDegree) ∧
        (R_Uᵀ * R_U).trace ≤ 16 * Real.pi * ((1 / 10 ^ 16 : ℝ) * α * (Fintype.card V : ℝ)) ∧
        ((800 * Real.pi * (1 / 10 ^ 16 : ℝ) * α) • (1 : Matrix _ _ ℝ) + R_U -
          (discrepancyMatrix G).submatrix Subtype.val Subtype.val).PosSemidef ∧
        (Pᵀ * P).trace ≤ (1 / 16 : ℝ) * G.averageDegree * (Fintype.card V : ℝ) ∧
        (P * P * P).trace ≤ 4 * (Fintype.card ↥(U_fin : Set V) : ℝ) *
          (800 * Real.pi * (1 / 10 ^ 16 : ℝ) * α) ^ 3 +
          4 * (R_Uᵀ * R_U).trace * Real.sqrt ((R_Uᵀ * R_U).trace) ∧ B₃ < (P * P * P).trace := by
  rw [or_iff_not_imp_left]; intro hnot; have hdisc_lt := lt_of_not_ge hnot
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hdn_eq := G.averageDegree_mul_card_eq_sum_degrees; have hp0 := G.globalEdgeDensity_nonneg
  have hp_eq := G.averageDegree_eq_globalEdgeDensity_mul_sub_one (by omega : 2 ≤ Fintype.card V)
  have hpi := Real.pi_pos; set d := G.averageDegree; set n : ℝ := (Fintype.card V : ℝ)
  set p := G.globalEdgeDensity; let c : ℝ := 1 / 10 ^ 16; let t₀ : ℝ := 800 * Real.pi * c * α
  have hc0 : 0 ≤ c := by norm_num [c]
  have hn1024 : (1024 : ℝ) ≤ n := Nat.cast_le.mpr hV; have hn_pos : 0 < n := by linarith
  have hd_pos : 0 < d := by linarith only [hα1, hαd]
  have ht₀_pos : 0 < t₀ := by dsimp [t₀, c]; positivity
  let S_high : Finset V := Finset.univ.filter fun v : V ↦ 16 * d ≤ (G.degree v : ℝ)
  by_cases hhigh : (1 / 8 : ℝ) * d * n ≤ ∑ v ∈ S_high, (G.degree v : ℝ)
  · have hS_le : (S_high.card : ℝ) ≤ n / 16 := by
      have h16 : (16 * d) * (S_high.card : ℝ) ≤ d * n := by
        calc (16 * d) * (S_high.card : ℝ)
          _ = ∑ _v ∈ S_high, (16 * d) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
          _ ≤ ∑ v ∈ S_high, (G.degree v : ℝ) :=
            Finset.sum_le_sum fun _ hv ↦ (Finset.mem_filter.mp hv).2
          _ ≤ ∑ v : V, (G.degree v : ℝ) :=
            Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.cast_nonneg _
          _ = d * n := hdn_eq.symm
      exact le_of_mul_le_mul_left
        (by linarith only [h16] : (16 * d) * (S_high.card : ℝ) ≤ (16 * d) * (n / 16))
        (by positivity)
    have hpS : p * (S_high.card : ℝ) ^ 2 ≤ d * n / 128 := by
      have hS2 : (S_high.card : ℝ) ^ 2 ≤ (n - 1) * (n / 128) := by
        nlinarith only [pow_le_pow_left₀ (Nat.cast_nonneg _) hS_le 2, hn1024]
      exact (mul_le_mul_of_nonneg_left hS2 hp0).trans_eq (by rw [← mul_assoc, ← hp_eq]; ring)
    have hdS : (S_high.card : ℝ) * d ≤ d * n / 16 :=
      (mul_le_mul_of_nonneg_right hS_le hd_pos.le).trans_eq (by ring)
    have hca : (1 / 10 ^ 16 : ℝ) * α * n ≤ (1 / 100 : ℝ) * (d * n) := by
      rw [mul_assoc (1 / 10 ^ 16 : ℝ) α n]
      exact mul_le_mul (by norm_num) (mul_le_mul_of_nonneg_right hαd hn_pos.le)
        (mul_nonneg (by linarith only [hα1]) hn_pos.le) (by norm_num)
    have hlow := high_degree_set_discrepancy_lower G (by omega : 2 ≤ Fintype.card V) S_high
    have hlow' : ((1 / 2 : ℝ) * (∑ v ∈ S_high, (G.degree v : ℝ) - (S_high.card : ℝ) * d) -
        (1 / 4 : ℝ) * (p * (S_high.card : ℝ) ^ 2)) / 2 ≤ G.positiveDiscrepancy := by
      simpa only [mul_assoc] using hlow
    have hhigh' : (1 / 8 : ℝ) * (d * n) ≤ ∑ v ∈ S_high, (G.degree v : ℝ) := by
      rw [← mul_assoc]; exact hhigh
    have h15 : (15 / 1024 : ℝ) * (d * n) ≤ G.positiveDiscrepancy := by
      linarith only [hlow', hhigh', hpS, hdS]
    have hdn_pos : 0 < d * n := mul_pos hd_pos hn_pos
    exfalso; linarith only [hdisc_lt, hca, h15, hdn_pos]
  have hhigh_lt := lt_of_not_ge hhigh
  obtain ⟨y, R, hy0, hR_psd, -, hdual, hcost⟩ :=
    PaperLib.Optimization.exists_diag_posSemidef_frob_certificate
      (isHermitian_discrepancyMatrix G) (discrepancyMatrix_apply_self G)
      (abs_discrepancyMatrix_apply_le_one G) (mul_nonneg (by norm_num) G.positiveDiscrepancy_nonneg)
      fun σ hσ ↦ dotProduct_discrepancyMatrix_mulVec_le_of_abs_le_one G fun i ↦ by
        rcases hσ i with h | h <;> rw [h] <;> norm_num
  let W : Finset V := Finset.univ.filter fun v : V ↦ t₀ < y v
  have hW_card : (W.card : ℝ) ≤ n / 200 := by
    have hW_sum : (W.card : ℝ) * t₀ ≤ ∑ v : V, y v := by
      calc (W.card : ℝ) * t₀
        _ = ∑ _v ∈ W, t₀ := (nsmul_eq_mul _ _).symm.trans (Finset.sum_const t₀).symm
        _ ≤ ∑ v ∈ W, y v := Finset.sum_le_sum fun v hv ↦ (Finset.mem_filter.mp hv).2.le
        _ ≤ ∑ v : V, y v := Finset.sum_le_univ_sum_of_nonneg hy0
    have ht_eq : 4 * Real.pi * (c * α * n) = t₀ * (n / 200) := by
      dsimp [t₀]; field_simp [Real.pi_ne_zero]; ring
    exact le_of_mul_le_mul_left (by
      nlinarith only [hW_sum, hcost, trace_transpose_mul_self_nonneg R, hdisc_lt, hpi, ht_eq])
      ht₀_pos
  let S := S_high ∪ W; let U_fin : Finset V := Sᶜ
  let U := ↥(U_fin : Set V); let G_U := G.induce (U_fin : Set V)
  have hSW_deg : ∑ v ∈ S, (G.degree v : ℝ) ≤ (41 / 200 : ℝ) * d * n := by
    dsimp only [S]
    rw [← Finset.union_sdiff_self_eq_union, Finset.sum_union disjoint_sdiff_self_right]
    have hdiff : ∑ v ∈ W \ S_high, (G.degree v : ℝ) ≤ (W.card : ℝ) * (16 * d) := by
      calc ∑ v ∈ W \ S_high, (G.degree v : ℝ)
        _ ≤ ∑ _v ∈ W \ S_high, (16 * d) := Finset.sum_le_sum fun v hv ↦
          (lt_of_not_ge fun h ↦ (Finset.mem_sdiff.mp hv).2
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)).le
        _ = ((W \ S_high).card : ℝ) * (16 * d) := by
          simp only [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (W.card : ℝ) * (16 * d) := mul_le_mul_of_nonneg_right
          (Nat.cast_le.mpr (Finset.card_le_card Finset.sdiff_subset)) (by positivity)
    linarith only [hhigh_lt, hdiff,
      mul_le_mul_of_nonneg_right hW_card (by positivity : 0 ≤ 16 * d)]
  have hedges : (1 / 2 : ℝ) * d * n ≤ 2 * (#G_U.edgeFinset : ℝ) := by
    have hsumU : 2 * (#G_U.edgeFinset : ℝ) = ∑ u ∈ U_fin, ∑ w ∈ U_fin,
        if G.Adj u w then (1 : ℝ) else 0 := by
      have hdeg_sum : (2 * (#G_U.edgeFinset : ℝ)) = ∑ u : U, (G_U.degree u : ℝ) := by
        exact_mod_cast G_U.sum_degrees_eq_twice_card_edges.symm
      rw [hdeg_sum]
      have h1 : ∀ u : U, (G_U.degree u : ℝ) =
          ∑ w ∈ U_fin, if G.Adj u.val w then (1 : ℝ) else 0 := fun u ↦ by
        rw [← sum_ite_adj_eq_degree G_U u]
        exact sum_subtype_eq (S := U_fin) (fun x ↦ if G.Adj u.val x then (1 : ℝ) else 0)
      simp_rw [h1]
      dsimp only [U]
      exact sum_subtype_eq (S := U_fin) (fun x ↦ ∑ w ∈ U_fin, if G.Adj x w then (1 : ℝ) else 0)
    have hcross : ∑ u ∈ U_fin, ∑ w ∈ S, (if G.Adj u w then (1 : ℝ) else 0) ≤
        ∑ v ∈ S, (G.degree v : ℝ) := by
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun v _ ↦ ?_
      rw [Finset.sum_congr rfl fun u _ ↦ if_congr (G.adj_comm u v) rfl rfl,
        ← sum_ite_adj_eq_degree G v]
      exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ by split_ifs <;> norm_num
    have hU_deg : ∑ u ∈ U_fin, (G.degree u : ℝ) =
        2 * (#G_U.edgeFinset : ℝ) + ∑ u ∈ U_fin, ∑ w ∈ S, if G.Adj u w then (1 : ℝ) else 0 := by
      rw [hsumU, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [← sum_ite_adj_eq_degree G u]
      exact (Finset.sum_compl_add_sum S (fun w ↦ if G.Adj u w then (1 : ℝ) else 0)).symm
    have hsplit : ∑ v ∈ U_fin, (G.degree v : ℝ) + ∑ v ∈ S, (G.degree v : ℝ) = d * n :=
      (Finset.sum_compl_add_sum S fun v ↦ (G.degree v : ℝ)).trans hdn_eq.symm
    linarith only [hsplit, hcross, hSW_deg, hU_deg]
  have hdeg_le : ∀ u : U, (G_U.degree u : ℝ) ≤ 16 * d := fun u ↦ (Nat.cast_le.mpr
    (induce_degree_le G U_fin u)).trans (le_of_not_gt fun hgt ↦ (Finset.mem_compl.mp u.property)
    (Finset.mem_union_left W (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt.le⟩)))
  let R_U : Matrix U U ℝ := R.submatrix Subtype.val Subtype.val
  have hRU_psd : R_U.PosSemidef := hR_psd.submatrix Subtype.val
  have hRU_frob : (R_Uᵀ * R_U).trace ≤ 16 * Real.pi * (c * α * n) := by
    rw [trace_transpose_mul_eq]
    dsimp only [R_U, U]
    simp only [Matrix.submatrix_apply]
    have hinner : ∀ i : ↥(U_fin : Set V),
        ∑ j : ↥(U_fin : Set V), R i.val j.val * R i.val j.val =
          ∑ j ∈ U_fin, R i.val j * R i.val j := fun i ↦
      sum_subtype_eq (S := U_fin) (fun j ↦ R i.val j * R i.val j)
    simp_rw [hinner]
    rw [sum_subtype_eq (S := U_fin) (fun i ↦ ∑ j ∈ U_fin, R i j * R i j)]
    have hRR : ∑ i ∈ U_fin, ∑ j ∈ U_fin, R i j * R i j ≤ ∑ i : V, ∑ j : V, R i j * R i j :=
      (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_univ_sum_of_nonneg fun j ↦
        mul_self_nonneg (R i j)).trans (Finset.sum_le_univ_sum_of_nonneg fun i ↦
        Finset.sum_nonneg fun j _ ↦ mul_self_nonneg (R i j))
    rw [← trace_transpose_mul_eq R R] at hRR
    have hy_nn : 0 ≤ ∑ v : V, y v := Finset.sum_nonneg fun v _ ↦ hy0 v
    have h4 : (Rᵀ * R).trace ≤ 4 * (Real.pi / 2 * (8 * G.positiveDiscrepancy)) := by
      linarith only [hcost, hy_nn]
    have hcost_mul : (Rᵀ * R).trace ≤ 16 * Real.pi * G.positiveDiscrepancy :=
      h4.trans_eq (by ring)
    exact hRR.trans (hcost_mul.trans (mul_le_mul_of_nonneg_left
      (by simpa only [c] using hdisc_lt.le) (by positivity)))
  have hTU_psd : (t₀ • (1 : Matrix _ _ ℝ) + R_U -
      (discrepancyMatrix G).submatrix Subtype.val Subtype.val).PosSemidef := by
    rw [show t₀ • (1 : Matrix _ _ ℝ) + R_U -
        (discrepancyMatrix G).submatrix Subtype.val Subtype.val =
        (Matrix.diagonal y - discrepancyMatrix G + R).submatrix Subtype.val Subtype.val +
          Matrix.diagonal (fun u : U ↦ t₀ - y u.val) by
      ext a b; simp only [R_U, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
        Matrix.one_apply, Matrix.diagonal_apply, Matrix.submatrix_apply, smul_eq_mul]
      by_cases hab : a = b
      · subst hab; simp only [↓reduceIte, mul_one]; ring
      · simp only [hab, Subtype.val_injective.ne hab, ↓reduceIte, mul_zero, zero_add, add_zero]
        ring]
    exact (hdual.submatrix Subtype.val).add (Matrix.PosSemidef.diagonal fun u : U ↦ sub_nonneg.mpr
      (le_of_not_gt fun hgt ↦ (Finset.mem_compl.mp u.property)
        (Finset.mem_union_right S_high (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩))))
  have hd_q : d ≤ n / 4 := by
    have h4_eq : (4 : ℝ) = (4 ^ 5 : ℝ) ^ (1 / 5 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    have h4 : (4 : ℝ) ≤ n ^ (1 / 5 : ℝ) :=
      h4_eq ▸ Real.rpow_le_rpow (by norm_num) (by norm_num; exact hn1024) (by norm_num)
    have hmul : 4 * n ^ (4 / 5 : ℝ) ≤ n := by
      calc 4 * n ^ (4 / 5 : ℝ)
        _ ≤ n ^ (1 / 5 : ℝ) * n ^ (4 / 5 : ℝ) :=
          mul_le_mul_of_nonneg_right h4 (Real.rpow_nonneg hn_pos.le _)
        _ = n := by rw [← Real.rpow_add hn_pos]; norm_num
    linarith only [hd_le, hmul]
  have hp_half : p ≤ 1 / 2 :=
    le_of_mul_le_mul_right (by rw [← hp_eq]; linarith only [hd_q, hn1024]) (by linarith)
  have hp_div : p ≤ 2 * d / n := by rw [le_div_iff₀ hn_pos]; nlinarith only [hp0, hp_eq, hn1024]
  let M_U : Matrix U U ℝ := (discrepancyMatrix G).submatrix Subtype.val Subtype.val
  have hM_herm := (isHermitian_discrepancyMatrix G).submatrix (Subtype.val : U → V)
  let P := specFilter hM_herm (fun t ↦ if 0 < t then t else 0)
  have hP_psd : P.PosSemidef := specFilter_posSemidef hM_herm _ fun _ ↦ by split_ifs <;> linarith
  obtain ⟨hT_psd, hT_tr, hT2_tr, hT3_tr⟩ := trace_shift_posSemidef_bounds ht₀_pos.le hRU_psd
  obtain ⟨hP1_le, hP2_le, hP3_le⟩ := trace_posPart_le_of_le_posSemidef hT_psd hM_herm hTU_psd
  have hP_tr_le : P.trace ≤ eps16 * (α * n) := by
    have hsq : Real.sqrt (Fintype.card U : ℝ) * Real.sqrt (R_Uᵀ * R_U).trace ≤
        4 * Real.sqrt (Real.pi * c) * (α * n) := by
      rw [← Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_le_iff]
      refine ⟨by positivity, ?_⟩
      have hα_le_sq : α ≤ α ^ 2 := by nlinarith only [hα1]
      calc (Fintype.card U : ℝ) * (R_Uᵀ * R_U).trace
        _ ≤ n * (16 * Real.pi * (c * α * n)) :=
          mul_le_mul (card_subtype_le U_fin) hRU_frob (trace_transpose_mul_self_nonneg R_U)
            hn_pos.le
        _ = (16 * Real.pi * c * n ^ 2) * α := by ring
        _ ≤ (16 * Real.pi * c * n ^ 2) * α ^ 2 :=
          mul_le_mul_of_nonneg_left hα_le_sq (by positivity)
        _ = (4 * Real.sqrt (Real.pi * c) * (α * n)) ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
    have hU_t0 : (Fintype.card U : ℝ) * t₀ ≤ 800 * Real.pi * c * (α * n) :=
      (mul_le_mul_of_nonneg_right (card_subtype_le U_fin) ht₀_pos.le).trans_eq
        (by dsimp only [t₀]; ring)
    dsimp only [eps16, c] at hU_t0 hsq ⊢
    linarith only [hP1_le, hT_tr, hsq, hU_t0]
  have hP2_le_dn : (Pᵀ * P).trace ≤ (1 / 16 : ℝ) * d * n := by
    have hmt2 : 2 * (Fintype.card U : ℝ) * t₀ ^ 2 ≤ 2 * (800 * Real.pi * c) ^ 2 * (d * n) :=
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (card_subtype_le U_fin)
        (by norm_num)) (sq_nonneg _)).trans ((mul_le_mul_of_nonneg_left hα_sq
        (by positivity : 0 ≤ 2 * (800 * Real.pi * c) ^ 2)).trans_eq' (by dsimp [t₀]; ring))
    have hR2 : 2 * (R_Uᵀ * R_U).trace ≤ 32 * Real.pi * c * (d * n) := by
      have hαn : α * n ≤ d * n := mul_le_mul_of_nonneg_right hαd hn_pos.le
      calc 2 * (R_Uᵀ * R_U).trace
        _ ≤ 2 * (16 * Real.pi * (c * α * n)) := mul_le_mul_of_nonneg_left hRU_frob (by norm_num)
        _ = (32 * Real.pi * c) * (α * n) := by ring
        _ ≤ (32 * Real.pi * c) * (d * n) := mul_le_mul_of_nonneg_left hαn (by positivity)
        _ = 32 * Real.pi * c * (d * n) := by ring
    exact hP2_le.trans (hT2_tr.trans ((add_le_add hmt2 hR2).trans (((add_mul _ _ _).symm.trans_le
      (mul_le_mul_of_nonneg_right (inv16_bounds.2.2.2 : 2 * (800 * Real.pi * c) ^ 2 +
        32 * Real.pi * c ≤ 1 / 16) (mul_nonneg hd_pos.le hn_pos.le))).trans_eq (by ring))))
  have hM2_ge : (1 / 8 : ℝ) * d * n ≤ (M_Uᵀ * M_U).trace := by
    have hsum : (1 - p) ^ 2 * (2 * (#G_U.edgeFinset : ℝ)) ≤ (M_Uᵀ * M_U).trace := by
      rw [trace_transpose_mul_eq, ← (by exact_mod_cast G_U.sum_degrees_eq_twice_card_edges :
        ∑ u : U, (G_U.degree u : ℝ) = 2 * (#G_U.edgeFinset : ℝ)), Finset.mul_sum]
      refine Finset.sum_le_sum fun u _ ↦ ?_; rw [← sum_ite_adj_eq_degree G_U u, Finset.mul_sum]
      refine Finset.sum_le_sum fun v _ ↦ ?_; by_cases hadj : G_U.Adj u v
      · have hadj' : G.Adj u.val v.val := hadj
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hadj h, mul_one]
        simp only [M_U, Matrix.submatrix_apply,
          discrepancyMatrix_apply_ne G (Subtype.val_injective.ne hadj.ne),
          ite_eq_left_iff.mpr fun h ↦ absurd hadj' h, sq]
        rfl
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hadj, mul_zero]; exact mul_self_nonneg _
    exact ((by ring : (1 / 8 : ℝ) * d * n =
      (1 / 4 : ℝ) * ((1 / 2 : ℝ) * d * n)).trans_le (mul_le_mul (by nlinarith only [hp_half])
      hedges (by positivity) (by positivity))).trans hsum
  have hM3_lower := discrepancy_submatrix_cube_lower G U_fin hdeg_le hp_div (hα1.trans hαd) hn_pos
  change -(M_U * M_U * M_U).trace ≤ 1742 * d ^ 3 at hM3_lower
  have hcs := neg_eig_cauchy_schwarz hM_herm (by simp only [Matrix.trace, Matrix.diag_apply,
    Matrix.submatrix_apply, discrepancyMatrix_apply_self, Finset.sum_const_zero])
  change ((M_Uᵀ * M_U).trace - (Pᵀ * P).trace) ^ 2 ≤
    P.trace * ((P * P * P).trace - (M_U * M_U * M_U).trace) at hcs
  have hdiff2 : (1 / 256 : ℝ) * (d ^ 2 * n ^ 2) ≤ ((M_Uᵀ * M_U).trace - (Pᵀ * P).trace) ^ 2 :=
    (pow_le_pow_left₀ (by positivity) (by linarith only [hM2_ge, hP2_le_dn] :
      (1 / 16 : ℝ) * d * n ≤ (M_Uᵀ * M_U).trace - (Pᵀ * P).trace) 2).trans_eq' (by ring)
  have hP3_nn : 0 ≤ (P * P * P).trace - (M_U * M_U * M_U).trace := by
    by_contra hlt; push Not at hlt; linarith only [hcs, hdiff2, mul_nonpos_of_nonneg_of_nonpos
      hP_psd.trace_nonneg hlt.le, show (0 : ℝ) < (1 / 256 : ℝ) * (d ^ 2 * n ^ 2) by positivity]
  refine ⟨U_fin, R_U, hRU_psd, hp_div, hdeg_le, hRU_frob.trans_eq (by ring),
    hTU_psd, hP2_le_dn, hP3_le.trans hT3_tr, ?_⟩
  have hB₃' : eps16 * (α * n) * (B₃ + 1742 * d ^ 3) < (1 / 256 : ℝ) * (d ^ 2 * n ^ 2) :=
    hB₃_small
  have heps_nn : 0 ≤ eps16 * (α * n) :=
    mul_nonneg eps16_nonneg (mul_nonneg (by linarith only [hα1]) hn_pos.le)
  by_contra hP3_le_B₃; push Not at hP3_le_B₃; linarith only [hcs, hdiff2, hB₃',
    mul_le_mul hP_tr_le (by linarith only [hP3_le_B₃, hM3_lower] :
      (P * P * P).trace - (M_U * M_U * M_U).trace ≤ B₃ + 1742 * d ^ 3) hP3_nn heps_nn]

private lemma discrepancy_submatrix_trace_mul {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (U_fin : Finset V) (Z : Matrix _ _ ℝ) :
    ((discrepancyMatrix G).submatrix (Subtype.val : ↥(U_fin : Set V) → V) Subtype.val * Z).trace =
      ((G.induce (U_fin : Set V)).adjMatrix ℝ * Z).trace + G.globalEdgeDensity * Z.trace -
        G.globalEdgeDensity * (Matrix.of (fun _ _ ↦ (1 : ℝ)) * Z).trace := by
  rw [discrepancy_submatrix_eq G U_fin]
  simp only [Matrix.sub_mul, Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_sub,
    Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]

private lemma sparse_Z1_cube_bound {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {U_fin : Finset V}
    {R_U : Matrix ↥(U_fin : Set V) ↥(U_fin : Set V) ℝ} (hn_pos : 0 < (Fintype.card V : ℝ))
    (hd1 : 1 ≤ G.averageDegree) (hd_cube : G.averageDegree ^ 3 ≤
      G.averageDegree * Real.sqrt G.averageDegree * (Fintype.card V : ℝ))
    (hp_div : G.globalEdgeDensity ≤ 2 * G.averageDegree / (Fintype.card V : ℝ))
    (hdeg : ∀ u, ((G.induce (U_fin : Set V)).degree u : ℝ) ≤ 16 * G.averageDegree)
    (hRU_psd : R_U.PosSemidef) (hRU_frob : (R_Uᵀ * R_U).trace ≤
      16 * Real.pi * ((1 / 10 ^ 16 : ℝ) * Real.sqrt G.averageDegree * (Fintype.card V : ℝ)))
    (hTU_psd : ((800 * Real.pi * (1 / 10 ^ 16 : ℝ) * Real.sqrt G.averageDegree) •
      (1 : Matrix _ _ ℝ) + R_U -
        (discrepancyMatrix G).submatrix Subtype.val Subtype.val).PosSemidef) :
    let hA := Matrix.isHermitian_iff_isSymm.mpr (G.induce (U_fin : Set V)).transpose_adjMatrix
    let Z₁ := specFilter hA (fun t ↦ if Real.sqrt G.averageDegree < t then t else 0)
    (Z₁ * Z₁ * Z₁).trace ≤
      1025 * (G.averageDegree * Real.sqrt G.averageDegree * (Fintype.card V : ℝ)) := by
  classical
  intro hA Z₁
  have : Nonempty V := Fintype.card_pos_iff.mp (Nat.cast_pos.mp hn_pos)
  let d := G.averageDegree; let n : ℝ := (Fintype.card V : ℝ); let p := G.globalEdgeDensity
  let U := ↥(U_fin : Set V); let G_U := G.induce (U_fin : Set V)
  let A : Matrix U U ℝ := G_U.adjMatrix ℝ; let J : Matrix U U ℝ := Matrix.of (fun _ _ ↦ 1)
  let Λ : ℝ := Real.sqrt d; let D₃ : ℝ := d * Real.sqrt d * n; let c : ℝ := 1 / 10 ^ 16
  let t₀ : ℝ := 800 * Real.pi * c * Real.sqrt d; have hc0 : 0 ≤ c := by norm_num [c]
  have hd_pos : 0 < d := by linarith only [hd1]
  have hD₃_nn : 0 ≤ D₃ := by dsimp [D₃]; positivity
  let Z₂ := specFilter hA (fun t ↦ if Λ < t then t ^ 2 else 0)
  have hZ₂_psd : Z₂.PosSemidef := specFilter_posSemidef hA _ fun _ ↦ by split_ifs <;> positivity
  have hAA_Z₂ : (A * A - Z₂).PosSemidef := by
    have hAA_eq : A * A = specFilter hA (fun t ↦ t ^ 2) := by
      dsimp only [A]
      conv_lhs => rw [← specFilter_id hA, specFilter_sq hA id]
      rfl
    rw [hAA_eq, specFilter_sub]
    exact specFilter_posSemidef hA _ fun _ ↦ by
      split_ifs <;> simp only [sq_nonneg, sub_nonneg, le_rfl, sub_zero]
  have hZ₂_tr : Z₂.trace ≤ d * n := by
    have hAA : (A * A).trace ≤ ∑ u ∈ U_fin, (G.degree u : ℝ) := by
      simp only [Matrix.trace, Matrix.diag_apply, A, adjMatrix_mul_self_apply_self]
      rw [← sum_subtype_eq (S := U_fin) (fun u ↦ (G.degree u : ℝ))]
      exact Finset.sum_le_sum fun u _ ↦ Nat.cast_le.mpr (induce_degree_le G U_fin u)
    have hsub := hAA_Z₂.trace_nonneg; rw [Matrix.trace_sub] at hsub
    have hdn : d * n = ∑ v : V, (G.degree v : ℝ) := G.averageDegree_mul_card_eq_sum_degrees
    have hU_le : ∑ u ∈ U_fin, (G.degree u : ℝ) ≤ ∑ v : V, (G.degree v : ℝ) :=
      Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.cast_nonneg _
    linarith only [hsub, hAA, hdn, hU_le]
  have hJZ₂_tr : (J * Z₂).trace ≤ 256 * d ^ 2 * n := by
    have hJAA : (J * (A * A)).trace = ∑ i : U, (G_U.degree i : ℝ) ^ 2 := by
      rw [Matrix.trace_mul_comm J, Matrix.mul_assoc, Matrix.trace_mul_comm A]
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, J, Matrix.of_apply, mul_one,
        A, adjMatrix_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [sum_ite_adj_eq_degree G_U i, ← Finset.mul_sum]
      have hsym : ∑ x : U, (if G_U.Adj x i then (1 : ℝ) else 0) = (G_U.degree i : ℝ) := by
        simpa only [G_U.adj_comm] using sum_ite_adj_eq_degree G_U i
      rw [hsym, ← sq]
    have hsub := Matrix.trace_mul_nonneg_of_posSemidef allOnes_posSemidef hAA_Z₂
    rw [Matrix.mul_sub, Matrix.trace_sub, sub_nonneg, hJAA] at hsub
    calc (J * Z₂).trace ≤ ∑ i : U, (G_U.degree i : ℝ) ^ 2 := hsub
      _ ≤ ∑ _i : U, (16 * d) ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (Nat.cast_nonneg _) (hdeg i) 2
      _ = (Fintype.card U : ℝ) * (16 * d) ^ 2 := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ n * (16 * d) ^ 2 := mul_le_mul_of_nonneg_right (card_subtype_le U_fin) (sq_nonneg _)
      _ = 256 * d ^ 2 * n := by ring
  let X := (Z₁ * Z₁ * Z₁).trace
  have hX0 : 0 ≤ X := by
    dsimp only [X, Z₁]; rw [specFilter_cube, specFilter_trace]
    refine Finset.sum_nonneg fun i _ ↦ pow_nonneg ?_ 3
    split_ifs with h
    · exact (Real.sqrt_nonneg _).trans h.le
    · exact le_rfl
  have hZ₁_cube : Z₁ * Z₁ * Z₁ = A * Z₂ := by
    have hAZ₂ : A * Z₂ = specFilter hA (fun t ↦ t * if Λ < t then t ^ 2 else 0) := by
      conv_lhs => lhs; dsimp only [A]; rw [← specFilter_id hA]
      dsimp only [Z₂]; rw [specFilter_mul]; rfl
    dsimp only [Z₁]; rw [specFilter_cube, hAZ₂]
    exact specFilter_congr hA fun _ ↦ by dsimp only [Λ]; split_ifs <;> ring
  have hMZ₂ : ((discrepancyMatrix G).submatrix Subtype.val Subtype.val * Z₂).trace ≤
      t₀ * Z₂.trace + (R_U * Z₂).trace := by
    have hsub := Matrix.trace_mul_nonneg_of_posSemidef hTU_psd hZ₂_psd
    rw [Matrix.sub_mul, Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_sub,
      Matrix.trace_add, Matrix.trace_smul, smul_eq_mul, sub_nonneg] at hsub; exact hsub
  have hRZ₂ : (R_U * Z₂).trace ≤ (1 / 2 : ℝ) * X + 128 * Real.pi * c * D₃ := by
    have hZ₂_sq : (Z₂ᵀ * Z₂).trace ≤ 16 * d * X := by
      rw [specFilter_transpose hA]; dsimp only [Z₂, X, Z₁]
      rw [specFilter_sq, specFilter_cube, specFilter_trace, specFilter_trace, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_; split_ifs with h
      · exact (by ring : (hA.eigenvalues i ^ 2) ^ 2 = hA.eigenvalues i * hA.eigenvalues i ^ 3
          ).trans_le (mul_le_mul_of_nonneg_right (eigenvalue_adjMatrix_le_of_degree_le G_U
          hdeg hA i) (pow_nonneg ((Real.sqrt_nonneg _).trans h.le) 3))
      · rw [zero_pow (by norm_num), zero_pow (by norm_num), mul_zero]
    have hcs := trace_transpose_mul_le_sqrt_mul_sqrt R_U Z₂
    rw [← Real.sqrt_mul (trace_transpose_mul_self_nonneg R_U)] at hcs
    nth_rw 1 [herm_transpose_eq hRU_psd.1] at hcs
    have hRU' : (R_Uᵀ * R_U).trace ≤ 16 * Real.pi * (1 / 10 ^ 16 : ℝ) * Real.sqrt d * n := by
      simpa only [mul_assoc] using hRU_frob
    refine hcs.trans (Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩)
    nlinarith only [mul_le_mul hRU' hZ₂_sq (trace_transpose_mul_self_nonneg Z₂) (by positivity),
      (by dsimp only [c, D₃]; ring : (16 * Real.pi * (1 / 10 ^ 16 : ℝ) * Real.sqrt d * n) *
        (16 * d * X) = 2 * (128 * Real.pi * c * D₃) * X),
      sq_nonneg ((1 / 2 : ℝ) * X - 128 * Real.pi * c * D₃)]
  have hpJZ₂ : p * (J * Z₂).trace ≤ 512 * D₃ := by
    change p ≤ 2 * d / n at hp_div
    have h1 := mul_le_mul hp_div hJZ₂_tr (Matrix.trace_mul_nonneg_of_posSemidef
      allOnes_posSemidef hZ₂_psd) (by positivity)
    have hn_ne : n ≠ 0 := hn_pos.ne'
    have h2 : (2 * d / n) * (256 * d ^ 2 * n) = 512 * d ^ 3 := by field_simp [hn_ne]; ring
    change d ^ 3 ≤ D₃ at hd_cube
    linarith only [h1, hd_cube, h2]
  have hpi928 : 928 * Real.pi * c ≤ 1 / 2 := by dsimp [c]; linarith only [Real.pi_lt_four]
  have htZ₂ : t₀ * Z₂.trace ≤ 800 * Real.pi * c * D₃ := by
    exact (mul_le_mul_of_nonneg_left hZ₂_tr (by positivity)).trans_eq (by dsimp [t₀, D₃]; ring)
  have htr_sub : ((discrepancyMatrix G).submatrix Subtype.val Subtype.val * Z₂).trace =
      X + p * Z₂.trace - p * (J * Z₂).trace := by
    rw [discrepancy_submatrix_trace_mul G U_fin Z₂]
    dsimp only [X, p, J, A, G_U]
    rw [hZ₁_cube]
  have h928 : 800 * Real.pi * c * D₃ + 128 * Real.pi * c * D₃ ≤ (1 / 2 : ℝ) * D₃ := by
    linarith only [mul_le_mul_of_nonneg_right hpi928 hD₃_nn]
  have hpZ : 0 ≤ p * Z₂.trace := mul_nonneg G.globalEdgeDensity_nonneg hZ₂_psd.trace_nonneg
  have hMZ₂' : X + p * Z₂.trace - p * (J * Z₂).trace ≤ t₀ * Z₂.trace + (R_U * Z₂).trace := by
    rw [← htr_sub]; exact hMZ₂
  have hstep1 : X ≤ 512 * D₃ + t₀ * Z₂.trace + (R_U * Z₂).trace := by
    calc X ≤ X + p * Z₂.trace := le_add_of_nonneg_right hpZ
      _ = (X + p * Z₂.trace - p * (J * Z₂).trace) + p * (J * Z₂).trace := by ring
      _ ≤ (t₀ * Z₂.trace + (R_U * Z₂).trace) + 512 * D₃ := add_le_add hMZ₂' hpJZ₂
      _ = 512 * D₃ + t₀ * Z₂.trace + (R_U * Z₂).trace := by ring
  have hstep2 : X ≤ 512 * D₃ + 800 * Real.pi * c * D₃ +
      ((1 / 2 : ℝ) * X + 128 * Real.pi * c * D₃) :=
    hstep1.trans (add_le_add (add_le_add le_rfl htZ₂) hRZ₂)
  change X ≤ 1025 * D₃
  linarith only [hstep2, h928]

/-- Positive discrepancy lower bound in the sparse density regime
`1 ≤ G.averageDegree ≤ |V| ^ (2 / 3 : ℝ)` for sufficiently large graphs. -/
theorem positiveDiscrepancy_sparse_branch_bound :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, 2 ≤ N₀ ∧
      ∀ (V : Type u) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
        N₀ ≤ Fintype.card V → 1 ≤ G.averageDegree →
        G.averageDegree ≤ (Fintype.card V : ℝ) ^ (2 / 3 : ℝ) →
        c * G.averageDegree ^ (1 / 2 : ℝ) * (Fintype.card V : ℝ) ≤ G.positiveDiscrepancy := by
  refine ⟨1 / 10 ^ 16, by norm_num, 1024, by norm_num, fun V _ G _ hV hd1 hd2 ↦ ?_⟩; classical
  set d := G.averageDegree; set n : ℝ := (Fintype.card V : ℝ); set p := G.globalEdgeDensity
  have hn1024 : (1024 : ℝ) ≤ n := Nat.cast_le.mpr hV; have hn_pos : 0 < n := by linarith
  have hd_pos : 0 < d := by linarith only [hd1]
  have hd_cube : d ^ 3 ≤ d * Real.sqrt d * n := by
    have h1 : d ^ 3 ≤ n ^ 2 := by
      calc d ^ 3 ≤ (n ^ (2 / 3 : ℝ)) ^ (3 : ℕ) := pow_le_pow_left₀ hd_pos.le hd2 3
        _ = n ^ ((2 / 3 : ℝ) * (3 : ℕ)) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]
        _ = n ^ (2 : ℝ) := by norm_num
        _ = n ^ 2 := Real.rpow_two n
    have hsq : (d * Real.sqrt d) ^ 2 = d ^ 3 := by rw [mul_pow, Real.sq_sqrt hd_pos.le]; ring
    have h2 := (sq_le_sq₀ (mul_nonneg hd_pos.le (Real.sqrt_nonneg d)) hn_pos.le).mp (by linarith)
    linarith only [hsq, mul_le_mul_of_nonneg_left h2 (mul_nonneg hd_pos.le (Real.sqrt_nonneg d))]
  have hsmall : eps16 * (Real.sqrt d * n) * (1026 * d * Real.sqrt d * n + 1742 * d ^ 3) <
      (1 / 256 : ℝ) * (d ^ 2 * n ^ 2) := by
    have hsq_d : Real.sqrt d * Real.sqrt d = d := Real.mul_self_sqrt hd_pos.le
    have ht1 : Real.sqrt d * n * (1026 * d * Real.sqrt d * n) = 1026 * (d ^ 2 * n ^ 2) := by
      calc Real.sqrt d * n * (1026 * d * Real.sqrt d * n)
        _ = 1026 * ((Real.sqrt d * Real.sqrt d) * d * n ^ 2) := by ring
        _ = 1026 * (d ^ 2 * n ^ 2) := by rw [hsq_d]; ring
    have ht2 : Real.sqrt d * n * (1742 * d ^ 3) ≤ 1742 * (d ^ 2 * n ^ 2) := by
      calc Real.sqrt d * n * (1742 * d ^ 3)
        _ ≤ Real.sqrt d * n * (1742 * (d * Real.sqrt d * n)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hd_cube (by norm_num))
            (mul_nonneg (Real.sqrt_nonneg d) hn_pos.le)
        _ = 1742 * ((Real.sqrt d * Real.sqrt d) * d * n ^ 2) := by ring
        _ = 1742 * (d ^ 2 * n ^ 2) := by rw [hsq_d]; ring
    have hbd : (Real.sqrt d * n) * (1026 * d * Real.sqrt d * n + 1742 * d ^ 3) ≤
        2768 * (d ^ 2 * n ^ 2) := by linarith only [ht1, ht2]
    calc eps16 * (Real.sqrt d * n) * (1026 * d * Real.sqrt d * n + 1742 * d ^ 3)
      _ = eps16 * ((Real.sqrt d * n) * (1026 * d * Real.sqrt d * n + 1742 * d ^ 3)) := by ring
      _ ≤ eps16 * (2768 * (d ^ 2 * n ^ 2)) := mul_le_mul_of_nonneg_left hbd eps16_nonneg
      _ = (2768 * eps16) * (d ^ 2 * n ^ 2) := by ring
      _ < (1 / 256 : ℝ) * (d ^ 2 * n ^ 2) :=
        mul_lt_mul_of_pos_right inv16_bounds.1
          (mul_pos (sq_pos_of_pos hd_pos) (sq_pos_of_pos hn_pos))
  rw [← Real.sqrt_eq_rpow]
  have hsqrt_le_d : Real.sqrt d ≤ d :=
    Real.sqrt_le_iff.mpr ⟨hd_pos.le, by nlinarith only [hd1, hd_pos]⟩
  have h1_le_sqrt : 1 ≤ Real.sqrt d := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hd1
  have hd_le_45 : d ≤ n ^ (4 / 5 : ℝ) :=
    hd2.trans (Real.rpow_le_rpow_of_exponent_le (by linarith only [hn1024]) (by norm_num))
  have hnsqrt : n * Real.sqrt d ^ 2 ≤ d * n := by rw [Real.sq_sqrt hd_pos.le, mul_comm]
  rcases pruning_branch_dichotomy G hV h1_le_sqrt hsqrt_le_d hd_le_45 hnsqrt hsmall with
    h | ⟨U_fin, R_U, hRU_psd, hp_div, hdeg, hRU_frob, hTU_psd, hP2_le, _, hB3_lt⟩
  · exact h
  exfalso
  let U := ↥(U_fin : Set V); let G_U := G.induce (U_fin : Set V)
  let M_U : Matrix U U ℝ := (discrepancyMatrix G).submatrix Subtype.val Subtype.val
  let A : Matrix U U ℝ := G_U.adjMatrix ℝ; let Λ : ℝ := Real.sqrt d
  have hM := (isHermitian_discrepancyMatrix G).submatrix (Subtype.val : U → V)
  let P := specFilter hM (fun t ↦ if 0 < t then t else 0); let D₃ : ℝ := d * Real.sqrt d * n
  have hP_psd : P.PosSemidef := specFilter_posSemidef hM _ fun _ ↦ by split_ifs <;> linarith
  have hA : A.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr G_U.transpose_adjMatrix
  let Z₁ := specFilter hA (fun t ↦ if Λ < t then t else 0)
  have hZ₁_psd : Z₁.PosSemidef := specFilter_posSemidef hA _ fun _ ↦ by
    split_ifs with h
    · exact (Real.sqrt_nonneg _).trans h.le
    · exact le_rfl
  have hD₃_nn : 0 ≤ D₃ := by dsimp [D₃]; positivity
  have hZ₁_bd := sparse_Z1_cube_bound G hn_pos hd1 hd_cube hp_div hdeg hRU_psd hRU_frob hTU_psd
  change (Z₁ * Z₁ * Z₁).trace ≤ 1025 * D₃ at hZ₁_bd
  rw [show 1026 * d * Real.sqrt d * n = 1026 * D₃ by dsimp only [D₃]; ring] at hB3_lt
  change 1026 * D₃ < (P * P * P).trace at hB3_lt
  have hPP_psd : (P * P).PosSemidef := (show P * P = P ^ 2 from (sq P).symm) ▸ hP_psd.pow 2
  have hPt : Pᵀ = P := specFilter_transpose hM _
  have hP3_eq : P * P * P = M_U * (P * P) := by
    have hMP2 : M_U * (P * P) = specFilter hM (fun t ↦ t * (if 0 < t then t else 0) ^ 2) := by
      dsimp only [P]
      conv_lhs => lhs; dsimp only [M_U]; rw [← specFilter_id hM]
      conv_lhs => rhs; rw [specFilter_sq]
      rw [specFilter_mul]; rfl
    dsimp only [P]; rw [specFilter_cube, hMP2]
    exact specFilter_congr hM fun _ ↦ by split_ifs <;> ring
  have htr_M : (M_U * (P * P)).trace ≤ (A * (P * P)).trace + p * (Pᵀ * P).trace := by
    rw [discrepancy_submatrix_trace_mul G U_fin (P * P), show (P * P).trace = (Pᵀ * P).trace by
      rw [hPt]]; linarith only [mul_nonneg G.globalEdgeDensity_nonneg
      (Matrix.trace_mul_nonneg_of_posSemidef allOnes_posSemidef hPP_psd)]
  have htr_A : (A * (P * P)).trace ≤ Λ * (Pᵀ * P).trace + (1 / 3 : ℝ) * (Z₁ * Z₁ * Z₁).trace +
      (2 / 3 : ℝ) * (P * P * P).trace := by
    have hΛA : (Λ • (1 : Matrix U U ℝ) + Z₁ - A).PosSemidef := by
      have hmat : Λ • (1 : Matrix U U ℝ) + Z₁ - A =
          specFilter hA (fun t ↦ (Λ + if Λ < t then t else 0) - t) := by
        dsimp only [Z₁]
        rw [← specFilter_const hA Λ, specFilter_add]
        conv_lhs => rhs; rw [← specFilter_id hA]
        rw [specFilter_sub]; rfl
      rw [hmat]
      exact specFilter_posSemidef hA _ fun _ ↦ by split_ifs <;> linarith [Real.sqrt_nonneg d]
    have hnn := Matrix.trace_mul_nonneg_of_posSemidef hΛA hPP_psd
    rw [Matrix.sub_mul, Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_sub,
      Matrix.trace_add, Matrix.trace_smul, smul_eq_mul, sub_nonneg,
      show (P * P).trace = (Pᵀ * P).trace by rw [hPt]] at hnn
    linarith only [hnn, trace_mul_sq_le_young hZ₁_psd hP_psd]
  have hLp : 3 * (Λ + p) ≤ 6 * Real.sqrt d := by
    have hp1 : p ≤ Real.sqrt d := G.globalEdgeDensity_le_one.trans
      ((show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm) ▸ Real.sqrt_le_sqrt hd1)
    dsimp only [Λ]; linarith only [hp1]
  have hcoeff : 3 * (Λ * (Pᵀ * P).trace) + 3 * (p * (Pᵀ * P).trace) ≤ (3 / 8 : ℝ) * D₃ := by
    calc 3 * (Λ * (Pᵀ * P).trace) + 3 * (p * (Pᵀ * P).trace)
      _ = (3 * (Λ + p)) * (Pᵀ * P).trace := by ring
      _ ≤ (6 * Real.sqrt d) * ((1 / 16 : ℝ) * d * n) :=
        mul_le_mul hLp hP2_le (trace_transpose_mul_self_nonneg P) (by positivity)
      _ = (3 / 8 : ℝ) * D₃ := by dsimp only [D₃]; ring
  linarith only [hB3_lt, congrArg Matrix.trace hP3_eq, htr_M, htr_A, hcoeff, hZ₁_bd, hD₃_nn]

/-- Positive discrepancy lower bound in the medium density regime
`|V| ^ (2 / 3 : ℝ) ≤ G.averageDegree ≤ |V| ^ (4 / 5 : ℝ)` for sufficiently large graphs. -/
theorem positiveDiscrepancy_medium_branch_bound :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, 2 ≤ N₀ ∧
      ∀ (V : Type u) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
        N₀ ≤ Fintype.card V → (Fintype.card V : ℝ) ^ (2 / 3 : ℝ) ≤ G.averageDegree →
        G.averageDegree ≤ (Fintype.card V : ℝ) ^ (4 / 5 : ℝ) →
        c * (Fintype.card V : ℝ) ^ 2 / G.averageDegree ≤ G.positiveDiscrepancy := by
  refine ⟨1 / 10 ^ 16, by norm_num, 1024, by norm_num, fun V _ G _ hV hd1 hd2 ↦ ?_⟩; classical
  set d := G.averageDegree; set n : ℝ := (Fintype.card V : ℝ)
  have hn1024 : (1024 : ℝ) ≤ n := Nat.cast_le.mpr hV; have hn_pos : 0 < n := by linarith
  have hn2_le_d3 : n ^ 2 ≤ d ^ 3 := by
    have h1 := pow_le_pow_left₀ (Real.rpow_nonneg hn_pos.le _) hd1 3
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le] at h1; norm_num at h1; exact h1
  have hd_ge1 : 1 ≤ d := (Real.one_le_rpow (by linarith only [hn1024]) (by norm_num)).trans hd1
  have hd_pos : 0 < d := by linarith
  have hd_le_n : d ≤ n := hd2.trans ((Real.rpow_le_rpow_of_exponent_le (by linarith only [hn1024])
    (by norm_num)).trans_eq (Real.rpow_one _))
  obtain ⟨h2768, h4_64, h16pi, -⟩ := inv16_bounds
  have hsmall : eps16 * (n / d * n) * (d ^ 3 + 1742 * d ^ 3) < (1 / 256 : ℝ) * (d ^ 2 * n ^ 2) := by
    rw [show eps16 * (n / d * n) * (d ^ 3 + 1742 * d ^ 3) =
      1743 * eps16 * (d ^ 2 * n ^ 2) by field_simp [hd_pos.ne']; ring]
    exact mul_lt_mul_of_pos_right (by linarith only [h2768, eps16_nonneg]) (by positivity)
  rw [show (1 / 10 ^ 16 : ℝ) * n ^ 2 / d = (1 / 10 ^ 16 : ℝ) * (n / d) * n by ring]
  have hnd_le_d : n / d ≤ d := by rw [div_le_iff₀ hd_pos]; nlinarith only [hn2_le_d3, hd_ge1]
  have hn_nd_sq : n * (n / d) ^ 2 ≤ d * n := by
    rw [show n * (n / d) ^ 2 = n ^ 3 / d ^ 2 by ring, div_le_iff₀ (sq_pos_of_pos hd_pos)]
    nlinarith only [hn2_le_d3, hn_pos]
  rcases pruning_branch_dichotomy G hV ((one_le_div hd_pos).mpr hd_le_n)
      hnd_le_d hd2 hn_nd_sq hsmall with
    h | ⟨U_fin, R_U, _, _, _, hRU_frob, _, _, hP3_T3, hB3_lt⟩
  · exact h
  exfalso
  have hn4_d3 : n ^ 4 / d ^ 3 ≤ d ^ 3 := by
    rw [div_le_iff₀ (pow_pos hd_pos 3)]; nlinarith only [pow_le_pow_left₀ (sq_nonneg _) hn2_le_d3 2]
  have hmt3 : 4 * (Fintype.card ↥(U_fin : Set V) : ℝ) *
      (800 * Real.pi * (1 / 10 ^ 16 : ℝ) * (n / d)) ^ 3 ≤
      4 * (800 * Real.pi * (1 / 10 ^ 16 : ℝ)) ^ 3 * d ^ 3 :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (card_subtype_le U_fin) (by norm_num))
      (by positivity)).trans ((mul_le_mul_of_nonneg_left hn4_d3
      (by positivity : 0 ≤ 4 * (800 * Real.pi * (1 / 10 ^ 16 : ℝ)) ^ 3)).trans_eq' (by ring))
  have hn2_d_le_d2 : n / d * n ≤ d ^ 2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hd_pos]
    nlinarith only [hn2_le_d3, sq_nonneg d]
  have hRU2 : (R_Uᵀ * R_U).trace ≤ 16 * Real.pi * (1 / 10 ^ 16 : ℝ) * d ^ 2 := by
    change (R_Uᵀ * R_U).trace ≤ 16 * Real.pi * (1 / 10 ^ 16 * (n / d) * n) at hRU_frob
    linarith only [hRU_frob, mul_le_mul_of_nonneg_left hn2_d_le_d2
      (by positivity : 0 ≤ 16 * Real.pi * (1 / 10 ^ 16 : ℝ))]
  have hR3 : 4 * (R_Uᵀ * R_U).trace * Real.sqrt ((R_Uᵀ * R_U).trace) ≤
      64 * Real.pi * (1 / 10 ^ 16 : ℝ) * d ^ 3 :=
    (mul_le_mul (mul_le_mul_of_nonneg_left hRU2 (by norm_num)) (Real.sqrt_le_iff.mpr ⟨hd_pos.le,
      hRU2.trans (mul_le_of_le_one_left (sq_nonneg d) h16pi)⟩) (Real.sqrt_nonneg _)
      (by positivity)).trans_eq (by ring)
  linarith only [hB3_lt, hP3_T3, hmt3, hR3, mul_le_of_le_one_left (pow_pos hd_pos 3).le h4_64]

end SparseAndMedium

end PaperLib.SimpleGraph
