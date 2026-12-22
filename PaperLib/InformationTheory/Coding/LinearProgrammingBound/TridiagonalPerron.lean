module

public import PaperLib.InformationTheory.Coding.LinearProgrammingBound.RealKrawtchouk
public import Mathlib.Data.Matrix.Basic

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Compactness.Compact

/-!
# Symmetric Tridiagonal Krawtchouk Matrix, Perron–Frobenius Maximizer, and Rayleigh Bounds

This module constructs the symmetric tridiagonal truncation matrix `Real.krawtchoukTruncMatrix`
associated with the three-term recurrence of the orthonormalized real-parameter Krawtchouk
evaluations `Real.krawtchoukOrtho`, proves that its Rayleigh quotient on the nonnegative unit
sphere attains its maximum at a strictly positive eigenvector `(v, λ)`, derives the weighted linear
polynomial identity `(x₁ - x) g(x) = (v_t b_t / q) P_{t+1}(x)`, and establishes the uniform
flat-window Rayleigh bound `x₁ / n ≤ Real.lp1Arg q (t / n) + 5 / √n` for every real `q ≥ 2` and
`t < n`.

## Main declarations

* `Real.krawtchoukTruncMatrix`, `Real.krawtchoukTruncMatrix_def`,
  `Real.krawtchoukTruncMatrix_diag`, `Real.krawtchoukTruncMatrix_super`,
  `Real.krawtchoukTruncMatrix_sub`, `Real.krawtchoukTruncMatrix_symm`,
  `Real.krawtchoukTruncMatrix_nonneg`: symmetric tridiagonal matrix of the truncated three-term
  Krawtchouk recurrence.
* `Real.krawtchoukNormWeight`, `Real.krawtchoukNormWeight_def`, `Real.krawtchoukNormWeight_zero`,
  `Real.krawtchoukNormWeight_pos`, `Real.krawtchoukNormWeight_sq`: Krawtchouk normalization weights
  `√(n.choose k * (q - 1) ^ k)`.
* `Real.krawtchoukOrtho`, `Real.krawtchoukOrtho_def`, `Real.krawtchoukOrtho_zero_deg`,
  `Real.krawtchoukOrtho_zero_wt`, `Real.krawtchoukOrtho_three_term`: orthonormalized real-parameter
  Krawtchouk evaluations and their symmetric three-term recurrence.
* `Real.exists_pos_eigenvector_krawtchoukTruncMatrix`: existence of a strictly positive unit
  Perron–Frobenius maximizer `(v, λ)` for `krawtchoukTruncMatrix q n t` (`2 ≤ q`, `t < n`).
* `Real.krawtchoukOrtho_weighted_linear_eq`: the weighted linear identity
  `(x₁ - x) * g x = (v_t * b_t / q) * krawtchoukOrtho q n (t + 1) x`.
* `Real.rayleigh_flat_window_lower_bound`, `Real.x1_div_le_lp1Arg_add_five_div_sqrt`: flat-window
  Rayleigh quotient lower bound and uniform `O(n⁻¹/²)` cutoff estimate.

## References

* Stefano Della Fiore, Marco Dalai, *Bounds on $k$-hash distances and rates of linear codes*,
  arXiv:2505.05239 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Finset Set

namespace Real

/-! ### 1. Symmetric Tridiagonal Truncation Matrix and Perron–Frobenius Maximizer -/

section TruncMatrix

/-- Symmetric tridiagonal matrix of size `(t + 1) × (t + 1)` governing the three-term recurrence
of orthonormalized Krawtchouk evaluations `krawtchoukOrtho q n k w` on degrees `0, …, t`. -/
@[pp_nodot]
noncomputable def krawtchoukTruncMatrix (q : ℝ) (n t : ℕ) :
    Matrix (Fin (t + 1)) (Fin (t + 1)) ℝ :=
  Matrix.of fun i j ↦
    if i.val = j.val then (i.val : ℝ) * (q - 2)
    else if j.val = i.val + 1 then
      sqrt (((i.val : ℝ) + 1) * ((n - i.val : ℕ) : ℝ) * (q - 1))
    else if i.val = j.val + 1 then
      sqrt (((j.val : ℝ) + 1) * ((n - j.val : ℕ) : ℝ) * (q - 1))
    else 0

/-- Definitional expansion of `Real.krawtchoukTruncMatrix`. -/
theorem krawtchoukTruncMatrix_def (q : ℝ) (n t : ℕ) (i j : Fin (t + 1)) :
    krawtchoukTruncMatrix q n t i j =
      if i.val = j.val then (i.val : ℝ) * (q - 2)
      else if j.val = i.val + 1 then
        sqrt (((i.val : ℝ) + 1) * ((n - i.val : ℕ) : ℝ) * (q - 1))
      else if i.val = j.val + 1 then
        sqrt (((j.val : ℝ) + 1) * ((n - j.val : ℕ) : ℝ) * (q - 1))
      else 0 :=
  rfl

/-- Diagonal entries of `krawtchoukTruncMatrix`. -/
@[simp, grind =]
theorem krawtchoukTruncMatrix_diag (q : ℝ) (n t : ℕ) (k : Fin (t + 1)) :
    krawtchoukTruncMatrix q n t k k = (k.val : ℝ) * (q - 2) := by
  simp [krawtchoukTruncMatrix_def]

/-- Superdiagonal entries of `krawtchoukTruncMatrix`. -/
theorem krawtchoukTruncMatrix_super (q : ℝ) (n t : ℕ) {i j : Fin (t + 1)}
    (hij : j.val = i.val + 1) :
    krawtchoukTruncMatrix q n t i j =
      sqrt (((i.val : ℝ) + 1) * ((n - i.val : ℕ) : ℝ) * (q - 1)) := by
  have hne : i.val ≠ j.val := by omega
  rw [krawtchoukTruncMatrix_def, ite_eq_right hne, ite_eq_left hij]

/-- Subdiagonal entries of `krawtchoukTruncMatrix`. -/
theorem krawtchoukTruncMatrix_sub (q : ℝ) (n t : ℕ) {i j : Fin (t + 1)}
    (hij : i.val = j.val + 1) :
    krawtchoukTruncMatrix q n t i j =
      sqrt (((j.val : ℝ) + 1) * ((n - j.val : ℕ) : ℝ) * (q - 1)) := by
  have hne : i.val ≠ j.val := by omega
  have hne2 : j.val ≠ i.val + 1 := by omega
  rw [krawtchoukTruncMatrix_def, ite_eq_right hne, ite_eq_right hne2, ite_eq_left hij]

/-- `krawtchoukTruncMatrix q n t` is symmetric. -/
theorem krawtchoukTruncMatrix_symm (q : ℝ) (n t : ℕ) (i j : Fin (t + 1)) :
    krawtchoukTruncMatrix q n t i j = krawtchoukTruncMatrix q n t j i := by
  rw [krawtchoukTruncMatrix_def, krawtchoukTruncMatrix_def]
  split_ifs with h1 h2 h3 h4 h5 h6
  all_goals first
    | rfl
    | (congr 1; exact_mod_cast h1)
    | (exfalso; omega)

/-- Every entry of `krawtchoukTruncMatrix q n t` is nonnegative when `2 ≤ q`. -/
theorem krawtchoukTruncMatrix_nonneg {q : ℝ} (hq : 2 ≤ q) (n t : ℕ) (i j : Fin (t + 1)) :
    0 ≤ krawtchoukTruncMatrix q n t i j := by
  rw [krawtchoukTruncMatrix_def]
  split_ifs
  · exact mul_nonneg (Nat.cast_nonneg _) (by linarith)
  · exact sqrt_nonneg _
  · exact sqrt_nonneg _
  · exact le_rfl

private lemma krawtchoukTruncMatrix_super_pos {q : ℝ} (hq : 2 ≤ q) {n t : ℕ} (htn : t < n)
    {i j : Fin (t + 1)} (hij : j.val = i.val + 1) :
    0 < krawtchoukTruncMatrix q n t i j := by
  rw [krawtchoukTruncMatrix_super q n t hij, sqrt_pos]
  have hin : i.val < n := by omega
  have h2 : (0 : ℝ) < ((n - i.val : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hin
  have h3 : (0 : ℝ) < q - 1 := by linarith
  positivity

private lemma krawtchoukTruncMatrix_sub_pos {q : ℝ} (hq : 2 ≤ q) {n t : ℕ} (htn : t < n)
    {i j : Fin (t + 1)} (hij : i.val = j.val + 1) :
    0 < krawtchoukTruncMatrix q n t i j := by
  rw [krawtchoukTruncMatrix_symm]
  exact krawtchoukTruncMatrix_super_pos hq htn hij

private lemma isCompact_nonneg_unit_sphere (m : ℕ) :
    IsCompact {v : Fin (m + 1) → ℝ | (∀ k, 0 ≤ v k) ∧ ∑ k, v k ^ 2 = 1} := by
  let S : Set (Fin (m + 1) → ℝ) := {v | (∀ k, 0 ≤ v k) ∧ ∑ k, v k ^ 2 = 1}
  let K : Set (Fin (m + 1) → ℝ) := Set.pi Set.univ fun _ ↦ Icc (-1 : ℝ) 1
  have hK : IsCompact K := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hS_sub : S ⊆ K := fun v hv k _ ↦ by
    have hle : v k ^ 2 ≤ 1 :=
      (Finset.single_le_sum (fun j _ ↦ sq_nonneg (v j)) (Finset.mem_univ k)).trans_eq hv.2
    exact ⟨by nlinarith, by nlinarith⟩
  have hS_eq : S = (⋂ k : Fin (m + 1), {v : Fin (m + 1) → ℝ | 0 ≤ v k}) ∩
      {v : Fin (m + 1) → ℝ | ∑ k, v k ^ 2 = 1} := by
    ext v; simp [S]
  have hS_closed : IsClosed S := by
    rw [hS_eq]
    refine IsClosed.inter (isClosed_iInter fun k ↦ isClosed_Ici.preimage (continuous_apply k)) ?_
    exact isClosed_singleton.preimage (by fun_prop)
  exact hK.of_isClosed_subset hS_closed hS_sub

private lemma quadForm_add_single_smul {m : ℕ} (M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (hMsymm : ∀ i j, M i j = M j i) (v : Fin (m + 1) → ℝ) (k : Fin (m + 1)) (ε : ℝ) :
    (∑ i, ∑ j, M i j * (v + ε • (Pi.single k 1 : Fin (m + 1) → ℝ)) i *
        (v + ε • (Pi.single k 1 : Fin (m + 1) → ℝ)) j) =
      (∑ i, ∑ j, M i j * v i * v j) +
        2 * ε * (∑ j, M k j * v j) + ε ^ 2 * M k k := by
  let δ : Fin (m + 1) → ℝ := Pi.single k 1
  change (∑ i, ∑ j, M i j * (v + ε • δ) i * (v + ε • δ) j) = _
  have hterm : ∀ i j : Fin (m + 1), M i j * (v + ε • δ) i * (v + ε • δ) j =
      M i j * v i * v j + (ε * (δ i * (M i j * v j)) + ε * (δ j * (M i j * v i))) +
        ε ^ 2 * (δ i * δ j * M i j) := fun i j ↦ by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hlin1 : ∑ i, δ i * ∑ j, M i j * v j = ∑ j, M k j * v j := by
    rw [Finset.sum_eq_single k]
    · simp [δ]
    · intro i _ hik; simp [δ, Pi.single_eq_of_ne hik]
    · intro hk; exact absurd (Finset.mem_univ k) hk
  have hlin2 : ∑ i, ∑ j, δ j * (M i j * v i) = ∑ j, M k j * v j := by
    rw [Finset.sum_comm, Finset.sum_eq_single k]
    · exact Finset.sum_congr rfl fun i _ ↦ by simp [δ, hMsymm i k]
    · intro j _ hjk; exact Finset.sum_eq_zero fun i _ ↦ by simp [δ, Pi.single_eq_of_ne hjk]
    · intro hk; exact absurd (Finset.mem_univ k) hk
  have hquad : ∑ i, ∑ j, δ i * δ j * M i j = M k k := by
    rw [Finset.sum_eq_single k]
    · rw [Finset.sum_eq_single k]
      · simp [δ]
      · intro j _ hjk; simp [δ, Pi.single_eq_of_ne hjk]
      · intro hk; exact absurd (Finset.mem_univ k) hk
    · intro i _ hik; exact Finset.sum_eq_zero fun j _ ↦ by simp [δ, Pi.single_eq_of_ne hik]
    · intro hk; exact absurd (Finset.mem_univ k) hk
  rw [hlin1, hlin2, hquad]; ring

private lemma sum_sq_add_single_smul {m : ℕ} (v : Fin (m + 1) → ℝ) (k : Fin (m + 1)) (ε : ℝ) :
    (∑ i, (v + ε • (Pi.single k 1 : Fin (m + 1) → ℝ)) i ^ 2) =
      (∑ i, v i ^ 2) + 2 * ε * v k + ε ^ 2 := by
  let δ : Fin (m + 1) → ℝ := Pi.single k 1
  change (∑ i, (v + ε • δ) i ^ 2) = _
  have hterm : ∀ i : Fin (m + 1), (v + ε • δ) i ^ 2 =
      v i ^ 2 + 2 * ε * (δ i * v i) + ε ^ 2 * δ i ^ 2 := fun i ↦ by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
  have h1 : ∑ i, δ i * v i = v k := by
    rw [Finset.sum_eq_single k]
    · simp [δ]
    · intro i _ hik; simp [δ, Pi.single_eq_of_ne hik]
    · intro hk; exact absurd (Finset.mem_univ k) hk
  have h2 : ∑ i, δ i ^ 2 = 1 := by
    rw [Finset.sum_eq_single k]
    · simp [δ]
    · intro i _ hik; simp [δ, Pi.single_eq_of_ne hik]
    · intro hk; exact absurd (Finset.mem_univ k) hk
  rw [h1, h2]; ring

/-- **Perron–Frobenius maximizer for `krawtchoukTruncMatrix`**: whenever `2 ≤ q` and `t < n`,
the Rayleigh quotient of `krawtchoukTruncMatrix q n t` attains its maximum `lam ≥ 0` on the
nonnegative unit sphere at a strictly positive eigenvector `v` (`0 < v k` for all `k`). -/
theorem exists_pos_eigenvector_krawtchoukTruncMatrix {q : ℝ} (hq : 2 ≤ q) {n t : ℕ}
    (htn : t < n) :
    ∃ v : Fin (t + 1) → ℝ, ∃ lam : ℝ,
      (∀ k, 0 < v k) ∧ (∑ k, v k ^ 2 = 1) ∧ 0 ≤ lam ∧
      (∀ k, ∑ j, krawtchoukTruncMatrix q n t k j * v j = lam * v k) ∧
      (∀ u : Fin (t + 1) → ℝ, (∀ k, 0 ≤ u k) → ∑ k, u k ^ 2 = 1 →
        ∑ i, ∑ j, krawtchoukTruncMatrix q n t i j * u i * u j ≤ lam) := by
  let M := krawtchoukTruncMatrix q n t
  let S : Set (Fin (t + 1) → ℝ) := {v | (∀ k, 0 ≤ v k) ∧ ∑ k, v k ^ 2 = 1}
  let Q : (Fin (t + 1) → ℝ) → ℝ := fun u ↦ ∑ i, ∑ j, M i j * u i * u j
  have hS_ne : S.Nonempty := ⟨Pi.single 0 1, ⟨fun k ↦ by
    by_cases hk : k = 0
    · subst hk; simp
    · simp [Pi.single_eq_of_ne hk], by
    rw [Finset.sum_eq_single 0]
    · simp
    · intro k _ hk; simp [Pi.single_eq_of_ne hk]
    · intro h0; exact absurd (Finset.mem_univ 0) h0⟩⟩
  have hQ_cont : Continuous Q := by dsimp [Q]; fun_prop
  obtain ⟨v, hvS, hvMax⟩ :=
    (isCompact_nonneg_unit_sphere t).exists_isMaxOn hS_ne hQ_cont.continuousOn
  set lam : ℝ := Q v
  have hv_nn : ∀ k, 0 ≤ v k := hvS.1
  have hv_norm : ∑ k, v k ^ 2 = 1 := hvS.2
  have hlam_nn : 0 ≤ lam := Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
    mul_nonneg (mul_nonneg (krawtchoukTruncMatrix_nonneg hq n t i j) (hv_nn i)) (hv_nn j)
  have hmax_ray : ∀ u : Fin (t + 1) → ℝ, (∀ k, 0 ≤ u k) →
      Q u ≤ lam * ∑ k, u k ^ 2 := fun u hu_nn ↦ by
    by_cases hnorm : ∑ k, u k ^ 2 = 0
    · have hu0 : ∀ k, u k = 0 := fun k ↦ by
        have hsq : u k ^ 2 ≤ 0 :=
          (Finset.single_le_sum (fun j _ ↦ sq_nonneg (u j)) (Finset.mem_univ k)).trans_eq hnorm
        exact sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))
      simp [Q, hu0]
    · have hnorm_pos : 0 < ∑ k, u k ^ 2 :=
        lt_of_le_of_ne (Finset.sum_nonneg fun k _ ↦ sq_nonneg (u k)) (Ne.symm hnorm)
      let c : ℝ := 1 / sqrt (∑ k, u k ^ 2)
      let u' : Fin (t + 1) → ℝ := c • u
      have hu'_mem : u' ∈ S := by
        refine ⟨fun k ↦ mul_nonneg (by positivity) (hu_nn k), ?_⟩
        calc
          ∑ k, (c * u k) ^ 2 = c ^ 2 * ∑ k, u k ^ 2 := by simp_rw [mul_pow, ← Finset.mul_sum]
          _ = 1 := by
            dsimp [c]; rw [div_pow, one_pow, sq_sqrt hnorm_pos.le, one_div_mul_cancel hnorm_pos.ne']
      have hle : Q u' ≤ lam := hvMax hu'_mem
      have hQu' : Q u' = c ^ 2 * Q u := by
        simp only [Q, u', Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hQu'] at hle
      have hc2_pos : 0 < c ^ 2 := by positivity
      have hle' := div_le_div_of_nonneg_right hle hc2_pos.le
      rw [mul_div_cancel_left₀ _ hc2_pos.ne'] at hle'
      have hinv : lam / c ^ 2 = lam * ∑ k, u k ^ 2 := by
        dsimp [c]; rw [div_pow, one_pow, sq_sqrt hnorm_pos.le, one_div, div_inv_eq_mul]
      exact hle'.trans_eq hinv
  let d : Fin (t + 1) → ℝ := fun k ↦ (∑ j, M k j * v j) - lam * v k
  have hd_le : ∀ k, d k ≤ 0 := fun k ↦ by
    have hpert : ∀ ε : ℝ, 0 < ε → 2 * d k + ε * (M k k - lam) ≤ 0 := fun ε hε ↦ by
      let u : Fin (t + 1) → ℝ := v + ε • (Pi.single k 1 : Fin (t + 1) → ℝ)
      have hu_nn : ∀ i, 0 ≤ u i := fun i ↦ by
        simp only [u, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        by_cases hi : i = k
        · subst hi; simp; linarith [hv_nn i]
        · simp [hi, hv_nn i]
      have hray := hmax_ray (v + ε • (Pi.single k 1 : Fin (t + 1) → ℝ)) hu_nn
      dsimp only [Q] at hray
      rw [quadForm_add_single_smul M (krawtchoukTruncMatrix_symm q n t) v k ε,
        sum_sq_add_single_smul v k ε, hv_norm] at hray
      change Q v + 2 * ε * ∑ j, M k j * v j + ε ^ 2 * M k k ≤
        lam * (1 + 2 * ε * v k + ε ^ 2) at hray
      have hmul : ε * (2 * d k + ε * (M k k - lam)) ≤ 0 := by dsimp [d]; linarith
      exact nonpos_of_mul_nonpos_right hmul hε
    by_contra hpos
    push Not at hpos
    set ε : ℝ := d k / (|M k k - lam| + 1)
    have hε_pos : 0 < ε := div_pos hpos (by positivity)
    have h1 := hpert ε hε_pos
    have hneg_le : -(M k k - lam) ≤ |M k k - lam| + 1 :=
      (neg_le_abs _).trans (le_add_of_nonneg_right zero_le_one)
    have hmul_le : -d k ≤ ε * (M k k - lam) := by
      rw [neg_le, ← neg_mul]
      have hle' : ε * (-(M k k - lam)) ≤ ε * (|M k k - lam| + 1) :=
        mul_le_mul_of_nonneg_left hneg_le hε_pos.le
      have hcancel : ε * (|M k k - lam| + 1) = d k := div_mul_cancel₀ _ (by positivity)
      linarith
    linarith
  have hsum_vd : ∑ k, v k * d k = 0 := by
    have h1 : ∑ k, ∑ j, v k * (M k j * v j) = Q v :=
      Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    have h2 : ∑ k, v k * (lam * v k) = lam * ∑ k, v k ^ 2 := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
    calc
      ∑ k, v k * d k = (∑ k, ∑ j, v k * (M k j * v j)) - ∑ k, v k * (lam * v k) := by
        simp_rw [d, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
      _ = Q v - lam * ∑ k, v k ^ 2 := by rw [h1, h2]
      _ = 0 := by rw [hv_norm, mul_one]; exact sub_self lam
  have hvd_eq : ∀ k, v k * d k = 0 := fun k ↦ by
    have hneg_sum : ∑ j, -(v j * d j) = 0 := by simp [hsum_vd]
    have hneg_zero := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
      neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (hv_nn j) (hd_le j))).mp hneg_sum k
      (Finset.mem_univ k)
    linarith
  have hv_pos : ∀ k, 0 < v k := fun k ↦ by
    by_contra hnot
    have hk0 : v k = 0 := le_antisymm (le_of_not_gt hnot) (hv_nn k)
    have hprop : ∀ i j : Fin (t + 1), v i = 0 →
        (j.val = i.val + 1 ∨ i.val = j.val + 1) → v j = 0 := fun i j hi0 hadj ↦ by
      have hdi_le : ∑ m, M i m * v m ≤ 0 := by simpa [d, hi0] using hd_le i
      have hdi_ge : 0 ≤ ∑ m, M i m * v m :=
        Finset.sum_nonneg fun m _ ↦ mul_nonneg (krawtchoukTruncMatrix_nonneg hq n t i m) (hv_nn m)
      have hrow_zero : M i j * v j = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun m _ ↦
          mul_nonneg (krawtchoukTruncMatrix_nonneg hq n t i m) (hv_nn m)).mp
          (le_antisymm hdi_le hdi_ge) j (Finset.mem_univ j)
      have hM_pos : 0 < M i j := hadj.elim (krawtchoukTruncMatrix_super_pos hq htn)
        (krawtchoukTruncMatrix_sub_pos hq htn)
      exact (mul_eq_zero.mp hrow_zero).resolve_left hM_pos.ne'
    have hup : ∀ m : ℕ, (hm : k.val + m < t + 1) → v ⟨k.val + m, hm⟩ = 0 := fun m ↦ by
      induction m with
      | zero => intro hm; simpa [Fin.eta] using hk0
      | succ m ih =>
        intro hm
        exact hprop ⟨k.val + m, by omega⟩ ⟨k.val + (m + 1), hm⟩ (ih (by omega)) (Or.inl rfl)
    have hdown : ∀ m : ℕ, (hm : m ≤ k.val) → v ⟨k.val - m, by omega⟩ = 0 := fun m ↦ by
      induction m with
      | zero => intro _; simpa [Fin.eta] using hk0
      | succ m ih =>
        intro hm
        exact hprop ⟨k.val - m, by omega⟩ ⟨k.val - (m + 1), by omega⟩ (ih (by omega))
          (Or.inr (by dsimp; omega))
    have hall0 : ∀ j : Fin (t + 1), v j = 0 := fun j ↦ by
      rcases le_or_gt k.val j.val with hle | hlt
      · have heq : (⟨k.val + (j.val - k.val), by omega⟩ : Fin (t + 1)) = j :=
          Fin.ext (by dsimp; omega)
        rw [← heq]; exact hup (j.val - k.val) (by omega)
      · have heq : (⟨k.val - (k.val - j.val), by omega⟩ : Fin (t + 1)) = j :=
          Fin.ext (by dsimp; omega)
        rw [← heq]; exact hdown (k.val - j.val) (by omega)
    have hsum0 : ∑ j, v j ^ 2 = 0 := Finset.sum_eq_zero fun j _ ↦ by simp [hall0 j]
    linarith [hv_norm]
  refine ⟨v, lam, hv_pos, hv_norm, hlam_nn, fun k ↦ ?_, fun u hu_nn hu_norm ↦ ?_⟩
  · have hdk0 : d k = 0 := (mul_eq_zero.mp (hvd_eq k)).resolve_left (hv_pos k).ne'
    dsimp [d] at hdk0; linarith
  · simpa [Q, hu_norm] using hmax_ray u hu_nn

end TruncMatrix

/-! ### 2. Orthonormal Krawtchouk Recurrence and Weighted Linear Identity -/

section OrthoRecurrence

/-- Normalization weight `√((n.choose k) * (q - 1) ^ k)` for Krawtchouk polynomials of degree
`k` at length `n` and parameter `q`. -/
@[pp_nodot]
noncomputable def krawtchoukNormWeight (q : ℝ) (n k : ℕ) : ℝ :=
  sqrt ((n.choose k : ℝ) * (q - 1) ^ k)

/-- Definitional expansion of `Real.krawtchoukNormWeight`. -/
theorem krawtchoukNormWeight_def (q : ℝ) (n k : ℕ) :
    krawtchoukNormWeight q n k = sqrt ((n.choose k : ℝ) * (q - 1) ^ k) :=
  rfl

/-- At `k = 0`, `krawtchoukNormWeight q n 0 = 1`. -/
@[simp, grind =]
theorem krawtchoukNormWeight_zero (q : ℝ) (n : ℕ) : krawtchoukNormWeight q n 0 = 1 := by
  simp [krawtchoukNormWeight_def]

/-- Positivity of `krawtchoukNormWeight q n k` for `1 < q` and `k ≤ n`. -/
theorem krawtchoukNormWeight_pos {q : ℝ} (hq : 1 < q) {n k : ℕ} (hk : k ≤ n) :
    0 < krawtchoukNormWeight q n k := by
  rw [krawtchoukNormWeight_def, sqrt_pos]
  have hch : (0 : ℝ) < n.choose k := by exact_mod_cast Nat.choose_pos hk
  have hq1 : 0 < q - 1 := by linarith
  positivity

/-- Square of `krawtchoukNormWeight q n k` when `1 ≤ q`. -/
theorem krawtchoukNormWeight_sq {q : ℝ} (hq : 1 ≤ q) (n k : ℕ) :
    krawtchoukNormWeight q n k ^ 2 = (n.choose k : ℝ) * (q - 1) ^ k := by
  rw [krawtchoukNormWeight_def, sq_sqrt]
  have hq1 : 0 ≤ q - 1 := by linarith
  positivity

/-- Orthonormalized Krawtchouk evaluation
`krawtchoukEval q n k w / krawtchoukNormWeight q n k`. -/
@[pp_nodot]
noncomputable def krawtchoukOrtho (q : ℝ) (n k w : ℕ) : ℝ :=
  krawtchoukEval q n k w / krawtchoukNormWeight q n k

/-- Definitional expansion of `Real.krawtchoukOrtho`. -/
theorem krawtchoukOrtho_def (q : ℝ) (n k w : ℕ) :
    krawtchoukOrtho q n k w = krawtchoukEval q n k w / krawtchoukNormWeight q n k :=
  rfl

/-- At degree `k = 0`, `krawtchoukOrtho q n 0 w = 1`. -/
@[simp, grind =]
theorem krawtchoukOrtho_zero_deg (q : ℝ) (n w : ℕ) : krawtchoukOrtho q n 0 w = 1 := by
  simp [krawtchoukOrtho_def]

/-- At weight `w = 0`, `krawtchoukOrtho q n k 0 = krawtchoukNormWeight q n k` for `1 ≤ q`. -/
@[simp, grind =]
theorem krawtchoukOrtho_zero_wt {q : ℝ} (hq : 1 ≤ q) (n k : ℕ) :
    krawtchoukOrtho q n k 0 = krawtchoukNormWeight q n k := by
  rw [krawtchoukOrtho_def, krawtchoukEval_zero_wt, ← krawtchoukNormWeight_sq hq, sq]
  by_cases h0 : krawtchoukNormWeight q n k = 0
  · simp [h0]
  · exact mul_div_cancel_right₀ _ h0

private lemma krawtchoukNormWeight_ratio_succ {q : ℝ} (hq : 1 < q) {n k : ℕ} (hk : k < n) :
    ((k : ℝ) + 1) * (krawtchoukNormWeight q n (k + 1) / krawtchoukNormWeight q n k) =
      sqrt (((k : ℝ) + 1) * ((n - k : ℕ) : ℝ) * (q - 1)) := by
  have hwk : 0 < krawtchoukNormWeight q n k := krawtchoukNormWeight_pos hq hk.le
  have hwk1 : 0 < krawtchoukNormWeight q n (k + 1) := krawtchoukNormWeight_pos hq hk
  have hch : ((k : ℝ) + 1) * (n.choose (k + 1) : ℝ) = ((n - k : ℕ) : ℝ) * (n.choose k : ℝ) := by
    exact_mod_cast (by linarith [Nat.choose_succ_right_eq n k] :
      (k + 1) * n.choose (k + 1) = (n - k) * n.choose k)
  have hq1 : 0 < q - 1 := by linarith
  have hch_pos : (0 : ℝ) < n.choose k := by exact_mod_cast Nat.choose_pos hk.le
  have hsq : (((k : ℝ) + 1) * (krawtchoukNormWeight q n (k + 1) / krawtchoukNormWeight q n k)) ^ 2 =
      ((k : ℝ) + 1) * ((n - k : ℕ) : ℝ) * (q - 1) := by
    calc
      (((k : ℝ) + 1) * (krawtchoukNormWeight q n (k + 1) / krawtchoukNormWeight q n k)) ^ 2
          = ((k : ℝ) + 1) ^ 2 *
              (krawtchoukNormWeight q n (k + 1) ^ 2 / krawtchoukNormWeight q n k ^ 2) := by ring
      _ = ((k : ℝ) + 1) ^ 2 *
            (((n.choose (k + 1) : ℝ) * (q - 1) ^ (k + 1)) /
              ((n.choose k : ℝ) * (q - 1) ^ k)) := by
            rw [krawtchoukNormWeight_sq hq.le, krawtchoukNormWeight_sq hq.le]
      _ = ((k : ℝ) + 1) * (((k : ℝ) + 1) * (n.choose (k + 1) : ℝ)) / (n.choose k : ℝ) *
            ((q - 1) ^ (k + 1) / (q - 1) ^ k) := by ring
      _ = ((k : ℝ) + 1) * (((n - k : ℕ) : ℝ) * (n.choose k : ℝ)) / (n.choose k : ℝ) * (q - 1) := by
            rw [hch, pow_succ, mul_div_cancel_left₀ _ (pow_ne_zero k hq1.ne')]
      _ = ((k : ℝ) + 1) * ((n - k : ℕ) : ℝ) * (q - 1) := by field_simp [hch_pos.ne']
  symm
  rw [sqrt_eq_iff_mul_self_eq (by positivity) (by positivity), ← sq]
  exact hsq.symm

private lemma krawtchoukNormWeight_ratio_pred {q : ℝ} (hq : 1 < q) {n k : ℕ} (hk0 : 1 ≤ k)
    (hkn : k ≤ n) :
    ((n - k + 1 : ℕ) : ℝ) * (q - 1) *
        (krawtchoukNormWeight q n (k - 1) / krawtchoukNormWeight q n k) =
      sqrt (((k : ℝ) - 1 + 1) * ((n - (k - 1) : ℕ) : ℝ) * (q - 1)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hk0)
  have hm_lt : m < n := hkn
  have hwm : 0 < krawtchoukNormWeight q n m := krawtchoukNormWeight_pos hq hm_lt.le
  have hwm1 : 0 < krawtchoukNormWeight q n (m + 1) := krawtchoukNormWeight_pos hq hkn
  have hch : ((m : ℝ) + 1) * (n.choose (m + 1) : ℝ) = ((n - m : ℕ) : ℝ) * (n.choose m : ℝ) := by
    exact_mod_cast (by linarith [Nat.choose_succ_right_eq n m] :
      (m + 1) * n.choose (m + 1) = (n - m) * n.choose m)
  have hq1 : 0 < q - 1 := by linarith
  have hch1_pos : (0 : ℝ) < n.choose (m + 1) := by exact_mod_cast Nat.choose_pos hkn
  have hsub1 : m.succ - 1 = m := rfl
  have hsub2 : n - m.succ + 1 = n - m := by omega
  have hcast : ((m.succ : ℕ) : ℝ) - 1 + 1 = (m : ℝ) + 1 := by push_cast; ring
  rw [hsub1, hsub2, hcast]
  have hsq : (((n - m : ℕ) : ℝ) * (q - 1) *
      (krawtchoukNormWeight q n m / krawtchoukNormWeight q n m.succ)) ^ 2 =
      ((m : ℝ) + 1) * ((n - m : ℕ) : ℝ) * (q - 1) := by
    change (((n - m : ℕ) : ℝ) * (q - 1) *
        (krawtchoukNormWeight q n m / krawtchoukNormWeight q n (m + 1))) ^ 2 = _
    rw [mul_pow, mul_pow, div_pow, krawtchoukNormWeight_sq hq.le, krawtchoukNormWeight_sq hq.le]
    have hpow_ne : (q - 1) ^ m ≠ 0 := pow_ne_zero m hq1.ne'
    have h1 :
        ((n - m : ℕ) : ℝ) ^ 2 * (q - 1) ^ 2 *
            (((n.choose m : ℝ) * (q - 1) ^ m) /
              ((n.choose (m + 1) : ℝ) * (q - 1) ^ (m + 1))) =
          ((n - m : ℕ) : ℝ) * (((n - m : ℕ) : ℝ) * (n.choose m : ℝ)) * (q - 1) /
            (n.choose (m + 1) : ℝ) := by
      rw [pow_succ (q - 1) m]
      field_simp [hch1_pos.ne', hq1.ne', hpow_ne]
    rw [h1, ← hch]
    field_simp [hch1_pos.ne']
  symm
  rw [sqrt_eq_iff_mul_self_eq (by positivity) (by positivity), ← sq]
  exact hsq.symm

/-- **Symmetric three-term recurrence** for `Real.krawtchoukOrtho`: for `1 < q`, `k < n`, and
`w ≤ n`, `(n * (q - 1) - q * w) * P_k(w) = b_k * P_{k+1}(w) + k * (q - 2) * P_k(w) +
b_{k-1} * P_{k-1}(w)`. -/
theorem krawtchoukOrtho_three_term {q : ℝ} (hq : 1 < q) {n k w : ℕ} (hk : k < n) (hw : w ≤ n) :
    ((n : ℝ) * (q - 1) - q * (w : ℝ)) * krawtchoukOrtho q n k w =
      sqrt (((k : ℝ) + 1) * ((n - k : ℕ) : ℝ) * (q - 1)) * krawtchoukOrtho q n (k + 1) w +
        (k : ℝ) * (q - 2) * krawtchoukOrtho q n k w +
        if k = 0 then 0
        else sqrt ((((k - 1 : ℕ) : ℝ) + 1) * ((n - (k - 1) : ℕ) : ℝ) * (q - 1)) *
          krawtchoukOrtho q n (k - 1) w := by
  have hwk : 0 < krawtchoukNormWeight q n k := krawtchoukNormWeight_pos hq hk.le
  have hwk1 : 0 < krawtchoukNormWeight q n (k + 1) := krawtchoukNormWeight_pos hq hk
  have h3 := congrArg (· / krawtchoukNormWeight q n k) (krawtchoukEval_three_term q hk.le hw)
  rw [mul_div_assoc, ← krawtchoukOrtho_def] at h3
  rw [h3, add_div, add_div]
  have hfirst : (k + 1 : ℝ) * krawtchoukEval q n (k + 1) w / krawtchoukNormWeight q n k =
      sqrt (((k : ℝ) + 1) * ((n - k : ℕ) : ℝ) * (q - 1)) * krawtchoukOrtho q n (k + 1) w := by
    rw [← krawtchoukNormWeight_ratio_succ hq hk, krawtchoukOrtho_def]
    field_simp [hwk.ne', hwk1.ne']
  have hmid : (k : ℝ) * (q - 2) * krawtchoukEval q n k w / krawtchoukNormWeight q n k =
      (k : ℝ) * (q - 2) * krawtchoukOrtho q n k w := by
    rw [krawtchoukOrtho_def]; ring
  rw [hfirst, hmid]
  congr 1
  split_ifs with hk0
  · simp
  · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
    have hwk_pred : 0 < krawtchoukNormWeight q n (k - 1) := krawtchoukNormWeight_pos hq (by omega)
    have hpred := krawtchoukNormWeight_ratio_pred hq hk1 hk.le
    rw [show (k : ℝ) - 1 + 1 = ((k - 1 : ℕ) : ℝ) + 1 by
      rw [Nat.cast_sub hk1, Nat.cast_one]] at hpred
    rw [← hpred, krawtchoukOrtho_def]
    field_simp [hwk.ne', hwk_pred.ne']

private lemma sum_truncMatrix_mul_eq {q : ℝ} {n t : ℕ} (k : Fin (t + 1)) (f : ℕ → ℝ) :
    (∑ j : Fin (t + 1), krawtchoukTruncMatrix q n t k j * f j.val) =
      (if k.val < t then
        sqrt (((k.val : ℝ) + 1) * ((n - k.val : ℕ) : ℝ) * (q - 1)) * f (k.val + 1)
      else 0) +
      (k.val : ℝ) * (q - 2) * f k.val +
      (if k.val = 0 then 0 else
        sqrt ((((k.val - 1 : ℕ) : ℝ) + 1) * ((n - (k.val - 1) : ℕ) : ℝ) * (q - 1)) *
          f (k.val - 1)) := by
  let b : ℕ → ℝ := fun m ↦ sqrt (((m : ℝ) + 1) * ((n - m : ℕ) : ℝ) * (q - 1))
  have hsplit : ∀ j : Fin (t + 1), krawtchoukTruncMatrix q n t k j * f j.val =
      (if j = k then (k.val : ℝ) * (q - 2) * f k.val else 0) +
      (if j.val = k.val + 1 then b k.val * f (k.val + 1) else 0) +
      (if k.val = j.val + 1 then b (k.val - 1) * f (k.val - 1) else 0) := fun j ↦ by
    by_cases h0 : k.val = j.val
    · have hjk : j = k := Fin.ext h0.symm
      rw [krawtchoukTruncMatrix_def, ite_eq_left h0, ite_eq_left hjk,
        ite_eq_right (by omega : j.val ≠ k.val + 1),
        ite_eq_right (by omega : k.val ≠ j.val + 1), h0]; ring
    · have hjk : j ≠ k := fun h ↦ h0 (congrArg Fin.val h.symm)
      by_cases h1 : j.val = k.val + 1
      · rw [krawtchoukTruncMatrix_super q n t h1, ite_eq_right hjk, ite_eq_left h1,
          ite_eq_right (by omega : k.val ≠ j.val + 1), h1]; dsimp [b]; ring
      · by_cases h2 : k.val = j.val + 1
        · have hj_eq : j.val = k.val - 1 := by omega
          rw [krawtchoukTruncMatrix_sub q n t h2, ite_eq_right hjk, ite_eq_right h1,
            ite_eq_left h2, hj_eq]; dsimp [b]; ring
        · rw [krawtchoukTruncMatrix_def, ite_eq_right h0, ite_eq_right h1, ite_eq_right h2,
            zero_mul, ite_eq_right hjk, ite_eq_right h1, ite_eq_right h2]; ring
  simp_rw [hsplit, Finset.sum_add_distrib]
  have s1 : (∑ j : Fin (t + 1), if j = k then (k.val : ℝ) * (q - 2) * f k.val else 0) =
      (k.val : ℝ) * (q - 2) * f k.val := by simp
  have s2 : (∑ j : Fin (t + 1), if j.val = k.val + 1 then b k.val * f (k.val + 1) else 0) =
      if k.val < t then b k.val * f (k.val + 1) else 0 := by
    split_ifs with hlt
    · let j₀ : Fin (t + 1) := ⟨k.val + 1, by omega⟩
      rw [Finset.sum_eq_single j₀]
      · exact ite_eq_left rfl
      · intro j _ hj; exact ite_eq_right (fun h ↦ hj (Fin.ext h))
      · intro hj; exact absurd (Finset.mem_univ j₀) hj
    · exact Finset.sum_eq_zero fun j _ ↦ ite_eq_right (by omega)
  have s3 : (∑ j : Fin (t + 1), if k.val = j.val + 1 then
      b (k.val - 1) * f (k.val - 1) else 0) =
      if k.val = 0 then 0 else b (k.val - 1) * f (k.val - 1) := by
    split_ifs with h0
    · exact Finset.sum_eq_zero fun j _ ↦ ite_eq_right (by omega)
    · let j₀ : Fin (t + 1) := ⟨k.val - 1, by omega⟩
      rw [Finset.sum_eq_single j₀]
      · exact ite_eq_left (by dsimp [j₀]; omega)
      · intro j _ hj; exact ite_eq_right (fun h ↦ hj (Fin.ext (by dsimp [j₀]; omega)))
      · intro hj; exact absurd (Finset.mem_univ j₀) hj
  rw [s1, s2, s3]; dsimp [b]; ring

/-- **Weighted linear Krawtchouk identity**: for an eigenvector `(v, lam)` of
`krawtchoukTruncMatrix q n t` (`1 < q`, `t < n`), letting `x₁ := ((q - 1) * n - lam) / q` and
`g x := ∑ k, v k * krawtchoukOrtho q n k.val x`, every `x ≤ n` satisfies
`(x₁ - x) * g x = (v_t * √((t + 1) * (n - t) * (q - 1)) / q) * krawtchoukOrtho q n (t + 1) x`. -/
theorem krawtchoukOrtho_weighted_linear_eq {q : ℝ} (hq : 1 < q) {n t : ℕ} (htn : t < n)
    {v : Fin (t + 1) → ℝ} {lam : ℝ}
    (heig : ∀ k, ∑ j, krawtchoukTruncMatrix q n t k j * v j = lam * v k)
    {x : ℕ} (hx : x ≤ n) :
    (((q - 1) * (n : ℝ) - lam) / q - (x : ℝ)) *
        (∑ k : Fin (t + 1), v k * krawtchoukOrtho q n k.val x) =
      (v ⟨t, Nat.lt_succ_self t⟩ *
        sqrt (((t : ℝ) + 1) * ((n - t : ℕ) : ℝ) * (q - 1)) / q) *
        krawtchoukOrtho q n (t + 1) x := by
  let b : ℕ → ℝ := fun m ↦ sqrt (((m : ℝ) + 1) * ((n - m : ℕ) : ℝ) * (q - 1))
  have hrow : ∀ k : Fin (t + 1),
      ((n : ℝ) * (q - 1) - q * (x : ℝ)) * krawtchoukOrtho q n k.val x =
        (∑ j : Fin (t + 1), krawtchoukTruncMatrix q n t k j * krawtchoukOrtho q n j.val x) +
          (if k.val = t then b t * krawtchoukOrtho q n (t + 1) x else 0) := fun k ↦ by
    have hk_lt_n : k.val < n := lt_of_le_of_lt (Nat.lt_succ_iff.mp k.isLt) htn
    rw [krawtchoukOrtho_three_term hq hk_lt_n hx,
      sum_truncMatrix_mul_eq k (fun m ↦ krawtchoukOrtho q n m x)]
    by_cases hkt : k.val = t
    · have hnot : ¬ k.val < t := by omega
      rw [ite_eq_right hnot, ite_eq_left hkt, zero_add]; dsimp [b]; rw [hkt]; ring
    · have hlt : k.val < t := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp k.isLt) hkt
      rw [ite_eq_left hlt, ite_eq_right hkt, add_zero]
  have hsum :
      ((n : ℝ) * (q - 1) - q * (x : ℝ)) *
          (∑ k : Fin (t + 1), v k * krawtchoukOrtho q n k.val x) =
        lam * (∑ k : Fin (t + 1), v k * krawtchoukOrtho q n k.val x) +
          v ⟨t, Nat.lt_succ_self t⟩ * b t * krawtchoukOrtho q n (t + 1) x := by
    rw [Finset.mul_sum]
    have hlhs :
        ∑ k : Fin (t + 1), ((n : ℝ) * (q - 1) - q * (x : ℝ)) *
            (v k * krawtchoukOrtho q n k.val x) =
          ∑ k : Fin (t + 1), v k *
            (((n : ℝ) * (q - 1) - q * (x : ℝ)) * krawtchoukOrtho q n k.val x) :=
      Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hlhs]
    simp_rw [hrow, mul_add, Finset.sum_add_distrib]
    congr 1
    · calc
        ∑ k : Fin (t + 1), v k * ∑ j : Fin (t + 1),
            krawtchoukTruncMatrix q n t k j * krawtchoukOrtho q n j.val x
            = ∑ j : Fin (t + 1),
                (∑ k : Fin (t + 1), krawtchoukTruncMatrix q n t j k * v k) *
                  krawtchoukOrtho q n j.val x := by
                simp_rw [Finset.mul_sum]
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun j _ ↦ ?_
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun k _ ↦ ?_
                rw [krawtchoukTruncMatrix_symm]; ring
        _ = ∑ j : Fin (t + 1), (lam * v j) * krawtchoukOrtho q n j.val x :=
              Finset.sum_congr rfl fun j _ ↦ by rw [heig j]
        _ = lam * ∑ j : Fin (t + 1), v j * krawtchoukOrtho q n j.val x := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    · rw [Finset.sum_eq_single ⟨t, Nat.lt_succ_self t⟩]
      · simp [mul_assoc]
      · intro k _ hk
        have hkt : k.val ≠ t := fun h ↦ hk (Fin.ext h)
        rw [ite_eq_right hkt, mul_zero]
      · intro hk; exact absurd (Finset.mem_univ _) hk
  have hq_pos : (0 : ℝ) < q := by linarith
  have hsub :
      (((q - 1) * (n : ℝ) - lam) - q * (x : ℝ)) *
          (∑ k : Fin (t + 1), v k * krawtchoukOrtho q n k.val x) =
        v ⟨t, Nat.lt_succ_self t⟩ * b t * krawtchoukOrtho q n (t + 1) x := by linarith
  have hdiv := congrArg (· / q) hsub
  have hlhs_eq :
      (((q - 1) * (n : ℝ) - lam) - q * (x : ℝ)) *
          (∑ k : Fin (t + 1), v k * krawtchoukOrtho q n k.val x) / q =
        (((q - 1) * (n : ℝ) - lam) / q - (x : ℝ)) *
          (∑ k : Fin (t + 1), v k * krawtchoukOrtho q n k.val x) := by
    field_simp [hq_pos.ne']
  have hrhs_eq :
      v ⟨t, Nat.lt_succ_self t⟩ * b t * krawtchoukOrtho q n (t + 1) x / q =
        (v ⟨t, Nat.lt_succ_self t⟩ * b t / q) * krawtchoukOrtho q n (t + 1) x := by ring
  rw [← hlhs_eq, ← hrhs_eq]
  exact hdiv

end OrthoRecurrence

/-! ### 3. Flat-Window Rayleigh Quotient Bound -/

section FlatWindowRayleigh

/-- **Flat-window Rayleigh lower bound**: testing the indicator vector supported on
`{t + 1 - r, …, t}` (`1 ≤ r ≤ t`) bounds the maximum Rayleigh quotient `lam` of
`krawtchoukTruncMatrix q n t` from below. -/
theorem rayleigh_flat_window_lower_bound {q : ℝ} (hq : 2 ≤ q) {n t r : ℕ}
    (hr1 : 1 ≤ r) (hr_le : r ≤ t)
    {lam : ℝ} (hlam : ∀ u : Fin (t + 1) → ℝ, (∀ k, 0 ≤ u k) → ∑ k, u k ^ 2 = 1 →
      ∑ i, ∑ j, krawtchoukTruncMatrix q n t i j * u i * u j ≤ lam) :
    ((t : ℝ) - r) * (q - 2) +
        2 * (((r : ℝ) - 1) / r) *
          sqrt (((t : ℝ) - r) * ((n - t : ℕ) : ℝ) * (q - 1)) ≤ lam := by
  let M := krawtchoukTruncMatrix q n t
  let u : Fin (t + 1) → ℝ := fun k ↦ if t + 1 - r ≤ k.val then 1 / sqrt r else 0
  have hr_pos : (0 : ℝ) < r := by exact_mod_cast hr1
  have hu_nn : ∀ k, 0 ≤ u k := fun k ↦ by dsimp [u]; split_ifs <;> positivity
  have hIco_card : ((Finset.univ : Finset (Fin (t + 1))).filter
      (fun k ↦ t + 1 - r ≤ k.val)).card = r := by
    have hbij : ((Finset.univ : Finset (Fin (t + 1))).filter
        (fun k ↦ t + 1 - r ≤ k.val)).card = (Finset.Ico (t + 1 - r) (t + 1)).card := by
      refine Finset.card_bij (fun k _ ↦ k.val)
        (fun k hk ↦ Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hk).2, k.isLt⟩)
        (fun _ _ _ _ h ↦ Fin.ext h)
        (fun m hm ↦ ⟨⟨m, (Finset.mem_Ico.mp hm).2⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_Ico.mp hm).1⟩, rfl⟩)
    rw [hbij, Nat.card_Ico]; omega
  have hu_norm : ∑ k, u k ^ 2 = 1 := by
    have hsq : ∀ k : Fin (t + 1), u k ^ 2 =
        if t + 1 - r ≤ k.val then (1 : ℝ) / r else 0 := fun k ↦ by
      dsimp [u]; split_ifs
      · rw [div_pow, one_pow, sq_sqrt hr_pos.le]
      · simp
    simp_rw [hsq, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hIco_card]
    field_simp [hr_pos.ne']
  have hQu_le : ∑ i, ∑ j, M i j * u i * u j ≤ lam := hlam u hu_nn hu_norm
  have hdiag_ge : ((t : ℝ) - r) * (q - 2) ≤ ∑ k : Fin (t + 1), M k k * u k ^ 2 := by
    have hterm : ∀ k : Fin (t + 1), M k k * u k ^ 2 =
        if t + 1 - r ≤ k.val then (k.val : ℝ) * (q - 2) / r else 0 := fun k ↦ by
      dsimp [M, u]
      rw [krawtchoukTruncMatrix_diag]
      split_ifs
      · rw [div_pow, one_pow, sq_sqrt hr_pos.le]; ring
      · simp
    simp_rw [hterm, ← Finset.sum_filter]
    have hsub : ∀ k ∈ (Finset.univ : Finset (Fin (t + 1))).filter
        (fun k ↦ t + 1 - r ≤ k.val),
        ((t : ℝ) - r) * (q - 2) / r ≤ (k.val : ℝ) * (q - 2) / r := fun k hk ↦ by
      have hk_ge : t + 1 - r ≤ k.val := (Finset.mem_filter.mp hk).2
      have hk_real : (t : ℝ) - r ≤ k.val := by
        have hcast : ((t + 1 - r : ℕ) : ℝ) ≤ k.val := by exact_mod_cast hk_ge
        rw [Nat.cast_sub (by omega)] at hcast
        push_cast at hcast; linarith
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hk_real (by linarith)) hr_pos.le
    calc
      ((t : ℝ) - r) * (q - 2) =
          ∑ _k ∈ (Finset.univ : Finset (Fin (t + 1))).filter (fun k ↦ t + 1 - r ≤ k.val),
            ((t : ℝ) - r) * (q - 2) / r := by
          rw [Finset.sum_const, nsmul_eq_mul, hIco_card]; field_simp [hr_pos.ne']
      _ ≤ ∑ k ∈ (Finset.univ : Finset (Fin (t + 1))).filter (fun k ↦ t + 1 - r ≤ k.val),
            (k.val : ℝ) * (q - 2) / r := Finset.sum_le_sum hsub
  have hoff_ge :
      2 * (((r : ℝ) - 1) / r) * sqrt (((t : ℝ) - r) * ((n - t : ℕ) : ℝ) * (q - 1)) ≤
        ∑ k : Fin t, 2 * M k.castSucc k.succ * u k.castSucc * u k.succ := by
    let F : Finset (Fin t) := Finset.univ.filter fun k ↦ t + 1 - r ≤ k.val
    have hF_card : F.card = r - 1 := by
      have hbij : F.card = (Finset.Ico (t + 1 - r) t).card := by
        refine Finset.card_bij (fun k _ ↦ k.val)
          (fun k hk ↦ Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hk).2, k.isLt⟩)
          (fun _ _ _ _ h ↦ Fin.ext h)
          (fun m hm ↦ ⟨⟨m, (Finset.mem_Ico.mp hm).2⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_Ico.mp hm).1⟩, rfl⟩)
      rw [hbij, Nat.card_Ico]; omega
    have hterm : ∀ k : Fin t, 2 * M k.castSucc k.succ * u k.castSucc * u k.succ =
        if t + 1 - r ≤ k.val then
          2 * sqrt (((k.val : ℝ) + 1) * ((n - k.val : ℕ) : ℝ) * (q - 1)) / r
        else 0 := fun k ↦ by
      have hij : (k.succ : Fin (t + 1)).val = (k.castSucc : Fin (t + 1)).val + 1 := by simp
      have hsuper := krawtchoukTruncMatrix_super q n t hij
      simp only [Fin.val_castSucc] at hsuper
      dsimp [M, u]
      rw [hsuper]
      by_cases hk : t + 1 - r ≤ k.val
      · have hk1 : t + 1 - r ≤ k.val + 1 := by omega
        have hsqrt_sq : (1 / sqrt r) * (1 / sqrt r) = 1 / (r : ℝ) := by
          rw [one_div_mul_one_div, mul_self_sqrt hr_pos.le]
        simp only [hk, hk1, ↓reduceIte]
        calc
          2 * sqrt (((k.val : ℝ) + 1) * ((n - k.val : ℕ) : ℝ) * (q - 1)) *
              (1 / sqrt r) * (1 / sqrt r)
              = 2 * sqrt (((k.val : ℝ) + 1) * ((n - k.val : ℕ) : ℝ) * (q - 1)) *
                  ((1 / sqrt r) * (1 / sqrt r)) := by ring
          _ = 2 * sqrt (((k.val : ℝ) + 1) * ((n - k.val : ℕ) : ℝ) * (q - 1)) / r := by
                rw [hsqrt_sq]; ring
      · simp [hk]
    simp_rw [hterm, ← Finset.sum_filter]
    have hsub : ∀ k ∈ F,
        2 * sqrt (((t : ℝ) - r) * ((n - t : ℕ) : ℝ) * (q - 1)) / r ≤
          2 * sqrt (((k.val : ℝ) + 1) * ((n - k.val : ℕ) : ℝ) * (q - 1)) / r := fun k hk ↦ by
      have hk_ge : t + 1 - r ≤ k.val := (Finset.mem_filter.mp hk).2
      have hk1_ge : (t : ℝ) - r ≤ (k.val : ℝ) + 1 := by
        have hcast : ((t + 1 - r : ℕ) : ℝ) ≤ k.val := by exact_mod_cast hk_ge
        rw [Nat.cast_sub (by omega)] at hcast
        push_cast at hcast; linarith
      have hnk : ((n - t : ℕ) : ℝ) ≤ ((n - k.val : ℕ) : ℝ) := by
        exact_mod_cast Nat.sub_le_sub_left k.isLt.le n
      have htr_nn : 0 ≤ (t : ℝ) - r := sub_nonneg.mpr (by exact_mod_cast hr_le)
      have hprod : ((t : ℝ) - r) * ((n - t : ℕ) : ℝ) * (q - 1) ≤
          ((k.val : ℝ) + 1) * ((n - k.val : ℕ) : ℝ) * (q - 1) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul hk1_ge hnk (Nat.cast_nonneg _) (by linarith)) (by linarith)
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (sqrt_le_sqrt hprod) zero_le_two)
        hr_pos.le
    calc
      2 * (((r : ℝ) - 1) / r) * sqrt (((t : ℝ) - r) * ((n - t : ℕ) : ℝ) * (q - 1))
          = ∑ _k ∈ F, 2 * sqrt (((t : ℝ) - r) * ((n - t : ℕ) : ℝ) * (q - 1)) / r := by
              rw [Finset.sum_const, nsmul_eq_mul, hF_card, Nat.cast_sub hr1, Nat.cast_one]; ring
      _ ≤ ∑ k ∈ F, 2 * sqrt (((k.val : ℝ) + 1) * ((n - k.val : ℕ) : ℝ) * (q - 1)) / r :=
            Finset.sum_le_sum hsub
  have hQ_ge :
      (∑ k : Fin (t + 1), M k k * u k ^ 2) +
        (∑ k : Fin t, 2 * M k.castSucc k.succ * u k.castSucc * u k.succ) ≤
        ∑ i, ∑ j, M i j * u i * u j := by
    have hdiag_part : ∑ i : Fin (t + 1), M i i * u i ^ 2 =
        ∑ i : Fin (t + 1), ∑ j : Fin (t + 1), if i = j then M i j * u i * u j else 0 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_ite_eq]; simp [sq, mul_assoc]
    have hsuper_part : ∑ k : Fin t, M k.castSucc k.succ * u k.castSucc * u k.succ =
        ∑ i : Fin (t + 1), ∑ j : Fin (t + 1),
          if j.val = i.val + 1 then M i j * u i * u j else 0 := by
      symm
      rw [Fin.sum_univ_castSucc]
      have hlast : (∑ j : Fin (t + 1),
          if j.val = (Fin.last t).val + 1 then M (Fin.last t) j * u (Fin.last t) * u j else 0) =
          0 := Finset.sum_eq_zero fun j _ ↦ ite_eq_right (by simp; omega)
      rw [hlast, add_zero]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.sum_eq_single k.succ]
      · simp
      · intro j _ hj; exact ite_eq_right (fun h ↦ hj (Fin.ext (by simpa using h)))
      · intro hk; exact absurd (Finset.mem_univ _) hk
    have hsub_part : ∑ k : Fin t, M k.castSucc k.succ * u k.castSucc * u k.succ =
        ∑ i : Fin (t + 1), ∑ j : Fin (t + 1),
          if i.val = j.val + 1 then M i j * u i * u j else 0 := by
      rw [hsuper_part, Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases h : i.val = j.val + 1
      · rw [ite_eq_left h, ite_eq_left h]; dsimp [M]
        rw [krawtchoukTruncMatrix_symm q n t i j]; ring
      · rw [ite_eq_right h, ite_eq_right h]
    have hadd_two : ∑ k : Fin t, 2 * M k.castSucc k.succ * u k.castSucc * u k.succ =
        (∑ k : Fin t, M k.castSucc k.succ * u k.castSucc * u k.succ) +
          (∑ k : Fin t, M k.castSucc k.succ * u k.castSucc * u k.succ) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hadd_two, hdiag_part]
    nth_rw 1 [hsuper_part]
    rw [hsub_part, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hnn : 0 ≤ M i j * u i * u j :=
      mul_nonneg (mul_nonneg (krawtchoukTruncMatrix_nonneg hq n t i j) (hu_nn i)) (hu_nn j)
    by_cases hij : i = j
    · subst hij
      have hne : i.val ≠ i.val + 1 := by omega
      rw [ite_eq_left rfl, ite_eq_right hne]; linarith
    · by_cases h1 : j.val = i.val + 1
      · have hne : i.val ≠ j.val + 1 := by omega
        rw [ite_eq_right hij, ite_eq_left h1, ite_eq_right hne]; linarith
      · by_cases h2 : i.val = j.val + 1
        · rw [ite_eq_right hij, ite_eq_right h1, ite_eq_left h2]; linarith
        · rw [ite_eq_right hij, ite_eq_right h1, ite_eq_right h2]; linarith
  linarith

private lemma two_mul_sqrt_sub_one_div_le {q : ℝ} (hq : 1 ≤ q) :
    2 * sqrt (q - 1) / q ≤ 1 := by
  have hq0 : 0 < q := by linarith
  rw [div_le_one hq0]
  have hsq : (2 * sqrt (q - 1)) ^ 2 ≤ q ^ 2 := by
    rw [mul_pow, sq_sqrt (by linarith)]
    linarith [sq_nonneg (q - 2)]
  exact le_of_pow_le_pow_left₀ (by decide) hq0.le hsq

/-- **Uniform $O(n^{-1/2})$ cutoff bound**: for every `q ≥ 2`, `1 ≤ n`, and `t < n`, the root
cutoff `x₁ = ((q - 1) * n - lam) / q` satisfies `x₁ / n ≤ lp1Arg q (t / n) + 5 / √n`. -/
theorem x1_div_le_lp1Arg_add_five_div_sqrt {q : ℝ} (hq : 2 ≤ q) {n t : ℕ} (hn : 1 ≤ n)
    (htn : t < n) {lam : ℝ} (hlam_nn : 0 ≤ lam)
    (hlam : ∀ u : Fin (t + 1) → ℝ, (∀ k, 0 ≤ u k) → ∑ k, u k ^ 2 = 1 →
      ∑ i, ∑ j, krawtchoukTruncMatrix q n t i j * u i * u j ≤ lam) :
    (((q - 1) * (n : ℝ) - lam) / q) / (n : ℝ) ≤ lp1Arg q ((t : ℝ) / n) + 5 / sqrt n := by
  have hq0 : 0 < q := by linarith
  have hq1 : 0 < q - 1 := by linarith
  have hq2 : 0 ≤ q - 2 := by linarith
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hsqrt_n_pos : 0 < sqrt n := sqrt_pos.mpr hn0
  have hsqrt_n_le : sqrt n ≤ n := by
    have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hsq : (sqrt n) ^ 2 ≤ (n : ℝ) ^ 2 := by rw [sq_sqrt hn0.le]; nlinarith
    exact le_of_pow_le_pow_left₀ (by decide) hn0.le hsq
  have hcoef1 : (q - 2) / q ≤ 1 := (div_le_one hq0).mpr (by linarith)
  have hcoef2 : 2 * sqrt (q - 1) / q ≤ 1 := two_mul_sqrt_sub_one_div_le (by linarith)
  have hlp1_expand : lp1Arg q ((t : ℝ) / n) =
      ((q - 1) * (n : ℝ) - (q - 2) * (t : ℝ) -
        2 * sqrt (((t : ℝ) * ((n - t : ℕ) : ℝ) * (q - 1)))) / (q * n) := by
    rw [lp1Arg_def]
    have hsub : 1 - (t : ℝ) / n = ((n - t : ℕ) : ℝ) / n := by
      rw [Nat.cast_sub htn.le]; field_simp [hn0.ne']
    rw [hsub, show (q - 1) * ((t : ℝ) / n) * (((n - t : ℕ) : ℝ) / n) =
        ((t : ℝ) * ((n - t : ℕ) : ℝ) * (q - 1)) / ((n : ℝ) ^ 2) by ring,
      sqrt_div (by positivity), sqrt_sq hn0.le]
    field_simp [hq0.ne', hn0.ne']
  rw [hlp1_expand]
  rcases lt_or_ge t 4 with ht4 | ht4
  · have hx1_ub : (((q - 1) * (n : ℝ) - lam) / q) / (n : ℝ) ≤ (q - 1) / q := by
      rw [div_div]
      have hnum : (q - 1) * (n : ℝ) - lam ≤ (q - 1) * (n : ℝ) := by linarith
      refine (div_le_div_of_nonneg_right hnum (mul_pos hq0 hn0).le).trans_eq ?_
      field_simp [hq0.ne', hn0.ne']
    have hdiff : (q - 1) / q -
        ((q - 1) * (n : ℝ) - (q - 2) * (t : ℝ) -
          2 * sqrt ((t : ℝ) * ((n - t : ℕ) : ℝ) * (q - 1))) / (q * n) =
        ((q - 2) / q) * ((t : ℝ) / n) +
          (2 * sqrt (q - 1) / q) * (sqrt ((t : ℝ) * ((n - t : ℕ) : ℝ)) / n) := by
      rw [sqrt_mul (by positivity)]
      field_simp [hq0.ne', hn0.ne']; ring
    have ht_le3 : (t : ℝ) ≤ 3 := by exact_mod_cast (by omega : t ≤ 3)
    have h1 : (t : ℝ) / n ≤ 3 / sqrt n :=
      (div_le_div_of_nonneg_right ht_le3 hn0.le).trans
        (div_le_div_of_nonneg_left (by norm_num) hsqrt_n_pos hsqrt_n_le)
    have h2 : sqrt ((t : ℝ) * ((n - t : ℕ) : ℝ)) / n ≤ 2 / sqrt n := by
      have hnt_le : ((n - t : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n t
      have hsq : (t : ℝ) * ((n - t : ℕ) : ℝ) ≤ 4 * n := by nlinarith
      have hrt : sqrt ((t : ℝ) * ((n - t : ℕ) : ℝ)) ≤ 2 * sqrt n := by
        calc
          sqrt ((t : ℝ) * ((n - t : ℕ) : ℝ)) ≤ sqrt (4 * n) := sqrt_le_sqrt hsq
          _ = 2 * sqrt n := by
            rw [sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, sqrt_sq (by norm_num)]
      calc
        sqrt ((t : ℝ) * ((n - t : ℕ) : ℝ)) / n ≤ (2 * sqrt n) / n :=
          div_le_div_of_nonneg_right hrt hn0.le
        _ = (2 * sqrt n) / (sqrt n * sqrt n) := by rw [mul_self_sqrt hn0.le]
        _ = 2 / sqrt n := by field_simp [hsqrt_n_pos.ne']
    have hcomb : ((q - 2) / q) * ((t : ℝ) / n) +
        (2 * sqrt (q - 1) / q) * (sqrt ((t : ℝ) * ((n - t : ℕ) : ℝ)) / n) ≤ 5 / sqrt n := by
      calc
        ((q - 2) / q) * ((t : ℝ) / n) +
            (2 * sqrt (q - 1) / q) * (sqrt ((t : ℝ) * ((n - t : ℕ) : ℝ)) / n)
            ≤ 1 * (3 / sqrt n) + 1 * (2 / sqrt n) :=
              add_le_add (mul_le_mul hcoef1 h1 (by positivity) zero_le_one)
                (mul_le_mul hcoef2 h2 (by positivity) zero_le_one)
        _ = 5 / sqrt n := by ring
    linarith
  · set r : ℕ := Nat.sqrt t
    have hr2 : 2 ≤ r := Nat.le_sqrt.mpr (by omega)
    have hr_sq : r * r ≤ t := Nat.sqrt_le t
    have ht_lt_sq : t < (r + 1) * (r + 1) := Nat.lt_succ_sqrt t
    have hr_le_t : r ≤ t := by nlinarith
    have hr_pos : (0 : ℝ) < r := by positivity
    have htr_pos : 0 < (t : ℝ) - r := by
      have hlt : (r : ℝ) < t := by exact_mod_cast (by nlinarith : r < t)
      linarith
    have hray := rayleigh_flat_window_lower_bound hq (by omega) hr_le_t hlam
    have hsqrt_gap :
        sqrt (t : ℝ) - (((r : ℝ) - 1) / r) * sqrt ((t : ℝ) - r) ≤ 3 := by
      have h1 : sqrt (t : ℝ) - sqrt ((t : ℝ) - r) ≤ 1 := by
        have hpos_sum : 0 < sqrt (t : ℝ) + sqrt ((t : ℝ) - r) :=
          add_pos (sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < t))) (sqrt_pos.mpr htr_pos)
        have hid : (sqrt (t : ℝ) - sqrt ((t : ℝ) - r)) * (sqrt (t : ℝ) + sqrt ((t : ℝ) - r)) =
            r := by
          calc
            (sqrt (t : ℝ) - sqrt ((t : ℝ) - r)) * (sqrt (t : ℝ) + sqrt ((t : ℝ) - r))
                = sqrt (t : ℝ) ^ 2 - sqrt ((t : ℝ) - r) ^ 2 := by ring
            _ = (t : ℝ) - ((t : ℝ) - r) := by rw [sq_sqrt (Nat.cast_nonneg t), sq_sqrt htr_pos.le]
            _ = r := by ring
        have hr_le_sum : (r : ℝ) ≤ sqrt (t : ℝ) + sqrt ((t : ℝ) - r) := by
          have hr_le_sqrt : (r : ℝ) ≤ sqrt (t : ℝ) := by
            rw [le_sqrt (by positivity) (Nat.cast_nonneg t)]
            exact_mod_cast (by simpa [sq] using hr_sq : r ^ 2 ≤ t)
          linarith [sqrt_nonneg ((t : ℝ) - r)]
        calc
          sqrt (t : ℝ) - sqrt ((t : ℝ) - r)
              = (r : ℝ) / (sqrt (t : ℝ) + sqrt ((t : ℝ) - r)) := eq_div_of_mul_eq hpos_sum.ne' hid
          _ ≤ 1 := (div_le_one hpos_sum).mpr hr_le_sum
      have h2 : sqrt ((t : ℝ) - r) / r ≤ 2 := by
        rw [div_le_iff₀ hr_pos]
        have hlt_r1 : sqrt (t : ℝ) < (r : ℝ) + 1 := by
          rw [sqrt_lt' (by positivity)]
          exact_mod_cast (by nlinarith : t < (r + 1) ^ 2)
        have hle_tr : sqrt ((t : ℝ) - r) ≤ sqrt (t : ℝ) := sqrt_le_sqrt (by linarith)
        have hr1_le : (r : ℝ) + 1 ≤ 2 * r := by exact_mod_cast (by omega : r + 1 ≤ 2 * r)
        linarith
      calc
        sqrt (t : ℝ) - (((r : ℝ) - 1) / r) * sqrt ((t : ℝ) - r)
            = (sqrt (t : ℝ) - sqrt ((t : ℝ) - r)) + sqrt ((t : ℝ) - r) / r := by
              field_simp [hr_pos.ne']; ring
        _ ≤ 1 + 2 := add_le_add h1 h2
        _ = 3 := by norm_num
    have hr_le_sqrtn : (r : ℝ) ≤ sqrt n := by
      rw [le_sqrt (by positivity) hn0.le]
      exact_mod_cast (by simpa [sq] using hr_sq.trans htn.le : r ^ 2 ≤ n)
    have hnt_le_sqrtn : sqrt ((n - t : ℕ) : ℝ) ≤ sqrt n :=
      sqrt_le_sqrt (by exact_mod_cast Nat.sub_le n t)
    have hnum_diff :
        ((q - 1) * (n : ℝ) - lam) -
            ((q - 1) * (n : ℝ) - (q - 2) * (t : ℝ) -
              2 * sqrt ((t : ℝ) * ((n - t : ℕ) : ℝ) * (q - 1))) ≤
          (q - 2) * sqrt n + 6 * sqrt (q - 1) * sqrt n := by
      have hfac1 : sqrt ((t : ℝ) * ((n - t : ℕ) : ℝ) * (q - 1)) =
          sqrt (q - 1) * sqrt ((n - t : ℕ) : ℝ) * sqrt (t : ℝ) := by
        rw [sqrt_mul (by positivity), sqrt_mul (by positivity)]; ring
      have hfac2 : sqrt (((t : ℝ) - r) * ((n - t : ℕ) : ℝ) * (q - 1)) =
          sqrt (q - 1) * sqrt ((n - t : ℕ) : ℝ) * sqrt ((t : ℝ) - r) := by
        rw [sqrt_mul (by positivity), sqrt_mul (by positivity)]; ring
      have h1 : (q - 2) * (t : ℝ) - ((t : ℝ) - r) * (q - 2) ≤ (q - 2) * sqrt n := by
        have heq : (q - 2) * (t : ℝ) - ((t : ℝ) - r) * (q - 2) = (q - 2) * (r : ℝ) := by ring
        rw [heq]; exact mul_le_mul_of_nonneg_left hr_le_sqrtn hq2
      have h2 : 2 * sqrt ((t : ℝ) * ((n - t : ℕ) : ℝ) * (q - 1)) -
          2 * (((r : ℝ) - 1) / r) * sqrt (((t : ℝ) - r) * ((n - t : ℕ) : ℝ) * (q - 1)) ≤
          6 * sqrt (q - 1) * sqrt n := by
        rw [hfac1, hfac2]
        have hfactor :
            2 * (sqrt (q - 1) * sqrt ((n - t : ℕ) : ℝ) * sqrt (t : ℝ)) -
              2 * (((r : ℝ) - 1) / r) *
                (sqrt (q - 1) * sqrt ((n - t : ℕ) : ℝ) * sqrt ((t : ℝ) - r)) =
              2 * sqrt (q - 1) * sqrt ((n - t : ℕ) : ℝ) *
                (sqrt (t : ℝ) - (((r : ℝ) - 1) / r) * sqrt ((t : ℝ) - r)) := by ring
        rw [hfactor]
        calc
          2 * sqrt (q - 1) * sqrt ((n - t : ℕ) : ℝ) *
              (sqrt (t : ℝ) - (((r : ℝ) - 1) / r) * sqrt ((t : ℝ) - r))
              ≤ 2 * sqrt (q - 1) * sqrt n * 3 := by
                refine mul_le_mul (mul_le_mul_of_nonneg_left hnt_le_sqrtn (by positivity))
                  hsqrt_gap ?_ (by positivity)
                have hle' : (((r : ℝ) - 1) / r) * sqrt ((t : ℝ) - r) ≤ sqrt (t : ℝ) := by
                  have hdiv1 : ((r : ℝ) - 1) / r ≤ 1 := (div_le_one hr_pos).mpr (by linarith)
                  exact (mul_le_of_le_one_left (sqrt_nonneg _) hdiv1).trans
                    (sqrt_le_sqrt (by linarith))
                linarith
          _ = 6 * sqrt (q - 1) * sqrt n := by ring
      linarith
    have hdiv := div_le_div_of_nonneg_right hnum_diff (mul_pos hq0 hn0).le
    have h5 : ((q - 2) * sqrt n + 6 * sqrt (q - 1) * sqrt n) / (q * n) ≤ 5 / sqrt n := by
      have hnsq : (n : ℝ) = sqrt n * sqrt n := (mul_self_sqrt hn0.le).symm
      have heq1 : ((q - 2) * sqrt n + 6 * sqrt (q - 1) * sqrt n) / (q * n) =
          (((q - 2) / q) + 3 * (2 * sqrt (q - 1) / q)) / sqrt n := by
        calc
          ((q - 2) * sqrt n + 6 * sqrt (q - 1) * sqrt n) / (q * n)
              = ((q - 2) * sqrt n + 6 * sqrt (q - 1) * sqrt n) / (q * (sqrt n * sqrt n)) := by
                  rw [← hnsq]
          _ = (((q - 2) / q) + 3 * (2 * sqrt (q - 1) / q)) / sqrt n := by
                field_simp [hq0.ne', hsqrt_n_pos.ne']; ring
      rw [heq1]
      exact div_le_div_of_nonneg_right (by linarith) hsqrt_n_pos.le
    have hlhs_div : (((q - 1) * (n : ℝ) - lam) / q) / (n : ℝ) =
        ((q - 1) * (n : ℝ) - lam) / (q * n) := by ring
    rw [hlhs_div]
    linarith [sub_div ((q - 1) * (n : ℝ) - lam)
      ((q - 1) * (n : ℝ) - (q - 2) * (t : ℝ) -
        2 * sqrt ((t : ℝ) * ((n - t : ℕ) : ℝ) * (q - 1))) (q * n)]

end FlatWindowRayleigh

end Real
