module

public import PaperLib.Analysis.Matrix.CentroHermitianTransform
public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import Mathlib.Analysis.Complex.Order
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Unitary Matrix Pencil Shift-Invariance Similarity Theory

This module formalizes the Unitary Matrix Pencil (UMP) shift-invariance similarity theorem
(Huarng–Yeh 1991) for stacked Vandermonde-block subspaces, together with rank preservation of the
centro-Hermitian real transform and simultaneous diagonalization of commuting UMP pencil matrices.

## Main declarations

- `Matrix.selLeftBlock` and `Matrix.selRightBlock`: block selection matrices
  `J_left = [I_{(M - 1) B} : 0]` and `J_right = [0 : I_{(M - 1) B}]`, with exchange identity
  `Matrix.antiId_mul_selLeftBlock_mul_antiId`.
- `Matrix.umpPencilMatrix`: real UMP pencil matrix
  `Ψ = (Re(Q_{(M - 1) B}ᴴ J_left Q_{M B}) U_s)† (Im(Q_{(M - 1) B}ᴴ J_left Q_{M B}) U_s)`.
- `Matrix.vandermondeBlock`: stacked `(M * B) × P` Vandermonde-block matrix with `(m, b)` row
  `E_inner b p * exp(I * m * α p)` and shift-invariance law
  `Matrix.selRightBlock_mul_vandermondeBlock`.
- `Matrix.exists_unitary_midpoint_phase` and
  `Matrix.conjTranspose_umpTransform_mul_vandermondeBlock_isReal`: realification of
  conjugate-symmetric Vandermonde blocks by `Q_{M B}ᴴ`.
- `Matrix.umpPencilMatrix_eq_similarity_of_basis` and `Matrix.umpPencilMatrix_eq_similarity`:
  general UMP shift-invariance similarity theorem proving `umpPencilMatrix M B U_s` is similar
  to `diag(-tan(α p / 2))`.
- `Matrix.rank_realMPMatrix_eq_of_factorization`: exact rank preservation
  `(realMPMatrix G).rank = P` for full-rank factorizations `G = E * Y * F` with
  conjugate-symmetric factors `E` and `F`.
- `Matrix.isDiag_conj_of_similarity_of_injective`: simultaneous diagonalization of commuting
  UMP pencil matrices sharing an invertible similarity basis under simple eigenvalues.
- `Matrix.umpPencilMatrix_fin_two_witness`: concrete non-degenerate `2 × 1` UMP similarity witness.

## References

* Weidong Li, Haifan Yin, Ziao Qin, Yandi Cao, Merouane Debbah, *A Multi-Dimensional Matrix
  Pencil-Based Channel Prediction Method for Massive MIMO with Mobility*, arXiv:2208.01935
  (2022) (source licensed under CC BY 4.0).
-/

public section

namespace Matrix

open scoped ComplexOrder Matrix

private lemma fin_rev_val_eq_add {μ : ℕ} (i : Fin μ) : (i.rev : ℕ) + (i : ℕ) + 1 = μ := by
  have h1 := i.isLt
  have h2 : (i.rev : ℕ) = μ - ((i : ℕ) + 1) := Fin.val_rev i
  omega

private lemma matrix_map_star_mul {m n p : Type*} [Fintype n]
    (A : Matrix m n ℂ) (B : Matrix n p ℂ) :
    (A * B).map star = A.map star * B.map star := by
  ext i j
  simp [Matrix.mul_apply, Matrix.map_apply]

private lemma matrix_conjTranspose_map_star {m n : Type*} (A : Matrix m n ℂ) :
    Aᴴ.map star = Aᵀ := by
  ext i j
  simp [Matrix.conjTranspose_apply, Matrix.map_apply, Matrix.transpose_apply]

/-! ### Block Selection Matrices -/

/-- Left block selector `J_left = [I_{(M - 1) B} : 0]` selecting the first `M - 1` blocks of
size `B`. -/
@[expose] def selLeftBlock (M B : ℕ) : Matrix (Fin ((M - 1) * B)) (Fin (M * B)) ℂ :=
  fun i j ↦ if (i : ℕ) = (j : ℕ) then 1 else 0

/-- Definitional expansion of `Matrix.selLeftBlock`. -/
theorem selLeftBlock_def (M B : ℕ) :
    selLeftBlock M B = fun (i : Fin ((M - 1) * B)) (j : Fin (M * B)) ↦
      if (i : ℕ) = (j : ℕ) then 1 else 0 :=
  rfl

/-- Entrywise formula for `Matrix.selLeftBlock`. -/
@[simp, grind =]
theorem selLeftBlock_apply (M B : ℕ) (i : Fin ((M - 1) * B)) (j : Fin (M * B)) :
    selLeftBlock M B i j = if (i : ℕ) = (j : ℕ) then 1 else 0 :=
  rfl

/-- Right block selector `J_right = [0 : I_{(M - 1) B}]` selecting the last `M - 1` blocks of
size `B`. -/
@[expose] def selRightBlock (M B : ℕ) : Matrix (Fin ((M - 1) * B)) (Fin (M * B)) ℂ :=
  fun i j ↦ if (i : ℕ) + B = (j : ℕ) then 1 else 0

/-- Definitional expansion of `Matrix.selRightBlock`. -/
theorem selRightBlock_def (M B : ℕ) :
    selRightBlock M B = fun (i : Fin ((M - 1) * B)) (j : Fin (M * B)) ↦
      if (i : ℕ) + B = (j : ℕ) then 1 else 0 :=
  rfl

/-- Entrywise formula for `Matrix.selRightBlock`. -/
@[simp, grind =]
theorem selRightBlock_apply (M B : ℕ) (i : Fin ((M - 1) * B)) (j : Fin (M * B)) :
    selRightBlock M B i j = if (i : ℕ) + B = (j : ℕ) then 1 else 0 :=
  rfl

/-- `selLeftBlock` has real entries. -/
theorem selLeftBlock_map_star (M B : ℕ) : (selLeftBlock M B).map star = selLeftBlock M B := by
  ext i j
  simp only [Matrix.map_apply, selLeftBlock_apply]
  split_ifs <;> simp

/-- Reversing rows and columns turns `selLeftBlock` into `selRightBlock` whenever `1 ≤ M`. -/
theorem antiId_mul_selLeftBlock_mul_antiId {M : ℕ} (B : ℕ) (hM : 1 ≤ M) :
    antiId ((M - 1) * B) * selLeftBlock M B * antiId (M * B) = selRightBlock M B := by
  obtain ⟨M', rfl⟩ := Nat.exists_eq_add_of_le' hM
  ext i j
  rw [antiId_mul_mul_antiId_apply, selLeftBlock_apply, selRightBlock_apply]
  have hi := fin_rev_val_eq_add i
  simp only [Nat.add_sub_cancel] at hi
  have hj := fin_rev_val_eq_add j
  have hmul : (M' + 1) * B = M' * B + B := by ring
  by_cases h1 : (i.rev : ℕ) = (j.rev : ℕ)
  · have h2 : (i : ℕ) + B = (j : ℕ) := by omega
    simp [h1, h2, -Fin.val_rev]
  · have h2 : (i : ℕ) + B ≠ (j : ℕ) := by omega
    simp [h1, h2, -Fin.val_rev]

/-- Left-multiplication by `selLeftBlock` restricts to the first `(M - 1) * B` rows. -/
theorem selLeftBlock_mul_apply {M B : ℕ} {n : Type*}
    (A : Matrix (Fin (M * B)) n ℂ) (i : Fin ((M - 1) * B)) (p : n) :
    (selLeftBlock M B * A) i p =
      A ⟨(i : ℕ), lt_of_lt_of_le i.isLt (Nat.mul_le_mul_right B (Nat.sub_le M 1))⟩ p := by
  rw [Matrix.mul_apply]
  let idx : Fin (M * B) :=
    ⟨(i : ℕ), lt_of_lt_of_le i.isLt (Nat.mul_le_mul_right B (Nat.sub_le M 1))⟩
  rw [Finset.sum_eq_single idx]
  · simp [selLeftBlock_apply, idx]
  · intro k _ hk
    have hne : (i : ℕ) ≠ (k : ℕ) := fun h ↦ hk (Fin.ext h.symm)
    simp [selLeftBlock_apply, hne]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Left-multiplication by `selRightBlock` shifts the row index by `B`. -/
theorem selRightBlock_mul_apply {M B : ℕ} (hM : 1 ≤ M) {n : Type*}
    (A : Matrix (Fin (M * B)) n ℂ) (i : Fin ((M - 1) * B)) (p : n) :
    (selRightBlock M B * A) i p =
      A ⟨(i : ℕ) + B, by
        have h1 : (M - 1) * B + B = M * B := by
          obtain ⟨M', rfl⟩ := Nat.exists_eq_add_of_le' hM; simp; ring
        have := i.isLt; omega⟩ p := by
  rw [Matrix.mul_apply]
  have hlt : (i : ℕ) + B < M * B := by
    have h1 : (M - 1) * B + B = M * B := by
      obtain ⟨M', rfl⟩ := Nat.exists_eq_add_of_le' hM; simp; ring
    have := i.isLt; omega
  let idx : Fin (M * B) := ⟨(i : ℕ) + B, hlt⟩
  rw [Finset.sum_eq_single idx]
  · simp [selRightBlock_apply, idx]
  · intro k _ hk
    have hne : (i : ℕ) + B ≠ (k : ℕ) := fun h ↦ hk (Fin.ext h.symm)
    simp [selRightBlock_apply, hne]
  · intro h; exact absurd (Finset.mem_univ _) h

/-! ### UMP Pencil Matrix, Vandermonde Blocks, and Shift-Invariance Similarity -/

/-- Real UMP pencil matrix `Ψ = (Re(Q_{(M - 1) B}ᴴ J_left Q_{M B}) U_s)† (Im(Q_{(M - 1) B}ᴴ
J_left Q_{M B}) U_s)` associated with an `M`-block shift of block size `B`. -/
@[expose] noncomputable def umpPencilMatrix (M B : ℕ) {P : ℕ}
    (U_s : Matrix (Fin (M * B)) (Fin P) ℂ) : Matrix (Fin P) (Fin P) ℂ :=
  (reMatrix ((umpTransform ((M - 1) * B))ᴴ * selLeftBlock M B * umpTransform (M * B)) * U_s).pinv *
    (imMatrix ((umpTransform ((M - 1) * B))ᴴ * selLeftBlock M B * umpTransform (M * B)) * U_s)

/-- Definitional expansion of `Matrix.umpPencilMatrix`. -/
theorem umpPencilMatrix_def (M B : ℕ) {P : ℕ}
    (U_s : Matrix (Fin (M * B)) (Fin P) ℂ) :
    umpPencilMatrix M B U_s =
      (reMatrix ((umpTransform ((M - 1) * B))ᴴ * selLeftBlock M B * umpTransform (M * B)) *
          U_s).pinv *
        (imMatrix ((umpTransform ((M - 1) * B))ᴴ * selLeftBlock M B * umpTransform (M * B)) *
          U_s) :=
  rfl

private lemma pos_right_of_fin_mul {M B : ℕ} (idx : Fin (M * B)) : 0 < B :=
  Nat.pos_of_ne_zero fun h ↦ by have := idx.isLt; simp [h] at this

/-- Stacked Vandermonde-block matrix whose `(m, b)`-th row and `p`-th column equals
`E_inner b p * exp(I * m * α p)` with `idx = m * B + b`. -/
@[expose] noncomputable def vandermondeBlock (M B : ℕ) {P : ℕ}
    (E_inner : Matrix (Fin B) (Fin P) ℂ) (α : Fin P → ℝ) :
    Matrix (Fin (M * B)) (Fin P) ℂ :=
  fun idx p ↦
    E_inner
        ⟨(idx : ℕ) % B,
          Nat.mod_lt (idx : ℕ) (Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt idx.isLt))⟩ p *
      Complex.exp (Complex.I * (((idx : ℕ) / B : ℕ) : ℝ) * α p)

/-- Definitional expansion of `Matrix.vandermondeBlock`. -/
theorem vandermondeBlock_def (M B : ℕ) {P : ℕ}
    (E_inner : Matrix (Fin B) (Fin P) ℂ) (α : Fin P → ℝ) :
    vandermondeBlock M B E_inner α = fun (idx : Fin (M * B)) (p : Fin P) ↦
      E_inner
          ⟨(idx : ℕ) % B,
            Nat.mod_lt (idx : ℕ) (Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt idx.isLt))⟩ p *
        Complex.exp (Complex.I * (((idx : ℕ) / B : ℕ) : ℝ) * α p) :=
  rfl

/-- Entrywise formula for `Matrix.vandermondeBlock`. -/
@[simp, grind =]
theorem vandermondeBlock_apply (M B : ℕ) {P : ℕ}
    (E_inner : Matrix (Fin B) (Fin P) ℂ) (α : Fin P → ℝ)
    (idx : Fin (M * B)) (p : Fin P) :
    vandermondeBlock M B E_inner α idx p =
      E_inner
          ⟨(idx : ℕ) % B,
            Nat.mod_lt (idx : ℕ) (Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt idx.isLt))⟩ p *
        Complex.exp (Complex.I * (((idx : ℕ) / B : ℕ) : ℝ) * α p) :=
  rfl

/-- Shift-invariance of `vandermondeBlock`: selecting the last `M - 1` blocks multiplies the
first `M - 1` blocks on the right by `diag(exp(I * α p))`. -/
theorem selRightBlock_mul_vandermondeBlock {M B P : ℕ} (hM : 1 ≤ M)
    (E_inner : Matrix (Fin B) (Fin P) ℂ) (α : Fin P → ℝ) :
    selRightBlock M B * vandermondeBlock M B E_inner α =
      (selLeftBlock M B * vandermondeBlock M B E_inner α) *
        diagonal (fun p ↦ Complex.exp (Complex.I * α p)) := by
  ext i p
  rw [selRightBlock_mul_apply hM, Matrix.mul_diagonal, selLeftBlock_mul_apply,
    vandermondeBlock_apply, vandermondeBlock_apply]
  have hB : 0 < B := pos_right_of_fin_mul ⟨(i : ℕ), lt_of_lt_of_le i.isLt
    (Nat.mul_le_mul_right B (Nat.sub_le M 1))⟩
  have hmod : ((i : ℕ) + B) % B = (i : ℕ) % B := Nat.add_mod_right (i : ℕ) B
  have hdiv : ((i : ℕ) + B) / B = (i : ℕ) / B + 1 := Nat.add_div_right (i : ℕ) hB
  have hfin :
      (⟨((i : ℕ) + B) % B, Nat.mod_lt _ hB⟩ : Fin B) =
        ⟨(i : ℕ) % B, Nat.mod_lt _ hB⟩ := Fin.ext hmod
  simp only [hfin, hdiv, Nat.cast_add, Nat.cast_one, mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  ring

/-- Existence of unit-modulus midpoint phases `w` with `w p ^ 2 = Δ_inner p * exp(-I * (M - 1) *
α p)` whenever every inner phase factor `Δ_inner p` has unit modulus. -/
theorem exists_unitary_midpoint_phase (M P : ℕ) (α : Fin P → ℝ) (Δ_inner : Fin P → ℂ)
    (hΔ : ∀ p, ‖Δ_inner p‖ = 1) :
    ∃ w : Fin P → ℂ, ∀ p, ‖w p‖ = 1 ∧
      w p ^ 2 = Δ_inner p * Complex.exp (-Complex.I * (((M - 1 : ℕ) : ℝ) * α p)) := by
  let z : Fin P → ℂ := fun p ↦ Δ_inner p * Complex.exp (-Complex.I * (((M - 1 : ℕ) : ℝ) * α p))
  refine ⟨fun p ↦ Complex.exp ((((z p).arg / 2 : ℝ) : ℂ) * Complex.I), fun p ↦ ⟨?_, ?_⟩⟩
  · exact Complex.norm_exp_ofReal_mul_I ((z p).arg / 2)
  · have hz_norm : ‖z p‖ = 1 := by
      have hexp :
          Complex.exp (-Complex.I * (((M - 1 : ℕ) : ℝ) * α p)) =
            Complex.exp (((-(((M - 1 : ℕ) : ℝ) * α p) : ℝ) : ℂ) * Complex.I) := by
        congr 1; push_cast; ring
      rw [show z p = Δ_inner p * Complex.exp (-Complex.I * (((M - 1 : ℕ) : ℝ) * α p)) from rfl,
        norm_mul, hΔ p, hexp, Complex.norm_exp_ofReal_mul_I, mul_one]
    have hpolar := Complex.norm_mul_exp_arg_mul_I (z p)
    rw [hz_norm, Complex.ofReal_one, one_mul] at hpolar
    rw [sq, ← Complex.exp_add]
    have hsum :
        (((z p).arg / 2 : ℝ) : ℂ) * Complex.I + (((z p).arg / 2 : ℝ) : ℂ) * Complex.I =
          ((z p).arg : ℂ) * Complex.I := by
      push_cast; ring
    rw [hsum, hpolar]

/-- Centro-Hermitian conjugation law for `vandermondeBlock`: if `E_inner` is conjugate-symmetric
with phase factors `Δ_inner`, then `Q_{M B}ᴴ * vandermondeBlock M B E_inner α * diagonal w` is
real-valued for any midpoint phases `w`. -/
theorem conjTranspose_umpTransform_mul_vandermondeBlock_isReal {M B P : ℕ}
    (hM : 1 ≤ M) (E_inner : Matrix (Fin B) (Fin P) ℂ) (α : Fin P → ℝ)
    (Δ_inner w : Fin P → ℂ)
    (hE_inner : antiId B * E_inner.map star = E_inner * diagonal Δ_inner)
    (hw : ∀ p, ‖w p‖ = 1 ∧
      w p ^ 2 = Δ_inner p * Complex.exp (-Complex.I * (((M - 1 : ℕ) : ℝ) * α p))) :
    ((umpTransform (M * B))ᴴ * vandermondeBlock M B E_inner α * diagonal w).map star =
      (umpTransform (M * B))ᴴ * vandermondeBlock M B E_inner α * diagonal w := by
  have hrev_E :
      antiId (M * B) * (vandermondeBlock M B E_inner α).map star =
        vandermondeBlock M B E_inner α * diagonal (fun p ↦ w p ^ 2) := by
    ext idx p
    have hB : 0 < B := pos_right_of_fin_mul idx
    rw [antiId_mul_apply, Matrix.map_apply, Matrix.mul_diagonal,
      vandermondeBlock_apply, vandermondeBlock_apply]
    have hidx_rev_sum := fin_rev_val_eq_add idx
    have hdiv_lt : (idx : ℕ) / B < M :=
      Nat.div_lt_of_lt_mul (by simp [mul_comm])
    have hmod_lt : (idx : ℕ) % B < B := Nat.mod_lt _ hB
    have hdecomp : (idx.rev : ℕ) = (M - 1 - (idx : ℕ) / B) * B + (B - 1 - (idx : ℕ) % B) := by
      have hdm : (idx : ℕ) = ((idx : ℕ) / B) * B + (idx : ℕ) % B := by
        have h := (Nat.div_add_mod (idx : ℕ) B).symm
        rwa [mul_comm B] at h
      have hMB : M * B = (M - 1 - (idx : ℕ) / B) * B + ((idx : ℕ) / B) * B + B := by
        have h1 : M - 1 - (idx : ℕ) / B + (idx : ℕ) / B + 1 = M := by omega
        calc
          M * B = (M - 1 - (idx : ℕ) / B + (idx : ℕ) / B + 1) * B := by rw [h1]
          _ = (M - 1 - (idx : ℕ) / B) * B + ((idx : ℕ) / B) * B + B := by ring
      omega
    have hrev_mod : (idx.rev : ℕ) % B = B - 1 - (idx : ℕ) % B := by
      rw [hdecomp, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    have hrev_div : (idx.rev : ℕ) / B = M - 1 - (idx : ℕ) / B := by
      have hmul : (M - 1 - (idx : ℕ) / B) * B + (B - 1 - (idx : ℕ) % B) =
          B * (M - 1 - (idx : ℕ) / B) + (B - 1 - (idx : ℕ) % B) := by ring
      have hrem : B - 1 - (idx : ℕ) % B < B := by omega
      rw [hdecomp, hmul, Nat.mul_add_div hB, Nat.div_eq_of_lt hrem, add_zero]
    let b : Fin B := ⟨(idx : ℕ) % B, hmod_lt⟩
    have hb_rev : (⟨(idx.rev : ℕ) % B, Nat.mod_lt _ hB⟩ : Fin B) = b.rev := by
      apply Fin.ext
      have := fin_rev_val_eq_add b
      dsimp only [b] at this ⊢
      omega
    have hinner := congrFun (congrFun hE_inner b) p
    rw [antiId_mul_apply, Matrix.map_apply, Matrix.mul_diagonal] at hinner
    rw [star_mul', mul_comm, hb_rev, hinner]
    have hstar_exp :
        star (Complex.exp (Complex.I * (((idx.rev : ℕ) / B : ℕ) : ℝ) * α p)) =
          Complex.exp (-Complex.I * (((idx.rev : ℕ) / B : ℕ) : ℝ) * α p) := by
      change (starRingEnd ℂ) (Complex.exp _) = _
      rw [← Complex.exp_conj]
      congr 1
      simp
    rw [hstar_exp, (hw p).2, hrev_div]
    have hsub_cast :
        (((M - 1 - (idx : ℕ) / B : ℕ) : ℝ) : ℂ) =
          (((M - 1 : ℕ) : ℝ) : ℂ) - (((idx : ℕ) / B : ℕ) : ℝ) := by
      have hle : (idx : ℕ) / B ≤ M - 1 := by omega
      rw [Nat.cast_sub hle]
      push_cast
      rfl
    rw [hsub_cast]
    have hexp_eq :
        Complex.exp (-Complex.I *
            ((((M - 1 : ℕ) : ℝ) : ℂ) - (((idx : ℕ) / B : ℕ) : ℝ)) * α p) =
          Complex.exp (Complex.I * (((idx : ℕ) / B : ℕ) : ℝ) * α p) *
            Complex.exp (-Complex.I * (((M - 1 : ℕ) : ℝ) * α p)) := by
      rw [← Complex.exp_add]
      congr 1
      ring
    rw [hexp_eq]
    ring
  have hdiag_w :
      diagonal (fun p ↦ w p ^ 2) * (diagonal w).map star = diagonal w := by
    have hmap : (diagonal w).map star = diagonal (fun p ↦ star (w p)) := by
      ext p q
      simp only [Matrix.map_apply, Matrix.diagonal_apply]
      split_ifs <;> simp
    rw [hmap, Matrix.diagonal_mul_diagonal]
    congr 1
    ext p
    have hnorm : w p * star (w p) = 1 := by
      have h := Complex.mul_conj (w p)
      change w p * star (w p) = (Complex.normSq (w p) : ℂ) at h
      rw [h, Complex.normSq_eq_norm_sq, (hw p).1]
      norm_num
    rw [sq, mul_assoc, hnorm, mul_one]
  rw [matrix_map_star_mul, matrix_map_star_mul, matrix_conjTranspose_map_star]
  rw [← conjTranspose_umpTransform_mul_antiId]
  rw [Matrix.mul_assoc ((umpTransform (M * B))ᴴ), hrev_E]
  simp only [Matrix.mul_assoc]
  rw [hdiag_w]

private lemma pinv_mul_self_of_mulVec_injective {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] {A : Matrix m n ℂ} (hA : Function.Injective A.mulVec) :
    A.pinv * A = 1 := by
  ext i j
  have hmul : A * (A.pinv * A) = A * (1 : Matrix n n ℂ) := by
    rw [← Matrix.mul_assoc, Matrix.mul_pinv_mul_self, Matrix.mul_one]
  have hv : (A.pinv * A) *ᵥ Pi.single j 1 = (1 : Matrix n n ℂ) *ᵥ Pi.single j 1 := by
    apply hA
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hmul]
  simpa [Matrix.mulVec_single] using congrFun hv i

private lemma half_one_add_exp_eq (θ : ℝ) :
    (1 / 2 : ℂ) * (1 + Complex.exp (Complex.I * θ)) =
      Complex.exp (Complex.I * (θ / 2)) * (Real.cos (θ / 2) : ℂ) := by
  have hcos :
      (Real.cos (θ / 2) : ℂ) =
        (Complex.exp (Complex.I * (θ / 2)) + Complex.exp (-(Complex.I * (θ / 2)))) / 2 := by
    rw [Complex.ofReal_cos, Complex.cos]
    simp only [Complex.ofReal_div, Complex.ofReal_ofNat]
    ring_nf
  rw [hcos]
  have h1 : Complex.exp (Complex.I * (θ / 2)) * Complex.exp (Complex.I * (θ / 2)) =
      Complex.exp (Complex.I * θ) := by
    rw [← Complex.exp_add]; congr 1; ring
  have h2 : Complex.exp (Complex.I * (θ / 2)) * Complex.exp (-(Complex.I * (θ / 2))) = 1 := by
    rw [← Complex.exp_add]; simp
  calc
    (1 / 2 : ℂ) * (1 + Complex.exp (Complex.I * θ))
        = (1 / 2 : ℂ) *
            (Complex.exp (Complex.I * (θ / 2)) * Complex.exp (-(Complex.I * (θ / 2))) +
              Complex.exp (Complex.I * (θ / 2)) * Complex.exp (Complex.I * (θ / 2))) := by
          rw [h1, h2]
    _ = Complex.exp (Complex.I * (θ / 2)) *
          ((Complex.exp (Complex.I * (θ / 2)) + Complex.exp (-(Complex.I * (θ / 2)))) / 2) := by
          ring

private lemma neg_I_half_one_sub_exp_eq (θ : ℝ) :
    (-(Complex.I / 2)) * (1 - Complex.exp (Complex.I * θ)) =
      Complex.exp (Complex.I * (θ / 2)) * (-(Real.sin (θ / 2) : ℂ)) := by
  have hsin :
      (Real.sin (θ / 2) : ℂ) =
        (Complex.exp (-(Complex.I * (θ / 2))) - Complex.exp (Complex.I * (θ / 2))) *
          Complex.I / 2 := by
    rw [Complex.ofReal_sin, Complex.sin]
    simp only [Complex.ofReal_div, Complex.ofReal_ofNat]
    ring_nf
  rw [hsin]
  have h1 : Complex.exp (Complex.I * (θ / 2)) * Complex.exp (Complex.I * (θ / 2)) =
      Complex.exp (Complex.I * θ) := by
    rw [← Complex.exp_add]; congr 1; ring
  have h2 : Complex.exp (Complex.I * (θ / 2)) * Complex.exp (-(Complex.I * (θ / 2))) = 1 := by
    rw [← Complex.exp_add]; simp
  calc
    -(Complex.I / 2) * (1 - Complex.exp (Complex.I * θ))
        = -(Complex.I / 2) *
            (Complex.exp (Complex.I * (θ / 2)) * Complex.exp (-(Complex.I * (θ / 2))) -
              Complex.exp (Complex.I * (θ / 2)) * Complex.exp (Complex.I * (θ / 2))) := by
          rw [h1, h2]
    _ = Complex.exp (Complex.I * (θ / 2)) *
          (-((Complex.exp (-(Complex.I * (θ / 2))) - Complex.exp (Complex.I * (θ / 2))) *
            Complex.I / 2)) := by ring

private lemma half_one_add_exp_ne_zero {θ : ℝ} (hcos : Real.cos (θ / 2) ≠ 0) :
    (1 / 2 : ℂ) * (1 + Complex.exp (Complex.I * θ)) ≠ 0 := by
  rw [half_one_add_exp_eq]
  exact mul_ne_zero (Complex.exp_ne_zero _) (Complex.ofReal_ne_zero.mpr hcos)

private lemma neg_I_half_one_sub_exp_eq_mul_neg_tan {θ : ℝ} (hcos : Real.cos (θ / 2) ≠ 0) :
    (-(Complex.I / 2)) * (1 - Complex.exp (Complex.I * θ)) =
      ((1 / 2 : ℂ) * (1 + Complex.exp (Complex.I * θ))) * (-Real.tan (θ / 2) : ℂ) := by
  rw [half_one_add_exp_eq, neg_I_half_one_sub_exp_eq, Real.tan_eq_sin_div_cos]
  have hcosC : (Real.cos (θ / 2) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hcos
  push_cast at hcosC ⊢
  field_simp [hcosC]

private lemma isUnit_diagonal_of_ne_zero {P : ℕ} {d : Fin P → ℂ} (hd : ∀ p, d p ≠ 0) :
    IsUnit (diagonal d) := by
  refine ⟨⟨diagonal d, diagonal (fun p ↦ (d p)⁻¹), ?_, ?_⟩, rfl⟩
  · ext i j
    by_cases hij : i = j
    · subst hij; simp [mul_inv_cancel₀ (hd i)]
    · simp [hij]
  · ext i j
    by_cases hij : i = j
    · subst hij; simp [inv_mul_cancel₀ (hd i)]
    · simp [hij]

private lemma isUnit_mulVec_injective {P : ℕ} {A : Matrix (Fin P) (Fin P) ℂ} (hA : IsUnit A) :
    Function.Injective A.mulVec := by
  obtain ⟨u, rfl⟩ := hA
  intro x y hxy
  have h := congrArg (fun v ↦ (↑u⁻¹ : Matrix (Fin P) (Fin P) ℂ) *ᵥ v) hxy
  simpa [Matrix.mulVec_mulVec] using h

/-- **UMP shift-invariance similarity theorem (basis-free form)**: if `U_s = Q_{M B}ᴴ E_full T`
with `E_full = vandermondeBlock M B E_inner α`, `T` invertible, `(J_left E_full).mulVec` injective,
and `cos(α p / 2) ≠ 0` for all `p`, then `umpPencilMatrix M B U_s` is similar to
`diag(-tan(α p / 2))` via `T`. -/
theorem umpPencilMatrix_eq_similarity_of_basis {M B P : ℕ} (hM : 1 ≤ M)
    (α : Fin P → ℝ) (E_inner : Matrix (Fin B) (Fin P) ℂ)
    (T : Matrix (Fin P) (Fin P) ℂ) (U_s : Matrix (Fin (M * B)) (Fin P) ℂ)
    (hT : IsUnit T)
    (hU : U_s = (umpTransform (M * B))ᴴ * vandermondeBlock M B E_inner α * T)
    (hE_inj : Function.Injective (selLeftBlock M B * vandermondeBlock M B E_inner α).mulVec)
    (hcos : ∀ p, Real.cos (α p / 2) ≠ 0) :
    umpPencilMatrix M B U_s =
      T⁻¹ * diagonal (fun p ↦ (-Real.tan (α p / 2) : ℂ)) * T := by
  let Q₁ := umpTransform ((M - 1) * B)
  let Q₂ := umpTransform (M * B)
  let E_full := vandermondeBlock M B E_inner α
  let E_sub := selLeftBlock M B * E_full
  let K₁ := reMatrix (Q₁ᴴ * selLeftBlock M B * Q₂)
  let K₂ := imMatrix (Q₁ᴴ * selLeftBlock M B * Q₂)
  let c : Fin P → ℂ := fun p ↦ (1 / 2 : ℂ) * (1 + Complex.exp (Complex.I * α p))
  let D : Matrix (Fin P) (Fin P) ℂ := diagonal (fun p ↦ (-Real.tan (α p / 2) : ℂ))
  have hstar_sel :
      (Q₁ᴴ * selLeftBlock M B * Q₂).map star = Q₁ᴴ * selRightBlock M B * Q₂ := by
    rw [map_star_conjTranspose_umpTransform_mul_mul_umpTransform, selLeftBlock_map_star,
      antiId_mul_selLeftBlock_mul_antiId B hM]
  have hK₁_eq :
      K₁ = (1 / 2 : ℂ) • (Q₁ᴴ * (selLeftBlock M B + selRightBlock M B) * Q₂) := by
    change reMatrix (Q₁ᴴ * selLeftBlock M B * Q₂) = _
    rw [reMatrix_eq, hstar_sel, Matrix.mul_add, Matrix.add_mul]
  have hK₂_eq :
      K₂ = (-(Complex.I / 2)) • (Q₁ᴴ * (selLeftBlock M B - selRightBlock M B) * Q₂) := by
    change imMatrix (Q₁ᴴ * selLeftBlock M B * Q₂) = _
    rw [imMatrix_eq, hstar_sel, Matrix.mul_sub, Matrix.sub_mul]
  have hE_shift :
      selRightBlock M B * E_full = E_sub * diagonal (fun p ↦ Complex.exp (Complex.I * α p)) :=
    selRightBlock_mul_vandermondeBlock hM E_inner α
  have hK₁U : K₁ * U_s = Q₁ᴴ * E_sub * diagonal c * T := by
    rw [hK₁_eq, hU, Matrix.smul_mul]
    have hQ₂ : Q₂ * Q₂ᴴ = 1 := umpTransform_mul_conjTranspose_self (M * B)
    have h1 :
        Q₁ᴴ * (selLeftBlock M B + selRightBlock M B) * Q₂ * (Q₂ᴴ * E_full * T) =
          Q₁ᴴ * ((selLeftBlock M B + selRightBlock M B) * E_full) * T := by
      calc
        Q₁ᴴ * (selLeftBlock M B + selRightBlock M B) * Q₂ * (Q₂ᴴ * E_full * T)
            = Q₁ᴴ * (selLeftBlock M B + selRightBlock M B) * (Q₂ * Q₂ᴴ) * E_full * T := by
              simp only [Matrix.mul_assoc]
        _ = Q₁ᴴ * ((selLeftBlock M B + selRightBlock M B) * E_full) * T := by
              rw [hQ₂, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    rw [h1, Matrix.add_mul, hE_shift]
    have h2 :
        (1 / 2 : ℂ) • (E_sub + E_sub * diagonal (fun p ↦ Complex.exp (Complex.I * α p))) =
          E_sub * diagonal c := by
      ext i p
      simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.mul_diagonal, smul_eq_mul, c]
      ring
    have h3 :
        (1 / 2 : ℂ) •
            (Q₁ᴴ * (selLeftBlock M B * E_full +
              E_sub * diagonal (fun p ↦ Complex.exp (Complex.I * α p))) * T) =
          Q₁ᴴ * ((1 / 2 : ℂ) • (E_sub + E_sub * diagonal (fun p ↦ Complex.exp (Complex.I * α p)))) *
            T := by
      ext i p
      simp only [E_sub, Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul, Finset.mul_sum,
        Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      ring
    rw [h3, h2]
    simp only [Matrix.mul_assoc]
  have hK₂U : K₂ * U_s = (K₁ * U_s) * (T⁻¹ * D * T) := by
    rw [hK₂_eq, hU, Matrix.smul_mul]
    have hQ₂ : Q₂ * Q₂ᴴ = 1 := umpTransform_mul_conjTranspose_self (M * B)
    have h1 :
        Q₁ᴴ * (selLeftBlock M B - selRightBlock M B) * Q₂ * (Q₂ᴴ * E_full * T) =
          Q₁ᴴ * ((selLeftBlock M B - selRightBlock M B) * E_full) * T := by
      calc
        Q₁ᴴ * (selLeftBlock M B - selRightBlock M B) * Q₂ * (Q₂ᴴ * E_full * T)
            = Q₁ᴴ * (selLeftBlock M B - selRightBlock M B) * (Q₂ * Q₂ᴴ) * E_full * T := by
              simp only [Matrix.mul_assoc]
        _ = Q₁ᴴ * ((selLeftBlock M B - selRightBlock M B) * E_full) * T := by
              rw [hQ₂, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    rw [h1, Matrix.sub_mul, hE_shift]
    have h2 :
        (-(Complex.I / 2)) •
            (E_sub - E_sub * diagonal (fun p ↦ Complex.exp (Complex.I * α p))) =
          E_sub * (diagonal c * D) := by
      ext i p
      simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.mul_diagonal,
        Matrix.diagonal_mul_diagonal, smul_eq_mul, c, D]
      have htrig := neg_I_half_one_sub_exp_eq_mul_neg_tan (hcos p)
      calc
        -(Complex.I / 2) * (E_sub i p - E_sub i p * Complex.exp (Complex.I * α p))
            = E_sub i p * (-(Complex.I / 2) * (1 - Complex.exp (Complex.I * α p))) := by ring
        _ = E_sub i p * (c p * (-Real.tan (α p / 2) : ℂ)) := by rw [htrig]
    have h3 :
        (-(Complex.I / 2)) •
            (Q₁ᴴ * (selLeftBlock M B * E_full -
              E_sub * diagonal (fun p ↦ Complex.exp (Complex.I * α p))) * T) =
          Q₁ᴴ * ((-(Complex.I / 2)) •
              (E_sub - E_sub * diagonal (fun p ↦ Complex.exp (Complex.I * α p)))) * T := by
      ext i p
      simp only [E_sub, Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul, Finset.mul_sum,
        Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      ring
    have hTinv : T * T⁻¹ = 1 := Matrix.mul_nonsing_inv T (Matrix.isUnit_iff_isUnit_det T |>.mp hT)
    rw [h3, h2]
    rw [← Matrix.mul_assoc Q₁ᴴ, ← Matrix.mul_assoc (Q₁ᴴ * E_sub)]
    have h4 :
        Q₁ᴴ * E_sub * diagonal c * D * T = (Q₁ᴴ * E_sub * diagonal c * T) * (T⁻¹ * D * T) := by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc T T⁻¹ (D * T), hTinv, Matrix.one_mul]
    rw [h4, ← hK₁U, ← hU]
  have hK₁U_inj : Function.Injective (K₁ * U_s).mulVec := by
    rw [hK₁U]
    have hQ₁_inj : Function.Injective Q₁ᴴ.mulVec := by
      intro x y hxy
      have h := congrArg (fun v ↦ Q₁ *ᵥ v) hxy
      simpa [Q₁, Matrix.mulVec_mulVec, umpTransform_mul_conjTranspose_self] using h
    have hC_inj : Function.Injective (diagonal c).mulVec :=
      isUnit_mulVec_injective (isUnit_diagonal_of_ne_zero fun p ↦
        half_one_add_exp_ne_zero (hcos p))
    have hT_inj : Function.Injective T.mulVec := isUnit_mulVec_injective hT
    intro x y hxy
    simp only [← Matrix.mulVec_mulVec] at hxy
    exact hT_inj (hC_inj (hE_inj (hQ₁_inj hxy)))
  have hpinv : (K₁ * U_s).pinv * (K₁ * U_s) = 1 :=
    pinv_mul_self_of_mulVec_injective hK₁U_inj
  rw [umpPencilMatrix_def]
  change (K₁ * U_s).pinv * (K₂ * U_s) = T⁻¹ * D * T
  rw [hK₂U, ← Matrix.mul_assoc, hpinv, Matrix.one_mul]

/-- **General UMP shift-invariance similarity theorem**: under centro-Hermitian symmetry of the
inner factor `E_inner`, unit-modulus midpoint phases `w`, invertibility of `T`, full column rank
of `selLeftBlock M B * vandermondeBlock M B E_inner α`, and `cos(α p / 2) ≠ 0`, the real UMP
pencil matrix satisfies
`umpPencilMatrix M B U_s = (diagonal w * T)⁻¹ * diag(-tan(α p / 2)) * (diagonal w * T)`,
with `diagonal w * T` invertible and `Q_{M B}ᴴ * E_full * diagonal w` real-valued. -/
theorem umpPencilMatrix_eq_similarity {M B P : ℕ} (hM : 2 ≤ M) (_hB : 1 ≤ B)
    (α : Fin P → ℝ) (E_inner : Matrix (Fin B) (Fin P) ℂ)
    (Δ_inner w : Fin P → ℂ)
    (hE_inner : antiId B * E_inner.map star = E_inner * diagonal Δ_inner)
    (hw : ∀ p, ‖w p‖ = 1 ∧
      w p ^ 2 = Δ_inner p * Complex.exp (-Complex.I * (((M - 1 : ℕ) : ℝ) * α p)))
    (T : Matrix (Fin P) (Fin P) ℂ) (U_s : Matrix (Fin (M * B)) (Fin P) ℂ)
    (hT : IsUnit T)
    (hU : U_s = (umpTransform (M * B))ᴴ * vandermondeBlock M B E_inner α * T)
    (hE_inj : Function.Injective (selLeftBlock M B * vandermondeBlock M B E_inner α).mulVec)
    (hcos : ∀ p, Real.cos (α p / 2) ≠ 0) :
    umpPencilMatrix M B U_s =
      (diagonal w * T)⁻¹ * diagonal (fun p ↦ (-Real.tan (α p / 2) : ℂ)) * (diagonal w * T) ∧
      IsUnit (diagonal w * T) ∧
      ((umpTransform (M * B))ᴴ * vandermondeBlock M B E_inner α * diagonal w).map star =
        (umpTransform (M * B))ᴴ * vandermondeBlock M B E_inner α * diagonal w := by
  have hM1 : 1 ≤ M := le_trans (by norm_num) hM
  have hw_ne : ∀ p, w p ≠ 0 := fun p h ↦ by
    have := (hw p).1; simp [h] at this
  have hW_unit : IsUnit (diagonal w) := isUnit_diagonal_of_ne_zero hw_ne
  have hWT_unit : IsUnit (diagonal w * T) := hW_unit.mul hT
  have hbase := umpPencilMatrix_eq_similarity_of_basis hM1 α E_inner T U_s hT hU hE_inj hcos
  have hreal := conjTranspose_umpTransform_mul_vandermondeBlock_isReal hM1 E_inner α Δ_inner w
    hE_inner hw
  refine ⟨?_, hWT_unit, hreal⟩
  rw [hbase]
  have hinv_mul : (diagonal w * T)⁻¹ = T⁻¹ * (diagonal w)⁻¹ :=
    Matrix.mul_inv_rev (diagonal w) T
  have hW_inv_W : (diagonal w)⁻¹ * diagonal w = 1 :=
    Matrix.nonsing_inv_mul (diagonal w) ((Matrix.isUnit_iff_isUnit_det _).mp hW_unit)
  have hW_comm :
      diagonal (fun p ↦ (-Real.tan (α p / 2) : ℂ)) * diagonal w =
        diagonal w * diagonal (fun p ↦ (-Real.tan (α p / 2) : ℂ)) := by
    rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1; ext p; ring
  rw [hinv_mul]
  calc
    T⁻¹ * diagonal (fun p ↦ (-Real.tan (α p / 2) : ℂ)) * T
        = T⁻¹ * ((diagonal w)⁻¹ * diagonal w) *
            diagonal (fun p ↦ (-Real.tan (α p / 2) : ℂ)) * T := by
          rw [hW_inv_W, Matrix.mul_one]
    _ = T⁻¹ * (diagonal w)⁻¹ *
          (diagonal w * diagonal (fun p ↦ (-Real.tan (α p / 2) : ℂ))) * T := by
          simp only [Matrix.mul_assoc]
    _ = T⁻¹ * (diagonal w)⁻¹ *
          (diagonal (fun p ↦ (-Real.tan (α p / 2) : ℂ)) * diagonal w) * T := by
          rw [hW_comm]
    _ = T⁻¹ * (diagonal w)⁻¹ *
          diagonal (fun p ↦ (-Real.tan (α p / 2) : ℂ)) * (diagonal w * T) := by
          simp only [Matrix.mul_assoc]

/-! ### Rank Preservation and Simultaneous Eigenbasis Alignment -/

private lemma rank_mul_eq_of_isUnit_right {m n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix m n ℂ) {V : Matrix n n ℂ} (hV : IsUnit V) : (A * V).rank = A.rank := by
  obtain ⟨v, rfl⟩ := hV
  refine le_antisymm (Matrix.rank_mul_le_left A _) ?_
  have h := Matrix.rank_mul_le_left (A * (↑v : Matrix n n ℂ)) (↑v⁻¹ : Matrix n n ℂ)
  simpa [Matrix.mul_assoc] using h

/-- Exact rank preservation under `realMPMatrix`: whenever `G = E * Y * F` has `G.rank = P` and
`E : Fin μ₁ × Fin P`, `F : Fin P × Fin μ₂` satisfy conjugate-symmetry relations
`Υ_{μ₁} E^* = E diag(Δ_E)` and `F^* Υ_{μ₂} = diag(Δ_F) F`, the transformed real matrix
`realMPMatrix G` has exact rank `P`. -/
theorem rank_realMPMatrix_eq_of_factorization {μ₁ μ₂ P : ℕ}
    (G : Matrix (Fin μ₁) (Fin μ₂) ℂ) (E : Matrix (Fin μ₁) (Fin P) ℂ)
    (Y : Matrix (Fin P) (Fin P) ℂ) (F : Matrix (Fin P) (Fin μ₂) ℂ)
    (Δ_E Δ_F : Fin P → ℂ)
    (hG : G = E * Y * F) (hGrank : G.rank = P)
    (hE : antiId μ₁ * E.map star = E * diagonal Δ_E)
    (hF : F.map star * antiId μ₂ = diagonal Δ_F * F) :
    (realMPMatrix G).rank = P := by
  let M_R : Matrix (Fin P) (Fin (2 * μ₂)) ℂ := fun p j ↦
    if h : (j : ℕ) < μ₂ then (Y * F) p ⟨(j : ℕ), h⟩
    else (diagonal Δ_E * Y.map star * diagonal Δ_F * F) p ⟨(j : ℕ) - μ₂, by omega⟩
  have hex_eq : extendedMPMatrix G = E * M_R := by
    have hright :
        antiId μ₁ * G.map star * antiId μ₂ =
          E * (diagonal Δ_E * Y.map star * diagonal Δ_F * F) := by
      calc
        antiId μ₁ * G.map star * antiId μ₂
            = antiId μ₁ * (E.map star * Y.map star * F.map star) * antiId μ₂ := by
              rw [hG, matrix_map_star_mul, matrix_map_star_mul]
        _ = (antiId μ₁ * E.map star) * Y.map star * (F.map star * antiId μ₂) := by
              simp only [Matrix.mul_assoc]
        _ = (E * diagonal Δ_E) * Y.map star * (diagonal Δ_F * F) := by rw [hE, hF]
        _ = E * (diagonal Δ_E * Y.map star * diagonal Δ_F * F) := by
              simp only [Matrix.mul_assoc]
    ext i j
    rw [extendedMPMatrix_apply, Matrix.mul_apply]
    by_cases hj : (j : ℕ) < μ₂
    · simp only [hj, ↓reduceDIte, M_R]
      have hGij := congrFun (congrFun hG i) ⟨(j : ℕ), hj⟩
      rw [Matrix.mul_assoc, Matrix.mul_apply] at hGij
      exact hGij
    · simp only [hj, ↓reduceDIte, M_R]
      have hRij := congrFun (congrFun hright i) ⟨(j : ℕ) - μ₂, by omega⟩
      rw [Matrix.mul_apply] at hRij
      exact hRij
  have hle : (extendedMPMatrix G).rank ≤ P := by
    rw [hex_eq]
    exact le_trans (Matrix.rank_mul_le_left E M_R) (by simpa using Matrix.rank_le_card_width E)
  have hge : P ≤ (extendedMPMatrix G).rank := by
    have hsub : G = (extendedMPMatrix G).submatrix id (fun j : Fin μ₂ ↦ ⟨(j : ℕ), by omega⟩) := by
      ext i j
      simp [extendedMPMatrix_apply]
    calc
      P = G.rank := hGrank.symm
      _ = ((extendedMPMatrix G).submatrix id (fun j : Fin μ₂ ↦ ⟨(j : ℕ), by omega⟩)).rank :=
        congrArg Matrix.rank hsub
      _ ≤ (extendedMPMatrix G).rank := Matrix.rank_submatrix_le _ _ _
  have hex_rank : (extendedMPMatrix G).rank = P := le_antisymm hle hge
  have hQ1_left :
      ((umpTransform μ₁)ᴴ * extendedMPMatrix G).rank = (extendedMPMatrix G).rank := by
    refine le_antisymm (Matrix.rank_mul_le_right _ _) ?_
    have h := Matrix.rank_mul_le_right (umpTransform μ₁)
      ((umpTransform μ₁)ᴴ * extendedMPMatrix G)
    simpa [← Matrix.mul_assoc, umpTransform_mul_conjTranspose_self] using h
  rw [realMPMatrix_def, rank_mul_eq_of_isUnit_right _ (isUnit_umpTransform (2 * μ₂)),
    hQ1_left, hex_rank]

/-- **Simultaneous diagonalization of commuting similarity matrices**: if `A = T⁻¹ * diag(d₁) * T`
and `B = T⁻¹ * diag(d₂) * T` for an invertible `T` and `d₁` has pairwise distinct entries, then
ANY invertible matrix `W` that diagonalizes `A` (`W⁻¹ * A * W` diagonal) also diagonalizes `B`
with the same column permutation `σ : Equiv.Perm (Fin P)`. -/
theorem isDiag_conj_of_similarity_of_injective {P : ℕ}
    (A B T W : Matrix (Fin P) (Fin P) ℂ) (hT : IsUnit T) (hW : IsUnit W)
    (d₁ d₂ : Fin P → ℂ) (hd₁ : Function.Injective d₁)
    (hA : A = T⁻¹ * diagonal d₁ * T) (hB : B = T⁻¹ * diagonal d₂ * T)
    (hdiag : ∀ i j : Fin P, i ≠ j → (W⁻¹ * A * W) i j = 0) :
    ∃ σ : Equiv.Perm (Fin P),
      W⁻¹ * A * W = diagonal (d₁ ∘ σ) ∧ W⁻¹ * B * W = diagonal (d₂ ∘ σ) := by
  let S := T * W
  have hS : IsUnit S := hT.mul hW
  have hSinv : S⁻¹ = W⁻¹ * T⁻¹ := Matrix.mul_inv_rev T W
  have hS_mul_inv : S * S⁻¹ = 1 :=
    Matrix.mul_nonsing_inv S ((Matrix.isUnit_iff_isUnit_det S).mp hS)
  have hinv_mul_S : S⁻¹ * S = 1 :=
    Matrix.nonsing_inv_mul S ((Matrix.isUnit_iff_isUnit_det S).mp hS)
  have hWAW : W⁻¹ * A * W = S⁻¹ * diagonal d₁ * S := by
    rw [hA, hSinv]
    simp only [S, Matrix.mul_assoc]
  have hWBW : W⁻¹ * B * W = S⁻¹ * diagonal d₂ * S := by
    rw [hB, hSinv]
    simp only [S, Matrix.mul_assoc]
  have hSM : S * (W⁻¹ * A * W) = diagonal d₁ * S := by
    rw [hWAW]
    calc
      S * (S⁻¹ * diagonal d₁ * S) = (S * S⁻¹) * (diagonal d₁ * S) := by
        simp only [Matrix.mul_assoc]
      _ = diagonal d₁ * S := by rw [hS_mul_inv, Matrix.one_mul]
  have hcol_ne : ∀ j : Fin P, ∃ i : Fin P, S i j ≠ 0 := by
    intro j
    by_contra hzero
    push Not at hzero
    have hv : S *ᵥ (Pi.single j (1 : ℂ)) = S *ᵥ (0 : Fin P → ℂ) := by
      ext i
      simp [Matrix.mulVec_single, hzero]
    have h0 := congrFun (isUnit_mulVec_injective hS hv) j
    simp at h0
  let σ_fun : Fin P → Fin P := fun j ↦ Classical.choose (hcol_ne j)
  have hσ_ne : ∀ j : Fin P, S (σ_fun j) j ≠ 0 := fun j ↦ Classical.choose_spec (hcol_ne j)
  have hentry : ∀ i j : Fin P, S i j * (W⁻¹ * A * W) j j = d₁ i * S i j := by
    intro i j
    have h := congrFun (congrFun hSM i) j
    rw [Matrix.mul_apply, Finset.sum_eq_single j] at h
    · simpa [Matrix.diagonal_mul] using h
    · intro k _ hk
      simp [hdiag k j hk]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  have hM_diag : ∀ j : Fin P, (W⁻¹ * A * W) j j = d₁ (σ_fun j) := fun j ↦
    mul_left_cancel₀ (hσ_ne j) ((hentry (σ_fun j) j).trans (mul_comm _ _))
  have hS_zero : ∀ i j : Fin P, i ≠ σ_fun j → S i j = 0 := by
    intro i j hi
    have h1 := hentry i j
    rw [hM_diag j] at h1
    have hprod : (d₁ (σ_fun j) - d₁ i) * S i j = 0 := by linear_combination h1
    exact (mul_eq_zero.mp hprod).resolve_left (sub_ne_zero.mpr (hd₁.ne (Ne.symm hi)))
  have hσ_inj : Function.Injective σ_fun := by
    intro j₁ j₂ hσeq
    by_contra hjne
    let v : Fin P → ℂ := fun k ↦
      if k = j₁ then S (σ_fun j₂) j₂ else if k = j₂ then -S (σ_fun j₁) j₁ else 0
    have hv0 : S *ᵥ v = S *ᵥ (0 : Fin P → ℂ) := by
      ext i
      rw [Matrix.mulVec_zero, Pi.zero_apply, Matrix.mulVec, dotProduct]
      have hsum : ∑ k : Fin P, S i k * v k =
          S i j₁ * S (σ_fun j₂) j₂ + S i j₂ * (-S (σ_fun j₁) j₁) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₁)]
        have hj2_mem : j₂ ∈ Finset.univ.erase j₁ := Finset.mem_erase.mpr ⟨Ne.symm hjne,
          Finset.mem_univ _⟩
        rw [← Finset.add_sum_erase _ _ hj2_mem]
        have hrest : ∑ x ∈ (Finset.univ.erase j₁).erase j₂, S i x * v x = 0 :=
          Finset.sum_eq_zero fun x hx ↦ by
            have hx2 := (Finset.mem_erase.mp hx).1
            have hx1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
            simp [v, hx1, hx2]
        rw [hrest, add_zero]
        simp [v, Ne.symm hjne]
      rw [hsum]
      by_cases hi : i = σ_fun j₁
      · subst hi
        rw [← hσeq]
        ring
      · have hi2 : i ≠ σ_fun j₂ := hσeq ▸ hi
        rw [hS_zero i j₁ hi, hS_zero i j₂ hi2]
        ring
    have hv_eq := congrFun (isUnit_mulVec_injective hS hv0) j₁
    simp only [v, ↓reduceIte, Pi.zero_apply] at hv_eq
    exact hσ_ne j₂ hv_eq
  let σ : Equiv.Perm (Fin P) := Equiv.ofBijective σ_fun (Finite.injective_iff_bijective.mp hσ_inj)
  have hconj_diag : ∀ f : Fin P → ℂ, S⁻¹ * diagonal f * S = diagonal (f ∘ σ) := by
    intro f
    have hcomm : diagonal f * S = S * diagonal (f ∘ σ) := by
      ext i j
      simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, Function.comp_apply]
      by_cases hi : i = σ j
      · subst hi; ring
      · have hi' : i ≠ σ_fun j := hi
        rw [hS_zero i j hi']
        ring
    calc
      S⁻¹ * diagonal f * S = S⁻¹ * (diagonal f * S) := by simp only [Matrix.mul_assoc]
      _ = S⁻¹ * (S * diagonal (f ∘ σ)) := by rw [hcomm]
      _ = (S⁻¹ * S) * diagonal (f ∘ σ) := by simp only [Matrix.mul_assoc]
      _ = diagonal (f ∘ σ) := by rw [hinv_mul_S, Matrix.one_mul]
  exact ⟨σ, hWAW.trans (hconj_diag d₁), hWBW.trans (hconj_diag d₂)⟩

/-- Concrete non-degenerate `2 × 1` witness: for a single mode (`P = 1`, `M = 2`, `B = 1`)
with shift phase `α = π / 2` and real unit-norm subspace `U_s = (1 / √2) [1, -1]ᵀ`,
`umpPencilMatrix 2 1 U_s` equals `diag(-1) = diag(-tan(π / 4))`. -/
theorem umpPencilMatrix_fin_two_witness :
    ∃ (U_s : Matrix (Fin 2) (Fin 1) ℂ) (T : Matrix (Fin 1) (Fin 1) ℂ),
      U_s.map star = U_s ∧
      U_sᴴ * U_s = 1 ∧
      IsUnit T ∧
      U_s = (umpTransform 2)ᴴ *
        vandermondeBlock 2 1 (1 : Matrix (Fin 1) (Fin 1) ℂ) (fun _ ↦ Real.pi / 2) * T ∧
      umpPencilMatrix 2 1 U_s = diagonal ![(-1 : ℂ)] := by
  let c : ℂ := ((1 - Complex.I) / 2)
  let T : Matrix (Fin 1) (Fin 1) ℂ := diagonal ![c]
  let U_s : Matrix (Fin 2) (Fin 1) ℂ :=
    fun i _ ↦ if i = 0 then ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ else -((Real.sqrt 2 : ℝ) : ℂ)⁻¹
  have hc_ne : c ≠ 0 := by
    intro h
    have hre := congrArg Complex.re h
    simp [c] at hre
  have hT_unit : IsUnit T := isUnit_diagonal_of_ne_zero fun p ↦ by fin_cases p; exact hc_ne
  have hU_eq :
      U_s = (umpTransform 2)ᴴ *
        vandermondeBlock 2 1 (1 : Matrix (Fin 1) (Fin 1) ℂ) (fun _ ↦ Real.pi / 2) * T := by
    have hexp : Complex.exp (Complex.I * (Real.pi / 2)) = Complex.I := by
      rw [mul_comm, Complex.exp_pi_div_two_mul_I]
    ext i p
    fin_cases p
    fin_cases i
    · simp only [U_s, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_one,
        Matrix.conjTranspose_apply, umpTransform_apply, vandermondeBlock_apply, T,
        Matrix.diagonal_apply, Matrix.one_apply, c]
      norm_num
      rw [hexp]
      ring_nf
      simp only [Complex.I_sq]
      ring
    · simp only [U_s, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_one,
        Matrix.conjTranspose_apply, umpTransform_apply, vandermondeBlock_apply, T,
        Matrix.diagonal_apply, Matrix.one_apply, c]
      norm_num
      rw [hexp]
      have hI3 : Complex.I ^ 3 = -Complex.I := by
        calc
          Complex.I ^ 3 = Complex.I ^ 2 * Complex.I := by ring
          _ = (-1) * Complex.I := by rw [Complex.I_sq]
          _ = -Complex.I := by ring
      ring_nf
      simp only [Complex.I_sq, hI3]
      ring
  have hE_inj :
      Function.Injective
        (selLeftBlock 2 1 *
          vandermondeBlock 2 1 (1 : Matrix (Fin 1) (Fin 1) ℂ) (fun _ ↦ Real.pi / 2)).mulVec := by
    intro x y hxy
    ext p
    fin_cases p
    have h0 := congrFun hxy 0
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one, Matrix.mul_apply,
      selLeftBlock_apply, vandermondeBlock_apply, Fin.val_zero, Matrix.one_apply,
      Fin.isValue] at h0
    simpa [Fin.isValue] using h0
  have hcos : ∀ _ : Fin 1, Real.cos ((Real.pi / 2) / 2) ≠ 0 := by
    intro _
    rw [show (Real.pi / 2) / 2 = Real.pi / 4 by ring, Real.cos_pi_div_four]
    positivity
  have hsim :=
    umpPencilMatrix_eq_similarity_of_basis (M := 2) (B := 1) (P := 1) (by norm_num)
      (fun _ ↦ Real.pi / 2) (1 : Matrix (Fin 1) (Fin 1) ℂ) T U_s hT_unit hU_eq hE_inj hcos
  have htan : Real.tan ((Real.pi / 2) / 2) = 1 := by
    rw [show (Real.pi / 2) / 2 = Real.pi / 4 by ring, Real.tan_pi_div_four]
  have hpencil : umpPencilMatrix 2 1 U_s = diagonal ![(-1 : ℂ)] := by
    rw [hsim]
    have hdiag_eq :
        diagonal (fun _ : Fin 1 ↦ (-Real.tan ((Real.pi / 2) / 2) : ℂ)) = diagonal ![(-1 : ℂ)] := by
      ext i j; fin_cases i; fin_cases j; simp [htan]
    rw [hdiag_eq]
    have hTinv : T⁻¹ * T = 1 :=
      Matrix.nonsing_inv_mul T ((Matrix.isUnit_iff_isUnit_det T).mp hT_unit)
    have hcomm : T⁻¹ * diagonal ![(-1 : ℂ)] * T = diagonal ![(-1 : ℂ)] * (T⁻¹ * T) := by
      ext i j; fin_cases i; fin_cases j
      simp [Matrix.mul_apply, Matrix.diagonal_apply]
    rw [hcomm, hTinv, Matrix.mul_one]
  refine ⟨U_s, T, ?_, ?_, hT_unit, hU_eq, hpencil⟩
  · ext i j
    rw [Matrix.map_apply]
    dsimp [U_s]
    split_ifs <;> simp
  · ext i j
    fin_cases i; fin_cases j
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.conjTranspose_apply, Fin.sum_univ_two, ↓reduceIte]
    dsimp [U_s]
    have hsq : (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) * (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by
      rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    calc
      star ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ +
          star (-((Real.sqrt 2 : ℝ) : ℂ)⁻¹) * -((Real.sqrt 2 : ℝ) : ℂ)⁻¹
          = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ +
              ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by
            simp only [star_neg, star_inv₀, Complex.star_def, Complex.conj_ofReal]
            ring
      _ = (2 : ℂ)⁻¹ + (2 : ℂ)⁻¹ := by rw [hsq]
      _ = 1 := by norm_num

end Matrix
