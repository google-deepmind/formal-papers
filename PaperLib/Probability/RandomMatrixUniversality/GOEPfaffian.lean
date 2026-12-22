module

public import PaperLib.Probability.RandomMatrixUniversality.HermiteEdge

import PaperLib.Probability.RandomMatrixUniversality.GOEDensity
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Skew-Symmetric Pfaffians and De Bruijn's Integration Identity

This module establishes the Pfaffian and de Bruijn integration foundations for the even-`N` GOE
determinantal / Pfaffian framework:
1. Elementary algebraic Pfaffian theory (`pfaffianSum`, `twPfaff`, `pfaffian_zero`, and
   `twPfaff_sq_eq_det`: `Pf(A)^2 = det A` for every skew-symmetric `2m × 2m` real matrix `A`).
2. De Bruijn's ordered-chamber determinant integration identity
   (`integral_det_strictAnti_eq_pfaffian`): for any `m : ℕ`, measurable set `S ⊆ ℝ`, and
   integrable functions `φ : Fin (2 * m) → ℝ → ℝ`,
   `∫_{x ∈ S^{2m}, StrictAnti x} det [φ_a(x_b)] = 2^m * Pf(A_S)`,
   where `(A_S)_{a b} = ∫_S ∫_S φ_a(x) φ_b(y) skewSign(x - y) dy dx`.
3. Skew-symmetry of the de Bruijn Gram matrix (`integral_skewSign_swap`), enabling direct
   combination with `twPfaff_sq_eq_det`.
-/

public section
noncomputable section

open Filter Matrix MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal Matrix

namespace ProbabilityTheory

/-! ### Part 1: Skew-symmetric Pfaffians and `Pf(A)^2 = det A` -/

/-- Unnormalized Pfaffian sum `∑ σ ∈ S_{2m}, sign(σ) ∏_{k < m} A (σ (2k)) (σ (2k + 1))`. -/
def pfaffianSum {m : ℕ} (A : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ) : ℝ :=
  ∑ σ : Equiv.Perm (Fin (2 * m)),
    ((Equiv.Perm.sign σ : ℤ) : ℝ) *
      ∏ k : Fin m, A (σ ⟨2 * k.val, by omega⟩) (σ ⟨2 * k.val + 1, by omega⟩)

/-- Definitional expansion of `ProbabilityTheory.pfaffianSum`. -/
theorem pfaffianSum_def {m : ℕ} (A : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ) :
    pfaffianSum A = ∑ σ : Equiv.Perm (Fin (2 * m)),
      ((Equiv.Perm.sign σ : ℤ) : ℝ) *
        ∏ k : Fin m, A (σ ⟨2 * k.val, by omega⟩) (σ ⟨2 * k.val + 1, by omega⟩) := (rfl)

/-- The Pfaffian `Pf(A) = pfaffianSum A / (2^m * m!)` of a `2m × 2m` real matrix. -/
def twPfaff {m : ℕ} (A : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ) : ℝ :=
  pfaffianSum A / ((2 : ℝ) ^ m * (m.factorial : ℝ))

/-- Definitional expansion of `ProbabilityTheory.twPfaff`. -/
theorem twPfaff_def {m : ℕ} (A : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ) :
    twPfaff A = pfaffianSum A / ((2 : ℝ) ^ m * (m.factorial : ℝ)) := (rfl)

/-- The Pfaffian of the `0 × 0` matrix is `1`. -/
@[simp]
theorem pfaffian_zero (A : Matrix (Fin (2 * 0)) (Fin (2 * 0)) ℝ) : twPfaff A = 1 := by
  rw [twPfaff_def, pfaffianSum_def]; simp

private lemma pfaffianSum_submatrix_perm {m : ℕ} (A : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ)
    (τ : Equiv.Perm (Fin (2 * m))) :
    pfaffianSum (A.submatrix τ τ) = ((Equiv.Perm.sign τ : ℤ) : ℝ) * pfaffianSum A := by
  rw [pfaffianSum_def, pfaffianSum_def, Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft τ) _ _ fun σ ↦ ?_
  have hsign : ((Equiv.Perm.sign (τ * σ) : ℤ) : ℝ) =
      ((Equiv.Perm.sign τ : ℤ) : ℝ) * ((Equiv.Perm.sign σ : ℤ) : ℝ) := by
    rw [map_mul, Units.val_mul, Int.cast_mul]
  have hsq : ((Equiv.Perm.sign τ : ℤ) : ℝ) * ((Equiv.Perm.sign τ : ℤ) : ℝ) = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h | h <;> simp [h]
  change ((Equiv.Perm.sign σ : ℤ) : ℝ) *
      ∏ k : Fin m, A (τ (σ ⟨2 * k.val, by omega⟩)) (τ (σ ⟨2 * k.val + 1, by omega⟩)) =
    ((Equiv.Perm.sign τ : ℤ) : ℝ) * (((Equiv.Perm.sign (τ * σ) : ℤ) : ℝ) *
      ∏ k : Fin m, A ((τ * σ) ⟨2 * k.val, by omega⟩) ((τ * σ) ⟨2 * k.val + 1, by omega⟩))
  simp only [Equiv.Perm.mul_apply, hsign]
  linear_combination
    -(((Equiv.Perm.sign σ : ℤ) : ℝ) *
      ∏ k : Fin m, A (τ (σ ⟨2 * k.val, by omega⟩)) (τ (σ ⟨2 * k.val + 1, by omega⟩))) * hsq

private lemma skew_diag_zero {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ i j, A j i = -A i j) (i : Fin n) : A i i = 0 := by
  have h := hA i i; linarith

private def shearMatrix {n : ℕ} (s r : Fin n) (c : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ (if i = j then 1 else 0) + (if i = s ∧ j = r then c else 0)

private lemma shearMatrix_mul_mul_transpose {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ i j, A j i = -A i j) (s r : Fin n) (c : ℝ) (i j : Fin n) :
    (shearMatrix s r c * A * (shearMatrix s r c)ᵀ) i j =
      A i j + (if i = s then c * A r j else 0) + (if j = s then c * A i r else 0) := by
  have hmul : ∀ a b : Fin n, (shearMatrix s r c * A) a b =
      A a b + (if a = s then c * A r b else 0) := fun a b ↦ by
    rw [Matrix.mul_apply]
    have hsplit : ∀ k : Fin n, shearMatrix s r c a k * A k b =
        (if a = k then A a b else 0) + (if a = s ∧ k = r then c * A r b else 0) := fun k ↦ by
      simp only [shearMatrix, Matrix.of_apply, add_mul, ite_mul, one_mul, zero_mul]
      congr 1
      · by_cases h : a = k <;> simp [h]
      · by_cases h1 : a = s <;> by_cases h2 : k = r <;> simp [h1, h2]
    simp_rw [hsplit, Finset.sum_add_distrib]
    have hs1 : ∑ k : Fin n, (if a = k then A a b else 0) = A a b := by simp
    have hs2 : ∑ k : Fin n, (if a = s ∧ k = r then c * A r b else 0) =
        if a = s then c * A r b else 0 := by
      by_cases has : a = s <;> simp [has]
    rw [hs1, hs2]
  rw [Matrix.mul_apply]
  have hsplit2 : ∀ k : Fin n, (shearMatrix s r c * A) i k * (shearMatrix s r c)ᵀ k j =
      (if j = k then (shearMatrix s r c * A) i j else 0) +
        (if j = s ∧ k = r then c * (shearMatrix s r c * A) i r else 0) := fun k ↦ by
    rw [Matrix.transpose_apply]
    simp only [shearMatrix, Matrix.of_apply, mul_add, mul_ite, mul_one, mul_zero]
    congr 1
    · by_cases h : j = k <;> simp [h]
    · by_cases h1 : j = s <;> by_cases h2 : k = r <;> simp [h1, h2, mul_comm]
  simp_rw [hsplit2, Finset.sum_add_distrib]
  have hs1 : ∑ k : Fin n, (if j = k then (shearMatrix s r c * A) i j else 0) =
      (shearMatrix s r c * A) i j := by simp
  have hs2 : ∑ k : Fin n, (if j = s ∧ k = r then c * (shearMatrix s r c * A) i r else 0) =
      if j = s then c * (shearMatrix s r c * A) i r else 0 := by
    by_cases hjs : j = s <;> simp [hjs]
  rw [hs1, hs2, hmul i j, hmul i r]
  have hrr : A r r = 0 := skew_diag_zero hA r
  by_cases hi : i = s <;> by_cases hj : j = s <;> simp [hi, hj, hrr]

private lemma det_shearMatrix {n : ℕ} {s r : Fin n} (hsr : s ≠ r) (c : ℝ) :
    (shearMatrix s r c).det = 1 := by
  have htri : (shearMatrix s r c).det =
      ((1 : Matrix (Fin n) (Fin n) ℝ).updateRow s
        ((1 : Matrix (Fin n) (Fin n) ℝ) s + c • (1 : Matrix (Fin n) (Fin n) ℝ) r)).det := by
    congr 1; ext i j
    simp only [shearMatrix, Matrix.of_apply, Matrix.updateRow_apply, Matrix.one_apply,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hi : i = s
    · subst hi; by_cases hj : j = r
      · subst hj; simp [hsr]
      · simp [hj, Ne.symm hj]
    · simp [hi]
  rw [htri, Matrix.det_updateRow_add_smul_self _ hsr, Matrix.det_one]

private lemma pfaffianSum_shear {m : ℕ} {A : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ}
    (hA : ∀ i j, A j i = -A i j) {s r : Fin (2 * m)} (hsr : s ≠ r) (c : ℝ) :
    pfaffianSum (shearMatrix s r c * A * (shearMatrix s r c)ᵀ) = pfaffianSum A := by
  let M := shearMatrix s r c * A * (shearMatrix s r c)ᵀ
  let f : Fin (2 * m) → Fin (2 * m) := fun i ↦ if i = s then r else i
  let Arep : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ := Matrix.of fun i j ↦ A (f i) (f j)
  have hf_swap : ∀ x, f (Equiv.swap r s x) = f x := fun x ↦ by
    dsimp only [f]
    by_cases h1 : x = r
    · subst h1; simp [Equiv.swap_apply_left, hsr.symm]
    · by_cases h2 : x = s
      · subst h2; simp [Equiv.swap_apply_right, hsr.symm]
      · simp [Equiv.swap_apply_of_ne_of_ne h1 h2, h2]
  have hrep_zero : pfaffianSum Arep = 0 := by
    have hsub : Arep.submatrix (Equiv.swap r s) (Equiv.swap r s) = Arep := by
      ext i j; simp [Arep, hf_swap]
    have hperm := pfaffianSum_submatrix_perm Arep (Equiv.swap r s)
    rw [hsub, Equiv.Perm.sign_swap hsr.symm] at hperm
    simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_mul, one_mul] at hperm
    linarith
  have hterm : ∀ σ : Equiv.Perm (Fin (2 * m)),
      (∏ k : Fin m, M (σ ⟨2 * k.val, by omega⟩) (σ ⟨2 * k.val + 1, by omega⟩)) =
      (∏ k : Fin m, A (σ ⟨2 * k.val, by omega⟩) (σ ⟨2 * k.val + 1, by omega⟩)) +
        c * (∏ k : Fin m, Arep (σ ⟨2 * k.val, by omega⟩) (σ ⟨2 * k.val + 1, by omega⟩)) := by
    intro σ
    let p := σ.symm s
    let k₀ : Fin m := ⟨p.val / 2, by omega⟩
    have hother : ∀ k ∈ Finset.univ.erase k₀,
        M (σ ⟨2 * k.val, by omega⟩) (σ ⟨2 * k.val + 1, by omega⟩) =
          A (σ ⟨2 * k.val, by omega⟩) (σ ⟨2 * k.val + 1, by omega⟩) ∧
        Arep (σ ⟨2 * k.val, by omega⟩) (σ ⟨2 * k.val + 1, by omega⟩) =
          A (σ ⟨2 * k.val, by omega⟩) (σ ⟨2 * k.val + 1, by omega⟩) := by
      intro k hk
      have hkne : k.val ≠ p.val / 2 := fun hv ↦ (Finset.mem_erase.mp hk).1 (Fin.ext hv)
      have hne0 : σ ⟨2 * k.val, by omega⟩ ≠ s := fun h ↦ by
        have hp : (⟨2 * k.val, by omega⟩ : Fin (2 * m)) = p := by
          apply σ.injective; simpa [p] using h
        have := congrArg Fin.val hp; dsimp at this; omega
      have hne1 : σ ⟨2 * k.val + 1, by omega⟩ ≠ s := fun h ↦ by
        have hp : (⟨2 * k.val + 1, by omega⟩ : Fin (2 * m)) = p := by
          apply σ.injective; simpa [p] using h
        have := congrArg Fin.val hp; dsimp at this; omega
      dsimp only [M]
      rw [shearMatrix_mul_mul_transpose hA s r c]
      simp [Arep, f, hne0, hne1]
    have hsplit_k0 :
        M (σ ⟨2 * k₀.val, by omega⟩) (σ ⟨2 * k₀.val + 1, by omega⟩) =
          A (σ ⟨2 * k₀.val, by omega⟩) (σ ⟨2 * k₀.val + 1, by omega⟩) +
            c * Arep (σ ⟨2 * k₀.val, by omega⟩) (σ ⟨2 * k₀.val + 1, by omega⟩) := by
      dsimp only [M]
      rw [shearMatrix_mul_mul_transpose hA s r c]
      have hne_pair : σ ⟨2 * k₀.val, by omega⟩ ≠ σ ⟨2 * k₀.val + 1, by omega⟩ := fun h ↦ by
        have := congrArg Fin.val (σ.injective h); dsimp at this; omega
      have hcase : σ ⟨2 * k₀.val, by omega⟩ = s ∨ σ ⟨2 * k₀.val + 1, by omega⟩ = s := by
        by_cases hev : p.val % 2 = 0
        · left
          have : (⟨2 * k₀.val, by omega⟩ : Fin (2 * m)) = p := Fin.ext (by dsimp [k₀]; omega)
          rw [this]; simp [p]
        · right
          have : (⟨2 * k₀.val + 1, by omega⟩ : Fin (2 * m)) = p := Fin.ext (by dsimp [k₀]; omega)
          rw [this]; simp [p]
      rcases hcase with h0 | h1
      · have h1' : σ ⟨2 * k₀.val + 1, by omega⟩ ≠ s := fun h ↦ hne_pair (h0.trans h.symm)
        simp [Arep, f, h0, h1']
      · have h0' : σ ⟨2 * k₀.val, by omega⟩ ≠ s := fun h ↦ hne_pair (h.trans h1.symm)
        simp [Arep, f, h0', h1]
    have hprod1 : ∏ k ∈ Finset.univ.erase k₀,
        M (σ ⟨2 * k.val, by omega⟩) (σ ⟨2 * k.val + 1, by omega⟩) =
        ∏ k ∈ Finset.univ.erase k₀,
          A (σ ⟨2 * k.val, by omega⟩) (σ ⟨2 * k.val + 1, by omega⟩) :=
      Finset.prod_congr rfl fun k hk ↦ (hother k hk).1
    have hprod2 : ∏ k ∈ Finset.univ.erase k₀,
        Arep (σ ⟨2 * k.val, by omega⟩) (σ ⟨2 * k.val + 1, by omega⟩) =
        ∏ k ∈ Finset.univ.erase k₀,
          A (σ ⟨2 * k.val, by omega⟩) (σ ⟨2 * k.val + 1, by omega⟩) :=
      Finset.prod_congr rfl fun k hk ↦ (hother k hk).2
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k₀),
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ k₀),
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ k₀), hsplit_k0, hprod1, hprod2]
    ring
  change pfaffianSum M = pfaffianSum A
  rw [pfaffianSum_def, pfaffianSum_def]
  simp_rw [hterm, mul_add, Finset.sum_add_distrib]
  have hzero : ∑ σ : Equiv.Perm (Fin (2 * m)), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
      (c * ∏ k : Fin m, Arep (σ ⟨2 * k.val, by omega⟩) (σ ⟨2 * k.val + 1, by omega⟩)) = 0 := by
    have hpull : ∀ σ : Equiv.Perm (Fin (2 * m)), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
        (c * ∏ k : Fin m, Arep (σ ⟨2 * k.val, by omega⟩) (σ ⟨2 * k.val + 1, by omega⟩)) =
        c * (((Equiv.Perm.sign σ : ℤ) : ℝ) *
          ∏ k : Fin m, Arep (σ ⟨2 * k.val, by omega⟩) (σ ⟨2 * k.val + 1, by omega⟩)) :=
      fun _ ↦ by ring
    simp_rw [hpull, ← Finset.mul_sum, ← pfaffianSum_def, hrep_zero, mul_zero]
  rw [hzero, add_zero]

private def evenOddEquiv (m : ℕ) : (Fin m ⊕ Fin m) ≃ Fin (2 * m) where
  toFun := Sum.elim (fun k ↦ ⟨2 * k.val, by omega⟩) (fun k ↦ ⟨2 * k.val + 1, by omega⟩)
  invFun := fun i ↦ if i.val % 2 = 0 then Sum.inl ⟨i.val / 2, by omega⟩
    else Sum.inr ⟨i.val / 2, by omega⟩
  left_inv := fun x ↦ by
    cases x with
    | inl k => simp [show (2 * k.val) % 2 = 0 by omega]
    | inr k =>
      simp only [Sum.elim_inr, show (2 * k.val + 1) % 2 ≠ 0 by omega, ↓reduceIte]
      exact congrArg Sum.inr (Fin.ext (by dsimp; omega))
  right_inv := fun i ↦ by
    by_cases h : i.val % 2 = 0 <;> simp [h, Fin.ext_iff] <;> omega

private def pairPerm {m : ℕ} (τ : Equiv.Perm (Fin m)) : Equiv.Perm (Fin (2 * m)) :=
  (Equiv.permCongr (evenOddEquiv m)) (Equiv.sumCongr τ τ)

private lemma pairPerm_even {m : ℕ} (τ : Equiv.Perm (Fin m)) (k : Fin m) :
    pairPerm τ ⟨2 * k.val, by omega⟩ = ⟨2 * (τ k).val, by omega⟩ := by
  simp [pairPerm, Equiv.permCongr_apply, evenOddEquiv]

private lemma pairPerm_odd {m : ℕ} (τ : Equiv.Perm (Fin m)) (k : Fin m) :
    pairPerm τ ⟨2 * k.val + 1, by omega⟩ = ⟨2 * (τ k).val + 1, by omega⟩ := by
  have hodd : (evenOddEquiv m).symm ⟨2 * k.val + 1, by omega⟩ = Sum.inr k := by
    simp only [evenOddEquiv, Equiv.coe_fn_symm_mk]
    split_ifs with h
    · omega
    · exact congrArg Sum.inr (Fin.ext (by dsimp; omega))
  rw [pairPerm, Equiv.permCongr_apply, hodd]
  simp [evenOddEquiv]

private lemma sign_pairPerm {m : ℕ} (τ : Equiv.Perm (Fin m)) :
    Equiv.Perm.sign (pairPerm τ) = 1 := by
  unfold pairPerm
  rw [Equiv.Perm.sign_permCongr, Equiv.Perm.sign_sumCongr]
  rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h | h <;> simp [h]

private lemma pairPerm_mul {m : ℕ} (τ₁ τ₂ : Equiv.Perm (Fin m)) :
    pairPerm (τ₁ * τ₂) = pairPerm τ₁ * pairPerm τ₂ := by
  ext x
  let k : Fin m := ⟨x.val / 2, by omega⟩
  by_cases hx : x.val % 2 = 0
  · rw [show x = ⟨2 * k.val, by omega⟩ from Fin.ext (by dsimp [k]; omega),
      Equiv.Perm.mul_apply, pairPerm_even, pairPerm_even, pairPerm_even]; rfl
  · rw [show x = ⟨2 * k.val + 1, by omega⟩ from Fin.ext (by dsimp [k]; omega),
      Equiv.Perm.mul_apply, pairPerm_odd, pairPerm_odd, pairPerm_odd]; rfl

private lemma pairPerm_one (m : ℕ) : pairPerm (1 : Equiv.Perm (Fin m)) = 1 := by
  ext x
  let k : Fin m := ⟨x.val / 2, by omega⟩
  by_cases hx : x.val % 2 = 0
  · rw [show x = ⟨2 * k.val, by omega⟩ from Fin.ext (by dsimp [k]; omega), pairPerm_even]
    rfl
  · rw [show x = ⟨2 * k.val + 1, by omega⟩ from Fin.ext (by dsimp [k]; omega), pairPerm_odd]
    rfl

private def liftTailPerm (m : ℕ) (ρ : Equiv.Perm (Fin (2 * m))) :
    Equiv.Perm (Fin (2 * (m + 1))) :=
  Equiv.Perm.ofSubtype
    ((Equiv.permCongr
      { toFun := fun i : Fin (2 * m) ↦ ⟨⟨i.val + 2, by omega⟩, show 2 ≤ i.val + 2 by omega⟩
        invFun := fun x : {x : Fin (2 * (m + 1)) // 2 ≤ x.val} ↦ ⟨x.val.val - 2, by omega⟩
        left_inv := fun i ↦ Fin.ext (by simp)
        right_inv := fun ⟨x, hx⟩ ↦ Subtype.ext (Fin.ext (by dsimp; omega)) }) ρ)

private lemma sign_liftTailPerm (m : ℕ) (ρ : Equiv.Perm (Fin (2 * m))) :
    Equiv.Perm.sign (liftTailPerm m ρ) = Equiv.Perm.sign ρ := by
  unfold liftTailPerm; rw [Equiv.Perm.sign_ofSubtype, Equiv.Perm.sign_permCongr]

private lemma liftTailPerm_apply_lt_two {m : ℕ} (ρ : Equiv.Perm (Fin (2 * m)))
    {x : Fin (2 * (m + 1))} (hx : x.val < 2) : liftTailPerm m ρ x = x :=
  Equiv.Perm.ofSubtype_apply_of_not_mem _ (show ¬(2 ≤ x.val) by omega)

private lemma liftTailPerm_apply_add_two {m : ℕ} (ρ : Equiv.Perm (Fin (2 * m))) (i : Fin (2 * m)) :
    liftTailPerm m ρ ⟨i.val + 2, by omega⟩ = ⟨(ρ i).val + 2, by omega⟩ := by
  unfold liftTailPerm
  let x : {x : Fin (2 * (m + 1)) // 2 ≤ x.val} := ⟨⟨i.val + 2, by omega⟩, by dsimp; omega⟩
  change Equiv.Perm.ofSubtype _ (x : Fin (2 * (m + 1))) = _
  rw [Equiv.Perm.ofSubtype_apply_coe]
  simp [x, Equiv.permCongr_apply]

private lemma pfaffianSum_blockDiag {m : ℕ}
    {A : Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) ℝ}
    (hA : ∀ i j, A j i = -A i j)
    (h0 : ∀ j : Fin (2 * (m + 1)), 2 ≤ j.val → A ⟨0, by omega⟩ j = 0) :
    pfaffianSum A = 2 * ((m + 1 : ℕ) : ℝ) * A ⟨0, by omega⟩ ⟨1, by omega⟩ *
      pfaffianSum (Matrix.of fun i j : Fin (2 * m) ↦
        A ⟨i.val + 2, by omega⟩ ⟨j.val + 2, by omega⟩) := by
  let i0 : Fin (2 * (m + 1)) := ⟨0, by omega⟩
  let i1 : Fin (2 * (m + 1)) := ⟨1, by omega⟩
  let kZero : Fin (m + 1) := ⟨0, by omega⟩
  have hi0v : i0.val = 0 := rfl
  have hi1v : i1.val = 1 := rfl
  have hkZv : kZero.val = 0 := rfl
  let term : Equiv.Perm (Fin (2 * (m + 1))) → ℝ := fun σ ↦
    ((Equiv.Perm.sign σ : ℤ) : ℝ) *
      ∏ k : Fin (m + 1), A (σ ⟨2 * k.val, by omega⟩) (σ ⟨2 * k.val + 1, by omega⟩)
  have hterm_pp : ∀ (σ : Equiv.Perm (Fin (2 * (m + 1)))) (τ : Equiv.Perm (Fin (m + 1))),
      term (σ * pairPerm τ) = term σ := fun σ τ ↦ by
    dsimp only [term]
    rw [map_mul, sign_pairPerm, mul_one]
    congr 1
    refine (Equiv.prod_comp τ fun k ↦
      A (σ ⟨2 * k.val, by omega⟩) (σ ⟨2 * k.val + 1, by omega⟩)).symm.trans ?_ |>.symm
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    simp only [Equiv.Perm.mul_apply, pairPerm_even, pairPerm_odd]
  have hps_sq : ∀ k₀ : Fin (m + 1),
      pairPerm (Equiv.swap kZero k₀) * pairPerm (Equiv.swap kZero k₀) = 1 := fun k₀ ↦ by
    rw [← pairPerm_mul, Equiv.swap_mul_self, pairPerm_one]
  have hps_symm : ∀ k₀ : Fin (m + 1),
      (pairPerm (Equiv.swap kZero k₀)).symm = pairPerm (Equiv.swap kZero k₀) := fun k₀ ↦
    Equiv.ext fun x ↦ (pairPerm (Equiv.swap kZero k₀)).injective (by
      rw [Equiv.apply_symm_apply, ← Equiv.Perm.mul_apply, hps_sq, Equiv.Perm.one_apply])
  have hfib : pfaffianSum A = ((m + 1 : ℕ) : ℝ) *
      ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin (2 * (m + 1))) ↦
        (σ.symm i0).val / 2 = 0), term σ := by
    rw [pfaffianSum_def]
    change ∑ σ : Equiv.Perm (Fin (2 * (m + 1))), term σ = _
    rw [← Finset.sum_fiberwise_of_maps_to (t := (Finset.univ : Finset (Fin (m + 1))))
      (g := fun σ : Equiv.Perm (Fin (2 * (m + 1))) ↦ ⟨(σ.symm i0).val / 2, by omega⟩)
      (fun _ _ ↦ Finset.mem_univ _)]
    have heach : ∀ k₀ : Fin (m + 1),
        ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin (2 * (m + 1))) ↦
          (⟨(σ.symm i0).val / 2, by omega⟩ : Fin (m + 1)) = k₀), term σ =
        ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin (2 * (m + 1))) ↦
          (σ.symm i0).val / 2 = 0), term σ := fun k₀ ↦ by
      let ps := pairPerm (Equiv.swap kZero k₀)
      refine Finset.sum_bij (fun σ _ ↦ σ * ps)
        (fun σ hσ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
        (fun _ _ _ _ h ↦ mul_right_cancel h)
        (fun τ hτ ↦ ⟨τ * ps, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by
          dsimp only [ps]; rw [mul_assoc, hps_sq, mul_one]⟩)
        (fun σ _ ↦ (hterm_pp σ _).symm)
      · have hk : (σ.symm i0).val / 2 = k₀.val := congrArg Fin.val (Finset.mem_filter.mp hσ).2
        have hinv : (σ * ps).symm i0 = ps (σ.symm i0) := by
          simp only [Equiv.Perm.mul_def, Equiv.symm_trans_apply, ps, hps_symm]
        rw [hinv]
        by_cases hev : (σ.symm i0).val % 2 = 0
        · have heq : σ.symm i0 = ⟨2 * k₀.val, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [heq, pairPerm_even, Fin.val_mk, Equiv.swap_apply_right, hkZv]
        · have heq : σ.symm i0 = ⟨2 * k₀.val + 1, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [heq, pairPerm_odd, Fin.val_mk, Equiv.swap_apply_right, hkZv]
      · have hk : (τ.symm i0).val / 2 = 0 := (Finset.mem_filter.mp hτ).2
        have hinv : (τ * ps).symm i0 = ps (τ.symm i0) := by
          simp only [Equiv.Perm.mul_def, Equiv.symm_trans_apply, ps, hps_symm]
        refine Fin.ext ?_
        dsimp only
        rw [hinv]
        by_cases hev : (τ.symm i0).val % 2 = 0
        · have heq : τ.symm i0 = ⟨2 * kZero.val, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [heq, pairPerm_even, Fin.val_mk, Equiv.swap_apply_left]; omega
        · have heq : τ.symm i0 = ⟨2 * kZero.val + 1, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [heq, pairPerm_odd, Fin.val_mk, Equiv.swap_apply_left]; omega
    simp_rw [heach, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  let sw01 : Equiv.Perm (Fin (2 * (m + 1))) := Equiv.swap i0 i1
  have hi01 : i0 ≠ i1 := fun h ↦ by have := congrArg Fin.val h; omega
  have hterm_sw : ∀ σ, term (σ * sw01) = term σ := fun σ ↦ by
    dsimp only [term]
    rw [map_mul, Equiv.Perm.sign_swap hi01]
    simp only [Units.val_mul, Units.val_neg, Units.val_one, Int.cast_mul, Int.cast_neg,
      Int.cast_one]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ kZero),
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ kZero)]
    have hrest : ∏ k ∈ Finset.univ.erase kZero,
        A ((σ * sw01) ⟨2 * k.val, by omega⟩) ((σ * sw01) ⟨2 * k.val + 1, by omega⟩) =
        ∏ k ∈ Finset.univ.erase kZero,
          A (σ ⟨2 * k.val, by omega⟩) (σ ⟨2 * k.val + 1, by omega⟩) :=
      Finset.prod_congr rfl fun k hk ↦ by
        have hkne : k.val ≠ 0 := fun hv ↦ (Finset.mem_erase.mp hk).1 (Fin.ext hv)
        have ha0 : (⟨2 * k.val, by omega⟩ : Fin (2 * (m + 1))) ≠ i0 := fun h ↦ by
          have := congrArg Fin.val h; dsimp at this; omega
        have ha1 : (⟨2 * k.val, by omega⟩ : Fin (2 * (m + 1))) ≠ i1 := fun h ↦ by
          have := congrArg Fin.val h; dsimp at this; omega
        have hb0 : (⟨2 * k.val + 1, by omega⟩ : Fin (2 * (m + 1))) ≠ i0 := fun h ↦ by
          have := congrArg Fin.val h; dsimp at this; omega
        have hb1 : (⟨2 * k.val + 1, by omega⟩ : Fin (2 * (m + 1))) ≠ i1 := fun h ↦ by
          have := congrArg Fin.val h; dsimp at this; omega
        simp only [Equiv.Perm.mul_apply, sw01, Equiv.swap_apply_of_ne_of_ne ha0 ha1,
          Equiv.swap_apply_of_ne_of_ne hb0 hb1]
    rw [hrest]
    have h0eq : (⟨2 * kZero.val, by omega⟩ : Fin (2 * (m + 1))) = i0 := Fin.ext (by dsimp; omega)
    have h1eq : (⟨2 * kZero.val + 1, by omega⟩ : Fin (2 * (m + 1))) = i1 :=
      Fin.ext (by dsimp; omega)
    rw [h0eq, h1eq, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
    simp only [sw01, Equiv.swap_apply_left, Equiv.swap_apply_right, hA (σ i0) (σ i1)]
    ring
  have hsplit01 : ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin (2 * (m + 1))) ↦
      (σ.symm i0).val / 2 = 0), term σ =
      2 * ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin (2 * (m + 1))) ↦ σ i0 = i0),
        term σ := by
    let S0 := Finset.univ.filter fun σ : Equiv.Perm (Fin (2 * (m + 1))) ↦ σ i0 = i0
    let S1 := Finset.univ.filter fun σ : Equiv.Perm (Fin (2 * (m + 1))) ↦ σ i1 = i0
    have hunion : Finset.univ.filter (fun σ : Equiv.Perm (Fin (2 * (m + 1))) ↦
        (σ.symm i0).val / 2 = 0) = S0 ∪ S1 := by
      ext σ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, S0, S1]
      constructor
      · intro h
        by_cases h0' : (σ.symm i0).val = 0
        · left; exact (Equiv.eq_symm_apply σ).mp (Fin.ext (by omega))
        · right; exact (Equiv.eq_symm_apply σ).mp (Fin.ext (by omega))
      · rintro (h | h)
        · have : σ.symm i0 = i0 := σ.injective (by rw [Equiv.apply_symm_apply, h])
          rw [this, hi0v]
        · have : σ.symm i0 = i1 := σ.injective (by rw [Equiv.apply_symm_apply, h])
          rw [this, hi1v]
    have hdisj : Disjoint S0 S1 := Finset.disjoint_filter.mpr fun σ _ h1 h2 ↦
      hi01 (σ.injective (h1.trans h2.symm))
    have hS1 : ∑ σ ∈ S1, term σ = ∑ σ ∈ S0, term σ :=
      Finset.sum_bij (fun σ _ ↦ σ * sw01)
        (fun σ hσ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          rw [Equiv.Perm.mul_apply]; simp only [sw01, Equiv.swap_apply_left]
          exact (Finset.mem_filter.mp hσ).2⟩)
        (fun _ _ _ _ h ↦ mul_right_cancel h)
        (fun τ hτ ↦ ⟨τ * sw01, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          rw [Equiv.Perm.mul_apply]; simp only [sw01, Equiv.swap_apply_right]
          exact (Finset.mem_filter.mp hτ).2⟩, by simp [sw01, mul_assoc]⟩)
        (fun σ _ ↦ (hterm_sw σ).symm)
    rw [hunion, Finset.sum_union hdisj, hS1, ← two_mul]
  let S01 := Finset.univ.filter fun σ : Equiv.Perm (Fin (2 * (m + 1))) ↦ σ i0 = i0 ∧ σ i1 = i1
  have hS0_eq : ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin (2 * (m + 1))) ↦ σ i0 = i0),
      term σ = ∑ σ ∈ S01, term σ := by
    refine (Finset.sum_subset (fun σ hσ ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (Finset.mem_filter.mp hσ).2.1⟩) fun σ hσ hnot ↦ ?_).symm
    have h0' : σ i0 = i0 := (Finset.mem_filter.mp hσ).2
    have hne1 : σ i1 ≠ i1 := fun h1' ↦ hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0', h1'⟩)
    have hne0 : σ i1 ≠ i0 := fun h ↦ hi01.symm (σ.injective (h.trans h0'.symm))
    dsimp only [term]
    refine mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ kZero) ?_)
    have h0eq : (⟨2 * kZero.val, by omega⟩ : Fin (2 * (m + 1))) = i0 := Fin.ext (by dsimp; omega)
    have h1eq : (⟨2 * kZero.val + 1, by omega⟩ : Fin (2 * (m + 1))) = i1 :=
      Fin.ext (by dsimp; omega)
    rw [h0eq, h1eq, h0']
    exact h0 (σ i1) (by
      have v0 : (σ i1).val ≠ 0 := fun hv ↦ hne0 (Fin.ext (hv.trans hi0v.symm))
      have v1 : (σ i1).val ≠ 1 := fun hv ↦ hne1 (Fin.ext (hv.trans hi1v.symm))
      omega)
  have hS01 : ∑ σ ∈ S01, term σ = A i0 i1 *
      pfaffianSum (Matrix.of fun i j : Fin (2 * m) ↦
        A ⟨i.val + 2, by omega⟩ ⟨j.val + 2, by omega⟩) := by
    rw [pfaffianSum_def, Finset.mul_sum]
    refine (Finset.sum_bij (fun (ρ : Equiv.Perm (Fin (2 * m))) _ ↦ liftTailPerm m ρ)
      (fun ρ _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        liftTailPerm_apply_lt_two ρ (by omega), liftTailPerm_apply_lt_two ρ (by omega)⟩)
      (fun ρ₁ _ ρ₂ _ h ↦ Equiv.ext fun i ↦ Fin.ext (by
        have := congrArg (fun σ : Equiv.Perm (Fin (2 * (m + 1))) ↦
          (σ ⟨i.val + 2, by omega⟩).val) h
        rw [liftTailPerm_apply_add_two, liftTailPerm_apply_add_two] at this; dsimp at this; omega))
      (fun σ hσ ↦ by
        obtain ⟨hσ0, hσ1⟩ := (Finset.mem_filter.mp hσ).2
        have hge : ∀ x : Fin (2 * (m + 1)), 2 ≤ x.val → 2 ≤ (σ x).val := fun x hx ↦ by
          have n0 : (σ x).val ≠ 0 := fun hv ↦ by
            have := congrArg Fin.val (σ.injective ((Fin.ext (hv.trans hi0v.symm)).trans hσ0.symm))
            omega
          have n1 : (σ x).val ≠ 1 := fun hv ↦ by
            have := congrArg Fin.val (σ.injective ((Fin.ext (hv.trans hi1v.symm)).trans hσ1.symm))
            omega
          omega
        have hges : ∀ x : Fin (2 * (m + 1)), 2 ≤ x.val → 2 ≤ (σ.symm x).val := fun x hx ↦ by
          have s0 : σ.symm i0 = i0 := σ.injective (by rw [Equiv.apply_symm_apply, hσ0])
          have s1 : σ.symm i1 = i1 := σ.injective (by rw [Equiv.apply_symm_apply, hσ1])
          have n0 : (σ.symm x).val ≠ 0 := fun hv ↦ by
            have := congrArg Fin.val (σ.symm.injective
              ((Fin.ext (hv.trans hi0v.symm)).trans s0.symm)); omega
          have n1 : (σ.symm x).val ≠ 1 := fun hv ↦ by
            have := congrArg Fin.val (σ.symm.injective
              ((Fin.ext (hv.trans hi1v.symm)).trans s1.symm)); omega
          omega
        refine ⟨{ toFun := fun i ↦ ⟨(σ ⟨i.val + 2, by omega⟩).val - 2,
                    by have := hge ⟨i.val + 2, by omega⟩ (by dsimp; omega); omega⟩
                  invFun := fun i ↦ ⟨(σ.symm ⟨i.val + 2, by omega⟩).val - 2,
                    by have := hges ⟨i.val + 2, by omega⟩ (by dsimp; omega); omega⟩
                  left_inv := fun i ↦ Fin.ext (by
                    have h1 : 2 ≤ (σ ⟨i.val + 2, by omega⟩).val :=
                      hge ⟨i.val + 2, by omega⟩ (by dsimp; omega)
                    have hlt : (σ ⟨i.val + 2, by omega⟩).val - 2 + 2 < 2 * (m + 1) := by omega
                    have heq : (⟨(σ ⟨i.val + 2, by omega⟩).val - 2 + 2, hlt⟩ :
                        Fin (2 * (m + 1))) = σ ⟨i.val + 2, by omega⟩ := Fin.ext (by dsimp; omega)
                    have h2 : (σ.symm ⟨(σ ⟨i.val + 2, by omega⟩).val - 2 + 2, hlt⟩).val =
                        i.val + 2 := by rw [heq, Equiv.symm_apply_apply]
                    dsimp; omega)
                  right_inv := fun i ↦ Fin.ext (by
                    have h1 : 2 ≤ (σ.symm ⟨i.val + 2, by omega⟩).val :=
                      hges ⟨i.val + 2, by omega⟩ (by dsimp; omega)
                    have hlt : (σ.symm ⟨i.val + 2, by omega⟩).val - 2 + 2 < 2 * (m + 1) := by omega
                    have heq : (⟨(σ.symm ⟨i.val + 2, by omega⟩).val - 2 + 2, hlt⟩ :
                        Fin (2 * (m + 1))) = σ.symm ⟨i.val + 2, by omega⟩ :=
                      Fin.ext (by dsimp; omega)
                    have h2 : (σ ⟨(σ.symm ⟨i.val + 2, by omega⟩).val - 2 + 2, hlt⟩).val =
                        i.val + 2 := by rw [heq, Equiv.apply_symm_apply]
                    dsimp; omega) },
          Finset.mem_univ _, Equiv.ext fun x ↦ ?_⟩
        by_cases hx : x.val < 2
        · rw [liftTailPerm_apply_lt_two _ hx]
          by_cases hx0 : x.val = 0
          · rw [show x = i0 from Fin.ext (hx0.trans hi0v.symm), hσ0]
          · rw [show x = i1 from Fin.ext (by omega), hσ1]
        · have hx' : x = ⟨(⟨x.val - 2, by omega⟩ : Fin (2 * m)).val + 2, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          rw [hx', liftTailPerm_apply_add_two]
          have h1 := hge ⟨x.val - 2 + 2, by omega⟩ (by dsimp; omega)
          exact Fin.ext (by dsimp; omega))
      (fun ρ _ ↦ by
        dsimp only [term]
        rw [sign_liftTailPerm, Fin.prod_univ_succ]
        have hlt0 : liftTailPerm m ρ ⟨2 * (0 : Fin (m + 1)).val, by omega⟩ = i0 :=
          (liftTailPerm_apply_lt_two ρ (by simp)).trans (Fin.ext (by simp [hi0v]))
        have hlt1 : liftTailPerm m ρ ⟨2 * (0 : Fin (m + 1)).val + 1, by omega⟩ = i1 :=
          (liftTailPerm_apply_lt_two ρ (by simp)).trans (Fin.ext (by simp [hi1v]))
        rw [hlt0, hlt1]
        have hprod : ∏ j : Fin m, A (liftTailPerm m ρ ⟨2 * j.succ.val, by omega⟩)
            (liftTailPerm m ρ ⟨2 * j.succ.val + 1, by omega⟩) =
            ∏ j : Fin m, (Matrix.of fun i j : Fin (2 * m) ↦
              A ⟨i.val + 2, by omega⟩ ⟨j.val + 2, by omega⟩)
              (ρ ⟨2 * j.val, by omega⟩) (ρ ⟨2 * j.val + 1, by omega⟩) :=
          Finset.prod_congr rfl fun j _ ↦ by
            rw [show (⟨2 * j.succ.val, by omega⟩ : Fin (2 * (m + 1))) =
                ⟨(⟨2 * j.val, by omega⟩ : Fin (2 * m)).val + 2, by omega⟩ from
                Fin.ext (by simp [Fin.val_succ]; omega),
              show (⟨2 * j.succ.val + 1, by omega⟩ : Fin (2 * (m + 1))) =
                ⟨(⟨2 * j.val + 1, by omega⟩ : Fin (2 * m)).val + 2, by omega⟩ from
                Fin.ext (by simp [Fin.val_succ]; omega),
              liftTailPerm_apply_add_two, liftTailPerm_apply_add_two, Matrix.of_apply]
        rw [hprod]; ring)).symm
  rw [hfib, hsplit01, hS0_eq, hS01]; ring

private lemma det_blockDiag_two {m : ℕ}
    {A : Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) ℝ}
    (hA : ∀ i j, A j i = -A i j)
    (h0 : ∀ j : Fin (2 * (m + 1)), 2 ≤ j.val → A ⟨0, by omega⟩ j = 0)
    (h1 : ∀ j : Fin (2 * (m + 1)), 2 ≤ j.val → A ⟨1, by omega⟩ j = 0) :
    A.det = (A ⟨0, by omega⟩ ⟨1, by omega⟩) ^ 2 *
      (Matrix.of fun i j : Fin (2 * m) ↦
        A ⟨i.val + 2, by omega⟩ ⟨j.val + 2, by omega⟩).det := by
  let e : Fin 2 ⊕ Fin (2 * m) ≃ Fin (2 * (m + 1)) :=
    { toFun := Sum.elim (fun i ↦ ⟨i.val, by omega⟩) (fun j ↦ ⟨j.val + 2, by omega⟩)
      invFun := fun x ↦ if h : x.val < 2 then Sum.inl ⟨x.val, h⟩
        else Sum.inr ⟨x.val - 2, by omega⟩
      left_inv := fun x ↦ by
        cases x with
        | inl i => simp [show i.val < 2 from i.is_lt]
        | inr j => simp [show ¬(j.val + 2 < 2) by omega]
      right_inv := fun x ↦ by
        by_cases h : x.val < 2 <;> simp [h, Fin.ext_iff]; omega }
  have hsub : A.submatrix e e = Matrix.fromBlocks
      (Matrix.of fun i j : Fin 2 ↦ A ⟨i.val, by omega⟩ ⟨j.val, by omega⟩) 0 0
      (Matrix.of fun i j : Fin (2 * m) ↦ A ⟨i.val + 2, by omega⟩ ⟨j.val + 2, by omega⟩) := by
    ext x y
    cases x with
    | inl i =>
      cases y with
      | inl j => simp [e]
      | inr j =>
        simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, e]
        fin_cases i
        · exact h0 ⟨j.val + 2, by omega⟩ (by dsimp; omega)
        · exact h1 ⟨j.val + 2, by omega⟩ (by dsimp; omega)
    | inr i =>
      cases y with
      | inl j =>
        simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, e]
        rw [hA]
        fin_cases j
        · exact neg_eq_zero.mpr (h0 ⟨i.val + 2, by omega⟩ (by dsimp; omega))
        · exact neg_eq_zero.mpr (h1 ⟨i.val + 2, by omega⟩ (by dsimp; omega))
      | inr j => simp [e]
  have hdet2 : (Matrix.of fun i j : Fin 2 ↦ A ⟨i.val, by omega⟩ ⟨j.val, by omega⟩).det =
      (A ⟨0, by omega⟩ ⟨1, by omega⟩) ^ 2 := by
    rw [Matrix.det_fin_two]
    simp only [Matrix.of_apply, Fin.val_zero, Fin.val_one]
    rw [skew_diag_zero hA ⟨0, by omega⟩, skew_diag_zero hA ⟨1, by omega⟩, hA]; ring
  rw [← Matrix.det_submatrix_equiv_self e A, hsub, Matrix.det_fromBlocks_zero₁₂, hdet2]

/-- **Pfaffian determinant identity**: for every skew-symmetric `2m × 2m` real matrix `A`,
`Pf(A)^2 = det A`. -/
theorem twPfaff_sq_eq_det : ∀ {m : ℕ} (A : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ),
    (∀ i j, A j i = -A i j) → (twPfaff A) ^ 2 = A.det
  | 0, A, _ => by simp [pfaffian_zero, Matrix.det_isEmpty]
  | m + 1, A, hA => by
    let i0 : Fin (2 * (m + 1)) := ⟨0, by omega⟩
    let i1 : Fin (2 * (m + 1)) := ⟨1, by omega⟩
    have hi0v : i0.val = 0 := rfl
    have hi1v : i1.val = 1 := rfl
    by_cases hrow0 : ∀ j : Fin (2 * (m + 1)), A i0 j = 0
    · have hdet0 : A.det = 0 := Matrix.det_eq_zero_of_row_eq_zero i0 hrow0
      have hpf0 : pfaffianSum A = 0 := by
        rw [pfaffianSum_def]
        refine Finset.sum_eq_zero fun σ _ ↦ ?_
        let p := σ.symm i0
        let k₀ : Fin (m + 1) := ⟨p.val / 2, by omega⟩
        have hfac : A (σ ⟨2 * k₀.val, by omega⟩) (σ ⟨2 * k₀.val + 1, by omega⟩) = 0 := by
          by_cases hev : p.val % 2 = 0
          · rw [show (⟨2 * k₀.val, by omega⟩ : Fin (2 * (m + 1))) = p from
              Fin.ext (by dsimp [k₀]; omega)]
            simp only [p, Equiv.apply_symm_apply]; exact hrow0 _
          · rw [show (⟨2 * k₀.val + 1, by omega⟩ : Fin (2 * (m + 1))) = p from
              Fin.ext (by dsimp [k₀]; omega), hA]
            simp only [p, Equiv.apply_symm_apply]; rw [hrow0, neg_zero]
        rw [Finset.prod_eq_zero (Finset.mem_univ k₀) hfac, mul_zero]
      rw [twPfaff_def, hpf0, zero_div, zero_pow two_ne_zero, hdet0]
    · push Not at hrow0
      obtain ⟨j₀, hj₀⟩ := hrow0
      have hj0_ne : j₀ ≠ i0 := fun h ↦ by rw [h, skew_diag_zero hA] at hj₀; exact hj₀ rfl
      have hi01 : i0 ≠ i1 := fun h ↦ by have := congrArg Fin.val h; omega
      let τ : Equiv.Perm (Fin (2 * (m + 1))) := Equiv.swap i1 j₀
      let A₁ : Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) ℝ := A.submatrix τ τ
      have hA₁ : ∀ i j, A₁ j i = -A₁ i j := fun i j ↦ hA (τ i) (τ j)
      have hdet1 : A₁.det = A.det := Matrix.det_submatrix_equiv_self τ A
      have hpf1 : (pfaffianSum A₁) ^ 2 = (pfaffianSum A) ^ 2 := by
        rw [pfaffianSum_submatrix_perm A τ, mul_pow]
        rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h | h <;> simp [h]
      have ha_ne : A₁ i0 i1 ≠ 0 := by
        have hτ0 : τ i0 = i0 := Equiv.swap_apply_of_ne_of_ne hi01 hj0_ne.symm
        have hτ1 : τ i1 = j₀ := Equiv.swap_apply_left _ _
        simpa only [A₁, Matrix.submatrix_apply, hτ0, hτ1] using hj₀
      let a : ℝ := A₁ i0 i1
      have hstep : ∀ k : ℕ, k ≤ 2 * m →
          ∃ B : Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) ℝ,
            (∀ i j, B j i = -B i j) ∧ B i0 i1 = a ∧
            B.det = A₁.det ∧ pfaffianSum B = pfaffianSum A₁ ∧
            (∀ j : Fin (2 * (m + 1)), 2 ≤ j.val → j.val < k + 2 → B i0 j = 0 ∧ B i1 j = 0) := by
        intro k
        induction k with
        | zero => intro _; exact ⟨A₁, hA₁, rfl, rfl, rfl, fun j h1 h2 ↦ by omega⟩
        | succ k ih =>
          intro hk
          obtain ⟨B, hB, hBa, hBdet, hBpf, hBzero⟩ := ih (by omega)
          let idx : Fin (2 * (m + 1)) := ⟨k + 2, by omega⟩
          have hidxv : idx.val = k + 2 := rfl
          have hne0 : idx ≠ i0 := fun h ↦ by have := congrArg Fin.val h; omega
          have hne1 : idx ≠ i1 := fun h ↦ by have := congrArg Fin.val h; omega
          let c0 : ℝ := -B idx i1 / a
          let E0 := shearMatrix idx i0 c0
          let B₁ := E0 * B * E0ᵀ
          have hB₁_ent : ∀ i j, B₁ i j = B i j + (if i = idx then c0 * B i0 j else 0) +
              (if j = idx then c0 * B i i0 else 0) := fun i j ↦
            shearMatrix_mul_mul_transpose hB idx i0 c0 i j
          have hB₁_skew : ∀ i j, B₁ j i = -B₁ i j := fun i j ↦ by
            rw [hB₁_ent j i, hB₁_ent i j, hB i j, hB i0 i, hB i0 j]; split_ifs <;> ring
          have hB₁_01 : B₁ i0 i1 = a := by
            rw [hB₁_ent]; simp only [hne0.symm, hne1.symm, ↓reduceIte, add_zero, hBa]
          have hB₁_idx1 : B₁ idx i1 = 0 := by
            rw [hB₁_ent]; simp only [↓reduceIte, hne1.symm, hBa, add_zero]
            have ha' : a ≠ 0 := ha_ne
            dsimp only [c0]; field_simp [ha']; ring
          let c1 : ℝ := B₁ idx i0 / a
          let E1 := shearMatrix idx i1 c1
          let B₂ := E1 * B₁ * E1ᵀ
          have hB₂_ent : ∀ i j, B₂ i j = B₁ i j + (if i = idx then c1 * B₁ i1 j else 0) +
              (if j = idx then c1 * B₁ i i1 else 0) := fun i j ↦
            shearMatrix_mul_mul_transpose hB₁_skew idx i1 c1 i j
          have hB₂_skew : ∀ i j, B₂ j i = -B₂ i j := fun i j ↦ by
            rw [hB₂_ent j i, hB₂_ent i j, hB₁_skew i j, hB₁_skew i1 i, hB₁_skew i1 j]
            split_ifs <;> ring
          have hB₂_01 : B₂ i0 i1 = a := by
            rw [hB₂_ent]; simp only [hne0.symm, hne1.symm, ↓reduceIte, add_zero, hB₁_01]
          have hB₂_det : B₂.det = A₁.det := by
            dsimp only [B₂, B₁, E1, E0]
            rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, det_shearMatrix hne1,
              one_mul, mul_one, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
              det_shearMatrix hne0, one_mul, mul_one, hBdet]
          have hB₂_pf : pfaffianSum B₂ = pfaffianSum A₁ := by
            dsimp only [B₂, B₁, E1, E0]
            rw [pfaffianSum_shear hB₁_skew hne1 c1, pfaffianSum_shear hB hne0 c0, hBpf]
          refine ⟨B₂, hB₂_skew, hB₂_01, hB₂_det, hB₂_pf, fun j hj2 hjk ↦ ?_⟩
          by_cases hjeq : j = idx
          · subst hjeq
            have h1idx : B₂ i1 idx = 0 := by
              rw [hB₂_ent]
              simp only [hne1.symm, ↓reduceIte, skew_diag_zero hB₁_skew i1, mul_zero, add_zero]
              rw [hB₁_skew idx i1, hB₁_idx1, neg_zero]
            have h0idx : B₂ i0 idx = 0 := by
              rw [hB₂_ent]
              simp only [hne0.symm, ↓reduceIte, add_zero, hB₁_01]
              have ha' : a ≠ 0 := ha_ne
              rw [hB₁_skew idx i0]; dsimp only [c1]; field_simp [ha']; ring
            exact ⟨h0idx, h1idx⟩
          · have hjlt : j.val < k + 2 := by
              have : j.val ≠ k + 2 := fun hv ↦ hjeq (Fin.ext hv); omega
            have hprev := hBzero j hj2 hjlt
            constructor
            · rw [hB₂_ent, hB₁_ent]
              simp only [hne0.symm, hjeq, ↓reduceIte, add_zero, hprev.1]
            · rw [hB₂_ent, hB₁_ent]
              simp only [hne1.symm, hjeq, ↓reduceIte, add_zero, hprev.2]
      obtain ⟨B, hB, _, hBdet, hBpf, hBzero⟩ := hstep (2 * m) le_rfl
      let B' : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ :=
        Matrix.of fun i j ↦ B ⟨i.val + 2, by omega⟩ ⟨j.val + 2, by omega⟩
      have hih := twPfaff_sq_eq_det B' (fun i j ↦ hB _ _)
      have hpfB := pfaffianSum_blockDiag hB (fun j hj ↦ (hBzero j hj j.is_lt).1)
      have hdetB := det_blockDiag_two hB (fun j hj ↦ (hBzero j hj j.is_lt).1)
        (fun j hj ↦ (hBzero j hj j.is_lt).2)
      have hpf_eq : twPfaff B = B i0 i1 * twPfaff B' := by
        rw [twPfaff_def, twPfaff_def, hpfB, pow_succ, Nat.factorial_succ, Nat.cast_mul]
        have hne1 : (2 : ℝ) ^ m ≠ 0 := by positivity
        have hne2 : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
        have hne3 : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
        dsimp only [B', i0, i1]; field_simp [hne1, hne2, hne3]
      have hsqB : (twPfaff B) ^ 2 = (twPfaff A) ^ 2 := by
        rw [twPfaff_def, twPfaff_def, div_pow, div_pow, hBpf, hpf1]
      rw [← hsqB, hpf_eq, mul_pow, hih, ← hdetB, hBdet, hdet1]

/-! ### Part 2: De Bruijn's Ordered-Chamber Determinant Identity -/

private def packEvenOdd {m : ℕ} (p : (Fin m → ℝ) × (Fin m → ℝ)) : Fin (2 * m) → ℝ :=
  fun i ↦ Sum.elim p.1 p.2 ((evenOddEquiv m).symm i)

private lemma packEvenOdd_even {m : ℕ} (u y : Fin m → ℝ) (k : Fin m) :
    packEvenOdd (u, y) ⟨2 * k.val, by omega⟩ = u k := by
  simp [packEvenOdd, evenOddEquiv, show (2 * k.val) % 2 = 0 by omega]

private lemma packEvenOdd_odd {m : ℕ} (u y : Fin m → ℝ) (k : Fin m) :
    packEvenOdd (u, y) ⟨2 * k.val + 1, by omega⟩ = y k := by
  simp only [packEvenOdd, evenOddEquiv, Equiv.coe_fn_symm_mk,
    show (2 * k.val + 1) % 2 ≠ 0 by omega, ↓reduceIte, Sum.elim_inr]
  congr 1; exact Fin.ext (by dsimp; omega)

private lemma measurePreserving_packEvenOdd (m : ℕ) :
    MeasurePreserving (packEvenOdd (m := m))
      ((volume : Measure (Fin m → ℝ)).prod (volume : Measure (Fin m → ℝ)))
      (volume : Measure (Fin (2 * m) → ℝ)) := by
  let toSum : (Fin m → ℝ) × (Fin m → ℝ) → (Fin m ⊕ Fin m → ℝ) := fun p ↦ Sum.elim p.1 p.2
  have hm : Measurable toSum := Measurable.of_eval fun x ↦ by
    cases x with
    | inl a => exact (measurable_pi_apply a).comp measurable_fst
    | inr b => exact (measurable_pi_apply b).comp measurable_snd
  have hmp1 : MeasurePreserving (fun f : Fin m ⊕ Fin m → ℝ ↦ fun i ↦ f ((evenOddEquiv m).symm i))
      (volume : Measure (Fin m ⊕ Fin m → ℝ)) (volume : Measure (Fin (2 * m) → ℝ)) := by
    simpa [show (MeasurableEquiv.piCongrLeft (fun _ : Fin (2 * m) ↦ ℝ) (evenOddEquiv m) :
        (Fin m ⊕ Fin m → ℝ) → (Fin (2 * m) → ℝ)) = fun f i ↦ f ((evenOddEquiv m).symm i) from
        funext fun _ ↦ funext fun _ ↦ by simp [MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft],
      volume_pi] using
      measurePreserving_piCongrLeft (fun _ : Fin (2 * m) ↦ (volume : Measure ℝ)) (evenOddEquiv m)
  refine hmp1.comp ⟨hm, Eq.symm <| Measure.pi_eq fun s hs ↦ ?_⟩
  change (Measure.map toSum _) _ = _
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs),
    show toSum ⁻¹' (Set.univ.pi s) =
      (Set.univ.pi (fun a ↦ s (Sum.inl a))) ×ˢ (Set.univ.pi (fun b ↦ s (Sum.inr b))) by
      ext ⟨f, g⟩; simp [toSum, Sum.forall],
    Measure.prod_prod, volume_pi_pi, volume_pi_pi, Fintype.prod_sum_type]

private lemma packEvenOdd_strictAnti_iff {m : ℕ} (S : Set ℝ) (u y : Fin m → ℝ) :
    (StrictAnti (packEvenOdd (u, y)) ∧ ∀ i, packEvenOdd (u, y) i ∈ S) ↔
      (StrictAnti y ∧ ∀ k, y k ∈ S) ∧
        ∀ k : Fin m, u k ∈ S ∩ if _ : k.val = 0 then Ioi (y k)
          else Ioo (y k) (y ⟨k.val - 1, by omega⟩) := by
  constructor
  · rintro ⟨hsa, hmem⟩
    refine ⟨⟨fun i j hij ↦ ?_,
        fun k ↦ by simpa [packEvenOdd_odd] using hmem ⟨2 * k.val + 1, by omega⟩⟩,
      fun k ↦ ⟨by simpa [packEvenOdd_even] using hmem ⟨2 * k.val, by omega⟩, ?_⟩⟩
    · have := hsa (show (⟨2 * i.val + 1, by omega⟩ : Fin (2 * m)) < ⟨2 * j.val + 1, by omega⟩ by
        simp only [Fin.lt_def]; omega)
      simpa [packEvenOdd_odd] using this
    · split_ifs with hk0
      · have := hsa (show (⟨2 * k.val, by omega⟩ : Fin (2 * m)) < ⟨2 * k.val + 1, by omega⟩ by
          simp only [Fin.lt_def]; omega)
        simpa [packEvenOdd_even, packEvenOdd_odd] using this
      · refine ⟨?_, ?_⟩
        · have := hsa (show (⟨2 * k.val, by omega⟩ : Fin (2 * m)) < ⟨2 * k.val + 1, by omega⟩ by
            simp only [Fin.lt_def]; omega)
          simpa [packEvenOdd_even, packEvenOdd_odd] using this
        · have h := hsa (show (⟨2 * (⟨k.val - 1, by omega⟩ : Fin m).val + 1, by omega⟩ :
              Fin (2 * m)) < ⟨2 * k.val, by omega⟩ by simp only [Fin.lt_def]; omega)
          rwa [packEvenOdd_even, packEvenOdd_odd] at h
  · rintro ⟨⟨hy_sa, hy_mem⟩, hu⟩
    have hadj : ∀ (n : ℕ) (hn : n + 1 < 2 * m),
        packEvenOdd (u, y) ⟨n + 1, hn⟩ < packEvenOdd (u, y) ⟨n, by omega⟩ := by
      intro n hn
      by_cases hev : n % 2 = 0
      · let k : Fin m := ⟨n / 2, by omega⟩
        rw [show (⟨n, by omega⟩ : Fin (2 * m)) = ⟨2 * k.val, by omega⟩ from
            Fin.ext (by dsimp [k]; omega),
          show (⟨n + 1, hn⟩ : Fin (2 * m)) = ⟨2 * k.val + 1, by omega⟩ from
            Fin.ext (by dsimp [k]; omega), packEvenOdd_even, packEvenOdd_odd]
        have huk := (hu k).2; split_ifs at huk <;> [exact huk; exact huk.1]
      · let k : Fin m := ⟨n / 2 + 1, by omega⟩
        rw [show (⟨n, by omega⟩ : Fin (2 * m)) = ⟨2 * (⟨k.val - 1, by omega⟩ : Fin m).val + 1,
            by omega⟩ from Fin.ext (by dsimp [k]; omega),
          show (⟨n + 1, hn⟩ : Fin (2 * m)) = ⟨2 * k.val, by omega⟩ from
            Fin.ext (by dsimp [k]; omega), packEvenOdd_even, packEvenOdd_odd]
        have huk := (hu k).2
        simp only [show ¬(k.val = 0) by dsimp [k]; omega, ↓reduceDIte] at huk; exact huk.2
    have hstep_sa : ∀ d : ℕ, ∀ i j : Fin (2 * m), j.val = i.val + d + 1 →
        packEvenOdd (u, y) j < packEvenOdd (u, y) i := by
      intro d; induction d with
      | zero =>
        intro i j hij
        rw [show j = ⟨i.val + 1, by omega⟩ from Fin.ext hij]
        exact hadj i.val (by omega)
      | succ d ih =>
        intro i j hij
        let mid : Fin (2 * m) := ⟨i.val + d + 1, by omega⟩
        have hmidv : mid.val = i.val + d + 1 := rfl
        have h1 : packEvenOdd (u, y) j < packEvenOdd (u, y) mid := by
          rw [show j = ⟨mid.val + 1, by omega⟩ from Fin.ext (by omega)]
          exact hadj mid.val (by omega)
        exact h1.trans (ih i mid hmidv)
    refine ⟨fun i j hij ↦ hstep_sa (j.val - i.val - 1) i j (by
      have : i.val < j.val := hij; omega), fun i ↦ ?_⟩
    by_cases hev : i.val % 2 = 0
    · let k : Fin m := ⟨i.val / 2, by omega⟩
      rw [show i = ⟨2 * k.val, by omega⟩ from Fin.ext (by dsimp [k]; omega), packEvenOdd_even]
      exact (hu k).1
    · let k : Fin m := ⟨i.val / 2, by omega⟩
      rw [show i = ⟨2 * k.val + 1, by omega⟩ from Fin.ext (by dsimp [k]; omega), packEvenOdd_odd]
      exact hy_mem k

private lemma strictAnti_eq_of_image_eq {m : ℕ} {f g : Fin m → ℝ}
    (hf : StrictAnti f) (hg : StrictAnti g) (himg : Finset.univ.image f = Finset.univ.image g) :
    f = g := by
  have hall : ∀ k : ℕ, (hk : k < m) → f ⟨k, hk⟩ = g ⟨k, hk⟩ := by
    intro k; induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp
        (himg ▸ Finset.mem_image_of_mem f (Finset.mem_univ _))
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (himg.symm ▸ Finset.mem_image_of_mem g
        (Finset.mem_univ _))
      have hjk : k ≤ j.val := by
        by_contra hlt; push Not at hlt
        have heq : f j = f ⟨k, hk⟩ := (ih j.val hlt j.is_lt).trans hj
        exact (Nat.ne_of_lt hlt) (congrArg Fin.val (hf.injective heq))
      have hik : k ≤ i.val := by
        by_contra hlt; push Not at hlt
        have heq : g i = g ⟨k, hk⟩ := (ih i.val hlt i.is_lt).symm.trans hi
        exact (Nat.ne_of_lt hlt) (congrArg Fin.val (hg.injective heq))
      have hle1 : f ⟨k, hk⟩ ≤ g ⟨k, hk⟩ := hj ▸ hg.antitone (Fin.le_def.mpr hjk)
      have hle2 : g ⟨k, hk⟩ ≤ f ⟨k, hk⟩ := hi ▸ hf.antitone (Fin.le_def.mpr hik)
      linarith
  exact funext fun i ↦ hall i.val i.is_lt

private lemma pfaffianSum_antisymmetrize {m : ℕ} (B : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ) :
    pfaffianSum B = pfaffianSum (Matrix.of fun a b ↦ (B a b - B b a) / 2) := by
  let A : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ := Matrix.of fun a b ↦ (B a b - B b a) / 2
  have hstep : ∀ r : ℕ, r ≤ m →
      ∑ σ : Equiv.Perm (Fin (2 * m)), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
        ∏ k : Fin m, (if k.val < r then A else B)
          (σ ⟨2 * k.val, by omega⟩) (σ ⟨2 * k.val + 1, by omega⟩) = pfaffianSum B := by
    intro r; induction r with
    | zero => intro _; simp [pfaffianSum_def]
    | succ r ih =>
      intro hr
      let k₀ : Fin m := ⟨r, by omega⟩
      let sw : Equiv.Perm (Fin (2 * m)) :=
        Equiv.swap ⟨2 * k₀.val, by omega⟩ ⟨2 * k₀.val + 1, by omega⟩
      have hsw_sign : ((Equiv.Perm.sign sw : ℤ) : ℝ) = -1 := by
        rw [Equiv.Perm.sign_swap (by simp [Fin.ext_iff])]; simp
      let Mold (k : Fin m) := if k.val < r then A else B
      let Mnew (k : Fin m) := if k.val < r + 1 then A else B
      have hflip : ∑ σ : Equiv.Perm (Fin (2 * m)), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
          ∏ k : Fin m, Mold k (σ ⟨2 * k.val, by omega⟩) (σ ⟨2 * k.val + 1, by omega⟩) =
          ∑ σ : Equiv.Perm (Fin (2 * m)), -((Equiv.Perm.sign σ : ℤ) : ℝ) *
            ((∏ k ∈ Finset.univ.erase k₀,
              Mold k (σ ⟨2 * k.val, by omega⟩) (σ ⟨2 * k.val + 1, by omega⟩)) *
              B (σ ⟨2 * k₀.val + 1, by omega⟩) (σ ⟨2 * k₀.val, by omega⟩)) := by
        refine Fintype.sum_equiv (Equiv.mulRight sw) _ _ fun σ ↦ ?_
        have hsign : ((Equiv.Perm.sign (σ * sw) : ℤ) : ℝ) = -((Equiv.Perm.sign σ : ℤ) : ℝ) := by
          rw [map_mul, Units.val_mul, Int.cast_mul, hsw_sign]; ring
        change ((Equiv.Perm.sign σ : ℤ) : ℝ) *
            ∏ k : Fin m, Mold k (σ ⟨2 * k.val, by omega⟩) (σ ⟨2 * k.val + 1, by omega⟩) =
          -((Equiv.Perm.sign (σ * sw) : ℤ) : ℝ) *
            ((∏ k ∈ Finset.univ.erase k₀,
              Mold k ((σ * sw) ⟨2 * k.val, by omega⟩) ((σ * sw) ⟨2 * k.val + 1, by omega⟩)) *
              B ((σ * sw) ⟨2 * k₀.val + 1, by omega⟩) ((σ * sw) ⟨2 * k₀.val, by omega⟩))
        rw [hsign, neg_neg, ← Finset.prod_erase_mul _ _ (Finset.mem_univ k₀)]
        congr 1; congr 1
        · refine Finset.prod_congr rfl fun k hk ↦ ?_
          have hkne : k.val ≠ k₀.val := fun hv ↦ (Finset.mem_erase.mp hk).1 (Fin.ext hv)
          simp only [Equiv.Perm.mul_apply, sw]
          rw [Equiv.swap_apply_of_ne_of_ne (by simp [Fin.ext_iff]; omega)
              (by simp [Fin.ext_iff]; omega),
            Equiv.swap_apply_of_ne_of_ne (by simp [Fin.ext_iff]; omega)
              (by simp [Fin.ext_iff]; omega)]
        · simp [Equiv.Perm.mul_apply, sw, Mold, k₀]
      have havg : (2 : ℝ) * (∑ σ : Equiv.Perm (Fin (2 * m)), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
          ∏ k : Fin m, Mnew k (σ ⟨2 * k.val, by omega⟩) (σ ⟨2 * k.val + 1, by omega⟩)) =
          (∑ σ : Equiv.Perm (Fin (2 * m)), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
            ∏ k : Fin m, Mold k (σ ⟨2 * k.val, by omega⟩) (σ ⟨2 * k.val + 1, by omega⟩)) +
          (∑ σ : Equiv.Perm (Fin (2 * m)), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
            ∏ k : Fin m, Mold k (σ ⟨2 * k.val, by omega⟩) (σ ⟨2 * k.val + 1, by omega⟩)) := by
        nth_rw 2 [hflip]
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun σ _ ↦ ?_
        rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ k₀),
          ← Finset.prod_erase_mul _ _ (Finset.mem_univ k₀)]
        have hpeq : ∏ k ∈ Finset.univ.erase k₀,
            Mnew k (σ ⟨2 * k.val, by omega⟩) (σ ⟨2 * k.val + 1, by omega⟩) =
            ∏ k ∈ Finset.univ.erase k₀,
              Mold k (σ ⟨2 * k.val, by omega⟩) (σ ⟨2 * k.val + 1, by omega⟩) :=
          Finset.prod_congr rfl fun k hk ↦ by
            have hkne : k.val ≠ r := fun hv ↦ (Finset.mem_erase.mp hk).1 (Fin.ext hv)
            dsimp only [Mnew, Mold]
            rw [if_congr (show k.val < r + 1 ↔ k.val < r by omega) rfl rfl]
        rw [hpeq]
        simp only [Mnew, Mold, k₀, Nat.lt_succ_self, ↓reduceIte, lt_irrefl, A, Matrix.of_apply]
        ring
      linarith [ih (by omega)]
  have h := hstep m le_rfl
  rw [pfaffianSum_def]
  exact h.symm.trans (Finset.sum_congr rfl fun σ _ ↦ congrArg _ (Finset.prod_congr rfl fun k _ ↦ by
    simp [A, k.is_lt]))

private lemma setIntegral_skewSign_eq_half_sub {S : Set ℝ} (hS : MeasurableSet S)
    {f g : ℝ → ℝ} (hf : Integrable f volume) (hg : Integrable g volume) :
    ∫ x in S, ∫ y in S, f x * g y * skewSign (x - y) =
      ((∫ y in S, (∫ x in S ∩ Ioi y, f x) * g y) -
        (∫ y in S, (∫ x in S ∩ Ioi y, g x) * f y)) / 2 := by
  have hprod_int : Integrable (fun p : ℝ × ℝ ↦ f p.1 * g p.2)
      ((volume.restrict S).prod (volume.restrict S)) :=
    hf.integrableOn.mul_prod hg.integrableOn
  have h1_int : Integrable (fun p : ℝ × ℝ ↦ if p.2 < p.1 then f p.1 * g p.2 else 0)
      ((volume.restrict S).prod (volume.restrict S)) :=
    hprod_int.norm.mono'
      ((hprod_int.aestronglyMeasurable.indicator
        (measurableSet_lt measurable_snd measurable_fst)).congr
        (Eventually.of_forall fun p ↦ by simp [Set.indicator, Set.mem_ofPred_eq]))
      (Eventually.of_forall fun p ↦ by
        by_cases h : p.2 < p.1
        · simp only [h, ↓reduceIte, le_refl]
        · simp only [h, ↓reduceIte, norm_zero, norm_nonneg])
  have h2_int : Integrable (fun p : ℝ × ℝ ↦ if p.1 < p.2 then f p.1 * g p.2 else 0)
      ((volume.restrict S).prod (volume.restrict S)) :=
    hprod_int.norm.mono'
      ((hprod_int.aestronglyMeasurable.indicator
        (measurableSet_lt measurable_fst measurable_snd)).congr
        (Eventually.of_forall fun p ↦ by simp [Set.indicator, Set.mem_ofPred_eq]))
      (Eventually.of_forall fun p ↦ by
        by_cases h : p.1 < p.2
        · simp only [h, ↓reduceIte, le_refl]
        · simp only [h, ↓reduceIte, norm_zero, norm_nonneg])
  have hpt : ∀ p : ℝ × ℝ, f p.1 * g p.2 * skewSign (p.1 - p.2) =
      ((if p.2 < p.1 then f p.1 * g p.2 else 0) -
        (if p.1 < p.2 then f p.1 * g p.2 else 0)) / 2 := fun ⟨x, y⟩ ↦ by
    rw [skewSign_def]; split_ifs <;> linarith
  have hsgn_int : Integrable (fun p : ℝ × ℝ ↦ f p.1 * g p.2 * skewSign (p.1 - p.2))
      ((volume.restrict S).prod (volume.restrict S)) := by
    simp_rw [hpt]; exact (h1_int.sub h2_int).div_const 2
  have hI1 : ∫ p : ℝ × ℝ, (if p.2 < p.1 then f p.1 * g p.2 else 0)
      ∂((volume.restrict S).prod (volume.restrict S)) =
      ∫ y in S, (∫ x in S ∩ Ioi y, f x) * g y := by
    rw [integral_prod_symm _ h1_int]
    refine setIntegral_congr_fun hS fun y _ ↦ ?_
    calc ∫ x in S, (if y < x then f x * g y else 0)
        = ∫ x in S, (Ioi y).indicator (fun x ↦ f x * g y) x :=
          setIntegral_congr_fun hS fun x _ ↦ by by_cases hxy : y < x <;> simp [Set.indicator, hxy]
      _ = ∫ x in S ∩ Ioi y, f x * g y := setIntegral_indicator measurableSet_Ioi
      _ = (∫ x in S ∩ Ioi y, f x) * g y := integral_mul_const _ _
  have hI2 : ∫ p : ℝ × ℝ, (if p.1 < p.2 then f p.1 * g p.2 else 0)
      ∂((volume.restrict S).prod (volume.restrict S)) =
      ∫ y in S, (∫ x in S ∩ Ioi y, g x) * f y := by
    rw [integral_prod _ h2_int]
    refine setIntegral_congr_fun hS fun x _ ↦ ?_
    calc ∫ y in S, (if x < y then f x * g y else 0)
        = ∫ y in S, (Ioi x).indicator (fun y ↦ g y * f x) y :=
          setIntegral_congr_fun hS fun y _ ↦ by
            by_cases hxy : x < y <;> simp [Set.indicator, hxy, mul_comm]
      _ = ∫ y in S ∩ Ioi x, g y * f x := setIntegral_indicator measurableSet_Ioi
      _ = (∫ y in S ∩ Ioi x, g y) * f x := integral_mul_const _ _
  rw [← integral_prod _ hsgn_int]
  simp_rw [hpt]; rw [integral_div, integral_sub h1_int h2_int, hI1, hI2]

private lemma setIntegral_symm_eq_factorial_mul_strictAnti {m : ℕ} {S : Set ℝ}
    (hS : MeasurableSet S) {Dfun : (Fin m → ℝ) → ℝ}
    (hDint : IntegrableOn Dfun (Set.univ.pi fun _ : Fin m ↦ S) volume)
    (hDsymm : ∀ (τ : Equiv.Perm (Fin m)) (y : Fin m → ℝ), Dfun (y ∘ τ) = Dfun y) :
    ∫ y in Set.univ.pi (fun _ : Fin m ↦ S), Dfun y ∂volume =
      (m.factorial : ℝ) * ∫ y in {y : Fin m → ℝ | StrictAnti y ∧ ∀ k, y k ∈ S}, Dfun y ∂volume := by
  let D1 : Set (Fin m → ℝ) := {y | StrictAnti y ∧ ∀ k, y k ∈ S}
  have hD1 : MeasurableSet D1 := by
    rw [show D1 = goeOrderedChamber m ∩ Set.univ.pi (fun _ : Fin m ↦ S) by
      ext y; simp [D1, goeOrderedChamber_def]]
    exact (measurableSet_goeOrderedChamber m).inter (MeasurableSet.univ_pi fun _ ↦ hS)
  let cham : Equiv.Perm (Fin m) → Set (Fin m → ℝ) := fun τ ↦
    {y | StrictAnti (y ∘ τ) ∧ ∀ k, y k ∈ S}
  have hpre : ∀ τ : Equiv.Perm (Fin m), cham τ = (fun y : Fin m → ℝ ↦ y ∘ τ) ⁻¹' D1 := fun τ ↦ by
    ext y; simp only [cham, D1, Set.mem_preimage, Set.mem_ofPred_eq, Function.comp_apply]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun k ↦ h2 (τ k)⟩,
      fun ⟨h1, h2⟩ ↦ ⟨h1, fun k ↦ by simpa using h2 (τ.symm k)⟩⟩
  have hcm : ∀ τ, MeasurableSet (cham τ) := fun τ ↦ by
    rw [hpre τ]
    exact hD1.preimage (Measurable.of_eval fun i ↦ measurable_pi_apply (τ i))
  have hdisj : Pairwise fun τ₁ τ₂ : Equiv.Perm (Fin m) ↦ Disjoint (cham τ₁) (cham τ₂) := by
    intro τ₁ τ₂ hne; rw [Set.disjoint_left]; intro y hy1 hy2
    have himg : Finset.univ.image (y ∘ τ₁) = Finset.univ.image (y ∘ τ₂) := by
      ext r; simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply]
      exact ⟨fun ⟨i, hi⟩ ↦ ⟨τ₂.symm (τ₁ i), by simpa using hi⟩,
        fun ⟨i, hi⟩ ↦ ⟨τ₁.symm (τ₂ i), by simpa using hi⟩⟩
    have heq := strictAnti_eq_of_image_eq hy1.1 hy2.1 himg
    exact hne (Equiv.ext fun i ↦ by
      have h1 : y (τ₁ i) = y (τ₂ i) := congrFun heq i
      have h3 : i = τ₁.symm (τ₂ i) :=
        hy1.1.injective (show (y ∘ τ₁) i = (y ∘ τ₁) (τ₁.symm (τ₂ i)) by simp [h1])
      exact (Equiv.eq_symm_apply τ₁).mp h3)
  have hcov : (⋃ τ ∈ (Finset.univ : Finset (Equiv.Perm (Fin m))), cham τ) =ᵐ[volume]
      (Set.univ.pi (fun _ : Fin m ↦ S)) := by
    have hsub : (⋃ τ ∈ (Finset.univ : Finset (Equiv.Perm (Fin m))), cham τ) ⊆
        Set.univ.pi (fun _ : Fin m ↦ S) := by
      intro y hy; simp only [Set.mem_iUnion, Finset.mem_univ] at hy
      obtain ⟨τ, _, hS'⟩ := hy; intro k _; exact hS'.2 k
    have hdiff_sub : (Set.univ.pi (fun _ : Fin m ↦ S)) \
        (⋃ τ ∈ (Finset.univ : Finset (Equiv.Perm (Fin m))), cham τ) ⊆
        ⋃ i : Fin m, ⋃ j : Fin m, ⋃ (_ : i ≠ j), {y : Fin m → ℝ | y i = y j} := by
      intro y ⟨hyS, hnot⟩; by_contra hdistinct
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists] at hdistinct
      have hinj : Function.Injective y := fun i j hij ↦ by
        by_contra hne; exact hdistinct i j hne hij
      let τ := Tuple.sortDesc y
      exact hnot (Set.mem_iUnion.mpr ⟨τ, Set.mem_iUnion.mpr ⟨Finset.mem_univ _,
        ⟨(Tuple.antitone_sortDesc y).strictAnti_of_injective (hinj.comp τ.injective),
          fun k ↦ hyS k (Set.mem_univ k)⟩⟩⟩)
    have hnull : volume (⋃ i : Fin m, ⋃ j : Fin m, ⋃ (_ : i ≠ j),
        {y : Fin m → ℝ | y i = y j}) = 0 := by
      refine measure_iUnion_null fun i ↦ measure_iUnion_null fun j ↦
        measure_iUnion_null fun hij ↦ ?_
      have hlin : {y : Fin m → ℝ | y i = y j} =
          (LinearMap.ker (LinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) i -
            LinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) j) : Set (Fin m → ℝ)) := by
        ext y; simp [sub_eq_zero]
      rw [hlin]
      refine Measure.addHaar_submodule volume _ (fun htop ↦ ?_)
      have hmem : (Pi.single i (1 : ℝ) : Fin m → ℝ) ∈
          LinearMap.ker (LinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) i -
            LinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) j) := by rw [htop]; trivial
      simp [LinearMap.mem_ker, hij.symm] at hmem
    exact Filter.EventuallyEqSet.symm (ae_eq_set.mpr
      ⟨measure_mono_null hdiff_sub hnull,
        measure_mono_null (Set.sdiff_eq_empty.mpr hsub).subset measure_empty⟩)
  rw [← setIntegral_congr_set hcov,
    integral_biUnion_finset Finset.univ (fun τ _ ↦ hcm τ)
      (fun τ₁ _ τ₂ _ hne ↦ hdisj hne) (fun τ _ ↦ hDint.mono_set fun y hy k _ ↦ hy.2 k)]
  have hterm : ∀ τ : Equiv.Perm (Fin m), ∫ y in cham τ, Dfun y ∂volume =
      ∫ y in D1, Dfun y ∂volume := fun τ ↦ by
    let eτ := MeasurableEquiv.piCongrLeft (fun _ : Fin m ↦ ℝ) τ.symm
    have heτ_apply : ∀ y : Fin m → ℝ, eτ y = y ∘ τ := fun y ↦
      funext fun i ↦ by simp [eτ, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]
    have hmp : MeasurePreserving eτ volume volume := by
      simpa [volume_pi] using
        measurePreserving_piCongrLeft (fun _ : Fin m ↦ (volume : Measure ℝ)) τ.symm
    rw [← integral_indicator (hcm τ), ← integral_indicator hD1,
      ← hmp.integral_comp eτ.measurableEmbedding (D1.indicator Dfun)]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    dsimp only
    rw [hpre τ, heτ_apply y]
    by_cases hy : y ∘ τ ∈ D1 <;> simp [hy, hDsymm τ y]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul]; rfl

private lemma integral_det_even_slice {m : ℕ} {S : Set ℝ} (hS : MeasurableSet S)
    {φ : Fin (2 * m) → ℝ → ℝ} (hφ : ∀ a, Integrable (φ a) volume)
    {y : Fin m → ℝ} (hy : StrictAnti y ∧ ∀ k, y k ∈ S) :
    let F : Fin (2 * m) → ℝ → ℝ := fun a t ↦ ∫ x in S ∩ Ioi t, φ a x
    let U : Fin m → Set ℝ := fun k ↦
      S ∩ if _ : k.val = 0 then Ioi (y k) else Ioo (y k) (y ⟨k.val - 1, by omega⟩)
    ∫ u in Set.univ.pi U,
        (Matrix.of fun a b : Fin (2 * m) ↦ φ a (packEvenOdd (u, y) b)).det ∂volume =
      (Matrix.of fun a b : Fin (2 * m) ↦
        if b.val % 2 = 0 then F a (y ⟨b.val / 2, by omega⟩)
        else φ a (y ⟨b.val / 2, by omega⟩)).det := by
  intro F U
  have hexp : ∀ u : Fin m → ℝ,
      (Matrix.of fun a b : Fin (2 * m) ↦ φ a (packEvenOdd (u, y) b)).det =
      ∑ σ : Equiv.Perm (Fin (2 * m)),
        (((Equiv.Perm.sign σ : ℤ) : ℝ) *
          ∏ k : Fin m, φ (σ ⟨2 * k.val + 1, by omega⟩) (y k)) *
          ∏ k : Fin m, φ (σ ⟨2 * k.val, by omega⟩) (u k) := fun u ↦ by
    rw [Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    simp only [Matrix.of_apply, Units.smul_def, zsmul_eq_mul]
    rw [← (evenOddEquiv m).prod_comp (fun b ↦ φ (σ b) (packEvenOdd (u, y) b)),
      Fintype.prod_sum_type]
    simp only [evenOddEquiv, Equiv.coe_fn_mk, Sum.elim_inl, Sum.elim_inr,
      packEvenOdd_even, packEvenOdd_odd]; ring
  simp_rw [hexp]
  rw [volume_pi, Measure.restrict_pi_pi]
  rw [integral_finsetSum _ fun σ _ ↦
    (Integrable.fintype_prod (f := fun k : Fin m ↦ φ (σ ⟨2 * k.val, by omega⟩))
      (μ := fun k ↦ volume.restrict (U k)) fun k ↦ (hφ _).integrableOn).const_mul _]
  have hdet_M0 :
      ∑ σ : Equiv.Perm (Fin (2 * m)), ∫ u : Fin m → ℝ,
        (((Equiv.Perm.sign σ : ℤ) : ℝ) *
          ∏ k : Fin m, φ (σ ⟨2 * k.val + 1, by omega⟩) (y k)) *
          ∏ k : Fin m, φ (σ ⟨2 * k.val, by omega⟩) (u k)
        ∂Measure.pi (fun k ↦ volume.restrict (U k)) =
      (Matrix.of fun a b : Fin (2 * m) ↦
        if b.val % 2 = 0 then ∫ w in U ⟨b.val / 2, by omega⟩, φ a w
        else φ a (y ⟨b.val / 2, by omega⟩)).det := by
    rw [Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [integral_const_mul, integral_fintype_prod_eq_prod, Units.smul_def, zsmul_eq_mul]
    simp only [Matrix.of_apply]
    rw [← (evenOddEquiv m).prod_comp, Fintype.prod_sum_type]
    simp only [evenOddEquiv, Equiv.coe_fn_mk, Sum.elim_inl, Sum.elim_inr,
      show ∀ k : Fin m, (2 * k.val) % 2 = 0 by intro k; omega,
      show ∀ k : Fin m, ¬((2 * k.val + 1) % 2 = 0) by intro k; omega, ↓reduceIte]
    have h1 : ∀ k : Fin m, (⟨(2 * k.val) / 2, by omega⟩ : Fin m) = k :=
      fun k ↦ Fin.ext (by dsimp; omega)
    have h2 : ∀ k : Fin m, (⟨(2 * k.val + 1) / 2, by omega⟩ : Fin m) = k :=
      fun k ↦ Fin.ext (by dsimp; omega)
    simp_rw [h1, h2]; ring
  rw [hdet_M0]
  let M1 : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ := Matrix.of fun a b ↦
    if b.val % 2 = 0 then F a (y ⟨b.val / 2, by omega⟩)
    else φ a (y ⟨b.val / 2, by omega⟩)
  let T : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ := Matrix.of fun c b ↦
    if c = b then 1
    else if b.val % 2 = 0 ∧ 2 ≤ b.val ∧ c.val + 2 = b.val then -1 else 0
  have hT_det : T.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular fun c b hbc ↦ by
      simp only [T, Matrix.of_apply]
      have hlt : b.val < c.val := hbc
      have hne : c ≠ b := Fin.ne_of_gt hbc
      simp only [hne, show ¬(b.val % 2 = 0 ∧ 2 ≤ b.val ∧ c.val + 2 = b.val) by omega, ↓reduceIte]]
    exact Finset.prod_eq_one fun b _ ↦ by simp [T]
  have hU_eq : ∀ a : Fin (2 * m), ∀ k : Fin m,
      ∫ w in U k, φ a w =
        if h : k.val = 0 then F a (y k)
        else F a (y k) - F a (y ⟨k.val - 1, by omega⟩) := fun a k ↦ by
    dsimp only [U, F]; split_ifs with hk0
    · rfl
    · have hlt : y k < y ⟨k.val - 1, by omega⟩ :=
        hy.1 (show (⟨k.val - 1, by omega⟩ : Fin m) < k by simp only [Fin.lt_def]; omega)
      have hdisj : Disjoint (S ∩ Ioo (y k) (y ⟨k.val - 1, by omega⟩))
          (S ∩ Ici (y ⟨k.val - 1, by omega⟩)) :=
        Set.disjoint_left.mpr fun w hw1 hw2 ↦ not_le.mpr hw1.2.2 hw2.2
      have hunion : (S ∩ Ioo (y k) (y ⟨k.val - 1, by omega⟩)) ∪
          (S ∩ Ici (y ⟨k.val - 1, by omega⟩)) = S ∩ Ioi (y k) := by
        ext w; simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_Ioo, Set.mem_Ici, Set.mem_Ioi]
        constructor
        · rintro (⟨h1, h2, _⟩ | ⟨h1, h2⟩) <;> [exact ⟨h1, h2⟩; exact ⟨h1, lt_of_lt_of_le hlt h2⟩]
        · rintro ⟨h1, h2⟩; by_cases hw : w < y ⟨k.val - 1, by omega⟩
          · exact Or.inl ⟨h1, h2, hw⟩
          · exact Or.inr ⟨h1, not_lt.mp hw⟩
      have hadd := setIntegral_union hdisj (hS.inter measurableSet_Ici)
        (hφ a).integrableOn (hφ a).integrableOn
      have hae : (S ∩ Ioi (y ⟨k.val - 1, by omega⟩) : Set ℝ) =ᵐ[volume]
          S ∩ Ici (y ⟨k.val - 1, by omega⟩) :=
        Filter.EventuallyEqSet.inter EventuallyEqSet.rfl Ioi_ae_eq_Ici
      rw [hunion, ← setIntegral_congr_set hae] at hadd
      linarith
  have hM0_eq : (Matrix.of fun a b : Fin (2 * m) ↦
      if b.val % 2 = 0 then ∫ w in U ⟨b.val / 2, by omega⟩, φ a w
      else φ a (y ⟨b.val / 2, by omega⟩)) = M1 * T := by
    ext a b; rw [Matrix.mul_apply, Matrix.of_apply]
    by_cases hb : b.val % 2 = 0
    · simp only [hb, ↓reduceIte, hU_eq a ⟨b.val / 2, by omega⟩]
      split_ifs with hdiv0
      · have hb0 : b.val = 0 := by omega
        rw [Finset.sum_eq_single b (fun c _ hcb ↦ by simp [T, hcb, hb0])
            (fun h ↦ absurd (Finset.mem_univ b) h)]
        simp [T, M1, hb]
      · have hb0 : b.val ≠ 0 := by omega
        let b' : Fin (2 * m) := ⟨b.val - 2, by omega⟩
        have hbb' : b' ≠ b := by simp [b', Fin.ext_iff]; omega
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ b),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hbb', Finset.mem_univ b'⟩)]
        have hrest : ∑ c ∈ (Finset.univ.erase b).erase b', M1 a c * T c b = 0 :=
          Finset.sum_eq_zero fun c hc ↦ by
            have hc1 : c ≠ b' := (Finset.mem_erase.mp hc).1
            have hc2 : c ≠ b := (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).1
            simp [T, hc2, show c.val + 2 ≠ b.val from fun hv ↦ hc1 (Fin.ext (by dsimp [b']; omega))]
        rw [hrest, add_zero]
        have hTbb : T b b = 1 := by simp [T]
        have hTb' : T b' b = -1 := by
          simp only [T, Matrix.of_apply, hbb', ↓reduceIte, hb, true_and,
            show 2 ≤ b.val ∧ b'.val + 2 = b.val by dsimp [b']; omega]
        have hb'div : (⟨b'.val / 2, by omega⟩ : Fin m) =
            ⟨(⟨b.val / 2, by omega⟩ : Fin m).val - 1, by omega⟩ :=
          Fin.ext (by dsimp [b']; omega)
        rw [hTbb, hTb']
        simp only [M1, Matrix.of_apply, hb, show b'.val % 2 = 0 by dsimp [b']; omega,
          ↓reduceIte, hb'div]; ring
    · simp only [hb, ↓reduceIte]
      rw [Finset.sum_eq_single b (fun c _ hcb ↦ by simp [T, hcb, hb])
        (fun h ↦ absurd (Finset.mem_univ b) h)]
      simp [T, M1, hb]
  rw [hM0_eq, Matrix.det_mul, hT_det, mul_one]

private lemma integral_Dfun_strictAnti_eq_pfaffianSum {m : ℕ} {S : Set ℝ} (hS : MeasurableSet S)
    (F φ : Fin (2 * m) → ℝ → ℝ)
    (hF_int : ∀ a b, Integrable (fun y : ℝ ↦ F a y * φ b y) (volume.restrict S)) :
    let Dfun : (Fin m → ℝ) → ℝ := fun y ↦
      (Matrix.of fun a b : Fin (2 * m) ↦
        if b.val % 2 = 0 then F a (y ⟨b.val / 2, by omega⟩)
        else φ a (y ⟨b.val / 2, by omega⟩)).det
    (m.factorial : ℝ) * ∫ y in {y : Fin m → ℝ | StrictAnti y ∧ ∀ k, y k ∈ S}, Dfun y ∂volume =
      pfaffianSum (Matrix.of fun a b : Fin (2 * m) ↦ ∫ y in S, F a y * φ b y) := by
  intro Dfun
  have hDfun_exp : ∀ y : Fin m → ℝ, Dfun y =
      ∑ σ : Equiv.Perm (Fin (2 * m)), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
        ∏ k : Fin m, (F (σ ⟨2 * k.val, by omega⟩) (y k) *
          φ (σ ⟨2 * k.val + 1, by omega⟩) (y k)) := fun y ↦ by
    dsimp only [Dfun]; rw [Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [Units.smul_def, zsmul_eq_mul]
    simp only [Matrix.of_apply]
    rw [← (evenOddEquiv m).prod_comp, Fintype.prod_sum_type, Finset.prod_mul_distrib]
    congr 1; congr 1
    · refine Finset.prod_congr rfl fun k _ ↦ by
        simp only [evenOddEquiv, Equiv.coe_fn_mk, Sum.elim_inl,
          show (2 * k.val) % 2 = 0 by omega, ↓reduceIte]
        congr 2; exact Fin.ext (by dsimp; omega)
    · refine Finset.prod_congr rfl fun k _ ↦ by
        simp only [evenOddEquiv, Equiv.coe_fn_mk, Sum.elim_inr,
          show ¬((2 * k.val + 1) % 2 = 0) by omega, ↓reduceIte]
        congr 2; exact Fin.ext (by dsimp; omega)
  have hterm_int : ∀ σ : Equiv.Perm (Fin (2 * m)),
      Integrable (fun y : Fin m → ℝ ↦ ((Equiv.Perm.sign σ : ℤ) : ℝ) *
        ∏ k : Fin m, (F (σ ⟨2 * k.val, by omega⟩) (y k) *
          φ (σ ⟨2 * k.val + 1, by omega⟩) (y k)))
        (Measure.pi fun _ : Fin m ↦ volume.restrict S) := fun σ ↦
    (Integrable.fintype_prod (f := fun (k : Fin m) t ↦
        F (σ ⟨2 * k.val, by omega⟩) t * φ (σ ⟨2 * k.val + 1, by omega⟩) t)
      (μ := fun _ : Fin m ↦ volume.restrict S) fun k ↦ hF_int _ _).const_mul _
  have hDfun_int : IntegrableOn Dfun (Set.univ.pi fun _ : Fin m ↦ S) volume := by
    rw [funext hDfun_exp, IntegrableOn, volume_pi, Measure.restrict_pi_pi]
    exact integrable_finsetSum Finset.univ fun σ _ ↦ hterm_int σ
  have hDfun_symm : ∀ (τ : Equiv.Perm (Fin m)) (y : Fin m → ℝ), Dfun (y ∘ τ) = Dfun y := by
    intro τ y; dsimp only [Dfun]
    have hsub : (Matrix.of fun a b : Fin (2 * m) ↦
        if b.val % 2 = 0 then F a ((y ∘ τ) ⟨b.val / 2, by omega⟩)
        else φ a ((y ∘ τ) ⟨b.val / 2, by omega⟩)) =
        (Matrix.of fun a b : Fin (2 * m) ↦
          if b.val % 2 = 0 then F a (y ⟨b.val / 2, by omega⟩)
          else φ a (y ⟨b.val / 2, by omega⟩)).submatrix id (pairPerm τ) := by
      ext a b
      let k : Fin m := ⟨b.val / 2, by omega⟩
      by_cases hb : b.val % 2 = 0
      · have hbe : b = ⟨2 * k.val, by omega⟩ := Fin.ext (by dsimp [k]; omega)
        simp only [Matrix.submatrix_apply, id_eq, Matrix.of_apply, Function.comp_apply, hb,
          ↓reduceIte]
        rw [hbe, pairPerm_even]
        simp only [show (2 * (τ k).val) % 2 = 0 by omega, ↓reduceIte]
        rw [show (⟨(2 * k.val) / 2, by omega⟩ : Fin m) = k from Fin.ext (by dsimp; omega),
          show (⟨(2 * (τ k).val) / 2, by omega⟩ : Fin m) = τ k from Fin.ext (by dsimp; omega)]
      · have hbo : b = ⟨2 * k.val + 1, by omega⟩ := Fin.ext (by dsimp [k]; omega)
        simp only [Matrix.submatrix_apply, id_eq, Matrix.of_apply, Function.comp_apply, hb,
          ↓reduceIte]
        rw [hbo, pairPerm_odd]
        simp only [show ¬((2 * (τ k).val + 1) % 2 = 0) by omega, ↓reduceIte]
        rw [show (⟨(2 * k.val + 1) / 2, by omega⟩ : Fin m) = k from Fin.ext (by dsimp; omega),
          show (⟨(2 * (τ k).val + 1) / 2, by omega⟩ : Fin m) = τ k from Fin.ext (by dsimp; omega)]
    rw [hsub, Matrix.det_permute', sign_pairPerm]; simp
  rw [← setIntegral_symm_eq_factorial_mul_strictAnti hS hDfun_int hDfun_symm]
  simp_rw [hDfun_exp]
  rw [volume_pi, Measure.restrict_pi_pi, integral_finsetSum Finset.univ fun σ _ ↦ hterm_int σ,
    pfaffianSum_def]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  simp only [Matrix.of_apply]
  rw [integral_const_mul, integral_fintype_prod_eq_prod
    (f := fun (k : Fin m) t ↦ F (σ ⟨2 * k.val, by omega⟩) t *
      φ (σ ⟨2 * k.val + 1, by omega⟩) t)]

/-- **De Bruijn's Pfaffian integration identity**: for any `m : ℕ`, measurable set `S ⊆ ℝ`, and
integrable functions `φ : Fin (2 * m) → ℝ → ℝ`, the integral of `det [φ_a(x_b)]` over the
strictly decreasing chamber in `S^{2m}` equals `2^m * Pf(A_S)`. -/
theorem integral_det_strictAnti_eq_pfaffian {m : ℕ} {S : Set ℝ} (hS : MeasurableSet S)
    {φ : Fin (2 * m) → ℝ → ℝ} (hφ : ∀ a, Integrable (φ a) volume) :
    ∫ x in {x : Fin (2 * m) → ℝ | StrictAnti x ∧ ∀ i, x i ∈ S},
        (Matrix.of fun a b : Fin (2 * m) ↦ φ a (x b)).det ∂volume =
      (2 : ℝ) ^ m * twPfaff (Matrix.of fun a b : Fin (2 * m) ↦
        ∫ x in S, ∫ y in S, φ a x * φ b y * skewSign (x - y)) := by
  let D2 : Set (Fin (2 * m) → ℝ) := {x | StrictAnti x ∧ ∀ i, x i ∈ S}
  let D1 : Set (Fin m → ℝ) := {y | StrictAnti y ∧ ∀ k, y k ∈ S}
  have hD2 : MeasurableSet D2 := by
    rw [show D2 = goeOrderedChamber (2 * m) ∩ Set.univ.pi (fun _ : Fin (2 * m) ↦ S) by
      ext x; simp [D2, goeOrderedChamber_def]]
    exact (measurableSet_goeOrderedChamber (2 * m)).inter (MeasurableSet.univ_pi fun _ ↦ hS)
  have hD1 : MeasurableSet D1 := by
    rw [show D1 = goeOrderedChamber m ∩ Set.univ.pi (fun _ : Fin m ↦ S) by
      ext y; simp [D1, goeOrderedChamber_def]]
    exact (measurableSet_goeOrderedChamber m).inter (MeasurableSet.univ_pi fun _ ↦ hS)
  let F : Fin (2 * m) → ℝ → ℝ := fun a y ↦ ∫ x in S ∩ Ioi y, φ a x
  have hF_bd : ∀ a y, |F a y| ≤ ∫ x : ℝ, |φ a x| := fun a y ↦ by
    dsimp only [F]; rw [← Real.norm_eq_abs]
    calc ‖∫ x in S ∩ Ioi y, φ a x‖
        ≤ ∫ x in S ∩ Ioi y, ‖φ a x‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ x : ℝ, ‖φ a x‖ := setIntegral_le_integral (hφ a).norm (Eventually.of_forall fun _ ↦
          norm_nonneg _)
      _ = ∫ x : ℝ, |φ a x| := integral_congr_ae (Eventually.of_forall fun x ↦ Real.norm_eq_abs _)
  have hF_cont : ∀ a, Continuous (F a) := fun a ↦ by
    rw [continuous_iff_continuousAt]; intro y₀
    have hfun : F a = fun y ↦ ∫ x : ℝ, (S ∩ Ioi y).indicator (φ a) x := funext fun y ↦
      (integral_indicator (hS.inter measurableSet_Ioi)).symm
    rw [hfun]
    refine continuousAt_of_dominated (bound := fun x ↦ ‖φ a x‖)
      (Eventually.of_forall fun y ↦ (hφ a).aestronglyMeasurable.indicator
        (hS.inter measurableSet_Ioi))
      (Eventually.of_forall fun y ↦ Eventually.of_forall fun x ↦ by
        by_cases hx : x ∈ S ∩ Ioi y <;> simp [hx])
      (hφ a).norm ?_
    have hae : ∀ᵐ x : ℝ ∂volume, x ≠ y₀ := by rw [ae_iff]; simp
    filter_upwards [hae] with x hx
    rcases lt_or_gt_of_ne hx with hlt | hgt
    · refine tendsto_const_nhds.congr' (Filter.Eventually.mono (Ioi_mem_nhds hlt) fun y hy ↦ ?_)
      simp [Set.indicator, not_lt.mpr (le_of_lt hy), not_lt.mpr (le_of_lt hlt)]
    · refine tendsto_const_nhds.congr' (Filter.Eventually.mono (Iio_mem_nhds hgt) fun y hy ↦ ?_)
      by_cases hxS : x ∈ S <;> simp [Set.indicator, hxS, hy, hgt]
  have hF_int : ∀ a b, Integrable (fun y : ℝ ↦ F a y * φ b y) (volume.restrict S) := fun a b ↦
    ((hφ b).integrableOn.norm.const_mul (∫ x : ℝ, |φ a x|)).mono'
      ((hF_cont a).aestronglyMeasurable.mul (hφ b).integrableOn.aestronglyMeasurable)
      (Eventually.of_forall fun y ↦ by
        rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hF_bd a y) (abs_nonneg _))
  have hdet_int : Integrable (fun x : Fin (2 * m) → ℝ ↦
      (Matrix.of fun a b : Fin (2 * m) ↦ φ a (x b)).det) volume := by
    have hfun : (fun x : Fin (2 * m) → ℝ ↦ (Matrix.of fun a b : Fin (2 * m) ↦ φ a (x b)).det) =
        fun x ↦ ∑ σ : Equiv.Perm (Fin (2 * m)), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
          ∏ b : Fin (2 * m), φ (σ b) (x b) := funext fun x ↦ by
      rw [Matrix.det_apply]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_; rw [Units.smul_def, zsmul_eq_mul]; rfl
    rw [hfun, volume_pi]
    exact integrable_finsetSum _ fun σ _ ↦
      (Integrable.fintype_prod (f := fun b ↦ φ (σ b))
        (μ := fun _ ↦ (volume : Measure ℝ)) fun b ↦ hφ (σ b)).const_mul _
  let Dfun : (Fin m → ℝ) → ℝ := fun y ↦
    (Matrix.of fun a b : Fin (2 * m) ↦
      if b.val % 2 = 0 then F a (y ⟨b.val / 2, by omega⟩)
      else φ a (y ⟨b.val / 2, by omega⟩)).det
  have hstep1 : ∫ x in D2, (Matrix.of fun a b : Fin (2 * m) ↦ φ a (x b)).det ∂volume =
      ∫ y in D1, Dfun y ∂volume := by
    let ePack : ((Fin m → ℝ) × (Fin m → ℝ)) ≃ᵐ (Fin (2 * m) → ℝ) :=
      { toFun := packEvenOdd
        invFun := fun x ↦ (fun k ↦ x ⟨2 * k.val, by omega⟩, fun k ↦ x ⟨2 * k.val + 1, by omega⟩)
        left_inv := fun ⟨u, y⟩ ↦ Prod.ext (funext fun k ↦ packEvenOdd_even u y k)
          (funext fun k ↦ packEvenOdd_odd u y k)
        right_inv := fun x ↦ funext fun i ↦ by
          by_cases hi : i.val % 2 = 0
          · have h := packEvenOdd_even (fun k : Fin m ↦ x ⟨2 * k.val, by omega⟩)
              (fun k : Fin m ↦ x ⟨2 * k.val + 1, by omega⟩) ⟨i.val / 2, by omega⟩
            simpa only [show (⟨2 * (i.val / 2), by omega⟩ : Fin (2 * m)) = i from
              Fin.ext (by dsimp; omega)] using h
          · have h := packEvenOdd_odd (fun k : Fin m ↦ x ⟨2 * k.val, by omega⟩)
              (fun k : Fin m ↦ x ⟨2 * k.val + 1, by omega⟩) ⟨i.val / 2, by omega⟩
            simpa only [show (⟨2 * (i.val / 2) + 1, by omega⟩ : Fin (2 * m)) = i from
              Fin.ext (by dsimp; omega)] using h
        measurable_toFun := (measurePreserving_packEvenOdd m).measurable
        measurable_invFun := (Measurable.of_eval fun k ↦ measurable_pi_apply _).prodMk
          (Measurable.of_eval fun k ↦ measurable_pi_apply _) }
    rw [← integral_indicator hD2,
      ← (measurePreserving_packEvenOdd m).integral_comp ePack.measurableEmbedding]
    have hint_pack : Integrable (fun p : (Fin m → ℝ) × (Fin m → ℝ) ↦
        D2.indicator (fun x ↦ (Matrix.of fun a b : Fin (2 * m) ↦ φ a (x b)).det)
          (packEvenOdd p)) (volume.prod volume) :=
      ((measurePreserving_packEvenOdd m).integrable_comp_emb ePack.measurableEmbedding).mpr
        (hdet_int.indicator hD2)
    rw [integral_prod_symm _ hint_pack, ← integral_indicator hD1]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    by_cases hy : y ∈ D1
    · rw [Set.indicator_of_mem hy]
      let U : Fin m → Set ℝ := fun k ↦
        S ∩ if _ : k.val = 0 then Ioi (y k) else Ioo (y k) (y ⟨k.val - 1, by omega⟩)
      have hUm : ∀ k, MeasurableSet (U k) := fun k ↦ by
        dsimp only [U]; split_ifs
        · exact hS.inter measurableSet_Ioi
        · exact hS.inter measurableSet_Ioo
      have hind_u : ∀ u : Fin m → ℝ,
          D2.indicator (fun x ↦ (Matrix.of fun a b : Fin (2 * m) ↦ φ a (x b)).det)
            (packEvenOdd (u, y)) =
          (Set.univ.pi U).indicator
            (fun u ↦ (Matrix.of fun a b : Fin (2 * m) ↦ φ a (packEvenOdd (u, y) b)).det) u := by
        intro u; by_cases hu : u ∈ Set.univ.pi U
        · rw [Set.indicator_of_mem ((packEvenOdd_strictAnti_iff S u y).mpr
            ⟨hy, fun k ↦ hu k (Set.mem_univ k)⟩), Set.indicator_of_mem hu]
        · rw [Set.indicator_of_notMem (fun hm ↦ hu fun k _ ↦
            ((packEvenOdd_strictAnti_iff S u y).mp hm).2 k), Set.indicator_of_notMem hu]
      simp_rw [hind_u]
      rw [integral_indicator (MeasurableSet.univ_pi hUm)]
      exact integral_det_even_slice hS hφ hy
    · rw [Set.indicator_of_notMem hy]
      have hzero : ∀ u : Fin m → ℝ,
          D2.indicator (fun x ↦ (Matrix.of fun a b : Fin (2 * m) ↦ φ a (x b)).det)
            (packEvenOdd (u, y)) = 0 := fun u ↦
        Set.indicator_of_notMem (fun hm ↦ hy ((packEvenOdd_strictAnti_iff S u y).mp hm).1) _
      simp_rw [hzero]; exact integral_zero _ _
  let B : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ := Matrix.of fun a b ↦ ∫ y in S, F a y * φ b y
  have hB_anti : (Matrix.of fun a b : Fin (2 * m) ↦ (B a b - B b a) / 2) =
      Matrix.of fun a b : Fin (2 * m) ↦
        ∫ x in S, ∫ y in S, φ a x * φ b y * skewSign (x - y) := by
    ext a b; exact (setIntegral_skewSign_eq_half_sub hS (hφ a) (hφ b)).symm
  have hfac_ne : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have h2_ne : (2 : ℝ) ^ m ≠ 0 := by positivity
  have hpfB := integral_Dfun_strictAnti_eq_pfaffianSum hS F φ hF_int
  rw [hstep1, twPfaff_def, ← hB_anti, ← pfaffianSum_antisymmetrize B, ← hpfB]
  change ∫ y in D1, Dfun y ∂volume = (2 : ℝ) ^ m * ((m.factorial : ℝ) *
    (∫ y in D1, Dfun y ∂volume) / ((2 : ℝ) ^ m * (m.factorial : ℝ)))
  field_simp [hfac_ne, h2_ne]

/-- Skew-symmetry of the de Bruijn Gram integral `∫_S ∫_S f(x) g(y) skewSign(x - y)`. -/
theorem integral_skewSign_swap {S : Set ℝ} (hS : MeasurableSet S) {f g : ℝ → ℝ}
    (hf : Integrable f volume) (hg : Integrable g volume) :
    ∫ x in S, ∫ y in S, g x * f y * skewSign (x - y) =
      -(∫ x in S, ∫ y in S, f x * g y * skewSign (x - y)) := by
  rw [setIntegral_skewSign_eq_half_sub hS hg hf, setIntegral_skewSign_eq_half_sub hS hf hg]
  ring

end ProbabilityTheory
end
