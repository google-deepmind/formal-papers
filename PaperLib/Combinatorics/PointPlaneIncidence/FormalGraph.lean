/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.PointPlaneIncidence.SurfaceCovariance
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Truncated Formal Graph Expansion and Coordinate Normalization for Surfaces in `ℙ³`

This module provides the local power-series (truncated polynomial) machinery used in the
Pick–Berwald theorem on irreducible surfaces `V(g) ⊂ ℙ³(K)`:
1. `EqMod N` congruence on `K[x, y]` modulo total degree `> N`, `evalZ`, and Hensel existence
   and uniqueness (`exists_henselGraph`, `eqMod_of_evalZ_eqMod_zero`).
2. Coordinate normalization at a smooth point (`normMat`), scalar rescaling of `g`, and the
   unified shear transformation (`shearMat`, `shear_graph_eqMod`).
-/

open scoped Finset

namespace Projectivization

/-! ### 1. Congruence modulo total degree `> N` and Hensel graph -/

/-- Two bivariate polynomials agree modulo total degree `> N`. -/
@[expose] public def EqMod {K : Type*} [CommRing K] (N : ℕ)
    (p q : MvPolynomial (Fin 2) K) : Prop :=
  ∀ s : Fin 2 →₀ ℕ, s 0 + s 1 ≤ N → p.coeff s = q.coeff s

public lemma eqMod_refl {K : Type*} [CommRing K] (N : ℕ) (p : MvPolynomial (Fin 2) K) :
    EqMod N p p := fun _ _ ↦ rfl

public lemma eqMod_symm {K : Type*} [CommRing K] {N : ℕ} {p q : MvPolynomial (Fin 2) K}
    (h : EqMod N p q) : EqMod N q p := fun s hs ↦ (h s hs).symm

public lemma eqMod_trans {K : Type*} [CommRing K] {N : ℕ} {p q r : MvPolynomial (Fin 2) K}
    (h1 : EqMod N p q) (h2 : EqMod N q r) : EqMod N p r :=
  fun s hs ↦ (h1 s hs).trans (h2 s hs)

public lemma eqMod_mono {K : Type*} [CommRing K] {M N : ℕ} (hMN : M ≤ N)
    {p q : MvPolynomial (Fin 2) K} (h : EqMod N p q) : EqMod M p q :=
  fun s hs ↦ h s (by omega)

public lemma eqMod_add {K : Type*} [CommRing K] {N : ℕ}
    {p₁ p₂ q₁ q₂ : MvPolynomial (Fin 2) K}
    (hp : EqMod N p₁ p₂) (hq : EqMod N q₁ q₂) :
    EqMod N (p₁ + q₁) (p₂ + q₂) := fun s hs ↦ by
  simp only [AddMonoidAlgebra.coeff_add, add_apply, hp s hs, hq s hs]

public lemma eqMod_neg {K : Type*} [CommRing K] {N : ℕ} {p q : MvPolynomial (Fin 2) K}
    (h : EqMod N p q) : EqMod N (-p) (-q) := fun s hs ↦ by
  simp only [AddMonoidAlgebra.coeff_neg, neg_apply, h s hs]

public lemma eqMod_sub {K : Type*} [CommRing K] {N : ℕ}
    {p₁ p₂ q₁ q₂ : MvPolynomial (Fin 2) K}
    (hp : EqMod N p₁ p₂) (hq : EqMod N q₁ q₂) : EqMod N (p₁ - q₁) (p₂ - q₂) := by
  rw [sub_eq_add_neg, sub_eq_add_neg]
  exact eqMod_add hp (eqMod_neg hq)

public lemma eqMod_sub_zero_iff {K : Type*} [CommRing K] {N : ℕ} {p q : MvPolynomial (Fin 2) K} :
    EqMod N (p - q) 0 ↔ EqMod N p q := by
  constructor
  · intro h s hs
    have h0 := h s hs
    simp only [sub_eq_add_neg, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_neg,
      add_apply, neg_apply, AddMonoidAlgebra.coeff_zero, zero_apply] at h0
    exact sub_eq_zero.mp (by simpa [sub_eq_add_neg] using h0)
  · intro h s hs
    have h0 := h s hs
    simp only [sub_eq_add_neg, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_neg,
      add_apply, neg_apply, AddMonoidAlgebra.coeff_zero, zero_apply, h0,
      add_neg_cancel]

public lemma eqMod_mul {K : Type*} [CommRing K] {N : ℕ}
    {p₁ p₂ q₁ q₂ : MvPolynomial (Fin 2) K}
    (hp : EqMod N p₁ p₂) (hq : EqMod N q₁ q₂) : EqMod N (p₁ * q₁) (p₂ * q₂) := by
  classical
  intro s hs
  rw [MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  have hsum : x.1 + x.2 = s := Finset.mem_antidiagonal.mp hx
  have h0 : x.1 0 + x.2 0 = s 0 := by rw [← hsum, add_apply]
  have h1 : x.1 1 + x.2 1 = s 1 := by rw [← hsum, add_apply]
  rw [hp x.1 (by omega), hq x.2 (by omega)]

public lemma eqMod_pow {K : Type*} [CommRing K] {N : ℕ} {p q : MvPolynomial (Fin 2) K}
    (h : EqMod N p q) (k : ℕ) : EqMod N (p ^ k) (q ^ k) := by
  induction k with
  | zero => exact eqMod_refl N 1
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact eqMod_mul ih h

public lemma eqMod_mul_of_low {K : Type*} [CommRing K] {a b : ℕ}
    {p q : MvPolynomial (Fin 2) K} (hp : EqMod a p 0) (hq : EqMod b q 0) :
    EqMod (a + b + 1) (p * q) 0 := by
  classical
  intro s hs
  rw [MvPolynomial.coeff_mul]
  simp only [AddMonoidAlgebra.coeff_zero, zero_apply]
  refine Finset.sum_eq_zero fun x hx ↦ ?_
  have hsum : x.1 + x.2 = s := Finset.mem_antidiagonal.mp hx
  have h0 : x.1 0 + x.2 0 = s 0 := by rw [← hsum, add_apply]
  have h1 : x.1 1 + x.2 1 = s 1 := by rw [← hsum, add_apply]
  by_cases h1le : x.1 0 + x.1 1 ≤ a
  · have := hp x.1 h1le
    simp only [AddMonoidAlgebra.coeff_zero, zero_apply] at this
    rw [this, zero_mul]
  · have h2le : x.2 0 + x.2 1 ≤ b := by omega
    have := hq x.2 h2le
    simp only [AddMonoidAlgebra.coeff_zero, zero_apply] at this
    rw [this, mul_zero]

public lemma eqMod_pow_of_coeff_zero {K : Type*} [CommRing K] {u : MvPolynomial (Fin 2) K}
    (hu : u.coeff 0 = 0) : ∀ k : ℕ, EqMod k (u ^ (k + 1)) 0 := by
  intro k
  have hu0 : EqMod 0 u 0 := fun s hs ↦ by
    have hs0 : s = 0 := by ext i; fin_cases i <;> simp <;> omega
    rw [hs0, hu]; simp
  induction k with
  | zero => simpa using hu0
  | succ n ih =>
    rw [pow_succ]
    simpa [Nat.add_comm, Nat.add_assoc] using eqMod_mul_of_low ih hu0

public lemma eqMod_zero_of_mul_unit {K : Type*} [Field K] {N : ℕ}
    {u p : MvPolynomial (Fin 2) K} (hu : u.coeff 0 ≠ 0) (h : EqMod N (u * p) 0) :
    EqMod N p 0 := by
  classical
  have hstrong : ∀ d ≤ N, ∀ s : Fin 2 →₀ ℕ, s 0 + s 1 = d → p.coeff s = 0 := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro hdN s hs
      have hup := h s (by omega)
      rw [MvPolynomial.coeff_mul] at hup
      simp only [AddMonoidAlgebra.coeff_zero, zero_apply] at hup
      have h0mem : ((0 : Fin 2 →₀ ℕ), s) ∈ Finset.antidiagonal s := by
        rw [Finset.mem_antidiagonal, zero_add]
      rw [Finset.sum_eq_single (0, s)] at hup
      · exact (mul_eq_zero.mp hup).resolve_left hu
      · intro x hx hne
        have hsum : x.1 + x.2 = s := Finset.mem_antidiagonal.mp hx
        have hx1_ne : x.1 ≠ 0 := by
          intro hx1
          apply hne
          exact Prod.ext hx1 (by simpa [hx1] using hsum)
        have hx1_pos : 0 < x.1 0 + x.1 1 := by
          by_contra h0
          apply hx1_ne
          ext i; fin_cases i <;> simp <;> omega
        have h0 : x.1 0 + x.2 0 = s 0 := by rw [← hsum, add_apply]
        have h1 : x.1 1 + x.2 1 = s 1 := by rw [← hsum, add_apply]
        rw [ih (x.2 0 + x.2 1) (by omega) (by omega) x.2 rfl, mul_zero]
      · intro hnot; exact (hnot h0mem).elim
  intro s hs
  simp only [AddMonoidAlgebra.coeff_zero, zero_apply]
  exact hstrong (s 0 + s 1) hs s rfl

/-- Truncation of a bivariate polynomial to total degree `≤ N`. -/
@[expose] public noncomputable def trunc {K : Type*} [CommRing K] (N : ℕ)
    (p : MvPolynomial (Fin 2) K) : MvPolynomial (Fin 2) K :=
  ∑ s ∈ p.support.filter (fun s : Fin 2 →₀ ℕ ↦ s 0 + s 1 ≤ N),
    MvPolynomial.monomial s (p.coeff s)

public lemma coeff_trunc {K : Type*} [CommRing K] (N : ℕ)
    (p : MvPolynomial (Fin 2) K) (s : Fin 2 →₀ ℕ) :
    (trunc N p).coeff s = if s 0 + s 1 ≤ N then p.coeff s else 0 := by
  classical
  unfold trunc
  rw [MvPolynomial.coeff_sum]
  by_cases hmem : s ∈ p.support.filter (fun t : Fin 2 →₀ ℕ ↦ t 0 + t 1 ≤ N)
  · rw [Finset.sum_eq_single s]
    · simp only [MvPolynomial.coeff_monomial, ↓reduceIte,
        (Finset.mem_filter.mp hmem).2]
    · intro b _ hbs; simp [MvPolynomial.coeff_monomial, hbs.symm]
    · intro h; exact (h hmem).elim
  · rw [Finset.sum_eq_zero]
    · by_cases hle : s 0 + s 1 ≤ N
      · have hns : s ∉ p.support := fun hs ↦ hmem (Finset.mem_filter.mpr ⟨hs, hle⟩)
        simp [hle, MvPolynomial.notMem_support_iff.mp hns]
      · simp [hle]
    · intro b hb
      have hbs : b ≠ s := fun h ↦ hmem (h ▸ hb)
      simp [MvPolynomial.coeff_monomial, hbs.symm]

public lemma eqMod_trunc {K : Type*} [CommRing K] (N : ℕ) (p : MvPolynomial (Fin 2) K) :
    EqMod N (trunc N p) p := fun s hs ↦ by
  simp [coeff_trunc, hs]

public lemma coeff_zero_eq_eval_zero {K : Type*} [CommRing K] (p : MvPolynomial (Fin 2) K) :
    p.coeff 0 = MvPolynomial.eval ![0, 0] p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq =>
    simp only [AddMonoidAlgebra.coeff_add, add_apply, map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, MvPolynomial.eval_X]
    have hi : (![0, 0] : Fin 2 → K) i = 0 := by fin_cases i <;> rfl
    rw [hi, mul_zero]
    simp [MvPolynomial.coeff_mul_X']

/-- Substitution `(X₀, X₁, X₂, X₃) ↦ (x, y, f(x, y), 1)` into `K[X₀..X₃]`. -/
@[expose] public noncomputable def evalZ {K : Type*} [CommRing K]
    (f : MvPolynomial (Fin 2) K) : MvPolynomial (Fin 4) K →+* MvPolynomial (Fin 2) K :=
  MvPolynomial.eval₂Hom MvPolynomial.C ![MvPolynomial.X 0, MvPolynomial.X 1, f, 1]

public lemma evalZ_def {K : Type*} [CommRing K] (f : MvPolynomial (Fin 2) K) :
    evalZ f = MvPolynomial.eval₂Hom MvPolynomial.C ![MvPolynomial.X 0, MvPolynomial.X 1, f, 1] :=
  rfl

@[simp] public lemma trunc_zero {K : Type*} [CommRing K] (N : ℕ) :
    trunc N (0 : MvPolynomial (Fin 2) K) = 0 := by simp [trunc]

public lemma evalZ_congr {K : Type*} [CommRing K] {N : ℕ} {f₁ f₂ : MvPolynomial (Fin 2) K}
    (hf : EqMod N f₁ f₂) (g : MvPolynomial (Fin 4) K) :
    EqMod N (evalZ f₁ g) (evalZ f₂ g) := by
  induction g using MvPolynomial.induction_on with
  | C c => simp only [evalZ, MvPolynomial.eval₂Hom_C]; exact eqMod_refl N _
  | add p q hp hq => simp only [map_add]; exact eqMod_add hp hq
  | mul_X p i hp =>
    simp only [map_mul, evalZ, MvPolynomial.eval₂Hom_X']
    fin_cases i
    · exact eqMod_mul hp (eqMod_refl N _)
    · exact eqMod_mul hp (eqMod_refl N _)
    · exact eqMod_mul hp hf
    · exact eqMod_mul hp (eqMod_refl N _)

public lemma coeff_zero_evalZ {K : Type*} [CommRing K] {f : MvPolynomial (Fin 2) K}
    (hf0 : f.coeff 0 = 0) (g : MvPolynomial (Fin 4) K) :
    (evalZ f g).coeff 0 = MvPolynomial.eval ![0, 0, 0, 1] g := by
  rw [coeff_zero_eq_eval_zero]
  have hh : (MvPolynomial.eval ![0, 0]).comp (evalZ f) = MvPolynomial.eval ![0, 0, 0, 1] := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp [evalZ]
    · intro i
      fin_cases i
      · simp [evalZ]
      · simp [evalZ]
      · simp [evalZ, ← coeff_zero_eq_eval_zero, hf0]
      · simp [evalZ]
  exact RingHom.congr_fun hh g

private lemma eqMod_zero_coeff_zero_iff {K : Type*} [CommRing K] {p : MvPolynomial (Fin 2) K} :
    EqMod 0 p 0 ↔ p.coeff 0 = 0 := by
  constructor
  · intro h; simpa using h 0 (by simp)
  · intro h s hs
    have hs0 : s = 0 := by ext i; fin_cases i <;> simp <;> omega
    rw [hs0, h]; simp

/-- Linearization of `evalZ (f + h) p` modulo degree `> k` when `f(0, 0) = 0` and `h` starts
at degree `≥ k`. -/
public lemma evalZ_add_shift {K : Type*} [CommRing K] {k : ℕ} (hk : 1 ≤ k)
    {f h : MvPolynomial (Fin 2) K} (hf0 : f.coeff 0 = 0) (hh : EqMod (k - 1) h 0)
    (p : MvPolynomial (Fin 4) K) :
    EqMod k (evalZ (f + h) p)
      (evalZ f p +
        MvPolynomial.C (MvPolynomial.eval ![0, 0, 0, 1] (MvPolynomial.pderiv 2 p)) * h) := by
  have hk_eq : 0 + (k - 1) + 1 = k := by omega
  have hX0 : EqMod 0 (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) K) 0 :=
    eqMod_zero_coeff_zero_iff.mpr (by rw [coeff_zero_eq_eval_zero]; simp)
  have hX1 : EqMod 0 (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) K) 0 :=
    eqMod_zero_coeff_zero_iff.mpr (by rw [coeff_zero_eq_eval_zero]; simp)
  have hf_low : EqMod 0 f 0 := eqMod_zero_coeff_zero_iff.mpr hf0
  have hh_low : EqMod 0 h 0 := eqMod_mono (Nat.zero_le _) hh
  have hX0h : EqMod k (h * MvPolynomial.X 0) 0 := by
    rw [mul_comm, ← hk_eq]; exact eqMod_mul_of_low hX0 hh
  have hX1h : EqMod k (h * MvPolynomial.X 1) 0 := by
    rw [mul_comm, ← hk_eq]; exact eqMod_mul_of_low hX1 hh
  have hfh : EqMod k (h * f) 0 := by
    rw [mul_comm, ← hk_eq]; exact eqMod_mul_of_low hf_low hh
  have hhh : EqMod k (h * h) 0 := by
    rw [← hk_eq]; exact eqMod_mul_of_low hh_low hh
  induction p using MvPolynomial.induction_on with
  | C c =>
    simp only [evalZ, MvPolynomial.eval₂Hom_C, MvPolynomial.pderiv_C,
      map_zero, zero_mul, add_zero]
    exact eqMod_refl k _
  | add p q hp hq =>
    simp only [map_add, add_mul]
    have hrew : (evalZ f p +
          MvPolynomial.C (MvPolynomial.eval ![0, 0, 0, 1] (MvPolynomial.pderiv 2 p)) * h) +
        (evalZ f q +
          MvPolynomial.C (MvPolynomial.eval ![0, 0, 0, 1] (MvPolynomial.pderiv 2 q)) * h) =
        evalZ f p + evalZ f q +
          (MvPolynomial.C (MvPolynomial.eval ![0, 0, 0, 1] (MvPolynomial.pderiv 2 p)) * h +
            MvPolynomial.C (MvPolynomial.eval ![0, 0, 0, 1] (MvPolynomial.pderiv 2 q)) * h) := by
      ring
    rw [← hrew]
    exact eqMod_add hp hq
  | mul_X p i hp =>
    have hder : MvPolynomial.pderiv 2 (p * MvPolynomial.X i) =
        MvPolynomial.pderiv 2 p * MvPolynomial.X i + if i = 2 then p else 0 := by
      rw [Derivation.leibniz, MvPolynomial.pderiv_X, smul_eq_mul, smul_eq_mul,
        Pi.single_apply, mul_comm (MvPolynomial.X i)]
      by_cases hi : i = 2
      · subst hi; simp [add_comm]
      · simp [hi]
    rw [map_mul, map_mul, hder]
    match i with
    | 0 =>
      have h0 : MvPolynomial.eval ![0, 0, 0, 1]
          (MvPolynomial.pderiv 2 p * MvPolynomial.X 0 + if (0 : Fin 4) = 2 then p else 0) = 0 := by
        simp
      rw [h0, map_zero, zero_mul, add_zero]
      have h1 : EqMod k (evalZ (f + h) p * MvPolynomial.X 0)
          ((evalZ f p + MvPolynomial.C (MvPolynomial.eval ![0, 0, 0, 1]
            (MvPolynomial.pderiv 2 p)) * h) * MvPolynomial.X 0) :=
        eqMod_mul hp (eqMod_refl k _)
      have h2 : (evalZ f p + MvPolynomial.C (MvPolynomial.eval ![0, 0, 0, 1]
            (MvPolynomial.pderiv 2 p)) * h) * MvPolynomial.X 0 =
          evalZ f p * MvPolynomial.X 0 +
            MvPolynomial.C (MvPolynomial.eval ![0, 0, 0, 1] (MvPolynomial.pderiv 2 p)) *
              (h * MvPolynomial.X 0) := by ring
      rw [show evalZ (f + h) (MvPolynomial.X 0) = MvPolynomial.X 0 by simp [evalZ],
        show evalZ f (MvPolynomial.X 0) = MvPolynomial.X 0 by simp [evalZ]]
      refine eqMod_trans h1 ?_
      rw [h2]
      simpa using eqMod_add (eqMod_refl k (evalZ f p * MvPolynomial.X 0))
        (eqMod_mul (eqMod_refl k _) hX0h)
    | 1 =>
      have h0 : MvPolynomial.eval ![0, 0, 0, 1]
          (MvPolynomial.pderiv 2 p * MvPolynomial.X 1 + if (1 : Fin 4) = 2 then p else 0) = 0 := by
        simp
      rw [h0, map_zero, zero_mul, add_zero]
      have h1 : EqMod k (evalZ (f + h) p * MvPolynomial.X 1)
          ((evalZ f p + MvPolynomial.C (MvPolynomial.eval ![0, 0, 0, 1]
            (MvPolynomial.pderiv 2 p)) * h) * MvPolynomial.X 1) :=
        eqMod_mul hp (eqMod_refl k _)
      have h2 : (evalZ f p + MvPolynomial.C (MvPolynomial.eval ![0, 0, 0, 1]
            (MvPolynomial.pderiv 2 p)) * h) * MvPolynomial.X 1 =
          evalZ f p * MvPolynomial.X 1 +
            MvPolynomial.C (MvPolynomial.eval ![0, 0, 0, 1] (MvPolynomial.pderiv 2 p)) *
              (h * MvPolynomial.X 1) := by ring
      rw [show evalZ (f + h) (MvPolynomial.X 1) = MvPolynomial.X 1 by simp [evalZ],
        show evalZ f (MvPolynomial.X 1) = MvPolynomial.X 1 by simp [evalZ]]
      refine eqMod_trans h1 ?_
      rw [h2]
      simpa using eqMod_add (eqMod_refl k (evalZ f p * MvPolynomial.X 1))
        (eqMod_mul (eqMod_refl k _) hX1h)
    | 2 =>
      have h2 : MvPolynomial.eval ![0, 0, 0, 1]
          (MvPolynomial.pderiv 2 p * MvPolynomial.X 2 + if (2 : Fin 4) = 2 then p else 0) =
          MvPolynomial.eval ![0, 0, 0, 1] p := by simp
      rw [h2]
      have hstep : EqMod k (evalZ (f + h) p * (f + h))
          ((evalZ f p + MvPolynomial.C (MvPolynomial.eval ![0, 0, 0, 1]
            (MvPolynomial.pderiv 2 p)) * h) * (f + h)) :=
        eqMod_mul hp (eqMod_refl k _)
      have hp_sub : EqMod 0 (evalZ f p - MvPolynomial.C (MvPolynomial.eval ![0, 0, 0, 1] p)) 0 := by
        rw [eqMod_zero_coeff_zero_iff]
        simp only [sub_eq_add_neg, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_neg,
          add_apply, neg_apply, coeff_zero_evalZ hf0, MvPolynomial.coeff_zero_C,
          add_neg_cancel]
      have hph : EqMod k
          ((evalZ f p - MvPolynomial.C (MvPolynomial.eval ![0, 0, 0, 1] p)) * h) 0 := by
        rw [← hk_eq]; exact eqMod_mul_of_low hp_sub hh
      have hexp : (evalZ f p + MvPolynomial.C (MvPolynomial.eval ![0, 0, 0, 1]
            (MvPolynomial.pderiv 2 p)) * h) * (f + h) =
          (evalZ f p * f + MvPolynomial.C (MvPolynomial.eval ![0, 0, 0, 1] p) * h) +
            ((evalZ f p - MvPolynomial.C (MvPolynomial.eval ![0, 0, 0, 1] p)) * h +
              MvPolynomial.C (MvPolynomial.eval ![0, 0, 0, 1] (MvPolynomial.pderiv 2 p)) *
                (h * f + h * h)) := by ring
      rw [show evalZ (f + h) (MvPolynomial.X 2) = f + h by simp [evalZ],
        show evalZ f (MvPolynomial.X 2) = f by simp [evalZ]]
      refine eqMod_trans hstep ?_
      rw [hexp]
      have hrem : EqMod k
          ((evalZ f p - MvPolynomial.C (MvPolynomial.eval ![0, 0, 0, 1] p)) * h +
            MvPolynomial.C (MvPolynomial.eval ![0, 0, 0, 1] (MvPolynomial.pderiv 2 p)) *
              (h * f + h * h)) 0 := by
        simpa using eqMod_add hph (eqMod_mul (eqMod_refl k _) (eqMod_add hfh hhh))
      simpa using eqMod_add (eqMod_refl k _) hrem
    | 3 =>
      have h3 : MvPolynomial.eval ![0, 0, 0, 1]
          (MvPolynomial.pderiv 2 p * MvPolynomial.X 3 + if (3 : Fin 4) = 2 then p else 0) =
          MvPolynomial.eval ![0, 0, 0, 1] (MvPolynomial.pderiv 2 p) := by simp
      rw [h3]
      simpa [evalZ] using hp

private lemma eval_single_coeff_one {K : Type*} [CommRing K] (p : MvPolynomial (Fin 2) K) :
    (MvPolynomial.eval₂ Polynomial.C ![Polynomial.X, 0] p).coeff 1 = p.coeff (m2 1 0) ∧
    (MvPolynomial.eval₂ Polynomial.C ![0, Polynomial.X] p).coeff 1 = p.coeff (m2 0 1) := by
  classical
  have hgen : ∀ (v : Fin 2 → Polynomial K) (s : Fin 2 →₀ ℕ) (c : K),
      (MvPolynomial.eval₂ Polynomial.C v (MvPolynomial.monomial s c)).coeff 1 =
        (Polynomial.C c * (v 0) ^ (s 0) * (v 1) ^ (s 1)).coeff 1 := fun v s c ↦ by
    rw [MvPolynomial.eval₂_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
      Fin.prod_univ_two, mul_assoc]
  constructor
  · conv_lhs => rw [p.as_sum]
    rw [MvPolynomial.eval₂_sum, ← Polynomial.lcoeff_apply, map_sum]
    simp_rw [Polynomial.lcoeff_apply, hgen]
    by_cases hm : m2 1 0 ∈ p.support
    · rw [Finset.sum_eq_single (m2 1 0)]
      · simp [m2_def]
      · intro s _ hsne
        have h01 : s 0 ≠ 1 ∨ s 1 ≠ 0 := by
          by_contra h
          push Not at h
          apply hsne; ext i; fin_cases i <;> simp [m2_def, h.1, h.2]
        rcases h01 with h0 | h1
        · rcases hs1 : s 1 with _ | n
          · simp [Ne.symm h0]
          · simp [zero_pow (Nat.succ_ne_zero n)]
        · simp [zero_pow h1]
      · intro h; exact (h hm).elim
    · rw [MvPolynomial.notMem_support_iff.mp hm]
      refine Finset.sum_eq_zero fun s hs ↦ ?_
      have hsne : s ≠ m2 1 0 := fun h ↦ hm (h ▸ hs)
      have h01 : s 0 ≠ 1 ∨ s 1 ≠ 0 := by
        by_contra h; push Not at h; apply hsne; ext i; fin_cases i <;> simp [m2_def, h.1, h.2]
      rcases h01 with h0 | h1
      · rcases hs1 : s 1 with _ | n
        · simp [Ne.symm h0]
        · simp [zero_pow (Nat.succ_ne_zero n)]
      · simp [zero_pow h1]
  · conv_lhs => rw [p.as_sum]
    rw [MvPolynomial.eval₂_sum, ← Polynomial.lcoeff_apply, map_sum]
    simp_rw [Polynomial.lcoeff_apply, hgen]
    by_cases hm : m2 0 1 ∈ p.support
    · rw [Finset.sum_eq_single (m2 0 1)]
      · simp [m2_def]
      · intro s _ hsne
        have h01 : s 0 ≠ 0 ∨ s 1 ≠ 1 := by
          by_contra h; push Not at h; apply hsne; ext i; fin_cases i <;> simp [m2_def, h.1, h.2]
        rcases h01 with h0 | h1
        · simp [zero_pow h0]
        · rcases hs0 : s 0 with _ | n
          · simp [Ne.symm h1]
          · simp [zero_pow (Nat.succ_ne_zero n)]
      · intro h; exact (h hm).elim
    · rw [MvPolynomial.notMem_support_iff.mp hm]
      refine Finset.sum_eq_zero fun s hs ↦ ?_
      have hsne : s ≠ m2 0 1 := fun h ↦ hm (h ▸ hs)
      have h01 : s 0 ≠ 0 ∨ s 1 ≠ 1 := by
        by_contra h; push Not at h; apply hsne; ext i; fin_cases i <;> simp [m2_def, h.1, h.2]
      rcases h01 with h0 | h1
      · simp [zero_pow h0]
      · rcases hs0 : s 0 with _ | n
        · simp [Ne.symm h1]
        · simp [zero_pow (Nat.succ_ne_zero n)]

public lemma evalZ_zero_eqMod_one {K : Type*} [CommRing K] {g : MvPolynomial (Fin 4) K}
    (hg0 : MvPolynomial.eval ![0, 0, 0, 1] g = 0)
    (hgx : MvPolynomial.eval ![0, 0, 0, 1] (MvPolynomial.pderiv 0 g) = 0)
    (hgy : MvPolynomial.eval ![0, 0, 0, 1] (MvPolynomial.pderiv 1 g) = 0) :
    EqMod 1 (evalZ 0 g) 0 := by
  have hx : (evalZ 0 g).coeff (m2 1 0) = 0 := by
    rw [← (eval_single_coeff_one (evalZ 0 g)).1]
    have hcomp : (MvPolynomial.eval₂Hom Polynomial.C ![Polynomial.X, 0]).comp (evalZ 0) =
        lineTaylor (RingHom.id K) ![0, 0, 0, 1] ![1, 0, 0, 0] := by
      apply MvPolynomial.ringHom_ext
      · intro c; simp [evalZ, lineTaylor_def]
      · intro i; fin_cases i <;> simp [evalZ, lineTaylor_def]
    have heq := RingHom.congr_fun hcomp g
    change ((MvPolynomial.eval₂Hom Polynomial.C ![Polynomial.X, 0]) (evalZ 0 g)).coeff 1 = 0
    rw [show (MvPolynomial.eval₂Hom Polynomial.C ![Polynomial.X, 0]) (evalZ 0 g) =
        lineTaylor (RingHom.id K) ![0, 0, 0, 1] ![1, 0, 0, 0] g from heq,
      coeff_one_lineTaylor, Fin.sum_univ_four]
    simpa [MvPolynomial.eval₂_id] using hgx
  have hy : (evalZ 0 g).coeff (m2 0 1) = 0 := by
    rw [← (eval_single_coeff_one (evalZ 0 g)).2]
    have hcomp : (MvPolynomial.eval₂Hom Polynomial.C ![0, Polynomial.X]).comp (evalZ 0) =
        lineTaylor (RingHom.id K) ![0, 0, 0, 1] ![0, 1, 0, 0] := by
      apply MvPolynomial.ringHom_ext
      · intro c; simp [evalZ, lineTaylor_def]
      · intro i; fin_cases i <;> simp [evalZ, lineTaylor_def]
    have heq := RingHom.congr_fun hcomp g
    change ((MvPolynomial.eval₂Hom Polynomial.C ![0, Polynomial.X]) (evalZ 0 g)).coeff 1 = 0
    rw [show (MvPolynomial.eval₂Hom Polynomial.C ![0, Polynomial.X]) (evalZ 0 g) =
        lineTaylor (RingHom.id K) ![0, 0, 0, 1] ![0, 1, 0, 0] g from heq,
      coeff_one_lineTaylor, Fin.sum_univ_four]
    simpa [MvPolynomial.eval₂_id] using hgy
  have h00 : (evalZ 0 g).coeff 0 = 0 := by
    rw [coeff_zero_evalZ (by simp), hg0]
  intro s hs
  simp only [AddMonoidAlgebra.coeff_zero, zero_apply]
  have hcases :
      (s 0 = 0 ∧ s 1 = 0) ∨ (s 0 = 1 ∧ s 1 = 0) ∨ (s 0 = 0 ∧ s 1 = 1) := by omega
  rcases hcases with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
  · have : s = 0 := by ext i; fin_cases i <;> simp [a, b]
    rw [this, h00]
  · have : s = m2 1 0 := by ext i; fin_cases i <;> simp [m2_def, a, b]
    rw [this, hx]
  · have : s = m2 0 1 := by ext i; fin_cases i <;> simp [m2_def, a, b]
    rw [this, hy]

/-- **Hensel existence**: a normalized surface at `e₃` admits a truncated formal graph
`z = f(x, y)` solving `g(x, y, f(x, y), 1) ≡ 0 (mod N)` with `EqMod 1 f 0`. -/
public theorem exists_henselGraph {K : Type*} [CommRing K] {g : MvPolynomial (Fin 4) K}
    (hg0 : MvPolynomial.eval ![0, 0, 0, 1] g = 0)
    (hgx : MvPolynomial.eval ![0, 0, 0, 1] (MvPolynomial.pderiv 0 g) = 0)
    (hgy : MvPolynomial.eval ![0, 0, 0, 1] (MvPolynomial.pderiv 1 g) = 0)
    (hgz : MvPolynomial.eval ![0, 0, 0, 1] (MvPolynomial.pderiv 2 g) = 1) :
    ∀ N : ℕ, 1 ≤ N → ∃ f : MvPolynomial (Fin 2) K,
      EqMod 1 f 0 ∧ EqMod N (evalZ f g) 0 := by
  intro N hN
  induction N with
  | zero => omega
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact ⟨0, eqMod_refl 1 0, evalZ_zero_eqMod_one hg0 hgx hgy⟩
    · obtain ⟨f, hf1, hfn⟩ := ih hn
      have hf0 : f.coeff 0 = 0 := eqMod_zero_coeff_zero_iff.mp (eqMod_mono (by omega) hf1)
      let h : MvPolynomial (Fin 2) K := -trunc (n + 1) (evalZ f g)
      have hh_n : EqMod n h 0 := by
        intro s hs
        simp only [h, AddMonoidAlgebra.coeff_neg, neg_apply, coeff_trunc,
          show s 0 + s 1 ≤ n + 1 by omega, ↓reduceIte, AddMonoidAlgebra.coeff_zero,
          zero_apply]
        have := hfn s hs
        simp only [AddMonoidAlgebra.coeff_zero, zero_apply] at this
        rw [this, neg_zero]
      have hshift := evalZ_add_shift (k := n + 1) (by omega) hf0
        (by simpa using hh_n) g
      rw [hgz, map_one, one_mul] at hshift
      refine ⟨f + h, ?_, ?_⟩
      · simpa using eqMod_add hf1 (eqMod_mono hn hh_n)
      · refine eqMod_trans hshift ?_
        intro s hs
        simp only [h, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_neg,
          add_apply, neg_apply, coeff_trunc, hs, ↓reduceIte,
          add_neg_cancel, AddMonoidAlgebra.coeff_zero, zero_apply]

/-- **Hensel uniqueness**: any two formal graphs solving `g(x, y, f, 1) ≡ 0 (mod N)` with
`f(0, 0) = 0` agree modulo degree `> N`. -/
public theorem eqMod_of_evalZ_eqMod_zero {K : Type*} [CommRing K] {g : MvPolynomial (Fin 4) K}
    (hgz : MvPolynomial.eval ![0, 0, 0, 1] (MvPolynomial.pderiv 2 g) = 1)
    {N : ℕ} {f₁ f₂ : MvPolynomial (Fin 2) K}
    (hf₁0 : f₁.coeff 0 = 0) (hf₂0 : f₂.coeff 0 = 0)
    (hg₁ : EqMod N (evalZ f₁ g) 0) (hg₂ : EqMod N (evalZ f₂ g) 0) :
    EqMod N f₁ f₂ := by
  induction N with
  | zero =>
    rw [← eqMod_sub_zero_iff, eqMod_zero_coeff_zero_iff]
    simp only [sub_eq_add_neg, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_neg,
      add_apply, neg_apply, hf₁0, hf₂0, neg_zero, add_zero]
  | succ n ih =>
    have hprev : EqMod n f₁ f₂ :=
      ih (eqMod_mono (Nat.le_succ n) hg₁) (eqMod_mono (Nat.le_succ n) hg₂)
    have hh : EqMod n (f₂ - f₁) 0 := eqMod_sub_zero_iff.mpr (eqMod_symm hprev)
    have hshift := evalZ_add_shift (k := n + 1) (by omega) hf₁0 (by simpa using hh) g
    rw [hgz, map_one, one_mul, add_sub_cancel] at hshift
    have hzero : EqMod (n + 1) (evalZ f₁ g + (f₂ - f₁)) 0 :=
      eqMod_trans (eqMod_symm hshift) hg₂
    have hsub : EqMod (n + 1) (f₂ - f₁) 0 := by
      have h1 := eqMod_sub hzero hg₁
      simpa using h1
    exact eqMod_symm (eqMod_sub_zero_iff.mp hsub)

/-! ### 2. Coordinate normalization, scalar rescaling, and unified shear -/

/-- Normalization matrix sending `e₃ ↦ p₀`, `e₀, e₁` to the tangent basis, and `e₂ ↦ e₂`. -/
@[expose] public noncomputable def normMat {K : Type*} [CommRing K]
    (g : MvPolynomial (Fin 4) K) (p₀ : Fin 4 → K) : Matrix (Fin 4) (Fin 4) K :=
  ![![MvPolynomial.eval p₀ (MvPolynomial.pderiv 2 g), 0, 0, p₀ 0],
    ![0, MvPolynomial.eval p₀ (MvPolynomial.pderiv 2 g), 0, p₀ 1],
    ![-MvPolynomial.eval p₀ (MvPolynomial.pderiv 0 g),
      -MvPolynomial.eval p₀ (MvPolynomial.pderiv 1 g), 1, p₀ 2],
    ![0, 0, 0, p₀ 3]]

public lemma det_normMat {K : Type*} [CommRing K]
    (g : MvPolynomial (Fin 4) K) (p₀ : Fin 4 → K) :
    (normMat g p₀).det = (MvPolynomial.eval p₀ (MvPolynomial.pderiv 2 g)) ^ 2 * p₀ 3 := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply]
  simp [normMat, Fin.succAbove]
  ring

public lemma normMat_props {K : Type*} [Field K] {e : ℕ}
    {g : MvPolynomial (Fin 4) K} (hg_hom : g.IsHomogeneous e)
    (p₀ : Fin 4 → K) (hp₀ : MvPolynomial.eval p₀ g = 0) :
    let g₁ := MvPolynomial.linearSubst (normMat g p₀) g
    let lam := MvPolynomial.eval p₀ (MvPolynomial.pderiv 2 g)
    MvPolynomial.eval ![0, 0, 0, 1] g₁ = 0 ∧
    MvPolynomial.eval ![0, 0, 0, 1] (MvPolynomial.pderiv 0 g₁) = 0 ∧
    MvPolynomial.eval ![0, 0, 0, 1] (MvPolynomial.pderiv 1 g₁) = 0 ∧
    MvPolynomial.eval ![0, 0, 0, 1] (MvPolynomial.pderiv 2 g₁) = lam ∧
    MvPolynomial.eval ![0, 0, 0, 1] (surfDisc g₁) =
      lam ^ 4 * MvPolynomial.eval p₀ (surfDisc g) := by
  let T := normMat g p₀
  let g₁ := MvPolynomial.linearSubst T g
  let lam := MvPolynomial.eval p₀ (MvPolynomial.pderiv 2 g)
  have hTe3 : T.mulVec ![0, 0, 0, 1] = p₀ := by
    funext i; fin_cases i <;> simp [T, normMat, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  have hTe0 : T.mulVec ![1, 0, 0, 0] = fun i ↦ MvPolynomial.eval p₀ (tanVec1 g i) := by
    funext i; fin_cases i <;>
      simp [T, normMat, tanVec1_def, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  have hTe1 : T.mulVec ![0, 1, 0, 0] = fun i ↦ MvPolynomial.eval p₀ (tanVec2 g i) := by
    funext i; fin_cases i <;>
      simp [T, normMat, tanVec2_def, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  have hTe2 : T.mulVec ![0, 0, 1, 0] = ![0, 0, 1, 0] := by
    funext i; fin_cases i <;> simp [T, normMat, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  have hval : MvPolynomial.eval ![0, 0, 0, 1] g₁ = 0 := by
    rw [MvPolynomial.eval_linearSubst, hTe3, hp₀]
  have hder : ∀ j : Fin 4, MvPolynomial.eval ![0, 0, 0, 1] (MvPolynomial.pderiv j g₁) =
      ∑ i : Fin 4, MvPolynomial.eval p₀ (MvPolynomial.pderiv i g) *
        T.mulVec (Pi.single j 1) i := by
    intro j
    have h1 := coeff_one_lineTaylor (RingHom.id K) ![0, 0, 0, 1] (Pi.single j 1) g₁
    have h2 : lineTaylor (RingHom.id K) ![0, 0, 0, 1] (Pi.single j 1) g₁ =
        lineTaylor (RingHom.id K) p₀ (T.mulVec (Pi.single j 1)) g := by
      dsimp only [g₁]
      rw [lineTaylor_linearSubst]
      simp only [RingHom.id_apply]
      have hx : (fun i ↦ ∑ k : Fin 4, T i k * (![0, 0, 0, 1] : Fin 4 → K) k) = p₀ := by
        funext i; exact congrFun hTe3 i
      have hw : (fun i ↦ ∑ k : Fin 4, T i k * (Pi.single j 1 : Fin 4 → K) k) =
          T.mulVec (Pi.single j 1) := rfl
      rw [hx, hw]
    rw [h2, coeff_one_lineTaylor] at h1
    have hlhs : (∑ i : Fin 4, MvPolynomial.eval₂ (RingHom.id K) ![0, 0, 0, 1]
          (MvPolynomial.pderiv i g₁) * (Pi.single j 1 : Fin 4 → K) i) =
        MvPolynomial.eval ![0, 0, 0, 1] (MvPolynomial.pderiv j g₁) := by
      rw [Finset.sum_eq_single j]
      · simp [MvPolynomial.eval₂_id]
      · intro i _ hij; simp [Pi.single_eq_of_ne hij]
      · intro h; exact (h (Finset.mem_univ j)).elim
    simpa [MvPolynomial.eval₂_id] using hlhs.symm.trans h1.symm
  have h0 : MvPolynomial.eval ![0, 0, 0, 1] (MvPolynomial.pderiv 0 g₁) = 0 := by
    rw [hder 0, show (Pi.single (0 : Fin 4) (1 : K)) = ![1, 0, 0, 0] by
      funext i; fin_cases i <;> simp, hTe0, Fin.sum_univ_four]
    simp [tanVec1_def]; ring
  have h1 : MvPolynomial.eval ![0, 0, 0, 1] (MvPolynomial.pderiv 1 g₁) = 0 := by
    rw [hder 1, show (Pi.single (1 : Fin 4) (1 : K)) = ![0, 1, 0, 0] by
      funext i; fin_cases i <;> simp, hTe1, Fin.sum_univ_four]
    simp [tanVec2_def]; ring
  have h2 : MvPolynomial.eval ![0, 0, 0, 1] (MvPolynomial.pderiv 2 g₁) = lam := by
    rw [hder 2, show (Pi.single (2 : Fin 4) (1 : K)) = ![0, 0, 1, 0] by
      funext i; fin_cases i <;> simp, hTe2, Fin.sum_univ_four]
    simp [lam]
  have hdisc : MvPolynomial.eval ![0, 0, 0, 1] (surfDisc g₁) =
      lam ^ 4 * MvPolynomial.eval p₀ (surfDisc g) := by
    have hpt : ∀ s t : K,
        MvPolynomial.eval ![s, t]
          (MvPolynomial.map (MvPolynomial.eval ![0, 0, 0, 1]) (surfP2 g₁)) =
        lam ^ 2 * MvPolynomial.eval ![s, t]
          (MvPolynomial.map (MvPolynomial.eval p₀) (surfP2 g)) := by
      intro s t
      have hmap1 := map_taylorMap_at_point g₁ ![0, 0, 0, 1] s t
      have hmap0 := map_taylorMap_at_point g p₀ (lam * s) (lam * t)
      have hlin : lineTaylor (RingHom.id K) ![0, 0, 0, 1]
            (fun i ↦ s * MvPolynomial.eval ![0, 0, 0, 1] (tanVec1 g₁ i) +
              t * MvPolynomial.eval ![0, 0, 0, 1] (tanVec2 g₁ i)) g₁ =
          lineTaylor (RingHom.id K) p₀
            (fun i ↦ (lam * s) * MvPolynomial.eval p₀ (tanVec1 g i) +
              (lam * t) * MvPolynomial.eval p₀ (tanVec2 g i)) g := by
        dsimp only [g₁]
        rw [lineTaylor_linearSubst]
        simp only [RingHom.id_apply]
        have hx : (fun i ↦ ∑ k : Fin 4, T i k * (![0, 0, 0, 1] : Fin 4 → K) k) = p₀ := by
          funext i; exact congrFun hTe3 i
        have hw : (fun i ↦ ∑ k : Fin 4, T i k *
              (s * MvPolynomial.eval ![0, 0, 0, 1] (tanVec1 g₁ k) +
                t * MvPolynomial.eval ![0, 0, 0, 1] (tanVec2 g₁ k))) =
            fun i ↦ (lam * s) * MvPolynomial.eval p₀ (tanVec1 g i) +
              (lam * t) * MvPolynomial.eval p₀ (tanVec2 g i) := by
          funext i
          rw [Fin.sum_univ_four]
          have ht1 : MvPolynomial.eval ![0, 0, 0, 1] (tanVec1 g₁ 0) = lam ∧
              MvPolynomial.eval ![0, 0, 0, 1] (tanVec1 g₁ 1) = 0 ∧
              MvPolynomial.eval ![0, 0, 0, 1] (tanVec1 g₁ 2) = 0 ∧
              MvPolynomial.eval ![0, 0, 0, 1] (tanVec1 g₁ 3) = 0 := by
            simp [tanVec1_def, h0, h2]
          have ht2 : MvPolynomial.eval ![0, 0, 0, 1] (tanVec2 g₁ 0) = 0 ∧
              MvPolynomial.eval ![0, 0, 0, 1] (tanVec2 g₁ 1) = lam ∧
              MvPolynomial.eval ![0, 0, 0, 1] (tanVec2 g₁ 2) = 0 ∧
              MvPolynomial.eval ![0, 0, 0, 1] (tanVec2 g₁ 3) = 0 := by
            simp [tanVec2_def, h1, h2]
          simp only [ht1.1, ht1.2.1, ht1.2.2.1, ht1.2.2.2, ht2.1, ht2.2.1, ht2.2.2.1, ht2.2.2.2]
          fin_cases i <;> simp [T, normMat, tanVec1_def, tanVec2_def] <;> ring
        rw [hx, hw]
      have hc2 := congrArg (fun P : Polynomial K ↦ P.coeff 2)
        (hmap1.trans (hlin.trans hmap0.symm))
      simp only [Polynomial.coeff_map] at hc2
      have hev : ∀ (f : MvPolynomial (Fin 4) K) (v : Fin 4 → K) (a b : K),
          MvPolynomial.eval₂Hom (MvPolynomial.eval v) ![a, b] ((taylorMap f f).coeff 2) =
          MvPolynomial.eval ![a, b] (MvPolynomial.map (MvPolynomial.eval v) (surfP2 f)) := by
        intro f v a b
        have hh : MvPolynomial.eval₂Hom (MvPolynomial.eval v) ![a, b] =
            (MvPolynomial.eval ![a, b]).comp (MvPolynomial.map (MvPolynomial.eval v)) := by
          apply MvPolynomial.ringHom_ext
          · intro c; simp
          · intro i; simp
        exact RingHom.congr_fun hh (surfP2 f)
      rw [hev, hev] at hc2
      have hhom := (isHomogeneous_surfP2 hg_hom).map (MvPolynomial.eval p₀)
      have hsmul := hhom.eval_smul lam ![s, t]
      have hvec : lam • (![s, t] : Fin 2 → K) = ![lam * s, lam * t] := by
        funext i; fin_cases i <;> simp
      rw [hvec] at hsmul
      exact hc2.trans hsmul
    have hA : MvPolynomial.eval ![0, 0, 0, 1] (surfA g₁) =
        lam ^ 2 * MvPolynomial.eval p₀ (surfA g) := by
      have h10 := hpt 1 0
      have eq1 := eq_quad_of_isHomogeneous_two ((isHomogeneous_surfP2 (hg_hom.linearSubst T)).map
        (MvPolynomial.eval ![0, 0, 0, 1]))
      have eq0 := eq_quad_of_isHomogeneous_two ((isHomogeneous_surfP2 hg_hom).map
        (MvPolynomial.eval p₀))
      rw [eq1, eq0] at h10
      simpa [MvPolynomial.coeff_map, surfA_def, surfB_def, surfC_def] using h10
    have hC : MvPolynomial.eval ![0, 0, 0, 1] (surfC g₁) =
        lam ^ 2 * MvPolynomial.eval p₀ (surfC g) := by
      have h01 := hpt 0 1
      have eq1 := eq_quad_of_isHomogeneous_two ((isHomogeneous_surfP2 (hg_hom.linearSubst T)).map
        (MvPolynomial.eval ![0, 0, 0, 1]))
      have eq0 := eq_quad_of_isHomogeneous_two ((isHomogeneous_surfP2 hg_hom).map
        (MvPolynomial.eval p₀))
      rw [eq1, eq0] at h01
      simpa [MvPolynomial.coeff_map, surfA_def, surfB_def, surfC_def] using h01
    have hB : MvPolynomial.eval ![0, 0, 0, 1] (surfB g₁) =
        lam ^ 2 * MvPolynomial.eval p₀ (surfB g) := by
      have h11 := hpt 1 1
      have eq1 := eq_quad_of_isHomogeneous_two ((isHomogeneous_surfP2 (hg_hom.linearSubst T)).map
        (MvPolynomial.eval ![0, 0, 0, 1]))
      have eq0 := eq_quad_of_isHomogeneous_two ((isHomogeneous_surfP2 hg_hom).map
        (MvPolynomial.eval p₀))
      rw [eq1, eq0] at h11
      simp only [MvPolynomial.coeff_map, map_add, map_mul, map_pow, MvPolynomial.eval_C,
        MvPolynomial.eval_X, Matrix.cons_val_zero, Matrix.cons_val_one, one_pow, mul_one] at h11
      change MvPolynomial.eval ![0, 0, 0, 1] (surfA g₁) +
          MvPolynomial.eval ![0, 0, 0, 1] (surfB g₁) +
          MvPolynomial.eval ![0, 0, 0, 1] (surfC g₁) =
        lam ^ 2 * (MvPolynomial.eval p₀ (surfA g) +
          MvPolynomial.eval p₀ (surfB g) + MvPolynomial.eval p₀ (surfC g)) at h11
      rw [hA, hC] at h11
      linear_combination h11
    simp only [surfDisc_def, quadDisc_def, map_sub, map_pow, map_mul, map_ofNat, hA, hB, hC]
    ring
  exact ⟨hval, h0, h1, h2, hdisc⟩

/-- Scalar rescaling of `g` multiplies `surfP2 g` by `c³` and `surfP3 g` by `c⁴`. -/
public lemma surfForms_C_mul {K : Type*} [Field K] (c : K) (g : MvPolynomial (Fin 4) K) :
    surfP2 (MvPolynomial.C c * g) = MvPolynomial.C (MvPolynomial.C (c ^ 3)) * surfP2 g ∧
    surfP3 (MvPolynomial.C c * g) = MvPolynomial.C (MvPolynomial.C (c ^ 4)) * surfP3 g := by
  let cB : MvPolynomial (Fin 2) (MvPolynomial (Fin 4) K) := MvPolynomial.C (MvPolynomial.C c)
  let sc : Polynomial (MvPolynomial (Fin 2) (MvPolynomial (Fin 4) K)) →+*
      Polynomial (MvPolynomial (Fin 2) (MvPolynomial (Fin 4) K)) :=
    Polynomial.eval₂RingHom Polynomial.C (Polynomial.C cB * Polynomial.X)
  have htay : taylorMap (MvPolynomial.C c * g) (MvPolynomial.C c * g) =
      Polynomial.C cB * sc (taylorMap g g) := by
    have hcomp : sc.comp (taylorMap g) = taylorMap (MvPolynomial.C c * g) := by
      apply MvPolynomial.ringHom_ext
      · intro r; simp [sc, taylorMap_def, lineTaylor_def]
      · intro i
        have htan1 : tanVec1 (MvPolynomial.C c * g) i = MvPolynomial.C c * tanVec1 g i := by
          fin_cases i <;> simp [tanVec1_def, Derivation.leibniz]
        have htan2 : tanVec2 (MvPolynomial.C c * g) i = MvPolynomial.C c * tanVec2 g i := by
          fin_cases i <;> simp [tanVec2_def, Derivation.leibniz]
        simp only [RingHom.comp_apply, taylorMap_def, lineTaylor_X, sc, Polynomial.coe_eval₂RingHom,
          Polynomial.eval₂_C, Polynomial.eval₂_X, htan1, htan2, map_mul, map_add, cB]
        ring
    rw [map_mul, ← RingHom.congr_fun hcomp g]
    have hC : taylorMap (MvPolynomial.C c * g) (MvPolynomial.C c) = Polynomial.C cB := by
      simp [taylorMap_def, lineTaylor_C, cB]
    rw [hC, RingHom.comp_apply]
  have hsc : ∀ (k : ℕ) (P : Polynomial (MvPolynomial (Fin 2) (MvPolynomial (Fin 4) K))),
      (sc P).coeff k = cB ^ k * P.coeff k := by
    intro k P
    induction P using Polynomial.induction_on' with
    | add p q hp hq => simp only [map_add, Polynomial.coeff_add, hp, hq, mul_add]
    | monomial n a =>
      simp only [sc, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial, mul_pow,
        ← Polynomial.C_pow, ← mul_assoc, ← Polynomial.C_mul, Polynomial.coeff_C_mul_X_pow,
        Polynomial.coeff_monomial]
      by_cases hkn : k = n
      · subst hkn; simp [mul_comm]
      · simp [hkn]
  constructor
  · rw [surfP2_def, htay, Polynomial.coeff_C_mul, hsc 2]
    have hc3 : cB * cB ^ 2 = MvPolynomial.C (MvPolynomial.C (c ^ 3)) := by
      simp only [cB, ← map_pow, ← map_mul]; congr 2; ring
    rw [← mul_assoc, hc3]; rfl
  · rw [surfP3_def, htay, Polynomial.coeff_C_mul, hsc 3]
    have hc4 : cB * cB ^ 3 = MvPolynomial.C (MvPolynomial.C (c ^ 4)) := by
      simp only [cB, ← map_pow, ← map_mul]; congr 2; ring
    rw [← mul_assoc, hc4]; rfl

/-- Shear matrix sending `(x, y, z, w) ↦ (x, y, z, w + α x + β y + γ z)`. -/
@[expose] public def shearMat {K : Type*} [CommRing K] (α β γ : K) : Matrix (Fin 4) (Fin 4) K :=
  ![![1, 0, 0, 0],
    ![0, 1, 0, 0],
    ![0, 0, 1, 0],
    ![α, β, γ, 1]]

public lemma det_shearMat {K : Type*} [CommRing K] (α β γ : K) :
    (shearMat α β γ).det = 1 := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply]
  simp [shearMat]

public lemma shearMat_preserves_norm {K : Type*} [Field K] {e : ℕ}
    {g : MvPolynomial (Fin 4) K} (hg_hom : g.IsHomogeneous e)
    (hg0 : MvPolynomial.eval ![0, 0, 0, 1] g = 0)
    (hgx : MvPolynomial.eval ![0, 0, 0, 1] (MvPolynomial.pderiv 0 g) = 0)
    (hgy : MvPolynomial.eval ![0, 0, 0, 1] (MvPolynomial.pderiv 1 g) = 0)
    (hgz : MvPolynomial.eval ![0, 0, 0, 1] (MvPolynomial.pderiv 2 g) = 1)
    (α β γ : K) :
    let g' := MvPolynomial.linearSubst (shearMat α β γ) g
    MvPolynomial.eval ![0, 0, 0, 1] g' = 0 ∧
    MvPolynomial.eval ![0, 0, 0, 1] (MvPolynomial.pderiv 0 g') = 0 ∧
    MvPolynomial.eval ![0, 0, 0, 1] (MvPolynomial.pderiv 1 g') = 0 ∧
    MvPolynomial.eval ![0, 0, 0, 1] (MvPolynomial.pderiv 2 g') = 1 := by
  let T := shearMat α β γ
  let g' := MvPolynomial.linearSubst T g
  have hTe3 : T.mulVec ![0, 0, 0, 1] = ![0, 0, 0, 1] := by
    funext i; fin_cases i <;> simp [T, shearMat, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  have hgw : MvPolynomial.eval ![0, 0, 0, 1] (MvPolynomial.pderiv 3 g) = 0 := by
    have heul := congrArg (MvPolynomial.eval ![0, 0, 0, 1]) (sum_X_mul_pderiv_eq hg_hom)
    simp only [Fin.sum_univ_four, map_add, map_mul, MvPolynomial.eval_X, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
      Matrix.cons_val_three, zero_mul, one_mul, zero_add, hg0, mul_zero] at heul
    exact heul
  have hder : ∀ j : Fin 4, MvPolynomial.eval ![0, 0, 0, 1] (MvPolynomial.pderiv j g') =
      ∑ i : Fin 4, MvPolynomial.eval ![0, 0, 0, 1] (MvPolynomial.pderiv i g) *
        T.mulVec (Pi.single j 1) i := by
    intro j
    have h1 := coeff_one_lineTaylor (RingHom.id K) ![0, 0, 0, 1] (Pi.single j 1) g'
    have h2 : lineTaylor (RingHom.id K) ![0, 0, 0, 1] (Pi.single j 1) g' =
        lineTaylor (RingHom.id K) ![0, 0, 0, 1] (T.mulVec (Pi.single j 1)) g := by
      dsimp only [g']
      rw [lineTaylor_linearSubst]
      simp only [RingHom.id_apply]
      have hx : (fun i ↦ ∑ k : Fin 4, T i k * (![0, 0, 0, 1] : Fin 4 → K) k) =
          ![0, 0, 0, 1] := by funext i; exact congrFun hTe3 i
      rw [hx]; rfl
    rw [h2, coeff_one_lineTaylor] at h1
    have hlhs : (∑ i : Fin 4, MvPolynomial.eval₂ (RingHom.id K) ![0, 0, 0, 1]
          (MvPolynomial.pderiv i g') * (Pi.single j 1 : Fin 4 → K) i) =
        MvPolynomial.eval ![0, 0, 0, 1] (MvPolynomial.pderiv j g') := by
      rw [Finset.sum_eq_single j]
      · simp [MvPolynomial.eval₂_id]
      · intro i _ hij; simp [Pi.single_eq_of_ne hij]
      · intro h; exact (h (Finset.mem_univ j)).elim
    simpa [MvPolynomial.eval₂_id] using hlhs.symm.trans h1.symm
  refine ⟨by rw [MvPolynomial.eval_linearSubst, hTe3, hg0], ?_, ?_, ?_⟩
  · rw [hder 0, Fin.sum_univ_four, hgx, hgy, hgz, hgw]
    simp [T, shearMat, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  · rw [hder 1, Fin.sum_univ_four, hgx, hgy, hgz, hgw]
    simp [T, shearMat, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  · rw [hder 2, Fin.sum_univ_four, hgx, hgy, hgz, hgw]
    simp [T, shearMat, Matrix.mulVec, dotProduct, Fin.sum_univ_four]

/-- **Unified shear lemma**: if `f` is a formal graph of `g` modulo `m`, and `f'` satisfies
`f' * wInv ≡ f(x * wInv, y * wInv) (mod m)` for `u = α x + β y + γ f'`, then `f'` is a formal
graph of `linearSubst (shearMat α β γ) g` modulo `m`. -/
public theorem shear_graph_eqMod {K : Type*} [Field K] {e m : ℕ}
    {g : MvPolynomial (Fin 4) K} (hg_hom : g.IsHomogeneous e)
    {f f' : MvPolynomial (Fin 2) K} (hfg : EqMod m (evalZ f g) 0)
    (α β γ : K) (hf'0 : f'.coeff 0 = 0)
    (hmatch :
      let u := MvPolynomial.C α * MvPolynomial.X 0 + MvPolynomial.C β * MvPolynomial.X 1 +
        MvPolynomial.C γ * f'
      let wInv := ∑ j ∈ Finset.range (m + 1), (-u) ^ j
      EqMod m (f' * wInv)
        (MvPolynomial.eval₂ MvPolynomial.C
          ![MvPolynomial.X 0 * wInv, MvPolynomial.X 1 * wInv] f)) :
    EqMod m (evalZ f' (MvPolynomial.linearSubst (shearMat α β γ) g)) 0 := by
  let u : MvPolynomial (Fin 2) K :=
    MvPolynomial.C α * MvPolynomial.X 0 + MvPolynomial.C β * MvPolynomial.X 1 +
      MvPolynomial.C γ * f'
  let wInv : MvPolynomial (Fin 2) K := ∑ j ∈ Finset.range (m + 1), (-u) ^ j
  have hu0 : u.coeff 0 = 0 := by
    rw [coeff_zero_eq_eval_zero]
    simp [u, ← coeff_zero_eq_eval_zero, hf'0]
  have hwInv0 : wInv.coeff 0 = 1 := by
    rw [coeff_zero_eq_eval_zero, map_sum, Finset.sum_eq_single 0]
    · simp
    · intro j _ hj0
      rw [map_pow, map_neg, ← coeff_zero_eq_eval_zero, hu0, neg_zero, zero_pow hj0]
    · intro h; exact (h (Finset.mem_range.mpr (Nat.succ_pos m))).elim
  have h1u : EqMod m ((1 + u) * wInv) 1 := by
    have hgeom : (1 + u) * wInv = 1 - (-u) ^ (m + 1) := by
      have h := geom_sum_mul (-u) (m + 1)
      have h1 : (-u - 1) = -(1 + u) := by ring
      dsimp only [wInv]
      linear_combination -h
    rw [hgeom]
    have hpow : EqMod m ((-u) ^ (m + 1)) 0 := eqMod_pow_of_coeff_zero (by
      rw [coeff_zero_eq_eval_zero, map_neg, ← coeff_zero_eq_eval_zero, hu0, neg_zero]) m
    simpa using eqMod_sub (eqMod_refl m 1) hpow
  have hcomp_shear : evalZ f' (MvPolynomial.linearSubst (shearMat α β γ) g) =
      MvPolynomial.eval₂ MvPolynomial.C ![MvPolynomial.X 0, MvPolynomial.X 1, f', 1 + u] g := by
    have hh : (evalZ f').comp (MvPolynomial.linearSubst (shearMat α β γ)).toRingHom =
        MvPolynomial.eval₂Hom MvPolynomial.C
          ![MvPolynomial.X 0, MvPolynomial.X 1, f', 1 + u] := by
      apply MvPolynomial.ringHom_ext
      · intro c; simp [evalZ]
      · intro i
        rw [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          MvPolynomial.linearSubst_X, map_sum, Fin.sum_univ_four]
        match i with
        | 0 => simp [evalZ, shearMat]
        | 1 => simp [evalZ, shearMat]
        | 2 => simp [evalZ, shearMat]
        | 3 => simp [evalZ, shearMat, u]; ring
    exact RingHom.congr_fun hh g
  have hscale : wInv ^ e * evalZ f' (MvPolynomial.linearSubst (shearMat α β γ) g) =
      MvPolynomial.eval₂ MvPolynomial.C
        ![MvPolynomial.X 0 * wInv, MvPolynomial.X 1 * wInv, f' * wInv, (1 + u) * wInv] g := by
    rw [hcomp_shear, ← eval₂_hom_smul MvPolynomial.C hg_hom wInv]
    congr 1; funext i; fin_cases i <;> (dsimp; ring)
  let ψ : MvPolynomial (Fin 2) K →+* MvPolynomial (Fin 2) K :=
    MvPolynomial.eval₂Hom MvPolynomial.C ![MvPolynomial.X 0 * wInv, MvPolynomial.X 1 * wInv]
  have hcongr : ∀ p : MvPolynomial (Fin 4) K,
      EqMod m
        (MvPolynomial.eval₂ MvPolynomial.C
          ![MvPolynomial.X 0 * wInv, MvPolynomial.X 1 * wInv, f' * wInv, (1 + u) * wInv] p)
        (MvPolynomial.eval₂ MvPolynomial.C
          ![MvPolynomial.X 0 * wInv, MvPolynomial.X 1 * wInv, ψ f, 1] p) := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C c => simp only [MvPolynomial.eval₂_C]; exact eqMod_refl m _
    | add p q hp hq => simp only [MvPolynomial.eval₂_add]; exact eqMod_add hp hq
    | mul_X p i hp =>
      simp only [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X]
      fin_cases i
      · exact eqMod_mul hp (eqMod_refl m _)
      · exact eqMod_mul hp (eqMod_refl m _)
      · exact eqMod_mul hp hmatch
      · exact eqMod_mul hp h1u
  have hψ_comp : MvPolynomial.eval₂ MvPolynomial.C
      ![MvPolynomial.X 0 * wInv, MvPolynomial.X 1 * wInv, ψ f, 1] g = ψ (evalZ f g) := by
    have hh : ψ.comp (evalZ f) = MvPolynomial.eval₂Hom MvPolynomial.C
        ![MvPolynomial.X 0 * wInv, MvPolynomial.X 1 * wInv, ψ f, 1] := by
      apply MvPolynomial.ringHom_ext
      · intro c; simp [ψ, evalZ]
      · intro i; fin_cases i <;> simp [ψ, evalZ]
    exact (RingHom.congr_fun hh g).symm
  have hψ_zero : EqMod m (ψ (evalZ f g)) 0 := by
    classical
    intro s hs
    simp only [AddMonoidAlgebra.coeff_zero, zero_apply]
    rw [(evalZ f g).as_sum, map_sum, MvPolynomial.coeff_sum]
    refine Finset.sum_eq_zero fun t ht ↦ ?_
    have ht_gt : m < t 0 + t 1 := by
      by_contra hle
      have h0 := hfg t (by omega)
      simp only [AddMonoidAlgebra.coeff_zero, zero_apply] at h0
      exact MvPolynomial.mem_support_iff.mp ht h0
    have hmon : ψ (MvPolynomial.monomial t ((evalZ f g).coeff t)) =
        MvPolynomial.C ((evalZ f g).coeff t) *
          ((MvPolynomial.X 0 * wInv) ^ (t 0) * (MvPolynomial.X 1 * wInv) ^ (t 1)) := by
      dsimp only [ψ]
      rw [MvPolynomial.eval₂Hom_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
        Fin.prod_univ_two]
      simp
    rw [hmon, MvPolynomial.coeff_C_mul]
    have hmul_zero : EqMod m
        ((MvPolynomial.X 0 * wInv) ^ (t 0) * (MvPolynomial.X 1 * wInv) ^ (t 1)) 0 := by
      rw [mul_pow, mul_pow, show MvPolynomial.X (0 : Fin 2) ^ t 0 * wInv ^ t 0 *
          (MvPolynomial.X 1 ^ t 1 * wInv ^ t 1) =
          (MvPolynomial.X 0 ^ t 0 * MvPolynomial.X 1 ^ t 1) * (wInv ^ t 0 * wInv ^ t 1) by ring]
      intro r hr
      rw [MvPolynomial.coeff_mul]
      simp only [AddMonoidAlgebra.coeff_zero, zero_apply]
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      have hxsum : x.1 + x.2 = r := Finset.mem_antidiagonal.mp hx
      have hX_mon : (MvPolynomial.X (0 : Fin 2) ^ t 0 * MvPolynomial.X 1 ^ t 1 :
          MvPolynomial (Fin 2) K) = MvPolynomial.monomial (m2 (t 0) (t 1)) 1 := by
        rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
          MvPolynomial.monomial_mul_monomial, mul_one]; rfl
      rw [hX_mon, MvPolynomial.coeff_monomial]
      split_ifs with h
      · exfalso
        have h0 : x.1 0 + x.2 0 = r 0 := by rw [← hxsum, add_apply]
        have h1 : x.1 1 + x.2 1 = r 1 := by rw [← hxsum, add_apply]
        have hx10 : x.1 0 = t 0 := by rw [h]; simp [m2_def]
        have hx11 : x.1 1 = t 1 := by rw [h]; simp [m2_def]
        omega
      · rw [zero_mul]
    have := hmul_zero s hs
    simp only [AddMonoidAlgebra.coeff_zero, zero_apply] at this
    rw [this, mul_zero]
  have hprod0 : EqMod m
      (wInv ^ e * evalZ f' (MvPolynomial.linearSubst (shearMat α β γ) g)) 0 := by
    rw [hscale]
    exact eqMod_trans (hcongr g) (by rwa [hψ_comp])
  have hwInv_pow : (wInv ^ e).coeff 0 ≠ 0 := by
    rw [coeff_zero_eq_eval_zero, map_pow, ← coeff_zero_eq_eval_zero, hwInv0, one_pow]
    exact one_ne_zero
  exact eqMod_zero_of_mul_unit hwInv_pow hprod0

end Projectivization
