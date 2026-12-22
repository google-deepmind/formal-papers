/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.PointPlaneIncidence.FormalGraph
import Mathlib.Data.Nat.Choose.Basic

/-!
# Local Graph Taylor Relations for Surface Forms in `ℙ³`

This module links the second- and third-order surface forms `surfP2 g`, `surfP3 g`, and the
`2 × 2` minors `surfMinor0`–`surfMinor3` evaluated on the formal graph `(x, y, f(x, y), 1)`
to the explicit bivariate Taylor differential operators `graphQ20`–`graphQ03` applied to `f`.
-/

open scoped Finset

namespace Projectivization

/-! ### 1. Shift operator `shiftA` and local graph Taylor relations -/

/-- Taylor shift `(x, y) ↦ (x + τ s, y + τ t)` on `K[x, y]`. -/
@[expose] public noncomputable def shiftA {K : Type*} [CommRing K] :
    MvPolynomial (Fin 2) K →+* Polynomial (MvPolynomial (Fin 2) (MvPolynomial (Fin 2) K)) :=
  MvPolynomial.eval₂Hom (Polynomial.C.comp (MvPolynomial.C.comp MvPolynomial.C))
    ![Polynomial.C (MvPolynomial.C (MvPolynomial.X 0)) +
        Polynomial.X * Polynomial.C (MvPolynomial.X 0),
      Polynomial.C (MvPolynomial.C (MvPolynomial.X 1)) +
        Polynomial.X * Polynomial.C (MvPolynomial.X 1)]

/-- Coefficient of `s²` in the degree-2 Taylor slice of `f`. -/
@[expose] public noncomputable def graphQ20 {K : Type*} [CommRing K]
    (f : MvPolynomial (Fin 2) K) : MvPolynomial (Fin 2) K :=
  ((shiftA f).coeff 2).coeff (m2 2 0)

/-- Coefficient of `s t` in the degree-2 Taylor slice of `f`. -/
@[expose] public noncomputable def graphQ11 {K : Type*} [CommRing K]
    (f : MvPolynomial (Fin 2) K) : MvPolynomial (Fin 2) K :=
  ((shiftA f).coeff 2).coeff (m2 1 1)

/-- Coefficient of `t²` in the degree-2 Taylor slice of `f`. -/
@[expose] public noncomputable def graphQ02 {K : Type*} [CommRing K]
    (f : MvPolynomial (Fin 2) K) : MvPolynomial (Fin 2) K :=
  ((shiftA f).coeff 2).coeff (m2 0 2)

/-- Coefficient of `s³` in the degree-3 Taylor slice of `f`. -/
@[expose] public noncomputable def graphQ30 {K : Type*} [CommRing K]
    (f : MvPolynomial (Fin 2) K) : MvPolynomial (Fin 2) K :=
  ((shiftA f).coeff 3).coeff (m2 3 0)

/-- Coefficient of `s² t` in the degree-3 Taylor slice of `f`. -/
@[expose] public noncomputable def graphQ21 {K : Type*} [CommRing K]
    (f : MvPolynomial (Fin 2) K) : MvPolynomial (Fin 2) K :=
  ((shiftA f).coeff 3).coeff (m2 2 1)

/-- Coefficient of `s t²` in the degree-3 Taylor slice of `f`. -/
@[expose] public noncomputable def graphQ12 {K : Type*} [CommRing K]
    (f : MvPolynomial (Fin 2) K) : MvPolynomial (Fin 2) K :=
  ((shiftA f).coeff 3).coeff (m2 1 2)

/-- Coefficient of `t³` in the degree-3 Taylor slice of `f`. -/
@[expose] public noncomputable def graphQ03 {K : Type*} [CommRing K]
    (f : MvPolynomial (Fin 2) K) : MvPolynomial (Fin 2) K :=
  ((shiftA f).coeff 3).coeff (m2 0 3)

@[simp] public lemma graphQ20_zero {K : Type*} [CommRing K] :
    graphQ20 (0 : MvPolynomial (Fin 2) K) = 0 := by simp [graphQ20]

private lemma coeff_C_add_X_mul_pow {R : Type*} [CommRing R] (a b : R) (n k : ℕ) :
    ((Polynomial.C a + Polynomial.X * Polynomial.C b) ^ n).coeff k =
      if k ≤ n then (n.choose k : R) * a ^ (n - k) * b ^ k else 0 := by
  rw [add_comm, add_pow, ← Polynomial.lcoeff_apply, map_sum]
  have hterm : ∀ j : ℕ,
      ((Polynomial.X * Polynomial.C b) ^ j * Polynomial.C a ^ (n - j) *
        (n.choose j : Polynomial R)).coeff k =
      if k = j then (n.choose j : R) * a ^ (n - j) * b ^ j else 0 := fun j ↦ by
    have heq : (Polynomial.X * Polynomial.C b) ^ j * Polynomial.C a ^ (n - j) *
          (n.choose j : Polynomial R) =
        Polynomial.C ((n.choose j : R) * a ^ (n - j) * b ^ j) * Polynomial.X ^ j := by
      simp only [Polynomial.C_mul, Polynomial.C_pow, Polynomial.C_eq_natCast]
      ring
    rw [heq, Polynomial.coeff_C_mul_X_pow]
  simp_rw [Polynomial.lcoeff_apply, hterm]
  by_cases hkn : k ≤ n
  · simp only [hkn, ↓reduceIte]
    rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hjk; simp [Ne.symm hjk]
    · intro h; exact (h (Finset.mem_range.mpr (Nat.lt_succ_of_le hkn))).elim
  · simp only [hkn, ↓reduceIte]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hjk : k ≠ j := by have := Finset.mem_range.mp hj; omega
    simp [hjk]

private lemma coeff_coeff_shiftA_monomial {K : Type*} [CommRing K]
    (s : Fin 2 →₀ ℕ) (c : K) (k : ℕ) (u : Fin 2 →₀ ℕ) :
    ((shiftA (MvPolynomial.monomial s c)).coeff k).coeff u =
      if u 0 + u 1 = k ∧ u 0 ≤ s 0 ∧ u 1 ≤ s 1 then
        MvPolynomial.monomial (m2 (s 0 - u 0) (s 1 - u 1))
          (c * (s 0).choose (u 0) * (s 1).choose (u 1))
      else 0 := by
  classical
  have hmon : shiftA (MvPolynomial.monomial s c) =
      Polynomial.C (MvPolynomial.C (MvPolynomial.C c)) *
        (Polynomial.C (MvPolynomial.C (MvPolynomial.X 0)) +
          Polynomial.X * Polynomial.C (MvPolynomial.X 0)) ^ (s 0) *
        (Polynomial.C (MvPolynomial.C (MvPolynomial.X 1)) +
          Polynomial.X * Polynomial.C (MvPolynomial.X 1)) ^ (s 1) := by
    rw [shiftA, MvPolynomial.eval₂Hom_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
      Fin.prod_univ_two, mul_assoc]
    simp
  rw [hmon, mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_mul, MvPolynomial.coeff_C_mul,
    MvPolynomial.coeff_sum]
  have hterm : ∀ x : ℕ × ℕ,
      ((((Polynomial.C (MvPolynomial.C (MvPolynomial.X (0 : Fin 2))) +
            Polynomial.X * Polynomial.C (MvPolynomial.X 0) :
              Polynomial (MvPolynomial (Fin 2) (MvPolynomial (Fin 2) K))) ^ (s 0)).coeff x.1) *
          (((Polynomial.C (MvPolynomial.C (MvPolynomial.X 1)) +
            Polynomial.X * Polynomial.C (MvPolynomial.X 1) :
              Polynomial (MvPolynomial (Fin 2) (MvPolynomial (Fin 2) K))) ^ (s 1)).coeff x.2)).coeff
        u =
      if x.1 ≤ s 0 ∧ x.2 ≤ s 1 ∧ u 0 = x.1 ∧ u 1 = x.2 then
        MvPolynomial.monomial (m2 (s 0 - x.1) (s 1 - x.2))
          (((s 0).choose x.1 : K) * ((s 1).choose x.2 : K))
      else 0 := fun x ↦ by
    rw [coeff_C_add_X_mul_pow, coeff_C_add_X_mul_pow]
    have hprod_eq :
        ((s 0).choose x.1 : MvPolynomial (Fin 2) (MvPolynomial (Fin 2) K)) *
            MvPolynomial.C (MvPolynomial.X 0) ^ (s 0 - x.1) * MvPolynomial.X 0 ^ x.1 *
          (((s 1).choose x.2 : MvPolynomial (Fin 2) (MvPolynomial (Fin 2) K)) *
            MvPolynomial.C (MvPolynomial.X 1) ^ (s 1 - x.2) * MvPolynomial.X 1 ^ x.2) =
        MvPolynomial.C (MvPolynomial.monomial (m2 (s 0 - x.1) (s 1 - x.2))
            (((s 0).choose x.1 : K) * ((s 1).choose x.2 : K))) *
          MvPolynomial.monomial (m2 x.1 x.2) 1 := by
      have hXst : MvPolynomial.X (0 : Fin 2) ^ x.1 * MvPolynomial.X (1 : Fin 2) ^ x.2 =
          MvPolynomial.monomial (m2 x.1 x.2) (1 : MvPolynomial (Fin 2) K) := by
        rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
          MvPolynomial.monomial_mul_monomial, mul_one]; rfl
      have hXxy : MvPolynomial.C (((s 0).choose x.1 : K) * ((s 1).choose x.2 : K)) *
          (MvPolynomial.X (0 : Fin 2) ^ (s 0 - x.1) * MvPolynomial.X (1 : Fin 2) ^ (s 1 - x.2)) =
          MvPolynomial.monomial (m2 (s 0 - x.1) (s 1 - x.2))
            (((s 0).choose x.1 : K) * ((s 1).choose x.2 : K)) := by
        rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
          MvPolynomial.monomial_mul_monomial, mul_one, MvPolynomial.C_mul_monomial, mul_one]; rfl
      rw [← hXxy, ← hXst]
      simp only [map_mul, map_pow, map_natCast]
      ring
    split_ifs with h1 h2 h3 h4 h5
    · rw [hprod_eq, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_monomial]
      have hu_eq : m2 x.1 x.2 = u := by
        ext i; fin_cases i <;> simp [m2_def, h3.2.2.1, h3.2.2.2]
      simp [hu_eq]
    · rw [hprod_eq, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_monomial]
      have hu_ne : u ≠ m2 x.1 x.2 := by
        intro heq
        apply h3
        refine ⟨h1, h2, ?_, ?_⟩
        · have := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) heq; simpa [m2_def] using this
        · have := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 1) heq; simpa [m2_def] using this
      simp [hu_ne]
    · omega
    · simp
    · omega
    · simp
    · omega
    · simp
  simp_rw [hterm]
  by_cases hcond : u 0 + u 1 = k ∧ u 0 ≤ s 0 ∧ u 1 ≤ s 1
  · simp only [hcond]
    rw [Finset.sum_eq_single (u 0, u 1)]
    · simp only [hcond.2.1, hcond.2.2, and_self, ↓reduceIte,
        MvPolynomial.C_mul_monomial, mul_assoc]
    · intro x _ hxne
      split_ifs with h
      · exfalso; apply hxne; exact Prod.ext h.2.2.1.symm h.2.2.2.symm
      · rfl
    · intro hnot
      exfalso; exact hnot (Finset.mem_antidiagonal.mpr hcond.1)
  · simp only [hcond, ↓reduceIte]
    have hzero : ∑ x ∈ Finset.antidiagonal k,
        (if x.1 ≤ s 0 ∧ x.2 ≤ s 1 ∧ u 0 = x.1 ∧ u 1 = x.2 then
          MvPolynomial.monomial (m2 (s 0 - x.1) (s 1 - x.2))
            (((s 0).choose x.1 : K) * ((s 1).choose x.2 : K))
        else 0) = 0 := by
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      split_ifs with h
      · exfalso; apply hcond
        have hxsum := Finset.mem_antidiagonal.mp hx
        exact ⟨by omega, by omega, by omega⟩
      · rfl
    rw [hzero, mul_zero]

public lemma shiftA_eqMod_zero {K : Type*} [CommRing K] {N k : ℕ} (hk : k ≤ N)
    {p : MvPolynomial (Fin 2) K} (hp : EqMod N p 0) (u : Fin 2 →₀ ℕ) :
    EqMod (N - k) (((shiftA p).coeff k).coeff u) 0 := by
  classical
  intro t ht
  simp only [AddMonoidAlgebra.coeff_zero, zero_apply]
  rw [p.as_sum, map_sum, ← Polynomial.lcoeff_apply, map_sum, MvPolynomial.coeff_sum,
    MvPolynomial.coeff_sum]
  refine Finset.sum_eq_zero fun s hs ↦ ?_
  rw [Polynomial.lcoeff_apply, coeff_coeff_shiftA_monomial]
  split_ifs with hcond
  · rw [MvPolynomial.coeff_monomial]
    split_ifs with heq
    · have hs_gt : N < s 0 + s 1 := by
        by_contra hle
        have h0 := hp s (by omega)
        simp only [AddMonoidAlgebra.coeff_zero, zero_apply] at h0
        exact MvPolynomial.mem_support_iff.mp hs h0
      have h0 : t 0 = s 0 - u 0 := by
        have := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) heq; simpa [m2_def] using this
      have h1 : t 1 = s 1 - u 1 := by
        have := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 1) heq; simpa [m2_def] using this
      omega
    · rfl
  · simp

public lemma isHomogeneous_coeff_shiftA {K : Type*} [CommRing K]
    (f : MvPolynomial (Fin 2) K) (k : ℕ) :
    ((shiftA f).coeff k).IsHomogeneous k := by
  classical
  intro u hu
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp), Fin.sum_univ_two]
  simp only [Pi.one_apply, smul_eq_mul, mul_one]
  by_contra hne
  apply hu
  rw [f.as_sum, map_sum, ← Polynomial.lcoeff_apply, map_sum, MvPolynomial.coeff_sum]
  refine Finset.sum_eq_zero fun s _ ↦ ?_
  rw [Polynomial.lcoeff_apply, coeff_coeff_shiftA_monomial]
  simp [hne]

public lemma coeff_shiftA_monomial_general {K : Type*} [CommRing K]
    (f : MvPolynomial (Fin 2) K) (i j a b : ℕ) :
    (((shiftA f).coeff (i + j)).coeff (m2 i j)).coeff (m2 a b) =
      ((a + i).choose i : K) * ((b + j).choose j : K) * f.coeff (m2 (a + i) (b + j)) := by
  classical
  conv_lhs => rw [f.as_sum]
  rw [map_sum, ← Polynomial.lcoeff_apply, map_sum, MvPolynomial.coeff_sum, MvPolynomial.coeff_sum]
  have hm2_0 : ∀ p q : ℕ, m2 p q 0 = p := fun p q ↦ by simp [m2_def]
  have hm2_1 : ∀ p q : ℕ, m2 p q 1 = q := fun p q ↦ by simp [m2_def]
  have hterm : ∀ s : Fin 2 →₀ ℕ,
      (((shiftA (MvPolynomial.monomial s (f.coeff s))).coeff (i + j)).coeff (m2 i j)).coeff
        (m2 a b) =
      if s = m2 (a + i) (b + j) then
        ((a + i).choose i : K) * ((b + j).choose j : K) * f.coeff (m2 (a + i) (b + j))
      else 0 := fun s ↦ by
    rw [coeff_coeff_shiftA_monomial, hm2_0, hm2_1]
    split_ifs with h1 h2 h3
    · rw [MvPolynomial.coeff_monomial]
      have hs0 : s 0 = a + i := by rw [h2, hm2_0]
      have hs1 : s 1 = b + j := by rw [h2, hm2_1]
      have heq : m2 (s 0 - i) (s 1 - j) = m2 a b := by
        rw [hs0, hs1, Nat.add_sub_cancel, Nat.add_sub_cancel]
      rw [heq]
      simp only [↓reduceIte, hs0, hs1]
      rw [h2]
      ring
    · rw [MvPolynomial.coeff_monomial]
      have hne : m2 a b ≠ m2 (s 0 - i) (s 1 - j) := by
        intro heq
        apply h2
        have h0 := congrArg (fun g : Fin 2 →₀ ℕ ↦ g 0) heq
        have h1' := congrArg (fun g : Fin 2 →₀ ℕ ↦ g 1) heq
        rw [hm2_0, hm2_0] at h0
        rw [hm2_1, hm2_1] at h1'
        ext t; fin_cases t <;> simp [m2_def] <;> omega
      simp only [hne, ↓reduceIte]
    · exfalso; apply h1
      rw [h3, hm2_0, hm2_1]; exact ⟨rfl, by omega, by omega⟩
    · simp
  simp_rw [Polynomial.lcoeff_apply, hterm]
  by_cases hmem : m2 (a + i) (b + j) ∈ f.support
  · rw [Finset.sum_eq_single (m2 (a + i) (b + j))]
    · simp
    · intro s _ hsne; simp [hsne]
    · intro h; exact (h hmem).elim
  · rw [MvPolynomial.notMem_support_iff.mp hmem, mul_zero]
    refine Finset.sum_eq_zero fun s hs ↦ ?_
    simp [show s ≠ m2 (a + i) (b + j) from fun h ↦ hmem (h ▸ hs)]

public lemma coeff_graphQ20 {K : Type*} [CommRing K] (f : MvPolynomial (Fin 2) K) (a b : ℕ) :
    (graphQ20 f).coeff (m2 a b) = ((a + 2).choose 2 : K) * f.coeff (m2 (a + 2) b) := by
  simpa [graphQ20] using coeff_shiftA_monomial_general f 2 0 a b

public lemma coeff_graphQ11 {K : Type*} [CommRing K] (f : MvPolynomial (Fin 2) K) (a b : ℕ) :
    (graphQ11 f).coeff (m2 a b) =
      ((a + 1 : ℕ) : K) * ((b + 1 : ℕ) : K) * f.coeff (m2 (a + 1) (b + 1)) := by
  simpa [graphQ11] using coeff_shiftA_monomial_general f 1 1 a b

public lemma coeff_graphQ02 {K : Type*} [CommRing K] (f : MvPolynomial (Fin 2) K) (a b : ℕ) :
    (graphQ02 f).coeff (m2 a b) = ((b + 2).choose 2 : K) * f.coeff (m2 a (b + 2)) := by
  simpa [graphQ02] using coeff_shiftA_monomial_general f 0 2 a b

public lemma coeff_graphQ30 {K : Type*} [CommRing K] (f : MvPolynomial (Fin 2) K) (a b : ℕ) :
    (graphQ30 f).coeff (m2 a b) = ((a + 3).choose 3 : K) * f.coeff (m2 (a + 3) b) := by
  simpa [graphQ30] using coeff_shiftA_monomial_general f 3 0 a b

public lemma coeff_graphQ03 {K : Type*} [CommRing K] (f : MvPolynomial (Fin 2) K) (a b : ℕ) :
    (graphQ03 f).coeff (m2 a b) = ((b + 3).choose 3 : K) * f.coeff (m2 a (b + 3)) := by
  simpa [graphQ03] using coeff_shiftA_monomial_general f 0 3 a b

/-- Congruence on `Polynomial (MvPolynomial (Fin 2) (MvPolynomial (Fin 2) K))` modulo
`τ⁴` and total `(x, y)`-degree `> M`. -/
private def PolyEqMod {K : Type*} [CommRing K] (M : ℕ)
    (P Q : Polynomial (MvPolynomial (Fin 2) (MvPolynomial (Fin 2) K))) : Prop :=
  ∀ j ≤ 3, ∀ u : Fin 2 →₀ ℕ, EqMod M ((P.coeff j).coeff u) ((Q.coeff j).coeff u)

private lemma polyEqMod_refl {K : Type*} [CommRing K] (M : ℕ)
    (P : Polynomial (MvPolynomial (Fin 2) (MvPolynomial (Fin 2) K))) :
    PolyEqMod M P P := fun _ _ _ ↦ eqMod_refl M _

private lemma polyEqMod_add {K : Type*} [CommRing K] {M : ℕ}
    {P₁ P₂ Q₁ Q₂ : Polynomial (MvPolynomial (Fin 2) (MvPolynomial (Fin 2) K))}
    (hP : PolyEqMod M P₁ P₂) (hQ : PolyEqMod M Q₁ Q₂) :
    PolyEqMod M (P₁ + Q₁) (P₂ + Q₂) :=
  fun j hj u ↦ by
    simp only [AddMonoidAlgebra.coeff_add, add_apply]
    exact eqMod_add (hP j hj u) (hQ j hj u)

private lemma polyEqMod_mul {K : Type*} [CommRing K] {M : ℕ}
    {P₁ P₂ Q₁ Q₂ : Polynomial (MvPolynomial (Fin 2) (MvPolynomial (Fin 2) K))}
    (hP : PolyEqMod M P₁ P₂) (hQ : PolyEqMod M Q₁ Q₂) :
    PolyEqMod M (P₁ * Q₁) (P₂ * Q₂) := by
  classical
  intro j hj u
  rw [Polynomial.coeff_mul, Polynomial.coeff_mul, MvPolynomial.coeff_sum, MvPolynomial.coeff_sum]
  intro s hs
  rw [MvPolynomial.coeff_sum, MvPolynomial.coeff_sum]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  have hxsum : x.1 + x.2 = j := Finset.mem_antidiagonal.mp hx
  rw [MvPolynomial.coeff_mul, MvPolynomial.coeff_mul, MvPolynomial.coeff_sum,
    MvPolynomial.coeff_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  exact eqMod_mul (hP x.1 (by omega) y.1) (hQ x.2 (by omega) y.2) s hs

private lemma eval₂_taylor_X2_shift {K : Type*} [CommRing K] {M : ℕ}
    (ι : K →+* Polynomial (MvPolynomial (Fin 2) (MvPolynomial (Fin 2) K)))
    (a : Fin 4 → Polynomial (MvPolynomial (Fin 2) (MvPolynomial (Fin 2) K)))
    (Δ : Polynomial (MvPolynomial (Fin 2) (MvPolynomial (Fin 2) K)))
    (hΔ2 : PolyEqMod M (Δ * Δ) 0) (p : MvPolynomial (Fin 4) K) :
    PolyEqMod M (MvPolynomial.eval₂ ι (Function.update a 2 (a 2 + Δ)) p)
      (MvPolynomial.eval₂ ι a p + MvPolynomial.eval₂ ι a (MvPolynomial.pderiv 2 p) * Δ) := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    simp only [MvPolynomial.eval₂_C, MvPolynomial.pderiv_C, MvPolynomial.eval₂_zero,
      zero_mul, add_zero]
    exact polyEqMod_refl M _
  | add p q hp hq =>
    simp only [MvPolynomial.eval₂_add, map_add, add_mul]
    have hrew : (MvPolynomial.eval₂ ι a p +
          MvPolynomial.eval₂ ι a (MvPolynomial.pderiv 2 p) * Δ) +
        (MvPolynomial.eval₂ ι a q +
          MvPolynomial.eval₂ ι a (MvPolynomial.pderiv 2 q) * Δ) =
        MvPolynomial.eval₂ ι a p + MvPolynomial.eval₂ ι a q +
          (MvPolynomial.eval₂ ι a (MvPolynomial.pderiv 2 p) * Δ +
            MvPolynomial.eval₂ ι a (MvPolynomial.pderiv 2 q) * Δ) := by ring
    rw [← hrew]
    exact polyEqMod_add hp hq
  | mul_X p i hp =>
    have hder : MvPolynomial.pderiv 2 (p * MvPolynomial.X i) =
        MvPolynomial.pderiv 2 p * MvPolynomial.X i + if i = 2 then p else 0 := by
      rw [Derivation.leibniz, MvPolynomial.pderiv_X, smul_eq_mul, smul_eq_mul,
        Pi.single_apply, mul_comm (MvPolynomial.X i)]
      by_cases hi : i = 2
      · subst hi; simp [add_comm]
      · simp [hi]
    simp only [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, hder]
    by_cases hi : i = 2
    · subst hi
      simp only [Function.update_self, ↓reduceIte, MvPolynomial.eval₂_add,
        MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X]
      have h1 := polyEqMod_mul hp (polyEqMod_refl M (a 2 + Δ))
      have h2 : (MvPolynomial.eval₂ ι a p +
            MvPolynomial.eval₂ ι a (MvPolynomial.pderiv 2 p) * Δ) * (a 2 + Δ) =
          (MvPolynomial.eval₂ ι a p * a 2 +
            (MvPolynomial.eval₂ ι a (MvPolynomial.pderiv 2 p) * a 2 +
              MvPolynomial.eval₂ ι a p) * Δ) +
          MvPolynomial.eval₂ ι a (MvPolynomial.pderiv 2 p) * (Δ * Δ) := by ring
      intro j hj u
      refine eqMod_trans (h1 j hj u) ?_
      rw [h2]
      have hrem := polyEqMod_mul (polyEqMod_refl M (MvPolynomial.eval₂ ι a
        (MvPolynomial.pderiv 2 p))) hΔ2 j hj u
      simpa using eqMod_add (eqMod_refl M _) hrem
    · simp only [Function.update_of_ne hi, hi, ↓reduceIte, add_zero,
        MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X]
      have h1 := polyEqMod_mul hp (polyEqMod_refl M (a i))
      have h2 : (MvPolynomial.eval₂ ι a p +
            MvPolynomial.eval₂ ι a (MvPolynomial.pderiv 2 p) * Δ) * a i =
          MvPolynomial.eval₂ ι a p * a i +
            MvPolynomial.eval₂ ι a (MvPolynomial.pderiv 2 p) * a i * Δ := by ring
      intro j hj u
      have := h1 j hj u
      rwa [h2] at this

private lemma eval₂_poly_mod {K : Type*} [CommRing K] (M : ℕ)
    (ι : K →+* Polynomial (MvPolynomial (Fin 2) (MvPolynomial (Fin 2) K)))
    (y₁ y₂ : Fin 4 → Polynomial (MvPolynomial (Fin 2) (MvPolynomial (Fin 2) K)))
    (hy : ∀ i j, j ≤ M → (y₁ i).coeff j = (y₂ i).coeff j) (f : MvPolynomial (Fin 4) K) :
    ∀ j ≤ M,
      (MvPolynomial.eval₂ ι y₁ f).coeff j = (MvPolynomial.eval₂ ι y₂ f).coeff j := by
  induction f using MvPolynomial.induction_on with
  | C c => intro j _; simp
  | add p q hp hq =>
    intro j hj; simp only [MvPolynomial.eval₂_add, Polynomial.coeff_add, hp j hj, hq j hj]
  | mul_X p i hp =>
    intro j hj
    simp only [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, Polynomial.coeff_mul]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    have hsum := Finset.mem_antidiagonal.mp hx
    rw [hp x.1 (by omega), hy i x.2 (by omega)]

/-- Core graph Taylor relation for `surfP2 g` and `surfP3 g` evaluated along the formal graph
`(x, y, f(x, y), 1)` of a normalized surface `V(g)`. -/
public theorem graph_surfP2_surfP3_eqMod {K : Type*} [Field K] {e N : ℕ}
    {g : MvPolynomial (Fin 4) K} (hg_hom : g.IsHomogeneous e)
    (hgz : MvPolynomial.eval ![0, 0, 0, 1] (MvPolynomial.pderiv 2 g) = 1)
    {f : MvPolynomial (Fin 2) K} (hf0 : f.coeff 0 = 0)
    (hfg : EqMod N (evalZ f g) 0) :
    let lam : MvPolynomial (Fin 2) K := evalZ f (MvPolynomial.pderiv 2 g)
    (2 ≤ N →
      EqMod (N - 2) (evalZ f (surfA g)) (-(lam ^ 3) * graphQ20 f) ∧
      EqMod (N - 2) (evalZ f (surfB g)) (-(lam ^ 3) * graphQ11 f) ∧
      EqMod (N - 2) (evalZ f (surfC g)) (-(lam ^ 3) * graphQ02 f)) ∧
    (3 ≤ N → ∃ ℓ₀ ℓ₁ : MvPolynomial (Fin 2) K,
      EqMod (N - 3) (lam * evalZ f (surfD0 g))
        (-(lam ^ 5) * graphQ30 f + ℓ₀ * evalZ f (surfA g)) ∧
      EqMod (N - 3) (lam * evalZ f (surfD1 g))
        (-(lam ^ 5) * graphQ21 f + ℓ₀ * evalZ f (surfB g) + ℓ₁ * evalZ f (surfA g)) ∧
      EqMod (N - 3) (lam * evalZ f (surfD2 g))
        (-(lam ^ 5) * graphQ12 f + ℓ₀ * evalZ f (surfC g) + ℓ₁ * evalZ f (surfB g)) ∧
      EqMod (N - 3) (lam * evalZ f (surfD3 g))
        (-(lam ^ 5) * graphQ03 f + ℓ₁ * evalZ f (surfC g))) := by
  let lam : MvPolynomial (Fin 2) K := evalZ f (MvPolynomial.pderiv 2 g)
  have hlam0 : lam.coeff 0 = 1 := by
    rw [coeff_zero_evalZ hf0, hgz]
  have hlam_ne : lam.coeff 0 ≠ 0 := by rw [hlam0]; exact one_ne_zero
  let evZ := evalZ f
  let P_graph : Polynomial (MvPolynomial (Fin 2) (MvPolynomial (Fin 2) K)) :=
    (taylorMap g g).map (MvPolynomial.map evZ)
  let xvec : Fin 4 → MvPolynomial (Fin 2) (MvPolynomial (Fin 2) K) :=
    ![MvPolynomial.C (MvPolynomial.X 0), MvPolynomial.C (MvPolynomial.X 1),
      MvPolynomial.C f, 1]
  let wtan : Fin 4 → MvPolynomial (Fin 2) (MvPolynomial (Fin 2) K) :=
    ![MvPolynomial.X 0 * MvPolynomial.C lam,
      MvPolynomial.X 1 * MvPolynomial.C lam,
      -(MvPolynomial.X 0 * MvPolynomial.C (evZ (MvPolynomial.pderiv 0 g)) +
        MvPolynomial.X 1 * MvPolynomial.C (evZ (MvPolynomial.pderiv 1 g))),
      0]
  have hP_graph : P_graph = lineTaylor (MvPolynomial.C.comp MvPolynomial.C) xvec wtan g := by
    dsimp only [P_graph]
    rw [taylorMap_def, lineTaylor_map]
    have h1 : (MvPolynomial.map (σ := Fin 2) evZ).comp
        ((MvPolynomial.C (σ := Fin 2) (R := MvPolynomial (Fin 4) K)).comp MvPolynomial.C) =
        (MvPolynomial.C (σ := Fin 2) (R := MvPolynomial (Fin 2) K)).comp MvPolynomial.C := by
      ext c; simp [evZ, evalZ_def]
    have h2 : (⇑(MvPolynomial.map (σ := Fin 2) evZ) ∘
        fun i ↦ MvPolynomial.C (MvPolynomial.X i)) = xvec := by
      funext i; fin_cases i <;> simp [xvec, evZ, evalZ_def]
    have h3 : (⇑(MvPolynomial.map (σ := Fin 2) evZ) ∘ fun i ↦
        MvPolynomial.X (0 : Fin 2) * MvPolynomial.C (tanVec1 g i) +
          MvPolynomial.X 1 * MvPolynomial.C (tanVec2 g i)) = wtan := by
      funext i
      fin_cases i
      · simp [wtan, tanVec1_def, tanVec2_def, lam, evZ]
      · simp [wtan, tanVec1_def, tanVec2_def, lam, evZ]
      · simp [wtan, tanVec1_def, tanVec2_def, evZ]; ring
      · simp [wtan, tanVec1_def, tanVec2_def]
    rw [h1, h2, h3]
  let scale : Polynomial (MvPolynomial (Fin 2) (MvPolynomial (Fin 2) K)) →+*
      Polynomial (MvPolynomial (Fin 2) (MvPolynomial (Fin 2) K)) :=
    Polynomial.eval₂RingHom Polynomial.C (Polynomial.C (MvPolynomial.C lam) * Polynomial.X)
  have hscale_coeff : ∀ (k : ℕ) (P : Polynomial (MvPolynomial (Fin 2) (MvPolynomial (Fin 2) K))),
      (scale P).coeff k = MvPolynomial.C (lam ^ k) * P.coeff k := by
    intro k P
    induction P using Polynomial.induction_on' with
    | add p q hp hq =>
      simp only [map_add, Polynomial.coeff_add, hp, hq, mul_add]
    | monomial n a =>
      simp only [scale, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial, mul_pow,
        ← Polynomial.C_pow, ← mul_assoc, ← Polynomial.C_mul, Polynomial.coeff_C_mul_X_pow,
        Polynomial.coeff_monomial_apply]
      by_cases hkn : k = n
      · subst hkn; simp only [↓reduceIte, map_pow]; ring
      · simp [hkn]
  let S := scale (shiftA (evZ g))
  have hS_coeff : ∀ k : ℕ, S.coeff k = MvPolynomial.C (lam ^ k) * (shiftA (evZ g)).coeff k :=
    fun k ↦ hscale_coeff k (shiftA (evZ g))
  let Q1 := (shiftA f).coeff 1
  let Q2 := (shiftA f).coeff 2
  let Q3 := (shiftA f).coeff 3
  have hQ0 : (shiftA f).coeff 0 = MvPolynomial.C f := by
    have hh :
        (Polynomial.evalRingHom
          (0 : MvPolynomial (Fin 2) (MvPolynomial (Fin 2) K))).comp (shiftA (K := K)) =
        MvPolynomial.C := by
      apply MvPolynomial.ringHom_ext
      · intro c; simp [shiftA]
      · intro i; fin_cases i <;> simp [shiftA]
    simpa [Polynomial.coeff_zero_eq_eval_zero] using RingHom.congr_fun hh f
  let ytan : Fin 4 → Polynomial (MvPolynomial (Fin 2) (MvPolynomial (Fin 2) K)) :=
    fun i ↦ Polynomial.C (xvec i) + Polynomial.X * Polynomial.C (wtan i)
  let ε1 := MvPolynomial.C lam * Q1 - wtan 2
  let Δ := Polynomial.X * Polynomial.C ε1 +
    Polynomial.X ^ 2 * Polynomial.C (MvPolynomial.C (lam ^ 2) * Q2) +
    Polynomial.X ^ 3 * Polynomial.C (MvPolynomial.C (lam ^ 3) * Q3)
  have hΔ0 : Δ.coeff 0 = 0 := by simp [Δ]
  have hΔ1 : Δ.coeff 1 = ε1 := by
    simp only [Δ, Polynomial.coeff_add, Polynomial.coeff_X_mul, Polynomial.coeff_X_pow_mul',
      Polynomial.coeff_C_zero, show ¬ (2 : ℕ) ≤ 1 by omega, show ¬ (3 : ℕ) ≤ 1 by omega,
      ↓reduceIte, add_zero]
  have hΔ2 : Δ.coeff 2 = MvPolynomial.C (lam ^ 2) * Q2 := by
    simp only [Δ, Polynomial.coeff_add, Polynomial.coeff_X_mul, Polynomial.coeff_X_pow_mul',
      Polynomial.coeff_C_zero, Polynomial.coeff_C_succ, show (2 : ℕ) ≤ 2 by omega,
      show ¬ (3 : ℕ) ≤ 2 by omega, tsub_self, ↓reduceIte, zero_add, add_zero]
  have hΔ3 : Δ.coeff 3 = MvPolynomial.C (lam ^ 3) * Q3 := by
    simp only [Δ, Polynomial.coeff_add, Polynomial.coeff_X_mul, Polynomial.coeff_X_pow_mul',
      Polynomial.coeff_C_zero, Polynomial.coeff_C_succ, show (2 : ℕ) ≤ 3 by omega,
      show (3 : ℕ) ≤ 3 by omega, show (3 : ℕ) - 2 = 1 by omega, tsub_self, ↓reduceIte,
      zero_add]
  have hS_mod4 : ∀ j ≤ 3, S.coeff j =
      (MvPolynomial.eval₂ (Polynomial.C.comp (MvPolynomial.C.comp MvPolynomial.C))
        (Function.update ytan 2 (ytan 2 + Δ)) g).coeff j := by
    have hS_eval : S = MvPolynomial.eval₂ (Polynomial.C.comp (MvPolynomial.C.comp MvPolynomial.C))
        ![ytan 0, ytan 1, scale (shiftA f), ytan 3] g := by
      have hh : (scale.comp shiftA).comp evZ =
          MvPolynomial.eval₂Hom (Polynomial.C.comp (MvPolynomial.C.comp MvPolynomial.C))
            ![ytan 0, ytan 1, scale (shiftA f), ytan 3] := by
        apply MvPolynomial.ringHom_ext
        · intro c; simp [scale, shiftA, evZ, evalZ_def]
        · intro i
          fin_cases i
          · simp [scale, shiftA, evZ, evalZ_def, ytan, xvec, wtan]; ring
          · simp [scale, shiftA, evZ, evalZ_def, ytan, xvec, wtan]; ring
          · simp [evZ, evalZ_def]
          · simp [scale, shiftA, evZ, evalZ_def, ytan, xvec, wtan]
      exact RingHom.congr_fun hh g
    rw [hS_eval]
    refine eval₂_poly_mod 3 _ _ _ (fun i j hj ↦ ?_) g
    match i with
    | 0 => rfl
    | 1 => rfl
    | 2 =>
      simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Function.update_self,
        hscale_coeff j (shiftA f), Polynomial.coeff_add]
      rcases j with _ | _ | _ | _ | j
      · simp only [pow_zero, map_one, one_mul, hQ0, hΔ0, add_zero, ytan, xvec,
          Polynomial.coeff_add, Polynomial.coeff_C_zero, Polynomial.coeff_X_mul_zero,
          Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
      · simp only [pow_one, hΔ1, ytan, Polynomial.coeff_add, Polynomial.coeff_C_succ,
          Polynomial.coeff_X_mul, Polynomial.coeff_C_zero, zero_add, ε1, Q1]
        ring
      · simp only [hΔ2, ytan, Polynomial.coeff_add, Polynomial.coeff_C_succ,
          Polynomial.coeff_X_mul, zero_add, Q2]
      · simp only [hΔ3, ytan, Polynomial.coeff_add, Polynomial.coeff_C_succ,
          Polynomial.coeff_X_mul, zero_add, Q3]
      · omega
    | 3 => rfl
  have hε1_mod : 1 ≤ N → ∀ u : Fin 2 →₀ ℕ, EqMod (N - 1) (ε1.coeff u) 0 := by
    intro hN1 u
    have hS1_eq : S.coeff 1 = MvPolynomial.C lam * ε1 := by
      rw [hS_mod4 1 (by omega)]
      have hlin : (MvPolynomial.eval₂ (Polynomial.C.comp (MvPolynomial.C.comp MvPolynomial.C))
            (Function.update ytan 2 (ytan 2 + Δ)) g).coeff 1 =
          (lineTaylor (MvPolynomial.C.comp MvPolynomial.C) xvec
            (Function.update wtan 2 (wtan 2 + ε1)) g).coeff 1 := by
        refine eval₂_poly_mod 1 _ _ _ (fun i j hj ↦ ?_) g 1 le_rfl
        match i with
        | 0 => rfl
        | 1 => rfl
        | 2 =>
          simp only [Function.update_self, ytan, Polynomial.coeff_add]
          rcases j with _ | _ | j
          · simp only [hΔ0, add_zero, Polynomial.coeff_C_zero, Polynomial.coeff_X_mul_zero]
          · simp only [hΔ1, Polynomial.coeff_C_succ, Polynomial.coeff_X_mul,
              Polynomial.coeff_C_zero, zero_add]
          · omega
        | 3 => rfl
      rw [hlin, coeff_one_lineTaylor]
      have hx_eval : ∀ i : Fin 4,
          MvPolynomial.eval₂ (MvPolynomial.C.comp MvPolynomial.C) xvec (MvPolynomial.pderiv i g) =
            MvPolynomial.C (evZ (MvPolynomial.pderiv i g)) := fun i ↦ by
        have hh : MvPolynomial.eval₂Hom (MvPolynomial.C.comp MvPolynomial.C) xvec =
            MvPolynomial.C.comp evZ := by
          apply MvPolynomial.ringHom_ext
          · intro c; simp [evZ, evalZ_def]
          · intro j; fin_cases j <;> simp [xvec, evZ, evalZ_def]
        exact RingHom.congr_fun hh (MvPolynomial.pderiv i g)
      simp_rw [hx_eval]
      rw [Fin.sum_univ_four]
      simp only [Function.update_of_ne (show (0 : Fin 4) ≠ 2 by decide),
        Function.update_of_ne (show (1 : Fin 4) ≠ 2 by decide),
        Function.update_self,
        Function.update_of_ne (show (3 : Fin 4) ≠ 2 by decide),
        wtan, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons, Matrix.cons_val_three, lam]
      ring
    have hS1_zero : EqMod (N - 1) ((S.coeff 1).coeff u) 0 := by
      rw [hS_coeff 1, pow_one, MvPolynomial.coeff_C_mul]
      simpa using eqMod_mul (eqMod_refl (N - 1) lam) (shiftA_eqMod_zero hN1 hfg u)
    rw [hS1_eq, MvPolynomial.coeff_C_mul] at hS1_zero
    exact eqMod_zero_of_mul_unit hlam_ne hS1_zero
  have hΔ2_mod : 1 ≤ N → PolyEqMod (N - 1) (Δ * Δ) 0 := by
    intro hN1 j hj u
    have hΔ2_eq : Δ * Δ =
        Polynomial.X ^ 2 * Polynomial.C (ε1 * ε1) +
        Polynomial.X ^ 3 * Polynomial.C (2 * ε1 * (MvPolynomial.C (lam ^ 2) * Q2)) +
        Polynomial.X ^ 4 * (Polynomial.C (MvPolynomial.C (lam ^ 2) * Q2) ^ 2 +
          2 * Polynomial.C ε1 * Polynomial.C (MvPolynomial.C (lam ^ 3) * Q3) +
          2 * Polynomial.X * Polynomial.C (MvPolynomial.C (lam ^ 2) * Q2) *
            Polynomial.C (MvPolynomial.C (lam ^ 3) * Q3) +
          Polynomial.X ^ 2 * Polynomial.C (MvPolynomial.C (lam ^ 3) * Q3) ^ 2) := by
      dsimp only [Δ]
      simp only [map_mul, map_ofNat]
      ring
    rw [hΔ2_eq]
    have hzero_rhs :
        (((0 : Polynomial (MvPolynomial (Fin 2)
          (MvPolynomial (Fin 2) K))).coeff j).coeff u) = 0 := by
      simp
    rw [hzero_rhs]
    rcases j with _ | _ | _ | _ | j
    · simp only [Polynomial.coeff_add, Polynomial.coeff_X_pow_mul', show ¬ (2 : ℕ) ≤ 0 by omega,
        show ¬ (3 : ℕ) ≤ 0 by omega, show ¬ (4 : ℕ) ≤ 0 by omega, ↓reduceIte, add_zero,
        AddMonoidAlgebra.coeff_zero, zero_apply]
      exact eqMod_refl _ 0
    · simp only [Polynomial.coeff_add, Polynomial.coeff_X_pow_mul', show ¬ (2 : ℕ) ≤ 1 by omega,
        show ¬ (3 : ℕ) ≤ 1 by omega, show ¬ (4 : ℕ) ≤ 1 by omega, ↓reduceIte, add_zero,
        AddMonoidAlgebra.coeff_zero, zero_apply]
      exact eqMod_refl _ 0
    · simp only [Polynomial.coeff_add, Polynomial.coeff_X_pow_mul', show (2 : ℕ) ≤ 2 by omega,
        show ¬ (3 : ℕ) ≤ 2 by omega, show ¬ (4 : ℕ) ≤ 2 by omega, ↓reduceIte, tsub_self,
        Polynomial.coeff_C_zero, add_zero]
      rw [MvPolynomial.coeff_mul]
      intro s hs
      rw [MvPolynomial.coeff_sum]
      simp only [AddMonoidAlgebra.coeff_zero, zero_apply]
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      have := eqMod_mul (hε1_mod hN1 x.1) (eqMod_refl (N - 1) (ε1.coeff x.2)) s hs
      simpa using this
    · simp only [Polynomial.coeff_add, Polynomial.coeff_X_pow_mul', show (2 : ℕ) ≤ 3 by omega,
        show (3 : ℕ) ≤ 3 by omega, show ¬ (4 : ℕ) ≤ 3 by omega, ↓reduceIte,
        show (3 : ℕ) - 2 = 1 by omega, tsub_self, Polynomial.coeff_C_succ,
        Polynomial.coeff_C_zero, zero_add, add_zero]
      rw [MvPolynomial.coeff_mul]
      intro s hs
      rw [MvPolynomial.coeff_sum]
      simp only [AddMonoidAlgebra.coeff_zero, zero_apply]
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      have h2ε : EqMod (N - 1) ((2 * ε1).coeff x.1) 0 := by
        rw [show (2 : MvPolynomial (Fin 2) (MvPolynomial (Fin 2) K)) * ε1 =
          MvPolynomial.C (2 : MvPolynomial (Fin 2) K) * ε1 by simp only [map_ofNat],
          MvPolynomial.coeff_C_mul]
        simpa using eqMod_mul (eqMod_refl (N - 1) 2) (hε1_mod hN1 x.1)
      have := eqMod_mul h2ε (eqMod_refl (N - 1) ((MvPolynomial.C (lam ^ 2) * Q2).coeff x.2)) s hs
      simpa using this
    · omega
  let D2_poly : Polynomial (MvPolynomial (Fin 2) (MvPolynomial (Fin 2) K)) :=
    lineTaylor (MvPolynomial.C.comp MvPolynomial.C) xvec wtan (MvPolynomial.pderiv 2 g)
  have hD2_0 : D2_poly.coeff 0 = MvPolynomial.C lam := by
    rw [coeff_zero_lineTaylor]
    have hh : MvPolynomial.eval₂Hom (MvPolynomial.C.comp MvPolynomial.C) xvec =
        MvPolynomial.C.comp evZ := by
      apply MvPolynomial.ringHom_ext
      · intro c; simp [evZ, evalZ_def]
      · intro j; fin_cases j <;> simp [xvec, evZ, evalZ_def]
    exact RingHom.congr_fun hh (MvPolynomial.pderiv 2 g)
  have hD2_1_hom : (D2_poly.coeff 1).IsHomogeneous 1 := by
    rw [coeff_one_lineTaylor]
    have hterm : ∀ i : Fin 4,
        (MvPolynomial.eval₂ (MvPolynomial.C.comp MvPolynomial.C) xvec
            (MvPolynomial.pderiv i (MvPolynomial.pderiv 2 g)) * wtan i).IsHomogeneous 1 := by
      intro i
      have hh : MvPolynomial.eval₂Hom (MvPolynomial.C.comp MvPolynomial.C) xvec =
          MvPolynomial.C.comp evZ := by
        apply MvPolynomial.ringHom_ext
        · intro c; simp [evZ, evalZ_def]
        · intro j; fin_cases j <;> simp [xvec, evZ, evalZ_def]
      rw [show MvPolynomial.eval₂ (MvPolynomial.C.comp MvPolynomial.C) xvec
          (MvPolynomial.pderiv i (MvPolynomial.pderiv 2 g)) =
          MvPolynomial.C (evZ (MvPolynomial.pderiv i (MvPolynomial.pderiv 2 g))) from
        RingHom.congr_fun hh _]
      have hwt : (wtan i).IsHomogeneous 1 := by
        fin_cases i
        · simpa [wtan] using (MvPolynomial.isHomogeneous_X _ (0 : Fin 2)).mul
            (MvPolynomial.isHomogeneous_C (Fin 2) lam)
        · simpa [wtan] using (MvPolynomial.isHomogeneous_X _ (1 : Fin 2)).mul
            (MvPolynomial.isHomogeneous_C (Fin 2) lam)
        · dsimp only [wtan]
          refine MvPolynomial.IsHomogeneous.neg (MvPolynomial.IsHomogeneous.add ?_ ?_)
          · simpa using (MvPolynomial.isHomogeneous_X _ (0 : Fin 2)).mul
              (MvPolynomial.isHomogeneous_C (Fin 2) (evZ (MvPolynomial.pderiv 0 g)))
          · simpa using (MvPolynomial.isHomogeneous_X _ (1 : Fin 2)).mul
              (MvPolynomial.isHomogeneous_C (Fin 2) (evZ (MvPolynomial.pderiv 1 g)))
        · simpa [wtan] using MvPolynomial.isHomogeneous_zero _ _ 1
      simpa using (MvPolynomial.isHomogeneous_C (Fin 2) _).mul hwt
    exact MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ ↦ hterm i
  have hP2_rel : 2 ≤ N → ∀ u : Fin 2 →₀ ℕ,
      EqMod (N - 2) ((P_graph.coeff 2).coeff u) (-(lam ^ 3) * Q2.coeff u) := by
    intro hN2 u
    have hN1 : 1 ≤ N := by omega
    have htay := eval₂_taylor_X2_shift (Polynomial.C.comp (MvPolynomial.C.comp MvPolynomial.C))
      ytan Δ (hΔ2_mod hN1) g 2 (by omega) u
    rw [← hS_mod4 2 (by omega)] at htay
    have hS2_zero : EqMod (N - 2) ((S.coeff 2).coeff u) 0 := by
      rw [hS_coeff 2, MvPolynomial.coeff_C_mul]
      simpa using eqMod_mul (eqMod_refl (N - 2) (lam ^ 2)) (shiftA_eqMod_zero hN2 hfg u)
    have htay2 : EqMod (N - 2) ((S.coeff 2).coeff u)
        (((P_graph + D2_poly * Δ).coeff 2).coeff u) := by
      have hmono := eqMod_mono (show N - 2 ≤ N - 1 by omega) htay
      simpa only [hP_graph, D2_poly, lineTaylor_def, MvPolynomial.coe_eval₂Hom, ytan] using hmono
    have hD2Δ_2 : ((D2_poly * Δ).coeff 2).coeff u =
        (D2_poly.coeff 1 * ε1).coeff u + lam ^ 3 * Q2.coeff u := by
      rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ,
        Finset.Nat.antidiagonal_zero, Finset.sum_singleton]
      rw [hΔ0, hΔ1, hΔ2, hD2_0, mul_zero, add_zero, ← mul_assoc, ← map_mul,
        show lam * lam ^ 2 = lam ^ 3 by ring]
      simp only [AddMonoidAlgebra.coeff_add, add_apply, MvPolynomial.coeff_C_mul]
      ring
    have hε_term : EqMod (N - 2) ((D2_poly.coeff 1 * ε1).coeff u) 0 := by
      rw [MvPolynomial.coeff_mul]
      intro s hs
      rw [MvPolynomial.coeff_sum]
      simp only [AddMonoidAlgebra.coeff_zero, zero_apply]
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      have := eqMod_mul (eqMod_refl (N - 2) ((D2_poly.coeff 1).coeff x.1))
        (eqMod_mono (show N - 2 ≤ N - 1 by omega) (hε1_mod hN1 x.2)) s hs
      simpa using this
    have hsum0 : EqMod (N - 2) ((P_graph.coeff 2).coeff u + lam ^ 3 * Q2.coeff u) 0 := by
      have h1 := eqMod_trans (eqMod_symm htay2) hS2_zero
      rw [Polynomial.coeff_add, AddMonoidAlgebra.coeff_add, add_apply, hD2Δ_2] at h1
      have h2 := eqMod_sub h1 hε_term
      have heq : (P_graph.coeff 2).coeff u +
            ((D2_poly.coeff 1 * ε1).coeff u + lam ^ 3 * Q2.coeff u) -
            (D2_poly.coeff 1 * ε1).coeff u =
          (P_graph.coeff 2).coeff u + lam ^ 3 * Q2.coeff u := by ring
      rwa [heq, sub_zero] at h2
    have hres := eqMod_sub hsum0 (eqMod_refl (N - 2) (lam ^ 3 * Q2.coeff u))
    have hl : (P_graph.coeff 2).coeff u + lam ^ 3 * Q2.coeff u - lam ^ 3 * Q2.coeff u =
        (P_graph.coeff 2).coeff u := by ring
    have hr : (0 : MvPolynomial (Fin 2) K) - lam ^ 3 * Q2.coeff u = -(lam ^ 3) * Q2.coeff u := by
      ring
    rwa [hl, hr] at hres
  have hP2_coeff : ∀ u : Fin 2 →₀ ℕ,
      (P_graph.coeff 2).coeff u = evZ ((surfP2 g).coeff u) := by
    intro u
    rw [surfP2_def, Polynomial.coeff_map, MvPolynomial.coeff_map]
  have hP3_coeff : ∀ u : Fin 2 →₀ ℕ,
      (P_graph.coeff 3).coeff u = evZ ((surfP3 g).coeff u) := by
    intro u
    rw [surfP3_def, Polynomial.coeff_map, MvPolynomial.coeff_map]
  constructor
  · intro hN2
    refine ⟨?_, ?_, ?_⟩
    · simpa only [hP2_coeff, surfA_def, graphQ20, Q2] using hP2_rel hN2 (m2 2 0)
    · simpa only [hP2_coeff, surfB_def, graphQ11, Q2] using hP2_rel hN2 (m2 1 1)
    · simpa only [hP2_coeff, surfC_def, graphQ02, Q2] using hP2_rel hN2 (m2 0 2)
  · intro hN3
    have hN1 : 1 ≤ N := by omega
    have hN2 : 2 ≤ N := by omega
    let L1 := D2_poly.coeff 1
    let ℓ₀ : MvPolynomial (Fin 2) K := L1.coeff (m2 1 0)
    let ℓ₁ : MvPolynomial (Fin 2) K := L1.coeff (m2 0 1)
    have hL1_eq : L1 = MvPolynomial.C ℓ₀ * MvPolynomial.X 0 +
        MvPolynomial.C ℓ₁ * MvPolynomial.X 1 := by
      apply MvPolynomial.ext
      intro u
      simp only [AddMonoidAlgebra.coeff_add, add_apply, MvPolynomial.coeff_C_mul,
        MvPolynomial.coeff_X]
      by_cases hdeg : u 0 + u 1 = 1
      · have h01 : (u 0 = 1 ∧ u 1 = 0) ∨ (u 0 = 0 ∧ u 1 = 1) := by omega
        rcases h01 with ⟨a, b⟩ | ⟨a, b⟩
        · have hu : u = m2 1 0 := by ext i; fin_cases i <;> simp [m2_def, a, b]
          have h0 : Finsupp.single (0 : Fin 2) 1 = u := by rw [hu]; simp [m2_def]
          have h1 : u ≠ Finsupp.single (1 : Fin 2) 1 := by
            intro h; have := congrArg (fun q : Fin 2 →₀ ℕ ↦ q 0) h; simp [a] at this
          simp only [h0, h1, ↓reduceIte, mul_one, mul_zero, add_zero]
          rw [hu]
        · have hu : u = m2 0 1 := by ext i; fin_cases i <;> simp [m2_def, a, b]
          have h0 : u ≠ Finsupp.single (0 : Fin 2) 1 := by
            intro h; have := congrArg (fun q : Fin 2 →₀ ℕ ↦ q 0) h; simp [a] at this
          have h1 : Finsupp.single (1 : Fin 2) 1 = u := by rw [hu]; simp [m2_def]
          simp only [h0, h1, ↓reduceIte, mul_one, mul_zero, zero_add]
          rw [hu]
      · have hwt : Finsupp.degree u ≠ 1 := by
          rw [Finsupp.degree_apply,
            Finset.sum_subset (Finset.subset_univ _)
              (fun i _ hi ↦ Finsupp.notMem_support_iff.mp hi),
            Fin.sum_univ_two]
          exact hdeg
        rw [hD2_1_hom.coeff_eq_zero hwt]
        have h0 : u ≠ Finsupp.single (0 : Fin 2) 1 := by
          intro h; apply hdeg; rw [h]; simp
        have h1 : u ≠ Finsupp.single (1 : Fin 2) 1 := by
          intro h; apply hdeg; rw [h]; simp
        simp [h0, h1]
    have hP3_rel : ∀ u : Fin 2 →₀ ℕ,
        EqMod (N - 3) (lam * (P_graph.coeff 3).coeff u)
          (-(lam ^ 5) * Q3.coeff u + (L1 * P_graph.coeff 2).coeff u) := by
      intro u
      have htay := eval₂_taylor_X2_shift (Polynomial.C.comp (MvPolynomial.C.comp MvPolynomial.C))
        ytan Δ (hΔ2_mod hN1) g 3 (by omega) u
      rw [← hS_mod4 3 (by omega)] at htay
      have hS3_zero : EqMod (N - 3) ((S.coeff 3).coeff u) 0 := by
        rw [hS_coeff 3, MvPolynomial.coeff_C_mul]
        simpa using eqMod_mul (eqMod_refl (N - 3) (lam ^ 3)) (shiftA_eqMod_zero hN3 hfg u)
      have htay3 : EqMod (N - 3) ((S.coeff 3).coeff u)
          (((P_graph + D2_poly * Δ).coeff 3).coeff u) := by
        have hmono := eqMod_mono (show N - 3 ≤ N - 1 by omega) htay
        simpa only [hP_graph, D2_poly, lineTaylor_def, MvPolynomial.coe_eval₂Hom, ytan] using hmono
      have hD2Δ_3 : ((D2_poly * Δ).coeff 3).coeff u =
          (D2_poly.coeff 2 * ε1).coeff u + (L1 * (MvPolynomial.C (lam ^ 2) * Q2)).coeff u +
            lam ^ 4 * Q3.coeff u := by
        rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_succ,
          Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ,
          Finset.Nat.antidiagonal_zero, Finset.sum_singleton]
        rw [hΔ0, hΔ1, hΔ2, hΔ3, hD2_0, mul_zero, add_zero, ← mul_assoc, ← map_mul,
          show lam * lam ^ 3 = lam ^ 4 by ring]
        simp only [AddMonoidAlgebra.coeff_add, add_apply, MvPolynomial.coeff_C_mul, L1]
        ring
      have hε_term : EqMod (N - 3) ((D2_poly.coeff 2 * ε1).coeff u) 0 := by
        rw [MvPolynomial.coeff_mul]
        intro s hs
        rw [MvPolynomial.coeff_sum]
        simp only [AddMonoidAlgebra.coeff_zero, zero_apply]
        refine Finset.sum_eq_zero fun x _ ↦ ?_
        have := eqMod_mul (eqMod_refl (N - 3) ((D2_poly.coeff 2).coeff x.1))
          (eqMod_mono (show N - 3 ≤ N - 1 by omega) (hε1_mod hN1 x.2)) s hs
        simpa using this
      have hsum0 : EqMod (N - 3)
          ((P_graph.coeff 3).coeff u + (L1 * (MvPolynomial.C (lam ^ 2) * Q2)).coeff u +
            lam ^ 4 * Q3.coeff u) 0 := by
        have h1 := eqMod_trans (eqMod_symm htay3) hS3_zero
        rw [Polynomial.coeff_add, AddMonoidAlgebra.coeff_add, add_apply, hD2Δ_3] at h1
        have h2 := eqMod_sub h1 hε_term
        have heq : (P_graph.coeff 3).coeff u +
              ((D2_poly.coeff 2 * ε1).coeff u + (L1 * (MvPolynomial.C (lam ^ 2) * Q2)).coeff u +
                lam ^ 4 * Q3.coeff u) -
              (D2_poly.coeff 2 * ε1).coeff u =
            (P_graph.coeff 3).coeff u + (L1 * (MvPolynomial.C (lam ^ 2) * Q2)).coeff u +
              lam ^ 4 * Q3.coeff u := by ring
        rwa [heq, sub_zero] at h2
      have hmul_lam := eqMod_mul (eqMod_refl (N - 3) lam) hsum0
      have hL1_mul : EqMod (N - 3)
          (lam * (L1 * (MvPolynomial.C (lam ^ 2) * Q2)).coeff u)
          (-((L1 * P_graph.coeff 2).coeff u)) := by
        have hl1 : lam * (L1 * (MvPolynomial.C (lam ^ 2) * Q2)).coeff u =
            (L1 * (MvPolynomial.C (lam ^ 3) * Q2)).coeff u := by
          rw [← MvPolynomial.coeff_C_mul]
          refine congrArg
            (fun P : MvPolynomial (Fin 2) (MvPolynomial (Fin 2) K) ↦ P.coeff u) ?_
          have : (MvPolynomial.C lam : MvPolynomial (Fin 2) (MvPolynomial (Fin 2) K)) *
              MvPolynomial.C (lam ^ 2) = MvPolynomial.C (lam ^ 3) := by
            rw [← map_mul]; congr 1; ring
          calc MvPolynomial.C lam * (L1 * (MvPolynomial.C (lam ^ 2) * Q2))
              = L1 * ((MvPolynomial.C lam * MvPolynomial.C (lam ^ 2)) * Q2) := by ring
            _ = L1 * (MvPolynomial.C (lam ^ 3) * Q2) := by rw [this]
        rw [hl1, MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
        intro s hs
        rw [MvPolynomial.coeff_sum, AddMonoidAlgebra.coeff_neg, neg_apply,
          MvPolynomial.coeff_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [MvPolynomial.coeff_C_mul]
        have hrel := eqMod_mono (show N - 3 ≤ N - 2 by omega) (hP2_rel hN2 x.2)
        have hneg := eqMod_mul (eqMod_refl (N - 3) (L1.coeff x.1)) (eqMod_neg hrel) s hs
        simpa [neg_mul, mul_neg] using hneg.symm
      have h1 : EqMod (N - 3)
          (lam * (P_graph.coeff 3).coeff u + (-(L1 * P_graph.coeff 2).coeff u) +
            lam ^ 5 * Q3.coeff u) 0 := by
        have hstep : EqMod (N - 3)
            (lam * ((P_graph.coeff 3).coeff u + (L1 * (MvPolynomial.C (lam ^ 2) * Q2)).coeff u +
              lam ^ 4 * Q3.coeff u))
            (lam * (P_graph.coeff 3).coeff u + (-(L1 * P_graph.coeff 2).coeff u) +
              lam ^ 5 * Q3.coeff u) := by
          have hexp : lam * ((P_graph.coeff 3).coeff u +
                (L1 * (MvPolynomial.C (lam ^ 2) * Q2)).coeff u + lam ^ 4 * Q3.coeff u) =
              (lam * (P_graph.coeff 3).coeff u + lam ^ 5 * Q3.coeff u) +
                lam * (L1 * (MvPolynomial.C (lam ^ 2) * Q2)).coeff u := by ring
          have hexp2 : lam * (P_graph.coeff 3).coeff u + (-(L1 * P_graph.coeff 2).coeff u) +
                lam ^ 5 * Q3.coeff u =
              (lam * (P_graph.coeff 3).coeff u + lam ^ 5 * Q3.coeff u) +
                (-(L1 * P_graph.coeff 2).coeff u) := by ring
          rw [hexp, hexp2]
          exact eqMod_add (eqMod_refl (N - 3) _) hL1_mul
        exact eqMod_trans (eqMod_symm hstep) (by simpa using hmul_lam)
      have hres := eqMod_sub h1 (eqMod_refl (N - 3)
        (-(L1 * P_graph.coeff 2).coeff u + lam ^ 5 * Q3.coeff u))
      have hl : lam * (P_graph.coeff 3).coeff u + (-(L1 * P_graph.coeff 2).coeff u) +
            lam ^ 5 * Q3.coeff u - (-(L1 * P_graph.coeff 2).coeff u + lam ^ 5 * Q3.coeff u) =
          lam * (P_graph.coeff 3).coeff u := by ring
      have hr : (0 : MvPolynomial (Fin 2) K) -
            (-(L1 * P_graph.coeff 2).coeff u + lam ^ 5 * Q3.coeff u) =
          -(lam ^ 5) * Q3.coeff u + (L1 * P_graph.coeff 2).coeff u := by ring
      rwa [hl, hr] at hres
    have hL1P2 : L1 * P_graph.coeff 2 =
        MvPolynomial.C (ℓ₀ * evZ (surfA g)) * MvPolynomial.X 0 ^ 3 +
        MvPolynomial.C (ℓ₀ * evZ (surfB g) + ℓ₁ * evZ (surfA g)) * MvPolynomial.X 0 ^ 2 *
          MvPolynomial.X 1 +
        MvPolynomial.C (ℓ₀ * evZ (surfC g) + ℓ₁ * evZ (surfB g)) * MvPolynomial.X 0 *
          MvPolynomial.X 1 ^ 2 +
        MvPolynomial.C (ℓ₁ * evZ (surfC g)) * MvPolynomial.X 1 ^ 3 := by
      have hP2_eq : P_graph.coeff 2 =
          MvPolynomial.C (evZ (surfA g)) * MvPolynomial.X 0 ^ 2 +
          MvPolynomial.C (evZ (surfB g)) * MvPolynomial.X 0 * MvPolynomial.X 1 +
          MvPolynomial.C (evZ (surfC g)) * MvPolynomial.X 1 ^ 2 := by
        have h := eq_quad_of_isHomogeneous_two (isHomogeneous_surfP2 hg_hom)
        have hm := congrArg (MvPolynomial.map evZ) h
        rw [Polynomial.coeff_map]
        simpa only [map_add, map_mul, map_pow, MvPolynomial.map_C, MvPolynomial.map_X,
          surfP2_def, surfA_def, surfB_def, surfC_def] using hm
      rw [hL1_eq, hP2_eq]
      simp only [map_add, map_mul]
      ring
    have hcoeff_m2 : ∀ (w x y z : MvPolynomial (Fin 2) K) (i j : ℕ),
        (MvPolynomial.C w * MvPolynomial.X (0 : Fin 2) ^ 3 +
          MvPolynomial.C x * MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 +
          MvPolynomial.C y * MvPolynomial.X 0 * MvPolynomial.X 1 ^ 2 +
          MvPolynomial.C z * MvPolynomial.X 1 ^ 3).coeff (m2 i j) =
        (if i = 3 ∧ j = 0 then w else 0) + (if i = 2 ∧ j = 1 then x else 0) +
          (if i = 1 ∧ j = 2 then y else 0) + (if i = 0 ∧ j = 3 then z else 0) := by
      intro w x y z i j
      have hc : ∀ (c : MvPolynomial (Fin 2) K) (p q : ℕ),
          (MvPolynomial.C c * MvPolynomial.X (0 : Fin 2) ^ p *
            MvPolynomial.X (1 : Fin 2) ^ q).coeff (m2 i j) =
          if i = p ∧ j = q then c else 0 := fun c p q ↦ by
        have hX : MvPolynomial.X (0 : Fin 2) ^ p * MvPolynomial.X (1 : Fin 2) ^ q =
            MvPolynomial.monomial (m2 p q) (1 : MvPolynomial (Fin 2) K) := by
          rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
            MvPolynomial.monomial_mul_monomial, mul_one]; rfl
        rw [mul_assoc, hX, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_monomial]
        have heq : m2 i j = m2 p q ↔ i = p ∧ j = q := by
          constructor
          · intro h
            have h0 := congrArg (fun t : Fin 2 →₀ ℕ ↦ t 0) h
            have h1 := congrArg (fun t : Fin 2 →₀ ℕ ↦ t 1) h
            simp only [m2_def, add_apply, Finsupp.single_eq_same,
              Finsupp.single_eq_of_ne (show (0 : Fin 2) ≠ 1 by decide),
              Finsupp.single_eq_of_ne (show (1 : Fin 2) ≠ 0 by decide),
              add_zero, zero_add] at h0 h1
            exact ⟨h0, h1⟩
          · rintro ⟨rfl, rfl⟩; rfl
        by_cases h : i = p ∧ j = q
        · simp [h]
        · simp [mt heq.mp h, h]
      simp only [AddMonoidAlgebra.coeff_add, add_apply]
      have hw := hc w 3 0; have hx := hc x 2 1; have hy := hc y 1 2; have hz := hc z 0 3
      simp only [pow_zero, pow_one, mul_one] at hw hx hy hz
      rw [hw, hx, hy, hz]
    refine ⟨ℓ₀, ℓ₁, ?_, ?_, ?_, ?_⟩
    · have h0 := hP3_rel (m2 3 0)
      rw [hP3_coeff, hL1P2, hcoeff_m2] at h0
      simpa [surfD0_def, graphQ30, Q3, evZ] using h0
    · have h1 := hP3_rel (m2 2 1)
      rw [hP3_coeff, hL1P2, hcoeff_m2] at h1
      simpa [surfD1_def, graphQ21, Q3, evZ, add_assoc] using h1
    · have h2 := hP3_rel (m2 1 2)
      rw [hP3_coeff, hL1P2, hcoeff_m2] at h2
      simpa [surfD2_def, graphQ12, Q3, evZ, add_assoc] using h2
    · have h3 := hP3_rel (m2 0 3)
      rw [hP3_coeff, hL1P2, hcoeff_m2] at h3
      simpa [surfD3_def, graphQ03, Q3, evZ] using h3

public theorem graph_surfABC_imp_Q2_eqMod_zero {K : Type*} [Field K] {e N : ℕ} (hN : 2 ≤ N)
    {g : MvPolynomial (Fin 4) K} (hg_hom : g.IsHomogeneous e)
    (hgz : MvPolynomial.eval ![0, 0, 0, 1] (MvPolynomial.pderiv 2 g) = 1)
    {f : MvPolynomial (Fin 2) K} (hf0 : f.coeff 0 = 0)
    (hfg : EqMod N (evalZ f g) 0)
    (hABC : g ∣ surfA g ∧ g ∣ surfB g ∧ g ∣ surfC g) :
    EqMod (N - 2) (graphQ20 f) 0 ∧ EqMod (N - 2) (graphQ11 f) 0 ∧
      EqMod (N - 2) (graphQ02 f) 0 := by
  have hrel := (graph_surfP2_surfP3_eqMod hg_hom hgz hf0 hfg).1 hN
  let lam := evalZ f (MvPolynomial.pderiv 2 g)
  have hlam0 : lam.coeff 0 = 1 := by rw [coeff_zero_evalZ hf0, hgz]
  have hunit : (-(lam ^ 3)).coeff 0 ≠ 0 := by
    rw [coeff_zero_eq_eval_zero, map_neg, map_pow, ← coeff_zero_eq_eval_zero, hlam0, one_pow]
    exact neg_ne_zero.mpr one_ne_zero
  have hdvd_zero : ∀ F, g ∣ F → EqMod (N - 2) (evalZ f F) 0 := by
    rintro F ⟨w, rfl⟩
    rw [map_mul]
    simpa using eqMod_mul (eqMod_mono (by omega) hfg) (eqMod_refl (N - 2) (evalZ f w))
  exact ⟨eqMod_zero_of_mul_unit hunit (eqMod_trans (eqMod_symm hrel.1) (hdvd_zero _ hABC.1)),
    eqMod_zero_of_mul_unit hunit (eqMod_trans (eqMod_symm hrel.2.1) (hdvd_zero _ hABC.2.1)),
    eqMod_zero_of_mul_unit hunit (eqMod_trans (eqMod_symm hrel.2.2) (hdvd_zero _ hABC.2.2))⟩

private lemma eqMod_minor0 {K : Type*} [CommRing K] {M : ℕ}
    {a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₁' d₂ d₂' d₃ d₃' : MvPolynomial (Fin 2) K}
    (ha : EqMod M a₁ a₂) (hb : EqMod M b₁ b₂) (hc : EqMod M c₁ c₂)
    (hd₁ : EqMod M d₁ d₁') (hd₂ : EqMod M d₂ d₂') (hd₃ : EqMod M d₃ d₃') :
    EqMod M (minor0 a₁ b₁ c₁ d₁ d₂ d₃) (minor0 a₂ b₂ c₂ d₁' d₂' d₃') := by
  rw [minor0_def]
  exact eqMod_add
    (eqMod_sub (eqMod_mul (eqMod_sub (eqMod_pow hb 2) (eqMod_mul ha hc)) hd₃)
      (eqMod_mul (eqMod_mul hb hc) hd₂))
    (eqMod_mul (eqMod_pow hc 2) hd₁)

private lemma eqMod_minor1 {K : Type*} [CommRing K] {M : ℕ}
    {a₁ a₂ b₁ b₂ c₁ c₂ d₀ d₀' d₂ d₂' d₃ d₃' : MvPolynomial (Fin 2) K}
    (ha : EqMod M a₁ a₂) (hb : EqMod M b₁ b₂) (hc : EqMod M c₁ c₂)
    (hd₀ : EqMod M d₀ d₀') (hd₂ : EqMod M d₂ d₂') (hd₃ : EqMod M d₃ d₃') :
    EqMod M (minor1 a₁ b₁ c₁ d₀ d₂ d₃) (minor1 a₂ b₂ c₂ d₀' d₂' d₃') := by
  rw [minor1_def]
  exact eqMod_add
    (eqMod_sub (eqMod_mul (eqMod_mul ha hb) hd₃) (eqMod_mul (eqMod_mul ha hc) hd₂))
    (eqMod_mul (eqMod_pow hc 2) hd₀)

private lemma eqMod_minor2 {K : Type*} [CommRing K] {M : ℕ}
    {a₁ a₂ b₁ b₂ c₁ c₂ d₀ d₀' d₁ d₁' d₃ d₃' : MvPolynomial (Fin 2) K}
    (ha : EqMod M a₁ a₂) (hb : EqMod M b₁ b₂) (hc : EqMod M c₁ c₂)
    (hd₀ : EqMod M d₀ d₀') (hd₁ : EqMod M d₁ d₁') (hd₃ : EqMod M d₃ d₃') :
    EqMod M (minor2 a₁ b₁ c₁ d₀ d₁ d₃) (minor2 a₂ b₂ c₂ d₀' d₁' d₃') := by
  rw [minor2_def]
  exact eqMod_add
    (eqMod_sub (eqMod_mul (eqMod_pow ha 2) hd₃) (eqMod_mul (eqMod_mul ha hc) hd₁))
    (eqMod_mul (eqMod_mul hb hc) hd₀)

private lemma eqMod_minor3 {K : Type*} [CommRing K] {M : ℕ}
    {a₁ a₂ b₁ b₂ c₁ c₂ d₀ d₀' d₁ d₁' d₂ d₂' : MvPolynomial (Fin 2) K}
    (ha : EqMod M a₁ a₂) (hb : EqMod M b₁ b₂) (hc : EqMod M c₁ c₂)
    (hd₀ : EqMod M d₀ d₀') (hd₁ : EqMod M d₁ d₁') (hd₂ : EqMod M d₂ d₂') :
    EqMod M (minor3 a₁ b₁ c₁ d₀ d₁ d₂) (minor3 a₂ b₂ c₂ d₀' d₁' d₂') := by
  rw [minor3_def]
  exact eqMod_add
    (eqMod_sub (eqMod_mul (eqMod_pow ha 2) hd₂) (eqMod_mul (eqMod_mul ha hb) hd₁))
    (eqMod_mul (eqMod_sub (eqMod_pow hb 2) (eqMod_mul ha hc)) hd₀)

public theorem graph_surfMinors_imp_eqMod_zero {K : Type*} [Field K] {e N : ℕ} (hN : 3 ≤ N)
    {g : MvPolynomial (Fin 4) K} (hg_hom : g.IsHomogeneous e)
    (hgz : MvPolynomial.eval ![0, 0, 0, 1] (MvPolynomial.pderiv 2 g) = 1)
    {f : MvPolynomial (Fin 2) K} (hf0 : f.coeff 0 = 0)
    (hfg : EqMod N (evalZ f g) 0)
    (hM : g ∣ surfMinor0 g ∧ g ∣ surfMinor1 g ∧ g ∣ surfMinor2 g ∧ g ∣ surfMinor3 g) :
    EqMod (N - 3) (minor0 (graphQ20 f) (graphQ11 f) (graphQ02 f)
      (graphQ21 f) (graphQ12 f) (graphQ03 f)) 0 ∧
    EqMod (N - 3) (minor1 (graphQ20 f) (graphQ11 f) (graphQ02 f)
      (graphQ30 f) (graphQ12 f) (graphQ03 f)) 0 ∧
    EqMod (N - 3) (minor2 (graphQ20 f) (graphQ11 f) (graphQ02 f)
      (graphQ30 f) (graphQ21 f) (graphQ03 f)) 0 ∧
    EqMod (N - 3) (minor3 (graphQ20 f) (graphQ11 f) (graphQ02 f)
      (graphQ30 f) (graphQ21 f) (graphQ12 f)) 0 := by
  have hrel := graph_surfP2_surfP3_eqMod hg_hom hgz hf0 hfg
  have h2 := hrel.1 (by omega)
  obtain ⟨ℓ₀, ℓ₁, hD0, hD1, hD2, hD3⟩ := hrel.2 hN
  let lam := evalZ f (MvPolynomial.pderiv 2 g)
  have hA := eqMod_mono (show N - 3 ≤ N - 2 by omega) h2.1
  have hB := eqMod_mono (show N - 3 ≤ N - 2 by omega) h2.2.1
  have hC := eqMod_mono (show N - 3 ≤ N - 2 by omega) h2.2.2
  have hlam0 : lam.coeff 0 = 1 := by rw [coeff_zero_evalZ hf0, hgz]
  have hunit' : ((-(lam ^ 3)) ^ 2 * -(lam ^ 5)).coeff 0 ≠ 0 := by
    rw [coeff_zero_eq_eval_zero, map_mul, map_pow, map_neg, map_neg, map_pow, map_pow,
      ← coeff_zero_eq_eval_zero, hlam0]
    norm_num
  have hdvd_zero : ∀ F, g ∣ F → EqMod (N - 3) (lam * evalZ f F) 0 := by
    rintro F ⟨w, rfl⟩
    rw [map_mul]
    have h0 : EqMod (N - 3) (evalZ f g * evalZ f w) 0 := by
      simpa using eqMod_mul (eqMod_mono (by omega) hfg) (eqMod_refl (N - 3) (evalZ f w))
    simpa using eqMod_mul (eqMod_refl (N - 3) lam) h0
  rw [add_assoc] at hD1 hD2
  have hm0_cong : EqMod (N - 3) (lam * evalZ f (surfMinor0 g))
      ((-(lam ^ 3)) ^ 2 * (-(lam ^ 5)) *
        minor0 (graphQ20 f) (graphQ11 f) (graphQ02 f)
          (graphQ21 f) (graphQ12 f) (graphQ03 f)) := by
    have hlhs : minor0 (evalZ f (surfA g)) (evalZ f (surfB g)) (evalZ f (surfC g))
        (lam * evalZ f (surfD1 g)) (lam * evalZ f (surfD2 g)) (lam * evalZ f (surfD3 g)) =
        lam * evalZ f (surfMinor0 g) := by
      simp only [surfMinor0_def, minor0_def, map_add, map_sub, map_mul, map_pow]; ring
    rw [← hlhs]
    have hstep1 := eqMod_minor0 (eqMod_refl (N - 3) (evalZ f (surfA g)))
      (eqMod_refl (N - 3) (evalZ f (surfB g))) (eqMod_refl (N - 3) (evalZ f (surfC g)))
      hD1 hD2 hD3
    rw [minor0_add_lin] at hstep1
    refine eqMod_trans hstep1 ?_
    rw [← minor0_smul]
    exact eqMod_minor0 hA hB hC (eqMod_refl _ _) (eqMod_refl _ _) (eqMod_refl _ _)
  have hm1_cong : EqMod (N - 3) (lam * evalZ f (surfMinor1 g))
      ((-(lam ^ 3)) ^ 2 * (-(lam ^ 5)) *
        minor1 (graphQ20 f) (graphQ11 f) (graphQ02 f)
          (graphQ30 f) (graphQ12 f) (graphQ03 f)) := by
    have hlhs : minor1 (evalZ f (surfA g)) (evalZ f (surfB g)) (evalZ f (surfC g))
        (lam * evalZ f (surfD0 g)) (lam * evalZ f (surfD2 g)) (lam * evalZ f (surfD3 g)) =
        lam * evalZ f (surfMinor1 g) := by
      simp only [surfMinor1_def, minor1_def, map_add, map_sub, map_mul, map_pow]; ring
    rw [← hlhs]
    have hstep1 := eqMod_minor1 (eqMod_refl (N - 3) (evalZ f (surfA g)))
      (eqMod_refl (N - 3) (evalZ f (surfB g))) (eqMod_refl (N - 3) (evalZ f (surfC g)))
      hD0 hD2 hD3
    rw [minor1_add_lin] at hstep1
    refine eqMod_trans hstep1 ?_
    rw [← minor1_smul]
    exact eqMod_minor1 hA hB hC (eqMod_refl _ _) (eqMod_refl _ _) (eqMod_refl _ _)
  have hm2_cong : EqMod (N - 3) (lam * evalZ f (surfMinor2 g))
      ((-(lam ^ 3)) ^ 2 * (-(lam ^ 5)) *
        minor2 (graphQ20 f) (graphQ11 f) (graphQ02 f)
          (graphQ30 f) (graphQ21 f) (graphQ03 f)) := by
    have hlhs : minor2 (evalZ f (surfA g)) (evalZ f (surfB g)) (evalZ f (surfC g))
        (lam * evalZ f (surfD0 g)) (lam * evalZ f (surfD1 g)) (lam * evalZ f (surfD3 g)) =
        lam * evalZ f (surfMinor2 g) := by
      simp only [surfMinor2_def, minor2_def, map_add, map_sub, map_mul, map_pow]; ring
    rw [← hlhs]
    have hstep1 := eqMod_minor2 (eqMod_refl (N - 3) (evalZ f (surfA g)))
      (eqMod_refl (N - 3) (evalZ f (surfB g))) (eqMod_refl (N - 3) (evalZ f (surfC g)))
      hD0 hD1 hD3
    rw [minor2_add_lin] at hstep1
    refine eqMod_trans hstep1 ?_
    rw [← minor2_smul]
    exact eqMod_minor2 hA hB hC (eqMod_refl _ _) (eqMod_refl _ _) (eqMod_refl _ _)
  have hm3_cong : EqMod (N - 3) (lam * evalZ f (surfMinor3 g))
      ((-(lam ^ 3)) ^ 2 * (-(lam ^ 5)) *
        minor3 (graphQ20 f) (graphQ11 f) (graphQ02 f)
          (graphQ30 f) (graphQ21 f) (graphQ12 f)) := by
    have hlhs : minor3 (evalZ f (surfA g)) (evalZ f (surfB g)) (evalZ f (surfC g))
        (lam * evalZ f (surfD0 g)) (lam * evalZ f (surfD1 g)) (lam * evalZ f (surfD2 g)) =
        lam * evalZ f (surfMinor3 g) := by
      simp only [surfMinor3_def, minor3_def, map_add, map_sub, map_mul, map_pow]; ring
    rw [← hlhs]
    have hstep1 := eqMod_minor3 (eqMod_refl (N - 3) (evalZ f (surfA g)))
      (eqMod_refl (N - 3) (evalZ f (surfB g))) (eqMod_refl (N - 3) (evalZ f (surfC g)))
      hD0 hD1 hD2
    rw [minor3_add_lin] at hstep1
    refine eqMod_trans hstep1 ?_
    rw [← minor3_smul]
    exact eqMod_minor3 hA hB hC (eqMod_refl _ _) (eqMod_refl _ _) (eqMod_refl _ _)
  exact ⟨eqMod_zero_of_mul_unit hunit' (eqMod_trans (eqMod_symm hm0_cong) (hdvd_zero _ hM.1)),
    eqMod_zero_of_mul_unit hunit' (eqMod_trans (eqMod_symm hm1_cong) (hdvd_zero _ hM.2.1)),
    eqMod_zero_of_mul_unit hunit' (eqMod_trans (eqMod_symm hm2_cong) (hdvd_zero _ hM.2.2.1)),
    eqMod_zero_of_mul_unit hunit' (eqMod_trans (eqMod_symm hm3_cong) (hdvd_zero _ hM.2.2.2))⟩

end Projectivization
