module

public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Symplectic Conjugacy and Rational Matrix Greatest Common Divisors

This module defines the `2 × 2` standard skew-symmetric matrix `PaperLib.Matrix.stdSkewTwo`
and the rational matrix greatest common divisor and primitive integer part
(`PaperLib.Matrix.intGcd`, `PaperLib.Matrix.ratGcd`, `PaperLib.Matrix.primPart`) for matrices
over `ℤ` and `ℚ`, proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.Matrix.stdSkewTwo`: the standard `2 × 2` skew-symmetric matrix `[[0, -1], [1, 0]]`.
* `PaperLib.Matrix.intGcd`: greatest common divisor of the entries of an integer matrix.
* `PaperLib.Matrix.denLcm`, `PaperLib.Matrix.clearDen`: common denominator LCM and cleared
  integer matrix of a rational matrix.
* `PaperLib.Matrix.ratGcd`, `PaperLib.Matrix.primPart`: rational matrix GCD `gcd(M) ≥ 0` and
  primitive integer matrix `M̃` satisfying `ratGcd M • M̃.map Int.cast = M`.

## Main results

* `PaperLib.Matrix.mul_stdSkewTwo_mul_transpose`: the `2 × 2` symplectic conjugacy identity
  `M * stdSkewTwo R * Mᵀ = M.det • stdSkewTwo R`.
* `PaperLib.Matrix.ratGcd_smul_primPart`, `PaperLib.Matrix.intGcd_primPart`,
  `PaperLib.Matrix.primPart_ne_zero`: canonical decomposition
  `ratGcd M • (primPart M).map Int.cast = M` and primitivity `intGcd (primPart M) = 1` for
  `M ≠ 0`.
* `PaperLib.Matrix.ratGcd_smul_prim_intMatrix`, `PaperLib.Matrix.primPart_smul_prim_intMatrix`:
  recovery of `r > 0` and `M` on `r • M.map Int.cast` when `intGcd M = 1`.
* `PaperLib.Matrix.mulVec_mem_int_iff_primPart`: characterization of `M *ᵥ v ∈ ℤᵐ` via
  `((ratGcd M).den : ℤ) ∣ (primPart M *ᵥ v) i`.

## References

* H. Cohen, *A Course in Computational Algebraic Number Theory*, Springer, 1993.
  DOI: `10.1007/978-3-662-02945-9`.
* Y. Kitaoka, *Arithmetic of Quadratic Forms*, Cambridge University Press, 1993.
  DOI: `10.1017/cbo9780511666155`.
* J. H. Conway and N. J. A. Sloane, *Sphere Packings, Lattices and Groups*, Springer, 1999.
  DOI: `10.1007/978-1-4757-6568-7`.
* O. T. O'Meara, *Introduction to Quadratic Forms*, Springer, 1973.
  DOI: `10.1007/978-3-662-41922-9`.
* Seungwon Jung, *Stop using Landau gauge for Tight-binding Models*, arXiv:2410.11909 (2024)
  (source licensed under CC BY 4.0).
-/

public section

open scoped Matrix

namespace PaperLib.Matrix

/-- Standard `2 × 2` skew-symmetric symplectic matrix `[[0, -1], [1, 0]]`. -/
def stdSkewTwo (R : Type*) [Ring R] : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then -1 else if i = 1 ∧ j = 0 then 1 else 0

lemma stdSkewTwo_def (R : Type*) [Ring R] :
    stdSkewTwo R =
      Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then -1 else if i = 1 ∧ j = 0 then 1 else 0 := by
  rw [stdSkewTwo]

@[simp]
lemma stdSkewTwo_apply {R : Type*} [Ring R] (i j : Fin 2) :
    stdSkewTwo R i j = if i = 0 ∧ j = 1 then -1 else if i = 1 ∧ j = 0 then 1 else 0 := by
  rw [stdSkewTwo]
  rfl

/-- Symplectic conjugacy identity `M * J * Mᵀ = M.det • J` for any `2 × 2` matrix `M` over a
commutative ring. -/
theorem mul_stdSkewTwo_mul_transpose {R : Type*} [CommRing R] (M : Matrix (Fin 2) (Fin 2) R) :
    M * stdSkewTwo R * Mᵀ = M.det • stdSkewTwo R := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.det_fin_two] <;> ring

section RationalGcd

private lemma nat_mul_finset_gcd {ι : Type*} (c : ℕ) (s : Finset ι) (f : ι → ℕ) :
    c * s.gcd f = s.gcd (fun x ↦ c * f x) := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp only [zero_mul]
    symm
    exact Finset.gcd_eq_zero_iff.mpr fun _ _ ↦ rfl
  · have hc_pos : 0 < c := Nat.pos_of_ne_zero hc
    refine Nat.dvd_antisymm
      (Finset.dvd_gcd fun x hx ↦ mul_dvd_mul_left c (Finset.gcd_dvd hx)) ?_
    have hcdvd : c ∣ s.gcd (fun x ↦ c * f x) := Finset.dvd_gcd fun x _ ↦ dvd_mul_right c (f x)
    obtain ⟨k, hk⟩ := hcdvd
    rw [hk]
    exact mul_dvd_mul_left c (Finset.dvd_gcd fun x hx ↦
      Nat.dvd_of_mul_dvd_mul_left hc_pos (hk ▸ Finset.gcd_dvd hx))

variable {m n : ℕ}

/-- Greatest common divisor of the absolute values of all entries of an integer matrix. -/
def intGcd (M : Matrix (Fin m) (Fin n) ℤ) : ℕ :=
  Finset.univ.gcd fun p : Fin m × Fin n ↦ (M p.1 p.2).natAbs

lemma intGcd_def (M : Matrix (Fin m) (Fin n) ℤ) :
    intGcd M = Finset.univ.gcd fun p : Fin m × Fin n ↦ (M p.1 p.2).natAbs := by
  rw [intGcd]

/-- Least common multiple of the denominators of all entries of a rational matrix. -/
def denLcm (M : Matrix (Fin m) (Fin n) ℚ) : ℕ :=
  Finset.univ.lcm fun p : Fin m × Fin n ↦ (M p.1 p.2).den

lemma denLcm_def (M : Matrix (Fin m) (Fin n) ℚ) :
    denLcm M = Finset.univ.lcm fun p : Fin m × Fin n ↦ (M p.1 p.2).den := by
  rw [denLcm]

/-- Integer matrix obtained by clearing all denominators of `M` via `denLcm M`. -/
def clearDen (M : Matrix (Fin m) (Fin n) ℚ) : Matrix (Fin m) (Fin n) ℤ :=
  Matrix.of fun i j ↦ (M i j).num * ((denLcm M / (M i j).den : ℕ) : ℤ)

lemma clearDen_def (M : Matrix (Fin m) (Fin n) ℚ) :
    clearDen M = Matrix.of fun i j ↦ (M i j).num * ((denLcm M / (M i j).den : ℕ) : ℤ) := by
  rw [clearDen]

/-- Rational greatest common divisor of a rational matrix, `gcd(clearDen M) / denLcm M ≥ 0`. -/
def ratGcd (M : Matrix (Fin m) (Fin n) ℚ) : ℚ :=
  (intGcd (clearDen M) : ℚ) / denLcm M

lemma ratGcd_def (M : Matrix (Fin m) (Fin n) ℚ) :
    ratGcd M = (intGcd (clearDen M) : ℚ) / denLcm M := by
  rw [ratGcd]

/-- Primitive integer part of a rational matrix, `clearDen M / gcd(clearDen M)`. -/
def primPart (M : Matrix (Fin m) (Fin n) ℚ) : Matrix (Fin m) (Fin n) ℤ :=
  (clearDen M).map (· / (intGcd (clearDen M) : ℤ))

lemma primPart_def (M : Matrix (Fin m) (Fin n) ℚ) :
    primPart M = (clearDen M).map (· / (intGcd (clearDen M) : ℤ)) := by
  rw [primPart]

lemma intGcd_dvd {M : Matrix (Fin m) (Fin n) ℤ} (i : Fin m) (j : Fin n) :
    (intGcd M : ℤ) ∣ M i j :=
  Int.natCast_dvd.mpr (Finset.gcd_dvd (Finset.mem_univ (i, j)))

lemma intGcd_eq_zero_iff {M : Matrix (Fin m) (Fin n) ℤ} : intGcd M = 0 ↔ M = 0 := by
  rw [intGcd, Finset.gcd_eq_zero_iff]
  constructor
  · intro h
    ext i j
    exact Int.natAbs_eq_zero.mp (h (i, j) (Finset.mem_univ (i, j)))
  · intro h p _
    rw [h, Matrix.zero_apply, Int.natAbs_zero]

@[simp]
lemma intGcd_zero : intGcd (0 : Matrix (Fin m) (Fin n) ℤ) = 0 :=
  intGcd_eq_zero_iff.mpr rfl

lemma denLcm_ne_zero (M : Matrix (Fin m) (Fin n) ℚ) : denLcm M ≠ 0 :=
  Finset.lcm_ne_zero_iff.mpr fun p _ ↦ (M p.1 p.2).den_nz

lemma denLcm_pos (M : Matrix (Fin m) (Fin n) ℚ) : 0 < denLcm M :=
  Nat.pos_of_ne_zero (denLcm_ne_zero M)

lemma den_dvd_denLcm (M : Matrix (Fin m) (Fin n) ℚ) (i : Fin m) (j : Fin n) :
    (M i j).den ∣ denLcm M :=
  Finset.dvd_lcm (Finset.mem_univ (i, j))

lemma clearDen_apply_eq (M : Matrix (Fin m) (Fin n) ℚ) (i : Fin m) (j : Fin n) :
    (clearDen M i j : ℚ) = (denLcm M : ℚ) * M i j := by
  obtain ⟨k, hk⟩ := den_dvd_denLcm M i j
  have hden_pos : 0 < (M i j).den := (M i j).pos
  have hdiv : denLcm M / (M i j).den = k := by
    rw [hk]
    exact Nat.mul_div_cancel_left k hden_pos
  simp only [clearDen, Matrix.of_apply, hdiv]
  have hmul : M i j * ((M i j).den : ℚ) = ((M i j).num : ℚ) := Rat.mul_den_eq_num (M i j)
  rw [hk]
  push_cast
  calc
    ((M i j).num : ℚ) * (k : ℚ) = (M i j * ((M i j).den : ℚ)) * (k : ℚ) := by rw [hmul]
    _ = ((M i j).den : ℚ) * (k : ℚ) * M i j := by ring

lemma clearDen_eq_zero_iff (M : Matrix (Fin m) (Fin n) ℚ) : clearDen M = 0 ↔ M = 0 := by
  have hlcm_ne : (denLcm M : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (denLcm_ne_zero M)
  constructor
  · intro h
    ext i j
    have h0 : (clearDen M i j : ℚ) = 0 := by rw [h, Matrix.zero_apply, Int.cast_zero]
    rw [clearDen_apply_eq, mul_eq_zero] at h0
    exact h0.resolve_left hlcm_ne
  · intro h
    ext i j
    have h0 : (clearDen M i j : ℚ) = 0 := by
      rw [clearDen_apply_eq, h, Matrix.zero_apply, mul_zero]
    exact Int.cast_eq_zero.mp h0

@[simp]
lemma clearDen_zero : clearDen (0 : Matrix (Fin m) (Fin n) ℚ) = 0 :=
  (clearDen_eq_zero_iff 0).mpr rfl

/-- Nonnegativity `0 ≤ ratGcd M` of the rational matrix GCD. -/
lemma ratGcd_nonneg (M : Matrix (Fin m) (Fin n) ℚ) : 0 ≤ ratGcd M :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- Vanishing characterization `ratGcd M = 0 ↔ M = 0`. -/
lemma ratGcd_eq_zero_iff (M : Matrix (Fin m) (Fin n) ℚ) : ratGcd M = 0 ↔ M = 0 := by
  rw [ratGcd, div_eq_zero_iff, Nat.cast_eq_zero, Nat.cast_eq_zero]
  simp [denLcm_ne_zero M, intGcd_eq_zero_iff, clearDen_eq_zero_iff]

@[simp]
lemma ratGcd_zero : ratGcd (0 : Matrix (Fin m) (Fin n) ℚ) = 0 :=
  (ratGcd_eq_zero_iff 0).mpr rfl

/-- Positivity characterization `0 < ratGcd M ↔ M ≠ 0`. -/
lemma ratGcd_pos_iff (M : Matrix (Fin m) (Fin n) ℚ) : 0 < ratGcd M ↔ M ≠ 0 := by
  rw [lt_iff_le_and_ne, ne_comm]
  simp [ratGcd_nonneg, ratGcd_eq_zero_iff]

@[simp]
lemma primPart_zero : primPart (0 : Matrix (Fin m) (Fin n) ℚ) = 0 := by
  ext i j
  simp [primPart, clearDen_zero]

/-- Decomposition `ratGcd M • (primPart M).map Int.cast = M`. -/
theorem ratGcd_smul_primPart (M : Matrix (Fin m) (Fin n) ℚ) :
    ratGcd M • (primPart M).map (Int.cast : ℤ → ℚ) = M := by
  by_cases hM : M = 0
  · subst hM
    have h0 : clearDen (0 : Matrix (Fin m) (Fin n) ℚ) = 0 := (clearDen_eq_zero_iff 0).mpr rfl
    ext i j
    simp [ratGcd, h0, intGcd_eq_zero_iff.mpr rfl]
  · have hg_ne : intGcd (clearDen M) ≠ 0 :=
      mt intGcd_eq_zero_iff.mp (mt (clearDen_eq_zero_iff M).mp hM)
    have hlcm_ne : (denLcm M : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (denLcm_ne_zero M)
    ext i j
    simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, ratGcd, primPart]
    obtain ⟨k, hk⟩ := intGcd_dvd (M := clearDen M) i j
    have hdiv : clearDen M i j / (intGcd (clearDen M) : ℤ) = k := by
      rw [hk]
      exact Int.mul_ediv_cancel_left k (Int.natCast_ne_zero.mpr hg_ne)
    rw [hdiv, div_mul_eq_mul_div, ← Int.cast_natCast (intGcd (clearDen M)), ← Int.cast_mul, ← hk,
      clearDen_apply_eq, mul_div_cancel_left₀ _ hlcm_ne]

/-- Primitivity `intGcd (primPart M) = 1` for every nonzero rational matrix `M`. -/
lemma intGcd_primPart {M : Matrix (Fin m) (Fin n) ℚ} (hM : M ≠ 0) :
    intGcd (primPart M) = 1 := by
  have hg_ne : intGcd (clearDen M) ≠ 0 :=
    mt intGcd_eq_zero_iff.mp (mt (clearDen_eq_zero_iff M).mp hM)
  have hg_pos : 0 < intGcd (clearDen M) := Nat.pos_of_ne_zero hg_ne
  have hmul : intGcd (clearDen M) * intGcd (primPart M) = intGcd (clearDen M) * 1 := by
    rw [mul_one, intGcd, intGcd, nat_mul_finset_gcd]
    refine Finset.gcd_congr rfl fun p _ ↦ ?_
    obtain ⟨k, hk⟩ := intGcd_dvd (M := clearDen M) p.1 p.2
    have hdiv : primPart M p.1 p.2 = k := by
      change clearDen M p.1 p.2 / (intGcd (clearDen M) : ℤ) = k
      rw [hk]
      exact Int.mul_ediv_cancel_left k (Int.natCast_ne_zero.mpr hg_ne)
    rw [hdiv, hk, Int.natAbs_mul, Int.natAbs_natCast]
    rfl
  exact Nat.mul_left_cancel hg_pos hmul

/-- Nonzeroness `primPart M ≠ 0` for every nonzero rational matrix `M`. -/
lemma primPart_ne_zero {M : Matrix (Fin m) (Fin n) ℚ} (hM : M ≠ 0) : primPart M ≠ 0 := by
  intro h0
  have h1 := intGcd_primPart hM
  rw [h0, intGcd_eq_zero_iff.mpr rfl] at h1
  exact one_ne_zero h1.symm

/-- Rational GCD of a positive scalar multiple of a primitive integer matrix. -/
theorem ratGcd_smul_prim_intMatrix {M : Matrix (Fin m) (Fin n) ℤ} (hM : intGcd M = 1)
    {r : ℚ} (hr : 0 < r) :
    ratGcd (r • M.map (Int.cast : ℤ → ℚ)) = r := by
  set N : Matrix (Fin m) (Fin n) ℚ := r • M.map (Int.cast : ℤ → ℚ)
  have hN_ne : N ≠ 0 := by
    intro h0
    have hM0 : M = 0 := by
      ext i j
      have hij : N i j = 0 := by rw [h0, Matrix.zero_apply]
      simp only [N, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, mul_eq_zero,
        Int.cast_eq_zero] at hij
      exact hij.resolve_left hr.ne'
    rw [hM0, intGcd_eq_zero_iff.mpr rfl] at hM
    exact one_ne_zero hM.symm
  have hN_pos : 0 < ratGcd N := (ratGcd_pos_iff N).mpr hN_ne
  have hrel : ratGcd N • (primPart N).map (Int.cast : ℤ → ℚ) =
      r • M.map (Int.cast : ℤ → ℚ) :=
    ratGcd_smul_primPart N
  set a : ℚ := ratGcd N / r
  have ha_pos : 0 < a := div_pos hN_pos hr
  have ha_eq : a • (primPart N).map (Int.cast : ℤ → ℚ) = M.map (Int.cast : ℤ → ℚ) := by
    ext i j
    have hij := congr_arg (fun X : Matrix (Fin m) (Fin n) ℚ ↦ X i j) hrel
    simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul] at hij ⊢
    rw [div_mul_eq_mul_div, hij, mul_div_cancel_left₀ _ hr.ne']
  have ha_int : ∀ i j, a.den ∣ (primPart N i j).natAbs := by
    intro i j
    have hij := congr_arg (fun X : Matrix (Fin m) (Fin n) ℚ ↦ X i j) ha_eq
    simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul] at hij
    have hmul : (a.num : ℚ) * (primPart N i j : ℚ) = (a.den : ℚ) * (M i j : ℚ) := by
      have ha_repr : a = (a.num : ℚ) / a.den := (Rat.num_div_den a).symm
      rw [ha_repr, div_mul_eq_mul_div, div_eq_iff (Nat.cast_ne_zero.mpr a.den_nz)] at hij
      exact hij.trans (mul_comm _ _)
    have hmul_int : a.num * primPart N i j = (a.den : ℤ) * M i j := by
      exact_mod_cast hmul
    have hdvd_abs : a.den ∣ a.num.natAbs * (primPart N i j).natAbs := by
      rw [← Int.natAbs_mul, hmul_int, Int.natAbs_mul, Int.natAbs_natCast]
      exact dvd_mul_right a.den (M i j).natAbs
    exact a.reduced.symm.dvd_of_dvd_mul_left hdvd_abs
  have ha_den_dvd : a.den ∣ intGcd (primPart N) := Finset.dvd_gcd fun p _ ↦ ha_int p.1 p.2
  rw [intGcd_primPart hN_ne, Nat.dvd_one] at ha_den_dvd
  have ha_num_eq : a = (a.num : ℚ) := by
    have h1 := (Rat.num_div_den a).symm
    rw [ha_den_dvd, Nat.cast_one, div_one] at h1
    exact h1
  have ha_num_pos : 0 < a.num := by
    have : (0 : ℚ) < a.num := ha_num_eq ▸ ha_pos
    exact_mod_cast this
  have ha_num_dvd : a.num.natAbs ∣ intGcd M := by
    refine Finset.dvd_gcd fun p _ ↦ ?_
    have hij := congr_arg (fun X : Matrix (Fin m) (Fin n) ℚ ↦ X p.1 p.2) ha_eq
    simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul] at hij
    rw [ha_num_eq] at hij
    have hmul_int : a.num * primPart N p.1 p.2 = M p.1 p.2 := by exact_mod_cast hij
    rw [← hmul_int, Int.natAbs_mul]
    exact dvd_mul_right _ _
  rw [hM, Nat.dvd_one] at ha_num_dvd
  have ha1 : a = 1 := by
    rw [ha_num_eq]
    have ha_num_one : a.num = 1 := by omega
    rw [ha_num_one, Int.cast_one]
  exact (div_eq_one_iff_eq hr.ne').mp ha1

/-- Primitive integer part of a positive scalar multiple of a primitive integer matrix. -/
theorem primPart_smul_prim_intMatrix {M : Matrix (Fin m) (Fin n) ℤ} (hM : intGcd M = 1)
    {r : ℚ} (hr : 0 < r) :
    primPart (r • M.map (Int.cast : ℤ → ℚ)) = M := by
  set N : Matrix (Fin m) (Fin n) ℚ := r • M.map (Int.cast : ℤ → ℚ)
  have hrel : ratGcd N • (primPart N).map (Int.cast : ℤ → ℚ) =
      r • M.map (Int.cast : ℤ → ℚ) :=
    ratGcd_smul_primPart N
  rw [ratGcd_smul_prim_intMatrix hM hr] at hrel
  ext i j
  have hij := congr_arg (fun X : Matrix (Fin m) (Fin n) ℚ ↦ X i j) hrel
  simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul] at hij
  exact Int.cast_injective (mul_left_cancel₀ hr.ne' hij)

/-- Characterization of `M *ᵥ v ∈ ℤᵐ` via `((ratGcd M).den : ℤ) ∣ (primPart M *ᵥ v) i`. -/
theorem mulVec_mem_int_iff_primPart (M : Matrix (Fin m) (Fin n) ℚ) (v : Fin n → ℤ) :
    (∀ i, ∃ z : ℤ, (M *ᵥ (Int.cast ∘ v)) i = z) ↔
      ∀ i, (((ratGcd M).den : ℤ) ∣ (primPart M *ᵥ v) i) := by
  have hcop : Nat.Coprime (ratGcd M).num.natAbs (ratGcd M).den := (ratGcd M).reduced
  have hdecomp : M = ratGcd M • (primPart M).map (Int.cast : ℤ → ℚ) :=
    (ratGcd_smul_primPart M).symm
  refine forall_congr' fun i ↦ ?_
  have hentry : (M *ᵥ (Int.cast ∘ v)) i =
      (((ratGcd M).num * (primPart M *ᵥ v) i : ℤ) : ℚ) / (ratGcd M).den := by
    conv_lhs => rw [hdecomp]
    simp only [Matrix.mulVec, dotProduct, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
      Function.comp_apply]
    simp_rw [mul_assoc, ← Finset.mul_sum]
    have hrat : ratGcd M = ((ratGcd M).num : ℚ) / (ratGcd M).den :=
      (Rat.num_div_den (ratGcd M)).symm
    conv_lhs => rw [hrat]
    push_cast
    ring
  rw [hentry]
  have hden_ne : ((ratGcd M).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (ratGcd M).den_nz
  constructor
  · rintro ⟨z, hz⟩
    rw [div_eq_iff hden_ne] at hz
    have hint : (ratGcd M).num * (primPart M *ᵥ v) i = z * (ratGcd M).den := by
      exact_mod_cast hz
    have hdvd_abs :
        (ratGcd M).den ∣ (ratGcd M).num.natAbs * ((primPart M *ᵥ v) i).natAbs := by
      rw [← Int.natAbs_mul, hint, Int.natAbs_mul, Int.natAbs_natCast]
      exact dvd_mul_left (ratGcd M).den z.natAbs
    exact Int.natCast_dvd.mpr (hcop.symm.dvd_of_dvd_mul_left hdvd_abs)
  · rintro ⟨k, hk⟩
    refine ⟨(ratGcd M).num * k, ?_⟩
    rw [hk, div_eq_iff hden_ne]
    push_cast
    ring

end RationalGcd

end PaperLib.Matrix
