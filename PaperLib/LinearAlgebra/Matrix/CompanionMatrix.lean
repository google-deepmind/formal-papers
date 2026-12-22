module

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
public import TauCeti.LinearAlgebra.Matrix.RationalCanonicalFormFinTwo

import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Coeff

/-!
# Frobenius Companion Matrices and Cyclic Polynomial Dynamics

This module develops the theory of $n \times n$ Frobenius companion matrices `Matrix.companion n p`
associated to polynomials $p \in R[X]$ over rings, commutative rings, and fields, together with
their explicit general-linear lifts and periodic cyclotomic dynamics:

- Over an arbitrary ring `R`, `Matrix.companion n p` acts as the standard forward shift on the first
  $n - 1$ standard basis vectors and maps the last standard basis vector to the negated coefficient
  column $-p_i$, has rank-one difference action via the final coordinate
  (`Matrix.companion_sub_companion_mulVec`), has trace $-p_{n-1}$, commutes with ring homomorphisms
  (`Matrix.companion_map`), and admits an explicit two-sided inverse `Matrix.companionInv` lifting
  to `GL (Fin (d + 1)) R` (`Matrix.companionUnit`, `Matrix.companionGL`) whenever
  $p(0) \in R^\times$.
- Over a commutative ring `R`, `Matrix.companion 2 (X ^ 2 - C t * X + C δ)` agrees with
  `TauCeti.companionFinTwo t δ` (`Matrix.companion_two_eq_companionFinTwo`), the characteristic
  polynomial satisfies the Horner recurrence `Matrix.charpoly_companion_succ` and closed form
  `Matrix.charpoly_companion_eq` (recovering `p` whenever `p.coeff n = 1` and `p.degree ≤ n`,
  `Matrix.charpoly_companion_of_coeff`, and in particular when `p` is monic of degree `n`,
  `Matrix.charpoly_companion`), the determinant is $(-1)^{d+1} p(0)$ (`Matrix.det_companion`), the
  initial standard basis vector $e_0$ is cyclic
  (`Matrix.surjective_aeval_companion_mulVec_single_zero`), and the polynomial annihilator over a
  nontrivial commutative ring is the principal ideal $(p)$
  (`Matrix.aeval_companion_eq_zero_iff_dvd`). Over a field `K`, the minimal polynomial of
  `Matrix.companion (d + 1) p` equals `p` (`Matrix.minpoly_companion`).
- Periodicity `companion (d + 1) p ^ m = 1` is equivalent to $p \mid X^m - 1$
  (`Matrix.companion_pow_eq_one_iff_dvd`). For cyclotomic polynomials $\Phi_m$, the companion matrix
  lies in $\mathrm{GL}_{\varphi(m)}(R)$ and, in characteristic zero for $m \ge 2$, has exact
  multiplicative order $m$ (`Matrix.orderOf_companionGL_cyclotomic`), witnessed at $m = 5$ over
  $\mathbb{Z}$ (`Matrix.orderOf_companionGL_cyclotomic_five`) alongside the non-periodic unipotent
  companion matrix of $(X - 1)^2$ (`Matrix.companion_sq_X_sub_one_pow_ne_one`).

## Main declarations

- `Matrix.companion`, `Matrix.companionInv`, `Matrix.companionUnit`, `Matrix.companionGL`:
  Frobenius companion matrix, explicit two-sided inverse, and `GL` lifts over rings.
- `Matrix.companion_pow_mulVec_single_zero`, `Matrix.companion_sub_companion_mulVec`,
  `Matrix.trace_companion`, `Matrix.companion_map`:
  iterated shift action on $e_0$, difference action via the final coordinate, trace formula, and
  ring-homomorphism functoriality.
- `Matrix.companion_two_eq_companionFinTwo`, `Matrix.charpoly_companion_succ`,
  `Matrix.charpoly_companion_eq`, `Matrix.coeff_sum_fin_C_mul_X_pow`,
  `Matrix.charpoly_companion_of_coeff`, `Matrix.charpoly_companion`, `Matrix.det_companion`:
  `TauCeti` size-two bridge, characteristic polynomial recurrence, truncated polynomial coefficient
  lemma, monic characteristic polynomial identities, and determinant formula.
- `Matrix.aeval_companion_mulVec_single_zero_of_degree_lt`,
  `Matrix.surjective_aeval_companion_mulVec_single_zero`,
  `Matrix.aeval_companion_eq_zero_iff_dvd`, `Matrix.minpoly_companion`:
  cyclic vector evaluation, polynomial annihilator characterization, and minimal polynomial.
- `Matrix.companion_pow_eq_one_iff_dvd`, `Matrix.isUnit_cyclotomic_coeff_zero`,
  `Matrix.companion_cyclotomic_pow_eq_one`, `Matrix.orderOf_companionGL_cyclotomic`,
  `Matrix.orderOf_companionGL_cyclotomic_five`, `Matrix.companion_sq_X_sub_one_pow_ne_one`:
  periodic companion criterion, cyclotomic multiplicative order, and integer witnesses.
-/

public section

open Polynomial Matrix

namespace PaperLib.Matrix

section Ring

variable {R : Type*} [Ring R]

/-- The $n \times n$ Frobenius companion matrix of a polynomial $p \in R[X]$ over a ring $R$,
with $1$ on the subdiagonal ($i = j + 1$ for $j + 1 < n$), $-p_i$ in the final column
($j + 1 = n$), and $0$ elsewhere. -/
@[expose]
def companion (n : ℕ) (p : R[X]) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦
    if j.val + 1 < n then (if i.val = j.val + 1 then 1 else 0) else -p.coeff i.val

/-- Definitional unfolding of `Matrix.companion`. -/
lemma companion_def (n : ℕ) (p : R[X]) :
    companion n p =
      Matrix.of fun i j ↦
        if j.val + 1 < n then (if i.val = j.val + 1 then 1 else 0) else -p.coeff i.val :=
  rfl

/-- Entrywise evaluation of `Matrix.companion`. -/
@[simp, grind =]
lemma companion_apply (n : ℕ) (p : R[X]) (i j : Fin n) :
    companion n p i j =
      if j.val + 1 < n then (if i.val = j.val + 1 then 1 else 0) else -p.coeff i.val :=
  rfl

/-- Entries in a non-final column `j.castSucc` of `Matrix.companion (d + 1) p` form the standard
subdiagonal shift. -/
@[simp high]
lemma companion_castSucc_apply (d : ℕ) (p : R[X]) (i : Fin (d + 1)) (j : Fin d) :
    companion (d + 1) p i j.castSucc = if i = j.succ then 1 else 0 := by
  rw [companion_apply, Fin.val_castSucc, ite_eq_left (Nat.add_lt_add_right j.isLt 1)]
  simp only [Fin.ext_iff, Fin.val_succ]

/-- Entries in the final column `Fin.last d` of `Matrix.companion (d + 1) p` equal the negated
polynomial coefficients `-p.coeff i.1`. -/
@[simp high]
lemma companion_last_apply (d : ℕ) (p : R[X]) (i : Fin (d + 1)) :
    companion (d + 1) p i (Fin.last d) = -p.coeff i.val := by
  rw [companion_apply, Fin.val_last, ite_eq_right (Nat.lt_irrefl (d + 1))]

/-- `Matrix.companion (d + 1) p` shifts each standard basis vector `Pi.single j.castSucc 1` to
`Pi.single j.succ 1`. -/
@[simp high]
theorem companion_mulVec_single_castSucc (d : ℕ) (p : R[X]) (j : Fin d) :
    companion (d + 1) p *ᵥ Pi.single j.castSucc 1 = Pi.single j.succ 1 := by
  ext i
  rw [mulVec, dotProduct,
    Fintype.sum_eq_single j.castSucc fun k hk ↦ by rw [Pi.single_eq_of_ne hk, mul_zero],
    companion_castSucc_apply, Pi.single_eq_same, mul_one, Pi.single_apply]

/-- `Matrix.companion (d + 1) p` sends the final standard basis vector `Pi.single (Fin.last d) 1`
to the negated coefficient vector `fun i ↦ -p.coeff i.1`. -/
@[simp high]
theorem companion_mulVec_single_last (d : ℕ) (p : R[X]) :
    companion (d + 1) p *ᵥ Pi.single (Fin.last d) 1 = fun i ↦ -p.coeff i.val := by
  ext i
  rw [mulVec, dotProduct,
    Fintype.sum_eq_single (Fin.last d) fun k hk ↦ by rw [Pi.single_eq_of_ne hk, mul_zero],
    companion_last_apply, Pi.single_eq_same, mul_one]

/-- When the last coordinate of `x : Fin (d + 1) → R` vanishes, the zeroth coordinate of
`companion (d + 1) p *ᵥ x` vanishes. -/
theorem companion_mulVec_zero_of_last_eq_zero {d : ℕ} (p : R[X]) {x : Fin (d + 1) → R}
    (hx : x (Fin.last d) = 0) :
    (companion (d + 1) p *ᵥ x) 0 = 0 := by
  rw [mulVec, dotProduct, Fin.sum_univ_castSucc, hx, mul_zero, add_zero]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [companion_castSucc_apply, ite_eq_right (Fin.succ_ne_zero j).symm, zero_mul]

/-- When the last coordinate of `x : Fin (d + 1) → R` vanishes, `companion (d + 1) p *ᵥ x` shifts
each coordinate `j.castSucc` into `j.succ`. -/
theorem companion_mulVec_succ_of_last_eq_zero {d : ℕ} (p : R[X]) {x : Fin (d + 1) → R}
    (hx : x (Fin.last d) = 0) (j : Fin d) :
    (companion (d + 1) p *ᵥ x) j.succ = x j.castSucc := by
  rw [mulVec, dotProduct, Fin.sum_univ_castSucc, hx, mul_zero, add_zero, Finset.sum_eq_single j]
  · rw [companion_castSucc_apply, ite_eq_left rfl, one_mul]
  · intro k _ hkj
    rw [companion_castSucc_apply, ite_eq_right (Fin.succ_inj.ne.mpr hkj.symm), zero_mul]
  · intro hj
    exact absurd (Finset.mem_univ j) hj

/-- For $k < d + 1$, the $k$-th power of `companion (d + 1) p` maps the initial standard basis
vector `Pi.single 0 1` to `Pi.single ⟨k, hk⟩ 1`. -/
theorem companion_pow_mulVec_single_zero (d : ℕ) (p : R[X]) {k : ℕ} (hk : k < d + 1) :
    (companion (d + 1) p ^ k) *ᵥ Pi.single 0 1 = Pi.single ⟨k, hk⟩ 1 := by
  induction k with
  | zero =>
    rw [pow_zero, one_mulVec]
    rfl
  | succ k ih =>
    have hk' : k < d := Nat.lt_of_succ_lt_succ hk
    have hcast : (⟨k, Nat.lt_of_succ_lt hk⟩ : Fin (d + 1)) = (⟨k, hk'⟩ : Fin d).castSucc := rfl
    rw [pow_succ', ← mulVec_mulVec, ih (Nat.lt_of_succ_lt hk), hcast,
      companion_mulVec_single_castSucc]
    rfl

/-- For polynomials `f, g : R[X]` over a ring `R` and any vector `x : Fin (d + 1) → R`, the
difference `(companion (d + 1) f - companion (d + 1) g) *ᵥ x` scales `g.coeff i.1 - f.coeff i.1` on
the right by the final coordinate `x (Fin.last d)`. -/
theorem companion_sub_companion_mulVec (d : ℕ) (f g : R[X]) (x : Fin (d + 1) → R)
    (i : Fin (d + 1)) :
    ((companion (d + 1) f - companion (d + 1) g) *ᵥ x) i =
      (g.coeff i.val - f.coeff i.val) * x (Fin.last d) := by
  rw [mulVec, dotProduct, Fin.sum_univ_castSucc]
  have hzero : ∑ j : Fin d,
      (companion (d + 1) f - companion (d + 1) g) i j.castSucc * x j.castSucc = 0 := by
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [Matrix.sub_apply, companion_castSucc_apply, companion_castSucc_apply, sub_self, zero_mul]
  rw [hzero, zero_add, Matrix.sub_apply, companion_last_apply, companion_last_apply, neg_sub_neg]

/-- The trace of `Matrix.companion (d + 1) p` equals `-p.coeff d`. -/
@[simp]
theorem trace_companion (d : ℕ) (p : R[X]) :
    (companion (d + 1) p).trace = -p.coeff d := by
  rw [trace, Fin.sum_univ_castSucc]
  have hzero : ∑ i : Fin d, diag (companion (d + 1) p) i.castSucc = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [diag_apply, companion_castSucc_apply, ite_eq_right Fin.castSucc_lt_succ.ne]
  rw [hzero, zero_add, diag_apply, companion_last_apply, Fin.val_last]

/-- `Matrix.companion` commutes with applying any ring homomorphism `φ : R →+* S` entrywise and
coefficientwise. -/
theorem companion_map {S : Type*} [Ring S] (φ : R →+* S) (n : ℕ) (p : R[X]) :
    (companion n p).map φ = companion n (p.map φ) := by
  ext i j
  rw [map_apply, companion_apply, companion_apply]
  split_ifs with hj hi
  · exact map_one φ
  · exact map_zero φ
  · rw [map_neg, Polynomial.coeff_map]

/-- Explicit two-sided inverse matrix for `Matrix.companion (d + 1) p` when `p.coeff 0 = u` for a
unit `u : Rˣ`. -/
@[expose]
def companionInv (d : ℕ) (p : R[X]) (u : Rˣ) : Matrix (Fin (d + 1)) (Fin (d + 1)) R :=
  Matrix.of fun i j ↦
    if j.val = 0 then (if i.val < d then -p.coeff (i.val + 1) * (↑u⁻¹ : R) else -(↑u⁻¹ : R))
    else (if i.val + 1 = j.val then 1 else 0)

/-- Definitional unfolding of `Matrix.companionInv`. -/
lemma companionInv_def (d : ℕ) (p : R[X]) (u : Rˣ) :
    companionInv d p u =
      Matrix.of fun i j ↦
        if j.val = 0 then (if i.val < d then -p.coeff (i.val + 1) * (↑u⁻¹ : R) else -(↑u⁻¹ : R))
        else (if i.val + 1 = j.val then 1 else 0) :=
  rfl

/-- Entrywise evaluation of `Matrix.companionInv`. -/
@[simp, grind =]
lemma companionInv_apply (d : ℕ) (p : R[X]) (u : Rˣ) (i j : Fin (d + 1)) :
    companionInv d p u i j =
      if j.val = 0 then (if i.val < d then -p.coeff (i.val + 1) * (↑u⁻¹ : R) else -(↑u⁻¹ : R))
      else (if i.val + 1 = j.val then 1 else 0) :=
  rfl

/-- The last row of `Matrix.companionInv d p u` has `-(↑u⁻¹ : R)` in column `0` and `0` in all
other columns. -/
@[simp high]
lemma companionInv_last_apply (d : ℕ) (p : R[X]) (u : Rˣ) (j : Fin (d + 1)) :
    companionInv d p u (Fin.last d) j = if j = 0 then -(↑u⁻¹ : R) else 0 := by
  rw [companionInv_apply, Fin.val_last]
  by_cases hj : j = 0
  · subst hj
    rw [Fin.val_zero, ite_eq_left rfl, ite_eq_right (Nat.lt_irrefl d), ite_eq_left rfl]
  · have hj0 : j.val ≠ 0 := fun h ↦ hj (Fin.ext h)
    have hne : d + 1 ≠ j.val := Nat.ne_of_gt j.isLt
    rw [ite_eq_right hj0, ite_eq_right hne, ite_eq_right hj]

/-- `Matrix.companionInv d p u` shifts each standard basis vector `Pi.single j.succ 1` backward to
`Pi.single j.castSucc 1`. -/
@[simp high]
theorem companionInv_mulVec_single_succ (d : ℕ) (p : R[X]) (u : Rˣ) (j : Fin d) :
    companionInv d p u *ᵥ Pi.single j.succ 1 = Pi.single j.castSucc 1 := by
  ext i
  rw [mulVec, dotProduct,
    Fintype.sum_eq_single j.succ fun k hk ↦ by rw [Pi.single_eq_of_ne hk, mul_zero],
    companionInv_apply, Pi.single_eq_same, mul_one, Fin.val_succ,
    ite_eq_right (Nat.succ_ne_zero j.val), Pi.single_apply]
  simp only [Nat.add_right_cancel_iff, Fin.ext_iff, Fin.val_castSucc]

/-- The last coordinate of `companionInv d p u *ᵥ x` equals `-(↑u⁻¹ : R) * x 0`. -/
theorem companionInv_mulVec_last (d : ℕ) (p : R[X]) (u : Rˣ) (x : Fin (d + 1) → R) :
    (companionInv d p u *ᵥ x) (Fin.last d) = -(↑u⁻¹ : R) * x 0 := by
  rw [mulVec, dotProduct,
    Fintype.sum_eq_single 0 fun j hj ↦ by rw [companionInv_last_apply, ite_eq_right hj, zero_mul],
    companionInv_last_apply, ite_eq_left rfl]

/-- Right inverse identity `companion (d + 1) p * companionInv d p u = 1` over any ring `R` when
`p.coeff 0 = u`. -/
theorem companion_mul_companionInv {d : ℕ} {p : R[X]} {u : Rˣ} (hu : p.coeff 0 = u) :
    companion (d + 1) p * companionInv d p u = 1 := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_castSucc, companion_last_apply, companionInv_last_apply]
  refine Fin.cases ?_ (fun m ↦ ?_) i
  · have hsum : ∑ k : Fin d, companion (d + 1) p 0 k.castSucc * companionInv d p u k.castSucc j =
        0 := by
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [companion_castSucc_apply, ite_eq_right (Fin.succ_ne_zero k).symm, zero_mul]
    rw [hsum, zero_add, Fin.val_zero, hu]
    by_cases hj : j = 0
    · subst hj
      rw [ite_eq_left rfl, neg_mul_neg, Units.mul_inv, Matrix.one_apply_eq]
    · rw [ite_eq_right hj, mul_zero, Matrix.one_apply_ne' hj]
  · have hsum : ∑ k : Fin d,
        companion (d + 1) p m.succ k.castSucc * companionInv d p u k.castSucc j =
          companionInv d p u m.castSucc j := by
      rw [Finset.sum_eq_single m]
      · rw [companion_castSucc_apply, ite_eq_left rfl, one_mul]
      · intro k _ hkm
        rw [companion_castSucc_apply, ite_eq_right (Fin.succ_inj.ne.mpr hkm.symm), zero_mul]
      · intro hm
        exact absurd (Finset.mem_univ m) hm
    rw [hsum, companionInv_apply, Fin.val_castSucc, Fin.val_succ]
    by_cases hj : j = 0
    · subst hj
      rw [Fin.val_zero, ite_eq_left rfl, ite_eq_left m.isLt, ite_eq_left rfl, neg_mul_neg, neg_mul,
        neg_add_cancel, Matrix.one_apply_ne (Fin.succ_ne_zero m)]
    · have hj0 : j.val ≠ 0 := fun h ↦ hj (Fin.ext h)
      rw [ite_eq_right hj0, ite_eq_right hj, mul_zero, add_zero, Matrix.one_apply]
      simp only [Fin.ext_iff, Fin.val_succ]

/-- Left inverse identity `companionInv d p u * companion (d + 1) p = 1` over any ring `R` when
`p.coeff 0 = u`. -/
theorem companionInv_mul_companion {d : ℕ} {p : R[X]} {u : Rˣ} (hu : p.coeff 0 = u) :
    companionInv d p u * companion (d + 1) p = 1 := by
  ext i j
  refine Fin.lastCases ?_ (fun m ↦ ?_) j
  · rw [Matrix.mul_apply, Fin.sum_univ_succ, companion_last_apply, companionInv_apply,
      Fin.val_zero, ite_eq_left rfl, hu]
    refine Fin.lastCases ?_ (fun s ↦ ?_) i
    · rw [Fin.val_last, ite_eq_right (Nat.lt_irrefl d), neg_mul_neg, Units.inv_mul]
      have hsum : ∑ r : Fin d,
          companionInv d p u (Fin.last d) r.succ * companion (d + 1) p r.succ (Fin.last d) =
            0 := by
        refine Finset.sum_eq_zero fun r _ ↦ ?_
        rw [companionInv_last_apply, ite_eq_right (Fin.succ_ne_zero r), zero_mul]
      rw [hsum, add_zero, Matrix.one_apply_eq]
    · rw [Fin.val_castSucc, ite_eq_left s.isLt, neg_mul, mul_neg, neg_mul, neg_neg, mul_assoc,
        Units.inv_mul, mul_one]
      have hsum : ∑ r : Fin d,
          companionInv d p u s.castSucc r.succ * companion (d + 1) p r.succ (Fin.last d) =
            -p.coeff (s.val + 1) := by
        rw [Finset.sum_eq_single s]
        · rw [companionInv_apply, Fin.val_castSucc, Fin.val_succ,
            ite_eq_right (Nat.succ_ne_zero s.val), ite_eq_left rfl, one_mul, companion_last_apply,
            Fin.val_succ]
        · intro r _ hrs
          have hne : s.val + 1 ≠ r.val + 1 := Nat.succ_ne_succ_iff.mpr (Fin.val_ne_of_ne hrs.symm)
          rw [companionInv_apply, Fin.val_castSucc, Fin.val_succ,
            ite_eq_right (Nat.succ_ne_zero r.val), ite_eq_right hne, zero_mul]
        · intro hs
          exact absurd (Finset.mem_univ s) hs
      rw [hsum, add_neg_cancel, Matrix.one_apply_ne (Fin.castSucc_lt_last s).ne]
  · rw [Matrix.mul_apply, Fintype.sum_eq_single m.succ fun k hk ↦ by
        rw [companion_castSucc_apply, ite_eq_right hk, mul_zero],
      companion_castSucc_apply, ite_eq_left rfl, mul_one, companionInv_apply, Fin.val_succ,
      ite_eq_right (Nat.succ_ne_zero m.val), Matrix.one_apply]
    simp only [Nat.add_right_cancel_iff, Fin.ext_iff, Fin.val_castSucc]

/-- Explicit element of `GL (Fin (d + 1)) R` lifting `Matrix.companion (d + 1) p` with explicit
inverse `Matrix.companionInv d p u` given a unit witness `hu : p.coeff 0 = u`. -/
@[expose]
def companionUnit (d : ℕ) (p : R[X]) (u : Rˣ) (hu : p.coeff 0 = u) : GL (Fin (d + 1)) R where
  val := companion (d + 1) p
  inv := companionInv d p u
  val_inv := companion_mul_companionInv hu
  inv_val := companionInv_mul_companion hu

/-- Definitional unfolding of `Matrix.companionUnit`. -/
lemma companionUnit_def (d : ℕ) (p : R[X]) (u : Rˣ) (hu : p.coeff 0 = u) :
    companionUnit d p u hu =
      ⟨companion (d + 1) p, companionInv d p u,
        companion_mul_companionInv hu, companionInv_mul_companion hu⟩ :=
  rfl

/-- Coercing `Matrix.companionUnit d p u hu` to a matrix recovers `Matrix.companion (d + 1) p`. -/
@[simp]
theorem coe_companionUnit (d : ℕ) (p : R[X]) (u : Rˣ) (hu : p.coeff 0 = u) :
    (companionUnit d p u hu : Matrix (Fin (d + 1)) (Fin (d + 1)) R) = companion (d + 1) p :=
  rfl

/-- Coercing `(Matrix.companionUnit d p u hu)⁻¹` to a matrix recovers
`Matrix.companionInv d p u`. -/
@[simp]
theorem coe_companionUnit_inv (d : ℕ) (p : R[X]) (u : Rˣ) (hu : p.coeff 0 = u) :
    (↑(companionUnit d p u hu)⁻¹ : Matrix (Fin (d + 1)) (Fin (d + 1)) R) = companionInv d p u :=
  rfl

/-- Element of `GL (Fin (d + 1)) R` lifting `Matrix.companion (d + 1) p` from a propositional unit
hypothesis `hp : IsUnit (p.coeff 0)`. -/
@[expose]
noncomputable def companionGL (d : ℕ) (p : R[X]) (hp : IsUnit (p.coeff 0)) : GL (Fin (d + 1)) R :=
  companionUnit d p hp.unit hp.unit_spec.symm

/-- Definitional unfolding of `Matrix.companionGL`. -/
lemma companionGL_def (d : ℕ) (p : R[X]) (hp : IsUnit (p.coeff 0)) :
    companionGL d p hp = companionUnit d p hp.unit hp.unit_spec.symm :=
  rfl

/-- Coercing `Matrix.companionGL d p hp` to a matrix recovers `Matrix.companion (d + 1) p`. -/
@[simp]
theorem coe_companionGL (d : ℕ) (p : R[X]) (hp : IsUnit (p.coeff 0)) :
    (companionGL d p hp : Matrix (Fin (d + 1)) (Fin (d + 1)) R) = companion (d + 1) p :=
  rfl

/-- Coercing `(Matrix.companionGL d p hp)⁻¹` to a matrix recovers
`Matrix.companionInv d p hp.unit`. -/
@[simp]
theorem coe_companionGL_inv (d : ℕ) (p : R[X]) (hp : IsUnit (p.coeff 0)) :
    (↑(companionGL d p hp)⁻¹ : Matrix (Fin (d + 1)) (Fin (d + 1)) R) =
      companionInv d p hp.unit :=
  rfl

end Ring

section CommRing

variable {R : Type*} [CommRing R]

/-- The $2 \times 2$ Frobenius companion matrix of the monic quadratic $X^2 - t X + \delta$ agrees
with `TauCeti.companionFinTwo t δ`. -/
theorem companion_two_eq_companionFinTwo (t δ : R) :
    companion 2 (X ^ 2 - C t * X + C δ) = TauCeti.companionFinTwo t δ := by
  rw [TauCeti.companionFinTwo_def]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [companion_apply]

/-- Horner recurrence for the characteristic polynomial of a companion matrix:
$\det(X I_{d+1} - C(p)) = X \det(X I_d - C(p.\mathrm{divX})) + p(0)$. -/
theorem charpoly_companion_succ (d : ℕ) (p : R[X]) :
    (companion (d + 1) p).charpoly = X * (companion d p.divX).charpoly + C (p.coeff 0) := by
  cases d with
  | zero =>
    simp [charpoly, companion_apply]
  | succ m =>
    rw [charpoly, det_succ_row_zero, Fin.sum_univ_succ, Fin.sum_univ_castSucc]
    have h0 : (-1 : R[X]) ^ (0 : Fin (m + 2)).val * (companion (m + 2) p).charmatrix 0 0 *
        ((companion (m + 2) p).charmatrix.submatrix Fin.succ (0 : Fin (m + 2)).succAbove).det =
          X * (companion (m + 1) p.divX).charpoly := by
      have hsub : (companion (m + 2) p).charmatrix.submatrix Fin.succ
          (0 : Fin (m + 2)).succAbove = (companion (m + 1) p.divX).charmatrix := by
        ext r s
        rw [Matrix.submatrix_apply, Fin.succAbove_zero]
        by_cases hrs : r = s
        · subst hrs
          rw [charmatrix_apply_eq, charmatrix_apply_eq]
          congr 2
          rw [companion_apply, companion_apply, Fin.val_succ]
          by_cases hr : r.val + 1 < m + 1
          · rw [ite_eq_left (Nat.add_lt_add_right hr 1), ite_eq_left hr,
              ite_eq_right (Nat.ne_of_lt (Nat.lt_succ_self _)),
              ite_eq_right (Nat.ne_of_lt (Nat.lt_succ_self _))]
          · have hr' : ¬ (r.val + 1 + 1 < m + 2) := fun h ↦ hr (Nat.lt_of_add_lt_add_right h)
            rw [ite_eq_right hr', ite_eq_right hr, Polynomial.coeff_divX]
        · have hrs' : r.succ ≠ s.succ := Fin.succ_inj.ne.mpr hrs
          rw [charmatrix_apply_ne _ _ _ hrs', charmatrix_apply_ne _ _ _ hrs]
          congr 2
          rw [companion_apply, companion_apply, Fin.val_succ, Fin.val_succ]
          by_cases hs : s.val + 1 < m + 1
          · rw [ite_eq_left (Nat.add_lt_add_right hs 1), ite_eq_left hs]
            simp only [Nat.add_right_cancel_iff]
          · have hs' : ¬ (s.val + 1 + 1 < m + 2) := fun h ↦ hs (Nat.lt_of_add_lt_add_right h)
            rw [ite_eq_right hs', ite_eq_right hs, Polynomial.coeff_divX]
      have hc00 : companion (m + 2) p 0 0 = 0 := by simp
      rw [Fin.val_zero, pow_zero, one_mul, charmatrix_apply_eq, hc00, map_zero, sub_zero, hsub,
        charpoly]
    have hmid : ∑ r : Fin m,
        (-1 : R[X]) ^ r.castSucc.succ.val * (companion (m + 2) p).charmatrix 0 r.castSucc.succ *
          ((companion (m + 2) p).charmatrix.submatrix Fin.succ
            r.castSucc.succ.succAbove).det = 0 := by
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      have hne : (0 : Fin (m + 2)) ≠ r.castSucc.succ := (Fin.succ_ne_zero _).symm
      have heq : r.castSucc.succ = (r.succ : Fin (m + 1)).castSucc := by
        ext
        simp only [Fin.val_succ, Fin.val_castSucc]
      rw [charmatrix_apply_ne _ _ _ hne, heq, companion_castSucc_apply,
        ite_eq_right (Fin.succ_ne_zero _).symm, map_zero, neg_zero, mul_zero, zero_mul]
    have hlast : (-1 : R[X]) ^ (Fin.last m).succ.val *
        (companion (m + 2) p).charmatrix 0 (Fin.last m).succ *
          ((companion (m + 2) p).charmatrix.submatrix Fin.succ
            (Fin.last m).succ.succAbove).det = C (p.coeff 0) := by
      have hsl : (Fin.last m).succ = Fin.last (m + 1) := Fin.succ_last m
      rw [hsl, Fin.val_last, charmatrix_apply_ne _ _ _ Fin.last_pos.ne, companion_last_apply,
        Fin.val_zero, map_neg, neg_neg, Fin.succAbove_last]
      have htri : ((companion (m + 2) p).charmatrix.submatrix Fin.succ
          Fin.castSucc).IsUpperTriangular := by
        intro r s hsr
        have hlt : s.val < r.val := hsr
        have hne : r.succ ≠ s.castSucc := by
          intro h
          have hv : r.val + 1 = s.val := congrArg Fin.val h
          omega
        have hne' : r.succ ≠ s.succ := Fin.succ_inj.ne.mpr (Fin.ne_of_gt hsr)
        rw [Matrix.submatrix_apply, charmatrix_apply_ne _ _ _ hne, companion_castSucc_apply,
          ite_eq_right hne', map_zero, neg_zero]
      have hdet : ((companion (m + 2) p).charmatrix.submatrix Fin.succ Fin.castSucc).det =
          (-1 : R[X]) ^ (m + 1) := by
        rw [det_of_isUpperTriangular htri]
        have hdiag : ∀ r : Fin (m + 1),
            ((companion (m + 2) p).charmatrix.submatrix Fin.succ Fin.castSucc) r r = -1 :=
          fun r ↦ by
            have hne : r.succ ≠ r.castSucc := Fin.castSucc_lt_succ.ne.symm
            rw [Matrix.submatrix_apply, charmatrix_apply_ne _ _ _ hne, companion_castSucc_apply,
              ite_eq_left rfl, map_one]
        simp_rw [hdiag]
        rw [Finset.prod_const, Finset.card_fin]
      rw [hdet, mul_comm ((-1 : R[X]) ^ (m + 1)) (C (p.coeff 0)), mul_assoc, ← mul_pow,
        neg_one_mul, neg_neg, one_pow, mul_one]
    rw [h0, hmid, zero_add, hlast]

/-- Closed-form polynomial expansion of `(companion n p).charpoly` in terms of the first `n`
coefficients of `p`. -/
theorem charpoly_companion_eq (n : ℕ) (p : R[X]) :
    (companion n p).charpoly = X ^ n + ∑ k : Fin n, C (p.coeff k.val) * X ^ k.val := by
  induction n generalizing p with
  | zero =>
    rw [charpoly_isEmpty, pow_zero, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
  | succ d ih =>
    rw [charpoly_companion_succ, ih p.divX, Fin.sum_univ_succ, Fin.val_zero, pow_zero, mul_one,
      mul_add, Finset.mul_sum]
    have hsum : ∑ i : Fin d, X * (C (p.divX.coeff i.val) * X ^ i.val) =
        ∑ i : Fin d, C (p.coeff i.succ.val) * X ^ i.succ.val := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Polynomial.coeff_divX, Fin.val_succ, pow_succ]
      ring
    rw [hsum, pow_succ']
    ring

/-- Over any commutative ring `R`, the `i`-th coefficient of the truncated polynomial sum
`∑ j : Fin n, C (r j) * X ^ j.1` equals `r ⟨i, h⟩` when `h : i < n` and `0` otherwise. -/
lemma coeff_sum_fin_C_mul_X_pow {n : ℕ} (r : Fin n → R) (i : ℕ) :
    (∑ j : Fin n, C (r j) * X ^ j.val).coeff i = if h : i < n then r ⟨i, h⟩ else 0 := by
  rw [finsetSum_coeff]
  simp_rw [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  split_ifs with hi
  · rw [Finset.sum_eq_single (⟨i, hi⟩ : Fin n)]
    · simp only [↓reduceIte]
    · intro k _ hk
      exact ite_eq_right fun h ↦ hk (Fin.ext h.symm)
    · intro hmem
      exact absurd (Finset.mem_univ (⟨i, hi⟩ : Fin n)) hmem
  · refine Finset.sum_eq_zero fun k _ ↦ ite_eq_right ?_
    omega

/-- Over any commutative ring `R` (including the zero ring), if $p \in R[X]$ satisfies
`p.coeff n = 1` and `p.degree ≤ n`, then the characteristic polynomial of `Matrix.companion n p`
equals $p$. -/
theorem charpoly_companion_of_coeff {n : ℕ} {p : R[X]} (hc : p.coeff n = 1)
    (hdeg : p.degree ≤ (n : ℕ)) :
    (companion n p).charpoly = p := by
  ext k
  rw [charpoly_companion_eq, coeff_add, coeff_X_pow, coeff_sum_fin_C_mul_X_pow]
  rcases lt_trichotomy k n with hk | rfl | hk
  · rw [ite_eq_right hk.ne, zero_add, dite_eq_left hk]
  · rw [ite_eq_left rfl, dite_eq_right (Nat.lt_irrefl k), add_zero, hc]
  · rw [ite_eq_right hk.ne', zero_add, dite_eq_right (Nat.not_lt.mpr hk.le)]
    exact (coeff_eq_zero_of_degree_lt (lt_of_le_of_lt hdeg (WithBot.coe_lt_coe.mpr hk))).symm

/-- For a monic polynomial $p \in R[X]$ of degree $n$, the characteristic polynomial of
`Matrix.companion n p` equals $p$. -/
theorem charpoly_companion {n : ℕ} {p : R[X]} (hp : p.Monic) (hdeg : p.degree = n) :
    (companion n p).charpoly = p := by
  refine charpoly_companion_of_coeff ?_ hdeg.le
  rw [← natDegree_eq_of_degree_eq_some hdeg, coeff_natDegree, hp.leadingCoeff]

/-- The determinant of `Matrix.companion (d + 1) p` equals `(-1) ^ (d + 1) * p.coeff 0`. -/
@[simp]
theorem det_companion (d : ℕ) (p : R[X]) :
    (companion (d + 1) p).det = (-1) ^ (d + 1) * p.coeff 0 := by
  rw [det_eq_sign_charpoly_coeff, Fintype.card_fin, charpoly_companion_succ, coeff_add,
    mul_coeff_zero, coeff_X_zero, zero_mul, zero_add, coeff_C_zero]

/-- The determinant of `Matrix.companion (d + 1) p` equals `(-1) ^ (d + 1) * p.eval 0`. -/
theorem det_companion_eq_eval_zero (d : ℕ) (p : R[X]) :
    (companion (d + 1) p).det = (-1) ^ (d + 1) * p.eval 0 := by
  rw [det_companion, coeff_zero_eq_eval_zero]

private lemma aeval_companion_sum_fin_mulVec_single_zero (d : ℕ) (p : R[X])
    (f : Fin (d + 1) → R) :
    (Polynomial.aeval (companion (d + 1) p) (∑ k : Fin (d + 1), C (f k) * X ^ k.val)) *ᵥ
      Pi.single 0 1 = f := by
  ext i
  have hmat : Polynomial.aeval (companion (d + 1) p) (∑ k : Fin (d + 1), C (f k) * X ^ k.val) =
      ∑ k : Fin (d + 1), f k • companion (d + 1) p ^ k.val := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_mul, aeval_C, map_pow, aeval_X, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
      one_mul]
  rw [hmat, mulVec, dotProduct]
  have hrow : ∀ j : Fin (d + 1),
      (∑ k : Fin (d + 1), f k • companion (d + 1) p ^ k.val) i j *
          Pi.single (M := fun _ : Fin (d + 1) ↦ R) 0 1 j =
        ∑ k : Fin (d + 1),
          f k *
            ((companion (d + 1) p ^ k.val) i j * Pi.single (M :=
              fun _ : Fin (d + 1) ↦ R) 0 1 j) := by
    intro j
    rw [Matrix.sum_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Matrix.smul_apply, smul_eq_mul, mul_assoc]
  simp_rw [hrow]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  rw [Finset.sum_eq_single i]
  · have hv := congrFun (companion_pow_mulVec_single_zero d p i.isLt) i
    rw [mulVec, dotProduct, Pi.single_eq_same] at hv
    rw [hv, mul_one]
  · intro k _ hki
    have hv := congrFun (companion_pow_mulVec_single_zero d p k.isLt) i
    rw [mulVec, dotProduct, Pi.single_eq_of_ne hki.symm] at hv
    rw [hv, mul_zero]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- For any polynomial $q \in R[X]$ of degree strictly less than $d + 1$, acting by
`Polynomial.aeval (companion (d + 1) p) q` on the initial standard basis vector `Pi.single 0 1`
recovers the coefficient vector `fun i ↦ q.coeff i.1`. -/
theorem aeval_companion_mulVec_single_zero_of_degree_lt {d : ℕ} (p : R[X]) {q : R[X]}
    (hq : q.degree < (d + 1 : ℕ)) (i : Fin (d + 1)) :
    ((Polynomial.aeval (companion (d + 1) p) q) *ᵥ Pi.single 0 1) i = q.coeff i.val := by
  have hq_eq : q = ∑ k : Fin (d + 1), C (q.coeff k.val) * X ^ k.val := by
    ext m
    rw [coeff_sum_fin_C_mul_X_pow]
    split_ifs with hm
    · rfl
    · exact coeff_eq_zero_of_degree_lt
        (lt_of_lt_of_le hq (WithBot.coe_le_coe.mpr (Nat.not_lt.mp hm)))
  conv_lhs => rw [hq_eq]
  exact congrFun (aeval_companion_sum_fin_mulVec_single_zero d p fun k ↦ q.coeff k.val) i

/-- The initial standard basis vector `Pi.single 0 1` is cyclic for `Matrix.companion (d + 1) p`
over any commutative ring `R`: the evaluation map $q \mapsto q(C(p)) e_0$ is surjective onto
`Fin (d + 1) → R`. -/
theorem surjective_aeval_companion_mulVec_single_zero (d : ℕ) (p : R[X]) :
    Function.Surjective (fun q : R[X] ↦
      (Polynomial.aeval (companion (d + 1) p) q) *ᵥ Pi.single 0 1) :=
  fun v ↦ ⟨∑ k : Fin (d + 1), C (v k) * X ^ k.val,
    aeval_companion_sum_fin_mulVec_single_zero d p v⟩

/-- Over a nontrivial commutative ring `R`, a monic polynomial $p$ of degree $d + 1$ generates the
polynomial annihilator ideal of `Matrix.companion (d + 1) p`: $q(C(p)) = 0 \iff p \mid q$. -/
theorem aeval_companion_eq_zero_iff_dvd [Nontrivial R] {d : ℕ} {p : R[X]} (hp : p.Monic)
    (hdeg : p.degree = (d + 1 : ℕ)) (q : R[X]) :
    Polynomial.aeval (companion (d + 1) p) q = 0 ↔ p ∣ q := by
  have hp_eval : Polynomial.aeval (companion (d + 1) p) p = 0 := by
    have hch := aeval_self_charpoly (companion (d + 1) p)
    rwa [charpoly_companion hp hdeg] at hch
  refine ⟨fun hq ↦ ?_, fun ⟨r, hr⟩ ↦ by rw [hr, map_mul, hp_eval, zero_mul]⟩
  rw [← modByMonic_eq_zero_iff_dvd hp]
  have hrem_eval : Polynomial.aeval (companion (d + 1) p) (q %ₘ p) = 0 := by
    have hdiv := modByMonic_add_div q p
    have h := congrArg (Polynomial.aeval (companion (d + 1) p)) hdiv
    rw [map_add, map_mul, hp_eval, zero_mul, add_zero, hq] at h
    exact h
  have hrem_deg : (q %ₘ p).degree < (d + 1 : ℕ) := hdeg ▸ degree_modByMonic_lt q hp
  ext m
  rw [coeff_zero]
  by_cases hm : m < d + 1
  · have hi := aeval_companion_mulVec_single_zero_of_degree_lt p hrem_deg ⟨m, hm⟩
    rw [hrem_eval, zero_mulVec, Pi.zero_apply] at hi
    exact hi.symm
  · exact coeff_eq_zero_of_degree_lt
      (lt_of_lt_of_le hrem_deg (WithBot.coe_le_coe.mpr (Nat.not_lt.mp hm)))

end CommRing

section Field

variable {K : Type*} [Field K]

/-- Over a field `K`, the minimal polynomial of `Matrix.companion (d + 1) p` for a monic polynomial
$p \in K[X]$ of degree $d + 1$ is $p$ itself. -/
theorem minpoly_companion {d : ℕ} {p : K[X]} (hp : p.Monic) (hdeg : p.degree = (d + 1 : ℕ)) :
    minpoly K (companion (d + 1) p) = p := by
  have hmin_monic : (minpoly K (companion (d + 1) p)).Monic :=
    minpoly.monic (isIntegral (companion (d + 1) p))
  have hdvd₁ : p ∣ minpoly K (companion (d + 1) p) :=
    (aeval_companion_eq_zero_iff_dvd hp hdeg _).mp (minpoly.aeval K (companion (d + 1) p))
  have hdvd₂ : minpoly K (companion (d + 1) p) ∣ p :=
    minpoly.dvd K (companion (d + 1) p) ((aeval_companion_eq_zero_iff_dvd hp hdeg p).mpr dvd_rfl)
  exact eq_of_monic_of_associated hmin_monic hp (associated_of_dvd_dvd hdvd₂ hdvd₁)

end Field

section CyclotomicCommRing

variable {R : Type*} [CommRing R]

/-- For $m \ge 1$, the constant coefficient of the $m$-th cyclotomic polynomial over any
commutative ring `R` is a unit ($-1$ for $m = 1$ and $1$ for $m \ge 2$). -/
theorem isUnit_cyclotomic_coeff_zero {m : ℕ} (hm : 1 ≤ m) :
    IsUnit ((Polynomial.cyclotomic m R).coeff 0) := by
  obtain rfl | hm' := eq_or_lt_of_le hm
  · rw [Polynomial.cyclotomic_one, coeff_sub, coeff_X_zero,
      AddMonoidAlgebra.coeff_one_zero (M := ℕ), zero_sub]
    exact isUnit_one.neg
  · rw [Polynomial.cyclotomic_coeff_zero R hm']
    exact isUnit_one

end CyclotomicCommRing

section PeriodicNontrivial

variable {R : Type*} [CommRing R] [Nontrivial R]

/-- Over a nontrivial commutative ring `R`, the $m$-th power of `Matrix.companion (d + 1) p` for a
monic polynomial $p$ of degree $d + 1$ equals $1$ if and only if $p \mid X^m - 1$. -/
theorem companion_pow_eq_one_iff_dvd {d : ℕ} {p : R[X]} (hp : p.Monic)
    (hdeg : p.degree = (d + 1 : ℕ)) (m : ℕ) :
    companion (d + 1) p ^ m = 1 ↔ p ∣ X ^ m - 1 := by
  rw [← sub_eq_zero, ← aeval_companion_eq_zero_iff_dvd hp hdeg (X ^ m - 1), map_sub, map_pow,
    aeval_X, map_one]

/-- For $m \ge 1$ with $\varphi(m) = d + 1$, the companion matrix of $\Phi_m$ over a nontrivial
commutative ring satisfies `companion (d + 1) (cyclotomic m R) ^ m = 1`. -/
theorem companion_cyclotomic_pow_eq_one {m d : ℕ} (hm : 1 ≤ m) (hφ : Nat.totient m = d + 1) :
    companion (d + 1) (Polynomial.cyclotomic m R) ^ m = 1 := by
  have hdeg : (Polynomial.cyclotomic m R).degree = (d + 1 : ℕ) := by
    rw [Polynomial.degree_cyclotomic, hφ]
  rw [companion_pow_eq_one_iff_dvd (Polynomial.cyclotomic.monic m R) hdeg m,
    ← Polynomial.prod_cyclotomic_eq_X_pow_sub_one hm R]
  exact Finset.dvd_prod_of_mem _ (Nat.mem_divisors_self m (Nat.pos_iff_ne_zero.mp hm))

end PeriodicNontrivial

section CyclotomicCharZero

variable {R : Type*} [CommRing R] [CharZero R]

/-- Over a characteristic-zero commutative ring `R`, for $m \ge 2$ with
$\varphi(m) = d + 1$, the general-linear companion matrix `companionGL d (cyclotomic m R) hu` has
exact multiplicative order $m$. -/
theorem orderOf_companionGL_cyclotomic {m d : ℕ} (hm : 2 ≤ m) (hφ : Nat.totient m = d + 1)
    (hu : IsUnit ((Polynomial.cyclotomic m R).coeff 0)) :
    orderOf (companionGL d (Polynomial.cyclotomic m R) hu) = m := by
  refine orderOf_eq_iff (Nat.lt_of_lt_of_le (by decide : 0 < 2) hm) |>.mpr ⟨?_, fun k hklt hk0 ↦ ?_⟩
  · ext : 1
    rw [Units.val_pow_eq_pow_val, Units.val_one, coe_companionGL]
    exact companion_cyclotomic_pow_eq_one (le_trans (by decide : 1 ≤ 2) hm) hφ
  · intro hpow
    have hmat : companion (d + 1) (Polynomial.cyclotomic m R) ^ k = 1 := by
      simpa only [Units.ext_iff, Units.val_pow_eq_pow_val, Units.val_one, coe_companionGL]
        using hpow
    have hdeg : (Polynomial.cyclotomic m R).degree = (d + 1 : ℕ) := by
      rw [Polynomial.degree_cyclotomic, hφ]
    have hdvd_R : Polynomial.cyclotomic m R ∣ X ^ k - 1 :=
      (companion_pow_eq_one_iff_dvd (Polynomial.cyclotomic.monic m R) hdeg k).mp hmat
    have hdvd_Z : Polynomial.cyclotomic m ℤ ∣ X ^ k - 1 := by
      rw [← modByMonic_eq_zero_iff_dvd (Polynomial.cyclotomic.monic m ℤ)]
      apply Polynomial.map_injective (Int.castRingHom R) Int.cast_injective
      rw [Polynomial.map_zero]
      have hdiv := modByMonic_add_div (X ^ k - 1 : ℤ[X]) (Polynomial.cyclotomic m ℤ)
      have hdeg_lt := degree_modByMonic_lt (X ^ k - 1 : ℤ[X]) (Polynomial.cyclotomic.monic m ℤ)
      set rem := (X ^ k - 1 : ℤ[X]) %ₘ Polynomial.cyclotomic m ℤ
      set quot := (X ^ k - 1 : ℤ[X]) /ₘ Polynomial.cyclotomic m ℤ
      have hmap_eq : Polynomial.map (Int.castRingHom R) rem +
          Polynomial.cyclotomic m R * Polynomial.map (Int.castRingHom R) quot = X ^ k - 1 := by
        simpa only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_cyclotomic_int,
          Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one] using
            congrArg (Polynomial.map (Int.castRingHom R)) hdiv
      have hrem_dvd : Polynomial.cyclotomic m R ∣ Polynomial.map (Int.castRingHom R) rem := by
        have hsub : Polynomial.map (Int.castRingHom R) rem =
            (X ^ k - 1) - Polynomial.cyclotomic m R * Polynomial.map (Int.castRingHom R) quot :=
          eq_sub_of_add_eq hmap_eq
        rw [hsub]
        exact dvd_sub hdvd_R (dvd_mul_right _ _)
      rw [← modByMonic_eq_zero_iff_dvd (Polynomial.cyclotomic.monic m R)] at hrem_dvd
      have hmap_deg : (Polynomial.map (Int.castRingHom R) rem).degree <
          (Polynomial.cyclotomic m R).degree := by
        calc (Polynomial.map (Int.castRingHom R) rem).degree
            ≤ rem.degree := degree_map_le
          _ < (Polynomial.cyclotomic m ℤ).degree := hdeg_lt
          _ = Nat.totient m := Polynomial.degree_cyclotomic m ℤ
          _ = (Polynomial.cyclotomic m R).degree := (Polynomial.degree_cyclotomic m R).symm
      rwa [modByMonic_eq_self_iff (Polynomial.cyclotomic.monic m R) |>.mpr hmap_deg] at hrem_dvd
    have hdvd_C : Polynomial.cyclotomic m ℂ ∣ X ^ k - 1 := by
      simpa only [Polynomial.map_cyclotomic_int, Polynomial.map_sub, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.map_one] using Polynomial.map_dvd (Int.castRingHom ℂ) hdvd_Z
    have hm0 : m ≠ 0 := Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide : 0 < 2) hm)
    have hprim := Complex.isPrimitiveRoot_exp m hm0
    have hroot : (Polynomial.cyclotomic m ℂ).IsRoot (Complex.exp (2 * Real.pi * Complex.I / m)) :=
      hprim.isRoot_cyclotomic (Nat.pos_of_ne_zero hm0)
    have heval := eval_eq_zero_of_dvd_of_eval_eq_zero hdvd_C hroot
    rw [eval_sub, eval_pow, eval_X, eval_one, sub_eq_zero] at heval
    exact Nat.not_le_of_lt hklt (Nat.le_of_dvd hk0 (hprim.dvd_of_pow_eq_one k heval))

end CyclotomicCharZero

section IntegerWitnesses

/-- Concrete positive separation witness over `ℤ`: the $4 \times 4$ companion matrix of the fifth
cyclotomic polynomial $\Phi_5(X) = X^4 + X^3 + X^2 + X + 1$ in $\mathrm{GL}_4(\mathbb{Z})$ has
exact multiplicative order $5$. -/
theorem orderOf_companionGL_cyclotomic_five :
    orderOf (companionGL 3 (Polynomial.cyclotomic 5 ℤ)
      (isUnit_cyclotomic_coeff_zero (by decide))) = 5 :=
  orderOf_companionGL_cyclotomic (by decide) (by decide) _

/-- Concrete negative separation witness over `ℤ`: the $2 \times 2$ integer companion matrix of
$(X - 1)^2$ is unimodular yet satisfies `companion 2 ((X - 1) ^ 2) ^ m ≠ 1` for every $m \ge 1$. -/
theorem companion_sq_X_sub_one_pow_ne_one {m : ℕ} (hm : 1 ≤ m) :
    companion 2 ((X - 1 : ℤ[X]) ^ 2) ^ m ≠ 1 := by
  have hx1 : (X - 1 : ℤ[X]) = X - C 1 := by rw [map_one]
  have hmonic : ((X - 1 : ℤ[X]) ^ 2).Monic := by
    rw [hx1]
    exact (monic_X_sub_C (1 : ℤ)).pow 2
  have hdeg : ((X - 1 : ℤ[X]) ^ 2).degree = (1 + 1 : ℕ) := by
    rw [hx1, degree_pow, degree_X_sub_C]
    rfl
  rw [Ne, companion_pow_eq_one_iff_dvd hmonic hdeg m]
  rintro ⟨r, hr⟩
  have hlhs : (derivative (X ^ m - 1 : ℤ[X])).eval 1 = (m : ℤ) := by
    rw [derivative_sub, derivative_X_pow, derivative_one, sub_zero, eval_mul, eval_C, eval_pow,
      eval_X, one_pow, mul_one]
  have hrhs : (derivative ((X - 1 : ℤ[X]) ^ 2 * r)).eval 1 = 0 := by
    rw [sq, mul_assoc, derivative_mul, eval_add, eval_mul, eval_mul, eval_mul, eval_sub, eval_X,
      eval_one, sub_self, zero_mul, mul_zero, zero_mul, add_zero]
  have hm0 : (m : ℤ) = 0 := by
    rw [← hlhs, hr]
    exact hrhs
  omega

end IntegerWitnesses

end PaperLib.Matrix
