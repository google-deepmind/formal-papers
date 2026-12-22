/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RingTheory.Ideal.ChineseRemainder.Basic
public import Mathlib.Algebra.Polynomial.FieldDivision

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Chinese Remainder Theorem and Euclidean Congruences for Polynomials over a Field

This module specializes the commutative-ring Chinese Remainder theory of
`PaperLib.RingTheory.Ideal.ChineseRemainder.Basic` to univariate polynomial rings `K[X]` over a
field `K`, establishing Euclidean remainder congruence equivalences, the canonical reduced CRT
interpolant `Polynomial.crtInterpolate`, and existence and uniqueness of solutions of degree
strictly less than `deg (∏ i ∈ s, m i)`. All results are proved unconditionally under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `Polynomial.crtInvCoeff`: canonical Bézout inverse polynomial `λ_i` satisfying
  `m i ∣ λ_i * PaperLib.Ring.crtCofactor s m i - 1` when moduli are pairwise coprime.
* `Polynomial.crtInterpolateWith`: reduced CRT interpolant
  `PaperLib.Ring.crtSum s m f lam % ∏ i ∈ s, m i` with explicit inverse coefficients `lam`.
* `Polynomial.crtInterpolate`: canonical reduced CRT interpolant using `Polynomial.crtInvCoeff`.

## Main results

* `Polynomial.mod_eq_mod_iff_dvd_sub`, `Polynomial.mod_eq_zero_iff_dvd`,
  `Polynomial.mod_mod_self`, `Polynomial.mod_eq_self_of_degree_lt`,
  `Polynomial.add_mul_mod_self`, `Polynomial.add_mod_congr`,
  `Polynomial.sub_mod_congr`, `Polynomial.sum_mod_congr`,
  `Polynomial.mul_div_cancel_right_of_ne_zero`: Euclidean remainder congruence laws and exact
  quotient cancellation in `K[X]`.
* `Polynomial.prod_div_eq_crtCofactor`, `Polynomial.sum_mul_div_mul_eq_crtSum`,
  `Polynomial.dvd_crtInvCoeff_mul_crtCofactor_sub_one`: cofactor and inverse-coefficient bridges
  to `PaperLib.Ring.crtCofactor` and `PaperLib.Ring.crtSum`.
* `Polynomial.crtInterpolateWith_empty`, `Polynomial.crtInterpolate_empty`,
  `Polynomial.crtInterpolateWith_mod_prod`, `Polynomial.crtInterpolate_mod_prod`,
  `Polynomial.crtSum_mod_eq`, `Polynomial.crtInterpolateWith_mod_eq`,
  `Polynomial.degree_crtInterpolateWith_lt`, `Polynomial.forall_mod_eq_iff_mod_prod_eq`,
  `Polynomial.eq_crtInterpolateWith_of_degree_lt`, `Polynomial.crtInterpolate_mod_eq`,
  `Polynomial.degree_crtInterpolate_lt`, `Polynomial.eq_crtInterpolate_of_degree_lt`,
  `Polynomial.eq_of_degree_lt_of_forall_mod_eq`,
  `Polynomial.existsUnique_degree_lt_and_forall_mod_eq`,
  `Polynomial.crtInterpolateWith_congr`, `Polynomial.crtInterpolate_congr`,
  `Polynomial.crtInterpolate_congr_mod`: existence, degree bound, uniqueness, and congruence
  invariance for reduced polynomial CRT interpolation.
* `Polynomial.crtInterpolate_ratLinear_witness`,
  `Polynomial.crtInterpolate_degree_sharpness_witness`: concrete non-vacuity and degree-bound
  sharpness witnesses over `ℚ[X]`.

## References

* J. von zur Gathen and J. Gerhard, *Modern Computer Algebra*, 3rd ed., Cambridge University
  Press, 2013, `doi:10.1017/cbo9781139856065`.
* S. Lang, *Algebra*, 3rd ed., Graduate Texts in Mathematics **211**, Springer, 2002,
  `doi:10.1007/978-1-4613-0041-0`.
* H. Cohen, *A Course in Computational Algebraic Number Theory*, Graduate Texts in Mathematics
  **138**, Springer, 1993, `doi:10.1007/978-3-662-02945-9`.
* N. Jacobson, *Basic Algebra I*, W. H. Freeman, 1974.
* P. M. Cohn, *Basic Algebra*, Springer, 2003, `doi:10.1007/978-0-85729-428-9`.
* Jian Ding, Zhiyuan Guo, Hongju Li, Yuying Man, *Cryptanalysis of a Class of Ideal Secret
  Sharing Schemes Based on the CRT for Polynomial Rings*, arXiv:2610.06312 (2026) (source
  licensed under CC BY 4.0).

## Tags

polynomial, Chinese remainder theorem, Euclidean domain, interpolation
-/

public section

namespace Polynomial

open Finset PaperLib

section EuclideanRemainder

variable {K ι : Type*} [Field K]

/-- Two polynomials `f, g : K[X]` over a field `K` have equal remainders modulo `m : K[X]` if
and only if `m ∣ f - g`. -/
theorem mod_eq_mod_iff_dvd_sub (m f g : K[X]) :
    f % m = g % m ↔ m ∣ f - g := by
  refine ⟨fun hmod ↦ ⟨f / m - g / m, ?_⟩, mod_eq_of_dvd_sub⟩
  calc
    f - g = (m * (f / m) + f % m) - (m * (g / m) + g % m) := by
      rw [EuclideanDomain.div_add_mod, EuclideanDomain.div_add_mod]
    _ = m * (f / m - g / m) := by rw [hmod]; ring

/-- A polynomial `f : K[X]` satisfies `f % m = 0` if and only if `m ∣ f`. -/
theorem mod_eq_zero_iff_dvd (m f : K[X]) :
    f % m = 0 ↔ m ∣ f :=
  EuclideanDomain.mod_eq_zero

/-- Euclidean remainder modulo `m : K[X]` is idempotent: `(f % m) % m = f % m`. -/
theorem mod_mod_self (f m : K[X]) : (f % m) % m = f % m := by
  rw [mod_eq_mod_iff_dvd_sub]
  refine ⟨-(f / m), ?_⟩
  calc
    f % m - f = f % m - (m * (f / m) + f % m) := by rw [EuclideanDomain.div_add_mod]
    _ = m * -(f / m) := by ring

/-- If `f.degree < m.degree`, then `f % m = f`. -/
theorem mod_eq_self_of_degree_lt {f m : K[X]} (hlt : f.degree < m.degree) :
    f % m = f := by
  have hm : m ≠ 0 := by
    rintro rfl
    rw [degree_zero] at hlt
    exact not_lt_bot hlt
  exact (mod_eq_self_iff hm).mpr hlt

/-- Adding a multiple of `m` does not change the remainder modulo `m`. -/
theorem add_mul_mod_self (a q m : K[X]) :
    (a + q * m) % m = a % m := by
  rw [mod_eq_mod_iff_dvd_sub]
  exact ⟨q, by ring⟩

/-- Addition congruence modulo `m : K[X]`: if `a₁ % m = a₂ % m` and `b₁ % m = b₂ % m`, then
`(a₁ + b₁) % m = (a₂ + b₂) % m`. -/
theorem add_mod_congr {a₁ a₂ b₁ b₂ m : K[X]}
    (ha : a₁ % m = a₂ % m) (hb : b₁ % m = b₂ % m) :
    (a₁ + b₁) % m = (a₂ + b₂) % m := by
  rw [add_mod, add_mod, ha, hb]

/-- Subtraction congruence modulo `m : K[X]`: if `a₁ % m = a₂ % m` and `b₁ % m = b₂ % m`, then
`(a₁ - b₁) % m = (a₂ - b₂) % m`. -/
theorem sub_mod_congr {a₁ a₂ b₁ b₂ m : K[X]}
    (ha : a₁ % m = a₂ % m) (hb : b₁ % m = b₂ % m) :
    (a₁ - b₁) % m = (a₂ - b₂) % m := by
  rw [sub_mod, sub_mod, ha, hb]

/-- Finite-sum congruence modulo `m : K[X]`: if `f i % m = g i % m` for all `i ∈ s`, then
`(∑ i ∈ s, f i) % m = (∑ i ∈ s, g i) % m`. -/
theorem sum_mod_congr {s : Finset ι} {f g : ι → K[X]} {m : K[X]}
    (h : ∀ i ∈ s, f i % m = g i % m) :
    (∑ i ∈ s, f i) % m = (∑ i ∈ s, g i) % m := by
  rw [mod_eq_mod_iff_dvd_sub, ← sum_sub_distrib]
  exact dvd_sum fun i hi ↦ (mod_eq_mod_iff_dvd_sub m (f i) (g i)).mp (h i hi)

/-- Dividing `a * b` by a nonzero polynomial `b : K[X]` recovers `a`. -/
theorem mul_div_cancel_right_of_ne_zero (a : K[X]) {b : K[X]} (hb : b ≠ 0) :
    (a * b) / b = a :=
  (EuclideanDomain.eq_div_of_mul_eq_left hb rfl).symm

end EuclideanRemainder

/-! ### Explicit Polynomial Chinese Remainder Interpolation -/

section PolynomialCRT

variable {K ι : Type*} [Field K] [DecidableEq ι]

/-- In `K[X]`, for any index `i ∈ s` with `m i ≠ 0`, the Euclidean quotient
`(∏ j ∈ s, m j) / m i` equals the commutative-ring cofactor product `Ring.crtCofactor s m i`. -/
theorem prod_div_eq_crtCofactor {s : Finset ι} {m : ι → K[X]} {i : ι}
    (hi : i ∈ s) (hmi : m i ≠ 0) :
    (∏ j ∈ s, m j) / m i = Ring.crtCofactor s m i := by
  rw [Ring.crtCofactor_def, ← mul_prod_erase s m hi, mul_comm (m i),
    mul_div_cancel_right_of_ne_zero _ hmi]

/-- When all moduli `(m i)_{i ∈ s}` in `K[X]` are nonzero, the division-based CRT linear
combination `∑ i ∈ s, lam i * ((∏ j ∈ s, m j) / m i) * f i` coincides with
`Ring.crtSum s m f lam`. -/
theorem sum_mul_div_mul_eq_crtSum {s : Finset ι} {m lam f : ι → K[X]}
    (hm : ∀ i ∈ s, m i ≠ 0) :
    (∑ i ∈ s, lam i * ((∏ j ∈ s, m j) / m i) * f i) = Ring.crtSum s m f lam := by
  rw [Ring.crtSum_def]
  refine sum_congr rfl fun i hi ↦ ?_
  rw [prod_div_eq_crtCofactor hi (hm i hi)]
  ring

/-- Canonical Bézout inverse polynomial `λ_i(x) : K[X]` satisfying
`m i ∣ λ_i * Ring.crtCofactor s m i - 1` when the moduli are pairwise coprime on `s`. -/
@[expose] noncomputable def crtInvCoeff (s : Finset ι) (m : ι → K[X]) (i : ι) : K[X] :=
  Classical.epsilon (fun lam : K[X] ↦ m i ∣ lam * Ring.crtCofactor s m i - 1)

/-- Definitional unfolding of `Polynomial.crtInvCoeff`. -/
theorem crtInvCoeff_def (s : Finset ι) (m : ι → K[X]) (i : ι) :
    crtInvCoeff s m i =
      Classical.epsilon (fun lam : K[X] ↦ m i ∣ lam * Ring.crtCofactor s m i - 1) :=
  rfl

/-- When `(m j)_{j ∈ s}` is pairwise coprime on `s`, the canonical inverse coefficient
`Polynomial.crtInvCoeff s m i` satisfies `m i ∣ crtInvCoeff s m i * Ring.crtCofactor s m i - 1`
for every `i ∈ s`. -/
theorem dvd_crtInvCoeff_mul_crtCofactor_sub_one {s : Finset ι} {m : ι → K[X]}
    (hcop : Set.Pairwise (s : Set ι) (fun i j ↦ IsCoprime (m i) (m j)))
    {i : ι} (hi : i ∈ s) :
    m i ∣ crtInvCoeff s m i * Ring.crtCofactor s m i - 1 := by
  obtain ⟨u, v, huv⟩ := Ring.isCoprime_crtCofactor hcop hi
  have hex : ∃ lam : K[X], m i ∣ lam * Ring.crtCofactor s m i - 1 := by
    refine ⟨v, -u, ?_⟩
    calc
      v * Ring.crtCofactor s m i - 1
        = v * Ring.crtCofactor s m i - (u * m i + v * Ring.crtCofactor s m i) := by rw [huv]
      _ = m i * -u := by ring
  exact Classical.epsilon_spec hex

/-- The reduced CRT interpolant `Ring.crtSum s m f lam % ∏ i ∈ s, m i` with explicit inverse
coefficients `lam : ι → K[X]`. -/
@[expose] noncomputable def crtInterpolateWith (s : Finset ι) (m lam f : ι → K[X]) : K[X] :=
  Ring.crtSum s m f lam % ∏ i ∈ s, m i

/-- Definitional unfolding of `Polynomial.crtInterpolateWith`. -/
theorem crtInterpolateWith_def (s : Finset ι) (m lam f : ι → K[X]) :
    crtInterpolateWith s m lam f = Ring.crtSum s m f lam % ∏ i ∈ s, m i :=
  rfl

/-- The canonical reduced CRT interpolant
`Polynomial.crtInterpolateWith s m (crtInvCoeff s m) f`. -/
@[expose] noncomputable def crtInterpolate (s : Finset ι) (m f : ι → K[X]) : K[X] :=
  crtInterpolateWith s m (crtInvCoeff s m) f

/-- Definitional unfolding of `Polynomial.crtInterpolate`. -/
theorem crtInterpolate_def (s : Finset ι) (m f : ι → K[X]) :
    crtInterpolate s m f = crtInterpolateWith s m (crtInvCoeff s m) f :=
  rfl

/-- Evaluating `crtInterpolateWith` on the empty index set produces `0`. -/
@[simp]
theorem crtInterpolateWith_empty (m lam f : ι → K[X]) :
    crtInterpolateWith (∅ : Finset ι) m lam f = 0 := by
  simp [crtInterpolateWith_def, Ring.crtSum_def]

/-- Evaluating `crtInterpolate` on the empty index set produces `0`. -/
@[simp]
theorem crtInterpolate_empty (m f : ι → K[X]) :
    crtInterpolate (∅ : Finset ι) m f = 0 := by
  simp [crtInterpolate_def]

/-- `crtInterpolateWith` is already reduced modulo `∏ i ∈ s, m i`. -/
@[simp]
theorem crtInterpolateWith_mod_prod (s : Finset ι) (m lam f : ι → K[X]) :
    crtInterpolateWith s m lam f % (∏ i ∈ s, m i) = crtInterpolateWith s m lam f :=
  mod_mod_self _ _

/-- `crtInterpolate` is already reduced modulo `∏ i ∈ s, m i`. -/
@[simp]
theorem crtInterpolate_mod_prod (s : Finset ι) (m f : ι → K[X]) :
    crtInterpolate s m f % (∏ i ∈ s, m i) = crtInterpolate s m f :=
  crtInterpolateWith_mod_prod _ _ _ _

/-- If `m j ∣ lam j * Ring.crtCofactor s m j - 1` for all `j ∈ s`, then `Ring.crtSum s m f lam`
is congruent to `f i` modulo `m i` for every `i ∈ s`. -/
theorem crtSum_mod_eq {s : Finset ι} {m lam : ι → K[X]} (f : ι → K[X])
    (hlam : ∀ j ∈ s, m j ∣ lam j * Ring.crtCofactor s m j - 1)
    {i : ι} (hi : i ∈ s) :
    Ring.crtSum s m f lam % m i = f i % m i :=
  (mod_eq_mod_iff_dvd_sub (m i) (Ring.crtSum s m f lam) (f i)).mpr (Ring.dvd_crtSum_sub hlam hi)

/-- The reduced CRT interpolant `Polynomial.crtInterpolateWith s m lam f` satisfies
`crtInterpolateWith s m lam f % m i = f i % m i` for every `i ∈ s`. -/
theorem crtInterpolateWith_mod_eq {s : Finset ι} {m lam : ι → K[X]} (f : ι → K[X])
    (hlam : ∀ j ∈ s, m j ∣ lam j * Ring.crtCofactor s m j - 1)
    {i : ι} (hi : i ∈ s) :
    crtInterpolateWith s m lam f % m i = f i % m i := by
  rw [crtInterpolateWith_def, ← crtSum_mod_eq f hlam hi, mod_eq_mod_iff_dvd_sub]
  have hdvd_M : (∏ j ∈ s, m j) ∣ Ring.crtSum s m f lam % (∏ j ∈ s, m j) - Ring.crtSum s m f lam :=
    (mod_eq_mod_iff_dvd_sub _ _ _).mp (mod_mod_self _ _)
  exact (dvd_prod_of_mem m hi).trans hdvd_M

/-- Degree bound for `Polynomial.crtInterpolateWith s m lam f` when every modulus `m i` (`i ∈ s`)
is nonzero. -/
theorem degree_crtInterpolateWith_lt {s : Finset ι} {m : ι → K[X]} (lam f : ι → K[X])
    (hm : ∀ i ∈ s, m i ≠ 0) :
    (crtInterpolateWith s m lam f).degree < (∏ i ∈ s, m i).degree :=
  degree_mod_lt _ (prod_ne_zero_iff.mpr hm)

/-- **General solution characterization of polynomial CRT**: for pairwise coprime moduli
`(m i)_{i ∈ s}` in `K[X]` and inverse coefficients `lam` satisfying
`m i ∣ lam i * Ring.crtCofactor s m i - 1`, a polynomial `g : K[X]` satisfies
`g % m i = f i % m i` for all `i ∈ s` if and only if
`g % ∏ i ∈ s, m i = Ring.crtSum s m f lam % ∏ i ∈ s, m i`. -/
theorem forall_mod_eq_iff_mod_prod_eq {s : Finset ι} {m lam f : ι → K[X]}
    (hcop : Set.Pairwise (s : Set ι) (fun i j ↦ IsCoprime (m i) (m j)))
    (hlam : ∀ i ∈ s, m i ∣ lam i * Ring.crtCofactor s m i - 1)
    (g : K[X]) :
    (∀ i ∈ s, g % m i = f i % m i) ↔
      g % (∏ i ∈ s, m i) = Ring.crtSum s m f lam % (∏ i ∈ s, m i) := by
  have hsol : ∀ i ∈ s, m i ∣ Ring.crtSum s m f lam - f i :=
    fun _ hi ↦ Ring.dvd_crtSum_sub hlam hi
  constructor
  · intro hg
    rw [mod_eq_mod_iff_dvd_sub]
    exact Ring.prod_dvd_sub_of_forall_dvd_sub hcop
      (fun i hi ↦ (mod_eq_mod_iff_dvd_sub (m i) g (f i)).mp (hg i hi)) hsol
  · intro hM i hi
    have hdvd : m i ∣ g - Ring.crtSum s m f lam :=
      (dvd_prod_of_mem m hi).trans ((mod_eq_mod_iff_dvd_sub _ _ _).mp hM)
    rw [(mod_eq_mod_iff_dvd_sub _ _ _).mpr hdvd, crtSum_mod_eq f hlam hi]

/-- **Uniqueness of bounded-degree polynomial CRT solution**: if `g : K[X]` has
`g.degree < (∏ i ∈ s, m i).degree` and solves `g % m i = f i % m i` for all `i ∈ s`, then
`g = crtInterpolateWith s m lam f`. -/
theorem eq_crtInterpolateWith_of_degree_lt {s : Finset ι} {m lam f : ι → K[X]}
    (hcop : Set.Pairwise (s : Set ι) (fun i j ↦ IsCoprime (m i) (m j)))
    (hlam : ∀ i ∈ s, m i ∣ lam i * Ring.crtCofactor s m i - 1)
    {g : K[X]} (hdeg : g.degree < (∏ i ∈ s, m i).degree)
    (hcong : ∀ i ∈ s, g % m i = f i % m i) :
    g = crtInterpolateWith s m lam f := by
  have hmod := (forall_mod_eq_iff_mod_prod_eq hcop hlam g).mp hcong
  rwa [mod_eq_self_of_degree_lt hdeg] at hmod

/-- The canonical CRT interpolant `Polynomial.crtInterpolate s m f` solves
`crtInterpolate s m f % m i = f i % m i` for all `i ∈ s`. -/
theorem crtInterpolate_mod_eq {s : Finset ι} {m : ι → K[X]} (f : ι → K[X])
    (hcop : Set.Pairwise (s : Set ι) (fun i j ↦ IsCoprime (m i) (m j)))
    {i : ι} (hi : i ∈ s) :
    crtInterpolate s m f % m i = f i % m i :=
  crtInterpolateWith_mod_eq f
    (fun _ hj ↦ dvd_crtInvCoeff_mul_crtCofactor_sub_one hcop hj) hi

/-- Degree bound for the canonical CRT interpolant `Polynomial.crtInterpolate s m f`. -/
theorem degree_crtInterpolate_lt {s : Finset ι} {m : ι → K[X]} (f : ι → K[X])
    (hm : ∀ i ∈ s, m i ≠ 0) :
    (crtInterpolate s m f).degree < (∏ i ∈ s, m i).degree :=
  degree_crtInterpolateWith_lt (crtInvCoeff s m) f hm

/-- Uniqueness of bounded-degree CRT solution expressed via `Polynomial.crtInterpolate`. -/
theorem eq_crtInterpolate_of_degree_lt {s : Finset ι} {m f : ι → K[X]}
    (hcop : Set.Pairwise (s : Set ι) (fun i j ↦ IsCoprime (m i) (m j)))
    {g : K[X]} (hdeg : g.degree < (∏ i ∈ s, m i).degree)
    (hcong : ∀ i ∈ s, g % m i = f i % m i) :
    g = crtInterpolate s m f :=
  eq_crtInterpolateWith_of_degree_lt hcop
    (fun _ hj ↦ dvd_crtInvCoeff_mul_crtCofactor_sub_one hcop hj) hdeg hcong

omit [DecidableEq ι] in
/-- Any two polynomials `g₁, g₂ : K[X]` of degree `< (∏ i ∈ s, m i).degree` having the same
remainders modulo `m i` for all `i ∈ s` are equal. -/
theorem eq_of_degree_lt_of_forall_mod_eq {s : Finset ι} {m : ι → K[X]}
    (hcop : Set.Pairwise (s : Set ι) (fun i j ↦ IsCoprime (m i) (m j)))
    {g₁ g₂ : K[X]}
    (hdeg₁ : g₁.degree < (∏ i ∈ s, m i).degree)
    (hdeg₂ : g₂.degree < (∏ i ∈ s, m i).degree)
    (hcong : ∀ i ∈ s, g₁ % m i = g₂ % m i) :
    g₁ = g₂ := by
  classical
  exact (eq_crtInterpolate_of_degree_lt hcop hdeg₁ hcong).trans
    (eq_crtInterpolate_of_degree_lt hcop hdeg₂ (fun _ _ ↦ rfl)).symm

omit [DecidableEq ι] in
/-- **Existence and uniqueness of bounded-degree polynomial CRT solution**: for pairwise coprime
nonzero polynomials `(m i)_{i ∈ s}` in `K[X]` and any residues `(f i)_{i ∈ s}`, there exists a
unique polynomial `g : K[X]` with `g.degree < (∏ i ∈ s, m i).degree` and `g % m i = f i % m i`
for all `i ∈ s`. -/
theorem existsUnique_degree_lt_and_forall_mod_eq {s : Finset ι} {m : ι → K[X]} (f : ι → K[X])
    (hcop : Set.Pairwise (s : Set ι) (fun i j ↦ IsCoprime (m i) (m j)))
    (hm : ∀ i ∈ s, m i ≠ 0) :
    ∃! g : K[X], g.degree < (∏ i ∈ s, m i).degree ∧ ∀ i ∈ s, g % m i = f i % m i := by
  classical
  refine ⟨crtInterpolate s m f,
    ⟨degree_crtInterpolate_lt f hm, fun i hi ↦ crtInterpolate_mod_eq f hcop hi⟩, ?_⟩
  rintro g ⟨hdeg, hcong⟩
  exact eq_crtInterpolate_of_degree_lt hcop hdeg hcong

/-- Congruence invariance of `crtInterpolateWith` in its residue family `f` on `s`. -/
theorem crtInterpolateWith_congr {s : Finset ι} {m lam f₁ f₂ : ι → K[X]}
    (h : ∀ i ∈ s, f₁ i = f₂ i) :
    crtInterpolateWith s m lam f₁ = crtInterpolateWith s m lam f₂ := by
  rw [crtInterpolateWith_def, crtInterpolateWith_def, Ring.crtSum_def, Ring.crtSum_def]
  congr 1
  exact sum_congr rfl fun i hi ↦ by rw [h i hi]

/-- Congruence invariance of `crtInterpolate` in its residue family `f` on `s`. -/
theorem crtInterpolate_congr {s : Finset ι} {m f₁ f₂ : ι → K[X]}
    (h : ∀ i ∈ s, f₁ i = f₂ i) :
    crtInterpolate s m f₁ = crtInterpolate s m f₂ :=
  crtInterpolateWith_congr h

/-- Congruence invariance of `crtInterpolate` under replacing `f i` by any polynomial with the same
remainder modulo `m i` on `s`. -/
theorem crtInterpolate_congr_mod {s : Finset ι} {m f₁ f₂ : ι → K[X]}
    (hcop : Set.Pairwise (s : Set ι) (fun i j ↦ IsCoprime (m i) (m j)))
    (hm : ∀ i ∈ s, m i ≠ 0)
    (h : ∀ i ∈ s, f₁ i % m i = f₂ i % m i) :
    crtInterpolate s m f₁ = crtInterpolate s m f₂ :=
  eq_crtInterpolate_of_degree_lt hcop (degree_crtInterpolate_lt f₁ hm) fun i hi ↦
    (crtInterpolate_mod_eq f₁ hcop hi).trans (h i hi)

end PolynomialCRT

/-! ### Concrete Non-Vacuity and Degree-Sharpness Witnesses on `ℚ[X]` -/

section ConcreteWitnesses

private lemma ratLinear_moduli_pairwise_isCoprime :
    Set.Pairwise ((Finset.univ : Finset (Fin 2)) : Set (Fin 2))
      (fun i j ↦ IsCoprime ((![X - 1, X + 1] : Fin 2 → ℚ[X]) i)
        ((![X - 1, X + 1] : Fin 2 → ℚ[X]) j)) := by
  have hcop01 : IsCoprime (X - 1 : ℚ[X]) (X + 1) := by
    refine ⟨-C (2⁻¹ : ℚ), C (2⁻¹ : ℚ), ?_⟩
    calc
      -C (2⁻¹ : ℚ) * (X - 1) + C (2⁻¹ : ℚ) * (X + 1)
        = C (2⁻¹ : ℚ) * C 2 := by rw [map_ofNat]; ring
      _ = C ((2⁻¹ : ℚ) * 2) := by rw [← C_mul]
      _ = 1 := by rw [inv_mul_cancel₀ two_ne_zero, map_one]
  intro i _ j _ hij
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact hcop01
  · exact hcop01.symm
  · exact False.elim (hij rfl)

private lemma ratLinear_moduli_prod_degree :
    (∏ i ∈ (Finset.univ : Finset (Fin 2)), (![X - 1, X + 1] : Fin 2 → ℚ[X]) i).degree =
      (2 : WithBot ℕ) := by
  have hprod :
      (∏ i ∈ (Finset.univ : Finset (Fin 2)), (![X - 1, X + 1] : Fin 2 → ℚ[X]) i) =
        X ^ 2 - C 1 := by
    rw [Fin.prod_univ_two, map_one]
    dsimp
    ring
  rw [hprod, degree_X_pow_sub_C (by decide : 0 < 2) (1 : ℚ)]
  rfl

/-- Concrete `ℚ[X]` non-vacuity witness for `Polynomial.crtInterpolate`: with pairwise coprime
moduli `X - 1` and `X + 1` and target residues `3` and `1`, the unique bounded-degree interpolant
is `X + 2`. -/
theorem crtInterpolate_ratLinear_witness :
    crtInterpolate (Finset.univ : Finset (Fin 2))
        (![X - 1, X + 1] : Fin 2 → ℚ[X]) (![3, 1] : Fin 2 → ℚ[X]) =
      X + 2 := by
  have hdeg :
      (X + 2 : ℚ[X]).degree <
        (∏ i ∈ (Finset.univ : Finset (Fin 2)), (![X - 1, X + 1] : Fin 2 → ℚ[X]) i).degree := by
    rw [ratLinear_moduli_prod_degree]
    have h1 : (X + 2 : ℚ[X]).degree ≤ 1 := by
      have h2 : (2 : ℚ[X]) = C 2 := (map_ofNat C 2).symm
      rw [h2]
      exact (degree_add_le X (C 2)).trans (max_le degree_X_le (degree_C_le.trans (by decide)))
    exact h1.trans_lt (by decide)
  symm
  refine eq_crtInterpolate_of_degree_lt ratLinear_moduli_pairwise_isCoprime hdeg fun i _ ↦ ?_
  fin_cases i <;> dsimp <;> rw [mod_eq_mod_iff_dvd_sub] <;> exact ⟨1, by ring⟩

/-- Sharpness of the degree bound in `Polynomial.eq_crtInterpolate_of_degree_lt`: for the
coprime moduli `X - 1, X + 1 : ℚ[X]` (whose product `X ^ 2 - 1` has degree `2`), the quadratic
polynomial `X ^ 2 + X + 1` agrees with `X + 2` modulo both `X - 1` and `X + 1` yet is distinct
from `crtInterpolate univ ![X - 1, X + 1] ![3, 1]`. -/
theorem crtInterpolate_degree_sharpness_witness :
    let m : Fin 2 → ℚ[X] := ![X - 1, X + 1]
    let f : Fin 2 → ℚ[X] := ![3, 1]
    let g₂ : ℚ[X] := X ^ 2 + X + 1
    (∀ i : Fin 2, g₂ % m i = f i % m i) ∧
      g₂ ≠ crtInterpolate Finset.univ m f ∧
      (∏ i ∈ (Finset.univ : Finset (Fin 2)), m i).degree ≤ g₂.degree := by
  intro m f g₂
  have hmod : ∀ i : Fin 2, g₂ % m i = f i % m i := by
    intro i
    fin_cases i <;> dsimp [m, f, g₂] <;> rw [mod_eq_mod_iff_dvd_sub]
    · exact ⟨X + 2, by ring⟩
    · exact ⟨X, by ring⟩
  have hne : g₂ ≠ crtInterpolate Finset.univ m f := by
    rw [crtInterpolate_ratLinear_witness]
    intro hEq
    have hcoeff := congrArg (fun p : ℚ[X] ↦ p.coeff 2) hEq
    simp only [g₂, coeff_add, coeff_X_pow, coeff_X, coeff_one] at hcoeff
    norm_num at hcoeff
  have hdeg_g₂ : (g₂ : ℚ[X]).degree = (2 : WithBot ℕ) := by
    have hne_g₂ : (X ^ 2 + X + 1 : ℚ[X]) ≠ 0 := by
      intro h0
      have hc2 := congrArg (fun p : ℚ[X] ↦ p.coeff 2) h0
      simp only [coeff_add, coeff_X_pow, coeff_X, coeff_one, coeff_zero] at hc2
      norm_num at hc2
    rw [degree_eq_natDegree hne_g₂]
    have h1 : (X + 1 : ℚ[X]).natDegree < (X ^ 2 : ℚ[X]).natDegree := by
      have hC1 : (1 : ℚ[X]) = C 1 := (map_one C).symm
      rw [hC1, natDegree_X_pow, natDegree_X_add_C]
      decide
    have hnat : (X ^ 2 + X + 1 : ℚ[X]).natDegree = 2 := by
      have hadd : (X ^ 2 + (X + 1 : ℚ[X])).natDegree = 2 := by
        rw [natDegree_add_eq_left_of_natDegree_lt h1, natDegree_X_pow]
      simpa [add_assoc] using hadd
    rw [hnat]
    rfl
  have hdeg_le :
      (∏ i ∈ (Finset.univ : Finset (Fin 2)), m i).degree ≤ g₂.degree := by
    rw [ratLinear_moduli_prod_degree, hdeg_g₂]
  exact ⟨hmod, hne, hdeg_le⟩

end ConcreteWitnesses

end Polynomial

