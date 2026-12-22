module

public import PaperLib.Algebra.LinearRecurrence.GosperSummation.Defs

/-!
# Existence and Construction of the Gosper Decomposition

This module defines the Gosper decomposition predicate on polynomial pairs and rational functions
over a field `K` and proves that every rational function admits a Gosper decomposition (including
monic normalizations and nonzero-numerator guarantees), together with concrete decomposition
witnesses.

1. **Gosper decomposition predicates and bridges** (`PaperLib.Polynomial.IsGosperDecomposition`,
   `PaperLib.RatFunc.IsGosperDecomposition`): definitional characterizations, nonvanishing of
   `p.comp (X - 1)` and the denominator product, cleared-denominator identity
   `PaperLib.RatFunc.IsGosperDecomposition.mul_eq`, numerator nonvanishing characterization
   `PaperLib.RatFunc.IsGosperDecomposition.ne_zero_iff_q_ne_zero`, monic normalization
   `PaperLib.RatFunc.IsGosperDecomposition.monic`, and polynomial/rational-function bridge lemmas.
2. **Existence of Gosper decompositions**: over an arbitrary field `K`, iterative elimination of
   non-coprime integer shifts `gcd q₀ (r₀(X + j))` strictly decreases `r₀.natDegree` while
   telescoping factors into `p` (`PaperLib.Polynomial.exists_gosperDecomposition`,
   `PaperLib.Polynomial.exists_gosperDecomposition_of_ne_zero`,
   `PaperLib.RatFunc.exists_gosperDecomposition`,
   `PaperLib.RatFunc.exists_gosperDecomposition_of_ne_zero`,
   `PaperLib.RatFunc.exists_gosperDecomposition_monic`).
3. **Concrete nontrivial witnesses**: decompositions for `0`, `1`, `(X + 1)⁻¹`, `(X + 1) / X`
   (together with a negative witness showing `(1, X + 1, X)` fails shift-coprimality),
   `(X + 2) / X` (illustrating a shift-`2` telescoping factor `p = (X + 1) * (X + 2)`), and
   `(X - 1) / X` and `X / (X + 2)` over characteristic-zero fields.

## Main definitions

* `PaperLib.Polynomial.IsGosperDecomposition`: Gosper decomposition predicate for polynomial
  ratios `a / b`.
* `PaperLib.RatFunc.IsGosperDecomposition`: Gosper decomposition predicate for rational functions
  `z : K(X)`.

## Main results

* `PaperLib.Polynomial.exists_gosperDecomposition`,
  `PaperLib.Polynomial.exists_gosperDecomposition_of_ne_zero`: existence of Gosper decompositions
  for polynomial ratios over an arbitrary field.
* `PaperLib.RatFunc.exists_gosperDecomposition`,
  `PaperLib.RatFunc.exists_gosperDecomposition_of_ne_zero`,
  `PaperLib.RatFunc.exists_gosperDecomposition_monic`: existence and monic normalization of Gosper
  decompositions for rational functions.
* `PaperLib.RatFunc.IsGosperDecomposition.mul_eq`,
  `PaperLib.RatFunc.IsGosperDecomposition.ne_zero_iff_q_ne_zero`,
  `PaperLib.RatFunc.IsGosperDecomposition.monic`: algebraic API for Gosper decompositions.

## References

* R. W. Gosper, *Decision procedure for indefinite hypergeometric summation*, Proceedings of the
  National Academy of Sciences 75 (1978), 40--42, `doi:10.1073/pnas.75.1.40`.
* P. Paule, *Greatest Factorial Factorization and Symbolic Summation*, Journal of Symbolic
  Computation 20 (1995), 235--268, `doi:10.1006/jsco.1995.1049`.
* M. Kauers and P. Paule, *The Concrete Tetrahedron*, Springer, Wien, 2011,
  `doi:10.1007/978-3-7091-0445-3`.
* J. von zur Gathen and J. Gerhard, *Modern Computer Algebra*, Cambridge University Press, 2013,
  `doi:10.1017/cbo9781139856065`.
* Hossein Teimoori Faal, *On Gosper-Karaji algebraic Identities*, arXiv:2212.10979 (2022)
  (source licensed under CC BY 4.0).

## Tags

Gosper decomposition, shift coprime, rational function, hypergeometric summation
-/

public section

open scoped Polynomial RatFunc

/-! ### 1. Gosper decomposition predicates and bridge API -/

section Predicates

variable {K : Type*} [Field K]

namespace PaperLib.Polynomial

open _root_.Polynomial

/-- A triple `(p, q, r)` of polynomials over `K` is a *Gosper decomposition* of the polynomial
ratio `a / b` if `p ≠ 0`, `r ≠ 0`, `(p * q) / (p(X - 1) * r) = a / b` in `K(X)`, and `q` and `r`
are shift-coprime (`PaperLib.Polynomial.IsShiftCoprime q r`). -/
@[expose] def IsGosperDecomposition (a b p q r : K[X]) : Prop :=
  p ≠ 0 ∧ r ≠ 0 ∧
    algebraMap K[X] K⟮X⟯ a / algebraMap K[X] K⟮X⟯ b =
      algebraMap K[X] K⟮X⟯ (p * q) / algebraMap K[X] K⟮X⟯ (p.comp (X - 1) * r) ∧
    IsShiftCoprime q r

/-- Definitional formula for `PaperLib.Polynomial.IsGosperDecomposition`. -/
theorem isGosperDecomposition_def (a b p q r : K[X]) :
    IsGosperDecomposition a b p q r =
      (p ≠ 0 ∧ r ≠ 0 ∧
        algebraMap K[X] K⟮X⟯ a / algebraMap K[X] K⟮X⟯ b =
          algebraMap K[X] K⟮X⟯ (p * q) / algebraMap K[X] K⟮X⟯ (p.comp (X - 1) * r) ∧
        IsShiftCoprime q r) :=
  rfl

/-- Equivalence characterization of `PaperLib.Polynomial.IsGosperDecomposition`. -/
@[grind =]
theorem isGosperDecomposition_iff (a b p q r : K[X]) :
    IsGosperDecomposition a b p q r ↔
      p ≠ 0 ∧ r ≠ 0 ∧
        algebraMap K[X] K⟮X⟯ a / algebraMap K[X] K⟮X⟯ b =
          algebraMap K[X] K⟮X⟯ (p * q) / algebraMap K[X] K⟮X⟯ (p.comp (X - 1) * r) ∧
        IsShiftCoprime q r :=
  Iff.rfl

/-- The polynomial `p` in a Gosper decomposition is nonzero. -/
theorem IsGosperDecomposition.p_ne_zero {a b p q r : K[X]}
    (h : IsGosperDecomposition a b p q r) :
    p ≠ 0 :=
  h.1

/-- The denominator factor `r` in a Gosper decomposition is nonzero. -/
theorem IsGosperDecomposition.r_ne_zero {a b p q r : K[X]}
    (h : IsGosperDecomposition a b p q r) :
    r ≠ 0 :=
  h.2.1

/-- The rational-function identity of a polynomial Gosper decomposition. -/
theorem IsGosperDecomposition.eq_div {a b p q r : K[X]}
    (h : IsGosperDecomposition a b p q r) :
    algebraMap K[X] K⟮X⟯ a / algebraMap K[X] K⟮X⟯ b =
      algebraMap K[X] K⟮X⟯ (p * q) / algebraMap K[X] K⟮X⟯ (p.comp (X - 1) * r) :=
  h.2.2.1

/-- The factors `q` and `r` in a polynomial Gosper decomposition are shift-coprime. -/
theorem IsGosperDecomposition.isShiftCoprime {a b p q r : K[X]}
    (h : IsGosperDecomposition a b p q r) :
    IsShiftCoprime q r :=
  h.2.2.2

private lemma comp_X_sub_C_ne_zero {p : K[X]} (hp : p ≠ 0) (c : K) :
    p.comp (X - C c) ≠ 0 := by
  intro hzero
  apply hp
  have hcomp := congrArg (fun f : K[X] ↦ f.comp (X + C c)) hzero
  simpa [comp_assoc] using hcomp

/-- The backward shift `p(X - 1)` of a polynomial Gosper decomposition is nonzero. -/
theorem IsGosperDecomposition.comp_X_sub_one_ne_zero {a b p q r : K[X]}
    (h : IsGosperDecomposition a b p q r) :
    p.comp (X - 1) ≠ 0 := by
  simpa [C_1] using comp_X_sub_C_ne_zero h.p_ne_zero 1

end PaperLib.Polynomial

namespace PaperLib.RatFunc

open _root_.RatFunc

/-- A triple `(p, q, r)` of polynomials over `K` is a *Gosper decomposition* of a rational
function `z : K(X)` if `p ≠ 0`, `r ≠ 0`, `z = (p * q) / (p(X - 1) * r)` in `K(X)`, and `q` and
`r` are shift-coprime (`PaperLib.Polynomial.IsShiftCoprime q r`). -/
@[expose] def IsGosperDecomposition (z : K⟮X⟯) (p q r : K[X]) : Prop :=
  p ≠ 0 ∧ r ≠ 0 ∧
    z = algebraMap K[X] K⟮X⟯ (p * q) / algebraMap K[X] K⟮X⟯ (p.comp (Polynomial.X - 1) * r) ∧
    Polynomial.IsShiftCoprime q r

/-- Definitional formula for `PaperLib.RatFunc.IsGosperDecomposition`. -/
theorem isGosperDecomposition_def (z : K⟮X⟯) (p q r : K[X]) :
    IsGosperDecomposition z p q r =
      (p ≠ 0 ∧ r ≠ 0 ∧
        z = algebraMap K[X] K⟮X⟯ (p * q) / algebraMap K[X] K⟮X⟯ (p.comp (Polynomial.X - 1) * r) ∧
        Polynomial.IsShiftCoprime q r) :=
  rfl

/-- Equivalence characterization of `PaperLib.RatFunc.IsGosperDecomposition`. -/
@[grind =]
theorem isGosperDecomposition_iff (z : K⟮X⟯) (p q r : K[X]) :
    IsGosperDecomposition z p q r ↔
      p ≠ 0 ∧ r ≠ 0 ∧
        z = algebraMap K[X] K⟮X⟯ (p * q) / algebraMap K[X] K⟮X⟯ (p.comp (Polynomial.X - 1) * r) ∧
        Polynomial.IsShiftCoprime q r :=
  Iff.rfl

/-- The polynomial `p` in a Gosper decomposition of `z` is nonzero. -/
theorem IsGosperDecomposition.p_ne_zero {z : K⟮X⟯} {p q r : K[X]}
    (h : IsGosperDecomposition z p q r) :
    p ≠ 0 :=
  h.1

/-- The denominator factor `r` in a Gosper decomposition of `z` is nonzero. -/
theorem IsGosperDecomposition.r_ne_zero {z : K⟮X⟯} {p q r : K[X]}
    (h : IsGosperDecomposition z p q r) :
    r ≠ 0 :=
  h.2.1

/-- The rational-function quotient formula of a Gosper decomposition of `z`. -/
theorem IsGosperDecomposition.eq_div {z : K⟮X⟯} {p q r : K[X]}
    (h : IsGosperDecomposition z p q r) :
    z = algebraMap K[X] K⟮X⟯ (p * q) / algebraMap K[X] K⟮X⟯ (p.comp (Polynomial.X - 1) * r) :=
  h.2.2.1

/-- The factors `q` and `r` in a Gosper decomposition of `z` are shift-coprime. -/
theorem IsGosperDecomposition.isShiftCoprime {z : K⟮X⟯} {p q r : K[X]}
    (h : IsGosperDecomposition z p q r) :
    Polynomial.IsShiftCoprime q r :=
  h.2.2.2

/-- The backward shift `p(X - 1)` in a Gosper decomposition of `z` is nonzero. -/
theorem IsGosperDecomposition.comp_X_sub_one_ne_zero {z : K⟮X⟯} {p q r : K[X]}
    (h : IsGosperDecomposition z p q r) :
    p.comp (Polynomial.X - 1) ≠ 0 := by
  intro hzero
  apply h.p_ne_zero
  have hcomp := congrArg (fun f : K[X] ↦ f.comp (Polynomial.X + 1)) hzero
  simpa [Polynomial.comp_assoc] using hcomp

/-- The denominator product `p(X - 1) * r` in a Gosper decomposition of `z` is nonzero. -/
theorem IsGosperDecomposition.denom_mul_ne_zero {z : K⟮X⟯} {p q r : K[X]}
    (h : IsGosperDecomposition z p q r) :
    p.comp (Polynomial.X - 1) * r ≠ 0 :=
  mul_ne_zero h.comp_X_sub_one_ne_zero h.r_ne_zero

/-- Cleared-denominator identity for a Gosper decomposition of `z`. -/
theorem IsGosperDecomposition.mul_eq {z : K⟮X⟯} {p q r : K[X]}
    (h : IsGosperDecomposition z p q r) :
    z * algebraMap K[X] K⟮X⟯ (p.comp (Polynomial.X - 1) * r) = algebraMap K[X] K⟮X⟯ (p * q) := by
  rw [h.eq_div]
  exact div_mul_cancel₀ _ (algebraMap_ne_zero h.denom_mul_ne_zero)

/-- In a Gosper decomposition of `z`, `z ≠ 0` if and only if `q ≠ 0`. -/
theorem IsGosperDecomposition.ne_zero_iff_q_ne_zero {z : K⟮X⟯} {p q r : K[X]}
    (h : IsGosperDecomposition z p q r) :
    z ≠ 0 ↔ q ≠ 0 := by
  have hden : algebraMap K[X] K⟮X⟯ (p.comp (Polynomial.X - 1) * r) ≠ 0 :=
    algebraMap_ne_zero h.denom_mul_ne_zero
  rw [h.eq_div, ne_eq, div_eq_zero_iff]
  simp only [hden, or_false, map_eq_zero_iff _ (algebraMap_injective K), mul_eq_zero,
    h.p_ne_zero, false_or]

/-- Converting a `RatFunc.IsGosperDecomposition` to `Polynomial.IsGosperDecomposition` for any
polynomial fraction representation of `z`. -/
theorem IsGosperDecomposition.polynomial {z : K⟮X⟯} {p q r : K[X]}
    (h : IsGosperDecomposition z p q r) {a b : K[X]}
    (hz : z = algebraMap K[X] K⟮X⟯ a / algebraMap K[X] K⟮X⟯ b) :
    Polynomial.IsGosperDecomposition a b p q r :=
  ⟨h.p_ne_zero, h.r_ne_zero, hz.symm.trans h.eq_div, h.isShiftCoprime⟩

/-- Converting a `RatFunc.IsGosperDecomposition` to
`Polynomial.IsGosperDecomposition z.num z.denom`. -/
theorem IsGosperDecomposition.num_denom {z : K⟮X⟯} {p q r : K[X]}
    (h : IsGosperDecomposition z p q r) :
    Polynomial.IsGosperDecomposition z.num z.denom p q r :=
  h.polynomial z.num_div_denom.symm

/-- Normalizing a Gosper decomposition so that both `p` and `r` are monic. -/
theorem IsGosperDecomposition.monic {z : K⟮X⟯} {p q r : K[X]}
    (h : IsGosperDecomposition z p q r) :
    ∃ p' q' r' : K[X], IsGosperDecomposition z p' q' r' ∧ p'.Monic ∧ r'.Monic := by
  let u : K := p.leadingCoeff
  let v : K := r.leadingCoeff
  have hu : u ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr h.p_ne_zero
  have hv : v ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr h.r_ne_zero
  let p' : K[X] := Polynomial.C u⁻¹ * p
  let q' : K[X] := Polynomial.C v⁻¹ * q
  let r' : K[X] := Polynomial.C v⁻¹ * r
  have hp'_monic : p'.Monic := by
    rw [show p' = p * Polynomial.C u⁻¹ by simp [p', mul_comm]]
    exact Polynomial.monic_mul_leadingCoeff_inv h.p_ne_zero
  have hr'_monic : r'.Monic := by
    rw [show r' = r * Polynomial.C v⁻¹ by simp [r', mul_comm]]
    exact Polynomial.monic_mul_leadingCoeff_inv h.r_ne_zero
  have hshift_p' : p'.comp (Polynomial.X - 1) =
      Polynomial.C u⁻¹ * p.comp (Polynomial.X - 1) := by
    simp [p', Polynomial.mul_comp]
  have hsc' : Polynomial.IsShiftCoprime q' r' := by
    have hq_dvd : q' ∣ q := ⟨Polynomial.C v, by
      calc q = (Polynomial.C v * Polynomial.C v⁻¹) * q := by
            rw [← Polynomial.C_mul, mul_inv_cancel₀ hv, Polynomial.C_1, one_mul]
        _ = q' * Polynomial.C v := by simp only [q']; ring⟩
    have hr_dvd : r' ∣ r := ⟨Polynomial.C v, by
      calc r = (Polynomial.C v * Polynomial.C v⁻¹) * r := by
            rw [← Polynomial.C_mul, mul_inv_cancel₀ hv, Polynomial.C_1, one_mul]
        _ = r' * Polynomial.C v := by simp only [r']; ring⟩
    exact (h.isShiftCoprime.of_dvd_left hq_dvd).of_dvd_right hr_dvd
  have hdiv : z = algebraMap K[X] K⟮X⟯ (p' * q') /
      algebraMap K[X] K⟮X⟯ (p'.comp (Polynomial.X - 1) * r') := by
    have hc_ne : algebraMap K[X] K⟮X⟯ (Polynomial.C u⁻¹ * Polynomial.C v⁻¹) ≠ 0 := by
      refine algebraMap_ne_zero (mul_ne_zero ?_ ?_)
      · simp [inv_ne_zero hu]
      · simp [inv_ne_zero hv]
    have hnum : p' * q' = (Polynomial.C u⁻¹ * Polynomial.C v⁻¹) * (p * q) := by
      simp only [p', q']
      ring
    have hden : p'.comp (Polynomial.X - 1) * r' =
        (Polynomial.C u⁻¹ * Polynomial.C v⁻¹) * (p.comp (Polynomial.X - 1) * r) := by
      rw [hshift_p']
      simp only [r']
      ring
    rw [hnum, hden, map_mul (algebraMap K[X] K⟮X⟯) _ (p * q),
      map_mul (algebraMap K[X] K⟮X⟯) _ (p.comp (Polynomial.X - 1) * r),
      mul_div_mul_left _ _ hc_ne]
    exact h.eq_div
  exact ⟨p', q', r', ⟨hp'_monic.ne_zero, hr'_monic.ne_zero, hdiv, hsc'⟩, hp'_monic, hr'_monic⟩

end PaperLib.RatFunc

namespace PaperLib.Polynomial

open _root_.Polynomial

/-- Converting a polynomial Gosper decomposition to a rational-function Gosper decomposition of
`algebraMap a / algebraMap b`. -/
theorem IsGosperDecomposition.ratFunc {a b p q r : K[X]}
    (h : IsGosperDecomposition a b p q r) :
    RatFunc.IsGosperDecomposition (algebraMap K[X] K⟮X⟯ a / algebraMap K[X] K⟮X⟯ b) p q r :=
  ⟨h.p_ne_zero, h.r_ne_zero, h.eq_div, h.isShiftCoprime⟩

/-- Equivalence between polynomial and rational-function Gosper decompositions. -/
theorem isGosperDecomposition_iff_ratFunc (a b p q r : K[X]) :
    IsGosperDecomposition a b p q r ↔
      RatFunc.IsGosperDecomposition (algebraMap K[X] K⟮X⟯ a / algebraMap K[X] K⟮X⟯ b) p q r :=
  Iff.rfl

end PaperLib.Polynomial

end Predicates

/-! ### 2. Existence of Gosper decompositions -/

section Existence

variable {K : Type*} [Field K]

namespace PaperLib.Polynomial

open _root_.Polynomial

private lemma prod_comp_X_sub_C_telescope (g : K[X]) (j : ℕ) :
    g * (∏ i ∈ Finset.range j, g.comp (X - C (i : K))).comp (X - 1) =
      (∏ i ∈ Finset.range j, g.comp (X - C (i : K))) * g.comp (X - C (j : K)) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Finset.prod_range_succ, mul_comp]
    have hshift : (g.comp (X - C (j : K))).comp (X - 1) =
        g.comp (X - C ((j + 1 : ℕ) : K)) := by
      rw [comp_assoc]
      congr 1
      simp only [sub_comp, X_comp, C_comp, Nat.cast_add, Nat.cast_one, map_add, C_1]
      ring
    rw [hshift, ← mul_assoc, ih, mul_assoc]

private lemma gosper_reduction_step {p₀ q₀ r₀ : K[X]} (hp₀ : p₀ ≠ 0) (hq₀ : q₀ ≠ 0)
    (hr₀ : r₀ ≠ 0) (hnot : ¬ IsShiftCoprime q₀ r₀) :
    ∃ p₁ q₁ r₁ : K[X], p₁ ≠ 0 ∧ q₁ ≠ 0 ∧ r₁ ≠ 0 ∧ r₁.natDegree < r₀.natDegree ∧
      algebraMap K[X] K⟮X⟯ (p₀ * q₀) / algebraMap K[X] K⟮X⟯ (p₀.comp (X - 1) * r₀) =
        algebraMap K[X] K⟮X⟯ (p₁ * q₁) / algebraMap K[X] K⟮X⟯ (p₁.comp (X - 1) * r₁) := by
  classical
  rw [isShiftCoprime_iff] at hnot
  push Not at hnot
  obtain ⟨j, hj⟩ := hnot
  let g : K[X] := EuclideanDomain.gcd q₀ (r₀.comp (X + C (j : K)))
  have hg_dvd_q : g ∣ q₀ := EuclideanDomain.gcd_dvd_left _ _
  have hg_dvd_rshift : g ∣ r₀.comp (X + C (j : K)) := EuclideanDomain.gcd_dvd_right _ _
  have hg_ne : g ≠ 0 := fun hg0 ↦ hq₀ (zero_dvd_iff.mp (hg0 ▸ hg_dvd_q))
  have hg_not_unit : ¬ IsUnit g := fun hgu ↦ hj ((EuclideanDomain.gcd_isUnit_iff).mp hgu)
  have hg_deg : 0 < g.natDegree := by
    by_contra hle
    have hdeg0 : g.natDegree = 0 := Nat.eq_zero_of_not_pos hle
    obtain ⟨c, hc⟩ := natDegree_eq_zero.mp hdeg0
    have hc_ne : c ≠ 0 := fun hc0 ↦ hg_ne (by rw [← hc, hc0, C_0])
    exact hg_not_unit (by rw [← hc]; exact isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc_ne))
  let gSub : K[X] := g.comp (X - C (j : K))
  have hgSub_dvd_r : gSub ∣ r₀ := (dvd_comp_X_add_C_iff g r₀ (j : K)).mp hg_dvd_rshift
  have hgSub_ne : gSub ≠ 0 := comp_X_sub_C_ne_zero hg_ne (j : K)
  have hgSub_deg : 0 < gSub.natDegree := by
    have hcomp_deg : gSub.natDegree = g.natDegree := by
      rw [show gSub = g.comp (X - C (j : K)) from rfl, natDegree_comp, natDegree_X_sub_C, mul_one]
    omega
  let q₁ : K[X] := q₀ / g
  let r₁ : K[X] := r₀ / gSub
  have hq_mul : g * q₁ = q₀ := EuclideanDomain.mul_div_cancel' hg_ne hg_dvd_q
  have hr_mul : gSub * r₁ = r₀ := EuclideanDomain.mul_div_cancel' hgSub_ne hgSub_dvd_r
  have hq₁ : q₁ ≠ 0 := fun h0 ↦ hq₀ (by rw [← hq_mul, h0, mul_zero])
  have hr₁ : r₁ ≠ 0 := fun h0 ↦ hr₀ (by rw [← hr_mul, h0, mul_zero])
  have hr₁_deg : r₁.natDegree < r₀.natDegree := by
    have hmul_deg : r₀.natDegree = gSub.natDegree + r₁.natDegree := by
      rw [← hr_mul, natDegree_mul hgSub_ne hr₁]
    omega
  let P : K[X] := ∏ i ∈ Finset.range j, g.comp (X - C (i : K))
  have hP_ne : P ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro i _
    exact comp_X_sub_C_ne_zero hg_ne (i : K)
  let p₁ : K[X] := p₀ * P
  have hp₁ : p₁ ≠ 0 := mul_ne_zero hp₀ hP_ne
  have hp₀_shift : p₀.comp (X - 1) ≠ 0 := by
    simpa [C_1] using comp_X_sub_C_ne_zero hp₀ 1
  have hp₁_shift : p₁.comp (X - 1) ≠ 0 := by
    simpa [C_1] using comp_X_sub_C_ne_zero hp₁ 1
  have hden₀ : algebraMap K[X] K⟮X⟯ (p₀.comp (X - 1) * r₀) ≠ 0 :=
    RatFunc.algebraMap_ne_zero (mul_ne_zero hp₀_shift hr₀)
  have hden₁ : algebraMap K[X] K⟮X⟯ (p₁.comp (X - 1) * r₁) ≠ 0 :=
    RatFunc.algebraMap_ne_zero (mul_ne_zero hp₁_shift hr₁)
  refine ⟨p₁, q₁, r₁, hp₁, hq₁, hr₁, hr₁_deg, ?_⟩
  rw [div_eq_div_iff hden₀ hden₁, ← map_mul, ← map_mul]
  congr 1
  have htel : g * P.comp (X - 1) = P * gSub := prod_comp_X_sub_C_telescope g j
  calc (p₀ * q₀) * (p₁.comp (X - 1) * r₁)
      = (p₀ * (g * q₁)) * ((p₀.comp (X - 1) * P.comp (X - 1)) * r₁) := by
          rw [hq_mul]; simp [p₁, mul_comp]
    _ = (p₀ * p₀.comp (X - 1) * q₁ * r₁) * (g * P.comp (X - 1)) := by ring
    _ = (p₀ * p₀.comp (X - 1) * q₁ * r₁) * (P * gSub) := by rw [htel]
    _ = (p₁ * q₁) * (p₀.comp (X - 1) * r₀) := by
          rw [← hr_mul]; simp only [p₁]; ring

private lemma exists_gosperDecomposition_aux :
    ∀ n : ℕ, ∀ p₀ q₀ r₀ : K[X], p₀ ≠ 0 → q₀ ≠ 0 → r₀ ≠ 0 → r₀.natDegree ≤ n →
      ∃ p q r : K[X], p ≠ 0 ∧ q ≠ 0 ∧ r ≠ 0 ∧
        algebraMap K[X] K⟮X⟯ (p₀ * q₀) / algebraMap K[X] K⟮X⟯ (p₀.comp (X - 1) * r₀) =
          algebraMap K[X] K⟮X⟯ (p * q) / algebraMap K[X] K⟮X⟯ (p.comp (X - 1) * r) ∧
        IsShiftCoprime q r := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro p₀ q₀ r₀ hp₀ hq₀ hr₀ hdeg
    by_cases hsc : IsShiftCoprime q₀ r₀
    · exact ⟨p₀, q₀, r₀, hp₀, hq₀, hr₀, rfl, hsc⟩
    · obtain ⟨p₁, q₁, r₁, hp₁, hq₁, hr₁, hr₁_deg, hstep⟩ :=
        gosper_reduction_step hp₀ hq₀ hr₀ hsc
      obtain ⟨p, q, r, hp, hq, hr, hrec, hsc'⟩ :=
        ih r₁.natDegree (lt_of_lt_of_le hr₁_deg hdeg) p₁ q₁ r₁ hp₁ hq₁ hr₁ le_rfl
      exact ⟨p, q, r, hp, hq, hr, hstep.trans hrec, hsc'⟩

/-- Every pair of nonzero polynomials `a, b : K[X]` admits a Gosper decomposition with `q ≠ 0`
over an arbitrary field `K`. -/
theorem exists_gosperDecomposition_of_ne_zero {a b : K[X]} (ha : a ≠ 0) (hb : b ≠ 0) :
    ∃ p q r : K[X], IsGosperDecomposition a b p q r ∧ q ≠ 0 := by
  obtain ⟨p, q, r, hp, hq, hr, heq, hsc⟩ :=
    exists_gosperDecomposition_aux b.natDegree 1 a b one_ne_zero ha hb le_rfl
  refine ⟨p, q, r, ⟨hp, hr, ?_, hsc⟩, hq⟩
  simpa using heq

/-- Every pair of polynomials `a, b : K[X]` admits a Gosper decomposition over an arbitrary
field `K` (taking `(1, 0, 1)` when `a = 0` or `b = 0`). -/
theorem exists_gosperDecomposition (a b : K[X]) :
    ∃ p q r : K[X], IsGosperDecomposition a b p q r := by
  by_cases ha : a = 0
  · refine ⟨1, 0, 1, one_ne_zero, one_ne_zero, ?_, isShiftCoprime_one_right 0⟩
    simp [ha]
  by_cases hb : b = 0
  · refine ⟨1, 0, 1, one_ne_zero, one_ne_zero, ?_, isShiftCoprime_one_right 0⟩
    simp [hb]
  obtain ⟨p, q, r, h, -⟩ := exists_gosperDecomposition_of_ne_zero ha hb
  exact ⟨p, q, r, h⟩

end PaperLib.Polynomial

namespace PaperLib.RatFunc

open _root_.RatFunc

/-- Every rational function `z : K(X)` over an arbitrary field `K` admits a Gosper
decomposition. -/
theorem exists_gosperDecomposition (z : K⟮X⟯) :
    ∃ p q r : K[X], IsGosperDecomposition z p q r := by
  obtain ⟨p, q, r, h⟩ := Polynomial.exists_gosperDecomposition z.num z.denom
  exact ⟨p, q, r, by simpa [z.num_div_denom] using h.ratFunc⟩

/-- Every nonzero rational function `z : K(X)` over an arbitrary field `K` admits a Gosper
decomposition with `q ≠ 0`. -/
theorem exists_gosperDecomposition_of_ne_zero {z : K⟮X⟯} (hz : z ≠ 0) :
    ∃ p q r : K[X], IsGosperDecomposition z p q r ∧ q ≠ 0 := by
  obtain ⟨p, q, r, h⟩ := exists_gosperDecomposition z
  exact ⟨p, q, r, h, h.ne_zero_iff_q_ne_zero.mp hz⟩

/-- Every rational function `z : K(X)` over an arbitrary field `K` admits a Gosper
decomposition `(p, q, r)` with both `p` and `r` monic. -/
theorem exists_gosperDecomposition_monic (z : K⟮X⟯) :
    ∃ p q r : K[X], IsGosperDecomposition z p q r ∧ p.Monic ∧ r.Monic := by
  obtain ⟨p, q, r, h⟩ := exists_gosperDecomposition z
  exact h.monic

end PaperLib.RatFunc

end Existence

/-! ### 3. Concrete nontrivial Gosper decomposition witnesses -/

namespace PaperLib.RatFunc

open _root_.RatFunc

section FieldWitnesses

variable {K : Type*} [Field K]

/-- Witness for `0`: `(1, 0, 1)` is a Gosper decomposition of `0 : K(X)`. -/
theorem isGosperDecomposition_zero :
    IsGosperDecomposition (0 : K⟮X⟯) 1 0 1 := by
  refine ⟨one_ne_zero, one_ne_zero, ?_, Polynomial.isShiftCoprime_one_right 0⟩
  simp

/-- Witness for `1`: `(1, 1, 1)` is a Gosper decomposition of `1 : K(X)`. -/
theorem isGosperDecomposition_one :
    IsGosperDecomposition (1 : K⟮X⟯) 1 1 1 := by
  refine ⟨one_ne_zero, one_ne_zero, ?_, Polynomial.isShiftCoprime_one_left 1⟩
  simp

/-- Witness for `(X + 1)⁻¹`: `(1, 1, X + 1)` is a Gosper decomposition of `(X + 1)⁻¹` over any
field `K`. -/
theorem isGosperDecomposition_inv_X_add_one :
    IsGosperDecomposition (X + 1 : K⟮X⟯)⁻¹ 1 1 (Polynomial.X + 1) := by
  refine ⟨one_ne_zero, Polynomial.X_add_C_ne_zero 1, ?_, Polynomial.isShiftCoprime_one_left _⟩
  rw [inv_eq_one_div]
  simp

/-- Witness for `(X + 1) / X`: `(X + 1, 1, 1)` is a Gosper decomposition of `(X + 1) / X` over any
field `K`. -/
theorem isGosperDecomposition_X_add_one_div_X :
    IsGosperDecomposition ((X + 1) / X : K⟮X⟯) (Polynomial.X + 1) 1 1 := by
  refine ⟨Polynomial.X_add_C_ne_zero 1, one_ne_zero, ?_, Polynomial.isShiftCoprime_one_left 1⟩
  simp [Polynomial.add_comp]

/-- Negative witness for `(X + 1) / X`: `(1, X + 1, X)` is not a Gosper decomposition of
`(X + 1) / X` over any field `K` because `X + 1` and `X` are not shift-coprime. -/
theorem not_isGosperDecomposition_X_add_one_div_X_one :
    ¬ IsGosperDecomposition ((X + 1) / X : K⟮X⟯) 1 (Polynomial.X + 1) Polynomial.X := by
  intro h
  exact Polynomial.not_isShiftCoprime_X_add_one_X h.isShiftCoprime

/-- Shift-`2` telescoping witness for `(X + 2) / X`: `((X + 1) * (X + 2), 1, 1)` is a Gosper
decomposition of `(X + 2) / X` over any field `K`. -/
theorem isGosperDecomposition_X_add_two_div_X :
    IsGosperDecomposition ((X + 2) / X : K⟮X⟯)
      ((Polynomial.X + 1) * (Polynomial.X + 2)) 1 1 := by
  have hp1 : (Polynomial.X + 1 : K[X]) ≠ 0 := Polynomial.X_add_C_ne_zero 1
  have hp2 : (Polynomial.X + 2 : K[X]) ≠ 0 := by
    intro h0
    have hc := congrArg (fun f : K[X] ↦ f.coeff 1) h0
    simp at hc
  refine ⟨mul_ne_zero hp1 hp2, one_ne_zero, ?_, Polynomial.isShiftCoprime_one_left 1⟩
  have hcomp : ((Polynomial.X + 1 : K[X]) * (Polynomial.X + 2)).comp (Polynomial.X - 1) =
      Polynomial.X * (Polynomial.X + 1) := by
    simp only [Polynomial.mul_comp, Polynomial.add_comp, Polynomial.X_comp, Polynomial.one_comp,
      Polynomial.ofNat_comp]
    ring
  rw [hcomp, mul_one, mul_one, map_mul, map_mul]
  have hX1 : (X + 1 : K⟮X⟯) ≠ 0 := by
    rw [← algebraMap_X, ← map_one (algebraMap K[X] K⟮X⟯), ← map_add]
    exact algebraMap_ne_zero hp1
  simp only [map_add, algebraMap_X, map_one, map_ofNat]
  rw [mul_comm X (X + 1), mul_div_mul_left _ _ hX1]

end FieldWitnesses

section CharZeroWitnesses

variable {K : Type*} [Field K] [CharZero K]

/-- Witness for `(X - 1) / X` over a characteristic-zero field: `(1, X - 1, X)` is a Gosper
decomposition of `(X - 1) / X`. -/
theorem isGosperDecomposition_X_sub_one_div_X :
    IsGosperDecomposition ((X - 1) / X : K⟮X⟯) 1 (Polynomial.X - 1) Polynomial.X := by
  refine ⟨one_ne_zero, Polynomial.X_ne_zero, ?_, Polynomial.isShiftCoprime_X_sub_one_X⟩
  simp

/-- Witness for `X / (X + 2)` over a characteristic-zero field: `(1, X, X + 2)` is a Gosper
decomposition of `X / (X + 2)`. -/
theorem isGosperDecomposition_X_div_X_add_two :
    IsGosperDecomposition (X / (X + 2) : K⟮X⟯) 1 Polynomial.X (Polynomial.X + 2) := by
  have hp2 : (Polynomial.X + 2 : K[X]) ≠ 0 := by
    intro h0
    have hc := congrArg (fun f : K[X] ↦ f.coeff 1) h0
    simp at hc
  refine ⟨one_ne_zero, hp2, ?_, ?_⟩
  · simp [map_ofNat]
  · rw [Polynomial.isShiftCoprime_iff]
    intro j
    have hj : (j : K) + 2 ≠ 0 := by
      have hnat : ((j + 2 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      simpa [Nat.cast_add] using hnat
    refine ⟨-Polynomial.C (((j : K) + 2)⁻¹), Polynomial.C (((j : K) + 2)⁻¹), ?_⟩
    have hlin : -Polynomial.C (((j : K) + 2)⁻¹) * Polynomial.X +
        Polynomial.C (((j : K) + 2)⁻¹) *
          ((Polynomial.X + 2).comp (Polynomial.X + Polynomial.C (j : K))) =
        Polynomial.C (((j : K) + 2)⁻¹ * ((j : K) + 2)) := by
      simp only [Polynomial.add_comp, Polynomial.X_comp, Polynomial.ofNat_comp, map_mul, map_add,
        map_ofNat, Nat.cast_ofNat]
      ring
    rw [hlin, inv_mul_cancel₀ hj, Polynomial.C_1]

end CharZeroWitnesses

end PaperLib.RatFunc
