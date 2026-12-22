/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Complex.FrankRouthHurwitz.HurwitzDeterminant
public import PaperLib.Analysis.Interlacing.Basic
public import PaperLib.Analysis.ODE.HyperbolicLinear
public import PaperLib.Analysis.ODE.Observability
public import PaperLib.Analysis.Polynomial.PolyaFrequency.Basic
public import TauCeti.Algebra.Polynomial.Sturm.CauchyIndex.Basic

import PaperLib.Analysis.Interlacing.Obreschkoff
import PaperLib.Analysis.Interlacing.Wagner
import PaperLib.FieldTheory.IsRealClosed.Polynomial
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsRealClosed.Real
import Mathlib.LinearAlgebra.Matrix.Block
import TauCeti.Algebra.Polynomial.Sturm.CauchyIndex.Sequence

/-!
# General-Degree Routh–Hurwitz Stability Criterion, Hermite–Biehler, and Linear ODE Stability

Develops the general-degree algebraic Hurwitz matrix criterion for real polynomial stability
(`PaperLib.Polynomial.IsHurwitzStable`), its Hermite–Biehler and Cauchy-index characterizations,
Routh reduction and minor recurrences, and the resulting linear ODE asymptotic-stability bridge
(`Matrix.IsHurwitzStable`, `ODE.IsUniformlyAsymptoticallyStable`).

## Main definitions

* `PaperLib.Polynomial.hurwitzMatrix`, `PaperLib.Polynomial.hurwitzMinor`: the `k × k` Hurwitz
  matrix of a polynomial and its leading principal minors (specializing
  `Polynomial.hurwitzMatrixOfDeg` and `Polynomial.hurwitzDet`).
* `PaperLib.Polynomial.hurwitzEvenPart`, `PaperLib.Polynomial.hurwitzOddPart`: Hermite–Biehler
  even- and odd-offset parts.
* `PaperLib.Polynomial.routhStep`: one Routh reduction step.

## Main results

* `PaperLib.Polynomial.IsHurwitzStable.coeff_pos`: Stodola necessary condition.
* `PaperLib.Polynomial.aeval_I_mul_eq_hurwitzParts`,
  `PaperLib.Polynomial.hurwitzEvenPart_routhStep`,
  `PaperLib.Polynomial.hurwitzOddPart_routhStep`,
  `PaperLib.Polynomial.hurwitzMinor_succ_eq_mul_routhStep`: Hermite–Biehler evaluation and Routh
  minor recurrence.
* `PaperLib.Polynomial.IsHurwitzStable.hermiteBiehler`,
  `PaperLib.Polynomial.isHurwitzStable_of_hermiteBiehler`,
  `PaperLib.Polynomial.hermiteBiehler_of_cauchyIndex_eq_natDegree`,
  `PaperLib.Polynomial.isHurwitzStable_iff_cauchyIndex_eq_natDegree`,
  `PaperLib.Polynomial.isHurwitzStable_iff_routhStep`,
  `PaperLib.Polynomial.isHurwitzStable_iff_forall_hurwitzMinor_pos`,
  `PaperLib.Polynomial.isHurwitzStable_iff_hurwitzMinor_pos_range`: Hermite–Biehler, Cauchy-index,
  and general-degree Hurwitz matrix criteria.
* `PaperLib.Matrix.isHurwitzStable_iff_charpoly`,
  `PaperLib.Matrix.isHurwitzStable_iff_forall_hurwitzMinor_pos`,
  `PaperLib.Matrix.exists_exp_decay_of_charpoly_hurwitzMinor_pos`,
  `PaperLib.Matrix.tendsto_atTop_zero_of_charpoly_hurwitzMinor_pos`,
  `PaperLib.ODE.isUniformlyAsymptoticallyStable_of_charpoly_hurwitzMinor_pos`: linear ODE
  asymptotic stability bridge.
* `PaperLib.Polynomial.hurwitzCriterion_leadingCoeff_pos_sharpness`: sharpness of `0 < lc(p)`.

## References

- O. Holtz, *Hermite–Biehler, Routh–Hurwitz, and total positivity*, Linear Algebra Appl. **372**
  (2003), 105–110.
- M. Marden, *Geometry of Polynomials*, Math. Surveys, vol. 3, Amer. Math. Soc., 1949.
- G. Meinsma, *Elementary proof of the Routh–Hurwitz test*, Systems Control Lett. **25** (1995),
  237–242.
- P. C. Parks, *A new proof of the Routh–Hurwitz stability criterion using the second method of
  Liapunov*, Math. Proc. Cambridge Philos. Soc. **58** (1962), 694–702.
- Q. I. Rahman and G. Schmeisser, *Analytic Theory of Polynomials*, Oxford University Press, 2002.
* Jordy Lopez Garcia, Kelly Maluccio, Frank Sottile, Thomas Yahl, *Real solutions to systems of
  polynomial equations in Macaulay2*, arXiv:2208.05576 (2022) (CC BY 4.0).
-/

public section

open _root_.Polynomial Filter Topology
open scoped _root_.Matrix

namespace PaperLib

/-! ### 1. Hurwitz Matrices and Leading Principal Minors -/

namespace Polynomial

section HurwitzMatrix

variable {R : Type*}

/-- The `k × k` **Hurwitz matrix** of a polynomial `p : R[X]` with `k = p.natDegree`, whose
`(i, j)`-entry is `p.coeff (k - 1 + i - 2 * j)` when `k - 1 + i ≥ 2 * j` and `0` otherwise.
For `p = c_k X^k + ⋯ + c_0`, row `0` begins `[c_{k-1}, c_{k-3}, …]` and row `1` begins
`[c_k, c_{k-2}, …]`. Defined as `_root_.Polynomial.hurwitzMatrixOfDeg p p.natDegree p.natDegree`.
-/
@[expose] def hurwitzMatrix [Semiring R] (p : R[X]) :
    Matrix (Fin p.natDegree) (Fin p.natDegree) R :=
  _root_.Polynomial.hurwitzMatrixOfDeg p p.natDegree p.natDegree

/-- Definitional unfolding of `PaperLib.Polynomial.hurwitzMatrix`. -/
theorem hurwitzMatrix_def [Semiring R] (p : R[X]) :
    hurwitzMatrix p = _root_.Matrix.of fun (i j : Fin p.natDegree) ↦
      let idx : ℤ := (p.natDegree : ℤ) - 1 + (i : ℤ) - 2 * (j : ℤ)
      if 0 ≤ idx then p.coeff idx.toNat else 0 := by
  ext i j
  have hidx : (p.natDegree : ℤ) - 1 + (i : ℤ) - 2 * (j : ℤ) =
      (p.natDegree : ℤ) + (i : ℤ) - 2 * (j : ℤ) - 1 := by ring
  dsimp only [hurwitzMatrix]
  rw [_root_.Matrix.of_apply, hidx]
  exact _root_.Polynomial.hurwitzMatrixOfDeg_apply_int p p.natDegree i j

/-- Entrywise evaluation of `PaperLib.Polynomial.hurwitzMatrix`. -/
@[simp, grind =]
theorem hurwitzMatrix_apply [Semiring R] (p : R[X]) (i j : Fin p.natDegree) :
    hurwitzMatrix p i j =
      if 0 ≤ (p.natDegree : ℤ) - 1 + (i : ℤ) - 2 * (j : ℤ) then
        p.coeff ((p.natDegree : ℤ) - 1 + (i : ℤ) - 2 * (j : ℤ)).toNat
      else 0 := by
  rw [hurwitzMatrix_def, _root_.Matrix.of_apply]

/-- Scaling a polynomial over a semiring without zero divisors by a nonzero constant scales its
Hurwitz matrix (up to the canonical degree reindexing). -/
theorem hurwitzMatrix_C_mul [Semiring R] [NoZeroDivisors R] {c : R} (hc : c ≠ 0) (p : R[X]) :
    _root_.Matrix.reindex (finCongr (_root_.Polynomial.natDegree_C_mul hc))
        (finCongr (_root_.Polynomial.natDegree_C_mul hc))
      (hurwitzMatrix (C c * p)) = c • hurwitzMatrix p := by
  ext i j
  simp only [_root_.Matrix.reindex_apply, _root_.Matrix.submatrix_apply, finCongr_symm,
    finCongr_apply, Fin.val_cast, hurwitzMatrix, _root_.Polynomial.natDegree_C_mul hc,
    _root_.Polynomial.hurwitzMatrixOfDeg_apply, _root_.Matrix.smul_apply, smul_eq_mul,
    _root_.Polynomial.coeff_C_mul]
  split_ifs <;> simp

/-- The `m`-th leading principal minor `Δ_m(p)` of the Hurwitz matrix `hurwitzMatrix p`, defined
as `_root_.Polynomial.hurwitzDet p p.natDegree m` (the determinant of the top-left `m × m`
submatrix for `m ≤ p.natDegree` and `0` for `m > p.natDegree`). -/
@[expose] def hurwitzMinor [CommRing R] (p : R[X]) (m : ℕ) : R :=
  _root_.Polynomial.hurwitzDet p p.natDegree m

/-- Definitional unfolding of `PaperLib.Polynomial.hurwitzMinor`. -/
theorem hurwitzMinor_def [CommRing R] (p : R[X]) (m : ℕ) :
    hurwitzMinor p m =
      if hm : m ≤ p.natDegree then
        ((hurwitzMatrix p).submatrix (Fin.castLE hm) (Fin.castLE hm)).det
      else 0 := by
  by_cases hm : m ≤ p.natDegree
  · rw [dite_eq_left hm, hurwitzMinor, hurwitzMatrix,
      _root_.Polynomial.hurwitzMatrixOfDeg_submatrix_castLE p p.natDegree hm,
      _root_.Polynomial.hurwitzDet_def]
  · rw [dite_eq_right hm, hurwitzMinor, _root_.Polynomial.hurwitzDet_of_lt p (not_le.mp hm)]

/-- The `0`-th Hurwitz minor is always `1`. -/
@[simp]
theorem hurwitzMinor_zero [CommRing R] (p : R[X]) : hurwitzMinor p 0 = 1 :=
  _root_.Polynomial.hurwitzDet_zero p p.natDegree

/-- Any Hurwitz minor of order exceeding `p.natDegree` vanishes. -/
theorem hurwitzMinor_of_gt [CommRing R] {p : R[X]} {m : ℕ} (hm : p.natDegree < m) :
    hurwitzMinor p m = 0 :=
  _root_.Polynomial.hurwitzDet_of_lt p hm

/-- For a polynomial of degree at least `1`, the first Hurwitz minor equals `p.coeff (k - 1)`. -/
theorem hurwitzMinor_one [CommRing R] {p : R[X]} (hdeg : 1 ≤ p.natDegree) :
    hurwitzMinor p 1 = p.coeff (p.natDegree - 1) :=
  _root_.Polynomial.hurwitzDet_one p hdeg

/-- The top Hurwitz minor of order `p.natDegree` equals the full Hurwitz determinant. -/
theorem hurwitzMinor_natDegree [CommRing R] (p : R[X]) :
    hurwitzMinor p p.natDegree = (hurwitzMatrix p).det := rfl

/-- Scaling a polynomial over a commutative ring without zero divisors by a nonzero constant `c`
scales its `m`-th Hurwitz minor by `c ^ m`. -/
theorem hurwitzMinor_C_mul [CommRing R] [NoZeroDivisors R] {c : R} (hc : c ≠ 0) (p : R[X])
    (m : ℕ) : hurwitzMinor (C c * p) m = c ^ m * hurwitzMinor p m := by
  rw [hurwitzMinor, hurwitzMinor, _root_.Polynomial.natDegree_C_mul hc,
    _root_.Polynomial.hurwitzDet_C_mul]

end HurwitzMatrix

/-! ### 2. Stodola Necessary Condition -/

section Stodola

private lemma aeval_complex_conj_eq (p : ℝ[X]) (z : ℂ) :
    aeval (starRingEnd ℂ z) p = starRingEnd ℂ (aeval z p) := by
  induction p using _root_.Polynomial.induction_on' with
  | add _ _ hp hq => simp [map_add, hp, hq]
  | monomial _ _ => simp

private lemma aeval_complex_ofReal_eq (p : ℝ[X]) (r : ℝ) :
    aeval (r : ℂ) p = ((p.eval r : ℝ) : ℂ) := by
  induction p using _root_.Polynomial.induction_on' with
  | add _ _ hp hq => simp [hp, hq]
  | monomial _ _ => simp

private lemma coeff_pos_mul {a b : ℝ[X]}
    (ha : ∀ j ≤ a.natDegree, 0 < a.coeff j) (hb : ∀ j ≤ b.natDegree, 0 < b.coeff j) :
    ∀ j ≤ (a * b).natDegree, 0 < (a * b).coeff j := by
  have ha0 : a ≠ 0 := fun h ↦ by have := ha 0 (Nat.zero_le _); simp [h] at this
  have hb0 : b ≠ 0 := fun h ↦ by have := hb 0 (Nat.zero_le _); simp [h] at this
  have hnn : ∀ {f : ℝ[X]}, (∀ j ≤ f.natDegree, 0 < f.coeff j) → ∀ k, 0 ≤ f.coeff k :=
    fun {f} hf k ↦ if hk : k ≤ f.natDegree then (hf k hk).le
      else by rw [coeff_eq_zero_of_natDegree_lt (not_le.mp hk)]
  intro j hj
  rw [natDegree_mul ha0 hb0] at hj
  rw [coeff_mul]
  refine Finset.sum_pos' (fun x _ ↦ mul_nonneg (hnn ha x.1) (hnn hb x.2))
    ⟨(min j a.natDegree, j - min j a.natDegree), Finset.mem_antidiagonal.mpr (by omega),
      mul_pos (ha _ (min_le_right _ _)) (hb _ (by omega))⟩

private lemma coeff_pos_quadratic_of_hurwitz {q : ℝ[X]} (hqm : q.Monic) (hqi : Irreducible q)
    (hqdeg : q.natDegree = 2) (hroots : ∀ z : ℂ, aeval z q = 0 → z.re < 0) :
    ∀ j ≤ q.natDegree, 0 < q.coeff j := by
  have hmap_deg : (q.map (algebraMap ℝ ℂ)).degree ≠ 0 := by
    rw [degree_map_eq_of_injective Complex.ofReal_injective, degree_eq_natDegree hqm.ne_zero, hqdeg]
    decide
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root (q.map (algebraMap ℝ ℂ)) hmap_deg
  have haez : aeval z q = 0 := by rwa [aeval_def, eval₂_eq_eval_map]
  have hzre : z.re < 0 := hroots z haez
  have hzim : z.im ≠ 0 := fun him0 ↦ by
    have hzr : (z.re : ℂ) = z := Complex.ext rfl (by simp [him0])
    have hev : q.eval z.re = 0 := Complex.ofReal_eq_zero.mp <| by
      rw [← aeval_complex_ofReal_eq, hzr, haez]
    exact hqi.not_isRoot_of_natDegree_ne_one (by omega) hev
  have hconj_root : (q.map (algebraMap ℝ ℂ)).IsRoot (starRingEnd ℂ z) := by
    rw [IsRoot.def, ← eval₂_eq_eval_map, ← aeval_def, aeval_complex_conj_eq, haez, map_zero]
  have hne : z ≠ starRingEnd ℂ z := fun h ↦ by
    have := congrArg Complex.im h; simp at this; exact hzim (by linarith)
  have hdvd : (X - C (starRingEnd ℂ z)) * (X - C z) ∣ q.map (algebraMap ℝ ℂ) :=
    (isCoprime_X_sub_C_of_isUnit_sub <| isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hne.symm)).mul_dvd
      (dvd_iff_isRoot.mpr hconj_root) (dvd_iff_isRoot.mpr hz)
  have hqmap_eq : q.map (algebraMap ℝ ℂ) = (X - C (starRingEnd ℂ z)) * (X - C z) := by
    rcases hdvd with ⟨u, hu⟩
    have hpm : ((X - C (starRingEnd ℂ z)) * (X - C z)).Monic :=
      (monic_X_sub_C _).mul (monic_X_sub_C _)
    have hu0 : u ≠ 0 := fun h0 ↦ (hqm.map _).ne_zero (by rw [hu, h0, mul_zero])
    have hudeg : u.natDegree = 0 := by
      have h1 := congrArg natDegree hu
      rw [natDegree_map_eq_of_injective Complex.ofReal_injective, hqdeg,
        natDegree_mul hpm.ne_zero hu0, natDegree_mul (X_sub_C_ne_zero _) (X_sub_C_ne_zero _),
        natDegree_X_sub_C, natDegree_X_sub_C] at h1
      omega
    have hulc : u.leadingCoeff = 1 := by
      have h1 := congrArg leadingCoeff hu
      rw [(hqm.map _).leadingCoeff, leadingCoeff_mul, hpm.leadingCoeff, one_mul] at h1
      exact h1.symm
    have hu1 : u = 1 := by
      rw [eq_C_of_natDegree_eq_zero hudeg]
      simpa [leadingCoeff, hudeg] using congrArg C hulc
    rw [hu, hu1, mul_one]
  have hquad_map :
      (X ^ 2 - C (2 * z.re) * X + C (z.re ^ 2 + z.im ^ 2) : ℝ[X]).map (algebraMap ℝ ℂ) =
        (X - C (starRingEnd ℂ z)) * (X - C z) := by
    have hadd : ((2 * z.re : ℝ) : ℂ) = z + starRingEnd ℂ z :=
      Complex.ext (by simp; ring) (by simp)
    have hmul : ((z.re ^ 2 + z.im ^ 2 : ℝ) : ℂ) = z * starRingEnd ℂ z :=
      Complex.ext (by simp [sq]) (by rw [Complex.ofReal_im]; simp; ring)
    rw [_root_.Polynomial.map_add, _root_.Polynomial.map_sub, _root_.Polynomial.map_mul,
      _root_.Polynomial.map_pow, map_X, map_C, map_C, Complex.coe_algebraMap, hadd, hmul,
      C_add, C_mul]
    ring
  have hq_eq : q = X ^ 2 - C (2 * z.re) * X + C (z.re ^ 2 + z.im ^ 2) :=
    _root_.Polynomial.map_injective (algebraMap ℝ ℂ) Complex.ofReal_injective
      (hqmap_eq.trans hquad_map.symm)
  intro j hj
  rw [hqdeg] at hj
  rw [hq_eq]
  have hpos0 : 0 < z.re ^ 2 + z.im ^ 2 := by positivity
  interval_cases j <;>
    simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] <;> norm_num <;>
    linarith

/-- **Stodola's necessary condition for Hurwitz stability**: if `p : ℝ[X]` is Hurwitz stable with
strictly positive leading coefficient, then every coefficient `p.coeff j` for `j ≤ p.natDegree`
is strictly positive. -/
theorem IsHurwitzStable.coeff_pos {p : ℝ[X]} (hlc : 0 < p.leadingCoeff)
    (hp : IsHurwitzStable p) : ∀ j ≤ p.natDegree, 0 < p.coeff j := by
  obtain ⟨Q, hQ, hp_eq⟩ := exists_prod_linear_mul_quadratics_of_isRealClosed hp.ne_zero
  have hlin_pos : ∀ s : Multiset ℝ, (∀ r ∈ s, r < 0) →
      ∀ j ≤ (s.map fun r ↦ X - C r).prod.natDegree, 0 < (s.map fun r ↦ X - C r).prod.coeff j := by
    intro s hs; induction s using Multiset.induction_on with
    | empty =>
      intro j hj
      simp only [Multiset.map_zero, Multiset.prod_zero, natDegree_one, Nat.le_zero] at hj
      subst hj; simp
    | cons r t ih =>
      rw [Multiset.map_cons, Multiset.prod_cons]
      refine coeff_pos_mul (fun j hj ↦ ?_) (ih fun x hx ↦ hs x (Multiset.mem_cons_of_mem hx))
      have hr : r < 0 := hs r (Multiset.mem_cons_self r t)
      rw [natDegree_X_sub_C] at hj; interval_cases j <;> simp [hr]
  have hquad_pos : ∀ T : Multiset ℝ[X],
      (∀ q ∈ T, q.Monic ∧ Irreducible q ∧ q.natDegree = 2 ∧
        ∀ z : ℂ, aeval z q = 0 → z.re < 0) →
      ∀ j ≤ T.prod.natDegree, 0 < T.prod.coeff j := by
    intro T hT; induction T using Multiset.induction_on with
    | empty =>
      intro j hj; simp only [Multiset.prod_zero, natDegree_one, Nat.le_zero] at hj; subst hj; simp
    | cons q T' ih =>
      rw [Multiset.prod_cons]
      have hq := hT q (Multiset.mem_cons_self q T')
      exact coeff_pos_mul (coeff_pos_quadratic_of_hurwitz hq.1 hq.2.1 hq.2.2.1 hq.2.2.2)
        (ih fun q' hq' ↦ hT q' (Multiset.mem_cons_of_mem hq'))
  have hroots_neg : ∀ r ∈ p.roots, r < 0 := fun r hr ↦ by
    have hre := hp.re_neg_of_aeval_eq_zero (z := (r : ℂ)) <| by
      rw [aeval_complex_ofReal_eq, ((mem_roots hp.ne_zero).mp hr).eq_zero, Complex.ofReal_zero]
    simpa using hre
  have hQ_hurwitz : ∀ q ∈ Q, q.Monic ∧ Irreducible q ∧ q.natDegree = 2 ∧
      ∀ z : ℂ, aeval z q = 0 → z.re < 0 := fun q hq ↦ by
    obtain ⟨hqm, hqi, hqdeg⟩ := hQ q hq
    refine ⟨hqm, hqi, hqdeg, fun z hz ↦ hp.re_neg_of_aeval_eq_zero ?_⟩
    rcases (hp_eq ▸ dvd_mul_of_dvd_right (Multiset.dvd_prod hq) _ : q ∣ p) with ⟨u, hu⟩
    rw [hu, map_mul, hz, zero_mul]
  have hC_pos : ∀ j ≤ (C p.leadingCoeff).natDegree, 0 < (C p.leadingCoeff).coeff j := fun j hj ↦ by
    rw [natDegree_C, Nat.le_zero] at hj; subst hj; simpa using hlc
  rw [hp_eq]
  exact coeff_pos_mul (coeff_pos_mul hC_pos (hlin_pos p.roots hroots_neg)) (hquad_pos Q hQ_hurwitz)

end Stodola

/-! ### 3. Hermite–Biehler Decomposition and Routh Reduction -/

section HermiteBiehlerAndRouth

section Parts

variable {R : Type*} [Ring R]

/-- The **Hermite–Biehler even-offset part** of `p : R[X]` of degree `k = p.natDegree`:
`F(t) = ∑_{s = 0}^{⌊k/2⌋} (-1)^s c_{k - 2s} t^{k - 2s}`. -/
@[expose] noncomputable def hurwitzEvenPart (p : R[X]) : R[X] :=
  ∑ s ∈ Finset.range (p.natDegree / 2 + 1),
    C ((-1 : R) ^ s * p.coeff (p.natDegree - 2 * s)) * X ^ (p.natDegree - 2 * s)

/-- Definitional unfolding of `PaperLib.Polynomial.hurwitzEvenPart`. -/
theorem hurwitzEvenPart_def (p : R[X]) :
    hurwitzEvenPart p =
      ∑ s ∈ Finset.range (p.natDegree / 2 + 1),
        C ((-1 : R) ^ s * p.coeff (p.natDegree - 2 * s)) * X ^ (p.natDegree - 2 * s) := rfl

/-- Coefficient formula for `PaperLib.Polynomial.hurwitzEvenPart`. -/
theorem coeff_hurwitzEvenPart (p : R[X]) (j : ℕ) :
    (hurwitzEvenPart p).coeff j =
      if j ≤ p.natDegree ∧ Even (p.natDegree - j) then
        (-1 : R) ^ ((p.natDegree - j) / 2) * p.coeff j
      else 0 := by
  rw [hurwitzEvenPart_def, finsetSum_coeff]
  simp only [coeff_C_mul, coeff_X_pow]
  split_ifs with h
  · rcases h with ⟨hj, ⟨t, ht⟩⟩
    have ht_eq : (p.natDegree - j) / 2 = t := by omega
    rw [ht_eq, Finset.sum_eq_single t]
    · simp [show p.natDegree - 2 * t = j by omega]
    · intro s hs hst; rw [Finset.mem_range] at hs
      simp [show j ≠ p.natDegree - 2 * s by omega]
    · intro hmem; exact absurd (Finset.mem_range.mpr (by omega)) hmem
  · refine Finset.sum_eq_zero fun s hs ↦ ?_
    rw [Finset.mem_range] at hs
    simp [show j ≠ p.natDegree - 2 * s from fun heq ↦ h ⟨by omega, ⟨s, by omega⟩⟩]

/-- The degree of `hurwitzEvenPart p` equals `p.natDegree` whenever `p ≠ 0`. -/
theorem natDegree_hurwitzEvenPart {p : R[X]} (hp : p ≠ 0) :
    (hurwitzEvenPart p).natDegree = p.natDegree := by
  refine le_antisymm (natDegree_le_iff_coeff_eq_zero.mpr fun j hj ↦ ?_)
    (le_natDegree_of_ne_zero ?_)
  · rw [coeff_hurwitzEvenPart, ite_eq_right (by omega)]
  · rw [coeff_hurwitzEvenPart, ite_eq_left ⟨le_rfl, by simp⟩]
    simpa [leadingCoeff_ne_zero] using hp

/-- The leading coefficient of `hurwitzEvenPart p` equals `p.leadingCoeff`. -/
theorem leadingCoeff_hurwitzEvenPart (p : R[X]) :
    (hurwitzEvenPart p).leadingCoeff = p.leadingCoeff := by
  by_cases hp : p = 0
  · subst hp; simp [hurwitzEvenPart_def]
  · rw [leadingCoeff, natDegree_hurwitzEvenPart hp, coeff_hurwitzEvenPart,
      ite_eq_left ⟨le_rfl, by simp⟩, Nat.sub_self, Nat.zero_div, pow_zero, one_mul]
    rfl

/-- The **Hermite–Biehler odd-offset part** of `p : R[X]` of degree `k = p.natDegree`:
`G(t) = ∑_{s = 0}^{⌊(k-1)/2⌋} (-1)^s c_{k - 1 - 2s} t^{k - 1 - 2s}`. -/
@[expose] noncomputable def hurwitzOddPart (p : R[X]) : R[X] :=
  ∑ s ∈ Finset.range ((p.natDegree + 1) / 2),
    C ((-1 : R) ^ s * p.coeff (p.natDegree - 1 - 2 * s)) * X ^ (p.natDegree - 1 - 2 * s)

/-- Definitional unfolding of `PaperLib.Polynomial.hurwitzOddPart`. -/
theorem hurwitzOddPart_def (p : R[X]) :
    hurwitzOddPart p =
      ∑ s ∈ Finset.range ((p.natDegree + 1) / 2),
        C ((-1 : R) ^ s * p.coeff (p.natDegree - 1 - 2 * s)) *
          X ^ (p.natDegree - 1 - 2 * s) := rfl

/-- Coefficient formula for `PaperLib.Polynomial.hurwitzOddPart`. -/
theorem coeff_hurwitzOddPart (p : R[X]) (j : ℕ) :
    (hurwitzOddPart p).coeff j =
      if j < p.natDegree ∧ Odd (p.natDegree - j) then
        (-1 : R) ^ ((p.natDegree - 1 - j) / 2) * p.coeff j
      else 0 := by
  rw [hurwitzOddPart_def, finsetSum_coeff]
  simp only [coeff_C_mul, coeff_X_pow]
  split_ifs with h
  · rcases h with ⟨hj, ⟨t, ht⟩⟩
    have ht_eq : (p.natDegree - 1 - j) / 2 = t := by omega
    rw [ht_eq, Finset.sum_eq_single t]
    · simp [show p.natDegree - 1 - 2 * t = j by omega]
    · intro s hs hst; rw [Finset.mem_range] at hs
      simp [show j ≠ p.natDegree - 1 - 2 * s by omega]
    · intro hmem; exact absurd (Finset.mem_range.mpr (by omega)) hmem
  · refine Finset.sum_eq_zero fun s hs ↦ ?_
    rw [Finset.mem_range] at hs
    simp [show j ≠ p.natDegree - 1 - 2 * s from fun heq ↦ h ⟨by omega, ⟨s, by omega⟩⟩]

/-- The degree of `hurwitzOddPart p` is at most `p.natDegree - 1`. -/
theorem natDegree_hurwitzOddPart_le (p : R[X]) :
    (hurwitzOddPart p).natDegree ≤ p.natDegree - 1 :=
  natDegree_le_iff_coeff_eq_zero.mpr fun j hj ↦ by
    rw [coeff_hurwitzOddPart, ite_eq_right (by omega)]

/-- When `1 ≤ p.natDegree` and `p.coeff (p.natDegree - 1) ≠ 0`, `hurwitzOddPart p` has degree
`p.natDegree - 1`. -/
theorem natDegree_hurwitzOddPart {p : R[X]} (hdeg : 1 ≤ p.natDegree)
    (hc : p.coeff (p.natDegree - 1) ≠ 0) :
    (hurwitzOddPart p).natDegree = p.natDegree - 1 := by
  refine le_antisymm (natDegree_hurwitzOddPart_le p) (le_natDegree_of_ne_zero ?_)
  rw [coeff_hurwitzOddPart, ite_eq_left ⟨by omega, ⟨0, by omega⟩⟩]
  simpa using hc

/-- When `1 ≤ p.natDegree` and `p.coeff (p.natDegree - 1) ≠ 0`, the leading coefficient of
`hurwitzOddPart p` equals `p.coeff (p.natDegree - 1)`. -/
theorem leadingCoeff_hurwitzOddPart {p : R[X]} (hdeg : 1 ≤ p.natDegree)
    (hc : p.coeff (p.natDegree - 1) ≠ 0) :
    (hurwitzOddPart p).leadingCoeff = p.coeff (p.natDegree - 1) := by
  rw [leadingCoeff, natDegree_hurwitzOddPart hdeg hc, coeff_hurwitzOddPart,
    ite_eq_left ⟨by omega, ⟨0, by omega⟩⟩]
  simp

end Parts

section ComplexIdentity

private lemma aeval_unit_imag_mul_eq_hurwitzParts (p : ℝ[X]) {u : ℂ} (hu : u ^ 2 = -1) (t : ℂ) :
    (-u) ^ p.natDegree * aeval (u * t) p =
      aeval t (hurwitzEvenPart p) - u * aeval t (hurwitzOddPart p) := by
  have hu_mul : (-u) * u = 1 := by linear_combination -hu
  have hnu_sq : (-u) ^ 2 = -1 := by linear_combination hu
  have hFdeg : (hurwitzEvenPart p).natDegree < p.natDegree + 1 := by
    by_cases hp : p = 0
    · subst hp; simp [hurwitzEvenPart_def]
    · rw [natDegree_hurwitzEvenPart hp]; omega
  have hGdeg : (hurwitzOddPart p).natDegree < p.natDegree + 1 := by
    have := natDegree_hurwitzOddPart_le p; omega
  rw [aeval_eq_sum_range, Finset.mul_sum, aeval_eq_sum_range' hFdeg, aeval_eq_sum_range' hGdeg,
    Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjle : j ≤ p.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  simp only [Algebra.smul_def, Complex.coe_algebraMap, mul_pow, coeff_hurwitzEvenPart,
    coeff_hurwitzOddPart]
  rcases Nat.even_or_odd (p.natDegree - j) with ⟨s, hs⟩ | ⟨s, hs⟩
  · have hno : ¬ (j < p.natDegree ∧ Odd (p.natDegree - j)) := fun h ↦
      (Nat.not_odd_iff_even.mpr ⟨s, hs⟩) h.2
    rw [ite_eq_left ⟨hjle, ⟨s, hs⟩⟩, ite_eq_right hno]
    have hdiv : (p.natDegree - j) / 2 = s := by omega
    have hpow : (-u) ^ p.natDegree * u ^ j = (-1 : ℂ) ^ s := by
      rw [show p.natDegree = 2 * s + j by omega, pow_add, mul_assoc, ← mul_pow, hu_mul, one_pow,
        mul_one, pow_mul, hnu_sq]
    push_cast
    rw [hdiv, zero_mul, mul_zero, sub_zero]
    linear_combination (p.coeff j : ℂ) * t ^ j * hpow
  · have hjlt : j < p.natDegree := by omega
    have hne : ¬ (j ≤ p.natDegree ∧ Even (p.natDegree - j)) := fun h ↦
      (Nat.not_even_iff_odd.mpr ⟨s, hs⟩) h.2
    rw [ite_eq_right hne, ite_eq_left ⟨hjlt, ⟨s, hs⟩⟩]
    have hdiv : (p.natDegree - 1 - j) / 2 = s := by omega
    have hpow : (-u) ^ p.natDegree * u ^ j = -u * (-1 : ℂ) ^ s := by
      rw [show p.natDegree = 1 + (2 * s + j) by omega, pow_add, pow_one, mul_assoc, pow_add,
        mul_assoc, ← mul_pow, hu_mul, one_pow, mul_one, pow_mul, hnu_sq]
    push_cast
    rw [hdiv, zero_mul, zero_sub]
    linear_combination (p.coeff j : ℂ) * t ^ j * hpow

/-- **Hermite–Biehler complex evaluation identity**: for every `p : ℝ[X]` of degree `k` and every
`t : ℂ`, `(-i)^k * aeval (i * t) p = aeval t (hurwitzEvenPart p) - i * aeval t (hurwitzOddPart p)`.
-/
theorem aeval_I_mul_eq_hurwitzParts (p : ℝ[X]) (t : ℂ) :
    (-Complex.I) ^ p.natDegree * aeval (Complex.I * t) p =
      aeval t (hurwitzEvenPart p) - Complex.I * aeval t (hurwitzOddPart p) :=
  aeval_unit_imag_mul_eq_hurwitzParts p Complex.I_sq t

private lemma aeval_neg_I_mul_eq_hurwitzParts (p : ℝ[X]) (t : ℂ) :
    Complex.I ^ p.natDegree * aeval (-Complex.I * t) p =
      aeval t (hurwitzEvenPart p) + Complex.I * aeval t (hurwitzOddPart p) := by
  simpa [sub_neg_eq_add] using
    aeval_unit_imag_mul_eq_hurwitzParts p (u := -Complex.I) (by simp [Complex.I_sq]) t

end ComplexIdentity

section RouthReduction

variable {R : Type*} [Field R]

/-- One **Routh reduction step** on a polynomial `p : R[X]` of degree `k = p.natDegree`:
`routhStep p = p - (c_k / c_{k-1}) X p_odd`, where `p_odd = ∑ s, c_{k-1-2s} X^{k-1-2s}` is the
unweighted odd-offset part of `p`. -/
@[expose] noncomputable def routhStep (p : R[X]) : R[X] :=
  p - C (p.leadingCoeff / p.coeff (p.natDegree - 1)) * X *
    ∑ s ∈ Finset.range ((p.natDegree + 1) / 2),
      C (p.coeff (p.natDegree - 1 - 2 * s)) * X ^ (p.natDegree - 1 - 2 * s)

/-- Definitional unfolding of `PaperLib.Polynomial.routhStep`. -/
theorem routhStep_def (p : R[X]) :
    routhStep p =
      p - C (p.leadingCoeff / p.coeff (p.natDegree - 1)) * X *
        ∑ s ∈ Finset.range ((p.natDegree + 1) / 2),
          C (p.coeff (p.natDegree - 1 - 2 * s)) * X ^ (p.natDegree - 1 - 2 * s) := rfl

/-- Exact coefficient formula for `PaperLib.Polynomial.routhStep`. -/
theorem coeff_routhStep (p : R[X]) (j : ℕ) :
    (routhStep p).coeff j =
      if 1 ≤ j ∧ j ≤ p.natDegree ∧ Even (p.natDegree - j) then
        p.coeff j - (p.leadingCoeff / p.coeff (p.natDegree - 1)) * p.coeff (j - 1)
      else p.coeff j := by
  rw [routhStep_def, coeff_sub, mul_assoc, coeff_C_mul]
  cases j with
  | zero => simp
  | succ m =>
    rw [coeff_X_mul, finsetSum_coeff]
    simp only [coeff_C_mul, coeff_X_pow]
    have hsum :
        (∑ s ∈ Finset.range ((p.natDegree + 1) / 2),
          p.coeff (p.natDegree - 1 - 2 * s) *
            if m = p.natDegree - 1 - 2 * s then (1 : R) else 0) =
        if m + 1 ≤ p.natDegree ∧ Even (p.natDegree - (m + 1)) then p.coeff m else 0 := by
      split_ifs with h
      · rcases h with ⟨hm, ⟨t, ht⟩⟩
        rw [Finset.sum_eq_single t]
        · simp [show p.natDegree - 1 - 2 * t = m by omega]
        · intro s hs hst; rw [Finset.mem_range] at hs
          simp [show m ≠ p.natDegree - 1 - 2 * s by omega]
        · intro hmem; exact absurd (Finset.mem_range.mpr (by omega)) hmem
      · refine Finset.sum_eq_zero fun s hs ↦ ?_
        rw [Finset.mem_range] at hs
        simp [show m ≠ p.natDegree - 1 - 2 * s from fun heq ↦ h ⟨by omega, ⟨s, by omega⟩⟩]
    rw [hsum, Nat.succ_sub_one]
    by_cases h : m + 1 ≤ p.natDegree ∧ Even (p.natDegree - (m + 1))
    · rw [ite_eq_left h, ite_eq_left ⟨Nat.succ_pos m, h⟩]
    · rw [ite_eq_right h, ite_eq_right (fun h' ↦ h h'.2), mul_zero, sub_zero]

/-- When `2 ≤ p.natDegree` and `p.coeff (p.natDegree - 1) ≠ 0`, `routhStep p` has degree
`p.natDegree - 1`. -/
theorem natDegree_routhStep {p : R[X]} (hdeg : 2 ≤ p.natDegree)
    (hc : p.coeff (p.natDegree - 1) ≠ 0) :
    (routhStep p).natDegree = p.natDegree - 1 := by
  refine le_antisymm (natDegree_le_iff_coeff_eq_zero.mpr fun j hj ↦ ?_)
    (le_natDegree_of_ne_zero ?_)
  · rw [coeff_routhStep]
    by_cases hjk : j = p.natDegree
    · subst hjk
      rw [ite_eq_left ⟨by omega, le_rfl, by simp⟩, leadingCoeff, div_mul_cancel₀ _ hc, sub_self]
    · rw [ite_eq_right (by omega), coeff_eq_zero_of_natDegree_lt (by omega)]
  · rw [coeff_routhStep, ite_eq_right (fun ⟨_, _, he⟩ ↦ by
      rw [show p.natDegree - (p.natDegree - 1) = 1 by omega] at he; exact Nat.not_even_one he)]
    exact hc

/-- When `2 ≤ p.natDegree` and `p.coeff (p.natDegree - 1) ≠ 0`, the leading coefficient of
`routhStep p` equals `p.coeff (p.natDegree - 1)`. -/
theorem leadingCoeff_routhStep {p : R[X]} (hdeg : 2 ≤ p.natDegree)
    (hc : p.coeff (p.natDegree - 1) ≠ 0) :
    (routhStep p).leadingCoeff = p.coeff (p.natDegree - 1) := by
  rw [leadingCoeff, natDegree_routhStep hdeg hc, coeff_routhStep, ite_eq_right (fun ⟨_, _, he⟩ ↦ by
    rw [show p.natDegree - (p.natDegree - 1) = 1 by omega] at he; exact Nat.not_even_one he)]

/-- The Hermite–Biehler even-offset part of `routhStep p` is `hurwitzOddPart p`. -/
theorem hurwitzEvenPart_routhStep {p : R[X]} (hdeg : 2 ≤ p.natDegree)
    (hc : p.coeff (p.natDegree - 1) ≠ 0) :
    hurwitzEvenPart (routhStep p) = hurwitzOddPart p := by
  ext j
  rw [coeff_hurwitzEvenPart, coeff_hurwitzOddPart, natDegree_routhStep hdeg hc]
  have hiff : (j ≤ p.natDegree - 1 ∧ Even (p.natDegree - 1 - j)) ↔
      (j < p.natDegree ∧ Odd (p.natDegree - j)) :=
    ⟨fun ⟨_hj, ⟨t, ht⟩⟩ ↦ ⟨by omega, ⟨t, by omega⟩⟩,
     fun ⟨_hj, ⟨t, ht⟩⟩ ↦ ⟨by omega, ⟨t, by omega⟩⟩⟩
  by_cases h : j < p.natDegree ∧ Odd (p.natDegree - j)
  · rw [ite_eq_left (hiff.mpr h), ite_eq_left h, coeff_routhStep,
      ite_eq_right (fun h' ↦ (Nat.not_even_iff_odd.mpr h.2) h'.2.2)]
  · rw [ite_eq_right (mt hiff.mp h), ite_eq_right h]

/-- The Hermite–Biehler odd-offset part of `routhStep p` equals the negated Euclidean remainder
`-(hurwitzEvenPart p % hurwitzOddPart p)`. -/
theorem hurwitzOddPart_routhStep {p : R[X]} (hdeg : 2 ≤ p.natDegree)
    (hc : p.coeff (p.natDegree - 1) ≠ 0) :
    hurwitzOddPart (routhStep p) = -(hurwitzEvenPart p % hurwitzOddPart p) := by
  have hqd := natDegree_routhStep hdeg hc
  have hGd := natDegree_hurwitzOddPart (by omega) hc
  have hG0 : hurwitzOddPart p ≠ 0 := fun h0 ↦ hc <| by
    have := congrArg (fun f : R[X] ↦ f.coeff (p.natDegree - 1)) h0
    rw [coeff_hurwitzOddPart, ite_eq_left ⟨by omega, ⟨0, by omega⟩⟩] at this
    simpa using this
  have hpow_pred : ∀ t : ℕ, 1 ≤ t → (-1 : R) ^ t = -((-1 : R) ^ (t - 1)) := fun t ht ↦ by
    conv_lhs => rw [show t = (t - 1) + 1 by omega]
    rw [pow_succ]; ring
  have hdiv_eq :
      hurwitzEvenPart p =
        hurwitzOddPart p * (C (p.leadingCoeff / p.coeff (p.natDegree - 1)) * X) +
          (-hurwitzOddPart (routhStep p)) := by
    ext j
    rw [coeff_add, coeff_neg, mul_comm, mul_assoc, coeff_C_mul, coeff_hurwitzEvenPart,
      coeff_hurwitzOddPart, hqd]
    cases j with
    | zero =>
      simp only [coeff_X_mul_zero, mul_zero, zero_add]
      rcases Nat.even_or_odd p.natDegree with ⟨t, ht⟩ | ⟨t, ht⟩
      · rw [ite_eq_left ⟨Nat.zero_le _, ⟨t, by omega⟩⟩,
          ite_eq_left ⟨by omega, ⟨t - 1, by omega⟩⟩, coeff_routhStep, ite_eq_right (by omega),
          show (p.natDegree - 0) / 2 = t by omega,
          show (p.natDegree - 1 - 1 - 0) / 2 = t - 1 by omega, hpow_pred t (by omega)]
        ring
      · rw [ite_eq_right (fun h ↦ (Nat.not_even_iff_odd.mpr ⟨t, by omega⟩) h.2),
          ite_eq_right (fun h ↦ (Nat.not_odd_iff_even.mpr ⟨t, by omega⟩) h.2), neg_zero]
    | succ m =>
      rw [coeff_X_mul, coeff_hurwitzOddPart]
      by_cases hmk : m + 1 = p.natDegree
      · rw [ite_eq_left ⟨by omega, ⟨0, by omega⟩⟩, ite_eq_left ⟨by omega, ⟨0, by omega⟩⟩,
          ite_eq_right (by omega), neg_zero, add_zero,
          show (p.natDegree - (m + 1)) / 2 = 0 by omega,
          show (p.natDegree - 1 - m) / 2 = 0 by omega, pow_zero, one_mul, one_mul, hmk,
          show m = p.natDegree - 1 by omega, div_mul_cancel₀ _ hc, leadingCoeff]
      · by_cases hlt : m + 1 < p.natDegree
        · rcases Nat.even_or_odd (p.natDegree - (m + 1)) with ⟨t, ht⟩ | ⟨t, ht⟩
          · rw [ite_eq_left ⟨by omega, ⟨t, ht⟩⟩, ite_eq_left ⟨by omega, ⟨t, by omega⟩⟩,
              ite_eq_left ⟨by omega, ⟨t - 1, by omega⟩⟩, coeff_routhStep,
              ite_eq_left ⟨by omega, by omega, ⟨t, ht⟩⟩, Nat.succ_sub_one,
              show (p.natDegree - (m + 1)) / 2 = t by omega,
              show (p.natDegree - 1 - m) / 2 = t by omega,
              show (p.natDegree - 1 - 1 - (m + 1)) / 2 = t - 1 by omega, hpow_pred t (by omega)]
            ring
          · rw [ite_eq_right (fun h ↦ (Nat.not_even_iff_odd.mpr ⟨t, ht⟩) h.2),
              ite_eq_right (fun h ↦ (Nat.not_odd_iff_even.mpr ⟨t + 1, by omega⟩) h.2),
              ite_eq_right (fun h ↦ (Nat.not_odd_iff_even.mpr ⟨t, by omega⟩) h.2),
              mul_zero, neg_zero, add_zero]
        · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
            mul_zero, neg_zero, add_zero]
  have hdeg_rem : (-hurwitzOddPart (routhStep p)).degree < (hurwitzOddPart p).degree := by
    rw [degree_neg]
    by_cases hrem0 : hurwitzOddPart (routhStep p) = 0
    · rw [hrem0, degree_zero, degree_eq_natDegree hG0]; exact WithBot.bot_lt_coe _
    · have hle := natDegree_hurwitzOddPart_le (routhStep p)
      rw [hqd] at hle
      rw [degree_eq_natDegree hrem0, degree_eq_natDegree hG0, hGd]
      exact Nat.cast_lt.mpr (by omega)
  have hmod : hurwitzEvenPart p % hurwitzOddPart p = -hurwitzOddPart (routhStep p) := by
    rw [hdiv_eq, _root_.Polynomial.add_mod, _root_.Polynomial.mul_mod, EuclideanDomain.mod_self,
      zero_mul, EuclideanDomain.zero_mod, zero_add,
      (_root_.Polynomial.mod_eq_self_iff hG0).mpr hdeg_rem]
  rw [hmod, neg_neg]

/-- **Hurwitz minor recurrence under Routh reduction**: when `2 ≤ p.natDegree` and
`p.coeff (p.natDegree - 1) ≠ 0`, for every `m ≤ p.natDegree - 1`,
`hurwitzMinor p (m + 1) = p.coeff (p.natDegree - 1) * hurwitzMinor (routhStep p) m`. -/
theorem hurwitzMinor_succ_eq_mul_routhStep {p : R[X]} (hdeg : 2 ≤ p.natDegree)
    (hc : p.coeff (p.natDegree - 1) ≠ 0) {m : ℕ} (hm : m ≤ p.natDegree - 1) :
    hurwitzMinor p (m + 1) = p.coeff (p.natDegree - 1) * hurwitzMinor (routhStep p) m := by
  have hqd := natDegree_routhStep hdeg hc
  have hm_succ : m + 1 ≤ p.natDegree := by omega
  have hm_q : m ≤ (routhStep p).natDegree := by omega
  rw [hurwitzMinor_def, dite_eq_left hm_succ, hurwitzMinor_def, dite_eq_left hm_q]
  set α : R := p.leadingCoeff / p.coeff (p.natDegree - 1)
  set M : Matrix (Fin (m + 1)) (Fin (m + 1)) R :=
    (hurwitzMatrix p).submatrix (Fin.castLE hm_succ) (Fin.castLE hm_succ)
  let L : Matrix (Fin (m + 1)) (Fin (m + 1)) R :=
    _root_.Matrix.of fun i j ↦
      if i = j then 1 else if Odd i.val ∧ j.val + 1 = i.val then -α else 0
  have hL_det : L.det = 1 := by
    have htri : Lᵀ.BlockTriangular id := fun i j hij ↦ by
      simp only [_root_.Matrix.transpose_apply, L, _root_.Matrix.of_apply]
      have hlt : j.val < i.val := Fin.lt_def.mp hij
      have hne : j ≠ i := ne_of_lt hij
      simp [hne, show ¬ (Odd j.val ∧ i.val + 1 = j.val) by omega]
    rw [← _root_.Matrix.det_transpose, _root_.Matrix.det_of_isUpperTriangular htri]; simp [L]
  have hLM : ∀ (i j : Fin (m + 1)), (L * M) i j =
      if _h : Odd i.val then M i j - α * M ⟨i.val - 1, by omega⟩ j else M i j := fun i j ↦ by
    rw [_root_.Matrix.mul_apply]
    by_cases hodd : Odd i.val
    · have hipos : 1 ≤ i.val := by rcases hodd with ⟨t, ht⟩; omega
      let i' : Fin (m + 1) := ⟨i.val - 1, by omega⟩
      have hi'_ne : i' ≠ i := fun h ↦ by have := congrArg Fin.val h; dsimp [i'] at this; omega
      rw [Finset.sum_eq_add i i' hi'_ne.symm (fun k _ ⟨hki, hki'⟩ ↦ by
          simp [L, Ne.symm hki, show ¬ (Odd i.val ∧ k.val + 1 = i.val) from
            fun h ↦ hki' (Fin.ext (by dsimp [i']; omega))])
        (fun h ↦ (h (Finset.mem_univ _)).elim) (fun h ↦ (h (Finset.mem_univ _)).elim)]
      simp [L, hi'_ne.symm, hodd, i', Nat.sub_add_cancel hipos, sub_eq_add_neg]
    · rw [Finset.sum_eq_single i (fun k _ hki ↦ by simp [L, Ne.symm hki, hodd])
        (fun h ↦ (h (Finset.mem_univ _)).elim)]
      simp [L, hodd]
  have hcol0 : ∀ i : Fin (m + 1), (L * M) i 0 = if i = 0 then p.coeff (p.natDegree - 1) else 0 := by
    intro i; rw [hLM i 0]
    by_cases hi0 : i = 0
    · subst hi0
      simp only [Fin.val_zero, Nat.not_odd_zero, ↓reduceDIte, ↓reduceIte, M,
        _root_.Matrix.submatrix_apply, Fin.val_castLE, hurwitzMatrix_apply, Nat.cast_zero,
        add_zero, mul_zero, sub_zero]
      rw [ite_eq_left (by omega)]; congr 1; omega
    · rw [ite_eq_right hi0]
      have hipos : 1 ≤ i.val := Nat.pos_of_ne_zero fun h ↦ hi0 (Fin.ext h)
      by_cases hi1 : i.val = 1
      · have hodd1 : Odd i.val := ⟨0, by omega⟩
        rw [dite_eq_left hodd1]
        simp only [M, _root_.Matrix.submatrix_apply, Fin.val_castLE, Fin.val_zero,
          hurwitzMatrix_apply, hi1, Nat.cast_zero, mul_zero, sub_zero, Nat.sub_self, Nat.cast_one,
          add_zero]
        rw [ite_eq_left (by omega), ite_eq_left (by omega),
          show ((p.natDegree : ℤ) - 1 + 1).toNat = p.natDegree by omega,
          show ((p.natDegree : ℤ) - 1).toNat = p.natDegree - 1 by omega]
        rw [show p.coeff p.natDegree = p.leadingCoeff from rfl,
          show α * p.coeff (p.natDegree - 1) = p.leadingCoeff from div_mul_cancel₀ _ hc, sub_self]
      · have hzero_ge : ∀ r : ℕ, 2 ≤ r → ∀ (hr : r < m + 1), M ⟨r, hr⟩ 0 = 0 := fun r hr2 hr ↦ by
          simp only [M, _root_.Matrix.submatrix_apply, Fin.val_castLE, Fin.val_zero,
            hurwitzMatrix_apply, Nat.cast_zero, mul_zero, sub_zero]
          rw [ite_eq_left (by omega)]
          exact coeff_eq_zero_of_natDegree_lt (by omega)
        split_ifs with hodd
        · have hi3 : 3 ≤ i.val := by rcases hodd with ⟨t, ht⟩; omega
          rw [hzero_ge i.val (by omega) i.isLt, hzero_ge (i.val - 1) (by omega) (by omega),
            mul_zero, sub_zero]
        · exact hzero_ge i.val (by omega) i.isLt
  have hsub : (L * M).submatrix Fin.succ Fin.succ =
      (hurwitzMatrix (routhStep p)).submatrix (Fin.castLE hm_q) (Fin.castLE hm_q) := by
    ext i j
    simp only [_root_.Matrix.submatrix_apply, hLM, Fin.val_succ, hurwitzMatrix_apply,
      Fin.val_castLE, hqd]
    have hidx_eq : ((p.natDegree - 1 : ℕ) : ℤ) - 1 + (i.val : ℤ) - 2 * (j.val : ℤ) =
        (p.natDegree : ℤ) - 1 + ((i.val + 1 : ℕ) : ℤ) - 2 * ((j.val + 1 : ℕ) : ℤ) := by omega
    by_cases hodd : Odd (i.val + 1)
    · rw [dite_eq_left hodd]
      simp only [M, _root_.Matrix.submatrix_apply, Fin.val_castLE, Fin.val_succ,
        hurwitzMatrix_apply, Nat.add_sub_cancel]
      rw [← hidx_eq]
      set idx : ℤ := ((p.natDegree - 1 : ℕ) : ℤ) - 1 + (i.val : ℤ) - 2 * (j.val : ℤ)
      rw [show (p.natDegree : ℤ) - 1 + (i.val : ℤ) - 2 * ((j.val + 1 : ℕ) : ℤ) = idx - 1 by
        dsimp [idx]; omega]
      by_cases hnn : 0 ≤ idx
      · rw [ite_eq_left hnn, ite_eq_left hnn, coeff_routhStep]
        rcases hodd with ⟨t, ht⟩
        by_cases hidx0 : idx = 0
        · rw [hidx0, ite_eq_right (by omega), Int.toNat_zero, ite_eq_right (by omega),
            mul_zero, sub_zero]
        · rw [ite_eq_left (by omega), show (idx - 1).toNat = idx.toNat - 1 by omega]
          have htoNat : (idx.toNat : ℤ) = idx := Int.toNat_of_nonneg hnn
          by_cases hle : idx.toNat ≤ p.natDegree
          · rw [ite_eq_left ⟨by omega, hle, ⟨j.val + 1 - t, by omega⟩⟩]
          · rw [ite_eq_right (by omega), coeff_eq_zero_of_natDegree_lt (by omega),
              coeff_eq_zero_of_natDegree_lt (by omega), mul_zero, sub_zero]
      · rw [ite_eq_right hnn, ite_eq_right hnn, ite_eq_right (by omega), mul_zero, sub_zero]
    · rw [dite_eq_right hodd]
      simp only [M, _root_.Matrix.submatrix_apply, Fin.val_castLE, Fin.val_succ,
        hurwitzMatrix_apply]
      rw [← hidx_eq]
      set idx : ℤ := ((p.natDegree - 1 : ℕ) : ℤ) - 1 + (i.val : ℤ) - 2 * (j.val : ℤ)
      by_cases hnn : 0 ≤ idx
      · rw [ite_eq_left hnn, ite_eq_left hnn, coeff_routhStep]
        have hodd_i : Odd i.val := by
          rcases Nat.even_or_odd i.val with ⟨t, ht⟩ | ho
          · exact absurd ⟨t, by omega⟩ hodd
          · exact ho
        rcases hodd_i with ⟨t, ht⟩
        have htoNat : (idx.toNat : ℤ) = idx := Int.toNat_of_nonneg hnn
        rw [ite_eq_right fun h ↦
          (Nat.not_even_iff_odd.mpr (⟨j.val - t, by omega⟩ : Odd (p.natDegree - idx.toNat))) h.2.2]
      · rw [ite_eq_right hnn, ite_eq_right hnn]
  rw [show M.det = (L * M).det by rw [_root_.Matrix.det_mul, hL_det, one_mul],
    ← _root_.Matrix.det_transpose, _root_.Matrix.det_succ_row_zero,
    Finset.sum_eq_single (0 : Fin (m + 1))]
  · simp only [Fin.val_zero, pow_zero, one_mul, _root_.Matrix.transpose_apply, hcol0 0, ↓reduceIte]
    have hsubT : ((L * M)ᵀ.submatrix Fin.succ (0 : Fin (m + 1)).succAbove) =
        ((L * M).submatrix Fin.succ Fin.succ)ᵀ := by
      ext a b; simp only [_root_.Matrix.submatrix_apply, _root_.Matrix.transpose_apply,
        Fin.succAbove_zero]
    rw [hsubT, _root_.Matrix.det_transpose, hsub]
  · intro i _ hi; simp [_root_.Matrix.transpose_apply, hcol0 i, hi]
  · intro h; exact absurd (Finset.mem_univ 0) h

end RouthReduction

end HermiteBiehlerAndRouth

/-! ### 4. Hermite–Biehler and Cauchy-Index Characterizations -/

section HermiteBiehlerTheorem

private lemma multiset_prod_lt_of_forall_lt {s : Multiset ℂ} (hs : s ≠ 0) {f g : ℂ → ℝ}
    (hf : ∀ x ∈ s, 0 ≤ f x) (hfg : ∀ x ∈ s, f x < g x) :
    (s.map f).prod < (s.map g).prod := by
  induction s using Multiset.induction_on with
  | empty => exact absurd rfl hs
  | cons a t ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.map_cons, Multiset.prod_cons]
    have hfa := hf a (Multiset.mem_cons_self a t)
    have hlt_a := hfg a (Multiset.mem_cons_self a t)
    by_cases ht : t = 0
    · subst ht; simpa using hlt_a
    · have hprod_t_lt := ih ht (fun x hx ↦ hf x (Multiset.mem_cons_of_mem hx))
        (fun x hx ↦ hfg x (Multiset.mem_cons_of_mem hx))
      have hprod_t_nn : 0 ≤ (t.map f).prod := Multiset.prod_nonneg fun y hy ↦ by
        obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp hy
        exact hf x (Multiset.mem_cons_of_mem hx)
      exact (mul_le_mul_of_nonneg_left hprod_t_lt.le hfa).trans_lt
        (mul_lt_mul_of_pos_right hlt_a (hprod_t_nn.trans_lt hprod_t_lt))

private lemma normSq_aeval_I_mul_lt {p : ℝ[X]} (hdeg : 1 ≤ p.natDegree)
    (hp : IsHurwitzStable p) {z : ℂ} (hz : 0 < z.im) :
    Complex.normSq (aeval z (hurwitzEvenPart p) - Complex.I * aeval z (hurwitzOddPart p)) <
      Complex.normSq (aeval z (hurwitzEvenPart p) + Complex.I * aeval z (hurwitzOddPart p)) := by
  have h1 : Complex.normSq (aeval z (hurwitzEvenPart p) - Complex.I * aeval z (hurwitzOddPart p)) =
      Complex.normSq (aeval (Complex.I * z) p) := by
    rw [← aeval_I_mul_eq_hurwitzParts, map_mul, map_pow, Complex.normSq_neg, Complex.normSq_I,
      one_pow, one_mul]
  have h2 : Complex.normSq (aeval z (hurwitzEvenPart p) + Complex.I * aeval z (hurwitzOddPart p)) =
      Complex.normSq (aeval (Complex.I * starRingEnd ℂ z) p) := by
    rw [← aeval_neg_I_mul_eq_hurwitzParts, map_mul, map_pow, Complex.normSq_I, one_pow, one_mul,
      ← Complex.normSq_conj, ← aeval_complex_conj_eq]
    congr 2; simp
  rw [h1, h2]
  set pC : ℂ[X] := p.map (algebraMap ℝ ℂ)
  have hpC_splits : pC.Splits := IsAlgClosed.splits pC
  have hpC_eval : ∀ w : ℂ, aeval w p = pC.eval w := fun w ↦ by rw [aeval_def, eval₂_eq_eval_map]
  have hpC_lc : pC.leadingCoeff = (p.leadingCoeff : ℂ) := by
    rw [leadingCoeff_map_of_injective Complex.ofReal_injective]; rfl
  have hlc_pos : 0 < Complex.normSq (p.leadingCoeff : ℂ) :=
    Complex.normSq_pos.mpr (Complex.ofReal_ne_zero.mpr (leadingCoeff_ne_zero.mpr hp.ne_zero))
  have hcard : pC.roots.card = p.natDegree := by
    rw [← hpC_splits.natDegree_eq_card_roots,
      natDegree_map_eq_of_injective Complex.ofReal_injective]
  have hne : pC.roots ≠ 0 := fun h0 ↦ by rw [h0, Multiset.card_zero] at hcard; omega
  rw [hpC_eval, hpC_eval, hpC_splits.eval_eq_prod_roots, hpC_splits.eval_eq_prod_roots, hpC_lc,
    map_mul, map_mul, map_multiset_prod, map_multiset_prod, Multiset.map_map, Multiset.map_map]
  refine mul_lt_mul_of_pos_left (multiset_prod_lt_of_forall_lt hne
    (fun r _ ↦ Complex.normSq_nonneg _) fun r hr ↦ ?_) hlc_pos
  have hr_re : r.re < 0 := hp.re_neg_of_aeval_eq_zero <| by
    rw [hpC_eval]; exact (mem_roots (_root_.Polynomial.map_ne_zero hp.ne_zero)).mp hr
  simp only [Function.comp_apply, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.conj_re, Complex.conj_im,
    zero_mul, one_mul, zero_sub, zero_add]
  nlinarith

private lemma isCoprime_of_splits_of_eval_ne_zero {f g : ℝ[X]} (hf : f.Splits) (hf0 : f ≠ 0)
    (hno : ∀ r ∈ f.roots, g.eval r ≠ 0) : IsCoprime f g := by
  classical
  set d := EuclideanDomain.gcd f g
  have hd0 : d ≠ 0 := fun h0 ↦ hf0 (zero_dvd_iff.mp (h0 ▸ EuclideanDomain.gcd_dvd_left f g))
  have hd_splits : d.Splits := hf.of_dvd hf0 (EuclideanDomain.gcd_dvd_left f g)
  have hdeg0 : d.natDegree = 0 := by
    by_contra hne0
    have hcard : d.roots.card = d.natDegree := hd_splits.natDegree_eq_card_roots.symm
    obtain ⟨r, hr⟩ := Multiset.exists_mem_of_ne_zero (fun h0 : d.roots = 0 ↦
      hne0 (by rw [h0, Multiset.card_zero] at hcard; exact hcard.symm))
    have hrd : d.eval r = 0 := (mem_roots hd0).mp hr
    have hrf : f.eval r = 0 := by
      rcases EuclideanDomain.gcd_dvd_left f g with ⟨u, hu⟩; rw [hu, eval_mul, hrd, zero_mul]
    have hrg : g.eval r = 0 := by
      rcases EuclideanDomain.gcd_dvd_right f g with ⟨v, hv⟩; rw [hv, eval_mul, hrd, zero_mul]
    exact hno r ((mem_roots hf0).mpr hrf) hrg
  have hunit : IsUnit d := by
    rw [eq_C_of_natDegree_eq_zero hdeg0]
    exact isUnit_C.mpr (isUnit_iff_ne_zero.mpr fun h0 ↦ hd0 (by
      rw [eq_C_of_natDegree_eq_zero hdeg0, h0, C_0]))
  rcases isUnit_iff_exists_inv.mp hunit with ⟨w, hw⟩
  exact ⟨EuclideanDomain.gcdA f g * w, EuclideanDomain.gcdB f g * w, by
    calc EuclideanDomain.gcdA f g * w * f + EuclideanDomain.gcdB f g * w * g
        = (f * EuclideanDomain.gcdA f g + g * EuclideanDomain.gcdB f g) * w := by ring
      _ = d * w := by rw [← EuclideanDomain.gcd_eq_gcd_ab]
      _ = 1 := hw⟩

private lemma cauchyJump_eq_one_of_simple_root {F G : ℝ[X]} {r : ℝ} (hF : F.eval r = 0)
    (hFd : F.derivative.eval r ≠ 0) (hG : G.eval r ≠ 0)
    (hpos : 0 < F.derivative.eval r * G.eval r) :
    cauchyJump F G r = 1 := by
  have hF0 : F ≠ 0 := fun h ↦ hFd (by simp [h])
  have hmultF : F.rootMultiplicity r = 1 := by
    have h1 : 0 < F.rootMultiplicity r := (rootMultiplicity_pos hF0).mpr hF
    have h2 : F.derivative.rootMultiplicity r = 0 := rootMultiplicity_eq_zero hFd
    have h3 := derivative_rootMultiplicity_of_root hF
    omega
  rw [cauchyJump_def, hmultF, rootMultiplicity_eq_zero hG]
  simp only [Nat.sub_zero, odd_one, ↓reduceIte]
  rw [derivSignRight_eq_signRight, signRight_mul, signRight_of_eval_eq_zero hF,
    signRight_of_eval_ne_zero hFd, signRight_of_eval_ne_zero hG,
    ← sign_mul, sign_pos hpos, SignType.coe_one]

/-- **Hermite–Biehler Theorem (forward direction)**: if `p : ℝ[X]` is Hurwitz stable with
`0 < p.leadingCoeff` and `1 ≤ p.natDegree`, then `F = hurwitzEvenPart p` and `G = hurwitzOddPart p`
are coprime positive-leading real-rooted polynomials satisfying `G ≪ F` and
`cauchyIndex F G Set.univ = p.natDegree`. -/
theorem IsHurwitzStable.hermiteBiehler {p : ℝ[X]} (hlc : 0 < p.leadingCoeff)
    (hdeg : 1 ≤ p.natDegree) (hp : IsHurwitzStable p) :
    (hurwitzEvenPart p).IsPosLeadRealRooted ∧
      (hurwitzOddPart p).IsPosLeadRealRooted ∧
      IsCoprime (hurwitzEvenPart p) (hurwitzOddPart p) ∧
      (hurwitzOddPart p).BrandenInterlaces (hurwitzEvenPart p) ∧
      cauchyIndex (hurwitzEvenPart p) (hurwitzOddPart p) Set.univ = p.natDegree := by
  classical
  set F := hurwitzEvenPart p
  set G := hurwitzOddPart p
  have hF_lc : 0 < F.leadingCoeff := by rwa [leadingCoeff_hurwitzEvenPart]
  have hc_prev : 0 < p.coeff (p.natDegree - 1) := hp.coeff_pos hlc (p.natDegree - 1) (by omega)
  have hG_lc : 0 < G.leadingCoeff := by rwa [leadingCoeff_hurwitzOddPart hdeg hc_prev.ne']
  have hF_ne_uhp : ∀ z : ℂ, 0 < z.im → aeval z F ≠ 0 := fun z hz h0 ↦ by
    have hlt := normSq_aeval_I_mul_lt hdeg hp hz
    rw [show aeval z (hurwitzEvenPart p) = 0 from h0, zero_sub, zero_add, Complex.normSq_neg] at hlt
    exact lt_irrefl _ hlt
  have hG_ne_uhp : ∀ z : ℂ, 0 < z.im → aeval z G ≠ 0 := fun z hz h0 ↦ by
    have hlt := normSq_aeval_I_mul_lt hdeg hp hz
    rw [show aeval z (hurwitzOddPart p) = 0 from h0, mul_zero, sub_zero, add_zero] at hlt
    exact lt_irrefl _ hlt
  have hF_pos : F.IsPosLeadRealRooted :=
    ⟨splits_of_aeval_complex_ne_zero (leadingCoeff_ne_zero.mp hF_lc.ne') hF_ne_uhp, hF_lc⟩
  have hG_pos : G.IsPosLeadRealRooted :=
    ⟨splits_of_aeval_complex_ne_zero (leadingCoeff_ne_zero.mp hG_lc.ne') hG_ne_uhp, hG_lc⟩
  have hcop : IsCoprime F G :=
    isCoprime_of_splits_of_eval_ne_zero hF_pos.splits hF_pos.ne_zero fun r hr hGr ↦ by
      have hFr : F.eval r = 0 := (mem_roots hF_pos.ne_zero).mp hr
      have hae : aeval (Complex.I * (r : ℂ)) p = 0 := by
        have h := aeval_I_mul_eq_hurwitzParts p (r : ℂ)
        rw [aeval_complex_ofReal_eq, aeval_complex_ofReal_eq, hFr, hGr] at h
        simp only [Complex.ofReal_zero, mul_zero, sub_zero] at h
        exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ (neg_ne_zero.mpr Complex.I_ne_zero))
      have hre := hp.re_neg_of_aeval_eq_zero hae
      simp at hre
  have hint : G.BrandenInterlaces F :=
    brandenInterlaces_of_im_div_nonpos hG_pos hF_pos fun z hz ↦ by
      have hlt := normSq_aeval_I_mul_lt hdeg hp hz
      set u := aeval z F; set v := aeval z G; set q := v / u
      have hu : u ≠ 0 := hF_ne_uhp z hz
      have hv_eq : v = u * q := by dsimp [q]; field_simp [hu]
      change Complex.normSq (u - Complex.I * v) < Complex.normSq (u + Complex.I * v) at hlt
      rw [show u - Complex.I * v = u * (1 - Complex.I * q) by rw [hv_eq]; ring,
        show u + Complex.I * v = u * (1 + Complex.I * q) by rw [hv_eq]; ring,
        map_mul, map_mul] at hlt
      have hq_lt := lt_of_mul_lt_mul_left hlt (Complex.normSq_pos.mpr hu).le
      simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.add_re,
        Complex.add_im, Complex.one_re, Complex.one_im, Complex.mul_re, Complex.mul_im,
        Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub, zero_add] at hq_lt
      linarith
  have hnd : F.roots.Nodup :=
    (hint.hasInterlacingRoots hG_pos.ne_zero hF_pos.ne_zero).nodup_right_of_isCoprime
      hG_pos.ne_zero hF_pos.ne_zero hcop.symm
  have hcauchy : cauchyIndex F G Set.univ = p.natDegree := by
    rw [cauchyIndex_eq_sum, show F.roots.toFinset.filter (· ∈ (Set.univ : Set ℝ)) =
      F.roots.toFinset by ext x; simp]
    have h1 : ∀ r ∈ F.roots.toFinset, cauchyJump F G r = 1 := fun r hr ↦ by
      obtain ⟨j, hj, rfl⟩ :=
        List.getElem_of_mem (mem_sortedRootsDesc.mpr (Multiset.mem_toFinset.mp hr))
      have hF0 : F.eval F.sortedRootsDesc[j] = 0 :=
        (mem_roots hF_pos.ne_zero).mp (Multiset.mem_toFinset.mp hr)
      have hds := eval_derivative_sortedRootsDesc_sign_pos hF_pos hnd hj
      have hGs := eval_sortedRootsDesc_sign_pos_of_brandenInterlaces_of_isCoprime
        hG_pos hF_pos hcop.symm hint hj
      have hsq : (-1 : ℝ) ^ j * (-1 : ℝ) ^ j = 1 := by
        rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
      have hprod_pos : 0 < F.derivative.eval F.sortedRootsDesc[j] *
          G.eval F.sortedRootsDesc[j] := by
        have hmul := mul_pos hds hGs
        have hrel :
            ((-1 : ℝ) ^ j * (-1 : ℝ) ^ j) *
              (F.derivative.eval F.sortedRootsDesc[j] * G.eval F.sortedRootsDesc[j]) =
            ((-1 : ℝ) ^ j * F.derivative.eval F.sortedRootsDesc[j]) *
              ((-1 : ℝ) ^ j * G.eval F.sortedRootsDesc[j]) := by ring
        rw [hsq, one_mul] at hrel; linarith
      exact cauchyJump_eq_one_of_simple_root hF0 (left_ne_zero_of_mul hprod_pos.ne')
        (right_ne_zero_of_mul hprod_pos.ne') hprod_pos
    rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one,
      Multiset.toFinset_card_of_nodup hnd, hF_pos.card_roots_eq_natDegree,
      natDegree_hurwitzEvenPart hp.ne_zero]
  exact ⟨hF_pos, hG_pos, hcop, hint, hcauchy⟩

/-- **Hermite–Biehler Theorem (converse direction)**: if `F = hurwitzEvenPart p` and
`G = hurwitzOddPart p` are coprime positive-leading real-rooted polynomials satisfying `G ≪ F`,
then `p` is Hurwitz stable. -/
theorem isHurwitzStable_of_hermiteBiehler {p : ℝ[X]}
    (hF : (hurwitzEvenPart p).IsPosLeadRealRooted)
    (hG : (hurwitzOddPart p).IsPosLeadRealRooted)
    (hcop : IsCoprime (hurwitzEvenPart p) (hurwitzOddPart p))
    (hint : (hurwitzOddPart p).BrandenInterlaces (hurwitzEvenPart p)) :
    IsHurwitzStable p := by
  have hp0 : p ≠ 0 := fun h0 ↦ hG.ne_zero (by subst h0; simp [hurwitzOddPart_def])
  refine ⟨hp0, fun z hz ↦ ?_⟩
  set w : ℂ := -Complex.I * z
  have hiw : Complex.I * w = z := by
    dsimp [w]; rw [← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul]
  have hFG : aeval w (hurwitzEvenPart p) = Complex.I * aeval w (hurwitzOddPart p) := by
    have h := aeval_I_mul_eq_hurwitzParts p w
    rw [hiw, hz, mul_zero] at h
    exact sub_eq_zero.mp h.symm
  have hwim : w.im = -z.re := by simp [w]
  by_contra hge
  push Not at hge
  rcases eq_or_lt_of_le (show w.im ≤ 0 by linarith) with him0 | him_neg
  · have hwr : (w.re : ℂ) = w := Complex.ext rfl (by simp [him0])
    rw [← hwr, aeval_complex_ofReal_eq, aeval_complex_ofReal_eq] at hFG
    have hre := congrArg Complex.re hFG
    have him := congrArg Complex.im hFG
    simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.mul_im, Complex.I_re,
      Complex.I_im, zero_mul, one_mul, zero_sub, zero_add] at hre him
    rcases hcop with ⟨u, v, huv⟩
    have h1 := congrArg (fun q : ℝ[X] ↦ q.eval w.re) huv
    simp [hre, him.symm] at h1
  · set w' : ℂ := starRingEnd ℂ w
    have hw'_im : 0 < w'.im := by simp [w', him_neg]
    have hFG' : aeval w' (hurwitzEvenPart p) = -Complex.I * aeval w' (hurwitzOddPart p) := by
      dsimp [w']
      rw [aeval_complex_conj_eq, hFG, map_mul, Complex.conj_I, ← aeval_complex_conj_eq]
    have hF_ne : aeval w' (hurwitzEvenPart p) ≠ 0 := by
      rw [hF.splits.eq_prod_roots, map_mul, aeval_C, map_multiset_prod]
      refine mul_ne_zero (Complex.ofReal_ne_zero.mpr hF.leadingCoeff_pos.ne')
        (Multiset.prod_ne_zero fun h0 ↦ ?_)
      obtain ⟨q, hq, hq0⟩ := Multiset.mem_map.mp h0
      obtain ⟨r, _, rfl⟩ := Multiset.mem_map.mp hq
      simp only [map_sub, aeval_X, aeval_C, Complex.coe_algebraMap] at hq0
      have := congrArg Complex.im hq0; simp at this; linarith
    have hdiv : aeval w' (hurwitzOddPart p) / aeval w' (hurwitzEvenPart p) = Complex.I := by
      rw [div_eq_iff hF_ne, hFG', ← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul]
    have him_le := im_div_nonpos_of_brandenInterlaces hG hF hint hw'_im
    rw [hdiv, Complex.I_im] at him_le
    linarith

private lemma cauchyJump_le_one (p q : ℝ[X]) (a : ℝ) : cauchyJump p q a ≤ 1 := by
  rw [cauchyJump_def]
  split_ifs
  · cases (p * q).derivSignRight a <;> decide
  · norm_num

private lemma exists_root_Ioo_of_mul_neg' {f : ℝ[X]} {u v : ℝ} (huv : u < v)
    (hneg : f.eval u * f.eval v < 0) : ∃ r, u < r ∧ r < v ∧ f.eval r = 0 := by
  rcases lt_or_gt_of_ne (left_ne_zero_of_mul hneg.ne) with hu | hu
  · obtain ⟨r, ⟨hr1, hr2⟩, hfr⟩ :=
      intermediate_value_Ioo huv.le f.continuous.continuousOn ⟨hu, by nlinarith⟩
    exact ⟨r, hr1, hr2, hfr⟩
  · obtain ⟨r, ⟨hr1, hr2⟩, hfr⟩ :=
      intermediate_value_Ioo' huv.le f.continuous.continuousOn ⟨by nlinarith, hu⟩
    exact ⟨r, hr1, hr2, hfr⟩

/-- **Maximal Cauchy index implies Hermite–Biehler interlacing**: if `0 < p.leadingCoeff`,
`1 ≤ p.natDegree`, and `cauchyIndex (hurwitzEvenPart p) (hurwitzOddPart p) Set.univ = p.natDegree`,
then `F = hurwitzEvenPart p` and `G = hurwitzOddPart p` are coprime positive-leading real-rooted
polynomials with `F.natDegree = p.natDegree`, `G.natDegree + 1 = p.natDegree`, and `G ≪ F`. -/
theorem hermiteBiehler_of_cauchyIndex_eq_natDegree {p : ℝ[X]} (hlc : 0 < p.leadingCoeff)
    (hdeg : 1 ≤ p.natDegree)
    (hcauchy : cauchyIndex (hurwitzEvenPart p) (hurwitzOddPart p) Set.univ = p.natDegree) :
    (hurwitzEvenPart p).IsPosLeadRealRooted ∧
      (hurwitzOddPart p).IsPosLeadRealRooted ∧
      (hurwitzEvenPart p).natDegree = p.natDegree ∧
      (hurwitzOddPart p).natDegree + 1 = p.natDegree ∧
      IsCoprime (hurwitzEvenPart p) (hurwitzOddPart p) ∧
      (hurwitzOddPart p).BrandenInterlaces (hurwitzEvenPart p) := by
  classical
  set F := hurwitzEvenPart p
  set G := hurwitzOddPart p
  have hp0 : p ≠ 0 := leadingCoeff_ne_zero.mp hlc.ne'
  have hFd : F.natDegree = p.natDegree := natDegree_hurwitzEvenPart hp0
  have hFlc : 0 < F.leadingCoeff := by rwa [leadingCoeff_hurwitzEvenPart]
  have hsum : cauchyIndex F G Set.univ = ∑ r ∈ F.roots.toFinset, cauchyJump F G r := by
    rw [cauchyIndex_eq_sum]; refine Finset.sum_congr (by ext x; simp) fun _ _ ↦ rfl
  have hle_toFinset : cauchyIndex F G Set.univ ≤ (F.roots.toFinset.card : ℤ) := by
    rw [hsum]
    exact (Finset.sum_le_sum fun r _ ↦ cauchyJump_le_one F G r).trans (by simp)
  have hcard1 : F.roots.toFinset.card ≤ F.roots.card := Multiset.toFinset_card_le F.roots
  have hcard2 : F.roots.card ≤ F.natDegree := card_roots' F
  have hF_splits : F.Splits := splits_iff_card_roots.mpr (by omega)
  have hF_pos : F.IsPosLeadRealRooted := ⟨hF_splits, hFlc⟩
  have hF_nd : F.roots.Nodup := Multiset.toFinset_card_eq_card_iff_nodup.mp (by omega)
  have hjump_one : ∀ r ∈ F.roots.toFinset, cauchyJump F G r = 1 := fun r hr ↦ by
    by_contra hne1
    have hle0 : cauchyJump F G r ≤ 0 := by have := cauchyJump_le_one F G r; omega
    have hrest : ∑ x ∈ F.roots.toFinset.erase r, cauchyJump F G x ≤
        ((F.roots.toFinset.erase r).card : ℤ) :=
      (Finset.sum_le_sum fun x _ ↦ cauchyJump_le_one F G x).trans (by simp)
    have hcard_er : (F.roots.toFinset.erase r).card + 1 = F.roots.toFinset.card :=
      Finset.card_erase_add_one hr
    rw [← Finset.add_sum_erase _ _ hr] at hsum; omega
  have hG0 : G ≠ 0 := fun h0 ↦ by
    have : cauchyIndex F G Set.univ = 0 := by simp [h0]
    omega
  have hG_ne_root : ∀ r ∈ F.roots, G.eval r ≠ 0 := fun r hr hGr ↦ by
    have hlt := (cauchyJump_eq_one_iff.mp (hjump_one r (Multiset.mem_toFinset.mpr hr))).1
    have hmultF : F.rootMultiplicity r = 1 := by
      rw [← count_roots]; exact (Multiset.nodup_iff_count_eq_one.mp hF_nd) r hr
    have := (rootMultiplicity_pos hG0).mpr hGr
    omega
  have hcop : IsCoprime F G :=
    isCoprime_of_splits_of_eval_ne_zero hF_splits hF_pos.ne_zero hG_ne_root
  have hsignG : ∀ (j : ℕ) (hj : j < F.sortedRootsDesc.length),
      0 < (-1 : ℝ) ^ j * G.eval F.sortedRootsDesc[j] := fun j hj ↦ by
    set r := F.sortedRootsDesc[j]
    have hrmem : r ∈ F.roots := mem_sortedRootsDesc.mp (List.getElem_mem hj)
    have hFr : F.eval r = 0 := (mem_roots hF_pos.ne_zero).mp hrmem
    have hGr : G.eval r ≠ 0 := hG_ne_root r hrmem
    have hds := eval_derivative_sortedRootsDesc_sign_pos hF_pos hF_nd hj
    have hFd_ne : F.derivative.eval r ≠ 0 := right_ne_zero_of_mul hds.ne'
    have hright : (F * G).derivSignRight r = 1 :=
      (cauchyJump_eq_one_iff.mp (hjump_one r (Multiset.mem_toFinset.mpr hrmem))).2.2
    rw [derivSignRight_eq_signRight, signRight_mul, signRight_of_eval_eq_zero hFr,
      signRight_of_eval_ne_zero hFd_ne, signRight_of_eval_ne_zero hGr,
      ← sign_mul] at hright
    have hprod_pos : 0 < F.derivative.eval r * G.eval r := sign_eq_one_iff.mp hright
    have hsq : (-1 : ℝ) ^ j * (-1 : ℝ) ^ j = 1 := by
      rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
    have hmul :
        ((-1 : ℝ) ^ j * F.derivative.eval r) * ((-1 : ℝ) ^ j * G.eval r) =
          F.derivative.eval r * G.eval r := by
      linear_combination (F.derivative.eval r * G.eval r) * hsq
    nlinarith
  have hFlen : F.sortedRootsDesc.length = p.natDegree := by
    rw [length_sortedRootsDesc_of_splits hF_splits, hFd]
  have hGle : G.natDegree ≤ p.natDegree - 1 := natDegree_hurwitzOddPart_le p
  have hG_deg_and_lc : G.natDegree + 1 = p.natDegree ∧ 0 < G.leadingCoeff := by
    rcases eq_or_lt_of_le hdeg with h1 | h2
    · have hGdeg0 : G.natDegree = 0 := by omega
      have hGb0 := hsignG 0 (by omega)
      simp only [pow_zero, one_mul] at hGb0
      rw [eq_C_of_natDegree_eq_zero hGdeg0, eval_C] at hGb0
      exact ⟨by omega, by simpa [leadingCoeff, hGdeg0] using hGb0⟩
    · have hmid : ∀ (j : ℕ) (hj : j + 1 < F.sortedRootsDesc.length),
          ∃ r, F.sortedRootsDesc[j + 1] < r ∧ r < F.sortedRootsDesc[j] ∧ G.eval r = 0 :=
        fun j hj ↦ exists_root_Ioo_of_mul_neg'
          (sortedRootsDesc_strictAnti_of_nodup hF_nd (by omega) hj (Nat.lt_succ_self j))
          (by
            have hneg : (-1 : ℝ) ^ j * (-1 : ℝ) ^ (j + 1) = -1 := by
              rw [pow_succ, ← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow,
                one_mul]
            nlinarith [mul_pos (hsignG j (by omega)) (hsignG (j + 1) hj)])
      choose a ha_gt ha_lt ha_zero using hmid
      let S : Finset ℝ := Finset.univ.image fun j : Fin (p.natDegree - 1) ↦ a j.val (by omega)
      have ha_strict : StrictAnti fun j : Fin (p.natDegree - 1) ↦ a j.val (by omega) :=
        fun i j hij ↦ by
          have h1 := ha_lt j.val (by omega)
          have h2 := sortedRootsDesc_antitone (f := F) (i := i.val + 1) (j := j.val)
            (by omega) (by omega) (by omega)
          have h3 := ha_gt i.val (by omega)
          linarith
      have hScard : S.card = p.natDegree - 1 := by
        rw [Finset.card_image_of_injective _ ha_strict.injective, Finset.card_univ,
          Fintype.card_fin]
      have hSsub : S ⊆ G.roots.toFinset := fun x hx ↦ by
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
        exact Multiset.mem_toFinset.mpr ((mem_roots hG0).mpr (ha_zero j.val (by omega)))
      have h1 := Multiset.toFinset_card_le G.roots
      have h2 := card_roots' G
      have h3 := Finset.card_le_card hSsub
      have hG_splits : G.Splits := splits_iff_card_roots.mpr (by omega)
      have hS_eq : S = G.roots.toFinset := Finset.eq_of_subset_of_card_le hSsub (by omega)
      have h0lt : 0 < F.sortedRootsDesc.length := by omega
      have hGb0 : (0 : ℝ) < G.eval F.sortedRootsDesc[0] := by simpa using hsignG 0 h0lt
      have hall_lt : ∀ r ∈ G.roots, r < F.sortedRootsDesc[0] := fun r hr ↦ by
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (hS_eq ▸ Multiset.mem_toFinset.mpr hr)
        exact lt_of_lt_of_le (ha_lt j.val (by omega))
          (sortedRootsDesc_antitone h0lt (by omega) (Nat.zero_le _))
      have hprod_pos : (0 : ℝ) < (G.roots.map fun r ↦ F.sortedRootsDesc[0] - r).prod :=
        Multiset.prod_pos fun y hy ↦ by
          obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hy
          linarith [hall_lt r hr]
      rw [hG_splits.eval_eq_prod_roots] at hGb0
      exact ⟨by omega, pos_of_mul_pos_left hGb0 hprod_pos.le⟩
  have hG_and_int := brandenInterlaces_of_eval_sortedRootsDesc_sign hF_pos hF_nd hG_deg_and_lc.2
    (Or.inr (by omega)) hsignG
  exact ⟨hF_pos, hG_and_int.1, hFd, hG_deg_and_lc.1, hcop, hG_and_int.2⟩

/-- **Cauchy-index characterization of Hurwitz stability**: for every `p : ℝ[X]` with
`0 < p.leadingCoeff`, `p` is Hurwitz stable if and only if
`cauchyIndex (hurwitzEvenPart p) (hurwitzOddPart p) Set.univ = p.natDegree`. -/
theorem isHurwitzStable_iff_cauchyIndex_eq_natDegree {p : ℝ[X]} (hlc : 0 < p.leadingCoeff) :
    IsHurwitzStable p ↔
      cauchyIndex (hurwitzEvenPart p) (hurwitzOddPart p) Set.univ = p.natDegree := by
  rcases Nat.eq_zero_or_pos p.natDegree with hdeg0 | hdeg_pos
  · have hp0 : p ≠ 0 := leadingCoeff_ne_zero.mp hlc.ne'
    have hpC : p = C p.leadingCoeff := by
      conv_lhs => rw [eq_C_of_natDegree_eq_zero hdeg0]
      rw [leadingCoeff, hdeg0]
    have hstab : IsHurwitzStable p := ⟨hp0, fun z hz ↦ by
      rw [hpC, aeval_C] at hz; exact absurd (Complex.ofReal_eq_zero.mp hz) hlc.ne'⟩
    have hcauchy : cauchyIndex (hurwitzEvenPart p) (hurwitzOddPart p) Set.univ = 0 := by
      have hG0 : hurwitzOddPart p = 0 := by simp [hurwitzOddPart_def, hdeg0]
      simp [hG0]
    exact ⟨fun _ ↦ by simpa [hdeg0] using hcauchy, fun _ ↦ hstab⟩
  · refine ⟨fun hp ↦ (hp.hermiteBiehler hlc hdeg_pos).2.2.2.2, fun hcauchy ↦ ?_⟩
    obtain ⟨hF, hG, _, _, hcop, hint⟩ :=
      hermiteBiehler_of_cauchyIndex_eq_natDegree hlc hdeg_pos hcauchy
    exact isHurwitzStable_of_hermiteBiehler hF hG hcop hint

/-- **Routh reduction equivalence for Hurwitz stability**: for `p : ℝ[X]` with `0 < p.leadingCoeff`
and `2 ≤ p.natDegree`, `p` is Hurwitz stable if and only if `0 < p.coeff (p.natDegree - 1)` and
`routhStep p` is Hurwitz stable. -/
theorem isHurwitzStable_iff_routhStep {p : ℝ[X]} (hlc : 0 < p.leadingCoeff)
    (hdeg : 2 ≤ p.natDegree) :
    IsHurwitzStable p ↔ 0 < p.coeff (p.natDegree - 1) ∧ IsHurwitzStable (routhStep p) := by
  have hp0 : p ≠ 0 := leadingCoeff_ne_zero.mp hlc.ne'
  have hF0 : hurwitzEvenPart p ≠ 0 := fun h0 ↦ by
    have := leadingCoeff_hurwitzEvenPart p; rw [h0, leadingCoeff_zero] at this; linarith
  have hstep : 0 < p.coeff (p.natDegree - 1) →
      cauchyIndex (hurwitzEvenPart p) (hurwitzOddPart p) Set.univ =
        1 + cauchyIndex (hurwitzEvenPart (routhStep p))
          (hurwitzOddPart (routhStep p)) Set.univ :=
    fun hc ↦ by
      have hFd := natDegree_hurwitzEvenPart hp0
      have hFlc := leadingCoeff_hurwitzEvenPart p
      have hGd := natDegree_hurwitzOddPart (by omega) hc.ne'
      have hGlc := leadingCoeff_hurwitzOddPart (by omega) hc.ne'
      have hG0 : hurwitzOddPart p ≠ 0 := fun h0 ↦ by rw [h0, leadingCoeff_zero] at hGlc; linarith
      have hodd : Odd ((hurwitzEvenPart p).natDegree + (hurwitzOddPart p).natDegree) :=
        ⟨p.natDegree - 1, by omega⟩
      rw [cauchyIndex_univ_eq_add_cauchyIndex_neg_mod hF0 hG0, ite_eq_left hodd, hFlc, hGlc,
        sign_pos hlc, sign_pos hc, SignType.coe_one, one_mul,
        hurwitzEvenPart_routhStep hdeg hc.ne', hurwitzOddPart_routhStep hdeg hc.ne']
  constructor
  · intro hp
    have hc : 0 < p.coeff (p.natDegree - 1) := hp.coeff_pos hlc (p.natDegree - 1) (by omega)
    have hq_lc : 0 < (routhStep p).leadingCoeff := by rwa [leadingCoeff_routhStep hdeg hc.ne']
    refine ⟨hc, (isHurwitzStable_iff_cauchyIndex_eq_natDegree hq_lc).mpr ?_⟩
    have hci := (isHurwitzStable_iff_cauchyIndex_eq_natDegree hlc).mp hp
    rw [hstep hc] at hci; rw [natDegree_routhStep hdeg hc.ne']; omega
  · rintro ⟨hc, hq⟩
    have hq_lc : 0 < (routhStep p).leadingCoeff := by rwa [leadingCoeff_routhStep hdeg hc.ne']
    rw [isHurwitzStable_iff_cauchyIndex_eq_natDegree hlc, hstep hc,
      (isHurwitzStable_iff_cauchyIndex_eq_natDegree hq_lc).mp hq, natDegree_routhStep hdeg hc.ne']
    omega

end HermiteBiehlerTheorem

/-! ### 5. General-Degree Hurwitz Theorem -/

section GeneralHurwitzTheorem

/-- **General-Degree Hurwitz Stability Criterion**: a real polynomial `p : ℝ[X]` with strictly
positive leading coefficient `0 < p.leadingCoeff` is Hurwitz stable if and only if all leading
principal minors `hurwitzMinor p 1, …, hurwitzMinor p p.natDegree` of its Hurwitz matrix are
strictly positive. -/
theorem isHurwitzStable_iff_forall_hurwitzMinor_pos {p : ℝ[X]} (hlc : 0 < p.leadingCoeff) :
    IsHurwitzStable p ↔ ∀ i : Fin p.natDegree, 0 < hurwitzMinor p (i.val + 1) := by
  suffices ∀ n (q : ℝ[X]), q.natDegree = n → 0 < q.leadingCoeff →
      (IsHurwitzStable q ↔ ∀ i : Fin q.natDegree, 0 < hurwitzMinor q (i.val + 1)) from
    this p.natDegree p rfl hlc
  intro n; induction n with
  | zero =>
    intro q hq0 hqlc
    have hqC : q = C q.leadingCoeff := by
      conv_lhs => rw [eq_C_of_natDegree_eq_zero hq0]
      rw [leadingCoeff, hq0]
    have hstab : IsHurwitzStable q := ⟨leadingCoeff_ne_zero.mp hqlc.ne', fun z hz ↦ by
      rw [hqC, aeval_C] at hz; exact absurd (Complex.ofReal_eq_zero.mp hz) hqlc.ne'⟩
    exact ⟨fun _ i ↦ absurd i.isLt (by omega), fun _ ↦ hstab⟩
  | succ k ih =>
    intro q hqdeg hqlc
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · have hq_lin : q = C q.leadingCoeff * X + C (q.coeff 0) := by
        ext j; rw [coeff_add, coeff_C_mul, coeff_X, coeff_C]
        match j with
        | 0 => simp
        | 1 => simp [leadingCoeff, hqdeg]
        | j + 2 => simp [coeff_eq_zero_of_natDegree_lt (by omega : q.natDegree < j + 2)]
      have hminor1 : hurwitzMinor q 1 = q.coeff 0 := by
        simpa [hqdeg] using hurwitzMinor_one (p := q) (by omega)
      refine ⟨fun hq i ↦ ?_, fun hall ↦ ⟨leadingCoeff_ne_zero.mp hqlc.ne', fun z hz ↦ ?_⟩⟩
      · rw [show i.val = 0 by omega, zero_add, hminor1]
        exact hq.coeff_pos hqlc 0 (Nat.zero_le _)
      have hc0 : 0 < q.coeff 0 := by simpa [hminor1] using hall ⟨0, by omega⟩
      rw [hq_lin, map_add, map_mul, aeval_C, aeval_X, aeval_C] at hz
      have hz_eq : z = ((-(q.coeff 0 / q.leadingCoeff) : ℝ) : ℂ) := by
        push_cast; field_simp [Complex.ofReal_ne_zero.mpr hqlc.ne']; linear_combination hz
      rw [hz_eq, Complex.ofReal_re]; exact neg_lt_zero.mpr (div_pos hc0 hqlc)
    · have hdeg2 : 2 ≤ q.natDegree := by omega
      have hminor1 : hurwitzMinor q 1 = q.coeff (q.natDegree - 1) := hurwitzMinor_one (by omega)
      rw [isHurwitzStable_iff_routhStep hqlc hdeg2]
      constructor
      · rintro ⟨hc, hrouth⟩ i
        have hr_deg : (routhStep q).natDegree = k := by rw [natDegree_routhStep hdeg2 hc.ne']; omega
        have hr_lc : 0 < (routhStep q).leadingCoeff := by
          rwa [leadingCoeff_routhStep hdeg2 hc.ne']
        have hr_min := (ih (routhStep q) hr_deg hr_lc).mp hrouth
        rcases Nat.eq_zero_or_pos i.val with hi0 | hipos
        · rw [hi0, zero_add, hminor1]; exact hc
        · rw [hurwitzMinor_succ_eq_mul_routhStep hdeg2 hc.ne' (by omega)]
          simpa [Nat.sub_add_cancel hipos] using mul_pos hc (hr_min ⟨i.val - 1, by omega⟩)
      · intro hall
        have hc : 0 < q.coeff (q.natDegree - 1) := by simpa [hminor1] using hall ⟨0, by omega⟩
        have hr_deg : (routhStep q).natDegree = k := by rw [natDegree_routhStep hdeg2 hc.ne']; omega
        have hr_lc : 0 < (routhStep q).leadingCoeff := by
          rwa [leadingCoeff_routhStep hdeg2 hc.ne']
        refine ⟨hc, (ih (routhStep q) hr_deg hr_lc).mpr fun j ↦ ?_⟩
        have hpos := hall ⟨j.val + 1, by omega⟩
        rw [hurwitzMinor_succ_eq_mul_routhStep hdeg2 hc.ne' (by omega)] at hpos
        exact pos_of_mul_pos_right hpos hc.le

/-- Range-quantified form of the **General-Degree Hurwitz Stability Criterion**: for `p : ℝ[X]`
with `0 < p.leadingCoeff`, `IsHurwitzStable p` holds iff `0 < hurwitzMinor p m` for all
`1 ≤ m ≤ p.natDegree`. -/
theorem isHurwitzStable_iff_hurwitzMinor_pos_range {p : ℝ[X]} (hlc : 0 < p.leadingCoeff) :
    IsHurwitzStable p ↔ ∀ m : ℕ, 1 ≤ m → m ≤ p.natDegree → 0 < hurwitzMinor p m := by
  rw [isHurwitzStable_iff_forall_hurwitzMinor_pos hlc]
  exact ⟨fun h m hm1 hm2 ↦ by simpa [Nat.sub_add_cancel hm1] using h ⟨m - 1, by omega⟩,
    fun h i ↦ h (i.val + 1) (Nat.succ_pos _) i.isLt⟩

end GeneralHurwitzTheorem

end Polynomial

/-! ### 6. Linear ODE Asymptotic Stability Bridge -/

namespace Matrix

section CharpolyHurwitzBridge

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A real square matrix `M` is Hurwitz stable (`Matrix.IsHurwitzStable`) if and only if its
characteristic polynomial `M.charpoly` is Hurwitz stable (`PaperLib.Polynomial.IsHurwitzStable`).
-/
theorem isHurwitzStable_iff_charpoly (M : Matrix ι ι ℝ) :
    M.IsHurwitzStable ↔ Polynomial.IsHurwitzStable M.charpoly := by
  rw [_root_.Matrix.isHurwitzStable_iff, Polynomial.isHurwitzStable_iff]
  exact ⟨fun h ↦ ⟨M.charpoly_monic.ne_zero, h⟩, And.right⟩

/-- **Matrix Hurwitz Minor Criterion**: a real square matrix `M : Matrix ι ι ℝ` is Hurwitz stable
if and only if every leading principal Hurwitz minor
`PaperLib.Polynomial.hurwitzMinor M.charpoly (i.val + 1)` (`i : Fin (Fintype.card ι)`) of its
characteristic polynomial is strictly positive. -/
theorem isHurwitzStable_iff_forall_hurwitzMinor_pos (M : Matrix ι ι ℝ) :
    M.IsHurwitzStable ↔
      ∀ i : Fin (Fintype.card ι), 0 < Polynomial.hurwitzMinor M.charpoly (i.val + 1) := by
  have hlc : 0 < M.charpoly.leadingCoeff := by
    rw [M.charpoly_monic.leadingCoeff]; exact zero_lt_one
  have hdeg : M.charpoly.natDegree = Fintype.card ι := M.charpoly_natDegree_eq_dim
  rw [isHurwitzStable_iff_charpoly, Polynomial.isHurwitzStable_iff_forall_hurwitzMinor_pos hlc]
  exact ⟨fun h i ↦ h ⟨i.val, hdeg.symm ▸ i.isLt⟩, fun h i ↦ h ⟨i.val, hdeg ▸ i.isLt⟩⟩

/-- **Exponential decay from positive Hurwitz minors**: if all Hurwitz minors of `A.charpoly` are
strictly positive, then there exist uniform `K > 0` and `α > 0` such that every global solution
`y` of `y'(t) = A *ᵥ y(t)` satisfies `‖y t‖ ≤ K * Real.exp (-α * t) * ‖y 0‖` for all `t ≥ 0`. -/
theorem exists_exp_decay_of_charpoly_hurwitzMinor_pos {A : Matrix ι ι ℝ}
    (hmin : ∀ i : Fin (Fintype.card ι), 0 < Polynomial.hurwitzMinor A.charpoly (i.val + 1)) :
    ∃ K α : ℝ, 0 < K ∧ 0 < α ∧ ∀ t : ℝ, 0 ≤ t → ∀ y : ℝ → ι → ℝ,
      (∀ s, HasDerivAt y (A *ᵥ y s) s) → ‖y t‖ ≤ K * Real.exp (-α * t) * ‖y 0‖ :=
  ((isHurwitzStable_iff_forall_hurwitzMinor_pos A).mpr hmin).exists_exp_decay

/-- **Asymptotic stability of linear ODEs from positive Hurwitz minors**: if all Hurwitz minors
of `A.charpoly` are strictly positive, then every global solution `y` of `y'(t) = A *ᵥ y(t)`
converges to `0` as `t → +∞`. -/
theorem tendsto_atTop_zero_of_charpoly_hurwitzMinor_pos {A : Matrix ι ι ℝ}
    (hmin : ∀ i : Fin (Fintype.card ι), 0 < Polynomial.hurwitzMinor A.charpoly (i.val + 1))
    {y : ℝ → ι → ℝ} (hy : ∀ t, HasDerivAt y (A *ᵥ y t) t) :
    Tendsto y atTop (𝓝 0) :=
  ((isHurwitzStable_iff_forall_hurwitzMinor_pos A).mpr hmin).tendsto_atTop_zero hy

end CharpolyHurwitzBridge

end Matrix

namespace ODE

/-- **Uniform asymptotic stability from positive Hurwitz minors**: if all Hurwitz minors of
`A.charpoly` are strictly positive, then every global solution `x` of the linear ODE
`x'(t) = (toEuclideanCLM A) (x t) + g t` on `EuclideanSpace ℝ ι` is uniformly asymptotically
stable. -/
theorem isUniformlyAsymptoticallyStable_of_charpoly_hurwitzMinor_pos
    {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ}
    (hmin : ∀ i : Fin (Fintype.card ι), 0 < Polynomial.hurwitzMinor A.charpoly (i.val + 1))
    {g x : ℝ → EuclideanSpace ℝ ι}
    (hx : _root_.ODE.IsLinearSol (_root_.Matrix.toEuclideanCLM (𝕜 := ℝ) A) g x) :
    _root_.ODE.IsUniformlyAsymptoticallyStable (_root_.Matrix.toEuclideanCLM (𝕜 := ℝ) A) g x :=
  _root_.ODE.isUniformlyAsymptoticallyStable_of_isHurwitzStable
    ((_root_.Matrix.isHurwitzStable_toEuclideanCLM_iff A).mpr
      ((Matrix.isHurwitzStable_iff_forall_hurwitzMinor_pos A).mpr hmin)) hx

end ODE

/-! ### 7. Non-Vacuity and Sharpness Witnesses -/

namespace Polynomial

section Witnesses

private lemma quartic_natDegree (a b c d : ℝ) :
    (X ^ 4 + C a * X ^ 3 + C b * X ^ 2 + C c * X + C d : ℝ[X]).natDegree = 4 := by
  compute_degree!

private lemma quartic_leadingCoeff (a b c d : ℝ) :
    (X ^ 4 + C a * X ^ 3 + C b * X ^ 2 + C c * X + C d : ℝ[X]).leadingCoeff = 1 := by
  rw [leadingCoeff, quartic_natDegree]; simp [coeff_X_pow]

private lemma quartic_hurwitzMinors (a b c d : ℝ) :
    let p : ℝ[X] := X ^ 4 + C a * X ^ 3 + C b * X ^ 2 + C c * X + C d
    hurwitzMinor p 1 = a ∧
      hurwitzMinor p 2 = a * b - c ∧
      hurwitzMinor p 3 = a * b * c - a ^ 2 * d - c ^ 2 ∧
      hurwitzMinor p 4 = d * (a * b * c - a ^ 2 * d - c ^ 2) := by
  intro p
  have hd : p.natDegree = 4 := quartic_natDegree a b c d
  have hc0 : p.coeff 0 = d := by simp [p]
  have hc1 : p.coeff 1 = c := by simp [p]
  have hc2 : p.coeff 2 = b := by simp [p]
  have hc3 : p.coeff 3 = a := by simp [p]
  have hc4 : p.coeff 4 = 1 := by simp [p]
  have hc5 : p.coeff 5 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have hc6 : p.coeff 6 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  refine ⟨by rw [hurwitzMinor_one (by omega), hd]; simpa using hc3, ?_, ?_, ?_⟩
  · rw [hurwitzMinor_def, dite_eq_left (by omega), _root_.Matrix.det_fin_two]
    simp only [_root_.Matrix.submatrix_apply, Fin.val_castLE, Fin.val_zero, Fin.val_one,
      hurwitzMatrix_apply, hd]
    norm_num [hc1, hc2, hc3, hc4]
  · rw [hurwitzMinor_def, dite_eq_left (by omega), _root_.Matrix.det_fin_three]
    simp only [_root_.Matrix.submatrix_apply, Fin.val_castLE, Fin.val_zero, Fin.val_one,
      Fin.val_two, hurwitzMatrix_apply, hd]
    norm_num [hc0, hc1, hc2, hc3, hc4, hc5]; ring
  · rw [hurwitzMinor_def, dite_eq_left (by omega), _root_.Matrix.det_succ_row_zero,
      Fin.sum_univ_four]
    simp only [_root_.Matrix.submatrix_apply, Fin.val_castLE, hurwitzMatrix_apply, hd, Fin.val_zero,
      Fin.val_one, Fin.val_two, Fin.isValue, _root_.Matrix.det_fin_three]
    norm_num [Fin.succAbove, hc0, hc1, hc2, hc3, hc4, hc5, hc6]; ring

/- **Positive quartic witness**: `p = X^4 + 9 X^3 + 7 X^2 + 5 X + 3` has Hurwitz minors
`Δ₁ = 9`, `Δ₂ = 58`, `Δ₃ = 47`, `Δ₄ = 141` (all strictly positive), and is therefore Hurwitz
stable by `PaperLib.Polynomial.isHurwitzStable_iff_forall_hurwitzMinor_pos`. -/
example :
    let p : ℝ[X] := X ^ 4 + C 9 * X ^ 3 + C 7 * X ^ 2 + C 5 * X + C 3
    hurwitzMinor p 1 = 9 ∧ hurwitzMinor p 2 = 58 ∧ hurwitzMinor p 3 = 47 ∧
      hurwitzMinor p 4 = 141 ∧ IsHurwitzStable p := by
  intro p
  obtain ⟨h1, h2, h3, h4⟩ := quartic_hurwitzMinors 9 7 5 3
  refine ⟨h1, by linarith, by linarith, by linarith, ?_⟩
  rw [isHurwitzStable_iff_hurwitzMinor_pos_range (by rw [quartic_leadingCoeff]; norm_num)]
  intro m hm1 hm2; rw [quartic_natDegree] at hm2; interval_cases m <;> linarith

/- **Negative quartic witness**: `p = X^4 + 5 X^3 + 7 X^2 + 11 X + 13` has strictly positive
coefficients and positive minors `Δ₁ = 5`, `Δ₂ = 24`, yet `Δ₃ = -61 < 0`, so `p` is not Hurwitz
stable. -/
example :
    let p : ℝ[X] := X ^ 4 + C 5 * X ^ 3 + C 7 * X ^ 2 + C 11 * X + C 13
    (∀ j ≤ p.natDegree, 0 < p.coeff j) ∧
      hurwitzMinor p 1 = 5 ∧ hurwitzMinor p 2 = 24 ∧ hurwitzMinor p 3 = -61 ∧
      ¬ IsHurwitzStable p := by
  intro p
  obtain ⟨h1, h2, h3, _⟩ := quartic_hurwitzMinors 5 7 11 13
  refine ⟨fun j hj ↦ by rw [quartic_natDegree] at hj; interval_cases j <;> norm_num [p],
    h1, by linarith, by linarith, fun hstab ↦ ?_⟩
  have hpos := (isHurwitzStable_iff_hurwitzMinor_pos_range
    (by rw [quartic_leadingCoeff]; norm_num)).mp hstab 3 (by omega)
    (by rw [quartic_natDegree]; omega)
  linarith

/-- **Sharpness of `0 < p.leadingCoeff`** in both directions of
`PaperLib.Polynomial.isHurwitzStable_iff_forall_hurwitzMinor_pos`:
1. `-(X^2 + 2 X + 1)` is Hurwitz stable, yet `hurwitzMinor 1 = -2 < 0`.
2. `-X^2 + X + 1` has `hurwitzMinor 1 = 1 > 0` and `hurwitzMinor 2 = 1 > 0`, yet is not Hurwitz
   stable (having positive real root `(1 + √5) / 2`). -/
theorem hurwitzCriterion_leadingCoeff_pos_sharpness :
    let p₁ : ℝ[X] := -(X ^ 2 + C 2 * X + 1)
    let p₂ : ℝ[X] := -X ^ 2 + X + 1
    (IsHurwitzStable p₁ ∧ hurwitzMinor p₁ 1 = -2) ∧
      ((∀ i : Fin p₂.natDegree, 0 < hurwitzMinor p₂ (i.val + 1)) ∧ ¬ IsHurwitzStable p₂) := by
  intro p₁ p₂
  have hp1_eq : p₁ = C (-1 : ℝ) * ((X + 1) * (X + 1)) := by
    simp only [p₁, map_neg, map_one, map_ofNat]; ring
  have hp1_stab : IsHurwitzStable p₁ := by
    rw [hp1_eq]
    exact isHurwitzStable_C_mul (by norm_num)
      (isHurwitzStable_mul isHurwitzStable_X_add_one isHurwitzStable_X_add_one)
  have hp1_deg : p₁.natDegree = 2 := by dsimp [p₁]; compute_degree!
  have hp1_m1 : hurwitzMinor p₁ 1 = -2 := by
    rw [hurwitzMinor_one (by omega), hp1_deg]; norm_num [p₁, coeff_X, coeff_one]
  have hp2_deg : p₂.natDegree = 2 := by dsimp [p₂]; compute_degree!
  have hp2_m1 : hurwitzMinor p₂ 1 = 1 := by
    rw [hurwitzMinor_one (by omega), hp2_deg]; norm_num [p₂, coeff_X, coeff_one]
  have hp2_m2 : hurwitzMinor p₂ 2 = 1 := by
    rw [hurwitzMinor_def, dite_eq_left (by omega), _root_.Matrix.det_fin_two]
    simp only [_root_.Matrix.submatrix_apply, Fin.val_castLE, Fin.val_zero, Fin.val_one,
      hurwitzMatrix_apply, hp2_deg]
    norm_num [p₂, coeff_X, coeff_one]
  have hp2_not : ¬ IsHurwitzStable p₂ := fun h ↦ by
    set r : ℝ := (1 + Real.sqrt 5) / 2
    have hr_eval : aeval (r : ℂ) p₂ = 0 := by
      rw [aeval_complex_ofReal_eq, Complex.ofReal_eq_zero]
      simp only [p₂, eval_add, eval_neg, eval_pow, eval_X, eval_one, r]
      linear_combination -(1 / 4 : ℝ) * Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
    have hre := h.re_neg_of_aeval_eq_zero hr_eval
    rw [Complex.ofReal_re] at hre
    dsimp only [r] at hre
    linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 5)]
  refine ⟨⟨hp1_stab, hp1_m1⟩, ⟨fun i ↦ ?_, hp2_not⟩⟩
  have hi : i.val < 2 := hp2_deg ▸ i.isLt
  interval_cases i.val <;> simp [hp2_m1, hp2_m2]

end Witnesses

end Polynomial

end PaperLib
