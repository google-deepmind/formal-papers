module

public import PaperLib.Analysis.MacdonaldPolynomialsAt.QPochhammer
public import PaperLib.Analysis.MacdonaldPolynomialsAt.Specialization
public import PaperLib.Analysis.MacdonaldPolynomialsAt.TwoVariable

import TauCeti.RingTheory.MvPolynomial.Symmetric.Complete.Basic
import TauCeti.RingTheory.MvPolynomial.Symmetric.Elementary
import TauCeti.RingTheory.PowerSeries.OpenDisc.Eval
import TauCeti.RingTheory.PowerSeries.Rescale

/-!
# Macdonald One-Row Generating Polynomials, Wronski Recurrence, and Analytic Convergence

This module develops the one-row Macdonald generating polynomials
`RuijsenaarsMacdonald.macdonaldHWeight`
$$g_l(\xi; q, t) = \sum_{\nu_0 + \cdots + \nu_{n-1} = l}
\left(\prod_{i=0}^{n-1} \frac{(t; q)_{\nu_i}}{(q; q)_{\nu_i}}\right) \xi_0^{\nu_0} \cdots
\xi_{n-1}^{\nu_{n-1}},$$
their formal power-series product expansion, their Wronski $q$-difference recurrence with the
elementary symmetric polynomials, the formal functional equation
$E(\xi; u) G(\xi; u) = E(\xi; t u) G(\xi; q u)$ in $K[[u]]$, and complex analytic convergence of
both Cauchy's $q$-binomial series and the one-row generating series on open discs over $\mathbb{C}$.

## Main declarations

* `RuijsenaarsMacdonald.macdonaldHWeight`: the degree-$l$ one-row generating symmetric polynomial
  $g_l(\xi; q, t)$ in `MvPolynomial (Fin n) K`, with `RuijsenaarsMacdonald.macdonaldHWeight_def`,
  `RuijsenaarsMacdonald.macdonaldHWeight_zero`, `RuijsenaarsMacdonald.isSymmetric_macdonaldHWeight`,
  `RuijsenaarsMacdonald.isHomogeneous_macdonaldHWeight`,
  `RuijsenaarsMacdonald.macdonaldHWeight_one_right_of_pos`, and
  `RuijsenaarsMacdonald.macdonaldHWeight_self_eq_hsymm`.
* `RuijsenaarsMacdonald.macdonaldHWeight_powerSeries_eq_prod`,
  `RuijsenaarsMacdonald.macdonaldHWeight_eval_powerSeries_eq_prod`: universal and evaluated product
  expansions
  in power series.
* `RuijsenaarsMacdonald.sum_esymm_mul_macdonaldHWeight_wronski`: Wronski $q$-difference recurrence
  $\sum_{r=0}^l (-1)^r (1 - t^r q^{l - r}) e_r(X) g_{l - r}(X; q, t) = 0$.
* `RuijsenaarsMacdonald.macdonaldHWeight_eval_powerSeries_qdiff`: formal power-series $q$-difference
  equation
  $E(\xi; u) G(\xi; u) = E(\xi; t u) G(\xi; q u)$.
* `RuijsenaarsMacdonald.hasSum_qBinomialSeries_evalAt`: Cauchy's analytic $q$-binomial theorem on
  $\mathbb{C}$.
* `RuijsenaarsMacdonald.hasSum_eval_macdonaldHWeight_mul_pow`,
  `RuijsenaarsMacdonald.summable_eval_macdonaldHWeight_mul_pow`,
  `RuijsenaarsMacdonald.tsum_eval_macdonaldHWeight_mul_pow`: analytic convergence and
  infinite-product formula
  for the one-row generating series on $\mathbb{C}$.
* `RuijsenaarsMacdonald.sum_esymm_mul_macdonaldHWeight_wronski_one_fin_two_rat`: concrete rational
  witness at
  $l = 1$, $n = 2$.

## References

* Masatoshi Noumi, Ayako Sano, *An infinite family of higher-order difference operators that
  commute with Ruijsenaars operators of type A*, arXiv:2012.03135 (2021) (source licensed under
  CC BY 4.0).
-/

@[expose] public section

namespace RuijsenaarsMacdonald
open TauCeti

open MvPolynomial Finset

section HWeightAndWronski

/-- The one-row generating symmetric polynomial
$$g_l(\xi; q, t) = \sum_{\nu_0 + \cdots + \nu_{n-1} = l}
\left(\prod_{i=0}^{n-1} \frac{(t; q)_{\nu_i}}{(q; q)_{\nu_i}}\right) \xi_0^{\nu_0} \cdots
\xi_{n-1}^{\nu_{n-1}}$$
in `MvPolynomial (Fin n) K`. -/
noncomputable def macdonaldHWeight {K : Type*} [Field K] (q t : K) (l n : ℕ) :
    MvPolynomial (Fin n) K :=
  ∑ ν ∈ Finset.piAntidiag Finset.univ l,
    MvPolynomial.C (∏ i : Fin n, qPochhammer t q (ν i) / qPochhammer q q (ν i)) *
      ∏ i : Fin n, MvPolynomial.X i ^ ν i

/-- Explicit monomial-sum formula defining `RuijsenaarsMacdonald.macdonaldHWeight`. -/
theorem macdonaldHWeight_def {K : Type*} [Field K] (q t : K) (l n : ℕ) :
    macdonaldHWeight q t l n =
      ∑ ν ∈ Finset.piAntidiag Finset.univ l,
        MvPolynomial.C (∏ i : Fin n, qPochhammer t q (ν i) / qPochhammer q q (ν i)) *
          ∏ i : Fin n, MvPolynomial.X i ^ ν i :=
  rfl

/-- At degree $l = 0$, `RuijsenaarsMacdonald.macdonaldHWeight q t 0 n` equals `1`. -/
@[simp, grind =]
theorem macdonaldHWeight_zero {K : Type*} [Field K] (q t : K) (n : ℕ) :
    macdonaldHWeight q t 0 n = 1 := by
  simp [macdonaldHWeight_def]

/-- `RuijsenaarsMacdonald.macdonaldHWeight q t l n` is symmetric in the variables $X_0, \dots,
X_{n-1}$. -/
theorem isSymmetric_macdonaldHWeight {K : Type*} [Field K] (q t : K) (l n : ℕ) :
    (macdonaldHWeight q t l n).IsSymmetric := by
  intro τ
  rw [macdonaldHWeight_def, map_sum]
  refine Finset.sum_nbij' (fun ν ↦ ν ∘ τ.symm) (fun ν ↦ ν ∘ τ)
    (fun ν hν ↦ ?_) (fun ν hν ↦ ?_) (fun ν _ ↦ funext fun i ↦ by simp)
    (fun ν _ ↦ funext fun i ↦ by simp) fun ν _ ↦ ?_
  · simp only [mem_piAntidiag, mem_univ, implies_true, and_true, Function.comp_apply] at hν ⊢
    rw [Equiv.sum_comp τ.symm ν, hν]
  · simp only [mem_piAntidiag, mem_univ, implies_true, and_true, Function.comp_apply] at hν ⊢
    rw [Equiv.sum_comp τ ν, hν]
  · rw [map_mul, rename_C]
    congr 1
    · exact congrArg C
        (Equiv.prod_comp τ.symm (fun i ↦ qPochhammer t q (ν i) / qPochhammer q q (ν i))).symm
    · rw [map_prod]
      simp only [map_pow, rename_X]
      exact (Equiv.prod_comp τ.symm
        (fun i ↦ (X (τ i) : MvPolynomial (Fin n) K) ^ ν i)).symm.trans
        (prod_congr rfl fun i _ ↦ by simp)

/-- `RuijsenaarsMacdonald.macdonaldHWeight q t l n` is homogeneous of degree `l`. -/
theorem isHomogeneous_macdonaldHWeight {K : Type*} [Field K] (q t : K) (l n : ℕ) :
    (macdonaldHWeight q t l n).IsHomogeneous l := by
  rw [macdonaldHWeight_def]
  refine IsHomogeneous.sum _ _ _ fun ν hν ↦ ?_
  have hsum : ∑ i : Fin n, ν i = l := (mem_piAntidiag.mp hν).1
  rw [← hsum]
  exact (IsHomogeneous.prod _ _ _ fun i _ ↦ isHomogeneous_X_pow i (ν i)).C_mul _

/-- `RuijsenaarsMacdonald.macdonaldHWeight q t l n` belongs to
`TauCeti.symmetricHomogeneousSubmodule`. -/
theorem macdonaldHWeight_mem_symmetricHomogeneousSubmodule {K : Type*} [Field K]
    (q t : K) (l n : ℕ) :
    macdonaldHWeight q t l n ∈ symmetricHomogeneousSubmodule (Fin n) K l :=
  mem_symmetricHomogeneousSubmodule.mpr
    ⟨isSymmetric_macdonaldHWeight q t l n, isHomogeneous_macdonaldHWeight q t l n⟩

/-- Evaluating `RuijsenaarsMacdonald.macdonaldHWeight q t l n` at a point $\xi : \mathrm{Fin}\,n \to
K$. -/
@[simp, grind =]
theorem eval_macdonaldHWeight {K : Type*} [Field K] (q t : K) (l n : ℕ) (ξ : Fin n → K) :
    MvPolynomial.eval ξ (macdonaldHWeight q t l n) =
      ∑ ν ∈ Finset.piAntidiag Finset.univ l,
        (∏ i : Fin n, qPochhammer t q (ν i) / qPochhammer q q (ν i)) * ∏ i : Fin n, ξ i ^ ν i := by
  simp [macdonaldHWeight_def, map_sum, map_prod]

/-- At $t = 1$, `RuijsenaarsMacdonald.macdonaldHWeight q 1 l n` vanishes for every $l \ge 1$. -/
theorem macdonaldHWeight_one_right_of_pos {K : Type*} [Field K] (q : K) {l : ℕ} (hl : 0 < l)
    (n : ℕ) :
    macdonaldHWeight q 1 l n = 0 := by
  rw [macdonaldHWeight_def]
  refine sum_eq_zero fun ν hν ↦ ?_
  have hsum : ∑ i : Fin n, ν i = l := (mem_piAntidiag.mp hν).1
  obtain ⟨i, _, hi⟩ : ∃ i ∈ (univ : Finset (Fin n)), 0 < ν i := by
    by_contra h0; push Not at h0
    have hz : ∑ i : Fin n, ν i = 0 := sum_eq_zero fun j hj ↦ Nat.le_zero.mp (h0 j hj)
    rw [hsum] at hz; omega
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  have hprod0 : ∏ j : Fin n, qPochhammer 1 q (ν j) / qPochhammer q q (ν j) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hk, qPochhammer_one_left])
  rw [hprod0, map_zero, zero_mul]

/-- Along the Schur diagonal $t = q$, when $1 - q^k \ne 0$ for $1 \le k \le l$,
`RuijsenaarsMacdonald.macdonaldHWeight q q l n` reduces to the complete homogeneous symmetric
polynomial
`MvPolynomial.hsymm (Fin n) K l`. -/
theorem macdonaldHWeight_self_eq_hsymm {K : Type*} [Field K] {q : K} {l : ℕ}
    (hq : ∀ k : ℕ, 1 ≤ k → k ≤ l → 1 - q ^ k ≠ 0) (n : ℕ) :
    macdonaldHWeight q q l n = MvPolynomial.hsymm (Fin n) K l := by
  rw [macdonaldHWeight_def, hsymm_eq_sum_piAntidiag]
  refine sum_congr rfl fun ν hν ↦ ?_
  have hsum : ∑ i : Fin n, ν i = l := (mem_piAntidiag.mp hν).1
  have hprod1 : ∏ i : Fin n, qPochhammer q q (ν i) / qPochhammer q q (ν i) = 1 := by
    refine prod_eq_one fun i _ ↦ div_self ?_
    have hle : ν i ≤ l := (single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_univ i)).trans_eq hsum
    rw [qPochhammer_ne_zero_iff]
    intro k hk hpow
    exact hq (k + 1) (Nat.succ_pos k) (by omega) (by rw [pow_succ', ← hpow, sub_self])
  rw [hprod1, map_one, one_mul]

/-- **Universal polynomial product expansion** for the generating series of
`RuijsenaarsMacdonald.macdonaldHWeight` in `(MvPolynomial (Fin n) K)[[u]]`. -/
theorem macdonaldHWeight_powerSeries_eq_prod {K : Type*} [Field K] (q t : K) (n : ℕ) :
    PowerSeries.mk (fun l ↦ macdonaldHWeight q t l n) =
      ∏ i : Fin n, PowerSeries.rescale (MvPolynomial.X i)
        ((qBinomialSeries q t).map MvPolynomial.C) := by
  refine PowerSeries.ext fun l ↦ ?_
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_prod, macdonaldHWeight_def, Finset.finsuppAntidiag,
    Finset.sum_map, ← Finset.sum_attach (Finset.piAntidiag Finset.univ l)]
  refine sum_congr rfl fun ν _ ↦ ?_
  simp only [PowerSeries.coeff_rescale, PowerSeries.coeff_map, coeff_qBinomialSeries,
    Finset.prod_mul_distrib, map_prod, mul_comm]
  rfl

/-- **Product expansion in `PowerSeries K`** at any evaluation point $\xi : \mathrm{Fin}\,n \to K$:
$G(\xi; u) = \prod_{i=0}^{n-1} F_t(\xi_i u)$. -/
theorem macdonaldHWeight_eval_powerSeries_eq_prod {K : Type*} [Field K] (q t : K) (n : ℕ)
    (ξ : Fin n → K) :
    PowerSeries.mk (fun l ↦ MvPolynomial.eval ξ (macdonaldHWeight q t l n)) =
      ∏ i : Fin n, PowerSeries.rescale (ξ i) (qBinomialSeries q t) := by
  have h := congrArg (PowerSeries.map (MvPolynomial.eval ξ : MvPolynomial (Fin n) K →+* K))
    (macdonaldHWeight_powerSeries_eq_prod q t n)
  have hmap_lhs : PowerSeries.map (MvPolynomial.eval ξ : MvPolynomial (Fin n) K →+* K)
      (PowerSeries.mk fun l ↦ macdonaldHWeight q t l n) =
      PowerSeries.mk fun l ↦ MvPolynomial.eval ξ (macdonaldHWeight q t l n) := by
    refine PowerSeries.ext fun l ↦ by simp
  rw [hmap_lhs, map_prod] at h
  rw [h]
  refine prod_congr rfl fun i _ ↦ PowerSeries.ext fun m ↦ ?_
  simp [PowerSeries.coeff_rescale]

private theorem coeff_qBinomialSeries_qdiff_le {K : Type*} [Field K] {q : K} (t : K) {l : ℕ}
    (hq : ∀ k : ℕ, 1 ≤ k → k ≤ l → 1 - q ^ k ≠ 0) {m : ℕ} (hm : m ≤ l) :
    PowerSeries.coeff m ((1 - PowerSeries.X) * qBinomialSeries q t) =
      PowerSeries.coeff m ((1 - PowerSeries.C t * PowerSeries.X) *
        PowerSeries.rescale q (qBinomialSeries q t)) := by
  rcases m with _ | k
  · simp only [PowerSeries.coeff_zero_eq_constantCoeff, map_mul, map_sub, map_one,
      PowerSeries.constantCoeff_X, PowerSeries.constantCoeff_C, sub_zero, one_mul, mul_zero,
      constantCoeff_qBinomialSeries]
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_rescale]
    simp
  · simp only [sub_mul, one_mul, map_sub, PowerSeries.coeff_succ_X_mul,
      PowerSeries.coeff_rescale, mul_assoc, PowerSeries.coeff_C_mul, coeff_qBinomialSeries]
    have hrec : qPochhammer t q (k + 1) / qPochhammer q q (k + 1) =
        ((1 - t * q ^ k) / (1 - q ^ (k + 1))) * (qPochhammer t q k / qPochhammer q q k) := by
      rw [qPochhammer_succ, qPochhammer_succ, ← pow_succ', div_mul_div_comm]; ring
    rw [hrec]; field_simp [hq (k + 1) (Nat.succ_pos k) hm]
    ring

private theorem coeff_prod_congr_le {ι R : Type*} [CommSemiring R] (s : Finset ι)
    {f g : ι → PowerSeries R} {l : ℕ}
    (h : ∀ i ∈ s, ∀ m ≤ l, PowerSeries.coeff m (f i) = PowerSeries.coeff m (g i)) :
    ∀ m ≤ l, PowerSeries.coeff m (∏ i ∈ s, f i) = PowerSeries.coeff m (∏ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => intro m _; simp
  | insert a s ha ih =>
    intro m hm
    rw [prod_insert ha, prod_insert ha, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    refine sum_congr rfl fun p hp ↦ ?_
    have hp1 : p.1 ≤ l := ((Finset.mem_antidiagonal.mp hp).symm ▸ Nat.le_add_right p.1 p.2).trans hm
    have hp2 : p.2 ≤ l := ((Finset.mem_antidiagonal.mp hp).symm ▸ Nat.le_add_left p.2 p.1).trans hm
    rw [h a (mem_insert_self _ _) p.1 hp1,
      ih (fun i hi m' hm' ↦ h i (mem_insert_of_mem hi) m' hm') p.2 hp2]

/-- **Wronski recurrence for `RuijsenaarsMacdonald.macdonaldHWeight`**: for `q, t : K` with
`1 - q^k ≠ 0`
for all `1 ≤ k ≤ l`,
$$\sum_{r=0}^l (-1)^r (1 - t^r q^{l - r}) e_r(X) g_{l - r}(X; q, t) = 0.$$ -/
theorem sum_esymm_mul_macdonaldHWeight_wronski {K : Type*} [Field K] {q : K} (t : K)
    {l : ℕ} (hq : ∀ k : ℕ, 1 ≤ k → k ≤ l → 1 - q ^ k ≠ 0) (n : ℕ) :
    ∑ r ∈ Finset.range (l + 1),
        (-1 : K) ^ r • (MvPolynomial.C (1 - t ^ r * q ^ (l - r)) *
          MvPolynomial.esymm (Fin n) K r * macdonaldHWeight q t (l - r) n) = 0 := by
  let R := MvPolynomial (Fin n) K
  let F : PowerSeries R := (qBinomialSeries q t).map MvPolynomial.C
  let G : PowerSeries R := PowerSeries.mk fun m ↦ macdonaldHWeight q t m n
  let E : PowerSeries R := PowerSeries.mk fun r ↦ (-1 : R) ^ r * MvPolynomial.esymm (Fin n) K r
  have hrescale_qdiff : ∀ i : Fin n, ∀ m ≤ l,
      PowerSeries.coeff m ((1 - PowerSeries.C (X i) * PowerSeries.X) *
          PowerSeries.rescale (X i) F) =
        PowerSeries.coeff m ((1 - PowerSeries.C (C t * X i) * PowerSeries.X) *
          PowerSeries.rescale (C q) (PowerSeries.rescale (X i) F)) := by
    intro i m hm
    rcases m with _ | k
    · simp only [PowerSeries.coeff_zero_eq_constantCoeff, map_mul, map_sub, map_one,
        PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_X, mul_zero, sub_zero, one_mul]
      have h0 : ∀ (c : R) (H : PowerSeries R),
          PowerSeries.constantCoeff (PowerSeries.rescale c H) = PowerSeries.constantCoeff H :=
        fun c H ↦ by
          rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_rescale, pow_zero,
            one_mul]
      simp_rw [h0]
    · have h := congrArg (fun x : K ↦ (C x : R) * X i ^ (k + 1))
        (coeff_qBinomialSeries_qdiff_le t hq hm)
      simp only [sub_mul, one_mul, map_sub, PowerSeries.coeff_succ_X_mul,
        PowerSeries.coeff_rescale, mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_map,
        F, map_mul, map_pow] at h ⊢
      linear_combination h
  have hX : ∀ c : R, PowerSeries.rescale c (PowerSeries.X : PowerSeries R) =
      PowerSeries.C c * PowerSeries.X := fun c ↦
    PowerSeries.ext fun k ↦ by
      rcases k with _ | k <;> simp [PowerSeries.coeff_C_mul, PowerSeries.coeff_X]
  have hprod_eq : PowerSeries.coeff l (E * G) =
      PowerSeries.coeff l (PowerSeries.rescale (C t) E * PowerSeries.rescale (C q) G) := by
    have hE : E = ∏ i : Fin n, (1 - PowerSeries.C (MvPolynomial.X i : R) * PowerSeries.X) :=
      mk_neg_one_pow_mul_esymm_eq_prod_one_sub_X K
    have hEt : PowerSeries.rescale (C t) E =
        ∏ i : Fin n, (1 - PowerSeries.C (C t * MvPolynomial.X i : R) * PowerSeries.X) := by
      rw [hE, map_prod]
      refine prod_congr rfl fun i _ ↦ ?_
      rw [map_sub, map_one, map_mul, PowerSeries.rescale_C, hX, ← mul_assoc,
        ← map_mul PowerSeries.C, mul_comm (X i)]
    have hG : G = ∏ i : Fin n, PowerSeries.rescale (MvPolynomial.X i) F :=
      macdonaldHWeight_powerSeries_eq_prod q t n
    have hGq : PowerSeries.rescale (C q) G =
        ∏ i : Fin n, PowerSeries.rescale (C q) (PowerSeries.rescale (MvPolynomial.X i) F) := by
      rw [hG, map_prod]
    rw [hEt, hGq, hE, hG, ← prod_mul_distrib, ← prod_mul_distrib]
    exact coeff_prod_congr_le Finset.univ (fun i _ m hm ↦ hrescale_qdiff i m hm) l le_rfl
  trans PowerSeries.coeff l (E * G) -
      PowerSeries.coeff l (PowerSeries.rescale (C t) E * PowerSeries.rescale (C q) G)
  · rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    dsimp only
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun r _ ↦ ?_
    simp only [E, G, PowerSeries.coeff_mk, PowerSeries.coeff_rescale, smul_eq_C_mul, map_sub,
      map_mul, map_pow, map_neg, map_one]
    ring
  · rw [hprod_eq, sub_self]

/-- **Formal $q$-difference functional equation** in `PowerSeries K`: for `q, t : K` with
`∀ m ≥ 1, 1 - q ^ m ≠ 0`, $E(\xi; u) G(\xi; u) = E(\xi; t u) G(\xi; q u)$. -/
theorem macdonaldHWeight_eval_powerSeries_qdiff {K : Type*} [Field K] {q : K} (t : K)
    (hq : ∀ m : ℕ, 1 ≤ m → 1 - q ^ m ≠ 0) (n : ℕ) (ξ : Fin n → K) :
    (∏ i : Fin n, (1 - PowerSeries.C (ξ i) * PowerSeries.X)) *
        PowerSeries.mk (fun l ↦ MvPolynomial.eval ξ (macdonaldHWeight q t l n)) =
      (∏ i : Fin n, (1 - PowerSeries.C (t * ξ i) * PowerSeries.X)) *
        PowerSeries.rescale q
          (PowerSeries.mk fun l ↦ MvPolynomial.eval ξ (macdonaldHWeight q t l n)) := by
  refine PowerSeries.ext fun l ↦ ?_
  have hw := congrArg (MvPolynomial.eval ξ)
    (sum_esymm_mul_macdonaldHWeight_wronski t (l := l) (fun k hk _ ↦ hq k hk) n)
  rw [map_sum, map_zero] at hw
  have hE : (∏ i : Fin n, (1 - PowerSeries.C (ξ i) * PowerSeries.X)) =
      PowerSeries.mk fun r ↦
        (-1 : K) ^ r * MvPolynomial.eval ξ (MvPolynomial.esymm (Fin n) K r) := by
    have h := congrArg (PowerSeries.map (MvPolynomial.eval ξ : MvPolynomial (Fin n) K →+* K))
      (mk_neg_one_pow_mul_esymm_eq_prod_one_sub_X (σ := Fin n) K)
    rw [map_prod] at h
    refine PowerSeries.ext fun r ↦ ?_
    have hr := congrArg (PowerSeries.coeff r) h
    simpa [PowerSeries.coeff_map, PowerSeries.coeff_prod, PowerSeries.coeff_C_mul] using hr.symm
  have hX : ∀ c : K, PowerSeries.rescale c (PowerSeries.X : PowerSeries K) =
      PowerSeries.C c * PowerSeries.X := fun c ↦
    PowerSeries.ext fun k ↦ by
      rcases k with _ | k <;> simp [PowerSeries.coeff_C_mul, PowerSeries.coeff_X]
  have hEt : (∏ i : Fin n, (1 - PowerSeries.C (t * ξ i) * PowerSeries.X)) =
      PowerSeries.rescale t (∏ i : Fin n, (1 - PowerSeries.C (ξ i) * PowerSeries.X)) := by
    rw [map_prod]
    refine prod_congr rfl fun i _ ↦ ?_
    rw [map_sub, map_one, map_mul (PowerSeries.rescale t), PowerSeries.rescale_C, hX, ← mul_assoc,
      ← map_mul PowerSeries.C, mul_comm (ξ i)]
  rw [hEt, hE, PowerSeries.coeff_mul, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  dsimp only
  rw [← sub_eq_zero, ← sum_sub_distrib, ← hw]
  refine sum_congr rfl fun r _ ↦ ?_
  simp only [PowerSeries.coeff_mk, PowerSeries.coeff_rescale, smul_eq_C_mul, map_mul, map_sub,
    map_pow, eval_C]
  ring

/-! ### Complex analytic convergence of Cauchy q-binomial and one-row generating series -/

private theorem onOpenDisc_qBinomialSeries {q : ℂ} (hq : ‖q‖ < 1) (t : ℂ) :
    (qBinomialSeries q t).OnOpenDisc 1 := by
  refine PowerSeries.onOpenDisc_of_bddAbove_norm_coeff ?_
  have hnum : Filter.Tendsto (qPochhammer t q) Filter.atTop (nhds (qPochhammerInf t q)) :=
    tendsto_qPochhammer hq t
  have hden : Filter.Tendsto (qPochhammer q q) Filter.atTop (nhds (qPochhammerInf q q)) :=
    tendsto_qPochhammer hq q
  have hden_ne : qPochhammerInf q q ≠ 0 := qPochhammerInf_ne_zero_of_norm_lt_one hq hq
  have hdiv : Filter.Tendsto (fun m : ℕ ↦ ‖qPochhammer t q m / qPochhammer q q m‖)
      Filter.atTop (nhds ‖qPochhammerInf t q / qPochhammerInf q q‖) :=
    (hnum.div hden hden_ne).norm
  simpa only [coeff_qBinomialSeries] using hdiv.bddAbove_range

/-- **Cauchy's analytic $q$-binomial theorem** on $\mathbb{C}$: for $\lVert q \rVert < 1$ and
$\lVert z \rVert < 1$,
$$\sum_{m=0}^\infty \frac{(t; q)_m}{(q; q)_m} z^m = \frac{(t z; q)_\infty}{(z; q)_\infty}.$$ -/
theorem hasSum_qBinomialSeries_evalAt {q t z : ℂ} (hq : ‖q‖ < 1) (hz : ‖z‖ < 1) :
    HasSum (fun m : ℕ ↦ (qPochhammer t q m / qPochhammer q q m) * z ^ m)
      (qPochhammerInf (t * z) q / qPochhammerInf z q) := by
  set F := qBinomialSeries q t
  have hF_disc : F.OnOpenDisc 1 := onOpenDisc_qBinomialSeries hq t
  have hsum := hF_disc.hasSum_evalAt (b := z) hz
  suffices heval : F.evalAt z = qPochhammerInf (t * z) q / qPochhammerInf z q by
    simpa only [F, coeff_qBinomialSeries, smul_eq_mul, ← heval] using hsum
  have hq_ne : ∀ m : ℕ, 1 ≤ m → 1 - q ^ m ≠ 0 := fun m hm h0 ↦ by
    have h1 : ‖q ^ m‖ = 1 := by rw [← sub_eq_zero.mp h0, norm_one]
    have hlt : ‖q ^ m‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hq (by omega)
    exact lt_irrefl 1 (h1 ▸ hlt)
  have hqdiff_eq := ((qBinomialSeries_iff_qdiff t hq_ne F).mpr rfl).2
  have hrel : ∀ w : ℂ, ‖w‖ < 1 →
      (1 - w) * F.evalAt w = (1 - t * w) * F.evalAt (q * w) := by
    intro w hw
    have h1X : (1 - PowerSeries.X : PowerSeries ℂ).OnOpenDisc 1 :=
      (PowerSeries.onOpenDisc_one).sub PowerSeries.onOpenDisc_X
    have h1tX : (1 - PowerSeries.C t * PowerSeries.X : PowerSeries ℂ).OnOpenDisc 1 :=
      (PowerSeries.onOpenDisc_one).sub
        ((PowerSeries.onOpenDisc_C t).mul PowerSeries.onOpenDisc_X)
    have hres : (PowerSeries.rescale q F).OnOpenDisc 1 :=
      (hF_disc.mono (by rw [mul_one]; exact hq.le)).rescale
    have hlhs := h1X.evalAt_mul hF_disc hw
    have hrhs := h1tX.evalAt_mul hres hw
    have h1w : (1 - PowerSeries.X : PowerSeries ℂ).evalAt w = 1 - w := by
      rw [show (1 - PowerSeries.X : PowerSeries ℂ) =
        ((1 - Polynomial.X : Polynomial ℂ) : PowerSeries ℂ) by simp, PowerSeries.evalAt_coe]
      simp
    have h2w : (1 - PowerSeries.C t * PowerSeries.X : PowerSeries ℂ).evalAt w = 1 - t * w := by
      rw [show (1 - PowerSeries.C t * PowerSeries.X : PowerSeries ℂ) =
        ((1 - Polynomial.C t * Polynomial.X : Polynomial ℂ) : PowerSeries ℂ) by simp,
        PowerSeries.evalAt_coe]
      simp
    rw [h1w] at hlhs
    rw [h2w, PowerSeries.evalAt_rescale, smul_eq_mul] at hrhs
    rw [← hlhs, ← hrhs, hqdiff_eq]
  have hiter : ∀ M : ℕ,
      F.evalAt z = (qPochhammer (t * z) q M / qPochhammer z q M) * F.evalAt (q ^ M * z) := by
    intro M
    induction M with
    | zero => simp
    | succ M ih =>
      have hqm : ‖q ^ M * z‖ < 1 := by
        rw [norm_mul, norm_pow]
        exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hq.le)).trans_lt
          hz
      have hne1 : 1 - z * q ^ M ≠ 0 := by
        intro h0
        have h1 : ‖q ^ M * z‖ = 1 := by rw [mul_comm, ← sub_eq_zero.mp h0, norm_one]
        exact lt_irrefl 1 (h1 ▸ hqm)
      have hstep := hrel (q ^ M * z) hqm
      have heval_step : F.evalAt (q ^ M * z) =
          ((1 - t * z * q ^ M) / (1 - z * q ^ M)) * F.evalAt (q ^ (M + 1) * z) := by
        rw [div_mul_eq_mul_div, eq_div_iff hne1]
        calc F.evalAt (q ^ M * z) * (1 - z * q ^ M)
            = (1 - q ^ M * z) * F.evalAt (q ^ M * z) := by ring
          _ = (1 - t * (q ^ M * z)) * F.evalAt (q * (q ^ M * z)) := hstep
          _ = (1 - t * z * q ^ M) * F.evalAt (q ^ (M + 1) * z) := by
            rw [pow_succ']; ring_nf
      rw [ih, heval_step, qPochhammer_succ, qPochhammer_succ, ← mul_assoc, div_mul_div_comm]
  have htend_rem : Filter.Tendsto (fun M : ℕ ↦ F.evalAt (q ^ M * z)) Filter.atTop (nhds 1) := by
    have hbdd_coeff : ∃ B : ℝ, 0 ≤ B ∧ ∀ m : ℕ, ‖PowerSeries.coeff m F‖ ≤ B := by
      have hdiv : Filter.Tendsto (fun m : ℕ ↦ ‖PowerSeries.coeff m F‖) Filter.atTop
          (nhds ‖qPochhammerInf t q / qPochhammerInf q q‖) := by
        have h1 := tendsto_qPochhammer hq t
        have h2 := tendsto_qPochhammer hq q
        have h2_ne : qPochhammerInf q q ≠ 0 := qPochhammerInf_ne_zero_of_norm_lt_one hq hq
        simpa [F, coeff_qBinomialSeries] using (h1.div h2 h2_ne).norm
      obtain ⟨B, hB⟩ := hdiv.bddAbove_range
      refine ⟨max B 0, le_max_right _ _, fun m ↦ (hB ⟨m, rfl⟩).trans (le_max_left _ _)⟩
    obtain ⟨B, hB0, hB⟩ := hbdd_coeff
    have hqpow : Filter.Tendsto (fun M : ℕ ↦ q ^ M * z) Filter.atTop (nhds 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq).mul_const z
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hbound_w : ∀ w : ℂ, ‖w‖ ≤ 1 / 2 → ‖F.evalAt w - 1‖ ≤ 2 * B * ‖w‖ := by
      intro w hw
      have hw1 : ‖w‖ < 1 := hw.trans_lt (by norm_num)
      have hsum_w := (hF_disc.hasSum_evalAt (b := w) hw1).summable
      have heq0 : F.evalAt w = 1 + ∑' m : ℕ, PowerSeries.coeff (m + 1) F * w ^ (m + 1) := by
        rw [PowerSeries.evalAt_def]
        have h0 := hsum_w.tsum_eq_zero_add
        simp only [smul_eq_mul, pow_zero, mul_one, PowerSeries.coeff_zero_eq_constantCoeff,
          F, constantCoeff_qBinomialSeries] at h0
        exact h0
      rw [heq0, add_sub_cancel_left]
      have hsumm_norm : Summable fun m : ℕ ↦ ‖PowerSeries.coeff (m + 1) F * w ^ (m + 1)‖ := by
        have h1 := hF_disc.summable_norm_smul_pow hw1
        simp only [smul_eq_mul] at h1
        exact h1.comp_injective Nat.succ_injective
      have hsumm_geom : Summable fun m : ℕ ↦ B * ‖w‖ * (1 / 2 : ℝ) ^ m :=
        (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (B * ‖w‖)
      calc ‖∑' m : ℕ, PowerSeries.coeff (m + 1) F * w ^ (m + 1)‖
          ≤ ∑' m : ℕ, ‖PowerSeries.coeff (m + 1) F * w ^ (m + 1)‖ :=
            norm_tsum_le_tsum_norm hsumm_norm
        _ ≤ ∑' m : ℕ, B * ‖w‖ * (1 / 2 : ℝ) ^ m := by
            refine hsumm_norm.tsum_le_tsum (fun m ↦ ?_) hsumm_geom
            rw [norm_mul, norm_pow, pow_succ']
            calc ‖PowerSeries.coeff (m + 1) F‖ * (‖w‖ * ‖w‖ ^ m)
                ≤ B * (‖w‖ * (1 / 2 : ℝ) ^ m) :=
                  mul_le_mul (hB (m + 1)) (mul_le_mul_of_nonneg_left
                    (pow_le_pow_left₀ (norm_nonneg _) hw m) (norm_nonneg _)) (by positivity) hB0
              _ = B * ‖w‖ * (1 / 2 : ℝ) ^ m := by ring
        _ = 2 * B * ‖w‖ := by
            rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
            ring
    have hev : ∀ᶠ M : ℕ in Filter.atTop, ‖q ^ M * z‖ ≤ 1 / 2 := by
      have hlim0 : Filter.Tendsto (fun M : ℕ ↦ ‖q ^ M * z‖) Filter.atTop (nhds 0) := by
        simpa using hqpow.norm
      exact (hlim0.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).mono fun _ h ↦ h.le
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      (by simpa using (hqpow.norm.const_mul (2 * B)))
    filter_upwards [hev] with M hM
    simpa only [norm_mul, norm_pow] using hbound_w _ hM
  have hlim : Filter.Tendsto
      (fun M : ℕ ↦ (qPochhammer (t * z) q M / qPochhammer z q M) * F.evalAt (q ^ M * z))
      Filter.atTop (nhds ((qPochhammerInf (t * z) q / qPochhammerInf z q) * 1)) :=
    ((tendsto_qPochhammer hq (t * z)).div (tendsto_qPochhammer hq z)
      (qPochhammerInf_ne_zero_of_norm_lt_one hq hz)).mul htend_rem
  rw [mul_one] at hlim
  have hconst : Filter.Tendsto
      (fun M : ℕ ↦ (qPochhammer (t * z) q M / qPochhammer z q M) * F.evalAt (q ^ M * z))
      Filter.atTop (nhds (F.evalAt z)) :=
    (tendsto_const_nhds : Filter.Tendsto (fun _ : ℕ ↦ F.evalAt z) Filter.atTop
      (nhds (F.evalAt z))).congr fun M ↦ hiter M
  exact tendsto_nhds_unique hconst hlim

/-- **Analytic convergence of the one-row generating series on `ℂ`**: for `‖q‖ < 1` and
`∀ i, ‖u * ξ i‖ < 1`, the series `∑ l, macdonaldHWeight(ξ) * u ^ l` converges to
`∏ i, (t * u * ξ i; q)_∞ / (u * ξ i; q)_∞`. -/
theorem hasSum_eval_macdonaldHWeight_mul_pow {n : ℕ} {q t u : ℂ} (hq : ‖q‖ < 1)
    {ξ : Fin n → ℂ} (hξ : ∀ i : Fin n, ‖u * ξ i‖ < 1) :
    HasSum (fun l : ℕ ↦ MvPolynomial.eval ξ (macdonaldHWeight q t l n) * u ^ l)
      (∏ i : Fin n, qPochhammerInf (t * (u * ξ i)) q / qPochhammerInf (u * ξ i) q) := by
  let F := qBinomialSeries q t
  have hF_disc : F.OnOpenDisc 1 := onOpenDisc_qBinomialSeries hq t
  let G : PowerSeries ℂ := PowerSeries.mk fun l ↦ MvPolynomial.eval ξ (macdonaldHWeight q t l n)
  have hG_prod : G = ∏ i : Fin n, PowerSeries.rescale (ξ i) F :=
    macdonaldHWeight_eval_powerSeries_eq_prod q t n ξ
  have hex_R0 : ∃ R₀ : ℝ, ‖u‖ < R₀ ∧ ∀ i : Fin n, ‖ξ i‖ * R₀ ≤ 1 := by
    by_cases h0 : ∀ i : Fin n, ‖ξ i‖ = 0
    · refine ⟨‖u‖ + 1, lt_add_one _, fun i ↦ by simp [h0 i]⟩
    · have hne : (Finset.univ.filter fun i : Fin n ↦ 0 < ‖ξ i‖).Nonempty := by
        push Not at h0
        obtain ⟨i, hi⟩ := h0
        exact ⟨i, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, lt_of_le_of_ne (norm_nonneg _) (Ne.symm hi)⟩⟩
      let M := (Finset.univ.filter fun i : Fin n ↦ 0 < ‖ξ i‖).sup' hne (fun i ↦ ‖ξ i‖)
      have hM_pos : 0 < M := by
        obtain ⟨i, hi⟩ := hne
        exact (Finset.mem_filter.mp hi).2.trans_le (Finset.le_sup' (fun i ↦ ‖ξ i‖) hi)
      have hξ_le_M : ∀ i : Fin n, ‖ξ i‖ ≤ M := fun i ↦ by
        by_cases hi : 0 < ‖ξ i‖
        · exact Finset.le_sup' (fun j ↦ ‖ξ j‖) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)
        · have hz : ‖ξ i‖ = 0 := le_antisymm (not_lt.mp hi) (norm_nonneg _)
          rw [hz]; exact hM_pos.le
      have huM : ‖u‖ < 1 / M := by
        rw [lt_div_iff₀ hM_pos]
        obtain ⟨i, _, hiM⟩ := Finset.exists_mem_eq_sup' hne (fun i ↦ ‖ξ i‖)
        change ‖u‖ * ((Finset.univ.filter fun i : Fin n ↦ 0 < ‖ξ i‖).sup' hne (fun i ↦ ‖ξ i‖)) < 1
        rw [hiM]
        have hi_lt := hξ i
        rwa [norm_mul] at hi_lt
      rw [one_div] at huM
      refine ⟨(‖u‖ + M⁻¹) / 2, by linarith, fun i ↦ ?_⟩
      calc ‖ξ i‖ * ((‖u‖ + M⁻¹) / 2)
          ≤ M * M⁻¹ := mul_le_mul (hξ_le_M i) (by linarith) (by positivity) hM_pos.le
        _ = 1 := mul_inv_cancel₀ hM_pos.ne'
  obtain ⟨R₀, huR₀, hξR₀⟩ := hex_R0
  have hfac_disc : ∀ i : Fin n, (PowerSeries.rescale (ξ i) F).OnOpenDisc R₀ := fun i ↦
    (hF_disc.mono (hξR₀ i)).rescale
  let H : PowerSeries.OnOpenDisc.subring ℂ R₀ :=
    ∏ i : Fin n, ⟨PowerSeries.rescale (ξ i) F, PowerSeries.OnOpenDisc.mem_subring.mpr (hfac_disc i)⟩
  have hH_val : (H : PowerSeries ℂ) = G := by
    rw [hG_prod]
    exact map_prod (PowerSeries.OnOpenDisc.subring ℂ R₀).subtype
      (fun i : Fin n ↦ (⟨PowerSeries.rescale (ξ i) F,
        PowerSeries.OnOpenDisc.mem_subring.mpr (hfac_disc i)⟩ :
          PowerSeries.OnOpenDisc.subring ℂ R₀)) Finset.univ
  have hG_disc : G.OnOpenDisc R₀ := by
    rw [← hH_val]
    exact PowerSeries.OnOpenDisc.mem_subring.mp H.property
  have hsum := hG_disc.hasSum_evalAt (b := u) huR₀
  have heval_eq : G.evalAt u =
      ∏ i : Fin n, qPochhammerInf (t * (u * ξ i)) q / qPochhammerInf (u * ξ i) q := by
    let φ := PowerSeries.OnOpenDisc.evalAtHom ℂ (R₀ := R₀) (b := u) huR₀
    have hmap := map_prod φ (fun i : Fin n ↦
      (⟨PowerSeries.rescale (ξ i) F, PowerSeries.OnOpenDisc.mem_subring.mpr (hfac_disc i)⟩ :
        PowerSeries.OnOpenDisc.subring ℂ R₀)) Finset.univ
    have hlhs : φ H = G.evalAt u := by simp [φ, hH_val]
    rw [← hlhs, hmap]
    refine prod_congr rfl fun i _ ↦ ?_
    simp only [φ, PowerSeries.OnOpenDisc.evalAtHom_apply, PowerSeries.evalAt_rescale, smul_eq_mul]
    have hbin := hasSum_qBinomialSeries_evalAt (t := t) hq (hξ i)
    have hbin2 := hF_disc.hasSum_evalAt (b := ξ i * u)
      (by rw [norm_mul, mul_comm ‖ξ i‖, ← norm_mul]; exact hξ i)
    simp only [F, coeff_qBinomialSeries, smul_eq_mul] at hbin2
    have hbin2' : HasSum (fun m : ℕ ↦ (qPochhammer t q m / qPochhammer q q m) * (u * ξ i) ^ m)
        (F.evalAt (ξ i * u)) := by simpa only [mul_comm (ξ i) u] using hbin2
    exact hbin2'.unique hbin
  simpa only [G, PowerSeries.coeff_mk, smul_eq_mul, heval_eq] using hsum

/-- Summability of the one-row generating series on `ℂ` when `‖q‖ < 1` and `∀ i, ‖u * ξ i‖ < 1`. -/
theorem summable_eval_macdonaldHWeight_mul_pow {n : ℕ} {q t u : ℂ} (hq : ‖q‖ < 1)
    {ξ : Fin n → ℂ} (hξ : ∀ i : Fin n, ‖u * ξ i‖ < 1) :
    Summable fun l : ℕ ↦ MvPolynomial.eval ξ (macdonaldHWeight q t l n) * u ^ l :=
  (hasSum_eval_macdonaldHWeight_mul_pow hq hξ).summable

/-- Infinite-sum formula for the one-row generating series on `ℂ` when `‖q‖ < 1` and
`∀ i, ‖u * ξ i‖ < 1`. -/
theorem tsum_eval_macdonaldHWeight_mul_pow {n : ℕ} {q t u : ℂ} (hq : ‖q‖ < 1)
    {ξ : Fin n → ℂ} (hξ : ∀ i : Fin n, ‖u * ξ i‖ < 1) :
    (∑' l : ℕ, MvPolynomial.eval ξ (macdonaldHWeight q t l n) * u ^ l) =
      ∏ i : Fin n, qPochhammerInf (t * (u * ξ i)) q / qPochhammerInf (u * ξ i) q :=
  (hasSum_eval_macdonaldHWeight_mul_pow hq hξ).tsum_eq

end HWeightAndWronski

section Witnesses

/-- Concrete non-vacuity witness for the Wronski recurrence at `l = 1`, `n = 2` over `ℚ`. -/
theorem sum_esymm_mul_macdonaldHWeight_wronski_one_fin_two_rat :
    ∑ r ∈ Finset.range 2,
        (-1 : ℚ) ^ r • (MvPolynomial.C (1 - (1 / 3 : ℚ) ^ r * (1 / 2 : ℚ) ^ (1 - r)) *
          MvPolynomial.esymm (Fin 2) ℚ r * macdonaldHWeight (1 / 2 : ℚ) (1 / 3) (1 - r) 2) = 0 :=
  sum_esymm_mul_macdonaldHWeight_wronski (1 / 3 : ℚ)
    (fun k hk1 hk2 ↦ by norm_num [show k = 1 by omega]) 2

end Witnesses

end RuijsenaarsMacdonald
