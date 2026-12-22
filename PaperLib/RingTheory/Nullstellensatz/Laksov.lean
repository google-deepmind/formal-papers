module

public import PaperLib.Algebra.Order.RealNullstellensatz
public import PaperLib.RingTheory.Nullstellensatz.Anisotropic
public import PaperLib.RingTheory.Nullstellensatz.Rabinowitsch

import Mathlib.Algebra.Polynomial.SpecificDegree

/-!
# Quasi-Anisotropic Forms, Laksov's $K$-Nullstellensatz, and $K$-Radical Ideals

This module extends `PaperLib.RingTheory.Nullstellensatz.{Rabinowitsch, Anisotropic}` with
Laksov's $K$-Nullstellensatz (1987) and the Adkins–Gianni–Tognoli characterization of $K$-radical
ideals (1978), valid over an arbitrary field $K$ (finite or infinite, algebraically closed or not).

A multivariate polynomial $p \in R[X_0, \dots, X_m]$ is *quasi-anisotropic* (at its last coordinate)
if $p(b_0, \dots, b_m) = 0$ implies $b_m = 0$ for all $b \in R^{m+1}$. For any ideal $I$ of
$K[X_\sigma]$, Laksov's $K$-radical consists of all $f \in K[X_\sigma]$ for which there exist
$m, d \in \mathbb{N}$, a homogeneous quasi-anisotropic form $p \in K[X_0, \dots, X_m]$ of degree
$d$, and $g_0, \dots, g_{m-1} \in K[X_\sigma]$ with $p(g_0, \dots, g_{m-1}, f) \in I$. Over any
field $K$ and finite variable set $\sigma$, Laksov's $K$-Nullstellensatz identifies
`MvPolynomial.vanishingIdeal K (MvPolynomial.zeroLocus K I)` with `MvPolynomial.kRadical I`,
unifying Hilbert's Nullstellensatz (when `IsAlgClosed K`) and the Dubois–Risler Real
Nullstellensatz (when `IsRealClosed K`).

## Main declarations

* `MvPolynomial.IsQuasiAnisotropicAt`, `MvPolynomial.IsQuasiAnisotropic`: polynomials whose zeros
  force a distinguished coordinate (or the last coordinate `Fin.last m`) to vanish, together with
  implications from `MvPolynomial.IsAnisotropic`, nonvanishing, multiplication by powers of the
  distinguished variable, and equivalence invariance under `MvPolynomial.rename`.
* `MvPolynomial.linearSubstLast`, `MvPolynomial.isHomogeneous_linearSubstLast`,
  `MvPolynomial.IsQuasiAnisotropic.linearSubstLast`, `MvPolynomial.aeval_linearSubstLast`: linear
  substitution in the non-distinguished variables preserving homogeneity and quasi-anisotropy.
* `MvPolynomial.homogenizeLast`, `MvPolynomial.isHomogeneous_homogenizeLast`,
  `MvPolynomial.aeval_homogenizeLast_snoc_mul`,
  `MvPolynomial.isQuasiAnisotropic_homogenizeLast_of_forall_eval_ne_zero`: degree-`d`
  homogenization in the last variable, division-free evaluation identity over arbitrary commutative
  algebras, and quasi-anisotropy of homogenizations of rootless polynomials over fields.
* `MvPolynomial.kRadicalSet`, `MvPolynomial.mem_kRadicalSet_iff`,
  `MvPolynomial.mem_kRadicalSet_iff_pos_deg`,
  `MvPolynomial.vanishingIdeal_zeroLocus_eq_kRadicalSet`: Laksov's $K$-radical set and
  $K$-Nullstellensatz over arbitrary fields and finite variable sets.
* `MvPolynomial.kRadical`, `MvPolynomial.vanishingIdeal_zeroLocus_eq_kRadical`,
  `MvPolynomial.kRadical_idem`, `MvPolynomial.zeroLocus_kRadical`,
  `MvPolynomial.kRadical_eq_radical_of_isAlgClosed`,
  `MvPolynomial.kRadical_eq_realRadical_of_isRealClosed`: the bundled $K$-radical ideal and its
  specializations to algebraically closed and real closed fields.
* `MvPolynomial.IsKRadical`, `MvPolynomial.isKRadical_vanishingIdeal`,
  `MvPolynomial.isKRadical_iff_kRadical_eq_self`,
  `MvPolynomial.isKRadical_iff_isRadical_of_isAlgClosed`,
  `MvPolynomial.isKRadical_iff_isReal_of_isRealClosed`,
  `MvPolynomial.isKRadical_map_renameEquiv_iff`: Adkins–Gianni–Tognoli $K$-radical ideals.
* `MvPolynomial.isQuasiAnisotropic_not_isAnisotropic_real_fin_three`,
  `MvPolynomial.kRadical_span_X_sq_sub_two_eq_top_rat`: separating witnesses showing that
  quasi-anisotropy is strictly weaker than anisotropy over `ℝ` and that `Ideal.IsRadical` is
  strictly weaker than `MvPolynomial.IsKRadical` over `ℚ`.

## References

* Zhengheng Bao, Zinovy Reichstein, *A non-commutative Nullstellensatz*, arXiv:2108.03306 (2021)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace MvPolynomial

/-! ### Quasi-Anisotropic Multivariate Polynomials -/

section QuasiAnisotropic

section CommSemiring

variable {R σ : Type*} [CommSemiring R]

/-- A multivariate polynomial `p : MvPolynomial σ R` is *quasi-anisotropic at coordinate `i`* if
every root `b : σ → R` of `p` satisfies `b i = 0`. -/
def IsQuasiAnisotropicAt (i : σ) (p : MvPolynomial σ R) : Prop :=
  ∀ b : σ → R, eval b p = 0 → b i = 0

/-- Definitional equality for `MvPolynomial.IsQuasiAnisotropicAt`. -/
theorem isQuasiAnisotropicAt_def (i : σ) (p : MvPolynomial σ R) :
    p.IsQuasiAnisotropicAt i = ∀ b : σ → R, eval b p = 0 → b i = 0 := rfl

@[simp, grind =]
theorem isQuasiAnisotropicAt_iff {i : σ} {p : MvPolynomial σ R} :
    p.IsQuasiAnisotropicAt i ↔ ∀ b : σ → R, eval b p = 0 → b i = 0 := Iff.rfl

/-- A multivariate polynomial `p : MvPolynomial (Fin (m + 1)) R` is *quasi-anisotropic* if it is
quasi-anisotropic at its last variable `Fin.last m`: every root `b : Fin (m + 1) → R` satisfies
`b (Fin.last m) = 0`. -/
def IsQuasiAnisotropic {m : ℕ} (p : MvPolynomial (Fin (m + 1)) R) : Prop :=
  p.IsQuasiAnisotropicAt (Fin.last m)

/-- Definitional equality for `MvPolynomial.IsQuasiAnisotropic`. -/
theorem isQuasiAnisotropic_def {m : ℕ} (p : MvPolynomial (Fin (m + 1)) R) :
    p.IsQuasiAnisotropic = ∀ b : Fin (m + 1) → R, eval b p = 0 → b (Fin.last m) = 0 := rfl

@[simp, grind =]
theorem isQuasiAnisotropic_iff {m : ℕ} {p : MvPolynomial (Fin (m + 1)) R} :
    p.IsQuasiAnisotropic ↔ ∀ b : Fin (m + 1) → R, eval b p = 0 → b (Fin.last m) = 0 := Iff.rfl

/-- Every anisotropic polynomial is quasi-anisotropic at every coordinate `i`. -/
theorem IsAnisotropic.isQuasiAnisotropicAt {p : MvPolynomial σ R} (hp : p.IsAnisotropic) (i : σ) :
    p.IsQuasiAnisotropicAt i :=
  fun _ hb ↦ congr_fun (hp.eq_zero_of_eval_eq_zero hb) i

/-- Every anisotropic polynomial in `MvPolynomial (Fin (m + 1)) R` is quasi-anisotropic. -/
theorem IsAnisotropic.isQuasiAnisotropic {m : ℕ} {p : MvPolynomial (Fin (m + 1)) R}
    (hp : p.IsAnisotropic) : p.IsQuasiAnisotropic :=
  hp.isQuasiAnisotropicAt (Fin.last m)

/-- Over a nontrivial commutative semiring, any polynomial that is quasi-anisotropic at `i` is
nonzero. -/
theorem IsQuasiAnisotropicAt.ne_zero [Nontrivial R] {i : σ} {p : MvPolynomial σ R}
    (hp : p.IsQuasiAnisotropicAt i) : p ≠ 0 := by
  rintro rfl
  exact one_ne_zero (hp (fun _ ↦ 1) (by simp))

/-- Over a nontrivial commutative semiring, any quasi-anisotropic polynomial is nonzero. -/
theorem IsQuasiAnisotropic.ne_zero [Nontrivial R] {m : ℕ} {p : MvPolynomial (Fin (m + 1)) R}
    (hp : p.IsQuasiAnisotropic) : p ≠ 0 :=
  IsQuasiAnisotropicAt.ne_zero hp

/-- Over a commutative semiring with no zero divisors, multiplying a polynomial quasi-anisotropic at
`i` on the right by `X i ^ r` preserves quasi-anisotropy at `i`. -/
theorem IsQuasiAnisotropicAt.mul_X_pow [NoZeroDivisors R] {i : σ} {p : MvPolynomial σ R}
    (hp : p.IsQuasiAnisotropicAt i) (r : ℕ) : (p * X i ^ r).IsQuasiAnisotropicAt i := by
  intro b hb
  rw [map_mul, map_pow, eval_X, mul_eq_zero] at hb
  rcases hb with hbp | hbr
  · exact hp b hbp
  · exact eq_zero_of_pow_eq_zero hbr

/-- Over a commutative semiring with no zero divisors, multiplying a polynomial quasi-anisotropic at
`i` on the left by `X i ^ r` preserves quasi-anisotropy at `i`. -/
theorem IsQuasiAnisotropicAt.X_pow_mul [NoZeroDivisors R] {i : σ} {p : MvPolynomial σ R}
    (hp : p.IsQuasiAnisotropicAt i) (r : ℕ) : (X i ^ r * p).IsQuasiAnisotropicAt i := by
  rw [mul_comm]
  exact hp.mul_X_pow r

/-- Over a commutative semiring with no zero divisors, `X (Fin.last m) ^ r` is quasi-anisotropic for
every positive exponent `1 ≤ r`. -/
theorem isQuasiAnisotropic_X_last_pow [NoZeroDivisors R] {m r : ℕ} (hr : 1 ≤ r) :
    ((X (Fin.last m) : MvPolynomial (Fin (m + 1)) R) ^ r).IsQuasiAnisotropic := by
  intro b hb
  rw [map_pow, eval_X] at hb
  exact (pow_eq_zero_iff (by omega)).mp hb

/-- Over a commutative semiring with no zero divisors, multiplying a quasi-anisotropic polynomial on
the right by `X (Fin.last m) ^ r` preserves quasi-anisotropy. -/
theorem IsQuasiAnisotropic.mul_X_last_pow [NoZeroDivisors R] {m : ℕ}
    {p : MvPolynomial (Fin (m + 1)) R} (hp : p.IsQuasiAnisotropic) (r : ℕ) :
    (p * X (Fin.last m) ^ r).IsQuasiAnisotropic :=
  IsQuasiAnisotropicAt.mul_X_pow hp r

/-- Over a commutative semiring with no zero divisors, multiplying a quasi-anisotropic polynomial on
the left by `X (Fin.last m) ^ r` preserves quasi-anisotropy. -/
theorem IsQuasiAnisotropic.X_last_pow_mul [NoZeroDivisors R] {m : ℕ}
    {p : MvPolynomial (Fin (m + 1)) R} (hp : p.IsQuasiAnisotropic) (r : ℕ) :
    (X (Fin.last m) ^ r * p).IsQuasiAnisotropic :=
  IsQuasiAnisotropicAt.X_pow_mul hp r

/-- `MvPolynomial.IsQuasiAnisotropicAt` is preserved under variable-index equivalences. -/
theorem IsQuasiAnisotropicAt.rename_equiv {τ : Type*} (e : σ ≃ τ) {i : σ} {p : MvPolynomial σ R}
    (hp : p.IsQuasiAnisotropicAt i) : (rename e p).IsQuasiAnisotropicAt (e i) := by
  intro b hb
  rw [eval_rename] at hb
  exact hp (b ∘ e) hb

/-- Equivalence invariance of `MvPolynomial.IsQuasiAnisotropicAt` under `MvPolynomial.rename`. -/
theorem isQuasiAnisotropicAt_rename_equiv_iff {τ : Type*} (e : σ ≃ τ) {i : σ}
    {p : MvPolynomial σ R} :
    (rename e p).IsQuasiAnisotropicAt (e i) ↔ p.IsQuasiAnisotropicAt i := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.rename_equiv e⟩
  have h' := h.rename_equiv e.symm
  simpa [rename_rename] using h'

/-- Variable-equivalence invariance of `MvPolynomial.IsQuasiAnisotropic` under any equivalence
`e : Fin (m + 1) ≃ Fin (m + 1)` fixing `Fin.last m`. -/
theorem isQuasiAnisotropic_rename_equiv_iff {m : ℕ} (e : Fin (m + 1) ≃ Fin (m + 1))
    (he : e (Fin.last m) = Fin.last m) {p : MvPolynomial (Fin (m + 1)) R} :
    (rename e p).IsQuasiAnisotropic ↔ p.IsQuasiAnisotropic := by
  have h := isQuasiAnisotropicAt_rename_equiv_iff (R := R) e (i := Fin.last m) (p := p)
  rwa [he] at h

/-- Linear substitution in the first `m` variables of `p : MvPolynomial (Fin (m + 1)) R` by an
`m × l` matrix `c : Fin m → Fin l → R`, fixing the distinguished last variable. -/
noncomputable def linearSubstLast {m l : ℕ} (c : Fin m → Fin l → R)
    (p : MvPolynomial (Fin (m + 1)) R) : MvPolynomial (Fin (l + 1)) R :=
  aeval (Fin.snoc (fun i ↦ ∑ j : Fin l, C (c i j) * X (Fin.castSucc j)) (X (Fin.last l))) p

/-- Definitional formula for `MvPolynomial.linearSubstLast`. -/
theorem linearSubstLast_def {m l : ℕ} (c : Fin m → Fin l → R)
    (p : MvPolynomial (Fin (m + 1)) R) :
    linearSubstLast c p =
      aeval (Fin.snoc (fun i ↦ ∑ j : Fin l, C (c i j) * X (Fin.castSucc j)) (X (Fin.last l))) p :=
  rfl

/-- Linear substitution in the non-distinguished variables preserves homogeneity of degree `d`. -/
theorem isHomogeneous_linearSubstLast {m l d : ℕ} (c : Fin m → Fin l → R)
    {p : MvPolynomial (Fin (m + 1)) R} (hp : p.IsHomogeneous d) :
    (linearSubstLast c p).IsHomogeneous d := by
  rw [linearSubstLast_def]
  have hdeg : 1 * d = d := one_mul d
  rw [← hdeg]
  refine hp.aeval _ fun k ↦ ?_
  refine Fin.lastCases ?_ (fun i ↦ ?_) k
  · simpa using isHomogeneous_X R (Fin.last l)
  · simp only [Fin.snoc_castSucc]
    exact IsHomogeneous.sum _ _ _ fun j _ ↦ isHomogeneous_C_mul_X (c i j) (Fin.castSucc j)

/-- Evaluation of `MvPolynomial.linearSubstLast c p` at `Fin.snoc g h` in any commutative
`R`-algebra `S`. -/
@[simp, grind =]
theorem aeval_linearSubstLast {S : Type*} [CommSemiring S] [Algebra R S] {m l : ℕ}
    (c : Fin m → Fin l → R) (p : MvPolynomial (Fin (m + 1)) R) (g : Fin l → S) (h : S) :
    aeval (Fin.snoc g h) (linearSubstLast c p) =
      aeval (Fin.snoc (fun i ↦ ∑ j : Fin l, c i j • g j) h) p := by
  rw [linearSubstLast_def, ← AlgHom.comp_apply, comp_aeval]
  congr 1
  ext k
  refine Fin.lastCases ?_ (fun i ↦ ?_) k
  · simp
  · simp [Algebra.smul_def]

/-- Linear substitution in the non-distinguished variables preserves quasi-anisotropy. -/
theorem IsQuasiAnisotropic.linearSubstLast {m l : ℕ} (c : Fin m → Fin l → R)
    {p : MvPolynomial (Fin (m + 1)) R} (hp : p.IsQuasiAnisotropic) :
    (linearSubstLast c p).IsQuasiAnisotropic := by
  intro b hb
  have hb' : b = Fin.snoc (fun j : Fin l ↦ b (Fin.castSucc j)) (b (Fin.last l)) :=
    (Fin.snoc_init_self b).symm
  rw [hb', ← aeval_eq_eval, aeval_linearSubstLast, aeval_eq_eval] at hb
  simpa using hp _ hb

end CommSemiring

end QuasiAnisotropic

/-! ### Homogenization in the Last Variable -/

section HomogenizeLast

section CommSemiring

variable {R : Type*} [CommSemiring R]

/-- Degree-`d` homogenization of `H : MvPolynomial (Fin n) R` in a new last variable `Fin.last n`,
defined by multiplying the degree-`j` homogeneous component of `rename Fin.castSucc H` by
`X (Fin.last n) ^ (d - j)` for `0 ≤ j ≤ d`. -/
noncomputable def homogenizeLast {n : ℕ} (d : ℕ) (H : MvPolynomial (Fin n) R) :
    MvPolynomial (Fin (n + 1)) R :=
  ∑ j ∈ Finset.range (d + 1),
    homogeneousComponent j (rename Fin.castSucc H) * X (Fin.last n) ^ (d - j)

/-- Definitional expansion of `MvPolynomial.homogenizeLast`. -/
theorem homogenizeLast_def {n : ℕ} (d : ℕ) (H : MvPolynomial (Fin n) R) :
    homogenizeLast d H =
      ∑ j ∈ Finset.range (d + 1),
        homogeneousComponent j (rename Fin.castSucc H) * X (Fin.last n) ^ (d - j) := rfl

/-- For every `d : ℕ` and `H : MvPolynomial (Fin n) R`, `homogenizeLast d H` is homogeneous of
degree `d`. -/
theorem isHomogeneous_homogenizeLast {n : ℕ} (d : ℕ) (H : MvPolynomial (Fin n) R) :
    (homogenizeLast d H).IsHomogeneous d := by
  rw [homogenizeLast_def]
  refine IsHomogeneous.sum _ _ _ fun j hj ↦ ?_
  have hjd : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hmul := (homogeneousComponent_isHomogeneous j (rename Fin.castSucc H)).mul
    (isHomogeneous_X_pow (R := R) (Fin.last n) (d - j))
  rwa [Nat.add_sub_of_le hjd] at hmul

private lemma aeval_smul_of_isHomogeneous {S σ : Type*} [CommSemiring S] [Algebra R S]
    {p : MvPolynomial σ R} {j : ℕ} (hp : p.IsHomogeneous j) (t : S) (w : σ → S) :
    aeval (fun i ↦ t * w i) p = t ^ j * aeval w p := by
  rw [aeval_def, aeval_def, eval₂_eq, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  have hdeg : ∑ i ∈ e.support, e i = j := (hp.degree_eq_sum_deg_support he).symm
  calc
    algebraMap R S (p.coeff e) * ∏ i ∈ e.support, (t * w i) ^ e i
        = algebraMap R S (p.coeff e) *
            ((∏ i ∈ e.support, t ^ e i) * ∏ i ∈ e.support, w i ^ e i) := by
          simp_rw [mul_pow, Finset.prod_mul_distrib]
    _ = (∏ i ∈ e.support, t ^ e i) * (algebraMap R S (p.coeff e) * ∏ i ∈ e.support, w i ^ e i) := by
          ring
    _ = t ^ j * (algebraMap R S (p.coeff e) * ∏ i ∈ e.support, w i ^ e i) := by
          rw [Finset.prod_pow_eq_pow_sum, hdeg]

/-- **Division-free evaluation identity for `MvPolynomial.homogenizeLast`**: over any commutative
`R`-algebra `S`, if `H.totalDegree ≤ d`, then evaluating `homogenizeLast d H` at
`Fin.snoc (fun i ↦ t * w i) t` equals `t ^ d * aeval w H`. -/
theorem aeval_homogenizeLast_snoc_mul {S : Type*} [CommSemiring S] [Algebra R S] {n d : ℕ}
    {H : MvPolynomial (Fin n) R} (hH : H.totalDegree ≤ d) (w : Fin n → S) (t : S) :
    aeval (Fin.snoc (fun i ↦ t * w i) t) (homogenizeLast d H) = t ^ d * aeval w H := by
  rw [homogenizeLast_def, map_sum]
  have hterm : ∀ j ∈ Finset.range (d + 1),
      aeval (Fin.snoc (fun i ↦ t * w i) t)
        (homogeneousComponent j (rename Fin.castSucc H) * X (Fin.last n) ^ (d - j)) =
      t ^ d * aeval w (homogeneousComponent j H) := by
    intro j hj
    have hjd : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [map_mul, map_pow, aeval_X, Fin.snoc_last, ← rename_homogeneousComponent, aeval_rename]
    have hcomp : Fin.snoc (fun i ↦ t * w i) t ∘ Fin.castSucc = fun i ↦ t * w i := by
      ext i
      simp
    rw [hcomp, aeval_smul_of_isHomogeneous (homogeneousComponent_isHomogeneous j H) t w]
    calc
      t ^ j * aeval w (homogeneousComponent j H) * t ^ (d - j)
          = (t ^ j * t ^ (d - j)) * aeval w (homogeneousComponent j H) := by ring
      _ = t ^ d * aeval w (homogeneousComponent j H) := by
          rw [← pow_add, Nat.add_sub_of_le hjd]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← map_sum]
  have hsum : ∑ j ∈ Finset.range (d + 1), homogeneousComponent j H = H := by
    conv_rhs => rw [← sum_homogeneousComponent H]
    symm
    refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hH)) fun j _ hj ↦ ?_
    exact homogeneousComponent_eq_zero j H (Nat.lt_of_not_ge fun hle ↦
      hj (Finset.mem_range.mpr (Nat.lt_succ_of_le hle)))
  rw [hsum]

end CommSemiring

section Field

variable {K : Type*} [Field K]

/-- Over a field `K`, if `H : MvPolynomial (Fin n) K` has `H.totalDegree ≤ d` and takes no zero
values on `Fin n → K`, then its degree-`d` last-variable homogenization `homogenizeLast d H` is
quasi-anisotropic. -/
theorem isQuasiAnisotropic_homogenizeLast_of_forall_eval_ne_zero {n d : ℕ}
    {H : MvPolynomial (Fin n) K} (hH : H.totalDegree ≤ d) (hroot : ∀ a : Fin n → K, eval a H ≠ 0) :
    (homogenizeLast d H).IsQuasiAnisotropic := by
  intro b hb
  by_contra hlast
  let t : K := b (Fin.last n)
  let w : Fin n → K := fun i ↦ b (Fin.castSucc i) / t
  have hb_eq : b = Fin.snoc (fun i ↦ t * w i) t := by
    ext k
    refine Fin.lastCases ?_ (fun i ↦ ?_) k
    · simp [t]
    · simp only [Fin.snoc_castSucc, w]
      exact (mul_div_cancel₀ _ hlast).symm
  have hev : eval b (homogenizeLast d H) = t ^ d * eval w H := by
    rw [hb_eq, ← aeval_eq_eval, aeval_homogenizeLast_snoc_mul hH w t, aeval_eq_eval]
  rw [hev] at hb
  exact mul_ne_zero (pow_ne_zero d hlast) (hroot w) hb

end Field

end HomogenizeLast

/-! ### Laksov's $K$-Radical and $K$-Nullstellensatz -/

section LaksovNullstellensatz

section ArbitraryIndex

variable {K σ : Type*} [Field K]

/-- **Laksov's $K$-radical set** of an ideal `I` of `MvPolynomial σ K`: the set of polynomials
`f : MvPolynomial σ K` for which there exist `m, d : ℕ`, a degree-`d` homogeneous quasi-anisotropic
form `p : MvPolynomial (Fin (m + 1)) K`, and `g : Fin m → MvPolynomial σ K` with
`aeval (Fin.snoc g f) p ∈ I`. -/
def kRadicalSet (I : Ideal (MvPolynomial σ K)) : Set (MvPolynomial σ K) :=
  {f | ∃ (m : ℕ) (p : MvPolynomial (Fin (m + 1)) K) (d : ℕ) (g : Fin m → MvPolynomial σ K),
    p.IsHomogeneous d ∧ p.IsQuasiAnisotropic ∧ aeval (Fin.snoc g f) p ∈ I}

/-- Definitional formula for `MvPolynomial.kRadicalSet`. -/
theorem kRadicalSet_def (I : Ideal (MvPolynomial σ K)) :
    kRadicalSet I =
      {f | ∃ (m : ℕ) (p : MvPolynomial (Fin (m + 1)) K) (d : ℕ) (g : Fin m → MvPolynomial σ K),
        p.IsHomogeneous d ∧ p.IsQuasiAnisotropic ∧ aeval (Fin.snoc g f) p ∈ I} := rfl

@[simp, grind =]
theorem mem_kRadicalSet_iff {I : Ideal (MvPolynomial σ K)} {f : MvPolynomial σ K} :
    f ∈ kRadicalSet I ↔
      ∃ (m : ℕ) (p : MvPolynomial (Fin (m + 1)) K) (d : ℕ) (g : Fin m → MvPolynomial σ K),
        p.IsHomogeneous d ∧ p.IsQuasiAnisotropic ∧ aeval (Fin.snoc g f) p ∈ I := Iff.rfl

/-- Membership in `MvPolynomial.kRadicalSet I` is unchanged by requiring the witnessing homogeneous
quasi-anisotropic form to have positive degree `0 < d`. -/
theorem mem_kRadicalSet_iff_pos_deg {I : Ideal (MvPolynomial σ K)} {f : MvPolynomial σ K} :
    f ∈ kRadicalSet I ↔
      ∃ (m : ℕ) (p : MvPolynomial (Fin (m + 1)) K) (d : ℕ) (g : Fin m → MvPolynomial σ K),
        0 < d ∧ p.IsHomogeneous d ∧ p.IsQuasiAnisotropic ∧ aeval (Fin.snoc g f) p ∈ I := by
  refine ⟨?_, fun ⟨m, p, d, g, _, hhom, hqa, hmem⟩ ↦ ⟨m, p, d, g, hhom, hqa, hmem⟩⟩
  rintro ⟨m, p, d, g, hhom, hqa, hmem⟩
  refine ⟨m, X (Fin.last m) * p, d + 1, g, Nat.succ_pos d, ?_, ?_, ?_⟩
  · exact Nat.add_comm 1 d ▸ (isHomogeneous_X K (Fin.last m)).mul hhom
  · simpa only [pow_one] using hqa.X_last_pow_mul 1
  · rw [map_mul, aeval_X, Fin.snoc_last]
    exact I.mul_mem_left f hmem

/-- Every ideal `I` is contained in `MvPolynomial.kRadicalSet I`. -/
theorem subset_kRadicalSet (I : Ideal (MvPolynomial σ K)) :
    (I : Set (MvPolynomial σ K)) ⊆ kRadicalSet I := by
  intro f hf
  refine ⟨0, X (Fin.last 0), 1, Fin.elim0, isHomogeneous_X K (Fin.last 0),
    by simpa only [pow_one] using isQuasiAnisotropic_X_last_pow (R := K) (m := 0) (r := 1) le_rfl,
    ?_⟩
  simpa only [aeval_X, Fin.snoc_last] using SetLike.mem_coe.mp hf

/-- `MvPolynomial.kRadicalSet` is monotone with respect to ideal inclusion. -/
theorem kRadicalSet_mono {I J : Ideal (MvPolynomial σ K)} (hIJ : I ≤ J) :
    kRadicalSet I ⊆ kRadicalSet J :=
  fun _ ⟨m, p, d, g, hhom, hqa, hmem⟩ ↦ ⟨m, p, d, g, hhom, hqa, hIJ hmem⟩

/-- Every element of `MvPolynomial.kRadicalSet I` vanishes on `MvPolynomial.zeroLocus K I`. -/
theorem kRadicalSet_subset_vanishingIdeal_zeroLocus (I : Ideal (MvPolynomial σ K)) :
    kRadicalSet I ⊆ (vanishingIdeal K (zeroLocus K I) : Set (MvPolynomial σ K)) := by
  rintro f ⟨m, p, _, g, _, hqa, hmem⟩
  rw [SetLike.mem_coe, mem_vanishingIdeal_iff]
  intro x hx
  have hx0 : aeval x (aeval (Fin.snoc g f) p) = 0 := hx _ hmem
  rw [← AlgHom.comp_apply, comp_aeval] at hx0
  have hev : eval (fun k ↦ aeval x ((Fin.snoc g f : Fin (m + 1) → MvPolynomial σ K) k)) p = 0 := by
    simpa [aeval_eq_eval] using hx0
  simpa using hqa _ hev

end ArbitraryIndex

section FiniteIndex

variable {K σ : Type*} [Field K] [Finite σ]

/-- **Laksov's $K$-Nullstellensatz** (set form): over any field `K` (finite or infinite,
algebraically closed or not) and any finite variable index type `σ`, the vanishing ideal of
`MvPolynomial.zeroLocus K I` coincides as a set with `MvPolynomial.kRadicalSet I`. -/
theorem vanishingIdeal_zeroLocus_eq_kRadicalSet (I : Ideal (MvPolynomial σ K)) :
    (vanishingIdeal K (zeroLocus K I) : Set (MvPolynomial σ K)) = kRadicalSet I := by
  refine Set.Subset.antisymm ?_ (kRadicalSet_subset_vanishingIdeal_zeroLocus I)
  intro f hf
  by_cases hAlg : IsAlgClosed K
  · have hrad : f ∈ I.radical := by
      rwa [← vanishingIdeal_zeroLocus_eq_radical (K := K)]
    obtain ⟨r, hr⟩ := hrad
    rcases eq_or_ne r 0 with rfl | hr0
    · rw [pow_zero] at hr
      refine ⟨0, X (Fin.last 0), 1, Fin.elim0, isHomogeneous_X K (Fin.last 0),
        by simpa only [pow_one] using
          isQuasiAnisotropic_X_last_pow (R := K) (m := 0) (r := 1) le_rfl,
        ?_⟩
      simpa only [aeval_X, Fin.snoc_last, mul_one] using I.mul_mem_left f hr
    · refine ⟨0, X (Fin.last 0) ^ r, r, Fin.elim0, isHomogeneous_X_pow (R := K) (Fin.last 0) r,
        isQuasiAnisotropic_X_last_pow (R := K) (m := 0) (Nat.one_le_iff_ne_zero.mpr hr0), ?_⟩
      simpa only [map_pow, aeval_X, Fin.snoc_last] using hr
  · have hemp : zeroLocus K (rabinowitschIdeal I f) = ∅ :=
      zeroLocus_rabinowitschIdeal_eq_empty_iff_mem_vanishingIdeal.mpr hf
    obtain ⟨H, hHI, hH_zero⟩ :=
      exists_mem_eval_eq_zero_iff_mem_zeroLocus_of_not_isAlgClosed hAlg (rabinowitschIdeal I f)
    have hH_ne : ∀ a : Option σ → K, eval a H ≠ 0 := fun a ha ↦ by
      have ha' := (hH_zero a).mp ha
      rw [hemp] at ha'
      exact ha'
    cases nonempty_fintype (Option σ)
    let n : ℕ := Fintype.card (Option σ)
    let e : Option σ ≃ Fin n := Fintype.equivFin (Option σ)
    let H' : MvPolynomial (Fin n) K := rename e H
    let d : ℕ := H'.totalDegree
    let P : MvPolynomial (Fin (n + 1)) K := homogenizeLast d H'
    have hH'_ne : ∀ a : Fin n → K, eval a H' ≠ 0 := fun a ha ↦ by
      rw [eval_rename] at ha
      exact hH_ne (a ∘ e) ha
    have hP_hom : P.IsHomogeneous d := isHomogeneous_homogenizeLast d H'
    have hP_qa : P.IsQuasiAnisotropic :=
      isQuasiAnisotropic_homogenizeLast_of_forall_eval_ne_zero le_rfl hH'_ne
    let g : Fin n → MvPolynomial σ K := fun i ↦
      match e.symm i with
      | some s => X s * f
      | none => 1
    let B := MvPolynomial σ K ⧸ I
    let fbar : B := Ideal.Quotient.mk I f
    let L := Localization.Away fbar
    let π : MvPolynomial σ K →ₐ[K] L := (IsScalarTower.toAlgHom K B L).comp (Ideal.Quotient.mkₐ K I)
    have hπf_unit : IsUnit (π f) := by
      change IsUnit (algebraMap B L fbar)
      exact IsLocalization.Away.algebraMap_isUnit fbar
    obtain ⟨u, hu⟩ := hπf_unit
    let v : Option σ → L := fun o ↦
      match o with
      | some s => π (X s)
      | none => (u⁻¹ : Lˣ)
    have hv_mul : ∀ i : Fin n, π (g i) = π f * v (e.symm i) := by
      intro i
      dsimp only [g, v]
      cases e.symm i with
      | some s => rw [map_mul, mul_comm]
      | none => rw [map_one, ← hu, Units.mul_inv]
    have hH_van : aeval v H = 0 := by
      have hker : rabinowitschIdeal I f ≤ RingHom.ker (aeval v).toRingHom := by
        rw [rabinowitschIdeal_def, sup_le_iff]
        refine ⟨(Ideal.map_le_iff_le_comap).mpr fun p hp ↦ ?_,
          (Ideal.span_singleton_le_iff_mem _).mpr ?_⟩
        · change aeval v (rename Option.some p) = 0
          rw [aeval_rename]
          have hcomp : aeval (v ∘ Option.some) = π := by
            ext s
            simp [v]
          rw [hcomp]
          change algebraMap B L (Ideal.Quotient.mk I p) = 0
          rw [Ideal.Quotient.eq_zero_iff_mem.mpr hp, map_zero]
        · change aeval v (rabinowitschPoly f) = 0
          rw [aeval_rabinowitschPoly]
          have hcomp : aeval (v ∘ Option.some) = π := by
            ext s
            simp [v]
          rw [hcomp]
          change 1 - (u⁻¹ : Lˣ) * π f = 0
          rw [← hu, Units.inv_mul, sub_self]
      exact hker hHI
    have hπP_zero : π (aeval (Fin.snoc g f) P) = 0 := by
      rw [← AlgHom.comp_apply, comp_aeval]
      have harg : (fun k ↦ π ((Fin.snoc g f : Fin (n + 1) → MvPolynomial σ K) k)) =
          Fin.snoc (fun i ↦ π f * v (e.symm i)) (π f) := by
        ext k
        refine Fin.lastCases ?_ (fun i ↦ ?_) k
        · simp
        · simpa using hv_mul i
      rw [harg, aeval_homogenizeLast_snoc_mul le_rfl (fun i ↦ v (e.symm i)) (π f)]
      have hH'_eval : aeval (fun i ↦ v (e.symm i)) H' = aeval v H := by
        dsimp only [H']
        rw [aeval_rename]
        congr 1
        ext o
        simp
      rw [hH'_eval, hH_van, mul_zero]
    have hloc0 : algebraMap B L (Ideal.Quotient.mk I (aeval (Fin.snoc g f) P)) = 0 := hπP_zero
    rw [IsLocalization.map_eq_zero_iff (Submonoid.powers fbar) L] at hloc0
    obtain ⟨⟨_, r, rfl⟩, hr⟩ := hloc0
    have hmem : f ^ r * aeval (Fin.snoc g f) P ∈ I := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_mul, map_pow]
      exact hr
    refine ⟨n, X (Fin.last n) ^ r * P, d + r, g, ?_, hP_qa.X_last_pow_mul r, ?_⟩
    · exact Nat.add_comm r d ▸ (isHomogeneous_X_pow (R := K) (Fin.last n) r).mul hP_hom
    · rw [map_mul, map_pow, aeval_X, Fin.snoc_last]
      exact hmem

/-- **Laksov's $K$-radical ideal** of `I : Ideal (MvPolynomial σ K)` (for a field `K` and finite
variable index type `σ`), whose carrier is `MvPolynomial.kRadicalSet I` and which coincides with
`MvPolynomial.vanishingIdeal K (MvPolynomial.zeroLocus K I)`. -/
noncomputable def kRadical (I : Ideal (MvPolynomial σ K)) : Ideal (MvPolynomial σ K) where
  carrier := kRadicalSet I
  zero_mem' := by
    rw [← vanishingIdeal_zeroLocus_eq_kRadicalSet]
    exact zero_mem _
  add_mem' {a b} ha hb := by
    rw [← vanishingIdeal_zeroLocus_eq_kRadicalSet] at ha hb ⊢
    exact add_mem ha hb
  smul_mem' c {x} hx := by
    rw [← vanishingIdeal_zeroLocus_eq_kRadicalSet] at hx ⊢
    exact Ideal.mul_mem_left _ c hx

/-- Carrier formula for `MvPolynomial.kRadical`. -/
theorem coe_kRadical (I : Ideal (MvPolynomial σ K)) :
    (kRadical I : Set (MvPolynomial σ K)) = kRadicalSet I := rfl

@[simp, grind =]
theorem mem_kRadical_iff {I : Ideal (MvPolynomial σ K)} {f : MvPolynomial σ K} :
    f ∈ kRadical I ↔
      ∃ (m : ℕ) (p : MvPolynomial (Fin (m + 1)) K) (d : ℕ) (g : Fin m → MvPolynomial σ K),
        p.IsHomogeneous d ∧ p.IsQuasiAnisotropic ∧ aeval (Fin.snoc g f) p ∈ I := Iff.rfl

/-- **Laksov's $K$-Nullstellensatz**: over any field `K` and finite variable index type `σ`, the
vanishing ideal of `MvPolynomial.zeroLocus K I` equals `MvPolynomial.kRadical I`. -/
theorem vanishingIdeal_zeroLocus_eq_kRadical (I : Ideal (MvPolynomial σ K)) :
    vanishingIdeal K (zeroLocus K I) = kRadical I :=
  SetLike.coe_injective (vanishingIdeal_zeroLocus_eq_kRadicalSet I)

/-- Every ideal `I` is contained in `MvPolynomial.kRadical I`. -/
theorem le_kRadical (I : Ideal (MvPolynomial σ K)) : I ≤ kRadical I :=
  subset_kRadicalSet I

/-- Monotonicity of `MvPolynomial.kRadical`. -/
theorem kRadical_mono {I J : Ideal (MvPolynomial σ K)} (hIJ : I ≤ J) :
    kRadical I ≤ kRadical J :=
  kRadicalSet_mono hIJ

/-- The classical nilradical `I.radical` is contained in `MvPolynomial.kRadical I`. -/
theorem radical_le_kRadical (I : Ideal (MvPolynomial σ K)) : I.radical ≤ kRadical I :=
  vanishingIdeal_zeroLocus_eq_kRadical I ▸ radical_le_vanishingIdeal_zeroLocus I

/-- Passing from `I` to `MvPolynomial.kRadical I` leaves `MvPolynomial.zeroLocus K` unchanged. -/
@[simp]
theorem zeroLocus_kRadical (I : Ideal (MvPolynomial σ K)) :
    zeroLocus K (kRadical I) = zeroLocus K I := by
  rw [← vanishingIdeal_zeroLocus_eq_kRadical, zeroLocus_vanishingIdeal_zeroLocus]

/-- Idempotence of `MvPolynomial.kRadical`. -/
@[simp]
theorem kRadical_idem (I : Ideal (MvPolynomial σ K)) :
    kRadical (kRadical I) = kRadical I := by
  rw [← vanishingIdeal_zeroLocus_eq_kRadical, zeroLocus_kRadical,
    vanishingIdeal_zeroLocus_eq_kRadical]

/-- Over an algebraically closed field `K` with `[Finite σ]`, Laksov's $K$-radical coincides with
the classical radical `I.radical`. -/
theorem kRadical_eq_radical_of_isAlgClosed [IsAlgClosed K] (I : Ideal (MvPolynomial σ K)) :
    kRadical I = I.radical := by
  rw [← vanishingIdeal_zeroLocus_eq_kRadical, vanishingIdeal_zeroLocus_eq_radical]

/-- Over an ordered real closed field `K` with `[Finite σ]`, Laksov's $K$-radical coincides with
the real radical `I.realRadical`. -/
theorem kRadical_eq_realRadical_of_isRealClosed [LinearOrder K] [IsStrictOrderedRing K]
    [IsRealClosed K] (I : Ideal (MvPolynomial σ K)) :
    kRadical I = I.realRadical := by
  rw [← vanishingIdeal_zeroLocus_eq_kRadical, vanishingIdeal_zeroLocus_eq_realRadical]

end FiniteIndex

end LaksovNullstellensatz

/-! ### Adkins–Gianni–Tognoli $K$-Radical Ideals -/

section KRadicalIdeals

section ArbitraryIndex

variable {K σ : Type*} [Field K]

/-- An ideal `I : Ideal (MvPolynomial σ K)` is **$K$-radical** (in the sense of
Adkins–Gianni–Tognoli) if it equals the vanishing ideal of its $K$-rational affine zero locus:
`vanishingIdeal K (zeroLocus K I) = I`. -/
def IsKRadical (I : Ideal (MvPolynomial σ K)) : Prop :=
  vanishingIdeal K (zeroLocus K I) = I

/-- Definitional equality for `MvPolynomial.IsKRadical`. -/
theorem isKRadical_def (I : Ideal (MvPolynomial σ K)) :
    IsKRadical I = (vanishingIdeal K (zeroLocus K I) = I) := rfl

@[simp, grind =]
theorem isKRadical_iff {I : Ideal (MvPolynomial σ K)} :
    IsKRadical I ↔ vanishingIdeal K (zeroLocus K I) = I := Iff.rfl

/-- Every $K$-radical ideal is radical in the classical sense. -/
theorem IsKRadical.isRadical {I : Ideal (MvPolynomial σ K)} (hI : IsKRadical I) : I.IsRadical :=
  hI ▸ vanishingIdeal_isRadical (zeroLocus K I)

/-- For every subset `U : Set (σ → K)`, its vanishing ideal `vanishingIdeal K U` is $K$-radical. -/
theorem isKRadical_vanishingIdeal (U : Set (σ → K)) : IsKRadical (vanishingIdeal K U) := by
  rw [isKRadical_iff]
  refine le_antisymm ?_ (le_vanishingIdeal_zeroLocus _)
  exact vanishingIdeal_anti_mono (zeroLocus_vanishingIdeal_le U)

/-- Variable-renaming equivalence invariance of `MvPolynomial.IsKRadical`. -/
theorem isKRadical_map_renameEquiv_iff {τ : Type*} (e : σ ≃ τ) (I : Ideal (MvPolynomial σ K)) :
    IsKRadical (I.map (renameEquiv K e).toRingHom) ↔ IsKRadical I := by
  let Φ := renameEquiv K e
  have hvan : vanishingIdeal K (zeroLocus K (I.map Φ.toRingHom)) =
      (vanishingIdeal K (zeroLocus K I)).map Φ.toRingHom := by
    ext q
    rw [Ideal.mem_map_iff_of_surjective Φ.toRingHom Φ.surjective]
    refine ⟨fun hq ↦ ⟨Φ.symm q, ?_, Φ.apply_symm_apply q⟩, ?_⟩
    · rw [mem_vanishingIdeal_iff]
      intro y hy
      have hy' : affineCoordAlgEquiv K Φ.symm y ∈ zeroLocus K (I.map Φ.toRingHom) := by
        rw [zeroLocus_map_algEquiv_eq_image Φ I]
        exact ⟨y, hy, rfl⟩
      have h0 := hq _ hy'
      simpa only [← aeval_affineCoordAlgEquiv Φ.symm y q, affineCoordAlgEquiv_symm] using h0
    · rintro ⟨p, hp, rfl⟩
      rw [mem_vanishingIdeal_iff]
      intro x hx
      rw [zeroLocus_map_algEquiv_eq_preimage Φ I, Set.mem_preimage] at hx
      change aeval x (Φ p) = 0
      rw [← aeval_affineCoordAlgEquiv Φ x p]
      exact hp _ hx
  rw [isKRadical_iff, isKRadical_iff, hvan]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
  have h' := congrArg (Ideal.comap Φ.toRingHom) h
  simpa only [Φ, Ideal.comap_map_of_bijective (renameEquiv K e).toRingHom
    (renameEquiv K e).bijective] using h'

end ArbitraryIndex

section FiniteIndex

variable {K σ : Type*} [Field K] [Finite σ]

/-- Over any field `K` and finite variable set `σ`, an ideal `I` of `MvPolynomial σ K` is
$K$-radical if and only if `kRadical I = I`. -/
theorem isKRadical_iff_kRadical_eq_self {I : Ideal (MvPolynomial σ K)} :
    IsKRadical I ↔ kRadical I = I := by
  rw [isKRadical_iff, vanishingIdeal_zeroLocus_eq_kRadical]

/-- For every ideal `I : Ideal (MvPolynomial σ K)` with `[Finite σ]`, `kRadical I` is $K$-radical.
-/
theorem isKRadical_kRadical (I : Ideal (MvPolynomial σ K)) : IsKRadical (kRadical I) :=
  isKRadical_iff_kRadical_eq_self.mpr (kRadical_idem I)

/-- Over an algebraically closed field `K` and finite variable set `σ`, `MvPolynomial.IsKRadical`
coincides with `Ideal.IsRadical`. -/
theorem isKRadical_iff_isRadical_of_isAlgClosed [IsAlgClosed K] {I : Ideal (MvPolynomial σ K)} :
    IsKRadical I ↔ I.IsRadical := by
  rw [isKRadical_iff_kRadical_eq_self, kRadical_eq_radical_of_isAlgClosed, Ideal.radical_eq_iff]

/-- Over an ordered real closed field `K` and finite variable set `σ`, `MvPolynomial.IsKRadical`
coincides with `Ideal.IsReal`. -/
theorem isKRadical_iff_isReal_of_isRealClosed [LinearOrder K] [IsStrictOrderedRing K]
    [IsRealClosed K] {I : Ideal (MvPolynomial σ K)} :
    IsKRadical I ↔ I.IsReal := by
  rw [isKRadical_iff_kRadical_eq_self, kRadical_eq_realRadical_of_isRealClosed,
    Ideal.isReal_iff_realRadical_eq_self]

end FiniteIndex

end KRadicalIdeals

/-! ### Positive and Negative Witnesses -/

section Witnesses

/-- Over `ℝ`, the quartic form `X 0 ^ 2 * X 1 ^ 2 + X 2 ^ 4 : MvPolynomial (Fin 3) ℝ` is
homogeneous of degree `4` and quasi-anisotropic, yet not anisotropic (it vanishes at `![1, 0, 0]`).
-/
theorem isQuasiAnisotropic_not_isAnisotropic_real_fin_three :
    (X 0 ^ 2 * X 1 ^ 2 + X 2 ^ 4 : MvPolynomial (Fin 3) ℝ).IsHomogeneous 4 ∧
      (X 0 ^ 2 * X 1 ^ 2 + X 2 ^ 4 : MvPolynomial (Fin 3) ℝ).IsQuasiAnisotropic ∧
      ¬ (X 0 ^ 2 * X 1 ^ 2 + X 2 ^ 4 : MvPolynomial (Fin 3) ℝ).IsAnisotropic := by
  refine ⟨?_, ?_, ?_⟩
  · refine IsHomogeneous.add ?_ (isHomogeneous_X_pow (R := ℝ) (2 : Fin 3) 4)
    exact (isHomogeneous_X_pow (R := ℝ) (0 : Fin 3) 2).mul
      (isHomogeneous_X_pow (R := ℝ) (1 : Fin 3) 2)
  · intro b hb
    simp only [map_add, map_mul, map_pow, eval_X] at hb
    have hnonneg₁ : 0 ≤ b 0 ^ 2 * b 1 ^ 2 := mul_nonneg (sq_nonneg _) (sq_nonneg _)
    have hnonneg₂ : 0 ≤ b 2 ^ 4 := by positivity
    have h2 : b 2 ^ 4 = 0 := by linarith
    exact (pow_eq_zero_iff (by norm_num : 4 ≠ 0)).mp h2
  · intro hAnis
    have h0 : eval ![1, 0, 0] (X 0 ^ 2 * X 1 ^ 2 + X 2 ^ 4 : MvPolynomial (Fin 3) ℝ) = 0 := by
      simp
    have h1 := congr_fun (hAnis.eq_zero_of_eval_eq_zero h0) 0
    simp at h1

/-- Over `ℚ`, the principal ideal `Ideal.span {X 0 ^ 2 - 2}` in `MvPolynomial (Fin 1) ℚ` is
radical (`Ideal.IsRadical`), yet not `ℚ`-radical: its `ℚ`-radical is `⊤` (witnessed by the
homogeneous quasi-anisotropic quadratic form `X 0 ^ 2 - 2 * X 1 ^ 2`). -/
theorem kRadical_span_X_sq_sub_two_eq_top_rat :
    (Ideal.span ({X 0 ^ 2 - 2} : Set (MvPolynomial (Fin 1) ℚ))).IsRadical ∧
      kRadical (Ideal.span ({X 0 ^ 2 - 2} : Set (MvPolynomial (Fin 1) ℚ))) = ⊤ ∧
      ¬ IsKRadical (Ideal.span ({X 0 ^ 2 - 2} : Set (MvPolynomial (Fin 1) ℚ))) := by
  let I : Ideal (MvPolynomial (Fin 1) ℚ) := Ideal.span {X 0 ^ 2 - 2}
  change I.IsRadical ∧ kRadical I = ⊤ ∧ ¬ IsKRadical I
  have hnot_sqrt2 : ∀ q : ℚ, q ^ 2 ≠ 2 := by
    intro q hq
    have h2 : q.num.natAbs ^ 2 = 2 * q.den ^ 2 := by
      have hden : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
      have hq' : (q.num : ℚ) ^ 2 = 2 * (q.den : ℚ) ^ 2 := by
        have hnd : (q.num : ℚ) = q * (q.den : ℚ) := by
          rw [← Rat.mul_den_eq_num]
        rw [hnd, mul_pow, hq]
      have hzi : (q.num : ℤ) ^ 2 = 2 * (q.den : ℤ) ^ 2 := by exact_mod_cast hq'
      have hnat : ((q.num.natAbs ^ 2 : ℕ) : ℤ) = ((2 * q.den ^ 2 : ℕ) : ℤ) := by
        push_cast
        rw [sq_abs]
        exact hzi
      exact_mod_cast hnat
    have hdvd_num : 2 ∣ q.num.natAbs :=
      Nat.prime_two.dvd_of_dvd_pow ⟨q.den ^ 2, h2⟩
    have ⟨k, hk⟩ := hdvd_num
    have hdvd_den : 2 ∣ q.den := by
      have hk2 : q.den ^ 2 = 2 * k ^ 2 := by
        rw [hk] at h2
        linarith
      exact Nat.prime_two.dvd_of_dvd_pow ⟨k ^ 2, hk2⟩
    have h2_dvd_gcd : 2 ∣ Nat.gcd q.num.natAbs q.den := Nat.dvd_gcd hdvd_num hdvd_den
    rw [q.reduced] at h2_dvd_gcd
    omega
  have hirr : Irreducible (Polynomial.X ^ 2 - Polynomial.C (2 : ℚ) : Polynomial ℚ) := by
    refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot ?_ ?_
    · rw [Polynomial.natDegree_X_pow_sub_C]
      simp
    · intro q hq
      simp only [Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_C, sub_eq_zero] at hq
      exact hnot_sqrt2 q hq
  let e : MvPolynomial (Fin 1) ℚ ≃ₐ[ℚ] Polynomial ℚ := uniqueAlgEquiv ℚ (Fin 1)
  have he_gen : e (X 0 ^ 2 - 2) = Polynomial.X ^ 2 - Polynomial.C 2 := by
    rw [map_sub, map_pow, map_ofNat]
    simp [e, uniqueAlgEquiv, map_ofNat]
  have hI_prime : I.IsPrime := by
    have hprime_poly : Prime (Polynomial.X ^ 2 - Polynomial.C (2 : ℚ) : Polynomial ℚ) :=
      hirr.prime
    have hprime_mv : Prime (X 0 ^ 2 - 2 : MvPolynomial (Fin 1) ℚ) := by
      have he_symm : e.symm (Polynomial.X ^ 2 - Polynomial.C 2) = (X 0 ^ 2 - 2) := by
        rw [← he_gen, e.symm_apply_apply]
      rw [← he_symm]
      exact (MulEquiv.prime_iff e.symm).mpr hprime_poly
    exact (Ideal.span_singleton_prime hprime_mv.ne_zero).mpr hprime_mv
  have hI_rad : I.IsRadical := hI_prime.isRadical
  have hkRad_top : kRadical I = ⊤ := by
    rw [Ideal.eq_top_iff_one, mem_kRadical_iff]
    refine ⟨1, X 0 ^ 2 - C 2 * X 1 ^ 2, 2, fun _ ↦ X 0, ?_, ?_, ?_⟩
    · exact (isHomogeneous_X_pow (R := ℚ) (0 : Fin 2) 2).sub
        ((isHomogeneous_X_pow (R := ℚ) (1 : Fin 2) 2).C_mul 2)
    · intro b hb
      simp only [map_sub, map_mul, map_pow, eval_X, eval_C, sub_eq_zero] at hb
      by_contra h1
      have h1' : b 1 ≠ 0 := h1
      have hq : (b 0 / b 1) ^ 2 = 2 := by
        rw [div_pow, div_eq_iff (pow_ne_zero 2 h1')]
        exact hb
      exact hnot_sqrt2 (b 0 / b 1) hq
    · have hev : aeval (Fin.snoc (fun _ : Fin 1 ↦ (X 0 : MvPolynomial (Fin 1) ℚ)) 1)
          (X 0 ^ 2 - C 2 * X 1 ^ 2 : MvPolynomial (Fin 2) ℚ) = X 0 ^ 2 - 2 := by
        simp [Fin.snoc, map_ofNat]
      rw [hev]
      exact Ideal.mem_span_singleton_self _
  have hnot_kRad : ¬ IsKRadical I := by
    rw [isKRadical_iff_kRadical_eq_self, hkRad_top]
    exact fun htop ↦ hI_prime.ne_top htop.symm
  exact ⟨hI_rad, hkRad_top, hnot_kRad⟩

end Witnesses

end MvPolynomial
