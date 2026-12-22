module

public import PaperLib.Combinatorics.SpectralGraph.UniformMixing
public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.Analysis.Fourier.ZMod

import PaperLib.Analysis.Fourier.PrimeUncertainty

/-!
# Fourier Principal Minors, Self-Disjoint Supports, and Cyclic Roots

Across harmonic analysis on finite abelian groups, spectral graph theory, and complex Hadamard
matrix theory, squarefree moduli govern three closely connected problems over $\mathbb{C}$:

1. **Björck's cyclic $n$-roots and the Björck–Saffari conjecture**
   (`Matrix.BjorckSaffariConjectureAt`, `Matrix.BjorckSaffariConjecture`): finiteness of the
   solution set of Björck's cyclic polynomial system (`Matrix.IsCyclicRoot n`) if and only if $n$
   is squarefree, proved unconditionally here under standard Lean axioms for $n = 0, 1, 2$ via
   explicit root classifications (`Matrix.isCyclicRoot_one_iff`, `Matrix.isCyclicRoot_two_iff`,
   `Matrix.setOf_isCyclicRoot_one`, `Matrix.setOf_isCyclicRoot_two`,
   `Matrix.ncard_setOf_isCyclicRoot_two`, `Matrix.bjorckSaffariConjectureAt_one`,
   `Matrix.bjorckSaffariConjectureAt_two`).
2. **Principal minors of cyclic Fourier matrices**
   (`ZMod.stdAddCharPrincipalSubmatrix`, `ZMod.FourierPrincipalMinorConjectureAt`,
   `ZMod.FourierPrincipalMinorConjecture`): non-vanishing of all principal minors of the standard
   additive character matrix $(\mathrm{stdAddChar}(j k))_{j, k \in \mathbb{Z}/n\mathbb{Z}}$ for
   squarefree $n$, equivalence between unrestricted and nonempty principal-minor formulations
   (`ZMod.fourierPrincipalMinorConjectureAt_iff_nonempty`), exact equivalence with the
   non-existence of non-zero signals having self-disjoint positive-phase or negative-phase Fourier
   support (`ZMod.forall_det_stdAddCharPrincipalSubmatrix_ne_zero_iff`,
   `ZMod.forall_det_stdAddCharPrincipalSubmatrix_ne_zero_iff_dft`), unconditional validity for
   $n = 1$ and all primes $p$ via Chebotarev's theorem
   (`ZMod.fourierPrincipalMinorConjectureAt_one`,
   `ZMod.fourierPrincipalMinorConjectureAt_of_prime`), and the sharpness counterexample on
   $\mathbb{Z}/4\mathbb{Z}$ (`ZMod.exists_det_stdAddCharPrincipalSubmatrix_eq_zero_four`).
3. **Product-of-cyclics character sums and finite abelian disjoint Fourier supports**
   (`ZMod.prodCharSum`, `ZMod.AbelianDisjointFourierSupportConjectureFor`,
   `ZMod.AbelianDisjointFourierSupportConjecture`): $\mathbb{C}$-linearity on
   $G = \prod_{k=0}^{d-1} \mathbb{Z}/n_k\mathbb{Z}$, direct-factor zero-extension of self-disjoint
   signals from any coordinate factor (`ZMod.exists_disjoint_support_prodCharSum_of_coord`), the
   square-divisor two-impulse construction $\delta_0 - \delta_{n/p}$ whenever $p \ge 2$ satisfies
   $p^2 \mid n$ (`ZMod.exists_disjoint_support_charSum_of_sq_dvd`), unconditional existence of
   self-disjoint signals whenever some factor modulus is non-squarefree
   (`ZMod.exists_disjoint_support_prodCharSum_of_not_squarefree_coord`), equivalence of the
   single-factor abelian conjecture with the cyclic Fourier principal minor conjecture
   (`ZMod.abelianDisjointFourierSupportConjectureFor_fin_one_iff`), and unconditional proofs for
   $d = 0$, $\mathbb{Z}/1\mathbb{Z}$, $\mathbb{Z}/p\mathbb{Z}$ ($p$ prime), and
   $\mathbb{Z}/4\mathbb{Z}$.

## Main declarations

* `Matrix.BjorckSaffariConjectureAt`, `Matrix.BjorckSaffariConjecture`,
  `Matrix.bjorckSaffariConjectureAt_one`, `Matrix.bjorckSaffariConjectureAt_two`: Björck–Saffari
  cyclic $n$-roots conjecture and unconditional low-order proofs under standard Lean axioms.
* `ZMod.stdAddCharPrincipalSubmatrix`, `ZMod.FourierPrincipalMinorConjectureAt`,
  `ZMod.FourierPrincipalMinorConjecture`, `ZMod.fourierPrincipalMinorConjectureAt_iff_nonempty`:
  principal submatrices of $(\mathrm{stdAddChar}(j k))_{j, k \in \mathbb{Z}/n\mathbb{Z}}$ and the
  Fourier principal minor conjecture.
* `ZMod.forall_det_stdAddCharPrincipalSubmatrix_ne_zero_iff`,
  `ZMod.forall_det_stdAddCharPrincipalSubmatrix_ne_zero_iff_dft`: equivalence between non-vanishing
  of all principal minors and absence of non-zero signals with self-disjoint Fourier support.
* `ZMod.fourierPrincipalMinorConjectureAt_one`, `ZMod.fourierPrincipalMinorConjectureAt_of_prime`,
  `ZMod.exists_det_stdAddCharPrincipalSubmatrix_eq_zero_four`: unconditional validity at $n = 1$ and
  primes $p$, and composite failure at $n = 4$.
* `ZMod.prodCharSum`, `ZMod.AbelianDisjointFourierSupportConjectureFor`,
  `ZMod.AbelianDisjointFourierSupportConjecture`,
  `ZMod.exists_disjoint_support_prodCharSum_of_coord`,
  `ZMod.exists_disjoint_support_charSum_of_sq_dvd`,
  `ZMod.exists_disjoint_support_prodCharSum_of_not_squarefree_coord`,
  `ZMod.abelianDisjointFourierSupportConjectureFor_fin_one_iff`,
  `ZMod.abelianDisjointFourierSupportConjectureFor_fin_zero`,
  `ZMod.abelianDisjointFourierSupportConjectureFor_fin_one_one`,
  `ZMod.abelianDisjointFourierSupportConjectureFor_fin_one_prime`,
  `ZMod.abelianDisjointFourierSupportConjectureFor_fin_one_four`: product-of-cyclics character sum,
  finite abelian disjoint Fourier support conjecture, coordinate lifting, square-divisor witnesses,
  and unconditional base cases under standard Lean axioms.

## References

* R. J. Evans and I. M. Isaacs, *Generalized Vandermonde determinants and roots of unity of prime
  order*, Proc. Amer. Math. Soc. **58** (1976), 51–54.
* G. Björck, *Functions of modulus 1 on $\mathbb{Z}_n$ whose Fourier transforms have constant
  modulus, and cyclic $n$-roots*, Recent Advances in Fourier Analysis and Its Applications,
  Springer, 1990, 131–140.
* G. Björck and R. Fröberg, *A faster way to count the solutions of inhomogeneous systems of
  algebraic equations, with applications to cyclic $n$-roots*, J. Symbolic Comput. **12** (1991),
  329–336.
* G. Björck and B. Saffari, *New classes of finite unimodular sequences with unimodular Fourier
  transforms. Circulant Hadamard matrices with complex entries*, C. R. Acad. Sci. Paris Sér. I
  Math. **320** (1995), 319–324.
* J. C. Lagarias and Y. Wang, *Spectral sets and factorizations of finite abelian groups*,
  J. Funct. Anal. **145** (1997), 73–98.
* A. Terras, *Fourier Analysis on Finite Groups and Applications*, Cambridge University Press, 1999.
* W. Tadej and K. Życzkowski, *A concise guide to complex Hadamard matrices*, Open Syst. Inf. Dyn.
  **13** (2006), 133–177.
* S. Ghobber and P. Jaming, *On uncertainty principles in the finite dimensional setting*,
  Linear Algebra Appl. **435** (2011), 751–768.
* J. J. Benedetto, K. Cordwell, and M. Magsino, *CAZAC sequences and Haagerup's characterization
  of cyclic $N$-roots*, New Trends in Applied Harmonic Analysis, Vol. 2, Springer, 2019, 1–43.
-/

public section

open scoped BigOperators ComplexConjugate Matrix ZMod

namespace Matrix

/-! ### 1. Björck's Cyclic `n`-Roots and the Björck–Saffari Conjecture -/

section BjorckSaffari

/-- **Björck–Saffari conjecture at order `n`** (G. Björck and B. Saffari, *New classes of finite
unimodular sequences with unimodular Fourier transforms. Circulant Hadamard matrices with complex
entries*, C. R. Acad. Sci. Paris Sér. I Math. 320 (1995), 319–324): the set of cyclic
`n`-roots in `Fin n → ℂ` (`Matrix.IsCyclicRoot n`) is finite if and only if `n` is
squarefree. -/
def BjorckSaffariConjectureAt (n : ℕ) : Prop :=
  {z : Fin n → ℂ | Matrix.IsCyclicRoot n z}.Finite ↔ Squarefree n

/-- Definitional expansion of `Matrix.BjorckSaffariConjectureAt`. -/
theorem bjorckSaffariConjectureAt_def (n : ℕ) :
    BjorckSaffariConjectureAt n =
      ({z : Fin n → ℂ | Matrix.IsCyclicRoot n z}.Finite ↔ Squarefree n) := by
  rfl

/-- Unfolding equivalence for `Matrix.BjorckSaffariConjectureAt`. -/
@[simp, grind =]
theorem bjorckSaffariConjectureAt_iff {n : ℕ} :
    BjorckSaffariConjectureAt n ↔
      ({z : Fin n → ℂ | Matrix.IsCyclicRoot n z}.Finite ↔ Squarefree n) := by
  rfl

/-- **Björck–Saffari conjecture** (G. Björck and B. Saffari, *New classes of finite unimodular
sequences with unimodular Fourier transforms. Circulant Hadamard matrices with complex entries*,
C. R. Acad. Sci. Paris Sér. I Math. 320 (1995), 319–324): for every integer `n ≥ 1`, the set of
cyclic `n`-roots in `Fin n → ℂ` is finite if and only if `n` is squarefree. -/
def BjorckSaffariConjecture : Prop :=
  ∀ n : ℕ, 1 ≤ n → BjorckSaffariConjectureAt n

/-- Definitional expansion of `Matrix.BjorckSaffariConjecture`. -/
theorem bjorckSaffariConjecture_def :
    BjorckSaffariConjecture = ∀ n : ℕ, 1 ≤ n → BjorckSaffariConjectureAt n := by
  rfl

/-- Unfolding equivalence for `Matrix.BjorckSaffariConjecture`. -/
@[grind =]
theorem bjorckSaffariConjecture_iff :
    BjorckSaffariConjecture ↔ ∀ n : ℕ, 1 ≤ n → BjorckSaffariConjectureAt n := by
  rfl

/-- No tuple satisfies `Matrix.IsCyclicRoot 0` because positivity `0 < n` is part of the defining
predicate. -/
theorem not_isCyclicRoot_zero (z : Fin 0 → ℂ) : ¬ Matrix.IsCyclicRoot 0 z := by
  simp [Matrix.isCyclicRoot_iff]

/-- At `n = 0`, `Matrix.BjorckSaffariConjectureAt 0` is false because `Fin 0 → ℂ` is a
subsingleton (hence `{z | IsCyclicRoot 0 z} = ∅` is finite) while `0` is not squarefree. -/
theorem bjorckSaffariConjectureAt_zero : ¬ BjorckSaffariConjectureAt 0 := by
  simp [BjorckSaffariConjectureAt, Set.finite_empty]

/-- Classification of cyclic `1`-roots: `z : Fin 1 → ℂ` is a cyclic `1`-root iff `z 0 = 1`. -/
theorem isCyclicRoot_one_iff (z : Fin 1 → ℂ) :
    Matrix.IsCyclicRoot 1 z ↔ z 0 = 1 := by
  rw [Matrix.isCyclicRoot_iff]
  refine ⟨fun h ↦ by simpa using h.2.2,
    fun hz ↦ ⟨Nat.zero_lt_one, ?_, by simpa using hz⟩⟩
  intro k hk1 hklt
  omega

/-- The set of cyclic `1`-roots is the singleton `{fun _ ↦ 1}`. -/
theorem setOf_isCyclicRoot_one :
    {z : Fin 1 → ℂ | Matrix.IsCyclicRoot 1 z} = {fun _ ↦ 1} := by
  ext z
  simp only [Set.mem_ofPred_eq, isCyclicRoot_one_iff, Set.mem_singleton_iff]
  exact ⟨fun hz ↦ funext fun i ↦ by fin_cases i; exact hz, fun hz ↦ congrFun hz 0⟩

/-- Unconditional validity of the Björck–Saffari conjecture at `n = 1` in Lean with standard
axioms. -/
theorem bjorckSaffariConjectureAt_one : BjorckSaffariConjectureAt 1 := by
  rw [bjorckSaffariConjectureAt_iff, setOf_isCyclicRoot_one]
  exact ⟨fun _ ↦ squarefree_one, fun _ ↦ Set.finite_singleton _⟩

/-- Algebraic characterization of cyclic `2`-roots via `z 0 + z 1 = 0` and `z 0 * z 1 = 1`. -/
theorem isCyclicRoot_two_iff_add_mul (z : Fin 2 → ℂ) :
    Matrix.IsCyclicRoot 2 z ↔ z 0 + z 1 = 0 ∧ z 0 * z 1 = 1 := by
  rw [Matrix.isCyclicRoot_iff]
  constructor
  · rintro ⟨_, hsum, hprod⟩
    have h1 := hsum 1 le_rfl (by omega)
    rw [Fin.sum_univ_two] at h1
    simp only [Finset.range_one, Finset.prod_singleton, Fin.val_zero, zero_add, Nat.zero_mod,
      Fin.zero_eta, Fin.val_one] at h1
    have hfin1 : (⟨1 % 2, by omega⟩ : Fin 2) = 1 := rfl
    rw [hfin1] at h1
    rw [Fin.prod_univ_two] at hprod
    exact ⟨h1, hprod⟩
  · rintro ⟨hadd, hmul⟩
    refine ⟨by omega, ?_, ?_⟩
    · intro k hk1 hk2
      have hk : k = 1 := by omega
      subst hk
      rw [Fin.sum_univ_two]
      simp only [Finset.range_one, Finset.prod_singleton, Fin.val_zero, zero_add, Nat.zero_mod,
        Fin.zero_eta, Fin.val_one]
      exact hadd
    · rwa [Fin.prod_univ_two]

/-- Explicit classification of cyclic `2`-roots: `z : Fin 2 → ℂ` is a cyclic `2`-root iff
`z = ![Complex.I, -Complex.I]` or `z = ![-Complex.I, Complex.I]`. -/
theorem isCyclicRoot_two_iff (z : Fin 2 → ℂ) :
    Matrix.IsCyclicRoot 2 z ↔
      z = ![Complex.I, -Complex.I] ∨ z = ![-Complex.I, Complex.I] := by
  rw [isCyclicRoot_two_iff_add_mul]
  constructor
  · rintro ⟨hadd, hmul⟩
    have hz1 : z 1 = -z 0 := eq_neg_of_add_eq_zero_right hadd
    have hsq : (z 0 - Complex.I) * (z 0 + Complex.I) = 0 := by
      have hprod : z 0 * (-z 0) = 1 := by rwa [hz1] at hmul
      calc
        (z 0 - Complex.I) * (z 0 + Complex.I) = z 0 * z 0 - Complex.I ^ 2 := by ring
        _ = z 0 * z 0 + 1 := by rw [Complex.I_sq]; ring
        _ = -(z 0 * (-z 0) - 1) := by ring
        _ = 0 := by rw [hprod, sub_self, neg_zero]
    rcases mul_eq_zero.mp hsq with hpos | hneg
    · left
      have hz0 : z 0 = Complex.I := sub_eq_zero.mp hpos
      ext i
      fin_cases i
      · exact hz0
      · simp [hz1, hz0]
    · right
      have hz0 : z 0 = -Complex.I := eq_neg_of_add_eq_zero_left hneg
      ext i
      fin_cases i
      · exact hz0
      · simp [hz1, hz0]
  · rintro (rfl | rfl)
    · simp [← sq, Complex.I_sq]
    · simp [← sq, Complex.I_sq]

/-- The set of cyclic `2`-roots consists precisely of `![I, -I]` and `![-I, I]`. -/
theorem setOf_isCyclicRoot_two :
    {z : Fin 2 → ℂ | Matrix.IsCyclicRoot 2 z} =
      {![Complex.I, -Complex.I], ![-Complex.I, Complex.I]} := by
  ext z
  simp only [Set.mem_ofPred_eq, isCyclicRoot_two_iff, Set.mem_insert_iff, Set.mem_singleton_iff]

/-- There are exactly `2` cyclic `2`-roots in `Fin 2 → ℂ`. -/
theorem ncard_setOf_isCyclicRoot_two :
    {z : Fin 2 → ℂ | Matrix.IsCyclicRoot 2 z}.ncard = 2 := by
  rw [setOf_isCyclicRoot_two, Set.ncard_pair]
  intro h
  have h0 := congrFun h 0
  simp only [cons_val_zero] at h0
  have him := congrArg Complex.im h0
  norm_num at him

/-- Unconditional validity of the Björck–Saffari conjecture at `n = 2` in Lean with standard
axioms. -/
theorem bjorckSaffariConjectureAt_two : BjorckSaffariConjectureAt 2 := by
  rw [bjorckSaffariConjectureAt_iff, setOf_isCyclicRoot_two]
  have hsq2 : Squarefree (2 : ℕ) := by
    intro d hd
    have hd_pos : 0 < d := by
      rcases Nat.eq_zero_or_pos d with rfl | hpos
      · simp at hd
      · exact hpos
    have hd_le : d * d ≤ 2 := Nat.le_of_dvd (by omega) hd
    have hd1 : d = 1 := by nlinarith
    exact hd1 ▸ isUnit_one
  exact ⟨fun _ ↦ hsq2, fun _ ↦ (Set.finite_singleton _).insert _⟩

end BjorckSaffari

end Matrix

namespace ZMod

/-! ### 2. Principal Submatrices of Fourier Matrices and Disjoint Fourier Supports -/

section PrincipalMinors

/-- The principal submatrix `(stdAddChar (i * j))_{i, j ∈ s}` of the unnormalized positive-phase
discrete Fourier matrix on `ZMod n` indexed by `s : Finset (ZMod n)`. -/
noncomputable def stdAddCharPrincipalSubmatrix {n : ℕ} [NeZero n] (s : Finset (ZMod n)) :
    Matrix s s ℂ :=
  Matrix.of fun i j : s ↦ ZMod.stdAddChar ((i : ZMod n) * (j : ZMod n))

/-- Definitional expansion of `ZMod.stdAddCharPrincipalSubmatrix`. -/
theorem stdAddCharPrincipalSubmatrix_def {n : ℕ} [NeZero n] (s : Finset (ZMod n)) :
    stdAddCharPrincipalSubmatrix s =
      Matrix.of fun i j : s ↦ ZMod.stdAddChar ((i : ZMod n) * (j : ZMod n)) := by
  rfl

/-- Entrywise evaluation of `ZMod.stdAddCharPrincipalSubmatrix`. -/
@[simp, grind =]
theorem stdAddCharPrincipalSubmatrix_apply {n : ℕ} [NeZero n] (s : Finset (ZMod n)) (i j : s) :
    stdAddCharPrincipalSubmatrix s i j = ZMod.stdAddChar ((i : ZMod n) * (j : ZMod n)) := by
  rfl

/-- Every principal submatrix `ZMod.stdAddCharPrincipalSubmatrix s` is symmetric. -/
theorem stdAddCharPrincipalSubmatrix_isSymm {n : ℕ} [NeZero n] (s : Finset (ZMod n)) :
    (stdAddCharPrincipalSubmatrix s).IsSymm := by
  ext i j
  simp [mul_comm]

/-- The empty principal minor `(stdAddCharPrincipalSubmatrix ∅).det` equals `1`. -/
@[simp]
theorem stdAddCharPrincipalSubmatrix_empty_det {n : ℕ} [NeZero n] :
    (stdAddCharPrincipalSubmatrix (∅ : Finset (ZMod n))).det = 1 := by
  simp

/-- A singleton principal minor `(stdAddCharPrincipalSubmatrix {a}).det` equals
`stdAddChar (a * a)` and is non-zero. -/
theorem stdAddCharPrincipalSubmatrix_singleton_det {n : ℕ} [NeZero n] (a : ZMod n) :
    (stdAddCharPrincipalSubmatrix ({a} : Finset (ZMod n))).det = ZMod.stdAddChar (a * a) ∧
      (stdAddCharPrincipalSubmatrix ({a} : Finset (ZMod n))).det ≠ 0 := by
  have hdet :
      (stdAddCharPrincipalSubmatrix ({a} : Finset (ZMod n))).det = ZMod.stdAddChar (a * a) := by
    let e : ({a} : Finset (ZMod n)) ≃ Fin 1 :=
      Equiv.ofUnique ({a} : Finset (ZMod n)) (Fin 1)
    rw [← Matrix.det_reindex_self e, Matrix.det_fin_one]
    have he : (e.symm 0 : ZMod n) = a := Finset.mem_singleton.mp (e.symm 0).property
    simp [he]
  refine ⟨hdet, ?_⟩
  rw [hdet]
  intro h0
  have hmul : ZMod.stdAddChar (a * a) * ZMod.stdAddChar (-(a * a)) = 1 := by
    rw [← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]
  rw [h0, zero_mul] at hmul
  exact zero_ne_one hmul

private lemma stdAddChar_neg_eq_star {n : ℕ} [NeZero n] (x : ZMod n) :
    ZMod.stdAddChar (-x) = star (ZMod.stdAddChar x) := by
  rw [ZMod.stdAddChar_apply, ZMod.stdAddChar_apply, AddChar.map_neg_eq_inv,
    Circle.coe_inv_eq_conj, Complex.star_def]

/-- Entrywise negation of phases conjugates the principal minor:
`det (stdAddChar (-(i * j)))_{i, j ∈ s} = star (stdAddCharPrincipalSubmatrix s).det`. -/
theorem det_neg_stdAddChar_submatrix_eq_star {n : ℕ} [NeZero n] (s : Finset (ZMod n)) :
    (Matrix.of fun i j : s ↦ ZMod.stdAddChar (-((i : ZMod n) * (j : ZMod n)))).det =
      star (stdAddCharPrincipalSubmatrix s).det := by
  have hmat :
      (Matrix.of fun i j : s ↦ ZMod.stdAddChar (-((i : ZMod n) * (j : ZMod n)))) =
        (stdAddCharPrincipalSubmatrix s)ᴴ := by
    ext i j
    simp [Matrix.conjTranspose_apply, stdAddChar_neg_eq_star, mul_comm]
  rw [hmat, Matrix.det_conjTranspose]

/-- **Fourier principal minor conjecture at order `n`**: if `n` is squarefree, then every
principal minor of the `n × n` Fourier character matrix on `ZMod n` is non-zero. -/
def FourierPrincipalMinorConjectureAt (n : ℕ) [NeZero n] : Prop :=
  Squarefree n → ∀ s : Finset (ZMod n), (stdAddCharPrincipalSubmatrix s).det ≠ 0

/-- Definitional expansion of `ZMod.FourierPrincipalMinorConjectureAt`. -/
theorem fourierPrincipalMinorConjectureAt_def (n : ℕ) [NeZero n] :
    FourierPrincipalMinorConjectureAt n =
      (Squarefree n → ∀ s : Finset (ZMod n), (stdAddCharPrincipalSubmatrix s).det ≠ 0) := by
  rfl

/-- Unfolding equivalence for `ZMod.FourierPrincipalMinorConjectureAt`. -/
@[grind =]
theorem fourierPrincipalMinorConjectureAt_iff {n : ℕ} [NeZero n] :
    FourierPrincipalMinorConjectureAt n ↔
      (Squarefree n → ∀ s : Finset (ZMod n), (stdAddCharPrincipalSubmatrix s).det ≠ 0) := by
  rfl

/-- Unrestricted and nonempty `Finset` formulations of `ZMod.FourierPrincipalMinorConjectureAt`
coincide because `(stdAddCharPrincipalSubmatrix ∅).det = 1 ≠ 0`. -/
theorem fourierPrincipalMinorConjectureAt_iff_nonempty {n : ℕ} [NeZero n] :
    FourierPrincipalMinorConjectureAt n ↔
      (Squarefree n →
        ∀ s : Finset (ZMod n), s.Nonempty → (stdAddCharPrincipalSubmatrix s).det ≠ 0) := by
  rw [fourierPrincipalMinorConjectureAt_iff]
  refine ⟨fun h hsq s _ ↦ h hsq s, fun h hsq s ↦ ?_⟩
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  · exact h hsq s hs

/-- **Fourier principal minor conjecture**: for every positive squarefree integer `n`, all principal
minors of the `n × n` Fourier character matrix on `ZMod n` are non-zero. -/
def FourierPrincipalMinorConjecture : Prop :=
  ∀ (n : ℕ) [NeZero n], FourierPrincipalMinorConjectureAt n

/-- Definitional expansion of `ZMod.FourierPrincipalMinorConjecture`. -/
theorem fourierPrincipalMinorConjecture_def :
    FourierPrincipalMinorConjecture =
      ∀ (n : ℕ) [NeZero n], FourierPrincipalMinorConjectureAt n := by
  rfl

/-- Unfolding equivalence for `ZMod.FourierPrincipalMinorConjecture`. -/
@[grind =]
theorem fourierPrincipalMinorConjecture_iff :
    FourierPrincipalMinorConjecture ↔
      ∀ (n : ℕ) [NeZero n], FourierPrincipalMinorConjectureAt n := by
  rfl

/-- All principal minors of the `n × n` character matrix `(stdAddChar (i * j))` on `ZMod n` are
non-zero if and only if there is no non-zero signal `f : ZMod n → ℂ` whose support is disjoint
from the support of its positive-phase Fourier transform `t ↦ ∑ x, f x * stdAddChar (x * t)`. -/
theorem forall_det_stdAddCharPrincipalSubmatrix_ne_zero_iff {n : ℕ} [NeZero n] :
    (∀ s : Finset (ZMod n), (stdAddCharPrincipalSubmatrix s).det ≠ 0) ↔
      ¬ ∃ f : ZMod n → ℂ, f ≠ 0 ∧
        Disjoint (Function.support f)
          (Function.support fun t : ZMod n ↦ ∑ x : ZMod n, f x * ZMod.stdAddChar (x * t)) := by
  classical
  constructor
  · rintro hdet ⟨f, hf_ne, hdisj⟩
    let s : Finset (ZMod n) := (Function.support f).toFinset
    let v : s → ℂ := fun i ↦ f i.val
    have hmul : (stdAddCharPrincipalSubmatrix s).mulVec v = 0 := by
      ext i
      simp only [Matrix.mulVec, dotProduct, stdAddCharPrincipalSubmatrix_apply, Pi.zero_apply, v]
      have hsum_s :
          ∑ j : s, ZMod.stdAddChar ((i : ZMod n) * (j : ZMod n)) * f j.val =
            ∑ x ∈ s, f x * ZMod.stdAddChar (x * (i : ZMod n)) := by
        rw [← Finset.sum_coe_sort s]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [mul_comm (f j.val), mul_comm (i : ZMod n) j.val]
      have hsum_univ :
          ∑ x ∈ s, f x * ZMod.stdAddChar (x * (i : ZMod n)) =
            ∑ x : ZMod n, f x * ZMod.stdAddChar (x * (i : ZMod n)) := by
        refine Finset.sum_subset (Finset.subset_univ s) fun x _ hx ↦ ?_
        have hfx : f x = 0 := by
          simpa [s, Function.mem_support] using hx
        simp [hfx]
      have hi_supp : (i : ZMod n) ∈ Function.support f :=
        (Set.mem_toFinset).mp i.property
      have hi_not :
          (i : ZMod n) ∉
            Function.support (fun t : ZMod n ↦ ∑ x : ZMod n, f x * ZMod.stdAddChar (x * t)) :=
        Set.disjoint_left.mp hdisj hi_supp
      rw [hsum_s, hsum_univ]
      simpa [Function.mem_support] using hi_not
    have hv0 : v = 0 := Matrix.eq_zero_of_mulVec_eq_zero (hdet s) hmul
    apply hf_ne
    funext x
    by_cases hx : f x = 0
    · exact hx
    · have hxs : x ∈ s := (Set.mem_toFinset).mpr hx
      exact congrFun hv0 ⟨x, hxs⟩
  · intro hno s hdet0
    obtain ⟨v, hv_ne, hmul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
    let f : ZMod n → ℂ := fun x ↦ if hx : x ∈ s then v ⟨x, hx⟩ else 0
    have hf_ne : f ≠ 0 := by
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hv_ne
      intro hf0
      apply hi
      have hval := congrFun hf0 i.val
      simpa [f, i.property] using hval
    have hdisj :
        Disjoint (Function.support f)
          (Function.support fun t : ZMod n ↦ ∑ x : ZMod n, f x * ZMod.stdAddChar (x * t)) := by
      rw [Set.disjoint_left]
      intro t ht_supp ht_hat
      have hts : t ∈ s := by
        by_contra hnot
        exact ht_supp (by simp [f, hnot])
      have hsum_eq :
          (∑ x : ZMod n, f x * ZMod.stdAddChar (x * t)) =
            (stdAddCharPrincipalSubmatrix s).mulVec v ⟨t, hts⟩ := by
        have hsub :
            (∑ x : ZMod n, f x * ZMod.stdAddChar (x * t)) =
              ∑ x ∈ s, f x * ZMod.stdAddChar (x * t) := by
          refine (Finset.sum_subset (Finset.subset_univ s) fun x _ hx ↦ ?_).symm
          simp [f, hx]
        rw [hsub, ← Finset.sum_coe_sort s]
        simp only [Matrix.mulVec, dotProduct, stdAddCharPrincipalSubmatrix_apply, f]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp [j.property, mul_comm]
      have hzero : (stdAddCharPrincipalSubmatrix s).mulVec v ⟨t, hts⟩ = 0 :=
        congrFun hmul ⟨t, hts⟩
      exact ht_hat (hsum_eq.trans hzero)
    exact hno ⟨f, hf_ne, hdisj⟩

/-- Equivalence of non-vanishing principal minors with absence of non-zero signals having spatial
support disjoint from the support of the negative-phase discrete Fourier transform `𝓕 f`. -/
theorem forall_det_stdAddCharPrincipalSubmatrix_ne_zero_iff_dft {n : ℕ} [NeZero n] :
    (∀ s : Finset (ZMod n), (stdAddCharPrincipalSubmatrix s).det ≠ 0) ↔
      ¬ ∃ f : ZMod n → ℂ, f ≠ 0 ∧
        Disjoint (Function.support f) (Function.support (𝓕 f)) := by
  rw [forall_det_stdAddCharPrincipalSubmatrix_ne_zero_iff]
  refine not_congr ⟨?_, ?_⟩
  · rintro ⟨f, hf_ne, hdisj⟩
    refine ⟨fun x ↦ star (f x), ?_, ?_⟩
    · intro h0
      apply hf_ne
      funext x
      exact star_eq_zero.mp (congrFun h0 x)
    · have hsupp_f : Function.support (fun x ↦ star (f x)) = Function.support f := by
        ext x; simp [Function.mem_support]
      have hdft_star : ∀ t : ZMod n,
          𝓕 (fun x ↦ star (f x)) t =
            star (∑ x : ZMod n, f x * ZMod.stdAddChar (x * t)) := fun t ↦ by
        rw [ZMod.dft_apply, star_sum]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [smul_eq_mul, star_mul, ← stdAddChar_neg_eq_star, mul_comm]
      have hsupp_dft :
          Function.support (𝓕 fun x ↦ star (f x)) =
            Function.support (fun t : ZMod n ↦
              ∑ x : ZMod n, f x * ZMod.stdAddChar (x * t)) := by
        ext t
        rw [Function.mem_support, Function.mem_support, hdft_star t, ne_eq, star_eq_zero]
      rwa [hsupp_f, hsupp_dft]
  · rintro ⟨g, hg_ne, hdisj⟩
    refine ⟨fun x ↦ star (g x), ?_, ?_⟩
    · intro h0
      apply hg_ne
      funext x
      exact star_eq_zero.mp (congrFun h0 x)
    · have hsupp_g : Function.support (fun x ↦ star (g x)) = Function.support g := by
        ext x; simp [Function.mem_support]
      have hpos_star : ∀ t : ZMod n,
          (∑ x : ZMod n, star (g x) * ZMod.stdAddChar (x * t)) = star (𝓕 g t) := fun t ↦ by
        rw [ZMod.dft_apply, star_sum]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [smul_eq_mul, star_mul, stdAddChar_neg_eq_star, star_star, mul_comm]
      have hsupp_pos :
          Function.support (fun t : ZMod n ↦
              ∑ x : ZMod n, star (g x) * ZMod.stdAddChar (x * t)) =
            Function.support (𝓕 g) := by
        ext t
        rw [Function.mem_support, Function.mem_support, hpos_star t, ne_eq, star_eq_zero]
      rwa [hsupp_g, hsupp_pos]

/-! ### 3. Unconditional Validity at `n = 1` and Primes `p`, and Sharpness at `n = 4` -/

/-- Every principal minor of the `1 × 1` Fourier matrix on `ZMod 1` equals `1`. -/
theorem det_stdAddCharPrincipalSubmatrix_one (s : Finset (ZMod 1)) :
    (stdAddCharPrincipalSubmatrix s).det = 1 := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · simp
  · have hs : s = {0} := by
      ext x
      rw [Finset.mem_singleton]
      exact ⟨fun _ ↦ Subsingleton.elim x 0,
        fun _ ↦ Subsingleton.elim a x ▸ ha⟩
    subst hs
    rw [(stdAddCharPrincipalSubmatrix_singleton_det (0 : ZMod 1)).1]
    simp

/-- Unconditional validity of `ZMod.FourierPrincipalMinorConjectureAt 1` under standard Lean
axioms. -/
theorem fourierPrincipalMinorConjectureAt_one : FourierPrincipalMinorConjectureAt 1 := by
  intro _ s
  rw [det_stdAddCharPrincipalSubmatrix_one]
  exact one_ne_zero

/-- By Chebotarev's theorem on roots of unity, every principal minor of the prime-order Fourier
character matrix on `ZMod p` is non-zero. -/
theorem det_stdAddCharPrincipalSubmatrix_ne_zero {p : ℕ} [Fact p.Prime] (s : Finset (ZMod p)) :
    (stdAddCharPrincipalSubmatrix s).det ≠ 0 := by
  let e : Fin s.card ≃ s := s.equivFin.symm
  rw [← Matrix.det_reindex_self e.symm]
  have hmat :
      Matrix.reindex e.symm e.symm (stdAddCharPrincipalSubmatrix s) =
        Matrix.of fun i j : Fin s.card ↦ ZMod.stdAddChar ((e i : ZMod p) * (e j : ZMod p)) := by
    ext i j
    simp [stdAddCharPrincipalSubmatrix_apply]
  rw [hmat]
  have hinj : Function.Injective (fun i : Fin s.card ↦ (e i : ZMod p)) :=
    Subtype.coe_injective.comp e.injective
  exact ZMod.det_stdAddChar_submatrix_ne_zero hinj hinj

/-- Unconditional validity of `ZMod.FourierPrincipalMinorConjectureAt p` for every prime modulus
`p` under standard Lean axioms. -/
theorem fourierPrincipalMinorConjectureAt_of_prime {p : ℕ} [Fact p.Prime] :
    FourierPrincipalMinorConjectureAt p :=
  fun _ s ↦ det_stdAddCharPrincipalSubmatrix_ne_zero s

/-- For prime `p`, no non-zero signal `f : ZMod p → ℂ` has support disjoint from the support of
its positive-phase Fourier character sum. -/
theorem not_exists_disjoint_support_charSum_of_prime {p : ℕ} [Fact p.Prime] :
    ¬ ∃ f : ZMod p → ℂ, f ≠ 0 ∧
      Disjoint (Function.support f)
        (Function.support fun t : ZMod p ↦ ∑ x : ZMod p, f x * ZMod.stdAddChar (x * t)) :=
  forall_det_stdAddCharPrincipalSubmatrix_ne_zero_iff.mp det_stdAddCharPrincipalSubmatrix_ne_zero

/-- Sharpness counterexample at the non-squarefree modulus `n = 4`: the nonempty subgroup
`s = {0, 2} ⊆ ZMod 4` produces a singular `2 × 2` all-ones principal submatrix with determinant
`0`. -/
theorem exists_det_stdAddCharPrincipalSubmatrix_eq_zero_four :
    ∃ s : Finset (ZMod 4), s.Nonempty ∧ (stdAddCharPrincipalSubmatrix s).det = 0 := by
  let s : Finset (ZMod 4) := {0, 2}
  refine ⟨s, by simp [s], ?_⟩
  let i₀ : s := ⟨0, by simp [s]⟩
  let i₂ : s := ⟨2, by simp [s]⟩
  have hne : i₀ ≠ i₂ := by
    intro h
    have hval : (0 : ZMod 4) = 2 := congrArg Subtype.val h
    revert hval; decide
  refine Matrix.det_zero_of_row_eq hne ?_
  ext j
  have hj : (j : ZMod 4) = 0 ∨ (j : ZMod 4) = 2 := by
    have hjmem : (j : ZMod 4) ∈ ({0, 2} : Finset (ZMod 4)) := j.property
    rwa [Finset.mem_insert, Finset.mem_singleton] at hjmem
  rcases hj with hj0 | hj2
  · simp [i₀, i₂, hj0]
  · have h22 : (2 : ZMod 4) * 2 = 0 := by decide
    simp [i₀, i₂, hj2, h22]

/-- Explicit two-impulse signal `δ₀ - δ₂` on `ZMod 4` having support `{0, 2}` disjoint from
the support `{1, 3}` of its positive-phase Fourier transform. -/
private theorem disjoint_support_charSum_four_witness :
    let f : ZMod 4 → ℂ := Pi.single 0 1 - Pi.single 2 1
    f ≠ 0 ∧
      Function.support f = {0, 2} ∧
      Disjoint (Function.support f)
        (Function.support fun t : ZMod 4 ↦ ∑ x : ZMod 4, f x * ZMod.stdAddChar (x * t)) := by
  intro f
  have h02 : (0 : ZMod 4) ≠ 2 := by decide
  have hf_ne : f ≠ 0 := by
    intro h0
    have hval := congrFun h0 0
    simp [f, Pi.single_eq_of_ne h02] at hval
  have hsupp : Function.support f = {0, 2} := by
    ext x
    by_cases hx0 : x = 0
    · simp [f, hx0, Pi.single_eq_of_ne h02]
    · by_cases hx2 : x = 2
      · simp [f, hx2, Pi.single_eq_of_ne h02.symm]
      · simp [f, hx0, hx2]
  have hdisj :
      Disjoint (Function.support f)
        (Function.support fun t : ZMod 4 ↦ ∑ x : ZMod 4, f x * ZMod.stdAddChar (x * t)) := by
    rw [hsupp, Set.disjoint_left]
    intro t ht hhat
    have hsum :
        (∑ x : ZMod 4, f x * ZMod.stdAddChar (x * t)) = 1 - ZMod.stdAddChar (2 * t) := by
      simp only [f, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
      rw [Finset.sum_eq_single (0 : ZMod 4), Finset.sum_eq_single (2 : ZMod 4)]
      · simp
      · intro x _ hx2; simp [Pi.single_eq_of_ne hx2]
      · intro hmem; exact absurd (Finset.mem_univ 2) hmem
      · intro x _ hx0; simp [Pi.single_eq_of_ne hx0]
      · intro hmem; exact absurd (Finset.mem_univ 0) hmem
    have hzero : (∑ x : ZMod 4, f x * ZMod.stdAddChar (x * t)) = 0 := by
      rw [hsum]
      rcases ht with rfl | rfl
      · simp
      · have h22 : (2 : ZMod 4) * 2 = 0 := by decide
        simp [h22]
    exact hhat hzero
  exact ⟨hf_ne, hsupp, hdisj⟩

end PrincipalMinors

/-! ### 4. Product-of-Cyclics Character Sums and Finite Abelian Disjoint Supports -/

section AbelianProduct

/-- Unnormalized positive-phase Fourier character sum on the finite abelian product group
`G = ∀ k : Fin d, ZMod (n k)`:
`prodCharSum f t = ∑ s, f s * ∏ k, stdAddChar (s k * t k)`. -/
noncomputable def prodCharSum {d : ℕ} {n : Fin d → ℕ} [∀ k, NeZero (n k)]
    (f : (∀ k : Fin d, ZMod (n k)) → ℂ) (t : ∀ k : Fin d, ZMod (n k)) : ℂ :=
  ∑ s : (∀ k : Fin d, ZMod (n k)), f s * ∏ k : Fin d, ZMod.stdAddChar (s k * t k)

/-- Definitional expansion of `ZMod.prodCharSum`. -/
theorem prodCharSum_def {d : ℕ} {n : Fin d → ℕ} [∀ k, NeZero (n k)]
    (f : (∀ k : Fin d, ZMod (n k)) → ℂ) :
    prodCharSum f = fun t : (∀ k : Fin d, ZMod (n k)) ↦
      ∑ s : (∀ k : Fin d, ZMod (n k)), f s * ∏ k : Fin d, ZMod.stdAddChar (s k * t k) := by
  rfl

/-- Pointwise evaluation of `ZMod.prodCharSum`. -/
@[simp, grind =]
theorem prodCharSum_apply {d : ℕ} {n : Fin d → ℕ} [∀ k, NeZero (n k)]
    (f : (∀ k : Fin d, ZMod (n k)) → ℂ) (t : ∀ k : Fin d, ZMod (n k)) :
    prodCharSum f t =
      ∑ s : (∀ k : Fin d, ZMod (n k)), f s * ∏ k : Fin d, ZMod.stdAddChar (s k * t k) := by
  rfl

/-- `ZMod.prodCharSum` maps the zero function to `0`. -/
@[simp]
theorem prodCharSum_zero {d : ℕ} {n : Fin d → ℕ} [∀ k, NeZero (n k)] :
    prodCharSum (0 : (∀ k : Fin d, ZMod (n k)) → ℂ) = 0 := by
  ext t
  simp [prodCharSum]

/-- `ZMod.prodCharSum` is additive. -/
@[simp]
theorem prodCharSum_add {d : ℕ} {n : Fin d → ℕ} [∀ k, NeZero (n k)]
    (f g : (∀ k : Fin d, ZMod (n k)) → ℂ) :
    prodCharSum (f + g) = prodCharSum f + prodCharSum g := by
  ext t
  simp [prodCharSum, add_mul, Finset.sum_add_distrib]

/-- `ZMod.prodCharSum` is `ℂ`-homogeneous. -/
@[simp]
theorem prodCharSum_smul {d : ℕ} {n : Fin d → ℕ} [∀ k, NeZero (n k)]
    (c : ℂ) (f : (∀ k : Fin d, ZMod (n k)) → ℂ) :
    prodCharSum (c • f) = c • prodCharSum f := by
  ext t
  simp only [prodCharSum, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]

/-- `ZMod.prodCharSum` commutes with negation. -/
@[simp]
theorem prodCharSum_neg {d : ℕ} {n : Fin d → ℕ} [∀ k, NeZero (n k)]
    (f : (∀ k : Fin d, ZMod (n k)) → ℂ) :
    prodCharSum (-f) = -prodCharSum f := by
  ext t
  simp [prodCharSum]

/-- `ZMod.prodCharSum` preserves subtraction. -/
@[simp]
theorem prodCharSum_sub {d : ℕ} {n : Fin d → ℕ} [∀ k, NeZero (n k)]
    (f g : (∀ k : Fin d, ZMod (n k)) → ℂ) :
    prodCharSum (f - g) = prodCharSum f - prodCharSum g := by
  rw [sub_eq_add_neg, prodCharSum_add, prodCharSum_neg, ← sub_eq_add_neg]

/-- **Finite abelian disjoint Fourier support conjecture for `n : Fin d → ℕ`**: a non-zero
function `f` on `G = ∀ k : Fin d, ZMod (n k)` has spatial support disjoint from the support of
`prodCharSum f` if and only if the group order `∏ k, n k` is not squarefree. -/
def AbelianDisjointFourierSupportConjectureFor {d : ℕ} (n : Fin d → ℕ) [∀ k, NeZero (n k)] :
    Prop :=
  (∃ f : (∀ k : Fin d, ZMod (n k)) → ℂ,
      f ≠ 0 ∧ Disjoint (Function.support f) (Function.support (prodCharSum f))) ↔
    ¬ Squarefree (∏ k : Fin d, n k)

/-- Definitional expansion of `ZMod.AbelianDisjointFourierSupportConjectureFor`. -/
theorem abelianDisjointFourierSupportConjectureFor_def {d : ℕ} (n : Fin d → ℕ)
    [∀ k, NeZero (n k)] :
    AbelianDisjointFourierSupportConjectureFor n =
      ((∃ f : (∀ k : Fin d, ZMod (n k)) → ℂ,
          f ≠ 0 ∧ Disjoint (Function.support f) (Function.support (prodCharSum f))) ↔
        ¬ Squarefree (∏ k : Fin d, n k)) := by
  rfl

/-- Unfolding equivalence for `ZMod.AbelianDisjointFourierSupportConjectureFor`. -/
@[grind =]
theorem abelianDisjointFourierSupportConjectureFor_iff {d : ℕ} {n : Fin d → ℕ}
    [∀ k, NeZero (n k)] :
    AbelianDisjointFourierSupportConjectureFor n ↔
      ((∃ f : (∀ k : Fin d, ZMod (n k)) → ℂ,
          f ≠ 0 ∧ Disjoint (Function.support f) (Function.support (prodCharSum f))) ↔
        ¬ Squarefree (∏ k : Fin d, n k)) := by
  rfl

/-- **Global finite abelian disjoint Fourier support conjecture**: for every finite product of
positive-order cyclic groups `∏ k : Fin d, ZMod (n k)`, a non-zero signal with self-disjoint
Fourier support exists if and only if `∏ k, n k` is not squarefree. -/
def AbelianDisjointFourierSupportConjecture : Prop :=
  ∀ (d : ℕ) (n : Fin d → ℕ) [∀ k, NeZero (n k)],
    AbelianDisjointFourierSupportConjectureFor n

/-- Definitional expansion of `ZMod.AbelianDisjointFourierSupportConjecture`. -/
theorem abelianDisjointFourierSupportConjecture_def :
    AbelianDisjointFourierSupportConjecture =
      ∀ (d : ℕ) (n : Fin d → ℕ) [∀ k, NeZero (n k)],
        AbelianDisjointFourierSupportConjectureFor n := by
  rfl

/-- Unfolding equivalence for `ZMod.AbelianDisjointFourierSupportConjecture`. -/
@[grind =]
theorem abelianDisjointFourierSupportConjecture_iff :
    AbelianDisjointFourierSupportConjecture ↔
      ∀ (d : ℕ) (n : Fin d → ℕ) [∀ k, NeZero (n k)],
        AbelianDisjointFourierSupportConjectureFor n := by
  rfl

/-- **Direct-factor zero-extension lemma**: if coordinate `k₀ : Fin d` admits a non-zero signal
`g : ZMod (n k₀) → ℂ` whose support is disjoint from its cyclic Fourier character sum, then
extending `g` by zero outside the `k₀`-th coordinate subgroup produces a non-zero signal `f` on
`∀ k : Fin d, ZMod (n k)` with `Disjoint (Function.support f) (Function.support (prodCharSum f))`.
-/
theorem exists_disjoint_support_prodCharSum_of_coord {d : ℕ} {n : Fin d → ℕ}
    [∀ k, NeZero (n k)] (k₀ : Fin d) {g : ZMod (n k₀) → ℂ} (hg_ne : g ≠ 0)
    (hdisj : Disjoint (Function.support g)
      (Function.support fun t : ZMod (n k₀) ↦
        ∑ s : ZMod (n k₀), g s * ZMod.stdAddChar (s * t))) :
    ∃ f : (∀ k : Fin d, ZMod (n k)) → ℂ,
      f ≠ 0 ∧ Disjoint (Function.support f) (Function.support (prodCharSum f)) := by
  classical
  let ι : ZMod (n k₀) → ∀ k : Fin d, ZMod (n k) :=
    fun r ↦ @Pi.single (Fin d) (fun k ↦ ZMod (n k)) _ _ k₀ r
  let f : (∀ k : Fin d, ZMod (n k)) → ℂ :=
    fun x ↦ if ∀ k : Fin d, k ≠ k₀ → x k = 0 then g (x k₀) else 0
  have hι_same : ∀ r : ZMod (n k₀), ι r k₀ = r := fun r ↦
    Pi.single_eq_same (M := fun k : Fin d ↦ ZMod (n k)) k₀ r
  have hι_ne : ∀ (r : ZMod (n k₀)) {k : Fin d}, k ≠ k₀ → ι r k = 0 := fun r {k} hk ↦
    Pi.single_eq_of_ne (M := fun k : Fin d ↦ ZMod (n k)) hk r
  have hf_single : ∀ r : ZMod (n k₀), f (ι r) = g r := fun r ↦ by
    dsimp only [f]
    split_ifs with hall
    · exact congrArg g (hι_same r)
    · exfalso
      exact hall fun k hk ↦ hι_ne r hk
  have hf_ne : f ≠ 0 := by
    obtain ⟨r, hr⟩ := Function.ne_iff.mp hg_ne
    intro hf0
    apply hr
    simpa [hf_single r] using congrFun hf0 (ι r)
  have hchar : ∀ t : (∀ k : Fin d, ZMod (n k)),
      prodCharSum f t = ∑ r : ZMod (n k₀), g r * ZMod.stdAddChar (r * t k₀) := fun t ↦ by
    let img : Finset (∀ k : Fin d, ZMod (n k)) := Finset.univ.image ι
    have hsub :
        prodCharSum f t =
          ∑ s ∈ img, f s * ∏ k : Fin d, ZMod.stdAddChar (s k * t k) := by
      rw [prodCharSum_apply]
      refine (Finset.sum_subset (Finset.subset_univ img) fun s _ hs ↦ ?_).symm
      have hnot : ¬ ∀ k : Fin d, k ≠ k₀ → s k = 0 := by
        intro hall
        apply hs
        refine Finset.mem_image.mpr ⟨s k₀, Finset.mem_univ _, ?_⟩
        ext k
        by_cases hk : k = k₀
        · subst hk; exact hι_same (s k)
        · rw [hι_ne (s k₀) hk, hall k hk]
      simp [f, hnot]
    rw [hsub, Finset.sum_image (fun r₁ _ r₂ _ h ↦ by
      have hval := congrFun h k₀
      rwa [hι_same, hι_same] at hval)]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [hf_single r]
    congr 1
    rw [Finset.prod_eq_single k₀]
    · rw [hι_same]
    · intro k _ hk
      rw [hι_ne r hk, zero_mul, AddChar.map_zero_eq_one]
    · intro hmem
      exact absurd (Finset.mem_univ k₀) hmem
  refine ⟨f, hf_ne, ?_⟩
  rw [Set.disjoint_left]
  intro t ht_supp ht_hat
  have hall : ∀ k : Fin d, k ≠ k₀ → t k = 0 := by
    by_contra hnot
    exact ht_supp (by simp [f, hnot])
  have hft : f t = g (t k₀) := by
    dsimp only [f]
    split_ifs
    rfl
  have hgt : t k₀ ∈ Function.support g := by
    rw [Function.mem_support, ← hft]
    exact ht_supp
  have hnot_hat :
      t k₀ ∉ Function.support (fun r : ZMod (n k₀) ↦
        ∑ s : ZMod (n k₀), g s * ZMod.stdAddChar (s * r)) :=
    Set.disjoint_left.mp hdisj hgt
  have hhat_ne : prodCharSum f t ≠ 0 := ht_hat
  rw [hchar t] at hhat_ne
  exact hnot_hat hhat_ne

/-- **Square-divisor two-impulse construction on `ZMod n`**: whenever `p ≥ 2` and `p ^ 2 ∣ n`,
the difference `δ₀ - δ_{(n / p : ZMod n)}` is non-zero and has spatial support
`{0, (n / p : ZMod n)}` disjoint from the support of its positive-phase Fourier character sum. -/
theorem exists_disjoint_support_charSum_of_sq_dvd {n p : ℕ} [NeZero n]
    (hp : 2 ≤ p) (hdvd : p ^ 2 ∣ n) :
    let g : ZMod n → ℂ := Pi.single 0 1 - Pi.single ((n / p : ℕ) : ZMod n) 1
    g ≠ 0 ∧
      Disjoint (Function.support g)
        (Function.support fun t : ZMod n ↦ ∑ s : ZMod n, g s * ZMod.stdAddChar (s * t)) := by
  intro g
  obtain ⟨q, hnq⟩ := hdvd
  have hn_pos : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hq_pos : 0 < q := by
    rcases Nat.eq_zero_or_pos q with rfl | hq
    · simp at hnq; omega
    · exact hq
  have hp_pos : 0 < p := by omega
  have hdiv : n / p = p * q := by
    have hmul : n = p * (p * q) := by
      rw [hnq]; ring
    rw [hmul, Nat.mul_div_right _ hp_pos]
  let a : ZMod n := ((n / p : ℕ) : ZMod n)
  have ha_ne : a ≠ 0 := by
    intro ha0
    have hdvd_n : n ∣ n / p := (ZMod.natCast_eq_zero_iff (n / p) n).mp ha0
    have hdiv_pos : 0 < n / p := by
      rw [hdiv]
      exact Nat.mul_pos hp_pos hq_pos
    have hle : n ≤ n / p := Nat.le_of_dvd hdiv_pos hdvd_n
    have hlt : n / p < n := Nat.div_lt_self hn_pos hp
    omega
  have ha_sq : a * a = 0 := by
    change (((n / p : ℕ) : ZMod n) * ((n / p : ℕ) : ZMod n)) = 0
    rw [← Nat.cast_mul, (ZMod.natCast_eq_zero_iff _ _)]
    refine ⟨q, ?_⟩
    rw [hdiv, hnq]
    ring
  have hg_ne : g ≠ 0 := by
    intro hg0
    have h0 := congrFun hg0 0
    simp [g, a, Pi.single_eq_of_ne ha_ne.symm] at h0
  have hdisj :
      Disjoint (Function.support g)
        (Function.support fun t : ZMod n ↦ ∑ s : ZMod n, g s * ZMod.stdAddChar (s * t)) := by
    rw [Set.disjoint_left]
    intro t ht_supp ht_hat
    have ht_cases : t = 0 ∨ t = a := by
      by_contra hneither
      push Not at hneither
      apply ht_supp
      simp [g, a, Pi.single_eq_of_ne hneither.1, Pi.single_eq_of_ne hneither.2]
    have hsum :
        (∑ s : ZMod n, g s * ZMod.stdAddChar (s * t)) = 1 - ZMod.stdAddChar (a * t) := by
      simp only [g, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
      rw [Finset.sum_eq_single (0 : ZMod n), Finset.sum_eq_single a]
      · simp [a]
      · intro s _ hsa; simp [a, Pi.single_eq_of_ne hsa]
      · intro hmem; exact absurd (Finset.mem_univ a) hmem
      · intro s _ hs0; simp [Pi.single_eq_of_ne hs0]
      · intro hmem; exact absurd (Finset.mem_univ 0) hmem
    have hzero : (∑ s : ZMod n, g s * ZMod.stdAddChar (s * t)) = 0 := by
      rw [hsum]
      rcases ht_cases with rfl | rfl
      · simp
      · simp [ha_sq]
    exact ht_hat hzero
  exact ⟨hg_ne, hdisj⟩

/-- Every positive non-squarefree modulus `n` admits a non-zero signal `g : ZMod n → ℂ` with
self-disjoint positive-phase Fourier support. -/
theorem exists_disjoint_support_charSum_of_not_squarefree {n : ℕ} [NeZero n]
    (hnsq : ¬ Squarefree n) :
    ∃ g : ZMod n → ℂ, g ≠ 0 ∧
      Disjoint (Function.support g)
        (Function.support fun t : ZMod n ↦ ∑ s : ZMod n, g s * ZMod.stdAddChar (s * t)) := by
  rw [Squarefree] at hnsq
  push Not at hnsq
  obtain ⟨p, hp_mul, hp_nu⟩ := hnsq
  have hp_ne_zero : p ≠ 0 := by
    rintro rfl
    simp [NeZero.ne n] at hp_mul
  have hp_ne_one : p ≠ 1 := fun hp1 ↦ hp_nu (hp1 ▸ isUnit_one)
  have hp2 : 2 ≤ p := by omega
  have hdvd : p ^ 2 ∣ n := by rwa [sq]
  have h := exists_disjoint_support_charSum_of_sq_dvd (n := n) hp2 hdvd
  exact ⟨_, h.1, h.2⟩

/-- Consequently, if some coordinate modulus `n k₀` of `G = ∀ k : Fin d, ZMod (n k)` is not
squarefree, then `G` admits a non-zero signal `f` with support disjoint from `prodCharSum f`. -/
theorem exists_disjoint_support_prodCharSum_of_not_squarefree_coord {d : ℕ} {n : Fin d → ℕ}
    [∀ k, NeZero (n k)] (k₀ : Fin d) (hnsq : ¬ Squarefree (n k₀)) :
    ∃ f : (∀ k : Fin d, ZMod (n k)) → ℂ,
      f ≠ 0 ∧ Disjoint (Function.support f) (Function.support (prodCharSum f)) := by
  obtain ⟨g, hg_ne, hdisj⟩ := exists_disjoint_support_charSum_of_not_squarefree hnsq
  exact exists_disjoint_support_prodCharSum_of_coord k₀ hg_ne hdisj

/-- On a single cyclic factor `Fin 1 → ℕ`, `ZMod.AbelianDisjointFourierSupportConjectureFor n`
is unconditionally equivalent to `ZMod.FourierPrincipalMinorConjectureAt (n 0)`. -/
theorem abelianDisjointFourierSupportConjectureFor_fin_one_iff (n : Fin 1 → ℕ)
    [∀ k, NeZero (n k)] :
    AbelianDisjointFourierSupportConjectureFor n ↔ FourierPrincipalMinorConjectureAt (n 0) := by
  rw [abelianDisjointFourierSupportConjectureFor_iff, Fin.prod_univ_one,
    fourierPrincipalMinorConjectureAt_iff, forall_det_stdAddCharPrincipalSubmatrix_ne_zero_iff]
  let e : (∀ k : Fin 1, ZMod (n k)) ≃ ZMod (n 0) :=
    { toFun := fun x ↦ x 0
      invFun := fun r k ↦ (Subsingleton.elim 0 k) ▸ r
      left_inv := fun x ↦ funext fun k ↦ by fin_cases k; rfl
      right_inv := fun _ ↦ rfl }
  have hexists_iff :
      (∃ f : (∀ k : Fin 1, ZMod (n k)) → ℂ,
          f ≠ 0 ∧ Disjoint (Function.support f) (Function.support (prodCharSum f))) ↔
        ∃ g : ZMod (n 0) → ℂ, g ≠ 0 ∧
          Disjoint (Function.support g)
            (Function.support fun t : ZMod (n 0) ↦
              ∑ s : ZMod (n 0), g s * ZMod.stdAddChar (s * t)) := by
    constructor
    · rintro ⟨f, hf_ne, hdisj⟩
      refine ⟨f ∘ e.symm, ?_, ?_⟩
      · intro h0
        apply hf_ne
        funext x
        have hx := congrFun h0 (e x)
        simpa only [Function.comp_apply, e.symm_apply_apply, Pi.zero_apply] using hx
      · rw [Set.disjoint_left]
        intro t ht_supp ht_hat
        have hft : e.symm t ∈ Function.support f := ht_supp
        have hchar :
            prodCharSum f (e.symm t) =
              ∑ s : ZMod (n 0), f (e.symm s) * ZMod.stdAddChar (s * t) := by
          rw [prodCharSum_apply]
          refine Fintype.sum_equiv e _ _ fun x ↦ ?_
          rw [Fin.prod_univ_one]
          have hx : e.symm (e x) = x := e.symm_apply_apply x
          have ht0 : e.symm t 0 = t := e.apply_symm_apply t
          rw [hx, ht0]
          rfl
        have hhat_ne :
            (∑ s : ZMod (n 0), f (e.symm s) * ZMod.stdAddChar (s * t)) ≠ 0 := ht_hat
        rw [← hchar] at hhat_ne
        exact Set.disjoint_left.mp hdisj hft hhat_ne
    · rintro ⟨g, hg_ne, hdisj⟩
      exact exists_disjoint_support_prodCharSum_of_coord 0 hg_ne hdisj
  rw [hexists_iff]
  constructor
  · intro hiff hsq
    exact mt hiff.mp (not_not.mpr hsq)
  · intro himp
    exact ⟨fun hex hsq ↦ himp hsq hex, exists_disjoint_support_charSum_of_not_squarefree⟩

/-- Unconditional validity of `AbelianDisjointFourierSupportConjectureFor` on the empty product
(`d = 0`) under standard Lean axioms. -/
theorem abelianDisjointFourierSupportConjectureFor_fin_zero (n : Fin 0 → ℕ)
    [∀ k, NeZero (n k)] :
    AbelianDisjointFourierSupportConjectureFor n := by
  rw [abelianDisjointFourierSupportConjectureFor_iff, Fin.prod_univ_zero]
  refine ⟨?_, fun hnsq ↦ absurd squarefree_one hnsq⟩
  rintro ⟨f, hf_ne, hdisj⟩
  let x₀ : ∀ k : Fin 0, ZMod (n k) := fun k ↦ Fin.elim0 k
  have hfx : f x₀ ≠ 0 := by
    intro h0
    apply hf_ne
    funext x
    rw [Subsingleton.elim x x₀]
    exact h0
  have hhat : prodCharSum f x₀ = f x₀ := by
    rw [prodCharSum_apply, Fintype.sum_unique, Fin.prod_univ_zero, mul_one]
    exact congrArg f (Subsingleton.elim _ _)
  exact False.elim (Set.disjoint_left.mp hdisj hfx (by rw [Function.mem_support, hhat]; exact hfx))

/-- Unconditional validity of `AbelianDisjointFourierSupportConjectureFor` for `G = ZMod 1`
(`d = 1`, `n = fun _ ↦ 1`) under standard Lean axioms. -/
theorem abelianDisjointFourierSupportConjectureFor_fin_one_one :
    AbelianDisjointFourierSupportConjectureFor (fun _ : Fin 1 ↦ 1) := by
  rw [abelianDisjointFourierSupportConjectureFor_fin_one_iff]
  exact fourierPrincipalMinorConjectureAt_one

/-- Unconditional validity of `AbelianDisjointFourierSupportConjectureFor` for `G = ZMod p` with
prime `p` (`d = 1`, `n = fun _ ↦ p`) under standard Lean axioms. -/
theorem abelianDisjointFourierSupportConjectureFor_fin_one_prime {p : ℕ} [Fact p.Prime] :
    AbelianDisjointFourierSupportConjectureFor (fun _ : Fin 1 ↦ p) := by
  rw [abelianDisjointFourierSupportConjectureFor_fin_one_iff]
  exact fourierPrincipalMinorConjectureAt_of_prime

/-- Unconditional validity of `AbelianDisjointFourierSupportConjectureFor` for `G = ZMod 4`
(`d = 1`, `n = fun _ ↦ 4`) under standard Lean axioms. -/
theorem abelianDisjointFourierSupportConjectureFor_fin_one_four :
    AbelianDisjointFourierSupportConjectureFor (fun _ : Fin 1 ↦ 4) := by
  rw [abelianDisjointFourierSupportConjectureFor_iff, Fin.prod_univ_one]
  have hnsq4 : ¬ Squarefree (4 : ℕ) := by
    intro hsq
    have hunit : IsUnit (2 : ℕ) := hsq 2 ⟨1, by ring⟩
    norm_num at hunit
  refine ⟨fun _ ↦ hnsq4, fun _ ↦ ?_⟩
  exact exists_disjoint_support_prodCharSum_of_not_squarefree_coord 0 hnsq4

end AbelianProduct

end ZMod
