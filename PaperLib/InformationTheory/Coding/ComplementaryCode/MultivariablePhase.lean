module

public import PaperLib.InformationTheory.Coding.ComplementaryCode.AperiodicCorrelation
public import Mathlib.Analysis.Fourier.ZMod
public import Mathlib.Combinatorics.SimpleGraph.Hasse

/-!
# Multi-Variable Phase Functions, Walsh Orthogonality, and Quadratic Phase Graphs

For integers $p, q \ge 2$ with $p \mid q$, big-endian base-$p$ radix coordinates identify
$\{0, \dots, p^n - 1\}$ with $\{0, \dots, p - 1\}^n$ (`Fin n → Fin p`), mapping any
multi-variable function (MVF) $f \colon \{0, \dots, p - 1\}^n \to \mathbb{Z}/q\mathbb{Z}$ to a
unimodular complex phase sequence $\chi(f) \in \mathbb{C}^{p^n}$ via $\zeta_q = e^{2\pi i / q}$.
Associating quadratic MVFs over $\mathbb{Z}/q\mathbb{Z}$ to edge-labeled simple graphs characterizes
$(q/p)$-labeled Hamiltonian paths via permutations $\pi \in S_n$.

## Main declarations

* `PaperLib.InformationTheory.rootOfUnity`, `PaperLib.InformationTheory.sum_rootOfUnity_eq_zero`,
  `PaperLib.InformationTheory.rootOfUnity_mul_div`: primitive $q$-th root of unity $\zeta_q^x$,
  complete modular character sum vanishing, and $p \mid q$ subgroup scaling.
* `PaperLib.InformationTheory.bigEndianDigit`, `PaperLib.InformationTheory.bigEndianDigitEquiv`,
  `PaperLib.InformationTheory.radixSplitEquiv`, `PaperLib.InformationTheory.shiftDigitEquiv`:
  big-endian base-$p$ digit coordinates on `Fin (p ^ L)`, radix splitting
  `Fin (p ^ (n + r)) ≃ Fin (p ^ n) × Fin (p ^ r)`, and single-coordinate modular digit shifts.
* `PaperLib.InformationTheory.mvfChar`, `PaperLib.InformationTheory.mvfDirectSum`,
  `PaperLib.InformationTheory.walshMVF`,
  `PaperLib.InformationTheory.aperiodicCrossCorr_mvfChar_walshMVF_zero`: phase sequence $\chi(f)$,
  MVF direct sum $f_1 \oplus f_2$, $q$-ary Walsh phase functions $\Omega^\delta$, and zero-lag
  Walsh orthogonality.
* `PaperLib.InformationTheory.quadForm`, `PaperLib.InformationTheory.quadGraph`,
  `PaperLib.InformationTheory.IsPathQuadForm`, `PaperLib.InformationTheory.pathQuadForm`,
  `PaperLib.InformationTheory.pathMVF`,
  `PaperLib.InformationTheory.isPathQuadForm_iff_exists_perm`: quadratic form graph
  characterization of $(q/p)$-labeled Hamiltonian paths.

## References

* Rajen Kumar, Prashant Kumar Srivastava, Sudhan Majhi, *A Construction of Arbitrarily Large
  Type-II $Z$ Complementary Code Set*, arXiv:2305.01290 (2023) (source licensed under CC BY
  4.0).
-/

public section

open scoped BigOperators

namespace PaperLib.InformationTheory

/-! ### Roots of Unity and Modular Character Sums -/

section RootsOfUnity

/-- Canonical $q$-th root-of-unity additive character $\zeta_q^x := e^{2\pi i x / q}$ for
$q > 0$ and $x \in \mathbb{Z}/q\mathbb{Z}$. -/
noncomputable def rootOfUnity (q : ℕ) (hq : 0 < q) (x : ZMod q) : ℂ :=
  @ZMod.stdAddChar q ⟨Nat.ne_of_gt hq⟩ x

/-- Definitional formula for `PaperLib.InformationTheory.rootOfUnity`. -/
theorem rootOfUnity_def (q : ℕ) (hq : 0 < q) (x : ZMod q) :
    rootOfUnity q hq x = @ZMod.stdAddChar q ⟨Nat.ne_of_gt hq⟩ x := by
  rw [rootOfUnity]

/-- Value of `PaperLib.InformationTheory.rootOfUnity` at zero: $\zeta_q^0 = 1$. -/
@[simp, grind =]
theorem rootOfUnity_zero (q : ℕ) (hq : 0 < q) : rootOfUnity q hq 0 = 1 := by
  rw [rootOfUnity_def]
  exact (@ZMod.stdAddChar q ⟨Nat.ne_of_gt hq⟩).map_zero_eq_one

/-- Multiplicativity $\zeta_q^{x + y} = \zeta_q^x \zeta_q^y$ of
`PaperLib.InformationTheory.rootOfUnity`. -/
theorem rootOfUnity_add {q : ℕ} (hq : 0 < q) (x y : ZMod q) :
    rootOfUnity q hq (x + y) = rootOfUnity q hq x * rootOfUnity q hq y := by
  rw [rootOfUnity_def, rootOfUnity_def, rootOfUnity_def]
  exact (@ZMod.stdAddChar q ⟨Nat.ne_of_gt hq⟩).map_add_eq_mul x y

/-- Multiplicativity over finite sums:
$\zeta_q^{\sum_{j \in s} f(j)} = \prod_{j \in s} \zeta_q^{f(j)}$. -/
theorem rootOfUnity_sum {ι : Type*} {q : ℕ} (hq : 0 < q) (s : Finset ι) (f : ι → ZMod q) :
    rootOfUnity q hq (∑ j ∈ s, f j) = ∏ j ∈ s, rootOfUnity q hq (f j) := by
  classical
  induction s using Finset.induction with
  | empty =>
    rw [Finset.sum_empty, Finset.prod_empty, rootOfUnity_zero]
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.prod_insert hj, rootOfUnity_add hq, ih]

/-- Natural-number power identity $\zeta_q^{m x} = (\zeta_q^x)^m$ for $m \in \mathbb{N}$. -/
theorem rootOfUnity_natCast_mul {q : ℕ} (hq : 0 < q) (m : ℕ) (x : ZMod q) :
    rootOfUnity q hq ((m : ZMod q) * x) = rootOfUnity q hq x ^ m := by
  rw [← nsmul_eq_mul, rootOfUnity_def, rootOfUnity_def]
  exact (@ZMod.stdAddChar q ⟨Nat.ne_of_gt hq⟩).map_nsmul_eq_pow m x

/-- Unit norm $\lvert \zeta_q^x \rvert = 1$ of `PaperLib.InformationTheory.rootOfUnity`. -/
@[simp]
theorem norm_rootOfUnity {q : ℕ} (hq : 0 < q) (x : ZMod q) : ‖rootOfUnity q hq x‖ = 1 := by
  have : NeZero q := ⟨Nat.ne_of_gt hq⟩
  rw [rootOfUnity_def]
  exact (@ZMod.stdAddChar q ⟨Nat.ne_of_gt hq⟩).norm_apply x

/-- Conjugation identity $\zeta_q^x \overline{\zeta_q^y} = \zeta_q^{x - y}$. -/
theorem rootOfUnity_mul_star {q : ℕ} (hq : 0 < q) (x y : ZMod q) :
    rootOfUnity q hq x * star (rootOfUnity q hq y) = rootOfUnity q hq (x - y) := by
  have hne : rootOfUnity q hq y ≠ 0 := by
    intro h0
    have hn := norm_rootOfUnity hq y
    rw [h0, norm_zero] at hn
    exact zero_ne_one hn
  have hmul : rootOfUnity q hq y * star (rootOfUnity q hq y) = 1 := by
    change rootOfUnity q hq y * starRingEnd ℂ (rootOfUnity q hq y) = 1
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_rootOfUnity hq y]
    simp
  apply mul_left_cancel₀ hne
  have h1 : rootOfUnity q hq y * (rootOfUnity q hq x * star (rootOfUnity q hq y)) =
      rootOfUnity q hq x * (rootOfUnity q hq y * star (rootOfUnity q hq y)) := by
    ring
  rw [h1, hmul, mul_one, ← rootOfUnity_add hq y (x - y), add_sub_cancel]

/-- Exponential representation $\zeta_q^{(k \bmod q)} = \exp(2\pi i k / q)$ for
$k \in \mathbb{Z}$. -/
theorem rootOfUnity_intCast {q : ℕ} (hq : 0 < q) (k : ℤ) :
    rootOfUnity q hq (k : ZMod q) =
      Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (q : ℂ)) := by
  rw [rootOfUnity_def]
  exact @ZMod.stdAddChar_coe q ⟨Nat.ne_of_gt hq⟩ k

/-- Subgroup scaling $\zeta_q^{(q / p) m} = \zeta_p^m$ whenever $p \mid q$ with $p, q > 0$. -/
theorem rootOfUnity_mul_div {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (hpq : p ∣ q) (m : ℤ) :
    rootOfUnity q hq (((q / p : ℕ) : ZMod q) * (m : ZMod q)) =
      rootOfUnity p hp (m : ZMod p) := by
  rw [← Int.cast_natCast, ← Int.cast_mul, rootOfUnity_intCast hq, rootOfUnity_intCast hp]
  congr 1
  rcases hpq with ⟨k, rfl⟩
  have hdiv : p * k / p = k := Nat.mul_div_right k hp
  rw [hdiv]
  have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hp)
  have hkC : (k : ℂ) ≠ 0 := by
    intro hk0
    have hkNat : k = 0 := Nat.cast_eq_zero.mp hk0
    subst hkNat
    simp at hq
  push_cast
  field_simp

/-- Vanishing of complete $q$-th root-of-unity character sums
$\sum_{j = 0}^{q - 1} \zeta_q^{k j} = 0$ whenever $q \ge 2$ and $q \nmid k$. -/
theorem sum_rootOfUnity_eq_zero {q : ℕ} (hq : 2 ≤ q) {k : ℤ} (hk : ¬ ((q : ℤ) ∣ k)) :
    ∑ j : Fin q, rootOfUnity q (by omega) ((k : ZMod q) * ((j.val : ℕ) : ZMod q)) = 0 := by
  have hqPos : 0 < q := by omega
  set ω : ℂ := rootOfUnity q hqPos (k : ZMod q)
  have hω1 : ω ≠ 1 := by
    intro hEq
    have hexp : Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (q : ℂ)) = 1 := by
      simpa only [ω, rootOfUnity_intCast hqPos k] using hEq
    obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp hexp
    have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
        Complex.I_ne_zero
    have hqC : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hdiv : 2 * Real.pi * Complex.I * (k : ℂ) / (q : ℂ) =
        (2 * Real.pi * Complex.I) * ((k : ℂ) / (q : ℂ)) := by ring
    have hmul : (m : ℂ) * (2 * Real.pi * Complex.I) =
        (2 * Real.pi * Complex.I) * (m : ℂ) := by ring
    rw [hdiv, hmul] at hm
    have hkq : (k : ℂ) / (q : ℂ) = (m : ℂ) := mul_left_cancel₀ h2piI hm
    have hkEqC : (k : ℂ) = ((q : ℤ) * m : ℤ) := by
      push_cast
      calc (k : ℂ) = ((k : ℂ) / (q : ℂ)) * (q : ℂ) := (div_mul_cancel₀ _ hqC).symm
        _ = (m : ℂ) * (q : ℂ) := by rw [hkq]
        _ = (q : ℂ) * (m : ℂ) := by ring
    have hkEqZ : k = (q : ℤ) * m := by exact_mod_cast hkEqC
    exact hk ⟨m, hkEqZ⟩
  have hωq : ω ^ q = 1 := by
    rw [← rootOfUnity_natCast_mul hqPos q (k : ZMod q), ZMod.natCast_self, zero_mul,
      rootOfUnity_zero]
  have hsum : (∑ j : Fin q, rootOfUnity q hqPos ((k : ZMod q) * ((j.val : ℕ) : ZMod q))) =
      ∑ j ∈ Finset.range q, ω ^ j := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_comm, rootOfUnity_natCast_mul hqPos j.val (k : ZMod q)]
  have hgeom : (∑ j ∈ Finset.range q, ω ^ j) * (ω - 1) = 0 := by
    rw [geom_sum_mul, hωq, sub_self]
  rw [hsum]
  exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hω1)

end RootsOfUnity

/-! ### Big-Endian Radix Coordinates and Single-Coordinate Digit Shifts -/

section BigEndianDigits

/-- Big-endian base-$p$ digit
$I_m := \lfloor I / p^{L - 1 - m} \rfloor \bmod p \in \{0, \dots, p - 1\}$
for $I \in \{0, \dots, p^L - 1\}$ and $m \in \{0, \dots, L - 1\}$. -/
def bigEndianDigit (p L : ℕ) (hp : 0 < p) (I : Fin (p ^ L)) (m : Fin L) : Fin p :=
  ⟨(I.val / p ^ (L - 1 - m.val)) % p, Nat.mod_lt _ hp⟩

/-- Definitional formula for `PaperLib.InformationTheory.bigEndianDigit`. -/
theorem bigEndianDigit_def (p L : ℕ) (hp : 0 < p) (I : Fin (p ^ L)) (m : Fin L) :
    bigEndianDigit p L hp I m = ⟨(I.val / p ^ (L - 1 - m.val)) % p, Nat.mod_lt _ hp⟩ := by
  rw [bigEndianDigit]

/-- Underlying natural number value of `PaperLib.InformationTheory.bigEndianDigit`. -/
@[simp, grind =]
theorem bigEndianDigit_val (p L : ℕ) (hp : 0 < p) (I : Fin (p ^ L)) (m : Fin L) :
    (bigEndianDigit p L hp I m).val = (I.val / p ^ (L - 1 - m.val)) % p := by
  rw [bigEndianDigit]

/-- Big-endian positional reconstruction $I = \sum_{m = 0}^{L - 1} p^{L - 1 - m} I_m$. -/
theorem sum_pow_mul_bigEndianDigit (p L : ℕ) (hp : 0 < p) (I : Fin (p ^ L)) :
    ∑ m : Fin L, p ^ (L - 1 - m.val) * (bigEndianDigit p L hp I m).val = I.val := by
  induction L with
  | zero =>
    have hI : I.val < 1 := by simpa using I.isLt
    simp only [Finset.univ_eq_empty, Finset.sum_empty]
    omega
  | succ L ih =>
    rw [Fin.sum_univ_castSucc]
    have hqLt : I.val / p < p ^ L := by
      rw [Nat.div_lt_iff_lt_mul hp, ← pow_succ]
      exact I.isLt
    let I' : Fin (p ^ L) := ⟨I.val / p, hqLt⟩
    have hcast : ∀ m : Fin L,
        p ^ ((L + 1) - 1 - m.castSucc.val) * (bigEndianDigit p (L + 1) hp I m.castSucc).val =
          p * (p ^ (L - 1 - m.val) * (bigEndianDigit p L hp I' m).val) := by
      intro m
      have hm : m.val < L := m.isLt
      have hexp : (L + 1) - 1 - m.castSucc.val = (L - 1 - m.val) + 1 := by
        simp only [Fin.val_castSucc]
        omega
      have hp1 : p ^ ((L + 1) - 1 - m.castSucc.val) = p * p ^ (L - 1 - m.val) := by
        rw [hexp, pow_succ']
      have hdiv : I.val / p ^ ((L + 1) - 1 - m.castSucc.val) = I'.val / p ^ (L - 1 - m.val) := by
        rw [hp1, ← Nat.div_div_eq_div_mul]
      simp only [bigEndianDigit_val, hdiv]
      rw [hp1]
      ring
    have hlast : p ^ ((L + 1) - 1 - (Fin.last L).val) *
        (bigEndianDigit p (L + 1) hp I (Fin.last L)).val = I.val % p := by
      have hexp : (L + 1) - 1 - (Fin.last L).val = 0 := by simp
      simp only [bigEndianDigit_val, hexp, pow_zero, Nat.div_one, one_mul]
    rw [Finset.sum_congr rfl (fun m _ ↦ hcast m), ← Finset.mul_sum, ih I', hlast]
    exact Nat.div_add_mod I.val p

/-- Strict upper bound $\sum_{m = 0}^{L - 1} p^{L - 1 - m} d_m < p^L$ for any base-$p$ digit
tuple $d \in \{0, \dots, p - 1\}^L$. -/
theorem sum_pow_mul_lt_pow (p L : ℕ) (d : Fin L → Fin p) :
    ∑ m : Fin L, p ^ (L - 1 - m.val) * (d m).val < p ^ L := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Fin.sum_univ_castSucc]
    have hhead : (∑ m : Fin L, p ^ ((L + 1) - 1 - m.castSucc.val) * (d m.castSucc).val) =
        p * ∑ m : Fin L, p ^ (L - 1 - m.val) * (d m.castSucc).val := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      have hm : m.val < L := m.isLt
      have hexp : (L + 1) - 1 - m.castSucc.val = (L - 1 - m.val) + 1 := by
        simp only [Fin.val_castSucc]
        omega
      rw [hexp, pow_succ']
      ring
    have htail : p ^ ((L + 1) - 1 - (Fin.last L).val) * (d (Fin.last L)).val =
        (d (Fin.last L)).val := by
      have hexp : (L + 1) - 1 - (Fin.last L).val = 0 := by simp
      rw [hexp, pow_zero, one_mul]
    rw [hhead, htail, pow_succ']
    have hih := ih (fun m ↦ d m.castSucc)
    have hlast : (d (Fin.last L)).val < p := (d (Fin.last L)).isLt
    nlinarith

/-- Big-endian base-$p$ digit bijection `Fin (p ^ L) ≃ (Fin L → Fin p)`. -/
def bigEndianDigitEquiv (p L : ℕ) (hp : 0 < p) : Fin (p ^ L) ≃ (Fin L → Fin p) where
  toFun := bigEndianDigit p L hp
  invFun d := ⟨∑ m : Fin L, p ^ (L - 1 - m.val) * (d m).val, sum_pow_mul_lt_pow p L d⟩
  left_inv I := Fin.ext (sum_pow_mul_bigEndianDigit p L hp I)
  right_inv d := by
    induction L with
    | zero =>
      ext m
      exact Fin.elim0 m
    | succ L ih =>
      let Q : ℕ := ∑ m : Fin L, p ^ (L - 1 - m.val) * (d m.castSucc).val
      let r : ℕ := (d (Fin.last L)).val
      have hr : r < p := (d (Fin.last L)).isLt
      have hN : (∑ m : Fin (L + 1), p ^ ((L + 1) - 1 - m.val) * (d m).val) = p * Q + r := by
        rw [Fin.sum_univ_castSucc]
        have h1 : (∑ m : Fin L, p ^ ((L + 1) - 1 - m.castSucc.val) * (d m.castSucc).val) =
            p * Q := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          have hm : m.val < L := m.isLt
          have hexp : (L + 1) - 1 - m.castSucc.val = (L - 1 - m.val) + 1 := by
            simp only [Fin.val_castSucc]
            omega
          rw [hexp, pow_succ']
          ring
        have h2 : p ^ ((L + 1) - 1 - (Fin.last L).val) * (d (Fin.last L)).val = r := by
          have hexp : (L + 1) - 1 - (Fin.last L).val = 0 := by simp
          rw [hexp, pow_zero, one_mul]
        rw [h1, h2]
      ext m
      induction m using Fin.lastCases with
      | last =>
        have hexp : (L + 1) - 1 - (Fin.last L).val = 0 := by simp
        simp only [bigEndianDigit_val, hN, hexp, pow_zero, Nat.div_one, Nat.mul_add_mod_self_left,
          Nat.mod_eq_of_lt hr, r]
      | cast m =>
        have hm : m.val < L := m.isLt
        have hexp : (L + 1) - 1 - m.castSucc.val = (L - 1 - m.val) + 1 := by
          simp only [Fin.val_castSucc]
          omega
        have hdivp : (p * Q + r) / p = Q := by
          rw [Nat.mul_add_div hp, Nat.div_eq_of_lt hr, add_zero]
        have hih := congrArg (fun f ↦ (f m).val) (ih (fun k ↦ d k.castSucc))
        simp only [bigEndianDigit_val] at hih ⊢
        rw [hN, hexp, pow_succ', ← Nat.div_div_eq_div_mul, hdivp]
        exact hih

/-- Forward evaluation of `PaperLib.InformationTheory.bigEndianDigitEquiv`. -/
@[simp, grind =]
theorem bigEndianDigitEquiv_apply (p L : ℕ) (hp : 0 < p) (I : Fin (p ^ L)) :
    bigEndianDigitEquiv p L hp I = bigEndianDigit p L hp I := by
  rw [bigEndianDigitEquiv]
  rfl

/-- Underlying natural number of
`(PaperLib.InformationTheory.bigEndianDigitEquiv p L hp).symm d`. -/
@[simp, grind =]
theorem bigEndianDigitEquiv_symm_val (p L : ℕ) (hp : 0 < p) (d : Fin L → Fin p) :
    ((bigEndianDigitEquiv p L hp).symm d).val =
      ∑ m : Fin L, p ^ (L - 1 - m.val) * (d m).val := by
  rw [bigEndianDigitEquiv]
  rfl

/-- Injectivity of big-endian base-$p$ digit extraction on `Fin (p ^ L)`. -/
theorem eq_of_bigEndianDigit_eq {p L : ℕ} (hp : 0 < p) {I J : Fin (p ^ L)}
    (h : ∀ m : Fin L, bigEndianDigit p L hp I m = bigEndianDigit p L hp J m) : I = J :=
  (bigEndianDigitEquiv p L hp).injective (funext h)

/-- Big-endian radix splitting equivalence
`Fin (p ^ (n + r)) ≃ Fin (p ^ n) × Fin (p ^ r)` via
$I = I_{\mathrm{top}} p^r + I_{\mathrm{bot}}$. -/
def radixSplitEquiv (p n r : ℕ) (hp : 0 < p) :
    Fin (p ^ (n + r)) ≃ Fin (p ^ n) × Fin (p ^ r) where
  toFun I :=
    (⟨I.val / p ^ r, by
        rw [Nat.div_lt_iff_lt_mul (pow_pos hp r), ← pow_add]
        exact I.isLt⟩,
     ⟨I.val % p ^ r, Nat.mod_lt _ (pow_pos hp r)⟩)
  invFun pI :=
    ⟨pI.1.val * p ^ r + pI.2.val, by
      have h1 : pI.1.val + 1 ≤ p ^ n := pI.1.isLt
      have h2 : pI.2.val < p ^ r := pI.2.isLt
      rw [pow_add]
      nlinarith [pow_pos hp r]⟩
  left_inv I := by
    ext
    exact Nat.div_add_mod' I.val (p ^ r)
  right_inv pI := by
    have hpr : 0 < p ^ r := pow_pos hp r
    ext
    · simp only
      rw [mul_comm pI.1.val (p ^ r), Nat.mul_add_div hpr, Nat.div_eq_of_lt pI.2.isLt, add_zero]
    · simp only
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt pI.2.isLt]

/-- Upper quotient value `(PaperLib.InformationTheory.radixSplitEquiv p n r hp I).1.val`. -/
@[simp, grind =]
theorem radixSplitEquiv_fst_val (p n r : ℕ) (hp : 0 < p) (I : Fin (p ^ (n + r))) :
    (radixSplitEquiv p n r hp I).1.val = I.val / p ^ r := by
  rw [radixSplitEquiv]
  rfl

/-- Lower remainder value `(PaperLib.InformationTheory.radixSplitEquiv p n r hp I).2.val`. -/
@[simp, grind =]
theorem radixSplitEquiv_snd_val (p n r : ℕ) (hp : 0 < p) (I : Fin (p ^ (n + r))) :
    (radixSplitEquiv p n r hp I).2.val = I.val % p ^ r := by
  rw [radixSplitEquiv]
  rfl

/-- Inverse evaluation value
`((PaperLib.InformationTheory.radixSplitEquiv p n r hp).symm (I₁, I₂)).val`. -/
@[simp, grind =]
theorem radixSplitEquiv_symm_val (p n r : ℕ) (hp : 0 < p)
    (I₁ : Fin (p ^ n)) (I₂ : Fin (p ^ r)) :
    ((radixSplitEquiv p n r hp).symm (I₁, I₂)).val = I₁.val * p ^ r + I₂.val := by
  rw [radixSplitEquiv]
  rfl

/-- Upper $n$ digits of `(radixSplitEquiv p n r hp).symm (I₁, I₂)` agree with `I₁`. -/
theorem bigEndianDigit_radixSplitEquiv_symm_castAdd (p n r : ℕ) (hp : 0 < p)
    (I₁ : Fin (p ^ n)) (I₂ : Fin (p ^ r)) (j : Fin n) :
    bigEndianDigit p (n + r) hp ((radixSplitEquiv p n r hp).symm (I₁, I₂)) (Fin.castAdd r j) =
      bigEndianDigit p n hp I₁ j := by
  have hj : j.val < n := j.isLt
  have hexp : (n + r) - 1 - (Fin.castAdd r j).val = (n - 1 - j.val) + r := by
    simp only [Fin.val_castAdd]
    omega
  have hp1 : p ^ ((n + r) - 1 - (Fin.castAdd r j).val) = p ^ r * p ^ (n - 1 - j.val) := by
    rw [hexp, pow_add, mul_comm]
  have hpr : 0 < p ^ r := pow_pos hp r
  ext
  simp only [bigEndianDigit_val, radixSplitEquiv_symm_val]
  rw [hp1, ← Nat.div_div_eq_div_mul, mul_comm I₁.val (p ^ r), Nat.mul_add_div hpr,
    Nat.div_eq_of_lt I₂.isLt, add_zero]

/-- Lower $r$ digits of `(radixSplitEquiv p n r hp).symm (I₁, I₂)` agree with `I₂`. -/
theorem bigEndianDigit_radixSplitEquiv_symm_natAdd (p n r : ℕ) (hp : 0 < p)
    (I₁ : Fin (p ^ n)) (I₂ : Fin (p ^ r)) (j : Fin r) :
    bigEndianDigit p (n + r) hp ((radixSplitEquiv p n r hp).symm (I₁, I₂)) (Fin.natAdd n j) =
      bigEndianDigit p r hp I₂ j := by
  have hj : j.val < r := j.isLt
  let e : ℕ := r - 1 - j.val
  have hexp : (n + r) - 1 - (Fin.natAdd n j).val = e := by
    simp only [Fin.val_natAdd, e]
    omega
  have hrpow : p ^ r = p ^ e * p ^ (j.val + 1) := by
    calc p ^ r = p ^ (e + (j.val + 1)) := congrArg (p ^ ·) (by simp only [e]; omega)
      _ = p ^ e * p ^ (j.val + 1) := pow_add p e (j.val + 1)
  have hpe : 0 < p ^ e := pow_pos hp e
  ext
  simp only [bigEndianDigit_val, radixSplitEquiv_symm_val, hexp]
  have hpow : I₁.val * p ^ r + I₂.val = p ^ e * (I₁.val * p ^ (j.val + 1)) + I₂.val := by
    calc I₁.val * p ^ r + I₂.val
        = I₁.val * (p ^ e * p ^ (j.val + 1)) + I₂.val :=
          congrArg (fun t ↦ I₁.val * t + I₂.val) hrpow
      _ = p ^ e * (I₁.val * p ^ (j.val + 1)) + I₂.val := by ring
  rw [hpow, Nat.mul_add_div hpe, pow_succ]
  have hmod : ((I₁.val * (p ^ j.val * p) + I₂.val / p ^ e) % p) = (I₂.val / p ^ e) % p := by
    have hmul : I₁.val * (p ^ j.val * p) = (I₁.val * p ^ j.val) * p := by ring
    rw [hmul, Nat.mul_add_mod_self_right]
  exact hmod

/-- Modular cyclic shift $d \mapsto (d - m) \bmod p$ on `Fin p`. -/
def finDigitShift (p : ℕ) (hp : 0 < p) (m : Fin p) : Fin p ≃ Fin p where
  toFun d := ⟨(d.val + (p - m.val)) % p, Nat.mod_lt _ hp⟩
  invFun d := ⟨(d.val + m.val) % p, Nat.mod_lt _ hp⟩
  left_inv d := by
    ext
    have hd : d.val < p := d.isLt
    have hm : m.val < p := m.isLt
    dsimp only
    rw [Nat.mod_add_mod]
    have heq : d.val + (p - m.val) + m.val = d.val + p := by omega
    rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt hd]
  right_inv d := by
    ext
    have hd : d.val < p := d.isLt
    have hm : m.val < p := m.isLt
    dsimp only
    rw [Nat.mod_add_mod]
    have heq : d.val + m.val + (p - m.val) = d.val + p := by omega
    rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt hd]

/-- Forward evaluation value `(PaperLib.InformationTheory.finDigitShift p hp m d).val`. -/
@[simp, grind =]
theorem finDigitShift_val (p : ℕ) (hp : 0 < p) (m d : Fin p) :
    (finDigitShift p hp m d).val = (d.val + (p - m.val)) % p := by
  rw [finDigitShift]
  rfl

/-- Inverse evaluation value `((PaperLib.InformationTheory.finDigitShift p hp m).symm d).val`. -/
@[simp, grind =]
theorem finDigitShift_symm_val (p : ℕ) (hp : 0 < p) (m d : Fin p) :
    ((finDigitShift p hp m).symm d).val = (d.val + m.val) % p := by
  rw [finDigitShift]
  rfl

/-- Single-coordinate modular digit shift on `Fin (p ^ n)` replacing digit $c$ by
$(u_c - m) \bmod p$. -/
def shiftDigitEquiv (p n : ℕ) (hp : 0 < p) (c : Fin n) (m : Fin p) :
    Fin (p ^ n) ≃ Fin (p ^ n) :=
  (bigEndianDigitEquiv p n hp).trans
    ((Equiv.piCongrRight
      (fun i ↦ if i = c then finDigitShift p hp m else Equiv.refl (Fin p))).trans
      (bigEndianDigitEquiv p n hp).symm)

/-- Definitional formula for `PaperLib.InformationTheory.shiftDigitEquiv`. -/
theorem shiftDigitEquiv_def (p n : ℕ) (hp : 0 < p) (c : Fin n) (m : Fin p) :
    shiftDigitEquiv p n hp c m =
      (bigEndianDigitEquiv p n hp).trans
        ((Equiv.piCongrRight
          (fun i ↦ if i = c then finDigitShift p hp m else Equiv.refl (Fin p))).trans
          (bigEndianDigitEquiv p n hp).symm) := by
  rw [shiftDigitEquiv]

/-- Action of `PaperLib.InformationTheory.shiftDigitEquiv` on every digit coordinate
$i \in \mathrm{Fin}\,n$. -/
@[simp, grind =]
theorem bigEndianDigit_shiftDigitEquiv (p n : ℕ) (hp : 0 < p) (c : Fin n) (m : Fin p)
    (u : Fin (p ^ n)) (i : Fin n) :
    bigEndianDigit p n hp (shiftDigitEquiv p n hp c m u) i =
      if i = c then finDigitShift p hp m (bigEndianDigit p n hp u c)
      else bigEndianDigit p n hp u i := by
  change (bigEndianDigitEquiv p n hp) ((shiftDigitEquiv p n hp c m) u) i = _
  simp only [shiftDigitEquiv, Equiv.trans_apply, Equiv.apply_symm_apply, Equiv.piCongrRight_apply,
    Pi.map_apply]
  split_ifs with hic
  · subst hic
    rfl
  · rfl

/-- Preservation of integer differences $u^{(m)} - v^{(m)} = u - v$ under simultaneous modular
shift at a coordinate $c$ where $u_c = v_c$. -/
theorem intCast_shiftDigitEquiv_sub_eq {p n : ℕ} (hp : 0 < p) (c : Fin n) (m : Fin p)
    {u v : Fin (p ^ n)} (huv : bigEndianDigit p n hp u c = bigEndianDigit p n hp v c) :
    ((shiftDigitEquiv p n hp c m u).val : ℤ) - ((shiftDigitEquiv p n hp c m v).val : ℤ) =
      (u.val : ℤ) - (v.val : ℤ) := by
  have hu := congrArg (Nat.cast (R := ℤ)) (sum_pow_mul_bigEndianDigit p n hp u)
  have hv := congrArg (Nat.cast (R := ℤ)) (sum_pow_mul_bigEndianDigit p n hp v)
  have hu' := congrArg (Nat.cast (R := ℤ))
    (sum_pow_mul_bigEndianDigit p n hp (shiftDigitEquiv p n hp c m u))
  have hv' := congrArg (Nat.cast (R := ℤ))
    (sum_pow_mul_bigEndianDigit p n hp (shiftDigitEquiv p n hp c m v))
  push_cast at hu hv hu' hv'
  rw [← hu, ← hv, ← hu', ← hv', ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [bigEndianDigit_shiftDigitEquiv, bigEndianDigit_shiftDigitEquiv]
  split_ifs with hic
  · subst hic
    rw [huv, sub_self, sub_self]
  · rfl

/-- Modular scaling identity $\frac{q}{p}\bigl(((d - m) \bmod p) - d\bigr) \equiv -\frac{q}{p} m
\pmod{q}$ whenever $p \mid q$. -/
theorem mul_div_zmod_sub_shiftDigit {p q : ℕ} (hp : 0 < p) (hpq : p ∣ q) (d m : Fin p) :
    ((q / p : ℕ) : ZMod q) *
        ((((finDigitShift p hp m d).val : ℕ) : ZMod q) - ((d.val : ℕ) : ZMod q)) =
      -(((q / p : ℕ) : ZMod q) * ((m.val : ℕ) : ZMod q)) := by
  have hqdiv : ((q / p : ℕ) : ZMod q) * ((p : ℕ) : ZMod q) = 0 := by
    rw [← Nat.cast_mul, Nat.div_mul_cancel hpq, ZMod.natCast_self]
  have hd : d.val < p := d.isLt
  have hm : m.val < p := m.isLt
  have hval : (finDigitShift p hp m d).val = (d.val + (p - m.val)) % p := rfl
  by_cases hmd : m.val ≤ d.val
  · have hsub : (finDigitShift p hp m d).val = d.val - m.val := by
      rw [hval]
      have heq : d.val + (p - m.val) = (d.val - m.val) + p := by omega
      rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have hcast : (((finDigitShift p hp m d).val : ℕ) : ZMod q) - ((d.val : ℕ) : ZMod q) =
        -((m.val : ℕ) : ZMod q) := by
      rw [hsub, Nat.cast_sub hmd]
      ring
    rw [hcast]
    ring
  · have hlt : d.val < m.val := lt_of_not_ge hmd
    have hsub : (finDigitShift p hp m d).val = d.val + p - m.val := by
      rw [hval]
      have heq : d.val + (p - m.val) = d.val + p - m.val := by omega
      rw [heq, Nat.mod_eq_of_lt (by omega)]
    have hcast : (((finDigitShift p hp m d).val : ℕ) : ZMod q) - ((d.val : ℕ) : ZMod q) =
        ((p : ℕ) : ZMod q) - ((m.val : ℕ) : ZMod q) := by
      rw [hsub, Nat.cast_sub (by omega), Nat.cast_add]
      ring
    rw [hcast, mul_sub, hqdiv, zero_sub]

end BigEndianDigits

/-! ### Multi-Variable Phase Sequences, Direct Sums, and Walsh Orthogonality -/

section MVFAndWalsh

/-- Unimodular complex phase sequence $\chi(f) \in \mathbb{C}^{p^n}$ associated with an MVF
$f \colon \{0, \dots, p - 1\}^n \to \mathbb{Z}/q\mathbb{Z}$, defined by
$\chi(f)_I := \zeta_q^{f(\mathbf{I})}$. -/
noncomputable def mvfChar (p q n : ℕ) (hp : 0 < p) (hq : 0 < q)
    (f : (Fin n → Fin p) → ZMod q) : Fin (p ^ n) → ℂ :=
  fun I ↦ rootOfUnity q hq (f (bigEndianDigit p n hp I))

/-- Definitional formula for `PaperLib.InformationTheory.mvfChar`. -/
theorem mvfChar_def (p q n : ℕ) (hp : 0 < p) (hq : 0 < q)
    (f : (Fin n → Fin p) → ZMod q) :
    mvfChar p q n hp hq f = fun I ↦ rootOfUnity q hq (f (bigEndianDigit p n hp I)) := by
  funext I
  rw [mvfChar]

/-- Entrywise evaluation of `PaperLib.InformationTheory.mvfChar`. -/
@[simp, grind =]
theorem mvfChar_apply (p q n : ℕ) (hp : 0 < p) (hq : 0 < q)
    (f : (Fin n → Fin p) → ZMod q) (I : Fin (p ^ n)) :
    mvfChar p q n hp hq f I = rootOfUnity q hq (f (bigEndianDigit p n hp I)) := by
  rw [mvfChar]

/-- Unimodularity $\lvert \chi(f)_I \rvert = 1$ of every entry of
`PaperLib.InformationTheory.mvfChar`. -/
@[grind =]
theorem norm_mvfChar (p q n : ℕ) (hp : 0 < p) (hq : 0 < q)
    (f : (Fin n → Fin p) → ZMod q) (I : Fin (p ^ n)) :
    ‖mvfChar p q n hp hq f I‖ = 1 :=
  norm_rootOfUnity hq (f (bigEndianDigit p n hp I))

/-- Direct sum $(f_1 \oplus f_2)(x_0, \dots, x_{n_1 + n_2 - 1}) :=
f_1(x_0, \dots, x_{n_1 - 1}) + f_2(x_{n_1}, \dots, x_{n_1 + n_2 - 1})$ of two MVFs. -/
def mvfDirectSum (p q n₁ n₂ : ℕ) (f₁ : (Fin n₁ → Fin p) → ZMod q)
    (f₂ : (Fin n₂ → Fin p) → ZMod q) : (Fin (n₁ + n₂) → Fin p) → ZMod q :=
  fun x ↦ f₁ (fun i ↦ x (Fin.castAdd n₂ i)) + f₂ (fun j ↦ x (Fin.natAdd n₁ j))

/-- Definitional formula for `PaperLib.InformationTheory.mvfDirectSum`. -/
theorem mvfDirectSum_def (p q n₁ n₂ : ℕ) (f₁ : (Fin n₁ → Fin p) → ZMod q)
    (f₂ : (Fin n₂ → Fin p) → ZMod q) :
    mvfDirectSum p q n₁ n₂ f₁ f₂ =
      fun x ↦ f₁ (fun i ↦ x (Fin.castAdd n₂ i)) + f₂ (fun j ↦ x (Fin.natAdd n₁ j)) := by
  funext x
  rw [mvfDirectSum]

/-- Evaluation of `PaperLib.InformationTheory.mvfDirectSum`. -/
@[simp, grind =]
theorem mvfDirectSum_apply (p q n₁ n₂ : ℕ) (f₁ : (Fin n₁ → Fin p) → ZMod q)
    (f₂ : (Fin n₂ → Fin p) → ZMod q) (x : Fin (n₁ + n₂) → Fin p) :
    mvfDirectSum p q n₁ n₂ f₁ f₂ x =
      f₁ (fun i ↦ x (Fin.castAdd n₂ i)) + f₂ (fun j ↦ x (Fin.natAdd n₁ j)) := by
  rw [mvfDirectSum]

/-- Multiplicative splitting of $\chi(f_1 \oplus f_2)$ under
`PaperLib.InformationTheory.radixSplitEquiv`. -/
theorem mvfChar_mvfDirectSum (p q n₁ n₂ : ℕ) (hp : 0 < p) (hq : 0 < q)
    (f₁ : (Fin n₁ → Fin p) → ZMod q) (f₂ : (Fin n₂ → Fin p) → ZMod q)
    (I₁ : Fin (p ^ n₁)) (I₂ : Fin (p ^ n₂)) :
    mvfChar p q (n₁ + n₂) hp hq (mvfDirectSum p q n₁ n₂ f₁ f₂)
        ((radixSplitEquiv p n₁ n₂ hp).symm (I₁, I₂)) =
      mvfChar p q n₁ hp hq f₁ I₁ * mvfChar p q n₂ hp hq f₂ I₂ := by
  simp only [mvfChar_apply, mvfDirectSum_apply, bigEndianDigit_radixSplitEquiv_symm_castAdd,
    bigEndianDigit_radixSplitEquiv_symm_natAdd]
  exact rootOfUnity_add hq _ _

/-- The $q$-ary Walsh phase function
$\Omega^\delta(x_0, \dots, x_{r-1}) := \frac{q}{p} \sum_{j = 0}^{r - 1} \delta_j x_j$
associated with $\delta \in \{0, \dots, p^r - 1\}$. -/
def walshMVF (p q r : ℕ) (hp : 0 < p) (δ : Fin (p ^ r)) : (Fin r → Fin p) → ZMod q :=
  fun x ↦ ((q / p : ℕ) : ZMod q) *
    ∑ j : Fin r, ((bigEndianDigit p r hp δ j).val : ZMod q) * ((x j).val : ZMod q)

/-- Definitional formula for `PaperLib.InformationTheory.walshMVF`. -/
theorem walshMVF_def (p q r : ℕ) (hp : 0 < p) (δ : Fin (p ^ r)) :
    walshMVF p q r hp δ =
      fun x ↦ ((q / p : ℕ) : ZMod q) *
        ∑ j : Fin r, ((bigEndianDigit p r hp δ j).val : ZMod q) * ((x j).val : ZMod q) := by
  funext x
  rw [walshMVF]

/-- Evaluation of `PaperLib.InformationTheory.walshMVF`. -/
@[simp, grind =]
theorem walshMVF_apply (p q r : ℕ) (hp : 0 < p) (δ : Fin (p ^ r)) (x : Fin r → Fin p) :
    walshMVF p q r hp δ x =
      ((q / p : ℕ) : ZMod q) *
        ∑ j : Fin r, ((bigEndianDigit p r hp δ j).val : ZMod q) * ((x j).val : ZMod q) := by
  rw [walshMVF]

/-- Zero-lag orthogonality of distinct $q$-ary Walsh phase sequences:
$\mathcal{C}_{\chi(\Omega^{\delta_1}), \chi(\Omega^{\delta_2})}(0) = 0$ for $\delta_1 \neq \delta_2$
and $p \ge 2$, $q \ge 2$ with $p \mid q$. -/
theorem aperiodicCrossCorr_mvfChar_walshMVF_zero {p q r : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q)
    (hpq : p ∣ q) {δ₁ δ₂ : Fin (p ^ r)} (hδ : δ₁ ≠ δ₂) :
    aperiodicCrossCorr
      (mvfChar p q r (by omega) (by omega) (walshMVF p q r (by omega) δ₁))
      (mvfChar p q r (by omega) (by omega) (walshMVF p q r (by omega) δ₂)) 0 = 0 := by
  have hpPos : 0 < p := by omega
  have hqPos : 0 < q := by omega
  rw [aperiodicCrossCorr_zero]
  let diffZ : Fin r → ℤ := fun j ↦
    ((bigEndianDigit p r hpPos δ₁ j).val : ℤ) - ((bigEndianDigit p r hpPos δ₂ j).val : ℤ)
  have hterm : ∀ I : Fin (p ^ r),
      mvfChar p q r hpPos hqPos (walshMVF p q r hpPos δ₁) I *
        star (mvfChar p q r hpPos hqPos (walshMVF p q r hpPos δ₂) I) =
      ∏ j : Fin r, rootOfUnity p hpPos
        ((diffZ j : ZMod p) * (((bigEndianDigit p r hpPos I j).val : ℕ) : ZMod p)) := by
    intro I
    rw [mvfChar_apply, mvfChar_apply, rootOfUnity_mul_star hqPos, walshMVF_apply, walshMVF_apply]
    have hdiff :
        ((q / p : ℕ) : ZMod q) *
            (∑ j : Fin r, ((bigEndianDigit p r hpPos δ₁ j).val : ZMod q) *
              ((bigEndianDigit p r hpPos I j).val : ZMod q)) -
          ((q / p : ℕ) : ZMod q) *
            (∑ j : Fin r, ((bigEndianDigit p r hpPos δ₂ j).val : ZMod q) *
              ((bigEndianDigit p r hpPos I j).val : ZMod q)) =
        ∑ j : Fin r, ((q / p : ℕ) : ZMod q) *
          ((diffZ j : ZMod q) * ((bigEndianDigit p r hpPos I j).val : ZMod q)) := by
      rw [← mul_sub, ← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [diffZ]
      push_cast
      ring
    rw [hdiff, rootOfUnity_sum hqPos]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hmulCast : ((diffZ j : ZMod q) * ((bigEndianDigit p r hpPos I j).val : ZMod q)) =
        ((diffZ j * ((bigEndianDigit p r hpPos I j).val : ℤ) : ℤ) : ZMod q) := by
      push_cast
      rfl
    rw [hmulCast, rootOfUnity_mul_div hpPos hqPos hpq]
    congr 1
    push_cast
    rfl
  rw [Finset.sum_congr rfl (fun I _ ↦ hterm I)]
  have h1 :
      (∑ I : Fin (p ^ r),
        ∏ j : Fin r, rootOfUnity p hpPos
          ((diffZ j : ZMod p) * (((bigEndianDigit p r hpPos I j).val : ℕ) : ZMod p))) =
      ∑ x : Fin r → Fin p,
        ∏ j : Fin r, rootOfUnity p hpPos ((diffZ j : ZMod p) * ((x j).val : ZMod p)) :=
    Fintype.sum_equiv (bigEndianDigitEquiv p r hpPos)
      (fun I ↦ ∏ j : Fin r, rootOfUnity p hpPos
        ((diffZ j : ZMod p) * (((bigEndianDigit p r hpPos I j).val : ℕ) : ZMod p)))
      (fun x ↦ ∏ j : Fin r, rootOfUnity p hpPos ((diffZ j : ZMod p) * ((x j).val : ZMod p)))
      (fun _ ↦ rfl)
  have h2 :
      (∑ x : Fin r → Fin p,
        ∏ j : Fin r, rootOfUnity p hpPos ((diffZ j : ZMod p) * ((x j).val : ZMod p))) =
      ∏ j : Fin r, ∑ u : Fin p, rootOfUnity p hpPos ((diffZ j : ZMod p) * ((u.val : ℕ) : ZMod p)) :=
    (Fintype.prod_sum (fun (j : Fin r) (u : Fin p) ↦
      rootOfUnity p hpPos ((diffZ j : ZMod p) * ((u.val : ℕ) : ZMod p)))).symm
  rw [h1, h2]
  have hex : ∃ j₀ : Fin r, bigEndianDigit p r hpPos δ₁ j₀ ≠ bigEndianDigit p r hpPos δ₂ j₀ := by
    by_contra hAll
    push Not at hAll
    exact hδ (eq_of_bigEndianDigit_eq hpPos hAll)
  rcases hex with ⟨j₀, hj₀⟩
  refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
  have hdvd : ¬ ((p : ℤ) ∣ diffZ j₀) := by
    intro hd
    have h1lt : (bigEndianDigit p r hpPos δ₁ j₀).val < p := (bigEndianDigit p r hpPos δ₁ j₀).isLt
    have h2lt : (bigEndianDigit p r hpPos δ₂ j₀).val < p := (bigEndianDigit p r hpPos δ₂ j₀).isLt
    have hne : (bigEndianDigit p r hpPos δ₁ j₀).val ≠ (bigEndianDigit p r hpPos δ₂ j₀).val :=
      fun heq ↦ hj₀ (Fin.ext heq)
    rcases hd with ⟨m, hm⟩
    have hm0 : m = 0 := by nlinarith
    subst hm0
    simp only [diffZ] at hm
    omega
  exact sum_rootOfUnity_eq_zero hp hdvd

end MVFAndWalsh

/-! ### Quadratic Phase Graphs and Hamiltonian-Path MVFs -/

section QuadGraphAndPath

/-- Upper-triangular quadratic form $Q_h(\mathbf{x}) := \sum_{0 \le i < j < n} h_{ij} x_i x_j$
over $\mathbb{Z}/q\mathbb{Z}$. -/
def quadForm {q n : ℕ} (h : Fin n → Fin n → ZMod q) (x : Fin n → ZMod q) : ZMod q :=
  ∑ i : Fin n, ∑ j : Fin n, if i < j then h i j * x i * x j else 0

/-- Definitional formula for `PaperLib.InformationTheory.quadForm`. -/
theorem quadForm_def {q n : ℕ} (h : Fin n → Fin n → ZMod q) (x : Fin n → ZMod q) :
    quadForm h x = ∑ i : Fin n, ∑ j : Fin n, if i < j then h i j * x i * x j else 0 := by
  rw [quadForm]

/-- Simple graph $\mathcal{G}(Q_h)$ on vertex set $\mathrm{Fin}\,n$ whose edges are pairs
$\{u, v\}$ ($u < v$) with $h_{uv} \neq 0$ in $\mathbb{Z}/q\mathbb{Z}$. -/
def quadGraph {q n : ℕ} (h : Fin n → Fin n → ZMod q) : SimpleGraph (Fin n) :=
  { Adj := fun u v ↦ (u < v ∧ h u v ≠ 0) ∨ (v < u ∧ h v u ≠ 0)
    symm := ⟨fun _ _ huv ↦ huv.symm⟩
    loopless := ⟨fun u huv ↦ by rcases huv with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact lt_irrefl u h1⟩ }

/-- Adjacency characterization in `PaperLib.InformationTheory.quadGraph`. -/
@[simp, grind =]
theorem quadGraph_adj {q n : ℕ} (h : Fin n → Fin n → ZMod q) (u v : Fin n) :
    (quadGraph h).Adj u v ↔ (u < v ∧ h u v ≠ 0) ∨ (v < u ∧ h v u ≠ 0) :=
  Iff.rfl

/-- Edge label $h_{\min(u, v), \max(u, v)} \in \mathbb{Z}/q\mathbb{Z}$ on
`PaperLib.InformationTheory.quadGraph`. -/
def quadEdgeLabel {q n : ℕ} (h : Fin n → Fin n → ZMod q) (u v : Fin n) : ZMod q :=
  if u < v then h u v else h v u

/-- Definitional formula for `PaperLib.InformationTheory.quadEdgeLabel`. -/
theorem quadEdgeLabel_def {q n : ℕ} (h : Fin n → Fin n → ZMod q) (u v : Fin n) :
    quadEdgeLabel h u v = if u < v then h u v else h v u := by
  rw [quadEdgeLabel]

/-- Predicate expressing that $\mathcal{G}(Q_h)$ is a $(q/p)$-labeled Hamiltonian path on $n$
vertices. -/
def IsPathQuadForm (p q n : ℕ) (h : Fin n → Fin n → ZMod q) : Prop :=
  Nonempty (SimpleGraph.pathGraph n ≃g quadGraph h) ∧
    ∀ u v : Fin n, (quadGraph h).Adj u v → quadEdgeLabel h u v = ((q / p : ℕ) : ZMod q)

/-- Definitional characterization of `PaperLib.InformationTheory.IsPathQuadForm`. -/
theorem isPathQuadForm_def (p q n : ℕ) (h : Fin n → Fin n → ZMod q) :
    IsPathQuadForm p q n h ↔
      Nonempty (SimpleGraph.pathGraph n ≃g quadGraph h) ∧
        ∀ u v : Fin n, (quadGraph h).Adj u v → quadEdgeLabel h u v = ((q / p : ℕ) : ZMod q) :=
  Iff.rfl

/-- Hamiltonian-path quadratic form
$\frac{q}{p} \sum_{i = 1}^{n - 1} x_{\pi(i - 1)} x_{\pi(i)}$ associated with $\pi \in S_n$. -/
def pathQuadForm (p q n : ℕ) (π : Equiv.Perm (Fin n)) (x : Fin n → ZMod q) : ZMod q :=
  ((q / p : ℕ) : ZMod q) *
    ∑ i : Fin (n - 1),
      x (π ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩) *
        x (π ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩)

/-- Definitional formula for `PaperLib.InformationTheory.pathQuadForm`. -/
theorem pathQuadForm_def (p q n : ℕ) (π : Equiv.Perm (Fin n)) (x : Fin n → ZMod q) :
    pathQuadForm p q n π x =
      ((q / p : ℕ) : ZMod q) *
        ∑ i : Fin (n - 1),
          x (π ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩) *
            x (π ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩) := by
  rw [pathQuadForm]

/-- Affine-perturbed Hamiltonian-path MVF
$H_{\pi, \gamma, \theta}(\mathbf{x}) := \frac{q}{p} \sum_{i = 1}^{n - 1} x_{\pi(i - 1)} x_{\pi(i)}
+ \sum_{i = 0}^{n - 1} \gamma_i x_i + \theta$. -/
def pathMVF (p q n : ℕ) (π : Equiv.Perm (Fin n)) (γ : Fin n → ZMod q) (θ : ZMod q) :
    (Fin n → Fin p) → ZMod q :=
  fun x ↦ pathQuadForm p q n π (fun i ↦ ((x i).val : ZMod q)) +
    ∑ i : Fin n, γ i * ((x i).val : ZMod q) + θ

/-- Definitional formula for `PaperLib.InformationTheory.pathMVF`. -/
theorem pathMVF_def (p q n : ℕ) (π : Equiv.Perm (Fin n)) (γ : Fin n → ZMod q) (θ : ZMod q) :
    pathMVF p q n π γ θ =
      fun x ↦ pathQuadForm p q n π (fun i ↦ ((x i).val : ZMod q)) +
        ∑ i : Fin n, γ i * ((x i).val : ZMod q) + θ := by
  funext x
  rw [pathMVF]

/-- Evaluation of `PaperLib.InformationTheory.pathMVF`. -/
@[simp, grind =]
theorem pathMVF_apply (p q n : ℕ) (π : Equiv.Perm (Fin n)) (γ : Fin n → ZMod q) (θ : ZMod q)
    (x : Fin n → Fin p) :
    pathMVF p q n π γ θ x =
      pathQuadForm p q n π (fun i ↦ ((x i).val : ZMod q)) +
        ∑ i : Fin n, γ i * ((x i).val : ZMod q) + θ := by
  rw [pathMVF]

private lemma pathQuadForm_eq_sum_lt (p q n : ℕ) (π : Equiv.Perm (Fin n)) (x : Fin n → ZMod q) :
    pathQuadForm p q n π x =
      ∑ u : Fin n, ∑ v : Fin n,
        if u < v ∧ (SimpleGraph.pathGraph n).Adj (π.symm u) (π.symm v) then
          ((q / p : ℕ) : ZMod q) * x u * x v
        else 0 := by
  rw [pathQuadForm_def, Finset.mul_sum]
  have hprod :
      (∑ u : Fin n, ∑ v : Fin n,
        if u < v ∧ (SimpleGraph.pathGraph n).Adj (π.symm u) (π.symm v) then
          ((q / p : ℕ) : ZMod q) * x u * x v
        else 0) =
      ∑ uv ∈ Finset.univ.filter (fun uv : Fin n × Fin n ↦
        uv.1 < uv.2 ∧ (SimpleGraph.pathGraph n).Adj (π.symm uv.1) (π.symm uv.2)),
        ((q / p : ℕ) : ZMod q) * x uv.1 * x uv.2 := by
    rw [Finset.sum_filter]
    exact (Fintype.sum_prod_type (fun uv : Fin n × Fin n ↦
      if uv.1 < uv.2 ∧ (SimpleGraph.pathGraph n).Adj (π.symm uv.1) (π.symm uv.2) then
        ((q / p : ℕ) : ZMod q) * x uv.1 * x uv.2
      else 0)).symm
  rw [hprod]
  refine Finset.sum_bij
    (fun (i : Fin (n - 1)) _ ↦
      if π ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩ < π ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩ then
        (π ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩, π ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩)
      else
        (π ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩, π ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩))
    (fun i _ ↦ ?_)
    (fun i₁ _ i₂ _ heq ↦ ?_)
    (fun uv huv ↦ ?_)
    (fun i _ ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    set a := π ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩
    set b := π ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩
    have hab : a ≠ b := fun h ↦ by
      have hval : i.val = i.val + 1 := congrArg Fin.val (π.injective h)
      omega
    have hadj : (SimpleGraph.pathGraph n).Adj (π.symm a) (π.symm b) := by
      simp [a, b, SimpleGraph.pathGraph_adj]
    split_ifs with hlt
    · exact ⟨hlt, hadj⟩
    · exact ⟨lt_of_le_of_ne (not_lt.mp hlt) hab.symm, hadj.symm⟩
  · set a₁ := π ⟨i₁.val, Nat.lt_of_lt_pred i₁.isLt⟩
    set b₁ := π ⟨i₁.val + 1, Nat.add_lt_of_lt_sub i₁.isLt⟩
    set a₂ := π ⟨i₂.val, Nat.lt_of_lt_pred i₂.isLt⟩
    set b₂ := π ⟨i₂.val + 1, Nat.add_lt_of_lt_sub i₂.isLt⟩
    have hset : ({a₁, b₁} : Finset (Fin n)) = {a₂, b₂} := by
      by_cases h1 : a₁ < b₁ <;> by_cases h2 : a₂ < b₂
      · simp only [ite_eq_left h1, ite_eq_left h2, Prod.mk.injEq] at heq
        rw [heq.1, heq.2]
      · simp only [ite_eq_left h1, ite_eq_right h2, Prod.mk.injEq] at heq
        rw [heq.1, heq.2, Finset.pair_comm]
      · simp only [ite_eq_right h1, ite_eq_left h2, Prod.mk.injEq] at heq
        rw [heq.1, heq.2, Finset.pair_comm]
      · simp only [ite_eq_right h1, ite_eq_right h2, Prod.mk.injEq] at heq
        rw [heq.1, heq.2]
    have ha₁ : a₁ ∈ ({a₂, b₂} : Finset (Fin n)) := by
      rw [← hset]
      exact Finset.mem_insert_self a₁ {b₁}
    have hb₁ : b₁ ∈ ({a₂, b₂} : Finset (Fin n)) := by
      rw [← hset]
      exact Finset.mem_insert_of_mem (Finset.mem_singleton_self b₁)
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha₁ hb₁
    rcases ha₁ with ha₁ | ha₁ <;> rcases hb₁ with hb₁ | hb₁
    · have h1 := congrArg Fin.val (π.injective ha₁)
      have h2 := congrArg Fin.val (π.injective hb₁)
      simp only at h1 h2
      omega
    · exact Fin.ext (by simpa [a₁, a₂] using congrArg Fin.val (π.injective ha₁))
    · have h1 := congrArg Fin.val (π.injective ha₁)
      have h2 := congrArg Fin.val (π.injective hb₁)
      simp only at h1 h2
      omega
    · have h1 := congrArg Fin.val (π.injective ha₁)
      have h2 := congrArg Fin.val (π.injective hb₁)
      simp only at h1 h2
      omega
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, SimpleGraph.pathGraph_adj] at huv
    rcases huv with ⟨huvlt, hadj | hadj⟩
    · have hi : (π.symm uv.1).val < n - 1 := by
        have h2 : (π.symm uv.2).val < n := (π.symm uv.2).isLt
        omega
      refine ⟨⟨(π.symm uv.1).val, hi⟩, Finset.mem_univ _, ?_⟩
      have ha : π ⟨(π.symm uv.1).val, Nat.lt_of_lt_pred hi⟩ = uv.1 := by
        have hfin : (⟨(π.symm uv.1).val, Nat.lt_of_lt_pred hi⟩ : Fin n) = π.symm uv.1 :=
          Fin.ext rfl
        rw [hfin, Equiv.apply_symm_apply]
      have hb : π ⟨(π.symm uv.1).val + 1, Nat.add_lt_of_lt_sub hi⟩ = uv.2 := by
        have hfin : (⟨(π.symm uv.1).val + 1, Nat.add_lt_of_lt_sub hi⟩ : Fin n) = π.symm uv.2 :=
          Fin.ext hadj
        rw [hfin, Equiv.apply_symm_apply]
      dsimp only
      rw [ha, hb, ite_eq_left huvlt]
    · have hi : (π.symm uv.2).val < n - 1 := by
        have h1 : (π.symm uv.1).val < n := (π.symm uv.1).isLt
        omega
      refine ⟨⟨(π.symm uv.2).val, hi⟩, Finset.mem_univ _, ?_⟩
      have ha : π ⟨(π.symm uv.2).val, Nat.lt_of_lt_pred hi⟩ = uv.2 := by
        have hfin : (⟨(π.symm uv.2).val, Nat.lt_of_lt_pred hi⟩ : Fin n) = π.symm uv.2 :=
          Fin.ext rfl
        rw [hfin, Equiv.apply_symm_apply]
      have hb : π ⟨(π.symm uv.2).val + 1, Nat.add_lt_of_lt_sub hi⟩ = uv.1 := by
        have hfin : (⟨(π.symm uv.2).val + 1, Nat.add_lt_of_lt_sub hi⟩ : Fin n) = π.symm uv.1 :=
          Fin.ext hadj
        rw [hfin, Equiv.apply_symm_apply]
      dsimp only
      rw [ha, hb, ite_eq_right (not_lt.mpr huvlt.le)]
  · split_ifs <;> ring

/-- Characterization of $(q/p)$-labeled Hamiltonian-path quadratic forms:
$\mathcal{G}(Q_h)$ is a $(q/p)$-labeled Hamiltonian path if and only if there exists
$\pi \in S_n$ such that $Q_h(\mathbf{x}) = \frac{q}{p} \sum_{i = 1}^{n - 1}
x_{\pi(i - 1)} x_{\pi(i)}$ for all $\mathbf{x} \in \{0, \dots, p - 1\}^n$. -/
theorem isPathQuadForm_iff_exists_perm {p q n : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) (hpq : p ∣ q)
    (h : Fin n → Fin n → ZMod q) :
    IsPathQuadForm p q n h ↔
      ∃ π : Equiv.Perm (Fin n), ∀ x : Fin n → Fin p,
        quadForm h (fun i ↦ ((x i).val : ZMod q)) =
          pathQuadForm p q n π (fun i ↦ ((x i).val : ZMod q)) := by
  have hwNe : ((q / p : ℕ) : ZMod q) ≠ 0 := by
    intro h0
    have hdvd : q ∣ q / p := (ZMod.natCast_eq_zero_iff (q / p) q).mp h0
    rcases hpq with ⟨k, rfl⟩
    have hpPos : 0 < p := by omega
    rw [Nat.mul_div_right k hpPos] at hdvd
    have hkPos : 0 < k := by
      by_contra hk0
      have hkEq : k = 0 := by omega
      subst hkEq
      omega
    have hle := Nat.le_of_dvd hkPos hdvd
    nlinarith
  constructor
  · rintro ⟨⟨e⟩, hedge⟩
    refine ⟨e.toEquiv, fun x ↦ ?_⟩
    rw [quadForm_def, pathQuadForm_eq_sum_lt]
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
    by_cases huv : u < v
    · by_cases hadj : (SimpleGraph.pathGraph n).Adj (e.toEquiv.symm u) (e.toEquiv.symm v)
      · have hqAdj : (quadGraph h).Adj u v := by
          have hrel := e.map_rel_iff.mpr hadj
          change (quadGraph h).Adj (e (e.symm u)) (e (e.symm v)) at hrel
          rwa [e.apply_symm_apply, e.apply_symm_apply] at hrel
        have hlab := hedge u v hqAdj
        simp only [quadEdgeLabel, ite_eq_left huv] at hlab
        rw [ite_eq_left huv, ite_eq_left ⟨huv, hadj⟩, hlab]
      · have hqNotAdj : ¬ (quadGraph h).Adj u v := by
          intro hqAdj
          have hqAdj' : (quadGraph h).Adj (e (e.symm u)) (e (e.symm v)) := by
            rwa [e.apply_symm_apply, e.apply_symm_apply]
          exact hadj (e.map_rel_iff.mp hqAdj')
        have huvZero : h u v = 0 := by
          by_contra hne
          exact hqNotAdj ((quadGraph_adj h u v).mpr (Or.inl ⟨huv, hne⟩))
        rw [ite_eq_left huv, ite_eq_right (fun hp2 ↦ hadj hp2.2), huvZero, zero_mul, zero_mul]
    · have hnot : ¬ (u < v ∧ (SimpleGraph.pathGraph n).Adj (e.toEquiv.symm u) (e.toEquiv.symm v)) :=
        fun hp2 ↦ huv hp2.1
      rw [ite_eq_right huv, ite_eq_right hnot]
  · rintro ⟨π, hEq⟩
    have hcoeff : ∀ u v : Fin n, u < v →
        h u v = if (SimpleGraph.pathGraph n).Adj (π.symm u) (π.symm v) then
          ((q / p : ℕ) : ZMod q) else 0 := by
      intro u v huv
      let x : Fin n → Fin p := fun t ↦
        if t = u ∨ t = v then ⟨1, by omega⟩ else ⟨0, by omega⟩
      have hx : ∀ t : Fin n, ((x t).val : ZMod q) = if t = u ∨ t = v then 1 else 0 := by
        intro t
        simp only [x]
        split_ifs <;> simp
      have hspec := hEq x
      rw [quadForm_def, pathQuadForm_eq_sum_lt] at hspec
      have hL :
          (∑ i : Fin n, ∑ j : Fin n,
            if i < j then h i j * ((x i).val : ZMod q) * ((x j).val : ZMod q) else 0) =
          h u v := by
        have houter : ∀ i : Fin n,
            (∑ j : Fin n,
              if i < j then h i j * ((x i).val : ZMod q) * ((x j).val : ZMod q) else 0) =
            if i = u then h u v else 0 := by
          intro i
          by_cases hiu : i = u
          · subst hiu
            have hinner : ∀ j : Fin n,
                (if i < j then h i j * ((x i).val : ZMod q) * ((x j).val : ZMod q) else 0) =
                if j = v then h i v else 0 := by
              intro j
              by_cases hjv : j = v
              · subst hjv
                rw [ite_eq_left huv, ite_eq_left rfl, hx i, hx j, ite_eq_left (Or.inl rfl),
                  ite_eq_left (Or.inr rfl), mul_one, mul_one]
              · rw [ite_eq_right hjv]
                split_ifs with hij
                · have hne : ¬ (j = i ∨ j = v) := by
                    rintro (rfl | rfl)
                    · exact lt_irrefl _ hij
                    · exact hjv rfl
                  rw [hx j, ite_eq_right hne, mul_zero]
                · rfl
            rw [Finset.sum_congr rfl (fun j _ ↦ hinner j), Finset.sum_ite_eq',
              ite_eq_left (Finset.mem_univ v), ite_eq_left rfl]
          · rw [ite_eq_right hiu]
            refine Finset.sum_eq_zero fun j _ ↦ ?_
            split_ifs with hij
            · by_cases hiv : i = v
              · subst hiv
                have hne : ¬ (j = u ∨ j = i) := by
                  rintro (rfl | rfl) <;> omega
                rw [hx j, ite_eq_right hne, mul_zero]
              · have hne : ¬ (i = u ∨ i = v) := fun hor ↦ hor.elim hiu hiv
                rw [hx i, ite_eq_right hne, mul_zero, zero_mul]
            · rfl
        rw [Finset.sum_congr rfl (fun i _ ↦ houter i), Finset.sum_ite_eq',
          ite_eq_left (Finset.mem_univ u)]
      have hR :
          (∑ i : Fin n, ∑ j : Fin n,
            if i < j ∧ (SimpleGraph.pathGraph n).Adj (π.symm i) (π.symm j) then
              ((q / p : ℕ) : ZMod q) * ((x i).val : ZMod q) * ((x j).val : ZMod q)
            else 0) =
          if (SimpleGraph.pathGraph n).Adj (π.symm u) (π.symm v) then
            ((q / p : ℕ) : ZMod q) else 0 := by
        have houter : ∀ i : Fin n,
            (∑ j : Fin n,
              if i < j ∧ (SimpleGraph.pathGraph n).Adj (π.symm i) (π.symm j) then
                ((q / p : ℕ) : ZMod q) * ((x i).val : ZMod q) * ((x j).val : ZMod q)
              else 0) =
            if i = u then
              (if (SimpleGraph.pathGraph n).Adj (π.symm u) (π.symm v) then
                ((q / p : ℕ) : ZMod q) else 0)
            else 0 := by
          intro i
          by_cases hiu : i = u
          · subst hiu
            have hinner : ∀ j : Fin n,
                (if i < j ∧ (SimpleGraph.pathGraph n).Adj (π.symm i) (π.symm j) then
                  ((q / p : ℕ) : ZMod q) * ((x i).val : ZMod q) * ((x j).val : ZMod q)
                else 0) =
                if j = v then
                  (if (SimpleGraph.pathGraph n).Adj (π.symm i) (π.symm v) then
                    ((q / p : ℕ) : ZMod q) else 0)
                else 0 := by
              intro j
              by_cases hjv : j = v
              · subst hjv
                rw [ite_eq_left rfl]
                by_cases hadj : (SimpleGraph.pathGraph n).Adj (π.symm i) (π.symm j)
                · rw [ite_eq_left ⟨huv, hadj⟩, ite_eq_left hadj, hx i, hx j,
                    ite_eq_left (Or.inl rfl), ite_eq_left (Or.inr rfl), mul_one, mul_one]
                · rw [ite_eq_right (fun hp2 ↦ hadj hp2.2), ite_eq_right hadj]
              · rw [ite_eq_right hjv]
                split_ifs with hij
                · have hne : ¬ (j = i ∨ j = v) := by
                    rintro (rfl | rfl)
                    · exact lt_irrefl _ hij.1
                    · exact hjv rfl
                  rw [hx j, ite_eq_right hne, mul_zero]
                · rfl
            rw [Finset.sum_congr rfl (fun j _ ↦ hinner j), Finset.sum_ite_eq',
              ite_eq_left (Finset.mem_univ v), ite_eq_left rfl]
          · rw [ite_eq_right hiu]
            refine Finset.sum_eq_zero fun j _ ↦ ?_
            split_ifs with hij
            · by_cases hiv : i = v
              · subst hiv
                have hne : ¬ (j = u ∨ j = i) := by
                  rintro (rfl | rfl) <;> omega
                rw [hx j, ite_eq_right hne, mul_zero]
              · have hne : ¬ (i = u ∨ i = v) := fun hor ↦ hor.elim hiu hiv
                rw [hx i, ite_eq_right hne, mul_zero, zero_mul]
            · rfl
        rw [Finset.sum_congr rfl (fun i _ ↦ houter i), Finset.sum_ite_eq',
          ite_eq_left (Finset.mem_univ u)]
      rw [hL, hR] at hspec
      exact hspec
    have hiso : SimpleGraph.pathGraph n ≃g quadGraph h :=
      { toEquiv := π
        map_rel_iff' := by
          intro a b
          rcases lt_trichotomy (π a) (π b) with hlt | heq | hgt
          · rw [quadGraph_adj]
            have hc := hcoeff (π a) (π b) hlt
            simp only [Equiv.symm_apply_apply] at hc
            constructor
            · rintro (⟨_, hne⟩ | ⟨hgt2, _⟩)
              · rw [hc] at hne
                by_contra hnot
                rw [ite_eq_right hnot] at hne
                exact hne rfl
              · exfalso
                exact lt_asymm hlt hgt2
            · intro hadj
              left
              refine ⟨hlt, ?_⟩
              rw [hc, ite_eq_left hadj]
              exact hwNe
          · have hab : a = b := π.injective heq
            subst hab
            simp
          · rw [quadGraph_adj]
            have hc := hcoeff (π b) (π a) hgt
            simp only [Equiv.symm_apply_apply] at hc
            constructor
            · rintro (⟨hlt2, _⟩ | ⟨_, hne⟩)
              · exfalso
                exact lt_asymm hlt2 hgt
              · rw [hc] at hne
                by_contra hnot
                have hnot2 : ¬ (SimpleGraph.pathGraph n).Adj b a := fun hadj ↦ hnot hadj.symm
                rw [ite_eq_right hnot2] at hne
                exact hne rfl
            · intro hadj
              right
              refine ⟨hgt, ?_⟩
              rw [hc, ite_eq_left hadj.symm]
              exact hwNe }
    refine ⟨⟨hiso⟩, fun u v hadj ↦ ?_⟩
    rw [quadGraph_adj] at hadj
    rcases hadj with ⟨huv, hne⟩ | ⟨hvu, hne⟩
    · have hc := hcoeff u v huv
      have hpAdj : (SimpleGraph.pathGraph n).Adj (π.symm u) (π.symm v) := by
        by_contra hnot
        rw [hc, ite_eq_right hnot] at hne
        exact hne rfl
      simp only [quadEdgeLabel, ite_eq_left huv]
      rw [hc, ite_eq_left hpAdj]
    · have hc := hcoeff v u hvu
      have hpAdj : (SimpleGraph.pathGraph n).Adj (π.symm v) (π.symm u) := by
        by_contra hnot
        rw [hc, ite_eq_right hnot] at hne
        exact hne rfl
      simp only [quadEdgeLabel, ite_eq_right (not_lt.mpr hvu.le)]
      rw [hc, ite_eq_left hpAdj]

end QuadGraphAndPath

end PaperLib.InformationTheory
