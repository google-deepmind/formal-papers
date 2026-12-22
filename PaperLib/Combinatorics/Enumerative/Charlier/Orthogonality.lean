module

public import PaperLib.Combinatorics.Enumerative.Charlier.Basic
public import PaperLib.Combinatorics.Derangements.Rencontre

/-!
# Falling-Factorial Linearization, Truncated Moment Functionals, and Tarnanen's Finite Orthogonality

This module establishes the Chu--Vandermonde linearization of falling factorials, truncated Poisson
moment functional orthogonality of Charlier polynomials over arbitrary commutative rings, the
falling-factorial moment and generating-function identities of the rencontre numbers, and
Tarnanen's finite orthogonality theorem on $\{0, 1, \dots, n\}$ together with its degree-bound
sharpness witness:

1. **Chu--Vandermonde falling-factorial linearization
   (`PaperLib.Polynomial.descPochhammer_mul_descPochhammer`)**:
   Over any commutative ring $R$, the product $(X)_i (X)_j$ expands as
   $\sum_{l=0}^{\min(i, j)} \binom{i}{l}\binom{j}{l} l!\, (X)_{i + j - l}$.
2. **Truncated Poisson moment functional orthogonality**: Over any commutative ring $R$, if an
   $R$-linear functional $L : R[X] \to R$ satisfies $L((X)_m) = a^m$ for all $m \le N$, then
   $L(c_r^{(a)}(X)(X)_j) = 0$ for $j < r$ with $j + r \le N$, $L(c_r^{(a)}(X)(X)_r) = a^r r!$ for
   $2r \le N$, and $L(c_r^{(a)}(X) c_s^{(a)}(X)) = \delta_{r,s} a^r r!$ (and likewise for
   `PaperLib.Polynomial.altCharlier`) whenever $r + s \le N$.
3. **Rencontre generating functions and falling-factorial moments (`namespace PaperLib.Nat`)**:
   For all $m \le n$, $\sum_{k=0}^n e_k(n) k^{\underline{m}} = n!$, yielding normalized
   falling-factorial moments equal to $1$ and the generating function
   $\sum_{k=0}^n e_k(n) u^k = n! \sum_{j=0}^n \frac{(u - 1)^j}{j!}$ over characteristic-zero
   fields (both in $K[X]$ and pointwise in $K$).
4. **Tarnanen's finite orthogonality theorem and sharpness (`namespace PaperLib.Polynomial`)**:
   Universal commutative-ring, characteristic-zero field, and real orthogonality identities for
   both `PaperLib.Polynomial.monicCharlier` (with weight $e_k(n)$) and
   `PaperLib.Polynomial.reversedCharlier` (with weight $e_{n-k}(n)$) under $r + s \le n$ and under
   $r, s \le \lfloor n / 2 \rfloor$, together with the sharpness witness at $n = 3, r = s = 2$
   ($r + s = 4 > 3$) where the normalized inner product equals $1 \neq 2!$.

## Main results

- `PaperLib.Polynomial.descPochhammer_mul_descPochhammer`: Chu--Vandermonde linearization of
  products of falling factorials over commutative rings.
- `PaperLib.Polynomial.monicCharlier_mul_descPochhammer_moment_eq_zero`,
  `PaperLib.Polynomial.monicCharlier_mul_descPochhammer_self_moment`,
  `PaperLib.Polynomial.monicCharlier_mul_monicCharlier_moment`,
  `PaperLib.Polynomial.altCharlier_mul_altCharlier_moment`: truncated Poisson moment functional
  orthogonality over commutative rings.
- `PaperLib.Nat.sum_rencontreNumber_mul_descFactorial`,
  `PaperLib.Nat.sum_rencontreNumber_mul_descPochhammer_eval`,
  `PaperLib.Nat.inv_factorial_mul_sum_rencontreNumber_mul_descPochhammer`,
  `PaperLib.Nat.sum_C_rencontreNumber_mul_X_pow`, `PaperLib.Nat.sum_rencontreNumber_mul_pow`:
  falling-factorial moments and generating function of `Nat.rencontreNumber`.
- `PaperLib.Polynomial.sum_rencontreNumber_mul_monicCharlier_eval`,
  `PaperLib.Polynomial.sum_rencontreNumber_sub_mul_reversedCharlier_eval`,
  `PaperLib.Polynomial.inv_factorial_sum_rencontreNumber_mul_monicCharlier`,
  `PaperLib.Polynomial.inv_factorial_sum_rencontreNumber_mul_monicCharlier_of_le_half`,
  `PaperLib.Polynomial.inv_factorial_sum_rencontreNumber_mul_monicCharlier_real`,
  `PaperLib.Polynomial.inv_factorial_sum_rencontreNumber_mul_monicCharlier_real_of_le_half`,
  `PaperLib.Polynomial.inv_factorial_sum_rencontreNumber_sub_mul_reversedCharlier`,
  `PaperLib.Polynomial.inv_factorial_sum_rencontreNumber_sub_mul_reversedCharlier_of_le_half`,
  `PaperLib.Polynomial.inv_factorial_sum_rencontreNumber_sub_mul_reversedCharlier_real`,
  `PaperLib.Polynomial.inv_factorial_sum_rencontreNumber_sub_mul_reversedCharlier_real_of_le_half`:
  Tarnanen's finite orthogonality theorem in universal ring, characteristic-zero field, and real
  normalizations for both `monicCharlier` and `reversedCharlier`.
- `PaperLib.Polynomial.inv_factorial_sum_rencontreNumber_three_monicCharlier_two`,
  `PaperLib.Polynomial.inv_factorial_sum_rencontreNumber_three_monicCharlier_two_ne`,
  `PaperLib.Polynomial.inv_factorial_sum_rencontreNumber_three_reversedCharlier_two`,
  `PaperLib.Polynomial.inv_factorial_sum_rencontreNumber_three_reversedCharlier_two_ne`: sharpness
  witnesses for $r + s \le n$ at $n = 3, r = s = 2$.

## References

- G. Szegő, *Orthogonal Polynomials*, American Mathematical Society, 1939,
  `doi:10.1090/coll/023`.
- J. Riordan, *An Introduction to Combinatorial Analysis*, Princeton University Press, 1980,
  `doi:10.1515/9781400854332`.
- J. Labelle and Y. N. Yeh, *The Combinatorics of Laguerre, Charlier, and Hermite Polynomials*,
  Stud. Appl. Math. **80** (1989), 25–36, `doi:10.1002/sapm198980125`.
- H. Tarnanen, *Upper Bounds on Permutation Codes via Linear Programming*, European J. Combin.
  **20** (1999), 101–114, `doi:10.1006/eujc.1998.0272`.
* Minjia Shi, XiaoXiao Li, Patrick Solé, *Designs, permutations, and transitive groups*,
  arXiv:2105.07979 (2021) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.Polynomial

open _root_.Polynomial

/-! ### Chu--Vandermonde Falling-Factorial Linearization -/

section ChuVandermonde

private lemma descPochhammer_mul_descPochhammer_range_left (R : Type*) [CommRing R] (i j : ℕ) :
    descPochhammer R i * descPochhammer R j =
      ∑ l ∈ Finset.range (i + 1),
        ((i.choose l * j.choose l * l.factorial : ℕ) : R) • descPochhammer R (i + j - l) := by
  induction i with
  | zero => simp
  | succ i ih =>
    have hmul : descPochhammer R (i + 1) * descPochhammer R j =
        (descPochhammer R i * descPochhammer R j) * (X - (i : R[X])) := by
      rw [descPochhammer_succ_right]
      ring
    rw [hmul, ih, Finset.sum_mul]
    have hstep : ∀ l ∈ Finset.range (i + 1),
        (((i.choose l * j.choose l * l.factorial : ℕ) : R) • descPochhammer R (i + j - l)) *
            (X - (i : R[X])) =
          ((i.choose l * j.choose l * l.factorial : ℕ) : R) • descPochhammer R (i + 1 + j - l) +
          ((i.choose l * j.choose (l + 1) * (l + 1).factorial : ℕ) : R) •
            descPochhammer R (i + j - l) := by
      intro l hl
      have hli : l ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
      by_cases hlj : l ≤ j
      · have hsplitX : (X - (i : R[X])) =
            (X - ((i + j - l : ℕ) : R[X])) + ((j - l : ℕ) : R[X]) := by
          have hij : l ≤ i + j := le_trans hli (Nat.le_add_right i j)
          rw [Nat.cast_sub hij, Nat.cast_sub hlj, Nat.cast_add]
          ring
        have hch : (i.choose l * j.choose l * l.factorial) * (j - l) =
            i.choose l * j.choose (l + 1) * (l + 1).factorial := by
          have h1 : j.choose l * (j - l) = j.choose (l + 1) * (l + 1) := by
            have := Nat.choose_succ_right_eq j l
            omega
          calc
            (i.choose l * j.choose l * l.factorial) * (j - l) =
                i.choose l * (j.choose l * (j - l)) * l.factorial := by ring
            _ = i.choose l * (j.choose (l + 1) * (l + 1)) * l.factorial := by rw [h1]
            _ = i.choose l * j.choose (l + 1) * ((l + 1) * l.factorial) := by ring
            _ = i.choose l * j.choose (l + 1) * (l + 1).factorial := by rw [← Nat.factorial_succ]
        rw [smul_mul_assoc, hsplitX, mul_add, ← descPochhammer_succ_right,
          show i + j - l + 1 = i + 1 + j - l by omega, smul_add]
        congr 1
        rw [← C_eq_natCast, mul_comm (descPochhammer R (i + j - l)), ← smul_eq_C_mul, smul_smul,
          ← Nat.cast_mul, hch]
      · have hjl : j < l := Nat.lt_of_not_ge hlj
        simp [Nat.choose_eq_zero_of_lt hjl, Nat.choose_eq_zero_of_lt (Nat.lt_succ_of_lt hjl)]
    rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib]
    have htop :
        ∑ l ∈ Finset.range (i + 1),
          ((i.choose l * j.choose l * l.factorial : ℕ) : R) • descPochhammer R (i + 1 + j - l) =
        ∑ l ∈ Finset.range (i + 2),
          ((i.choose l * j.choose l * l.factorial : ℕ) : R) • descPochhammer R (i + 1 + j - l) := by
      rw [Finset.sum_range_succ _ (i + 1), Nat.choose_eq_zero_of_lt (Nat.lt_succ_self i)]
      simp
    rw [htop, Finset.sum_range_succ' _ (i + 1),
      Finset.sum_range_succ'
        (fun l ↦ (((i + 1).choose l * j.choose l * l.factorial : ℕ) : R) •
          descPochhammer R (i + 1 + j - l)) (i + 1)]
    simp only [Nat.choose_zero_right, Nat.factorial_zero, mul_one, Nat.cast_one, one_smul,
      Nat.sub_zero]
    rw [add_right_comm, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [show i + 1 + j - (l + 1) = i + j - l by omega, ← add_smul, ← Nat.cast_add,
      Nat.choose_succ_succ]
    congr 2
    ring

/-- Chu--Vandermonde falling-factorial linearization over any commutative ring `R`:
$$(X)_i\, (X)_j = \sum_{l=0}^{\min(i, j)} \binom{i}{l}\binom{j}{l} l!\, (X)_{i + j - l}.$$ -/
theorem descPochhammer_mul_descPochhammer (R : Type*) [CommRing R] (i j : ℕ) :
    descPochhammer R i * descPochhammer R j =
      ∑ l ∈ Finset.range (min i j + 1),
        ((i.choose l * j.choose l * l.factorial : ℕ) : R) • descPochhammer R (i + j - l) := by
  rw [descPochhammer_mul_descPochhammer_range_left]
  symm
  refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (min_le_left i j)))
    fun l hl hnot ↦ ?_
  have hjl : j < l := by
    rw [Finset.mem_range] at hl hnot
    omega
  simp [Nat.choose_eq_zero_of_lt hjl]

end ChuVandermonde

/-! ### Truncated Poisson Moment Functional Orthogonality -/

section TruncatedMoments

variable {R : Type*} [CommRing R]

private lemma monicCharlier_mul_descPochhammer_scaled_moment {L : R[X] →ₗ[R] R} {c a : R}
    {N j r : ℕ} (hL : ∀ m ≤ N, L (descPochhammer R m) = c * a ^ m) (hN : j + r ≤ N) :
    L (monicCharlier a r * descPochhammer R j) =
      ∑ l ∈ Finset.range (min r j + 1),
        c * a ^ (r + j - l) * (r.choose l : R) * (j.choose l : R) * (l.factorial : R) *
          (0 : R) ^ (r - l) := by
  have hexp :
      L (monicCharlier a r * descPochhammer R j) =
        ∑ i ∈ Finset.range (r + 1), ∑ l ∈ Finset.range (min r j + 1),
          c * a ^ (r + j - l) * (-1 : R) ^ (r - i) * (r.choose i : R) *
            (i.choose l : R) * (j.choose l : R) * (l.factorial : R) := by
    rw [monicCharlier_def, Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hir : i ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [smul_mul_assoc, map_smul, descPochhammer_mul_descPochhammer R i j, map_sum, smul_eq_mul,
      Finset.mul_sum]
    have hsub :
        (∑ l ∈ Finset.range (min i j + 1),
          (-1 : R) ^ (r - i) * (r.choose i : R) * a ^ (r - i) *
            L (((i.choose l * j.choose l * l.factorial : ℕ) : R) • descPochhammer R (i + j - l))) =
        ∑ l ∈ Finset.range (min i j + 1),
          c * a ^ (r + j - l) * (-1 : R) ^ (r - i) * (r.choose i : R) *
            (i.choose l : R) * (j.choose l : R) * (l.factorial : R) := by
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      have hlm : l ≤ min i j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
      have hli : l ≤ i := le_trans hlm (min_le_left i j)
      have hmle : i + j - l ≤ N := by omega
      have hpow : a ^ (r - i) * a ^ (i + j - l) = a ^ (r + j - l) := by
        rw [← pow_add, show r - i + (i + j - l) = r + j - l by omega]
      rw [map_smul, smul_eq_mul, hL (i + j - l) hmle]
      push_cast
      calc
        (-1 : R) ^ (r - i) * (r.choose i : R) * a ^ (r - i) *
            ((i.choose l : R) * (j.choose l : R) * (l.factorial : R) * (c * a ^ (i + j - l))) =
            c * (a ^ (r - i) * a ^ (i + j - l)) * (-1 : R) ^ (r - i) * (r.choose i : R) *
              (i.choose l : R) * (j.choose l : R) * (l.factorial : R) := by ring
        _ = c * a ^ (r + j - l) * (-1 : R) ^ (r - i) * (r.choose i : R) *
              (i.choose l : R) * (j.choose l : R) * (l.factorial : R) := by rw [hpow]
    rw [hsub]
    refine Finset.sum_subset
      (Finset.range_mono (Nat.succ_le_succ (min_le_min_right j hir))) fun l hl hnot ↦ ?_
    have hil : i < l := by
      rw [Finset.mem_range] at hl hnot
      omega
    simp [Nat.choose_eq_zero_of_lt hil]
  rw [hexp, Finset.sum_comm]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  have hlr : l ≤ r := le_trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)) (min_le_left r j)
  have hsplit : Finset.range (r + 1) = Finset.range l ∪ Finset.Icc l r := by
    ext i
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Icc]
    omega
  have hdisj : Disjoint (Finset.range l) (Finset.Icc l r) := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    rw [Finset.mem_range] at hi1
    rw [Finset.mem_Icc] at hi2
    omega
  rw [hsplit, Finset.sum_union hdisj]
  have hlow :
      (∑ i ∈ Finset.range l,
        c * a ^ (r + j - l) * (-1 : R) ^ (r - i) * (r.choose i : R) *
          (i.choose l : R) * (j.choose l : R) * (l.factorial : R)) = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by
      simp [Nat.choose_eq_zero_of_lt (Finset.mem_range.mp hi)]
  rw [hlow, zero_add]
  have hbij :
      (∑ i ∈ Finset.Icc l r,
        c * a ^ (r + j - l) * (-1 : R) ^ (r - i) * (r.choose i : R) *
          (i.choose l : R) * (j.choose l : R) * (l.factorial : R)) =
      c * a ^ (r + j - l) * (r.choose l : R) * (j.choose l : R) * (l.factorial : R) *
        ∑ m ∈ Finset.range (r - l + 1),
          (1 : R) ^ m * (-1 : R) ^ (r - l - m) * ((r - l).choose m : R) := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun i _ ↦ i - l) ?_ ?_ ?_ ?_
    · intro i hi
      have hil := Finset.mem_Icc.mp hi
      exact Finset.mem_range.mpr (by omega)
    · intro i₁ hi₁ i₂ hi₂ heq
      have h₁ := (Finset.mem_Icc.mp hi₁).1
      have h₂ := (Finset.mem_Icc.mp hi₂).1
      omega
    · intro m hm
      have hmr : m ≤ r - l := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      exact ⟨l + m, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro i hi
      have hil := Finset.mem_Icc.mp hi
      have htrinom : (r.choose i : R) * (i.choose l : R) =
          (r.choose l : R) * ((r - l).choose (i - l) : R) := by
        simpa only [Nat.cast_mul] using
          congrArg (Nat.cast (R := R)) (Nat.choose_mul (n := r) hil.1)
      have hsub_exp : r - i = r - l - (i - l) := by omega
      rw [one_pow, one_mul, hsub_exp,
        show c * a ^ (r + j - l) * (-1 : R) ^ (r - l - (i - l)) * (r.choose i : R) *
          (i.choose l : R) * (j.choose l : R) * (l.factorial : R) =
          c * a ^ (r + j - l) * ((r.choose i : R) * (i.choose l : R)) * (j.choose l : R) *
            (l.factorial : R) * (-1 : R) ^ (r - l - (i - l)) by ring,
        htrinom]
      ring
  rw [hbij, ← add_pow (1 : R) (-1 : R) (r - l), add_neg_cancel]

private lemma monicCharlier_mul_monicCharlier_scaled_moment {L : R[X] →ₗ[R] R} {c a : R}
    {N r s : ℕ} (hL : ∀ m ≤ N, L (descPochhammer R m) = c * a ^ m) (hrs : r + s ≤ N) :
    L (monicCharlier a r * monicCharlier a s) =
      if r = s then c * a ^ r * (r.factorial : R) else 0 := by
  have hvanish : ∀ {j r₀ : ℕ}, j < r₀ → j + r₀ ≤ N →
      L (monicCharlier a r₀ * descPochhammer R j) = 0 := by
    intro j r₀ hjr hjN
    rw [monicCharlier_mul_descPochhammer_scaled_moment hL hjN]
    refine Finset.sum_eq_zero fun l hl ↦ ?_
    have hlj : l ≤ j := le_trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)) (min_le_right r₀ j)
    rw [zero_pow (by omega), mul_zero]
  have hdiag : ∀ {r₀ : ℕ}, 2 * r₀ ≤ N →
      L (monicCharlier a r₀ * descPochhammer R r₀) = c * a ^ r₀ * (r₀.factorial : R) := by
    intro r₀ hrN
    rw [monicCharlier_mul_descPochhammer_scaled_moment hL (by omega), min_self,
      Finset.sum_eq_single r₀]
    · simp
    · intro l hl hlr
      have hlt : l < r₀ := lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)) hlr
      rw [zero_pow (by omega), mul_zero]
    · simp
  rcases lt_trichotomy r s with hlt | rfl | hgt
  · simp only [ne_of_lt hlt, ↓reduceIte]
    rw [mul_comm, monicCharlier_def a r, Finset.mul_sum, map_sum]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hjr : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [mul_smul_comm, map_smul, hvanish (lt_of_le_of_lt hjr hlt) (by omega), smul_zero]
  · simp only [↓reduceIte]
    nth_rw 2 [monicCharlier_def]
    rw [Finset.mul_sum, map_sum, Finset.sum_eq_single r]
    · rw [mul_smul_comm, map_smul]
      simp only [Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one, mul_one, one_smul]
      exact hdiag (by omega)
    · intro j hj hjr
      have hlt : j < r := lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) hjr
      rw [mul_smul_comm, map_smul, hvanish hlt (by omega), smul_zero]
    · simp
  · simp only [ne_of_gt hgt, ↓reduceIte]
    rw [monicCharlier_def a s, Finset.mul_sum, map_sum]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hjs : j ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [mul_smul_comm, map_smul, hvanish (lt_of_le_of_lt hjs hgt) (by omega), smul_zero]

/-- Truncated Poisson moment vanishing: if $L((X)_m) = a^m$ for all $m \le N$, then
$L(c_r^{(a)}(X)\, (X)_j) = 0$ whenever $j < r$ and $j + r \le N$. -/
theorem monicCharlier_mul_descPochhammer_moment_eq_zero {L : R[X] →ₗ[R] R} {a : R} {N j r : ℕ}
    (hL : ∀ m ≤ N, L (descPochhammer R m) = a ^ m) (hjr : j < r) (hN : j + r ≤ N) :
    L (monicCharlier a r * descPochhammer R j) = 0 := by
  have hL1 : ∀ m ≤ N, L (descPochhammer R m) = (1 : R) * a ^ m := fun m hm ↦ by
    rw [one_mul, hL m hm]
  rw [monicCharlier_mul_descPochhammer_scaled_moment hL1 hN]
  refine Finset.sum_eq_zero fun l hl ↦ ?_
  have hlj : l ≤ j := le_trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)) (min_le_right r j)
  rw [zero_pow (by omega), mul_zero]

/-- Truncated Poisson diagonal falling-factorial pairing: if $L((X)_m) = a^m$ for all $m \le N$
and $2r \le N$, then $L(c_r^{(a)}(X)\, (X)_r) = a^r\, r!$. -/
theorem monicCharlier_mul_descPochhammer_self_moment {L : R[X] →ₗ[R] R} {a : R} {N r : ℕ}
    (hL : ∀ m ≤ N, L (descPochhammer R m) = a ^ m) (hN : 2 * r ≤ N) :
    L (monicCharlier a r * descPochhammer R r) = a ^ r * (r.factorial : R) := by
  have hL1 : ∀ m ≤ N, L (descPochhammer R m) = (1 : R) * a ^ m := fun m hm ↦ by
    rw [one_mul, hL m hm]
  rw [monicCharlier_mul_descPochhammer_scaled_moment hL1 (by omega), min_self,
    Finset.sum_eq_single r]
  · simp
  · intro l hl hlr
    have hlt : l < r := lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)) hlr
    rw [zero_pow (by omega), mul_zero]
  · simp

/-- Truncated Poisson moment functional orthogonality for `PaperLib.Polynomial.monicCharlier`: if
$L((X)_m) = a^m$ for all $m \le N$, then for all $r, s \in \mathbb{N}$ with $r + s \le N$,
$$L\bigl(c_r^{(a)}(X)\, c_s^{(a)}(X)\bigr) = \begin{cases} a^r r! & r = s, \\ 0 & r \neq s.
\end{cases}$$ -/
theorem monicCharlier_mul_monicCharlier_moment {L : R[X] →ₗ[R] R} {a : R} {N r s : ℕ}
    (hL : ∀ m ≤ N, L (descPochhammer R m) = a ^ m) (hrs : r + s ≤ N) :
    L (monicCharlier a r * monicCharlier a s) =
      if r = s then a ^ r * (r.factorial : R) else 0 := by
  have hL1 : ∀ m ≤ N, L (descPochhammer R m) = (1 : R) * a ^ m := fun m hm ↦ by
    rw [one_mul, hL m hm]
  simpa only [one_mul] using monicCharlier_mul_monicCharlier_scaled_moment hL1 hrs

/-- Truncated Poisson moment functional orthogonality for `PaperLib.Polynomial.altCharlier` under
$r + s \le N$. -/
theorem altCharlier_mul_altCharlier_moment {L : R[X] →ₗ[R] R} {a : R} {N r s : ℕ}
    (hL : ∀ m ≤ N, L (descPochhammer R m) = a ^ m) (hrs : r + s ≤ N) :
    L (altCharlier a r * altCharlier a s) =
      if r = s then a ^ r * (r.factorial : R) else 0 := by
  rw [altCharlier_def, altCharlier_def, smul_mul_smul_comm, map_smul, smul_eq_mul,
    monicCharlier_mul_monicCharlier_moment hL hrs]
  split_ifs with heq
  · subst heq
    rw [← mul_pow]
    simp
  · simp

end TruncatedMoments

end PaperLib.Polynomial

/-! ### Rencontre Generating Functions and Falling-Factorial Moments -/

namespace PaperLib.Nat

open _root_.Nat

/-- Falling-factorial moment identity for `Nat.rencontreNumber`: for every $m \le n$,
$$\sum_{k=0}^n e_k(n)\, k^{\underline{m}} = n!.$$ -/
theorem sum_rencontreNumber_mul_descFactorial {n m : ℕ} (hm : m ≤ n) :
    ∑ k ∈ Finset.range (n + 1), n.rencontreNumber k * k.descFactorial m = n.factorial := by
  have hsplit : Finset.range (n + 1) = Finset.range m ∪ Finset.Icc m n := by
    ext k
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Icc]
    omega
  have hdisj : Disjoint (Finset.range m) (Finset.Icc m n) := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    rw [Finset.mem_range] at hk1
    rw [Finset.mem_Icc] at hk2
    omega
  rw [hsplit, Finset.sum_union hdisj]
  have hlow : ∑ k ∈ Finset.range m, n.rencontreNumber k * k.descFactorial m = 0 :=
    Finset.sum_eq_zero fun k hk ↦ by
      rw [Nat.descFactorial_eq_zero_iff_lt.mpr (Finset.mem_range.mp hk), mul_zero]
  rw [hlow, zero_add]
  have hbij :
      ∑ k ∈ Finset.Icc m n, n.rencontreNumber k * k.descFactorial m =
        (n.choose m * m.factorial) *
          ∑ p ∈ Finset.range (n - m + 1), (n - m).choose p * numDerangements (n - m - p) := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun k _ ↦ k - m) ?_ ?_ ?_ ?_
    · intro k hk
      have hkm := Finset.mem_Icc.mp hk
      exact Finset.mem_range.mpr (by omega)
    · intro k₁ hk₁ k₂ hk₂ heq
      have h₁ := (Finset.mem_Icc.mp hk₁).1
      have h₂ := (Finset.mem_Icc.mp hk₂).1
      omega
    · intro p hp
      have hpn : p ≤ n - m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
      exact ⟨m + p, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro k hk
      have hkm := Finset.mem_Icc.mp hk
      rw [rencontreNumber_eq_choose_mul_numDerangements, Nat.descFactorial_eq_factorial_mul_choose,
        show n - k = n - m - (k - m) by omega]
      have htrinom : n.choose k * k.choose m = n.choose m * (n - m).choose (k - m) :=
        Nat.choose_mul hkm.1
      calc
        n.choose k * numDerangements (n - m - (k - m)) * (m.factorial * k.choose m) =
            (n.choose k * k.choose m) * m.factorial * numDerangements (n - m - (k - m)) := by ring
        _ = n.choose m * m.factorial *
              ((n - m).choose (k - m) * numDerangements (n - m - (k - m))) := by
          rw [htrinom]
          ring
  rw [hbij, sum_choose_mul_numDerangements_sub, Nat.choose_mul_factorial_mul_factorial hm]

/-- Falling-factorial moment identity for `Nat.rencontreNumber` evaluated via `descPochhammer`
over any commutative ring $R$. -/
theorem sum_rencontreNumber_mul_descPochhammer_eval (R : Type*) [CommRing R] {n m : ℕ}
    (hm : m ≤ n) :
    ∑ k ∈ Finset.range (n + 1),
        (n.rencontreNumber k : R) * (descPochhammer R m).eval (k : R) =
      (n.factorial : R) := by
  have hcast :
      (∑ k ∈ Finset.range (n + 1),
        (n.rencontreNumber k : R) * (descPochhammer R m).eval (k : R)) =
      ((∑ k ∈ Finset.range (n + 1), n.rencontreNumber k * k.descFactorial m : ℕ) : R) := by
    rw [Nat.cast_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [descPochhammer_eval_eq_descFactorial, Nat.cast_mul]
  rw [hcast, sum_rencontreNumber_mul_descFactorial hm]

/-- Normalized falling-factorial moment identity for `Nat.rencontreNumber` over any
characteristic-zero field $K$: for $m \le n$,
$$\frac{1}{n!} \sum_{k=0}^n e_k(n)\, (k)_m = 1.$$ -/
theorem inv_factorial_mul_sum_rencontreNumber_mul_descPochhammer (K : Type*) [Field K] [CharZero K]
    {n m : ℕ} (hm : m ≤ n) :
    (1 / (n.factorial : K)) *
        ∑ k ∈ Finset.range (n + 1),
          (n.rencontreNumber k : K) * (descPochhammer K m).eval (k : K) = 1 := by
  have hnf : (n.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  rw [sum_rencontreNumber_mul_descPochhammer_eval K hm, one_div_mul_cancel hnf]

/-- Polynomial generating function of `Nat.rencontreNumber` in `K[X]` over any characteristic-zero
field $K$:
$$\sum_{k=0}^n e_k(n)\, X^k = n! \sum_{j=0}^n \frac{1}{j!}\, (X - 1)^j.$$ -/
theorem sum_C_rencontreNumber_mul_X_pow (K : Type*) [Field K] [CharZero K] (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
        Polynomial.C (n.rencontreNumber k : K) * (Polynomial.X : Polynomial K) ^ k =
      Polynomial.C (n.factorial : K) *
        ∑ j ∈ Finset.range (n + 1),
          Polynomial.C (1 / (j.factorial : K)) * (Polynomial.X - 1) ^ j := by
  have hexpand : ∀ k ∈ Finset.range (n + 1),
      Polynomial.C (n.rencontreNumber k : K) * (Polynomial.X : Polynomial K) ^ k =
        ∑ j ∈ Finset.range (n + 1),
          Polynomial.C ((n.rencontreNumber k * k.descFactorial j : ℕ) : K) *
            (Polynomial.C (1 / (j.factorial : K)) * (Polynomial.X - 1) ^ j) := by
    intro k hk
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hX : (Polynomial.X : Polynomial K) ^ k =
        ((Polynomial.X - 1 : Polynomial K) + 1) ^ k := by
      rw [sub_add_cancel]
    rw [hX, add_pow, Finset.mul_sum]
    have hsub :
        (∑ j ∈ Finset.range (k + 1),
          Polynomial.C (n.rencontreNumber k : K) *
            ((Polynomial.X - 1 : Polynomial K) ^ j * 1 ^ (k - j) * (k.choose j : Polynomial K))) =
        ∑ j ∈ Finset.range (k + 1),
          Polynomial.C ((n.rencontreNumber k * k.descFactorial j : ℕ) : K) *
            (Polynomial.C (1 / (j.factorial : K)) * (Polynomial.X - 1) ^ j) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hjf : (j.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr j.factorial_ne_zero
      have hch : (k.choose j : K) = (k.descFactorial j : K) * (1 / (j.factorial : K)) := by
        rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
        field_simp [hjf]
      rw [one_pow, mul_one, ← Polynomial.C_eq_natCast, mul_comm ((Polynomial.X - 1) ^ j),
        ← mul_assoc, ← Polynomial.C_mul, Nat.cast_mul, hch, Polynomial.C_mul, Polynomial.C_mul,
        Polynomial.C_mul]
      ring
    rw [hsub]
    refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hkn)) fun j _ hnot ↦ ?_
    have hkj : k < j := by
      rw [Finset.mem_range] at hnot
      omega
    simp [Nat.descFactorial_eq_zero_iff_lt.mpr hkj]
  rw [Finset.sum_congr rfl hexpand, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [← Finset.sum_mul, ← map_sum Polynomial.C, ← Nat.cast_sum,
    sum_rencontreNumber_mul_descFactorial hjn]

/-- Generating function of `Nat.rencontreNumber` over any characteristic-zero field $K$:
$$\sum_{k=0}^n e_k(n)\, u^k = n! \sum_{j=0}^n \frac{(u - 1)^j}{j!}.$$ -/
theorem sum_rencontreNumber_mul_pow {K : Type*} [Field K] [CharZero K] (n : ℕ) (u : K) :
    ∑ k ∈ Finset.range (n + 1), (n.rencontreNumber k : K) * u ^ k =
      (n.factorial : K) * ∑ j ∈ Finset.range (n + 1), (u - 1) ^ j / (j.factorial : K) := by
  have hev := congrArg (Polynomial.evalRingHom u) (sum_C_rencontreNumber_mul_X_pow K n)
  rw [map_sum, map_mul, map_sum] at hev
  have hlhs :
      (∑ k ∈ Finset.range (n + 1),
        (Polynomial.evalRingHom u)
          (Polynomial.C (n.rencontreNumber k : K) * (Polynomial.X : Polynomial K) ^ k)) =
      ∑ k ∈ Finset.range (n + 1), (n.rencontreNumber k : K) * u ^ k :=
    Finset.sum_congr rfl fun k _ ↦ by
      rw [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
        Polynomial.eval_X]
  have hrhs :
      (∑ j ∈ Finset.range (n + 1),
        (Polynomial.evalRingHom u)
          (Polynomial.C (1 / (j.factorial : K)) * (Polynomial.X - 1 : Polynomial K) ^ j)) =
      ∑ j ∈ Finset.range (n + 1), (u - 1) ^ j / (j.factorial : K) :=
    Finset.sum_congr rfl fun j _ ↦ by
      rw [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
        Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one]
      ring
  rw [hlhs, hrhs] at hev
  simpa only [Polynomial.coe_evalRingHom, Polynomial.eval_C] using hev

end PaperLib.Nat

/-! ### Tarnanen's Finite Orthogonality Theorem and Degree-Bound Sharpness -/

namespace PaperLib.Polynomial

open _root_.Polynomial

private noncomputable def rencontreMomentFunctional (R : Type*) [CommRing R] (n : ℕ) :
    R[X] →ₗ[R] R where
  toFun P := ∑ k ∈ Finset.range (n + 1), (n.rencontreNumber k : R) * P.eval (k : R)
  map_add' P Q := by
    simp only [eval_add, mul_add, Finset.sum_add_distrib]
  map_smul' c P := by
    rw [smul_eq_C_mul]
    simp only [eval_mul, eval_C, RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ by ring

section TarnanenRing

variable {R : Type*} [CommRing R]

/-- Tarnanen's finite orthogonality theorem (universal commutative-ring form) for
`PaperLib.Polynomial.monicCharlier`: whenever $r + s \le n$,
$$\sum_{k=0}^n e_k(n)\, c_r^{(1)}(k)\, c_s^{(1)}(k) = \begin{cases} n!\, r! & r = s, \\
0 & r \neq s. \end{cases}$$ -/
theorem sum_rencontreNumber_mul_monicCharlier_eval {n r s : ℕ} (hrs : r + s ≤ n) :
    ∑ k ∈ Finset.range (n + 1),
        (n.rencontreNumber k : R) * (monicCharlier (1 : R) r).eval (k : R) *
          (monicCharlier (1 : R) s).eval (k : R) =
      if r = s then ((n.factorial * r.factorial : ℕ) : R) else 0 := by
  have hL : ∀ m ≤ n,
      rencontreMomentFunctional R n (descPochhammer R m) = (n.factorial : R) * (1 : R) ^ m := by
    intro m hm
    rw [one_pow, mul_one]
    exact Nat.sum_rencontreNumber_mul_descPochhammer_eval R hm
  have horth := monicCharlier_mul_monicCharlier_scaled_moment hL hrs
  simp only [rencontreMomentFunctional, LinearMap.coe_mk, AddHom.coe_mk, eval_mul, one_pow,
    mul_one, ← Nat.cast_mul] at horth
  exact (Finset.sum_congr rfl fun k _ ↦ by ring).trans horth

/-- Tarnanen's finite orthogonality theorem (universal commutative-ring form) for
`PaperLib.Polynomial.reversedCharlier`: whenever $r + s \le n$,
$$\sum_{k=0}^n e_{n - k}(n)\, r_{n,r}(k)\, r_{n,s}(k) = \begin{cases} n!\, r! & r = s, \\
0 & r \neq s. \end{cases}$$ -/
theorem sum_rencontreNumber_sub_mul_reversedCharlier_eval {n r s : ℕ} (hrs : r + s ≤ n) :
    ∑ k ∈ Finset.range (n + 1),
        (n.rencontreNumber (n - k) : R) * (reversedCharlier R n r).eval (k : R) *
          (reversedCharlier R n s).eval (k : R) =
      if r = s then ((n.factorial * r.factorial : ℕ) : R) else 0 := by
  have hrefl := Finset.sum_range_reflect
    (fun k ↦ (n.rencontreNumber k : R) * (monicCharlier (1 : R) r).eval (k : R) *
      (monicCharlier (1 : R) s).eval (k : R)) (n + 1)
  simp only [Nat.add_sub_cancel] at hrefl
  have hcongr :
      ∑ k ∈ Finset.range (n + 1),
        (n.rencontreNumber (n - k) : R) * (reversedCharlier R n r).eval (k : R) *
          (reversedCharlier R n s).eval (k : R) =
      ∑ k ∈ Finset.range (n + 1),
        (n.rencontreNumber (n - k) : R) * (monicCharlier (1 : R) r).eval ((n - k : ℕ) : R) *
          (monicCharlier (1 : R) s).eval ((n - k : ℕ) : R) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [eval_reversedCharlier, eval_reversedCharlier, Nat.cast_sub hkn]
  rw [hcongr, hrefl, sum_rencontreNumber_mul_monicCharlier_eval hrs]

/-- Half-degree specialization ($r \le \lfloor n / 2 \rfloor$, $s \le \lfloor n / 2 \rfloor$) of
`sum_rencontreNumber_mul_monicCharlier_eval` over any commutative ring `R`. -/
theorem sum_rencontreNumber_mul_monicCharlier_eval_of_le_half {n r s : ℕ} (hr : r ≤ n / 2)
    (hs : s ≤ n / 2) :
    ∑ k ∈ Finset.range (n + 1),
        (n.rencontreNumber k : R) * (monicCharlier (1 : R) r).eval (k : R) *
          (monicCharlier (1 : R) s).eval (k : R) =
      if r = s then ((n.factorial * r.factorial : ℕ) : R) else 0 :=
  sum_rencontreNumber_mul_monicCharlier_eval (by omega)

/-- Half-degree specialization ($r \le \lfloor n / 2 \rfloor$, $s \le \lfloor n / 2 \rfloor$) of
`sum_rencontreNumber_sub_mul_reversedCharlier_eval` over any commutative ring `R`. -/
theorem sum_rencontreNumber_sub_mul_reversedCharlier_eval_of_le_half {n r s : ℕ} (hr : r ≤ n / 2)
    (hs : s ≤ n / 2) :
    ∑ k ∈ Finset.range (n + 1),
        (n.rencontreNumber (n - k) : R) * (reversedCharlier R n r).eval (k : R) *
          (reversedCharlier R n s).eval (k : R) =
      if r = s then ((n.factorial * r.factorial : ℕ) : R) else 0 :=
  sum_rencontreNumber_sub_mul_reversedCharlier_eval (by omega)

end TarnanenRing

section TarnanenCharZero

variable {K : Type*} [Field K] [CharZero K]

/-- Normalized Tarnanen finite orthogonality over any characteristic-zero field $K$ for
`PaperLib.Polynomial.monicCharlier` under $r + s \le n$:
$$\frac{1}{n!} \sum_{k=0}^n e_k(n)\, c_r^{(1)}(k)\, c_s^{(1)}(k) = \begin{cases} r! & r = s, \\
0 & r \neq s. \end{cases}$$ -/
theorem inv_factorial_sum_rencontreNumber_mul_monicCharlier {n r s : ℕ} (hrs : r + s ≤ n) :
    (1 / (n.factorial : K)) *
        ∑ k ∈ Finset.range (n + 1),
          (n.rencontreNumber k : K) * (monicCharlier (1 : K) r).eval (k : K) *
            (monicCharlier (1 : K) s).eval (k : K) =
      if r = s then (r.factorial : K) else 0 := by
  have hnf : (n.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  rw [sum_rencontreNumber_mul_monicCharlier_eval hrs]
  split_ifs
  · rw [Nat.cast_mul, ← mul_assoc, one_div_mul_cancel hnf, one_mul]
  · rw [mul_zero]

/-- Normalized Tarnanen finite orthogonality over any characteristic-zero field $K$ for
`PaperLib.Polynomial.monicCharlier` when $r \le \lfloor n / 2 \rfloor$ and
$s \le \lfloor n / 2 \rfloor$. -/
theorem inv_factorial_sum_rencontreNumber_mul_monicCharlier_of_le_half {n r s : ℕ}
    (hr : r ≤ n / 2) (hs : s ≤ n / 2) :
    (1 / (n.factorial : K)) *
        ∑ k ∈ Finset.range (n + 1),
          (n.rencontreNumber k : K) * (monicCharlier (1 : K) r).eval (k : K) *
            (monicCharlier (1 : K) s).eval (k : K) =
      if r = s then (r.factorial : K) else 0 :=
  inv_factorial_sum_rencontreNumber_mul_monicCharlier (by omega)

/-- Normalized Tarnanen finite orthogonality over any characteristic-zero field $K$ for
`PaperLib.Polynomial.reversedCharlier` with reflected weight $e_{n - k}(n)$ under $r + s \le n$:
$$\frac{1}{n!} \sum_{k=0}^n e_{n - k}(n)\, r_{n,r}(k)\, r_{n,s}(k) = \begin{cases} r! & r = s, \\
0 & r \neq s. \end{cases}$$ -/
theorem inv_factorial_sum_rencontreNumber_sub_mul_reversedCharlier {n r s : ℕ} (hrs : r + s ≤ n) :
    (1 / (n.factorial : K)) *
        ∑ k ∈ Finset.range (n + 1),
          (n.rencontreNumber (n - k) : K) * (reversedCharlier K n r).eval (k : K) *
            (reversedCharlier K n s).eval (k : K) =
      if r = s then (r.factorial : K) else 0 := by
  have hnf : (n.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  rw [sum_rencontreNumber_sub_mul_reversedCharlier_eval hrs]
  split_ifs
  · rw [Nat.cast_mul, ← mul_assoc, one_div_mul_cancel hnf, one_mul]
  · rw [mul_zero]

/-- Normalized Tarnanen finite orthogonality over any characteristic-zero field $K$ for
`PaperLib.Polynomial.reversedCharlier` when $r \le \lfloor n / 2 \rfloor$ and
$s \le \lfloor n / 2 \rfloor$. -/
theorem inv_factorial_sum_rencontreNumber_sub_mul_reversedCharlier_of_le_half {n r s : ℕ}
    (hr : r ≤ n / 2) (hs : s ≤ n / 2) :
    (1 / (n.factorial : K)) *
        ∑ k ∈ Finset.range (n + 1),
          (n.rencontreNumber (n - k) : K) * (reversedCharlier K n r).eval (k : K) *
            (reversedCharlier K n s).eval (k : K) =
      if r = s then (r.factorial : K) else 0 :=
  inv_factorial_sum_rencontreNumber_sub_mul_reversedCharlier (by omega)

end TarnanenCharZero

section TarnanenReal

/-- Normalized real Tarnanen finite orthogonality for `PaperLib.Polynomial.monicCharlier` under
$r + s \le n$. -/
theorem inv_factorial_sum_rencontreNumber_mul_monicCharlier_real {n r s : ℕ} (hrs : r + s ≤ n) :
    (1 / (n.factorial : ℝ)) *
        ∑ k ∈ Finset.range (n + 1),
          (n.rencontreNumber k : ℝ) * (monicCharlier (1 : ℝ) r).eval (k : ℝ) *
            (monicCharlier (1 : ℝ) s).eval (k : ℝ) =
      if r = s then (r.factorial : ℝ) else 0 :=
  inv_factorial_sum_rencontreNumber_mul_monicCharlier hrs

/-- Normalized real Tarnanen finite orthogonality for `PaperLib.Polynomial.monicCharlier` when
$r \le \lfloor n / 2 \rfloor$ and $s \le \lfloor n / 2 \rfloor$. -/
theorem inv_factorial_sum_rencontreNumber_mul_monicCharlier_real_of_le_half {n r s : ℕ}
    (hr : r ≤ n / 2) (hs : s ≤ n / 2) :
    (1 / (n.factorial : ℝ)) *
        ∑ k ∈ Finset.range (n + 1),
          (n.rencontreNumber k : ℝ) * (monicCharlier (1 : ℝ) r).eval (k : ℝ) *
            (monicCharlier (1 : ℝ) s).eval (k : ℝ) =
      if r = s then (r.factorial : ℝ) else 0 :=
  inv_factorial_sum_rencontreNumber_mul_monicCharlier_of_le_half hr hs

/-- Normalized real Tarnanen finite orthogonality for `PaperLib.Polynomial.reversedCharlier` with
reflected weight $e_{n - k}(n)$ under $r + s \le n$. -/
theorem inv_factorial_sum_rencontreNumber_sub_mul_reversedCharlier_real {n r s : ℕ}
    (hrs : r + s ≤ n) :
    (1 / (n.factorial : ℝ)) *
        ∑ k ∈ Finset.range (n + 1),
          (n.rencontreNumber (n - k) : ℝ) * (reversedCharlier ℝ n r).eval (k : ℝ) *
            (reversedCharlier ℝ n s).eval (k : ℝ) =
      if r = s then (r.factorial : ℝ) else 0 :=
  inv_factorial_sum_rencontreNumber_sub_mul_reversedCharlier hrs

/-- Normalized real Tarnanen finite orthogonality for `PaperLib.Polynomial.reversedCharlier` with
reflected weight $e_{n - k}(n)$ when $r \le \lfloor n / 2 \rfloor$ and
$s \le \lfloor n / 2 \rfloor$. -/
theorem inv_factorial_sum_rencontreNumber_sub_mul_reversedCharlier_real_of_le_half {n r s : ℕ}
    (hr : r ≤ n / 2) (hs : s ≤ n / 2) :
    (1 / (n.factorial : ℝ)) *
        ∑ k ∈ Finset.range (n + 1),
          (n.rencontreNumber (n - k) : ℝ) * (reversedCharlier ℝ n r).eval (k : ℝ) *
            (reversedCharlier ℝ n s).eval (k : ℝ) =
      if r = s then (r.factorial : ℝ) else 0 :=
  inv_factorial_sum_rencontreNumber_sub_mul_reversedCharlier_of_le_half hr hs

/-- Non-degenerate degree-bound sharpness witness at $n = 3, r = 2, s = 2$ ($r + s = 4 > 3$): the
normalized rencontre pairing of `monicCharlier (1 : ℝ) 2` with itself equals `1`. -/
theorem inv_factorial_sum_rencontreNumber_three_monicCharlier_two :
    (1 / (Nat.factorial 3 : ℝ)) *
        ∑ k ∈ Finset.range 4,
          ((Nat.rencontreNumber 3 k : ℝ) * (monicCharlier (1 : ℝ) 2).eval (k : ℝ) *
            (monicCharlier (1 : ℝ) 2).eval (k : ℝ)) = 1 := by
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.rencontreNumber_three_zero, Nat.rencontreNumber_three_one,
    Nat.rencontreNumber_three_two, Nat.rencontreNumber_three_three, monicCharlier_one_two]
  norm_num [Nat.factorial]

/-- Sharpness corollary at $n = 3, r = s = 2$: the normalized rencontre pairing of
`monicCharlier (1 : ℝ) 2` with itself does not equal `2!`. -/
theorem inv_factorial_sum_rencontreNumber_three_monicCharlier_two_ne :
    (1 / (Nat.factorial 3 : ℝ)) *
        ∑ k ∈ Finset.range 4,
          ((Nat.rencontreNumber 3 k : ℝ) * (monicCharlier (1 : ℝ) 2).eval (k : ℝ) *
            (monicCharlier (1 : ℝ) 2).eval (k : ℝ)) ≠ (Nat.factorial 2 : ℝ) := by
  rw [inv_factorial_sum_rencontreNumber_three_monicCharlier_two]
  norm_num [Nat.factorial]

/-- Non-degenerate degree-bound sharpness witness for `reversedCharlier ℝ 3 2` at
$n = 3, r = s = 2$ ($r + s = 4 > 3$): the normalized reflected rencontre pairing equals `1`. -/
theorem inv_factorial_sum_rencontreNumber_three_reversedCharlier_two :
    (1 / (Nat.factorial 3 : ℝ)) *
        ∑ k ∈ Finset.range 4,
          ((Nat.rencontreNumber 3 (3 - k) : ℝ) * (reversedCharlier ℝ 3 2).eval (k : ℝ) *
            (reversedCharlier ℝ 3 2).eval (k : ℝ)) = 1 := by
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [eval_reversedCharlier, monicCharlier_one_two, show 3 - 0 = 3 from rfl,
    show 3 - 1 = 2 from rfl, show 3 - 2 = 1 from rfl, show 3 - 3 = 0 from rfl,
    Nat.rencontreNumber_three_zero, Nat.rencontreNumber_three_one,
    Nat.rencontreNumber_three_two, Nat.rencontreNumber_three_three]
  norm_num [Nat.factorial]

/-- Sharpness corollary for `reversedCharlier ℝ 3 2` at $n = 3, r = s = 2$: the normalized
reflected rencontre pairing does not equal `2!`. -/
theorem inv_factorial_sum_rencontreNumber_three_reversedCharlier_two_ne :
    (1 / (Nat.factorial 3 : ℝ)) *
        ∑ k ∈ Finset.range 4,
          ((Nat.rencontreNumber 3 (3 - k) : ℝ) * (reversedCharlier ℝ 3 2).eval (k : ℝ) *
            (reversedCharlier ℝ 3 2).eval (k : ℝ)) ≠ (Nat.factorial 2 : ℝ) := by
  rw [inv_factorial_sum_rencontreNumber_three_reversedCharlier_two]
  norm_num [Nat.factorial]

end TarnanenReal

end PaperLib.Polynomial
