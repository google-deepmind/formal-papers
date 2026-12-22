module

public import Mathlib.AlgebraicGeometry.EllipticCurve.Weierstrass
public import Mathlib.NumberTheory.NumberField.ClassNumber
public import TauCeti.NumberTheory.NumberField.Quadratic.Model

import TauCeti.Algebra.Squarefree
import TauCeti.NumberTheory.NumberField.Quadratic.Norm
import TauCeti.NumberTheory.NumberField.Quadratic.Units

/-!
# Lebesgue–Nagell Curves $x^2 + D = y^n$, Congruence Obstructions, and Quadratic Descent

For $D \in \mathbb{Z}$ and $n \in \mathbb{N}$, this module develops Layer 3 infrastructure for the
Lebesgue–Nagell equation $x^2 + D = y^n$:

1. **Integral points and squarefree decomposition**: `Int.IsLebesgueNagellPoint`, sign
   symmetries, and positive decomposition $D = c^2 d$ with $d > 0$ squarefree.
2. **Parity and congruence obstructions (even $y$)**: for $x^2 + D = y^n$ with $y$ even and
   $\gcd(x, y) = 1$, $x$ is odd, $2^n \mid x^2 + D$, $D \equiv -1 \pmod 4$ ($n \ge 2$),
   $D \equiv -1 \pmod 8$ ($n \ge 3$), and for $D = c^2 d$, $c$ is odd and $d \equiv 7 \pmod 8$.
3. **Odd-$y$ ideal factorization and imaginary quadratic descent**: in $K = \mathbb{Q}(\sqrt{-d})$
   ($d \ge 1$ squarefree), coprime odd-$y$ solutions give $(x + c\sqrt{-d}) = \mathfrak{P}^n$ in
   $\mathcal{O}_K$; when $\gcd(n, 6 |\mathrm{Cl}(\mathcal{O}_K)|) = 1$, torsion units are $n$-th
   powers and Lucas parity ($2 \mid L_m \iff 3 \mid m$) excludes half-integers, yielding
   $x + c\sqrt{-d} = (u + v\sqrt{-d})^n$ in $\mathbb{Z}[\sqrt{-d}]$ with $y = u^2 + d v^2$,
   $u \mid x$, $v \mid c$, and $\gcd(u, d v) = 1$.
4. **Exponent $n = 3$ Frey–Mordell cubic**: `WeierstrassCurve.lebesgueNagellCubic`
   $Y^2 = X^3 - 3 y X + 2 x$ has $c_4 = 144 y$, $c_6 = -1728 x$, $\Delta = 1728 D$, minimal twist
   $(9 y)^3 - (-27 x)^2 = 729 D$, and $j = 1728 y^3 / D$.
5. **Exponent $n = 4$ factorization**: $(y^2 - x)(y^2 + x) = D$ with
   $\gcd(y^2 - x, y^2 + x) \in \{1, 2\}$ when $\gcd(x, y) = 1$.
6. **Witnesses and sharpness (under standard Lean axioms)**: Ramanujan–Nagell points $(1, 2)$ ($n =
   3$) and $(11, 2)$
   ($n = 7$) at $D = 7$, negative witness $(0, 2)$, and sharpness for $n \ge 3$, $\gcd(x, y) = 1$,
   and $3 \nmid n$.

## References

* Michael A. Bennett, Samir Siksek, *Differences between perfect powers : the Lebesgue-Nagell
  Equation*, arXiv:2109.09128 (2021) (source licensed under CC BY 4.0).
-/

public section

namespace Int

/-! ### Integral point predicate, symmetries, and squarefree decomposition -/

/-- A pair $(x, y) \in \mathbb{Z}^2$ is a Lebesgue–Nagell integral point of parameter
$D \in \mathbb{Z}$ and exponent $n \in \mathbb{N}$ if $x^2 + D = y^n$. -/
@[expose] def IsLebesgueNagellPoint (D x y : ℤ) (n : ℕ) : Prop :=
  x ^ 2 + D = y ^ n

/-- Definitional unfolding of `Int.IsLebesgueNagellPoint`. -/
theorem isLebesgueNagellPoint_def (D x y : ℤ) (n : ℕ) :
    IsLebesgueNagellPoint D x y n = (x ^ 2 + D = y ^ n) := rfl

/-- Characterization of `Int.IsLebesgueNagellPoint`. -/
@[simp, grind =]
theorem isLebesgueNagellPoint_iff {D x y : ℤ} {n : ℕ} :
    IsLebesgueNagellPoint D x y n ↔ x ^ 2 + D = y ^ n := Iff.rfl

/-- Sign symmetry in $x$: $(-x, y)$ is a Lebesgue–Nagell point if and only if $(x, y)$ is. -/
theorem isLebesgueNagellPoint_neg_left_iff {D x y : ℤ} {n : ℕ} :
    IsLebesgueNagellPoint D (-x) y n ↔ IsLebesgueNagellPoint D x y n := by
  simp

/-- Sign symmetry in $y$ for even exponents $n$: $(x, -y)$ is a Lebesgue–Nagell point if and only
if $(x, y)$ is. -/
theorem isLebesgueNagellPoint_neg_right_iff_of_even {D x y : ℤ} {n : ℕ} (hn : Even n) :
    IsLebesgueNagellPoint D x (-y) n ↔ IsLebesgueNagellPoint D x y n := by
  simp [hn.neg_pow]

/-- Every positive integer $D > 0$ decomposes as $D = c^2 d$ with $c > 0$, $d > 0$, and $d$
squarefree. -/
theorem exists_pos_sq_mul_squarefree {D : ℤ} (hD : 0 < D) :
    ∃ c d : ℤ, 0 < c ∧ 0 < d ∧ Squarefree d ∧ D = c ^ 2 * d := by
  obtain ⟨b, d, hDb, hd_sf⟩ := exists_sq_mul_squarefree D
  have hb_ne : b ≠ 0 := by
    rintro rfl
    simp at hDb
    omega
  refine ⟨|b|, d, abs_pos.mpr hb_ne, ?_, hd_sf, ?_⟩
  · have hb2 : 0 < b ^ 2 := sq_pos_of_ne_zero hb_ne
    nlinarith
  · rw [sq_abs, hDb]

/-! ### Parity and congruence constraints for even $y$ -/

private lemma odd_of_isCoprime_of_even {x y : ℤ} (hcop : IsCoprime x y) (hy : Even y) : Odd x := by
  rw [← Int.not_even_iff_odd]
  rintro ⟨u, rfl⟩
  obtain ⟨r, s, hrs⟩ := hcop; obtain ⟨v, rfl⟩ := hy
  have h2 : (2 : ℤ) ∣ 1 := ⟨r * u + s * v, by linarith⟩
  omega

/-- When $y$ is even, any Lebesgue–Nagell point $x^2 + D = y^n$ satisfies $2^n \mid x^2 + D$. -/
theorem IsLebesgueNagellPoint.two_pow_dvd_sq_add {D x y : ℤ} {n : ℕ}
    (h : IsLebesgueNagellPoint D x y n) (hy : Even y) : (2 : ℤ) ^ n ∣ x ^ 2 + D := by
  obtain ⟨k, rfl⟩ := hy
  rw [isLebesgueNagellPoint_iff.mp h, show k + k = 2 * k by ring, mul_pow]
  exact dvd_mul_right _ _

/-- If $x^2 + D = y^n$ with $y$ even, $\gcd(x, y) = 1$, and $n \ge 2$, then $x$ is odd and
$D \equiv -1 \pmod 4$. -/
theorem IsLebesgueNagellPoint.modEq_neg_one_mod_four_of_even {D x y : ℤ} {n : ℕ}
    (h : IsLebesgueNagellPoint D x y n) (hy : Even y) (hcop : IsCoprime x y) (hn : 2 ≤ n) :
    Odd x ∧ D ≡ -1 [ZMOD 4] := by
  have hx : Odd x := odd_of_isCoprime_of_even hcop hy
  refine ⟨hx, ?_⟩
  have h4_dvd : (4 : ℤ) ∣ x ^ 2 + D :=
    dvd_trans (show (4 : ℤ) ∣ (2 : ℤ) ^ n by simpa using pow_dvd_pow (2 : ℤ) hn)
      (h.two_pow_dvd_sq_add hy)
  obtain ⟨k, rfl⟩ := hx
  have h4_sq : (4 : ℤ) ∣ (2 * k + 1) ^ 2 - 1 := ⟨k ^ 2 + k, by ring⟩
  rw [Int.ModEq, Int.emod_eq_emod_iff_emod_sub_eq_zero, Int.emod_eq_zero_of_dvd]
  rw [show D - (-1) = (D + (2 * k + 1) ^ 2) - ((2 * k + 1) ^ 2 - 1) by ring, add_comm D]
  exact Int.dvd_sub h4_dvd h4_sq

/-- If $x^2 + D = y^n$ with $y$ even, $\gcd(x, y) = 1$, and $n \ge 3$, then $x$ is odd and
$D \equiv -1 \pmod 8$. -/
theorem IsLebesgueNagellPoint.modEq_neg_one_mod_eight_of_even {D x y : ℤ} {n : ℕ}
    (h : IsLebesgueNagellPoint D x y n) (hy : Even y) (hcop : IsCoprime x y) (hn : 3 ≤ n) :
    Odd x ∧ D ≡ -1 [ZMOD 8] := by
  have hx : Odd x := odd_of_isCoprime_of_even hcop hy
  refine ⟨hx, ?_⟩
  have h8_dvd : (8 : ℤ) ∣ x ^ 2 + D :=
    dvd_trans (show (8 : ℤ) ∣ (2 : ℤ) ^ n by simpa using pow_dvd_pow (2 : ℤ) hn)
      (h.two_pow_dvd_sq_add hy)
  rw [Int.ModEq, Int.emod_eq_emod_iff_emod_sub_eq_zero, Int.emod_eq_zero_of_dvd]
  rw [show D - (-1) = (x ^ 2 + D) - (x ^ 2 - 1) by ring]
  exact Int.dvd_sub h8_dvd (Int.eight_dvd_sq_sub_one_of_odd hx)

/-- If $x^2 + c^2 d = y^n$ with $y$ even, $\gcd(x, y) = 1$, and $n \ge 3$, then $c$ is odd and
$d \equiv 7 \pmod 8$. -/
theorem IsLebesgueNagellPoint.odd_and_modEq_seven_of_eq_sq_mul_of_even {D c d x y : ℤ} {n : ℕ}
    (h : IsLebesgueNagellPoint D x y n) (hD : D = c ^ 2 * d) (hy : Even y)
    (hcop : IsCoprime x y) (hn : 3 ≤ n) :
    Odd c ∧ d ≡ 7 [ZMOD 8] := by
  have hmod : D ≡ -1 [ZMOD 8] := (h.modEq_neg_one_mod_eight_of_even hy hcop hn).2
  have hc_odd : Odd c := by
    rw [← Int.not_even_iff_odd]; rintro ⟨k, rfl⟩
    have h2D : (2 : ℤ) ∣ D := ⟨2 * k ^ 2 * d, by rw [hD]; ring⟩
    rw [Int.ModEq, Int.emod_eq_emod_iff_emod_sub_eq_zero] at hmod
    obtain ⟨m, hm⟩ := Int.dvd_of_emod_eq_zero hmod
    obtain ⟨t, ht⟩ := h2D; omega
  refine ⟨hc_odd, ?_⟩
  have hDd : D ≡ d [ZMOD 8] := by
    rw [Int.ModEq, Int.emod_eq_emod_iff_emod_sub_eq_zero, Int.emod_eq_zero_of_dvd]
    rw [hD, show c ^ 2 * d - d = (c ^ 2 - 1) * d by ring]
    exact (Int.eight_dvd_sq_sub_one_of_odd hc_odd).mul_right d
  exact hDd.symm.trans (hmod.trans (by decide : (-1 : ℤ) ≡ 7 [ZMOD 8]))

/-! ### Lucas parity and odd-$y$ imaginary quadratic descent -/

/-- **Lucas parity lemma**: for any integer sequence $L_m$ satisfying
$L_{m+2} = P L_{m+1} - Q L_m$ with $L_0 = 0$ and $L_1, P, Q$ all odd, $2 \mid L_m$ if and only
if $3 \mid m$. -/
theorem lucas_even_iff_three_dvd {L : ℕ → ℤ} {P Q : ℤ} (h0 : L 0 = 0) (h1 : Odd (L 1))
    (hP : Odd P) (hQ : Odd Q) (hrec : ∀ m : ℕ, L (m + 2) = P * L (m + 1) - Q * L m)
    (m : ℕ) : (2 : ℤ) ∣ L m ↔ 3 ∣ m := by
  have hinv : ∀ k : ℕ, (L k % 2 = 0 ↔ k % 3 = 0) ∧ (L (k + 1) % 2 = 0 ↔ (k + 1) % 3 = 0) := by
    intro k
    induction k with
    | zero =>
      obtain ⟨t, ht⟩ := h1
      have h1m : L 1 % 2 ≠ 0 := by rw [ht]; omega
      exact ⟨by simp [h0], ⟨fun h ↦ absurd h h1m, fun h ↦ by simp at h⟩⟩
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      obtain ⟨p, rfl⟩ := hP; obtain ⟨q, rfl⟩ := hQ
      have hstep : L (k + 2) = 2 * (p * L (k + 1) - q * L k) + (L (k + 1) - L k) := by
        rw [hrec k]; ring
      have hmod : L (k + 2) % 2 = (L (k + 1) - L k) % 2 := by omega
      rcases (by omega : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2) with hk | hk | hk
      · have h_k : L k % 2 = 0 := ih.1.mpr hk
        have h_k1 : L (k + 1) % 2 ≠ 0 := fun h ↦ absurd (ih.2.mp h) (by omega)
        have h_k2 : L (k + 2) % 2 ≠ 0 := by omega
        exact ⟨fun h ↦ absurd h h_k2, fun h ↦ absurd h (by omega)⟩
      · have h_k : L k % 2 ≠ 0 := fun h ↦ absurd (ih.1.mp h) (by omega)
        have h_k1 : L (k + 1) % 2 ≠ 0 := fun h ↦ absurd (ih.2.mp h) (by omega)
        have h_k2 : L (k + 2) % 2 = 0 := by omega
        exact ⟨fun _ ↦ by omega, fun _ ↦ h_k2⟩
      · have h_k : L k % 2 ≠ 0 := fun h ↦ absurd (ih.1.mp h) (by omega)
        have h_k1 : L (k + 1) % 2 = 0 := ih.2.mpr (by omega)
        have h_k2 : L (k + 2) % 2 ≠ 0 := by omega
        exact ⟨fun h ↦ absurd h h_k2, fun h ↦ absurd h (by omega)⟩
  rw [Int.dvd_iff_emod_eq_zero, Nat.dvd_iff_mod_eq_zero]; exact (hinv m).1

/-- Congruence form of `Int.lucas_even_iff_three_dvd`: $L_m \equiv 0 \pmod 2$ if and only if
$3 \mid m$. -/
theorem lucas_modEq_zero_mod_two_iff_three_dvd {L : ℕ → ℤ} {P Q : ℤ} (h0 : L 0 = 0)
    (h1 : Odd (L 1)) (hP : Odd P) (hQ : Odd Q)
    (hrec : ∀ m : ℕ, L (m + 2) = P * L (m + 1) - Q * L m) (m : ℕ) :
    L m ≡ 0 [ZMOD 2] ↔ 3 ∣ m := by
  rw [Int.ModEq, Int.zero_emod, ← Int.dvd_iff_emod_eq_zero]
  exact lucas_even_iff_three_dvd h0 h1 hP hQ hrec m

end Int

namespace QuadraticAlgebra

/-- In the half-integer quadratic ring $\mathbb{Z}[(1 + \sqrt{1 + 4 k})/2]$, any element $z$ with
odd imaginary coordinate and odd norm satisfies $2 \mid \mathrm{im}(z^m) \iff 3 \mid m$. -/
theorem two_dvd_im_pow_iff_three_dvd {k : ℤ} (z : QuadraticAlgebra ℤ k 1)
    (hz_im : Odd z.im) (hz_norm : Odd z.norm) (m : ℕ) :
    (2 : ℤ) ∣ (z ^ m).im ↔ 3 ∣ m := by
  refine Int.lucas_even_iff_three_dvd (L := fun i ↦ (z ^ i).im) (P := z.trace) (Q := z.norm)
    (by simp) (by simpa using hz_im) ?_ hz_norm ?_ m
  · rw [trace_def, one_mul]; obtain ⟨t, ht⟩ := hz_im; exact ⟨z.re + t, by omega⟩
  · intro i
    have hz2 : z ^ (i + 2) = z.trace • z ^ (i + 1) - algebraMap ℤ _ z.norm * z ^ i := by
      calc
        z ^ (i + 2) = z ^ 2 * z ^ i := by rw [pow_add, mul_comm]
        _ = (z.trace • z - algebraMap ℤ _ z.norm) * z ^ i := by rw [sq_eq_trace_smul_sub_norm z]
        _ = z.trace • z ^ (i + 1) - algebraMap ℤ _ z.norm * z ^ i := by
          rw [sub_mul, smul_mul_assoc, ← pow_succ']
    simpa [smul_eq_mul] using congrArg im hz2

end QuadraticAlgebra

namespace Int

section Descent

open NumberField QuadraticAlgebra

private lemma isCoprime_add_sub_of_isCoprime {R : Type*} [CommRing R] {α β : R}
    (h : IsCoprime (α + β) (α * β)) : IsCoprime α β := by
  obtain ⟨u, v, huv⟩ := h; exact ⟨u + v * β, u, by linear_combination huv⟩

private lemma mul_pow_eq_self_of_coprime {G : Type*} [CommGroup G] {u : G} {m n : ℕ}
    (hm : 0 < m) (hum : u ^ m = 1) (hmn : n.Coprime m) : ∃ v : G, v ^ n = u := by
  obtain ⟨r, s, hrs⟩ := Nat.isCoprime_iff_coprime.mpr hmn
  set k : ℕ := (r % (m : ℤ)).toNat
  have hk_nonneg : 0 ≤ r % (m : ℤ) := Int.emod_nonneg r (Int.natCast_pos.mpr hm).ne'
  have hdvd : (m : ℤ) ∣ (k : ℤ) * n - 1 := by
    refine ⟨-((r / m) * n + s), ?_⟩
    rw [Int.toNat_of_nonneg hk_nonneg, Int.emod_def]; linarith
  obtain ⟨q, hq⟩ := hdvd
  refine ⟨u ^ k, ?_⟩
  have hkn_z : ((k * n : ℕ) : ℤ) = 1 + (m : ℤ) * q := by push_cast; linarith
  rw [← pow_mul, ← zpow_natCast, hkn_z, zpow_add, zpow_one, zpow_mul,
    zpow_natCast, hum, one_zpow, mul_one]

private lemma quadraticInt_add_mul_omega (d a b : ℤ) :
    (a : QuadraticAlgebra ℤ (-d) 0) + (b : QuadraticAlgebra ℤ (-d) 0) * omega = ⟨a, b⟩ := by
  ext <;> simp

private lemma quadraticRat_intCast (a : ℚ) (m : ℤ) :
    (m : QuadraticAlgebra ℚ a 0) = ⟨(m : ℚ), 0⟩ := by
  induction m using Int.induction_on with
  | zero => ext <;> simp only [Int.cast_zero, re_zero, im_zero]
  | succ k ih =>
    conv_lhs => rw [Int.cast_add, Int.cast_one, ih]
    ext <;> simp only [re_add, im_add, re_one, im_one, add_zero, Int.cast_add, Int.cast_natCast,
      Int.cast_one]
  | pred k ih =>
    conv_lhs => rw [Int.cast_sub, Int.cast_one, ih]
    ext <;> simp only [re_sub, im_sub, re_one, im_one, sub_zero, Int.cast_sub, Int.cast_neg,
      Int.cast_natCast, Int.cast_one]

private lemma dvd_re_im_pow_quadraticInt (d u v : ℤ) :
    ∀ m : ℕ, ((Even m → u ∣ ((⟨u, v⟩ : QuadraticAlgebra ℤ (-d) 0) ^ m).im) ∧
      (Odd m → u ∣ ((⟨u, v⟩ : QuadraticAlgebra ℤ (-d) 0) ^ m).re)) ∧
      v ∣ ((⟨u, v⟩ : QuadraticAlgebra ℤ (-d) 0) ^ m).im
  | 0 => by simp
  | m + 1 => by
    have ih := dvd_re_im_pow_quadraticInt d u v m
    have hre : ((⟨u, v⟩ : QuadraticAlgebra ℤ (-d) 0) ^ (m + 1)).re =
        ((⟨u, v⟩ : QuadraticAlgebra ℤ (-d) 0) ^ m).re * u -
          d * ((⟨u, v⟩ : QuadraticAlgebra ℤ (-d) 0) ^ m).im * v := by rw [pow_succ, re_mul]; ring
    have him : ((⟨u, v⟩ : QuadraticAlgebra ℤ (-d) 0) ^ (m + 1)).im =
        ((⟨u, v⟩ : QuadraticAlgebra ℤ (-d) 0) ^ m).re * v +
          ((⟨u, v⟩ : QuadraticAlgebra ℤ (-d) 0) ^ m).im * u := by rw [pow_succ, im_mul]; ring
    refine ⟨⟨fun hm1 ↦ ?_, fun hm1 ↦ ?_⟩, ?_⟩
    · rw [Nat.even_add_one] at hm1; rw [him]
      exact dvd_add ((ih.1.2 (Nat.not_even_iff_odd.mp hm1)).mul_right v) (dvd_mul_left u _)
    · rw [Nat.odd_add_one] at hm1; rw [hre]
      refine dvd_sub (dvd_mul_left u _) ?_
      rw [mul_assoc]
      exact ((ih.1.1 (Nat.not_odd_iff_even.mp hm1)).mul_right v).mul_left d
    · rw [him]; exact dvd_add (dvd_mul_left v _) (ih.2.mul_right u)

private lemma coe_pow_quadraticInt (d u v : ℤ) : ∀ m : ℕ,
    (⟨(u : ℚ), (v : ℚ)⟩ : QuadraticAlgebra ℚ ((-d : ℤ) : ℚ) 0) ^ m =
      ⟨(((⟨u, v⟩ : QuadraticAlgebra ℤ (-d) 0) ^ m).re : ℚ),
        (((⟨u, v⟩ : QuadraticAlgebra ℤ (-d) 0) ^ m).im : ℚ)⟩
  | 0 => by rw [pow_zero, pow_zero]; ext <;> simp
  | m + 1 => by
    rw [pow_succ, coe_pow_quadraticInt d u v m, pow_succ]
    ext <;> simp only [re_mul, im_mul] <;> push_cast <;> ring

/-- **Odd-$y$ ideal factorization in $\mathcal{O}_{\mathbb{Q}(\sqrt{-d})}$**: when
$x^2 + c^2 d = y^n$ with $y$ odd and $\gcd(x, y) = 1$, the ideals $(x + c\sqrt{-d})$ and
$(x - c\sqrt{-d})$ in $\mathcal{O}_{\mathbb{Q}(\sqrt{-d})}$ are coprime, and consequently
$(x + c\sqrt{-d}) = \mathfrak{P}^n$ for some ideal $\mathfrak{P}$. -/
theorem IsLebesgueNagellPoint.ideal_span_add_mul_integralSqrt_eq_pow {d c x y : ℤ} {n : ℕ}
    [Fact (¬ IsSquare (-d))] (h : IsLebesgueNagellPoint (c ^ 2 * d) x y n)
    (hy : Odd y) (hcop : IsCoprime x y) :
    IsCoprime
        ((x : 𝓞 (QuadraticAlgebra ℚ ((-d : ℤ) : ℚ) 0)) +
          (c : 𝓞 (QuadraticAlgebra ℚ ((-d : ℤ) : ℚ) 0)) *
            integralSqrt (omega_sq_eq_algebraMap_int (d := -d)))
        ((x : 𝓞 (QuadraticAlgebra ℚ ((-d : ℤ) : ℚ) 0)) -
          (c : 𝓞 (QuadraticAlgebra ℚ ((-d : ℤ) : ℚ) 0)) *
            integralSqrt (omega_sq_eq_algebraMap_int (d := -d))) ∧
      ∃ 𝔓 : Ideal (𝓞 (QuadraticAlgebra ℚ ((-d : ℤ) : ℚ) 0)),
        Ideal.span
          {(x : 𝓞 (QuadraticAlgebra ℚ ((-d : ℤ) : ℚ) 0)) +
            (c : 𝓞 (QuadraticAlgebra ℚ ((-d : ℤ) : ℚ) 0)) *
              integralSqrt (omega_sq_eq_algebraMap_int (d := -d))} = 𝔓 ^ n := by
  set O := 𝓞 (QuadraticAlgebra ℚ ((-d : ℤ) : ℚ) 0)
  set θ : O := integralSqrt (omega_sq_eq_algebraMap_int (d := -d))
  set α : O := (x : O) + (c : O) * θ
  set β : O := (x : O) - (c : O) * θ
  have hθ2 : θ ^ 2 = -(d : O) := by
    rw [gen_sq (minpoly_integralSqrt_omega (d := -d)), map_neg, eq_intCast]
  have hprod : α * β = (y : O) ^ n := by
    have hZ : x ^ 2 + c ^ 2 * d = y ^ n := isLebesgueNagellPoint_iff.mp h
    have hO : ((x ^ 2 + c ^ 2 * d : ℤ) : O) = ((y ^ n : ℤ) : O) := congrArg Int.cast hZ
    push_cast at hO
    calc
      α * β = (x : O) ^ 2 - (c : O) ^ 2 * θ ^ 2 := by ring
      _ = (x : O) ^ 2 + (c : O) ^ 2 * (d : O) := by rw [hθ2]; ring
      _ = (y : O) ^ n := hO
  have h2x_y : IsCoprime (2 * x) (y ^ n) :=
    (IsCoprime.mul_left (Int.isCoprime_two_left.mpr hy) hcop).pow_right
  have hcop_αβ : IsCoprime α β := by
    apply isCoprime_add_sub_of_isCoprime
    have hsum : α + β = ((2 * x : ℤ) : O) := by push_cast; ring
    rw [hsum, hprod, ← Int.cast_pow]; exact h2x_y.intCast
  refine ⟨hcop_αβ, ?_⟩
  have hI_cop : IsUnit (GCDMonoid.gcd (Ideal.span {α}) (Ideal.span {β})) := by
    rw [Ideal.gcd_eq_sup, Ideal.isUnit_iff, Ideal.eq_top_iff_one, Submodule.mem_sup]
    obtain ⟨u, v, huv⟩ := hcop_αβ
    exact ⟨u * α, Ideal.mul_mem_left _ _ (Ideal.subset_span rfl),
      v * β, Ideal.mul_mem_left _ _ (Ideal.subset_span rfl), huv⟩
  have hI_mul : Ideal.span {α} * Ideal.span {β} = (Ideal.span {(y : O)}) ^ n := by
    rw [Ideal.span_singleton_mul_span_singleton, hprod, Ideal.span_singleton_pow]
  exact exists_eq_pow_of_mul_eq_pow hI_cop hI_mul

/-- **Algebraic-integer power descent in $\mathcal{O}_{\mathbb{Q}(\sqrt{-d})}$**: when
$d \ge 1$, $x^2 + c^2 d = y^n$ with $y$ odd, $\gcd(x, y) = 1$, $2 \nmid n$, $3 \nmid n$, and
$\gcd(n, |\mathrm{Cl}(\mathcal{O}_K)|) = 1$, there exists $\gamma \in \mathcal{O}_K$ such that
$x + c \omega = \gamma^n$ in $K = \mathbb{Q}(\sqrt{-d})$. -/
theorem IsLebesgueNagellPoint.exists_ringOfIntegers_pow_eq_add_mul_omega {d c x y : ℤ} {n : ℕ}
    [Fact (¬ IsSquare (-d))] (hd_pos : 1 ≤ d) (h : IsLebesgueNagellPoint (c ^ 2 * d) x y n)
    (hy : Odd y) (hcop : IsCoprime x y) (hn2 : ¬ 2 ∣ n) (hn3 : ¬ 3 ∣ n)
    (hn_cl : n.Coprime (Fintype.card (ClassGroup (𝓞 (QuadraticAlgebra ℚ ((-d : ℤ) : ℚ) 0))))) :
    ∃ γ : 𝓞 (QuadraticAlgebra ℚ ((-d : ℤ) : ℚ) 0),
      ((x : QuadraticAlgebra ℚ ((-d : ℤ) : ℚ) 0) +
        (c : QuadraticAlgebra ℚ ((-d : ℤ) : ℚ) 0) * QuadraticAlgebra.omega) =
        (γ : QuadraticAlgebra ℚ ((-d : ℤ) : ℚ) 0) ^ n := by
  set K := QuadraticAlgebra ℚ ((-d : ℤ) : ℚ) 0
  set θ : 𝓞 K := integralSqrt (omega_sq_eq_algebraMap_int (d := -d))
  obtain ⟨_, 𝔓, h𝔓⟩ := h.ideal_span_add_mul_integralSqrt_eq_pow hy hcop
  obtain ⟨δ, hδ⟩ := Ideal.IsPrincipal.of_isPrincipal_pow_of_coprime hn_cl ⟨_, h𝔓.symm⟩
  have hspan_eq : Ideal.span {(x : 𝓞 K) + (c : 𝓞 K) * θ} = Ideal.span {δ ^ n} := by
    rw [h𝔓, hδ, Ideal.submodule_span_eq, Ideal.span_singleton_pow]
  obtain ⟨u, hu⟩ := Ideal.span_singleton_eq_span_singleton.mp hspan_eq.symm
  have htc : IsTotallyComplex K := isTotallyComplex_iff.mpr (by exact_mod_cast (by omega : -d < 0))
  have hfin : Module.finrank ℚ K = 2 := QuadraticAlgebra.finrank_eq_two _ _
  have hu_tor : u ∈ NumberField.Units.torsion K := by
    rw [TauCeti.NumberField.Units.torsion_eq_top_of_isTotallyComplex hfin]; exact Subgroup.mem_top u
  have hum : u ^ NumberField.Units.torsionOrder K = 1 :=
    NumberField.Units.pow_torsionOrder_eq_one K hu_tor
  have hm_cases := TauCeti.NumberField.Units.torsionOrder_eq_two_or_four_or_six hfin.le
  have hcop_nm : n.Coprime (NumberField.Units.torsionOrder K) := by
    have h2 : n.Coprime 2 := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hn2 |>.symm
    have h3 : n.Coprime 3 := (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr hn3 |>.symm
    rcases hm_cases with h | h | h <;> rw [h]
    · exact h2
    · exact h2.pow_right 2
    · exact h2.mul_right h3
  obtain ⟨v, hv⟩ := mul_pow_eq_self_of_coprime
    (by rcases hm_cases with h | h | h <;> omega) hum hcop_nm
  refine ⟨δ * (v : 𝓞 K), ?_⟩
  have hγn : (δ * (v : 𝓞 K)) ^ n = (x : 𝓞 K) + (c : 𝓞 K) * θ := by
    rw [mul_pow, ← Units.val_pow_eq_pow_val, hv, hu]
  have hcoe := congrArg (algebraMap (𝓞 K) K) hγn
  simp only [map_pow, map_add, map_mul, map_intCast, θ] at hcoe
  rw [algebraMap_integralSqrt] at hcoe
  exact hcoe.symm

/-- **Full $\mathbb{Z}[\sqrt{-d}]$ descent for odd-$y$ Lebesgue–Nagell points**: when $d \ge 1$ is
squarefree, $x^2 + c^2 d = y^n$ with $y$ odd, $\gcd(x, y) = 1$, $2 \nmid n$, $3 \nmid n$, and
$\gcd(n, |\mathrm{Cl}(\mathcal{O}_K)|) = 1$, there exist integers $u, v \in \mathbb{Z}$ such
that $x + c\sqrt{-d} = (u + v\sqrt{-d})^n$ in $\mathbb{Z}[\sqrt{-d}]$, $y = u^2 + d v^2$,
$u \mid x$, $v \mid c$, and $\gcd(u, d v) = 1$. -/
theorem IsLebesgueNagellPoint.exists_quadraticInt_pow_eq {d c x y : ℤ} {n : ℕ}
    [Fact (¬ IsSquare (-d))] (hd_pos : 1 ≤ d) (hsf : Squarefree d)
    (h : IsLebesgueNagellPoint (c ^ 2 * d) x y n) (hy : Odd y) (hcop : IsCoprime x y)
    (hn2 : ¬ 2 ∣ n) (hn3 : ¬ 3 ∣ n)
    (hn_cl : n.Coprime (Fintype.card (ClassGroup (𝓞 (QuadraticAlgebra ℚ ((-d : ℤ) : ℚ) 0))))) :
    ∃ u v : ℤ,
      ((x : QuadraticAlgebra ℤ (-d) 0) +
        (c : QuadraticAlgebra ℤ (-d) 0) * QuadraticAlgebra.omega) =
        ((u : QuadraticAlgebra ℤ (-d) 0) +
          (v : QuadraticAlgebra ℤ (-d) 0) * QuadraticAlgebra.omega) ^ n ∧
      y = u ^ 2 + d * v ^ 2 ∧ u ∣ x ∧ v ∣ c ∧ IsCoprime u (d * v) := by
  set K := QuadraticAlgebra ℚ ((-d : ℤ) : ℚ) 0
  obtain ⟨γ, hγ⟩ := h.exists_ringOfIntegers_pow_eq_add_mul_omega hd_pos hy hcop hn2 hn3 hn_cl
  have hsf_neg : Squarefree (-d) := hsf.neg
  set θ : 𝓞 K := integralSqrt (omega_sq_eq_algebraMap_int (d := -d))
  set α : 𝓞 K := (x : 𝓞 K) + (c : 𝓞 K) * θ
  have hα_coe : (α : QuadraticAlgebra ℚ ((-d : ℤ) : ℚ) 0) =
      (x : QuadraticAlgebra ℚ ((-d : ℤ) : ℚ) 0) +
        (c : QuadraticAlgebra ℚ ((-d : ℤ) : ℚ) 0) * QuadraticAlgebra.omega := by
    simp only [α, map_add, map_mul, map_intCast, θ]; rw [algebraMap_integralSqrt]
  have hα_re : (α : K).re = (x : ℚ) := by
    rw [hα_coe, quadraticRat_intCast _ x, quadraticRat_intCast _ c, re_add, re_mul, re_omega,
      im_omega]; dsimp only; ring
  have hα_im : (α : K).im = (c : ℚ) := by
    rw [hα_coe, quadraticRat_intCast _ x, quadraticRat_intCast _ c, im_add, im_mul, re_omega,
      im_omega]; dsimp only; ring
  have hγα : γ ^ n = α := RingOfIntegers.coe_injective (by
    change ((γ : K) ^ n) = (α : K); rw [hα_coe, hγ])
  have huv_ex : ∃ u v : ℤ,
      ((x : QuadraticAlgebra ℤ (-d) 0) +
        (c : QuadraticAlgebra ℤ (-d) 0) * QuadraticAlgebra.omega) =
        ((u : QuadraticAlgebra ℤ (-d) 0) +
          (v : QuadraticAlgebra ℤ (-d) 0) * QuadraticAlgebra.omega) ^ n := by
    by_cases hd4 : (-d : ℤ) % 4 = 1
    · set e := ringOfIntegersEquivHalf hsf_neg hd4
      set z : QuadraticAlgebra ℤ ((-d - 1) / 4) 1 := e γ
      have hzn_α : z ^ n = e α := by rw [← map_pow, hγα]
      have hz_even : (2 : ℤ) ∣ z.im := by
        by_contra hodd_im
        rw [← even_iff_two_dvd, Int.not_even_iff_odd] at hodd_im
        have hnorm_α : Algebra.norm ℤ α = y ^ n := by
          rw [show α = (x : 𝓞 K) + (c : 𝓞 K) * θ from rfl]
          rw [TauCeti.NumberField.norm_int_add_mul_gen (minpoly_integralSqrt_omega (d := -d))
            (adjoin_integralSqrt_omega (d := -d))]
          have hZ : x ^ 2 + c ^ 2 * d = y ^ n := isLebesgueNagellPoint_iff.mp h
          linear_combination hZ
        have hnorm_γ : Algebra.norm ℤ γ = z.norm := by
          rw [← e.symm_apply_apply γ, norm_ringOfIntegersEquivHalf_symm hsf_neg hd4,
            QuadraticAlgebra.norm_def]; ring
        have hnorm_pow : z.norm ^ n = y ^ n := by rw [← hnorm_γ, ← map_pow, hγα, hnorm_α]
        have hnorm_odd : Odd z.norm := by
          rw [← Int.not_even_iff_odd]; intro hev
          have hpow_ev : Even (z.norm ^ n) :=
            hev.pow_of_ne_zero (fun hn0 ↦ hn2 (hn0 ▸ dvd_zero 2))
          rw [hnorm_pow] at hpow_ev
          exact (Int.not_even_iff_odd.mpr hy) ((Int.even_pow.mp hpow_ev).1)
        have hzn_im_even : (2 : ℤ) ∣ (z ^ n).im := by
          refine ⟨c, ?_⟩
          have him_q := ringOfIntegersEquivHalf_apply_im hsf_neg hd4 α
          rw [hα_im] at him_q
          rw [hzn_α, show (e α).im = 2 * c by exact_mod_cast him_q]
        exact hn3 ((two_dvd_im_pow_iff_three_dvd z hodd_im hnorm_odd n).mp hzn_im_even)
      obtain ⟨v, hv⟩ := hz_even
      refine ⟨z.re + v, v, ?_⟩
      have hγ_coe : (γ : K) = ⟨((z.re + v : ℤ) : ℚ), (v : ℚ)⟩ := by
        have hz_symm : γ = e.symm z := (e.symm_apply_apply γ).symm
        rw [hz_symm, ringOfIntegersEquivHalf_symm_apply_coe hsf_neg hd4, hv]
        ext <;> push_cast <;> ring
      have hα_mk : (α : K) = ⟨(x : ℚ), (c : ℚ)⟩ := QuadraticAlgebra.ext hα_re hα_im
      have hα_eq : (⟨(x : ℚ), (c : ℚ)⟩ : K) = (⟨((z.re + v : ℤ) : ℚ), (v : ℚ)⟩ : K) ^ n := by
        rw [← hα_mk, ← hγα, ← hγ_coe]; rfl
      have hcoe_q := coe_pow_quadraticInt d (z.re + v) v n
      rw [quadraticInt_add_mul_omega, quadraticInt_add_mul_omega]
      exact QuadraticAlgebra.ext
        (by have h1 := congrArg QuadraticAlgebra.re (hα_eq.trans hcoe_q)
            dsimp only at h1; exact_mod_cast h1)
        (by have h1 := congrArg QuadraticAlgebra.im (hα_eq.trans hcoe_q)
            dsimp only at h1; exact_mod_cast h1)
    · set e := ringOfIntegersEquiv hsf_neg hd4
      set z : QuadraticAlgebra ℤ (-d) 0 := e γ
      refine ⟨z.re, z.im, ?_⟩
      have hα_mk : e α = ⟨x, c⟩ := by
        ext
        · exact_mod_cast (ringOfIntegersEquiv_apply_re hsf_neg hd4 α).trans hα_re
        · exact_mod_cast (ringOfIntegersEquiv_apply_im hsf_neg hd4 α).trans hα_im
      rw [quadraticInt_add_mul_omega, quadraticInt_add_mul_omega, ← hα_mk, ← hγα, map_pow]
  obtain ⟨u, v, huv⟩ := huv_ex
  have huv_mk : (⟨x, c⟩ : QuadraticAlgebra ℤ (-d) 0) =
      (⟨u, v⟩ : QuadraticAlgebra ℤ (-d) 0) ^ n := by
    rw [← quadraticInt_add_mul_omega, ← quadraticInt_add_mul_omega]; exact huv
  have hn_odd : Odd n := Nat.not_even_iff_odd.mp (fun ⟨k, hk⟩ ↦ hn2 ⟨k, by omega⟩)
  have hy_eq : y = u ^ 2 + d * v ^ 2 := by
    have hnorm := congrArg QuadraticAlgebra.norm huv_mk
    rw [map_pow, norm_def, norm_def] at hnorm
    have hZ : x ^ 2 + c ^ 2 * d = y ^ n := isLebesgueNagellPoint_iff.mp h
    exact hn_odd.strictMono_pow.injective (by linear_combination -hZ + hnorm)
  have hu_dvd : u ∣ x := by
    have hre := congrArg QuadraticAlgebra.re huv_mk
    dsimp only at hre; rw [hre]
    exact (dvd_re_im_pow_quadraticInt d u v n).1.2 hn_odd
  have hv_dvd : v ∣ c := by
    have him := congrArg QuadraticAlgebra.im huv_mk
    dsimp only at him; rw [him]
    exact (dvd_re_im_pow_quadraticInt d u v n).2
  have hcop_uv : IsCoprime u (d * v) := by
    obtain ⟨x', hx'⟩ := hu_dvd
    obtain ⟨r, s, hrs⟩ := hcop
    exact ⟨r * x' + s * u, s * v, by linear_combination hrs - r * hx' - s * hy_eq⟩
  exact ⟨u, v, huv, hy_eq, hu_dvd, hv_dvd, hcop_uv⟩

/-- **Prime-exponent $\mathbb{Z}[\sqrt{-d}]$ descent**: specialization of
`Int.IsLebesgueNagellPoint.exists_quadraticInt_pow_eq` to a prime exponent $n \ge 5$ not dividing
the class number $|\mathrm{Cl}(\mathcal{O}_{\mathbb{Q}(\sqrt{-d})})|$ (for instance whenever
$|\mathrm{Cl}(\mathcal{O}_K)| \mid 96$). -/
theorem IsLebesgueNagellPoint.exists_quadraticInt_pow_eq_of_prime {d c x y : ℤ} {n : ℕ}
    [Fact (¬ IsSquare (-d))] (hd_pos : 1 ≤ d) (hsf : Squarefree d)
    (h : IsLebesgueNagellPoint (c ^ 2 * d) x y n) (hy : Odd y) (hcop : IsCoprime x y)
    (hn_prime : n.Prime) (hn5 : 5 ≤ n)
    (hn_cl : ¬ n ∣ Fintype.card (ClassGroup (𝓞 (QuadraticAlgebra ℚ ((-d : ℤ) : ℚ) 0)))) :
    ∃ u v : ℤ,
      ((x : QuadraticAlgebra ℤ (-d) 0) +
        (c : QuadraticAlgebra ℤ (-d) 0) * QuadraticAlgebra.omega) =
        ((u : QuadraticAlgebra ℤ (-d) 0) +
          (v : QuadraticAlgebra ℤ (-d) 0) * QuadraticAlgebra.omega) ^ n ∧
      y = u ^ 2 + d * v ^ 2 ∧ u ∣ x ∧ v ∣ c ∧ IsCoprime u (d * v) :=
  h.exists_quadraticInt_pow_eq hd_pos hsf hy hcop
    (fun h2 ↦ by have := (Nat.dvd_prime hn_prime).mp h2; omega)
    (fun h3 ↦ by have := (Nat.dvd_prime hn_prime).mp h3; omega)
    (hn_prime.coprime_iff_not_dvd.mpr hn_cl)

end Descent

end Int

/-! ### Exponent $n = 3$: Frey–Mordell cubic reduction -/

namespace WeierstrassCurve

section CommRing

variable {R : Type*} [CommRing R]

/-- The Frey–Mordell cubic Weierstrass curve $E_{x,y} : Y^2 = X^3 - 3 y X + 2 x$ associated to
an exponent-$3$ Lebesgue–Nagell point $x^2 + D = y^3$. -/
@[expose] def lebesgueNagellCubic (x y : R) : WeierstrassCurve R :=
  ⟨0, 0, 0, -3 * y, 2 * x⟩

@[simp] theorem lebesgueNagellCubic_a₁ (x y : R) : (lebesgueNagellCubic x y).a₁ = 0 := rfl

@[simp] theorem lebesgueNagellCubic_a₂ (x y : R) : (lebesgueNagellCubic x y).a₂ = 0 := rfl

@[simp] theorem lebesgueNagellCubic_a₃ (x y : R) : (lebesgueNagellCubic x y).a₃ = 0 := rfl

@[simp] theorem lebesgueNagellCubic_a₄ (x y : R) : (lebesgueNagellCubic x y).a₄ = -3 * y := rfl

@[simp] theorem lebesgueNagellCubic_a₆ (x y : R) : (lebesgueNagellCubic x y).a₆ = 2 * x := rfl

/-- The invariant $c_4$ of `WeierstrassCurve.lebesgueNagellCubic` is $144 y$. -/
theorem lebesgueNagellCubic_c₄ (x y : R) : (lebesgueNagellCubic x y).c₄ = 144 * y := by
  simp only [c₄, b₂, b₄, lebesgueNagellCubic_a₁, lebesgueNagellCubic_a₂, lebesgueNagellCubic_a₃,
    lebesgueNagellCubic_a₄]; ring

/-- The invariant $c_6$ of `WeierstrassCurve.lebesgueNagellCubic` is $-1728 x$. -/
theorem lebesgueNagellCubic_c₆ (x y : R) : (lebesgueNagellCubic x y).c₆ = -1728 * x := by
  simp only [c₆, b₂, b₄, b₆, lebesgueNagellCubic_a₁, lebesgueNagellCubic_a₂,
    lebesgueNagellCubic_a₃, lebesgueNagellCubic_a₄, lebesgueNagellCubic_a₆]; ring

/-- The discriminant $\Delta$ of `WeierstrassCurve.lebesgueNagellCubic` is $1728 (y^3 - x^2)$. -/
theorem lebesgueNagellCubic_Δ (x y : R) :
    (lebesgueNagellCubic x y).Δ = 1728 * (y ^ 3 - x ^ 2) := by
  simp only [Δ, b₂, b₄, b₆, b₈, lebesgueNagellCubic_a₁, lebesgueNagellCubic_a₂,
    lebesgueNagellCubic_a₃, lebesgueNagellCubic_a₄, lebesgueNagellCubic_a₆]; ring

end CommRing

section Rational

/-- When $x^2 + D = y^3$, the rational Frey–Mordell curve $E_{x,y}$ has discriminant $1728 D$. -/
theorem lebesgueNagellCubic_Δ_eq_of_isLebesgueNagellPoint {D x y : ℤ}
    (h : Int.IsLebesgueNagellPoint D x y 3) :
    (lebesgueNagellCubic (x : ℚ) (y : ℚ)).Δ = 1728 * (D : ℚ) := by
  rw [lebesgueNagellCubic_Δ]
  have hQ : (x : ℚ) ^ 2 + (D : ℚ) = (y : ℚ) ^ 3 := by exact_mod_cast h
  linear_combination -1728 * hQ

/-- Minimal-twist $c_4$-scaling identity: $c_4(E_{x,y}) / 16 = 9 y$. -/
theorem lebesgueNagellCubic_c₄_div_sixteen (x y : ℤ) :
    (lebesgueNagellCubic (x : ℚ) (y : ℚ)).c₄ / 16 = 9 * (y : ℚ) := by
  rw [lebesgueNagellCubic_c₄]; ring

/-- Minimal-twist $c_6$-scaling identity: $c_6(E_{x,y}) / 64 = -27 x$. -/
theorem lebesgueNagellCubic_c₆_div_sixtyfour (x y : ℤ) :
    (lebesgueNagellCubic (x : ℚ) (y : ℚ)).c₆ / 64 = -27 * (x : ℚ) := by
  rw [lebesgueNagellCubic_c₆]; ring

/-- Minimal-twist invariant identity: for $x^2 + D = y^3$,
$(c_4 / 16)^3 - (c_6 / 64)^2 = (9 y)^3 - (-27 x)^2 = 729 D$. -/
theorem lebesgueNagellCubic_minimalTwist_identity {D x y : ℤ}
    (h : Int.IsLebesgueNagellPoint D x y 3) :
    ((lebesgueNagellCubic (x : ℚ) (y : ℚ)).c₄ / 16) ^ 3 -
        ((lebesgueNagellCubic (x : ℚ) (y : ℚ)).c₆ / 64) ^ 2 = 729 * (D : ℚ) := by
  rw [lebesgueNagellCubic_c₄_div_sixteen, lebesgueNagellCubic_c₆_div_sixtyfour]
  have hQ : (x : ℚ) ^ 2 + (D : ℚ) = (y : ℚ) ^ 3 := by exact_mod_cast h
  linear_combination -729 * hQ

/-- The rational Frey–Mordell curve $E_{x,y}$ for $x^2 + D = y^3$ is elliptic if and only if
$D \neq 0$. -/
theorem isElliptic_lebesgueNagellCubic_iff {D x y : ℤ}
    (h : Int.IsLebesgueNagellPoint D x y 3) :
    (lebesgueNagellCubic (x : ℚ) (y : ℚ)).IsElliptic ↔ D ≠ 0 := by
  rw [isElliptic_iff, isUnit_iff_ne_zero, lebesgueNagellCubic_Δ_eq_of_isLebesgueNagellPoint h]
  simp

/-- The $j$-invariant of the elliptic Frey–Mordell curve $E_{x,y}$ ($D \neq 0$) is
$1728 y^3 / D$. -/
theorem lebesgueNagellCubic_j {D x y : ℤ} (h : Int.IsLebesgueNagellPoint D x y 3)
    [(lebesgueNagellCubic (x : ℚ) (y : ℚ)).IsElliptic] :
    (lebesgueNagellCubic (x : ℚ) (y : ℚ)).j = 1728 * (y : ℚ) ^ 3 / (D : ℚ) := by
  rw [j_eq, lebesgueNagellCubic_Δ_eq_of_isLebesgueNagellPoint h, lebesgueNagellCubic_c₄]
  have hD : (D : ℚ) ≠ 0 := by
    exact_mod_cast (isElliptic_lebesgueNagellCubic_iff h).mp inferInstance
  field_simp; ring

end Rational

end WeierstrassCurve

namespace Int

/-! ### Exponent $n = 4$: quadratic factorization and common-divisor bound -/

/-- For an exponent-$4$ Lebesgue–Nagell point $x^2 + D = y^4$, we have
$(y^2 - x)(y^2 + x) = D$. -/
theorem IsLebesgueNagellPoint.sq_sub_mul_sq_add_eq {D x y : ℤ}
    (h : IsLebesgueNagellPoint D x y 4) : (y ^ 2 - x) * (y ^ 2 + x) = D := by
  have hZ : x ^ 2 + D = y ^ 4 := isLebesgueNagellPoint_iff.mp h
  linear_combination -hZ

/-- When $\gcd(x, y) = 1$, the greatest common divisor of $y^2 - x$ and $y^2 + x$ belongs to
$\{1, 2\}$. -/
theorem gcd_sq_sub_sq_add_mem_of_isCoprime {x y : ℤ} (hcop : IsCoprime x y) :
    Int.gcd (y ^ 2 - x) (y ^ 2 + x) ∈ ({1, 2} : Set ℕ) := by
  set g : ℕ := Int.gcd (y ^ 2 - x) (y ^ 2 + x)
  have hg1 : (g : ℤ) ∣ y ^ 2 - x := Int.gcd_dvd_left (y ^ 2 - x) (y ^ 2 + x)
  have hg2 : (g : ℤ) ∣ y ^ 2 + x := Int.gcd_dvd_right (y ^ 2 - x) (y ^ 2 + x)
  have hg_x : (g : ℤ) ∣ 2 * x := by
    simpa [show (y ^ 2 + x) - (y ^ 2 - x) = 2 * x by ring] using dvd_sub hg2 hg1
  have hg_y2 : (g : ℤ) ∣ 2 * y ^ 2 := by
    simpa [show (y ^ 2 + x) + (y ^ 2 - x) = 2 * y ^ 2 by ring] using dvd_add hg2 hg1
  have hnat_x : g ∣ 2 * x.natAbs := by
    simpa [Int.natAbs_mul] using
      Int.natCast_dvd_natCast.mp (hg_x.trans (Int.dvd_natAbs.mpr dvd_rfl))
  have hnat_y : g ∣ 2 * y.natAbs ^ 2 := by
    simpa [Int.natAbs_mul, Int.natAbs_pow] using
      Int.natCast_dvd_natCast.mp (hg_y2.trans (Int.dvd_natAbs.mpr dvd_rfl))
  have hg_dvd2 : g ∣ 2 := by
    have hd := Nat.dvd_gcd hnat_x hnat_y
    rwa [Nat.gcd_mul_left, ((Int.isCoprime_iff_nat_coprime.mp hcop).pow_right 2).gcd_eq_one,
      mul_one] at hd
  have hle : g ≤ 2 := Nat.le_of_dvd (by decide) hg_dvd2
  have hpos : 0 < g := by
    by_contra h0
    have hg0 : g = 0 := by omega
    rw [hg0] at hg_x hg_y2
    have hx0 : x = 0 := by omega
    have hy0 : y = 0 := sq_eq_zero_iff.mp (by omega)
    have hunit : IsUnit (0 : ℤ) := by rw [← isCoprime_zero_left]; simpa [hx0, hy0] using hcop
    exact absurd hunit (by decide)
  interval_cases g <;> simp

/-- For an exponent-$4$ Lebesgue–Nagell point $x^2 + D = y^4$ with $\gcd(x, y) = 1$, we have
$\gcd(y^2 - x, y^2 + x) \in \{1, 2\}$. -/
theorem IsLebesgueNagellPoint.gcd_sq_sub_sq_add_mem {D x y : ℤ}
    (h : IsLebesgueNagellPoint D x y 4) (hcop : IsCoprime x y) :
    (y ^ 2 - x) * (y ^ 2 + x) = D ∧ Int.gcd (y ^ 2 - x) (y ^ 2 + x) ∈ ({1, 2} : Set ℕ) :=
  ⟨h.sq_sub_mul_sq_add_eq, gcd_sq_sub_sq_add_mem_of_isCoprime hcop⟩

/-! ### Concrete witnesses and sharpness counterexamples -/

/-- Ramanujan–Nagell witness $(1, 2)$ at $D = 7$, $n = 3$: $1^2 + 7 = 2^3$. -/
theorem isLebesgueNagellPoint_seven_one_two_three : IsLebesgueNagellPoint 7 1 2 3 := by
  norm_num [isLebesgueNagellPoint_iff]

/-- Ramanujan–Nagell witness $(11, 2)$ at $D = 7$, $n = 7$: $11^2 + 7 = 2^7$. -/
theorem isLebesgueNagellPoint_seven_eleven_two_seven : IsLebesgueNagellPoint 7 11 2 7 := by
  norm_num [isLebesgueNagellPoint_iff]

/-- Non-solution witness $(0, 2)$ at $D = 7$, $n = 3$: $0^2 + 7 \ne 2^3$. -/
theorem not_isLebesgueNagellPoint_seven_zero_two_three : ¬ IsLebesgueNagellPoint 7 0 2 3 := by
  norm_num [isLebesgueNagellPoint_iff]

/-- Non-vacuity witness for `Int.IsLebesgueNagellPoint` on $\mathbb{Z}$. -/
theorem exists_isLebesgueNagellPoint : ∃ D x y n, IsLebesgueNagellPoint D x y n :=
  ⟨7, 1, 2, 3, isLebesgueNagellPoint_seven_one_two_three⟩

/-- Non-tautology witness for `Int.IsLebesgueNagellPoint` on $\mathbb{Z}$. -/
theorem exists_not_isLebesgueNagellPoint : ∃ D x y n, ¬ IsLebesgueNagellPoint D x y n :=
  ⟨7, 0, 2, 3, not_isLebesgueNagellPoint_seven_zero_two_three⟩

/-- Sharpness of $n \ge 3$ in `Int.IsLebesgueNagellPoint.modEq_neg_one_mod_eight_of_even`:
at $n = 2$, $1^2 + 3 = 2^2$ has $y = 2$ even and $\gcd(1, 2) = 1$, yet $3 \not\equiv -1 \pmod 8$. -/
theorem sharpness_lebesgueNagell_even_mod_eight_at_two :
    IsLebesgueNagellPoint 3 1 2 2 ∧ Even (2 : ℤ) ∧ IsCoprime (1 : ℤ) 2 ∧ ¬ (3 ≡ -1 [ZMOD 8]) :=
  ⟨by norm_num, ⟨1, rfl⟩, isCoprime_one_left, by decide⟩

/-- Sharpness of $\gcd(x, y) = 1$ in
`Int.IsLebesgueNagellPoint.modEq_neg_one_mod_eight_of_even`: at $n = 3$, $2^2 + 4 = 2^3$ has
$y = 2$ even, yet $\gcd(2, 2) \ne 1$ and $4 \not\equiv -1 \pmod 8$. -/
theorem sharpness_lebesgueNagell_even_mod_eight_noncoprime :
    IsLebesgueNagellPoint 4 2 2 3 ∧ Even (2 : ℤ) ∧ ¬ IsCoprime (2 : ℤ) 2 ∧ ¬ (4 ≡ -1 [ZMOD 8]) := by
  refine ⟨by norm_num, ⟨1, rfl⟩, ?_, by decide⟩
  rintro ⟨r, s, hrs⟩; omega

/-- Sharpness of $3 \nmid n$ in `Int.IsLebesgueNagellPoint.exists_quadraticInt_pow_eq`:
for $d = 11$, $c = 1$, $x = -4$, $y = 3$, $n = 3$, we have $(-4)^2 + 1^2 \cdot 11 = 3^3$,
$y = 3$ odd, $\gcd(-4, 3) = 1$, $(-11) \bmod 4 = 1$, and $-4 + \sqrt{-11} = ((1 - \sqrt{-11})/2)^3$
is a cube of an algebraic integer in $\mathbb{Q}(\sqrt{-11})$, yet there exist no integers
$u, v \in \mathbb{Z}$ with $-4 + \sqrt{-11} = (u + v\sqrt{-11})^3$ in $\mathbb{Z}[\sqrt{-11}]$. -/
theorem sharpness_lebesgueNagell_half_int_at_three :
    IsLebesgueNagellPoint (1 ^ 2 * 11) (-4) 3 3 ∧ Odd (3 : ℤ) ∧ IsCoprime (-4 : ℤ) 3 ∧
      (-11 : ℤ) % 4 = 1 ∧
      (∃ γ : QuadraticAlgebra ℚ ((-11 : ℤ) : ℚ) 0, IsIntegral ℤ γ ∧
        ((-4 : QuadraticAlgebra ℚ ((-11 : ℤ) : ℚ) 0) +
          (1 : QuadraticAlgebra ℚ ((-11 : ℤ) : ℚ) 0) * QuadraticAlgebra.omega) = γ ^ 3) ∧
      ¬ ∃ u v : ℤ,
        ((-4 : QuadraticAlgebra ℤ (-11) 0) +
          (1 : QuadraticAlgebra ℤ (-11) 0) * QuadraticAlgebra.omega) =
          ((u : QuadraticAlgebra ℤ (-11) 0) +
            (v : QuadraticAlgebra ℤ (-11) 0) * QuadraticAlgebra.omega) ^ 3 := by
  refine ⟨by norm_num, ⟨1, rfl⟩, ⟨-1, -1, by norm_num⟩, by decide, ?_, ?_⟩
  · refine ⟨⟨1 / 2, -1 / 2⟩, ?_, ?_⟩
    · refine ⟨(Polynomial.X ^ 2 - Polynomial.X + Polynomial.C 3 : Polynomial ℤ), ?_, ?_⟩
      · exact Polynomial.monic_of_natDegree_le_of_coeff_eq_one 2 (by compute_degree!)
          (by simp [Polynomial.coeff_X])
      · have h3_qa : (algebraMap ℤ (QuadraticAlgebra ℚ ((-11 : ℤ) : ℚ) 0)) 3 = 1 + 1 + 1 := by
          simp only [map_ofNat]; norm_num
        simp only [Polynomial.eval₂_add, Polynomial.eval₂_sub, Polynomial.eval₂_X,
          Polynomial.eval₂_C, pow_two, h3_qa]
        refine QuadraticAlgebra.ext
          (by simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.re_sub, QuadraticAlgebra.re_one,
            QuadraticAlgebra.re_zero]; norm_num)
          (by simp only [QuadraticAlgebra.im_add, QuadraticAlgebra.im_sub, QuadraticAlgebra.im_one,
            QuadraticAlgebra.im_zero]; norm_num)
    · have h4 : (-4 : QuadraticAlgebra ℚ ((-11 : ℤ) : ℚ) 0) = -(1 + 1 + 1 + 1) := by norm_num
      rw [h4, pow_three]
      refine QuadraticAlgebra.ext
        (by simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.re_neg, QuadraticAlgebra.re_mul,
          QuadraticAlgebra.re_one, QuadraticAlgebra.im_one, QuadraticAlgebra.re_omega,
          QuadraticAlgebra.im_omega]; norm_num)
        (by simp only [QuadraticAlgebra.im_add, QuadraticAlgebra.im_neg, QuadraticAlgebra.im_mul,
          QuadraticAlgebra.re_one, QuadraticAlgebra.im_one, QuadraticAlgebra.re_omega,
          QuadraticAlgebra.im_omega]; norm_num)
  · rintro ⟨u, v, huv⟩
    have huv_mk : (⟨-4, 1⟩ : QuadraticAlgebra ℤ (-11) 0) =
        (⟨u, v⟩ : QuadraticAlgebra ℤ (-11) 0) ^ 3 := by
      rw [← Int.cast_ofNat 4, ← Int.cast_neg, ← Int.cast_one] at huv
      rw [← quadraticInt_add_mul_omega 11 (-4) 1, ← quadraticInt_add_mul_omega 11 u v]; exact huv
    have hnorm := congrArg QuadraticAlgebra.norm huv_mk
    rw [map_pow, QuadraticAlgebra.norm_def, QuadraticAlgebra.norm_def] at hnorm
    have h3 : 3 = u ^ 2 + 11 * v ^ 2 :=
      (by decide : Odd 3).strictMono_pow.injective (by linear_combination hnorm : (3 : ℤ) ^ 3 = _)
    rcases eq_or_ne v 0 with rfl | hv0
    · have hu2 : u ^ 2 = 3 := by omega
      have hlo : -2 ≤ u := by nlinarith [hu2]
      have hhi : u ≤ 2 := by nlinarith [hu2]
      interval_cases u <;> norm_num at hu2
    · have hv2 : 1 ≤ v ^ 2 := by rw [← sq_abs]; nlinarith [Int.one_le_abs hv0]
      nlinarith [sq_nonneg u]

end Int
